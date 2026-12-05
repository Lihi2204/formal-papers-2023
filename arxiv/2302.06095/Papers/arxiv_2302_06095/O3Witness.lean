module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. N. Storchak, "On the geometric
   representation of the path integral reduction Jacobian in the path integral for interacting
   systems: The case of dependent coordinates in the description of reduced motion on the orbit
   space", arXiv:2302.06095 (v1), https://arxiv.org/abs/2302.06095. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06095.GaugeSlice
public import Papers.arxiv_2302_06095.OrbitCurvature
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Concrete Compact Semisimple $O(3)$ Curved-Slice Witness and Discrepancy Counterexample

This module constructs a genuinely non-degenerate principal-bundle chart (`o3GaugeSlice`) for the
compact semisimple Lie group $O(3) = \mathrm{unitarySubgroup}(\mathrm{GL}(\mathrm{Fin}\;3,
\mathbb{R}))$ on $\mathbb{R}^6 \times \mathbb{R}^3$ with a nonlinear curved gauge-fixing surface
$\Sigma = \{\chi = 0\}$ passing through $x_0 = (e_1, e_2, e_2)$, proved under standard Lean axioms.

## Main declarations

- `O3`, `o3Model`, `o3Basis`, `structConst_o3Basis`, `compactSpace_o3`.
- `o3BasePoint`, `o3GaugeSlice`, `o3BasePoint_mem_fullDomain`, `o3Chi_basePoint`.
- `o3_orbitScalarCurvClosed_ne_zero`, `o3_horizMetricInv_mixed_ne_zero`, `o3_pderiv_projN_ne_zero`.
- `pderiv_horizMetricInv_eq_1332_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v1`):
  Section 2 (lines 96–465), Section 3.3 (line 1332).

## Formalization notes

- Section 3.3, eq. line 1332 (`arXiv:2302.06095v1`): the uncontracted derivative formula for
  $\partial_{\tilde A} h^{\tilde D \tilde E}$ omits the slice-projector derivative terms when the
  gauge-fixing surface $\Sigma = \{\chi = 0\}$ is curved; see
  `pderiv_horizMetricInv_eq_1332_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open Filter Manifold Matrix TauCeti TauCeti.Lie Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Compact semisimple Lie group $O(3)$ and its $\mathfrak{so}(3)$ basis -/

/-- Compact real orthogonal Lie group $O(3)$ as the unitary subgroup of
$\mathrm{GL}(3, \mathbb R)$. -/
abbrev O3 : Type := unitarySubgroup (GL (Fin 3) ℝ)

/-- Model with corners for the embedded Lie subgroup $O(3)$. -/
abbrev o3Model :=
  𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) (unitarySubgroup (GL (Fin 3) ℝ))).toSubmodule)

/-- $O(3)$ is compact. -/
theorem compactSpace_o3 : CompactSpace O3 :=
  (Matrix.linftyOpTopologicalSpace_eq (Fin 3) (Fin 3) ℝ).symm ▸
    isCompact_iff_compactSpace.mp Matrix.GeneralLinearGroup.isCompact_unitarySubgroup

/-- Standard skew-symmetric $3 \times 3$ generator matrices of $\mathfrak{so}(3)$:
$L_0 = E_{21} - E_{12}$, $L_1 = E_{02} - E_{20}$, $L_2 = E_{10} - E_{01}$. -/
private def so3Mat : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.single 2 1 1 - Matrix.single 1 2 1
  | 1 => Matrix.single 0 2 1 - Matrix.single 2 0 1
  | 2 => Matrix.single 1 0 1 - Matrix.single 0 1 1

private theorem so3Mat_mem_so (α : Fin 3) : so3Mat α ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j
  fin_cases α <;> fin_cases i <;> fin_cases j <;>
    simp [so3Mat, Matrix.transpose_apply]

/-- Levi-Civita symbol $\varepsilon_{\gamma\alpha\beta}$ on `Fin 3`, matching the structure
constants $c^{\gamma}_{\alpha\beta}$ of `so3Mat`. -/
private def o3Eps (γ α β : Fin 3) : ℝ :=
  if (α = 0 ∧ β = 1 ∧ γ = 2) ∨ (α = 1 ∧ β = 2 ∧ γ = 0) ∨ (α = 2 ∧ β = 0 ∧ γ = 1) then 1
  else if (α = 1 ∧ β = 0 ∧ γ = 2) ∨ (α = 2 ∧ β = 1 ∧ γ = 0) ∨ (α = 0 ∧ β = 2 ∧ γ = 1) then -1
  else 0

private theorem so3Mat_commutator (α β : Fin 3) :
    so3Mat α * so3Mat β - so3Mat β * so3Mat α = ∑ γ, o3Eps γ α β • so3Mat γ := by
  ext i j
  fin_cases α <;> fin_cases β <;> fin_cases i <;> fin_cases j <;>
    simp [so3Mat, o3Eps, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]

private def so3Basis : Module.Basis (Fin 3) ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) :=
  Module.Basis.mk
    (v := fun α ↦ ⟨so3Mat α, so3Mat_mem_so α⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc α
      have hmat : ∑ β, c β • so3Mat β = 0 := congrArg Subtype.val hc
      fin_cases α
      · have h21 := congrFun (congrFun hmat 2) 1
        simpa [Fin.sum_univ_three, so3Mat, Matrix.single_apply] using h21
      · have h02 := congrFun (congrFun hmat 0) 2
        simpa [Fin.sum_univ_three, so3Mat, Matrix.single_apply] using h02
      · have h10 := congrFun (congrFun hmat 1) 0
        simpa [Fin.sum_univ_three, so3Mat, Matrix.single_apply] using h10)
    (by
      rintro ⟨A, hA⟩ -
      have hAtr := (LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ A).mp hA
      have hA_tr : ∀ i j, A j i = -A i j := fun i j ↦ by
        have h := congrFun (congrFun hAtr i) j
        simpa [Matrix.transpose_apply] using h
      have hdiag : ∀ i, A i i = 0 := fun i ↦ by linarith [hA_tr i i]
      have hdecomp : (⟨A, hA⟩ : LieAlgebra.Orthogonal.so (Fin 3) ℝ) =
          A 2 1 • ⟨so3Mat 0, so3Mat_mem_so 0⟩ +
          A 0 2 • ⟨so3Mat 1, so3Mat_mem_so 1⟩ +
          A 1 0 • ⟨so3Mat 2, so3Mat_mem_so 2⟩ := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [so3Mat, hdiag] <;> linarith [hA_tr 1 2, hA_tr 2 0, hA_tr 0 1]
      rw [hdecomp]
      exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))

private def o3LieSubalgebraEquivSo :
    TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) (unitarySubgroup (GL (Fin 3) ℝ)) ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  let e := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 3) (Fin 3) ℝ)
  let K := TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) (unitarySubgroup (GL (Fin 3) ℝ))
  have hmem : ∀ X : K, e X.1 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := fun X ↦ by
    have hX := X.2
    rw [← e.symm_apply_apply X.1] at hX
    exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_so
      (e X.1)).mp hX
  let f : K →ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
    { toFun := fun X ↦ ⟨e X.1, hmem X⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add e X.1 Y.1)
      map_smul' := fun c X ↦ Subtype.ext (map_smul e c X.1)
      map_lie' := fun {X Y} ↦ Subtype.ext (e.map_lie X.1 Y.1) }
  exact LieEquiv.ofBijective f
    ⟨fun X Y h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
     fun ⟨A, hA⟩ ↦ ⟨⟨e.symm A,
       (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_so A).mpr hA⟩,
       Subtype.ext (e.apply_symm_apply A)⟩⟩

private def o3GroupLieAlgebraEquivSo :
    GroupLieAlgebra o3Model O3 ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  let _ : T2Space (GL (Fin 3) ℝ) :=
    ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
  let h1 : o3Model.IsInteriorPoint (1 : O3) := BoundarylessManifold.isInteriorPoint
  exact (leftInvariantDerivationLieEquivGroupLieAlgebra (I := o3Model) (G := O3) h1).symm.trans
    ((TauCeti.Lie.matrixUnitaryEmbeddedLieSubgroupData
        (n := Fin 3) (𝕜 := ℝ)).lieEquivLieSubalgebraOfSubgroup.trans
      o3LieSubalgebraEquivSo)

/-- Standard $\mathfrak{so}(3)$ basis of `GroupLieAlgebra o3Model O3`. -/
def o3Basis : Module.Basis (Fin 3) ℝ (GroupLieAlgebra o3Model O3) :=
  so3Basis.map o3GroupLieAlgebraEquivSo.symm.toLinearEquiv

private theorem o3Basis_eq_of_lieEquiv {L M : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing M] [LieAlgebra ℝ M] (bM : Module.Basis (Fin 3) ℝ M) (ψ : L ≃ₗ⁅ℝ⁆ M)
    (bL : Module.Basis (Fin 3) ℝ L) (hb : ∀ τ, ψ (bL τ) = bM τ)
    {x : L} {c d : Fin 3 → ℝ} (hx1 : x = ∑ σ, c σ • bL σ)
    (hx2 : ψ x = ∑ σ, d σ • bM σ) (γ : Fin 3) :
    c γ = d γ := by
  have hsum : ∀ f : Fin 3 → ℝ, ψ (∑ σ, f σ • bL σ) = ∑ σ, f σ • bM σ := fun f ↦ by
    simp only [Fin.sum_univ_three, map_add, map_smul, hb]
  have heqM : ∑ σ, c σ • bM σ = ∑ σ, d σ • bM σ := by
    rw [← hsum c, ← hx1, hx2]
  have hcoord : ∀ f : Fin 3 → ℝ, bM.coord γ (∑ σ, f σ • bM σ) = f γ := fun f ↦ by
    have hc : ∀ τ, bM.coord γ (bM τ) = if τ = γ then 1 else 0 := fun τ ↦ by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hφ := congrArg (bM.coord γ) heqM
  rwa [hcoord, hcoord] at hφ

/-- Explicit structure constants $c^{\gamma}_{\alpha\beta} = \varepsilon_{\alpha\beta\gamma}$
of `o3Basis` on `GroupLieAlgebra o3Model O3`. -/
theorem structConst_o3Basis (γ α β : Fin 3) :
    structConst o3Basis γ α β =
      if (α = 0 ∧ β = 1 ∧ γ = 2) ∨ (α = 1 ∧ β = 2 ∧ γ = 0) ∨ (α = 2 ∧ β = 0 ∧ γ = 1) then 1
      else if (α = 1 ∧ β = 0 ∧ γ = 2) ∨ (α = 2 ∧ β = 1 ∧ γ = 0) ∨ (α = 0 ∧ β = 2 ∧ γ = 1) then -1
      else 0 := by
  have hb : ∀ τ, o3GroupLieAlgebraEquivSo (o3Basis τ) = so3Basis τ := fun τ ↦ by
    rw [o3Basis, Module.Basis.map_apply]
    exact o3GroupLieAlgebraEquivSo.apply_symm_apply (so3Basis τ)
  have hlie : o3GroupLieAlgebraEquivSo ⁅o3Basis α, o3Basis β⁆ =
      ∑ σ, o3Eps σ α β • so3Basis σ := by
    rw [o3GroupLieAlgebraEquivSo.map_lie, hb α, hb β]
    apply Subtype.ext
    simpa [so3Basis, LieRing.of_associative_ring_bracket] using so3Mat_commutator α β
  rw [o3Basis_eq_of_lieEquiv so3Basis o3GroupLieAlgebraEquivSo o3Basis hb
    (lie_basis_eq_sum_structConst o3Basis α β) hlie γ, o3Eps]

private theorem structConst_o3Basis_eq_o3Eps (γ α β : Fin 3) :
    structConst o3Basis γ α β = o3Eps γ α β := by
  rw [structConst_o3Basis, o3Eps]

/-! ### 2. Concrete curved-slice chart `o3GaugeSlice` on $\mathbb R^6 \times \mathbb R^3$ -/

/-- Base point $x_0 = (e_1, e_2, e_2) \in \mathbb R^6 \times \mathbb R^3$, with
`coordP o3BasePoint = ![1, 0, 0, 0, 1, 0]` and `coordV o3BasePoint = ![0, 1, 0]`. -/
def o3BasePoint : CoordSpace 6 3 :=
  mkCoord ![1, 0, 0, 0, 1, 0] ![0, 1, 0]

/-- Defining formula for `o3BasePoint`. -/
theorem o3BasePoint_def :
    o3BasePoint = mkCoord ![1, 0, 0, 0, 1, 0] ![0, 1, 0] := by
  rw [o3BasePoint]

private def o3RepGenV (μ : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  -so3Mat μ

private abbrev fin6Equiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 :=
  finSumFinEquiv (m := 3) (n := 3)

private def o3KillingPBlock (μ : Fin 3) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.reindex fin6Equiv fin6Equiv (Matrix.fromBlocks (o3RepGenV μ) 0 0 (o3RepGenV μ))

private def o3KillingP (μ : Fin 3) (Q : Fin 6 → ℝ) : Fin 6 → ℝ :=
  o3KillingPBlock μ *ᵥ Q

private def o3Chi (Q : Fin 6 → ℝ) : Fin 3 → ℝ
  | 0 => Q 5 - (1 / 2 : ℝ) * Q 0 ^ 2 + (1 / 2 : ℝ)
  | 1 => Q 2
  | 2 => Q 1

private def o3OrbitMetricPMat (Q : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun μ ν ↦ ∑ A : Fin 6, ∑ B : Fin 6,
    o3KillingP μ Q A * (1 : Matrix (Fin 6) (Fin 6) ℝ) A B * o3KillingP ν Q B

private def o3FpMat (Q : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun α μ ↦ ∑ A : Fin 6, o3KillingP μ Q A * pderiv A (fun Q' ↦ o3Chi Q' α) Q

private def o3Domain : Set (Fin 6 → ℝ) :=
  {Q : Fin 6 → ℝ | (o3OrbitMetricPMat Q).PosDef ∧ IsUnit (o3FpMat Q)}

private theorem pderiv_sq_coord {ι : Type*} [Finite ι] [DecidableEq ι] (I J : ι) (x : ι → ℝ) :
    pderiv I (fun y : ι → ℝ ↦ y J ^ 2) x = if I = J then 2 * x J else 0 := by
  have heq : (fun y : ι → ℝ ↦ y J ^ 2) = fun y ↦ y J * y J := by ext y; ring
  rw [heq, pderiv_mul I (differentiableAt_apply J x) (differentiableAt_apply J x), pderiv_coord]
  split_ifs <;> ring

private theorem pderiv_o3Chi_zero (A : Fin 6) (Q : Fin 6 → ℝ) :
    pderiv A (fun Q' ↦ o3Chi Q' 0) Q = if A = 5 then 1 else if A = 0 then -Q 0 else 0 := by
  change pderiv A (fun Q' : Fin 6 → ℝ ↦ Q' 5 - (1 / 2 : ℝ) * Q' 0 ^ 2 + (1 / 2 : ℝ)) Q = _
  have hd1 : DifferentiableAt ℝ (fun Q' : Fin 6 → ℝ ↦ Q' 5) Q := differentiableAt_apply 5 Q
  have hd0 : DifferentiableAt ℝ (fun Q' : Fin 6 → ℝ ↦ Q' 0) Q := differentiableAt_apply 0 Q
  have hd2 : DifferentiableAt ℝ (fun Q' : Fin 6 → ℝ ↦ (1 / 2 : ℝ) * Q' 0 ^ 2) Q :=
    (differentiableAt_const _).mul (hd0.pow 2)
  have h1 := pderiv_add A (φ := fun Q' : Fin 6 → ℝ ↦ Q' 5 - (1 / 2 : ℝ) * Q' 0 ^ 2)
    (ψ := fun _ ↦ (1 / 2 : ℝ)) (hd1.sub hd2) (differentiableAt_const _)
  have h2 := pderiv_sub A (φ := fun Q' : Fin 6 → ℝ ↦ Q' 5)
    (ψ := fun Q' : Fin 6 → ℝ ↦ (1 / 2 : ℝ) * Q' 0 ^ 2) hd1 hd2
  rw [h1, pderiv_const, add_zero, h2, pderiv_coord, pderiv_const_mul, pderiv_sq_coord]
  fin_cases A <;> simp

private theorem pderiv_o3Chi_one (A : Fin 6) (Q : Fin 6 → ℝ) :
    pderiv A (fun Q' ↦ o3Chi Q' 1) Q = if A = 2 then 1 else 0 :=
  pderiv_coord A 2 Q

private theorem pderiv_o3Chi_two (A : Fin 6) (Q : Fin 6 → ℝ) :
    pderiv A (fun Q' ↦ o3Chi Q' 2) Q = if A = 1 then 1 else 0 :=
  pderiv_coord A 1 Q

private theorem pderiv_o3KillingP (A B : Fin 6) (μ : Fin 3) (Q : Fin 6 → ℝ) :
    pderiv A (fun Q' ↦ o3KillingP μ Q' B) Q = o3KillingPBlock μ B A := by
  have heq : (fun Q' ↦ o3KillingP μ Q' B) =
      fun Q' ↦ ∑ C : Fin 6, o3KillingPBlock μ B C * Q' C := by
    ext Q'; simp [o3KillingP, Matrix.mulVec, dotProduct]
  rw [heq, pderiv_sum Finset.univ A
    (fun C _ ↦ (differentiableAt_const _).mul (differentiableAt_apply C Q))]
  simp [pderiv_const_mul]

private theorem o3RepGenV_transpose (μ : Fin 3) :
    (o3RepGenV μ)ᵀ = -o3RepGenV μ := by
  simp [o3RepGenV, (LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ (so3Mat μ)).mp (so3Mat_mem_so μ)]

private theorem o3KillingPBlock_transpose (μ : Fin 3) :
    (o3KillingPBlock μ)ᵀ = -o3KillingPBlock μ := by
  ext A B
  simp only [o3KillingPBlock, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.neg_apply]
  rcases fin6Equiv.symm A with i | i <;> rcases fin6Equiv.symm B with j | j <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂]
  · simpa [Matrix.transpose_apply] using congrFun (congrFun (o3RepGenV_transpose μ) i) j
  · simpa [Matrix.transpose_apply] using congrFun (congrFun (o3RepGenV_transpose μ) i) j

private theorem o3KillingPBlock_skew (μ : Fin 3) (A B : Fin 6) :
    o3KillingPBlock μ B A + o3KillingPBlock μ A B = 0 := by
  have h := congrFun (congrFun (o3KillingPBlock_transpose μ) A) B
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  linarith

private theorem o3RepGenV_bracket (μ ν : Fin 3) :
    o3RepGenV ν * o3RepGenV μ - o3RepGenV μ * o3RepGenV ν =
      ∑ σ, structConst o3Basis σ μ ν • o3RepGenV σ := by
  simp only [o3RepGenV, neg_mul, mul_neg, neg_neg, smul_neg, Finset.sum_neg_distrib,
    structConst_o3Basis_eq_o3Eps]
  have h := so3Mat_commutator μ ν
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.sub_apply, Matrix.neg_apply] at hij ⊢
  linarith

private theorem o3KillingPBlock_commutator (μ ν : Fin 3) :
    o3KillingPBlock ν * o3KillingPBlock μ - o3KillingPBlock μ * o3KillingPBlock ν =
      ∑ σ, structConst o3Basis σ μ ν • o3KillingPBlock σ := by
  let e : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ ≃ₐ[ℝ] Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.reindexAlgEquiv ℝ ℝ fin6Equiv
  have hblock : ∀ τ, o3KillingPBlock τ = e (Matrix.fromBlocks (o3RepGenV τ) 0 0 (o3RepGenV τ)) :=
    fun _ ↦ rfl
  simp only [hblock, ← map_mul, ← map_sub, ← map_smul, ← map_sum]
  congr 1
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hbr := o3RepGenV_bracket μ ν
  ext i j
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      simpa [Matrix.sum_apply] using congrFun (congrFun hbr a) b
    | inr b => simp [Matrix.sum_apply]
  | inr a =>
    cases j with
    | inl b => simp [Matrix.sum_apply]
    | inr b =>
      simpa [Matrix.sum_apply] using congrFun (congrFun hbr a) b

private theorem isHermitian_o3OrbitMetricPMat (Q : Fin 6 → ℝ) :
    (o3OrbitMetricPMat Q).IsHermitian := by
  ext μ ν
  simp only [Matrix.conjTranspose_apply, star_trivial, o3OrbitMetricPMat, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
  have h1 : (1 : Matrix (Fin 6) (Fin 6) ℝ) A B = (1 : Matrix (Fin 6) (Fin 6) ℝ) B A := by
    simp [Matrix.one_apply, eq_comm]
  rw [h1]; ring

private theorem contDiff_o3KillingP {n : WithTop ℕ∞} (μ : Fin 3) (A : Fin 6) :
    ContDiff ℝ n (fun Q : Fin 6 → ℝ ↦ o3KillingP μ Q A) := by
  have heq : (fun Q : Fin 6 → ℝ ↦ o3KillingP μ Q A) =
      fun Q ↦ ∑ B : Fin 6, o3KillingPBlock μ A B * Q B := by
    ext Q; simp [o3KillingP, Matrix.mulVec, dotProduct]
  rw [heq]
  exact ContDiff.sum fun B _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) B)

private theorem contDiff_o3ChiGrad {n : WithTop ℕ∞} (α : Fin 3) (A : Fin 6) :
    ContDiff ℝ n (fun Q : Fin 6 → ℝ ↦ pderiv A (fun Q' ↦ o3Chi Q' α) Q) := by
  fin_cases α
  · change ContDiff ℝ n (fun Q : Fin 6 → ℝ ↦ pderiv A (fun Q' ↦ o3Chi Q' 0) Q)
    simp_rw [pderiv_o3Chi_zero]
    by_cases h5 : A = 5
    · simp only [h5, ↓reduceIte]; exact contDiff_const
    · simp only [h5, ↓reduceIte]
      by_cases h0 : A = 0
      · simp only [h0, ↓reduceIte]; exact (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 0).neg
      · simp only [h0, ↓reduceIte]; exact contDiff_const
  · change ContDiff ℝ n (fun Q : Fin 6 → ℝ ↦ pderiv A (fun Q' ↦ o3Chi Q' 1) Q)
    simp_rw [pderiv_o3Chi_one]; exact contDiff_const
  · change ContDiff ℝ n (fun Q : Fin 6 → ℝ ↦ pderiv A (fun Q' ↦ o3Chi Q' 2) Q)
    simp_rw [pderiv_o3Chi_two]; exact contDiff_const

private theorem isOpen_o3Domain : IsOpen o3Domain := by
  have hcont_orb : Continuous (fun Q : Fin 6 → ℝ ↦
      (⟨o3OrbitMetricPMat Q, isHermitian_o3OrbitMetricPMat Q⟩ :
        selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ))) := by
    refine Continuous.subtype_mk (continuous_matrix fun μ ν ↦ ?_) _
    simp only [o3OrbitMetricPMat, Matrix.of_apply]
    exact (ContDiff.sum (n := 0) fun A _ ↦ ContDiff.sum fun B _ ↦
      ((contDiff_o3KillingP μ A).mul contDiff_const).mul (contDiff_o3KillingP ν B)).continuous
  have hopen1 : IsOpen {Q : Fin 6 → ℝ | (o3OrbitMetricPMat Q).PosDef} :=
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin 3) (𝕜 := ℝ)).preimage hcont_orb
  have hcont_fp : Continuous o3FpMat := by
    refine continuous_matrix fun α μ ↦ ?_
    simp only [o3FpMat, Matrix.of_apply]
    exact (ContDiff.sum (n := 0) fun A _ ↦
      (contDiff_o3KillingP μ A).mul (contDiff_o3ChiGrad α A)).continuous
  have hopen2 : IsOpen {Q : Fin 6 → ℝ | IsUnit (o3FpMat Q)} := by
    have heq : {Q : Fin 6 → ℝ | IsUnit (o3FpMat Q)} = {Q : Fin 6 → ℝ | (o3FpMat Q).det ≠ 0} := by
      ext Q; simp [Matrix.isUnit_iff_isUnit_det]
    rw [heq]
    exact isOpen_ne.preimage hcont_fp.matrix_det
  exact hopen1.inter hopen2

/-- Concrete principal-bundle gauge-fixing chart `o3GaugeSlice` for $G = O(3)$ on
$\mathbb R^6 \times \mathbb R^3$ with curved gauge-fixing surface
$\chi(Q) = (Q_5 - \frac{1}{2} Q_0^2 + \frac{1}{2}, Q_2, Q_1)$. -/
def o3GaugeSlice : GaugeSlice o3Model O3 6 3 3 where
  basis := o3Basis
  domain := o3Domain
  isOpen_domain := isOpen_o3Domain
  metricP := fun _ ↦ 1
  contDiffOn_metricP := fun _ _ ↦ contDiffOn_const
  posDef_metricP := fun _ _ ↦ Matrix.PosDef.one
  metricV := 1
  posDef_metricV := Matrix.PosDef.one
  killingP := o3KillingP
  contDiffOn_killingP := fun μ A ↦ (contDiff_o3KillingP μ A).contDiffOn
  repGenV := o3RepGenV
  killing_metricP := fun Q _ μ A B ↦ by
    simp only [pderiv_const, mul_zero, Finset.sum_const_zero, zero_add, pderiv_o3KillingP,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact o3KillingPBlock_skew μ A B
  killing_metricV := fun μ ↦ by
    rw [Matrix.mul_one, Matrix.one_mul, o3RepGenV_transpose, neg_add_cancel]
  killingP_bracket := fun Q _ μ ν A ↦ by
    simp only [pderiv_o3KillingP]
    have hcomm := congrFun (congrFun (o3KillingPBlock_commutator μ ν) A)
    calc ∑ D : Fin 6, (o3KillingP μ Q D * o3KillingPBlock ν A D -
            o3KillingP ν Q D * o3KillingPBlock μ A D)
        = ∑ E : Fin 6, (o3KillingPBlock ν * o3KillingPBlock μ -
            o3KillingPBlock μ * o3KillingPBlock ν) A E * Q E := by
          simp only [o3KillingP, Matrix.mulVec, dotProduct, Finset.sum_mul, Matrix.sub_apply,
            Matrix.mul_apply, sub_mul]
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          congr 1 <;>
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun E _ ↦ Finset.sum_congr rfl fun D _ ↦ by ring
      _ = ∑ E : Fin 6, (∑ σ : Fin 3, structConst o3Basis σ μ ν • o3KillingPBlock σ) A E * Q E := by
          refine Finset.sum_congr rfl fun E _ ↦ by rw [hcomm E]
      _ = ∑ σ : Fin 3, structConst o3Basis σ μ ν * o3KillingP σ Q A := by
          simp only [o3KillingP, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
            smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun E _ ↦ by ring
  repGenV_bracket := o3RepGenV_bracket
  posDef_orbitMetricP := fun Q hQ ↦ hQ.1
  chi := o3Chi
  contDiffOn_chi := fun α ↦ by
    fin_cases α
    · change ContDiffOn ℝ 3 (fun Q : Fin 6 → ℝ ↦ Q 5 - (1 / 2 : ℝ) * Q 0 ^ 2 + (1 / 2 : ℝ))
        o3Domain
      exact (((contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 5).sub
        (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 0).pow 2))).add
        contDiff_const).contDiffOn
    · change ContDiffOn ℝ 3 (fun Q : Fin 6 → ℝ ↦ Q 2) o3Domain
      exact (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 2).contDiffOn
    · change ContDiffOn ℝ 3 (fun Q : Fin 6 → ℝ ↦ Q 1) o3Domain
      exact (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 1).contDiffOn
  isUnit_fpMatrix := fun Q hQ ↦ hQ.2

/-! ### 3. Intended-domain non-vacuity at `o3BasePoint` -/

/-- $\mathcal P$-coordinate vector of `o3BasePoint`. -/
theorem coordP_o3BasePoint : coordP o3BasePoint = ![1, 0, 0, 0, 1, 0] := by
  rw [o3BasePoint_def, coordP_mkCoord]

/-- $\mathcal V$-coordinate vector of `o3BasePoint`. -/
theorem coordV_o3BasePoint : coordV o3BasePoint = ![0, 1, 0] := by
  rw [o3BasePoint_def, coordV_mkCoord]

/-- The $\mathcal P$-metric of `o3GaugeSlice` is the identity matrix. -/
theorem o3GaugeSlice_metricP (Q : Fin 6 → ℝ) : o3GaugeSlice.metricP Q = 1 := by
  simp [o3GaugeSlice]

/-- The $\mathcal V$-metric of `o3GaugeSlice` is the identity matrix. -/
theorem o3GaugeSlice_metricV : o3GaugeSlice.metricV = 1 := by
  simp [o3GaugeSlice]

private theorem fin6Equiv_symm_vals :
    fin6Equiv.symm 0 = Sum.inl 0 ∧ fin6Equiv.symm 1 = Sum.inl 1 ∧ fin6Equiv.symm 2 = Sum.inl 2 ∧
    fin6Equiv.symm 3 = Sum.inr 0 ∧ fin6Equiv.symm 4 = Sum.inr 1 ∧ fin6Equiv.symm 5 = Sum.inr 2 := by
  decide

private theorem o3KillingP_apply_explicit (μ : Fin 3) (Q : Fin 6 → ℝ) (A : Fin 6) :
    o3KillingP μ Q A =
      match μ, A with
      | 0, 1 => Q 2
      | 0, 2 => -Q 1
      | 0, 4 => Q 5
      | 0, 5 => -Q 4
      | 1, 0 => -Q 2
      | 1, 2 => Q 0
      | 1, 3 => -Q 5
      | 1, 5 => Q 3
      | 2, 0 => Q 1
      | 2, 1 => -Q 0
      | 2, 3 => Q 4
      | 2, 4 => -Q 3
      | _, _ => 0 := by
  rcases fin6Equiv_symm_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  fin_cases μ <;> fin_cases A <;>
    simp [o3KillingP, Matrix.mulVec, dotProduct, Fin.sum_univ_six, o3KillingPBlock,
      h0, h1, h2, h3, h4, h5, o3RepGenV, so3Mat]

/-- Explicit $\mathcal P$-component formula for `killingFull o3GaugeSlice`. -/
theorem killingFull_o3_inl (μ : Fin 3) (y : CoordSpace 6 3) (A : Fin 6) :
    killingFull o3GaugeSlice μ y (Sum.inl A) =
      match μ, A with
      | 0, 1 => y (Sum.inl 2)
      | 0, 2 => -y (Sum.inl 1)
      | 0, 4 => y (Sum.inl 5)
      | 0, 5 => -y (Sum.inl 4)
      | 1, 0 => -y (Sum.inl 2)
      | 1, 2 => y (Sum.inl 0)
      | 1, 3 => -y (Sum.inl 5)
      | 1, 5 => y (Sum.inl 3)
      | 2, 0 => y (Sum.inl 1)
      | 2, 1 => -y (Sum.inl 0)
      | 2, 3 => y (Sum.inl 4)
      | 2, 4 => -y (Sum.inl 3)
      | _, _ => 0 := by
  rw [killingFull_inl]
  change o3KillingP μ (coordP y) A = _
  rw [o3KillingP_apply_explicit]
  fin_cases μ <;> fin_cases A <;> simp [coordP_apply]

private theorem o3KillingP_basePoint (μ : Fin 3) :
    o3KillingP μ (coordP o3BasePoint) =
      match μ with
      | 0 => ![0, 0, 0, 0, 0, -1]
      | 1 => ![0, 0, 1, 0, 0, 0]
      | 2 => ![0, -1, 0, 1, 0, 0] := by
  ext A
  rw [o3KillingP_apply_explicit, coordP_o3BasePoint]
  fin_cases μ <;> fin_cases A <;> simp

private theorem killingV_o3_explicit (μ : Fin 3) (f : Fin 3 → ℝ) (a : Fin 3) :
    killingV o3GaugeSlice μ f a =
      match μ, a with
      | 0, 1 => f 2
      | 0, 2 => -f 1
      | 1, 0 => -f 2
      | 1, 2 => f 0
      | 2, 0 => f 1
      | 2, 1 => -f 0
      | _, _ => 0 := by
  fin_cases μ <;> fin_cases a <;>
    simp [killingV_apply, o3GaugeSlice, o3RepGenV, so3Mat, Matrix.single_apply]

/-- Explicit $\mathcal V$-component formula for `killingFull o3GaugeSlice`. -/
theorem killingFull_o3_inr (μ : Fin 3) (y : CoordSpace 6 3) (a : Fin 3) :
    killingFull o3GaugeSlice μ y (Sum.inr a) =
      match μ, a with
      | 0, 1 => y (Sum.inr 2)
      | 0, 2 => -y (Sum.inr 1)
      | 1, 0 => -y (Sum.inr 2)
      | 1, 2 => y (Sum.inr 0)
      | 2, 0 => y (Sum.inr 1)
      | 2, 1 => -y (Sum.inr 0)
      | _, _ => 0 := by
  rw [killingFull_inr, killingV_o3_explicit]
  fin_cases μ <;> fin_cases a <;> simp [coordV_apply]

private theorem killingV_o3BasePoint (μ : Fin 3) :
    killingV o3GaugeSlice μ (coordV o3BasePoint) =
      match μ with
      | 0 => ![0, 0, -1]
      | 1 => ![0, 0, 0]
      | 2 => ![1, 0, 0] := by
  ext a
  rw [killingV_o3_explicit, coordV_o3BasePoint]
  fin_cases μ <;> fin_cases a <;> simp

private theorem o3OrbitMetricPMat_basePoint :
    o3OrbitMetricPMat (coordP o3BasePoint) = Matrix.diagonal ![1, 1, 2] := by
  ext μ ν
  simp only [o3OrbitMetricPMat, Matrix.of_apply, o3KillingP_basePoint]
  fin_cases μ <;> fin_cases ν <;>
    simp [Fin.sum_univ_six]; norm_num

private theorem o3FpMat_basePoint :
    o3FpMat (coordP o3BasePoint) = Matrix.diagonal ![-1, 1, -1] := by
  ext α μ
  simp only [o3FpMat, Matrix.of_apply, o3KillingP_basePoint]
  fin_cases α <;> dsimp
  · simp_rw [pderiv_o3Chi_zero, coordP_o3BasePoint]
    fin_cases μ <;> simp [Fin.sum_univ_six]
  · simp_rw [pderiv_o3Chi_one]
    fin_cases μ <;> simp
  · simp_rw [pderiv_o3Chi_two]
    fin_cases μ <;> simp

/-- The base point `o3BasePoint` belongs to the open chart domain `fullDomain o3GaugeSlice`. -/
theorem o3BasePoint_mem_fullDomain : o3BasePoint ∈ fullDomain o3GaugeSlice := by
  rw [mem_fullDomain]
  refine ⟨?_, ?_⟩
  · rw [o3OrbitMetricPMat_basePoint]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  · rw [o3FpMat_basePoint, Matrix.isUnit_diagonal]
    refine Pi.isUnit_iff.mpr fun i ↦ ?_
    fin_cases i <;> simp

/-- The base point `o3BasePoint` lies directly on the curved gauge-fixing surface
$\Sigma = \{\chi = 0\}$. -/
theorem o3Chi_basePoint : o3GaugeSlice.chi (coordP o3BasePoint) = 0 := by
  rw [coordP_o3BasePoint]
  ext α
  fin_cases α <;> simp [o3GaugeSlice, o3Chi]

/-- Orbit metric $d_{\mu\nu}(x_0)$ of `o3GaugeSlice` at `o3BasePoint`. -/
theorem orbitMetric_o3BasePoint :
    orbitMetric o3GaugeSlice o3BasePoint = Matrix.diagonal ![2, 1, 3] := by
  have hP : orbitMetricP o3GaugeSlice o3BasePoint = Matrix.diagonal ![1, 1, 2] := by
    rw [orbitMetricP_def]
    exact o3OrbitMetricPMat_basePoint
  have hV : orbitMetricV o3GaugeSlice o3BasePoint = Matrix.diagonal ![1, 0, 1] := by
    ext μ ν
    simp only [orbitMetricV_apply]
    simp_rw [killingV_o3BasePoint]
    fin_cases μ <;> fin_cases ν <;> simp [Fin.sum_univ_three, o3GaugeSlice, Matrix.one_apply]
  rw [orbitMetric_def, hP, hV]
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp <;> norm_num

/-- Inverse orbit metric $d^{\mu\nu}(x_0)$ of `o3GaugeSlice` at `o3BasePoint`. -/
theorem orbitMetricInv_o3BasePoint :
    orbitMetricInv o3GaugeSlice o3BasePoint = Matrix.diagonal ![1 / 2, 1, 1 / 3] := by
  rw [orbitMetricInv_def, orbitMetric_o3BasePoint]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- At `o3BasePoint`, the closed-form scalar curvature $R_{\mathcal G}$ of the $O(3)$ orbit is
nonzero (specifically $-2/3 \ne 0$). -/
theorem o3_orbitScalarCurvClosed_ne_zero :
    orbitScalarCurvClosed o3GaugeSlice.basis
      (orbitMetric o3GaugeSlice o3BasePoint)
      (orbitMetricInv o3GaugeSlice o3BasePoint) ≠ 0 := by
  have hval : orbitScalarCurvClosed o3GaugeSlice.basis
      (orbitMetric o3GaugeSlice o3BasePoint)
      (orbitMetricInv o3GaugeSlice o3BasePoint) = -(2 / 3 : ℝ) := by
    rw [orbitScalarCurvClosed_def, orbitMetric_o3BasePoint, orbitMetricInv_o3BasePoint]
    change (1 / 2 : ℝ) *
        (∑ μ : Fin 3, ∑ ν : Fin 3, ∑ σ : Fin 3, ∑ α : Fin 3,
          Matrix.diagonal ![1 / 2, 1, 1 / 3] μ ν *
            structConst o3Basis σ μ α * structConst o3Basis α ν σ) +
      (1 / 4 : ℝ) *
        (∑ μ : Fin 3, ∑ σ : Fin 3, ∑ α : Fin 3, ∑ β : Fin 3, ∑ ε : Fin 3, ∑ ν : Fin 3,
          Matrix.diagonal ![2, 1, 3] μ σ *
            Matrix.diagonal ![1 / 2, 1, 1 / 3] α β *
            Matrix.diagonal ![1 / 2, 1, 1 / 3] ε ν *
            structConst o3Basis μ ε α * structConst o3Basis σ ν β) = -(2 / 3 : ℝ)
    simp only [Matrix.diagonal_apply, structConst_o3Basis_eq_o3Eps, o3Eps, Fin.sum_univ_three]
    norm_num
  rw [hval]
  norm_num

/-- Explicit gauge-fixing gradient $\chi^\alpha_A(x)$ for `o3GaugeSlice`. -/
theorem chiGrad_o3 (x : CoordSpace 6 3) (α : Fin 3) (A : Fin 6) :
    chiGrad o3GaugeSlice x α A =
      match α with
      | 0 => if A = 5 then 1 else if A = 0 then -coordP x 0 else 0
      | 1 => if A = 2 then 1 else 0
      | 2 => if A = 1 then 1 else 0 := by
  rw [chiGrad_eq_pderiv_coordP]
  fin_cases α
  · exact pderiv_o3Chi_zero A (coordP x)
  · exact pderiv_o3Chi_one A (coordP x)
  · exact pderiv_o3Chi_two A (coordP x)

private theorem fpMatrix_o3_eq (x : CoordSpace 6 3) :
    fpMatrix o3GaugeSlice x = o3FpMat (coordP x) := by
  ext α μ
  rw [fpMatrix_apply, o3FpMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [chiGrad_eq_pderiv_coordP]
  rfl

/-- Inverse Faddeev–Popov matrix $\Phi^{-1}(x_0)$ of `o3GaugeSlice` at `o3BasePoint`. -/
theorem fpMatrixInv_o3BasePoint :
    fpMatrixInv o3GaugeSlice o3BasePoint = Matrix.diagonal ![-1, 1, -1] := by
  rw [fpMatrixInv_def, fpMatrix_o3_eq, o3FpMat_basePoint]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- $\Lambda^\nu_E(x_0)$ entries of `o3GaugeSlice` at `o3BasePoint`. -/
theorem lambdaMat_o3BasePoint (ν : Fin 3) (E : Fin 6) :
    lambdaMat o3GaugeSlice o3BasePoint ν E =
      match ν with
      | 0 => if E = 5 then -1 else if E = 0 then 1 else 0
      | 1 => if E = 2 then 1 else 0
      | 2 => if E = 1 then -1 else 0 := by
  rw [lambdaMat_def, fpMatrixInv_o3BasePoint]
  simp only [chiGrad_o3, coordP_o3BasePoint, Matrix.diagonal_apply]
  fin_cases ν <;> fin_cases E <;> simp

/-- $\mathcal P\text{–}\mathcal P$ block of `projN o3GaugeSlice o3BasePoint`. -/
theorem projN_o3BasePoint_inl_inl (A B : Fin 6) :
    projN o3GaugeSlice o3BasePoint (Sum.inl A) (Sum.inl B) =
      if (A = 0 ∧ B = 0) ∨ (A = 3 ∧ B = 1) ∨ (A = 3 ∧ B = 3) ∨
         (A = 4 ∧ B = 4) ∨ (A = 5 ∧ B = 0) then 1 else 0 := by
  rw [projN_inl_inl]
  change (if A = B then (1 : ℝ) else 0) -
    ∑ α : Fin 3, o3KillingP α (coordP o3BasePoint) A *
      lambdaMat o3GaugeSlice o3BasePoint α B = _
  simp only [o3KillingP_basePoint, lambdaMat_o3BasePoint]
  fin_cases A <;> fin_cases B <;> simp [Fin.sum_univ_three]

/-- $\mathcal V\text{–}\mathcal P$ block of `projN o3GaugeSlice o3BasePoint`. -/
theorem projN_o3BasePoint_inr_inl (a : Fin 3) (B : Fin 6) :
    projN o3GaugeSlice o3BasePoint (Sum.inr a) (Sum.inl B) =
      if (a = 0 ∧ B = 1) ∨ (a = 2 ∧ B = 0) then 1
      else if a = 2 ∧ B = 5 then -1
      else 0 := by
  rw [projN_inr_inl]
  simp only [killingV_o3BasePoint, lambdaMat_o3BasePoint]
  fin_cases a <;> fin_cases B <;> simp [Fin.sum_univ_three]

/-- Row $0$ (`Sum.inl 0`) of `horizMetricInv o3GaugeSlice o3BasePoint`. -/
theorem horizMetricInv_o3BasePoint_zero (J : Idx 6 3) :
    horizMetricInv o3GaugeSlice o3BasePoint (Sum.inl 0) J =
      if J = Sum.inl 0 ∨ J = Sum.inl 5 ∨ J = Sum.inr 2 then 1 else 0 := by
  rw [horizMetricInv_apply]
  simp only [Fintype.sum_sum_type, metricFullInv_inl_inl, metricFullInv_inl_inr,
    metricFullInv_inr_inl, metricFullInv_inr_inr, projN_inl_inr, mul_zero, zero_mul, add_zero,
    Finset.sum_const_zero]
  have hm : (o3GaugeSlice.metricP (coordP o3BasePoint))⁻¹ = 1 := by simp [o3GaugeSlice]
  rw [hm]
  cases J with
  | inl B =>
    simp only [projN_o3BasePoint_inl_inl, Matrix.one_apply]
    fin_cases B <;> simp [Fin.sum_univ_six]
  | inr b =>
    simp only [projN_o3BasePoint_inl_inl, projN_o3BasePoint_inr_inl, Matrix.one_apply]
    fin_cases b <;> simp [Fin.sum_univ_six]

/-- Row $5$ (`Sum.inl 5`) of `horizMetricInv o3GaugeSlice o3BasePoint`. -/
theorem horizMetricInv_o3BasePoint_five (J : Idx 6 3) :
    horizMetricInv o3GaugeSlice o3BasePoint (Sum.inl 5) J =
      if J = Sum.inl 0 ∨ J = Sum.inl 5 ∨ J = Sum.inr 2 then 1 else 0 := by
  rw [horizMetricInv_apply]
  simp only [Fintype.sum_sum_type, metricFullInv_inl_inl, metricFullInv_inl_inr,
    metricFullInv_inr_inl, metricFullInv_inr_inr, projN_inl_inr, mul_zero, zero_mul, add_zero,
    Finset.sum_const_zero]
  have hm : (o3GaugeSlice.metricP (coordP o3BasePoint))⁻¹ = 1 := by simp [o3GaugeSlice]
  rw [hm]
  cases J with
  | inl B =>
    simp only [projN_o3BasePoint_inl_inl, Matrix.one_apply]
    fin_cases B <;> simp [Fin.sum_univ_six]
  | inr b =>
    simp only [projN_o3BasePoint_inl_inl, projN_o3BasePoint_inr_inl, Matrix.one_apply]
    fin_cases b <;> simp [Fin.sum_univ_six]

/-- At `o3BasePoint`, the mixed $\mathcal P\text{–}\mathcal V$ component $h^{u_1, f_3}(x_0)$ of
`horizMetricInv` is nonzero (specifically $+1 \ne 0$). -/
theorem o3_horizMetricInv_mixed_ne_zero :
    horizMetricInv o3GaugeSlice o3BasePoint (Sum.inl 0) (Sum.inr 2) ≠ 0 := by
  rw [horizMetricInv_o3BasePoint_zero]
  simp

/-! ### 4. Exact derivatives at `o3BasePoint` and compiling counterexample to eq. line 1332 -/

/-- Smoothness of `killingFull o3GaugeSlice μ · A` on all of `CoordSpace 6 3`. -/
theorem contDiff_killingFull_o3 {n : WithTop ℕ∞} (μ : Fin 3) (A : Idx 6 3) :
    ContDiff ℝ n (fun y ↦ killingFull o3GaugeSlice μ y A) := by
  cases A with
  | inl B =>
    have heq : (fun y : CoordSpace 6 3 ↦ killingFull o3GaugeSlice μ y (Sum.inl B)) =
        (fun Q ↦ o3KillingP μ Q B) ∘ coordP := by ext y; simp [o3GaugeSlice]
    rw [heq]; exact (contDiff_o3KillingP μ B).comp contDiff_coordP
  | inr b =>
    have heq : (fun y : CoordSpace 6 3 ↦ killingFull o3GaugeSlice μ y (Sum.inr b)) =
        (fun f ↦ killingV o3GaugeSlice μ f b) ∘ coordV := by ext y; simp
    rw [heq]; exact (contDiff_killingV o3GaugeSlice μ b).comp contDiff_coordV

/-- Differentiability of `killingFull o3GaugeSlice μ · A` at any point. -/
theorem differentiableAt_killingFull_o3 (μ : Fin 3) (A : Idx 6 3) (x : CoordSpace 6 3) :
    DifferentiableAt ℝ (fun y ↦ killingFull o3GaugeSlice μ y A) x :=
  ((contDiff_killingFull_o3 (n := 1) μ A).contDiffAt).differentiableAt one_ne_zero

/-- Evaluation of `killingFull o3GaugeSlice` at `o3BasePoint`. -/
theorem killingFull_o3BasePoint (μ : Fin 3) (A : Idx 6 3) :
    killingFull o3GaugeSlice μ o3BasePoint A =
      match μ, A with
      | 0, Sum.inl 5 => -1
      | 0, Sum.inr 2 => -1
      | 1, Sum.inl 2 => 1
      | 2, Sum.inl 1 => -1
      | 2, Sum.inl 3 => 1
      | 2, Sum.inr 0 => 1
      | _, _ => 0 := by
  cases A with
  | inl B =>
    rw [killingFull_inl]
    change o3KillingP μ (coordP o3BasePoint) B = _
    rw [o3KillingP_basePoint]
    fin_cases μ <;> fin_cases B <;> simp
  | inr b =>
    rw [killingFull_inr, killingV_o3BasePoint]
    fin_cases μ <;> fin_cases b <;> simp

private theorem pderiv_killingFull_o3_zero (I : Idx 6 3) (μ : Fin 3) :
    pderiv I (fun y ↦ killingFull o3GaugeSlice μ y (Sum.inl 0)) o3BasePoint =
      if (μ = 1 ∧ I = Sum.inl 2) then -1
      else if (μ = 2 ∧ I = Sum.inl 1) then 1
      else 0 := by
  have heq : (fun y ↦ killingFull o3GaugeSlice μ y (Sum.inl 0)) =
      fun y ↦ match μ with
        | 0 => 0
        | 1 => -y (Sum.inl 2)
        | 2 => y (Sum.inl 1) := by
    ext y; rw [killingFull_inl]
    change o3KillingP μ (coordP y) 0 = _
    rw [o3KillingP_apply_explicit]
    fin_cases μ <;> simp
  rw [heq]
  fin_cases μ
  · simp
  · change pderiv I (fun y : CoordSpace 6 3 ↦ -y (Sum.inl 2)) o3BasePoint = _
    rw [pderiv_neg, pderiv_coord]
    cases I with
    | inl A => fin_cases A <;> simp
    | inr a => fin_cases a <;> simp
  · change pderiv I (fun y : CoordSpace 6 3 ↦ y (Sum.inl 1)) o3BasePoint = _
    rw [pderiv_coord]
    cases I with
    | inl A => fin_cases A <;> simp
    | inr a => fin_cases a <;> simp

private theorem contDiff_fpMatrix_o3 (α μ : Fin 3) :
    ContDiff ℝ 1 (fun y ↦ fpMatrix o3GaugeSlice y α μ) := by
  have hcd : ContDiff ℝ 1 (fun Q : Fin 6 → ℝ ↦ o3FpMat Q α μ) := by
    simp only [o3FpMat, Matrix.of_apply]
    exact ContDiff.sum fun A _ ↦
      (contDiff_o3KillingP (n := 1) μ A).mul (contDiff_o3ChiGrad (n := 1) α A)
  have heq : (fun y ↦ fpMatrix o3GaugeSlice y α μ) = (fun Q ↦ o3FpMat Q α μ) ∘ coordP := by
    ext y; rw [fpMatrix_o3_eq]; rfl
  rw [heq]; exact hcd.comp contDiff_coordP

private theorem differentiableAt_fpMatrixInv_o3BasePoint (ν μ : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ fpMatrixInv o3GaugeSlice y ν μ) o3BasePoint := by
  have heq : (fun y ↦ fpMatrixInv o3GaugeSlice y ν μ) =
      fun y ↦ (fpMatrix o3GaugeSlice y)⁻¹ ν μ := by ext y; rw [fpMatrixInv_def]
  rw [heq]
  exact differentiableAt_of_contDiffOn (isOpen_fullDomain o3GaugeSlice) one_ne_zero
    (contDiffOn_matrix_inv_entry
      (fun i j ↦ (contDiff_fpMatrix_o3 i j).contDiffOn)
      (fun _ hz ↦ isUnit_fpMatrix_at o3GaugeSlice ((mem_fullDomain o3GaugeSlice _).mp hz)) ν μ)
    o3BasePoint_mem_fullDomain

private theorem pderiv_fpMatrix_u1_basePoint (k l : Fin 3) :
    pderiv (Sum.inl 0) (fun y ↦ fpMatrix o3GaugeSlice y k l) o3BasePoint =
      if (k = 1 ∧ l = 1) then 1
      else if (k = 2 ∧ l = 2) then -1
      else 0 := by
  have heq : (fun y ↦ fpMatrix o3GaugeSlice y k l) = fun y ↦ o3FpMat (coordP y) k l := by
    ext y; exact congrFun (congrFun (fpMatrix_o3_eq y) k) l
  rw [heq, pderiv_comp_coordP_inl 0 (fun Q ↦ o3FpMat Q k l) o3BasePoint, coordP_o3BasePoint]
  have hmat : (fun Q : Fin 6 → ℝ ↦ o3FpMat Q k l) = fun Q ↦
      match k, l with
      | 0, 0 => -Q 4
      | 0, 1 => Q 3 + Q 0 * Q 2
      | 0, 2 => -Q 0 * Q 1
      | 1, 0 => -Q 1
      | 1, 1 => Q 0
      | 1, 2 => 0
      | 2, 0 => Q 2
      | 2, 1 => 0
      | 2, 2 => -Q 0 := by
    ext Q
    simp only [o3FpMat, Matrix.of_apply]
    fin_cases k <;> fin_cases l <;> dsimp
    · simp_rw [pderiv_o3Chi_zero, o3KillingP_apply_explicit]; simp [Fin.sum_univ_six]
    · simp_rw [pderiv_o3Chi_zero, o3KillingP_apply_explicit]; simp [Fin.sum_univ_six]; ring
    · simp_rw [pderiv_o3Chi_zero, o3KillingP_apply_explicit]; simp [Fin.sum_univ_six]; ring
    · simp_rw [pderiv_o3Chi_one, o3KillingP_apply_explicit]; simp
    · simp_rw [pderiv_o3Chi_one, o3KillingP_apply_explicit]; simp
    · simp_rw [pderiv_o3Chi_one, o3KillingP_apply_explicit]; simp
    · simp_rw [pderiv_o3Chi_two, o3KillingP_apply_explicit]; simp
    · simp_rw [pderiv_o3Chi_two, o3KillingP_apply_explicit]; simp
    · simp_rw [pderiv_o3Chi_two, o3KillingP_apply_explicit]; simp
  rw [hmat]
  fin_cases k <;> fin_cases l <;> dsimp
  · change pderiv 0 (fun Q : Fin 6 → ℝ ↦ -Q 4) ![1, 0, 0, 0, 1, 0] = _; rw [pderiv_neg]; simp
  · change pderiv 0 (fun Q : Fin 6 → ℝ ↦ Q 3 + Q 0 * Q 2) ![1, 0, 0, 0, 1, 0] = _
    rw [pderiv_add 0 (differentiableAt_apply 3 _)
      ((differentiableAt_apply 0 _).mul (differentiableAt_apply 2 _)),
      pderiv_mul 0 (differentiableAt_apply 0 _) (differentiableAt_apply 2 _)]
    simp
  · rw [show (fun Q : Fin 6 → ℝ ↦ -Q 0 * Q 1) = fun Q ↦ -(Q 0 * Q 1) from by ext Q; ring]
    rw [pderiv_neg, pderiv_mul 0 (differentiableAt_apply 0 _) (differentiableAt_apply 1 _)]
    simp
  · change pderiv 0 (fun Q : Fin 6 → ℝ ↦ -Q 1) ![1, 0, 0, 0, 1, 0] = _; rw [pderiv_neg]; simp
  · change pderiv 0 (fun Q : Fin 6 → ℝ ↦ Q 0) ![1, 0, 0, 0, 1, 0] = _; simp
  · change pderiv 0 (fun _ : Fin 6 → ℝ ↦ (0 : ℝ)) ![1, 0, 0, 0, 1, 0] = _; simp
  · change pderiv 0 (fun Q : Fin 6 → ℝ ↦ Q 2) ![1, 0, 0, 0, 1, 0] = _; simp
  · change pderiv 0 (fun _ : Fin 6 → ℝ ↦ (0 : ℝ)) ![1, 0, 0, 0, 1, 0] = _; simp
  · change pderiv 0 (fun Q : Fin 6 → ℝ ↦ -Q 0) ![1, 0, 0, 0, 1, 0] = _; rw [pderiv_neg]; simp

private theorem pderiv_fpMatrixInv_u1_basePoint (ν μ : Fin 3) :
    pderiv (Sum.inl 0) (fun y ↦ fpMatrixInv o3GaugeSlice y ν μ) o3BasePoint =
      if (ν = 1 ∧ μ = 1) then -1
      else if (ν = 2 ∧ μ = 2) then 1
      else 0 := by
  have heq : (fun y ↦ fpMatrixInv o3GaugeSlice y ν μ) =
      fun y ↦ (fpMatrix o3GaugeSlice y)⁻¹ ν μ := by ext y; rw [fpMatrixInv_def]
  have hx : coordP o3BasePoint ∈ o3GaugeSlice.domain :=
    (mem_fullDomain o3GaugeSlice o3BasePoint).mp o3BasePoint_mem_fullDomain
  rw [heq, pderiv_matrix_inv
    (fun i j ↦ (contDiff_fpMatrix_o3 i j).contDiffAt.differentiableAt one_ne_zero)
    (isUnit_fpMatrix_at o3GaugeSlice hx) (Sum.inl 0) ν μ]
  have hinv : (fpMatrix o3GaugeSlice o3BasePoint)⁻¹ = Matrix.diagonal ![-1, 1, -1] := by
    rw [← fpMatrixInv_def, fpMatrixInv_o3BasePoint]
  rw [hinv]
  simp only [pderiv_fpMatrix_u1_basePoint, Matrix.diagonal_apply]
  fin_cases ν <;> fin_cases μ <;> simp

private theorem contDiff_chiGradFull_o3 (α : Fin 3) (B : Idx 6 3) :
    ContDiff ℝ 1 (fun y ↦ chiGradFull o3GaugeSlice y α B) := by
  cases B with
  | inl E =>
    have heq : (fun y ↦ chiGradFull o3GaugeSlice y α (Sum.inl E)) =
        (fun Q ↦ pderiv E (fun Q' ↦ o3Chi Q' α) Q) ∘ coordP := by
      ext y; rw [chiGradFull_inl, chiGrad_eq_pderiv_coordP]; rfl
    rw [heq]; exact (contDiff_o3ChiGrad (n := 1) α E).comp contDiff_coordP
  | inr b =>
    have heq : (fun y ↦ chiGradFull o3GaugeSlice y α (Sum.inr b)) = fun _ ↦ 0 := by ext y; simp
    rw [heq]; exact contDiff_const

private theorem pderiv_chiGradFull_u1_basePoint (α : Fin 3) (B : Idx 6 3) :
    pderiv (Sum.inl 0) (fun y ↦ chiGradFull o3GaugeSlice y α B) o3BasePoint =
      if α = 0 ∧ B = Sum.inl 0 then -1 else 0 := by
  cases B with
  | inl E =>
    have heq : (fun y ↦ chiGradFull o3GaugeSlice y α (Sum.inl E)) =
        fun y ↦ chiGrad o3GaugeSlice y α E := by ext y; simp
    rw [heq]
    simp only [chiGrad_o3]
    fin_cases α <;> dsimp
    · fin_cases E <;> dsimp <;> simp [coordP_apply, pderiv_neg]
    · fin_cases E <;> dsimp <;> simp
    · fin_cases E <;> dsimp <;> simp
  | inr b =>
    have heq : (fun y ↦ chiGradFull o3GaugeSlice y α (Sum.inr b)) = fun _ ↦ 0 := by ext y; simp
    rw [heq]; simp

private theorem differentiableAt_lambdaFull_o3BasePoint (ν : Fin 3) (B : Idx 6 3) :
    DifferentiableAt ℝ (fun y ↦ lambdaFull o3GaugeSlice y ν B) o3BasePoint := by
  cases B with
  | inl E =>
    have heq : (fun y ↦ lambdaFull o3GaugeSlice y ν (Sum.inl E)) =
        fun y ↦ ∑ μ : Fin 3, fpMatrixInv o3GaugeSlice y ν μ *
          chiGradFull o3GaugeSlice y μ (Sum.inl E) := by
      ext y; rw [lambdaFull_inl, lambdaMat_def]; simp
    rw [heq]
    exact DifferentiableAt.fun_sum fun μ _ ↦ (differentiableAt_fpMatrixInv_o3BasePoint ν μ).mul
      ((contDiff_chiGradFull_o3 μ (Sum.inl E)).contDiffAt.differentiableAt one_ne_zero)
  | inr b =>
    have heq : (fun y ↦ lambdaFull o3GaugeSlice y ν (Sum.inr b)) = fun _ ↦ 0 := by ext y; simp
    rw [heq]; exact differentiableAt_const 0

private theorem pderiv_lambdaFull_u1_basePoint (ν : Fin 3) (B : Idx 6 3) :
    pderiv (Sum.inl 0) (fun y ↦ lambdaFull o3GaugeSlice y ν B) o3BasePoint =
      if ν = 0 ∧ B = Sum.inl 0 then 1
      else if ν = 1 ∧ B = Sum.inl 2 then -1
      else if ν = 2 ∧ B = Sum.inl 1 then 1
      else 0 := by
  cases B with
  | inl E =>
    have heq : (fun y ↦ lambdaFull o3GaugeSlice y ν (Sum.inl E)) =
        fun y ↦ ∑ μ : Fin 3, fpMatrixInv o3GaugeSlice y ν μ *
          chiGradFull o3GaugeSlice y μ (Sum.inl E) := by
      ext y; rw [lambdaFull_inl, lambdaMat_def]; simp
    rw [heq, pderiv_sum Finset.univ (Sum.inl 0)
      (φ := fun μ y ↦ fpMatrixInv o3GaugeSlice y ν μ * chiGradFull o3GaugeSlice y μ (Sum.inl E))
      (fun μ _ ↦ (differentiableAt_fpMatrixInv_o3BasePoint ν μ).mul
        ((contDiff_chiGradFull_o3 μ (Sum.inl E)).contDiffAt.differentiableAt one_ne_zero))]
    have hterm : ∀ μ : Fin 3,
        pderiv (Sum.inl 0) (fun y ↦ fpMatrixInv o3GaugeSlice y ν μ *
          chiGradFull o3GaugeSlice y μ (Sum.inl E)) o3BasePoint =
        pderiv (Sum.inl 0) (fun y ↦ fpMatrixInv o3GaugeSlice y ν μ) o3BasePoint *
          chiGrad o3GaugeSlice o3BasePoint μ E +
        fpMatrixInv o3GaugeSlice o3BasePoint ν μ *
          pderiv (Sum.inl 0) (fun y ↦ chiGradFull o3GaugeSlice y μ (Sum.inl E)) o3BasePoint :=
      fun μ ↦ by
        rw [pderiv_mul (Sum.inl 0) (differentiableAt_fpMatrixInv_o3BasePoint ν μ)
          ((contDiff_chiGradFull_o3 μ (Sum.inl E)).contDiffAt.differentiableAt one_ne_zero),
          chiGradFull_inl]
    simp_rw [hterm, pderiv_fpMatrixInv_u1_basePoint, fpMatrixInv_o3BasePoint,
      pderiv_chiGradFull_u1_basePoint, chiGrad_o3, coordP_o3BasePoint, Matrix.diagonal_apply]
    fin_cases ν <;> fin_cases E <;> simp [Fin.sum_univ_three]
  | inr b =>
    have heq : (fun y ↦ lambdaFull o3GaugeSlice y ν (Sum.inr b)) = fun _ ↦ 0 := by ext y; simp
    rw [heq]
    fin_cases ν <;> fin_cases b <;> simp

private theorem differentiableAt_projN_o3BasePoint (A B : Idx 6 3) :
    DifferentiableAt ℝ (fun y ↦ projN o3GaugeSlice y A B) o3BasePoint := by
  have heq : (fun y ↦ projN o3GaugeSlice y A B) = fun y ↦
      (if A = B then 1 else 0) -
        ∑ α : Fin 3, killingFull o3GaugeSlice α y A * lambdaFull o3GaugeSlice y α B :=
    funext fun y ↦ projN_apply o3GaugeSlice y A B
  rw [heq]
  exact (differentiableAt_const _).sub (DifferentiableAt.fun_sum fun α _ ↦
    (differentiableAt_killingFull_o3 α A o3BasePoint).fun_mul
      (differentiableAt_lambdaFull_o3BasePoint α B))

private theorem pderiv_killingFull_u1_five (α : Fin 3) :
    pderiv (Sum.inl 0) (fun y ↦ killingFull o3GaugeSlice α y (Sum.inl 5)) o3BasePoint = 0 := by
  have heq : (fun y ↦ killingFull o3GaugeSlice α y (Sum.inl 5)) =
      fun y ↦ match α with
        | 0 => -y (Sum.inl 4)
        | 1 => y (Sum.inl 3)
        | 2 => 0 := by
    ext y; rw [killingFull_inl]
    change o3KillingP α (coordP y) 5 = _
    rw [o3KillingP_apply_explicit]
    fin_cases α <;> simp
  rw [heq]
  fin_cases α
  · change pderiv (Sum.inl 0) (fun y : CoordSpace 6 3 ↦ -y (Sum.inl 4)) o3BasePoint = 0
    rw [pderiv_neg]; simp
  · change pderiv (Sum.inl 0) (fun y : CoordSpace 6 3 ↦ y (Sum.inl 3)) o3BasePoint = 0; simp
  · simp

private theorem pderiv_projN_u1_five (E : Idx 6 3) :
    pderiv (Sum.inl 0) (fun y ↦ projN o3GaugeSlice y (Sum.inl 5) E) o3BasePoint =
      if E = Sum.inl 0 then 1 else 0 := by
  have heq : (fun y ↦ projN o3GaugeSlice y (Sum.inl 5) E) = fun y ↦
      (if (Sum.inl 5 : Idx 6 3) = E then 1 else 0) -
        ∑ α : Fin 3, killingFull o3GaugeSlice α y (Sum.inl 5) * lambdaFull o3GaugeSlice y α E :=
    funext fun y ↦ projN_apply o3GaugeSlice y (Sum.inl 5) E
  rw [heq, pderiv_sub (Sum.inl 0) (differentiableAt_const _)
    (DifferentiableAt.fun_sum fun α _ ↦
      (differentiableAt_killingFull_o3 α (Sum.inl 5) o3BasePoint).fun_mul
        (differentiableAt_lambdaFull_o3BasePoint α E)),
    pderiv_const, zero_sub,
    pderiv_sum Finset.univ (Sum.inl 0)
      (φ := fun α y ↦ killingFull o3GaugeSlice α y (Sum.inl 5) * lambdaFull o3GaugeSlice y α E)
      (fun α _ ↦ (differentiableAt_killingFull_o3 α (Sum.inl 5) o3BasePoint).mul
        (differentiableAt_lambdaFull_o3BasePoint α E))]
  have hterm : ∀ α : Fin 3,
      pderiv (Sum.inl 0)
        (fun y ↦ killingFull o3GaugeSlice α y (Sum.inl 5) * lambdaFull o3GaugeSlice y α E)
        o3BasePoint =
      killingFull o3GaugeSlice α o3BasePoint (Sum.inl 5) *
        pderiv (Sum.inl 0) (fun y ↦ lambdaFull o3GaugeSlice y α E) o3BasePoint := fun α ↦ by
    rw [pderiv_mul (Sum.inl 0) (differentiableAt_killingFull_o3 α (Sum.inl 5) o3BasePoint)
      (differentiableAt_lambdaFull_o3BasePoint α E), pderiv_killingFull_u1_five α, zero_mul,
      zero_add]
  simp_rw [hterm, killingFull_o3BasePoint, pderiv_lambdaFull_u1_basePoint]
  cases E with
  | inl B => fin_cases B <;> simp
  | inr b => fin_cases b <;> simp

private theorem pderiv_projN_u1_zero (E : Idx 6 3) :
    pderiv (Sum.inl 0) (fun y ↦ projN o3GaugeSlice y (Sum.inl 0) E) o3BasePoint = 0 := by
  have heq : (fun y ↦ projN o3GaugeSlice y (Sum.inl 0) E) = fun y ↦
      (if (Sum.inl 0 : Idx 6 3) = E then 1 else 0) -
        ∑ α : Fin 3, killingFull o3GaugeSlice α y (Sum.inl 0) * lambdaFull o3GaugeSlice y α E :=
    funext fun y ↦ projN_apply o3GaugeSlice y (Sum.inl 0) E
  rw [heq, pderiv_sub (Sum.inl 0) (differentiableAt_const _)
    (DifferentiableAt.fun_sum fun α _ ↦
      (differentiableAt_killingFull_o3 α (Sum.inl 0) o3BasePoint).fun_mul
        (differentiableAt_lambdaFull_o3BasePoint α E)),
    pderiv_const, zero_sub,
    pderiv_sum Finset.univ (Sum.inl 0)
      (φ := fun α y ↦ killingFull o3GaugeSlice α y (Sum.inl 0) * lambdaFull o3GaugeSlice y α E)
      (fun α _ ↦ (differentiableAt_killingFull_o3 α (Sum.inl 0) o3BasePoint).mul
        (differentiableAt_lambdaFull_o3BasePoint α E))]
  have hterm : ∀ α : Fin 3,
      pderiv (Sum.inl 0)
        (fun y ↦ killingFull o3GaugeSlice α y (Sum.inl 0) * lambdaFull o3GaugeSlice y α E)
        o3BasePoint = 0 := fun α ↦ by
    rw [pderiv_mul (Sum.inl 0) (differentiableAt_killingFull_o3 α (Sum.inl 0) o3BasePoint)
      (differentiableAt_lambdaFull_o3BasePoint α E),
      pderiv_killingFull_o3_zero (Sum.inl 0) α, killingFull_o3BasePoint]
    fin_cases α <;> simp
  simp_rw [hterm]
  simp

/-- At `o3BasePoint`, the curved gauge slice produces a nonzero projector derivative
$\partial_{u_1} N^{v_3}_{u_1}(x_0) = 1 \ne 0$. -/
theorem o3_pderiv_projN_ne_zero :
    pderiv (Sum.inl 0) (fun y ↦ projN o3GaugeSlice y (Sum.inl 5) (Sum.inl 0)) o3BasePoint ≠ 0 := by
  rw [pderiv_projN_u1_five]
  simp

private theorem pderiv_horizMetricInv_u1_five_zero :
    pderiv (Sum.inl 0)
      (fun y ↦ horizMetricInv o3GaugeSlice y (Sum.inl 5) (Sum.inl 0)) o3BasePoint = 1 := by
  have heq : (fun y ↦ horizMetricInv o3GaugeSlice y (Sum.inl 5) (Sum.inl 0)) =
      fun y ↦ ∑ E : Idx 6 3,
        projN o3GaugeSlice y (Sum.inl 5) E * projN o3GaugeSlice y (Sum.inl 0) E := by
    ext y
    rw [horizMetricInv_apply]
    have hm : ∀ E F : Idx 6 3, metricFullInv o3GaugeSlice y E F = if E = F then 1 else 0 := by
      intro E F
      cases E <;> cases F <;> simp [o3GaugeSlice, Matrix.one_apply]
    simp_rw [hm]
    simp
  rw [heq, pderiv_sum Finset.univ (Sum.inl 0)
    (φ := fun E y ↦ projN o3GaugeSlice y (Sum.inl 5) E * projN o3GaugeSlice y (Sum.inl 0) E)
    (fun E _ ↦ (differentiableAt_projN_o3BasePoint (Sum.inl 5) E).mul
      (differentiableAt_projN_o3BasePoint (Sum.inl 0) E))]
  have hterm : ∀ E : Idx 6 3,
      pderiv (Sum.inl 0)
        (fun y ↦ projN o3GaugeSlice y (Sum.inl 5) E * projN o3GaugeSlice y (Sum.inl 0) E)
        o3BasePoint =
      pderiv (Sum.inl 0) (fun y ↦ projN o3GaugeSlice y (Sum.inl 5) E) o3BasePoint *
        projN o3GaugeSlice o3BasePoint (Sum.inl 0) E := fun E ↦ by
    rw [pderiv_mul (Sum.inl 0) (differentiableAt_projN_o3BasePoint (Sum.inl 5) E)
      (differentiableAt_projN_o3BasePoint (Sum.inl 0) E), pderiv_projN_u1_zero E, mul_zero,
      add_zero]
  simp_rw [hterm, pderiv_projN_u1_five]
  simp [projN_o3BasePoint_inl_inl]

/-- Differentiability of `orbitMetricInv o3GaugeSlice · α β` at `o3BasePoint`. -/
theorem differentiableAt_orbitMetricInv_o3BasePoint (α β : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ orbitMetricInv o3GaugeSlice y α β) o3BasePoint := by
  have hcd_orb : ∀ i j : Fin 3, ContDiff ℝ 1 (fun y ↦ orbitMetric o3GaugeSlice y i j) :=
    fun i j ↦ by
      have heq : (fun y ↦ orbitMetric o3GaugeSlice y i j) = fun y ↦
          ∑ A : Idx 6 3, ∑ B : Idx 6 3,
            killingFull o3GaugeSlice i y A * (if A = B then (1 : ℝ) else 0) *
              killingFull o3GaugeSlice j y B := by
        ext y; rw [orbitMetric_eq_sum_killingFull]
        refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
        have hm : metricFull o3GaugeSlice y A B = if A = B then 1 else 0 := by
          cases A <;> cases B <;> simp [o3GaugeSlice, Matrix.one_apply]
        rw [hm]
      rw [heq]
      exact ContDiff.sum fun A _ ↦ ContDiff.sum fun B _ ↦
        ((contDiff_killingFull_o3 i A).mul contDiff_const).mul (contDiff_killingFull_o3 j B)
  have heq : (fun y ↦ orbitMetricInv o3GaugeSlice y α β) =
      fun y ↦ (orbitMetric o3GaugeSlice y)⁻¹ α β := by ext y; rw [orbitMetricInv_def]
  rw [heq]
  exact differentiableAt_of_contDiffOn (isOpen_fullDomain o3GaugeSlice) one_ne_zero
    (contDiffOn_matrix_inv_entry
      (fun i j ↦ (hcd_orb i j).contDiffOn)
      (fun _ hz ↦ isUnit_orbitMetric o3GaugeSlice ((mem_fullDomain o3GaugeSlice _).mp hz)) α β)
    o3BasePoint_mem_fullDomain

/-- Explicit entry formula for `horizMetric o3GaugeSlice`. -/
theorem horizMetric_o3_eq (y : CoordSpace 6 3) (A B : Idx 6 3) :
    horizMetric o3GaugeSlice y A B = (if A = B then 1 else 0) -
      ∑ α : Fin 3, ∑ β : Fin 3,
        killingFull o3GaugeSlice α y A * orbitMetricInv o3GaugeSlice y α β *
          killingFull o3GaugeSlice β y B := by
  rw [horizMetric_apply]
  have hm : ∀ I J : Idx 6 3, metricFull o3GaugeSlice y I J = if I = J then 1 else 0 := by
    intro I J; cases I <;> cases J <;> simp [o3GaugeSlice, Matrix.one_apply]
  simp_rw [hm]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  simp

private theorem pderiv_horizMetric_zero_left (I B : Idx 6 3) :
    pderiv I (fun y ↦ horizMetric o3GaugeSlice y (Sum.inl 0) B) o3BasePoint =
      if (I = Sum.inl 2 ∧ B = Sum.inl 2) then 1
      else if I = Sum.inl 1 ∧ (B = Sum.inl 1 ∨ B = Sum.inl 3 ∨ B = Sum.inr 0) then
        if B = Sum.inl 1 then 1 / 3 else -(1 / 3 : ℝ)
      else 0 := by
  have heq : (fun y ↦ horizMetric o3GaugeSlice y (Sum.inl 0) B) = fun y ↦
      (if (Sum.inl 0 : Idx 6 3) = B then 1 else 0) -
        ∑ α : Fin 3, ∑ β : Fin 3,
          killingFull o3GaugeSlice α y (Sum.inl 0) *
            (orbitMetricInv o3GaugeSlice y α β * killingFull o3GaugeSlice β y B) := by
    ext y; rw [horizMetric_o3_eq]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hd_inner : ∀ α β : Fin 3, DifferentiableAt ℝ
      (fun y ↦ orbitMetricInv o3GaugeSlice y α β * killingFull o3GaugeSlice β y B) o3BasePoint :=
    fun α β ↦ (differentiableAt_orbitMetricInv_o3BasePoint α β).fun_mul
      (differentiableAt_killingFull_o3 β B o3BasePoint)
  rw [heq, pderiv_sub I (differentiableAt_const _)
    (DifferentiableAt.fun_sum fun α _ ↦ DifferentiableAt.fun_sum fun β _ ↦
      (differentiableAt_killingFull_o3 α (Sum.inl 0) o3BasePoint).fun_mul (hd_inner α β)),
    pderiv_const, zero_sub,
    pderiv_sum Finset.univ I (φ := fun α y ↦ ∑ β : Fin 3,
      killingFull o3GaugeSlice α y (Sum.inl 0) *
        (orbitMetricInv o3GaugeSlice y α β * killingFull o3GaugeSlice β y B))
      (fun α _ ↦ DifferentiableAt.fun_sum fun β _ ↦
        (differentiableAt_killingFull_o3 α (Sum.inl 0) o3BasePoint).fun_mul (hd_inner α β))]
  have hterm : ∀ α : Fin 3,
      pderiv I (fun y ↦ ∑ β : Fin 3, killingFull o3GaugeSlice α y (Sum.inl 0) *
        (orbitMetricInv o3GaugeSlice y α β * killingFull o3GaugeSlice β y B)) o3BasePoint =
      ∑ β : Fin 3, pderiv I (fun y ↦ killingFull o3GaugeSlice α y (Sum.inl 0)) o3BasePoint *
        (orbitMetricInv o3GaugeSlice o3BasePoint α β *
          killingFull o3GaugeSlice β o3BasePoint B) := fun α ↦ by
    rw [pderiv_sum Finset.univ I (φ := fun β y ↦
      killingFull o3GaugeSlice α y (Sum.inl 0) *
        (orbitMetricInv o3GaugeSlice y α β * killingFull o3GaugeSlice β y B))
      (fun β _ ↦ (differentiableAt_killingFull_o3 α (Sum.inl 0) o3BasePoint).fun_mul
        (hd_inner α β))]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [pderiv_mul I (differentiableAt_killingFull_o3 α (Sum.inl 0) o3BasePoint) (hd_inner α β)]
    have hk0 : killingFull o3GaugeSlice α o3BasePoint (Sum.inl 0) = 0 := by
      rw [killingFull_o3BasePoint]; fin_cases α <;> rfl
    rw [hk0, zero_mul, add_zero]
  simp_rw [hterm, pderiv_killingFull_o3_zero, orbitMetricInv_o3BasePoint, Matrix.diagonal_apply,
    killingFull_o3BasePoint]
  cases I with
  | inl A =>
    cases B with
    | inl C => fin_cases A <;> fin_cases C <;> simp
    | inr c => fin_cases A <;> fin_cases c <;> simp
  | inr a =>
    cases B with
    | inl C => fin_cases a <;> fin_cases C <;> simp
    | inr c => fin_cases a <;> fin_cases c <;> simp

private theorem pderiv_horizMetric_zero_right (I B : Idx 6 3) :
    pderiv I (fun y ↦ horizMetric o3GaugeSlice y B (Sum.inl 0)) o3BasePoint =
      pderiv I (fun y ↦ horizMetric o3GaugeSlice y (Sum.inl 0) B) o3BasePoint := by
  apply pderiv_congr_of_eventuallyEq
  filter_upwards [(isOpen_fullDomain o3GaugeSlice).mem_nhds o3BasePoint_mem_fullDomain] with y hy
  exact horizMetric_symm o3GaugeSlice ((mem_fullDomain o3GaugeSlice y).mp hy) B (Sum.inl 0)

private theorem pderiv_killingFull_u1_five_or_inr2 (β : Fin 3) (C : Idx 6 3)
    (hC : C = Sum.inl 5 ∨ C = Sum.inr 2) :
    pderiv (Sum.inl 0) (fun y ↦ killingFull o3GaugeSlice β y C) o3BasePoint = 0 := by
  rcases hC with rfl | rfl
  · have heq : (fun y ↦ killingFull o3GaugeSlice β y (Sum.inl 5)) =
        fun y ↦ match β with
          | 0 => -y (Sum.inl 4)
          | 1 => y (Sum.inl 3)
          | 2 => 0 := by
      ext y; rw [killingFull_inl]
      change o3KillingP β (coordP y) 5 = _
      rw [o3KillingP_apply_explicit]; fin_cases β <;> simp
    rw [heq]; fin_cases β
    · change pderiv (Sum.inl 0) (fun y : CoordSpace 6 3 ↦ -y (Sum.inl 4)) o3BasePoint = 0
      rw [pderiv_neg]; simp
    · change pderiv (Sum.inl 0) (fun y : CoordSpace 6 3 ↦ y (Sum.inl 3)) o3BasePoint = 0; simp
    · simp
  · have heq : (fun y ↦ killingFull o3GaugeSlice β y (Sum.inr 2)) =
        fun y ↦ match β with
          | 0 => -y (Sum.inr 1)
          | 1 => y (Sum.inr 0)
          | 2 => 0 := by
      ext y; rw [killingFull_inr, killingV_o3_explicit]; fin_cases β <;> simp
    rw [heq]; fin_cases β
    · change pderiv (Sum.inl 0) (fun y : CoordSpace 6 3 ↦ -y (Sum.inr 1)) o3BasePoint = 0
      rw [pderiv_neg]; simp
    · change pderiv (Sum.inl 0) (fun y : CoordSpace 6 3 ↦ y (Sum.inr 0)) o3BasePoint = 0; simp
    · simp

private theorem pderiv_killingFull_0_u1 (A : Idx 6 3) (x : CoordSpace 6 3) :
    pderiv (Sum.inl 0) (fun y ↦ killingFull o3GaugeSlice 0 y A) x = 0 := by
  have hK0 : (fun y ↦ killingFull o3GaugeSlice 0 y A) = fun y ↦ match A with
      | Sum.inl 1 => y (Sum.inl 2)
      | Sum.inl 2 => -y (Sum.inl 1)
      | Sum.inl 4 => y (Sum.inl 5)
      | Sum.inl 5 => -y (Sum.inl 4)
      | Sum.inr 1 => y (Sum.inr 2)
      | Sum.inr 2 => -y (Sum.inr 1)
      | _ => 0 := by
    ext y; cases A with
    | inl i =>
      rw [killingFull_inl]; change o3KillingP 0 (coordP y) i = _
      rw [o3KillingP_apply_explicit]; fin_cases i <;> simp
    | inr a => rw [killingFull_inr, killingV_o3_explicit]; fin_cases a <;> simp
  rw [hK0]
  cases A with
  | inl i => fin_cases i <;> simp [pderiv_neg]
  | inr a => fin_cases a <;> simp [pderiv_neg]

private theorem pderiv_orbitMetric_u1_zero (γ : Fin 3) :
    pderiv (Sum.inl 0) (fun y ↦ orbitMetric o3GaugeSlice y 0 γ) o3BasePoint = 0 := by
  have heq : (fun y ↦ orbitMetric o3GaugeSlice y 0 γ) = fun y ↦
      ∑ A : Idx 6 3, killingFull o3GaugeSlice 0 y A * killingFull o3GaugeSlice γ y A := by
    ext y; rw [orbitMetric_eq_sum_killingFull]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hm : ∀ B : Idx 6 3, metricFull o3GaugeSlice y A B = if A = B then 1 else 0 := by
      intro B; cases A <;> cases B <;> simp [o3GaugeSlice, Matrix.one_apply]
    simp_rw [hm]; simp
  have hprod : ∀ A : Idx 6 3, DifferentiableAt ℝ
      (fun y ↦ killingFull o3GaugeSlice 0 y A * killingFull o3GaugeSlice γ y A) o3BasePoint :=
    fun A ↦ (differentiableAt_killingFull_o3 0 A o3BasePoint).mul
      (differentiableAt_killingFull_o3 γ A o3BasePoint)
  rw [heq, pderiv_sum Finset.univ (Sum.inl 0) (fun A _ ↦ hprod A)]
  refine Finset.sum_eq_zero fun A _ ↦ ?_
  rw [pderiv_mul (Sum.inl 0) (differentiableAt_killingFull_o3 0 A o3BasePoint)
    (differentiableAt_killingFull_o3 γ A o3BasePoint)]
  rw [pderiv_killingFull_0_u1 A o3BasePoint, zero_mul, zero_add]
  by_cases hA : A = Sum.inl 5 ∨ A = Sum.inr 2
  · rw [pderiv_killingFull_u1_five_or_inr2 γ A hA, mul_zero]
  · have hk0 : killingFull o3GaugeSlice 0 o3BasePoint A = 0 := by
      rw [killingFull_o3BasePoint]
      cases A with
      | inl i => fin_cases i <;> simp_all
      | inr a => fin_cases a <;> simp_all
    rw [hk0, zero_mul]

private theorem pderiv_orbitMetricInv_u1_col0 (α : Fin 3) :
    pderiv (Sum.inl 0) (fun y ↦ orbitMetricInv o3GaugeSlice y α 0) o3BasePoint = 0 := by
  have heq : (fun y ↦ orbitMetricInv o3GaugeSlice y α 0) =
      fun y ↦ (orbitMetric o3GaugeSlice y)⁻¹ α 0 := by ext y; rw [orbitMetricInv_def]
  have hcd : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ orbitMetric o3GaugeSlice y i j)
      o3BasePoint := fun i j ↦ by
    have heq' : (fun y ↦ orbitMetric o3GaugeSlice y i j) = fun y ↦
        ∑ A : Idx 6 3, killingFull o3GaugeSlice i y A * killingFull o3GaugeSlice j y A := by
      ext y; rw [orbitMetric_eq_sum_killingFull]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      have hm : ∀ B : Idx 6 3, metricFull o3GaugeSlice y A B = if A = B then 1 else 0 := by
        intro B; cases A <;> cases B <;> simp [o3GaugeSlice, Matrix.one_apply]
      simp_rw [hm]; simp
    rw [heq']
    exact DifferentiableAt.fun_sum fun A _ ↦
      (differentiableAt_killingFull_o3 i A o3BasePoint).mul
        (differentiableAt_killingFull_o3 j A o3BasePoint)
  rw [heq, pderiv_matrix_inv hcd
    (isUnit_orbitMetric o3GaugeSlice ((mem_fullDomain o3GaugeSlice o3BasePoint).mp
      o3BasePoint_mem_fullDomain)) (Sum.inl 0) α 0]
  have hinv : (orbitMetric o3GaugeSlice o3BasePoint)⁻¹ = Matrix.diagonal ![1 / 2, 1, 1 / 3] := by
    rw [← orbitMetricInv_def, orbitMetricInv_o3BasePoint]
  rw [hinv, neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : l = 0
  · subst hl
    have hk0 : pderiv (Sum.inl 0) (fun y ↦ orbitMetric o3GaugeSlice y k 0) o3BasePoint = 0 := by
      have hsym : (fun y ↦ orbitMetric o3GaugeSlice y k 0) =ᶠ[𝓝 o3BasePoint]
          fun y ↦ orbitMetric o3GaugeSlice y 0 k := by
        filter_upwards [(isOpen_fullDomain o3GaugeSlice).mem_nhds o3BasePoint_mem_fullDomain]
          with y hy
        exact orbitMetric_symm o3GaugeSlice ((mem_fullDomain o3GaugeSlice y).mp hy) k 0
      rw [pderiv_congr_of_eventuallyEq (Sum.inl 0) hsym]
      exact pderiv_orbitMetric_u1_zero k
    rw [hk0, mul_zero, zero_mul]
  · simp [Matrix.diagonal_apply, hl]

private theorem pderiv_horizMetric_u1_of_supp (B C : Idx 6 3)
    (hC : C = Sum.inl 5 ∨ C = Sum.inr 2) :
    pderiv (Sum.inl 0) (fun y ↦ horizMetric o3GaugeSlice y B C) o3BasePoint = 0 := by
  have heq : (fun y ↦ horizMetric o3GaugeSlice y B C) = fun y ↦
      (if B = C then 1 else 0) - ∑ α : Fin 3, ∑ β : Fin 3,
        (killingFull o3GaugeSlice α y B * orbitMetricInv o3GaugeSlice y α β) *
          killingFull o3GaugeSlice β y C := by
    ext y; rw [horizMetric_o3_eq]
  have hd_left : ∀ α β : Fin 3, DifferentiableAt ℝ
      (fun y ↦ killingFull o3GaugeSlice α y B * orbitMetricInv o3GaugeSlice y α β) o3BasePoint :=
    fun α β ↦ (differentiableAt_killingFull_o3 α B o3BasePoint).fun_mul
      (differentiableAt_orbitMetricInv_o3BasePoint α β)
  rw [heq, pderiv_sub (Sum.inl 0) (differentiableAt_const _)
    (DifferentiableAt.fun_sum fun α _ ↦ DifferentiableAt.fun_sum fun β _ ↦
      (hd_left α β).fun_mul (differentiableAt_killingFull_o3 β C o3BasePoint)),
    pderiv_const, zero_sub,
    pderiv_sum Finset.univ (Sum.inl 0) (fun α _ ↦ DifferentiableAt.fun_sum fun β _ ↦
      (hd_left α β).fun_mul (differentiableAt_killingFull_o3 β C o3BasePoint)),
    neg_eq_zero]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [pderiv_sum Finset.univ (Sum.inl 0) fun β _ ↦
    (hd_left α β).fun_mul (differentiableAt_killingFull_o3 β C o3BasePoint)]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [pderiv_mul (Sum.inl 0) (hd_left α β) (differentiableAt_killingFull_o3 β C o3BasePoint),
    pderiv_killingFull_u1_five_or_inr2 β C hC, mul_zero, add_zero]
  fin_cases β <;> dsimp
  · rw [pderiv_mul (Sum.inl 0) (differentiableAt_killingFull_o3 α B o3BasePoint)
      (differentiableAt_orbitMetricInv_o3BasePoint α 0),
      pderiv_orbitMetricInv_u1_col0 α, mul_zero, add_zero]
    have hk0 : killingFull o3GaugeSlice 0 o3BasePoint C = -1 := by
      rcases hC with rfl | rfl <;> rw [killingFull_o3BasePoint] <;> rfl
    have hm0 : orbitMetricInv o3GaugeSlice o3BasePoint α 0 = if α = 0 then 1 / 2 else 0 := by
      rw [orbitMetricInv_o3BasePoint, Matrix.diagonal_apply]
      fin_cases α <;> norm_num
    by_cases hα : α = 0
    · subst hα
      rw [pderiv_killingFull_0_u1 B o3BasePoint, zero_mul, zero_mul]
    · simp [hm0, hα]
  · have hk1 : killingFull o3GaugeSlice 1 o3BasePoint C = 0 := by
      rcases hC with rfl | rfl <;> rw [killingFull_o3BasePoint] <;> rfl
    rw [hk1, mul_zero]
  · have hk2 : killingFull o3GaugeSlice 2 o3BasePoint C = 0 := by
      rcases hC with rfl | rfl <;> rw [killingFull_o3BasePoint] <;> rfl
    rw [hk2, mul_zero]

private theorem horizChristoffelLower_o3_vanish_on_supp (B C : Idx 6 3)
    (hC : C = Sum.inl 0 ∨ C = Sum.inl 5 ∨ C = Sum.inr 2) :
    horizChristoffelLower o3GaugeSlice o3BasePoint B (Sum.inl 0) C = 0 := by
  rw [horizChristoffelLower_def]
  rcases hC with rfl | rfl | rfl
  · rw [pderiv_horizMetric_zero_left B (Sum.inl 0), pderiv_horizMetric_zero_right (Sum.inl 0) B,
      pderiv_horizMetric_zero_left (Sum.inl 0) B]
    cases B with
    | inl A => fin_cases A <;> simp
    | inr a => fin_cases a <;> simp
  · rw [pderiv_horizMetric_zero_left B (Sum.inl 5), pderiv_horizMetric_zero_right (Sum.inl 5) B,
      pderiv_horizMetric_zero_left (Sum.inl 5) B,
      pderiv_horizMetric_u1_of_supp B (Sum.inl 5) (Or.inl rfl)]
    cases B with
    | inl A => fin_cases A <;> simp
    | inr a => fin_cases a <;> simp
  · rw [pderiv_horizMetric_zero_left B (Sum.inr 2), pderiv_horizMetric_zero_right (Sum.inr 2) B,
      pderiv_horizMetric_zero_left (Sum.inr 2) B,
      pderiv_horizMetric_u1_of_supp B (Sum.inr 2) (Or.inr rfl)]
    cases B with
    | inl A => fin_cases A <;> simp
    | inr a => fin_cases a <;> simp

private theorem horizChristoffel_o3_zero_eq_zero (B : Idx 6 3) :
    horizChristoffel o3GaugeSlice o3BasePoint (Sum.inl 0) B (Sum.inl 0) = 0 := by
  rw [horizChristoffel_def]
  refine Finset.sum_eq_zero fun C _ ↦ ?_
  rw [horizMetricInv_o3BasePoint_zero C]
  by_cases hC : C = Sum.inl 0 ∨ C = Sum.inl 5 ∨ C = Sum.inr 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hC).elim), horizChristoffelLower_o3_vanish_on_supp B C hC,
      mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hC h).elim), zero_mul]

private theorem horizChristoffel_o3_five_eq_zero (B : Idx 6 3) :
    horizChristoffel o3GaugeSlice o3BasePoint (Sum.inl 5) B (Sum.inl 0) = 0 := by
  rw [horizChristoffel_def]
  refine Finset.sum_eq_zero fun C _ ↦ ?_
  rw [horizMetricInv_o3BasePoint_five C]
  by_cases hC : C = Sum.inl 0 ∨ C = Sum.inl 5 ∨ C = Sum.inr 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hC).elim), horizChristoffelLower_o3_vanish_on_supp B C hC,
      mul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hC h).elim), zero_mul]

/-- Compiling counterexample to Section 3.3, eq. line 1332 of `arXiv:2302.06095v1`:
at `o3BasePoint` on the genuine compact semisimple $O(3)$ curved-slice chart `o3GaugeSlice`,
$\partial_{u_1} h^{v_3, u_1}(x_0) = 1$, whereas the right-hand side of eq. line 1332 evaluates to
$0$, leaving an exact discrepancy of $+1$ from the omitted slice-projector derivative term
$+h^{u_1, u_1}(x_0) \partial_{u_1} N^{v_3}_{u_1}(x_0) = 1$. -/
theorem pderiv_horizMetricInv_eq_1332_counterexample :
    pderiv (Sum.inl 0) (fun y ↦ horizMetricInv o3GaugeSlice y (Sum.inl 5) (Sum.inl 0)) o3BasePoint ≠
      -(∑ B, horizMetricInv o3GaugeSlice o3BasePoint B (Sum.inl 5) *
          horizChristoffel o3GaugeSlice o3BasePoint (Sum.inl 0) B (Sum.inl 0)) -
      (∑ C, horizMetricInv o3GaugeSlice o3BasePoint C (Sum.inl 0) *
          horizChristoffel o3GaugeSlice o3BasePoint (Sum.inl 5) C (Sum.inl 0)) := by
  rw [pderiv_horizMetricInv_u1_five_zero]
  simp only [horizChristoffel_o3_zero_eq_zero, horizChristoffel_o3_five_eq_zero, mul_zero,
    Finset.sum_const_zero, neg_zero, sub_zero]
  norm_num

end Papers.arxiv_2302_06095

end
