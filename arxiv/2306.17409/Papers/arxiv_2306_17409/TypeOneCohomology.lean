module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Poisson-like cohomologies associated with some Lie superalgebras",
   arXiv:2306.17409 (v1), https://arxiv.org/abs/2306.17409v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2306_17409.AlternatingBetti
public import Papers.arxiv_2306_17409.TypeOneLieAlgebra

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Positive Multivector Euler Characteristic and Type [1] Lie Algebra Poisson Cohomology

This module formalizes the positive multivector Lie superalgebra and Euler-characteristic remark
together with the matrix representations, rank reductions, and three Poisson Betti-number regimes
for the 4-dimensional Type [1] Lie algebra from Section 2.1 (Example 2.1 and Remark 2.5) of
Kentaro Mikami, Tadayoshi Mizutani, and Hajime Sato, *Poisson-like cohomologies associated with
some Lie superalgebras* (`arXiv:2306.17409v1`), under standard Lean axioms:

1. **Positive multivector Lie superalgebras and Euler characteristic**: defines the positive
   exterior submodule `PosMultivector R 𝔪 := ⨆ j : ℕ, ⋀[R]^(j + 1) 𝔪` (omitting `⋀[R]^0 𝔪 = R`),
   equips its `ℤ`-grading `posMultivectorGrading R 𝔪` with `DirectSum.Decomposition` and
   `TauCeti.IsGradedLieAlgebra`, identifies its generalized Poisson-like cohomology with that of
   `ExteriorAlgebra.posGrading R 𝔪`, and proves that for any finite-dimensional Lie algebra `𝔪` of
   positive dimension (and specifically `dim_ℝ 𝔪 = 4` with dimensions `(4, 6, 4, 1)`), the Euler
   characteristic and alternating sum of Poisson Betti numbers equal `1`.
2. **Coboundary matrices, rank reduction, and Betti-number regimes for `TypeOneLieAlgebra`**:
   defines `typeOneMat12`, `typeOneMat23`, and `typeOneMat34` (`A(1, 2)`, `A(2, 3)`, `A(3, 4)`),
   proves they equal the exact `LinearMap.toMatrix` transpose representations of `d_π`, reduces
   `rank A(1, 2)` and `rank A(2, 3)` to `rank (typeOneSubmat c₂ c₃ c₄)`, connects matrix ranks to
   `Module.finrank ℝ (LinearMap.range (gradedPieceHom ...))`, and establishes all three Betti
   regimes `(2, 2, 2, 1)`, `(4, 6, 4, 1)`, and `(3, 4, 3, 1)`.

## Main declarations

- `PosMultivector`, `one_notMem_posMultivector`, `posMultivectorGrading`,
  `decompositionPosMultivectorGrading`, `posMultivectorBracket`,
  `isGradedLieAlgebra_posMultivector`, `posMultivectorCohomologyEquiv`.
- `finrank_posGrading_natCast`, `posGrading_eq_bot_of_abs_gt`,
  `alternatingBlockDimSum_posGrading_one_eq_one`, `alternatingBlockBettiSum_posGrading_one_eq_one`,
  `finrank_posGrading_of_finrank_four`, `euler_betti_of_finrank_four`.
- `typeOneMat12`, `typeOneMat23`, `typeOneMat34`,
  `toMatrix_transpose_typeOnePiece0`, `toMatrix_transpose_typeOnePiece1`,
  `toMatrix_transpose_typeOnePiece2`, `rank_typeOneMat12`, `rank_typeOneMat23`,
  `rank_typeOneMat34`, `finrank_ranges_typeOnePoisson`.
- `typeOne_ranks_and_betti_symplectic`, `typeOne_ranks_and_betti_rank_zero`,
  `typeOne_ranks_and_betti_rank_one`.

## Source correspondence

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`):
  - Section 2.1 & Remark on Euler number (`lines 449–457, 606–611`): `PosMultivector`,
    `posMultivectorGrading`, `isGradedLieAlgebra_posMultivector`, `one_notMem_posMultivector`,
    `alternatingBlockBettiSum_posGrading_one_eq_one`, `finrank_posGrading_of_finrank_four`,
    `euler_betti_of_finrank_four`.
  -  (`lines 548–605`): `typeOneMat12`, `typeOneMat23`, `typeOneMat34`,
    `toMatrix_transpose_typeOnePiece0`, `toMatrix_transpose_typeOnePiece1`,
    `toMatrix_transpose_typeOnePiece2`, `rank_typeOneMat12`, `rank_typeOneMat23`,
    `rank_typeOneMat34`, `finrank_ranges_typeOnePoisson`, `typeOne_ranks_and_betti_symplectic`,
    `typeOne_ranks_and_betti_rank_zero`, `typeOne_ranks_and_betti_rank_one`.

## Formalization Notes

None.
-/

public section

open scoped DirectSum ExteriorAlgebra Matrix

namespace Papers.arxiv_2306_17409

/-! ### 1. Positive multivector Lie superalgebra and Euler characteristic -/

section PosMultivectorEuler

section GeneralRing

variable (R 𝔪 : Type*) [CommRing R] [LieRing 𝔪] [LieAlgebra R 𝔪]

/-- The positive multivector submodule `⨁ j ≥ 1, ⋀[R]^j 𝔪` inside `ExteriorAlgebra R 𝔪`, omitting
the scalar degree `⋀[R]^0 𝔪 = R`. -/
def PosMultivector : Submodule R (ExteriorAlgebra R 𝔪) :=
  ⨆ j : ℕ, ⋀[R]^(j + 1) 𝔪

theorem PosMultivector_def : PosMultivector R 𝔪 = ⨆ j : ℕ, ⋀[R]^(j + 1) 𝔪 := by rfl

/-- Every homogeneous piece of `ExteriorAlgebra.posGrading R 𝔪` lies inside `PosMultivector R 𝔪`. -/
theorem posGrading_le_posMultivector (i : ℤ) :
    ExteriorAlgebra.posGrading R 𝔪 i ≤ PosMultivector R 𝔪 := by
  cases i with
  | ofNat j =>
    change ExteriorAlgebra.posGrading R 𝔪 (j : ℤ) ≤ PosMultivector R 𝔪
    rw [posGrading_natCast_eq_exteriorPower, PosMultivector_def]
    exact le_iSup (fun k : ℕ ↦ ⋀[R]^(k + 1) 𝔪) j
  | negSucc j =>
    rw [ExteriorAlgebra.posGrading_of_neg (Int.negSucc_lt_zero j)]; exact bot_le

/-- Over any nontrivial commutative ring `R`, `1 ∈ ⋀[R]^0 𝔪` does not belong to
`PosMultivector R 𝔪` (formalizing that `⋀^0 𝔪` is excluded). -/
theorem one_notMem_posMultivector [Nontrivial R] :
    (1 : ExteriorAlgebra R 𝔪) ∉ PosMultivector R 𝔪 := by
  let 𝒟 : ℕ → Submodule R (ExteriorAlgebra R 𝔪) := fun n ↦ ⋀[R]^n 𝔪
  let proj0 : ExteriorAlgebra R 𝔪 →ₗ[R] ↥(𝒟 0) :=
    (DirectSum.component R ℕ (fun n ↦ ↥(𝒟 n)) 0).comp
      (DirectSum.decomposeLinearEquiv 𝒟).toLinearMap
  have hle : PosMultivector R 𝔪 ≤ LinearMap.ker proj0 := by
    rw [PosMultivector_def]; refine iSup_le fun j x hx ↦ ?_
    rw [LinearMap.mem_ker]
    simp only [proj0, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝒟 hx,
      ← DirectSum.lof_eq_of R, DirectSum.component.of, Nat.succ_ne_zero, ↓reduceDIte]
  intro h1mem
  have h0 : proj0 1 = 0 := hle h1mem
  have h1 : (1 : ExteriorAlgebra R 𝔪) ∈ 𝒟 0 := SetLike.one_mem_graded 𝒟
  simp only [proj0, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝒟 h1,
    ← DirectSum.lof_eq_of R, DirectSum.component.of, ↓reduceDIte] at h0
  exact one_ne_zero (congrArg Subtype.val h0)

/-- The induced `ℤ`-grading on `PosMultivector R 𝔪`, placing `⋀[R]^(i + 1) 𝔪` in degree `i ≥ 0`
and `⊥` in degree `i < 0`. -/
def posMultivectorGrading (i : ℤ) : Submodule R (PosMultivector R 𝔪) :=
  (ExteriorAlgebra.posGrading R 𝔪 i).comap (PosMultivector R 𝔪).subtype

theorem posMultivectorGrading_def (i : ℤ) :
    posMultivectorGrading R 𝔪 i =
      (ExteriorAlgebra.posGrading R 𝔪 i).comap (PosMultivector R 𝔪).subtype := by rfl

@[simp, grind =]
theorem mem_posMultivectorGrading_iff (i : ℤ) (x : PosMultivector R 𝔪) :
    x ∈ posMultivectorGrading R 𝔪 i ↔
      (x : ExteriorAlgebra R 𝔪) ∈ ExteriorAlgebra.posGrading R 𝔪 i := by rfl

/-- Canonical `R`-linear equivalence between `posMultivectorGrading R 𝔪 i` and
`ExteriorAlgebra.posGrading R 𝔪 i`. -/
def posMultivectorPieceEquiv (i : ℤ) :
    posMultivectorGrading R 𝔪 i ≃ₗ[R] ExteriorAlgebra.posGrading R 𝔪 i where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, posGrading_le_posMultivector R 𝔪 i y.2⟩, y.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp, grind =]
theorem coe_posMultivectorPieceEquiv (i : ℤ) (x : posMultivectorGrading R 𝔪 i) :
    (posMultivectorPieceEquiv R 𝔪 i x : ExteriorAlgebra R 𝔪) = (x.1 : ExteriorAlgebra R 𝔪) := by
  rfl

@[simp, grind =]
theorem coe_posMultivectorPieceEquiv_symm (i : ℤ) (y : ExteriorAlgebra.posGrading R 𝔪 i) :
    (((posMultivectorPieceEquiv R 𝔪 i).symm y : PosMultivector R 𝔪) : ExteriorAlgebra R 𝔪) =
      y.1 := by
  rfl

/-- Internal direct-sum decomposition of `PosMultivector R 𝔪` into `posMultivectorGrading R 𝔪`. -/
@[instance_reducible]
noncomputable def decompositionPosMultivectorGrading :
    DirectSum.Decomposition (posMultivectorGrading R 𝔪) :=
  let 𝒟 : ℕ → Submodule R (ExteriorAlgebra R 𝔪) := fun n ↦ ⋀[R]^n 𝔪
  let step : ∀ n : ℕ, ↥(𝒟 n) →ₗ[R] ⨁ i : ℤ, ↥(posMultivectorGrading R 𝔪 i)
    | 0 => 0
    | j + 1 =>
      (DirectSum.lof R ℤ (fun i ↦ ↥(posMultivectorGrading R 𝔪 i)) (j : ℤ)).comp
        ((posMultivectorPieceEquiv R 𝔪 (j : ℤ)).symm.toLinearMap.comp
          (posGradingEquivExteriorPower R 𝔪 j).symm.toLinearMap)
  let fwd : ExteriorAlgebra R 𝔪 →ₗ[R] ⨁ i : ℤ, ↥(posMultivectorGrading R 𝔪 i) :=
    (DirectSum.toModule R ℕ _ step).comp (DirectSum.decomposeLinearEquiv 𝒟).toLinearMap
  DirectSum.Decomposition.ofLinearMap (posMultivectorGrading R 𝔪)
    (fwd.comp (PosMultivector R 𝔪).subtype)
    (LinearMap.ext fun y ↦ Subtype.ext <| by
      let back : ExteriorAlgebra R 𝔪 →ₗ[R] ExteriorAlgebra R 𝔪 :=
        (PosMultivector R 𝔪).subtype.comp
          ((DirectSum.coeLinearMap (posMultivectorGrading R 𝔪)).comp fwd)
      have hle : PosMultivector R 𝔪 ≤ LinearMap.eqLocus back LinearMap.id := by
        rw [PosMultivector_def]; refine iSup_le fun j x hx ↦ ?_
        change back x = x
        simp [back, fwd, step, 𝒟, DirectSum.decomposeLinearEquiv_apply,
          DirectSum.decompose_of_mem 𝒟 hx, ← DirectSum.lof_eq_of R]
      exact hle y.2)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun u ↦ by
      cases i with
      | ofNat j =>
        have hu : (u.1 : ExteriorAlgebra R 𝔪) ∈ 𝒟 (j + 1) := by
          dsimp only [𝒟]; rw [← posGrading_natCast_eq_exteriorPower]; exact u.2
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, fwd,
          Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
          DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝒟 hu,
          ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, step, LinearMap.id_apply]
        exact congrArg (DirectSum.lof R ℤ _ (j : ℤ)) (Subtype.ext (Subtype.ext (by simp [𝒟])))
      | negSucc j =>
        have hm : (u.1 : ExteriorAlgebra R 𝔪) ∈ (⊥ : Submodule R (ExteriorAlgebra R 𝔪)) := by
          rw [← ExteriorAlgebra.posGrading_of_neg (Int.negSucc_lt_zero j)]; exact u.2
        have hu0 : u = 0 := Subtype.ext (Subtype.ext (Submodule.mem_bot R |>.mp hm))
        simp [hu0])

attribute [instance] decompositionPosMultivectorGrading

/-- `PosMultivector R 𝔪` is closed under `ExteriorAlgebra.schoutenBracket R 𝔪`. -/
theorem schoutenBracket_mem_posMultivector {u v : ExteriorAlgebra R 𝔪}
    (hu : u ∈ PosMultivector R 𝔪) (hv : v ∈ PosMultivector R 𝔪) :
    ExteriorAlgebra.schoutenBracket R 𝔪 u v ∈ PosMultivector R 𝔪 := by
  have h1 : PosMultivector R 𝔪 ≤
      (PosMultivector R 𝔪).comap ((ExteriorAlgebra.schoutenBracket R 𝔪).flip v) := by
    rw [PosMultivector_def]; refine iSup_le fun j x hx ↦ ?_
    have h2 : PosMultivector R 𝔪 ≤
        (PosMultivector R 𝔪).comap (ExteriorAlgebra.schoutenBracket R 𝔪 x) := by
      rw [PosMultivector_def]; refine iSup_le fun k y hy ↦ ?_
      have hx' : x ∈ ExteriorAlgebra.posGrading R 𝔪 (j : ℤ) := by
        rwa [posGrading_natCast_eq_exteriorPower]
      have hy' : y ∈ ExteriorAlgebra.posGrading R 𝔪 (k : ℤ) := by
        rwa [posGrading_natCast_eq_exteriorPower]
      exact posGrading_le_posMultivector R 𝔪 _
        ((ExteriorAlgebra.isGradedLieAlgebra_posGrading R 𝔪).bracket_mem hx' hy')
    exact h2 hv
  exact h1 hu

/-- The restricted Schouten–Nijenhuis Lie superbracket on `PosMultivector R 𝔪`. -/
noncomputable def posMultivectorBracket :
    PosMultivector R 𝔪 →ₗ[R] PosMultivector R 𝔪 →ₗ[R] PosMultivector R 𝔪 :=
  LinearMap.mk₂ R
    (fun u v ↦ ⟨ExteriorAlgebra.schoutenBracket R 𝔪 u.1 v.1,
      schoutenBracket_mem_posMultivector R 𝔪 u.2 v.2⟩)
    (fun _ _ _ ↦ Subtype.ext <| by simp) (fun _ _ _ ↦ Subtype.ext <| by simp)
    (fun _ _ _ ↦ Subtype.ext <| by simp) (fun _ _ _ ↦ Subtype.ext <| by simp)

theorem posMultivectorBracket_def (u v : PosMultivector R 𝔪) :
    posMultivectorBracket R 𝔪 u v =
      ⟨ExteriorAlgebra.schoutenBracket R 𝔪 u.1 v.1,
        schoutenBracket_mem_posMultivector R 𝔪 u.2 v.2⟩ := by rfl

@[simp, grind =]
theorem coe_posMultivectorBracket_apply (u v : PosMultivector R 𝔪) :
    (posMultivectorBracket R 𝔪 u v : ExteriorAlgebra R 𝔪) =
      ExteriorAlgebra.schoutenBracket R 𝔪 u.1 v.1 := by rfl

/-- `PosMultivector R 𝔪` equipped with `posMultivectorGrading R 𝔪` and `posMultivectorBracket R 𝔪`
is a degree-`0` `ℤ`-graded Lie superalgebra. -/
theorem isGradedLieAlgebra_posMultivector :
    TauCeti.IsGradedLieAlgebra (posMultivectorGrading R 𝔪) 0 (posMultivectorBracket R 𝔪) :=
  let hP := ExteriorAlgebra.isGradedLieAlgebra_posGrading R 𝔪
  { bracket_mem := fun {_ _ _ _} hu hv ↦ hP.bracket_mem hu hv
    skew := fun {_ _ _ _} hu hv ↦ Subtype.ext (hP.skew hu hv)
    jacobi := fun {_ _ _ _ _ _} hu hv hw ↦ Subtype.ext (hP.jacobi hu hv hw) }

variable {R 𝔪} in
/-- Canonical `R`-linear isomorphism between generalized Poisson-like cohomology on
`(PosMultivector R 𝔪, posMultivectorGrading R 𝔪)` and on
`(ExteriorAlgebra R 𝔪, ExteriorAlgebra.posGrading R 𝔪)` for compatible coboundary operators. -/
def posMultivectorCohomologyEquiv {p : ℤ} {Φ₀ : PosMultivector R 𝔪 →ₗ[R] PosMultivector R 𝔪}
    (hΦ₀ : IsCoboundaryOp (posMultivectorGrading R 𝔪) p Φ₀)
    {Φ : ExteriorAlgebra R 𝔪 →ₗ[R] ExteriorAlgebra R 𝔪}
    (hΦ : IsCoboundaryOp (ExteriorAlgebra.posGrading R 𝔪) p Φ)
    (hcompat : ∀ u : PosMultivector R 𝔪, (Φ₀ u : ExteriorAlgebra R 𝔪) = Φ u.1) (i : ℤ) :
    GeneralizedPoissonCohomology (posMultivectorGrading R 𝔪) p Φ₀ hΦ₀ i ≃ₗ[R]
      GeneralizedPoissonCohomology (ExteriorAlgebra.posGrading R 𝔪) p Φ hΦ i :=
  generalizedPoissonCohomologyEquiv hΦ₀ i hΦ i
    (posMultivectorPieceEquiv R 𝔪 (i - p)) (posMultivectorPieceEquiv R 𝔪 i)
    (posMultivectorPieceEquiv R 𝔪 (i + p)) (fun x ↦ hcompat x.1)
    (fun y ↦ by rw [coe_posMultivectorPieceEquiv, coe_gradedPieceHom_apply]; exact hcompat y.1)

end GeneralRing

section FiniteDimensionalEuler

scoped instance instFinitePosGrading {K 𝔪 : Type*} [Field K] [LieRing 𝔪] [LieAlgebra K 𝔪]
    [Module.Finite K 𝔪] (i : ℤ) :
    Module.Finite K (ExteriorAlgebra.posGrading K 𝔪 i) := by
  cases i with
  | ofNat j => exact Module.Finite.equiv (posGradingEquivExteriorPower K 𝔪 j).symm
  | negSucc j =>
    have hbot : ExteriorAlgebra.posGrading K 𝔪 (Int.negSucc j) = ⊥ :=
      ExteriorAlgebra.posGrading_of_neg (Int.negSucc_lt_zero j)
    exact hbot ▸ inferInstanceAs (Module.Finite K (⊥ : Submodule K (ExteriorAlgebra K 𝔪)))

@[simp]
theorem finrank_posGrading_natCast (K 𝔪 : Type*) [Field K] [LieRing 𝔪] [LieAlgebra K 𝔪]
    [Module.Finite K 𝔪] (j : ℕ) :
    Module.finrank K (ExteriorAlgebra.posGrading K 𝔪 (j : ℤ)) =
      (Module.finrank K 𝔪).choose (j + 1) := by
  rw [(posGradingEquivExteriorPower K 𝔪 j).finrank_eq, exteriorPower.finrank_eq]

/-- Above `Module.finrank K 𝔪 - 1`, all homogeneous pieces of `ExteriorAlgebra.posGrading K 𝔪`
vanish. -/
theorem posGrading_eq_bot_of_finrank_le {K 𝔪 : Type*} [Field K] [LieRing 𝔪] [LieAlgebra K 𝔪]
    [Module.Finite K 𝔪] {j : ℕ} (hj : Module.finrank K 𝔪 ≤ j) :
    ExteriorAlgebra.posGrading K 𝔪 (j : ℤ) = ⊥ := by
  have hfin : Module.finrank K (ExteriorAlgebra.posGrading K 𝔪 (j : ℤ)) = 0 := by
    rw [finrank_posGrading_natCast]; exact Nat.choose_eq_zero_of_lt (by omega)
  have hz := (finrank_zero_iff_forall_zero (K := K)
    (V := ExteriorAlgebra.posGrading K 𝔪 (j : ℤ))).mp hfin
  exact eq_bot_iff.mpr fun x hx ↦ Submodule.mem_bot K |>.mpr (congrArg Subtype.val (hz ⟨x, hx⟩))

/-- Finite-length bound for `ExteriorAlgebra.posGrading K 𝔪`: `posGrading K 𝔪 i = ⊥` whenever
`Module.finrank K 𝔪 < |i|`. -/
theorem posGrading_eq_bot_of_abs_gt (K 𝔪 : Type*) [Field K] [LieRing 𝔪] [LieAlgebra K 𝔪]
    [Module.Finite K 𝔪] (i : ℤ) (hi : (Module.finrank K 𝔪 : ℤ) < |i|) :
    ExteriorAlgebra.posGrading K 𝔪 i = ⊥ := by
  cases i with
  | ofNat j =>
    change ExteriorAlgebra.posGrading K 𝔪 (j : ℤ) = ⊥
    rw [Int.ofNat_eq_natCast, abs_of_nonneg (Int.natCast_nonneg j)] at hi
    exact posGrading_eq_bot_of_finrank_le (by omega)
  | negSucc j => exact ExteriorAlgebra.posGrading_of_neg (Int.negSucc_lt_zero j)

private lemma alternating_binomial_pos_sum {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * ((n.choose (j + 1) : ℕ) : ℤ)) = 1 := by
  have h0 : (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ)) = 0 := by
    simpa using Int.alternating_sum_range_choose_of_ne (n := n) (by omega)
  rw [Finset.sum_range_succ'] at h0
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
  have hrew : (∑ k ∈ Finset.range n, (-1 : ℤ) ^ (k + 1) * (n.choose (k + 1) : ℤ)) =
      -(∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (n.choose (k + 1) : ℤ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ]; ring
  rw [hrew] at h0; omega

/-- For any finite-dimensional Lie algebra `𝔪` over `K` with `1 ≤ Module.finrank K 𝔪`, the Euler
characteristic `alternatingBlockDimSum` of `ExteriorAlgebra.posGrading K 𝔪` at `p = 1` is `1`. -/
theorem alternatingBlockDimSum_posGrading_one_eq_one (K 𝔪 : Type*) [Field K] [LieRing 𝔪]
    [LieAlgebra K 𝔪] [Module.Finite K 𝔪] (hn : 1 ≤ Module.finrank K 𝔪) :
    alternatingBlockDimSum (ExteriorAlgebra.posGrading K 𝔪) 1 = 1 := by
  let n := Module.finrank K 𝔪
  rw [alternatingBlockDimSum_one_eq_eulerSum (posGrading_eq_bot_of_abs_gt K 𝔪)]
  have hsub : Finset.Ico (0 : ℤ) (n : ℤ) ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi; rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_subset hsub]
  · calc
      (∑ i ∈ Finset.Ico (0 : ℤ) (n : ℤ),
          (i.negOnePow : ℤ) * (Module.finrank K (ExteriorAlgebra.posGrading K 𝔪 i) : ℤ))
        = ∑ j ∈ Finset.range n, ((-1 : ℤ) ^ j * ((n.choose (j + 1) : ℕ) : ℤ)) := by
          refine Finset.sum_bij (fun i _ ↦ i.toNat)
            (fun i hi ↦ by rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega)
            (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
            (fun j hj ↦ ⟨(j : ℤ), by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega,
              Int.toNat_natCast j⟩) (fun i hi ↦ ?_)
          rw [Finset.mem_Ico] at hi; obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
          simp [finrank_posGrading_natCast, Int.negOnePow_def, n]
      _ = 1 := alternating_binomial_pos_sum hn
  · intro i _ hi_not; rw [Finset.mem_Ico] at hi_not
    have hbot : ExteriorAlgebra.posGrading K 𝔪 i = ⊥ := by
      rcases lt_or_ge i 0 with hneg | hnonneg
      · exact ExteriorAlgebra.posGrading_of_neg hneg
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hnonneg
        exact posGrading_eq_bot_of_finrank_le (by omega)
    have : Subsingleton (ExteriorAlgebra.posGrading K 𝔪 i) :=
      hbot ▸ inferInstanceAs (Subsingleton (⊥ : Submodule K (ExteriorAlgebra K 𝔪)))
    simp [Module.finrank_zero_of_subsingleton]

/-- For any finite-dimensional Lie algebra `𝔪` over `K` with `1 ≤ Module.finrank K 𝔪` and any
degree-`1` coboundary operator `Φ` on `ExteriorAlgebra.posGrading K 𝔪`, the alternating Betti sum
equals `1`. -/
theorem alternatingBlockBettiSum_posGrading_one_eq_one {K 𝔪 : Type*} [Field K] [LieRing 𝔪]
    [LieAlgebra K 𝔪] [Module.Finite K 𝔪] (hn : 1 ≤ Module.finrank K 𝔪)
    (Φ : ExteriorAlgebra K 𝔪 →ₗ[K] ExteriorAlgebra K 𝔪)
    (hΦ : IsCoboundaryOp (ExteriorAlgebra.posGrading K 𝔪) 1 Φ) :
    alternatingBlockBettiSum (ExteriorAlgebra.posGrading K 𝔪) 1 Φ hΦ = 1 := by
  rw [alternatingBlockBettiSum_eq_dimSum (posGrading_eq_bot_of_abs_gt K 𝔪) 1 Φ hΦ,
    alternatingBlockDimSum_posGrading_one_eq_one K 𝔪 hn]

/-- Homogeneous piece dimensions `(4, 6, 4, 1)` and Euler sum `1` for any 4-dimensional real Lie
algebra `𝔪`. -/
theorem finrank_posGrading_of_finrank_four {𝔪 : Type*} [LieRing 𝔪] [LieAlgebra ℝ 𝔪]
    [Module.Finite ℝ 𝔪] (h4 : Module.finrank ℝ 𝔪 = 4) :
    Module.finrank ℝ (ExteriorAlgebra.posGrading ℝ 𝔪 0) = 4 ∧
    Module.finrank ℝ (ExteriorAlgebra.posGrading ℝ 𝔪 1) = 6 ∧
    Module.finrank ℝ (ExteriorAlgebra.posGrading ℝ 𝔪 2) = 4 ∧
    Module.finrank ℝ (ExteriorAlgebra.posGrading ℝ 𝔪 3) = 1 ∧
    alternatingBlockDimSum (ExteriorAlgebra.posGrading ℝ 𝔪) 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, alternatingBlockDimSum_posGrading_one_eq_one ℝ 𝔪 (by omega)⟩
  · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, finrank_posGrading_natCast, h4]; decide
  · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, finrank_posGrading_natCast, h4]; decide
  · rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, finrank_posGrading_natCast, h4]; decide
  · rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, finrank_posGrading_natCast, h4]; decide

/-- For any 4-dimensional real Lie algebra `𝔪` and any Poisson bivector `π ∈ ⋀[ℝ]^2 𝔪` satisfying
`[π, π]_S = 0`, the alternating sum of the four Poisson Betti numbers `β_0 - β_1 + β_2 - β_3`
equals `1`. -/
theorem euler_betti_of_finrank_four {𝔪 : Type*} [LieRing 𝔪] [LieAlgebra ℝ 𝔪]
    [Module.Finite ℝ 𝔪] (h4 : Module.finrank ℝ 𝔪 = 4)
    {π : ExteriorAlgebra ℝ 𝔪} (hπ : π ∈ ⋀[ℝ]^2 𝔪)
    (hππ : ExteriorAlgebra.schoutenBracket ℝ 𝔪 π π = 0) :
    let _ : HasUniqueDiv (ExteriorAlgebra ℝ 𝔪) :=
      HasUniqueDiv.of_isTorsionFree ℝ (ExteriorAlgebra ℝ 𝔪)
    let hΦ := multivector_isCoboundaryOp_posGrading (by decide : Even 2) (by decide : 0 < 2) hπ hππ
    (Module.finrank ℝ (GeneralizedPoissonCohomology (ExteriorAlgebra.posGrading ℝ 𝔪) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ 𝔪) π) hΦ 0) : ℤ) -
      (Module.finrank ℝ (GeneralizedPoissonCohomology (ExteriorAlgebra.posGrading ℝ 𝔪) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ 𝔪) π) hΦ 1) : ℤ) +
      (Module.finrank ℝ (GeneralizedPoissonCohomology (ExteriorAlgebra.posGrading ℝ 𝔪) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ 𝔪) π) hΦ 2) : ℤ) -
      (Module.finrank ℝ (GeneralizedPoissonCohomology (ExteriorAlgebra.posGrading ℝ 𝔪) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ 𝔪) π) hΦ 3) : ℤ) = 1 := by
  intro _ hΦ
  have hsum := alternatingBlockBettiSum_posGrading_one_eq_one (K := ℝ) (𝔪 := 𝔪) (by omega)
    (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ 𝔪) π) hΦ
  rw [alternatingBlockBettiSum_one_eq_finsum] at hsum
  have hsupp : Function.support (fun k : ℤ ↦ (k.negOnePow : ℤ) *
      (Module.finrank ℝ (GeneralizedPoissonCohomology (ExteriorAlgebra.posGrading ℝ 𝔪) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ 𝔪) π) hΦ k) : ℤ)) ⊆
      ↑({0, 1, 2, 3} : Finset ℤ) := by
    intro k hk; rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton]
    by_contra hnot
    have hbot : ExteriorAlgebra.posGrading ℝ 𝔪 k = ⊥ := by
      rcases lt_or_ge k 0 with hneg | hnonneg
      · exact ExteriorAlgebra.posGrading_of_neg hneg
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hnonneg
        exact posGrading_eq_bot_of_finrank_le (by omega)
    have : Subsingleton (ExteriorAlgebra.posGrading ℝ 𝔪 k) :=
      hbot ▸ inferInstanceAs (Subsingleton (⊥ : Submodule ℝ (ExteriorAlgebra ℝ 𝔪)))
    have : Subsingleton (GeneralizedPoissonCohomology (ExteriorAlgebra.posGrading ℝ 𝔪) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ 𝔪) π) hΦ k) :=
      GeneralizedPoissonCohomology.subsingleton_of_subsingleton
    exact hk (by simp [Module.finrank_zero_of_subsingleton])
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hsum
  simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
    Finset.sum_pair (by decide : (2 : ℤ) ≠ 3),
    show ((0 : ℤ).negOnePow : ℤ) = 1 by decide, show ((1 : ℤ).negOnePow : ℤ) = -1 by decide,
    show ((2 : ℤ).negOnePow : ℤ) = 1 by decide, show ((3 : ℤ).negOnePow : ℤ) = -1 by decide] at hsum
  omega

end FiniteDimensionalEuler

end PosMultivectorEuler

/-! ### 2. Coboundary matrices, rank reduction, and Betti regimes for `TypeOneLieAlgebra` -/

section TypeOneMatricesAndBetti

/-- The `4 × 6` matrix `A(1, 2)` representing `d_π : ⋀^1 → ⋀^2` in row convention. -/
def typeOneMat12 (c₂ c₃ c₄ : ℝ) : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![-c₃, 0, 0, 0, 0, 0],
    ![c₂, c₄, 0, 0, 0, 0]]

theorem typeOneMat12_def (c₂ c₃ c₄ : ℝ) :
    typeOneMat12 c₂ c₃ c₄ =
      Matrix.of ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![-c₃, 0, 0, 0, 0, 0],
        ![c₂, c₄, 0, 0, 0, 0]] := by rfl

/-- The `6 × 4` matrix `A(2, 3)` representing `d_π : ⋀^2 → ⋀^3` in row convention. -/
def typeOneMat23 (c₂ c₃ c₄ : ℝ) : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![c₄, 0, 0, 0], ![-c₂, -c₃, 0, 0]]

theorem typeOneMat23_def (c₂ c₃ c₄ : ℝ) :
    typeOneMat23 c₂ c₃ c₄ =
      Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
        ![c₄, 0, 0, 0], ![-c₂, -c₃, 0, 0]] := by rfl

/-- The `4 × 1` zero matrix `A(3, 4)` representing `d_π : ⋀^3 → ⋀^4` in row convention. -/
def typeOneMat34 : Matrix (Fin 4) (Fin 1) ℝ := 0

theorem typeOneMat34_def : typeOneMat34 = (0 : Matrix (Fin 4) (Fin 1) ℝ) := by rfl

/-- Exact matrix representation `(toMatrix ... (gradedPieceHom ... 0))ᵀ = A(1, 2)`. -/
theorem toMatrix_transpose_typeOnePiece0 (c₁ c₂ c₃ c₄ : ℝ) :
    (LinearMap.toMatrix typeOnePosBasis0 typeOnePosBasis1
      (gradedPieceHom (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄))
        (typeOnePoissonIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 0))ᵀ =
      typeOneMat12 c₂ c₃ c₄ := by
  have hb := coboundaryOp_typeOnePoisson_on_basis0 c₁ c₂ c₃ c₄
  have hb0 := coe_typeOnePosBasis1 0; have hb1 := coe_typeOnePosBasis1 1
  let f := gradedPieceHom (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
    (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
      (typeOnePoissonBivector c₁ c₂ c₃ c₄))
    (typeOnePoissonIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 0
  have hf0 : f (typeOnePosBasis0 0) = 0 :=
    Subtype.ext (by simpa [f, coe_typeOnePosBasis0] using congrFun hb 0)
  have hf1 : f (typeOnePosBasis0 1) = 0 :=
    Subtype.ext (by simpa [f, coe_typeOnePosBasis0] using congrFun hb 1)
  have hf2 : f (typeOnePosBasis0 2) = -c₃ • typeOnePosBasis1 0 :=
    Subtype.ext (by simpa [f, coe_typeOnePosBasis0, hb0] using congrFun hb 2)
  have hf3 : f (typeOnePosBasis0 3) = c₄ • typeOnePosBasis1 1 + c₂ • typeOnePosBasis1 0 :=
    Subtype.ext (by simpa [f, coe_typeOnePosBasis0, hb0, hb1] using congrFun hb 3)
  ext i j; rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change (typeOnePosBasis1.repr (f (typeOnePosBasis0 i))) j = typeOneMat12 c₂ c₃ c₄ i j
  fin_cases i <;> fin_cases j <;> simp [hf0, hf1, hf2, hf3, typeOneMat12_def]

/-- Exact matrix representation `(toMatrix ... (gradedPieceHom ... 1))ᵀ = A(2, 3)`. -/
theorem toMatrix_transpose_typeOnePiece1 (c₁ c₂ c₃ c₄ : ℝ) :
    (LinearMap.toMatrix typeOnePosBasis1 typeOnePosBasis2
      (gradedPieceHom (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄))
        (typeOnePoissonIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 1))ᵀ =
      typeOneMat23 c₂ c₃ c₄ := by
  have hb := coboundaryOp_typeOnePoisson_on_basis1 c₁ c₂ c₃ c₄
  have hc0 := coe_typeOnePosBasis2 0; have hc1 := coe_typeOnePosBasis2 1
  let f := gradedPieceHom (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
    (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
      (typeOnePoissonBivector c₁ c₂ c₃ c₄))
    (typeOnePoissonIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 1
  have hf : ∀ m : Fin 6, (f (typeOnePosBasis1 m) : ExteriorAlgebra ℝ TypeOneLieAlgebra) =
      ![0, 0, 0, 0, c₄ • typeOneY123, -c₂ • typeOneY123 - c₃ • typeOneY124] m := fun m ↦ by
    simpa [f, coe_typeOnePosBasis1 m] using congrFun hb m
  have hf0 : f (typeOnePosBasis1 0) = 0 := Subtype.ext (hf 0)
  have hf1 : f (typeOnePosBasis1 1) = 0 := Subtype.ext (hf 1)
  have hf2 : f (typeOnePosBasis1 2) = 0 := Subtype.ext (hf 2)
  have hf3 : f (typeOnePosBasis1 3) = 0 := Subtype.ext (hf 3)
  have hf4 : f (typeOnePosBasis1 4) = c₄ • typeOnePosBasis2 0 :=
    Subtype.ext (by simpa [hc0] using hf 4)
  have hf5 : f (typeOnePosBasis1 5) = -c₂ • typeOnePosBasis2 0 - c₃ • typeOnePosBasis2 1 :=
    Subtype.ext (by simpa [hc0, hc1] using hf 5)
  ext i j; rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change (typeOnePosBasis2.repr (f (typeOnePosBasis1 i))) j = typeOneMat23 c₂ c₃ c₄ i j
  fin_cases i <;> fin_cases j <;> simp [hf0, hf1, hf2, hf3, hf4, hf5, typeOneMat23_def]

/-- Exact matrix representation `(toMatrix ... (gradedPieceHom ... 2))ᵀ = A(3, 4) = 0`. -/
theorem toMatrix_transpose_typeOnePiece2 (c₁ c₂ c₃ c₄ : ℝ) :
    (LinearMap.toMatrix typeOnePosBasis2 typeOnePosBasis3
      (gradedPieceHom (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄))
        (typeOnePoissonIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 2))ᵀ =
      typeOneMat34 := by
  have hb := coboundaryOp_typeOnePoisson_on_basis2 c₁ c₂ c₃ c₄
  let f := gradedPieceHom (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
    (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
      (typeOnePoissonBivector c₁ c₂ c₃ c₄))
    (typeOnePoissonIsCoboundaryOp c₁ c₂ c₃ c₄).map_mem 2
  have hf : ∀ m : Fin 4, f (typeOnePosBasis2 m) = 0 := fun m ↦ Subtype.ext <| by
    have hm := congrFun hb m
    fin_cases m <;> simpa [f, coe_typeOnePosBasis2] using hm
  ext i j; rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change (typeOnePosBasis3.repr (f (typeOnePosBasis2 i))) j = typeOneMat34 i j
  simp [hf i, typeOneMat34_def]

private lemma finrank_range_eq_rank_toMatrix_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] (b₁ : Module.Basis m ℝ M₁) (b₂ : Module.Basis n ℝ M₂)
    (f : M₁ →ₗ[ℝ] M₂) :
    Module.finrank ℝ (LinearMap.range f) = ((LinearMap.toMatrix b₁ b₂ f)ᵀ).rank := by
  classical
  rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_range_toLin _ b₂ b₁, Matrix.toLin_toMatrix]

/-- Rank reduction `rank A(1, 2) = rank ![![c₂, c₃], ![c₄, 0]]`. -/
theorem rank_typeOneMat12 (c₂ c₃ c₄ : ℝ) :
    (typeOneMat12 c₂ c₃ c₄).rank = (typeOneSubmat c₂ c₃ c₄).rank := by
  let P₁ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 0], ![0, -1], ![1, 0]]
  let Q₁ : Matrix (Fin 2) (Fin 6) ℝ := Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0]]
  let P₂ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![0, 0, 0, 1], ![0, 0, -1, 0]]
  let Q₂ : Matrix (Fin 6) (Fin 2) ℝ :=
    Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]
  have h1 : typeOneMat12 c₂ c₃ c₄ = P₁ * (typeOneSubmat c₂ c₃ c₄)ᵀ * Q₁ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [P₁, Q₁, typeOneMat12_def, typeOneSubmat_def]
  have h2 : (typeOneSubmat c₂ c₃ c₄)ᵀ = P₂ * typeOneMat12 c₂ c₃ c₄ * Q₂ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_six]
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [P₂, Q₂, typeOneMat12_def, typeOneSubmat_def]
  exact le_antisymm
    (calc
      (typeOneMat12 c₂ c₃ c₄).rank = (P₁ * (typeOneSubmat c₂ c₃ c₄)ᵀ * Q₁).rank := by rw [h1]
      _ ≤ (P₁ * (typeOneSubmat c₂ c₃ c₄)ᵀ).rank := Matrix.rank_mul_le_left _ _
      _ ≤ ((typeOneSubmat c₂ c₃ c₄)ᵀ).rank := Matrix.rank_mul_le_right _ _
      _ = (typeOneSubmat c₂ c₃ c₄).rank := Matrix.rank_transpose _)
    (calc
      (typeOneSubmat c₂ c₃ c₄).rank = ((typeOneSubmat c₂ c₃ c₄)ᵀ).rank :=
        (Matrix.rank_transpose _).symm
      _ = (P₂ * typeOneMat12 c₂ c₃ c₄ * Q₂).rank := by rw [h2]
      _ ≤ (P₂ * typeOneMat12 c₂ c₃ c₄).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (typeOneMat12 c₂ c₃ c₄).rank := Matrix.rank_mul_le_right _ _)

/-- Rank reduction `rank A(2, 3) = rank ![![c₂, c₃], ![c₄, 0]]`. -/
theorem rank_typeOneMat23 (c₂ c₃ c₄ : ℝ) :
    (typeOneMat23 c₂ c₃ c₄).rank = (typeOneSubmat c₂ c₃ c₄).rank := by
  let P₁ : Matrix (Fin 6) (Fin 2) ℝ :=
    Matrix.of ![![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 1], ![-1, 0]]
  let Q₁ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
  let P₂ : Matrix (Fin 2) (Fin 6) ℝ := Matrix.of ![![0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 1, 0]]
  let Q₂ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0]]
  have h1 : typeOneMat23 c₂ c₃ c₄ = P₁ * typeOneSubmat c₂ c₃ c₄ * Q₁ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [P₁, Q₁, typeOneMat23_def, typeOneSubmat_def]
  have h2 : typeOneSubmat c₂ c₃ c₄ = P₂ * typeOneMat23 c₂ c₃ c₄ * Q₂ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.mul_apply, Fin.sum_univ_six]
    fin_cases i <;> fin_cases j <;> simp [P₂, Q₂, typeOneMat23_def, typeOneSubmat_def]
  exact le_antisymm
    (calc
      (typeOneMat23 c₂ c₃ c₄).rank = (P₁ * typeOneSubmat c₂ c₃ c₄ * Q₁).rank := by rw [h1]
      _ ≤ (P₁ * typeOneSubmat c₂ c₃ c₄).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (typeOneSubmat c₂ c₃ c₄).rank := Matrix.rank_mul_le_right _ _)
    (calc
      (typeOneSubmat c₂ c₃ c₄).rank = (P₂ * typeOneMat23 c₂ c₃ c₄ * Q₂).rank := by rw [h2]
      _ ≤ (P₂ * typeOneMat23 c₂ c₃ c₄).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (typeOneMat23 c₂ c₃ c₄).rank := Matrix.rank_mul_le_right _ _)

@[simp]
theorem rank_typeOneMat34 : typeOneMat34.rank = 0 := by rw [typeOneMat34_def, Matrix.rank_zero]

/-- Image dimensions of `gradedPieceHom` in terms of `(typeOneSubmat c₂ c₃ c₄).rank`. -/
theorem finrank_ranges_typeOnePoisson (c₁ c₂ c₃ c₄ : ℝ) :
    let hΦ := typeOnePoissonIsCoboundaryOp c₁ c₂ c₃ c₄
    Module.finrank ℝ (LinearMap.range (gradedPieceHom
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ.map_mem 0)) =
      (typeOneSubmat c₂ c₃ c₄).rank ∧
    Module.finrank ℝ (LinearMap.range (gradedPieceHom
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ.map_mem 1)) =
      (typeOneSubmat c₂ c₃ c₄).rank ∧
    Module.finrank ℝ (LinearMap.range (gradedPieceHom
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ.map_mem 2)) = 0 := by
  intro hΦ
  exact ⟨(finrank_range_eq_rank_toMatrix_transpose typeOnePosBasis0 typeOnePosBasis1 _).trans
      (by rw [toMatrix_transpose_typeOnePiece0, rank_typeOneMat12]),
    (finrank_range_eq_rank_toMatrix_transpose typeOnePosBasis1 typeOnePosBasis2 _).trans
      (by rw [toMatrix_transpose_typeOnePiece1, rank_typeOneMat23]),
    (finrank_range_eq_rank_toMatrix_transpose typeOnePosBasis2 typeOnePosBasis3 _).trans
      (by rw [toMatrix_transpose_typeOnePiece2, rank_typeOneMat34])⟩

private lemma betti_from_submat_rank (c₁ c₂ c₃ c₄ : ℝ) :
    let hΦ := typeOnePoissonIsCoboundaryOp c₁ c₂ c₃ c₄
    let r := (typeOneSubmat c₂ c₃ c₄).rank
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 0) = 4 - r ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 1) = 6 - 2 * r ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 2) = 4 - r ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 3) = 1 := by
  intro hΦ r
  obtain ⟨hr0, hr1, hr2⟩ := finrank_ranges_typeOnePoisson c₁ c₂ c₃ c₄
  obtain ⟨hd0, hd1, hd2, hd3, _⟩ := finrank_posGrading_of_finrank_four finrank_typeOneLieAlgebra
  have hr_le : r ≤ 2 := Matrix.rank_le_height (typeOneSubmat c₂ c₃ c₄)
  have hr_neg1 : Module.finrank ℝ (LinearMap.range (gradedPieceHom
      (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
      (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
        (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ.map_mem (-1))) = 0 := by
    have hbot : ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra (-1) = ⊥ :=
      ExteriorAlgebra.posGrading_of_neg (by decide)
    have : Subsingleton (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra (-1)) :=
      hbot ▸ inferInstanceAs (Subsingleton (⊥ : Submodule ℝ _))
    have hrn := LinearMap.finrank_range_add_finrank_ker (gradedPieceHom
      (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
      (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
        (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ.map_mem (-1))
    rw [Module.finrank_zero_of_subsingleton
      (R := ℝ) (M := ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra (-1))] at hrn; omega
  have hr3 : Module.finrank ℝ (LinearMap.range (gradedPieceHom
      (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
      (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
        (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ.map_mem 3)) = 0 := by
    have hbot : ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra (3 + 1) = ⊥ :=
      posGrading_eq_bot_of_finrank_le (j := 4) (by simp)
    have : Subsingleton (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra (3 + 1)) :=
      hbot ▸ inferInstanceAs (Subsingleton (⊥ : Submodule ℝ _))
    have hle := Submodule.finrank_le (LinearMap.range (gradedPieceHom
      (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
      (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
        (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ.map_mem 3))
    rw [Module.finrank_zero_of_subsingleton
      (R := ℝ) (M := ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra (3 + 1))] at hle; omega
  have hb0 := finrank_generalizedPoissonCohomology_add_ranges hΦ 0
  have hb1 := finrank_generalizedPoissonCohomology_add_ranges hΦ 1
  have hb2 := finrank_generalizedPoissonCohomology_add_ranges hΦ 2
  have hb3 := finrank_generalizedPoissonCohomology_add_ranges hΦ 3
  change _ + _ + Module.finrank ℝ (LinearMap.range (gradedPieceHom _ 1 _ _ (-1))) = _ at hb0
  change _ + _ + Module.finrank ℝ (LinearMap.range (gradedPieceHom _ 1 _ _ 0)) = _ at hb1
  change _ + _ + Module.finrank ℝ (LinearMap.range (gradedPieceHom _ 1 _ _ 1)) = _ at hb2
  change _ + _ + Module.finrank ℝ (LinearMap.range (gradedPieceHom _ 1 _ _ 2)) = _ at hb3
  rw [hr0, hr_neg1, hd0] at hb0; rw [hr1, hr0, hd1] at hb1
  rw [hr2, hr1, hd2] at hb2; rw [hr3, hr2, hd3] at hb3
  change _ ∧ _ ∧ _ ∧ _; dsimp only [r] at hr_le ⊢; omega

/-- **Betti-number regime 1 (symplectic case, `c₃ * c₄ ≠ 0`)**: `rank A(1, 2) = rank A(2, 3) = 2`,
`rank A(3, 4) = 0`, and the generalized Poisson Betti numbers on `TypeOneLieAlgebra` are
`(2, 2, 2, 1)`. -/
theorem typeOne_ranks_and_betti_symplectic (c₁ : ℝ) {c₂ c₃ c₄ : ℝ} (hc : c₃ * c₄ ≠ 0) :
    let hΦ := typeOnePoissonIsCoboundaryOp c₁ c₂ c₃ c₄
    (typeOneMat12 c₂ c₃ c₄).rank = 2 ∧ (typeOneMat23 c₂ c₃ c₄).rank = 2 ∧
    typeOneMat34.rank = 0 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 0) = 2 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 1) = 2 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 2) = 2 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 3) = 1 := by
  intro hΦ; have hr := rank_typeOneSubmat_symplectic (c₂ := c₂) hc
  obtain ⟨hb0, hb1, hb2, hb3⟩ := betti_from_submat_rank c₁ c₂ c₃ c₄
  refine ⟨by rw [rank_typeOneMat12, hr], by rw [rank_typeOneMat23, hr], rank_typeOneMat34,
    ?_, ?_, ?_, hb3⟩ <;> simp [hb0, hb1, hb2, hr]

/-- **Betti-number regime 2 (`c₃ = c₄ = c₂ = 0`)**: `π = c₁ y_{12}`,
`rank A(1, 2) = rank A(2, 3) = rank A(3, 4) = 0`, and the generalized Poisson Betti numbers on
`TypeOneLieAlgebra` are `(4, 6, 4, 1)`. -/
theorem typeOne_ranks_and_betti_rank_zero (c₁ : ℝ) {c₂ c₃ c₄ : ℝ}
    (hc₃ : c₃ = 0) (hc₄ : c₄ = 0) (hc₂ : c₂ = 0) :
    let hΦ := typeOnePoissonIsCoboundaryOp c₁ c₂ c₃ c₄
    typeOnePoissonBivector c₁ c₂ c₃ c₄ = c₁ • typeOneY12 ∧
    (typeOneMat12 c₂ c₃ c₄).rank = 0 ∧ (typeOneMat23 c₂ c₃ c₄).rank = 0 ∧
    typeOneMat34.rank = 0 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 0) = 4 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 1) = 6 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 2) = 4 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 3) = 1 := by
  intro hΦ; have hr := rank_typeOneSubmat_zero hc₃ hc₄ hc₂
  obtain ⟨hb0, hb1, hb2, hb3⟩ := betti_from_submat_rank c₁ c₂ c₃ c₄
  refine ⟨by simp [typeOnePoissonBivector_def, hc₂, hc₃, hc₄],
    by rw [rank_typeOneMat12, hr], by rw [rank_typeOneMat23, hr], rank_typeOneMat34,
    ?_, ?_, ?_, hb3⟩ <;> simp [hb0, hb1, hb2, hr]

/-- **Betti-number regime 3 (`(c₃ = 0 ∧ c₄ = 0 ∧ c₂ ≠ 0) ∨ (c₃ * c₄ = 0 ∧ c₃ ^ 2 + c₄ ^ 2 > 0)`)**:
`rank A(1, 2) = rank A(2, 3) = 1`, `rank A(3, 4) = 0`, and the generalized Poisson Betti numbers on
`TypeOneLieAlgebra` are `(3, 4, 3, 1)`. -/
theorem typeOne_ranks_and_betti_rank_one (c₁ : ℝ) {c₂ c₃ c₄ : ℝ}
    (h : (c₃ = 0 ∧ c₄ = 0 ∧ c₂ ≠ 0) ∨ (c₃ * c₄ = 0 ∧ c₃ ^ 2 + c₄ ^ 2 > 0)) :
    let hΦ := typeOnePoissonIsCoboundaryOp c₁ c₂ c₃ c₄
    (typeOneMat12 c₂ c₃ c₄).rank = 1 ∧ (typeOneMat23 c₂ c₃ c₄).rank = 1 ∧
    typeOneMat34.rank = 0 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 0) = 3 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 1) = 4 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 2) = 3 ∧
    Module.finrank ℝ (GeneralizedPoissonCohomology
        (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
        (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)) hΦ 3) = 1 := by
  intro hΦ; have hr := rank_typeOneSubmat_one h
  obtain ⟨hb0, hb1, hb2, hb3⟩ := betti_from_submat_rank c₁ c₂ c₃ c₄
  refine ⟨by rw [rank_typeOneMat12, hr], by rw [rank_typeOneMat23, hr], rank_typeOneMat34,
    ?_, ?_, ?_, hb3⟩ <;> simp [hb0, hb1, hb2, hr]

end TypeOneMatricesAndBetti

end Papers.arxiv_2306_17409
