module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiko Miyamoto, "Rationality of
   holomorphic vertex operator algebras", arXiv:2303.12268, https://arxiv.org/abs/2303.12268,
   DOI: https://doi.org/10.1016/j.jalgebra.2024.06.036. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Vertex.Zhu.Induction
public import PaperLib.Algebra.Vertex.Zhu.SimpleModule
public import Papers.arxiv_2303_12268.JacobsonSemisimple
public import Papers.arxiv_2303_12268.UnitaryExtension

import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Holomorphic Zhu Radical, Unconditional Lemma 2, and Conformal Induction Infrastructure

Establishes the holomorphic Zhu-algebra radical identity, removes all auxiliary hypotheses from
Lemma 2 of Masahiko Miyamoto, *"Rationality of holomorphic vertex operator algebras"*
(`arXiv:2303.12268`, DOI `10.1016/j.jalgebra.2024.06.036`), and sets up the universal induction,
conformal-endomorphism, and Dixmier-scalar infrastructure required for Proposition 3:

1. **Holomorphic Zhu-kernel identity & unconditional Lemma 2**:
   For any simple grading-restricted CFT-type holomorphic complex VOA $V$, Zhu's simple-module
   theorem forces every maximal left ideal of $A(V)$ to contain $\ker(\mathrm{zhuVacuumEval})$,
   giving $\ker(\mathrm{zhuVacuumEval}) = J(A(V))$. Consequently, semisimplicity of $A(V)$ implies
   complete reducibility into copies of $V$ and rationality in every universe $v$; contrapositively,
   irrationality forces $J(A(V)) \neq 0$.
2. **Indecomposability of non-split self-extensions**:
   Defines `IsIndecomposable` for formal vertex modules and proves that any non-split extension
   $0 \to V \to \tilde{V} \to V \to 0$ with $V$ irreducible is indecomposable.
3. **Conformal endomorphism lift $\Phi_\omega$ and Dixmier scalar lemma**:
   Lifts the vacuum character $\psi : M(A(V)) \twoheadrightarrow V$ and central conformal
   multiplication $\Phi_\omega : M(A(V)) \to M(A(V))$ ($r \mapsto r \cdot [\omega]$), proves
   $L(0) = \Phi_\omega + d$ on $M(A(V))_{(d)}$ and $\Phi_\omega(M(A(V))) \le V \cdot J(A(V))$,
   and establishes Dixmier's scalar lemma for $\Phi_\omega$-irreducible quotients of countable
   complex dimension.

## Main declarations

- `ker_zhuVacuumEval_eq_jacobson_of_isHolomorphic`:
  $\ker(\mathrm{zhuVacuumEval}) = J(A(V))$ for holomorphic $V$.
- `isDirectSumOfCopies_of_isSemisimpleRing_of_isHolomorphic`,
  `isCompletelyReducible_of_isSemisimpleRing_of_isHolomorphic`,
  `isRationalIn_of_isSemisimpleRing_of_isHolomorphic`,
  `isRational_of_isSemisimpleRing_of_isHolomorphic`: unconditional Lemma 2.
- `jacobson_ne_bot_of_isHolomorphic_not_isRationalIn`,
  `jacobson_ne_bot_of_isHolomorphic_not_isRational`: nonvanishing Jacobson radical for
  irrational holomorphic $V$.
- `IsIndecomposable`, `isIndecomposable_of_nonSplit_extension`: indecomposability criterion.
- `vacuumEvalLift`, `conformalEndoLift`, `ncoeff_one_conformal_inducedModuleGrad_eq`,
  `conformalEndoLift_mem_generatedJacobson`: induced conformal lift infrastructure.
- `exists_scalar_of_hom_irreducible_of_rank_le_aleph0`,
  `rank_le_aleph0_quotient_of_generatedSubmodule_singleton`: countable-rank Dixmier lemma.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.12268`):
- Section 2 (lines 192–201) & Section 3, Lemma 2 (lines 379–413):
  `ker_zhuVacuumEval_eq_jacobson_of_isHolomorphic`,
  `isDirectSumOfCopies_of_isSemisimpleRing_of_isHolomorphic`,
  `isCompletelyReducible_of_isSemisimpleRing_of_isHolomorphic`,
  `isRationalIn_of_isSemisimpleRing_of_isHolomorphic`,
  `isRational_of_isSemisimpleRing_of_isHolomorphic`,
  `jacobson_ne_bot_of_isHolomorphic_not_isRational`.
- Section 3, Proposition 3 setup (lines 428–450): `IsIndecomposable`,
  `isIndecomposable_of_nonSplit_extension`, `vacuumEvalLift`, `conformalEndoLift`,
  `ncoeff_one_conformal_inducedModuleGrad_eq`, `exists_scalar_of_hom_irreducible_of_rank_le_aleph0`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_12268

open Finset PaperLib.Algebra.Vertex TauCeti VertexOperator
open PaperLib.Algebra.Vertex.FormalVertexAxioms (selfModule)
open scoped DirectSum VertexOperator

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Holomorphic Zhu-Kernel Identity and Unconditional Lemma 2 -/

section HolomorphicZhuKernel

private structure SimpleLeftMod {R : Type*} [Ring R] (I : Ideal R) where
  val : R ⧸ I

@[ext]
private theorem SimpleLeftMod.ext {R : Type*} [Ring R] {I : Ideal R}
    {x y : SimpleLeftMod I} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance instZeroSimpleLeftMod {R : Type*} [Ring R] (I : Ideal R) :
    Zero (SimpleLeftMod I) := ⟨⟨0⟩⟩

private instance instAddSimpleLeftMod {R : Type*} [Ring R] (I : Ideal R) :
    Add (SimpleLeftMod I) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance instNegSimpleLeftMod {R : Type*} [Ring R] (I : Ideal R) :
    Neg (SimpleLeftMod I) := ⟨fun x ↦ ⟨-x.val⟩⟩

private instance instSubSimpleLeftMod {R : Type*} [Ring R] (I : Ideal R) :
    Sub (SimpleLeftMod I) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance instAddCommGroupSimpleLeftMod {R : Type*} [Ring R] (I : Ideal R) :
    AddCommGroup (SimpleLeftMod I) where
  add_assoc x y z := SimpleLeftMod.ext (add_assoc x.val y.val z.val)
  zero_add x := SimpleLeftMod.ext (zero_add x.val)
  add_zero x := SimpleLeftMod.ext (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := SimpleLeftMod.ext (zero_nsmul x.val)
  nsmul_succ n x := SimpleLeftMod.ext (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := SimpleLeftMod.ext (zero_zsmul x.val)
  zsmul_succ' n x := SimpleLeftMod.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := SimpleLeftMod.ext (SubNegMonoid.zsmul_neg' n x.val)
  sub_eq_add_neg x y := SimpleLeftMod.ext (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := SimpleLeftMod.ext (neg_add_cancel x.val)
  add_comm x y := SimpleLeftMod.ext (add_comm x.val y.val)

private instance instSMulSimpleLeftMod {R : Type*} [Ring R] (I : Ideal R) :
    SMul R (SimpleLeftMod I) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

private instance instModuleSimpleLeftMod {R : Type*} [Ring R] (I : Ideal R) :
    Module R (SimpleLeftMod I) where
  one_smul x := SimpleLeftMod.ext (one_smul R x.val)
  mul_smul r s x := SimpleLeftMod.ext (mul_smul r s x.val)
  smul_zero r := SimpleLeftMod.ext (smul_zero r)
  smul_add r x y := SimpleLeftMod.ext (smul_add r x.val y.val)
  add_smul r s x := SimpleLeftMod.ext (add_smul r s x.val)
  zero_smul x := SimpleLeftMod.ext (zero_smul R x.val)

private instance instSMulComplexSimpleLeftMod {R : Type*} [Ring R] [Algebra ℂ R]
    (I : Ideal R) : SMul ℂ (SimpleLeftMod I) :=
  ⟨fun c x ↦ ⟨(algebraMap ℂ R c) • x.val⟩⟩

private instance instModuleComplexSimpleLeftMod {R : Type*} [Ring R] [Algebra ℂ R]
    (I : Ideal R) : Module ℂ (SimpleLeftMod I) where
  one_smul x := SimpleLeftMod.ext (by change (algebraMap ℂ R 1) • x.val = x.val; simp)
  mul_smul a b x := SimpleLeftMod.ext (by
    change (algebraMap ℂ R (a * b)) • x.val = (algebraMap ℂ R a) • ((algebraMap ℂ R b) • x.val)
    rw [map_mul, mul_smul])
  smul_zero a := SimpleLeftMod.ext (by change (algebraMap ℂ R a) • (0 : R ⧸ I) = 0; simp)
  smul_add a x y := SimpleLeftMod.ext (by
    change (algebraMap ℂ R a) • (x.val + y.val) =
      (algebraMap ℂ R a) • x.val + (algebraMap ℂ R a) • y.val
    rw [smul_add])
  add_smul a b x := SimpleLeftMod.ext (by
    change (algebraMap ℂ R (a + b)) • x.val =
      (algebraMap ℂ R a) • x.val + (algebraMap ℂ R b) • x.val
    rw [map_add, add_smul])
  zero_smul x := SimpleLeftMod.ext (by change (algebraMap ℂ R 0) • x.val = 0; simp)

private instance instIsScalarTowerComplexSimpleLeftMod {R : Type*} [Ring R] [Algebra ℂ R]
    (I : Ideal R) : IsScalarTower ℂ R (SimpleLeftMod I) where
  smul_assoc c r x := SimpleLeftMod.ext (by
    change (c • r) • x.val = (algebraMap ℂ R c) • (r • x.val)
    rw [Algebra.smul_def, mul_smul])

private def simpleLeftModLinearEquiv {R : Type*} [Ring R] (I : Ideal R) :
    SimpleLeftMod I ≃ₗ[R] R ⧸ I where
  toFun := SimpleLeftMod.val
  invFun := SimpleLeftMod.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma isSimpleModule_simpleLeftMod {R : Type*} [Ring R] {I : Ideal R}
    (hI : I.IsMaximal) : IsSimpleModule R (SimpleLeftMod I) :=
  (simpleLeftModLinearEquiv I).isSimpleModule_iff.mpr (isSimpleModule_iff_isCoatom.mpr hI.out)

private lemma map_moduleZeroMode {K V M₁ M₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
    (hgr : A.IsGradingRestricted L0 weight) [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] {W₁ : FormalVertexModule A M₁} {W₂ : FormalVertexModule A M₂}
    (f : FormalVertexModuleHom W₁ W₂) (a : V) (w : M₁) :
    f (VertexAlgebra.moduleZeroMode W₁ hgr a w) = VertexAlgebra.moduleZeroMode W₂ hgr a (f w) := by
  have hatop : a ∈ ⨆ k : ℤ, weight k := by rw [hgr.isInternal.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction (p := weight)
    (motive := fun v ↦ f (VertexAlgebra.moduleZeroMode W₁ hgr v w) =
      VertexAlgebra.moduleZeroMode W₂ hgr v (f w)) hatop
    (fun k v hv ↦ ?_) (by simp) (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
  rw [VertexAlgebra.moduleZeroMode_of_mem_weight W₁ hgr hv,
    VertexAlgebra.moduleZeroMode_of_mem_weight W₂ hgr hv, f.map_ncoeff]

private lemma mem_singularSubmodule_of_equiv {K V M₁ M₂ : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {weight : ℤ → Submodule K V}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {W₁ : FormalVertexModule A M₁} {W₂ : FormalVertexModule A M₂}
    (e : FormalVertexModuleEquiv W₁ W₂) {w : M₁}
      (hw : w ∈ VertexAlgebra.singularSubmodule W₁ weight) :
    e w ∈ VertexAlgebra.singularSubmodule W₂ weight := by
  rw [VertexAlgebra.mem_singularSubmodule_iff] at hw ⊢
  intro k v hv m hm
  rw [← e.map_ncoeff, hw k hv m hm, map_zero]

universe u v

/-- **Holomorphic Zhu-kernel identity**: for any simple grading-restricted CFT-type holomorphic
complex VOA `A`, the kernel of the vacuum character `zhuVacuumEval hgr hcft` equals the Jacobson
radical `Ring.jacobson (ZhuAlgebra hgr)`. -/
theorem ker_zhuVacuumEval_eq_jacobson_of_isHolomorphic
    {V : Type u} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ}
    {weight : ℤ → Submodule ℂ V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight) :
    RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) := by
  refine le_antisymm ?_ (jacobson_le_ker_zhuVacuumEval hgr hcft)
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine le_sInf fun I hI x hx ↦ ?_
  let R := VertexAlgebra.ZhuAlgebra hgr
  let Z := SimpleLeftMod I
  let _ : IsSimpleModule R Z := isSimpleModule_simpleLeftMod hI
  have hIrr := FormalVertexAxioms.simpleInducedModule_isIrreducible_complex hω hgr Z
  have hgrad := FormalVertexAxioms.simpleInducedModule_isNatGradable hgr Z
  have hHol' := VertexAlgebra.isHolomorphic_iff.mp hHol
  obtain ⟨e⟩ := hHol'.2 _ (FormalVertexAxioms.simpleInducedModule hgr Z)
    (FormalVertexAxioms.simpleInducedModuleGrad hgr Z) hgrad hIrr
  let z₀ : Z := ⟨Submodule.Quotient.mk (1 : R)⟩
  have hsing : e (FormalVertexAxioms.simpleInducedTopIncl hgr Z z₀) ∈
      VertexAlgebra.singularSubmodule (selfModule A) weight :=
    mem_singularSubmodule_of_equiv e
      (FormalVertexAxioms.simpleInducedTopIncl_mem_singularSubmodule hgr Z z₀)
  rw [singularSubmodule_selfModule_eq_weight_zero hgr hcft hHol'.1,
    (VertexAlgebra.isCftType_iff.mp hcft).2.2, Submodule.mem_span_singleton] at hsing
  obtain ⟨α, hα⟩ := hsing
  obtain ⟨a, rfl⟩ := VertexAlgebra.zhuMk_surjective hgr x
  have hzero : e (FormalVertexAxioms.simpleInducedTopIncl hgr Z
      (VertexAlgebra.zhuMk hgr a • z₀)) = 0 := by
    rw [← FormalVertexAxioms.moduleZeroMode_simpleInducedTopIncl hgr Z a z₀,
      ← FormalVertexModuleEquiv.coe_toFormalVertexModuleHom,
      map_moduleZeroMode hgr e.toFormalVertexModuleHom,
      FormalVertexModuleEquiv.coe_toFormalVertexModuleHom, ← hα, map_smul,
      moduleZeroMode_vacuum_eq_zhuVacuumEval_smul hgr hcft a]
    have hx' : zhuVacuumEval hgr hcft (VertexAlgebra.zhuMk hgr a) = 0 := by
      simpa [RingHom.mem_ker] using hx
    rw [hx', zero_smul, smul_zero]
  have hz_zero : VertexAlgebra.zhuMk hgr a • z₀ = 0 :=
    FormalVertexAxioms.simpleInducedTopIncl_injective hgr Z <|
      EquivLike.injective e (by rw [hzero, map_zero, map_zero])
  have hq : Submodule.Quotient.mk (VertexAlgebra.zhuMk hgr a * (1 : R)) = (0 : R ⧸ I) :=
    congrArg SimpleLeftMod.val hz_zero
  rw [mul_one] at hq
  exact (Submodule.Quotient.mk_eq_zero I).mp hq

/-- **Lemma 2 (unconditional direct-sum form)**: if `A` is a simple grading-restricted CFT-type
holomorphic complex VOA whose Zhu algebra `ZhuAlgebra hgr` is semisimple, then every `ℕ`-gradable
`A`-module `W` in any universe decomposes as a direct sum of copies of `A.selfModule`. -/
theorem isDirectSumOfCopies_of_isSemisimpleRing_of_isHolomorphic
    {V : Type u} {M : Type v} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
    {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight) [IsSemisimpleRing (VertexAlgebra.ZhuAlgebra hgr)]
    [AddCommGroup M] [Module ℂ M] {W : FormalVertexModule A M} {grad : ℕ → Submodule ℂ M}
    (hgrad : VertexAlgebra.IsNatGradable W weight grad) :
    VertexAlgebra.IsDirectSumOfCopies W (selfModule A) :=
  isDirectSumOfCopies_of_isSemisimpleRing hω hgr hcft
    (VertexAlgebra.isHolomorphic_iff.mp hHol).1
    (ker_zhuVacuumEval_eq_jacobson_of_isHolomorphic hω hgr hcft hHol).le hgrad

/-- **Lemma 2 (unconditional complete reducibility)**: if `A` is a simple grading-restricted
CFT-type holomorphic complex VOA whose Zhu algebra is semisimple, then every `ℕ`-gradable
`A`-module `W` in any universe is completely reducible. -/
theorem isCompletelyReducible_of_isSemisimpleRing_of_isHolomorphic
    {V : Type u} {M : Type v} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
    {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight) [IsSemisimpleRing (VertexAlgebra.ZhuAlgebra hgr)]
    [AddCommGroup M] [Module ℂ M] {W : FormalVertexModule A M} {grad : ℕ → Submodule ℂ M}
    (hgrad : VertexAlgebra.IsNatGradable W weight grad) :
    VertexAlgebra.IsCompletelyReducible W :=
  isCompletelyReducible_of_ker_zhuVacuumEval_eq_bot hω hgr hcft
    (VertexAlgebra.isHolomorphic_iff.mp hHol).1
    (ker_zhuVacuumEval_eq_bot_of_isSemisimpleRing hgr hcft
      (ker_zhuVacuumEval_eq_jacobson_of_isHolomorphic hω hgr hcft hHol).le) hgrad

/-- **Lemma 2 (unconditional rationality in universe `v`)**: if `A` is a simple grading-restricted
CFT-type holomorphic complex VOA whose Zhu algebra `ZhuAlgebra hgr` is semisimple, then `A` is
rational in every universe `v`. -/
theorem isRationalIn_of_isSemisimpleRing_of_isHolomorphic
    {V : Type u} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
    {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight) [IsSemisimpleRing (VertexAlgebra.ZhuAlgebra hgr)]
      :
    VertexAlgebra.IsRationalIn.{v} A weight :=
  isRationalIn_of_isSemisimpleRing.{v} hω hgr hcft
    (VertexAlgebra.isHolomorphic_iff.mp hHol).1
    (ker_zhuVacuumEval_eq_jacobson_of_isHolomorphic hω hgr hcft hHol).le

/-- **Lemma 2 (unconditional rationality)**: if `A` is a simple grading-restricted CFT-type
holomorphic complex VOA whose Zhu algebra `ZhuAlgebra hgr` is semisimple, then `A` is rational. -/
theorem isRational_of_isSemisimpleRing_of_isHolomorphic
    {V : Type u} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
    {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight) [IsSemisimpleRing (VertexAlgebra.ZhuAlgebra hgr)]
      :
    VertexAlgebra.IsRational A weight :=
  VertexAlgebra.isRational_iff.mpr
    (isRationalIn_of_isSemisimpleRing_of_isHolomorphic.{u} hω hgr hcft hHol)

/-- If a simple grading-restricted CFT-type holomorphic complex VOA is not rational in some
universe `v`, then the Jacobson radical of its Zhu algebra is nonzero. -/
theorem jacobson_ne_bot_of_isHolomorphic_not_isRationalIn
    {V : Type u} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
    {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight)
      (hNotRat : ¬ VertexAlgebra.IsRationalIn.{v} A weight) :
    Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) ≠ ⊥ := by
  intro hbot
  have hker : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom = ⊥ :=
    (ker_zhuVacuumEval_eq_jacobson_of_isHolomorphic hω hgr hcft hHol).trans hbot
  exact hNotRat (isRationalIn_of_ker_zhuVacuumEval_eq_bot.{v} hω hgr hcft
    (VertexAlgebra.isHolomorphic_iff.mp hHol).1 hker)

/-- If a simple grading-restricted CFT-type holomorphic complex VOA is irrational, then the Jacobson
radical of its Zhu algebra is nonzero. -/
theorem jacobson_ne_bot_of_isHolomorphic_not_isRational
    {V : Type u} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
    {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight) (hNotRat : ¬ VertexAlgebra.IsRational A weight) :
    Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) ≠ ⊥ :=
  jacobson_ne_bot_of_isHolomorphic_not_isRationalIn.{u, u} hω hgr hcft hHol
    (mt VertexAlgebra.isRational_iff.mpr hNotRat)

end HolomorphicZhuKernel

/-! ### 2. Indecomposable Modules and Non-Split Extensions -/

section Indecomposable

/-- A formal vertex module `W` over `A` is **indecomposable** if its underlying space is nontrivial
and admits no nontrivial complementary pair of vertex submodules (`U₁ ⊕ U₂ = ⊤`). -/
def IsIndecomposable {K V M : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} [AddCommGroup M] [Module K M]
    (W : FormalVertexModule A M) : Prop :=
  Nontrivial M ∧
    ¬ ∃ U₁ U₂ : Submodule K M,
      W.IsSubmodule U₁ ∧ W.IsSubmodule U₂ ∧ U₁ ≠ ⊥ ∧ U₂ ≠ ⊥ ∧ IsCompl U₁ U₂

/-- Definitional unfolding of `IsIndecomposable`. -/
lemma isIndecomposable_def {K V M : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} [AddCommGroup M] [Module K M]
    (W : FormalVertexModule A M) :
    IsIndecomposable W = (Nontrivial M ∧
      ¬ ∃ U₁ U₂ : Submodule K M,
        W.IsSubmodule U₁ ∧ W.IsSubmodule U₂ ∧ U₁ ≠ ⊥ ∧ U₂ ≠ ⊥ ∧ IsCompl U₁ U₂) := by rfl

/-- Characterization of `IsIndecomposable`. -/
@[simp, grind =] theorem isIndecomposable_iff {K V M : Type*} [Field K] [AddCommGroup V]
    [Module K V] {A : FormalVertexAxioms K V} [AddCommGroup M] [Module K M]
    {W : FormalVertexModule A M} :
    IsIndecomposable W ↔ Nontrivial M ∧
      ¬ ∃ U₁ U₂ : Submodule K M,
        W.IsSubmodule U₁ ∧ W.IsSubmodule U₂ ∧ U₁ ≠ ⊥ ∧ U₂ ≠ ⊥ ∧ IsCompl U₁ U₂ := Iff.rfl

private lemma isSubmodule_comap_subtype {K V M : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} [AddCommGroup M] [Module K M] {W : FormalVertexModule A M}
    {Ksub : Submodule K M} (hKsub : W.IsSubmodule Ksub) {U : Submodule K M}
    (hU : W.IsSubmodule U) : hKsub.submodule.IsSubmodule (U.comap Ksub.subtype) := by
  rw [FormalVertexModule.isSubmodule_iff]
  intro a x hx n
  change (((hKsub.submodule.field a)[[n]]) x : M) ∈ U
  rw [FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply]
  exact hU.ncoeff_mem a hx n

/-- Any non-split self-extension `0 → V ≃ ker ψ → W →[ψ] V → 0` of an irreducible complex vertex
algebra `A.selfModule` is indecomposable. -/
theorem isIndecomposable_of_nonSplit_extension {V M : Type*} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} [AddCommGroup M] [Module ℂ M] {W : FormalVertexModule A M}
    (hIrr : (selfModule A).IsIrreducible) {ψ : FormalVertexModuleHom W (selfModule A)}
    (hψ : Function.Surjective ψ)
    (eW : FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A))
    (hns : ¬ ∃ s : FormalVertexModuleHom (selfModule A) W,
      ψ.comp s = FormalVertexModuleHom.id (selfModule A)) :
    IsIndecomposable W := by
  have hVNontriv : Nontrivial V := hIrr.nontrivial
  have hMNontriv : Nontrivial M := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨m, rfl⟩ := hψ v
    exact ⟨⟨m, 0, fun hm ↦ hv (by rw [hm, map_zero])⟩⟩
  refine ⟨hMNontriv, ?_⟩
  rintro ⟨U₁, U₂, hU₁, hU₂, hU₁_ne, hU₂_ne, hC⟩
  let K : Submodule ℂ M := LinearMap.ker ψ.toLinearMap
  have hKIrr : ψ.isSubmodule_ker.submodule.IsIrreducible := eW.isIrreducible_iff.mpr hIrr
  have hnot_bot : ∀ U U' : Submodule ℂ M, W.IsSubmodule U → W.IsSubmodule U' →
      U ≠ ⊥ → IsCompl U U' → U.map ψ.toLinearMap ≠ ⊥ := by
    intro U U' hU hU' hUne hCU hmap
    have hUleK : U ≤ K := fun x hx ↦ by
      rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap]
      have hm : ψ x ∈ (⊥ : Submodule ℂ V) := hmap ▸ Submodule.mem_map_of_mem hx
      exact (Submodule.mem_bot ℂ).mp hm
    have hcom_ne : U.comap K.subtype ≠ ⊥ := fun h0 ↦ hUne <| eq_bot_iff.mpr fun x hx ↦ by
      have hx' : (⟨x, hUleK hx⟩ : K) ∈ U.comap K.subtype := hx
      rw [h0, Submodule.mem_bot] at hx'
      exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val hx')
    have hcom_top : U.comap K.subtype = ⊤ :=
      (hKIrr.eq_bot_or_eq_top (isSubmodule_comap_subtype ψ.isSubmodule_ker hU)).resolve_left
        hcom_ne
    have hKleU : K ≤ U := fun x hx ↦ by
      have : (⟨x, hx⟩ : K) ∈ U.comap K.subtype := hcom_top.symm ▸ Submodule.mem_top
      exact this
    have hUK : U = K := le_antisymm hUleK hKleU
    have hCK : IsCompl K U' := hUK ▸ hCU
    exact hns ((exists_section_iff_exists_isCompl_ker hψ).mpr ⟨U', hU', hCK⟩)
  have htop₁ : U₁.map ψ.toLinearMap = ⊤ :=
    (hIrr.eq_bot_or_eq_top (ψ.isSubmodule_map hU₁)).resolve_left
      (hnot_bot U₁ U₂ hU₁ hU₂ hU₁_ne hC)
  have htop₂ : U₂.map ψ.toLinearMap = ⊤ :=
    (hIrr.eq_bot_or_eq_top (ψ.isSubmodule_map hU₂)).resolve_left
      (hnot_bot U₂ U₁ hU₂ hU₁ hU₂_ne hC.symm)
  have hKle_of_top : ∀ U : Submodule ℂ M, W.IsSubmodule U → U.map ψ.toLinearMap = ⊤ → K ≤ U := by
    intro U hU hUtop
    rcases hKIrr.eq_bot_or_eq_top (isSubmodule_comap_subtype ψ.isSubmodule_ker hU) with hbot | htop
    · have hdisj : Disjoint K U := Submodule.disjoint_def.mpr fun x hxK hxU ↦ by
        have hx' : (⟨x, hxK⟩ : K) ∈ U.comap K.subtype := hxU
        rw [hbot, Submodule.mem_bot] at hx'
        exact congrArg Subtype.val hx'
      have hcodisj : Codisjoint K U := codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ by
        have hxU : ψ x ∈ U.map ψ.toLinearMap := hUtop.symm ▸ Submodule.mem_top
        obtain ⟨u, hu, hu_eq⟩ := Submodule.mem_map.mp hxU
        have hker : x - u ∈ K := by
          rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, map_sub]
          have hu_eq' : ψ u = ψ x := hu_eq
          rw [hu_eq', sub_self]
        rw [show x = (x - u) + u by abel]
        exact Submodule.add_mem_sup hker hu
      exact absurd ((exists_section_iff_exists_isCompl_ker hψ).mpr ⟨U, hU, hdisj, hcodisj⟩) hns
    · intro x hx
      have : (⟨x, hx⟩ : K) ∈ U.comap K.subtype := htop.symm ▸ Submodule.mem_top
      exact this
  have hKbot : K = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℂ).mpr <| Submodule.disjoint_def.mp hC.disjoint x
      (hKle_of_top U₁ hU₁ htop₁ hx) (hKle_of_top U₂ hU₂ htop₂ hx)
  have _ : Nontrivial K := hKIrr.nontrivial
  obtain ⟨k, hk⟩ := exists_ne (0 : K)
  exact hk (Subtype.ext ((Submodule.mem_bot ℂ).mp (hKbot ▸ k.2)))

end Indecomposable

/-! ### 3. Universal Induction Lifts `ψ`, `Φ_ω`, and Countable-Rank Dixmier Lemma -/

section ConformalInductionAndDixmier

section InductionLifts

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
  {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
  (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hcft : VertexAlgebra.IsCftType A weight)

private def vacuumEvalMap : VertexAlgebra.ZhuAlgebra hgr →ₗ[ℂ] V where
  toFun r := zhuVacuumEval hgr hcft r • A.vacuum
  map_add' r₁ r₂ := by rw [map_add, add_smul]
  map_smul' α r := by rw [map_smul, smul_eq_mul, mul_smul]; rfl

private lemma vacuumEvalMap_sing (r : VertexAlgebra.ZhuAlgebra hgr) :
    vacuumEvalMap hgr hcft r ∈ VertexAlgebra.singularSubmodule (selfModule A) weight :=
  (VertexAlgebra.singularSubmodule (selfModule A) weight).smul_mem _
    (grad_zero_le_singularSubmodule (hcft.selfModule_isNatGradable hgr) hgr.vacuum_mem)

private lemma vacuumEvalMap_zhu (a : V) (r : VertexAlgebra.ZhuAlgebra hgr) :
    VertexAlgebra.moduleZeroMode (selfModule A) hgr a (vacuumEvalMap hgr hcft r) =
      vacuumEvalMap hgr hcft (VertexAlgebra.zhuMk hgr a • r) := by
  simp only [vacuumEvalMap, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul]
  rw [moduleZeroMode_vacuum_eq_zhuVacuumEval_smul hgr hcft a, smul_smul, map_mul, mul_comm]

/-- The canonical vertex-module homomorphism `M(A(V)) → A.selfModule` lifting the vacuum
character `zhuVacuumEval hgr hcft : A(V) →ₐ[ℂ] ℂ`. -/
def vacuumEvalLift :
    FormalVertexModuleHom
      (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
      (selfModule A) :=
  FormalVertexAxioms.inducedModuleLift hgr (VertexAlgebra.ZhuAlgebra hgr) (selfModule A)
    (vacuumEvalMap hgr hcft) (vacuumEvalMap_sing hgr hcft) (vacuumEvalMap_zhu hgr hcft)

/-- On the top level, `vacuumEvalLift` maps `[1 ⊗ r]` to `zhuVacuumEval r • |0⟩`. -/
@[simp, grind =] theorem vacuumEvalLift_topIncl (r : VertexAlgebra.ZhuAlgebra hgr) :
    vacuumEvalLift hgr hcft
      (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) r) =
      zhuVacuumEval hgr hcft r • A.vacuum :=
  FormalVertexAxioms.inducedModuleLift_topIncl hgr _ _ _ _ _ r

/-- `vacuumEvalLift` maps `inducedModuleGrad hgr R d` into `weight (d : ℤ)` for all `d : ℕ`. -/
theorem vacuumEvalLift_mem_weight (d : ℕ)
    {x : FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)}
    (hx : x ∈ FormalVertexAxioms.inducedModuleGrad hgr (VertexAlgebra.ZhuAlgebra hgr) d) :
    vacuumEvalLift hgr hcft x ∈ weight (d : ℤ) :=
  FormalVertexAxioms.inducedModuleLift_mem_grad hgr (VertexAlgebra.ZhuAlgebra hgr)
    (selfModule A) (hcft.selfModule_isNatGradable hgr) (vacuumEvalMap hgr hcft)
    (vacuumEvalMap_sing hgr hcft) (vacuumEvalMap_zhu hgr hcft)
    (fun _ ↦ (weight 0).smul_mem _ hgr.vacuum_mem) d hx

/-- `vacuumEvalLift` is surjective onto `V` whenever `A.selfModule` is irreducible. -/
theorem vacuumEvalLift_surjective (hIrr : (selfModule A).IsIrreducible) :
    Function.Surjective (vacuumEvalLift hgr hcft) := by
  refine FormalVertexModuleHom.surjective_of_isIrreducible hIrr fun h0 ↦ ?_
  have h1 := DFunLike.congr_fun h0
    (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1)
  rw [vacuumEvalLift_topIncl, map_one, one_smul, FormalVertexModuleHom.zero_apply] at h1
  exact (VertexAlgebra.isCftType_iff.mp hcft).1 h1

/-- Top-level kernel characterization of `vacuumEvalLift`: `inducedModuleTopIncl r ∈ ker ψ` iff
`r ∈ ker zhuVacuumEval`. -/
theorem inducedModuleTopIncl_mem_ker_vacuumEvalLift_iff (r : VertexAlgebra.ZhuAlgebra hgr) :
    FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) r ∈
        LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap ↔
      r ∈ RingHom.ker (zhuVacuumEval hgr hcft).toRingHom := by
  rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, vacuumEvalLift_topIncl,
    RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_zero,
    or_iff_left (VertexAlgebra.isCftType_iff.mp hcft).1]

private def conformalEndoMap :
    VertexAlgebra.ZhuAlgebra hgr →ₗ[ℂ]
      FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr) where
  toFun r := FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr)
    (r * VertexAlgebra.zhuMk hgr ω)
  map_add' r₁ r₂ := by rw [add_mul, map_add]
  map_smul' α r := by rw [smul_mul_assoc, map_smul]; rfl

private lemma conformalEndoMap_sing (r : VertexAlgebra.ZhuAlgebra hgr) :
    conformalEndoMap hgr r ∈
      VertexAlgebra.singularSubmodule
        (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
        weight :=
  FormalVertexAxioms.inducedModuleTopIncl_mem_singularSubmodule hgr _ _

private lemma conformalEndoMap_zhu (a : V) (r : VertexAlgebra.ZhuAlgebra hgr) :
    VertexAlgebra.moduleZeroMode
      (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)) hgr a
        (conformalEndoMap hgr r) =
      conformalEndoMap hgr (VertexAlgebra.zhuMk hgr a • r) := by
  simp only [conformalEndoMap, LinearMap.coe_mk, AddHom.coe_mk,
    FormalVertexAxioms.moduleZeroMode_inducedModuleTopIncl, smul_eq_mul, mul_assoc]

/-- The vertex-module endomorphism `Φ_ω : M(A(V)) → M(A(V))` lifting right multiplication by the
central conformal class `[ω] : A(V)`. -/
def conformalEndoLift :
    FormalVertexModuleHom
      (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
      (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)) :=
  FormalVertexAxioms.inducedModuleLift hgr (VertexAlgebra.ZhuAlgebra hgr)
    (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
    (conformalEndoMap hgr) (conformalEndoMap_sing hgr) (conformalEndoMap_zhu hgr)

/-- On the top level, `conformalEndoLift` maps `[1 ⊗ r]` to `[1 ⊗ (r * [ω])]`. -/
@[simp, grind =] theorem conformalEndoLift_topIncl (r : VertexAlgebra.ZhuAlgebra hgr) :
    conformalEndoLift hgr
      (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) r) =
      FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr)
        (r * VertexAlgebra.zhuMk hgr ω) :=
  FormalVertexAxioms.inducedModuleLift_topIncl hgr _ _ _ _ _ r

private lemma commutator_L0_ncoeff_induced (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (W : FormalVertexModule A M) {q : ℤ} {a : V} (ha : a ∈ weight q) (r : ℤ) (x : M) :
    ((W.field ω)[[1]]) (((W.field a)[[r]]) x) - ((W.field a)[[r]]) (((W.field ω)[[1]]) x) =
      ((q - r - 1 : ℤ) : ℂ) • ((W.field a)[[r]]) x := by
  have hcomm := LinearMap.congr_fun (W.lie_ncoeff_natCast ω a 1 r) x
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, Nat.cast_one,
    LinearMap.sum_apply, sum_range_succ, sum_range_one] at hcomm
  simp only [Nat.cast_zero, Nat.cast_one, Nat.choose_zero_right, Nat.choose_self, one_smul,
    sub_zero, add_sub_cancel_left, hω.ncoeff_zero_eq_translation, W.ncoeff_field_translation,
    LinearMap.smul_apply] at hcomm
  have ha1 : ((A.field ω)[[1]]) a = (q : ℂ) • a := by
    simpa [FormalVertexAxioms.virasoroMode_apply] using hgr.eigenspace q ha
  rw [ha1, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply,
    ← Int.cast_smul_eq_zsmul ℂ, ← add_smul] at hcomm
  rw [hcomm]; congr 1; push_cast; ring

end InductionLifts

section ConformalInduction

/-- On degree `d` of `M(A(V))`, `L(0) = ω_{(1)}` acts as `Φ_ω + d • id`. -/
theorem ncoeff_one_conformal_inducedModuleGrad_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c) (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (d : ℕ) {x : FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)}
    (hx : x ∈ FormalVertexAxioms.inducedModuleGrad hgr (VertexAlgebra.ZhuAlgebra hgr) d) :
    (((FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[1]]) x =
      conformalEndoLift hgr x + (d : ℂ) • x := by
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  induction d using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    cases d with
    | zero =>
      rw [← FormalVertexAxioms.range_inducedModuleTopIncl] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [← VertexAlgebra.moduleZeroMode_conformal M hω hgr,
        FormalVertexAxioms.moduleZeroMode_inducedModuleTopIncl, smul_eq_mul,
        VertexAlgebra.zhuMk_conformal_comm hω hgr r, conformalEndoLift_topIncl, Nat.cast_zero,
        zero_smul, add_zero]
    | succ d₀ =>
      let E : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R) :=
        LinearMap.ker (((M.field ω)[[1]]) - (conformalEndoLift hgr).toLinearMap -
          ((d₀ + 1 : ℕ) : ℂ) • LinearMap.id)
      have hle : FormalVertexAxioms.inducedModuleGrad hgr R (d₀ + 1) ≤ E := by
        rw [FormalVertexAxioms.inducedModuleGrad_def, Submodule.map_le_iff_le_comap]
        refine (VertexAlgebra.vermaGrad_succ_le_span hgr R (Nat.succ_pos d₀)).trans
          (Submodule.span_le.mpr ?_)
        rintro _ ⟨q, a, r, d', v', ha, hd', hdeg, hv', rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          FormalVertexModuleHom.coe_toLinearMap, ← VertexAlgebra.ncoeff_vermaField,
          ← FormalVertexAxioms.ncoeff_inducedModuleField_mk,
          ← FormalVertexAxioms.inducedModule_field]
        let y : FormalVertexAxioms.InducedModule hgr R :=
          FormalVertexAxioms.inducedModuleMk hgr R v'
        have hy_grad : y ∈ FormalVertexAxioms.inducedModuleGrad hgr R d' := by
          rw [FormalVertexAxioms.inducedModuleGrad_def]; exact Submodule.mem_map_of_mem hv'
        have hcomm := commutator_L0_ncoeff_induced hω hgr M ha r y
        have hih := ih d' hd' hy_grad
        rw [hih, map_add, map_smul, ← (conformalEndoLift hgr).map_ncoeff] at hcomm
        have heq := eq_add_of_sub_eq hcomm
        have hcast : ((q - r - 1 : ℤ) : ℂ) + (d' : ℂ) = ((d₀ + 1 : ℕ) : ℂ) := by
          have hz : (q - r - 1 : ℤ) + (d' : ℤ) = ((d₀ + 1 : ℕ) : ℤ) := by omega
          exact_mod_cast hz
        rw [heq]
        change (((q - r - 1 : ℤ) : ℂ) • ((M.field a)[[r]]) y +
          (conformalEndoLift hgr (((M.field a)[[r]]) y) +
            (d' : ℂ) • ((M.field a)[[r]]) y)) -
          conformalEndoLift hgr (((M.field a)[[r]]) y) -
          ((d₀ + 1 : ℕ) : ℂ) • ((M.field a)[[r]]) y = 0
        have hsum : ((q - r - 1 : ℤ) : ℂ) • ((M.field a)[[r]]) y +
            (conformalEndoLift hgr (((M.field a)[[r]]) y) +
              (d' : ℂ) • ((M.field a)[[r]]) y) =
            conformalEndoLift hgr (((M.field a)[[r]]) y) +
              ((d₀ + 1 : ℕ) : ℂ) • ((M.field a)[[r]]) y := by
          rw [← hcast, add_smul]; abel
        rw [hsum]; abel
      have hxE := LinearMap.mem_ker.mp (hle hx)
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        FormalVertexModuleHom.coe_toLinearMap] at hxE
      have hxE' : (((M.field ω)[[1]]) x) - conformalEndoLift hgr x =
          ((d₀ + 1 : ℕ) : ℂ) • x := by
        simpa [zero_add] using eq_add_of_sub_eq hxE
      exact (eq_add_of_sub_eq hxE').trans (add_comm _ _)

/-- Whenever `[ω] ∈ ker zhuVacuumEval` (in fact `[ω] ∈ J(A(V))`), `conformalEndoLift` maps all of
`M(A(V))` into `V · ker zhuVacuumEval`. -/
theorem conformalEndoLift_mem_generatedJacobson {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c) (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hcft : VertexAlgebra.IsCftType A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr))
    (x : FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)) :
    conformalEndoLift hgr x ∈
      VertexAlgebra.generatedSubmodule
        (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) ''
          (Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) :
            Set (VertexAlgebra.ZhuAlgebra hgr))) := by
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let W₁ := VertexAlgebra.generatedSubmodule M
    (FormalVertexAxioms.inducedModuleTopIncl hgr R '' (Ring.jacobson R : Set R))
  have hω_ker : VertexAlgebra.zhuMk hgr ω ∈
      RingHom.ker (zhuVacuumEval hgr hcft).toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact zhuVacuumEval_zhuMk_of_pos hgr hcft (by omega)
      (VertexAlgebra.mem_weight_two_of_isConformalVector hω hgr)
  have hω_J : VertexAlgebra.zhuMk hgr ω ∈ Ring.jacobson R := hJeq ▸ hω_ker
  have htop_le : (⊤ : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R)) ≤
      W₁.comap (conformalEndoLift hgr).toLinearMap := by
    rw [← FormalVertexAxioms.generatedSubmodule_inducedModuleGrad_zero hgr R]
    refine (VertexAlgebra.generatedSubmodule_le_iff
      ((conformalEndoLift hgr).isSubmodule_comap
        (VertexAlgebra.isSubmodule_generatedSubmodule M _))).mpr ?_
    intro y hy
    rw [SetLike.mem_coe, ← FormalVertexAxioms.range_inducedModuleTopIncl] at hy
    obtain ⟨r, rfl⟩ := hy
    rw [SetLike.mem_coe, Submodule.mem_comap, FormalVertexModuleHom.coe_toLinearMap,
      conformalEndoLift_topIncl]
    refine VertexAlgebra.subset_generatedSubmodule M _ ⟨r * VertexAlgebra.zhuMk hgr ω, ?_, rfl⟩
    exact (Ring.jacobson R).mul_mem_left r hω_J
  exact htop_le Submodule.mem_top

end ConformalInduction

section CountableDixmier

private lemma aeval_bijective_of_sub_smul_bijective {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {T : Module.End ℂ Z} (hbij : ∀ μ : ℂ, Function.Bijective (T - μ • (1 : Module.End ℂ Z))) :
    ∀ P : Polynomial ℂ, P ≠ 0 → Function.Bijective (Polynomial.aeval T P) := by
  intro P
  induction hdeg : P.natDegree using Nat.strong_induction_on generalizing P with
  | ind d ih =>
    intro hP0
    cases d with
    | zero =>
      have hPC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have ha0 : P.coeff 0 ≠ 0 := fun h0 ↦ hP0 (by rw [hPC, h0, map_zero])
      rw [hPC, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨(P.coeff 0)⁻¹ • y, ?_⟩⟩
      · simp only [LinearMap.smul_apply, one_apply_eq_self] at h
        exact smul_right_injective Z ha0 h
      · simp only [LinearMap.smul_apply, one_apply_eq_self, smul_inv_smul₀ ha0]
    | succ d' =>
      have hdeg_ne : P.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hP0, hdeg]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d')
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root P hdeg_ne
      obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hμ
      have hQ0 : Q ≠ 0 := fun h0 ↦ hP0 (by rw [hPQ, h0, mul_zero])
      have hQdeg : Q.natDegree = d' := by
        have hlin : (Polynomial.X - Polynomial.C μ).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C μ
        have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero μ) hQ0
        rw [← hPQ, hdeg, hlin] at hmul; omega
      have hlin_eq : Polynomial.aeval T (Polynomial.X - Polynomial.C μ) =
          T - μ • (1 : Module.End ℂ Z) := by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [hPQ, map_mul, hlin_eq]
      exact (hbij μ).comp (ih d' (Nat.lt_succ_self d') Q hQdeg hQ0)

/-- **Countable-rank Dixmier lemma for `FormalVertexModuleHom` endomorphisms**: if `Z` has
countable complex rank and admits no nontrivial proper `T`-invariant vertex submodules, then `T`
acts as a scalar `c₀ : ℂ` on `Z`. -/
theorem exists_scalar_of_hom_irreducible_of_rank_le_aleph0.{uV, uZ} {V : Type uV} {Z : Type uZ}
    [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V} [AddCommGroup Z] [Module ℂ Z]
    {W : FormalVertexModule A Z} (hNontriv : Nontrivial Z) (T : FormalVertexModuleHom W W)
    (hTIrr : ∀ U : Submodule ℂ Z, W.IsSubmodule U → (∀ z ∈ U, T z ∈ U) → U = ⊥ ∨ U = ⊤)
    (hrk : Module.rank ℂ Z ≤ Cardinal.aleph0) :
    ∃ c₀ : ℂ, ∀ z : Z, T z = c₀ • z := by
  classical
  by_contra hno
  push Not at hno
  let TK : Module.End ℂ Z := T.toLinearMap
  have hbij : ∀ μ : ℂ, Function.Bijective (TK - μ • (1 : Module.End ℂ Z)) := by
    intro μ
    let fμ : FormalVertexModuleHom W W :=
      { toLinearMap := TK - μ • (1 : Module.End ℂ Z)
        map_ncoeff' := fun a n z ↦ by
          simp only [TK, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
            FormalVertexModuleHom.coe_toLinearMap, map_sub, map_smul,
            FormalVertexModuleHom.map_ncoeff] }
    have hfμ_ne : fμ ≠ 0 := fun h0 ↦ by
      obtain ⟨z, hz⟩ := hno μ
      have hfz := DFunLike.congr_fun h0 z
      change T z - μ • z = 0 at hfz
      exact hz (sub_eq_zero.mp hfz)
    have hker_inv : ∀ z ∈ LinearMap.ker fμ.toLinearMap, T z ∈ LinearMap.ker fμ.toLinearMap :=
      fun z hz ↦ by
        rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap] at hz ⊢
        change T (T z) - μ • T z = 0
        have hz' : T z - μ • z = 0 := hz
        rw [← map_smul T μ z, ← map_sub T, hz', map_zero]
    have hrange_inv :
        ∀ z ∈ LinearMap.range fμ.toLinearMap, T z ∈ LinearMap.range fμ.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      refine ⟨T x, ?_⟩
      change T (T x) - μ • T x = T (T x - μ • x)
      rw [map_sub, map_smul]
    have hker : LinearMap.ker fμ.toLinearMap = ⊥ :=
      (hTIrr _ fμ.isSubmodule_ker hker_inv).resolve_right fun htop ↦
        hfμ_ne (FormalVertexModuleHom.ext fun z ↦
          LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top))
    have hrange : LinearMap.range fμ.toLinearMap = ⊤ :=
      (hTIrr _ fμ.isSubmodule_range hrange_inv).resolve_left fun hbot ↦
        hfμ_ne (FormalVertexModuleHom.ext fun z ↦
          (Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self fμ.toLinearMap z))
    exact ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩
  obtain ⟨z₁, hz₁⟩ := exists_ne (0 : Z)
  let w : ℂ → Z := fun μ ↦
    (LinearEquiv.ofBijective (TK - μ • (1 : Module.End ℂ Z)) (hbij μ)).symm z₁
  have hw_eq : ∀ μ : ℂ, (TK - μ • (1 : Module.End ℂ Z)) (w μ) = z₁ := fun μ ↦
    (LinearEquiv.ofBijective (TK - μ • (1 : Module.End ℂ Z)) (hbij μ)).apply_symm_apply z₁
  have hw_ind : LinearIndependent ℂ w := by
    rw [linearIndependent_iff']
    intro s g hsum μ hμ
    let Q : Polynomial ℂ := ∏ ν ∈ s, (Polynomial.X - Polynomial.C ν)
    let Q_of (ν : ℂ) : Polynomial ℂ := ∏ η ∈ s.erase ν, (Polynomial.X - Polynomial.C η)
    let P : Polynomial ℂ := ∑ ν ∈ s, Polynomial.C (g ν) * Q_of ν
    have hQ_fac : ∀ ν ∈ s, Q = Q_of ν * (Polynomial.X - Polynomial.C ν) := fun ν hν ↦ by
      rw [mul_comm]; exact (Finset.mul_prod_erase s _ hν).symm
    have hPz₁ : Polynomial.aeval TK P z₁ = 0 := by
      have h0 : Polynomial.aeval TK Q (∑ ν ∈ s, g ν • w ν) = 0 := by rw [hsum, map_zero]
      rw [map_sum] at h0
      have hterm : ∀ ν ∈ s, Polynomial.aeval TK Q (g ν • w ν) =
          Polynomial.aeval TK (Polynomial.C (g ν) * Q_of ν) z₁ :=
        fun ν hν ↦ by
          rw [map_smul, hQ_fac ν hν, map_mul, mul_apply_eq_comp, map_sub, Polynomial.aeval_X,
            Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, hw_eq ν, map_mul,
            Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
            LinearMap.smul_apply, one_apply_eq_self]
      rw [Finset.sum_congr rfl hterm] at h0
      simpa only [P, map_sum, LinearMap.sum_apply] using h0
    have hP0 : P = 0 := by
      by_contra hPne
      exact hz₁ ((aeval_bijective_of_sub_smul_bijective hbij P hPne).1 (by rw [hPz₁, map_zero]))
    have heval : Polynomial.eval μ P = 0 := by rw [hP0, Polynomial.eval_zero]
    have heval_eq : Polynomial.eval μ P = ∑ ν ∈ s, g ν * ∏ η ∈ s.erase ν, (μ - η) := by
      change Polynomial.evalRingHom μ P = _
      simp only [P, Q_of, map_sum, map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [heval_eq] at heval
    have hsingle : (∑ ν ∈ s, g ν * ∏ η ∈ s.erase ν, (μ - η)) =
        g μ * ∏ η ∈ s.erase μ, (μ - η) := by
      rw [← Finset.add_sum_erase _ _ hμ]
      have hrest : ∑ ν ∈ s.erase μ, g ν * ∏ η ∈ s.erase ν, (μ - η) = 0 :=
        Finset.sum_eq_zero fun ν hν ↦ by
          have hμν : μ ∈ s.erase ν := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hν).1.symm, hμ⟩
          rw [Finset.prod_eq_zero hμν (sub_self μ), mul_zero]
      rw [hrest, add_zero]
    rw [hsingle] at heval
    have hprod_ne : ∏ η ∈ s.erase μ, (μ - η) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun η hη ↦ sub_ne_zero.mpr (Finset.mem_erase.mp hη).1.symm
    exact (mul_eq_zero.mp heval).resolve_right hprod_ne
  have hle_rk : Cardinal.lift.{uZ} (Cardinal.mk ℂ) ≤ Cardinal.lift.{0} (Module.rank ℂ Z) :=
    hw_ind.cardinal_lift_le_rank
  have hrk_le : Cardinal.lift.{0} (Module.rank ℂ Z) ≤ Cardinal.aleph0 := by
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{0}.mpr hrk
  have hlt : Cardinal.aleph0 < Cardinal.lift.{uZ} (Cardinal.mk ℂ) := by
    rw [← Cardinal.lift_aleph0.{uZ, 0}]
    exact Cardinal.lift_lt.mpr (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  exact not_lt_of_ge (hle_rk.trans hrk_le) hlt

/-- Any quotient of a vertex submodule `W.generatedSubmodule {u}` over a grading-restricted complex
VOA has countable complex rank (`≤ ℵ₀`). -/
theorem rank_le_aleph0_quotient_of_generatedSubmodule_singleton {V M : Type*}
    [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V} {L0 : V →ₗ[ℂ] V}
    {weight : ℤ → Submodule ℂ V} (hgr : A.IsGradingRestricted L0 weight)
    [AddCommGroup M] [Module ℂ M] {W : FormalVertexModule A M} {u : M}
    {Q : Submodule ℂ M} {U : Submodule ℂ M} (hU : U = VertexAlgebra.generatedSubmodule W {u}) :
    Module.rank ℂ (U.map Q.mkQ) ≤ Cardinal.aleph0 := by
  classical
  have hfg : ∀ k : ℤ, ∃ F : Finset V, weight k ≤ Submodule.span ℂ (F : Set V) := fun k ↦ by
    have _ : Module.Finite ℂ (weight k) := hgr.finiteDim k
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := weight k)
    refine ⟨s.image Subtype.val, fun x hx ↦ ?_⟩
    have hx' : (⟨x, hx⟩ : weight k) ∈ Submodule.span ℂ (s : Set (weight k)) := by
      rw [hs]; trivial
    have hmap := Submodule.mem_map_of_mem (f := (weight k).subtype) hx'
    rwa [Submodule.map_span, ← Finset.coe_image] at hmap
  choose F hF using hfg
  let S : Set V := ⋃ k : ℤ, (F k : Set V)
  have hS_cnt : S.Countable := Set.countable_iUnion fun k ↦ (F k).countable_toSet
  have hS_span : Submodule.span ℂ S = ⊤ := eq_top_iff.mpr <| by
    rw [← hgr.isInternal.submodule_iSup_eq_top]
    exact iSup_le fun k ↦ (hF k).trans (Submodule.span_mono (Set.subset_iUnion (fun k ↦
      (F k : Set V)) k))
  let T : Set M := { y : M | ∃ (v : V) (n : ℤ), v ∈ S ∧ y = ((W.field v)[[n]]) u }
  have hT_cnt : T.Countable := by
    let g : S × ℤ → M := fun p ↦ ((W.field p.1.1)[[p.2]]) u
    have hT_sub : T ⊆ Set.range g := by
      rintro _ ⟨v, n, hv, rfl⟩; exact ⟨⟨⟨v, hv⟩, n⟩, rfl⟩
    have _ : Countable S := hS_cnt.to_subtype
    exact (Set.countable_range g).mono hT_sub
  have hU_le : U ≤ Submodule.span ℂ T := by
    rw [hU, VertexAlgebra.generatedSubmodule_eq_span_ncoeff W, Submodule.span_le]
    rintro _ ⟨v, n, s, hs, rfl⟩
    rw [Set.mem_singleton_iff.mp hs]
    have hv_span : v ∈ Submodule.span ℂ S := hS_span.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun a _ ↦ ((W.field a)[[n]]) u ∈ Submodule.span ℂ T)
      (fun a ha ↦ Submodule.subset_span ⟨a, n, ha, rfl⟩)
      (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by
        simp only [map_add, Pi.add_apply, LinearMap.add_apply]
        exact Submodule.add_mem _ h₁ h₂)
      (fun r _ _ h₁ ↦ by
        simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply]
        exact Submodule.smul_mem _ r h₁) hv_span
  let f : M →ₗ[ℂ] (M ⧸ Q) := Q.mkQ
  have hmap_le : U.map f ≤ Submodule.span ℂ (f '' T) := by
    rw [← Submodule.map_span]
    exact Submodule.map_mono hU_le
  have hrk_sub : Module.rank ℂ (U.map f) ≤ Module.rank ℂ (Submodule.span ℂ (f '' T)) :=
    Submodule.rank_mono hmap_le
  exact hrk_sub.trans ((rank_span_le (f '' T)).trans
    (Cardinal.mk_le_aleph0_iff.mpr (hT_cnt.image f).to_subtype))

end CountableDixmier

end ConformalInductionAndDixmier

end Papers.arxiv_2303_12268
