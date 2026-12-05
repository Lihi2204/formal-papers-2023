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

public import Papers.arxiv_2303_12268.HolomorphicZhu
public import Papers.arxiv_2303_12268.JacobsonSemisimple
public import Papers.arxiv_2303_12268.PropositionThree
public import Papers.arxiv_2303_12268.UnitaryExtension

import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Order.Zorn

/-!
# Rationality of Unitary Holomorphic Vertex Operator Algebras

Completes Case 2 (`u ∉ V · J(A(V))`) of Proposition 3 and Theorem 1 of Masahiko Miyamoto,
*"Rationality of holomorphic vertex operator algebras"* (`arXiv:2303.12268`, DOI
`10.1016/j.jalgebra.2024.06.036`):

1. **Proposition 3 (`nonsplitextension`)**:
   If $V$ is a simple grading-restricted CFT-type holomorphic complex VOA that is not rational,
   then $J(A(V)) \neq 0$, and combining Case 1 (`nonSplit_extension_case_mem`) with Case 2
   ($u \notin V \cdot J(A(V))$ via Zorn's lemma on $M(A(V)) / (V \cdot J(A(V)))$) yields an
   indecomposable $V$-module $\tilde{V}$ and a submodule $W \le \tilde{V}$ with
   $\tilde{V}/W \simeq V \simeq W$ (a non-split self-extension $0 \to V \to \tilde{V} \to V \to 0$).
2. **Theorem 1 (`Main`)**:
   Combining Proposition 3 with Section 2 (`not_isHolomorphic_of_nonSplit_extension`), every
   unitary simple grading-restricted CFT-type holomorphic complex VOA $V$ is rational in every
   universe (`A.IsRationalIn.{v} weight`, in particular `A.IsRational weight`), and every
   $\mathbb{N}$-gradable $V$-module decomposes as a direct sum of copies of $V$.
3. **Intended-domain non-vacuity witness**:
   Instantiates Theorem 1 on the concrete unitary holomorphic CFT-type VOA $(\mathbb{C}, 0)$.

## Main declarations

- `exists_nonSplit_selfExtension_of_jacobson_ne_bot`,
  `nonsplit_extension_of_isHolomorphic_not_isRationalIn`,
  `nonsplit_extension_of_isHolomorphic_not_isRational`: Proposition 3.
- `jacobson_eq_bot_of_isUnitarilyHolomorphic`, `isRationalIn_of_isUnitarilyHolomorphic`,
  `isRational_of_isUnitarilyHolomorphic`, `isDirectSumOfCopies_of_isUnitarilyHolomorphic`:
  Theorem 1.
- `unitary_holomorphic_rational_zero_derivation_complex_witness`: non-vacuity witness for
  Theorem 1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.12268`):
- Section 3, Proposition 3 (lines 368–372, 428–451):
  `exists_nonSplit_selfExtension_of_jacobson_ne_bot`,
  `nonsplit_extension_of_isHolomorphic_not_isRationalIn`,
  `nonsplit_extension_of_isHolomorphic_not_isRational`.
- Section 1 & Section 3, Theorem 1 (lines 164–169, 453–458):
  `jacobson_eq_bot_of_isUnitarilyHolomorphic`, `isRationalIn_of_isUnitarilyHolomorphic`,
  `isRational_of_isUnitarilyHolomorphic`, `isDirectSumOfCopies_of_isUnitarilyHolomorphic`.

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

/-! ### 1. Proposition 3, Case 2 (`u ∉ V · J(A(V))`) and Full Proposition 3 -/

section PropositionThree

universe u v

private abbrev inducedJac {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {weight : ℤ → Submodule ℂ V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) :
    Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)) :=
  VertexAlgebra.generatedSubmodule
    (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
    (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) ''
      (Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) :
        Set (VertexAlgebra.ZhuAlgebra hgr)))

private lemma inducedJac_isSubmodule {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {weight : ℤ → Submodule ℂ V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) :
    (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule
      (inducedJac hgr) :=
  VertexAlgebra.isSubmodule_generatedSubmodule
    (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)) _

private lemma inducedJac_le_ker {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {weight : ℤ → Submodule ℂ V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr)) :
    inducedJac hgr ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap :=
  (VertexAlgebra.generatedSubmodule_le_iff
    (vacuumEvalLift hgr hcft).isSubmodule_ker).mpr fun _ ⟨r, hr, hrx⟩ ↦
      hrx ▸ (inducedModuleTopIncl_mem_ker_vacuumEvalLift_iff hgr hcft r).mpr (hJeq ▸ hr)

private lemma case_notMem_u₁_mem_K₁ {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {weight : ℤ → Submodule ℂ V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr)) :
    (inducedJac hgr).mkQ ((((FormalVertexAxioms.inducedModule hgr
      (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
      (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1)) ∈
      LinearMap.ker ((inducedJac_isSubmodule hgr).lift (vacuumEvalLift hgr hcft)
        (inducedJac_le_ker hgr hcft hJeq)).toLinearMap := by
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let ψ := vacuumEvalLift hgr hcft
  let v₁ := FormalVertexAxioms.inducedModuleTopIncl hgr R (1 : R)
  change ((inducedJac_isSubmodule hgr).lift ψ (inducedJac_le_ker hgr hcft hJeq))
    (Submodule.Quotient.mk (((M.field ω)[[0]]) v₁)) = 0
  rw [(inducedJac_isSubmodule hgr).lift_mk, ψ.map_ncoeff]
  dsimp [ψ, v₁]
  rw [vacuumEvalLift_topIncl, map_one, one_smul, FormalVertexAxioms.selfModule_field,
    A.ncoeff_field_apply_vacuum_of_nonneg ω 0 le_rfl]

private lemma case_notMem_Ngrad_zero {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {weight : ℤ → Submodule ℂ V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr)) :
    ((FormalVertexAxioms.inducedModuleGrad hgr (VertexAlgebra.ZhuAlgebra hgr) 0).map
      (inducedJac hgr).mkQ) =
      Submodule.span ℂ
        {(inducedJac hgr).mkQ (FormalVertexAxioms.inducedModuleTopIncl hgr
          (VertexAlgebra.ZhuAlgebra hgr) 1)} := by
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let W₁ := inducedJac hgr
  let v₁ := FormalVertexAxioms.inducedModuleTopIncl hgr R (1 : R)
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (Submodule.mem_map_of_mem (FormalVertexAxioms.inducedModuleTopIncl_mem_grad_zero hgr R 1))))
  rintro _ ⟨y, hy, rfl⟩
  change y ∈ FormalVertexAxioms.inducedModuleGrad hgr R 0 at hy
  rw [← FormalVertexAxioms.range_inducedModuleTopIncl] at hy
  obtain ⟨r, rfl⟩ := hy
  have hdiff : FormalVertexAxioms.inducedModuleTopIncl hgr R r - zhuVacuumEval hgr hcft r • v₁ ∈
      W₁ := by
    have hmemJ : r - zhuVacuumEval hgr hcft r • (1 : R) ∈ Ring.jacobson R := by
      dsimp only [R]
      rw [← hJeq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_smul,
        map_one, smul_eq_mul, mul_one, sub_self]
    have hincl : FormalVertexAxioms.inducedModuleTopIncl hgr R
        (r - zhuVacuumEval hgr hcft r • (1 : R)) ∈ W₁ :=
      VertexAlgebra.subset_generatedSubmodule M _ ⟨_, hmemJ, rfl⟩
    simpa [map_sub, map_smul, v₁] using hincl
  have hmk_eq : W₁.mkQ (FormalVertexAxioms.inducedModuleTopIncl hgr R r) =
      zhuVacuumEval hgr hcft r • W₁.mkQ v₁ := by
    rw [← sub_eq_zero]
    change Submodule.Quotient.mk (FormalVertexAxioms.inducedModuleTopIncl hgr R r) -
      zhuVacuumEval hgr hcft r • Submodule.Quotient.mk v₁ = 0
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
    exact (Submodule.Quotient.mk_eq_zero W₁).mpr hdiff
  rw [hmk_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private lemma case_notMem_N_natGradable_and_L0 {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr)) :
    let R := VertexAlgebra.ZhuAlgebra hgr
    let N := (inducedJac_isSubmodule hgr).quotient
    let Ngrad : ℕ → Submodule ℂ (FormalVertexAxioms.InducedModule hgr R ⧸ inducedJac hgr) :=
      fun d ↦ (FormalVertexAxioms.inducedModuleGrad hgr R d).map (inducedJac hgr).mkQ
    VertexAlgebra.IsNatGradable N weight Ngrad ∧
      ∀ (d : ℕ) {y : FormalVertexAxioms.InducedModule hgr R ⧸ inducedJac hgr},
        y ∈ Ngrad d → ((N.field ω)[[1]]) y = (0 + (d : ℂ)) • y := by
  intro R N Ngrad
  let grad := FormalVertexAxioms.inducedModuleGrad hgr R
  have hW₁gr : Submodule.IsGradedSubmodule grad (inducedJac hgr) :=
    (FormalVertexAxioms.inducedModule_isNatGradable hgr R).isGradedSubmodule_generatedSubmodule
      hgr.isInternal fun _ ⟨_, _, hr⟩ ↦
        ⟨0, hr ▸ FormalVertexAxioms.inducedModuleTopIncl_mem_grad_zero hgr R _⟩
  refine ⟨(FormalVertexAxioms.inducedModule_isNatGradable hgr R).quotient
    (inducedJac_isSubmodule hgr) hW₁gr, fun d y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  change ((N.field ω)[[1]]) (Submodule.Quotient.mk x) = (0 + (d : ℂ)) • Submodule.Quotient.mk x
  rw [(inducedJac_isSubmodule hgr).ncoeff_quotient_field_mk,
    ncoeff_one_conformal_inducedModuleGrad_eq hω hgr d hx, Submodule.Quotient.mk_add,
    (Submodule.Quotient.mk_eq_zero (inducedJac hgr)).mpr
      (conformalEndoLift_mem_generatedJacobson hω hgr hcft hJeq x),
    zero_add, zero_add, Submodule.Quotient.mk_smul]

private lemma case_notMem_K₁_eq_u₁ {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr)) :
    LinearMap.ker ((inducedJac_isSubmodule hgr).lift (vacuumEvalLift hgr hcft)
      (inducedJac_le_ker hgr hcft hJeq)).toLinearMap =
      VertexAlgebra.generatedSubmodule (inducedJac_isSubmodule hgr).quotient
        {(inducedJac hgr).mkQ ((((FormalVertexAxioms.inducedModule hgr
          (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
          (FormalVertexAxioms.inducedModuleTopIncl hgr
            (VertexAlgebra.ZhuAlgebra hgr) 1))} := by
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let W₁ := inducedJac hgr
  let hW₁sub := inducedJac_isSubmodule hgr
  let ψ := vacuumEvalLift hgr hcft
  let ψ₁ := hW₁sub.lift ψ (inducedJac_le_ker hgr hcft hJeq)
  let N := hW₁sub.quotient
  let K₁ := LinearMap.ker ψ₁.toLinearMap
  have hK₁sub : N.IsSubmodule K₁ := ψ₁.isSubmodule_ker
  let v₁ := FormalVertexAxioms.inducedModuleTopIncl hgr R (1 : R)
  let v₁b : FormalVertexAxioms.InducedModule hgr R ⧸ W₁ := W₁.mkQ v₁
  let u₁ := W₁.mkQ (((M.field ω)[[0]]) v₁)
  have hNgrad0 : (FormalVertexAxioms.inducedModuleGrad hgr R 0).map W₁.mkQ =
      Submodule.span ℂ {v₁b} := case_notMem_Ngrad_zero hgr hcft hJeq
  have hu₁_K₁ : u₁ ∈ K₁ := case_notMem_u₁_mem_K₁ hgr hcft hJeq
  refine le_antisymm ?_ ((VertexAlgebra.generatedSubmodule_le_iff hK₁sub).mpr
    (Set.singleton_subset_iff.mpr hu₁_K₁))
  let U₁ := VertexAlgebra.generatedSubmodule N {u₁}
  have hU₁sub : N.IsSubmodule U₁ := VertexAlgebra.isSubmodule_generatedSubmodule N {u₁}
  have hU₁_le_K₁ : U₁ ≤ K₁ :=
    (VertexAlgebra.generatedSubmodule_le_iff hK₁sub).mpr
      (Set.singleton_subset_iff.mpr hu₁_K₁)
  let v₁' := U₁.mkQ v₁b
  have hv₁'_vl : VertexAlgebra.IsVacuumLike hU₁sub.quotient ω v₁' := by
    rw [VertexAlgebra.isVacuumLike_iff]
    change ((hU₁sub.quotient.field ω)[[0]]) (Submodule.Quotient.mk v₁b) = 0
    rw [hU₁sub.ncoeff_quotient_field_mk]
    have hNu₁ : ((N.field ω)[[0]]) v₁b = u₁ := by
      change ((N.field ω)[[0]]) (Submodule.Quotient.mk v₁) = Submodule.Quotient.mk _
      rw [hW₁sub.ncoeff_quotient_field_mk]
    rw [hNu₁]
    exact (Submodule.Quotient.mk_eq_zero U₁).mpr
      (VertexAlgebra.subset_generatedSubmodule N {u₁} rfl)
  let s := hv₁'_vl.toHom hω
  have hs_surj : Function.Surjective s := by
    change Function.Surjective s.toLinearMap
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have hM_gen_v₁b : (⊤ : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R ⧸ W₁)) ≤
        VertexAlgebra.generatedSubmodule N {v₁b} := by
      have hpre : (⊤ : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R)) ≤
          (VertexAlgebra.generatedSubmodule N {v₁b}).comap hW₁sub.mkHom.toLinearMap := by
        rw [← FormalVertexAxioms.generatedSubmodule_inducedModuleGrad_zero hgr R]
        refine (VertexAlgebra.generatedSubmodule_le_iff
          (hW₁sub.mkHom.isSubmodule_comap
            (VertexAlgebra.isSubmodule_generatedSubmodule N {v₁b}))).mpr ?_
        intro y hy
        have hy' : W₁.mkQ y ∈ (FormalVertexAxioms.inducedModuleGrad hgr R 0).map W₁.mkQ :=
          Submodule.mem_map_of_mem hy
        rw [hNgrad0] at hy'
        change hW₁sub.mkHom y ∈ VertexAlgebra.generatedSubmodule N {v₁b}
        rw [hW₁sub.mkHom_apply]
        exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (VertexAlgebra.subset_generatedSubmodule N {v₁b} rfl))) hy'
      intro q _
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective W₁ q
      have hy : hW₁sub.mkHom y ∈ VertexAlgebra.generatedSubmodule N {v₁b} := hpre Submodule.mem_top
      rwa [hW₁sub.mkHom_apply] at hy
    have htop_U₁ : (⊤ : Submodule ℂ ((FormalVertexAxioms.InducedModule hgr R ⧸ W₁) ⧸ U₁)) ≤
        LinearMap.range s.toLinearMap := by
      intro q _
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective U₁ q
      have hy_gen : y ∈ VertexAlgebra.generatedSubmodule N {v₁b} := hM_gen_v₁b Submodule.mem_top
      have hmap := VertexAlgebra.map_generatedSubmodule hU₁sub.mkHom {v₁b}
      have hmem : hU₁sub.mkHom y ∈
          (VertexAlgebra.generatedSubmodule N {v₁b}).map hU₁sub.mkHom.toLinearMap :=
        Submodule.mem_map_of_mem hy_gen
      rw [hmap] at hmem
      have hle : VertexAlgebra.generatedSubmodule hU₁sub.quotient (hU₁sub.mkHom '' {v₁b}) ≤
          LinearMap.range s.toLinearMap :=
        (VertexAlgebra.generatedSubmodule_le_iff s.isSubmodule_range).mpr <| by
          rintro _ ⟨z, hz, rfl⟩
          rw [Set.mem_singleton_iff.mp hz, hU₁sub.mkHom_apply]
          exact ⟨A.vacuum, hv₁'_vl.toHom_vacuum hω⟩
      change Submodule.Quotient.mk y ∈ LinearMap.range s.toLinearMap
      rw [← hU₁sub.mkHom_apply]
      exact hle hmem
    exact htop_U₁
  let ψ₁' := hU₁sub.lift ψ₁ hU₁_le_K₁
  have hcomp : ψ₁'.comp s = FormalVertexModuleHom.id (selfModule A) :=
    hv₁'_vl.comp_toHom_eq_id hω ψ₁' (by
      change ψ₁' (Submodule.Quotient.mk v₁b) = A.vacuum
      rw [hU₁sub.lift_mk]
      change ψ₁ (Submodule.Quotient.mk v₁) = A.vacuum
      rw [hW₁sub.lift_mk]
      dsimp [ψ, v₁]
      rw [vacuumEvalLift_topIncl, map_one, one_smul])
  intro x hx
  obtain ⟨v, hv⟩ := hs_surj (U₁.mkQ x)
  have hv0 : v = 0 := by
    have h1 := DFunLike.congr_fun hcomp v
    rw [FormalVertexModuleHom.comp_apply, hv, FormalVertexModuleHom.id_apply] at h1
    have hψx : ψ₁' (U₁.mkQ x) = 0 := by
      change (hU₁sub.lift ψ₁ hU₁_le_K₁) (Submodule.Quotient.mk x) = 0
      rw [hU₁sub.lift_mk]
      exact LinearMap.mem_ker.mp hx
    rw [hψx] at h1; exact h1.symm
  have hqx0 : U₁.mkQ x = 0 := by rw [← hv, hv0, map_zero]
  exact (Submodule.Quotient.mk_eq_zero U₁).mp hqx0

private lemma case_notMem_K₂_irr_and_equiv {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr))
    {Q₁ : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr) ⧸
      inducedJac hgr)}
    (hQ₁ : (inducedJac_isSubmodule hgr).quotient.IsSubmodule Q₁)
    (hQ₁K₁ : Q₁ ≤ LinearMap.ker ((inducedJac_isSubmodule hgr).lift (vacuumEvalLift hgr hcft)
      (inducedJac_le_ker hgr hcft hJeq)).toLinearMap)
    (hu₁Q₁ : (inducedJac hgr).mkQ ((((FormalVertexAxioms.inducedModule hgr
      (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
      (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1)) ∉ Q₁)
    (hQ₁max : ∀ Q' : Submodule ℂ (FormalVertexAxioms.InducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr) ⧸ inducedJac hgr),
      (inducedJac_isSubmodule hgr).quotient.IsSubmodule Q' →
      Q' ≤ LinearMap.ker ((inducedJac_isSubmodule hgr).lift (vacuumEvalLift hgr hcft)
        (inducedJac_le_ker hgr hcft hJeq)).toLinearMap →
      (inducedJac hgr).mkQ ((((FormalVertexAxioms.inducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1)) ∉
        Q' →
      Q₁ ≤ Q' → Q' = Q₁) :
    Nonempty (FormalVertexModuleEquiv
      (hQ₁.lift ((inducedJac_isSubmodule hgr).lift (vacuumEvalLift hgr hcft)
        (inducedJac_le_ker hgr hcft hJeq)) hQ₁K₁).isSubmodule_ker.submodule (selfModule A)) := by
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let W₁ := inducedJac hgr
  let hW₁sub := inducedJac_isSubmodule hgr
  let N := hW₁sub.quotient
  let ψ := vacuumEvalLift hgr hcft
  let ψ₁ := hW₁sub.lift ψ (inducedJac_le_ker hgr hcft hJeq)
  let K₁ := LinearMap.ker ψ₁.toLinearMap
  let v₁ := FormalVertexAxioms.inducedModuleTopIncl hgr R (1 : R)
  let v₁b : FormalVertexAxioms.InducedModule hgr R ⧸ W₁ := W₁.mkQ v₁
  let u₁ := W₁.mkQ (((M.field ω)[[0]]) v₁)
  let Ngrad : ℕ → Submodule ℂ (FormalVertexAxioms.InducedModule hgr R ⧸ W₁) :=
    fun d ↦ (FormalVertexAxioms.inducedModuleGrad hgr R d).map W₁.mkQ
  obtain ⟨hN_nat, hN_L0⟩ := case_notMem_N_natGradable_and_L0 hω hgr hcft hJeq
  have hu₁_K₁ : u₁ ∈ K₁ := case_notMem_u₁_mem_K₁ hgr hcft hJeq
  have hNgrad0 : Ngrad 0 = Submodule.span ℂ {v₁b} := case_notMem_Ngrad_zero hgr hcft hJeq
  have hK₁_eq_u₁ : K₁ = VertexAlgebra.generatedSubmodule N {u₁} :=
    case_notMem_K₁_eq_u₁ hω hgr hcft hJeq
  have hQ₁_gr : Submodule.IsGradedSubmodule Ngrad Q₁ :=
    hN_nat.isGradedSubmodule_of_eigenspace ((N.field ω)[[1]]) 0 hN_L0
      fun _ hy ↦ hQ₁.ncoeff_mem ω hy 1
  have hHol' := VertexAlgebra.isHolomorphic_iff.mp hHol
  let E := hQ₁.quotient
  let Egrad : ℕ → Submodule ℂ ((FormalVertexAxioms.InducedModule hgr R ⧸ W₁) ⧸ Q₁) :=
    fun d ↦ (Ngrad d).map Q₁.mkQ
  have hE_nat : VertexAlgebra.IsNatGradable E weight Egrad := hN_nat.quotient hQ₁ hQ₁_gr
  let ψ₂ : FormalVertexModuleHom E (selfModule A) := hQ₁.lift ψ₁ hQ₁K₁
  let K₂ := LinearMap.ker ψ₂.toLinearMap
  let K₂_mod := ψ₂.isSubmodule_ker.submodule
  have hK₂_eq : K₂ = K₁.map Q₁.mkQ := by
    ext z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Q₁ z
    rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, hQ₁.lift_mk]
    refine ⟨fun hy ↦ Submodule.mem_map_of_mem hy, fun hy ↦ ?_⟩
    obtain ⟨y', hy', hy_eq⟩ := Submodule.mem_map.mp hy
    have hsub : y' - y ∈ Q₁ := (Submodule.Quotient.eq Q₁).mp hy_eq
    simpa [K₁, sub_sub_cancel] using K₁.sub_mem hy' (hQ₁K₁ hsub)
  have hK₂_irr : K₂_mod.IsIrreducible := by
    refine FormalVertexModule.isIrreducible_iff.mpr
      ⟨⟨⟨⟨Q₁.mkQ u₁, show Q₁.mkQ u₁ ∈ K₂ from hK₂_eq ▸ Submodule.mem_map_of_mem hu₁_K₁⟩, 0,
        fun h0 ↦ hu₁Q₁ ?_⟩⟩, fun U hU ↦ ?_⟩
    · exact (Submodule.Quotient.mk_eq_zero Q₁).mp (congrArg Subtype.val h0)
    · let ι := ψ₂.isSubmodule_ker.subtypeHom
      let U' : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R ⧸ W₁) :=
        (U.map ι.toLinearMap).comap hQ₁.mkHom.toLinearMap
      have hU'_sub : N.IsSubmodule U' := hQ₁.mkHom.isSubmodule_comap (ι.isSubmodule_map hU)
      have hQ₁_le_U' : Q₁ ≤ U' := fun y hy ↦ by
        change hQ₁.mkHom y ∈ U.map ι.toLinearMap
        rw [hQ₁.mkHom_apply, (Submodule.Quotient.mk_eq_zero Q₁).mpr hy]; exact Submodule.zero_mem _
      have hU'_le_K₁ : U' ≤ K₁ := fun y hy ↦ by
        obtain ⟨z, _, hz_eq⟩ := Submodule.mem_map.mp hy
        have hker : hQ₁.mkHom y ∈ K₂ := by
          change hQ₁.mkHom.toLinearMap y ∈ K₂
          rw [← hz_eq]
          change ι z ∈ K₂
          rw [ψ₂.isSubmodule_ker.subtypeHom_apply]
          exact z.2
        rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, hQ₁.mkHom_apply,
          hQ₁.lift_mk] at hker
        exact hker
      by_cases hu₁U' : u₁ ∈ U'
      · right
        have hU'_eq : U' = K₁ := le_antisymm hU'_le_K₁ <| by
          rw [hK₁_eq_u₁]
          exact (VertexAlgebra.generatedSubmodule_le_iff hU'_sub).mpr
            (Set.singleton_subset_iff.mpr hu₁U')
        refine eq_top_iff.mpr fun z _ ↦ ?_
        obtain ⟨y, hy_eq⟩ := Submodule.Quotient.mk_surjective Q₁ z.1
        have hyK₁ : y ∈ K₁ := by
          have hzker := z.2
          rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, ← hy_eq, hQ₁.lift_mk]
            at hzker
          exact hzker
        have hyU' : y ∈ U' := hU'_eq ▸ hyK₁
        obtain ⟨w, hwU, hw_eq⟩ := Submodule.mem_map.mp hyU'
        have hwz : w = z := Subtype.ext (by simpa [ι, hy_eq, hQ₁.mkHom_apply] using hw_eq)
        exact hwz ▸ hwU
      · left
        have hU'_eq : U' = Q₁ := hQ₁max U' hU'_sub hU'_le_K₁ hu₁U' hQ₁_le_U'
        refine eq_bot_iff.mpr fun z hzU ↦ (Submodule.mem_bot ℂ).mpr (Subtype.ext ?_)
        obtain ⟨y, hy_eq⟩ := Submodule.Quotient.mk_surjective Q₁ z.1
        have hyU' : y ∈ U' := Submodule.mem_map.mpr ⟨z, hzU, by simp [ι, hy_eq, hQ₁.mkHom_apply]⟩
        rw [← hy_eq, (Submodule.Quotient.mk_eq_zero Q₁).mpr (hU'_eq ▸ hyU')]; rfl
  have hψ₂_wt : ∀ (d : ℕ) {z : (FormalVertexAxioms.InducedModule hgr R ⧸ W₁) ⧸ Q₁},
      z ∈ Egrad d → ψ₂ z ∈ weight (d : ℤ) := fun d z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    change hQ₁.lift ψ₁ hQ₁K₁ (Submodule.Quotient.mk (Submodule.Quotient.mk x)) ∈ weight (d : ℤ)
    rw [hQ₁.lift_mk, show ψ₁ = hW₁sub.lift ψ _ from rfl, hW₁sub.lift_mk]
    exact vacuumEvalLift_mem_weight hgr hcft d hx
  have hK₂_gr : Submodule.IsGradedSubmodule Egrad K₂ :=
    hE_nat.isGradedSubmodule_ker (hcft.selfModule_isNatGradable hgr) ψ₂ hψ₂_wt
  let G : ℕ → Submodule ℂ K₂ := fun d ↦ (K₂ ⊓ Egrad d).comap K₂.subtype
  have hG0_bot : G 0 = ⊥ := eq_bot_iff.mpr fun z hz ↦ (Submodule.mem_bot ℂ).mpr (Subtype.ext <| by
    dsimp only [G] at hz
    rw [Submodule.mem_comap, Submodule.mem_inf, Submodule.mem_map] at hz
    obtain ⟨y, hy, hy_eq⟩ := hz.2
    rw [hNgrad0, Submodule.mem_span_singleton] at hy
    obtain ⟨α, rfl⟩ := hy
    have hzker : ψ₂ z.1 = 0 := z.2
    change ψ₂ (K₂.subtype z) = 0 at hzker
    rw [← hy_eq] at hzker
    change ψ₂ (Submodule.Quotient.mk (α • Submodule.Quotient.mk v₁)) = 0 at hzker
    rw [Submodule.Quotient.mk_smul, map_smul, show ψ₂ = hQ₁.lift ψ₁ hQ₁K₁ from rfl, hQ₁.lift_mk,
      show ψ₁ = hW₁sub.lift ψ _ from rfl, hW₁sub.lift_mk] at hzker
    dsimp [ψ, v₁] at hzker
    rw [vacuumEvalLift_topIncl, map_one, one_smul] at hzker
    have hα0 : α = 0 := (smul_eq_zero.mp hzker).resolve_right
      (VertexAlgebra.isCftType_iff.mp hcft).1
    change K₂.subtype z = 0
    rw [← hy_eq, hα0, zero_smul, map_zero])
  have hG_nat : VertexAlgebra.IsNatGradable K₂_mod weight (fun n ↦ G (n + 1)) :=
    (hE_nat.submodule ψ₂.isSubmodule_ker hK₂_gr).shiftDown 1 fun n hn ↦ by
      have hn0 : n = 0 := by omega
      subst hn0; exact hG0_bot
  exact hHol'.2 K₂ K₂_mod (fun n ↦ G (n + 1)) hG_nat hK₂_irr

private lemma case_notMem_nonSplit {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr))
    {Q₁ : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr) ⧸
      inducedJac hgr)}
    (hQ₁ : (inducedJac_isSubmodule hgr).quotient.IsSubmodule Q₁)
    (hQ₁K₁ : Q₁ ≤ LinearMap.ker ((inducedJac_isSubmodule hgr).lift (vacuumEvalLift hgr hcft)
      (inducedJac_le_ker hgr hcft hJeq)).toLinearMap)
    (hu₁Q₁ : (inducedJac hgr).mkQ ((((FormalVertexAxioms.inducedModule hgr
      (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
      (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1)) ∉ Q₁) :
    ¬ ∃ s : FormalVertexModuleHom (selfModule A) hQ₁.quotient,
      (hQ₁.lift ((inducedJac_isSubmodule hgr).lift (vacuumEvalLift hgr hcft)
        (inducedJac_le_ker hgr hcft hJeq)) hQ₁K₁).comp s =
        FormalVertexModuleHom.id (selfModule A) := by
  rintro ⟨s, hs⟩
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let W₁ := inducedJac hgr
  let hW₁sub := inducedJac_isSubmodule hgr
  let N := hW₁sub.quotient
  let ψ := vacuumEvalLift hgr hcft
  let ψ₁ := hW₁sub.lift ψ (inducedJac_le_ker hgr hcft hJeq)
  let v₁ := FormalVertexAxioms.inducedModuleTopIncl hgr R (1 : R)
  let v₁b : FormalVertexAxioms.InducedModule hgr R ⧸ W₁ := W₁.mkQ v₁
  let u₁ := W₁.mkQ (((M.field ω)[[0]]) v₁)
  let Ngrad : ℕ → Submodule ℂ (FormalVertexAxioms.InducedModule hgr R ⧸ W₁) :=
    fun d ↦ (FormalVertexAxioms.inducedModuleGrad hgr R d).map W₁.mkQ
  obtain ⟨hN_nat, hN_L0⟩ := case_notMem_N_natGradable_and_L0 hω hgr hcft hJeq
  have hNgrad0 : Ngrad 0 = Submodule.span ℂ {v₁b} := case_notMem_Ngrad_zero hgr hcft hJeq
  have hQ₁_gr : Submodule.IsGradedSubmodule Ngrad Q₁ :=
    hN_nat.isGradedSubmodule_of_eigenspace ((N.field ω)[[1]]) 0 hN_L0
      fun _ hy ↦ hQ₁.ncoeff_mem ω hy 1
  let E := hQ₁.quotient
  let Egrad : ℕ → Submodule ℂ ((FormalVertexAxioms.InducedModule hgr R ⧸ W₁) ⧸ Q₁) :=
    fun d ↦ (Ngrad d).map Q₁.mkQ
  have hE_nat : VertexAlgebra.IsNatGradable E weight Egrad := hN_nat.quotient hQ₁ hQ₁_gr
  have hE_L0 : ∀ (d : ℕ) {z : (FormalVertexAxioms.InducedModule hgr R ⧸ W₁) ⧸ Q₁},
      z ∈ Egrad d → ((E.field ω)[[1]]) z = (d : ℂ) • z := fun d z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    change ((E.field ω)[[1]]) (Submodule.Quotient.mk y) = (d : ℂ) • Submodule.Quotient.mk y
    rw [hQ₁.ncoeff_quotient_field_mk, hN_L0 d hy, zero_add, Submodule.Quotient.mk_smul]
  let ψ₂ : FormalVertexModuleHom E (selfModule A) := hQ₁.lift ψ₁ hQ₁K₁
  let s₀ := s A.vacuum
  have hL0_s₀ : ((E.field ω)[[1]]) s₀ = 0 := by
    change ((E.field ω)[[1]]) (s A.vacuum) = 0
    rw [← s.map_ncoeff]
    have hvac0 : (((selfModule A).field ω)[[1]]) A.vacuum = 0 := by simp
    rw [hvac0, map_zero]
  have hL0_mem : ((E.field ω)[[1]]) s₀ ∈ Egrad 0 := by
    rw [hL0_s₀]; exact (Egrad 0).zero_mem
  have hs₀_Egrad0 : s₀ ∈ Egrad 0 :=
    mem_grad_zero_of_ncoeff_one_mem_grad_zero E Egrad hE_nat.isInternal hE_L0 hL0_mem
  obtain ⟨y, hy, hy_eq⟩ := Submodule.mem_map.mp hs₀_Egrad0
  rw [hNgrad0, Submodule.mem_span_singleton] at hy
  obtain ⟨α, rfl⟩ := hy
  have hψs₀ : ψ₂ s₀ = A.vacuum := by
    simpa [s₀, FormalVertexModuleHom.comp_apply] using DFunLike.congr_fun hs A.vacuum
  have hψα : α • A.vacuum = A.vacuum := by
    rw [← hy_eq] at hψs₀
    change ψ₂ (Submodule.Quotient.mk (α • Submodule.Quotient.mk v₁)) = A.vacuum at hψs₀
    rw [Submodule.Quotient.mk_smul, map_smul, show ψ₂ = hQ₁.lift ψ₁ hQ₁K₁ from rfl, hQ₁.lift_mk,
      show ψ₁ = hW₁sub.lift ψ _ from rfl, hW₁sub.lift_mk] at hψs₀
    dsimp [ψ, v₁] at hψs₀
    rwa [vacuumEvalLift_topIncl, map_one, one_smul] at hψs₀
  have hα1 : α = 1 := by
    have hsub : (α - 1) • A.vacuum = 0 := by rw [sub_smul, one_smul, hψα, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
      (VertexAlgebra.isCftType_iff.mp hcft).1)
  have hs₀_eq : s₀ = Q₁.mkQ v₁b := by rw [← hy_eq, hα1, one_smul]
  have hLneg_s₀ : ((E.field ω)[[0]]) s₀ = 0 := by
    change ((E.field ω)[[0]]) (s A.vacuum) = 0
    rw [← s.map_ncoeff]; simp [hω.ncoeff_zero_eq_translation, A.translation_vacuum]
  rw [hs₀_eq] at hLneg_s₀
  have hLneg_v₁b : ((E.field ω)[[0]]) (Q₁.mkQ v₁b) = Q₁.mkQ u₁ := by
    change ((E.field ω)[[0]]) (Submodule.Quotient.mk v₁b) = Submodule.Quotient.mk u₁
    rw [hQ₁.ncoeff_quotient_field_mk]
    congr 1
    change ((N.field ω)[[0]]) (Submodule.Quotient.mk v₁) = Submodule.Quotient.mk _
    rw [hW₁sub.ncoeff_quotient_field_mk]
  rw [hLneg_v₁b] at hLneg_s₀
  exact hu₁Q₁ ((Submodule.Quotient.mk_eq_zero Q₁).mp hLneg_s₀)

private lemma nonSplit_extension_case_notMem {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr))
    (huW₁ : (((FormalVertexAxioms.inducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
      (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1) ∉
      inducedJac hgr) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (W : FormalVertexModule A M)
      (ψ : FormalVertexModuleHom W (selfModule A)),
      Function.Surjective ψ ∧ IsIndecomposable W ∧
        Nonempty (FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A)) ∧
        ¬ ∃ s : FormalVertexModuleHom (selfModule A) W,
          ψ.comp s = FormalVertexModuleHom.id (selfModule A) := by
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let ψ := vacuumEvalLift hgr hcft
  let W₁ := inducedJac hgr
  let hW₁sub := inducedJac_isSubmodule hgr
  let N := hW₁sub.quotient
  let ψ₁ : FormalVertexModuleHom N (selfModule A) := hW₁sub.lift ψ (inducedJac_le_ker hgr hcft hJeq)
  let K₁ : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R ⧸ W₁) := LinearMap.ker ψ₁.toLinearMap
  let v₁ := FormalVertexAxioms.inducedModuleTopIncl hgr R (1 : R)
  let u₁ : FormalVertexAxioms.InducedModule hgr R ⧸ W₁ := W₁.mkQ (((M.field ω)[[0]]) v₁)
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ huW₁ ((Submodule.Quotient.mk_eq_zero W₁).mp h0)
  let ℱ : Set (Submodule ℂ (FormalVertexAxioms.InducedModule hgr R ⧸ W₁)) :=
    { Q₁ | N.IsSubmodule Q₁ ∧ Q₁ ≤ K₁ ∧ u₁ ∉ Q₁ }
  have hbot_mem : (⊥ : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R ⧸ W₁)) ∈ ℱ :=
    ⟨N.isSubmodule_bot, bot_le, fun h ↦ hu₁_ne ((Submodule.mem_bot ℂ).mp h)⟩
  obtain ⟨Q₁, _, hQ₁max⟩ := zorn_le_nonempty₀ ℱ (fun C hCℱ hchain _ hCne ↦ by
    refine ⟨sSup C, ⟨isSubmodule_sSup fun U hU ↦ (hCℱ hU).1,
      sSup_le fun U hU ↦ (hCℱ hU).2.1, fun huSup ↦ ?_⟩, fun U hU ↦ le_sSup hU⟩
    obtain ⟨U, hUC, huU⟩ := (mem_sSup_of_nonempty_chain hchain ⟨_, hCne⟩).mp huSup
    exact (hCℱ hUC).2.2 huU) ⊥ hbot_mem
  obtain ⟨hQ₁, hQ₁K₁, hu₁Q₁⟩ := hQ₁max.prop
  have hHol' := VertexAlgebra.isHolomorphic_iff.mp hHol
  let E := hQ₁.quotient
  let ψ₂ : FormalVertexModuleHom E (selfModule A) := hQ₁.lift ψ₁ hQ₁K₁
  have hψ₂_surj : Function.Surjective ψ₂ := fun v ↦ by
    obtain ⟨x, hx⟩ := vacuumEvalLift_surjective hgr hcft hHol'.1 v
    refine ⟨Submodule.Quotient.mk (Submodule.Quotient.mk x), ?_⟩
    rw [show ψ₂ = hQ₁.lift ψ₁ hQ₁K₁ from rfl, hQ₁.lift_mk,
      show ψ₁ = hW₁sub.lift ψ _ from rfl, hW₁sub.lift_mk]
    exact hx
  obtain ⟨e⟩ := case_notMem_K₂_irr_and_equiv hω hgr hcft hHol hJeq hQ₁ hQ₁K₁ hu₁Q₁
    fun Q' h₁ h₂ h₃ hle ↦ (hQ₁max.eq_of_le ⟨h₁, h₂, h₃⟩ hle).symm
  have hns : ¬ ∃ s : FormalVertexModuleHom (selfModule A) E,
      ψ₂.comp s = FormalVertexModuleHom.id (selfModule A) :=
    case_notMem_nonSplit hω hgr hcft hJeq hQ₁ hQ₁K₁ hu₁Q₁
  exact ⟨(FormalVertexAxioms.InducedModule hgr R ⧸ W₁) ⧸ Q₁, inferInstance, inferInstance, E, ψ₂,
    hψ₂_surj, isIndecomposable_of_nonSplit_extension hHol'.1 hψ₂_surj e hns, ⟨e⟩, hns⟩

/-- **Non-split self-extension from nonzero Jacobson radical**: if `A` is a simple
grading-restricted CFT-type holomorphic complex VOA with `Ring.jacobson (ZhuAlgebra hgr) ≠ ⊥`,
then `A` admits an indecomposable non-split self-extension `0 → V ≃ ker ψ → W →[ψ] V → 0`. -/
theorem exists_nonSplit_selfExtension_of_jacobson_ne_bot {V : Type u} [AddCommGroup V]
    [Module ℂ V] {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight)
    (hJne : Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) ≠ ⊥) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (W : FormalVertexModule A M)
      (ψ : FormalVertexModuleHom W (selfModule A)),
      Function.Surjective ψ ∧ IsIndecomposable W ∧
        Nonempty (FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A)) ∧
        ¬ ∃ s : FormalVertexModuleHom (selfModule A) W,
          ψ.comp s = FormalVertexModuleHom.id (selfModule A) := by
  have hJeq := ker_zhuVacuumEval_eq_jacobson_of_isHolomorphic hω hgr hcft hHol
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let W₁ := VertexAlgebra.generatedSubmodule M
    (FormalVertexAxioms.inducedModuleTopIncl hgr R '' (Ring.jacobson R : Set R))
  let u := ((M.field ω)[[0]]) (FormalVertexAxioms.inducedModuleTopIncl hgr R 1)
  by_cases hu : u ∈ W₁
  · exact nonSplit_extension_case_mem hω hgr hcft hHol hJne hu
  · exact nonSplit_extension_case_notMem hω hgr hcft hHol hJeq hu

/-- **Proposition 3 (`\label{nonsplitextension}`, general universe `v`)**: if `A` is a simple
grading-restricted CFT-type holomorphic complex VOA that is not rational in universe `v`, then
there exist an indecomposable `A`-module `W` in `Type u` and a vertex submodule `U ≤ W` with
`W ⧸ U ≃ A.selfModule ≃ U`. -/
theorem nonsplit_extension_of_isHolomorphic_not_isRationalIn {V : Type u} [AddCommGroup V]
    [Module ℂ V] {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight)
      (hNotRat : ¬ VertexAlgebra.IsRationalIn.{v} A weight) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (W : FormalVertexModule A M)
      (U : Submodule ℂ M) (hU : W.IsSubmodule U),
      IsIndecomposable W ∧
        Nonempty (FormalVertexModuleEquiv hU.quotient (selfModule A)) ∧
        Nonempty (FormalVertexModuleEquiv hU.submodule (selfModule A)) := by
  obtain ⟨M, hAdd, hMod, W, ψ, hψ, hInd, he, _⟩ :=
    exists_nonSplit_selfExtension_of_jacobson_ne_bot hω hgr hcft hHol
      (jacobson_ne_bot_of_isHolomorphic_not_isRationalIn.{u, v} hω hgr hcft hHol hNotRat)
  exact ⟨M, hAdd, hMod, W, LinearMap.ker ψ.toLinearMap, ψ.isSubmodule_ker, hInd,
    ⟨ψ.quotientKerEquivOfSurjective hψ⟩, he⟩

/-- **Proposition 3**: if `A` is a simple grading-restricted
CFT-type holomorphic irrational complex VOA, then there exist an indecomposable `A`-module `W`
and a vertex submodule `U ≤ W` such that `W ⧸ U ≃ A.selfModule ≃ U`. -/
theorem nonsplit_extension_of_isHolomorphic_not_isRational {V : Type u} [AddCommGroup V]
    [Module ℂ V] {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight) (hNotRat : ¬ VertexAlgebra.IsRational A weight) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (W : FormalVertexModule A M)
      (U : Submodule ℂ M) (hU : W.IsSubmodule U),
      IsIndecomposable W ∧
        Nonempty (FormalVertexModuleEquiv hU.quotient (selfModule A)) ∧
        Nonempty (FormalVertexModuleEquiv hU.submodule (selfModule A)) :=
  nonsplit_extension_of_isHolomorphic_not_isRationalIn.{u, u} hω hgr hcft hHol
    (mt VertexAlgebra.isRational_iff.mpr hNotRat)

end PropositionThree

/-! ### 2. Main Theorem and Concrete Non-Vacuity Witness -/

section MainTheorem

universe u v

/-- For any unitary simple grading-restricted CFT-type holomorphic complex VOA `A`, the Jacobson
radical of its Zhu algebra `ZhuAlgebra hgr` vanishes. -/
theorem jacobson_eq_bot_of_isUnitarilyHolomorphic {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hU : A.IsUnitary ω weight φ B)
    (hHol : VertexAlgebra.IsHolomorphic A weight) :
    Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) = ⊥ := by
  by_contra hJne
  obtain ⟨M, _, _, W, ψ, hψ, _, ⟨e⟩, hns⟩ :=
    exists_nonSplit_selfExtension_of_jacobson_ne_bot hω hgr hcft hHol hJne
  exact not_isHolomorphic_of_nonSplit_extension hω hgr hcft hU hψ e hns hHol

/-- **Theorem 1 (`\label{Main}`, arbitrary universe `v`)**: every unitary simple grading-restricted
CFT-type holomorphic complex VOA `A` is rational in all universes (`A.IsRationalIn.{v} weight`). -/
theorem isRationalIn_of_isUnitarilyHolomorphic {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hU : A.IsUnitary ω weight φ B)
    (hHol : VertexAlgebra.IsHolomorphic A weight) : VertexAlgebra.IsRationalIn.{v} A weight := by
  by_contra hNotRat
  obtain ⟨M, _, _, W, ψ, hψ, _, ⟨e⟩, hns⟩ :=
    exists_nonSplit_selfExtension_of_jacobson_ne_bot hω hgr hcft hHol
      (jacobson_ne_bot_of_isHolomorphic_not_isRationalIn.{u, v} hω hgr hcft hHol hNotRat)
  exact not_isHolomorphic_of_nonSplit_extension hω hgr hcft hU hψ e hns hHol

/-- **Theorem 1**: every unitary simple grading-restricted CFT-type holomorphic
complex VOA `A` is rational (`A.IsRational weight`). -/
theorem isRational_of_isUnitarilyHolomorphic {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hU : A.IsUnitary ω weight φ B)
    (hHol : VertexAlgebra.IsHolomorphic A weight) : VertexAlgebra.IsRational A weight :=
  VertexAlgebra.isRational_iff.mpr
    (isRationalIn_of_isUnitarilyHolomorphic.{u, u} hω hgr hcft hU hHol)

/-- **Theorem 1 (`\label{Main}`, direct sum of copies)**: for every unitary simple
grading-restricted CFT-type holomorphic complex VOA `A`, every `ℕ`-gradable `A`-module `W` in any
universe is a direct sum of copies of `A.selfModule`. -/
theorem isDirectSumOfCopies_of_isUnitarilyHolomorphic {V : Type u} {M : Type v} [AddCommGroup V]
    [Module ℂ V] {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {φ : A.AntiLinearInvolution ω} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hU : A.IsUnitary ω weight φ B)
    (hHol : VertexAlgebra.IsHolomorphic A weight) [AddCommGroup M] [Module ℂ M]
      {W : FormalVertexModule A M}
    {grad : ℕ → Submodule ℂ M} (hgrad : VertexAlgebra.IsNatGradable W weight grad) :
    VertexAlgebra.IsDirectSumOfCopies W (selfModule A) :=
  isDirectSumOfCopies_of_ker_zhuVacuumEval_eq_bot hω hgr hcft
    (VertexAlgebra.isHolomorphic_iff.mp hHol).1
    ((ker_zhuVacuumEval_eq_jacobson_of_isHolomorphic hω hgr hcft hHol).trans
      (jacobson_eq_bot_of_isUnitarilyHolomorphic hω hgr hcft hU hHol))
    hgrad

/-- **Intended-domain non-vacuity witness for Theorem 1**: `(ℂ, 0)` with conformal vector `0`,
central charge `0`, grading concentrated in degree `0`, conjugation involution
`zeroDerivationComplexInvolution`, and Hermitian form `sesquilinearOfBilin` applied to
`LinearMap.mul ℂ ℂ` satisfies every hypothesis of Theorem 1 and exhibits rationality, trivial
Jacobson radical of `ZhuAlgebra`, and direct-sum decomposition of its adjoint module. -/
theorem unitary_holomorphic_rational_zero_derivation_complex_witness :
    let A := (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms
    let weight : ℤ → Submodule ℂ ℂ := fun n ↦ if n = 0 then (⊤ : Submodule ℂ ℂ) else ⊥
    A.IsConformalVector (0 : ℂ) 0 ∧
      VertexAlgebra.IsCftType A weight ∧
      A.IsUnitary (0 : ℂ) weight FormalVertexAxioms.zeroDerivationComplexInvolution
        (sesquilinearOfBilin FormalVertexAxioms.zeroDerivationComplexInvolution
          (LinearMap.mul ℂ ℂ)) ∧
      VertexAlgebra.IsHolomorphic A weight ∧
      VertexAlgebra.IsRational A weight ∧
      (∀ hgr : A.IsGradingRestricted (A.virasoroMode (0 : ℂ) 0) weight,
        Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) = ⊥) ∧
      VertexAlgebra.IsDirectSumOfCopies (selfModule A) (selfModule A) := by
  intro A weight
  have hω : A.IsConformalVector (0 : ℂ) 0 :=
    VertexAlgebra.isVacuumLike_zero_derivation_complex.1
  have hgr : A.IsGradingRestricted (A.virasoroMode (0 : ℂ) 0) weight := by
    simpa [A, weight] using FormalVertexAxioms.isGradingRestricted_zero_derivation_complex.1
  have hcft : VertexAlgebra.IsCftType A weight := VertexAlgebra.isCftType_zero_derivation_complex
  have hφ : ∀ v : ℂ, FormalVertexAxioms.zeroDerivationComplexInvolution v = star v := fun v ↦ by
    have hv : v = v • A.vacuum := by simp [A, Derivation.formalVertexAxioms_vacuum]
    conv_lhs => rw [hv]
    rw [FormalVertexAxioms.zeroDerivationComplexInvolution.map_smul,
      FormalVertexAxioms.zeroDerivationComplexInvolution.map_vacuum]
    simp [Derivation.formalVertexAxioms_vacuum]
  have hB : sesquilinearOfBilin FormalVertexAxioms.zeroDerivationComplexInvolution
      (LinearMap.mul ℂ ℂ) = Complex.hermitianForm :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by simp [hφ]
  have hU : A.IsUnitary (0 : ℂ) weight FormalVertexAxioms.zeroDerivationComplexInvolution
      (sesquilinearOfBilin FormalVertexAxioms.zeroDerivationComplexInvolution
        (LinearMap.mul ℂ ℂ)) :=
    hB ▸ FormalVertexAxioms.isUnitary_zero_derivation_complex
  have hHol : VertexAlgebra.IsHolomorphic A weight :=
    VertexAlgebra.isHolomorphic_zero_derivation_complex
  refine ⟨hω, hcft, hU, hHol, isRational_of_isUnitarilyHolomorphic hω hgr hcft hU hHol,
    fun hgr' ↦ jacobson_eq_bot_of_isUnitarilyHolomorphic hω hgr' hcft hU hHol,
    isDirectSumOfCopies_of_isUnitarilyHolomorphic hω hgr hcft hU hHol
      (hcft.selfModule_isNatGradable hgr)⟩

end MainTheorem

end Papers.arxiv_2303_12268
