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
public import Papers.arxiv_2303_12268.UnitaryExtension

import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Order.Zorn

/-!
# Universal Induced Self-Extension Construction (Case 1 of Proposition 3)

Provides the Zorn-maximal quotient helpers, top-level generation lemmas on the universal induced
module $M(A(V))$, and Case 1 ($u \in V \cdot J(A(V))$) of Proposition 3 from Masahiko Miyamoto,
*"Rationality of holomorphic vertex operator algebras"* (`arXiv:2303.12268`, DOI
`10.1016/j.jalgebra.2024.06.036`):

1. **Zorn & grading helpers**:
   Closure of vertex submodules under `sSup`, chain membership in `sSup`, and extraction of
   degree-`0` vectors from `L(0) y ∈ grad 0`.
2. **Induced Jacobson generation (`Lemma 3` application)**:
   If `u = L(-1)(1 ⊗ 1)` lies in a vertex submodule `W ≤ ker(vacuumEvalLift)`, then `W` contains
   all of `J(A(V))` at the top level; when `W ≤ K` contains `u`, its top level equals `J(A(V))`.
   Hence `u ≠ 0` whenever `J(A(V)) ≠ ⊥`.
3. **Case 1 of Proposition 3 (`u ∈ V · J(A(V))`)**:
   If `u` lies in `W₁ = V · J(A(V))`, then `W₁ = ker(vacuumEvalLift)`, a maximal `Φ_ω`-invariant
   submodule `Q ≤ K` avoiding `u` yields a quotient `M(A(V)) / Q` whose kernel `K / Q` is
   irreducible and on which `Φ_ω` acts by a scalar `c₀`, holomorphicity forces `c₀ = 0`, and
   `M(A(V)) / Q` is an indecomposable non-split self-extension of `V`.

## Main declarations

- `isSubmodule_sSup`, `mem_sSup_of_nonempty_chain`,
  `mem_grad_zero_of_ncoeff_one_mem_grad_zero`: Zorn and degree-`0` extraction lemmas.
- `nonSplit_extension_case_mem`: Case 1 (`u ∈ V · J(A(V))`) of Proposition 3.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.12268`):
- Section 3, Proposition 3, Lemma 3 application & Zorn argument (lines 428–451):
  `nonSplit_extension_case_mem`.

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

/-! ### 1. Zorn Helpers and Lemma 3 Top-Level Generation -/

section ZornAndGeneration

/-- The supremum `sSup S` of a family of vertex submodules is a vertex submodule. -/
lemma isSubmodule_sSup {K V M : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} [AddCommGroup M] [Module K M] {W : FormalVertexModule A M}
    {S : Set (Submodule K M)} (hS : ∀ U ∈ S, W.IsSubmodule U) : W.IsSubmodule (sSup S) := by
  rw [FormalVertexModule.isSubmodule_iff]
  intro a x hx n
  rw [sSup_eq_iSup'] at hx ⊢
  exact Submodule.iSup_induction (p := fun U : S ↦ (U : Submodule K M))
    (motive := fun y ↦ ((W.field a)[[n]]) y ∈ ⨆ U : S, (U : Submodule K M)) hx
    (fun U y hy ↦ Submodule.mem_iSup_of_mem U ((hS U.1 U.2).ncoeff_mem a hy n))
    (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)

/-- An element belongs to `sSup S` for a nonempty chain `S` of submodules iff it lies in some
member `U ∈ S`. -/
lemma mem_sSup_of_nonempty_chain {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {S : Set (Submodule K M)} (hc : IsChain (· ≤ ·) S) (hne : S.Nonempty) {x : M} :
    x ∈ sSup S ↔ ∃ U ∈ S, x ∈ U := by
  rw [sSup_eq_iSup']
  let _ : Nonempty S := hne.to_subtype
  have hdir : Directed (· ≤ ·) (fun U : S ↦ (U : Submodule K M)) := fun U V ↦ by
    rcases hc.total U.2 V.2 with h | h
    · exact ⟨V, h, le_rfl⟩
    · exact ⟨U, le_rfl, h⟩
  rw [Submodule.mem_iSup_of_directed _ hdir]
  exact ⟨fun ⟨U, hU⟩ ↦ ⟨U.1, U.2, hU⟩, fun ⟨U, hU, hx⟩ ↦ ⟨⟨U, hU⟩, hx⟩⟩

private lemma extensionVector_induced_mem_ker {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {weight : ℤ → Submodule ℂ V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight) :
    (((FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
      (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1) ∈
      LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap := by
  let ψ := vacuumEvalLift hgr hcft
  let v₁ := FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) (1 : _)
  rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, ψ.map_ncoeff]
  dsimp [ψ, v₁]
  rw [vacuumEvalLift_topIncl, map_one, one_smul, FormalVertexAxioms.selfModule_field,
    A.ncoeff_field_apply_vacuum_of_nonneg ω 0 le_rfl]

private lemma map_moduleZeroMode_rat {K V M₁ M₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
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

private lemma mem_singularSubmodule_of_equiv_rat {K V M₁ M₂ : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {weight : ℤ → Submodule K V}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {W₁ : FormalVertexModule A M₁} {W₂ : FormalVertexModule A M₂}
    (e : FormalVertexModuleEquiv W₁ W₂) {w : M₁}
      (hw : w ∈ VertexAlgebra.singularSubmodule W₁ weight) :
    e w ∈ VertexAlgebra.singularSubmodule W₂ weight := by
  rw [VertexAlgebra.mem_singularSubmodule_iff] at hw ⊢
  intro k v hv m hm
  rw [← e.map_ncoeff, hw k hv m hm, map_zero]

private lemma generatedJacobson_le_of_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr))
    {W : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hW : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule W)
    (huW : (((FormalVertexAxioms.inducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
      (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1) ∈ W)
    (r : VertexAlgebra.ZhuAlgebra hgr)
    (hr : r ∈ Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr)) :
    FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) r ∈ W := by
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let v₁ := FormalVertexAxioms.inducedModuleTopIncl hgr R (1 : R)
  let v₁b : FormalVertexAxioms.InducedModule hgr R ⧸ W := W.mkQ v₁
  have hv₁_vl : VertexAlgebra.IsVacuumLike hW.quotient ω v₁b := by
    rw [VertexAlgebra.isVacuumLike_iff]
    change ((hW.quotient.field ω)[[0]]) (Submodule.Quotient.mk v₁) = 0
    rw [hW.ncoeff_quotient_field_mk]
    exact (Submodule.Quotient.mk_eq_zero W).mpr huW
  let s : FormalVertexModuleHom (selfModule A) hW.quotient := hv₁_vl.toHom hω
  obtain ⟨a, rfl⟩ := VertexAlgebra.zhuMk_surjective hgr r
  have hr_ker : zhuVacuumEval hgr hcft (VertexAlgebra.zhuMk hgr a) = 0 := by
    have hr' : VertexAlgebra.zhuMk hgr a ∈
        RingHom.ker (zhuVacuumEval hgr hcft).toRingHom := hJeq.symm ▸ hr
    simpa [RingHom.mem_ker] using hr'
  have hmk : W.mkQ
      (FormalVertexAxioms.inducedModuleTopIncl hgr R (VertexAlgebra.zhuMk hgr a)) = 0 := by
    rw [show VertexAlgebra.zhuMk hgr a = VertexAlgebra.zhuMk hgr a • (1 : R) by simp]
    change (Submodule.Quotient.mk (FormalVertexAxioms.inducedModuleTopIncl hgr R
      (VertexAlgebra.zhuMk hgr a • (1 : R))) :
      FormalVertexAxioms.InducedModule hgr R ⧸ W) = 0
    rw [← hW.mkHom_apply, ← FormalVertexAxioms.moduleZeroMode_inducedModuleTopIncl hgr R a (1 : R),
      map_moduleZeroMode_rat hgr hW.mkHom, hW.mkHom_apply,
      show Submodule.Quotient.mk v₁ = s A.vacuum from (hv₁_vl.toHom_vacuum hω).symm,
      ← map_moduleZeroMode_rat hgr s, moduleZeroMode_vacuum_eq_zhuVacuumEval_smul hgr hcft a,
      hr_ker, zero_smul, map_zero]
  exact (Submodule.Quotient.mk_eq_zero W).mp hmk

private lemma topLevel_ideal_eq_jacobson_of_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr))
    {W : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hW : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule W)
    (hWK : W ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap)
    (huW : (((FormalVertexAxioms.inducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
      (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1) ∈ W) :
    (W.comap ((FormalVertexAxioms.inducedModuleTopIncl hgr
      (VertexAlgebra.ZhuAlgebra hgr)).restrictScalars ℂ)) =
      (Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr)).restrictScalars ℂ := by
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let T : Ideal R :=
    { carrier := { r : R | FormalVertexAxioms.inducedModuleTopIncl hgr R r ∈ W }
      zero_mem' := by simp [W.zero_mem]
      add_mem' := fun {r₁ r₂} h₁ h₂ ↦ by
        change FormalVertexAxioms.inducedModuleTopIncl hgr R (r₁ + r₂) ∈ W
        rw [map_add]; exact W.add_mem h₁ h₂
      smul_mem' := fun s {r} hr ↦ by
        obtain ⟨a, rfl⟩ := VertexAlgebra.zhuMk_surjective hgr s
        change FormalVertexAxioms.inducedModuleTopIncl hgr R
          (VertexAlgebra.zhuMk hgr a • r) ∈ W
        rw [← FormalVertexAxioms.moduleZeroMode_inducedModuleTopIncl hgr R a r]
        have hatop : a ∈ ⨆ k : ℤ, weight k := by
          rw [hgr.isInternal.submodule_iSup_eq_top]; trivial
        exact Submodule.iSup_induction (p := weight)
          (motive := fun v ↦
            VertexAlgebra.moduleZeroMode M hgr v
              (FormalVertexAxioms.inducedModuleTopIncl hgr R r) ∈ W) hatop
          (fun k v hv ↦ by
            rw [VertexAlgebra.moduleZeroMode_of_mem_weight M hgr hv]
            exact hW.ncoeff_mem v hr (k - 1))
          (by simp) (fun _ _ h₁ h₂ ↦ by simp [map_add, W.add_mem h₁ h₂]) }
  have hTJ : T ≤ Ring.jacobson R := fun r hr ↦ by
    rw [← hJeq, ← inducedModuleTopIncl_mem_ker_vacuumEvalLift_iff hgr hcft r]
    exact hWK hr
  have hMod : ∀ r : R, r - (zhuVacuumEval hgr hcft r) • (1 : R) ∈ T := fun r ↦ by
    have hker : r - (zhuVacuumEval hgr hcft r) • (1 : R) ∈
        RingHom.ker (zhuVacuumEval hgr hcft).toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_smul, map_one,
        smul_eq_mul, mul_one, sub_self]
    exact generatedJacobson_le_of_mem hω hgr hcft hJeq hW huW _ (hJeq ▸ hker)
  let M' : Submodule R (R ⧸ T) :=
    { carrier := { q : R ⧸ T | ∃ α : ℂ, q = T.mkQ (α • (1 : R)) }
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
        exact ⟨α + β, by rw [← map_add, ← add_smul]⟩
      smul_mem' := by
        rintro r _ ⟨α, rfl⟩
        refine ⟨zhuVacuumEval hgr hcft r * α, Submodule.Quotient.eq T |>.mpr ?_⟩
        have hdiff : r • (α • (1 : R)) - (zhuVacuumEval hgr hcft r * α) • (1 : R) =
            α • (r - (zhuVacuumEval hgr hcft r) • (1 : R)) := by
          simp [smul_eq_mul, smul_sub, smul_smul, mul_comm]
        have hmem := hMod r
        change FormalVertexAxioms.inducedModuleTopIncl hgr R
          (r - (zhuVacuumEval hgr hcft r) • (1 : R)) ∈ W at hmem
        have hmem' : FormalVertexAxioms.inducedModuleTopIncl hgr R
            (α • (r - (zhuVacuumEval hgr hcft r) • (1 : R))) ∈ W := by
          rw [map_smul]; exact W.smul_mem α hmem
        rwa [← hdiff] at hmem' }
  have hcompl : IsCompl M' (Submodule.map T.mkQ (Ring.jacobson R)) := by
    refine ⟨Submodule.disjoint_def.mpr fun q hqM hqJ ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · obtain ⟨α, rfl⟩ := hqM
      obtain ⟨j, hj, hj_eq⟩ := Submodule.mem_map.mp hqJ
      have hsub : α • (1 : R) - j ∈ T := (Submodule.Quotient.eq T).mp hj_eq.symm
      have hj' : j ∈ RingHom.ker (zhuVacuumEval hgr hcft).toRingHom := hJeq ▸ hj
      have hα1 : α • (1 : R) ∈ RingHom.ker (zhuVacuumEval hgr hcft).toRingHom := by
        rw [← sub_add_cancel (α • (1 : R)) j]
        exact (RingHom.ker (zhuVacuumEval hgr hcft).toRingHom).add_mem (hJeq ▸ hTJ hsub) hj'
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, map_one,
        smul_eq_mul, mul_one] at hα1
      rw [hα1, zero_smul, map_zero]
    · intro q _
      obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective T q
      have hr_split : T.mkQ r = T.mkQ (zhuVacuumEval hgr hcft r • (1 : R)) +
          T.mkQ (r - zhuVacuumEval hgr hcft r • (1 : R)) := by
        rw [← map_add, add_sub_cancel]
      rw [hr_split]
      refine Submodule.add_mem_sup ⟨zhuVacuumEval hgr hcft r, rfl⟩ (Submodule.mem_map_of_mem ?_)
      rw [← hJeq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_smul,
        map_one, smul_eq_mul, mul_one, sub_self]
  have heq : T = Ring.jacobson R := eq_jacobson_of_isCompl_quotient hTJ ⟨M', hcompl⟩
  ext r; exact SetLike.ext_iff.mp heq r

private lemma extensionVector_induced_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr))
    (hJne : Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) ≠ ⊥) :
    (((FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
      (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1) ≠ 0 := by
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  intro hu0
  have heq := topLevel_ideal_eq_jacobson_of_mem hω hgr hcft hJeq M.isSubmodule_bot bot_le
    (Submodule.mem_bot ℂ |>.mpr hu0)
  apply hJne
  refine eq_bot_iff.mpr fun r hr ↦ ?_
  have hr' : FormalVertexAxioms.inducedModuleTopIncl hgr R r ∈ (⊥ : Submodule ℂ _) :=
    (SetLike.ext_iff.mp heq r).mpr hr
  rw [Submodule.mem_bot] at hr'
  exact (Submodule.mem_bot R).mpr
    (FormalVertexAxioms.inducedModuleTopIncl_injective hgr R (hr'.trans (map_zero _).symm))

private def restrictModuleHom {V M : Type*} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} [AddCommGroup M] [Module ℂ M] {W : FormalVertexModule A M}
    {K : Submodule ℂ M} (hK : W.IsSubmodule K) (f : FormalVertexModuleHom W W)
    (hf : ∀ x ∈ K, f x ∈ K) : FormalVertexModuleHom hK.submodule hK.submodule where
  toLinearMap :=
    { toFun := fun y ↦ ⟨f y.1, hf y.1 y.2⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add f y₁.1 y₂.1)
      map_smul' := fun α y ↦ Subtype.ext (map_smul f α y.1) }
  map_ncoeff' a n y := Subtype.ext <| by
    change f (((hK.submodule.field a)[[n]]) y : M) =
      (((hK.submodule.field a)[[n]]) (⟨f y.1, hf y.1 y.2⟩ : K) : M)
    rw [FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply, f.map_ncoeff,
      FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply]

/-- If `((W.field ω)[[1]]) y` belongs to `grad 0` in an internally `ℕ`-graded module where
`((W.field ω)[[1]])` acts as scalar `d` on `grad d`, then `y ∈ grad 0`. -/
lemma mem_grad_zero_of_ncoeff_one_mem_grad_zero {V M : Type*} [AddCommGroup V]
    [Module ℂ V] {A : FormalVertexAxioms ℂ V} {ω : V} [AddCommGroup M] [Module ℂ M]
    (W : FormalVertexModule A M) (grad : ℕ → Submodule ℂ M) (hInt : DirectSum.IsInternal grad)
    (hL0 : ∀ (d : ℕ) {z : M}, z ∈ grad d → ((W.field ω)[[1]]) z = (d : ℂ) • z)
    {y : M} (hy : ((W.field ω)[[1]]) y ∈ grad 0) : y ∈ grad 0 := by
  classical
  let _ : DirectSum.Decomposition grad := hInt.chooseDecomposition
  let dec := DirectSum.decomposeLinearEquiv grad y
  have hL0_dec : ∀ d : ℕ,
      (DirectSum.decomposeLinearEquiv grad (((W.field ω)[[1]]) y) d : M) =
        (d : ℂ) • (dec d : M) := fun d ↦
    DirectSum.Decomposition.inductionOn (ℳ := grad)
      (motive := fun z ↦
        (DirectSum.decomposeLinearEquiv grad (((W.field ω)[[1]]) z) d : M) =
          (d : ℂ) • (DirectSum.decomposeLinearEquiv grad z d : M))
      (by simp)
      (fun {i} z ↦ by
        rw [hL0 i z.2, map_smul, DirectSum.decomposeLinearEquiv_apply_coe grad i z]
        by_cases hid : i = d
        · subst hid
          rw [DirectSum.smul_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same, Submodule.coe_smul]
        · rw [DirectSum.smul_apply, DirectSum.lof_eq_of,
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hid), smul_zero, Submodule.coe_zero, smul_zero])
      (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂, smul_add]) y
  have hy_sum : y = dec.sum fun _ x ↦ (x : M) := by
    have hcoe := (DirectSum.decomposeLinearEquiv grad).symm_apply_apply y
    rw [DirectSum.decomposeLinearEquiv_symm_apply] at hcoe
    change DirectSum.coeAddMonoidHom grad dec = y at hcoe
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum] at hcoe
    exact hcoe.symm
  have hcomp0 : ∀ d : ℕ, d ≠ 0 → (dec d : M) = 0 := fun d hd0 ↦ by
    have h0_G0 : DirectSum.decomposeLinearEquiv grad (((W.field ω)[[1]]) y) d = 0 := by
      rw [DirectSum.decomposeLinearEquiv_apply_coe grad 0 ⟨_, hy⟩, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ hd0]
    have hdz := hL0_dec d
    rw [h0_G0, Submodule.coe_zero] at hdz
    exact (smul_eq_zero.mp hdz.symm).resolve_left (Nat.cast_ne_zero.mpr hd0)
  rw [hy_sum, DFinsupp.sum]
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  by_cases hd0 : d = 0
  · subst hd0; exact (dec 0).2
  · rw [hcomp0 d hd0]; exact (grad 0).zero_mem

end ZornAndGeneration

/-! ### 2. Proposition 3, Case 1 (`u ∈ V · J(A(V))`) -/

section PropositionThreeCaseMem

universe u

private lemma case_mem_W₁_eq_ker {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr))
    (huW₁ : (((FormalVertexAxioms.inducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
      (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1) ∈
      VertexAlgebra.generatedSubmodule
        (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) ''
          (Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) :
            Set (VertexAlgebra.ZhuAlgebra hgr)))) :
    VertexAlgebra.generatedSubmodule
      (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) ''
          (Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) :
            Set (VertexAlgebra.ZhuAlgebra hgr))) =
      LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap := by
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let grad := FormalVertexAxioms.inducedModuleGrad hgr R
  let J := Ring.jacobson R
  let ψ := vacuumEvalLift hgr hcft
  let K : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R) := LinearMap.ker ψ.toLinearMap
  have hKsub : M.IsSubmodule K := ψ.isSubmodule_ker
  let W₁ : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R) :=
    VertexAlgebra.generatedSubmodule M
      (FormalVertexAxioms.inducedModuleTopIncl hgr R '' (J : Set R))
  have hW₁sub : M.IsSubmodule W₁ := VertexAlgebra.isSubmodule_generatedSubmodule M _
  let v₁ := FormalVertexAxioms.inducedModuleTopIncl hgr R (1 : R)
  have hW₁_le_K : W₁ ≤ K := (VertexAlgebra.generatedSubmodule_le_iff hKsub).mpr <| by
    rintro _ ⟨r, hr, rfl⟩
    exact (inducedModuleTopIncl_mem_ker_vacuumEvalLift_iff hgr hcft r).mpr (hJeq ▸ hr)
  refine le_antisymm hW₁_le_K fun x hx ↦ ?_
  let N₁ := hW₁sub.quotient
  let ψ₁ := hW₁sub.lift ψ hW₁_le_K
  let v₁' : FormalVertexAxioms.InducedModule hgr R ⧸ W₁ := W₁.mkQ v₁
  have hv₁'_vl : VertexAlgebra.IsVacuumLike N₁ ω v₁' := by
    rw [VertexAlgebra.isVacuumLike_iff]
    change ((N₁.field ω)[[0]]) (Submodule.Quotient.mk v₁) = 0
    rw [hW₁sub.ncoeff_quotient_field_mk]
    exact (Submodule.Quotient.mk_eq_zero W₁).mpr huW₁
  let s := hv₁'_vl.toHom hω
  have hgen_N₁ : VertexAlgebra.generatedSubmodule N₁ {v₁'} = ⊤ := eq_top_iff.mpr <| by
    let S_top : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R) :=
      (VertexAlgebra.generatedSubmodule N₁ {v₁'}).comap hW₁sub.mkHom.toLinearMap
    have hS_sub : M.IsSubmodule S_top :=
      hW₁sub.mkHom.isSubmodule_comap (VertexAlgebra.isSubmodule_generatedSubmodule N₁ {v₁'})
    have hgrad0_le :
        (grad 0 : Set (FormalVertexAxioms.InducedModule hgr R)) ⊆ (S_top : Set _) := by
      intro y hy
      change y ∈ FormalVertexAxioms.inducedModuleGrad hgr R 0 at hy
      rw [← FormalVertexAxioms.range_inducedModuleTopIncl] at hy
      obtain ⟨r, rfl⟩ := hy
      have hdiff : FormalVertexAxioms.inducedModuleTopIncl hgr R r -
          zhuVacuumEval hgr hcft r • v₁ ∈ W₁ := by
        have hmemJ : r - zhuVacuumEval hgr hcft r • (1 : R) ∈ J := by
          dsimp only [J, R]
          rw [← hJeq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
            map_smul, map_one, smul_eq_mul, mul_one, sub_self]
        have hincl : FormalVertexAxioms.inducedModuleTopIncl hgr R
            (r - zhuVacuumEval hgr hcft r • (1 : R)) ∈ W₁ :=
          VertexAlgebra.subset_generatedSubmodule M _ ⟨_, hmemJ, rfl⟩
        simpa [map_sub, map_smul, v₁] using hincl
      change hW₁sub.mkHom (FormalVertexAxioms.inducedModuleTopIncl hgr R r) ∈
        VertexAlgebra.generatedSubmodule N₁ {v₁'}
      rw [hW₁sub.mkHom_apply]
      have hmk_eq : (Submodule.Quotient.mk (FormalVertexAxioms.inducedModuleTopIncl hgr R r) :
          FormalVertexAxioms.InducedModule hgr R ⧸ W₁) = zhuVacuumEval hgr hcft r • v₁' := by
        rw [← sub_eq_zero]
        change (Submodule.Quotient.mk (FormalVertexAxioms.inducedModuleTopIncl hgr R r) :
            FormalVertexAxioms.InducedModule hgr R ⧸ W₁) -
          zhuVacuumEval hgr hcft r • Submodule.Quotient.mk v₁ = 0
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
        exact (Submodule.Quotient.mk_eq_zero W₁).mpr hdiff
      rw [hmk_eq]
      exact (VertexAlgebra.generatedSubmodule N₁ {v₁'}).smul_mem _
        (VertexAlgebra.subset_generatedSubmodule N₁ {v₁'} rfl)
    have hM_le : (⊤ : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R)) ≤ S_top := by
      rw [← FormalVertexAxioms.generatedSubmodule_inducedModuleGrad_zero hgr R]
      exact (VertexAlgebra.generatedSubmodule_le_iff hS_sub).mpr hgrad0_le
    intro q _
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective W₁ q
    have hy : y ∈ S_top := hM_le Submodule.mem_top
    simpa [S_top] using hy
  have hs_surj : Function.Surjective s := by
    change Function.Surjective s.toLinearMap
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hgen_N₁,
      VertexAlgebra.generatedSubmodule_le_iff s.isSubmodule_range]
    rintro _ rfl
    exact ⟨A.vacuum, hv₁'_vl.toHom_vacuum hω⟩
  obtain ⟨v, hv⟩ := hs_surj (W₁.mkQ x)
  have hv0 : v = 0 := by
    have hcomp := hv₁'_vl.comp_toHom_eq_id hω ψ₁ (by
      change ψ₁ (Submodule.Quotient.mk v₁) = A.vacuum
      rw [hW₁sub.lift_mk]
      dsimp [ψ, v₁]
      rw [vacuumEvalLift_topIncl, map_one, one_smul])
    have h1 := DFunLike.congr_fun hcomp v
    rw [FormalVertexModuleHom.comp_apply, hv, FormalVertexModuleHom.id_apply] at h1
    have hψx : ψ₁ (W₁.mkQ x) = 0 := by
      rw [show W₁.mkQ x = Submodule.Quotient.mk x from rfl, hW₁sub.lift_mk]
      exact LinearMap.mem_ker.mp hx
    rw [hψx] at h1; exact h1.symm
  have hqx0 : W₁.mkQ x = 0 := by rw [← hv, hv0, map_zero]
  exact (Submodule.Quotient.mk_eq_zero W₁).mp hqx0

private lemma ker_lift_eq_map {K V M M₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} [AddCommGroup M] [Module K M] {W : FormalVertexModule A M}
    [AddCommGroup M₂] [Module K M₂] {W₂ : FormalVertexModule A M₂}
    {Q : Submodule K M} (hQ : W.IsSubmodule Q) (f : FormalVertexModuleHom W W₂)
    (hQ_le : Q ≤ LinearMap.ker f.toLinearMap) :
    LinearMap.ker (hQ.lift f hQ_le).toLinearMap =
      (LinearMap.ker f.toLinearMap).map Q.mkQ := by
  ext y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Q y
  rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, hQ.lift_mk]
  refine ⟨fun hx ↦ Submodule.mem_map_of_mem hx, fun hx ↦ ?_⟩
  obtain ⟨x', hx', hx_eq⟩ := Submodule.mem_map.mp hx
  have hsub : x' - x ∈ Q := (Submodule.Quotient.eq Q).mp hx_eq
  simpa [sub_sub_cancel] using (LinearMap.ker f.toLinearMap).sub_mem hx' (hQ_le hsub)

private abbrev memLift {V : Type u} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
    {ω : V} {weight : ℤ → Submodule ℂ V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {Q : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hQ : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule Q)
    (hQK : Q ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap) :
    FormalVertexModuleHom hQ.quotient (selfModule A) :=
  hQ.lift (vacuumEvalLift hgr hcft) hQK

private abbrev memKb {V : Type u} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
    {ω : V} {weight : ℤ → Submodule ℂ V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {Q : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hQ : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule Q)
    (hQK : Q ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap) :
    Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr) ⧸ Q) :=
  LinearMap.ker (memLift hgr hcft hQ hQK).toLinearMap

private abbrev memKbMod {V : Type u} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
    {ω : V} {weight : ℤ → Submodule ℂ V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {Q : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hQ : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule Q)
    (hQK : Q ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap) :
    FormalVertexModule A (memKb hgr hcft hQ hQK) :=
  (memLift hgr hcft hQ hQK).isSubmodule_ker.submodule

private abbrev memGrad {V : Type u} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V}
    {ω : V} {weight : ℤ → Submodule ℂ V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {Q : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hQ : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule Q)
    (hQK : Q ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap) :
    ℕ → Submodule ℂ (memKb hgr hcft hQ hQK) := fun d ↦
  ((LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap ⊓
    FormalVertexAxioms.inducedModuleGrad hgr (VertexAlgebra.ZhuAlgebra hgr) d).map
    Q.mkQ).comap (memKb hgr hcft hQ hQK).subtype

private lemma case_mem_Kb_irr_and_scalar {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr))
    (hW₁_le_K :
      VertexAlgebra.generatedSubmodule
        (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) ''
          (Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) :
            Set (VertexAlgebra.ZhuAlgebra hgr))) ≤
      LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap)
    (hW_eq_K : ∀ W : Submodule ℂ
        (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)),
      (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule W →
      W ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap →
      (((FormalVertexAxioms.inducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1) ∈ W →
      W = LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap)
    (hK_eq_u : LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap =
      VertexAlgebra.generatedSubmodule
        (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
        {(((FormalVertexAxioms.inducedModule hgr
          (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
          (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1)})
    {Q : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hQ : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule Q)
    (hQK : Q ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap)
    (hQΦ : ∀ x ∈ Q, conformalEndoLift hgr x ∈ Q)
    (huQ : (((FormalVertexAxioms.inducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1) ∉ Q)
    (hQmax : ∀ Q' : Submodule ℂ
        (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)),
      (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule Q' →
      Q' ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap →
      (∀ x ∈ Q', conformalEndoLift hgr x ∈ Q') →
      (((FormalVertexAxioms.inducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1) ∉ Q' →
      Q ≤ Q' → Q' = Q) :
    (memKbMod hgr hcft hQ hQK).IsIrreducible ∧
      ∃ c₀ : ℂ, ∀ x ∈ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap,
        Q.mkQ (conformalEndoLift hgr x) = c₀ • Q.mkQ x := by
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let ψ := vacuumEvalLift hgr hcft
  let K : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R) := LinearMap.ker ψ.toLinearMap
  let v₁ := FormalVertexAxioms.inducedModuleTopIncl hgr R (1 : R)
  let u := ((M.field ω)[[0]]) v₁
  let Φ := conformalEndoLift hgr
  have hΦ_mem : ∀ x, Φ x ∈ K := fun x ↦
    hW₁_le_K (conformalEndoLift_mem_generatedJacobson hω hgr hcft hJeq x)
  let E := hQ.quotient
  let ψb := memLift hgr hcft hQ hQK
  let Kb := memKb hgr hcft hQ hQK
  let Kb_mod := memKbMod hgr hcft hQ hQK
  have hKb_eq : Kb = K.map Q.mkQ := ker_lift_eq_map hQ ψ hQK
  let ΦE : FormalVertexModuleHom E E := hQ.lift (hQ.mkHom.comp Φ) fun x hx ↦ by
    rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, FormalVertexModuleHom.comp_apply,
      hQ.mkHom_apply]
    exact (Submodule.Quotient.mk_eq_zero Q).mpr (hQΦ x hx)
  have hΦE_Kb : ∀ y ∈ Kb, ΦE y ∈ Kb := fun y _ ↦ by
    obtain ⟨x, hx_eq⟩ := Submodule.Quotient.mk_surjective Q y
    rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, ← hx_eq, hQ.lift_mk,
      FormalVertexModuleHom.comp_apply, hQ.mkHom_apply, hQ.lift_mk]
    exact hΦ_mem x
  let ΦK := restrictModuleHom ψb.isSubmodule_ker ΦE hΦE_Kb
  have huK : u ∈ K := extensionVector_induced_mem_ker hgr hcft
  have hKb_nontriv : Nontrivial Kb := by
    refine ⟨⟨⟨Q.mkQ u, hKb_eq ▸ Submodule.mem_map_of_mem huK⟩, 0, fun h0 ↦ huQ ?_⟩⟩
    exact (Submodule.Quotient.mk_eq_zero Q).mp (congrArg Subtype.val h0)
  have hΦK_irr : ∀ U : Submodule ℂ Kb, Kb_mod.IsSubmodule U → (∀ y ∈ U, ΦK y ∈ U) →
      U = ⊥ ∨ U = ⊤ := by
    intro U hU hUΦ
    let ι := ψb.isSubmodule_ker.subtypeHom
    let U' : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R) :=
      (U.map ι.toLinearMap).comap hQ.mkHom.toLinearMap
    have hU'_sub : M.IsSubmodule U' := hQ.mkHom.isSubmodule_comap (ι.isSubmodule_map hU)
    have hQ_le_U' : Q ≤ U' := fun x hx ↦ by
      change hQ.mkHom x ∈ U.map ι.toLinearMap
      rw [hQ.mkHom_apply, (Submodule.Quotient.mk_eq_zero Q).mpr hx]
      exact Submodule.zero_mem _
    have hU'_le_K : U' ≤ K := fun x hx ↦ by
      change hQ.mkHom x ∈ U.map ι.toLinearMap at hx
      obtain ⟨y, _, hy_eq⟩ := Submodule.mem_map.mp hx
      have hker : hQ.mkHom x ∈ Kb := by
        rw [← hy_eq]
        change ι y ∈ Kb
        rw [ψb.isSubmodule_ker.subtypeHom_apply]
        exact y.2
      rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, hQ.mkHom_apply,
        hQ.lift_mk] at hker
      exact hker
    have hU'_Φ : ∀ x ∈ U', Φ x ∈ U' := fun x hx ↦ by
      change hQ.mkHom (Φ x) ∈ U.map ι.toLinearMap
      obtain ⟨y, hyU, hy_eq⟩ := Submodule.mem_map.mp hx
      refine ⟨ΦK y, hUΦ y hyU, ?_⟩
      have hy_eq' : y.1 = Submodule.Quotient.mk x := by
        simpa [ι, hQ.mkHom_apply] using hy_eq
      change ι (ΦK y) = hQ.mkHom (Φ x)
      rw [ψb.isSubmodule_ker.subtypeHom_apply]
      change ΦE y.1 = hQ.mkHom (Φ x)
      dsimp only [ΦE]
      rw [hy_eq', hQ.lift_mk, FormalVertexModuleHom.comp_apply]
    by_cases huU' : u ∈ U'
    · right
      have hU'_eq : U' = K := hW_eq_K U' hU'_sub hU'_le_K huU'
      refine eq_top_iff.mpr fun y _ ↦ ?_
      obtain ⟨x, hx_eq⟩ := Submodule.Quotient.mk_surjective Q y.1
      have hxK : x ∈ K := by
        have hyker := y.2
        rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, ← hx_eq, hQ.lift_mk]
          at hyker
        exact hyker
      have hxU' : x ∈ U' := hU'_eq ▸ hxK
      obtain ⟨z, hzU, hz_eq⟩ := Submodule.mem_map.mp hxU'
      have hzy : z = y := Subtype.ext (by
        simpa [ι, hx_eq, hQ.mkHom_apply] using hz_eq)
      exact hzy ▸ hzU
    · left
      have hU'_eq : U' = Q := hQmax U' hU'_sub hU'_le_K hU'_Φ huU' hQ_le_U'
      refine eq_bot_iff.mpr fun y hyU ↦ (Submodule.mem_bot ℂ).mpr (Subtype.ext ?_)
      obtain ⟨x, hx_eq⟩ := Submodule.Quotient.mk_surjective Q y.1
      have hxU' : x ∈ U' := Submodule.mem_map.mpr ⟨y, hyU, by
        simp [ι, hx_eq, hQ.mkHom_apply]⟩
      have hxQ : x ∈ Q := hU'_eq ▸ hxU'
      rw [← hx_eq, (Submodule.Quotient.mk_eq_zero Q).mpr hxQ]; rfl
  have hrk : Module.rank ℂ Kb ≤ Cardinal.aleph0 := by
    have hrk_map := rank_le_aleph0_quotient_of_generatedSubmodule_singleton hgr (Q := Q) hK_eq_u
    exact (LinearEquiv.rank_eq (LinearEquiv.ofEq Kb (K.map Q.mkQ) hKb_eq)).trans_le hrk_map
  obtain ⟨c₀, hc₀⟩ := exists_scalar_of_hom_irreducible_of_rank_le_aleph0 hKb_nontriv ΦK hΦK_irr hrk
  have hKb_irr : Kb_mod.IsIrreducible :=
    FormalVertexModule.isIrreducible_iff.mpr ⟨hKb_nontriv, fun U hU ↦ hΦK_irr U hU fun y hy ↦ by
      rw [hc₀ y]; exact U.smul_mem c₀ hy⟩
  refine ⟨hKb_irr, c₀, fun x hx ↦ ?_⟩
  let y : Kb := ⟨Q.mkQ x, hKb_eq ▸ Submodule.mem_map_of_mem hx⟩
  have h1 := congrArg Subtype.val (hc₀ y)
  change ΦE (Submodule.Quotient.mk x) = c₀ • Q.mkQ x at h1
  rw [show ΦE = hQ.lift (hQ.mkHom.comp Φ) _ from rfl, hQ.lift_mk,
    FormalVertexModuleHom.comp_apply, hQ.mkHom_apply] at h1
  exact h1

private lemma case_mem_kb_L0 {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {Q : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hQ : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule Q)
    (hQK : Q ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap)
    (c₀ : ℂ) (hc₀ : ∀ x ∈ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap,
      Q.mkQ (conformalEndoLift hgr x) = c₀ • Q.mkQ x)
    (d : ℕ) {y : memKb hgr hcft hQ hQK} (hy : y ∈ memGrad hgr hcft hQ hQK d) :
    (((memKbMod hgr hcft hQ hQK).field ω)[[1]]) y = (c₀ + (d : ℂ)) • y := by
  let Kb := memKb hgr hcft hQ hQK
  let Kb_mod := memKbMod hgr hcft hQ hQK
  dsimp only [memGrad] at hy
  rw [Submodule.mem_comap, Submodule.mem_map] at hy
  obtain ⟨x, hx, hx_eq⟩ := hy
  apply Subtype.ext
  change (((Kb_mod.field ω)[[1]]) y :
    FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr) ⧸ Q) =
    (c₀ + (d : ℂ)) • Kb.subtype y
  rw [FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply,
    show y.1 = Kb.subtype y from rfl, ← hx_eq]
  change ((hQ.quotient.field ω)[[1]]) (Submodule.Quotient.mk x) = (c₀ + (d : ℂ)) • Q.mkQ x
  rw [hQ.ncoeff_quotient_field_mk, ncoeff_one_conformal_inducedModuleGrad_eq hω hgr d hx.2,
    Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
  have hΦx : Submodule.Quotient.mk (conformalEndoLift hgr x) = c₀ • Q.mkQ x := hc₀ x hx.1
  rw [hΦx]
  change c₀ • Q.mkQ x + (d : ℂ) • Q.mkQ x = (c₀ + (d : ℂ)) • Q.mkQ x
  rw [← add_smul]

private lemma case_mem_kb_isInternal {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {Q : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hQ : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule Q)
    (hQK : Q ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap)
    (c₀ : ℂ) (hc₀ : ∀ x ∈ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap,
      Q.mkQ (conformalEndoLift hgr x) = c₀ • Q.mkQ x) :
    DirectSum.IsInternal (memGrad hgr hcft hQ hQK) := by
  let ψ := vacuumEvalLift hgr hcft
  let K := LinearMap.ker ψ.toLinearMap
  let Kb := memKb hgr hcft hQ hQK
  let Kb_mod := memKbMod hgr hcft hQ hQK
  let G := memGrad hgr hcft hQ hQK
  have hKb_eq : Kb = K.map Q.mkQ := ker_lift_eq_map hQ ψ hQK
  have hK_gr : Submodule.IsGradedSubmodule
      (FormalVertexAxioms.inducedModuleGrad hgr (VertexAlgebra.ZhuAlgebra hgr)) K :=
    (FormalVertexAxioms.inducedModule_isNatGradable hgr _).isGradedSubmodule_ker
      (hcft.selfModule_isNatGradable hgr) ψ (fun d _ hx ↦ vacuumEvalLift_mem_weight hgr hcft d hx)
  have hG_top : (⨆ d : ℕ, G d) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨x, hx_eq⟩ := Submodule.Quotient.mk_surjective Q y.1
    have hxK : x ∈ K := by
      have hyker := y.2
      rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, ← hx_eq, hQ.lift_mk] at hyker
      exact hyker
    obtain ⟨z, hz_mem, hz_eq⟩ := Submodule.iSup_induction
      (p := fun d ↦ K ⊓
        FormalVertexAxioms.inducedModuleGrad hgr (VertexAlgebra.ZhuAlgebra hgr) d)
      (motive := fun x' ↦ ∃ z ∈ ⨆ d : ℕ, G d, z.1 = Q.mkQ x')
      ((Submodule.isGradedSubmodule_def
        (FormalVertexAxioms.inducedModuleGrad hgr (VertexAlgebra.ZhuAlgebra hgr)) K).mp
          hK_gr hxK)
      (fun d x' hx' ↦ ⟨⟨Q.mkQ x', show Q.mkQ x' ∈ Kb from
          hKb_eq ▸ Submodule.mem_map_of_mem hx'.1⟩,
        Submodule.mem_iSup_of_mem d (show Q.mkQ x' ∈ (K ⊓
          FormalVertexAxioms.inducedModuleGrad hgr (VertexAlgebra.ZhuAlgebra hgr) d).map Q.mkQ
          from Submodule.mem_map_of_mem hx'), rfl⟩)
      ⟨0, Submodule.zero_mem _, (map_zero Q.mkQ).symm⟩
      (fun _ _ ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩ ↦
        ⟨z₁ + z₂, Submodule.add_mem _ hz₁ hz₂, by simp [map_add, h₁, h₂]⟩)
    exact (Subtype.ext (hz_eq.trans hx_eq)) ▸ hz_mem
  have hG_L0 := case_mem_kb_L0 hω hgr hcft hQ hQK c₀ hc₀
  have hG_ind : iSupIndep G := by
    refine iSupIndep_def.mpr fun d ↦ Submodule.disjoint_def.mpr fun y hy₁ hy₂ ↦ ?_
    have heig₁ : y ∈ Module.End.eigenspace ((Kb_mod.field ω)[[1]]) (c₀ + (d : ℂ)) :=
      Module.End.mem_eigenspace_iff.mpr (hG_L0 d hy₁)
    have heig₂ : y ∈ ⨆ (μ : ℂ) (_ : μ ≠ c₀ + (d : ℂ)),
        Module.End.eigenspace ((Kb_mod.field ω)[[1]]) μ := by
      have hle : (⨆ (j : ℕ) (_ : j ≠ d), G j) ≤ ⨆ (μ : ℂ) (_ : μ ≠ c₀ + (d : ℂ)),
          Module.End.eigenspace ((Kb_mod.field ω)[[1]]) μ :=
        iSup₂_le fun j hjd z hz ↦ Submodule.mem_iSup_of_mem (c₀ + (j : ℂ))
          (Submodule.mem_iSup_of_mem (by
            intro heq; apply hjd; exact Nat.cast_injective (add_left_cancel heq))
            (Module.End.mem_eigenspace_iff.mpr (hG_L0 j hz)))
      exact hle hy₂
    exact Submodule.disjoint_def.mp
      (iSupIndep_def.mp (Module.End.eigenspaces_iSupIndep ((Kb_mod.field ω)[[1]])) (c₀ + (d : ℂ)))
      y heig₁ heig₂
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hG_ind hG_top

private lemma case_mem_kb_ncoeff {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {weight : ℤ → Submodule ℂ V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {Q : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hQ : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule Q)
    (hQK : Q ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap) :
    ∀ {k : ℤ} {a : V}, a ∈ weight k → ∀ {d : ℕ} {y : memKb hgr hcft hQ hQK},
      y ∈ memGrad hgr hcft hQ hQK d → ∀ m : ℤ,
        (k + (d : ℤ) - m - 1 < 0 → (((memKbMod hgr hcft hQ hQK).field a)[[m]]) y = 0) ∧
          (∀ r : ℕ, (r : ℤ) = k + (d : ℤ) - m - 1 →
            (((memKbMod hgr hcft hQ hQK).field a)[[m]]) y ∈ memGrad hgr hcft hQ hQK r) := by
  intro k a ha d y hy m
  let ψ := vacuumEvalLift hgr hcft
  have hKsub := ψ.isSubmodule_ker
  dsimp only [memGrad] at hy
  rw [Submodule.mem_comap, Submodule.mem_map] at hy
  obtain ⟨x, hx, hx_eq⟩ := hy
  have hmod := FormalVertexAxioms.inducedModule_isNatGradable hgr
    (VertexAlgebra.ZhuAlgebra hgr)
  have hnc := hmod.ncoeff_mem ha hx.2 m
  have hact : ((((memKbMod hgr hcft hQ hQK).field a)[[m]]) y :
      FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr) ⧸ Q) =
      Q.mkQ ((((FormalVertexAxioms.inducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr)).field a)[[m]]) x) := by
    change ((((memLift hgr hcft hQ hQK).isSubmodule_ker.submodule.field a)[[m]]) y :
      FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr) ⧸ Q) = _
    rw [FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply
        (memLift hgr hcft hQ hQK).isSubmodule_ker,
      show y.1 = (memKb hgr hcft hQ hQK).subtype y from rfl, ← hx_eq]
    exact hQ.ncoeff_quotient_field_mk a m x
  refine ⟨fun hlt ↦ Subtype.ext ?_, fun r hr ↦ ?_⟩
  · change ((((memKbMod hgr hcft hQ hQK).field a)[[m]]) y :
      FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr) ⧸ Q) = 0
    rw [hact, hnc.1 hlt, map_zero]
  · dsimp only [memGrad]
    rw [Submodule.mem_comap]
    change ((((memKbMod hgr hcft hQ hQK).field a)[[m]]) y :
      FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr) ⧸ Q) ∈
      (LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap ⊓
        FormalVertexAxioms.inducedModuleGrad hgr (VertexAlgebra.ZhuAlgebra hgr) r).map Q.mkQ
    rw [hact]
    exact Submodule.mem_map_of_mem ⟨hKsub.ncoeff_mem a hx.1 m, hnc.2 r hr⟩

private lemma case_mem_kb_natGradable {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    {Q : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hQ : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule Q)
    (hQK : Q ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap)
    (c₀ : ℂ) (hc₀ : ∀ x ∈ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap,
      Q.mkQ (conformalEndoLift hgr x) = c₀ • Q.mkQ x) :
    (∀ (d : ℕ) {y : memKb hgr hcft hQ hQK}, y ∈ memGrad hgr hcft hQ hQK d →
      (((memKbMod hgr hcft hQ hQK).field ω)[[1]]) y = (c₀ + (d : ℂ)) • y) ∧
      VertexAlgebra.IsNatGradable (memKbMod hgr hcft hQ hQK) weight (memGrad hgr hcft hQ hQK) :=
  ⟨case_mem_kb_L0 hω hgr hcft hQ hQK c₀ hc₀,
    ⟨case_mem_kb_isInternal hω hgr hcft hQ hQK c₀ hc₀,
      case_mem_kb_ncoeff hgr hcft hQ hQK⟩⟩

private lemma case_mem_G0_ne_bot {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr))
    (hW₁_le_K :
      VertexAlgebra.generatedSubmodule
        (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) ''
          (Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) :
            Set (VertexAlgebra.ZhuAlgebra hgr))) ≤
      LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap)
    {Q : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hQ : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule Q)
    (hQK : Q ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap)
    (huQ : (((FormalVertexAxioms.inducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1) ∉ Q)
    (hKb_irr : (memKbMod hgr hcft hQ hQK).IsIrreducible)
    (c₀ : ℂ) (hc₀ : ∀ x ∈ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap,
      Q.mkQ (conformalEndoLift hgr x) = c₀ • Q.mkQ x) :
    memGrad hgr hcft hQ hQK 0 ≠ ⊥ := by
  intro hG0_bot
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let grad := FormalVertexAxioms.inducedModuleGrad hgr R
  let ψ := vacuumEvalLift hgr hcft
  let K : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R) := LinearMap.ker ψ.toLinearMap
  let v₁ := FormalVertexAxioms.inducedModuleTopIncl hgr R (1 : R)
  let u := ((M.field ω)[[0]]) v₁
  let Φ := conformalEndoLift hgr
  have hHol' := VertexAlgebra.isHolomorphic_iff.mp hHol
  let Kb := memKb hgr hcft hQ hQK
  let Kb_mod := memKbMod hgr hcft hQ hQK
  let G := memGrad hgr hcft hQ hQK
  have hKb_eq : Kb = K.map Q.mkQ := ker_lift_eq_map hQ ψ hQK
  obtain ⟨hG_L0, hG_nat⟩ := case_mem_kb_natGradable hω hgr hcft hQ hQK c₀ hc₀
  have huK : u ∈ K := extensionVector_induced_mem_ker hgr hcft
  have hu_grad : u ∈ grad 1 :=
    ((FormalVertexAxioms.inducedModule_isNatGradable hgr R).ncoeff_mem
      (VertexAlgebra.mem_weight_two_of_isConformalVector hω hgr)
      (FormalVertexAxioms.inducedModuleTopIncl_mem_grad_zero hgr R 1) 0).2 1 (by omega)
  let ub : Kb := ⟨Q.mkQ u, hKb_eq ▸ Submodule.mem_map_of_mem huK⟩
  have hub_ne : ub ≠ 0 :=
    fun h0 ↦ huQ ((Submodule.Quotient.mk_eq_zero Q).mp (congrArg Subtype.val h0))
  have hub_G1 : ub ∈ G 1 := Submodule.mem_map_of_mem ⟨huK, hu_grad⟩
  have hG_shift := hG_nat.shiftDown 1 fun n hn ↦ by
    have hn0 : n = 0 := by omega
    subst hn0; exact hG0_bot
  obtain ⟨e⟩ := hHol'.2 Kb Kb_mod (fun n ↦ G (n + 1)) hG_shift hKb_irr
  have hub_sing : ub ∈ VertexAlgebra.singularSubmodule Kb_mod weight :=
    grad_zero_le_singularSubmodule hG_shift (show ub ∈ G (0 + 1) by simpa using hub_G1)
  have heub_wt0 : e ub ∈ weight 0 := by
    rw [← singularSubmodule_selfModule_eq_weight_zero hgr hcft hHol'.1]
    exact mem_singularSubmodule_of_equiv_rat e hub_sing
  have hL0_zero : (((selfModule A).field ω)[[1]]) (e ub) = 0 := by
    simpa [FormalVertexAxioms.virasoroMode_apply] using hgr.eigenspace 0 heub_wt0
  have hL0_ub := hG_L0 1 hub_G1
  rw [← e.map_ncoeff, hL0_ub, map_smul, Nat.cast_one] at hL0_zero
  have hc₀_neg1 : c₀ = -1 := by
    have hene : e ub ≠ 0 := fun h0 ↦ hub_ne (EquivLike.injective e (h0.trans (map_zero _).symm))
    exact add_eq_zero_iff_eq_neg.mp ((smul_eq_zero.mp hL0_zero).resolve_right hene)
  have hω_mem_J : VertexAlgebra.zhuMk hgr ω ∈ Ring.jacobson R := by
    rw [← hJeq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact zhuVacuumEval_zhuMk_of_pos hgr hcft (by omega)
      (VertexAlgebra.mem_weight_two_of_isConformalVector hω hgr)
  have hω_incl_K :
      FormalVertexAxioms.inducedModuleTopIncl hgr R (VertexAlgebra.zhuMk hgr ω) ∈ K :=
    hW₁_le_K (VertexAlgebra.subset_generatedSubmodule M _ ⟨_, hω_mem_J, rfl⟩)
  have hω_incl_G0 : (⟨Q.mkQ (FormalVertexAxioms.inducedModuleTopIncl hgr R
      (VertexAlgebra.zhuMk hgr ω)), hKb_eq ▸ Submodule.mem_map_of_mem hω_incl_K⟩ : Kb) ∈
      G 0 :=
    Submodule.mem_map_of_mem
      ⟨hω_incl_K, FormalVertexAxioms.inducedModuleTopIncl_mem_grad_zero hgr R _⟩
  dsimp only [G] at hω_incl_G0
  rw [hG0_bot, Submodule.mem_bot] at hω_incl_G0
  have hω_incl_Q :
      FormalVertexAxioms.inducedModuleTopIncl hgr R (VertexAlgebra.zhuMk hgr ω) ∈ Q :=
    (Submodule.Quotient.mk_eq_zero Q).mp (congrArg Subtype.val hω_incl_G0)
  have hΦu_Q : Φ u ∈ Q := by
    change Φ (((M.field ω)[[0]]) v₁) ∈ Q
    rw [Φ.map_ncoeff, conformalEndoLift_topIncl, one_mul]
    exact hQ.ncoeff_mem ω hω_incl_Q 0
  have hΦub_0 : c₀ • Q.mkQ u = 0 := by
    rw [← hc₀ u huK]
    exact (Submodule.Quotient.mk_eq_zero Q).mpr hΦu_Q
  have hQmk_ne : Q.mkQ u ≠ 0 := fun h0 ↦ huQ ((Submodule.Quotient.mk_eq_zero Q).mp h0)
  have hc₀_0 : c₀ = 0 := (smul_eq_zero.mp hΦub_0).resolve_right hQmk_ne
  rw [hc₀_0] at hc₀_neg1
  norm_num at hc₀_neg1

private lemma case_mem_c0_eq_zero {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr))
    (hW₁_le_K :
      VertexAlgebra.generatedSubmodule
        (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) ''
          (Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) :
            Set (VertexAlgebra.ZhuAlgebra hgr))) ≤
      LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap)
    {Q : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hQ : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule Q)
    (hQK : Q ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap)
    (huQ : (((FormalVertexAxioms.inducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1) ∉ Q)
    (hKb_irr : (memKbMod hgr hcft hQ hQK).IsIrreducible)
    (c₀ : ℂ) (hc₀ : ∀ x ∈ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap,
      Q.mkQ (conformalEndoLift hgr x) = c₀ • Q.mkQ x) :
    Nonempty (FormalVertexModuleEquiv (memKbMod hgr hcft hQ hQK) (selfModule A)) ∧ c₀ = 0 := by
  have hHol' := VertexAlgebra.isHolomorphic_iff.mp hHol
  obtain ⟨hG_L0, hG_nat⟩ := case_mem_kb_natGradable hω hgr hcft hQ hQK c₀ hc₀
  have hG0_ne : memGrad hgr hcft hQ hQK 0 ≠ ⊥ :=
    case_mem_G0_ne_bot hω hgr hcft hHol hJeq hW₁_le_K hQ hQK huQ hKb_irr c₀ hc₀
  obtain ⟨e⟩ := hHol'.2 (memKb hgr hcft hQ hQK) (memKbMod hgr hcft hQ hQK)
    (memGrad hgr hcft hQ hQK) hG_nat hKb_irr
  refine ⟨⟨e⟩, ?_⟩
  obtain ⟨y₀, hy₀_G0, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hG0_ne
  have hy₀_sing : y₀ ∈ VertexAlgebra.singularSubmodule (memKbMod hgr hcft hQ hQK) weight :=
    grad_zero_le_singularSubmodule hG_nat hy₀_G0
  have hey₀_wt0 : e y₀ ∈ weight 0 := by
    rw [← singularSubmodule_selfModule_eq_weight_zero hgr hcft hHol'.1]
    exact mem_singularSubmodule_of_equiv_rat e hy₀_sing
  have hL0_0 : (((selfModule A).field ω)[[1]]) (e y₀) = 0 := by
    simpa [FormalVertexAxioms.virasoroMode_apply] using hgr.eigenspace 0 hey₀_wt0
  have hL0_y₀ := hG_L0 0 hy₀_G0
  rw [← e.map_ncoeff, hL0_y₀, map_smul, Nat.cast_zero, add_zero] at hL0_0
  have hene : e y₀ ≠ 0 := fun h0 ↦ hy₀_ne (EquivLike.injective e (h0.trans (map_zero _).symm))
  exact (smul_eq_zero.mp hL0_0).resolve_right hene

private lemma case_mem_maximal_quotient {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight)
    (hJeq : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom =
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr))
    (hW₁_le_K :
      VertexAlgebra.generatedSubmodule
        (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) ''
          (Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) :
            Set (VertexAlgebra.ZhuAlgebra hgr))) ≤
      LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap)
    {Q : Submodule ℂ (FormalVertexAxioms.InducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))}
    (hQ : (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsSubmodule Q)
    (hQK : Q ≤ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap)
    (huQ : (((FormalVertexAxioms.inducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1) ∉ Q)
    (hKb_irr : (memKbMod hgr hcft hQ hQK).IsIrreducible)
    (c₀ : ℂ) (hc₀ : ∀ x ∈ LinearMap.ker (vacuumEvalLift hgr hcft).toLinearMap,
      Q.mkQ (conformalEndoLift hgr x) = c₀ • Q.mkQ x) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (W : FormalVertexModule A M)
      (ψ : FormalVertexModuleHom W (selfModule A)),
      Function.Surjective ψ ∧ IsIndecomposable W ∧
        Nonempty (FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A)) ∧
        ¬ ∃ s : FormalVertexModuleHom (selfModule A) W,
          ψ.comp s = FormalVertexModuleHom.id (selfModule A) := by
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let grad := FormalVertexAxioms.inducedModuleGrad hgr R
  let ψ := vacuumEvalLift hgr hcft
  let K : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R) := LinearMap.ker ψ.toLinearMap
  let v₁ := FormalVertexAxioms.inducedModuleTopIncl hgr R (1 : R)
  have hHol' := VertexAlgebra.isHolomorphic_iff.mp hHol
  let E := hQ.quotient
  let ψb := memLift hgr hcft hQ hQK
  have hψb_surj : Function.Surjective ψb := fun v ↦
    let ⟨x, hx⟩ := vacuumEvalLift_surjective hgr hcft hHol'.1 v
    ⟨Submodule.Quotient.mk x, by rw [show ψb = hQ.lift ψ hQK from rfl, hQ.lift_mk]; exact hx⟩
  let Kb := memKb hgr hcft hQ hQK
  let Kb_mod := memKbMod hgr hcft hQ hQK
  let G := memGrad hgr hcft hQ hQK
  obtain ⟨hG_L0, hG_nat⟩ := case_mem_kb_natGradable hω hgr hcft hQ hQK c₀ hc₀
  obtain ⟨⟨e⟩, hc₀_zero⟩ := case_mem_c0_eq_zero hω hgr hcft hHol hJeq hW₁_le_K hQ hQK huQ
    hKb_irr c₀ hc₀
  have hns : ¬ ∃ s : FormalVertexModuleHom (selfModule A) E,
      ψb.comp s = FormalVertexModuleHom.id (selfModule A) := by
    rintro ⟨s, hs⟩
    let s₀ := s A.vacuum
    let v₁b : FormalVertexAxioms.InducedModule hgr R ⧸ Q := Q.mkQ v₁
    have hψs₀ : ψb s₀ = A.vacuum := by
      simpa [s₀, FormalVertexModuleHom.comp_apply] using DFunLike.congr_fun hs A.vacuum
    have hψv₁b : ψb v₁b = A.vacuum := by
      change ψb (Submodule.Quotient.mk v₁) = A.vacuum
      rw [hQ.lift_mk]; dsimp [ψ, v₁]; rw [vacuumEvalLift_topIncl, map_one, one_smul]
    let y : Kb := ⟨s₀ - v₁b, by
      rw [LinearMap.mem_ker, FormalVertexModuleHom.coe_toLinearMap, map_sub, hψs₀, hψv₁b,
        sub_self]⟩
    have hL0_v₁b : ((E.field ω)[[1]]) v₁b =
        Q.mkQ (FormalVertexAxioms.inducedModuleTopIncl hgr R (VertexAlgebra.zhuMk hgr ω)) := by
      change ((E.field ω)[[1]]) (Submodule.Quotient.mk v₁) = _
      rw [hQ.ncoeff_quotient_field_mk, ← VertexAlgebra.moduleZeroMode_conformal M hω hgr,
        FormalVertexAxioms.moduleZeroMode_inducedModuleTopIncl, smul_eq_mul, mul_one]; rfl
    have hL0_s₀ : ((E.field ω)[[1]]) s₀ = 0 := by
      change ((E.field ω)[[1]]) (s A.vacuum) = 0
      rw [← s.map_ncoeff]
      have hvac0 : (((selfModule A).field ω)[[1]]) A.vacuum = 0 := by simp
      rw [hvac0, map_zero]
    have hL0_y_G0 : ((Kb_mod.field ω)[[1]]) y ∈ G 0 := by
      have hω_mem_J : VertexAlgebra.zhuMk hgr ω ∈ Ring.jacobson R := by
        rw [← hJeq, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact zhuVacuumEval_zhuMk_of_pos hgr hcft (by omega)
          (VertexAlgebra.mem_weight_two_of_isConformalVector hω hgr)
      have hω_incl_K : FormalVertexAxioms.inducedModuleTopIncl hgr R
          (VertexAlgebra.zhuMk hgr ω) ∈ K :=
        hW₁_le_K (VertexAlgebra.subset_generatedSubmodule M _ ⟨_, hω_mem_J, rfl⟩)
      refine Submodule.mem_map.mpr
        ⟨-FormalVertexAxioms.inducedModuleTopIncl hgr R (VertexAlgebra.zhuMk hgr ω),
          ⟨K.neg_mem hω_incl_K, (grad 0).neg_mem
            (FormalVertexAxioms.inducedModuleTopIncl_mem_grad_zero hgr R _)⟩, ?_⟩
      change Q.mkQ (-_) =
        ((((Kb_mod.field ω)[[1]]) y : Kb) : FormalVertexAxioms.InducedModule hgr R ⧸ Q)
      rw [FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply, map_sub, hL0_s₀,
        hL0_v₁b, zero_sub, map_neg]
    have hy_G0 : y ∈ G 0 :=
      mem_grad_zero_of_ncoeff_one_mem_grad_zero Kb_mod G hG_nat.isInternal
        (fun d z hz ↦ by have h := hG_L0 d hz; rwa [hc₀_zero, zero_add] at h) hL0_y_G0
    have hy_sing : y ∈ VertexAlgebra.singularSubmodule Kb_mod weight :=
      grad_zero_le_singularSubmodule hG_nat hy_G0
    have hey_wt0 : e y ∈ weight 0 := by
      rw [← singularSubmodule_selfModule_eq_weight_zero hgr hcft hHol'.1]
      exact mem_singularSubmodule_of_equiv_rat e hy_sing
    rw [(VertexAlgebra.isCftType_iff.mp hcft).2.2, Submodule.mem_span_singleton] at hey_wt0
    obtain ⟨α, hα⟩ := hey_wt0
    have hLneg_y : ((Kb_mod.field ω)[[0]]) y = 0 := EquivLike.injective e <| by
      rw [e.map_ncoeff, ← hα, map_zero, FormalVertexAxioms.selfModule_field,
        hω.ncoeff_zero_eq_translation, map_smul, A.translation_vacuum, smul_zero]
    have hLneg_s₀ : ((E.field ω)[[0]]) s₀ = 0 := by
      change ((E.field ω)[[0]]) (s A.vacuum) = 0
      rw [← s.map_ncoeff]
      simp [hω.ncoeff_zero_eq_translation, A.translation_vacuum]
    have hLneg_v₁b : ((E.field ω)[[0]]) v₁b = 0 := by
      have hcoe := FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply
        (memLift hgr hcft hQ hQK).isSubmodule_ker ω 0 y
      have hval : (((Kb_mod.field ω)[[0]]) y :
          FormalVertexAxioms.InducedModule hgr R ⧸ Q) = 0 := congrArg Subtype.val hLneg_y
      rw [hcoe] at hval
      change ((E.field ω)[[0]]) (s₀ - v₁b) = 0 at hval
      rw [map_sub, hLneg_s₀, zero_sub, neg_eq_zero] at hval
      exact hval
    rw [show v₁b = Submodule.Quotient.mk v₁ from rfl, hQ.ncoeff_quotient_field_mk] at hLneg_v₁b
    exact huQ ((Submodule.Quotient.mk_eq_zero Q).mp hLneg_v₁b)
  exact ⟨FormalVertexAxioms.InducedModule hgr R ⧸ Q, inferInstance, inferInstance, E, ψb,
    hψb_surj, isIndecomposable_of_nonSplit_extension hHol'.1 hψb_surj e hns, ⟨e⟩, hns⟩

/-- **Proposition 3 (`\label{nonsplitextension}`, Case 1: $u \in V \cdot J(A(V))$)** : if
`A` is a simple grading-restricted CFT-type holomorphic complex VOA with nonzero Jacobson radical
`Ring.jacobson (ZhuAlgebra hgr) ≠ ⊥` and `u = L(-1)(1 ⊗ 1)` lies in the generated submodule `W₁`
of `J(A(V))`, then `A` admits an indecomposable non-split self-extension. -/
theorem nonSplit_extension_case_mem {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ} {weight : ℤ → Submodule ℂ V}
    (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hHol : VertexAlgebra.IsHolomorphic A weight)
    (hJne : Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) ≠ ⊥)
    (huW₁ : (((FormalVertexAxioms.inducedModule hgr
        (VertexAlgebra.ZhuAlgebra hgr)).field ω)[[0]])
      (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) 1) ∈
      VertexAlgebra.generatedSubmodule
        (FormalVertexAxioms.inducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
        (FormalVertexAxioms.inducedModuleTopIncl hgr (VertexAlgebra.ZhuAlgebra hgr) ''
          (Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) :
            Set (VertexAlgebra.ZhuAlgebra hgr)))) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module ℂ M) (W : FormalVertexModule A M)
      (ψ : FormalVertexModuleHom W (selfModule A)),
      Function.Surjective ψ ∧ IsIndecomposable W ∧
        Nonempty (FormalVertexModuleEquiv ψ.isSubmodule_ker.submodule (selfModule A)) ∧
        ¬ ∃ s : FormalVertexModuleHom (selfModule A) W,
          ψ.comp s = FormalVertexModuleHom.id (selfModule A) := by
  have hJeq := ker_zhuVacuumEval_eq_jacobson_of_isHolomorphic hω hgr hcft hHol
  let R := VertexAlgebra.ZhuAlgebra hgr
  let M := FormalVertexAxioms.inducedModule hgr R
  let J := Ring.jacobson R
  let ψ := vacuumEvalLift hgr hcft
  let K : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R) := LinearMap.ker ψ.toLinearMap
  have hKsub : M.IsSubmodule K := ψ.isSubmodule_ker
  let W₁ : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R) :=
    VertexAlgebra.generatedSubmodule M
      (FormalVertexAxioms.inducedModuleTopIncl hgr R '' (J : Set R))
  let v₁ := FormalVertexAxioms.inducedModuleTopIncl hgr R (1 : R)
  let u := ((M.field ω)[[0]]) v₁
  have hW₁_le_K : W₁ ≤ K := (VertexAlgebra.generatedSubmodule_le_iff hKsub).mpr <| by
    rintro _ ⟨r, hr, rfl⟩
    exact (inducedModuleTopIncl_mem_ker_vacuumEvalLift_iff hgr hcft r).mpr (hJeq ▸ hr)
  have hW₁_eq_K : W₁ = K := case_mem_W₁_eq_ker hω hgr hcft hJeq huW₁
  have hW_eq_K : ∀ W : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R),
      M.IsSubmodule W → W ≤ K → u ∈ W → W = K := by
    intro W hW hWK huW
    refine le_antisymm hWK ?_
    rw [← hW₁_eq_K]
    refine (VertexAlgebra.generatedSubmodule_le_iff hW).mpr fun _ ⟨r, hr, hrx⟩ ↦ ?_
    rw [← hrx]
    exact generatedJacobson_le_of_mem hω hgr hcft hJeq hW huW r hr
  have hK_eq_u : K = VertexAlgebra.generatedSubmodule M {u} := by
    have huK : u ∈ K := extensionVector_induced_mem_ker hgr hcft
    exact (hW_eq_K (VertexAlgebra.generatedSubmodule M {u})
      (VertexAlgebra.isSubmodule_generatedSubmodule M {u})
      ((VertexAlgebra.generatedSubmodule_le_iff hKsub).mpr (Set.singleton_subset_iff.mpr huK))
      (VertexAlgebra.subset_generatedSubmodule M {u} rfl)).symm
  let Φ := conformalEndoLift hgr
  let ℱ : Set (Submodule ℂ (FormalVertexAxioms.InducedModule hgr R)) :=
    { Q | M.IsSubmodule Q ∧ Q ≤ K ∧ (∀ x ∈ Q, Φ x ∈ Q) ∧ u ∉ Q }
  have hu_ne : u ≠ 0 := extensionVector_induced_ne_zero hω hgr hcft hJeq hJne
  have hbot_mem : (⊥ : Submodule ℂ (FormalVertexAxioms.InducedModule hgr R)) ∈ ℱ :=
    ⟨M.isSubmodule_bot, bot_le, fun _ hx ↦ by
      rw [Submodule.mem_bot] at hx; simp [hx], fun hu0 ↦ hu_ne ((Submodule.mem_bot ℂ).mp hu0)⟩
  obtain ⟨Q, _, hQmax⟩ := zorn_le_nonempty₀ ℱ (fun C hCℱ hchain _ hCne ↦ by
    refine ⟨sSup C, ⟨isSubmodule_sSup fun U hU ↦ (hCℱ hU).1,
      sSup_le fun U hU ↦ (hCℱ hU).2.1, fun x hx ↦ ?_, fun huSup ↦ ?_⟩,
      fun U hU ↦ le_sSup hU⟩
    · obtain ⟨U, hUC, hxU⟩ := (mem_sSup_of_nonempty_chain hchain ⟨_, hCne⟩).mp hx
      exact le_sSup hUC ((hCℱ hUC).2.2.1 x hxU)
    · obtain ⟨U, hUC, huU⟩ := (mem_sSup_of_nonempty_chain hchain ⟨_, hCne⟩).mp huSup
      exact (hCℱ hUC).2.2.2 huU) ⊥ hbot_mem
  obtain ⟨hQ, hQK, hQΦ, huQ⟩ := hQmax.prop
  obtain ⟨hKb_irr, c₀, hc₀⟩ := case_mem_Kb_irr_and_scalar hω hgr hcft hJeq hW₁_le_K hW_eq_K
    hK_eq_u hQ hQK hQΦ huQ fun Q' h₁ h₂ h₃ h₄ hle ↦ (hQmax.eq_of_le ⟨h₁, h₂, h₃, h₄⟩ hle).symm
  exact case_mem_maximal_quotient hω hgr hcft hHol hJeq hW₁_le_K hQ hQK huQ hKb_irr c₀ hc₀

end PropositionThreeCaseMem

end Papers.arxiv_2303_12268
