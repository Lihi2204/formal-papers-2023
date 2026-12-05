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

public import PaperLib.Algebra.Vertex.LocalSystem
public import PaperLib.Algebra.Vertex.Zhu.Basic
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Jacobson Radical Lemmas, Vacuum Character, and Semisimple Zhu-Algebra Rationality

Formalizes the Jacobson radical lemmas and the core rationality argument from Masahiko Miyamoto,
*"Rationality of holomorphic vertex operator algebras"* (`arXiv:2303.12268`, DOI
`10.1016/j.jalgebra.2024.06.036`):

1. **Jacobson radical units, top-level $A(V)$-submodule, Lemma 1, and Lemma 3**:
   For any unital ring $R$ and $\alpha \in J(R)$, $1 - \alpha$ is a unit. For any
   $\mathbb{N}$-gradable $V$-module $W = \bigoplus_{n=0}^{\infty} W_{(n)}$, the top level
   $W_{(0)}$ is an $A(V)$-submodule of $\Omega(W)$ satisfying $J(A(V)) \cdot A(V) a \neq A(V) a$
   for all $0 \neq a \in W_{(0)}$ (Lemma 1). For any left ideal $T \le J(R)$ whose quotient image
   $J(R)/T$ is complemented in $R/T$, $T = J(R)$ (Lemma 3).
2. **Singular subspace of a simple CFT-type VOA and vacuum character `zhuVacuumEval`**:
   For a grading-restricted CFT-type VOA $V$, the zero-mode action on $V_0 = K \lvert 0 \rangle$
   defines a surjective $K$-algebra homomorphism `zhuVacuumEval : ZhuAlgebra hgr →ₐ[K] K` whose
   kernel is a maximal left ideal containing `Ring.jacobson (ZhuAlgebra hgr)`; when $V$ is simple,
   $\Omega(V) = V_0$.
3. **Core of Lemma 2**:
   Whenever `RingHom.ker (zhuVacuumEval hgr hcft).toRingHom = ⊥` (in particular whenever
   `ZhuAlgebra hgr` is semisimple and `ker zhuVacuumEval ≤ Ring.jacobson (ZhuAlgebra hgr)`),
   every singular vector of any $V$-module is vacuum-like, the submodule $V \cdot \Omega(W)$ is a
   direct sum of copies of $V$, and by strong induction on the $\mathbb{N}$-grading using
   $L(0)$-eigenspace splitting, $W = V \cdot \Omega(W)$ for every $\mathbb{N}$-gradable $V$-module
   $W$ in any universe $v$. Hence $W$ is a direct sum of copies of $V$, completely reducible, and
   $V$ is rational in every universe $v$.

## Main declarations

- `isUnit_one_sub_of_mem_jacobson`, `grad_zero_le_singularSubmodule`,
  `moduleZeroMode_mem_grad_zero`, `topLevelSubmodule`, `not_exists_mem_jacobson_smul_eq`,
  `not_exists_mem_jacobson_smul_eq_topLevel`, `jacobson_smul_ne_span_singleton`,
  `eq_jacobson_of_isCompl_quotient`: Jacobson radical units, top-level $A(V)$-submodule, Lemma 1,
  and Lemma 3.
- `singularSubmodule_selfModule_eq_weight_zero`, `zhuVacuumEval`, `zhuVacuumEval_zhuMk_vacuum`,
  `zhuVacuumEval_zhuMk_of_pos`, `zhuVacuumEval_surjective`, `ker_zhuVacuumEval_isMaximal`,
  `jacobson_le_ker_zhuVacuumEval`, `ker_zhuVacuumEval_eq_bot_of_isSemisimpleRing`: singular
  subspace of $V$ and vacuum character $A(V) \to_K K$.
- `isVacuumLike_of_mem_singularSubmodule`, `singularSubmodule_isGradedSubmodule`,
  `generatedSubmodule_singularSubmodule_isDirectSumOfCopies`,
  `generatedSubmodule_singularSubmodule_eq_top`, `isDirectSumOfCopies_of_ker_zhuVacuumEval_eq_bot`,
  `isCompletelyReducible_of_ker_zhuVacuumEval_eq_bot`, `isRationalIn_of_ker_zhuVacuumEval_eq_bot`,
  `isDirectSumOfCopies_of_isSemisimpleRing`, `isRationalIn_of_isSemisimpleRing`: core of Lemma 2.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.12268`):
- Section 2, Jacobson radical & Lemma 1 (lines 198–210): `isUnit_one_sub_of_mem_jacobson`,
  `grad_zero_le_singularSubmodule`, `topLevelSubmodule`,
  `not_exists_mem_jacobson_smul_eq_topLevel`, `jacobson_smul_ne_span_singleton`.
- Section 3, Core of Lemma 2 (lines 379–410): `singularSubmodule_selfModule_eq_weight_zero`,
  `zhuVacuumEval`, `isVacuumLike_of_mem_singularSubmodule`, `singularSubmodule_isGradedSubmodule`,
  `generatedSubmodule_singularSubmodule_isDirectSumOfCopies`,
  `generatedSubmodule_singularSubmodule_eq_top`, `isDirectSumOfCopies_of_ker_zhuVacuumEval_eq_bot`,
  `isCompletelyReducible_of_ker_zhuVacuumEval_eq_bot`, `isRationalIn_of_ker_zhuVacuumEval_eq_bot`,
  `isRationalIn_of_isSemisimpleRing`.
- Section 3, Lemma 3 (lines 415–425): `eq_jacobson_of_isCompl_quotient`.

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

/-! ### 1. Jacobson Radical Units, Top-Level $A(V)$-Submodule, Lemma 1, and Lemma 3 -/

section JacobsonBasic

/-- For any unital ring `R` and any element `α` in the Jacobson radical `Ring.jacobson R`,
`1 - α` is a two-sided unit of `R`. -/
theorem isUnit_one_sub_of_mem_jacobson {R : Type*} [Ring R] {α : R}
    (hα : α ∈ Ring.jacobson R) : IsUnit (1 - α) := by
  simpa [sub_eq_add_neg] using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hα) (-1)

/-- No nonzero element `a` of a left module over a unital ring `R` is fixed by any element of
`Ring.jacobson R`. -/
theorem not_exists_mem_jacobson_smul_eq {R N : Type*} [Ring R] [AddCommGroup N] [Module R N]
    {a : N} (ha : a ≠ 0) : ¬ ∃ α ∈ Ring.jacobson R, α • a = a := by
  rintro ⟨α, hα, hfix⟩
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_mem_jacobson hα
  have hzero : (1 - α) • a = 0 := by rw [sub_smul, one_smul, hfix, sub_self]
  exact ha <| by
    calc a = (u⁻¹ : Rˣ) • ((u : Rˣ) • a) := by rw [inv_smul_smul]
      _ = (u⁻¹ : Rˣ) • ((1 - α) • a) := congrArg ((u⁻¹ : Rˣ) • ·) (by rw [Units.smul_def, hu])
      _ = 0 := by rw [hzero, smul_zero]

/-- **Lemma 3** (`main.tex` lines 415–425, proved in full generality for any unital ring `R`):
if `T ≤ Ring.jacobson R` is a left ideal of `R` such that the image of `Ring.jacobson R` in
`R ⧸ T` has a left-submodule complement, then `T = Ring.jacobson R`. -/
theorem eq_jacobson_of_isCompl_quotient {R : Type*} [Ring R] {T : Ideal R}
    (hT : T ≤ Ring.jacobson R)
    (hcompl : ∃ M' : Submodule R (R ⧸ T), IsCompl M' (Submodule.map T.mkQ (Ring.jacobson R))) :
    T = Ring.jacobson R := by
  obtain ⟨M', hC⟩ := hcompl
  let M : Ideal R := M'.comap T.mkQ
  have h1_mem : T.mkQ (1 : R) ∈ M' ⊔ Submodule.map T.mkQ (Ring.jacobson R) := by
    rw [hC.sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, hsum⟩ := Submodule.mem_sup.mp h1_mem
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hz
  have hm_mem : 1 - p ∈ M := by
    change T.mkQ (1 - p) ∈ M'; rw [map_sub, ← hsum, add_sub_cancel_right]; exact hy
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_mem_jacobson hp
  have h1M : (1 : R) ∈ M := by
    have hmul : (u⁻¹ : Rˣ).1 • (1 - p) ∈ M := M.smul_mem (u⁻¹ : Rˣ).1 hm_mem
    rwa [smul_eq_mul, ← hu, Units.inv_mul] at hmul
  have hM'_top : M' = ⊤ := eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective T q
    have hmul : r • (1 : R) ∈ M := M.smul_mem r h1M
    rwa [smul_eq_mul, mul_one] at hmul
  have hmap_bot : Submodule.map T.mkQ (Ring.jacobson R) = ⊥ := by
    have hinf := hC.inf_eq_bot; rwa [hM'_top, top_inf_eq] at hinf
  refine le_antisymm hT fun x hx ↦ (Submodule.Quotient.mk_eq_zero T).mp ?_
  exact (Submodule.mem_bot R).mp (hmap_bot ▸ Submodule.mem_map_of_mem hx)

end JacobsonBasic

section TopLevelModule

variable {K V M : Type*} [Field K] [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V}
  {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
  [AddCommGroup M] [Module K M] {W : FormalVertexModule A M} {grad : ℕ → Submodule K M}

/-- The top level `grad 0` of any `ℕ`-gradable vertex module `W` lies inside its singular subspace
`W.singularSubmodule weight`. -/
theorem grad_zero_le_singularSubmodule (hgrad : VertexAlgebra.IsNatGradable W weight grad) :
    grad 0 ≤ VertexAlgebra.singularSubmodule W weight := fun _ hw ↦
  VertexAlgebra.mem_singularSubmodule_iff.mpr fun _ _ hv m _ ↦
    (hgrad.ncoeff_mem hv hw m).1 (by omega)

/-- For any grading-restricted vertex algebra `A` and any `ℕ`-gradable module `W`, every zero-mode
operator `W.moduleZeroMode hgr v` preserves the top level `grad 0`. -/
theorem moduleZeroMode_mem_grad_zero (hgr : A.IsGradingRestricted L0 weight)
    (hgrad : VertexAlgebra.IsNatGradable W weight grad) (v : V) {x : M} (hx : x ∈ grad 0) :
    VertexAlgebra.moduleZeroMode W hgr v x ∈ grad 0 := by
  have hvtop : v ∈ ⨆ k : ℤ, weight k := by rw [hgr.isInternal.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction (p := weight)
    (motive := fun a ↦ VertexAlgebra.moduleZeroMode W hgr a x ∈ grad 0) hvtop (fun k a ha ↦ ?_)
      (by simp)
    (fun _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply]; exact (grad 0).add_mem h₁ h₂)
  rw [VertexAlgebra.moduleZeroMode_of_mem_weight W hgr ha]
  exact (hgrad.ncoeff_mem ha hx (k - 1)).2 0 (by omega)

/-- The top level `grad 0` of an `ℕ`-gradable module `W`, viewed as a `ZhuAlgebra hgr`-submodule
of `W.singularSubmodule weight`. -/
def topLevelSubmodule [CharZero K] (hgr : A.IsGradingRestricted L0 weight)
    (hgrad : VertexAlgebra.IsNatGradable W weight grad) :
    Submodule (VertexAlgebra.ZhuAlgebra hgr) (VertexAlgebra.singularSubmodule W weight) where
  carrier := { w : VertexAlgebra.singularSubmodule W weight | (w : M) ∈ grad 0 }
  add_mem' {x y} hx hy := (grad 0).add_mem hx hy
  zero_mem' := (grad 0).zero_mem
  smul_mem' r x hx := by
    obtain ⟨v, rfl⟩ := VertexAlgebra.zhuMk_surjective hgr r
    change ((VertexAlgebra.zhuMk hgr v • x : VertexAlgebra.singularSubmodule W weight) : M) ∈ grad 0
    rw [VertexAlgebra.zhuMk_smul_singularSubmodule W hgr]
    exact moduleZeroMode_mem_grad_zero hgr hgrad v hx

/-- Definitional carrier of `topLevelSubmodule`. -/
lemma topLevelSubmodule_def [CharZero K] (hgr : A.IsGradingRestricted L0 weight)
    (hgrad : VertexAlgebra.IsNatGradable W weight grad) :
    (topLevelSubmodule hgr hgrad : Set (VertexAlgebra.singularSubmodule W weight)) =
      { w : VertexAlgebra.singularSubmodule W weight | (w : M) ∈ grad 0 } := by rfl

/-- Membership characterization for `topLevelSubmodule`: `w ∈ topLevelSubmodule hgr hgrad` iff
`(w : M) ∈ grad 0`. -/
@[simp, grind =] theorem mem_topLevelSubmodule_iff [CharZero K]
    (hgr : A.IsGradingRestricted L0 weight) (hgrad : VertexAlgebra.IsNatGradable W weight grad)
    {w : VertexAlgebra.singularSubmodule W weight} :
    w ∈ topLevelSubmodule hgr hgrad ↔ (w : M) ∈ grad 0 := Iff.rfl

/-- Evaluation of the `ZhuAlgebra hgr` action of `zhuMk hgr v` on `topLevelSubmodule hgr hgrad`. -/
theorem zhuMk_smul_topLevelSubmodule [CharZero K]
    (hgr : A.IsGradingRestricted L0 weight) (hgrad : VertexAlgebra.IsNatGradable W weight grad)
    (v : V) (a : topLevelSubmodule hgr hgrad) :
    (((VertexAlgebra.zhuMk hgr v • a : topLevelSubmodule hgr hgrad) :
        VertexAlgebra.singularSubmodule W weight) : M) =
          VertexAlgebra.moduleZeroMode W hgr v a.1.1 :=
  VertexAlgebra.zhuMk_smul_singularSubmodule W hgr v a.1

/-- Element-level form of **Lemma 1** (`main.tex` lines 204–210): no nonzero vector in the top
level `topLevelSubmodule hgr hgrad` is fixed by any element of `Ring.jacobson (ZhuAlgebra hgr)`. -/
theorem not_exists_mem_jacobson_smul_eq_topLevel [CharZero K]
    (hgr : A.IsGradingRestricted L0 weight) (hgrad : VertexAlgebra.IsNatGradable W weight grad)
    {a : topLevelSubmodule hgr hgrad} (ha : a ≠ 0) :
    ¬ ∃ α ∈ Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr), α • a = a :=
  not_exists_mem_jacobson_smul_eq ha

/-- **Lemma 1** (`main.tex` lines 204–210): for any `ℕ`-gradable vertex module `W` and any nonzero
element `a` in its top level `topLevelSubmodule hgr hgrad`,
`J(A(V)) • (A(V) • a) ≠ A(V) • a`. -/
theorem jacobson_smul_ne_span_singleton [CharZero K]
    (hgr : A.IsGradingRestricted L0 weight) (hgrad : VertexAlgebra.IsNatGradable W weight grad)
    {a : topLevelSubmodule hgr hgrad} (ha : a ≠ 0) :
    Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) •
        Submodule.span (VertexAlgebra.ZhuAlgebra hgr) {a} ≠
      Submodule.span (VertexAlgebra.ZhuAlgebra hgr) {a} := by
  intro heq
  let R := VertexAlgebra.ZhuAlgebra hgr
  let S : Submodule R (topLevelSubmodule hgr hgrad) :=
    Submodule.map (LinearMap.toSpanSingleton R (topLevelSubmodule hgr hgrad) a) (Ring.jacobson R)
  have hle : Ring.jacobson R • Submodule.span R {a} ≤ S := by
    rw [Submodule.smul_le]; intro r hr y hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_map.mpr
      ⟨r * s, Ideal.mul_mem_right s (Ring.jacobson R) hr, by simp [mul_smul]⟩
  obtain ⟨α, hα, hfix⟩ := Submodule.mem_map.mp (hle (heq.symm ▸ Submodule.subset_span rfl))
  exact not_exists_mem_jacobson_smul_eq_topLevel hgr hgrad ha ⟨α, hα, hfix⟩

end TopLevelModule

/-! ### 2. Singular Subspace of a Simple CFT-Type VOA and Vacuum Character `zhuVacuumEval` -/

section SingularAndVacuumEval

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}

/-- For a simple grading-restricted CFT-type formal vertex algebra `A`, the singular subspace of
its adjoint module `A.selfModule` equals the vacuum space `weight 0`. -/
theorem singularSubmodule_selfModule_eq_weight_zero
    (hgr : A.IsGradingRestricted L0 weight) (hcft : VertexAlgebra.IsCftType A weight)
    (hIrr : (selfModule A).IsIrreducible) :
    VertexAlgebra.singularSubmodule (selfModule A) weight = weight 0 := by
  have hvac_ne := (VertexAlgebra.isCftType_iff.mp hcft).1
  have hnat := hcft.selfModule_isNatGradable hgr
  refine le_antisymm ?_ (grad_zero_le_singularSubmodule hnat)
  have hL0_inv : ∀ w ∈ VertexAlgebra.singularSubmodule (selfModule A) weight,
      L0 w ∈ VertexAlgebra.singularSubmodule (selfModule A) weight := by
    intro w hw; rw [VertexAlgebra.mem_singularSubmodule_iff] at hw ⊢
    intro k v hv m hm
    rw [FormalVertexAxioms.selfModule_field]
    have hcomm := hgr.commutator_L0_ncoeff m hv w
    have h0 : ((A.field v)[[m]]) w = 0 := by
      simpa [FormalVertexAxioms.selfModule_field] using hw k hv m hm
    rw [h0, map_zero, smul_zero, zero_sub, neg_eq_zero] at hcomm
    exact hcomm
  have hOm_gr := hnat.isGradedSubmodule_of_eigenspace L0 0
    (fun n {u} hu ↦ by simpa using hgr.eigenspace (n : ℤ) hu) hL0_inv
  rw [Submodule.isGradedSubmodule_def] at hOm_gr
  refine hOm_gr.trans (iSup_le fun n ↦ ?_)
  cases n with
  | zero => exact inf_le_right
  | succ n =>
    intro w hw
    have hw_zero : w = 0 := by
      let U := VertexAlgebra.generatedSubmodule (selfModule A) ({w} : Set V)
      let T : Submodule K V := ⨆ (r : ℕ) (_ : n + 1 ≤ r), weight (r : ℤ)
      have hUT : U ≤ T := by
        rw [show U = VertexAlgebra.generatedSubmodule (selfModule A) {w} from rfl,
          VertexAlgebra.generatedSubmodule_eq_span_ncoeff (selfModule A), Submodule.span_le]
        rintro _ ⟨v, m, s, hs, rfl⟩
        have hsw : s = w := Set.mem_singleton_iff.mp hs
        rw [hsw]
        have hvtop : v ∈ ⨆ l : ℤ, weight l := by rw [hgr.isInternal.submodule_iSup_eq_top]; trivial
        refine Submodule.iSup_induction (p := weight)
          (motive := fun a ↦ (((selfModule A).field a)[[m]]) w ∈ T) hvtop
          (fun l a ha ↦ ?_) (by simp)
          (fun _ _ h₁ h₂ ↦ by
            simp only [map_add, Pi.add_apply, LinearMap.add_apply]; exact T.add_mem h₁ h₂)
        by_cases hlm : l ≤ m
        · rw [VertexAlgebra.mem_singularSubmodule_iff.mp hw.1 l ha m hlm]; exact T.zero_mem
        · set r : ℕ := (l + ((n + 1 : ℕ) : ℤ) - m - 1).toNat
          have hmem : ((A.field a)[[m]]) w ∈ weight (r : ℤ) := by
            rw [show (r : ℤ) = l + ((n + 1 : ℕ) : ℤ) - m - 1 by omega]
            exact hgr.ncoeff_mem m ha hw.2
          exact Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem (by omega)
            (by simpa [FormalVertexAxioms.selfModule_field] using hmem))
      have hU_ne_top : U ≠ ⊤ := fun htop ↦ by
        have hT_le : T ≤ ⨆ (z : ℤ) (_ : z ≠ 0), weight z :=
          iSup₂_le fun r hr ↦ le_iSup₂ (f := fun z (_ : z ≠ 0) ↦ weight z) (r : ℤ) (by omega)
        exact hvac_ne (Submodule.disjoint_def.mp
          (iSupIndep_def.mp hgr.isInternal.submodule_iSupIndep 0) A.vacuum hgr.vacuum_mem
          (hT_le (hUT (htop.symm ▸ Submodule.mem_top))))
      have hU_bot : U = ⊥ :=
        (hIrr.eq_bot_or_eq_top
          (VertexAlgebra.isSubmodule_generatedSubmodule (selfModule A) {w})).resolve_right
          hU_ne_top
      exact (Submodule.mem_bot K).mp
        (hU_bot ▸ VertexAlgebra.subset_generatedSubmodule (selfModule A) {w} rfl)
    rw [hw_zero]; exact (weight 0).zero_mem

private lemma vacuum_mem_singularSubmodule_selfModule (hgr : A.IsGradingRestricted L0 weight)
    (hcft : VertexAlgebra.IsCftType A weight)
      : A.vacuum ∈ VertexAlgebra.singularSubmodule (selfModule A) weight :=
  grad_zero_le_singularSubmodule (hcft.selfModule_isNatGradable hgr) hgr.vacuum_mem

private lemma exists_zhuActionHom_vacuum_eq_smul (hgr : A.IsGradingRestricted L0 weight)
    (hcft : VertexAlgebra.IsCftType A weight) (x : VertexAlgebra.ZhuAlgebra hgr) :
    ∃ r : K, ((VertexAlgebra.zhuActionHom (selfModule A) hgr x
      ⟨A.vacuum, vacuum_mem_singularSubmodule_selfModule hgr hcft⟩ :
        VertexAlgebra.singularSubmodule (selfModule A) weight) : V) = r • A.vacuum := by
  obtain ⟨a, rfl⟩ := VertexAlgebra.zhuMk_surjective hgr x
  have hwt0 : ((VertexAlgebra.zhuActionHom (selfModule A) hgr (VertexAlgebra.zhuMk hgr a)
      ⟨A.vacuum, vacuum_mem_singularSubmodule_selfModule hgr hcft⟩ :
        VertexAlgebra.singularSubmodule (selfModule A) weight) : V) ∈ weight 0 := by
    rw [VertexAlgebra.zhuActionHom_zhuMk_apply (selfModule A)]
    exact moduleZeroMode_mem_grad_zero hgr (hcft.selfModule_isNatGradable hgr) a hgr.vacuum_mem
  rw [(VertexAlgebra.isCftType_iff.mp hcft).2.2, Submodule.mem_span_singleton] at hwt0
  obtain ⟨r, hr⟩ := hwt0; exact ⟨r, hr.symm⟩

omit [CharZero K] in
private lemma smul_vacuum_injective (hcft : VertexAlgebra.IsCftType A weight) {r s : K}
    (h : r • A.vacuum = s • A.vacuum) : r = s := by
  have hsub : (r - s) • A.vacuum = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp
    ((smul_eq_zero.mp hsub).resolve_right (VertexAlgebra.isCftType_iff.mp hcft).1)

/-- The canonical vacuum character `zhuVacuumEval hgr hcft : ZhuAlgebra hgr →ₐ[K] K` of a
grading-restricted CFT-type formal vertex algebra `A`, sending `x : ZhuAlgebra hgr` to the unique
scalar `r : K` with `x • |0⟩ = r • |0⟩` in `weight 0 = K • |0⟩`. -/
def zhuVacuumEval (hgr : A.IsGradingRestricted L0 weight) (hcft : VertexAlgebra.IsCftType A weight)
    :
    VertexAlgebra.ZhuAlgebra hgr →ₐ[K] K :=
  let vac : VertexAlgebra.singularSubmodule (selfModule A) weight :=
    ⟨A.vacuum, vacuum_mem_singularSubmodule_selfModule hgr hcft⟩
  let f : VertexAlgebra.ZhuAlgebra hgr → K :=
    fun x ↦ (exists_zhuActionHom_vacuum_eq_smul hgr hcft x).choose
  have hf : ∀ x : VertexAlgebra.ZhuAlgebra hgr,
      ((VertexAlgebra.zhuActionHom (selfModule A) hgr x vac :
        VertexAlgebra.singularSubmodule (selfModule A) weight) : V) =
        f x • A.vacuum :=
    fun x ↦ (exists_zhuActionHom_vacuum_eq_smul hgr hcft x).choose_spec
  { toFun := f
    map_one' := smul_vacuum_injective hcft (by rw [← hf 1, map_one, one_apply_eq_self, one_smul])
    map_mul' := fun x y ↦ smul_vacuum_injective hcft (by
      have hy : VertexAlgebra.zhuActionHom (selfModule A) hgr y vac = f y • vac :=
        Subtype.ext (hf y)
      rw [← hf (x * y), map_mul, mul_apply_eq_comp, hy, map_smul, Submodule.coe_smul, hf x,
        smul_smul, mul_comm])
    map_zero' := smul_vacuum_injective hcft (by
      rw [← hf 0, map_zero, LinearMap.zero_apply, Submodule.coe_zero, zero_smul])
    map_add' := fun x y ↦ smul_vacuum_injective hcft (by
      rw [← hf (x + y), map_add, LinearMap.add_apply, Submodule.coe_add, hf x, hf y, add_smul])
    commutes' := fun r ↦ smul_vacuum_injective hcft (by
      rw [← hf (algebraMap K _ r), Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
        map_one, one_apply_eq_self, Submodule.coe_smul]; simp [vac]) }

/-- Defining action equation for `zhuVacuumEval`: on the vacuum vector `A.vacuum`, the zero mode
`A.selfModule.moduleZeroMode hgr a` acts as scalar multiplication by
`zhuVacuumEval hgr hcft (zhuMk hgr a)`. -/
theorem moduleZeroMode_vacuum_eq_zhuVacuumEval_smul (hgr : A.IsGradingRestricted L0 weight)
    (hcft : VertexAlgebra.IsCftType A weight) (a : V) :
    VertexAlgebra.moduleZeroMode (selfModule A) hgr a A.vacuum =
      zhuVacuumEval hgr hcft (VertexAlgebra.zhuMk hgr a) • A.vacuum := by
  rw [← VertexAlgebra.zhuActionHom_zhuMk_apply (selfModule A) hgr a
    ⟨A.vacuum, vacuum_mem_singularSubmodule_selfModule hgr hcft⟩]
  exact (exists_zhuActionHom_vacuum_eq_smul hgr hcft (VertexAlgebra.zhuMk hgr a)).choose_spec

/-- `zhuVacuumEval` maps the class `[|0⟩]` of the vacuum vector to `1`. -/
theorem zhuVacuumEval_zhuMk_vacuum (hgr : A.IsGradingRestricted L0 weight)
    (hcft : VertexAlgebra.IsCftType A weight) :
    zhuVacuumEval hgr hcft (VertexAlgebra.zhuMk hgr A.vacuum) = 1 := by
  rw [VertexAlgebra.zhuMk_vacuum, map_one]

/-- `zhuVacuumEval` vanishes on the class `[a]` of every positively weighted state `a ∈ weight k`
(`k > 0`). -/
theorem zhuVacuumEval_zhuMk_of_pos (hgr : A.IsGradingRestricted L0 weight)
    (hcft : VertexAlgebra.IsCftType A weight) {k : ℤ} (hk : 0 < k) {a : V} (ha : a ∈ weight k) :
    zhuVacuumEval hgr hcft (VertexAlgebra.zhuMk hgr a) = 0 :=
  smul_vacuum_injective hcft <| by
    rw [← moduleZeroMode_vacuum_eq_zhuVacuumEval_smul hgr hcft a,
      VertexAlgebra.moduleZeroMode_of_mem_weight (selfModule A) hgr ha,
        FormalVertexAxioms.selfModule_field,
      A.ncoeff_field_apply_vacuum_of_nonneg a (k - 1) (by omega), zero_smul]

/-- The vacuum character `zhuVacuumEval hgr hcft` is surjective onto `K`. -/
theorem zhuVacuumEval_surjective (hgr : A.IsGradingRestricted L0 weight)
    (hcft : VertexAlgebra.IsCftType A weight) : Function.Surjective (zhuVacuumEval hgr hcft) :=
  fun r ↦ ⟨algebraMap K (VertexAlgebra.ZhuAlgebra hgr) r, (zhuVacuumEval hgr hcft).commutes r⟩

/-- The kernel of `zhuVacuumEval hgr hcft` is a maximal left ideal of `ZhuAlgebra hgr`. -/
theorem ker_zhuVacuumEval_isMaximal (hgr : A.IsGradingRestricted L0 weight)
    (hcft : VertexAlgebra.IsCftType A weight) :
    (RingHom.ker (zhuVacuumEval hgr hcft).toRingHom).IsMaximal := by
  rw [Ideal.isMaximal_def]
  refine ⟨fun htop ↦ ?_, fun J hlt ↦ eq_top_iff.mpr fun z _ ↦ ?_⟩
  · have h1 : (1 : VertexAlgebra.ZhuAlgebra hgr) ∈
        RingHom.ker (zhuVacuumEval hgr hcft).toRingHom := htop.symm ▸ Submodule.mem_top
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one] at h1
    exact one_ne_zero h1
  · obtain ⟨x, hxJ, hxK⟩ := IsConcreteLE.exists_of_lt hlt
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hxK
    let r : K := zhuVacuumEval hgr hcft x
    let y : VertexAlgebra.ZhuAlgebra hgr :=
      algebraMap K (VertexAlgebra.ZhuAlgebra hgr) r⁻¹ * x
    have h1y_ker : 1 - y ∈ RingHom.ker (zhuVacuumEval hgr hcft).toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_one, map_mul,
        AlgHom.commutes]
      simp [r, inv_mul_cancel₀ hxK]
    have hyJ : y ∈ J := J.mul_mem_left _ hxJ
    have h1J : (1 : VertexAlgebra.ZhuAlgebra hgr) ∈ J := by
      have hadd := J.add_mem (hlt.le h1y_ker) hyJ
      rwa [sub_add_cancel] at hadd
    simpa [mul_one] using J.mul_mem_left z h1J

/-- The Jacobson radical of `ZhuAlgebra hgr` is contained in the kernel of `zhuVacuumEval`. -/
theorem jacobson_le_ker_zhuVacuumEval (hgr : A.IsGradingRestricted L0 weight)
    (hcft : VertexAlgebra.IsCftType A weight) :
    Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr) ≤
      RingHom.ker (zhuVacuumEval hgr hcft).toRingHom := by
  rw [Ring.jacobson_eq_sInf_isMaximal]; exact sInf_le (ker_zhuVacuumEval_isMaximal hgr hcft)

/-- If `ZhuAlgebra hgr` is a semisimple ring and
`ker zhuVacuumEval ≤ Ring.jacobson (ZhuAlgebra hgr)`, then `ker zhuVacuumEval = ⊥`. -/
theorem ker_zhuVacuumEval_eq_bot_of_isSemisimpleRing (hgr : A.IsGradingRestricted L0 weight)
    (hcft : VertexAlgebra.IsCftType A weight) [IsSemisimpleRing (VertexAlgebra.ZhuAlgebra hgr)]
    (hJ : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom ≤
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr)) :
    RingHom.ker (zhuVacuumEval hgr hcft).toRingHom = ⊥ :=
  le_bot_iff.mp (hJ.trans (IsSemisimpleRing.jacobson_eq_bot _).le)

end SingularAndVacuumEval

/-! ### 3. Core of Lemma 2: Semisimplicity and Rationality when `ker zhuVacuumEval = ⊥` -/

section LemmaTwoCore

private lemma isSubmodule_iSup {ι : Sort*} {R V M : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M]
    {W : FormalVertexModule A M} {U : ι → Submodule R M} (hU : ∀ i, W.IsSubmodule (U i)) :
    W.IsSubmodule (⨆ i, U i) := by
  rw [FormalVertexModule.isSubmodule_iff]
  intro a _ hu n
  exact Submodule.iSup_induction (p := U) (motive := fun x ↦ ((W.field a)[[n]]) x ∈ ⨆ i, U i) hu
    (fun i _ hx ↦ Submodule.mem_iSup_of_mem i ((hU i).ncoeff_mem a hx n)) (by simp)
    (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)

private lemma sum_decompose_eq {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {grad : ℕ → Submodule K M} [DirectSum.Decomposition grad]
    [∀ i (u : grad i), Decidable (u ≠ 0)] (x : M) :
    x = ∑ i ∈ (DirectSum.decomposeLinearEquiv grad x).support,
      (DirectSum.decomposeLinearEquiv grad x i : M) := by
  classical
  have hcoe := (DirectSum.decomposeLinearEquiv grad).symm_apply_apply x
  rw [DirectSum.decomposeLinearEquiv_symm_apply] at hcoe
  change DirectSum.coeAddMonoidHom grad (DirectSum.decomposeLinearEquiv grad x) = x at hcoe
  conv_lhs => rw [← hcoe]
  rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
  unfold DFinsupp.sum
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

private lemma commutator_L0_ncoeff_module {K V M : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {ω : V} {c : K}
    {weight : ℤ → Submodule K V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    [AddCommGroup M] [Module K M] (W : FormalVertexModule A M)
    {k : ℤ} {v : V} (hv : v ∈ weight k) (r : ℤ) (x : M) :
    ((W.field ω)[[1]]) (((W.field v)[[r]]) x) - ((W.field v)[[r]]) (((W.field ω)[[1]]) x) =
      ((k - r - 1 : ℤ) : K) • ((W.field v)[[r]]) x := by
  have hcomm := LinearMap.congr_fun (W.lie_ncoeff_natCast ω v 1 r) x
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, Nat.cast_one,
    LinearMap.sum_apply, sum_range_succ, sum_range_one] at hcomm
  simp only [Nat.cast_zero, Nat.cast_one, Nat.choose_zero_right, Nat.choose_self, one_smul,
    sub_zero, add_sub_cancel_left, hω.ncoeff_zero_eq_translation, W.ncoeff_field_translation,
    LinearMap.smul_apply] at hcomm
  have hv1 : ((A.field ω)[[1]]) v = (k : K) • v := by
    simpa [FormalVertexAxioms.virasoroMode_apply] using hgr.eigenspace k hv
  rw [hv1, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply,
    ← Int.cast_smul_eq_zsmul K, ← add_smul] at hcomm
  rw [hcomm]; congr 1; push_cast; ring

private lemma zhuMk_eq_zero_of_pos_of_ker_eq_bot {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V}
    {weight : ℤ → Submodule K V} (hgr : A.IsGradingRestricted L0 weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hker : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom = ⊥) {k : ℤ} (hk : 0 < k) {a : V}
    (ha : a ∈ weight k) : VertexAlgebra.zhuMk hgr a = 0 := by
  have hmem : VertexAlgebra.zhuMk hgr a ∈ RingHom.ker (zhuVacuumEval hgr hcft).toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact zhuVacuumEval_zhuMk_of_pos hgr hcft hk ha
  rwa [hker, Submodule.mem_bot] at hmem

private lemma ncoeff_one_conformal_eq_zero_of_mem_singularSubmodule
    {K V M : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} {ω : V} {c : K} {weight : ℤ → Submodule K V}
    (hω : A.IsConformalVector ω c) (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hcft : VertexAlgebra.IsCftType A weight)
      (hker : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom = ⊥)
    [AddCommGroup M] [Module K M] {W : FormalVertexModule A M} {w : M}
    (hw : w ∈ VertexAlgebra.singularSubmodule W weight) : ((W.field ω)[[1]]) w = 0 := by
  have hω0 : VertexAlgebra.zhuMk hgr ω = 0 :=
    zhuMk_eq_zero_of_pos_of_ker_eq_bot hgr hcft hker (by omega)
      (VertexAlgebra.mem_weight_two_of_isConformalVector hω hgr)
  have hact := VertexAlgebra.zhuMk_conformal_smul_singularSubmodule W hω hgr ⟨w, hw⟩
  rw [hω0, zero_smul, Submodule.coe_zero] at hact
  exact hact.symm

/-- When `ker zhuVacuumEval = ⊥`, every singular vector `w ∈ W.singularSubmodule weight` of any
`A`-module `W` is vacuum-like (`((W.field ω)[[0]]) w = 0`). -/
theorem isVacuumLike_of_mem_singularSubmodule {K V M : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {ω : V} {c : K}
    {weight : ℤ → Submodule K V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hker : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom = ⊥)
    [AddCommGroup M] [Module K M] {W : FormalVertexModule A M} {w : M}
    (hw : w ∈ VertexAlgebra.singularSubmodule W weight) : VertexAlgebra.IsVacuumLike W ω w := by
  rw [VertexAlgebra.isVacuumLike_iff]
  have hL0w := ncoeff_one_conformal_eq_zero_of_mem_singularSubmodule hω hgr hcft hker hw
  have hneg_wt := (VertexAlgebra.isCftType_iff.mp hcft).2.1
  have hLneg_mem : ((W.field ω)[[0]]) w ∈ VertexAlgebra.singularSubmodule W weight := by
    rw [VertexAlgebra.mem_singularSubmodule_iff]
    intro k v hv m hm
    have h0 := W.ncoeff_zero_ncoeff_apply ω v w m
    rw [VertexAlgebra.mem_singularSubmodule_iff.mp hw k hv m hm, map_zero,
      hω.ncoeff_zero_eq_translation, W.ncoeff_field_translation, LinearMap.smul_apply] at h0
    have hrel : ((W.field v)[[m]]) (((W.field ω)[[0]]) w) = m • ((W.field v)[[m - 1]]) w := by
      have hsub := eq_sub_of_add_eq' h0.symm; rwa [zero_sub, neg_smul, neg_neg] at hsub
    rw [hrel]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · rw [hneg_wt k hk, Submodule.mem_bot] at hv; subst hv; simp
    · rcases eq_or_lt_of_le hm with rfl | hpos
      · simp
      · rw [VertexAlgebra.mem_singularSubmodule_iff.mp hw 0 hv (m - 1) (by omega), smul_zero]
    · rcases eq_or_lt_of_le hm with rfl | hlt
      · have hv0 := zhuMk_eq_zero_of_pos_of_ker_eq_bot hgr hcft hker hk hv
        have hact := VertexAlgebra.zhuMk_smul_singularSubmodule W hgr v ⟨w, hw⟩
        rw [hv0, zero_smul, Submodule.coe_zero,
          VertexAlgebra.moduleZeroMode_of_mem_weight W hgr hv] at hact
        rw [← hact, smul_zero]
      · rw [VertexAlgebra.mem_singularSubmodule_iff.mp hw k hv (m - 1) (by omega), smul_zero]
  have hL0_Lneg := ncoeff_one_conformal_eq_zero_of_mem_singularSubmodule hω hgr hcft hker hLneg_mem
  have hcomm := commutator_L0_ncoeff_module hω hgr W
    (VertexAlgebra.mem_weight_two_of_isConformalVector hω hgr) 0 w
  rw [hL0_Lneg, hL0w, map_zero, sub_self, show (2 : ℤ) - 0 - 1 = 1 by omega, Int.cast_one,
    one_smul] at hcomm
  exact hcomm.symm

/-- For any `ℕ`-gradable vertex module `W`, its singular subspace `W.singularSubmodule weight` is
a graded submodule with respect to `grad`. -/
theorem singularSubmodule_isGradedSubmodule {K V M : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {weight : ℤ → Submodule K V}
    [AddCommGroup M] [Module K M] {W : FormalVertexModule A M} {grad : ℕ → Submodule K M}
    (hgrad : VertexAlgebra.IsNatGradable W weight grad) :
    Submodule.IsGradedSubmodule grad (VertexAlgebra.singularSubmodule W weight) := by
  classical
  let _ : DirectSum.Decomposition grad := hgrad.isInternal.chooseDecomposition
  rw [Submodule.isGradedSubmodule_iff_decomposeLinearEquiv]
  intro w hw n
  rw [VertexAlgebra.mem_singularSubmodule_iff]
  intro k v hv m hm
  by_cases hneg : k + (n : ℤ) - m - 1 < 0
  · exact (hgrad.ncoeff_mem hv (DirectSum.decomposeLinearEquiv grad w n).2 m).1 hneg
  · push Not at hneg
    set d := DirectSum.decomposeLinearEquiv grad w
    by_cases hn : n ∈ d.support
    · set r : ℕ := (k + (n : ℤ) - m - 1).toNat
      have hr_mem : ((W.field v)[[m]]) (d n : M) ∈ grad r :=
        (hgrad.ncoeff_mem hv (d n).2 m).2 r (by omega)
      have hsum0 : ((W.field v)[[m]]) (d n : M) +
          ∑ i ∈ d.support.erase n, ((W.field v)[[m]]) (d i : M) = 0 := by
        rw [Finset.add_sum_erase d.support (fun i ↦ ((W.field v)[[m]]) (d i : M)) hn, ← map_sum,
          ← sum_decompose_eq (grad := grad) w,
          VertexAlgebra.mem_singularSubmodule_iff.mp hw k hv m hm]
      have hother : ((W.field v)[[m]]) (d n : M) ∈ ⨆ (s : ℕ) (_ : s ≠ r), grad s := by
        rw [eq_neg_of_add_eq_zero_left hsum0]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ ?_)
        have hin : i ≠ n := (Finset.mem_erase.mp hi).1
        by_cases hi_neg : k + (i : ℤ) - m - 1 < 0
        · rw [(hgrad.ncoeff_mem hv (d i).2 m).1 hi_neg]; exact Submodule.zero_mem _
        · set s : ℕ := (k + (i : ℤ) - m - 1).toNat
          exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem (by omega)
            ((hgrad.ncoeff_mem hv (d i).2 m).2 s (by omega)))
      exact Submodule.disjoint_def.mp
        (iSupIndep_def.mp hgrad.isInternal.submodule_iSupIndep r) _ hr_mem hother
    · rw [DFinsupp.notMem_support_iff.mp hn, Submodule.coe_zero, map_zero]

private theorem exists_iSupIndep_eq_generatedSubmodule_singularSubmodule.{v, uK, uV}
    {K : Type uK} [Field K] [CharZero K]
    {V : Type uV} [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} {ω : V} {c : K} {weight : ℤ → Submodule K V}
    (hω : A.IsConformalVector ω c) (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hcft : VertexAlgebra.IsCftType A weight) (hIrr : (selfModule A).IsIrreducible)
    (hker : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom = ⊥)
    {M : Type v} [AddCommGroup M] [Module K M] (W : FormalVertexModule A M) :
    ∃ (ι : Type v) (_ : DecidableEq ι) (U : ι → Submodule K M) (hU : ∀ i, W.IsSubmodule (U i)),
      iSupIndep U ∧
        (⨆ i, U i) = VertexAlgebra.generatedSubmodule W
          (VertexAlgebra.singularSubmodule W weight : Set M) ∧
        ∀ i, Nonempty (FormalVertexModuleEquiv (hU i).submodule (selfModule A)) := by
  classical
  have ⟨_, hneg_wt, hwt0⟩ := VertexAlgebra.isCftType_iff.mp hcft
  let b := Module.Basis.ofVectorSpace K (VertexAlgebra.singularSubmodule W weight)
  let ι : Type v := Module.Basis.ofVectorSpaceIndex K (VertexAlgebra.singularSubmodule W weight)
  let hvac : ∀ i : ι, VertexAlgebra.IsVacuumLike W ω (b i : M) :=
    fun i ↦ isVacuumLike_of_mem_singularSubmodule hω hgr hcft hker (b i).2
  let φ : ι → FormalVertexModuleHom (selfModule A) W := fun i ↦ (hvac i).toHom hω
  let U : ι → Submodule K M := fun i ↦ LinearMap.range (φ i).toLinearMap
  let hU : ∀ i : ι, W.IsSubmodule (U i) := fun i ↦ (φ i).isSubmodule_range
  have heq : ∀ i : ι, Nonempty (FormalVertexModuleEquiv (hU i).submodule (selfModule A)) := by
    intro i
    have hinj := (hvac i).toHom_injective hω hIrr (fun h0 ↦ b.ne_zero i (Subtype.ext h0))
    have hval : ∀ v, ((φ i).rangeRestrict v : M) = φ i v := fun v ↦ by
      rw [← FormalVertexModuleHom.coe_toLinearMap, FormalVertexModuleHom.rangeRestrict_def]; rfl
    have hbij : Function.Bijective (φ i).rangeRestrict :=
      ⟨fun v₁ v₂ h ↦ hinj (by rw [← hval, ← hval, h]), (φ i).rangeRestrict_surjective⟩
    exact ⟨(FormalVertexModuleEquiv.ofBijective (φ i).rangeRestrict hbij).symm⟩
  have hsup : (⨆ i, U i) =
    VertexAlgebra.generatedSubmodule W (VertexAlgebra.singularSubmodule W weight : Set M) := by
    refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · rintro _ ⟨v, rfl⟩
      rw [FormalVertexModuleHom.coe_toLinearMap, VertexAlgebra.IsVacuumLike.toHom_apply]
      exact (VertexAlgebra.isSubmodule_generatedSubmodule W _).ncoeff_mem v
        (VertexAlgebra.subset_generatedSubmodule W _ (b i).2) (-1)
    · rw [VertexAlgebra.generatedSubmodule_le_iff (isSubmodule_iSup hU)]
      intro w hw
      have hspan : (⟨w,
        hw⟩ : VertexAlgebra.singularSubmodule W weight) ∈ Submodule.span K (Set.range b) := by
        rw [b.span_eq]; trivial
      refine Submodule.span_induction
        (p := fun (u : VertexAlgebra.singularSubmodule W weight) _ ↦ (u : M) ∈ ⨆ i, U i)
        (fun _ hu ↦ ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
        (fun r _ _ h₁ ↦ Submodule.smul_mem _ r h₁) hspan
      rcases hu with ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem i ⟨A.vacuum, (hvac i).toHom_vacuum hω⟩
  have hhomog : ∀ n : ℕ, ∀ (F : Finset ι) (v : ι → V),
      (∀ i ∈ F, v i ∈ weight (n : ℤ)) → (∑ i ∈ F, φ i (v i)) = 0 → ∀ i ∈ F, v i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F v hv hsum i₀ hi₀
      cases n with
      | zero =>
        have hc : ∀ i ∈ F, ∃ c : K, v i = c • A.vacuum := fun i hi ↦ by
          have hmem := hv i hi
          rw [Nat.cast_zero, hwt0, Submodule.mem_span_singleton] at hmem
          obtain ⟨c, hc⟩ := hmem; exact ⟨c, hc.symm⟩
        let c : ι → K := fun i ↦ if hi : i ∈ F then (hc i hi).choose else 0
        have hvc : ∀ i ∈ F, v i = c i • A.vacuum := fun i hi ↦ by
          simp only [c, hi, ↓reduceDIte]; exact (hc i hi).choose_spec
        have hlin0 : ∑ i ∈ F, c i • b i = 0 := Subtype.ext <| by
          rw [Submodule.coe_sum, Submodule.coe_zero, ← hsum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hvc i hi, map_smul, Submodule.coe_smul]
          exact congrArg (c i • ·) ((hvac i).toHom_vacuum hω).symm
        rw [hvc i₀ hi₀, (linearIndependent_iff'.mp b.linearIndependent) F c hlin0 i₀ hi₀, zero_smul]
      | succ n =>
        have hsing : v i₀ ∈ VertexAlgebra.singularSubmodule (selfModule A) weight := by
          rw [VertexAlgebra.mem_singularSubmodule_iff]
          intro k a ha r hr
          rw [FormalVertexAxioms.selfModule_field]
          by_cases hneg : k + ((n + 1 : ℕ) : ℤ) - r - 1 < 0
          · have hmem := hgr.ncoeff_mem r ha (hv i₀ hi₀)
            rwa [hneg_wt _ hneg, Submodule.mem_bot] at hmem
          · set m : ℕ := (k + ((n + 1 : ℕ) : ℤ) - r - 1).toNat
            have hvm : ∀ i ∈ F, ((A.field a)[[r]]) (v i) ∈ weight (m : ℤ) := fun i hi ↦ by
              rw [show (m : ℤ) = k + ((n + 1 : ℕ) : ℤ) - r - 1 by omega]
              exact hgr.ncoeff_mem r ha (hv i hi)
            have hsum' : ∑ i ∈ F, φ i (((A.field a)[[r]]) (v i)) = 0 := by
              calc ∑ i ∈ F, φ i (((A.field a)[[r]]) (v i))
                  = ∑ i ∈ F, ((W.field a)[[r]]) (φ i (v i)) :=
                    Finset.sum_congr rfl fun i _ ↦ by
                      simpa [FormalVertexAxioms.selfModule_field] using (φ i).map_ncoeff a r (v i)
                _ = ((W.field a)[[r]]) (∑ i ∈ F, φ i (v i)) := (map_sum _ _ _).symm
                _ = 0 := by rw [hsum, map_zero]
            exact ih m (by omega) F (fun i ↦ ((A.field a)[[r]]) (v i)) hvm hsum' i₀ hi₀
        rw [singularSubmodule_selfModule_eq_weight_zero hgr hcft hIrr] at hsing
        exact Submodule.disjoint_def.mp
          (iSupIndep_def.mp hgr.isInternal.submodule_iSupIndep 0) (v i₀) hsing
          (Submodule.mem_iSup_of_mem ((n + 1 : ℕ) : ℤ)
            (Submodule.mem_iSup_of_mem (by omega) (hv i₀ hi₀)))
  have hall : ∀ (F : Finset ι) (v : ι → V), (∑ i ∈ F, φ i (v i)) = 0 → ∀ i ∈ F, v i = 0 := by
    intro F v hsum i₀ hi₀
    let _ : DirectSum.Decomposition (fun n : ℕ ↦ weight (n : ℤ)) :=
      (hcft.selfModule_isNatGradable hgr).isInternal.chooseDecomposition
    let dec := DirectSum.decomposeLinearEquiv (fun n : ℕ ↦ weight (n : ℤ))
    let S : Finset ℕ := F.biUnion fun i ↦ (dec (v i)).support
    have hv_sum : ∀ i ∈ F, v i = ∑ n ∈ S, (dec (v i) n : V) := fun i hi ↦ by
      conv_lhs => rw [sum_decompose_eq (grad := fun n : ℕ ↦ weight (n : ℤ)) (v i)]
      exact Finset.sum_subset (Finset.subset_biUnion_of_mem (fun j ↦ (dec (v j)).support) hi)
        fun n _ hn ↦ by rw [DFinsupp.notMem_support_iff.mp hn, Submodule.coe_zero]
    have hswap : ∑ n ∈ S, (∑ i ∈ F, φ i (dec (v i) n : V)) = 0 := by
      rw [Finset.sum_comm, ← hsum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [← map_sum, ← hv_sum i hi]
    have heig : ∀ n : ℕ, (∑ i ∈ F, φ i (dec (v i) n : V)) ∈
        Module.End.eigenspace ((W.field ω)[[1]]) (n : K) := fun n ↦ by
      rw [Module.End.mem_eigenspace_iff, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← (φ i).map_ncoeff ω 1 (dec (v i) n : V), FormalVertexAxioms.selfModule_field]
      have hL0 : ((A.field ω)[[1]]) (dec (v i) n : V) = (n : K) • (dec (v i) n : V) := by
        simpa [FormalVertexAxioms.virasoroMode_apply] using hgr.eigenspace (n : ℤ) (dec (v i) n).2
      rw [hL0, map_smul]
    have hzero_n : ∀ n ∈ S, ∑ i ∈ F, φ i (dec (v i) n : V) = 0 := fun n hn ↦ by
      have hsplit : (∑ i ∈ F, φ i (dec (v i) n : V)) =
          -∑ m ∈ S.erase n, (∑ i ∈ F, φ i (dec (v i) m : V)) :=
        eq_neg_of_add_eq_zero_left
          (by rwa [Finset.add_sum_erase S (fun m ↦ ∑ i ∈ F, φ i (dec (v i) m : V)) hn])
      have hother : (∑ i ∈ F, φ i (dec (v i) n : V)) ∈
          ⨆ (μ : K) (_ : μ ≠ (n : K)), Module.End.eigenspace ((W.field ω)[[1]]) μ := by
        rw [hsplit]; refine Submodule.neg_mem _ (Submodule.sum_mem _ fun m hm ↦ ?_)
        exact Submodule.mem_iSup_of_mem (m : K)
          (Submodule.mem_iSup_of_mem (Nat.cast_injective.ne (Finset.mem_erase.mp hm).1) (heig m))
      exact Submodule.disjoint_def.mp
        (iSupIndep_def.mp (Module.End.eigenspaces_iSupIndep ((W.field ω)[[1]])) (n : K)) _
        (heig n) hother
    rw [hv_sum i₀ hi₀]
    exact Finset.sum_eq_zero fun n hn ↦
      hhomog n F (fun i ↦ (dec (v i) n : V)) (fun i _ ↦ (dec (v i) n).2) (hzero_n n hn) i₀ hi₀
  have hind : iSupIndep U := by
    rw [iSupIndep_def]; intro i₀; rw [Submodule.disjoint_def]
    rintro x ⟨v₀, rfl⟩ hx₂
    let S : Submodule K M :=
      LinearMap.range (Finsupp.lsum K fun j : {j : ι // j ≠ i₀} ↦ (φ j.1).toLinearMap)
    have hleS : (⨆ (j : ι) (_ : j ≠ i₀), U j) ≤ S :=
      iSup₂_le fun j hji _ ⟨v, hv⟩ ↦ ⟨Finsupp.single ⟨j, hji⟩ v, by simpa using hv⟩
    obtain ⟨g, hg⟩ := hleS hx₂
    rw [FormalVertexModuleHom.coe_toLinearMap] at hg
    let F : Finset ι := insert i₀ (g.support.image Subtype.val)
    let v : ι → V := fun i ↦ if hi : i = i₀ then -v₀ else g ⟨i, hi⟩
    have hsum0 : ∑ i ∈ F, φ i (v i) = 0 := by
      have hi₀_not : i₀ ∉ g.support.image Subtype.val := by
        simp only [Finset.mem_image, not_exists, not_and]; exact fun j _ hj ↦ j.2 hj
      rw [Finset.sum_insert hi₀_not, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      have hrest : ∑ j ∈ g.support, φ j.1 (v j.1) = φ i₀ v₀ := by
        rw [← hg, Finsupp.lsum_apply, Finsupp.sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [v, j.2]
      rw [show φ i₀ (v i₀) = -φ i₀ v₀ by simp [v], hrest, neg_add_cancel]
    have hv₀ := hall F v hsum0 i₀ (Finset.mem_insert_self _ _)
    simp only [v, ↓reduceDIte, neg_eq_zero] at hv₀
    rw [hv₀, map_zero]
  exact ⟨ι, inferInstance, U, hU, hind, hsup, heq⟩

/-- When `ker zhuVacuumEval = ⊥` and `A.selfModule` is irreducible, the vertex submodule
`W.generatedSubmodule (W.singularSubmodule weight)` of any `A`-module `W` is a direct sum of
copies of `A.selfModule`. -/
theorem generatedSubmodule_singularSubmodule_isDirectSumOfCopies
    {K V M : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {ω : V} {c : K}
    {weight : ℤ → Submodule K V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hIrr : (selfModule A).IsIrreducible)
    (hker : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom = ⊥)
    [AddCommGroup M] [Module K M] (W : FormalVertexModule A M) :
    VertexAlgebra.IsDirectSumOfCopies
      (VertexAlgebra.isSubmodule_generatedSubmodule W
        (VertexAlgebra.singularSubmodule W weight : Set M)).submodule (selfModule A) := by
  obtain ⟨ι, hdec, U, hU, hind, hsup, heq⟩ :=
    exists_iSupIndep_eq_generatedSubmodule_singularSubmodule hω hgr hcft hIrr hker W
  let N := VertexAlgebra.generatedSubmodule W (VertexAlgebra.singularSubmodule W weight : Set M)
  let hN := VertexAlgebra.isSubmodule_generatedSubmodule W
    (VertexAlgebra.singularSubmodule W weight : Set M)
  let U' : ι → Submodule K N := fun i ↦ (U i).comap N.subtype
  have hle : ∀ i, U i ≤ N := fun i ↦ (le_iSup U i).trans hsup.le
  have hU' : ∀ i, hN.submodule.IsSubmodule (U' i) := fun i ↦
    FormalVertexModule.isSubmodule_iff.mpr fun a u hu n ↦ by
      change (((hN.submodule.field a)[[n]]) u : M) ∈ U i
      rw [FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply]
      exact (hU i).ncoeff_mem a hu n
  rw [VertexAlgebra.isDirectSumOfCopies_iff]
  refine ⟨ι, hdec, U', hU', ?_, fun i ↦ ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.mpr fun i ↦ Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ ?_,
      eq_top_iff.mpr fun x _ ↦ ?_⟩
    · have hcomap : (⨆ (j : ι) (_ : j ≠ i), U' j) ≤
          (⨆ (j : ι) (_ : j ≠ i), U j).comap N.subtype :=
        iSup₂_le fun j hj ↦ Submodule.comap_mono (le_iSup₂ (f := fun j (_ : j ≠ i) ↦ U j) j hj)
      exact Subtype.ext (Submodule.disjoint_def.mp (iSupIndep_def.mp hind i) x.1 hx₁ (hcomap hx₂))
    · have hmap : (⨆ i, U' i).map N.subtype = N := by
        rw [Submodule.map_iSup]
        have hcongr : (⨆ i, (U' i).map N.subtype) = ⨆ i, U i := iSup_congr fun i ↦ by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr (hle i)]
        rw [hcongr, hsup]
      have hx_mem : (x : M) ∈ (⨆ i, U' i).map N.subtype := by rw [hmap]; exact x.2
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx_mem
      exact (by simpa using hyx : y = x) ▸ hy
  · obtain ⟨ei⟩ := heq i
    let e₁ : FormalVertexModuleEquiv (hU' i).submodule (hU i).submodule :=
      ⟨{ toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hle i y.2⟩, y.2⟩,
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
        fun _ _ _ ↦ Subtype.ext (by simp)⟩
    exact ⟨e₁.trans ei⟩

/-- **Core of Lemma 2** (`main.tex` lines 379–410): when `ker zhuVacuumEval = ⊥`, every
`ℕ`-gradable `A`-module `W` is generated by its singular subspace `W.singularSubmodule weight`. -/
theorem generatedSubmodule_singularSubmodule_eq_top
    {K V M : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {ω : V} {c : K}
    {weight : ℤ → Submodule K V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hker : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom = ⊥)
    [AddCommGroup M] [Module K M] {W : FormalVertexModule A M} {grad : ℕ → Submodule K M}
    (hgrad : VertexAlgebra.IsNatGradable W weight grad) :
    VertexAlgebra.generatedSubmodule W (VertexAlgebra.singularSubmodule W weight : Set M) = ⊤ := by
  classical
  let N := VertexAlgebra.generatedSubmodule W (VertexAlgebra.singularSubmodule W weight : Set M)
  let L0M : Module.End K M := (W.field ω)[[1]]
  let _ : DirectSum.Decomposition grad := hgrad.isInternal.chooseDecomposition
  let proj (n : ℕ) : M →ₗ[K] M :=
    (grad n).subtype ∘ₗ DirectSum.component K ℕ (fun k ↦ grad k) n ∘ₗ
      (DirectSum.decomposeLinearEquiv grad).toLinearMap
  have hproj_apply : ∀ (n : ℕ) (x : M),
      proj n x = ((DirectSum.decomposeLinearEquiv grad x n : grad n) : M) := fun _ _ ↦ rfl
  have hproj_same : ∀ (n : ℕ) {x : M}, x ∈ grad n → proj n x = x := fun n {x} hx ↦ by
    rw [hproj_apply, DirectSum.decomposeLinearEquiv_apply_coe grad n ⟨x, hx⟩, DirectSum.lof_eq_of,
      DirectSum.of_eq_same]
  have hproj_ne : ∀ {n t : ℕ}, t ≠ n → ∀ {x : M}, x ∈ grad t → proj n x = 0 :=
    fun {n t} htn {x} hx ↦ by
      rw [hproj_apply, DirectSum.decomposeLinearEquiv_apply_coe grad t ⟨x, hx⟩, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm htn), Submodule.coe_zero]
  have hN_eq_homog : N = VertexAlgebra.generatedSubmodule W
      (⋃ i : ℕ, ((VertexAlgebra.singularSubmodule W weight ⊓ grad i : Submodule K M) : Set M)) := by
    refine le_antisymm ?_
      (VertexAlgebra.generatedSubmodule_mono W (Set.iUnion_subset fun _ _ hx ↦ hx.1))
    rw [VertexAlgebra.generatedSubmodule_le_iff (VertexAlgebra.isSubmodule_generatedSubmodule W _)]
    have hOm_gr := singularSubmodule_isGradedSubmodule hgrad
    rw [Submodule.isGradedSubmodule_def] at hOm_gr
    intro w hw
    exact Submodule.iSup_induction (p := fun i ↦ VertexAlgebra.singularSubmodule W weight ⊓ grad i)
      (motive := fun u ↦ u ∈ VertexAlgebra.generatedSubmodule W
        (⋃ i : ℕ, ((VertexAlgebra.singularSubmodule W weight ⊓ grad i : Submodule K M) : Set M)))
          (hOm_gr hw)
      (fun i _ hu ↦ VertexAlgebra.subset_generatedSubmodule W _ (Set.mem_iUnion.mpr ⟨i, hu⟩))
      (Submodule.zero_mem _) (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
  suffices hgrad_le : ∀ m : ℕ, grad m ≤ N by
    rw [eq_top_iff, ← hgrad.isInternal.submodule_iSup_eq_top]; exact iSup_le hgrad_le
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      exact (grad_zero_le_singularSubmodule hgrad).trans
        (VertexAlgebra.subset_generatedSubmodule W _)
    | succ m' =>
      set m := m' + 1
      let S_set : Set M :=
        ⋃ i : Fin m, ((VertexAlgebra.singularSubmodule W weight ⊓ grad i.1 : Submodule K M) : Set M)
      let S := VertexAlgebra.generatedSubmodule W S_set
      have hSsub : W.IsSubmodule S := VertexAlgebra.isSubmodule_generatedSubmodule W S_set
      have hS_le_N : S ≤ N :=
        VertexAlgebra.generatedSubmodule_mono W (Set.iUnion_subset fun _ _ hx ↦ hx.1)
      have hSgr : Submodule.IsGradedSubmodule grad S :=
        hgrad.isGradedSubmodule_generatedSubmodule hgr.isInternal fun s hs ↦
          let ⟨i, hi⟩ := Set.mem_iUnion.mp hs; ⟨i.1, hi.2⟩
      have hsing_eig : ∀ {k : ℤ} {a : V}, a ∈ weight k → ∀ {w : M},
          w ∈ VertexAlgebra.singularSubmodule W weight → ∀ {r : ℤ}, r < k →
          ((W.field a)[[r]]) w ∈ L0M.eigenspace (((k - r - 1).toNat : ℕ) : K) :=
        fun {k a} ha {w} hw {r} hkr ↦ by
          rw [Module.End.mem_eigenspace_iff]
          have hL0w := ncoeff_one_conformal_eq_zero_of_mem_singularSubmodule hω hgr hcft hker hw
          have hcomm := commutator_L0_ncoeff_module hω hgr W ha r w
          rwa [hL0w, map_zero, sub_zero,
            show k - r - 1 = (((k - r - 1).toNat : ℕ) : ℤ) by omega, Int.cast_natCast] at hcomm
      have hgrad_lt_le_S : ∀ j < m, grad j ≤ S := by
        intro j hj x hx
        have hxN : x ∈ N := ih j hj hx
        rw [← hproj_same j hx]
        rw [hN_eq_homog, VertexAlgebra.generatedSubmodule_eq_span_ncoeff W] at hxN
        refine Submodule.span_induction (p := fun y _ ↦ proj j y ∈ S) ?_ (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact S.add_mem h₁ h₂)
          (fun r _ _ h₁ ↦ by rw [map_smul]; exact S.smul_mem r h₁) hxN
        rintro _ ⟨v, r, w, hw, rfl⟩
        obtain ⟨i, hw_sing, hw_gr⟩ := Set.mem_iUnion.mp hw
        have hvtop : v ∈ ⨆ k : ℤ, weight k := by rw [hgr.isInternal.submodule_iSup_eq_top]; trivial
        refine Submodule.iSup_induction (p := weight)
          (motive := fun a ↦ proj j (((W.field a)[[r]]) w) ∈ S) hvtop (fun k a ha ↦ ?_) (by simp)
          (fun _ _ h₁ h₂ ↦ by
            simp only [map_add, Pi.add_apply, LinearMap.add_apply]; exact S.add_mem h₁ h₂)
        by_cases him : i < m
        · have hmemS := hSsub.ncoeff_mem a
            (VertexAlgebra.subset_generatedSubmodule W S_set (Set.mem_iUnion.mpr ⟨⟨i, him⟩, hw_sing,
              hw_gr⟩)) r
          rw [hproj_apply]
          exact Submodule.isGradedSubmodule_iff_decomposeLinearEquiv.mp hSgr _ hmemS j
        · by_cases hkr : k ≤ r
          · rw [VertexAlgebra.mem_singularSubmodule_iff.mp hw_sing k ha r hkr, map_zero]
            exact S.zero_mem
          · set t : ℕ := (k + (i : ℤ) - r - 1).toNat
            rw [hproj_ne (t := t) (by omega) ((hgrad.ncoeff_mem ha hw_gr r).2 t (by omega))]
            exact S.zero_mem
      have hS_eig : S ≤ ⨆ d : ℕ, L0M.eigenspace (d : K) := by
        rw [show S = VertexAlgebra.generatedSubmodule W S_set from rfl,
          VertexAlgebra.generatedSubmodule_eq_span_ncoeff W,
          Submodule.span_le]
        rintro _ ⟨v, r, w, hw, rfl⟩
        obtain ⟨_, hw_sing, _⟩ := Set.mem_iUnion.mp hw
        have hvtop : v ∈ ⨆ k : ℤ, weight k := by rw [hgr.isInternal.submodule_iSup_eq_top]; trivial
        refine Submodule.iSup_induction (p := weight)
          (motive := fun a ↦ ((W.field a)[[r]]) w ∈ ⨆ d : ℕ, L0M.eigenspace (d : K)) hvtop
          (fun k a ha ↦ ?_) (by simp)
          (fun _ _ h₁ h₂ ↦ by
            simp only [map_add, Pi.add_apply, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂)
        by_cases hkr : k ≤ r
        · rw [VertexAlgebra.mem_singularSubmodule_iff.mp hw_sing k ha r hkr]
          exact Submodule.zero_mem _
        · exact Submodule.mem_iSup_of_mem (k - r - 1).toNat (hsing_eig ha hw_sing (by omega))
      have hSm_eig : S ⊓ grad m ≤
          ⨆ d ∈ Finset.Icc 1 m, (S ⊓ grad m) ⊓ L0M.eigenspace (d : K) := by
        intro y hy
        rw [← hproj_same m hy.2]
        have hyS : y ∈ S := hy.1
        rw [show S = VertexAlgebra.generatedSubmodule W S_set from rfl,
          VertexAlgebra.generatedSubmodule_eq_span_ncoeff W] at hyS
        refine Submodule.span_induction
          (p := fun z _ ↦ proj m z ∈ ⨆ d ∈ Finset.Icc 1 m, (S ⊓ grad m) ⊓ L0M.eigenspace (d : K))
          ?_ (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
          (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hyS
        rintro _ ⟨v, r, w, hw, rfl⟩
        obtain ⟨i, hw_sing, hw_gr⟩ := Set.mem_iUnion.mp hw
        have hvtop : v ∈ ⨆ k : ℤ, weight k := by rw [hgr.isInternal.submodule_iSup_eq_top]; trivial
        refine Submodule.iSup_induction (p := weight)
          (motive := fun a ↦ proj m (((W.field a)[[r]]) w) ∈
            ⨆ d ∈ Finset.Icc 1 m, (S ⊓ grad m) ⊓ L0M.eigenspace (d : K)) hvtop
          (fun k a ha ↦ ?_) (by simp)
          (fun _ _ h₁ h₂ ↦ by
            simp only [map_add, Pi.add_apply, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂)
        by_cases hkr : k ≤ r
        · rw [VertexAlgebra.mem_singularSubmodule_iff.mp hw_sing k ha r hkr, map_zero]
          exact Submodule.zero_mem _
        · set d : ℕ := (k - r - 1).toNat; set t : ℕ := i.1 + d
          have hmem_t : ((W.field a)[[r]]) w ∈ grad t :=
            (hgrad.ncoeff_mem ha hw_gr r).2 t (by omega)
          by_cases htm : t = m
          · rw [hproj_same m (htm ▸ hmem_t)]
            exact Submodule.mem_iSup_of_mem d
              (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                ⟨⟨hSsub.ncoeff_mem a (VertexAlgebra.subset_generatedSubmodule W S_set hw) r,
                  htm ▸ hmem_t⟩,
                  hsing_eig ha hw_sing (by omega)⟩)
          · rw [hproj_ne htm hmem_t]; exact Submodule.zero_mem _
      have hgrad_Q_bot : ∀ j < m, (grad j).map S.mkQ = ⊥ := fun j hj ↦
        eq_bot_iff.mpr fun _ ⟨_, hu, hq⟩ ↦ hq ▸ (Submodule.mem_bot K).mpr
          ((Submodule.Quotient.mk_eq_zero S).mpr (hgrad_lt_le_S j hj hu))
      have htop_Q : (grad m).map S.mkQ ≤ VertexAlgebra.singularSubmodule hSsub.quotient weight := by
        simpa using grad_zero_le_singularSubmodule
          ((hgrad.quotient hSsub hSgr).shiftDown m hgrad_Q_bot)
      intro x hx
      have hL0x_S : L0M x ∈ S := by
        have h0 := ncoeff_one_conformal_eq_zero_of_mem_singularSubmodule hω hgr hcft hker
          (htop_Q (Submodule.mem_map_of_mem hx))
        change ((hSsub.quotient.field ω)[[1]]) (Submodule.Quotient.mk x) = 0 at h0
        rw [hSsub.ncoeff_quotient_field_mk] at h0
        exact (Submodule.Quotient.mk_eq_zero S).mp h0
      have hL0x_m : L0M x ∈ grad m :=
        (hgrad.ncoeff_mem (VertexAlgebra.mem_weight_two_of_isConformalVector hω hgr) hx 1).2 m
          (by omega)
      obtain ⟨μ, hμ_sum⟩ :=
        (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp (hSm_eig ⟨hL0x_S, hL0x_m⟩)
      let x' : M := x - ∑ d ∈ Finset.Icc 1 m, (d : K)⁻¹ • (μ d : M)
      have hx'_m : x' ∈ grad m :=
        (grad m).sub_mem hx ((grad m).sum_mem fun d _ ↦ (grad m).smul_mem _ (μ d).2.1.2)
      have hL0x' : L0M x' = 0 := by
        have hsum_L0 : L0M (∑ d ∈ Finset.Icc 1 m, (d : K)⁻¹ • (μ d : M)) = L0M x := by
          rw [map_sum, ← hμ_sum]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd0 : (d : K) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
          rw [map_smul, Module.End.mem_eigenspace_iff.mp (μ d).2.2, inv_smul_smul₀ hd0]
        rw [map_sub, hsum_L0, sub_self]
      have hx'_sing : x' ∈ VertexAlgebra.singularSubmodule W weight := by
        rw [VertexAlgebra.mem_singularSubmodule_iff]
        intro k v hv r hr
        by_cases hneg : k + (m : ℤ) - r - 1 < 0
        · exact (hgrad.ncoeff_mem hv hx'_m r).1 hneg
        · set j : ℕ := (k + (m : ℤ) - r - 1).toNat
          have hj_mem : ((W.field v)[[r]]) x' ∈ S :=
            hgrad_lt_le_S j (by omega) ((hgrad.ncoeff_mem hv hx'_m r).2 j (by omega))
          have hpos_eig : ((W.field v)[[r]]) x' ∈
              ⨆ (μ : K) (_ : μ ≠ ((k - r - 1 : ℤ) : K)), L0M.eigenspace μ := by
            have hle : (⨆ d : ℕ, L0M.eigenspace (d : K)) ≤
                ⨆ (μ : K) (_ : μ ≠ ((k - r - 1 : ℤ) : K)), L0M.eigenspace μ :=
              iSup_le fun d : ℕ ↦ le_iSup₂ (f := fun μ (_ : μ ≠ ((k - r - 1 : ℤ) : K)) ↦
                L0M.eigenspace μ) (d : K) (by
                  rw [← Int.cast_natCast (R := K)]; exact Int.cast_injective.ne (by omega))
            exact hle (hS_eig hj_mem)
          have hneg_eig : ((W.field v)[[r]]) x' ∈ L0M.eigenspace ((k - r - 1 : ℤ) : K) := by
            rw [Module.End.mem_eigenspace_iff]
            have hcomm := commutator_L0_ncoeff_module hω hgr W hv r x'
            rwa [hL0x', map_zero, sub_zero] at hcomm
          exact Submodule.disjoint_def.mp
            (iSupIndep_def.mp (Module.End.eigenspaces_iSupIndep L0M) ((k - r - 1 : ℤ) : K)) _
            hneg_eig hpos_eig
      have hx_eq : x = x' + ∑ d ∈ Finset.Icc 1 m, (d : K)⁻¹ • (μ d : M) := by dsimp [x']; abel
      rw [hx_eq]
      exact N.add_mem (VertexAlgebra.subset_generatedSubmodule W _ hx'_sing)
        (N.sum_mem fun d _ ↦ N.smul_mem _ (hS_le_N (μ d).2.1.1))

/-- **Core of Lemma 2 (direct sum of copies)**: if `ker zhuVacuumEval = ⊥` and `A.selfModule` is
irreducible, then every `ℕ`-gradable `A`-module `W` in any universe is a direct sum of copies of
`A.selfModule`. -/
theorem isDirectSumOfCopies_of_ker_zhuVacuumEval_eq_bot
    {K V M : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {ω : V} {c : K}
    {weight : ℤ → Submodule K V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hIrr : (selfModule A).IsIrreducible)
    (hker : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom = ⊥)
    [AddCommGroup M] [Module K M] {W : FormalVertexModule A M} {grad : ℕ → Submodule K M}
    (hgrad : VertexAlgebra.IsNatGradable W weight grad) :
    VertexAlgebra.IsDirectSumOfCopies W (selfModule A) := by
  obtain ⟨ι, hdec, U, hU, hind, hsup, heq⟩ :=
    exists_iSupIndep_eq_generatedSubmodule_singularSubmodule hω hgr hcft hIrr hker W
  rw [VertexAlgebra.isDirectSumOfCopies_iff]
  refine ⟨ι, hdec, U, hU, ?_, heq⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  exact ⟨hind, hsup.trans (generatedSubmodule_singularSubmodule_eq_top hω hgr hcft hker hgrad)⟩

/-- **Core of Lemma 2 (complete reducibility)**: if `ker zhuVacuumEval = ⊥` and `A.selfModule` is
irreducible, then every `ℕ`-gradable `A`-module `W` in any universe is completely reducible. -/
theorem isCompletelyReducible_of_ker_zhuVacuumEval_eq_bot
    {K V M : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {ω : V} {c : K}
    {weight : ℤ → Submodule K V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hIrr : (selfModule A).IsIrreducible)
    (hker : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom = ⊥)
    [AddCommGroup M] [Module K M] {W : FormalVertexModule A M} {grad : ℕ → Submodule K M}
    (hgrad : VertexAlgebra.IsNatGradable W weight grad) :
    VertexAlgebra.IsCompletelyReducible W := by
  have hcopy := isDirectSumOfCopies_of_ker_zhuVacuumEval_eq_bot hω hgr hcft hIrr hker hgrad
  rw [VertexAlgebra.isDirectSumOfCopies_iff] at hcopy
  obtain ⟨ι, hdec, U, hU, hInt, heq⟩ := hcopy
  rw [VertexAlgebra.isCompletelyReducible_iff]
  exact ⟨ι, hdec, U, hU, hInt, fun i ↦ let ⟨e⟩ := heq i; e.isIrreducible_iff.mpr hIrr⟩

/-- **Core of Lemma 2 (rationality in any universe `v`)**: if `ker zhuVacuumEval = ⊥` and
`A.selfModule` is irreducible, then `A` is rational in every universe `v`. -/
theorem isRationalIn_of_ker_zhuVacuumEval_eq_bot.{v, uK, uV}
    {K : Type uK} [Field K] [CharZero K]
    {V : Type uV} [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} {ω : V} {c : K} {weight : ℤ → Submodule K V}
    (hω : A.IsConformalVector ω c) (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hcft : VertexAlgebra.IsCftType A weight) (hIrr : (selfModule A).IsIrreducible)
    (hker : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom = ⊥) :
    VertexAlgebra.IsRationalIn.{v} A weight := by
  rw [VertexAlgebra.isRationalIn_iff]
  exact fun _ _ _ _ _ hgrad ↦
    isCompletelyReducible_of_ker_zhuVacuumEval_eq_bot hω hgr hcft hIrr hker hgrad

/-- **Lemma 2 (semisimple Zhu algebra, direct sum of copies)**: if `ZhuAlgebra hgr` is a semisimple
ring and `ker zhuVacuumEval ≤ Ring.jacobson (ZhuAlgebra hgr)`, then every `ℕ`-gradable `A`-module
`W` is a direct sum of copies of `A.selfModule`. -/
theorem isDirectSumOfCopies_of_isSemisimpleRing
    {K V M : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {ω : V} {c : K}
    {weight : ℤ → Submodule K V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
      (hcft : VertexAlgebra.IsCftType A weight)
    (hIrr : (selfModule A).IsIrreducible)
    [IsSemisimpleRing (VertexAlgebra.ZhuAlgebra hgr)]
    (hJ : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom ≤
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr))
    [AddCommGroup M] [Module K M] {W : FormalVertexModule A M} {grad : ℕ → Submodule K M}
    (hgrad : VertexAlgebra.IsNatGradable W weight grad) :
    VertexAlgebra.IsDirectSumOfCopies W (selfModule A) :=
  isDirectSumOfCopies_of_ker_zhuVacuumEval_eq_bot hω hgr hcft hIrr
    (ker_zhuVacuumEval_eq_bot_of_isSemisimpleRing hgr hcft hJ) hgrad

/-- **Lemma 2 (semisimple Zhu algebra, rationality in any universe `v`)**: if `ZhuAlgebra hgr` is
a semisimple ring and `ker zhuVacuumEval ≤ Ring.jacobson (ZhuAlgebra hgr)`, then `A` is rational in
every universe `v`. -/
theorem isRationalIn_of_isSemisimpleRing.{v, uK, uV}
    {K : Type uK} [Field K] [CharZero K]
    {V : Type uV} [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} {ω : V} {c : K} {weight : ℤ → Submodule K V}
    (hω : A.IsConformalVector ω c) (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hcft : VertexAlgebra.IsCftType A weight) (hIrr : (selfModule A).IsIrreducible)
    [IsSemisimpleRing (VertexAlgebra.ZhuAlgebra hgr)]
    (hJ : RingHom.ker (zhuVacuumEval hgr hcft).toRingHom ≤
      Ring.jacobson (VertexAlgebra.ZhuAlgebra hgr)) :
    VertexAlgebra.IsRationalIn.{v} A weight :=
  isRationalIn_of_ker_zhuVacuumEval_eq_bot.{v} hω hgr hcft hIrr
    (ker_zhuVacuumEval_eq_bot_of_isSemisimpleRing hgr hcft hJ)

end LemmaTwoCore

end Papers.arxiv_2303_12268
