module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhodjon Arzikulov, Utkirbek Khakimov,
   "On some counterparts of Rickart $*$-algebras", arXiv:2310.11519v4,
   https://arxiv.org/abs/2310.11519. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.NonAssoc.Admissible.JordanAdmissible
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2310_11519.Classification
public import Papers.arxiv_2310_11519.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Examples for Almost Inner Rickart Algebras (`arXiv:2310.11519v4`)

Formalization of Examples 1–4 from `arXiv:2310.11519v4`
("On some counterparts of Rickart $*$-algebras", by F. N. Arzikulov and U. I. Khakimov):

1. **Example 1**: Every (not necessarily unital) associative algebra that is an almost inner
   RJ-algebra or an inner RJ-algebra with respect to the normalized Jordan product
   `a ∘ b = (1/2)(a b + b a)` on `NormSymAlg F A` is an almost inner Rickart algebra
   (`isAlmostInnerRickart_of_isAlmostInnerRJJordan`, `isAlmostInnerRickart_of_innerRJ`, plus
   unital `SymAlg` specializations).
2. **Example 2 (a)–(d)**: The `2k × 2k` real matrix subalgebras
   `ℝ • 1 + ∑_{i=1}^k ℝ e_{2i-1,2i}` and `ℝ • 1 + ∑_{i=1}^k ℝ e_{2i,2i-1}` (commutative, not
   closed under matrix transpose for `k ≥ 1`, almost inner Rickart with `S = ℝ • 1` and
   nilpotent two-sided ideal `N`), and their strictly nilpotent parts `∑_{i=1}^k ℝ e_{2i-1,2i}`
   and `∑_{i=1}^k ℝ e_{2i,2i-1}` (almost inner Rickart without multiplicative identity for
   `k ≥ 1`).
3. **Example 3**: The `(n + 1)`-dimensional commutative associative algebra
   `TrivSqZeroExt F (Fin n → F)` with basis `{e, e_1, …, e_n}`, `e^2 = e`, `e e_i = e_i e = e_i`,
   and `e_i e_j = 0`, which is an almost inner Rickart algebra satisfying Condition (B).
4. **Example 4**: General Jordan algebra isomorphism `NormSymAlg F A ≃ₙₐ[F] NormSymAlg F Aᵐᵒᵖ`
   (and unital `Aˢʸᵐ ≃ₙₐ[F] (Aᵐᵒᵖ)ˢʸᵐ`) together with invariance of Condition (A), existential
   Condition (B), and universal Condition (B) under opposite algebras.

## Source correspondence

- `main.tex` (L112–167): Examples 1–4.
-/

public section

namespace Papers.arxiv_2310_11519

open PaperLib
open scoped Matrix NonUnitalAlgEquiv

private theorem satisfiesExistentialConditionB_bot_top_of_mul_eq_zero {F A : Type*} [CommRing F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hmul0 : ∀ x y : A, x * y = 0) :
    SatisfiesExistentialConditionB (⊥ : NonUnitalSubalgebra F A) ⊤ := by
  rw [satisfiesExistentialConditionB_iff]; intro x
  refine ⟨0, zero_mem _, by rw [isIdempotentElem_iff, zero_mul], ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_union, mem_sqSet_iff, SetLike.mem_coe,
    NonUnitalAlgebra.mem_bot, mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff, zero_mul]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim
      (fun ⟨a, _, ha⟩ ↦ by subst ha; rw [hmul0 a a]; exact ⟨⟨0, rfl⟩, Or.inl ⟨0, rfl, zero_mul 0⟩⟩)
      (fun ⟨a, _, ha⟩ ↦ by subst ha; rw [hmul0 a a]; exact ⟨⟨0, rfl⟩, Or.inl ⟨0, rfl, zero_mul 0⟩⟩),
    fun ⟨⟨_, hy⟩, hmem⟩ ↦ by subst hy; exact ⟨by simp, hmem⟩⟩

/-! ### 1. Example 1: Almost Inner RJ-Algebras and Inner RJ-Algebras -/

section Example1

private theorem normSym_mem_map_toSubmodule_iff {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] {S : NonUnitalSubalgebra F A} {a : A} :
    NormSymAlg.toNormSym F a ∈ S.toSubmodule.map (NormSymAlg.linearEquiv F).toLinearMap ↔
      a ∈ S := by
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, NormSymAlg.linearEquiv_apply,
    Equiv.apply_eq_iff_eq, exists_eq_right, NonUnitalSubalgebra.mem_toSubmodule]

private theorem normSym_mem_sqSet_map_iff {F A : Type*} [CommRing F] [Invertible (2 : F)]
    [NonUnitalRing A] [Module F A] {S : NonUnitalSubalgebra F A} {y : A} :
    NormSymAlg.toNormSym F y ∈
        sqSet (S.toSubmodule.map (NormSymAlg.linearEquiv F).toLinearMap : Set (NormSymAlg F A)) ↔
      y ∈ sqSet (S : Set A) := by
  simp only [mem_sqSet_iff, SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe,
    NormSymAlg.linearEquiv_apply, NonUnitalSubalgebra.mem_toSubmodule]
  refine ⟨fun ⟨_, ⟨a, ha, rfl⟩, hmul⟩ ↦ ?_,
    fun ⟨a, ha, h⟩ ↦ ⟨NormSymAlg.toNormSym F a, ⟨a, ha, rfl⟩, ?_⟩⟩
  · have hm := congrArg NormSymAlg.ofNormSym hmul
    rw [NormSymAlg.ofNormSym_mul_self, NormSymAlg.ofNormSym_toNormSym,
      NormSymAlg.ofNormSym_toNormSym] at hm
    exact ⟨a, ha, hm⟩
  · apply NormSymAlg.ext
    rw [NormSymAlg.ofNormSym_mul_self, NormSymAlg.ofNormSym_toNormSym,
      NormSymAlg.ofNormSym_toNormSym, h]

private theorem isIdempotentElem_ofNormSym {F A : Type*} [CommRing F] [Invertible (2 : F)]
    [NonUnitalRing A] [Module F A] {eJ : NormSymAlg F A} (he : IsIdempotentElem eJ) :
    IsIdempotentElem (NormSymAlg.ofNormSym eJ) := by
  rw [isIdempotentElem_iff, ← NormSymAlg.ofNormSym_mul_self, he.eq]

/-- **Example 1**: If a (not necessarily unital) associative `F`-algebra `A` (with `2` invertible
in `F`) is an almost inner RJ-algebra with respect to `S ⊕ N` on `NormSymAlg F A`, then `A`
satisfies existential Condition (B) and is an almost inner Rickart algebra. -/
theorem isAlmostInnerRickart_of_isAlmostInnerRJJordan {F A : Type*} [CommRing F]
    [Invertible (2 : F)] [NonUnitalRing A] [Module F A] [IsScalarTower F A A]
    [SMulCommClass F A A] {S N : NonUnitalSubalgebra F A}
    (hRJ : IsAlmostInnerRJJordan (F := F) (J := NormSymAlg F A)
      (S.toSubmodule.map (NormSymAlg.linearEquiv F).toLinearMap)
      (N.toSubmodule.map (NormSymAlg.linearEquiv F).toLinearMap)) :
    SatisfiesExistentialConditionB S N ∧ IsAlmostInnerRickart S N := by
  have hEB : SatisfiesExistentialConditionB S N := by
    rw [satisfiesExistentialConditionB_iff]; intro x
    obtain ⟨eJ, heJS, heJid, heq⟩ := (isAlmostInnerRJJordan_iff.mp hRJ) (NormSymAlg.toNormSym F x)
    have heS : NormSymAlg.ofNormSym eJ ∈ S := by
      have h := normSym_mem_map_toSubmodule_iff (F := F) (S := S) (a := NormSymAlg.ofNormSym eJ)
      simpa only [NormSymAlg.toNormSym_ofNormSym] using h.mp heJS
    refine ⟨NormSymAlg.ofNormSym eJ, heS, isIdempotentElem_ofNormSym heJid, ?_⟩
    ext y; have hy_iff := Set.ext_iff.mp heq (NormSymAlg.toNormSym F y)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_range,
      normSym_mem_sqSet_map_iff, mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff,
      quadOp_normSymAlg] at hy_iff ⊢
    have hrange : (∃ u : NormSymAlg F A, CommJordan.quadOp F eJ u = NormSymAlg.toNormSym F y) ↔
        ∃ a : A, NormSymAlg.ofNormSym eJ * a * NormSymAlg.ofNormSym eJ = y := by
      refine ⟨fun ⟨u, hu⟩ ↦ ⟨NormSymAlg.ofNormSym u, ?_⟩,
        fun ⟨a, ha⟩ ↦ ⟨NormSymAlg.toNormSym F a, ?_⟩⟩
      · have hu' := hu
        rw [← NormSymAlg.toNormSym_ofNormSym eJ, ← NormSymAlg.toNormSym_ofNormSym u,
          quadOp_normSymAlg] at hu'
        simpa using congrArg NormSymAlg.ofNormSym hu'
      · have hq := quadOp_normSymAlg F (NormSymAlg.ofNormSym eJ) a
        rw [NormSymAlg.toNormSym_ofNormSym, ha] at hq
        exact hq
    have hzero' : (NormSymAlg.toNormSym F (x * y * x) = 0) ↔ x * y * x = 0 :=
      ⟨fun h ↦ by simpa using congrArg NormSymAlg.ofNormSym h,
        fun h ↦ by rw [h, NormSymAlg.toNormSym_zero]⟩
    exact ⟨fun ⟨hx, hySN⟩ ↦ ⟨hrange.mp (hy_iff.mp ⟨hzero'.mpr hx, hySN⟩).1, hySN⟩,
      fun ⟨hp, hySN⟩ ↦ ⟨hzero'.mp (hy_iff.mpr ⟨hrange.mpr hp, hySN⟩).1, hySN⟩⟩
  exact ⟨hEB, hEB.isAlmostInnerRickart⟩

/-- **Example 1 (inner RJ-algebra)**: If `A` is a (not necessarily unital) associative
`F`-algebra (with `2` invertible in `F`) such that `NormSymAlg F A` is an inner RJ-algebra —
for every `a : A` there exists an idempotent `e : A` with
`{x : NormSymAlg F A | U_a(x) = 0} = Set.range U_e` — then `A` is an almost inner Rickart algebra
(`IsAlmostInnerRickart S N`) for any subalgebras `S, N`. -/
theorem isAlmostInnerRickart_of_innerRJ {F A : Type*} [CommRing F] [Invertible (2 : F)]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (S N : NonUnitalSubalgebra F A)
    (hInner : ∀ a : A, ∃ e : A, IsIdempotentElem e ∧
      {x : NormSymAlg F A | CommJordan.quadOp F (NormSymAlg.toNormSym F a) x = 0} =
        Set.range (CommJordan.quadOp F (NormSymAlg.toNormSym F e))) :
    IsAlmostInnerRickart S N := by
  rw [isAlmostInnerRickart_iff]
  intro x
  obtain ⟨e, heid, heq⟩ := hInner x
  refine ⟨e, heid, ?_⟩
  ext y
  have hy_iff := Set.ext_iff.mp heq (NormSymAlg.toNormSym F y)
  simp only [Set.mem_ofPred_eq, Set.mem_range, quadOp_normSymAlg] at hy_iff
  have hzero : NormSymAlg.toNormSym F (x * y * x) = 0 ↔ x * y * x = 0 :=
    ⟨fun h ↦ by simpa using congrArg NormSymAlg.ofNormSym h,
      fun h ↦ by rw [h, NormSymAlg.toNormSym_zero]⟩
  have hrange : (∃ u : NormSymAlg F A,
      CommJordan.quadOp F (NormSymAlg.toNormSym F e) u = NormSymAlg.toNormSym F y) ↔
      ∃ a : A, e * a * e = y := by
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨NormSymAlg.ofNormSym u, ?_⟩,
      fun ⟨a, ha⟩ ↦ ⟨NormSymAlg.toNormSym F a, ?_⟩⟩
    · rw [← NormSymAlg.toNormSym_ofNormSym u, quadOp_normSymAlg] at hu
      simpa using congrArg NormSymAlg.ofNormSym hu
    · rw [quadOp_normSymAlg, ha]
  simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hrange.mp (hy_iff.mp (hzero.mpr hx)), hy⟩,
    fun ⟨hp, hy⟩ ↦ ⟨hzero.mp (hy_iff.mpr (hrange.mpr hp)), hy⟩⟩

/-- Canonical `F`-linear equivalence `A ≃ₗ[F] Aˢʸᵐ` sending `a ↦ SymAlg.sym a` for unital `A`. -/
@[nolint defsWithUnderscore]
def symLinearEquiv (F A : Type*) [Semiring F] [AddCommMonoid A] [Module F A] : A ≃ₗ[F] Aˢʸᵐ :=
  { toFun := SymAlg.sym, invFun := SymAlg.unsym, left_inv := SymAlg.unsym_sym,
    right_inv := SymAlg.sym_unsym, map_add' := SymAlg.sym_add, map_smul' := SymAlg.sym_smul }

/-- Definitional unfolding of `symLinearEquiv`. -/
theorem symLinearEquiv_def (F A : Type*) [Semiring F] [AddCommMonoid A] [Module F A] :
    symLinearEquiv F A =
      { toFun := SymAlg.sym, invFun := SymAlg.unsym, left_inv := SymAlg.unsym_sym,
        right_inv := SymAlg.sym_unsym, map_add' := SymAlg.sym_add,
        map_smul' := SymAlg.sym_smul } := by rfl

/-- Evaluation of `symLinearEquiv`. -/
@[simp, grind =]
theorem symLinearEquiv_apply (F A : Type*) [Semiring F] [AddCommMonoid A] [Module F A] (a : A) :
    symLinearEquiv F A a = SymAlg.sym a := by rfl

/-- Evaluation of `(symLinearEquiv F A).symm`. -/
@[simp, grind =]
theorem symLinearEquiv_symm_apply (F A : Type*) [Semiring F] [AddCommMonoid A] [Module F A]
    (x : Aˢʸᵐ) : (symLinearEquiv F A).symm x = SymAlg.unsym x := by rfl

private theorem normSymAlgSMulComm {F A : Type*} [CommRing F] [Invertible (2 : F)] [Ring A]
    [Algebra F A] :
    @SMulCommClass F (NormSymAlg F A) (NormSymAlg F A)
      (@NormSymAlg.instSMul F A F Algebra.toSMul) instSMulOfMul :=
  ⟨fun r x y ↦ NormSymAlg.ext <| by
    let _ : IsScalarTower F A A := IsScalarTower.right
    let _ : SMulCommClass F A A := Algebra.to_smulCommClass
    change r • NormSymAlg.ofNormSym (x * y) = NormSymAlg.ofNormSym (x * (r • y))
    rw [NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_smul,
      smul_mul_assoc, mul_smul_comm, ← smul_add, smul_smul, smul_smul, mul_comm r (⅟(2 : F))]⟩

private theorem isAlmostInnerRJJordan_normSym_of_symAlg {F A : Type*} [CommRing F]
    [Invertible (2 : F)] [Ring A] [Algebra F A] [Invertible (2 : A)]
    {S N : NonUnitalSubalgebra F A}
    (hRJ : IsAlmostInnerRJJordan (F := F) (J := Aˢʸᵐ)
      (S.toSubmodule.map (symLinearEquiv F A).toLinearMap)
      (N.toSubmodule.map (symLinearEquiv F A).toLinearMap)) :
    let _ : IsScalarTower F A A := IsScalarTower.right
    let _ : SMulCommClass F A A := Algebra.to_smulCommClass
    let _ : IsScalarTower F (NormSymAlg F A) (NormSymAlg F A) :=
      @NormSymAlg.instIsScalarTower F A _ _ _ Algebra.toModule IsScalarTower.right
        Algebra.to_smulCommClass
    @IsAlmostInnerRJJordan F (NormSymAlg F A) _
      (@NormSymAlg.instNonUnitalNonAssocCommRing F A _ _ _ Algebra.toModule)
      (@NormSymAlg.instModule F A F _ _ Algebra.toModule)
      normSymAlgSMulComm
      (S.toSubmodule.map (NormSymAlg.linearEquiv F).toLinearMap)
      (N.toSubmodule.map (NormSymAlg.linearEquiv F).toLinearMap) := by
  let _ : IsScalarTower F A A := IsScalarTower.right
  let _ : SMulCommClass F A A := Algebra.to_smulCommClass
  let _ : SMulCommClass F (NormSymAlg F A) (NormSymAlg F A) := normSymAlgSMulComm
  let e := NormSymAlg.ringEquivSymAlg F (A := A)
  have hmem_map : ∀ {T : NonUnitalSubalgebra F A} {x : NormSymAlg F A},
      e x ∈ T.toSubmodule.map (symLinearEquiv F A).toLinearMap ↔
        x ∈ T.toSubmodule.map (NormSymAlg.linearEquiv F).toLinearMap := by
    intro T x
    rw [← NormSymAlg.toNormSym_ofNormSym (R := F) x, normSym_mem_map_toSubmodule_iff]
    simp only [e, NormSymAlg.ringEquivSymAlg_apply, NormSymAlg.ofNormSym_toNormSym,
      Submodule.mem_map, LinearEquiv.coe_coe, symLinearEquiv_apply, SymAlg.sym_inj,
      exists_eq_right, NonUnitalSubalgebra.mem_toSubmodule]
  have hsq_map : ∀ {T : NonUnitalSubalgebra F A} {x : NormSymAlg F A},
      e x ∈ sqSet (T.toSubmodule.map (symLinearEquiv F A).toLinearMap : Set Aˢʸᵐ) ↔
        x ∈ sqSet (T.toSubmodule.map (NormSymAlg.linearEquiv F).toLinearMap :
          Set (NormSymAlg F A)) := by
    intro T x
    simp only [mem_sqSet_iff, SetLike.mem_coe]
    refine ⟨fun ⟨u, hu, hu2⟩ ↦ ⟨e.symm u, hmem_map.mp (by simpa using hu),
        e.injective (by rw [map_mul, e.apply_symm_apply, hu2])⟩,
      fun ⟨u, hu, hu2⟩ ↦ ⟨e u, hmem_map.mpr hu, by rw [← map_mul, hu2]⟩⟩
  have hquad_e : ∀ u v : NormSymAlg F A,
      e (CommJordan.quadOp F u v) = CommJordan.quadOp F (e u) (e v) := by
    intro u v
    rw [← NormSymAlg.toNormSym_ofNormSym (R := F) u,
      ← NormSymAlg.toNormSym_ofNormSym (R := F) v, quadOp_normSymAlg]
    simp only [e, NormSymAlg.ringEquivSymAlg_apply, NormSymAlg.ofNormSym_toNormSym,
      CommJordan.quadOp_sym]
  rw [isAlmostInnerRJJordan_iff]
  intro a
  obtain ⟨f, hfS, hf_id, heq⟩ := (isAlmostInnerRJJordan_iff.mp hRJ) (e a)
  refine ⟨e.symm f, hmem_map.mp (by simpa using hfS),
    by rw [isIdempotentElem_iff, ← map_mul, hf_id.eq], ?_⟩
  ext x
  have hx_iff := Set.ext_iff.mp heq (e x)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_range,
    hsq_map] at hx_iff ⊢
  have h0 : CommJordan.quadOp F a x = 0 ↔ CommJordan.quadOp F (e a) (e x) = 0 := by
    rw [← hquad_e]; exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ e.injective (by rwa [map_zero])⟩
  have hr : (∃ u : NormSymAlg F A, CommJordan.quadOp F (e.symm f) u = x) ↔
      ∃ v : Aˢʸᵐ, CommJordan.quadOp F f v = e x := by
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨e u, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨e.symm v, ?_⟩⟩
    · have := congrArg e hu; rwa [hquad_e, e.apply_symm_apply] at this
    · apply e.injective; rw [hquad_e, e.apply_symm_apply, e.apply_symm_apply, hv]
  exact ⟨fun ⟨hx0, hxs⟩ ↦ ⟨hr.mpr (hx_iff.mp ⟨h0.mp hx0, hxs⟩).1, hxs⟩,
    fun ⟨hxr, hxs⟩ ↦ ⟨h0.mpr (hx_iff.mpr ⟨hr.mp hxr, hxs⟩).1, hxs⟩⟩

/-- Unital `SymAlg` specialization of `isAlmostInnerRickart_of_isAlmostInnerRJJordan`. -/
theorem isAlmostInnerRickart_of_isAlmostInnerRJJordan_symAlg {F A : Type*} [CommRing F]
    [Invertible (2 : F)] [Ring A] [Algebra F A] [Invertible (2 : A)]
    {S N : NonUnitalSubalgebra F A}
    (hRJ : IsAlmostInnerRJJordan (F := F) (J := Aˢʸᵐ)
      (S.toSubmodule.map (symLinearEquiv F A).toLinearMap)
      (N.toSubmodule.map (symLinearEquiv F A).toLinearMap)) :
    SatisfiesExistentialConditionB S N ∧ IsAlmostInnerRickart S N := by
  let _ : IsScalarTower F A A := IsScalarTower.right
  let _ : SMulCommClass F A A := Algebra.to_smulCommClass
  let _ : SMulCommClass F (NormSymAlg F A) (NormSymAlg F A) := normSymAlgSMulComm
  exact isAlmostInnerRickart_of_isAlmostInnerRJJordan (isAlmostInnerRJJordan_normSym_of_symAlg hRJ)

/-- Unital `SymAlg` specialization of `isAlmostInnerRickart_of_innerRJ`. -/
theorem isAlmostInnerRickart_of_innerRJ_symAlg {F A : Type*} [CommRing F] [Invertible (2 : F)]
    [Ring A] [Algebra F A] [Invertible (2 : A)] (S N : NonUnitalSubalgebra F A)
    (hInner : ∀ a : A, ∃ e : A, IsIdempotentElem e ∧
      {x : Aˢʸᵐ | CommJordan.quadOp F (SymAlg.sym a) x = 0} =
        Set.range (CommJordan.quadOp F (SymAlg.sym e))) :
    IsAlmostInnerRickart S N := by
  let _ : IsScalarTower F A A := IsScalarTower.right
  let _ : SMulCommClass F A A := Algebra.to_smulCommClass
  let _ : SMulCommClass F (NormSymAlg F A) (NormSymAlg F A) := normSymAlgSMulComm
  refine isAlmostInnerRickart_of_innerRJ S N fun a ↦ ?_
  obtain ⟨e, heid, heq⟩ := hInner a
  refine ⟨e, heid, ?_⟩
  let eqv := NormSymAlg.ringEquivSymAlg F (A := A)
  ext x
  have hx := Set.ext_iff.mp heq (eqv x)
  simp only [Set.mem_ofPred_eq, Set.mem_range] at hx ⊢
  have hx' : CommJordan.quadOp F (SymAlg.sym a) (eqv x) = 0 ↔
      ∃ v : Aˢʸᵐ, CommJordan.quadOp F (SymAlg.sym e) v = eqv x := hx
  have h1 : CommJordan.quadOp F (NormSymAlg.toNormSym F a) x = 0 ↔
      CommJordan.quadOp F (SymAlg.sym a) (eqv x) = 0 := by
    rw [← NormSymAlg.toNormSym_ofNormSym (R := F) x, quadOp_normSymAlg]
    simp only [eqv, NormSymAlg.ringEquivSymAlg_apply, NormSymAlg.ofNormSym_toNormSym,
      CommJordan.quadOp_sym]
    exact ⟨fun h ↦ by
        have h0 : a * NormSymAlg.ofNormSym x * a = 0 := by
          simpa using congrArg NormSymAlg.ofNormSym h
        rw [h0, SymAlg.sym_zero],
      fun h ↦ by simpa [NormSymAlg.ext_iff] using SymAlg.sym_inj.mp h⟩
  have h2 : (∃ v : Aˢʸᵐ, CommJordan.quadOp F (SymAlg.sym e) v = eqv x) ↔
      ∃ u : NormSymAlg F A, CommJordan.quadOp F (NormSymAlg.toNormSym F e) u = x := by
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨eqv.symm v, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨eqv u, ?_⟩⟩
    · simp only [eqv, NormSymAlg.ringEquivSymAlg_symm_apply]
      rw [← NormSymAlg.toNormSym_ofNormSym (R := F) (NormSymAlg.toNormSym F (SymAlg.unsym v)),
        quadOp_normSymAlg, NormSymAlg.ofNormSym_toNormSym]
      rw [← SymAlg.sym_unsym (α := A) v, CommJordan.quadOp_sym] at hv
      have h' : e * SymAlg.unsym v * e = NormSymAlg.ofNormSym x := SymAlg.sym_inj.mp hv
      exact NormSymAlg.ext (by simpa [NormSymAlg.ofNormSym_toNormSym] using h')
    · simp only [eqv, NormSymAlg.ringEquivSymAlg_apply]
      rw [← NormSymAlg.toNormSym_ofNormSym (R := F) u, quadOp_normSymAlg] at hu
      have h' : e * NormSymAlg.ofNormSym u * e = NormSymAlg.ofNormSym x := by
        simpa using congrArg NormSymAlg.ofNormSym hu
      change CommJordan.quadOp F (SymAlg.sym e) (SymAlg.sym (NormSymAlg.ofNormSym u)) =
        SymAlg.sym (NormSymAlg.ofNormSym x)
      rw [CommJordan.quadOp_sym, h']
  exact h1.trans (hx'.trans h2)

end Example1

/-! ### 2. Example 2 (a)–(d): `2k × 2k` Real Matrix Subalgebras -/

section Example2

/-- The elementary matrix unit `e_{2i, 2i+1}` (corresponding to `e_{2i-1, 2i}` in 1-based
indexing) in `M_{2k}(ℝ)`. -/
@[nolint defsWithUnderscore]
def example2aUnit (k : ℕ) (i : Fin k) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.single ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩ 1

/-- Definitional unfolding of `example2aUnit`. -/
theorem example2aUnit_def (k : ℕ) (i : Fin k) :
    example2aUnit k i = Matrix.single ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩ 1 := by
  rfl

/-- The elementary matrix unit `e_{2i+1, 2i}` (corresponding to `e_{2i, 2i-1}` in 1-based
indexing) in `M_{2k}(ℝ)`. -/
@[nolint defsWithUnderscore]
def example2bUnit (k : ℕ) (i : Fin k) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.single ⟨2 * i.val + 1, by omega⟩ ⟨2 * i.val, by omega⟩ 1

/-- Definitional unfolding of `example2bUnit`. -/
theorem example2bUnit_def (k : ℕ) (i : Fin k) :
    example2bUnit k i = Matrix.single ⟨2 * i.val + 1, by omega⟩ ⟨2 * i.val, by omega⟩ 1 := by
  rfl

/-- Transpose of `example2aUnit k i` is `example2bUnit k i`. -/
@[simp] theorem transpose_example2aUnit (k : ℕ) (i : Fin k) :
    (example2aUnit k i)ᵀ = example2bUnit k i := by
  simp [example2aUnit, example2bUnit, Matrix.transpose_single]

/-- Transpose of `example2bUnit k i` is `example2aUnit k i`. -/
@[simp] theorem transpose_example2bUnit (k : ℕ) (i : Fin k) :
    (example2bUnit k i)ᵀ = example2aUnit k i := by
  simp [example2aUnit, example2bUnit, Matrix.transpose_single]

/-- Pairwise products of `example2aUnit` vanish. -/
@[simp] theorem example2aUnit_mul_example2aUnit (k : ℕ) (i j : Fin k) :
    example2aUnit k i * example2aUnit k j = 0 := by
  apply Matrix.single_mul_single_of_ne; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega

/-- Pairwise products of `example2bUnit` vanish. -/
@[simp] theorem example2bUnit_mul_example2bUnit (k : ℕ) (i j : Fin k) :
    example2bUnit k i * example2bUnit k j = 0 := by
  apply Matrix.single_mul_single_of_ne; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega

/-- Submodule of `M_{2k}(ℝ)` spanned by `{e_{2i, 2i+1} | i : Fin k}`. -/
@[nolint defsWithUnderscore]
def example2aNilSubmodule (k : ℕ) : Submodule ℝ (Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) :=
  Submodule.span ℝ (Set.range (example2aUnit k))

/-- Submodule of `M_{2k}(ℝ)` spanned by `{e_{2i+1, 2i} | i : Fin k}`. -/
@[nolint defsWithUnderscore]
def example2bNilSubmodule (k : ℕ) : Submodule ℝ (Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) :=
  Submodule.span ℝ (Set.range (example2bUnit k))

private theorem mem_span_single_support {k : ℕ} {r c : Fin k → ℕ}
    {hr : ∀ i, r i < 2 * k} {hc : ∀ i, c i < 2 * k} {M : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    (hM : M ∈ Submodule.span ℝ (Set.range fun i ↦
      (Matrix.single ⟨r i, hr i⟩ ⟨c i, hc i⟩ (1 : ℝ)))) {a b : Fin (2 * k)} (hab : M a b ≠ 0) :
    ∃ i : Fin k, a.val = r i ∧ b.val = c i := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      by_cases hij : (⟨r i, hr i⟩ : Fin (2 * k)) = a ∧ (⟨c i, hc i⟩ : Fin (2 * k)) = b
      · exact ⟨i, congrArg Fin.val hij.1.symm, congrArg Fin.val hij.2.symm⟩
      · exact False.elim (hab (Matrix.single_apply_of_ne _ _ _ _ _ hij))
  | zero => exact False.elim (hab rfl)
  | add x y _ _ ihx ihy =>
      rw [Matrix.add_apply] at hab
      by_cases hx0 : x a b = 0
      · rw [hx0, zero_add] at hab; exact ihy hab
      · exact ihx hx0
  | smul r x _ ihx =>
      rw [Matrix.smul_apply, smul_eq_mul] at hab; exact ihx (right_ne_zero_of_mul hab)

private theorem mem_example2aNilSubmodule_support {k : ℕ}
    {M : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} (hM : M ∈ example2aNilSubmodule k)
    {a b : Fin (2 * k)} (hab : M a b ≠ 0) :
    ∃ i : Fin k, a.val = 2 * i.val ∧ b.val = 2 * i.val + 1 :=
  mem_span_single_support (hr := fun i ↦ by omega) (hc := fun i ↦ by omega) hM hab

private theorem mem_example2bNilSubmodule_support {k : ℕ}
    {M : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} (hM : M ∈ example2bNilSubmodule k)
    {a b : Fin (2 * k)} (hab : M a b ≠ 0) :
    ∃ i : Fin k, a.val = 2 * i.val + 1 ∧ b.val = 2 * i.val :=
  mem_span_single_support (hr := fun i ↦ by omega) (hc := fun i ↦ by omega) hM hab

private theorem matrix_mul_eq_zero_of_disjoint_support {n : Type*} [Fintype n]
    {M N : Matrix n n ℝ} (hdisj : ∀ a c b, M a c ≠ 0 → N c b ≠ 0 → False) : M * N = 0 := by
  ext a b; rw [Matrix.mul_apply, Matrix.zero_apply]; apply Finset.sum_eq_zero; intro c _
  by_cases hMc : M a c = 0
  · rw [hMc, zero_mul]
  · by_cases hNc : N c b = 0
    · rw [hNc, mul_zero]
    · exact False.elim (hdisj a c b hMc hNc)

private theorem example2aNilSubmodule_mul_eq_zero {k : ℕ}
    {M N : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    (hM : M ∈ example2aNilSubmodule k) (hN : N ∈ example2aNilSubmodule k) : M * N = 0 :=
  matrix_mul_eq_zero_of_disjoint_support fun _ _ _ hMc hNc ↦ by
    obtain ⟨i, _, hc1⟩ := mem_example2aNilSubmodule_support hM hMc
    obtain ⟨j, hc2, _⟩ := mem_example2aNilSubmodule_support hN hNc; omega

private theorem example2bNilSubmodule_mul_eq_zero {k : ℕ}
    {M N : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    (hM : M ∈ example2bNilSubmodule k) (hN : N ∈ example2bNilSubmodule k) : M * N = 0 :=
  matrix_mul_eq_zero_of_disjoint_support fun _ _ _ hMc hNc ↦ by
    obtain ⟨i, _, hc1⟩ := mem_example2bNilSubmodule_support hM hMc
    obtain ⟨j, hc2, _⟩ := mem_example2bNilSubmodule_support hN hNc; omega

private theorem spanOne_mul_formula {M : Type*} [Ring M] [Algebra ℝ M]
    (r s : ℝ) (n₁ n₂ : M) (hmul0 : n₁ * n₂ = 0) :
    (r • (1 : M) + n₁) * (s • 1 + n₂) = (r * s) • 1 + (r • n₂ + s • n₁) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hmul0, add_zero]
  module

private theorem mem_span_one_sup_iff {M : Type*} [Ring M] [Algebra ℝ M] (P : Submodule ℝ M)
    (x : M) :
    x ∈ (Submodule.span ℝ ({(1 : M)} : Set M) ⊔ P) ↔ ∃ (r : ℝ) (n : M), n ∈ P ∧ x = r • 1 + n := by
  rw [Submodule.mem_sup]
  refine ⟨fun ⟨s, hs, n, hn, hx⟩ ↦ ?_,
    fun ⟨r, n, hn, hx⟩ ↦ ⟨r • 1, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩, n, hn, hx.symm⟩⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hs; exact ⟨r, n, hn, hx.symm⟩

private def unitalSpanOneSup {M : Type*} [Ring M] [Algebra ℝ M] (P : Submodule ℝ M)
    (hP : ∀ x ∈ P, ∀ y ∈ P, x * y = 0) : NonUnitalSubalgebra ℝ M :=
  (Submodule.span ℝ ({(1 : M)} : Set M) ⊔ P).toNonUnitalSubalgebra (by
    intro x y hx hy
    obtain ⟨r, n₁, hn₁, rfl⟩ := (mem_span_one_sup_iff P x).mp hx
    obtain ⟨s, n₂, hn₂, rfl⟩ := (mem_span_one_sup_iff P y).mp hy
    rw [mem_span_one_sup_iff]
    exact ⟨r * s, r • n₂ + s • n₁, add_mem (Submodule.smul_mem P r hn₂)
      (Submodule.smul_mem P s hn₁), spanOne_mul_formula r s n₁ n₂ (hP n₁ hn₁ n₂ hn₂)⟩)

/-- **Example 2(a)**: The associative subalgebra `ℝ • 1 + ∑_{i=1}^k ℝ e_{2i-1, 2i}`
of `M_{2k}(ℝ)`. -/
@[nolint defsWithUnderscore]
def example2aSubalg (k : ℕ) : NonUnitalSubalgebra ℝ (Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) :=
  unitalSpanOneSup (example2aNilSubmodule k)
    (fun _ hx _ hy ↦ example2aNilSubmodule_mul_eq_zero hx hy)

/-- **Example 2(b)**: The associative subalgebra `ℝ • 1 + ∑_{i=1}^k ℝ e_{2i, 2i-1}`
of `M_{2k}(ℝ)`. -/
@[nolint defsWithUnderscore]
def example2bSubalg (k : ℕ) : NonUnitalSubalgebra ℝ (Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) :=
  unitalSpanOneSup (example2bNilSubmodule k)
    (fun _ hx _ hy ↦ example2bNilSubmodule_mul_eq_zero hx hy)

/-- **Example 2(c)**: The strictly nilpotent associative subalgebra `∑_{i=1}^k ℝ e_{2i-1, 2i}`
of `M_{2k}(ℝ)`. -/
@[nolint defsWithUnderscore]
def example2cSubalg (k : ℕ) : NonUnitalSubalgebra ℝ (Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) :=
  (example2aNilSubmodule k).toNonUnitalSubalgebra
    (fun _ _ hx hy ↦ by rw [example2aNilSubmodule_mul_eq_zero hx hy]; exact zero_mem _)

/-- **Example 2(d)**: The strictly nilpotent associative subalgebra `∑_{i=1}^k ℝ e_{2i, 2i-1}`
of `M_{2k}(ℝ)`. -/
@[nolint defsWithUnderscore]
def example2dSubalg (k : ℕ) : NonUnitalSubalgebra ℝ (Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) :=
  (example2bNilSubmodule k).toNonUnitalSubalgebra
    (fun _ _ hx hy ↦ by rw [example2bNilSubmodule_mul_eq_zero hx hy]; exact zero_mem _)

/-- Membership in `example2aSubalg k`. -/
@[simp, grind =]
theorem mem_example2aSubalg_iff {k : ℕ} {x : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} :
    x ∈ example2aSubalg k ↔
      ∃ (r : ℝ) (n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ),
        n ∈ example2aNilSubmodule k ∧ x = r • 1 + n := mem_span_one_sup_iff _ x

/-- Membership in `example2bSubalg k`. -/
@[simp, grind =]
theorem mem_example2bSubalg_iff {k : ℕ} {x : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} :
    x ∈ example2bSubalg k ↔
      ∃ (r : ℝ) (n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ),
        n ∈ example2bNilSubmodule k ∧ x = r • 1 + n := mem_span_one_sup_iff _ x

/-- Membership in `example2cSubalg k`. -/
@[simp, grind =]
theorem mem_example2cSubalg_iff {k : ℕ} {x : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} :
    x ∈ example2cSubalg k ↔ x ∈ example2aNilSubmodule k := by rfl

/-- Membership in `example2dSubalg k`. -/
@[simp, grind =]
theorem mem_example2dSubalg_iff {k : ℕ} {x : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} :
    x ∈ example2dSubalg k ↔ x ∈ example2bNilSubmodule k := by rfl

private def spanOneInSubalg {M : Type*} [Ring M] [Algebra ℝ M] (A : NonUnitalSubalgebra ℝ M)
    (h1 : (1 : M) ∈ A) : NonUnitalSubalgebra ℝ A :=
  (Submodule.span ℝ ({(⟨1, h1⟩ : A)} : Set A)).toNonUnitalSubalgebra (by
    intro x y hx hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine Submodule.mem_span_singleton.mpr ⟨r * s, Subtype.ext ?_⟩
    change (r * s) • (1 : M) = (r • (1 : M)) * (s • (1 : M))
    rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul])

private def idealInSubalg {M : Type*} [Ring M] [Algebra ℝ M] (P : Submodule ℝ M)
    (hP : ∀ x ∈ P, ∀ y ∈ P, x * y = 0) (A : NonUnitalSubalgebra ℝ M) : NonUnitalSubalgebra ℝ A :=
  (P.comap A.toSubmodule.subtype).toNonUnitalSubalgebra (by
    intro x y hx hy; change ((x * y : A) : M) ∈ P
    rw [NonUnitalSubsemiring.coe_mul, hP x hx y hy]; exact zero_mem P)

/-- The one-dimensional semisimple subalgebra `ℝ • 1` inside `example2aSubalg k`. -/
@[nolint defsWithUnderscore]
def example2aCenter (k : ℕ) : NonUnitalSubalgebra ℝ (example2aSubalg k) :=
  spanOneInSubalg (example2aSubalg k) (mem_example2aSubalg_iff.mpr ⟨1, 0, zero_mem _, by simp⟩)

/-- The nilpotent two-sided ideal `∑_{i=1}^k ℝ e_{2i-1, 2i}` inside `example2aSubalg k`. -/
@[nolint defsWithUnderscore]
def example2aNil (k : ℕ) : NonUnitalSubalgebra ℝ (example2aSubalg k) :=
  idealInSubalg (example2aNilSubmodule k)
    (fun _ hx _ hy ↦ example2aNilSubmodule_mul_eq_zero hx hy) (example2aSubalg k)

/-- The one-dimensional semisimple subalgebra `ℝ • 1` inside `example2bSubalg k`. -/
@[nolint defsWithUnderscore]
def example2bCenter (k : ℕ) : NonUnitalSubalgebra ℝ (example2bSubalg k) :=
  spanOneInSubalg (example2bSubalg k) (mem_example2bSubalg_iff.mpr ⟨1, 0, zero_mem _, by simp⟩)

/-- The nilpotent two-sided ideal `∑_{i=1}^k ℝ e_{2i, 2i-1}` inside `example2bSubalg k`. -/
@[nolint defsWithUnderscore]
def example2bNil (k : ℕ) : NonUnitalSubalgebra ℝ (example2bSubalg k) :=
  idealInSubalg (example2bNilSubmodule k)
    (fun _ hx _ hy ↦ example2bNilSubmodule_mul_eq_zero hx hy) (example2bSubalg k)

private theorem unitalSpanOneSup_isComm {M : Type*} [Ring M] [Algebra ℝ M] (P : Submodule ℝ M)
    (hP : ∀ x ∈ P, ∀ y ∈ P, x * y = 0) :
    ∀ x ∈ unitalSpanOneSup P hP, ∀ y ∈ unitalSpanOneSup P hP, x * y = y * x := by
  intro x hx y hy
  obtain ⟨r, n₁, hn₁, rfl⟩ := (mem_span_one_sup_iff P x).mp hx
  obtain ⟨s, n₂, hn₂, rfl⟩ := (mem_span_one_sup_iff P y).mp hy
  rw [spanOne_mul_formula r s n₁ n₂ (hP n₁ hn₁ n₂ hn₂),
    spanOne_mul_formula s r n₂ n₁ (hP n₂ hn₂ n₁ hn₁), mul_comm r s, add_comm (r • n₂)]

/-- `example2aSubalg k` is commutative (`x * y = y * x` for all `x, y ∈ example2aSubalg k`). -/
theorem example2aSubalg_isComm (k : ℕ) :
    ∀ x ∈ example2aSubalg k, ∀ y ∈ example2aSubalg k, x * y = y * x := unitalSpanOneSup_isComm _ _

/-- `example2bSubalg k` is commutative (`x * y = y * x` for all `x, y ∈ example2bSubalg k`). -/
theorem example2bSubalg_isComm (k : ℕ) :
    ∀ x ∈ example2bSubalg k, ∀ y ∈ example2bSubalg k, x * y = y * x := unitalSpanOneSup_isComm _ _

private theorem not_mem_span_one_sup_of_entry {k : ℕ}
    {P : Submodule ℝ (Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)}
    {M : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    {p q : Fin (2 * k)} (hM00 : M p p = 0) (hMpq : M p q ≠ 0)
    (hP : ∀ n ∈ P, n p p = 0 ∧ n p q = 0) :
    M ∉ Submodule.span ℝ ({(1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)} : Set _) ⊔ P := by
  rw [mem_span_one_sup_iff]; rintro ⟨r, n, hn, heq⟩
  have h1 := congrFun (congrFun heq p) p
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    hM00, (hP n hn).1, add_zero] at h1; subst h1
  have h2 := congrFun (congrFun heq p) q
  simp only [Matrix.add_apply, zero_smul, Matrix.zero_apply, zero_add, (hP n hn).2] at h2
  exact hMpq h2

/-- For `k ≥ 1`, `example2aSubalg k` is not closed under matrix transpose (hence not a
`$*$`-subalgebra of `M_{2k}(ℝ)`). -/
theorem example2aSubalg_not_transpose_closed {k : ℕ} (hk : 1 ≤ k) :
    ∃ a ∈ example2aSubalg k, aᵀ ∉ example2aSubalg k := by
  refine ⟨example2aUnit k ⟨0, hk⟩, mem_example2aSubalg_iff.mpr
    ⟨0, example2aUnit k ⟨0, hk⟩, Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩, by simp⟩, ?_⟩
  rw [transpose_example2aUnit]
  exact not_mem_span_one_sup_of_entry (k := k) (p := ⟨1, by omega⟩) (q := ⟨0, by omega⟩)
    (by simp [example2bUnit, Fin.ext_iff]) (by simp [example2bUnit_def])
    (fun n hn ↦ ⟨by by_contra h; obtain ⟨_, ha, _⟩ := mem_example2aNilSubmodule_support hn h
                    exact absurd (congrArg (· % 2) ha) (by simp),
                 by by_contra h; obtain ⟨_, ha, _⟩ := mem_example2aNilSubmodule_support hn h
                    exact absurd (congrArg (· % 2) ha) (by simp)⟩)

/-- For `k ≥ 1`, `example2bSubalg k` is not closed under matrix transpose. -/
theorem example2bSubalg_not_transpose_closed {k : ℕ} (hk : 1 ≤ k) :
    ∃ a ∈ example2bSubalg k, aᵀ ∉ example2bSubalg k := by
  refine ⟨example2bUnit k ⟨0, hk⟩, mem_example2bSubalg_iff.mpr
    ⟨0, example2bUnit k ⟨0, hk⟩, Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩, by simp⟩, ?_⟩
  rw [transpose_example2bUnit]
  exact not_mem_span_one_sup_of_entry (k := k) (p := ⟨0, by omega⟩) (q := ⟨1, by omega⟩)
    (by simp [example2aUnit, Fin.ext_iff]) (by simp [example2aUnit_def])
    (fun n hn ↦ ⟨by by_contra h; obtain ⟨_, ha, _⟩ := mem_example2bNilSubmodule_support hn h
                    exact absurd (congrArg (· % 2) ha) (by simp),
                 by by_contra h; obtain ⟨_, ha, _⟩ := mem_example2bNilSubmodule_support hn h
                    exact absurd (congrArg (· % 2) ha) (by simp)⟩)

private theorem example2_unital_properties (k : ℕ)
    (P : Submodule ℝ (Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ))
    (hPmul : ∀ x ∈ P, ∀ y ∈ P, x * y = 0)
    (hP00 : ∀ (hk : 1 ≤ k), ∀ n ∈ P, n ⟨0, by omega⟩ ⟨0, by omega⟩ = 0) :
    let A := unitalSpanOneSup P hPmul
    let S := spanOneInSubalg A ((mem_span_one_sup_iff P 1).mpr ⟨1, 0, zero_mem _, by simp⟩)
    let N := idealInSubalg P hPmul A
    IsCompl S.toSubmodule N.toSubmodule ∧ IsTwoSided N ∧ IsNilpotentSubalg N ∧
    IsAlmostInnerRickart S N ∧ SatisfiesExistentialConditionB S N ∧ SatisfiesConditionB S N := by
  intro A S N
  let u : A := ⟨1, (mem_span_one_sup_iff P 1).mpr ⟨1, 0, zero_mem _, by simp⟩⟩
  have hu_mul : ∀ x : A, u * x = x ∧ x * u = x := fun _ ↦
    ⟨Subtype.ext (one_mul _), Subtype.ext (mul_one _)⟩
  have hN_mul : ∀ x ∈ N, ∀ y ∈ N, x * y = 0 := fun x hx y hy ↦ Subtype.ext (hPmul x hx y hy)
  have hN2 : IsTwoSided N := by
    rw [isTwoSided_iff]; intro a x hx
    obtain ⟨r, n, hn, ha⟩ := (mem_span_one_sup_iff P a.1).mp a.2
    have hax : ((a * x : A) : Matrix _ _ ℝ) = r • x.1 := by
      rw [NonUnitalSubsemiring.coe_mul, ha, add_mul, smul_mul_assoc, one_mul, hPmul n hn x.1 hx,
        add_zero]
    have hxa : ((x * a : A) : Matrix _ _ ℝ) = r • x.1 := by
      rw [NonUnitalSubsemiring.coe_mul, ha, mul_add, mul_smul_comm, mul_one, hPmul x.1 hx n hn,
        add_zero]
    exact ⟨by change ((a * x : A) : Matrix _ _ ℝ) ∈ P; rw [hax]; exact Submodule.smul_mem P r hx,
      by change ((x * a : A) : Matrix _ _ ℝ) ∈ P; rw [hxa]; exact Submodule.smul_mem P r hx⟩
  have hNnil : IsNilpotentSubalg N := isNilpotentSubalg_iff.mpr
    ⟨1, fun f hf ↦ by rw [prodPow_succ, prodPow_zero]; exact hN_mul _ (hf 0) _ (hf 1)⟩
  have hdecomp : ∀ x : A, ∃ (r : ℝ) (n : A), n ∈ N ∧ x = r • u + n := by
    intro x; obtain ⟨r, n, hn, hx⟩ := (mem_span_one_sup_iff P x.1).mp x.2
    exact ⟨r, ⟨n, (mem_span_one_sup_iff P n).mpr ⟨0, n, hn, by simp⟩⟩, hn, Subtype.ext hx⟩
  have hcompl : IsCompl S.toSubmodule N.toSubmodule := by
    rw [isCompl_iff, disjoint_iff, Submodule.eq_bot_iff, codisjoint_iff, Submodule.eq_top_iff']
    refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
    · rw [Submodule.mem_inf] at hx; obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx.1
      by_cases hk : k = 0
      · subst hk; apply Subtype.ext; ext a; exact Fin.elim0 a
      · have h00 := hP00 (Nat.one_le_iff_ne_zero.mpr hk) x.1 hx.2
        have hxr : x.1 = r • (1 : Matrix _ _ ℝ) := (congrArg Subtype.val hr).symm
        rw [hxr, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
        subst h00; rw [← hr, zero_smul]
    · obtain ⟨r, n, hn, rfl⟩ := hdecomp x
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩) hn
  have hsq_eq : sqSet (S : Set A) ∪ sqSet (N : Set A) = {y : A | ∃ c : ℝ, (c ^ 2) • u = y} := by
    ext y; simp only [Set.mem_union, mem_sqSet_iff, SetLike.mem_coe, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim (fun ⟨s, hs, hs_eq⟩ ↦ ?_) (fun ⟨n, hn, hn_eq⟩ ↦ ⟨0, by
        rw [← hn_eq, hN_mul n hn n hn, sq, zero_mul, zero_smul]⟩),
      fun ⟨c, hc⟩ ↦ Or.inl ⟨c • u, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
        by rw [← hc, sq, smul_mul_assoc, mul_smul_comm, (hu_mul u).1, smul_smul]⟩⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
    exact ⟨c, by rw [← hs_eq, sq, smul_mul_assoc, mul_smul_comm, (hu_mul u).1, smul_smul]⟩
  have hEB : SatisfiesExistentialConditionB S N := by
    rw [satisfiesExistentialConditionB_iff]; intro x
    obtain ⟨r, n, hn, rfl⟩ := hdecomp x
    by_cases hr : r = 0
    · subst hr; refine ⟨u, Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩,
        by rw [isIdempotentElem_iff, (hu_mul u).1], ?_⟩
      ext y; simp only [Set.mem_inter_iff, hsq_eq, Set.mem_ofPred_eq,
        mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff]
      exact ⟨fun ⟨_, c, hc⟩ ↦ hc ▸ ⟨⟨(c ^ 2) • u, by rw [(hu_mul _).1, (hu_mul _).2]⟩, c, rfl⟩,
        fun ⟨_, c, hc⟩ ↦ hc ▸ ⟨by simp [smul_mul_assoc, mul_smul_comm, (hu_mul n).2,
          hN_mul n hn n hn], c, rfl⟩⟩
    · refine ⟨0, zero_mem _, by rw [isIdempotentElem_iff, zero_mul], ?_⟩
      ext y; simp only [Set.mem_inter_iff, hsq_eq, Set.mem_ofPred_eq,
        mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff, zero_mul]
      refine ⟨fun ⟨hxy, c, hc⟩ ↦ ?_, fun ⟨⟨_, hy⟩, c, hc⟩ ↦ by subst hy; exact ⟨by simp, c, hc⟩⟩
      subst hc
      have hcalc : (r • u + n) * ((c ^ 2) • u) * (r • u + n) =
          (c ^ 2 * r ^ 2) • u + (2 * c ^ 2 * r) • n := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (hu_mul _).1, (hu_mul _).2,
          hN_mul n hn n hn, add_zero]; module
      rw [hcalc] at hxy
      by_cases hk : k = 0
      · subst hk; have hu0 : u = 0 := Subtype.ext (by ext a; exact Fin.elim0 a)
        exact ⟨⟨0, by simp [hu0]⟩, 0, by simp [hu0]⟩
      · have h00 := congrFun (congrFun (congrArg Subtype.val hxy) ⟨0, by omega⟩) ⟨0, by omega⟩
        simp only [u, NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_smul,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          hP00 (Nat.one_le_iff_ne_zero.mpr hk) n.1 hn, mul_zero, add_zero] at h00
        rcases mul_eq_zero.mp h00 with hc2 | hr2
        · have hc := sq_eq_zero_iff.mp hc2; subst hc; exact ⟨⟨0, by simp⟩, 0, by simp⟩
        · exact False.elim (hr (sq_eq_zero_iff.mp hr2))
  have hCondB : SatisfiesConditionB S N := by
    rw [satisfiesConditionB_iff]; intro _ e he _
    obtain ⟨r, n, hn, rfl⟩ := hdecomp e
    have hid : (r ^ 2) • u + (2 * r) • n = r • u + n := by
      have hsq : (r • u + n) * (r • u + n) = (r ^ 2) • u + (2 * r) • n := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (hu_mul _).1, (hu_mul _).2,
          hN_mul n hn n hn, add_zero]; module
      rw [← hsq, he.eq]
    have hsub : (r ^ 2 - r) • u + (2 * r - 1) • n = 0 := by
      convert sub_eq_zero.mpr hid using 1; module
    have hinf : (r ^ 2 - r) • u ∈ S.toSubmodule ⊓ N.toSubmodule :=
      ⟨Submodule.mem_span_singleton.mpr ⟨r ^ 2 - r, rfl⟩, by
        rw [eq_neg_of_add_eq_zero_left hsub]; exact neg_mem (Submodule.smul_mem _ _ hn)⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hinf
    have hrem : (2 * r - 1) • n = 0 := by simpa [hinf] using hsub
    have hn0 : n = 0 := by
      by_cases hr0 : 2 * r - 1 = 0
      · have h0' : ((1 / 2 : ℝ) ^ 2 - 1 / 2) • u = 0 := by
          have hhalf : r = 1 / 2 := by linarith
          simpa [hhalf] using hinf
        by_cases hk : k = 0
        · subst hk; apply Subtype.ext; ext a; exact Fin.elim0 a
        · have h00 := congrFun (congrFun (congrArg Subtype.val h0') ⟨0, by omega⟩) ⟨0, by omega⟩
          simp [u] at h00; norm_num at h00
      · exact (smul_eq_zero.mp hrem).resolve_left hr0
    rw [hn0, add_zero]; exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
  exact ⟨hcompl, hN2, hNnil, hEB.isAlmostInnerRickart, hEB, hCondB⟩

private theorem example2_nil_properties (k : ℕ)
    (P : Submodule ℝ (Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ))
    (hPmul : ∀ x ∈ P, ∀ y ∈ P, x * y = 0) (hPne : 1 ≤ k → ∃ g ∈ P, g ≠ 0) :
    let A := P.toNonUnitalSubalgebra (fun _ _ hx hy ↦ by rw [hPmul _ hx _ hy]; exact zero_mem P)
    (∀ x y : A, x * y = 0) ∧ IsNilpotentAlg A ∧
    IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra ℝ A) ⊤ ∧
    SatisfiesExistentialConditionB (⊥ : NonUnitalSubalgebra ℝ A) ⊤ ∧
    (1 ≤ k → ¬ ∃ u : A, ∀ x : A, u * x = x) := by
  intro A
  have hmul0 : ∀ x y : A, x * y = 0 := fun x y ↦ Subtype.ext (hPmul x.1 x.2 y.1 y.2)
  have hEB := satisfiesExistentialConditionB_bot_top_of_mul_eq_zero (F := ℝ) hmul0
  refine ⟨hmul0, isNilpotentAlg_iff.mpr
      ⟨1, fun f ↦ by rw [prodPow_succ, prodPow_zero]; exact hmul0 (f 0) (f 1)⟩,
    hEB.isAlmostInnerRickart, hEB, fun hk ⟨u, hu⟩ ↦ ?_⟩
  obtain ⟨g, hgP, hg0⟩ := hPne hk
  have hug := congrArg Subtype.val (hu ⟨g, hgP⟩); rw [hmul0 u ⟨g, hgP⟩] at hug; exact hg0 hug.symm

/-- Properties of **Example 2(a)**: `example2aSubalg k` decomposes as `example2aCenter k ⊕
example2aNil k`, where `example2aNil k` is a nilpotent two-sided ideal, and `example2aSubalg k`
is an almost inner Rickart algebra satisfying both existential and universal Condition (B). -/
theorem example2a_properties (k : ℕ) :
    IsCompl (example2aCenter k).toSubmodule (example2aNil k).toSubmodule ∧
    IsTwoSided (example2aNil k) ∧ IsNilpotentSubalg (example2aNil k) ∧
    IsAlmostInnerRickart (example2aCenter k) (example2aNil k) ∧
    SatisfiesExistentialConditionB (example2aCenter k) (example2aNil k) ∧
    SatisfiesConditionB (example2aCenter k) (example2aNil k) :=
  example2_unital_properties k _ (fun _ hx _ hy ↦ example2aNilSubmodule_mul_eq_zero hx hy)
    (fun _ n hn ↦ by by_contra hne; obtain ⟨_, _, hb⟩ := mem_example2aNilSubmodule_support hn hne
                     exact absurd (congrArg (· % 2) hb) (by simp))

/-- Properties of **Example 2(b)**: `example2bSubalg k` decomposes as `example2bCenter k ⊕
example2bNil k`, where `example2bNil k` is a nilpotent two-sided ideal, and `example2bSubalg k`
is an almost inner Rickart algebra satisfying both existential and universal Condition (B). -/
theorem example2b_properties (k : ℕ) :
    IsCompl (example2bCenter k).toSubmodule (example2bNil k).toSubmodule ∧
    IsTwoSided (example2bNil k) ∧ IsNilpotentSubalg (example2bNil k) ∧
    IsAlmostInnerRickart (example2bCenter k) (example2bNil k) ∧
    SatisfiesExistentialConditionB (example2bCenter k) (example2bNil k) ∧
    SatisfiesConditionB (example2bCenter k) (example2bNil k) :=
  example2_unital_properties k _ (fun _ hx _ hy ↦ example2bNilSubmodule_mul_eq_zero hx hy)
    (fun _ n hn ↦ by by_contra hne; obtain ⟨_, ha, _⟩ := mem_example2bNilSubmodule_support hn hne
                     exact absurd (congrArg (· % 2) ha) (by simp))

/-- Properties of **Example 2(c)**: `example2cSubalg k` has trivial multiplication (`x * y = 0`),
is nilpotent and almost inner Rickart (`IsAlmostInnerRickart ⊥ ⊤`), and for `k ≥ 1` lacks a
multiplicative identity. -/
theorem example2c_properties (k : ℕ) :
    (∀ x y : example2cSubalg k, x * y = 0) ∧ IsNilpotentAlg (example2cSubalg k) ∧
    IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra ℝ (example2cSubalg k)) ⊤ ∧
    SatisfiesExistentialConditionB (⊥ : NonUnitalSubalgebra ℝ (example2cSubalg k)) ⊤ ∧
    (1 ≤ k → ¬ ∃ u : example2cSubalg k, ∀ x : example2cSubalg k, u * x = x) :=
  example2_nil_properties k _ (fun _ hx _ hy ↦ example2aNilSubmodule_mul_eq_zero hx hy)
    (fun hk ↦ ⟨example2aUnit k ⟨0, hk⟩, Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩, fun h ↦ by
      have h01 := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩; simp [example2aUnit] at h01⟩)

/-- Properties of **Example 2(d)**: `example2dSubalg k` has trivial multiplication (`x * y = 0`),
is nilpotent and almost inner Rickart (`IsAlmostInnerRickart ⊥ ⊤`), and for `k ≥ 1` lacks a
multiplicative identity. -/
theorem example2d_properties (k : ℕ) :
    (∀ x y : example2dSubalg k, x * y = 0) ∧ IsNilpotentAlg (example2dSubalg k) ∧
    IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra ℝ (example2dSubalg k)) ⊤ ∧
    SatisfiesExistentialConditionB (⊥ : NonUnitalSubalgebra ℝ (example2dSubalg k)) ⊤ ∧
    (1 ≤ k → ¬ ∃ u : example2dSubalg k, ∀ x : example2dSubalg k, u * x = x) :=
  example2_nil_properties k _ (fun _ hx _ hy ↦ example2bNilSubmodule_mul_eq_zero hx hy)
    (fun hk ↦ ⟨example2bUnit k ⟨0, hk⟩, Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩, fun h ↦ by
      have h10 := congrFun (congrFun h ⟨1, by omega⟩) ⟨0, by omega⟩; simp [example2bUnit] at h10⟩)

end Example2

/-! ### 3. Example 3: `(n + 1)`-Dimensional Commutative Algebra -/

section Example3

/-- Dimension formula `Module.finrank F (TrivSqZeroExt F (Fin n → F)) = n + 1` over a field `F`.
-/
theorem finrank_example3 (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (TrivSqZeroExt F (Fin n → F)) = n + 1 := by
  let e : TrivSqZeroExt F (Fin n → F) ≃ₗ[F] F × (Fin n → F) :=
    { toFun := fun x ↦ (x.fst, x.snd)
      invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun x ↦ by
        apply TrivSqZeroExt.ext <;> simp
      right_inv := fun p ↦ by
        ext <;> simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin, add_comm]

/-- The idempotent basis element `e` of `TrivSqZeroExt F (Fin n → F)`. -/
@[nolint defsWithUnderscore]
def example3Idem (F : Type*) [CommRing F] (n : ℕ) : TrivSqZeroExt F (Fin n → F) :=
  TrivSqZeroExt.inl 1

/-- Definitional unfolding of `example3Idem`. -/
theorem example3Idem_def (F : Type*) [CommRing F] (n : ℕ) :
    example3Idem F n = TrivSqZeroExt.inl 1 := by rfl

/-- The `i`-th nilpotent basis element `e_i` of `TrivSqZeroExt F (Fin n → F)`. -/
@[nolint defsWithUnderscore]
def example3NilGen (F : Type*) [CommRing F] (n : ℕ) (i : Fin n) :
    TrivSqZeroExt F (Fin n → F) :=
  TrivSqZeroExt.inr (Pi.single i 1)

/-- Definitional unfolding of `example3NilGen`. -/
theorem example3NilGen_def (F : Type*) [CommRing F] (n : ℕ) (i : Fin n) :
    example3NilGen F n i = TrivSqZeroExt.inr (Pi.single i 1) := by rfl

/-- The defining multiplication relations of **Example 3** on `TrivSqZeroExt F (Fin n → F)`:
`e * e = e`, `e * e_i = e_i`, `e_i * e = e_i`, and `e_i * e_j = 0`. -/
theorem example3_basis_mul (F : Type*) [CommRing F] (n : ℕ) (i j : Fin n) :
    example3Idem F n * example3Idem F n = example3Idem F n ∧
    example3Idem F n * example3NilGen F n i = example3NilGen F n i ∧
    example3NilGen F n i * example3Idem F n = example3NilGen F n i ∧
    example3NilGen F n i * example3NilGen F n j = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [example3Idem, example3NilGen]

/-- The one-dimensional semisimple subalgebra `F e` of `TrivSqZeroExt F (Fin n → F)`. -/
@[nolint defsWithUnderscore]
def example3Semisimple (F : Type*) [CommRing F] (n : ℕ) :
    NonUnitalSubalgebra F (TrivSqZeroExt F (Fin n → F)) where
  carrier := {x | x.snd = 0}
  mul_mem' {a b} ha hb := by
    have ha' : a.snd = 0 := ha; have hb' : b.snd = 0 := hb
    change (a * b).snd = 0; simp [TrivSqZeroExt.snd_mul, ha', hb']
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    have ha' : a.snd = 0 := ha; have hb' : b.snd = 0 := hb
    change (a + b).snd = 0; simp [ha', hb']
  smul_mem' c a ha := by
    have ha' : a.snd = 0 := ha
    change (c • a).snd = 0; simp [ha']

/-- The `n`-dimensional commutative nilpotent ideal `⨁_{i : Fin n} F e_i` of
`TrivSqZeroExt F (Fin n → F)`. -/
@[nolint defsWithUnderscore]
def example3Nil (F : Type*) [CommRing F] (n : ℕ) :
    NonUnitalSubalgebra F (TrivSqZeroExt F (Fin n → F)) where
  carrier := {x | x.fst = 0}
  mul_mem' {a b} ha _ := by
    have ha' : a.fst = 0 := ha
    change (a * b).fst = 0; simp [ha']
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    have ha' : a.fst = 0 := ha; have hb' : b.fst = 0 := hb
    change (a + b).fst = 0; simp [ha', hb']
  smul_mem' c a ha := by
    have ha' : a.fst = 0 := ha
    change (c • a).fst = 0; simp [ha']

/-- Membership in `example3Semisimple F n`. -/
@[simp, grind =]
theorem mem_example3Semisimple_iff {F : Type*} [CommRing F] {n : ℕ}
    {x : TrivSqZeroExt F (Fin n → F)} : x ∈ example3Semisimple F n ↔ x.snd = 0 := Iff.rfl

/-- Membership in `example3Nil F n`. -/
@[simp, grind =]
theorem mem_example3Nil_iff {F : Type*} [CommRing F] {n : ℕ}
    {x : TrivSqZeroExt F (Fin n → F)} : x ∈ example3Nil F n ↔ x.fst = 0 := Iff.rfl

/-- Properties of **Example 3**: `TrivSqZeroExt F (Fin n → F)` decomposes as `example3Semisimple
F n ⊕ example3Nil F n`, with `example3Semisimple F n` a one-dimensional simple subalgebra,
`example3Nil F n` a commutative nilpotent two-sided ideal with trivial product, and
`TrivSqZeroExt F (Fin n → F)` an almost inner Rickart algebra satisfying Condition (B). -/
theorem example3_properties (F : Type*) [Field F] (n : ℕ) :
    IsCompl (example3Semisimple F n).toSubmodule (example3Nil F n).toSubmodule ∧
    IsSimpleOneDimAlg F (example3Semisimple F n) ∧ IsTwoSided (example3Nil F n) ∧
    IsCommSubalg (example3Nil F n) ∧
    (∀ x ∈ example3Nil F n, ∀ y ∈ example3Nil F n, x * y = 0) ∧
    IsNilpotentSubalg (example3Nil F n) ∧
    IsAlmostInnerRickart (example3Semisimple F n) (example3Nil F n) ∧
    SatisfiesExistentialConditionB (example3Semisimple F n) (example3Nil F n) ∧
    SatisfiesConditionB (example3Semisimple F n) (example3Nil F n) := by
  have hcompl : IsCompl (example3Semisimple F n).toSubmodule (example3Nil F n).toSubmodule := by
    rw [isCompl_iff, disjoint_iff, Submodule.eq_bot_iff, codisjoint_iff, Submodule.eq_top_iff']
    refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
    · rw [Submodule.mem_inf, NonUnitalSubalgebra.mem_toSubmodule,
        NonUnitalSubalgebra.mem_toSubmodule, mem_example3Semisimple_iff,
        mem_example3Nil_iff] at hx
      exact TrivSqZeroExt.ext hx.2 hx.1
    · have hsum : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd := by
        apply TrivSqZeroExt.ext <;> simp
      rw [hsum]
      exact Submodule.add_mem_sup (mem_example3Semisimple_iff.mpr (TrivSqZeroExt.snd_inl _ _))
        (mem_example3Nil_iff.mpr (TrivSqZeroExt.fst_inr _ _))
  have hS_equiv : example3Semisimple F n ≃ₗ[F] F :=
    { toFun := fun x ↦ x.1.fst,
      invFun := fun r ↦ ⟨TrivSqZeroExt.inl r, mem_example3Semisimple_iff.mpr rfl⟩,
      left_inv := fun x ↦ Subtype.ext (TrivSqZeroExt.ext
        (by simp) (mem_example3Semisimple_iff.mp x.2).symm),
      right_inv := fun _ ↦ by simp,
      map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }
  have hS_simple : IsSimpleOneDimAlg F (example3Semisimple F n) := by
    rw [isSimpleOneDimAlg_iff]
    refine ⟨by rw [hS_equiv.finrank_eq, Module.finrank_self],
      ⟨TrivSqZeroExt.inl 1, mem_example3Semisimple_iff.mpr rfl⟩,
      ⟨TrivSqZeroExt.inl 1, mem_example3Semisimple_iff.mpr rfl⟩, fun h ↦ ?_⟩
    have h1 := congrArg (fun z : example3Semisimple F n ↦ z.1.fst) h
    simp only [ZeroMemClass.coe_zero, TrivSqZeroExt.fst_zero, MulMemClass.coe_mul,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, mul_one] at h1
    exact one_ne_zero h1
  have hN2 : IsTwoSided (example3Nil F n) := isTwoSided_iff.mpr fun _ _ hx ↦ by
    rw [mem_example3Nil_iff] at hx ⊢
    exact ⟨by simp [hx], by simp [hx]⟩
  have hNcomm : IsCommSubalg (example3Nil F n) := isCommSubalg_iff.mpr fun x _ y _ ↦ mul_comm x y
  have hNmul0 : ∀ x ∈ example3Nil F n, ∀ y ∈ example3Nil F n, x * y = 0 := fun x hx y hy ↦ by
    rw [mem_example3Nil_iff] at hx hy
    apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul, hx, hy]
  have hNnil : IsNilpotentSubalg (example3Nil F n) := isNilpotentSubalg_iff.mpr
    ⟨1, fun f hf ↦ by rw [prodPow_succ, prodPow_zero]; exact hNmul0 (f 0) (hf 0) (f 1) (hf 1)⟩
  have hsq_eq : sqSet ((example3Semisimple F n : Set (TrivSqZeroExt F (Fin n → F)))) ∪
      sqSet ((example3Nil F n : Set (TrivSqZeroExt F (Fin n → F)))) =
      {y : TrivSqZeroExt F (Fin n → F) | ∃ c : F, TrivSqZeroExt.inl (c ^ 2) = y} := by
    ext y; simp only [Set.mem_union, mem_sqSet_iff, SetLike.mem_coe, mem_example3Semisimple_iff,
      mem_example3Nil_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim (fun ⟨a, ha, h⟩ ↦ ⟨a.fst, h ▸ by
        apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul, ha, sq]⟩)
      (fun ⟨a, ha, h⟩ ↦ ⟨0, h ▸ by apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul, ha]⟩),
      fun ⟨c, h⟩ ↦ Or.inl ⟨TrivSqZeroExt.inl c, rfl,
        h ▸ by apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul, sq]⟩⟩
  have hEB : SatisfiesExistentialConditionB (example3Semisimple F n) (example3Nil F n) := by
    rw [satisfiesExistentialConditionB_iff]; intro x
    by_cases hx0 : x.fst = 0
    · refine ⟨1, mem_example3Semisimple_iff.mpr rfl, by rw [isIdempotentElem_iff, one_mul], ?_⟩
      ext y; simp only [Set.mem_inter_iff, hsq_eq, Set.mem_ofPred_eq,
        mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff, one_mul, mul_one]
      exact ⟨fun ⟨_, c, hc⟩ ↦ hc ▸ ⟨⟨_, rfl⟩, c, rfl⟩,
        fun ⟨_, c, hc⟩ ↦ hc ▸ ⟨by
          apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul, hx0], c, rfl⟩⟩
    · refine ⟨0, mem_example3Semisimple_iff.mpr rfl, by rw [isIdempotentElem_iff, zero_mul], ?_⟩
      ext y; simp only [Set.mem_inter_iff, hsq_eq, Set.mem_ofPred_eq,
        mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff, zero_mul]
      refine ⟨fun ⟨hxy, c, hc⟩ ↦ ?_, fun ⟨⟨_, hy⟩, c, hc⟩ ↦ by subst hy; exact ⟨by simp, c, hc⟩⟩
      subst hc; have hsc := congrArg TrivSqZeroExt.fst hxy
      simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero,
        mul_eq_zero, sq_eq_zero_iff] at hsc
      rcases hsc with (hx | hc) | hx
      · exact False.elim (hx0 hx)
      · subst hc; exact ⟨⟨0, by simp⟩, 0, by simp⟩
      · exact False.elim (hx0 hx)
  have hCondB : SatisfiesConditionB (example3Semisimple F n) (example3Nil F n) := by
    rw [satisfiesConditionB_iff]; intro _ e he _
    have hsc : e.fst * e.fst = e.fst := congrArg TrivSqZeroExt.fst he.eq
    have hnil : e.fst • e.snd + e.fst • e.snd = e.snd := by
      have hs := congrArg TrivSqZeroExt.snd he.eq
      rw [TrivSqZeroExt.snd_mul, add_comm (e.fst • e.snd)] at hs
      simpa [smul_eq_mul, mul_comm] using hs
    rw [mem_example3Semisimple_iff]
    rcases mul_eq_zero.mp (show e.fst * (e.fst - 1) = 0 by linear_combination hsc) with
      h0 | h1
    · simpa [h0] using hnil.symm
    · have he1 : e.fst = 1 := sub_eq_zero.mp h1
      rw [he1, one_smul] at hnil; ext i; exact add_eq_left.mp (congrFun hnil i)
  exact ⟨hcompl, hS_simple, hN2, hNcomm, hNmul0, hNnil, hEB.isAlmostInnerRickart, hEB, hCondB⟩

end Example3

/-! ### 4. Example 4: Opposite-Algebra Jordan Isomorphism and Rickart Invariance -/

section Example4

/-- The non-unital opposite subalgebra `Sᵐᵒᵖ ≤ Aᵐᵒᵖ` corresponding to `S ≤ A`, without requiring
a multiplicative identity on `A`. -/
@[nolint defsWithUnderscore]
def nonUnitalOpSubalgebra {F A : Type*} [CommSemiring F] [NonUnitalRing A] [Module F A]
    (S : NonUnitalSubalgebra F A) : NonUnitalSubalgebra F Aᵐᵒᵖ where
  carrier := MulOpposite.unop ⁻¹' (S : Set A)
  mul_mem' hx hy := S.mul_mem' hy hx
  zero_mem' := S.zero_mem'
  add_mem' hx hy := S.add_mem' hx hy
  smul_mem' r {_} hx := S.smul_mem' r hx

/-- Definitional unfolding of `nonUnitalOpSubalgebra`. -/
theorem nonUnitalOpSubalgebra_def {F A : Type*} [CommSemiring F] [NonUnitalRing A] [Module F A]
    (S : NonUnitalSubalgebra F A) :
    (nonUnitalOpSubalgebra S : Set Aᵐᵒᵖ) = MulOpposite.unop ⁻¹' (S : Set A) := by rfl

/-- Membership characterization for `nonUnitalOpSubalgebra`. -/
@[simp, grind =]
theorem mem_nonUnitalOpSubalgebra_iff {F A : Type*} [CommSemiring F] [NonUnitalRing A]
    [Module F A] {S : NonUnitalSubalgebra F A} {x : Aᵐᵒᵖ} :
    x ∈ nonUnitalOpSubalgebra S ↔ MulOpposite.unop x ∈ S := by
  rw [← NonUnitalSubalgebra.mem_carrier]; rfl

/-- **Example 4 (Jordan isomorphism with opposite algebra)**: For any non-unital associative
`F`-algebra `A` over a commutative ring `F` with `2` invertible, the symmetrized Jordan algebras
`NormSymAlg F A` and `NormSymAlg F Aᵐᵒᵖ` are isomorphic as non-unital `F`-algebras. -/
@[nolint defsWithUnderscore]
def normSymMulOppositeEquiv (F A : Type*) [CommRing F] [Invertible (2 : F)] [NonUnitalRing A]
    [Module F A] : NormSymAlg F A ≃ₙₐ[F] NormSymAlg F Aᵐᵒᵖ where
  toFun x := NormSymAlg.toNormSym F (MulOpposite.op (NormSymAlg.ofNormSym x))
  invFun y := NormSymAlg.toNormSym F (MulOpposite.unop (NormSymAlg.ofNormSym y))
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by
    apply NormSymAlg.ext
    simp only [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_mul, MulOpposite.op_smul,
      MulOpposite.op_add, MulOpposite.op_mul]
    rw [add_comm (MulOpposite.op (NormSymAlg.ofNormSym y) *
      MulOpposite.op (NormSymAlg.ofNormSym x))]
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Evaluation of `normSymMulOppositeEquiv` on `NormSymAlg.toNormSym F a`. -/
@[simp, grind =]
theorem normSymMulOppositeEquiv_apply (F A : Type*) [CommRing F] [Invertible (2 : F)]
    [NonUnitalRing A] [Module F A] (a : A) :
    normSymMulOppositeEquiv F A (NormSymAlg.toNormSym F a) =
      NormSymAlg.toNormSym F (MulOpposite.op a) := by
  change NormSymAlg.toNormSym F
    (MulOpposite.op (NormSymAlg.ofNormSym (NormSymAlg.toNormSym F a))) = _
  rw [NormSymAlg.ofNormSym_toNormSym]

/-- Evaluation of `(normSymMulOppositeEquiv F A).symm` on `NormSymAlg.toNormSym F b`. -/
@[simp, grind =]
theorem normSymMulOppositeEquiv_symm_apply (F A : Type*) [CommRing F] [Invertible (2 : F)]
    [NonUnitalRing A] [Module F A] (b : Aᵐᵒᵖ) :
    (normSymMulOppositeEquiv F A).symm (NormSymAlg.toNormSym F b) =
      NormSymAlg.toNormSym F (MulOpposite.unop b) := by
  change NormSymAlg.toNormSym F
    (MulOpposite.unop (NormSymAlg.ofNormSym (NormSymAlg.toNormSym F b))) = _
  rw [NormSymAlg.ofNormSym_toNormSym]

/-- Unital `SymAlg` specialization of `normSymMulOppositeEquiv`. -/
@[nolint defsWithUnderscore]
def symAlgMulOppositeEquiv (F A : Type*) [CommRing F] [Ring A] [Algebra F A]
    [Invertible (2 : A)] [Invertible (2 : Aᵐᵒᵖ)] :
    Aˢʸᵐ ≃ₙₐ[F] (Aᵐᵒᵖ)ˢʸᵐ where
  toFun x := SymAlg.sym (MulOpposite.op (SymAlg.unsym x))
  invFun y := SymAlg.sym (MulOpposite.unop (SymAlg.unsym y))
  left_inv x := by dsimp; exact SymAlg.sym_unsym x
  right_inv y := by dsimp; exact SymAlg.sym_unsym y
  map_mul' x y := by
    apply SymAlg.unsym_injective
    simp only [SymAlg.unsym_mul, SymAlg.unsym_sym, MulOpposite.op_mul, MulOpposite.op_add]
    have h2 : MulOpposite.op (⅟(2 : A)) = ⅟(2 : Aᵐᵒᵖ) := by
      symm; apply invOf_eq_left_inv
      rw [← MulOpposite.op_ofNat 2, ← MulOpposite.op_mul, mul_invOf_self, MulOpposite.op_one]
    have hcomm : ∀ z : Aᵐᵒᵖ, z * ⅟(2 : Aᵐᵒᵖ) = ⅟(2 : Aᵐᵒᵖ) * z := fun z ↦
      ((Commute.ofNat_right z 2).invOf_right.symm.eq).symm
    rw [h2, hcomm, add_comm (MulOpposite.op (SymAlg.unsym y) * MulOpposite.op (SymAlg.unsym x))]
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Evaluation of `symAlgMulOppositeEquiv`. -/
@[simp, grind =]
theorem symAlgMulOppositeEquiv_apply (F A : Type*) [CommRing F] [Ring A] [Algebra F A]
    [Invertible (2 : A)] [Invertible (2 : Aᵐᵒᵖ)] (a : A) :
    symAlgMulOppositeEquiv F A (SymAlg.sym a) = SymAlg.sym (MulOpposite.op a) := by
  change SymAlg.sym (MulOpposite.op (SymAlg.unsym (SymAlg.sym a))) = _; rw [SymAlg.unsym_sym]

/-- Evaluation of `(symAlgMulOppositeEquiv F A).symm`. -/
@[simp, grind =]
theorem symAlgMulOppositeEquiv_symm_apply (F A : Type*) [CommRing F] [Ring A] [Algebra F A]
    [Invertible (2 : A)] [Invertible (2 : Aᵐᵒᵖ)] (b : Aᵐᵒᵖ) :
    (symAlgMulOppositeEquiv F A).symm (SymAlg.sym b) = SymAlg.sym (MulOpposite.unop b) := by
  change SymAlg.sym (MulOpposite.unop (SymAlg.unsym (SymAlg.sym b))) = _; rw [SymAlg.unsym_sym]

private theorem op_mem_sqSet_nonUnital_iff {F A : Type*} [CommSemiring F] [NonUnitalRing A]
    [Module F A] {S : NonUnitalSubalgebra F A} {y : A} :
    MulOpposite.op y ∈ sqSet (nonUnitalOpSubalgebra S : Set Aᵐᵒᵖ) ↔ y ∈ sqSet (S : Set A) := by
  simp only [mem_sqSet_iff, SetLike.mem_coe, mem_nonUnitalOpSubalgebra_iff]
  refine ⟨fun ⟨a, ha, hmul⟩ ↦ ⟨MulOpposite.unop a, ha, ?_⟩,
    fun ⟨a, ha, h⟩ ↦ ⟨MulOpposite.op a, ha, h ▸ (MulOpposite.op_mul a a).symm⟩⟩
  simpa [MulOpposite.unop_mul] using congrArg MulOpposite.unop hmul

private theorem op_sandwich_eq_zero_iff {A : Type*} [NonUnitalRing A] (x y : A) :
    MulOpposite.op x * MulOpposite.op y * MulOpposite.op x = 0 ↔ x * y * x = 0 := by
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, mul_assoc, MulOpposite.op_eq_zero_iff]

private theorem op_peirce_iff {A : Type*} [NonUnitalRing A] (e : Aᵐᵒᵖ) (y : A) :
    (∃ a : Aᵐᵒᵖ, e * a * e = MulOpposite.op y) ↔
      ∃ a : A, MulOpposite.unop e * a * MulOpposite.unop e = y := by
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨MulOpposite.unop a,
      by simpa [MulOpposite.unop_mul, mul_assoc] using congrArg MulOpposite.unop ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨MulOpposite.op a, ?_⟩⟩
  rw [← MulOpposite.op_unop e, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc, ha]

private theorem op_isIdempotentElem_iff {A : Type*} [NonUnitalRing A] (e : Aᵐᵒᵖ) :
    IsIdempotentElem (MulOpposite.unop e) ↔ IsIdempotentElem e := by
  rw [isIdempotentElem_iff, isIdempotentElem_iff]
  exact ⟨fun h ↦ by rw [← MulOpposite.op_unop e, ← MulOpposite.op_mul, h],
    fun h ↦ by simpa [MulOpposite.unop_mul] using congrArg MulOpposite.unop h⟩

private theorem op_condA_eq_iff {F A : Type*} [CommSemiring F] [NonUnitalRing A] [Module F A]
    (S N : NonUnitalSubalgebra F A) (x : A) (e : Aᵐᵒᵖ) :
    (innerQuadAnn ({MulOpposite.op x} : Set Aᵐᵒᵖ) ∩
        (sqSet (nonUnitalOpSubalgebra S : Set Aᵐᵒᵖ) ∪
          sqSet (nonUnitalOpSubalgebra N : Set Aᵐᵒᵖ)) =
      peirceCorner e ∩
        (sqSet (nonUnitalOpSubalgebra S : Set Aᵐᵒᵖ) ∪
          sqSet (nonUnitalOpSubalgebra N : Set Aᵐᵒᵖ))) ↔
    (innerQuadAnn ({x} : Set A) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A)) =
      peirceCorner (MulOpposite.unop e) ∩ (sqSet (S : Set A) ∪ sqSet (N : Set A))) := by
  let opSq := sqSet (nonUnitalOpSubalgebra S : Set Aᵐᵒᵖ) ∪
    sqSet (nonUnitalOpSubalgebra N : Set Aᵐᵒᵖ)
  let sq := sqSet (S : Set A) ∪ sqSet (N : Set A)
  have hpt : ∀ y : A,
      (MulOpposite.op y ∈ innerQuadAnn ({MulOpposite.op x} : Set Aᵐᵒᵖ) ∩ opSq ↔
        MulOpposite.op y ∈ peirceCorner e ∩ opSq) ↔
      (y ∈ innerQuadAnn ({x} : Set A) ∩ sq ↔ y ∈ peirceCorner (MulOpposite.unop e) ∩ sq) :=
    fun y ↦ by
      simp only [opSq, sq, Set.mem_inter_iff, Set.mem_union, op_mem_sqSet_nonUnital_iff,
        mem_innerQuadAnn_singleton_iff, mem_peirceCorner_iff, op_sandwich_eq_zero_iff,
        op_peirce_iff]
  refine ⟨fun heq ↦ Set.ext fun y ↦ (hpt y).mp (Set.ext_iff.mp heq (MulOpposite.op y)),
    fun heq ↦ Set.ext fun yop ↦ ?_⟩
  rw [← MulOpposite.op_unop yop]
  exact (hpt (MulOpposite.unop yop)).mpr (Set.ext_iff.mp heq (MulOpposite.unop yop))

/-- A non-unital associative algebra `A` is almost inner Rickart with respect to `S ⊕ N` if and
only if its opposite algebra `Aᵐᵒᵖ` is almost inner Rickart with respect to `Sᵐᵒᵖ ⊕ Nᵐᵒᵖ`. -/
theorem isAlmostInnerRickart_nonUnital_mulOpposite_iff {F A : Type*} [CommSemiring F]
    [NonUnitalRing A] [Module F A] (S N : NonUnitalSubalgebra F A) :
    IsAlmostInnerRickart (nonUnitalOpSubalgebra S) (nonUnitalOpSubalgebra N) ↔
      IsAlmostInnerRickart S N := by
  rw [isAlmostInnerRickart_iff, isAlmostInnerRickart_iff]
  refine ⟨fun hop x ↦ ?_, fun hA xop ↦ ?_⟩
  · obtain ⟨eop, heop, heq⟩ := hop (MulOpposite.op x)
    exact ⟨MulOpposite.unop eop, (op_isIdempotentElem_iff eop).mpr heop,
      (op_condA_eq_iff S N x eop).mp heq⟩
  · obtain ⟨e, he, heq⟩ := hA (MulOpposite.unop xop)
    refine ⟨MulOpposite.op e, (op_isIdempotentElem_iff (MulOpposite.op e)).mp he, ?_⟩
    rw [← MulOpposite.op_unop xop]
    exact (op_condA_eq_iff S N (MulOpposite.unop xop) (MulOpposite.op e)).mpr heq

/-- Existential Condition (B) is invariant under passing to the opposite algebra `Aᵐᵒᵖ`. -/
theorem satisfiesExistentialConditionB_nonUnital_mulOpposite_iff {F A : Type*} [CommSemiring F]
    [NonUnitalRing A] [Module F A] (S N : NonUnitalSubalgebra F A) :
    SatisfiesExistentialConditionB (nonUnitalOpSubalgebra S) (nonUnitalOpSubalgebra N) ↔
      SatisfiesExistentialConditionB S N := by
  rw [satisfiesExistentialConditionB_iff, satisfiesExistentialConditionB_iff]
  refine ⟨fun hop x ↦ ?_, fun hEB xop ↦ ?_⟩
  · obtain ⟨eop, heS, heop, heq⟩ := hop (MulOpposite.op x)
    exact ⟨MulOpposite.unop eop, mem_nonUnitalOpSubalgebra_iff.mp heS,
      (op_isIdempotentElem_iff eop).mpr heop, (op_condA_eq_iff S N x eop).mp heq⟩
  · obtain ⟨e, heS, he, heq⟩ := hEB (MulOpposite.unop xop)
    refine ⟨MulOpposite.op e, mem_nonUnitalOpSubalgebra_iff.mpr heS,
      (op_isIdempotentElem_iff (MulOpposite.op e)).mp he, ?_⟩
    rw [← MulOpposite.op_unop xop]
    exact (op_condA_eq_iff S N (MulOpposite.unop xop) (MulOpposite.op e)).mpr heq

/-- Universal Condition (B) is invariant under passing to the opposite algebra `Aᵐᵒᵖ`. -/
theorem satisfiesConditionB_nonUnital_mulOpposite_iff {F A : Type*} [CommSemiring F]
    [NonUnitalRing A] [Module F A] (S N : NonUnitalSubalgebra F A) :
    SatisfiesConditionB (nonUnitalOpSubalgebra S) (nonUnitalOpSubalgebra N) ↔
      SatisfiesConditionB S N := by
  rw [satisfiesConditionB_iff, satisfiesConditionB_iff]
  refine ⟨fun hop x e he heq ↦ mem_nonUnitalOpSubalgebra_iff.mp (hop (MulOpposite.op x)
      (MulOpposite.op e) ((op_isIdempotentElem_iff (MulOpposite.op e)).mp he)
      ((op_condA_eq_iff S N x (MulOpposite.op e)).mpr heq)),
    fun hB xop eop heop heq ↦ mem_nonUnitalOpSubalgebra_iff.mpr
      (hB (MulOpposite.unop xop) (MulOpposite.unop eop) ((op_isIdempotentElem_iff eop).mpr heop)
        ((op_condA_eq_iff S N (MulOpposite.unop xop) eop).mp
          (by rwa [MulOpposite.op_unop])))⟩

end Example4

end Papers.arxiv_2310_11519
