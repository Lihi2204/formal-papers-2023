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

public import PaperLib.Algebra.DivisionRing.FrobeniusReal
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.RingTheory.SimpleRing.Centroid
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2310_11519.Defs
public import Papers.arxiv_2310_11519.LowDimTables

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DualNumber.Basic

/-!
# Counterexamples and Non-Vacuity Witnesses (`arXiv:2310.11519v4`)

Concrete finite-dimensional associative algebras built on canonical upstream carriers
(`ZeroMul`, `LinearMap.BilinAlg`, `TableA22`, `DualNumber`, `ℍ[ℝ]`), witnessing counterexamples
to literal source statements and joint non-vacuity of the main structure theorems in
`arXiv:2310.11519v4` (*"On some counterparts of Rickart $*$-algebras"*), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `ZeroMul F`: one-dimensional zero-multiplication algebra over `F` witnessing the Theorem 1.2
   grammatical ambiguity (`a = 0` has nonzero square root `ZeroMul.ofAdd 1`).
2. `Counterexample141` (`LinearMap.BilinAlg mulC141`): 4D real algebra refuting literal Lemma 1.41
   when Condition (B) is omitted (`isAlmostInnerRickart_c141`, `not_satisfiesConditionB_c141`,
   `not_satisfiesExistentialConditionB_c141`).
3. `TableA22 F` (`tableA22_separates_conditionB`): 2D algebra `𝒜₂²` separating existential and
   universal Condition (B).
4. `DualNumber ℂ`: 4D real indecomposable algebra `ℂ[ε]` witnessing the non-split `S ≃ₐ[ℝ] ℂ`
   branch omitted in real Theorem 2.
5. `DualNumber ℝ × ℂ × ℍ[ℝ]`: 8D real algebra jointly witnessing all hypotheses of real Theorem 2.7
   with mixed `ℝ`, `ℂ`, and `ℍ[ℝ]` Wedderburn blocks and nonzero nilradical.
6. `DualNumber ℂ × ℂ`: 6D complex algebra jointly witnessing all hypotheses of
   `theorem_2_forward_complex` with nonzero nilradical (`cdProdN_ne_bot`).
-/

public section

namespace Papers.arxiv_2310_11519

open scoped Quaternion

private lemma divRing_quad_ann {D : Type*} [DivisionRing D] {a c : D} (ha : a ≠ 0)
    (h : a * (c * c) * a = 0) : c = 0 :=
  ((mul_eq_zero.mp h).resolve_right ha |> mul_eq_zero.mp).resolve_left ha |> mul_self_eq_zero.mp

/-! ### 1. One-Dimensional Zero Algebra (`ZeroMul F`) -/

section ZeroMulWitness

/-- `ZeroMul F` has dimension `1` over a field `F`. -/
theorem finrank_zeroMul {F : Type*} [Field F] : Module.finrank F (ZeroMul F) = 1 :=
  (ZeroMul.toLinearEquiv F F).finrank_eq.trans (Module.finrank_self F)

/-- `ZeroMul F` is a nilpotent associative algebra. -/
theorem isNilpotentAlg_zeroMul {F : Type*} [Field F] : IsNilpotentAlg (ZeroMul F) := by
  rw [isNilpotentAlg_iff]; exact ⟨1, fun _ ↦ by simp⟩

/-- `ZeroMul F` (with `S = ⊥` and `N = ⊤`) is an almost inner Rickart algebra. -/
theorem isAlmostInnerRickart_zeroMul {F : Type*} [Field F] :
    IsAlmostInnerRickart (⊥ : NonUnitalSubalgebra F (ZeroMul F)) ⊤ := by
  rw [isAlmostInnerRickart_iff]; intro _
  refine ⟨0, IsIdempotentElem.zero, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, ZeroMul.mul_eq_zero,
    mem_peirceCorner_iff, exists_const]
  exact ⟨fun ⟨_, hy⟩ ↦ by
    have hy0 : y = 0 := by
      rcases hy with hz | hz <;> obtain ⟨_, _, rfl⟩ := mem_sqSet_iff.mp hz <;> rfl
    exact ⟨hy0.symm, Or.inl (mem_sqSet_iff.mpr ⟨0, zero_mem _, hy0.symm⟩)⟩,
    fun ⟨rfl, h⟩ ↦ ⟨trivial, h⟩⟩

/-- Counterexample witness: in `ZeroMul F` (nilpotent and almost inner Rickart), the nilpotent
element `a = 0` has a nonzero square root `b = ZeroMul.ofAdd 1`. -/
theorem exists_nilpotent_nonzero_sq_root_zeroMul {F : Type*} [Field F] :
    ∃ a : ZeroMul F, IsElemNilpotent a ∧ ∃ b : ZeroMul F, b ≠ 0 ∧ b * b = a := by
  refine ⟨0, ?_, ZeroMul.ofAdd 1, ?_, by simp⟩
  · rw [isElemNilpotent_iff]; exact ⟨1, Semigroup.ppow_one 0⟩
  · intro h; exact one_ne_zero (congrArg ZeroMul.toAdd h)

end ZeroMulWitness

/-! ### 2. Four-Dimensional Real Counterexample (`Counterexample141`) -/

section Counterexample141Sec

/-- Bilinear multiplication map for the 4D real associative counterexample `Counterexample141`
(`p² = p`, `p n₁ = n₁ p = n₁`, `n₁² = n₂`, `p n₂ = n₂ p = n₂`, `p n₃ = n₃`, `n₃ p = 0`). -/
@[nolint defsWithUnderscore]
def mulC141 : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ × ℝ) where
  toFun x :=
    { toFun := fun y ↦
        (x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1,
          x.1 * y.2.2.1 + x.2.2.1 * y.1 + x.2.1 * y.2.1, x.1 * y.2.2.2)
      map_add' := fun _ _ ↦ by ext <;> dsimp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> dsimp <;> ring }
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring

/-- Evaluation of `mulC141`. -/
@[simp, grind =] theorem mulC141_apply (x y : ℝ × ℝ × ℝ × ℝ) :
    mulC141 x y =
      (x.1 * y.1, x.1 * y.2.1 + x.2.1 * y.1,
        x.1 * y.2.2.1 + x.2.2.1 * y.1 + x.2.1 * y.2.1, x.1 * y.2.2.2) := by rfl

/-- Associativity of `mulC141`. -/
theorem mulC141_isAssociative : LinearMap.IsAssociative mulC141 := by
  intro _ _ _; ext <;> simp only [mulC141_apply] <;> ring

/-- Four-dimensional real associative algebra `ℝ p ⊕ ℝ n₁ ⊕ ℝ n₂ ⊕ ℝ n₃` realized via
`LinearMap.BilinAlg mulC141`. -/
@[nolint defsWithUnderscore]
abbrev Counterexample141 := LinearMap.BilinAlg mulC141

/-- Associative ring structure on `Counterexample141`. -/
@[nolint defsWithUnderscore]
instance instNonUnitalRingCounterexample141 : NonUnitalRing Counterexample141 :=
  LinearMap.BilinAlg.nonUnitalRing mulC141_isAssociative

/-- Basis idempotent `p` in `Counterexample141`. -/
@[expose, simps, nolint defsWithUnderscore] def c141P : Counterexample141 := ⟨(1, 0, 0, 0)⟩
/-- Definitional unfolding of `c141P`. -/
theorem c141P_def : c141P = ⟨(1, 0, 0, 0)⟩ := rfl
/-- First nilpotent basis element `n₁` in `Counterexample141`. -/
@[expose, simps, nolint defsWithUnderscore] def c141N1 : Counterexample141 := ⟨(0, 1, 0, 0)⟩
/-- Definitional unfolding of `c141N1`. -/
theorem c141N1_def : c141N1 = ⟨(0, 1, 0, 0)⟩ := rfl
/-- Second nilpotent basis element `n₂ = n₁²` in `Counterexample141`. -/
@[expose, simps, nolint defsWithUnderscore] def c141N2 : Counterexample141 := ⟨(0, 0, 1, 0)⟩
/-- Definitional unfolding of `c141N2`. -/
theorem c141N2_def : c141N2 = ⟨(0, 0, 1, 0)⟩ := rfl
/-- Third nilpotent basis element `n₃` in `Counterexample141`. -/
@[expose, simps, nolint defsWithUnderscore] def c141N3 : Counterexample141 := ⟨(0, 0, 0, 1)⟩
/-- Definitional unfolding of `c141N3`. -/
theorem c141N3_def : c141N3 = ⟨(0, 0, 0, 1)⟩ := rfl

/-- Semisimple subalgebra `ℝ p` of `Counterexample141`. -/
@[expose, nolint defsWithUnderscore] def c141S : NonUnitalSubalgebra ℝ Counterexample141 where
  carrier := {x : Counterexample141 | x.val.2.1 = 0 ∧ x.val.2.2.1 = 0 ∧ x.val.2.2.2 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' ha hb := ⟨by change _ + _ = 0; rw [ha.1, hb.1, add_zero],
    by change _ + _ = 0; rw [ha.2.1, hb.2.1, add_zero],
    by change _ + _ = 0; rw [ha.2.2, hb.2.2, add_zero]⟩
  smul_mem' _ _ hx := ⟨by change _ * _ = 0; rw [hx.1, mul_zero],
    by change _ * _ = 0; rw [hx.2.1, mul_zero], by change _ * _ = 0; rw [hx.2.2, mul_zero]⟩
  mul_mem' {a b} ha hb :=
    ⟨by change (a * b).val.2.1 = 0; simp [ha.1, hb.1],
     by change (a * b).val.2.2.1 = 0; simp [ha.1, ha.2.1, hb.1, hb.2.1],
     by change (a * b).val.2.2.2 = 0; simp [hb.2.2]⟩

/-- Definitional unfolding of `c141S`. -/
theorem c141S_def :
    (c141S : Set Counterexample141) =
      {x : Counterexample141 | x.val.2.1 = 0 ∧ x.val.2.2.1 = 0 ∧ x.val.2.2.2 = 0} := rfl
/-- Membership characterization for `c141S`. -/
@[simp, grind =] theorem mem_c141S_iff {x : Counterexample141} :
    x ∈ c141S ↔ x.val.2.1 = 0 ∧ x.val.2.2.1 = 0 ∧ x.val.2.2.2 = 0 := Iff.rfl

/-- Commutative nilpotent radical `span {n₁, n₂, n₃}` of `Counterexample141`. -/
@[expose, nolint defsWithUnderscore] def c141N : NonUnitalSubalgebra ℝ Counterexample141 where
  carrier := {x : Counterexample141 | x.val.1 = 0}
  zero_mem' := rfl
  add_mem' ha hb := by change _ + _ = 0; rw [ha, hb, add_zero]
  smul_mem' _ _ hx := by change _ * _ = 0; rw [hx, mul_zero]
  mul_mem' {a b} ha _ := by
    change (a * b).val.1 = 0
    have ha' : a.val.1 = 0 := ha
    simp [ha']

/-- Definitional unfolding of `c141N`. -/
theorem c141N_def : (c141N : Set Counterexample141) = {x : Counterexample141 | x.val.1 = 0} := rfl
/-- Membership characterization for `c141N`. -/
@[simp, grind =] theorem mem_c141N_iff {x : Counterexample141} : x ∈ c141N ↔ x.val.1 = 0 := Iff.rfl

/-- `c141S` as a submodule equals `ℝ p`. -/
theorem c141S_toSubmodule_eq_span :
    c141S.toSubmodule = Submodule.span ℝ ({c141P} : Set Counterexample141) := by
  ext x
  rw [NonUnitalSubalgebra.mem_toSubmodule, mem_c141S_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨x.val.1, by ext <;> simp [h1, h2, h3]⟩,
    fun ⟨_, hr⟩ ↦ by subst hr; simp⟩

/-- `c141N` as a submodule equals `span {n₁, n₂, n₃}`. -/
theorem c141N_toSubmodule_eq_span :
    c141N.toSubmodule = Submodule.span ℝ ({c141N1, c141N2, c141N3} : Set Counterexample141) := by
  ext x
  rw [NonUnitalSubalgebra.mem_toSubmodule, mem_c141N_iff]
  constructor
  · intro hp
    have hx : x = x.val.2.1 • c141N1 + x.val.2.2.1 • c141N2 + x.val.2.2.2 • c141N3 := by
      ext <;> simp [hp]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ hy => rcases hy with rfl | rfl | rfl <;> simp
    | zero => simp
    | add _ _ _ _ h1 h2 =>
      change (_ + _ : Counterexample141).val.1 = 0; simp [show _ = (0 : ℝ) from h1,
        show _ = (0 : ℝ) from h2]
    | smul _ _ _ h => simp [show _ = (0 : ℝ) from h]

/-- `Counterexample141` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_counterexample141 : FiniteDimensional ℝ Counterexample141 :=
  (LinearMap.ofBilinAlg mulC141).symm.finiteDimensional

/-- `Counterexample141` has real dimension `4`. -/
theorem finrank_counterexample141 : Module.finrank ℝ Counterexample141 = 4 := by
  rw [(LinearMap.ofBilinAlg mulC141).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self]

private def c141SEquivReal : c141S ≃ₗ[ℝ] ℝ where
  toFun x := (x : Counterexample141).val.1
  invFun r := ⟨⟨(r, 0, 0, 0)⟩, rfl, rfl, rfl⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩; rw [mem_c141S_iff] at hx
    apply Subtype.ext; ext <;> simp [hx.1, hx.2.1, hx.2.2]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `c141S` is a one-dimensional simple real algebra. -/
theorem isSimpleOneDimAlg_c141S : IsSimpleOneDimAlg ℝ c141S := by
  rw [isSimpleOneDimAlg_iff]
  refine ⟨by rw [c141SEquivReal.finrank_eq, Module.finrank_self],
    ⟨c141P, rfl, rfl, rfl⟩, ⟨c141P, rfl, rfl, rfl⟩, fun h ↦ ?_⟩
  have hp := congrArg (fun z : c141S ↦ (z : Counterexample141).val.1) h
  change (c141P * c141P).val.1 = 0 at hp; simp at hp

/-- `c141S` is a semisimple non-unital ring. -/
theorem isSemisimpleNonUnitalRing_c141S : IsSemisimpleNonUnitalRing c141S :=
  isSimpleOneDimAlg_c141S.isSemisimpleNonUnitalRing

/-- `c141S` and `c141N` form a complementary direct sum decomposition of `Counterexample141`. -/
theorem isCompl_c141S_c141N : IsCompl c141S.toSubmodule c141N.toSubmodule := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Submodule.mem_inf, NonUnitalSubalgebra.mem_toSubmodule, mem_c141S_iff,
      mem_c141N_iff, Submodule.mem_bot]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, hp⟩ ↦ by ext <;> simp [hp, h1, h2, h3], fun h ↦ by subst h; simp⟩
  · ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : x = ⟨(x.val.1, 0, 0, 0)⟩ + ⟨(0, x.val.2.1, x.val.2.2.1, x.val.2.2.2)⟩ := by
      ext <;> simp
    rw [hx]; exact Submodule.add_mem_sup ⟨rfl, rfl, rfl⟩ rfl

/-- `c141N` is a two-sided ideal of `Counterexample141`. -/
theorem isTwoSided_c141N : IsTwoSided c141N := by
  rw [isTwoSided_iff]; intro _ _ hx; rw [mem_c141N_iff] at hx ⊢
  exact ⟨by simp [hx], by simp [hx]⟩

/-- `c141N` is commutative. -/
theorem isCommSubalg_c141N : IsCommSubalg c141N := by
  rw [isCommSubalg_iff]; intro x hx y hy
  rw [mem_c141N_iff] at hx hy; ext <;> simp [hx, hy, mul_comm]

/-- `c141N` is nilpotent (`N³ = 0`). -/
theorem isNilpotentSubalg_c141N : IsNilpotentSubalg c141N := by
  rw [isNilpotentSubalg_iff]
  refine ⟨2, fun f hf ↦ ?_⟩
  have h0 := mem_c141N_iff.mp (hf 0); have h1 := mem_c141N_iff.mp (hf 1)
  have h2 := mem_c141N_iff.mp (hf 2)
  rw [prodPow_succ, prodPow_succ, prodPow_zero]
  ext <;> simp [h0, h1, h2]

/-- `c141N` has nonzero square (`N² ≠ 0`), witnessed by `n₁ * n₁ = n₂ ≠ 0`. -/
theorem exists_sq_ne_zero_c141N : ∃ x ∈ c141N, x * x ≠ 0 :=
  ⟨c141N1, rfl, fun h ↦ by simpa using congrArg (fun z : Counterexample141 ↦ z.val.2.2.1) h⟩

/-- Every cube in `c141N` vanishes (`N³ = 0`). -/
theorem cube_eq_zero_c141N : ∀ a ∈ c141N, a * a * a = 0 := by
  intro a ha; rw [mem_c141N_iff] at ha; ext <;> simp [ha]

private lemma mem_sqSet_c141_iff {y : Counterexample141} :
    y ∈ sqSet (c141S : Set Counterexample141) ∪ sqSet (c141N : Set Counterexample141) ↔
      (∃ c : ℝ, y = ⟨(c * c, 0, 0, 0)⟩) ∨ (∃ b : ℝ, y = ⟨(0, 0, b * b, 0)⟩) := by
  constructor
  · rintro (hy | hy)
    · obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
      rw [SetLike.mem_coe, mem_c141S_iff] at ha
      exact Or.inl ⟨a.val.1, by ext <;> simp [ha.1, ha.2.1, ha.2.2]⟩
    · obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
      rw [SetLike.mem_coe, mem_c141N_iff] at ha
      exact Or.inr ⟨a.val.2.1, by ext <;> simp [ha]⟩
  · rintro (⟨c, rfl⟩ | ⟨b, rfl⟩)
    · exact Or.inl (mem_sqSet_iff.mpr ⟨⟨(c, 0, 0, 0)⟩, ⟨rfl, rfl, rfl⟩, by ext <;> simp⟩)
    · exact Or.inr (mem_sqSet_iff.mpr ⟨⟨(0, b, 0, 0)⟩, rfl, by ext <;> simp⟩)

private lemma c141_n1_ann_eq_peirce_p_add_n3 :
    innerQuadAnn ({c141N1} : Set Counterexample141) ∩
        (sqSet (c141S : Set Counterexample141) ∪ sqSet (c141N : Set Counterexample141)) =
      peirceCorner (c141P + c141N3) ∩
        (sqSet (c141S : Set Counterexample141) ∪ sqSet (c141N : Set Counterexample141)) := by
  have hid : IsIdempotentElem (c141P + c141N3) := by rw [isIdempotentElem_iff]; ext <;> simp
  ext y
  simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_sqSet_c141_iff,
    mem_peirceCorner_iff_mul_eq hid]
  constructor
  · rintro ⟨hx, (⟨c, rfl⟩ | ⟨b, rfl⟩)⟩
    · have hc : c = 0 := mul_self_eq_zero.mp (by
        simpa using congrArg (fun z : Counterexample141 ↦ z.val.2.2.1) hx)
      subst hc; exact ⟨⟨by ext <;> simp, by ext <;> simp⟩, Or.inl ⟨0, by ext <;> simp⟩⟩
    · exact ⟨⟨by ext <;> simp, by ext <;> simp⟩, Or.inr ⟨b, rfl⟩⟩
  · rintro ⟨⟨_, hyr⟩, (⟨c, rfl⟩ | ⟨b, rfl⟩)⟩
    · have hc : c = 0 := mul_self_eq_zero.mp (by
        simpa using congrArg (fun z : Counterexample141 ↦ z.val.2.2.2) hyr)
      subst hc; exact ⟨by ext <;> simp, Or.inl ⟨0, rfl⟩⟩
    · exact ⟨by ext <;> simp, Or.inr ⟨b, rfl⟩⟩

/-- `Counterexample141` satisfies Condition (A) (`IsAlmostInnerRickart c141S c141N`). -/
theorem isAlmostInnerRickart_c141 : IsAlmostInnerRickart c141S c141N := by
  rw [isAlmostInnerRickart_iff]
  intro x
  by_cases hr : x.val.1 ≠ 0
  · refine ⟨0, IsIdempotentElem.zero, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_sqSet_c141_iff,
      mem_peirceCorner_iff_mul_eq
        (IsIdempotentElem.zero : IsIdempotentElem (0 : Counterexample141))]
    constructor
    · rintro ⟨hx, (⟨c, rfl⟩ | ⟨b, rfl⟩)⟩
      · have hc := divRing_quad_ann hr (by
          simpa only [LinearMap.BilinAlg.mul_val, mulC141_apply, mul_zero, add_zero, zero_mul,
            LinearMap.BilinAlg.zero_val, Prod.fst_zero]
          using congrArg (fun z : Counterexample141 ↦ z.val.1) hx)
        subst hc; exact ⟨⟨by ext <;> simp, by ext <;> simp⟩, Or.inl ⟨0, rfl⟩⟩
      · have hn2 : x.val.1 * (b * b) * x.val.1 = 0 := by
          simpa using congrArg (fun z : Counterexample141 ↦ z.val.2.2.1) hx
        have hb := divRing_quad_ann hr hn2
        subst hb; exact ⟨⟨by ext <;> simp, by ext <;> simp⟩, Or.inr ⟨0, rfl⟩⟩
    · rintro ⟨⟨h0, _⟩, hy⟩
      have hy0 : y = 0 := by simpa using h0.symm
      subst hy0; exact ⟨by simp, hy⟩
  · push Not at hr
    by_cases ha1 : x.val.2.1 = 0
    · have hid : IsIdempotentElem c141P := by rw [isIdempotentElem_iff]; ext <;> simp
      refine ⟨c141P, hid, ?_⟩
      ext y
      simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_sqSet_c141_iff,
        mem_peirceCorner_iff_mul_eq hid]
      exact ⟨fun ⟨_, hy⟩ ↦ ⟨by rcases hy with ⟨c, rfl⟩ | ⟨b, rfl⟩ <;>
          exact ⟨by ext <;> simp, by ext <;> simp⟩, hy⟩,
        fun ⟨_, hy⟩ ↦ ⟨by rcases hy with ⟨c, rfl⟩ | ⟨b, rfl⟩ <;> (ext <;> simp [hr, ha1]), hy⟩⟩
    · have hid : IsIdempotentElem (c141P + c141N3) := by rw [isIdempotentElem_iff]; ext <;> simp
      refine ⟨c141P + c141N3, hid, ?_⟩
      ext y
      simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_sqSet_c141_iff,
        mem_peirceCorner_iff_mul_eq hid]
      constructor
      · rintro ⟨hx, (⟨c, rfl⟩ | ⟨b, rfl⟩)⟩
        · have hn2 : x.val.2.1 * (c * c) * x.val.2.1 = 0 := by
            simpa [hr] using congrArg (fun z : Counterexample141 ↦ z.val.2.2.1) hx
          have hc0 := divRing_quad_ann ha1 hn2
          subst hc0; exact ⟨⟨by ext <;> simp, by ext <;> simp⟩, Or.inl ⟨0, rfl⟩⟩
        · exact ⟨⟨by ext <;> simp, by ext <;> simp⟩, Or.inr ⟨b, rfl⟩⟩
      · rintro ⟨⟨_, hyr⟩, (⟨c, rfl⟩ | ⟨b, rfl⟩)⟩
        · have hc0 : c = 0 := mul_self_eq_zero.mp (by
            simpa using congrArg (fun z : Counterexample141 ↦ z.val.2.2.2) hyr)
          subst hc0; exact ⟨by ext <;> simp, Or.inl ⟨0, rfl⟩⟩
        · exact ⟨by ext <;> simp [hr], Or.inr ⟨b, rfl⟩⟩

/-- `Counterexample141` violates universal Condition (B), witnessed at `x = n₁` and
`e = p + n₃ ∉ S`. -/
theorem not_satisfiesConditionB_c141 : ¬ SatisfiesConditionB c141S c141N := by
  rw [satisfiesConditionB_iff]
  intro hB
  have hid : IsIdempotentElem (c141P + c141N3) := by rw [isIdempotentElem_iff]; ext <;> simp
  have hmem := hB c141N1 (c141P + c141N3) hid c141_n1_ann_eq_peirce_p_add_n3
  rw [mem_c141S_iff] at hmem; simp at hmem

/-- `Counterexample141` violates existential Condition (B) at `x = n₁`, since the only
idempotents in `S` are `0` and `p`, neither of which cuts out `N²`. -/
theorem not_satisfiesExistentialConditionB_c141 :
    ¬ SatisfiesExistentialConditionB c141S c141N := by
  rw [satisfiesExistentialConditionB_iff]
  intro hEB
  obtain ⟨e, heS, heid, heq⟩ := hEB c141N1
  rw [mem_c141S_iff] at heS; rw [isIdempotentElem_iff] at heid
  have hep : e.val.1 * e.val.1 = e.val.1 := by
    simpa only [LinearMap.BilinAlg.mul_val, mulC141_apply]
      using congrArg (fun z : Counterexample141 ↦ z.val.1) heid
  have he_cases : e.val.1 = 0 ∨ e.val.1 = 1 :=
    (mul_eq_zero.mp (by linear_combination hep : e.val.1 * (e.val.1 - 1) = 0)).imp id
      sub_eq_zero.mp
  rcases he_cases with hp0 | hp1
  · have he0 : e = 0 := by ext <;> simp [hp0, heS.1, heS.2.1, heS.2.2]
    have hn2_in : c141N2 ∈ innerQuadAnn ({c141N1} : Set Counterexample141) ∩
        (sqSet (c141S : Set Counterexample141) ∪ sqSet (c141N : Set Counterexample141)) :=
      ⟨by rw [mem_innerQuadAnn_singleton_iff]; ext <;> simp,
        Or.inr (mem_sqSet_iff.mpr ⟨c141N1, rfl, by ext <;> simp⟩)⟩
    rw [heq, he0] at hn2_in
    obtain ⟨_, ha⟩ := mem_peirceCorner_iff.mp hn2_in.1
    simp only [zero_mul] at ha
    exact one_ne_zero (congrArg (fun z : Counterexample141 ↦ z.val.2.2.1) ha.symm)
  · have hep_eq : e = c141P := by ext <;> simp [hp1, heS.1, heS.2.1, heS.2.2]
    have hp_in : c141P ∈ peirceCorner e ∩
        (sqSet (c141S : Set Counterexample141) ∪ sqSet (c141N : Set Counterexample141)) := by
      rw [hep_eq]
      exact ⟨mem_peirceCorner_iff.mpr ⟨c141P, by ext <;> simp⟩,
        Or.inl (mem_sqSet_iff.mpr ⟨c141P, ⟨rfl, rfl, rfl⟩, by ext <;> simp⟩)⟩
    rw [← heq] at hp_in
    have hn2 := congrArg (fun z : Counterexample141 ↦ z.val.2.2.1)
      (mem_innerQuadAnn_singleton_iff.mp hp_in.1)
    simp at hn2

/-- Explicit violation of the quadratic anticommutation relation `a * p * b + b * p * a = 0` on
`c141N` at `a = b = n₁`. -/
theorem exists_not_anticomm_c141N :
    ∃ a ∈ c141N, ∃ b ∈ c141N, a * c141P * b + b * c141P * a ≠ 0 :=
  ⟨c141N1, rfl, c141N1, rfl, fun h ↦ by
    simpa using congrArg (fun z : Counterexample141 ↦ z.val.2.2.1) h⟩

/-- For every nonzero idempotent `e` of `Counterexample141`, the anticommutation condition
`a * e * b + b * e * a = 0` on `c141N` fails at `a = b = n₁`. -/
theorem forall_idempotent_ne_zero_not_anticomm_c141N (e : Counterexample141)
    (heid : IsIdempotentElem e) (he0 : e ≠ 0) :
    ∃ a ∈ c141N, ∃ b ∈ c141N, a * e * b + b * e * a ≠ 0 := by
  rw [isIdempotentElem_iff] at heid
  have hep : e.val.1 * e.val.1 = e.val.1 := by
    simpa only [LinearMap.BilinAlg.mul_val, mulC141_apply]
      using congrArg (fun z : Counterexample141 ↦ z.val.1) heid
  have hen1 : e.val.1 * e.val.2.1 + e.val.2.1 * e.val.1 = e.val.2.1 := by
    simpa only [LinearMap.BilinAlg.mul_val, mulC141_apply]
      using congrArg (fun z : Counterexample141 ↦ z.val.2.1) heid
  have hen2 :
      e.val.1 * e.val.2.2.1 + e.val.2.2.1 * e.val.1 + e.val.2.1 * e.val.2.1 = e.val.2.2.1 := by
    simpa only [LinearMap.BilinAlg.mul_val, mulC141_apply]
      using congrArg (fun z : Counterexample141 ↦ z.val.2.2.1) heid
  have hen3 : e.val.1 * e.val.2.2.2 = e.val.2.2.2 := by
    simpa only [LinearMap.BilinAlg.mul_val, mulC141_apply]
      using congrArg (fun z : Counterexample141 ↦ z.val.2.2.2) heid
  have hp1 : e.val.1 = 1 := by
    rcases mul_eq_zero.mp (by linear_combination hep : e.val.1 * (e.val.1 - 1) = 0) with h0 | h1
    · exfalso; apply he0
      have h1' : e.val.2.1 = 0 := by
        rw [h0, zero_mul, mul_zero, add_zero] at hen1; exact hen1.symm
      have h2' : e.val.2.2.1 = 0 := by
        simp [h0, h1'] at hen2; exact hen2.symm
      have h3' : e.val.2.2.2 = 0 := by rw [h0, zero_mul] at hen3; exact hen3.symm
      ext <;> simp [h0, h1', h2', h3']
    · exact sub_eq_zero.mp h1
  exact ⟨c141N1, rfl, c141N1, rfl, fun h ↦ by
    have hn2 := congrArg (fun z : Counterexample141 ↦ z.val.2.2.1) h
    simp [hp1] at hn2⟩

/-- Bundled refutation of literal Lemma 2.4 (`1.41`) and forward Theorem 2.5 (`1.4`) when
Condition (B) is omitted: `Counterexample141` satisfies every hypothesis of those literal
statements (`FiniteDimensional`, `IsSimpleOneDimAlg`, `IsTwoSided`, `IsCommSubalg`,
`IsNilpotentSubalg`, `IsCompl`, `N² ≠ 0`, `N³ = 0`, `IsAlmostInnerRickart`) while failing
`SatisfiesConditionB`, `SatisfiesExistentialConditionB`, and the anticommutation condition
`(1.3)` for every nonzero idempotent `e`. -/
theorem counterexample141_refutes_literal_lemma_1_41_and_thm_1_4 :
    FiniteDimensional ℝ Counterexample141 ∧
      IsSimpleOneDimAlg ℝ c141S ∧
      IsTwoSided c141N ∧
      IsCommSubalg c141N ∧
      IsNilpotentSubalg c141N ∧
      IsCompl c141S.toSubmodule c141N.toSubmodule ∧
      (∃ x ∈ c141N, x * x ≠ 0) ∧
      (∀ a ∈ c141N, a * a * a = 0) ∧
      IsAlmostInnerRickart c141S c141N ∧
      ¬ SatisfiesConditionB c141S c141N ∧
      ¬ SatisfiesExistentialConditionB c141S c141N ∧
      ∀ e : Counterexample141, IsIdempotentElem e → e ≠ 0 →
        ∃ a ∈ c141N, ∃ b ∈ c141N, a * e * b + b * e * a ≠ 0 :=
  ⟨finiteDimensional_counterexample141, isSimpleOneDimAlg_c141S, isTwoSided_c141N,
    isCommSubalg_c141N, isNilpotentSubalg_c141N, isCompl_c141S_c141N, exists_sq_ne_zero_c141N,
    cube_eq_zero_c141N, isAlmostInnerRickart_c141, not_satisfiesConditionB_c141,
    not_satisfiesExistentialConditionB_c141, forall_idempotent_ne_zero_not_anticomm_c141N⟩

end Counterexample141Sec

/-! ### 3. Universal vs. Existential Condition (B) (`TableA22 F`) -/

section TableA22Separation

/-- `TableA22 F` (`𝒜₂²`, reusing `TableOneIdem2D F true false` from `LowDimTables.lean`) separates
existential Condition (B) (`SatisfiesExistentialConditionB`) from literal universal Condition (B)
(`¬ SatisfiesConditionB`). -/
theorem tableA22_separates_conditionB {F : Type*} [Field F] :
    Module.finrank F (TableA22 F) = 2 ∧
      IsCompl (oneIdem2DSemisimple F true false).toSubmodule
        (oneIdem2DNil F true false).toSubmodule ∧
      IsSimpleOneDimAlg F (oneIdem2DSemisimple F true false) ∧
      IsTwoSided (oneIdem2DNil F true false) ∧
      IsNilpotentSubalg (oneIdem2DNil F true false) ∧
      SatisfiesExistentialConditionB (oneIdem2DSemisimple F true false)
        (oneIdem2DNil F true false) ∧
      IsAlmostInnerRickart (oneIdem2DSemisimple F true false) (oneIdem2DNil F true false) ∧
      ¬ SatisfiesConditionB (oneIdem2DSemisimple F true false) (oneIdem2DNil F true false) := by
  have hp := tableOneIdem2D_properties F true false
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2, not_satisfiesConditionB_tableA22 F⟩

end TableA22Separation

/-! ### 4. Real Complex-Dual Algebra (`DualNumber ℂ`) -/

section ComplexDualSec

/-- Semisimple subalgebra `ℂ × {0}` of `DualNumber ℂ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def complexDualS : NonUnitalSubalgebra ℝ (DualNumber ℂ) where
  carrier := {x : DualNumber ℂ | x.snd = 0}
  zero_mem' := rfl
  add_mem' {a b} (ha : a.snd = 0) (hb : b.snd = 0) := by
    change (a + b).snd = 0; simp [ha, hb]
  smul_mem' c x (hx : x.snd = 0) := by
    change (c • x).snd = 0; simp [hx]
  mul_mem' {a b} (ha : a.snd = 0) (hb : b.snd = 0) := by
    change (a * b).snd = 0; rw [DualNumber.snd_mul, ha, hb]; simp

/-- Definitional unfolding of `complexDualS`. -/
theorem complexDualS_def : (complexDualS : Set (DualNumber ℂ)) = {x | x.snd = 0} := rfl
/-- Membership characterization for `complexDualS`. -/
@[simp, grind =] theorem mem_complexDualS_iff {x : DualNumber ℂ} :
    x ∈ complexDualS ↔ x.snd = 0 := Iff.rfl

/-- Nilpotent radical `{0} × ℂ` of `DualNumber ℂ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def complexDualN : NonUnitalSubalgebra ℝ (DualNumber ℂ) where
  carrier := {x : DualNumber ℂ | x.fst = 0}
  zero_mem' := rfl
  add_mem' {a b} (ha : a.fst = 0) (hb : b.fst = 0) := by
    change (a + b).fst = 0; simp [ha, hb]
  smul_mem' c x (hx : x.fst = 0) := by
    change (c • x).fst = 0; simp [hx]
  mul_mem' {a b} (ha : a.fst = 0) _ := by
    change (a * b).fst = 0; rw [TrivSqZeroExt.fst_mul, ha, zero_mul]

/-- Definitional unfolding of `complexDualN`. -/
theorem complexDualN_def : (complexDualN : Set (DualNumber ℂ)) = {x | x.fst = 0} := rfl
/-- Membership characterization for `complexDualN`. -/
@[simp, grind =] theorem mem_complexDualN_iff {x : DualNumber ℂ} :
    x ∈ complexDualN ↔ x.fst = 0 := Iff.rfl

private noncomputable def dualComplexEquivProd : DualNumber ℂ ≃ₗ[ℝ] (ℂ × ℂ) where
  toFun x := (x.fst, x.snd)
  invFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  left_inv x := TrivSqZeroExt.ext (by simp) (by simp)
  right_inv p := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- `DualNumber ℂ` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_complexDual : FiniteDimensional ℝ (DualNumber ℂ) :=
  dualComplexEquivProd.symm.finiteDimensional

/-- `DualNumber ℂ` has real dimension `4`. -/
theorem finrank_complexDual : Module.finrank ℝ (DualNumber ℂ) = 4 := by
  rw [dualComplexEquivProd.finrank_eq, Module.finrank_prod, Complex.finrank_real_complex]

private noncomputable def complexDualSEquivComplex : complexDualS ≃ₗ[ℝ] ℂ where
  toFun x := (x : DualNumber ℂ).fst
  invFun z := ⟨TrivSqZeroExt.inl z, by simp⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩; rw [mem_complexDualS_iff] at hx
    exact Subtype.ext (TrivSqZeroExt.ext rfl hx.symm)
  right_inv _ := by simp
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- `complexDualS` has real dimension `2`. -/
theorem finrank_complexDualS : Module.finrank ℝ complexDualS = 2 := by
  rw [complexDualSEquivComplex.finrank_eq, Complex.finrank_real_complex]

/-- `complexDualS` is a semisimple non-unital ring (isomorphic as a ring to `ℂ`). -/
theorem isSemisimpleNonUnitalRing_complexDualS : IsSemisimpleNonUnitalRing complexDualS := by
  rw [isSemisimpleNonUnitalRing_iff]
  let u : complexDualS := ⟨1, by simp⟩
  have hul : ∀ x : complexDualS, u * x = x := fun ⟨x, _⟩ ↦ Subtype.ext (one_mul x)
  have hur : ∀ x : complexDualS, x * u = x := fun ⟨x, _⟩ ↦ Subtype.ext (mul_one x)
  refine ⟨u, hul, hur, ?_⟩
  let R1 : Ring complexDualS := nonUnitalRingToRing u hul hur
  let e : ℂ ≃+* complexDualS :=
    { toFun := fun z ↦ ⟨TrivSqZeroExt.inl z, by simp⟩,
      invFun := fun x ↦ (x : DualNumber ℂ).fst,
      left_inv := fun _ ↦ by simp,
      right_inv := fun ⟨x, hx⟩ ↦ by
        rw [mem_complexDualS_iff] at hx
        exact Subtype.ext (TrivSqZeroExt.ext (by simp) (by simp [hx])),
      map_mul' := fun _ _ ↦ Subtype.ext (by ext <;> simp),
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  exact @RingEquiv.isSemisimpleRing ℂ complexDualS inferInstance R1 e inferInstance

/-- `complexDualS` and `complexDualN` form a direct sum decomposition of `DualNumber ℂ`. -/
theorem isCompl_complexDualS_complexDualN :
    IsCompl complexDualS.toSubmodule complexDualN.toSubmodule := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Submodule.mem_inf, NonUnitalSubalgebra.mem_toSubmodule, mem_complexDualS_iff,
      mem_complexDualN_iff, Submodule.mem_bot]
    exact ⟨fun ⟨hs, hf⟩ ↦ TrivSqZeroExt.ext hf hs, fun h ↦ by subst h; simp⟩
  · ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd :=
      TrivSqZeroExt.ext (by simp) (by simp)
    rw [hx]; exact Submodule.add_mem_sup (by simp) (by simp)

/-- `complexDualN` is nontrivial (`N ≠ ⊥`). -/
theorem complexDualN_ne_bot : complexDualN ≠ ⊥ := by
  intro h
  have hmem : (DualNumber.eps : DualNumber ℂ) ∈ (⊥ : NonUnitalSubalgebra ℝ (DualNumber ℂ)) := by
    rw [← h]; simp
  rw [NonUnitalAlgebra.mem_bot] at hmem
  exact DualNumber.eps_ne_zero hmem

/-- `complexDualN` is a two-sided ideal of `DualNumber ℂ`. -/
theorem isTwoSided_complexDualN : IsTwoSided complexDualN := by
  rw [isTwoSided_iff]; intro a x hx; rw [mem_complexDualN_iff] at hx
  exact ⟨mem_complexDualN_iff.mpr (by rw [TrivSqZeroExt.fst_mul, hx, mul_zero]),
    mem_complexDualN_iff.mpr (by rw [TrivSqZeroExt.fst_mul, hx, zero_mul])⟩

/-- `complexDualN` is commutative. -/
theorem isCommSubalg_complexDualN : IsCommSubalg complexDualN := by
  rw [isCommSubalg_iff]; intro x _ y _; exact mul_comm x y

/-- `complexDualN` is nilpotent (`N² = 0`). -/
theorem isNilpotentSubalg_complexDualN : IsNilpotentSubalg complexDualN := by
  rw [isNilpotentSubalg_iff]
  refine ⟨1, fun f hf ↦ ?_⟩
  have h0 := mem_complexDualN_iff.mp (hf 0); have h1 := mem_complexDualN_iff.mp (hf 1)
  rw [prodPow_succ, prodPow_zero]
  exact TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_mul, h0, zero_mul]; rfl)
    (by rw [DualNumber.snd_mul, h0, h1, zero_mul, mul_zero, add_zero]; rfl)

private lemma mem_sqSet_complexDual_iff {y : DualNumber ℂ} :
    y ∈ sqSet (complexDualS : Set (DualNumber ℂ)) ∪
      sqSet (complexDualN : Set (DualNumber ℂ)) ↔ ∃ z : ℂ, y = TrivSqZeroExt.inl (z * z) := by
  constructor
  · rintro (hy | hy)
    · obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
      rw [SetLike.mem_coe, mem_complexDualS_iff] at ha
      exact ⟨a.fst, TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_mul]; simp)
        (by rw [DualNumber.snd_mul, ha, mul_zero, zero_mul, add_zero]; simp)⟩
    · obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
      rw [SetLike.mem_coe, mem_complexDualN_iff] at ha
      exact ⟨0, TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_mul, ha, zero_mul]; simp)
        (by rw [DualNumber.snd_mul, ha, zero_mul, mul_zero, add_zero]; simp)⟩
  · rintro ⟨z, rfl⟩
    exact Or.inl (mem_sqSet_iff.mpr ⟨TrivSqZeroExt.inl z, by simp,
      TrivSqZeroExt.ext (by simp) (by simp)⟩)

/-- Every idempotent of `DualNumber ℂ` is `0` or `1`. -/
theorem complexDual_eq_zero_or_one_of_isIdempotentElem {e : DualNumber ℂ}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rw [isIdempotentElem_iff] at he
  have hz : e.fst * e.fst = e.fst := by
    simpa only [TrivSqZeroExt.fst_mul] using congrArg TrivSqZeroExt.fst he
  have hw : e.fst * e.snd + e.snd * e.fst = e.snd := by
    simpa only [DualNumber.snd_mul] using congrArg TrivSqZeroExt.snd he
  rcases mul_eq_zero.mp (by linear_combination hz : e.fst * (e.fst - 1) = 0) with hz0 | hz1
  · have hw0 : e.snd = 0 := by rw [hz0, zero_mul, mul_zero, add_zero] at hw; exact hw.symm
    exact Or.inl (TrivSqZeroExt.ext hz0 hw0)
  · have hz1' : e.fst = 1 := sub_eq_zero.mp hz1
    have hw0 : e.snd = 0 := by rw [hz1', one_mul, mul_one] at hw; linear_combination hw
    exact Or.inr (TrivSqZeroExt.ext hz1' hw0)

/-- Every idempotent of `DualNumber ℂ` lies in `complexDualS`. -/
theorem complexDual_idempotent_mem_S {e : DualNumber ℂ} (he : IsIdempotentElem e) :
    e ∈ complexDualS := by
  rcases complexDual_eq_zero_or_one_of_isIdempotentElem he with rfl | rfl <;> simp

/-- `DualNumber ℂ` satisfies Condition (A) (`IsAlmostInnerRickart`). -/
theorem isAlmostInnerRickart_complexDual : IsAlmostInnerRickart complexDualS complexDualN := by
  rw [isAlmostInnerRickart_iff]
  intro x
  by_cases hz : x.fst = 0
  · refine ⟨1, IsIdempotentElem.one, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_sqSet_complexDual_iff,
      mem_peirceCorner_iff_mul_eq (IsIdempotentElem.one : IsIdempotentElem (1 : DualNumber ℂ))]
    exact ⟨fun ⟨_, hy⟩ ↦ ⟨⟨one_mul y, mul_one y⟩, hy⟩,
      fun ⟨_, ⟨c, hy⟩⟩ ↦ ⟨by
        subst hy
        exact TrivSqZeroExt.ext (by simp [hz]) (by simp [hz]),
        ⟨c, hy⟩⟩⟩
  · refine ⟨0, IsIdempotentElem.zero, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_sqSet_complexDual_iff,
      mem_peirceCorner_iff_mul_eq (IsIdempotentElem.zero : IsIdempotentElem (0 : DualNumber ℂ))]
    constructor
    · rintro ⟨hx, ⟨c, rfl⟩⟩
      have hxz : x.fst * (c * c) * x.fst = 0 := by
        simpa only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero]
          using congrArg TrivSqZeroExt.fst hx
      have hc0 := divRing_quad_ann hz hxz
      subst hc0; exact ⟨⟨by simp, by simp⟩, ⟨0, by simp⟩⟩
    · rintro ⟨⟨h0, _⟩, hy⟩
      have hy0 : y = 0 := by simpa using h0.symm
      subst hy0; exact ⟨by simp, hy⟩

/-- `DualNumber ℂ` satisfies universal Condition (B). -/
theorem satisfiesConditionB_complexDual : SatisfiesConditionB complexDualS complexDualN := by
  rw [satisfiesConditionB_iff]; intro _ _ he _; exact complexDual_idempotent_mem_S he

/-- `complexDualS` has no pair of nonzero orthogonal idempotents. -/
theorem no_nonzero_orthogonal_idempotents_complexDualS :
    ¬ ∃ p₁ ∈ complexDualS, ∃ p₂ ∈ complexDualS,
      IsIdempotentElem p₁ ∧ IsIdempotentElem p₂ ∧ p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ p₁ * p₂ = 0 := by
  rintro ⟨p₁, _, p₂, _, hp1, hp2, hne1, hne2, hmul⟩
  have h1 := (complexDual_eq_zero_or_one_of_isIdempotentElem hp1).resolve_left hne1
  have h2 := (complexDual_eq_zero_or_one_of_isIdempotentElem hp2).resolve_left hne2
  rw [h1, h2, mul_one] at hmul
  exact one_ne_zero hmul

private lemma dualComplex_eq_bot_of_orth_idempotent
    (I J : NonUnitalSubalgebra ℝ (DualNumber ℂ))
    (hI : IsTwoSided I) (hJ : IsTwoSided J) (hdisj : I.toSubmodule ⊓ J.toSubmodule = ⊥)
    {e₁ e₂ : DualNumber ℂ} (he₂ : e₂ ∈ J) (hsum : e₁ + e₂ = 1) (he1_0 : e₁ = 0) :
    I = ⊥ := by
  refine le_bot_iff.mp fun x hx ↦ ?_
  have hxI : x = e₁ * x + e₂ * x := by rw [← add_mul, hsum, one_mul]
  have hx_sub : x - e₁ * x ∈ I.toSubmodule ⊓ J.toSubmodule :=
    ⟨sub_mem hx (hI.mul_mem_left e₁ hx),
      by rw [sub_eq_of_eq_add' hxI]; exact hJ.mul_mem_right he₂ x⟩
  rw [hdisj, Submodule.mem_bot, he1_0, zero_mul, sub_zero] at hx_sub
  exact NonUnitalAlgebra.mem_bot.mpr hx_sub

/-- `DualNumber ℂ` is indecomposable into nontrivial complementary two-sided ideals. -/
theorem indecomposable_complexDual (I J : NonUnitalSubalgebra ℝ (DualNumber ℂ))
    (hI : IsTwoSided I) (hJ : IsTwoSided J)
    (hIJ : IsCompl I.toSubmodule J.toSubmodule) : I = ⊥ ∨ J = ⊥ := by
  have h1 : (1 : DualNumber ℂ) ∈ I.toSubmodule ⊔ J.toSubmodule := by
    rw [hIJ.codisjoint.eq_top]; trivial
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ := Submodule.mem_sup.mp h1
  rw [NonUnitalSubalgebra.mem_toSubmodule] at he₁ he₂
  have hdisj : I.toSubmodule ⊓ J.toSubmodule = ⊥ := hIJ.disjoint.eq_bot
  have hmul12 : e₁ * e₂ = 0 := by
    have hm : e₁ * e₂ ∈ I.toSubmodule ⊓ J.toSubmodule :=
      ⟨hI.mul_mem_right he₁ e₂, hJ.mul_mem_left e₁ he₂⟩
    rwa [hdisj, Submodule.mem_bot] at hm
  have he1id : IsIdempotentElem e₁ := by
    rw [isIdempotentElem_iff]
    calc e₁ * e₁ = e₁ * (e₁ + e₂) := by rw [mul_add, hmul12, add_zero]
      _ = e₁ := by rw [hsum, mul_one]
  rcases complexDual_eq_zero_or_one_of_isIdempotentElem he1id with h0 | h1eq
  · exact Or.inl (dualComplex_eq_bot_of_orth_idempotent I J hI hJ hdisj he₂ hsum h0)
  · have he2_0 : e₂ = 0 := by
      calc e₂ = (e₁ + e₂) - e₁ := (add_sub_cancel_left e₁ e₂).symm
        _ = 0 := by rw [hsum, h1eq, sub_self]
    exact Or.inr (dualComplex_eq_bot_of_orth_idempotent J I hJ hI
      (by rw [inf_comm]; exact hdisj) he₁ ((add_comm e₂ e₁).trans hsum) he2_0)

/-- Bundled refutation of literal real Theorem 2.11 (`2`) without the `S ≃ₐ[ℝ] ℂ` branch (and
showing `N² = 0` holds): `DualNumber ℂ` is finite-dimensional over `ℝ`, indecomposable, satisfies
Condition (A) and universal Condition (B), has two-dimensional semisimple `complexDualS` and
nontrivial commutative nilradical `complexDualN ≠ ⊥`, yet `complexDualS` has no pair of nonzero
orthogonal idempotents and `N * N = 0`. -/
theorem complexDual_refutes_literal_real_thm_2 :
    FiniteDimensional ℝ (DualNumber ℂ) ∧
      complexDualN ≠ ⊥ ∧
      IsSemisimpleNonUnitalRing complexDualS ∧
      Module.finrank ℝ ↥complexDualS = 2 ∧
      IsTwoSided complexDualN ∧
      IsCommSubalg complexDualN ∧
      IsNilpotentSubalg complexDualN ∧
      IsCompl complexDualS.toSubmodule complexDualN.toSubmodule ∧
      IsAlmostInnerRickart complexDualS complexDualN ∧
      SatisfiesConditionB complexDualS complexDualN ∧
      (∀ I J : NonUnitalSubalgebra ℝ (DualNumber ℂ),
        IsTwoSided I → IsTwoSided J → IsCompl I.toSubmodule J.toSubmodule → I = ⊥ ∨ J = ⊥) ∧
      (¬ ∃ p₁ ∈ complexDualS, ∃ p₂ ∈ complexDualS,
        IsIdempotentElem p₁ ∧ IsIdempotentElem p₂ ∧ p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ p₁ * p₂ = 0) ∧
      (∀ x ∈ complexDualN, ∀ y ∈ complexDualN, x * y = 0) :=
  ⟨finiteDimensional_complexDual, complexDualN_ne_bot, isSemisimpleNonUnitalRing_complexDualS,
    finrank_complexDualS, isTwoSided_complexDualN, isCommSubalg_complexDualN,
    isNilpotentSubalg_complexDualN, isCompl_complexDualS_complexDualN,
    isAlmostInnerRickart_complexDual, satisfiesConditionB_complexDual,
    indecomposable_complexDual, no_nonzero_orthogonal_idempotents_complexDualS,
    fun _ hx _ hy ↦ TrivSqZeroExt.ext (by simp [mem_complexDualN_iff.mp hx])
      (by simp [mem_complexDualN_iff.mp hx, mem_complexDualN_iff.mp hy])⟩

end ComplexDualSec

/-! ### 5. Joint Non-Vacuity Witness for Real Theorem 2.7 (`DualNumber ℝ × ℂ × ℍ[ℝ]`) -/

section Thm27WitnessSec

/-- Canonical 8-dimensional real algebra `DualNumber ℝ × ℂ × ℍ[ℝ]` jointly witnessing all
hypotheses of `theorem_2_7_real` with mixed `ℝ`, `ℂ`, and `ℍ[ℝ]` Wedderburn blocks and nonzero
nilradical `thm27N`. -/
@[nolint defsWithUnderscore]
abbrev Thm27Witness := DualNumber ℝ × ℂ × ℍ[ℝ]

private noncomputable def thm27EquivProd : Thm27Witness ≃ₗ[ℝ] (ℝ × ℂ × ℍ[ℝ] × ℝ) where
  toFun x := (x.1.fst, x.2.1, x.2.2, x.1.snd)
  invFun p := (TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2.2.2, p.2.1, p.2.2.1)
  left_inv x := Prod.ext (TrivSqZeroExt.ext (by simp) (by simp)) (Prod.ext rfl rfl)
  right_inv p := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- `DualNumber ℝ × ℂ × ℍ[ℝ]` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_thm27Witness : FiniteDimensional ℝ Thm27Witness :=
  thm27EquivProd.symm.finiteDimensional

/-- `DualNumber ℝ × ℂ × ℍ[ℝ]` has real dimension `8`. -/
theorem finrank_thm27Witness : Module.finrank ℝ Thm27Witness = 8 := by
  rw [thm27EquivProd.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self, Complex.finrank_real_complex, QuaternionAlgebra.finrank_eq_four]

/-- Semisimple subalgebra `S = ℝ ⊕ ℂ ⊕ ℍ[ℝ]` (`{x.1.snd = 0}`) of `DualNumber ℝ × ℂ × ℍ[ℝ]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def thm27S : NonUnitalSubalgebra ℝ Thm27Witness where
  carrier := {x : Thm27Witness | x.1.snd = 0}
  zero_mem' := rfl
  add_mem' {a b} (ha : a.1.snd = 0) (hb : b.1.snd = 0) := by
    change (a + b).1.snd = 0; simp [ha, hb]
  smul_mem' c x (hx : x.1.snd = 0) := by
    change (c • x).1.snd = 0; simp [hx]
  mul_mem' {a b} (ha : a.1.snd = 0) (hb : b.1.snd = 0) := by
    change (a.1 * b.1).snd = 0; rw [DualNumber.snd_mul, ha, hb]; simp

/-- Definitional unfolding of `thm27S`. -/
theorem thm27S_def : (thm27S : Set Thm27Witness) = {x : Thm27Witness | x.1.snd = 0} := rfl
/-- Membership characterization for `thm27S`. -/
@[simp, grind =] theorem mem_thm27S_iff {x : Thm27Witness} : x ∈ thm27S ↔ x.1.snd = 0 := Iff.rfl

/-- Nilpotent radical `N` (`{x.1.fst = 0 ∧ x.2.1 = 0 ∧ x.2.2 = 0}`) of `DualNumber ℝ × ℂ × ℍ[ℝ]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def thm27N : NonUnitalSubalgebra ℝ Thm27Witness where
  carrier := {x : Thm27Witness | x.1.fst = 0 ∧ x.2.1 = 0 ∧ x.2.2 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_⟩
    · change (a.1 + b.1).fst = 0; simp [ha.1, hb.1]
    · change a.2.1 + b.2.1 = 0; simp [ha.2.1, hb.2.1]
    · change a.2.2 + b.2.2 = 0; simp [ha.2.2, hb.2.2]
  smul_mem' c x hx := by
    refine ⟨?_, ?_, ?_⟩
    · change (c • x.1).fst = 0; simp [hx.1]
    · change c • x.2.1 = 0; simp [hx.2.1]
    · change c • x.2.2 = 0; simp [hx.2.2]
  mul_mem' {a b} ha _ := by
    refine ⟨?_, ?_, ?_⟩
    · change (a.1 * b.1).fst = 0; rw [TrivSqZeroExt.fst_mul, ha.1, zero_mul]
    · change a.2.1 * b.2.1 = 0; simp [ha.2.1]
    · change a.2.2 * b.2.2 = 0; simp [ha.2.2]

/-- Definitional unfolding of `thm27N`. -/
theorem thm27N_def :
    (thm27N : Set Thm27Witness) =
      {x : Thm27Witness | x.1.fst = 0 ∧ x.2.1 = 0 ∧ x.2.2 = 0} := rfl
/-- Membership characterization for `thm27N`. -/
@[simp, grind =] theorem mem_thm27N_iff {x : Thm27Witness} :
    x ∈ thm27N ↔ x.1.fst = 0 ∧ x.2.1 = 0 ∧ x.2.2 = 0 := Iff.rfl

/-- `thm27S` is a semisimple non-unital ring (isomorphic to `ℝ × ℂ × ℍ[ℝ]`). -/
theorem isSemisimpleNonUnitalRing_thm27S : IsSemisimpleNonUnitalRing thm27S := by
  rw [isSemisimpleNonUnitalRing_iff]
  let u : thm27S := ⟨1, rfl⟩
  have hul : ∀ x : thm27S, u * x = x := fun ⟨x, _⟩ ↦ Subtype.ext (one_mul x)
  have hur : ∀ x : thm27S, x * u = x := fun ⟨x, _⟩ ↦ Subtype.ext (mul_one x)
  refine ⟨u, hul, hur, ?_⟩
  let R1 : Ring thm27S := nonUnitalRingToRing u hul hur
  let e : (ℝ × ℂ × ℍ[ℝ]) ≃+* thm27S :=
    { toFun := fun p ↦ ⟨(TrivSqZeroExt.inl p.1, p.2.1, p.2.2), by simp⟩
      invFun := fun x ↦ ((x : Thm27Witness).1.fst, (x : Thm27Witness).2.1,
        (x : Thm27Witness).2.2)
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun ⟨x, hx⟩ ↦ by
        rw [mem_thm27S_iff] at hx
        exact Subtype.ext (Prod.ext (TrivSqZeroExt.ext (by simp) (by simp [hx])) rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (TrivSqZeroExt.ext (by simp) (by simp)) rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (TrivSqZeroExt.ext (by simp) (by simp)) rfl) }
  exact @RingEquiv.isSemisimpleRing (ℝ × ℂ × ℍ[ℝ]) thm27S inferInstance R1 e inferInstance

/-- `thm27N` is nonzero (`thm27N ≠ ⊥`). -/
theorem thm27N_ne_bot : thm27N ≠ ⊥ := by
  intro h
  have hmem : (DualNumber.eps, (0 : ℂ), (0 : ℍ[ℝ])) ∈
      (⊥ : NonUnitalSubalgebra ℝ Thm27Witness) := by
    rw [← h]; simp
  rw [NonUnitalAlgebra.mem_bot] at hmem
  exact DualNumber.eps_ne_zero (congrArg Prod.fst hmem)

/-- `thm27N` is a two-sided ideal of `DualNumber ℝ × ℂ × ℍ[ℝ]`. -/
theorem isTwoSided_thm27N : IsTwoSided thm27N := by
  rw [isTwoSided_iff]
  intro a x hx
  rw [mem_thm27N_iff] at hx
  exact ⟨⟨by change (a.1 * x.1).fst = 0; rw [TrivSqZeroExt.fst_mul, hx.1, mul_zero],
      by change a.2.1 * x.2.1 = 0; simp [hx.2.1],
      by change a.2.2 * x.2.2 = 0; simp [hx.2.2]⟩,
    ⟨by change (x.1 * a.1).fst = 0; rw [TrivSqZeroExt.fst_mul, hx.1, zero_mul],
      by change x.2.1 * a.2.1 = 0; simp [hx.2.1],
      by change x.2.2 * a.2.2 = 0; simp [hx.2.2]⟩⟩

/-- `thm27N` is nilpotent (`N² = 0`). -/
theorem isNilpotentSubalg_thm27N : IsNilpotentSubalg thm27N := by
  rw [isNilpotentSubalg_iff]
  refine ⟨1, fun f hf ↦ ?_⟩
  have h0 := mem_thm27N_iff.mp (hf 0)
  have h1 := mem_thm27N_iff.mp (hf 1)
  rw [prodPow_succ, prodPow_zero]
  refine Prod.ext (TrivSqZeroExt.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change ((f 0).1 * (f 1).1).fst = 0; rw [TrivSqZeroExt.fst_mul, h0.1, zero_mul]
  · change ((f 0).1 * (f 1).1).snd = 0; simp [h0.1, h1.1]
  · change (f 0).2.1 * (f 1).2.1 = 0; simp [h0.2.1]
  · change (f 0).2.2 * (f 1).2.2 = 0; simp [h0.2.2]

/-- `thm27S` and `thm27N` form a complementary direct sum decomposition of
`DualNumber ℝ × ℂ × ℍ[ℝ]`. -/
theorem isCompl_thm27S_thm27N : IsCompl thm27S.toSubmodule thm27N.toSubmodule := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Submodule.mem_inf, NonUnitalSubalgebra.mem_toSubmodule, mem_thm27S_iff,
      mem_thm27N_iff, Submodule.mem_bot]
    exact ⟨fun ⟨hv, hr, hz, hq⟩ ↦ Prod.ext (TrivSqZeroExt.ext hr hv) (Prod.ext hz hq),
      fun h ↦ by subst h; simp⟩
  · ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : x = (TrivSqZeroExt.inl x.1.fst, x.2.1, x.2.2) +
        (TrivSqZeroExt.inr x.1.snd, 0, 0) :=
      Prod.ext (TrivSqZeroExt.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))
    rw [hx]; exact Submodule.add_mem_sup (by simp) (by simp)

/-- Every idempotent in `DualNumber ℝ × ℂ × ℍ[ℝ]` lies in `thm27S`. -/
theorem thm27_idempotent_mem_S {e : Thm27Witness} (he : IsIdempotentElem e) : e ∈ thm27S := by
  rw [isIdempotentElem_iff] at he
  have hr : e.1.fst * e.1.fst = e.1.fst := by
    simpa only [Prod.fst_mul, TrivSqZeroExt.fst_mul]
      using congrArg (fun x : Thm27Witness ↦ x.1.fst) he
  have hv : e.1.fst * e.1.snd + e.1.snd * e.1.fst = e.1.snd := by
    simpa only [Prod.fst_mul, DualNumber.snd_mul]
      using congrArg (fun x : Thm27Witness ↦ x.1.snd) he
  rw [mem_thm27S_iff]
  rcases mul_eq_zero.mp (by linarith : e.1.fst * (e.1.fst - 1) = 0) with hr0 | hr1
  · rw [hr0] at hv; linarith
  · rw [sub_eq_zero.mp hr1] at hv; linarith

private lemma mem_sqSet_thm27_iff {y : Thm27Witness} :
    y ∈ sqSet (thm27S : Set Thm27Witness) ∪ sqSet (thm27N : Set Thm27Witness) ↔
      ∃ (cr : ℝ) (cz : ℂ) (cq : ℍ[ℝ]), y = (TrivSqZeroExt.inl (cr * cr), cz * cz, cq * cq) := by
  constructor
  · rintro (hy | hy)
    · obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
      rw [SetLike.mem_coe, mem_thm27S_iff] at ha
      exact ⟨a.1.fst, a.2.1, a.2.2, Prod.ext
        (TrivSqZeroExt.ext (by simp) (by simp [ha])) rfl⟩
    · obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
      rw [SetLike.mem_coe, mem_thm27N_iff] at ha
      exact ⟨0, 0, 0, Prod.ext
        (TrivSqZeroExt.ext (by simp [ha.1]) (by simp [ha.1]))
        (Prod.ext (by simp [ha.2.1]) (by simp [ha.2.2]))⟩
  · rintro ⟨cr, cz, cq, rfl⟩
    exact Or.inl (mem_sqSet_iff.mpr ⟨(TrivSqZeroExt.inl cr, cz, cq), by simp,
      Prod.ext (TrivSqZeroExt.ext (by simp) (by simp)) rfl⟩)

private lemma divRing_idem_ann {D : Type*} [DivisionRing D] (a c : D) [Decidable (a = 0)] :
    a * (c * c) * a = 0 ↔
      (if a = 0 then (1 : D) else 0) * (c * c) = c * c ∧
        (c * c) * (if a = 0 then (1 : D) else 0) = c * c := by
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte, zero_mul, mul_zero]
    refine ⟨fun h ↦ ?_, fun ⟨h0, _⟩ ↦ by rw [← h0]; simp⟩
    obtain rfl := divRing_quad_ann ha h; simp

/-- `DualNumber ℝ × ℂ × ℍ[ℝ]` satisfies Condition (A) (`IsAlmostInnerRickart`). -/
theorem isAlmostInnerRickart_thm27 : IsAlmostInnerRickart thm27S thm27N := by
  classical
  rw [isAlmostInnerRickart_iff]
  intro x
  let e : Thm27Witness :=
    (TrivSqZeroExt.inl (if x.1.fst = 0 then 1 else 0),
      if x.2.1 = 0 then 1 else 0, if x.2.2 = 0 then 1 else 0)
  have heid : IsIdempotentElem e := by
    rw [isIdempotentElem_iff]
    refine Prod.ext (TrivSqZeroExt.ext ?_ ?_) (Prod.ext ?_ ?_)
    · rw [Prod.fst_mul, TrivSqZeroExt.fst_mul]
      dsimp [e]; split_ifs <;> simp
    · change (e.1 * e.1).snd = e.1.snd; rw [DualNumber.snd_mul]; simp [e]
    · change e.2.1 * e.2.1 = e.2.1; dsimp [e]; split_ifs <;> simp
    · change e.2.2 * e.2.2 = e.2.2; dsimp [e]; split_ifs <;> simp
  refine ⟨e, heid, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_sqSet_thm27_iff,
    mem_peirceCorner_iff_mul_eq heid]
  refine ⟨fun ⟨hxy, cr, cz, cq, hy⟩ ↦ ?_, fun ⟨⟨hyl, hyr⟩, cr, cz, cq, hy⟩ ↦ ?_⟩
  · subst hy
    obtain ⟨hlr, hrr⟩ := (divRing_idem_ann x.1.fst cr).mp (by
      simpa only [Prod.fst_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, Prod.fst_zero,
        TrivSqZeroExt.fst_zero] using congrArg (fun w : Thm27Witness ↦ w.1.fst) hxy)
    obtain ⟨hlz, hrz⟩ := (divRing_idem_ann x.2.1 cz).mp
      (congrArg (fun w : Thm27Witness ↦ w.2.1) hxy)
    obtain ⟨hlq, hrq⟩ := (divRing_idem_ann x.2.2 cq).mp
      (congrArg (fun w : Thm27Witness ↦ w.2.2) hxy)
    refine ⟨⟨Prod.ext (TrivSqZeroExt.ext (by simp [e, hlr]) ?_) (Prod.ext hlz hlq),
        Prod.ext (TrivSqZeroExt.ext (by simp [e, hrr]) ?_) (Prod.ext hrz hrq)⟩,
      cr, cz, cq, rfl⟩
    · change (e.1 * TrivSqZeroExt.inl (cr * cr)).snd = 0
      rw [DualNumber.snd_mul]; simp [e]
    · change (TrivSqZeroExt.inl (cr * cr) * e.1).snd = 0
      rw [DualNumber.snd_mul]; simp [e]
  · subst hy
    have hxr : x.1.fst * (cr * cr) * x.1.fst = 0 := (divRing_idem_ann x.1.fst cr).mpr
      ⟨by simpa only [e, Prod.fst_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]
          using congrArg (fun w : Thm27Witness ↦ w.1.fst) hyl,
        by simpa only [e, Prod.fst_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]
          using congrArg (fun w : Thm27Witness ↦ w.1.fst) hyr⟩
    have hxz : x.2.1 * (cz * cz) * x.2.1 = 0 := (divRing_idem_ann x.2.1 cz).mpr
      ⟨congrArg (fun w : Thm27Witness ↦ w.2.1) hyl, congrArg (fun w : Thm27Witness ↦ w.2.1) hyr⟩
    have hxq : x.2.2 * (cq * cq) * x.2.2 = 0 := (divRing_idem_ann x.2.2 cq).mpr
      ⟨congrArg (fun w : Thm27Witness ↦ w.2.2) hyl, congrArg (fun w : Thm27Witness ↦ w.2.2) hyr⟩
    have hxv : (x.1 * TrivSqZeroExt.inl (cr * cr) * x.1).snd = 0 := by
      rw [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, DualNumber.snd_mul]
      by_cases hr0 : x.1.fst = 0
      · simp [hr0]
      · obtain rfl := divRing_quad_ann hr0 hxr
        simp
    exact ⟨Prod.ext (TrivSqZeroExt.ext (by simpa [TrivSqZeroExt.fst_mul] using hxr) hxv)
      (Prod.ext hxz hxq), cr, cz, cq, rfl⟩

/-- `DualNumber ℝ × ℂ × ℍ[ℝ]` satisfies universal Condition (B). -/
theorem satisfiesConditionB_thm27 : SatisfiesConditionB thm27S thm27N := by
  rw [satisfiesConditionB_iff]; exact fun _ _ he _ ↦ thm27_idempotent_mem_S he

/-- First Wedderburn idempotent `e₁ = (1, 0, 0)` of `DualNumber ℝ × ℂ × ℍ[ℝ]`. -/
@[expose, simps, nolint defsWithUnderscore] def thm27E1 : Thm27Witness := (1, 0, 0)
/-- Definitional unfolding of `thm27E1`. -/
theorem thm27E1_def : thm27E1 = (1, 0, 0) := rfl
/-- Second Wedderburn idempotent `e₂ = (0, 1, 0)` of `DualNumber ℝ × ℂ × ℍ[ℝ]`. -/
@[expose, simps, nolint defsWithUnderscore] def thm27E2 : Thm27Witness := (0, 1, 0)
/-- Definitional unfolding of `thm27E2`. -/
theorem thm27E2_def : thm27E2 = (0, 1, 0) := rfl
/-- Third Wedderburn idempotent `e₃ = (0, 0, 1)` of `DualNumber ℝ × ℂ × ℍ[ℝ]`. -/
@[expose, simps, nolint defsWithUnderscore] def thm27E3 : Thm27Witness := (0, 0, 1)
/-- Definitional unfolding of `thm27E3`. -/
theorem thm27E3_def : thm27E3 = (0, 0, 1) := rfl

/-- `thm27E1`, `thm27E2`, `thm27E3` are nonzero pairwise orthogonal idempotents in `thm27S`
summing to `1`. -/
theorem thm27_idempotents_orthogonal :
    IsIdempotentElem thm27E1 ∧ IsIdempotentElem thm27E2 ∧ IsIdempotentElem thm27E3 ∧
      thm27E1 ≠ 0 ∧ thm27E2 ≠ 0 ∧ thm27E3 ≠ 0 ∧
      thm27E1 ∈ thm27S ∧ thm27E2 ∈ thm27S ∧ thm27E3 ∈ thm27S ∧
      thm27E1 * thm27E2 = 0 ∧ thm27E2 * thm27E1 = 0 ∧
      thm27E1 * thm27E3 = 0 ∧ thm27E3 * thm27E1 = 0 ∧
      thm27E2 * thm27E3 = 0 ∧ thm27E3 * thm27E2 = 0 ∧
      thm27E1 + thm27E2 + thm27E3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by simp [thm27E1], by simp [thm27E2], by simp [thm27E3],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isIdempotentElem_iff]; simp [thm27E1]
  · rw [isIdempotentElem_iff]; simp [thm27E2]
  · rw [isIdempotentElem_iff]; simp [thm27E3]
  · intro h; exact one_ne_zero (congrArg (fun x : Thm27Witness ↦ x.1.fst) h)
  · intro h; exact one_ne_zero (congrArg (fun x : Thm27Witness ↦ x.2.1) h)
  · intro h; exact one_ne_zero (congrArg (fun x : Thm27Witness ↦ x.2.2) h)
  all_goals simp [thm27E1, thm27E2, thm27E3]

/-- Real Peirce block `e₁ S e₁` of `DualNumber ℝ × ℂ × ℍ[ℝ]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def thm27Block1 : NonUnitalSubalgebra ℝ Thm27Witness where
  carrier := {x : Thm27Witness | x.1.snd = 0 ∧ x.2.1 = 0 ∧ x.2.2 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {a b} ha hb := ⟨by change (a.1 + b.1).snd = 0; simp [ha.1, hb.1],
    by change a.2.1 + b.2.1 = 0; simp [ha.2.1, hb.2.1],
    by change a.2.2 + b.2.2 = 0; simp [ha.2.2, hb.2.2]⟩
  smul_mem' c x hx := ⟨by change (c • x.1).snd = 0; simp [hx.1],
    by change c • x.2.1 = 0; simp [hx.2.1], by change c • x.2.2 = 0; simp [hx.2.2]⟩
  mul_mem' {a b} ha hb := ⟨by change (a.1 * b.1).snd = 0; rw [DualNumber.snd_mul, ha.1, hb.1]; simp,
    by change a.2.1 * b.2.1 = 0; simp [ha.2.1], by change a.2.2 * b.2.2 = 0; simp [ha.2.2]⟩

/-- Definitional unfolding of `thm27Block1`. -/
theorem thm27Block1_def : (thm27Block1 : Set Thm27Witness) =
    {x : Thm27Witness | x.1.snd = 0 ∧ x.2.1 = 0 ∧ x.2.2 = 0} := rfl
/-- Membership characterization for `thm27Block1`. -/
@[simp, grind =] theorem mem_thm27Block1_iff {x : Thm27Witness} :
    x ∈ thm27Block1 ↔ x.1.snd = 0 ∧ x.2.1 = 0 ∧ x.2.2 = 0 := Iff.rfl

/-- Complex Peirce block `e₂ S e₂` of `DualNumber ℝ × ℂ × ℍ[ℝ]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def thm27Block2 : NonUnitalSubalgebra ℝ Thm27Witness where
  carrier := {x : Thm27Witness | x.1 = 0 ∧ x.2.2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {a b} ha hb := ⟨by change a.1 + b.1 = 0; simp [ha.1, hb.1],
    by change a.2.2 + b.2.2 = 0; simp [ha.2, hb.2]⟩
  smul_mem' c x hx := ⟨by change c • x.1 = 0; simp [hx.1],
    by change c • x.2.2 = 0; simp [hx.2]⟩
  mul_mem' {a _} ha _ := ⟨by change a.1 * _ = 0; simp [ha.1],
    by change a.2.2 * _ = 0; simp [ha.2]⟩

/-- Definitional unfolding of `thm27Block2`. -/
theorem thm27Block2_def : (thm27Block2 : Set Thm27Witness) =
    {x : Thm27Witness | x.1 = 0 ∧ x.2.2 = 0} := rfl
/-- Membership characterization for `thm27Block2`. -/
@[simp, grind =] theorem mem_thm27Block2_iff {x : Thm27Witness} :
    x ∈ thm27Block2 ↔ x.1 = 0 ∧ x.2.2 = 0 := Iff.rfl

/-- Quaternion Peirce block `e₃ S e₃` of `DualNumber ℝ × ℂ × ℍ[ℝ]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def thm27Block3 : NonUnitalSubalgebra ℝ Thm27Witness where
  carrier := {x : Thm27Witness | x.1 = 0 ∧ x.2.1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {a b} ha hb := ⟨by change a.1 + b.1 = 0; simp [ha.1, hb.1],
    by change a.2.1 + b.2.1 = 0; simp [ha.2, hb.2]⟩
  smul_mem' c x hx := ⟨by change c • x.1 = 0; simp [hx.1],
    by change c • x.2.1 = 0; simp [hx.2]⟩
  mul_mem' {a _} ha _ := ⟨by change a.1 * _ = 0; simp [ha.1],
    by change a.2.1 * _ = 0; simp [ha.2]⟩

/-- Definitional unfolding of `thm27Block3`. -/
theorem thm27Block3_def : (thm27Block3 : Set Thm27Witness) =
    {x : Thm27Witness | x.1 = 0 ∧ x.2.1 = 0} := rfl
/-- Membership characterization for `thm27Block3`. -/
@[simp, grind =] theorem mem_thm27Block3_iff {x : Thm27Witness} :
    x ∈ thm27Block3 ↔ x.1 = 0 ∧ x.2.1 = 0 := Iff.rfl

/-- Characterization of the three Peirce blocks as `peirceCorner thm27Eᵢ ∩ thm27S`. -/
theorem thm27Blocks_eq_peirceCorner_inter_S :
    (thm27Block1 : Set Thm27Witness) = peirceCorner thm27E1 ∩ thm27S ∧
      (thm27Block2 : Set Thm27Witness) = peirceCorner thm27E2 ∩ thm27S ∧
      (thm27Block3 : Set Thm27Witness) = peirceCorner thm27E3 ∩ thm27S := by
  obtain ⟨he1, he2, he3, _⟩ := thm27_idempotents_orthogonal
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp only [SetLike.mem_coe, mem_thm27Block1_iff, Set.mem_inter_iff,
      mem_peirceCorner_iff_mul_eq he1, mem_thm27S_iff]
    refine ⟨fun ⟨hs, hz, hq⟩ ↦ ⟨⟨Prod.ext (one_mul _) (Prod.ext ?_ ?_),
        Prod.ext (mul_one _) (Prod.ext ?_ ?_)⟩, hs⟩,
      fun ⟨⟨hxl, _⟩, hs⟩ ↦ ⟨hs, (congrArg (fun z : Thm27Witness ↦ z.2.1) hxl).symm.trans
        (zero_mul _), (congrArg (fun z : Thm27Witness ↦ z.2.2) hxl).symm.trans (zero_mul _)⟩⟩
    · simp [hz]
    · simp [hq]
    · simp [hz]
    · simp [hq]
  · ext x; simp only [SetLike.mem_coe, mem_thm27Block2_iff, Set.mem_inter_iff,
      mem_peirceCorner_iff_mul_eq he2, mem_thm27S_iff]
    refine ⟨fun ⟨h1, hq⟩ ↦ ⟨⟨Prod.ext ?_ (Prod.ext (one_mul _) ?_),
        Prod.ext ?_ (Prod.ext (mul_one _) ?_)⟩, by simp [h1]⟩,
      fun ⟨⟨hxl, _⟩, _⟩ ↦ ⟨(congrArg Prod.fst hxl).symm.trans (zero_mul _),
        (congrArg (fun z : Thm27Witness ↦ z.2.2) hxl).symm.trans (zero_mul _)⟩⟩
    · simp [h1]
    · simp [hq]
    · simp [h1]
    · simp [hq]
  · ext x; simp only [SetLike.mem_coe, mem_thm27Block3_iff, Set.mem_inter_iff,
      mem_peirceCorner_iff_mul_eq he3, mem_thm27S_iff]
    refine ⟨fun ⟨h1, hz⟩ ↦ ⟨⟨Prod.ext ?_ (Prod.ext ?_ (one_mul _)),
        Prod.ext ?_ (Prod.ext ?_ (mul_one _))⟩, by simp [h1]⟩,
      fun ⟨⟨hxl, _⟩, _⟩ ↦ ⟨(congrArg Prod.fst hxl).symm.trans (zero_mul _),
        (congrArg (fun z : Thm27Witness ↦ z.2.1) hxl).symm.trans (zero_mul _)⟩⟩
    · simp [h1]
    · simp [hz]
    · simp [h1]
    · simp [hz]

/-- Ring and `ℝ`-linear isomorphism from the first Peirce block `thm27Block1` to `ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def thm27Block1RingEquiv : thm27Block1 ≃+* ℝ where
  toFun x := (x : Thm27Witness).1.fst
  invFun r := ⟨(TrivSqZeroExt.inl r, 0, 0), by simp⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    rw [mem_thm27Block1_iff] at hx
    exact Subtype.ext (Prod.ext (TrivSqZeroExt.ext (by simp) (by simp [hx.1]))
      (Prod.ext hx.2.1.symm hx.2.2.symm))
  right_inv _ := by simp
  map_mul' _ _ := by simp
  map_add' _ _ := by simp
/-- Application formula for `thm27Block1RingEquiv`. -/
@[simp] theorem thm27Block1RingEquiv_apply (x : thm27Block1) :
    thm27Block1RingEquiv x = (x : Thm27Witness).1.fst := rfl
/-- `thm27Block1RingEquiv` is `ℝ`-linear. -/
theorem thm27Block1RingEquiv_map_smul (c : ℝ) (x : thm27Block1) :
    thm27Block1RingEquiv (c • x) = c • thm27Block1RingEquiv x := by simp

/-- Ring and `ℝ`-linear isomorphism from the second Peirce block `thm27Block2` to `ℂ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def thm27Block2RingEquiv : thm27Block2 ≃+* ℂ where
  toFun x := (x : Thm27Witness).2.1
  invFun z := ⟨(0, z, 0), by simp⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    rw [mem_thm27Block2_iff] at hx
    exact Subtype.ext (Prod.ext hx.1.symm (Prod.ext rfl hx.2.symm))
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl
/-- Application formula for `thm27Block2RingEquiv`. -/
@[simp] theorem thm27Block2RingEquiv_apply (x : thm27Block2) :
    thm27Block2RingEquiv x = (x : Thm27Witness).2.1 := rfl
/-- `thm27Block2RingEquiv` is `ℝ`-linear. -/
theorem thm27Block2RingEquiv_map_smul (c : ℝ) (x : thm27Block2) :
    thm27Block2RingEquiv (c • x) = c • thm27Block2RingEquiv x := rfl

/-- Ring and `ℝ`-linear isomorphism from the third Peirce block `thm27Block3` to `ℍ[ℝ]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def thm27Block3RingEquiv : thm27Block3 ≃+* ℍ[ℝ] where
  toFun x := (x : Thm27Witness).2.2
  invFun q := ⟨(0, 0, q), by simp⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    rw [mem_thm27Block3_iff] at hx
    exact Subtype.ext (Prod.ext hx.1.symm (Prod.ext hx.2.symm rfl))
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl
/-- Application formula for `thm27Block3RingEquiv`. -/
@[simp] theorem thm27Block3RingEquiv_apply (x : thm27Block3) :
    thm27Block3RingEquiv x = (x : Thm27Witness).2.2 := rfl
/-- `thm27Block3RingEquiv` is `ℝ`-linear. -/
theorem thm27Block3RingEquiv_map_smul (c : ℝ) (x : thm27Block3) :
    thm27Block3RingEquiv (c • x) = c • thm27Block3RingEquiv x := rfl

private noncomputable def thm27SLinearEquiv : ↥thm27S ≃ₗ[ℝ] (ℝ × ℂ × ℍ[ℝ]) where
  toFun x := ((x : Thm27Witness).1.fst, (x : Thm27Witness).2.1, (x : Thm27Witness).2.2)
  invFun p := ⟨(TrivSqZeroExt.inl p.1, p.2.1, p.2.2), by simp⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    rw [mem_thm27S_iff] at hx
    exact Subtype.ext (Prod.ext (TrivSqZeroExt.ext (by simp) (by simp [hx])) rfl)
  right_inv _ := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := by ext <;> simp

/-- Joint non-vacuity witness for `theorem_2_7_real`: `DualNumber ℝ × ℂ × ℍ[ℝ]` satisfies every
hypothesis of real Theorem 2.10 (`2.7`) with nontrivial nilradical `thm27N ≠ ⊥` and simultaneously
realizes all three Frobenius blocks `ℝ`, `ℂ`, and `ℍ[ℝ]` as Peirce corners of `thm27S`. -/
theorem thm27Witness_properties :
    FiniteDimensional ℝ Thm27Witness ∧
      thm27N ≠ ⊥ ∧
      IsSemisimpleNonUnitalRing thm27S ∧
      IsTwoSided thm27N ∧
      IsNilpotentSubalg thm27N ∧
      IsCompl thm27S.toSubmodule thm27N.toSubmodule ∧
      IsAlmostInnerRickart thm27S thm27N ∧
      SatisfiesConditionB thm27S thm27N ∧
      Nonempty (thm27Block1 ≃+* ℝ) ∧
      Nonempty (thm27Block2 ≃+* ℂ) ∧
      Nonempty (thm27Block3 ≃+* ℍ[ℝ]) :=
  ⟨finiteDimensional_thm27Witness, thm27N_ne_bot, isSemisimpleNonUnitalRing_thm27S,
    isTwoSided_thm27N, isNilpotentSubalg_thm27N, isCompl_thm27S_thm27N,
    isAlmostInnerRickart_thm27, satisfiesConditionB_thm27,
    ⟨thm27Block1RingEquiv⟩, ⟨thm27Block2RingEquiv⟩, ⟨thm27Block3RingEquiv⟩⟩

private theorem thm27S_not_comm (hcomm : ∀ a b : ↥thm27S, a * b = b * a) : False := by
  let qi : ↥thm27S := ⟨(0, 0, ⟨0, 1, 0, 0⟩), rfl⟩
  let qj : ↥thm27S := ⟨(0, 0, ⟨0, 0, 1, 0⟩), rfl⟩
  have h := congrArg (fun z : ↥thm27S ↦ (z : Thm27Witness).2.2.imK) (hcomm qi qj)
  norm_num [qi, qj] at h

/-- Refutation of the homogeneous single-`𝔽` literal reading of real Theorem 2.10 (`2.7`,
`main.tex` L558–560): `thm27S` cannot be isomorphic to `Fin m → ℝ`, `Fin m → ℂ`, or
`Fin m → ℍ[ℝ]` for any `m : ℕ`. -/
theorem thm27_not_homogeneous_blocks (u : ↥thm27S)
    (hul : ∀ x : ↥thm27S, u * x = x) (hur : ∀ x : ↥thm27S, x * u = x) (m : ℕ) :
    let _ : Ring ↥thm27S := nonUnitalRingToRing u hul hur
    let _ : Algebra ℝ ↥thm27S := nonUnitalAlgToAlgebra u hul hur
    ¬ Nonempty (↥thm27S ≃+* (Fin m → ℝ)) ∧
      ¬ Nonempty (↥thm27S ≃+* (Fin m → ℂ)) ∧
      ¬ Nonempty (↥thm27S ≃ₐ[ℝ] (Fin m → ℍ[ℝ])) := by
  let _ : Ring ↥thm27S := nonUnitalRingToRing u hul hur
  let _ : Algebra ℝ ↥thm27S := nonUnitalAlgToAlgebra u hul hur
  refine ⟨fun ⟨φ⟩ ↦ thm27S_not_comm fun a b ↦ φ.injective (by rw [map_mul, map_mul, mul_comm]),
    fun ⟨φ⟩ ↦ thm27S_not_comm fun a b ↦ φ.injective (by rw [map_mul, map_mul, mul_comm]),
    fun ⟨φ⟩ ↦ ?_⟩
  have hfrS : Module.finrank ℝ ↥thm27S = 7 := by
    rw [thm27SLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, Complex.finrank_real_complex, QuaternionAlgebra.finrank_eq_four]
  have hfr_pi := φ.toLinearEquiv.finrank_eq
  rw [Module.finrank_pi_fintype ℝ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    QuaternionAlgebra.finrank_eq_four, smul_eq_mul] at hfr_pi
  change Module.finrank ℝ ↥thm27S = m * 4 at hfr_pi
  omega

end Thm27WitnessSec

/-! ### 6. Decomposable Complex Joint Non-Vacuity Witness (`DualNumber ℂ × ℂ`) -/

section ComplexThm2WitnessSec

/-- Semisimple subalgebra `ℂ × ℂ` (`{x.1.snd = 0}`) of `DualNumber ℂ × ℂ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cdProdS : NonUnitalSubalgebra ℂ (DualNumber ℂ × ℂ) where
  carrier := {x : DualNumber ℂ × ℂ | x.1.snd = 0}
  zero_mem' := rfl
  add_mem' {a b} (ha : a.1.snd = 0) (hb : b.1.snd = 0) := by
    change (a + b).1.snd = 0; simp [ha, hb]
  smul_mem' c x (hx : x.1.snd = 0) := by
    change (c • x).1.snd = 0; simp [hx]
  mul_mem' {a b} (ha : a.1.snd = 0) (hb : b.1.snd = 0) := by
    change (a.1 * b.1).snd = 0; rw [DualNumber.snd_mul, ha, hb]; simp

/-- Membership characterization for `cdProdS`. -/
@[simp, grind =] theorem mem_cdProdS_iff {x : DualNumber ℂ × ℂ} :
    x ∈ cdProdS ↔ x.1.snd = 0 := Iff.rfl

/-- Nilpotent radical `{0} × ℂ ε × {0}` (`{x.1.fst = 0 ∧ x.2 = 0}`) of `DualNumber ℂ × ℂ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cdProdN : NonUnitalSubalgebra ℂ (DualNumber ℂ × ℂ) where
  carrier := {x : DualNumber ℂ × ℂ | x.1.fst = 0 ∧ x.2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {a b} ha hb :=
    ⟨by change (a.1 + b.1).fst = 0; simp [ha.1, hb.1],
      by change a.2 + b.2 = 0; simp [ha.2, hb.2]⟩
  smul_mem' c x hx :=
    ⟨by change (c • x.1).fst = 0; simp [hx.1], by change c • x.2 = 0; simp [hx.2]⟩
  mul_mem' {a b} ha _ :=
    ⟨by change (a.1 * b.1).fst = 0; rw [TrivSqZeroExt.fst_mul, ha.1, zero_mul],
      by change a.2 * b.2 = 0; simp [ha.2]⟩

/-- Membership characterization for `cdProdN`. -/
@[simp, grind =] theorem mem_cdProdN_iff {x : DualNumber ℂ × ℂ} :
    x ∈ cdProdN ↔ x.1.fst = 0 ∧ x.2 = 0 := Iff.rfl

private noncomputable def cdProdSEquivProd : cdProdS ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun x := ((x : DualNumber ℂ × ℂ).1.fst, (x : DualNumber ℂ × ℂ).2)
  invFun p := ⟨(TrivSqZeroExt.inl p.1, p.2), by simp⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    rw [mem_cdProdS_iff] at hx
    exact Subtype.ext (Prod.ext (TrivSqZeroExt.ext (by simp) (by simp [hx])) rfl)
  right_inv _ := by simp
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private lemma cdProd_idempotent_mem_S {e : DualNumber ℂ × ℂ} (he : IsIdempotentElem e) :
    e ∈ cdProdS := by
  rw [isIdempotentElem_iff] at he
  have h1 : IsIdempotentElem e.1 := isIdempotentElem_iff.mpr (congrArg Prod.fst he)
  rcases complexDual_eq_zero_or_one_of_isIdempotentElem h1 with h0 | h1eq
  · simp [h0]
  · simp [h1eq]

private lemma mem_sqSet_cdProd_iff {y : DualNumber ℂ × ℂ} :
    y ∈ sqSet (cdProdS : Set (DualNumber ℂ × ℂ)) ∪
      sqSet (cdProdN : Set (DualNumber ℂ × ℂ)) ↔
      ∃ z₁ z₂ : ℂ, y = (TrivSqZeroExt.inl (z₁ * z₁), z₂ * z₂) := by
  constructor
  · rintro (hy | hy)
    · obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
      rw [SetLike.mem_coe, mem_cdProdS_iff] at ha
      exact ⟨a.1.fst, a.2, Prod.ext
        (TrivSqZeroExt.ext (by simp) (by simp [ha])) rfl⟩
    · obtain ⟨a, ha, rfl⟩ := mem_sqSet_iff.mp hy
      rw [SetLike.mem_coe, mem_cdProdN_iff] at ha
      exact ⟨0, 0, Prod.ext
        (TrivSqZeroExt.ext (by simp [ha.1]) (by simp [ha.1]))
        (by simp [ha.2])⟩
  · rintro ⟨z₁, z₂, rfl⟩
    exact Or.inl (mem_sqSet_iff.mpr ⟨(TrivSqZeroExt.inl z₁, z₂), by simp,
      Prod.ext (TrivSqZeroExt.ext (by simp) (by simp)) rfl⟩)

/-- Joint non-vacuity witness for `theorem_2_forward_complex` (decomposable): `DualNumber ℂ × ℂ`
is finite-dimensional over `ℂ`, has nontrivial two-sided commutative nilpotent ideal
`cdProdN ≠ ⊥`, `finrank ℂ cdProdS = 2`, semisimple `cdProdS`, complementary `cdProdS ⊕ cdProdN`,
and satisfies both `IsAlmostInnerRickart` and universal `SatisfiesConditionB`. -/
theorem cdProd_witness_complex_thm2 :
    FiniteDimensional ℂ (DualNumber ℂ × ℂ) ∧
      cdProdN ≠ ⊥ ∧
      IsSemisimpleNonUnitalRing cdProdS ∧
      Module.finrank ℂ ↥cdProdS = 2 ∧
      IsTwoSided cdProdN ∧
      IsCommSubalg cdProdN ∧
      IsNilpotentSubalg cdProdN ∧
      IsCompl cdProdS.toSubmodule cdProdN.toSubmodule ∧
      IsAlmostInnerRickart cdProdS cdProdN ∧
      SatisfiesConditionB cdProdS cdProdN := by
  have hSss : IsSemisimpleNonUnitalRing cdProdS := by
    rw [isSemisimpleNonUnitalRing_iff]
    let u : cdProdS := ⟨1, rfl⟩
    have hul : ∀ x : cdProdS, u * x = x := fun ⟨x, _⟩ ↦ Subtype.ext (one_mul x)
    have hur : ∀ x : cdProdS, x * u = x := fun ⟨x, _⟩ ↦ Subtype.ext (mul_one x)
    refine ⟨u, hul, hur, ?_⟩
    let R1 : Ring cdProdS := nonUnitalRingToRing u hul hur
    let e : (ℂ × ℂ) ≃+* cdProdS :=
      { toFun := fun p ↦ ⟨(TrivSqZeroExt.inl p.1, p.2), by simp⟩
        invFun := fun x ↦ ((x : DualNumber ℂ × ℂ).1.fst, (x : DualNumber ℂ × ℂ).2)
        left_inv := fun _ ↦ by ext <;> simp
        right_inv := fun ⟨x, hx⟩ ↦ by
          rw [mem_cdProdS_iff] at hx
          exact Subtype.ext (Prod.ext (TrivSqZeroExt.ext (by simp) (by simp [hx])) rfl)
        map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (TrivSqZeroExt.ext (by simp) (by simp)) rfl)
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (TrivSqZeroExt.ext (by simp) (by simp)) rfl) }
    exact @RingEquiv.isSemisimpleRing (ℂ × ℂ) cdProdS inferInstance R1 e inferInstance
  have hdimS : Module.finrank ℂ ↥cdProdS = 2 := by
    rw [cdProdSEquivProd.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hNne : cdProdN ≠ ⊥ := by
    intro h
    have hmem : (DualNumber.eps, (0 : ℂ)) ∈ (⊥ : NonUnitalSubalgebra ℂ (DualNumber ℂ × ℂ)) := by
      rw [← h]; simp
    rw [NonUnitalAlgebra.mem_bot] at hmem
    exact DualNumber.eps_ne_zero (congrArg Prod.fst hmem)
  have hN2 : IsTwoSided cdProdN := by
    rw [isTwoSided_iff]; intro a x hx; rw [mem_cdProdN_iff] at hx
    exact ⟨⟨by change (a.1 * x.1).fst = 0; rw [TrivSqZeroExt.fst_mul, hx.1, mul_zero],
        by change a.2 * x.2 = 0; simp [hx.2]⟩,
      ⟨by change (x.1 * a.1).fst = 0; rw [TrivSqZeroExt.fst_mul, hx.1, zero_mul],
        by change x.2 * a.2 = 0; simp [hx.2]⟩⟩
  have hNcomm : IsCommSubalg cdProdN := by
    rw [isCommSubalg_iff]; intro x _ y _; exact mul_comm x y
  have hNnil : IsNilpotentSubalg cdProdN := by
    rw [isNilpotentSubalg_iff]
    refine ⟨1, fun f hf ↦ ?_⟩
    have h0 := mem_cdProdN_iff.mp (hf 0); have h1 := mem_cdProdN_iff.mp (hf 1)
    rw [prodPow_succ, prodPow_zero]
    refine Prod.ext (TrivSqZeroExt.ext ?_ ?_) ?_
    · change ((f 0).1 * (f 1).1).fst = 0; rw [TrivSqZeroExt.fst_mul, h0.1, zero_mul]
    · change ((f 0).1 * (f 1).1).snd = 0; simp [h0.1, h1.1]
    · change (f 0).2 * (f 1).2 = 0; simp [h0.2]
  have hSN : IsCompl cdProdS.toSubmodule cdProdN.toSubmodule := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Submodule.mem_inf, NonUnitalSubalgebra.mem_toSubmodule, mem_cdProdS_iff,
        mem_cdProdN_iff, Submodule.mem_bot]
      exact ⟨fun ⟨hs, hf, hx2⟩ ↦ Prod.ext (TrivSqZeroExt.ext hf hs) hx2,
        fun h ↦ by subst h; simp⟩
    · ext x
      simp only [Submodule.mem_top, iff_true]
      have hx : x = (TrivSqZeroExt.inl x.1.fst, x.2) + (TrivSqZeroExt.inr x.1.snd, 0) :=
        Prod.ext (TrivSqZeroExt.ext (by simp) (by simp)) (by simp)
      rw [hx]; exact Submodule.add_mem_sup (by simp) (by simp)
  have hA : IsAlmostInnerRickart cdProdS cdProdN := by
    classical
    rw [isAlmostInnerRickart_iff]
    intro x
    let e : DualNumber ℂ × ℂ :=
      (TrivSqZeroExt.inl (if x.1.fst = 0 then 1 else 0), if x.2 = 0 then 1 else 0)
    have heid : IsIdempotentElem e := by
      rw [isIdempotentElem_iff]
      refine Prod.ext (TrivSqZeroExt.ext ?_ ?_) ?_
      · rw [Prod.fst_mul, TrivSqZeroExt.fst_mul]
        dsimp [e]; split_ifs <;> simp
      · change (e.1 * e.1).snd = e.1.snd; rw [DualNumber.snd_mul]; simp [e]
      · change e.2 * e.2 = e.2; dsimp [e]; split_ifs <;> simp
    refine ⟨e, heid, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, mem_innerQuadAnn_singleton_iff, mem_sqSet_cdProd_iff,
      mem_peirceCorner_iff_mul_eq heid]
    refine ⟨fun ⟨hxy, z₁, z₂, hy⟩ ↦ ?_, fun ⟨⟨hyl, hyr⟩, z₁, z₂, hy⟩ ↦ ?_⟩
    · subst hy
      obtain ⟨hl1, hr1⟩ := (divRing_idem_ann x.1.fst z₁).mp (by
        simpa only [Prod.fst_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, Prod.fst_zero,
          TrivSqZeroExt.fst_zero] using congrArg (fun w : DualNumber ℂ × ℂ ↦ w.1.fst) hxy)
      obtain ⟨hl2, hr2⟩ := (divRing_idem_ann x.2 z₂).mp (congrArg Prod.snd hxy)
      refine ⟨⟨Prod.ext (TrivSqZeroExt.ext (by simp [e, hl1]) ?_) hl2,
          Prod.ext (TrivSqZeroExt.ext (by simp [e, hr1]) ?_) hr2⟩, z₁, z₂, rfl⟩
      · change (e.1 * TrivSqZeroExt.inl (z₁ * z₁)).snd = 0; rw [DualNumber.snd_mul]; simp [e]
      · change (TrivSqZeroExt.inl (z₁ * z₁) * e.1).snd = 0; rw [DualNumber.snd_mul]; simp [e]
    · subst hy
      have hx1 : x.1.fst * (z₁ * z₁) * x.1.fst = 0 := (divRing_idem_ann x.1.fst z₁).mpr
        ⟨by simpa only [e, Prod.fst_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]
            using congrArg (fun w : DualNumber ℂ × ℂ ↦ w.1.fst) hyl,
          by simpa only [e, Prod.fst_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]
            using congrArg (fun w : DualNumber ℂ × ℂ ↦ w.1.fst) hyr⟩
      have hx2 : x.2 * (z₂ * z₂) * x.2 = 0 := (divRing_idem_ann x.2 z₂).mpr
        ⟨congrArg Prod.snd hyl, congrArg Prod.snd hyr⟩
      have hxv : (x.1 * TrivSqZeroExt.inl (z₁ * z₁) * x.1).snd = 0 := by
        rw [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, DualNumber.snd_mul]
        by_cases h0 : x.1.fst = 0
        · simp [h0]
        · obtain rfl := divRing_quad_ann h0 hx1; simp
      exact ⟨Prod.ext (TrivSqZeroExt.ext (by simpa [TrivSqZeroExt.fst_mul] using hx1) hxv) hx2,
        z₁, z₂, rfl⟩
  have hB : SatisfiesConditionB cdProdS cdProdN := by
    rw [satisfiesConditionB_iff]; exact fun _ _ he _ ↦ cdProd_idempotent_mem_S he
  exact ⟨inferInstance, hNne, hSss, hdimS, hN2, hNcomm, hNnil, hSN, hA, hB⟩

end ComplexThm2WitnessSec

end Papers.arxiv_2310_11519
