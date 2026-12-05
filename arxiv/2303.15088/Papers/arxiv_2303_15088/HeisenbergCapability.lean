module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahem Yakzan Hasan, Rudra Narayan Padhan,
   "Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
   maps", arXiv:2303.15088, https://arxiv.org/abs/2303.15088. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.15088/README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Heisenberg
public import PaperLib.Algebra.LieSuperalgebra.HomQuotient

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Capability of Heisenberg and Abelian Lie Superalgebras

Formalization of the Heisenberg and abelian capability criteria in Section 1 of Ibrahem Yakzan
Hasan and Rudra Narayan Padhan, "Finite-dimensional nilpotent Lie superalgebras of class two and
skew-supersymmetric bilinear maps" (`arXiv:2303.15088`, lines 176–193):

1. `isCapable_oddHeisenbergModel_iff` (`\label{thm555}`): over any field `F`, for `1 ≤ m`,
   `oddHeisenbergModel F m` ($H_m$) is capable if and only if `m = 1`.
2. `isCapable_abelianModel_iff` (`\label{th4.22}`): over a field `F` with `char F ≠ 2`, for
   `1 ≤ m + n`, `abelianModel F m n` ($A(m \mid n)$) is capable if and only if
   `(m = 0 ∧ n = 1) ∨ 2 ≤ m + n`.
3. `isCapable_evenHeisenbergModel_iff` (`\label{th4.33}`): over a field `F` with `char F ≠ 2, 3`,
   for `1 ≤ m + n`, `evenHeisenbergModel F m n` ($H(m, n)$) is capable if and only if
   `m = 1 ∧ n = 0`.

## Main declarations

- `Papers.«arxiv-2303.15088».isCapable_oddHeisenbergModel_iff`
- `Papers.«arxiv-2303.15088».isCapable_abelianModel_iff`
- `Papers.«arxiv-2303.15088».isCapable_evenHeisenbergModel_iff`
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv

universe u

/-! ### Private central-extension, lifting, and graded isomorphism utilities -/

section Helpers

private lemma bracket_eq_zero_of_mem_center_left {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {x : L} (hx : x ∈ centerSubmodule ℒ) (y : L) : bracket ℒ x y = 0 :=
  (mem_centerSubmodule_iff ℒ).mp hx y

private lemma bracket_eq_zero_of_mem_center_right {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (x : L) {y : L} (hy : y ∈ centerSubmodule ℒ) : bracket ℒ x y = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : L},
      a ∈ ℒ i → b ∈ ℒ j → b ∈ centerSubmodule ℒ → bracket ℒ a b = 0 :=
    fun {i j a b} ha hb hbZ ↦ by
      rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbZ a, smul_zero, neg_zero]
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy)]
  simp

private lemma isCapable_of_surjective_ker_eq_center {F : Type*} {E : Type u} {L : Type*}
    [Field F] [AddCommGroup E] [Module F E] [AddCommGroup L] [Module F L]
    {ℰ : ZMod 2 → Submodule F E} {ℒ : ZMod 2 → Submodule F L}
    [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℰ] [LieSuperalgebra F ℒ]
    (p : Hom _ ℰ ℒ) (hsurj : Function.Surjective p) (hker : p.kerSubmodule = centerSubmodule ℰ) :
    IsCapable.{u} ℒ := by
  refine IsCapable.of_isCentralExtension_center_eq_bot
    ⟨hsurj, le_of_eq hker⟩ (eq_bot_iff.mpr ?_)
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, ← hker, Hom.mem_kerSubmodule_iff] at hz
  simpa using hz

private lemma exists_centralExt_of_isCapable {F : Type*} {L : Type*}
    [Field F] [AddCommGroup L] [Module F L]
    {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (hcap : IsCapable.{u} ℒ) :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module F E)
      (ℰ : ZMod 2 → Submodule F E) (_ : DirectSum.Decomposition ℰ) (_ : LieSuperalgebra F ℰ)
      (p : Hom _ ℰ ℒ), Function.Surjective p ∧ p.kerSubmodule = centerSubmodule ℰ := by
  rw [isCapable_def] at hcap
  rcases hcap with ⟨E, _, _, ℰ, _, _, ⟨e⟩⟩
  let _ := decompositionQuotientGrading ℰ (isGradedIdeal_centerSubmodule ℰ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℰ (isGradedIdeal_centerSubmodule ℰ)
  refine ⟨E, inferInstance, inferInstance, ℰ, inferInstance, inferInstance,
    e.symm.toHom.comp (mkQ ℰ (isGradedIdeal_centerSubmodule ℰ)), ?_, ?_⟩
  · intro l
    obtain ⟨q, hq⟩ := e.symm.surjective l
    obtain ⟨x, hx⟩ := mkQ_surjective ℰ (isGradedIdeal_centerSubmodule ℰ) q
    exact ⟨x, by rw [Hom.comp_apply, LieSuperalgebra.Equiv.coe_toHom, hx, hq]⟩
  · ext z
    have h0 : e.symm 0 = 0 := map_zero e.symm
    rw [Hom.mem_kerSubmodule_iff, Hom.comp_apply, LieSuperalgebra.Equiv.coe_toHom, ← h0,
      e.symm.injective.eq_iff, mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]

private lemma exists_lift_of_mem_grading {F E L : Type*} [Field F]
    [AddCommGroup E] [Module F E] [AddCommGroup L] [Module F L]
    {ℰ : ZMod 2 → Submodule F E} {ℒ : ZMod 2 → Submodule F L}
    [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℰ] [LieSuperalgebra F ℒ]
    (p : Hom _ ℰ ℒ) (hsurj : Function.Surjective p) {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    ∃ e ∈ ℰ i, p e = x := by
  rcases hsurj x with ⟨a, rfl⟩
  refine ⟨proj ℰ i a, proj_mem ℰ i a, ?_⟩
  rw [← p.proj_map i a, proj_of_mem_same ℒ hx]

private lemma bracket_mem_center_of_map_bracket_eq_zero {F E L : Type*} [Field F]
    [AddCommGroup E] [Module F E] [AddCommGroup L] [Module F L]
    {ℰ : ZMod 2 → Submodule F E} {ℒ : ZMod 2 → Submodule F L}
    [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℰ] [LieSuperalgebra F ℒ]
    (p : Hom _ ℰ ℒ) (hker : p.kerSubmodule = centerSubmodule ℰ) {x y : E}
    (hbr : bracket ℒ (p x) (p y) = 0) :
    bracket ℰ x y ∈ centerSubmodule ℰ := by
  rw [← hker, Hom.mem_kerSubmodule_iff, p.map_bracket, hbr]

private lemma sub_mem_center_of_map_eq {F E L : Type*} [Field F]
    [AddCommGroup E] [Module F E] [AddCommGroup L] [Module F L]
    {ℰ : ZMod 2 → Submodule F E} {ℒ : ZMod 2 → Submodule F L}
    [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℰ] [LieSuperalgebra F ℒ]
    (p : Hom _ ℰ ℒ) (hker : p.kerSubmodule = centerSubmodule ℰ) {x y : E}
    (heq : p x = p y) :
    x - y ∈ centerSubmodule ℰ := by
  rw [← hker, Hom.mem_kerSubmodule_iff, map_sub, heq, sub_self]

private lemma bracket_eq_of_sub_mem_center_right {F E : Type*} [Field F]
    [AddCommGroup E] [Module F E]
    (ℰ : ZMod 2 → Submodule F E) [DirectSum.Decomposition ℰ] [LieSuperalgebra F ℰ]
    (v : E) {x y : E} (hxy : x - y ∈ centerSubmodule ℰ) :
    bracket ℰ v x = bracket ℰ v y := by
  have h0 : bracket ℰ v (x - y) = 0 := bracket_eq_zero_of_mem_center_right ℰ v hxy
  rw [map_sub, sub_eq_zero] at h0
  exact h0

private lemma bracket_eq_zero_of_sub_mem_center_of_eq_zero {F E : Type*} [Field F]
    [AddCommGroup E] [Module F E]
    (ℰ : ZMod 2 → Submodule F E) [DirectSum.Decomposition ℰ] [LieSuperalgebra F ℰ]
    (z w w₀ : E) (hsub : w - w₀ ∈ centerSubmodule ℰ) (hw₀ : bracket ℰ z w₀ = 0) :
    bracket ℰ z w = 0 := by
  rw [← sub_add_cancel w w₀, map_add,
    bracket_eq_zero_of_mem_center_right ℰ z hsub, hw₀, zero_add]

private lemma bracket_sum_smul_eq_zero_of_comm {F E ι : Type*} [Field F]
    [AddCommGroup E] [Module F E]
    (ℰ : ZMod 2 → Submodule F E) [DirectSum.Decomposition ℰ] [LieSuperalgebra F ℰ]
    {i j : ZMod 2} {z : E} (hz : z ∈ ℰ i) (s : Finset ι) (c : ι → F) {e : ι → E}
    (he : ∀ k, e k ∈ ℰ j) (hcomm : ∀ k, bracket ℰ (e k) z = 0) :
    bracket ℰ z (∑ k ∈ s, c k • e k) = 0 := by
  simp only [map_sum, map_smul,
    bracket_eq_zero_comm_of_mem ℰ hz (he _) |>.mpr (hcomm _),
    smul_zero, Finset.sum_const_zero]

private lemma bracket_triple_eq_zero_of_map {F E L : Type*} [Field F]
    [AddCommGroup E] [Module F E] [AddCommGroup L] [Module F L]
    {ℰ : ZMod 2 → Submodule F E} {ℒ : ZMod 2 → Submodule F L}
    [DirectSum.Decomposition ℰ] [DirectSum.Decomposition ℒ]
    [LieSuperalgebra F ℰ] [LieSuperalgebra F ℒ]
    (p : Hom _ ℰ ℒ) (hker : p.kerSubmodule = centerSubmodule ℰ) (a : E) {b c : E}
    (hbc : bracket ℒ (p b) (p c) = 0) :
    bracket ℰ a (bracket ℰ b c) = 0 :=
  bracket_eq_zero_of_mem_center_right ℰ a
    (bracket_mem_center_of_map_bracket_eq_zero p hker hbc)

end Helpers

/-! ### Capability of odd-center Heisenberg Lie superalgebras (`\label{thm555}`) -/

section OddHeisenbergCapable

private def oddHeisenbergOneExtGrading (F : Type*) [CommRing F] :
    ZMod 2 → Submodule F (F × (F × F × F)) :=
  Superalgebra.prodGrading F F (F × F × F)

private instance instDecompositionOddHeisenbergOneExtGrading (F : Type*) [CommRing F] :
    DirectSum.Decomposition (oddHeisenbergOneExtGrading F) :=
  Superalgebra.instDecompositionProdGrading F F (F × F × F)

private def oddHeisenbergOneExtBracket (F : Type*) [CommRing F] :
    (F × (F × F × F)) →ₗ[F] (F × (F × F × F)) →ₗ[F] (F × (F × F × F)) :=
  LinearMap.mk₂ F
    (fun u v ↦ (0, (0, u.1 * v.2.1 - u.2.1 * v.1, u.1 * v.2.2.1 - u.2.2.1 * v.1)))
    (fun _ _ _ ↦ Prod.ext (by simp) (Prod.ext (by simp)
      (Prod.ext (by simp; ring) (by simp; ring))))
    (fun _ _ _ ↦ Prod.ext (by simp) (Prod.ext (by simp)
      (Prod.ext (by simp; ring) (by simp; ring))))
    (fun _ _ _ ↦ Prod.ext (by simp) (Prod.ext (by simp)
      (Prod.ext (by simp; ring) (by simp; ring))))
    (fun _ _ _ ↦ Prod.ext (by simp) (Prod.ext (by simp)
      (Prod.ext (by simp; ring) (by simp; ring))))

@[instance_reducible] private def oddHeisenbergOneExt (F : Type*) [CommRing F] :
    LieSuperalgebra F (oddHeisenbergOneExtGrading F) where
  bracket := oddHeisenbergOneExtBracket F
  bracket_mem_grading {i j u v} hu hv := by
    rw [oddHeisenbergOneExtGrading] at hu hv ⊢
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hu2 : u.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hu
      have hv2 : v.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hv
      rw [zero_add, mem_prodGrading_zero_iff]
      simp [oddHeisenbergOneExtBracket, hu2, hv2]
    · rw [zero_add, mem_prodGrading_one_iff]; simp [oddHeisenbergOneExtBracket]
    · rw [add_zero, mem_prodGrading_one_iff]; simp [oddHeisenbergOneExtBracket]
    · have hu1 : u.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hu
      have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
      rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]
      simp [oddHeisenbergOneExtBracket, hu1, hv1]
  bracket_skew {i j u v} hu hv := by
    rw [oddHeisenbergOneExtGrading] at hu hv
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hu2 : u.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hu
      have hv2 : v.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hv
      simp [oddHeisenbergOneExtBracket, hu2, hv2]
    · rw [koszulSign_zero_left, one_smul]
      refine Prod.ext (by simp [oddHeisenbergOneExtBracket])
        (Prod.ext (by simp [oddHeisenbergOneExtBracket]) (Prod.ext ?_ ?_)) <;>
        (simp only [oddHeisenbergOneExtBracket, LinearMap.mk₂_apply, Prod.neg_mk]; ring)
    · rw [koszulSign_zero_right, one_smul]
      refine Prod.ext (by simp [oddHeisenbergOneExtBracket])
        (Prod.ext (by simp [oddHeisenbergOneExtBracket]) (Prod.ext ?_ ?_)) <;>
        (simp only [oddHeisenbergOneExtBracket, LinearMap.mk₂_apply, Prod.neg_mk]; ring)
    · have hu1 : u.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hu
      have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
      simp [oddHeisenbergOneExtBracket, hu1, hv1]
  bracket_jacobi {i j u v} w hu hv := by
    rw [oddHeisenbergOneExtGrading] at hu hv
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hu2 : u.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hu
      have hv2 : v.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hv
      rw [koszulSign_zero_left, one_smul]
      refine Prod.ext (by simp [oddHeisenbergOneExtBracket])
        (Prod.ext (by simp [oddHeisenbergOneExtBracket])
          (Prod.ext (by simp [oddHeisenbergOneExtBracket]) ?_))
      simp only [oddHeisenbergOneExtBracket, LinearMap.mk₂_apply, Prod.snd_add, hu2, hv2]; ring
    · have hu2 : u.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hu
      have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
      rw [koszulSign_zero_left, one_smul]
      refine Prod.ext (by simp [oddHeisenbergOneExtBracket])
        (Prod.ext (by simp [oddHeisenbergOneExtBracket])
          (Prod.ext (by simp [oddHeisenbergOneExtBracket]) ?_))
      simp only [oddHeisenbergOneExtBracket, LinearMap.mk₂_apply, Prod.snd_add, hu2, hv1]; ring
    · have hu1 : u.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hu
      have hv2 : v.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hv
      rw [koszulSign_zero_right, one_smul]
      refine Prod.ext (by simp [oddHeisenbergOneExtBracket])
        (Prod.ext (by simp [oddHeisenbergOneExtBracket])
          (Prod.ext (by simp [oddHeisenbergOneExtBracket]) ?_))
      simp only [oddHeisenbergOneExtBracket, LinearMap.mk₂_apply, Prod.snd_add, hu1, hv2]; ring
    · have hu1 : u.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hu
      have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
      simp [oddHeisenbergOneExtBracket, hu1, hv1]

private lemma isCapable_oddHeisenbergModel_one (F : Type u) [Field F] :
    let _ := oddHeisenbergModel F 1
    IsCapable.{u} (oddHeisenbergGrading F 1) := by
  let _ := oddHeisenbergModel F 1
  let _ := oddHeisenbergOneExt F
  let p : Hom _ (oddHeisenbergOneExtGrading F) (oddHeisenbergGrading F 1) :=
    { toLinearMap :=
        { toFun := fun u ↦ (fun _ ↦ u.1, (fun _ ↦ u.2.1, u.2.2.1))
          map_add' := fun _ _ ↦ by ext <;> rfl
          map_smul' := fun _ _ ↦ by ext <;> rfl }
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i u hu ↦ by
        rw [add_zero, oddHeisenbergGrading_def]
        rw [oddHeisenbergOneExtGrading] at hu
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [mem_prodGrading_zero_iff] at hu ⊢
          exact Prod.ext (funext fun _ ↦ congrArg Prod.fst hu) (congrArg (fun q ↦ q.2.1) hu)
        · rw [mem_prodGrading_one_iff] at hu ⊢
          exact funext fun _ ↦ hu
      map_bracket' := fun u v ↦ by
        rw [oddHeisenbergModel_bracket_apply]
        change (fun _ ↦ (0 : F), (fun _ ↦ (0 : F), u.1 * v.2.1 - u.2.1 * v.1)) =
          (0, (0, ∑ j : Fin 1, (u.1 * v.2.1 - v.1 * u.2.1)))
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        ring }
  refine isCapable_of_surjective_ker_eq_center p
    (fun y ↦ ⟨(y.1 0, (y.2.1 0, y.2.2, 0)),
      Prod.ext (funext fun k ↦ by fin_cases k; rfl)
        (Prod.ext (funext fun k ↦ by fin_cases k; rfl) rfl)⟩) ?_
  ext u
  rw [Hom.mem_kerSubmodule_iff, mem_centerSubmodule_iff]
  refine ⟨fun hp v ↦ ?_, fun hz ↦ ?_⟩
  · have hx : u.1 = 0 := congrFun (congrArg Prod.fst hp) 0
    have hy : u.2.1 = 0 := congrFun (congrArg (fun q ↦ q.2.1) hp) 0
    have hz : u.2.2.1 = 0 := congrArg (fun q ↦ q.2.2) hp
    change (0, (0, u.1 * v.2.1 - u.2.1 * v.1, u.1 * v.2.2.1 - u.2.2.1 * v.1)) = 0
    simp [hx, hy, hz]
  · have h1 := congrArg (fun q : F × (F × F × F) ↦ q.2.2.1) (hz (0, (1, 0, 0)))
    have h2 := congrArg (fun q : F × (F × F × F) ↦ q.2.2.1) (hz (1, (0, 0, 0)))
    have h3 := congrArg (fun q : F × (F × F × F) ↦ q.2.2.2) (hz (1, (0, 0, 0)))
    change u.1 * 1 - u.2.1 * 0 = 0 at h1
    change u.1 * 0 - u.2.1 * 1 = 0 at h2
    change u.1 * 0 - u.2.2.1 * 1 = 0 at h3
    simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2 h3
    refine Prod.ext (funext fun k ↦ by fin_cases k; exact h1)
      (Prod.ext (funext fun k ↦ by fin_cases k; exact h2) h3)

private lemma not_isCapable_oddHeisenbergModel_of_two_le (F : Type u) [Field F]
    {m : ℕ} (hm : 2 ≤ m) :
    let _ := oddHeisenbergModel F m
    ¬ IsCapable.{u} (oddHeisenbergGrading F m) := by
  intro _ hcap
  rcases exists_centralExt_of_isCapable hcap with ⟨E, _, _, ℰ, _, _, p, hp_surj, hp_ker⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp only [i₀, i₁] at hval; omega
  let x (j : Fin m) : (Fin m → F) × ((Fin m → F) × F) := (Pi.single j 1, 0)
  let y (j : Fin m) : (Fin m → F) × ((Fin m → F) × F) := (0, (Pi.single j 1, 0))
  let z : (Fin m → F) × ((Fin m → F) × F) := (0, (0, 1))
  have hx_mem : ∀ j, x j ∈ oddHeisenbergGrading F m 0 := fun _ ↦ by
    rw [oddHeisenbergGrading_def, mem_prodGrading_zero_iff]
  have hy_mem : ∀ j, y j ∈ oddHeisenbergGrading F m 1 := fun _ ↦ by
    rw [oddHeisenbergGrading_def, mem_prodGrading_one_iff]
  choose ex hex0 hexp using fun j ↦ exists_lift_of_mem_grading p hp_surj (hx_mem j)
  choose ey hey1 heyp using fun j ↦ exists_lift_of_mem_grading p hp_surj (hy_mem j)
  let z' : E := bracket ℰ (ex i₀) (ey i₀)
  have hz'_mem : z' ∈ ℰ 1 := by
    simpa only [zero_add] using bracket_mem_grading (hex0 i₀) (hey1 i₀)
  have hpz' : p z' = z := by
    rw [p.map_bracket, hexp i₀, heyp i₀]
    ext <;> simp [x, y, z, Pi.single_apply]
  have h_br_same : ∀ j : Fin m, bracket ℰ (ex j) (ey j) - z' ∈ centerSubmodule ℰ := by
    intro j
    refine sub_mem_center_of_map_eq p hp_ker ?_
    rw [hpz', p.map_bracket, hexp j, heyp j]
    ext <;> simp [x, y, z, Pi.single_apply]
  have hex_comm : ∀ j : Fin m, bracket ℰ (ex j) z' = 0 := by
    intro j
    by_cases hj : j = i₀
    · subst hj
      rw [← bracket_eq_of_sub_mem_center_right ℰ (ex i₀) (h_br_same i₁)]
      have hcyc := bracket_jacobi_cyclic ℰ (hex0 i₀) (hex0 i₁) (hey1 i₁)
      rw [koszulSign_zero_right, koszulSign_zero_left, koszulSign_zero_right,
        one_smul, one_smul, one_smul] at hcyc
      have hc1 : bracket ℰ (ex i₁) (bracket ℰ (ey i₁) (ex i₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [heyp i₁, hexp i₀]
          ext <;> simp [x, y, Pi.single_apply, hi₀₁.symm])
      have hc2 : bracket ℰ (ey i₁) (bracket ℰ (ex i₀) (ex i₁)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [hexp i₀, hexp i₁]
          ext <;> simp [x])
      rw [hc1, hc2, add_zero, add_zero] at hcyc
      exact hcyc
    · have hcyc := bracket_jacobi_cyclic ℰ (hex0 j) (hex0 i₀) (hey1 i₀)
      rw [koszulSign_zero_right, koszulSign_zero_left, koszulSign_zero_right,
        one_smul, one_smul, one_smul] at hcyc
      have hc1 : bracket ℰ (ex i₀) (bracket ℰ (ey i₀) (ex j)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [heyp i₀, hexp j]
          ext <;> simp [x, y, Pi.single_apply, Ne.symm hj])
      have hc2 : bracket ℰ (ey i₀) (bracket ℰ (ex j) (ex i₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [hexp j, hexp i₀]
          ext <;> simp [x])
      rw [hc1, hc2, add_zero, add_zero] at hcyc
      exact hcyc
  have hey_comm : ∀ j : Fin m, bracket ℰ (ey j) z' = 0 := by
    intro j
    by_cases hj : j = i₀
    · subst hj
      rw [← bracket_eq_of_sub_mem_center_right ℰ (ey i₀) (h_br_same i₁)]
      have hcyc := bracket_jacobi_cyclic ℰ (hey1 i₀) (hex0 i₁) (hey1 i₁)
      rw [koszulSign_one_one, koszulSign_zero_left, koszulSign_zero_right,
        Units.neg_smul, one_smul, one_smul, one_smul] at hcyc
      have hc1 : bracket ℰ (ex i₁) (bracket ℰ (ey i₁) (ey i₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [heyp i₁, heyp i₀]
          ext <;> simp [y])
      have hc2 : bracket ℰ (ey i₁) (bracket ℰ (ey i₀) (ex i₁)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [heyp i₀, hexp i₁]
          ext <;> simp [x, y, Pi.single_apply, hi₀₁])
      rw [hc1, hc2, add_zero, add_zero, neg_eq_zero] at hcyc
      exact hcyc
    · have hcyc := bracket_jacobi_cyclic ℰ (hey1 j) (hex0 i₀) (hey1 i₀)
      rw [koszulSign_one_one, koszulSign_zero_left, koszulSign_zero_right,
        Units.neg_smul, one_smul, one_smul, one_smul] at hcyc
      have hc1 : bracket ℰ (ex i₀) (bracket ℰ (ey i₀) (ey j)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [heyp i₀, heyp j]
          ext <;> simp [y])
      have hc2 : bracket ℰ (ey i₀) (bracket ℰ (ey j) (ex i₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [heyp j, hexp i₀]
          ext <;> simp [x, y, Pi.single_apply, hj])
      rw [hc1, hc2, add_zero, add_zero, neg_eq_zero] at hcyc
      exact hcyc
  have hz'_comm : bracket ℰ z' z' = 0 := by
    have hjac := bracket_jacobi (ey i₀) hz'_mem (hex0 i₀)
    rw [koszulSign_zero_right, one_smul,
      bracket_eq_zero_comm_of_mem ℰ hz'_mem (hey1 i₀) |>.mpr (hey_comm i₀),
      bracket_eq_zero_comm_of_mem ℰ hz'_mem (hex0 i₀) |>.mpr (hex_comm i₀),
      map_zero, LinearMap.zero_apply, map_zero, add_zero] at hjac
    change bracket ℰ z' (bracket ℰ (ex i₀) (ey i₀)) = 0
    exact hjac
  have hz'_center : z' ∈ centerSubmodule ℰ := by
    refine (mem_centerSubmodule_iff ℰ).mpr fun w ↦ ?_
    let u := (p w).1
    let v := (p w).2.1
    let r := (p w).2.2
    let w₀ : E := (∑ j : Fin m, u j • ex j) + (∑ j : Fin m, v j • ey j) + r • z'
    have hpw : p w = p w₀ := by
      simp only [w₀, map_add, map_sum, map_smul, hexp, heyp, hpz']
      ext k <;> simp [u, v, r, x, y, z, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    refine bracket_eq_zero_of_sub_mem_center_of_eq_zero ℰ z' w w₀
      (sub_mem_center_of_map_eq p hp_ker hpw) ?_
    simp only [w₀, map_add, map_smul,
      bracket_sum_smul_eq_zero_of_comm ℰ hz'_mem _ _ hex0 hex_comm,
      bracket_sum_smul_eq_zero_of_comm ℰ hz'_mem _ _ hey1 hey_comm,
      hz'_comm, smul_zero, add_zero]
  rw [← hp_ker, Hom.mem_kerSubmodule_iff, hpz'] at hz'_center
  exact absurd (congrArg (fun q ↦ q.2.2) hz'_center) one_ne_zero

/-- **Theorem 1.3 (`\label{thm555}`)**: Over any field `F`, for `1 ≤ m`, the odd-center
Heisenberg Lie superalgebra `oddHeisenbergModel F m` ($H_m$) is capable if and only if
`m = 1`. -/
theorem isCapable_oddHeisenbergModel_iff (F : Type u) [Field F] {m : ℕ} (hm : 1 ≤ m) :
    let _ := oddHeisenbergModel F m
    IsCapable.{u} (oddHeisenbergGrading F m) ↔ m = 1 := by
  let _ := oddHeisenbergModel F m
  refine ⟨fun hcap ↦ ?_, fun hm1 ↦ hm1 ▸ isCapable_oddHeisenbergModel_one F⟩
  by_contra hm_ne
  exact not_isCapable_oddHeisenbergModel_of_two_le F (by omega) hcap

end OddHeisenbergCapable

/-! ### Capability of abelian Lie superalgebras (`\label{th4.22}`) -/

section AbelianCapable

private lemma not_isCapable_abelianModel_one_zero (F : Type u) [Field F] [NeZero (2 : F)] :
    let _ := abelianModel F 1 0
    ¬ IsCapable.{u} (abelianGrading F 1 0) := by
  have : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
  intro _ hcap
  rcases exists_centralExt_of_isCapable hcap with ⟨E, _, _, ℰ, _, _, p, hp_surj, hp_ker⟩
  let x₀ : (Fin 1 → F) × (Fin 0 → F) := (fun _ ↦ 1, 0)
  obtain ⟨e₀, he₀0, he₀p⟩ := exists_lift_of_mem_grading p hp_surj
    (show x₀ ∈ abelianGrading F 1 0 0 by rw [abelianGrading_def, mem_prodGrading_zero_iff])
  have he₀_center : e₀ ∈ centerSubmodule ℰ := by
    refine (mem_centerSubmodule_iff ℰ).mpr fun w ↦ ?_
    let r : F := (p w).1 0
    have hpw : p w = p (r • e₀) := by
      rw [map_smul, he₀p]
      ext i <;> first | fin_cases i; simp [r, x₀] | fin_cases i
    have hw_sub : w - r • e₀ ∈ centerSubmodule ℰ := sub_mem_center_of_map_eq p hp_ker hpw
    rw [← sub_add_cancel w (r • e₀), map_add,
      bracket_eq_zero_of_mem_center_right ℰ e₀ hw_sub, map_smul,
      bracket_self_eq_zero_of_mem_zero ℰ he₀0, smul_zero, zero_add]
  rw [← hp_ker, Hom.mem_kerSubmodule_iff, he₀p] at he₀_center
  exact absurd (congrFun (congrArg Prod.fst he₀_center) 0) one_ne_zero

private lemma isCapable_abelianModel_zero_one (F : Type u) [Field F] :
    let _ := abelianModel F 0 1
    IsCapable.{u} (abelianGrading F 0 1) := by
  let _ := abelianModel F 0 1
  let _ := evenHeisenbergModel F 0 1
  let p : Hom _ (evenHeisenbergGrading F 0 1) (abelianGrading F 0 1) :=
    { toLinearMap :=
        { toFun := fun u ↦ (0, u.2)
          map_add' := fun _ _ ↦ Prod.ext (by simp) rfl
          map_smul' := fun _ _ ↦ Prod.ext (by simp) rfl }
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i u hu ↦ by
        rw [add_zero, abelianGrading_def]
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [evenHeisenbergGrading_def, mem_prodGrading_zero_iff] at hu
          rw [mem_prodGrading_zero_iff]; exact hu
        · rw [mem_prodGrading_one_iff]
      map_bracket' := fun _ _ ↦ by
        rw [evenHeisenbergModel_bracket_apply, abelianModel_bracket_apply]; rfl }
  refine isCapable_of_surjective_ker_eq_center p
    (fun y ↦ ⟨(((0, 0, 0)), y.2), Prod.ext (funext fun i ↦ Fin.elim0 i) rfl⟩) ?_
  ext u
  rw [Hom.mem_kerSubmodule_iff, mem_centerSubmodule_iff]
  refine ⟨fun hp v ↦ ?_, fun hz ↦ ?_⟩
  · have hu2 : u.2 = 0 := congrArg Prod.snd hp
    refine Prod.ext (Prod.ext (by ext i; fin_cases i) (Prod.ext (by ext i; fin_cases i) ?_))
      (by ext i; fin_cases i; simp [evenHeisenbergModel_bracket_apply])
    simp [evenHeisenbergModel_bracket_apply, hu2]
  · ext i
    · fin_cases i
    · fin_cases i
      have h := congrArg (fun q : ((Fin 0 → F) × (Fin 0 → F) × F) × (Fin 1 → F) ↦ q.1.2.2)
        (hz (0, fun _ ↦ 1))
      simp only [evenHeisenbergModel_bracket_apply, Finset.univ_eq_empty, Finset.sum_empty,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one, zero_add] at h
      exact h

private def abelianExtDeg (m N : ℕ) (k : Fin N) : ZMod 2 := if k.1 < m then 0 else 1

private def abelianExtNext {N : ℕ} (hN : 2 ≤ N) (k : Fin N) : Fin N :=
  ⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩

private lemma abelianExtNext_ne {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    abelianExtNext hN k ≠ k := by
  intro h
  have hval := congrArg Fin.val h
  dsimp only [abelianExtNext] at hval
  have hk : k.1 < N := k.2
  by_cases hlast : k.1 + 1 < N
  · rw [Nat.mod_eq_of_lt hlast] at hval; omega
  · have heq : k.1 + 1 = N := by omega
    rw [heq, Nat.mod_self] at hval; omega

private def abelianExtGrading (F : Type*) [CommRing F] (m n : ℕ) :
    ZMod 2 → Submodule F (((Fin m → F) × (Fin n → F)) × (Fin (m + n) → F)) :=
  fun i ↦
    { carrier :=
        {u | u.1 ∈ abelianGrading F m n i ∧ ∀ k : Fin (m + n),
          abelianExtDeg m (m + n) k + abelianExtDeg m (m + n) ⟨(k.1 + 1) % (m + n),
            Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩ ≠ i → u.2 k = 0}
      zero_mem' := ⟨zero_mem _, fun _ _ ↦ rfl⟩
      add_mem' := fun ha hb ↦ ⟨add_mem ha.1 hb.1, fun k hk ↦ by simp [ha.2 k hk, hb.2 k hk]⟩
      smul_mem' := fun r _ ha ↦ ⟨Submodule.smul_mem _ r ha.1, fun k hk ↦ by simp [ha.2 k hk]⟩ }

private lemma mem_abelianExtGrading_iff {F : Type*} [CommRing F] {m n : ℕ}
    {i : ZMod 2} {u : ((Fin m → F) × (Fin n → F)) × (Fin (m + n) → F)} :
    u ∈ abelianExtGrading F m n i ↔
      u.1 ∈ abelianGrading F m n i ∧ ∀ k : Fin (m + n),
        abelianExtDeg m (m + n) k + abelianExtDeg m (m + n) ⟨(k.1 + 1) % (m + n),
          Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩ ≠ i → u.2 k = 0 :=
  Iff.rfl

private instance instDecompositionAbelianExtGrading (F : Type*) [CommRing F] (m n : ℕ) :
    DirectSum.Decomposition (abelianExtGrading F m n) :=
  let q (i : ZMod 2) :
      (((Fin m → F) × (Fin n → F)) × (Fin (m + n) → F)) →ₗ[F]
        ↥(abelianExtGrading F m n i) :=
    { toFun := fun u ↦
        ⟨(proj (abelianGrading F m n) i u.1,
          fun k ↦ if abelianExtDeg m (m + n) k +
            abelianExtDeg m (m + n) ⟨(k.1 + 1) % (m + n),
              Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩ = i then u.2 k else 0),
         proj_mem (abelianGrading F m n) i u.1,
         fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk⟩
      map_add' := fun u v ↦ Subtype.ext (Prod.ext (map_add _ _ _) (funext fun k ↦ by
        simp only [Submodule.coe_add, Prod.snd_add, Pi.add_apply]; split_ifs with hk1
        · rfl
        · exact (add_zero 0).symm))
      map_smul' := fun r u ↦ Subtype.ext (Prod.ext (map_smul _ _ _) (funext fun k ↦ by
        simp only [Submodule.coe_smul, Prod.smul_snd, Pi.smul_apply]; split_ifs with hk1
        · rfl
        · exact (smul_zero _).symm)) }
  DirectSum.Decomposition.ofLinearMap (abelianExtGrading F m n)
    ((DirectSum.lof F (ZMod 2) (fun i ↦ ↥(abelianExtGrading F m n i)) 0).comp (q 0) +
      (DirectSum.lof F (ZMod 2) (fun i ↦ ↥(abelianExtGrading F m n i)) 1).comp (q 1))
    (LinearMap.ext fun u ↦ by
      simp only [q, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      refine Prod.ext (proj_zero_add_proj_one (abelianGrading F m n) u.1) (funext fun k ↦ ?_)
      simp only [Prod.snd_add, Pi.add_apply]
      split_ifs with h0 h1 h2
      · exfalso; rw [h0] at h1; revert h1; decide
      · exact add_zero _
      · exact zero_add _
      · exfalso
        rcases eq_zero_or_eq_one (abelianExtDeg m (m + n) k +
          abelianExtDeg m (m + n) ⟨(k.1 + 1) % (m + n),
            Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩) with heq | heq
        · exact h0 heq
        · exact h2 heq)
    (DirectSum.linearMap_ext F fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : q 0 y.1 = y := Subtype.ext (Prod.ext (proj_of_mem_same _ y.2.1) (funext fun k ↦ by
          dsimp only [q, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with hk
          · rfl
          · exact (y.2.2 k hk).symm))
        have h1 : q 1 y.1 = 0 := Subtype.ext (Prod.ext
          (proj_of_mem_ne _ y.2.1 (by decide)) (funext fun k ↦ by
            dsimp only [q, LinearMap.coe_mk, AddHom.coe_mk]
            split_ifs with hk
            · exact y.2.2 k (by rw [hk]; decide)
            · rfl))
        rw [h0, h1, map_zero, add_zero]
      · have h0 : q 0 y.1 = 0 := Subtype.ext (Prod.ext
          (proj_of_mem_ne _ y.2.1 (by decide)) (funext fun k ↦ by
            dsimp only [q, LinearMap.coe_mk, AddHom.coe_mk]
            split_ifs with hk
            · exact y.2.2 k (by rw [hk]; decide)
            · rfl))
        have h1 : q 1 y.1 = y := Subtype.ext (Prod.ext (proj_of_mem_same _ y.2.1) (funext fun k ↦ by
          dsimp only [q, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with hk
          · rfl
          · exact (y.2.2 k hk).symm))
        rw [h0, h1, map_zero, zero_add])

private def abelianExtCoord (F : Type*) {m n : ℕ}
    (v : (Fin m → F) × (Fin n → F)) : Fin (m + n) → F :=
  Sum.elim v.1 v.2 ∘ finSumFinEquiv.symm

private lemma abelianExtCoord_add (F : Type*) [CommRing F] {m n : ℕ}
    (u v : (Fin m → F) × (Fin n → F)) :
    abelianExtCoord F (u + v) = abelianExtCoord F u + abelianExtCoord F v := by
  ext k; simp only [abelianExtCoord, Function.comp_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  cases finSumFinEquiv.symm k <;> rfl

private lemma abelianExtCoord_smul (F : Type*) [CommRing F] {m n : ℕ}
    (r : F) (v : (Fin m → F) × (Fin n → F)) :
    abelianExtCoord F (r • v) = r • abelianExtCoord F v := by
  ext k; simp only [abelianExtCoord, Function.comp_apply, Pi.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  cases finSumFinEquiv.symm k <;> rfl

private lemma abelianExtCoord_eq_zero_of_mem {F : Type*} [CommRing F] {m n : ℕ}
    {i : ZMod 2} {v : (Fin m → F) × (Fin n → F)} (hv : v ∈ abelianGrading F m n i)
    (k : Fin (m + n)) (hk : abelianExtDeg m (m + n) k ≠ i) :
    abelianExtCoord F v k = 0 := by
  dsimp only [abelianExtCoord, Function.comp_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · have hv2 : v.2 = 0 := (mem_prodGrading_zero_iff F _ _).mp hv
    have hge : ¬ k.1 < m := fun hlt ↦ hk (by simp [abelianExtDeg, hlt])
    have hsum : finSumFinEquiv.symm k = Sum.inr ⟨k.1 - m, by omega⟩ := by
      apply finSumFinEquiv.injective; ext; simp [finSumFinEquiv_apply_right]; omega
    rw [hsum, Sum.elim_inr, hv2, Pi.zero_apply]
  · have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
    have hlt : k.1 < m := by by_contra hge; apply hk; simp [abelianExtDeg, hge]
    have hsum : finSumFinEquiv.symm k = Sum.inl ⟨k.1, hlt⟩ := by
      apply finSumFinEquiv.injective; ext; simp [finSumFinEquiv_apply_left]
    rw [hsum, Sum.elim_inl, hv1, Pi.zero_apply]

private def abelianExtCell (F : Type*) [CommRing F] (m n : ℕ) (k : Fin (m + n))
    (a b c d : F) : F :=
  if abelianExtDeg m (m + n) k = 1 ∧
      abelianExtDeg m (m + n) ⟨(k.1 + 1) % (m + n), Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩ = 1
  then a * d + b * c
  else a * d - b * c

private lemma abelianExtCell_add_left (F : Type*) [CommRing F] (m n : ℕ) (k : Fin (m + n))
    (a₁ a₂ b₁ b₂ c d : F) :
    abelianExtCell F m n k (a₁ + a₂) (b₁ + b₂) c d =
      abelianExtCell F m n k a₁ b₁ c d + abelianExtCell F m n k a₂ b₂ c d := by
  dsimp only [abelianExtCell]; split_ifs <;> ring

private lemma abelianExtCell_smul_left (F : Type*) [CommRing F] (m n : ℕ) (k : Fin (m + n))
    (r a b c d : F) :
    abelianExtCell F m n k (r * a) (r * b) c d = r * abelianExtCell F m n k a b c d := by
  dsimp only [abelianExtCell]; split_ifs <;> ring

private lemma abelianExtCell_add_right (F : Type*) [CommRing F] (m n : ℕ) (k : Fin (m + n))
    (a b c₁ c₂ d₁ d₂ : F) :
    abelianExtCell F m n k a b (c₁ + c₂) (d₁ + d₂) =
      abelianExtCell F m n k a b c₁ d₁ + abelianExtCell F m n k a b c₂ d₂ := by
  dsimp only [abelianExtCell]; split_ifs <;> ring

private lemma abelianExtCell_smul_right (F : Type*) [CommRing F] (m n : ℕ) (k : Fin (m + n))
    (r a b c d : F) :
    abelianExtCell F m n k a b (r * c) (r * d) = r * abelianExtCell F m n k a b c d := by
  dsimp only [abelianExtCell]; split_ifs <;> ring

private def abelianExtBracket (F : Type*) [CommRing F] (m n : ℕ) :
    (((Fin m → F) × (Fin n → F)) × (Fin (m + n) → F)) →ₗ[F]
    (((Fin m → F) × (Fin n → F)) × (Fin (m + n) → F)) →ₗ[F]
    (((Fin m → F) × (Fin n → F)) × (Fin (m + n) → F)) :=
  LinearMap.mk₂ F
    (fun u v ↦
      (0, fun k ↦
        let k' : Fin (m + n) := ⟨(k.1 + 1) % (m + n), Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩
        abelianExtCell F m n k (abelianExtCoord F u.1 k) (abelianExtCoord F u.1 k')
          (abelianExtCoord F v.1 k) (abelianExtCoord F v.1 k')))
    (fun u₁ u₂ v ↦ Prod.ext (by simp) (funext fun k ↦ by
      simp only [Prod.fst_add, abelianExtCoord_add, Prod.snd_add, Pi.add_apply,
        abelianExtCell_add_left]))
    (fun r u v ↦ Prod.ext (by simp) (funext fun k ↦ by
      simp only [Prod.smul_fst, abelianExtCoord_smul, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, abelianExtCell_smul_left]))
    (fun u v₁ v₂ ↦ Prod.ext (by simp) (funext fun k ↦ by
      simp only [Prod.fst_add, abelianExtCoord_add, Prod.snd_add, Pi.add_apply,
        abelianExtCell_add_right]))
    (fun r u v ↦ Prod.ext (by simp) (funext fun k ↦ by
      simp only [Prod.smul_fst, abelianExtCoord_smul, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, abelianExtCell_smul_right]))

@[instance_reducible] private def abelianExt (F : Type*) [CommRing F] (m n : ℕ) :
    LieSuperalgebra F (abelianExtGrading F m n) where
  bracket := abelianExtBracket F m n
  bracket_mem_grading {i j u v} hu hv := by
    rw [mem_abelianExtGrading_iff] at hu hv ⊢
    dsimp only [abelianExtBracket, LinearMap.mk₂_apply]
    refine ⟨zero_mem (abelianGrading F m n (i + j)), fun k hk ↦ ?_⟩
    set k' : Fin (m + n) := ⟨(k.1 + 1) % (m + n), Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩
    by_cases hki : abelianExtDeg m (m + n) k = i
    · have hk'j : abelianExtDeg m (m + n) k' ≠ j := fun h ↦ hk (by rw [hki, h])
      have hv2 := abelianExtCoord_eq_zero_of_mem hv.1 k' hk'j
      by_cases hij : i = j
      · have hu2 := abelianExtCoord_eq_zero_of_mem hu.1 k' (by rw [hij]; exact hk'j)
        simp [abelianExtCell, hu2, hv2]
      · have hv1 := abelianExtCoord_eq_zero_of_mem hv.1 k (by rw [hki]; exact hij)
        simp [abelianExtCell, hv1, hv2]
    · have hu1 := abelianExtCoord_eq_zero_of_mem hu.1 k hki
      by_cases hk'i : abelianExtDeg m (m + n) k' = i
      · have hkj : abelianExtDeg m (m + n) k ≠ j := fun h ↦ hk (by rw [hk'i, h, add_comm])
        have hv1 := abelianExtCoord_eq_zero_of_mem hv.1 k hkj
        simp [abelianExtCell, hu1, hv1]
      · have hu2 := abelianExtCoord_eq_zero_of_mem hu.1 k' hk'i
        simp [abelianExtCell, hu1, hu2]
  bracket_skew {i j u v} hu hv := by
    rw [mem_abelianExtGrading_iff] at hu hv
    refine Prod.ext (by simp [abelianExtBracket]) (funext fun k ↦ ?_)
    dsimp only [abelianExtBracket, LinearMap.mk₂_apply, Prod.snd_neg, Pi.neg_apply]
    set k' : Fin (m + n) := ⟨(k.1 + 1) % (m + n), Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩
    have hk'_eq :
        (⟨(k.1 + 1) % (m + n), Nat.mod_lt _ (Nat.zero_lt_of_lt k.2)⟩ : Fin (m + n)) = k' := rfl
    by_cases h11 : abelianExtDeg m (m + n) k = 1 ∧ abelianExtDeg m (m + n) k' = 1
    · by_cases hi1 : i = 1
      · by_cases hj1 : j = 1
        · subst hi1; subst hj1
          rw [koszulSign_one_one, Units.neg_smul, one_smul, Prod.snd_neg, Pi.neg_apply, neg_neg]
          dsimp only [abelianExtCell]; rw [hk'_eq]; split_ifs; ring
        · have hv1 := abelianExtCoord_eq_zero_of_mem hv.1 k (by rw [h11.1]; exact Ne.symm hj1)
          have hv2 := abelianExtCoord_eq_zero_of_mem hv.1 k' (by rw [h11.2]; exact Ne.symm hj1)
          dsimp only [abelianExtCell]; simp only [Prod.smul_def, Pi.smul_apply]; rw [hk'_eq]
          simp only [hv1, hv2, mul_zero, zero_mul, add_zero, sub_self, smul_zero,
            neg_zero, ite_self]
      · have hu1 := abelianExtCoord_eq_zero_of_mem hu.1 k (by rw [h11.1]; exact Ne.symm hi1)
        have hu2 := abelianExtCoord_eq_zero_of_mem hu.1 k' (by rw [h11.2]; exact Ne.symm hi1)
        dsimp only [abelianExtCell]; simp only [Prod.smul_def, Pi.smul_apply]; rw [hk'_eq]
        simp only [hu1, hu2, mul_zero, zero_mul, add_zero, sub_self, smul_zero, neg_zero, ite_self]
    · by_cases hzero : i = 0 ∨ j = 0
      · have hks : koszulSign i j = 1 := by
          rcases hzero with rfl | rfl
          · exact koszulSign_zero_left j
          · exact koszulSign_zero_right i
        rw [hks, one_smul]; dsimp only [abelianExtCell]; rw [hk'_eq]; split_ifs; ring
      · have hi1 : i = 1 := by
          rcases eq_zero_or_eq_one i with h | h
          · exact absurd (Or.inl h) hzero
          · exact h
        have hj1 : j = 1 := by
          rcases eq_zero_or_eq_one j with h | h
          · exact absurd (Or.inr h) hzero
          · exact h
        subst hi1; subst hj1
        rw [koszulSign_one_one, Units.neg_smul, one_smul, Prod.snd_neg, Pi.neg_apply, neg_neg]
        have hnot : ¬ (abelianExtDeg m (m + n) k = 1 ∧ abelianExtDeg m (m + n) k' = 1) := h11
        by_cases hk1 : abelianExtDeg m (m + n) k = 1
        · have hk'1 : abelianExtDeg m (m + n) k' ≠ 1 := fun h ↦ hnot ⟨hk1, h⟩
          have hu2 := abelianExtCoord_eq_zero_of_mem hu.1 k' hk'1
          have hv2 := abelianExtCoord_eq_zero_of_mem hv.1 k' hk'1
          dsimp only [abelianExtCell]; rw [hk'_eq]; simp [hu2, hv2]
        · have hu1 := abelianExtCoord_eq_zero_of_mem hu.1 k hk1
          have hv1 := abelianExtCoord_eq_zero_of_mem hv.1 k hk1
          dsimp only [abelianExtCell]; rw [hk'_eq]; simp [hu1, hv1]
  bracket_jacobi {_ _ _ _} _ _ _ := by
    have h0 : ∀ a b c, abelianExtBracket F m n a (abelianExtBracket F m n b c) = 0 :=
      fun a b c ↦ Prod.ext rfl (funext fun _ ↦ by
        simp [abelianExtBracket, abelianExtCell, abelianExtCoord])
    have h0' : ∀ a b c, abelianExtBracket F m n (abelianExtBracket F m n a b) c = 0 :=
      fun a b c ↦ Prod.ext rfl (funext fun _ ↦ by
        simp [abelianExtBracket, abelianExtCell, abelianExtCoord])
    simp only [h0, h0', smul_zero, add_zero]

private lemma isCapable_abelianModel_of_two_le (F : Type u) [Field F]
    {m n : ℕ} (hmn : 2 ≤ m + n) :
    let _ := abelianModel F m n
    IsCapable.{u} (abelianGrading F m n) := by
  let _ := abelianModel F m n
  let _ := abelianExt F m n
  let p : Hom _ (abelianExtGrading F m n) (abelianGrading F m n) :=
    { toLinearMap := LinearMap.fst F _ _
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ _ hu ↦ by
        rw [add_zero]; exact (mem_abelianExtGrading_iff.mp hu).1
      map_bracket' := fun _ _ ↦ by
        rw [abelianModel_bracket_apply]; rfl }
  refine isCapable_of_surjective_ker_eq_center p
    (fun v ↦ ⟨(v, 0), rfl⟩) ?_
  ext u
  rw [Hom.mem_kerSubmodule_iff, mem_centerSubmodule_iff]
  refine ⟨fun hp v ↦ ?_, fun hz ↦ ?_⟩
  · have hu1 : u.1 = 0 := hp
    change abelianExtBracket F m n u v = 0
    ext i <;> simp [abelianExtBracket, abelianExtCell, abelianExtCoord, hu1]
  · have hcoord_zero : ∀ k : Fin (m + n), abelianExtCoord F u.1 k = 0 := by
      intro k
      let k' : Fin (m + n) := abelianExtNext hmn k
      have hk'_ne : k' ≠ k := abelianExtNext_ne hmn k
      let e_k' : (Fin m → F) × (Fin n → F) :=
        Sum.elim (fun a ↦ (Pi.single a 1, 0)) (fun b ↦ (0, Pi.single b 1))
          (finSumFinEquiv.symm k')
      have hcoord_k' : abelianExtCoord F e_k' = Pi.single k' (1 : F) := by
        ext j
        dsimp only [abelianExtCoord, Function.comp_apply, e_k']
        rcases hsum : finSumFinEquiv.symm k' with a | b
        · simp only [Sum.elim_inl]
          rcases hsumj : finSumFinEquiv.symm j with a' | b'
          · simp only [Sum.elim_inl, Pi.single_apply]
            by_cases hjk : j = k'
            · subst hjk; rw [hsum] at hsumj; cases hsumj; simp
            · have haa : a' ≠ a := fun h ↦
                hjk (finSumFinEquiv.symm.injective (by rw [hsum, hsumj, h]))
              simp [hjk, haa]
          · simp only [Sum.elim_inr, Pi.zero_apply, Pi.single_apply]
            have hjk : j ≠ k' := fun h ↦ by rw [h, hsum] at hsumj; cases hsumj
            simp [hjk]
        · simp only [Sum.elim_inr]
          rcases hsumj : finSumFinEquiv.symm j with a' | b'
          · simp only [Sum.elim_inl, Pi.zero_apply, Pi.single_apply]
            have hjk : j ≠ k' := fun h ↦ by rw [h, hsum] at hsumj; cases hsumj
            simp [hjk]
          · simp only [Sum.elim_inr, Pi.single_apply]
            by_cases hjk : j = k'
            · subst hjk; rw [hsum] at hsumj; cases hsumj; simp
            · have hbb : b' ≠ b := fun h ↦
                hjk (finSumFinEquiv.symm.injective (by rw [hsum, hsumj, h]))
              simp [hjk, hbb]
      have hk := congrFun (congrArg Prod.snd (hz (e_k', 0))) k
      change abelianExtCell F m n k (abelianExtCoord F u.1 k) (abelianExtCoord F u.1 k')
        (abelianExtCoord F e_k' k) (abelianExtCoord F e_k' k') = 0 at hk
      simp only [hcoord_k', Pi.single_apply, Ne.symm hk'_ne, ↓reduceIte, mul_zero, mul_one,
        add_zero, sub_zero, abelianExtCell, ite_self] at hk
      exact hk
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · change u.1.1 i = 0
      have hi := hcoord_zero (finSumFinEquiv (Sum.inl i))
      simpa [abelianExtCoord] using hi
    · change u.1.2 j = 0
      have hj := hcoord_zero (finSumFinEquiv (Sum.inr j))
      simpa [abelianExtCoord] using hj

/-- **Theorem 1.4 (`\label{th4.22}`)**: Over a field `F` with `char F ≠ 2`, for `1 ≤ m + n`, the
abelian Lie superalgebra `abelianModel F m n` ($A(m \mid n)$) is capable if and only if
`(m = 0 ∧ n = 1) ∨ 2 ≤ m + n`. -/
theorem isCapable_abelianModel_iff (F : Type u) [Field F] [NeZero (2 : F)]
    {m n : ℕ} (hmn : 1 ≤ m + n) :
    let _ := abelianModel F m n
    IsCapable.{u} (abelianGrading F m n) ↔ (m = 0 ∧ n = 1) ∨ 2 ≤ m + n := by
  let _ := abelianModel F m n
  refine ⟨fun hcap ↦ ?_, ?_⟩
  · by_cases h2 : 2 ≤ m + n
    · exact Or.inr h2
    · have h1 : m + n = 1 := by omega
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [zero_add] at h1; exact Or.inl ⟨rfl, h1⟩
      · have hm1 : m = 1 := by omega
        have hn0 : n = 0 := by omega
        subst hm1; subst hn0; exact absurd hcap (not_isCapable_abelianModel_one_zero F)
  · rintro (⟨rfl, rfl⟩ | h2)
    · exact isCapable_abelianModel_zero_one F
    · exact isCapable_abelianModel_of_two_le F h2

end AbelianCapable

/-! ### Capability of even-center Heisenberg Lie superalgebras (`\label{th4.33}`) -/

section EvenHeisenbergCapable

private def evenHeisenbergOneZeroExtGrading (F : Type*) [CommRing F] :
    ZMod 2 → Submodule F ((Fin 5 → F) × (Fin 0 → F)) :=
  Superalgebra.prodGrading F (Fin 5 → F) (Fin 0 → F)

private instance instDecompositionEvenHeisenbergOneZeroExtGrading (F : Type*) [CommRing F] :
    DirectSum.Decomposition (evenHeisenbergOneZeroExtGrading F) :=
  Superalgebra.instDecompositionProdGrading F (Fin 5 → F) (Fin 0 → F)

private def evenHeisenbergOneZeroExtBracket (F : Type*) [CommRing F] :
    ((Fin 5 → F) × (Fin 0 → F)) →ₗ[F]
    ((Fin 5 → F) × (Fin 0 → F)) →ₗ[F]
    ((Fin 5 → F) × (Fin 0 → F)) :=
  LinearMap.mk₂ F
    (fun u v ↦
      (![0, 0, u.1 0 * v.1 1 - u.1 1 * v.1 0,
         u.1 0 * v.1 2 - u.1 2 * v.1 0,
         u.1 1 * v.1 2 - u.1 2 * v.1 1], 0))
    (fun _ _ _ ↦ Prod.ext (by ext i; fin_cases i <;> simp <;> ring) (by ext i; fin_cases i))
    (fun _ _ _ ↦ Prod.ext (by ext i; fin_cases i <;> simp <;> ring) (by ext i; fin_cases i))
    (fun _ _ _ ↦ Prod.ext (by ext i; fin_cases i <;> simp <;> ring) (by ext i; fin_cases i))
    (fun _ _ _ ↦ Prod.ext (by ext i; fin_cases i <;> simp <;> ring) (by ext i; fin_cases i))

@[instance_reducible] private def evenHeisenbergOneZeroExt (F : Type*) [CommRing F] :
    LieSuperalgebra F (evenHeisenbergOneZeroExtGrading F) where
  bracket := evenHeisenbergOneZeroExtBracket F
  bracket_mem_grading {i j u v} hu hv := by
    rw [evenHeisenbergOneZeroExtGrading] at hu hv ⊢
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [zero_add, mem_prodGrading_zero_iff]; ext i; fin_cases i
    · have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
      rw [zero_add, mem_prodGrading_one_iff]
      ext k; fin_cases k <;> simp [evenHeisenbergOneZeroExtBracket, hv1]
    · have hu1 : u.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hu
      rw [add_zero, mem_prodGrading_one_iff]
      ext k; fin_cases k <;> simp [evenHeisenbergOneZeroExtBracket, hu1]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]; ext i; fin_cases i
  bracket_skew {i j u v} hu hv := by
    rw [evenHeisenbergOneZeroExtGrading] at hu hv
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [koszulSign_zero_left, one_smul]
      refine Prod.ext (by ext k; fin_cases k <;> simp [evenHeisenbergOneZeroExtBracket] <;> ring)
        (by ext k; fin_cases k)
    · rw [koszulSign_zero_left, one_smul]
      refine Prod.ext (by ext k; fin_cases k <;> simp [evenHeisenbergOneZeroExtBracket] <;> ring)
        (by ext k; fin_cases k)
    · rw [koszulSign_zero_right, one_smul]
      refine Prod.ext (by ext k; fin_cases k <;> simp [evenHeisenbergOneZeroExtBracket] <;> ring)
        (by ext k; fin_cases k)
    · have hu1 : u.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hu
      have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
      rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
      refine Prod.ext (by ext k; fin_cases k <;> simp [evenHeisenbergOneZeroExtBracket, hu1, hv1])
        (by ext k; fin_cases k)
  bracket_jacobi {i j u v} _ hu hv := by
    rw [evenHeisenbergOneZeroExtGrading] at hu hv
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [koszulSign_zero_left, one_smul]
      refine Prod.ext (by ext k; fin_cases k <;> simp [evenHeisenbergOneZeroExtBracket] <;> ring)
        (by ext k; fin_cases k)
    · have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
      rw [koszulSign_zero_left, one_smul]
      refine Prod.ext (by ext k; fin_cases k <;> simp [evenHeisenbergOneZeroExtBracket, hv1])
        (by ext k; fin_cases k)
    · have hu1 : u.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hu
      rw [koszulSign_zero_right, one_smul]
      refine Prod.ext (by ext k; fin_cases k <;> simp [evenHeisenbergOneZeroExtBracket, hu1])
        (by ext k; fin_cases k)
    · have hu1 : u.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hu
      have hv1 : v.1 = 0 := (mem_prodGrading_one_iff F _ _).mp hv
      rw [koszulSign_one_one, Units.neg_smul, one_smul]
      refine Prod.ext
        (by ext k; fin_cases k <;> simp [evenHeisenbergOneZeroExtBracket, hu1, hv1])
        (by ext k; fin_cases k)

private lemma isCapable_evenHeisenbergModel_one_zero (F : Type u) [Field F] :
    let _ := evenHeisenbergModel F 1 0
    IsCapable.{u} (evenHeisenbergGrading F 1 0) := by
  let _ := evenHeisenbergModel F 1 0
  let _ := evenHeisenbergOneZeroExt F
  let p : Hom _ (evenHeisenbergOneZeroExtGrading F) (evenHeisenbergGrading F 1 0) :=
    { toLinearMap :=
        { toFun := fun u ↦ (((fun _ ↦ u.1 0, fun _ ↦ u.1 1, u.1 2)), 0)
          map_add' := fun _ _ ↦ Prod.ext (Prod.ext (funext fun _ ↦ rfl)
            (Prod.ext (funext fun _ ↦ rfl) rfl)) (funext fun k ↦ Fin.elim0 k)
          map_smul' := fun _ _ ↦ Prod.ext (Prod.ext (funext fun _ ↦ rfl)
            (Prod.ext (funext fun _ ↦ rfl) rfl)) (funext fun k ↦ Fin.elim0 k) }
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun i u hu ↦ by
        rw [add_zero, evenHeisenbergGrading_def]
        rw [evenHeisenbergOneZeroExtGrading] at hu
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [mem_prodGrading_zero_iff] at hu ⊢
        · rw [mem_prodGrading_one_iff] at hu ⊢
          ext k <;> simp [hu]
      map_bracket' := fun u v ↦ by
        rw [evenHeisenbergModel_bracket_apply]
        change ((fun _ ↦ (0 : F), fun _ ↦ (0 : F), u.1 0 * v.1 1 - u.1 1 * v.1 0),
          (0 : Fin 0 → F)) =
          (((0, 0, (∑ i : Fin 1, (u.1 0 * v.1 1 - u.1 1 * v.1 0)) + ∑ j : Fin 0, 0)), 0)
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        rfl }
  refine isCapable_of_surjective_ker_eq_center p
    (fun y ↦ ⟨(![y.1.1 0, y.1.2.1 0, y.1.2.2, 0, 0], 0),
      Prod.ext
        (Prod.ext (funext fun k ↦ by fin_cases k; rfl)
          (Prod.ext (funext fun k ↦ by fin_cases k; rfl) rfl))
        (funext fun k ↦ Fin.elim0 k)⟩) ?_
  ext u
  rw [Hom.mem_kerSubmodule_iff, mem_centerSubmodule_iff]
  refine ⟨fun hp v ↦ ?_, fun hz ↦ ?_⟩
  · have h0 : u.1 0 = 0 := congrFun (congrArg (fun q ↦ q.1.1) hp) 0
    have h1 : u.1 1 = 0 := congrFun (congrArg (fun q ↦ q.1.2.1) hp) 0
    have h2 : u.1 2 = 0 := congrArg (fun q ↦ q.1.2.2) hp
    change (![0, 0, u.1 0 * v.1 1 - u.1 1 * v.1 0,
      u.1 0 * v.1 2 - u.1 2 * v.1 0, u.1 1 * v.1 2 - u.1 2 * v.1 1], (0 : Fin 0 → F)) = 0
    refine Prod.ext (by ext k; fin_cases k <;> simp [h0, h1, h2]) (funext fun k ↦ Fin.elim0 k)
  · have hz2 := congrFun (congrArg Prod.fst (hz (Pi.single 2 1, 0))) 3
    have hz3 := congrFun (congrArg Prod.fst (hz (Pi.single 2 1, 0))) 4
    have hx0 := congrFun (congrArg Prod.fst (hz (Pi.single 0 1, 0))) 3
    let e₂ : Fin 5 → F := Pi.single 2 1
    let e₀ : Fin 5 → F := Pi.single 0 1
    change u.1 0 * e₂ 2 - u.1 2 * e₂ 0 = 0 at hz2
    change u.1 1 * e₂ 2 - u.1 2 * e₂ 1 = 0 at hz3
    change u.1 0 * e₀ 2 - u.1 2 * e₀ 0 = 0 at hx0
    simp only [e₂, e₀, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 5) ≠ 2),
      Pi.single_eq_of_ne (by decide : (2 : Fin 5) ≠ 0),
      mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at hz2 hz3 hx0
    refine Prod.ext (Prod.ext (funext fun k ↦ by fin_cases k; exact hz2)
      (Prod.ext (funext fun k ↦ by fin_cases k; exact hz3) hx0))
      (funext fun k ↦ Fin.elim0 k)

private lemma not_isCapable_evenHeisenbergModel_zero (F : Type u) [Field F]
    [NeZero (2 : F)] [NeZero (3 : F)] {n : ℕ} (hn : 1 ≤ n) :
    let _ := evenHeisenbergModel F 0 n
    ¬ IsCapable.{u} (evenHeisenbergGrading F 0 n) := by
  have : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
  intro _ hcap
  rcases exists_centralExt_of_isCapable hcap with ⟨E, _, _, ℰ, _, _, p, hp_surj, hp_ker⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let y (j : Fin n) : ((Fin 0 → F) × (Fin 0 → F) × F) × (Fin n → F) := (0, Pi.single j 1)
  let z : ((Fin 0 → F) × (Fin 0 → F) × F) × (Fin n → F) := (((0, 0, 1)), 0)
  choose ey hey1 heyp using fun j ↦ exists_lift_of_mem_grading p hp_surj
    (show y j ∈ evenHeisenbergGrading F 0 n 1 by
      rw [evenHeisenbergGrading_def, mem_prodGrading_one_iff])
  let z' : E := bracket ℰ (ey j₀) (ey j₀)
  have hz'_mem : z' ∈ ℰ 0 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simpa only [h11] using bracket_mem_grading (hey1 j₀) (hey1 j₀)
  have hpz' : p z' = z := by
    rw [p.map_bracket, heyp j₀]
    ext i <;> first | fin_cases i | simp [y, z, Pi.single_apply]
  have hey_comm : ∀ j : Fin n, bracket ℰ (ey j) z' = 0 := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      have hcyc := bracket_jacobi_cyclic ℰ (hey1 j₀) (hey1 j₀) (hey1 j₀)
      rw [koszulSign_one_one, Units.neg_smul, one_smul] at hcyc
      have h3 : (3 : F) • bracket ℰ (ey j₀) z' = 0 := by
        have hsum : bracket ℰ (ey j₀) z' + bracket ℰ (ey j₀) z' + bracket ℰ (ey j₀) z' = 0 := by
          rw [← neg_add, ← neg_add, neg_eq_zero] at hcyc
          exact hcyc
        rw [show (3 : F) = (1 : F) + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
        exact hsum
      exact (smul_eq_zero.mp h3).resolve_left (NeZero.ne (3 : F))
    · have hcyc := bracket_jacobi_cyclic ℰ (hey1 j) (hey1 j₀) (hey1 j₀)
      rw [koszulSign_one_one, Units.neg_smul, one_smul] at hcyc
      have hc : bracket ℰ (ey j₀) (bracket ℰ (ey j) (ey j₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [heyp j, heyp j₀]
          ext i <;> first | fin_cases i | simp [y, Pi.single_apply, Ne.symm hj])
      have hc' : bracket ℰ (ey j₀) (bracket ℰ (ey j₀) (ey j)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [heyp j₀, heyp j]
          ext i <;> first | fin_cases i | simp [y, Pi.single_apply, hj])
      rw [hc, hc', smul_zero, add_zero, add_zero, neg_eq_zero] at hcyc
      exact hcyc
  have hz'_comm : bracket ℰ z' z' = 0 := bracket_self_eq_zero_of_mem_zero ℰ hz'_mem
  have hz'_center : z' ∈ centerSubmodule ℰ := by
    refine (mem_centerSubmodule_iff ℰ).mpr fun w ↦ ?_
    let v := (p w).2
    let r := (p w).1.2.2
    let w₀ : E := (∑ j : Fin n, v j • ey j) + r • z'
    have hpw : p w = p w₀ := by
      simp only [w₀, map_add, map_sum, map_smul, heyp, hpz']
      ext i <;> first | fin_cases i | simp [v, r, y, z, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    refine bracket_eq_zero_of_sub_mem_center_of_eq_zero ℰ z' w w₀
      (sub_mem_center_of_map_eq p hp_ker hpw) ?_
    simp only [w₀, map_add, map_smul,
      bracket_sum_smul_eq_zero_of_comm ℰ hz'_mem _ _ hey1 hey_comm,
      hz'_comm, smul_zero, add_zero]
  rw [← hp_ker, Hom.mem_kerSubmodule_iff, hpz'] at hz'_center
  exact absurd (congrArg (fun q ↦ q.1.2.2) hz'_center) one_ne_zero

private lemma not_isCapable_evenHeisenbergModel_pos_pos (F : Type u) [Field F] [NeZero (2 : F)]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let _ := evenHeisenbergModel F m n
    ¬ IsCapable.{u} (evenHeisenbergGrading F m n) := by
  have : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
  intro _ hcap
  rcases exists_centralExt_of_isCapable hcap with ⟨E, _, _, ℰ, _, _, p, hp_surj, hp_ker⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let x₁ (i : Fin m) : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F) :=
    (((Pi.single i 1, 0, 0)), 0)
  let x₂ (i : Fin m) : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F) :=
    (((0, Pi.single i 1, 0)), 0)
  let y (j : Fin n) : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F) := (0, Pi.single j 1)
  let z : ((Fin m → F) × (Fin m → F) × F) × (Fin n → F) := (((0, 0, 1)), 0)
  choose e₁ he₁0 he₁p using fun i ↦ exists_lift_of_mem_grading p hp_surj
    (show x₁ i ∈ evenHeisenbergGrading F m n 0 by
      rw [evenHeisenbergGrading_def, mem_prodGrading_zero_iff])
  choose e₂ he₂0 he₂p using fun i ↦ exists_lift_of_mem_grading p hp_surj
    (show x₂ i ∈ evenHeisenbergGrading F m n 0 by
      rw [evenHeisenbergGrading_def, mem_prodGrading_zero_iff])
  choose ey hey1 heyp using fun j ↦ exists_lift_of_mem_grading p hp_surj
    (show y j ∈ evenHeisenbergGrading F m n 1 by
      rw [evenHeisenbergGrading_def, mem_prodGrading_one_iff])
  let z' : E := bracket ℰ (e₁ i₀) (e₂ i₀)
  have hz'_mem : z' ∈ ℰ 0 := by
    simpa only [zero_add] using bracket_mem_grading (he₁0 i₀) (he₂0 i₀)
  have hpz' : p z' = z := by
    rw [p.map_bracket, he₁p i₀, he₂p i₀]
    ext k <;> simp [x₁, x₂, z, Pi.single_apply]
  have hyy_sub : bracket ℰ (ey j₀) (ey j₀) - z' ∈ centerSubmodule ℰ := by
    refine sub_mem_center_of_map_eq p hp_ker ?_
    rw [hpz', p.map_bracket, heyp j₀]
    ext k <;> simp [y, z, Pi.single_apply]
  have he₁_comm : ∀ i : Fin m, bracket ℰ (e₁ i) z' = 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [← bracket_eq_of_sub_mem_center_right ℰ (e₁ i₀) hyy_sub]
      have hcyc := bracket_jacobi_cyclic ℰ (he₁0 i₀) (hey1 j₀) (hey1 j₀)
      rw [koszulSign_zero_right, koszulSign_zero_left, koszulSign_one_one,
        one_smul, one_smul, Units.neg_smul, one_smul] at hcyc
      have hc1 : bracket ℰ (ey j₀) (bracket ℰ (ey j₀) (e₁ i₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [heyp j₀, he₁p i₀]; ext k <;> simp [x₁, y])
      have hc2 : bracket ℰ (ey j₀) (bracket ℰ (e₁ i₀) (ey j₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₁p i₀, heyp j₀]; ext k <;> simp [x₁, y])
      rw [hc1, hc2, neg_zero, add_zero, add_zero] at hcyc
      exact hcyc
    · have hcyc := bracket_jacobi_cyclic ℰ (he₁0 i) (he₁0 i₀) (he₂0 i₀)
      rw [koszulSign_zero_left, one_smul] at hcyc
      have hc1 : bracket ℰ (e₁ i₀) (bracket ℰ (e₂ i₀) (e₁ i)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₂p i₀, he₁p i]; ext k <;> simp [x₁, x₂, Pi.single_apply, hi])
      have hc2 : bracket ℰ (e₂ i₀) (bracket ℰ (e₁ i) (e₁ i₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₁p i, he₁p i₀]; ext k <;> simp [x₁])
      rw [hc1, hc2, one_smul, add_zero, add_zero] at hcyc
      exact hcyc
  have he₂_comm : ∀ i : Fin m, bracket ℰ (e₂ i) z' = 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [← bracket_eq_of_sub_mem_center_right ℰ (e₂ i₀) hyy_sub]
      have hcyc := bracket_jacobi_cyclic ℰ (he₂0 i₀) (hey1 j₀) (hey1 j₀)
      rw [koszulSign_zero_right, koszulSign_zero_left, koszulSign_one_one,
        one_smul, one_smul, Units.neg_smul, one_smul] at hcyc
      have hc1 : bracket ℰ (ey j₀) (bracket ℰ (ey j₀) (e₂ i₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [heyp j₀, he₂p i₀]; ext k <;> simp [x₂, y])
      have hc2 : bracket ℰ (ey j₀) (bracket ℰ (e₂ i₀) (ey j₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₂p i₀, heyp j₀]; ext k <;> simp [x₂, y])
      rw [hc1, hc2, neg_zero, add_zero, add_zero] at hcyc
      exact hcyc
    · have hcyc := bracket_jacobi_cyclic ℰ (he₂0 i) (he₁0 i₀) (he₂0 i₀)
      rw [koszulSign_zero_left, one_smul] at hcyc
      have hc1 : bracket ℰ (e₁ i₀) (bracket ℰ (e₂ i₀) (e₂ i)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₂p i₀, he₂p i]; ext k <;> simp [x₂])
      have hc2 : bracket ℰ (e₂ i₀) (bracket ℰ (e₂ i) (e₁ i₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₂p i, he₁p i₀]; ext k <;> simp [x₁, x₂, Pi.single_apply, Ne.symm hi])
      rw [hc1, hc2, one_smul, add_zero, add_zero] at hcyc
      exact hcyc
  have hey_comm : ∀ j : Fin n, bracket ℰ (ey j) z' = 0 := by
    intro j
    have hcyc := bracket_jacobi_cyclic ℰ (hey1 j) (he₁0 i₀) (he₂0 i₀)
    rw [show koszulSign 1 0 = 1 from by decide, koszulSign_zero_right, koszulSign_zero_left,
      one_smul, one_smul, one_smul] at hcyc
    have hc1 : bracket ℰ (e₁ i₀) (bracket ℰ (e₂ i₀) (ey j)) = 0 :=
      bracket_triple_eq_zero_of_map p hp_ker _ (by
        rw [he₂p i₀, heyp j]; ext k <;> simp [x₂, y])
    have hc2 : bracket ℰ (e₂ i₀) (bracket ℰ (ey j) (e₁ i₀)) = 0 :=
      bracket_triple_eq_zero_of_map p hp_ker _ (by
        rw [heyp j, he₁p i₀]; ext k <;> simp [x₁, y])
    rw [hc1, hc2, add_zero, add_zero] at hcyc
    exact hcyc
  have hz'_comm : bracket ℰ z' z' = 0 := bracket_self_eq_zero_of_mem_zero ℰ hz'_mem
  have hz'_center : z' ∈ centerSubmodule ℰ := by
    refine (mem_centerSubmodule_iff ℰ).mpr fun w ↦ ?_
    let u₁ := (p w).1.1
    let u₂ := (p w).1.2.1
    let r := (p w).1.2.2
    let v := (p w).2
    let w₀ : E :=
      (∑ i : Fin m, u₁ i • e₁ i) + (∑ i : Fin m, u₂ i • e₂ i) +
        (∑ j : Fin n, v j • ey j) + r • z'
    have hpw : p w = p w₀ := by
      simp only [w₀, map_add, map_sum, map_smul, he₁p, he₂p, heyp, hpz']
      ext k <;> simp [u₁, u₂, r, v, x₁, x₂, y, z, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    refine bracket_eq_zero_of_sub_mem_center_of_eq_zero ℰ z' w w₀
      (sub_mem_center_of_map_eq p hp_ker hpw) ?_
    simp only [w₀, map_add, map_smul,
      bracket_sum_smul_eq_zero_of_comm ℰ hz'_mem _ _ he₁0 he₁_comm,
      bracket_sum_smul_eq_zero_of_comm ℰ hz'_mem _ _ he₂0 he₂_comm,
      bracket_sum_smul_eq_zero_of_comm ℰ hz'_mem _ _ hey1 hey_comm,
      hz'_comm, smul_zero, add_zero]
  rw [← hp_ker, Hom.mem_kerSubmodule_iff, hpz'] at hz'_center
  exact absurd (congrArg (fun q ↦ q.1.2.2) hz'_center) one_ne_zero

private lemma not_isCapable_evenHeisenbergModel_two_le_zero (F : Type u) [Field F] [NeZero (2 : F)]
    {m : ℕ} (hm : 2 ≤ m) :
    let _ := evenHeisenbergModel F m 0
    ¬ IsCapable.{u} (evenHeisenbergGrading F m 0) := by
  have : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
  intro _ hcap
  rcases exists_centralExt_of_isCapable hcap with ⟨E, _, _, ℰ, _, _, p, hp_surj, hp_ker⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp only [i₀, i₁] at hval; omega
  let x₁ (i : Fin m) : ((Fin m → F) × (Fin m → F) × F) × (Fin 0 → F) :=
    (((Pi.single i 1, 0, 0)), 0)
  let x₂ (i : Fin m) : ((Fin m → F) × (Fin m → F) × F) × (Fin 0 → F) :=
    (((0, Pi.single i 1, 0)), 0)
  let z : ((Fin m → F) × (Fin m → F) × F) × (Fin 0 → F) := (((0, 0, 1)), 0)
  choose e₁ he₁0 he₁p using fun i ↦ exists_lift_of_mem_grading p hp_surj
    (show x₁ i ∈ evenHeisenbergGrading F m 0 0 by
      rw [evenHeisenbergGrading_def, mem_prodGrading_zero_iff])
  choose e₂ he₂0 he₂p using fun i ↦ exists_lift_of_mem_grading p hp_surj
    (show x₂ i ∈ evenHeisenbergGrading F m 0 0 by
      rw [evenHeisenbergGrading_def, mem_prodGrading_zero_iff])
  let z' : E := bracket ℰ (e₁ i₀) (e₂ i₀)
  have hz'_mem : z' ∈ ℰ 0 := by
    simpa only [zero_add] using bracket_mem_grading (he₁0 i₀) (he₂0 i₀)
  have hpz' : p z' = z := by
    rw [p.map_bracket, he₁p i₀, he₂p i₀]
    ext k <;> first | fin_cases k | simp [x₁, x₂, z, Pi.single_apply]
  have h12_sub : bracket ℰ (e₁ i₁) (e₂ i₁) - z' ∈ centerSubmodule ℰ := by
    refine sub_mem_center_of_map_eq p hp_ker ?_
    rw [hpz', p.map_bracket, he₁p i₁, he₂p i₁]
    ext k <;> first | fin_cases k | simp [x₁, x₂, z, Pi.single_apply]
  have he₁_comm : ∀ i : Fin m, bracket ℰ (e₁ i) z' = 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [← bracket_eq_of_sub_mem_center_right ℰ (e₁ i₀) h12_sub]
      have hcyc := bracket_jacobi_cyclic ℰ (he₁0 i₀) (he₁0 i₁) (he₂0 i₁)
      rw [koszulSign_zero_left, one_smul] at hcyc
      have hc1 : bracket ℰ (e₁ i₁) (bracket ℰ (e₂ i₁) (e₁ i₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₂p i₁, he₁p i₀]
          ext k <;> first | fin_cases k | simp [x₁, x₂, Pi.single_apply, hi₀₁])
      have hc2 : bracket ℰ (e₂ i₁) (bracket ℰ (e₁ i₀) (e₁ i₁)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₁p i₀, he₁p i₁]; ext k <;> first | fin_cases k | simp [x₁])
      rw [hc1, hc2, one_smul, add_zero, add_zero] at hcyc
      exact hcyc
    · have hcyc := bracket_jacobi_cyclic ℰ (he₁0 i) (he₁0 i₀) (he₂0 i₀)
      rw [koszulSign_zero_left, one_smul] at hcyc
      have hc1 : bracket ℰ (e₁ i₀) (bracket ℰ (e₂ i₀) (e₁ i)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₂p i₀, he₁p i]
          ext k <;> first | fin_cases k | simp [x₁, x₂, Pi.single_apply, hi])
      have hc2 : bracket ℰ (e₂ i₀) (bracket ℰ (e₁ i) (e₁ i₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₁p i, he₁p i₀]; ext k <;> first | fin_cases k | simp [x₁])
      rw [hc1, hc2, one_smul, add_zero, add_zero] at hcyc
      exact hcyc
  have he₂_comm : ∀ i : Fin m, bracket ℰ (e₂ i) z' = 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [← bracket_eq_of_sub_mem_center_right ℰ (e₂ i₀) h12_sub]
      have hcyc := bracket_jacobi_cyclic ℰ (he₂0 i₀) (he₁0 i₁) (he₂0 i₁)
      rw [koszulSign_zero_left, one_smul] at hcyc
      have hc1 : bracket ℰ (e₁ i₁) (bracket ℰ (e₂ i₁) (e₂ i₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₂p i₁, he₂p i₀]; ext k <;> first | fin_cases k | simp [x₂])
      have hc2 : bracket ℰ (e₂ i₁) (bracket ℰ (e₂ i₀) (e₁ i₁)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₂p i₀, he₁p i₁]
          ext k <;> first | fin_cases k | simp [x₁, x₂, Pi.single_apply, Ne.symm hi₀₁])
      rw [hc1, hc2, one_smul, add_zero, add_zero] at hcyc
      exact hcyc
    · have hcyc := bracket_jacobi_cyclic ℰ (he₂0 i) (he₁0 i₀) (he₂0 i₀)
      rw [koszulSign_zero_left, one_smul] at hcyc
      have hc1 : bracket ℰ (e₁ i₀) (bracket ℰ (e₂ i₀) (e₂ i)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₂p i₀, he₂p i]; ext k <;> first | fin_cases k | simp [x₂])
      have hc2 : bracket ℰ (e₂ i₀) (bracket ℰ (e₂ i) (e₁ i₀)) = 0 :=
        bracket_triple_eq_zero_of_map p hp_ker _ (by
          rw [he₂p i, he₁p i₀]
          ext k <;> first | fin_cases k | simp [x₁, x₂, Pi.single_apply, Ne.symm hi])
      rw [hc1, hc2, one_smul, add_zero, add_zero] at hcyc
      exact hcyc
  have hz'_comm : bracket ℰ z' z' = 0 := bracket_self_eq_zero_of_mem_zero ℰ hz'_mem
  have hz'_center : z' ∈ centerSubmodule ℰ := by
    refine (mem_centerSubmodule_iff ℰ).mpr fun w ↦ ?_
    let u₁ := (p w).1.1
    let u₂ := (p w).1.2.1
    let r := (p w).1.2.2
    let w₀ : E := (∑ i : Fin m, u₁ i • e₁ i) + (∑ i : Fin m, u₂ i • e₂ i) + r • z'
    have hpw : p w = p w₀ := by
      simp only [w₀, map_add, map_sum, map_smul, he₁p, he₂p, hpz']
      ext k <;> first | fin_cases k | simp [u₁, u₂, r, x₁, x₂, z,
        Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    refine bracket_eq_zero_of_sub_mem_center_of_eq_zero ℰ z' w w₀
      (sub_mem_center_of_map_eq p hp_ker hpw) ?_
    simp only [w₀, map_add, map_smul,
      bracket_sum_smul_eq_zero_of_comm ℰ hz'_mem _ _ he₁0 he₁_comm,
      bracket_sum_smul_eq_zero_of_comm ℰ hz'_mem _ _ he₂0 he₂_comm,
      hz'_comm, smul_zero, add_zero]
  rw [← hp_ker, Hom.mem_kerSubmodule_iff, hpz'] at hz'_center
  exact absurd (congrArg (fun q ↦ q.1.2.2) hz'_center) one_ne_zero

/-- **Theorem 1.5 (`\label{th4.33}`)**: Over a field `F` with `char F ≠ 2, 3`, for `1 ≤ m + n`,
the even-center Heisenberg Lie superalgebra `evenHeisenbergModel F m n` ($H(m, n)$) is capable if
and only if `m = 1 ∧ n = 0`. -/
theorem isCapable_evenHeisenbergModel_iff (F : Type u) [Field F]
    [NeZero (2 : F)] [NeZero (3 : F)] {m n : ℕ} (hmn : 1 ≤ m + n) :
    let _ := evenHeisenbergModel F m n
    IsCapable.{u} (evenHeisenbergGrading F m n) ↔ m = 1 ∧ n = 0 := by
  let _ := evenHeisenbergModel F m n
  refine ⟨fun hcap ↦ ?_, fun ⟨hm1, hn0⟩ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd hcap (not_isCapable_evenHeisenbergModel_zero F (by omega))
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · by_cases hm1 : m = 1
        · exact ⟨hm1, rfl⟩
        · exact absurd hcap (not_isCapable_evenHeisenbergModel_two_le_zero F (by omega))
      · exact absurd hcap (not_isCapable_evenHeisenbergModel_pos_pos F hm hn)
  · subst hm1; subst hn0
    exact isCapable_evenHeisenbergModel_one_zero F

end EvenHeisenbergCapable

end Papers.arxiv_2303_15088
