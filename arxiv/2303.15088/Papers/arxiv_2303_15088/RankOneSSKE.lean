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

public import Papers.arxiv_2303_15088.CategoryEquivalence
public import Papers.arxiv_2303_15088.SuperExteriorMultiplier
public import Papers.arxiv_2303_15088.DecomposableJacobiator
public import Papers.arxiv_2303_15088.RankOneStructure
public import Papers.arxiv_2303_15088.HeisenbergClassification

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank-One $\mathcal{SSKE}$ Objects and Sharp Jacobiator Classification

Formalization of Theorem `\label{the3.14}` (lines 975–1003) of Ibrahem Yakzan Hasan and Rudra
Narayan Padhan (`arXiv:2303.15088`), together with formal counterexamples refuting and repairing
the `(0 | 2)` and `(1 | 1)` cases of `\label{the3.14}`(3), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra TensorProduct
open LieSuperalgebra hiding Module Subalgebra Equiv

universe u

section Helpers

private lemma isNilpotentLieSuperalgebra_of_classTwo {F L : Type*} [Field F] [AddCommGroup L]
    [Module F L] {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    (h : IsNilpotentOfClassTwo ℒ) : IsNilpotentLieSuperalgebra ℒ :=
  (isNilpotentLieSuperalgebra_iff ℒ).mpr ⟨2, le_bot_iff.mp <| by
    rw [lowerCentralSeries_succ, lowerCentralSeries_one, bracketIdeal_le_iff]; intro x y hy
    have hyZ := ((isNilpotentOfClassTwo_iff ℒ).mp h).2 hy
    have h0 : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j → b ∈ centerSubmodule ℒ →
        bracket ℒ a b = 0 := fun {_ _ a _} ha hb hbZ ↦ by
      rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbZ a, smul_zero, neg_zero]
    rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply, Submodule.mem_bot,
      h0 (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hyZ),
      h0 (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hyZ),
      h0 (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hyZ),
      h0 (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hyZ),
      add_zero]⟩

private lemma finrank_ofSSKE_derived {F : Type u} [Field F] (A : SSKEObj F) :
    Module.finrank F (derivedSubmodule (ofSSKEObj A).grading) = Module.finrank F A.W :=
  LinearEquiv.finrank_eq (R := F)
    { toFun := fun x ↦ (ofSSKECarrierEquiv A x.1).2
      invFun := fun w ↦ ⟨(0, w), (mem_ofSSKEDerivedSubmodule_iff A (0, w)).mpr rfl⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext ((mem_ofSSKEDerivedSubmodule_iff A
        (ofSSKECarrierEquiv A x.1)).mp (by rw [LinearEquiv.symm_apply_apply]; exact x.2)).symm rfl)
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma finrank_ofSSKE_derived_comp {F : Type u} [Field F] (A : SSKEObj F) (i : ZMod 2) :
    Module.finrank F ↥((ofSSKEObj A).grading i ⊓ derivedSubmodule (ofSSKEObj A).grading) =
      Module.finrank F ↥(A.𝒲 i) :=
  LinearEquiv.finrank_eq (R := F)
    { toFun := fun x ↦ ⟨(ofSSKECarrierEquiv A x.1).2, ((mem_directProdGrading_iff).mp x.2.1).2⟩
      invFun := fun w ↦ ⟨(0, w.1), (mem_directProdGrading_iff).mpr ⟨zero_mem _, w.2⟩,
        (mem_ofSSKEDerivedSubmodule_iff A (0, w.1)).mpr rfl⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext ((mem_ofSSKEDerivedSubmodule_iff A
        (ofSSKECarrierEquiv A x.1)).mp (by
          rw [LinearEquiv.symm_apply_apply]; exact x.2.2)).symm rfl)
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma centerSubmodule_ofSSKE_eq_derived {F : Type u} [Field F] {A : SSKEObj F}
    (hnd : IsNonDegenerateBilinear A.f) :
    centerSubmodule (ofSSKEObj A).grading = derivedSubmodule (ofSSKEObj A).grading := by
  refine le_antisymm ?_ ((isNilpotentOfClassTwo_iff _).mp (ofSSKEObj A).isNilpotentOfClassTwo).2
  intro p hp
  have hp1 : (ofSSKECarrierEquiv A p).1 = 0 :=
    (A.skewSuperSymmetric.isNonDegenerateBilinear_iff_left A.gradingPreserving).mp hnd _ fun v ↦ by
      have hbr := (mem_centerSubmodule_iff (ofSSKEObj A).grading).mp hp
        ((ofSSKECarrierEquiv A).symm (v, 0))
      rw [ofSSKEObj_bracket A, LinearEquiv.apply_symm_apply] at hbr
      have h0 := congrArg (fun q ↦ (ofSSKECarrierEquiv A q).2) hbr
      rwa [LinearEquiv.apply_symm_apply, map_zero] at h0
  rw [← (ofSSKECarrierEquiv A).symm_apply_apply p]
  exact (mem_ofSSKEDerivedSubmodule_iff A (ofSSKECarrierEquiv A p)).mpr hp1

private lemma finrank_zero_add_finrank_one_eq {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (𝒲 : ZMod 2 → Submodule F W) [DirectSum.Decomposition 𝒲] :
    Module.finrank F ↥(𝒲 0) + Module.finrank F ↥(𝒲 1) = Module.finrank F W := by
  have h := finrank_inf_zero_add_finrank_inf_one 𝒲 (fun _ _ _ ↦ trivial : IsGradedSubmodule 𝒲 ⊤)
  rwa [inf_top_eq, inf_top_eq, finrank_top] at h

private lemma finrank_prodGrading_one {F M₀ M₁ : Type*} [Field F] [AddCommGroup M₀] [Module F M₀]
    [AddCommGroup M₁] [Module F M₁] :
    Module.finrank F ↥(Superalgebra.prodGrading F M₀ M₁ 1) = Module.finrank F M₁ :=
  LinearEquiv.finrank_eq (R := F)
    { toFun := fun x ↦ x.1.2, invFun := fun p ↦ ⟨(0, p), (mem_prodGrading_one_iff F _ _).mpr rfl⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext ((mem_prodGrading_one_iff F _ _).mp x.2).symm rfl)
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma submoduleTensor_sup_left {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (S₁ S₂ : Submodule R M) (T : Submodule R N) :
    submoduleTensor (S₁ ⊔ S₂) T = submoduleTensor S₁ T ⊔ submoduleTensor S₂ T := by
  have hmono : ∀ {A B : Submodule R M}, A ≤ B → submoduleTensor A T ≤ submoduleTensor B T := by
    intro A B hAB; rw [submoduleTensor_eq_span, submoduleTensor_eq_span, Submodule.span_le]
    rintro _ ⟨s, hs, t, ht, rfl⟩; exact Submodule.subset_span ⟨s, hAB hs, t, ht, rfl⟩
  refine le_antisymm ?_ (sup_le (hmono le_sup_left) (hmono le_sup_right))
  rw [submoduleTensor_eq_span, Submodule.span_le]; rintro _ ⟨s, hs, t, ht, rfl⟩
  rcases Submodule.mem_sup.mp hs with ⟨s₁, hs₁, s₂, hs₂, rfl⟩; rw [TensorProduct.add_tmul]
  exact Submodule.add_mem_sup (tmul_mem_submoduleTensor hs₁ ht) (tmul_mem_submoduleTensor hs₂ ht)

private lemma mem_submoduleTensor_rid {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S : Submodule F V} {v : V} (hv : v ⊗ₜ[F] (1 : F) ∈ submoduleTensor S (⊤ : Submodule F F)) :
    v ∈ S := by
  have hle : submoduleTensor S (⊤ : Submodule F F) ≤ S.comap (TensorProduct.rid F V).toLinearMap :=
    by rw [submoduleTensor_eq_span, Submodule.span_le]; rintro _ ⟨s, hs, t, _, rfl⟩
       change TensorProduct.rid F V (s ⊗ₜ[F] t) ∈ S
       rw [TensorProduct.rid_tmul]; exact Submodule.smul_mem S t hs
  have h := hle hv; change TensorProduct.rid F V (v ⊗ₜ[F] (1 : F)) ∈ S at h
  rwa [TensorProduct.rid_tmul, one_smul] at h

private lemma mem_of_neg_nat_smul {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (S : Submodule F M) (c : F) [NeZero c] {z : M} (h : (-c) • z ∈ S) : z ∈ S := by
  simpa [smul_smul, inv_mul_cancel₀ (NeZero.ne c)] using S.smul_mem (-c)⁻¹ h

private lemma exists_smul_of_finrank_eq_one {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    (hW : Module.finrank F W = 1) {w₀ : W} (hw₀ : w₀ ≠ 0) (w : W) : ∃ c : F, w = c • w₀ := by
  have : FiniteDimensional F W := Module.finite_of_finrank_pos (hW ▸ Nat.zero_lt_one)
  have htop := Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hw₀).trans hW.symm)
  exact Submodule.mem_span_singleton.mp (htop ▸ (Submodule.mem_top : w ∈ ⊤)) |>.imp fun _ h ↦ h.symm

private lemma sum_single_mul_single {F : Type*} [Field F] {n : ℕ} (i j : Fin n) :
    ∑ k : Fin n, Pi.single (M := fun _ ↦ F) i 1 k * Pi.single (M := fun _ ↦ F) j 1 k =
      if i = j then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply]
  · intro b _ hbi; simp [Pi.single_apply, hbi]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma sum_single_map {F M : Type*} [Field F] [AddCommGroup M] [Module F M] {n : ℕ}
    (g : (Fin n → F) →ₗ[F] M) (v : Fin n → F) :
    ∑ i : Fin n, v i • g (Pi.single (M := fun _ ↦ F) i (1 : F)) = g v := by
  have hv : ∑ i : Fin n, v i • Pi.single (M := fun _ ↦ F) i (1 : F) = v := by
    ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  have h := congrArg g hv; rw [map_sum] at h; simp_rw [map_smul] at h; exact h

private lemma fin_exists_ne {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : ∃ j : Fin m, i ≠ j :=
  if h0 : i.1 = 0 then
    ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  else ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩

end Helpers

/-! ### Parts (1) and (2) of Theorem `\label{the3.14}` -/

section PartsOneAndTwo

/-- **Theorem `\label{the3.14}`(1)** (`main.tex:978`): for any rank-one `A : SSKEObj F` with even
codomain over a quadratically closed field `F` (`char F ≠ 2`),
`ofSSKEObj A ≅ H(m, n) × A(k | l)`. -/
theorem the3_14_part1 {F : Type u} [Field F] [NeZero (2 : F)]
    (hsq : ∀ a : F, ∃ b : F, b * b = a) (A : SSKEObj.{u} F)
    (hW : Module.finrank F A.W = 1) (hr : Module.finrank F ↥(A.𝒲 0) = 1) :
    ∃ m n k l : ℕ, 1 ≤ m + n ∧ Nonempty (
      let _ := evenHeisenbergModel F m n; let _ := abelianModel F k l
      let _ := decompositionDirectProdGrading (evenHeisenbergGrading F m n) (abelianGrading F k l)
      let _ := prod (evenHeisenbergGrading F m n) (abelianGrading F k l)
      LieSuperalgebra.Equiv F (ofSSKEObj A).grading
        (directProdGrading (evenHeisenbergGrading F m n) (abelianGrading F k l))) := by
  rcases rank_one_nilpotent_iso_evenHeisenberg_prod_abelian hsq
      (isNilpotentLieSuperalgebra_of_classTwo (ofSSKEObj A).isNilpotentOfClassTwo) rfl rfl
      ((finrank_ofSSKE_derived A).trans hW) ((finrank_ofSSKE_derived_comp A 0).trans hr) with
    ⟨m, n, hmn, _, _, he⟩
  exact ⟨m, n, _, _, hmn, he⟩

/-- Nondegenerate specialization of Theorem `\label{the3.14}`(1): `ofSSKEObj A ≅ H(m, n)`. -/
theorem nondegenerate_rank_one_even_iso {F : Type u} [Field F] [NeZero (2 : F)]
    (hsq : ∀ a : F, ∃ b : F, b * b = a) (A : SSKEObj.{u} F)
    (hW : Module.finrank F A.W = 1) (hr : Module.finrank F ↥(A.𝒲 0) = 1)
    (hnd : IsNonDegenerateBilinear A.f) :
    ∃ m n : ℕ, 1 ≤ m + n ∧ Nonempty (
      let _ := evenHeisenbergModel F m n
      LieSuperalgebra.Equiv F (ofSSKEObj A).grading (evenHeisenbergGrading F m n)) := by
  have hHeis : IsEvenCenterHeisenberg (ofSSKEObj A).grading := by
    rw [isEvenCenterHeisenberg_iff, isHeisenberg_iff, centerSubmodule_ofSSKE_eq_derived hnd,
      finrank_ofSSKE_derived]
    exact ⟨⟨rfl, hW⟩, (finrank_ofSSKE_derived_comp A 0).trans hr⟩
  rcases evenHeisenberg_classification hsq (ofSSKEObj A).grading hHeis with ⟨m, n, hmn, _, _, he⟩
  exact ⟨m, n, hmn, he⟩

/-- **Theorem `\label{the3.14}`(2)** (`main.tex:979`): for any rank-one `A : SSKEObj F` with odd
codomain over any field `F`, `ofSSKEObj A ≅ H_m × A(k | l)` for some `1 ≤ m`. -/
theorem the3_14_part2 {F : Type u} [Field F] (A : SSKEObj.{u} F)
    (hW : Module.finrank F A.W = 1) (hs : Module.finrank F ↥(A.𝒲 1) = 1) :
    ∃ m k l : ℕ, 1 ≤ m ∧ Nonempty (
      let _ := oddHeisenbergModel F m; let _ := abelianModel F k l
      let _ := decompositionDirectProdGrading (oddHeisenbergGrading F m) (abelianGrading F k l)
      let _ := prod (oddHeisenbergGrading F m) (abelianGrading F k l)
      LieSuperalgebra.Equiv F (ofSSKEObj A).grading
        (directProdGrading (oddHeisenbergGrading F m) (abelianGrading F k l))) := by
  rcases rank_one_nilpotent_iso_oddHeisenberg_prod_abelian
      (isNilpotentLieSuperalgebra_of_classTwo (ofSSKEObj A).isNilpotentOfClassTwo) rfl rfl
      ((finrank_ofSSKE_derived A).trans hW) ((finrank_ofSSKE_derived_comp A 1).trans hs) with
    ⟨m, hm, _, _, he⟩
  exact ⟨m, _, _, hm, he⟩

/-- Nondegenerate specialization of Theorem `\label{the3.14}`(2): `ofSSKEObj A ≅ H_m`. -/
theorem nondegenerate_rank_one_odd_iso {F : Type u} [Field F] (A : SSKEObj.{u} F)
    (hW : Module.finrank F A.W = 1) (hs : Module.finrank F ↥(A.𝒲 1) = 1)
    (hnd : IsNonDegenerateBilinear A.f) :
    ∃ m : ℕ, 1 ≤ m ∧ Nonempty (
      let _ := oddHeisenbergModel F m
      LieSuperalgebra.Equiv F (ofSSKEObj A).grading (oddHeisenbergGrading F m)) := by
  have hHeis : IsOddCenterHeisenberg (ofSSKEObj A).grading := by
    rw [isOddCenterHeisenberg_iff, isHeisenberg_iff, centerSubmodule_ofSSKE_eq_derived hnd,
      finrank_ofSSKE_derived]
    exact ⟨⟨rfl, hW⟩, (finrank_ofSSKE_derived_comp A 1).trans hs⟩
  rcases oddHeisenberg_classification (ofSSKEObj A).grading hHeis with ⟨m, hm, _, _, he⟩
  exact ⟨m, hm, he⟩

end PartsOneAndTwo

/-! ### Part (3) of Theorem `\label{the3.14}` (Sharp Repaired Form) -/

section PartThree

private def radicalSubmodule {F : Type u} [Field F] (A : SSKEObj F) : Submodule F A.V where
  carrier := {u : A.V | ∀ v : A.V, A.f u v = 0}
  zero_mem' v := by simp
  add_mem' ha hb v := by simp [ha v, hb v]
  smul_mem' c _ ha v := by simp [ha v]

private lemma isGradedSubmodule_radical {F : Type u} [Field F] (A : SSKEObj F) :
    Superalgebra.IsGradedSubmodule A.𝒱 (radicalSubmodule A) := fun i u hu v ↦ by
  have hgr := isGradingPreservingBilinear_iff.mp A.gradingPreserving
  have hhom : ∀ {j : ZMod 2} {x : A.V}, x ∈ A.𝒱 j → A.f (proj A.𝒱 i u) x = 0 := fun {j x} hx ↦ by
    have hsum : A.f (proj A.𝒱 0 u) x + A.f (proj A.𝒱 1 u) x = 0 := by
      rw [← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one, hu x]
    have hne : (0 : ZMod 2) + j ≠ (1 : ZMod 2) + j := by
      rcases eq_zero_or_eq_one j with rfl | rfl <;> decide
    rcases eq_zero_or_eq_one i with rfl | rfl
    · have hp := congrArg (proj A.𝒲 (0 + j)) hsum
      rwa [map_add, map_zero, proj_of_mem_same A.𝒲 (hgr 0 j _ _ (proj_mem A.𝒱 0 u) hx),
        proj_of_mem_ne A.𝒲 (hgr 1 j _ _ (proj_mem A.𝒱 1 u) hx) hne.symm, add_zero] at hp
    · have hp := congrArg (proj A.𝒲 (1 + j)) hsum
      rwa [map_add, map_zero, proj_of_mem_ne A.𝒲 (hgr 0 j _ _ (proj_mem A.𝒱 0 u) hx) hne,
        proj_of_mem_same A.𝒲 (hgr 1 j _ _ (proj_mem A.𝒱 1 u) hx), zero_add] at hp
  rw [← proj_zero_add_proj_one A.𝒱 v, map_add, hhom (proj_mem A.𝒱 0 v),
    hhom (proj_mem A.𝒱 1 v), add_zero]

private lemma exists_graded_compl {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (𝒱 : ZMod 2 → Submodule F V) [DirectSum.Decomposition 𝒱]
    (D₂ : Submodule F V) (hD₂ : Superalgebra.IsGradedSubmodule 𝒱 D₂) :
    ∃ D₁ : Submodule F V, IsCompl D₁ D₂ ∧ Superalgebra.IsGradedSubmodule 𝒱 D₁ := by
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (D₂.comap (𝒱 0).subtype)
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (D₂.comap (𝒱 1).subtype)
  have hpr : ∀ (a₀ : ↥(𝒱 0)) (a₁ : ↥(𝒱 1)),
      proj 𝒱 0 (a₀.1 + a₁.1) = a₀.1 ∧ proj 𝒱 1 (a₀.1 + a₁.1) = a₁.1 := fun a₀ a₁ ↦
    ⟨by rw [map_add, proj_of_mem_same 𝒱 a₀.2, proj_of_mem_ne 𝒱 a₁.2 (by decide), add_zero],
     by rw [map_add, proj_of_mem_ne 𝒱 a₀.2 (by decide), proj_of_mem_same 𝒱 a₁.2, zero_add]⟩
  refine ⟨C₀.map (𝒱 0).subtype ⊔ C₁.map (𝒱 1).subtype,
    ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩, ?_⟩
  · rintro x ⟨hx₁, hx₂⟩
    rcases Submodule.mem_sup.mp hx₁ with ⟨_, ⟨a₀, ha₀, rfl⟩, _, ⟨a₁, ha₁, rfl⟩, rfl⟩
    have h0 : a₀ ∈ D₂.comap (𝒱 0).subtype := by
      have h := hD₂ 0 (a₀.1 + a₁.1) hx₂; rwa [(hpr a₀ a₁).1] at h
    have h1 : a₁ ∈ D₂.comap (𝒱 1).subtype := by
      have h := hD₂ 1 (a₀.1 + a₁.1) hx₂; rwa [(hpr a₀ a₁).2] at h
    have ha₀0 : a₀ = 0 := (Submodule.mem_bot F).mp (hC₀.symm.disjoint.le_bot ⟨ha₀, h0⟩)
    have ha₁0 : a₁ = 0 := (Submodule.mem_bot F).mp (hC₁.symm.disjoint.le_bot ⟨ha₁, h1⟩)
    simp [ha₀0, ha₁0]
  · intro x _
    rcases Submodule.mem_sup.mp (hC₀.symm.sup_eq_top.symm ▸
      (Submodule.mem_top : (⟨proj 𝒱 0 x, proj_mem 𝒱 0 x⟩ : ↥(𝒱 0)) ∈ ⊤)) with
      ⟨c₀, hc₀, d₀, hd₀, heq0⟩
    rcases Submodule.mem_sup.mp (hC₁.symm.sup_eq_top.symm ▸
      (Submodule.mem_top : (⟨proj 𝒱 1 x, proj_mem 𝒱 1 x⟩ : ↥(𝒱 1)) ∈ ⊤)) with
      ⟨c₁, hc₁, d₁, hd₁, heq1⟩
    have h0 : proj 𝒱 0 x = c₀.1 + d₀.1 := (congrArg Subtype.val heq0).symm
    have h1 : proj 𝒱 1 x = c₁.1 + d₁.1 := (congrArg Subtype.val heq1).symm
    rw [show x = (c₀.1 + c₁.1) + (d₀.1 + d₁.1) by rw [← proj_zero_add_proj_one 𝒱 x, h0, h1]; abel]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨c₀, hc₀, rfl⟩ ⟨c₁, hc₁, rfl⟩)
      (add_mem hd₀ hd₁)
  · intro i x hx
    rcases Submodule.mem_sup.mp hx with ⟨_, ⟨a₀, ha₀, rfl⟩, _, ⟨a₁, ha₁, rfl⟩, rfl⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [Submodule.coe_subtype, Submodule.coe_subtype, (hpr a₀ a₁).1]
      exact Submodule.mem_sup_left ⟨a₀, ha₀, rfl⟩
    · rw [Submodule.coe_subtype, Submodule.coe_subtype, (hpr a₀ a₁).2]
      exact Submodule.mem_sup_right ⟨a₁, ha₁, rfl⟩

private lemma span_compl_radical {F : Type u} [Field F] (A : SSKEObj F)
    {D₁ D₂ : Submodule F A.V} (hcompl : IsCompl D₁ D₂)
    (hrad : ∀ u ∈ D₂, ∀ v : A.V, A.f u v = 0) :
    Submodule.span F {w : A.W | ∃ u ∈ D₁, ∃ v ∈ D₁, A.f u v = w} = ⊤ := by
  have hrr : ∀ a ∈ D₂, ∀ b, A.f b a = 0 := fun a ha ↦
    (A.skewSuperSymmetric.forall_left_eq_zero_iff_right A.gradingPreserving a).mpr (hrad a ha)
  rw [eq_top_iff, ← A.span_range, Submodule.span_le]; rintro _ ⟨u, v, rfl⟩
  rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ (Submodule.mem_top : u ∈ ⊤)) with
    ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ (Submodule.mem_top : v ∈ ⊤)) with
    ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  rw [show A.f (u₁ + u₂) (v₁ + v₂) = A.f u₁ v₁ by simp [hrad u₂ hu₂, hrr v₂ hv₂]]
  exact Submodule.subset_span ⟨u₁, hu₁, v₁, hv₁, rfl⟩

private lemma jacobiatorSubmodule_eq_restricted_sup_radical {F : Type u} [Field F] (A : SSKEObj F)
    {D₁ D₂ : Submodule F A.V} (hcompl : IsCompl D₁ D₂)
    (hD₁ : Superalgebra.IsGradedSubmodule A.𝒱 D₁) (hD₂ : Superalgebra.IsGradedSubmodule A.𝒱 D₂)
    (hnD₁ : Nontrivial D₁) (hrad : ∀ u ∈ D₂, ∀ v : A.V, A.f u v = 0)
    (hspan : Submodule.span F {w : A.W | ∃ u ∈ D₁, ∃ v ∈ D₁, A.f u v = w} = ⊤) :
    jacobiatorSubmodule A = restrictedJacobiatorSubmodule A D₁ ⊔ submoduleTensor D₂ ⊤ := by
  by_cases hnD₂ : Nontrivial D₂
  · let hdec : IsDecomposableSSKE A :=
      { V₁ := D₁, V₂ := D₂, isCompl := hcompl, isGradedV₁ := hD₁, isGradedV₂ := hD₂
        nontrivialV₁ := hnD₁, nontrivialV₂ := hnD₂
        orthogonal := fun v₁ _ v₂ hv₂ ↦
          (A.skewSuperSymmetric.forall_left_eq_zero_iff_right A.gradingPreserving v₂).mpr
            (hrad v₂ hv₂) v₁ }
    have hW₁ : hdec.W₁ = ⊤ := by rw [hdec.W₁_def]; exact hspan
    have hW₂ : hdec.W₂ = ⊥ := eq_bot_iff.mpr <| by
      rw [hdec.W₂_def, Submodule.span_le]; rintro _ ⟨u, hu, v, _, rfl⟩; simp [hrad u hu v]
    have hX₂ : restrictedJacobiatorSubmodule A D₂ = ⊥ := eq_bot_iff.mpr <|
      (restrictedJacobiatorSubmodule_le_iff A D₂).mpr fun _ _ _ a b c _ ha _ hb _ hc ↦ by
        simp [hrad a ha, hrad b hb, hrad c hc]
    have hbotR : submoduleTensor D₁ (⊥ : Submodule F A.W) = ⊥ := eq_bot_iff.mpr <| by
      rw [submoduleTensor_eq_span, Submodule.span_le]; rintro _ ⟨_, _, t, ht, rfl⟩
      rw [(Submodule.mem_bot F).mp ht, TensorProduct.tmul_zero]; exact zero_mem _
    have heq := decomposable_jacobiatorSubmodule_eq hdec
    rwa [hW₁, hW₂, hX₂, hbotR, sup_bot_eq, sup_bot_eq] at heq
  · have hD₂_bot : D₂ = ⊥ :=
      Submodule.subsingleton_iff_eq_bot.mp (not_nontrivial_iff_subsingleton.mp hnD₂)
    have hD₁_top : D₁ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      simpa using (show x ∈ D₁ ⊔ ⊥ by rw [← hD₂_bot, hcompl.sup_eq_top]; trivial)
    have hbotL : submoduleTensor (⊥ : Submodule F A.V) (⊤ : Submodule F A.W) = ⊥ :=
      eq_bot_iff.mpr <| by
        rw [submoduleTensor_eq_span, Submodule.span_le]; rintro _ ⟨s, hs, _, _, rfl⟩
        rw [(Submodule.mem_bot F).mp hs, TensorProduct.zero_tmul]; exact zero_mem _
    rw [hD₁_top, hD₂_bot, hbotL, sup_bot_eq]
    exact le_antisymm
      ((jacobiatorSubmodule_le_iff A).mpr fun i j k a b c ha hb hc ↦
        (restrictedJacobiatorSubmodule_le_iff A ⊤).mp le_rfl i j k a b c ha trivial hb trivial hc
          trivial)
      ((restrictedJacobiatorSubmodule_le_iff A ⊤).mpr fun _ _ _ _ _ _ ha _ hb _ hc _ ↦
        jacobiatorGen_mem_jacobiatorSubmodule A ha hb hc)

private def restrictToComplSSKE {F : Type u} [Field F] (A : SSKEObj F)
    (D₁ : Submodule F A.V) (hD₁ : Superalgebra.IsGradedSubmodule A.𝒱 D₁) (hnD₁ : Nontrivial D₁)
    (hspan : Submodule.span F {w : A.W | ∃ u ∈ D₁, ∃ v ∈ D₁, A.f u v = w} = ⊤) : SSKEObj F :=
  { V := ↥D₁, addCommGroupV := inferInstance, moduleV := inferInstance
    finiteDimensionalV := inferInstance, nontrivialV := hnD₁
    𝒱 := Superalgebra.subGrading A.𝒱 D₁, decompositionV :=
      Superalgebra.decompositionSubGrading A.𝒱 hD₁
    W := A.W, addCommGroupW := A.addCommGroupW, moduleW := A.moduleW
    finiteDimensionalW := A.finiteDimensionalW, nontrivialW := A.nontrivialW
    𝒲 := A.𝒲, decompositionW := A.decompositionW
    f := LinearMap.mk₂ F (fun u v ↦ A.f u.1 v.1)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    gradingPreserving := isGradingPreservingBilinear_iff.mpr fun i j u v hu hv ↦
      isGradingPreservingBilinear_iff.mp A.gradingPreserving i j u.1 v.1 hu hv
    skewSuperSymmetric := isSkewSuperSymmetricBilinear_iff.mpr fun i j u v hu hv ↦
      isSkewSuperSymmetricBilinear_iff.mp A.skewSuperSymmetric i j u.1 v.1 hu hv
    span_range := by
      rw [← hspan]; congr 1; ext w
      exact ⟨fun ⟨u, v, h⟩ ↦ ⟨u.1, u.2, v.1, v.2, h⟩,
        fun ⟨u, hu, v, hv, h⟩ ↦ ⟨⟨u, hu⟩, ⟨v, hv⟩, h⟩⟩ }

private lemma finrank_restrict_comp {F : Type u} [Field F] (A : SSKEObj F)
    {D₁ : Submodule F A.V} (hD₁ : Superalgebra.IsGradedSubmodule A.𝒱 D₁) (hnD₁ : Nontrivial D₁)
    (hspan : Submodule.span F {w : A.W | ∃ u ∈ D₁, ∃ v ∈ D₁, A.f u v = w} = ⊤) (i : ZMod 2) :
    Module.finrank F ↥((ofSSKEObj (restrictToComplSSKE A D₁ hD₁ hnD₁ hspan)).grading i) =
      Module.finrank F ↥(A.𝒱 i ⊓ D₁) + Module.finrank F ↥(A.𝒲 i) := by
  rw [← Module.finrank_prod]
  exact LinearEquiv.finrank_eq
    { toFun := fun p ↦ (⟨p.1.1.1, ((mem_directProdGrading_iff).mp p.2).1, p.1.1.2⟩,
        ⟨p.1.2, ((mem_directProdGrading_iff).mp p.2).2⟩)
      invFun := fun p ↦ ⟨(⟨p.1.1, p.1.2.2⟩, p.2.1),
        (mem_directProdGrading_iff).mpr ⟨p.1.2.1, p.2.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma isHeisenberg_restrict {F : Type u} [Field F] {A : SSKEObj F}
    (hW : Module.finrank F A.W = 1) {D₁ : Submodule F A.V}
    (hD₁ : Superalgebra.IsGradedSubmodule A.𝒱 D₁) (hnD₁ : Nontrivial D₁)
    (hnd : ∀ u ∈ D₁, (∀ v ∈ D₁, A.f u v = 0) → u = 0)
    (hspan : Submodule.span F {w : A.W | ∃ u ∈ D₁, ∃ v ∈ D₁, A.f u v = w} = ⊤) :
    let A₁ := restrictToComplSSKE A D₁ hD₁ hnD₁ hspan
    IsHeisenberg (ofSSKEObj A₁).grading ∧
      centerSubmodule (ofSSKEObj A₁).grading = derivedSubmodule (ofSSKEObj A₁).grading := by
  let A₁ := restrictToComplSSKE A D₁ hD₁ hnD₁ hspan
  have hnd₁ : IsNonDegenerateBilinear A₁.f :=
    (A₁.skewSuperSymmetric.isNonDegenerateBilinear_iff_left A₁.gradingPreserving).mpr fun u hu ↦
      Subtype.ext (hnd u.1 u.2 fun v hv ↦ hu ⟨v, hv⟩)
  have hcd := centerSubmodule_ofSSKE_eq_derived hnd₁
  exact ⟨by rw [isHeisenberg_iff, hcd, finrank_ofSSKE_derived]; exact ⟨rfl, hW⟩, hcd⟩

private lemma pullback_of_iso {F M : Type u} [Field F] [AddCommGroup M] [Module F M]
    {ℳ : ZMod 2 → Submodule F M} [DirectSum.Decomposition ℳ] [LieSuperalgebra F ℳ]
    {A : SSKEObj F} {D₁ : Submodule F A.V} (hD₁ : Superalgebra.IsGradedSubmodule A.𝒱 D₁)
    (hnD₁ : Nontrivial D₁)
    (hspan : Submodule.span F {w : A.W | ∃ u ∈ D₁, ∃ v ∈ D₁, A.f u v = w} = ⊤)
    (e : LieSuperalgebra.Equiv F
      (ofSSKEObj (restrictToComplSSKE A D₁ hD₁ hnD₁ hspan)).grading ℳ) :
    ∃ (π : M →ₗ[F] A.V) (ω : M →ₗ[F] A.W),
      (∀ u v : M, A.f (π u) (π v) = ω (bracket ℳ u v)) ∧
      (∀ {i : ZMod 2} {z : M}, z ∈ ℳ i → π z ∈ A.𝒱 i ∧ π z ∈ D₁) ∧
      (∀ z : M, (∃ a b : M, bracket ℳ a b = z) → π z = 0) ∧
      (∀ z : M, z ≠ 0 → π z = 0 → ω z ≠ 0) ∧ (∀ u ∈ D₁, ∃ z : M, π z = u) := by
  let A₁ := restrictToComplSSKE A D₁ hD₁ hnD₁ hspan
  let φ := (ofSSKECarrierEquiv A₁).toLinearMap.comp e.symm.toLinearEquiv.toLinearMap
  refine ⟨D₁.subtype.comp ((LinearMap.fst F ↥D₁ A.W).comp φ),
    (LinearMap.snd F ↥D₁ A.W).comp φ, fun u v ↦ ?_, fun {i z} hz ↦ ?_,
    fun z ⟨a, b, hab⟩ ↦ ?_, fun z hz hπz hωz ↦ ?_,
    fun u hu ↦ ⟨e ((ofSSKECarrierEquiv A₁).symm (⟨u, hu⟩, 0)), ?_⟩⟩
  · have h2 := congrArg (fun p ↦ (ofSSKECarrierEquiv A₁ p).2) (e.symm.map_bracket u v).symm
    rwa [ofSSKEObj_bracket A₁, LinearEquiv.apply_symm_apply] at h2
  · exact ⟨((mem_directProdGrading_iff).mp (e.symm.map_mem hz)).1, Submodule.coe_mem _⟩
  · have hbr : e.symm z = bracket (ofSSKEObj A₁).grading (e.symm a) (e.symm b) := by
      rw [← hab]; exact e.symm.map_bracket a b
    change D₁.subtype (ofSSKECarrierEquiv A₁ (e.symm z)).1 = 0
    rw [hbr, ofSSKEObj_bracket A₁, LinearEquiv.apply_symm_apply]; rfl
  · have hpair : ofSSKECarrierEquiv A₁ (e.symm z) = 0 := Prod.ext (Subtype.ext hπz) hωz
    have h0 : ofSSKECarrierEquiv A₁ (e.symm 0) = 0 := by rw [map_zero e.symm, map_zero]
    exact hz (e.symm.injective ((ofSSKECarrierEquiv A₁).injective (hpair.trans h0.symm)))
  · change D₁.subtype (ofSSKECarrierEquiv A₁
      (e.symm (e ((ofSSKECarrierEquiv A₁).symm (⟨u, hu⟩, 0))))).1 = u
    rw [e.symm_apply_apply, LinearEquiv.apply_symm_apply]; rfl

private lemma restrictedJacobiator_even_case {F : Type u} [Field F] [NeZero (2 : F)]
    [NeZero (3 : F)] (hsq : ∀ a : F, ∃ b : F, b * b = a) (A : SSKEObj F)
    (hW : Module.finrank F A.W = 1) (hr : Module.finrank F ↥(A.𝒲 0) = 1)
    (D₁ : Submodule F A.V) (hD₁ : Superalgebra.IsGradedSubmodule A.𝒱 D₁) (hnD₁ : Nontrivial D₁)
    (hnd : ∀ u ∈ D₁, (∀ v ∈ D₁, A.f u v = 0) → u = 0)
    (hspan : Submodule.span F {w : A.W | ∃ u ∈ D₁, ∃ v ∈ D₁, A.f u v = w} = ⊤) :
    ((Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 2 ∧ Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 0) →
      restrictedJacobiatorSubmodule A D₁ = ⊥) ∧
    ¬ (Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 1 ∧ Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 1) ∧
    (¬ (Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 2 ∧ Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 0) →
      submoduleTensor D₁ ⊤ ≤ restrictedJacobiatorSubmodule A D₁) := by
  let A₁ := restrictToComplSSKE A D₁ hD₁ hnD₁ hspan
  obtain ⟨hH, hcd⟩ := isHeisenberg_restrict hW hD₁ hnD₁ hnd hspan
  have hHeis : IsEvenCenterHeisenberg (ofSSKEObj A₁).grading := by
    rw [isEvenCenterHeisenberg_iff, hcd]; exact ⟨hH, (finrank_ofSSKE_derived_comp A₁ 0).trans hr⟩
  rcases evenHeisenberg_classification hsq (ofSSKEObj A₁).grading hHeis with
    ⟨m, n, hmn, hdim0, hdim1, ⟨e⟩⟩
  let _ := evenHeisenbergModel F m n
  have hW1 : Module.finrank F ↥(A.𝒲 1) = 0 := by have := finrank_zero_add_finrank_one_eq A.𝒲; omega
  have hd0 : Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 2 * m := by
    rw [finrank_restrict_comp, hr] at hdim0; omega
  have hd1 : Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = n := by
    rw [finrank_restrict_comp, hW1] at hdim1; omega
  rcases pullback_of_iso hD₁ hnD₁ hspan e with ⟨π, ω, hπ_f, hπ_mem, hπ_der, hω_ne, hπ_surj⟩
  let M := ((Fin m → F) × (Fin m → F) × F) × (Fin n → F)
  let ex : Fin m → M := fun i ↦ ((Pi.single i 1, 0, 0), 0)
  let ey : Fin m → M := fun i ↦ ((0, Pi.single i 1, 0), 0)
  let ez : M := ((0, 0, 1), 0); let eo : Fin n → M := fun j ↦ ((0, 0, 0), Pi.single j 1)
  let x i := π (ex i); let y i := π (ey i); let q j := π (eo j); let w₀ := ω ez
  have hex_m i : x i ∈ A.𝒱 0 ∧ x i ∈ D₁ := hπ_mem ((mem_prodGrading_zero_iff F _ _).mpr rfl)
  have hey_m i : y i ∈ A.𝒱 0 ∧ y i ∈ D₁ := hπ_mem ((mem_prodGrading_zero_iff F _ _).mpr rfl)
  have heo_m j : q j ∈ A.𝒱 1 ∧ q j ∈ D₁ := hπ_mem ((mem_prodGrading_one_iff F _ _).mpr rfl)
  have hbr (u v : M) : A.f (π u) (π v) =
      ((∑ i, (u.1.1 i * v.1.2.1 i - u.1.2.1 i * v.1.1 i)) + ∑ j, u.2 j * v.2 j) • w₀ := by
    rw [hπ_f]; change ω ((evenHeisenbergModel F m n).bracket u v) = _
    rw [evenHeisenbergModel_bracket_apply, ← map_smul]; congr 1
    exact Prod.ext (Prod.ext (by simp [ez]) (Prod.ext (by simp [ez])
      (by simp [ez, Finset.sum_sub_distrib, mul_comm]))) (by simp [ez])
  have hπ_ez : π ez = 0 := hπ_der ez (if hm0 : 0 < m then
    ⟨ex ⟨0, hm0⟩, ey ⟨0, hm0⟩, by
      change (evenHeisenbergModel F m n).bracket _ _ = _; rw [evenHeisenbergModel_bracket_apply]
      simp [ex, ey, ez, sum_single_mul_single]⟩
    else ⟨eo ⟨0, by omega⟩, eo ⟨0, by omega⟩, by
      change (evenHeisenbergModel F m n).bracket _ _ = _; rw [evenHeisenbergModel_bracket_apply]
      simp [eo, ez, sum_single_mul_single]⟩)
  have hw₀ : w₀ ≠ 0 := hω_ne ez (fun h ↦ one_ne_zero (congrArg (fun p : M ↦ p.1.2.2) h)) hπ_ez
  have hπ_eq (z : M) :
      π z = (∑ i, z.1.1 i • x i) + (∑ i, z.1.2.1 i • y i) + (∑ j, z.2 j • q j) := by
    have hz : z = ((z.1.1, 0, 0), 0) + ((0, z.1.2.1, 0), 0) + z.1.2.2 • ez + ((0, 0, 0), z.2) :=
      Prod.ext (Prod.ext (by change z.1.1 = z.1.1 + 0 + z.1.2.2 • 0 + 0; simp)
        (Prod.ext (by change z.1.2.1 = 0 + z.1.2.1 + z.1.2.2 • 0 + 0; simp)
          (by change z.1.2.2 = 0 + 0 + z.1.2.2 * 1 + 0; simp)))
        (by change z.2 = 0 + 0 + z.1.2.2 • 0 + z.2; simp)
    have s1 := sum_single_map (π.comp ((LinearMap.inl F _ _).comp (LinearMap.inl F _ _))) z.1.1
    have s2 := sum_single_map (π.comp ((LinearMap.inl F _ _).comp
      ((LinearMap.inr F _ _).comp (LinearMap.inl F _ _)))) z.1.2.1
    have s3 := sum_single_map (π.comp (LinearMap.inr F _ _)) z.2
    conv_lhs => rw [hz]
    rw [map_add, map_add, map_add, map_smul, hπ_ez, smul_zero, add_zero]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) s1.symm s2.symm) s3.symm
  have hmem := (restrictedJacobiatorSubmodule_le_iff A D₁).mp le_rfl
  refine ⟨?_, by omega, ?_⟩
  · rintro ⟨hm2, hn0⟩; have hm1 : m = 1 := by omega
    have hn' : n = 0 := by omega
    subst hm1; subst hn'
    rw [eq_bot_iff, restrictedJacobiatorSubmodule_le_iff]; intro i j k a b c ha haD hb hbD hc hcD
    have hkill u (hu1 : u ∈ A.𝒱 1) (huD : u ∈ D₁) : u = 0 :=
      (Submodule.mem_bot F).mp ((Submodule.finrank_eq_zero.mp hd1) ▸ ⟨hu1, huD⟩)
    rcases eq_zero_or_eq_one i with rfl | rfl; swap; · rw [hkill a ha haD]; simp
    rcases eq_zero_or_eq_one j with rfl | rfl; swap; · rw [hkill b hb hbD]; simp
    rcases eq_zero_or_eq_one k with rfl | rfl; swap; · rw [hkill c hc hcD]; simp
    rcases hπ_surj a haD with ⟨u, rfl⟩; rcases hπ_surj b hbD with ⟨v, rfl⟩
    rcases hπ_surj c hcD with ⟨t, rfl⟩
    rw [hbr v t, hbr t u, hbr u v, hπ_eq u, hπ_eq v, hπ_eq t]
    simp only [koszulSign_zero_left, one_smul, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero,
      TensorProduct.add_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      Submodule.mem_bot, smul_add, smul_smul]
    let c₁ := (v.1.1 0 * t.1.2.1 0 - v.1.2.1 0 * t.1.1 0) * u.1.1 0 +
      (t.1.1 0 * u.1.2.1 0 - t.1.2.1 0 * u.1.1 0) * v.1.1 0 +
      (u.1.1 0 * v.1.2.1 0 - u.1.2.1 0 * v.1.1 0) * t.1.1 0
    let c₂ := (v.1.1 0 * t.1.2.1 0 - v.1.2.1 0 * t.1.1 0) * u.1.2.1 0 +
      (t.1.1 0 * u.1.2.1 0 - t.1.2.1 0 * u.1.1 0) * v.1.2.1 0 +
      (u.1.1 0 * v.1.2.1 0 - u.1.2.1 0 * v.1.1 0) * t.1.2.1 0
    have h0 : c₁ • (x 0 ⊗ₜ[F] w₀) + c₂ • (y 0 ⊗ₜ[F] w₀) = 0 := by
      rw [show c₁ = 0 by dsimp [c₁]; ring, show c₂ = 0 by dsimp [c₂]; ring, zero_smul, zero_smul,
        add_zero]
    rw [← h0]; dsimp only [c₁, c₂]; simp only [add_smul]; abel
  · intro hnot
    have hgen : (∀ i, x i ⊗ₜ[F] w₀ ∈ restrictedJacobiatorSubmodule A D₁) ∧
        (∀ i, y i ⊗ₜ[F] w₀ ∈ restrictedJacobiatorSubmodule A D₁) ∧
        (∀ j, q j ⊗ₜ[F] w₀ ∈ restrictedJacobiatorSubmodule A D₁) := by
      by_cases hn0 : 0 < n
      · let j₀ : Fin n := ⟨0, hn0⟩
        have hq0 : q j₀ ⊗ₜ[F] w₀ ∈ restrictedJacobiatorSubmodule A D₁ := by
          have hg := hmem 1 1 1 _ _ _ (heo_m j₀).1 (heo_m j₀).2 (heo_m j₀).1 (heo_m j₀).2
            (heo_m j₀).1 (heo_m j₀).2
          simp only [q, hbr, eo, Pi.zero_apply, mul_zero, sub_self, Finset.sum_const_zero,
            zero_add, sum_single_mul_single, ↓reduceIte, one_smul, koszulSign_one_one,
            Units.neg_smul] at hg
          refine mem_of_neg_nat_smul _ 3 ?_
          rwa [show (-(3 : F)) • (q j₀ ⊗ₜ[F] w₀) =
            -(q j₀ ⊗ₜ[F] w₀) + -(q j₀ ⊗ₜ[F] w₀) + -(q j₀ ⊗ₜ[F] w₀) by
              rw [neg_smul, show (3 : F) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
              abel]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
        · simpa [x, q, hbr, ex, eo, sum_single_mul_single] using
            hmem 0 1 1 _ _ _ (hex_m i).1 (hex_m i).2 (heo_m j₀).1 (heo_m j₀).2
              (heo_m j₀).1 (heo_m j₀).2
        · simpa [y, q, hbr, ey, eo, sum_single_mul_single] using
            hmem 0 1 1 _ _ _ (hey_m i).1 (hey_m i).2 (heo_m j₀).1 (heo_m j₀).2
              (heo_m j₀).1 (heo_m j₀).2
        · by_cases hj : j = j₀
          · rwa [hj]
          · simpa [q, hbr, eo, sum_single_mul_single, hj, Ne.symm hj] using
              hmem 1 1 1 _ _ _ (heo_m j).1 (heo_m j).2 (heo_m j₀).1 (heo_m j₀).2
                (heo_m j₀).1 (heo_m j₀).2
      · have hm2 : 2 ≤ m := by omega
        refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ absurd j.2 (by omega)⟩
        · rcases fin_exists_ne hm2 i with ⟨j, hij⟩
          simpa [x, y, hbr, ex, ey, sum_single_mul_single, hij.symm] using
            hmem 0 0 0 _ _ _ (hex_m i).1 (hex_m i).2 (hex_m j).1 (hex_m j).2
              (hey_m j).1 (hey_m j).2
        · rcases fin_exists_ne hm2 i with ⟨j, hij⟩
          simpa [x, y, hbr, ex, ey, sum_single_mul_single, hij] using
            hmem 0 0 0 _ _ _ (hey_m i).1 (hey_m i).2 (hex_m j).1 (hex_m j).2
              (hey_m j).1 (hey_m j).2
    rw [submoduleTensor_eq_span, Submodule.span_le]; rintro _ ⟨u, hu, w, _, rfl⟩
    rcases hπ_surj u hu with ⟨z, rfl⟩; rcases exists_smul_of_finrank_eq_one hW hw₀ w with ⟨c, rfl⟩
    rw [hπ_eq z, TensorProduct.tmul_smul]; refine Submodule.smul_mem _ c ?_
    simp only [TensorProduct.add_tmul, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']
    exact add_mem (add_mem
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (z.1.1 i) (hgen.1 i))
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (z.1.2.1 i) (hgen.2.1 i)))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (z.2 j) (hgen.2.2 j))

private lemma restrictedJacobiator_odd_case {F : Type u} [Field F] [NeZero (2 : F)]
    (A : SSKEObj F) (hW : Module.finrank F A.W = 1) (hs : Module.finrank F ↥(A.𝒲 1) = 1)
    (D₁ : Submodule F A.V) (hD₁ : Superalgebra.IsGradedSubmodule A.𝒱 D₁) (hnD₁ : Nontrivial D₁)
    (hnd : ∀ u ∈ D₁, (∀ v ∈ D₁, A.f u v = 0) → u = 0)
    (hspan : Submodule.span F {w : A.W | ∃ u ∈ D₁, ∃ v ∈ D₁, A.f u v = w} = ⊤) :
    ¬ (Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 2 ∧ Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 0) ∧
    ((Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 1 ∧ Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 1) →
      restrictedJacobiatorSubmodule A D₁ = submoduleTensor (A.𝒱 1 ⊓ D₁) ⊤) ∧
    (¬ (Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 1 ∧ Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 1) →
      submoduleTensor D₁ ⊤ ≤ restrictedJacobiatorSubmodule A D₁) := by
  let A₁ := restrictToComplSSKE A D₁ hD₁ hnD₁ hspan
  obtain ⟨hH, hcd⟩ := isHeisenberg_restrict hW hD₁ hnD₁ hnd hspan
  have hHeis : IsOddCenterHeisenberg (ofSSKEObj A₁).grading := by
    rw [isOddCenterHeisenberg_iff, hcd]; exact ⟨hH, (finrank_ofSSKE_derived_comp A₁ 1).trans hs⟩
  rcases oddHeisenberg_classification (ofSSKEObj A₁).grading hHeis with
    ⟨m, hm, hdim0, hdim1, ⟨e⟩⟩
  let _ := oddHeisenbergModel F m
  have hW0 : Module.finrank F ↥(A.𝒲 0) = 0 := by have := finrank_zero_add_finrank_one_eq A.𝒲; omega
  have hd0 : Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = m := by
    rw [finrank_restrict_comp, hW0] at hdim0; omega
  have hd1 : Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = m := by
    rw [finrank_restrict_comp, hs] at hdim1; omega
  rcases pullback_of_iso hD₁ hnD₁ hspan e with ⟨π, ω, hπ_f, hπ_mem, hπ_der, hω_ne, hπ_surj⟩
  let M := (Fin m → F) × ((Fin m → F) × F)
  let ex : Fin m → M := fun i ↦ (Pi.single i 1, (0, 0))
  let ey : Fin m → M := fun i ↦ (0, (Pi.single i 1, 0)); let ez : M := (0, (0, 1))
  let x i := π (ex i); let y i := π (ey i); let w₀ := ω ez
  have hex_m i : x i ∈ A.𝒱 0 ∧ x i ∈ D₁ := hπ_mem ((mem_prodGrading_zero_iff F _ _).mpr rfl)
  have hey_m i : y i ∈ A.𝒱 1 ∧ y i ∈ D₁ := hπ_mem ((mem_prodGrading_one_iff F _ _).mpr rfl)
  have hbr (u v : M) : A.f (π u) (π v) = (∑ i, (u.1 i * v.2.1 i - u.2.1 i * v.1 i)) • w₀ := by
    rw [hπ_f]; change ω ((oddHeisenbergModel F m).bracket u v) = _
    rw [oddHeisenbergModel_bracket_apply, ← map_smul]; congr 1
    exact Prod.ext (by simp [ez]) (Prod.ext (by simp [ez])
      (by simp [ez, Finset.sum_sub_distrib, mul_comm]))
  have hπ_ez : π ez = 0 := hπ_der ez ⟨ex ⟨0, hm⟩, ey ⟨0, hm⟩, by
    change (oddHeisenbergModel F m).bracket _ _ = _; rw [oddHeisenbergModel_bracket_apply]
    simp [ex, ey, ez, sum_single_mul_single]⟩
  have hw₀ : w₀ ≠ 0 := hω_ne ez (fun h ↦ one_ne_zero (congrArg (fun p : M ↦ p.2.2) h)) hπ_ez
  have hπ_eq (z : M) : π z = (∑ i, z.1 i • x i) + (∑ i, z.2.1 i • y i) := by
    have hz : z = (z.1, (0, 0)) + (0, (z.2.1, 0)) + z.2.2 • ez :=
      Prod.ext (by change z.1 = z.1 + 0 + z.2.2 • 0; simp)
        (Prod.ext (by change z.2.1 = 0 + z.2.1 + z.2.2 • 0; simp)
          (by change z.2.2 = 0 + 0 + z.2.2 * 1; simp))
    have s1 := sum_single_map (π.comp (LinearMap.inl F _ _)) z.1
    have s2 := sum_single_map (π.comp ((LinearMap.inr F _ _).comp (LinearMap.inl F _ _))) z.2.1
    conv_lhs => rw [hz]
    rw [map_add, map_add, map_smul, hπ_ez, smul_zero, add_zero]
    exact congrArg₂ (· + ·) s1.symm s2.symm
  have hmem := (restrictedJacobiatorSubmodule_le_iff A D₁).mp le_rfl
  refine ⟨by omega, ?_, ?_⟩
  · rintro ⟨hm1, _⟩; have hm' : m = 1 := by omega
    subst hm'
    have hxy0 : A.f (x 0) (y 0) = w₀ := by simp [x, y, hbr, ex, ey]
    have hx0_ne : (⟨x 0, hex_m 0⟩ : ↥(A.𝒱 0 ⊓ D₁)) ≠ 0 := fun h ↦
      hw₀ (by rw [← hxy0, show x 0 = 0 from congrArg Subtype.val h, map_zero, LinearMap.zero_apply])
    have hy0_ne : (⟨y 0, hey_m 0⟩ : ↥(A.𝒱 1 ⊓ D₁)) ≠ 0 := fun h ↦
      hw₀ (by rw [← hxy0, show y 0 = 0 from congrArg Subtype.val h, map_zero])
    have hsame : ∀ {i : ZMod 2} {u v : A.V}, u ∈ A.𝒱 i → v ∈ A.𝒱 i → A.f u v = 0 :=
      fun {i u v} hu hv ↦ (Submodule.mem_bot F).mp <| (Submodule.finrank_eq_zero.mp hW0) ▸
        (show i + i = 0 by rcases eq_zero_or_eq_one i with rfl | rfl <;> decide) ▸
        isGradingPreservingBilinear_iff.mp A.gradingPreserving i i u v hu hv
    refine le_antisymm ?_ ?_
    · rw [restrictedJacobiatorSubmodule_le_iff]; intro i j k a b c ha haD hb hbD hc hcD
      have hcancel : ∀ {u v z : A.V}, u ∈ A.𝒱 0 → u ∈ D₁ → v ∈ A.𝒱 0 → v ∈ D₁ →
          z ∈ A.𝒱 1 → z ∈ D₁ → u ⊗ₜ[F] A.f v z + v ⊗ₜ[F] A.f z u = 0 := by
        intro u v z hu0 huD hv0 hvD hz1 hzD
        rcases exists_smul_of_finrank_eq_one hd0 hx0_ne ⟨u, hu0, huD⟩ with ⟨α, hα⟩
        rcases exists_smul_of_finrank_eq_one hd0 hx0_ne ⟨v, hv0, hvD⟩ with ⟨β, hβ⟩
        rcases exists_smul_of_finrank_eq_one hd1 hy0_ne ⟨z, hz1, hzD⟩ with ⟨γ, hγ⟩
        rw [show u = α • x 0 from congrArg Subtype.val hα,
          show v = β • x 0 from congrArg Subtype.val hβ,
          show z = γ • y 0 from congrArg Subtype.val hγ]
        simp only [map_smul, LinearMap.smul_apply, hxy0,
          show A.f (y 0) (x 0) = -w₀ by simp [x, y, hbr, ex, ey], smul_neg,
          TensorProduct.tmul_neg, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
        rw [show γ * β * α = α * γ * β by ring, add_neg_cancel]
      have hus : ∀ {u : A.V} (s : ℤˣ) (w : A.W), u ∈ A.𝒱 1 ⊓ D₁ →
          s • (u ⊗ₜ[F] w) ∈ submoduleTensor (A.𝒱 1 ⊓ D₁) ⊤ := fun s w hu ↦ by
        rcases Int.units_eq_one_or s with rfl | rfl <;>
          simp [tmul_mem_submoduleTensor (S := A.𝒱 1 ⊓ D₁) (T := (⊤ : Submodule F A.W)) hu trivial]
      rcases eq_zero_or_eq_one i with rfl | rfl <;>
        rcases eq_zero_or_eq_one j with rfl | rfl <;> rcases eq_zero_or_eq_one k with rfl | rfl
      · rw [hsame hb hc, hsame hc ha, hsame ha hb]; simp
      · rw [hsame ha hb, koszulSign_zero_left, koszulSign_zero_left, one_smul, one_smul,
          TensorProduct.tmul_zero, smul_zero, add_zero, hcancel ha haD hb hbD hc hcD]
        exact zero_mem _
      · rw [hsame hc ha, koszulSign_zero_left, koszulSign_zero_right, koszulSign_zero_left,
          one_smul, one_smul, one_smul, TensorProduct.tmul_zero, add_zero, add_comm,
          hcancel hc hcD ha haD hb hbD]; exact zero_mem _
      · rw [hsame hb hc, TensorProduct.tmul_zero, smul_zero, zero_add]
        exact add_mem (hus _ _ ⟨hb, hbD⟩) (hus _ _ ⟨hc, hcD⟩)
      · rw [hsame hb hc, koszulSign_zero_left, koszulSign_zero_left, one_smul, one_smul,
          TensorProduct.tmul_zero, smul_zero, zero_add, hcancel hb hbD hc hcD ha haD]
        exact zero_mem _
      · rw [hsame hc ha, TensorProduct.tmul_zero, smul_zero, add_zero]
        exact add_mem (hus _ _ ⟨ha, haD⟩) (hus _ _ ⟨hc, hcD⟩)
      · rw [hsame ha hb, TensorProduct.tmul_zero, smul_zero, add_zero]
        exact add_mem (hus _ _ ⟨ha, haD⟩) (hus _ _ ⟨hb, hbD⟩)
      · rw [hsame hb hc, hsame hc ha, hsame ha hb]; simp
    · have hy0 : y 0 ⊗ₜ[F] w₀ ∈ restrictedJacobiatorSubmodule A D₁ := by
        have hg := hmem 0 1 1 _ _ _ (hex_m 0).1 (hex_m 0).2 (hey_m 0).1 (hey_m 0).2
          (hey_m 0).1 (hey_m 0).2
        simp only [hsame (hey_m 0).1 (hey_m 0).1, hxy0,
          show A.f (y 0) (x 0) = -w₀ by simp [x, y, hbr, ex, ey], TensorProduct.tmul_zero,
          smul_zero, zero_add, koszulSign_zero_right, one_smul, koszulSign_one_one, Units.neg_smul,
          TensorProduct.tmul_neg] at hg
        refine mem_of_neg_nat_smul _ 2 ?_
        rwa [show (-(2 : F)) • (y 0 ⊗ₜ[F] w₀) = -(y 0 ⊗ₜ[F] w₀) + -(y 0 ⊗ₜ[F] w₀) by
          rw [neg_smul, two_smul]; abel]
      rw [submoduleTensor_eq_span, Submodule.span_le]; rintro _ ⟨u, hu, w, _, rfl⟩
      rcases exists_smul_of_finrank_eq_one hd1 hy0_ne ⟨u, hu⟩ with ⟨β, hβ⟩
      rcases exists_smul_of_finrank_eq_one hW hw₀ w with ⟨c, rfl⟩
      rw [show u = β • y 0 from congrArg Subtype.val hβ, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ c (Submodule.smul_mem _ β hy0)
  · intro hnot
    have hm2 : 2 ≤ m := by omega
    have hgx i : x i ⊗ₜ[F] w₀ ∈ restrictedJacobiatorSubmodule A D₁ := by
      rcases fin_exists_ne hm2 i with ⟨j, hij⟩
      simpa [x, y, hbr, ex, ey, sum_single_mul_single, hij.symm] using
        hmem 0 0 1 _ _ _ (hex_m i).1 (hex_m i).2 (hex_m j).1 (hex_m j).2 (hey_m j).1 (hey_m j).2
    have hgy i : y i ⊗ₜ[F] w₀ ∈ restrictedJacobiatorSubmodule A D₁ := by
      rcases fin_exists_ne hm2 i with ⟨j, hij⟩
      simpa [x, y, hbr, ex, ey, sum_single_mul_single, hij] using
        hmem 1 0 1 _ _ _ (hey_m i).1 (hey_m i).2 (hex_m j).1 (hex_m j).2 (hey_m j).1 (hey_m j).2
    rw [submoduleTensor_eq_span, Submodule.span_le]; rintro _ ⟨u, hu, w, _, rfl⟩
    rcases hπ_surj u hu with ⟨z, rfl⟩; rcases exists_smul_of_finrank_eq_one hW hw₀ w with ⟨c, rfl⟩
    rw [hπ_eq z, TensorProduct.tmul_smul]; refine Submodule.smul_mem _ c ?_
    simp only [TensorProduct.add_tmul, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']
    exact add_mem (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (z.1 i) (hgx i))
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (z.2.1 i) (hgy i))

/-- **Theorem `\label{the3.14}`(3) (sharp repaired form)** (`main.tex:980`): over a quadratically
closed field `F` with `char F ≠ 2, 3`, any rank-one `A : SSKEObj F` splits as `A.V = D₁ ⊕ D₂`
into graded submodules with `D₂` the radical of `A.f` and `A.f|_{D₁}` nondegenerate spanning
`A.W`, with exact jacobiator submodule `X_f` in all cases. -/
theorem the3_14_part3 {F : Type u} [Field F] [NeZero (2 : F)] [NeZero (3 : F)]
    (hsq : ∀ a : F, ∃ b : F, b * b = a) (A : SSKEObj.{u} F)
    (hW : Module.finrank F A.W = 1) :
    ∃ D₁ D₂ : Submodule F A.V,
      IsCompl D₁ D₂ ∧ Superalgebra.IsGradedSubmodule A.𝒱 D₁ ∧
      Superalgebra.IsGradedSubmodule A.𝒱 D₂ ∧
      (∀ u ∈ D₂, ∀ v : A.V, A.f u v = 0) ∧
      (∀ u ∈ D₁, (∀ v ∈ D₁, A.f u v = 0) → u = 0) ∧
      Submodule.span F {w : A.W | ∃ u ∈ D₁, ∃ v ∈ D₁, A.f u v = w} = ⊤ ∧
      ((Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 2 ∧ Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 0) →
        jacobiatorSubmodule A = submoduleTensor D₂ ⊤) ∧
      ((Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 1 ∧ Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 1) →
        jacobiatorSubmodule A = submoduleTensor ((A.𝒱 1 ⊓ D₁) ⊔ D₂) ⊤) ∧
      (¬ (Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 2 ∧ Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 0) →
       ¬ (Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 1 ∧ Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 1) →
        jacobiatorSubmodule A = ⊤) := by
  let D₂ := radicalSubmodule A
  have hD₂ : Superalgebra.IsGradedSubmodule A.𝒱 D₂ := isGradedSubmodule_radical A
  obtain ⟨D₁, hcompl, hD₁⟩ := exists_graded_compl A.𝒱 D₂ hD₂
  have hrad : ∀ u ∈ D₂, ∀ v : A.V, A.f u v = 0 := fun _ hu ↦ hu
  have hrad_r : ∀ u ∈ D₂, ∀ v : A.V, A.f v u = 0 := fun u hu ↦
    (A.skewSuperSymmetric.forall_left_eq_zero_iff_right A.gradingPreserving u).mpr hu
  have hnd : ∀ u ∈ D₁, (∀ v ∈ D₁, A.f u v = 0) → u = 0 := fun u huD₁ hu0 ↦
    (Submodule.mem_bot F).mp (hcompl.disjoint.le_bot ⟨huD₁, fun v ↦ by
      rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ (Submodule.mem_top : v ∈ ⊤)) with
        ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      rw [map_add, hu0 v₁ hv₁, hrad_r v₂ hv₂ u, add_zero]⟩)
  have hspan := span_compl_radical A hcompl hrad
  have hnD₁ : Nontrivial D₁ := by
    by_contra hsub; have : Subsingleton ↥D₁ := not_nontrivial_iff_subsingleton.mp hsub
    have hbot : Submodule.span F {w : A.W | ∃ u ∈ D₁, ∃ v ∈ D₁, A.f u v = w} = ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]; rintro _ ⟨u, hu, _, _, rfl⟩
      have hu0 : u = 0 := congrArg Subtype.val (Subsingleton.elim (⟨u, hu⟩ : D₁) 0); simp [hu0]
    obtain ⟨w, hw⟩ := exists_ne (0 : A.W)
    exact hw ((Submodule.mem_bot F).mp ((hspan.symm.trans hbot) ▸ (Submodule.mem_top : w ∈ ⊤)))
  have hjac := jacobiatorSubmodule_eq_restricted_sup_radical A hcompl hD₁ hD₂ hnD₁ hrad hspan
  have hsup_top : submoduleTensor D₁ (⊤ : Submodule F A.W) ⊔ submoduleTensor D₂ ⊤ = ⊤ := by
    rw [← submoduleTensor_sup_left, hcompl.sup_eq_top]
    exact eq_top_iff.mpr fun z _ ↦ TensorProduct.inductionOn z
      (fun _ _ ↦ tmul_mem_submoduleTensor trivial trivial) (fun _ _ hx hy ↦ add_mem hx hy)
  refine ⟨D₁, D₂, hcompl, hD₁, hD₂, hrad, hnd, hspan, ?_⟩
  have hsum := finrank_zero_add_finrank_one_eq A.𝒲; rw [hW] at hsum
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : Module.finrank F ↥(A.𝒲 0) ≤ 1) with
    hr0 | hr1
  · obtain ⟨hno20, h11, hoth⟩ :=
      restrictedJacobiator_odd_case A hW (by omega) D₁ hD₁ hnD₁ hnd hspan
    exact ⟨fun h20 ↦ absurd h20 hno20, fun h ↦ by rw [hjac, h11 h, ← submoduleTensor_sup_left],
      fun _ hno11 ↦ by rw [hjac]; exact eq_top_iff.mpr (hsup_top ▸ sup_le_sup_right (hoth hno11) _)⟩
  · obtain ⟨h20, hno11, hoth⟩ :=
      restrictedJacobiator_even_case hsq A hW hr1 D₁ hD₁ hnD₁ hnd hspan
    exact ⟨fun h ↦ by rw [hjac, h20 h, bot_sup_eq], fun h11 ↦ absurd h11 hno11,
      fun hno20 _ ↦ by rw [hjac]; exact eq_top_iff.mpr (hsup_top ▸ sup_le_sup_right (hoth hno20) _)⟩

end PartThree

/-! ### Counterexamples to Literal Theorem `\label{the3.14}`(3) -/

section Counterexamples

private lemma unique_radical_of_compl_nondegenerate {F : Type u} [Field F] {A : SSKEObj F}
    {D₁ D₂ : Submodule F A.V} (hcompl : IsCompl D₁ D₂)
    (hrad : ∀ u ∈ D₂, ∀ v : A.V, A.f u v = 0)
    (hnd : ∀ u ∈ D₁, (∀ v ∈ D₁, A.f u v = 0) → u = 0) : D₂ = radicalSubmodule A :=
  le_antisymm hrad fun u hu ↦ by
    rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ (Submodule.mem_top : u ∈ ⊤)) with
      ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have hu₁0 : u₁ = 0 := hnd u₁ hu₁ fun v _ ↦ by
      have hsum : A.f u₁ v + A.f u₂ v = 0 := by rw [← LinearMap.add_apply, ← map_add]; exact hu v
      rwa [hrad u₂ hu₂ v, add_zero] at hsum
    simpa [hu₁0] using hu₂

private lemma le_of_compl_graded_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {𝒱 : ZMod 2 → Submodule F V} [DirectSum.Decomposition 𝒱] {D₁ D₂ : Submodule F V}
    (hcompl : IsCompl D₁ D₂) (hD₁ : Superalgebra.IsGradedSubmodule 𝒱 D₁) (hD₂ : D₂ ≤ 𝒱 0) :
    𝒱 1 ≤ D₁ := fun x hx ↦ by
  rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ (Submodule.mem_top : x ∈ ⊤)) with
    ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  have hp := proj_of_mem_same 𝒱 hx
  rw [map_add, proj_of_mem_ne 𝒱 (hD₂ hx₂) (by decide : (0 : ZMod 2) ≠ 1), add_zero] at hp
  rw [← hp]; exact hD₁ 1 x₁ hx₁

private noncomputable abbrev zeroTwoObj (F : Type u) [Field F] : SSKEObj.{u} F :=
  { V := F × (F × F), addCommGroupV := inferInstance, moduleV := inferInstance
    finiteDimensionalV := inferInstance, nontrivialV := ⟨(1, (0, 0)), 0, by simp⟩
    𝒱 := Superalgebra.prodGrading F F (F × F)
    decompositionV := Superalgebra.instDecompositionProdGrading F F (F × F)
    W := F, addCommGroupW := inferInstance, moduleW := inferInstance
    finiteDimensionalW := inferInstance, nontrivialW := inferInstance
    𝒲 := Superalgebra.complGrading (⊤ : Submodule F F) ⊥
    decompositionW := Superalgebra.decompositionComplGrading isCompl_top_bot
    f := LinearMap.mk₂ F (fun a b ↦ a.2.1 * b.2.1 + a.2.2 * b.2.2)
      (fun _ _ _ ↦ by simp only [Prod.snd_add, Prod.fst_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Prod.snd_add, Prod.fst_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; ring)
    gradingPreserving := isGradingPreservingBilinear_iff.mpr fun i j x y hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [zero_add, Superalgebra.complGrading_zero]; trivial
      · rw [zero_add, Superalgebra.complGrading_one, Submodule.mem_bot]
        have h := (mem_prodGrading_zero_iff F F (F × F)).mp hx
        change x.2.1 * y.2.1 + x.2.2 * y.2.2 = 0; simp [congrArg Prod.fst h, congrArg Prod.snd h]
      · rw [add_zero, Superalgebra.complGrading_one, Submodule.mem_bot]
        have h := (mem_prodGrading_zero_iff F F (F × F)).mp hy
        change x.2.1 * y.2.1 + x.2.2 * y.2.2 = 0; simp [congrArg Prod.fst h, congrArg Prod.snd h]
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, Superalgebra.complGrading_zero]; trivial
    skewSuperSymmetric := isSkewSuperSymmetricBilinear_iff.mpr fun i j x y hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · have h := (mem_prodGrading_zero_iff F F (F × F)).mp hx
        change x.2.1 * y.2.1 + x.2.2 * y.2.2 = -(1 • (y.2.1 * x.2.1 + y.2.2 * x.2.2))
        simp [congrArg Prod.fst h, congrArg Prod.snd h]
      · have h := (mem_prodGrading_zero_iff F F (F × F)).mp hx
        change x.2.1 * y.2.1 + x.2.2 * y.2.2 = -(1 • (y.2.1 * x.2.1 + y.2.2 * x.2.2))
        simp [congrArg Prod.fst h, congrArg Prod.snd h]
      · have h := (mem_prodGrading_zero_iff F F (F × F)).mp hy
        change x.2.1 * y.2.1 + x.2.2 * y.2.2 = -(1 • (y.2.1 * x.2.1 + y.2.2 * x.2.2))
        simp [congrArg Prod.fst h, congrArg Prod.snd h]
      · rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
        change x.2.1 * y.2.1 + x.2.2 * y.2.2 = y.2.1 * x.2.1 + y.2.2 * x.2.2; ring
    span_range := eq_top_iff.mpr fun c _ ↦
      Submodule.subset_span ⟨(0, (c, 0)), (0, (1, 0)), by change c * 1 + 0 * 0 = c; ring⟩ }

private noncomputable abbrev oneOneObj (F : Type u) [Field F] : SSKEObj.{u} F :=
  { V := (F × F) × F, addCommGroupV := inferInstance, moduleV := inferInstance
    finiteDimensionalV := inferInstance, nontrivialV := ⟨((1, 0), 0), 0, by simp⟩
    𝒱 := Superalgebra.prodGrading F (F × F) F
    decompositionV := Superalgebra.instDecompositionProdGrading F (F × F) F
    W := F, addCommGroupW := inferInstance, moduleW := inferInstance
    finiteDimensionalW := inferInstance, nontrivialW := inferInstance
    𝒲 := Superalgebra.complGrading (⊥ : Submodule F F) ⊤
    decompositionW := Superalgebra.decompositionComplGrading isCompl_bot_top
    f := LinearMap.mk₂ F (fun a b ↦ a.1.1 * b.2 - a.2 * b.1.1)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    gradingPreserving := isGradingPreservingBilinear_iff.mpr fun i j x y hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · rw [zero_add, Superalgebra.complGrading_zero, Submodule.mem_bot]
        change x.1.1 * y.2 - x.2 * y.1.1 = 0
        simp [(mem_prodGrading_zero_iff F (F × F) F).mp hx,
          (mem_prodGrading_zero_iff F (F × F) F).mp hy]
      · rw [zero_add, Superalgebra.complGrading_one]; trivial
      · rw [add_zero, Superalgebra.complGrading_one]; trivial
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, Superalgebra.complGrading_zero, Submodule.mem_bot]
        change x.1.1 * y.2 - x.2 * y.1.1 = 0
        simp [congrArg Prod.fst ((mem_prodGrading_one_iff F (F × F) F).mp hx),
          congrArg Prod.fst ((mem_prodGrading_one_iff F (F × F) F).mp hy)]
    skewSuperSymmetric := isSkewSuperSymmetricBilinear_iff.mpr fun i j x y hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · change x.1.1 * y.2 - x.2 * y.1.1 = -(1 • (y.1.1 * x.2 - y.2 * x.1.1)); simp; ring
      · change x.1.1 * y.2 - x.2 * y.1.1 = -(1 • (y.1.1 * x.2 - y.2 * x.1.1)); simp; ring
      · change x.1.1 * y.2 - x.2 * y.1.1 = -(1 • (y.1.1 * x.2 - y.2 * x.1.1)); simp; ring
      · rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
        change x.1.1 * y.2 - x.2 * y.1.1 = y.1.1 * x.2 - y.2 * x.1.1
        simp [congrArg Prod.fst ((mem_prodGrading_one_iff F (F × F) F).mp hx),
          congrArg Prod.fst ((mem_prodGrading_one_iff F (F × F) F).mp hy)]
    span_range := eq_top_iff.mpr fun c _ ↦
      Submodule.subset_span ⟨((c, 0), 0), ((0, 0), 1), by change c * 1 - 0 * 0 = c; ring⟩ }

/-- **Counterexample to literal Theorem `\label{the3.14}`(3) for `dim D₁ = (0 | 2)`**
(`main.tex:980`): over any field `F` (`char F ≠ 3`), `H(0, 2) × A(1 | 0)` is decomposable of
rank one with `jacobiatorSubmodule A = ⊤ ≠ submoduleTensor D₂ ⊤` for every complementary graded
radical decomposition `(D₁, D₂)` (all having `dim D₁ = (0 | 2)`). -/
theorem counterexample_the3_14_zero_two (F : Type u) [Field F] [NeZero (3 : F)] :
    ∃ (A : SSKEObj.{u} F),
      Module.finrank F A.W = 1 ∧ Module.finrank F ↥(A.𝒲 0) = 1 ∧
      Nonempty (IsDecomposableSSKE A) ∧ jacobiatorSubmodule A = ⊤ ∧
      (∀ D₁ D₂ : Submodule F A.V,
        IsCompl D₁ D₂ → Superalgebra.IsGradedSubmodule A.𝒱 D₁ →
        Superalgebra.IsGradedSubmodule A.𝒱 D₂ →
        (∀ u ∈ D₂, ∀ v : A.V, A.f u v = 0) →
        (∀ u ∈ D₁, (∀ v ∈ D₁, A.f u v = 0) → u = 0) →
        Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 0 ∧ Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 2 ∧
        jacobiatorSubmodule A ≠ submoduleTensor D₂ ⊤) := by
  let A := zeroTwoObj F
  let e₀ : A.V := (1, (0, 0)); let z₁ : A.V := (0, (1, 0)); let z₂ : A.V := (0, (0, 1))
  have he₀ : e₀ ∈ A.𝒱 0 := (mem_prodGrading_zero_iff F _ _).mpr rfl
  have hz₁ : z₁ ∈ A.𝒱 1 := (mem_prodGrading_one_iff F _ _).mpr rfl
  have hz₂ : z₂ ∈ A.𝒱 1 := (mem_prodGrading_one_iff F _ _).mpr rfl
  have hdec : IsDecomposableSSKE A :=
    { V₁ := A.𝒱 1, V₂ := A.𝒱 0, isCompl := (Superalgebra.isCompl A.𝒱).symm
      isGradedV₁ := fun i x hx ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [proj_of_mem_ne A.𝒱 hx (by decide)]; exact zero_mem _
        · rwa [proj_of_mem_same A.𝒱 hx]
      isGradedV₂ := fun i x hx ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rwa [proj_of_mem_same A.𝒱 hx]
        · rw [proj_of_mem_ne A.𝒱 hx (by decide)]; exact zero_mem _
      nontrivialV₁ := ⟨⟨z₁, hz₁⟩, 0, fun h ↦ one_ne_zero (congrArg (fun p : ↥(A.𝒱 1) ↦ p.1.2.1) h)⟩
      nontrivialV₂ := ⟨⟨e₀, he₀⟩, 0, fun h ↦ one_ne_zero (congrArg (fun p : ↥(A.𝒱 0) ↦ p.1.1) h)⟩
      orthogonal := fun v₁ _ v₂ hv₂ ↦ by
        have h := (mem_prodGrading_zero_iff F F (F × F)).mp hv₂
        change v₁.2.1 * v₂.2.1 + v₁.2.2 * v₂.2.2 = 0
        simp [congrArg Prod.fst h, congrArg Prod.snd h] }
  have hm_z₁ : z₁ ⊗ₜ[F] (1 : F) ∈ jacobiatorSubmodule A := by
    have hg := jacobiatorGen_mem_jacobiatorSubmodule A hz₁ hz₁ hz₁
    rw [show A.f z₁ z₁ = (1 : F) by change (1 : F) * 1 + 0 * 0 = 1; ring,
      koszulSign_one_one, Units.neg_smul, one_smul] at hg
    refine mem_of_neg_nat_smul _ 3 ?_
    rwa [show (-(3 : F)) • (z₁ ⊗ₜ[F] (1 : F)) =
      -(z₁ ⊗ₜ[F] (1 : F)) + -(z₁ ⊗ₜ[F] (1 : F)) + -(z₁ ⊗ₜ[F] (1 : F)) by
        rw [neg_smul, show (3 : F) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]; abel]
  have hm_z₂ : z₂ ⊗ₜ[F] (1 : F) ∈ jacobiatorSubmodule A := by
    have hg := jacobiatorGen_mem_jacobiatorSubmodule A hz₂ hz₁ hz₁
    rw [show A.f z₁ z₁ = (1 : F) by change (1 : F) * 1 + 0 * 0 = 1; ring,
      show A.f z₁ z₂ = 0 by change (1 : F) * 0 + 0 * 1 = 0; ring,
      show A.f z₂ z₁ = 0 by change (0 : F) * 1 + 1 * 0 = 0; ring, koszulSign_one_one,
      Units.neg_smul, one_smul, TensorProduct.tmul_zero, smul_zero, add_zero, add_zero] at hg
    exact neg_neg (z₂ ⊗ₜ[F] (1 : F)) ▸ Submodule.neg_mem _ hg
  have hm_e₀ : e₀ ⊗ₜ[F] (1 : F) ∈ jacobiatorSubmodule A := by
    have hg := jacobiatorGen_mem_jacobiatorSubmodule A he₀ hz₁ hz₁
    rwa [show A.f z₁ z₁ = (1 : F) by change (1 : F) * 1 + 0 * 0 = 1; ring,
      show A.f z₁ e₀ = 0 by change (1 : F) * 0 + 0 * 0 = 0; ring,
      show A.f e₀ z₁ = 0 by change (0 : F) * 1 + 0 * 0 = 0; ring, koszulSign_zero_left,
      one_smul, TensorProduct.tmul_zero, smul_zero, smul_zero, add_zero, add_zero] at hg
  have hjac_top : jacobiatorSubmodule A = ⊤ := eq_top_iff.mpr fun t _ ↦
    TensorProduct.inductionOn t (fun v c ↦ by
      have hv : v = v.1 • e₀ + v.2.1 • z₁ + v.2.2 • z₂ :=
        Prod.ext (by change v.1 = v.1 * 1 + v.2.1 * 0 + v.2.2 * 0; ring)
          (Prod.ext (by change v.2.1 = v.1 * 0 + v.2.1 * 1 + v.2.2 * 0; ring)
            (by change v.2.2 = v.1 * 0 + v.2.1 * 0 + v.2.2 * 1; ring))
      rw [hv, show c = c • (1 : F) by ring, TensorProduct.tmul_smul]
      refine Submodule.smul_mem _ c ?_
      simp only [TensorProduct.add_tmul, ← TensorProduct.smul_tmul']
      exact add_mem (add_mem (Submodule.smul_mem _ v.1 hm_e₀) (Submodule.smul_mem _ v.2.1 hm_z₁))
        (Submodule.smul_mem _ v.2.2 hm_z₂)) (fun _ _ hx hy ↦ add_mem hx hy)
  have hrad_eq : radicalSubmodule A = A.𝒱 0 := le_antisymm
    (fun u hu ↦ (mem_prodGrading_zero_iff F _ _).mpr
      (Prod.ext (by have h := hu z₁; change u.2.1 * 1 + u.2.2 * 0 = 0 at h; simpa using h)
        (by have h := hu z₂; change u.2.1 * 0 + u.2.2 * 1 = 0 at h; simpa using h)))
    (fun u hu v ↦ by
      have h := (mem_prodGrading_zero_iff F F (F × F)).mp hu
      change u.2.1 * v.2.1 + u.2.2 * v.2.2 = 0; simp [congrArg Prod.fst h, congrArg Prod.snd h])
  refine ⟨A, Module.finrank_self F, by
      change Module.finrank F ↥(Superalgebra.complGrading (⊤ : Submodule F F) ⊥ 0) = 1
      rw [Superalgebra.complGrading_zero, finrank_top, Module.finrank_self],
    ⟨hdec⟩, hjac_top, fun D₁ D₂ hcompl hD₁ _ hrad hnd ↦ ?_⟩
  have hD₂ : D₂ = A.𝒱 0 := (unique_radical_of_compl_nondegenerate hcompl hrad hnd).trans hrad_eq
  refine ⟨by rw [show A.𝒱 0 ⊓ D₁ = ⊥ from eq_bot_iff.mpr fun x ⟨hx0, hx1⟩ ↦
      hcompl.disjoint.le_bot ⟨hx1, hD₂ ▸ hx0⟩, finrank_bot], by
      rw [inf_eq_left.mpr (le_of_compl_graded_zero hcompl hD₁ hD₂.le)]
      change Module.finrank F ↥(Superalgebra.prodGrading F F (F × F) 1) = 2
      rw [finrank_prodGrading_one, Module.finrank_prod, Module.finrank_self],
    fun heq ↦ one_ne_zero (congrArg Prod.fst ((mem_prodGrading_zero_iff F _ _).mp
      (hD₂ ▸ mem_submoduleTensor_rid (heq ▸ hm_z₁))))⟩

/-- **Counterexample to literal Theorem `\label{the3.14}`(3) for `dim D₁ = (1 | 1)`**
(`main.tex:980`): over any field `F` (`char F ≠ 2`), `H_1 × A(1 | 0)` is decomposable of rank
one with `jacobiatorSubmodule A = submoduleTensor ((A.𝒱 1 ⊓ D₁) ⊔ D₂) ⊤`, strictly between
`submoduleTensor D₂ ⊤` and `⊤`, for every complementary graded radical decomposition `(D₁, D₂)`. -/
theorem counterexample_the3_14_one_one (F : Type u) [Field F] [NeZero (2 : F)] :
    ∃ (A : SSKEObj.{u} F),
      Module.finrank F A.W = 1 ∧ Module.finrank F ↥(A.𝒲 1) = 1 ∧
      Nonempty (IsDecomposableSSKE A) ∧ jacobiatorSubmodule A ≠ ⊤ ∧
      (∀ D₁ D₂ : Submodule F A.V,
        IsCompl D₁ D₂ → Superalgebra.IsGradedSubmodule A.𝒱 D₁ →
        Superalgebra.IsGradedSubmodule A.𝒱 D₂ →
        (∀ u ∈ D₂, ∀ v : A.V, A.f u v = 0) →
        (∀ u ∈ D₁, (∀ v ∈ D₁, A.f u v = 0) → u = 0) →
        Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 1 ∧ Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 1 ∧
        jacobiatorSubmodule A = submoduleTensor ((A.𝒱 1 ⊓ D₁) ⊔ D₂) ⊤ ∧
        jacobiatorSubmodule A ≠ submoduleTensor D₂ ⊤) := by
  let A := oneOneObj F
  let x₁ : (F × F) × F := ((1, 0), 0); let a₀ : (F × F) × F := ((0, 1), 0)
  let y₁ : (F × F) × F := ((0, 0), 1)
  let S₁ : Submodule F ((F × F) × F) :=
    LinearMap.ker ((LinearMap.snd F F F).comp (LinearMap.fst F (F × F) F))
  let K : Submodule F ((F × F) × F) :=
    LinearMap.ker ((LinearMap.fst F F F).comp (LinearMap.fst F (F × F) F))
  let S₂ : Submodule F ((F × F) × F) := K ⊓ LinearMap.ker (LinearMap.snd F (F × F) F)
  have hS₁_gr : Superalgebra.IsGradedSubmodule A.𝒱 S₁ := fun i v hv ↦ by
    have hv' : v = (v.1, (0 : F)) + (((0 : F), (0 : F)), v.2) :=
      Prod.ext (Prod.ext (add_zero _).symm (add_zero _).symm) (zero_add _).symm
    have h1 : (v.1, (0 : F)) ∈ A.𝒱 0 := (mem_prodGrading_zero_iff F _ _).mpr rfl
    have h2 : (((0 : F), (0 : F)), v.2) ∈ A.𝒱 1 := (mem_prodGrading_one_iff F _ _).mpr rfl
    rw [hv', map_add]; rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_of_mem_same A.𝒱 h1, proj_of_mem_ne A.𝒱 h2 (by decide), add_zero]; exact hv
    · rw [proj_of_mem_ne A.𝒱 h1 (by decide), proj_of_mem_same A.𝒱 h2, zero_add]; rfl
  have hS₂_gr : Superalgebra.IsGradedSubmodule A.𝒱 S₂ := fun i v hv ↦ by
    have hv0 : v ∈ A.𝒱 0 := (mem_prodGrading_zero_iff F (F × F) F).mpr hv.2
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rwa [proj_of_mem_same A.𝒱 hv0]
    · rw [proj_of_mem_ne A.𝒱 hv0 (by decide)]; exact ⟨rfl, rfl⟩
  have hcompl_S : IsCompl S₁ S₂ :=
    ⟨disjoint_iff_inf_le.mpr fun v ⟨h1, h2⟩ ↦ Prod.ext (Prod.ext h2.1 h1) h2.2,
     codisjoint_iff_le_sup.mpr fun v _ ↦ by
       rw [show v = ((v.1.1, (0 : F)), v.2) + (((0 : F), v.1.2), (0 : F)) from
         Prod.ext (Prod.ext (add_zero _).symm (zero_add _).symm) (add_zero _).symm]
       exact Submodule.add_mem_sup rfl ⟨rfl, rfl⟩⟩
  have hdec : IsDecomposableSSKE A :=
    { V₁ := S₁, V₂ := S₂, isCompl := hcompl_S, isGradedV₁ := hS₁_gr, isGradedV₂ := hS₂_gr
      nontrivialV₁ := ⟨⟨x₁, rfl⟩, 0, fun h ↦ one_ne_zero (congrArg (fun p : ↥S₁ ↦ p.1.1.1) h)⟩
      nontrivialV₂ := ⟨⟨a₀, rfl, rfl⟩, 0, fun h ↦ one_ne_zero (congrArg (fun p : ↥S₂ ↦ p.1.1.2) h)⟩
      orthogonal := fun v₁ _ v₂ hv₂ ↦ by
        have h1 : v₂.1.1 = 0 := hv₂.1; have h2 : v₂.2 = 0 := hv₂.2
        change v₁.1.1 * v₂.2 - v₁.2 * v₂.1.1 = 0; rw [h1, h2]; ring }
  have hrad_eq : radicalSubmodule A = S₂ := le_antisymm
    (fun u hu ↦ ⟨by
        change u.1.1 = 0; have h := hu y₁
        change u.1.1 * 1 - u.2 * 0 = 0 at h; simpa using h,
      by change u.2 = 0; have h := hu x₁
         change u.1.1 * 0 - u.2 * 1 = 0 at h; simpa using h⟩)
    (fun u hu v ↦ by
      have h1 : u.1.1 = 0 := hu.1; have h2 : u.2 = 0 := hu.2
      change u.1.1 * v.2 - u.2 * v.1.1 = 0; rw [h1, h2]; ring)
  have hW1 : Module.finrank F ↥(A.𝒲 1) = 1 := by
    change Module.finrank F ↥(Superalgebra.complGrading (⊥ : Submodule F F) ⊤ 1) = 1
    rw [Superalgebra.complGrading_one, finrank_top, Module.finrank_self]
  have hD : ∀ D₁ D₂ : Submodule F A.V,
      IsCompl D₁ D₂ → Superalgebra.IsGradedSubmodule A.𝒱 D₁ →
      Superalgebra.IsGradedSubmodule A.𝒱 D₂ → (∀ u ∈ D₂, ∀ v : A.V, A.f u v = 0) →
      (∀ u ∈ D₁, (∀ v ∈ D₁, A.f u v = 0) → u = 0) →
      Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 1 ∧ Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 1 ∧
      (A.𝒱 1 ⊓ D₁) ⊔ D₂ = K ∧ jacobiatorSubmodule A = submoduleTensor ((A.𝒱 1 ⊓ D₁) ⊔ D₂) ⊤ ∧
      jacobiatorSubmodule A ≠ submoduleTensor D₂ ⊤ := by
    intro D₁ D₂ hcompl hD₁ hD₂ hrad hnd
    have hD₂_eq : D₂ = S₂ := (unique_radical_of_compl_nondegenerate hcompl hrad hnd).trans hrad_eq
    have hV1_eq : A.𝒱 1 ⊓ D₁ = A.𝒱 1 := inf_eq_left.mpr (le_of_compl_graded_zero hcompl hD₁
      fun v hv ↦ (mem_prodGrading_zero_iff F (F × F) F).mpr (hD₂_eq ▸ hv).2)
    have hdim1 : Module.finrank F ↥(A.𝒱 1 ⊓ D₁) = 1 := by
      rw [hV1_eq]; change Module.finrank F ↥(Superalgebra.prodGrading F (F × F) F 1) = 1
      rw [finrank_prodGrading_one, Module.finrank_self]
    have hdim0 : Module.finrank F ↥(A.𝒱 0 ⊓ D₁) = 1 := by
      have hD₂_fin : Module.finrank F ↥D₂ = 1 := by
        rw [hD₂_eq, ← Module.finrank_self F]
        exact LinearEquiv.finrank_eq
          { toFun := fun x ↦ x.1.1.2, invFun := fun r ↦ ⟨((0, r), 0), rfl, rfl⟩
            left_inv := fun x ↦ Subtype.ext (Prod.ext (Prod.ext x.2.1.symm rfl) x.2.2.symm)
            right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have htot := Submodule.finrank_sup_add_finrank_inf_eq D₁ D₂
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at htot
      have hVfin : Module.finrank F A.V = 3 := by
        rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
      have := finrank_inf_zero_add_finrank_inf_one A.𝒱 hD₁; omega
    have hK_eq : (A.𝒱 1 ⊓ D₁) ⊔ D₂ = K := by
      rw [hV1_eq, hD₂_eq]
      refine le_antisymm
        (sup_le (fun v hv ↦ congrArg Prod.fst ((mem_prodGrading_one_iff F _ _).mp hv))
          (fun v hv ↦ hv.1)) (fun v hv ↦ ?_)
      have hv1 : v.1.1 = 0 := hv
      rw [show v = ((0, 0), v.2) + ((0, v.1.2), 0) from
        Prod.ext (Prod.ext (hv1.trans (add_zero 0).symm) (zero_add _).symm) (add_zero _).symm]
      exact Submodule.add_mem_sup ((mem_prodGrading_one_iff F _ _).mpr rfl) ⟨rfl, rfl⟩
    have hnD₁ : Nontrivial D₁ := Module.nontrivial_of_finrank_pos (R := F)
      (by have := finrank_inf_zero_add_finrank_inf_one A.𝒱 hD₁; omega)
    have hspan := span_compl_radical A hcompl hrad
    have hjac := jacobiatorSubmodule_eq_restricted_sup_radical A hcompl hD₁ hD₂ hnD₁ hrad hspan
    have hjac_eq : jacobiatorSubmodule A = submoduleTensor ((A.𝒱 1 ⊓ D₁) ⊔ D₂) ⊤ := by
      rw [hjac, (restrictedJacobiator_odd_case A (Module.finrank_self F) hW1 D₁ hD₁ hnD₁ hnd
        hspan).2.1 ⟨hdim0, hdim1⟩, ← submoduleTensor_sup_left]
    refine ⟨hdim0, hdim1, hK_eq, hjac_eq, fun heq ↦ one_ne_zero (hD₂_eq ▸ mem_submoduleTensor_rid
      (heq ▸ hjac_eq.symm ▸ hK_eq.symm ▸ tmul_mem_submoduleTensor (S := K)
        (show y₁ ∈ K from rfl) (trivial : (1 : F) ∈ (⊤ : Submodule F F)))).2⟩
  have hS := hD S₁ S₂ hcompl_S hS₁_gr hS₂_gr
    (fun u hu v ↦ by
      have h1 : u.1.1 = 0 := hu.1; have h2 : u.2 = 0 := hu.2
      change u.1.1 * v.2 - u.2 * v.1.1 = 0; rw [h1, h2]; ring)
    (fun u hu h0 ↦ Prod.ext (Prod.ext
      (by have h := h0 y₁ rfl; change u.1.1 * 1 - u.2 * 0 = 0 at h; simpa using h) hu)
      (by have h := h0 x₁ rfl; change u.1.1 * 0 - u.2 * 1 = 0 at h; simpa using h))
  refine ⟨A, Module.finrank_self F, hW1, ⟨hdec⟩, fun htop ↦ one_ne_zero (show x₁ ∈ K from
    mem_submoduleTensor_rid (by rw [← hS.2.2.1, ← hS.2.2.2.1, htop]; trivial)),
    fun D₁ D₂ hc h1 h2 hr hn ↦ ?_⟩
  obtain ⟨hd0, hd1, _, hj, hne⟩ := hD D₁ D₂ hc h1 h2 hr hn
  exact ⟨hd0, hd1, hj, hne⟩

end Counterexamples

end Papers.arxiv_2303_15088
