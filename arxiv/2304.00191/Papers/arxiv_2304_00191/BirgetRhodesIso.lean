module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley G. Lautenschlaeger, Thaísa
   Tamusiunas, "Partial groupoid representations and a relation with the Birget-Rhodes
   expansion", arXiv:2304.00191, https://arxiv.org/abs/2304.00191. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00191.PartialGroupoidAlgebra
public import PaperLib.CategoryTheory.Groupoid.BirgetRhodes
public import PaperLib.CategoryTheory.Groupoid.GroupoidAlgebra
public import Mathlib.Data.Finset.NoncommProd

/-!
# Fiber Projectors `P_S` for Partial Groupoid Representations

This module formalizes the family of orthogonal fiber projectors `P_S` attached to a partial
groupoid representation `π` (`arXiv:2304.00191`, Section 3, Equations (2) and (3)),
establishing their idempotence, pairwise orthogonality, completeness `∑_{S ⊆ X_e} P_S = π(e)`,
and conjugation intertwining `π(g) P_S = P_{g S} π(g)`.

## Main declarations

* `Papers.arxiv_2304_00191.fiberProjector`: the commuting family of orthogonal idempotents
  `P_S = ∏ h ∈ S, ε(h) * ∏ h ∈ X_e \ S, (π(e) - ε(h))` for `e ∈ 𝒢₀` and `S ⊆ X_e`.
* `Papers.arxiv_2304_00191.fiberProjector_def`: definitional expansion of `fiberProjector`.
* `Papers.arxiv_2304_00191.fiberProjector_eq_zero_of_notMem`: vanishing of `P_S` when `e ∉ S`.
* `Papers.arxiv_2304_00191.fiberProjector_mul_of_ne`,
  `Papers.arxiv_2304_00191.fiberProjector_mul_self`: orthogonality and idempotence of `P_S`.
* `Papers.arxiv_2304_00191.sum_fiberProjector`: combinatorial resolution `∑_{S ⊆ X_e} P_S = π(e)`.
* `Papers.arxiv_2304_00191.mul_fiberProjector`: conjugation intertwining `π(g) P_S = P_{g S} π(g)`
  for `S ⊆ Y_g`.

## Source correspondence

* Fiber projectors `P_S` (Equation (2), `main.tex:216-221`): `fiberProjector`,
  `fiberProjector_def`.
* Projector identities (Equation (3), `main.tex:223-229`): `fiberProjector_eq_zero_of_notMem`,
  `fiberProjector_mul_eq_zero`, `fiberProjector_mul_of_ne`, `fiberProjector_mul_self`,
  `sum_fiberProjector`, `mul_fiberProjector`.
-/

public section

namespace Papers.arxiv_2304_00191

open CategoryTheory PartialGroupoid

universe u v w

section FiberProjectors

variable {G : Type u} {𝒢 : PartialGroupoid G} [Fintype G] [Fintype 𝒢.identities]
variable {A : Type w} [Ring A] {π : G → A}

lemma pairwise_commute_partialIdem (hπ : IsPartialRep 𝒢 π) (e : G) :
    ((ranFiber 𝒢 e : Finset G) : Set G).Pairwise (Function.onFun Commute (partialIdem 𝒢 π)) := by
  intro x hx y hy _
  have hrx : 𝒢.ran x = 𝒢.ran e := (mem_ranFiber_iff 𝒢).mp hx
  have hry : 𝒢.ran y = 𝒢.ran e := (mem_ranFiber_iff 𝒢).mp hy
  exact hπ.partialIdem_comm_of_ran_eq (hrx.trans hry.symm)

lemma pairwise_commute_sub_partialIdem (hπ : IsPartialRep 𝒢 π) {e : G}
    (he : 𝒢.IsIdentity e) :
    ((ranFiber 𝒢 e : Finset G) : Set G).Pairwise
      (Function.onFun Commute fun h ↦ π e - partialIdem 𝒢 π h) := by
  intro x hx y hy hxy
  have hrx : 𝒢.ran x = e := ((mem_ranFiber_iff 𝒢).mp hx).trans (𝒢.ran_eq_of_isIdentity he)
  have hry : 𝒢.ran y = e := ((mem_ranFiber_iff 𝒢).mp hy).trans (𝒢.ran_eq_of_isIdentity he)
  have hcomm_xy := pairwise_commute_partialIdem hπ e hx hy hxy
  have hcomm_ex : π e * partialIdem 𝒢 π x = partialIdem 𝒢 π x * π e := by
    rw [← hrx, hπ.ran_mul_partialIdem x, hπ.partialIdem_mul_ran x]
  have hcomm_ey : π e * partialIdem 𝒢 π y = partialIdem 𝒢 π y * π e := by
    rw [← hry, hπ.ran_mul_partialIdem y, hπ.partialIdem_mul_ran y]
  change (π e - partialIdem 𝒢 π x) * (π e - partialIdem 𝒢 π y) =
    (π e - partialIdem 𝒢 π y) * (π e - partialIdem 𝒢 π x)
  calc (π e - partialIdem 𝒢 π x) * (π e - partialIdem 𝒢 π y)
      = π e * π e - π e * partialIdem 𝒢 π y -
          (partialIdem 𝒢 π x * π e - partialIdem 𝒢 π x * partialIdem 𝒢 π y) := by
        rw [sub_mul, mul_sub, mul_sub]
    _ = π e * π e - partialIdem 𝒢 π y * π e -
          (π e * partialIdem 𝒢 π x - partialIdem 𝒢 π y * partialIdem 𝒢 π x) := by
        rw [← hcomm_ey, hcomm_ex, hcomm_xy.eq]
    _ = (π e - partialIdem 𝒢 π y) * (π e - partialIdem 𝒢 π x) := by
        rw [sub_mul, mul_sub, mul_sub, sub_sub_sub_comm]

variable (𝒢) [DecidableEq G]

/-- The fiber projector `P_S = (∏ h ∈ S, ε(h)) * (∏ h ∈ X_e \ S, (π(e) - ε(h)))` for `e ∈ 𝒢₀` and
`S ⊆ X_e`. -/
noncomputable def fiberProjector
    (π : G → A) (hπ : IsPartialRep 𝒢 π) {e : G} (he : 𝒢.IsIdentity e)
    (S : Finset G) (hS : S ⊆ ranFiber 𝒢 e) : A :=
  (S.noncommProd (partialIdem 𝒢 π) ((pairwise_commute_partialIdem hπ e).mono hS)) *
    ((ranFiber 𝒢 e \ S).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h)
      ((pairwise_commute_sub_partialIdem hπ he).mono Finset.sdiff_subset))

lemma fiberProjector_def
    (π : G → A) (hπ : IsPartialRep 𝒢 π) {e : G} (he : 𝒢.IsIdentity e)
    (S : Finset G) (hS : S ⊆ ranFiber 𝒢 e) :
    fiberProjector 𝒢 π hπ he S hS =
      (S.noncommProd (partialIdem 𝒢 π) ((pairwise_commute_partialIdem hπ e).mono hS)) *
        ((ranFiber 𝒢 e \ S).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h)
          ((pairwise_commute_sub_partialIdem hπ he).mono Finset.sdiff_subset)) := by
  rw [fiberProjector]

private lemma commute_partialIdem_fiberProjector (hπ : IsPartialRep 𝒢 π) {e k : G}
    (he : 𝒢.IsIdentity e) (hk : k ∈ ranFiber 𝒢 e) (S : Finset G) (hS : S ⊆ ranFiber 𝒢 e) :
    Commute (partialIdem 𝒢 π k) (fiberProjector 𝒢 π hπ he S hS) := by
  dsimp [fiberProjector]
  show Commute (partialIdem 𝒢 π k) (_ * _)
  refine Commute.mul_right ?_ ?_
  · refine Finset.noncommProd_commute S (partialIdem 𝒢 π) _ (partialIdem 𝒢 π k) fun h hh ↦ ?_
    by_cases hkh : k = h
    · subst hkh; rfl
    · exact pairwise_commute_partialIdem hπ e hk (hS hh) hkh
  · refine Finset.noncommProd_commute (ranFiber 𝒢 e \ S) (fun h ↦ π e - partialIdem 𝒢 π h)
      _ (partialIdem 𝒢 π k) fun h hh ↦ ?_
    have hhr : h ∈ ranFiber 𝒢 e := (Finset.mem_sdiff.mp hh).1
    have hkr : 𝒢.ran k = e := ((mem_ranFiber_iff 𝒢).mp hk).trans (𝒢.ran_eq_of_isIdentity he)
    have hcomm_ke : partialIdem 𝒢 π k * π e = π e * partialIdem 𝒢 π k := by
      rw [← hkr, hπ.partialIdem_mul_ran k, hπ.ran_mul_partialIdem k]
    have hcomm_kh : partialIdem 𝒢 π k * partialIdem 𝒢 π h =
        partialIdem 𝒢 π h * partialIdem 𝒢 π k := by
      by_cases hkh : k = h
      · subst hkh; rfl
      · exact pairwise_commute_partialIdem hπ e hk hhr hkh
    change partialIdem 𝒢 π k * (π e - partialIdem 𝒢 π h) =
      (π e - partialIdem 𝒢 π h) * partialIdem 𝒢 π k
    rw [mul_sub, sub_mul, hcomm_ke, hcomm_kh]

private lemma commute_sub_partialIdem_fiberProjector (hπ : IsPartialRep 𝒢 π) {e k : G}
    (he : 𝒢.IsIdentity e) (hk : k ∈ ranFiber 𝒢 e) (S : Finset G) (hS : S ⊆ ranFiber 𝒢 e) :
    Commute (π e - partialIdem 𝒢 π k) (fiberProjector 𝒢 π hπ he S hS) := by
  dsimp [fiberProjector]
  show Commute (π e - partialIdem 𝒢 π k) (_ * _)
  refine Commute.mul_right ?_ ?_
  · refine Finset.noncommProd_commute S (partialIdem 𝒢 π) _ (π e - partialIdem 𝒢 π k)
      fun h hh ↦ ?_
    have hhr : h ∈ ranFiber 𝒢 e := hS hh
    have hhr_eq : 𝒢.ran h = e := ((mem_ranFiber_iff 𝒢).mp hhr).trans (𝒢.ran_eq_of_isIdentity he)
    have hcomm_eh : π e * partialIdem 𝒢 π h = partialIdem 𝒢 π h * π e := by
      rw [← hhr_eq, hπ.ran_mul_partialIdem h, hπ.partialIdem_mul_ran h]
    have hcomm_kh : partialIdem 𝒢 π k * partialIdem 𝒢 π h =
        partialIdem 𝒢 π h * partialIdem 𝒢 π k := by
      by_cases hkh : k = h
      · subst hkh; rfl
      · exact pairwise_commute_partialIdem hπ e hk hhr hkh
    change (π e - partialIdem 𝒢 π k) * partialIdem 𝒢 π h =
      partialIdem 𝒢 π h * (π e - partialIdem 𝒢 π k)
    rw [sub_mul, mul_sub, hcomm_eh, hcomm_kh]
  · refine Finset.noncommProd_commute (ranFiber 𝒢 e \ S) (fun h ↦ π e - partialIdem 𝒢 π h)
      _ (π e - partialIdem 𝒢 π k) fun h hh ↦ ?_
    by_cases hkh : k = h
    · subst hkh; rfl
    · exact pairwise_commute_sub_partialIdem hπ he hk (Finset.mem_sdiff.mp hh).1 hkh

/-- If `e ∉ S`, then `P_S = 0`. -/
lemma fiberProjector_eq_zero_of_notMem (hπ : IsPartialRep 𝒢 π) {e : G} (he : 𝒢.IsIdentity e)
    {S : Finset G} (hS : S ⊆ ranFiber 𝒢 e) (heS : e ∉ S) :
    fiberProjector 𝒢 π hπ he S hS = 0 := by
  have he_mem : e ∈ ranFiber 𝒢 e := (mem_ranFiber_iff 𝒢).mpr rfl
  have hem : e ∈ ranFiber 𝒢 e \ S := Finset.mem_sdiff.mpr ⟨he_mem, heS⟩
  dsimp [fiberProjector]
  rw [← Finset.mul_noncommProd_erase (ranFiber 𝒢 e \ S) hem _ _]
  have hz : π e - partialIdem 𝒢 π e = 0 := by
    rw [hπ.partialIdem_of_isIdentity he, sub_self]
  rw [hz, zero_mul, mul_zero]

/-- If `ℓ ∈ X_e \ S`, then `P_S π(ℓ) = 0`. -/
lemma fiberProjector_mul_eq_zero (hπ : IsPartialRep 𝒢 π) {e ℓ : G} (he : 𝒢.IsIdentity e)
    {S : Finset G} (hS : S ⊆ ranFiber 𝒢 e) (hℓ : ℓ ∈ ranFiber 𝒢 e \ S) :
    fiberProjector 𝒢 π hπ he S hS * π ℓ = 0 := by
  dsimp [fiberProjector]
  rw [← Finset.noncommProd_erase_mul (ranFiber 𝒢 e \ S) hℓ _ _]
  have hrℓ : 𝒢.ran ℓ = e :=
    ((mem_ranFiber_iff 𝒢).mp (Finset.mem_sdiff.mp hℓ).1).trans (𝒢.ran_eq_of_isIdentity he)
  have hzero : (π e - partialIdem 𝒢 π ℓ) * π ℓ = 0 := by
    rw [sub_mul, ← hrℓ, hπ.ran_mul ℓ, partialIdem_def, hπ.mul_inv_mul ℓ, sub_self]
  rw [_root_.mul_assoc, _root_.mul_assoc, hzero, mul_zero, mul_zero]

/-- Distinct fiber projectors on `X_e` are orthogonal: if `S₁ ≠ S₂`, then `P_{S₁} P_{S₂} = 0`. -/
lemma fiberProjector_mul_of_ne (hπ : IsPartialRep 𝒢 π) {e : G} (he : 𝒢.IsIdentity e)
    {S₁ S₂ : Finset G} (hS₁ : S₁ ⊆ ranFiber 𝒢 e) (hS₂ : S₂ ⊆ ranFiber 𝒢 e) (hne : S₁ ≠ S₂) :
    fiberProjector 𝒢 π hπ he S₁ hS₁ * fiberProjector 𝒢 π hπ he S₂ hS₂ = 0 := by
  classical
  by_cases hsub : S₁ ⊆ S₂
  · obtain ⟨k, hk₂, hk₁⟩ : ∃ k ∈ S₂, k ∉ S₁ := by
      by_contra hall
      push Not at hall
      exact hne (Finset.Subset.antisymm hsub hall)
    have hkr : k ∈ ranFiber 𝒢 e := hS₂ hk₂
    have hk_sdiff : k ∈ ranFiber 𝒢 e \ S₁ := Finset.mem_sdiff.mpr ⟨hkr, hk₁⟩
    have h1 : fiberProjector 𝒢 π hπ he S₁ hS₁ =
        ((S₁.noncommProd (partialIdem 𝒢 π) ((pairwise_commute_partialIdem hπ e).mono hS₁)) *
          ((ranFiber 𝒢 e \ S₁).erase k).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h)
            ((pairwise_commute_sub_partialIdem hπ he).mono
              ((Finset.erase_subset _ _).trans Finset.sdiff_subset))) *
          (π e - partialIdem 𝒢 π k) := by
      dsimp [fiberProjector]
      rw [← Finset.noncommProd_erase_mul (ranFiber 𝒢 e \ S₁) hk_sdiff _ _, _root_.mul_assoc]
    have h2 : fiberProjector 𝒢 π hπ he S₂ hS₂ =
        partialIdem 𝒢 π k *
          (((S₂.erase k).noncommProd (partialIdem 𝒢 π)
              ((pairwise_commute_partialIdem hπ e).mono ((Finset.erase_subset _ _).trans hS₂))) *
            ((ranFiber 𝒢 e \ S₂).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h)
              ((pairwise_commute_sub_partialIdem hπ he).mono Finset.sdiff_subset))) := by
      dsimp [fiberProjector]
      rw [← Finset.mul_noncommProd_erase S₂ hk₂ _ _, _root_.mul_assoc]
    have hmid : (π e - partialIdem 𝒢 π k) * partialIdem 𝒢 π k = 0 := by
      have hk_eq : 𝒢.ran k = e :=
        ((mem_ranFiber_iff 𝒢).mp hkr).trans (𝒢.ran_eq_of_isIdentity he)
      rw [sub_mul, ← hk_eq, hπ.ran_mul_partialIdem k,
        hπ.partialIdem_isIdempotentElem k, sub_self]
    rw [h1, h2, _root_.mul_assoc, ← _root_.mul_assoc (π e - partialIdem 𝒢 π k),
      hmid, zero_mul, mul_zero]
  · obtain ⟨k, hk₁, hk₂⟩ := Finset.not_subset.mp hsub
    have hkr : k ∈ ranFiber 𝒢 e := hS₁ hk₁
    have hk_sdiff : k ∈ ranFiber 𝒢 e \ S₂ := Finset.mem_sdiff.mpr ⟨hkr, hk₂⟩
    have h1 : fiberProjector 𝒢 π hπ he S₁ hS₁ =
        (((S₁.erase k).noncommProd (partialIdem 𝒢 π)
            ((pairwise_commute_partialIdem hπ e).mono ((Finset.erase_subset _ _).trans hS₁))) *
          ((ranFiber 𝒢 e \ S₁).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h)
            ((pairwise_commute_sub_partialIdem hπ he).mono Finset.sdiff_subset))) *
          partialIdem 𝒢 π k := by
      dsimp [fiberProjector]
      rw [← Finset.noncommProd_erase_mul S₁ hk₁ _ _]
      have hcomm : Commute (partialIdem 𝒢 π k)
          ((ranFiber 𝒢 e \ S₁).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h)
            ((pairwise_commute_sub_partialIdem hπ he).mono Finset.sdiff_subset)) := by
        apply Finset.noncommProd_commute
        intro h hh
        have hhr : h ∈ ranFiber 𝒢 e := (Finset.mem_sdiff.mp hh).1
        have hkr_eq : 𝒢.ran k = e :=
          ((mem_ranFiber_iff 𝒢).mp hkr).trans (𝒢.ran_eq_of_isIdentity he)
        have hcomm_ke : partialIdem 𝒢 π k * π e = π e * partialIdem 𝒢 π k := by
          rw [← hkr_eq, hπ.partialIdem_mul_ran k, hπ.ran_mul_partialIdem k]
        have hcomm_kh : partialIdem 𝒢 π k * partialIdem 𝒢 π h =
            partialIdem 𝒢 π h * partialIdem 𝒢 π k := by
          by_cases hkh : k = h
          · subst hkh; rfl
          · exact pairwise_commute_partialIdem hπ e hkr hhr hkh
        change partialIdem 𝒢 π k * (π e - partialIdem 𝒢 π h) =
          (π e - partialIdem 𝒢 π h) * partialIdem 𝒢 π k
        rw [mul_sub, sub_mul, hcomm_ke, hcomm_kh]
      rw [_root_.mul_assoc, hcomm.eq, ← _root_.mul_assoc]
    have h2 : fiberProjector 𝒢 π hπ he S₂ hS₂ =
        (π e - partialIdem 𝒢 π k) *
          ((S₂.noncommProd (partialIdem 𝒢 π) ((pairwise_commute_partialIdem hπ e).mono hS₂)) *
            (((ranFiber 𝒢 e \ S₂).erase k).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h)
              ((pairwise_commute_sub_partialIdem hπ he).mono
                ((Finset.erase_subset _ _).trans Finset.sdiff_subset)))) := by
      dsimp [fiberProjector]
      rw [← Finset.mul_noncommProd_erase (ranFiber 𝒢 e \ S₂) hk_sdiff _ _]
      have hcomm : Commute (π e - partialIdem 𝒢 π k)
          (S₂.noncommProd (partialIdem 𝒢 π) ((pairwise_commute_partialIdem hπ e).mono hS₂)) := by
        apply Finset.noncommProd_commute
        intro h hh
        have hhr : h ∈ ranFiber 𝒢 e := hS₂ hh
        have hhr_eq : 𝒢.ran h = e :=
          ((mem_ranFiber_iff 𝒢).mp hhr).trans (𝒢.ran_eq_of_isIdentity he)
        have hcomm_eh : π e * partialIdem 𝒢 π h = partialIdem 𝒢 π h * π e := by
          rw [← hhr_eq, hπ.ran_mul_partialIdem h, hπ.partialIdem_mul_ran h]
        have hcomm_kh : partialIdem 𝒢 π k * partialIdem 𝒢 π h =
            partialIdem 𝒢 π h * partialIdem 𝒢 π k := by
          by_cases hkh : k = h
          · subst hkh; rfl
          · exact pairwise_commute_partialIdem hπ e hkr hhr hkh
        change (π e - partialIdem 𝒢 π k) * partialIdem 𝒢 π h =
          partialIdem 𝒢 π h * (π e - partialIdem 𝒢 π k)
        rw [sub_mul, mul_sub, hcomm_eh, hcomm_kh]
      rw [← _root_.mul_assoc, hcomm.symm.eq, _root_.mul_assoc]
    have hmid : partialIdem 𝒢 π k * (π e - partialIdem 𝒢 π k) = 0 := by
      have hk_eq : 𝒢.ran k = e :=
        ((mem_ranFiber_iff 𝒢).mp hkr).trans (𝒢.ran_eq_of_isIdentity he)
      rw [mul_sub, ← hk_eq, hπ.partialIdem_mul_ran k,
        hπ.partialIdem_isIdempotentElem k, sub_self]
    rw [h1, h2, _root_.mul_assoc, ← _root_.mul_assoc (partialIdem 𝒢 π k),
      hmid, zero_mul, mul_zero]

private lemma noncommProd_idem {α β : Type*} [Monoid β] (s : Finset α) (f : α → β)
    (comm : (s : Set α).Pairwise (Function.onFun Commute f))
    (hidem : ∀ k ∈ s, f k * f k = f k) :
    s.noncommProd f comm * s.noncommProd f comm = s.noncommProd f comm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have cs : (s : Set α).Pairwise (Function.onFun Commute f) :=
      comm.mono (Finset.subset_insert a s)
    have hcomm : Commute (f a) (s.noncommProd f cs) :=
      Finset.noncommProd_commute s f cs (f a) fun k hk ↦
        comm (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hk)
          (ne_of_mem_of_not_mem hk ha).symm
    calc (f a * s.noncommProd f cs) * (f a * s.noncommProd f cs)
        = f a * (s.noncommProd f cs * f a) * s.noncommProd f cs := by simp only [_root_.mul_assoc]
      _ = (f a * f a) * (s.noncommProd f cs * s.noncommProd f cs) := by
        rw [hcomm.symm.eq]; simp only [_root_.mul_assoc]
      _ = f a * s.noncommProd f cs := by
        rw [hidem a (Finset.mem_insert_self a s), ih cs
          (fun k hk ↦ hidem k (Finset.mem_insert_of_mem hk))]

/-- Each fiber projector `P_S` is idempotent: `P_S * P_S = P_S`. -/
lemma fiberProjector_mul_self (hπ : IsPartialRep 𝒢 π) {e : G} (he : 𝒢.IsIdentity e)
    (S : Finset G) (hS : S ⊆ ranFiber 𝒢 e) :
    fiberProjector 𝒢 π hπ he S hS * fiberProjector 𝒢 π hπ he S hS =
      fiberProjector 𝒢 π hπ he S hS := by
  have hcomm_prod :
      Commute
        ((ranFiber 𝒢 e \ S).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h)
          ((pairwise_commute_sub_partialIdem hπ he).mono Finset.sdiff_subset))
        (S.noncommProd (partialIdem 𝒢 π) ((pairwise_commute_partialIdem hπ e).mono hS)) := by
    refine (Finset.noncommProd_commute (ranFiber 𝒢 e \ S) (fun h ↦ π e - partialIdem 𝒢 π h)
      _ (S.noncommProd (partialIdem 𝒢 π) ((pairwise_commute_partialIdem hπ e).mono hS))
      fun h hh ↦ ?_).symm
    refine (Finset.noncommProd_commute S (partialIdem 𝒢 π) _ (π e - partialIdem 𝒢 π h)
      fun k hk ↦ ?_).symm
    have hhr : h ∈ ranFiber 𝒢 e := (Finset.mem_sdiff.mp hh).1
    have hkr : k ∈ ranFiber 𝒢 e := hS hk
    have hkr_eq : 𝒢.ran k = e :=
      ((mem_ranFiber_iff 𝒢).mp hkr).trans (𝒢.ran_eq_of_isIdentity he)
    have hcomm_ek : π e * partialIdem 𝒢 π k = partialIdem 𝒢 π k * π e := by
      rw [← hkr_eq, hπ.ran_mul_partialIdem k, hπ.partialIdem_mul_ran k]
    have hcomm_hk : partialIdem 𝒢 π h * partialIdem 𝒢 π k =
        partialIdem 𝒢 π k * partialIdem 𝒢 π h := by
      by_cases hhk : h = k
      · subst hhk; rfl
      · exact pairwise_commute_partialIdem hπ e hhr hkr hhk
    change (π e - partialIdem 𝒢 π h) * partialIdem 𝒢 π k =
      partialIdem 𝒢 π k * (π e - partialIdem 𝒢 π h)
    rw [sub_mul, mul_sub, hcomm_ek, hcomm_hk]
  have hidem1 := noncommProd_idem S (partialIdem 𝒢 π)
    ((pairwise_commute_partialIdem hπ e).mono hS)
    (fun k _ ↦ hπ.partialIdem_isIdempotentElem k)
  have hidem2 := noncommProd_idem (ranFiber 𝒢 e \ S) (fun h ↦ π e - partialIdem 𝒢 π h)
    ((pairwise_commute_sub_partialIdem hπ he).mono Finset.sdiff_subset)
    (fun k hk ↦ by
      have hkr : 𝒢.ran k = e :=
        ((mem_ranFiber_iff 𝒢).mp (Finset.mem_sdiff.mp hk).1).trans (𝒢.ran_eq_of_isIdentity he)
      calc (π e - partialIdem 𝒢 π k) * (π e - partialIdem 𝒢 π k)
          = π e * π e - π e * partialIdem 𝒢 π k -
              (partialIdem 𝒢 π k * π e - partialIdem 𝒢 π k * partialIdem 𝒢 π k) := by
            rw [sub_mul, mul_sub, mul_sub]
        _ = π e - partialIdem 𝒢 π k - (partialIdem 𝒢 π k - partialIdem 𝒢 π k) := by
            rw [hπ.isIdempotentElem_of_isIdentity he, ← hkr, hπ.ran_mul_partialIdem k,
              hπ.partialIdem_mul_ran k, hπ.partialIdem_isIdempotentElem k]
        _ = π e - partialIdem 𝒢 π k := by abel)
  dsimp [fiberProjector]
  let p1 := S.noncommProd (partialIdem 𝒢 π) ((pairwise_commute_partialIdem hπ e).mono hS)
  let p2 := (ranFiber 𝒢 e \ S).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h)
    ((pairwise_commute_sub_partialIdem hπ he).mono Finset.sdiff_subset)
  change (p1 * p2) * (p1 * p2) = p1 * p2
  calc (p1 * p2) * (p1 * p2)
      = p1 * (p2 * p1) * p2 := by simp only [_root_.mul_assoc]
    _ = (p1 * p1) * (p2 * p2) := by
        rw [hcomm_prod.eq]
        simp only [_root_.mul_assoc]
        rfl
    _ = p1 * p2 := by rw [hidem1, hidem2]

/-- Boolean resolution of `π(e)`: `∑ S ∈ (ranFiber 𝒢 e).powerset, P_S = π(e)`. -/
theorem sum_fiberProjector (hπ : IsPartialRep 𝒢 π) {e : G} (he : 𝒢.IsIdentity e) :
    ∑ S ∈ (ranFiber 𝒢 e).powerset.attach,
      fiberProjector 𝒢 π hπ he S.1 (Finset.mem_powerset.mp S.2) = π e := by
  let term : Finset G → Finset G → A := fun T S ↦
    if h : S ⊆ ranFiber 𝒢 e ∧ T ⊆ ranFiber 𝒢 e then
      (S.noncommProd (partialIdem 𝒢 π)
          ((pairwise_commute_partialIdem hπ e).mono (Finset.coe_subset.mpr h.1))) *
        ((T \ S).noncommProd (fun h' ↦ π e - partialIdem 𝒢 π h')
          ((pairwise_commute_sub_partialIdem hπ he).mono
            (Finset.coe_subset.mpr (Finset.sdiff_subset.trans h.2))))
    else 0
  have hterm_eq : ∀ {T S : Finset G} (hST : S ⊆ ranFiber 𝒢 e) (hT : T ⊆ ranFiber 𝒢 e),
      term T S =
        (S.noncommProd (partialIdem 𝒢 π)
            ((pairwise_commute_partialIdem hπ e).mono (Finset.coe_subset.mpr hST))) *
          ((T \ S).noncommProd (fun h' ↦ π e - partialIdem 𝒢 π h')
            ((pairwise_commute_sub_partialIdem hπ he).mono
              (Finset.coe_subset.mpr (Finset.sdiff_subset.trans hT)))) := by
    intro T S hST hT
    simp [term, hST, hT]
  have hgen : ∀ T : Finset G, (hT : T ⊆ ranFiber 𝒢 e) →
      ∑ S ∈ T.powerset, term T S = π e ^ T.card := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.powerset_empty, Finset.sum_singleton, hterm_eq (Finset.empty_subset _) hT]
      simp only [Finset.card_empty, pow_zero, Finset.empty_sdiff, Finset.noncommProd_empty,
        one_mul]
      exact Finset.noncommProd_empty _ _
    | @insert a T ha ih =>
      have ha_ran : a ∈ ranFiber 𝒢 e := hT (Finset.mem_insert_self a T)
      have hT_sub : T ⊆ ranFiber 𝒢 e := fun x hx ↦ hT (Finset.mem_insert_of_mem hx)
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (by
          intro S₁ hS₁ S₂ hS₂ heq
          have ha₁ : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
          simpa [ha₁, ha₂] using congrArg (fun U : Finset G ↦ U.erase a) heq)]
        rw [← Finset.sum_add_distrib]
        have hstep : ∀ S ∈ T.powerset,
            term (insert a T) S + term (insert a T) (insert a S) = π e * term T S := by
          intro S hS
          have hST : S ⊆ T := Finset.mem_powerset.mp hS
          have hS_ran : S ⊆ ranFiber 𝒢 e := hST.trans hT_sub
          have haS_ran : insert a S ⊆ ranFiber 𝒢 e := Finset.insert_subset ha_ran hS_ran
          rw [hterm_eq hS_ran hT, hterm_eq haS_ran hT, hterm_eq hS_ran hT_sub]
          have haS : a ∉ S := fun h ↦ ha (hST h)
          have haTS : a ∉ T \ S := fun h ↦ ha (Finset.mem_sdiff.mp h).1
          have hdiff1 : insert a T \ S = insert a (T \ S) := Finset.insert_sdiff_of_notMem T haS
          have hdiff2 : insert a T \ insert a S = T \ S := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxT, hnx⟩
              · exact False.elim (hnx (Or.inl rfl))
              · exact ⟨hxT, fun hxS ↦ hnx (Or.inr hxS)⟩
            · rintro ⟨hxT, hxS⟩
              exact ⟨Or.inr hxT, fun h ↦ h.elim (fun hxa ↦ ha (hxa ▸ hxT)) hxS⟩
          have hcomm_sub : Commute
              (S.noncommProd (partialIdem 𝒢 π)
                ((pairwise_commute_partialIdem hπ e).mono (Finset.coe_subset.mpr hS_ran)))
              (π e - partialIdem 𝒢 π a) := by
            refine (Finset.noncommProd_commute S (partialIdem 𝒢 π) _ (π e - partialIdem 𝒢 π a)
              fun k hk ↦ ?_).symm
            have hkr : k ∈ ranFiber 𝒢 e := hS_ran hk
            have hkr_eq : 𝒢.ran k = e :=
              ((mem_ranFiber_iff 𝒢).mp hkr).trans (𝒢.ran_eq_of_isIdentity he)
            have hcomm_ke : partialIdem 𝒢 π k * π e = π e * partialIdem 𝒢 π k := by
              rw [← hkr_eq, hπ.partialIdem_mul_ran k, hπ.ran_mul_partialIdem k]
            have hcomm_ka : partialIdem 𝒢 π k * partialIdem 𝒢 π a =
                partialIdem 𝒢 π a * partialIdem 𝒢 π k := by
              by_cases hka : k = a
              · subst hka; rfl
              · exact pairwise_commute_partialIdem hπ e hkr ha_ran hka
            change (π e - partialIdem 𝒢 π a) * partialIdem 𝒢 π k =
              partialIdem 𝒢 π k * (π e - partialIdem 𝒢 π a)
            rw [sub_mul, mul_sub, ← hcomm_ke, hcomm_ka]
          let cS := (pairwise_commute_partialIdem hπ e).mono (Finset.coe_subset.mpr hS_ran)
          let cTS := (pairwise_commute_sub_partialIdem hπ he).mono
            (Finset.coe_subset.mpr ((Finset.sdiff_subset (t := S)).trans hT_sub))
          let cInsTS := (pairwise_commute_sub_partialIdem hπ he).mono
            (Finset.coe_subset.mpr ((Finset.sdiff_subset (t := S)).trans hT))
          let cInsTS2 := (pairwise_commute_sub_partialIdem hπ he).mono
            (Finset.coe_subset.mpr ((Finset.sdiff_subset (t := insert a S)).trans hT))
          have ht1 :
              S.noncommProd (partialIdem 𝒢 π) cS *
                ((insert a T \ S).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h) cInsTS) =
              (π e - partialIdem 𝒢 π a) * (S.noncommProd (partialIdem 𝒢 π) cS *
                ((T \ S).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h) cTS)) := by
            have hc1 : (insert a T \ S).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h) cInsTS =
                (π e - partialIdem 𝒢 π a) *
                  ((T \ S).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h) cTS) := by
              rw [Finset.noncommProd_congr hdiff1 (fun _ _ ↦ rfl) _]
              exact Finset.noncommProd_insert_of_notMem (T \ S) a
                (fun h ↦ π e - partialIdem 𝒢 π h) _ haTS
            rw [hc1, ← _root_.mul_assoc, hcomm_sub, _root_.mul_assoc]
          have ht2 :
              (insert a S).noncommProd (partialIdem 𝒢 π)
                ((pairwise_commute_partialIdem hπ e).mono (Finset.coe_subset.mpr haS_ran)) *
                ((insert a T \ insert a S).noncommProd
                  (fun h ↦ π e - partialIdem 𝒢 π h) cInsTS2) =
              partialIdem 𝒢 π a * (S.noncommProd (partialIdem 𝒢 π) cS *
                ((T \ S).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h) cTS)) := by
            have hc2 :
                (insert a T \ insert a S).noncommProd
                  (fun h ↦ π e - partialIdem 𝒢 π h) cInsTS2 =
                (T \ S).noncommProd (fun h ↦ π e - partialIdem 𝒢 π h) cTS :=
              Finset.noncommProd_congr hdiff2 (fun _ _ ↦ rfl) _
            rw [Finset.noncommProd_insert_of_notMem _ _ _ _ haS, hc2, _root_.mul_assoc]
          rw [ht1, ht2, ← add_mul, sub_add_cancel]
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih hT_sub,
          Finset.card_insert_of_notMem ha, pow_succ']
      · rw [Finset.disjoint_left]
        intro U hU1 hU2
        obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hU2
        exact ha (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a S))
  have hmain :
      ∑ S ∈ (ranFiber 𝒢 e).powerset.attach,
        fiberProjector 𝒢 π hπ he S.1 (Finset.mem_powerset.mp S.2) =
      π e ^ (ranFiber 𝒢 e).card := by
    have h1 :
        ∑ S ∈ (ranFiber 𝒢 e).powerset.attach,
          fiberProjector 𝒢 π hπ he S.1 (Finset.mem_powerset.mp S.2) =
        ∑ S ∈ (ranFiber 𝒢 e).powerset.attach, term (ranFiber 𝒢 e) S.1 := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      exact (hterm_eq (Finset.mem_powerset.mp S.2) (Finset.Subset.refl _)).symm
    rw [h1, Finset.sum_attach (ranFiber 𝒢 e).powerset]
    exact hgen (ranFiber 𝒢 e) (Finset.Subset.refl _)
  have hcard : 1 ≤ (ranFiber 𝒢 e).card :=
    Finset.card_pos.mpr ⟨e, (mem_ranFiber_iff 𝒢).mpr rfl⟩
  have hpow : π e ^ (ranFiber 𝒢 e).card = π e := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard)
    rw [hm]
    clear hm
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, ihm, hπ.isIdempotentElem_of_isIdentity he]
  exact hmain.trans hpow

/-- Left translation intertwining (`arXiv:2304.00191`, `main.tex:221`):
`π(ℓ) P_S = P_{ℓ S} π(ℓ)` whenever `S ⊆ Y_ℓ = domFiber 𝒢 ℓ`. -/
lemma mul_fiberProjector (hπ : IsPartialRep 𝒢 π) (ℓ : G)
    (S : Finset G) (hS : S ⊆ domFiber 𝒢 ℓ) :
    π ℓ * fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom ℓ) S
        (hS.trans (domFiber_eq_ranFiber_dom 𝒢 ℓ).subset) =
      fiberProjector 𝒢 π hπ (𝒢.isIdentity_ran ℓ) (leftMulSet 𝒢 ℓ S)
        ((leftMulSet_subset_ranFiber 𝒢 ℓ S).trans (ranFiber_ran 𝒢 ℓ).symm.subset) * π ℓ := by
  classical
  let φ : G → G := fun h ↦ match 𝒢.mul? ℓ h with | some x => x | none => h
  have hφ_of_dom : ∀ {h : G} (hh : h ∈ domFiber 𝒢 ℓ),
      ∃ hℓh : 𝒢.Comp ℓ h, φ h = 𝒢.mul ℓ h hℓh := by
    intro h hh
    have hℓh : 𝒢.Comp ℓ h := 𝒢.comp_iff_dom_eq_ran.mpr ((mem_domFiber_iff 𝒢).mp hh).symm
    refine ⟨hℓh, ?_⟩
    simp [φ, 𝒢.mul?_eq_some hℓh]
  have hφ_inj : Set.InjOn φ (domFiber 𝒢 ℓ : Set G) := by
    intro h₁ hh₁ h₂ hh₂ heq
    obtain ⟨hc₁, hφ₁⟩ := hφ_of_dom hh₁
    obtain ⟨hc₂, hφ₂⟩ := hφ_of_dom hh₂
    have hm : 𝒢.mul ℓ h₁ hc₁ = 𝒢.mul ℓ h₂ hc₂ := hφ₁.symm.trans (heq.trans hφ₂)
    have hinv₁ := 𝒢.mul?_inv_mul_left hc₁
    have hinv₂ := 𝒢.mul?_inv_mul_left hc₂
    have hbind : (𝒢.mul? ℓ h₁).bind (𝒢.mul? (𝒢.inv ℓ) ·) =
        (𝒢.mul? ℓ h₂).bind (𝒢.mul? (𝒢.inv ℓ) ·) := by
      rw [𝒢.mul?_eq_some hc₁, 𝒢.mul?_eq_some hc₂, hm]
    simp only [𝒢.mul?_eq_some hc₁, 𝒢.mul?_eq_some hc₂, Option.bind_some] at hbind
    rw [hinv₁, hinv₂] at hbind
    exact Option.some.inj hbind
  have hφ_image : ∀ {T : Finset G}, T ⊆ domFiber 𝒢 ℓ → T.image φ = leftMulSet 𝒢 ℓ T := by
    intro T hT
    ext x
    simp only [Finset.mem_image, mem_leftMulSet_iff_comp]
    constructor
    · rintro ⟨h, hhT, rfl⟩
      obtain ⟨hℓh, hφh⟩ := hφ_of_dom (hT hhT)
      exact ⟨h, hhT, hℓh, hφh.symm⟩
    · rintro ⟨h, hhT, hℓh, rfl⟩
      obtain ⟨hℓh', hφh⟩ := hφ_of_dom (hT hhT)
      exact ⟨h, hhT, hφh⟩
  have hφ_sdiff :
      (domFiber 𝒢 ℓ \ S).image φ = ranFiber 𝒢 (𝒢.ran ℓ) \ leftMulSet 𝒢 ℓ S := by
    rw [hφ_image Finset.sdiff_subset]
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · intro hx
      have hxr : x ∈ ranFiber 𝒢 (𝒢.ran ℓ) :=
        (ranFiber_ran 𝒢 ℓ).symm ▸ leftMulSet_subset_ranFiber 𝒢 ℓ _ hx
      refine ⟨hxr, fun hxS ↦ ?_⟩
      obtain ⟨h₁, hh₁, hℓh₁, rfl⟩ := (mem_leftMulSet_iff_comp 𝒢).mp hx
      obtain ⟨h₂, hh₂, hℓh₂, hm⟩ := (mem_leftMulSet_iff_comp 𝒢).mp hxS
      have h1_dom : h₁ ∈ domFiber 𝒢 ℓ := (Finset.mem_sdiff.mp hh₁).1
      have h2_dom : h₂ ∈ domFiber 𝒢 ℓ := hS hh₂
      obtain ⟨_, hφ₁⟩ := hφ_of_dom h1_dom
      obtain ⟨_, hφ₂⟩ := hφ_of_dom h2_dom
      have heq12 : h₁ = h₂ := hφ_inj h1_dom h2_dom (by rw [hφ₁, hφ₂]; exact hm.symm)
      exact (Finset.mem_sdiff.mp hh₁).2 (heq12 ▸ hh₂)
    · rintro ⟨hxr, hnx⟩
      have hxr' : x ∈ ranFiber 𝒢 ℓ := (ranFiber_ran 𝒢 ℓ).symm ▸ hxr
      have hcomp_inv : 𝒢.Comp (𝒢.inv ℓ) x :=
        𝒢.comp_iff_dom_eq_ran.mpr (by rw [𝒢.dom_inv, (mem_ranFiber_iff 𝒢).mp hxr'])
      let h := 𝒢.mul (𝒢.inv ℓ) x hcomp_inv
      have hh_dom : h ∈ domFiber 𝒢 ℓ := by
        rw [mem_domFiber_iff, 𝒢.ran_mul hcomp_inv, 𝒢.ran_inv]
      obtain ⟨hℓh, hφh⟩ := hφ_of_dom hh_dom
      have hmul_x : 𝒢.mul ℓ h hℓh = x := by
        apply Option.some.inj
        have hb : (𝒢.mul? (𝒢.inv ℓ) x).bind (𝒢.mul? ℓ ·) = some (𝒢.mul ℓ h hℓh) := by
          rw [𝒢.mul?_eq_some hcomp_inv, Option.bind_some, 𝒢.mul?_eq_some hℓh]
        rw [← hb, 𝒢.mul?_assoc ℓ (𝒢.inv ℓ) x, 𝒢.mul?_self_inv ℓ, Option.bind_some,
          ← (mem_ranFiber_iff 𝒢).mp hxr', 𝒢.mul?_ran]
      have hh_not_S : h ∉ S := by
        intro hhS
        exact hnx ((mem_leftMulSet_iff_comp 𝒢).mpr ⟨h, hhS, hℓh, hmul_x⟩)
      exact (mem_leftMulSet_iff_comp 𝒢).mpr
        ⟨h, Finset.mem_sdiff.mpr ⟨hh_dom, hh_not_S⟩, hℓh, hmul_x⟩
  have hprod_idem : ∀ T : Finset G, (hT : T ⊆ domFiber 𝒢 ℓ) →
      π ℓ * T.noncommProd (partialIdem 𝒢 π)
          ((pairwise_commute_partialIdem hπ (𝒢.dom ℓ)).mono
            (Finset.coe_subset.mpr (hT.trans (domFiber_eq_ranFiber_dom 𝒢 ℓ).subset))) =
        (T.image φ).noncommProd (partialIdem 𝒢 π)
          ((pairwise_commute_partialIdem hπ (𝒢.ran ℓ)).mono
            (Finset.coe_subset.mpr ((hφ_image hT).symm ▸
              ((leftMulSet_subset_ranFiber 𝒢 ℓ T).trans (ranFiber_ran 𝒢 ℓ).symm.subset)))) *
          π ℓ := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp [Finset.noncommProd_empty]
    | @insert a T ha ih =>
      have ha_dom : a ∈ domFiber 𝒢 ℓ := hT (Finset.mem_insert_self a T)
      have hT_sub : T ⊆ domFiber 𝒢 ℓ := fun x hx ↦ hT (Finset.mem_insert_of_mem hx)
      have hφa_notMem : φ a ∉ T.image φ := by
        intro hmem
        obtain ⟨b, hbT, hφb⟩ := Finset.mem_image.mp hmem
        exact ha ((hφ_inj (hT_sub hbT) ha_dom hφb) ▸ hbT)
      have hstep_a : π ℓ * partialIdem 𝒢 π a = partialIdem 𝒢 π (φ a) * π ℓ := by
        obtain ⟨hℓa, hφa⟩ := hφ_of_dom ha_dom
        have hdr : 𝒢.dom ℓ = 𝒢.ran a := ((mem_domFiber_iff 𝒢).mp ha_dom).symm
        have h1 := hπ.mul_partialIdem_of_dom_eq_ran hdr
        dsimp only at h1
        rw [hφa]
        convert h1 using 2
      have hcomm_ins : (((insert a T).image φ : Finset G) : Set G).Pairwise
          (Function.onFun Commute (partialIdem 𝒢 π)) :=
        (pairwise_commute_partialIdem hπ (𝒢.ran ℓ)).mono
          (Finset.coe_subset.mpr ((hφ_image hT).symm ▸
            ((leftMulSet_subset_ranFiber 𝒢 ℓ (insert a T)).trans (ranFiber_ran 𝒢 ℓ).symm.subset)))
      have hcomm_T : ((T.image φ : Finset G) : Set G).Pairwise
          (Function.onFun Commute (partialIdem 𝒢 π)) :=
        (pairwise_commute_partialIdem hπ (𝒢.ran ℓ)).mono
          (Finset.coe_subset.mpr ((hφ_image hT_sub).symm ▸
            ((leftMulSet_subset_ranFiber 𝒢 ℓ T).trans (ranFiber_ran 𝒢 ℓ).symm.subset)))
      have hins_eq : ((insert a T).image φ).noncommProd (partialIdem 𝒢 π) hcomm_ins =
          partialIdem 𝒢 π (φ a) * (T.image φ).noncommProd (partialIdem 𝒢 π) hcomm_T :=
        (Finset.noncommProd_congr (Finset.image_insert φ a T) (fun _ _ ↦ rfl) _).trans
          (Finset.noncommProd_insert_of_notMem _ _ _ _ hφa_notMem)
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ← _root_.mul_assoc, hstep_a,
        _root_.mul_assoc, ih hT_sub, ← _root_.mul_assoc, ← hins_eq]
  have hprod_sub : ∀ T : Finset G, (hT : T ⊆ domFiber 𝒢 ℓ) →
      π ℓ * T.noncommProd (fun h ↦ π (𝒢.dom ℓ) - partialIdem 𝒢 π h)
          ((pairwise_commute_sub_partialIdem hπ (𝒢.isIdentity_dom ℓ)).mono
            (Finset.coe_subset.mpr (hT.trans (domFiber_eq_ranFiber_dom 𝒢 ℓ).subset))) =
        (T.image φ).noncommProd (fun x ↦ π (𝒢.ran ℓ) - partialIdem 𝒢 π x)
          ((pairwise_commute_sub_partialIdem hπ (𝒢.isIdentity_ran ℓ)).mono
            (Finset.coe_subset.mpr ((hφ_image hT).symm ▸
              ((leftMulSet_subset_ranFiber 𝒢 ℓ T).trans (ranFiber_ran 𝒢 ℓ).symm.subset)))) *
          π ℓ := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp [Finset.noncommProd_empty]
    | @insert a T ha ih =>
      have ha_dom : a ∈ domFiber 𝒢 ℓ := hT (Finset.mem_insert_self a T)
      have hT_sub : T ⊆ domFiber 𝒢 ℓ := fun x hx ↦ hT (Finset.mem_insert_of_mem hx)
      have hφa_notMem : φ a ∉ T.image φ := by
        intro hmem
        obtain ⟨b, hbT, hφb⟩ := Finset.mem_image.mp hmem
        exact ha ((hφ_inj (hT_sub hbT) ha_dom hφb) ▸ hbT)
      have hstep_a : π ℓ * (π (𝒢.dom ℓ) - partialIdem 𝒢 π a) =
          (π (𝒢.ran ℓ) - partialIdem 𝒢 π (φ a)) * π ℓ := by
        obtain ⟨hℓa, hφa⟩ := hφ_of_dom ha_dom
        have hdr : 𝒢.dom ℓ = 𝒢.ran a := ((mem_domFiber_iff 𝒢).mp ha_dom).symm
        have h1 := hπ.mul_partialIdem_of_dom_eq_ran hdr
        dsimp only at h1
        have h1' : π ℓ * partialIdem 𝒢 π a = partialIdem 𝒢 π (φ a) * π ℓ := by
          rw [hφa]; convert h1 using 2
        rw [mul_sub, sub_mul, hπ.mul_dom ℓ, hπ.ran_mul ℓ, h1']
      have hcomm_ins : (((insert a T).image φ : Finset G) : Set G).Pairwise
          (Function.onFun Commute (fun x ↦ π (𝒢.ran ℓ) - partialIdem 𝒢 π x)) :=
        (pairwise_commute_sub_partialIdem hπ (𝒢.isIdentity_ran ℓ)).mono
          (Finset.coe_subset.mpr ((hφ_image hT).symm ▸
            ((leftMulSet_subset_ranFiber 𝒢 ℓ (insert a T)).trans (ranFiber_ran 𝒢 ℓ).symm.subset)))
      have hcomm_T : ((T.image φ : Finset G) : Set G).Pairwise
          (Function.onFun Commute (fun x ↦ π (𝒢.ran ℓ) - partialIdem 𝒢 π x)) :=
        (pairwise_commute_sub_partialIdem hπ (𝒢.isIdentity_ran ℓ)).mono
          (Finset.coe_subset.mpr ((hφ_image hT_sub).symm ▸
            ((leftMulSet_subset_ranFiber 𝒢 ℓ T).trans (ranFiber_ran 𝒢 ℓ).symm.subset)))
      have hins_eq : ((insert a T).image φ).noncommProd
          (fun x ↦ π (𝒢.ran ℓ) - partialIdem 𝒢 π x) hcomm_ins =
          (π (𝒢.ran ℓ) - partialIdem 𝒢 π (φ a)) *
            (T.image φ).noncommProd (fun x ↦ π (𝒢.ran ℓ) - partialIdem 𝒢 π x) hcomm_T :=
        (Finset.noncommProd_congr (Finset.image_insert φ a T) (fun _ _ ↦ rfl) _).trans
          (Finset.noncommProd_insert_of_notMem _ _ _ _ hφa_notMem)
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ← _root_.mul_assoc, hstep_a,
        _root_.mul_assoc, ih hT_sub, ← _root_.mul_assoc, ← hins_eq]
  dsimp [fiberProjector]
  have h1 := hprod_idem S hS
  have h2 := hprod_sub (domFiber 𝒢 ℓ \ S) Finset.sdiff_subset
  have hc1 : S.image φ = leftMulSet 𝒢 ℓ S := hφ_image hS
  have hc2 : (domFiber 𝒢 ℓ \ S).image φ = ranFiber 𝒢 (𝒢.ran ℓ) \ leftMulSet 𝒢 ℓ S := hφ_sdiff
  have hd_eq : ranFiber 𝒢 (𝒢.dom ℓ) \ S = domFiber 𝒢 ℓ \ S := by
    rw [domFiber_eq_ranFiber_dom]
  have h_mid :
      π ℓ *
        (S.noncommProd (partialIdem 𝒢 π)
            ((pairwise_commute_partialIdem hπ (𝒢.dom ℓ)).mono
              (Finset.coe_subset.mpr (hS.trans (domFiber_eq_ranFiber_dom 𝒢 ℓ).subset))) *
          (domFiber 𝒢 ℓ \ S).noncommProd (fun h ↦ π (𝒢.dom ℓ) - partialIdem 𝒢 π h)
            ((pairwise_commute_sub_partialIdem hπ (𝒢.isIdentity_dom ℓ)).mono
              (Finset.coe_subset.mpr
                (Finset.sdiff_subset.trans (domFiber_eq_ranFiber_dom 𝒢 ℓ).subset)))) =
      ((S.image φ).noncommProd (partialIdem 𝒢 π)
          ((pairwise_commute_partialIdem hπ (𝒢.ran ℓ)).mono
            (Finset.coe_subset.mpr ((hφ_image hS).symm ▸
              ((leftMulSet_subset_ranFiber 𝒢 ℓ S).trans (ranFiber_ran 𝒢 ℓ).symm.subset)))) *
        ((domFiber 𝒢 ℓ \ S).image φ).noncommProd (fun x ↦ π (𝒢.ran ℓ) - partialIdem 𝒢 π x)
          ((pairwise_commute_sub_partialIdem hπ (𝒢.isIdentity_ran ℓ)).mono
            (Finset.coe_subset.mpr ((hφ_image Finset.sdiff_subset).symm ▸
              ((leftMulSet_subset_ranFiber 𝒢 ℓ (domFiber 𝒢 ℓ \ S)).trans
                (ranFiber_ran 𝒢 ℓ).symm.subset))))) *
      π ℓ := by
    rw [← _root_.mul_assoc, h1, _root_.mul_assoc, h2, ← _root_.mul_assoc]
  refine Eq.trans ?_ (h_mid.trans ?_)
  · congr 2
    exact Finset.noncommProd_congr hd_eq (fun _ _ ↦ rfl) _
  · congr 2
    · exact Finset.noncommProd_congr hc1 (fun _ _ ↦ rfl) _
    · exact Finset.noncommProd_congr hc2 (fun _ _ ↦ rfl) _

end FiberProjectors

end Papers.arxiv_2304_00191
