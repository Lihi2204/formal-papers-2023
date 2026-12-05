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

public import Papers.arxiv_2304_00191.BirgetRhodesIso
public import Papers.arxiv_2304_00191.BirgetRhodesRep
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Universal Property of `K𝒢^{BR}` and Isomorphism `K𝒢^{BR} ≃ₐ[K] K_{par}(𝒢)`

This module formalizes Theorem 3.2 (`\label{teorep}`, `main.tex:303-388`) and Corollary 3.3
(`\label{coliso}`, `main.tex:390-397`) of `arXiv:2304.00191`, together with the concrete Example 2.5
basis verification on `Pair Bool ⊔ ofGroup (Multiplicative (ZMod 2))`.

## Main declarations

* `Papers.arxiv_2304_00191.birgetRhodesBaseMap`: the basis map `(A, g) ↦ π(g) P_A` from
  `BirgetRhodesElem 𝒢` to `A`.
* `Papers.arxiv_2304_00191.birgetRhodesLift`: the canonical `K`-algebra homomorphism
  `π̃ : GroupoidAlgebra K (birgetRhodes 𝒢) →ₐ[K] A` extending a partial representation `π`
  along `λ`.
* `Papers.arxiv_2304_00191.birgetRhodesLift_comp_birgetRhodesRep`,
  `Papers.arxiv_2304_00191.birgetRhodesLift_unique`,
  `Papers.arxiv_2304_00191.partialRepEquivBirgetRhodesAlgHom`: one-to-one correspondence between
  partial groupoid representations of `𝒢` on `A` and unital `K`-algebra homomorphisms
  `K𝒢^{BR} →ₐ[K] A` (Theorem 3.2).
* `Papers.arxiv_2304_00191.birgetRhodesAlgEquivPartialGroupoidAlgebra`: canonical `K`-algebra
  isomorphism `GroupoidAlgebra K (birgetRhodes 𝒢) ≃ₐ[K] PartialGroupoidAlgebra K 𝒢`
  (Corollary 3.3).
* `Papers.arxiv_2304_00191.catGroupoidBirgetRhodesAlgEquiv`: specialization to finite
  category-theoretic groupoids `CategoryTheory.Groupoid`.
* `Papers.arxiv_2304_00191.card_birgetRhodes_pair_bool`,
  `Papers.arxiv_2304_00191.card_birgetRhodes_zmod2`: dimension verification for Example 2.5
  (`6 + 3 = 9`).

## Source correspondence

* Theorem 3.2 (`\label{teorep}`, `main.tex:303-388`):
  `birgetRhodesBaseMap`, `birgetRhodesLift`, `birgetRhodesLift_comp_birgetRhodesRep`,
  `birgetRhodesLift_unique`, `partialRepEquivBirgetRhodesAlgHom`.
* Corollary 3.3 (`\label{coliso}`, `main.tex:390-397`):
  `birgetRhodesAlgEquivPartialGroupoidAlgebra`, `catGroupoidBirgetRhodesAlgEquiv`.
* Example 2.5 (`main.tex:169-171`):
  `card_birgetRhodes_pair_bool`, `card_birgetRhodes_zmod2`.

## Formalization Notes

* In `main.tex:372`, the uniqueness proof of Theorem 3.2 writes `r(b_i) = d(h)` and
  `g_i = b_{i-1}^{-1} b_i` for `b_i^{-1} ∈ Y_h`. Here uniqueness is proved directly via the
  exact generator identity `[x] = λ(x.mor) P_{x.subset}(λ)` in `GroupoidAlgebra K (birgetRhodes 𝒢)`.
-/

public section

namespace Papers.arxiv_2304_00191

open CategoryTheory PartialGroupoid

universe u v w

section UniversalExtension

variable {G : Type u} (𝒢 : PartialGroupoid G) [Fintype G] [Fintype 𝒢.identities]
variable {A : Type w} [Ring A] {π : G → A} [DecidableEq G]

private lemma fiberProjector_congr_full (hπ : IsPartialRep 𝒢 π) {e₁ e₂ : G}
    (he₁ : 𝒢.IsIdentity e₁) (he₂ : 𝒢.IsIdentity e₂) (he : e₁ = e₂)
    {S₁ S₂ : Finset G} (hS : S₁ = S₂)
    (h₁ : S₁ ⊆ ranFiber 𝒢 e₁) (h₂ : S₂ ⊆ ranFiber 𝒢 e₂) :
    fiberProjector 𝒢 π hπ he₁ S₁ h₁ = fiberProjector 𝒢 π hπ he₂ S₂ h₂ := by
  subst he
  subst hS
  rfl

private lemma fiberProjector_mul_of_ne_full (hπ : IsPartialRep 𝒢 π) {e₁ e₂ : G}
    (he₁ : 𝒢.IsIdentity e₁) (he₂ : 𝒢.IsIdentity e₂) (he : e₁ = e₂)
    {S₁ S₂ : Finset G} (hS : S₁ ≠ S₂)
    (h₁ : S₁ ⊆ ranFiber 𝒢 e₁) (h₂ : S₂ ⊆ ranFiber 𝒢 e₂) :
    fiberProjector 𝒢 π hπ he₁ S₁ h₁ * fiberProjector 𝒢 π hπ he₂ S₂ h₂ = 0 := by
  subst he
  exact fiberProjector_mul_of_ne 𝒢 hπ he₁ h₁ h₂ hS

private lemma partialIdem_mul_fiberProjector_of_mem (hπ : IsPartialRep 𝒢 π) {e k : G}
    (he : 𝒢.IsIdentity e) {S : Finset G} (hS : S ⊆ ranFiber 𝒢 e) (hk : k ∈ S) :
    partialIdem 𝒢 π k * fiberProjector 𝒢 π hπ he S hS = fiberProjector 𝒢 π hπ he S hS := by
  rw [fiberProjector_def, ← _root_.mul_assoc]
  congr 1
  have hins : insert k (S.erase k) = S := Finset.insert_erase hk
  have hnotMem : k ∉ S.erase k := Finset.notMem_erase k S
  have hS_eq : S.noncommProd (partialIdem 𝒢 π) ((pairwise_commute_partialIdem hπ e).mono hS) =
      partialIdem 𝒢 π k *
        (S.erase k).noncommProd (partialIdem 𝒢 π)
          ((pairwise_commute_partialIdem hπ e).mono
            ((Finset.erase_subset k S).trans hS)) :=
    (Finset.noncommProd_congr hins.symm (fun _ _ ↦ rfl) _).trans
      (Finset.noncommProd_insert_of_notMem _ _ _ _ hnotMem)
  rw [hS_eq, ← _root_.mul_assoc, (hπ.partialIdem_isIdempotentElem k).eq]

private lemma fiberProjector_mul_identity (hπ : IsPartialRep 𝒢 π) {e : G}
    (he : 𝒢.IsIdentity e) (S : Finset G) (hS : S ⊆ ranFiber 𝒢 e) :
    fiberProjector 𝒢 π hπ he S hS * π e = fiberProjector 𝒢 π hπ he S hS := by
  have hcomm_e : ∀ x ∈ ranFiber 𝒢 e, Commute (partialIdem 𝒢 π x) (π e) := by
    intro x hx
    have hrx : 𝒢.ran x = e := ((mem_ranFiber_iff 𝒢).mp hx).trans (𝒢.ran_eq_of_isIdentity he)
    dsimp [Commute, SemiconjBy]
    rw [← hrx, hπ.partialIdem_mul_ran x, hπ.ran_mul_partialIdem x]
  by_cases hne : (ranFiber 𝒢 e \ S).Nonempty
  · rw [fiberProjector_def, _root_.mul_assoc]
    have h2 : ∀ (U : Finset G), U.Nonempty → (hU : U ⊆ ranFiber 𝒢 e) →
        U.noncommProd (fun h ↦ π e - partialIdem 𝒢 π h)
            ((pairwise_commute_sub_partialIdem hπ he).mono hU) * π e =
          U.noncommProd (fun h ↦ π e - partialIdem 𝒢 π h)
            ((pairwise_commute_sub_partialIdem hπ he).mono hU) := by
      intro U hneU
      induction hneU using Finset.Nonempty.cons_induction with
      | singleton a =>
        intro ha
        simp only [Finset.noncommProd_singleton]
        have hra : 𝒢.ran a = e :=
          ((mem_ranFiber_iff 𝒢).mp (ha (Finset.mem_singleton_self a))).trans
            (𝒢.ran_eq_of_isIdentity he)
        rw [sub_mul, (hπ.isIdempotentElem_of_isIdentity he).eq, ← hra, hπ.partialIdem_mul_ran a]
      | cons a T ha _ ih =>
        intro hT
        have hT_sub : T ⊆ ranFiber 𝒢 e := fun x hx ↦ hT (Finset.mem_cons_of_mem hx)
        have hstep :
            T.noncommProd (fun h ↦ π e - partialIdem 𝒢 π h) _ * π e =
              T.noncommProd (fun h ↦ π e - partialIdem 𝒢 π h) _ := ih hT_sub
        rw [Finset.noncommProd_cons, _root_.mul_assoc, hstep]
    rw [h2 (ranFiber 𝒢 e \ S) hne Finset.sdiff_subset]
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    have he_mem : e ∈ S := hne ((mem_ranFiber_iff 𝒢).mpr rfl)
    have hcomm_proj : Commute (fiberProjector 𝒢 π hπ he S hS) (π e) := by
      rw [fiberProjector_def]
      refine Commute.mul_left ?_ ?_
      · exact (Finset.noncommProd_commute S (partialIdem 𝒢 π) _ (π e)
          fun h hh ↦ (hcomm_e h (hS hh)).symm).symm
      · refine (Finset.noncommProd_commute (ranFiber 𝒢 e \ S)
          (fun h ↦ π e - partialIdem 𝒢 π h) _ (π e) fun h hh ↦ ?_).symm
        dsimp [Commute, SemiconjBy]
        rw [mul_sub, sub_mul, (hcomm_e h (Finset.mem_sdiff.mp hh).1).eq]
    calc fiberProjector 𝒢 π hπ he S hS * π e
        = π e * fiberProjector 𝒢 π hπ he S hS := hcomm_proj.eq
      _ = partialIdem 𝒢 π e * fiberProjector 𝒢 π hπ he S hS := by
        rw [hπ.partialIdem_of_isIdentity he]
      _ = fiberProjector 𝒢 π hπ he S hS :=
        partialIdem_mul_fiberProjector_of_mem 𝒢 hπ he hS he_mem

/-- The basis map `(A, g) ↦ π(g) P_A` from `BirgetRhodesElem 𝒢` into `A`
(`arXiv:2304.00191`, `main.tex:309`). -/
noncomputable def birgetRhodesBaseMap (hπ : IsPartialRep 𝒢 π) (x : BirgetRhodesElem 𝒢) : A :=
  π x.mor *
    fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
      (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset)

private lemma birgetRhodesBaseMap_congr (hπ : IsPartialRep 𝒢 π) {x y : BirgetRhodesElem 𝒢}
    (h : x = y) : birgetRhodesBaseMap 𝒢 hπ x = birgetRhodesBaseMap 𝒢 hπ y := by
  subst h
  rfl

private lemma birgetRhodesBaseMap_mul_of_comp (hπ : IsPartialRep 𝒢 π)
    {x y : BirgetRhodesElem 𝒢} (hxy : (birgetRhodes 𝒢).Comp x y) :
    birgetRhodesBaseMap 𝒢 hπ x * birgetRhodesBaseMap 𝒢 hπ y =
      birgetRhodesBaseMap 𝒢 hπ ((birgetRhodes 𝒢).mul x y hxy) := by
  obtain ⟨hgh, hset⟩ := birgetRhodes_comp_iff.mp hxy
  rw [birgetRhodesBaseMap_congr 𝒢 hπ (birgetRhodes_mul hxy)]
  dsimp [birgetRhodesBaseMap, BirgetRhodesElem.mulElem]
  have hmul_y : π y.mor *
      fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom y.mor) y.subset
        (y.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 y.mor).subset) =
      fiberProjector 𝒢 π hπ (𝒢.isIdentity_ran y.mor) (leftMulSet 𝒢 y.mor y.subset)
        ((leftMulSet_subset_ranFiber 𝒢 y.mor y.subset).trans (ranFiber_ran 𝒢 y.mor).symm.subset) *
        π y.mor :=
    mul_fiberProjector 𝒢 hπ y.mor y.subset y.subset_domFiber
  have hdom_ran : 𝒢.dom x.mor = 𝒢.ran y.mor := 𝒢.comp_iff_dom_eq_ran.mp hgh
  have hproj_eq :
      fiberProjector 𝒢 π hπ (𝒢.isIdentity_ran y.mor) (leftMulSet 𝒢 y.mor y.subset)
        ((leftMulSet_subset_ranFiber 𝒢 y.mor y.subset).trans (ranFiber_ran 𝒢 y.mor).symm.subset) =
      fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
        (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset) :=
    fiberProjector_congr_full 𝒢 hπ _ _ hdom_ran.symm hset.symm _ _
  calc (π x.mor *
          fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
            (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset)) *
        (π y.mor *
          fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom y.mor) y.subset
            (y.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 y.mor).subset))
      = (π x.mor *
          fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
            (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset)) *
        (fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
          (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset) * π y.mor) := by
        rw [hmul_y, hproj_eq]
    _ = π x.mor *
          (fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
              (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset) *
            fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
              (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset)) * π y.mor := by
        simp only [_root_.mul_assoc]
    _ = π x.mor *
          fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
            (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset) * π y.mor := by
        rw [fiberProjector_mul_self]
    _ = π x.mor *
          (fiberProjector 𝒢 π hπ (𝒢.isIdentity_ran y.mor) (leftMulSet 𝒢 y.mor y.subset)
            ((leftMulSet_subset_ranFiber 𝒢 y.mor y.subset).trans
              (ranFiber_ran 𝒢 y.mor).symm.subset) * π y.mor) := by
        rw [← hproj_eq, _root_.mul_assoc]
    _ = π x.mor *
          (π y.mor *
            fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom y.mor) y.subset
              (y.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 y.mor).subset)) := by
        rw [← hmul_y]
    _ = π x.mor * π y.mor *
          (partialIdem 𝒢 π (𝒢.inv y.mor) *
            fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom y.mor) y.subset
              (y.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 y.mor).subset)) := by
        rw [partialIdem_mul_fiberProjector_of_mem 𝒢 hπ (𝒢.isIdentity_dom y.mor) _ y.inv_mem,
          _root_.mul_assoc]
    _ = (π x.mor * π y.mor * π (𝒢.inv y.mor)) *
          (π y.mor *
            fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom y.mor) y.subset
              (y.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 y.mor).subset)) := by
        rw [partialIdem_def, 𝒢.inv_inv]
        simp only [_root_.mul_assoc]
    _ = (π (𝒢.mul x.mor y.mor hgh) * π (𝒢.inv y.mor)) *
          (π y.mor *
            fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom y.mor) y.subset
              (y.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 y.mor).subset)) := by
        rw [hπ.mul_comp_inv hgh]
    _ = π (𝒢.mul x.mor y.mor hgh) *
          (partialIdem 𝒢 π (𝒢.inv y.mor) *
            fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom y.mor) y.subset
              (y.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 y.mor).subset)) := by
        rw [partialIdem_def, 𝒢.inv_inv]
        simp only [_root_.mul_assoc]
    _ = π (𝒢.mul x.mor y.mor hgh) *
          fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom (𝒢.mul x.mor y.mor hgh)) y.subset _ := by
        rw [partialIdem_mul_fiberProjector_of_mem 𝒢 hπ (𝒢.isIdentity_dom y.mor) _ y.inv_mem]
        congr 1
        exact fiberProjector_congr_full 𝒢 hπ _ _ (𝒢.dom_mul hgh).symm rfl _ _

private lemma birgetRhodesBaseMap_mul_of_not_comp (hπ : IsPartialRep 𝒢 π)
    {x y : BirgetRhodesElem 𝒢} (hxy : ¬ (birgetRhodes 𝒢).Comp x y) :
    birgetRhodesBaseMap 𝒢 hπ x * birgetRhodesBaseMap 𝒢 hπ y = 0 := by
  dsimp [birgetRhodesBaseMap]
  by_cases hgh : 𝒢.Comp x.mor y.mor
  · have hset : x.subset ≠ leftMulSet 𝒢 y.mor y.subset := fun hs ↦
      hxy (birgetRhodes_comp_iff.mpr ⟨hgh, hs⟩)
    have hmul_y := mul_fiberProjector 𝒢 hπ y.mor y.subset y.subset_domFiber
    have hdom_ran : 𝒢.dom x.mor = 𝒢.ran y.mor := 𝒢.comp_iff_dom_eq_ran.mp hgh
    have horth :
        fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
          (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset) *
        fiberProjector 𝒢 π hπ (𝒢.isIdentity_ran y.mor) (leftMulSet 𝒢 y.mor y.subset)
          ((leftMulSet_subset_ranFiber 𝒢 y.mor y.subset).trans
            (ranFiber_ran 𝒢 y.mor).symm.subset) = 0 :=
      fiberProjector_mul_of_ne_full 𝒢 hπ _ _ hdom_ran hset _ _
    calc (π x.mor *
            fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
              (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset)) *
          (π y.mor *
            fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom y.mor) y.subset
              (y.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 y.mor).subset))
        = π x.mor *
            (fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
                (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset) *
              fiberProjector 𝒢 π hπ (𝒢.isIdentity_ran y.mor) (leftMulSet 𝒢 y.mor y.subset)
                ((leftMulSet_subset_ranFiber 𝒢 y.mor y.subset).trans
                  (ranFiber_ran 𝒢 y.mor).symm.subset)) *
            π y.mor := by
          rw [hmul_y]
          simp only [_root_.mul_assoc]
      _ = 0 := by rw [horth, mul_zero, zero_mul]
  · have hne : 𝒢.dom x.mor ≠ 𝒢.ran y.mor := fun heq ↦
      hgh (𝒢.comp_iff_dom_eq_ran.mpr heq)
    have hid_x := fiberProjector_mul_identity 𝒢 hπ (𝒢.isIdentity_dom x.mor) x.subset
      (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset)
    calc (π x.mor *
            fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
              (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset)) *
          (π y.mor *
            fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom y.mor) y.subset
              (y.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 y.mor).subset))
        = (π x.mor *
            (fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
              (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset) *
              π (𝒢.dom x.mor))) *
          ((π (𝒢.ran y.mor) * π y.mor) *
            fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom y.mor) y.subset
              (y.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 y.mor).subset)) := by
          rw [hid_x, hπ.ran_mul y.mor]
      _ = (π x.mor * fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom x.mor) x.subset
              (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset)) *
            (π (𝒢.dom x.mor) * π (𝒢.ran y.mor)) *
            (π y.mor * fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom y.mor) y.subset
              (y.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 y.mor).subset)) := by
          simp only [_root_.mul_assoc]
      _ = 0 := by
          rw [hπ.mul_of_isIdentity_ne (𝒢.isIdentity_dom x.mor) (𝒢.isIdentity_ran y.mor) hne,
            mul_zero, zero_mul]

private lemma sum_dom_fiberProjector (hπ : IsPartialRep 𝒢 π) (e : G) (he : 𝒢.IsIdentity e) :
    (by
      classical
      exact ∑ S ∈ (ranFiber 𝒢 e).powerset.attach.filter (fun S ↦ e ∈ S.1),
        fiberProjector 𝒢 π hπ he S.1 (Finset.mem_powerset.mp S.2)) = π e := by
  classical
  have hsum_all := sum_fiberProjector 𝒢 hπ he
  rw [← Finset.sum_filter_add_sum_filter_not (ranFiber 𝒢 e).powerset.attach
    (fun S ↦ e ∈ S.1)] at hsum_all
  have hzero :
      ∑ S ∈ (ranFiber 𝒢 e).powerset.attach.filter (fun S ↦ e ∉ S.1),
        fiberProjector 𝒢 π hπ he S.1 (Finset.mem_powerset.mp S.2) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    exact fiberProjector_eq_zero_of_notMem 𝒢 hπ he
      (Finset.mem_powerset.mp S.2) (Finset.mem_filter.mp hS).2
  rw [hzero, add_zero] at hsum_all
  exact hsum_all

private lemma mul_fiberProjector_eq_zero_of_inv_notMem (hπ : IsPartialRep 𝒢 π) (g : G)
    {S : Finset G} (hS : S ⊆ domFiber 𝒢 g) (hinv : 𝒢.inv g ∉ S) :
    π g * fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom g) S
      (hS.trans (domFiber_eq_ranFiber_dom 𝒢 g).subset) = 0 := by
  rw [mul_fiberProjector 𝒢 hπ g S hS]
  have hran_not : 𝒢.ran g ∉ leftMulSet 𝒢 g S := by
    intro hmem
    obtain ⟨h, hhS, hmul⟩ := (mem_leftMulSet_iff 𝒢).mp hmem
    exact hinv ((𝒢.inv_eq_of_mul?_eq_some_ran hmul) ▸ hhS)
  rw [fiberProjector_eq_zero_of_notMem 𝒢 hπ (𝒢.isIdentity_ran g) _ hran_not, zero_mul]

private lemma sum_birgetRhodesBaseMap_mor_eq (hπ : IsPartialRep 𝒢 π) (g : G) :
    (by
      classical
      exact ∑ x ∈ Finset.univ.filter (fun x : BirgetRhodesElem 𝒢 ↦ x.mor = g),
        birgetRhodesBaseMap 𝒢 hπ x) = π g := by
  classical
  let domSet := (ranFiber 𝒢 (𝒢.dom g)).powerset.attach.filter (fun S ↦ 𝒢.dom g ∈ S.1)
  have hpart :
      ∑ S ∈ domSet,
        π g * fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom g) S.1 (Finset.mem_powerset.mp S.2) =
      (∑ S ∈ domSet.filter (fun S ↦ 𝒢.inv g ∈ S.1),
        π g * fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom g) S.1 (Finset.mem_powerset.mp S.2)) +
      (∑ S ∈ domSet.filter (fun S ↦ 𝒢.inv g ∉ S.1),
        π g * fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom g) S.1 (Finset.mem_powerset.mp S.2)) :=
    (Finset.sum_filter_add_sum_filter_not domSet (fun S ↦ 𝒢.inv g ∈ S.1)
      (fun S ↦ π g * fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom g) S.1
        (Finset.mem_powerset.mp S.2))).symm
  have hzero :
      ∑ S ∈ domSet.filter (fun S ↦ 𝒢.inv g ∉ S.1),
        π g * fiberProjector 𝒢 π hπ (𝒢.isIdentity_dom g) S.1 (Finset.mem_powerset.mp S.2) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    have hS_dom : S.1 ⊆ domFiber 𝒢 g := by
      rw [domFiber_eq_ranFiber_dom]
      exact Finset.mem_powerset.mp S.2
    exact mul_fiberProjector_eq_zero_of_inv_notMem 𝒢 hπ g hS_dom (Finset.mem_filter.mp hS).2
  rw [← Finset.mul_sum, sum_dom_fiberProjector 𝒢 hπ (𝒢.dom g) (𝒢.isIdentity_dom g),
    hπ.mul_dom g, hzero, add_zero] at hpart
  refine Eq.trans ?_ hpart.symm
  refine Finset.sum_bij
    (fun x hx ↦ ⟨x.subset, Finset.mem_powerset.mpr
      ((Finset.mem_filter.mp hx).2 ▸
        x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset)⟩)
    (fun x hx ↦ by
      have hxg : x.mor = g := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_attach _ _, hxg ▸ x.dom_mem⟩, hxg ▸ x.inv_mem⟩)
    (fun x₁ hx₁ x₂ hx₂ hsub ↦ by
      have hg₁ : x₁.mor = g := (Finset.mem_filter.mp hx₁).2
      have hg₂ : x₂.mor = g := (Finset.mem_filter.mp hx₂).2
      exact BirgetRhodesElem.ext (congrArg Subtype.val hsub) (hg₁.trans hg₂.symm))
    (fun S hS ↦ by
      obtain ⟨hS₁, hinvS⟩ := Finset.mem_filter.mp hS
      have hdomS : 𝒢.dom g ∈ S.1 := (Finset.mem_filter.mp hS₁).2
      have hS_dom : S.1 ⊆ domFiber 𝒢 g := by
        rw [domFiber_eq_ranFiber_dom]
        exact Finset.mem_powerset.mp S.2
      exact ⟨⟨S.1, g, hS_dom, hdomS, hinvS⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Subtype.ext rfl⟩)
    (fun x hx ↦ by
      have hxg : x.mor = g := (Finset.mem_filter.mp hx).2
      dsimp [birgetRhodesBaseMap]
      congr 1
      · exact congrArg π hxg
      · exact fiberProjector_congr_full 𝒢 hπ _ _ (congrArg 𝒢.dom hxg) rfl _ _)

private lemma birgetRhodesBaseMap_sum_identities [Fintype (birgetRhodes 𝒢).identities]
    (hπ : IsPartialRep 𝒢 π) :
    ∑ z : (birgetRhodes 𝒢).identities, birgetRhodesBaseMap 𝒢 hπ z.1 = 1 := by
  classical
  have hpart :
      ∑ z ∈ (Finset.univ : Finset (birgetRhodes 𝒢).identities),
        birgetRhodesBaseMap 𝒢 hπ z.1 =
      ∑ e : 𝒢.identities,
        ∑ x ∈ Finset.univ.filter (fun x : BirgetRhodesElem 𝒢 ↦ x.mor = e.1),
          birgetRhodesBaseMap 𝒢 hπ x := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_bij (fun z _ ↦ z.1)
        (fun z _ ↦ by
          rw [Finset.mem_biUnion]
          refine ⟨⟨z.1.mor, birgetRhodes_isIdentity_iff.mp z.2⟩, Finset.mem_univ _, ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun z₁ _ z₂ _ h ↦ Subtype.ext h)
        (fun x hx ↦ by
          obtain ⟨e, _, hxe⟩ := Finset.mem_biUnion.mp hx
          have hxm : x.mor = e.1 := (Finset.mem_filter.mp hxe).2
          exact ⟨⟨x, birgetRhodes_isIdentity_iff.mpr (hxm.symm ▸ e.2)⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    · intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne (Subtype.ext ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2))
  rw [hpart]
  simp only [sum_birgetRhodesBaseMap_mor_eq 𝒢 hπ]
  exact hπ.sum_identities

/-- The canonical unital `K`-algebra homomorphism `π̃ : GroupoidAlgebra K (birgetRhodes 𝒢) →ₐ[K] A`
extending a partial representation `π` along `λ`. -/
noncomputable def birgetRhodesLift [Fintype (birgetRhodes 𝒢).identities]
    (K : Type v) [CommRing K]
    [Algebra K A] {π : G → A} (hπ : IsPartialRep 𝒢 π) :
    GroupoidAlgebra K (birgetRhodes 𝒢) →ₐ[K] A :=
  GroupoidAlgebra.lift (birgetRhodes 𝒢) K (birgetRhodesBaseMap 𝒢 hπ)
    (fun _ _ hxy ↦ birgetRhodesBaseMap_mul_of_comp 𝒢 hπ hxy)
    (fun _ _ hxy ↦ birgetRhodesBaseMap_mul_of_not_comp 𝒢 hπ hxy)
    (birgetRhodesBaseMap_sum_identities 𝒢 hπ)

@[simp]
lemma birgetRhodesLift_of [Fintype (birgetRhodes 𝒢).identities]
    (K : Type v) [CommRing K]
    [Algebra K A] {π : G → A} (hπ : IsPartialRep 𝒢 π)
    (x : BirgetRhodesElem 𝒢) :
    birgetRhodesLift 𝒢 K hπ (GroupoidAlgebra.of (birgetRhodes 𝒢) K x) =
      birgetRhodesBaseMap 𝒢 hπ x :=
  GroupoidAlgebra.lift_of _ _ _ _ _ _ x

/-- Compatibility `π̃(λ(g)) = π(g)` for all `g : G`. -/
theorem birgetRhodesLift_comp_birgetRhodesRep [Fintype (birgetRhodes 𝒢).identities]
    (K : Type v) [CommRing K]
    [Algebra K A] {π : G → A} (hπ : IsPartialRep 𝒢 π) (g : G) :
    birgetRhodesLift 𝒢 K hπ (birgetRhodesRep 𝒢 K g) = π g := by
  rw [birgetRhodesRep_def, map_sum]
  refine (Finset.sum_congr ?_ fun x _ ↦ birgetRhodesLift_of 𝒢 K hπ x).trans
    (sum_birgetRhodesBaseMap_mor_eq 𝒢 hπ g)
  ext x
  simp

end UniversalExtension

section UniquenessAndEquiv

variable {G : Type u} (𝒢 : PartialGroupoid G) [Fintype G] [DecidableEq G]

private noncomputable def idFiberElem {e : G} (he : 𝒢.IsIdentity e)
    {A : Finset G} (hA : A ⊆ ranFiber 𝒢 e) (heA : e ∈ A) :
    BirgetRhodesElem 𝒢 where
  subset := A
  mor := e
  subset_domFiber := by
    rw [domFiber_eq_ranFiber_dom, 𝒢.dom_eq_of_isIdentity he]
    exact hA
  dom_mem := by
    rw [𝒢.dom_eq_of_isIdentity he]
    exact heA
  inv_mem := by
    rw [𝒢.inv_eq_of_isIdentity he]
    exact heA

private noncomputable def fiberSubsetSum (K : Type v) [CommRing K] {e : G} (he : 𝒢.IsIdentity e)
    (T U : Finset G) : GroupoidAlgebra K (birgetRhodes 𝒢) := by
  classical
  exact ∑ A ∈ (ranFiber 𝒢 e).powerset.filter (fun A ↦ e ∈ A ∧ T ⊆ A ∧ ∀ k ∈ U, k ∉ A),
    if hA : A ⊆ ranFiber 𝒢 e ∧ e ∈ A then
      GroupoidAlgebra.of (birgetRhodes 𝒢) K (idFiberElem 𝒢 he hA.1 hA.2)
    else 0

private lemma fiberSubsetSum_empty_empty (K : Type v) [CommRing K] {e : G} (he : 𝒢.IsIdentity e) :
    fiberSubsetSum 𝒢 K he ∅ ∅ = birgetRhodesRep 𝒢 K e := by
  classical
  rw [fiberSubsetSum, birgetRhodesRep_def]
  symm
  refine Finset.sum_bij
    (fun x _ ↦ x.subset)
    (fun x hx ↦ by
      have hxe : x.mor = e :=
        ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hx).2
      have hsub : x.subset ⊆ ranFiber 𝒢 e := by
        intro a ha
        have hdom := (mem_domFiber_iff 𝒢).mp (x.subset_domFiber ha)
        rw [hxe, 𝒢.dom_eq_of_isIdentity he] at hdom
        rw [mem_ranFiber_iff, 𝒢.ran_eq_of_isIdentity he]
        exact hdom
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hsub, ?_, Finset.empty_subset _, fun k hk ↦ False.elim (Finset.notMem_empty k hk)⟩
      rw [← 𝒢.dom_eq_of_isIdentity he, ← hxe]
      exact x.dom_mem)
    (fun x₁ hx₁ x₂ hx₂ hsub ↦ by
      have he₁ : x₁.mor = e :=
        ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hx₁).2
      have he₂ : x₂.mor = e :=
        ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hx₂).2
      exact BirgetRhodesElem.ext hsub (he₁.trans he₂.symm))
    (fun A hA ↦ by
      obtain ⟨hA_pow, heA, _, _⟩ := Finset.mem_filter.mp hA
      have hA_sub : A ⊆ ranFiber 𝒢 e := Finset.mem_powerset.mp hA_pow
      exact ⟨idFiberElem 𝒢 he hA_sub heA,
        (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr
          ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    (fun x hx ↦ by
      have hxe : x.mor = e :=
        ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hx).2
      have hsub : x.subset ⊆ ranFiber 𝒢 e := by
        intro a ha
        have hdom := (mem_domFiber_iff 𝒢).mp (x.subset_domFiber ha)
        rw [hxe, 𝒢.dom_eq_of_isIdentity he] at hdom
        rw [mem_ranFiber_iff, 𝒢.ran_eq_of_isIdentity he]
        exact hdom
      have hdom_mem : e ∈ x.subset := by
        rw [← 𝒢.dom_eq_of_isIdentity he, ← hxe]
        exact x.dom_mem
      have hcond : x.subset ⊆ ranFiber 𝒢 e ∧ e ∈ x.subset := ⟨hsub, hdom_mem⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      congr 1
      exact BirgetRhodesElem.ext rfl hxe)

private lemma partialIdem_birgetRhodesRep_eq_fiberSubsetSum
    [Fintype (birgetRhodes 𝒢).identities] (K : Type v) [CommRing K]
    {e k : G} (he : 𝒢.IsIdentity e) (hk : k ∈ ranFiber 𝒢 e) :
    partialIdem 𝒢 (birgetRhodesRep 𝒢 K) k = fiberSubsetSum 𝒢 K he {k} ∅ := by
  classical
  have hrk : 𝒢.ran k = e := ((mem_ranFiber_iff 𝒢).mp hk).trans (𝒢.ran_eq_of_isIdentity he)
  rw [partialIdem_def]
  rw [birgetRhodesRep_mul_of_comp K (𝒢.comp_self_inv k), fiberSubsetSum]
  refine Finset.sum_bij
    (fun z _ ↦ z.subset)
    (fun z hz ↦ by
      have hzm : z.mor = 𝒢.inv k :=
        ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hz).2
      have hsub : z.subset ⊆ ranFiber 𝒢 e := by
        intro a ha
        have hdom := (mem_domFiber_iff 𝒢).mp (z.subset_domFiber ha)
        rw [hzm, 𝒢.dom_inv, hrk] at hdom
        rw [mem_ranFiber_iff, 𝒢.ran_eq_of_isIdentity he]
        exact hdom
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
      refine ⟨hsub, ?_, ?_, fun x hx ↦ False.elim (Finset.notMem_empty x hx)⟩
      · rw [← hrk, ← 𝒢.dom_inv, ← hzm]
        exact z.dom_mem
      · rw [← 𝒢.inv_inv k, ← hzm]
        exact z.inv_mem)
    (fun z₁ hz₁ z₂ hz₂ hsub ↦ by
      have hm₁ : z₁.mor = 𝒢.inv k :=
        ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hz₁).2
      have hm₂ : z₂.mor = 𝒢.inv k :=
        ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hz₂).2
      exact BirgetRhodesElem.ext hsub (hm₁.trans hm₂.symm))
    (fun A hA ↦ by
      obtain ⟨hA_pow, heA, hkA, _⟩ := Finset.mem_filter.mp hA
      rw [Finset.mem_powerset] at hA_pow
      rw [Finset.singleton_subset_iff] at hkA
      have hA_dom : A ⊆ domFiber 𝒢 (𝒢.inv k) := by
        intro a ha
        have hran := (mem_ranFiber_iff 𝒢).mp (hA_pow ha)
        rw [𝒢.ran_eq_of_isIdentity he] at hran
        rw [mem_domFiber_iff, 𝒢.dom_inv, hrk]
        exact hran
      refine ⟨⟨A, 𝒢.inv k, hA_dom,
          by rw [𝒢.dom_inv, hrk]; exact heA,
          by rw [𝒢.inv_inv]; exact hkA⟩,
        (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr
          ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    (fun z hz ↦ by
      have hzm : z.mor = 𝒢.inv k :=
        ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hz).2
      have hinv_mem : 𝒢.inv (𝒢.mul k (𝒢.inv k) (𝒢.comp_self_inv k)) ∈ z.subset := by
        rw [𝒢.mul_self_inv k, 𝒢.inv_eq_of_isIdentity (𝒢.isIdentity_ran k), ← 𝒢.dom_inv, ← hzm]
        exact z.dom_mem
      have hcond_lhs :
          z.mor = 𝒢.inv k ∧ 𝒢.inv (𝒢.mul k (𝒢.inv k) (𝒢.comp_self_inv k)) ∈ z.subset :=
        ⟨hzm, hinv_mem⟩
      have hsub : z.subset ⊆ ranFiber 𝒢 e := by
        intro a ha
        have hdom := (mem_domFiber_iff 𝒢).mp (z.subset_domFiber ha)
        rw [hzm, 𝒢.dom_inv, hrk] at hdom
        rw [mem_ranFiber_iff, 𝒢.ran_eq_of_isIdentity he]
        exact hdom
      have he_mem : e ∈ z.subset := by
        rw [← hrk, ← 𝒢.dom_inv, ← hzm]
        exact z.dom_mem
      have hcond_rhs : z.subset ⊆ ranFiber 𝒢 e ∧ e ∈ z.subset := ⟨hsub, he_mem⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond_lhs),
        dite_eq_left_of_eq_true (eq_true hcond_rhs)]
      congr 1
      ext1
      · rfl
      · simp only [replaceMor_mor, idFiberElem, 𝒢.mul_self_inv, hrk])

private lemma fiberSubsetSum_mul_fiberSubsetSum (K : Type v) [CommRing K]
    {e : G} (he : 𝒢.IsIdentity e) (T₁ U₁ T₂ U₂ : Finset G) :
    fiberSubsetSum 𝒢 K he T₁ U₁ * fiberSubsetSum 𝒢 K he T₂ U₂ =
      fiberSubsetSum 𝒢 K he (T₁ ∪ T₂) (U₁ ∪ U₂) := by
  classical
  rw [fiberSubsetSum, fiberSubsetSum, fiberSubsetSum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hid_elem : ∀ {A : Finset G} (hA : A ⊆ ranFiber 𝒢 e) (heA : e ∈ A),
      (birgetRhodes 𝒢).IsIdentity (idFiberElem 𝒢 he hA heA) := fun _ _ ↦
    birgetRhodes_isIdentity_iff.mpr he
  have hcollapse :
      ∀ A₁ ∈ (ranFiber 𝒢 e).powerset.filter (fun A ↦ e ∈ A ∧ T₁ ⊆ A ∧ ∀ k ∈ U₁, k ∉ A),
        (∑ A₂ ∈ (ranFiber 𝒢 e).powerset.filter (fun A ↦ e ∈ A ∧ T₂ ⊆ A ∧ ∀ k ∈ U₂, k ∉ A),
          (if hA₁ : A₁ ⊆ ranFiber 𝒢 e ∧ e ∈ A₁ then
            GroupoidAlgebra.of (birgetRhodes 𝒢) K (idFiberElem 𝒢 he hA₁.1 hA₁.2)
          else 0) *
          (if hA₂ : A₂ ⊆ ranFiber 𝒢 e ∧ e ∈ A₂ then
            GroupoidAlgebra.of (birgetRhodes 𝒢) K (idFiberElem 𝒢 he hA₂.1 hA₂.2)
          else 0)) =
        if T₂ ⊆ A₁ ∧ ∀ k ∈ U₂, k ∉ A₁ then
          if hA₁ : A₁ ⊆ ranFiber 𝒢 e ∧ e ∈ A₁ then
            GroupoidAlgebra.of (birgetRhodes 𝒢) K (idFiberElem 𝒢 he hA₁.1 hA₁.2)
          else 0
        else 0 := by
    intro A₁ hA₁_mem
    obtain ⟨hA₁_pow, heA₁, _, _⟩ := Finset.mem_filter.mp hA₁_mem
    have hA₁_cond : A₁ ⊆ ranFiber 𝒢 e ∧ e ∈ A₁ := ⟨Finset.mem_powerset.mp hA₁_pow, heA₁⟩
    by_cases hcond₂ : T₂ ⊆ A₁ ∧ ∀ k ∈ U₂, k ∉ A₁
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond₂)]
      have hA₁_mem₂ : A₁ ∈ (ranFiber 𝒢 e).powerset.filter
          (fun A ↦ e ∈ A ∧ T₂ ⊆ A ∧ ∀ k ∈ U₂, k ∉ A) :=
        Finset.mem_filter.mpr ⟨hA₁_pow, heA₁, hcond₂.1, hcond₂.2⟩
      rw [Finset.sum_eq_single A₁]
      · rw [dite_eq_left_of_eq_true (eq_true hA₁_cond)]
        exact GroupoidAlgebra.of_isIdentity_mul_self (R := K) (hid_elem hA₁_cond.1 hA₁_cond.2)
      · intro A₂ hA₂_mem hne
        obtain ⟨hA₂_pow, heA₂, _, _⟩ := Finset.mem_filter.mp hA₂_mem
        have hA₂_cond : A₂ ⊆ ranFiber 𝒢 e ∧ e ∈ A₂ := ⟨Finset.mem_powerset.mp hA₂_pow, heA₂⟩
        rw [dite_eq_left_of_eq_true (eq_true hA₁_cond), dite_eq_left_of_eq_true (eq_true hA₂_cond)]
        apply GroupoidAlgebra.of_isIdentity_mul_of_ne (R := K)
          (hid_elem hA₁_cond.1 hA₁_cond.2) (hid_elem hA₂_cond.1 hA₂_cond.2)
        intro hElem
        have hsub : A₁ = A₂ := by
          have := congrArg BirgetRhodesElem.subset hElem
          dsimp [idFiberElem] at this
          exact this
        exact hne hsub.symm
      · intro hnotMem
        exact False.elim (hnotMem hA₁_mem₂)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond₂)]
      apply Finset.sum_eq_zero
      intro A₂ hA₂_mem
      obtain ⟨hA₂_pow, heA₂, hT₂A₂, hU₂A₂⟩ := Finset.mem_filter.mp hA₂_mem
      have hA₂_cond : A₂ ⊆ ranFiber 𝒢 e ∧ e ∈ A₂ := ⟨Finset.mem_powerset.mp hA₂_pow, heA₂⟩
      have hne : A₁ ≠ A₂ := fun heq ↦ hcond₂ (heq ▸ ⟨hT₂A₂, hU₂A₂⟩)
      rw [dite_eq_left_of_eq_true (eq_true hA₁_cond), dite_eq_left_of_eq_true (eq_true hA₂_cond)]
      apply GroupoidAlgebra.of_isIdentity_mul_of_ne (R := K)
        (hid_elem hA₁_cond.1 hA₁_cond.2) (hid_elem hA₂_cond.1 hA₂_cond.2)
      intro hElem
      have hsub : A₁ = A₂ := by
        have := congrArg BirgetRhodesElem.subset hElem
        dsimp [idFiberElem] at this
        exact this
      exact hne hsub
  rw [Finset.sum_congr rfl hcollapse, ← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext A
  simp only [Finset.mem_filter, Finset.union_subset_iff, Finset.mem_union]
  constructor
  · rintro ⟨hpow, ⟨heA, hT₁, hU₁⟩, hT₂, hU₂⟩
    refine ⟨hpow, heA, ⟨hT₁, hT₂⟩, fun k hk ↦ ?_⟩
    rcases hk with hk₁ | hk₂
    · exact hU₁ k hk₁
    · exact hU₂ k hk₂
  · rintro ⟨hpow, heA, ⟨hT₁, hT₂⟩, hU⟩
    exact ⟨hpow, ⟨heA, hT₁, fun k hk ↦ hU k (Or.inl hk)⟩,
      hT₂, fun k hk ↦ hU k (Or.inr hk)⟩

private lemma fiberSubsetSum_mul_sub_partialIdem
    [Fintype (birgetRhodes 𝒢).identities] (K : Type v) [CommRing K]
    {e k : G} (he : 𝒢.IsIdentity e) (hk : k ∈ ranFiber 𝒢 e) (T U : Finset G) :
    fiberSubsetSum 𝒢 K he T U *
        (birgetRhodesRep 𝒢 K e - partialIdem 𝒢 (birgetRhodesRep 𝒢 K) k) =
      fiberSubsetSum 𝒢 K he T (insert k U) := by
  classical
  rw [mul_sub, ← fiberSubsetSum_empty_empty 𝒢 K he,
    partialIdem_birgetRhodesRep_eq_fiberSubsetSum 𝒢 K he hk,
    fiberSubsetSum_mul_fiberSubsetSum, fiberSubsetSum_mul_fiberSubsetSum,
    Finset.union_empty, Finset.union_empty]
  have hsub : fiberSubsetSum 𝒢 K he (T ∪ {k}) U + fiberSubsetSum 𝒢 K he T (insert k U) =
      fiberSubsetSum 𝒢 K he T U := by
    rw [fiberSubsetSum, fiberSubsetSum, fiberSubsetSum, ← Finset.sum_union_inter]
    have hdisj :
        Disjoint
          ((ranFiber 𝒢 e).powerset.filter (fun A ↦ e ∈ A ∧ T ∪ {k} ⊆ A ∧ ∀ x ∈ U, x ∉ A))
          ((ranFiber 𝒢 e).powerset.filter (fun A ↦ e ∈ A ∧ T ⊆ A ∧ ∀ x ∈ insert k U, x ∉ A)) := by
      rw [Finset.disjoint_left]
      intro A h1 h2
      obtain ⟨_, _, hTk, _⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, _, _, hkU⟩ := Finset.mem_filter.mp h2
      have hkA : k ∈ A := hTk (Finset.mem_union_right T (Finset.mem_singleton_self k))
      exact hkU k (Finset.mem_insert_self k U) hkA
    have hunion :
        ((ranFiber 𝒢 e).powerset.filter (fun A ↦ e ∈ A ∧ T ∪ {k} ⊆ A ∧ ∀ x ∈ U, x ∉ A)) ∪
          ((ranFiber 𝒢 e).powerset.filter (fun A ↦ e ∈ A ∧ T ⊆ A ∧ ∀ x ∈ insert k U, x ∉ A)) =
        (ranFiber 𝒢 e).powerset.filter (fun A ↦ e ∈ A ∧ T ⊆ A ∧ ∀ x ∈ U, x ∉ A) := by
      ext A
      simp only [Finset.mem_union, Finset.mem_filter, Finset.union_subset_iff,
        Finset.singleton_subset_iff, Finset.mem_insert]
      constructor
      · rintro (⟨hpow, heA, ⟨hT, _⟩, hU⟩ | ⟨hpow, heA, hT, hU⟩)
        · exact ⟨hpow, heA, hT, hU⟩
        · exact ⟨hpow, heA, hT, fun x hx ↦ hU x (Or.inr hx)⟩
      · rintro ⟨hpow, heA, hT, hU⟩
        by_cases hkA : k ∈ A
        · exact Or.inl ⟨hpow, heA, ⟨hT, hkA⟩, hU⟩
        · refine Or.inr ⟨hpow, heA, hT, fun x hx ↦ ?_⟩
          rcases hx with rfl | hxU
          · exact hkA
          · exact hU x hxU
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.sum_empty, add_zero, hunion]
  exact (eq_sub_of_add_eq' hsub).symm

private lemma fiberProjector_birgetRhodesRep_eq_of
    [Fintype 𝒢.identities] [Fintype (birgetRhodes 𝒢).identities] (K : Type v) [CommRing K]
    {e : G} (he : 𝒢.IsIdentity e) {S : Finset G} (hS : S ⊆ ranFiber 𝒢 e) (heS : e ∈ S) :
    fiberProjector 𝒢 (birgetRhodesRep 𝒢 K) (isPartialRep_birgetRhodesRep 𝒢 K) he S hS =
      GroupoidAlgebra.of (birgetRhodes 𝒢) K (idFiberElem 𝒢 he hS heS) := by
  classical
  have he_ran : e ∈ ranFiber 𝒢 e := (mem_ranFiber_iff 𝒢).mpr rfl
  have hprod1 :
      S.noncommProd (partialIdem 𝒢 (birgetRhodesRep 𝒢 K))
          ((pairwise_commute_partialIdem (isPartialRep_birgetRhodesRep 𝒢 K) e).mono hS) =
        fiberSubsetSum 𝒢 K he S ∅ := by
    have hins : insert e (S.erase e) = S := Finset.insert_erase heS
    have hnotMem : e ∉ S.erase e := Finset.notMem_erase e S
    have hS_step :
        S.noncommProd (partialIdem 𝒢 (birgetRhodesRep 𝒢 K))
            ((pairwise_commute_partialIdem (isPartialRep_birgetRhodesRep 𝒢 K) e).mono hS) =
          partialIdem 𝒢 (birgetRhodesRep 𝒢 K) e *
            (S.erase e).noncommProd (partialIdem 𝒢 (birgetRhodesRep 𝒢 K))
              ((pairwise_commute_partialIdem (isPartialRep_birgetRhodesRep 𝒢 K) e).mono
                ((Finset.erase_subset e S).trans hS)) :=
      (Finset.noncommProd_congr hins.symm (fun _ _ ↦ rfl) _).trans
        (Finset.noncommProd_insert_of_notMem _ _ _ _ hnotMem)
    rw [hS_step, partialIdem_birgetRhodesRep_eq_fiberSubsetSum 𝒢 K he he_ran]
    have hind : ∀ (T T₀ : Finset G) (hT : T ⊆ ranFiber 𝒢 e),
        fiberSubsetSum 𝒢 K he T₀ ∅ *
          T.noncommProd (partialIdem 𝒢 (birgetRhodesRep 𝒢 K))
            ((pairwise_commute_partialIdem (isPartialRep_birgetRhodesRep 𝒢 K) e).mono
              (Finset.coe_subset.mpr hT)) =
        fiberSubsetSum 𝒢 K he (T₀ ∪ T) ∅ := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro T₀ _
        rw [Finset.noncommProd_empty, mul_one, Finset.union_empty]
      | @insert a T ha ih =>
        intro T₀ hT
        have ha_ran : a ∈ ranFiber 𝒢 e := hT (Finset.mem_insert_self a T)
        have hT_sub : T ⊆ ranFiber 𝒢 e := fun x hx ↦ hT (Finset.mem_insert_of_mem hx)
        have hT_eq :
            ∀ (c : (T : Set G).Pairwise
                (Function.onFun Commute (partialIdem 𝒢 (birgetRhodesRep 𝒢 K)))),
              T.noncommProd (partialIdem 𝒢 (birgetRhodesRep 𝒢 K)) c =
                T.noncommProd (partialIdem 𝒢 (birgetRhodesRep 𝒢 K))
                  ((pairwise_commute_partialIdem (isPartialRep_birgetRhodesRep 𝒢 K) e).mono
                    (Finset.coe_subset.mpr hT_sub)) :=
          fun _ ↦ Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) _
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ← _root_.mul_assoc, hT_eq,
          partialIdem_birgetRhodesRep_eq_fiberSubsetSum 𝒢 K he ha_ran,
          fiberSubsetSum_mul_fiberSubsetSum, Finset.empty_union, ih (T₀ ∪ {a}) hT_sub]
        congr 1
        ext x
        simp [or_comm]
    rw [hind (S.erase e) {e} ((Finset.erase_subset e S).trans hS), Finset.singleton_union, hins]
  have hprod2 : ∀ (U U₀ : Finset G) (hU : U ⊆ ranFiber 𝒢 e),
      fiberSubsetSum 𝒢 K he S U₀ *
        U.noncommProd (fun k ↦ birgetRhodesRep 𝒢 K e - partialIdem 𝒢 (birgetRhodesRep 𝒢 K) k)
          ((pairwise_commute_sub_partialIdem (isPartialRep_birgetRhodesRep 𝒢 K) he).mono
            (Finset.coe_subset.mpr hU)) =
      fiberSubsetSum 𝒢 K he S (U₀ ∪ U) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro U₀ _
      rw [Finset.noncommProd_empty, mul_one, Finset.union_empty]
    | @insert a U ha ih =>
      intro U₀ hU
      have ha_ran : a ∈ ranFiber 𝒢 e := hU (Finset.mem_insert_self a U)
      have hU_sub : U ⊆ ranFiber 𝒢 e := fun x hx ↦ hU (Finset.mem_insert_of_mem hx)
      have hU_eq :
          ∀ (c : (U : Set G).Pairwise
              (Function.onFun Commute
                (fun k ↦ birgetRhodesRep 𝒢 K e - partialIdem 𝒢 (birgetRhodesRep 𝒢 K) k))),
            U.noncommProd
                (fun k ↦ birgetRhodesRep 𝒢 K e - partialIdem 𝒢 (birgetRhodesRep 𝒢 K) k) c =
              U.noncommProd
                (fun k ↦ birgetRhodesRep 𝒢 K e - partialIdem 𝒢 (birgetRhodesRep 𝒢 K) k)
                ((pairwise_commute_sub_partialIdem (isPartialRep_birgetRhodesRep 𝒢 K) he).mono
                  (Finset.coe_subset.mpr hU_sub)) :=
        fun _ ↦ Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) _
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ← _root_.mul_assoc, hU_eq,
        fiberSubsetSum_mul_sub_partialIdem 𝒢 K he ha_ran S U₀, ih (insert a U₀) hU_sub]
      congr 1
      ext x
      simp [or_comm]
  rw [fiberProjector_def, hprod1, hprod2 (ranFiber 𝒢 e \ S) ∅ Finset.sdiff_subset,
    Finset.empty_union, fiberSubsetSum]
  have hfilt :
      (ranFiber 𝒢 e).powerset.filter
          (fun A ↦ e ∈ A ∧ S ⊆ A ∧ ∀ k ∈ ranFiber 𝒢 e \ S, k ∉ A) = {S} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hA_sub, _, hSA, hcompl⟩
      apply Finset.Subset.antisymm _ hSA
      intro x hxA
      by_contra hxS
      exact hcompl x ⟨hA_sub hxA, hxS⟩ hxA
    · rintro rfl
      exact ⟨hS, heS, Finset.Subset.rfl, fun k hk hkS ↦ hk.2 hkS⟩
  rw [hfilt, Finset.sum_singleton, dite_eq_left_of_eq_true (eq_true ⟨hS, heS⟩)]

/-- Exact generator identity in `GroupoidAlgebra K (birgetRhodes 𝒢)`: every basis element `[x]`
is recovered from `λ` and the fiber projectors via `[x] = λ(x.mor) P_{x.subset}(λ)`
(`arXiv:2304.00191`, `main.tex:380`). -/
theorem basis_eq_birgetRhodesRep_mul_fiberProjector
    [Fintype 𝒢.identities] [Fintype (birgetRhodes 𝒢).identities] (K : Type v) [CommRing K]
    (x : BirgetRhodesElem 𝒢) :
    GroupoidAlgebra.of (birgetRhodes 𝒢) K x =
      birgetRhodesRep 𝒢 K x.mor *
        fiberProjector 𝒢 (birgetRhodesRep 𝒢 K) (isPartialRep_birgetRhodesRep 𝒢 K)
          (𝒢.isIdentity_dom x.mor) x.subset
          (x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset) := by
  classical
  have hS : x.subset ⊆ ranFiber 𝒢 (𝒢.dom x.mor) :=
    x.subset_domFiber.trans (domFiber_eq_ranFiber_dom 𝒢 x.mor).subset
  have heS : 𝒢.dom x.mor ∈ x.subset := x.dom_mem
  rw [fiberProjector_birgetRhodesRep_eq_of 𝒢 K (𝒢.isIdentity_dom x.mor) hS heS,
    birgetRhodesRep_def, Finset.sum_mul]
  symm
  refine (Finset.sum_eq_single x ?_ ?_).trans ?_
  · intro y hy hne
    have hym : y.mor = x.mor :=
      ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hy).2
    apply GroupoidAlgebra.of_mul_of_not_comp
    intro hc
    apply hne
    have hsub : y.subset = leftMulSet 𝒢 (𝒢.dom x.mor) x.subset := (birgetRhodes_comp_iff.mp hc).2
    rw [leftMulSet_dom_of_subset 𝒢 x.subset_domFiber] at hsub
    exact BirgetRhodesElem.ext hsub hym
  · intro hnotMem
    exact False.elim (hnotMem
      ((@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr
        ⟨Finset.mem_univ _, rfl⟩))
  · have hcomp : (birgetRhodes 𝒢).Comp x (idFiberElem 𝒢 (𝒢.isIdentity_dom x.mor) hS heS) := by
      refine birgetRhodes_comp_iff.mpr ⟨𝒢.comp_dom x.mor, ?_⟩
      dsimp [idFiberElem]
      exact (leftMulSet_dom_of_subset 𝒢 x.subset_domFiber).symm
    rw [GroupoidAlgebra.of_mul_of_comp hcomp, birgetRhodes_mul]
    congr 1
    ext1
    · rfl
    · simp only [BirgetRhodesElem.mulElem, idFiberElem, 𝒢.mul_dom]

private lemma algHom_map_noncommProd {K₁ A₁ B₁ : Type*} [CommRing K₁]
    [Ring A₁] [Algebra K₁ A₁] [Ring B₁] [Algebra K₁ B₁] (φ : A₁ →ₐ[K₁] B₁)
    {ι : Type*} (s : Finset ι) (f : ι → A₁)
    (comm : (s : Set ι).Pairwise (Function.onFun Commute f)) :
    φ (s.noncommProd f comm) =
      s.noncommProd (fun i ↦ φ (f i)) (comm.imp fun _ _ h ↦ h.map φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha, map_mul, ih]

/-- Uniqueness of the algebra extension along `λ`: any unital `K`-algebra homomorphism
`φ : GroupoidAlgebra K (birgetRhodes 𝒢) →ₐ[K] A` satisfying `φ ∘ λ = π` equals
`birgetRhodesLift 𝒢 K hπ`. -/
theorem birgetRhodesLift_unique
    [Fintype 𝒢.identities] [Fintype (birgetRhodes 𝒢).identities]
    (K : Type v) [CommRing K]
    {A : Type w} [Ring A] [Algebra K A] {π : G → A} (hπ : IsPartialRep 𝒢 π)
    (φ : GroupoidAlgebra K (birgetRhodes 𝒢) →ₐ[K] A)
    (hφ : ∀ g : G, φ (birgetRhodesRep 𝒢 K g) = π g) :
    φ = birgetRhodesLift 𝒢 K hπ := by
  apply GroupoidAlgebra.algHom_ext
  intro x
  rw [birgetRhodesLift_of, basis_eq_birgetRhodesRep_mul_fiberProjector 𝒢 K x, map_mul, hφ x.mor]
  dsimp [birgetRhodesBaseMap]
  congr 1
  have hidem : ∀ k : G, φ (partialIdem 𝒢 (birgetRhodesRep 𝒢 K) k) = partialIdem 𝒢 π k := by
    intro k
    rw [partialIdem_def, partialIdem_def, map_mul, hφ k, hφ (𝒢.inv k)]
  rw [fiberProjector_def, fiberProjector_def, map_mul]
  congr 1
  · rw [algHom_map_noncommProd]
    exact Finset.noncommProd_congr rfl (fun k _ ↦ hidem k) _
  · rw [algHom_map_noncommProd]
    exact Finset.noncommProd_congr rfl (fun k _ ↦ by rw [map_sub, hφ (𝒢.dom x.mor), hidem k]) _

/-- Bijection between partial groupoid representations of `𝒢` on `A` and unital `K`-algebra
homomorphisms `GroupoidAlgebra K (birgetRhodes 𝒢) →ₐ[K] A`. -/
noncomputable def partialRepEquivBirgetRhodesAlgHom
    [Fintype 𝒢.identities] [Fintype (birgetRhodes 𝒢).identities]
    (K : Type v) [CommRing K]
    (A : Type w) [Ring A] [Algebra K A] :
    PartialRep 𝒢 A ≃ (GroupoidAlgebra K (birgetRhodes 𝒢) →ₐ[K] A) where
  toFun π := birgetRhodesLift 𝒢 K π.isPartialRep
  invFun φ :=
    ⟨fun g ↦ φ (birgetRhodesRep 𝒢 K g),
      (isPartialRep_birgetRhodesRep 𝒢 K).ringHom_comp φ.toRingHom⟩
  left_inv π := by
    ext g
    exact birgetRhodesLift_comp_birgetRhodesRep 𝒢 K π.isPartialRep g
  right_inv φ := by
    symm
    exact birgetRhodesLift_unique 𝒢 K
      ((isPartialRep_birgetRhodesRep 𝒢 K).ringHom_comp φ.toRingHom) φ (fun _ ↦ rfl)

/-- Canonical `K`-algebra isomorphism `K𝒢^{BR} ≃ₐ[K] K_{par}(𝒢)` between the groupoid algebra of
the Birget–Rhodes expansion and the partial groupoid algebra. -/
noncomputable def birgetRhodesAlgEquivPartialGroupoidAlgebra
    [Fintype 𝒢.identities] [Fintype (birgetRhodes 𝒢).identities]
    (K : Type v) [CommRing K] :
    GroupoidAlgebra K (birgetRhodes 𝒢) ≃ₐ[K] PartialGroupoidAlgebra K 𝒢 :=
  AlgEquiv.ofAlgHom
    (birgetRhodesLift 𝒢 K (PartialGroupoidAlgebra.isPartialRep_gen K 𝒢))
    (PartialGroupoidAlgebra.lift K 𝒢 (birgetRhodesRep 𝒢 K) (isPartialRep_birgetRhodesRep 𝒢 K))
    (by
      apply PartialGroupoidAlgebra.algHom_ext
      intro g
      rw [AlgHom.comp_apply, AlgHom.id_apply, PartialGroupoidAlgebra.lift_gen,
        birgetRhodesLift_comp_birgetRhodesRep])
    (by
      refine (birgetRhodesLift_unique 𝒢 K (isPartialRep_birgetRhodesRep 𝒢 K)
        ((PartialGroupoidAlgebra.lift K 𝒢 (birgetRhodesRep 𝒢 K)
          (isPartialRep_birgetRhodesRep 𝒢 K)).comp
          (birgetRhodesLift 𝒢 K (PartialGroupoidAlgebra.isPartialRep_gen K 𝒢)))
        (fun g ↦ by
          rw [AlgHom.comp_apply, birgetRhodesLift_comp_birgetRhodesRep,
            PartialGroupoidAlgebra.lift_gen])).trans ?_
      exact (birgetRhodesLift_unique 𝒢 K (isPartialRep_birgetRhodesRep 𝒢 K)
        (AlgHom.id K (GroupoidAlgebra K (birgetRhodes 𝒢))) (fun _ ↦ rfl)).symm)

end UniquenessAndEquiv

section CatGroupoidCorollary

/-- Specialization of the Birget–Rhodes partial-groupoid-algebra isomorphism to a finite
category-theoretic groupoid `CategoryTheory.Groupoid C`. -/
noncomputable def catGroupoidBirgetRhodesAlgEquiv
    (C : Type u) [CategoryTheory.Groupoid C]
    [Fintype (Σ a b : C, a ⟶ b)]
    [Fintype (PartialGroupoid.ofCatGroupoid C).identities]
    [Fintype (birgetRhodes (PartialGroupoid.ofCatGroupoid C)).identities]
    [DecidableEq (Σ a b : C, a ⟶ b)]
    (K : Type v) [CommRing K] :
    GroupoidAlgebra K (birgetRhodes (PartialGroupoid.ofCatGroupoid C)) ≃ₐ[K]
      PartialGroupoidAlgebra K (PartialGroupoid.ofCatGroupoid C) :=
  birgetRhodesAlgEquivPartialGroupoidAlgebra (PartialGroupoid.ofCatGroupoid C) K

end CatGroupoidCorollary

section Example25

/-- Dimension check for the pair groupoid component: `(Pair Bool)^{BR}` has `6` elements. -/
theorem card_birgetRhodes_pair_bool :
    Fintype.card (BirgetRhodesElem (PartialGroupoid.pair Bool)) = 6 := by
  classical
  let 𝒢 := PartialGroupoid.pair Bool
  rw [← Finset.card_univ]
  have hcard : (Finset.univ : Finset (BirgetRhodesElem 𝒢)).card =
      ((Finset.univ : Finset (Finset (Bool × Bool) × (Bool × Bool))).filter
        (fun p ↦ (∀ x ∈ p.1, x.2 = p.2.1) ∧ (p.2.1, p.2.1) ∈ p.1 ∧ (p.2.2, p.2.1) ∈ p.1)).card := by
    refine Finset.card_bij
      (fun x _ ↦ (x.subset, x.mor))
      (fun x _ ↦ by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro a ha
          have ha' := (mem_domFiber_iff 𝒢).mp (x.subset_domFiber ha)
          simp only [𝒢, PartialGroupoid.pair_ran, PartialGroupoid.pair_dom, Prod.mk.injEq] at ha'
          exact ha'.1
        · simpa [𝒢] using x.dom_mem
        · simpa [𝒢] using x.inv_mem)
      (fun x₁ _ x₂ _ h ↦ BirgetRhodesElem.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
      (fun p hp ↦ by
        obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hp
        refine ⟨⟨p.1, p.2, ?_, ?_, ?_⟩, Finset.mem_univ _, rfl⟩
        · intro a ha
          rw [mem_domFiber_iff]
          simp [𝒢, h1 a ha]
        · simpa [𝒢] using h2
        · simpa [𝒢] using h3)
  rw [hcard]
  decide

/-- Dimension check for the cyclic group component: `(Z_2)^{BR}` has `3` elements (giving
`6 + 3 = 9` for `Pair Bool ⊔ Z_2`). -/
theorem card_birgetRhodes_zmod2 :
    let _ : Fintype (Multiplicative (ZMod 2)) :=
      Fintype.ofEquiv (ZMod 2) Multiplicative.toAdd.symm
    Fintype.card (BirgetRhodesElem (PartialGroupoid.ofGroup (Multiplicative (ZMod 2)))) = 3 := by
  intro _
  classical
  let _ : Fintype (Multiplicative (ZMod 2)) :=
    Fintype.ofEquiv (ZMod 2) Multiplicative.toAdd.symm
  let 𝒢 := PartialGroupoid.ofGroup (Multiplicative (ZMod 2))
  rw [← Finset.card_univ]
  have hcard : (Finset.univ : Finset (BirgetRhodesElem 𝒢)).card =
      ((Finset.univ : Finset (Finset (Multiplicative (ZMod 2)) × Multiplicative (ZMod 2))).filter
        (fun p ↦ (1 : Multiplicative (ZMod 2)) ∈ p.1 ∧ p.2⁻¹ ∈ p.1)).card := by
    refine Finset.card_bij
      (fun x _ ↦ (x.subset, x.mor))
      (fun x _ ↦ by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa [𝒢] using x.dom_mem, by simpa [𝒢] using x.inv_mem⟩)
      (fun x₁ _ x₂ _ h ↦ BirgetRhodesElem.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
      (fun p hp ↦ by
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
        refine ⟨⟨p.1, p.2, ?_, by simpa [𝒢] using h1, by simpa [𝒢] using h2⟩,
          Finset.mem_univ _, rfl⟩
        intro a _
        simp [𝒢, mem_domFiber_iff])
  rw [hcard]
  decide

end Example25

end Papers.arxiv_2304_00191
