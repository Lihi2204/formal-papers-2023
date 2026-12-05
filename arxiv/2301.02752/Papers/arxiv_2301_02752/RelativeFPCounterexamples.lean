module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipp D. Denissov, "Finite normal
   subgroups of strongly verbally closed groups", arXiv:2301.02752,
   https://arxiv.org/abs/2301.02752, DOI: https://doi.org/10.1515/jgth-2023-0015. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Equations.VerballyClosed.Basic
public import PaperLib.GroupTheory.Nilpotent.LocallyNilpotent
public import PaperLib.GroupTheory.Presentation.Relative.Basic
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.ZMod.Defs

import PaperLib.GroupTheory.Equations.VerballyClosed.Abelian
import PaperLib.GroupTheory.Equations.VerballyClosed.Witnesses
import PaperLib.GroupTheory.Presentation.Basic
import Mathlib.GroupTheory.Perm.Fin
import Papers.arxiv_2301_02752.RelativePresentations
import TauCeti.GroupTheory.PresentedGroup

/-!
# Counterexamples for Unguarded Section 3 Relative Finite Presentability Claims

This module provides formal counterexamples under standard Lean axioms showing the sharpness of
the missing hypotheses in Lemmas 2, 3, and 5 of Section 3 of Filipp D. Denissov, *Finite normal
subgroups of strongly verbally closed groups* (`arXiv:2301.02752`, submitted 2023-01-06; explicit
`vN` version suffix absent in `NOTICE`; `main.tex`, lines 313–381
and 449–459):

1. **Sharpness of `[Group.FG H]` in Lemma 2 (`lem2_not_fg_counterexample`,
   `lem2_without_fg_counterexample`)**:
   for `H = Multiplicative (DirectSum ℕ (fun _ ↦ ZMod 2))` and finite normal `N = 1 × ZMod 3` in
   `G = H × ZMod 3`, the quotient image is `⊤`, yet `MonoidHom.inl H N₀` is not finitely presented
   over (and no presentation of `G` is unpointedly finitely presented over any presentation of `H`).
2. **Sharpness of pointedness in Lemma 3 (`lem3_unpointed_counterexample`)**:
   using `Subgroup.finitelySupportedPi (fun k : ℕ ↦ Multiplicative (ZMod (2 ^ (k + 1))))` and an
   Eilenberg swindle `swindleSubgroup ≤ swindleAmbient`, `swindleSubgroup` is abstractly isomorphic
   to `swindleAmbient` (hence unpointedly finitely presented over with `0` extra generators and
   relators) and relatively algebraically closed in it, yet is neither a retract nor pointedly
   finitely presented over.
3. **Sharpness of `[Group.FG H]` in Lemma 5 (`lem5_not_fg_counterexample_unpointed`,
   `lem5_not_fg_counterexample`)**:
   for `H = Multiplicative (DirectSum ℕ (fun _ ↦ ZMod 2)) × Multiplicative (ZMod 3)`,
   `L = ⊥.prod ⊤`, and `Q = Subgroup.fiberedProduct L 2`, `L` is finite normal in `H`, yet
   `diagHom L 2` is not finitely presented over in either the pointed or the unpointed sense.

## Main declarations

All declarations live inside `namespace Papers.arxiv_2301_02752`:

* `lem2_not_fg_counterexample`, `lem2_without_fg_counterexample`
* `swindleAmbient`, `swindleSubgroup`, `swindleSubgroup_def`, `mem_swindleSubgroup_iff`,
  `lem3_unpointed_counterexample`
* `lem5_not_fg_counterexample_unpointed`, `lem5_not_fg_counterexample`

## Source correspondence

* `main.tex`, Section 3:
  - Lemma 2 (lines 335–337): `lem2_not_fg_counterexample`, `lem2_without_fg_counterexample`.
  - Lemma 3 (lines 361–363): `lem3_unpointed_counterexample`.
  - Lemma 5 (lines 449–451): `lem5_not_fg_counterexample_unpointed`, `lem5_not_fg_counterexample`.

## Formalization Notes

Documents formal counterexamples for Lemmas 2, 3, and 5 of `arXiv:2301.02752`; see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2301_02752

universe u v

/-! ### 1. Shared Finite-Support and Permutation Helpers -/

section SharedHelpers

private abbrev ElemAbelianTwo : Type := Multiplicative (DirectSum ℕ fun _ : ℕ ↦ ZMod 2)
private abbrev CyclicThree : Type := Multiplicative (ZMod 3)

private lemma exists_finset_freeGroup_support {α : Type*} (w : FreeGroup α) :
    ∃ F : Finset α, ∀ (G : Type*) [Group G] (f₁ f₂ : α → G),
      (∀ a ∈ F, f₁ a = f₂ a) → FreeGroup.lift f₁ w = FreeGroup.lift f₂ w := by
  classical
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅, fun _ _ _ _ _ ↦ by simp⟩
  | of a => exact ⟨{a}, fun _ _ f₁ f₂ h ↦ by simpa using h a (Finset.mem_singleton_self a)⟩
  | inv_of a => exact ⟨{a}, fun _ _ f₁ f₂ h ↦ by simp [h a (Finset.mem_singleton_self a)]⟩
  | mul u v hu hv =>
    obtain ⟨F₁, hF₁⟩ := hu
    obtain ⟨F₂, hF₂⟩ := hv
    exact ⟨F₁ ∪ F₂, fun G _ f₁ f₂ h ↦ by
      rw [map_mul, map_mul,
        hF₁ G f₁ f₂ (fun a ha ↦ h a (Finset.mem_union_left F₂ ha)),
        hF₂ G f₁ f₂ (fun a ha ↦ h a (Finset.mem_union_right F₁ ha))]⟩

private lemma exists_coord_zero_directSum (F : Finset ElemAbelianTwo) :
    ∃ k : ℕ, ∀ x ∈ F, (Multiplicative.toAdd x) k = 0 := by
  classical
  let supp : Finset ℕ := F.biUnion fun x ↦ (Multiplicative.toAdd x).support
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset supp
  exact ⟨k, fun x hx ↦ by_contra fun hne ↦
    hk (Finset.mem_biUnion.mpr ⟨x, hx, DFinsupp.mem_support_iff.mpr hne⟩)⟩

private def directSumEvalHom {M : Type*} [AddCommMonoid M] (k : ℕ) :
    DirectSum ℕ (fun _ : ℕ ↦ M) →+ M where
  toFun d := d k
  map_zero' := rfl
  map_add' _ _ := rfl

private def directSumCoordHom (k : ℕ) : ElemAbelianTwo →* Multiplicative (ZMod 2) :=
  (directSumEvalHom (M := ZMod 2) k).toMultiplicative

private lemma directSumCoordHom_apply (k : ℕ) (x : ElemAbelianTwo) :
    directSumCoordHom k x = Multiplicative.ofAdd ((Multiplicative.toAdd x) k) :=
  rfl

private def zmodTwoToPermThree : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3) where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else Equiv.swap 0 1
  map_one' := by simp
  map_mul' x y := by
    have ha : ∀ a b : ZMod 2,
        (if a + b = 0 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 0 1) =
        (if a = 0 then 1 else Equiv.swap 0 1) * (if b = 0 then 1 else Equiv.swap 0 1) := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    simpa [toAdd_mul] using ha (Multiplicative.toAdd x) (Multiplicative.toAdd y)

private def zmodThreeToPermThree : CyclicThree →* Equiv.Perm (Fin 3) where
  toFun x := (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hmul : ∀ a b : ZMod 3, c ^ (a + b).val = c ^ a.val * c ^ b.val := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    simpa [c, toAdd_mul] using hmul (Multiplicative.toAdd x) (Multiplicative.toAdd y)

end SharedHelpers

/-! ### 2. Sharpness of `[Group.FG H]` in Lemma 2 (`main.tex`, lines 335–337) -/

section Lemma2Counterexample

private theorem not_isFinitelyPresentedOverPresentation_directSumZModTwo_zmodThree
    {X : Type u} {Y : Type v} {R : Set (FreeGroup X)} {S : Set (FreeGroup Y)}
    (eG : PresentedGroup R ≃*
      (Multiplicative (DirectSum ℕ fun _ : ℕ ↦ ZMod 2) × Multiplicative (ZMod 3)))
    (eH : PresentedGroup S ≃* Multiplicative (DirectSum ℕ fun _ : ℕ ↦ ZMod 2)) :
    ¬ PresentedGroup.IsFinitelyPresentedOverPresentation R S := by
  classical
  intro hfp
  obtain ⟨m, B, hBfin, ⟨eExt⟩⟩ :=
    PresentedGroup.isFinitelyPresentedOverPresentation_iff.mp hfp
  let T : Set (FreeGroup (Y ⊕ Fin m)) := (FreeGroup.map Sum.inl '' S) ∪ B
  let e : PresentedGroup T ≃* ElemAbelianTwo × CyclicThree := eExt.symm.trans eG
  choose suppB hsuppB using fun b : FreeGroup (Y ⊕ Fin m) ↦ exists_finset_freeGroup_support b
  let U : Finset (Y ⊕ Fin m) := hBfin.toFinset.biUnion suppB
  let FY : Finset ElemAbelianTwo :=
    U.biUnion fun s ↦ match s with
      | Sum.inl y => {eH (PresentedGroup.of y)}
      | Sum.inr _ => ∅
  obtain ⟨k, hk⟩ := exists_coord_zero_directSum FY
  let χ : ElemAbelianTwo →* Equiv.Perm (Fin 3) := zmodTwoToPermThree.comp (directSumCoordHom k)
  let σ : ElemAbelianTwo × CyclicThree →* Equiv.Perm (Fin 3) :=
    zmodThreeToPermThree.comp (MonoidHom.snd ElemAbelianTwo CyclicThree)
  let gMap : Y ⊕ Fin m → Equiv.Perm (Fin 3) :=
    Sum.elim (fun y ↦ χ (eH (PresentedGroup.of y)))
      (fun i ↦ σ (e (PresentedGroup.of (Sum.inr i))))
  let gMap0 : Y ⊕ Fin m → Equiv.Perm (Fin 3) :=
    fun s ↦ σ (e (PresentedGroup.of s))
  have hH_snd_one : ∀ y : Y, (e (PresentedGroup.of (Sum.inl y))).2 = 1 := by
    intro y
    let jS : PresentedGroup S →* PresentedGroup T :=
      PresentedGroup.map (FreeGroup.map Sum.inl) fun s hs ↦ Or.inl ⟨s, hs, rfl⟩
    let φ : ElemAbelianTwo →* CyclicThree :=
      (MonoidHom.snd ElemAbelianTwo CyclicThree).comp
        (e.toMonoidHom.comp (jS.comp eH.symm.toMonoidHom))
    have hord2 : ∀ x : ElemAbelianTwo, x ^ (2 : ℕ) = 1 := fun x ↦ by
      apply Multiplicative.toAdd.injective
      ext n
      rw [toAdd_pow, toAdd_one, two_nsmul, DirectSum.add_apply, DirectSum.zero_apply]
      have h2z : ∀ z : ZMod 2, z + z = 0 := by intro z; fin_cases z <;> decide
      exact h2z _
    have h2 : (φ (eH (PresentedGroup.of y))) ^ (2 : ℕ) = 1 := by
      rw [← map_pow, hord2, map_one]
    have h3 : (φ (eH (PresentedGroup.of y))) ^ (3 : ℕ) = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      have h3z : ∀ z : ZMod 3, (3 : ℕ) • z = 0 := by intro z; fin_cases z <;> decide
      exact h3z _
    have h1 : φ (eH (PresentedGroup.of y)) = 1 := by
      have hpow : (φ (eH (PresentedGroup.of y))) ^ (3 : ℕ) =
          (φ (eH (PresentedGroup.of y))) ^ (2 : ℕ) * φ (eH (PresentedGroup.of y)) := by
        rw [pow_succ]
      rw [h3, h2, one_mul] at hpow
      exact hpow.symm
    have hjs : jS (PresentedGroup.of y) = PresentedGroup.of (Sum.inl y) := rfl
    simpa [φ, hjs] using h1
  have hgMap_eq_on_U : ∀ s ∈ U, gMap s = gMap0 s := by
    intro s hs
    cases s with
    | inl y =>
      have hyFY : eH (PresentedGroup.of y) ∈ FY :=
        Finset.mem_biUnion.mpr ⟨Sum.inl y, hs, Finset.mem_singleton_self _⟩
      have hky : (Multiplicative.toAdd (eH (PresentedGroup.of y))) k = 0 := hk _ hyFY
      have hχ1 : χ (eH (PresentedGroup.of y)) = 1 := by
        simp [χ, directSumCoordHom_apply, zmodTwoToPermThree, hky]
      have hσ1 : σ (e (PresentedGroup.of (Sum.inl y))) = 1 := by
        simp [σ, hH_snd_one y]
      simp [gMap, gMap0, hχ1, hσ1]
    | inr i => rfl
  have hrel : ∀ r ∈ T, FreeGroup.lift gMap r = 1 := by
    rintro r (⟨s, hs, rfl⟩ | hb)
    · have hcomp : (FreeGroup.lift gMap).comp (FreeGroup.map Sum.inl) =
          χ.comp (eH.toMonoidHom.comp (PresentedGroup.mk S)) :=
        FreeGroup.ext_hom _ _ fun y ↦ by simp [gMap, PresentedGroup.of]
      rw [show FreeGroup.lift gMap (FreeGroup.map Sum.inl s) =
          ((FreeGroup.lift gMap).comp (FreeGroup.map Sum.inl)) s from rfl,
        hcomp, MonoidHom.comp_apply, MonoidHom.comp_apply,
        show (eH.toMonoidHom.comp (PresentedGroup.mk S)) s = eH (PresentedGroup.mk S s) from rfl,
        PresentedGroup.one_of_mem hs, map_one, map_one, map_one]
    · have hsub : suppB r ⊆ U := Finset.subset_biUnion_of_mem suppB (hBfin.mem_toFinset.mpr hb)
      rw [hsuppB r (Equiv.Perm (Fin 3)) gMap gMap0 (fun s hs ↦ hgMap_eq_on_U s (hsub hs))]
      have hcomp0 : FreeGroup.lift gMap0 = σ.comp (e.toMonoidHom.comp (PresentedGroup.mk T)) :=
        FreeGroup.ext_hom _ _ fun s ↦ by simp [gMap0, PresentedGroup.of]
      rw [hcomp0, MonoidHom.comp_apply, MonoidHom.comp_apply,
        show (e.toMonoidHom.comp (PresentedGroup.mk T)) r = e (PresentedGroup.mk T r) from rfl,
        PresentedGroup.one_of_mem (Or.inr hb : r ∈ T), map_one, map_one, map_one]
  let Ψ : ElemAbelianTwo × CyclicThree →* Equiv.Perm (Fin 3) :=
    (PresentedGroup.toGroup hrel).comp e.symm.toMonoidHom
  have hswap_mem : Equiv.swap (0 : Fin 3) 1 ∈ Ψ.range := by
    let ek : ElemAbelianTwo := Multiplicative.ofAdd (DirectSum.of (fun _ : ℕ ↦ ZMod 2) k 1)
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective S (eH.symm ek)
    refine ⟨e (PresentedGroup.mk T (FreeGroup.map Sum.inl w)), ?_⟩
    have hcomp : (FreeGroup.lift gMap).comp (FreeGroup.map Sum.inl) =
        χ.comp (eH.toMonoidHom.comp (PresentedGroup.mk S)) :=
      FreeGroup.ext_hom _ _ fun y ↦ by simp [gMap, PresentedGroup.of]
    change PresentedGroup.toGroup hrel
      (e.symm (e (PresentedGroup.mk T (FreeGroup.map Sum.inl w)))) = _
    rw [e.symm_apply_apply, PresentedGroup.toGroup_mk,
      show FreeGroup.lift gMap (FreeGroup.map Sum.inl w) =
        ((FreeGroup.lift gMap).comp (FreeGroup.map Sum.inl)) w from rfl,
      hcomp, MonoidHom.comp_apply, MonoidHom.comp_apply,
      show (eH.toMonoidHom.comp (PresentedGroup.mk S)) w = eH (PresentedGroup.mk S w) from rfl,
      hw, eH.apply_symm_apply]
    have hk1 : (Multiplicative.toAdd ek) k = (1 : ZMod 2) := by simp [ek]
    simp [directSumCoordHom_apply, zmodTwoToPermThree, hk1]
  have hcycle_mem : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ Ψ.range := by
    let target : ElemAbelianTwo × CyclicThree := (1, Multiplicative.ofAdd 1)
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective T (e.symm target)
    have hproj : ∀ u : FreeGroup (Y ⊕ Fin m),
        (e (PresentedGroup.mk T u)).2 =
          FreeGroup.lift (Sum.elim (fun _ ↦ (1 : CyclicThree))
            (fun i ↦ (e (PresentedGroup.of (Sum.inr i))).2)) u := by
      intro u
      have hhom : ((MonoidHom.snd ElemAbelianTwo CyclicThree).comp
            (e.toMonoidHom.comp (PresentedGroup.mk T))) =
          FreeGroup.lift (Sum.elim (fun _ ↦ (1 : CyclicThree))
            (fun i ↦ (e (PresentedGroup.of (Sum.inr i))).2)) := by
        refine FreeGroup.ext_hom _ _ (Sum.rec (fun y ↦ ?_) (fun i ↦ ?_))
        · simpa [PresentedGroup.of] using hH_snd_one y
        · simp [PresentedGroup.of]
      exact DFunLike.congr_fun hhom u
    let f : FreeGroup (Y ⊕ Fin m) →* FreeGroup (Fin m) :=
      FreeGroup.lift (Sum.elim (fun _ ↦ 1) FreeGroup.of)
    have hval_inr : ∀ v : FreeGroup (Fin m),
        Ψ (e (PresentedGroup.mk T (FreeGroup.map Sum.inr v))) =
          zmodThreeToPermThree
            (FreeGroup.lift (fun i ↦ (e (PresentedGroup.of (Sum.inr i))).2) v) := by
      intro v
      change PresentedGroup.toGroup hrel
        (e.symm (e (PresentedGroup.mk T (FreeGroup.map Sum.inr v)))) = _
      rw [e.symm_apply_apply, PresentedGroup.toGroup_mk]
      have hhom : (FreeGroup.lift gMap).comp (FreeGroup.map Sum.inr) =
          zmodThreeToPermThree.comp
            (FreeGroup.lift (fun i ↦ (e (PresentedGroup.of (Sum.inr i))).2)) :=
        FreeGroup.ext_hom _ _ fun i ↦ by simp [gMap, σ]
      exact DFunLike.congr_fun hhom v
    have hcomp_f : (FreeGroup.lift (fun i ↦ (e (PresentedGroup.of (Sum.inr i))).2)).comp f =
        FreeGroup.lift (Sum.elim (fun _ ↦ (1 : CyclicThree))
          (fun i ↦ (e (PresentedGroup.of (Sum.inr i))).2)) :=
      FreeGroup.ext_hom _ _ (Sum.rec (fun _ ↦ by simp [f]) (fun _ ↦ by simp [f]))
    refine ⟨e (PresentedGroup.mk T (FreeGroup.map Sum.inr (f w))), ?_⟩
    rw [hval_inr (f w),
      show FreeGroup.lift (fun i ↦ (e (PresentedGroup.of (Sum.inr i))).2) (f w) =
        ((FreeGroup.lift (fun i ↦ (e (PresentedGroup.of (Sum.inr i))).2)).comp f) w from rfl,
      hcomp_f, ← hproj w, hw, e.apply_symm_apply]
    change (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ (1 : ZMod 3).val = _
    decide
  obtain ⟨x, hx⟩ := hswap_mem
  obtain ⟨y, hy⟩ := hcycle_mem
  have hcomm : Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) =
      (Equiv.swap 0 1 * Equiv.swap 1 2) * Equiv.swap 0 1 := by
    rw [← hy, ← hx, ← map_mul, ← map_mul, mul_comm x y]
  exact (by decide : Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) ≠
    (Equiv.swap 0 1 * Equiv.swap 1 2) * Equiv.swap 0 1) hcomm

/-- For the infinitely generated elementary abelian 2-group
`H = Multiplicative (DirectSum ℕ (fun _ ↦ ZMod 2))`, `N₀ = Multiplicative (ZMod 3)`, and
`G = H × N₀`, the normal subgroup `N = 1 × N₀` is finite and the quotient image of `H × 1` in
`G ⧸ N` equals `⊤` (hence is finitely presented over), yet `MonoidHom.inl H N₀` and its range are
not finitely presented over in the pointed sense, and no presentation of `G` is finitely presented
over any presentation of `H` even in the unpointed sense. -/
theorem lem2_not_fg_counterexample :
    let H := Multiplicative (DirectSum ℕ fun _ : ℕ ↦ ZMod 2)
    let N₀ := Multiplicative (ZMod 3)
    let G := H × N₀
    let Hsub : Subgroup G := (MonoidHom.inl H N₀).range
    let N : Subgroup G := (MonoidHom.inr H N₀).range
    N.Normal ∧ Finite N ∧
      (Hsub.map (QuotientGroup.mk' N)).IsFinitelyPresentedOver ∧
      ¬ (MonoidHom.inl H N₀).IsFinitelyPresentedOver ∧
      ¬ Hsub.IsFinitelyPresentedOver ∧
      (∀ {X : Type u} {Y : Type v} {R : Set (FreeGroup X)} {S : Set (FreeGroup Y)},
        (PresentedGroup R ≃* G) → (PresentedGroup S ≃* H) →
          ¬ PresentedGroup.IsFinitelyPresentedOverPresentation R S) := by
  intro H N₀ G Hsub N
  have hinr_inj : Function.Injective (MonoidHom.inr H N₀) := fun _ _ h ↦ congrArg Prod.snd h
  have hinl_inj : Function.Injective (MonoidHom.inl H N₀) := fun _ _ h ↦ congrArg Prod.fst h
  have hN_fin : Finite N := Finite.of_equiv N₀ (MonoidHom.ofInjective hinr_inj).toEquiv
  have hmap_top : Hsub.map (QuotientGroup.mk' N) = ⊤ := eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨⟨h, n⟩, rfl⟩ := QuotientGroup.mk'_surjective N q
    refine ⟨(h, 1), ⟨h, rfl⟩, ?_⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    exact ⟨n, Prod.ext (by change 1 = h⁻¹ * h; simp) (by change n = 1⁻¹ * n; simp)⟩
  have hnot_inl : ¬ (MonoidHom.inl H N₀).IsFinitelyPresentedOver := fun hfp ↦ by
    let eG : PresentedGroup (Group.mulTableRelators (H × N₀)) ≃* H × N₀ :=
      Group.presentedGroupMulTableEquiv (H × N₀)
    let eH : PresentedGroup (Group.mulTableRelators H) ≃* H :=
      Group.presentedGroupMulTableEquiv H
    exact not_isFinitelyPresentedOverPresentation_directSumZModTwo_zmodThree eG eH
      (hfp.to_isFinitelyPresentedOverPresentation eG eH)
  have hnot_sub : ¬ Hsub.IsFinitelyPresentedOver := fun h ↦
    hnot_inl ((MonoidHom.isFinitelyPresentedOver_iff_range hinl_inj).mpr h)
  exact ⟨inferInstance, hN_fin, hmap_top ▸ Subgroup.isFinitelyPresentedOver_top _,
    hnot_inl, hnot_sub, fun eG eH ↦
      not_isFinitelyPresentedOverPresentation_directSumZModTwo_zmodThree eG eH⟩

/-- Concise form of the `[Group.FG H]`-sharpness counterexample for Lemma 2. -/
theorem lem2_without_fg_counterexample :
    ¬ (MonoidHom.inl (Multiplicative (DirectSum ℕ fun _ : ℕ ↦ ZMod 2))
        (Multiplicative (ZMod 3))).IsFinitelyPresentedOver ∧
      ∀ {X : Type u} {Y : Type v} {R : Set (FreeGroup X)} {S : Set (FreeGroup Y)},
        (PresentedGroup R ≃*
          (Multiplicative (DirectSum ℕ fun _ : ℕ ↦ ZMod 2) × Multiplicative (ZMod 3))) →
        (PresentedGroup S ≃* Multiplicative (DirectSum ℕ fun _ : ℕ ↦ ZMod 2)) →
        ¬ PresentedGroup.IsFinitelyPresentedOverPresentation R S :=
  ⟨lem2_not_fg_counterexample.{u, v}.2.2.2.1,
    fun eG eH ↦ lem2_not_fg_counterexample.{u, v}.2.2.2.2.2 eG eH⟩

end Lemma2Counterexample

/-! ### 3. Sharpness of Pointedness in Lemma 3 (Eilenberg Swindle) -/

section Lemma3Counterexample

private abbrev SwindleA : Type := ∀ k : ℕ, Multiplicative (ZMod (2 ^ (k + 1)))
private abbrev SwindleB : Subgroup SwindleA :=
  Subgroup.finitelySupportedPi (fun k : ℕ ↦ Multiplicative (ZMod (2 ^ (k + 1))))

/-- The Eilenberg-swindle ambient group `A × (⨁ A × ⨁ B)` (written multiplicatively), where
`A = ∀ k : ℕ, Multiplicative (ZMod (2 ^ (k + 1)))` and `B = Subgroup.finitelySupportedPi`. -/
abbrev swindleAmbient : Type :=
  (∀ k : ℕ, Multiplicative (ZMod (2 ^ (k + 1)))) ×
    (Multiplicative (DirectSum ℕ fun _ : ℕ ↦
        Additive (∀ k : ℕ, Multiplicative (ZMod (2 ^ (k + 1))))) ×
     Multiplicative (DirectSum ℕ fun _ : ℕ ↦
        Additive (Subgroup.finitelySupportedPi
          (fun k : ℕ ↦ Multiplicative (ZMod (2 ^ (k + 1)))))))

/-- The swindle subgroup `H := B.prod ⊤ ≤ swindleAmbient`. -/
def swindleSubgroup : Subgroup swindleAmbient :=
  (Subgroup.finitelySupportedPi (fun k : ℕ ↦ Multiplicative (ZMod (2 ^ (k + 1))))).prod ⊤

/-- Definitional unfolding of `swindleSubgroup`. -/
theorem swindleSubgroup_def :
    swindleSubgroup =
      (Subgroup.finitelySupportedPi (fun k : ℕ ↦ Multiplicative (ZMod (2 ^ (k + 1))))).prod ⊤ := by
  rw [swindleSubgroup]

/-- Membership characterization for `swindleSubgroup`. -/
@[simp, grind =]
theorem mem_swindleSubgroup_iff {x : swindleAmbient} :
    x ∈ swindleSubgroup ↔
      x.1 ∈ Subgroup.finitelySupportedPi (fun k : ℕ ↦ Multiplicative (ZMod (2 ^ (k + 1)))) := by
  rw [swindleSubgroup, Subgroup.mem_prod]
  simp

private noncomputable def addEquivProdDirectSumShift (M : Type*) [AddCommMonoid M] :
    M × DirectSum ℕ (fun _ : ℕ ↦ M) ≃+ DirectSum ℕ (fun _ : ℕ ↦ M) := by
  classical
  let toFun : M × DirectSum ℕ (fun _ : ℕ ↦ M) →+ DirectSum ℕ (fun _ : ℕ ↦ M) :=
    (DirectSum.of (fun _ : ℕ ↦ M) 0).comp (AddMonoidHom.fst M _) +
      (DirectSum.toAddMonoid fun n : ℕ ↦ DirectSum.of (fun _ : ℕ ↦ M) (n + 1)).comp
        (AddMonoidHom.snd M _)
  let invFun : DirectSum ℕ (fun _ : ℕ ↦ M) →+ M × DirectSum ℕ (fun _ : ℕ ↦ M) :=
    AddMonoidHom.prod
      (directSumEvalHom (M := M) 0)
      (DirectSum.toAddMonoid fun n : ℕ ↦
        match n with
        | 0 => 0
        | k + 1 => DirectSum.of (fun _ : ℕ ↦ M) k)
  refine AddMonoidHom.toAddEquiv toFun invFun ?_ ?_
  · apply AddMonoidHom.ext
    rintro ⟨m, d⟩
    apply Prod.ext
    · change (DirectSum.of (fun _ : ℕ ↦ M) 0 m +
          DirectSum.toAddMonoid (fun n ↦ DirectSum.of (fun _ : ℕ ↦ M) (n + 1)) d) 0 = m
      rw [DirectSum.add_apply, DirectSum.of_eq_same]
      have h0 : directSumEvalHom (M := M) 0
          (DirectSum.toAddMonoid (fun n ↦ DirectSum.of (fun _ : ℕ ↦ M) (n + 1)) d) = 0 := by
        have hcomp : (directSumEvalHom (M := M) 0).comp
            (DirectSum.toAddMonoid fun n : ℕ ↦ DirectSum.of (fun _ : ℕ ↦ M) (n + 1)) = 0 := by
          apply DirectSum.addHom_ext
          intro n y
          simp only [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of, AddMonoidHom.zero_apply]
          exact DirectSum.of_eq_of_ne (n + 1) 0 y (Nat.succ_ne_zero n).symm
        exact DFunLike.congr_fun hcomp d
      change m + directSumEvalHom (M := M) 0 _ = m
      rw [h0, add_zero]
    · change DirectSum.toAddMonoid (fun n : ℕ ↦ match n with
          | 0 => 0 | k + 1 => DirectSum.of (fun _ : ℕ ↦ M) k)
        (DirectSum.of (fun _ : ℕ ↦ M) 0 m +
          DirectSum.toAddMonoid (fun n ↦ DirectSum.of (fun _ : ℕ ↦ M) (n + 1)) d) = d
      rw [map_add, DirectSum.toAddMonoid_of, AddMonoidHom.zero_apply, zero_add]
      have hcomp : (DirectSum.toAddMonoid fun n : ℕ ↦ match n with
            | 0 => 0 | k + 1 => DirectSum.of (fun _ : ℕ ↦ M) k).comp
          (DirectSum.toAddMonoid fun n : ℕ ↦ DirectSum.of (fun _ : ℕ ↦ M) (n + 1)) =
          AddMonoidHom.id _ := by
        apply DirectSum.addHom_ext
        intro n y
        simp
      exact DFunLike.congr_fun hcomp d
  · apply DirectSum.addHom_ext
    intro n x
    cases n with
    | zero =>
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, toFun, invFun,
        AddMonoidHom.add_apply, AddMonoidHom.prod_apply, AddMonoidHom.coe_fst,
        AddMonoidHom.coe_snd, DirectSum.toAddMonoid_of, AddMonoidHom.zero_apply, map_zero,
        add_zero]
      change DirectSum.of (fun _ : ℕ ↦ M) 0 (DirectSum.of (fun _ : ℕ ↦ M) 0 x 0) =
        DirectSum.of (fun _ : ℕ ↦ M) 0 x
      rw [DirectSum.of_eq_same]
    | succ k =>
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, toFun, invFun,
        AddMonoidHom.add_apply, AddMonoidHom.prod_apply, AddMonoidHom.coe_fst,
        AddMonoidHom.coe_snd, DirectSum.toAddMonoid_of]
      have h0 : directSumEvalHom (M := M) 0 (DirectSum.of (fun _ : ℕ ↦ M) (k + 1) x) = 0 :=
        DirectSum.of_eq_of_ne (k + 1) 0 x (Nat.succ_ne_zero k).symm
      rw [h0, map_zero, zero_add]

private noncomputable def mulEquivProdDirectSumShift (G : Type*) [CommGroup G] :
    G × Multiplicative (DirectSum ℕ fun _ : ℕ ↦ Additive G) ≃*
      Multiplicative (DirectSum ℕ fun _ : ℕ ↦ Additive G) :=
  let e1 : G × Multiplicative (DirectSum ℕ fun _ : ℕ ↦ Additive G) ≃*
      Multiplicative (Additive G × DirectSum ℕ fun _ : ℕ ↦ Additive G) :=
    { toFun := fun p ↦ Multiplicative.ofAdd (Additive.ofMul p.1, Multiplicative.toAdd p.2)
      invFun := fun q ↦ (Additive.toMul (Multiplicative.toAdd q).1,
        Multiplicative.ofAdd (Multiplicative.toAdd q).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  e1.trans (addEquivProdDirectSumShift (Additive G)).toMultiplicative

private theorem nonempty_mulEquiv_swindleSubgroup :
    Nonempty (swindleSubgroup ≃* swindleAmbient) := by
  let DA := Multiplicative (DirectSum ℕ fun _ : ℕ ↦ Additive SwindleA)
  let DB := Multiplicative (DirectSum ℕ fun _ : ℕ ↦ Additive SwindleB)
  let eSub : swindleSubgroup ≃* SwindleB × (DA × DB) :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, x.1.2)
      invFun := fun p ↦ ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eB : SwindleB × DB ≃* DB := mulEquivProdDirectSumShift SwindleB
  let eA : SwindleA × DA ≃* DA := mulEquivProdDirectSumShift SwindleA
  let e1 : SwindleB × (DA × DB) ≃* DA × (SwindleB × DB) :=
    { toFun := fun p ↦ (p.2.1, (p.1, p.2.2))
      invFun := fun q ↦ (q.2.1, (q.1, q.2.2))
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let e2 : DA × (SwindleB × DB) ≃* DA × DB := MulEquiv.prodCongr (MulEquiv.refl DA) eB
  let e3 : DA × DB ≃* (SwindleA × DA) × DB := MulEquiv.prodCongr eA.symm (MulEquiv.refl DB)
  let e4 : (SwindleA × DA) × DB ≃* SwindleA × (DA × DB) :=
    { toFun := fun p ↦ (p.1.1, (p.1.2, p.2))
      invFun := fun q ↦ ((q.1, q.2.1), q.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨eSub.trans (e1.trans (e2.trans (e3.trans e4)))⟩

private theorem isRelAlgebraicallyClosed_swindleSubgroup :
    swindleSubgroup.IsRelAlgebraicallyClosed := by
  have hB_pure : SwindleB.IsPure :=
    Subgroup.isVerballyClosed_iff_isPure.mp
      (Subgroup.isInfAlgebraicallyClosed_finitelySupportedPi_zmodPowTwo.isVerballyClosed)
  have hH_pure : swindleSubgroup.IsPure := by
    intro m ⟨a, c⟩ hpow
    have ha_pow : a ^ m ∈ SwindleB := hpow.1
    obtain ⟨b, hbB, hbm⟩ := hB_pure m a ha_pow
    refine ⟨(b, c), ⟨hbB, trivial⟩, ?_⟩
    exact Prod.ext hbm rfl
  have hH_vc : swindleSubgroup.IsVerballyClosed :=
    Subgroup.isVerballyClosed_iff_isPure.mpr hH_pure
  exact (CommGroup.isStronglyVerballyClosed swindleSubgroup).subgroup_isRelAlgebraicallyClosed
    swindleSubgroup (MulEquiv.refl _) hH_vc

private theorem not_isRetract_swindleSubgroup : ¬ swindleSubgroup.IsRetract := by
  rintro ⟨r, hr⟩
  let rA : SwindleA →* SwindleB :=
    { toFun := fun a ↦ ⟨(r (a, 1)).1.1, (r (a, 1)).2.1⟩
      map_one' := by
        apply Subtype.ext
        change (r (1, 1)).1.1 = 1
        have h1 : r (1, 1) = 1 := map_one r
        simp [h1]
      map_mul' := fun a₁ a₂ ↦ by
        apply Subtype.ext
        change (r (a₁ * a₂, 1)).1.1 = (r (a₁, 1)).1.1 * (r (a₂, 1)).1.1
        have hm : ((a₁ * a₂, 1) : swindleAmbient) = (a₁, 1) * (a₂, 1) := by ext <;> simp
        rw [hm, map_mul]; rfl }
  have hrA : rA.comp SwindleB.subtype = MonoidHom.id SwindleB := by
    apply MonoidHom.ext
    rintro ⟨b, hb⟩
    apply Subtype.ext
    have h1 := DFunLike.congr_fun hr ⟨(b, 1), ⟨hb, trivial⟩⟩
    exact congrArg (fun z : swindleSubgroup ↦ z.1.1) h1
  exact Subgroup.not_isRetract_finitelySupportedPi_zmodPowTwo ⟨rA, hrA⟩

/-- Sharpness of pointedness in the retract criterion: `swindleSubgroup` is abstractly
isomorphic to `swindleAmbient` (hence unpointedly finitely presented over with `0` extra
generators and relators) and relatively algebraically closed in it, yet is neither a retract nor
pointedly finitely presented over. -/
theorem lem3_unpointed_counterexample :
    Nonempty (swindleSubgroup ≃* swindleAmbient) ∧
      (∀ {X : Type u} {Y : Type v} {R : Set (FreeGroup X)} {S : Set (FreeGroup Y)},
        (PresentedGroup R ≃* swindleAmbient) →
        (PresentedGroup S ≃* swindleSubgroup) →
        PresentedGroup.IsFinitelyPresentedOverPresentation R S) ∧
      swindleSubgroup.IsRelAlgebraicallyClosed ∧
      ¬ swindleSubgroup.IsRetract ∧
      ¬ swindleSubgroup.IsFinitelyPresentedOver := by
  refine ⟨nonempty_mulEquiv_swindleSubgroup, fun {X Y R S} eG eH ↦ ?_,
    isRelAlgebraicallyClosed_swindleSubgroup, not_isRetract_swindleSubgroup, fun hfp ↦
      not_isRetract_swindleSubgroup
        ((lem3_retract_of_isRelAlgebraicallyClosed_of_isFinitelyPresentedOver hfp).mp
          isRelAlgebraicallyClosed_swindleSubgroup)⟩
  obtain ⟨eHG⟩ := nonempty_mulEquiv_swindleSubgroup
  exact lem1_presentation_invariance_right
    (PresentedGroup.IsFinitelyPresentedOverPresentation.refl R)
    (eG.trans (eHG.symm.trans eH.symm))

end Lemma3Counterexample

/-! ### 4. Sharpness of `[Group.FG H]` in Lemma 5 (`main.tex`, lines 449–451) -/

section Lemma5Counterexample

private abbrev Lem5H : Type := ElemAbelianTwo × CyclicThree
private abbrev Lem5L : Subgroup Lem5H := (⊥ : Subgroup ElemAbelianTwo).prod ⊤

private def fiberedProductEquivProd :
    Subgroup.fiberedProduct Lem5L 2 ≃* ElemAbelianTwo × (CyclicThree × CyclicThree) where
  toFun f := (((f.1 0).1), ((f.1 0).2, (f.1 1).2))
  invFun p :=
    ⟨fun i ↦ match i with | 0 => (p.1, p.2.1) | 1 => (p.1, p.2.2),
      (Subgroup.mem_fiberedProduct_iff Lem5L 2).mpr fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Lem5L, Subgroup.mem_prod]⟩
  left_inv f := Subtype.ext <| funext fun i ↦ by
    fin_cases i
    · rfl
    · have h01 : f.1 0 * (f.1 1)⁻¹ ∈ Lem5L := (Subgroup.mem_fiberedProduct_iff Lem5L 2).mp f.2 0 1
      exact Prod.ext (mul_inv_eq_one.mp (Subgroup.mem_bot.mp h01.1)) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma exists_hom_cyclicThreeProd_killing (v : CyclicThree × CyclicThree) :
    ∃ α : CyclicThree × CyclicThree →* CyclicThree,
      α v = 1 ∧ ∃ w : CyclicThree × CyclicThree, α w = Multiplicative.ofAdd (1 : ZMod 3) := by
  let a : ZMod 3 := Multiplicative.toAdd v.1
  let b : ZMod 3 := Multiplicative.toAdd v.2
  let f : ZMod 3 × ZMod 3 →+ ZMod 3 :=
    { toFun := fun p ↦ if a = 0 ∧ b = 0 then p.1 else b * p.1 - a * p.2
      map_zero' := by split_ifs <;> simp
      map_add' := fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ ↦ by
        split_ifs
        · rfl
        · simp only [Prod.fst_add, Prod.snd_add]; ring }
  let α : CyclicThree × CyclicThree →* CyclicThree :=
    { toFun := fun p ↦ Multiplicative.ofAdd (f (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2))
      map_one' := by
        apply Multiplicative.toAdd.injective
        exact f.map_zero
      map_mul' := fun p q ↦ by
        apply Multiplicative.toAdd.injective
        simpa [toAdd_mul] using f.map_add
          (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
          (Multiplicative.toAdd q.1, Multiplicative.toAdd q.2) }
  have hcheck : ∀ x y : ZMod 3,
      (if x = 0 ∧ y = 0 then x else y * x - x * y) = 0 ∧
      ∃ u₁ u₂ : ZMod 3, (if x = 0 ∧ y = 0 then u₁ else y * u₁ - x * u₂) = 1 := by
    intro x y; fin_cases x <;> fin_cases y <;> decide
  obtain ⟨h0, u₁, u₂, h1⟩ := hcheck a b
  exact ⟨α, Multiplicative.toAdd.injective (by simpa [α, f, a, b] using h0),
    (Multiplicative.ofAdd u₁, Multiplicative.ofAdd u₂),
    Multiplicative.toAdd.injective (by simpa [α, f] using h1)⟩

/-- For `H = Multiplicative (DirectSum ℕ (fun _ ↦ ZMod 2)) × Multiplicative (ZMod 3)`,
`L = (⊥ : Subgroup _).prod ⊤`, and `Q = Subgroup.fiberedProduct L 2`, no presentation `(X, R)` of
`Q` is finitely presented over any presentation `(Y, S)` of `H` in the unpointed sense. -/
theorem lem5_not_fg_counterexample_unpointed
    {X : Type u} {Y : Type v} {R : Set (FreeGroup X)} {S : Set (FreeGroup Y)}
    (eQ : PresentedGroup R ≃*
      Subgroup.fiberedProduct
        ((⊥ : Subgroup (Multiplicative (DirectSum ℕ fun _ : ℕ ↦ ZMod 2))).prod
          (⊤ : Subgroup (Multiplicative (ZMod 3)))) 2)
    (eH : PresentedGroup S ≃*
      (Multiplicative (DirectSum ℕ fun _ : ℕ ↦ ZMod 2) × Multiplicative (ZMod 3))) :
    ¬ PresentedGroup.IsFinitelyPresentedOverPresentation R S := by
  classical
  intro hfp
  obtain ⟨m, B, hBfin, ⟨eExt⟩⟩ := PresentedGroup.isFinitelyPresentedOverPresentation_iff.mp hfp
  let T : Set (FreeGroup (Y ⊕ Fin m)) := (FreeGroup.map Sum.inl '' S) ∪ B
  let e : PresentedGroup T ≃* ElemAbelianTwo × (CyclicThree × CyclicThree) :=
    eExt.symm.trans (eQ.trans fiberedProductEquivProd)
  let jS : PresentedGroup S →* PresentedGroup T :=
    PresentedGroup.map (FreeGroup.map Sum.inl) fun s hs ↦ Or.inl ⟨s, hs, rfl⟩
  let φ : Lem5H →* CyclicThree × CyclicThree :=
    (MonoidHom.snd ElemAbelianTwo (CyclicThree × CyclicThree)).comp
      (e.toMonoidHom.comp (jS.comp eH.symm.toMonoidHom))
  have hφ_fst : ∀ x : ElemAbelianTwo, φ (x, 1) = 1 := fun x ↦ by
    have hx2 : (x, (1 : CyclicThree)) ^ 2 = 1 := by
      refine Prod.ext ?_ (one_pow 2)
      change x ^ 2 = 1
      apply Multiplicative.toAdd.injective; ext n
      rw [toAdd_pow, toAdd_one, two_nsmul, DirectSum.add_apply, DirectSum.zero_apply]
      exact (by intro z; fin_cases z <;> decide : ∀ z : ZMod 2, z + z = 0) _
    have h2 : (φ (x, 1)) ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
    have h3 : (φ (x, 1)) ^ 3 = 1 := by
      have hc3 : ∀ c : CyclicThree, c ^ 3 = 1 := fun c ↦ by
        apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
        exact (by intro z; fin_cases z <;> decide : ∀ z : ZMod 3, (3 : ℕ) • z = 0) _
      exact Prod.ext (hc3 _) (hc3 _)
    rw [show φ (x, 1) = (φ (x, 1)) ^ 3 * ((φ (x, 1)) ^ 2)⁻¹ by group, h3, h2, inv_one, mul_one]
  obtain ⟨α, hα_v0, w₀, hα_w0⟩ :=
    exists_hom_cyclicThreeProd_killing (φ (1, Multiplicative.ofAdd (1 : ZMod 3)))
  have hα_φ : ∀ h : Lem5H, α (φ h) = 1 := by
    rintro ⟨x, c⟩
    have hc : (1, c) = ((1 : ElemAbelianTwo), Multiplicative.ofAdd (1 : ZMod 3)) ^
        (Multiplicative.toAdd c).val := by
      refine Prod.ext (one_pow _).symm ?_
      change c = (Multiplicative.ofAdd (1 : ZMod 3)) ^ (Multiplicative.toAdd c).val
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [show (x, c) = (x, 1) * (1, c) by ext <;> simp, map_mul, hφ_fst x, one_mul, hc,
      map_pow, map_pow, hα_v0, one_pow]
  have hH_killed : ∀ y : Y, α (e (PresentedGroup.of (Sum.inl y))).2 = 1 := fun y ↦ by
    have hjs : jS (PresentedGroup.of y) = PresentedGroup.of (Sum.inl y) := rfl
    simpa [φ, hjs] using hα_φ (eH (PresentedGroup.of y))
  choose suppB hsuppB using fun b : FreeGroup (Y ⊕ Fin m) ↦ exists_finset_freeGroup_support b
  let U : Finset (Y ⊕ Fin m) := hBfin.toFinset.biUnion suppB
  let FY : Finset ElemAbelianTwo :=
    U.biUnion fun s ↦ match s with | Sum.inl y => {(eH (PresentedGroup.of y)).1} | Sum.inr _ => ∅
  obtain ⟨k, hk⟩ := exists_coord_zero_directSum FY
  let χ : Lem5H →* Equiv.Perm (Fin 3) :=
    zmodTwoToPermThree.comp ((directSumCoordHom k).comp (MonoidHom.fst ElemAbelianTwo CyclicThree))
  let σ : ElemAbelianTwo × (CyclicThree × CyclicThree) →* Equiv.Perm (Fin 3) :=
    zmodThreeToPermThree.comp
      (α.comp (MonoidHom.snd ElemAbelianTwo (CyclicThree × CyclicThree)))
  let gMap : Y ⊕ Fin m → Equiv.Perm (Fin 3) :=
    Sum.elim (fun y ↦ χ (eH (PresentedGroup.of y)))
      (fun i ↦ σ (e (PresentedGroup.of (Sum.inr i))))
  let gMap0 : Y ⊕ Fin m → Equiv.Perm (Fin 3) := fun s ↦ σ (e (PresentedGroup.of s))
  have hgMap_eq_on_U : ∀ s ∈ U, gMap s = gMap0 s := fun s hs ↦ by
    cases s with
    | inl y =>
      have hky : (Multiplicative.toAdd (eH (PresentedGroup.of y)).1) k = 0 :=
        hk _ (Finset.mem_biUnion.mpr ⟨Sum.inl y, hs, Finset.mem_singleton_self _⟩)
      have hχ1 : χ (eH (PresentedGroup.of y)) = 1 := by
        simp [χ, directSumCoordHom_apply, zmodTwoToPermThree, hky]
      have hσ1 : σ (e (PresentedGroup.of (Sum.inl y))) = 1 := by simp [σ, hH_killed y]
      simp [gMap, gMap0, hχ1, hσ1]
    | inr _ => rfl
  have hcomp_inl : (FreeGroup.lift gMap).comp (FreeGroup.map Sum.inl) =
      χ.comp (eH.toMonoidHom.comp (PresentedGroup.mk S)) :=
    FreeGroup.ext_hom _ _ fun y ↦ by simp [gMap, PresentedGroup.of]
  have hrel : ∀ r ∈ T, FreeGroup.lift gMap r = 1 := by
    rintro r (⟨s, hs, rfl⟩ | hb)
    · change ((FreeGroup.lift gMap).comp (FreeGroup.map Sum.inl)) s = 1
      rw [hcomp_inl]
      change χ (eH (PresentedGroup.mk S s)) = 1
      rw [PresentedGroup.one_of_mem hs, map_one, map_one]
    · have hsub : suppB r ⊆ U := Finset.subset_biUnion_of_mem suppB (hBfin.mem_toFinset.mpr hb)
      rw [hsuppB r (Equiv.Perm (Fin 3)) gMap gMap0 (fun s hs ↦ hgMap_eq_on_U s (hsub hs))]
      have hcomp0 : FreeGroup.lift gMap0 = σ.comp (e.toMonoidHom.comp (PresentedGroup.mk T)) :=
        FreeGroup.ext_hom _ _ fun s ↦ by simp [gMap0, PresentedGroup.of]
      rw [hcomp0]
      change σ (e (PresentedGroup.mk T r)) = 1
      have hrT : r ∈ T := Or.inr hb
      rw [PresentedGroup.one_of_mem hrT, map_one, map_one]
  let Ψ : ElemAbelianTwo × (CyclicThree × CyclicThree) →* Equiv.Perm (Fin 3) :=
    (PresentedGroup.toGroup hrel).comp e.symm.toMonoidHom
  have hswap_mem : Equiv.swap (0 : Fin 3) 1 ∈ Ψ.range := by
    let ek : Lem5H := (Multiplicative.ofAdd (DirectSum.of (fun _ : ℕ ↦ ZMod 2) k 1), 1)
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective S (eH.symm ek)
    refine ⟨e (PresentedGroup.mk T (FreeGroup.map Sum.inl w)), ?_⟩
    change PresentedGroup.toGroup hrel
      (e.symm (e (PresentedGroup.mk T (FreeGroup.map Sum.inl w)))) = _
    rw [e.symm_apply_apply, PresentedGroup.toGroup_mk,
      show FreeGroup.lift gMap (FreeGroup.map Sum.inl w) =
        ((FreeGroup.lift gMap).comp (FreeGroup.map Sum.inl)) w from rfl,
      hcomp_inl]
    change χ (eH (PresentedGroup.mk S w)) = Equiv.swap 0 1
    rw [hw, eH.apply_symm_apply]
    have hk1 : (Multiplicative.toAdd ek.1) k = (1 : ZMod 2) := by simp [ek]
    simp [χ, directSumCoordHom_apply, zmodTwoToPermThree, hk1]
  have hcycle_mem : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ Ψ.range := by
    obtain ⟨u, hu⟩ := PresentedGroup.mk_surjective T (e.symm (1, w₀))
    let f : FreeGroup (Y ⊕ Fin m) →* FreeGroup (Fin m) :=
      FreeGroup.lift (Sum.elim (fun _ ↦ 1) FreeGroup.of)
    have hproj : α.comp ((MonoidHom.snd ElemAbelianTwo (CyclicThree × CyclicThree)).comp
          (e.toMonoidHom.comp (PresentedGroup.mk T))) =
        (FreeGroup.lift fun i ↦ α (e (PresentedGroup.of (Sum.inr i))).2).comp f :=
      FreeGroup.ext_hom _ _ (Sum.rec (fun y ↦ by simpa [f, PresentedGroup.of] using hH_killed y)
        (fun _ ↦ by simp [f, PresentedGroup.of]))
    have hval_inr : (FreeGroup.lift gMap).comp (FreeGroup.map Sum.inr) =
        zmodThreeToPermThree.comp
          (FreeGroup.lift fun i ↦ α (e (PresentedGroup.of (Sum.inr i))).2) :=
      FreeGroup.ext_hom _ _ fun i ↦ by simp [gMap, σ]
    refine ⟨e (PresentedGroup.mk T (FreeGroup.map Sum.inr (f u))), ?_⟩
    change PresentedGroup.toGroup hrel
      (e.symm (e (PresentedGroup.mk T (FreeGroup.map Sum.inr (f u))))) = _
    rw [e.symm_apply_apply, PresentedGroup.toGroup_mk,
      show FreeGroup.lift gMap (FreeGroup.map Sum.inr (f u)) =
        ((FreeGroup.lift gMap).comp (FreeGroup.map Sum.inr)) (f u) from rfl,
      hval_inr, MonoidHom.comp_apply,
      show FreeGroup.lift (fun i ↦ α (e (PresentedGroup.of (Sum.inr i))).2) (f u) =
        ((FreeGroup.lift fun i ↦ α (e (PresentedGroup.of (Sum.inr i))).2).comp f) u from rfl,
      ← hproj, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
      hu, MulEquiv.coe_toMonoidHom, e.apply_symm_apply]
    change zmodThreeToPermThree (α w₀) = _
    rw [hα_w0]
    change (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ (1 : ZMod 3).val = _
    decide
  obtain ⟨x, hx⟩ := hswap_mem
  obtain ⟨y, hy⟩ := hcycle_mem
  have hcomm : Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) =
      (Equiv.swap 0 1 * Equiv.swap 1 2) * Equiv.swap 0 1 := by
    rw [← hy, ← hx, ← map_mul, ← map_mul, mul_comm x y]
  exact (by decide : Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) ≠
    (Equiv.swap 0 1 * Equiv.swap 1 2) * Equiv.swap 0 1) hcomm

/-- For `H = Multiplicative (DirectSum ℕ (fun _ ↦ ZMod 2)) × Multiplicative (ZMod 3)`, the finite
normal subgroup `L = (⊥ : Subgroup _).prod ⊤`, the 2-fold fibered product
`Q = Subgroup.fiberedProduct L 2`, and the diagonal embedding
`diag = Subgroup.fiberedProduct.diagHom L 2`:
- `L` is finite and normal in `H`,
- neither `diag` nor `diag.range` is finitely presented over in the pointed sense, and
- no presentation of `Q` is finitely presented over any presentation of `H` in the unpointed
  sense. -/
theorem lem5_not_fg_counterexample :
    let H := Multiplicative (DirectSum ℕ fun _ : ℕ ↦ ZMod 2) × Multiplicative (ZMod 3)
    let L : Subgroup H := (⊥ : Subgroup _).prod ⊤
    let Q := Subgroup.fiberedProduct L 2
    let diag : H →* Q := Subgroup.fiberedProduct.diagHom L 2
    L.Normal ∧ Finite L ∧
      ¬ diag.IsFinitelyPresentedOver ∧
      ¬ diag.range.IsFinitelyPresentedOver ∧
      (∀ {X : Type u} {Y : Type v} {R : Set (FreeGroup X)} {S : Set (FreeGroup Y)},
        (PresentedGroup R ≃* Q) → (PresentedGroup S ≃* H) →
          ¬ PresentedGroup.IsFinitelyPresentedOverPresentation R S) := by
  intro H L Q diag
  have hL_fin : Finite L := by
    let eL : L ≃ CyclicThree :=
      { toFun := fun x ↦ x.1.2
        invFun := fun c ↦ ⟨(1, c), Subgroup.mem_bot.mpr rfl, trivial⟩
        left_inv := fun ⟨⟨a, c⟩, ha, _⟩ ↦ Subtype.ext (Prod.ext (Subgroup.mem_bot.mp ha).symm rfl)
        right_inv := fun _ ↦ rfl }
    exact Finite.of_equiv CyclicThree eL.symm
  have hnot_diag : ¬ diag.IsFinitelyPresentedOver := fun hfp ↦ by
    let eQ : PresentedGroup (Group.mulTableRelators Q) ≃* Q := Group.presentedGroupMulTableEquiv Q
    let eH : PresentedGroup (Group.mulTableRelators H) ≃* H := Group.presentedGroupMulTableEquiv H
    exact lem5_not_fg_counterexample_unpointed eQ eH
      (hfp.to_isFinitelyPresentedOverPresentation eQ eH)
  have hnot_range : ¬ diag.range.IsFinitelyPresentedOver := fun hfp ↦
    hnot_diag ((MonoidHom.isFinitelyPresentedOver_iff_range
      (Subgroup.fiberedProduct.diagHom_injective L (by decide : 0 < 2))).mpr hfp)
  exact ⟨inferInstance, hL_fin, hnot_diag, hnot_range,
    fun eQ eH ↦ lem5_not_fg_counterexample_unpointed eQ eH⟩

end Lemma5Counterexample

end Papers.arxiv_2301_02752
