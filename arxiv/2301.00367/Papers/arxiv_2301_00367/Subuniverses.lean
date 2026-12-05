module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Hrbacek, Mikhail G. Katz,
   "Constructing nonstandard hulls and Loeb measures in internal set theories",
   arXiv:2301.00367, https://arxiv.org/abs/2301.00367, DOI: https://doi.org/10.1017/bsl.2022.43.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.GoodUltrafilter.Basic
public import Mathlib.ModelTheory.Ultraproducts
public import Papers.arxiv_2301_00367.UltrapowerSubuniverse

import PaperLib.ModelTheory.Saturation.GoodUltraproduct
import PaperLib.ModelTheory.Saturation.KappaOneStep
import PaperLib.Order.Filter.GoodUltrafilter.FubiniProd
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# $\kappa^+$-Good Subuniverses and Coding of External Sets in `BST`

This module completes the formalization of Section 3 and Section 5 of Hrbacek and Katz
(`arXiv:2301.00367`), building on `Papers.arxiv_2301_00367.UltrapowerSubuniverse`:

1. **$\kappa^+$-good $w$ and $\kappa$-idealization (Definition 5.7, Propositions 3.5 and 5.8)**:
   - `Papers.arxiv_2301_00367.IsKappaPlusGoodW`: $U_w$ is sequentially
     countably incomplete and $\kappa^+$-good (agreeing with `IsGoodW` at $\kappa = \aleph_0$).
   - `Papers.arxiv_2301_00367.wStandard_kappa_idealization`: bounded idealization into
     $\mathbb{S}_w$ over standard sets `A` of cardinality `≤ κ`.
   - `Papers.arxiv_2301_00367.exists_isKappaPlusGoodW_with_mem`: for every
     infinite cardinal $\kappa$ and every internal set $z$, there exists a $\kappa^+$-good $w$ with
     $z$ $w$-standard, constructed via Keisler's Fubini product `Ultrafilter.fubiniProd`.
2. **Coding of external sets (Subsection 3.2 and Remark 5.5)**:
   - `Papers.arxiv_2301_00367.psiCode` and `Papers.arxiv_2301_00367.psiCodeZF` ($\Psi_{w,V}$):
     coding external subsets of $V \cap \mathbb{S}_w$ via standard subsets of $V^I$, with
     preservation of Boolean and countable operations (`Proposition 3.8`, ).
   - `Papers.arxiv_2301_00367.CodesExternal`, `Papers.arxiv_2301_00367.extSetOfCode`,
     `Papers.arxiv_2301_00367.codesExternal_indep_universe`: relaxed coding (Definition 3.9) and
     independence of the universal standard set $V$.
   - `Papers.arxiv_2301_00367.quotientW`, `Papers.arxiv_2301_00367.tildePsiCode`,
     `Papers.arxiv_2301_00367.tildePsiInv`, `Papers.arxiv_2301_00367.quotientWEquivUltrapower`:
     bijective quotient coding $\widetilde{\Psi}_w$ on $V^I / w$ (Definition 3.10,
     ) and identification of $V^I / w$ with the ultrapower $V^I / U_w$
     (Remark 5.5, ).

## Source correspondence

- `main.tex` (`arXiv:2301.00367`):
  - Subsection 3.1 (, lines 477–488).
  - Subsection 3.2 (, lines 497–633; Proposition 3.8 ,
    Definition 3.9, Definition 3.10 ).
  - Subsection 5.1 (Remark 5.5 , lines 1347–1359).
  - Subsection 5.2 (Definition 5.7 , lines 1419–1422; Proposition 5.8
    , lines 1426–1455).

## Formalization Notes

None.
-/

public section

universe u w

open Cardinal Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace Papers.arxiv_2301_00367

/-! ### Definition 5.7 and Propositions 3.5 / 5.8: $\kappa^+$-Good Subuniverses -/

section KappaGoodSubuniverses

variable {M : Type w} [Language.set.Structure M] (e : ZFSet.{u} ↪ₑ[Language.set] M)

/-- **Definition 5.7 (`kappasat`)**: With respect to a standard set `I` with `memM w (e I)`,
`w` is *`κ⁺`-good* if `bstUltrafilter e I w hw` is sequentially countably incomplete and
`Order.succ κ`-good. -/
def IsKappaPlusGoodW (I : ZFSet.{u}) (w : M) (hw : memM w (e I)) (κ : Cardinal.{u}) : Prop :=
  PaperLib.Filter.IsSeqCountablyIncomplete (bstUltrafilter e I w hw : Filter I) ∧
    PaperLib.Filter.IsKappaGood (bstUltrafilter e I w hw : Filter I) (Order.succ κ)

/-- Definitional unfolding of `IsKappaPlusGoodW`. -/
lemma isKappaPlusGoodW_def (I : ZFSet.{u}) (w : M) (hw : memM w (e I)) (κ : Cardinal.{u}) :
    IsKappaPlusGoodW e I w hw κ =
      (PaperLib.Filter.IsSeqCountablyIncomplete (bstUltrafilter e I w hw : Filter I) ∧
        PaperLib.Filter.IsKappaGood (bstUltrafilter e I w hw : Filter I) (Order.succ κ)) := by
  rfl

/-- Logical equivalence unfolding `IsKappaPlusGoodW`. -/
lemma isKappaPlusGoodW_iff {I : ZFSet.{u}} {w : M} {hw : memM w (e I)} {κ : Cardinal.{u}} :
    IsKappaPlusGoodW e I w hw κ ↔
      PaperLib.Filter.IsSeqCountablyIncomplete (bstUltrafilter e I w hw : Filter I) ∧
        PaperLib.Filter.IsKappaGood (bstUltrafilter e I w hw : Filter I) (Order.succ κ) := by
  rfl

/-- At `κ = ℵ₀`, `IsKappaPlusGoodW` is equivalent to `IsGoodW` (Definition 5.7). -/
theorem isKappaPlusGoodW_aleph0_iff_isGoodW {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) :
    IsKappaPlusGoodW e I w hw (ℵ₀ : Cardinal.{u}) ↔ IsGoodW e w := by
  rw [isKappaPlusGoodW_iff, isGoodW_iff_isSeqCountablyIncomplete e hw]
  have hgood : PaperLib.Filter.IsKappaGood (bstUltrafilter e I w hw : Filter I)
      (Order.succ (ℵ₀ : Cardinal.{u})) :=
    PaperLib.Filter.isKappaGood_aleph_one (bstUltrafilter e I w hw : Filter I)
  exact and_iff_left hgood

/-- Downward monotonicity of `IsKappaPlusGoodW` in the cardinal `κ`. -/
lemma IsKappaPlusGoodW.mono {I : ZFSet.{u}} {w : M} {hw : memM w (e I)} {μ κ : Cardinal.{u}}
    (h : IsKappaPlusGoodW e I w hw κ) (hμκ : μ ≤ κ) :
    IsKappaPlusGoodW e I w hw μ :=
  ⟨h.1, h.2.mono (Order.succ_le_succ hμκ)⟩

private lemma isGood_cofinite_ord_lift {α : Type*} {U : Ultrafilter α} {κ : Cardinal.{u}}
    (h : PaperLib.Filter.IsKappaGood (U : Filter α) (Order.succ κ)) :
    PaperLib.Filter.IsGood (U : Filter α)
      (PaperLib.Filter.toSublattice
        (Filter.cofinite : Filter (Cardinal.lift.{u + 1, u} κ).ord.ToType)) := by
  have h0 : PaperLib.Filter.IsGood (U : Filter α)
      (PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ.ord.ToType)) :=
    PaperLib.Filter.isKappaGood_succ_iff.mp h
  have hcard : #(Cardinal.lift.{u + 1, u} κ).ord.ToType = #(ULift.{u + 1, u} κ.ord.ToType) := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_uLift, Cardinal.mk_ord_toType]
  obtain ⟨eκ⟩ := Cardinal.eq.mp hcard
  exact PaperLib.Filter.isGood_iff.mpr
    ((PaperLib.Filter.isGood_iff.mp h0).powcof_of_embedding
      (eκ.toEmbedding.trans Equiv.ulift.toEmbedding))

/-- **Proposition 3.5 (`satuniv`) / Proposition 5.8(1) (`satunivcopy`)**: If `w` is `κ⁺`-good
(`κ ≥ ℵ₀`), `A : ZFSet.{u}` has `A.card ≤ κ`, and `p` are `w`-standard parameters, then finite
satisfiability over `A` in `M` is equivalent to simultaneous satisfiability by a `w`-standard
element over all standard elements of `A`. -/
theorem wStandard_kappa_idealization [IsBSTExtension e] {I : ZFSet.{u}} {w : M}
    (hw : memM w (e I)) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hgood : IsKappaPlusGoodW e I w hw κ) {A : ZFSet.{u}} (hA : A.card ≤ κ)
    {r : ℕ} (φ : Language.set.Formula (Fin r ⊕ Fin 2)) (p : Fin r → M)
    (hp : ∀ k : Fin r, IsWStandard e w (p k)) :
    (∀ s : Finset A, ∃ y : M, ∀ a ∈ s, φ.Realize (Sum.elim p ![e a.1, y])) ↔
      (∃ y : M, IsWStandard e w y ∧ ∀ a : A, φ.Realize (Sum.elim p ![e a.1, y])) := by
  classical
  constructor
  · intro hfin
    let U : Ultrafilter I := bstUltrafilter e I w hw
    let κ' : Cardinal.{u + 1} := Cardinal.lift.{u + 1, u} κ
    have hκ' : (ℵ₀ : Cardinal.{u + 1}) ≤ κ' := by
      rw [← Cardinal.lift_aleph0.{u + 1, u}]
      exact Cardinal.lift_le.{u + 1, u}.mpr hκ
    have hU_good' : PaperLib.Filter.IsGood (U : Filter I)
        (PaperLib.Filter.toSublattice (Filter.cofinite : Filter κ'.ord.ToType)) :=
      isGood_cofinite_ord_lift hgood.2
    have hL : Cardinal.lift.{u + 1} Language.set.card < Order.succ (Cardinal.lift.{0} κ') := by
      rw [Language.set.card_eq_one]
      simpa using Order.lt_succ_iff.mpr (le_trans (by norm_num) hκ')
    have hsat : Language.set.IsLambdaSaturated (Ultrapower U ZFSet.{u}) (Order.succ κ') :=
      Ultrafilter.isLambdaSaturated_ultrapower_of_isGood ZFSet.{u} hκ' hgood.1 hU_good' hL
    let Φ := phiEquiv e I w hw
    let Idx : Type (u + 1) := ULift.{u + 1, 0} (Fin r) ⊕ A
    have hIdx : #Idx < Order.succ κ' := by
      rw [Order.lt_succ_iff, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      have hr_le : #(ULift.{u + 1, 0} (Fin r)) ≤ κ' := by
        have h1 : Cardinal.lift.{u + 1, 0} #(Fin r) ≤ (ℵ₀ : Cardinal.{u + 1}) := by
          simp
        rw [Cardinal.mk_uLift]
        exact h1.trans hκ'
      have hA_le : #A ≤ κ' := by
        rw [ZFSet.cardinalMk_coe_sort]
        exact Cardinal.lift_le.{u + 1, u}.mpr hA
      exact Cardinal.add_le_of_le hκ' hr_le hA_le
    let param : Idx → Ultrapower U ZFSet.{u} :=
      Sum.elim (fun k ↦ Φ ⟨p k.down, hp k.down⟩) (fun a : A ↦ Ultrapower.const U a.1)
    let relabelA (a : A) : Fin r ⊕ Fin 2 → Idx ⊕ Unit :=
      Sum.elim (fun k ↦ Sum.inl (Sum.inl ⟨k⟩)) ![Sum.inl (Sum.inr a), Sum.inr ()]
    let ψ (a : A) : Language.set.Formula (Idx ⊕ Unit) := φ.relabel (relabelA a)
    let T : Set (Language.set.Formula (Idx ⊕ Unit)) := Set.range ψ
    have hrelabel_eq : ∀ (a : A) (y : Ultrapower U ZFSet.{u}),
        Sum.elim param (fun _ : Unit ↦ y) ∘ relabelA a =
          Sum.elim (fun k ↦ Φ ⟨p k, hp k⟩) ![Ultrapower.const U a.1, y] := by
      intro a y
      ext (k | i)
      · rfl
      · fin_cases i <;> rfl
    have hfinT : Language.set.IsFinitelySatisfiableOver param T := by
      rw [Language.isFinitelySatisfiableOver_iff]
      intro t ht
      have hpre : ∀ χ : t, ∃ a : A, ψ a = χ.1 := fun χ ↦ ht χ.2
      let s : Finset A := t.attach.image fun χ ↦ (hpre χ).choose
      let eFin : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
      let c : Fin (Fintype.card s) → ZFSet.{u} := fun k ↦ (eFin.symm k).1.1
      obtain ⟨y, hy⟩ := hfin s
      obtain ⟨y_w, hy_w⟩ := exists_wStandard_realize_fin e φ p hp c
        ⟨y, fun k ↦ hy (eFin.symm k).1 (eFin.symm k).2⟩
      refine ⟨fun _ ↦ Φ y_w, fun χ hχ ↦ ?_⟩
      let a₀ : A := (hpre ⟨χ, hχ⟩).choose
      have ha₀_mem : a₀ ∈ s :=
        Finset.mem_image.mpr ⟨⟨χ, hχ⟩, Finset.mem_attach _ _, rfl⟩
      have ha₀_eq : ψ a₀ = χ := (hpre ⟨χ, hχ⟩).choose_spec
      rw [← ha₀_eq]
      dsimp only [ψ]
      rw [Formula.realize_relabel, hrelabel_eq]
      let k₀ : Fin (Fintype.card s) := eFin ⟨a₀, ha₀_mem⟩
      have hc_eq : c k₀ = a₀.1 := by
        dsimp only [c, k₀]
        rw [eFin.symm_apply_apply]
      have hsub := hy_w k₀
      rw [hc_eq] at hsub
      have hmap := (Φ.toElementaryEmbedding.map_formula φ
        (Sum.elim (fun j ↦ ⟨p j, hp j⟩)
          ![⟨e a₀.1, isWStandard_of_isStandard e (isStandard_apply e _)⟩, y_w])).mpr hsub
      have hcomp : Φ.toElementaryEmbedding ∘ Sum.elim (fun j ↦ ⟨p j, hp j⟩)
          ![⟨e a₀.1, isWStandard_of_isStandard e (isStandard_apply e _)⟩, y_w] =
          Sum.elim (fun k ↦ Φ ⟨p k, hp k⟩) ![Ultrapower.const U a₀.1, Φ y_w] := by
        ext (j | i)
        · rfl
        · fin_cases i
          · exact phiEquiv_standard e hw a₀.1 _
          · rfl
      rwa [hcomp] at hmap
    rw [Language.isLambdaSaturated_iff_forall_isFinitelySatisfiableOver] at hsat
    obtain ⟨yU, hyU⟩ := hsat hIdx param T hfinT
    let y_sub := Φ.symm yU
    refine ⟨y_sub.1, y_sub.2, fun a ↦ ?_⟩
    have hψa := hyU (ψ a) ⟨a, rfl⟩
    dsimp only [ψ] at hψa
    rw [Formula.realize_relabel, hrelabel_eq] at hψa
    have hyU_eq : yU = Φ y_sub := (Φ.apply_symm_apply yU).symm
    have hcomp_Φ : Φ.toElementaryEmbedding ∘ Sum.elim (fun j ↦ ⟨p j, hp j⟩)
        ![⟨e a.1, isWStandard_of_isStandard e (isStandard_apply e _)⟩, y_sub] =
        Sum.elim (fun k ↦ Φ ⟨p k, hp k⟩) ![Ultrapower.const U a.1, yU] := by
      ext (j | i)
      · rfl
      · fin_cases i
        · exact phiEquiv_standard e hw a.1 _
        · exact hyU_eq.symm
    rw [← hcomp_Φ] at hψa
    have hsub := (Φ.toElementaryEmbedding.map_formula φ _).mp hψa
    have hM := ((wStandardEmb e w).map_formula φ _).mpr hsub
    have hcomp_incl : wStandardEmb e w ∘ Sum.elim (fun j ↦ ⟨p j, hp j⟩)
        ![⟨e a.1, isWStandard_of_isStandard e (isStandard_apply e _)⟩, y_sub] =
        Sum.elim p ![e a.1, y_sub.1] := by
      ext (j | i)
      · simp
      · fin_cases i <;> simp
    rwa [hcomp_incl] at hM
  · rintro ⟨y, -, hy⟩ s
    exact ⟨y, fun a _ ↦ hy a⟩

private lemma isSeqCountablyIncomplete_map_equiv {α β : Type*} (U : Ultrafilter α)
    (hU : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter α)) (f : α ≃ β) :
    PaperLib.Filter.IsSeqCountablyIncomplete ((U.map f : Ultrafilter β) : Filter β) := by
  obtain ⟨K, hK_mem, hK_inter⟩ := hU
  refine ⟨fun n ↦ f '' K n, fun n ↦ ?_, ?_⟩
  · change f ⁻¹' (f '' K n) ∈ U
    rw [f.preimage_image]
    exact hK_mem n
  · rw [← Set.image_iInter f.bijective, hK_inter, Set.image_empty]

private lemma isKappaGood_map_equiv {α β : Type*} {κ : Cardinal.{u}} (U : Ultrafilter α)
    (hU : PaperLib.Filter.IsKappaGood (U : Filter α) κ) (f : α ≃ β) :
    PaperLib.Filter.IsKappaGood ((U.map f : Ultrafilter β) : Filter β) κ := by
  intro γ hγ
  rw [PaperLib.Filter.isGood_iff, PaperLib.Order.isSemilatticeGood_iff]
  intro φ
  let preMap : PaperLib.Filter.toSublattice (U.map f : Filter β) →o
      PaperLib.Filter.toSublattice (U : Filter α) :=
    { toFun := fun S ↦ ⟨f ⁻¹' (S : Set β), by
        exact PaperLib.Filter.mem_toSublattice.mpr
          (Ultrafilter.mem_map.mp (PaperLib.Filter.mem_toSublattice.mp S.2))⟩
      monotone' := fun _ _ hS ↦ Set.preimage_mono (PaperLib.Filter.toSublattice_le_iff.mp hS) }
  obtain ⟨g, hg⟩ := hU γ hγ (preMap.comp φ)
  refine ⟨{
    toFun := fun x ↦ ⟨f '' (g x : Set α), by
      refine PaperLib.Filter.mem_toSublattice.mpr (Ultrafilter.mem_map.mpr ?_)
      rw [f.preimage_image]
      exact PaperLib.Filter.mem_toSublattice.mp (g x).2⟩
    map_inf' := fun x y ↦ Subtype.ext (by
      change f '' ((g (x ⊓ y) : Set α)) = f '' (g x : Set α) ∩ f '' (g y : Set α)
      rw [show g (x ⊓ y) = g x ⊓ g y from g.map_inf' x y,
        PaperLib.Filter.toSublattice_inf_coe, Set.image_inter f.injective]) }, fun x ↦ ?_⟩
  rw [PaperLib.Filter.toSublattice_le_iff]
  change f '' (g x : Set α) ⊆ (φ x : Set β)
  rw [Set.image_subset_iff]
  exact PaperLib.Filter.toSublattice_le_iff.mp (hg x)

private lemma exists_indep_finset_family (α : Type*) [Infinite α] :
    ∃ fam : Set α → α → Finset α,
      ∀ (S : Finset (Set α)) (v : Set α → Finset α), ∃ x : α, ∀ A ∈ S, fam A x = v A := by
  classical
  let Y := Σ s : Finset α, (s.powerset → Finset α)
  have hα_inf : ℵ₀ ≤ #α := Cardinal.aleph0_le_mk α
  have hfin_card : #(Finset α) = #α := Cardinal.mk_finset_of_infinite α
  have hY_le : #Y ≤ #α := by
    rw [Cardinal.mk_sigma]
    have hterm : ∀ s : Finset α, #(s.powerset → Finset α) ≤ #α := fun s ↦ by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, hfin_card, Cardinal.mk_coe_finset]
      exact Cardinal.pow_le hα_inf Cardinal.natCast_lt_aleph0
    calc Cardinal.sum (fun s : Finset α ↦ #(s.powerset → Finset α))
        ≤ Cardinal.sum (fun _ : Finset α ↦ #α) := Cardinal.sum_le_sum _ _ hterm
      _ = #(Finset α) * #α := Cardinal.sum_const' _ _
      _ = #α * #α := by rw [hfin_card]
      _ = #α := Cardinal.mul_eq_self hα_inf
  have hα_le : #α ≤ #Y :=
    Cardinal.mk_le_of_injective (f := fun a : α ↦ (⟨{a}, fun _ ↦ ∅⟩ : Y)) fun a b hab ↦
      Finset.singleton_injective (congrArg Sigma.fst hab)
  obtain ⟨eY⟩ := Cardinal.eq.mp (le_antisymm hY_le hα_le)
  let fam : Set α → α → Finset α := fun A x ↦
    let p := eY.symm x
    p.2 ⟨p.1.filter (· ∈ A), Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  refine ⟨fam, fun S v ↦ ?_⟩
  let aDefault : α := Nonempty.some inferInstance
  let sep : S × S → α := fun p ↦
    if h : ∃ w : α, (w ∈ p.1.1) ≠ (w ∈ p.2.1) then h.choose else aDefault
  let s : Finset α := (Finset.univ : Finset (S × S)).image sep
  have hinj : ∀ A ∈ S, ∀ B ∈ S, s.filter (· ∈ A) = s.filter (· ∈ B) → A = B := by
    intro A hA B hB hfilt
    by_contra hne
    have hex : ∃ w : α, (w ∈ A) ≠ (w ∈ B) := by
      by_contra hall
      push Not at hall
      exact hne (Set.ext fun w ↦ eq_iff_iff.mp (hall w))
    let w := sep (⟨A, hA⟩, ⟨B, hB⟩)
    have hw_mem : w ∈ s := Finset.mem_image.mpr ⟨(⟨A, hA⟩, ⟨B, hB⟩), Finset.mem_univ _, rfl⟩
    have hw_spec : (w ∈ A) ≠ (w ∈ B) := by
      dsimp only [w, sep]
      rw [dite_eq_left hex]
      exact hex.choose_spec
    have hiff : w ∈ s.filter (· ∈ A) ↔ w ∈ s.filter (· ∈ B) := by rw [hfilt]
    simp only [Finset.mem_filter, hw_mem, true_and] at hiff
    exact hw_spec (propext hiff)
  let φ : s.powerset → Finset α := fun t ↦
    if h : ∃ A ∈ S, s.filter (· ∈ A) = t.1 then v h.choose else ∅
  refine ⟨eY ⟨s, φ⟩, fun A hA ↦ ?_⟩
  dsimp only [fam]
  rw [eY.symm_apply_apply]
  dsimp only [φ]
  have hex : ∃ B ∈ S, s.filter (· ∈ B) = s.filter (· ∈ A) := ⟨A, hA, rfl⟩
  rw [dite_eq_left hex]
  congr 1
  exact hinj hex.choose hex.choose_spec.1 A hA hex.choose_spec.2

private def IsIndepMod {α : Type*} (fam : Set α → α → Finset α)
    (F : Filter α) (H : Set (Set α)) : Prop :=
  ∀ (S : Finset (Set α)), (↑S ⊆ H) → ∀ (v : Set α → Finset α) (A : Set α), A ∈ F →
    ∃ x ∈ A, ∀ a ∈ S, fam a x = v a

private lemma isIndepMod_decide {α : Type*} {fam : Set α → α → Finset α}
    {F : Filter α} {H : Set (Set α)} (hFH : IsIndepMod fam F H) (E : Set α) :
    ∃ (F' : Filter α) (D : Finset (Set α)),
      F' ≤ F ∧ (↑D ⊆ H) ∧ (E ∈ F' ∨ Eᶜ ∈ F') ∧ IsIndepMod fam F' (H \ ↑D) := by
  classical
  by_cases hE : IsIndepMod fam (F ⊓ Filter.principal E) H
  · refine ⟨F ⊓ Filter.principal E, ∅, inf_le_left, by simp, Or.inl ?_, by simpa using hE⟩
    exact Filter.mem_inf_of_right (Filter.mem_principal_self E)
  · unfold IsIndepMod at hE
    push Not at hE
    obtain ⟨D, hDH, v₀, B, hB_mem, hB_no⟩ := hE
    have hA₀ : {x : α | x ∈ E → x ∈ B} ∈ F := Filter.mem_inf_principal.mp hB_mem
    let C : Set α := {x : α | ∀ a ∈ D, fam a x = v₀ a}
    refine ⟨F ⊓ Filter.principal C, D, inf_le_left, hDH, Or.inr ?_, ?_⟩
    · refine Filter.mem_inf_principal.mpr (Filter.mem_of_superset hA₀ fun x hx hxC hxE ↦ ?_)
      obtain ⟨a, haD, hne⟩ := hB_no x (hx hxE)
      exact hne (hxC a haD)
    · intro S hS v W hW
      have hA : {x : α | x ∈ C → x ∈ W} ∈ F := Filter.mem_inf_principal.mp hW
      have hSD_sub : (↑(S ∪ D) : Set (Set α)) ⊆ H := by
        rw [Finset.coe_union]
        exact Set.union_subset (hS.trans Set.sdiff_subset) hDH
      let v' : Set α → Finset α := fun a ↦ if a ∈ D then v₀ a else v a
      obtain ⟨x, hxA, hxf⟩ := hFH (S ∪ D) hSD_sub v' _ hA
      have hxC : x ∈ C := fun a haD ↦ by
        have := hxf a (Finset.mem_union_right S haD)
        simpa [v', haD] using this
      refine ⟨x, hxA hxC, fun a haS ↦ ?_⟩
      have ha_notD : a ∉ D := (hS haS).2
      have := hxf a (Finset.mem_union_left D haS)
      simpa [v', ha_notD] using this

private lemma isIndepMod_good_step {α : Type*} [DecidableEq α] {fam : Set α → α → Finset α}
    {F : Filter α} {H : Set (Set α)} (hFH : IsIndepMod fam F H)
    {a : Set α} (ha : a ∈ H) {g : Finset α → Set α}
    (hg_anti : Antitone g) (hg_mem : ∀ t : Finset α, g t ∈ F) :
    ∃ (F' : Filter α) (h : Finset α → Set α),
      F' ≤ F ∧ (∀ t, h t ⊆ g t) ∧ (∀ t₁ t₂, h (t₁ ∪ t₂) = h t₁ ∩ h t₂) ∧
      (∀ t, h t ∈ F') ∧ IsIndepMod fam F' (H \ {a}) := by
  classical
  let h : Finset α → Set α := fun t ↦ {x : α | t ⊆ fam a x ∧ x ∈ g (fam a x)}
  have hh_sub : ∀ t, h t ⊆ g t := fun t x hx ↦ hg_anti hx.1 hx.2
  have hh_union : ∀ t₁ t₂, h (t₁ ∪ t₂) = h t₁ ∩ h t₂ := fun t₁ t₂ ↦ by
    ext x
    simp only [h, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.union_subset_iff]
    tauto
  have hdir : Directed (· ≥ ·) (fun t : Finset α ↦ Filter.principal (h t)) := by
    intro t₁ t₂
    refine ⟨t₁ ∪ t₂, ?_, ?_⟩ <;>
      simp only [ge_iff_le, Filter.principal_mono, hh_union]
    · exact Set.inter_subset_left
    · exact Set.inter_subset_right
  let F' : Filter α := F ⊓ ⨅ t : Finset α, Filter.principal (h t)
  refine ⟨F', h, inf_le_left, hh_sub, hh_union, fun t ↦ ?_, ?_⟩
  · exact Filter.mem_inf_of_right
      (Filter.mem_iInf_of_mem t (Filter.mem_principal_self (h t)))
  · intro S hS v W hW
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_inf_iff.mp hW
    obtain ⟨t, htB⟩ := (Filter.mem_iInf_of_directed hdir B).mp hB
    have hAg : A ∩ g t ∈ F := Filter.inter_mem hA (hg_mem t)
    have hsub : (↑(insert a S) : Set (Set α)) ⊆ H := by
      rw [Finset.coe_insert]
      exact Set.insert_subset ha (hS.trans Set.sdiff_subset)
    obtain ⟨x, ⟨hxA, hxg⟩, hxf⟩ := hFH (insert a S) hsub (Function.update v a t) _ hAg
    have hxa : fam a x = t := by
      simpa using hxf a (Finset.mem_insert_self a S)
    have hxh : x ∈ h t := ⟨hxa ▸ Finset.Subset.rfl, hxa.symm ▸ hxg⟩
    refine ⟨x, hAB ▸ ⟨hxA, htB hxh⟩, fun b hbS ↦ ?_⟩
    have hba : b ≠ a := (hS hbS).2
    simpa [hba] using hxf b (Finset.mem_insert_of_mem hbS)

private theorem exists_isSeqCountablyIncomplete_isKappaGood_succ_of_infinite
    (α : Type u) [Infinite α] :
    ∃ U : Ultrafilter α,
      PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter α) ∧
      PaperLib.Filter.IsKappaGood (U : Filter α) (Order.succ #α) := by
  classical
  obtain ⟨fam, hfam_indep⟩ := exists_indep_finset_family α
  have hα_inf : ℵ₀ ≤ #α := Cardinal.aleph0_le_mk α
  have hpow_gt : #α < (2 : Cardinal.{u}) ^ #α := Cardinal.cantor #α
  have hpow_inf : ℵ₀ ≤ (2 : Cardinal.{u}) ^ #α := hα_inf.trans hpow_gt.le
  let a₀ : Set α := ∅
  let H₀ : Set (Set α) := {a₀}ᶜ
  let K : ℕ → Set α := fun n ↦ {x : α | n ≤ (fam a₀ x).card}
  have hK_dir : Directed (· ≥ ·) (fun n : ℕ ↦ Filter.principal (K n)) := by
    intro m n
    refine ⟨max m n, ?_, ?_⟩ <;>
      simp only [ge_iff_le, Filter.principal_mono]
    · exact fun x hx ↦ (le_max_left m n).trans hx
    · exact fun x hx ↦ (le_max_right m n).trans hx
  let F₀ : Filter α := ⨅ n : ℕ, Filter.principal (K n)
  have hF₀_inc : PaperLib.Filter.IsSeqCountablyIncomplete F₀ := by
    refine ⟨K, fun n ↦ Filter.mem_iInf_of_mem n (Filter.mem_principal_self (K n)), ?_⟩
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, K, not_forall,
      not_le]
    exact ⟨(fam a₀ x).card + 1, Nat.lt_succ_self _⟩
  have hF₀_indep : IsIndepMod fam F₀ H₀ := by
    intro S hS v A hA
    obtain ⟨N, hNA⟩ := (Filter.mem_iInf_of_directed hK_dir A).mp hA
    obtain ⟨t₀, -, ht₀⟩ := (Set.infinite_univ (α := α)).exists_subset_card_eq N
    obtain ⟨x, hxf⟩ := hfam_indep (insert a₀ S) (Function.update v a₀ t₀)
    have hxa₀ : fam a₀ x = t₀ := by simpa using hxf a₀ (Finset.mem_insert_self a₀ S)
    refine ⟨x, hNA (by simp [K, hxa₀, ht₀]), fun b hbS ↦ ?_⟩
    have hba₀ : b ≠ a₀ := hS hbS
    simpa [hba₀] using hxf b (Finset.mem_insert_of_mem hbS)
  let θ : Ordinal.{u} := ((2 : Cardinal.{u}) ^ #α).ord
  have hθ_lim : Order.IsSuccLimit θ := Cardinal.isSuccLimit_ord hpow_inf
  have hθ_card : θ.card = (2 : Cardinal.{u}) ^ #α := Cardinal.card_ord _
  let Task := Set α ⊕ (Finset α → Set α)
  have hTask_card : #Task = (2 : Cardinal.{u}) ^ #α := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_set, Cardinal.mk_arrow,
      Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_set, Cardinal.mk_finset_of_infinite α,
      ← Cardinal.power_mul, Cardinal.mul_eq_self hα_inf]
    exact Cardinal.add_eq_left hpow_inf le_rfl
  have hSched_card : #(Set.Iio θ) = #(Set.Iio θ × ULift.{u + 1, u} Task) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift,
      Ordinal.cardinalMk_Iio, hθ_card, hTask_card]
    have hlift_inf : ℵ₀ ≤ Cardinal.lift.{u + 1} ((2 : Cardinal.{u}) ^ #α) := by
      simpa using Cardinal.lift_le.{u + 1}.mpr hpow_inf
    exact (Cardinal.mul_eq_self hlift_inf).symm
  obtain ⟨eSched⟩ := Cardinal.eq.mp hSched_card
  let sched : Set.Iio θ → Task := fun ξ ↦ (eSched ξ).2.down
  have hsched_cofinal : ∀ (ξ₀ : Ordinal.{u}), ξ₀ < θ → ∀ task : Task,
      ∃ (ξ : Ordinal.{u}) (hξ : ξ < θ), ξ₀ ≤ ξ ∧ sched ⟨ξ, hξ⟩ = task := by
    intro ξ₀ hξ₀ task
    by_contra h
    push Not at h
    have hlt : ∀ η : Set.Iio θ, (eSched.symm (η, ⟨task⟩)).1 < ξ₀ := fun η ↦ by
      by_contra hge
      push Not at hge
      have hspec := h (eSched.symm (η, ⟨task⟩)).1 (eSched.symm (η, ⟨task⟩)).2 hge
      apply hspec
      dsimp only [sched]
      rw [eSched.apply_symm_apply]
    let emb : Set.Iio θ → Set.Iio ξ₀ := fun η ↦ ⟨(eSched.symm (η, ⟨task⟩)).1, hlt η⟩
    have hemb_inj : Function.Injective emb := fun η₁ η₂ heq ↦ by
      have hval : (emb η₁).1 = (emb η₂).1 := congrArg Subtype.val heq
      have h1 : eSched.symm (η₁, ⟨task⟩) = eSched.symm (η₂, ⟨task⟩) := Subtype.ext hval
      exact congrArg Prod.fst (eSched.symm.injective h1)
    have hle : #(Set.Iio θ) ≤ #(Set.Iio ξ₀) := Cardinal.mk_le_of_injective hemb_inj
    rw [Ordinal.cardinalMk_Iio, Ordinal.cardinalMk_Iio, Cardinal.lift_le, hθ_card] at hle
    exact not_lt_of_ge hle (Cardinal.lt_ord.mp hξ₀)
  let step : Ordinal.{u} → Filter α × Set (Set α) → Filter α × Set (Set α) := fun o st ↦
    if ho : o < θ then
      if hI : IsIndepMod fam st.1 (H₀ \ st.2) then
        match sched ⟨o, ho⟩ with
        | Sum.inl E =>
          let ex := isIndepMod_decide hI E
          (ex.choose, st.2 ∪ (ex.choose_spec.choose : Set (Set α)))
        | Sum.inr g =>
          if hga : Antitone g ∧ (∀ t, g t ∈ st.1) ∧ (H₀ \ st.2).Nonempty then
            let ex := isIndepMod_good_step hI hga.2.2.choose_spec hga.1 hga.2.1
            (ex.choose, st.2 ∪ {hga.2.2.choose})
          else st
      else st
    else st
  have hstep_prop : ∀ o st,
      (step o st).1 ≤ st.1 ∧ st.2 ⊆ (step o st).2 ∧
      ∃ D : Finset (Set α), (step o st).2 = st.2 ∪ ↑D := by
    intro o st
    dsimp only [step]
    split_ifs with ho hI
    · cases hsc : sched ⟨o, ho⟩ with
      | inl E =>
        dsimp only
        have hspec := (isIndepMod_decide hI E).choose_spec.choose_spec
        exact ⟨hspec.1, Set.subset_union_left, _, rfl⟩
      | inr g =>
        dsimp only
        split_ifs with hga
        · have hspec :=
            (isIndepMod_good_step hI hga.2.2.choose_spec hga.1 hga.2.1).choose_spec.choose_spec
          exact ⟨hspec.1, Set.subset_union_left, {hga.2.2.choose}, by simp⟩
        · exact ⟨le_rfl, Set.Subset.rfl, ∅, by simp⟩
    · exact ⟨le_rfl, Set.Subset.rfl, ∅, by simp⟩
    · exact ⟨le_rfl, Set.Subset.rfl, ∅, by simp⟩
  have hstep_indep : ∀ o st, IsIndepMod fam st.1 (H₀ \ st.2) →
      IsIndepMod fam (step o st).1 (H₀ \ (step o st).2) := by
    intro o st hI
    dsimp only [step]
    split_ifs with ho
    · cases hsc : sched ⟨o, ho⟩ with
      | inl E =>
        dsimp only
        have hspec := (isIndepMod_decide hI E).choose_spec.choose_spec
        rw [← Set.sdiff_sdiff]
        exact hspec.2.2.2
      | inr g =>
        dsimp only
        split_ifs with hga
        · have hspec :=
            (isIndepMod_good_step hI hga.2.2.choose_spec hga.1 hga.2.1).choose_spec.choose_spec
          rw [← Set.sdiff_sdiff]
          exact hspec.2.2.2.2
        · exact hI
    · exact hI
  let S : Ordinal.{u} → Filter α × Set (Set α) := fun o ↦
    Ordinal.limitRecOn o (F₀, ∅) step fun l _ rec ↦
      (⨅ ξ : Set.Iio l, (rec ξ.1 ξ.2).1, ⋃ ξ : Set.Iio l, (rec ξ.1 ξ.2).2)
  have hS_mono : ∀ o : Ordinal.{u}, ∀ ξ ≤ o, (S o).1 ≤ (S ξ).1 ∧ (S ξ).2 ⊆ (S o).2 := by
    intro o
    refine Ordinal.limitRecOn o (fun ξ hξ ↦ ?_) (fun o ih ξ hξ ↦ ?_) (fun l hl ih ξ hξ ↦ ?_)
    · rw [le_bot_iff.mp hξ]
      exact ⟨le_rfl, Set.Subset.rfl⟩
    · rcases eq_or_lt_of_le hξ with rfl | hlt
      · exact ⟨le_rfl, Set.Subset.rfl⟩
      · rw [show S (o + 1) = step o (S o) from Ordinal.limitRecOn_add_one ..]
        have hle : ξ ≤ o := Order.le_of_lt_add_one hlt
        have h1 := ih ξ hle
        have h2 := hstep_prop o (S o)
        exact ⟨h2.1.trans h1.1, h1.2.trans h2.2.1⟩
    · rcases eq_or_lt_of_le hξ with rfl | hlt
      · exact ⟨le_rfl, Set.Subset.rfl⟩
      · rw [show S l = (⨅ η : Set.Iio l, (S η.1).1, ⋃ η : Set.Iio l, (S η.1).2) from
          Ordinal.limitRecOn_limit _ _ _ _ hl]
        exact ⟨iInf_le (fun η : Set.Iio l ↦ (S η.1).1) ⟨ξ, hlt⟩,
          Set.subset_iUnion (fun η : Set.Iio l ↦ (S η.1).2) ⟨ξ, hlt⟩⟩
  have hS_indep : ∀ o : Ordinal.{u}, IsIndepMod fam (S o).1 (H₀ \ (S o).2) := by
    intro o
    refine Ordinal.limitRecOn o ?_ (fun o ih ↦ ?_) (fun l hl ih ↦ ?_)
    · rw [show S 0 = (F₀, ∅) from Ordinal.limitRecOn_zero ..]
      simpa using hF₀_indep
    · rw [show S (o + 1) = step o (S o) from Ordinal.limitRecOn_add_one ..]
      exact hstep_indep o (S o) ih
    · rw [show S l = (⨅ η : Set.Iio l, (S η.1).1, ⋃ η : Set.Iio l, (S η.1).2) from
        Ordinal.limitRecOn_limit _ _ _ _ hl]
      have hne : Nonempty (Set.Iio l) := ⟨⟨0, hl.pos⟩⟩
      have hdir : Directed (· ≥ ·) (fun η : Set.Iio l ↦ (S η.1).1) := fun η₁ η₂ ↦
        ⟨⟨max η₁.1 η₂.1, Set.mem_Iio.mpr (max_lt η₁.2 η₂.2)⟩,
          (hS_mono _ _ (le_max_left _ _)).1, (hS_mono _ _ (le_max_right _ _)).1⟩
      intro T hT v A hA
      obtain ⟨η, hAη⟩ := (Filter.mem_iInf_of_directed hdir A).mp hA
      have hTη : (↑T : Set (Set α)) ⊆ H₀ \ (S η.1).2 := fun a ha ↦
        ⟨(hT ha).1, fun hmem ↦ (hT ha).2 (Set.mem_iUnion.mpr ⟨η, hmem⟩)⟩
      exact ih η.1 η.2 T hTη v A hAη
  have hS_small : ∀ o : Ordinal.{u}, #((S o).2) ≤ max ℵ₀ o.card := by
    intro o
    refine Ordinal.limitRecOn o ?_ (fun o ih ↦ ?_) (fun l hl ih ↦ ?_)
    · rw [show S 0 = (F₀, ∅) from Ordinal.limitRecOn_zero ..]
      simp
    · rw [show S (o + 1) = step o (S o) from Ordinal.limitRecOn_add_one ..]
      obtain ⟨D, hD⟩ := (hstep_prop o (S o)).2.2
      rw [hD]
      have hD_le : #(D : Set (Set α)) ≤ ℵ₀ := by
        have : Finite (D : Set (Set α)) := D.finite_toSet
        exact Cardinal.mk_le_aleph0
      have hmax : max ℵ₀ o.card ≤ max ℵ₀ (o + 1).card :=
        max_le_max_left _ (Ordinal.card_le_card (Order.le_succ o))
      calc #((S o).2 ∪ ↑D : Set (Set α))
          ≤ #((S o).2) + #(D : Set (Set α)) := Cardinal.mk_union_le _ _
        _ ≤ max ℵ₀ o.card + ℵ₀ := add_le_add ih hD_le
        _ = max ℵ₀ o.card := Cardinal.add_eq_left (le_max_left _ _) (le_max_left _ _)
        _ ≤ max ℵ₀ (o + 1).card := hmax
    · rw [show S l = (⨅ η : Set.Iio l, (S η.1).1, ⋃ η : Set.Iio l, (S η.1).2) from
        Ordinal.limitRecOn_limit _ _ _ _ hl]
      dsimp only
      rw [← Cardinal.lift_le.{u + 1, u}]
      have h1 := Cardinal.mk_iUnion_le_lift (fun η : Set.Iio l ↦ (S η.1).2)
      have h2 : (⨆ η : Set.Iio l, Cardinal.lift.{u + 1} #((S η.1).2)) ≤
          Cardinal.lift.{u + 1} (max ℵ₀ l.card) := by
        refine ciSup_le' fun η ↦ Cardinal.lift_le.{u + 1}.mpr ?_
        exact (ih η.1 η.2).trans (max_le_max_left _ (Ordinal.card_le_card η.2.le))
      have h3 : Cardinal.lift.{u} #(Set.Iio l) = Cardinal.lift.{u + 1} l.card := by
        rw [Ordinal.cardinalMk_Iio, Cardinal.lift_id'.{u, u + 1}]
      have h4 : Cardinal.lift.{u + 1} l.card * Cardinal.lift.{u + 1} (max ℵ₀ l.card) ≤
          Cardinal.lift.{u + 1} (max ℵ₀ l.card) := by
        rw [← Cardinal.lift_mul, Cardinal.lift_le]
        calc l.card * max ℵ₀ l.card
            ≤ max ℵ₀ l.card * max ℵ₀ l.card := by gcongr; exact le_max_right _ _
          _ = max ℵ₀ l.card := Cardinal.mul_eq_self (le_max_left _ _)
      exact h1.trans ((by gcongr : Cardinal.lift.{u} #(Set.Iio l) * _ ≤ _).trans (h3 ▸ h4))
  have hH_ne : ∀ o < θ, (H₀ \ (S o).2).Nonempty := by
    intro o ho
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have huniv : (Set.univ : Set (Set α)) ⊆ {a₀} ∪ (S o).2 := fun A _ ↦ by
      by_cases hA : A = a₀
      · exact Or.inl hA
      · right
        by_contra hnot
        have : A ∈ H₀ \ (S o).2 := ⟨hA, hnot⟩
        rw [hemp] at this
        exact this
    have hlt_pow : #((S o).2) < (2 : Cardinal.{u}) ^ #α :=
      (hS_small o).trans_lt (max_lt (hα_inf.trans_lt hpow_gt) (Cardinal.lt_ord.mp ho))
    have hle : (2 : Cardinal.{u}) ^ #α ≤ 1 + #((S o).2) := by
      calc (2 : Cardinal.{u}) ^ #α
          = #(Set α) := (Cardinal.mk_set).symm
        _ = #(Set.univ : Set (Set α)) := (Cardinal.mk_univ).symm
        _ ≤ #({a₀} ∪ (S o).2 : Set (Set α)) := Cardinal.mk_le_mk_of_subset huniv
        _ ≤ #({a₀} : Set (Set α)) + #((S o).2) := Cardinal.mk_union_le _ _
        _ = 1 + #((S o).2) := by rw [Cardinal.mk_singleton]
    have hlt2 : 1 + #((S o).2) < (2 : Cardinal.{u}) ^ #α :=
      Cardinal.add_lt_of_lt hpow_inf (Cardinal.one_lt_aleph0.trans_le hpow_inf) hlt_pow
    exact not_lt_of_ge hle hlt2
  let F_fin : Filter α := (S θ).1
  have hF_fin_neBot : F_fin.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    have hmem : (∅ : Set α) ∈ F_fin := hbot ▸ Filter.mem_bot
    obtain ⟨x, hx, -⟩ := hS_indep θ ∅ (by simp) (fun _ ↦ ∅) ∅ hmem
    exact hx
  have hF_fin_ultra : ∀ E : Set α, E ∈ F_fin ∨ Eᶜ ∈ F_fin := by
    intro E
    obtain ⟨ξ, hξ, -, hsc⟩ := hsched_cofinal 0 hθ_lim.pos (Sum.inl E)
    have hstep_eq : S (ξ + 1) = step ξ (S ξ) := Ordinal.limitRecOn_add_one ..
    have hdec : E ∈ (S (ξ + 1)).1 ∨ Eᶜ ∈ (S (ξ + 1)).1 := by
      rw [hstep_eq]
      dsimp only [step]
      rw [dite_eq_left hξ, dite_eq_left (hS_indep ξ), hsc]
      exact (isIndepMod_decide (hS_indep ξ) E).choose_spec.choose_spec.2.2.1
    have hle : F_fin ≤ (S (ξ + 1)).1 := (hS_mono θ (ξ + 1) (hθ_lim.add_one_lt hξ).le).1
    exact hdec.imp (fun h ↦ hle h) (fun h ↦ hle h)
  let U : Ultrafilter α := Ultrafilter.of F_fin
  have hU_eq : (U : Filter α) = F_fin := by
    refine le_antisymm (Ultrafilter.of_le F_fin) fun A hA ↦ ?_
    rcases hF_fin_ultra A with h | h
    · exact h
    · exfalso
      have h1 : A ∈ (U : Filter α) := hA
      have h2 : Aᶜ ∈ (U : Filter α) := Ultrafilter.of_le F_fin h
      exact U.empty_notMem (by simpa using Filter.inter_mem h1 h2)
  refine ⟨U, ?_, ?_⟩
  · rw [hU_eq]
    have hle0 : F_fin ≤ F₀ := by
      have h := (hS_mono θ 0 bot_le).1
      rwa [show S 0 = (F₀, ∅) from Ordinal.limitRecOn_zero ..] at h
    exact hF₀_inc.mono hle0
  · rw [hU_eq, PaperLib.Filter.isKappaGood_succ_iff_of_card_eq (β := α) rfl]
    intro φ
    let g : Finset α → Set α := fun t ↦ (φ ((PaperLib.Filter.powcofEquivFinset α).symm t) : Set α)
    have hg_anti : Antitone g := fun s t hst ↦ by
      have hle : (PaperLib.Filter.powcofEquivFinset α).symm t ≤
          (PaperLib.Filter.powcofEquivFinset α).symm s := by
        rw [PaperLib.Filter.toSublattice_le_iff]
        exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hst)
      exact PaperLib.Filter.toSublattice_le_iff.mp (φ.monotone hle)
    have hg_mem : ∀ t : Finset α, g t ∈ F_fin := fun t ↦
      PaperLib.Filter.mem_toSublattice.mp (φ ((PaperLib.Filter.powcofEquivFinset α).symm t)).2
    have hF_fin_eq : F_fin = ⨅ η : Set.Iio θ, (S η.1).1 :=
      congrArg Prod.fst (show S θ = (⨅ η : Set.Iio θ, (S η.1).1, ⋃ η : Set.Iio θ, (S η.1).2) from
        Ordinal.limitRecOn_limit _ _ _ _ hθ_lim)
    have hdirθ : Directed (· ≥ ·) (fun η : Set.Iio θ ↦ (S η.1).1) := fun η₁ η₂ ↦
      ⟨⟨max η₁.1 η₂.1, Set.mem_Iio.mpr (max_lt η₁.2 η₂.2)⟩,
        (hS_mono _ _ (le_max_left _ _)).1, (hS_mono _ _ (le_max_right _ _)).1⟩
    have hex_stage : ∀ t : Finset α, ∃ η : Ordinal.{u}, η < θ ∧ g t ∈ (S η).1 := fun t ↦ by
      have : Nonempty (Set.Iio θ) := ⟨⟨0, hθ_lim.pos⟩⟩
      have hmem : g t ∈ ⨅ η : Set.Iio θ, (S η.1).1 := hF_fin_eq ▸ hg_mem t
      obtain ⟨η, hη⟩ := (Filter.mem_iInf_of_directed hdirθ (g t)).mp hmem
      exact ⟨η.1, η.2, hη⟩
    choose μ hμ_lt hμ_mem using hex_stage
    have hcof : #(Finset α) < θ.cof := by
      rw [Cardinal.mk_finset_of_infinite α]
      exact Cardinal.lt_cof_ord_power hα_inf one_lt_two
    let ξ₀ : Ordinal.{u} := ⨆ t : Finset α, μ t
    have hξ₀_lt : ξ₀ < θ := Ordinal.iSup_lt_of_lt_cof hcof hμ_lt
    obtain ⟨ξ, hξ_lt, hξ_ge, hsc⟩ := hsched_cofinal ξ₀ hξ₀_lt (Sum.inr g)
    have hbdd : BddAbove (Set.range μ) := ⟨θ, fun _ ⟨t, ht⟩ ↦ ht ▸ (hμ_lt t).le⟩
    have hg_ξ : ∀ t : Finset α, g t ∈ (S ξ).1 := fun t ↦
      (hS_mono ξ (μ t) ((le_ciSup hbdd t).trans hξ_ge)).1 (hμ_mem t)
    have hga : Antitone g ∧ (∀ t, g t ∈ (S ξ).1) ∧ (H₀ \ (S ξ).2).Nonempty :=
      ⟨hg_anti, hg_ξ, hH_ne ξ hξ_lt⟩
    let ex := isIndepMod_good_step (hS_indep ξ) hga.2.2.choose_spec hga.1 hga.2.1
    let h : Finset α → Set α := ex.choose_spec.choose
    have hh_spec := ex.choose_spec.choose_spec
    have hF_step : (S (ξ + 1)).1 = ex.choose := by
      rw [show S (ξ + 1) = step ξ (S ξ) from Ordinal.limitRecOn_add_one ..]
      dsimp only [step]
      rw [dite_eq_left hξ_lt, dite_eq_left (hS_indep ξ), hsc]
      dsimp only
      rw [dite_eq_left hga]
    have hh_mem_fin : ∀ t : Finset α, h t ∈ F_fin := fun t ↦ by
      have hle : F_fin ≤ (S (ξ + 1)).1 := (hS_mono θ (ξ + 1) (hθ_lim.add_one_lt hξ_lt).le).1
      exact hle (hF_step ▸ hh_spec.2.2.2.1 t)
    refine ⟨{
      toFun := fun x ↦ ⟨h (PaperLib.Filter.powcofEquivFinset α x),
        PaperLib.Filter.mem_toSublattice.mpr (hh_mem_fin _)⟩
      map_inf' := fun x y ↦ Subtype.ext (by
        have hunion : PaperLib.Filter.powcofEquivFinset α (x ⊓ y) =
            PaperLib.Filter.powcofEquivFinset α x ∪ PaperLib.Filter.powcofEquivFinset α y := by
          ext c
          simp [PaperLib.Filter.powcofEquivFinset_apply, Set.Finite.mem_toFinset]
        change h (PaperLib.Filter.powcofEquivFinset α (x ⊓ y)) =
          h (PaperLib.Filter.powcofEquivFinset α x) ∩ h (PaperLib.Filter.powcofEquivFinset α y)
        rw [hunion]
        exact hh_spec.2.2.1 _ _) }, fun x ↦ ?_⟩
    rw [PaperLib.Filter.toSublattice_le_iff]
    change h (PaperLib.Filter.powcofEquivFinset α x) ⊆ (φ x : Set α)
    calc h (PaperLib.Filter.powcofEquivFinset α x)
        ⊆ g (PaperLib.Filter.powcofEquivFinset α x) := hh_spec.2.1 _
      _ = (φ x : Set α) := by simp [g]

/-- **Proposition 5.8(2) (`satunivcopy`)**: For every infinite cardinal `κ` (`ℵ₀ ≤ κ`) and every
internal element `z : M`, there exist a standard index set `I` and a `κ⁺`-good element
`w ∈_M e I` such that `z` is `w`-standard. -/
theorem exists_isKappaPlusGoodW_with_mem [IsBSTExtension e]
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (z : M) :
    ∃ (I : ZFSet.{u}) (w : M) (hw : memM w (e I)),
      IsKappaPlusGoodW e I w hw κ ∧ IsWStandard e w z := by
  classical
  obtain ⟨J, hz⟩ := IsBSTExtension.bounded (e := e) z
  let I₀ : ZFSet.{u} := κ.ord.toZFSet
  have hI₀_card : #↥I₀ = Cardinal.lift.{u + 1, u} κ := by
    rw [ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet, Cardinal.card_ord]
  have hI₀_inf : Infinite ↥I₀ := by
    rw [← Cardinal.aleph0_le_mk_iff, hI₀_card]
    simpa using Cardinal.lift_le.{u + 1, u}.mpr hκ
  obtain ⟨U₀, hU₀_inc, hU₀_good⟩ :=
    exists_isSeqCountablyIncomplete_isKappaGood_succ_of_infinite ↥I₀
  have hU₀_good' : PaperLib.Filter.IsKappaGood (U₀ : Filter ↥I₀) (Order.succ κ) := by
    rw [PaperLib.Filter.isKappaGood_succ_iff]
    have h0 : PaperLib.Filter.IsGood (U₀ : Filter ↥I₀)
        (PaperLib.Filter.toSublattice (Filter.cofinite : Filter (#↥I₀).ord.ToType)) :=
      PaperLib.Filter.isKappaGood_succ_iff.mp hU₀_good
    have hcard : #(ULift.{u + 1, u} κ.ord.ToType) = #(#↥I₀).ord.ToType := by
      rw [Cardinal.mk_uLift, Cardinal.mk_ord_toType, Cardinal.mk_ord_toType, hI₀_card]
    obtain ⟨eqv⟩ := Cardinal.eq.mp hcard
    exact PaperLib.Filter.isGood_iff.mpr ((PaperLib.Filter.isGood_iff.mp h0).powcof_of_embedding
      (Equiv.ulift.symm.toEmbedding.trans eqv.toEmbedding))
  let U_z : Ultrafilter ↥J := bstUltrafilter e J z hz
  let Uprod : Ultrafilter (↥I₀ × ↥J) := U₀.fubiniProd U_z
  have hUprod_inc : PaperLib.Filter.IsSeqCountablyIncomplete (Uprod : Filter (↥I₀ × ↥J)) :=
    PaperLib.Ultrafilter.isSeqCountablyIncomplete_fubiniProd_left hU₀_inc U_z
  have hUprod_good : PaperLib.Filter.IsKappaGood (Uprod : Filter (↥I₀ × ↥J)) (Order.succ κ) :=
    PaperLib.Ultrafilter.isKappaGood_fubiniProd_of_isSeqCountablyIncomplete hU₀_inc hU₀_good' U_z
  let I : ZFSet.{u} := ZFSet.prod I₀ J
  let prodEquiv : ↥I₀ × ↥J ≃ ↥I :=
    { toFun := fun p ↦ ⟨ZFSet.pair p.1.1 p.2.1, ZFSet.pair_mem_prod.mpr ⟨p.1.2, p.2.2⟩⟩
      invFun := fun q ↦
        let hq := ZFSet.mem_prod.mp q.2
        ⟨⟨hq.choose, hq.choose_spec.1⟩,
          ⟨hq.choose_spec.2.choose, hq.choose_spec.2.choose_spec.1⟩⟩
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        apply Prod.ext <;> apply Subtype.ext
        · have hsp :=
            (ZFSet.mem_prod.mp (ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩)).choose_spec.2.choose_spec.2
          exact (ZFSet.pair_inj.mp hsp.symm).1
        · have hsp :=
            (ZFSet.mem_prod.mp (ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩)).choose_spec.2.choose_spec.2
          exact (ZFSet.pair_inj.mp hsp.symm).2
      right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext
        ((ZFSet.mem_prod.mp hq).choose_spec.2.choose_spec.2.symm) }
  let W : Ultrafilter ↥I := Uprod.map prodEquiv
  have hW_inc : PaperLib.Filter.IsSeqCountablyIncomplete (W : Filter ↥I) :=
    isSeqCountablyIncomplete_map_equiv Uprod hUprod_inc prodEquiv
  have hW_good : PaperLib.Filter.IsKappaGood (W : Filter ↥I) (Order.succ κ) :=
    isKappaGood_map_equiv Uprod hUprod_good prodEquiv
  let A : ZFSet.{u} := I.powerset.sep fun X ↦ {q : I | q.1 ∈ X} ∈ W
  have hI_mem_A : I ∈ A := by
    refine ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun _ h ↦ h, ?_⟩
    have huniv : {q : I | q.1 ∈ I} = Set.univ := Set.eq_univ_of_forall fun q ↦ q.2
    rw [huniv]
    exact W.univ_mem
  let yMemI : Language.set.Formula (Fin 2 ⊕ Fin 2) :=
    (Term.var (Sum.inl (Sum.inr 1))).bdMem (Term.var (Sum.inl (Sum.inl 0)))
  let pVar : Language.set.Term ((Fin 2 ⊕ Fin 2) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let yVar1 : Language.set.Term ((Fin 2 ⊕ Fin 2) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr 1))
  let zVar1 : Language.set.Term ((Fin 2 ⊕ Fin 2) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inl 1))
  let aVar1 : Language.set.Term ((Fin 2 ⊕ Fin 2) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr 0))
  let φ : Language.set.Formula (Fin 2 ⊕ Fin 2) :=
    yMemI ⊓ (isPairSetFormula pVar yVar1 zVar1 ⊓ pVar.bdMem aVar1).ex
  have hφ_iff : ∀ (X : A) (y : M),
      φ.Realize (Sum.elim ![e I₀, z] ![e X.1, y]) ↔
        memM y (e I₀) ∧ memM (pairM e y z) (e X.1) := by
    intro X y
    simp only [φ, yMemI, pVar, yVar1, zVar1, aVar1, Formula.Realize, BoundedFormula.realize_inf,
      BoundedFormula.realize_ex, Term.realize_bdMem, realize_isPairSetFormula, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, ← memM_iff]
    constructor
    · rintro ⟨hy, p, hp_pair, hpX⟩
      exact ⟨hy, eq_pairM_of_isPairM e (by simpa [Fin.snoc] using hp_pair) ▸
        by simpa [Fin.snoc] using hpX⟩
    · rintro ⟨hy, hpairX⟩
      exact ⟨hy, pairM e y z, by simpa [Fin.snoc] using isPairM_pairM e y z,
        by simpa [Fin.snoc] using hpairX⟩
  have hfin : ∀ s : Finset A, ∃ y : M,
      ∀ X ∈ s, φ.Realize (Sum.elim ![e I₀, z] ![e X.1, y]) := by
    intro s
    let S : Set (↥I₀ × ↥J) := ⋂ X ∈ s, prodEquiv ⁻¹' {q : I | q.1 ∈ X.1}
    have hS_mem : S ∈ Uprod :=
      (Filter.biInter_finset_mem s).mpr fun X _ ↦ Ultrafilter.mem_map.mp (ZFSet.mem_sep.mp X.2).2
    have hU₀_mem : {i : ↥I₀ | {j : ↥J | (i, j) ∈ S} ∈ U_z} ∈ U₀ :=
      Ultrafilter.mem_fubiniProd_iff.mp hS_mem
    obtain ⟨i₀, hi₀⟩ := U₀.nonempty_of_mem hU₀_mem
    let T₀ : Set ↥J := {j : ↥J | (i₀, j) ∈ S}
    have hzT₀ : memM z (e (sepOfSet J T₀)) := (mem_bstUltrafilter_iff e hz).mp hi₀
    refine ⟨e i₀.1, fun X hXs ↦ (hφ_iff X (e i₀.1)).mpr ⟨(memM_e_iff e).mpr i₀.2, ?_⟩⟩
    let ψ : Language.set.Formula (Fin 3) :=
      ((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl 0)) |>.imp
        (isPairSetFormula (Term.var (Sum.inr (1 : Fin 2))) (Term.var (Sum.inl 1))
            (Term.var (Sum.inr (0 : Fin 2))) ⊓
          (Term.var (Sum.inr (1 : Fin 2))).bdMem (Term.var (Sum.inl 2))).ex).all
    let params : Fin 3 → ZFSet.{u} := ![sepOfSet J T₀, i₀.1, X.1]
    have hp0 : params 0 = sepOfSet J T₀ := rfl
    have hp1 : params 1 = i₀.1 := rfl
    have hp2 : params 2 = X.1 := rfl
    have hzf : ψ.Realize params := by
      simp only [ψ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_ex, BoundedFormula.realize_inf, Term.realize_bdMem,
        realize_isPairSetFormula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        ZFSet.relMap_memSymb, isPairM_zfSet_iff]
      intro b hb
      have hb' : b ∈ sepOfSet J T₀ := by simpa [hp0, Fin.snoc] using hb
      obtain ⟨hbJ, hbT₀⟩ := mem_sepOfSet_iff.mp hb'
      have hmemX := Set.mem_iInter₂.mp hbT₀ X hXs
      refine ⟨ZFSet.pair i₀.1 b, ?_, ?_⟩
      · simp [hp1, Fin.snoc]
      · simpa [hp2, prodEquiv, Fin.snoc] using hmemX
    have hM := (e.map_formula ψ params).mpr hzf
    simp only [ψ, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, Term.realize_bdMem,
      realize_isPairSetFormula, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, hp0, hp1, hp2, ← memM_iff] at hM
    obtain ⟨p, hp_pair, hpX⟩ := hM z (by simpa [Fin.snoc] using hzT₀)
    exact eq_pairM_of_isPairM e (by simpa [Fin.snoc] using hp_pair) ▸
      by simpa [Fin.snoc] using hpX
  obtain ⟨w₀, hw₀⟩ := (IsBSTExtension.bounded_idealization (e := e) φ ![e I₀, z] A).mp hfin
  have hw₀_I₀ : memM w₀ (e I₀) := ((hφ_iff ⟨I, hI_mem_A⟩ w₀).mp (hw₀ ⟨I, hI_mem_A⟩)).1
  have hw_I : memM (pairM e w₀ z) (e I) := memM_pairM_prod e hw₀_I₀ hz
  let w : M := pairM e w₀ z
  have hU_eq : bstUltrafilter e I w hw_I = W := by
    refine Ultrafilter.eq_of_le fun S hSW ↦ ?_
    have hS_A : sepOfSet I S ∈ A := by
      refine ZFSet.mem_sep.mpr
        ⟨ZFSet.mem_powerset.mpr (fun a ha ↦ (mem_sepOfSet_iff.mp ha).1), ?_⟩
      have hEq : {q : I | q.1 ∈ sepOfSet I S} = S := by
        ext q; simp [mem_sepOfSet_iff]
      rwa [hEq]
    exact (mem_bstUltrafilter_iff e hw_I).mpr
      ((hφ_iff ⟨sepOfSet I S, hS_A⟩ w₀).mp (hw₀ ⟨sepOfSet I S, hS_A⟩)).2
  refine ⟨I, w, hw_I, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rwa [hU_eq]
    · exact hU_eq ▸ hW_good
  · exact (isWStandard_iff e).mpr ⟨I, hw_I, zfSnd I₀ J, evalAt_zfSnd_pairM e hw₀_I₀ hz⟩

end KappaGoodSubuniverses

/-! ### Subsection 3.2 and Remark 5.5: Coding of External Sets -/

section CodingExternalSets

variable {M : Type w} [Language.set.Structure M] (e : ZFSet.{u} ↪ₑ[Language.set] M)

private lemma zfFun_mem_funs {I V : ZFSet.{u}} (f : I → V) :
    zfFun I (fun i ↦ (f i).1) ∈ ZFSet.funs I V := by
  rw [ZFSet.mem_funs]
  refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := mem_zfFun_iff.mp hp
    exact ZFSet.pair_mem_prod.mpr ⟨i.2, (f i).2⟩
  · refine ⟨(f ⟨a, ha⟩).1, pair_mem_zfFun_iff.mpr ⟨ha, rfl⟩, fun b hb ↦ ?_⟩
    exact (pair_mem_zfFun_iff.mp hb).2.symm

/-- Canonical equivalence between Lean functions `I → V` and `ZFSet`-graphs in `ZFSet.funs I V`. -/
noncomputable def zfFunEquiv (I V : ZFSet.{u}) : (I → V) ≃ ↥(ZFSet.funs I V) where
  toFun f := ⟨zfFun I (fun i ↦ (f i).1), zfFun_mem_funs f⟩
  invFun g i := ⟨((ZFSet.mem_funs.mp g.2).2 i.1 i.2).choose, by
    have hspec := ((ZFSet.mem_funs.mp g.2).2 i.1 i.2).choose_spec.1
    exact (ZFSet.pair_mem_prod.mp ((ZFSet.mem_funs.mp g.2).1 hspec)).2⟩
  left_inv f := by
    funext i
    apply Subtype.ext
    have hmem := ((ZFSet.mem_funs.mp (zfFun_mem_funs f)).2 i.1 i.2).choose_spec.1
    exact (pair_mem_zfFun_iff.mp hmem).2.symm
  right_inv g := by
    apply Subtype.ext
    ext p
    rw [mem_zfFun_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact ((ZFSet.mem_funs.mp g.2).2 i.1 i.2).choose_spec.1
    · intro hp
      obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp ((ZFSet.mem_funs.mp g.2).1 hp)
      refine ⟨⟨a, ha⟩, ?_⟩
      rw [((ZFSet.mem_funs.mp g.2).2 a ha).choose_spec.2 b hp]

/-- Forward evaluation of `zfFunEquiv`. -/
@[simp]
lemma zfFunEquiv_apply (I V : ZFSet.{u}) (f : I → V) :
    (zfFunEquiv I V f).1 = zfFun I (fun i ↦ (f i).1) := by
  rfl

/-- Inverse evaluation of `zfFunEquiv` recovers the graph `g.1` under `zfFun`. -/
@[simp]
lemma zfFun_zfFunEquiv_symm (I V : ZFSet.{u}) (g : ↥(ZFSet.funs I V)) :
    zfFun I (fun i ↦ ((zfFunEquiv I V).symm g i).1) = g.1 :=
  congrArg Subtype.val ((zfFunEquiv I V).apply_symm_apply g)

/-- **Representability into `V^I`** (Subsection 3.2): Every `w`-standard element `x ∈_M e V` is of
the form `evalAt e I (fun i ↦ (f i).1) w` for some standard function `f : I → V`. -/
theorem exists_fun_evalAt_eq_of_mem_isWStandard {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    {V : ZFSet.{u}} {x : M} (hxV : memM x (e V)) (hxw : IsWStandard e w x) :
    ∃ f : I → V, evalAt e I (fun i ↦ (f i).1) w = x := by
  let φ : Language.set.Formula (Fin 1 ⊕ Fin 1) :=
    (Term.var (Sum.inl (Sum.inr 0))).bdMem (Term.var (Sum.inl (Sum.inl 0)))
  have hφ : φ.Realize (Sum.elim (e ∘ ![V]) ![x]) := by
    simpa [φ, Formula.Realize, memM_iff] using hxV
  obtain ⟨g, hgw, hgV⟩ := wStandard_representability e φ ![V] hw hxw hφ
  refine ⟨fun i ↦ ⟨g i, ?_⟩, hgw⟩
  simpa [φ, Formula.Realize, ZFSet.relMap_memSymb] using hgV i

/-- **Definition 3.7 (`psiCode`, typed `Set (I → V)` form)**: The `(w, V)`-code of an external set
`X : Set M` consists of all `f : I → V` with `f(w) ∈ X`. -/
def psiCode (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X : Set M) : Set (I → V) :=
  { f : I → V | evalAt e I (fun i ↦ (f i).1) w ∈ X }

/-- Definitional unfolding of `psiCode`. -/
lemma psiCode_def (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X : Set M) :
    psiCode e I w V X = { f : I → V | evalAt e I (fun i ↦ (f i).1) w ∈ X } := by
  rfl

/-- Membership characterization of `psiCode`. -/
@[simp]
lemma mem_psiCode_iff {I : ZFSet.{u}} {w : M} {V : ZFSet.{u}} {X : Set M} {f : I → V} :
    f ∈ psiCode e I w V X ↔ evalAt e I (fun i ↦ (f i).1) w ∈ X := by
  rfl

/-- **Definition 3.7 (`psiCodeZF`, internal standard set `ZFSet.{u}` form)**:
$\Psi_{w,V}(\mathbf{X}) = {}^{\st}\{f \in V^I \mid f(w) \in \mathbf{X}\}$. -/
noncomputable def psiCodeZF (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X : Set M) : ZFSet.{u} :=
  stdSep e (ZFSet.funs I V) (fun f ↦ appM e f w ∈ X)

/-- Definitional unfolding of `psiCodeZF`. -/
lemma psiCodeZF_def (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X : Set M) :
    psiCodeZF e I w V X = stdSep e (ZFSet.funs I V) (fun f ↦ appM e f w ∈ X) := by
  rfl

/-- Standard membership characterization of `psiCodeZF`. -/
@[simp]
lemma mem_psiCodeZF_iff {I : ZFSet.{u}} {w : M} {V : ZFSet.{u}} {X : Set M} {g : ZFSet.{u}} :
    g ∈ psiCodeZF e I w V X ↔ g ∈ ZFSet.funs I V ∧ appM e (e g) w ∈ X :=
  mem_stdSep_iff e

/-- Correspondence between `psiCodeZF` and `psiCode` along `zfFunEquiv`. -/
lemma zfFun_mem_psiCodeZF_iff {I : ZFSet.{u}} {w : M} {V : ZFSet.{u}} {X : Set M} (f : I → V) :
    zfFun I (fun i ↦ (f i).1) ∈ psiCodeZF e I w V X ↔ f ∈ psiCode e I w V X := by
  rw [mem_psiCodeZF_iff, mem_psiCode_iff, evalAt_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(zfFunEquiv I V f).2, h⟩⟩

/-- **Proposition 3.8(1) (`rulesforpsi`)**: $\Psi_{w,V}(\emptyset) = \emptyset$. -/
@[simp]
theorem psiCode_empty (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) :
    psiCode e I w V ∅ = ∅ := by
  ext f; simp

/-- **Proposition 3.8(1) (`rulesforpsi`, `ZFSet` form)**: $\Psi_{w,V}(\emptyset) = \emptyset$. -/
@[simp]
theorem psiCodeZF_empty (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) :
    psiCodeZF e I w V ∅ = ∅ := by
  ext g; simp

/-- **Proposition 3.8(1) (`rulesforpsi`)**: For `X₁, X₂ ⊆ V ∩ 𝕊_w`,
`X₁ ⊆ X₂ ↔ psiCode e I w V X₁ ⊆ psiCode e I w V X₂`. -/
theorem subset_iff_psiCode_subset {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (V : ZFSet.{u})
    {X₁ X₂ : Set M} (hX₁ : X₁ ⊆ { x : M | memM x (e V) ∧ IsWStandard e w x }) :
    X₁ ⊆ X₂ ↔ psiCode e I w V X₁ ⊆ psiCode e I w V X₂ := by
  constructor
  · intro h f hf
    exact h hf
  · intro h x hx
    obtain ⟨hxV, hxw⟩ := hX₁ hx
    obtain ⟨f, rfl⟩ := exists_fun_evalAt_eq_of_mem_isWStandard e hw hxV hxw
    exact h hx

/-- **Proposition 3.8(1) (`rulesforpsi`, `ZFSet` form)**: For `X₁ ⊆ V ∩ 𝕊_w`,
`X₁ ⊆ X₂ ↔ psiCodeZF e I w V X₁ ⊆ psiCodeZF e I w V X₂`. -/
theorem subset_iff_psiCodeZF_subset {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (V : ZFSet.{u})
    {X₁ X₂ : Set M} (hX₁ : X₁ ⊆ { x : M | memM x (e V) ∧ IsWStandard e w x }) :
    X₁ ⊆ X₂ ↔ psiCodeZF e I w V X₁ ⊆ psiCodeZF e I w V X₂ := by
  constructor
  · intro h g hg
    obtain ⟨hgV, hgX⟩ := (mem_psiCodeZF_iff e).mp hg
    exact (mem_psiCodeZF_iff e).mpr ⟨hgV, h hgX⟩
  · intro h x hx
    obtain ⟨hxV, hxw⟩ := hX₁ hx
    obtain ⟨f, rfl⟩ := exists_fun_evalAt_eq_of_mem_isWStandard e hw hxV hxw
    have hf1 : zfFun I (fun i ↦ (f i).1) ∈ psiCodeZF e I w V X₁ :=
      (zfFun_mem_psiCodeZF_iff e f).mpr hx
    exact (zfFun_mem_psiCodeZF_iff e f).mp (h hf1)

/-- **Proposition 3.8(2) (`rulesforpsi`)**: $\Psi$ preserves binary unions. -/
@[simp]
theorem psiCode_union (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X₁ X₂ : Set M) :
    psiCode e I w V (X₁ ∪ X₂) = psiCode e I w V X₁ ∪ psiCode e I w V X₂ := by
  ext f; simp

/-- **Proposition 3.8(2) (`rulesforpsi`, `ZFSet` form)**: $\Psi$ preserves binary unions. -/
@[simp]
theorem psiCodeZF_union (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X₁ X₂ : Set M) :
    psiCodeZF e I w V (X₁ ∪ X₂) = psiCodeZF e I w V X₁ ∪ psiCodeZF e I w V X₂ := by
  ext g; simp only [mem_psiCodeZF_iff, ZFSet.mem_union, Set.mem_union]; tauto

/-- **Proposition 3.8(2) (`rulesforpsi`)**: $\Psi$ preserves binary intersections. -/
@[simp]
theorem psiCode_inter (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X₁ X₂ : Set M) :
    psiCode e I w V (X₁ ∩ X₂) = psiCode e I w V X₁ ∩ psiCode e I w V X₂ := by
  ext f; simp

/-- **Proposition 3.8(2) (`rulesforpsi`, `ZFSet` form)**: $\Psi$ preserves binary intersections. -/
@[simp]
theorem psiCodeZF_inter (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X₁ X₂ : Set M) :
    psiCodeZF e I w V (X₁ ∩ X₂) = psiCodeZF e I w V X₁ ∩ psiCodeZF e I w V X₂ := by
  ext g; simp only [mem_psiCodeZF_iff, ZFSet.mem_inter, Set.mem_inter_iff]; tauto

/-- **Proposition 3.8(3) (`rulesforpsi`)**: $\Psi$ preserves set differences. -/
@[simp]
theorem psiCode_sdiff (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X₁ X₂ : Set M) :
    psiCode e I w V (X₁ \ X₂) = psiCode e I w V X₁ \ psiCode e I w V X₂ := by
  ext f; simp

/-- **Proposition 3.8(3) (`rulesforpsi`, `ZFSet` form)**: $\Psi$ preserves set differences. -/
@[simp]
theorem psiCodeZF_sdiff (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X₁ X₂ : Set M) :
    psiCodeZF e I w V (X₁ \ X₂) = psiCodeZF e I w V X₁ \ psiCodeZF e I w V X₂ := by
  ext g; simp only [mem_psiCodeZF_iff, ZFSet.mem_sdiff, Set.mem_sdiff]; tauto

/-- **Subsection 3.2 (`rulesforpsi`, countable unions)**: $\Psi$ preserves countable unions. -/
@[simp]
theorem psiCode_iUnion_nat (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X : ℕ → Set M) :
    psiCode e I w V (⋃ n : ℕ, X n) = ⋃ n : ℕ, psiCode e I w V (X n) := by
  ext f; simp

/-- **Subsection 3.2 (`ZFSet` form)**: $\Psi$ preserves countable unions. -/
theorem psiCodeZF_iUnion_nat (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X : ℕ → Set M) :
    psiCodeZF e I w V (⋃ n : ℕ, X n) = ZFSet.iUnion (fun n : ℕ ↦ psiCodeZF e I w V (X n)) := by
  ext g
  simp [ZFSet.mem_iUnion]

/-- **Subsection 3.2 (`rulesforpsi`, countable intersections)**: $\Psi$ preserves countable
intersections. -/
@[simp]
theorem psiCode_iInter_nat (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X : ℕ → Set M) :
    psiCode e I w V (⋂ n : ℕ, X n) = ⋂ n : ℕ, psiCode e I w V (X n) := by
  ext f; simp

/-- **Subsection 3.2 (`ZFSet` form)**: $\Psi$ preserves countable intersections. -/
theorem psiCodeZF_iInter_nat (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X : ℕ → Set M) :
    psiCodeZF e I w V (⋂ n : ℕ, X n) =
      ZFSet.sInter (ZFSet.range fun n : ℕ ↦ psiCodeZF e I w V (X n)) := by
  have hne : (ZFSet.range fun n : ℕ ↦ psiCodeZF e I w V (X n)).Nonempty :=
    ⟨psiCodeZF e I w V (X 0), ZFSet.mem_range.mpr ⟨0, rfl⟩⟩
  ext g
  rw [ZFSet.mem_sInter hne]
  simp only [ZFSet.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    mem_psiCodeZF_iff, Set.mem_iInter]
  exact ⟨fun ⟨h1, h2⟩ n ↦ ⟨h1, h2 n⟩, fun h ↦ ⟨(h 0).1, fun n ↦ (h n).2⟩⟩

/-- **Definition 3.9 (`CodesExternal`)**: A subset `S ⊆ (I → V)` *codes* an external set
`X ⊆ V ∩ 𝕊_w` if `f(w) ∈ X` for all `f ∈ S` and every `ξ ∈ X` equals `f(w)` for some `f ∈ S`. -/
def CodesExternal (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (S : Set (I → V)) (X : Set M) : Prop :=
  (∀ f ∈ S, evalAt e I (fun i ↦ (f i).1) w ∈ X) ∧
    ∀ ξ ∈ X, ∃ f ∈ S, evalAt e I (fun i ↦ (f i).1) w = ξ

/-- Definitional unfolding of `CodesExternal`. -/
lemma codesExternal_def (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (S : Set (I → V)) (X : Set M) :
    CodesExternal e I w V S X =
      ((∀ f ∈ S, evalAt e I (fun i ↦ (f i).1) w ∈ X) ∧
        ∀ ξ ∈ X, ∃ f ∈ S, evalAt e I (fun i ↦ (f i).1) w = ξ) := by
  rfl

/-- Logical equivalence unfolding `CodesExternal`. -/
lemma codesExternal_iff {I : ZFSet.{u}} {w : M} {V : ZFSet.{u}} {S : Set (I → V)} {X : Set M} :
    CodesExternal e I w V S X ↔
      (∀ f ∈ S, evalAt e I (fun i ↦ (f i).1) w ∈ X) ∧
        ∀ ξ ∈ X, ∃ f ∈ S, evalAt e I (fun i ↦ (f i).1) w = ξ := by
  rfl

/-- The canonical code `psiCode e I w V X` codes `X` whenever `X ⊆ V ∩ 𝕊_w`. -/
theorem psiCode_codesExternal {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (V : ZFSet.{u})
    {X : Set M} (hX : X ⊆ { x : M | memM x (e V) ∧ IsWStandard e w x }) :
    CodesExternal e I w V (psiCode e I w V X) X := by
  refine ⟨fun f hf ↦ hf, fun ξ hξ ↦ ?_⟩
  obtain ⟨hξV, hξw⟩ := hX hξ
  obtain ⟨f, rfl⟩ := exists_fun_evalAt_eq_of_mem_isWStandard e hw hξV hξw
  exact ⟨f, hξ, rfl⟩

/-- Reconstruction of `psiCode` from any code `S` of `X` (Subsection 3.2). -/
theorem psiCode_eq_of_codesExternal {I : ZFSet.{u}} {w : M} {V : ZFSet.{u}} {S : Set (I → V)}
    {X : Set M} (hS : CodesExternal e I w V S X) :
    psiCode e I w V X =
      { f : I → V | ∃ g ∈ S, evalAt e I (fun i ↦ (f i).1) w = evalAt e I (fun i ↦ (g i).1) w } := by
  ext f
  constructor
  · intro hf
    obtain ⟨g, hgS, hgf⟩ := hS.2 _ hf
    exact ⟨g, hgS, hgf.symm⟩
  · rintro ⟨g, hgS, hfg⟩
    rw [mem_psiCode_iff, hfg]
    exact hS.1 g hgS

/-- **Independence of the universal standard set `V`** (Subsection 3.2): If `V₁ ⊆ V₂` and
`S : Set (I → V₁)`, then `S` codes `X` over `V₁` iff its image in `I → V₂` codes `X` over `V₂`. -/
theorem codesExternal_indep_universe {I : ZFSet.{u}} {w : M} {V₁ V₂ : ZFSet.{u}}
    (hV : V₁ ⊆ V₂) (S : Set (I → V₁)) (X : Set M) :
    CodesExternal e I w V₁ S X ↔
      CodesExternal e I w V₂ ((fun (f : I → V₁) (i : I) ↦ (⟨(f i).1, hV (f i).2⟩ : V₂)) '' S)
        X := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact h1 f hf
    · intro ξ hξ
      obtain ⟨f, hfS, hfw⟩ := h2 ξ hξ
      exact ⟨fun i ↦ ⟨(f i).1, hV (f i).2⟩, ⟨f, hfS, rfl⟩, hfw⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro f hf
      exact h1 (fun i ↦ ⟨(f i).1, hV (f i).2⟩) ⟨f, hf, rfl⟩
    · intro ξ hξ
      obtain ⟨_, ⟨f, hfS, rfl⟩, hfw⟩ := h2 ξ hξ
      exact ⟨f, hfS, hfw⟩

/-- The unique external subset of `V ∩ 𝕊_w` coded by `S : Set (I → V)` (Subsection 3.2). -/
def extSetOfCode (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (S : Set (I → V)) : Set M :=
  { ξ : M | memM ξ (e V) ∧ IsWStandard e w ξ ∧
    ∃ f ∈ S, evalAt e I (fun i ↦ (f i).1) w = ξ }

/-- `S` always codes `extSetOfCode e I w V S` when `memM w (e I)`. -/
theorem codesExternal_extSetOfCode {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (V : ZFSet.{u})
    (S : Set (I → V)) :
    CodesExternal e I w V S (extSetOfCode e I w V S) := by
  refine ⟨fun f hf ↦ ⟨?_, isWStandard_evalAt e hw _, f, hf, rfl⟩, fun ξ hξ ↦ hξ.2.2⟩
  rw [evalAt_mem_std_iff e _ V hw]
  have hsep : I.sep (fun a ↦ ∃ ha : a ∈ I, (f ⟨a, ha⟩).1 ∈ V) = I := by
    ext a
    simp only [ZFSet.mem_sep, and_iff_left_iff_imp]
    exact fun ha ↦ ⟨ha, (f ⟨a, ha⟩).2⟩
  rwa [hsep]

/-- Uniqueness of the external subset of `V ∩ 𝕊_w` coded by `S`. -/
theorem extSetOfCode_unique {I : ZFSet.{u}} {w : M} {V : ZFSet.{u}} {S : Set (I → V)} {X : Set M}
    (hX : X ⊆ { ξ : M | memM ξ (e V) ∧ IsWStandard e w ξ }) (hS : CodesExternal e I w V S X) :
    X = extSetOfCode e I w V S := by
  ext ξ
  constructor
  · intro hξ
    obtain ⟨hV, hw⟩ := hX hξ
    exact ⟨hV, hw, hS.2 ξ hξ⟩
  · rintro ⟨-, -, f, hfS, rfl⟩
    exact hS.1 f hfS

/-- `S` codes a subset of `X` iff `∀ f ∈ S, f(w) ∈ X` iff `S ⊆ psiCode e I w V X`
(Subsection 3.2). -/
theorem codesExternal_subset_iff {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (V : ZFSet.{u})
    (S : Set (I → V)) (X : Set M) :
    extSetOfCode e I w V S ⊆ X ↔
      (∀ f ∈ S, evalAt e I (fun i ↦ (f i).1) w ∈ X) ∧
      S ⊆ psiCode e I w V X := by
  constructor
  · intro h
    have h1 : ∀ f ∈ S, evalAt e I (fun i ↦ (f i).1) w ∈ X :=
      fun f hf ↦ h ((codesExternal_extSetOfCode e hw V S).1 f hf)
    exact ⟨h1, fun f hf ↦ h1 f hf⟩
  · rintro ⟨h1, -⟩ ξ ⟨-, -, f, hfS, rfl⟩
    exact h1 f hfS

/-- Constant functions `(fun _ ↦ a)` for `a ∈ A` code `A ∩ 𝕊` (Subsection 3.2). -/
theorem codesExternal_const_standard {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (A : ZFSet.{u}) :
    CodesExternal e I w A
      (Set.range fun a : A ↦ (fun _ : I ↦ a))
      { x : M | memM x (e A) ∧ IsStandard e x } := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [evalAt_const e a.1 hw]
    exact ⟨(memM_e_iff e).mpr a.2, isStandard_apply e a.1⟩
  · rintro x ⟨hxA, hxstd⟩
    obtain ⟨a, rfl⟩ := isStandard_iff.mp hxstd
    have haA : a ∈ A := (memM_e_iff e).mp hxA
    refine ⟨fun _ ↦ ⟨a, haA⟩, ⟨⟨a, haA⟩, rfl⟩, evalAt_const e a hw⟩

/-- All functions `I → A` code `A ∩ 𝕊_w` (Subsection 3.2). -/
theorem codesExternal_univ_wStandard {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (A : ZFSet.{u}) :
    CodesExternal e I w A Set.univ { x : M | memM x (e A) ∧ IsWStandard e w x } := by
  refine ⟨fun f _ ↦ ⟨((codesExternal_extSetOfCode e hw A Set.univ).1 f trivial).1,
    isWStandard_evalAt e hw _⟩, fun x ⟨hxA, hxw⟩ ↦ ?_⟩
  obtain ⟨f, rfl⟩ := exists_fun_evalAt_eq_of_mem_isWStandard e hw hxA hxw
  exact ⟨f, trivial, rfl⟩

/-- Equivalence relation `g(w) = f(w)` on `I → V` (Definition 3.10, `coding2`). -/
def eqWSetoid (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) : Setoid (I → V) where
  r f g := evalAt e I (fun i ↦ (f i).1) w = evalAt e I (fun i ↦ (g i).1) w
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- **Definition 3.10 (`coding2`, `f_{w,V}`)**: The `w`-equivalence class of `f : I → V`. -/
def eqClassW (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (f : I → V) : Set (I → V) :=
  { g : I → V | evalAt e I (fun i ↦ (g i).1) w = evalAt e I (fun i ↦ (f i).1) w }

/-- Membership in `eqClassW`. -/
@[simp]
lemma mem_eqClassW_iff {I : ZFSet.{u}} {w : M} {V : ZFSet.{u}} {f g : I → V} :
    g ∈ eqClassW e I w V f ↔
      evalAt e I (fun i ↦ (g i).1) w = evalAt e I (fun i ↦ (f i).1) w := by
  rfl

/-- **Definition 3.10 (`coding2`, `V^I / w`)**: Quotient of `I → V` modulo `eqWSetoid e I w V`. -/
abbrev quotientW (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) : Type (u + 1) :=
  Quotient (eqWSetoid e I w V)

/-- **Definition 3.10 (`coding2`, `\widetilde{\Psi}_w`)**: One-to-one quotient coding of external
subsets of `V ∩ 𝕊_w`. -/
def tildePsiCode (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X : Set M) :
    Set (quotientW e I w V) :=
  { q : quotientW e I w V |
    Quotient.liftOn q (fun f ↦ evalAt e I (fun i ↦ (f i).1) w ∈ X)
      (fun _ _ h ↦ propext (by rw [h])) }

/-- Membership of a quotient class `⟦f⟧` in `tildePsiCode`. -/
@[simp]
lemma mem_tildePsiCode_iff {I : ZFSet.{u}} {w : M} {V : ZFSet.{u}} {X : Set M} {f : I → V} :
    Quotient.mk (eqWSetoid e I w V) f ∈ tildePsiCode e I w V X ↔
      evalAt e I (fun i ↦ (f i).1) w ∈ X := by
  rfl

/-- **Definition 3.10 (`coding2`, `\widetilde{\mathbf{\Psi}}_w^{-1}`)**: External subset of
`V ∩ 𝕊_w` decoded from a subset `Q ⊆ V^I / w`. -/
def tildePsiInv (I : ZFSet.{u}) (w : M) (V : ZFSet.{u})
    (Q : Set (quotientW e I w V)) : Set M :=
  { ξ : M | memM ξ (e V) ∧ IsWStandard e w ξ ∧
    ∃ f : I → V, Quotient.mk (eqWSetoid e I w V) f ∈ Q ∧ evalAt e I (fun i ↦ (f i).1) w = ξ }

/-- Membership characterization of `tildePsiInv`. -/
@[simp]
lemma mem_tildePsiInv_iff {I : ZFSet.{u}} {w : M} {V : ZFSet.{u}}
    {Q : Set (quotientW e I w V)} {ξ : M} :
    ξ ∈ tildePsiInv e I w V Q ↔
      memM ξ (e V) ∧ IsWStandard e w ξ ∧
        ∃ f : I → V, Quotient.mk (eqWSetoid e I w V) f ∈ Q ∧
          evalAt e I (fun i ↦ (f i).1) w = ξ := by
  rfl

/-- **Definition 3.10 (`coding2`)**: `tildePsiInv` is a left inverse to `tildePsiCode` on subsets
of `V ∩ 𝕊_w`. -/
theorem tildePsiInv_tildePsiCode {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (V : ZFSet.{u})
    {X : Set M} (hX : X ⊆ { x : M | memM x (e V) ∧ IsWStandard e w x }) :
    tildePsiInv e I w V (tildePsiCode e I w V X) = X := by
  ext ξ
  constructor
  · rintro ⟨_, _, f, hf_in, rfl⟩
    exact hf_in
  · intro hξ
    obtain ⟨hξV, hξw⟩ := hX hξ
    obtain ⟨f, hf_eq⟩ := exists_fun_evalAt_eq_of_mem_isWStandard e hw hξV hξw
    refine ⟨hξV, hξw, f, ?_, hf_eq⟩
    simpa [hf_eq] using hξ

/-- **Definition 3.10 (`coding2`)**: `tildePsiInv` is a right inverse to `tildePsiCode` for any
`Q : Set (quotientW e I w V)`. -/
theorem tildePsiCode_tildePsiInv {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (V : ZFSet.{u})
    (Q : Set (quotientW e I w V)) :
    tildePsiCode e I w V (tildePsiInv e I w V Q) = Q := by
  ext q
  induction q using Quotient.inductionOn with
  | h f =>
    constructor
    · rintro ⟨_, _, g, hgQ, hgf⟩
      have hrel : (eqWSetoid e I w V).r g f := hgf
      rwa [← Quotient.sound hrel]
    · intro hfQ
      have hfV : memM (evalAt e I (fun i ↦ (f i).1) w) (e V) := by
        rw [evalAt_mem_std_iff e _ V hw]
        have hsep : I.sep (fun a ↦ ∃ ha : a ∈ I, (f ⟨a, ha⟩).1 ∈ V) = I := by
          ext a
          simp only [ZFSet.mem_sep, and_iff_left_iff_imp]
          exact fun ha ↦ ⟨ha, (f ⟨a, ha⟩).2⟩
        rwa [hsep]
      exact ⟨hfV, isWStandard_evalAt e hw _, f, hfQ, rfl⟩

/-- **Definition 3.10 (`coding2`)**: `tildePsiCode` is one-to-one on external subsets of
`V ∩ 𝕊_w`. -/
theorem tildePsiCode_injOn {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (V : ZFSet.{u}) :
    Set.InjOn (tildePsiCode e I w V)
      { X : Set M | X ⊆ { x : M | memM x (e V) ∧ IsWStandard e w x } } := by
  intro X₁ hX₁ X₂ hX₂ hEq
  have h := congrArg (tildePsiInv e I w V) hEq
  rwa [tildePsiInv_tildePsiCode e hw V hX₁, tildePsiInv_tildePsiCode e hw V hX₂] at h

/-- Bridge between `tildePsiCode` and `psiCode` (Subsection 3.2). -/
lemma mem_tildePsiCode_iff_mem_psiCode {I : ZFSet.{u}} {w : M} {V : ZFSet.{u}} {X : Set M}
    {f : I → V} :
    Quotient.mk (eqWSetoid e I w V) f ∈ tildePsiCode e I w V X ↔ f ∈ psiCode e I w V X := by
  rfl

/-- `tildePsiCode` preserves empty set, inclusions, Boolean operations, and countable unions /
intersections (Subsection 3.2). -/
@[simp]
theorem tildePsiCode_empty (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) :
    tildePsiCode e I w V ∅ = ∅ := by
  ext q
  induction q using Quotient.inductionOn with
  | h f => simp

theorem subset_iff_tildePsiCode_subset {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (V : ZFSet.{u})
    {X₁ X₂ : Set M} (hX₁ : X₁ ⊆ { x : M | memM x (e V) ∧ IsWStandard e w x }) :
    X₁ ⊆ X₂ ↔ tildePsiCode e I w V X₁ ⊆ tildePsiCode e I w V X₂ := by
  constructor
  · intro h q hq
    induction q using Quotient.inductionOn with
    | h f => exact h hq
  · intro h x hx
    obtain ⟨hxV, hxw⟩ := hX₁ hx
    obtain ⟨f, rfl⟩ := exists_fun_evalAt_eq_of_mem_isWStandard e hw hxV hxw
    exact h ((mem_tildePsiCode_iff e).mpr hx)

@[simp]
theorem tildePsiCode_union (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X₁ X₂ : Set M) :
    tildePsiCode e I w V (X₁ ∪ X₂) = tildePsiCode e I w V X₁ ∪ tildePsiCode e I w V X₂ := by
  ext q
  induction q using Quotient.inductionOn with
  | h f => simp

@[simp]
theorem tildePsiCode_inter (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X₁ X₂ : Set M) :
    tildePsiCode e I w V (X₁ ∩ X₂) = tildePsiCode e I w V X₁ ∩ tildePsiCode e I w V X₂ := by
  ext q
  induction q using Quotient.inductionOn with
  | h f => simp

@[simp]
theorem tildePsiCode_sdiff (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X₁ X₂ : Set M) :
    tildePsiCode e I w V (X₁ \ X₂) = tildePsiCode e I w V X₁ \ tildePsiCode e I w V X₂ := by
  ext q
  induction q using Quotient.inductionOn with
  | h f => simp

@[simp]
theorem tildePsiCode_iUnion_nat (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X : ℕ → Set M) :
    tildePsiCode e I w V (⋃ n : ℕ, X n) = ⋃ n : ℕ, tildePsiCode e I w V (X n) := by
  ext q
  induction q using Quotient.inductionOn with
  | h f => simp

@[simp]
theorem tildePsiCode_iInter_nat (I : ZFSet.{u}) (w : M) (V : ZFSet.{u}) (X : ℕ → Set M) :
    tildePsiCode e I w V (⋂ n : ℕ, X n) = ⋂ n : ℕ, tildePsiCode e I w V (X n) := by
  ext q
  induction q using Quotient.inductionOn with
  | h f => simp

/-- **Remark 5.5 (`ultrapower`)**: Equality in `eqWSetoid` coincides with equality modulo
`bstUltrafilter e I w hw`, identifying `eqClassW` with the germ equivalence class. -/
theorem mem_eqClassW_iff_germ_eq {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (V : ZFSet.{u})
    (f g : I → V) :
    g ∈ eqClassW e I w V f ↔
      (g : Filter.Germ (bstUltrafilter e I w hw : Filter I) V) =
        (f : Filter.Germ (bstUltrafilter e I w hw : Filter I) V) := by
  rw [mem_eqClassW_iff, evalAt_eq_iff_ultrapower e hw]
  have hL : ((fun i ↦ (g i).1 : Ultrapower (bstUltrafilter e I w hw) ZFSet.{u}) =
      (fun i ↦ (f i).1 : Ultrapower (bstUltrafilter e I w hw) ZFSet.{u})) ↔
      (fun i ↦ (g i).1) =ᶠ[(bstUltrafilter e I w hw : Filter I)] (fun i ↦ (f i).1) :=
    Filter.Germ.coe_eq
  rw [hL, Filter.Germ.coe_eq]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun i ↦ ?_)
  exact Subtype.ext_iff.symm

/-- **Remark 5.5 (`ultrapower`)**: The quotient `quotientW e I w V` ($V^I / w$) is canonically
equivalent to the ultrapower `Filter.Germ (bstUltrafilter e I w hw : Filter I) V` ($V^I / U_w$). -/
noncomputable def quotientWEquivUltrapower {I : ZFSet.{u}} {w : M} (hw : memM w (e I))
    (V : ZFSet.{u}) :
    quotientW e I w V ≃ Filter.Germ (bstUltrafilter e I w hw : Filter I) V where
  toFun q := Quotient.liftOn q
    (fun f ↦ (f : Filter.Germ (bstUltrafilter e I w hw : Filter I) V))
    (fun f g h ↦ ((mem_eqClassW_iff_germ_eq e hw V f g).mp h.symm).symm)
  invFun x := Quotient.liftOn x
    (fun f ↦ Quotient.mk (eqWSetoid e I w V) f)
    (fun f g h ↦ Quotient.sound ((mem_eqClassW_iff_germ_eq e hw V g f).mpr (Quotient.sound h)))
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h f => rfl
  right_inv x := by
    induction x using Filter.Germ.inductionOn with
    | h f => rfl

/-- Evaluation of `quotientWEquivUltrapower` on a quotient class `⟦f⟧`. -/
@[simp]
lemma quotientWEquivUltrapower_mk {I : ZFSet.{u}} {w : M} (hw : memM w (e I)) (V : ZFSet.{u})
    (f : I → V) :
    quotientWEquivUltrapower e hw V (Quotient.mk (eqWSetoid e I w V) f) =
      (f : Filter.Germ (bstUltrafilter e I w hw : Filter I) V) := by
  rfl

end CodingExternalSets

end Papers.arxiv_2301_00367
