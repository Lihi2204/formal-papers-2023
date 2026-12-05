module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamar Friedmann, Phil Hanlon, Michelle L.
   Wachs, "A New Presentation for Specht Modules with Distinct Parts", arXiv:2307.00587,
   https://arxiv.org/abs/2307.00587, DOI: https://doi.org/10.37236/12554. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00587.TwoColumnSpace

import Papers.arxiv_2307_00587.PermInversions
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Basis Expansion of Two-Column Garnir Vectors

This file proves the exact basis expansion of maximal Garnir vectors $g_S$ in the canonical basis
$\{v_T : T \in \binom{[n+m]}{n}\}$ of the two-column tabloid space $V_{n,m}$ for $1 \le m \le n$.

## Main declarations

* `Papers.arxiv_2307_00587.basisCoeff_garnirVec`: exact basis coefficient formula for
  $\langle g_S, v_T \rangle$.

## Source correspondence

* `Papers.arxiv_2307_00587.basisCoeff_garnirVec`: `\label{coefth}` in `arXiv:2307.00587`.

## Formalization Notes

* None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_00587

/-! ## Column-exchange helpers and Lemma `coefth` -/

private theorem colZeroSubset_colExchange {n m : ℕ} (hm : m ≤ n)
    (S : {S : Finset (Fin (n + m)) // S.card = n})
    (I : {I : Finset (Fin ((twoColumnDiagram n m).colLen 0)) // I.card = m}) :
    let hk : m ≤ (twoColumnDiagram n m).colLen 1 := by simp [colLen_twoColumnDiagram_one hm]
    let eLen : Fin ((twoColumnDiagram n m).colLen 0) ≃ Fin n :=
      finCongr (colLen_twoColumnDiagram_zero n m)
    colZeroSubset hm
        (TauCeti.YoungTableau.colExchange (twoColumnTableau hm S.1 S.2) 0 m hk I.1 I.2) =
      (Finset.univ \ S.1) ∪
        ((Finset.univ \ I.1).image fun r ↦ S.1.orderEmbOfFin S.2 (eLen r)) := by
  intro hk eLen
  set tS := twoColumnTableau hm S.1 S.2
  ext x
  rw [colZeroSubset_def, Finset.mem_union, Finset.mem_sdiff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩
    let rc : Fin ((twoColumnDiagram n m).colLen 0) := eLen.symm r
    have hcell : mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩)) =
        ⟨(rc.1, 0), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr rc.2)⟩ :=
      Subtype.ext (by simp [rc, eLen])
    rw [TauCeti.YoungTableau.colExchange_apply, hcell]
    by_cases hrc : rc ∈ I.1
    · left
      rw [SymmetricGroup.colExchangeCellPerm_apply_mem _ 0 m hk I.1 I.2 rc hrc]
      let j := (I.1.orderIsoOfFin I.2).symm ⟨rc, hrc⟩
      have hcell1 :
          (⟨((j : ℕ), 1), (YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_iff_lt_colLen.mpr (j.2.trans_le hk))⟩ :
            ↥(twoColumnDiagram n m).cells) =
          mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨j.2, rfl⟩)) :=
        Subtype.ext (by simp)
      rw [hcell1, twoColumnTableau_apply_col_one hm S.1 S.2 j.2, Equiv.apply_symm_apply]
      have hmem := Finset.orderEmbOfFin_mem (Finset.univ \ S.1) (card_compl_finset rfl S.2) j
      exact (Finset.mem_sdiff.mp hmem).2
    · right
      have hfix : SymmetricGroup.colExchangeCellPerm (twoColumnDiagram n m) 0 m hk I.1 I.2
          ⟨(rc.1, 0), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr rc.2)⟩ =
          ⟨(rc.1, 0), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr rc.2)⟩ :=
        SymmetricGroup.colExchangeCellPerm_apply_other _ 0 m hk I.1 I.2 _
          (fun _ hr' ↦ by convert hrc) (fun h ↦ by simp at h)
      rw [hfix, ← hcell, twoColumnTableau_apply_col_zero hm S.1 S.2 r.2,
        Equiv.apply_symm_apply]
      exact ⟨rc, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrc⟩, by simp [rc]⟩
  · rintro (hx | hx)
    · have hx' : x ∈ Finset.univ \ S.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      let j := ((Finset.univ \ S.1).orderIsoOfFin (card_compl_finset rfl S.2)).symm ⟨x, hx'⟩
      let rc := I.1.orderEmbOfFin I.2 j
      let r := eLen rc
      refine ⟨r, ?_⟩
      have hcell : mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩)) =
          ⟨(rc.1, 0),
            (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr rc.2)⟩ :=
        Subtype.ext (by simp [r, eLen])
      rw [TauCeti.YoungTableau.colExchange_apply, hcell,
        SymmetricGroup.colExchangeCellPerm_apply_orderEmb _ 0 m hk I.1 I.2 j]
      have hcell1 :
          (⟨((j : ℕ), 1), (YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_iff_lt_colLen.mpr (j.2.trans_le hk))⟩ :
            ↥(twoColumnDiagram n m).cells) =
          mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨j.2, rfl⟩)) :=
        Subtype.ext (by simp)
      rw [hcell1, twoColumnTableau_apply_col_one hm S.1 S.2 j.2, Equiv.apply_symm_apply,
        ← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val
        (OrderIso.apply_symm_apply ((Finset.univ \ S.1).orderIsoOfFin
          (card_compl_finset rfl S.2)) ⟨x, hx'⟩)
    · obtain ⟨rc, hrc, rfl⟩ := hx
      have hrc_not : rc ∉ I.1 := (Finset.mem_sdiff.mp hrc).2
      let r := eLen rc
      refine ⟨r, ?_⟩
      have hcell : mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩)) =
          ⟨(rc.1, 0),
            (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr rc.2)⟩ :=
        Subtype.ext (by simp [r, eLen])
      have hfix : SymmetricGroup.colExchangeCellPerm (twoColumnDiagram n m) 0 m hk I.1 I.2
          ⟨(rc.1, 0), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr rc.2)⟩ =
          ⟨(rc.1, 0), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr rc.2)⟩ :=
        SymmetricGroup.colExchangeCellPerm_apply_other _ 0 m hk I.1 I.2 _
          (fun _ hr' ↦ by convert hrc_not) (fun h ↦ by simp at h)
      rw [TauCeti.YoungTableau.colExchange_apply, hcell, hfix, ← hcell,
        twoColumnTableau_apply_col_zero hm S.1 S.2 r.2, Equiv.apply_symm_apply]

private theorem sign_colSortPerm_colExchange {n m : ℕ} (hm : m ≤ n)
    (S : {S : Finset (Fin (n + m)) // S.card = n})
    (I : {I : Finset (Fin ((twoColumnDiagram n m).colLen 0)) // I.card = m}) :
    let hk : m ≤ (twoColumnDiagram n m).colLen 1 := by simp [colLen_twoColumnDiagram_one hm]
    let u := TauCeti.YoungTableau.colExchange (twoColumnTableau hm S.1 S.2) 0 m hk I.1 I.2
    let f : Fin n → ℕ := fun r ↦
      (twoColumnCardEquiv hm
        (u (mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩)))) : ℕ)
    Equiv.Perm.sign u.colSortPerm = (-1 : ℤˣ) ^ invCount f := by
  intro hk u f
  set tS := twoColumnTableau hm S.1 S.2
  let eLen : Fin ((twoColumnDiagram n m).colLen 0) ≃ Fin n :=
    finCongr (colLen_twoColumnDiagram_zero n m)
  let fFin : Fin n → Fin (n + m) := fun r ↦
    twoColumnCardEquiv hm
      (u (mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩))))
  have hfFin_inj : Function.Injective fFin := fun r₁ r₂ h ↦ by
    have hcell := u.injective ((twoColumnCardEquiv hm).injective h)
    have hval := congrArg (fun z : ↥(twoColumnDiagram n m).cells ↦ (z : ℕ × ℕ).1) hcell
    simp only [coe_mkTwoColumnCell] at hval
    exact Fin.ext hval
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ hfFin_inj (Fin.ext h)
  let σ := colZeroPermOfList f hf_inj
  let cPerm : Equiv.Perm ↥(twoColumnDiagram n m).cells :=
    (twoColumnFinSumEquiv hm).permCongr (Equiv.Perm.finSumPerm σ⁻¹ 1)
  let β : Equiv.Perm (Fin (twoColumnDiagram n m).card) := u.permCongr cPerm
  have hβ_mem : β ∈ u.colSubgroup := by
    rw [TauCeti.YoungTableau.mem_colSubgroup]
    intro w
    rw [TauCeti.YoungTableau.colIndex_def, TauCeti.YoungTableau.colIndex_def]
    change (u.symm (u (cPerm (u.symm w))) : ℕ × ℕ).2 = (u.symm w : ℕ × ℕ).2
    rw [Equiv.symm_apply_apply]
    obtain ⟨z, hz⟩ := (twoColumnFinSumEquiv hm).surjective (u.symm w)
    rw [← hz]
    cases z using Fin.addCases with
    | left r =>
      dsimp only [cPerm]
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.finSumPerm_apply_castAdd]
      simp only [twoColumnFinSumEquiv_castAdd, coe_mkTwoColumnCell]
    | right j =>
      dsimp only [cPerm]
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.finSumPerm_apply_natAdd,
        Equiv.Perm.one_apply]
  have hrel_strict : (TauCeti.YoungTableau.relabel β u).IsColumnStrict := by
    rw [TauCeti.YoungTableau.isColumnStrict_iff]
    rintro ⟨⟨r₁, c₁⟩, h₁⟩ ⟨⟨r₂, c₂⟩, h₂⟩ hcol hrow
    dsimp only at hcol hrow
    subst hcol
    have hc := (mem_twoColumnDiagram_iff hm).mp ((YoungDiagram.mem_cells _).mp h₂)
    rcases hc with ⟨hr2, rfl⟩ | ⟨hr2, rfl⟩
    · have hr1 : r₁ < n := lt_trans hrow hr2
      have hval : ∀ a : Fin n,
          (twoColumnCardEquiv hm ((TauCeti.YoungTableau.relabel β u)
            (mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨a.2, rfl⟩)))) : ℕ) =
          ((Finset.univ.image f).orderEmbOfFin
            (by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
              Fintype.card_fin]) a : ℕ) := by
        intro a
        rw [TauCeti.YoungTableau.relabel_apply]
        have hβu : β (u (twoColumnFinSumEquiv hm (Fin.castAdd m a))) =
            u (twoColumnFinSumEquiv hm (Fin.castAdd m (σ⁻¹ a))) := by
          change u (cPerm (u.symm (u (twoColumnFinSumEquiv hm (Fin.castAdd m a))))) = _
          rw [Equiv.symm_apply_apply]
          dsimp only [cPerm]
          rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.finSumPerm_apply_castAdd]
        rw [← twoColumnFinSumEquiv_castAdd hm a, hβu, twoColumnFinSumEquiv_castAdd]
        change f (σ⁻¹ a) = _
        have hcardf : (Finset.univ.image f).card = n := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
        have h_ord : ((Finset.univ.image f).orderIsoOfFin hcardf).symm
            ⟨f (σ⁻¹ a), Finset.mem_image_of_mem f (Finset.mem_univ _)⟩ = a := by
          rw [← colZeroPermOfList_apply f hf_inj (σ⁻¹ a) hcardf]
          exact σ.apply_symm_apply a
        conv_rhs => rw [← h_ord, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      have hcell1 : (⟨(r₁, 0), h₁⟩ : ↥(twoColumnDiagram n m).cells) =
          mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨hr1, rfl⟩)) :=
        Subtype.ext (by simp)
      have hcell2 : (⟨(r₂, 0), h₂⟩ : ↥(twoColumnDiagram n m).cells) =
          mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨hr2, rfl⟩)) :=
        Subtype.ext (by simp)
      rw [hcell1, hcell2, ← twoColumnCardEquiv_lt_iff hm, Fin.lt_def,
        hval ⟨r₁, hr1⟩, hval ⟨r₂, hr2⟩]
      exact ((Finset.univ.image f).orderEmbOfFin _).lt_iff_lt.mpr hrow
    · have hr1 : r₁ < m := lt_trans hrow hr2
      have hval : ∀ j : Fin m,
          twoColumnCardEquiv hm ((TauCeti.YoungTableau.relabel β u)
            (mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨j.2, rfl⟩)))) =
          S.1.orderEmbOfFin S.2 (eLen (I.1.orderEmbOfFin I.2 j)) := by
        intro j
        rw [TauCeti.YoungTableau.relabel_apply, ← twoColumnFinSumEquiv_natAdd hm j]
        have hβu : β (u (twoColumnFinSumEquiv hm (Fin.natAdd n j))) =
            u (twoColumnFinSumEquiv hm (Fin.natAdd n j)) := by
          change u (cPerm (u.symm (u (twoColumnFinSumEquiv hm (Fin.natAdd n j))))) = _
          rw [Equiv.symm_apply_apply]
          simp only [cPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
            Equiv.Perm.finSumPerm_apply_natAdd, Equiv.Perm.one_apply]
        rw [hβu, twoColumnFinSumEquiv_natAdd, TauCeti.YoungTableau.colExchange_apply]
        have hcellj : mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨j.2, rfl⟩)) =
            ⟨(j.1, 1), (YoungDiagram.mem_cells _).mpr
              (YoungDiagram.mem_iff_lt_colLen.mpr (j.2.trans_le hk))⟩ :=
          Subtype.ext (by simp)
        rw [hcellj, SymmetricGroup.colExchangeCellPerm_apply_col_succ _ 0 m hk I.1 I.2 j]
        have hr_lt : (I.1.orderEmbOfFin I.2 j : ℕ) < n := (eLen (I.1.orderEmbOfFin I.2 j)).2
        have hcellr :
            (⟨((I.1.orderEmbOfFin I.2 j : ℕ), 0), (YoungDiagram.mem_cells _).mpr
              (YoungDiagram.mem_iff_lt_colLen.mpr (I.1.orderEmbOfFin I.2 j).2)⟩ :
              ↥(twoColumnDiagram n m).cells) =
            mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨hr_lt, rfl⟩)) :=
          Subtype.ext (by simp)
        rw [hcellr, twoColumnTableau_apply_col_zero hm S.1 S.2 hr_lt, Equiv.apply_symm_apply]
        rfl
      have hcell1 : (⟨(r₁, 1), h₁⟩ : ↥(twoColumnDiagram n m).cells) =
          mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨hr1, rfl⟩)) :=
        Subtype.ext (by simp)
      have hcell2 : (⟨(r₂, 1), h₂⟩ : ↥(twoColumnDiagram n m).cells) =
          mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨hr2, rfl⟩)) :=
        Subtype.ext (by simp)
      rw [hcell1, hcell2, ← twoColumnCardEquiv_lt_iff hm, hval ⟨r₁, hr1⟩, hval ⟨r₂, hr2⟩]
      exact (S.1.orderEmbOfFin S.2).lt_iff_lt.mpr ((I.1.orderEmbOfFin I.2).lt_iff_lt.mpr hrow)
  have hcolSort_eq : u.colSortPerm = β := by
    have hconj : u.colSortPerm * β⁻¹ ∈ (TauCeti.YoungTableau.relabel β u).colSubgroup := by
      rw [TauCeti.YoungTableau.mem_colSubgroup]
      intro w
      rw [TauCeti.YoungTableau.colIndex_relabel, TauCeti.YoungTableau.colIndex_relabel]
      have h1 := (TauCeti.YoungTableau.mem_colSubgroup.mp (inv_mem hβ_mem))
        (u.colSortPerm (β⁻¹ w))
      have h2 := (TauCeti.YoungTableau.mem_colSubgroup.mp
        (TauCeti.YoungTableau.colSortPerm_mem_colSubgroup u)) (β⁻¹ w)
      exact h1.trans h2
    have hre := TauCeti.YoungTableau.eq_of_isColumnStrict_of_mem_colSubgroup
      hrel_strict (TauCeti.YoungTableau.sortCol_isColumnStrict u) hconj
      (by rw [TauCeti.YoungTableau.relabel_relabel, mul_assoc, inv_mul_cancel, mul_one,
        TauCeti.YoungTableau.relabel_colSortPerm])
    exact eq_of_mul_inv_eq_one hre.1
  rw [hcolSort_eq]
  change Equiv.Perm.sign (u.permCongr cPerm) = _
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_finSumPerm, map_one,
    mul_one, Equiv.Perm.sign_inv, sign_colZeroPermOfList]

private def garnirComplementSet {n m : ℕ}
    (S T : {S : Finset (Fin (n + m)) // S.card = n}) :
    Finset (Fin ((twoColumnDiagram n m).colLen 0)) :=
  let eLen : Fin ((twoColumnDiagram n m).colLen 0) ≃ Fin n :=
    finCongr (colLen_twoColumnDiagram_zero n m)
  Finset.univ.filter fun r ↦ S.1.orderEmbOfFin S.2 (eLen r) ∉ T.1

private theorem image_garnirComplementSet {n m : ℕ}
    (S T : {S : Finset (Fin (n + m)) // S.card = n}) :
    let eLen : Fin ((twoColumnDiagram n m).colLen 0) ≃ Fin n :=
      finCongr (colLen_twoColumnDiagram_zero n m)
    (Finset.univ \ garnirComplementSet S T).image
        (fun r ↦ S.1.orderEmbOfFin S.2 (eLen r)) =
      S.1 ∩ T.1 := by
  intro eLen
  ext x
  simp only [garnirComplementSet, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_filter, true_and, not_not, Finset.mem_inter]
  constructor
  · rintro ⟨r, hrT, rfl⟩; exact ⟨Finset.orderEmbOfFin_mem S.1 S.2 _, hrT⟩
  · rintro ⟨hxS, hxT⟩
    let j := (S.1.orderIsoOfFin S.2).symm ⟨x, hxS⟩
    have hval : S.1.orderEmbOfFin S.2 (eLen (eLen.symm j)) = x := by
      simp [eLen, j, ← Finset.coe_orderIsoOfFin_apply]
    refine ⟨eLen.symm j, ?_, hval⟩
    rw [hval]
    exact hxT

private theorem card_garnirComplementSet {n m : ℕ} (hm : m ≤ n)
    (S T : {S : Finset (Fin (n + m)) // S.card = n}) (hcardST : (S.1 ∩ T.1).card = n - m) :
    (garnirComplementSet S T).card = m := by
  let eLen : Fin ((twoColumnDiagram n m).colLen 0) ≃ Fin n :=
    finCongr (colLen_twoColumnDiagram_zero n m)
  have himg := image_garnirComplementSet S T
  have hJ : (Finset.univ \ garnirComplementSet S T).card = n - m := by
    have h := hcardST
    rw [← himg, Finset.card_image_of_injective _ (fun r₁ r₂ h ↦
      eLen.injective ((S.1.orderEmbOfFin S.2).injective h))] at h
    exact h
  have hcard_fin :
      (Finset.univ : Finset (Fin ((twoColumnDiagram n m).colLen 0))).card = n := by
    rw [Finset.card_univ, Fintype.card_fin, colLen_twoColumnDiagram_zero]
  have hsd := Finset.card_sdiff_add_card_inter
    (Finset.univ : Finset (Fin ((twoColumnDiagram n m).colLen 0))) (garnirComplementSet S T)
  rw [Finset.univ_inter, hcard_fin] at hsd
  omega

private theorem invCount_colExchange_compl {n m : ℕ} (hm : m ≤ n)
    (S T : {S : Finset (Fin (n + m)) // S.card = n}) (hcardST : (S.1 ∩ T.1).card = n - m) :
    let hk : m ≤ (twoColumnDiagram n m).colLen 1 := by simp [colLen_twoColumnDiagram_one hm]
    let I₀ := garnirComplementSet S T
    let hI₀_card := card_garnirComplementSet hm S T hcardST
    let u := TauCeti.YoungTableau.colExchange (twoColumnTableau hm S.1 S.2) 0 m hk I₀ hI₀_card
    let f : Fin n → ℕ := fun r ↦
      (twoColumnCardEquiv hm
        (u (mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩)))) : ℕ)
    ∃ M : ℕ, invCount f + 2 * M = (∑ d ∈ S.1 ∩ T.1, (d : ℕ)) + Nat.choose (n - m) 2 := by
  intro hk I₀ hI₀_card u f
  set tS := twoColumnTableau hm S.1 S.2
  let eLen : Fin ((twoColumnDiagram n m).colLen 0) ≃ Fin n :=
    finCongr (colLen_twoColumnDiagram_zero n m)
  let fFin : Fin n → Fin (n + m) := fun r ↦
    twoColumnCardEquiv hm
      (u (mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩))))
  have hfFin_inj : Function.Injective fFin := fun r₁ r₂ h ↦ by
    have hcell := u.injective ((twoColumnCardEquiv hm).injective h)
    have hval := congrArg (fun z : ↥(twoColumnDiagram n m).cells ↦ (z : ℕ × ℕ).1) hcell
    simp only [coe_mkTwoColumnCell] at hval
    exact Fin.ext hval
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ hfFin_inj (Fin.ext h)
  let J' : Finset (Fin n) := (Finset.univ \ I₀).image eLen
  let I' : Finset (Fin n) := I₀.image eLen
  have hI'_compl : J' = Finset.univ \ I' := by
    ext r
    simp only [J', I', Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rc, hrc, rfl⟩; exact fun ⟨rc', hrc', he⟩ ↦ hrc ((eLen.injective he) ▸ hrc')
    · intro hnot
      refine ⟨eLen.symm r, fun hmem ↦ hnot ⟨eLen.symm r, hmem, by simp⟩, by simp⟩
  have hJ'_card : J'.card = n - m := by
    rw [hI'_compl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ eLen.injective, hI₀_card]
  have hf_app : ∀ a (ha : a ∈ I₀),
      fFin (eLen a) = (Finset.univ \ S.1).orderEmbOfFin (card_compl_finset rfl S.2)
        ((I₀.orderIsoOfFin hI₀_card).symm ⟨a, ha⟩) := by
    intro a ha
    have hcell : mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨(eLen a).2, rfl⟩)) =
        ⟨(a.1, 0), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr a.2)⟩ :=
      Subtype.ext (by simp [eLen])
    dsimp only [fFin]
    rw [TauCeti.YoungTableau.colExchange_apply, hcell,
      SymmetricGroup.colExchangeCellPerm_apply_mem _ 0 m hk I₀ hI₀_card a ha]
    let j := (I₀.orderIsoOfFin hI₀_card).symm ⟨a, ha⟩
    have hcell1 :
        (⟨((j : ℕ), 1), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_colLen.mpr (j.2.trans_le hk))⟩ :
          ↥(twoColumnDiagram n m).cells) =
        mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨j.2, rfl⟩)) :=
      Subtype.ext (by simp)
    rw [hcell1, twoColumnTableau_apply_col_one hm S.1 S.2 j.2, Equiv.apply_symm_apply]
  have hf_in_I' : ∀ r ∈ I', ∃ j : Fin m,
      fFin r = (Finset.univ \ S.1).orderEmbOfFin (card_compl_finset rfl S.2) j := by
    intro r hr
    obtain ⟨rc, hrc, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨_, hf_app rc hrc⟩
  have hf_I'_mono : ∀ r₁ ∈ I', ∀ r₂ ∈ I', r₁ < r₂ → f r₁ < f r₂ := by
    intro r₁ hr₁ r₂ hr₂ hrlt
    obtain ⟨rc₁, hrc₁, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨rc₂, hrc₂, rfl⟩ := Finset.mem_image.mp hr₂
    change (fFin (eLen rc₁) : ℕ) < (fFin (eLen rc₂) : ℕ)
    rw [hf_app rc₁ hrc₁, hf_app rc₂ hrc₂]
    exact ((Finset.univ \ S.1).orderEmbOfFin _).lt_iff_lt.mpr
      ((I₀.orderIsoOfFin hI₀_card).symm.lt_iff_lt.mpr hrlt)
  have hf_in_J' : ∀ r ∈ J', fFin r = S.1.orderEmbOfFin S.2 r := by
    intro r hr
    rw [hI'_compl, Finset.mem_sdiff] at hr
    have hrc_not : eLen.symm r ∉ I₀ := fun hmem ↦ hr.2 (Finset.mem_image.mpr ⟨_, hmem, by simp⟩)
    have hcell : mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩)) =
        ⟨((eLen.symm r).1, 0), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_colLen.mpr (eLen.symm r).2)⟩ :=
      Subtype.ext (by simp [eLen])
    have hfix : SymmetricGroup.colExchangeCellPerm (twoColumnDiagram n m) 0 m hk I₀ hI₀_card
        ⟨((eLen.symm r).1, 0), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_colLen.mpr (eLen.symm r).2)⟩ =
        ⟨((eLen.symm r).1, 0), (YoungDiagram.mem_cells _).mpr
          (YoungDiagram.mem_iff_lt_colLen.mpr (eLen.symm r).2)⟩ :=
      SymmetricGroup.colExchangeCellPerm_apply_other _ 0 m hk I₀ hI₀_card _
        (fun _ hr' ↦ by convert hrc_not) (fun h ↦ by simp at h)
    dsimp only [fFin]
    rw [TauCeti.YoungTableau.colExchange_apply, hcell, hfix, ← hcell,
      twoColumnTableau_apply_col_zero hm S.1 S.2 r.2, Equiv.apply_symm_apply]
  have hf_J'_mono : ∀ r₁ ∈ J', ∀ r₂ ∈ J', r₁ < r₂ → f r₁ < f r₂ := by
    intro r₁ hr₁ r₂ hr₂ hrlt
    dsimp only [f]
    change (fFin r₁ : ℕ) < (fFin r₂ : ℕ)
    rw [hf_in_J' r₁ hr₁, hf_in_J' r₂ hr₂]
    exact (S.1.orderEmbOfFin S.2).lt_iff_lt.mpr hrlt
  let U : Finset (Fin n × Fin n) := J' ×ˢ I'
  let P : Fin n × Fin n → Prop := fun p ↦ p.2 < p.1
  let Q : Fin n × Fin n → Prop := fun p ↦ f p.2 < f p.1
  let invSetF := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ f p.2 < f p.1
  have hinv_split : invCount f =
      (U.filter fun p ↦ ¬ P p ∧ Q p).card + (U.filter fun p ↦ P p ∧ ¬ Q p).card := by
    rw [invCount_def]
    change invSetF.card = _
    have hpart : invSetF.card =
        (invSetF.filter fun p : Fin n × Fin n ↦ p.1 ∈ J').card +
          (invSetF.filter fun p : Fin n × Fin n ↦ p.1 ∉ J').card :=
      (Finset.card_filter_add_card_filter_not (s := invSetF)
        (fun p : Fin n × Fin n ↦ p.1 ∈ J')).symm
    rw [hpart]
    congr 1
    · congr 1
      ext ⟨a, b⟩
      simp only [invSetF, U, P, Q, Finset.mem_filter, Finset.mem_univ, Finset.mem_product,
        true_and, not_lt]
      constructor
      · rintro ⟨⟨hab, hfab⟩, haJ⟩
        have hbI : b ∈ I' := by
          by_contra hbnot
          have hbJ : b ∈ J' := by
            rw [hI'_compl]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbnot⟩
          exact absurd hfab (not_lt.mpr (hf_J'_mono a haJ b hbJ hab).le)
        exact ⟨⟨haJ, hbI⟩, hab.le, hfab⟩
      · rintro ⟨⟨haJ, hbI⟩, hba, hfab⟩
        have hne : a ≠ b := by
          rintro rfl
          rw [hI'_compl] at haJ
          exact (Finset.mem_sdiff.mp haJ).2 hbI
        exact ⟨⟨lt_of_le_of_ne hba hne, hfab⟩, haJ⟩
    · refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · rintro ⟨b, a⟩ hba
        simp only [invSetF, U, P, Q, Finset.mem_filter, Finset.mem_univ, Finset.mem_product,
          true_and, not_lt] at hba ⊢
        have hbI : b ∈ I' := by rw [hI'_compl] at hba; simpa using hba.2
        have haJ : a ∈ J' := by
          by_contra hanot
          have haI : a ∈ I' := by rw [hI'_compl] at hanot; simpa using hanot
          exact absurd hba.1.2 (not_lt.mpr (hf_I'_mono b hbI a haI hba.1.1).le)
        exact ⟨⟨haJ, hbI⟩, hba.1.1, hba.1.2.le⟩
      · intro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · rintro ⟨a, b⟩ hab
        simp only [invSetF, U, P, Q, Finset.mem_filter, Finset.mem_univ, Finset.mem_product,
          true_and, not_lt] at hab ⊢
        have hbnotJ : b ∉ J' := by
          rw [hI'_compl]; exact fun h ↦ (Finset.mem_sdiff.mp h).2 hab.1.2
        have hfne : f a ≠ f b := fun h ↦ by
          have haeq := hf_inj h; subst haeq; exact hbnotJ hab.1.1
        exact ⟨(b, a), ⟨⟨hab.2.1, lt_of_le_of_ne hab.2.2 hfne⟩, hbnotJ⟩, rfl⟩
  have hPQ_rel : invCount f + 2 * (U.filter fun p ↦ P p ∧ Q p).card =
      (U.filter P).card + (U.filter Q).card := by
    have hP : (U.filter P).card =
        (U.filter fun p ↦ P p ∧ Q p).card + (U.filter fun p ↦ P p ∧ ¬ Q p).card := by
      rw [← Finset.card_filter_add_card_filter_not (s := U.filter P) Q,
        Finset.filter_filter, Finset.filter_filter]
    have hQ : (U.filter Q).card =
        (U.filter fun p ↦ P p ∧ Q p).card + (U.filter fun p ↦ ¬ P p ∧ Q p).card := by
      rw [← Finset.card_filter_add_card_filter_not (s := U.filter Q) P,
        Finset.filter_filter, Finset.filter_filter]
      rw [show (U.filter fun p ↦ Q p ∧ ¬ P p) = U.filter (fun p ↦ ¬ P p ∧ Q p) from
        Finset.filter_congr (fun _ _ ↦ and_comm)]
      rw [show (U.filter fun p ↦ Q p ∧ P p) = U.filter (fun p ↦ P p ∧ Q p) from
        Finset.filter_congr (fun _ _ ↦ and_comm)]
    omega
  have hP_sum : (U.filter P).card + Nat.choose (n - m) 2 = ∑ a ∈ J', (a : ℕ) := by
    have hU_sum : (U.filter P).card = ∑ a ∈ J', (I'.filter (· < a)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.card_filter _ I').symm
    have hJ_sum : Nat.choose (n - m) 2 = ∑ a ∈ J', (J'.filter (· < a)).card := by
      rw [← hJ'_card, sum_filter_lt_eq_choose J']
    rw [hU_sum, hJ_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hdisj : Disjoint (I'.filter (· < a)) (J'.filter (· < a)) := by
      rw [Finset.disjoint_left]
      intro x hxI hxJ
      rw [Finset.mem_filter] at hxI hxJ
      rw [hI'_compl] at hxJ
      exact (Finset.mem_sdiff.mp hxJ.1).2 hxI.1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : I'.filter (· < a) ∪ J'.filter (· < a) = Finset.univ.filter (· < a) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hI'_compl, Finset.mem_sdiff]
      simp only [Finset.mem_univ, true_and]
      tauto
    rw [hunion, card_fin_filter_lt a]
  have hQ_sum : (U.filter Q).card + ∑ a ∈ J', (a : ℕ) = ∑ d ∈ S.1 ∩ T.1, (d : ℕ) := by
    have hU_sum : (U.filter Q).card = ∑ a ∈ J', (I'.filter fun b ↦ f b < f a).card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.card_filter _ I').symm
    have hJ_img : J'.image (S.1.orderEmbOfFin S.2) = S.1 ∩ T.1 := by
      rw [← image_garnirComplementSet S T, Finset.image_image]
      rfl
    rw [hU_sum, ← hJ_img,
      Finset.sum_image (fun x _ y _ h ↦ (S.1.orderEmbOfFin S.2).injective h),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    let d := S.1.orderEmbOfFin S.2 a
    have hfa : f a = (d : ℕ) := by
      dsimp only [f, d]
      change (fFin a : ℕ) = (S.1.orderEmbOfFin S.2 a : ℕ)
      rw [hf_in_J' a ha]
    have hI_bij : (I'.filter fun b ↦ f b < f a).card =
        ((Finset.univ \ S.1).filter (· < d)).card := by
      rw [hfa]
      refine Finset.card_bij (fun b _ ↦ fFin b) ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_filter] at hb ⊢
        obtain ⟨j, hj_eq⟩ := hf_in_I' b hb.1
        refine ⟨?_, hb.2⟩
        rw [hj_eq]
        exact Finset.orderEmbOfFin_mem (Finset.univ \ S.1) (card_compl_finset rfl S.2) j
      · intro b₁ _ b₂ _ h; exact hfFin_inj h
      · intro y hy
        rw [Finset.mem_filter] at hy
        let j := ((Finset.univ \ S.1).orderIsoOfFin (card_compl_finset rfl S.2)).symm ⟨y, hy.1⟩
        let rc := I₀.orderEmbOfFin hI₀_card j
        let b := eLen rc
        have hbI : b ∈ I' := Finset.mem_image.mpr ⟨rc, Finset.orderEmbOfFin_mem I₀ hI₀_card j, rfl⟩
        have hfb : fFin b = y := by
          have hcell : mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨b.2, rfl⟩)) =
              ⟨(rc.1, 0), (YoungDiagram.mem_cells _).mpr
                (YoungDiagram.mem_iff_lt_colLen.mpr rc.2)⟩ := Subtype.ext (by simp [b, eLen])
          dsimp only [fFin]
          rw [TauCeti.YoungTableau.colExchange_apply, hcell,
            SymmetricGroup.colExchangeCellPerm_apply_orderEmb _ 0 m hk I₀ hI₀_card j]
          have hcell1 :
              (⟨((j : ℕ), 1), (YoungDiagram.mem_cells _).mpr
                (YoungDiagram.mem_iff_lt_colLen.mpr (j.2.trans_le hk))⟩ :
                ↥(twoColumnDiagram n m).cells) =
              mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨j.2, rfl⟩)) :=
            Subtype.ext (by simp)
          rw [hcell1, twoColumnTableau_apply_col_one hm S.1 S.2 j.2, Equiv.apply_symm_apply,
            ← Finset.coe_orderIsoOfFin_apply]
          exact congrArg Subtype.val
            (OrderIso.apply_symm_apply ((Finset.univ \ S.1).orderIsoOfFin
              (card_compl_finset rfl S.2)) ⟨y, hy.1⟩)
        refine ⟨b, Finset.mem_filter.mpr ⟨hbI, ?_⟩, hfb⟩
        change (fFin b : ℕ) < (d : ℕ)
        rw [hfb]
        exact hy.2
    have hS_bij : (a : ℕ) = (S.1.filter (· < d)).card := by
      rw [← card_fin_filter_lt a]
      refine Finset.card_bij (fun x _ ↦ S.1.orderEmbOfFin S.2 x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S.1 S.2 x,
          (S.1.orderEmbOfFin S.2).lt_iff_lt.mpr hx.2⟩
      · intro x₁ _ x₂ _ h; exact (S.1.orderEmbOfFin S.2).injective h
      · intro y hy
        rw [Finset.mem_filter] at hy
        let j := (S.1.orderIsoOfFin S.2).symm ⟨y, hy.1⟩
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hj_eq : S.1.orderEmbOfFin S.2 j = y := by
            simp [← Finset.coe_orderIsoOfFin_apply, j]
          exact (S.1.orderEmbOfFin S.2).lt_iff_lt.mp (hj_eq.symm ▸ hy.2)
        · simp [← Finset.coe_orderIsoOfFin_apply, j]
    have hdisj : Disjoint ((Finset.univ \ S.1).filter (· < d)) (S.1.filter (· < d)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rw [Finset.mem_filter, Finset.mem_sdiff] at hy1
      rw [Finset.mem_filter] at hy2
      exact hy1.1.2 hy2.1
    rw [hI_bij, hS_bij, ← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ \ S.1).filter (· < d) ∪ S.1.filter (· < d) =
        Finset.univ.filter (· < d) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      tauto
    rw [hunion, card_fin_filter_lt d]
  exact ⟨(U.filter fun p ↦ P p ∧ Q p).card + Nat.choose (n - m) 2, by omega⟩

/-- For all $n$-subsets $S, T \subseteq \mathrm{Fin}\,(n + m)$ with $1 \le m \le n$ and
$p := n - m$, the basis coefficient $\langle g_S, v_T \rangle$ equals:
$$
\langle g_S, v_T \rangle = \begin{cases}
1 & \text{if } S = T, \\
(-1)^{\sum_{d \in S \cap T} d + \binom{p}{2} + 1}
  = (-1)^{\sum_{d \in S \cap T} (d + 1) + \binom{p+1}{2} + 1}
  & \text{if } \lvert S \cap T \rvert = p, \\
0 & \text{if } S \ne T \text{ and } \lvert S \cap T \rvert > p.
\end{cases}
$$ -/
theorem basisCoeff_garnirVec (k : Type*) [CommRing k] {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n)
    (S T : {S : Finset (Fin (n + m)) // S.card = n}) :
    let p := n - m
    basisCoeff k hm (garnirVec k hm S) T =
      if S = T then 1
      else if (S.1 ∩ T.1).card = p then
        (-1 : k) ^ ((∑ d ∈ S.1 ∩ T.1, (d : ℕ)) + Nat.choose p 2 + 1)
      else 0 := by
  classical
  dsimp only
  have hk : m ≤ (twoColumnDiagram n m).colLen 1 := by simp [colLen_twoColumnDiagram_one hm]
  let tS := twoColumnTableau hm S.1 S.2
  have hg : garnirVec k hm S = vBasis k hm S -
      ∑ I : {I : Finset (Fin ((twoColumnDiagram n m).colLen 0)) // I.card = m},
        SymmetricGroup.columnTabloid k (TauCeti.YoungTableau.colExchange tS 0 m hk I.1 I.2) := by
    rw [garnirVec_def, TauCeti.YoungTableau.fultonGarnir_def, vBasis_apply, vBasisVec_def]
  rw [basisCoeff_def, hg, map_sub, Finsupp.sub_apply, map_sum, Module.Basis.repr_self]
  rw [show (∑ x : {I : Finset (Fin ((twoColumnDiagram n m).colLen 0)) // I.card = m},
      (vBasis k hm).repr (SymmetricGroup.columnTabloid k
        (TauCeti.YoungTableau.colExchange tS 0 m hk x.1 x.2))) T =
      ∑ x : {I : Finset (Fin ((twoColumnDiagram n m).colLen 0)) // I.card = m},
      (vBasis k hm).repr (SymmetricGroup.columnTabloid k
        (TauCeti.YoungTableau.colExchange tS 0 m hk x.1 x.2)) T from
    map_sum (Finsupp.applyAddHom T) _ _]
  simp_rw [vBasis_repr_columnTabloid]
  let eLen : Fin ((twoColumnDiagram n m).colLen 0) ≃ Fin n :=
    finCongr (colLen_twoColumnDiagram_zero n m)
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte, Finsupp.single_eq_same]
    have hzero : ∀ I : {I : Finset (Fin ((twoColumnDiagram n m).colLen 0)) // I.card = m},
        (if colZeroSubset hm (TauCeti.YoungTableau.colExchange tS 0 m hk I.1 I.2) = S.1 then
          ((Equiv.Perm.sign (TauCeti.YoungTableau.colExchange tS 0 m hk I.1 I.2).colSortPerm : ℤ) :
            k)
        else 0) = 0 := by
      intro I
      rw [ite_eq_right_iff]
      intro heq
      have hmpos : 0 < (Finset.univ \ S.1).card := by
        rw [card_compl_finset rfl S.2]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hmpos
      have hx' : x ∈ S.1 := by
        rw [← heq, colZeroSubset_colExchange hm S I]
        exact Finset.mem_union_left _ hx
      exact absurd hx' (Finset.mem_sdiff.mp hx).2
    simp [hzero]
  · simp only [hST, ↓reduceIte]
    have hsingle : Finsupp.single S (1 : k) T = 0 := by simp [hST]
    rw [hsingle, zero_sub]
    have hcard_ex : ∀ I : {I : Finset (Fin ((twoColumnDiagram n m).colLen 0)) // I.card = m},
        (S.1 ∩ colZeroSubset hm (TauCeti.YoungTableau.colExchange tS 0 m hk I.1 I.2)).card =
          n - m := by
      intro I
      rw [colZeroSubset_colExchange hm S I]
      have hinter :
          S.1 ∩ ((Finset.univ \ S.1) ∪ (Finset.univ \ I.1).image
            fun r ↦ S.1.orderEmbOfFin S.2 (eLen r)) =
          (Finset.univ \ I.1).image fun r ↦ S.1.orderEmbOfFin S.2 (eLen r) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxS, hxn | ⟨r, hr, rfl⟩⟩
          · exact absurd hxS hxn
          · exact ⟨r, hr, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          exact ⟨Finset.orderEmbOfFin_mem S.1 S.2 _, Or.inr ⟨r, hr, rfl⟩⟩
      have hIcard : I.1.card = m := I.2
      rw [hinter, Finset.card_image_of_injective _ (fun r₁ r₂ h ↦
          eLen.injective ((S.1.orderEmbOfFin S.2).injective h)),
        Finset.card_sdiff, Finset.inter_univ, hIcard, Finset.card_univ, Fintype.card_fin,
        colLen_twoColumnDiagram_zero]
    by_cases hcardST : (S.1 ∩ T.1).card = n - m
    · simp only [hcardST, ↓reduceIte]
      let I₀ := garnirComplementSet S T
      have himg := image_garnirComplementSet S T
      have hI₀_card := card_garnirComplementSet hm S T hcardST
      let I₀_sub : {I : Finset (Fin ((twoColumnDiagram n m).colLen 0)) // I.card = m} :=
        ⟨I₀, hI₀_card⟩
      have hT_eq_ex : colZeroSubset hm (TauCeti.YoungTableau.colExchange tS 0 m hk I₀ hI₀_card) =
          T.1 := by
        rw [colZeroSubset_colExchange hm S I₀_sub]
        have hcomp_sub : Finset.univ \ S.1 ⊆ T.1 := by
          have hT_split : (T.1 \ S.1).card = m := by
            have h := Finset.card_sdiff_add_card_inter T.1 S.1
            rw [Finset.inter_comm] at h
            rw [T.2, hcardST] at h
            omega
          have hsub : T.1 \ S.1 ⊆ Finset.univ \ S.1 := fun x hx ↦
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
          have heq := Finset.eq_of_subset_of_card_le hsub
            (by rw [hT_split, card_compl_finset rfl S.2])
          rw [← heq]
          exact Finset.sdiff_subset
        change (Finset.univ \ S.1) ∪
            (Finset.univ \ garnirComplementSet S T).image
              (fun r ↦ S.1.orderEmbOfFin S.2 (eLen r)) = T.1
        rw [himg]
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_inter, true_and]
        constructor
        · rintro (hx | ⟨_, hxT⟩)
          · exact hcomp_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
          · exact hxT
        · intro hxT
          by_cases hxS : x ∈ S.1
          · exact Or.inr ⟨hxS, hxT⟩
          · exact Or.inl hxS
      have hunique :
          ∀ I : {I : Finset (Fin ((twoColumnDiagram n m).colLen 0)) // I.card = m},
            I ≠ I₀_sub →
              (if colZeroSubset hm (TauCeti.YoungTableau.colExchange tS 0 m hk I.1 I.2) = T.1 then
                ((Equiv.Perm.sign
                  (TauCeti.YoungTableau.colExchange tS 0 m hk I.1 I.2).colSortPerm : ℤ) : k)
              else 0) = 0 := by
        intro I hIne
        rw [ite_eq_right_iff]
        intro heq
        exfalso
        apply hIne
        apply Subtype.ext
        ext r
        have hmem_T : S.1.orderEmbOfFin S.2 (eLen r) ∈ T.1 ↔ r ∉ I.1 := by
          rw [← heq, colZeroSubset_colExchange hm S I]
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
            true_and]
          constructor
          · rintro (hn | ⟨r', hr', he⟩)
            · exact absurd (Finset.orderEmbOfFin_mem S.1 S.2 _) hn
            · cases eLen.injective ((S.1.orderEmbOfFin S.2).injective he)
              exact hr'
          · intro hnr
            exact Or.inr ⟨r, hnr, rfl⟩
        change r ∈ I.1 ↔ r ∈ I₀_sub.1
        dsimp only [I₀_sub, I₀, garnirComplementSet]
        rw [Finset.mem_filter]
        exact ⟨fun hr ↦ ⟨Finset.mem_univ _, fun hT ↦ (hmem_T.mp hT) hr⟩,
          fun hr ↦ by_contra fun hnr ↦ hr.2 (hmem_T.mpr hnr)⟩
      rw [Finset.sum_eq_single_of_mem I₀_sub (Finset.mem_univ _) (fun I _ hIne ↦ hunique I hIne)]
      dsimp only [I₀_sub]
      simp only [hT_eq_ex, ↓reduceIte]
      rw [sign_colSortPerm_colExchange hm S I₀_sub]
      obtain ⟨M, hM⟩ := invCount_colExchange_compl hm S T hcardST
      have hpow :
          (-1 : k) ^ invCount (fun r : Fin n ↦
            (twoColumnCardEquiv hm
              ((TauCeti.YoungTableau.colExchange tS 0 m hk I₀ hI₀_card)
                (mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩)))) : ℕ)) *
            (-1 : k) ^ (2 * M) =
            (-1 : k) ^ ((∑ d ∈ S.1 ∩ T.1, (d : ℕ)) + Nat.choose (n - m) 2) := by
        rw [← pow_add]
        exact congrArg ((-1 : k) ^ ·) hM
      have heven : (-1 : k) ^ (2 * M) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      rw [heven, mul_one] at hpow
      change - ((↑((-1 : ℤˣ) ^ _ : ℤˣ) : ℤ) : k) = _
      have hcast : ∀ m : ℕ, ((↑((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) : k) = (-1 : k) ^ m := fun m ↦ by simp
      rw [hcast, hpow, pow_succ (-1 : k), mul_neg_one]
    · simp only [hcardST, ↓reduceIte]
      have hzero : ∀ I : {I : Finset (Fin ((twoColumnDiagram n m).colLen 0)) // I.card = m},
          (if colZeroSubset hm (TauCeti.YoungTableau.colExchange tS 0 m hk I.1 I.2) = T.1 then
            ((Equiv.Perm.sign
              (TauCeti.YoungTableau.colExchange tS 0 m hk I.1 I.2).colSortPerm : ℤ) : k)
          else 0) = 0 := by
        intro I
        rw [ite_eq_right_iff]
        intro heq
        exact absurd (heq ▸ hcard_ex I) hcardST
      simp [hzero]

end Papers.arxiv_2307_00587
