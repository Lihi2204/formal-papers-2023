module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Guffanti, "Rich doctrines and
   Henkin's Theorem", arXiv:2310.08374 (v2), https://arxiv.org/abs/2310.08374v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08374.ConstantColimit
public import Papers.arxiv_2310_08374.DirectedColimitQuantifiers

/-!
# Additional Logical Structure on `constColimit P Λ` (`P̲`)

This module equips the constant-adjunction colimit doctrine `constColimit P Λ` (`P̲`) with all
inherited logical structures (primary, bottom, bounded, finite joins, implicative, Heyting,
Boolean, elementary, existential, and universal), proves structure preservation for the canonical
inclusion `constColimitHom P Λ` and the universal extension `constColimitExtend P Λ R H c`, and
establishes the explicit formulas needed in Sections 3.2 and 3.4 of Francesca Guffanti, "Rich
doctrines and Henkin's Theorem" (`arXiv:2310.08374v2`).

## Main declarations

- `constColimit_isPrimary`, `constColimit_hasBot`, `constColimit_isBounded`,
  `constColimit_hasFiniteJoins`, `constColimit_isImplicative`, `constColimit_isHeyting`,
  `constColimit_isBoolean`, `constColimit_isElementary`, `constColimit_isExistential`,
  `constColimit_isUniversal`: inherited doctrine structure instances on `constColimit P Λ`.
- `constColimitHom_*` and `constColimitExtend_*`: structure preservation for `constColimitHom P Λ`
  and `constColimitExtend P Λ R H c`.
- `constColimit_top_eq`, `constColimit_inf_eq`, `constColimit_bot_eq`, `constColimit_boundedTop_eq`,
  `constColimit_sup_eq`, `constColimit_himp_eq`, `constColimit_neg_eq`: explicit fiber operations
  on `constColimFiberMk`.
- `constColimit_existsQuant_eq`, `constColimit_existsQuant_terminalObj_snd`,
  `constColimit_existsQuant_terminal_snd`, `constColimit_comp_impl_eq`: explicit existential
  quantification and Henkin implication formulas for Section 3.2.
- `constColimit_not_boundedTop_le_bot_of_ne`, `constColimit_not_boundedTop_le_bot`,
  `constColimit_not_top_le_bot`, `constColimit_nontrivial_fiber`,
  `constColimit_nontrivial_terminal`: consistency and nontrivial fibers of `constColimit P Λ`
  (base case `q = 0` of Section 3.4).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w uL u' v' w'

/-! ### Algebraic logical structures on `constColimit P Λ` -/

section AlgebraicStructures

variable (P : Doctrine.{u, v, w}) (Λ : Type uL)
  (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
  (c : (X : P.C) → Λ → (⊤_ R.C ⟶ H.base.obj X))

/-- Each object of `constDiagram P Λ` is primary whenever `P` is primary. -/
instance constDiagram_obj_isPrimary [P.IsPrimary] (l : ConstList P Λ) :
    ((constDiagram P Λ).obj l).IsPrimary :=
  addConst_isPrimary P (listProd P l.entries)

/-- Each object of `constDiagram P Λ` has bottom elements whenever `P` does. -/
instance constDiagram_obj_hasBot [P.HasBot] (l : ConstList P Λ) :
    ((constDiagram P Λ).obj l).HasBot :=
  addConst_hasBot P (listProd P l.entries)

/-- Each object of `constDiagram P Λ` is bounded whenever `P` is bounded. -/
instance constDiagram_obj_isBounded [P.IsBounded] (l : ConstList P Λ) :
    ((constDiagram P Λ).obj l).IsBounded :=
  addConst_isBounded P (listProd P l.entries)

/-- Each object of `constDiagram P Λ` has finite joins whenever `P` does. -/
instance constDiagram_obj_hasFiniteJoins [P.HasFiniteJoins] (l : ConstList P Λ) :
    ((constDiagram P Λ).obj l).HasFiniteJoins :=
  addConst_hasFiniteJoins P (listProd P l.entries)

/-- Each object of `constDiagram P Λ` is implicative whenever `P` is implicative. -/
instance constDiagram_obj_isImplicative [P.IsImplicative] (l : ConstList P Λ) :
    ((constDiagram P Λ).obj l).IsImplicative :=
  addConst_isImplicative P (listProd P l.entries)

/-- Each object of `constDiagram P Λ` is Heyting whenever `P` is Heyting. -/
instance constDiagram_obj_isHeyting [P.IsHeyting] (l : ConstList P Λ) :
    ((constDiagram P Λ).obj l).IsHeyting :=
  addConst_isHeyting P (listProd P l.entries)

/-- Each object of `constDiagram P Λ` is Boolean whenever `P` is Boolean. -/
instance constDiagram_obj_isBoolean [P.IsBoolean] (l : ConstList P Λ) :
    ((constDiagram P Λ).obj l).IsBoolean :=
  addConst_isBoolean P (listProd P l.entries)

/-- `constColimit P Λ` is primary whenever `P` is primary. -/
instance constColimit_isPrimary [P.IsPrimary] : (constColimit P Λ).IsPrimary :=
  directedColimit_isPrimary (constDiagram P Λ) (fun h ↦ constDiagramMap_isPrimary P h)

/-- The canonical inclusion `constColimitHom P Λ` is primary whenever `P` is primary. -/
theorem constColimitHom_isPrimary [P.IsPrimary] : (constColimitHom P Λ).IsPrimary := by
  rw [constColimitHom_def]
  exact (addConstHom_isPrimary P (⊤_ P.C)).comp
    (directedColimitInj_isPrimary (constDiagram P Λ)
      (fun h ↦ constDiagramMap_isPrimary P h) ConstList.nil)

/-- The universal extension `constColimitExtend P Λ R H c` is primary whenever `H` is primary. -/
theorem constColimitExtend_isPrimary [P.IsPrimary] [R.IsPrimary] (hH : H.IsPrimary) :
    (constColimitExtend P Λ R H c).IsPrimary := by
  rw [constColimitExtend_def]
  exact directedColimitDesc_isPrimary (constDiagram P Λ)
    (fun h ↦ constDiagramMap_isPrimary P h) R (constColimitCoconeHom P Λ R H c)
    (constColimitCoconeHom_compat P Λ R H c) (constColimitCoconeHom_isPrimary P Λ R H c hH)

/-- Explicit formula for the top element in `(constColimit P Λ).fiber (constColimObj P Λ A)`. -/
theorem constColimit_top_eq [P.IsPrimary] (l : ConstList P Λ) (A : P.C) :
    (constColimit P Λ).top (constColimObj P Λ A) =
      constColimFiberMk P Λ l (P.top (listProd P l.entries ⨯ A)) := by
  rw [constColimFiberMk_def]
  let A' : ((constDiagram P Λ).obj l).C := ⟨A⟩
  have hA : colimObjMk (constDiagram P Λ) l A' = constColimObj P Λ A :=
    colimObjMk_constDiagram P Λ l ⟨A⟩
  have htop : (constColimit P Λ).top (colimObjMk (constDiagram P Λ) l A') =
      colimFiberMk (constDiagram P Λ) l A' (((constDiagram P Λ).obj l).top A') :=
    directedColimit_top_mk (constDiagram P Λ) (fun h ↦ constDiagramMap_isPrimary P h) l A'
  have hre : (constColimit P Λ).reindex (eqToHom hA.symm)
      ((constColimit P Λ).top (colimObjMk (constDiagram P Λ) l A')) =
      (constColimit P Λ).top (constColimObj P Λ A) :=
    (constColimit P Λ).reindex_top (eqToHom hA.symm)
  rw [← hre, htop]
  exact congrArg ((constColimit P Λ).reindex (eqToHom hA.symm))
    (congrArg (colimFiberMk (constDiagram P Λ) l A')
      (addConst_top P (listProd P l.entries) ⟨A⟩))

/-- Explicit formula for binary meets on `constColimFiberMk` at a common constant list `l`. -/
@[simp] theorem constColimit_inf_eq [P.IsPrimary] (l : ConstList P Λ) {A : P.C}
    (φ ψ : P.fiber (listProd P l.entries ⨯ A)) :
    (constColimit P Λ).inf (constColimObj P Λ A)
        (constColimFiberMk P Λ l φ) (constColimFiberMk P Λ l ψ) =
      constColimFiberMk P Λ l (P.inf (listProd P l.entries ⨯ A) φ ψ) := by
  rw [constColimFiberMk_def, constColimFiberMk_def, constColimFiberMk_def,
    ← (constColimit P Λ).reindex_inf]
  let A' : ((constDiagram P Λ).obj l).C := ⟨A⟩
  have hinf : (constColimit P Λ).inf (colimObjMk (constDiagram P Λ) l A')
      (colimFiberMk (constDiagram P Λ) l A' φ) (colimFiberMk (constDiagram P Λ) l A' ψ) =
      colimFiberMk (constDiagram P Λ) l A' (((constDiagram P Λ).obj l).inf A' φ ψ) :=
    directedColimit_inf_mk (constDiagram P Λ) (fun h ↦ constDiagramMap_isPrimary P h) l A' φ ψ
  rw [hinf]
  exact congrArg ((constColimit P Λ).reindex (eqToHom (colimObjMk_constDiagram P Λ l ⟨A⟩).symm))
    (congrArg (colimFiberMk (constDiagram P Λ) l A')
      (addConst_inf P (listProd P l.entries) ⟨A⟩ φ ψ))

/-- `constColimit P Λ` has bottom elements whenever `P` has bottom elements. -/
instance constColimit_hasBot [P.HasBot] : (constColimit P Λ).HasBot :=
  directedColimit_hasBot (constDiagram P Λ) (fun h ↦ constDiagramMap_hasBot P h)

/-- `constColimitHom P Λ` preserves bottom elements whenever `P` has bottom elements. -/
theorem constColimitHom_hasBot [P.HasBot] : (constColimitHom P Λ).HasBot := by
  rw [constColimitHom_def]
  exact (addConstHom_hasBot P (⊤_ P.C)).comp
    (directedColimitInj_hasBot (constDiagram P Λ)
      (fun h ↦ constDiagramMap_hasBot P h) ConstList.nil)

/-- `constColimitExtend P Λ R H c` preserves bottom elements whenever `H` does. -/
theorem constColimitExtend_hasBot [P.HasBot] [R.HasBot] (hH : H.HasBot) :
    (constColimitExtend P Λ R H c).HasBot := by
  rw [constColimitExtend_def]
  exact directedColimitDesc_hasBot (constDiagram P Λ)
    (fun h ↦ constDiagramMap_hasBot P h) R (constColimitCoconeHom P Λ R H c)
    (constColimitCoconeHom_compat P Λ R H c) (constColimitCoconeHom_hasBot P Λ R H c hH)

/-- Explicit formula for the bottom element in `(constColimit P Λ).fiber (constColimObj P Λ A)`. -/
theorem constColimit_bot_eq [P.HasBot] (l : ConstList P Λ) (A : P.C) :
    (constColimit P Λ).bot (constColimObj P Λ A) =
      constColimFiberMk P Λ l (P.bot (listProd P l.entries ⨯ A)) := by
  rw [constColimFiberMk_def]
  let A' : ((constDiagram P Λ).obj l).C := ⟨A⟩
  have hA : colimObjMk (constDiagram P Λ) l A' = constColimObj P Λ A :=
    colimObjMk_constDiagram P Λ l ⟨A⟩
  have hbot : (constColimit P Λ).bot (colimObjMk (constDiagram P Λ) l A') =
      colimFiberMk (constDiagram P Λ) l A' (((constDiagram P Λ).obj l).bot A') :=
    directedColimit_bot_mk (constDiagram P Λ) (fun h ↦ constDiagramMap_hasBot P h) l A'
  have hre : (constColimit P Λ).reindex (eqToHom hA.symm)
      ((constColimit P Λ).bot (colimObjMk (constDiagram P Λ) l A')) =
      (constColimit P Λ).bot (constColimObj P Λ A) :=
    (constColimit P Λ).reindex_bot (eqToHom hA.symm)
  rw [← hre, hbot]
  exact congrArg ((constColimit P Λ).reindex (eqToHom hA.symm))
    (congrArg (colimFiberMk (constDiagram P Λ) l A')
      (addConst_bot P (listProd P l.entries) ⟨A⟩))

/-- `constColimit P Λ` is bounded whenever `P` is bounded. -/
instance constColimit_isBounded [P.IsBounded] : (constColimit P Λ).IsBounded :=
  directedColimit_isBounded (constDiagram P Λ) (fun h ↦ constDiagramMap_isBounded P h)

/-- `constColimitHom P Λ` is bounded whenever `P` is bounded. -/
theorem constColimitHom_isBounded [P.IsBounded] : (constColimitHom P Λ).IsBounded := by
  rw [constColimitHom_def]
  exact (addConstHom_isBounded P (⊤_ P.C)).comp
    (directedColimitInj_isBounded (constDiagram P Λ)
      (fun h ↦ constDiagramMap_isBounded P h) ConstList.nil)

/-- `constColimitExtend P Λ R H c` is bounded whenever `H` is bounded. -/
theorem constColimitExtend_isBounded [P.IsBounded] [R.IsBounded] (hH : H.IsBounded) :
    (constColimitExtend P Λ R H c).IsBounded := by
  rw [constColimitExtend_def]
  exact directedColimitDesc_isBounded (constDiagram P Λ)
    (fun h ↦ constDiagramMap_isBounded P h) R (constColimitCoconeHom P Λ R H c)
    (constColimitCoconeHom_compat P Λ R H c) (constColimitCoconeHom_isBounded P Λ R H c hH)

/-- Explicit formula for the bounded top element in
`(constColimit P Λ).fiber (constColimObj P Λ A)`. -/
theorem constColimit_boundedTop_eq [P.IsBounded] (l : ConstList P Λ) (A : P.C) :
    (constColimit P Λ).boundedTop (constColimObj P Λ A) =
      constColimFiberMk P Λ l (P.boundedTop (listProd P l.entries ⨯ A)) := by
  rw [constColimFiberMk_def]
  let A' : ((constDiagram P Λ).obj l).C := ⟨A⟩
  have hA : colimObjMk (constDiagram P Λ) l A' = constColimObj P Λ A :=
    colimObjMk_constDiagram P Λ l ⟨A⟩
  have htop : (constColimit P Λ).boundedTop (colimObjMk (constDiagram P Λ) l A') =
      colimFiberMk (constDiagram P Λ) l A' (((constDiagram P Λ).obj l).boundedTop A') :=
    directedColimit_boundedTop_mk (constDiagram P Λ) (fun h ↦ constDiagramMap_isBounded P h) l A'
  have hre : (constColimit P Λ).reindex (eqToHom hA.symm)
      ((constColimit P Λ).boundedTop (colimObjMk (constDiagram P Λ) l A')) =
      (constColimit P Λ).boundedTop (constColimObj P Λ A) :=
    (constColimit P Λ).reindex_boundedTop (eqToHom hA.symm)
  rw [← hre, htop]
  exact congrArg ((constColimit P Λ).reindex (eqToHom hA.symm))
    (congrArg (colimFiberMk (constDiagram P Λ) l A')
      (addConst_boundedTop P (listProd P l.entries) ⟨A⟩))

/-- `constColimit P Λ` has finite joins whenever `P` has finite joins. -/
instance constColimit_hasFiniteJoins [P.HasFiniteJoins] : (constColimit P Λ).HasFiniteJoins :=
  directedColimit_hasFiniteJoins (constDiagram P Λ) (fun h ↦ constDiagramMap_hasFiniteJoins P h)

/-- `constColimitHom P Λ` preserves finite joins whenever `P` has finite joins. -/
theorem constColimitHom_hasFiniteJoins [P.HasFiniteJoins] :
    (constColimitHom P Λ).HasFiniteJoins := by
  rw [constColimitHom_def]
  exact (addConstHom_hasFiniteJoins P (⊤_ P.C)).comp
    (directedColimitInj_hasFiniteJoins (constDiagram P Λ)
      (fun h ↦ constDiagramMap_hasFiniteJoins P h) ConstList.nil)

/-- `constColimitExtend P Λ R H c` preserves finite joins whenever `H` does. -/
theorem constColimitExtend_hasFiniteJoins [P.HasFiniteJoins] [R.HasFiniteJoins]
    (hH : H.HasFiniteJoins) : (constColimitExtend P Λ R H c).HasFiniteJoins := by
  rw [constColimitExtend_def]
  exact directedColimitDesc_hasFiniteJoins (constDiagram P Λ)
    (fun h ↦ constDiagramMap_hasFiniteJoins P h) R (constColimitCoconeHom P Λ R H c)
    (constColimitCoconeHom_compat P Λ R H c) (constColimitCoconeHom_hasFiniteJoins P Λ R H c hH)

/-- Explicit formula for binary joins on `constColimFiberMk` at a common constant list `l`. -/
@[simp] theorem constColimit_sup_eq [P.HasFiniteJoins] (l : ConstList P Λ) {A : P.C}
    (φ ψ : P.fiber (listProd P l.entries ⨯ A)) :
    (constColimit P Λ).sup (constColimObj P Λ A)
        (constColimFiberMk P Λ l φ) (constColimFiberMk P Λ l ψ) =
      constColimFiberMk P Λ l (P.sup (listProd P l.entries ⨯ A) φ ψ) := by
  rw [constColimFiberMk_def, constColimFiberMk_def, constColimFiberMk_def,
    ← (constColimit P Λ).reindex_sup]
  let A' : ((constDiagram P Λ).obj l).C := ⟨A⟩
  have hsup : (constColimit P Λ).sup (colimObjMk (constDiagram P Λ) l A')
      (colimFiberMk (constDiagram P Λ) l A' φ) (colimFiberMk (constDiagram P Λ) l A' ψ) =
      colimFiberMk (constDiagram P Λ) l A' (((constDiagram P Λ).obj l).sup A' φ ψ) :=
    directedColimit_sup_mk (constDiagram P Λ) (fun h ↦ constDiagramMap_hasFiniteJoins P h) l A' φ ψ
  rw [hsup]
  exact congrArg ((constColimit P Λ).reindex (eqToHom (colimObjMk_constDiagram P Λ l ⟨A⟩).symm))
    (congrArg (colimFiberMk (constDiagram P Λ) l A')
      (addConst_sup P (listProd P l.entries) ⟨A⟩ φ ψ))

/-- `constColimit P Λ` is implicative whenever `P` is implicative. -/
instance constColimit_isImplicative [P.IsImplicative] : (constColimit P Λ).IsImplicative :=
  directedColimit_isImplicative (constDiagram P Λ) (fun h ↦ constDiagramMap_isImplicative P h)

/-- `constColimitHom P Λ` is implicative whenever `P` is implicative. -/
theorem constColimitHom_isImplicative [P.IsImplicative] : (constColimitHom P Λ).IsImplicative := by
  rw [constColimitHom_def]
  exact (addConstHom_isImplicative P (⊤_ P.C)).comp
    (directedColimitInj_isImplicative (constDiagram P Λ)
      (fun h ↦ constDiagramMap_isImplicative P h) ConstList.nil)

/-- `constColimitExtend P Λ R H c` is implicative whenever `H` is implicative. -/
theorem constColimitExtend_isImplicative [P.IsImplicative] [R.IsImplicative]
    (hH : H.IsImplicative) : (constColimitExtend P Λ R H c).IsImplicative := by
  rw [constColimitExtend_def]
  exact directedColimitDesc_isImplicative (constDiagram P Λ)
    (fun h ↦ constDiagramMap_isImplicative P h) R (constColimitCoconeHom P Λ R H c)
    (constColimitCoconeHom_compat P Λ R H c) (constColimitCoconeHom_isImplicative P Λ R H c hH)

/-- Explicit formula for Heyting implication on `constColimFiberMk` at a common list `l`. -/
@[simp] theorem constColimit_himp_eq [P.IsImplicative] (l : ConstList P Λ) {A : P.C}
    (φ ψ : P.fiber (listProd P l.entries ⨯ A)) :
    (constColimit P Λ).imp (constColimObj P Λ A)
        (constColimFiberMk P Λ l φ) (constColimFiberMk P Λ l ψ) =
      constColimFiberMk P Λ l (P.imp (listProd P l.entries ⨯ A) φ ψ) := by
  rw [constColimFiberMk_def, constColimFiberMk_def, constColimFiberMk_def,
    ← (constColimit P Λ).reindex_imp]
  let A' : ((constDiagram P Λ).obj l).C := ⟨A⟩
  have himp : (constColimit P Λ).imp (colimObjMk (constDiagram P Λ) l A')
      (colimFiberMk (constDiagram P Λ) l A' φ) (colimFiberMk (constDiagram P Λ) l A' ψ) =
      colimFiberMk (constDiagram P Λ) l A' (((constDiagram P Λ).obj l).imp A' φ ψ) :=
    directedColimit_imp_mk (constDiagram P Λ) (fun h ↦ constDiagramMap_isImplicative P h) l A' φ ψ
  rw [himp]
  exact congrArg ((constColimit P Λ).reindex (eqToHom (colimObjMk_constDiagram P Λ l ⟨A⟩).symm))
    (congrArg (colimFiberMk (constDiagram P Λ) l A')
      (addConst_imp P (listProd P l.entries) ⟨A⟩ φ ψ))

/-- Explicit formula for negation on `constColimFiberMk` at a constant list `l`. -/
@[simp] theorem constColimit_neg_eq [P.IsImplicative] [P.HasBot] (l : ConstList P Λ) {A : P.C}
    (φ : P.fiber (listProd P l.entries ⨯ A)) :
    (constColimit P Λ).neg (constColimObj P Λ A) (constColimFiberMk P Λ l φ) =
      constColimFiberMk P Λ l (P.neg (listProd P l.entries ⨯ A) φ) := by
  rw [Doctrine.neg_def, constColimit_bot_eq P Λ l A, constColimit_himp_eq, ← Doctrine.neg_def]

/-- `constColimit P Λ` is Heyting whenever `P` is Heyting. -/
instance constColimit_isHeyting [P.IsHeyting] : (constColimit P Λ).IsHeyting :=
  directedColimit_isHeyting (constDiagram P Λ) (fun h ↦ constDiagramMap_isHeyting P h)

/-- `constColimitHom P Λ` is Heyting whenever `P` is Heyting. -/
theorem constColimitHom_isHeyting [P.IsHeyting] : (constColimitHom P Λ).IsHeyting := by
  rw [constColimitHom_def]
  exact (addConstHom_isHeyting P (⊤_ P.C)).comp
    (directedColimitInj_isHeyting (constDiagram P Λ)
      (fun h ↦ constDiagramMap_isHeyting P h) ConstList.nil)

/-- `constColimitExtend P Λ R H c` is Heyting whenever `H` is Heyting. -/
theorem constColimitExtend_isHeyting [P.IsHeyting] [R.IsHeyting] (hH : H.IsHeyting) :
    (constColimitExtend P Λ R H c).IsHeyting := by
  rw [constColimitExtend_def]
  exact directedColimitDesc_isHeyting (constDiagram P Λ)
    (fun h ↦ constDiagramMap_isHeyting P h) R (constColimitCoconeHom P Λ R H c)
    (constColimitCoconeHom_compat P Λ R H c) (constColimitCoconeHom_isHeyting P Λ R H c hH)

/-- `constColimit P Λ` is Boolean whenever `P` is Boolean. -/
instance constColimit_isBoolean [P.IsBoolean] : (constColimit P Λ).IsBoolean :=
  directedColimit_isBoolean (constDiagram P Λ) (fun h ↦ constDiagramMap_isBoolean P h)

/-- `constColimitHom P Λ` is Boolean whenever `P` is Boolean. -/
theorem constColimitHom_isBoolean [P.IsBoolean] : (constColimitHom P Λ).IsBoolean :=
  constColimitHom_isHeyting P Λ

/-- `constColimitExtend P Λ R H c` is Boolean whenever `H` is Boolean. -/
theorem constColimitExtend_isBoolean [P.IsBoolean] [R.IsBoolean] (hH : H.IsBoolean) :
    (constColimitExtend P Λ R H c).IsBoolean :=
  constColimitExtend_isHeyting P Λ R H c hH

end AlgebraicStructures

/-! ### Elementary, existential, and universal structures on `constColimit P Λ` -/

section QuantifierStructures

variable (P : Doctrine.{u, v, w}) (Λ : Type uL)
  (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
  (c : (X : P.C) → Λ → (⊤_ R.C ⟶ H.base.obj X))

/-- Each object of `constDiagram P Λ` is elementary whenever `P` is elementary. -/
instance constDiagram_obj_isElementary [P.IsElementary] (l : ConstList P Λ) :
    ((constDiagram P Λ).obj l).IsElementary :=
  addConst_isElementary P (listProd P l.entries)

/-- Each object of `constDiagram P Λ` is existential whenever `P` is existential. -/
instance constDiagram_obj_isExistential [P.IsExistential] (l : ConstList P Λ) :
    ((constDiagram P Λ).obj l).IsExistential :=
  addConst_isExistential P (listProd P l.entries)

/-- Each object of `constDiagram P Λ` is universal whenever `P` is universal. -/
instance constDiagram_obj_isUniversal [P.IsUniversal] (l : ConstList P Λ) :
    ((constDiagram P Λ).obj l).IsUniversal :=
  addConst_isUniversal P (listProd P l.entries)

/-- `constColimit P Λ` is elementary whenever `P` is elementary. -/
instance constColimit_isElementary [P.IsElementary] : (constColimit P Λ).IsElementary :=
  directedColimit_isElementary (constDiagram P Λ) (fun h ↦ constDiagramMap_isElementary P h)

/-- `constColimitHom P Λ` is elementary whenever `P` is elementary. -/
theorem constColimitHom_isElementary [P.IsElementary] : (constColimitHom P Λ).IsElementary := by
  rw [constColimitHom_def]
  exact (addConstHom_isElementary P (⊤_ P.C)).comp
    (directedColimitInj_isElementary (constDiagram P Λ)
      (fun h ↦ constDiagramMap_isElementary P h) ConstList.nil)

/-- `constColimitExtend P Λ R H c` is elementary whenever `H` is elementary. -/
theorem constColimitExtend_isElementary [P.IsElementary] [R.IsElementary] (hH : H.IsElementary) :
    (constColimitExtend P Λ R H c).IsElementary := by
  rw [constColimitExtend_def]
  exact directedColimitDesc_isElementary (constDiagram P Λ)
    (fun h ↦ constDiagramMap_isElementary P h) R (constColimitCoconeHom P Λ R H c)
    (constColimitCoconeHom_compat P Λ R H c) (constColimitCoconeHom_isElementary P Λ R H c hH)

/-- `constColimit P Λ` is existential whenever `P` is existential. -/
instance constColimit_isExistential [P.IsExistential] : (constColimit P Λ).IsExistential :=
  directedColimit_isExistential (constDiagram P Λ) (fun h ↦ constDiagramMap_isExistential P h)

/-- `constColimitHom P Λ` is existential whenever `P` is existential. -/
theorem constColimitHom_isExistential [P.IsExistential] : (constColimitHom P Λ).IsExistential := by
  rw [constColimitHom_def]
  exact (addConstHom_isExistential P (⊤_ P.C)).comp
    (directedColimitInj_isExistential (constDiagram P Λ)
      (fun h ↦ constDiagramMap_isExistential P h) ConstList.nil)

/-- `constColimitExtend P Λ R H c` is existential whenever `H` is existential. -/
theorem constColimitExtend_isExistential [P.IsExistential] [R.IsExistential]
    (hH : H.IsExistential) : (constColimitExtend P Λ R H c).IsExistential := by
  rw [constColimitExtend_def]
  exact directedColimitDesc_isExistential (constDiagram P Λ)
    (fun h ↦ constDiagramMap_isExistential P h) R (constColimitCoconeHom P Λ R H c)
    (constColimitCoconeHom_compat P Λ R H c) (constColimitCoconeHom_isExistential P Λ R H c hH)

/-- `constColimit P Λ` is universal whenever `P` is universal. -/
instance constColimit_isUniversal [P.IsUniversal] : (constColimit P Λ).IsUniversal :=
  directedColimit_isUniversal (constDiagram P Λ) (fun h ↦ constDiagramMap_isUniversal P h)

/-- `constColimitHom P Λ` is universal whenever `P` is universal. -/
theorem constColimitHom_isUniversal [P.IsUniversal] : (constColimitHom P Λ).IsUniversal := by
  rw [constColimitHom_def]
  exact (addConstHom_isUniversal P (⊤_ P.C)).comp
    (directedColimitInj_isUniversal (constDiagram P Λ)
      (fun h ↦ constDiagramMap_isUniversal P h) ConstList.nil)

/-- `constColimitExtend P Λ R H c` is universal whenever `H` is universal. -/
theorem constColimitExtend_isUniversal [P.IsUniversal] [R.IsUniversal] (hH : H.IsUniversal) :
    (constColimitExtend P Λ R H c).IsUniversal := by
  rw [constColimitExtend_def]
  exact directedColimitDesc_isUniversal (constDiagram P Λ)
    (fun h ↦ constDiagramMap_isUniversal P h) R (constColimitCoconeHom P Λ R H c)
    (constColimitCoconeHom_compat P Λ R H c) (constColimitCoconeHom_isUniversal P Λ R H c hH)

end QuantifierStructures

/-! ### Explicit existential and implication formulas for Section 3.2 -/

section ExplicitQuantifiers

variable (P : Doctrine.{u, v, w}) (Λ : Type uL)

private lemma reindex_iso_le_iff' {D : Doctrine.{u', v', w'}} {X Y : D.C} (e : X ≅ Y)
    (α β : D.fiber Y) : D.reindex e.hom α ≤ D.reindex e.hom β ↔ α ≤ β := by
  constructor
  · intro h
    have h' := D.reindex_mono e.inv h
    simpa using h'
  · exact fun h ↦ D.reindex_mono e.hom h

/-- Explicit formula for existential quantification in `constColimit P Λ` over a general base
object `constColimObj P Λ A` and quantified object `constColimObj P Λ B`. -/
theorem constColimit_existsQuant_eq [P.IsExistential] (l : ConstList P Λ) (A B : P.C)
    (φ : P.fiber (listProd P l.entries ⨯ (A ⨯ B))) :
    (constColimit P Λ).existsQuant (constColimObj P Λ A) (constColimObj P Λ B)
        ((constColimit P Λ).reindex (constColimProdIso P Λ A B).hom (constColimFiberMk P Λ l φ)) =
      constColimFiberMk P Λ l
        (P.existsQuant (listProd P l.entries ⨯ A) B
          (P.reindex (prod.associator (listProd P l.entries) A B).hom φ)) := by
  symm
  apply (constColimit P Λ).eq_existsQuant_of_adj
  intro β
  obtain ⟨l', ψ, rfl⟩ := constColimFiberMk_surjective P Λ β
  have hrhs_re :
      (constColimit P Λ).reindex (constColimProdIso P Λ A B).inv
          ((constColimit P Λ).reindex prod.fst (constColimFiberMk P Λ l' ψ)) =
        constColimFiberMk P Λ l' (P.reindex (prod.lift prod.fst (prod.snd ≫ prod.fst)) ψ) := by
    rw [← (constColimit P Λ).reindex_comp, constColimProdIso_inv_fst,
      constColimitHom_base_map_eq P Λ l', constColimit_reindex_constColimFiberMk_same]
  have hrhs_iff :
      (constColimit P Λ).reindex (constColimProdIso P Λ A B).hom (constColimFiberMk P Λ l φ) ≤
          (constColimit P Λ).reindex prod.fst (constColimFiberMk P Λ l' ψ) ↔
        constColimFiberMk P Λ l φ ≤
          constColimFiberMk P Λ l' (P.reindex (prod.lift prod.fst (prod.snd ≫ prod.fst)) ψ) := by
    rw [← reindex_iso_le_iff' (constColimProdIso P Λ A B).symm, Iso.symm_hom, hrhs_re,
      ← (constColimit P Λ).reindex_comp, Iso.inv_hom_id, (constColimit P Λ).reindex_id]
  rw [hrhs_iff, constColimFiberMk_le_iff, constColimFiberMk_le_iff]
  refine exists_congr fun l₃ ↦ exists_congr fun h₁ ↦ exists_congr fun h₂ ↦ ?_
  rw [← P.existsQuant_reindex_map_id, P.existsQuant_le_iff,
    ← reindex_iso_le_iff' (prod.associator (listProd P l₃.entries) A B).symm]
  simp only [Iso.symm_hom, ← P.reindex_comp]
  have hlhs_map :
      (prod.associator (listProd P l₃.entries) A B).inv ≫
          prod.map (prod.map (listProdProj P h₁) (𝟙 A)) (𝟙 B) ≫
          (prod.associator (listProd P l.entries) A B).hom =
        prod.map (listProdProj P h₁) (𝟙 (A ⨯ B)) := by
    apply prod.hom_ext
    · simp
    · apply prod.hom_ext <;> simp
  have hrhs_map :
      (prod.associator (listProd P l₃.entries) A B).inv ≫
          prod.fst ≫ prod.map (listProdProj P h₂) (𝟙 A) =
        prod.map (listProdProj P h₂) (𝟙 (A ⨯ B)) ≫ prod.lift prod.fst (prod.snd ≫ prod.fst) := by
    apply prod.hom_ext <;> simp
  rw [hlhs_map, hrhs_map]

/-- Explicit formula for existential quantification over `constColimObj P Λ B` into
`constColimObj P Λ (⊤_ P.C)`. -/
theorem constColimit_existsQuant_terminalObj_snd [P.IsExistential] (l : ConstList P Λ) (B : P.C)
    (φ : P.fiber (listProd P l.entries ⨯ B)) :
    (constColimit P Λ).existsQuant (constColimObj P Λ (⊤_ P.C)) (constColimObj P Λ B)
        ((constColimit P Λ).reindex prod.snd (constColimFiberMk P Λ l φ)) =
      constColimFiberMk P Λ l
        (P.reindex (prod.fst : listProd P l.entries ⨯ ⊤_ P.C ⟶ listProd P l.entries)
          (P.existsQuant (listProd P l.entries) B φ)) := by
  let φ' : P.fiber (listProd P l.entries ⨯ ((⊤_ P.C) ⨯ B)) :=
    P.reindex (prod.lift prod.fst (prod.snd ≫ prod.snd)) φ
  have hre :
      (constColimit P Λ).reindex (constColimProdIso P Λ (⊤_ P.C) B).hom
          (constColimFiberMk P Λ l φ') =
        (constColimit P Λ).reindex prod.snd (constColimFiberMk P Λ l φ) := by
    have hinv :
        (constColimit P Λ).reindex (constColimProdIso P Λ (⊤_ P.C) B).inv
            ((constColimit P Λ).reindex prod.snd (constColimFiberMk P Λ l φ)) =
          constColimFiberMk P Λ l φ' := by
      rw [← (constColimit P Λ).reindex_comp, constColimProdIso_inv_snd,
        constColimitHom_base_map_eq P Λ l, constColimit_reindex_constColimFiberMk_same]
    rw [← hinv, ← (constColimit P Λ).reindex_comp, Iso.hom_inv_id, (constColimit P Λ).reindex_id]
  rw [← hre, constColimit_existsQuant_eq]
  congr 1
  dsimp only [φ']
  rw [← P.reindex_comp]
  have hm :
      (prod.associator (listProd P l.entries) (⊤_ P.C) B).hom ≫
          prod.lift prod.fst (prod.snd ≫ prod.snd) =
        prod.map (prod.fst : listProd P l.entries ⨯ ⊤_ P.C ⟶ listProd P l.entries) (𝟙 B) := by
    apply prod.hom_ext <;> simp
  rw [hm, P.existsQuant_reindex_map_id]

/-- Explicit formula for existential quantification over `constColimObj P Λ B` into the terminal
object `⊤_ (constColimit P Λ).C`. -/
theorem constColimit_existsQuant_terminal_snd [P.IsExistential] (l : ConstList P Λ) (B : P.C)
    (φ : P.fiber (listProd P l.entries ⨯ B)) :
    (constColimit P Λ).existsQuant (⊤_ (constColimit P Λ).C) (constColimObj P Λ B)
        ((constColimit P Λ).reindex prod.snd (constColimFiberMk P Λ l φ)) =
      (constColimit P Λ).reindex (constColimTerminalIso P Λ).hom
        (constColimFiberMk P Λ l
          (P.reindex (prod.fst : listProd P l.entries ⨯ ⊤_ P.C ⟶ listProd P l.entries)
            (P.existsQuant (listProd P l.entries) B φ))) := by
  rw [← constColimit_existsQuant_terminalObj_snd P Λ l B φ,
    ← (constColimit P Λ).existsQuant_reindex_map_id, ← (constColimit P Λ).reindex_comp,
    prod.map_snd, Category.comp_id]

/-- Explicit Henkin implication formula in `(constColimit P Λ).fiber (⊤_ (constColimit P Λ).C)`
for a fresh constant `(B, d) ∉ l.entries`. -/
theorem constColimit_comp_impl_eq [P.IsImplicative] [P.IsExistential] (l : ConstList P Λ)
    (B : P.C) (d : Λ) (hd : (B, d) ∉ l.entries) (φ : P.fiber (listProd P l.entries ⨯ B)) :
    (constColimit P Λ).reindex (constColimTerminalIso P Λ).hom
        (constColimFiberMk P Λ (ConstList.cons (B, d) l hd)
          (P.reindex
            (prod.fst : (listProd P l.entries ⨯ B) ⨯ ⊤_ P.C ⟶ listProd P l.entries ⨯ B)
            (P.imp (listProd P l.entries ⨯ B)
              (P.reindex prod.fst (P.existsQuant (listProd P l.entries) B φ)) φ))) =
      (constColimit P Λ).imp (⊤_ (constColimit P Λ).C)
        ((constColimit P Λ).existsQuant (⊤_ (constColimit P Λ).C) (constColimObj P Λ B)
          ((constColimit P Λ).reindex prod.snd (constColimFiberMk P Λ l φ)))
        ((constColimit P Λ).reindex (constColimitConst P Λ B d) (constColimFiberMk P Λ l φ)) := by
  rw [constColimit_existsQuant_terminal_snd P Λ l B φ,
    constColimFiberMk_cons_fst P Λ hd (P.existsQuant (listProd P l.entries) B φ),
    constColimit_reindex_constColimitConst P Λ hd φ,
    ← (constColimit P Λ).reindex_imp]
  let lStar := ConstList.cons (B, d) l hd
  let α : P.fiber (listProd P lStar.entries ⨯ ⊤_ P.C) :=
    P.reindex (prod.fst : (listProd P l.entries ⨯ B) ⨯ ⊤_ P.C ⟶ listProd P l.entries ⨯ B)
      (P.reindex prod.fst (P.existsQuant (listProd P l.entries) B φ))
  let β : P.fiber (listProd P lStar.entries ⨯ ⊤_ P.C) :=
    P.reindex (prod.fst : (listProd P l.entries ⨯ B) ⨯ ⊤_ P.C ⟶ listProd P l.entries ⨯ B) φ
  have himp : (constColimit P Λ).imp (constColimObj P Λ (⊤_ P.C))
      (constColimFiberMk P Λ lStar α) (constColimFiberMk P Λ lStar β) =
      constColimFiberMk P Λ lStar (P.imp (listProd P lStar.entries ⨯ ⊤_ P.C) α β) :=
    constColimit_himp_eq P Λ lStar α β
  have hre : P.reindex
      (prod.fst : (listProd P l.entries ⨯ B) ⨯ ⊤_ P.C ⟶ listProd P l.entries ⨯ B)
      (P.imp (listProd P l.entries ⨯ B)
        (P.reindex prod.fst (P.existsQuant (listProd P l.entries) B φ)) φ) =
      P.imp (listProd P lStar.entries ⨯ ⊤_ P.C) α β :=
    P.reindex_imp (prod.fst : (listProd P l.entries ⨯ B) ⨯ ⊤_ P.C ⟶ listProd P l.entries ⨯ B) _ _
  exact congrArg ((constColimit P Λ).reindex (constColimTerminalIso P Λ).hom)
    ((congrArg (constColimFiberMk P Λ lStar) hre).trans himp.symm)

end ExplicitQuantifiers

/-! ### Non-trivial fibers and base-case consistency of `constColimit P Λ` (Section 3.4) -/

section Consistency

variable (P : Doctrine.{u, v, w}) (Λ : Type uL)

/-- If every fiber of a bounded doctrine `P` has `boundedTop A ≠ bot A`, then `constColimit P Λ`
is consistent (`¬ (boundedTop ⊤ ≤ bot ⊤)` in the terminal fiber). -/
theorem constColimit_not_boundedTop_le_bot_of_ne [P.IsBounded]
    (hnt : ∀ A : P.C, P.boundedTop A ≠ P.bot A) :
    ¬ ((constColimit P Λ).boundedTop (⊤_ (constColimit P Λ).C) ≤
        (constColimit P Λ).bot (⊤_ (constColimit P Λ).C)) := by
  intro hle
  have hle' := (constColimit P Λ).reindex_mono (constColimTerminalIso P Λ).inv hle
  rw [(constColimit P Λ).reindex_boundedTop, (constColimit P Λ).reindex_bot,
    constColimit_boundedTop_eq P Λ ConstList.nil (⊤_ P.C),
    constColimit_bot_eq P Λ ConstList.nil (⊤_ P.C), constColimFiberMk_le_iff] at hle'
  rcases hle' with ⟨l₃, h₁, h₂, hP⟩
  rw [P.reindex_boundedTop, P.reindex_bot] at hP
  exact hnt (listProd P l₃.entries ⨯ ⊤_ P.C) (le_antisymm hP (P.le_boundedTop _))

/-- If every fiber of a bounded doctrine `P` is nontrivial, then `constColimit P Λ` is consistent
(base case `q = 0` of the construction). -/
theorem constColimit_not_boundedTop_le_bot [P.IsBounded]
    (hnt : ∀ A : P.C, Nontrivial (P.fiber A)) :
    ¬ ((constColimit P Λ).boundedTop (⊤_ (constColimit P Λ).C) ≤
        (constColimit P Λ).bot (⊤_ (constColimit P Λ).C)) := by
  apply constColimit_not_boundedTop_le_bot_of_ne P Λ
  intro A heq
  obtain ⟨a, b, hab⟩ := hnt A
  apply hab
  have ha : a ≤ P.bot A := heq ▸ P.le_boundedTop a
  have hb : b ≤ P.bot A := heq ▸ P.le_boundedTop b
  exact (le_antisymm ha (P.bot_le a)).trans (le_antisymm hb (P.bot_le b)).symm

/-- Primary + bottom form of `constColimit_not_boundedTop_le_bot`: if every fiber of `P` is
nontrivial, then `¬ ((constColimit P Λ).top ⊤ ≤ (constColimit P Λ).bot ⊤)`. -/
theorem constColimit_not_top_le_bot [P.IsPrimary] [P.HasBot]
    (hnt : ∀ A : P.C, Nontrivial (P.fiber A)) :
    ¬ ((constColimit P Λ).top (⊤_ (constColimit P Λ).C) ≤
        (constColimit P Λ).bot (⊤_ (constColimit P Λ).C)) := by
  have hB : P.IsBounded := inferInstance
  have hlt := constColimit_not_boundedTop_le_bot P Λ hnt
  rwa [(constColimit P Λ).boundedTop_eq_top] at hlt

/-- Every fiber of `constColimit P Λ` is nontrivial whenever every fiber of the bounded doctrine
`P` is nontrivial. -/
theorem constColimit_nontrivial_fiber [P.IsBounded]
    (hnt : ∀ A : P.C, Nontrivial (P.fiber A)) (X : (constColimit P Λ).C) :
    Nontrivial ((constColimit P Λ).fiber X) := by
  obtain ⟨A, rfl⟩ := constColimObj_surjective P Λ X
  refine ⟨(constColimit P Λ).boundedTop (constColimObj P Λ A),
    (constColimit P Λ).bot (constColimObj P Λ A), ?_⟩
  intro heq
  have hle : (constColimit P Λ).boundedTop (constColimObj P Λ A) ≤
      (constColimit P Λ).bot (constColimObj P Λ A) := le_of_eq heq
  rw [constColimit_boundedTop_eq P Λ ConstList.nil A,
    constColimit_bot_eq P Λ ConstList.nil A, constColimFiberMk_le_iff] at hle
  rcases hle with ⟨l₃, h₁, h₂, hP⟩
  rw [P.reindex_boundedTop, P.reindex_bot] at hP
  obtain ⟨a, b, hab⟩ := hnt (listProd P l₃.entries ⨯ A)
  apply hab
  exact (le_antisymm ((P.le_boundedTop a).trans hP) (P.bot_le a)).trans
    (le_antisymm ((P.le_boundedTop b).trans hP) (P.bot_le b)).symm

/-- The terminal fiber of `constColimit P Λ` is nontrivial whenever every fiber of the bounded
doctrine `P` is nontrivial. -/
theorem constColimit_nontrivial_terminal [P.IsBounded]
    (hnt : ∀ A : P.C, Nontrivial (P.fiber A)) :
    Nontrivial ((constColimit P Λ).fiber (⊤_ (constColimit P Λ).C)) :=
  constColimit_nontrivial_fiber P Λ hnt (⊤_ (constColimit P Λ).C)

end Consistency

end Papers.arxiv_2310_08374
