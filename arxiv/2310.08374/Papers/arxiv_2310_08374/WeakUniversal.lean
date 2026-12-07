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

public import Papers.arxiv_2310_08374.AxiomColimit
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Weak Universal Property of `richCompletion P` (Theorem 3.12 and Proposition 3.13)

This module formalizes Section 3.3, Theorem `thm:weak_univ_prop` (weak universal property of
`richCompletion P`) and Proposition 3.13 (equivalence of coslice categories induced by
precomposition with `richCompletionHom P`) of Francesca Guffanti, "Rich doctrines and Henkin's
Theorem" (`arXiv:2310.08374v2`).

In Part 1, given an implicational existential doctrine morphism `H : P → R` into a rich
implicational existential doctrine `R`, we define the family of witnessing constants
`richWeakConsts P R hR H : (Y : P.C) → RichIdx P → (⊤_ R.C ⟶ H.base.obj Y)` by well-founded
recursion directly on the ordinal index `λ : RichIdx P`. At each `λ`, for each `Y : P.C`, if
`λ = witnessIdx P Y j` for the unique `j : RichIdx P`, then every constant index in
`repList P Y j` is strictly below `λ`, so the previously chosen constants determine a tuple
`σ : ⊤_ R.C ⟶ H.base.obj (listProd P (repList P Y j).entries)` and richness of `R` supplies a
witness `d : ⊤_ R.C ⟶ H.base.obj Y` validating `henkinAxiom P Y j`. The induced universal morphism
`richWeakExtend P R hR H hH_imp hH_ex : richCompletion P → R` factors `H` through
`richCompletionHom P` and preserves all additional logical structures preserved by `H`.

In Part 2, we define the category `ImpExHom P R` of implicational existential doctrine morphisms
`P → R` and doctrine 2-cells, and show that for any `G : ImpExHom (richCompletion P) R` factoring
`H : ImpExHom P R` through `richCompletionHom P`, precomposition with `richCompletionHom P`
induces an equivalence of coslice categories `Under G ≌ Under H` (Proposition 3.13; the richness
hypothesis on `R` in the paper guarantees that such a factorization `G` exists by Theorem
`thm:weak_univ_prop`).

## Main declarations

- `constColimitExtend_app_henkinAxiom`, `top_le_constColimitExtend_henkinAxiom_iff`: evaluation
  and validity criterion for Henkin axioms under `constColimitExtend`.
- `richWeakConsts`, `richWeakExtend`, `richCompletionHom_comp_richWeakExtend`: recursive witness
  assignment and weak universal extension `richCompletion P → R`.
- `richWeakExtend_isPrimary`, `richWeakExtend_isImplicative`, `richWeakExtend_isExistential`,
  `richWeakExtend_hasBot`, `richWeakExtend_isBounded`, `richWeakExtend_hasFiniteJoins`,
  `richWeakExtend_isHeyting`, `richWeakExtend_isBoolean`, `richWeakExtend_isElementary`,
  `richWeakExtend_isUniversal`: preservation of all logical structures by `richWeakExtend`.
- `richCompletion_weak_universal`, `richCompletion_weak_universal_bounded`,
  `richCompletion_weak_universal_universal`, `richCompletion_weak_universal_elementary`,
  `richCompletion_weak_universal_heyting`, `richCompletion_weak_universal_boolean`: packaged
  existential forms of Theorem `thm:weak_univ_prop`.
- `ImpExHom`, `ImpExHom.instCategory`, `ImpExHom.comp`, `richCompletionImpExHom`: category of
  implicational existential doctrine morphisms and 2-cells.
- `richConstOfHom`, `axiomColimitHom_comp_eq_constColimitExtend`, `richHom_eq_axiomColimitDesc`:
  canonical extraction of constants from any morphism `richCompletion P → R` and reconstruction.
- `richPrecompBaseFunctor`, `richPrecompFunctor`, `richPrecompFunctor_faithful`,
  `richPrecompFunctor_essSurj`, `richPrecompFunctor_full`, `richPrecompFunctor_isEquivalence`,
  `richCosliceEquiv`: coslice equivalence `Under G ≌ Under H` (Proposition 3.13).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u' v' w' u'' v'' w''

/-! ### Private helpers -/

section PrivateHelpers

private lemma evalConstList_congr {P : Doctrine.{u, v, w}} {Λ : Type*}
    {D : Type u'} [Category.{v'} D] [HasFiniteProducts D]
    (H : P.C ⥤ D) [PreservesFiniteProducts H]
    {c₁ c₂ : ∀ p : P.C × Λ, ⊤_ D ⟶ H.obj p.1}
    {l : List (P.C × Λ)} (h : ∀ p ∈ l, c₁ p = c₂ p) :
    evalConstList P H c₁ l = evalConstList P H c₂ l := by
  induction l with
  | nil =>
    rw [evalConstList_nil, evalConstList_nil]
  | cons q l ih =>
    simp only [evalConstList_cons]
    rw [h q List.mem_cons_self, ih (fun p hp ↦ h p (List.mem_cons_of_mem q hp))]

private lemma reindex_iso_le_iff_wu {D : Doctrine.{u, v, w}} {X Y : D.C} (e : X ≅ Y)
    (α β : D.fiber Y) :
    D.reindex e.hom α ≤ D.reindex e.hom β ↔ α ≤ β := by
  constructor
  · intro h
    have h' := D.reindex_mono e.inv h
    simpa using h'
  · exact fun h ↦ D.reindex_mono e.hom h

private lemma doctrineHom_eq_base_map {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    {φ ψ : Doctrine.Hom P R} (h : φ = ψ) {A B : P.C} (f : A ⟶ B) :
    φ.base.map f =
      eqToHom (congrArg (fun ξ ↦ ξ.base.obj A) h) ≫ ψ.base.map f ≫
        eqToHom (congrArg (fun ξ ↦ ξ.base.obj B) h.symm) := by
  subst h
  simp

private lemma doctrineHom_eq_app {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    {φ ψ : Doctrine.Hom P R} (h : φ = ψ) (A : P.C) (α : P.fiber A) :
    φ.app A α = R.reindex (eqToHom (congrArg (fun ξ ↦ ξ.base.obj A) h)) (ψ.app A α) := by
  subst h
  simp

end PrivateHelpers

/-! ### 1. Evaluation of Henkin axioms under `constColimitExtend` -/

section HenkinAxiomEvaluation

variable (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential]

/-- Evaluation of `constColimitExtend P (RichIdx P) R H c` on a closed Henkin axiom
`henkinAxiom P B j` equals reindexing the base Henkin implication along
`terminalComparison _ ≫ listConstTuple ...` on
`ConstList.cons (B, witnessIdx P B j) (repList P B j) _`.
-/
theorem constColimitExtend_app_henkinAxiom (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
    (c : (X : P.C) → RichIdx P → (⊤_ R.C ⟶ H.base.obj X)) (B : P.C) (j : RichIdx P) :
    (constColimitExtend P (RichIdx P) R H c).app (⊤_ (constColimit P (RichIdx P)).C)
        (henkinAxiom P B j) =
      R.reindex
        (terminalComparison (constColimitExtend P (RichIdx P) R H c).base ≫
          listConstTuple P (RichIdx P) R H c
            (ConstList.cons (B, witnessIdx P B j) (repList P B j) (witnessIdx_not_mem P B j)))
        (H.app (listProd P (repList P B j).entries ⨯ B)
          (P.imp (listProd P (repList P B j).entries ⨯ B)
            (P.reindex prod.fst
              (P.existsQuant (listProd P (repList P B j).entries) B (repFormula P B j)))
            (repFormula P B j))) := by
  let s := constColimitExtend P (RichIdx P) R H c
  let lStar := ConstList.cons (B, witnessIdx P B j) (repList P B j) (witnessIdx_not_mem P B j)
  let ψ : P.fiber (listProd P lStar.entries) :=
    P.imp (listProd P (repList P B j).entries ⨯ B)
      (P.reindex prod.fst
        (P.existsQuant (listProd P (repList P B j).entries) B (repFormula P B j)))
      (repFormula P B j)
  let ψ' : P.fiber (listProd P lStar.entries ⨯ ⊤_ P.C) :=
    P.reindex (prod.fst : listProd P lStar.entries ⨯ ⊤_ P.C ⟶ listProd P lStar.entries) ψ
  have hax :
      henkinAxiom P B j =
        (constColimit P (RichIdx P)).reindex (constColimTerminalIso P (RichIdx P)).hom
          (constColimFiberMk P (RichIdx P) lStar ψ') := by
    rw [henkinAxiom_eq_imp, ← constColimFiberMk_rep, ← constColimit_comp_impl_eq]
    rfl
  rw [hax, s.app_reindex, constColimitExtend_fiberMk]
  dsimp only [ψ']
  rw [H.app_reindex, ← R.reindex_comp, ← R.reindex_comp]
  congr 1
  rw [Category.assoc, Category.assoc, addConstSubst_comp_map_fst]
  have hterm :
      s.base.map (constColimTerminalIso P (RichIdx P)).hom ≫
          eqToHom (constColimitExtend_base_obj P (RichIdx P) R H c (⊤_ P.C)) ≫
          terminal.from (H.base.obj (⊤_ P.C)) =
        terminalComparison s.base :=
    terminal.hom_ext _ _
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ (eqToHom _), hterm]

/-- Validity of `henkinAxiom P B j` under `constColimitExtend P (RichIdx P) R H c` is equivalent
to validity of the base Henkin implication at `listConstTuple` on `repList P B j` extended by
`(B, witnessIdx P B j)`. -/
theorem top_le_constColimitExtend_henkinAxiom_iff (R : Doctrine.{u', v', w'}) [R.IsPrimary]
    (H : Doctrine.Hom P R) (c : (X : P.C) → RichIdx P → (⊤_ R.C ⟶ H.base.obj X))
    (B : P.C) (j : RichIdx P) :
    R.top ((constColimitExtend P (RichIdx P) R H c).base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
        (constColimitExtend P (RichIdx P) R H c).app (⊤_ (constColimit P (RichIdx P)).C)
          (henkinAxiom P B j) ↔
      R.top (⊤_ R.C) ≤
        R.reindex
          (listConstTuple P (RichIdx P) R H c
            (ConstList.cons (B, witnessIdx P B j) (repList P B j) (witnessIdx_not_mem P B j)))
          (H.app (listProd P (repList P B j).entries ⨯ B)
            (P.imp (listProd P (repList P B j).entries ⨯ B)
              (P.reindex prod.fst
                (P.existsQuant (listProd P (repList P B j).entries) B (repFormula P B j)))
              (repFormula P B j))) := by
  let s := constColimitExtend P (RichIdx P) R H c
  let t : s.base.obj (⊤_ (constColimit P (RichIdx P)).C) ⟶ ⊤_ R.C := terminalComparison s.base
  let g : ⊤_ R.C ⟶ H.base.obj (listProd P (repList P B j).entries ⨯ B) :=
    listConstTuple P (RichIdx P) R H c
      (ConstList.cons (B, witnessIdx P B j) (repList P B j) (witnessIdx_not_mem P B j))
  have _ : IsIso t := inferInstanceAs (IsIso (terminalComparison s.base))
  rw [constColimitExtend_app_henkinAxiom]
  change R.top (s.base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤ R.reindex (t ≫ g) _ ↔
    R.top (⊤_ R.C) ≤ R.reindex g _
  rw [R.reindex_comp, ← R.reindex_top t, ← asIso_hom t, reindex_iso_le_iff_wu (asIso t)]

end HenkinAxiomEvaluation

/-! ### 2. Weak universal property of `richCompletion P` (Theorem `thm:weak_univ_prop`) -/

section WeakUniversalProperty

variable (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential]

private def richWeakConstsStep (R : Doctrine.{u', v', w'}) [R.IsExistential] (hR : IsRich R)
    (H : Doctrine.Hom P R) (lam : RichIdx P)
    (rec : ∀ mu : RichIdx P, mu < lam → (Y : P.C) → (⊤_ R.C ⟶ H.base.obj Y))
    (Y : P.C) : ⊤_ R.C ⟶ H.base.obj Y := by
  classical
  exact if h : ∃ j : RichIdx P, witnessIdx P Y j = lam then
    let j := Classical.choose h
    let cPrev : ∀ p : P.C × RichIdx P, ⊤_ R.C ⟶ H.base.obj p.1 := fun p ↦
      if hp : p.2 < lam then rec p.2 hp p.1 else (hR.nonempty_hom_terminal (H.base.obj p.1)).some
    let σ : ⊤_ R.C ⟶ H.base.obj (listProd P (repList P Y j).entries) :=
      evalConstList P H.base cPrev (repList P Y j).entries
    let β : R.fiber (H.base.obj (listProd P (repList P Y j).entries) ⨯ H.base.obj Y) :=
      R.reindex (inv (prodComparison H.base (listProd P (repList P Y j).entries) Y))
        (H.app (listProd P (repList P Y j).entries ⨯ Y) (repFormula P Y j))
    let α : R.fiber ((⊤_ R.C) ⨯ H.base.obj Y) :=
      R.reindex (prod.map σ (𝟙 (H.base.obj Y))) β
    Classical.choose ((isRich_iff_terminal_prod R).mp hR (H.base.obj Y) α)
  else
    (hR.nonempty_hom_terminal (H.base.obj Y)).some

private def richWeakConstsAux (R : Doctrine.{u', v', w'}) [R.IsExistential] (hR : IsRich R)
    (H : Doctrine.Hom P R) : RichIdx P → (Y : P.C) → (⊤_ R.C ⟶ H.base.obj Y) :=
  WellFounded.fix (wellFounded_lt (α := RichIdx P)) (richWeakConstsStep P R hR H)

/-- Recursive constant assignment `(Y, k) ↦ c_{(Y, k)} : ⊤_ R.C ⟶ H.base.obj Y` constructed by
well-founded recursion on `k : RichIdx P` using the richness of `R`. -/
def richWeakConsts (R : Doctrine.{u', v', w'}) [R.IsExistential] (hR : IsRich R)
    (H : Doctrine.Hom P R) (Y : P.C) (k : RichIdx P) : ⊤_ R.C ⟶ H.base.obj Y :=
  richWeakConstsAux P R hR H k Y

omit [P.IsImplicative] in
private lemma richWeakConsts_witness_ineq (R : Doctrine.{u', v', w'}) [R.IsExistential]
    (hR : IsRich R) (H : Doctrine.Hom P R) (B : P.C) (j : RichIdx P) :
    let c := richWeakConsts P R hR H
    let σ : ⊤_ R.C ⟶ H.base.obj (listProd P (repList P B j).entries) :=
      listConstTuple P (RichIdx P) R H c (repList P B j)
    let β : R.fiber (H.base.obj (listProd P (repList P B j).entries) ⨯ H.base.obj B) :=
      R.reindex (inv (prodComparison H.base (listProd P (repList P B j).entries) B))
        (H.app (listProd P (repList P B j).entries ⨯ B) (repFormula P B j))
    R.existsQuant (⊤_ R.C) (H.base.obj B) (R.reindex (prod.map σ (𝟙 (H.base.obj B))) β) ≤
      R.reindex (prod.lift (𝟙 (⊤_ R.C)) (c B (witnessIdx P B j)))
        (R.reindex (prod.map σ (𝟙 (H.base.obj B))) β) := by
  classical
  dsimp only
  let lam : RichIdx P := witnessIdx P B j
  let recFn : ∀ mu : RichIdx P, mu < lam → (Y : P.C) → (⊤_ R.C ⟶ H.base.obj Y) :=
    fun mu _ Y ↦ richWeakConsts P R hR H Y mu
  have hfix : richWeakConsts P R hR H B lam = richWeakConstsStep P R hR H lam recFn B :=
    congrFun (WellFounded.fix_eq (wellFounded_lt (α := RichIdx P))
      (richWeakConstsStep P R hR H) lam) B
  have hex : ∃ j' : RichIdx P, witnessIdx P B j' = lam := ⟨j, rfl⟩
  have hchoose_eq : Classical.choose hex = j := witnessIdx_injective P B (Classical.choose_spec hex)
  let cPrev : ∀ p : P.C × RichIdx P, ⊤_ R.C ⟶ H.base.obj p.1 := fun p ↦
    if hp : p.2 < lam then recFn p.2 hp p.1 else (hR.nonempty_hom_terminal (H.base.obj p.1)).some
  have hσ_eq : evalConstList P H.base cPrev (repList P B j).entries =
      listConstTuple P (RichIdx P) R H (richWeakConsts P R hR H) (repList P B j) := by
    rw [listConstTuple_def]
    apply evalConstList_congr
    intro p hp
    have hlt : p.2 < lam := lt_witnessIdx_of_mem P le_rfl hp
    simp only [cPrev, recFn, hlt, ↓reduceDIte]
  have hstep :
      richWeakConstsStep P R hR H lam recFn B =
        Classical.choose ((isRich_iff_terminal_prod R).mp hR (H.base.obj B)
          (R.reindex
            (prod.map (evalConstList P H.base cPrev (repList P B (Classical.choose hex)).entries)
              (𝟙 (H.base.obj B)))
            (R.reindex
              (inv (prodComparison H.base
                (listProd P (repList P B (Classical.choose hex)).entries) B))
              (H.app (listProd P (repList P B (Classical.choose hex)).entries ⨯ B)
                (repFormula P B (Classical.choose hex)))))) := by
    dsimp only [richWeakConstsStep]
    simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec ((isRich_iff_terminal_prod R).mp hR (H.base.obj B)
    (R.reindex
      (prod.map (evalConstList P H.base cPrev (repList P B (Classical.choose hex)).entries)
        (𝟙 (H.base.obj B)))
      (R.reindex
        (inv (prodComparison H.base
          (listProd P (repList P B (Classical.choose hex)).entries) B))
        (H.app (listProd P (repList P B (Classical.choose hex)).entries ⨯ B)
          (repFormula P B (Classical.choose hex))))))
  rw [← hstep, ← hfix] at hspec
  generalize Classical.choose hex = j' at hchoose_eq hspec
  subst hchoose_eq
  rwa [hσ_eq] at hspec

/-- Every Henkin axiom `henkinAxiom P B j` is validated by
`constColimitExtend P (RichIdx P) R H (richWeakConsts P R hR H)`. -/
theorem richWeakConsts_henkinAxiom (R : Doctrine.{u', v', w'}) [R.IsImplicative]
    [R.IsExistential] (hR : IsRich R) (H : Doctrine.Hom P R) (hH_imp : H.IsImplicative)
    (hH_ex : H.IsExistential) (B : P.C) (j : RichIdx P) :
    R.top
        ((constColimitExtend P (RichIdx P) R H (richWeakConsts P R hR H)).base.obj
          (⊤_ (constColimit P (RichIdx P)).C)) ≤
      (constColimitExtend P (RichIdx P) R H (richWeakConsts P R hR H)).app
        (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j) := by
  rw [top_le_constColimitExtend_henkinAxiom_iff]
  let c := richWeakConsts P R hR H
  let l := repList P B j
  let lStar := ConstList.cons (B, witnessIdx P B j) l (witnessIdx_not_mem P B j)
  let σ : ⊤_ R.C ⟶ H.base.obj (listProd P l.entries) :=
    listConstTuple P (RichIdx P) R H c l
  let σStar : ⊤_ R.C ⟶ H.base.obj (listProd P l.entries ⨯ B) :=
    listConstTuple P (RichIdx P) R H c lStar
  let β : R.fiber (H.base.obj (listProd P l.entries) ⨯ H.base.obj B) :=
    R.reindex (inv (prodComparison H.base (listProd P l.entries) B))
      (H.app (listProd P l.entries ⨯ B) (repFormula P B j))
  have hσStar_def :
      σStar = prod.lift σ (c B (witnessIdx P B j)) ≫
        inv (prodComparison H.base (listProd P l.entries) B) := by
    dsimp only [σStar, σ, lStar]
    rw [listConstTuple_def, listConstTuple_def]
    exact evalConstList_cons P H.base (fun p ↦ c p.1 p.2) (B, witnessIdx P B j) l.entries
  have hσStar_fst :
      σStar ≫ H.base.map (prod.fst : listProd P l.entries ⨯ B ⟶ listProd P l.entries) = σ := by
    rw [hσStar_def, Category.assoc, inv_prodComparison_map_fst, prod.lift_fst]
  change R.top (⊤_ R.C) ≤
    R.reindex σStar
      (H.app (listProd P l.entries ⨯ B)
        (P.imp (listProd P l.entries ⨯ B)
          (P.reindex prod.fst (P.existsQuant (listProd P l.entries) B (repFormula P B j)))
          (repFormula P B j)))
  rw [hH_imp.map_imp, H.app_reindex, R.reindex_imp, ← R.reindex_comp]
  rw [hσStar_fst, hH_ex.map_exists, R.top_le_imp_iff]
  have hbc :
      R.reindex σ (R.existsQuant (H.base.obj (listProd P l.entries)) (H.base.obj B) β) =
        R.existsQuant (⊤_ R.C) (H.base.obj B) (R.reindex (prod.map σ (𝟙 (H.base.obj B))) β) :=
    (R.existsQuant_reindex_map_id (H.base.obj B) σ β).symm
  have hrhs :
      R.reindex (prod.lift (𝟙 (⊤_ R.C)) (c B (witnessIdx P B j)))
          (R.reindex (prod.map σ (𝟙 (H.base.obj B))) β) =
        R.reindex σStar (H.app (listProd P l.entries ⨯ B) (repFormula P B j)) := by
    dsimp only [β]
    rw [← R.reindex_comp, ← R.reindex_comp, hσStar_def]
    have hmor :
        prod.lift (𝟙 (⊤_ R.C)) (c B (witnessIdx P B j)) ≫ prod.map σ (𝟙 (H.base.obj B)) =
          prod.lift σ (c B (witnessIdx P B j)) := by
      apply prod.hom_ext <;> simp
    rw [hmor]
  rw [hbc, ← hrhs]
  exact richWeakConsts_witness_ineq P R hR H B j

/-- Weak universal extension `G : richCompletion P → R` of an implicational existential morphism
`H : P → R` into a rich implicational existential doctrine `R`. -/
def richWeakExtend (R : Doctrine.{u', v', w'}) [R.IsImplicative] [R.IsExistential]
    (hR : IsRich R) (H : Doctrine.Hom P R) (hH_imp : H.IsImplicative)
    (hH_ex : H.IsExistential) : Doctrine.Hom (richCompletion P) R :=
  axiomColimitDesc P
    (constColimitExtend P (RichIdx P) R H (richWeakConsts P R hR H))
    (constColimitExtend_isPrimary P (RichIdx P) R H (richWeakConsts P R hR H) hH_imp.toIsPrimary)
    (richWeakConsts_henkinAxiom P R hR H hH_imp hH_ex)

/-- Factorization of `richWeakExtend` through `axiomColimitHom P`. -/
@[simp] theorem axiomColimitHom_comp_richWeakExtend (R : Doctrine.{u', v', w'}) [R.IsImplicative]
    [R.IsExistential] (hR : IsRich R) (H : Doctrine.Hom P R) (hH_imp : H.IsImplicative)
    (hH_ex : H.IsExistential) :
    (axiomColimitHom P).comp (richWeakExtend P R hR H hH_imp hH_ex) =
      constColimitExtend P (RichIdx P) R H (richWeakConsts P R hR H) :=
  axiomColimitHom_comp_desc P _ _ _

/-- Factorization identity `(richCompletionHom P).comp (richWeakExtend ...) = H`. -/
@[simp] theorem richCompletionHom_comp_richWeakExtend (R : Doctrine.{u', v', w'}) [R.IsImplicative]
    [R.IsExistential] (hR : IsRich R) (H : Doctrine.Hom P R) (hH_imp : H.IsImplicative)
    (hH_ex : H.IsExistential) :
    (richCompletionHom P).comp (richWeakExtend P R hR H hH_imp hH_ex) = H := by
  rw [richCompletionHom_def, Doctrine.Hom.comp_assoc, axiomColimitHom_comp_richWeakExtend,
    constColimitHom_comp_extend]

/-- `richWeakExtend` is primary. -/
theorem richWeakExtend_isPrimary (R : Doctrine.{u', v', w'}) [R.IsImplicative] [R.IsExistential]
    (hR : IsRich R) (H : Doctrine.Hom P R) (hH_imp : H.IsImplicative)
    (hH_ex : H.IsExistential) :
    (richWeakExtend P R hR H hH_imp hH_ex).IsPrimary :=
  axiomColimitDesc_isPrimary P _ _ _

/-- `richWeakExtend` is implicational. -/
theorem richWeakExtend_isImplicative (R : Doctrine.{u', v', w'}) [R.IsImplicative]
    [R.IsExistential] (hR : IsRich R) (H : Doctrine.Hom P R) (hH_imp : H.IsImplicative)
    (hH_ex : H.IsExistential) :
    (richWeakExtend P R hR H hH_imp hH_ex).IsImplicative :=
  axiomColimitDesc_isImplicative P _
    (constColimitExtend_isImplicative P (RichIdx P) R H (richWeakConsts P R hR H) hH_imp)
    (richWeakConsts_henkinAxiom P R hR H hH_imp hH_ex)

/-- `richWeakExtend` is existential. -/
theorem richWeakExtend_isExistential (R : Doctrine.{u', v', w'}) [R.IsImplicative]
    [R.IsExistential] (hR : IsRich R) (H : Doctrine.Hom P R) (hH_imp : H.IsImplicative)
    (hH_ex : H.IsExistential) :
    (richWeakExtend P R hR H hH_imp hH_ex).IsExistential :=
  axiomColimitDesc_isExistential P _
    (constColimitExtend_isExistential P (RichIdx P) R H (richWeakConsts P R hR H) hH_ex)
    (richWeakConsts_henkinAxiom P R hR H hH_imp hH_ex)

/-- `richWeakExtend` preserves bottom elements whenever `H` does. -/
theorem richWeakExtend_hasBot [P.HasBot] (R : Doctrine.{u', v', w'}) [R.IsImplicative]
    [R.IsExistential] [R.HasBot] (hR : IsRich R) (H : Doctrine.Hom P R)
    (hH_imp : H.IsImplicative) (hH_ex : H.IsExistential) (hH_bot : H.HasBot) :
    (richWeakExtend P R hR H hH_imp hH_ex).HasBot :=
  axiomColimitDesc_hasBot P _ _
    (constColimitExtend_hasBot P (RichIdx P) R H (richWeakConsts P R hR H) hH_bot) _

/-- `richWeakExtend` is bounded whenever `H` is bounded. -/
theorem richWeakExtend_isBounded [P.IsBounded] (R : Doctrine.{u', v', w'}) [R.IsImplicative]
    [R.IsExistential] [R.IsBounded] (hR : IsRich R) (H : Doctrine.Hom P R)
    (hH_imp : H.IsImplicative) (hH_ex : H.IsExistential) (hH_bd : H.IsBounded) :
    (richWeakExtend P R hR H hH_imp hH_ex).IsBounded :=
  axiomColimitDesc_isBounded P _ _
    (constColimitExtend_isBounded P (RichIdx P) R H (richWeakConsts P R hR H) hH_bd) _

/-- `richWeakExtend` preserves finite joins whenever `H` does. -/
theorem richWeakExtend_hasFiniteJoins [P.HasFiniteJoins] (R : Doctrine.{u', v', w'})
    [R.IsImplicative] [R.IsExistential] [R.HasFiniteJoins] (hR : IsRich R)
    (H : Doctrine.Hom P R) (hH_imp : H.IsImplicative) (hH_ex : H.IsExistential)
    (hH_j : H.HasFiniteJoins) :
    (richWeakExtend P R hR H hH_imp hH_ex).HasFiniteJoins :=
  axiomColimitDesc_hasFiniteJoins P _ _
    (constColimitExtend_hasFiniteJoins P (RichIdx P) R H (richWeakConsts P R hR H) hH_j) _

/-- `richWeakExtend` is elementary whenever `H` is elementary. -/
theorem richWeakExtend_isElementary [P.IsElementary] (R : Doctrine.{u', v', w'})
    [R.IsImplicative] [R.IsExistential] [R.IsElementary] (hR : IsRich R)
    (H : Doctrine.Hom P R) (hH_imp : H.IsImplicative) (hH_ex : H.IsExistential)
    (hH_el : H.IsElementary) :
    (richWeakExtend P R hR H hH_imp hH_ex).IsElementary :=
  axiomColimitDesc_isElementary P _
    (constColimitExtend_isElementary P (RichIdx P) R H (richWeakConsts P R hR H) hH_el)
    (richWeakConsts_henkinAxiom P R hR H hH_imp hH_ex)

/-- `richWeakExtend` is universal whenever `H` is universal. -/
theorem richWeakExtend_isUniversal [P.IsUniversal] (R : Doctrine.{u', v', w'})
    [R.IsImplicative] [R.IsExistential] [R.IsUniversal] (hR : IsRich R)
    (H : Doctrine.Hom P R) (hH_imp : H.IsImplicative) (hH_ex : H.IsExistential)
    (hH_u : H.IsUniversal) :
    (richWeakExtend P R hR H hH_imp hH_ex).IsUniversal :=
  axiomColimitDesc_isUniversal P _ _
    (constColimitExtend_isUniversal P (RichIdx P) R H (richWeakConsts P R hR H) hH_u) _

/-- Every implicational existential morphism `H : P → R` into a rich implicational existential
doctrine `R` factors through `richCompletionHom P` via an implicational existential morphism
`G : richCompletion P → R`. -/
theorem richCompletion_weak_universal (R : Doctrine.{u', v', w'}) [R.IsImplicative]
    [R.IsExistential] (hR : IsRich R) (H : Doctrine.Hom P R) (hH_imp : H.IsImplicative)
    (hH_ex : H.IsExistential) :
    ∃ G : Doctrine.Hom (richCompletion P) R,
      G.IsImplicative ∧ G.IsExistential ∧ (richCompletionHom P).comp G = H :=
  ⟨richWeakExtend P R hR H hH_imp hH_ex,
    richWeakExtend_isImplicative P R hR H hH_imp hH_ex,
    richWeakExtend_isExistential P R hR H hH_imp hH_ex,
    richCompletionHom_comp_richWeakExtend P R hR H hH_imp hH_ex⟩

/-- Bounded addendum of the corresponding result. -/
theorem richCompletion_weak_universal_bounded [P.IsBounded] (R : Doctrine.{u', v', w'})
    [R.IsImplicative] [R.IsExistential] [R.IsBounded] (hR : IsRich R) (H : Doctrine.Hom P R)
    (hH_imp : H.IsImplicative) (hH_ex : H.IsExistential) (hH_bd : H.IsBounded) :
    ∃ G : Doctrine.Hom (richCompletion P) R,
      G.IsImplicative ∧ G.IsExistential ∧ G.IsBounded ∧ (richCompletionHom P).comp G = H :=
  ⟨richWeakExtend P R hR H hH_imp hH_ex,
    richWeakExtend_isImplicative P R hR H hH_imp hH_ex,
    richWeakExtend_isExistential P R hR H hH_imp hH_ex,
    richWeakExtend_isBounded P R hR H hH_imp hH_ex hH_bd,
    richCompletionHom_comp_richWeakExtend P R hR H hH_imp hH_ex⟩

/-- Universal addendum of the corresponding result. -/
theorem richCompletion_weak_universal_universal [P.IsUniversal] (R : Doctrine.{u', v', w'})
    [R.IsImplicative] [R.IsExistential] [R.IsUniversal] (hR : IsRich R) (H : Doctrine.Hom P R)
    (hH_imp : H.IsImplicative) (hH_ex : H.IsExistential) (hH_u : H.IsUniversal) :
    ∃ G : Doctrine.Hom (richCompletion P) R,
      G.IsImplicative ∧ G.IsExistential ∧ G.IsUniversal ∧ (richCompletionHom P).comp G = H :=
  ⟨richWeakExtend P R hR H hH_imp hH_ex,
    richWeakExtend_isImplicative P R hR H hH_imp hH_ex,
    richWeakExtend_isExistential P R hR H hH_imp hH_ex,
    richWeakExtend_isUniversal P R hR H hH_imp hH_ex hH_u,
    richCompletionHom_comp_richWeakExtend P R hR H hH_imp hH_ex⟩

/-- Elementary addendum of the corresponding result. -/
theorem richCompletion_weak_universal_elementary [P.IsElementary] (R : Doctrine.{u', v', w'})
    [R.IsImplicative] [R.IsExistential] [R.IsElementary] (hR : IsRich R) (H : Doctrine.Hom P R)
    (hH_imp : H.IsImplicative) (hH_ex : H.IsExistential) (hH_el : H.IsElementary) :
    ∃ G : Doctrine.Hom (richCompletion P) R,
      G.IsImplicative ∧ G.IsExistential ∧ G.IsElementary ∧ (richCompletionHom P).comp G = H :=
  ⟨richWeakExtend P R hR H hH_imp hH_ex,
    richWeakExtend_isImplicative P R hR H hH_imp hH_ex,
    richWeakExtend_isExistential P R hR H hH_imp hH_ex,
    richWeakExtend_isElementary P R hR H hH_imp hH_ex hH_el,
    richCompletionHom_comp_richWeakExtend P R hR H hH_imp hH_ex⟩

end WeakUniversalProperty

section WeakUniversalHeytingBoolean

variable (P : Doctrine.{u, v, w})

/-- `richWeakExtend` is Heyting whenever `H` is Heyting. -/
theorem richWeakExtend_isHeyting [P.IsHeyting] [P.IsExistential] (R : Doctrine.{u', v', w'})
    [R.IsHeyting] [R.IsExistential] (hR : IsRich R) (H : Doctrine.Hom P R)
    (hH_h : H.IsHeyting) (hH_ex : H.IsExistential) :
    (richWeakExtend P R hR H hH_h.toIsImplicative hH_ex).IsHeyting :=
  axiomColimitDesc_isHeyting P _
    (constColimitExtend_isHeyting P (RichIdx P) R H (richWeakConsts P R hR H) hH_h)
    (richWeakConsts_henkinAxiom P R hR H hH_h.toIsImplicative hH_ex)

/-- `richWeakExtend` is Boolean whenever `H` is Boolean. -/
theorem richWeakExtend_isBoolean [P.IsBoolean] [P.IsExistential] (R : Doctrine.{u', v', w'})
    [R.IsBoolean] [R.IsExistential] (hR : IsRich R) (H : Doctrine.Hom P R)
    (hH_b : H.IsBoolean) (hH_ex : H.IsExistential) :
    (richWeakExtend P R hR H hH_b.toIsImplicative hH_ex).IsBoolean :=
  richWeakExtend_isHeyting P R hR H hH_b hH_ex

/-- Heyting addendum of the corresponding result. -/
theorem richCompletion_weak_universal_heyting [P.IsHeyting] [P.IsExistential]
    (R : Doctrine.{u', v', w'}) [R.IsHeyting] [R.IsExistential] (hR : IsRich R)
    (H : Doctrine.Hom P R) (hH_h : H.IsHeyting) (hH_ex : H.IsExistential) :
    ∃ G : Doctrine.Hom (richCompletion P) R,
      G.IsHeyting ∧ G.IsExistential ∧ (richCompletionHom P).comp G = H :=
  ⟨richWeakExtend P R hR H hH_h.toIsImplicative hH_ex,
    richWeakExtend_isHeyting P R hR H hH_h hH_ex,
    richWeakExtend_isExistential P R hR H hH_h.toIsImplicative hH_ex,
    richCompletionHom_comp_richWeakExtend P R hR H hH_h.toIsImplicative hH_ex⟩

/-- Boolean addendum of the corresponding result. -/
theorem richCompletion_weak_universal_boolean [P.IsBoolean] [P.IsExistential]
    (R : Doctrine.{u', v', w'}) [R.IsBoolean] [R.IsExistential] (hR : IsRich R)
    (H : Doctrine.Hom P R) (hH_b : H.IsBoolean) (hH_ex : H.IsExistential) :
    ∃ G : Doctrine.Hom (richCompletion P) R,
      G.IsBoolean ∧ G.IsExistential ∧ (richCompletionHom P).comp G = H :=
  ⟨richWeakExtend P R hR H hH_b.toIsImplicative hH_ex,
    richWeakExtend_isBoolean P R hR H hH_b hH_ex,
    richWeakExtend_isExistential P R hR H hH_b.toIsImplicative hH_ex,
    richCompletionHom_comp_richWeakExtend P R hR H hH_b.toIsImplicative hH_ex⟩

end WeakUniversalHeytingBoolean

/-! ### 3. Constant extraction, reconstruction, and 2-cell lifting out of `richCompletion P` -/

section ConstantExtractionAndLifting

variable (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential]

/-- Canonical family of constants `⊤_ R.C ⟶ H.base.obj X` extracted from a doctrine morphism
`G : richCompletion P → R` satisfying `(richCompletionHom P).comp G = H`. -/
def richConstOfHom (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
    (G : Doctrine.Hom (richCompletion P) R) (hcomp : (richCompletionHom P).comp G = H)
    (X : P.C) (k : RichIdx P) : ⊤_ R.C ⟶ H.base.obj X :=
  have _ : PreservesFiniteProducts ((axiomColimitHom P).comp G).base :=
    ((axiomColimitHom P).comp G).preservesFiniteProducts
  inv (terminalComparison ((axiomColimitHom P).comp G).base) ≫
    ((axiomColimitHom P).comp G).base.map (constColimitConst P (RichIdx P) X k) ≫
    eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) hcomp)

/-- Definitional formula for `richConstOfHom`. -/
theorem richConstOfHom_def (R : Doctrine.{u', v', w'}) (H : Doctrine.Hom P R)
    (G : Doctrine.Hom (richCompletion P) R) (hcomp : (richCompletionHom P).comp G = H)
    (X : P.C) (k : RichIdx P) :
    richConstOfHom P R H G hcomp X k =
      have _ : PreservesFiniteProducts ((axiomColimitHom P).comp G).base :=
        ((axiomColimitHom P).comp G).preservesFiniteProducts
      inv (terminalComparison ((axiomColimitHom P).comp G).base) ≫
        ((axiomColimitHom P).comp G).base.map (constColimitConst P (RichIdx P) X k) ≫
        eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) hcomp) := by
  rfl

/-- Precomposing any morphism `G : richCompletion P → R` with `axiomColimitHom P` equals
`constColimitExtend` on its extracted constants `richConstOfHom`. -/
theorem axiomColimitHom_comp_eq_constColimitExtend (R : Doctrine.{u', v', w'})
    (H : Doctrine.Hom P R) (G : Doctrine.Hom (richCompletion P) R)
    (hcomp : (richCompletionHom P).comp G = H) :
    (axiomColimitHom P).comp G =
      constColimitExtend P (RichIdx P) R H (richConstOfHom P R H G hcomp) := by
  have hcomp' : (constColimitHom P (RichIdx P)).comp ((axiomColimitHom P).comp G) = H := by
    rw [← Doctrine.Hom.comp_assoc]
    exact hcomp
  apply constColimitExtend_unique P (RichIdx P) R H (richConstOfHom P R H G hcomp)
    ((axiomColimitHom P).comp G) hcomp'
  intro X k
  rw [richConstOfHom_def]
  have _ : PreservesFiniteProducts ((axiomColimitHom P).comp G).base :=
    ((axiomColimitHom P).comp G).preservesFiniteProducts
  rw [IsIso.hom_inv_id_assoc]

/-- Any primary morphism `G : richCompletion P → R` validates every Henkin axiom after
precomposing with `axiomColimitHom P`. -/
theorem axiomColimitHom_comp_henkinAxiom (R : Doctrine.{u', v', w'}) [R.IsPrimary]
    (G : Doctrine.Hom (richCompletion P) R) (hG : G.IsPrimary) (B : P.C) (j : RichIdx P) :
    R.top (((axiomColimitHom P).comp G).base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≤
      ((axiomColimitHom P).comp G).app (⊤_ (constColimit P (RichIdx P)).C)
        (henkinAxiom P B j) := by
  rw [Doctrine.Hom.comp_app, axiomColimitHom_henkinAxiom_eq_top, hG.map_top]
  exact le_rfl

/-- Reconstruction of any primary morphism `G : richCompletion P → R` from its restriction
`H = (richCompletionHom P).comp G` and its extracted constants `richConstOfHom`. -/
theorem richHom_eq_axiomColimitDesc (R : Doctrine.{u', v', w'}) [R.IsPrimary]
    (H : Doctrine.Hom P R) (G : Doctrine.Hom (richCompletion P) R) (hG : G.IsPrimary)
    (hcomp : (richCompletionHom P).comp G = H) :
    G = axiomColimitDesc P
      (constColimitExtend P (RichIdx P) R H (richConstOfHom P R H G hcomp))
      (by
        rw [← axiomColimitHom_comp_eq_constColimitExtend P R H G hcomp]
        exact (axiomColimitHom_isPrimary P).comp hG)
      (fun B j ↦ by
        have h := axiomColimitHom_comp_henkinAxiom P R G hG B j
        have heq := axiomColimitHom_comp_eq_constColimitExtend P R H G hcomp
        have hobj :
            ((axiomColimitHom P).comp G).base.obj (⊤_ (constColimit P (RichIdx P)).C) =
              (constColimitExtend P (RichIdx P) R H (richConstOfHom P R H G hcomp)).base.obj
                (⊤_ (constColimit P (RichIdx P)).C) :=
          congrArg (fun ξ ↦ ξ.base.obj (⊤_ (constColimit P (RichIdx P)).C)) heq
        rw [doctrineHom_eq_app heq] at h
        have htop :
            R.top (((axiomColimitHom P).comp G).base.obj (⊤_ (constColimit P (RichIdx P)).C)) =
              R.reindex (eqToHom hobj)
                (R.top
                  ((constColimitExtend P (RichIdx P) R H (richConstOfHom P R H G hcomp)).base.obj
                    (⊤_ (constColimit P (RichIdx P)).C))) :=
          (R.reindex_top (eqToHom hobj)).symm
        rw [htop] at h
        exact (reindex_iso_le_iff_wu (eqToIso hobj) _ _).mp h) := by
  apply axiomColimitDesc_unique
  exact axiomColimitHom_comp_eq_constColimitExtend P R H G hcomp

/-- Naturality of extracted constants with respect to any 2-cell `θ : M ⇒ N` out of
`richCompletion P`. -/
theorem richConstOfHom_comp_twoCell {R : Doctrine.{u', v', w'}}
    {M N : Doctrine.Hom (richCompletion P) R} (θ : Doctrine.TwoCell M N)
    (X : P.C) (k : RichIdx P) :
    richConstOfHom P R ((richCompletionHom P).comp M) M rfl X k ≫
        θ.natTrans.app ((richCompletionHom P).base.obj X) =
      richConstOfHom P R ((richCompletionHom P).comp N) N rfl X k := by
  rw [richConstOfHom_def, richConstOfHom_def]
  let sM := (axiomColimitHom P).comp M
  let sN := (axiomColimitHom P).comp N
  have _ : PreservesFiniteProducts sM.base := sM.preservesFiniteProducts
  have _ : PreservesFiniteProducts sN.base := sN.preservesFiniteProducts
  let f : (axiomColimitHom P).base.obj (⊤_ (constColimit P (RichIdx P)).C) ⟶
      (richCompletionHom P).base.obj X :=
    (axiomColimitHom P).base.map (constColimitConst P (RichIdx P) X k)
  have hnat : M.base.map f ≫ θ.natTrans.app ((richCompletionHom P).base.obj X) =
      θ.natTrans.app ((axiomColimitHom P).base.obj (⊤_ (constColimit P (RichIdx P)).C)) ≫
        N.base.map f :=
    θ.natTrans.naturality f
  have hterm :
      inv (terminalComparison sM.base) ≫
          θ.natTrans.app ((axiomColimitHom P).base.obj (⊤_ (constColimit P (RichIdx P)).C)) =
        inv (terminalComparison sN.base) := by
    apply (cancel_mono (terminalComparison sN.base)).mp
    rw [IsIso.inv_hom_id]
    exact terminal.hom_ext _ _
  have hL :
      inv (terminalComparison sM.base) ≫ sM.base.map (constColimitConst P (RichIdx P) X k) ≫
          eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) (rfl : (richCompletionHom P).comp M = _)) =
        inv (terminalComparison sM.base) ≫ M.base.map f :=
    congrArg (inv (terminalComparison sM.base) ≫ ·) (Category.comp_id (M.base.map f))
  have hR :
      inv (terminalComparison sN.base) ≫ sN.base.map (constColimitConst P (RichIdx P) X k) ≫
          eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) (rfl : (richCompletionHom P).comp N = _)) =
        inv (terminalComparison sN.base) ≫ N.base.map f :=
    congrArg (inv (terminalComparison sN.base) ≫ ·) (Category.comp_id (N.base.map f))
  exact (congrArg (· ≫ θ.natTrans.app ((richCompletionHom P).base.obj X)) hL).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (inv (terminalComparison sM.base) ≫ ·) hnat).trans
        (((Category.assoc _ _ _).symm).trans
          ((congrArg (· ≫ N.base.map f) hterm).trans hR.symm))))

/-- Extracted constants of an `axiomColimitDesc` of `constColimitExtend P (RichIdx P) R K d`
recover `d`. -/
theorem richConstOfHom_axiomColimitDesc {R : Doctrine.{u', v', w'}} [R.IsPrimary]
    (K : Doctrine.Hom P R) (d : (X : P.C) → RichIdx P → (⊤_ R.C ⟶ K.base.obj X))
    (hs : (constColimitExtend P (RichIdx P) R K d).IsPrimary)
    (hax : ∀ (B : P.C) (j : RichIdx P),
      R.top
          ((constColimitExtend P (RichIdx P) R K d).base.obj
            (⊤_ (constColimit P (RichIdx P)).C)) ≤
        (constColimitExtend P (RichIdx P) R K d).app
          (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j))
    (X : P.C) (k : RichIdx P) :
    richConstOfHom P R K (axiomColimitDesc P (constColimitExtend P (RichIdx P) R K d) hs hax)
        (by rw [richCompletionHom_def, Doctrine.Hom.comp_assoc, axiomColimitHom_comp_desc,
          constColimitHom_comp_extend]) X k = d X k := by
  let M := axiomColimitDesc P (constColimitExtend P (RichIdx P) R K d) hs hax
  let sM := constColimitExtend P (RichIdx P) R K d
  have hcomp_ax : (axiomColimitHom P).comp M = sM := axiomColimitHom_comp_desc P sM hs hax
  have _ : PreservesFiniteProducts ((axiomColimitHom P).comp M).base :=
    ((axiomColimitHom P).comp M).preservesFiniteProducts
  have _ : PreservesFiniteProducts sM.base := sM.preservesFiniteProducts
  rw [richConstOfHom_def]
  have hmap := doctrineHom_eq_base_map hcomp_ax (constColimitConst P (RichIdx P) X k)
  rw [hmap]
  simp only [Category.assoc]
  have hterm :
      inv (terminalComparison ((axiomColimitHom P).comp M).base) ≫
          eqToHom (congrArg (fun ξ ↦ ξ.base.obj (⊤_ (constColimit P (RichIdx P)).C)) hcomp_ax) =
        inv (terminalComparison sM.base) := by
    apply (cancel_mono (terminalComparison sM.base)).mp
    rw [IsIso.inv_hom_id]
    exact terminal.hom_ext _ _
  rw [← Category.assoc (inv (terminalComparison _)), hterm]
  have heq :
      eqToHom (congrArg (fun ξ ↦ ξ.base.obj (constColimObj P (RichIdx P) X)) hcomp_ax.symm) ≫
          eqToHom (congrArg (fun ξ ↦ ξ.base.obj X)
            (show (richCompletionHom P).comp M = K by
              rw [richCompletionHom_def, Doctrine.Hom.comp_assoc, axiomColimitHom_comp_desc,
                constColimitHom_comp_extend])) =
        eqToHom (constColimitExtend_base_obj P (RichIdx P) R K d X) :=
    eqToHom_trans _ _
  rw [heq]
  exact inv_terminalComparison_comp_constColimitExtend_const P (RichIdx P) R K d X k

private lemma whiskerLeft_richCompletionHom_injective {R : Doctrine.{u', v', w'}}
    {M N : Doctrine.Hom (richCompletion P) R} {θ₁ θ₂ : Doctrine.TwoCell M N}
    (h : Doctrine.TwoCell.whiskerLeft (richCompletionHom P) θ₁ =
      Doctrine.TwoCell.whiskerLeft (richCompletionHom P) θ₂) :
    θ₁ = θ₂ := by
  ext x
  obtain ⟨A, rfl⟩ := richCompletionHom_base_obj_surjective P x
  exact congrArg (fun τ ↦ τ.natTrans.app A) h

private def richLiftTwoCellAux {R : Doctrine.{u', v', w'}}
    (M N : Doctrine.Hom (richCompletion P) R)
    (δ : Doctrine.TwoCell ((richCompletionHom P).comp M) ((richCompletionHom P).comp N))
    (hconst : ∀ (X : P.C) (k : RichIdx P),
      richConstOfHom P R ((richCompletionHom P).comp M) M rfl X k ≫ δ.natTrans.app X =
        richConstOfHom P R ((richCompletionHom P).comp N) N rfl X k) :
    { θ : Doctrine.TwoCell M N // Doctrine.TwoCell.whiskerLeft (richCompletionHom P) θ = δ } := by
  let F := richCompletionHom P
  let HM := F.comp M
  let HN := F.comp N
  let cM := richConstOfHom P R HM M rfl
  let cN := richConstOfHom P R HN N rfl
  let sM := constColimitExtend P (RichIdx P) R HM cM
  let sN := constColimitExtend P (RichIdx P) R HN cN
  have hsM : (axiomColimitHom P).comp M = sM :=
    axiomColimitHom_comp_eq_constColimitExtend P R HM M rfl
  have hsN : (axiomColimitHom P).comp N = sN :=
    axiomColimitHom_comp_eq_constColimitExtend P R HN N rfl
  have htuple : ∀ l : ConstList P (RichIdx P),
      listConstTuple P (RichIdx P) R HM cM l ≫ δ.natTrans.app (listProd P l.entries) =
        listConstTuple P (RichIdx P) R HN cN l := fun l ↦ by
    rw [listConstTuple_def, listConstTuple_def, evalConstList_natural]
    exact evalConstList_congr HN.base (fun p _ ↦ hconst p.1 p.2)
  have hsubst : ∀ (l : ConstList P (RichIdx P)) (A : P.C),
      addConstSubst (listProd P l.entries) HM (listConstTuple P (RichIdx P) R HM cM l) A ≫
          δ.natTrans.app (listProd P l.entries ⨯ A) =
        δ.natTrans.app A ≫
          addConstSubst (listProd P l.entries) HN (listConstTuple P (RichIdx P) R HN cN l) A :=
    fun l A ↦ by
      rw [addConstSubst_natural, htuple l]
  let appFn : ∀ x : (richCompletion P).C, M.base.obj x ⟶ N.base.obj x := fun x ↦
    let A := (richCompletionObjEquiv P).symm x
    have hAx : F.base.obj A = x :=
      (richCompletionObjEquiv_apply P A).symm.trans ((richCompletionObjEquiv P).apply_symm_apply x)
    eqToHom (congrArg M.base.obj hAx.symm) ≫ δ.natTrans.app A ≫ eqToHom (congrArg N.base.obj hAx)
  have happF : ∀ A : P.C, appFn (F.base.obj A) = δ.natTrans.app A := fun A ↦ by
    have hAux : ∀ (A' : P.C) (h : F.base.obj A' = F.base.obj A),
        eqToHom (congrArg M.base.obj h.symm) ≫ δ.natTrans.app A' ≫
            eqToHom (congrArg N.base.obj h) =
          δ.natTrans.app A := by
      intro A' h
      have hEq : A' = A := (richCompletionObjEquiv P).injective (by
        rw [richCompletionObjEquiv_apply, richCompletionObjEquiv_apply]
        exact h)
      subst hEq
      change 𝟙 _ ≫ δ.natTrans.app A' ≫ 𝟙 _ = _
      simp only [Category.id_comp, Category.comp_id]
    dsimp only [appFn]
    exact hAux ((richCompletionObjEquiv P).symm (F.base.obj A))
      ((richCompletionObjEquiv_apply P _).symm.trans
        ((richCompletionObjEquiv P).apply_symm_apply (F.base.obj A)))
  refine ⟨
    { natTrans :=
        { app := appFn
          naturality := fun x y g ↦ ?_ }
      le_reindex := fun x u ↦ ?_ }, ?_⟩
  · obtain ⟨A, rfl⟩ := richCompletionHom_base_obj_surjective P x
    obtain ⟨B, rfl⟩ := richCompletionHom_base_obj_surjective P y
    rw [happF A, happF B]
    obtain ⟨fbar, rfl⟩ := axiomColimitHom_base_map_surjective P g
    dsimp only
    obtain ⟨l, f, rfl⟩ := constColimHomMk_surjective P (RichIdx P) fbar
    have hmapM :
        ((axiomColimitHom P).comp M).base.map (constColimHomMk P (RichIdx P) l f) =
          addConstSubst (listProd P l.entries) HM (listConstTuple P (RichIdx P) R HM cM l) A ≫
            HM.base.map f := by
      have h1 := doctrineHom_eq_base_map hsM (constColimHomMk P (RichIdx P) l f)
      rw [h1, constColimitExtend_base_map]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      change 𝟙 (HM.base.obj A) ≫
          addConstSubst (listProd P l.entries) HM (listConstTuple P (RichIdx P) R HM cM l) A ≫
          HM.base.map f ≫ 𝟙 (HM.base.obj B) = _
      simp only [Category.id_comp, Category.comp_id]
    have hmapN :
        ((axiomColimitHom P).comp N).base.map (constColimHomMk P (RichIdx P) l f) =
          addConstSubst (listProd P l.entries) HN (listConstTuple P (RichIdx P) R HN cN l) A ≫
            HN.base.map f := by
      have h1 := doctrineHom_eq_base_map hsN (constColimHomMk P (RichIdx P) l f)
      rw [h1, constColimitExtend_base_map]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      change 𝟙 (HN.base.obj A) ≫
          addConstSubst (listProd P l.entries) HN (listConstTuple P (RichIdx P) R HN cN l) A ≫
          HN.base.map f ≫ 𝟙 (HN.base.obj B) = _
      simp only [Category.id_comp, Category.comp_id]
    have hL :
        ((axiomColimitHom P).comp M).base.map (constColimHomMk P (RichIdx P) l f) ≫
            δ.natTrans.app B =
          (addConstSubst (listProd P l.entries) HM (listConstTuple P (RichIdx P) R HM cM l) A ≫
            HM.base.map f) ≫ δ.natTrans.app B :=
      congrArg (· ≫ δ.natTrans.app B) hmapM
    have hR :
        δ.natTrans.app A ≫
            ((axiomColimitHom P).comp N).base.map (constColimHomMk P (RichIdx P) l f) =
          δ.natTrans.app A ≫
            (addConstSubst (listProd P l.entries) HN (listConstTuple P (RichIdx P) R HN cN l) A ≫
              HN.base.map f) :=
      congrArg (δ.natTrans.app A ≫ ·) hmapN
    have hMid :
        (addConstSubst (listProd P l.entries) HM (listConstTuple P (RichIdx P) R HM cM l) A ≫
            HM.base.map f) ≫ δ.natTrans.app B =
          δ.natTrans.app A ≫
            (addConstSubst (listProd P l.entries) HN (listConstTuple P (RichIdx P) R HN cN l) A ≫
              HN.base.map f) := by
      rw [Category.assoc, δ.natTrans.naturality f, ← Category.assoc, hsubst l A, Category.assoc]
    exact hL.trans (hMid.trans hR.symm)
  · obtain ⟨A, rfl⟩ := richCompletionHom_base_obj_surjective P x
    dsimp only
    rw [happF A]
    obtain ⟨v, rfl⟩ := axiomColimitHom_app_surjective P (constColimObj P (RichIdx P) A) u
    obtain ⟨l, α, rfl⟩ := constColimFiberMk_surjective P (RichIdx P) v
    have hMapp :
        M.app (F.base.obj A)
            ((axiomColimitHom P).app (constColimObj P (RichIdx P) A)
              (constColimFiberMk P (RichIdx P) l α)) =
          R.reindex
            (addConstSubst (listProd P l.entries) HM (listConstTuple P (RichIdx P) R HM cM l) A)
            (HM.app (listProd P l.entries ⨯ A) α) := by
      have h1 := doctrineHom_eq_app hsM (constColimObj P (RichIdx P) A)
        (constColimFiberMk P (RichIdx P) l α)
      change M.app (F.base.obj A)
          ((axiomColimitHom P).app (constColimObj P (RichIdx P) A)
            (constColimFiberMk P (RichIdx P) l α)) = _ at h1
      rw [h1, constColimitExtend_fiberMk, ← R.reindex_comp, ← Category.assoc, eqToHom_trans]
      change R.reindex
          (𝟙 (HM.base.obj A) ≫
            addConstSubst (listProd P l.entries) HM (listConstTuple P (RichIdx P) R HM cM l) A)
          (HM.app (listProd P l.entries ⨯ A) α) = _
      rw [Category.id_comp]
    have hNapp :
        N.app (F.base.obj A)
            ((axiomColimitHom P).app (constColimObj P (RichIdx P) A)
              (constColimFiberMk P (RichIdx P) l α)) =
          R.reindex
            (addConstSubst (listProd P l.entries) HN (listConstTuple P (RichIdx P) R HN cN l) A)
            (HN.app (listProd P l.entries ⨯ A) α) := by
      have h1 := doctrineHom_eq_app hsN (constColimObj P (RichIdx P) A)
        (constColimFiberMk P (RichIdx P) l α)
      change N.app (F.base.obj A)
          ((axiomColimitHom P).app (constColimObj P (RichIdx P) A)
            (constColimFiberMk P (RichIdx P) l α)) = _ at h1
      rw [h1, constColimitExtend_fiberMk, ← R.reindex_comp, ← Category.assoc, eqToHom_trans]
      change R.reindex
          (𝟙 (HN.base.obj A) ≫
            addConstSubst (listProd P l.entries) HN (listConstTuple P (RichIdx P) R HN cN l) A)
          (HN.app (listProd P l.entries ⨯ A) α) = _
      rw [Category.id_comp]
    rw [hMapp, hNapp]
    calc
      R.reindex
          (addConstSubst (listProd P l.entries) HM (listConstTuple P (RichIdx P) R HM cM l) A)
          (HM.app (listProd P l.entries ⨯ A) α)
        ≤ R.reindex
            (addConstSubst (listProd P l.entries) HM (listConstTuple P (RichIdx P) R HM cM l) A)
            (R.reindex (δ.natTrans.app (listProd P l.entries ⨯ A))
              (HN.app (listProd P l.entries ⨯ A) α)) :=
          R.reindex_mono _ (δ.le_reindex (listProd P l.entries ⨯ A) α)
      _ = R.reindex
            (addConstSubst (listProd P l.entries) HM (listConstTuple P (RichIdx P) R HM cM l) A ≫
              δ.natTrans.app (listProd P l.entries ⨯ A))
            (HN.app (listProd P l.entries ⨯ A) α) :=
          (R.reindex_comp _ _ _).symm
      _ = R.reindex
            (δ.natTrans.app A ≫
              addConstSubst (listProd P l.entries) HN (listConstTuple P (RichIdx P) R HN cN l) A)
            (HN.app (listProd P l.entries ⨯ A) α) := by
          rw [hsubst l A]
      _ = R.reindex (δ.natTrans.app A)
            (R.reindex
              (addConstSubst (listProd P l.entries) HN (listConstTuple P (RichIdx P) R HN cN l) A)
              (HN.app (listProd P l.entries ⨯ A) α)) :=
          R.reindex_comp _ _ _
  · ext A
    exact happF A

end ConstantExtractionAndLifting

/-! ### 4. Coslice equivalence (Proposition 3.13) -/

section CosliceEquivalence

/-- An implicational existential doctrine morphism `P → R`, object of the hom-category
`Dott_{∧,⊤,→,∃}(P, R)`. -/
@[ext]
structure ImpExHom (P : Doctrine.{u, v, w}) (R : Doctrine.{u', v', w'})
    [P.IsImplicative] [P.IsExistential] [R.IsImplicative] [R.IsExistential] :
    Type (max u v u' v' w w') where
  /-- Underlying doctrine morphism. -/
  hom : Doctrine.Hom P R
  /-- Proof that `hom` is implicational. -/
  isImplicative : hom.IsImplicative
  /-- Proof that `hom` is existential. -/
  isExistential : hom.IsExistential

namespace ImpExHom

/-- Category structure on `ImpExHom P R` whose morphisms are doctrine 2-cells. -/
instance instCategory (P : Doctrine.{u, v, w}) (R : Doctrine.{u', v', w'})
    [P.IsImplicative] [P.IsExistential] [R.IsImplicative] [R.IsExistential] :
    Category.{max u v'} (ImpExHom P R) where
  Hom f g := Doctrine.TwoCell f.hom g.hom
  id f := Doctrine.TwoCell.id f.hom
  comp θ η := Doctrine.TwoCell.vcomp θ η
  id_comp θ := Doctrine.TwoCell.ext (Category.id_comp θ.natTrans)
  comp_id θ := Doctrine.TwoCell.ext (Category.comp_id θ.natTrans)
  assoc θ η ζ := Doctrine.TwoCell.ext (Category.assoc θ.natTrans η.natTrans ζ.natTrans)

@[simp] theorem id_natTrans {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsImplicative] [P.IsExistential] [R.IsImplicative] [R.IsExistential]
    (f : ImpExHom P R) : (𝟙 f : f ⟶ f).natTrans = 𝟙 f.hom.base :=
  rfl

@[simp] theorem comp_natTrans {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsImplicative] [P.IsExistential] [R.IsImplicative] [R.IsExistential]
    {f g h : ImpExHom P R} (θ : f ⟶ g) (η : g ⟶ h) :
    (θ ≫ η).natTrans = θ.natTrans ≫ η.natTrans :=
  rfl

/-- Component of `eqToHom` in `ImpExHom P R`. -/
theorem eqToHom_natTrans_app {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [P.IsImplicative] [P.IsExistential] [R.IsImplicative] [R.IsExistential]
    {f g : ImpExHom P R} (h : f = g) (X : P.C) :
    (eqToHom h : f ⟶ g).natTrans.app X = eqToHom (congrArg (fun ξ ↦ ξ.hom.base.obj X) h) := by
  subst h
  rfl

/-- Composition of implicational existential doctrine morphisms. -/
@[expose] def comp {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} [P.IsImplicative] [P.IsExistential] [Q.IsImplicative]
    [Q.IsExistential] [R.IsImplicative] [R.IsExistential] (φ : ImpExHom P Q) (ψ : ImpExHom Q R) :
    ImpExHom P R where
  hom := φ.hom.comp ψ.hom
  isImplicative := φ.isImplicative.comp ψ.isImplicative
  isExistential := φ.isExistential.comp ψ.isExistential

@[simp] theorem comp_hom {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} [P.IsImplicative] [P.IsExistential] [Q.IsImplicative]
    [Q.IsExistential] [R.IsImplicative] [R.IsExistential]
    (φ : ImpExHom P Q) (ψ : ImpExHom Q R) :
    (φ.comp ψ).hom = φ.hom.comp ψ.hom :=
  rfl

end ImpExHom

/-- The canonical implicational existential morphism `P → richCompletion P`. -/
@[expose] def richCompletionImpExHom (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential] :
    ImpExHom P (richCompletion P) where
  hom := richCompletionHom P
  isImplicative := richCompletionHom_isImplicative P
  isExistential := richCompletionHom_isExistential P

@[simp] theorem richCompletionImpExHom_hom (P : Doctrine.{u, v, w}) [P.IsImplicative]
    [P.IsExistential] :
    (richCompletionImpExHom P).hom = richCompletionHom P :=
  rfl

variable (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.IsExistential]
  (R : Doctrine.{u', v', w'}) [R.IsImplicative] [R.IsExistential]

/-- Precomposition functor `(-) ∘ (F, f) : ImpExHom (richCompletion P) R ⥤ ImpExHom P R`. -/
@[expose] def richPrecompBaseFunctor : ImpExHom (richCompletion P) R ⥤ ImpExHom P R where
  obj M := (richCompletionImpExHom P).comp M
  map θ := Doctrine.TwoCell.whiskerLeft (richCompletionHom P) θ
  map_id _ := Doctrine.TwoCell.ext (NatTrans.ext (funext fun _ ↦ rfl))
  map_comp _ _ := Doctrine.TwoCell.ext (NatTrans.ext (funext fun _ ↦ rfl))

@[simp] theorem richPrecompBaseFunctor_obj (M : ImpExHom (richCompletion P) R) :
    (richPrecompBaseFunctor P R).obj M = (richCompletionImpExHom P).comp M :=
  rfl

@[simp] theorem richPrecompBaseFunctor_map {M N : ImpExHom (richCompletion P) R}
    (θ : M ⟶ N) :
    (richPrecompBaseFunctor P R).map θ = Doctrine.TwoCell.whiskerLeft (richCompletionHom P) θ :=
  rfl

/-- Precomposition functor on coslice categories `Under G ⥤ Under H` induced by
`richCompletionHom P`. -/
@[expose] def richPrecompFunctor (H : ImpExHom P R) (G : ImpExHom (richCompletion P) R)
    (hcomp : (richCompletionHom P).comp G.hom = H.hom) :
    Under G ⥤ Under H where
  obj U :=
    Under.mk
      (eqToHom (ImpExHom.ext hcomp).symm ≫ (richPrecompBaseFunctor P R).map U.hom)
  map φ :=
    Under.homMk ((richPrecompBaseFunctor P R).map φ.right) (by
      change (eqToHom (ImpExHom.ext hcomp).symm ≫ (richPrecompBaseFunctor P R).map _) ≫
          (richPrecompBaseFunctor P R).map φ.right =
        eqToHom (ImpExHom.ext hcomp).symm ≫ (richPrecompBaseFunctor P R).map _
      rw [Category.assoc, ← (richPrecompBaseFunctor P R).map_comp, Under.w])
  map_id U := by
    ext
    exact (richPrecompBaseFunctor P R).map_id U.right
  map_comp φ ψ := by
    ext
    exact (richPrecompBaseFunctor P R).map_comp φ.right ψ.right

@[simp] theorem richPrecompFunctor_obj_right (H : ImpExHom P R)
    (G : ImpExHom (richCompletion P) R) (hcomp : (richCompletionHom P).comp G.hom = H.hom)
    (U : Under G) :
    ((richPrecompFunctor P R H G hcomp).obj U).right =
      (richCompletionImpExHom P).comp U.right :=
  rfl

@[simp] theorem richPrecompFunctor_obj_hom (H : ImpExHom P R)
    (G : ImpExHom (richCompletion P) R) (hcomp : (richCompletionHom P).comp G.hom = H.hom)
    (U : Under G) :
    ((richPrecompFunctor P R H G hcomp).obj U).hom =
      eqToHom (ImpExHom.ext hcomp).symm ≫ (richPrecompBaseFunctor P R).map U.hom :=
  rfl

@[simp] theorem richPrecompFunctor_map_right (H : ImpExHom P R)
    (G : ImpExHom (richCompletion P) R) (hcomp : (richCompletionHom P).comp G.hom = H.hom)
    {U V : Under G} (φ : U ⟶ V) :
    ((richPrecompFunctor P R H G hcomp).map φ).right =
      Doctrine.TwoCell.whiskerLeft (richCompletionHom P) φ.right :=
  rfl

/-- Faithfulness of `richPrecompFunctor`. -/
instance richPrecompFunctor_faithful (H : ImpExHom P R) (G : ImpExHom (richCompletion P) R)
    (hcomp : (richCompletionHom P).comp G.hom = H.hom) :
    (richPrecompFunctor P R H G hcomp).Faithful where
  map_injective {U V} φ₁ φ₂ h := by
    ext : 1
    apply whiskerLeft_richCompletionHom_injective P
    exact congrArg Under.Hom.right h

/-- Essential surjectivity of `richPrecompFunctor`. -/
instance richPrecompFunctor_essSurj (H : ImpExHom P R) (G : ImpExHom (richCompletion P) R)
    (hcomp : (richCompletionHom P).comp G.hom = H.hom) :
    (richPrecompFunctor P R H G hcomp).EssSurj where
  mem_essImage W := by
    let K : ImpExHom P R := W.right
    let γ : H ⟶ K := W.hom
    let γ' : (richCompletionImpExHom P).comp G ⟶ K := eqToHom (ImpExHom.ext hcomp) ≫ γ
    let FG := (richCompletionHom P).comp G.hom
    let cG := richConstOfHom P R FG G.hom rfl
    let d : (X : P.C) → RichIdx P → (⊤_ R.C ⟶ K.hom.base.obj X) :=
      fun X k ↦ cG X k ≫ γ'.natTrans.app X
    have haxG : ∀ (B : P.C) (j : RichIdx P),
        R.top (⊤_ R.C) ≤
          R.reindex
            (listConstTuple P (RichIdx P) R FG cG
              (ConstList.cons (B, witnessIdx P B j) (repList P B j) (witnessIdx_not_mem P B j)))
            (FG.app (listProd P (repList P B j).entries ⨯ B)
              (P.imp (listProd P (repList P B j).entries ⨯ B)
                (P.reindex prod.fst
                  (P.existsQuant (listProd P (repList P B j).entries) B (repFormula P B j)))
                (repFormula P B j))) := by
      intro B j
      rw [← top_le_constColimitExtend_henkinAxiom_iff]
      have h := axiomColimitHom_comp_henkinAxiom P R G.hom G.isImplicative.toIsPrimary B j
      have heq := axiomColimitHom_comp_eq_constColimitExtend P R FG G.hom rfl
      have hobj :
          ((axiomColimitHom P).comp G.hom).base.obj (⊤_ (constColimit P (RichIdx P)).C) =
            (constColimitExtend P (RichIdx P) R FG cG).base.obj
              (⊤_ (constColimit P (RichIdx P)).C) :=
        congrArg (fun ξ ↦ ξ.base.obj (⊤_ (constColimit P (RichIdx P)).C)) heq
      rw [doctrineHom_eq_app heq] at h
      have htop :
          R.top (((axiomColimitHom P).comp G.hom).base.obj (⊤_ (constColimit P (RichIdx P)).C)) =
            R.reindex (eqToHom hobj)
              (R.top
                ((constColimitExtend P (RichIdx P) R FG cG).base.obj
                  (⊤_ (constColimit P (RichIdx P)).C))) :=
        (R.reindex_top (eqToHom hobj)).symm
      rw [htop] at h
      exact (reindex_iso_le_iff_wu (eqToIso hobj) _ _).mp h
    have haxM : ∀ (B : P.C) (j : RichIdx P),
        R.top
            ((constColimitExtend P (RichIdx P) R K.hom d).base.obj
              (⊤_ (constColimit P (RichIdx P)).C)) ≤
          (constColimitExtend P (RichIdx P) R K.hom d).app
            (⊤_ (constColimit P (RichIdx P)).C) (henkinAxiom P B j) := by
      intro B j
      rw [top_le_constColimitExtend_henkinAxiom_iff]
      let lStar := ConstList.cons (B, witnessIdx P B j) (repList P B j) (witnessIdx_not_mem P B j)
      let ψ : P.fiber (listProd P (repList P B j).entries ⨯ B) :=
        P.imp (listProd P (repList P B j).entries ⨯ B)
          (P.reindex prod.fst
            (P.existsQuant (listProd P (repList P B j).entries) B (repFormula P B j)))
          (repFormula P B j)
      have htri :
          listConstTuple P (RichIdx P) R FG cG lStar ≫
              γ'.natTrans.app (listProd P lStar.entries) =
            listConstTuple P (RichIdx P) R K.hom d lStar := by
        rw [listConstTuple_def, listConstTuple_def]
        exact evalConstList_natural P γ'.natTrans (fun p ↦ cG p.1 p.2) lStar.entries
      calc
        R.top (⊤_ R.C)
          ≤ R.reindex (listConstTuple P (RichIdx P) R FG cG lStar)
              (FG.app (listProd P lStar.entries) ψ) :=
            haxG B j
        _ ≤ R.reindex (listConstTuple P (RichIdx P) R FG cG lStar)
              (R.reindex (γ'.natTrans.app (listProd P lStar.entries))
                (K.hom.app (listProd P lStar.entries) ψ)) :=
            R.reindex_mono _ (γ'.le_reindex (listProd P lStar.entries) ψ)
        _ = R.reindex
              (listConstTuple P (RichIdx P) R FG cG lStar ≫
                γ'.natTrans.app (listProd P lStar.entries))
              (K.hom.app (listProd P lStar.entries) ψ) :=
            (R.reindex_comp _ _ _).symm
        _ = R.reindex (listConstTuple P (RichIdx P) R K.hom d lStar)
              (K.hom.app (listProd P lStar.entries) ψ) := by
            rw [htri]
    let sM := constColimitExtend P (RichIdx P) R K.hom d
    have hsM_prim : sM.IsPrimary :=
      constColimitExtend_isPrimary P (RichIdx P) R K.hom d K.isImplicative.toIsPrimary
    let Mhom : Doctrine.Hom (richCompletion P) R := axiomColimitDesc P sM hsM_prim haxM
    let M : ImpExHom (richCompletion P) R :=
      { hom := Mhom
        isImplicative := axiomColimitDesc_isImplicative P sM
          (constColimitExtend_isImplicative P (RichIdx P) R K.hom d K.isImplicative) haxM
        isExistential := axiomColimitDesc_isExistential P sM
          (constColimitExtend_isExistential P (RichIdx P) R K.hom d K.isExistential) haxM }
    have hMK : (richCompletionHom P).comp M.hom = K.hom := by
      rw [richCompletionHom_def, Doctrine.Hom.comp_assoc, axiomColimitHom_comp_desc,
        constColimitHom_comp_extend]
    have hMK_imp : (richCompletionImpExHom P).comp M = K := ImpExHom.ext hMK
    let γ'' : Doctrine.TwoCell FG ((richCompletionHom P).comp M.hom) :=
      γ' ≫ (eqToHom hMK_imp.symm : K ⟶ (richCompletionImpExHom P).comp M)
    have hconst : ∀ (X : P.C) (k : RichIdx P),
        cG X k ≫ γ''.natTrans.app X =
          richConstOfHom P R ((richCompletionHom P).comp M.hom) M.hom rfl X k := by
      intro X k
      have hd_eq : richConstOfHom P R K.hom M.hom hMK X k = d X k :=
        richConstOfHom_axiomColimitDesc P K.hom d hsM_prim haxM X k
      have hγ'' : γ''.natTrans.app X =
          γ'.natTrans.app X ≫ eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) hMK.symm) := by
        change γ'.natTrans.app X ≫ (eqToHom hMK_imp.symm : K ⟶ _).natTrans.app X = _
        rw [ImpExHom.eqToHom_natTrans_app]
        rfl
      have hmul :
          cG X k ≫ γ''.natTrans.app X =
            d X k ≫ eqToHom (congrArg (fun ξ ↦ ξ.base.obj X) hMK.symm) := by
        rw [hγ'']
        exact (Category.assoc (cG X k) (γ'.natTrans.app X) _).symm
      rw [hmul, ← hd_eq, richConstOfHom_def, richConstOfHom_def]
      have _ : PreservesFiniteProducts ((axiomColimitHom P).comp M.hom).base :=
        ((axiomColimitHom P).comp M.hom).preservesFiniteProducts
      simp only [Category.assoc]
      exact congrArg (fun g ↦ inv _ ≫ _ ≫ g) (eqToHom_trans _ _)
    let θPair := richLiftTwoCellAux P G.hom M.hom γ'' hconst
    let θ : G ⟶ M := θPair.1
    refine ⟨Under.mk θ, ⟨Under.isoMk (eqToIso hMK_imp) ?_⟩⟩
    change (eqToHom (ImpExHom.ext hcomp).symm ≫ (richPrecompBaseFunctor P R).map θ) ≫
        eqToHom hMK_imp = γ
    have hθ : (richPrecompBaseFunctor P R).map θ =
        (γ' ≫ (eqToHom hMK_imp.symm : K ⟶ (richCompletionImpExHom P).comp M)) := θPair.2
    rw [hθ]
    change (eqToHom (ImpExHom.ext hcomp).symm ≫
        ((eqToHom (ImpExHom.ext hcomp) ≫ γ) ≫ eqToHom hMK_imp.symm)) ≫ eqToHom hMK_imp = γ
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id]

/-- Fullness of `richPrecompFunctor`. -/
instance richPrecompFunctor_full (H : ImpExHom P R) (G : ImpExHom (richCompletion P) R)
    (hcomp : (richCompletionHom P).comp G.hom = H.hom) :
    (richPrecompFunctor P R H G hcomp).Full where
  map_surjective {U V} φ := by
    have hcomp_imp : (richPrecompBaseFunctor P R).obj G = H := ImpExHom.ext hcomp
    let φR : (richPrecompBaseFunctor P R).obj U.right ⟶ (richPrecompBaseFunctor P R).obj V.right :=
      φ.right
    have htri :
        (richPrecompBaseFunctor P R).map U.hom ≫ φR =
          (richPrecompBaseFunctor P R).map V.hom := by
      have hw :
          (eqToHom hcomp_imp.symm ≫ (richPrecompBaseFunctor P R).map U.hom) ≫ φR =
            eqToHom hcomp_imp.symm ≫ (richPrecompBaseFunctor P R).map V.hom :=
        Under.w φ
      rw [Category.assoc] at hw
      exact (cancel_epi (eqToHom hcomp_imp.symm)).mp hw
    have hconst : ∀ (X : P.C) (k : RichIdx P),
        richConstOfHom P R ((richCompletionHom P).comp U.right.hom) U.right.hom rfl X k ≫
            φR.natTrans.app X =
          richConstOfHom P R ((richCompletionHom P).comp V.right.hom) V.right.hom rfl X k := by
      intro X k
      have hU := richConstOfHom_comp_twoCell P U.hom X k
      have hV := richConstOfHom_comp_twoCell P V.hom X k
      have hcompX :
          U.hom.natTrans.app ((richCompletionHom P).base.obj X) ≫ φR.natTrans.app X =
            V.hom.natTrans.app ((richCompletionHom P).base.obj X) :=
        congrArg (fun τ ↦ τ.natTrans.app X) htri
      exact (congrArg (· ≫ φR.natTrans.app X) hU.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcompX).trans hV))
    let δPair := richLiftTwoCellAux P U.right.hom V.right.hom φR hconst
    let δLift : U.right ⟶ V.right := δPair.1
    have hwh : (richPrecompBaseFunctor P R).map δLift = φR := δPair.2
    have hcomm : U.hom ≫ δLift = V.hom := by
      apply whiskerLeft_richCompletionHom_injective P
      change (richPrecompBaseFunctor P R).map (U.hom ≫ δLift) =
        (richPrecompBaseFunctor P R).map V.hom
      rw [(richPrecompBaseFunctor P R).map_comp, hwh, htri]
    refine ⟨Under.homMk δLift hcomm, ?_⟩
    ext
    exact hwh

/-- `richPrecompFunctor` is an equivalence of categories. -/
instance richPrecompFunctor_isEquivalence (H : ImpExHom P R) (G : ImpExHom (richCompletion P) R)
    (hcomp : (richCompletionHom P).comp G.hom = H.hom) :
    (richPrecompFunctor P R H G hcomp).IsEquivalence where

/-- Precomposition with `richCompletionHom P` induces an
equivalence of coslice categories `Under G ≌ Under H` for every implicational existential
factorization `G : richCompletion P → R` of `H : P → R`. -/
def richCosliceEquiv (H : ImpExHom P R) (G : ImpExHom (richCompletion P) R)
    (hcomp : (richCompletionHom P).comp G.hom = H.hom) :
    Under G ≌ Under H :=
  (richPrecompFunctor P R H G hcomp).asEquivalence

@[simp] theorem richCosliceEquiv_functor (H : ImpExHom P R) (G : ImpExHom (richCompletion P) R)
    (hcomp : (richCompletionHom P).comp G.hom = H.hom) :
    (richCosliceEquiv P R H G hcomp).functor = richPrecompFunctor P R H G hcomp := by
  rfl

end CosliceEquivalence

end Papers.arxiv_2310_08374
