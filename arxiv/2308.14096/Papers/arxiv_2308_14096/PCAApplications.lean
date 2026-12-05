module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, Marcus Briet, "Arrow
   algebras", arXiv:2308.14096 (v5), https://arxiv.org/abs/2308.14096v5. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14096.ArrowAlgebraDefs
public import PaperLib.Computability.TypeTheory.PartialCombinatoryAlgebra
public import PaperLib.Computability.TypeTheory.CombinatoryAlgebra
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Logic.Relation

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Lattice.Image

/-!
# Downset and PER Arrow Algebras from PCAs and $K_1$ Counterexamples (`arXiv:2308.14096v5`)

Formalizes the PCA and total-combinatory-algebra examples of arrow algebras and implicative
algebras from Benno van den Berg and Marcus Briet, *"Arrow algebras"* (`arXiv:2308.14096v5`),
together with the Kleene $K_1$ concrete instances, the counterexample showing why the
unrestricted combinator `a'` is omitted from the separator axioms, and the proof that $D(K_1)$ is
not a strong arrow algebra, verified under standard Lean axioms.

## Main declarations

- `pcaDownSetHimp`, `pcaArrowStructure`, `pcaDownSetSep`, `pcaArrowAlgebra`: arrow structure
  and arrow algebra on `LowerSet P` over any PCA `P`, with join compatibility and binary
  implicativity (`{arrowalgfrompcas}`).
- `pcaDownSetHimp_sInf`, `totalPCAImplicativeStructure`, `totalPCAImplicativeAlgebra`,
  `totalCAImplicativeStructure`, `totalCAImplicativeAlgebra`: implicative structure and
  implicative algebra on `LowerSet P` for total PCAs and total combinatory algebras
  (`{impalgfromtcas}`).
- `PER`, `PER.instCompleteLattice`, `perHimp`, `perArrowStructure`, `perSep`,
  `perArrowAlgebra`: downward-closed partial equivalence relations over a PCA `P` forming a
  join-compatible, binary-implicative arrow algebra (`{PERsasanarrowalgebra}`).
- `kleeneArrowAlgebra`, `kleenePERArrowAlgebra`, `kleeneCurriedApp`, `kleeneNowhereCode`,
  `not_mem_unrestrictedAComb_of_divergent`, `not_mem_unrestrictedAComb_kleene`,
  `not_isStrong_kleeneArrowAlgebra`: Kleene $K_1$ instances, negative witness for `a'`
  (`{simplerdefinitionnotOK}`), and proof that $D(K_1)$ is not strong (`{notstrongarrowalgebra}`).

## Source correspondence

Corresponds to `arrow_algebra_revised.tex` (`arXiv:2308.14096v5`):
Theorem `{impalgfromtcas}` (L247-254), Theorem `{arrowalgfrompcas}` (L420-446), Theorem
`{PERsasanarrowalgebra}` (L453-463), Remark `{simplerdefinitionnotOK}` (L557-573), and Proposition
`{notstrongarrowalgebra}` (L563-570). Formalization notes: None.
-/

public section

namespace Papers.arxiv_2308_14096

open PartialApplicativePoset

universe u v

/-! ### Section 1: Downsets of a PCA (`{arrowalgfrompcas}`) and Total PCAs (`{impalgfromtcas}`) -/

section PCADownSets

private lemma exists_tripleApp_combinator (P : Type u) [PartialCombinatoryAlgebra P] :
    ∃ f : P, f ∈ (PartialCombinatoryAlgebra.filter : Set P) ∧
      (∀ s x : P, ∃ hfs : (app f s).Dom, (app ((app f s).get hfs) x).Dom) ∧
      (∀ s x y : P, ∀ (hsx : (app s x).Dom) (hsxy : (app ((app s x).get hsx) y).Dom),
        ∃ (hfs : (app f s).Dom) (hfsx : (app ((app f s).get hfs) x).Dom)
          (happ : (app ((app ((app f s).get hfs) x).get hfsx) y).Dom),
          (app ((app ((app f s).get hfs) x).get hfsx) y).get happ ≤
            (app ((app s x).get hsx) y).get hsxy) := by
  let xs : Fin 2 → Fin 3 := Fin.castSucc
  have hxs : Function.Injective xs := Fin.castSucc_injective 2
  have hy : ∀ i : Fin 2, xs i ≠ (2 : Fin 3) := fun i ↦ Fin.castSucc_ne_last i
  let t : PartialCombinatoryAlgebra.PCATerm P (Fin 3) :=
    ((PartialCombinatoryAlgebra.PCATerm.var 0).app (.var 1)).app (.var 2)
  have ht : t.freeVars ⊆ Set.range xs ∪ {2} := by
    intro v hv
    simp only [t, PartialCombinatoryAlgebra.PCATerm.freeVars_app,
      PartialCombinatoryAlgebra.PCATerm.freeVars_var, Set.mem_union, Set.mem_singleton_iff] at hv
    rcases hv with (rfl | rfl) | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr rfl
  obtain ⟨f, hdom, hspec, hfilt⟩ :=
    PartialCombinatoryAlgebra.PCATerm.combinatory_completeness xs hxs 2 hy t ht
  have hf_mem : f ∈ (PartialCombinatoryAlgebra.filter : Set P) := by
    refine hfilt ?_
    simp [t]
  have hfold_dom : ∀ s x : P, ∃ hfs : (app f s).Dom, (app ((app f s).get hfs) x).Dom := by
    intro s x
    have hfd := hdom ![s, x]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, foldlApp_cons, foldlApp_nil, Part.bind_dom] at hfd
    exact ⟨hfd.1, hfd.2.1⟩
  refine ⟨f, hf_mem, hfold_dom, ?_⟩
  intro s x y hsx hsxy
  let ρ : Fin 3 → P := ![s, x, y]
  have hρx : ∀ i : Fin 2, ρ (xs i) = (![s, x] : Fin 2 → P) i := by
    intro i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have hρy : ρ 2 = y := rfl
  have hfold := hdom ![s, x]
  have ht_eval : t.eval ρ = appPart (app s x) (Part.some y) := by
    simp only [t, PartialCombinatoryAlgebra.PCATerm.eval_app,
      PartialCombinatoryAlgebra.PCATerm.eval_var, ρ]
    change appPart (appPart (Part.some s) (Part.some x)) (Part.some y) = _
    rw [appPart_some_some]
  have ht_dom : (t.eval ρ).Dom := by
    rw [ht_eval]
    exact dom_appPart_iff.mpr ⟨hsx, Part.some_dom y, hsxy⟩
  obtain ⟨happ, hle⟩ := hspec ![s, x] y ρ hρx hρy hfold ht_dom
  obtain ⟨hfs, hfsx⟩ := hfold_dom s x
  have hfold_eq :
      (foldlApp f (List.ofFn ![s, x])).get hfold = (app ((app f s).get hfs) x).get hfsx := by
    refine Part.get_eq_of_mem ?_ hfold
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, foldlApp_cons, foldlApp_nil, Part.mem_bind_iff]
    exact ⟨(app f s).get hfs, Part.get_mem hfs, (app ((app f s).get hfs) x).get hfsx,
      Part.get_mem hfsx, Part.mem_some _⟩
  have ht_eq : (t.eval ρ).get ht_dom = (app ((app s x).get hsx) y).get hsxy := by
    refine Part.get_eq_of_mem ?_ ht_dom
    rw [ht_eval, mem_appPart_iff]
    exact ⟨(app s x).get hsx, Part.get_mem hsx, y, Part.mem_some y, Part.get_mem hsxy⟩
  have happ' : (app ((app ((app f s).get hfs) x).get hfsx) y).Dom := by
    rwa [← hfold_eq]
  refine ⟨hfs, hfsx, happ', ?_⟩
  rw [← ht_eq]
  have hm : (app ((app ((app f s).get hfs) x).get hfsx) y).get happ' ∈
      app ((foldlApp f (List.ofFn ![s, x])).get hfold) y := by
    rw [hfold_eq]; exact Part.get_mem happ'
  exact (le_of_eq (Part.get_eq_of_mem hm happ).symm).trans hle

/-- Binary implication `X → Y := { z : P | ∀ x ∈ X, z x ↓ ∧ z x ∈ Y }` on lower sets of a partial
applicative poset `P`. -/
def pcaDownSetHimp {P : Type u} [PartialApplicativePoset P] (X Y : LowerSet P) :
    LowerSet P where
  carrier := { z : P | ∀ x ∈ X, ∃ h : (app z x).Dom, (app z x).get h ∈ Y }
  lower' := by
    intro z z' hle hz x hx
    obtain ⟨hd, hy⟩ := hz x hx
    exact ⟨app_dom_mono hle le_rfl hd, Y.lower' (app_get_le hle le_rfl hd) hy⟩

@[simp, grind =]
theorem mem_pcaDownSetHimp_iff {P : Type u} [PartialApplicativePoset P]
    {X Y : LowerSet P} {z : P} :
    z ∈ pcaDownSetHimp X Y ↔ ∀ x ∈ X, ∃ h : (app z x).Dom, (app z x).get h ∈ Y :=
  Iff.rfl

/-- Arrow structure on `LowerSet P` over a partial applicative poset `P`. -/
@[expose] def pcaArrowStructure (P : Type u) [PartialApplicativePoset P] :
    ArrowStructure.{u} where
  carrier := LowerSet P
  completeLattice := inferInstance
  himp := pcaDownSetHimp
  himp_anti_left' {_ _ _} h _ hz := by
    rw [SetLike.mem_coe, mem_pcaDownSetHimp_iff] at hz ⊢
    exact fun x hx ↦ hz x (h hx)
  himp_mono_right' {_ _ _} h _ hz := by
    rw [SetLike.mem_coe, mem_pcaDownSetHimp_iff] at hz ⊢
    exact fun x hx ↦ let ⟨hd, hy⟩ := hz x hx; ⟨hd, h hy⟩

@[simp, grind =]
theorem pcaArrowStructure_carrier (P : Type u) [PartialApplicativePoset P] :
    (pcaArrowStructure P).carrier = LowerSet P := by rfl

@[simp, grind =]
theorem pcaArrowStructure_le_iff {P : Type u} [PartialApplicativePoset P] {X Y : LowerSet P} :
    (pcaArrowStructure P).le X Y ↔ X ≤ Y :=
  iff_of_eq (ArrowStructure.le_def (pcaArrowStructure P) X Y)

@[simp, grind =]
theorem pcaArrowStructure_himp {P : Type u} [PartialApplicativePoset P] (X Y : LowerSet P) :
    (pcaArrowStructure P).himp X Y = pcaDownSetHimp X Y := by rfl

@[simp, grind =]
theorem pcaArrowStructure_top (P : Type u) [PartialApplicativePoset P] :
    (pcaArrowStructure P).top = (⊤ : LowerSet P) :=
  ArrowStructure.top_def (pcaArrowStructure P)

@[simp, grind =]
theorem pcaArrowStructure_bot (P : Type u) [PartialApplicativePoset P] :
    (pcaArrowStructure P).bot = (⊥ : LowerSet P) :=
  ArrowStructure.bot_def (pcaArrowStructure P)

@[simp, grind =]
theorem pcaArrowStructure_inf {P : Type u} [PartialApplicativePoset P] (X Y : LowerSet P) :
    (pcaArrowStructure P).inf X Y = X ⊓ Y :=
  ArrowStructure.inf_def (pcaArrowStructure P) X Y

@[simp, grind =]
theorem pcaArrowStructure_sup {P : Type u} [PartialApplicativePoset P] (X Y : LowerSet P) :
    (pcaArrowStructure P).sup X Y = X ⊔ Y :=
  ArrowStructure.sup_def (pcaArrowStructure P) X Y

@[simp]
theorem pcaArrowStructure_sInf {P : Type u} [PartialApplicativePoset P] (B : Set (LowerSet P)) :
    (pcaArrowStructure P).sInf B = InfSet.sInf B :=
  ArrowStructure.sInf_def (pcaArrowStructure P) B

@[simp]
theorem pcaArrowStructure_sSup {P : Type u} [PartialApplicativePoset P] (B : Set (LowerSet P)) :
    (pcaArrowStructure P).sSup B = SupSet.sSup B :=
  ArrowStructure.sSup_def (pcaArrowStructure P) B

@[simp]
theorem pcaArrowStructure_iInf {P : Type u} [PartialApplicativePoset P] {ι : Sort*}
    (f : ι → LowerSet P) : (pcaArrowStructure P).iInf f = iInf f :=
  (ArrowStructure.iInf_eq_sInf (pcaArrowStructure P) f).trans
    (pcaArrowStructure_sInf (Set.range f))

@[simp]
theorem pcaArrowStructure_iSup {P : Type u} [PartialApplicativePoset P] {ι : Sort*}
    (f : ι → LowerSet P) : (pcaArrowStructure P).iSup f = iSup f :=
  (ArrowStructure.iSup_eq_sSup (pcaArrowStructure P) f).trans
    (pcaArrowStructure_sSup (Set.range f))

/-- The PCA downset arrow structure is compatible with arbitrary joins (`{arrowalgfrompcas}`). -/
theorem pcaArrowStructure_isCompatibleWithJoins (P : Type u) [PartialApplicativePoset P] :
    (pcaArrowStructure P).IsCompatibleWithJoins := by
  rw [ArrowStructure.isCompatibleWithJoins_iff]
  intro Y B
  let Y' : LowerSet P := Y
  let B' : Set (LowerSet P) := B
  have hs : (pcaArrowStructure P).sSup B = SupSet.sSup B' := pcaArrowStructure_sSup B'
  have hi : (pcaArrowStructure P).sInf ((fun b ↦ (pcaArrowStructure P).himp b Y) '' B) =
      InfSet.sInf ((fun b ↦ pcaDownSetHimp b Y') '' B') :=
    pcaArrowStructure_sInf _
  have hh : (pcaArrowStructure P).himp ((pcaArrowStructure P).sSup B) Y =
      pcaDownSetHimp (SupSet.sSup B') Y' := by
    rw [hs]; rfl
  rw [hh, hi]
  refine LowerSet.ext (Set.ext fun z ↦ ?_)
  change z ∈ pcaDownSetHimp (SupSet.sSup B') Y' ↔
    z ∈ InfSet.sInf ((fun b ↦ pcaDownSetHimp b Y') '' B')
  rw [mem_pcaDownSetHimp_iff, LowerSet.mem_sInf_iff]
  constructor
  · rintro hz _ ⟨X, hX, rfl⟩
    rw [mem_pcaDownSetHimp_iff]
    intro x hx
    exact hz x (LowerSet.mem_sSup_iff.mpr ⟨X, hX, hx⟩)
  · intro hz x hx
    rw [LowerSet.mem_sSup_iff] at hx
    obtain ⟨X, hX, hxX⟩ := hx
    have hmem := hz (pcaDownSetHimp X Y') ⟨X, hX, rfl⟩
    rw [mem_pcaDownSetHimp_iff] at hmem
    exact hmem x hxX

/-- The PCA downset arrow structure is binary implicative. -/
theorem pcaArrowStructure_isBinaryImplicative (P : Type u) [PartialApplicativePoset P] :
    (pcaArrowStructure P).IsBinaryImplicative := by
  rw [ArrowStructure.isBinaryImplicative_iff]
  intro X Y Z
  let X' : LowerSet P := X
  let Y' : LowerSet P := Y
  let Z' : LowerSet P := Z
  have hinf₁ : (pcaArrowStructure P).inf Y Z = Y' ⊓ Z' := pcaArrowStructure_inf Y' Z'
  have hinf₂ : (pcaArrowStructure P).inf ((pcaArrowStructure P).himp X Y)
      ((pcaArrowStructure P).himp X Z) = pcaDownSetHimp X' Y' ⊓ pcaDownSetHimp X' Z' :=
    pcaArrowStructure_inf _ _
  have hh : (pcaArrowStructure P).himp X ((pcaArrowStructure P).inf Y Z) =
      pcaDownSetHimp X' (Y' ⊓ Z') := by
    rw [hinf₁]; rfl
  rw [hh, hinf₂]
  refine LowerSet.ext (Set.ext fun z ↦ ?_)
  change z ∈ pcaDownSetHimp X' (Y' ⊓ Z') ↔ z ∈ pcaDownSetHimp X' Y' ⊓ pcaDownSetHimp X' Z'
  rw [LowerSet.mem_inf_iff, mem_pcaDownSetHimp_iff, mem_pcaDownSetHimp_iff,
    mem_pcaDownSetHimp_iff]
  constructor
  · intro hz
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨hd, hyz⟩ := hz x hx; exact ⟨hd, hyz.1⟩
    · obtain ⟨hd, hyz⟩ := hz x hx; exact ⟨hd, hyz.2⟩
  · rintro ⟨hz₁, hz₂⟩ x hx
    obtain ⟨hd₁, hy⟩ := hz₁ x hx
    obtain ⟨hd₂, hz⟩ := hz₂ x hx
    exact ⟨hd₁, hy, hz⟩

/-- Separator of lower sets on a PCA `P` intersecting `PartialCombinatoryAlgebra.filter`. -/
def pcaDownSetSep (P : Type u) [PartialCombinatoryAlgebra P] : Set (LowerSet P) :=
  { X : LowerSet P | ∃ x ∈ X, x ∈ (PartialCombinatoryAlgebra.filter : Set P) }

theorem pcaDownSetSep_def (P : Type u) [PartialCombinatoryAlgebra P] :
    pcaDownSetSep P =
      { X : LowerSet P | ∃ x ∈ X, x ∈ (PartialCombinatoryAlgebra.filter : Set P) } := by
  rfl

@[simp, grind =]
theorem mem_pcaDownSetSep_iff {P : Type u} [PartialCombinatoryAlgebra P] {X : LowerSet P} :
    X ∈ pcaDownSetSep P ↔ ∃ x ∈ X, x ∈ (PartialCombinatoryAlgebra.filter : Set P) :=
  Iff.rfl

private lemma kComb_mem_pcaArrowStructure_kComb (P : Type u) [PartialCombinatoryAlgebra P] :
    (PartialCombinatoryAlgebra.kComb : P) ∈
      @id (LowerSet P) (pcaArrowStructure P).kComb := by
  have hk : @id (LowerSet P) (pcaArrowStructure P).kComb =
      ⨅ X : LowerSet P, ⨅ Y : LowerSet P, pcaDownSetHimp X (pcaDownSetHimp Y X) := by
    change (pcaArrowStructure P).kComb = _
    rw [ArrowStructure.kComb_def]
    exact (pcaArrowStructure_iInf (P := P) _).trans (by
      congr 1; funext X; exact pcaArrowStructure_iInf (P := P) _)
  rw [hk, LowerSet.mem_iInf_iff]
  intro X
  rw [LowerSet.mem_iInf_iff]
  intro Y
  rw [mem_pcaDownSetHimp_iff]
  intro x hx
  refine ⟨PartialCombinatoryAlgebra.kComb_dom₁ x, fun y _ ↦ ?_⟩
  refine ⟨PartialCombinatoryAlgebra.kComb_dom₂ x y, ?_⟩
  rwa [PartialCombinatoryAlgebra.kComb_app]

private lemma sComb_mem_pcaArrowStructure_sComb (P : Type u) [PartialCombinatoryAlgebra P] :
    (PartialCombinatoryAlgebra.sComb : P) ∈
      @id (LowerSet P) (pcaArrowStructure P).sComb := by
  have hs : @id (LowerSet P) (pcaArrowStructure P).sComb =
      ⨅ X : LowerSet P, ⨅ Y : LowerSet P, ⨅ Z : LowerSet P,
        pcaDownSetHimp (pcaDownSetHimp X (pcaDownSetHimp Y Z))
          (pcaDownSetHimp (pcaDownSetHimp X Y) (pcaDownSetHimp X Z)) := by
    change (pcaArrowStructure P).sComb = _
    rw [ArrowStructure.sComb_def]
    exact (pcaArrowStructure_iInf (P := P) _).trans (by
      congr 1; funext X
      exact (pcaArrowStructure_iInf (P := P) _).trans (by
        congr 1; funext Y; exact pcaArrowStructure_iInf (P := P) _))
  rw [hs, LowerSet.mem_iInf_iff]
  intro X
  rw [LowerSet.mem_iInf_iff]
  intro Y
  rw [LowerSet.mem_iInf_iff]
  intro Z
  rw [mem_pcaDownSetHimp_iff]
  intro a ha
  refine ⟨PartialCombinatoryAlgebra.sComb_dom₁ a, fun b hb ↦ ?_⟩
  refine ⟨PartialCombinatoryAlgebra.sComb_dom₂ a b, fun c hc ↦ ?_⟩
  obtain ⟨hac, hac_mem⟩ := ha c hc
  obtain ⟨hbc, hbc_mem⟩ := hb c hc
  obtain ⟨habc, habc_mem⟩ := hac_mem _ hbc_mem
  exact ⟨PartialCombinatoryAlgebra.sComb_app_dom hac hbc habc,
    Z.lower' (PartialCombinatoryAlgebra.sComb_app_le hac hbc habc) habc_mem⟩

/-- `pcaDownSetSep P` satisfies the separator axioms on `pcaArrowStructure P`
(`{arrowalgfrompcas}`). -/
theorem isSeparator_pcaDownSetSep (P : Type u) [PartialCombinatoryAlgebra P] :
    (pcaArrowStructure P).IsSeparator (pcaDownSetSep P) := by
  refine (ArrowStructure.isSeparator_iff (pcaArrowStructure P)).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y hX hle
    let X' : LowerSet P := X
    let Y' : LowerSet P := Y
    have hle' : X' ≤ Y' := (pcaArrowStructure_le_iff (P := P)).mp hle
    obtain ⟨x, hxX, hxf⟩ := hX
    have hxX' : x ∈ X' := hxX
    exact ⟨x, hle' hxX', hxf⟩
  · intro X Y hXY hX
    let X' : LowerSet P := X
    let Y' : LowerSet P := Y
    obtain ⟨z, hzXY, hzf⟩ := hXY
    obtain ⟨x, hxX, hxf⟩ := hX
    have hz' : z ∈ pcaDownSetHimp X' Y' := hzXY
    rw [mem_pcaDownSetHimp_iff] at hz'
    have hxX' : x ∈ X' := hxX
    obtain ⟨hd, hy⟩ := hz' x hxX'
    exact ⟨(app z x).get hd, hy, PartialCombinatoryAlgebra.isFilter.app_mem hd hzf hxf⟩
  · exact ⟨PartialCombinatoryAlgebra.kComb, kComb_mem_pcaArrowStructure_kComb P,
      PartialCombinatoryAlgebra.kComb_mem⟩
  · exact ⟨PartialCombinatoryAlgebra.sComb, sComb_mem_pcaArrowStructure_sComb P,
      PartialCombinatoryAlgebra.sComb_mem⟩
  · obtain ⟨f, hff, hdom₂, hspec⟩ := exists_tripleApp_combinator P
    refine ⟨f, ?_, hff⟩
    have ha : @id (LowerSet P) (pcaArrowStructure P).aComb =
        ⨅ X' : LowerSet P,
          ⨅ B' : {B : Set (LowerSet P) // ∀ b ∈ B, ∃ Y Z : LowerSet P, pcaDownSetHimp Y Z = b},
            pcaDownSetHimp (InfSet.sInf ((pcaDownSetHimp X') '' B'.1))
              (pcaDownSetHimp X' (InfSet.sInf B'.1)) := by
      change (pcaArrowStructure P).aComb = _
      rw [ArrowStructure.aComb_def]
      refine (pcaArrowStructure_iInf (P := P) _).trans ?_
      congr 1; funext X'
      refine (pcaArrowStructure_iInf (P := P) _).trans ?_
      congr 1; funext ⟨B', hB'⟩
      let X'' : LowerSet P := X'
      let B'' : Set (LowerSet P) := B'
      have hs₁ : (pcaArrowStructure P).sInf ((pcaArrowStructure P).himp X' '' B') =
          InfSet.sInf ((pcaDownSetHimp X'') '' B'') :=
        pcaArrowStructure_sInf ((pcaDownSetHimp X'') '' B'')
      have hs₂ : (pcaArrowStructure P).sInf B' = InfSet.sInf B'' :=
        pcaArrowStructure_sInf B''
      change pcaDownSetHimp ((pcaArrowStructure P).sInf ((pcaArrowStructure P).himp X' '' B'))
          (pcaDownSetHimp X'' ((pcaArrowStructure P).sInf B')) = _
      rw [hs₁, hs₂]
    change f ∈ @id (LowerSet P) (pcaArrowStructure P).aComb
    rw [ha, LowerSet.mem_iInf_iff]
    intro X
    rw [LowerSet.mem_iInf_iff]
    intro ⟨B, hB⟩
    rw [mem_pcaDownSetHimp_iff]
    intro s hs
    obtain ⟨hfs, _⟩ := hdom₂ s PartialCombinatoryAlgebra.kComb
    refine ⟨hfs, ?_⟩
    rw [mem_pcaDownSetHimp_iff]
    intro x hx
    obtain ⟨_, hfsx⟩ := hdom₂ s x
    refine ⟨hfsx, ?_⟩
    rw [LowerSet.mem_sInf_iff]
    intro b hb
    obtain ⟨Y, Z, rfl⟩ := hB b hb
    rw [LowerSet.mem_sInf_iff] at hs
    have hs_mem : s ∈ pcaDownSetHimp X (pcaDownSetHimp Y Z) :=
      hs _ ⟨pcaDownSetHimp Y Z, hb, rfl⟩
    rw [mem_pcaDownSetHimp_iff] at hs_mem
    obtain ⟨hsx, hsx_mem⟩ := hs_mem x hx
    rw [mem_pcaDownSetHimp_iff] at hsx_mem ⊢
    intro y hy
    obtain ⟨hsxy, hz⟩ := hsx_mem y hy
    obtain ⟨_, _, happ, hle⟩ := hspec s x y hsx hsxy
    exact ⟨happ, Z.lower' hle hz⟩

/-- Arrow algebra of lower sets over a partial combinatory algebra `P` (`{arrowalgfrompcas}`). -/
@[expose] def pcaArrowAlgebra (P : Type u) [PartialCombinatoryAlgebra P] : ArrowAlgebra.{u} where
  toArrowStructure := pcaArrowStructure P
  sep := pcaDownSetSep P
  isSeparator' := isSeparator_pcaDownSetSep P

@[simp, grind =]
theorem pcaArrowAlgebra_toArrowStructure (P : Type u) [PartialCombinatoryAlgebra P] :
    (pcaArrowAlgebra P).toArrowStructure = pcaArrowStructure P := by rfl

theorem pcaArrowAlgebra_carrier (P : Type u) [PartialCombinatoryAlgebra P] :
    (pcaArrowAlgebra P).carrier = LowerSet P := by rfl

@[simp, grind =]
theorem pcaArrowAlgebra_sep (P : Type u) [PartialCombinatoryAlgebra P] :
    (pcaArrowAlgebra P).sep = pcaDownSetSep P := by rfl

/-- When `P` is a total partial applicative poset, `pcaDownSetHimp` distributes over arbitrary
infima (`{impalgfromtcas}`). -/
theorem pcaDownSetHimp_sInf {P : Type u} [PartialApplicativePoset P]
    (htot : PartialApplicativePoset.IsTotal P) (X : LowerSet P) (B : Set (LowerSet P)) :
    (pcaArrowStructure P).himp X ((pcaArrowStructure P).sInf B) =
      (pcaArrowStructure P).sInf (((pcaArrowStructure P).himp X) '' B) := by
  have hs₁ : (pcaArrowStructure P).sInf B = InfSet.sInf B := pcaArrowStructure_sInf B
  have hs₂ : (pcaArrowStructure P).sInf (((pcaArrowStructure P).himp X) '' B) =
      InfSet.sInf ((pcaDownSetHimp X) '' B) := pcaArrowStructure_sInf _
  have hh : (pcaArrowStructure P).himp X ((pcaArrowStructure P).sInf B) =
      pcaDownSetHimp X (InfSet.sInf B) := by rw [hs₁]; rfl
  rw [hh, hs₂]
  refine LowerSet.ext (Set.ext fun z ↦ ?_)
  simp only [SetLike.mem_coe, mem_pcaDownSetHimp_iff, LowerSet.mem_sInf_iff]
  constructor
  · rintro hz _ ⟨b, hb, rfl⟩ x hx
    obtain ⟨hd, hmem⟩ := hz x hx
    exact ⟨hd, hmem b hb⟩
  · intro hz x hx
    rw [PartialApplicativePoset.isTotal_iff] at htot
    refine ⟨htot z x, fun b hb ↦ ?_⟩
    obtain ⟨_, hmem⟩ := hz (pcaDownSetHimp X b) ⟨b, hb, rfl⟩ x hx
    exact hmem

/-- Implicative structure on `LowerSet P` over a total PCA `P` (`{impalgfromtcas}`). -/
@[expose] def totalPCAImplicativeStructure (P : Type u) [PartialCombinatoryAlgebra P]
    (htot : PartialApplicativePoset.IsTotal P) : ImplicativeStructure.{u} where
  toArrowStructure := pcaArrowStructure P
  himp_sInf' X B := by
    rw [← ArrowStructure.sInf_def (pcaArrowStructure P) B,
      ← ArrowStructure.sInf_def (pcaArrowStructure P)]
    exact pcaDownSetHimp_sInf htot X B

theorem isImplicativeSeparator_pcaDownSetSep (P : Type u) [PartialCombinatoryAlgebra P]
    (htot : PartialApplicativePoset.IsTotal P) :
    (totalPCAImplicativeStructure P htot).IsImplicativeSeparator (pcaDownSetSep P) := by
  have hs :=
    (ArrowStructure.isSeparator_iff (pcaArrowStructure P)).mp (isSeparator_pcaDownSetSep P)
  exact (ImplicativeStructure.isImplicativeSeparator_iff
    (totalPCAImplicativeStructure P htot)).mpr ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

/-- Implicative algebra on `LowerSet P` over a total PCA `P` (`{impalgfromtcas}`). -/
@[expose] def totalPCAImplicativeAlgebra (P : Type u) [PartialCombinatoryAlgebra P]
    (htot : PartialApplicativePoset.IsTotal P) : ImplicativeAlgebra.{u} where
  toImplicativeStructure := totalPCAImplicativeStructure P htot
  sep := pcaDownSetSep P
  isImplicativeSeparator' := isImplicativeSeparator_pcaDownSetSep P htot

@[simp]
theorem totalPCAImplicativeAlgebra_toArrowAlgebra (P : Type u) [PartialCombinatoryAlgebra P]
    (htot : PartialApplicativePoset.IsTotal P) :
    (totalPCAImplicativeAlgebra P htot).toArrowAlgebra = pcaArrowAlgebra P := by rfl

/-- Implicative structure induced on `LowerSet (DiscretePoset A)` by a total
`CombinatoryAlgebra A` (`{impalgfromtcas}`). -/
@[expose] def totalCAImplicativeStructure (A : Type u) [CombinatoryAlgebra A] :
    ImplicativeStructure.{u} :=
  totalPCAImplicativeStructure (DiscretePoset A)
    (PartialCombinatoryAlgebra.ofCombinatoryAlgebra_isTotal A)

/-- Implicative algebra induced on `LowerSet (DiscretePoset A)` by a total `CombinatoryAlgebra A`
(`{impalgfromtcas}`). -/
@[expose] def totalCAImplicativeAlgebra (A : Type u) [CombinatoryAlgebra A] :
    ImplicativeAlgebra.{u} :=
  totalPCAImplicativeAlgebra (DiscretePoset A)
    (PartialCombinatoryAlgebra.ofCombinatoryAlgebra_isTotal A)

end PCADownSets

/-! ### Section 2: PERs over a PCA (`{PERsasanarrowalgebra}`) -/

/-- A downward-closed partial equivalence relation (PER) on a partial order `P`. -/
@[ext]
structure PER (P : Type u) [PartialOrder P] : Type u where
  /-- Underlying downward-closed binary relation in `LowerSet (P × P)`. -/
  toLowerSet : LowerSet (P × P)
  /-- Symmetry of the relation. -/
  symm' : ∀ {a b : P}, (a, b) ∈ toLowerSet → (b, a) ∈ toLowerSet
  /-- Transitivity of the relation. -/
  trans' : ∀ {a b c : P}, (a, b) ∈ toLowerSet → (b, c) ∈ toLowerSet → (a, c) ∈ toLowerSet

namespace PER

section Basic
variable {P : Type u} [PartialOrder P]

instance instSetLike : SetLike (PER P) (P × P) where
  coe R := (R.toLowerSet : Set (P × P))
  coe_injective R S h := by
    cases R; cases S; congr
    exact SetLike.coe_injective h

@[simp, grind =]
theorem mem_toLowerSet_iff {R : PER P} {p : P × P} : p ∈ R.toLowerSet ↔ p ∈ R :=
  Iff.rfl

@[simp]
theorem coe_toLowerSet (R : PER P) : (R.toLowerSet : Set (P × P)) = (R : Set (P × P)) :=
  rfl

theorem lower (R : PER P) : IsLowerSet (R : Set (P × P)) :=
  R.toLowerSet.lower

theorem mem_of_le {R : PER P} {a a' b b' : P} (ha : a' ≤ a) (hb : b' ≤ b) (h : (a, b) ∈ R) :
    (a', b') ∈ R :=
  R.toLowerSet.lower' (show (a', b') ≤ (a, b) from ⟨ha, hb⟩) h

theorem symm (R : PER P) {a b : P} (h : (a, b) ∈ R) : (b, a) ∈ R :=
  R.symm' h

theorem trans (R : PER P) {a b c : P} (h₁ : (a, b) ∈ R) (h₂ : (b, c) ∈ R) : (a, c) ∈ R :=
  R.trans' h₁ h₂

instance instLE : LE (PER P) where
  le R S := R.toLowerSet ≤ S.toLowerSet

theorem le_iff {R S : PER P} : R ≤ S ↔ ∀ p ∈ R, p ∈ S :=
  Iff.rfl

instance instTop : Top (PER P) where
  top :=
    { toLowerSet := ⊤
      symm' := fun _ ↦ trivial
      trans' := fun _ _ ↦ trivial }

instance instBot : Bot (PER P) where
  bot :=
    { toLowerSet := ⊥
      symm' := fun h ↦ False.elim h
      trans' := fun h _ ↦ False.elim h }

instance instMin : Min (PER P) where
  min R S :=
    { toLowerSet := R.toLowerSet ⊓ S.toLowerSet
      symm' := fun ⟨h₁, h₂⟩ ↦ ⟨R.symm h₁, S.symm h₂⟩
      trans' := fun ⟨h₁, h₂⟩ ⟨k₁, k₂⟩ ↦ ⟨R.trans h₁ k₁, S.trans h₂ k₂⟩ }

instance instInfSet : InfSet (PER P) where
  sInf B :=
    { toLowerSet := InfSet.sInf (PER.toLowerSet '' B)
      symm' := fun {a b} h ↦ by
        simp only [LowerSet.mem_sInf_iff, Set.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂] at h ⊢
        exact fun R hR ↦ R.symm (h R hR)
      trans' := fun {a b c} h₁ h₂ ↦ by
        simp only [LowerSet.mem_sInf_iff, Set.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂] at h₁ h₂ ⊢
        exact fun R hR ↦ R.trans (h₁ R hR) (h₂ R hR) }

instance instSupSet : SupSet (PER P) where
  sSup B :=
    { toLowerSet :=
        { carrier :=
            { p : P × P | Relation.TransGen (fun x y : P ↦ ∃ R ∈ B, (x, y) ∈ R) p.1 p.2 }
          lower' := fun ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩ hp ↦ by
            change Relation.TransGen (fun x y : P ↦ ∃ R ∈ B, (x, y) ∈ R) a b at hp
            change Relation.TransGen (fun x y : P ↦ ∃ R ∈ B, (x, y) ∈ R) a' b'
            have h₁ : Relation.TransGen (fun x y : P ↦ ∃ R ∈ B, (x, y) ∈ R) a' b := by
              induction hp using Relation.TransGen.head_induction_on with
              | single hR =>
                obtain ⟨R, hRB, hmem⟩ := hR
                exact Relation.TransGen.single ⟨R, hRB, R.mem_of_le ha le_rfl hmem⟩
              | head hR hrest _ =>
                obtain ⟨R, hRB, hmem⟩ := hR
                exact Relation.TransGen.head ⟨R, hRB, R.mem_of_le ha le_rfl hmem⟩ hrest
            cases h₁ with
            | single hR =>
              obtain ⟨R, hRB, hmem⟩ := hR
              exact Relation.TransGen.single ⟨R, hRB, R.mem_of_le le_rfl hb hmem⟩
            | tail hrest hR =>
              obtain ⟨R, hRB, hmem⟩ := hR
              exact Relation.TransGen.tail hrest ⟨R, hRB, R.mem_of_le le_rfl hb hmem⟩ }
      symm' := fun {a b} h ↦ by
        change Relation.TransGen (fun x y : P ↦ ∃ R ∈ B, (x, y) ∈ R) a b at h
        change Relation.TransGen (fun x y : P ↦ ∃ R ∈ B, (x, y) ∈ R) b a
        induction h with
        | single hR =>
          obtain ⟨R, hRB, hmem⟩ := hR
          exact Relation.TransGen.single ⟨R, hRB, R.symm hmem⟩
        | tail _ hR ih =>
          obtain ⟨R, hRB, hmem⟩ := hR
          exact Relation.TransGen.head ⟨R, hRB, R.symm hmem⟩ ih
      trans' := fun h₁ h₂ ↦ Relation.TransGen.trans h₁ h₂ }

instance instMax : Max (PER P) where
  max R S := sSup {R, S}

instance instCompleteLattice : CompleteLattice (PER P) where
  le := (· ≤ ·)
  le_refl R := _root_.le_refl R.toLowerSet
  le_trans _ _ _ h₁ h₂ _ hp := h₂ (h₁ hp)
  le_antisymm _ _ h₁ h₂ := PER.ext (_root_.le_antisymm h₁ h₂)
  sup := (· ⊔ ·)
  le_sup_left R S := fun ⟨a, b⟩ h ↦ by
    change Relation.TransGen (fun x y : P ↦ ∃ U ∈ ({R, S} : Set (PER P)), (x, y) ∈ U) a b
    exact Relation.TransGen.single ⟨R, Or.inl rfl, h⟩
  le_sup_right R S := fun ⟨a, b⟩ h ↦ by
    change Relation.TransGen (fun x y : P ↦ ∃ U ∈ ({R, S} : Set (PER P)), (x, y) ∈ U) a b
    exact Relation.TransGen.single ⟨S, Or.inr rfl, h⟩
  sup_le R S T hRT hST := fun ⟨a, b⟩ hp ↦ by
    change Relation.TransGen (fun x y : P ↦ ∃ U ∈ ({R, S} : Set (PER P)), (x, y) ∈ U) a b at hp
    induction hp with
    | single hU =>
      obtain ⟨U, rfl | rfl, hmem⟩ := hU
      · exact hRT hmem
      · exact hST hmem
    | tail _ hU ih =>
      obtain ⟨U, rfl | rfl, hmem⟩ := hU
      · exact T.trans ih (hRT hmem)
      · exact T.trans ih (hST hmem)
  inf := (· ⊓ ·)
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤
  le_top _ _ _ := trivial
  bot := ⊥
  bot_le _ _ h := False.elim h
  sSup := sSup
  isLUB_sSup B :=
    ⟨fun R hR ⟨a, b⟩ hp ↦ by
      change Relation.TransGen (fun x y : P ↦ ∃ U ∈ B, (x, y) ∈ U) a b
      exact Relation.TransGen.single ⟨R, hR, hp⟩,
    fun T hT ⟨a, b⟩ hp ↦ by
      change Relation.TransGen (fun x y : P ↦ ∃ R ∈ B, (x, y) ∈ R) a b at hp
      induction hp with
      | single hR =>
        obtain ⟨R, hRB, hmem⟩ := hR
        exact hT hRB hmem
      | tail _ hR ih =>
        obtain ⟨R, hRB, hmem⟩ := hR
        exact T.trans ih (hT hRB hmem)⟩
  sInf := sInf
  isGLB_sInf B :=
    ⟨fun R hR _ hp ↦ by
      change _ ∈ InfSet.sInf (PER.toLowerSet '' B) at hp
      rw [LowerSet.mem_sInf_iff] at hp
      exact hp R.toLowerSet ⟨R, hR, rfl⟩,
    fun T hT _ hp ↦ by
      change _ ∈ InfSet.sInf (PER.toLowerSet '' B)
      rw [LowerSet.mem_sInf_iff]
      rintro _ ⟨R, hR, rfl⟩
      exact hT hR hp⟩

@[simp]
theorem mem_top {p : P × P} : p ∈ (⊤ : PER P) := trivial

@[simp]
theorem notMem_bot {p : P × P} : p ∉ (⊥ : PER P) := id

@[simp]
theorem mem_inf_iff {R S : PER P} {p : P × P} : p ∈ R ⊓ S ↔ p ∈ R ∧ p ∈ S := Iff.rfl

@[simp]
theorem mem_sInf_iff {B : Set (PER P)} {p : P × P} : p ∈ sInf B ↔ ∀ R ∈ B, p ∈ R := by
  change p ∈ InfSet.sInf (PER.toLowerSet '' B) ↔ _
  simp [LowerSet.mem_sInf_iff]

@[simp]
theorem mem_sSup_iff {B : Set (PER P)} {p : P × P} :
    p ∈ sSup B ↔ Relation.TransGen (fun x y : P ↦ ∃ R ∈ B, (x, y) ∈ R) p.1 p.2 :=
  Iff.rfl

@[simp]
theorem mem_iInf_iff {ι : Sort*} {f : ι → PER P} {p : P × P} :
    p ∈ iInf f ↔ ∀ i, p ∈ f i := by
  change p ∈ sInf (Set.range f) ↔ _
  simp

end Basic

end PER

section PERArrow

/-- Implication `R → S` on downward-closed PERs over a partial applicative poset `P`
(`{PERsasanarrowalgebra}`). -/
def perHimp {P : Type u} [PartialApplicativePoset P] (R S : PER P) : PER P where
  toLowerSet :=
    { carrier :=
        { p : P × P | ∀ y y' : P, (y, y') ∈ R →
          ∃ h₁ : (app p.1 y).Dom, ∃ h₂ : (app p.2 y').Dom,
            ((app p.1 y).get h₁, (app p.2 y').get h₂) ∈ S }
      lower' := by
        rintro ⟨x, x'⟩ ⟨x₁, x₁'⟩ hle hx y y' hy
        obtain ⟨h₁, h₂, hS⟩ := hx y y' hy
        exact ⟨app_dom_mono hle.1 le_rfl h₁, app_dom_mono hle.2 le_rfl h₂,
          S.mem_of_le (app_get_le hle.1 le_rfl h₁) (app_get_le hle.2 le_rfl h₂) hS⟩ }
  symm' := by
    rintro x x' hx y y' hy
    obtain ⟨h₁, h₂, hS⟩ := hx y' y (R.symm hy)
    exact ⟨h₂, h₁, S.symm hS⟩
  trans' := by
    rintro x x' x'' hx₁ hx₂ y y' hy
    obtain ⟨h₁, h₂, hS₁⟩ := hx₁ y y' hy
    obtain ⟨h₂', h₃, hS₂⟩ := hx₂ y' y' (R.trans (R.symm hy) hy)
    exact ⟨h₁, h₃, S.trans hS₁ hS₂⟩

@[simp, grind =]
theorem mem_perHimp_iff {P : Type u} [PartialApplicativePoset P] {R S : PER P} {p : P × P} :
    p ∈ perHimp R S ↔ ∀ y y' : P, (y, y') ∈ R →
      ∃ h₁ : (app p.1 y).Dom, ∃ h₂ : (app p.2 y').Dom,
        ((app p.1 y).get h₁, (app p.2 y').get h₂) ∈ S :=
  Iff.rfl

/-- Arrow structure on `PER P` over a partial applicative poset `P` (`{PERsasanarrowalgebra}`). -/
@[expose] def perArrowStructure (P : Type u) [PartialApplicativePoset P] :
    ArrowStructure.{u} where
  carrier := PER P
  completeLattice := inferInstance
  himp := perHimp
  himp_anti_left' {_ _ _} h _ hx := by
    rw [SetLike.mem_coe, PER.mem_toLowerSet_iff, mem_perHimp_iff] at hx ⊢
    exact fun y y' hy ↦ hx y y' (h hy)
  himp_mono_right' {_ _ _} h _ hx := by
    rw [SetLike.mem_coe, PER.mem_toLowerSet_iff, mem_perHimp_iff] at hx ⊢
    exact fun y y' hy ↦ let ⟨h₁, h₂, hS⟩ := hx y y' hy; ⟨h₁, h₂, h hS⟩

@[simp, grind =]
theorem perArrowStructure_carrier (P : Type u) [PartialApplicativePoset P] :
    (perArrowStructure P).carrier = PER P := by rfl

@[simp, grind =]
theorem perArrowStructure_le_iff {P : Type u} [PartialApplicativePoset P] {R S : PER P} :
    (perArrowStructure P).le R S ↔ R ≤ S :=
  iff_of_eq (ArrowStructure.le_def (perArrowStructure P) R S)

@[simp, grind =]
theorem perArrowStructure_himp {P : Type u} [PartialApplicativePoset P] (R S : PER P) :
    (perArrowStructure P).himp R S = perHimp R S := by rfl

@[simp, grind =]
theorem perArrowStructure_top (P : Type u) [PartialApplicativePoset P] :
    (perArrowStructure P).top = (⊤ : PER P) :=
  ArrowStructure.top_def (perArrowStructure P)

@[simp, grind =]
theorem perArrowStructure_bot (P : Type u) [PartialApplicativePoset P] :
    (perArrowStructure P).bot = (⊥ : PER P) :=
  ArrowStructure.bot_def (perArrowStructure P)

@[simp, grind =]
theorem perArrowStructure_inf {P : Type u} [PartialApplicativePoset P] (R S : PER P) :
    (perArrowStructure P).inf R S = R ⊓ S :=
  ArrowStructure.inf_def (perArrowStructure P) R S

@[simp, grind =]
theorem perArrowStructure_sup {P : Type u} [PartialApplicativePoset P] (R S : PER P) :
    (perArrowStructure P).sup R S = R ⊔ S :=
  ArrowStructure.sup_def (perArrowStructure P) R S

@[simp]
theorem perArrowStructure_sInf {P : Type u} [PartialApplicativePoset P] (B : Set (PER P)) :
    (perArrowStructure P).sInf B = InfSet.sInf B :=
  ArrowStructure.sInf_def (perArrowStructure P) B

@[simp]
theorem perArrowStructure_sSup {P : Type u} [PartialApplicativePoset P] (B : Set (PER P)) :
    (perArrowStructure P).sSup B = SupSet.sSup B :=
  ArrowStructure.sSup_def (perArrowStructure P) B

@[simp]
theorem perArrowStructure_iInf {P : Type u} [PartialApplicativePoset P] {ι : Sort*}
    (f : ι → PER P) : (perArrowStructure P).iInf f = iInf f :=
  (ArrowStructure.iInf_eq_sInf (perArrowStructure P) f).trans
    (perArrowStructure_sInf (Set.range f))

@[simp]
theorem perArrowStructure_iSup {P : Type u} [PartialApplicativePoset P] {ι : Sort*}
    (f : ι → PER P) : (perArrowStructure P).iSup f = iSup f :=
  (ArrowStructure.iSup_eq_sSup (perArrowStructure P) f).trans
    (perArrowStructure_sSup (Set.range f))

/-- The PER arrow structure is compatible with arbitrary joins (`{PERsasanarrowalgebra}`). -/
theorem perArrowStructure_isCompatibleWithJoins (P : Type u) [PartialApplicativePoset P] :
    (perArrowStructure P).IsCompatibleWithJoins := by
  rw [ArrowStructure.isCompatibleWithJoins_iff]
  intro S B
  let S' : PER P := S
  let B' : Set (PER P) := B
  have hs : (perArrowStructure P).sSup B = SupSet.sSup B' := perArrowStructure_sSup B'
  have hi : (perArrowStructure P).sInf ((fun b ↦ (perArrowStructure P).himp b S) '' B) =
      InfSet.sInf ((fun b ↦ perHimp b S') '' B') :=
    perArrowStructure_sInf ((fun b ↦ perHimp b S') '' B')
  have hh : (perArrowStructure P).himp ((perArrowStructure P).sSup B) S =
      perHimp (SupSet.sSup B') S' := by
    rw [hs]; rfl
  rw [hh, hi]
  change perHimp (SupSet.sSup B') S' = InfSet.sInf ((fun b ↦ perHimp b S') '' B')
  apply _root_.le_antisymm
  · refine _root_.le_sInf ?_
    rintro _ ⟨R, hR, rfl⟩
    intro ⟨x, x'⟩ hx
    change (x, x') ∈ perHimp (SupSet.sSup B') S' at hx
    change (x, x') ∈ perHimp R S'
    rw [mem_perHimp_iff] at hx ⊢
    exact fun a a' ha ↦ hx a a' (_root_.le_sSup hR ha)
  · rintro ⟨x, x'⟩ hx
    change (x, x') ∈ InfSet.sInf ((fun b ↦ perHimp b S') '' B') at hx
    change (x, x') ∈ perHimp (SupSet.sSup B') S'
    simp only [PER.mem_sInf_iff, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at hx
    have hdiag : ∀ R ∈ B', (x', x') ∈ perHimp R S' := fun R hR ↦
      (perHimp R S').trans ((perHimp R S').symm (hx R hR)) (hx R hR)
    rw [mem_perHimp_iff]
    intro a a' ha
    rw [PER.mem_sSup_iff] at ha
    dsimp only at ha ⊢
    induction ha with
    | single hR =>
      obtain ⟨R, hRB, hmem⟩ := hR
      exact (mem_perHimp_iff.mp (hx R hRB)) _ _ hmem
    | @tail c a' _ hca' ih =>
      obtain ⟨hxa, hxc, hS₁⟩ := ih
      obtain ⟨R, hRB, hmem⟩ := hca'
      obtain ⟨_, hx'a', hS₂⟩ := (mem_perHimp_iff.mp (hdiag R hRB)) c a' hmem
      exact ⟨hxa, hx'a', S'.trans hS₁ hS₂⟩

/-- The PER arrow structure is binary implicative. -/
theorem perArrowStructure_isBinaryImplicative (P : Type u) [PartialApplicativePoset P] :
    (perArrowStructure P).IsBinaryImplicative := by
  rw [ArrowStructure.isBinaryImplicative_iff]
  intro R S T
  let R' : PER P := R
  let S' : PER P := S
  let T' : PER P := T
  have hinf₁ : (perArrowStructure P).inf S T = S' ⊓ T' := perArrowStructure_inf S' T'
  have hinf₂ : (perArrowStructure P).inf ((perArrowStructure P).himp R S)
      ((perArrowStructure P).himp R T) = perHimp R' S' ⊓ perHimp R' T' :=
    perArrowStructure_inf (perHimp R' S') (perHimp R' T')
  have hh : (perArrowStructure P).himp R ((perArrowStructure P).inf S T) =
      perHimp R' (S' ⊓ T') := by
    rw [hinf₁]; rfl
  rw [hh, hinf₂]
  refine PER.ext (LowerSet.ext (Set.ext fun ⟨x, x'⟩ ↦ ?_))
  change (x, x') ∈ perHimp R' (S' ⊓ T') ↔ (x, x') ∈ perHimp R' S' ⊓ perHimp R' T'
  rw [PER.mem_inf_iff, mem_perHimp_iff, mem_perHimp_iff, mem_perHimp_iff]
  constructor
  · intro hx
    refine ⟨fun y y' hy ↦ ?_, fun y y' hy ↦ ?_⟩
    · obtain ⟨h₁, h₂, hST⟩ := hx y y' hy; exact ⟨h₁, h₂, hST.1⟩
    · obtain ⟨h₁, h₂, hST⟩ := hx y y' hy; exact ⟨h₁, h₂, hST.2⟩
  · rintro ⟨hx₁, hx₂⟩ y y' hy
    obtain ⟨h₁, h₂, hS⟩ := hx₁ y y' hy
    obtain ⟨_, _, hT⟩ := hx₂ y y' hy
    exact ⟨h₁, h₂, hS, hT⟩

/-- Separator of PERs over a PCA `P` containing a pair of filter elements
(`{PERsasanarrowalgebra}`). -/
def perSep (P : Type u) [PartialCombinatoryAlgebra P] : Set (PER P) :=
  { R : PER P | ∃ x y : P, x ∈ (PartialCombinatoryAlgebra.filter : Set P) ∧
    y ∈ (PartialCombinatoryAlgebra.filter : Set P) ∧ (x, y) ∈ R }

theorem perSep_def (P : Type u) [PartialCombinatoryAlgebra P] :
    perSep P = { R : PER P | ∃ x y : P, x ∈ (PartialCombinatoryAlgebra.filter : Set P) ∧
      y ∈ (PartialCombinatoryAlgebra.filter : Set P) ∧ (x, y) ∈ R } := by
  rfl

@[simp, grind =]
theorem mem_perSep_iff {P : Type u} [PartialCombinatoryAlgebra P] {R : PER P} :
    R ∈ perSep P ↔ ∃ x y : P, x ∈ (PartialCombinatoryAlgebra.filter : Set P) ∧
      y ∈ (PartialCombinatoryAlgebra.filter : Set P) ∧ (x, y) ∈ R :=
  Iff.rfl

theorem mem_perSep_iff_diag {P : Type u} [PartialCombinatoryAlgebra P] {R : PER P} :
    R ∈ perSep P ↔ ∃ x : P, x ∈ (PartialCombinatoryAlgebra.filter : Set P) ∧ (x, x) ∈ R :=
  ⟨fun ⟨x, _, hxf, _, hxy⟩ ↦ ⟨x, hxf, R.trans hxy (R.symm hxy)⟩,
    fun ⟨x, hxf, hxx⟩ ↦ ⟨x, x, hxf, hxf, hxx⟩⟩

private lemma kComb_diag_mem_perArrowStructure_kComb (P : Type u) [PartialCombinatoryAlgebra P] :
    (PartialCombinatoryAlgebra.kComb, PartialCombinatoryAlgebra.kComb) ∈
      @id (PER P) (perArrowStructure P).kComb := by
  have hk : @id (PER P) (perArrowStructure P).kComb =
      ⨅ R : PER P, ⨅ S : PER P, perHimp R (perHimp S R) := by
    change (perArrowStructure P).kComb = _
    rw [ArrowStructure.kComb_def]
    exact (perArrowStructure_iInf (P := P) _).trans (by
      congr 1; funext R; exact perArrowStructure_iInf (P := P) _)
  rw [hk, PER.mem_iInf_iff]
  intro R
  rw [PER.mem_iInf_iff]
  intro S
  rw [mem_perHimp_iff]
  intro y y' hy
  refine ⟨PartialCombinatoryAlgebra.kComb_dom₁ y, PartialCombinatoryAlgebra.kComb_dom₁ y',
    fun z z' _ ↦ ?_⟩
  refine ⟨PartialCombinatoryAlgebra.kComb_dom₂ y z, PartialCombinatoryAlgebra.kComb_dom₂ y' z', ?_⟩
  rwa [PartialCombinatoryAlgebra.kComb_app, PartialCombinatoryAlgebra.kComb_app]

private lemma sComb_diag_mem_perArrowStructure_sComb (P : Type u) [PartialCombinatoryAlgebra P] :
    (PartialCombinatoryAlgebra.sComb, PartialCombinatoryAlgebra.sComb) ∈
      @id (PER P) (perArrowStructure P).sComb := by
  have hs : @id (PER P) (perArrowStructure P).sComb =
      ⨅ R : PER P, ⨅ S : PER P, ⨅ T : PER P,
        perHimp (perHimp R (perHimp S T)) (perHimp (perHimp R S) (perHimp R T)) := by
    change (perArrowStructure P).sComb = _
    rw [ArrowStructure.sComb_def]
    exact (perArrowStructure_iInf (P := P) _).trans (by
      congr 1; funext R
      exact (perArrowStructure_iInf (P := P) _).trans (by
        congr 1; funext S; exact perArrowStructure_iInf (P := P) _))
  rw [hs, PER.mem_iInf_iff]
  intro R
  rw [PER.mem_iInf_iff]
  intro S
  rw [PER.mem_iInf_iff]
  intro T
  rw [mem_perHimp_iff]
  intro a a' ha
  refine ⟨PartialCombinatoryAlgebra.sComb_dom₁ a, PartialCombinatoryAlgebra.sComb_dom₁ a',
    fun b b' hb ↦ ?_⟩
  refine ⟨PartialCombinatoryAlgebra.sComb_dom₂ a b, PartialCombinatoryAlgebra.sComb_dom₂ a' b',
    fun c c' hc ↦ ?_⟩
  obtain ⟨hac, hac', hac_mem⟩ := ha c c' hc
  obtain ⟨hbc, hbc', hbc_mem⟩ := hb c c' hc
  obtain ⟨habc, habc', hT⟩ := hac_mem _ _ hbc_mem
  exact ⟨PartialCombinatoryAlgebra.sComb_app_dom hac hbc habc,
    PartialCombinatoryAlgebra.sComb_app_dom hac' hbc' habc',
    T.mem_of_le (PartialCombinatoryAlgebra.sComb_app_le hac hbc habc)
      (PartialCombinatoryAlgebra.sComb_app_le hac' hbc' habc') hT⟩

/-- `perSep P` satisfies the separator axioms on `perArrowStructure P`
(`{PERsasanarrowalgebra}`). -/
theorem isSeparator_perSep (P : Type u) [PartialCombinatoryAlgebra P] :
    (perArrowStructure P).IsSeparator (perSep P) := by
  refine (ArrowStructure.isSeparator_iff (perArrowStructure P)).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R S hR hle
    let R' : PER P := R
    let S' : PER P := S
    have hle' : R' ≤ S' := (perArrowStructure_le_iff (P := P)).mp hle
    obtain ⟨x, y, hxf, hyf, hxy⟩ := hR
    have hxy' : (x, y) ∈ R' := hxy
    exact ⟨x, y, hxf, hyf, hle' hxy'⟩
  · intro R S hRS hR
    let R' : PER P := R
    let S' : PER P := S
    obtain ⟨x, x', hxf, hx'f, hxx'⟩ := hRS
    obtain ⟨y, y', hyf, hy'f, hyy'⟩ := hR
    have hx' : (x, x') ∈ perHimp R' S' := hxx'
    rw [mem_perHimp_iff] at hx'
    have hyy'' : (y, y') ∈ R' := hyy'
    obtain ⟨h₁, h₂, hS⟩ := hx' y y' hyy''
    exact ⟨(app x y).get h₁, (app x' y').get h₂,
      PartialCombinatoryAlgebra.isFilter.app_mem h₁ hxf hyf,
      PartialCombinatoryAlgebra.isFilter.app_mem h₂ hx'f hy'f, hS⟩
  · exact mem_perSep_iff_diag.mpr ⟨PartialCombinatoryAlgebra.kComb,
      PartialCombinatoryAlgebra.kComb_mem, kComb_diag_mem_perArrowStructure_kComb P⟩
  · exact mem_perSep_iff_diag.mpr ⟨PartialCombinatoryAlgebra.sComb,
      PartialCombinatoryAlgebra.sComb_mem, sComb_diag_mem_perArrowStructure_sComb P⟩
  · obtain ⟨f, hff, hdom₂, hspec⟩ := exists_tripleApp_combinator P
    refine mem_perSep_iff_diag.mpr ⟨f, hff, ?_⟩
    have ha : @id (PER P) (perArrowStructure P).aComb =
        ⨅ X' : PER P,
          ⨅ B' : {B : Set (PER P) // ∀ b ∈ B, ∃ Y Z : PER P, perHimp Y Z = b},
            perHimp (InfSet.sInf ((perHimp X') '' B'.1)) (perHimp X' (InfSet.sInf B'.1)) := by
      change (perArrowStructure P).aComb = _
      rw [ArrowStructure.aComb_def]
      refine (perArrowStructure_iInf (P := P) _).trans ?_
      congr 1; funext X'
      refine (perArrowStructure_iInf (P := P) _).trans ?_
      congr 1; funext ⟨B', hB'⟩
      let X'' : PER P := X'
      let B'' : Set (PER P) := B'
      have hs₁ : (perArrowStructure P).sInf ((perArrowStructure P).himp X' '' B') =
          InfSet.sInf ((perHimp X'') '' B'') :=
        perArrowStructure_sInf ((perHimp X'') '' B'')
      have hs₂ : (perArrowStructure P).sInf B' = InfSet.sInf B'' :=
        perArrowStructure_sInf B''
      change perHimp ((perArrowStructure P).sInf ((perArrowStructure P).himp X' '' B'))
          (perHimp X'' ((perArrowStructure P).sInf B')) = _
      rw [hs₁, hs₂]
    change (f, f) ∈ @id (PER P) (perArrowStructure P).aComb
    rw [ha, PER.mem_iInf_iff]
    intro X
    rw [PER.mem_iInf_iff]
    intro ⟨B, hB⟩
    rw [mem_perHimp_iff]
    intro s s' hs
    obtain ⟨hfs, _⟩ := hdom₂ s PartialCombinatoryAlgebra.kComb
    obtain ⟨hfs', _⟩ := hdom₂ s' PartialCombinatoryAlgebra.kComb
    refine ⟨hfs, hfs', ?_⟩
    rw [mem_perHimp_iff]
    intro x x' hx
    obtain ⟨_, hfsx⟩ := hdom₂ s x
    obtain ⟨_, hfs'x'⟩ := hdom₂ s' x'
    refine ⟨hfsx, hfs'x', ?_⟩
    rw [PER.mem_sInf_iff]
    intro b hb
    obtain ⟨Y, Z, rfl⟩ := hB b hb
    rw [PER.mem_sInf_iff] at hs
    have hs_mem : (s, s') ∈ perHimp X (perHimp Y Z) := hs _ ⟨perHimp Y Z, hb, rfl⟩
    rw [mem_perHimp_iff] at hs_mem
    obtain ⟨hsx, hs'x', hsx_mem⟩ := hs_mem x x' hx
    rw [mem_perHimp_iff] at hsx_mem ⊢
    intro y y' hy
    obtain ⟨hsxy, hs'x'y', hZ⟩ := hsx_mem y y' hy
    obtain ⟨_, _, happ, hle⟩ := hspec s x y hsx hsxy
    obtain ⟨_, _, happ', hle'⟩ := hspec s' x' y' hs'x' hs'x'y'
    exact ⟨happ, happ', Z.mem_of_le hle hle' hZ⟩

/-- Arrow algebra of downward-closed PERs over a PCA `P` (`{PERsasanarrowalgebra}`). -/
@[expose] def perArrowAlgebra (P : Type u) [PartialCombinatoryAlgebra P] : ArrowAlgebra.{u} where
  toArrowStructure := perArrowStructure P
  sep := perSep P
  isSeparator' := isSeparator_perSep P

@[simp, grind =]
theorem perArrowAlgebra_toArrowStructure (P : Type u) [PartialCombinatoryAlgebra P] :
    (perArrowAlgebra P).toArrowStructure = perArrowStructure P := by rfl

theorem perArrowAlgebra_carrier (P : Type u) [PartialCombinatoryAlgebra P] :
    (perArrowAlgebra P).carrier = PER P := by rfl

@[simp, grind =]
theorem perArrowAlgebra_sep (P : Type u) [PartialCombinatoryAlgebra P] :
    (perArrowAlgebra P).sep = perSep P := by rfl

end PERArrow

/-! ### Section 3: Kleene $K_1$ Instances, `{simplerdefinitionnotOK}`,
  and `{notstrongarrowalgebra}` -/

section KleeneCounterexample

/-- Arrow algebra of lower sets over Kleene's first PCA $K_1$. -/
@[expose] noncomputable def kleeneArrowAlgebra : ArrowAlgebra.{0} :=
  @pcaArrowAlgebra (DiscretePoset ℕ) PartialCombinatoryAlgebra.kleeneFirstPCA

/-- Arrow algebra of downward-closed PERs over Kleene's first PCA $K_1$. -/
@[expose] noncomputable def kleenePERArrowAlgebra : ArrowAlgebra.{0} :=
  @perArrowAlgebra (DiscretePoset ℕ) PartialCombinatoryAlgebra.kleeneFirstPCA

theorem kleeneArrowAlgebra_toArrowStructure :
    kleeneArrowAlgebra.toArrowStructure =
      @pcaArrowStructure (DiscretePoset ℕ)
        PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset := by rfl

theorem kleenePERArrowAlgebra_toArrowStructure :
    kleenePERArrowAlgebra.toArrowStructure =
      @perArrowStructure (DiscretePoset ℕ)
        PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset := by rfl

theorem kleeneArrowAlgebra_isCompatibleWithJoins :
    kleeneArrowAlgebra.toArrowStructure.IsCompatibleWithJoins := by
  rw [kleeneArrowAlgebra_toArrowStructure]
  exact @pcaArrowStructure_isCompatibleWithJoins (DiscretePoset ℕ)
    PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset

theorem kleeneArrowAlgebra_isBinaryImplicative :
    kleeneArrowAlgebra.toArrowStructure.IsBinaryImplicative := by
  rw [kleeneArrowAlgebra_toArrowStructure]
  exact @pcaArrowStructure_isBinaryImplicative (DiscretePoset ℕ)
    PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset

theorem kleenePERArrowAlgebra_isCompatibleWithJoins :
    kleenePERArrowAlgebra.toArrowStructure.IsCompatibleWithJoins := by
  rw [kleenePERArrowAlgebra_toArrowStructure]
  exact @perArrowStructure_isCompatibleWithJoins (DiscretePoset ℕ)
    PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset

theorem kleenePERArrowAlgebra_isBinaryImplicative :
    kleenePERArrowAlgebra.toArrowStructure.IsBinaryImplicative := by
  rw [kleenePERArrowAlgebra_toArrowStructure]
  exact @perArrowStructure_isBinaryImplicative (DiscretePoset ℕ)
    PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset

/-- General witness for Remark `{simplerdefinitionnotOK}`: in any partial applicative poset `P`,
if `x y` diverges and `t'` diverges on `(x, y)` after applying `x`, then `t'` cannot belong to
`unrestrictedAComb` at `a = ⊤, B = ∅`. -/
theorem not_mem_unrestrictedAComb_of_divergent {P : Type u} [PartialApplicativePoset P]
    {t' x y : P} (hstrict : ∀ h : (app t' x).Dom, ¬ (app ((app t' x).get h) y).Dom) :
    t' ∉ @id (LowerSet P) (pcaArrowStructure P).unrestrictedAComb := by
  intro ht'
  let topL : LowerSet P := ⊤
  let empL : Set (LowerSet P) := ∅
  have h := (pcaArrowStructure P).unrestrictedAComb_le topL empL
  have hsInfEmp : InfSet.sInf empL = topL :=
    LowerSet.ext (Set.ext fun z ↦ by simp [empL, topL])
  have h1 : (pcaArrowStructure P).sInf ((pcaArrowStructure P).himp topL '' empL) = topL := by
    have him : (pcaArrowStructure P).himp topL '' empL = empL := Set.image_empty _
    exact (congrArg (pcaArrowStructure P).sInf him).trans
      ((pcaArrowStructure_sInf empL).trans hsInfEmp)
  have h2 : (pcaArrowStructure P).sInf empL = topL :=
    (pcaArrowStructure_sInf empL).trans hsInfEmp
  have heq : (pcaArrowStructure P).himp
      ((pcaArrowStructure P).sInf ((pcaArrowStructure P).himp topL '' empL))
      ((pcaArrowStructure P).himp topL ((pcaArrowStructure P).sInf empL)) =
      pcaDownSetHimp topL (pcaDownSetHimp topL topL) :=
    congrArg₂ (fun a b : LowerSet P ↦ pcaDownSetHimp a b) h1
      (congrArg (pcaDownSetHimp topL) h2)
  have h' : (pcaArrowStructure P).le (pcaArrowStructure P).unrestrictedAComb
      (pcaDownSetHimp topL (pcaDownSetHimp topL topL)) :=
    Eq.mp (congrArg ((pcaArrowStructure P).le (pcaArrowStructure P).unrestrictedAComb) heq) h
  have hle : @id (LowerSet P) (pcaArrowStructure P).unrestrictedAComb ≤
      pcaDownSetHimp topL (pcaDownSetHimp topL topL) :=
    (pcaArrowStructure_le_iff (P := P)).mp h'
  have ht'' : t' ∈ pcaDownSetHimp topL (pcaDownSetHimp topL topL) := hle ht'
  rw [mem_pcaDownSetHimp_iff] at ht''
  obtain ⟨htx, hty⟩ := ht'' x LowerSet.mem_top
  rw [mem_pcaDownSetHimp_iff] at hty
  obtain ⟨htxy, _⟩ := hty y LowerSet.mem_top
  exact hstrict htx htxy

/-- In `kleeneArrowAlgebra` ($K_1$), `PartialCombinatoryAlgebra.not_isTotal_kleeneFirstPCA` yields
an undefined pair `(x, y)` such that every element `t'` diverging on `y` after `t' · x` fails to
belong to `unrestrictedAComb`. -/
theorem exists_divergent_kleeneArrowAlgebra :
    ∃ x y : DiscretePoset ℕ,
      (¬ (@app (DiscretePoset ℕ)
        PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset x y).Dom) ∧
      ∀ t' : DiscretePoset ℕ,
        (∀ h : (@app (DiscretePoset ℕ)
          PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset t' x).Dom,
          ¬ (@app (DiscretePoset ℕ)
            PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset
            ((@app (DiscretePoset ℕ)
              PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset t' x).get h)
            y).Dom) →
        t' ∉ @id (@LowerSet (DiscretePoset ℕ)
            PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialOrder.toLE)
          kleeneArrowAlgebra.toArrowStructure.unrestrictedAComb := by
  have hnt := PartialCombinatoryAlgebra.not_isTotal_kleeneFirstPCA
  rw [@PartialApplicativePoset.isTotal_iff (DiscretePoset ℕ)
    PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset] at hnt
  push Not at hnt
  obtain ⟨x, y, hxy⟩ := hnt
  exact ⟨x, y, hxy, fun t' hstrict ↦
    @not_mem_unrestrictedAComb_of_divergent (DiscretePoset ℕ)
      PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset t' x y hstrict⟩

private noncomputable def kleeneAppPairCode : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.unpair).to_comp)
    (Primrec.snd.comp Primrec.unpair).to_comp))).choose

private lemma kleeneAppPairCode_spec (p : ℕ) :
    Nat.Partrec.Code.eval kleeneAppPairCode p =
      Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code p.unpair.1) p.unpair.2 :=
  congrFun (Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp
    (Nat.Partrec.Code.eval_part.comp
      ((Computable.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.unpair).to_comp)
      (Primrec.snd.comp Primrec.unpair).to_comp))).choose_spec p

private noncomputable def kleeneCurriedAppCode : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp
    (Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp
      (Primrec.const kleeneAppPairCode) Primrec.id)).to_comp)).choose

private lemma kleeneCurriedAppCode_spec (n : ℕ) :
    Nat.Partrec.Code.eval kleeneCurriedAppCode n =
      Part.some (Encodable.encode (Nat.Partrec.Code.curry kleeneAppPairCode n)) :=
  congrFun (Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp
    (Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp
      (Primrec.const kleeneAppPairCode) Primrec.id)).to_comp)).choose_spec n

/-- Explicit code in $K_1$ realizing `λ^* u, v. u v` (`t'` in Remark `{simplerdefinitionnotOK}`). -/
noncomputable def kleeneCurriedApp : DiscretePoset ℕ :=
  DiscretePoset.of (Encodable.encode kleeneCurriedAppCode)

/-- Nowhere-defined partial recursive code `c₀` in $K_1$ (`Remark {simplerdefinitionnotOK}`). -/
def kleeneNowhereCode : DiscretePoset ℕ :=
  DiscretePoset.of (Encodable.encode (Nat.Partrec.Code.rfind' (Nat.Partrec.Code.const 1)))

theorem kleeneCurriedApp_dom (u : DiscretePoset ℕ) :
    (PartialCombinatoryAlgebra.kleeneApp kleeneCurriedApp u).Dom := by
  rw [PartialCombinatoryAlgebra.kleeneApp_def]
  simp only [kleeneCurriedApp, DiscretePoset.val_of, Denumerable.ofNat_encode,
    kleeneCurriedAppCode_spec, Part.map_some, Part.some_dom]

theorem kleeneCurriedApp_apply (u v : DiscretePoset ℕ)
    (h : (PartialCombinatoryAlgebra.kleeneApp kleeneCurriedApp u).Dom) :
    PartialCombinatoryAlgebra.kleeneApp
        ((PartialCombinatoryAlgebra.kleeneApp kleeneCurriedApp u).get h) v =
      PartialCombinatoryAlgebra.kleeneApp u v := by
  have hm : DiscretePoset.of (Encodable.encode (Nat.Partrec.Code.curry kleeneAppPairCode u.val)) ∈
      PartialCombinatoryAlgebra.kleeneApp kleeneCurriedApp u := by
    rw [PartialCombinatoryAlgebra.kleeneApp_def]
    simp only [kleeneCurriedApp, DiscretePoset.val_of, Denumerable.ofNat_encode,
      kleeneCurriedAppCode_spec, Part.map_some, Part.mem_some_iff]
  rw [Part.get_eq_of_mem hm h, PartialCombinatoryAlgebra.kleeneApp_def,
    PartialCombinatoryAlgebra.kleeneApp_def]
  simp only [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry,
    kleeneAppPairCode_spec, Nat.unpair_pair]

theorem kleeneNowhereCode_diverges (y : DiscretePoset ℕ) :
    ¬ (PartialCombinatoryAlgebra.kleeneApp kleeneNowhereCode y).Dom := by
  intro hdom
  rw [PartialCombinatoryAlgebra.kleeneApp_def] at hdom
  obtain ⟨_, hy⟩ := Part.dom_iff_mem.mp hdom
  simp only [kleeneNowhereCode, DiscretePoset.val_of, Denumerable.ofNat_encode,
    Part.mem_map_iff, Nat.Partrec.Code.eval, Nat.unpaired, Nat.Partrec.Code.eval_const] at hy
  rcases hy with ⟨_, ⟨n, ⟨h1, _⟩, _⟩, _⟩
  obtain ⟨m, hm⟩ := Part.dom_iff_mem.mp h1
  have hspec := Nat.rfind_spec hm
  simp at hspec

/-- Explicit $K_1$ counterexample for Remark `{simplerdefinitionnotOK}`: `t' = λ^* u, v. u v`
does not belong to `unrestrictedAComb` in `kleeneArrowAlgebra` (witnessed by `a = ⊤`, `B = ∅`, and
`kleeneNowhereCode`). -/
theorem not_mem_unrestrictedAComb_kleene :
    kleeneCurriedApp ∉
      @id (@LowerSet (DiscretePoset ℕ)
          PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialOrder.toLE)
        kleeneArrowAlgebra.toArrowStructure.unrestrictedAComb := by
  change kleeneCurriedApp ∉
    @id (@LowerSet (DiscretePoset ℕ)
        PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialOrder.toLE)
      (@pcaArrowStructure (DiscretePoset ℕ)
        PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset).unrestrictedAComb
  refine @not_mem_unrestrictedAComb_of_divergent (DiscretePoset ℕ)
    PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset
    kleeneCurriedApp kleeneNowhereCode (DiscretePoset.of 0) ?_
  intro h h2
  have happ : ∀ z : DiscretePoset ℕ,
      @app (DiscretePoset ℕ)
          PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset
          z (DiscretePoset.of 0) =
        PartialCombinatoryAlgebra.kleeneApp z (DiscretePoset.of 0) :=
    fun z ↦ PartialCombinatoryAlgebra.kleeneFirstPCA_app z (DiscretePoset.of 0)
  rw [happ] at h2
  have h1 : @app (DiscretePoset ℕ)
        PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset
        kleeneCurriedApp kleeneNowhereCode =
      PartialCombinatoryAlgebra.kleeneApp kleeneCurriedApp kleeneNowhereCode :=
    PartialCombinatoryAlgebra.kleeneFirstPCA_app kleeneCurriedApp kleeneNowhereCode
  have h' : (PartialCombinatoryAlgebra.kleeneApp kleeneCurriedApp kleeneNowhereCode).Dom := by
    rwa [← h1]
  have hm : (@app (DiscretePoset ℕ)
        PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset
        kleeneCurriedApp kleeneNowhereCode).get h ∈
      PartialCombinatoryAlgebra.kleeneApp kleeneCurriedApp kleeneNowhereCode := by
    rw [← h1]
    exact Part.get_mem h
  have hget : (@app (DiscretePoset ℕ)
        PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset
        kleeneCurriedApp kleeneNowhereCode).get h =
      (PartialCombinatoryAlgebra.kleeneApp kleeneCurriedApp kleeneNowhereCode).get h' :=
    (Part.get_eq_of_mem hm h').symm
  rw [hget, kleeneCurriedApp_apply kleeneNowhereCode (DiscretePoset.of 0) h'] at h2
  exact kleeneNowhereCode_diverges (DiscretePoset.of 0) h2

private def kleeneDiagSucc (n : ℕ) : Part ℕ :=
  (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) n).map Nat.succ

private lemma partrec_kleeneDiagSucc : Nat.Partrec kleeneDiagSucc := by
  refine Partrec.nat_iff.mp ?_
  have heval : Partrec fun n : ℕ ↦
      Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) n :=
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) Computable.id
  exact Partrec.map heval (Primrec.succ.to_comp.comp Computable.snd)

private noncomputable def kleeneDiagSuccCode : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.mp partrec_kleeneDiagSucc).choose

private lemma kleeneDiagSuccCode_spec (n : ℕ) :
    Nat.Partrec.Code.eval kleeneDiagSuccCode n = kleeneDiagSucc n :=
  congrFun (Nat.Partrec.Code.exists_code.mp partrec_kleeneDiagSucc).choose_spec n

private lemma unrestrictedAComb_le_pcaDownSetHimp_top {P : Type u} [PartialApplicativePoset P] :
    @id (LowerSet P) (pcaArrowStructure P).unrestrictedAComb ≤
      pcaDownSetHimp (⊤ : LowerSet P) (pcaDownSetHimp (⊤ : LowerSet P) (⊤ : LowerSet P)) := by
  let topL : LowerSet P := ⊤
  let empL : Set (LowerSet P) := ∅
  have h := (pcaArrowStructure P).unrestrictedAComb_le topL empL
  have hsInfEmp : InfSet.sInf empL = topL :=
    LowerSet.ext (Set.ext fun z ↦ by simp [empL, topL])
  have h1 : (pcaArrowStructure P).sInf ((pcaArrowStructure P).himp topL '' empL) = topL := by
    have him : (pcaArrowStructure P).himp topL '' empL = empL := Set.image_empty _
    exact (congrArg (pcaArrowStructure P).sInf him).trans
      ((pcaArrowStructure_sInf empL).trans hsInfEmp)
  have h2 : (pcaArrowStructure P).sInf empL = topL :=
    (pcaArrowStructure_sInf empL).trans hsInfEmp
  have heq : (pcaArrowStructure P).himp
      ((pcaArrowStructure P).sInf ((pcaArrowStructure P).himp topL '' empL))
      ((pcaArrowStructure P).himp topL ((pcaArrowStructure P).sInf empL)) =
      pcaDownSetHimp topL (pcaDownSetHimp topL topL) :=
    congrArg₂ (fun a b : LowerSet P ↦ pcaDownSetHimp a b) h1
      (congrArg (pcaDownSetHimp topL) h2)
  have h' : (pcaArrowStructure P).le (pcaArrowStructure P).unrestrictedAComb
      (pcaDownSetHimp topL (pcaDownSetHimp topL topL)) :=
    Eq.mp (congrArg ((pcaArrowStructure P).le (pcaArrowStructure P).unrestrictedAComb) heq) h
  exact (pcaArrowStructure_le_iff (P := P)).mp h'

private lemma unrestrictedAComb_le_pcaDownSetHimp_self {P : Type u} [PartialApplicativePoset P]
    (X Y : LowerSet P) :
    @id (LowerSet P) (pcaArrowStructure P).unrestrictedAComb ≤
      pcaDownSetHimp (pcaDownSetHimp X Y) (pcaDownSetHimp X Y) := by
  have h := (pcaArrowStructure P).unrestrictedAComb_le X {Y}
  have him : (pcaArrowStructure P).himp X '' ({Y} : Set (LowerSet P)) = {pcaDownSetHimp X Y} := by
    change pcaDownSetHimp X '' {Y} = {pcaDownSetHimp X Y}
    exact Set.image_singleton
  have hs₁ : (pcaArrowStructure P).sInf ((pcaArrowStructure P).himp X '' {Y}) =
      pcaDownSetHimp X Y :=
    (congrArg (pcaArrowStructure P).sInf him).trans
      ((pcaArrowStructure_sInf {pcaDownSetHimp X Y}).trans
        (LowerSet.ext (Set.ext fun _ ↦ by simp)))
  have hs₂ : (pcaArrowStructure P).sInf ({Y} : Set (LowerSet P)) = Y :=
    (pcaArrowStructure_sInf ({Y} : Set (LowerSet P))).trans
      (LowerSet.ext (Set.ext fun _ ↦ by simp))
  have heq : (pcaArrowStructure P).himp
      ((pcaArrowStructure P).sInf ((pcaArrowStructure P).himp X '' {Y}))
      ((pcaArrowStructure P).himp X ((pcaArrowStructure P).sInf ({Y} : Set (LowerSet P)))) =
      pcaDownSetHimp (pcaDownSetHimp X Y) (pcaDownSetHimp X Y) :=
    congrArg₂ (fun a b : LowerSet P ↦ pcaDownSetHimp a b) hs₁
      (congrArg (pcaDownSetHimp X) hs₂)
  have h' : (pcaArrowStructure P).le (pcaArrowStructure P).unrestrictedAComb
      (pcaDownSetHimp (pcaDownSetHimp X Y) (pcaDownSetHimp X Y)) :=
    Eq.mp (congrArg ((pcaArrowStructure P).le (pcaArrowStructure P).unrestrictedAComb) heq) h
  exact (pcaArrowStructure_le_iff (P := P)).mp h'

private lemma app_self_dom_of_mem_unrestrictedAComb {P : Type u} [PartialApplicativePoset P]
    {t' : P} (ht' : t' ∈ @id (LowerSet P) (pcaArrowStructure P).unrestrictedAComb) (x : P) :
    ∃ htx : (app t' x).Dom, (app ((app t' x).get htx) ((app t' x).get htx)).Dom := by
  have ht'_top : t' ∈ pcaDownSetHimp (⊤ : LowerSet P) (pcaDownSetHimp ⊤ ⊤) :=
    unrestrictedAComb_le_pcaDownSetHimp_top ht'
  obtain ⟨htx, htx_mem⟩ := (mem_pcaDownSetHimp_iff.mp ht'_top) x LowerSet.mem_top
  obtain ⟨hee, _⟩ := (mem_pcaDownSetHimp_iff.mp htx_mem) ((app t' x).get htx) LowerSet.mem_top
  exact ⟨htx, hee⟩

private lemma eq_of_mem_unrestrictedAComb_of_discrete {P : Type u} [PartialApplicativePoset P]
    (hdisc : PartialApplicativePoset.IsDiscrete P)
    {t' : P} (ht' : t' ∈ @id (LowerSet P) (pcaArrowStructure P).unrestrictedAComb)
    {x : P} (htx : (app t' x).Dom) {y : P}
    (hxy : ∃ h : (app x ((app t' x).get htx)).Dom,
      (app x ((app t' x).get htx)).get h = y) :
    ∃ hee : (app ((app t' x).get htx) ((app t' x).get htx)).Dom,
      (app ((app t' x).get htx) ((app t' x).get htx)).get hee = y := by
  let e : P := (app t' x).get htx
  let X : LowerSet P := LowerSet.Iic e
  let Y : LowerSet P := LowerSet.Iic y
  have ht'_self : t' ∈ pcaDownSetHimp (pcaDownSetHimp X Y) (pcaDownSetHimp X Y) :=
    unrestrictedAComb_le_pcaDownSetHimp_self X Y ht'
  have hx_mem : x ∈ pcaDownSetHimp X Y := by
    rw [mem_pcaDownSetHimp_iff]
    intro z hz
    rw [LowerSet.mem_Iic_iff] at hz
    rcases PartialApplicativePoset.isDiscrete_iff.mp hdisc z e hz with rfl
    obtain ⟨hxe, hxe_eq⟩ := hxy
    exact ⟨hxe, by rw [hxe_eq, LowerSet.mem_Iic_iff]⟩
  obtain ⟨htx', htx'_mem⟩ := (mem_pcaDownSetHimp_iff.mp ht'_self) x hx_mem
  have he_mem : e ∈ pcaDownSetHimp X Y := by
    simpa [e] using htx'_mem
  obtain ⟨hee, hee_mem⟩ :=
    (mem_pcaDownSetHimp_iff.mp he_mem) e (LowerSet.mem_Iic_iff.mpr le_rfl)
  rw [LowerSet.mem_Iic_iff] at hee_mem
  exact ⟨hee, PartialApplicativePoset.isDiscrete_iff.mp hdisc _ y hee_mem⟩

/-- Proposition `{notstrongarrowalgebra}`: the downset arrow algebra $D(K_1)$ over Kleene's
first PCA is not strong (`kleeneArrowAlgebra.unrestrictedAComb ∉ kleeneArrowAlgebra.sep`). -/
theorem not_isStrong_kleeneArrowAlgebra : ¬ kleeneArrowAlgebra.IsStrong := by
  intro hstrong
  rw [ArrowAlgebra.isStrong_iff] at hstrong
  let kpa := PartialCombinatoryAlgebra.kleeneFirstPCA.toPartialApplicativePoset
  have hstrong' :
      @id (@LowerSet (DiscretePoset ℕ) kpa.toPartialOrder.toLE)
          (@pcaArrowStructure (DiscretePoset ℕ) kpa).unrestrictedAComb ∈
        @pcaDownSetSep (DiscretePoset ℕ) PartialCombinatoryAlgebra.kleeneFirstPCA := hstrong
  rw [@mem_pcaDownSetSep_iff (DiscretePoset ℕ) PartialCombinatoryAlgebra.kleeneFirstPCA]
    at hstrong'
  obtain ⟨t', ht', _⟩ := hstrong'
  let x : DiscretePoset ℕ := DiscretePoset.of (Encodable.encode kleeneDiagSuccCode)
  obtain ⟨htx, hee⟩ := @app_self_dom_of_mem_unrestrictedAComb (DiscretePoset ℕ) kpa t' ht' x
  let e : DiscretePoset ℕ := (@app (DiscretePoset ℕ) kpa t' x).get htx
  let w : DiscretePoset ℕ := (@app (DiscretePoset ℕ) kpa e e).get hee
  have hw_mem : w ∈ PartialCombinatoryAlgebra.kleeneApp e e := by
    rw [← PartialCombinatoryAlgebra.kleeneFirstPCA_app e e]
    exact Part.get_mem hee
  rw [PartialCombinatoryAlgebra.kleeneApp_def, Part.mem_map_iff] at hw_mem
  obtain ⟨a, ha_eval, ha_eq⟩ := hw_mem
  have hxe_mem : DiscretePoset.of (a + 1) ∈ @app (DiscretePoset ℕ) kpa x e := by
    rw [PartialCombinatoryAlgebra.kleeneFirstPCA_app, PartialCombinatoryAlgebra.kleeneApp_def]
    simp only [x, Denumerable.ofNat_encode, kleeneDiagSuccCode_spec, kleeneDiagSucc,
      Part.mem_map_iff]
    exact ⟨a + 1, ⟨a, ha_eval, rfl⟩, rfl⟩
  have hxe : (@app (DiscretePoset ℕ) kpa x e).Dom := Part.dom_iff_mem.mpr ⟨_, hxe_mem⟩
  have hxe_eq : (@app (DiscretePoset ℕ) kpa x e).get hxe = DiscretePoset.of (a + 1) :=
    Part.get_eq_of_mem hxe_mem hxe
  obtain ⟨_, hee'_eq⟩ := @eq_of_mem_unrestrictedAComb_of_discrete (DiscretePoset ℕ) kpa
    PartialCombinatoryAlgebra.kleeneFirstPCA_isDiscrete t' ht' x htx
    (DiscretePoset.of (a + 1)) ⟨hxe, hxe_eq⟩
  have ha_succ : a = a + 1 :=
    congrArg DiscretePoset.val (ha_eq.trans (by simpa [w, e] using hee'_eq))
  omega

end KleeneCounterexample

end Papers.arxiv_2308_14096
