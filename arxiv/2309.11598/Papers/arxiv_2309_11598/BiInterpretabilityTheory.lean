module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, James Walsh, "A theory
   satisfying a strong version of Tennenbaum's theorem", arXiv:2309.11598v1,
   https://arxiv.org/abs/2309.11598v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.ManySorted.Unification.Axiomatizability
public import PaperLib.ModelTheory.Stability.MutualAlgebraicity.Basic

/-!
# Example 5.2 Theories: Infinite Sets, Two-Sorted Pair Projections, and Unification

This module sets up the signatures, theories, semantic characterizations, and canonical models for
Example 5.2 (`main.tex` lines 840--846) of Patrick Lutz and James Walsh, *"A theory satisfying a
strong version of Tennenbaum's theorem"* (`arXiv:2309.11598v1`), under standard Lean axioms (the
bi-interpretability proofs and mutual-algebraicity separation live in
`Papers/arxiv_2309_11598/BiInterpretabilityExample.lean`):

1. **Infinite-set theory $T$ (`infSetTheory`) and mutual algebraicity**:
   `infSetTheory := Language.empty.infiniteTheory` axiomatizes infinite sets, and every pure
   equality structure (hence every `M ⊨ infSetTheory`) is mutually algebraic
   (`isMutuallyAlgebraic_emptyStructure`).
2. **Single-sorted functional encoding (`pairProjLang`, `pairProjTheory`)**:
   Sort predicates `isU`, `isV` and projections `projF`, `projG` (acting as the identity on `isU`
   and mapping `isV` bijectively onto `(U × U) \ Δ_U`), semantic characterization
   `model_pairProjTheory_iff`, canonical model `PairProjCarrier M`, and induced `SortU M'` model
   of `infSetTheory`.
3. **Two-sorted `pairProjMSLang` (`PairSort`, `pairProjMSTheory`) and
   `pairProjUnifiedTheory`**:
   Genuine two-sorted language with sorts $U, V$ and $f, g \colon V \to U$, semantic
   characterization `models_pairProjMSTheory_iff`, bridges from single-sorted `pairProjTheory`
   models and `PairProjCarrier`, and canonical single-sorted relational unification
   `pairProjUnifiedTheory := pairProjMSLang.sortTypingTheory ∪ pairProjMSTheory.unifySorts`.

## Source correspondence

- `main.tex` (`arXiv:2309.11598v1`), Example 5.2 (`L840--846`).
-/

public section

namespace Papers.arxiv_2309_11598

open FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language

universe u v w

/-! ### 1. Theory $T$ of an Infinite Set and Mutual Algebraicity -/

/-- The `Language.empty`-theory $T$ describing an infinite set. -/
def infSetTheory : Language.empty.Theory := Language.empty.infiniteTheory

/-- Models of `infSetTheory` are precisely infinite carriers over `Language.empty`. -/
lemma model_infSetTheory_iff (M : Type w) [Language.empty.Structure M] :
    M ⊨ infSetTheory ↔ Infinite M :=
  Language.model_infiniteTheory_iff (L := Language.empty)

/-- Every model of `infSetTheory` is infinite. -/
lemma infinite_of_models_infSetTheory (M : Type w) [Language.empty.Structure M]
    [M ⊨ infSetTheory] : Infinite M :=
  (model_infSetTheory_iff M).mp inferInstance

/-- Every pure equality structure `U` over `Language.empty` is mutually algebraic. -/
theorem isMutuallyAlgebraic_emptyStructure (U : Type w) [Language.empty.Structure U] :
    Structure.IsMutuallyAlgebraic Language.empty U :=
  Structure.isMutuallyAlgebraic_of_unary U (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance)

/-! ### 2. Single-Sorted Functional Language `pairProjLang` and Theory `pairProjTheory` -/

/-- Function symbols of `pairProjLang`: the two coordinate projections `projF` and `projG`. -/
inductive PairProjFunc : ℕ → Type
  /-- First projection $f \colon V \to U$ (acting as the identity on $U$). -/
  | projF : PairProjFunc 1
  /-- Second projection $g \colon V \to U$ (acting as the identity on $U$). -/
  | projG : PairProjFunc 1
  deriving DecidableEq

/-- Relation symbols of `pairProjLang`: the unary sort predicates `isU` and `isV`. -/
inductive PairProjRel : ℕ → Type
  /-- Unary predicate selecting the base sort $U$. -/
  | isU : PairProjRel 1
  /-- Unary predicate selecting the off-diagonal pair sort $V$. -/
  | isV : PairProjRel 1
  deriving DecidableEq

/-- Single-sorted signature for $(U, V, f, g)$ with unary sort predicates `isU`, `isV` and
unary projection functions `projF`, `projG`. -/
@[reducible, expose] def pairProjLang : Language.{0, 0} := ⟨PairProjFunc, PairProjRel⟩

/-- Sort-$U$ elements of a `pairProjLang`-structure `M'`. -/
abbrev SortU (M' : Type w) [pairProjLang.Structure M'] : Type w :=
  {m : M' // Structure.RelMap (L := pairProjLang) PairProjRel.isU ![m]}

/-- Sort-$V$ elements of a `pairProjLang`-structure `M'`. -/
abbrev SortV (M' : Type w) [pairProjLang.Structure M'] : Type w :=
  {m : M' // Structure.RelMap (L := pairProjLang) PairProjRel.isV ![m]}

/-- Off-diagonal ordered pairs $\{(a, b) \in U \times U \mid a \ne b\}$. -/
abbrev OffDiag (U : Type w) : Type w := {p : U × U // p.1 ≠ p.2}

/-- Carrier $U \oplus \{(a, b) \in U \times U \mid a \ne b\}$ of the canonical pair-projection
model associated to `U`. -/
abbrev PairProjCarrier (U : Type w) : Type w := U ⊕ OffDiag U

/-- Canonical `pairProjLang`-structure on `PairProjCarrier U`. -/
instance instStructurePairProj (U : Type w) : pairProjLang.Structure (PairProjCarrier U) where
  funMap
    | .projF, x => match x 0 with | Sum.inl u => Sum.inl u | Sum.inr v => Sum.inl v.1.1
    | .projG, x => match x 0 with | Sum.inl u => Sum.inl u | Sum.inr v => Sum.inl v.1.2
  RelMap
    | .isU, x => (x 0).isLeft = true
    | .isV, x => (x 0).isRight = true

private def isUTerm {k : ℕ} (t : pairProjLang.Term (Empty ⊕ Fin k)) :
    pairProjLang.BoundedFormula Empty k :=
  Relations.boundedFormula₁ PairProjRel.isU t

private def isVTerm {k : ℕ} (t : pairProjLang.Term (Empty ⊕ Fin k)) :
    pairProjLang.BoundedFormula Empty k :=
  Relations.boundedFormula₁ PairProjRel.isV t

private lemma realize_isUTerm {M' : Type w} [pairProjLang.Structure M'] {k : ℕ}
    (t : pairProjLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M') :
    (isUTerm t).Realize (default : Empty → M') xs ↔
      Structure.RelMap (L := pairProjLang) PairProjRel.isU ![t.realize (Sum.elim default xs)] :=
  BoundedFormula.realize_rel₁ (L := pairProjLang) (M := M')

private lemma realize_isVTerm {M' : Type w} [pairProjLang.Structure M'] {k : ℕ}
    (t : pairProjLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M') :
    (isVTerm t).Realize (default : Empty → M') xs ↔
      Structure.RelMap (L := pairProjLang) PairProjRel.isV ![t.realize (Sum.elim default xs)] :=
  BoundedFormula.realize_rel₁ (L := pairProjLang) (M := M')

/-- Axiom asserting that `isU` and `isV` partition the carrier cleanly: `∀ x, isU x ↔ ¬ isV x`. -/
def sortPartSentence : pairProjLang.Sentence :=
  ∀' ((isUTerm &0).iff (∼(isVTerm &0)))

/-- Axiom asserting `∀ x, isU x → (projF x = x ∧ projG x = x)`. -/
def projOnUSentence : pairProjLang.Sentence :=
  ∀' (isUTerm &0 ⟹
    ((Term.func PairProjFunc.projF ![&0]).bdEqual &0) ⊓
      ((Term.func PairProjFunc.projG ![&0]).bdEqual &0))

/-- Axiom asserting `∀ z, isV z → isU (projF z) ∧ isU (projG z) ∧ projF z ≠ projG z`. -/
def projTypingOffDiagSentence : pairProjLang.Sentence :=
  ∀' (isVTerm &0 ⟹
    isUTerm (Term.func PairProjFunc.projF ![&0]) ⊓
      isUTerm (Term.func PairProjFunc.projG ![&0]) ⊓
      ∼((Term.func PairProjFunc.projF ![&0]).bdEqual (Term.func PairProjFunc.projG ![&0])))

/-- Axiom asserting injectivity of `(projF, projG)` on sort `isV`. -/
def projPairInjSentence : pairProjLang.Sentence :=
  ∀' ∀' ((isVTerm &0 ⊓ isVTerm &1 ⊓
      ((Term.func PairProjFunc.projF ![&0]).bdEqual (Term.func PairProjFunc.projF ![&1])) ⊓
      ((Term.func PairProjFunc.projG ![&0]).bdEqual (Term.func PairProjFunc.projG ![&1]))) ⟹
    ((&0 : pairProjLang.Term (Empty ⊕ Fin 2)).bdEqual &1))

/-- Axiom asserting surjectivity of `(projF, projG)` from `isV` onto distinct pairs in `isU`. -/
def projPairSurjSentence : pairProjLang.Sentence :=
  ∀' ∀' ((isUTerm &0 ⊓ isUTerm &1 ⊓ ∼((&0 : pairProjLang.Term (Empty ⊕ Fin 2)).bdEqual &1)) ⟹
    ∃' (isVTerm &2 ⊓
      ((Term.func PairProjFunc.projF ![&2]).bdEqual &0) ⊓
      ((Term.func PairProjFunc.projG ![&2]).bdEqual &1)))

/-- Axiom schema asserting there exist at least `n` distinct elements in sort `isU`. -/
noncomputable def infUSentence (n : ℕ) : pairProjLang.Sentence :=
  BoundedFormula.exs
    ((BoundedFormula.iInf fun i : Fin n ↦ isUTerm &i) ⊓
      (BoundedFormula.iInf fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ ∼(&p.1.1 =' &p.1.2)))

/-- First-order `pairProjLang`-theory $T'$ axiomatizing an infinite sort $U$ and a bijection
$(f, g) \colon V \to (U \times U) \setminus \Delta_U$. -/
noncomputable def pairProjTheory : pairProjLang.Theory :=
  { sortPartSentence, projOnUSentence, projTypingOffDiagSentence,
    projPairInjSentence, projPairSurjSentence } ∪ Set.range infUSentence

/-- Evaluation helper for unary function terms over `pairProjLang`. -/
lemma realize_pairProjFunc1 {M' : Type w} [pairProjLang.Structure M']
    (fn : PairProjFunc 1) (m : M') :
    ∀ {α : Type*} (v : α → M') (t : pairProjLang.Term α),
      t.realize v = m →
      (Term.func fn ![t]).realize v = Structure.funMap (L := pairProjLang) fn ![m] := by
  intro α v t ht
  rw [Term.realize_func]; congr 1; ext i; rw [Fin.eq_zero i]; exact ht

/-- Semantic characterization of models of `pairProjTheory`. -/
theorem model_pairProjTheory_iff (M' : Type w) [pairProjLang.Structure M'] :
    M' ⊨ pairProjTheory ↔
      (∀ m : M',
        Structure.RelMap (L := pairProjLang) PairProjRel.isU ![m] ↔
          ¬ Structure.RelMap (L := pairProjLang) PairProjRel.isV ![m]) ∧
      Infinite (SortU M') ∧
      (∀ m : M', Structure.RelMap (L := pairProjLang) PairProjRel.isU ![m] →
        Structure.funMap (L := pairProjLang) PairProjFunc.projF ![m] = m ∧
        Structure.funMap (L := pairProjLang) PairProjFunc.projG ![m] = m) ∧
      (∀ z : M', Structure.RelMap (L := pairProjLang) PairProjRel.isV ![z] →
        Structure.RelMap (L := pairProjLang) PairProjRel.isU
          ![Structure.funMap (L := pairProjLang) PairProjFunc.projF ![z] ] ∧
        Structure.RelMap (L := pairProjLang) PairProjRel.isU
          ![Structure.funMap (L := pairProjLang) PairProjFunc.projG ![z] ] ∧
        Structure.funMap (L := pairProjLang) PairProjFunc.projF ![z] ≠
          Structure.funMap (L := pairProjLang) PairProjFunc.projG ![z]) ∧
      (∀ z₁ z₂ : M',
        Structure.RelMap (L := pairProjLang) PairProjRel.isV ![z₁] →
        Structure.RelMap (L := pairProjLang) PairProjRel.isV ![z₂] →
        Structure.funMap (L := pairProjLang) PairProjFunc.projF ![z₁] =
          Structure.funMap (L := pairProjLang) PairProjFunc.projF ![z₂] →
        Structure.funMap (L := pairProjLang) PairProjFunc.projG ![z₁] =
          Structure.funMap (L := pairProjLang) PairProjFunc.projG ![z₂] →
        z₁ = z₂) ∧
      (∀ x y : M',
        Structure.RelMap (L := pairProjLang) PairProjRel.isU ![x] →
        Structure.RelMap (L := pairProjLang) PairProjRel.isU ![y] →
        x ≠ y →
        ∃ z : M',
          Structure.RelMap (L := pairProjLang) PairProjRel.isV ![z] ∧
          Structure.funMap (L := pairProjLang) PairProjFunc.projF ![z] = x ∧
          Structure.funMap (L := pairProjLang) PairProjFunc.projG ![z] = y) := by
  have hpart : M' ⊨ sortPartSentence ↔ ∀ m : M',
      Structure.RelMap (L := pairProjLang) PairProjRel.isU ![m] ↔
        ¬ Structure.RelMap (L := pairProjLang) PairProjRel.isV ![m] := by
    simp only [sortPartSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, BoundedFormula.realize_not, realize_isUTerm, realize_isVTerm]
    refine forall_congr' fun m ↦ ?_
    have hm0 : (&0 : pairProjLang.Term (Empty ⊕ Fin 1)).realize
        (Sum.elim default (Fin.snoc default m)) = m := by
      dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
    rw [hm0]
  have honU : M' ⊨ projOnUSentence ↔ ∀ m : M',
      Structure.RelMap (L := pairProjLang) PairProjRel.isU ![m] →
      Structure.funMap (L := pairProjLang) PairProjFunc.projF ![m] = m ∧
      Structure.funMap (L := pairProjLang) PairProjFunc.projG ![m] = m := by
    simp only [projOnUSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
      realize_isUTerm]
    refine forall_congr' fun m ↦ ?_
    have hm0 : (&0 : pairProjLang.Term (Empty ⊕ Fin 1)).realize
        (Sum.elim default (Fin.snoc default m)) = m := by
      dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
    rw [realize_pairProjFunc1 PairProjFunc.projF m _ &0 hm0,
      realize_pairProjFunc1 PairProjFunc.projG m _ &0 hm0, hm0]
  have hoff : M' ⊨ projTypingOffDiagSentence ↔ ∀ z : M',
      Structure.RelMap (L := pairProjLang) PairProjRel.isV ![z] →
      Structure.RelMap (L := pairProjLang) PairProjRel.isU
        ![Structure.funMap (L := pairProjLang) PairProjFunc.projF ![z] ] ∧
      Structure.RelMap (L := pairProjLang) PairProjRel.isU
        ![Structure.funMap (L := pairProjLang) PairProjFunc.projG ![z] ] ∧
      Structure.funMap (L := pairProjLang) PairProjFunc.projF ![z] ≠
        Structure.funMap (L := pairProjLang) PairProjFunc.projG ![z] := by
    simp only [projTypingOffDiagSentence, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_isVTerm,
      realize_isUTerm]
    refine forall_congr' fun z ↦ ?_
    have hz0 : (&0 : pairProjLang.Term (Empty ⊕ Fin 1)).realize
        (Sum.elim default (Fin.snoc default z)) = z := by
      dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
    rw [realize_pairProjFunc1 PairProjFunc.projF z _ &0 hz0,
      realize_pairProjFunc1 PairProjFunc.projG z _ &0 hz0, hz0]
    tauto
  have hinj : M' ⊨ projPairInjSentence ↔ ∀ z₁ z₂ : M',
      Structure.RelMap (L := pairProjLang) PairProjRel.isV ![z₁] →
      Structure.RelMap (L := pairProjLang) PairProjRel.isV ![z₂] →
      Structure.funMap (L := pairProjLang) PairProjFunc.projF ![z₁] =
        Structure.funMap (L := pairProjLang) PairProjFunc.projF ![z₂] →
      Structure.funMap (L := pairProjLang) PairProjFunc.projG ![z₁] =
        Structure.funMap (L := pairProjLang) PairProjFunc.projG ![z₂] →
      z₁ = z₂ := by
    simp only [projPairInjSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
      realize_isVTerm]
    refine forall_congr' fun z₁ ↦ forall_congr' fun z₂ ↦ ?_
    have h0 : (&0 : pairProjLang.Term (Empty ⊕ Fin 2)).realize
        (Sum.elim default (Fin.snoc (Fin.snoc default z₁) z₂)) = z₁ := by
      dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
    have h1 : (&1 : pairProjLang.Term (Empty ⊕ Fin 2)).realize
        (Sum.elim default (Fin.snoc (Fin.snoc default z₁) z₂)) = z₂ := by
      dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
    rw [realize_pairProjFunc1 PairProjFunc.projF z₁ _ &0 h0,
      realize_pairProjFunc1 PairProjFunc.projF z₂ _ &1 h1,
      realize_pairProjFunc1 PairProjFunc.projG z₁ _ &0 h0,
      realize_pairProjFunc1 PairProjFunc.projG z₂ _ &1 h1, h0, h1]
    tauto
  have hsurj : M' ⊨ projPairSurjSentence ↔ ∀ x y : M',
      Structure.RelMap (L := pairProjLang) PairProjRel.isU ![x] →
      Structure.RelMap (L := pairProjLang) PairProjRel.isU ![y] →
      x ≠ y →
      ∃ z : M',
        Structure.RelMap (L := pairProjLang) PairProjRel.isV ![z] ∧
        Structure.funMap (L := pairProjLang) PairProjFunc.projF ![z] = x ∧
        Structure.funMap (L := pairProjLang) PairProjFunc.projG ![z] = y := by
    simp only [projPairSurjSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, realize_isUTerm, realize_isVTerm]
    refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
    have h0 : (&0 : pairProjLang.Term (Empty ⊕ Fin 2)).realize
        (Sum.elim default (Fin.snoc (Fin.snoc default x) y)) = x := by
      dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
    have h1 : (&1 : pairProjLang.Term (Empty ⊕ Fin 2)).realize
        (Sum.elim default (Fin.snoc (Fin.snoc default x) y)) = y := by
      dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
    rw [h0, h1]
    constructor
    · intro h hx hy hne
      obtain ⟨z, ⟨hzV, hzf⟩, hzg⟩ := h ⟨⟨hx, hy⟩, hne⟩
      have h2z : (&2 : pairProjLang.Term (Empty ⊕ Fin 3)).realize
          (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) y) z)) = z := by
        dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
      have h0x : (&0 : pairProjLang.Term (Empty ⊕ Fin 3)).realize
          (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) y) z)) = x := by
        dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
      have h1y : (&1 : pairProjLang.Term (Empty ⊕ Fin 3)).realize
          (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) y) z)) = y := by
        dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
      rw [realize_pairProjFunc1 PairProjFunc.projF z _ &2 h2z, h0x] at hzf
      rw [realize_pairProjFunc1 PairProjFunc.projG z _ &2 h2z, h1y] at hzg
      rw [h2z] at hzV
      exact ⟨z, hzV, hzf, hzg⟩
    · intro h ⟨⟨hx, hy⟩, hne⟩
      obtain ⟨z, hzV, hzf, hzg⟩ := h hx hy hne
      have h2z : (&2 : pairProjLang.Term (Empty ⊕ Fin 3)).realize
          (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) y) z)) = z := by
        dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
      have h0x : (&0 : pairProjLang.Term (Empty ⊕ Fin 3)).realize
          (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) y) z)) = x := by
        dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
      have h1y : (&1 : pairProjLang.Term (Empty ⊕ Fin 3)).realize
          (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) y) z)) = y := by
        dsimp only [Function.comp_apply]; rw [Term.realize_var, Sum.elim_inr]; rfl
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · rwa [h2z]
      · rwa [realize_pairProjFunc1 PairProjFunc.projF z _ &2 h2z, h0x]
      · rwa [realize_pairProjFunc1 PairProjFunc.projG z _ &2 h2z, h1y]
  have hinf : (∀ n : ℕ, M' ⊨ infUSentence n) ↔ Infinite (SortU M') := by
    have hspec (n : ℕ) : M' ⊨ infUSentence n ↔
        ∃ f : Fin n → SortU M', Function.Injective f := by
      rw [Sentence.Realize, infUSentence, BoundedFormula.realize_exs]
      simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_isUTerm]
      constructor
      · rintro ⟨xs, hU, hne⟩
        have hU' (i : Fin n) : Structure.RelMap (L := pairProjLang) PairProjRel.isU ![xs i] := by
          simpa using hU i
        refine ⟨fun i ↦ ⟨xs i, hU' i⟩, fun i j hij ↦ ?_⟩
        by_contra hne_ij
        rcases lt_or_gt_of_ne hne_ij with hlt | hlt
        · have h := hne ⟨(i, j), hlt⟩
          simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr] at h
          exact h (congrArg Subtype.val hij)
        · have h := hne ⟨(j, i), hlt⟩
          simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr] at h
          exact h (congrArg Subtype.val hij.symm)
      · rintro ⟨f, hf⟩
        refine ⟨fun i ↦ (f i).1, fun i ↦ ?_, fun ⟨⟨i, j⟩, hlt⟩ ↦ ?_⟩
        · simpa using (f i).2
        · simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr]
          exact fun h ↦ hlt.ne (hf (Subtype.ext h))
    constructor
    · intro hn
      refine Infinite.of_not_fintype fun instFin ↦ ?_
      obtain ⟨f, hf⟩ := (hspec (Fintype.card (SortU M') + 1)).mp (hn _)
      have hle := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fin] at hle; omega
    · intro hInf n
      exact (hspec n).mpr ⟨fun i ↦ Infinite.natEmbedding (SortU M') i.1,
        fun i j hij ↦ Fin.ext ((Infinite.natEmbedding (SortU M')).injective hij)⟩
  rw [Theory.model_iff]
  constructor
  · intro hmod
    refine ⟨hpart.mp (hmod sortPartSentence (by simp [pairProjTheory])),
      hinf.mp (fun n ↦ hmod (infUSentence n) (Or.inr ⟨n, rfl⟩)),
      honU.mp (hmod projOnUSentence (by simp [pairProjTheory])),
      hoff.mp (hmod projTypingOffDiagSentence (by simp [pairProjTheory])),
      hinj.mp (hmod projPairInjSentence (by simp [pairProjTheory])),
      hsurj.mp (hmod projPairSurjSentence (by simp [pairProjTheory]))⟩
  · rintro ⟨hp, hi, ho, hof, hij, hsj⟩
    rintro σ (hmem | ⟨n, rfl⟩)
    · rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact hpart.mpr hp
      · exact honU.mpr ho
      · exact hoff.mpr hof
      · exact hinj.mpr hij
      · exact hsurj.mpr hsj
    · exact hinf.mpr hi n

/-- For every `M ⊨ infSetTheory`, `PairProjCarrier M` models `pairProjTheory`. -/
theorem pairProjCarrier_models_pairProjTheory (M : Type w) [Language.empty.Structure M]
    [M ⊨ infSetTheory] : PairProjCarrier M ⊨ pairProjTheory := by
  have hinfM : Infinite M := infinite_of_models_infSetTheory M
  rw [model_pairProjTheory_iff]
  refine ⟨fun m ↦ by cases m <;> simp [Structure.RelMap], ?_, ?_, ?_, ?_, ?_⟩
  · exact Infinite.of_injective (fun m : M ↦ (⟨Sum.inl m, rfl⟩ : SortU (PairProjCarrier M)))
      fun a b h ↦ Sum.inl.inj (congrArg Subtype.val h)
  · rintro (u | v) hu
    · exact ⟨rfl, rfl⟩
    · cases hu
  · rintro (u | ⟨⟨a, b⟩, hab⟩) hv
    · cases hv
    · exact ⟨rfl, rfl, fun h ↦ hab (Sum.inl.inj h)⟩
  · rintro (u₁ | ⟨⟨a₁, b₁⟩, h₁⟩) (u₂ | ⟨⟨a₂, b₂⟩, h₂⟩) hv₁ hv₂ hf hg
    · cases hv₁
    · cases hv₁
    · cases hv₂
    · have ha : a₁ = a₂ := Sum.inl.inj hf
      have hb : b₁ = b₂ := Sum.inl.inj hg
      subst ha hb; rfl
  · rintro (u₁ | v₁) (u₂ | v₂) hu₁ hu₂ hne
    · refine ⟨Sum.inr ⟨(u₁, u₂), fun h ↦ hne (congrArg Sum.inl h)⟩, rfl, rfl, rfl⟩
    · cases hu₂
    · cases hu₁
    · cases hu₁

/-- Every `M' ⊨ pairProjTheory` has an infinite sort `SortU M'`. -/
lemma infinite_sortU_of_models_pairProjTheory (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] : Infinite (SortU M') :=
  ((model_pairProjTheory_iff M').mp inferInstance).2.1

/-- Every `M' ⊨ pairProjTheory` is nonempty (via its infinite sort `SortU M'`). -/
lemma nonempty_of_models_pairProjTheory (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] : Nonempty M' := by
  obtain ⟨u⟩ := (infinite_sortU_of_models_pairProjTheory M').nonempty
  exact ⟨u.1⟩

/-- For every `M' ⊨ pairProjTheory`, `(SortU M')` over `Language.empty` models `infSetTheory`. -/
theorem sortU_models_infSetTheory (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] [Language.empty.Structure (SortU M')] :
    SortU M' ⊨ infSetTheory := by
  rw [model_infSetTheory_iff]
  exact infinite_sortU_of_models_pairProjTheory M'

/-! ### 3. Two-Sorted `pairProjMSLang` and Unified Single-Sorted Theory `pairProjUnifiedTheory` -/

/-- The two sorts $U$ and $V$ of the paper's two-sorted language $\mathcal{L}'$. -/
inductive PairSort : Type
  /-- The base infinite-set sort $U$. -/
  | u : PairSort
  /-- The off-diagonal pair sort $V$. -/
  | v : PairSort
  deriving DecidableEq

/-- `PairSort` is finite of cardinality `2`. -/
instance instFintypePairSort : Fintype PairSort :=
  Fintype.ofEquiv Bool
    ⟨fun b ↦ if b then .v else .u, fun | .u => false | .v => true,
      fun b ↦ by cases b <;> rfl, fun s ↦ by cases s <;> rfl⟩

/-- Function symbols of the two-sorted language `pairProjMSLang`: $f, g \colon V \to U$. -/
inductive PairMSFunc : (n : ℕ) → (Fin n → PairSort) → PairSort → Type
  /-- First coordinate projection $f \colon V \to U$. -/
  | f : PairMSFunc 1 (fun _ ↦ .v) .u
  /-- Second coordinate projection $g \colon V \to U$. -/
  | g : PairMSFunc 1 (fun _ ↦ .v) .u

/-- The paper's genuine two-sorted language $\mathcal{L}'$ with sorts $U, V$ and projections
$f, g \colon V \to U$. -/
@[reducible, expose] def pairProjMSLang : MSLanguage.{0, 0, 0} PairSort where
  Functions := PairMSFunc
  Relations _ _ := Empty

private def bvarReplicateU :
    ∀ (n : ℕ), Fin n → MSLanguage.BVar (List.replicate n PairSort.u) PairSort.u
  | 0, i => i.elim0
  | n + 1, i => Fin.cases .zero (fun j ↦ .succ (bvarReplicateU n j)) i

private def msListInf {L : MSLanguage.{0, 0, 0} PairSort}
    {α : PairSort → Type} {Γ : List PairSort} :
    List (L.MSBoundedFormula α Γ) → L.MSBoundedFormula α Γ
  | [] => ⊤
  | φ :: fs => φ ⊓ msListInf fs

private lemma realize_msListInf {L : MSLanguage.{0, 0, 0} PairSort}
    {N : PairSort → Type w} [L.MSStructure N] {α : PairSort → Type} {Γ : List PairSort}
    (v : ∀ s, α s → N s) (xs : ∀ ⦃s⦄, MSLanguage.BVar Γ s → N s)
    (fs : List (L.MSBoundedFormula α Γ)) :
    (msListInf fs).Realize v xs ↔ ∀ φ ∈ fs, φ.Realize v xs := by
  induction fs with
  | nil => simp [msListInf]
  | cons φ fs ih =>
    simp only [msListInf, MSLanguage.MSBoundedFormula.realize_inf, ih, List.mem_cons,
      forall_eq_or_imp]

private def msExsU : ∀ k : ℕ,
    pairProjMSLang.MSBoundedFormula (fun _ ↦ Empty) (List.replicate k PairSort.u) →
      MSLanguage.MSSentence pairProjMSLang
  | 0, φ => φ
  | k + 1, φ => msExsU k (φ.ex .u)

private def vecToReplicateEnv {N : PairSort → Type w} :
    ∀ {k : ℕ} (_xs : Fin k → N .u),
      ∀ ⦃s⦄, MSLanguage.BVar (List.replicate k PairSort.u) s → N s
  | 0, _, _, b => nomatch b
  | _ + 1, xs, _, .zero => xs 0
  | _ + 1, xs, _, .succ b => vecToReplicateEnv (fun j ↦ xs j.succ) b

private lemma vecToReplicateEnv_bvarReplicateU {N : PairSort → Type w} :
    ∀ {k : ℕ} (xs : Fin k → N .u) (i : Fin k),
      vecToReplicateEnv xs (bvarReplicateU k i) = xs i
  | 0, _, i => i.elim0
  | n + 1, xs, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · exact vecToReplicateEnv_bvarReplicateU (fun r ↦ xs r.succ) j

private lemma vecToReplicateEnv_cons {N : PairSort → Type w} {k : ℕ} (a : N .u)
    (xs : Fin k → N .u) :
    vecToReplicateEnv (Fin.cons a xs) = MSLanguage.BVar.cons a (vecToReplicateEnv xs) := by
  funext s b
  cases b with
  | zero => rfl
  | succ b' => rfl

private lemma realize_msExsU {N : PairSort → Type w} [pairProjMSLang.MSStructure N] :
    ∀ (k : ℕ)
      (φ : pairProjMSLang.MSBoundedFormula (fun _ ↦ Empty) (List.replicate k PairSort.u)),
      MSLanguage.MSSentence.Realize N (msExsU k φ) ↔
        ∃ xs : Fin k → N .u, φ.Realize (fun _ ↦ Empty.elim) (vecToReplicateEnv xs)
  | 0, φ => by
    simp only [msExsU, MSLanguage.MSSentence.realize_iff]
    constructor
    · intro h; exact ⟨Fin.elim0, by
        rwa [MSLanguage.BVar.eq_elimNil (vecToReplicateEnv Fin.elim0)]⟩
    · rintro ⟨xs, h⟩; rwa [MSLanguage.BVar.eq_elimNil (vecToReplicateEnv xs)] at h
  | k + 1, φ => by
    dsimp only [msExsU]
    rw [realize_msExsU k (φ.ex .u)]
    constructor
    · rintro ⟨xs, h⟩
      rw [MSLanguage.MSBoundedFormula.realize_ex] at h
      obtain ⟨a, ha⟩ := h
      refine ⟨Fin.cons a xs, ?_⟩
      rwa [vecToReplicateEnv_cons]
    · rintro ⟨xs, h⟩
      refine ⟨fun j ↦ xs j.succ, ?_⟩
      rw [MSLanguage.MSBoundedFormula.realize_ex]
      refine ⟨xs 0, ?_⟩
      have hcons : Fin.cons (xs 0) (fun j : Fin k ↦ xs j.succ) = xs := by
        ext i; refine Fin.cases rfl (fun j ↦ rfl) i
      rwa [← vecToReplicateEnv_cons, hcons]

/-- Multi-sorted axiom schema asserting `N .u` has at least `n` distinct elements. -/
def msInfUSentence (n : ℕ) : MSLanguage.MSSentence pairProjMSLang :=
  let pairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun i ↦
      (List.finRange n).filterMap fun j ↦ if i < j then some (i, j) else none
  msExsU n (msListInf (pairs.map fun p ↦
    MSLanguage.MSBoundedFormula.not
      (MSLanguage.MSBoundedFormula.equal
        (MSLanguage.MSTerm.var (Sum.inr (bvarReplicateU n p.1)))
        (MSLanguage.MSTerm.var (Sum.inr (bvarReplicateU n p.2))))))

/-- Multi-sorted axiom asserting `∀ z : V, f(z) ≠ g(z)`. -/
def msOffDiagSentence : MSLanguage.MSSentence pairProjMSLang :=
  .all PairSort.v (MSLanguage.MSBoundedFormula.not (MSLanguage.MSBoundedFormula.equal
    (.func (L := pairProjMSLang) PairMSFunc.f fun _ ↦ .var (Sum.inr .zero))
    (.func (L := pairProjMSLang) PairMSFunc.g fun _ ↦ .var (Sum.inr .zero))))

/-- Multi-sorted axiom asserting injectivity of `(f, g) : V → U × U`. -/
def msPairInjSentence : MSLanguage.MSSentence pairProjMSLang :=
  .all PairSort.v (.all PairSort.v
    (MSLanguage.MSBoundedFormula.imp
      ((MSLanguage.MSBoundedFormula.equal
          (.func (L := pairProjMSLang) PairMSFunc.f fun _ ↦ .var (Sum.inr .zero))
          (.func (L := pairProjMSLang) PairMSFunc.f fun _ ↦ .var (Sum.inr (.succ .zero)))) ⊓
        (MSLanguage.MSBoundedFormula.equal
          (.func (L := pairProjMSLang) PairMSFunc.g fun _ ↦ .var (Sum.inr .zero))
          (.func (L := pairProjMSLang) PairMSFunc.g fun _ ↦ .var (Sum.inr (.succ .zero)))))
      (MSLanguage.MSBoundedFormula.equal
        (.var (Sum.inr .zero)) (.var (Sum.inr (.succ .zero))))))

/-- Multi-sorted axiom asserting surjectivity of `(f, g)` onto `(U × U) \ Δ_U`. -/
def msPairSurjSentence : MSLanguage.MSSentence pairProjMSLang :=
  .all PairSort.u (.all PairSort.u
    (MSLanguage.MSBoundedFormula.imp
      (MSLanguage.MSBoundedFormula.not (MSLanguage.MSBoundedFormula.equal
        (.var (Sum.inr .zero)) (.var (Sum.inr (.succ .zero)))))
      (MSLanguage.MSBoundedFormula.ex PairSort.v
        ((MSLanguage.MSBoundedFormula.equal
            (.func (L := pairProjMSLang) PairMSFunc.f fun _ ↦ .var (Sum.inr .zero))
            (.var (Sum.inr (.succ .zero)))) ⊓
          (MSLanguage.MSBoundedFormula.equal
            (.func (L := pairProjMSLang) PairMSFunc.g fun _ ↦ .var (Sum.inr .zero))
            (.var (Sum.inr (.succ (.succ .zero)))))))))

/-- The paper's genuine two-sorted theory $T'$ over `pairProjMSLang`. -/
def pairProjMSTheory : MSLanguage.MSTheory pairProjMSLang :=
  { msOffDiagSentence, msPairInjSentence, msPairSurjSentence } ∪ Set.range msInfUSentence

/-- Single-sorted relational unification
`pairProjMSLang.sortTypingTheory ∪ pairProjMSTheory.unifySorts` of `pairProjMSTheory`. -/
def pairProjUnifiedTheory : pairProjMSLang.unifySorts.Theory :=
  pairProjMSLang.sortTypingTheory ∪ pairProjMSTheory.unifySorts

/-- Semantic characterization of two-sorted models of `pairProjMSTheory`. -/
theorem models_pairProjMSTheory_iff (N : PairSort → Type w) [pairProjMSLang.MSStructure N] :
    MSLanguage.MSTheory.Models N pairProjMSTheory ↔
      Infinite (N .u) ∧
      (∀ z : N .v,
        MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.f (fun _ ↦ z) ≠
          MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.g (fun _ ↦ z)) ∧
      (∀ z₁ z₂ : N .v,
        MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.f (fun _ ↦ z₁) =
          MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.f (fun _ ↦ z₂) →
        MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.g (fun _ ↦ z₁) =
          MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.g (fun _ ↦ z₂) →
        z₁ = z₂) ∧
      (∀ x y : N .u, x ≠ y → ∃ z : N .v,
        MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.f (fun _ ↦ z) = x ∧
        MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.g (fun _ ↦ z) = y) := by
  have hoff : MSLanguage.MSSentence.Realize N msOffDiagSentence ↔ ∀ z : N .v,
      MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.f (fun _ ↦ z) ≠
        MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.g (fun _ ↦ z) := by
    simp only [msOffDiagSentence, MSLanguage.MSSentence.realize_iff,
      MSLanguage.MSBoundedFormula.realize_all, MSLanguage.MSBoundedFormula.realize_not,
      MSLanguage.MSBoundedFormula.realize_equal, MSLanguage.MSTerm.realize_func,
      MSLanguage.MSTerm.realize_var, Sum.elim_inr, MSLanguage.BVar.cons_zero]
  have hinj : MSLanguage.MSSentence.Realize N msPairInjSentence ↔ ∀ z₁ z₂ : N .v,
      MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.f (fun _ ↦ z₁) =
        MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.f (fun _ ↦ z₂) →
      MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.g (fun _ ↦ z₁) =
        MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.g (fun _ ↦ z₂) →
      z₁ = z₂ := by
    simp only [msPairInjSentence, MSLanguage.MSSentence.realize_iff,
      MSLanguage.MSBoundedFormula.realize_all, MSLanguage.MSBoundedFormula.realize_imp,
      MSLanguage.MSBoundedFormula.realize_inf, MSLanguage.MSBoundedFormula.realize_equal,
      MSLanguage.MSTerm.realize_func, MSLanguage.MSTerm.realize_var, Sum.elim_inr,
      MSLanguage.BVar.cons_zero, MSLanguage.BVar.cons_succ]
    constructor
    · intro h z₁ z₂ hf hg; exact h z₂ z₁ ⟨hf, hg⟩
    · intro h z₁ z₂ ⟨hf, hg⟩; exact h z₂ z₁ hf hg
  have hsurj : MSLanguage.MSSentence.Realize N msPairSurjSentence ↔ ∀ x y : N .u, x ≠ y →
      ∃ z : N .v,
        MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.f (fun _ ↦ z) = x ∧
        MSLanguage.MSStructure.funMap (L := pairProjMSLang) PairMSFunc.g (fun _ ↦ z) = y := by
    simp only [msPairSurjSentence, MSLanguage.MSSentence.realize_iff,
      MSLanguage.MSBoundedFormula.realize_all, MSLanguage.MSBoundedFormula.realize_imp,
      MSLanguage.MSBoundedFormula.realize_not, MSLanguage.MSBoundedFormula.realize_ex,
      MSLanguage.MSBoundedFormula.realize_inf, MSLanguage.MSBoundedFormula.realize_equal,
      MSLanguage.MSTerm.realize_func, MSLanguage.MSTerm.realize_var, Sum.elim_inr,
      MSLanguage.BVar.cons_zero, MSLanguage.BVar.cons_succ]
    constructor
    · intro h x y hne; exact h y x hne
    · intro h y x hne; exact h x y hne
  have hinf : (∀ n : ℕ, MSLanguage.MSSentence.Realize N (msInfUSentence n)) ↔
      Infinite (N .u) := by
    have hspec (n : ℕ) : MSLanguage.MSSentence.Realize N (msInfUSentence n) ↔
        ∃ xs : Fin n → N .u, Function.Injective xs := by
      dsimp only [msInfUSentence]
      rw [realize_msExsU n]
      refine exists_congr fun xs ↦ ?_
      rw [realize_msListInf]
      simp only [List.mem_map, List.mem_flatMap, List.mem_finRange, List.mem_filterMap,
        true_and]
      constructor
      · intro h i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hmem := h _ ⟨(i, j), ⟨i, j, by simp [hlt]⟩, rfl⟩
          simp only [MSLanguage.MSBoundedFormula.realize_not,
            MSLanguage.MSBoundedFormula.realize_equal, MSLanguage.MSTerm.realize_var,
            Sum.elim_inr, vecToReplicateEnv_bvarReplicateU] at hmem
          exact hmem hij
        · have hmem := h _ ⟨(j, i), ⟨j, i, by simp [hlt]⟩, rfl⟩
          simp only [MSLanguage.MSBoundedFormula.realize_not,
            MSLanguage.MSBoundedFormula.realize_equal, MSLanguage.MSTerm.realize_var,
            Sum.elim_inr, vecToReplicateEnv_bvarReplicateU] at hmem
          exact hmem hij.symm
      · rintro hinj _ ⟨⟨i, j⟩, ⟨a, b, hmem⟩, rfl⟩
        split_ifs at hmem with hlt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hmem)
        simp only [MSLanguage.MSBoundedFormula.realize_not,
          MSLanguage.MSBoundedFormula.realize_equal, MSLanguage.MSTerm.realize_var,
          Sum.elim_inr, vecToReplicateEnv_bvarReplicateU]
        exact fun heq ↦ hlt.ne (hinj heq)
    constructor
    · intro hn
      refine Infinite.of_not_fintype fun instFin ↦ ?_
      obtain ⟨f, hf⟩ := (hspec (Fintype.card (N .u) + 1)).mp (hn _)
      have hle := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fin] at hle; omega
    · intro hInf n
      exact (hspec n).mpr ⟨fun i ↦ Infinite.natEmbedding (N .u) i.1,
        fun i j hij ↦ Fin.ext ((Infinite.natEmbedding (N .u)).injective hij)⟩
  rw [MSLanguage.MSTheory.models_iff]
  constructor
  · intro hmod
    refine ⟨hinf.mp (fun n ↦ hmod (msInfUSentence n) (Or.inr ⟨n, rfl⟩)),
      hoff.mp (hmod msOffDiagSentence (by simp [pairProjMSTheory])),
      hinj.mp (hmod msPairInjSentence (by simp [pairProjMSTheory])),
      hsurj.mp (hmod msPairSurjSentence (by simp [pairProjMSTheory]))⟩
  · rintro ⟨hi, hof, hij, hsj⟩
    rintro σ (hmem | ⟨n, rfl⟩)
    · rcases hmem with rfl | rfl | rfl
      · exact hoff.mpr hof
      · exact hinj.mpr hij
      · exact hsurj.mpr hsj
    · exact hinf.mpr hi n

/-- Two-sorted carrier `(SortU M', SortV M')` induced by any `pairProjLang`-structure `M'`. -/
@[reducible, expose] def pairProjMSCarrierOfModel (M' : Type w)
    [pairProjLang.Structure M'] : PairSort → Type w
  | .u => SortU M'
  | .v => SortV M'

/-- Induced two-sorted `pairProjMSLang.MSStructure` on `pairProjMSCarrierOfModel M'`. -/
noncomputable instance instMSStructureOfModel (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] :
    pairProjMSLang.MSStructure (pairProjMSCarrierOfModel M') where
  funMap {n σ s} fn xs := by
    have hprop := ((model_pairProjTheory_iff M').mp inferInstance).2.2.2.1
    cases fn with
    | f =>
      exact ⟨Structure.funMap (L := pairProjLang) PairProjFunc.projF ![(xs 0).1],
        (hprop (xs 0).1 (xs 0).2).1⟩
    | g =>
      exact ⟨Structure.funMap (L := pairProjLang) PairProjFunc.projG ![(xs 0).1],
        (hprop (xs 0).1 (xs 0).2).2.1⟩
  relMap r := Empty.elim r

/-- The two-sorted structure induced by any `M' ⊨ pairProjTheory` models `pairProjMSTheory`. -/
theorem pairProjMSCarrierOfModel_models (M' : Type w) [pairProjLang.Structure M']
    [M' ⊨ pairProjTheory] :
    MSLanguage.MSTheory.Models (pairProjMSCarrierOfModel M') pairProjMSTheory := by
  have hm := (model_pairProjTheory_iff M').mp inferInstance
  rw [models_pairProjMSTheory_iff]
  refine ⟨hm.2.1, fun z hfz ↦ (hm.2.2.2.1 z.1 z.2).2.2 (congrArg Subtype.val hfz),
    fun z₁ z₂ hf hg ↦ Subtype.ext (hm.2.2.2.2.1 z₁.1 z₂.1 z₁.2 z₂.2
      (congrArg Subtype.val hf) (congrArg Subtype.val hg)),
    fun x y hne ↦ ?_⟩
  obtain ⟨z, hzV, hfz, hgz⟩ := hm.2.2.2.2.2 x.1 y.1 x.2 y.2 (fun h ↦ hne (Subtype.ext h))
  exact ⟨⟨z, hzV⟩, Subtype.ext hfz, Subtype.ext hgz⟩

/-- Two-sorted structure `(U, OffDiag U)` associated to a carrier `U`. -/
@[reducible, expose] def pairProjMSPair (U : Type w) : PairSort → Type w
  | .u => U
  | .v => OffDiag U

/-- Canonical two-sorted `pairProjMSLang.MSStructure` on `pairProjMSPair U`. -/
instance instMSStructurePairProjMSPair (U : Type w) :
    pairProjMSLang.MSStructure (pairProjMSPair U) where
  funMap {n σ s} fn xs := by
    cases fn with
    | f => exact (xs 0).1.1
    | g => exact (xs 0).1.2
  relMap r := Empty.elim r

/-- For every `M ⊨ infSetTheory`, `pairProjMSPair M` models `pairProjMSTheory`. -/
theorem pairProjMSPair_models (M : Type w) [Language.empty.Structure M] [M ⊨ infSetTheory] :
    MSLanguage.MSTheory.Models (pairProjMSPair M) pairProjMSTheory := by
  rw [models_pairProjMSTheory_iff]
  refine ⟨infinite_of_models_infSetTheory M, fun v ↦ v.2,
    fun z₁ z₂ hf hg ↦ Subtype.ext (Prod.ext hf hg),
    fun x y hne ↦ ⟨⟨(x, y), hne⟩, rfl, rfl⟩⟩

/-- For every `M ⊨ infSetTheory`, the unified disjoint union `Σ s, pairProjMSPair M s` models
`pairProjUnifiedTheory`. -/
theorem unified_pairProjMSPair_models (M : Type w) [Language.empty.Structure M]
    [M ⊨ infSetTheory] :
    (Σ s : PairSort, pairProjMSPair M s) ⊨ pairProjUnifiedTheory := by
  have hmod := pairProjMSPair_models M
  have hsort : ∀ τ ∈ pairProjMSLang.sortTypingTheory,
      (Σ s : PairSort, pairProjMSPair M s) ⊨ τ :=
    (MSLanguage.isSortTyped_iff_realize_sortTypingTheory _).mp
      (MSLanguage.isSortTyped_unifySorts pairProjMSLang (pairProjMSPair M))
  have hunif : ∀ τ ∈ pairProjMSTheory.unifySorts,
      (Σ s : PairSort, pairProjMSPair M s) ⊨ τ :=
    (MSLanguage.MSTheory.models_unifySorts_iff pairProjMSTheory).mp hmod
  exact ⟨fun τ hτ ↦ hτ.elim (hsort τ) (hunif τ)⟩

/-- Every single-sorted unified model `W ⊨ pairProjUnifiedTheory` recovers a two-sorted model of
`pairProjMSTheory` via `MSLanguage.RecoverSort`. -/
theorem recoverSort_models_of_models_pairProjUnifiedTheory (W : Type w)
    [pairProjMSLang.unifySorts.Structure W] [hWmod : W ⊨ pairProjUnifiedTheory] :
    ∃ hW : MSLanguage.IsSortTyped pairProjMSLang W,
      @MSLanguage.MSTheory.Models PairSort pairProjMSLang
        (MSLanguage.RecoverSort pairProjMSLang W) hW.recoverMSStructure pairProjMSTheory := by
  have hsort : ∀ τ ∈ pairProjMSLang.sortTypingTheory, W ⊨ τ :=
    fun τ hτ ↦ hWmod.realize_of_mem τ (Or.inl hτ)
  have hW : MSLanguage.IsSortTyped pairProjMSLang W :=
    (MSLanguage.isSortTyped_iff_realize_sortTypingTheory W).mpr hsort
  let _ : pairProjMSLang.MSStructure (MSLanguage.RecoverSort pairProjMSLang W) :=
    hW.recoverMSStructure
  refine ⟨hW, ?_⟩
  rw [MSLanguage.MSTheory.models_iff]
  intro σ hσ
  exact (hW.realize_recover_iff σ).mpr
    (hWmod.realize_of_mem _ (Or.inr (MSLanguage.MSTheory.mem_unifySorts_iff.mpr ⟨σ, hσ, rfl⟩)))

end Papers.arxiv_2309_11598
