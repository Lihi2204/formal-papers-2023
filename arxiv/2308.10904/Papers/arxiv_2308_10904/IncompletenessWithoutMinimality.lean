module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuhair A. Al-Johar, "An alternative proof
   of Godel's first incompleteness theorem", arXiv:2308.10904, https://arxiv.org/abs/2308.10904v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10904.IncompletenessWithMinimality

import PaperLib.ModelTheory.SequentialTheory.TheoryR

/-!
# Al-Johar's Proof of Gödel's First Incompleteness Theorem (Without Minimality)

This module formalizes Al-Johar's induction-free incompleteness proof, which replaces the
least-number operator in $E_s(v)$ and $\mathrm{remote}(y)$ with existential bounds, proves the
corresponding versions of Lemma I and Lemma II without invoking `SatisfiesLeastNumberPrinciple`,
constructs the fixed-point sentence
$\sigma \iff \forall x (\mathrm{Proof}_T(x, ^o\ulcorner \sigma \urcorner) \to
\exists y : \mathrm{remote}(y) \land \mathrm{Proof}_T(x, y))$,
and establishes incompleteness over Robinson's base theory `paMinusTheory` (without induction).

## Main declarations

- `Papers.arxiv_2308_10904.extensionTemplateNoMin`,
  `Papers.arxiv_2308_10904.extensionFormulaNoMin`,
  `Papers.arxiv_2308_10904.extensionDiagSentenceNoMin`,
  `Papers.arxiv_2308_10904.extensionDiagCodeMapNoMin`,
  `Papers.arxiv_2308_10904.realize_dgnFormulaOfGraph_noMin_iff`: modified extension form
  $E_s(v)$, its diagonal sentence $D(E_s(v))$, primitive-recursive code map, and graph
  specification without minimality.
- `Papers.arxiv_2308_10904.remoteFormulaNoMin`,
  `Papers.arxiv_2308_10904.hilbertProves_remoteNoMin_of_hilbertProves_not_diag`,
  `Papers.arxiv_2308_10904.hilbertProves_not_remoteNoMin_of_hilbertProves_diag`,
  `Papers.arxiv_2308_10904.lemmaI_noMin`,
  `Papers.arxiv_2308_10904.lemmaII_noMin`: induction-free remote predicate and analogues of
  Lemmas I and II.
- `Papers.arxiv_2308_10904.alJoharNoMinTemplate`,
  `Papers.arxiv_2308_10904.alJoharSentenceNoMin`,
  `Papers.arxiv_2308_10904.not_hilbertProves_alJoharSentenceNoMin`,
  `Papers.arxiv_2308_10904.incompleteness_without_minimality`: Al-Johar's incompleteness proof
  without minimality.
- `Papers.arxiv_2308_10904.exists_representsFunction_of_paMinus`,
  `Papers.arxiv_2308_10904.exists_representsProofPred_of_paMinus`,
  `Papers.arxiv_2308_10904.incompleteness_without_minimality_of_paMinus`,
  `Papers.arxiv_2308_10904.paMinusTheory_incomplete_without_minimality`,
  `Papers.arxiv_2308_10904.peanoTheory_incomplete_without_minimality`: representability over
  `paMinusTheory` and concrete undecidability of `alJoharSentenceNoMin` in `paMinusTheory` and
  `peanoTheory`.

## Source correspondence

- `arXiv:2308.10904`, Section 3 (modified extension formula $E_s(v)$, modified predicate
  $\mathrm{remote}(y)$, analogues of Lemma I and Lemma II, and fixed-point sentence $\sigma$
  without minimality) and Section 4 (computable diagonal map $h$ for the non-minimality form).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_10904

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula FirstOrder.Arithmetic
open PaperLib.FirstOrder.Language.BoundedFormula (weakenLast)
open PaperLib.FirstOrder.Language.Theory
  (HilbertProves IsSyntacticallyConsistent hilbertProves_iff_exists_proofSeq
    hilbertProves_iff_models isSyntacticallyConsistent_iff_isSatisfiable)

private lemma hilbertProves_of_models_paMinusNoMin {T : Language.arithmetic.Theory}
    (hPA : paMinusTheory ⊆ T) (σ : Language.arithmetic.Sentence)
    (h : ∀ (M : Type) [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
      [Nonempty M] [M ⊨ T] [M ⊨ paMinusTheory], M ⊨ σ) :
    HilbertProves T σ := by
  refine hilbertProves_iff_models.mpr <| Theory.models_sentence_iff.mpr fun M ↦ ?_
  have hM : ↑M ⊨ paMinusTheory := (Theory.model_iff paMinusTheory).mpr fun _τ hτ ↦
    Theory.realize_sentence_of_mem T (hPA hτ)
  let _ := commSemiringOfPaMinus M
  let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  let _ : ↑M ⊨ paMinusTheory := hM
  exact h M

private lemma false_of_isSyntacticallyConsistent_paMinusNoMin {T : Language.arithmetic.Theory}
    (hPA : paMinusTheory ⊆ T) (hCon : IsSyntacticallyConsistent T)
    (h : ∀ (M : Type) [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
      [Nonempty M] [M ⊨ T] [M ⊨ paMinusTheory], False) : False := by
  obtain ⟨M⟩ := (isSyntacticallyConsistent_iff_isSatisfiable (T := T)).mp hCon
  have hM : ↑M ⊨ paMinusTheory := (Theory.model_iff paMinusTheory).mpr fun _τ hτ ↦
    Theory.realize_sentence_of_mem T (hPA hτ)
  let _ := commSemiringOfPaMinus M
  let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  let _ : ↑M ⊨ paMinusTheory := hM
  exact h M

private lemma fin_snoc_default1NoMin {α : Type*} (x : α) :
    Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc1NoMin {α : Type*} (a b : α) :
    Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc2NoMin {α : Type*} (a b c : α) :
    Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc3NoMin {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma realize_subst1NoMin {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 1)
    (t₀ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k; rfl

private lemma realize_subst2NoMin {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k <;> rfl

private lemma realize_subst1_bvarNoMin {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 1) (i : Fin n) (xs : Fin n → M) :
    (φ.substBound ![&i]).Realize Empty.elim xs ↔ φ.Realize Empty.elim ![xs i] := by
  rw [realize_subst1NoMin]; rfl

private lemma realize_subst2_bvarNoMin {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 2) (i j : Fin n) (xs : Fin n → M) :
    (φ.substBound ![&i, &j]).Realize Empty.elim xs ↔ φ.Realize Empty.elim ![xs i, xs j] := by
  rw [realize_subst2NoMin]; rfl

/-! ### 1. Modified Extension Formula, Code Map, and `Dgn` Without Minimality -/

/-- Binary extension template `extensionTemplateNoMin proofF` in free variables
`(&0 = ⌈s⌉, &1 = v)`, expressing `∀ x, proofF(x, v) → ∃ y, proofF(y, &0) ∧ y ≤ x`. -/
def extensionTemplateNoMin (proofF : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  ∀' (proofF.substBound ![&2, &1] ⟹
    ∃' (proofF.substBound ![&3, &0] ⊓ Term.le (L := Language.arithmetic) (&3) (&2)))

/-- Definitional equation unfolding `extensionTemplateNoMin`. -/
theorem extensionTemplateNoMin_def (proofF : Language.arithmetic.BoundedFormula Empty 2) :
    extensionTemplateNoMin proofF =
      ∀' (proofF.substBound ![&2, &1] ⟹
        ∃' (proofF.substBound ![&3, &0] ⊓ Term.le (L := Language.arithmetic) (&3) (&2))) := rfl

/-- Semantic characterization of `extensionTemplateNoMin proofF` in any compatible structure. -/
theorem realize_extensionTemplateNoMin_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (proofF : Language.arithmetic.BoundedFormula Empty 2) (a b : M) :
    (extensionTemplateNoMin proofF).Realize Empty.elim ![a, b] ↔
      ∀ x : M, proofF.Realize Empty.elim ![x, b] →
        ∃ y : M, proofF.Realize Empty.elim ![y, a] ∧ y ≤ x := by
  simp only [extensionTemplateNoMin, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, Term.realize_le,
    realize_subst2_bvarNoMin, fin_snoc2NoMin, fin_snoc3NoMin, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rfl

/-- Unary extension formula `E_s(v)` without minimality for sentence `s`. -/
def extensionFormulaNoMin (proofF : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence) : Language.arithmetic.BoundedFormula Empty 1 :=
  substSecondNumeral (extensionTemplateNoMin proofF) (encodeSentence s)

/-- Definitional equation unfolding `extensionFormulaNoMin`. -/
theorem extensionFormulaNoMin_def (proofF : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence) :
    extensionFormulaNoMin proofF s =
      substSecondNumeral (extensionTemplateNoMin proofF) (encodeSentence s) := rfl

/-- Diagonal sentence `D(E_s(v))` for the induction-free extension formula `E_s(v)`. -/
def extensionDiagSentenceNoMin (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence) : Language.arithmetic.Sentence :=
  diagExtSentence φDiag (extensionTemplateNoMin proofF) s

/-- Definitional equation unfolding `extensionDiagSentenceNoMin`. -/
theorem extensionDiagSentenceNoMin_def
    (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence) :
    extensionDiagSentenceNoMin φDiag proofF s =
      diagExtSentence φDiag (extensionTemplateNoMin proofF) s := rfl

/-- Fixed-point characterization of `extensionDiagSentenceNoMin φDiag proofF s` in any compatible
model `M ⊨ T`. -/
theorem realize_extensionDiagSentenceNoMin_iff {T : Language.arithmetic.Theory}
    {φDiag : Language.arithmetic.BoundedFormula Empty 2}
    (hDiag : RepresentsFunction T φDiag diagSub)
    (proofF : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence)
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T] :
    (M ⊨ extensionDiagSentenceNoMin φDiag proofF s) ↔
      ∀ x : M,
        proofF.Realize Empty.elim
          ![x, (encodeSentence (extensionDiagSentenceNoMin φDiag proofF s) : M)] →
        ∃ y : M, proofF.Realize Empty.elim ![y, (encodeSentence s : M)] ∧ y ≤ x := by
  rw [extensionDiagSentenceNoMin_def, realize_diagExtSentence_iff hDiag,
    realize_extensionTemplateNoMin_iff]

/-- Computable function `h : ℕ → ℕ` mapping `⌈s⌉` to `⌈D(E_s(v))⌉` for the induction-free
extension template, and `0` on non-sentence codes. -/
noncomputable def extensionDiagCodeMapNoMin
    (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2) (n : ℕ) : ℕ :=
  @ite ℕ (IsFormulaCode 0 n) (Classical.propDecidable _)
    (diagExtCodeMap
      (encodeBoundedFormula (diagExtTemplate φDiag (extensionTemplateNoMin proofF))) n)
    0

/-- Definitional equation unfolding `extensionDiagCodeMapNoMin`. -/
theorem extensionDiagCodeMapNoMin_def
    (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2) (n : ℕ) :
    extensionDiagCodeMapNoMin φDiag proofF n =
      @ite ℕ (IsFormulaCode 0 n) (Classical.propDecidable _)
        (diagExtCodeMap
          (encodeBoundedFormula (diagExtTemplate φDiag (extensionTemplateNoMin proofF))) n)
        0 := rfl

/-- The induction-free diagonal extension code map `extensionDiagCodeMapNoMin φDiag proofF` is
primitive recursive. -/
theorem primrec_extensionDiagCodeMapNoMin
    (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2) :
    Primrec (extensionDiagCodeMapNoMin φDiag proofF) := by
  classical
  let θCode := encodeBoundedFormula (diagExtTemplate φDiag (extensionTemplateNoMin proofF))
  refine (Primrec.ite (primrecRel_isFormulaCode.comp (Primrec.const 0) Primrec.id)
    (primrec_diagExtCodeMap θCode) (Primrec.const 0)).of_eq fun n ↦ ?_
  by_cases h : IsFormulaCode 0 n
  · simp [extensionDiagCodeMapNoMin_def, h, θCode]
  · simp [extensionDiagCodeMapNoMin_def, h]

/-- On every sentence Gödel code `encodeSentence s`, `extensionDiagCodeMapNoMin` evaluates to
`encodeSentence (extensionDiagSentenceNoMin φDiag proofF s)`. -/
@[simp, grind =]
theorem extensionDiagCodeMapNoMin_encodeSentence
    (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence) :
    extensionDiagCodeMapNoMin φDiag proofF (encodeSentence s) =
      encodeSentence (extensionDiagSentenceNoMin φDiag proofF s) := by
  have hfc : IsFormulaCode 0 (encodeSentence s) := ⟨s, rfl⟩
  rw [extensionDiagCodeMapNoMin_def, ite_eq_left_of_eq_true _ _ (eq_true hfc),
    extensionDiagSentenceNoMin_def]
  exact diagExtCodeMap_encodeSentence φDiag (extensionTemplateNoMin proofF) s

/-- Outside sentence Gödel codes, `extensionDiagCodeMapNoMin` returns `0`. -/
theorem extensionDiagCodeMapNoMin_eq_zero_of_not_isFormulaCode
    (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2) {n : ℕ}
    (hn : ¬ IsFormulaCode 0 n) :
    extensionDiagCodeMapNoMin φDiag proofF n = 0 := by
  rw [extensionDiagCodeMapNoMin_def, ite_eq_right_of_eq_false _ _ (eq_false hn)]

/-- Semantic characterization of `dgnFormulaOfGraph graphH` for the induction-free diagonal map in
any compatible model `M ⊨ T`. -/
theorem realize_dgnFormulaOfGraph_noMin_iff {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMapNoMin φDiag proofF))
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T]
    (s : Language.arithmetic.Sentence) (x : M) :
    (dgnFormulaOfGraph graphH).Realize Empty.elim ![x, (encodeSentence s : M)] ↔
      x = (encodeSentence (extensionDiagSentenceNoMin φDiag proofF s) : M) := by
  rw [dgnFormulaOfGraph_def, realize_subst2_bvarNoMin]
  change graphH.Realize Empty.elim ![(encodeSentence s : M), x] ↔ _
  rw [realize_of_representsFunction hGraphH (encodeSentence s) x,
    extensionDiagCodeMapNoMin_encodeSentence]

/-! ### 2. Induction-Free `remote(y)` and Analogues of Lemmas I and II -/

/-- Unary predicate `remoteFormulaNoMin proofF dgn` in free variable `&0 = y` without minimality:
`∃ x, dgn(x, y) ∧ ∃ z, proofF(z, x) ∧ ∀ k, proofF(k, y) → z < k`. -/
def remoteFormulaNoMin (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∃' (dgn.substBound ![&1, &0] ⊓
    ∃' (proofF.substBound ![&2, &1] ⊓
      ∀' (proofF.substBound ![&3, &0] ⟹ Term.lt (L := Language.arithmetic) (&2) (&3))))

/-- Definitional equation unfolding `remoteFormulaNoMin`. -/
theorem remoteFormulaNoMin_def (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) :
    remoteFormulaNoMin proofF dgn =
      ∃' (dgn.substBound ![&1, &0] ⊓
        ∃' (proofF.substBound ![&2, &1] ⊓
          ∀' (proofF.substBound ![&3, &0] ⟹ Term.lt (L := Language.arithmetic) (&2) (&3)))) :=
  rfl

/-- Semantic characterization of `remoteFormulaNoMin proofF dgn` in any compatible structure. -/
theorem realize_remoteFormulaNoMin_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) (y : M) :
    (remoteFormulaNoMin proofF dgn).Realize Empty.elim ![y] ↔
      ∃ x : M, dgn.Realize Empty.elim ![x, y] ∧
        ∃ z : M, proofF.Realize Empty.elim ![z, x] ∧
          ∀ k : M, proofF.Realize Empty.elim ![k, y] → z < k := by
  simp only [remoteFormulaNoMin, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, Term.realize_lt,
    realize_subst2_bvarNoMin, fin_snoc1NoMin, fin_snoc2NoMin, fin_snoc3NoMin,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rfl

/-- Without minimality, if `T ⊢ ¬ D(E_s(v))`, then `T ⊢ remoteNoMin(⌈s⌉)`. -/
theorem hilbertProves_remoteNoMin_of_hilbertProves_not_diag {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMapNoMin φDiag proofF))
    {s : Language.arithmetic.Sentence}
    (hNotDiag : HilbertProves T (∼(extensionDiagSentenceNoMin φDiag proofF s))) :
    HilbertProves T
      (substNumeral (remoteFormulaNoMin proofF (dgnFormulaOfGraph graphH))
        (encodeSentence s)) := by
  refine hilbertProves_of_models_paMinusNoMin hPA _ fun M _ _ _ _ _ _ ↦ ?_
  rw [realize_substNumeral_iff (M := M), realize_remoteFormulaNoMin_iff]
  set Ds := extensionDiagSentenceNoMin φDiag proofF s
  have hnotM : ¬ (M ⊨ Ds) := by
    have hp := (hilbertProves_iff_models.mp hNotDiag).realize_sentence M
    rwa [Sentence.realize_not] at hp
  rw [realize_extensionDiagSentenceNoMin_iff hDiag proofF s] at hnotM
  push Not at hnotM
  obtain ⟨z, hz, hlt⟩ := hnotM
  refine ⟨(encodeSentence Ds : M),
    (realize_dgnFormulaOfGraph_noMin_iff hGraphH s _).mpr rfl, z, hz, fun k hk ↦ hlt k hk⟩

/-- Without minimality, if `T ⊢ D(E_s(v))`, then `T ⊢ ¬ remoteNoMin(⌈s⌉)`. -/
theorem hilbertProves_not_remoteNoMin_of_hilbertProves_diag {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMapNoMin φDiag proofF))
    {s : Language.arithmetic.Sentence}
    (hDiagProves : HilbertProves T (extensionDiagSentenceNoMin φDiag proofF s)) :
    HilbertProves T
      (∼(substNumeral (remoteFormulaNoMin proofF (dgnFormulaOfGraph graphH))
        (encodeSentence s))) := by
  refine hilbertProves_of_models_paMinusNoMin hPA _ fun M _ _ _ _ _ _ ↦ ?_
  rw [Sentence.realize_not, realize_substNumeral_iff (M := M), realize_remoteFormulaNoMin_iff]
  rintro ⟨x, hx, z, hz, hlt⟩
  rw [(realize_dgnFormulaOfGraph_noMin_iff hGraphH s x).mp hx] at hz
  have hDM := (hilbertProves_iff_models.mp hDiagProves).realize_sentence M
  rw [realize_extensionDiagSentenceNoMin_iff hDiag proofF s] at hDM
  obtain ⟨y, hy, hyz⟩ := hDM z hz
  exact not_lt_of_ge hyz (hlt y hy)

/-- **Lemma I (Without Minimality)**: for every concrete natural number `n : ℕ`,
`⊢_T ∀ x, remoteNoMin(x) → ∀ y, Proof_T(y, x) → y ≠ ^o n`, proved without assuming
`SatisfiesLeastNumberPrinciple`. -/
theorem lemmaI_noMin {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMapNoMin φDiag proofF))
    (n : ℕ) :
    HilbertProves T
      (∀' (remoteFormulaNoMin proofF (dgnFormulaOfGraph graphH) ⟹
        ∀' (proofF.substBound ![&1, &0] ⟹ ∼(&1 =' ↑n)))) := by
  refine hilbertProves_of_models_paMinusNoMin hPA _ fun M _ _ _ _ _ _ ↦ ?_
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    hemp, fin_snoc_default1NoMin, realize_subst2NoMin, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, realize_natCast]
  rintro x hxrem y hyProof rfl
  obtain ⟨s, rfl, hsNat⟩ := RepresentsProofPred.exists_sentence_of_models_natCast hProof n hyProof
  rw [realize_remoteFormulaNoMin_iff] at hxrem
  rcases hxrem with ⟨x', hx', z, hz, hlt⟩
  rw [(realize_dgnFormulaOfGraph_noMin_iff hGraphH s x').mp hx'] at hz
  have hzn : z < (n : M) := hlt (n : M) (RepresentsProofPred.models_of_nat_realize hProof hsNat)
  have hzlt : z < standardEmbedding M n := by simpa [standardEmbedding_apply] using hzn
  obtain ⟨m, _, hzm⟩ := exists_lt_natCast_of_lt_natCast (M := M) (n := n) (x := z) hzlt
  rw [standardEmbedding_apply] at hzm
  subst hzm
  have hmNat : proofF.Realize Empty.elim
      ![m, encodeSentence (extensionDiagSentenceNoMin φDiag proofF s)] := by
    by_contra hnot
    exact RepresentsProofPred.not_models_of_nat_realize hProof hnot hz
  have hDiagProves : HilbertProves T (extensionDiagSentenceNoMin φDiag proofF s) :=
    (RepresentsProofPred.exists_nat_realize_iff hProof _).mp ⟨m, hmNat⟩
  have hDM := (hilbertProves_iff_models.mp hDiagProves).realize_sentence M
  rw [realize_extensionDiagSentenceNoMin_iff hDiag proofF s] at hDM
  obtain ⟨w, hw, hwm⟩ := hDM (m : M) hz
  exact not_lt_of_ge hwm (hlt w hw)

/-- Helper for Lemma II without minimality: if `T` is syntactically consistent and proves `¬s`,
then `T` does not prove the induction-free diagonal sentence `D(E_s(v))`. -/
theorem not_hilbertProves_extensionDiagSentenceNoMin {T : Language.arithmetic.Theory}
    {φDiag proofF : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hCon : IsSyntacticallyConsistent T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    {s : Language.arithmetic.Sentence}
    (hNotS : HilbertProves T (∼s)) :
    ¬ HilbertProves T (extensionDiagSentenceNoMin φDiag proofF s) := by
  intro hDiagProves
  refine false_of_isSyntacticallyConsistent_paMinusNoMin hPA hCon fun M _ _ _ _ _ _ ↦ ?_
  obtain ⟨m, hmNat⟩ :=
    (RepresentsProofPred.exists_nat_realize_iff hProof
      (extensionDiagSentenceNoMin φDiag proofF s)).mpr hDiagProves
  have hmM := RepresentsProofPred.models_of_nat_realize hProof (M := M) hmNat
  have hDM := (hilbertProves_iff_models.mp hDiagProves).realize_sentence M
  rw [realize_extensionDiagSentenceNoMin_iff hDiag proofF s] at hDM
  obtain ⟨y, hy, hym⟩ := hDM (m : M) hmM
  have hyle : y ≤ standardEmbedding M m := by simpa [standardEmbedding_apply] using hym
  obtain ⟨i, _, hyi⟩ := exists_le_natCast_of_le_natCast (M := M) (n := m) (x := y) hyle
  rw [standardEmbedding_apply] at hyi
  subst hyi
  have hiNat : proofF.Realize Empty.elim ![i, encodeSentence s] := by
    by_contra hnot
    exact RepresentsProofPred.not_models_of_nat_realize hProof hnot hy
  have hsProves : HilbertProves T s :=
    (RepresentsProofPred.exists_nat_realize_iff hProof s).mp ⟨i, hiNat⟩
  exact hCon (HilbertProves.mp hNotS hsProves)

/-- **Lemma II (Without Minimality)**: for any standard sentence `s`, if `T` is complete and
`T ⊢ ¬s`, then `T ⊢ remoteNoMin(⌈s⌉)` without assuming minimality (strictly generalizing the
minimality-based Lemma II by not requiring an explicit `T ⊢ ∃ n, Proof_T(n, ⌈s⌉)` hypothesis). -/
theorem lemmaII_noMin {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hComp : T.IsComplete)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMapNoMin φDiag proofF))
    {s : Language.arithmetic.Sentence}
    (hNotS : HilbertProves T (∼s)) :
    HilbertProves T
      (substNumeral (remoteFormulaNoMin proofF (dgnFormulaOfGraph graphH))
        (encodeSentence s)) := by
  have hCon : IsSyntacticallyConsistent T :=
    (isSyntacticallyConsistent_iff_isSatisfiable (T := T)).mpr hComp.1
  have hNotDiag : ¬ HilbertProves T (extensionDiagSentenceNoMin φDiag proofF s) :=
    not_hilbertProves_extensionDiagSentenceNoMin hPA hCon hProof hDiag hNotS
  have hProvesNotDiag : HilbertProves T (∼(extensionDiagSentenceNoMin φDiag proofF s)) := by
    rcases hComp.2 (extensionDiagSentenceNoMin φDiag proofF s) with hpos | hneg
    · exact False.elim (hNotDiag (hilbertProves_iff_models.mpr hpos))
    · exact hilbertProves_iff_models.mpr hneg
  exact hilbertProves_remoteNoMin_of_hilbertProves_not_diag hPA hDiag hGraphH hProvesNotDiag

/-! ### 3. Al-Johar's Fixed-Point Sentence $\sigma$ and Incompleteness Without Minimality -/

/-- Unary fixed-point template `alJoharNoMinTemplate proofF dgn` in free variable `&0 = v`:
`∀ x, proofF(x, v) → ∃ y, remoteNoMin(y) ∧ proofF(x, y)`. -/
def alJoharNoMinTemplate (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∀' (proofF.substBound ![&1, &0] ⟹
    ∃' ((remoteFormulaNoMin proofF dgn).substBound ![&2] ⊓ proofF.substBound ![&1, &2]))

/-- Definitional equation unfolding `alJoharNoMinTemplate`. -/
theorem alJoharNoMinTemplate_def (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) :
    alJoharNoMinTemplate proofF dgn =
      ∀' (proofF.substBound ![&1, &0] ⟹
        ∃' ((remoteFormulaNoMin proofF dgn).substBound ![&2] ⊓ proofF.substBound ![&1, &2])) :=
  rfl

/-- Al-Johar's induction-free self-referential sentence $\sigma$ asserting that every internal
proof of $\sigma$ is also an internal proof of some remote sentence. -/
def alJoharSentenceNoMin (φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.Sentence :=
  diagonalFixedPoint φDiag (alJoharNoMinTemplate proofF (dgnFormulaOfGraph graphH))

/-- Definitional equation unfolding `alJoharSentenceNoMin`. -/
theorem alJoharSentenceNoMin_def
    (φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2) :
    alJoharSentenceNoMin φDiag proofF graphH =
      diagonalFixedPoint φDiag (alJoharNoMinTemplate proofF (dgnFormulaOfGraph graphH)) := rfl

/-- Semantic characterization of `alJoharSentenceNoMin φDiag proofF graphH` in any compatible
model `M ⊨ T`. -/
theorem realize_alJoharSentenceNoMin_iff {T : Language.arithmetic.Theory}
    {φDiag : Language.arithmetic.BoundedFormula Empty 2}
    (hDiag : RepresentsFunction T φDiag diagSub)
    (proofF graphH : Language.arithmetic.BoundedFormula Empty 2)
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T] :
    (M ⊨ alJoharSentenceNoMin φDiag proofF graphH) ↔
      ∀ x : M,
        proofF.Realize Empty.elim
          ![x, (encodeSentence (alJoharSentenceNoMin φDiag proofF graphH) : M)] →
        ∃ y : M,
          (remoteFormulaNoMin proofF (dgnFormulaOfGraph graphH)).Realize Empty.elim ![y] ∧
            proofF.Realize Empty.elim ![x, y] := by
  rw [alJoharSentenceNoMin_def, realize_diagonalFixedPoint_iff hDiag]
  simp only [alJoharNoMinTemplate, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2_bvarNoMin,
    realize_subst1_bvarNoMin, fin_snoc1NoMin, fin_snoc2NoMin, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- In any syntactically consistent theory extending `paMinusTheory` (without assuming completeness
or induction), `alJoharSentenceNoMin φDiag proofF graphH` is not provable in `T`. -/
theorem not_hilbertProves_alJoharSentenceNoMin {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hCon : IsSyntacticallyConsistent T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMapNoMin φDiag proofF)) :
    ¬ HilbertProves T (alJoharSentenceNoMin φDiag proofF graphH) := by
  intro hSigma
  refine false_of_isSyntacticallyConsistent_paMinusNoMin hPA hCon fun M _ _ _ _ _ _ ↦ ?_
  obtain ⟨n, hnNat⟩ :=
    (RepresentsProofPred.exists_nat_realize_iff hProof
      (alJoharSentenceNoMin φDiag proofF graphH)).mpr hSigma
  have hnM := RepresentsProofPred.models_of_nat_realize hProof (M := M) hnNat
  have hMσ := (hilbertProves_iff_models.mp hSigma).realize_sentence M
  rw [realize_alJoharSentenceNoMin_iff hDiag proofF graphH] at hMσ
  obtain ⟨y, hyRem, hyProof⟩ := hMσ (n : M) hnM
  have hLI := (hilbertProves_iff_models.mp
    (lemmaI_noMin hPA hProof hDiag hGraphH n)).realize_sentence M
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    hemp, fin_snoc_default1NoMin, realize_subst2NoMin, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, realize_natCast] at hLI
  exact hLI y hyRem (n : M) hyProof rfl

/-- **Al-Johar's First Incompleteness Theorem (Without Minimality)**: any first-order theory `T`
extending `paMinusTheory` that represents its proof predicate, diagonal substitution, and
`extensionDiagCodeMapNoMin` cannot be complete (without assuming induction or
`SatisfiesLeastNumberPrinciple`). -/
theorem incompleteness_without_minimality {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMapNoMin φDiag proofF)) :
    ¬ T.IsComplete := by
  intro hComp
  have hCon : IsSyntacticallyConsistent T :=
    (isSyntacticallyConsistent_iff_isSatisfiable (T := T)).mpr hComp.1
  set σ := alJoharSentenceNoMin φDiag proofF graphH
  have hNotσ : HilbertProves T (∼σ) := by
    rcases hComp.2 σ with hpos | hneg
    · exact False.elim (not_hilbertProves_alJoharSentenceNoMin hPA hCon hProof hDiag hGraphH
        (hilbertProves_iff_models.mpr hpos))
    · exact hilbertProves_iff_models.mpr hneg
  have hRemσ : HilbertProves T
      (substNumeral (remoteFormulaNoMin proofF (dgnFormulaOfGraph graphH))
        (encodeSentence σ)) :=
    lemmaII_noMin hPA hComp hProof hDiag hGraphH hNotσ
  refine false_of_isSyntacticallyConsistent_paMinusNoMin hPA hCon fun M _ _ _ _ _ _ ↦ ?_
  have hMnotσ := (hilbertProves_iff_models.mp hNotσ).realize_sentence M
  rw [Sentence.realize_not, realize_alJoharSentenceNoMin_iff hDiag proofF graphH] at hMnotσ
  push Not at hMnotσ
  obtain ⟨x, hxProof, hxNotRem⟩ := hMnotσ
  have hMrem := (hilbertProves_iff_models.mp hRemσ).realize_sentence M
  rw [realize_substNumeral_iff (M := M)] at hMrem
  exact hxNotRem (encodeSentence σ : M) hMrem hxProof

/-! ### 4. Representability Over `paMinusTheory` and Concrete Undecidability -/

/-- Any computable function `g : ℕ → ℕ` is functionally represented in every theory `T`
extending `paMinusTheory` (without assuming induction). -/
theorem exists_representsFunction_of_paMinus {T : Language.arithmetic.Theory}
    (hPA : paMinusTheory ⊆ T) {g : ℕ → ℕ} (hg : Computable g) :
    ∃ G : Language.arithmetic.BoundedFormula Empty 2, RepresentsFunction T G g := by
  obtain ⟨G, hG⟩ := exists_functional_rep_of_computable hg
  refine ⟨G, fun y ↦ hilbertProves_of_models_paMinusNoMin hPA _ fun M _ _ _ _ _ hMPa ↦ ?_⟩
  have _ : M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
  have _ : M ⊨ theoryR := models_theoryR_of_models_robinsonQ M
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, hemp,
    fin_snoc_default1NoMin, BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
    realize_subst2NoMin, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, realize_natCast]
  intro x
  simpa only [evalNumeral_eq_natCast] using hG M y x

private lemma realize_strongProofFormulaNoMin_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (φ : Language.arithmetic.BoundedFormula Empty 2) (a b : M) :
    (strongProofFormula φ).Realize Empty.elim ![a, b] ↔
      (φ.Realize Empty.elim ![a, b] ∧ b ≤ a) ∧
        ∀ z : M, (φ.Realize Empty.elim ![a, z] ∧ z ≤ a) → z = b := by
  rw [strongProofFormula_def]
  simp only [BoundedFormula.realize_inf, Term.realize_le, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_subst2NoMin,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  rfl

/-- Every computably axiomatizable theory `T` extending `paMinusTheory` admits a concrete
`RepresentsProofPred T proofF` predicate (without assuming induction). -/
theorem exists_representsProofPred_of_paMinus {T : Language.arithmetic.Theory}
    (hPA : paMinusTheory ⊆ T)
    (hT : ComputablePred (fun c : ℕ ↦ ∃ τ ∈ T, encodeSentence τ = c)) :
    ∃ proofF : Language.arithmetic.BoundedFormula Empty 2, RepresentsProofPred T proofF := by
  obtain ⟨φ, hφ⟩ := exists_strong_rep₂_of_computablePred (computablePred_hilbertProofCode hT)
  have hφNat : ∀ m n : ℕ, φ.Realize Empty.elim ![m, n] ↔ hilbertProofCode T m n := by
    intro m n
    simpa only [evalNumeral_nat] using hφ ℕ m n
  refine ⟨strongProofFormula φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [← exists_hilbertProofCode_iff_hilbertProves T s]
    refine exists_congr fun n ↦ ?_
    rw [realize_strongProofFormulaNoMin_iff]
    simp only [hφNat]
    constructor
    · rintro ⟨⟨hn, _⟩, _⟩; exact hn
    · intro hn
      exact ⟨⟨hn, hilbertProofCode_right_le hn⟩, fun z ⟨hz, _⟩ ↦
        hilbertProofCode_injective_right hz hn⟩
  · intro n s hn
    rw [realize_strongProofFormulaNoMin_iff] at hn
    simp only [hφNat] at hn
    have hcode : hilbertProofCode T n (encodeSentence s) := hn.1.1
    refine hilbertProves_of_models_paMinusNoMin hPA _ fun M _ _ _ _ _ hMPa ↦ ?_
    have _ : M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
    have _ : M ⊨ theoryR := models_theoryR_of_models_robinsonQ M
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, hemp]
    rw [realize_subst2NoMin, realize_strongProofFormulaNoMin_iff]
    simp only [realize_natCast]
    have hMφ : ∀ a b : ℕ, φ.Realize Empty.elim ![(a : M), (b : M)] ↔ hilbertProofCode T a b :=
      fun a b ↦ by simpa only [evalNumeral_eq_natCast] using hφ M a b
    have hcastLe : (encodeSentence s : M) ≤ (n : M) := by
      have hmap := (standardEmbedding M).map_rel (leSymb : Language.arithmetic.Relations 2)
        ![encodeSentence s, n]
      simpa [Function.comp_def, standardEmbedding_apply] using
        hmap.mpr (hilbertProofCode_right_le hcode)
    refine ⟨⟨(hMφ n (encodeSentence s)).mpr hcode, hcastLe⟩, fun z ⟨hz1, hzle⟩ ↦ ?_⟩
    obtain ⟨k, _, hzk⟩ := exists_le_natCast_of_le_natCast (M := M) (n := n) (x := z)
      (by simpa [standardEmbedding_apply] using hzle)
    rw [standardEmbedding_apply] at hzk
    subst hzk
    have hnk : hilbertProofCode T n k := (hMφ n k).mp hz1
    rw [hilbertProofCode_injective_right hnk hcode]
  · intro n s hn
    have hnots : ¬ hilbertProofCode T n (encodeSentence s) := fun hcode ↦ by
      apply hn
      rw [realize_strongProofFormulaNoMin_iff]
      simp only [hφNat]
      exact ⟨⟨hcode, hilbertProofCode_right_le hcode⟩, fun z ⟨hz, _⟩ ↦
        hilbertProofCode_injective_right hz hcode⟩
    refine hilbertProves_of_models_paMinusNoMin hPA _ fun M _ _ _ _ _ hMPa ↦ ?_
    have _ : M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
    have _ : M ⊨ theoryR := models_theoryR_of_models_robinsonQ M
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, hemp, BoundedFormula.realize_not]
    rw [realize_subst2NoMin, realize_strongProofFormulaNoMin_iff]
    simp only [realize_natCast]
    rintro ⟨⟨hφM, _⟩, _⟩
    have hMφ : φ.Realize Empty.elim ![(n : M), (encodeSentence s : M)] ↔
        hilbertProofCode T n (encodeSentence s) := by
      simpa only [evalNumeral_eq_natCast] using hφ M n (encodeSentence s)
    exact hnots (hMφ.mp hφM)
  · intro n
    refine hilbertProves_of_models_paMinusNoMin hPA _ fun M _ _ _ _ _ _ ↦ ?_
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, hemp, fin_snoc_default1NoMin]
    intro y hy
    simp only [realize_subst2NoMin, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, realize_natCast] at hy
    refine ⟨y, ?_, fun z hz ↦ ?_⟩
    · simp only [realize_subst2NoMin, Function.comp_apply, Term.realize_var, Sum.elim_inr,
        realize_natCast]
      exact hy
    · simp only [realize_subst2NoMin, Function.comp_apply, Term.realize_var, Sum.elim_inr,
        realize_natCast] at hz ⊢
      exact ((realize_strongProofFormulaNoMin_iff φ (n : M) y).mp hy).2 z
        ((realize_strongProofFormulaNoMin_iff φ (n : M) z).mp hz).1
  · intro n hnone
    refine hilbertProves_of_models_paMinusNoMin hPA _ fun M _ _ _ _ _ hMPa ↦ ?_
    have _ : M ⊨ robinsonQ := models_robinsonQ_of_models_paMinusTheory M
    have _ : M ⊨ theoryR := models_theoryR_of_models_robinsonQ M
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_not, hemp, fin_snoc_default1NoMin]
    intro y hy
    simp only [realize_subst2NoMin, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, realize_natCast] at hy
    have hy' := (realize_strongProofFormulaNoMin_iff φ (n : M) y).mp hy
    obtain ⟨m, _, hym⟩ := exists_le_natCast_of_le_natCast (M := M) (n := n) (x := y)
      (by simpa [standardEmbedding_apply] using hy'.1.2)
    rw [standardEmbedding_apply] at hym
    subst hym
    have hMφ : φ.Realize Empty.elim ![(n : M), (m : M)] ↔ hilbertProofCode T n m := by
      simpa only [evalNumeral_eq_natCast] using hφ M n m
    have hcode : hilbertProofCode T n m := hMφ.mp hy'.1.1
    obtain ⟨s, rfl⟩ := hilbertProofCode_isFormulaCode hcode
    apply hnone
    refine ⟨s, ?_⟩
    rw [realize_strongProofFormulaNoMin_iff]
    simp only [hφNat]
    exact ⟨⟨hcode, hilbertProofCode_right_le hcode⟩, fun z ⟨hz, _⟩ ↦
      hilbertProofCode_injective_right hz hcode⟩

/-- **Al-Johar's First Incompleteness Theorem for Computably Axiomatizable Extensions of
`paMinusTheory`**: without assuming induction, any theory `T` extending `paMinusTheory` with a
computable set of axiom codes is incomplete, and if `T` is syntactically consistent then `T`
admits a syntactically undecidable sentence. -/
theorem incompleteness_without_minimality_of_paMinus {T : Language.arithmetic.Theory}
    (hPA : paMinusTheory ⊆ T)
    (hT : ComputablePred (fun c : ℕ ↦ ∃ τ ∈ T, encodeSentence τ = c)) :
    ¬ T.IsComplete ∧
      (IsSyntacticallyConsistent T →
        ∃ σ : Language.arithmetic.Sentence, ¬ HilbertProves T σ ∧ ¬ HilbertProves T (∼σ)) := by
  obtain ⟨proofF, hProof⟩ := exists_representsProofPred_of_paMinus hPA hT
  obtain ⟨φDiag, hDiag⟩ := exists_representsFunction_of_paMinus hPA primrec_diagSub.to_comp
  obtain ⟨graphH, hGraphH⟩ := exists_representsFunction_of_paMinus hPA
    (primrec_extensionDiagCodeMapNoMin φDiag proofF).to_comp
  have hIncomp : ¬ T.IsComplete :=
    incompleteness_without_minimality hPA hProof hDiag hGraphH
  refine ⟨hIncomp, fun hCon ↦ ?_⟩
  have hSat : T.IsSatisfiable :=
    (isSyntacticallyConsistent_iff_isSatisfiable (T := T)).mp hCon
  by_contra hnone
  push Not at hnone
  apply hIncomp
  refine ⟨hSat, fun τ ↦ ?_⟩
  by_cases hpos : HilbertProves T τ
  · exact Or.inl (hilbertProves_iff_models.mp hpos)
  · exact Or.inr (hilbertProves_iff_models.mp (hnone τ hpos))

/-- For any sound theory `T` (`ℕ ⊨ T`) extending `paMinusTheory`, Al-Johar's induction-free
sentence `alJoharSentenceNoMin φDiag proofF graphH` is true in `ℕ` and unrefutable in `T`. -/
theorem not_hilbertProves_neg_alJoharSentenceNoMin_of_sound {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    [ℕ ⊨ T]
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMapNoMin φDiag proofF)) :
    (ℕ ⊨ alJoharSentenceNoMin φDiag proofF graphH) ∧
      ¬ HilbertProves T (∼(alJoharSentenceNoMin φDiag proofF graphH)) := by
  have hCon : IsSyntacticallyConsistent T :=
    isSyntacticallyConsistent_iff_isSatisfiable.mpr ⟨⟨ℕ⟩⟩
  have hNotσ : ¬ HilbertProves T (alJoharSentenceNoMin φDiag proofF graphH) :=
    not_hilbertProves_alJoharSentenceNoMin hPA hCon hProof hDiag hGraphH
  have hTrue : ℕ ⊨ alJoharSentenceNoMin φDiag proofF graphH := by
    rw [realize_alJoharSentenceNoMin_iff hDiag proofF graphH]
    intro n hn
    exact False.elim (hNotσ ((RepresentsProofPred.exists_nat_realize_iff hProof _).mp ⟨n, hn⟩))
  refine ⟨hTrue, fun hNeg ↦ ?_⟩
  have hMneg := (hilbertProves_iff_models.mp hNeg).realize_sentence ℕ
  rw [Sentence.realize_not] at hMneg
  exact hMneg hTrue

private theorem primrecPred_of_finiteNoMin {P : ℕ → Prop} (hfin : {c : ℕ | P c}.Finite) :
    PrimrecPred P := by
  classical
  suffices h : ∀ l : List ℕ, PrimrecPred (fun c : ℕ ↦ c ∈ l) from
    (h hfin.toFinset.toList).of_eq fun c ↦ by simp
  intro l
  induction l with
  | nil =>
    exact ((Primrec.eq.comp Primrec.id (Primrec.const 0)).and
      (Primrec.eq.comp Primrec.id (Primrec.const 1))).of_eq fun c ↦ by simp; omega
  | cons a l ih =>
    simpa [List.mem_cons] using (Primrec.eq.comp Primrec.id (Primrec.const a)).or ih

/-- **Incompleteness of Robinson's Base Theory `paMinusTheory` (Without Induction)**:
`paMinusTheory` is incomplete, and Al-Johar's explicit sentence
`σ := alJoharSentenceNoMin φDiag proofF graphH` is true in `ℕ` and syntactically undecidable in
`paMinusTheory`. -/
theorem paMinusTheory_incomplete_without_minimality :
    ¬ paMinusTheory.IsComplete ∧
      ∃ σ : Language.arithmetic.Sentence,
        (ℕ ⊨ σ) ∧ ¬ HilbertProves paMinusTheory σ ∧ ¬ HilbertProves paMinusTheory (∼σ) := by
  have hfin : {c : ℕ | ∃ τ ∈ paMinusTheory, encodeSentence τ = c}.Finite := by
    have himg : {c : ℕ | ∃ τ ∈ paMinusTheory, encodeSentence τ = c} =
        encodeSentence '' paMinusTheory := by
      ext c; simp [Set.mem_image]
    rw [himg]
    exact paMinusTheory_finite.image encodeSentence
  obtain ⟨proofF, hProof⟩ := exists_representsProofPred_of_paMinus
    (Set.Subset.refl paMinusTheory) (primrecPred_of_finiteNoMin hfin).computablePred
  obtain ⟨φDiag, hDiag⟩ :=
    exists_representsFunction_of_paMinus (Set.Subset.refl paMinusTheory) primrec_diagSub.to_comp
  obtain ⟨graphH, hGraphH⟩ := exists_representsFunction_of_paMinus
    (Set.Subset.refl paMinusTheory) (primrec_extensionDiagCodeMapNoMin φDiag proofF).to_comp
  have hCon : IsSyntacticallyConsistent paMinusTheory :=
    isSyntacticallyConsistent_iff_isSatisfiable.mpr ⟨⟨ℕ⟩⟩
  have h1 := not_hilbertProves_alJoharSentenceNoMin (Set.Subset.refl paMinusTheory) hCon hProof
    hDiag hGraphH
  have h2 := not_hilbertProves_neg_alJoharSentenceNoMin_of_sound (Set.Subset.refl paMinusTheory)
    hProof hDiag hGraphH
  exact ⟨incompleteness_without_minimality (Set.Subset.refl paMinusTheory) hProof hDiag hGraphH,
    alJoharSentenceNoMin φDiag proofF graphH, h2.1, h1, h2.2⟩

/-- **Incompleteness of Peano Arithmetic (Without Minimality)**: `peanoTheory` is incomplete, and
Al-Johar's explicit induction-free sentence `σ := alJoharSentenceNoMin φDiag proofF graphH` is
true in `ℕ` and syntactically undecidable in `peanoTheory`. -/
theorem peanoTheory_incomplete_without_minimality :
    ¬ peanoTheory.IsComplete ∧
      ∃ σ : Language.arithmetic.Sentence,
        (ℕ ⊨ σ) ∧ ¬ HilbertProves peanoTheory σ ∧ ¬ HilbertProves peanoTheory (∼σ) := by
  obtain ⟨proofF, hProof⟩ := exists_representsProofPred_of_paMinus
    paMinusTheory_subset_peanoTheory primrecPred_isPeanoAxiomCode.computablePred
  obtain ⟨φDiag, hDiag⟩ := exists_representsFunction_of_paMinus
    paMinusTheory_subset_peanoTheory primrec_diagSub.to_comp
  obtain ⟨graphH, hGraphH⟩ := exists_representsFunction_of_paMinus
    paMinusTheory_subset_peanoTheory (primrec_extensionDiagCodeMapNoMin φDiag proofF).to_comp
  have h1 := not_hilbertProves_alJoharSentenceNoMin paMinusTheory_subset_peanoTheory
    peanoTheory_isSyntacticallyConsistent hProof hDiag hGraphH
  have h2 := not_hilbertProves_neg_alJoharSentenceNoMin_of_sound paMinusTheory_subset_peanoTheory
    hProof hDiag hGraphH
  exact ⟨incompleteness_without_minimality paMinusTheory_subset_peanoTheory hProof hDiag hGraphH,
    alJoharSentenceNoMin φDiag proofF graphH, h2.1, h1, h2.2⟩

end Papers.arxiv_2308_10904
