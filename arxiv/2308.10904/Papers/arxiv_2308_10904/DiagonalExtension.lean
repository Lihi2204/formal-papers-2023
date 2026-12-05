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

public import Papers.arxiv_2308_10904.ProofRepresentability

/-!
# Extension Formulas, Arithmetized Diagonal Graph `Dgn`, and Remote Sentence Lemmas

This module formalizes Section 4 (`extensionTemplate`, `extensionFormula`, `extensionDiagCodeMap`,
`dgnFormulaOfGraph`) and the foundational lemmas of Section 2 (`remoteFormula`,
`hilbertProves_remote_of_hilbertProves_not_diag`,
`hilbertProves_not_remote_of_hilbertProves_diag`, `lemma0`, `lemmaI`, `lemmaII`) of
`arXiv:2308.10904v1`.

## Main declarations

- `Papers.arxiv_2308_10904.extensionTemplate`, `Papers.arxiv_2308_10904.extensionFormula`,
  `Papers.arxiv_2308_10904.extensionDiagSentence`: the extension formula $E_s(v)$ and its
  diagonal fixed point $D(E_s(v))$.
- `Papers.arxiv_2308_10904.extensionDiagCodeMap`,
  `Papers.arxiv_2308_10904.primrec_extensionDiagCodeMap`,
  `Papers.arxiv_2308_10904.extensionDiagCodeMap_encodeSentence`,
  `Papers.arxiv_2308_10904.dgnFormulaOfGraph`,
  `Papers.arxiv_2308_10904.realize_dgnFormulaOfGraph_iff`: the computable diagonal map
  $h(\ulcorner s \urcorner) = \ulcorner D(E_s(v)) \urcorner$ and arithmetical relation
  $\mathrm{Dgn}(x, y) \iff \mathcal{G}_h(y, x)$.
- `Papers.arxiv_2308_10904.remoteFormula`,
  `Papers.arxiv_2308_10904.hilbertProves_remote_of_hilbertProves_not_diag`,
  `Papers.arxiv_2308_10904.hilbertProves_not_remote_of_hilbertProves_diag`: the remote-sentence
  predicate $\mathrm{remote}(y)$ and its equivalence with refutability/provability of
  $D(E_s(v))$.
- `Papers.arxiv_2308_10904.lemma0`, `Papers.arxiv_2308_10904.lemma0_of_negGraph`:
  non-standardness of internal proofs of $\neg s$ when $T \vdash s$.
- `Papers.arxiv_2308_10904.lemmaI`: every internal proof of a remote sentence is non-standard.
- `Papers.arxiv_2308_10904.lemmaII`: any sentence refuted by a complete theory $T$ yet
  admitting an internal proof in $T$ is provably remote.

## Source correspondence

- `arXiv:2308.10904`, Section 4 (extension form $E_s(v)$, diagonal operator $D$, computable map
  $h$, and relation $\mathrm{Dgn}(x, y) \iff \mathcal{G}_h(y, x)$) and Section 2
  (predicate $\mathrm{remote}(y)$, Lemma 0, Lemma I, and Lemma II).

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

private lemma hilbertProves_of_models_paMinus {T : Language.arithmetic.Theory}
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

private lemma false_of_isSyntacticallyConsistent_paMinus {T : Language.arithmetic.Theory}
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

private lemma fin_snoc_default1' {α : Type*} (x : α) :
    Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc4_eq {α : Type*} (y x k z : α) :
    Fin.snoc (Fin.snoc (Fin.snoc ![y] x) k) z = ![y, x, k, z] := by
  ext i; fin_cases i <;> rfl

private lemma realize_subst2 {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k <;> rfl

private lemma realize_subst2_bvar {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 2) (i j : Fin n) (xs : Fin n → M) :
    (φ.substBound ![&i, &j]).Realize Empty.elim xs ↔ φ.Realize Empty.elim ![xs i, xs j] := by
  rw [realize_subst2]; rfl

/-! ### 1. Section 4: Extension Formulas, Code Map `h`, and Relation `Dgn` -/

/-- Binary extension template `extensionTemplate proofF` in free variables `(&0 = ⌈s⌉, &1 = v)`,
expressing `∀ x y, proofF(x, v) ∧ (proofF(y, &0) ∧ ∀ z, proofF(z, &0) → y ≤ z) → y ≤ x`. -/
def extensionTemplate (proofF : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  ∀' ∀' ((proofF.substBound ![&2, &1] ⊓
    (proofF.substBound ![&3, &0] ⊓
      ∀' (proofF.substBound ![&4, &0] ⟹ Term.le (L := Language.arithmetic) (&3) (&4)))) ⟹
    Term.le (L := Language.arithmetic) (&3) (&2))

/-- Definitional equation unfolding `extensionTemplate`. -/
theorem extensionTemplate_def (proofF : Language.arithmetic.BoundedFormula Empty 2) :
    extensionTemplate proofF =
      ∀' ∀' ((proofF.substBound ![&2, &1] ⊓
        (proofF.substBound ![&3, &0] ⊓
          ∀' (proofF.substBound ![&4, &0] ⟹ Term.le (L := Language.arithmetic) (&3) (&4)))) ⟹
        Term.le (L := Language.arithmetic) (&3) (&2)) := rfl

/-- Semantic characterization of `extensionTemplate proofF` in any compatible structure. -/
theorem realize_extensionTemplate_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (proofF : Language.arithmetic.BoundedFormula Empty 2) (a b : M) :
    (extensionTemplate proofF).Realize Empty.elim ![a, b] ↔
      ∀ x y : M, proofF.Realize Empty.elim ![x, b] →
        (proofF.Realize Empty.elim ![y, a] ∧ ∀ z : M, proofF.Realize Empty.elim ![z, a] → y ≤ z) →
        y ≤ x := by
  simp only [extensionTemplate, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, Term.realize_le, realize_subst2_bvar]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  change (proofF.Realize Empty.elim ![x, b] ∧
      (proofF.Realize Empty.elim ![y, a] ∧
        ∀ z : M, proofF.Realize Empty.elim ![z, a] → y ≤ z) → y ≤ x) ↔ _
  tauto

/-- Unary extension formula `E_s(v)` obtained by substituting `⌈s⌉` into `extensionTemplate`. -/
def extensionFormula (proofF : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence) : Language.arithmetic.BoundedFormula Empty 1 :=
  substSecondNumeral (extensionTemplate proofF) (encodeSentence s)

/-- Definitional equation unfolding `extensionFormula`. -/
theorem extensionFormula_def (proofF : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence) :
    extensionFormula proofF s =
      substSecondNumeral (extensionTemplate proofF) (encodeSentence s) := rfl

/-- The diagonal sentence `D(E_s(v))` of the extension formula `E_s(v)` for sentence `s`. -/
def extensionDiagSentence (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence) : Language.arithmetic.Sentence :=
  diagExtSentence φDiag (extensionTemplate proofF) s

/-- Definitional equation unfolding `extensionDiagSentence`. -/
theorem extensionDiagSentence_def (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence) :
    extensionDiagSentence φDiag proofF s =
      diagExtSentence φDiag (extensionTemplate proofF) s := rfl

/-- Fixed-point characterization of `D(E_s(v))` in any compatible model `M ⊨ T`. -/
theorem realize_extensionDiagSentence_iff {T : Language.arithmetic.Theory}
    {φDiag : Language.arithmetic.BoundedFormula Empty 2}
    (hDiag : RepresentsFunction T φDiag diagSub)
    (proofF : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence)
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T] :
    (M ⊨ extensionDiagSentence φDiag proofF s) ↔
      ∀ x y : M,
        proofF.Realize Empty.elim
          ![x, (encodeSentence (extensionDiagSentence φDiag proofF s) : M)] →
        (proofF.Realize Empty.elim ![y, (encodeSentence s : M)] ∧
          ∀ z : M, proofF.Realize Empty.elim ![z, (encodeSentence s : M)] → y ≤ z) →
        y ≤ x := by
  rw [extensionDiagSentence_def, realize_diagExtSentence_iff hDiag, realize_extensionTemplate_iff]

/-- The computable function `h : ℕ → ℕ` mapping `⌈s⌉` to `⌈D(E_s(v))⌉` for every sentence `s`,
and `0` on codes that do not encode a sentence. -/
noncomputable def extensionDiagCodeMap
    (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2) (n : ℕ) : ℕ :=
  @ite ℕ (IsFormulaCode 0 n) (Classical.propDecidable _)
    (diagExtCodeMap (encodeBoundedFormula (diagExtTemplate φDiag (extensionTemplate proofF))) n)
    0

/-- Definitional equation unfolding `extensionDiagCodeMap`. -/
theorem extensionDiagCodeMap_def
    (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2) (n : ℕ) :
    extensionDiagCodeMap φDiag proofF n =
      @ite ℕ (IsFormulaCode 0 n) (Classical.propDecidable _)
        (diagExtCodeMap (encodeBoundedFormula (diagExtTemplate φDiag (extensionTemplate proofF))) n)
        0 := rfl

/-- The diagonal extension code map `extensionDiagCodeMap φDiag proofF` is primitive recursive. -/
theorem primrec_extensionDiagCodeMap
    (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2) :
    Primrec (extensionDiagCodeMap φDiag proofF) := by
  classical
  let θCode := encodeBoundedFormula (diagExtTemplate φDiag (extensionTemplate proofF))
  refine (Primrec.ite (primrecRel_isFormulaCode.comp (Primrec.const 0) Primrec.id)
    (primrec_diagExtCodeMap θCode) (Primrec.const 0)).of_eq fun n ↦ ?_
  by_cases h : IsFormulaCode 0 n
  · simp [extensionDiagCodeMap_def, h, θCode]
  · simp [extensionDiagCodeMap_def, h]

/-- On every sentence Gödel code `encodeSentence s`, `extensionDiagCodeMap` evaluates to
`encodeSentence (extensionDiagSentence φDiag proofF s)`. -/
@[simp, grind =]
theorem extensionDiagCodeMap_encodeSentence
    (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence) :
    extensionDiagCodeMap φDiag proofF (encodeSentence s) =
      encodeSentence (extensionDiagSentence φDiag proofF s) := by
  have hfc : IsFormulaCode 0 (encodeSentence s) := ⟨s, rfl⟩
  rw [extensionDiagCodeMap_def, ite_eq_left_of_eq_true _ _ (eq_true hfc),
    extensionDiagSentence_def]
  exact diagExtCodeMap_encodeSentence φDiag (extensionTemplate proofF) s

/-- Outside sentence Gödel codes, `extensionDiagCodeMap` returns `0`. -/
theorem extensionDiagCodeMap_eq_zero_of_not_isFormulaCode
    (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2) {n : ℕ}
    (hn : ¬ IsFormulaCode 0 n) :
    extensionDiagCodeMap φDiag proofF n = 0 := by
  rw [extensionDiagCodeMap_def, ite_eq_right_of_eq_false _ _ (eq_false hn)]

/-- Arithmetical diagonalization relation `Dgn(x, y) ↔ graphH(y, x)` in free variables
`(&0 = x, &1 = y)`. -/
def dgnFormulaOfGraph (graphH : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  graphH.substBound ![&1, &0]

/-- Definitional equation unfolding `dgnFormulaOfGraph`. -/
theorem dgnFormulaOfGraph_def (graphH : Language.arithmetic.BoundedFormula Empty 2) :
    dgnFormulaOfGraph graphH = graphH.substBound ![&1, &0] := rfl

/-- Semantic characterization of `dgnFormulaOfGraph graphH` on sentence Gödel codes in any
compatible model `M ⊨ T`. -/
theorem realize_dgnFormulaOfGraph_iff {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMap φDiag proofF))
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T]
    (s : Language.arithmetic.Sentence) (x : M) :
    (dgnFormulaOfGraph graphH).Realize Empty.elim ![x, (encodeSentence s : M)] ↔
      x = (encodeSentence (extensionDiagSentence φDiag proofF s) : M) := by
  rw [dgnFormulaOfGraph_def, realize_subst2_bvar]
  change graphH.Realize Empty.elim ![(encodeSentence s : M), x] ↔ _
  rw [realize_of_representsFunction hGraphH (encodeSentence s) x,
    extensionDiagCodeMap_encodeSentence]

/-- Syntactic specification of `Dgn(x, ⌈s⌉) → x = ⌈D(E_s(v))⌉` in `T`. -/
theorem hilbertProves_dgnFormula_spec {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMap φDiag proofF))
    (s : Language.arithmetic.Sentence) :
    HilbertProves T
      (∀' ((dgnFormulaOfGraph graphH).substBound
        ![((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1))), ↑(encodeSentence s)] ⟹
        (&0 =' ↑(encodeSentence (extensionDiagSentence φDiag proofF s))))) := by
  refine hilbertProves_of_models_paMinus hPA _ fun M _ _ _ _ _ _ ↦ ?_
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, hemp, fin_snoc_default1',
    realize_subst2, Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
    realize_natCast]
  intro x hx
  exact (realize_dgnFormulaOfGraph_iff hGraphH s x).mp hx

/-! ### 2. Section 2: `remote(y)`, Equivalence for `D(E_s(v))`, and Lemmas 0, I, II -/

/-- Minimal-proof predicate `isMinPredFormula proofF` in free variables `(&0 = k, &1 = y)`,
expressing `k = min n : proofF(n, y)`. -/
def isMinPredFormula (proofF : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  proofF ⊓ ∀' (proofF.substBound ![&2, &1] ⟹ Term.le (L := Language.arithmetic) (&0) (&2))

/-- Definitional equation unfolding `isMinPredFormula`. -/
theorem isMinPredFormula_def (proofF : Language.arithmetic.BoundedFormula Empty 2) :
    isMinPredFormula proofF =
      (proofF ⊓ ∀' (proofF.substBound ![&2, &1] ⟹ Term.le (L := Language.arithmetic) (&0) (&2))) :=
  rfl

/-- Semantic characterization of `isMinPredFormula proofF` in any compatible structure. -/
theorem realize_isMinPredFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (proofF : Language.arithmetic.BoundedFormula Empty 2) (k y : M) :
    (isMinPredFormula proofF).Realize Empty.elim ![k, y] ↔
      proofF.Realize Empty.elim ![k, y] ∧ ∀ n : M, proofF.Realize Empty.elim ![n, y] → k ≤ n := by
  simp only [isMinPredFormula, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, Term.realize_le, realize_subst2_bvar]
  rfl

/-- Unary predicate `remoteFormula proofF dgn` in free variable `&0 = y`, expressing
`∃ x k z, dgn(x, y) ∧ k = min n : proofF(n, y) ∧ z = min m : proofF(m, x) ∧ z < k`. -/
def remoteFormula (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∃' ∃' ∃' (dgn.substBound ![&1, &0] ⊓
    (isMinPredFormula proofF).substBound ![&2, &0] ⊓
    (isMinPredFormula proofF).substBound ![&3, &1] ⊓
    Term.lt (L := Language.arithmetic) (&3) (&2))

/-- Definitional equation unfolding `remoteFormula`. -/
theorem remoteFormula_def (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) :
    remoteFormula proofF dgn =
      ∃' ∃' ∃' (dgn.substBound ![&1, &0] ⊓
        (isMinPredFormula proofF).substBound ![&2, &0] ⊓
        (isMinPredFormula proofF).substBound ![&3, &1] ⊓
        Term.lt (L := Language.arithmetic) (&3) (&2)) := rfl

private lemma vec4_eval {α : Type*} (a b c d : α) :
    ![a, b, c, d] 0 = a ∧ ![a, b, c, d] 1 = b ∧ ![a, b, c, d] 2 = c ∧ ![a, b, c, d] 3 = d :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Semantic characterization of `remoteFormula proofF dgn` in any compatible structure. -/
theorem realize_remoteFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) (y : M) :
    (remoteFormula proofF dgn).Realize Empty.elim ![y] ↔
      ∃ x k z : M, dgn.Realize Empty.elim ![x, y] ∧
        (proofF.Realize Empty.elim ![k, y] ∧ ∀ n : M, proofF.Realize Empty.elim ![n, y] → k ≤ n) ∧
        (proofF.Realize Empty.elim ![z, x] ∧ ∀ m : M, proofF.Realize Empty.elim ![m, x] → z ≤ m) ∧
        z < k := by
  simp only [remoteFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    Term.realize_lt, realize_subst2_bvar, realize_isMinPredFormula_iff, fin_snoc4_eq]
  refine exists_congr fun x ↦ exists_congr fun k ↦ exists_congr fun z ↦ ?_
  rcases vec4_eval y x k z with ⟨h0, h1, h2, h3⟩
  simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr, h0, h1, h2, h3]
  tauto

/-- Parameter-free definable least-number principle for a theory `T`: in every compatible model
`M ⊨ T`, every nonempty `∅`-definable subset `{x : M | φ.Realize Empty.elim ![x]}` admits a
minimum element. -/
def SatisfiesLeastNumberPrinciple (T : Language.arithmetic.Theory) : Prop :=
  ∀ (M : Type) [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ T]
    (φ : Language.arithmetic.BoundedFormula Empty 1),
    (∃ x : M, φ.Realize Empty.elim ![x]) →
    ∃ m : M, φ.Realize Empty.elim ![m] ∧ ∀ x : M, φ.Realize Empty.elim ![x] → m ≤ x

/-- Definitional equation unfolding `SatisfiesLeastNumberPrinciple`. -/
theorem satisfiesLeastNumberPrinciple_def (T : Language.arithmetic.Theory) :
    SatisfiesLeastNumberPrinciple T =
      (∀ (M : Type) [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ T]
        (φ : Language.arithmetic.BoundedFormula Empty 1),
        (∃ x : M, φ.Realize Empty.elim ![x]) →
        ∃ m : M, φ.Realize Empty.elim ![m] ∧ ∀ x : M, φ.Realize Empty.elim ![x] → m ≤ x) := rfl

/-- Every theory `T` extending `peanoTheory` satisfies `SatisfiesLeastNumberPrinciple T`. -/
theorem satisfiesLeastNumberPrinciple_of_peano {T : Language.arithmetic.Theory}
    (hPA : peanoTheory ⊆ T) : SatisfiesLeastNumberPrinciple T := by
  intro M _ _ _ hMT φ hne
  have hM : ↑M ⊨ peanoTheory := (Theory.model_iff peanoTheory).mpr fun _τ hτ ↦
    Theory.realize_sentence_of_mem T (hPA hτ)
  let S : Set M := {x : M | φ.Realize Empty.elim ![x]}
  have hS : (∅ : Set M).Definable₁ Language.arithmetic S := by
    rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
    let g : Empty → ((∅ : Set M) ⊕ Fin 1) ⊕ Fin 0 := Empty.elim
    let ψ : Language.arithmetic.BoundedFormula ((∅ : Set M) ⊕ Fin 1) 1 :=
      (φ.relabel g).castLE (Nat.zero_add 1).le
    refine ⟨ψ.substBound ![Term.var (Sum.inl (Sum.inr (0 : Fin 1)))], ?_⟩
    ext v
    simp only [S, Set.mem_ofPred_eq, Formula.Realize, realize_substBound,
      BoundedFormula.realize_castLE_of_eq (Nat.zero_add 1), BoundedFormula.realize_relabel, ψ]
    refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _) ?_)
    ext i; fin_cases i; rfl
  exact definable₁_exists_least hS hne

/-- If `T ⊢ ¬ D(E_s(v))`, then `T ⊢ remote(⌈s⌉)`. -/
theorem hilbertProves_remote_of_hilbertProves_not_diag {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hMin : SatisfiesLeastNumberPrinciple T)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMap φDiag proofF))
    {s : Language.arithmetic.Sentence}
    (hNotDiag : HilbertProves T (∼(extensionDiagSentence φDiag proofF s))) :
    HilbertProves T
      (substNumeral (remoteFormula proofF (dgnFormulaOfGraph graphH)) (encodeSentence s)) := by
  refine hilbertProves_of_models_paMinus hPA _ fun M _ _ _ _ _ _ ↦ ?_
  rw [realize_substNumeral_iff (M := M), realize_remoteFormula_iff]
  set Ds := extensionDiagSentence φDiag proofF s
  have hnotM : ¬ (M ⊨ Ds) := by
    have hp := (hilbertProves_iff_models.mp hNotDiag).realize_sentence M
    rwa [Sentence.realize_not] at hp
  rw [realize_extensionDiagSentence_iff hDiag proofF s] at hnotM
  push Not at hnotM
  obtain ⟨x₀, k, hx₀, hkmin, hlt⟩ := hnotM
  let ψ : Language.arithmetic.BoundedFormula Empty 1 :=
    proofF.substBound ![&0, (encodeSentence Ds : Language.arithmetic.Term (Empty ⊕ Fin 1))]
  have hne : ∃ w : M, ψ.Realize Empty.elim ![w] := by
    refine ⟨x₀, ?_⟩
    simp only [ψ, realize_subst2, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, realize_natCast]
    exact hx₀
  obtain ⟨z, hzψ, hzmin⟩ := hMin M ψ hne
  simp only [ψ, realize_subst2, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, realize_natCast] at hzψ hzmin
  refine ⟨(encodeSentence Ds : M), k, z, (realize_dgnFormulaOfGraph_iff hGraphH s _).mpr rfl,
    hkmin, ⟨hzψ, hzmin⟩, lt_of_le_of_lt (hzmin x₀ hx₀) hlt⟩

/-- If `T ⊢ D(E_s(v))`, then `T ⊢ ¬ remote(⌈s⌉)`. -/
theorem hilbertProves_not_remote_of_hilbertProves_diag {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMap φDiag proofF))
    {s : Language.arithmetic.Sentence}
    (hDiagProves : HilbertProves T (extensionDiagSentence φDiag proofF s)) :
    HilbertProves T
      (∼(substNumeral (remoteFormula proofF (dgnFormulaOfGraph graphH)) (encodeSentence s))) := by
  refine hilbertProves_of_models_paMinus hPA _ fun M _ _ _ _ _ _ ↦ ?_
  rw [Sentence.realize_not, realize_substNumeral_iff (M := M), realize_remoteFormula_iff]
  rintro ⟨x, k, z, hx, hkmin, ⟨hz, _⟩, hzk⟩
  rw [(realize_dgnFormulaOfGraph_iff hGraphH s x).mp hx] at hz
  have hDM := (hilbertProves_iff_models.mp hDiagProves).realize_sentence M
  rw [realize_extensionDiagSentence_iff hDiag proofF s] at hDM
  exact not_lt_of_ge (hDM z k hz hkmin) hzk

/-- **Lemma 0**: for every standard sentence `s` and every concrete natural number `i : ℕ`,
`⊢_T s → ∀ n, Proof_T(n, ⌈¬s⌉) → n ≠ ^o i`. -/
theorem lemma0 {T : Language.arithmetic.Theory}
    {proofF : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hProof : RepresentsProofPred T proofF)
    (s : Language.arithmetic.Sentence) (i : ℕ) :
    HilbertProves T
      (s ⟹ ∀' (proofF.substBound ![&0, ↑(encodeSentence (∼s))] ⟹ ∼(&0 =' ↑i))) := by
  refine hilbertProves_of_models_paMinus hPA _ fun M _ _ _ _ _ _ ↦ ?_
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  intro hs
  change ↑M ⊨ s at hs
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, hemp, fin_snoc_default1', realize_subst2, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, realize_natCast]
  rintro n hn rfl
  by_cases hnat : proofF.Realize Empty.elim ![i, encodeSentence (∼s)]
  · have hnot : HilbertProves T (∼s) :=
      (RepresentsProofPred.exists_nat_realize_iff hProof (∼s)).mp ⟨i, hnat⟩
    have hMnot := (hilbertProves_iff_models.mp hnot).realize_sentence M
    rw [Sentence.realize_not] at hMnot
    exact hMnot hs
  · exact RepresentsProofPred.not_models_of_nat_realize hProof hnat hn

/-- **Lemma 0** (explicit `neg` graph formulation): for every standard sentence `s` and
concrete natural number `i : ℕ`,
`⊢_T s → ∀ n, (∃ y, graphNeg(⌈s⌉, y) ∧ Proof_T(n, y)) → n ≠ ^o i`. -/
theorem lemma0_of_negGraph {T : Language.arithmetic.Theory}
    {proofF graphNeg : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hProof : RepresentsProofPred T proofF)
    (hNeg : RepresentsFunction T graphNeg negCode)
    (s : Language.arithmetic.Sentence) (i : ℕ) :
    HilbertProves T
      (s ⟹ ∀' (∃' (graphNeg.substBound ![↑(encodeSentence s), &1] ⊓
        proofF.substBound ![&0, &1]) ⟹ ∼(&0 =' ↑i))) := by
  refine hilbertProves_of_models_paMinus hPA _ fun M _ _ _ _ _ _ ↦ ?_
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  intro hs
  change ↑M ⊨ s at hs
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    hemp, fin_snoc_default1', realize_subst2, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, realize_natCast]
  rintro n ⟨y, hyNeg, hyProof⟩ hni
  have hyeq : y = (encodeSentence (∼s) : M) := by
    have h1 := (realize_of_representsFunction hNeg (encodeSentence s) y).mp hyNeg
    rwa [encodeSentence_def s, negCode_encodeBoundedFormula, ← encodeSentence_def (∼s)] at h1
  have h0 := (hilbertProves_iff_models.mp (lemma0 hPA hProof s i)).realize_sentence M
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_imp,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    hemp, fin_snoc_default1', realize_subst2, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, realize_natCast] at h0
  rw [Sentence.Realize, Formula.Realize, hemp] at hs
  exact h0 hs n (hyeq ▸ hyProof) hni

/-- **Lemma I**: for every concrete natural number `n : ℕ`,
`⊢_T ∀ x, remote(x) → ∀ y, Proof_T(y, x) → y ≠ ^o n`. -/
theorem lemmaI {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMap φDiag proofF))
    (n : ℕ) :
    HilbertProves T
      (∀' (remoteFormula proofF (dgnFormulaOfGraph graphH) ⟹
        ∀' (proofF.substBound ![&1, &0] ⟹ ∼(&1 =' ↑n)))) := by
  refine hilbertProves_of_models_paMinus hPA _ fun M _ _ _ _ _ _ ↦ ?_
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    hemp, fin_snoc_default1', realize_subst2, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, realize_natCast]
  rintro x hxrem y hyProof rfl
  obtain ⟨s, rfl, hsNat⟩ := RepresentsProofPred.exists_sentence_of_models_natCast hProof n hyProof
  rw [realize_remoteFormula_iff] at hxrem
  rcases hxrem with ⟨x', k, z, hx', hkmin, ⟨hz, _⟩, hzk⟩
  rw [(realize_dgnFormulaOfGraph_iff hGraphH s x').mp hx'] at hz
  have hklen : k ≤ (n : M) :=
    hkmin.2 (n : M) (RepresentsProofPred.models_of_nat_realize hProof hsNat)
  have hzlt : z < standardEmbedding M n := by
    simpa [standardEmbedding_apply] using lt_of_lt_of_le hzk hklen
  obtain ⟨m, _, hzm⟩ := exists_lt_natCast_of_lt_natCast (M := M) (n := n) (x := z) hzlt
  rw [standardEmbedding_apply] at hzm
  subst hzm
  have hmNat : proofF.Realize Empty.elim
      ![m, encodeSentence (extensionDiagSentence φDiag proofF s)] := by
    by_contra hnot
    exact RepresentsProofPred.not_models_of_nat_realize hProof hnot hz
  have hDiagProves : HilbertProves T (extensionDiagSentence φDiag proofF s) :=
    (RepresentsProofPred.exists_nat_realize_iff hProof _).mp ⟨m, hmNat⟩
  have hDM := (hilbertProves_iff_models.mp hDiagProves).realize_sentence M
  rw [realize_extensionDiagSentence_iff hDiag proofF s] at hDM
  exact not_lt_of_ge (hDM (m : M) k hz hkmin) hzk

/-- Helper for Lemma II: if `T` is syntactically consistent and proves both `¬s` and
`∃ n, Proof_T(n, ⌈s⌉)`, then `T` does not prove `D(E_s(v))`. -/
theorem not_hilbertProves_extensionDiagSentence {T : Language.arithmetic.Theory}
    {φDiag proofF : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hCon : IsSyntacticallyConsistent T)
    (hMin : SatisfiesLeastNumberPrinciple T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    {s : Language.arithmetic.Sentence}
    (hNotS : HilbertProves T (∼s))
    (hExProof : HilbertProves T
      (∃' (proofF.substBound ![((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1))),
        ↑(encodeSentence s)]))) :
    ¬ HilbertProves T (extensionDiagSentence φDiag proofF s) := by
  intro hDiagProves
  refine false_of_isSyntacticallyConsistent_paMinus hPA hCon fun M _ _ _ _ _ _ ↦ ?_
  have hExM := (hilbertProves_iff_models.mp hExProof).realize_sentence M
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex, hemp,
    fin_snoc_default1', realize_subst2, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, realize_natCast] at hExM
  let ψ : Language.arithmetic.BoundedFormula Empty 1 :=
    proofF.substBound ![&0, (encodeSentence s : Language.arithmetic.Term (Empty ⊕ Fin 1))]
  have hne : ∃ w : M, ψ.Realize Empty.elim ![w] := by
    obtain ⟨w, hw⟩ := hExM
    refine ⟨w, ?_⟩
    simp only [ψ, realize_subst2, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, realize_natCast]
    exact hw
  obtain ⟨k, hkψ, hkmin⟩ := hMin M ψ hne
  simp only [ψ, realize_subst2, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, realize_natCast] at hkψ hkmin
  have hk_nonstd : k ∉ Set.range (standardEmbedding M) := by
    rintro ⟨i, rfl⟩
    have hiM : proofF.Realize Empty.elim ![(i : M), (encodeSentence s : M)] := by
      simpa [standardEmbedding_apply] using hkψ
    have hiNat : proofF.Realize Empty.elim ![i, encodeSentence s] := by
      by_contra hnot
      exact RepresentsProofPred.not_models_of_nat_realize hProof hnot hiM
    have hsProves : HilbertProves T s :=
      (RepresentsProofPred.exists_nat_realize_iff hProof s).mp ⟨i, hiNat⟩
    exact hCon (HilbertProves.mp hNotS hsProves)
  have hDM := (hilbertProves_iff_models.mp hDiagProves).realize_sentence M
  rw [realize_extensionDiagSentence_iff hDiag proofF s] at hDM
  obtain ⟨m, hmNat⟩ :=
    (RepresentsProofPred.exists_nat_realize_iff hProof
      (extensionDiagSentence φDiag proofF s)).mpr hDiagProves
  have hmM := RepresentsProofPred.models_of_nat_realize hProof (M := M) hmNat
  have hkle : k ≤ standardEmbedding M m := by
    simpa [standardEmbedding_apply] using hDM (m : M) k hmM ⟨hkψ, hkmin⟩
  exact not_lt_of_ge hkle (standardEmbedding_lt_of_notMem_range hk_nonstd m)

/-- **Lemma II**: for any standard sentence `s`, if `T` is complete, `T ⊢ ¬s`, and
`T ⊢ ∃ n, Proof_T(n, ⌈s⌉)`, then `T ⊢ remote(⌈s⌉)`. -/
theorem lemmaII {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hComp : T.IsComplete)
    (hMin : SatisfiesLeastNumberPrinciple T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMap φDiag proofF))
    {s : Language.arithmetic.Sentence}
    (hNotS : HilbertProves T (∼s))
    (hExProof : HilbertProves T
      (∃' (proofF.substBound ![((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1))),
        ↑(encodeSentence s)]))) :
    HilbertProves T
      (substNumeral (remoteFormula proofF (dgnFormulaOfGraph graphH)) (encodeSentence s)) := by
  have hCon : IsSyntacticallyConsistent T :=
    (isSyntacticallyConsistent_iff_isSatisfiable (T := T)).mpr hComp.1
  have hNotDiag : ¬ HilbertProves T (extensionDiagSentence φDiag proofF s) :=
    not_hilbertProves_extensionDiagSentence hPA hCon hMin hProof hDiag hNotS hExProof
  have hProvesNotDiag : HilbertProves T (∼(extensionDiagSentence φDiag proofF s)) := by
    rcases hComp.2 (extensionDiagSentence φDiag proofF s) with hpos | hneg
    · exact False.elim (hNotDiag (hilbertProves_iff_models.mpr hpos))
    · exact hilbertProves_iff_models.mpr hneg
  exact hilbertProves_remote_of_hilbertProves_not_diag hPA hMin hDiag hGraphH hProvesNotDiag

end Papers.arxiv_2308_10904
