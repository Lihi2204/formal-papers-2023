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

public import Papers.arxiv_2308_10904.DiagonalExtension

import PaperLib.ModelTheory.Arithmetic.AxiomCoding

/-!
# Al-Johar's Proof of Gödel's First Incompleteness Theorem (With Minimality)

This module formalizes the diagonal fixed-point construction over Robinson's base theory
`paMinusTheory`, the existence and non-standardness of the minimal remote proof code
$\mathfrak{K}$, and Al-Johar's first incompleteness theorem using the minimality principle,
together with its concrete instantiation on Peano arithmetic `peanoTheory`.

## Main declarations

- `Papers.arxiv_2308_10904.diagonalFixedPoint`,
  `Papers.arxiv_2308_10904.realize_diagonalFixedPoint_iff`,
  `Papers.arxiv_2308_10904.hilbertProves_diagonalFixedPoint_iff`: Gödel–Carnap diagonal fixed
  points over any theory extending `paMinusTheory` with a functional representation of `diagSub`.
- `Papers.arxiv_2308_10904.godelSentence`,
  `Papers.arxiv_2308_10904.hilbertProves_remote_godelSentence`: existence of a provably remote
  standard sentence in any complete theory.
- `Papers.arxiv_2308_10904.hasRemoteProofFormula`,
  `Papers.arxiv_2308_10904.isMinRemoteProofFormula`,
  `Papers.arxiv_2308_10904.existsUnique_minRemoteProof_of_complete`,
  `Papers.arxiv_2308_10904.minRemoteProof_nonstandard`: arithmetic definition, unique
  existence in models of complete theories, and non-standardness of the minimal proof code
  $\mathfrak{K}$ of a remote sentence.
- `Papers.arxiv_2308_10904.alJoharMinTemplate`,
  `Papers.arxiv_2308_10904.alJoharSentenceMin`,
  `Papers.arxiv_2308_10904.not_hilbertProves_alJoharSentenceMin`,
  `Papers.arxiv_2308_10904.incompleteness_with_minimality`: Al-Johar's incompleteness proof via
  $\mathfrak{K}$ and $\sigma^* = D(E_\sigma(v))$.
- `Papers.arxiv_2308_10904.incompleteness_with_minimality_of_peano`,
  `Papers.arxiv_2308_10904.peanoTheory_incomplete_with_minimality`: concrete instantiations for
  computably axiomatizable extensions of `peanoTheory` and for `peanoTheory` itself.

## Source correspondence

- `arXiv:2308.10904`, Section 2 (definition of $\mathfrak{K}$, existence of a remote sentence,
  undecidable sentence $\sigma$, auxiliary sentence $\sigma^* = D(E_\sigma(v))$, and proof of
  incompleteness).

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

private lemma hilbertProves_of_models_paMinusMin {T : Language.arithmetic.Theory}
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

private lemma false_of_isSyntacticallyConsistent_paMinusMin {T : Language.arithmetic.Theory}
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

private lemma fin_snoc_default1Min {α : Type*} (x : α) :
    Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc1Min {α : Type*} (a b : α) :
    Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc2Min {α : Type*} (a b c : α) :
    Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma realize_subst1Min {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 1)
    (t₀ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k; rfl

private lemma realize_subst2Min {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k <;> rfl

private lemma realize_subst1_bvarMin {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 1) (i : Fin n) (xs : Fin n → M) :
    (φ.substBound ![&i]).Realize Empty.elim xs ↔ φ.Realize Empty.elim ![xs i] := by
  rw [realize_subst1Min]; rfl

private lemma realize_subst2_bvarMin {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 2) (i j : Fin n) (xs : Fin n → M) :
    (φ.substBound ![&i, &j]).Realize Empty.elim xs ↔ φ.Realize Empty.elim ![xs i, xs j] := by
  rw [realize_subst2Min]; rfl

/-! ### 1. Diagonal Fixed-Point Lemma Over `paMinusTheory` -/

/-- Diagonal fixed-point sentence `diagonalFixedPoint φDiag ψ` associated to a unary formula
`ψ : Language.arithmetic.BoundedFormula Empty 1` via a binary diagonal-substitution formula
`φDiag`. -/
def diagonalFixedPoint (φDiag : Language.arithmetic.BoundedFormula Empty 2)
    (ψ : Language.arithmetic.BoundedFormula Empty 1) : Language.arithmetic.Sentence :=
  let θ : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (φDiag.substBound ![&0, &1] ⊓ ψ.substBound ![&1])
  substNumeral θ (encodeFormula1 θ)

/-- Definitional equation unfolding `diagonalFixedPoint`. -/
theorem diagonalFixedPoint_def (φDiag : Language.arithmetic.BoundedFormula Empty 2)
    (ψ : Language.arithmetic.BoundedFormula Empty 1) :
    diagonalFixedPoint φDiag ψ =
      (let θ : Language.arithmetic.BoundedFormula Empty 1 :=
         ∃' (φDiag.substBound ![&0, &1] ⊓ ψ.substBound ![&1])
       substNumeral θ (encodeFormula1 θ)) := rfl

/-- Semantic fixed-point property of `diagonalFixedPoint φDiag ψ` in any compatible model
`M ⊨ T` when `RepresentsFunction T φDiag diagSub`. -/
theorem realize_diagonalFixedPoint_iff {T : Language.arithmetic.Theory}
    {φDiag : Language.arithmetic.BoundedFormula Empty 2}
    (hDiag : RepresentsFunction T φDiag diagSub)
    (ψ : Language.arithmetic.BoundedFormula Empty 1)
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T] :
    (M ⊨ diagonalFixedPoint φDiag ψ) ↔
      ψ.Realize Empty.elim ![(encodeSentence (diagonalFixedPoint φDiag ψ) : M)] := by
  rw [diagonalFixedPoint_def]
  set θ : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (φDiag.substBound ![&0, &1] ⊓ ψ.substBound ![&1])
  rw [realize_substNumeral_iff θ (encodeFormula1 θ)]
  rw [← diagSub_encodeFormula1 θ]
  generalize encodeFormula1 θ = c
  simp only [θ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2_bvarMin,
    realize_subst1_bvarMin, fin_snoc1Min, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_of_representsFunction hDiag c]
  exact ⟨fun ⟨_, rfl, hψ⟩ ↦ hψ, fun hψ ↦ ⟨(diagSub c : M), rfl, hψ⟩⟩

/-- Syntactic fixed-point equivalence
`⊢_T diagonalFixedPoint φDiag ψ ↔ ψ(⌈diagonalFixedPoint φDiag ψ⌉)`
for any theory `T` extending `paMinusTheory`. -/
theorem hilbertProves_diagonalFixedPoint_iff {T : Language.arithmetic.Theory}
    {φDiag : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (ψ : Language.arithmetic.BoundedFormula Empty 1) :
    HilbertProves T
      (diagonalFixedPoint φDiag ψ ⇔
        substNumeral ψ (encodeSentence (diagonalFixedPoint φDiag ψ))) := by
  refine hilbertProves_of_models_paMinusMin hPA _ fun M _ _ _ _ _ _ ↦ ?_
  rw [Sentence.realize_iff, realize_substNumeral_iff (M := M)]
  exact realize_diagonalFixedPoint_iff hDiag ψ

/-! ### 2. Existence of a Remote Sentence and Minimal Remote Proof Code $\mathfrak{K}$ -/

/-- Canonical Gödel sentence `godelSentence φDiag proofF` asserting its own unprovability via
`proofF`: `G ↔ ¬ ∃ n, proofF(n, ⌈G⌉)`. -/
def godelSentence (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.Sentence :=
  diagonalFixedPoint φDiag (∼(∃' proofF.substBound ![&1, &0]))

/-- Definitional equation unfolding `godelSentence`. -/
theorem godelSentence_def (φDiag proofF : Language.arithmetic.BoundedFormula Empty 2) :
    godelSentence φDiag proofF =
      diagonalFixedPoint φDiag (∼(∃' proofF.substBound ![&1, &0])) := rfl

/-- Semantic characterization of `godelSentence φDiag proofF` in any compatible model `M ⊨ T`. -/
theorem realize_godelSentence_iff {T : Language.arithmetic.Theory}
    {φDiag : Language.arithmetic.BoundedFormula Empty 2}
    (hDiag : RepresentsFunction T φDiag diagSub)
    (proofF : Language.arithmetic.BoundedFormula Empty 2)
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T] :
    (M ⊨ godelSentence φDiag proofF) ↔
      ¬ ∃ n : M,
        proofF.Realize Empty.elim ![n, (encodeSentence (godelSentence φDiag proofF) : M)] := by
  rw [godelSentence_def, realize_diagonalFixedPoint_iff hDiag]
  simp only [BoundedFormula.realize_not, BoundedFormula.realize_ex, realize_subst2_bvarMin,
    fin_snoc1Min, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- In any syntactically consistent theory extending `paMinusTheory`, `godelSentence φDiag proofF`
is unprovable. -/
theorem not_hilbertProves_godelSentence {T : Language.arithmetic.Theory}
    {φDiag proofF : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hCon : IsSyntacticallyConsistent T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub) :
    ¬ HilbertProves T (godelSentence φDiag proofF) := by
  intro hG
  refine false_of_isSyntacticallyConsistent_paMinusMin hPA hCon fun M _ _ _ _ _ _ ↦ ?_
  obtain ⟨n, hnNat⟩ :=
    (RepresentsProofPred.exists_nat_realize_iff hProof (godelSentence φDiag proofF)).mpr hG
  have hnM := RepresentsProofPred.models_of_nat_realize hProof (M := M) hnNat
  have hGM := (hilbertProves_iff_models.mp hG).realize_sentence M
  rw [realize_godelSentence_iff hDiag proofF] at hGM
  exact hGM ⟨(n : M), hnM⟩

/-- In any complete theory extending `paMinusTheory` with least-number principle,
`godelSentence φDiag proofF` is provably remote. -/
theorem hilbertProves_remote_godelSentence {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hComp : T.IsComplete)
    (hMin : SatisfiesLeastNumberPrinciple T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMap φDiag proofF)) :
    HilbertProves T
      (substNumeral (remoteFormula proofF (dgnFormulaOfGraph graphH))
        (encodeSentence (godelSentence φDiag proofF))) := by
  have hCon : IsSyntacticallyConsistent T :=
    (isSyntacticallyConsistent_iff_isSatisfiable (T := T)).mpr hComp.1
  have hNotG : HilbertProves T (∼(godelSentence φDiag proofF)) := by
    rcases hComp.2 (godelSentence φDiag proofF) with hpos | hneg
    · exact False.elim (not_hilbertProves_godelSentence hPA hCon hProof hDiag
        (hilbertProves_iff_models.mpr hpos))
    · exact hilbertProves_iff_models.mpr hneg
  have hExProof : HilbertProves T
      (∃' (proofF.substBound ![((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1))),
        ↑(encodeSentence (godelSentence φDiag proofF))])) := by
    refine hilbertProves_of_models_paMinusMin hPA _ fun M _ _ _ _ _ _ ↦ ?_
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex, hemp,
      fin_snoc_default1Min, realize_subst2Min, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, Matrix.cons_val_zero, realize_natCast]
    have hMnotG := (hilbertProves_iff_models.mp hNotG).realize_sentence M
    rw [Sentence.realize_not, realize_godelSentence_iff hDiag proofF, not_not] at hMnotG
    exact hMnotG
  exact lemmaII hPA hComp hMin hProof hDiag hGraphH hNotG hExProof

/-- Unary formula `hasRemoteProofFormula proofF dgn` in free variable `&0 = k`, expressing
`∃ y, remote(y) ∧ proofF(k, y)`. -/
def hasRemoteProofFormula (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∃' ((remoteFormula proofF dgn).substBound ![&1] ⊓ proofF.substBound ![&0, &1])

/-- Definitional equation unfolding `hasRemoteProofFormula`. -/
theorem hasRemoteProofFormula_def (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) :
    hasRemoteProofFormula proofF dgn =
      ∃' ((remoteFormula proofF dgn).substBound ![&1] ⊓ proofF.substBound ![&0, &1]) := rfl

/-- Semantic characterization of `hasRemoteProofFormula proofF dgn` in any compatible structure. -/
theorem realize_hasRemoteProofFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) (k : M) :
    (hasRemoteProofFormula proofF dgn).Realize Empty.elim ![k] ↔
      ∃ y : M, (remoteFormula proofF dgn).Realize Empty.elim ![y] ∧
        proofF.Realize Empty.elim ![k, y] := by
  simp only [hasRemoteProofFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_subst1_bvarMin, realize_subst2_bvarMin, fin_snoc1Min, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- Unary formula `isMinRemoteProofFormula proofF dgn` in free variable `&0 = x`, defining the
minimal code $\mathfrak{K}$ of a proof of a remote sentence:
`x = min k : ∃ y, remote(y) ∧ proofF(k, y)`. -/
def isMinRemoteProofFormula (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  hasRemoteProofFormula proofF dgn ⊓
    ∀' ((hasRemoteProofFormula proofF dgn).substBound ![&1] ⟹
      Term.le (L := Language.arithmetic) (&0) (&1))

/-- Definitional equation unfolding `isMinRemoteProofFormula`. -/
theorem isMinRemoteProofFormula_def (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) :
    isMinRemoteProofFormula proofF dgn =
      (hasRemoteProofFormula proofF dgn ⊓
        ∀' ((hasRemoteProofFormula proofF dgn).substBound ![&1] ⟹
          Term.le (L := Language.arithmetic) (&0) (&1))) := rfl

/-- Semantic characterization of `isMinRemoteProofFormula proofF dgn` in any compatible
structure. -/
theorem realize_isMinRemoteProofFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) (x : M) :
    (isMinRemoteProofFormula proofF dgn).Realize Empty.elim ![x] ↔
      (∃ y : M, (remoteFormula proofF dgn).Realize Empty.elim ![y] ∧
        proofF.Realize Empty.elim ![x, y]) ∧
      ∀ k : M, (∃ y : M, (remoteFormula proofF dgn).Realize Empty.elim ![y] ∧
        proofF.Realize Empty.elim ![k, y]) → x ≤ k := by
  simp only [isMinRemoteProofFormula, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, Term.realize_le, realize_subst1_bvarMin, fin_snoc1Min,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_hasRemoteProofFormula_iff]
  rfl

/-- In any compatible model `M ⊨ T` of a complete theory `T`, there exists a unique element
`K : M` satisfying `isMinRemoteProofFormula proofF (dgnFormulaOfGraph graphH)`. -/
theorem existsUnique_minRemoteProof_of_complete {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hComp : T.IsComplete)
    (hMin : SatisfiesLeastNumberPrinciple T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMap φDiag proofF))
    (M : Type) [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T] :
    ∃! K : M,
      (isMinRemoteProofFormula proofF (dgnFormulaOfGraph graphH)).Realize Empty.elim ![K] := by
  set G := godelSentence φDiag proofF
  set dgn := dgnFormulaOfGraph graphH
  have hRemG := (hilbertProves_iff_models.mp
    (hilbertProves_remote_godelSentence hPA hComp hMin hProof hDiag hGraphH)).realize_sentence M
  rw [realize_substNumeral_iff (M := M)] at hRemG
  have hCon : IsSyntacticallyConsistent T :=
    (isSyntacticallyConsistent_iff_isSatisfiable (T := T)).mpr hComp.1
  have hNotG : HilbertProves T (∼G) := by
    rcases hComp.2 G with hpos | hneg
    · exact False.elim (not_hilbertProves_godelSentence hPA hCon hProof hDiag
        (hilbertProves_iff_models.mpr hpos))
    · exact hilbertProves_iff_models.mpr hneg
  have hMnotG := (hilbertProves_iff_models.mp hNotG).realize_sentence M
  rw [Sentence.realize_not, realize_godelSentence_iff hDiag proofF, not_not] at hMnotG
  obtain ⟨k₀, hk₀⟩ := hMnotG
  have hne : ∃ w : M, (hasRemoteProofFormula proofF dgn).Realize Empty.elim ![w] :=
    ⟨k₀, (realize_hasRemoteProofFormula_iff proofF dgn k₀).mpr
      ⟨(encodeSentence G : M), hRemG, hk₀⟩⟩
  obtain ⟨K, hK, hKmin⟩ := hMin M (hasRemoteProofFormula proofF dgn) hne
  refine ⟨K, (realize_isMinRemoteProofFormula_iff proofF dgn K).mpr ⟨?_, fun k hk ↦ ?_⟩,
    fun K' hK' ↦ ?_⟩
  · exact (realize_hasRemoteProofFormula_iff proofF dgn K).mp hK
  · exact hKmin k ((realize_hasRemoteProofFormula_iff proofF dgn k).mpr hk)
  · have h1 := (realize_isMinRemoteProofFormula_iff proofF dgn K).mp
      ((realize_isMinRemoteProofFormula_iff proofF dgn K).mpr
        ⟨(realize_hasRemoteProofFormula_iff proofF dgn K).mp hK,
         fun k hk ↦ hKmin k ((realize_hasRemoteProofFormula_iff proofF dgn k).mpr hk)⟩)
    have h2 := (realize_isMinRemoteProofFormula_iff proofF dgn K').mp hK'
    exact le_antisymm (h2.2 K h1.1) (h1.2 K' h2.1)

/-- In any compatible model `M ⊨ T`, every element `K : M` satisfying
`isMinRemoteProofFormula proofF (dgnFormulaOfGraph graphH)` is non-standard. -/
theorem minRemoteProof_nonstandard {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMap φDiag proofF))
    {M : Type} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T]
    {K : M}
    (hK : (isMinRemoteProofFormula proofF (dgnFormulaOfGraph graphH)).Realize Empty.elim ![K])
    (n : ℕ) : K ≠ (n : M) := by
  rintro rfl
  obtain ⟨⟨y, hyRem, hyProof⟩, _⟩ := (realize_isMinRemoteProofFormula_iff _ _ _).mp hK
  have hLI := (hilbertProves_iff_models.mp
    (lemmaI hPA hProof hDiag hGraphH n)).realize_sentence M
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    hemp, fin_snoc_default1Min, realize_subst2Min, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, realize_natCast] at hLI
  exact hLI y hyRem (n : M) hyProof rfl

/-! ### 3. Al-Johar's Undecidable Sentence $\sigma$ and Incompleteness Proof -/

/-- Unary fixed-point template `alJoharMinTemplate proofF dgn` in free variable `&0 = v`,
expressing `∀ x k, proofF(x, v) ∧ isMinRemoteProofFormula(k) → k ≤ x`. -/
def alJoharMinTemplate (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∀' ∀' ((proofF.substBound ![&1, &0] ⊓
    (isMinRemoteProofFormula proofF dgn).substBound ![&2]) ⟹
    Term.le (L := Language.arithmetic) (&2) (&1))

/-- Definitional equation unfolding `alJoharMinTemplate`. -/
theorem alJoharMinTemplate_def (proofF dgn : Language.arithmetic.BoundedFormula Empty 2) :
    alJoharMinTemplate proofF dgn =
      ∀' ∀' ((proofF.substBound ![&1, &0] ⊓
        (isMinRemoteProofFormula proofF dgn).substBound ![&2]) ⟹
        Term.le (L := Language.arithmetic) (&2) (&1)) := rfl

/-- Al-Johar's self-referential sentence $\sigma$ asserting that every internal proof of $\sigma$
has code at least $\mathfrak{K}$. -/
def alJoharSentenceMin (φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.Sentence :=
  diagonalFixedPoint φDiag (alJoharMinTemplate proofF (dgnFormulaOfGraph graphH))

/-- Definitional equation unfolding `alJoharSentenceMin`. -/
theorem alJoharSentenceMin_def
    (φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2) :
    alJoharSentenceMin φDiag proofF graphH =
      diagonalFixedPoint φDiag (alJoharMinTemplate proofF (dgnFormulaOfGraph graphH)) := rfl

/-- Semantic characterization of `alJoharSentenceMin φDiag proofF graphH` in any compatible model
`M ⊨ T`. -/
theorem realize_alJoharSentenceMin_iff {T : Language.arithmetic.Theory}
    {φDiag : Language.arithmetic.BoundedFormula Empty 2}
    (hDiag : RepresentsFunction T φDiag diagSub)
    (proofF graphH : Language.arithmetic.BoundedFormula Empty 2)
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T] :
    (M ⊨ alJoharSentenceMin φDiag proofF graphH) ↔
      ∀ x k : M,
        proofF.Realize Empty.elim
          ![x, (encodeSentence (alJoharSentenceMin φDiag proofF graphH) : M)] →
        (isMinRemoteProofFormula proofF (dgnFormulaOfGraph graphH)).Realize Empty.elim ![k] →
        k ≤ x := by
  rw [alJoharSentenceMin_def, realize_diagonalFixedPoint_iff hDiag]
  simp only [alJoharMinTemplate, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, Term.realize_le, realize_subst2_bvarMin, realize_subst1_bvarMin,
    fin_snoc1Min, fin_snoc2Min, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine forall_congr' fun x ↦ forall_congr' fun k ↦ ?_
  tauto

/-- In any complete theory extending `paMinusTheory` with least-number principle,
`alJoharSentenceMin φDiag proofF graphH` is not provable in `T`. -/
theorem not_hilbertProves_alJoharSentenceMin {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hComp : T.IsComplete)
    (hMin : SatisfiesLeastNumberPrinciple T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMap φDiag proofF)) :
    ¬ HilbertProves T (alJoharSentenceMin φDiag proofF graphH) := by
  intro hSigma
  have hCon : IsSyntacticallyConsistent T :=
    (isSyntacticallyConsistent_iff_isSatisfiable (T := T)).mpr hComp.1
  refine false_of_isSyntacticallyConsistent_paMinusMin hPA hCon fun M _ _ _ _ _ hMPa ↦ ?_
  obtain ⟨K, hK, _⟩ :=
    existsUnique_minRemoteProof_of_complete hPA hComp hMin hProof hDiag hGraphH M
  obtain ⟨m, hmNat⟩ :=
    (RepresentsProofPred.exists_nat_realize_iff hProof
      (alJoharSentenceMin φDiag proofF graphH)).mpr hSigma
  have hmM := RepresentsProofPred.models_of_nat_realize hProof (M := M) hmNat
  have hMσ := (hilbertProves_iff_models.mp hSigma).realize_sentence M
  rw [realize_alJoharSentenceMin_iff hDiag proofF graphH] at hMσ
  have hKm : K ≤ standardEmbedding M m := by
    simpa [standardEmbedding_apply] using hMσ (m : M) K hmM hK
  have hKnonstd : K ∉ Set.range (standardEmbedding M) := by
    rintro ⟨n, rfl⟩
    exact minRemoteProof_nonstandard hPA hProof hDiag hGraphH hK n
      (standardEmbedding_apply (M := M) n)
  exact not_lt_of_ge hKm (standardEmbedding_lt_of_notMem_range hKnonstd m)

/-- Auxiliary diagonal sentence $\sigma^* = D(E_\sigma(v))$ for Al-Johar's sentence $\sigma$:
in a complete theory `T`, $\sigma^*$ is unprovable in `T`, hence refuted, establishing
`T ⊢ remote(⌈σ⌉)`. -/
theorem sigmaStar_not_hilbertProves_and_remote {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hComp : T.IsComplete)
    (hMin : SatisfiesLeastNumberPrinciple T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMap φDiag proofF)) :
    let σ := alJoharSentenceMin φDiag proofF graphH
    let σStar := extensionDiagSentence φDiag proofF σ
    ¬ HilbertProves T σStar ∧
      HilbertProves T
        (substNumeral (remoteFormula proofF (dgnFormulaOfGraph graphH)) (encodeSentence σ)) := by
  intro σ σStar
  have hCon : IsSyntacticallyConsistent T :=
    (isSyntacticallyConsistent_iff_isSatisfiable (T := T)).mpr hComp.1
  have hNotσ : HilbertProves T (∼σ) := by
    rcases hComp.2 σ with hpos | hneg
    · exact False.elim (not_hilbertProves_alJoharSentenceMin hPA hComp hMin hProof hDiag hGraphH
        (hilbertProves_iff_models.mpr hpos))
    · exact hilbertProves_iff_models.mpr hneg
  have hExProof : HilbertProves T
      (∃' (proofF.substBound ![((&0 : Language.arithmetic.Term (Empty ⊕ Fin 1))),
        ↑(encodeSentence σ)])) := by
    refine hilbertProves_of_models_paMinusMin hPA _ fun M _ _ _ _ _ _ ↦ ?_
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex, hemp,
      fin_snoc_default1Min, realize_subst2Min, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, Matrix.cons_val_zero, realize_natCast]
    have hMnotσ := (hilbertProves_iff_models.mp hNotσ).realize_sentence M
    rw [Sentence.realize_not, realize_alJoharSentenceMin_iff hDiag proofF graphH] at hMnotσ
    push Not at hMnotσ
    obtain ⟨x, _, hx, _, _⟩ := hMnotσ
    exact ⟨x, hx⟩
  have hNotStar : ¬ HilbertProves T σStar :=
    not_hilbertProves_extensionDiagSentence hPA hCon hMin hProof hDiag hNotσ hExProof
  have hProvesNotStar : HilbertProves T (∼σStar) := by
    rcases hComp.2 σStar with hpos | hneg
    · exact False.elim (hNotStar (hilbertProves_iff_models.mpr hpos))
    · exact hilbertProves_iff_models.mpr hneg
  exact ⟨hNotStar, hilbertProves_remote_of_hilbertProves_not_diag hPA hMin hDiag hGraphH
    hProvesNotStar⟩

/-- **Al-Johar's First Incompleteness Theorem (With Minimality)**: any first-order theory `T`
extending `paMinusTheory` that satisfies the definable least-number principle and represents
its proof predicate, diagonal substitution, and `extensionDiagCodeMap` cannot be complete. -/
theorem incompleteness_with_minimality {T : Language.arithmetic.Theory}
    {φDiag proofF graphH : Language.arithmetic.BoundedFormula Empty 2}
    (hPA : paMinusTheory ⊆ T)
    (hMin : SatisfiesLeastNumberPrinciple T)
    (hProof : RepresentsProofPred T proofF)
    (hDiag : RepresentsFunction T φDiag diagSub)
    (hGraphH : RepresentsFunction T graphH (extensionDiagCodeMap φDiag proofF)) :
    ¬ T.IsComplete := by
  intro hComp
  have hCon : IsSyntacticallyConsistent T :=
    (isSyntacticallyConsistent_iff_isSatisfiable (T := T)).mpr hComp.1
  set σ := alJoharSentenceMin φDiag proofF graphH
  have hNotσ : HilbertProves T (∼σ) := by
    rcases hComp.2 σ with hpos | hneg
    · exact False.elim (not_hilbertProves_alJoharSentenceMin hPA hComp hMin hProof hDiag hGraphH
        (hilbertProves_iff_models.mpr hpos))
    · exact hilbertProves_iff_models.mpr hneg
  have hRemσ : HilbertProves T
      (substNumeral (remoteFormula proofF (dgnFormulaOfGraph graphH)) (encodeSentence σ)) :=
    (sigmaStar_not_hilbertProves_and_remote hPA hComp hMin hProof hDiag hGraphH).2
  refine false_of_isSyntacticallyConsistent_paMinusMin hPA hCon fun M _ _ _ _ _ _ ↦ ?_
  have hMnotσ := (hilbertProves_iff_models.mp hNotσ).realize_sentence M
  rw [Sentence.realize_not, realize_alJoharSentenceMin_iff hDiag proofF graphH] at hMnotσ
  push Not at hMnotσ
  obtain ⟨x, k, hxProof, hkMin, hxk⟩ := hMnotσ
  have hMrem := (hilbertProves_iff_models.mp hRemσ).realize_sentence M
  rw [realize_substNumeral_iff (M := M)] at hMrem
  have hkMin' := (realize_isMinRemoteProofFormula_iff _ _ _).mp hkMin
  have hkx : k ≤ x := hkMin'.2 x ⟨(encodeSentence σ : M), hMrem, hxProof⟩
  exact not_lt_of_ge hkx hxk

/-- **Al-Johar's First Incompleteness Theorem for Extensions of Peano Arithmetic**: any
theory `T` extending `peanoTheory` with a computable set of axiom codes is incomplete, and if `T`
is syntactically consistent then `T` admits a syntactically undecidable sentence. -/
theorem incompleteness_with_minimality_of_peano {T : Language.arithmetic.Theory}
    (hPA : peanoTheory ⊆ T)
    (hT : ComputablePred (fun c : ℕ ↦ ∃ τ ∈ T, encodeSentence τ = c)) :
    ¬ T.IsComplete ∧
      (IsSyntacticallyConsistent T →
        ∃ σ : Language.arithmetic.Sentence, ¬ HilbertProves T σ ∧ ¬ HilbertProves T (∼σ)) := by
  obtain ⟨proofF, hProof⟩ := exists_representsProofPred_of_peano hPA hT
  obtain ⟨φDiag, _, hDiag⟩ := exists_representsFunction_of_peano hPA primrec_diagSub
  obtain ⟨graphH, _, hGraphH⟩ :=
    exists_representsFunction_of_peano hPA (primrec_extensionDiagCodeMap φDiag proofF)
  have hPAMinus : paMinusTheory ⊆ T := paMinusTheory_subset_peanoTheory.trans hPA
  have hMin : SatisfiesLeastNumberPrinciple T := satisfiesLeastNumberPrinciple_of_peano hPA
  have hIncomp : ¬ T.IsComplete :=
    incompleteness_with_minimality hPAMinus hMin hProof hDiag hGraphH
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

/-- **Incompleteness of Peano Arithmetic (Via Minimality)**: `peanoTheory` is incomplete and
admits a syntactically undecidable sentence. -/
theorem peanoTheory_incomplete_with_minimality :
    ¬ peanoTheory.IsComplete ∧
      ∃ σ : Language.arithmetic.Sentence,
        ¬ HilbertProves peanoTheory σ ∧ ¬ HilbertProves peanoTheory (∼σ) := by
  have h := incompleteness_with_minimality_of_peano (Set.Subset.refl peanoTheory)
    primrecPred_isPeanoAxiomCode.computablePred
  exact ⟨h.1, h.2 peanoTheory_isSyntacticallyConsistent⟩

end Papers.arxiv_2308_10904
