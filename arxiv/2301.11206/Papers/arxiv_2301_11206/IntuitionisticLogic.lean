module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dafa Li, "Simplifying the axiomatization
   for the ordered affine geometry via a theorem prover", arXiv:2301.11206,
   https://arxiv.org/abs/2301.11206v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Predicate.Syntax
public import PaperLib.Logic.Intuitionistic.Predicate.Hilbert
public import Papers.arxiv_2301_11206.Defs

/-!
# Intuitionistic First-Order Signature and Syntactic Derivations for Directed Lines

Syntactic intuitionistic first-order theory and constructive Hilbert-system derivations of the
directed-line fragment of von Plato's ordered affine geometry as simplified by Dafa Li
(`arXiv:2301.11206v2`), built on Mathlib's `FirstOrder.Language` and
`PaperLib.Logic.Intuitionistic.Predicate.{Syntax, Hilbert}` under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2301.11206v2`)

- Section 2, eqs. (1)–(9): `sentenceI5`–`sentenceI8`, `vonPlatoSentenceSet`, `conFormula`,
  `sentenceConv`, `provable_sentenceConv_biimp_sentenceI7`, `sentenceW1`–`sentenceW4`,
  `provable_sentenceI7_biimp_conj_w`
- Section 3, eq. (10), lines 148–159, Lemmas 1–3, Theorems 1–3: `sentenceSym`,
  `simplifiedSentenceSet`, `provable_w1_of_i6`, `provable_w4_of_i6`, `provable_lemma1`,
  `provable_lemma2`, `provable_theorem1`, `provable_lemma3`, `provable_theorem2`,
  `equivTheory_simplified_vonPlato`, `provable_theorem3_biimp`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11206

open FirstOrder FirstOrder.Language PaperLib.OrderedAffineGeometry

/-! ### 1. Canonical Directed-Line Signature and Closed Sentences -/

section SignatureAndSentences

/-- Canonical first-order language for directed lines with unary `rev` and binary `Undir`. -/
@[expose] def directedLineLang : FirstOrder.Language.{0, 0} where
  Functions | 1 => PUnit | _ => PEmpty
  Relations | 2 => PUnit | _ => PEmpty
theorem directedLineLang_def : directedLineLang =
    { Functions := fun | 1 => PUnit | _ => PEmpty
      Relations := fun | 2 => PUnit | _ => PEmpty } := (rfl)

/-- The unary line-reversal function symbol `rev` in `directedLineLang`. -/
@[expose] def revSym : directedLineLang.Functions 1 := PUnit.unit
theorem revSym_def : revSym = PUnit.unit := (rfl)

/-- The binary unequal-direction relation symbol `Undir` in `directedLineLang`. -/
@[expose] def undirSym : directedLineLang.Relations 2 := PUnit.unit
theorem undirSym_def : undirSym = PUnit.unit := (rfl)

/-- Applies the unary function symbol `revSym` to a term `t`. -/
def revTerm {α : Type*} {n : ℕ} (t : directedLineLang.Term (α ⊕ Fin n)) :
    directedLineLang.Term (α ⊕ Fin n) := Term.func revSym ![t]
theorem revTerm_def {α : Type*} {n : ℕ} (t : directedLineLang.Term (α ⊕ Fin n)) :
    revTerm t = Term.func revSym ![t] := (rfl)

/-- Atomic relational formula `Undir(t, u)` in `directedLineLang`. -/
def undirFormula {α : Type*} {n : ℕ} (t u : directedLineLang.Term (α ⊕ Fin n)) :
    directedLineLang.IntBoundedFormula α n := IntBoundedFormula.rel undirSym ![t, u]
theorem undirFormula_def {α : Type*} {n : ℕ} (t u : directedLineLang.Term (α ⊕ Fin n)) :
    undirFormula t u = IntBoundedFormula.rel undirSym ![t, u] := (rfl)

/-- Syntactic convergence formula `Con(t, u) := Undir(t, u) ∧ Undir(t, rev(u))`. -/
def conFormula {α : Type*} {n : ℕ} (t u : directedLineLang.Term (α ⊕ Fin n)) :
    directedLineLang.IntBoundedFormula α n := (undirFormula t u).and (undirFormula t (revTerm u))
theorem conFormula_def {α : Type*} {n : ℕ} (t u : directedLineLang.Term (α ⊕ Fin n)) :
    conFormula t u = (undirFormula t u).and (undirFormula t (revTerm u)) := (rfl)

/-- First-order sentence `∀ l, ¬ Undir(l, l)` (Axiom I.5). -/
def sentenceI5 : directedLineLang.IntSentence :=
  (undirFormula (Term.var (.inr 0)) (Term.var (.inr 0))).neg.all
theorem sentenceI5_def :
    sentenceI5 = (undirFormula (Term.var (.inr 0)) (Term.var (.inr 0))).neg.all := (rfl)

/-- First-order sentence `∀ l m n, Undir(l, m) → Undir(l, n) ∨ Undir(m, n)` (Axiom I.6). -/
def sentenceI6 : directedLineLang.IntSentence :=
  ((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).imp
    ((undirFormula (Term.var (.inr 0)) (Term.var (.inr 2))).or
      (undirFormula (Term.var (.inr 1)) (Term.var (.inr 2))))).all.all.all
theorem sentenceI6_def :
    sentenceI6 = ((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).imp
      ((undirFormula (Term.var (.inr 0)) (Term.var (.inr 2))).or
        (undirFormula (Term.var (.inr 1)) (Term.var (.inr 2))))).all.all.all := (rfl)

/-- First-order sentence for Axiom I.7 (convergence cotransitivity in `Undir` and `rev`). -/
def sentenceI7 : directedLineLang.IntSentence :=
  (((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).and
      (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1))))).imp
    (((undirFormula (Term.var (.inr 0)) (Term.var (.inr 2))).and
        (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 2))))).or
      ((undirFormula (Term.var (.inr 1)) (Term.var (.inr 2))).and
        (undirFormula (Term.var (.inr 1)) (revTerm (Term.var (.inr 2))))))).all.all.all
theorem sentenceI7_def : sentenceI7 =
    (((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).and
        (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1))))).imp
      (((undirFormula (Term.var (.inr 0)) (Term.var (.inr 2))).and
          (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 2))))).or
        ((undirFormula (Term.var (.inr 1)) (Term.var (.inr 2))).and
          (undirFormula (Term.var (.inr 1)) (revTerm (Term.var (.inr 2))))))).all.all.all :=
  (rfl)

/-- First-order sentence `∀ l m, Undir(l, m) ∨ Undir(l, rev(m))` (Axiom I.8). -/
def sentenceI8 : directedLineLang.IntSentence :=
  ((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).or
    (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1))))).all.all
theorem sentenceI8_def :
    sentenceI8 = ((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).or
      (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1))))).all.all := (rfl)

/-- First-order sentence `∀ l m n, Con(l, m) → Con(l, n) ∨ Con(m, n)` via `conFormula`. -/
def sentenceConv : directedLineLang.IntSentence :=
  ((conFormula (Term.var (.inr 0)) (Term.var (.inr 1))).imp
    ((conFormula (Term.var (.inr 0)) (Term.var (.inr 2))).or
      (conFormula (Term.var (.inr 1)) (Term.var (.inr 2))))).all.all.all
theorem sentenceConv_def :
    sentenceConv = ((conFormula (Term.var (.inr 0)) (Term.var (.inr 1))).imp
      ((conFormula (Term.var (.inr 0)) (Term.var (.inr 2))).or
        (conFormula (Term.var (.inr 1)) (Term.var (.inr 2))))).all.all.all := (rfl)

/-- Syntactic identity between `sentenceConv` and `sentenceI7`. -/
theorem sentenceConv_eq_sentenceI7 : sentenceConv = sentenceI7 := (rfl)

/-- First conjunctive clause `w1` of `sentenceI7`. -/
def sentenceW1 : directedLineLang.IntSentence :=
  (((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).and
      (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1))))).imp
    ((undirFormula (Term.var (.inr 0)) (Term.var (.inr 2))).or
      (undirFormula (Term.var (.inr 1)) (Term.var (.inr 2))))).all.all.all
theorem sentenceW1_def : sentenceW1 =
    (((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).and
        (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1))))).imp
      ((undirFormula (Term.var (.inr 0)) (Term.var (.inr 2))).or
        (undirFormula (Term.var (.inr 1)) (Term.var (.inr 2))))).all.all.all := (rfl)

/-- Second conjunctive clause `w2` of `sentenceI7`. -/
def sentenceW2 : directedLineLang.IntSentence :=
  (((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).and
      (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1))))).imp
    ((undirFormula (Term.var (.inr 0)) (Term.var (.inr 2))).or
      (undirFormula (Term.var (.inr 1)) (revTerm (Term.var (.inr 2)))))).all.all.all
theorem sentenceW2_def : sentenceW2 =
    (((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).and
        (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1))))).imp
      ((undirFormula (Term.var (.inr 0)) (Term.var (.inr 2))).or
        (undirFormula (Term.var (.inr 1)) (revTerm (Term.var (.inr 2)))))).all.all.all := (rfl)

/-- Third conjunctive clause `w3` of `sentenceI7`. -/
def sentenceW3 : directedLineLang.IntSentence :=
  (((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).and
      (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1))))).imp
    ((undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 2)))).or
      (undirFormula (Term.var (.inr 1)) (Term.var (.inr 2))))).all.all.all
theorem sentenceW3_def : sentenceW3 =
    (((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).and
        (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1))))).imp
      ((undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 2)))).or
        (undirFormula (Term.var (.inr 1)) (Term.var (.inr 2))))).all.all.all := (rfl)

/-- Fourth conjunctive clause `w4` of `sentenceI7`. -/
def sentenceW4 : directedLineLang.IntSentence :=
  (((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).and
      (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1))))).imp
    ((undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 2)))).or
      (undirFormula (Term.var (.inr 1)) (revTerm (Term.var (.inr 2)))))).all.all.all
theorem sentenceW4_def : sentenceW4 =
    (((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).and
        (undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1))))).imp
      ((undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 2)))).or
        (undirFormula (Term.var (.inr 1)) (revTerm (Term.var (.inr 2)))))).all.all.all := (rfl)

/-- First-order sentence `∀ l m, Undir(l, rev(m)) → Undir(m, rev(l))` (Axiom `SYM`). -/
def sentenceSym : directedLineLang.IntSentence :=
  ((undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1)))).imp
    (undirFormula (Term.var (.inr 1)) (revTerm (Term.var (.inr 0))))).all.all
theorem sentenceSym_def :
    sentenceSym = ((undirFormula (Term.var (.inr 0)) (revTerm (Term.var (.inr 1)))).imp
      (undirFormula (Term.var (.inr 1)) (revTerm (Term.var (.inr 0))))).all.all := (rfl)

/-- Closed sentence set `{sentenceI5, sentenceI6, sentenceI7, sentenceI8}`. -/
def vonPlatoSentenceSet : Set directedLineLang.IntSentence :=
  {sentenceI5, sentenceI6, sentenceI7, sentenceI8}
theorem vonPlatoSentenceSet_def :
    vonPlatoSentenceSet = {sentenceI5, sentenceI6, sentenceI7, sentenceI8} := (rfl)
@[simp, grind =] theorem mem_vonPlatoSentenceSet_iff {φ : directedLineLang.IntSentence} :
    φ ∈ vonPlatoSentenceSet ↔
      φ = sentenceI5 ∨ φ = sentenceI6 ∨ φ = sentenceI7 ∨ φ = sentenceI8 := Iff.rfl

/-- Closed sentence set `{sentenceI5, sentenceI6, sentenceI8, sentenceSym}`. -/
def simplifiedSentenceSet : Set directedLineLang.IntSentence :=
  {sentenceI5, sentenceI6, sentenceI8, sentenceSym}
theorem simplifiedSentenceSet_def :
    simplifiedSentenceSet = {sentenceI5, sentenceI6, sentenceI8, sentenceSym} := (rfl)
@[simp, grind =] theorem mem_simplifiedSentenceSet_iff {φ : directedLineLang.IntSentence} :
    φ ∈ simplifiedSentenceSet ↔
      φ = sentenceI5 ∨ φ = sentenceI6 ∨ φ = sentenceI8 ∨ φ = sentenceSym := Iff.rfl

/-- Closed sentence `∀ l m, Undir(l, m) ∨ ¬ Undir(l, m)` (excluded middle for `Undir`). -/
def sentenceUndirExcludedMiddle : directedLineLang.IntSentence :=
  ((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).or
    (undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).neg).all.all
theorem sentenceUndirExcludedMiddle_def :
    sentenceUndirExcludedMiddle =
      ((undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).or
        (undirFormula (Term.var (.inr 0)) (Term.var (.inr 1))).neg).all.all := (rfl)

end SignatureAndSentences

/-! ### 2. Syntactic Constructive Derivations in `IntBoundedFormula.Provable` -/

section SyntacticDerivations

/-- Mutual syntactic intuitionistic derivability between two closed sentence sets `Γ` and `Δ`. -/
def IntFOEquivTheory (Γ Δ : Set directedLineLang.IntSentence) : Prop :=
  (∀ φ ∈ Γ, IntBoundedFormula.Provable Δ φ) ∧ (∀ ψ ∈ Δ, IntBoundedFormula.Provable Γ ψ)
theorem intFOEquivTheory_def (Γ Δ : Set directedLineLang.IntSentence) :
    IntFOEquivTheory Γ Δ = ((∀ φ ∈ Γ, IntBoundedFormula.Provable Δ φ) ∧
      (∀ ψ ∈ Δ, IntBoundedFormula.Provable Γ ψ)) := (rfl)
@[simp, grind =] theorem intFOEquivTheory_iff {Γ Δ : Set directedLineLang.IntSentence} :
    IntFOEquivTheory Γ Δ ↔
      (∀ φ ∈ Γ, IntBoundedFormula.Provable Δ φ) ∧
        (∀ ψ ∈ Δ, IntBoundedFormula.Provable Γ ψ) := Iff.rfl

/-- Reflexivity of `IntFOEquivTheory`. -/
theorem IntFOEquivTheory.refl (Γ : Set directedLineLang.IntSentence) : IntFOEquivTheory Γ Γ :=
  ⟨fun _ h ↦ .hyp h, fun _ h ↦ .hyp h⟩

/-- Symmetry of `IntFOEquivTheory`. -/
theorem IntFOEquivTheory.symm {Γ Δ : Set directedLineLang.IntSentence}
    (h : IntFOEquivTheory Γ Δ) : IntFOEquivTheory Δ Γ := ⟨h.2, h.1⟩

/-- Transitivity of `IntFOEquivTheory`. -/
theorem IntFOEquivTheory.trans {Γ Δ Ε : Set directedLineLang.IntSentence}
    (h₁ : IntFOEquivTheory Γ Δ) (h₂ : IntFOEquivTheory Δ Ε) : IntFOEquivTheory Γ Ε :=
  ⟨fun φ hφ ↦ (h₁.1 φ hφ).of_forall_provable h₂.1,
    fun ψ hψ ↦ (h₂.2 ψ hψ).of_forall_provable h₁.2⟩

/-- Two closed theories are intuitionistically equivalent iff they derive the same sentences. -/
theorem intFOEquivTheory_iff_forall_provable {Γ Δ : Set directedLineLang.IntSentence} :
    IntFOEquivTheory Γ Δ ↔ ∀ χ : directedLineLang.IntSentence,
      IntBoundedFormula.Provable Γ χ ↔ IntBoundedFormula.Provable Δ χ :=
  ⟨fun ⟨hΓΔ, hΔΓ⟩ _ ↦ ⟨fun h ↦ h.of_forall_provable hΓΔ, fun h ↦ h.of_forall_provable hΔΓ⟩,
    fun h ↦ ⟨fun φ hφ ↦ (h φ).mp (.hyp hφ), fun ψ hψ ↦ (h ψ).mpr (.hyp hψ)⟩⟩

private lemma freeVarFinset_empty (φ : directedLineLang.IntSentence) : φ.freeVarFinset = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x _ ↦ x.elim

private lemma provable_all₂ {Ax : Set directedLineLang.IntSentence}
    {φ : directedLineLang.IntBoundedFormula Empty 2}
    (h : IntBoundedFormula.Provable Ax φ) : IntBoundedFormula.Provable Ax φ.all.all :=
  (IntBoundedFormula.provable_alls_iff φ).mpr h

private lemma provable_all₃ {Ax : Set directedLineLang.IntSentence}
    {φ : directedLineLang.IntBoundedFormula Empty 3}
    (h : IntBoundedFormula.Provable Ax φ) : IntBoundedFormula.Provable Ax φ.all.all.all :=
  (IntBoundedFormula.provable_alls_iff φ).mpr h

private lemma provable_of_heyting {k : ℕ} {Ax : Set directedLineLang.IntSentence} {n : ℕ}
    (v : Fin k → directedLineLang.IntBoundedFormula Empty n) (θ : IntFormula (Fin k))
    (h : ∀ (H : Type) [HeytingAlgebra H] (w : Fin k → H), θ.eval w = ⊤) :
    IntBoundedFormula.Provable Ax (θ.toFirstOrder v) :=
  IntFormula.provable_toFirstOrder v
    (IntProvable.iff_forall_eval_eq_top.mpr fun H _ w _ ↦ h H w)

private lemma term_subst_relabel {β γ δ : Type*} (t : directedLineLang.Term β)
    (f : β → γ) (g : γ → directedLineLang.Term δ) :
    (t.relabel f).subst g = t.subst (g ∘ f) := by
  induction t with | var _ => rfl | func _ _ ih => simp [Term.relabel, Term.subst, ih]

private lemma term_subst_var {β : Type*} (t : directedLineLang.Term β) : t.subst Term.var = t := by
  induction t with | var _ => rfl | func _ _ ih => simp [Term.subst, ih]

private lemma term_liftAt_one_eq_substBound {n : ℕ} (m : ℕ)
    (t : directedLineLang.Term (Empty ⊕ Fin n)) :
    t.liftAt 1 m = t.substBound (fun i : Fin n ↦
      Term.var (.inr (if ↑i < m then Fin.castAdd 1 i else Fin.addNat i 1))) := by
  induction t with
  | var x => cases x with | inl a => exact a.elim | inr _ => rfl
  | func _ _ ih =>
    simp only [Term.liftAt, Term.substBound, Term.relabel, Term.subst]
    congr 1; funext i; exact ih i

private lemma snoc_liftAt_sub {n m : ℕ} (hm : m ≤ n) :
    Fin.snoc (fun i : Fin n ↦ (Term.var (.inr
      (if ↑i < m then Fin.castAdd 1 i else Fin.addNat i 1)) :
        directedLineLang.Term (Empty ⊕ Fin (n + 1))).relabel (Sum.map id Fin.castSucc))
      (Term.var (.inr (Fin.last (n + 1)))) = fun i : Fin (n + 1) ↦
        Term.var (.inr (if ↑i < m then Fin.castAdd 1 i else Fin.addNat i 1)) := by
  funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hnot : ¬ (Fin.last n : Fin (n + 1)).val < m := by simp; omega
    simp only [Fin.snoc_last, ite_eq_right_iff.mpr (False.elim ∘ hnot)]
    exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (by simp))
  · simp only [Fin.snoc_castSucc, Fin.val_castSucc]; split_ifs <;> simp [Term.relabel, Fin.ext_iff]

private lemma liftAt_one_eq_substBound :
    ∀ {n : ℕ} (m : ℕ) (_hm : m ≤ n) (φ : directedLineLang.IntBoundedFormula Empty n),
      φ.liftAt 1 m = φ.substBound (fun i : Fin n ↦
        Term.var (.inr (if ↑i < m then Fin.castAdd 1 i else Fin.addNat i 1)))
  | _, _, _, .falsum => rfl
  | _, m, _, .rel _ ts => by
    simp only [IntBoundedFormula.liftAt_rel, IntBoundedFormula.substBound_rel]
    congr 1; funext j; exact term_liftAt_one_eq_substBound m (ts j)
  | _, m, hm, .and φ₁ φ₂ => by
    simp [liftAt_one_eq_substBound m hm φ₁, liftAt_one_eq_substBound m hm φ₂]
  | _, m, hm, .or φ₁ φ₂ => by
    simp [liftAt_one_eq_substBound m hm φ₁, liftAt_one_eq_substBound m hm φ₂]
  | _, m, hm, .imp φ₁ φ₂ => by
    simp [liftAt_one_eq_substBound m hm φ₁, liftAt_one_eq_substBound m hm φ₂]
  | n, m, hm, .all φ => by
    rw [IntBoundedFormula.liftAt_one_all, IntBoundedFormula.substBound_all,
      liftAt_one_eq_substBound m (hm.trans (Nat.le_succ n)) φ, snoc_liftAt_sub hm]
  | n, m, hm, .ex φ => by
    rw [IntBoundedFormula.liftAt_one_ex, IntBoundedFormula.substBound_ex,
      liftAt_one_eq_substBound m (hm.trans (Nat.le_succ n)) φ, snoc_liftAt_sub hm]

private lemma liftSentence_eq_substBound (k : ℕ) (σ : directedLineLang.IntSentence) :
    IntBoundedFormula.liftSentence k σ =
      σ.substBound (Fin.elim0 : Fin 0 → directedLineLang.Term (Empty ⊕ Fin k)) := by
  induction k with
  | zero =>
    rw [IntBoundedFormula.liftSentence_zero,
      show (Fin.elim0 : Fin 0 → directedLineLang.Term (Empty ⊕ Fin 0)) =
        fun i ↦ Term.var (.inr i) from funext fun i ↦ i.elim0,
      IntBoundedFormula.substBound_id]
  | succ k ih =>
    rw [IntBoundedFormula.liftSentence_succ, ih,
      liftAt_one_eq_substBound k le_rfl, IntBoundedFormula.substBound_substBound]
    congr 1; funext i; exact i.elim0

private lemma provable_substBound_of_alls {Ax : Set directedLineLang.IntSentence} {k : ℕ} :
    ∀ {m : ℕ} {φ : directedLineLang.IntBoundedFormula Empty m},
      IntBoundedFormula.Provable Ax φ.alls →
      ∀ (ts : Fin m → directedLineLang.Term (Empty ⊕ Fin k)),
        IntBoundedFormula.Provable Ax (φ.substBound ts)
  | 0, φ, h, ts => by
    rw [IntBoundedFormula.alls_zero] at h
    rw [show ts = Fin.elim0 from funext fun i ↦ i.elim0, ← liftSentence_eq_substBound k φ]
    exact IntBoundedFormula.Provable.liftSentence_of_provable h k
  | m + 1, φ, h, ts => by
    rw [IntBoundedFormula.alls_succ] at h
    have ih := provable_substBound_of_alls (m := m) (φ := φ.all) h (fun i ↦ ts i.castSucc)
    have hinst := IntBoundedFormula.Provable.mp (.allInst _ (ts (Fin.last m))) ih
    rw [IntBoundedFormula.substLast_eq_substBound, IntBoundedFormula.substBound_substBound] at hinst
    convert hinst using 2; funext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i
    simp only [Fin.snoc_castSucc, Term.substBound, term_subst_relabel]
    have hid : substBoundVar (Fin.snoc (fun r : Fin k ↦ Term.var (.inr r))
        (ts (Fin.last m))) ∘ Sum.map id Fin.castSucc = Term.var := by
      ext x; cases x with | inl a => exact a.elim | inr r => simp [substBoundVar]
    rw [hid, term_subst_var]

private lemma substBound_revTerm {m n : ℕ}
    (ts : Fin m → directedLineLang.Term (Empty ⊕ Fin n))
    (t : directedLineLang.Term (Empty ⊕ Fin m)) :
    (revTerm t).substBound ts = revTerm (t.substBound ts) := by
  simp only [revTerm_def, Term.substBound_func]; congr 1; funext i; fin_cases i; rfl

private lemma substBound_undirFormula {m n : ℕ}
    (ts : Fin m → directedLineLang.Term (Empty ⊕ Fin n))
    (t u : directedLineLang.Term (Empty ⊕ Fin m)) :
    (undirFormula t u).substBound ts = undirFormula (t.substBound ts) (u.substBound ts) := by
  simp only [undirFormula_def, IntBoundedFormula.substBound_rel]
  congr 1; funext i; fin_cases i <;> rfl

private lemma instI5 {Ax : Set directedLineLang.IntSentence} {k : ℕ}
    (h : IntBoundedFormula.Provable Ax sentenceI5)
    (l : directedLineLang.Term (Empty ⊕ Fin k)) :
    IntBoundedFormula.Provable Ax (undirFormula l l).neg := by
  rw [sentenceI5_def] at h
  simpa [IntBoundedFormula.neg_def, substBound_undirFormula] using
    provable_substBound_of_alls h ![l]

private lemma instI6 {Ax : Set directedLineLang.IntSentence} {k : ℕ}
    (h : IntBoundedFormula.Provable Ax sentenceI6)
    (l m n : directedLineLang.Term (Empty ⊕ Fin k)) :
    IntBoundedFormula.Provable Ax
      ((undirFormula l m).imp ((undirFormula l n).or (undirFormula m n))) := by
  rw [sentenceI6_def] at h
  simpa [substBound_undirFormula] using provable_substBound_of_alls h ![l, m, n]

private lemma instI8 {Ax : Set directedLineLang.IntSentence} {k : ℕ}
    (h : IntBoundedFormula.Provable Ax sentenceI8)
    (l m : directedLineLang.Term (Empty ⊕ Fin k)) :
    IntBoundedFormula.Provable Ax ((undirFormula l m).or (undirFormula l (revTerm m))) := by
  rw [sentenceI8_def] at h
  simpa [substBound_undirFormula, substBound_revTerm] using provable_substBound_of_alls h ![l, m]

private lemma instSym {Ax : Set directedLineLang.IntSentence} {k : ℕ}
    (h : IntBoundedFormula.Provable Ax sentenceSym)
    (l m : directedLineLang.Term (Empty ⊕ Fin k)) :
    IntBoundedFormula.Provable Ax
      ((undirFormula l (revTerm m)).imp (undirFormula m (revTerm l))) := by
  rw [sentenceSym_def] at h
  simpa [substBound_undirFormula, substBound_revTerm] using provable_substBound_of_alls h ![l, m]

private lemma instW2 {Ax : Set directedLineLang.IntSentence} {k : ℕ}
    (h : IntBoundedFormula.Provable Ax sentenceW2)
    (l m n : directedLineLang.Term (Empty ⊕ Fin k)) :
    IntBoundedFormula.Provable Ax
      (((undirFormula l m).and (undirFormula l (revTerm m))).imp
        ((undirFormula l n).or (undirFormula m (revTerm n)))) := by
  rw [sentenceW2_def] at h
  simpa [substBound_undirFormula, substBound_revTerm] using
    provable_substBound_of_alls h ![l, m, n]

private lemma provable_disj_neg_elim {Ax : Set directedLineLang.IntSentence} {k : ℕ}
    {φ ψ χ : directedLineLang.IntBoundedFormula Empty k}
    (himp : IntBoundedFormula.Provable Ax (φ.imp (ψ.or χ)))
    (hneg : IntBoundedFormula.Provable Ax ψ.neg) :
    IntBoundedFormula.Provable Ax (φ.imp χ) :=
  .mp (.mp (provable_of_heyting ![φ, ψ, χ]
    (((IntFormula.var 0).imp ((IntFormula.var 1).or (IntFormula.var 2))).imp
      ((IntFormula.var 1).neg.imp ((IntFormula.var 0).imp (IntFormula.var 2))))
    fun _ _ _ ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_or, IntFormula.eval_neg,
        IntFormula.eval_var, himp_eq_top_iff, le_himp_iff]
      rw [inf_right_comm]
      exact (inf_le_inf_right _ himp_inf_le).trans
        (by rw [inf_sup_right, inf_compl_self, bot_sup_eq]; exact inf_le_left)) himp) hneg

private lemma provable_imp_or_right_trans {Ax : Set directedLineLang.IntSentence} {k : ℕ}
    {φ ψ χ δ : directedLineLang.IntBoundedFormula Empty k}
    (h₁ : IntBoundedFormula.Provable Ax (φ.imp (ψ.or χ)))
    (h₂ : IntBoundedFormula.Provable Ax (χ.imp δ)) :
    IntBoundedFormula.Provable Ax (φ.imp (ψ.or δ)) :=
  .mp (.mp (provable_of_heyting ![φ, ψ, χ, δ]
    (((IntFormula.var 0).imp ((IntFormula.var 1).or (IntFormula.var 2))).imp
      (((IntFormula.var 2).imp (IntFormula.var 3)).imp
        ((IntFormula.var 0).imp ((IntFormula.var 1).or (IntFormula.var 3)))))
    fun _ _ _ ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_or, IntFormula.eval_var,
        himp_eq_top_iff, le_himp_iff]
      rw [inf_right_comm]
      exact (inf_le_inf_right _ himp_inf_le).trans
        (by rw [inf_sup_right]; exact sup_le_sup inf_le_left inf_himp_le)) h₁) h₂

private lemma provable_or_comm_imp {Ax : Set directedLineLang.IntSentence} {k : ℕ}
    (φ ψ : directedLineLang.IntBoundedFormula Empty k) :
    IntBoundedFormula.Provable Ax ((φ.or ψ).imp (ψ.or φ)) :=
  IntBoundedFormula.Provable.or_imp_iff.mpr ⟨.propD2 _ _, .propD1 _ _⟩

private lemma provable_imp_or_and_right {Ax : Set directedLineLang.IntSentence} {k : ℕ}
    {φ ψ χ δ : directedLineLang.IntBoundedFormula Empty k}
    (h₁ : IntBoundedFormula.Provable Ax (φ.imp (ψ.or χ)))
    (h₂ : IntBoundedFormula.Provable Ax (φ.imp (ψ.or δ))) :
    IntBoundedFormula.Provable Ax (φ.imp (ψ.or (χ.and δ))) :=
  .mp (.mp (provable_of_heyting ![φ, ψ, χ, δ]
    (((IntFormula.var 0).imp ((IntFormula.var 1).or (IntFormula.var 2))).imp
      (((IntFormula.var 0).imp ((IntFormula.var 1).or (IntFormula.var 3))).imp
        ((IntFormula.var 0).imp ((IntFormula.var 1).or
          ((IntFormula.var 2).and (IntFormula.var 3))))))
    fun _ _ _ ↦ by
      simp only [IntFormula.eval_imp, IntFormula.eval_or, IntFormula.eval_and,
        IntFormula.eval_var, himp_eq_top_iff, le_himp_iff]
      rw [sup_inf_left]
      exact le_inf ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)
        ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)) h₁) h₂

private lemma provable_undir_symm {Ax : Set directedLineLang.IntSentence} {k : ℕ}
    (hI5 : IntBoundedFormula.Provable Ax sentenceI5)
    (hI6 : IntBoundedFormula.Provable Ax sentenceI6)
    (l m : directedLineLang.Term (Empty ⊕ Fin k)) :
    IntBoundedFormula.Provable Ax ((undirFormula l m).imp (undirFormula m l)) :=
  provable_disj_neg_elim (instI6 hI6 l m l) (instI5 hI5 l)

/-- Intuitionistic provability of `sentenceConv ↔ sentenceI7` from the empty theory. -/
theorem provable_sentenceConv_biimp_sentenceI7 :
    IntBoundedFormula.Provable ∅ (sentenceConv.biimp sentenceI7) := by
  rw [sentenceConv_eq_sentenceI7]
  exact IntBoundedFormula.Provable.and_intro
    (IntBoundedFormula.Provable.imp_refl _) (IntBoundedFormula.Provable.imp_refl _)

private lemma provable_wi_of_i7 {Ax : Set directedLineLang.IntSentence}
    (hI7 : IntBoundedFormula.Provable Ax sentenceI7) :
    IntBoundedFormula.Provable Ax sentenceW1 ∧ IntBoundedFormula.Provable Ax sentenceW2 ∧
      IntBoundedFormula.Provable Ax sentenceW3 ∧ IntBoundedFormula.Provable Ax sentenceW4 := by
  let l : directedLineLang.Term (Empty ⊕ Fin 3) := Term.var (.inr 0)
  let m : directedLineLang.Term (Empty ⊕ Fin 3) := Term.var (.inr 1)
  let n : directedLineLang.Term (Empty ⊕ Fin 3) := Term.var (.inr 2)
  let p := (undirFormula l m).and (undirFormula l (revTerm m))
  let v : Fin 5 → directedLineLang.IntBoundedFormula Empty 3 :=
    ![p, undirFormula l n, undirFormula l (revTerm n),
      undirFormula m n, undirFormula m (revTerm n)]
  have h7 : IntBoundedFormula.Provable Ax (p.imp (((undirFormula l n).and
      (undirFormula l (revTerm n))).or ((undirFormula m n).and (undirFormula m (revTerm n))))) := by
    rw [sentenceI7_def] at hI7
    simpa [substBound_undirFormula, substBound_revTerm] using
      provable_substBound_of_alls hI7 ![l, m, n]
  have mk : ∀ x y : IntFormula (Fin 5),
      (∀ (H : Type) [HeytingAlgebra H] (w : Fin 5 → H),
        (w 1 ⊓ w 2) ⊔ (w 3 ⊓ w 4) ≤ x.eval w ⊔ y.eval w) →
      IntBoundedFormula.Provable Ax (p.imp ((x.toFirstOrder v).or (y.toFirstOrder v))) :=
    fun x y hsub ↦ .mp (provable_of_heyting v
      (((IntFormula.var 0).imp (((IntFormula.var 1).and (IntFormula.var 2)).or
        ((IntFormula.var 3).and (IntFormula.var 4)))).imp
        ((IntFormula.var 0).imp (x.or y)))
      fun H _ w ↦ by
        simp only [IntFormula.eval_imp, IntFormula.eval_or, IntFormula.eval_and,
          IntFormula.eval_var, himp_eq_top_iff, le_himp_iff]
        exact himp_inf_le.trans (hsub H w)) h7
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sentenceW1_def]
    exact provable_all₃ (mk (.var 1) (.var 3) fun _ _ _ ↦ sup_le_sup inf_le_left inf_le_left)
  · rw [sentenceW2_def]
    exact provable_all₃ (mk (.var 1) (.var 4) fun _ _ _ ↦ sup_le_sup inf_le_left inf_le_right)
  · rw [sentenceW3_def]
    exact provable_all₃ (mk (.var 2) (.var 3) fun _ _ _ ↦ sup_le_sup inf_le_right inf_le_left)
  · rw [sentenceW4_def]
    exact provable_all₃ (mk (.var 2) (.var 4) fun _ _ _ ↦ sup_le_sup inf_le_right inf_le_right)

private lemma provable_i7_of_w {Ax : Set directedLineLang.IntSentence}
    (hW1 : IntBoundedFormula.Provable Ax sentenceW1)
    (hW2 : IntBoundedFormula.Provable Ax sentenceW2)
    (hW3 : IntBoundedFormula.Provable Ax sentenceW3)
    (hW4 : IntBoundedFormula.Provable Ax sentenceW4) :
    IntBoundedFormula.Provable Ax sentenceI7 := by
  rw [sentenceI7_def]; refine provable_all₃ ?_
  let l : directedLineLang.Term (Empty ⊕ Fin 3) := Term.var (.inr 0)
  let m : directedLineLang.Term (Empty ⊕ Fin 3) := Term.var (.inr 1)
  let n : directedLineLang.Term (Empty ⊕ Fin 3) := Term.var (.inr 2)
  have hw1 : IntBoundedFormula.Provable Ax
      (((undirFormula l m).and (undirFormula l (revTerm m))).imp
        ((undirFormula l n).or (undirFormula m n))) := by
    rw [sentenceW1_def] at hW1
    simpa [substBound_undirFormula, substBound_revTerm] using
      provable_substBound_of_alls hW1 ![l, m, n]
  have hw3 : IntBoundedFormula.Provable Ax
      (((undirFormula l m).and (undirFormula l (revTerm m))).imp
        ((undirFormula l (revTerm n)).or (undirFormula m n))) := by
    rw [sentenceW3_def] at hW3
    simpa [substBound_undirFormula, substBound_revTerm] using
      provable_substBound_of_alls hW3 ![l, m, n]
  have hw4 : IntBoundedFormula.Provable Ax
      (((undirFormula l m).and (undirFormula l (revTerm m))).imp
        ((undirFormula l (revTerm n)).or (undirFormula m (revTerm n)))) := by
    rw [sentenceW4_def] at hW4
    simpa [substBound_undirFormula, substBound_revTerm] using
      provable_substBound_of_alls hW4 ![l, m, n]
  have h12 := IntBoundedFormula.Provable.imp_trans
    (provable_imp_or_and_right hw1 (instW2 hW2 l m n)) (provable_or_comm_imp _ _)
  have h34 := IntBoundedFormula.Provable.imp_trans
    (provable_imp_or_and_right hw3 hw4) (provable_or_comm_imp _ _)
  exact IntBoundedFormula.Provable.imp_trans (provable_imp_or_and_right h12 h34)
    (provable_or_comm_imp _ _)

/-- Syntactic intuitionistic equivalence in the empty theory between `sentenceI7` and
`(sentenceW1 ∧ sentenceW2) ∧ (sentenceW3 ∧ sentenceW4)`. -/
theorem provable_sentenceI7_biimp_conj_w :
    IntBoundedFormula.Provable ∅
      (sentenceI7.biimp ((sentenceW1.and sentenceW2).and (sentenceW3.and sentenceW4))) := by
  refine IntBoundedFormula.Provable.and_intro ?_ ?_
  · refine (IntBoundedFormula.provable_imp_iff_provable_insert (freeVarFinset_empty _) _).mpr ?_
    rcases provable_wi_of_i7 (.hyp (Set.mem_insert _ _)) with ⟨h1, h2, h3, h4⟩
    exact IntBoundedFormula.Provable.and_intro (IntBoundedFormula.Provable.and_intro h1 h2)
      (IntBoundedFormula.Provable.and_intro h3 h4)
  · refine (IntBoundedFormula.provable_imp_iff_provable_insert (freeVarFinset_empty _) _).mpr ?_
    have hax : IntBoundedFormula.Provable
        (insert ((sentenceW1.and sentenceW2).and (sentenceW3.and sentenceW4)) ∅)
        ((sentenceW1.and sentenceW2).and (sentenceW3.and sentenceW4)) := .hyp (Set.mem_insert _ _)
    exact provable_i7_of_w
      (IntBoundedFormula.Provable.and_elim_left (IntBoundedFormula.Provable.and_elim_left hax))
      (IntBoundedFormula.Provable.and_elim_right (IntBoundedFormula.Provable.and_elim_left hax))
      (IntBoundedFormula.Provable.and_elim_left (IntBoundedFormula.Provable.and_elim_right hax))
      (IntBoundedFormula.Provable.and_elim_right (IntBoundedFormula.Provable.and_elim_right hax))

/-- Syntactic intuitionistic derivation of `sentenceW1` from `sentenceI6` alone. -/
theorem provable_w1_of_i6 : IntBoundedFormula.Provable {sentenceI6} sentenceW1 := by
  rw [sentenceW1_def]
  exact provable_all₃ (IntBoundedFormula.Provable.imp_trans (.propC1 _ _)
    (instI6 (.hyp (Set.mem_singleton _)) (Term.var (.inr 0)) (Term.var (.inr 1))
      (Term.var (.inr 2))))

/-- Syntactic intuitionistic derivation of `sentenceW4` from `sentenceI6` alone. -/
theorem provable_w4_of_i6 : IntBoundedFormula.Provable {sentenceI6} sentenceW4 := by
  rw [sentenceW4_def]
  exact provable_all₃ (IntBoundedFormula.Provable.imp_trans (.propC1 _ _)
    (instI6 (.hyp (Set.mem_singleton _)) (Term.var (.inr 0)) (Term.var (.inr 1))
      (revTerm (Term.var (.inr 2)))))

/-- Syntactic intuitionistic derivation of `sentenceW2` from
`{sentenceI5, sentenceI6, sentenceSym}` (Lemma 1). -/
theorem provable_lemma1 :
    IntBoundedFormula.Provable {sentenceI5, sentenceI6, sentenceSym} sentenceW2 := by
  rw [sentenceW2_def]; refine provable_all₃ (IntBoundedFormula.Provable.imp_trans (.propC2 _ _) ?_)
  let l : directedLineLang.Term (Empty ⊕ Fin 3) := Term.var (.inr 0)
  let m : directedLineLang.Term (Empty ⊕ Fin 3) := Term.var (.inr 1)
  let n : directedLineLang.Term (Empty ⊕ Fin 3) := Term.var (.inr 2)
  exact provable_imp_or_right_trans (instI6 (.hyp (by simp)) l (revTerm m) n)
    (IntBoundedFormula.Provable.imp_trans
      (provable_undir_symm (.hyp (by simp)) (.hyp (by simp)) (revTerm m) n)
      (instSym (.hyp (by simp)) n m))

/-- Syntactic intuitionistic derivation of `sentenceW3` from
`{sentenceI5, sentenceI6, sentenceSym}` (Lemma 2). -/
theorem provable_lemma2 :
    IntBoundedFormula.Provable {sentenceI5, sentenceI6, sentenceSym} sentenceW3 := by
  rw [sentenceW3_def]; refine provable_all₃ (IntBoundedFormula.Provable.imp_trans (.propC2 _ _) ?_)
  let l : directedLineLang.Term (Empty ⊕ Fin 3) := Term.var (.inr 0)
  let m : directedLineLang.Term (Empty ⊕ Fin 3) := Term.var (.inr 1)
  let n : directedLineLang.Term (Empty ⊕ Fin 3) := Term.var (.inr 2)
  have hI5 : IntBoundedFormula.Provable {sentenceI5, sentenceI6, sentenceSym} sentenceI5 :=
    .hyp (by simp)
  have hI6 : IntBoundedFormula.Provable {sentenceI5, sentenceI6, sentenceSym} sentenceI6 :=
    .hyp (by simp)
  have hSym : IntBoundedFormula.Provable {sentenceI5, sentenceI6, sentenceSym} sentenceSym :=
    .hyp (by simp)
  have h1 := IntBoundedFormula.Provable.imp_trans (instSym hSym l m) (instI6 hI6 m (revTerm l) n)
  have h2 := IntBoundedFormula.Provable.imp_trans
    (provable_undir_symm hI5 hI6 (revTerm l) n) (instSym hSym n l)
  exact IntBoundedFormula.Provable.imp_trans (provable_imp_or_right_trans h1 h2)
    (provable_or_comm_imp _ _)

/-- Syntactic intuitionistic derivation of `sentenceI7` from
`{sentenceI5, sentenceI6, sentenceSym}` (Theorem 1). -/
theorem provable_theorem1 :
    IntBoundedFormula.Provable {sentenceI5, sentenceI6, sentenceSym} sentenceI7 :=
  provable_i7_of_w (provable_w1_of_i6.mono (by intro _ h; simp [Set.mem_singleton_iff.mp h]))
    provable_lemma1 provable_lemma2
    (provable_w4_of_i6.mono (by intro _ h; simp [Set.mem_singleton_iff.mp h]))

/-- Syntactic intuitionistic derivation of `sentenceSym` from
`{sentenceI5, sentenceI6, sentenceI8, sentenceW2}` (Lemma 3). -/
theorem provable_lemma3 :
    IntBoundedFormula.Provable {sentenceI5, sentenceI6, sentenceI8, sentenceW2} sentenceSym := by
  rw [sentenceSym_def]; refine provable_all₂ ?_
  let l : directedLineLang.Term (Empty ⊕ Fin 2) := Term.var (.inr 0)
  let m : directedLineLang.Term (Empty ⊕ Fin 2) := Term.var (.inr 1)
  have hI5 : IntBoundedFormula.Provable {sentenceI5, sentenceI6, sentenceI8, sentenceW2}
      sentenceI5 := .hyp (by simp)
  have hI6 : IntBoundedFormula.Provable {sentenceI5, sentenceI6, sentenceI8, sentenceW2}
      sentenceI6 := .hyp (by simp)
  have hI8 : IntBoundedFormula.Provable {sentenceI5, sentenceI6, sentenceI8, sentenceW2}
      sentenceI8 := .hyp (by simp)
  have hW2 : IntBoundedFormula.Provable {sentenceI5, sentenceI6, sentenceI8, sentenceW2}
      sentenceW2 := .hyp (by simp)
  have hAC_D := provable_disj_neg_elim (instW2 hW2 l m l) (instI5 hI5 l)
  have hB_CD := IntBoundedFormula.Provable.imp_trans (provable_undir_symm hI5 hI6 m l)
    (IntBoundedFormula.Provable.and_imp_iff.mp hAC_D)
  exact IntBoundedFormula.Provable.or_elim hB_CD (.propI1 _ _) (instI8 hI8 m l)

/-- Syntactic intuitionistic derivation of `sentenceSym` from `vonPlatoSentenceSet` (Theorem 2). -/
theorem provable_theorem2 : IntBoundedFormula.Provable vonPlatoSentenceSet sentenceSym := by
  refine provable_lemma3.of_forall_provable ?_
  rintro ψ (rfl | rfl | rfl | rfl)
  · exact .hyp (by simp)
  · exact .hyp (by simp)
  · exact .hyp (by simp)
  · exact (provable_wi_of_i7 (.hyp (by simp : sentenceI7 ∈ vonPlatoSentenceSet))).2.1

/-- Syntactic intuitionistic equivalence between `simplifiedSentenceSet` and
`vonPlatoSentenceSet` (Theorem 3, theory equivalence). -/
theorem equivTheory_simplified_vonPlato :
    IntFOEquivTheory simplifiedSentenceSet vonPlatoSentenceSet := by
  refine ⟨?_, ?_⟩
  · rintro φ hφ
    rcases mem_simplifiedSentenceSet_iff.mp hφ with rfl | rfl | rfl | rfl
    · exact .hyp (by simp)
    · exact .hyp (by simp)
    · exact .hyp (by simp)
    · exact provable_theorem2
  · rintro ψ hψ
    rcases mem_vonPlatoSentenceSet_iff.mp hψ with rfl | rfl | rfl | rfl
    · exact .hyp (by simp)
    · exact .hyp (by simp)
    · exact provable_theorem1.mono (by rintro χ (rfl | rfl | rfl) <;> simp)
    · exact .hyp (by simp)

/-- Syntactic intuitionistic provability of `sentenceI7 ↔ sentenceSym` over
`{sentenceI5, sentenceI6, sentenceI8}` (Theorem 3, biconditional). -/
theorem provable_theorem3_biimp :
    IntBoundedFormula.Provable {sentenceI5, sentenceI6, sentenceI8}
      (sentenceI7.biimp sentenceSym) := by
  refine IntBoundedFormula.Provable.and_intro ?_ ?_
  · refine (IntBoundedFormula.provable_imp_iff_provable_insert (freeVarFinset_empty _) _).mpr ?_
    exact provable_theorem2.mono fun ψ hψ ↦ by
      rcases mem_vonPlatoSentenceSet_iff.mp hψ with rfl | rfl | rfl | rfl <;> simp
  · refine (IntBoundedFormula.provable_imp_iff_provable_insert (freeVarFinset_empty _) _).mpr ?_
    exact provable_theorem1.mono fun ψ hψ ↦ by rcases hψ with rfl | rfl | rfl <;> simp

end SyntacticDerivations

end Papers.arxiv_2301_11206
