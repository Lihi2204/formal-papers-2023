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

public import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding
public import PaperLib.ModelTheory.Arithmetic.AxiomCoding
public import PaperLib.ModelTheory.Arithmetic.FirstOrderProof
public import PaperLib.ModelTheory.Arithmetic.Provability
public import PaperLib.ModelTheory.Arithmetic.SyntaxCoding
public import PaperLib.ModelTheory.Arithmetic.SyntaxDecoding

import PaperLib.Computability.Primrec.Arithmetic

/-!
# Hilbert Proof Arithmetization, Diagonal Formulas, and Strong Representability

This module develops the arithmetic syntax and proof-representation machinery in
`FirstOrder.Language.arithmetic`:

1. Explicit primitive-recursive Gödel numbering `hilbertProofCode T x y` for Hilbert-style
   derivations in a first-order theory `T : Language.arithmetic.Theory`, with exact correspondence
   with `T.HilbertProves s`, upper-bound monotonicity `y ≤ x`, and functionality of proof codes.
2. Parametric fixed-point templates `diagExtTemplate φDiag extRel` and diagonal sentences
   `diagExtSentence φDiag extRel s`, together with the elementary primitive-recursive code map
   `diagExtCodeMap θCode` computing `encodeSentence (diagExtSentence φDiag extRel s)` directly
   from `encodeSentence s`.
3. Discreteness of standard numerals below any standard numeral in arbitrary models of Robinson's
   base theory `paMinusTheory` without invoking induction.
4. Construction of concrete strongly representing proof predicates `strongProofFormula` and
   provably functional graph formulas for any extension of Peano arithmetic `peanoTheory`.

## Main declarations

- `Papers.arxiv_2308_10904.hilbertProofStep`, `Papers.arxiv_2308_10904.hilbertProofCode`:
  exact step-validity and derivation-code relations on `ℕ`.
- `Papers.arxiv_2308_10904.exists_hilbertProofCode_iff_hilbertProves`: exact equivalence
  between existence of a derivation code and `T.HilbertProves s`.
- `Papers.arxiv_2308_10904.computablePred_hilbertProofCode`: computability of `hilbertProofCode`
  for theories with computable axiom-code sets.
- `Papers.arxiv_2308_10904.diagExtTemplate`, `Papers.arxiv_2308_10904.diagExtSentence`,
  `Papers.arxiv_2308_10904.diagExtCodeMap`: explicit parametric diagonalization operator and its
  primitive-recursive code map.
- `Papers.arxiv_2308_10904.RepresentsFunction`,
  `Papers.arxiv_2308_10904.RepresentsProofPred`: first-order representability interfaces for
  total functions and proof predicates.
- `Papers.arxiv_2308_10904.strongProofFormula`,
  `Papers.arxiv_2308_10904.exists_representsProofPred_of_peano`,
  `Papers.arxiv_2308_10904.exists_representsFunction_of_peano`: explicit constructions of strong
  proof predicates and functional graph formulas over `peanoTheory`.

## Source correspondence

- `arXiv:2308.10904`, Section 2 (Gödel provability and fixed-point lemma) and Section 4
  (syntactic diagonal operator and arithmetical representation).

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

/-! ### 1. Hilbert Proof Code Arithmetization -/

/-- Single-step derivation validity `hilbertProofStep T c i k f` for entry `(k, f) = (Nat.beta c i)`
at index `i` of a Hilbert proof sequence encoded by `c` from theory `T`. -/
def hilbertProofStep (T : Language.arithmetic.Theory) (c i k f : ℕ) : Prop :=
  (k = 0 ∧ (∃ τ ∈ T, encodeSentence τ = f)) ∨
  IsLogicalAxiomCode k f ∨
  (∃ j₁ < i, ∃ j₂ < i,
    (Nat.beta c j₂).unpair.1 = k ∧
    Nat.beta c j₁ = Nat.pair k (impCode (Nat.beta c j₂).unpair.2 f)) ∨
  (∃ j < i,
    Nat.beta c j = Nat.pair (k + 1) (Nat.beta c j).unpair.2 ∧
    f = allCode (Nat.beta c j).unpair.2) ∨
  (∃ j < i,
    k = (Nat.beta c j).unpair.1 + 1 ∧
    f = shiftFormulaCode (Nat.beta c j).unpair.1 (Nat.beta c j).unpair.2)

/-- Definitional equation unfolding `hilbertProofStep`. -/
theorem hilbertProofStep_def (T : Language.arithmetic.Theory) (c i k f : ℕ) :
    hilbertProofStep T c i k f =
      ((k = 0 ∧ (∃ τ ∈ T, encodeSentence τ = f)) ∨
       IsLogicalAxiomCode k f ∨
       (∃ j₁ < i, ∃ j₂ < i,
         (Nat.beta c j₂).unpair.1 = k ∧
         Nat.beta c j₁ = Nat.pair k (impCode (Nat.beta c j₂).unpair.2 f)) ∨
       (∃ j < i,
         Nat.beta c j = Nat.pair (k + 1) (Nat.beta c j).unpair.2 ∧
         f = allCode (Nat.beta c j).unpair.2) ∨
       (∃ j < i,
         k = (Nat.beta c j).unpair.1 + 1 ∧
         f = shiftFormulaCode (Nat.beta c j).unpair.1 (Nat.beta c j).unpair.2)) := rfl

/-- Exact derivation-code relation `hilbertProofCode T x y` asserting that `x = Nat.pair L c`
encodes a Hilbert proof sequence of length `L + 1` from `T` whose final entry at index `L` is
`Nat.pair 0 y`. -/
def hilbertProofCode (T : Language.arithmetic.Theory) (x y : ℕ) : Prop :=
  Nat.beta x.unpair.2 x.unpair.1 = Nat.pair 0 y ∧
  ∀ i ≤ x.unpair.1,
    hilbertProofStep T x.unpair.2 i
      (Nat.beta x.unpair.2 i).unpair.1 (Nat.beta x.unpair.2 i).unpair.2

/-- Definitional equation unfolding `hilbertProofCode`. -/
theorem hilbertProofCode_def (T : Language.arithmetic.Theory) (x y : ℕ) :
    hilbertProofCode T x y =
      (Nat.beta x.unpair.2 x.unpair.1 = Nat.pair 0 y ∧
       ∀ i ≤ x.unpair.1,
         hilbertProofStep T x.unpair.2 i
           (Nat.beta x.unpair.2 i).unpair.1 (Nat.beta x.unpair.2 i).unpair.2) := rfl

private lemma nat_beta_le_left (c i : ℕ) : Nat.beta c i ≤ c := by
  have h1 := Nat.mod_le c.unpair.1 ((i + 1) * c.unpair.2 + 1)
  have h2 := Nat.unpair_left_le c
  exact h1.trans h2

/-- Every derivation code `x` dominates the sentence code `y` it proves: `y ≤ x`. -/
theorem hilbertProofCode_right_le {T : Language.arithmetic.Theory} {x y : ℕ}
    (h : hilbertProofCode T x y) : y ≤ x := by
  have hβ := h.1
  have hy : y ≤ Nat.pair 0 y := Nat.right_le_pair 0 y
  have hbc : Nat.beta x.unpair.2 x.unpair.1 ≤ x.unpair.2 := nat_beta_le_left _ _
  have hcx : x.unpair.2 ≤ x := Nat.unpair_right_le x
  exact hy.trans (hβ ▸ hbc.trans hcx)

/-- Each derivation code `x` proves at most one sentence code `y`. -/
theorem hilbertProofCode_injective_right {T : Language.arithmetic.Theory} {x y₁ y₂ : ℕ}
    (h₁ : hilbertProofCode T x y₁) (h₂ : hilbertProofCode T x y₂) : y₁ = y₂ := by
  have heq : Nat.pair 0 y₁ = Nat.pair 0 y₂ := h₁.1.symm.trans h₂.1
  exact (Nat.pair_eq_pair.mp heq).2

/-- Every valid derivation code `x` for `y` targets the Gödel code `encodeSentence s` of a
concrete sentence `s : Language.arithmetic.Sentence`. -/
theorem hilbertProofCode_isFormulaCode {T : Language.arithmetic.Theory} {x y : ℕ}
    (h : hilbertProofCode T x y) : ∃ s : Language.arithmetic.Sentence, encodeSentence s = y := by
  rcases h with ⟨hL, hsteps⟩
  set L := x.unpair.1
  set c := x.unpair.2
  have hall : ∀ i ≤ L,
      IsFormulaCode (Nat.beta c i).unpair.1 (Nat.beta c i).unpair.2 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      rcases hsteps i hi with ⟨hk0, τ, _, hfeq⟩ | ⟨φ, _, hfeq⟩ |
        ⟨j₁, hj₁, j₂, hj₂, _, hβ₁⟩ | ⟨j, hj, hβj, hfeq⟩ | ⟨j, hj, hkeq, hfeq⟩
      · rw [hk0, ← hfeq]
        exact ⟨τ, rfl⟩
      · exact ⟨φ, hfeq⟩
      · have ih1 := ih j₁ hj₁ (hj₁.le.trans hi)
        rw [hβ₁, Nat.unpair_pair] at ih1
        rcases ih1 with ⟨ψ, hψ⟩
        cases ψ with
        | falsum =>
          change Nat.pair 0 0 = Nat.pair 3 _ at hψ
          exact False.elim (by cases (Nat.pair_eq_pair.mp hψ).1)
        | equal _ _ =>
          change Nat.pair 1 _ = Nat.pair 3 _ at hψ
          exact False.elim (by cases (Nat.pair_eq_pair.mp hψ).1)
        | rel R _ =>
          rcases R with r | r; · exact r.elim
          cases r
          change Nat.pair 2 _ = Nat.pair 3 _ at hψ
          exact False.elim (by cases (Nat.pair_eq_pair.mp hψ).1)
        | all _ =>
          change Nat.pair 4 _ = Nat.pair 3 _ at hψ
          exact False.elim (by cases (Nat.pair_eq_pair.mp hψ).1)
        | imp ψ₁ ψ₂ =>
          rw [← impCode_encodeBoundedFormula, impCode_def, impCode_def] at hψ
          exact ⟨ψ₂, (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hψ).2).2⟩
      · have ihj := ih j hj (hj.le.trans hi)
        have hk1 : (Nat.beta c j).unpair.1 = (Nat.beta c i).unpair.1 + 1 := by
          have := congrArg (fun z : ℕ ↦ z.unpair.1) hβj
          simpa [Nat.unpair_pair] using this
        rw [hk1] at ihj
        rcases ihj with ⟨ψ, hψ⟩
        exact ⟨∀' ψ, by rw [hfeq, ← allCode_encodeBoundedFormula, hψ]⟩
      · have ihj := ih j hj (hj.le.trans hi)
        rcases ihj with ⟨ψ, hψ⟩
        rw [hkeq, hfeq, ← hψ, shiftFormulaCode_encodeBoundedFormula_weakenLast]
        exact ⟨weakenLast ψ, rfl⟩
  have hres := hall L le_rfl
  rw [hL, Nat.unpair_pair] at hres
  exact hres

/-- Every valid derivation code `x` for `encodeSentence s` witnesses `T.HilbertProves s`. -/
theorem hilbertProofCode_sound {T : Language.arithmetic.Theory} {x : ℕ}
    {s : Language.arithmetic.Sentence} (h : hilbertProofCode T x (encodeSentence s)) :
    HilbertProves T s := by
  rcases h with ⟨hL, hsteps⟩
  set L := x.unpair.1
  set c := x.unpair.2
  have hall : ∀ i ≤ L,
      HilbertProves T (decodePseudo (Nat.beta c i).unpair.2 (Nat.beta c i).unpair.1) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      rcases hsteps i hi with ⟨hk0, τ, hτ, hfeq⟩ | ⟨φ, hax, hfeq⟩ |
        ⟨j₁, hj₁, j₂, hj₂, hk₂, hβ₁⟩ | ⟨j, hj, hβj, hfeq⟩ | ⟨j, hj, hkeq, hfeq⟩
      · have heq : (Nat.beta c i).unpair.1 = 0 := hk0
        rw [heq, ← hfeq, encodeSentence_def, decodePseudo_encodeBoundedFormula]
        exact .ax hτ
      · rw [← hfeq, decodePseudo_encodeBoundedFormula]
        exact .logicAx hax
      · have ih1 := ih j₁ hj₁ (hj₁.le.trans hi)
        have ih2 := ih j₂ hj₂ (hj₂.le.trans hi)
        rw [hk₂] at ih2
        rw [hβ₁, Nat.unpair_pair, decodePseudo_impCode] at ih1
        exact ih1.mp ih2
      · have ihj := ih j hj (hj.le.trans hi)
        have hk1 : (Nat.beta c j).unpair.1 = (Nat.beta c i).unpair.1 + 1 := by
          have := congrArg (fun z : ℕ ↦ z.unpair.1) hβj
          simpa [Nat.unpair_pair] using this
        rw [hk1] at ihj
        rw [hfeq, decodePseudo_allCode]
        exact ihj.gen
      · have ihj := ih j hj (hj.le.trans hi)
        rw [hkeq, hfeq, decodePseudo_shiftFormulaCode_weakenLast]
        exact ihj.weaken
  have hres := hall L le_rfl
  rw [hL, Nat.unpair_pair, encodeSentence_def, decodePseudo_encodeBoundedFormula] at hres
  exact hres

/-- Every sentence provable from `T` has a concrete derivation code `x : ℕ`. -/
theorem exists_hilbertProofCode_of_hilbertProves {T : Language.arithmetic.Theory}
    {s : Language.arithmetic.Sentence} (hp : HilbertProves T s) :
    ∃ x : ℕ, hilbertProofCode T x (encodeSentence s) := by
  obtain ⟨seq, hseq, hmem⟩ := hilbertProves_iff_exists_proofSeq.mp hp
  obtain ⟨L, hLlt, hLget⟩ := List.getElem_of_mem hmem
  let vals : List ℕ := seq.map fun e ↦ Nat.pair e.1 (encodeBoundedFormula e.2)
  let c : ℕ := Nat.unbeta vals
  refine ⟨Nat.pair L c, ?_⟩
  have hβ : ∀ i (hi : i < seq.length),
      Nat.beta c i = Nat.pair seq[i].1 (encodeBoundedFormula seq[i].2) := fun i hi ↦ by
    have h1 := Nat.beta_unbeta_coe vals ⟨i, by simp [vals, hi]⟩
    simpa [c, vals] using h1
  simp only [hilbertProofCode_def, Nat.unpair_pair]
  refine ⟨by rw [hβ L hLlt, hLget]; rfl, fun i hi ↦ ?_⟩
  have hlt : i < seq.length := lt_of_le_of_lt hi hLlt
  have hβi : Nat.beta c i = Nat.pair seq[i].1 (encodeBoundedFormula seq[i].2) := hβ i hlt
  have h1eq : (Nat.beta c i).unpair.1 = seq[i].1 := by rw [hβi, Nat.unpair_pair]
  have h2eq : (Nat.beta c i).unpair.2 = encodeBoundedFormula seq[i].2 := by
    rw [hβi, Nat.unpair_pair]
  rcases hseq i hlt with ⟨τ, hτ, heq⟩ | hlog |
    ⟨j₁, j₂, k, α, β, h1, h2, h3⟩ | ⟨j, k, α, h1, h2⟩ | ⟨j, k, α, h1, h2⟩
  · have h1' : seq[i].1 = 0 := by rw [heq]
    have h2' : encodeBoundedFormula seq[i].2 = encodeSentence τ := by rw [heq]; rfl
    exact Or.inl ⟨h1eq.trans h1', τ, hτ, h2'.symm.trans h2eq.symm⟩
  · refine Or.inr (Or.inl ?_)
    rw [h1eq, h2eq]
    exact ⟨seq[i].2, hlog, rfl⟩
  · refine Or.inr (Or.inr (Or.inl ⟨j₁.1, j₁.2, j₂.1, j₂.2, ?_, ?_⟩))
    · have hβj₂ := hβ j₂.1 (j₂.2.trans hlt)
      rw [hβj₂, h2, Nat.unpair_pair, h1eq, h3]
    · have hβj₁ := hβ j₁.1 (j₁.2.trans hlt)
      have hβj₂ := hβ j₂.1 (j₂.2.trans hlt)
      rw [hβj₁, hβj₂, h1, h2, Nat.unpair_pair, h1eq, h2eq, h3, impCode_encodeBoundedFormula]
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨j.1, j.2, ?_, ?_⟩)))
    · have hβj := hβ j.1 (j.2.trans hlt)
      rw [hβj, h1, Nat.unpair_pair, h1eq, h2]
    · have hβj := hβ j.1 (j.2.trans hlt)
      rw [hβj, h1, Nat.unpair_pair, h2eq, h2, allCode_encodeBoundedFormula]
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨j.1, j.2, ?_, ?_⟩)))
    · have hβj := hβ j.1 (j.2.trans hlt)
      rw [hβj, h1, Nat.unpair_pair, h1eq, h2]
    · have hβj := hβ j.1 (j.2.trans hlt)
      rw [hβj, h1, Nat.unpair_pair, h2eq, h2, shiftFormulaCode_encodeBoundedFormula_weakenLast]

/-- **Gödel Provability Correspondence**: a sentence `s` is provable in `T` if and only if there
exists a standard natural number `x` with `hilbertProofCode T x (encodeSentence s)`. -/
theorem exists_hilbertProofCode_iff_hilbertProves (T : Language.arithmetic.Theory)
    (s : Language.arithmetic.Sentence) :
    (∃ x : ℕ, hilbertProofCode T x (encodeSentence s)) ↔ HilbertProves T s :=
  ⟨fun ⟨_, hx⟩ ↦ hilbertProofCode_sound hx, exists_hilbertProofCode_of_hilbertProves⟩

private theorem computable_cond {α σ : Type*} [Primcodable α] [Primcodable σ]
    {c : α → Bool} {t f : α → σ} (hc : Computable c) (ht : Computable t) (hf : Computable f) :
    Computable (fun a ↦ cond (c a) (t a) (f a)) :=
  (Partrec.cond hc ht.partrec hf.partrec).of_eq_tot fun a ↦ by cases c a <;> simp

private theorem computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred (fun a ↦ p (f a)) := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hp
  exact ComputablePred.computable_iff.mpr ⟨g ∘ f, hg.comp hf, rfl⟩

private theorem computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a ↦ p a ∧ q a) := by
  obtain ⟨fp, hfp, rfl⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨fq, hfq, rfl⟩ := ComputablePred.computable_iff.mp hq
  refine ComputablePred.computable_iff.mpr
    ⟨fun a ↦ cond (fp a) (fq a) false, computable_cond hfp hfq (Computable.const false),
      funext fun a ↦ propext ?_⟩
  cases fp a <;> cases fq a <;> simp

private theorem computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a ↦ p a ∨ q a) := by
  obtain ⟨fp, hfp, rfl⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨fq, hfq, rfl⟩ := ComputablePred.computable_iff.mp hq
  refine ComputablePred.computable_iff.mpr
    ⟨fun a ↦ cond (fp a) true (fq a), computable_cond hfp (Computable.const true) hfq,
      funext fun a ↦ propext ?_⟩
  cases fp a <;> cases fq a <;> simp

private theorem computablePred_nat_bexists {α : Type*} [Primcodable α]
    {b : α → ℕ} {P : α → ℕ → Prop} (hb : Computable b)
    (hP : ComputablePred (fun p : α × ℕ ↦ P p.1 p.2)) :
    ComputablePred (fun a ↦ ∃ i < b a, P a i) := by
  obtain ⟨fP, hfP, hPeq⟩ := ComputablePred.computable_iff.mp hP
  let step : α → ℕ × Bool → Bool := fun a yi ↦ cond yi.2 true (fP (a, yi.1))
  have hh : Computable (fun q : (α × ℕ) × (ℕ × Bool) ↦ step q.1.1 q.2) :=
    computable_cond (Computable.snd.comp Computable.snd) (Computable.const true)
      (hfP.comp ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd)))
  let anyLt : α → ℕ → Bool := fun a n ↦ n.rec false (fun y ih ↦ step a (y, ih))
  have hany : Computable (fun p : α × ℕ ↦ anyLt p.1 p.2) := by
    have hrec := Partrec.nat_rec (Computable.snd (α := α) (β := ℕ)).partrec
      (Computable.const false).partrec hh.to₂.partrec₂
    refine hrec.of_eq_tot fun ⟨a, n⟩ ↦ ?_
    induction n with
    | zero => simp [anyLt]
    | succ n ih => exact Part.mem_bind_iff.mpr ⟨anyLt a n, ih, Part.mem_some _⟩
  have hany_iff : ∀ (a : α) (n : ℕ), anyLt a n = true ↔ ∃ i < n, P a i := by
    intro a n
    induction n with
    | zero => simp [anyLt]
    | succ n ih =>
      have hfn : fP (a, n) = true ↔ P a n := by
        have := congrArg (fun g : α × ℕ → Prop ↦ g (a, n)) hPeq
        simpa using this.symm
      rw [show anyLt a (n + 1) = cond (anyLt a n) true (fP (a, n)) from rfl]
      cases hcur : anyLt a n
      · simp only [Bool.cond_false, hfn]
        exact ⟨fun hn ↦ ⟨n, Nat.lt_succ_self n, hn⟩, fun ⟨i, hi, hPi⟩ ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact absurd (ih.mpr ⟨i, hlt, hPi⟩) (by simp [hcur])
          · exact hPi⟩
      · simp only [Bool.cond_true, true_iff]
        obtain ⟨i, hi, hPi⟩ := ih.mp hcur
        exact ⟨i, Nat.lt_succ_of_lt hi, hPi⟩
  exact ComputablePred.computable_iff.mpr
    ⟨fun a ↦ anyLt a (b a), hany.comp (Computable.id.pair hb),
      funext fun a ↦ propext (hany_iff a (b a)).symm⟩

private theorem computablePred_nat_bforall {α : Type*} [Primcodable α]
    {b : α → ℕ} {P : α → ℕ → Prop} (hb : Computable b)
    (hP : ComputablePred (fun p : α × ℕ ↦ P p.1 p.2)) :
    ComputablePred (fun a ↦ ∀ i ≤ b a, P a i) := by
  have hdec : ComputablePred (fun a ↦ ∃ i < b a + 1, ¬ P a i) :=
    computablePred_nat_bexists (Computable.succ.comp hb) hP.not
  exact hdec.not.of_eq fun a ↦ by
    simp only [Nat.lt_succ_iff, not_exists, not_and, Classical.not_not]

private abbrev ProofStepArgs := (ℕ × ℕ) × (ℕ × ℕ)

private theorem primrecPred_stepMP : PrimrecPred (fun q : ProofStepArgs ↦
    ∃ j₁ < q.1.2, ∃ j₂ < q.1.2,
      (Nat.beta q.1.1 j₂).unpair.1 = q.2.1 ∧
      Nat.beta q.1.1 j₁ = Nat.pair q.2.1 (impCode (Nat.beta q.1.1 j₂).unpair.2 q.2.2)) := by
  refine PrimrecRel.exists_lt_bound (Primrec.snd.comp Primrec.fst) <|
    PrimrecRel.exists_lt_bound (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) ?_
  have hc : Primrec (fun r : (ProofStepArgs × ℕ) × ℕ ↦ r.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have rk : Primrec (fun r : (ProofStepArgs × ℕ) × ℕ ↦ r.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have rf : Primrec (fun r : (ProofStepArgs × ℕ) × ℕ ↦ r.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have rj1 : Primrec (fun r : (ProofStepArgs × ℕ) × ℕ ↦ r.1.2) :=
    Primrec.snd.comp Primrec.fst
  have rj2 : Primrec (fun r : (ProofStepArgs × ℕ) × ℕ ↦ r.2) := Primrec.snd
  have rb1 := Primrec.nat_beta.comp hc rj1
  have rb2 := Primrec.nat_beta.comp hc rj2
  have himp := primrec₂_impCode.comp (Primrec.snd.comp (Primrec.unpair.comp rb2)) rf
  exact PrimrecPred.and
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp rb2)) rk)
    (Primrec.eq.comp rb1 (Primrec₂.natPair.comp rk himp))

private theorem primrecPred_stepGen : PrimrecPred (fun q : ProofStepArgs ↦
    ∃ j < q.1.2,
      Nat.beta q.1.1 j = Nat.pair (q.2.1 + 1) (Nat.beta q.1.1 j).unpair.2 ∧
      q.2.2 = allCode (Nat.beta q.1.1 j).unpair.2) := by
  refine PrimrecRel.exists_lt_bound (Primrec.snd.comp Primrec.fst) ?_
  have hc : Primrec (fun r : ProofStepArgs × ℕ ↦ r.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have rk : Primrec (fun r : ProofStepArgs × ℕ ↦ r.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have rf : Primrec (fun r : ProofStepArgs × ℕ ↦ r.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have rbj := Primrec.nat_beta.comp hc Primrec.snd
  have ra := Primrec.snd.comp (Primrec.unpair.comp rbj)
  exact PrimrecPred.and
    (Primrec.eq.comp rbj (Primrec₂.natPair.comp (Primrec.succ.comp rk) ra))
    (Primrec.eq.comp rf (primrec_allCode.comp ra))

private theorem primrecPred_stepWeaken : PrimrecPred (fun q : ProofStepArgs ↦
    ∃ j < q.1.2,
      q.2.1 = (Nat.beta q.1.1 j).unpair.1 + 1 ∧
      q.2.2 = shiftFormulaCode (Nat.beta q.1.1 j).unpair.1 (Nat.beta q.1.1 j).unpair.2) := by
  refine PrimrecRel.exists_lt_bound (Primrec.snd.comp Primrec.fst) ?_
  have hc : Primrec (fun r : ProofStepArgs × ℕ ↦ r.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have rk : Primrec (fun r : ProofStepArgs × ℕ ↦ r.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have rf : Primrec (fun r : ProofStepArgs × ℕ ↦ r.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have rbj := Primrec.nat_beta.comp hc Primrec.snd
  have ra1 := Primrec.fst.comp (Primrec.unpair.comp rbj)
  have ra2 := Primrec.snd.comp (Primrec.unpair.comp rbj)
  exact PrimrecPred.and
    (Primrec.eq.comp rk (Primrec.succ.comp ra1))
    (Primrec.eq.comp rf (primrec₂_shiftFormulaCode.comp ra1 ra2))

/-- **Computability of Hilbert Proof Verification**: if the set of axiom codes of `T` is
computable, then `hilbertProofCode T` is a computable binary predicate on `ℕ × ℕ`. -/
theorem computablePred_hilbertProofCode {T : Language.arithmetic.Theory}
    (hT : ComputablePred (fun c : ℕ ↦ ∃ τ ∈ T, encodeSentence τ = c)) :
    ComputablePred (fun p : ℕ × ℕ ↦ hilbertProofCode T p.1 p.2) := by
  have hk : Computable (fun q : ProofStepArgs ↦ q.2.1) :=
    (Primrec.fst.comp Primrec.snd).to_comp
  have hf : Computable (fun q : ProofStepArgs ↦ q.2.2) :=
    (Primrec.snd.comp Primrec.snd).to_comp
  have hStep0 : ComputablePred (fun q : ProofStepArgs ↦
      q.2.1 = 0 ∧ (∃ τ ∈ T, encodeSentence τ = q.2.2)) :=
    computablePred_and
      (computablePred_comp Primrec.eq.computablePred (hk.pair (Computable.const (0 : ℕ))))
      (computablePred_comp (p := fun c : ℕ ↦ ∃ τ ∈ T, encodeSentence τ = c) hT hf)
  have hStep1 : ComputablePred (fun q : ProofStepArgs ↦ IsLogicalAxiomCode q.2.1 q.2.2) :=
    computablePred_comp primrecRel_isLogicalAxiomCode.computablePred (hk.pair hf)
  have hStep : ComputablePred (fun q : ProofStepArgs ↦
      hilbertProofStep T q.1.1 q.1.2 q.2.1 q.2.2) :=
    (computablePred_or hStep0 (computablePred_or hStep1
      (computablePred_or primrecPred_stepMP.computablePred
        (computablePred_or primrecPred_stepGen.computablePred
          primrecPred_stepWeaken.computablePred)))).of_eq fun q ↦ by
      simp [hilbertProofStep_def]
  have hL : Computable (fun p : ℕ × ℕ ↦ p.1.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).to_comp
  have hcP : Computable (fun p : ℕ × ℕ ↦ p.1.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to_comp
  have hLast : ComputablePred (fun p : ℕ × ℕ ↦
      Nat.beta p.1.unpair.2 p.1.unpair.1 = Nat.pair 0 p.2) :=
    computablePred_comp Primrec.eq.computablePred
      ((Primrec.nat_beta.to_comp.comp hcP hL).pair
        ((Primrec₂.comp Primrec₂.natPair (Primrec.const (0 : ℕ)) Primrec.snd).to_comp))
  have hStepAt : ComputablePred (fun r : (ℕ × ℕ) × ℕ ↦
      hilbertProofStep T r.1.1.unpair.2 r.2
        (Nat.beta r.1.1.unpair.2 r.2).unpair.1 (Nat.beta r.1.1.unpair.2 r.2).unpair.2) := by
    have rc := hcP.comp (Computable.fst (α := ℕ × ℕ) (β := ℕ))
    have ri : Computable (fun r : (ℕ × ℕ) × ℕ ↦ r.2) := Computable.snd
    have rbeta := Primrec.nat_beta.to_comp.comp rc ri
    exact computablePred_comp hStep ((rc.pair ri).pair (Primrec.unpair.to_comp.comp rbeta))
  have hAllSteps : ComputablePred (fun p : ℕ × ℕ ↦ ∀ i ≤ p.1.unpair.1,
      hilbertProofStep T p.1.unpair.2 i
        (Nat.beta p.1.unpair.2 i).unpair.1 (Nat.beta p.1.unpair.2 i).unpair.2) :=
    computablePred_nat_bforall hL hStepAt
  exact (computablePred_and hLast hAllSteps).of_eq fun p ↦ by simp [hilbertProofCode_def]

/-! ### 2. Representability Interfaces and Parametric Diagonalization -/

/-- A binary formula `graph : Language.arithmetic.BoundedFormula Empty 2` functionally represents a
function `g : ℕ → ℕ` in theory `T` if for every standard natural number `y : ℕ`, `T` proves
`∀ x, graph(y, x) ↔ x = g(y)`. -/
def RepresentsFunction (T : Language.arithmetic.Theory)
    (graph : Language.arithmetic.BoundedFormula Empty 2) (g : ℕ → ℕ) : Prop :=
  ∀ y : ℕ, HilbertProves T
    (∀' (graph.substBound ![((y : Language.arithmetic.Term (Empty ⊕ Fin 1))), &0] ⇔
      (&0 =' (g y : Language.arithmetic.Term (Empty ⊕ Fin 1)))))

/-- Definitional equation unfolding `RepresentsFunction`. -/
theorem representsFunction_def (T : Language.arithmetic.Theory)
    (graph : Language.arithmetic.BoundedFormula Empty 2) (g : ℕ → ℕ) :
    RepresentsFunction T graph g =
      (∀ y : ℕ, HilbertProves T
        (∀' (graph.substBound ![((y : Language.arithmetic.Term (Empty ⊕ Fin 1))), &0] ⇔
          (&0 =' (g y : Language.arithmetic.Term (Empty ⊕ Fin 1)))))) := rfl

private lemma fin_snoc_default1 {α : Type*} (x : α) :
    Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

private lemma realize_subst2_M {M : Type*} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k <;> rfl

private lemma realize_subst2_snoc2_02 {M : Type*} [Language.arithmetic.Structure M]
    (φ : Language.arithmetic.BoundedFormula Empty 2) (a b v : M) :
    (φ.substBound ![&0, &2]).Realize Empty.elim (Fin.snoc ![a, b] v) ↔
      φ.Realize Empty.elim ![a, v] := by
  rw [realize_subst2_M]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k <;> rfl

private lemma realize_subst2_snoc2_12 {M : Type*} [Language.arithmetic.Structure M]
    (φ : Language.arithmetic.BoundedFormula Empty 2) (a b v : M) :
    (φ.substBound ![&1, &2]).Realize Empty.elim (Fin.snoc ![a, b] v) ↔
      φ.Realize Empty.elim ![b, v] := by
  rw [realize_subst2_M]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k <;> rfl

/-- Semantic characterization of `RepresentsFunction` in any compatible model `M ⊨ T`. -/
theorem realize_of_representsFunction {T : Language.arithmetic.Theory}
    {graph : Language.arithmetic.BoundedFormula Empty 2} {g : ℕ → ℕ}
    (hrep : RepresentsFunction T graph g)
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T]
    (y : ℕ) (x : M) :
    graph.Realize Empty.elim ![(y : M), x] ↔ x = (g y : M) := by
  have hp := (hilbertProves_iff_models.mp (hrep y)).realize_sentence M
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, hemp,
    fin_snoc_default1, BoundedFormula.realize_iff, realize_subst2_M,
    BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, realize_natCast] at hp
  exact hp x

/-- A binary formula `proofF : Language.arithmetic.BoundedFormula Empty 2` (in variables
`&0 = proof code`, `&1 = sentence code`) strongly represents proofs of `T` if:
1. For every sentence `s`, `T` proves `s` iff some standard `n` satisfies `proofF(n, ⌈s⌉)` in `ℕ`.
2. For every standard `n : ℕ` and every `s`, `T` decides `proofF(n, ⌈s⌉)` accurately.
3. Every standard `n : ℕ` proves at most one standard sentence `s` in every model of `T`. -/
def RepresentsProofPred (T : Language.arithmetic.Theory)
    (proofF : Language.arithmetic.BoundedFormula Empty 2) : Prop :=
  (∀ s : Language.arithmetic.Sentence,
    (∃ n : ℕ, proofF.Realize Empty.elim ![n, encodeSentence s]) ↔ HilbertProves T s) ∧
  (∀ (n : ℕ) (s : Language.arithmetic.Sentence),
    proofF.Realize Empty.elim ![n, encodeSentence s] →
      HilbertProves T (proofF.substBound
        ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0)), ↑(encodeSentence s)])) ∧
  (∀ (n : ℕ) (s : Language.arithmetic.Sentence),
    ¬ proofF.Realize Empty.elim ![n, encodeSentence s] →
      HilbertProves T (∼(proofF.substBound
        ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0)), ↑(encodeSentence s)]))) ∧
  (∀ n : ℕ, HilbertProves T
    (∀' (proofF.substBound ![((n : Language.arithmetic.Term (Empty ⊕ Fin 1))), &0] ⟹
      ∃' (proofF.substBound ![((n : Language.arithmetic.Term (Empty ⊕ Fin 2))), &1] ⊓
        ∀' (proofF.substBound ![((n : Language.arithmetic.Term (Empty ⊕ Fin 3))), &2] ⟹
          (&2 =' &1)))))) ∧
  (∀ n : ℕ,
    (¬ ∃ s : Language.arithmetic.Sentence,
      proofF.Realize Empty.elim ![n, encodeSentence s]) →
      HilbertProves T
        (∀' (∼(proofF.substBound ![((n : Language.arithmetic.Term (Empty ⊕ Fin 1))), &0]))))

/-- Definitional equation unfolding `RepresentsProofPred`. -/
theorem representsProofPred_def (T : Language.arithmetic.Theory)
    (proofF : Language.arithmetic.BoundedFormula Empty 2) :
    RepresentsProofPred T proofF =
      ((∀ s : Language.arithmetic.Sentence,
          (∃ n : ℕ, proofF.Realize Empty.elim ![n, encodeSentence s]) ↔ HilbertProves T s) ∧
       (∀ (n : ℕ) (s : Language.arithmetic.Sentence),
          proofF.Realize Empty.elim ![n, encodeSentence s] →
            HilbertProves T (proofF.substBound
              ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0)), ↑(encodeSentence s)])) ∧
       (∀ (n : ℕ) (s : Language.arithmetic.Sentence),
          ¬ proofF.Realize Empty.elim ![n, encodeSentence s] →
            HilbertProves T (∼(proofF.substBound
              ![(n : Language.arithmetic.Term (Empty ⊕ Fin 0)), ↑(encodeSentence s)]))) ∧
       (∀ n : ℕ, HilbertProves T
          (∀' (proofF.substBound ![((n : Language.arithmetic.Term (Empty ⊕ Fin 1))), &0] ⟹
            ∃' (proofF.substBound ![((n : Language.arithmetic.Term (Empty ⊕ Fin 2))), &1] ⊓
              ∀' (proofF.substBound ![((n : Language.arithmetic.Term (Empty ⊕ Fin 3))), &2] ⟹
                (&2 =' &1)))))) ∧
       (∀ n : ℕ,
          (¬ ∃ s : Language.arithmetic.Sentence,
            proofF.Realize Empty.elim ![n, encodeSentence s]) →
            HilbertProves T (∀' (∼(proofF.substBound
              ![((n : Language.arithmetic.Term (Empty ⊕ Fin 1))), &0]))))) := rfl

namespace RepresentsProofPred

/-- Provability in `T` is equivalent to standard existence in `ℕ` of a `proofF`-witness. -/
theorem exists_nat_realize_iff {T : Language.arithmetic.Theory}
    {proofF : Language.arithmetic.BoundedFormula Empty 2}
    (h : RepresentsProofPred T proofF) (s : Language.arithmetic.Sentence) :
    (∃ n : ℕ, proofF.Realize Empty.elim ![n, encodeSentence s]) ↔ HilbertProves T s :=
  h.1 s

/-- Every true standard instance `proofF(n, ⌈s⌉)` in `ℕ` holds in every compatible model
`M ⊨ T`. -/
theorem models_of_nat_realize {T : Language.arithmetic.Theory}
    {proofF : Language.arithmetic.BoundedFormula Empty 2}
    (h : RepresentsProofPred T proofF) {n : ℕ} {s : Language.arithmetic.Sentence}
    (hn : proofF.Realize Empty.elim ![n, encodeSentence s])
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T] :
    proofF.Realize Empty.elim ![(n : M), (encodeSentence s : M)] := by
  have hp := (hilbertProves_iff_models.mp (h.2.1 n s hn)).realize_sentence M
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, hemp, realize_subst2_M, realize_natCast] at hp
  exact hp

/-- Every false standard instance `¬ proofF(n, ⌈s⌉)` in `ℕ` fails in every compatible model
`M ⊨ T`. -/
theorem not_models_of_nat_realize {T : Language.arithmetic.Theory}
    {proofF : Language.arithmetic.BoundedFormula Empty 2}
    (h : RepresentsProofPred T proofF) {n : ℕ} {s : Language.arithmetic.Sentence}
    (hn : ¬ proofF.Realize Empty.elim ![n, encodeSentence s])
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T] :
    ¬ proofF.Realize Empty.elim ![(n : M), (encodeSentence s : M)] := by
  have hp := (hilbertProves_iff_models.mp (h.2.2.1 n s hn)).realize_sentence M
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, hemp, BoundedFormula.realize_not,
    realize_subst2_M, realize_natCast] at hp
  exact hp

/-- In any compatible model `M ⊨ T`, each standard proof code `(n : M)` witnesses at most one
sentence code `x : M`. -/
theorem eq_of_models_natCast_left {T : Language.arithmetic.Theory}
    {proofF : Language.arithmetic.BoundedFormula Empty 2}
    (h : RepresentsProofPred T proofF)
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T]
    (n : ℕ) {x y : M}
    (hx : proofF.Realize Empty.elim ![(n : M), x])
    (hy : proofF.Realize Empty.elim ![(n : M), y]) : x = y := by
  have hp := (hilbertProves_iff_models.mp (h.2.2.2.1 n)).realize_sentence M
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, hemp, fin_snoc_default1,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual] at hp
  have hx' : (proofF.substBound ![((n : Language.arithmetic.Term (Empty ⊕ Fin 1))), &0]).Realize
      Empty.elim ![x] := by
    simp only [realize_subst2_M, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, realize_natCast]
    exact hx
  obtain ⟨w, _, hw⟩ := hp x hx'
  have hwx : x = w := hw x (by
    simp only [realize_subst2_M, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      realize_natCast]
    exact hx)
  have hwy : y = w := hw y (by
    simp only [realize_subst2_M, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      realize_natCast]
    exact hy)
  exact hwx.trans hwy.symm

/-- In any compatible model `M ⊨ T`, if `(n : M)` witnesses `proofF((n : M), x)` for a
concrete natural number `n : ℕ`, then `x = (encodeSentence s : M)` for some concrete sentence
`s : Language.arithmetic.Sentence` with `proofF.Realize Empty.elim ![n, encodeSentence s]`. -/
theorem exists_sentence_of_models_natCast {T : Language.arithmetic.Theory}
    {proofF : Language.arithmetic.BoundedFormula Empty 2}
    (h : RepresentsProofPred T proofF)
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T]
    (n : ℕ) {x : M} (hx : proofF.Realize Empty.elim ![(n : M), x]) :
    ∃ s : Language.arithmetic.Sentence,
      x = (encodeSentence s : M) ∧ proofF.Realize Empty.elim ![n, encodeSentence s] := by
  by_cases hex : ∃ s : Language.arithmetic.Sentence,
      proofF.Realize Empty.elim ![n, encodeSentence s]
  · obtain ⟨s, hs⟩ := hex
    exact ⟨s, h.eq_of_models_natCast_left n hx (h.models_of_nat_realize hs), hs⟩
  · exfalso
    have hp := (hilbertProves_iff_models.mp (h.2.2.2.2 n hex)).realize_sentence M
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, hemp, fin_snoc_default1,
      BoundedFormula.realize_all, BoundedFormula.realize_not, realize_subst2_M,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
      realize_natCast] at hp
    exact hp x hx

end RepresentsProofPred

/-- Binary template `∃ v, (φDiag(k, v) ∧ extRel(c, v))` in variables `(&0 = k, &1 = c)`. -/
def diagExtTemplate (φDiag extRel : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' (φDiag.substBound ![&0, &2] ⊓ extRel.substBound ![&1, &2])

/-- Definitional equation unfolding `diagExtTemplate`. -/
theorem diagExtTemplate_def (φDiag extRel : Language.arithmetic.BoundedFormula Empty 2) :
    diagExtTemplate φDiag extRel =
      ∃' (φDiag.substBound ![&0, &2] ⊓ extRel.substBound ![&1, &2]) := rfl

/-- The diagonal sentence `D(E_s)` associated to a binary extension template `extRel(y, v)` and
standard sentence `s`. -/
def diagExtSentence (φDiag extRel : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence) : Language.arithmetic.Sentence :=
  let θ := substSecondNumeral (diagExtTemplate φDiag extRel) (encodeSentence s)
  substNumeral θ (encodeFormula1 θ)

/-- Definitional equation unfolding `diagExtSentence`. -/
theorem diagExtSentence_def (φDiag extRel : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence) :
    diagExtSentence φDiag extRel s =
      (let θ := substSecondNumeral (diagExtTemplate φDiag extRel) (encodeSentence s)
       substNumeral θ (encodeFormula1 θ)) := rfl

/-- Code-level parametric diagonal map `diagExtCodeMap θCode c = subCode u u` where
`u = subSecondCode θCode c`. -/
def diagExtCodeMap (θCode c : ℕ) : ℕ :=
  let u := subSecondCode θCode c
  subCode u u

/-- Definitional equation unfolding `diagExtCodeMap`. -/
theorem diagExtCodeMap_def (θCode c : ℕ) :
    diagExtCodeMap θCode c = subCode (subSecondCode θCode c) (subSecondCode θCode c) := rfl

/-- For every fixed `θCode : ℕ`, `diagExtCodeMap θCode` is primitive recursive. -/
theorem primrec_diagExtCodeMap (θCode : ℕ) : Primrec (diagExtCodeMap θCode) :=
  let g : ℕ → ℕ := subSecondCode θCode
  have hg : Primrec g := primrec₂_subSecondCode.comp (Primrec.const θCode) Primrec.id
  primrec₂_subCode.comp hg hg

/-- On valid sentence codes `encodeSentence s`, `diagExtCodeMap` evaluates to the exact Gödel code
`encodeSentence (diagExtSentence φDiag extRel s)`. -/
theorem diagExtCodeMap_encodeSentence (φDiag extRel : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence) :
    diagExtCodeMap (encodeBoundedFormula (diagExtTemplate φDiag extRel)) (encodeSentence s) =
      encodeSentence (diagExtSentence φDiag extRel s) := by
  rw [diagExtCodeMap_def, diagExtSentence_def]
  set θ := substSecondNumeral (diagExtTemplate φDiag extRel) (encodeSentence s)
  rw [subSecondCode_encodeBoundedFormula (diagExtTemplate φDiag extRel) (encodeSentence s)]
  rw [subCode_encodeFormula1 θ (encodeFormula1 θ)]

/-- Semantic fixed-point property for `diagExtSentence φDiag extRel s` in any compatible model
`M ⊨ T` when `RepresentsFunction T φDiag diagSub`. -/
theorem realize_diagExtSentence_iff {T : Language.arithmetic.Theory}
    {φDiag : Language.arithmetic.BoundedFormula Empty 2}
    (hrep : RepresentsFunction T φDiag diagSub)
    (extRel : Language.arithmetic.BoundedFormula Empty 2)
    (s : Language.arithmetic.Sentence)
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [Nonempty M] [M ⊨ T] :
    (M ⊨ diagExtSentence φDiag extRel s) ↔
      extRel.Realize Empty.elim
        ![(encodeSentence s : M), (encodeSentence (diagExtSentence φDiag extRel s) : M)] := by
  rw [diagExtSentence_def]
  set θ := substSecondNumeral (diagExtTemplate φDiag extRel) (encodeSentence s)
  rw [realize_substNumeral_iff θ (encodeFormula1 θ)]
  rw [realize_substSecondNumeral_iff (diagExtTemplate φDiag extRel) (encodeSentence s)
    (encodeFormula1 θ : M)]
  rw [← diagSub_encodeFormula1 θ]
  generalize encodeFormula1 θ = c
  simp only [diagExtTemplate_def, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_subst2_snoc2_02, realize_subst2_snoc2_12, realize_of_representsFunction hrep c]
  exact ⟨fun ⟨_, rfl, hE⟩ ↦ hE, fun hE ↦ ⟨(diagSub c : M), rfl, hE⟩⟩

/-! ### 3. Discreteness of Standard Numerals Without Induction -/

private lemma standardEmbedding_le_iff {M : Type*} [Language.arithmetic.Structure M] [LE M]
    [Language.arithmetic.OrderedStructure M] [M ⊨ paMinusTheory] (m n : ℕ) :
    standardEmbedding M m ≤ standardEmbedding M n ↔ m ≤ n := by
  have h1 := (standardEmbedding M).map_rel (leSymb : Language.arithmetic.Relations 2) ![m, n]
  simpa [Function.comp_def] using h1

/-- In any model `M` of Robinson's base theory `paMinusTheory` (without assuming induction), every
element `x ≤ (n : M)` equals `(m : M)` for some concrete natural number `m ≤ n`. -/
theorem exists_le_natCast_of_le_natCast {M : Type*} [Language.arithmetic.Structure M] [LE M]
    [Language.arithmetic.OrderedStructure M] [M ⊨ paMinusTheory] {n : ℕ} {x : M}
    (hx : x ≤ standardEmbedding M n) :
    ∃ m ≤ n, standardEmbedding M m = x := by
  obtain ⟨m, rfl⟩ := isEndExtension_standardEmbedding M hx
  exact ⟨m, (standardEmbedding_le_iff m n).mp hx, rfl⟩

/-- In any model `M` of Robinson's base theory `paMinusTheory` (without assuming induction), every
element `x < (n : M)` equals `(m : M)` for some concrete natural number `m < n`. -/
theorem exists_lt_natCast_of_lt_natCast {M : Type*} [Language.arithmetic.Structure M]
    [LinearOrder M] [Language.arithmetic.OrderedStructure M] [M ⊨ paMinusTheory]
    {n : ℕ} {x : M} (hx : x < standardEmbedding M n) :
    ∃ m < n, standardEmbedding M m = x := by
  obtain ⟨m, rfl⟩ := isEndExtension_standardEmbedding M hx.le
  refine ⟨m, ?_, rfl⟩
  by_contra hge
  exact not_lt_of_ge ((standardEmbedding_le_iff n m).mpr (Nat.le_of_not_lt hge)) hx

/-! ### 4. Concrete Constructions over Peano Arithmetic -/

/-- Any primitive recursive function `g : ℕ → ℕ` admits an explicit `IsOrderSigma1` graph formula
satisfying `RepresentsFunction T G g` for every theory `T` extending `peanoTheory`. -/
theorem exists_representsFunction_of_peano {T : Language.arithmetic.Theory}
    (hPA : peanoTheory ⊆ T) {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ G : Language.arithmetic.BoundedFormula Empty 2,
      G.IsOrderSigma1 ∧ RepresentsFunction T G g := by
  obtain ⟨G, hGs1, hGfun, hGnat⟩ := exists_isOrderSigma1_provablyFunctional_of_primrec hg
  refine ⟨G, hGs1, fun y ↦ hilbertProves_iff_models.mpr <|
    Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
  have hM : ↑M ⊨ peanoTheory := (Theory.model_iff peanoTheory).mpr fun τ hτ ↦
    Theory.realize_sentence_of_mem T (hPA hτ)
  let _ := commSemiringOfPaMinus M
  let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, hemp,
    fin_snoc_default1, BoundedFormula.realize_iff, realize_subst2_M,
    BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, realize_natCast]
  intro x
  exact realize_provablyFunctional_natCast_iff hGs1 hGfun hGnat y x

/-- Bounded strong proof predicate built from a proof-code formula `proofF`. -/
def strongProofFormula (proofF : Language.arithmetic.BoundedFormula Empty 2) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  proofF ⊓ Term.le (L := Language.arithmetic) (&1) (&0) ⊓
    ∀' ((proofF.substBound ![&0, &2] ⊓ Term.le (L := Language.arithmetic) (&2) (&0)) ⟹
      (&2 =' &1))

/-- Definitional equation unfolding `strongProofFormula`. -/
theorem strongProofFormula_def (proofF : Language.arithmetic.BoundedFormula Empty 2) :
    strongProofFormula proofF =
      (proofF ⊓ Term.le (L := Language.arithmetic) (&1) (&0) ⊓
        ∀' ((proofF.substBound ![&0, &2] ⊓ Term.le (L := Language.arithmetic) (&2) (&0)) ⟹
          (&2 =' &1))) := rfl

private lemma realize_strongProofFormula_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (φ : Language.arithmetic.BoundedFormula Empty 2) (a b : M) :
    (strongProofFormula φ).Realize Empty.elim ![a, b] ↔
      (φ.Realize Empty.elim ![a, b] ∧ b ≤ a) ∧
        ∀ z : M, (φ.Realize Empty.elim ![a, z] ∧ z ≤ a) → z = b := by
  simp only [strongProofFormula, BoundedFormula.realize_inf, Term.realize_le,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    realize_subst2_snoc2_02]
  rfl

private lemma peanoTheory_models_of_subset {T : Language.arithmetic.Theory}
    (hPA : peanoTheory ⊆ T) (M : T.ModelType) : ↑M ⊨ peanoTheory :=
  (Theory.model_iff peanoTheory).mpr fun _τ hτ ↦ Theory.realize_sentence_of_mem T (hPA hτ)

/-- Every computably axiomatizable theory `T` extending `peanoTheory` admits a concrete
`RepresentsProofPred T proofF` predicate. -/
theorem exists_representsProofPred_of_peano {T : Language.arithmetic.Theory}
    (hPA : peanoTheory ⊆ T)
    (hT : ComputablePred (fun c : ℕ ↦ ∃ τ ∈ T, encodeSentence τ = c)) :
    ∃ proofF : Language.arithmetic.BoundedFormula Empty 2,
      RepresentsProofPred T proofF := by
  obtain ⟨φ, _, _, _, _, hPos, _, hNeg, hNat, _⟩ :=
    exists_isOrderSigma1_strong_of_computablePred₂ (computablePred_hilbertProofCode hT)
  refine ⟨strongProofFormula φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [← exists_hilbertProofCode_iff_hilbertProves T s]
    refine exists_congr fun n ↦ ?_
    rw [realize_strongProofFormula_iff]
    simp only [hNat]
    constructor
    · rintro ⟨⟨hn, _⟩, _⟩; exact hn
    · intro hn
      exact ⟨⟨hn, hilbertProofCode_right_le hn⟩, fun z ⟨hz, _⟩ ↦
        hilbertProofCode_injective_right hz hn⟩
  · intro n s hn
    rw [realize_strongProofFormula_iff] at hn
    simp only [hNat] at hn
    have hcode : hilbertProofCode T n (encodeSentence s) := hn.1.1
    refine hilbertProves_iff_models.mpr <| Theory.models_sentence_iff.mpr fun M ↦ ?_
    have hM := peanoTheory_models_of_subset hPA M
    let _ := commSemiringOfPaMinus M
    let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    let _ := isStrictOrderedRingOfPaMinus M
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, hemp]
    rw [realize_subst2_M, realize_strongProofFormula_iff]
    simp only [realize_natCast]
    refine ⟨⟨?_, Nat.cast_le.mpr (hilbertProofCode_right_le hcode)⟩, fun z ⟨hz1, hzle⟩ ↦ ?_⟩
    · have hp := (hPos n (encodeSentence s) hcode).realize_sentence M
      rw [realize_substNumeral_iff (M := M), realize_substSecondNumeral_iff (M := M)] at hp
      exact hp
    · obtain ⟨k, _, rfl⟩ := exists_le_natCast_of_le_natCast (M := M) (n := n) (x := z)
        (by simpa [standardEmbedding_apply] using hzle)
      by_cases hkeq : k = encodeSentence s
      · subst hkeq; rfl
      · exfalso
        have hnots : ¬ hilbertProofCode T n k := fun hnk ↦
          hkeq (hilbertProofCode_injective_right hnk hcode)
        have hnp := (hNeg n k hnots).realize_sentence M
        rw [Sentence.realize_not, realize_substNumeral_iff (M := M),
          realize_substSecondNumeral_iff (M := M)] at hnp
        exact hnp hz1
  · intro n s hn
    have hnots : ¬ hilbertProofCode T n (encodeSentence s) := fun hcode ↦ by
      apply hn
      rw [realize_strongProofFormula_iff]
      simp only [hNat]
      exact ⟨⟨hcode, hilbertProofCode_right_le hcode⟩, fun z ⟨hz, _⟩ ↦
        hilbertProofCode_injective_right hz hcode⟩
    refine hilbertProves_iff_models.mpr <| Theory.models_sentence_iff.mpr fun M ↦ ?_
    have hM := peanoTheory_models_of_subset hPA M
    let _ := commSemiringOfPaMinus M
    let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, hemp, BoundedFormula.realize_not]
    rw [realize_subst2_M, realize_strongProofFormula_iff]
    simp only [realize_natCast]
    rintro ⟨⟨hφM, _⟩, _⟩
    have hnp := (hNeg n (encodeSentence s) hnots).realize_sentence M
    rw [Sentence.realize_not, realize_substNumeral_iff (M := M),
      realize_substSecondNumeral_iff (M := M)] at hnp
    exact hnp hφM
  · intro n
    refine hilbertProves_iff_models.mpr <| Theory.models_sentence_iff.mpr fun M ↦ ?_
    have hM := peanoTheory_models_of_subset hPA M
    let _ := commSemiringOfPaMinus M
    let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, hemp, fin_snoc_default1]
    intro y hy
    simp only [realize_subst2_M, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, realize_natCast] at hy
    refine ⟨y, ?_, fun z hz ↦ ?_⟩
    · simp only [realize_subst2_M, Function.comp_apply, Term.realize_var, Sum.elim_inr,
        realize_natCast]
      exact hy
    · simp only [realize_subst2_M, Function.comp_apply, Term.realize_var, Sum.elim_inr,
        realize_natCast] at hz ⊢
      exact ((realize_strongProofFormula_iff φ (n : M) y).mp hy).2 z
        ((realize_strongProofFormula_iff φ (n : M) z).mp hz).1
  · intro n hnone
    refine hilbertProves_iff_models.mpr <| Theory.models_sentence_iff.mpr fun M ↦ ?_
    have hM := peanoTheory_models_of_subset hPA M
    let _ := commSemiringOfPaMinus M
    let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_not, hemp, fin_snoc_default1]
    intro y hy
    simp only [realize_subst2_M, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero, realize_natCast] at hy
    have hy' := (realize_strongProofFormula_iff φ (n : M) y).mp hy
    obtain ⟨m, _, rfl⟩ := exists_le_natCast_of_le_natCast (M := M) (n := n) (x := y)
      (by simpa [standardEmbedding_apply] using hy'.1.2)
    have hnots : ¬ hilbertProofCode T n m := fun hcode ↦ by
      obtain ⟨s, rfl⟩ := hilbertProofCode_isFormulaCode hcode
      apply hnone
      refine ⟨s, ?_⟩
      rw [realize_strongProofFormula_iff]
      simp only [hNat]
      exact ⟨⟨hcode, hilbertProofCode_right_le hcode⟩, fun z ⟨hz, _⟩ ↦
        hilbertProofCode_injective_right hz hcode⟩
    have hnp := (hNeg n m hnots).realize_sentence M
    rw [Sentence.realize_not, realize_substNumeral_iff (M := M),
      realize_substSecondNumeral_iff (M := M)] at hnp
    exact hnp hy'.1.1

end Papers.arxiv_2308_10904
