module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Boigelot, Pascal Fontaine, Baptiste
   Vergain, "First-Order Quantification over Automata", arXiv:2306.04210,
   https://arxiv.org/abs/2306.04210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Papers.arxiv_2306_04210.Automata
import Cslib.Computability.Automata.NA.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Logic over `(ℕ, R₁, R₂, …)`, Unary Encodings, and `ω`-Regularity of Model Languages

This module formalizes Section 2.1 (`main.tex:135-209`), Section 3 (`main.tex:263-486`), and the
set-theoretic formulation of universal quantification in Section 4.1 (`main.tex:490-505`) of
Boigelot, Fontaine, and Vergain (`arXiv:2306.04210`).

## Main definitions

* `Papers.arxiv_2306_04210.RelStructure`: first-order relational structure `(ℕ, R₁, R₂, …)`.
* `Papers.arxiv_2306_04210.Formula`: formulas with first-order and second-order free variables
  and first-order quantifiers.
* `Papers.arxiv_2306_04210.Interp`: interpretations assigning natural numbers to first-order
  variables and subsets of `ℕ` to second-order variables.
* `Papers.arxiv_2306_04210.TapeSymbol`, `Papers.arxiv_2306_04210.projectFO`,
  `Papers.arxiv_2306_04210.encodeInterp`, `Papers.arxiv_2306_04210.validEncodingLang`:
  unary interpretation encodings over `{0, 1}^{k + ℓ}` and projection `Π_{≠ i}`.
* `Papers.arxiv_2306_04210.modelLang`: the `ω`-language `L_φ = { e(I) | I ⊨ φ }`.

## Main results

* `Papers.arxiv_2306_04210.modelLang_and`, `modelLang_or`, `modelLang_not`, `modelLang_existsFO`,
  `modelLang_forallFO_compl`, `modelLang_forallFO_eq_iInf`: exact language identities from
  Sections 3.3 and 4.1.
* `Papers.arxiv_2306_04210.validEncodingLang_isRegular` and
  `Papers.arxiv_2306_04210.modelLang_isRegular`: `ω`-regularity of `L_valid` and `L_φ`.
-/

public section

namespace Papers.arxiv_2306_04210

open Cslib Cslib.Automata Cslib.ωSequence Filter Set
open scoped Cslib.LTS

section LogicSyntaxSemantics

/-- A relational structure `(ℕ, R₁, R₂, …)` over the natural numbers (`main.tex:138-143`), where
each interpreted relation `rel r` has strictly positive arity `arity r`. -/
structure RelStructure (ι : Type*) where
  /-- Arity of each interpreted relation symbol. -/
  arity : ι → ℕ
  /-- Every relation symbol has positive arity. -/
  arity_pos : ∀ r, 0 < arity r
  /-- Interpretation of each relation symbol as a subset of `ℕ^{arity r}`. -/
  rel : (r : ι) → Set (Fin (arity r) → ℕ)

/-- Formulas over a relational signature `arity : ι → ℕ` with `k` first-order free variables and
`l` second-order free variables (`main.tex:145-165`). -/
inductive Formula {ι : Type*} (arity : ι → ℕ) : ℕ → ℕ → Type _ where
  /-- Logical truth `⊤`. -/
  | top {k l : ℕ} : Formula arity k l
  /-- Logical falsehood `⊥`. -/
  | bot {k l : ℕ} : Formula arity k l
  /-- First-order equality `x_i = x_j`. -/
  | eqFO {k l : ℕ} (i j : Fin k) : Formula arity k l
  /-- Second-order equality `X_i = X_j`. -/
  | eqSO {k l : ℕ} (i j : Fin l) : Formula arity k l
  /-- Unary predicate application `X_i(x_j)`. -/
  | memSO {k l : ℕ} (i : Fin l) (j : Fin k) : Formula arity k l
  /-- Interpreted relation application `R_r(x_{j_1}, …, x_{j_{α_r}})`. -/
  | rel {k l : ℕ} (r : ι) (args : Fin (arity r) → Fin k) : Formula arity k l
  /-- Conjunction `φ₁ ∧ φ₂`. -/
  | and {k l : ℕ} (φ₁ φ₂ : Formula arity k l) : Formula arity k l
  /-- Disjunction `φ₁ ∨ φ₂`. -/
  | or {k l : ℕ} (φ₁ φ₂ : Formula arity k l) : Formula arity k l
  /-- Negation `¬φ`. -/
  | not {k l : ℕ} (φ : Formula arity k l) : Formula arity k l
  /-- Existential first-order quantification `∃ x_i φ` binding slot `i : Fin (k + 1)`. -/
  | existsFO {k l : ℕ} (i : Fin (k + 1)) (φ : Formula arity (k + 1) l) : Formula arity k l
  /-- Universal first-order quantification `∀ x_i φ` binding slot `i : Fin (k + 1)`. -/
  | forallFO {k l : ℕ} (i : Fin (k + 1)) (φ : Formula arity (k + 1) l) : Formula arity k l

/-- An interpretation `I` for `k` first-order variables and `l` second-order variables
(`main.tex:167-172`). -/
@[ext]
structure Interp (k l : ℕ) where
  /-- Values assigned to the first-order variables `x_1, …, x_k`. -/
  fo : Fin k → ℕ
  /-- Predicates (subsets of `ℕ`) assigned to the second-order variables `X_1, …, X_l`. -/
  so : Fin l → Set ℕ

namespace Interp

/-- Extending an interpretation `I` by an additional first-order variable at slot `i` with value
`n`, corresponding to `I[x_i = n]` (`main.tex:200-206`). -/
def insertFO {k l : ℕ} (I : Interp k l) (i : Fin (k + 1)) (n : ℕ) : Interp (k + 1) l where
  fo := i.insertNth n I.fo
  so := I.so

/-- Removing the `i`-th first-order variable from an interpretation. -/
def removeFO {k l : ℕ} (I : Interp (k + 1) l) (i : Fin (k + 1)) : Interp k l where
  fo j := I.fo (i.succAbove j)
  so := I.so

@[simp]
theorem insertFO_fo_same {k l : ℕ} (I : Interp k l) (i : Fin (k + 1)) (n : ℕ) :
    (I.insertFO i n).fo i = n := by
  simp [insertFO]

@[simp]
theorem insertFO_fo_succAbove {k l : ℕ} (I : Interp k l) (i : Fin (k + 1)) (n : ℕ) (j : Fin k) :
    (I.insertFO i n).fo (i.succAbove j) = I.fo j := by
  simp [insertFO]

@[simp]
theorem insertFO_so {k l : ℕ} (I : Interp k l) (i : Fin (k + 1)) (n : ℕ) :
    (I.insertFO i n).so = I.so := by
  rfl

@[simp]
theorem removeFO_insertFO {k l : ℕ} (I : Interp k l) (i : Fin (k + 1)) (n : ℕ) :
    (I.insertFO i n).removeFO i = I := by
  ext j <;> simp [removeFO, insertFO]

@[simp]
theorem insertFO_removeFO {k l : ℕ} (I : Interp (k + 1) l) (i : Fin (k + 1)) :
    (I.removeFO i).insertFO i (I.fo i) = I := by
  ext j
  · refine Fin.succAboveCases i ?_ ?_ j
    · simp [insertFO]
    · intro j'
      simp [insertFO, removeFO]
  · rfl

end Interp

/-- Tarski satisfaction relation `I ⊨ φ` (`main.tex:174-199`). -/
def Formula.Satisfies {ι : Type*} (S : RelStructure ι) :
    ∀ {k l : ℕ}, Interp k l → Formula S.arity k l → Prop
  | _, _, _, .top => True
  | _, _, _, .bot => False
  | _, _, I, .eqFO i j => I.fo i = I.fo j
  | _, _, I, .eqSO i j => I.so i = I.so j
  | _, _, I, .memSO i j => I.fo j ∈ I.so i
  | _, _, I, .rel r args => (fun t ↦ I.fo (args t)) ∈ S.rel r
  | _, _, I, .and φ₁ φ₂ => φ₁.Satisfies S I ∧ φ₂.Satisfies S I
  | _, _, I, .or φ₁ φ₂ => φ₁.Satisfies S I ∨ φ₂.Satisfies S I
  | _, _, I, .not φ => ¬ φ.Satisfies S I
  | _, _, I, .existsFO i φ => ∃ n : ℕ, φ.Satisfies S (I.insertFO i n)
  | _, _, I, .forallFO i φ => ∀ n : ℕ, φ.Satisfies S (I.insertFO i n)

namespace Formula

@[simp]
theorem satisfies_top {ι : Type*} (S : RelStructure ι) {k l : ℕ} (I : Interp k l) :
    (Formula.top : Formula S.arity k l).Satisfies S I ↔ True := by
  rfl

@[simp]
theorem satisfies_bot {ι : Type*} (S : RelStructure ι) {k l : ℕ} (I : Interp k l) :
    (Formula.bot : Formula S.arity k l).Satisfies S I ↔ False := by
  rfl

@[simp]
theorem satisfies_eqFO {ι : Type*} (S : RelStructure ι) {k l : ℕ} (I : Interp k l)
    (i j : Fin k) :
    (Formula.eqFO i j : Formula S.arity k l).Satisfies S I ↔ I.fo i = I.fo j := by
  rfl

@[simp]
theorem satisfies_eqSO {ι : Type*} (S : RelStructure ι) {k l : ℕ} (I : Interp k l)
    (i j : Fin l) :
    (Formula.eqSO i j : Formula S.arity k l).Satisfies S I ↔ I.so i = I.so j := by
  rfl

@[simp]
theorem satisfies_memSO {ι : Type*} (S : RelStructure ι) {k l : ℕ} (I : Interp k l)
    (i : Fin l) (j : Fin k) :
    (Formula.memSO i j : Formula S.arity k l).Satisfies S I ↔ I.fo j ∈ I.so i := by
  rfl

@[simp]
theorem satisfies_rel {ι : Type*} (S : RelStructure ι) {k l : ℕ} (I : Interp k l)
    (r : ι) (args : Fin (S.arity r) → Fin k) :
    (Formula.rel r args : Formula S.arity k l).Satisfies S I ↔
      (fun t ↦ I.fo (args t)) ∈ S.rel r := by
  rfl

theorem satisfies_and {ι : Type*} (S : RelStructure ι) {k l : ℕ} (I : Interp k l)
    (φ₁ φ₂ : Formula S.arity k l) :
    (φ₁.and φ₂).Satisfies S I ↔ φ₁.Satisfies S I ∧ φ₂.Satisfies S I := by
  rfl

theorem satisfies_or {ι : Type*} (S : RelStructure ι) {k l : ℕ} (I : Interp k l)
    (φ₁ φ₂ : Formula S.arity k l) :
    (φ₁.or φ₂).Satisfies S I ↔ φ₁.Satisfies S I ∨ φ₂.Satisfies S I := by
  rfl

@[simp]
theorem satisfies_not {ι : Type*} (S : RelStructure ι) {k l : ℕ} (I : Interp k l)
    (φ : Formula S.arity k l) :
    φ.not.Satisfies S I ↔ ¬ φ.Satisfies S I := by
  rfl

theorem satisfies_existsFO {ι : Type*} (S : RelStructure ι) {k l : ℕ} (I : Interp k l)
    (i : Fin (k + 1)) (φ : Formula S.arity (k + 1) l) :
    (Formula.existsFO i φ).Satisfies S I ↔ ∃ n : ℕ, φ.Satisfies S (I.insertFO i n) := by
  rfl

theorem satisfies_forallFO {ι : Type*} (S : RelStructure ι) {k l : ℕ} (I : Interp k l)
    (i : Fin (k + 1)) (φ : Formula S.arity (k + 1) l) :
    (Formula.forallFO i φ).Satisfies S I ↔ ∀ n : ℕ, φ.Satisfies S (I.insertFO i n) := by
  rfl

end Formula

/-- A formula is satisfiable if it admits a model (`main.tex:208`). -/
def Formula.Satisfiable {ι : Type*} (S : RelStructure ι) {k l : ℕ}
    (φ : Formula S.arity k l) : Prop :=
  ∃ I : Interp k l, φ.Satisfies S I

end LogicSyntaxSemantics

section Encodings

/-- Alphabet `{0, 1}^{k + l}` for automata with `k` first-order and `l` second-order tapes
(`main.tex:285-295`). -/
abbrev TapeSymbol (k l : ℕ) : Type := (Fin k → Bool) × (Fin l → Bool)

/-- Projection `Π_{≠ i}` removing the `i`-th first-order component (`main.tex:423-425`). -/
def projectFO {k l : ℕ} (i : Fin (k + 1)) (a : TapeSymbol (k + 1) l) : TapeSymbol k l :=
  (fun j ↦ a.1 (i.succAbove j), a.2)

@[simp]
theorem projectFO_fst {k l : ℕ} (i : Fin (k + 1)) (a : TapeSymbol (k + 1) l) (j : Fin k) :
    (projectFO i a).1 j = a.1 (i.succAbove j) := by
  rfl

@[simp]
theorem projectFO_snd {k l : ℕ} (i : Fin (k + 1)) (a : TapeSymbol (k + 1) l) :
    (projectFO i a).2 = a.2 := by
  rfl

/-- Inserting bit `c` at first-order coordinate `i`. -/
def insertFOSymbol {k l : ℕ} (i : Fin (k + 1)) (c : Bool) (a : TapeSymbol k l) :
    TapeSymbol (k + 1) l :=
  (i.insertNth c a.1, a.2)

@[simp]
theorem projectFO_insertFOSymbol {k l : ℕ} (i : Fin (k + 1)) (c : Bool) (a : TapeSymbol k l) :
    projectFO i (insertFOSymbol i c a) = a := by
  ext j
  · simp [projectFO, insertFOSymbol]
  · rfl

@[simp]
theorem insertFOSymbol_fst_same {k l : ℕ} (i : Fin (k + 1)) (c : Bool) (a : TapeSymbol k l) :
    (insertFOSymbol i c a).1 i = c := by
  simp [insertFOSymbol]

@[simp]
theorem insertFOSymbol_projectFO {k l : ℕ} (i : Fin (k + 1)) (a : TapeSymbol (k + 1) l) :
    insertFOSymbol i (a.1 i) (projectFO i a) = a := by
  ext j
  · refine Fin.succAboveCases i ?_ ?_ j
    · simp [insertFOSymbol]
    · intro j'
      simp [insertFOSymbol, projectFO]
  · rfl

/-- Unary encoding `0^n 1 0^ω` of a natural number `n` (`main.tex:275-278`). -/
def encodeNat (n : ℕ) : ωSequence Bool :=
  fun m ↦ decide (m = n)

/-- Indicator encoding of a predicate `P ⊆ ℕ` (`main.tex:280-283`). -/
noncomputable def encodePred (P : Set ℕ) : ωSequence Bool := by
  classical
  exact ωSequence.mk fun m ↦ decide (m ∈ P)

/-- Encoding `e(I)` of an interpretation `I` as an infinite word over `TapeSymbol k l`
(`main.tex:285-298`). -/
noncomputable def encodeInterp {k l : ℕ} (I : Interp k l) : ωSequence (TapeSymbol k l) :=
  fun m ↦ (fun i ↦ encodeNat (I.fo i) m, fun j ↦ encodePred (I.so j) m)

@[simp]
theorem encodeInterp_fo {k l : ℕ} (I : Interp k l) (m : ℕ) (i : Fin k) :
    (encodeInterp I m).1 i = decide (m = I.fo i) := by
  simp [encodeInterp, encodeNat]

theorem encodeInterp_so_eq_true_iff {k l : ℕ} (I : Interp k l) (m : ℕ) (j : Fin l) :
    (encodeInterp I m).2 j = true ↔ m ∈ I.so j := by
  classical
  simp [encodeInterp, encodePred]

/-- A word `w` is a valid encoding of an interpretation iff each first-order tape contains
exactly one `true` (`1`) symbol (`main.tex:293-295`). -/
def IsValidEncoding {k l : ℕ} (w : ωSequence (TapeSymbol k l)) : Prop :=
  ∀ i : Fin k, ∃! n : ℕ, (w n).1 i = true

/-- Unfolding lemma for `IsValidEncoding`. -/
theorem isValidEncoding_iff {k l : ℕ} {w : ωSequence (TapeSymbol k l)} :
    IsValidEncoding w ↔ ∀ i : Fin k, ∃! n : ℕ, (w n).1 i = true := by
  rfl

/-- The language `L_valid` of all valid encodings for `k` first-order and `l` second-order
variables (`main.tex:416-418`). -/
def validEncodingLang (k l : ℕ) : ωLanguage (TapeSymbol k l) :=
  ωLanguage.ofSet { w | IsValidEncoding w }

@[simp]
theorem mem_validEncodingLang_iff {k l : ℕ} {w : ωSequence (TapeSymbol k l)} :
    w ∈ validEncodingLang k l ↔ IsValidEncoding w := by
  rfl

/-- Every `encodeInterp I` is a valid encoding. -/
theorem encodeInterp_valid {k l : ℕ} (I : Interp k l) : IsValidEncoding (encodeInterp I) := by
  intro i
  refine ⟨I.fo i, ?_, ?_⟩
  · simp
  · intro m hm
    simpa using hm

/-- Decoding a valid encoding back into an `Interp k l`. -/
noncomputable def decodeInterp {k l : ℕ} (w : ωSequence (TapeSymbol k l))
    (hw : IsValidEncoding w) : Interp k l where
  fo i := (hw i).choose
  so j := { m | (w m).2 j = true }

/-- The decoded first-order value of `decodeInterp w hw` is the unique position with bit `true`. -/
theorem decodeInterp_fo_eq_iff {k l : ℕ} {w : ωSequence (TapeSymbol k l)}
    (hw : IsValidEncoding w) (i : Fin k) (n : ℕ) :
    (decodeInterp w hw).fo i = n ↔ (w n).1 i = true := by
  constructor
  · intro h
    rw [← h]
    exact (hw i).choose_spec.1
  · intro h
    exact ((hw i).choose_spec.2 n h).symm

/-- Membership in a decoded second-order predicate equals the corresponding bit on tape `j`. -/
@[simp]
theorem mem_decodeInterp_so_iff {k l : ℕ} {w : ωSequence (TapeSymbol k l)}
    (hw : IsValidEncoding w) (j : Fin l) (m : ℕ) :
    m ∈ (decodeInterp w hw).so j ↔ (w m).2 j = true := by
  rfl

/-- Decoding and re-encoding a valid encoding recovers the original word. -/
theorem encodeInterp_decodeInterp {k l : ℕ} {w : ωSequence (TapeSymbol k l)}
    (hw : IsValidEncoding w) : encodeInterp (decodeInterp w hw) = w := by
  ext m i
  · simp only [encodeInterp_fo, decodeInterp]
    have hspec := (hw i).choose_spec
    by_cases hm : m = (hw i).choose
    · subst hm
      simp [hspec.1]
    · simp only [hm, decide_false]
      cases hval : (w m).1 i
      · rfl
      · exact absurd (hspec.2 m hval) hm
  · classical
    simp only [encodeInterp, encodePred, decodeInterp, get_fun, mem_ofPred_eq]
    by_cases hb : (w m).2 i = true
    · simp [hb]
    · simp [hb]

/-- `encodeInterp` is injective. -/
theorem encodeInterp_injective {k l : ℕ} : Function.Injective (@encodeInterp k l) := by
  intro I₁ I₂ h
  ext i m
  · have hm := congrArg (fun w ↦ (w (I₁.fo i)).1 i) h
    simp only [encodeInterp_fo, decide_true] at hm
    exact decide_eq_true_eq.mp hm.symm
  · have hm := congrArg (fun w ↦ (w m).2 i = true) h
    simpa [encodeInterp_so_eq_true_iff] using hm

/-- A word is a valid encoding iff it is `encodeInterp I` for some interpretation `I`. -/
theorem isValidEncoding_iff_exists_encodeInterp {k l : ℕ} {w : ωSequence (TapeSymbol k l)} :
    IsValidEncoding w ↔ ∃ I : Interp k l, encodeInterp I = w :=
  ⟨fun hw ↦ ⟨decodeInterp w hw, encodeInterp_decodeInterp hw⟩,
   fun ⟨I, hI⟩ ↦ hI ▸ encodeInterp_valid I⟩

/-- Projecting out tape `i` from `e(I[x_i = n])` yields `e(I)`. -/
theorem map_projectFO_encodeInterp_insertFO {k l : ℕ} (I : Interp k l) (i : Fin (k + 1)) (n : ℕ) :
    (encodeInterp (I.insertFO i n)).map (projectFO i) = encodeInterp I := by
  ext m j
  · simp [projectFO]
  · simp [projectFO, encodeInterp]

/-- Projecting a valid encoding removes tape `i` and yields a valid encoding. -/
theorem IsValidEncoding.map_projectFO {k l : ℕ} {w : ωSequence (TapeSymbol (k + 1) l)}
    (hw : IsValidEncoding w) (i : Fin (k + 1)) : IsValidEncoding (w.map (projectFO i)) := by
  intro j
  exact hw (i.succAbove j)

/-- Lifting a valid encoding `w''` by placing a unique `1` on tape `i` at position `n`. -/
def liftValidAt {k l : ℕ} (i : Fin (k + 1)) (n : ℕ) (w'' : ωSequence (TapeSymbol k l)) :
    ωSequence (TapeSymbol (k + 1) l) :=
  fun m ↦ insertFOSymbol i (decide (m = n)) (w'' m)

@[simp]
theorem map_projectFO_liftValidAt {k l : ℕ} (i : Fin (k + 1)) (n : ℕ)
    (w'' : ωSequence (TapeSymbol k l)) :
    (liftValidAt i n w'').map (projectFO i) = w'' := by
  ext m <;> simp [liftValidAt]

@[simp]
theorem liftValidAt_encodeInterp {k l : ℕ} (I : Interp k l) (i : Fin (k + 1)) (n : ℕ) :
    liftValidAt i n (encodeInterp I) = encodeInterp (I.insertFO i n) := by
  ext m j
  · refine Fin.succAboveCases i ?_ ?_ j
    · simp [liftValidAt]
    · intro j'
      simp [liftValidAt, insertFOSymbol]
  · simp [liftValidAt, insertFOSymbol, encodeInterp]

end Encodings

section ModelLanguages

variable {ι : Type*}

/-- The `ω`-language `L_φ = { e(I) | I ⊨ φ }` of encodings of models of `φ`
(`main.tex:403-405`). -/
def modelLang (S : RelStructure ι) {k l : ℕ} (φ : Formula S.arity k l) :
    ωLanguage (TapeSymbol k l) :=
  ωLanguage.ofSet { w | ∃ I : Interp k l, φ.Satisfies S I ∧ encodeInterp I = w }

/-- Membership in `modelLang S φ`. -/
theorem mem_modelLang_iff (S : RelStructure ι) {k l : ℕ} (φ : Formula S.arity k l)
    {w : ωSequence (TapeSymbol k l)} :
    w ∈ modelLang S φ ↔ ∃ I : Interp k l, φ.Satisfies S I ∧ encodeInterp I = w := by
  rfl

/-- Membership of `encodeInterp I` in `modelLang S φ` is equivalent to `I ⊨ φ`. -/
theorem encodeInterp_mem_modelLang_iff (S : RelStructure ι) {k l : ℕ}
    (φ : Formula S.arity k l) (I : Interp k l) :
    encodeInterp I ∈ modelLang S φ ↔ φ.Satisfies S I := by
  constructor
  · rintro ⟨I', hsat, heq⟩
    exact encodeInterp_injective heq ▸ hsat
  · intro hsat
    exact ⟨I, hsat, rfl⟩

/-- Every model language consists solely of valid encodings. -/
theorem modelLang_le_validEncodingLang (S : RelStructure ι) {k l : ℕ}
    (φ : Formula S.arity k l) : modelLang S φ ≤ validEncodingLang k l := by
  rintro w ⟨I, -, rfl⟩
  exact mem_validEncodingLang_iff.mpr (encodeInterp_valid I)

/-- `L_⊤ = L_valid`. -/
theorem modelLang_top (S : RelStructure ι) (k l : ℕ) :
    modelLang S (.top : Formula S.arity k l) = validEncodingLang k l := by
  apply ωLanguage.mem_ext
  intro w
  rw [mem_modelLang_iff, mem_validEncodingLang_iff]
  constructor
  · rintro ⟨I, -, rfl⟩
    exact encodeInterp_valid I
  · intro hw
    exact ⟨decodeInterp w hw, trivial, encodeInterp_decodeInterp hw⟩

/-- `L_⊥ = ⊥`. -/
theorem modelLang_bot (S : RelStructure ι) (k l : ℕ) :
    modelLang S (.bot : Formula S.arity k l) = ⊥ := by
  apply ωLanguage.mem_ext
  intro w
  rw [mem_modelLang_iff]
  simp [Formula.Satisfies]

/-- `L_{φ₁ ∧ φ₂} = L_{φ₁} ∩ L_{φ₂}` (`main.tex:407-409`). -/
theorem modelLang_and (S : RelStructure ι) {k l : ℕ} (φ₁ φ₂ : Formula S.arity k l) :
    modelLang S (.and φ₁ φ₂) = modelLang S φ₁ ⊓ modelLang S φ₂ := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωLanguage.mem_inf, mem_modelLang_iff]
  constructor
  · rintro ⟨I, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨I, h1, rfl⟩, ⟨I, h2, rfl⟩⟩
  · rintro ⟨⟨I₁, h1, rfl⟩, ⟨I₂, h2, heq⟩⟩
    obtain rfl := encodeInterp_injective heq
    exact ⟨I₂, ⟨h1, h2⟩, rfl⟩

/-- `L_{φ₁ ∨ φ₂} = L_{φ₁} ∪ L_{φ₂}` (`main.tex:409-411`). -/
theorem modelLang_or (S : RelStructure ι) {k l : ℕ} (φ₁ φ₂ : Formula S.arity k l) :
    modelLang S (.or φ₁ φ₂) = modelLang S φ₁ ⊔ modelLang S φ₂ := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωLanguage.mem_sup, mem_modelLang_iff]
  constructor
  · rintro ⟨I, h1 | h2, rfl⟩
    · exact Or.inl ⟨I, h1, rfl⟩
    · exact Or.inr ⟨I, h2, rfl⟩
  · rintro (⟨I, h1, rfl⟩ | ⟨I, h2, rfl⟩)
    · exact ⟨I, Or.inl h1, rfl⟩
    · exact ⟨I, Or.inr h2, rfl⟩

/-- `L_{¬φ} = L_φᶜ ∩ L_valid` (`main.tex:414-417`). -/
theorem modelLang_not (S : RelStructure ι) {k l : ℕ} (φ : Formula S.arity k l) :
    modelLang S (.not φ) = (modelLang S φ)ᶜ ⊓ validEncodingLang k l := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωLanguage.mem_inf, ωLanguage.mem_compl, mem_modelLang_iff, mem_validEncodingLang_iff]
  constructor
  · rintro ⟨I, hnot, rfl⟩
    refine ⟨?_, encodeInterp_valid I⟩
    intro hmem
    exact hnot ((encodeInterp_mem_modelLang_iff S φ I).mp hmem)
  · rintro ⟨hnot, hw⟩
    refine ⟨decodeInterp w hw, ?_, encodeInterp_decodeInterp hw⟩
    intro hsat
    exact hnot ⟨decodeInterp w hw, hsat, encodeInterp_decodeInterp hw⟩

/-- `L_{∃ x_i φ} = Π_{≠ i}(L_φ)` (`main.tex:420-431`). -/
theorem modelLang_existsFO (S : RelStructure ι) {k l : ℕ} (i : Fin (k + 1))
    (φ : Formula S.arity (k + 1) l) :
    modelLang S (.existsFO i φ) = (modelLang S φ).map (projectFO i) := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωLanguage.map_def, ωLanguage.mem_def, mem_image]
  constructor
  · rintro ⟨I, ⟨n, hsat⟩, rfl⟩
    exact ⟨encodeInterp (I.insertFO i n), ⟨I.insertFO i n, hsat, rfl⟩,
      map_projectFO_encodeInterp_insertFO I i n⟩
  · rintro ⟨w', ⟨I', hsat, rfl⟩, rfl⟩
    refine ⟨I'.removeFO i, ⟨I'.fo i, ?_⟩, ?_⟩
    · simpa using hsat
    · have h := map_projectFO_encodeInterp_insertFO (I'.removeFO i) i (I'.fo i)
      simpa using h.symm

/-- `L_{∀ x_i φ} = (L_{∃ x_i ¬φ})ᶜ ∩ L_valid` (`main.tex:435-438`). -/
theorem modelLang_forallFO_compl (S : RelStructure ι) {k l : ℕ} (i : Fin (k + 1))
    (φ : Formula S.arity (k + 1) l) :
    modelLang S (.forallFO i φ) =
      (modelLang S (.existsFO i (.not φ)))ᶜ ⊓ validEncodingLang k l := by
  rw [← modelLang_not]
  apply ωLanguage.mem_ext
  intro w
  simp only [mem_modelLang_iff]
  constructor
  · rintro ⟨I, hall, rfl⟩
    exact ⟨I, fun ⟨n, hnot⟩ ↦ hnot (hall n), rfl⟩
  · rintro ⟨I, hnotex, rfl⟩
    refine ⟨I, fun n ↦ ?_, rfl⟩
    by_contra h
    exact hnotex ⟨n, h⟩

/-- The slice language `S_n = { e(I) | e(I[x_i = n]) ∈ L_φ }` (`main.tex:502-503`). -/
def modelSliceLang (S : RelStructure ι) {k l : ℕ} (i : Fin (k + 1))
    (φ : Formula S.arity (k + 1) l) (n : ℕ) : ωLanguage (TapeSymbol k l) :=
  ωLanguage.ofSet
    { w | ∃ I : Interp k l, encodeInterp (I.insertFO i n) ∈ modelLang S φ ∧ encodeInterp I = w }

/-- Membership in `modelSliceLang S i φ n`. -/
theorem mem_modelSliceLang_iff (S : RelStructure ι) {k l : ℕ} (i : Fin (k + 1))
    (φ : Formula S.arity (k + 1) l) (n : ℕ) {w : ωSequence (TapeSymbol k l)} :
    w ∈ modelSliceLang S i φ n ↔
      ∃ I : Interp k l, encodeInterp (I.insertFO i n) ∈ modelLang S φ ∧ encodeInterp I = w := by
  rfl

/-- `L_{∀ x_i φ} = ⋂_{n ∈ ℕ} S_n` (`main.tex:501-505`). -/
theorem modelLang_forallFO_eq_iInf (S : RelStructure ι) {k l : ℕ} (i : Fin (k + 1))
    (φ : Formula S.arity (k + 1) l) :
    modelLang S (.forallFO i φ) = ⨅ n : ℕ, modelSliceLang S i φ n := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωLanguage.mem_iInf, mem_modelLang_iff]
  constructor
  · rintro ⟨I, hall, rfl⟩ n
    exact ⟨I, (encodeInterp_mem_modelLang_iff S φ (I.insertFO i n)).mpr (hall n), rfl⟩
  · intro hall
    obtain ⟨I, _, rfl⟩ := hall 0
    refine ⟨I, fun n ↦ ?_, rfl⟩
    obtain ⟨I', hmem, heq⟩ := hall n
    obtain rfl := encodeInterp_injective heq
    exact (encodeInterp_mem_modelLang_iff S φ (I'.insertFO i n)).mp hmem

end ModelLanguages

section OmegaRegularity

/-- Image of an `ω`-regular language under a letter-to-letter map is `ω`-regular
(`main.tex:460-465`). -/
theorem omegaLanguage_isRegular_map {Symbol Symbol' : Type*} {p : ωLanguage Symbol}
    (hp : p.IsRegular) (f : Symbol → Symbol') : (p.map f).IsRegular := by
  obtain ⟨State, hfin, na, rfl⟩ := hp
  let na' : NA.Buchi State Symbol' := {
    Tr := fun s b t ↦ ∃ a, f a = b ∧ na.Tr s a t
    start := na.start
    accept := na.accept
  }
  refine ⟨State, hfin, na', ?_⟩
  apply ωLanguage.mem_ext
  intro ys
  simp only [ωLanguage.map_def, ωLanguage.mem_def, mem_image]
  constructor
  · rintro ⟨ss, ⟨h0, htr⟩, hacc⟩
    choose xs hfx hna using fun n ↦ htr n
    refine ⟨ωSequence.mk xs, ⟨ss, ⟨h0, hna⟩, hacc⟩, ?_⟩
    ext n
    exact hfx n
  · rintro ⟨xs, ⟨ss, ⟨h0, htr⟩, hacc⟩, rfl⟩
    exact ⟨ss, ⟨h0, fun n ↦ ⟨xs n, rfl, htr n⟩⟩, hacc⟩

/-- Helper: the language of words over `TapeSymbol k l` whose `i`-th FO tape has a unique `true`
is `ω`-regular. -/
private lemma singleFOValid_isRegular (k l : ℕ) (i : Fin k) :
    (ωLanguage.ofSet { w : ωSequence (TapeSymbol k l) | ∃! n, (w n).1 i = true }).IsRegular := by
  let na : NA.Buchi Bool (TapeSymbol k l) := {
    Tr := fun s a t ↦
      match s, t with
      | false, false => a.1 i = false
      | false, true => a.1 i = true
      | true, false => False
      | true, true => a.1 i = false
    start := {false}
    accept := {true}
  }
  refine ⟨Bool, inferInstance, na, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  simp only [ωLanguage.mem_def, mem_ofPred_eq]
  constructor
  · rintro ⟨ss, ⟨h0, htr⟩, hacc⟩
    have hss0 : ss 0 = false := h0
    have htrue_stays : ∀ m, ss m = true → ∀ r ≥ m, ss r = true ∧ (w r).1 i = false := by
      intro m hm r hr
      induction r, hr using Nat.le_induction with
      | base =>
        have hstep := htr m
        rw [hm] at hstep
        cases hnext : ss (m + 1)
        · simp [na, hnext] at hstep
        · rw [hnext] at hstep
          exact ⟨hm, hstep⟩
      | succ r hmr ih =>
        have hstep := htr r
        rw [ih.1] at hstep
        cases hnext : ss (r + 1)
        · simp [na, hnext] at hstep
        · have hstep' := htr (r + 1)
          rw [hnext] at hstep'
          cases hnext2 : ss (r + 2)
          · simp [na, hnext2] at hstep'
          · rw [hnext2] at hstep'
            exact ⟨rfl, hstep'⟩
    obtain ⟨m, hm⟩ := Frequently.exists hacc
    have hex : ∃ r, ss r = true := ⟨m, hm⟩
    classical
    let t := Nat.find hex
    have ht_true : ss t = true := Nat.find_spec hex
    have ht_pos : 0 < t := by
      by_contra h0'
      have ht0 : t = 0 := by omega
      rw [ht0, hss0] at ht_true
      simp at ht_true
    have hprev_false : ss (t - 1) = false := by
      have hlt : t - 1 < t := by omega
      have hne : ss (t - 1) ≠ true := Nat.find_min hex hlt
      cases h : ss (t - 1)
      · rfl
      · exact absurd h hne
    refine ⟨t - 1, ?_, ?_⟩
    · have hstep := htr (t - 1)
      rw [hprev_false, show t - 1 + 1 = t by omega, ht_true] at hstep
      exact hstep
    · intro n hn
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hn_false : ss n = false := by
          have := Nat.find_min hex (show n < t by omega)
          cases h : ss n <;> simp_all
        have hns_false : ss (n + 1) = false := by
          have := Nat.find_min hex (show n + 1 < t by omega)
          cases h : ss (n + 1) <;> simp_all
        have hstep := htr n
        rw [hn_false, hns_false] at hstep
        simp [na, hn] at hstep
      · have hge : t ≤ n := by omega
        have hfl := (htrue_stays t ht_true n hge).2
        rw [hn] at hfl
        simp at hfl
  · rintro ⟨n, hn, huniq⟩
    let ss : ωSequence Bool := ωSequence.mk fun m ↦ decide (n < m)
    refine ⟨ss, ⟨show ss 0 = false by simp [ss], fun m ↦ ?_⟩, ?_⟩
    · by_cases hm : m < n
      · have h1 : ss m = false := by simp [ss]; omega
        have h2 : ss (m + 1) = false := by simp [ss]; omega
        rw [h1, h2]
        change (w m).1 i = false
        cases hv : (w m).1 i
        · rfl
        · exact absurd (huniq m hv) (by omega)
      · by_cases hmeq : m = n
        · subst hmeq
          have h1 : ss m = false := by simp [ss]
          have h2 : ss (m + 1) = true := by simp [ss]
          rw [h1, h2]
          exact hn
        · have h1 : ss m = true := by simp [ss]; omega
          have h2 : ss (m + 1) = true := by simp [ss]; omega
          rw [h1, h2]
          change (w m).1 i = false
          cases hv : (w m).1 i
          · rfl
          · exact absurd (huniq m hv) (by omega)
    · rw [frequently_atTop]
      intro m
      refine ⟨max m (n + 1), le_max_left _ _, ?_⟩
      change decide (n < max m (n + 1)) = true
      simp only [decide_eq_true_eq]
      omega

/-- The language `L_valid` of valid encodings is `ω`-regular (`main.tex:418`). -/
theorem validEncodingLang_isRegular (k l : ℕ) : (validEncodingLang k l).IsRegular := by
  have heq : validEncodingLang k l =
      ⨅ i ∈ (Set.univ : Set (Fin k)),
        ωLanguage.ofSet { w : ωSequence (TapeSymbol k l) | ∃! n, (w n).1 i = true } := by
    apply ωLanguage.mem_ext
    intro w
    simp only [mem_validEncodingLang_iff, ωLanguage.mem_iInf, mem_univ, iInf_pos]
    rfl
  rw [heq]
  exact ωLanguage.IsRegular.iInf fun i _ ↦ singleFOValid_isRegular k l i

/-- Helper: the language of words where a pointwise predicate `P : TapeSymbol k l → Prop` holds
at every position is `ω`-regular. -/
private lemma always_isRegular {k l : ℕ} (P : TapeSymbol k l → Prop) :
    (ωLanguage.ofSet { w : ωSequence (TapeSymbol k l) | ∀ m, P (w m) }).IsRegular := by
  let na : NA.Buchi Unit (TapeSymbol k l) := {
    Tr := fun _ a _ ↦ P a
    start := {()}
    accept := {()}
  }
  refine ⟨Unit, inferInstance, na, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  simp only [ωLanguage.mem_def, mem_ofPred_eq]
  constructor
  · rintro ⟨ss, ⟨_, htr⟩, _⟩ m
    exact htr m
  · intro hall
    exact ⟨ωSequence.const (), ⟨rfl, fun m ↦ hall m⟩,
      frequently_atTop.mpr fun m ↦ ⟨m, le_rfl, rfl⟩⟩

/-- Model language of `x_i = x_j` is `ω`-regular (`main.tex:386`). -/
theorem modelLang_eqFO_isRegular {ι : Type*} (S : RelStructure ι) {k l : ℕ} (i j : Fin k) :
    (modelLang S (.eqFO i j : Formula S.arity k l)).IsRegular := by
  have heq : modelLang S (.eqFO i j : Formula S.arity k l) =
      ωLanguage.ofSet { w : ωSequence (TapeSymbol k l) | ∀ m, (w m).1 i = (w m).1 j } ⊓
        validEncodingLang k l := by
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.mem_inf, mem_modelLang_iff, mem_validEncodingLang_iff]
    constructor
    · rintro ⟨I, hij, rfl⟩
      refine ⟨fun m ↦ ?_, encodeInterp_valid I⟩
      simp only [Formula.Satisfies] at hij
      simp [hij]
    · rintro ⟨hall, hw⟩
      refine ⟨decodeInterp w hw, ?_, encodeInterp_decodeInterp hw⟩
      simp only [Formula.Satisfies, decodeInterp]
      change (hw i).choose = (hw j).choose
      have hall' : ∀ m, (w m).1 i = (w m).1 j := hall
      have hi : (w (hw i).choose).1 i = true := (hw i).choose_spec.1
      rw [hall'] at hi
      exact (hw j).choose_spec.2 _ hi
  rw [heq]
  exact (always_isRegular fun a : TapeSymbol k l ↦ a.1 i = a.1 j).inf
    (validEncodingLang_isRegular k l)

/-- Model language of `X_i = X_j` is `ω`-regular (`main.tex:387`). -/
theorem modelLang_eqSO_isRegular {ι : Type*} (S : RelStructure ι) {k l : ℕ} (i j : Fin l) :
    (modelLang S (.eqSO i j : Formula S.arity k l)).IsRegular := by
  have heq : modelLang S (.eqSO i j : Formula S.arity k l) =
      ωLanguage.ofSet { w : ωSequence (TapeSymbol k l) | ∀ m, (w m).2 i = (w m).2 j } ⊓
        validEncodingLang k l := by
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.mem_inf, mem_modelLang_iff, mem_validEncodingLang_iff]
    constructor
    · rintro ⟨I, hij, rfl⟩
      refine ⟨fun m ↦ ?_, encodeInterp_valid I⟩
      change I.so i = I.so j at hij
      simp [encodeInterp, hij]
    · rintro ⟨hall, hw⟩
      refine ⟨decodeInterp w hw, ?_, encodeInterp_decodeInterp hw⟩
      simp only [Formula.Satisfies, decodeInterp]
      ext m
      simp [hall m]
  rw [heq]
  exact (always_isRegular fun a : TapeSymbol k l ↦ a.2 i = a.2 j).inf
    (validEncodingLang_isRegular k l)

/-- Model language of `X_i(x_j)` is `ω`-regular (`main.tex:387`). -/
theorem modelLang_memSO_isRegular {ι : Type*} (S : RelStructure ι) {k l : ℕ}
    (i : Fin l) (j : Fin k) :
    (modelLang S (.memSO i j : Formula S.arity k l)).IsRegular := by
  have heq : modelLang S (.memSO i j : Formula S.arity k l) =
      ωLanguage.ofSet
        { w : ωSequence (TapeSymbol k l) | ∀ m, (w m).1 j = true → (w m).2 i = true } ⊓
        validEncodingLang k l := by
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.mem_inf, mem_modelLang_iff, mem_validEncodingLang_iff]
    constructor
    · rintro ⟨I, hmem, rfl⟩
      refine ⟨fun m hm ↦ ?_, encodeInterp_valid I⟩
      simp only [encodeInterp_fo, decide_eq_true_eq] at hm
      subst hm
      exact (encodeInterp_so_eq_true_iff I (I.fo j) i).mpr hmem
    · rintro ⟨hall, hw⟩
      refine ⟨decodeInterp w hw, ?_, encodeInterp_decodeInterp hw⟩
      exact hall _ (hw j).choose_spec.1
  rw [heq]
  exact (always_isRegular fun a : TapeSymbol k l ↦ a.1 j = true → a.2 i = true).inf
    (validEncodingLang_isRegular k l)

/-- If every atomic relation formula `R_r(x_{j_1}, …, x_{j_{α_r}})` has an `ω`-regular model
language, then every formula in the structure has an `ω`-regular model language
(`main.tex:384-439`). -/
theorem modelLang_isRegular {ι : Type*} (S : RelStructure ι)
    (hrel : ∀ {k l : ℕ} (r : ι) (args : Fin (S.arity r) → Fin k),
      (modelLang S (.rel r args : Formula S.arity k l)).IsRegular) :
    ∀ {k l : ℕ} (φ : Formula S.arity k l), (modelLang S φ).IsRegular
  | k, l, .top => by rw [modelLang_top]; exact validEncodingLang_isRegular k l
  | _, _, .bot => by rw [modelLang_bot]; exact ωLanguage.IsRegular.bot
  | _, _, .eqFO i j => modelLang_eqFO_isRegular S i j
  | _, _, .eqSO i j => modelLang_eqSO_isRegular S i j
  | _, _, .memSO i j => modelLang_memSO_isRegular S i j
  | _, _, .rel r args => hrel r args
  | _, _, .and φ₁ φ₂ => by
    rw [modelLang_and]
    exact (modelLang_isRegular S hrel φ₁).inf (modelLang_isRegular S hrel φ₂)
  | _, _, .or φ₁ φ₂ => by
    rw [modelLang_or]
    exact (modelLang_isRegular S hrel φ₁).sup (modelLang_isRegular S hrel φ₂)
  | k, l, .not φ => by
    rw [modelLang_not]
    exact (modelLang_isRegular S hrel φ).compl.inf (validEncodingLang_isRegular k l)
  | _, _, .existsFO i φ => by
    rw [modelLang_existsFO]
    exact omegaLanguage_isRegular_map (modelLang_isRegular S hrel φ) (projectFO i)
  | k, l, .forallFO i φ => by
    rw [modelLang_forallFO_compl]
    have hnot : (modelLang S (.not φ)).IsRegular := by
      rw [modelLang_not]
      exact (modelLang_isRegular S hrel φ).compl.inf (validEncodingLang_isRegular (k + 1) l)
    have hex : (modelLang S (.existsFO i (.not φ))).IsRegular := by
      rw [modelLang_existsFO]
      exact omegaLanguage_isRegular_map hnot (projectFO i)
    exact hex.compl.inf (validEncodingLang_isRegular k l)

/-- The first-order structure `(ℕ, <)` (`main.tex:392, 1207`). -/
@[expose] def ltStructure : RelStructure Unit where
  arity _ := 2
  arity_pos _ := by omega
  rel _ := { f | f 0 < f 1 }

theorem ltStructure_rel_iff (f : Fin 2 → ℕ) : f ∈ ltStructure.rel () ↔ f 0 < f 1 := Iff.rfl

theorem satisfies_ltStructure_rel {k l : ℕ} (I : Interp k l) (args : Fin 2 → Fin k) :
    (Formula.rel () args : Formula ltStructure.arity k l).Satisfies ltStructure I ↔
      I.fo (args 0) < I.fo (args 1) :=
  Iff.rfl

/-- The first-order structure `(ℕ, succ)` with successor relation `x₂ = x₁ + 1`
(`main.tex:392`). -/
@[expose] def succStructure : RelStructure Unit where
  arity _ := 2
  arity_pos _ := by omega
  rel _ := { f | f 1 = f 0 + 1 }

theorem succStructure_rel_iff (f : Fin 2 → ℕ) : f ∈ succStructure.rel () ↔ f 1 = f 0 + 1 :=
  Iff.rfl

theorem satisfies_succStructure_rel {k l : ℕ} (I : Interp k l) (args : Fin 2 → Fin k) :
    (Formula.rel () args : Formula succStructure.arity k l).Satisfies succStructure I ↔
      I.fo (args 1) = I.fo (args 0) + 1 :=
  Iff.rfl

/-- The order relation `x_i < x_j` has an `ω`-regular model language (`main.tex:392`). -/
theorem ltStructure_rel_isRegular {k l : ℕ} (args : Fin 2 → Fin k) :
    (modelLang ltStructure (.rel () args : Formula ltStructure.arity k l)).IsRegular := by
  let a := args 0
  let b := args 1
  let na : NA.Buchi (Fin 3) (TapeSymbol k l) := {
    Tr := fun s c t ↦
      match s.1, t.1 with
      | 0, 0 => c.1 a = false ∧ c.1 b = false
      | 0, 1 => c.1 a = true ∧ c.1 b = false
      | 1, 1 => c.1 b = false
      | 1, 2 => c.1 b = true
      | 2, 2 => True
      | _, _ => False
    start := {0}
    accept := {2}
  }
  have heq : modelLang ltStructure (.rel () args : Formula ltStructure.arity k l) =
      ωAcceptor.language na ⊓ validEncodingLang k l := by
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.mem_inf, ωAcceptor.mem_language, mem_modelLang_iff,
      mem_validEncodingLang_iff]
    constructor
    · rintro ⟨I, hlt, rfl⟩
      have hlt' : I.fo a < I.fo b := hlt
      refine ⟨?_, encodeInterp_valid I⟩
      let ss : ωSequence (Fin 3) := ωSequence.mk fun m ↦
        if m ≤ I.fo a then (0 : Fin 3) else if m ≤ I.fo b then 1 else 2
      refine ⟨ss, ⟨show ss 0 = 0 by simp [ss], fun m ↦ ?_⟩, ?_⟩
      · have hss_eq : ∀ n,
            (n ≤ I.fo a → ss n = 0) ∧
            (I.fo a < n → n ≤ I.fo b → ss n = 1) ∧
            (I.fo b < n → ss n = 2) := by
          intro n
          refine ⟨fun h ↦ ?_, fun h1 h2 ↦ ?_, fun h ↦ ?_⟩
          · simp only [ss, get_fun]; split_ifs; rfl
          · simp only [ss, get_fun]; split_ifs <;> omega
          · simp only [ss, get_fun]; split_ifs <;> omega
        by_cases h1 : m < I.fo a
        · rw [(hss_eq m).1 (by omega), (hss_eq (m + 1)).1 (by omega)]
          simp [na]; omega
        · by_cases h2 : m = I.fo a
          · rw [(hss_eq m).1 (by omega), (hss_eq (m + 1)).2.1 (by omega) (by omega)]
            simp [na]; omega
          · by_cases h3 : m < I.fo b
            · rw [(hss_eq m).2.1 (by omega) (by omega),
                (hss_eq (m + 1)).2.1 (by omega) (by omega)]
              simp [na]; omega
            · by_cases h4 : m = I.fo b
              · rw [(hss_eq m).2.1 (by omega) (by omega), (hss_eq (m + 1)).2.2 (by omega)]
                simp [na, h4]
              · rw [(hss_eq m).2.2 (by omega), (hss_eq (m + 1)).2.2 (by omega)]
                trivial
      · rw [frequently_atTop]
        intro m
        refine ⟨max m (I.fo b + 1), le_max_left _ _, ?_⟩
        change (if max m (I.fo b + 1) ≤ I.fo a then (0 : Fin 3)
          else if max m (I.fo b + 1) ≤ I.fo b then 1 else 2) = 2
        have hnot1 : ¬ max m (I.fo b + 1) ≤ I.fo a := by omega
        have hnot2 : ¬ max m (I.fo b + 1) ≤ I.fo b := by omega
        simp [hnot1, hnot2]
    · rintro ⟨⟨ss, ⟨h0, htr⟩, hacc⟩, hw⟩
      refine ⟨decodeInterp w hw, ?_, encodeInterp_decodeInterp hw⟩
      change (hw a).choose < (hw b).choose
      have hss0 : ss 0 = 0 := h0
      have hmono : ∀ m, (ss m).1 ≤ (ss (m + 1)).1 := by
        intro m
        have hstep := htr m
        rcases h1 : ss m with ⟨s1, hs1⟩
        rcases h2 : ss (m + 1) with ⟨s2, hs2⟩
        rw [h1, h2] at hstep
        dsimp only [na] at hstep ⊢
        match s1, s2 with
        | 0, 0 | 0, 1 | 1, 1 | 1, 2 | 2, 2 => omega
        | 0, 2 | 1, 0 | 2, 0 | 2, 1 => exact False.elim hstep
      have hle_mono : Monotone (fun m ↦ (ss m).1) := monotone_nat_of_le_succ hmono
      obtain ⟨m2, hm2⟩ := Frequently.exists hacc
      have hm2' : (ss m2).1 = 2 := congrArg Fin.val hm2
      classical
      have hex1 : ∃ m, 1 ≤ (ss m).1 := ⟨m2, by omega⟩
      have hex2 : ∃ m, 2 ≤ (ss m).1 := ⟨m2, by omega⟩
      let t1 := Nat.find hex1
      let t2 := Nat.find hex2
      have ht1_ge : 1 ≤ (ss t1).1 := Nat.find_spec hex1
      have ht2_ge : 2 ≤ (ss t2).1 := Nat.find_spec hex2
      have ht1_pos : 0 < t1 := by
        by_contra h0'
        have ht0 : t1 = 0 := by omega
        rw [ht0, hss0] at ht1_ge
        simp at ht1_ge
      have ht1_prev : (ss (t1 - 1)).1 = 0 := by
        have := Nat.find_min hex1 (show t1 - 1 < t1 by omega)
        omega
      have ht1_step := htr (t1 - 1)
      have ht1_val : (ss t1).1 = 1 ∧ (w (t1 - 1)).1 a = true := by
        have hsucc : t1 - 1 + 1 = t1 := by omega
        rw [hsucc] at ht1_step
        rcases h1 : ss (t1 - 1) with ⟨s1, hs1⟩
        rcases h2 : ss t1 with ⟨s2, hs2⟩
        rw [h1] at ht1_prev
        rw [h2] at ht1_ge
        rw [h1, h2] at ht1_step
        dsimp only [na] at ht1_step ht1_prev ht1_ge ⊢
        match s1, s2 with
        | 0, 1 => exact ⟨rfl, ht1_step.1⟩
        | 0, 2 => exact False.elim ht1_step
        | 0, 0 | 1, _ | 2, _ => omega
      have ht1_lt_t2 : t1 < t2 := by
        by_contra hge
        push Not at hge
        have : 2 ≤ (ss t1).1 := le_trans ht2_ge (hle_mono hge)
        omega
      have ht2_prev : (ss (t2 - 1)).1 = 1 := by
        have hlt := Nat.find_min hex2 (show t2 - 1 < t2 by omega)
        have hge : 1 ≤ (ss (t2 - 1)).1 :=
          le_trans ht1_ge (hle_mono (show t1 ≤ t2 - 1 by omega))
        omega
      have ht2_step := htr (t2 - 1)
      have ht2_b : (w (t2 - 1)).1 b = true := by
        have hsucc : t2 - 1 + 1 = t2 := by omega
        rw [hsucc] at ht2_step
        rcases h1 : ss (t2 - 1) with ⟨s1, hs1⟩
        rcases h2 : ss t2 with ⟨s2, hs2⟩
        rw [h1] at ht2_prev
        rw [h2] at ht2_ge
        rw [h1, h2] at ht2_step
        dsimp only [na] at ht2_step ht2_prev ht2_ge ⊢
        match s1, s2 with
        | 1, 2 => exact ht2_step
        | 0, _ | 1, 0 | 1, 1 | 2, _ => omega
      have ha_eq : t1 - 1 = (hw a).choose := (hw a).choose_spec.2 _ ht1_val.2
      have hb_eq : t2 - 1 = (hw b).choose := (hw b).choose_spec.2 _ ht2_b
      omega
  rw [heq]
  exact ωLanguage.IsRegular.inf ⟨Fin 3, inferInstance, na, rfl⟩ (validEncodingLang_isRegular k l)

/-- Every formula over `(ℕ, <)` with unary predicates has an `ω`-regular model language
(`main.tex:392, 1207`). -/
theorem ltStructure_modelLang_isRegular {k l : ℕ} (φ : Formula ltStructure.arity k l) :
    (modelLang ltStructure φ).IsRegular :=
  modelLang_isRegular ltStructure (fun _ args ↦ ltStructure_rel_isRegular args) φ

end OmegaRegularity

end Papers.arxiv_2306_04210
