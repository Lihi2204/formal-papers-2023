module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Rincon Galeana, Ulrich Schmid,
   "Network Abstractions for Characterizing Communication Requirements in Asynchronous
   Distributed Systems", arXiv:2310.12615, https://arxiv.org/abs/2310.12615. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Modal.Basic
public import Cslib.Logics.Modal.Semantics
public import Cslib.Logics.Modal.Unary.Basic
public import Cslib.Foundations.Semantics.Frame.Basic
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2310_12615.FiringRebelsWithRelay
public import Papers.arxiv_2310_12615.RelayImpossibility

/-!
# Temporal Epistemic Logic for Byzantine Agents (Section 4)

Formalization of Section 4 (`main.tex:613-685`) on top of `Cslib.Logics.Modal` and
`Cslib.Foundations.Semantics.Frame`:

- Temporal-epistemic modal language with knowledge `K_a`, defeasible belief `B_a`, Fruzsa et al.
  hope `H_a`, hope chains `H_σ`, and temporal modalities `◇`, `□` (`main.tex:619-629`).
- `ByzantineInterpretedSystem` mapped to `Cslib.Frame.ofRelations` and `Cslib.Logic.Modal.Model`,
  with S5 epistemic axioms, S4 temporal axioms, factivity on correct agents, and the
  Schlögl–Schmid belief-gain theorem (`believes_of_disjoint_hopeChains`, `main.tex:627`).
- Quantifier-free `Cslib.Logic.Modal.Proposition` encodings of Formulas (1)–(6)
  (`main.tex:641-680`) and their exact semantic characterizations.
- Genuine full-information flooding protocol `floodProto` (`AsyncProtocol`) and its induced
  `ByzantineInterpretedSystem` `floodSystem`, proving chain-to-hope soundness and belief gain
  from `(2f + 1)`-strongly vertex-connected dynamic network abstractions.
- Sufficiency of the graph conditions corresponding to Formulas (3) and (6) (`main.tex:682-684`),
  together with Case-2 refutations of the necessity of Formula (6):
  1. Literal Formula (6) (`S(B, a) ⊆ P \ (B ∪ {a})`, `main.tex:661, 671, 677`) is unsatisfiable on
     every system with `|P| ≤ 3f + 1`, refuting necessity even on `K_4` with `f = 1` where
     Algorithm 2 (`algFRR`) solves Firing Rebels with Relay.
  2. Even after repairing `S(B, a)` to `P \ {a}`, the corresponding co-root condition still fails
     on `counterexampleSystem8` (`Fin 8, f = 2`), where `mengerFRR 2` solves Firing Rebels with
     Relay (`not_epistemic_coroot_necessary`).
-/

public section

namespace Papers.arxiv_2310_12615

open Cslib Cslib.Logic Cslib.Logic.Modal
open scoped Finset Cslib.Logic Cslib.Logic.InferenceSystem Cslib.Logic.Modal
  Cslib.Logic.Modal.Satisfies

universe u v w

/-! ### Temporal-epistemic modal signature, syntax, and semantics -/

section ModalLanguage

/-- Modal operator signature for temporal-epistemic logic over process set `P`: `none` is the
temporal future modality (`◇`/`□`) and `some a` is agent `a`'s epistemic modality (`K_a`). -/
abbrev epistemicSig (P : Type u) : PFunctor.{u, 0} :=
  PFunctor.linear.{u, 0} (Option P)

/-- Atomic propositions for Byzantine temporal-epistemic logic (`main.tex:623-627`):
process correctness `correct_a`, the event proposition `START`, and arbitrary base atoms. -/
inductive EpistemicAtom (P : Type u) (Atom : Type v) where
  /-- Process `a` is correct in the current run (`correct_a`). -/
  | correct (a : P)
  /-- A `START` event has occurred in the run (`START`). -/
  | start
  /-- An arbitrary base atomic proposition. -/
  | base (p : Atom)

/-- Temporal-epistemic formulas built directly as `Cslib.Logic.Modal.Proposition`s over
`epistemicSig P` and `EpistemicAtom P Atom`. -/
abbrev EpistemicFormula (P : Type u) (Atom : Type v) :=
  Proposition (epistemicSig P) (EpistemicAtom P Atom)

variable {P : Type u} {Atom : Type v}

/-- Atomic proposition `correct_a` stating that process `a` is correct (`main.tex:623`). -/
def correctAtom (a : P) : EpistemicFormula P Atom :=
  .atom (.correct a)

/-- Atomic proposition `START` stating that a `START` event occurred (`main.tex:627`). -/
def startAtom : EpistemicFormula P Atom :=
  .atom .start

/-- Epistemic knowledge modality `K_a φ` (`main.tex:621`). -/
def knows (a : P) (φ : EpistemicFormula P Atom) : EpistemicFormula P Atom :=
  d[some a]φ

/-- Defeasible belief modality `B_a φ := K_a (correct_a → φ)` (`main.tex:623`). -/
def believes (a : P) (φ : EpistemicFormula P Atom) : EpistemicFormula P Atom :=
  knows a (correctAtom a → φ)

/-- Hope modality `H_a φ := correct_a → B_a φ` of Fruzsa et al. (`main.tex:625`). -/
def hopes (a : P) (φ : EpistemicFormula P Atom) : EpistemicFormula P Atom :=
  correctAtom a → believes a φ

/-- Temporal eventuality modality `◇ φ` (`main.tex:629`). -/
def eventually (φ : EpistemicFormula P Atom) : EpistemicFormula P Atom :=
  d⟨none⟩φ

/-- Temporal invariance modality `□ φ` (`main.tex:629`). -/
def always (φ : EpistemicFormula P Atom) : EpistemicFormula P Atom :=
  d[none]φ

/-- Iterated hope chain `H_σ φ` along an agent list `σ` listed outermost-first
(`H_[a, b] φ = H_a (H_b φ)`, `main.tex:627`). -/
def hopeChain (σ : List P) (φ : EpistemicFormula P Atom) : EpistemicFormula P Atom :=
  σ.foldr hopes φ

@[simp]
theorem hopeChain_nil (φ : EpistemicFormula P Atom) :
    hopeChain ([] : List P) φ = φ := by
  rfl

@[simp]
theorem hopeChain_cons (a : P) (σ : List P) (φ : EpistemicFormula P Atom) :
    hopeChain (a :: σ) φ = hopes a (hopeChain σ φ) := by
  rfl

/-- A Byzantine temporal-epistemic interpreted system (`main.tex:619-629`): global worlds are
run-time pairs `(r, t) : Run × ℕ`, each agent `a` observes `localView r t a`, `isCorrect r a`
records process correctness, and `startOccurred r t` records whether `START` occurred by `t`. -/
@[ext]
structure ByzantineInterpretedSystem (P : Type u) (Atom : Type v) (Run : Type w) (View : Type w)
    where
  /-- Local view of agent `a` in run `r` at time `t`, inducing equivalence relation `R_a`. -/
  localView : Run → ℕ → P → View
  /-- Correctness predicate `correct_a` in run `r`. -/
  isCorrect : Run → P → Prop
  /-- Whether a `START` event has occurred in run `r` by time `t`. -/
  startOccurred : Run → ℕ → Prop
  /-- Valuation of additional base atoms at `(r, t)`. -/
  baseVal : Run → ℕ → Atom → Prop

namespace ByzantineInterpretedSystem

variable {Run : Type w} {View : Type w}

/-- Accessibility relation for `epistemicSig P`: `none` is temporal future (`r₁ = r₂ ∧ t₁ ≤ t₂`)
and `some a` is epistemic indistinguishability (`localView r₁ t₁ a = localView r₂ t₂ a`). -/
def access (sys : ByzantineInterpretedSystem P Atom Run View) :
    Option P → (Run × ℕ) → (Run × ℕ) → Prop
  | none, w₁, w₂ => w₁.1 = w₂.1 ∧ w₁.2 ≤ w₂.2
  | some a, w₁, w₂ => sys.localView w₁.1 w₁.2 a = sys.localView w₂.1 w₂.2 a

/-- Modal frame induced by `sys` via `Cslib.Frame.ofRelations`. -/
def toFrame (sys : ByzantineInterpretedSystem P Atom Run View) :
    Frame (Run × ℕ) (epistemicSig P) :=
  Frame.ofRelations sys.access

/-- Atomic valuation of `sys` on `EpistemicAtom P Atom`. -/
def val (sys : ByzantineInterpretedSystem P Atom Run View) (w : Run × ℕ) :
    EpistemicAtom P Atom → Prop
  | .correct a => sys.isCorrect w.1 a
  | .start => sys.startOccurred w.1 w.2
  | .base p => sys.baseVal w.1 w.2 p

/-- Kripke model `Cslib.Logic.Modal.Model` induced by `sys`. -/
def toModel (sys : ByzantineInterpretedSystem P Atom Run View) :
    Model (Run × ℕ) (epistemicSig P) (EpistemicAtom P Atom) where
  toFrame := sys.toFrame
  v := sys.val

theorem access_none_iff (sys : ByzantineInterpretedSystem P Atom Run View) (w₁ w₂ : Run × ℕ) :
    sys.access none w₁ w₂ ↔ w₁.1 = w₂.1 ∧ w₁.2 ≤ w₂.2 := by
  rfl

theorem access_some_iff (sys : ByzantineInterpretedSystem P Atom Run View) (a : P)
    (w₁ w₂ : Run × ℕ) :
    sys.access (some a) w₁ w₂ ↔ sys.localView w₁.1 w₁.2 a = sys.localView w₂.1 w₂.2 a := by
  rfl

theorem access_some_equivalence (sys : ByzantineInterpretedSystem P Atom Run View) (a : P) :
    Equivalence (sys.access (some a)) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem satisfies_correctAtom_iff (sys : ByzantineInterpretedSystem P Atom Run View)
    (w : Run × ℕ) (a : P) :
    Satisfies sys.toModel w (correctAtom a) ↔ sys.isCorrect w.1 a := by
  rfl

theorem satisfies_startAtom_iff (sys : ByzantineInterpretedSystem P Atom Run View)
    (w : Run × ℕ) :
    Satisfies sys.toModel w startAtom ↔ sys.startOccurred w.1 w.2 := by
  rfl

theorem satisfies_knows_iff (sys : ByzantineInterpretedSystem P Atom Run View)
    (w : Run × ℕ) (a : P) (φ : EpistemicFormula P Atom) :
    Satisfies sys.toModel w (knows a φ) ↔
      ∀ w', sys.localView w.1 w.2 a = sys.localView w'.1 w'.2 a →
        Satisfies sys.toModel w' φ := by
  change ⇓Modal[sys.toModel, w ⊨ d[some a]φ] ↔ _
  rw [Satisfies.dynBox_iff_forall]
  rfl

theorem satisfies_believes_iff (sys : ByzantineInterpretedSystem P Atom Run View)
    (w : Run × ℕ) (a : P) (φ : EpistemicFormula P Atom) :
    Satisfies sys.toModel w (believes a φ) ↔
      ∀ w', sys.localView w.1 w.2 a = sys.localView w'.1 w'.2 a →
        sys.isCorrect w'.1 a → Satisfies sys.toModel w' φ := by
  rw [believes, satisfies_knows_iff]
  refine forall_congr' fun w' ↦ imp_congr_right fun _ ↦ ?_
  change ⇓Modal[sys.toModel, w' ⊨ correctAtom a → φ] ↔ _
  rw [Satisfies.imp_iff_imp]
  rfl

theorem satisfies_hopes_iff (sys : ByzantineInterpretedSystem P Atom Run View)
    (w : Run × ℕ) (a : P) (φ : EpistemicFormula P Atom) :
    Satisfies sys.toModel w (hopes a φ) ↔
      sys.isCorrect w.1 a → Satisfies sys.toModel w (believes a φ) := by
  change ⇓Modal[sys.toModel, w ⊨ correctAtom a → believes a φ] ↔ _
  rw [Satisfies.imp_iff_imp]
  rfl

theorem satisfies_eventually_iff (sys : ByzantineInterpretedSystem P Atom Run View)
    (r : Run) (t : ℕ) (φ : EpistemicFormula P Atom) :
    Satisfies sys.toModel (r, t) (eventually φ) ↔
      ∃ t' ≥ t, Satisfies sys.toModel (r, t') φ := by
  change ⇓Modal[sys.toModel, (r, t) ⊨ d⟨none⟩φ] ↔ _
  rw [Satisfies.dynDiamond_iff_exists]
  constructor
  · rintro ⟨⟨r', t'⟩, ⟨rfl, ht⟩, hφ⟩
    exact ⟨t', ht, hφ⟩
  · rintro ⟨t', ht, hφ⟩
    exact ⟨(r, t'), ⟨rfl, ht⟩, hφ⟩

theorem satisfies_always_iff (sys : ByzantineInterpretedSystem P Atom Run View)
    (r : Run) (t : ℕ) (φ : EpistemicFormula P Atom) :
    Satisfies sys.toModel (r, t) (always φ) ↔
      ∀ t' ≥ t, Satisfies sys.toModel (r, t') φ := by
  change ⇓Modal[sys.toModel, (r, t) ⊨ d[none]φ] ↔ _
  rw [Satisfies.dynBox_iff_forall]
  constructor
  · intro h t' ht
    exact h (r, t') ⟨rfl, ht⟩
  · rintro h ⟨r', t'⟩ ⟨rfl, ht⟩
    exact h t' ht

/-- S5 Truth axiom (T) for `K_a`: if `a` knows `φ`, then `φ` holds. -/
theorem knows_t (sys : ByzantineInterpretedSystem P Atom Run View)
    (w : Run × ℕ) (a : P) (φ : EpistemicFormula P Atom)
    (h : Satisfies sys.toModel w (knows a φ)) :
    Satisfies sys.toModel w φ :=
  (satisfies_knows_iff sys w a φ).mp h w rfl

/-- S5 Positive introspection (4) for `K_a`: `K_a φ → K_a (K_a φ)`. -/
theorem knows_4 (sys : ByzantineInterpretedSystem P Atom Run View)
    (w : Run × ℕ) (a : P) (φ : EpistemicFormula P Atom)
    (h : Satisfies sys.toModel w (knows a φ)) :
    Satisfies sys.toModel w (knows a (knows a φ)) := by
  rw [satisfies_knows_iff]
  intro w₁ h₁
  rw [satisfies_knows_iff]
  intro w₂ h₂
  exact (satisfies_knows_iff sys w a φ).mp h w₂ (h₁.trans h₂)

/-- S5 Negative introspection (5) for `K_a`: `¬ K_a φ → K_a (¬ K_a φ)`. -/
theorem knows_5 (sys : ByzantineInterpretedSystem P Atom Run View)
    (w : Run × ℕ) (a : P) (φ : EpistemicFormula P Atom)
    (h : ¬ Satisfies sys.toModel w (knows a φ)) :
    Satisfies sys.toModel w (knows a (¬ knows a φ)) := by
  rw [satisfies_knows_iff]
  intro w₁ h₁ hkw₁
  apply h
  rw [satisfies_knows_iff]
  intro w₂ h₂
  exact (satisfies_knows_iff sys w₁ a φ).mp hkw₁ w₂ (h₁.symm.trans h₂)

/-- S4 reflexivity (T) for `□`: `□ φ → φ`. -/
theorem always_t (sys : ByzantineInterpretedSystem P Atom Run View)
    (r : Run) (t : ℕ) (φ : EpistemicFormula P Atom)
    (h : Satisfies sys.toModel (r, t) (always φ)) :
    Satisfies sys.toModel (r, t) φ :=
  (satisfies_always_iff sys r t φ).mp h t (le_refl t)

/-- S4 transitivity (4) for `□`: `□ φ → □ (□ φ)`. -/
theorem always_4 (sys : ByzantineInterpretedSystem P Atom Run View)
    (r : Run) (t : ℕ) (φ : EpistemicFormula P Atom)
    (h : Satisfies sys.toModel (r, t) (always φ)) :
    Satisfies sys.toModel (r, t) (always (always φ)) := by
  rw [satisfies_always_iff]
  intro t₁ ht₁
  rw [satisfies_always_iff]
  intro t₂ ht₂
  exact (satisfies_always_iff sys r t φ).mp h t₂ (ht₁.trans ht₂)

/-- Belief is factive at correct agents: if `a` is correct and believes `φ`, then `φ` holds. -/
theorem satisfies_of_believes (sys : ByzantineInterpretedSystem P Atom Run View)
    (w : Run × ℕ) (a : P) (φ : EpistemicFormula P Atom)
    (hc : sys.isCorrect w.1 a) (hb : Satisfies sys.toModel w (believes a φ)) :
    Satisfies sys.toModel w φ :=
  (satisfies_believes_iff sys w a φ).mp hb w rfl hc

/-- Hope is factive at correct agents: if `a` is correct and hopes `φ`, then `φ` holds. -/
theorem satisfies_of_hopes (sys : ByzantineInterpretedSystem P Atom Run View)
    (w : Run × ℕ) (a : P) (φ : EpistemicFormula P Atom)
    (hc : sys.isCorrect w.1 a) (hh : Satisfies sys.toModel w (hopes a φ)) :
    Satisfies sys.toModel w φ :=
  satisfies_of_believes sys w a φ hc ((satisfies_hopes_iff sys w a φ).mp hh hc)

/-- Along an all-correct chain `σ`, `H_σ φ` implies `φ`. -/
theorem satisfies_of_hopeChain (sys : ByzantineInterpretedSystem P Atom Run View)
    (w : Run × ℕ) (σ : List P) (φ : EpistemicFormula P Atom)
    (hc : ∀ a ∈ σ, sys.isCorrect w.1 a)
    (hh : Satisfies sys.toModel w (hopeChain σ φ)) :
    Satisfies sys.toModel w φ := by
  induction σ with
  | nil => exact hh
  | cons a rest ih =>
    rw [hopeChain_cons] at hh
    exact ih (fun x hx ↦ hc x (List.mem_cons_of_mem a hx))
      (satisfies_of_hopes sys w a (hopeChain rest φ) (hc a List.mem_cons_self) hh)

/-- **Schlögl–Schmid Belief-Gain Theorem (`main.tex:627`)**:
In a Byzantine interpreted system with at most `f` faulty processes per run, if agent `v` believes
`f + 1` pairwise vertex-disjoint hope chains `H_{σ_i} φ`, then `v` acquires belief `B_v φ`. -/
theorem believes_of_disjoint_hopeChains [Finite P]
    (sys : ByzantineInterpretedSystem P Atom Run View) (f : ℕ)
    (hfault : ∀ r : Run, ({a : P | ¬ sys.isCorrect r a} : Set P).ncard ≤ f)
    {ι : Type*} (I : Finset ι) (hI : f + 1 ≤ #I)
    (σ : ι → List P)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x, x ∈ σ i → x ∉ σ j)
    (w : Run × ℕ) (v : P) (φ : EpistemicFormula P Atom)
    (hbel : ∀ i ∈ I, Satisfies sys.toModel w (believes v (hopeChain (σ i) φ))) :
    Satisfies sys.toModel w (believes v φ) := by
  classical
  have := Fintype.ofFinite P
  rw [satisfies_believes_iff]
  intro w' hview hv'
  by_contra hnotφ
  have hhit : ∀ i ∈ I, ∃ x ∈ σ i, ¬ sys.isCorrect w'.1 x := by
    intro i hi
    by_contra hall
    push Not at hall
    have hhi := (satisfies_believes_iff sys w v (hopeChain (σ i) φ)).mp (hbel i hi) w' hview hv'
    exact hnotφ (satisfies_of_hopeChain sys w' (σ i) φ hall hhi)
  choose bad hbad_mem hbad_fault using hhit
  let faulty : Finset P := Finset.univ.filter fun a : P ↦ ¬ sys.isCorrect w'.1 a
  have hmaps : ∀ (i : ι) (hi : i ∈ I), bad i hi ∈ faulty := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_fault i hi⟩
  have hinj : Set.InjOn (fun i : {i // i ∈ I} ↦ bad i.1 i.2) Set.univ := by
    intro ⟨i, hi⟩ _ ⟨j, hj⟩ _ heq
    by_contra hne
    have hij : i ≠ j := fun h ↦ hne (Subtype.ext h)
    have hbad_eq : bad i hi = bad j hj := heq
    exact hdisj i hi j hj hij (bad i hi) (hbad_mem i hi) (hbad_eq ▸ hbad_mem j hj)
  have hcard_le : #I ≤ #faulty := by
    have h1 : Fintype.card {i // i ∈ I} ≤ #faulty := by
      have hsub : (Finset.univ.image fun i : {i // i ∈ I} ↦ bad i.1 i.2) ⊆ faulty := by
        intro x hx
        obtain ⟨⟨i, hi⟩, -, rfl⟩ := Finset.mem_image.mp hx
        exact hmaps i hi
      calc Fintype.card {i // i ∈ I}
          = #(Finset.univ : Finset {i // i ∈ I}) := (Finset.card_univ).symm
        _ = #(Finset.univ.image fun i : {i // i ∈ I} ↦ bad i.1 i.2) :=
            (Finset.card_image_of_injOn (fun a _ b _ h ↦ hinj trivial trivial h)).symm
        _ ≤ #faulty := Finset.card_le_card hsub
    simpa [Fintype.card_coe] using h1
  have hle_f : #faulty ≤ f := by
    have hset : (faulty : Set P) = {a : P | ¬ sys.isCorrect w'.1 a} := by
      ext a; simp [faulty]
    have hnc := hfault w'.1
    rw [← hset, Set.ncard_coe_finset] at hnc
    exact hnc
  omega

end ByzantineInterpretedSystem

end ModalLanguage

/-! ### Formulas (1)–(6) of Section 4 (`main.tex:633-681`) -/

section Formulas

variable {P : Type u} {Atom : Type v}

/-- On a finite process set `P`, the set of lists of length `≤ N` is finite. -/
private theorem finite_lists_length_le [Finite P] (N : ℕ) :
    {l : List P | l.length ≤ N}.Finite := by
  induction N with
  | zero =>
    refine Set.Finite.subset (Set.finite_singleton []) ?_
    intro l hl
    exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
  | succ N ih =>
    have hcons : ((Set.univ : Set P) ×ˢ {l : List P | l.length ≤ N}).Finite :=
      Set.finite_univ.prod ih
    have himg : ((fun p : P × List P ↦ p.1 :: p.2) ''
        ((Set.univ : Set P) ×ˢ {l : List P | l.length ≤ N})).Finite :=
      hcons.image _
    refine (himg.union (Set.finite_singleton [])).subset ?_
    intro l hl
    cases l with
    | nil => exact Or.inr rfl
    | cons a t =>
      exact Or.inl ⟨(a, t), ⟨trivial,
        by simp only [Set.mem_ofPred_eq, List.length_cons] at hl ⊢; omega⟩, rfl⟩

/-- The set `ℋ` of all simple (duplicate-free) hope chains over a finite process set `P` is
finite (`main.tex:637`). -/
theorem finite_nodup_lists [Finite P] : {l : List P | l.Nodup}.Finite := by
  have := Fintype.ofFinite P
  exact (finite_lists_length_le (Fintype.card P)).subset fun _ hl ↦ hl.length_le_card

/-- A family `fam : P → List P` of pairwise internally-disjoint simple hope chains from source set
`T` to target `b` (`F(T, Φ, b)` in `main.tex:639`), normalized to `[]` outside `T`. -/
def IsDisjointHopeChainFamily (T : Finset P) (b : P) (fam : P → List P) : Prop :=
  (∀ a ∉ T, fam a = []) ∧
  (∀ a ∈ T, (fam a).Nodup ∧ (fam a).head? = some b ∧ (fam a).getLast? = some a) ∧
  (∀ a₁ ∈ T, ∀ a₂ ∈ T, a₁ ≠ a₂ → ∀ x, x ∈ fam a₁ → x ∈ fam a₂ → x = b)

/-- The set `F(T, b)` of all disjoint simple hope-chain families from `T` to `b` is finite
(`main.tex:637-642`). -/
theorem finite_isDisjointHopeChainFamily [Finite P] (T : Finset P) (b : P) :
    {fam : P → List P | IsDisjointHopeChainFamily T b fam}.Finite := by
  have hpi : (Set.pi Set.univ fun _ : P ↦ {l : List P | l.Nodup}).Finite :=
    Set.Finite.pi fun _ ↦ finite_nodup_lists
  refine hpi.subset fun fam hfam a _ ↦ ?_
  by_cases ha : a ∈ T
  · exact (hfam.2.1 a ha).1
  · rw [hfam.1 a ha]; exact List.nodup_nil

/-- **Formula (1) (`main.tex:642`)**:
`(⋀_{a ∈ T} H_a φ_a) → ◇ (⋁_{fam ∈ F(T, b)} ⋀_{a ∈ T} H_{fam(a)} φ_a)`, built directly as a
quantifier-free `Cslib.Logic.Modal.Proposition`. -/
noncomputable def formula1 [Finite P] (T : Finset P)
    (φs : P → EpistemicFormula P Atom) (b : P) : EpistemicFormula P Atom :=
  let lhs := ⋀(T.toList.map fun a ↦ hopes a (φs a))
  let fams := (finite_isDisjointHopeChainFamily T b).toFinset.toList
  let rhs := eventually <|
    ⋁(fams.map fun fam ↦ ⋀(T.toList.map fun a ↦ hopeChain (fam a) (φs a)))
  lhs → rhs

/-- Exact semantic characterization of Formula (1) (`main.tex:642`). -/
theorem satisfies_formula1_iff [Finite P] {Run View : Type w}
    (sys : ByzantineInterpretedSystem P Atom Run View) (r : Run) (t : ℕ)
    (T : Finset P) (φs : P → EpistemicFormula P Atom) (b : P) :
    Satisfies sys.toModel (r, t) (formula1 T φs b) ↔
      (∀ a ∈ T, Satisfies sys.toModel (r, t) (hopes a (φs a))) →
        ∃ t' ≥ t, ∃ fam, IsDisjointHopeChainFamily T b fam ∧
          ∀ a ∈ T, Satisfies sys.toModel (r, t') (hopeChain (fam a) (φs a)) := by
  unfold formula1
  dsimp only
  change ⇓Modal[sys.toModel, (r, t) ⊨ _ → _] ↔ _
  rw [Satisfies.imp_iff_imp, Satisfies.finiteAnd_iff_forall]
  have hlhs :
      (∀ φ ∈ T.toList.map (fun a ↦ hopes a (φs a)), ⇓Modal[sys.toModel, (r, t) ⊨ φ]) ↔
        ∀ a ∈ T, Satisfies sys.toModel (r, t) (hopes a (φs a)) := by
    simp only [List.mem_map, Finset.mem_toList]
    exact ⟨fun h a ha ↦ h _ ⟨a, ha, rfl⟩, fun h _ ⟨a, ha, hφ⟩ ↦ hφ ▸ h a ha⟩
  rw [hlhs]
  refine imp_congr_right fun _ ↦ ?_
  rw [← derivation_def, ByzantineInterpretedSystem.satisfies_eventually_iff]
  refine exists_congr fun t' ↦ and_congr_right fun _ ↦ ?_
  change ⇓Modal[sys.toModel, (r, t') ⊨ ⋁_] ↔ _
  rw [Satisfies.finiteOr_iff_exists]
  simp only [List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨fam, hfam, rfl⟩, hconj⟩
    rw [Satisfies.finiteAnd_iff_forall] at hconj
    refine ⟨fam, hfam, fun a ha ↦ hconj _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)⟩
  · rintro ⟨fam, hfam, hall⟩
    refine ⟨_, ⟨fam, hfam, rfl⟩, ?_⟩
    rw [Satisfies.finiteAnd_iff_forall]
    intro φ hφ
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ
    exact hall a (Finset.mem_toList.mp ha)

/-- **Formula (2) (`main.tex:649`)**: universal schema over all `2f + 1`-element subsets `T`,
agents `b ∉ T`, and arbitrary formula assignments `φs : P → EpistemicFormula P Atom`. -/
def SatisfiesFormula2 [Finite P] {Run View : Type w}
    (sys : ByzantineInterpretedSystem P Atom Run View) (f : ℕ) (w : Run × ℕ) : Prop :=
  ∀ t' ≥ w.2, ∀ T : Finset P, #T = 2 * f + 1 → ∀ b ∉ T,
    ∀ φs : P → EpistemicFormula P Atom,
      Satisfies sys.toModel (w.1, t') (formula1 T φs b)

/-- The finite set `ℋ̂` of conjunctions of simple `START`-hope chains (`main.tex:654`). -/
noncomputable def startHopeConjSet (P : Type u) (Atom : Type v) :
    Set (EpistemicFormula P Atom) :=
  (fun S : Finset (List P) ↦ ⋀(S.toList.map fun σ ↦ hopeChain σ startAtom)) ''
    {S : Finset (List P) | ∀ σ ∈ S, σ.Nodup}

/-- `ℋ̂` is finite (`main.tex:659`). -/
theorem finite_startHopeConjSet [Finite P] :
    (startHopeConjSet P Atom).Finite := by
  have hfin : {S : Finset (List P) | ∀ σ ∈ S, σ.Nodup}.Finite := by
    refine ((finite_nodup_lists (P := P)).toFinset.powerset.finite_toSet).subset ?_
    intro S hS
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro σ hσ
    exact (Set.Finite.mem_toFinset _).mpr (hS σ hσ)
  exact hfin.image _

/-- `START ∧ ⊤` belongs to `ℋ̂` (as the singleton conjunction over the empty chain `[]`). -/
theorem startAtom_and_top_mem_startHopeConjSet :
    (startAtom ∧ (⊤ : EpistemicFormula P Atom)) ∈ startHopeConjSet P Atom := by
  classical
  refine ⟨{[]}, fun σ hσ ↦ ?_, ?_⟩
  · simp only [Finset.mem_singleton] at hσ; subst hσ; exact List.nodup_nil
  · simp [Finset.toList_singleton]

/-- Every simple single-agent hope formula `H_a(START) ∧ ⊤` belongs to `ℋ̂`. -/
theorem hopeStart_mem_startHopeConjSet (a : P) :
    (hopes a startAtom ∧ (⊤ : EpistemicFormula P Atom)) ∈ startHopeConjSet P Atom := by
  classical
  refine ⟨{[a]}, fun σ hσ ↦ ?_, ?_⟩
  · simp only [Finset.mem_singleton] at hσ; subst hσ; exact List.nodup_singleton a
  · simp [Finset.toList_singleton]

/-- Valid assignments `φs : P → EpistemicFormula P Atom` mapping `T` into `ℋ̂` and `P \ T` to `⊤`
(normalized outside `T` so the space of assignments is finite). -/
def IsStartHopeAssignment (T : Finset P) (φs : P → EpistemicFormula P Atom) : Prop :=
  (∀ a ∈ T, φs a ∈ startHopeConjSet P Atom) ∧ (∀ a ∉ T, φs a = ⊤)

/-- The set of normalized `ℋ̂`-assignments on `T` is finite (`main.tex:659`). -/
theorem finite_isStartHopeAssignment [Finite P] (T : Finset P) :
    {φs : P → EpistemicFormula P Atom | IsStartHopeAssignment T φs}.Finite := by
  have hpi : (Set.pi Set.univ fun _ : P ↦
      insert (⊤ : EpistemicFormula P Atom) (startHopeConjSet P Atom)).Finite :=
    Set.Finite.pi fun _ ↦ (finite_startHopeConjSet (P := P) (Atom := Atom)).insert ⊤
  refine hpi.subset fun φs hφs a _ ↦ ?_
  by_cases ha : a ∈ T
  · exact Or.inr (hφs.1 a ha)
  · exact Or.inl (hφs.2 a ha)

/-- **Formula (3) (`main.tex:656-659`)**: quantifier-free `Cslib.Logic.Modal.Proposition`
encoding `□ (∀ |T| = 2f + 1, ∀ φs : T → ℋ̂, ∀ b ∉ T, Ψ(T, φs, b))`. -/
noncomputable def formula3 [Fintype P] [DecidableEq P] (f : ℕ) : EpistemicFormula P Atom :=
  let Ts := (Finset.univ.powersetCard (2 * f + 1) : Finset (Finset P)).toList
  always <| ⋀(Ts.map fun T ↦
    let bs := (Finset.univ.filter fun b : P ↦ b ∉ T).toList
    let asgns := (finite_isStartHopeAssignment (Atom := Atom) T).toFinset.toList
    ⋀(bs.map fun b ↦ ⋀(asgns.map fun φs ↦ formula1 T φs b)))

/-- Exact semantic characterization of Formula (3) (`main.tex:656-659`). -/
theorem satisfies_formula3_iff [Fintype P] [DecidableEq P] {Run View : Type w}
    (sys : ByzantineInterpretedSystem P Atom Run View) (r : Run) (t : ℕ) (f : ℕ) :
    Satisfies sys.toModel (r, t) (formula3 f) ↔
      ∀ t' ≥ t, ∀ T : Finset P, #T = 2 * f + 1 → ∀ b ∉ T,
        ∀ φs : P → EpistemicFormula P Atom,
          (∀ a ∈ T, φs a ∈ startHopeConjSet P Atom) →
          Satisfies sys.toModel (r, t') (formula1 T φs b) := by
  unfold formula3
  dsimp only
  rw [ByzantineInterpretedSystem.satisfies_always_iff]
  refine forall_congr' fun t' ↦ imp_congr_right fun _ ↦ ?_
  change ⇓Modal[sys.toModel, (r, t') ⊨ ⋀_] ↔ _
  rw [Satisfies.finiteAnd_iff_forall]
  constructor
  · intro hall T hT b hb φs hφs
    let φs' : P → EpistemicFormula P Atom := fun a ↦ if a ∈ T then φs a else ⊤
    have hnorm : IsStartHopeAssignment T φs' :=
      ⟨fun a ha ↦ by simp only [φs', ha, ↓reduceIte]; exact hφs a ha,
       fun a ha ↦ by simp only [φs', ha, ↓reduceIte]⟩
    have hTmem : T ∈ (Finset.univ.powersetCard (2 * f + 1) : Finset (Finset P)).toList :=
      Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩)
    have h1 := hall _ (List.mem_map.mpr ⟨T, hTmem, rfl⟩)
    rw [Satisfies.finiteAnd_iff_forall] at h1
    have hbmem : b ∈ (Finset.univ.filter fun x : P ↦ x ∉ T).toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
    have h2 := h1 _ (List.mem_map.mpr ⟨b, hbmem, rfl⟩)
    rw [Satisfies.finiteAnd_iff_forall] at h2
    have h3 : Satisfies sys.toModel (r, t') (formula1 T φs' b) :=
      h2 _ (List.mem_map.mpr ⟨φs',
        Finset.mem_toList.mpr ((Set.Finite.mem_toFinset _).mpr hnorm), rfl⟩)
    rw [satisfies_formula1_iff] at h3 ⊢
    intro hpre
    have hpre' : ∀ a ∈ T, Satisfies sys.toModel (r, t') (hopes a (φs' a)) := fun a ha ↦ by
      simpa only [φs', ha, ↓reduceIte] using hpre a ha
    obtain ⟨t'', ht'', fam, hfam, hchains⟩ := h3 hpre'
    refine ⟨t'', ht'', fam, hfam, fun a ha ↦ ?_⟩
    simpa only [φs', ha, ↓reduceIte] using hchains a ha
  · intro hall ψ hψ
    obtain ⟨T, hTmem, rfl⟩ := List.mem_map.mp hψ
    have hTcard : #T = 2 * f + 1 :=
      (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hTmem)).2
    rw [Satisfies.finiteAnd_iff_forall]
    intro ψ₁ hψ₁
    obtain ⟨b, hbmem, rfl⟩ := List.mem_map.mp hψ₁
    have hb : b ∉ T := (Finset.mem_filter.mp (Finset.mem_toList.mp hbmem)).2
    rw [Satisfies.finiteAnd_iff_forall]
    intro ψ₂ hψ₂
    obtain ⟨φs, hφsmem, rfl⟩ := List.mem_map.mp hψ₂
    have hnorm : IsStartHopeAssignment T φs :=
      (Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp hφsmem)
    exact hall T hTcard b hb φs hnorm.1

/-- Candidate co-root subsets `C(B)` of size `f + 1` disjoint from `B` (`main.tex:661`). -/
def coRootCands [Fintype P] [DecidableEq P] (f : ℕ) (B : Finset P) : Finset (Finset P) :=
  (Finset.univ \ B).powersetCard (f + 1)

/-- Literal candidate in-neighbor sets `S(B, a)` of size `2f + 1` disjoint from `B ∪ {a}`
(`main.tex:661`). -/
def inNeighborCands [Fintype P] [DecidableEq P] (f : ℕ) (B : Finset P) (a : P) :
    Finset (Finset P) :=
  (Finset.univ \ insert a B).powersetCard (2 * f + 1)

/-- Repaired candidate in-neighbor sets `S'(a)` of size `2f + 1` disjoint from `{a}` (matching
`def:coroot`, where in-neighbors of `a` may lie in `B`). -/
def inNeighborCandsRepaired [Fintype P] [DecidableEq P] (f : ℕ) (a : P) : Finset (Finset P) :=
  (Finset.univ.erase a).powersetCard (2 * f + 1)

/-- **Formula (4) (`main.tex:663`)**: literal co-root epistemic formula for `B` and formula map
`φs` (with `Δ ∈ S(B, a)` avoiding `B ∪ {a}`). -/
noncomputable def formula4 [Fintype P] [DecidableEq P] (f : ℕ) (B : Finset P)
    (φs : P → EpistemicFormula P Atom) : EpistemicFormula P Atom :=
  ⋁((coRootCands f B).toList.map fun C ↦
    ⋀(C.toList.map fun a ↦
      ⋁((inNeighborCands f B a).toList.map fun Δ ↦
        ⋀(Δ.toList.map fun b ↦
          hopes b (φs b) → eventually (hopes a (hopes b (φs b)))))))

/-- **Formula (5) (`main.tex:671`)**: instantiation of Formula (4) at `START`. -/
noncomputable def formula5 [Fintype P] [DecidableEq P] (f : ℕ) (B : Finset P) :
    EpistemicFormula P Atom :=
  formula4 f B (fun _ ↦ startAtom)

/-- **Formula (6) (`main.tex:677-680`)**: quantifier-free `Cslib.Logic.Modal.Proposition`
encoding `□ (∀ |B| = f, G(B))` with the paper's literal `S(B, a)`. -/
noncomputable def formula6 [Fintype P] [DecidableEq P] (f : ℕ) : EpistemicFormula P Atom :=
  always <| ⋀((Finset.univ.powersetCard f : Finset (Finset P)).toList.map fun B ↦ formula5 f B)

/-- Repaired version of Formula (6) replacing `S(B, a) ⊆ P \ (B ∪ {a})` by
`S'(a) ⊆ P \ {a}` (so `S'(a)` is nonempty whenever `2f + 2 ≤ |P|`). -/
noncomputable def formula6Repaired [Fintype P] [DecidableEq P] (f : ℕ) : EpistemicFormula P Atom :=
  always <| ⋀((Finset.univ.powersetCard f : Finset (Finset P)).toList.map fun B ↦
    ⋁((coRootCands f B).toList.map fun C ↦
      ⋀(C.toList.map fun a ↦
        ⋁((inNeighborCandsRepaired f a).toList.map fun Δ ↦
          ⋀(Δ.toList.map fun b ↦
            hopes b startAtom → eventually (hopes a (hopes b startAtom)))))))

/-- Exact semantic characterization of Formula (4) (`main.tex:663`). -/
theorem satisfies_formula4_iff [Fintype P] [DecidableEq P] {Run View : Type w}
    (sys : ByzantineInterpretedSystem P Atom Run View) (r : Run) (t : ℕ) (f : ℕ)
    (B : Finset P) (φs : P → EpistemicFormula P Atom) :
    Satisfies sys.toModel (r, t) (formula4 f B φs) ↔
      ∃ C : Finset P, Disjoint C B ∧ #C = f + 1 ∧
        ∀ a ∈ C, ∃ Δ : Finset P, Disjoint Δ (insert a B) ∧ #Δ = 2 * f + 1 ∧
          ∀ b ∈ Δ, Satisfies sys.toModel (r, t) (hopes b (φs b)) →
            ∃ t' ≥ t, Satisfies sys.toModel (r, t') (hopes a (hopes b (φs b))) := by
  unfold formula4 coRootCands inNeighborCands
  change ⇓Modal[sys.toModel, (r, t) ⊨ ⋁_] ↔ _
  rw [Satisfies.finiteOr_iff_exists]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_powersetCard, Finset.subset_sdiff,
    Finset.subset_univ, true_and]
  constructor
  · rintro ⟨_, ⟨C, ⟨hdisjC, hcardC⟩, rfl⟩, hC⟩
    rw [Satisfies.finiteAnd_iff_forall] at hC
    refine ⟨C, hdisjC, hcardC, fun a ha ↦ ?_⟩
    have ha' := hC _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)
    rw [Satisfies.finiteOr_iff_exists] at ha'
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_powersetCard, Finset.subset_sdiff,
      Finset.subset_univ, true_and] at ha'
    obtain ⟨_, ⟨Δ, ⟨hdisjΔ, hcardΔ⟩, rfl⟩, hΔ⟩ := ha'
    rw [Satisfies.finiteAnd_iff_forall] at hΔ
    refine ⟨Δ, hdisjΔ, hcardΔ, fun b hb hpre ↦ ?_⟩
    have hb' := hΔ _ (List.mem_map.mpr ⟨b, Finset.mem_toList.mpr hb, rfl⟩)
    rw [Satisfies.imp_iff_imp] at hb'
    exact (ByzantineInterpretedSystem.satisfies_eventually_iff sys r t _).mp (hb' hpre)
  · rintro ⟨C, hdisjC, hcardC, hall⟩
    refine ⟨_, ⟨C, ⟨hdisjC, hcardC⟩, rfl⟩, ?_⟩
    rw [Satisfies.finiteAnd_iff_forall]
    intro ψ hψ
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hψ
    obtain ⟨Δ, hdisjΔ, hcardΔ, hΔ⟩ := hall a (Finset.mem_toList.mp ha)
    rw [Satisfies.finiteOr_iff_exists]
    refine ⟨_, List.mem_map.mpr ⟨Δ, Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisjΔ⟩, hcardΔ⟩), rfl⟩, ?_⟩
    rw [Satisfies.finiteAnd_iff_forall]
    intro ψ' hψ'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hψ'
    rw [Satisfies.imp_iff_imp]
    intro hpre
    exact (ByzantineInterpretedSystem.satisfies_eventually_iff sys r t _).mpr
      (hΔ b (Finset.mem_toList.mp hb) hpre)

/-- Exact semantic characterization of Formula (6) (`main.tex:677-680`). -/
theorem satisfies_formula6_iff [Fintype P] [DecidableEq P] {Run View : Type w}
    (sys : ByzantineInterpretedSystem P Atom Run View) (r : Run) (t : ℕ) (f : ℕ) :
    Satisfies sys.toModel (r, t) (formula6 f) ↔
      ∀ t' ≥ t, ∀ B : Finset P, #B = f →
        ∃ C : Finset P, Disjoint C B ∧ #C = f + 1 ∧
          ∀ a ∈ C, ∃ Δ : Finset P, Disjoint Δ (insert a B) ∧ #Δ = 2 * f + 1 ∧
            ∀ b ∈ Δ, Satisfies sys.toModel (r, t') (hopes b startAtom) →
              ∃ t'' ≥ t', Satisfies sys.toModel (r, t'') (hopes a (hopes b startAtom)) := by
  unfold formula6 formula5
  rw [ByzantineInterpretedSystem.satisfies_always_iff]
  refine forall_congr' fun t' ↦ imp_congr_right fun _ ↦ ?_
  change ⇓Modal[sys.toModel, (r, t') ⊨ ⋀_] ↔ _
  rw [Satisfies.finiteAnd_iff_forall]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · intro h B hB
    exact (satisfies_formula4_iff sys r t' f B _).mp (h _ ⟨B, hB, rfl⟩)
  · rintro h _ ⟨B, hB, rfl⟩
    exact (satisfies_formula4_iff sys r t' f B _).mpr (h B hB)

end Formulas

/-! ### Full-information flooding protocol and epistemic model -/

section FloodingModel

variable {P : Type u}

/-- Restricted full-information flooding protocol (`main.tex:631`) expressed directly as an
`AsyncProtocol`: each process maintains the set of simple relay chains `[p, ..., origin]`
originating from `START` witnesses and broadcasts its full chain table at every send opportunity. -/
def floodProto : AsyncProtocol P (Set (List P)) (Set (List P)) where
  init := fun _ ↦ ∅
  step := fun p s hasStart inbox ↦
    s ∪ (if hasStart then {[p]} else ∅) ∪
      {l | ∃ (q : P) (S : Set (List P)) (c : List P),
        (q, S) ∈ inbox ∧ c ∈ S ∧ c.head? = some q ∧ p ∉ c ∧ l = p :: c}
  send := fun _ s _ ↦ some s
  hasFired := fun _ ↦ false

/-- State of `floodProto` is monotone in time (persistence of chains) when `wakeTime = 0`. -/
theorem floodProto_mono (cfg : RunConfig P (Set (List P))) (p : P)
    (hw : cfg.env.wakeTime p = 0) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    runState floodProto cfg t₁ p ⊆ runState floodProto cfg t₂ p := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rw [runState_succ]
    have hnw : ¬ m < cfg.env.wakeTime p := by rw [hw]; exact Nat.not_lt_zero m
    simp only [hnw, ↓reduceIte]
    exact fun c hc ↦ Or.inl (Or.inl hc)

/-- A valid flooding run over discrete fragment `F` with `wakeTime = 0` and at most `f`
Byzantine processes. -/
@[ext]
structure FloodRun (P : Type u) (F : DiscreteFragment P ℕ) (f : ℕ) where
  /-- Underlying `RunConfig` over `Set (List P)` messages. -/
  cfg : RunConfig P (Set (List P))
  /-- Underlying message fragment equals `F`. -/
  messages_eq : cfg.env.messages = F
  /-- All processes are awake from tick `0`. -/
  wake_zero : cfg.env.wakeTime = fun _ ↦ 0
  /-- At most `f` Byzantine processes. -/
  byz_card_le : #cfg.byz ≤ f

/-- The `ByzantineInterpretedSystem` induced by running `floodProto` over message fragment `F`
with fault threshold `f` (`main.tex:631`). -/
noncomputable def floodSystem (F : DiscreteFragment P ℕ) (f : ℕ) :
    ByzantineInterpretedSystem P Empty (FloodRun P F f) (Set (List P)) where
  localView := fun r t p ↦ runState floodProto r.cfg t p
  isCorrect := fun r p ↦ p ∉ r.cfg.byz
  startOccurred := fun r t ↦
    ∃ p t₁ t₂, r.cfg.env.startSched.timing p = some (t₁, t₂) ∧ t₂ ≤ t
  baseVal := fun _ _ e ↦ e.elim

/-- If `[p] ∈ runState floodProto cfg t p`, then `p` witnessed `START` at some `t₂ < t`. -/
theorem startOccurred_of_singleton_mem_floodProto {F : DiscreteFragment P ℕ} {f : ℕ}
    (r : FloodRun P F f) (t : ℕ) (p : P)
    (hmem : [p] ∈ runState floodProto r.cfg t p) :
    (floodSystem F f).startOccurred r t := by
  induction t with
  | zero =>
    rw [runState_zero] at hmem
    exact False.elim hmem
  | succ t ih =>
    rw [runState_succ] at hmem
    have hnw : ¬ t < r.cfg.env.wakeTime p := by rw [r.wake_zero]; exact Nat.not_lt_zero t
    simp only [hnw, ↓reduceIte] at hmem
    rcases hmem with (hprev | hst) | ⟨q, S, c, -, -, hhead, -, heq⟩
    · obtain ⟨u, t₁, t₂, htim, hle⟩ := ih hprev
      exact ⟨u, t₁, t₂, htim, by omega⟩
    · by_cases hws : r.cfg.env.witnessStartAt t p = true
      · obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp hws
        exact ⟨p, t₁, t, htim, Nat.le_succ t⟩
      · simp [hws] at hst
    · injection heq with _ hnil
      subst hnil
      simp at hhead

/-- If `a :: b :: rest` is in `a`'s flooding state at tick `t`, then `a` received `b :: rest`
from `b` at some earlier send tick `t_s < t`. -/
private theorem exists_sent_of_cons_mem_floodProto {F : DiscreteFragment P ℕ} {f : ℕ}
    (r : FloodRun P F f) (t : ℕ) (a b : P) (rest : List P)
    (hmem : (a :: b :: rest) ∈ runState floodProto r.cfg t a) :
    ∃ (t_s : ℕ) (S : Set (List P)),
      t_s < t ∧ sentAt floodProto r.cfg t_s b a = some S ∧ (b :: rest) ∈ S := by
  induction t with
  | zero =>
    rw [runState_zero] at hmem
    exact False.elim hmem
  | succ t ih =>
    rw [runState_succ] at hmem
    have hnw : ¬ t < r.cfg.env.wakeTime a := by rw [r.wake_zero]; exact Nat.not_lt_zero t
    simp only [hnw, ↓reduceIte] at hmem
    rcases hmem with (hprev | hst) | ⟨q, S, c, hinbox, hcS, hhead, -, heq⟩
    · obtain ⟨t_s, S, hts, hsent, hmem'⟩ := ih hprev
      exact ⟨t_s, S, by omega, hsent, hmem'⟩
    · split_ifs at hst with hws
      · simp at hst
      · exact False.elim hst
    · injection heq with _ hceq
      subst hceq
      have hqb : q = b := Option.some.inj (by simpa using hhead.symm)
      subst hqb
      obtain ⟨t_s, hts, -, -, hsent⟩ := (mem_deliveredAt_iff _ _ _ _ _ _).mp hinbox
      exact ⟨t_s, S, by omega, hsent, hcS⟩

/-- **Chain-to-Belief Soundness (`main.tex:627`)**:
In `floodSystem F f`, if `a :: tail` is stored in `a`'s local state at `(r, t)`, then `a`
believes the iterated hope chain `H_tail (START)` (`B_a (H_tail (START))`). -/
theorem floodProto_believes_tail_of_mem {F : DiscreteFragment P ℕ} {f : ℕ}
    (c : List P) :
    ∀ (r : FloodRun P F f) (t : ℕ) (a : P) (tail : List P),
      c = a :: tail → c ∈ runState floodProto r.cfg t a →
      Satisfies (floodSystem F f).toModel (r, t) (believes a (hopeChain tail startAtom)) := by
  induction c with
  | nil => intro _ _ _ _ h; cases h
  | cons x rest ih =>
    intro r t a tail heq hmem
    injection heq with hxa hrest
    subst hxa hrest
    rw [ByzantineInterpretedSystem.satisfies_believes_iff]
    intro ⟨r', t'⟩ hview _
    change runState floodProto r.cfg t x = runState floodProto r'.cfg t' x at hview
    have hmem' : (x :: rest) ∈ runState floodProto r'.cfg t' x := hview ▸ hmem
    cases rest with
    | nil =>
      exact startOccurred_of_singleton_mem_floodProto r' t' x hmem'
    | cons b rest' =>
      rw [hopeChain_cons, ByzantineInterpretedSystem.satisfies_hopes_iff]
      intro hb'
      obtain ⟨t_s, S, hts, hsent, hbrS⟩ :=
        exists_sent_of_cons_mem_floodProto r' t' x b rest' hmem'
      rw [sentAt_of_not_mem_byz_of_le floodProto r'.cfg hb'
        (by rw [r'.wake_zero]; exact Nat.zero_le _)] at hsent
      have hSeq : S = runState floodProto r'.cfg t_s b := (Option.some.inj hsent).symm
      have hbr_t' : (b :: rest') ∈ runState floodProto r'.cfg t' b :=
        floodProto_mono r'.cfg b (by rw [r'.wake_zero]) (le_of_lt hts) (hSeq ▸ hbrS)
      exact ih r' t' b rest' rfl hbr_t'

/-- **Chain-to-Hope Soundness (`main.tex:627`)**:
In `floodSystem F f`, any nonempty chain `c` headed at `a` stored in `a`'s local state at `(r, t)`
certifies the iterated hope formula `H_c (START)`. -/
theorem floodProto_satisfies_hopeChain_of_mem {F : DiscreteFragment P ℕ} {f : ℕ}
    (c : List P) (r : FloodRun P F f) (t : ℕ) (a : P)
    (hhead : c.head? = some a) (hmem : c ∈ runState floodProto r.cfg t a) :
    Satisfies (floodSystem F f).toModel (r, t) (hopeChain c startAtom) := by
  cases c with
  | nil => simp at hhead
  | cons x tail =>
    have hxa : x = a := Option.some.inj hhead
    subst hxa
    rw [hopeChain_cons, ByzantineInterpretedSystem.satisfies_hopes_iff]
    intro _
    exact floodProto_believes_tail_of_mem (x :: tail) r t x tail rfl hmem

/-- Along any simple causal chain `p` in `F.after t₀` whose non-destination vertices are correct,
if `p[0]` holds `[p[0]]` at tick `t₀ + 1`, then `p.reverse` is eventually stored in `p.getLast`'s
flooding state. -/
theorem floodProto_chain_of_causal_path {F : DiscreteFragment P ℕ} {f : ℕ}
    (r : FloodRun P F f) (t₀ : ℕ) (p : List P) (hp_nodup : p.Nodup) (hp_len : 2 ≤ p.length)
    (hcorr : ∀ x ∈ p, x ≠ p[p.length - 1]'(by omega) → x ∉ r.cfg.byz)
    (hinit : [p[0]'(by omega)] ∈ runState floodProto r.cfg (t₀ + 1) (p[0]'(by omega)))
    (hcausal : HasCausalChain (F.after t₀) p) :
    ∃ t' : ℕ, t₀ + 1 ≤ t' ∧
      p.reverse ∈ runState floodProto r.cfg t' (p[p.length - 1]'(by omega)) := by
  obtain ⟨ts, hdom, hlt, hfin⟩ := (hasCausalChain_iff _ _).mp hcausal
  -- Prove by induction on `k < p.length` that `(p.take (k + 1)).reverse` reaches `p[k]`.
  have hstep : ∀ (k : ℕ) (hk : k < p.length),
      ∃ tk : ℕ, t₀ + 1 ≤ tk ∧
        (∀ hk' : k < p.length - 1, tk ≤ ts ⟨k, hk'⟩) ∧
        (p.take (k + 1)).reverse ∈ runState floodProto r.cfg tk (p[k]'hk) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨t₀ + 1, le_refl _, fun hk' ↦ ?_, ?_⟩
      · have hd := (DiscreteFragment.mem_after_domain_iff F t₀ _).mp (hdom ⟨0, hk'⟩)
        exact hd.2
      · have htake : (p.take 1).reverse = [p[0]'(by omega)] := by
          cases p with
          | nil => simp at hk
          | cons a rest => simp
        rw [htake]
        exact hinit
    | succ k ih =>
      intro hk
      have hk1 : k < p.length - 1 := by omega
      obtain ⟨tk, htk_ge, htk_le, hmem_k⟩ := ih (by omega)
      have hdom_k := (DiscreteFragment.mem_after_domain_iff F t₀ _).mp (hdom ⟨k, hk1⟩)
      have hdel_fin : F.schedule.deliver (p[k]'(by omega)) (p[k + 1]'hk) (ts ⟨k, hk1⟩) < ⊤ := by
        by_cases hlast : k + 1 < p.length - 1
        · have hlt' := hlt ⟨k, hk1⟩ hlast
          rw [DiscreteFragment.after_schedule] at hlt'
          exact lt_of_lt_of_le hlt' le_top
        · have heq : k = p.length - 2 := by omega
          have hfin' := hfin (by omega)
          rw [DiscreteFragment.after_schedule] at hfin'
          have hidx : p.length - 2 + 1 = p.length - 1 := by omega
          simpa only [heq, hidx] using hfin'
      obtain ⟨t_del, ht_del⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hdel_fin)
      have hts_lt : ts ⟨k, hk1⟩ < t_del := by
        have hlt' := F.schedule.lt_deliver (p[k]'(by omega)) (p[k + 1]'hk) (ts ⟨k, hk1⟩)
        rw [← ht_del] at hlt'
        exact WithTop.coe_lt_coe.mp hlt'
      have hmem_ts : (p.take (k + 1)).reverse ∈
          runState floodProto r.cfg (ts ⟨k, hk1⟩) (p[k]'(by omega)) :=
        floodProto_mono r.cfg _ (by rw [r.wake_zero]) (htk_le hk1) hmem_k
      refine ⟨t_del + 1, by have := htk_le hk1; omega, fun hk' ↦ ?_, ?_⟩
      · have hlt_next := hlt ⟨k, hk1⟩ hk'
        rw [DiscreteFragment.after_schedule, ← ht_del] at hlt_next
        exact Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hlt_next)
      · rw [runState_succ]
        have hnw : ¬ t_del < r.cfg.env.wakeTime (p[k + 1]'hk) := by
          rw [r.wake_zero]; exact Nat.not_lt_zero t_del
        simp only [hnw, ↓reduceIte]
        right
        have hne_last : p[k]'(by omega) ≠ p[p.length - 1]'(by omega) := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hp_nodup).mp heq
          omega
        refine ⟨p[k]'(by omega), runState floodProto r.cfg (ts ⟨k, hk1⟩) (p[k]'(by omega)),
          (p.take (k + 1)).reverse, ?_, hmem_ts, ?_, ?_, ?_⟩
        · rw [mem_deliveredAt_iff]
          refine ⟨ts ⟨k, hk1⟩, hts_lt, r.messages_eq.symm ▸ hdom_k.1,
            by rw [r.messages_eq]; exact ht_del.symm, ?_⟩
          rw [sentAt_of_not_mem_byz_of_le floodProto r.cfg
            (hcorr _ (List.getElem_mem _) hne_last)
            (by rw [r.wake_zero]; exact Nat.zero_le _)]
          rfl
        · rw [List.take_succ_eq_append_getElem (by omega), List.reverse_append]
          simp
        · intro hmem_prev
          rw [List.mem_reverse] at hmem_prev
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem_prev
          have hj_len : j < k + 1 := by
            rw [List.length_take] at hj_lt; omega
          rw [List.getElem_take] at hj_eq
          have := (List.Nodup.getElem_inj_iff hp_nodup).mp hj_eq
          omega
        · rw [List.take_succ_eq_append_getElem hk, List.reverse_append]
          simp
  obtain ⟨t', ht'_ge, -, hmem_last⟩ := hstep (p.length - 1) (by omega)
  have htake_all : p.take (p.length - 1 + 1) = p := by
    have : p.length - 1 + 1 = p.length := by omega
    rw [this, List.take_length]
  rw [htake_all] at hmem_last
  exact ⟨t', ht'_ge, hmem_last⟩

/-- **Epistemic Belief Gain from `(2f + 1)`-Strong Vertex Connectivity**:
If `F` admits `G^ω` for a `(2f + 1)`-strongly vertex-connected digraph `G`, and `2f + 1` processes
`T` witness `START` by tick `t₀`, then in ANY run `r : FloodRun P F f` (with up to `f` Byzantine
faults!), every process `b ∉ T` eventually acquires genuine belief `B_b (START)` via
Schlögl–Schmid belief gain (`main.tex:627, 652`). -/
theorem floodSystem_eventually_believes_start_of_connected [Finite P]
    {F : DiscreteFragment P ℕ} {f : ℕ} {G : Digraph P}
    (hconn : IsStronglyVertexConnected G (2 * f + 1))
    (hG : IsDynamicNetworkAbstraction F (fun _ ↦ G))
    (r : FloodRun P F f) (t₀ : ℕ) (T : Finset P) (hT : #T = 2 * f + 1) (b : P) (hb : b ∉ T)
    (hwit : ∀ a ∈ T, [a] ∈ runState floodProto r.cfg (t₀ + 1) a) :
    Satisfies (floodSystem F f).toModel (r, t₀ + 1) (eventually (believes b startAtom)) := by
  classical
  have := Fintype.ofFinite P
  -- Obtain `2f + 1` pairwise internally-disjoint dipaths from `T` to `b` via `lem:source`.
  obtain ⟨ps, hps_path, hps_disj⟩ := source_lemma hconn hT hb
  choose src hsrc_mem hsrc_dip using hps_path
  -- `F.after t₀` admits `G` as a static network abstraction.
  have hin : ∀ (_ : ℕ) (v : P), ∃ u, u ≠ v ∧ G.Adj u v := fun _ v ↦
    hconn.exists_inNeighbor (by omega) v
  have hstatic : IsStaticNetworkAbstraction (F.after t₀) G :=
    (isDynamicNetworkAbstraction_shift_after hG hin t₀).isStaticNetworkAbstraction 0
  -- Restrict to the `≥ f + 1` path indices whose non-`b` vertices avoid `r.cfg.byz`.
  let goodI : Finset (Fin (2 * f + 1)) :=
    Finset.univ.filter fun i ↦ ∀ x ∈ ps i, x ≠ b → x ∉ r.cfg.byz
  have hgood_card : f + 1 ≤ #goodI := by
    let badI : Finset (Fin (2 * f + 1)) := Finset.univ \ goodI
    have hbad_le : #badI ≤ f := by
      have hbad_wit : ∀ i ∈ badI, ∃ x ∈ ps i, x ≠ b ∧ x ∈ r.cfg.byz := by
        intro i hi
        have hnot : ¬ ∀ x ∈ ps i, x ≠ b → x ∉ r.cfg.byz := fun h ↦
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        push Not at hnot
        exact hnot
      choose hit hhit_mem hhit_neb hhit_byz using hbad_wit
      have hinj : Set.InjOn (fun i : {i // i ∈ badI} ↦ hit i.1 i.2) Set.univ := by
        intro ⟨i₁, hi₁⟩ _ ⟨i₂, hi₂⟩ _ heq
        by_contra hne
        have hne' : i₁ ≠ i₂ := fun h ↦ hne (Subtype.ext h)
        have hhit_eq : hit i₁ hi₁ = hit i₂ hi₂ := heq
        have := hps_disj hne' (hit i₁ hi₁) (hhit_mem i₁ hi₁) (hhit_eq ▸ hhit_mem i₂ hi₂)
        exact hhit_neb i₁ hi₁ this
      have hsub : (Finset.univ.image fun i : {i // i ∈ badI} ↦ hit i.1 i.2) ⊆ r.cfg.byz := by
        intro x hx
        obtain ⟨⟨i, hi⟩, -, rfl⟩ := Finset.mem_image.mp hx
        exact hhit_byz i hi
      have h1 : Fintype.card {i // i ∈ badI} ≤ #r.cfg.byz := by
        calc Fintype.card {i // i ∈ badI}
            = #(Finset.univ.image fun i : {i // i ∈ badI} ↦ hit i.1 i.2) := by
              rw [Finset.card_image_of_injOn (fun x _ y _ h ↦ hinj trivial trivial h),
                Finset.card_univ]
          _ ≤ #r.cfg.byz := Finset.card_le_card hsub
      simpa [Fintype.card_coe] using h1.trans r.byz_card_le
    have hsplit : #badI + #goodI = #(Finset.univ : Finset (Fin (2 * f + 1))) :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ goodI)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    omega
  -- For every `i ∈ goodI`, `(ps i).reverse` reaches `b` at some finite tick `arrival i ≥ t₀ + 1`.
  have hreach : ∀ i ∈ goodI, ∃ t' : ℕ, t₀ + 1 ≤ t' ∧
      (ps i).reverse ∈ runState floodProto r.cfg t' b := by
    intro i hi
    have hcorr : ∀ x ∈ ps i, x ≠ b → x ∉ r.cfg.byz := (Finset.mem_filter.mp hi).2
    have hp := hsrc_dip i
    have hab : src i ≠ b := fun h ↦ hb (h ▸ hsrc_mem i)
    have hlen : 2 ≤ (ps i).length := by
      cases hp' : ps i with
      | nil => rw [hp'] at hp; cases hp.2.1
      | cons u rest =>
        cases rest with
        | nil =>
          rw [hp'] at hp
          have hu : u = src i := Option.some.inj hp.2.1
          have hv : u = b := Option.some.inj hp.2.2.1
          exact absurd (hu.symm.trans hv) hab
        | cons _ _ => simp
    have hhead : (ps i)[0]'(by omega) = src i := by
      have h1 := hp.2.1
      rw [List.head?_eq_some_iff] at h1
      obtain ⟨t, ht⟩ := h1
      simp [ht]
    have hlast : (ps i)[(ps i).length - 1]'(by omega) = b := by
      have h1 := hp.2.2.1
      rw [List.getLast?_eq_some_iff] at h1
      obtain ⟨l, hl⟩ := h1
      simp [hl]
    have hcausal : HasCausalChain (F.after t₀) (ps i) :=
      (isStaticNetworkAbstraction_iff _ _).mp hstatic (src i) b (ps i) hp
    obtain ⟨t', ht', hmem⟩ := floodProto_chain_of_causal_path r t₀ (ps i) hp.1 hlen
      (fun x hx hne ↦ hcorr x hx (hlast ▸ hne))
      (by rw [hhead]; exact hwit (src i) (hsrc_mem i)) hcausal
    exact ⟨t', ht', hlast ▸ hmem⟩
  choose arrival harr_ge harr_mem using hreach
  let t_max : ℕ := max (t₀ + 1) (goodI.sup fun i ↦ if hi : i ∈ goodI then arrival i hi else 0)
  rw [ByzantineInterpretedSystem.satisfies_eventually_iff]
  refine ⟨t_max, le_max_left _ _, ?_⟩
  refine ByzantineInterpretedSystem.believes_of_disjoint_hopeChains (floodSystem F f) f
    (fun r' ↦ ?_) goodI hgood_card (fun i ↦ ((ps i).reverse).tail) ?_ (r, t_max) b startAtom ?_
  · have hset : ({a : P | ¬ (floodSystem F f).isCorrect r' a} : Set P) = (r'.cfg.byz : Set P) := by
      ext a; simp [floodSystem]
    rw [hset, Set.ncard_coe_finset]
    exact r'.byz_card_le
  · intro i₁ _ i₂ _ hne x hx₁ hx₂
    have hrev₁ : (ps i₁).reverse.head? = some b := by
      rw [List.head?_reverse]; exact (hsrc_dip i₁).2.2.1
    cases hr₁ : (ps i₁).reverse with
    | nil => rw [hr₁] at hrev₁; cases hrev₁
    | cons h₁ t₁ =>
      rw [hr₁] at hrev₁ hx₁
      have hh₁ : h₁ = b := Option.some.inj hrev₁
      subst h₁
      have hnodup₁ : (b :: t₁).Nodup := hr₁ ▸ List.nodup_reverse.mpr (hsrc_dip i₁).1
      have hxb : x ≠ b := fun h ↦ (List.nodup_cons.mp hnodup₁).1 (h ▸ hx₁)
      have hx_ps₁ : x ∈ ps i₁ :=
        List.mem_reverse.mp (hr₁ ▸ List.mem_cons_of_mem b hx₁)
      have hx_ps₂ : x ∈ ps i₂ :=
        List.mem_reverse.mp (List.mem_of_mem_tail hx₂)
      exact hxb (hps_disj hne x hx_ps₁ hx_ps₂)
  · intro i hi
    have hrev : (ps i).reverse.head? = some b := by
      rw [List.head?_reverse]; exact (hsrc_dip i).2.2.1
    cases hr : (ps i).reverse with
    | nil => rw [hr] at hrev; cases hrev
    | cons h tail =>
      rw [hr] at hrev
      have hhb : h = b := Option.some.inj hrev
      subst h
      have hle : arrival i hi ≤ t_max := by
        refine le_trans ?_ (le_max_right _ _)
        have hsup := Finset.le_sup (f := fun i ↦ if hi : i ∈ goodI then arrival i hi else 0) hi
        simpa only [hi, ↓reduceDIte] using hsup
      have hmem_max : (b :: tail) ∈ runState floodProto r.cfg t_max b :=
        floodProto_mono r.cfg b (by rw [r.wake_zero]) hle (hr ▸ harr_mem i hi)
      exact floodProto_believes_tail_of_mem (b :: tail) r t_max b tail rfl hmem_max

end FloodingModel

/-! ### Corollary (`main.tex:682-684`): sufficiency and Case-2 refutations of Formula (6) -/

section EpistemicCorollary

variable {P : Type u}

/-- **Sufficiency half of Corollary (`main.tex:682-684`)**:
If every admissible environment's fragment admits a `(2f + 1)`-strongly vertex-connected dynamic
network abstraction with `(2f + 1)`-co-roots of size `f + 1` w.r.t. every `f`-set `B` (plus
`ST · G · G · G` when `2f + 1 ≤ #S`), then Algorithm 2 (`algFRR f`) solves Firing Rebels with
Relay. -/
theorem epistemic_graph_conditions_sufficient [Finite P]
    (sys : UniformByzantineSystem P)
    (hawake : ∀ env ∈ sys.envs, env.IsAwakeBeforeComm)
    (habs : ∀ env ∈ sys.envs, ∃ G : Digraph P,
      IsStronglyVertexConnected G (2 * sys.f + 1) ∧
      (∀ B : Finset P, #B = sys.f → ∃ C : Finset P, #C = sys.f + 1 ∧
        IsCoRoot G (2 * sys.f + 1) B C) ∧
      IsDynamicNetworkAbstraction env.messages (fun _ ↦ G) ∧
      (2 * sys.f + 1 ≤ env.startSched.participating.ncard →
        IsFiniteCommAbstraction env.toRunFragment
          [.event .start, .network G, .network G, .network G])) :
    SolvesFiringRebelsWithRelay sys (algFRR sys.f) :=
  algFRR_solvesFiringRebelsWithRelay sys hawake habs

/-- **Unsatisfiability of literal Formula (6) for `|P| ≤ 3f + 1` (`main.tex:661, 671, 677`)**:
Whenever `f ≤ |P| ≤ 3f + 1`, for every `f`-subset `B` and every `a ∉ B`, the set `P \ (B ∪ {a})`
has cardinality `|P| - f - 1 ≤ 2f < 2f + 1`, so `S(B, a) = ∅` and literal `formula6 f` is
**false at every world of every `ByzantineInterpretedSystem`**. -/
theorem not_satisfies_formula6_of_card_le [Fintype P] [DecidableEq P]
    {Atom : Type v} {Run View : Type w}
    (sys : ByzantineInterpretedSystem P Atom Run View) (f : ℕ)
    (hlo : f ≤ Fintype.card P) (hhi : Fintype.card P ≤ 3 * f + 1)
    (r : Run) (t : ℕ) :
    ¬ Satisfies sys.toModel (r, t) (formula6 f) := by
  rw [satisfies_formula6_iff]
  intro h6
  obtain ⟨B, -, hBcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset P))
    (by rw [Finset.card_univ]; exact hlo : f ≤ #Finset.univ)
  obtain ⟨C, hdisjC, hCcard, hall⟩ := h6 t (le_refl t) B hBcard
  obtain ⟨a, haC⟩ := Finset.card_pos.mp (by omega : 0 < #C)
  have haB : a ∉ B := Finset.disjoint_left.mp hdisjC haC
  obtain ⟨Δ, hdisjΔ, hΔcard, -⟩ := hall a haC
  have hcard_ins : #(insert a B) = f + 1 := by
    rw [Finset.card_insert_of_notMem haB, hBcard]
  have hle_univ : #(Δ ∪ insert a B) ≤ Fintype.card P := by
    simpa [Finset.card_univ] using Finset.card_le_univ (Δ ∪ insert a B)
  rw [Finset.card_union_of_disjoint hdisjΔ, hΔcard, hcard_ins] at hle_univ
  omega

/-- The complete loopless digraph `K_P` on vertex type `P`. -/
def completeDigraph (P : Type u) : Digraph P where
  Adj := fun u v ↦ u ≠ v

/-- `completeDigraph (Fin 4)` is `3`-strongly vertex-connected. -/
theorem isStronglyVertexConnected_completeDigraph4 :
    IsStronglyVertexConnected (completeDigraph (Fin 4)) 3 := by
  rw [isStronglyVertexConnected_iff_forall_isStrongRoot (G := completeDigraph (Fin 4))
    (k := 3) (by decide)]
  intro S hS
  rw [isStrongRoot_iff]
  intro v hv
  have hlen : S.toList.length = 3 := by rw [Finset.length_toList, hS]
  refine ⟨fun i ↦ [S.toList[i.1]'(by omega), v], fun i ↦ ?_, fun i j hij x hxi hxj ↦ ?_⟩
  · have hmem : S.toList[i.1]'(by omega) ∈ S := Finset.mem_toList.mp (List.getElem_mem _)
    have hne : S.toList[i.1]'(by omega) ≠ v := fun h ↦ hv (h ▸ hmem)
    exact ⟨S.toList[i.1]'(by omega), hmem,
      ⟨by simp [hne], rfl, rfl, List.isChain_cons_cons.mpr ⟨hne, List.isChain_singleton v⟩⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
    rcases hxi with rfl | rfl
    · rcases hxj with heq | rfl
      · have := (List.Nodup.getElem_inj_iff S.nodup_toList).mp heq
        exact absurd (Fin.ext this) hij
      · rfl
    · rfl

/-- Concrete 4-process, `f = 1` uniform Byzantine system over
`periodicFragment (completeDigraph (Fin 4))` with arbitrary `START` schedules and `wakeTime = 0`. -/
noncomputable def completeSystem4 : UniformByzantineSystem (Fin 4) where
  f := 1
  envs :=
    {e | e.messages = periodicFragment (completeDigraph (Fin 4)) ∧ e.wakeTime = fun _ ↦ 0}

/-- Non-vacuity of `completeSystem4`: it contains a concrete admissible environment. -/
theorem completeSystem4_nonvacuous : completeSystem4.envs.Nonempty :=
  ⟨⟨periodicFragment (completeDigraph (Fin 4)), EventSchedule.empty, fun _ ↦ 0⟩, rfl, rfl⟩

/-- `mengerFRR 1` solves Firing Rebels with Relay on `completeSystem4`. -/
theorem mengerFRR_solvesFiringRebelsWithRelay_completeSystem4 :
    SolvesFiringRebelsWithRelay completeSystem4 (mengerFRR 1) := by
  refine mengerFRR_solvesFiringRebelsWithRelay completeSystem4 (by decide)
    (fun env henv ↦ ?_) (fun env henv ↦ ?_)
  · rw [CommEnv.isAwakeBeforeComm_iff]
    simp [henv.2]
  · refine ⟨completeDigraph (Fin 4), isStronglyVertexConnected_completeDigraph4, ?_⟩
    rw [henv.1]
    exact isDynamicNetworkAbstraction_periodicFragment (completeDigraph (Fin 4))

/-- **Case-2 Refutation 1 of Corollary (`main.tex:682-684`) — literal Formula (6) fails even on
`K_4` with `f = 1`**:
On `completeSystem4` (`Fin 4, f = 1`), Firing Rebels with Relay IS solvable (`mengerFRR 1`), yet
literal Formula (6) (`formula6 1`, `main.tex:661, 671, 677`) is **false at every world** of
`floodSystem (periodicFragment (completeDigraph (Fin 4))) 1` (and of every
`ByzantineInterpretedSystem` on `Fin 4`). -/
theorem not_epistemic_formula6_necessary_literal :
    completeSystem4.envs.Nonempty ∧
    IsFiringRebelsWithRelaySolvable completeSystem4 ∧
    ∀ (r : FloodRun (Fin 4) (periodicFragment (completeDigraph (Fin 4))) 1) (t : ℕ),
      ¬ Satisfies (floodSystem (periodicFragment (completeDigraph (Fin 4))) 1).toModel (r, t)
        (formula6 1) := by
  refine ⟨completeSystem4_nonvacuous, ?_, fun r t ↦ ?_⟩
  · exact (isFiringRebelsWithRelaySolvable_iff _).mpr
      ⟨MengerFRRState (Fin 4), MengerFRRMsg (Fin 4), mengerFRR 1,
        mengerFRR_solvesFiringRebelsWithRelay_completeSystem4⟩
  · exact not_satisfies_formula6_of_card_le
      (floodSystem (periodicFragment (completeDigraph (Fin 4))) 1) 1 (by decide) (by decide) r t

/-- **Case-2 Refutation 2 of Corollary (`main.tex:682-684`) — even the repaired co-root condition
is unnecessary**:
On `counterexampleSystem8` (`Fin 8, f = 2`, `periodicFragment counterexampleDigraph8`), Firing
Rebels with Relay IS solvable (`mengerFRR 2`), the Formula (3) connectivity condition
`IsStronglyVertexConnected counterexampleDigraph8 5` holds, yet the co-root condition translated
into Formula (6) fails for EVERY static network abstraction `G` of
`periodicFragment counterexampleDigraph8`. -/
theorem not_epistemic_coroot_necessary :
    counterexampleSystem8.envs.Nonempty ∧
    IsFiringRebelsWithRelaySolvable counterexampleSystem8 ∧
    IsStronglyVertexConnected counterexampleDigraph8 5 ∧
    IsDynamicNetworkAbstraction (periodicFragment counterexampleDigraph8)
      (fun _ ↦ counterexampleDigraph8) ∧
    ∀ G : Digraph (Fin 8),
      IsStaticNetworkAbstraction (periodicFragment counterexampleDigraph8) G →
      ¬ ∃ C : Finset (Fin 8), C.Nonempty ∧
        (IsCoRoot G 5 ({0, 1} : Finset (Fin 8)) C ∨
          IsClosedCoRoot G 5 ({0, 1} : Finset (Fin 8)) C) := by
  refine ⟨⟨_, counterexampleSystem8_nonvacuous.2.2.2.2.1⟩, ?_,
    isStronglyVertexConnected_counterexampleDigraph8,
    isDynamicNetworkAbstraction_periodicFragment counterexampleDigraph8, fun G hG ↦ ?_⟩
  · exact (isFiringRebelsWithRelaySolvable_iff _).mpr
      ⟨MengerFRRState (Fin 8), MengerFRRMsg (Fin 8), mengerFRR 2,
        mengerFRR_solvesFiringRebelsWithRelay_counterexampleSystem8⟩
  · rintro ⟨C, hne, hcr⟩
    have hsub : ∀ u v : Fin 8, u ≠ v → G.Adj u v → counterexampleDigraph8.Adj u v :=
      fun u v huv hadj ↦ adj_of_isStaticNetworkAbstraction_periodicFragment hG huv hadj
    have ⟨h1, h2⟩ := not_exists_nonempty_coRoot_counterexampleDigraph8 hsub C hne
    exact hcr.elim h1 h2

end EpistemicCorollary

end Papers.arxiv_2310_12615

end
