module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Verscht, Benjamin Kaminski,
   "Hoare-Like Triples and Kleene Algebras with Top and Tests: Towards a Holistic Perspective on
   Hoare Logic, Incorrectness Logic, and Beyond", arXiv:2312.09662,
   https://arxiv.org/abs/2312.09662. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09662.Transformers

import Mathlib.Data.Set.BooleanAlgebra

/-!
# Canonical, Completive, and Nondeterministic Triple Exegeses

This module formalizes the triple exegeses, Galois equivalences, contrapositive dualities, and
landscape classifications of Verscht and Kaminski (`arXiv:2312.09662`, Sections 2, 3, and 5;
Figure 1 `main.tex:221-261`).

## Main definitions

* `PartialCorrectness` (Exegesis I, `main.tex:163-174`), `AngelicTotalCorrectness` and
  `DemonicTotalCorrectness` (Exegesis II, `main.tex:175-186, 386-396`), `Incorrectness`
  (Exegesis III, `main.tex:201-215`), `PartialIncorrectness` (Exegesis IV, `main.tex:324-334`),
  `ExegesisV` and `ExegesisVI` (`main.tex:336-339`), `AngelicPartialCorrectness` and
  `AngelicPartialIncorrectness` (`main.tex:328, 430`), `DemonicIncorrectness`, and `PathExists`
  (`main.tex:442-450`).
* `Exegesis16`, `Exegesis16.Holds`, and `Exegesis16.classId`: the 16 combinations of the 8
  predicate transformers with both inclusion directions (`main.tex:321, 436`).

## Main results

* Predicate-transformer characterizations for all triple exegeses and `PathExists`
  (`main.tex:194, 198, 266, 275, 328, 447`).
* All six arrows of Figure 1 (`main.tex:248-254, 349, 352`): the two Galois equivalences and the
  four contrapositive dualities, plus the four additional contrapositive pairs among the
  complementary nondeterministic exegeses.
* `exists_deterministic_partialIncorrectness_ne_angelicPartialIncorrectness`: counterexample
  separating the Galois-dual partial incorrectness `c ⊆ dslp p b` from the prose gloss
  "unreachable or reachable from `b`" (`c ⊆ aslp p b`, `main.tex:328`), together with their
  coincidence for reversible programs
  (`partialIncorrectness_iff_angelicPartialIncorrectness_of_isReversible`).
* `exegesis16_equiv_iff_classId_eq` and `figure1_exegeses_collapse_to_six`: on any nontrivial
  state space, the 8 exegeses of Figure 1 collapse via the two Galois connections to 6 distinct
  exegeses (`main.tex:321`), and the full 16 nondeterministic exegeses collapse via the same two
  Galois connections to 14 distinct exegeses, settling the conjecture of Section 5 (`main.tex:436`).
-/

public section

namespace Papers.arxiv_2312_09662

open Set
open scoped SetRel

universe u

section TripleDefinitions

variable {α : Type u}

/-- Exegesis I — Partial correctness (`main.tex:163-174`): every terminating execution of `p`
starting in `b` ends in `c` (divergence is allowed). -/
def PartialCorrectness (b : Set α) (p : SetRel α α) (c : Set α) : Prop :=
  ∀ ⦃s⦄, s ∈ b → ∀ ⦃s'⦄, s ~[p] s' → s' ∈ c

/-- Exegesis II (angelic) — Angelic total correctness (`main.tex:196-198, 388-396`): from every
initial state in `b`, there exists a terminating execution of `p` landing in `c`. -/
def AngelicTotalCorrectness (b : Set α) (p : SetRel α α) (c : Set α) : Prop :=
  ∀ ⦃s⦄, s ∈ b → ∃ s' ∈ c, s ~[p] s'

/-- Exegesis II (demonic, relational) — Demonic total correctness (`main.tex:175-186, 388`): every
initial state in `b` has at least one terminating execution under `p`, and all terminating
executions from `b` land in `c`. -/
def DemonicTotalCorrectness (b : Set α) (p : SetRel α α) (c : Set α) : Prop :=
  ∀ ⦃s⦄, s ∈ b → (∃ s', s ~[p] s') ∧ ∀ ⦃s'⦄, s ~[p] s' → s' ∈ c

/-- Exegesis III — Incorrectness (`main.tex:201-215`): every final state in `c` is reachable from
some initial state in `b` by executing `p`. -/
def Incorrectness (b : Set α) (p : SetRel α α) (c : Set α) : Prop :=
  ∀ ⦃s'⦄, s' ∈ c → ∃ s ∈ b, s ~[p] s'

/-- Exegesis IV (Galois-dual / demonic) — Partial incorrectness (`main.tex:324-334`, Figure 1):
every execution of `p` terminating in `c` must have started in `b` (equivalently
`c ⊆ dslp p b` and `awp p c ⊆ b`). -/
def PartialIncorrectness (b : Set α) (p : SetRel α α) (c : Set α) : Prop :=
  ∀ ⦃s'⦄, s' ∈ c → ∀ ⦃s⦄, s ~[p] s' → s ∈ b

/-- Angelic partial incorrectness (`main.tex:328, 430`): every final state in `c` is either
unreachable under `p` or reachable from some initial state in `b`. -/
def AngelicPartialIncorrectness (b : Set α) (p : SetRel α α) (c : Set α) : Prop :=
  ∀ ⦃s'⦄, s' ∈ c → (∀ s, ¬ s ~[p] s') ∨ ∃ s ∈ b, s ~[p] s'

/-- Angelic partial correctness (`main.tex:430`): every initial state in `b` either diverges under
`p` or has a terminating execution landing in `c`. -/
def AngelicPartialCorrectness (b : Set α) (p : SetRel α α) (c : Set α) : Prop :=
  ∀ ⦃s⦄, s ∈ b → (∀ s', ¬ s ~[p] s') ∨ ∃ s' ∈ c, s ~[p] s'

/-- Demonic incorrectness (`main.tex:436`): every final state in `c` is reachable under `p` and
every initial state reaching it lies in `b`. -/
def DemonicIncorrectness (b : Set α) (p : SetRel α α) (c : Set α) : Prop :=
  ∀ ⦃s'⦄, s' ∈ c → (∃ s, s ~[p] s') ∧ ∀ ⦃s⦄, s ~[p] s' → s ∈ b

/-- Exegesis V (`main.tex:336-339`, Figure 1 `???`): `dwlp p c ⊆ b`. -/
def ExegesisV (b : Set α) (p : SetRel α α) (c : Set α) : Prop :=
  dwlp p c ⊆ b

/-- Exegesis VI (`main.tex:336-339`, Figure 1 `¿¿¿`): `dslp p b ⊆ c`. -/
def ExegesisVI (b : Set α) (p : SetRel α α) (c : Set α) : Prop :=
  dslp p b ⊆ c

/-- Existence of at least one execution path from `b` to `c` (`main.tex:442-450`). -/
def PathExists (b : Set α) (p : SetRel α α) (c : Set α) : Prop :=
  ∃ s ∈ b, ∃ s' ∈ c, s ~[p] s'

end TripleDefinitions

section Characterizations

variable {α : Type u} {p : SetRel α α} {b c : Set α}

/-- Partial correctness via `dwlp` (`main.tex:194`). -/
theorem partialCorrectness_iff_subset_dwlp :
    PartialCorrectness b p c ↔ b ⊆ dwlp p c := by
  constructor <;> intro h s hs <;> simpa only [mem_dwlp] using h hs

/-- Partial correctness via `asp` (`main.tex:275`), derived from Galois connection (`†`). -/
theorem partialCorrectness_iff_asp_subset :
    PartialCorrectness b p c ↔ asp p b ⊆ c :=
  partialCorrectness_iff_subset_dwlp.trans (subset_dwlp_iff_asp_subset p b c)

/-- Angelic total correctness via `awp` (`main.tex:198, 390`). -/
theorem angelicTotalCorrectness_iff_subset_awp :
    AngelicTotalCorrectness b p c ↔ b ⊆ awp p c := by
  constructor <;> intro h s hs <;> simpa only [mem_awp] using h hs

/-- Demonic total correctness via `dwp` (`main.tex:176, 388`). -/
theorem demonicTotalCorrectness_iff_subset_dwp :
    DemonicTotalCorrectness b p c ↔ b ⊆ dwp p c := by
  constructor <;> intro h s hs <;> simpa only [mem_dwp] using h hs

/-- Demonic total correctness is equivalent to the conjunction of angelic total correctness and
partial correctness on pure relational semantics. -/
theorem demonicTotalCorrectness_iff_angelic_and_partial :
    DemonicTotalCorrectness b p c ↔ AngelicTotalCorrectness b p c ∧ PartialCorrectness b p c := by
  constructor
  · intro h
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ (h hs).2⟩
    obtain ⟨⟨s', hss'⟩, hcore⟩ := h hs
    exact ⟨s', hcore hss', hss'⟩
  · rintro ⟨hang, hpart⟩ s hs
    obtain ⟨s', _, hss'⟩ := hang hs
    exact ⟨⟨s', hss'⟩, hpart hs⟩

/-- For deterministic programs, demonic and angelic total correctness coincide (`main.tex:440`). -/
theorem demonicTotalCorrectness_iff_angelicTotalCorrectness_of_isDeterministic
    (hp : IsDeterministic p) :
    DemonicTotalCorrectness b p c ↔ AngelicTotalCorrectness b p c := by
  rw [demonicTotalCorrectness_iff_subset_dwp, angelicTotalCorrectness_iff_subset_awp,
    dwp_eq_awp_of_isDeterministic hp]

/-- Incorrectness via `asp` (`main.tex:266`). -/
theorem incorrectness_iff_subset_asp :
    Incorrectness b p c ↔ c ⊆ asp p b := by
  constructor <;> intro h s' hs' <;> simpa only [mem_asp] using h hs'

/-- Partial incorrectness via `dslp` (`main.tex:328`). -/
theorem partialIncorrectness_iff_subset_dslp :
    PartialIncorrectness b p c ↔ c ⊆ dslp p b := by
  constructor <;> intro h s' hs' <;> simpa only [mem_dslp] using h hs'

/-- Partial incorrectness via `awp` (`main.tex:328`), derived from Galois connection (`‡`). -/
theorem partialIncorrectness_iff_awp_subset :
    PartialIncorrectness b p c ↔ awp p c ⊆ b :=
  partialIncorrectness_iff_subset_dslp.trans (awp_subset_iff_subset_dslp p b c).symm

/-- Angelic partial incorrectness via `aslp` (`main.tex:328, 430`). -/
theorem angelicPartialIncorrectness_iff_subset_aslp :
    AngelicPartialIncorrectness b p c ↔ c ⊆ aslp p b := by
  constructor <;> intro h s' hs' <;> simpa only [mem_aslp] using h hs'

/-- Angelic partial correctness via `awlp` (`main.tex:430`). -/
theorem angelicPartialCorrectness_iff_subset_awlp :
    AngelicPartialCorrectness b p c ↔ b ⊆ awlp p c := by
  constructor <;> intro h s hs <;> simpa only [mem_awlp] using h hs

/-- Demonic incorrectness via `dsp` (`main.tex:436`). -/
theorem demonicIncorrectness_iff_subset_dsp :
    DemonicIncorrectness b p c ↔ c ⊆ dsp p b := by
  constructor <;> intro h s' hs' <;> simpa only [mem_dsp] using h hs'

/-- Exegesis V characterization (`main.tex:338`). -/
theorem exegesisV_iff_dwlp_subset : ExegesisV b p c ↔ dwlp p c ⊆ b :=
  Iff.rfl

/-- Exegesis VI characterization (`main.tex:338`). -/
theorem exegesisVI_iff_dslp_subset : ExegesisVI b p c ↔ dslp p b ⊆ c :=
  Iff.rfl

/-- Demonic partial incorrectness implies angelic partial incorrectness. -/
theorem partialIncorrectness_implies_angelicPartialIncorrectness
    (h : PartialIncorrectness b p c) : AngelicPartialIncorrectness b p c :=
  angelicPartialIncorrectness_iff_subset_aslp.mpr <|
    (partialIncorrectness_iff_subset_dslp.mp h).trans (dslp_subset_aslp p b)

/-- For reversible (left-unique) programs, demonic and angelic partial incorrectness coincide
(`main.tex:328, 440`). -/
theorem partialIncorrectness_iff_angelicPartialIncorrectness_of_isReversible
    (hp : IsReversible p) :
    PartialIncorrectness b p c ↔ AngelicPartialIncorrectness b p c := by
  rw [partialIncorrectness_iff_subset_dslp, angelicPartialIncorrectness_iff_subset_aslp,
    dslp_eq_aslp_of_isReversible hp]

/-- Counterexample for the prose gloss in `main.tex:328`: even for a deterministic total program
on `Bool` (the constant-`false` program), angelic partial incorrectness ("every state in `c` is
either unreachable or reachable from `b`") holds while Galois-dual partial incorrectness
(`c ⊆ dslp p b`, equivalently `awp p c ⊆ b`) fails. -/
theorem exists_deterministic_partialIncorrectness_ne_angelicPartialIncorrectness :
    ∃ (b c : Set Bool) (p : SetRel Bool Bool),
      IsDeterministic p ∧ p.dom = univ ∧
      AngelicPartialIncorrectness b p c ∧ ¬ PartialIncorrectness b p c := by
  refine ⟨{false}, {false}, Function.graph (fun _ : Bool ↦ false), ?_, ?_, ?_, ?_⟩
  · rw [isDeterministic_iff]
    intro s s₁ s₂ h₁ h₂
    exact h₁.symm.trans h₂
  · ext s
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨false, rfl⟩⟩
  · intro s' hs'
    right
    exact ⟨false, rfl, hs'.symm⟩
  · intro h
    have htrue : true ∈ ({false} : Set Bool) := h (s' := false) rfl (s := true) rfl
    cases htrue

/-- Existence of a path from `b` to `c` is equivalent to `awp p c ∩ b` being nonempty
(`main.tex:447`). -/
theorem pathExists_iff_awp_inter_nonempty :
    PathExists b p c ↔ (awp p c ∩ b).Nonempty := by
  constructor
  · rintro ⟨s, hsb, s', hs'c, hss'⟩
    exact ⟨s, (mem_awp.mpr ⟨s', hs'c, hss'⟩), hsb⟩
  · rintro ⟨s, hsawp, hsb⟩
    obtain ⟨s', hs'c, hss'⟩ := mem_awp.mp hsawp
    exact ⟨s, hsb, s', hs'c, hss'⟩

/-- Existence of a path from `b` to `c` is equivalently `(asp p b ∩ c).Nonempty`. -/
theorem pathExists_iff_asp_inter_nonempty :
    PathExists b p c ↔ (asp p b ∩ c).Nonempty := by
  constructor
  · rintro ⟨s, hsb, s', hs'c, hss'⟩
    exact ⟨s', (mem_asp.mpr ⟨s, hsb, hss'⟩), hs'c⟩
  · rintro ⟨s', hs'asp, hs'c⟩
    obtain ⟨s, hsb, hss'⟩ := mem_asp.mp hs'asp
    exact ⟨s, hsb, s', hs'c, hss'⟩

/-- Contrast for `main.tex:447`: replacing angelic `awp` by demonic `dwp` breaks the path-existence
equivalence on nondeterministic programs. -/
theorem exists_pathExists_and_dwp_inter_empty :
    ∃ (b c : Set Bool) (p : SetRel Bool Bool),
      PathExists b p c ∧ dwp p c ∩ b = ∅ := by
  refine ⟨{false}, {true}, {(false, false), (false, true)}, ?_, ?_⟩
  · exact ⟨false, rfl, true, rfl, Or.inr rfl⟩
  · ext s
    simp only [mem_inter_iff, mem_dwp, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨_, hcore⟩ rfl
    have hfalse : false ∈ ({true} : Set Bool) := hcore (Or.inl rfl)
    exact Bool.false_ne_true hfalse

end Characterizations

section ContrapositivesAndFigure1

variable {α : Type u} (p : SetRel α α) (b c : Set α)

/-- Figure 1 dotted green arrow (`main.tex:248`, explicit display `main.tex:349`):
`b ⊆ dwlp p c ↔ awp p cᶜ ⊆ bᶜ`. -/
theorem contrapositive_dwlpLB_awpUB :
    b ⊆ dwlp p c ↔ awp p cᶜ ⊆ bᶜ := by
  rw [← compl_dwlp, compl_subset_compl]

/-- Figure 1 dotted green arrow (`main.tex:249`):
`b ⊆ awp p c ↔ dwlp p cᶜ ⊆ bᶜ`. -/
theorem contrapositive_awpLB_dwlpUB :
    b ⊆ awp p c ↔ dwlp p cᶜ ⊆ bᶜ := by
  rw [← compl_awp, compl_subset_compl]

/-- Figure 1 dotted green arrow (`main.tex:250`):
`asp p b ⊆ c ↔ cᶜ ⊆ dslp p bᶜ`. -/
theorem contrapositive_aspUB_dslpLB :
    asp p b ⊆ c ↔ cᶜ ⊆ dslp p bᶜ := by
  rw [← compl_asp, compl_subset_compl]

/-- Figure 1 dotted green arrow (`main.tex:251`):
`c ⊆ asp p b ↔ dslp p bᶜ ⊆ cᶜ`. -/
theorem contrapositive_aspLB_dslpUB :
    c ⊆ asp p b ↔ dslp p bᶜ ⊆ cᶜ := by
  rw [← compl_asp, compl_subset_compl]

/-- Partial correctness is the contrapositive of partial incorrectness (`main.tex:352`):
`PartialCorrectness b p c ↔ PartialIncorrectness bᶜ p cᶜ`. -/
theorem partialCorrectness_iff_partialIncorrectness_compl :
    PartialCorrectness b p c ↔ PartialIncorrectness bᶜ p cᶜ := by
  rw [partialCorrectness_iff_subset_dwlp, partialIncorrectness_iff_awp_subset,
    contrapositive_dwlpLB_awpUB]

/-- Angelic total correctness is the contrapositive of Exegesis V (`main.tex:249, 345`). -/
theorem angelicTotalCorrectness_iff_exegesisV_compl :
    AngelicTotalCorrectness b p c ↔ ExegesisV bᶜ p cᶜ := by
  rw [angelicTotalCorrectness_iff_subset_awp, exegesisV_iff_dwlp_subset,
    contrapositive_awpLB_dwlpUB]

/-- Incorrectness is the contrapositive of Exegesis VI (`main.tex:251, 345`). -/
theorem incorrectness_iff_exegesisVI_compl :
    Incorrectness b p c ↔ ExegesisVI bᶜ p cᶜ := by
  rw [incorrectness_iff_subset_asp, exegesisVI_iff_dslp_subset,
    contrapositive_aspLB_dslpUB]

/-- Contrapositive duality between demonic total correctness and `awlp p cᶜ ⊆ bᶜ`. -/
theorem contrapositive_dwpLB_awlpUB :
    b ⊆ dwp p c ↔ awlp p cᶜ ⊆ bᶜ := by
  rw [← compl_dwp, compl_subset_compl]

/-- Contrapositive duality between angelic partial correctness and `dwp p cᶜ ⊆ bᶜ`. -/
theorem contrapositive_awlpLB_dwpUB :
    b ⊆ awlp p c ↔ dwp p cᶜ ⊆ bᶜ := by
  rw [← compl_awlp, compl_subset_compl]

/-- Contrapositive duality between demonic incorrectness and `aslp p bᶜ ⊆ cᶜ`. -/
theorem contrapositive_dspLB_aslpUB :
    c ⊆ dsp p b ↔ aslp p bᶜ ⊆ cᶜ := by
  rw [← compl_dsp, compl_subset_compl]

/-- Contrapositive duality between angelic partial incorrectness and `dsp p bᶜ ⊆ cᶜ`. -/
theorem contrapositive_aslpLB_dspUB :
    c ⊆ aslp p b ↔ dsp p bᶜ ⊆ cᶜ := by
  rw [← compl_aslp, compl_subset_compl]

end ContrapositivesAndFigure1

section LandscapeClassification

/-- Enumeration of all 16 combinations of the 8 relational predicate transformers with both
inclusion directions (`main.tex:321, 436`). The first 8 constructors correspond to the 8 nodes of
Figure 1 (`main.tex:225-242`). -/
inductive Exegesis16 : Type
  /-- `b ⊆ awp p c` (angelic total correctness, Figure 1 top-left). -/
  | awpLB
  /-- `dwlp p c ⊆ b` (Exegesis V, Figure 1 top-right `???`). -/
  | dwlpUB
  /-- `b ⊆ dwlp p c` (partial correctness via `wlp`, Figure 1). -/
  | dwlpLB
  /-- `awp p c ⊆ b` (partial incorrectness via `wp`, Figure 1). -/
  | awpUB
  /-- `asp p b ⊆ c` (partial correctness via `sp`, Figure 1). -/
  | aspUB
  /-- `c ⊆ dslp p b` (partial incorrectness via `slp`, Figure 1). -/
  | dslpLB
  /-- `dslp p b ⊆ c` (Exegesis VI, Figure 1 bottom-left `¿¿¿`). -/
  | dslpUB
  /-- `c ⊆ asp p b` (incorrectness, Figure 1 bottom-right). -/
  | aspLB
  /-- `b ⊆ dwp p c` (demonic total correctness). -/
  | dwpLB
  /-- `dwp p c ⊆ b`. -/
  | dwpUB
  /-- `b ⊆ awlp p c` (angelic partial correctness). -/
  | awlpLB
  /-- `awlp p c ⊆ b`. -/
  | awlpUB
  /-- `c ⊆ dsp p b` (demonic incorrectness). -/
  | dspLB
  /-- `dsp p b ⊆ c`. -/
  | dspUB
  /-- `c ⊆ aslp p b` (angelic partial incorrectness). -/
  | aslpLB
  /-- `aslp p b ⊆ c`. -/
  | aslpUB
  deriving DecidableEq

/-- Semantic interpretation of each of the 16 triple exegeses on a state space `α`. -/
def Exegesis16.Holds {α : Type u} (e : Exegesis16) (b : Set α) (p : SetRel α α) (c : Set α) :
    Prop :=
  match e with
  | .awpLB => b ⊆ awp p c
  | .dwlpUB => dwlp p c ⊆ b
  | .dwlpLB => b ⊆ dwlp p c
  | .awpUB => awp p c ⊆ b
  | .aspUB => asp p b ⊆ c
  | .dslpLB => c ⊆ dslp p b
  | .dslpUB => dslp p b ⊆ c
  | .aspLB => c ⊆ asp p b
  | .dwpLB => b ⊆ dwp p c
  | .dwpUB => dwp p c ⊆ b
  | .awlpLB => b ⊆ awlp p c
  | .awlpUB => awlp p c ⊆ b
  | .dspLB => c ⊆ dsp p b
  | .dspUB => dsp p b ⊆ c
  | .aslpLB => c ⊆ aslp p b
  | .aslpUB => aslp p b ⊆ c

/-- Canonical class index in `Fin 14` identifying the two Galois-equivalent pairs
(`dwlpLB ~ aspUB` and `awpUB ~ dslpLB`) among the 16 exegeses (`main.tex:321, 436`). -/
def Exegesis16.classId : Exegesis16 → Fin 14
  | .awpLB => 0
  | .dwlpUB => 1
  | .dwlpLB => 2
  | .aspUB => 2
  | .awpUB => 3
  | .dslpLB => 3
  | .dslpUB => 4
  | .aspLB => 5
  | .dwpLB => 6
  | .dwpUB => 7
  | .awlpLB => 8
  | .awlpUB => 9
  | .dspLB => 10
  | .dspUB => 11
  | .aslpLB => 12
  | .aslpUB => 13

/-- Whether an `Exegesis16` belongs to the 8-node Figure 1 canon (`main.tex:221-261, 321`). -/
def Exegesis16.InFigure1 : Exegesis16 → Prop
  | .awpLB | .dwlpUB | .dwlpLB | .awpUB | .aspUB | .dslpLB | .dslpUB | .aspLB => True
  | _ => False

private def Exegesis16.rep : Fin 14 → Exegesis16
  | 0 => .awpLB
  | 1 => .dwlpUB
  | 2 => .dwlpLB
  | 3 => .awpUB
  | 4 => .dslpUB
  | 5 => .aspLB
  | 6 => .dwpLB
  | 7 => .dwpUB
  | 8 => .awlpLB
  | 9 => .awlpUB
  | 10 => .dspLB
  | 11 => .dspUB
  | 12 => .aslpLB
  | 13 => .aslpUB

private theorem exegesis16_holds_iff_of_classId_eq {α : Type u} {e₁ e₂ : Exegesis16}
    (h : e₁.classId = e₂.classId) (b : Set α) (p : SetRel α α) (c : Set α) :
    e₁.Holds b p c ↔ e₂.Holds b p c := by
  cases e₁ <;> cases e₂ <;> first
    | exact Iff.rfl
    | exact subset_dwlp_iff_asp_subset p b c
    | exact (subset_dwlp_iff_asp_subset p b c).symm
    | exact awp_subset_iff_subset_dslp p b c
    | exact (awp_subset_iff_subset_dslp p b c).symm
    | exact absurd h (by decide)

private theorem exegesis16_holds_rep_classId {α : Type u} (e : Exegesis16)
    (b : Set α) (p : SetRel α α) (c : Set α) :
    (Exegesis16.rep e.classId).Holds b p c ↔ e.Holds b p c :=
  exegesis16_holds_iff_of_classId_eq (by cases e <;> rfl) b p c

private theorem pullback_holds_of_surjective {α : Type u} {f : α → Bool}
    (hf : Function.Surjective f) (e : Exegesis16) (b c : Set Bool) (p : SetRel Bool Bool) :
    e.Holds (f ⁻¹' b) (Prod.map f f ⁻¹' p) (f ⁻¹' c) ↔ e.Holds b p c := by
  let p' : SetRel α α := Prod.map f f ⁻¹' p
  have hdom : p'.dom = f ⁻¹' p.dom := by
    ext a
    simp only [SetRel.mem_dom, mem_preimage, Prod.map_apply, p']
    constructor
    · rintro ⟨a', ha'⟩; exact ⟨f a', ha'⟩
    · rintro ⟨y, hy⟩; obtain ⟨a', rfl⟩ := hf y; exact ⟨a', hy⟩
  have hcod : p'.cod = f ⁻¹' p.cod := by
    ext a'
    simp only [SetRel.mem_cod, mem_preimage, Prod.map_apply, p']
    constructor
    · rintro ⟨a, ha⟩; exact ⟨f a, ha⟩
    · rintro ⟨x, hx⟩; obtain ⟨a, rfl⟩ := hf x; exact ⟨a, hx⟩
  have hawp : awp p' (f ⁻¹' c) = f ⁻¹' awp p c := by
    ext a
    simp only [mem_awp, mem_preimage, Prod.map_apply, p']
    constructor
    · rintro ⟨a', ha'c, hpa⟩; exact ⟨f a', ha'c, hpa⟩
    · rintro ⟨y, hyc, hpy⟩; obtain ⟨a', rfl⟩ := hf y; exact ⟨a', hyc, hpy⟩
  have hdwlp : dwlp p' (f ⁻¹' c) = f ⁻¹' dwlp p c := by
    ext a
    simp only [mem_dwlp, mem_preimage, Prod.map_apply, p']
    constructor
    · intro h y hpy; obtain ⟨a', rfl⟩ := hf y; exact h hpy
    · intro h a' hpa; exact h hpa
  have hasp : asp p' (f ⁻¹' b) = f ⁻¹' asp p b := by
    ext a'
    simp only [mem_asp, mem_preimage, Prod.map_apply, p']
    constructor
    · rintro ⟨a, hab, hpa⟩; exact ⟨f a, hab, hpa⟩
    · rintro ⟨x, hxb, hpx⟩; obtain ⟨a, rfl⟩ := hf x; exact ⟨a, hxb, hpx⟩
  have hdslp : dslp p' (f ⁻¹' b) = f ⁻¹' dslp p b := by
    ext a'
    simp only [mem_dslp, mem_preimage, Prod.map_apply, p']
    constructor
    · intro h x hpx; obtain ⟨a, rfl⟩ := hf x; exact h hpx
    · intro h a hpa; exact h hpa
  have hdwp : dwp p' (f ⁻¹' c) = f ⁻¹' dwp p c := by
    rw [dwp_eq_dom_inter_dwlp, hdom, hdwlp, ← preimage_inter, dwp_eq_dom_inter_dwlp]
  have hawlp : awlp p' (f ⁻¹' c) = f ⁻¹' awlp p c := by
    rw [awlp_eq_compl_dom_union_awp, hdom, hawp, ← preimage_compl, ← preimage_union,
      awlp_eq_compl_dom_union_awp]
  have hdsp : dsp p' (f ⁻¹' b) = f ⁻¹' dsp p b := by
    rw [dsp_eq_cod_inter_dslp, hcod, hdslp, ← preimage_inter, dsp_eq_cod_inter_dslp]
  have haslp : aslp p' (f ⁻¹' b) = f ⁻¹' aslp p b := by
    rw [aslp_eq_compl_cod_union_asp, hcod, hasp, ← preimage_compl, ← preimage_union,
      aslp_eq_compl_cod_union_asp]
  cases e <;> dsimp only [Exegesis16.Holds]
  · rw [hawp]; exact hf.preimage_subset_preimage_iff
  · rw [hdwlp]; exact hf.preimage_subset_preimage_iff
  · rw [hdwlp]; exact hf.preimage_subset_preimage_iff
  · rw [hawp]; exact hf.preimage_subset_preimage_iff
  · rw [hasp]; exact hf.preimage_subset_preimage_iff
  · rw [hdslp]; exact hf.preimage_subset_preimage_iff
  · rw [hdslp]; exact hf.preimage_subset_preimage_iff
  · rw [hasp]; exact hf.preimage_subset_preimage_iff
  · rw [hdwp]; exact hf.preimage_subset_preimage_iff
  · rw [hdwp]; exact hf.preimage_subset_preimage_iff
  · rw [hawlp]; exact hf.preimage_subset_preimage_iff
  · rw [hawlp]; exact hf.preimage_subset_preimage_iff
  · rw [hdsp]; exact hf.preimage_subset_preimage_iff
  · rw [hdsp]; exact hf.preimage_subset_preimage_iff
  · rw [haslp]; exact hf.preimage_subset_preimage_iff
  · rw [haslp]; exact hf.preimage_subset_preimage_iff

private structure BoolCase where
  b : Bool → Bool
  p : Bool → Bool → Bool
  c : Bool → Bool

private def boolCases : Fin 5 → BoolCase
  | 0 => ⟨fun _ ↦ true, fun x y ↦ !x && !y, fun _ ↦ false⟩
  | 1 => ⟨fun x ↦ !x, fun _ _ ↦ false, fun x ↦ !x⟩
  | 2 => ⟨fun x ↦ !x, fun _ _ ↦ true, fun x ↦ !x⟩
  | 3 => ⟨fun _ ↦ false, fun _ _ ↦ false, fun _ ↦ false⟩
  | 4 => ⟨fun x ↦ !x, fun x y ↦ !x || !y, fun x ↦ !x⟩

private def evalBool (e : Exegesis16) (tc : BoolCase) : Bool :=
  let allB (f : Bool → Bool) : Bool := f false && f true
  let exB (f : Bool → Bool) : Bool := f false || f true
  let dom (s : Bool) : Bool := exB (tc.p s)
  let cod (s' : Bool) : Bool := exB (fun s ↦ tc.p s s')
  let awpB (s : Bool) : Bool := exB (fun s' ↦ tc.c s' && tc.p s s')
  let dwlpB (s : Bool) : Bool := allB (fun s' ↦ !tc.p s s' || tc.c s')
  let dwpB (s : Bool) : Bool := dom s && dwlpB s
  let awlpB (s : Bool) : Bool := !dom s || awpB s
  let aspB (s' : Bool) : Bool := exB (fun s ↦ tc.b s && tc.p s s')
  let dslpB (s' : Bool) : Bool := allB (fun s ↦ !tc.p s s' || tc.b s)
  let dspB (s' : Bool) : Bool := cod s' && dslpB s'
  let aslpB (s' : Bool) : Bool := !cod s' || aspB s'
  let sub (u v : Bool → Bool) : Bool := allB (fun x ↦ !u x || v x)
  match e with
  | .awpLB => sub tc.b awpB
  | .dwlpUB => sub dwlpB tc.b
  | .dwlpLB => sub tc.b dwlpB
  | .awpUB => sub awpB tc.b
  | .aspUB => sub aspB tc.c
  | .dslpLB => sub tc.c dslpB
  | .dslpUB => sub dslpB tc.c
  | .aspLB => sub tc.c aspB
  | .dwpLB => sub tc.b dwpB
  | .dwpUB => sub dwpB tc.b
  | .awlpLB => sub tc.b awlpB
  | .awlpUB => sub awlpB tc.b
  | .dspLB => sub tc.c dspB
  | .dspUB => sub dspB tc.c
  | .aslpLB => sub tc.c aslpB
  | .aslpUB => sub aslpB tc.c

private theorem bool_sub_iff (u v : Bool → Bool) (U V : Set Bool)
    (hU : ∀ x, u x = true ↔ x ∈ U) (hV : ∀ x, v x = true ↔ x ∈ V) :
    ((!u false || v false) && (!u true || v true)) = true ↔ U ⊆ V := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', subset_def, Bool.forall_bool,
    ← hU, ← hV]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨fun hu ↦ h0.resolve_left (by simp [hu]), fun hu ↦ h1.resolve_left (by simp [hu])⟩
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩
    · cases hu : u false
      · exact Or.inl rfl
      · exact Or.inr (h0 hu)
    · cases hu : u true
      · exact Or.inl rfl
      · exact Or.inr (h1 hu)

private theorem evalBool_eq_true_iff (e : Exegesis16) (tc : BoolCase) :
    evalBool e tc = true ↔
      e.Holds {s | tc.b s = true} {(s, s') | tc.p s s' = true} {s | tc.c s = true} := by
  let bS : Set Bool := {s | tc.b s = true}
  let pR : SetRel Bool Bool := {(s, s') | tc.p s s' = true}
  let cS : Set Bool := {s | tc.c s = true}
  have hdom : ∀ s, (tc.p s false || tc.p s true) = true ↔ ∃ s', s ~[pR] s' := fun s ↦ by
    simp only [Bool.or_eq_true, Bool.exists_bool, pR, mem_ofPred_eq]
  have hcod : ∀ s', (tc.p false s' || tc.p true s') = true ↔ ∃ s, s ~[pR] s' := fun s' ↦ by
    simp only [Bool.or_eq_true, Bool.exists_bool, pR, mem_ofPred_eq]
  have hawp : ∀ s, ((tc.c false && tc.p s false) || (tc.c true && tc.p s true)) = true ↔
      s ∈ awp pR cS := fun s ↦ by
    simp only [Bool.or_eq_true, Bool.and_eq_true, mem_awp, Bool.exists_bool, cS, pR, mem_ofPred_eq]
  have hdwlp : ∀ s, ((!tc.p s false || tc.c false) && (!tc.p s true || tc.c true)) = true ↔
      s ∈ dwlp pR cS := fun s ↦ by
    simpa only [mem_dwlp, subset_def, mem_ofPred_eq, pR, cS] using
      bool_sub_iff (tc.p s) tc.c {s' | tc.p s s' = true} cS (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
  have hdwp : ∀ s, ((tc.p s false || tc.p s true) &&
      ((!tc.p s false || tc.c false) && (!tc.p s true || tc.c true))) = true ↔
      s ∈ dwp pR cS := fun s ↦ by
    rw [Bool.and_eq_true, hdom, hdwlp, mem_dwp, mem_dwlp]
  have hawlp : ∀ s, (!(tc.p s false || tc.p s true) ||
      ((tc.c false && tc.p s false) || (tc.c true && tc.p s true))) = true ↔
      s ∈ awlp pR cS := fun s ↦ by
    rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, not_iff_not.mpr (hdom s),
      hawp, mem_awlp, mem_awp, not_exists]
  have hasp : ∀ s', ((tc.b false && tc.p false s') || (tc.b true && tc.p true s')) = true ↔
      s' ∈ asp pR bS := fun s' ↦ by
    simp only [Bool.or_eq_true, Bool.and_eq_true, mem_asp, Bool.exists_bool, bS, pR, mem_ofPred_eq]
  have hdslp : ∀ s', ((!tc.p false s' || tc.b false) && (!tc.p true s' || tc.b true)) = true ↔
      s' ∈ dslp pR bS := fun s' ↦ by
    simpa only [mem_dslp, subset_def, mem_ofPred_eq, pR, bS] using
      bool_sub_iff (fun s ↦ tc.p s s') tc.b {s | tc.p s s' = true} bS
        (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
  have hdsp : ∀ s', ((tc.p false s' || tc.p true s') &&
      ((!tc.p false s' || tc.b false) && (!tc.p true s' || tc.b true))) = true ↔
      s' ∈ dsp pR bS := fun s' ↦ by
    rw [Bool.and_eq_true, hcod, hdslp, mem_dsp, mem_dslp]
  have haslp : ∀ s', (!(tc.p false s' || tc.p true s') ||
      ((tc.b false && tc.p false s') || (tc.b true && tc.p true s'))) = true ↔
      s' ∈ aslp pR bS := fun s' ↦ by
    rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, not_iff_not.mpr (hcod s'),
      hasp, mem_aslp, mem_asp, not_exists]
  cases e <;> dsimp only [evalBool, Exegesis16.Holds]
  · exact bool_sub_iff _ _ bS (awp pR cS) (fun _ ↦ Iff.rfl) hawp
  · exact bool_sub_iff _ _ (dwlp pR cS) bS hdwlp (fun _ ↦ Iff.rfl)
  · exact bool_sub_iff _ _ bS (dwlp pR cS) (fun _ ↦ Iff.rfl) hdwlp
  · exact bool_sub_iff _ _ (awp pR cS) bS hawp (fun _ ↦ Iff.rfl)
  · exact bool_sub_iff _ _ (asp pR bS) cS hasp (fun _ ↦ Iff.rfl)
  · exact bool_sub_iff _ _ cS (dslp pR bS) (fun _ ↦ Iff.rfl) hdslp
  · exact bool_sub_iff _ _ (dslp pR bS) cS hdslp (fun _ ↦ Iff.rfl)
  · exact bool_sub_iff _ _ cS (asp pR bS) (fun _ ↦ Iff.rfl) hasp
  · exact bool_sub_iff _ _ bS (dwp pR cS) (fun _ ↦ Iff.rfl) hdwp
  · exact bool_sub_iff _ _ (dwp pR cS) bS hdwp (fun _ ↦ Iff.rfl)
  · exact bool_sub_iff _ _ bS (awlp pR cS) (fun _ ↦ Iff.rfl) hawlp
  · exact bool_sub_iff _ _ (awlp pR cS) bS hawlp (fun _ ↦ Iff.rfl)
  · exact bool_sub_iff _ _ cS (dsp pR bS) (fun _ ↦ Iff.rfl) hdsp
  · exact bool_sub_iff _ _ (dsp pR bS) cS hdsp (fun _ ↦ Iff.rfl)
  · exact bool_sub_iff _ _ cS (aslp pR bS) (fun _ ↦ Iff.rfl) haslp
  · exact bool_sub_iff _ _ (aslp pR bS) cS haslp (fun _ ↦ Iff.rfl)

private theorem boolCases_separate :
    ∀ i j : Fin 14, i ≠ j →
      ∃ k : Fin 5, evalBool (Exegesis16.rep i) (boolCases k) ≠
        evalBool (Exegesis16.rep j) (boolCases k) := by
  decide

/-- Full 16-to-14 landscape classification (`main.tex:436`): on any nontrivial state space `α`,
two of the 16 nondeterministic triple exegeses are universally equivalent if and only if they have
the same `classId` in `Fin 14` (identifying solely the two Galois pairs `dwlpLB ~ aspUB` and
`awpUB ~ dslpLB`). -/
theorem exegesis16_equiv_iff_classId_eq {α : Type u} [Nontrivial α] (e₁ e₂ : Exegesis16) :
    (∀ (b c : Set α) (p : SetRel α α), e₁.Holds b p c ↔ e₂.Holds b p c) ↔
      e₁.classId = e₂.classId := by
  constructor
  · intro hequiv
    by_contra hne
    obtain ⟨k, hk⟩ := boolCases_separate e₁.classId e₂.classId hne
    obtain ⟨x, y, hxy⟩ := exists_pair_ne α
    classical
    let f : α → Bool := fun a ↦ decide (a = x)
    have hf : Function.Surjective f := by
      intro z
      cases z
      · exact ⟨y, decide_eq_false hxy.symm⟩
      · exact ⟨x, decide_eq_true rfl⟩
    let tc := boolCases k
    let bB : Set Bool := {s | tc.b s = true}
    let pB : SetRel Bool Bool := {(s, s') | tc.p s s' = true}
    let cB : Set Bool := {s | tc.c s = true}
    have hpull := hequiv (f ⁻¹' bB) (f ⁻¹' cB) (Prod.map f f ⁻¹' pB)
    rw [pullback_holds_of_surjective hf, pullback_holds_of_surjective hf,
      ← exegesis16_holds_rep_classId e₁, ← exegesis16_holds_rep_classId e₂,
      ← evalBool_eq_true_iff, ← evalBool_eq_true_iff] at hpull
    exact hk (Bool.eq_iff_iff.mpr hpull)
  · intro h b c p
    exact exegesis16_holds_iff_of_classId_eq h b p c

/-- Figure 1 8-to-6 classification (`main.tex:321`, Figure 1 `main.tex:221-261`): the 8 exegeses
depicted in Figure 1 reduce via the two Galois connections (`†`) and (`‡`) to exactly 6 pairwise
non-equivalent exegeses on any nontrivial state space. -/
theorem figure1_exegeses_collapse_to_six {α : Type u} [Nontrivial α] :
    (∀ e : Exegesis16, e.InFigure1 → e.classId.val < 6) ∧
    (∀ i : Fin 6, ∃ e : Exegesis16, e.InFigure1 ∧ e.classId.val = i.val) ∧
    ∀ e₁ e₂ : Exegesis16, e₁.InFigure1 → e₂.InFigure1 →
      ((∀ (b c : Set α) (p : SetRel α α), e₁.Holds b p c ↔ e₂.Holds b p c) ↔
        e₁.classId = e₂.classId) := by
  refine ⟨?_, ?_, fun e₁ e₂ _ _ ↦ exegesis16_equiv_iff_classId_eq e₁ e₂⟩
  · intro e he
    cases e <;> first | exact absurd he id | decide
  · intro i
    match i with
    | ⟨0, _⟩ => exact ⟨.awpLB, trivial, rfl⟩
    | ⟨1, _⟩ => exact ⟨.dwlpUB, trivial, rfl⟩
    | ⟨2, _⟩ => exact ⟨.dwlpLB, trivial, rfl⟩
    | ⟨3, _⟩ => exact ⟨.awpUB, trivial, rfl⟩
    | ⟨4, _⟩ => exact ⟨.dslpUB, trivial, rfl⟩
    | ⟨5, _⟩ => exact ⟨.aspLB, trivial, rfl⟩

end LandscapeClassification

section LoginExample

/-- Finite state space modeling the running `p_login` examples (`main.tex:169, 180, 211, 331`). -/
inductive LoginState : Type
  /-- User enters a wrong password. -/
  | wrongPassword
  /-- User enters a correct password. -/
  | correctPassword
  /-- Program terminates with failed login. -/
  | loginFailed
  /-- Program terminates with successful login. -/
  | loginSuccessful
  /-- Program crashes during login. -/
  | crashed
  deriving DecidableEq

/-- Concrete nondeterministic login program illustrating Sections 2–3 (`main.tex:169-214`):
a wrong password may fail (or silently diverge if another branch blocks), while a correct password
may either succeed or crash. -/
def loginProgram : SetRel LoginState LoginState :=
  {(.wrongPassword, .loginFailed),
   (.correctPassword, .loginSuccessful),
   (.correctPassword, .crashed)}

/-- Joint intended-domain witness verifying the paper's login examples (`main.tex:169, 180, 211`):
partial correctness `{wrongPassword} p {loginFailed}`, angelic total correctness
`{correctPassword} p {loginSuccessful}`, and incorrectness `[correctPassword] p [crashed]` all
hold simultaneously on `loginProgram`, while demonic total correctness
`{correctPassword} p {loginSuccessful}` fails because of the crash branch. -/
theorem loginProgram_examples :
    PartialCorrectness {.wrongPassword} loginProgram {.loginFailed} ∧
    AngelicTotalCorrectness {.correctPassword} loginProgram {.loginSuccessful} ∧
    Incorrectness {.correctPassword} loginProgram {.crashed} ∧
    ¬ DemonicTotalCorrectness {.correctPassword} loginProgram {.loginSuccessful} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro s rfl s' (h | h | h)
    · cases h; rfl
    · cases h
    · cases h
  · rintro s rfl
    exact ⟨.loginSuccessful, rfl, Or.inr (Or.inl rfl)⟩
  · rintro s' rfl
    exact ⟨.correctPassword, rfl, Or.inr (Or.inr rfl)⟩
  · intro h
    have hc : LoginState.crashed ∈ ({LoginState.loginSuccessful} : Set LoginState) :=
      (h rfl).2 (Or.inr (Or.inr rfl))
    cases hc

end LoginExample

end Papers.arxiv_2312_09662
