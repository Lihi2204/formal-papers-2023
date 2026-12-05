module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Howlader, Churn-Jung Liau,
   "Two-sorted Modal Logic for Formal and Rough Concepts", arXiv:2309.04115 (v1),
   https://arxiv.org/abs/2309.04115v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04115.ContextOperators
public import Papers.arxiv_2309_04115.ManySortedCompleteness

/-!
# Two-Sorted Bidirectional Modal Logic $\mathbf{KB}$ and Rough Concept Formulas

This module formalizes Subsection 2.1 of Howlader and Liau (*Two-sorted Modal Logic for Formal
and Rough Concepts*, `arXiv:2309.04115` v1, lines 251–311):

- Two-sorted bidirectional signatures `bidirectionalSig I` over sorts `Sort₂` (`s₁`, `s₂`) with
  forward modalities $\sigma : s_1 \to s_2$ and converse modalities $\sigma^{-1} : s_2 \to s_1$.
- Two-sorted bidirectional relational frames `BidirectionalFrame I` (Definition 6), their
  embedding `BidirectionalFrame.toMSFrame` into many-sorted frames, extraction
  `toBidirectionalFrame`, and the characterization predicate `IsBidirectionalMSFrame`.
- The axiomatic system $\mathbf{KB}$ (`KBAxiom`, `kbLogic`), soundness with respect to the
  class $\mathbb{BSFR}_2$ of all two-sorted bidirectional frames (`kb_sound`, `kb_sound_class`,
  Theorem 3), and strong completeness via the canonical model (`kb_strongly_complete`,
  `kb_sound_and_strongly_complete`, Theorem 4).
- The rough-set signature `rsSig`, logic $\mathbf{KB}_2$, correspondence
  `contextToBidirectionalFrame` between formal contexts $(G, M, I)$ and $\mathcal{SF}_2$-frames
  $(G, M, I^{-1}, I)$, soundness and strong completeness with respect to $\mathcal{SF}_2$ and
  $\mathcal{K}$ (`kb2_sound_and_strongly_complete`, `kb2_sound_and_strongly_complete_contexts`),
  truth-set identities `truthSet_rsDia_eq`, `truthSet_rsBox_eq`, `truthSet_rsDiaInv_eq`, and
  `truthSet_rsBoxInv_eq` (Proposition 4), and formula pairs `fmPC` and `fmOC` representing
  property-oriented and object-oriented concepts (Definition 7).

## Main declarations

- `Sort₂`, `bidirectionalSig`, `biDia`, `biDiaInv`, `biBox`, `biBoxInv`: bidirectional syntax.
- `BidirectionalFrame`, `BidirectionalFrame.toMSFrame`, `toBidirectionalFrame`,
  `IsBidirectionalMSFrame`: Definition 6.
- `KBAxiom`, `kbLogic`, `kb_sound`, `kb_sound_class`, `kb_strongly_complete`,
  `kb_sound_and_strongly_complete`: Theorems 3 and 4.
- `rsSig`, `RSFormula`, `kb2Logic`, `contextToBidirectionalFrame`,
  `kb2_sound_and_strongly_complete`, `kb2_sound_and_strongly_complete_contexts`: $\mathbf{KB}_2$,
  $\mathcal{SF}_2$, and $\mathcal{K}$.
- `truthSet_rsDia_eq`, `truthSet_rsBox_eq`, `truthSet_rsDiaInv_eq`, `truthSet_rsBoxInv_eq`:
  Proposition 4.
- `fmPCExt`, `fmPCInt`, `fmOCExt`, `fmOCInt`, `fmPC`, `fmOC`, `fmPCToPropertyConcept`,
  `fmOCToObjectConcept`: Definition 7.
- `bidirectionalFrame_nontrivial_witness`: unconditional non-degeneracy witness on `Fin 2 × Fin 2`.

## Source correspondence

- `main.tex` (Subsection 2.1, lines 251–311): Definition 6,
  Theorem 3 (`pmbdls`), Theorem 4 (`pmbdlc`), Proposition 4, and Definition 7.

## Formalization notes

All results in this module are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2309_04115

universe u v w u'

/-- The two sorts $s_1$ (objects) and $s_2$ (properties/attributes) of a bidirectional signature. -/
inductive Sort₂ where
  | s₁
  | s₂
  deriving DecidableEq, Repr

/-- A two-sorted bidirectional signature $(\{s_1, s_2\}, \Sigma_1 \uplus \Sigma_1^{-1})$ where
`Sum.inl σ` is $\sigma : s_1 \to s_2$ and `Sum.inr σ` is $\sigma^{-1} : s_2 \to s_1$. -/
abbrev bidirectionalSig (I : Type v) : ManySortedSignature.{0, v} where
  S := Sort₂
  Mod := I ⊕ I
  inArity
    | .inl _ => [.s₁]
    | .inr _ => [.s₂]
  outSort
    | .inl _ => .s₂
    | .inr _ => .s₁

section BidirectionalSyntax

variable {I : Type v} {P : Sort₂ → Type w}

/-- Singleton dependent tuple over a 1-element sort list `[s]`. -/
def singTuple {α : Sort₂ → Type*} {s : Sort₂} (x : α s) :
    ∀ i : Fin [s].length, α [s][i]
  | ⟨0, _⟩ => x

/-- Zero-index evaluation of `singTuple` in `simp`-normal form. -/
@[simp]
lemma singTuple_zero {α : Sort₂ → Type*} {s : Sort₂} (x : α s) :
    singTuple x 0 = x := rfl

/-- Zero-index evaluation of `singTuple` on an explicit `Fin.mk` index. -/
lemma singTuple_mk_zero {α : Sort₂ → Type*} {s : Sort₂} (x : α s) (h : 0 < [s].length) :
    singTuple x ⟨0, h⟩ = x := rfl

/-- Extensionality for singleton dependent tuples over `[s]`. -/
theorem singTuple_eq {α : Sort₂ → Type*} {s : Sort₂}
    (us : ∀ i : Fin [s].length, α [s][i]) :
    singTuple (us ⟨0, by simp⟩) = us := by
  funext ⟨i, hi⟩
  match i with
  | 0 => rfl

/-- Forward possibility modality $\sigma \phi$ for $\phi \in Fm_{s_1}$. -/
def biDia (σ : I) (φ : MSFormula (bidirectionalSig I) P .s₁) :
    MSFormula (bidirectionalSig I) P .s₂ :=
  MSFormula.dia (sig := bidirectionalSig I) (Sum.inl σ) (singTuple φ)

/-- Definitional expansion of `biDia`. -/
lemma biDia_def (σ : I) (φ : MSFormula (bidirectionalSig I) P .s₁) :
    biDia σ φ = MSFormula.dia (sig := bidirectionalSig I) (Sum.inl σ) (singTuple φ) := rfl

/-- Converse possibility modality $\sigma^{-1} \psi$ for $\psi \in Fm_{s_2}$. -/
def biDiaInv (σ : I) (ψ : MSFormula (bidirectionalSig I) P .s₂) :
    MSFormula (bidirectionalSig I) P .s₁ :=
  MSFormula.dia (sig := bidirectionalSig I) (Sum.inr σ) (singTuple ψ)

/-- Definitional expansion of `biDiaInv`. -/
lemma biDiaInv_def (σ : I) (ψ : MSFormula (bidirectionalSig I) P .s₂) :
    biDiaInv σ ψ = MSFormula.dia (sig := bidirectionalSig I) (Sum.inr σ) (singTuple ψ) := rfl

/-- Forward necessity modality $\sigma^\square \phi$ for $\phi \in Fm_{s_1}$. -/
def biBox (σ : I) (φ : MSFormula (bidirectionalSig I) P .s₁) :
    MSFormula (bidirectionalSig I) P .s₂ :=
  MSFormula.box (sig := bidirectionalSig I) (Sum.inl σ) (singTuple φ)

/-- Definitional expansion of `biBox`. -/
lemma biBox_def (σ : I) (φ : MSFormula (bidirectionalSig I) P .s₁) :
    biBox σ φ = MSFormula.box (sig := bidirectionalSig I) (Sum.inl σ) (singTuple φ) := rfl

/-- Converse necessity modality $(\sigma^{-1})^\square \psi$ for $\psi \in Fm_{s_2}$. -/
def biBoxInv (σ : I) (ψ : MSFormula (bidirectionalSig I) P .s₂) :
    MSFormula (bidirectionalSig I) P .s₁ :=
  MSFormula.box (sig := bidirectionalSig I) (Sum.inr σ) (singTuple ψ)

/-- Definitional expansion of `biBoxInv`. -/
lemma biBoxInv_def (σ : I) (ψ : MSFormula (bidirectionalSig I) P .s₂) :
    biBoxInv σ ψ = MSFormula.box (sig := bidirectionalSig I) (Sum.inr σ) (singTuple ψ) := rfl

theorem satisfies_biDia (M : MSModel.{0, v, w, u} (bidirectionalSig I) P)
    (σ : I) (w₂ : M.frame.W .s₂) (φ : MSFormula (bidirectionalSig I) P .s₁) :
    M.Satisfies w₂ (biDia σ φ) ↔
      ∃ w₁ : M.frame.W .s₁,
        (w₂, singTuple w₁) ∈ M.frame.rel (Sum.inl σ) ∧ M.Satisfies w₁ φ := by
  simp only [biDia_def]
  constructor
  · rintro ⟨us, hrel, hus⟩
    rw [← singTuple_eq us] at hrel
    exact ⟨us ⟨0, by simp⟩, hrel, hus ⟨0, by simp⟩⟩
  · rintro ⟨w₁, hrel, hw₁⟩
    refine ⟨singTuple w₁, hrel, fun ⟨i, hi⟩ ↦ ?_⟩
    match i with
    | 0 => exact hw₁

theorem satisfies_biDiaInv (M : MSModel.{0, v, w, u} (bidirectionalSig I) P)
    (σ : I) (w₁ : M.frame.W .s₁) (ψ : MSFormula (bidirectionalSig I) P .s₂) :
    M.Satisfies w₁ (biDiaInv σ ψ) ↔
      ∃ w₂ : M.frame.W .s₂,
        (w₁, singTuple w₂) ∈ M.frame.rel (Sum.inr σ) ∧ M.Satisfies w₂ ψ := by
  simp only [biDiaInv_def]
  constructor
  · rintro ⟨us, hrel, hus⟩
    rw [← singTuple_eq us] at hrel
    exact ⟨us ⟨0, by simp⟩, hrel, hus ⟨0, by simp⟩⟩
  · rintro ⟨w₂, hrel, hw₂⟩
    refine ⟨singTuple w₂, hrel, fun ⟨i, hi⟩ ↦ ?_⟩
    match i with
    | 0 => exact hw₂

theorem satisfies_biBox (M : MSModel.{0, v, w, u} (bidirectionalSig I) P)
    (σ : I) (w₂ : M.frame.W .s₂) (φ : MSFormula (bidirectionalSig I) P .s₁) :
    M.Satisfies w₂ (biBox σ φ) ↔
      ∀ w₁ : M.frame.W .s₁,
        (w₂, singTuple w₁) ∈ M.frame.rel (Sum.inl σ) → M.Satisfies w₁ φ := by
  simp only [biBox_def]
  constructor
  · intro h w₁ hrel
    obtain ⟨⟨i, hi_lt⟩, hi⟩ := h (singTuple w₁) hrel
    match i with
    | 0 => exact hi
  · intro h us hrel
    rw [← singTuple_eq us] at hrel
    exact ⟨⟨0, by simp⟩, h (us ⟨0, by simp⟩) hrel⟩

theorem satisfies_biBoxInv (M : MSModel.{0, v, w, u} (bidirectionalSig I) P)
    (σ : I) (w₁ : M.frame.W .s₁) (ψ : MSFormula (bidirectionalSig I) P .s₂) :
    M.Satisfies w₁ (biBoxInv σ ψ) ↔
      ∀ w₂ : M.frame.W .s₂,
        (w₁, singTuple w₂) ∈ M.frame.rel (Sum.inr σ) → M.Satisfies w₂ ψ := by
  simp only [biBoxInv_def]
  constructor
  · intro h w₂ hrel
    obtain ⟨⟨i, hi_lt⟩, hi⟩ := h (singTuple w₂) hrel
    match i with
    | 0 => exact hi
  · intro h us hrel
    rw [← singTuple_eq us] at hrel
    exact ⟨⟨0, by simp⟩, h (us ⟨0, by simp⟩) hrel⟩

end BidirectionalSyntax

/-- Definition 6: a two-sorted bidirectional frame
$\mathfrak{F}_2 = (W_1, W_2, \{R_\sigma\}_{\sigma \in I}, \{R_{\sigma^{-1}}\}_{\sigma \in I})$
where $R_\sigma \subseteq W_2 \times W_1$ and $R_{\sigma^{-1}} = R_\sigma^{-1}$. -/
structure BidirectionalFrame (I : Type v) where
  /-- Domain of sort $s_1$. -/
  W₁ : Type u
  /-- Domain of sort $s_2$. -/
  W₂ : Type u
  /-- Nonemptiness of $W_1$. -/
  nonempty₁ : Nonempty W₁
  /-- Nonemptiness of $W_2$. -/
  nonempty₂ : Nonempty W₂
  /-- Forward accessibility relations $R_\sigma \subseteq W_2 \times W_1$. -/
  rel : I → SetRel W₂ W₁

/-- View a `BidirectionalFrame` as a many-sorted relational frame `MSFrame (bidirectionalSig I)`
with $R_{\sigma^{-1}} = R_\sigma^{-1}$. -/
abbrev BidirectionalFrame.toMSFrame {I : Type v} (F : BidirectionalFrame.{u, v} I) :
    MSFrame.{0, v, u} (bidirectionalSig I) where
  W
    | .s₁ => F.W₁
    | .s₂ => F.W₂
  nonempty
    | .s₁ => F.nonempty₁
    | .s₂ => F.nonempty₂
  rel
    | .inl σ => {(w₂, us) | (w₂, us ⟨0, by simp⟩) ∈ F.rel σ}
    | .inr σ => {(w₁, us) | (w₁, us ⟨0, by simp⟩) ∈ (F.rel σ).inv}

/-- Characterization of many-sorted frames over `bidirectionalSig I` belonging to the class
$\mathbb{BSFR}_2$ of two-sorted bidirectional frames ($R_{\sigma^{-1}} = R_\sigma^{-1}$). -/
def IsBidirectionalMSFrame {I : Type v} (F : MSFrame.{0, v, u} (bidirectionalSig I)) : Prop :=
  ∀ (σ : I) (w₁ : F.W .s₁) (w₂ : F.W .s₂),
    (w₂, singTuple w₁) ∈ F.rel (Sum.inl σ) ↔ (w₁, singTuple w₂) ∈ F.rel (Sum.inr σ)

theorem isBidirectionalMSFrame_toMSFrame {I : Type v} (F : BidirectionalFrame.{u, v} I) :
    IsBidirectionalMSFrame F.toMSFrame := by
  intro σ w₁ w₂
  exact SetRel.mem_inv.symm

/-- Extract the forward `BidirectionalFrame` from any many-sorted frame over
`bidirectionalSig I`. -/
def toBidirectionalFrame {I : Type v} (F : MSFrame.{0, v, u} (bidirectionalSig I)) :
    BidirectionalFrame.{u, v} I where
  W₁ := F.W .s₁
  W₂ := F.W .s₂
  nonempty₁ := F.nonempty .s₁
  nonempty₂ := F.nonempty .s₂
  rel σ := {(w₂, w₁) | (w₂, singTuple w₁) ∈ F.rel (Sum.inl σ)}

private theorem msFrame_ext {sig : ManySortedSignature.{0, v}}
    {F₁ F₂ : MSFrame.{0, v, u} sig}
    (hW : F₁.W = F₂.W)
    (hrel : ∀ (m : sig.Mod) (w : F₁.W (sig.outSort m)) us,
      (w, us) ∈ F₁.rel m ↔ (hW ▸ w, fun i ↦ hW ▸ us i) ∈ F₂.rel m) :
    F₁ = F₂ := by
  cases F₁ with
  | mk W₁ ne₁ rel₁ =>
    cases F₂ with
    | mk W₂ ne₂ rel₂ =>
      dsimp at hW hrel
      subst hW
      have hne : ne₁ = ne₂ := funext fun s ↦ Subsingleton.elim _ _
      subst hne
      congr 1
      funext m
      ext ⟨w, us⟩
      exact hrel m w us

theorem IsBidirectionalMSFrame.toBidirectionalFrame_toMSFrame {I : Type v}
    {F : MSFrame.{0, v, u} (bidirectionalSig I)} (hF : IsBidirectionalMSFrame F) :
    (toBidirectionalFrame F).toMSFrame = F := by
  have hW : (toBidirectionalFrame F).toMSFrame.W = F.W :=
    funext fun s ↦ by cases s <;> rfl
  refine msFrame_ext hW fun m w us ↦ ?_
  cases m with
  | inl σ =>
    have hw_eq : (hW ▸ w : F.W .s₂) = w :=
      eq_of_heq (eqRec_heq (φ := fun W ↦ W .s₂) hW w)
    have hus_eq :
        (fun i ↦ (hW ▸ us i : F.W ((bidirectionalSig I).inArity (Sum.inl σ))[i])) =
          singTuple (α := F.W) (s := .s₁) (us ⟨0, by simp⟩) := by
      funext ⟨i, hi⟩
      match i with
      | 0 => exact eq_of_heq (eqRec_heq (φ := fun W ↦ W .s₁) hW (us ⟨0, by simp⟩))
    rw [hw_eq, hus_eq]
    rfl
  | inr σ =>
    have hw_eq : (hW ▸ w : F.W .s₁) = w :=
      eq_of_heq (eqRec_heq (φ := fun W ↦ W .s₁) hW w)
    have hus_eq :
        (fun i ↦ (hW ▸ us i : F.W ((bidirectionalSig I).inArity (Sum.inr σ))[i])) =
          singTuple (α := F.W) (s := .s₂) (us ⟨0, by simp⟩) := by
      funext ⟨i, hi⟩
      match i with
      | 0 => exact eq_of_heq (eqRec_heq (φ := fun W ↦ W .s₂) hW (us ⟨0, by simp⟩))
    rw [hw_eq, hus_eq]
    exact hF σ w (us ⟨0, by simp⟩)

/-- Lifting the world universe of a bidirectional many-sorted frame via `uliftMSFrame` preserves
`IsBidirectionalMSFrame`. -/
theorem isBidirectionalMSFrame_ulift {I : Type v}
    {F : MSFrame.{0, v, u} (bidirectionalSig I)} (hF : IsBidirectionalMSFrame F) :
    IsBidirectionalMSFrame (uliftMSFrame.{0, v, u, u'} F) := by
  intro σ w₁ w₂
  change (w₂.down, fun i ↦ (singTuple w₁ i).down) ∈ F.rel (Sum.inl σ) ↔
    (w₁.down, fun i ↦ (singTuple w₂ i).down) ∈ F.rel (Sum.inr σ)
  have h₁ : (fun i ↦ (singTuple w₁ i).down) = singTuple w₁.down := by
    funext ⟨i, hi⟩
    match i with
    | 0 => rfl
  have h₂ : (fun i ↦ (singTuple w₂ i).down) = singTuple w₂.down := by
    funext ⟨i, hi⟩
    match i with
    | 0 => rfl
  rw [h₁, h₂]
  exact hF σ w₁.down w₂.down

section LogicKB

/-- Axioms $(B)$ of $\mathbf{KB}$: $p \to (\sigma^{-1})^\square \sigma p$ and
$q \to \sigma^\square \sigma^{-1} q$. -/
inductive KBAxiom {I : Type v} (P : Sort₂ → Type w) :
    ∀ s : Sort₂, MSFormula (bidirectionalSig I) P s → Prop where
  | b₁ (σ : I) (p : P .s₁) :
      KBAxiom P .s₁ ((MSFormula.var p).imp (biBoxInv σ (biDia σ (MSFormula.var p))))
  | b₂ (σ : I) (q : P .s₂) :
      KBAxiom P .s₂ ((MSFormula.var q).imp (biBox σ (biDiaInv σ (MSFormula.var q))))

/-- The logic $\mathbf{KB} = \mathbf{K}\Lambda$ over a two-sorted bidirectional signature. -/
def kbLogic (I : Type v) (P : Sort₂ → Type w) : MSLogic (bidirectionalSig I) P :=
  fun s ↦ {φ | KBAxiom P s φ}

/-- Theorem 3 (`pmbdls`): $\mathbf{KB}$ is sound with respect to every two-sorted bidirectional
frame. -/
theorem kb_sound {I : Type v} {P : Sort₂ → Type w} [∀ s, Nonempty (P s)]
    {F : MSFrame.{0, v, u} (bidirectionalSig I)} (hF : IsBidirectionalMSFrame F)
    {s : Sort₂} {Φ : Set (MSFormula (bidirectionalSig I) P s)}
    {φ : MSFormula (bidirectionalSig I) P s}
    (hprov : MSSetProvable (kbLogic I P) Φ φ) :
    FrameSemConseq F Φ φ := by
  refine msSetProvable_sound (fun s' ax hax ↦ ?_) hprov
  rcases hax with ⟨σ, p⟩ | ⟨σ, q⟩
  · intro v w₁
    rw [MSModel.satisfies_imp, satisfies_biBoxInv]
    intro hp w₂ hrel
    rw [satisfies_biDia]
    exact ⟨w₁, (hF σ w₁ w₂).mpr hrel, hp⟩
  · intro v w₂
    rw [MSModel.satisfies_imp, satisfies_biBox]
    intro hq w₁ hrel
    rw [satisfies_biDiaInv]
    exact ⟨w₂, (hF σ w₁ w₂).mp hrel, hq⟩

/-- Theorem 3 (`pmbdls`, class form): $\mathbf{KB}$ is sound with respect to the class
$\mathbb{BSFR}_2$ of all two-sorted bidirectional models in an arbitrary world universe `u`. -/
theorem kb_sound_class {I : Type v} {P : Sort₂ → Type w} [∀ s, Nonempty (P s)]
    {s : Sort₂} {Φ : Set (MSFormula (bidirectionalSig I) P s)}
    {φ : MSFormula (bidirectionalSig I) P s}
    (hprov : MSSetProvable (kbLogic I P) Φ φ) :
    SemConseq (fun M : MSModel.{0, v, w, u} (bidirectionalSig I) P ↦
      IsBidirectionalMSFrame M.frame) Φ φ :=
  fun M hF w hΦ ↦ kb_sound hF hprov M rfl w hΦ

theorem kbLogic_consistent (I : Type v) (P : Sort₂ → Type w) [∀ s, Nonempty (P s)]
    (s : Sort₂) :
    MSConsistent (kbLogic I P) (∅ : Set (MSFormula (bidirectionalSig I) P s)) := by
  intro hbot
  let F₀ : BidirectionalFrame.{0, v} I :=
    { W₁ := PUnit
      W₂ := PUnit
      nonempty₁ := ⟨PUnit.unit⟩
      nonempty₂ := ⟨PUnit.unit⟩
      rel := fun _ ↦ ⊤ }
  have hsound := kb_sound (isBidirectionalMSFrame_toMSFrame F₀) hbot
  have hsat := hsound ⟨F₀.toMSFrame, fun _ _ ↦ ∅⟩ rfl (by cases s <;> exact PUnit.unit)
    (fun _ h ↦ False.elim h)
  exact MSModel.not_satisfies_botOf hsat

/-- Lemma used in Theorem 4 (`pmbdlc`): the canonical frame of $\mathbf{KB}$ is a two-sorted
bidirectional frame ($R_{\sigma^{-1}}^{\mathbf{KB}} = (R_\sigma^{\mathbf{KB}})^{-1}$). -/
theorem isBidirectionalMSFrame_canonicalMSModel (I : Type v) (P : Sort₂ → Type w)
    [∀ s, Nonempty (P s)] :
    IsBidirectionalMSFrame (canonicalMSModel (kbLogic I P) (kbLogic_consistent I P)).frame := by
  intro σ x y
  constructor
  · intro hrel ψ hψ
    have hψ' : singTuple (ψ ⟨0, by simp⟩) = ψ := singTuple_eq ψ
    rw [← hψ']
    set φ : MSFormula (bidirectionalSig I) P .s₂ := ψ ⟨0, by simp⟩
    have hφy : φ ∈ y.1 := hψ ⟨0, by simp⟩
    let θ : ∀ s' : Sort₂, P s' → MSFormula (bidirectionalSig I) P s' := fun s' _ ↦
      match s' with
      | .s₁ => MSFormula.var (Classical.arbitrary (P .s₁))
      | .s₂ => φ
    have hb2 : MSProvable (kbLogic I P) (φ.imp (biBox σ (biDiaInv σ φ))) := by
      have hsub := MSProvable.axiom_subst (Λ := kbLogic I P)
        (KBAxiom.b₂ σ (Classical.arbitrary (P .s₂))) θ
      have heq : MSFormula.subst θ
          ((MSFormula.var (Classical.arbitrary (P .s₂))).imp
            (biBox σ (biDiaInv σ (MSFormula.var (Classical.arbitrary (P .s₂)))))) =
          φ.imp (biBox σ (biDiaInv σ φ)) := by
        simp only [MSFormula.imp_def, MSFormula.subst_neg, MSFormula.subst_and, biBox_def,
          MSFormula.subst_box]
        congr 4
        funext ⟨i, hi⟩
        match i with
        | 0 =>
          simp only [singTuple_mk_zero, biDiaInv_def, MSFormula.subst_dia]
          congr 1
          funext ⟨j, hj⟩
          match j with
          | 0 => rfl
      rwa [heq] at hsub
    have hbox : biBox σ (biDiaInv σ φ) ∈ y.1 :=
      y.2.mem_of_setProvable (msSetProvable_mp (msSetProvable_mem _ hφy)
        (msSetProvable_of_msProvable y.1 hb2))
    obtain ⟨⟨i, hi_lt⟩, hi⟩ := (canonicalMSModel_box_iff (kbLogic I P) (Sum.inl σ) y
      (singTuple x)).mp hrel (singTuple (biDiaInv σ φ)) hbox
    match i with
    | 0 => exact hi
  · intro hrel ψ hψ
    have hψ' : singTuple (ψ ⟨0, by simp⟩) = ψ := singTuple_eq ψ
    rw [← hψ']
    set φ : MSFormula (bidirectionalSig I) P .s₁ := ψ ⟨0, by simp⟩
    have hφx : φ ∈ x.1 := hψ ⟨0, by simp⟩
    let θ : ∀ s' : Sort₂, P s' → MSFormula (bidirectionalSig I) P s' := fun s' _ ↦
      match s' with
      | .s₁ => φ
      | .s₂ => MSFormula.var (Classical.arbitrary (P .s₂))
    have hb1 : MSProvable (kbLogic I P) (φ.imp (biBoxInv σ (biDia σ φ))) := by
      have hsub := MSProvable.axiom_subst (Λ := kbLogic I P)
        (KBAxiom.b₁ σ (Classical.arbitrary (P .s₁))) θ
      have heq : MSFormula.subst θ
          ((MSFormula.var (Classical.arbitrary (P .s₁))).imp
            (biBoxInv σ (biDia σ (MSFormula.var (Classical.arbitrary (P .s₁)))))) =
          φ.imp (biBoxInv σ (biDia σ φ)) := by
        simp only [MSFormula.imp_def, MSFormula.subst_neg, MSFormula.subst_and, biBoxInv_def,
          MSFormula.subst_box]
        congr 4
        funext ⟨i, hi⟩
        match i with
        | 0 =>
          simp only [singTuple_mk_zero, biDia_def, MSFormula.subst_dia]
          congr 1
          funext ⟨j, hj⟩
          match j with
          | 0 => rfl
      rwa [heq] at hsub
    have hbox : biBoxInv σ (biDia σ φ) ∈ x.1 :=
      x.2.mem_of_setProvable (msSetProvable_mp (msSetProvable_mem _ hφx)
        (msSetProvable_of_msProvable x.1 hb1))
    obtain ⟨⟨i, hi_lt⟩, hi⟩ := (canonicalMSModel_box_iff (kbLogic I P) (Sum.inr σ) x
      (singTuple y)).mp hrel (singTuple (biDia σ φ)) hbox
    match i with
    | 0 => exact hi

/-- Theorem 4 (`pmbdlc`): $\mathbf{KB}$ is strongly complete with respect to the class
$\mathbb{BSFR}_2$ of all two-sorted bidirectional models. -/
theorem kb_strongly_complete {I : Type v} {P : Sort₂ → Type w} [∀ s, Nonempty (P s)]
    {s : Sort₂} (Φ : Set (MSFormula (bidirectionalSig I) P s))
    (φ : MSFormula (bidirectionalSig I) P s) :
    SemConseq (fun M : MSModel.{0, v, w, max v w} (bidirectionalSig I) P ↦
      IsBidirectionalMSFrame M.frame) Φ φ →
      MSSetProvable (kbLogic I P) Φ φ := by
  refine (strongComplete_iff_consistent_satisfiable
    (fun M : MSModel.{0, v, w, max v w} (bidirectionalSig I) P ↦
      IsBidirectionalMSFrame M.frame)).mpr ?_ Φ φ
  intro s' Γ hΓ
  obtain ⟨w, hw⟩ := canonicalMSModel_satisfiesSet (kbLogic_consistent I P) hΓ
  exact ⟨canonicalMSModel (kbLogic I P) (kbLogic_consistent I P),
    isBidirectionalMSFrame_canonicalMSModel I P, w, hw⟩

/-- Theorems 3 and 4 (`pmbdls`, `pmbdlc`): $\mathbf{KB}$ is sound and strongly complete with
respect to the class $\mathbb{BSFR}_2$ of all two-sorted bidirectional models at any world universe
`max v w u`. -/
theorem kb_sound_and_strongly_complete {I : Type v} {P : Sort₂ → Type w} [∀ s, Nonempty (P s)]
    {s : Sort₂} (Φ : Set (MSFormula (bidirectionalSig I) P s))
    (φ : MSFormula (bidirectionalSig I) P s) :
    MSSetProvable (kbLogic I P) Φ φ ↔
      SemConseq (fun M : MSModel.{0, v, w, max v w u} (bidirectionalSig I) P ↦
        IsBidirectionalMSFrame M.frame) Φ φ := by
  constructor
  · exact kb_sound_class
  · intro hconseq
    refine (strongComplete_iff_consistent_satisfiable
      (fun M : MSModel.{0, v, w, max v w u} (bidirectionalSig I) P ↦
        IsBidirectionalMSFrame M.frame)).mpr ?_ Φ φ hconseq
    intro s' Γ hΓ
    obtain ⟨w, hw⟩ := canonicalMSModel_satisfiesSet (kbLogic_consistent I P) hΓ
    exact ⟨uliftMSModel.{0, v, w, max v w, u}
      (canonicalMSModel (kbLogic I P) (kbLogic_consistent I P)),
      isBidirectionalMSFrame_ulift (isBidirectionalMSFrame_canonicalMSModel I P),
      ULift.up w, (uliftMSModel_satisfiesSet_iff _ w Γ).mpr hw⟩

end LogicKB

section RoughLogic

/-- The bidirectional signature $(\{s_1, s_2\}, \{\lozenge, \lozenge^{-1}\})$ for rough concepts.
-/
abbrev rsSig : ManySortedSignature.{0, 0} := bidirectionalSig Unit

/-- Formulas $Fm(\mathbf{RS}) = \{Fm(\mathbf{RS})_{s_1}, Fm(\mathbf{RS})_{s_2}\}$. -/
abbrev RSFormula (P : Sort₂ → Type w) : Sort₂ → Type w := MSFormula rsSig P

/-- Possibility modality $\lozenge \phi$ for $\phi \in Fm(\mathbf{RS})_{s_1}$. -/
abbrev rsDia {P : Sort₂ → Type w} (φ : RSFormula P .s₁) : RSFormula P .s₂ := biDia () φ

/-- Converse possibility modality $\lozenge^{-1} \psi$ for $\psi \in Fm(\mathbf{RS})_{s_2}$. -/
abbrev rsDiaInv {P : Sort₂ → Type w} (ψ : RSFormula P .s₂) : RSFormula P .s₁ := biDiaInv () ψ

/-- Necessity modality $\square \phi$ for $\phi \in Fm(\mathbf{RS})_{s_1}$. -/
abbrev rsBox {P : Sort₂ → Type w} (φ : RSFormula P .s₁) : RSFormula P .s₂ := biBox () φ

/-- Definitional expansion of `rsBox`. -/
lemma rsBox_def {P : Sort₂ → Type w} (φ : RSFormula P .s₁) :
    rsBox φ = biBox () φ := rfl

/-- Converse necessity modality $\square^{-1} \psi$ for $\psi \in Fm(\mathbf{RS})_{s_2}$. -/
abbrev rsBoxInv {P : Sort₂ → Type w} (ψ : RSFormula P .s₂) : RSFormula P .s₁ := biBoxInv () ψ

/-- Definitional expansion of `rsBoxInv`. -/
lemma rsBoxInv_def {P : Sort₂ → Type w} (ψ : RSFormula P .s₂) :
    rsBoxInv ψ = biBoxInv () ψ := rfl

/-- The logic $\mathbf{KB}_2$ over the rough-set signature `rsSig`. -/
abbrev kb2Logic (P : Sort₂ → Type w) : MSLogic rsSig P := kbLogic Unit P

/-- Bijective correspondence $(G, M, I) \mapsto (G, M, I^{-1}, I)$ from formal contexts
`I : SetRel G M` (`[Nonempty G] [Nonempty M]`) to $\mathcal{SF}_2$ bidirectional frames. -/
abbrev contextToBidirectionalFrame {G M : Type u} [Nonempty G] [Nonempty M] (I : SetRel G M) :
    BidirectionalFrame.{u, 0} Unit where
  W₁ := G
  W₂ := M
  nonempty₁ := inferInstance
  nonempty₂ := inferInstance
  rel _ := I.inv

/-- Inverse correspondence from $\mathcal{SF}_2$ bidirectional frames to formal contexts. -/
def bidirectionalFrameToContext (F : BidirectionalFrame.{u, 0} Unit) : SetRel F.W₁ F.W₂ :=
  (F.rel ()).inv

theorem contextToBidirectionalFrame_leftInverse {G M : Type u} [Nonempty G] [Nonempty M]
    (I : SetRel G M) :
    bidirectionalFrameToContext (contextToBidirectionalFrame I) = I := by
  ext p
  rfl

theorem contextToBidirectionalFrame_rightInverse (F : BidirectionalFrame.{u, 0} Unit) :
    @contextToBidirectionalFrame F.W₁ F.W₂ F.nonempty₁ F.nonempty₂
      (bidirectionalFrameToContext F) = F := by
  cases F with
  | mk W₁ W₂ h₁ h₂ rel =>
    simp only [contextToBidirectionalFrame, bidirectionalFrameToContext,
      BidirectionalFrame.mk.injEq, heq_eq_eq, true_and]
    funext ⟨⟩
    ext p
    rfl

private lemma satisfies_of_frame_eq {sig : ManySortedSignature.{0, v}} {P : sig.S → Type w}
    {F₁ F₂ : MSFrame.{0, v, u} sig} (hF : F₁ = F₂)
    {s : sig.S} {Φ : Set (MSFormula sig P s)} {φ : MSFormula sig P s}
    (h₁ : ∀ (v : MSValuation sig P F₁) (w : F₁.W s),
      (MSModel.mk F₁ v).SatisfiesSet w Φ → (MSModel.mk F₁ v).Satisfies w φ)
    (v : MSValuation sig P F₂) (w : F₂.W s)
    (hΦ : (MSModel.mk F₂ v).SatisfiesSet w Φ) :
    (MSModel.mk F₂ v).Satisfies w φ := by
  subst hF
  exact h₁ v w hΦ

/-- Soundness and strong completeness of $\mathbf{KB}_2$ with respect to the class $\mathcal{SF}_2$
of all two-sorted bidirectional frames (`main.tex`, line 288). -/
theorem kb2_sound_and_strongly_complete {P : Sort₂ → Type w} [∀ s, Nonempty (P s)]
    {s : Sort₂} (Φ : Set (RSFormula P s)) (φ : RSFormula P s) :
    MSSetProvable (kb2Logic P) Φ φ ↔
      SemConseq (fun M : MSModel.{0, 0, w, max w u} rsSig P ↦
        IsBidirectionalMSFrame M.frame) Φ φ :=
  kb_sound_and_strongly_complete Φ φ

/-- Soundness and strong completeness of $\mathbf{KB}_2$ with respect to the class $\mathcal{K}$
of all formal contexts (`main.tex`, line 288). -/
theorem kb2_sound_and_strongly_complete_contexts {P : Sort₂ → Type w} [∀ s, Nonempty (P s)]
    {s : Sort₂} (Φ : Set (RSFormula P s)) (φ : RSFormula P s) :
    MSSetProvable (kb2Logic P) Φ φ ↔
      ∀ (G M : Type w) [Nonempty G] [Nonempty M] (I : SetRel G M)
        (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame)
        (w : (contextToBidirectionalFrame I).toMSFrame.W s),
        (MSModel.mk _ v).SatisfiesSet w Φ → (MSModel.mk _ v).Satisfies w φ := by
  constructor
  · intro hprov G M _ _ I v w hΦ
    exact kb_sound (isBidirectionalMSFrame_toMSFrame (contextToBidirectionalFrame I))
      hprov ⟨(contextToBidirectionalFrame I).toMSFrame, v⟩ rfl w hΦ
  · intro hsem
    refine kb_strongly_complete Φ φ ?_
    rintro ⟨F, v⟩ hF w hΦ
    let BF : BidirectionalFrame.{w, 0} Unit := toBidirectionalFrame F
    have hEq : (@contextToBidirectionalFrame BF.W₁ BF.W₂ BF.nonempty₁ BF.nonempty₂
        (bidirectionalFrameToContext BF)).toMSFrame = F := by
      rw [contextToBidirectionalFrame_rightInverse BF]
      exact hF.toBidirectionalFrame_toMSFrame
    exact satisfies_of_frame_eq hEq
      (@hsem BF.W₁ BF.W₂ BF.nonempty₁ BF.nonempty₂ (bidirectionalFrameToContext BF)) v w hΦ

section Proposition4AndDef7

variable {G M : Type u} [Nonempty G] [Nonempty M] {P : Sort₂ → Type w}

/-- Proposition 4(i), first identity: $[[\lozenge \phi]]_{\mathfrak{M}} = [[\phi]]^{\lozenge}$. -/
theorem truthSet_rsDia_eq (I : SetRel G M)
    (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame)
    (φ : RSFormula P .s₁) :
    (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet (rsDia φ) =
      approxDia I ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet φ) := by
  ext m
  simp only [MSModel.truthSet_def, rsDia, satisfies_biDia, Set.mem_ofPred_eq,
    approxDia_def, SetRel.mem_inv]
  exact exists_congr fun _ ↦ and_comm

/-- Proposition 4(i), second identity: $[[\square \phi]]_{\mathfrak{M}} = [[\phi]]^{\square}$. -/
theorem truthSet_rsBox_eq (I : SetRel G M)
    (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame)
    (φ : RSFormula P .s₁) :
    (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet (rsBox φ) =
      approxBox I ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet φ) := by
  ext m
  simp only [MSModel.truthSet_def, rsBox, satisfies_biBox, singTuple, Set.mem_ofPred_eq,
    approxBox_def, SetRel.mem_inv]

/-- Proposition 4(ii), first identity:
$[[\lozenge^{-1} \psi]]_{\mathfrak{M}} = [[\psi]]^{\lozenge^{-1}}$. -/
theorem truthSet_rsDiaInv_eq (I : SetRel G M)
    (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame)
    (ψ : RSFormula P .s₂) :
    (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet (rsDiaInv ψ) =
      approxDiaInv I ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet ψ) := by
  ext g
  simp only [MSModel.truthSet_def, rsDiaInv, satisfies_biDiaInv, Set.mem_ofPred_eq,
    approxDiaInv_def, SetRel.inv_inv]
  exact exists_congr fun _ ↦ and_comm

/-- Proposition 4(ii), second identity:
$[[\square^{-1} \psi]]_{\mathfrak{M}} = [[\psi]]^{\square^{-1}}$. -/
theorem truthSet_rsBoxInv_eq (I : SetRel G M)
    (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame)
    (ψ : RSFormula P .s₂) :
    (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet (rsBoxInv ψ) =
      approxBoxInv I ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet ψ) := by
  ext g
  simp only [MSModel.truthSet_def, rsBoxInv, satisfies_biBoxInv, singTuple, Set.mem_ofPred_eq,
    approxBoxInv_def, SetRel.inv_inv]

/-- Definition 7(a), first part:
$Fm_{PC_{ext}} := \{\phi \in Fm(\mathbf{RS})_{s_1} \mid \models^{\mathfrak{C}}_{s_1}
\square^{-1}\lozenge\phi \leftrightarrow \phi\}$. -/
def fmPCExt (I : SetRel G M) : Set (RSFormula P .s₁) :=
  {φ | ValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((rsBoxInv (rsDia φ)).iff φ)}

/-- Membership characterization for `fmPCExt`. -/
lemma mem_fmPCExt_iff (I : SetRel G M) (φ : RSFormula P .s₁) :
    φ ∈ fmPCExt I ↔
      ValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((rsBoxInv (rsDia φ)).iff φ) :=
  Iff.rfl

/-- Definition 7(a), second part:
$Fm_{PC_{int}} := \{\psi \in Fm(\mathbf{RS})_{s_2} \mid \models^{\mathfrak{C}}_{s_2}
\lozenge\square^{-1}\psi \leftrightarrow \psi\}$. -/
def fmPCInt (I : SetRel G M) : Set (RSFormula P .s₂) :=
  {ψ | ValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((rsDia (rsBoxInv ψ)).iff ψ)}

/-- Membership characterization for `fmPCInt`. -/
lemma mem_fmPCInt_iff (I : SetRel G M) (ψ : RSFormula P .s₂) :
    ψ ∈ fmPCInt I ↔
      ValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((rsDia (rsBoxInv ψ)).iff ψ) :=
  Iff.rfl

/-- Definition 7(b), first part:
$Fm_{OC_{ext}} := \{\phi \in Fm(\mathbf{RS})_{s_1} \mid \models^{\mathfrak{C}}_{s_1}
\lozenge^{-1}\square\phi \leftrightarrow \phi\}$. -/
def fmOCExt (I : SetRel G M) : Set (RSFormula P .s₁) :=
  {φ | ValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((rsDiaInv (rsBox φ)).iff φ)}

/-- Membership characterization for `fmOCExt`. -/
lemma mem_fmOCExt_iff (I : SetRel G M) (φ : RSFormula P .s₁) :
    φ ∈ fmOCExt I ↔
      ValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((rsDiaInv (rsBox φ)).iff φ) :=
  Iff.rfl

/-- Definition 7(b), second part:
$Fm_{OC_{int}} := \{\psi \in Fm(\mathbf{RS})_{s_2} \mid \models^{\mathfrak{C}}_{s_2}
\square\lozenge^{-1}\psi \leftrightarrow \psi\}$. -/
def fmOCInt (I : SetRel G M) : Set (RSFormula P .s₂) :=
  {ψ | ValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((rsBox (rsDiaInv ψ)).iff ψ)}

/-- Membership characterization for `fmOCInt`. -/
lemma mem_fmOCInt_iff (I : SetRel G M) (ψ : RSFormula P .s₂) :
    ψ ∈ fmOCInt I ↔
      ValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((rsBox (rsDiaInv ψ)).iff ψ) :=
  Iff.rfl

/-- Definition 7(c):
$Fm_{PC} := \{(\phi, \psi) \mid \phi \in Fm_{PC_{ext}}, \psi \in Fm_{PC_{int}},
\models^{\mathfrak{C}}_{s_1} \phi \leftrightarrow \square^{-1}\psi,
\models^{\mathfrak{C}}_{s_2} \lozenge\phi \leftrightarrow \psi\}$. -/
def fmPC (I : SetRel G M) : Set (RSFormula P .s₁ × RSFormula P .s₂) :=
  {p | p.1 ∈ fmPCExt I ∧ p.2 ∈ fmPCInt I ∧
    ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (p.1.iff (rsBoxInv p.2)) ∧
    ValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((rsDia p.1).iff p.2)}

/-- Membership characterization for `fmPC`. -/
lemma mem_fmPC_iff (I : SetRel G M) (p : RSFormula P .s₁ × RSFormula P .s₂) :
    p ∈ fmPC I ↔ p.1 ∈ fmPCExt I ∧ p.2 ∈ fmPCInt I ∧
      ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (p.1.iff (rsBoxInv p.2)) ∧
      ValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((rsDia p.1).iff p.2) :=
  Iff.rfl

/-- Definition 7(d):
$Fm_{OC} := \{(\phi, \psi) \mid \phi \in Fm_{OC_{ext}}, \psi \in Fm_{OC_{int}},
\models^{\mathfrak{C}}_{s_1} \phi \leftrightarrow \lozenge^{-1}\psi,
\models^{\mathfrak{C}}_{s_2} \square\phi \leftrightarrow \psi\}$. -/
def fmOC (I : SetRel G M) : Set (RSFormula P .s₁ × RSFormula P .s₂) :=
  {p | p.1 ∈ fmOCExt I ∧ p.2 ∈ fmOCInt I ∧
    ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (p.1.iff (rsDiaInv p.2)) ∧
    ValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((rsBox p.1).iff p.2)}

/-- Membership characterization for `fmOC`. -/
lemma mem_fmOC_iff (I : SetRel G M) (p : RSFormula P .s₁ × RSFormula P .s₂) :
    p ∈ fmOC I ↔ p.1 ∈ fmOCExt I ∧ p.2 ∈ fmOCInt I ∧
      ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (p.1.iff (rsDiaInv p.2)) ∧
      ValidOnFrame (contextToBidirectionalFrame I).toMSFrame ((rsBox p.1).iff p.2) :=
  Iff.rfl

/-- Every pair $(\phi, \psi) \in Fm_{PC}$ yields a property-oriented concept
$([[\phi]]_{\mathfrak{M}}, [[\psi]]_{\mathfrak{M}}) \in \mathcal{PC}$ in any valuation. -/
def fmPCToPropertyConcept (I : SetRel G M)
    (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame)
    {φ : RSFormula P .s₁} {ψ : RSFormula P .s₂} (hp : (φ, ψ) ∈ fmPC I) :
    PropertyOrientedConcept I where
  extent := (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet φ
  intent := (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet ψ
  approxDia_extent := by
    rw [← truthSet_rsDia_eq I v φ]
    ext m
    exact MSModel.satisfies_iff.mp (hp.2.2.2 v m)
  approxBoxInv_intent := by
    rw [← truthSet_rsBoxInv_eq I v ψ]
    ext g
    exact (MSModel.satisfies_iff.mp (hp.2.2.1 v g)).symm

/-- Every pair $(\phi, \psi) \in Fm_{OC}$ yields an object-oriented concept
$([[\phi]]_{\mathfrak{M}}, [[\psi]]_{\mathfrak{M}}) \in \mathcal{OC}$ in any valuation. -/
def fmOCToObjectConcept (I : SetRel G M)
    (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame)
    {φ : RSFormula P .s₁} {ψ : RSFormula P .s₂} (hp : (φ, ψ) ∈ fmOC I) :
    ObjectOrientedConcept I where
  extent := (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet φ
  intent := (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet ψ
  objNec_extent := by
    change approxBox I _ = _
    rw [← truthSet_rsBox_eq I v φ]
    ext m
    exact MSModel.satisfies_iff.mp (hp.2.2.2 v m)
  propPos_intent := by
    change approxDiaInv I _ = _
    rw [← truthSet_rsDiaInv_eq I v ψ]
    ext g
    exact (MSModel.satisfies_iff.mp (hp.2.2.1 v g)).symm

end Proposition4AndDef7

/-- Unconditional finite non-degeneracy witness: a concrete `BidirectionalFrame` on `Fin 2 × Fin 2`
induced by a proper nonempty incidence relation `I : SetRel (Fin 2) (Fin 2)` satisfies
`IsBidirectionalMSFrame` and reconstructs `I`. -/
theorem bidirectionalFrame_nontrivial_witness :
    ∃ (I : SetRel (Fin 2) (Fin 2)),
      I ≠ ⊥ ∧ I ≠ ⊤ ∧
        IsBidirectionalMSFrame (contextToBidirectionalFrame I).toMSFrame ∧
        bidirectionalFrameToContext (contextToBidirectionalFrame I) = I := by
  let I : SetRel (Fin 2) (Fin 2) := {p : Fin 2 × Fin 2 | p.1 = 0 ∨ p.2 = 0}
  refine ⟨I, ?_, ?_,
    isBidirectionalMSFrame_toMSFrame (contextToBidirectionalFrame I),
    contextToBidirectionalFrame_leftInverse I⟩
  · intro h
    have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ I := Or.inl rfl
    rw [h] at h00
    exact h00
  · intro h
    have h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ I := by
      rw [h]
      trivial
    rcases h11 with h1 | h1 <;> exact absurd h1 (by decide)

end RoughLogic

end Papers.arxiv_2309_04115
