module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, "Model Theory of
   Ultrafinitism II: Deconstructing the Term Model (First Draft)", arXiv:2311.17931 (v1),
   https://arxiv.org/abs/2311.17931v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17931.SequentAndSoundness

/-!
# Canonical Model, Saturation Lemma, and Main Semantic Lemma Refutations

Formalizes bounded-complexity formulas over constant-extended signatures `L[[C]]` (`mCF`),
bi-theories (`BiTheory`), repleteness (`BiTheory.IsReplete`), the canonical structure
(`CanonicalWorld`, `canonicalRel`, `CanonicalModel`, `CanonicalForces`), and standard-axiom
disproofs of the tree property, the Saturation Lemma, and the Main Semantic Lemma from Section 3
(`main.tex:253-354`) of `arXiv:2311.17931v1`.

## Main declarations

- `usesConstantsIn`, `InMCF`, `mCF`, `termComplexity`: bounded-complexity closed formulas over
  `FirstOrder.Language.withConstants` (`L[[C]]`) using constants in `S ⊆ S₀`.
- `BiTheory`, `BiTheory.IsConsistent`, `BiTheory.IsComplete`, `BiTheory.IsExClosed`,
  `BiTheory.IsReplete`: depth-`m` bi-theories supporting both implicational (`[] ⊢ ∧Γ₀ → ∨Δ₀`) and
  sequent (`Γ₀ ⊢ ∨Δ₀`) cut-free consistency under both depth `≤ m` and size `≤ m`.
- `CanonicalWorld`, `canonicalRel`, `canonicalStrictRel`, `CanonicalModel`, `CanonicalForces`:
  the canonical structure of small `m`-replete bi-theories (`0 ≤ m ≤ k`).
- `exists_replete_biTheory_nonempty`: joint non-vacuity of `BiTheory.IsReplete` with nonempty
  constants, `gamma`, and `delta`.
- `canonicalRel_not_tree`: refutation of the rooted-tree predecessor linearity property for
  `canonicalRel` using two incomparable `0`-replete predecessors of a `1`-replete world.
- `chainPropLang`, `chainSeedBiTheory`, `chain_mConsistent`, `saturation_refutation`: refutation
  of the Saturation Lemma for every `m ≥ 5` using an implicational chain of length `r = 2^(m + 2)`
  and the `LJDeriv.usedImpTags` invariant.
- `mainSemantic_unbounded_refutation`, `mainSemantic_bounded_refutation`: refutations of the Main
  Semantic Lemma for both unbounded sentences (`.top` at `m = 0`) and bounded-complexity
  sentences (`Q ∧ Q ∈ 1-CF` at `m = 1`).

## Source correspondence

- `main.tex:253-256` (`m-CF(L_{Ω+S})`): `usesConstantsIn`, `InMCF`, `mCF`.
- `main.tex:257-270` (Bi-theories of depth `m` and repleteness): `BiTheory`,
  `BiTheory.IsConsistent`, `BiTheory.IsComplete`, `BiTheory.IsExClosed`, `BiTheory.IsReplete`.
- `main.tex:273-280` (Canonical model `M₀`): `CanonicalWorld`, `canonicalRel`,
  `CanonicalModel`, `CanonicalForces`; non-tree property proved in `canonicalRel_not_tree`.
- `main.tex:288-290` (Lemma: Saturation Lemma): refuted by `saturation_refutation` via
  `chain_mConsistent`.
- `main.tex:301-303` (Lemma: Main Semantic Lemma): refuted by `mainSemantic_unbounded_refutation`
  and `mainSemantic_bounded_refutation`.

## Formalization Notes

- `main.tex:273-280`: the canonical accessibility relation `R₀` (`canonicalRel`) need not form a
  rooted tree; `canonicalRel_not_tree` exhibits a `1`-replete bi-theory lying above two
  incomparable `0`-replete bi-theories.
- `main.tex:288-290` (`Lemma (Saturation Lemma)`): false for every `m ≥ 5`. The finite seed
  bi-theory `chainSeedBiTheory m hm` of complexity `≤ 1 ≤ m` with `r = 2^(m + 2)` implication
  links is `m`-consistent under both depth and size bounds (every cut-free proof of `∧Γ₀ → ∨Δ₀`
  or `Γ₀ ⊢ ∨Δ₀` uses all `r + 1` implication steps, forcing `depth ≥ m + 3` and
  `size ≥ 2^(m + 2) + 2`), yet any `m`-complete extension forces `P₀, ..., P_r, ⊥ ∈ Γ'` via
  depth-`4` / size-`5` modus ponens checks, yielding a depth-`2` / size-`2` contradiction
  `⊥ → P_{r+1}`.
- `main.tex:301-303` (`Lemma (Main Semantic Lemma)`): false both for arbitrary sentences (`.top`
  is forced in every `0`-replete world despite `.top.complexity = 1 > 0` preventing `.top ∈ Γ`)
  and for `m`-CF sentences (`w = (∅, {Q ∧ Q}, 1-CF \ {Q ∧ Q})` is `1`-replete with `Q ∧ Q ∈ Γ`,
  yet `Q ∉ Γ` and no predecessor forces `Q`, so `¬ CanonicalForces M₀ w (Q ∧ Q)`).
-/

public section

namespace Papers.arxiv_2311_17931

open FirstOrder FirstOrder.Language

universe u v w u' v'

/-! ### 1. Constant-Extended Languages, `m-CF`, and Injectivity Helpers -/

/-- Embedding of a nullary relation symbol of `L` into `L[[C]]`. -/
def rel0Sym {L : FirstOrder.Language.{u, v}} {C : Type w} (R : L.Relations 0) :
    L[[C]].Relations 0 :=
  Sum.inl R

lemma rel0Sym_def {L : FirstOrder.Language.{u, v}} {C : Type w} (R : L.Relations 0) :
    (rel0Sym R : L[[C]].Relations 0) = Sum.inl R := by rfl

lemma rel0Sym_injective {L : FirstOrder.Language.{u, v}} {C : Type w} :
    Function.Injective (rel0Sym (L := L) (C := C)) := by
  intro R₁ R₂ h; cases h; rfl

/-- Nullary relation atom in `L[[C]]` lifted from a nullary relation `R : L.Relations 0`. -/
def rel0C {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'} {n : ℕ}
    (R : L.Relations 0) : IntBoundedFormula L[[C]] α n :=
  .rel0 (rel0Sym R)

lemma rel0C_def {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'} {n : ℕ}
    (R : L.Relations 0) :
    (rel0C R : IntBoundedFormula L[[C]] α n) = .rel0 (rel0Sym R) := by rfl

lemma rel0C_eq_rel {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'} {n : ℕ}
    (R : L.Relations 0) :
    (rel0C R : IntBoundedFormula L[[C]] α n) = .rel (rel0Sym R) Fin.elim0 := by
  rw [rel0C_def, IntBoundedFormula.rel0_def]

lemma rel0C_inj {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'} {n : ℕ}
    {R₁ R₂ : L.Relations 0}
    (h : (rel0C R₁ : IntBoundedFormula L[[C]] α n) = rel0C R₂) : R₁ = R₂ := by
  rw [rel0C_eq_rel, rel0C_eq_rel, IntBoundedFormula.rel.injEq] at h
  exact rel0Sym_injective (eq_of_heq h.2.1)

@[simp] lemma complexity_rel0C {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'}
    {n : ℕ} (R : L.Relations 0) :
    (rel0C R : IntBoundedFormula L[[C]] α n).complexity = 0 := by
  rw [rel0C_def, IntBoundedFormula.complexity_rel0]

@[simp] lemma liftSentence_rel0C {L : FirstOrder.Language.{u, v}} {C : Type w}
    (R : L.Relations 0) :
    liftSentence (rel0C R : IntSentence L[[C]]) = rel0C R := by
  rw [rel0C_def, liftSentence_rel0, rel0C_def]

@[simp] lemma evalBool_rel0C {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'}
    (relVal : ∀ {l : ℕ}, L[[C]].Relations l → Bool) {n : ℕ} (R : L.Relations 0) :
    evalBool relVal (rel0C R : IntBoundedFormula L[[C]] α n) = relVal (rel0Sym R) := by
  rw [rel0C_def, evalBool_rel0]

/-- Predicate asserting that a function symbol of `L[[C]]` either belongs to `L` or is a
constant in `S : Finset C`. -/
def fnInConstants {L : FirstOrder.Language.{u, v}} {C : Type w} (S : Finset C) :
    ∀ {l : ℕ}, L[[C]].Functions l → Prop
  | 0, .inl _ => True
  | 0, .inr c => c ∈ S
  | _ + 1, .inl _ => True
  | _ + 1, .inr e => PEmpty.elim e

/-- Predicate asserting that all constants from `C` appearing in a term belong to `S`. -/
def termConstantsIn {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'} (S : Finset C) :
    L[[C]].Term α → Prop
  | .var _ => True
  | .func f ts => fnInConstants S f ∧ ∀ i, termConstantsIn S (ts i)

lemma termConstantsIn_mono {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'}
    {S₁ S₂ : Finset C} (hS : S₁ ⊆ S₂) :
    ∀ {t : L[[C]].Term α}, termConstantsIn S₁ t → termConstantsIn S₂ t
  | .var _, h => h
  | .func (l := 0) (.inl _) _, _ => ⟨trivial, fun i ↦ Fin.elim0 i⟩
  | .func (l := 0) (.inr _) _, h => ⟨hS h.1, fun i ↦ Fin.elim0 i⟩
  | .func (l := _ + 1) (.inl _) _ts, h =>
      ⟨trivial, fun i ↦ termConstantsIn_mono hS (h.2 i)⟩
  | .func (l := _ + 1) (.inr e) _, _ => PEmpty.elim e

/-- Predicate asserting that all constants from `C` appearing in a bounded formula belong to
`S`. -/
def usesConstantsIn {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'}
    (S : Finset C) : ∀ {n : ℕ}, IntBoundedFormula L[[C]] α n → Prop
  | _, .falsum => True
  | _, .equal t₁ t₂ => termConstantsIn S t₁ ∧ termConstantsIn S t₂
  | _, .rel _ ts => ∀ i, termConstantsIn S (ts i)
  | _, .and φ ψ => usesConstantsIn S φ ∧ usesConstantsIn S ψ
  | _, .or φ ψ => usesConstantsIn S φ ∧ usesConstantsIn S ψ
  | _, .imp φ ψ => usesConstantsIn S φ ∧ usesConstantsIn S ψ
  | _, .all φ => usesConstantsIn S φ
  | _, .ex φ => usesConstantsIn S φ

@[simp] lemma usesConstantsIn_falsum {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'}
    (S : Finset C) {n : ℕ} :
    usesConstantsIn S (.falsum : IntBoundedFormula L[[C]] α n) := trivial

@[simp] lemma usesConstantsIn_rel0 {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'}
    (S : Finset C) {n : ℕ} (R : L[[C]].Relations 0) :
    usesConstantsIn S (.rel0 R : IntBoundedFormula L[[C]] α n) := by
  rw [IntBoundedFormula.rel0_def]
  exact fun i ↦ Fin.elim0 i

@[simp] lemma usesConstantsIn_rel0C {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'}
    (S : Finset C) {n : ℕ} (R : L.Relations 0) :
    usesConstantsIn S (rel0C R : IntBoundedFormula L[[C]] α n) := by
  rw [rel0C_def]
  exact usesConstantsIn_rel0 S (rel0Sym R)

@[simp] lemma usesConstantsIn_and {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'}
    (S : Finset C) {n : ℕ} (φ ψ : IntBoundedFormula L[[C]] α n) :
    usesConstantsIn S (.and φ ψ) ↔ usesConstantsIn S φ ∧ usesConstantsIn S ψ := Iff.rfl

@[simp] lemma usesConstantsIn_or {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'}
    (S : Finset C) {n : ℕ} (φ ψ : IntBoundedFormula L[[C]] α n) :
    usesConstantsIn S (.or φ ψ) ↔ usesConstantsIn S φ ∧ usesConstantsIn S ψ := Iff.rfl

@[simp] lemma usesConstantsIn_imp {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'}
    (S : Finset C) {n : ℕ} (φ ψ : IntBoundedFormula L[[C]] α n) :
    usesConstantsIn S (.imp φ ψ) ↔ usesConstantsIn S φ ∧ usesConstantsIn S ψ := Iff.rfl

@[simp] lemma usesConstantsIn_top {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'}
    (S : Finset C) {n : ℕ} :
    usesConstantsIn S (.top : IntBoundedFormula L[[C]] α n) := by
  rw [IntBoundedFormula.top_def, usesConstantsIn_imp]
  exact ⟨trivial, trivial⟩

@[simp] lemma usesConstantsIn_neg {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'}
    (S : Finset C) {n : ℕ} (φ : IntBoundedFormula L[[C]] α n) :
    usesConstantsIn S φ.neg ↔ usesConstantsIn S φ := by
  rw [IntBoundedFormula.neg_def, usesConstantsIn_imp, and_iff_left (usesConstantsIn_falsum S)]

lemma usesConstantsIn_mono {L : FirstOrder.Language.{u, v}} {C : Type w} {α : Type u'}
    {S₁ S₂ : Finset C} (hS : S₁ ⊆ S₂) :
    ∀ {n : ℕ} {φ : IntBoundedFormula L[[C]] α n},
      usesConstantsIn S₁ φ → usesConstantsIn S₂ φ := by
  intro n φ
  induction φ with
  | falsum => exact fun h ↦ h
  | equal _ _ => exact fun h ↦ ⟨termConstantsIn_mono hS h.1, termConstantsIn_mono hS h.2⟩
  | rel _ _ => exact fun h i ↦ termConstantsIn_mono hS (h i)
  | and _ _ ih₁ ih₂ => exact fun h ↦ ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact fun h ↦ ⟨ih₁ h.1, ih₂ h.2⟩
  | imp _ _ ih₁ ih₂ => exact fun h ↦ ⟨ih₁ h.1, ih₂ h.2⟩
  | all _ ih => exact ih
  | ex _ ih => exact ih

/-- Structural complexity of a first-order term (`0` for variables and constants). -/
def termComplexity {L : FirstOrder.Language.{u, v}} {α : Type u'} : L.Term α → ℕ
  | .var _ => 0
  | .func (l := 0) _ _ => 0
  | .func (l := _ + 1) _ ts => (Finset.univ.sup fun i ↦ termComplexity (ts i)) + 1

/-- Membership predicate for `m-CF(L_{Ω+S})`: closed sentences over `L[[C]]` of structural
complexity at most `m` using only constants from `S`. -/
def InMCF {L : FirstOrder.Language.{u, v}} {C : Type w} (S : Finset C) (m : ℕ)
    (φ : IntSentence L[[C]]) : Prop :=
  φ.complexity ≤ m ∧ usesConstantsIn S φ

/-- The set `m-CF(L_{Ω+S})` of closed sentences of complexity at most `m` using constants in
`S`. -/
def mCF (L : FirstOrder.Language.{u, v}) (C : Type w) (S : Finset C) (m : ℕ) :
    Set (IntSentence L[[C]]) :=
  {φ : IntSentence L[[C]] | InMCF (L := L) (C := C) S m φ}

lemma inMCF_def {L : FirstOrder.Language.{u, v}} {C : Type w} (S : Finset C) (m : ℕ)
    (φ : IntSentence L[[C]]) :
    InMCF S m φ = (φ.complexity ≤ m ∧ usesConstantsIn S φ) := by rfl

@[simp] lemma mem_mCF_iff {L : FirstOrder.Language.{u, v}} {C : Type w} (S : Finset C) (m : ℕ)
    (φ : IntSentence L[[C]]) :
    φ ∈ mCF L C S m ↔ InMCF S m φ := Iff.rfl

lemma inMCF_mono {L : FirstOrder.Language.{u, v}} {C : Type w} {S₁ S₂ : Finset C} {m₁ m₂ : ℕ}
    (hS : S₁ ⊆ S₂) (hm : m₁ ≤ m₂) {φ : IntSentence L[[C]]} (hφ : InMCF S₁ m₁ φ) :
    InMCF S₂ m₂ φ :=
  ⟨le_trans hφ.1 hm, usesConstantsIn_mono hS hφ.2⟩

private lemma sumMap_id_injective {α : Type u'} {β : Type v'} {γ : Type*} {g : α → β}
    (hg : Function.Injective g) : Function.Injective (Sum.map g (id : γ → γ)) := by
  rintro (a | c) (b | d) h
  · simp only [Sum.map_inl, Sum.inl.injEq] at h; exact congrArg Sum.inl (hg h)
  · cases h
  · cases h
  · simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at h; exact congrArg Sum.inr h

lemma termRelabel_injective {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
    {g : α → β} (hg : Function.Injective g) :
    Function.Injective (Term.relabel g : L.Term α → L.Term β) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | var a =>
    cases t₂ with
    | var b => simp only [Term.relabel, Term.var.injEq] at h; exact congrArg Term.var (hg h)
    | func => simp at h
  | func f ts ih =>
    cases t₂ with
    | var => simp at h
    | func f' ts' =>
      simp only [Term.relabel, Term.func.injEq] at h
      rcases h with ⟨rfl, rfl, hts⟩
      congr 1; funext i; exact ih i (congr_fun (eq_of_heq hts) i)

lemma relabel_injective {L : FirstOrder.Language.{u, v}} {α : Type u'} {β : Type v'}
    {g : α → β} (hg : Function.Injective g) :
    ∀ {n : ℕ}, Function.Injective
      (IntBoundedFormula.relabel g : IntBoundedFormula L α n → IntBoundedFormula L β n) := by
  intro n φ₁ φ₂ h
  induction φ₁ with
  | falsum => cases φ₂ <;> simp at h ⊢
  | equal t₁ t₂ =>
    cases φ₂ with
    | equal s₁ s₂ =>
      simp only [IntBoundedFormula.relabel_equal, IntBoundedFormula.equal.injEq] at h
      rw [termRelabel_injective (sumMap_id_injective hg) h.1,
        termRelabel_injective (sumMap_id_injective hg) h.2]
    | _ => simp at h
  | rel R ts =>
    cases φ₂ with
    | rel R' ts' =>
      simp only [IntBoundedFormula.relabel_rel, IntBoundedFormula.rel.injEq] at h
      rcases h with ⟨rfl, rfl, hts⟩
      congr 1; funext i
      exact termRelabel_injective (sumMap_id_injective hg) (congr_fun (eq_of_heq hts) i)
    | _ => simp at h
  | and _ _ ih₁ ih₂ =>
    cases φ₂ with
    | and =>
      simp only [IntBoundedFormula.relabel_and, IntBoundedFormula.and.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => simp at h
  | or _ _ ih₁ ih₂ =>
    cases φ₂ with
    | or =>
      simp only [IntBoundedFormula.relabel_or, IntBoundedFormula.or.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => simp at h
  | imp _ _ ih₁ ih₂ =>
    cases φ₂ with
    | imp =>
      simp only [IntBoundedFormula.relabel_imp, IntBoundedFormula.imp.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => simp at h
  | all _ ih =>
    cases φ₂ with
    | all =>
      simp only [IntBoundedFormula.relabel_all, IntBoundedFormula.all.injEq] at h
      rw [ih h]
    | _ => simp at h
  | ex _ ih =>
    cases φ₂ with
    | ex =>
      simp only [IntBoundedFormula.relabel_ex, IntBoundedFormula.ex.injEq] at h
      rw [ih h]
    | _ => simp at h

lemma liftSentence_injective {L : FirstOrder.Language.{u, v}} :
    Function.Injective (liftSentence : IntSentence L → IntFormula L ℕ) := by
  intro φ₁ φ₂ h
  rw [liftSentence_def, liftSentence_def] at h
  exact relabel_injective (fun a _ ↦ Empty.elim a) h

lemma liftSentence_bigAnd {L : FirstOrder.Language.{u, v}} :
    ∀ Γ₀ : List (IntSentence L),
      liftSentence (IntBoundedFormula.bigAnd Γ₀) =
        IntBoundedFormula.bigAnd (Γ₀.map liftSentence)
  | [] => by simp
  | [_] => by simp
  | φ :: ψ :: rest => by
    simp only [IntBoundedFormula.bigAnd_cons_cons, liftSentence_and, List.map_cons]
    exact congrArg (IntBoundedFormula.and (liftSentence φ))
      (liftSentence_bigAnd (ψ :: rest))

lemma liftSentence_bigOr {L : FirstOrder.Language.{u, v}} :
    ∀ Δ₀ : List (IntSentence L),
      liftSentence (IntBoundedFormula.bigOr Δ₀) =
        IntBoundedFormula.bigOr (Δ₀.map liftSentence)
  | [] => by simp
  | [_] => by simp
  | φ :: ψ :: rest => by
    simp only [IntBoundedFormula.bigOr_cons_cons, liftSentence_or, List.map_cons]
    exact congrArg (IntBoundedFormula.or (liftSentence φ))
      (liftSentence_bigOr (ψ :: rest))

/-! ### 2. Bi-Theories, Repleteness, and the Canonical Model -/

/-- A small depth-`m` bi-theory `(S, Γ, Δ)` over `L[[C]]`, where `S ⊂ S₀` and `Γ, Δ ⊆ m-CF`. -/
structure BiTheory (L : FirstOrder.Language.{u, v}) {C : Type w} (S₀ : Finset C) (m : ℕ) where
  /-- Finite set `S ⊂ S₀` of new constants active at this bi-theory. -/
  constants : Finset C
  /-- Smallness condition `S ⊂ S₀`. -/
  constants_subset : constants ⊂ S₀
  /-- Forced / accepted sentences `Γ ⊆ m-CF(L_{Ω+S})`. -/
  gamma : Set (IntSentence L[[C]])
  /-- Rejected / unforced sentences `Δ ⊆ m-CF(L_{Ω+S})`. -/
  delta : Set (IntSentence L[[C]])
  /-- All sentences in `Γ` have complexity `≤ m` and use only constants in `S`. -/
  gamma_mem_mCF : ∀ φ ∈ gamma, InMCF constants m φ
  /-- All sentences in `Δ` have complexity `≤ m` and use only constants in `S`. -/
  delta_mem_mCF : ∀ φ ∈ delta, InMCF constants m φ

namespace BiTheory

variable {L : FirstOrder.Language.{u, v}} {C : Type w} {S₀ : Finset C} {m : ℕ}

/-- Implicational `m`-consistency measured by `LJDeriv.depth`: no finite `Γ₀ ⊆ Γ` and
`Δ₀ ⊆ Δ` satisfy `[] ⊢ ∧Γ₀ → ∨Δ₀` in depth `≤ m`. -/
def IsImpConsistentDepth (T : BiTheory L S₀ m) : Prop :=
  ¬ ∃ (Γ₀ Δ₀ : List (IntSentence L[[C]]))
      (d : LJDeriv [] (liftSentence
        ((IntBoundedFormula.bigAnd Γ₀).imp (IntBoundedFormula.bigOr Δ₀)))),
      (∀ φ ∈ Γ₀, φ ∈ T.gamma) ∧ (∀ ψ ∈ Δ₀, ψ ∈ T.delta) ∧ d.depth ≤ m

/-- Implicational `m`-consistency measured by `LJDeriv.size`: no finite `Γ₀ ⊆ Γ` and `Δ₀ ⊆ Δ`
satisfy `[] ⊢ ∧Γ₀ → ∨Δ₀` in size `≤ m`. -/
def IsImpConsistentSize (T : BiTheory L S₀ m) : Prop :=
  ¬ ∃ (Γ₀ Δ₀ : List (IntSentence L[[C]]))
      (d : LJDeriv [] (liftSentence
        ((IntBoundedFormula.bigAnd Γ₀).imp (IntBoundedFormula.bigOr Δ₀)))),
      (∀ φ ∈ Γ₀, φ ∈ T.gamma) ∧ (∀ ψ ∈ Δ₀, ψ ∈ T.delta) ∧ d.size ≤ m

/-- Sequent `m`-consistency measured by `LJDeriv.depth`: no finite `Γ₀ ⊆ Γ` and `Δ₀ ⊆ Δ`
satisfy `Γ₀ ⊢ ∨Δ₀` in depth `≤ m`. -/
def IsSeqConsistentDepth (T : BiTheory L S₀ m) : Prop :=
  ¬ ∃ (Γ₀ Δ₀ : List (IntSentence L[[C]]))
      (d : LJDeriv (Γ₀.map liftSentence) (liftSentence (IntBoundedFormula.bigOr Δ₀))),
      (∀ φ ∈ Γ₀, φ ∈ T.gamma) ∧ (∀ ψ ∈ Δ₀, ψ ∈ T.delta) ∧ d.depth ≤ m

/-- Sequent `m`-consistency measured by `LJDeriv.size`: no finite `Γ₀ ⊆ Γ` and `Δ₀ ⊆ Δ`
satisfy `Γ₀ ⊢ ∨Δ₀` in size `≤ m`. -/
def IsSeqConsistentSize (T : BiTheory L S₀ m) : Prop :=
  ¬ ∃ (Γ₀ Δ₀ : List (IntSentence L[[C]]))
      (d : LJDeriv (Γ₀.map liftSentence) (liftSentence (IntBoundedFormula.bigOr Δ₀))),
      (∀ φ ∈ Γ₀, φ ∈ T.gamma) ∧ (∀ ψ ∈ Δ₀, ψ ∈ T.delta) ∧ d.size ≤ m

/-- Full `m`-consistency: holds under both implicational (`[] ⊢ ∧Γ₀ → ∨Δ₀`) and sequent
(`Γ₀ ⊢ ∨Δ₀`) forms and under both proof depth `≤ m` and proof size `≤ m`. -/
def IsConsistent (T : BiTheory L S₀ m) : Prop :=
  T.IsImpConsistentDepth ∧ T.IsImpConsistentSize ∧
    T.IsSeqConsistentDepth ∧ T.IsSeqConsistentSize

/-- `m`-completeness: every sentence in `m-CF(L_{Ω+S})` lies in `Γ` or `Δ`. -/
def IsComplete (T : BiTheory L S₀ m) : Prop :=
  ∀ φ : IntSentence L[[C]], InMCF T.constants m φ → φ ∈ T.gamma ∨ φ ∈ T.delta

/-- `m`-existential closure: every existential sentence `∃ x, ψ(x) ∈ Γ` has a closed witness
term `t` of complexity `< m` using constants in `S` such that `ψ(t) ∈ Γ`. -/
def IsExClosed (T : BiTheory L S₀ m) : Prop :=
  ∀ ψ : IntBoundedFormula L[[C]] Empty 1,
    (.ex ψ : IntSentence L[[C]]) ∈ T.gamma →
    ∃ t : L[[C]].Term Empty,
      termConstantsIn T.constants t ∧ termComplexity t < m ∧ ψ.inst0 t ∈ T.gamma

/-- A depth-`m` bi-theory is `m`-replete iff it is `m`-consistent, `m`-complete, and
`m`-existentially closed. -/
def IsReplete (T : BiTheory L S₀ m) : Prop :=
  T.IsConsistent ∧ T.IsComplete ∧ T.IsExClosed

lemma isConsistent_def (T : BiTheory L S₀ m) :
    T.IsConsistent = (T.IsImpConsistentDepth ∧ T.IsImpConsistentSize ∧
      T.IsSeqConsistentDepth ∧ T.IsSeqConsistentSize) := by rfl

lemma isComplete_def (T : BiTheory L S₀ m) :
    T.IsComplete =
      (∀ φ : IntSentence L[[C]], InMCF T.constants m φ → φ ∈ T.gamma ∨ φ ∈ T.delta) := by rfl

lemma isExClosed_def (T : BiTheory L S₀ m) :
    T.IsExClosed = (∀ ψ : IntBoundedFormula L[[C]] Empty 1,
      (.ex ψ : IntSentence L[[C]]) ∈ T.gamma →
      ∃ t : L[[C]].Term Empty,
        termConstantsIn T.constants t ∧ termComplexity t < m ∧ ψ.inst0 t ∈ T.gamma) := by
  rfl

lemma isReplete_def (T : BiTheory L S₀ m) :
    T.IsReplete = (T.IsConsistent ∧ T.IsComplete ∧ T.IsExClosed) := by rfl

end BiTheory

/-- Worlds of the canonical model of depth `k`: small `m`-replete bi-theories for `0 ≤ m ≤ k`. -/
structure CanonicalWorld (L : FirstOrder.Language.{u, v}) {C : Type w}
    (S₀ : Finset C) (k : ℕ) where
  /-- Consistency depth `m ≤ k` attached to this world. -/
  depth : ℕ
  /-- Depth bound `m ≤ k`. -/
  depth_le : depth ≤ k
  /-- Underlying small depth-`m` bi-theory. -/
  theory : BiTheory L S₀ depth
  /-- Repleteness of the bi-theory. -/
  replete : theory.IsReplete

/-- One-step term generation from `S₁` into `S₂`: every 1-step `L`-function application on
elements of `S₁` has a witness constant in `S₂` recorded by an equality in `Γ₂`. -/
def OneStepClosure {L : FirstOrder.Language.{u, v}} {C : Type w} (S₁ S₂ : Finset C)
    (Γ₂ : Set (IntSentence L[[C]])) : Prop :=
  ∀ {l : ℕ} (f : L.Functions l) (a : Fin l → C), (∀ i, a i ∈ S₁) →
    ∃ c ∈ S₂, IntBoundedFormula.equal
      (.func (Sum.inl f : L[[C]].Functions l) (fun i ↦ (Language.con L (a i)).term))
      (Language.con L c).term ∈ Γ₂

/-- Canonical accessibility relation `R₀` between small replete bi-theories: `S₁ ⊆ S₂`, one-step
term generation from `S₁` into `S₂`, and `Γ₁ ⊆ Γ₂`. -/
def canonicalRel {L : FirstOrder.Language.{u, v}} {C : Type w} {S₀ : Finset C} {k : ℕ}
    (w₁ w₂ : CanonicalWorld L S₀ k) : Prop :=
  w₁.theory.constants ⊆ w₂.theory.constants ∧
    OneStepClosure w₁.theory.constants w₂.theory.constants w₂.theory.gamma ∧
    w₁.theory.gamma ⊆ w₂.theory.gamma

/-- Strict canonical accessibility relation induced by `canonicalRel`. -/
def canonicalStrictRel {L : FirstOrder.Language.{u, v}} {C : Type w} {S₀ : Finset C} {k : ℕ}
    (w₁ w₂ : CanonicalWorld L S₀ k) : Prop :=
  canonicalRel w₁ w₂ ∧ ¬ canonicalRel w₂ w₁

lemma canonicalRel_def {L : FirstOrder.Language.{u, v}} {C : Type w} {S₀ : Finset C} {k : ℕ}
    (w₁ w₂ : CanonicalWorld L S₀ k) :
    canonicalRel w₁ w₂ = (w₁.theory.constants ⊆ w₂.theory.constants ∧
      OneStepClosure w₁.theory.constants w₂.theory.constants w₂.theory.gamma ∧
      w₁.theory.gamma ⊆ w₂.theory.gamma) := by rfl

lemma canonicalStrictRel_def {L : FirstOrder.Language.{u, v}} {C : Type w} {S₀ : Finset C}
    {k : ℕ} (w₁ w₂ : CanonicalWorld L S₀ k) :
    canonicalStrictRel w₁ w₂ = (canonicalRel w₁ w₂ ∧ ¬ canonicalRel w₂ w₁) := by rfl

/-- The canonical structure `M₀` of depth `k` over language `L` and constant pool `S₀`. -/
structure CanonicalModel (L : FirstOrder.Language.{u, v}) {C : Type w}
    (S₀ : Finset C) (k : ℕ) where
  /-- Accessibility relation `R₀` on canonical worlds. -/
  rel : CanonicalWorld L S₀ k → CanonicalWorld L S₀ k → Prop
  /-- Strict accessibility relation on canonical worlds. -/
  strictRel : CanonicalWorld L S₀ k → CanonicalWorld L S₀ k → Prop

/-- The standard canonical model `M₀` of depth `k`. -/
def canonicalModel (L : FirstOrder.Language.{u, v}) {C : Type w}
    (S₀ : Finset C) (k : ℕ) : CanonicalModel L S₀ k where
  rel := canonicalRel (L := L) (S₀ := S₀) (k := k)
  strictRel := canonicalStrictRel (L := L) (S₀ := S₀) (k := k)

lemma canonicalModel_rel {L : FirstOrder.Language.{u, v}} {C : Type w}
    (S₀ : Finset C) (k : ℕ) (w₁ w₂ : CanonicalWorld L S₀ k) :
    (canonicalModel L S₀ k).rel w₁ w₂ = canonicalRel w₁ w₂ := by rfl

lemma canonicalModel_strictRel {L : FirstOrder.Language.{u, v}} {C : Type w}
    (S₀ : Finset C) (k : ℕ) (w₁ w₂ : CanonicalWorld L S₀ k) :
    (canonicalModel L S₀ k).strictRel w₁ w₂ = canonicalStrictRel w₁ w₂ := by rfl

/-- Denotation of a term `t` in a canonical world `w` under bound assignment `ρ`. -/
def CanonEvalRel {L : FirstOrder.Language.{u, v}} {C : Type w} {S₀ : Finset C} {k : ℕ}
    (w : CanonicalWorld L S₀ k) {n : ℕ} (ρ : Fin n → C) :
    L[[C]].Term (Empty ⊕ Fin n) → C → Prop
  | .var (.inl e), _ => Empty.elim e
  | .var (.inr i), c => c = ρ i ∧ c ∈ w.theory.constants
  | .func (l := 0) (.inr d) _, c => c = d ∧ c ∈ w.theory.constants
  | .func (l := _ + 1) (.inr e) _, _ => PEmpty.elim e
  | .func (.inl f) ts, c =>
      ∃ a : Fin _ → C, (∀ i, CanonEvalRel w ρ (ts i) (a i)) ∧
        c ∈ w.theory.constants ∧
        IntBoundedFormula.equal
          (.func (Sum.inl f : L[[C]].Functions _) (fun i ↦ (Language.con L (a i)).term))
          (Language.con L c).term ∈ w.theory.gamma

/-- Esenin-Volpin forcing over the canonical model `M₀` for bounded formulas. -/
def CanonicalForcesBound {L : FirstOrder.Language.{u, v}} {C : Type w} {S₀ : Finset C}
    {k : ℕ} (M₀ : CanonicalModel L S₀ k) :
    CanonicalWorld L S₀ k → ∀ {n : ℕ}, IntBoundedFormula L[[C]] Empty n → (Fin n → C) → Prop
  | _, _, .falsum, _ => False
  | w, _, .equal t₁ t₂, ρ => ∃ c, CanonEvalRel w ρ t₁ c ∧ CanonEvalRel w ρ t₂ c
  | w, _, .rel (.inl R) ts, ρ =>
      ∃ a : Fin _ → C, (∀ i, CanonEvalRel w ρ (ts i) (a i)) ∧
        IntBoundedFormula.rel (Sum.inl R : L[[C]].Relations _)
          (fun i ↦ (Language.con L (a i)).term) ∈ w.theory.gamma
  | _, _, .rel (.inr e) _, _ => Empty.elim e
  | w, _, .and φ ψ, ρ =>
      ∃ w₁ w₂, M₀.strictRel w₁ w ∧ M₀.strictRel w₂ w ∧
        CanonicalForcesBound M₀ w₁ φ ρ ∧ CanonicalForcesBound M₀ w₂ ψ ρ
  | w, _, .or φ ψ, ρ =>
      ∃ w₁, M₀.strictRel w₁ w ∧
        (CanonicalForcesBound M₀ w₁ φ ρ ∨ CanonicalForcesBound M₀ w₁ ψ ρ)
  | w, _, .imp φ ψ, ρ =>
      ∀ w₁, M₀.rel w w₁ →
        (∃ w₂, M₀.strictRel w₂ w₁ ∧ CanonicalForcesBound M₀ w₂ φ ρ) →
        CanonicalForcesBound M₀ w₁ ψ ρ
  | w, _, .all φ, ρ =>
      ∀ w₁, M₀.rel w w₁ → ∀ a ∈ w₁.theory.constants,
        CanonicalForcesBound M₀ w₁ φ (Fin.snoc ρ a)
  | w, _, .ex φ, ρ =>
      ∃ w₁, M₀.strictRel w₁ w ∧ ∃ a ∈ w₁.theory.constants,
        CanonicalForcesBound M₀ w₁ φ (Fin.snoc ρ a)

/-- Esenin-Volpin forcing for closed sentences over the canonical model `M₀`. -/
def CanonicalForces {L : FirstOrder.Language.{u, v}} {C : Type w} {S₀ : Finset C} {k : ℕ}
    (M₀ : CanonicalModel L S₀ k) (w : CanonicalWorld L S₀ k) (φ : IntSentence L[[C]]) : Prop :=
  CanonicalForcesBound M₀ w φ Fin.elim0

lemma canonicalForces_def {L : FirstOrder.Language.{u, v}} {C : Type w} {S₀ : Finset C}
    {k : ℕ} (M₀ : CanonicalModel L S₀ k) (w : CanonicalWorld L S₀ k)
    (φ : IntSentence L[[C]]) :
    CanonicalForces M₀ w φ = CanonicalForcesBound M₀ w φ Fin.elim0 := by rfl

@[simp] lemma canonicalForces_top {L : FirstOrder.Language.{u, v}} {C : Type w}
    {S₀ : Finset C} {k : ℕ} (M₀ : CanonicalModel L S₀ k) (w : CanonicalWorld L S₀ k) :
    CanonicalForces M₀ w .top ↔ True := by
  rw [canonicalForces_def, IntBoundedFormula.top_def]
  simp [CanonicalForcesBound]

@[simp] lemma canonicalForces_rel0C {L : FirstOrder.Language.{u, v}} {C : Type w}
    {S₀ : Finset C} {k : ℕ} (M₀ : CanonicalModel L S₀ k) (w : CanonicalWorld L S₀ k)
    (R : L.Relations 0) :
    CanonicalForces M₀ w (rel0C R) ↔ (rel0C R : IntSentence L[[C]]) ∈ w.theory.gamma := by
  rw [canonicalForces_def, rel0C_eq_rel]
  dsimp only [rel0Sym]
  simp only [CanonicalForcesBound]
  constructor
  · rintro ⟨a, _, ha⟩
    have heq : (Fin.elim0 : Fin 0 → L[[C]].Term (Empty ⊕ Fin 0)) =
        fun i ↦ (Language.con L (a i)).term := Subsingleton.elim _ _
    rwa [heq]
  · intro h
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    have heq : (fun i : Fin 0 ↦ (Language.con L (Fin.elim0 i : C)).term) =
        (Fin.elim0 : Fin 0 → L[[C]].Term (Empty ⊕ Fin 0)) := Subsingleton.elim _ _
    rwa [heq]

@[simp] lemma canonicalForces_and {L : FirstOrder.Language.{u, v}} {C : Type w}
    {S₀ : Finset C} {k : ℕ} (M₀ : CanonicalModel L S₀ k) (w : CanonicalWorld L S₀ k)
    (φ ψ : IntSentence L[[C]]) :
    CanonicalForces M₀ w (.and φ ψ) ↔
      ∃ w₁ w₂, M₀.strictRel w₁ w ∧ M₀.strictRel w₂ w ∧
        CanonicalForces M₀ w₁ φ ∧ CanonicalForces M₀ w₂ ψ := by
  simp [canonicalForces_def, CanonicalForcesBound]

/-! ### 3. Joint Non-Vacuity and Non-Tree Structure of `canonicalRel` -/

/-- Purely propositional language with two nullary predicates (`P`, `Q`) and no functions. -/
abbrev toyProp2Lang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations n := Nat.casesOn n (Fin 2) (fun _ ↦ Empty)

private lemma liftSentence_eq_falsum_iff {L : FirstOrder.Language.{u, v}} {φ : IntSentence L} :
    liftSentence φ = .falsum ↔ φ = .falsum :=
  ⟨fun h ↦ liftSentence_injective (h.trans liftSentence_falsum.symm),
    by rintro rfl; exact liftSentence_falsum⟩

private lemma liftSentence_eq_or_iff {L : FirstOrder.Language.{u, v}}
    {φ : IntSentence L} {a b : IntFormula L ℕ} :
    liftSentence φ = .or a b → ∃ φ₁ φ₂, φ = .or φ₁ φ₂ := by
  cases φ with
  | falsum => simp
  | equal => rw [liftSentence_equal]; intro h; cases h
  | rel => rw [liftSentence_rel]; intro h; cases h
  | and => rw [liftSentence_and]; intro h; cases h
  | or φ₁ φ₂ => intro _; exact ⟨φ₁, φ₂, rfl⟩
  | imp => rw [liftSentence_imp]; intro h; cases h
  | all => rw [liftSentence_def, IntBoundedFormula.relabel_all]; intro h; cases h
  | ex => rw [liftSentence_def, IntBoundedFormula.relabel_ex]; intro h; cases h

private lemma ljDeriv_nil_imp_inv {L : FirstOrder.Language.{u, v}} {a b : IntFormula L ℕ}
    (d : LJDeriv [] (a.imp b)) :
    ∃ d' : LJDeriv [a] b, d.depth = d'.depth + 1 ∧ d.size = d'.size + 1 := by
  generalize hΓ : ([] : List (IntFormula L ℕ)) = Γ at d
  generalize hχ : a.imp b = χ at d
  cases d with
  | ax hmem | botL hmem | andL hmem _ | orL hmem _ _ | impL hmem _ _
  | allL hmem _ _ | exL hmem _ _ _ _ _ => subst hΓ; simp at hmem
  | andR _ _ | orR₁ _ | orR₂ _ | allR _ _ _ _ | exR _ _ => cases hχ
  | impR d' => subst hΓ; cases hχ; exact ⟨d', by simp, by simp⟩

private lemma isSeqConsistent_depth1_aux {L : FirstOrder.Language.{u, v}} {C : Type w}
    {S₀ : Finset C} (T : BiTheory L S₀ 1)
    (hdisj : ∀ φ ∈ T.gamma, ∀ ψ ∈ T.delta, φ ≠ ψ)
    (hnobot : (.falsum : IntSentence L[[C]]) ∉ T.gamma)
    (hnoOr : ∀ {φ ψ : IntSentence L[[C]]}, (.or φ ψ) ∉ T.gamma)
    {Γ₀ Δ₀ : List (IntSentence L[[C]])}
    (hΓ : ∀ φ ∈ Γ₀, φ ∈ T.gamma) (hΔ : ∀ ψ ∈ Δ₀, ψ ∈ T.delta)
    (d : LJDeriv (Γ₀.map liftSentence) (liftSentence (IntBoundedFormula.bigOr Δ₀))) :
    2 ≤ d.depth ∧ 2 ≤ d.size := by
  generalize hχ : liftSentence (IntBoundedFormula.bigOr Δ₀) = χ at d
  cases d with
  | ax hmem =>
    exfalso
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨φ, hφ, heq⟩
    have heq' := heq.trans hχ.symm
    have hφ_gamma := hΓ φ hφ
    rcases Δ₀ with _ | ⟨ψ, _ | ⟨ψ', rest⟩⟩
    · simp only [IntBoundedFormula.bigOr_nil] at heq'
      have hEq := liftSentence_injective heq'
      subst hEq; exact hnobot hφ_gamma
    · simp only [IntBoundedFormula.bigOr_singleton] at heq'
      have hEq := liftSentence_injective heq'
      subst hEq; exact hdisj φ hφ_gamma φ (hΔ φ (by simp)) rfl
    · simp only [IntBoundedFormula.bigOr_cons_cons, liftSentence_or] at heq'
      rcases liftSentence_eq_or_iff heq' with ⟨_, _, rfl⟩
      exact hnoOr hφ_gamma
  | botL hmem =>
    exfalso
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨φ, hφ, heq⟩
    rw [liftSentence_eq_falsum_iff] at heq
    subst heq; exact hnobot (hΓ _ hφ)
  | andL _ d' | orR₁ d' | orR₂ d' | impR d' | allL _ _ d' | allR _ _ _ d'
  | exL _ _ _ _ _ d' | exR _ d' =>
    have := d'.one_le_depth; have := d'.one_le_size; simp; omega
  | andR d₁ d₂ | orL _ d₁ d₂ | impL _ d₁ d₂ =>
    have := d₁.one_le_depth; have := d₁.one_le_size; have := d₂.one_le_size; simp; omega

private lemma isConsistent_depth1_of_gamma_sub {L : FirstOrder.Language.{u, v}} {C : Type w}
    {S₀ : Finset C} (T : BiTheory L S₀ 1)
    (hdisj : ∀ φ ∈ T.gamma, ∀ ψ ∈ T.delta, φ ≠ ψ)
    (hnobot : (.falsum : IntSentence L[[C]]) ∉ T.gamma)
    (hnoOr : ∀ {φ ψ : IntSentence L[[C]]}, (.or φ ψ) ∉ T.gamma) :
    T.IsConsistent := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨Γ₀, Δ₀, d, _, _, hd⟩
    obtain ⟨d', hd', _⟩ := ljDeriv_nil_imp_inv (d.castSuccedent (liftSentence_imp _ _))
    simp only [LJDeriv.depth_castSuccedent] at hd'
    have := d'.one_le_depth; omega
  · rintro ⟨Γ₀, Δ₀, d, _, _, hd⟩
    obtain ⟨d', _, hs'⟩ := ljDeriv_nil_imp_inv (d.castSuccedent (liftSentence_imp _ _))
    simp only [LJDeriv.size_castSuccedent] at hs'
    have := d'.one_le_size; omega
  · rintro ⟨Γ₀, Δ₀, d, hΓ, hΔ, hd⟩
    have := (isSeqConsistent_depth1_aux T hdisj hnobot hnoOr hΓ hΔ d).1; omega
  · rintro ⟨Γ₀, Δ₀, d, hΓ, hΔ, hd⟩
    have := (isSeqConsistent_depth1_aux T hdisj hnobot hnoOr hΓ hΔ d).2; omega

private lemma isConsistent_depth0 {L : FirstOrder.Language.{u, v}} {C : Type w} {S₀ : Finset C}
    (T : BiTheory L S₀ 0) : T.IsConsistent := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _, d, _, _, hd⟩; have := d.one_le_depth; omega
  · rintro ⟨_, _, d, _, _, hd⟩; have := d.one_le_size; omega
  · rintro ⟨_, _, d, _, _, hd⟩; have := d.one_le_depth; omega
  · rintro ⟨_, _, d, _, _, hd⟩; have := d.one_le_size; omega

/-- Joint non-vacuity of `BiTheory.IsReplete`: there exists a small `1`-replete bi-theory whose
constants, `gamma`, and `delta` are all nonempty. -/
theorem exists_replete_biTheory_nonempty :
    ∃ (T : BiTheory toyProp1Lang (Finset.univ : Finset (Fin 2)) 1),
      T.IsReplete ∧ T.constants.Nonempty ∧ T.gamma.Nonempty ∧ T.delta.Nonempty := by
  let atomP : IntSentence toyProp1Lang[[Fin 2]] := rel0C ()
  let T : BiTheory toyProp1Lang (Finset.univ : Finset (Fin 2)) 1 :=
    { constants := {0}
      constants_subset := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun _ _ ↦ Finset.mem_univ _, by decide⟩
      gamma := {atomP}
      delta := {φ | InMCF {0} 1 φ ∧ φ ≠ atomP}
      gamma_mem_mCF := by rintro φ rfl; exact ⟨by simp [atomP], by simp [atomP]⟩
      delta_mem_mCF := fun _ h ↦ h.1 }
  refine ⟨T, ⟨?_, ?_, ?_⟩, ⟨0, by simp [T]⟩, ⟨atomP, by simp [T]⟩,
    ⟨.falsum, ⟨⟨by simp, by simp⟩,
      fun h ↦ by dsimp only [atomP] at h; rw [rel0C_eq_rel] at h; cases h⟩⟩⟩
  · refine isConsistent_depth1_of_gamma_sub T ?_ ?_ ?_
    · rintro φ rfl ψ hψ heq; exact hψ.2 heq.symm
    · intro h; change (.falsum : IntSentence _) = atomP at h
      dsimp only [atomP] at h; rw [rel0C_eq_rel] at h; cases h
    · intro φ ψ h; change (.or φ ψ : IntSentence _) = atomP at h
      dsimp only [atomP] at h; rw [rel0C_eq_rel] at h; cases h
  · intro φ hφ
    by_cases heq : φ = atomP
    · left; simpa [T] using heq
    · right; exact ⟨hφ, heq⟩
  · intro ψ h; change (.ex ψ : IntSentence _) = atomP at h
    dsimp only [atomP] at h; rw [rel0C_eq_rel] at h; cases h

/-- Refutation of the rooted-tree property for `canonicalRel`: in `CanonicalWorld toyProp2Lang
S₀ k` (for any `k ≥ 1` and nonempty finite constant pool `S₀`), a `1`-replete world lies above two
incomparable `0`-replete predecessors, violating predecessor linearity. -/
theorem canonicalRel_not_tree (k : ℕ) (hk : 1 ≤ k) {C : Type w}
    (S₀ : Finset C) (hS₀ : S₀.Nonempty) :
    ∃ (w u₁ u₂ : CanonicalWorld toyProp2Lang S₀ k),
      canonicalRel u₁ w ∧ canonicalRel u₂ w ∧ ¬ canonicalRel u₁ u₂ ∧ ¬ canonicalRel u₂ u₁ := by
  have hSsub : (∅ : Finset C) ⊂ S₀ := Finset.empty_ssubset.mpr hS₀
  let pA : IntSentence toyProp2Lang[[C]] := rel0C (0 : Fin 2)
  let qA : IntSentence toyProp2Lang[[C]] := rel0C (1 : Fin 2)
  have hpq : pA ≠ qA := fun h ↦ by
    have h' : (0 : Fin 2) = 1 := rel0C_inj h
    exact absurd h' (by decide)
  let tP : BiTheory toyProp2Lang S₀ 0 :=
    { constants := ∅, constants_subset := hSsub, gamma := {pA},
      delta := {φ | InMCF ∅ 0 φ ∧ φ ≠ pA},
      gamma_mem_mCF := by rintro φ rfl; exact ⟨by simp [pA], by simp [pA]⟩,
      delta_mem_mCF := fun _ h ↦ h.1 }
  let tQ : BiTheory toyProp2Lang S₀ 0 :=
    { constants := ∅, constants_subset := hSsub, gamma := {qA},
      delta := {φ | InMCF ∅ 0 φ ∧ φ ≠ qA},
      gamma_mem_mCF := by rintro φ rfl; exact ⟨by simp [qA], by simp [qA]⟩,
      delta_mem_mCF := fun _ h ↦ h.1 }
  let tPQ : BiTheory toyProp2Lang S₀ 1 :=
    { constants := ∅, constants_subset := hSsub, gamma := {pA, qA},
      delta := {φ | InMCF ∅ 1 φ ∧ φ ≠ pA ∧ φ ≠ qA},
      gamma_mem_mCF := by
        rintro φ (rfl | rfl)
        · exact ⟨by simp [pA], by simp [pA]⟩
        · exact ⟨by simp [qA], by simp [qA]⟩
      delta_mem_mCF := fun _ h ↦ h.1 }
  let u₁ : CanonicalWorld toyProp2Lang S₀ k :=
    { depth := 0, depth_le := Nat.zero_le k, theory := tP,
      replete := ⟨isConsistent_depth0 tP,
        fun φ hφ ↦ by by_cases h : φ = pA <;> [exact Or.inl h; exact Or.inr ⟨hφ, h⟩],
        fun ψ h ↦ by
          change (.ex ψ : IntSentence _) = pA at h
          dsimp only [pA] at h; rw [rel0C_eq_rel] at h; cases h⟩ }
  let u₂ : CanonicalWorld toyProp2Lang S₀ k :=
    { depth := 0, depth_le := Nat.zero_le k, theory := tQ,
      replete := ⟨isConsistent_depth0 tQ,
        fun φ hφ ↦ by by_cases h : φ = qA <;> [exact Or.inl h; exact Or.inr ⟨hφ, h⟩],
        fun ψ h ↦ by
          change (.ex ψ : IntSentence _) = qA at h
          dsimp only [qA] at h; rw [rel0C_eq_rel] at h; cases h⟩ }
  let w : CanonicalWorld toyProp2Lang S₀ k :=
    { depth := 1, depth_le := hk, theory := tPQ,
      replete := by
        refine ⟨isConsistent_depth1_of_gamma_sub tPQ ?_ ?_ ?_, ?_, ?_⟩
        · rintro φ (rfl | rfl) ψ hψ heq
          · exact hψ.2.1 heq.symm
          · exact hψ.2.2 heq.symm
        · rintro (h | h) <;> change (.falsum : IntSentence _) = _ at h <;>
            dsimp only [pA, qA] at h <;> rw [rel0C_eq_rel] at h <;> cases h
        · rintro φ ψ (h | h) <;> change (.or φ ψ : IntSentence _) = _ at h <;>
            dsimp only [pA, qA] at h <;> rw [rel0C_eq_rel] at h <;> cases h
        · intro φ hφ
          by_cases hp : φ = pA
          · exact Or.inl (Or.inl hp)
          · by_cases hq : φ = qA
            · exact Or.inl (Or.inr hq)
            · exact Or.inr ⟨hφ, hp, hq⟩
        · rintro ψ (h | h) <;> change (.ex ψ : IntSentence _) = _ at h <;>
            dsimp only [pA, qA] at h <;> rw [rel0C_eq_rel] at h <;> cases h }
  refine ⟨w, u₁, u₂, ?_, ?_, ?_, ?_⟩
  · exact ⟨Finset.Subset.rfl, fun f _ _ ↦ Empty.elim f, fun _ h ↦ Or.inl h⟩
  · exact ⟨Finset.Subset.rfl, fun f _ _ ↦ Empty.elim f, fun _ h ↦ Or.inr h⟩
  · rintro ⟨_, _, hsub⟩; exact hpq (hsub (show pA ∈ tP.gamma from rfl))
  · rintro ⟨_, _, hsub⟩; exact hpq (hsub (show qA ∈ tQ.gamma from rfl)).symm

/-! ### 4. Refutation of the Saturation Lemma -/

/-- Purely propositional language with `N + 2` nullary predicates (`Fin (N + 2)`) and no
functions. -/
abbrev chainPropLang (N : ℕ) : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations n := Nat.casesOn n (Fin (N + 2)) (fun _ ↦ Empty)

/-- Atomic nullary sentence `P_i` in `(chainPropLang N)[[C]]`. -/
def chainAtom (N : ℕ) {C : Type w} {α : Type u'} {n : ℕ} (i : Fin (N + 2)) :
    IntBoundedFormula (chainPropLang N)[[C]] α n :=
  rel0C (L := chainPropLang N) i

lemma chainAtom_def (N : ℕ) {C : Type w} {α : Type u'} {n : ℕ} (i : Fin (N + 2)) :
    (chainAtom N i : IntBoundedFormula (chainPropLang N)[[C]] α n) = rel0C i := by rfl

@[simp] lemma complexity_chainAtom (N : ℕ) {C : Type w} {α : Type u'} {n : ℕ}
    (i : Fin (N + 2)) :
    (chainAtom N i : IntBoundedFormula (chainPropLang N)[[C]] α n).complexity = 0 := by
  rw [chainAtom_def, complexity_rel0C]

@[simp] lemma usesConstantsIn_chainAtom (N : ℕ) {C : Type w} {α : Type u'} {n : ℕ}
    (S : Finset C) (i : Fin (N + 2)) :
    usesConstantsIn S (chainAtom N i : IntBoundedFormula (chainPropLang N)[[C]] α n) := by
  rw [chainAtom_def]
  exact usesConstantsIn_rel0C (L := chainPropLang N) S i

@[simp] lemma liftSentence_chainAtom (N : ℕ) {C : Type w} (i : Fin (N + 2)) :
    liftSentence (chainAtom N i : IntSentence (chainPropLang N)[[C]]) = chainAtom N i := by
  rw [chainAtom_def, liftSentence_rel0C, chainAtom_def]

/-- Number of distinct implication antecedents matching `tag` used by `impL` in a derivation. -/
def LJDeriv.usedImpTags {L : FirstOrder.Language.{u, v}} (tag : IntFormula L ℕ → Option ℕ) :
    ∀ {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ}, LJDeriv Γ φ → Finset ℕ
  | _, _, .ax _ | _, _, .botL _ => ∅
  | _, _, .andL _ d | _, _, .orR₁ d | _, _, .orR₂ d | _, _, .impR d
  | _, _, .allL _ _ d | _, _, .allR _ _ _ d | _, _, .exL _ _ _ _ _ d | _, _, .exR _ d =>
      d.usedImpTags tag
  | _, _, .andR d₁ d₂ | _, _, .orL _ d₁ d₂ =>
      d₁.usedImpTags tag ∪ d₂.usedImpTags tag
  | _, _, .impL (φ := φ) _ d₁ d₂ =>
      let rest := d₁.usedImpTags tag ∪ d₂.usedImpTags tag
      match tag φ with
      | some i => insert i rest
      | none => rest

lemma LJDeriv.usedImpTags_card_depth {L : FirstOrder.Language.{u, v}}
    (tag : IntFormula L ℕ → Option ℕ) :
    ∀ {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ} (d : LJDeriv Γ φ),
      (d.usedImpTags tag).card + 1 ≤ 2 ^ d.depth
  | _, _, .ax _ | _, _, .botL _ => by simp [LJDeriv.usedImpTags]
  | _, _, .andL _ d | _, _, .orR₁ d | _, _, .orR₂ d | _, _, .impR d
  | _, _, .allL _ _ d | _, _, .allR _ _ _ d | _, _, .exL _ _ _ _ _ d | _, _, .exR _ d => by
      have ih := d.usedImpTags_card_depth tag
      have hpow : 2 ^ d.depth ≤ 2 ^ (d.depth + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      simpa [LJDeriv.usedImpTags] using le_trans ih hpow
  | _, _, .andR d₁ d₂ | _, _, .orL _ d₁ d₂ => by
      have ih₁ := d₁.usedImpTags_card_depth tag
      have ih₂ := d₂.usedImpTags_card_depth tag
      have h1 : 2 ^ d₁.depth ≤ 2 ^ max d₁.depth d₂.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have h2 : 2 ^ d₂.depth ≤ 2 ^ max d₁.depth d₂.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hcup := Finset.card_union_le (d₁.usedImpTags tag) (d₂.usedImpTags tag)
      have hpow : 2 ^ (max d₁.depth d₂.depth + 1) =
          2 ^ max d₁.depth d₂.depth + 2 ^ max d₁.depth d₂.depth := by
        rw [Nat.pow_succ, Nat.mul_two]
      simp only [LJDeriv.usedImpTags, LJDeriv.depth_andR, LJDeriv.depth_orL]; omega
  | _, _, .impL (φ := φ) _ d₁ d₂ => by
      have ih₁ := d₁.usedImpTags_card_depth tag
      have ih₂ := d₂.usedImpTags_card_depth tag
      have h1 : 2 ^ d₁.depth ≤ 2 ^ max d₁.depth d₂.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have h2 : 2 ^ d₂.depth ≤ 2 ^ max d₁.depth d₂.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hcup := Finset.card_union_le (d₁.usedImpTags tag) (d₂.usedImpTags tag)
      have hpow : 2 ^ (max d₁.depth d₂.depth + 1) =
          2 ^ max d₁.depth d₂.depth + 2 ^ max d₁.depth d₂.depth := by
        rw [Nat.pow_succ, Nat.mul_two]
      simp only [LJDeriv.usedImpTags, LJDeriv.depth_impL]
      cases htag : tag φ with
      | none => simp only; omega
      | some i =>
        have hins := Finset.card_insert_le i (d₁.usedImpTags tag ∪ d₂.usedImpTags tag)
        simp only; omega

lemma LJDeriv.usedImpTags_card_size {L : FirstOrder.Language.{u, v}}
    (tag : IntFormula L ℕ → Option ℕ) :
    ∀ {Γ : List (IntFormula L ℕ)} {φ : IntFormula L ℕ} (d : LJDeriv Γ φ),
      (d.usedImpTags tag).card + 1 ≤ d.size
  | _, _, .ax _ | _, _, .botL _ => by simp [LJDeriv.usedImpTags]
  | _, _, .andL _ d | _, _, .orR₁ d | _, _, .orR₂ d | _, _, .impR d
  | _, _, .allL _ _ d | _, _, .allR _ _ _ d | _, _, .exL _ _ _ _ _ d | _, _, .exR _ d => by
      have := d.usedImpTags_card_size tag; simp [LJDeriv.usedImpTags]; omega
  | _, _, .andR d₁ d₂ | _, _, .orL _ d₁ d₂ => by
      have := d₁.usedImpTags_card_size tag; have := d₂.usedImpTags_card_size tag
      have := Finset.card_union_le (d₁.usedImpTags tag) (d₂.usedImpTags tag)
      simp [LJDeriv.usedImpTags]; omega
  | _, _, .impL (φ := φ) _ d₁ d₂ => by
      have := d₁.usedImpTags_card_size tag; have := d₂.usedImpTags_card_size tag
      have := Finset.card_union_le (d₁.usedImpTags tag) (d₂.usedImpTags tag)
      simp only [LJDeriv.usedImpTags, LJDeriv.size_impL]
      cases htag : tag φ with
      | none => simp only; omega
      | some i =>
        have := Finset.card_insert_le i (d₁.usedImpTags tag ∪ d₂.usedImpTags tag)
        simp only; omega

/-- Tag extracting the index `i` of a lifted nullary atom `chainAtom r i`. -/
def chainAtomTag {r : ℕ} {C : Type w} : IntFormula (chainPropLang r)[[C]] ℕ → Option ℕ
  | .rel (l := 0) (.inl i) _ => some i.val
  | _ => none

private lemma chainAtomTag_lift (r : ℕ) {C : Type w} (i : Fin (r + 2)) :
    chainAtomTag (liftSentence (chainAtom r (C := C) i)) = some i.val := by
  rw [liftSentence_chainAtom, chainAtom_def, rel0C_eq_rel]; rfl

private def chainRelVal (r j : ℕ) {C : Type w} :
    ∀ {l : ℕ}, (chainPropLang r)[[C]].Relations l → Bool
  | 0, .inl i => decide (i.val ≤ j)
  | 0, .inr e => Empty.elim e
  | _ + 1, .inl e => Empty.elim e
  | _ + 1, .inr e => Empty.elim e

private def chainRightSafe {r : ℕ} {C : Type w} :
    IntFormula (chainPropLang r)[[C]] ℕ → Prop
  | .falsum => True
  | .rel _ _ => True
  | .or a b => chainRightSafe a ∧ chainRightSafe b
  | _ => False

private def chainLeftSafe (r j : ℕ) {C : Type w} :
    IntFormula (chainPropLang r)[[C]] ℕ → Prop
  | .falsum => False
  | .equal _ _ => True
  | .rel R ts => evalBool (chainRelVal r j (C := C)) (.rel R ts) = true
  | .and a b => chainLeftSafe r j a ∧ chainLeftSafe r j b
  | .or a b =>
      (evalBool (chainRelVal r j (C := C)) a = true ∨
        evalBool (chainRelVal r j (C := C)) b = true) ∧
      chainLeftSafe r j a ∧ chainLeftSafe r j b
  | .imp a b =>
      chainRightSafe a ∧
      ((evalBool (chainRelVal r j (C := C)) (.imp a b) = true ∧
        (evalBool (chainRelVal r j (C := C)) a = true → chainLeftSafe r j b)) ∨
        (∃ h : j < r + 1, a = liftSentence (chainAtom r ⟨j, by omega⟩)))
  | .all _ => False
  | .ex _ => False

private lemma chainLeftSafe_not_rightSafe {r j : ℕ} {C : Type w}
    {χ : IntFormula (chainPropLang r)[[C]] ℕ}
    (hL : chainLeftSafe r j χ) (hR : chainRightSafe χ)
    (hF : evalBool (chainRelVal r j (C := C)) χ = false) : False := by
  cases χ with
  | falsum => simp [chainLeftSafe] at hL
  | equal | and | imp | all | ex => simp [chainRightSafe] at hR
  | rel R ts =>
    simp only [chainLeftSafe, evalBool_rel] at hL
    simp only [evalBool_rel] at hF
    rw [hL] at hF; cases hF
  | or a b =>
    simp only [chainLeftSafe] at hL
    simp only [chainRightSafe] at hR
    simp only [evalBool_or, Bool.or_eq_false_iff] at hF
    rcases hL.1 with ha | hb
    · rw [ha] at hF; cases hF.1
    · rw [hb] at hF; cases hF.2

private lemma chain_used_mem_of_not_eval {r j : ℕ} {C : Type w} (hj : j ≤ r) :
    ∀ {Γ : List (IntFormula (chainPropLang r)[[C]] ℕ)}
      {χ : IntFormula (chainPropLang r)[[C]] ℕ}
      (d : LJDeriv Γ χ),
      (∀ γ ∈ Γ, chainLeftSafe r j γ) →
      chainRightSafe χ →
      evalBool (chainRelVal r j (C := C)) χ = false →
      j ∈ d.usedImpTags chainAtomTag
  | _, _, .ax hmem, hΓ, hχR, hχF =>
      False.elim (chainLeftSafe_not_rightSafe (hΓ _ hmem) hχR hχF)
  | _, _, .botL hmem, hΓ, _, _ => by
      have h := hΓ .falsum hmem; simp [chainLeftSafe] at h
  | _, _, .andL hmem d, hΓ, hχR, hχF => by
      have hAnd := hΓ _ hmem; simp only [chainLeftSafe] at hAnd
      have ih := chain_used_mem_of_not_eval hj d (by
        intro γ hmem'; simp only [List.mem_cons] at hmem'
        rcases hmem' with rfl | rfl | h
        · exact hAnd.1
        · exact hAnd.2
        · exact hΓ γ h) hχR hχF
      simpa [LJDeriv.usedImpTags] using ih
  | _, _, .andR _ _, _, hχR, _ => by simp [chainRightSafe] at hχR
  | _, _, .orL hmem d₁ d₂, hΓ, hχR, hχF => by
      have hOr := hΓ _ hmem; simp only [chainLeftSafe] at hOr
      rcases hOr.1 with ha | hb
      · exact Finset.mem_union_left _ (chain_used_mem_of_not_eval hj d₁ (fun γ hmem' ↦ by
          rcases List.mem_cons.mp hmem' with rfl | h
          · exact hOr.2.1
          · exact hΓ γ h) hχR hχF)
      · exact Finset.mem_union_right _ (chain_used_mem_of_not_eval hj d₂ (fun γ hmem' ↦ by
          rcases List.mem_cons.mp hmem' with rfl | h
          · exact hOr.2.2
          · exact hΓ γ h) hχR hχF)
  | _, _, .orR₁ d, hΓ, hχR, hχF => by
      simp only [chainRightSafe] at hχR
      simp only [evalBool_or, Bool.or_eq_false_iff] at hχF
      exact chain_used_mem_of_not_eval hj d hΓ hχR.1 hχF.1
  | _, _, .orR₂ d, hΓ, hχR, hχF => by
      simp only [chainRightSafe] at hχR
      simp only [evalBool_or, Bool.or_eq_false_iff] at hχF
      exact chain_used_mem_of_not_eval hj d hΓ hχR.2 hχF.2
  | _, _, .impL (φ := a) (ψ := b) hmem d₁ d₂, hΓ, hχR, hχF => by
      have hImp := hΓ _ hmem; simp only [chainLeftSafe] at hImp
      rcases hImp with ⟨haR, hDisj⟩
      simp only [LJDeriv.usedImpTags]
      rcases hDisj with ⟨_, haImp⟩ | ⟨_, rfl⟩
      · cases haVal : evalBool (chainRelVal r j (C := C)) a
        · have hmem' : j ∈ d₁.usedImpTags chainAtomTag ∪ d₂.usedImpTags chainAtomTag :=
            Finset.mem_union_left _ (chain_used_mem_of_not_eval hj d₁ hΓ haR haVal)
          cases chainAtomTag a <;> simp [hmem']
        · have hmem' : j ∈ d₁.usedImpTags chainAtomTag ∪ d₂.usedImpTags chainAtomTag :=
            Finset.mem_union_right _ (chain_used_mem_of_not_eval hj d₂ (fun γ hmem' ↦ by
              rcases List.mem_cons.mp hmem' with rfl | h
              · exact haImp haVal
              · exact hΓ γ h) hχR hχF)
          cases chainAtomTag a <;> simp [hmem']
      · rw [chainAtomTag_lift]; exact Finset.mem_insert_self j _
  | _, _, .impR _, _, hχR, _ => by simp [chainRightSafe] at hχR
  | _, _, .allL hmem _ _, hΓ, _, _ => by have h := hΓ _ hmem; simp [chainLeftSafe] at h
  | _, _, .allR _ _ _ _, _, hχR, _ => by simp [chainRightSafe] at hχR
  | _, _, .exL hmem _ _ _ _ _, hΓ, _, _ => by have h := hΓ _ hmem; simp [chainLeftSafe] at h
  | _, _, .exR _ _, _, hχR, _ => by simp [chainRightSafe] at hχR

/-- Seed `Γ` for the Saturation Lemma refutation: `P₀`, `P_i → P_{i+1}` for `i < r`, and
`P_r → ⊥`. -/
def chainSeedGamma {C : Type w} (r : ℕ) : Set (IntSentence (chainPropLang r)[[C]]) :=
  {φ | φ = chainAtom r ⟨0, by omega⟩ ∨
    (∃ (i : ℕ) (hi : i < r),
      φ = (chainAtom r ⟨i, by omega⟩).imp (chainAtom r ⟨i + 1, by omega⟩)) ∨
    φ = (chainAtom r ⟨r, by omega⟩).imp .falsum}

/-- Seed `Δ` for the Saturation Lemma refutation: `{P_{r+1}}`. -/
def chainSeedDelta {C : Type w} (r : ℕ) : Set (IntSentence (chainPropLang r)[[C]]) :=
  {chainAtom r ⟨r + 1, by omega⟩}

private lemma chainLeftSafe_top (r j : ℕ) {C : Type w} :
    chainLeftSafe r j (liftSentence (.top : IntSentence (chainPropLang r)[[C]])) := by
  rw [liftSentence_top, IntBoundedFormula.top_def]
  simp only [chainLeftSafe, chainRightSafe]
  exact ⟨trivial, Or.inl ⟨by simp, fun h ↦ by simp at h⟩⟩

private lemma chainLeftSafe_seed (r j : ℕ) {C : Type w} (hj : j ≤ r)
    {φ : IntSentence (chainPropLang r)[[C]]} (hφ : φ ∈ chainSeedGamma r) :
    chainLeftSafe r j (liftSentence φ) := by
  rcases hφ with rfl | ⟨i, hi, rfl⟩ | rfl
  · rw [liftSentence_chainAtom, chainAtom_def, rel0C_eq_rel]
    simp only [chainLeftSafe, evalBool_rel]
    dsimp only [rel0Sym, chainRelVal]
    simp
  · rw [liftSentence_imp]
    simp only [chainLeftSafe]
    refine ⟨?_, ?_⟩
    · rw [liftSentence_chainAtom, chainAtom_def, rel0C_eq_rel]
      simp [chainRightSafe]
    · by_cases hij : i = j
      · subst hij; exact Or.inr ⟨by omega, rfl⟩
      · left
        rw [liftSentence_chainAtom, liftSentence_chainAtom]
        have h0 : evalBool (chainRelVal r j (C := C))
            (chainAtom r ⟨i, by omega⟩ : IntFormula (chainPropLang r)[[C]] ℕ) =
            decide (i ≤ j) := by
          rw [chainAtom_def, evalBool_rel0C, rel0Sym_def]; rfl
        have h1 : evalBool (chainRelVal r j (C := C))
            (chainAtom r ⟨i + 1, by omega⟩ : IntFormula (chainPropLang r)[[C]] ℕ) =
            decide (i + 1 ≤ j) := by
          rw [chainAtom_def, evalBool_rel0C, rel0Sym_def]; rfl
        refine ⟨?_, ?_⟩
        · simp only [evalBool_imp, h0, h1]
          by_cases hle : i ≤ j
          · simp [hle, show i + 1 ≤ j by omega]
          · simp [hle]
        · intro ha
          rw [h0, decide_eq_true_eq] at ha
          rw [chainAtom_def, rel0C_eq_rel]
          simp only [chainLeftSafe, evalBool_rel]
          dsimp only [rel0Sym, chainRelVal]
          simp [show i + 1 ≤ j by omega]
  · rw [liftSentence_imp, liftSentence_falsum]
    simp only [chainLeftSafe]
    refine ⟨?_, ?_⟩
    · rw [liftSentence_chainAtom, chainAtom_def, rel0C_eq_rel]
      simp [chainRightSafe]
    · by_cases hjr : j = r
      · subst hjr; exact Or.inr ⟨by omega, rfl⟩
      · left
        have hr_false : evalBool (chainRelVal r j (C := C))
            (liftSentence (chainAtom r ⟨r, by omega⟩)) = false := by
          rw [liftSentence_chainAtom, chainAtom_def, evalBool_rel0C, rel0Sym_def]
          simp [chainRelVal, show ¬ r ≤ j by omega]
        refine ⟨?_, fun ha ↦ by rw [hr_false] at ha; cases ha⟩
        rw [evalBool_imp, evalBool_falsum, hr_false]
        rfl

private lemma chainLeftSafe_bigAnd (r j : ℕ) {C : Type w} (hj : j ≤ r) :
    ∀ Γ₀ : List (IntSentence (chainPropLang r)[[C]]),
      (∀ φ ∈ Γ₀, φ ∈ chainSeedGamma r) →
      chainLeftSafe r j (liftSentence (IntBoundedFormula.bigAnd Γ₀))
  | [], _ => by rw [IntBoundedFormula.bigAnd_nil]; exact chainLeftSafe_top r j
  | [φ], hΓ => by
    rw [IntBoundedFormula.bigAnd_singleton]; exact chainLeftSafe_seed r j hj (hΓ φ (by simp))
  | φ :: ψ :: rest, hΓ => by
    rw [IntBoundedFormula.bigAnd_cons_cons, liftSentence_and]
    simp only [chainLeftSafe]
    exact ⟨chainLeftSafe_seed r j hj (hΓ φ (by simp)),
      chainLeftSafe_bigAnd r j hj (ψ :: rest) (fun χ hχ ↦ hΓ χ (by simp [hχ]))⟩

private lemma chainRightSafe_bigOr (r j : ℕ) {C : Type w} (hj : j ≤ r) :
    ∀ Δ₀ : List (IntSentence (chainPropLang r)[[C]]),
      (∀ ψ ∈ Δ₀, ψ ∈ chainSeedDelta r) →
      chainRightSafe (liftSentence (IntBoundedFormula.bigOr Δ₀)) ∧
        evalBool (chainRelVal r j (C := C)) (liftSentence (IntBoundedFormula.bigOr Δ₀)) = false
  | [], _ => by
    rw [IntBoundedFormula.bigOr_nil, liftSentence_falsum]
    simp only [chainRightSafe]
    exact ⟨trivial, evalBool_falsum _⟩
  | [ψ], hΔ => by
    rw [IntBoundedFormula.bigOr_singleton]
    have hψ : ψ = chainAtom r ⟨r + 1, by omega⟩ := hΔ ψ (by simp)
    subst hψ
    rw [liftSentence_chainAtom, chainAtom_def, rel0C_eq_rel]
    simp only [chainRightSafe, evalBool_rel]
    refine ⟨trivial, ?_⟩
    dsimp only [rel0Sym, chainRelVal]
    simp [show ¬ r + 1 ≤ j by omega]
  | ψ₁ :: ψ₂ :: rest, hΔ => by
    rw [IntBoundedFormula.bigOr_cons_cons, liftSentence_or]
    have h1 : ψ₁ = chainAtom r ⟨r + 1, by omega⟩ := hΔ ψ₁ (by simp)
    have h1' : chainRightSafe (liftSentence ψ₁) ∧
        evalBool (chainRelVal r j (C := C)) (liftSentence ψ₁) = false := by
      subst h1
      rw [liftSentence_chainAtom, chainAtom_def, rel0C_eq_rel]
      simp only [chainRightSafe, evalBool_rel]
      refine ⟨trivial, ?_⟩
      dsimp only [rel0Sym, chainRelVal]
      simp [show ¬ r + 1 ≤ j by omega]
    have h2 := chainRightSafe_bigOr r j hj (ψ₂ :: rest) (fun χ hχ ↦ hΔ χ (by simp [hχ]))
    simp only [chainRightSafe]
    exact ⟨⟨h1'.1, h2.1⟩, by simp [h1'.2, h2.2]⟩

/-- Explicit seed bi-theory of complexity depth `m ≥ 5` with `r = 2 ^ (m + 2)` chain links over
any nonempty finite constant pool `S₀`. -/
def chainSeedBiTheory (m : ℕ) (_hm : 5 ≤ m) {C : Type w}
    (S₀ : Finset C) (hS₀ : S₀.Nonempty) :
    BiTheory (chainPropLang (2 ^ (m + 2))) S₀ m where
  constants := ∅
  constants_subset := (@Finset.empty_ssubset C S₀).mpr hS₀
  gamma := chainSeedGamma (2 ^ (m + 2))
  delta := chainSeedDelta (2 ^ (m + 2))
  gamma_mem_mCF := by
    rintro φ (rfl | ⟨i, hi, rfl⟩ | rfl)
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp; omega, by simp⟩
    · exact ⟨by simp; omega, by simp⟩
  delta_mem_mCF := by rintro φ rfl; exact ⟨by simp, by simp⟩

/-- Every cut-free sequent derivation from `chainSeedGamma (2^(m+2))` to
`chainSeedDelta (2^(m+2))` uses all `2^(m+2) + 1` implication rules, forcing `depth ≥ m + 3` and
`size ≥ 2^(m+2) + 2`. -/
theorem chain_mConsistent (m : ℕ) (hm : 5 ≤ m) {C : Type w}
    (S₀ : Finset C) (hS₀ : S₀.Nonempty) :
    (chainSeedBiTheory m hm S₀ hS₀).IsConsistent := by
  let r := 2 ^ (m + 2)
  have hbound : ∀ {Γ : List (IntFormula (chainPropLang r)[[C]] ℕ)}
      {Δ₀ : List (IntSentence (chainPropLang r)[[C]])},
      (∀ j ≤ r, ∀ γ ∈ Γ, chainLeftSafe r j γ) →
      (∀ ψ ∈ Δ₀, ψ ∈ chainSeedDelta (C := C) r) →
      ∀ d : LJDeriv Γ (liftSentence (IntBoundedFormula.bigOr Δ₀)),
        m + 2 < d.depth ∧ r + 2 ≤ d.size := by
    intro Γ Δ₀ hΓ hΔ d
    have hsub : Finset.range (r + 1) ⊆ d.usedImpTags chainAtomTag := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjr : j ≤ r := by omega
      have hR := chainRightSafe_bigOr r j hjr Δ₀ hΔ
      exact chain_used_mem_of_not_eval hjr d (hΓ j hjr) hR.1 hR.2
    have hcard : r + 1 ≤ (d.usedImpTags chainAtomTag).card := by
      simpa [Finset.card_range] using Finset.card_le_card hsub
    have hd := d.usedImpTags_card_depth chainAtomTag
    have hs := d.usedImpTags_card_size chainAtomTag
    have hpowlt : 2 ^ (m + 2) < 2 ^ d.depth := by change r < 2 ^ d.depth; omega
    have hdepth : m + 2 < d.depth := by
      by_contra hle
      have hpowle := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show d.depth ≤ m + 2 by omega)
      omega
    exact ⟨hdepth, by omega⟩
  have hm_lt_r : m < r := by
    have hlt : m + 2 < 2 ^ (m + 2) := Nat.lt_pow_self (by omega : 1 < 2)
    change m < 2 ^ (m + 2); omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨Γ₀, Δ₀, d, hΓ, hΔ, hd⟩
    obtain ⟨d', hd', _⟩ := ljDeriv_nil_imp_inv (d.castSuccedent (liftSentence_imp _ _))
    simp only [LJDeriv.depth_castSuccedent] at hd'
    have h1 := (hbound (fun j hj γ hmem ↦ by
      rcases List.mem_cons.mp hmem with rfl | h
      · exact chainLeftSafe_bigAnd r j hj Γ₀ hΓ
      · simp at h) hΔ d').1
    omega
  · rintro ⟨Γ₀, Δ₀, d, hΓ, hΔ, hd⟩
    obtain ⟨d', _, hs'⟩ := ljDeriv_nil_imp_inv (d.castSuccedent (liftSentence_imp _ _))
    simp only [LJDeriv.size_castSuccedent] at hs'
    have h2 := (hbound (fun j hj γ hmem ↦ by
      rcases List.mem_cons.mp hmem with rfl | h
      · exact chainLeftSafe_bigAnd r j hj Γ₀ hΓ
      · simp at h) hΔ d').2
    omega
  · rintro ⟨Γ₀, Δ₀, d, hΓ, hΔ, hd⟩
    have h1 := (hbound (fun j hj γ hmem ↦ by
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨φ, hφ, rfl⟩
      exact chainLeftSafe_seed r j hj (hΓ φ hφ)) hΔ d).1
    omega
  · rintro ⟨Γ₀, Δ₀, d, hΓ, hΔ, hd⟩
    have h2 := (hbound (fun j hj γ hmem ↦ by
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨φ, hφ, rfl⟩
      exact chainLeftSafe_seed r j hj (hΓ φ hφ)) hΔ d).2
    omega

private def mpImpDeriv {L : FirstOrder.Language.{u, v}} (A B : IntFormula L ℕ) :
    LJDeriv [] ((A.and (A.imp B)).imp B) :=
  .impR <| .andL (φ := A) (ψ := A.imp B) (by simp) <|
    .impL (φ := A) (ψ := B) (by simp) (.ax (by simp)) (.ax (by simp))

private lemma mpImpDeriv_depth {L : FirstOrder.Language.{u, v}} (A B : IntFormula L ℕ) :
    (mpImpDeriv A B).depth = 4 := by
  simp [mpImpDeriv]

private lemma mpImpDeriv_size {L : FirstOrder.Language.{u, v}} (A B : IntFormula L ℕ) :
    (mpImpDeriv A B).size = 5 := by
  simp [mpImpDeriv]

private lemma chain_mp_contra {r m : ℕ} {C : Type w} {S₀ : Finset C} (hm : 5 ≤ m)
    (T' : BiTheory (chainPropLang r) S₀ m)
    (hCon : T'.IsImpConsistentDepth ∨ T'.IsImpConsistentSize)
    {A B : IntSentence (chainPropLang r)[[C]]}
    (hA : A ∈ T'.gamma) (hImp : A.imp B ∈ T'.gamma) (hB : B ∈ T'.delta) : False := by
  let Γ₀ : List (IntSentence (chainPropLang r)[[C]]) := [A, A.imp B]
  let Δ₀ : List (IntSentence (chainPropLang r)[[C]]) := [B]
  let d : LJDeriv [] (liftSentence
      ((IntBoundedFormula.bigAnd Γ₀).imp (IntBoundedFormula.bigOr Δ₀))) :=
    (mpImpDeriv (liftSentence A) (liftSentence B)).castSuccedent (by simp [Γ₀, Δ₀])
  have hΓ : ∀ φ ∈ Γ₀, φ ∈ T'.gamma := by
    rintro φ hφ
    simp only [Γ₀, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl <;> assumption
  have hΔ : ∀ ψ ∈ Δ₀, ψ ∈ T'.delta := by
    rintro ψ hψ
    simp only [Δ₀, List.mem_cons, List.not_mem_nil, or_false] at hψ
    subst hψ; exact hB
  rcases hCon with hDepth | hSize
  · have hd : d.depth ≤ m := by
      have := mpImpDeriv_depth (liftSentence A) (liftSentence B)
      simp only [d, LJDeriv.depth_castSuccedent, this]; omega
    exact hDepth ⟨Γ₀, Δ₀, d, hΓ, hΔ, hd⟩
  · have hs : d.size ≤ m := by
      have := mpImpDeriv_size (liftSentence A) (liftSentence B)
      simp only [d, LJDeriv.size_castSuccedent, this]; omega
    exact hSize ⟨Γ₀, Δ₀, d, hΓ, hΔ, hs⟩

private lemma chain_no_complete_consistent_ext (m : ℕ) (hm : 5 ≤ m) {C : Type w}
    (S₀ : Finset C) (hS₀ : S₀.Nonempty) :
    ¬ ∃ T' : BiTheory (chainPropLang (2 ^ (m + 2))) S₀ m,
      (T'.IsImpConsistentDepth ∨ T'.IsImpConsistentSize) ∧
      T'.IsComplete ∧
      (chainSeedBiTheory m hm S₀ hS₀).constants ⊆ T'.constants ∧
      (chainSeedBiTheory m hm S₀ hS₀).gamma ⊆ T'.gamma ∧
      (chainSeedBiTheory m hm S₀ hS₀).delta ⊆ T'.delta := by
  let r := 2 ^ (m + 2)
  rintro ⟨T', hCon, hComp, _, hG, hD⟩
  have hAtom : ∀ (i : ℕ) (hi : i ≤ r), chainAtom r (C := C) ⟨i, by omega⟩ ∈ T'.gamma := by
    intro i
    induction i with
    | zero => intro _; exact hG (Or.inl rfl)
    | succ i ih =>
      intro hi
      have hiγ : chainAtom r (C := C) ⟨i, by omega⟩ ∈ T'.gamma := ih (by omega)
      have himpγ : (chainAtom r (C := C) ⟨i, by omega⟩).imp
          (chainAtom r ⟨i + 1, by omega⟩) ∈ T'.gamma :=
        hG (Or.inr (Or.inl ⟨i, by omega, rfl⟩))
      have hmcf : InMCF T'.constants m (chainAtom r (C := C) ⟨i + 1, by omega⟩) :=
        ⟨by simp, by simp⟩
      rcases hComp _ hmcf with hmem | hmem
      · exact hmem
      · exact False.elim (chain_mp_contra hm T' hCon hiγ himpγ hmem)
  have hrγ : chainAtom r (C := C) ⟨r, by omega⟩ ∈ T'.gamma := hAtom r le_rfl
  have hrbotγ : (chainAtom r (C := C) ⟨r, by omega⟩).imp .falsum ∈ T'.gamma :=
    hG (Or.inr (Or.inr rfl))
  have hbotγ : (.falsum : IntSentence (chainPropLang r)[[C]]) ∈ T'.gamma := by
    rcases hComp .falsum ⟨by simp, by simp⟩ with hmem | hmem
    · exact hmem
    · exact False.elim (chain_mp_contra hm T' hCon hrγ hrbotγ hmem)
  have hr1δ : chainAtom r (C := C) ⟨r + 1, by omega⟩ ∈ T'.delta := hD rfl
  let Γ₀ : List (IntSentence (chainPropLang r)[[C]]) := [.falsum]
  let Δ₀ : List (IntSentence (chainPropLang r)[[C]]) := [chainAtom r ⟨r + 1, by omega⟩]
  let d : LJDeriv [] (liftSentence
      ((IntBoundedFormula.bigAnd Γ₀).imp (IntBoundedFormula.bigOr Δ₀))) :=
    (LJDeriv.impR (LJDeriv.botL
      (Γ := [liftSentence (.falsum : IntSentence (chainPropLang r)[[C]])])
      (φ := liftSentence (chainAtom r (C := C) ⟨r + 1, by omega⟩))
      (by simp))).castSuccedent (by simp [Γ₀, Δ₀])
  have hΓ : ∀ φ ∈ Γ₀, φ ∈ T'.gamma := by
    rintro φ hφ
    simp only [Γ₀, List.mem_cons, List.not_mem_nil, or_false] at hφ
    subst hφ; exact hbotγ
  have hΔ : ∀ ψ ∈ Δ₀, ψ ∈ T'.delta := by
    rintro ψ hψ
    simp only [Δ₀, List.mem_cons, List.not_mem_nil, or_false] at hψ
    subst hψ; exact hr1δ
  rcases hCon with hDepth | hSize
  · have hd : d.depth ≤ m := by
      simp only [d, LJDeriv.depth_castSuccedent, LJDeriv.depth_impR, LJDeriv.depth_botL]; omega
    exact hDepth ⟨Γ₀, Δ₀, d, hΓ, hΔ, hd⟩
  · have hs : d.size ≤ m := by
      simp only [d, LJDeriv.size_castSuccedent, LJDeriv.size_impR, LJDeriv.size_botL]; omega
    exact hSize ⟨Γ₀, Δ₀, d, hΓ, hΔ, hs⟩

/-- Refutation of the Saturation Lemma: for every `m ≥ 5` and every nonempty finite constant pool
`S₀`, `chainSeedBiTheory m hm S₀ hS₀` is small and `m`-consistent (under both depth and size bounds,
and both implicational and sequent forms), yet admits no small `m`-replete extension (nor any
`m`-consistent, `m`-complete extension). -/
theorem saturation_refutation (m : ℕ) (hm : 5 ≤ m) {C : Type w}
    (S₀ : Finset C) (hS₀ : S₀.Nonempty) :
    ∃ (N : ℕ) (T : BiTheory (chainPropLang N) S₀ m),
      T.IsConsistent ∧
      ¬ ∃ T' : BiTheory (chainPropLang N) S₀ m,
        T'.IsReplete ∧
        T.constants ⊆ T'.constants ∧
        T.gamma ⊆ T'.gamma ∧
        T.delta ⊆ T'.delta := by
  refine ⟨2 ^ (m + 2), chainSeedBiTheory m hm S₀ hS₀, chain_mConsistent m hm S₀ hS₀, ?_⟩
  rintro ⟨T', hRep, hS, hG, hD⟩
  exact chain_no_complete_consistent_ext m hm S₀ hS₀ ⟨T', Or.inl hRep.1.1, hRep.2.1, hS, hG, hD⟩

/-- Refutation of the Saturation Lemma under proof-size consistency: for every `m ≥ 5` and every
nonempty finite constant pool `S₀`, `chainSeedBiTheory m hm S₀ hS₀` admits no small `m`-complete
extension satisfying size-bounded `m`-consistency. -/
theorem saturation_refutation_size (m : ℕ) (hm : 5 ≤ m) {C : Type w}
    (S₀ : Finset C) (hS₀ : S₀.Nonempty) :
    ∃ (N : ℕ) (T : BiTheory (chainPropLang N) S₀ m),
      T.IsConsistent ∧
      ¬ ∃ T' : BiTheory (chainPropLang N) S₀ m,
        T'.IsImpConsistentSize ∧ T'.IsComplete ∧
        T.constants ⊆ T'.constants ∧
        T.gamma ⊆ T'.gamma ∧
        T.delta ⊆ T'.delta := by
  refine ⟨2 ^ (m + 2), chainSeedBiTheory m hm S₀ hS₀, chain_mConsistent m hm S₀ hS₀, ?_⟩
  rintro ⟨T', hSize, hComp, hS, hG, hD⟩
  exact chain_no_complete_consistent_ext m hm S₀ hS₀ ⟨T', Or.inr hSize, hComp, hS, hG, hD⟩

/-! ### 5. Refutations of the Main Semantic Lemma -/

/-- Refutation of the Main Semantic Lemma for arbitrary sentences: for any canonical depth `k` and
any nonempty finite constant pool `S₀`, a `0`-replete world `w` forces `.top`, yet
`.top ∉ w.theory.gamma` because `.top.complexity = 1 > 0`. -/
theorem mainSemantic_unbounded_refutation (k : ℕ) {C : Type w}
    (S₀ : Finset C) (hS₀ : S₀.Nonempty) :
    ∃ (w : CanonicalWorld toyProp1Lang S₀ k),
      CanonicalForces (canonicalModel toyProp1Lang S₀ k) w .top ∧
      (.top : IntSentence toyProp1Lang[[C]]) ∉ w.theory.gamma := by
  let T : BiTheory toyProp1Lang S₀ 0 :=
    { constants := ∅
      constants_subset := Finset.empty_ssubset.mpr hS₀
      gamma := ∅
      delta := mCF toyProp1Lang C ∅ 0
      gamma_mem_mCF := fun _ h ↦ False.elim h
      delta_mem_mCF := fun _ h ↦ h }
  let w : CanonicalWorld toyProp1Lang S₀ k :=
    { depth := 0, depth_le := Nat.zero_le k, theory := T,
      replete := ⟨isConsistent_depth0 T, fun _ h ↦ Or.inr h, fun _ h ↦ False.elim h⟩ }
  refine ⟨w, by simp, fun h ↦ False.elim h⟩

/-- Refutation of the Main Semantic Lemma even restricted to `m-CF` sentences (`complexity ≤ m`):
for any canonical depth `k ≥ 1` and any nonempty finite constant pool `S₀`, the explicit small
`1`-replete bi-theory `w = (∅, {Q ∧ Q}, 1-CF \ {Q ∧ Q})` satisfies `Q ∧ Q ∈ w.theory.gamma`,
`Q ∈ w.theory.delta`, and `InMCF w.theory.constants 1 (Q ∧ Q)`, yet
`¬ CanonicalForces M₀ w (Q ∧ Q)`. -/
theorem mainSemantic_bounded_refutation (k : ℕ) (hk : 1 ≤ k) {C : Type w}
    (S₀ : Finset C) (hS₀ : S₀.Nonempty) :
    ∃ (w : CanonicalWorld toyProp1Lang S₀ k),
      let Q : IntSentence toyProp1Lang[[C]] := rel0C ()
      w.depth = 1 ∧
      Q.and Q ∈ w.theory.gamma ∧
      Q ∈ w.theory.delta ∧
      InMCF w.theory.constants 1 (Q.and Q) ∧
      ¬ CanonicalForces (canonicalModel toyProp1Lang S₀ k) w (Q.and Q) := by
  let Q : IntSentence toyProp1Lang[[C]] := rel0C ()
  let T : BiTheory toyProp1Lang S₀ 1 :=
    { constants := ∅
      constants_subset := Finset.empty_ssubset.mpr hS₀
      gamma := {Q.and Q}
      delta := {φ | InMCF ∅ 1 φ ∧ φ ≠ Q.and Q}
      gamma_mem_mCF := by rintro φ rfl; exact ⟨by simp [Q], by simp [Q]⟩
      delta_mem_mCF := fun _ h ↦ h.1 }
  let w : CanonicalWorld toyProp1Lang S₀ k :=
    { depth := 1, depth_le := hk, theory := T,
      replete := by
        refine ⟨isConsistent_depth1_of_gamma_sub T ?_ ?_ ?_, ?_, ?_⟩
        · rintro φ rfl ψ hψ heq; exact hψ.2 heq.symm
        · simp [T]
        · intro φ ψ hmem; simp [T] at hmem
        · intro φ hφ
          by_cases h : φ = Q.and Q
          · exact Or.inl h
          · exact Or.inr ⟨hφ, h⟩
        · intro ψ h; simp [T] at h }
  refine ⟨w, rfl, rfl,
    ⟨⟨by simp, by simp⟩, fun h ↦ by dsimp only [Q] at h; rw [rel0C_eq_rel] at h; cases h⟩,
    ⟨by simp, by simp⟩, ?_⟩
  intro hforce
  rw [canonicalForces_and] at hforce
  rcases hforce with ⟨w₁, _, hw₁w, _, hQ, _⟩
  rw [canonicalModel_strictRel, canonicalStrictRel_def] at hw₁w
  have hmem : Q ∈ w₁.theory.gamma := (canonicalForces_rel0C _ w₁ ()).mp hQ
  have hsub : Q ∈ w.theory.gamma := hw₁w.1.2.2 hmem
  change Q = Q.and Q at hsub
  simp only [Q] at hsub
  rw [rel0C_eq_rel] at hsub
  cases hsub

end Papers.arxiv_2311_17931
