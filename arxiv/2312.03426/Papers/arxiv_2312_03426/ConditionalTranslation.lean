module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Agata Ciabattoni, Didier
   Galmiche, Marianna Girlando, Dominique Larchey-Wendling, Daniel Méry, Nicola Olivetti,
   Revantha Ramanayake, "Internal and External Calculi: Ordering the Jungle without Being Lost
   in Translations", arXiv:2312.03426, https://arxiv.org/abs/2312.03426, DOI:
   https://doi.org/10.18778/0138-0680.2025.02. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03426.ConditionalDefs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Set.Finite.Basic

/-!
# Conditional Logic V: Labeled Calculus `G_{lV}` and Translation from `IG(V)`

This module formalizes the labeled calculus `G_{lV}` and the translation between `IG(V)` and
`G_{lV}` from Section 3.5 of Lyon et al. (`arXiv:2312.03426`):

- Labeled sequents `GlVSeq` with `x ∈ a`, `a ∈ S(x)`, `a ⊆ b`, `x : A`, and `a ⊩^∃ A`, with
  sphere-model semantics (`GlVSeq.HoldsAt`, `GlVSeq.Valid`).
- Repaired `G_{lV}` (`GlVDeriv`) restoring the standard orientation of `(L⊩^∃)`, `(R⊩^∃)`, and
  `(R⪯)` used in Section 3.5, with soundness (`GlVDeriv.sound`, `GlVDeriv.sound_formula`).
- Formalization of the Figure 11 printing discrepancy (`PrintedGlVDeriv`,
  `not_printedGlVDeriv_refl_pl`): $\Rightarrow x : p \preceq p$ has no derivation under the printed
  upside-down rules, whereas `GlVDeriv.reflPlAtom` derives it in repaired `G_{lV}`.
- Admissibility of label substitution (`substWorld`, `substSphere`), weakening and non-decomposing
  contraction (`weaken`, `liftNonDecomp`), and `(Mon∃)` (`monExists`, `monExistsMultiset`).
- Forward translation $t(S)^{x,\bar{a}}$ (`translateIGSeq`), the derivation translation theorem
  (`translateIGVDeriv`, `translateIGVDeriv_formula`), the worked example (`exampleCO_glV`), and
  reverse block reassembly (`reassembleIGSeq`, `reassembleIGSeq_translateIGSeq`,
  `reassembleIGSeq_sound`, `reassembleIGSeq_example`).

## Main declarations

- `GlVSeq`, `GlVSeq.HoldsAt`, `GlVSeq.Valid`, `GlVDeriv`, `GlVDeriv.sound`,
  `GlVDeriv.sound_formula`, `PrintedGlVDeriv`, `not_printedGlVDeriv_refl_pl`, `GlVDeriv.reflPlAtom`.
- `GlVDeriv.substWorld`, `GlVDeriv.substSphere`, `GlVDeriv.weaken`, `GlVDeriv.liftNonDecomp`,
  `GlVDeriv.monExists`, `translateIGSeq`, `translateIGVDeriv`, `translateIGVDeriv_formula`,
  `exampleCO_glV`, `reassembleIGSeq`, `reassembleIGSeq_translateIGSeq`, `reassembleIGSeq_sound`,
  `reassembleIGSeq_example` (all inside `namespace Papers.arxiv_2312_03426`).

## Source correspondence & errata

- `main.tex`: `GlVSeq`, `GlVDeriv`, `GlVDeriv.sound`,
  `PrintedGlVDeriv`, `not_printedGlVDeriv_refl_pl` (Figure 11 prints `(L⊩^∃)`, `(R⊩^∃)`, and `(R⪯)`
  upside-down relative to the worked derivation at `main.tex:3043-3063`).
- `main.tex`: `GlVDeriv.monExists`,
  `translateIGSeq`, `translateIGVDeriv`, `exampleCO_glV`, `reassembleIGSeq`,
  `reassembleIGSeq_example`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03426

universe u v w w'

/-! ### Labeled Sequents and Sphere-Model Semantics -/

/-- A labeled sequent of `G_{lV}` over atoms `P`, world labels `W`, and sphere labels `L`. -/
@[ext]
structure GlVSeq (P : Type u) (W : Type v) (L : Type w) : Type (max u v w) where
  /-- World-in-sphere relational atoms $x \in a$ in the antecedent. -/
  inSphere : Multiset (W × L)
  /-- Sphere-of-world relational atoms $a \in S(x)$ in the antecedent. -/
  sphereOf : Multiset (L × W)
  /-- Sphere-inclusion relational atoms $a \subseteq b$ in the antecedent. -/
  subSphere : Multiset (L × L)
  /-- Antecedent labeled formulas $x : A$. -/
  antForm : Multiset (W × CondFormula P)
  /-- Antecedent existential sphere assertions $a \Vdash^\exists A$. -/
  antExists : Multiset (L × CondFormula P)
  /-- Succedent labeled formulas $x : A$. -/
  sucForm : Multiset (W × CondFormula P)
  /-- Succedent existential sphere assertions $a \Vdash^\exists A$. -/
  sucExists : Multiset (L × CondFormula P)

namespace GlVSeq

variable {P : Type u} {W : Type v} {L : Type w}

/-- The empty labeled sequent. -/
instance instZero : Zero (GlVSeq P W L) where zero := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Component-wise multiset union of two labeled sequents. -/
instance instAdd : Add (GlVSeq P W L) where
  add S T := ⟨S.inSphere + T.inSphere, S.sphereOf + T.sphereOf, S.subSphere + T.subSphere,
    S.antForm + T.antForm, S.antExists + T.antExists, S.sucForm + T.sucForm,
    S.sucExists + T.sucExists⟩

@[simp] lemma inSphere_zero : (0 : GlVSeq P W L).inSphere = 0 := rfl
@[simp] lemma sphereOf_zero : (0 : GlVSeq P W L).sphereOf = 0 := rfl
@[simp] lemma subSphere_zero : (0 : GlVSeq P W L).subSphere = 0 := rfl
@[simp] lemma antForm_zero : (0 : GlVSeq P W L).antForm = 0 := rfl
@[simp] lemma antExists_zero : (0 : GlVSeq P W L).antExists = 0 := rfl
@[simp] lemma sucForm_zero : (0 : GlVSeq P W L).sucForm = 0 := rfl
@[simp] lemma sucExists_zero : (0 : GlVSeq P W L).sucExists = 0 := rfl
@[simp] lemma inSphere_add (S T : GlVSeq P W L) : (S + T).inSphere = S.inSphere + T.inSphere := rfl
@[simp] lemma sphereOf_add (S T : GlVSeq P W L) : (S + T).sphereOf = S.sphereOf + T.sphereOf := rfl
@[simp] lemma subSphere_add (S T : GlVSeq P W L) :
    (S + T).subSphere = S.subSphere + T.subSphere := rfl
@[simp] lemma antForm_add (S T : GlVSeq P W L) : (S + T).antForm = S.antForm + T.antForm := rfl
@[simp] lemma antExists_add (S T : GlVSeq P W L) :
    (S + T).antExists = S.antExists + T.antExists := rfl
@[simp] lemma sucForm_add (S T : GlVSeq P W L) : (S + T).sucForm = S.sucForm + T.sucForm := rfl
@[simp] lemma sucExists_add (S T : GlVSeq P W L) :
    (S + T).sucExists = S.sucExists + T.sucExists := rfl

/-- The single-formula labeled sequent $\Rightarrow x : A$. -/
def singleFormulaSeq (x : W) (A : CondFormula P) : GlVSeq P W L :=
  { (0 : GlVSeq P W L) with sucForm := {(x, A)} }

/-- Occurrence of a world label `x` anywhere in a labeled sequent `S`. -/
def occursWorld (x : W) (S : GlVSeq P W L) : Prop :=
  (∃ a, (x, a) ∈ S.inSphere) ∨ (∃ a, (a, x) ∈ S.sphereOf) ∨
  (∃ A, (x, A) ∈ S.antForm) ∨ (∃ A, (x, A) ∈ S.sucForm)

/-- Occurrence of a sphere label `a` anywhere in a labeled sequent `S`. -/
def occursSphere (a : L) (S : GlVSeq P W L) : Prop :=
  (∃ x, (x, a) ∈ S.inSphere) ∨ (∃ x, (a, x) ∈ S.sphereOf) ∨
  (∃ b, (a, b) ∈ S.subSphere) ∨ (∃ b, (b, a) ∈ S.subSphere) ∨
  (∃ A, (a, A) ∈ S.antExists) ∨ (∃ A, (a, A) ∈ S.sucExists)

/-- Over an infinite world-label type `W`, every labeled sequent admits a fresh world label. -/
theorem exists_fresh_world [Infinite W] (S : GlVSeq P W L) : ∃ x : W, ¬ S.occursWorld x := by
  classical
  let fs : Finset W := (S.inSphere.map Prod.fst).toFinset ∪ (S.sphereOf.map Prod.snd).toFinset ∪
    (S.antForm.map Prod.fst).toFinset ∪ (S.sucForm.map Prod.fst).toFinset
  obtain ⟨x, hx⟩ := fs.exists_notMem
  refine ⟨x, fun h ↦ hx ?_⟩
  rcases h with ⟨a, h⟩ | ⟨a, h⟩ | ⟨A, h⟩ | ⟨A, h⟩ <;>
    simp only [fs, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_map]
  · exact Or.inl <| Or.inl <| Or.inl ⟨(x, a), h, rfl⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨(a, x), h, rfl⟩
  · exact Or.inl <| Or.inr ⟨(x, A), h, rfl⟩
  · exact Or.inr ⟨(x, A), h, rfl⟩

/-- Over an infinite sphere-label type `L`, every labeled sequent admits a fresh sphere label. -/
theorem exists_fresh_sphere [Infinite L] (S : GlVSeq P W L) : ∃ a : L, ¬ S.occursSphere a := by
  classical
  let fs : Finset L := (S.inSphere.map Prod.snd).toFinset ∪ (S.sphereOf.map Prod.fst).toFinset ∪
    (S.subSphere.map Prod.fst).toFinset ∪ (S.subSphere.map Prod.snd).toFinset ∪
    (S.antExists.map Prod.fst).toFinset ∪ (S.sucExists.map Prod.fst).toFinset
  obtain ⟨a, ha⟩ := fs.exists_notMem
  refine ⟨a, fun h ↦ ha ?_⟩
  rcases h with ⟨x, h⟩ | ⟨x, h⟩ | ⟨b, h⟩ | ⟨b, h⟩ | ⟨A, h⟩ | ⟨A, h⟩ <;>
    simp only [fs, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_map]
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl ⟨(x, a), h, rfl⟩
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨(a, x), h, rfl⟩
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨(a, b), h, rfl⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨(b, a), h, rfl⟩
  · exact Or.inl <| Or.inr ⟨(a, A), h, rfl⟩
  · exact Or.inr ⟨(a, A), h, rfl⟩

/-- Simultaneously rename world labels by `f : W → W` and sphere labels by `g : L → L`. -/
def mapLabels (f : W → W) (g : L → L) (S : GlVSeq P W L) : GlVSeq P W L where
  inSphere := S.inSphere.map fun p ↦ (f p.1, g p.2)
  sphereOf := S.sphereOf.map fun p ↦ (g p.1, f p.2)
  subSphere := S.subSphere.map fun p ↦ (g p.1, g p.2)
  antForm := S.antForm.map fun p ↦ (f p.1, p.2)
  antExists := S.antExists.map fun p ↦ (g p.1, p.2)
  sucForm := S.sucForm.map fun p ↦ (f p.1, p.2)
  sucExists := S.sucExists.map fun p ↦ (g p.1, p.2)

/-- Label renaming depends only on `f` on worlds occurring in `S` and `g` on spheres occurring in
`S`. -/
theorem mapLabels_eq_of_eqOn {f₁ f₂ : W → W} {g₁ g₂ : L → L} {S : GlVSeq P W L}
    (hf : ∀ x, S.occursWorld x → f₁ x = f₂ x) (hg : ∀ a, S.occursSphere a → g₁ a = g₂ a) :
    S.mapLabels f₁ g₁ = S.mapLabels f₂ g₂ := by
  ext <;> simp only [mapLabels] <;> refine Multiset.map_congr rfl fun p hp ↦ ?_
  · rw [hf p.1 (Or.inl ⟨p.2, hp⟩), hg p.2 (Or.inl ⟨p.1, hp⟩)]
  · rw [hg p.1 (Or.inr <| Or.inl ⟨p.2, hp⟩), hf p.2 (Or.inr <| Or.inl ⟨p.1, hp⟩)]
  · rw [hg p.1 (Or.inr <| Or.inr <| Or.inl ⟨p.2, hp⟩),
      hg p.2 (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨p.1, hp⟩)]
  · rw [hf p.1 (Or.inr <| Or.inr <| Or.inl ⟨p.2, hp⟩)]
  · rw [hg p.1 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨p.2, hp⟩)]
  · rw [hf p.1 (Or.inr <| Or.inr <| Or.inr ⟨p.2, hp⟩)]
  · rw [hg p.1 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨p.2, hp⟩)]

/-- Renaming by `(id, id)` is the identity on labeled sequents. -/
@[simp] lemma mapLabels_id (S : GlVSeq P W L) : S.mapLabels id id = S := by
  ext <;> simp [mapLabels]

/-- Sphere-model satisfaction of a labeled sequent `S` under world assignment `ρW : W → U` and
sphere assignment `ρL : L → Set U`. -/
def HoldsAt {U : Type w'} (M : SphereModel P U) (ρW : W → U) (ρL : L → Set U)
    (S : GlVSeq P W L) : Prop :=
  (∀ p ∈ S.inSphere, ρW p.1 ∈ ρL p.2) → (∀ p ∈ S.sphereOf, ρL p.1 ∈ M.S (ρW p.2)) →
  (∀ p ∈ S.subSphere, ρL p.1 ⊆ ρL p.2) → (∀ p ∈ S.antForm, p.2.Satisfies M (ρW p.1)) →
  (∀ p ∈ S.antExists, p.2.SphereExists M (ρL p.1)) →
  (∃ p ∈ S.sucForm, p.2.Satisfies M (ρW p.1)) ∨ (∃ p ∈ S.sucExists, p.2.SphereExists M (ρL p.1))

/-- Semantic validity of a labeled sequent across all sphere models in universe `w'` and all
world/sphere label assignments. -/
def Valid (S : GlVSeq P W L) : Prop :=
  ∀ (U : Type w') (M : SphereModel P U) (ρW : W → U) (ρL : L → Set U), S.HoldsAt M ρW ρL

/-- A single-formula labeled sequent $\Rightarrow x : A$ is valid iff $A$ is $\mathbf{V}$-valid. -/
theorem valid_singleFormulaSeq_iff (x : W) (A : CondFormula P) :
    Valid.{u, v, w, w'} (singleFormulaSeq (L := L) x A) ↔ CondFormula.IsVValid.{u, w'} A := by
  constructor
  · intro h U M u
    rcases h U M (fun _ ↦ u) (fun _ ↦ ∅) (by simp [singleFormulaSeq]) (by simp [singleFormulaSeq])
      (by simp [singleFormulaSeq]) (by simp [singleFormulaSeq]) (by simp [singleFormulaSeq]) with
      ⟨p, hp, hsat⟩ | ⟨p, hp, _⟩
    · simp only [singleFormulaSeq, Multiset.mem_singleton] at hp; subst hp; exact hsat
    · simp [singleFormulaSeq] at hp
  · intro h U M ρW ρL _ _ _ _ _
    exact Or.inl ⟨(x, A), by simp [singleFormulaSeq], h U M (ρW x)⟩

end GlVSeq

/-! ### Repaired Labeled Calculus `G_{lV}` and Soundness -/

/-- Derivations in the repaired labeled calculus `G_{lV}` for Conditional Logic $\mathbf{V}$,
using the standard orientation of `(L⊩^∃)`, `(R⊩^∃)`, and `(R⪯)` together with atomic `id`,
propositional rules, `(L⪯)`, `(L⊆)`, and `(Nes)`. -/
inductive GlVDeriv {P : Type u} {W : Type v} {L : Type w} :
    GlVSeq P W L → Type (max u v w) where
  /-- Atomic initial sequent: $x : p \in \Gamma$ and $x : p \in \Delta$. -/
  | id {S : GlVSeq P W L} (x : W) (p : P) :
      (x, .atom p) ∈ S.antForm → (x, .atom p) ∈ S.sucForm → GlVDeriv S
  /-- Left negation rule at world `x`. -/
  | negL {x : W} {A : CondFormula P} {S : GlVSeq P W L} :
      GlVDeriv { S with sucForm := (x, A) ::ₘ S.sucForm } →
      GlVDeriv { S with antForm := (x, A.neg) ::ₘ S.antForm }
  /-- Right negation rule at world `x`. -/
  | negR {x : W} {A : CondFormula P} {S : GlVSeq P W L} :
      GlVDeriv { S with antForm := (x, A) ::ₘ S.antForm } →
      GlVDeriv { S with sucForm := (x, A.neg) ::ₘ S.sucForm }
  /-- Left disjunction rule at world `x`. -/
  | orL {x : W} {A B : CondFormula P} {S : GlVSeq P W L} :
      GlVDeriv { S with antForm := (x, A) ::ₘ S.antForm } →
      GlVDeriv { S with antForm := (x, B) ::ₘ S.antForm } →
      GlVDeriv { S with antForm := (x, A.or B) ::ₘ S.antForm }
  /-- Right disjunction rule at world `x`. -/
  | orR {x : W} {A B : CondFormula P} {S : GlVSeq P W L} :
      GlVDeriv { S with sucForm := (x, A) ::ₘ (x, B) ::ₘ S.sucForm } →
      GlVDeriv { S with sucForm := (x, A.or B) ::ₘ S.sucForm }
  /-- Left conjunction rule at world `x`. -/
  | andL {x : W} {A B : CondFormula P} {S : GlVSeq P W L} :
      GlVDeriv { S with antForm := (x, A) ::ₘ (x, B) ::ₘ S.antForm } →
      GlVDeriv { S with antForm := (x, A.and B) ::ₘ S.antForm }
  /-- Right conjunction rule at world `x`. -/
  | andR {x : W} {A B : CondFormula P} {S : GlVSeq P W L} :
      GlVDeriv { S with sucForm := (x, A) ::ₘ S.sucForm } →
      GlVDeriv { S with sucForm := (x, B) ::ₘ S.sucForm } →
      GlVDeriv { S with sucForm := (x, A.and B) ::ₘ S.sucForm }
  /-- Left implication rule at world `x`. -/
  | impL {x : W} {A B : CondFormula P} {S : GlVSeq P W L} :
      GlVDeriv { S with sucForm := (x, A) ::ₘ S.sucForm } →
      GlVDeriv { S with antForm := (x, B) ::ₘ S.antForm } →
      GlVDeriv { S with antForm := (x, A.imp B) ::ₘ S.antForm }
  /-- Right implication rule at world `x`. -/
  | impR {x : W} {A B : CondFormula P} {S : GlVSeq P W L} :
      GlVDeriv { S with antForm := (x, A) ::ₘ S.antForm, sucForm := (x, B) ::ₘ S.sucForm } →
      GlVDeriv { S with sucForm := (x, A.imp B) ::ₘ S.sucForm }
  /-- Rule `(L⊩^∃)` with fresh world label `x`. -/
  | antExistsL {x : W} {a : L} {A : CondFormula P} {S : GlVSeq P W L} (hx : ¬ S.occursWorld x) :
      GlVDeriv { S with inSphere := (x, a) ::ₘ S.inSphere, antForm := (x, A) ::ₘ S.antForm } →
      GlVDeriv { S with antExists := (a, A) ::ₘ S.antExists }
  /-- Rule `(R⊩^∃)`: from $x \in a$ and $a \Vdash^\exists A$, add $x : A$ to the succedent. -/
  | sucExistsR {x : W} {a : L} {A : CondFormula P} {S : GlVSeq P W L} :
      (x, a) ∈ S.inSphere → (a, A) ∈ S.sucExists →
      GlVDeriv { S with sucForm := (x, A) ::ₘ S.sucForm } → GlVDeriv S
  /-- Rule `(R⪯)` with fresh sphere label `a`. -/
  | plR {x : W} {a : L} {A B : CondFormula P} {S : GlVSeq P W L} (ha : ¬ S.occursSphere a) :
      GlVDeriv { S with
        sphereOf := (a, x) ::ₘ S.sphereOf
        antExists := (a, B) ::ₘ S.antExists
        sucExists := (a, A) ::ₘ S.sucExists } →
      GlVDeriv { S with sucForm := (x, A.pl B) ::ₘ S.sucForm }
  /-- Rule `(L⪯)`: given $a \in S(x)$ and $x : A \preceq B$, branch on $a \Vdash^\exists B$
  (right) and $a \Vdash^\exists A$ (left). -/
  | plL {x : W} {a : L} {A B : CondFormula P} {S : GlVSeq P W L} :
      (a, x) ∈ S.sphereOf → (x, A.pl B) ∈ S.antForm →
      GlVDeriv { S with sucExists := (a, B) ::ₘ S.sucExists } →
      GlVDeriv { S with antExists := (a, A) ::ₘ S.antExists } → GlVDeriv S
  /-- Rule `(L⊆)`: given $x \in a$ and $a \subseteq b$, add $x \in b$ to the antecedent. -/
  | subL {x : W} {a b : L} {S : GlVSeq P W L} :
      (x, a) ∈ S.inSphere → (a, b) ∈ S.subSphere →
      GlVDeriv { S with inSphere := (x, b) ::ₘ S.inSphere } → GlVDeriv S
  /-- Rule `(Nes)`: given $a \in S(x)$ and $b \in S(x)$, branch on $a \subseteq b$ and
  $b \subseteq a$. -/
  | nes {x : W} {a b : L} {S : GlVSeq P W L} :
      (a, x) ∈ S.sphereOf → (b, x) ∈ S.sphereOf →
      GlVDeriv { S with subSphere := (a, b) ::ₘ S.subSphere } →
      GlVDeriv { S with subSphere := (b, a) ::ₘ S.subSphere } → GlVDeriv S

namespace GlVDeriv

variable {P : Type u} {W : Type v} {L : Type w}

/-- Derivation height in `G_{lV}`. -/
def height : {S : GlVSeq P W L} → GlVDeriv S → ℕ
  | _, .id _ _ _ _ => 0
  | _, .negL d | _, .negR d | _, .orR d | _, .andL d | _, .impR d | _, .antExistsL _ d
  | _, .sucExistsR _ _ d | _, .plR _ d | _, .subL _ _ d => d.height + 1
  | _, .orL d₁ d₂ | _, .andR d₁ d₂ | _, .impL d₁ d₂ | _, .plL _ _ d₁ d₂
  | _, .nes _ _ d₁ d₂ => max d₁.height d₂.height + 1

private def cast {S₁ S₂ : GlVSeq P W L} (h : S₁ = S₂) (d : GlVDeriv S₁) : GlVDeriv S₂ := h ▸ d

@[simp] private lemma height_cast {S₁ S₂ : GlVSeq P W L} (h : S₁ = S₂) (d : GlVDeriv S₁) :
    (d.cast h).height = d.height := by subst h; rfl

private lemma forall_mem_cons {α : Type*} {q : α → Prop} {a : α} {s : Multiset α}
    (ha : q a) (hs : ∀ x ∈ s, q x) : ∀ x ∈ a ::ₘ s, q x :=
  fun _ hx ↦ (Multiset.mem_cons.mp hx).elim (· ▸ ha) (hs _)

/-- Soundness of repaired `G_{lV}` with respect to sphere models (`GlVSeq.Valid`). -/
theorem sound {S : GlVSeq P W L} (d : GlVDeriv S) : GlVSeq.Valid.{u, v, w, w'} S := by
  induction d with
  | id x p hAnt hSuc =>
    intro U M ρW ρL _ _ _ hAF _; exact Or.inl ⟨(x, .atom p), hSuc, hAF _ hAnt⟩
  | @negL x A S _ ih =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    have hNeg : ¬ A.Satisfies M (ρW x) := hAF _ (Multiset.mem_cons_self _ _)
    rcases ih U M ρW ρL hIn hSph hSub (fun p hp ↦ hAF p (Multiset.mem_cons_of_mem hp)) hAE with
      ⟨p, hp, hsat⟩ | hSE
    · rcases Multiset.mem_cons.mp hp with rfl | hp'
      · exact False.elim (hNeg hsat)
      · exact Or.inl ⟨p, hp', hsat⟩
    · exact Or.inr hSE
  | @negR x A S _ ih =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    classical
    by_cases hA : A.Satisfies M (ρW x)
    · rcases ih U M ρW ρL hIn hSph hSub (forall_mem_cons hA hAF) hAE with ⟨p, hp, hsat⟩ | hSE
      · exact Or.inl ⟨p, Multiset.mem_cons_of_mem hp, hsat⟩
      · exact Or.inr hSE
    · exact Or.inl ⟨(x, A.neg), Multiset.mem_cons_self _ _, hA⟩
  | @orL x A B S _ _ ih₁ ih₂ =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    have hAF' := fun p hp ↦ hAF p (Multiset.mem_cons_of_mem hp)
    rcases hAF _ (Multiset.mem_cons_self _ _) with hA | hB
    · exact ih₁ U M ρW ρL hIn hSph hSub (forall_mem_cons hA hAF') hAE
    · exact ih₂ U M ρW ρL hIn hSph hSub (forall_mem_cons hB hAF') hAE
  | @orR x A B S _ ih =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    rcases ih U M ρW ρL hIn hSph hSub hAF hAE with ⟨p, hp, hsat⟩ | hSE
    · rcases Multiset.mem_cons.mp hp with rfl | hp₁
      · exact Or.inl ⟨(x, A.or B), Multiset.mem_cons_self _ _, Or.inl hsat⟩
      · rcases Multiset.mem_cons.mp hp₁ with rfl | hp₂
        · exact Or.inl ⟨(x, A.or B), Multiset.mem_cons_self _ _, Or.inr hsat⟩
        · exact Or.inl ⟨p, Multiset.mem_cons_of_mem hp₂, hsat⟩
    · exact Or.inr hSE
  | @andL x A B S _ ih =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    obtain ⟨hA, hB⟩ := hAF _ (Multiset.mem_cons_self _ _)
    have hAF' := fun p hp ↦ hAF p (Multiset.mem_cons_of_mem hp)
    exact ih U M ρW ρL hIn hSph hSub (forall_mem_cons hA (forall_mem_cons hB hAF')) hAE
  | @andR x A B S _ _ ih₁ ih₂ =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    rcases ih₁ U M ρW ρL hIn hSph hSub hAF hAE with ⟨p, hp, hsat⟩ | hSE
    · rcases Multiset.mem_cons.mp hp with rfl | hp'
      · rcases ih₂ U M ρW ρL hIn hSph hSub hAF hAE with ⟨q, hq, hqsat⟩ | hSE₂
        · rcases Multiset.mem_cons.mp hq with rfl | hq'
          · exact Or.inl ⟨(x, A.and B), Multiset.mem_cons_self _ _, hsat, hqsat⟩
          · exact Or.inl ⟨q, Multiset.mem_cons_of_mem hq', hqsat⟩
        · exact Or.inr hSE₂
      · exact Or.inl ⟨p, Multiset.mem_cons_of_mem hp', hsat⟩
    · exact Or.inr hSE
  | @impL x A B S _ _ ih₁ ih₂ =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    have hImp := hAF _ (Multiset.mem_cons_self _ _)
    have hAF' := fun p hp ↦ hAF p (Multiset.mem_cons_of_mem hp)
    rcases ih₁ U M ρW ρL hIn hSph hSub hAF' hAE with ⟨p, hp, hsat⟩ | hSE
    · rcases Multiset.mem_cons.mp hp with rfl | hp'
      · exact ih₂ U M ρW ρL hIn hSph hSub (forall_mem_cons (hImp hsat) hAF') hAE
      · exact Or.inl ⟨p, hp', hsat⟩
    · exact Or.inr hSE
  | @impR x A B S _ ih =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    classical
    by_cases hA : A.Satisfies M (ρW x)
    · rcases ih U M ρW ρL hIn hSph hSub (forall_mem_cons hA hAF) hAE with ⟨p, hp, hsat⟩ | hSE
      · rcases Multiset.mem_cons.mp hp with rfl | hp'
        · exact Or.inl ⟨(x, A.imp B), Multiset.mem_cons_self _ _, fun _ ↦ hsat⟩
        · exact Or.inl ⟨p, Multiset.mem_cons_of_mem hp', hsat⟩
      · exact Or.inr hSE
    · exact Or.inl ⟨(x, A.imp B), Multiset.mem_cons_self _ _, fun h ↦ False.elim (hA h)⟩
  | @antExistsL x a A S hx _ ih =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    classical
    obtain ⟨u, hu, huA⟩ := hAE _ (Multiset.mem_cons_self _ _)
    let ρW' : W → U := Function.update ρW x u
    have hEq : ∀ y, S.occursWorld y → ρW' y = ρW y := fun y hy ↦ by
      have hyx : y ≠ x := fun h ↦ hx (h ▸ hy); simp [ρW', hyx]
    rcases ih U M ρW' ρL
      (forall_mem_cons (by simpa [ρW'] using hu) fun p hp ↦ by
        rw [hEq p.1 (Or.inl ⟨p.2, hp⟩)]; exact hIn p hp)
      (fun p hp ↦ by rw [hEq p.2 (Or.inr <| Or.inl ⟨p.1, hp⟩)]; exact hSph p hp) hSub
      (forall_mem_cons (by simpa [ρW'] using huA) fun p hp ↦ by
        rw [hEq p.1 (Or.inr <| Or.inr <| Or.inl ⟨p.2, hp⟩)]; exact hAF p hp)
      (fun p hp ↦ hAE p (Multiset.mem_cons_of_mem hp)) with ⟨p, hp, hsat⟩ | hSE
    · rw [hEq p.1 (Or.inr <| Or.inr <| Or.inr ⟨p.2, hp⟩)] at hsat; exact Or.inl ⟨p, hp, hsat⟩
    · exact Or.inr hSE
  | @sucExistsR x a A S hxa haA _ ih =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    rcases ih U M ρW ρL hIn hSph hSub hAF hAE with ⟨p, hp, hsat⟩ | hSE
    · rcases Multiset.mem_cons.mp hp with rfl | hp'
      · exact Or.inr ⟨(a, A), haA, ⟨ρW x, hIn _ hxa, hsat⟩⟩
      · exact Or.inl ⟨p, hp', hsat⟩
    · exact Or.inr hSE
  | @plR x a A B S ha _ ih =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    classical
    by_cases hpl : (A.pl B).Satisfies M (ρW x)
    · exact Or.inl ⟨(x, A.pl B), Multiset.mem_cons_self _ _, hpl⟩
    · rw [CondFormula.satisfies_pl_iff] at hpl; push Not at hpl
      obtain ⟨α, hα, hαB, hαnA⟩ := hpl
      let ρL' : L → Set U := Function.update ρL a α
      have hEq : ∀ b, S.occursSphere b → ρL' b = ρL b := fun b hb ↦ by
        have hba : b ≠ a := fun h ↦ ha (h ▸ hb); simp [ρL', hba]
      rcases ih U M ρW ρL'
        (fun p hp ↦ by rw [hEq p.2 (Or.inl ⟨p.1, hp⟩)]; exact hIn p hp)
        (forall_mem_cons (by simpa [ρL'] using hα) fun p hp ↦ by
          rw [hEq p.1 (Or.inr <| Or.inl ⟨p.2, hp⟩)]; exact hSph p hp)
        (fun p hp ↦ by
          rw [hEq p.1 (Or.inr <| Or.inr <| Or.inl ⟨p.2, hp⟩),
            hEq p.2 (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨p.1, hp⟩)]; exact hSub p hp) hAF
        (forall_mem_cons (by simpa [ρL'] using hαB) fun p hp ↦ by
          rw [hEq p.1 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨p.2, hp⟩)]
          exact hAE p hp) with ⟨p, hp, hsat⟩ | ⟨p, hp, hsat⟩
      · exact Or.inl ⟨p, Multiset.mem_cons_of_mem hp, hsat⟩
      · rcases Multiset.mem_cons.mp hp with rfl | hp'
        · exact False.elim (hαnA (by simpa [ρL'] using hsat))
        · rw [hEq p.1 (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨p.2, hp'⟩)] at hsat
          exact Or.inr ⟨p, hp', hsat⟩
  | @plL x a A B S hax hAB _ _ ih₁ ih₂ =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    rcases ih₁ U M ρW ρL hIn hSph hSub hAF hAE with hSF | ⟨p, hp, hsat⟩
    · exact Or.inl hSF
    · rcases Multiset.mem_cons.mp hp with rfl | hp'
      · exact ih₂ U M ρW ρL hIn hSph hSub hAF
          (forall_mem_cons (hAF _ hAB (ρL a) (hSph _ hax) hsat) hAE)
      · exact Or.inr ⟨p, hp', hsat⟩
  | @subL x a b S hxa hab _ ih =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    exact ih U M ρW ρL (forall_mem_cons (hSub _ hab (hIn _ hxa)) hIn) hSph hSub hAF hAE
  | @nes x a b S hax hbx _ _ ih₁ ih₂ =>
    intro U M ρW ρL hIn hSph hSub hAF hAE
    rcases M.spheres_nested (ρW x) (ρL a) (ρL b) (hSph _ hax) (hSph _ hbx) with hsub | hsub
    · exact ih₁ U M ρW ρL hIn hSph (forall_mem_cons hsub hSub) hAF hAE
    · exact ih₂ U M ρW ρL hIn hSph (forall_mem_cons hsub hSub) hAF hAE

/-- Every formula derivable in repaired `G_{lV}` is $\mathbf{V}$-valid. -/
theorem sound_formula {x : W} {A : CondFormula P}
    (d : GlVDeriv (GlVSeq.singleFormulaSeq (L := L) x A)) : CondFormula.IsVValid.{u, w'} A :=
  (GlVSeq.valid_singleFormulaSeq_iff.{u, v, w, w'} x A).mp (sound d)

end GlVDeriv

/-! ### Printed Figure 11 Calculus and Counterexample (Erratum 3) -/

/-- Derivations in the printed Figure 11 calculus, where `(L⊩^∃)`, `(R⊩^∃)`, and `(R⪯)` appear
upside-down relative to `GlVDeriv` while atomic `id`, propositional rules, `(L⪯)`, `(L⊆)`, and
`(Nes)` appear as standard. -/
inductive PrintedGlVDeriv {P : Type u} {W : Type v} {L : Type w} :
    GlVSeq P W L → Type (max u v w) where
  /-- Atomic initial sequent. -/
  | id {S : GlVSeq P W L} (x : W) (p : P) :
      (x, .atom p) ∈ S.antForm → (x, .atom p) ∈ S.sucForm → PrintedGlVDeriv S
  /-- Left negation rule. -/
  | negL {x : W} {A : CondFormula P} {S : GlVSeq P W L} :
      PrintedGlVDeriv { S with sucForm := (x, A) ::ₘ S.sucForm } →
      PrintedGlVDeriv { S with antForm := (x, A.neg) ::ₘ S.antForm }
  /-- Right negation rule. -/
  | negR {x : W} {A : CondFormula P} {S : GlVSeq P W L} :
      PrintedGlVDeriv { S with antForm := (x, A) ::ₘ S.antForm } →
      PrintedGlVDeriv { S with sucForm := (x, A.neg) ::ₘ S.sucForm }
  /-- Left disjunction rule. -/
  | orL {x : W} {A B : CondFormula P} {S : GlVSeq P W L} :
      PrintedGlVDeriv { S with antForm := (x, A) ::ₘ S.antForm } →
      PrintedGlVDeriv { S with antForm := (x, B) ::ₘ S.antForm } →
      PrintedGlVDeriv { S with antForm := (x, A.or B) ::ₘ S.antForm }
  /-- Right disjunction rule. -/
  | orR {x : W} {A B : CondFormula P} {S : GlVSeq P W L} :
      PrintedGlVDeriv { S with sucForm := (x, A) ::ₘ (x, B) ::ₘ S.sucForm } →
      PrintedGlVDeriv { S with sucForm := (x, A.or B) ::ₘ S.sucForm }
  /-- Left conjunction rule. -/
  | andL {x : W} {A B : CondFormula P} {S : GlVSeq P W L} :
      PrintedGlVDeriv { S with antForm := (x, A) ::ₘ (x, B) ::ₘ S.antForm } →
      PrintedGlVDeriv { S with antForm := (x, A.and B) ::ₘ S.antForm }
  /-- Right conjunction rule. -/
  | andR {x : W} {A B : CondFormula P} {S : GlVSeq P W L} :
      PrintedGlVDeriv { S with sucForm := (x, A) ::ₘ S.sucForm } →
      PrintedGlVDeriv { S with sucForm := (x, B) ::ₘ S.sucForm } →
      PrintedGlVDeriv { S with sucForm := (x, A.and B) ::ₘ S.sucForm }
  /-- Left implication rule. -/
  | impL {x : W} {A B : CondFormula P} {S : GlVSeq P W L} :
      PrintedGlVDeriv { S with sucForm := (x, A) ::ₘ S.sucForm } →
      PrintedGlVDeriv { S with antForm := (x, B) ::ₘ S.antForm } →
      PrintedGlVDeriv { S with antForm := (x, A.imp B) ::ₘ S.antForm }
  /-- Right implication rule. -/
  | impR {x : W} {A B : CondFormula P} {S : GlVSeq P W L} :
      PrintedGlVDeriv { S with antForm := (x, A) ::ₘ S.antForm, sucForm := (x, B) ::ₘ S.sucForm } →
      PrintedGlVDeriv { S with sucForm := (x, A.imp B) ::ₘ S.sucForm }
  /-- Upside-down printed `(L⊩^∃)`. -/
  | antExistsL_printed {x : W} {a : L} {A : CondFormula P} {S : GlVSeq P W L} :
      PrintedGlVDeriv { S with antExists := (a, A) ::ₘ S.antExists } →
      PrintedGlVDeriv { S with inSphere := (x, a) ::ₘ S.inSphere, antForm := (x, A) ::ₘ S.antForm }
  /-- Upside-down printed `(R⊩^∃)`. -/
  | sucExistsR_printed {x : W} {a : L} {A : CondFormula P} {S : GlVSeq P W L} :
      (x, a) ∈ S.inSphere → (a, A) ∈ S.sucExists →
      PrintedGlVDeriv S → PrintedGlVDeriv { S with sucForm := (x, A) ::ₘ S.sucForm }
  /-- Upside-down printed `(R⪯)`. -/
  | plR_printed {x : W} {a : L} {A B : CondFormula P} {S : GlVSeq P W L}
      (ha : ¬ S.occursSphere a) :
      PrintedGlVDeriv { S with sucForm := (x, A.pl B) ::ₘ S.sucForm } →
      PrintedGlVDeriv { S with
        sphereOf := (a, x) ::ₘ S.sphereOf
        antExists := (a, B) ::ₘ S.antExists
        sucExists := (a, A) ::ₘ S.sucExists }
  /-- Rule `(L⪯)` (printed right-side-up). -/
  | plL {x : W} {a : L} {A B : CondFormula P} {S : GlVSeq P W L} :
      (a, x) ∈ S.sphereOf → (x, A.pl B) ∈ S.antForm →
      PrintedGlVDeriv { S with sucExists := (a, B) ::ₘ S.sucExists } →
      PrintedGlVDeriv { S with antExists := (a, A) ::ₘ S.antExists } → PrintedGlVDeriv S
  /-- Rule `(L⊆)` (printed right-side-up). -/
  | subL {x : W} {a b : L} {S : GlVSeq P W L} :
      (x, a) ∈ S.inSphere → (a, b) ∈ S.subSphere →
      PrintedGlVDeriv { S with inSphere := (x, b) ::ₘ S.inSphere } → PrintedGlVDeriv S
  /-- Rule `(Nes)` (printed right-side-up). -/
  | nes {x : W} {a b : L} {S : GlVSeq P W L} :
      (a, x) ∈ S.sphereOf → (b, x) ∈ S.sphereOf →
      PrintedGlVDeriv { S with subSphere := (a, b) ::ₘ S.subSphere } →
      PrintedGlVDeriv { S with subSphere := (b, a) ::ₘ S.subSphere } → PrintedGlVDeriv S

private lemma false_of_singleton_pl_eq_cons {P : Type u} {W : Type v} {x y : W} {p : P}
    {F : CondFormula P} {s : Multiset (W × CondFormula P)}
    (h : ({(x, (CondFormula.atom p).pl (.atom p))} : Multiset _) = (y, F) ::ₘ s)
    (hF : F ≠ (CondFormula.atom p).pl (.atom p)) : False := by
  have hm : (y, F) ∈ ({(x, (CondFormula.atom p).pl (.atom p))} : Multiset _) :=
    h ▸ Multiset.mem_cons_self _ _
  simp [hF] at hm

/-- Counterexample to completeness and the translation theorem for the printed Figure 11 rules:
the valid reflexivity sequent $\Rightarrow x : p \preceq p$ has no derivation in
`PrintedGlVDeriv`. -/
theorem not_printedGlVDeriv_refl_pl {P : Type u} {W : Type v} {L : Type w} (x : W) (p : P) :
    IsEmpty (PrintedGlVDeriv
      (GlVSeq.singleFormulaSeq (L := L) x ((CondFormula.atom p).pl (.atom p)))) := by
  refine ⟨fun d ↦ ?_⟩
  generalize hEq :
    GlVSeq.singleFormulaSeq (L := L) x ((CondFormula.atom p).pl (.atom p)) = S at d
  cases d with
  | id _ _ hAnt _ => rw [← hEq] at hAnt; simp [GlVSeq.singleFormulaSeq] at hAnt
  | negL _ | orL _ _ | andL _ | impL _ _ | antExistsL_printed _ =>
    have hA := congrArg GlVSeq.antForm hEq; simp [GlVSeq.singleFormulaSeq] at hA
  | negR _ => exact false_of_singleton_pl_eq_cons (congrArg GlVSeq.sucForm hEq) (by rintro ⟨⟩)
  | orR _ => exact false_of_singleton_pl_eq_cons (congrArg GlVSeq.sucForm hEq) (by rintro ⟨⟩)
  | andR _ _ => exact false_of_singleton_pl_eq_cons (congrArg GlVSeq.sucForm hEq) (by rintro ⟨⟩)
  | impR _ => exact false_of_singleton_pl_eq_cons (congrArg GlVSeq.sucForm hEq) (by rintro ⟨⟩)
  | sucExistsR_printed hIn _ _ =>
    have hI := congrArg GlVSeq.inSphere hEq; rw [← hI] at hIn; simp [GlVSeq.singleFormulaSeq] at hIn
  | plR_printed _ _ =>
    have hSph := congrArg GlVSeq.sphereOf hEq; simp [GlVSeq.singleFormulaSeq] at hSph
  | plL hSph _ _ _ | nes hSph _ _ _ =>
    rw [← hEq] at hSph; simp [GlVSeq.singleFormulaSeq] at hSph
  | subL hIn _ _ => rw [← hEq] at hIn; simp [GlVSeq.singleFormulaSeq] at hIn

/-- In contrast to `PrintedGlVDeriv`, repaired `G_{lV}` directly derives $\Rightarrow x :
p \preceq p$ given any distinct world label `y ≠ x` and sphere label `a`. -/
def GlVDeriv.reflPlAtom {P : Type u} {W : Type v} {L : Type w}
    (x y : W) (a : L) (hxy : y ≠ x) (p : P) :
    GlVDeriv (GlVSeq.singleFormulaSeq (L := L) x ((CondFormula.atom p).pl (.atom p))) := by
  have ha : ¬ (0 : GlVSeq P W L).occursSphere a := by
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> simp at h
  have hy : ¬ ({ (0 : GlVSeq P W L) with
      sphereOf := {(a, x)}, sucExists := {(a, CondFormula.atom p)} }).occursWorld y := by
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;>
      simp only [GlVSeq.inSphere_zero, GlVSeq.antForm_zero, GlVSeq.sucForm_zero,
        Multiset.notMem_zero, Multiset.mem_singleton, Prod.mk.injEq] at h
    exact hxy h.2
  exact .plR ha <| .antExistsL hy <|
    .sucExistsR (x := y) (a := a) (A := .atom p) (by simp) (by simp) <|
    .id y p (by simp) (by simp)

/-! ### Structural Admissibility in `G_{lV}` -/

namespace GlVDeriv

variable {P : Type u} {W : Type v} {L : Type w}

private lemma mem_cons_mono {α : Type*} {a : α} {s t : Multiset α} (h : ∀ x ∈ s, x ∈ t) :
    ∀ x ∈ a ::ₘ s, x ∈ a ::ₘ t :=
  fun _ hx ↦ (Multiset.mem_cons.mp hx).elim (· ▸ Multiset.mem_cons_self _ _)
    (fun h' ↦ Multiset.mem_cons_of_mem (h _ h'))

/-- Height-preserving simultaneous world- and sphere-label substitution in `G_{lV}`. -/
private theorem substLabels_aux [Infinite W] [Infinite L] :
    ∀ n {S : GlVSeq P W L} (d : GlVDeriv S), d.height ≤ n →
      ∀ (f : W → W) (g : L → L), ∃ d' : GlVDeriv (S.mapLabels f g), d'.height ≤ n := by
  intro n; induction n with
  | zero =>
    intro S d hle f g; cases d with
    | id x p hA hS =>
      exact ⟨.id (f x) p (Multiset.mem_map.mpr ⟨_, hA, rfl⟩)
        (Multiset.mem_map.mpr ⟨_, hS, rfl⟩), Nat.zero_le _⟩
    | _ => simp [height] at hle
  | succ n ih =>
    intro S d hle f g; cases d with
    | id x p hA hS =>
      exact ⟨.id (f x) p (Multiset.mem_map.mpr ⟨_, hA, rfl⟩)
        (Multiset.mem_map.mpr ⟨_, hS, rfl⟩), Nat.zero_le _⟩
    | @negL x A S₀ d₁ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle) f g
      exact ⟨(negL (x := f x) (A := A) (S := S₀.mapLabels f g)
        (d₁'.cast (by ext <;> simp [GlVSeq.mapLabels]))).cast
        (by ext <;> simp [GlVSeq.mapLabels]), by simpa [height] using Nat.succ_le_succ h₁⟩
    | @negR x A S₀ d₁ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle) f g
      exact ⟨(negR (x := f x) (A := A) (S := S₀.mapLabels f g)
        (d₁'.cast (by ext <;> simp [GlVSeq.mapLabels]))).cast
        (by ext <;> simp [GlVSeq.mapLabels]), by simpa [height] using Nat.succ_le_succ h₁⟩
    | @orL x A B S₀ d₁ d₂ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hle)) f g
      obtain ⟨d₂', h₂⟩ := ih d₂ (le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hle)) f g
      exact ⟨(orL (x := f x) (A := A) (B := B) (S := S₀.mapLabels f g)
        (d₁'.cast (by ext <;> simp [GlVSeq.mapLabels]))
        (d₂'.cast (by ext <;> simp [GlVSeq.mapLabels]))).cast (by ext <;> simp [GlVSeq.mapLabels]),
        by simpa [height] using Nat.succ_le_succ (max_le h₁ h₂)⟩
    | @orR x A B S₀ d₁ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle) f g
      exact ⟨(orR (x := f x) (A := A) (B := B) (S := S₀.mapLabels f g)
        (d₁'.cast (by ext <;> simp [GlVSeq.mapLabels]))).cast
        (by ext <;> simp [GlVSeq.mapLabels]), by simpa [height] using Nat.succ_le_succ h₁⟩
    | @andL x A B S₀ d₁ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle) f g
      exact ⟨(andL (x := f x) (A := A) (B := B) (S := S₀.mapLabels f g)
        (d₁'.cast (by ext <;> simp [GlVSeq.mapLabels]))).cast
        (by ext <;> simp [GlVSeq.mapLabels]), by simpa [height] using Nat.succ_le_succ h₁⟩
    | @andR x A B S₀ d₁ d₂ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hle)) f g
      obtain ⟨d₂', h₂⟩ := ih d₂ (le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hle)) f g
      exact ⟨(andR (x := f x) (A := A) (B := B) (S := S₀.mapLabels f g)
        (d₁'.cast (by ext <;> simp [GlVSeq.mapLabels]))
        (d₂'.cast (by ext <;> simp [GlVSeq.mapLabels]))).cast (by ext <;> simp [GlVSeq.mapLabels]),
        by simpa [height] using Nat.succ_le_succ (max_le h₁ h₂)⟩
    | @impL x A B S₀ d₁ d₂ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hle)) f g
      obtain ⟨d₂', h₂⟩ := ih d₂ (le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hle)) f g
      exact ⟨(impL (x := f x) (A := A) (B := B) (S := S₀.mapLabels f g)
        (d₁'.cast (by ext <;> simp [GlVSeq.mapLabels]))
        (d₂'.cast (by ext <;> simp [GlVSeq.mapLabels]))).cast (by ext <;> simp [GlVSeq.mapLabels]),
        by simpa [height] using Nat.succ_le_succ (max_le h₁ h₂)⟩
    | @impR x A B S₀ d₁ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle) f g
      exact ⟨(impR (x := f x) (A := A) (B := B) (S := S₀.mapLabels f g)
        (d₁'.cast (by ext <;> simp [GlVSeq.mapLabels]))).cast
        (by ext <;> simp [GlVSeq.mapLabels]), by simpa [height] using Nat.succ_le_succ h₁⟩
    | @antExistsL x a A S₀ hx d₁ =>
      classical
      obtain ⟨z, hz⟩ := (S₀.mapLabels f g).exists_fresh_world
      let f' : W → W := Function.update f x z
      have hEq : S₀.mapLabels f' g = S₀.mapLabels f g :=
        GlVSeq.mapLabels_eq_of_eqOn (fun y hy ↦ by
          have hyx : y ≠ x := fun h ↦ hx (h ▸ hy); simp [f', hyx]) (fun _ _ ↦ rfl)
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle) f' g
      have hPrem : ({ S₀ with
          inSphere := (x, a) ::ₘ S₀.inSphere, antForm := (x, A) ::ₘ S₀.antForm }).mapLabels f' g =
          { S₀.mapLabels f g with
            inSphere := (z, g a) ::ₘ (S₀.mapLabels f g).inSphere
            antForm := (z, A) ::ₘ (S₀.mapLabels f g).antForm } := by
        rw [← hEq]; ext <;> simp [GlVSeq.mapLabels, f']
      exact ⟨(antExistsL hz (d₁'.cast hPrem)).cast (by ext <;> simp [GlVSeq.mapLabels]),
        by simpa [height] using Nat.succ_le_succ h₁⟩
    | sucExistsR hIn hSE d₁ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle) f g
      exact ⟨.sucExistsR (Multiset.mem_map.mpr ⟨_, hIn, rfl⟩)
        (Multiset.mem_map.mpr ⟨_, hSE, rfl⟩) (d₁'.cast (by ext <;> simp [GlVSeq.mapLabels])),
        by simpa [height] using Nat.succ_le_succ h₁⟩
    | @plR x a A B S₀ ha d₁ =>
      classical
      obtain ⟨b, hb⟩ := (S₀.mapLabels f g).exists_fresh_sphere
      let g' : L → L := Function.update g a b
      have hEq : S₀.mapLabels f g' = S₀.mapLabels f g :=
        GlVSeq.mapLabels_eq_of_eqOn (fun _ _ ↦ rfl) (fun c hc ↦ by
          have hca : c ≠ a := fun h ↦ ha (h ▸ hc); simp [g', hca])
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle) f g'
      have hPrem : ({ S₀ with
          sphereOf := (a, x) ::ₘ S₀.sphereOf, antExists := (a, B) ::ₘ S₀.antExists
          sucExists := (a, A) ::ₘ S₀.sucExists }).mapLabels f g' = { S₀.mapLabels f g with
            sphereOf := (b, f x) ::ₘ (S₀.mapLabels f g).sphereOf
            antExists := (b, B) ::ₘ (S₀.mapLabels f g).antExists
            sucExists := (b, A) ::ₘ (S₀.mapLabels f g).sucExists } := by
        rw [← hEq]; ext <;> simp [GlVSeq.mapLabels, g']
      exact ⟨(plR hb (d₁'.cast hPrem)).cast (by ext <;> simp [GlVSeq.mapLabels]),
        by simpa [height] using Nat.succ_le_succ h₁⟩
    | plL hSph hAF d₁ d₂ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hle)) f g
      obtain ⟨d₂', h₂⟩ := ih d₂ (le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hle)) f g
      exact ⟨.plL (Multiset.mem_map.mpr ⟨_, hSph, rfl⟩) (Multiset.mem_map.mpr ⟨_, hAF, rfl⟩)
        (d₁'.cast (by ext <;> simp [GlVSeq.mapLabels]))
        (d₂'.cast (by ext <;> simp [GlVSeq.mapLabels])),
        by simpa [height] using Nat.succ_le_succ (max_le h₁ h₂)⟩
    | subL hIn hSub d₁ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle) f g
      exact ⟨.subL (Multiset.mem_map.mpr ⟨_, hIn, rfl⟩) (Multiset.mem_map.mpr ⟨_, hSub, rfl⟩)
        (d₁'.cast (by ext <;> simp [GlVSeq.mapLabels])),
        by simpa [height] using Nat.succ_le_succ h₁⟩
    | nes h₁ h₂ d₁ d₂ =>
      obtain ⟨d₁', hd₁⟩ := ih d₁ (le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hle)) f g
      obtain ⟨d₂', hd₂⟩ := ih d₂ (le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hle)) f g
      exact ⟨.nes (Multiset.mem_map.mpr ⟨_, h₁, rfl⟩) (Multiset.mem_map.mpr ⟨_, h₂, rfl⟩)
        (d₁'.cast (by ext <;> simp [GlVSeq.mapLabels]))
        (d₂'.cast (by ext <;> simp [GlVSeq.mapLabels])),
        by simpa [height] using Nat.succ_le_succ (max_le hd₁ hd₂)⟩

/-- Admissibility of world-label substitution in `G_{lV}`. -/
theorem substWorld [Infinite W] [Infinite L] {S : GlVSeq P W L} (d : GlVDeriv S) (f : W → W) :
    Nonempty (GlVDeriv (S.mapLabels f _root_.id)) := by
  obtain ⟨d', _⟩ := substLabels_aux d.height d le_rfl f _root_.id; exact ⟨d'⟩

/-- Admissibility of sphere-label substitution in `G_{lV}`. -/
theorem substSphere [Infinite W] [Infinite L] {S : GlVSeq P W L} (d : GlVDeriv S) (g : L → L) :
    Nonempty (GlVDeriv (S.mapLabels _root_.id g)) := by
  obtain ⟨d', _⟩ := substLabels_aux d.height d le_rfl _root_.id g; exact ⟨d'⟩

/-- Height-preserving structural lifting in `G_{lV}`: simultaneously establishes weakening on all
seven components and contraction on the non-decomposing components (`inSphere`, `sphereOf`,
`subSphere`, `sucExists`). -/
private theorem lift_aux [Infinite W] [Infinite L] :
    ∀ n {S₁ : GlVSeq P W L} (d : GlVDeriv S₁), d.height ≤ n →
      ∀ (S₂ : GlVSeq P W L) (Taf : Multiset (W × CondFormula P))
        (Tae : Multiset (L × CondFormula P)) (Tsf : Multiset (W × CondFormula P)),
        (∀ p, p ∈ S₁.inSphere → p ∈ S₂.inSphere) → (∀ p, p ∈ S₁.sphereOf → p ∈ S₂.sphereOf) →
        (∀ p, p ∈ S₁.subSphere → p ∈ S₂.subSphere) → S₂.antForm = S₁.antForm + Taf →
        S₂.antExists = S₁.antExists + Tae → S₂.sucForm = S₁.sucForm + Tsf →
        (∀ p, p ∈ S₁.sucExists → p ∈ S₂.sucExists) → ∃ d' : GlVDeriv S₂, d'.height ≤ n := by
  intro n; induction n with
  | zero =>
    intro S₁ d hle S₂ Taf Tae Tsf _ _ _ hAF _ hSF _; cases d with
    | id x p hA hS =>
      exact ⟨.id x p (hAF ▸ Multiset.mem_add.mpr (Or.inl hA))
        (hSF ▸ Multiset.mem_add.mpr (Or.inl hS)), Nat.zero_le _⟩
    | _ => simp [height] at hle
  | succ n ih =>
    intro S₁ d hle S₂ Taf Tae Tsf hIn hSph hSub hAF hAE hSF hSE; cases d with
    | id x p hA hS =>
      exact ⟨.id x p (hAF ▸ Multiset.mem_add.mpr (Or.inl hA))
        (hSF ▸ Multiset.mem_add.mpr (Or.inl hS)), Nat.zero_le _⟩
    | @negL x A S₀ d₁ =>
      let S₂' : GlVSeq P W L := { S₂ with antForm := S₀.antForm + Taf }
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle)
        { S₂' with sucForm := (x, A) ::ₘ S₂'.sucForm } Taf Tae Tsf hIn hSph hSub rfl hAE
        (by simp [S₂', hSF]) hSE
      exact ⟨(negL d₁').cast (by ext <;> simp [S₂', hAF]), by simpa [height] using h₁⟩
    | @negR x A S₀ d₁ =>
      let S₂' : GlVSeq P W L := { S₂ with sucForm := S₀.sucForm + Tsf }
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle)
        { S₂' with antForm := (x, A) ::ₘ S₂'.antForm } Taf Tae Tsf hIn hSph hSub
        (by simp [S₂', hAF]) hAE rfl hSE
      exact ⟨(negR d₁').cast (by ext <;> simp [S₂', hSF]), by simpa [height] using h₁⟩
    | @orL x A B S₀ d₁ d₂ =>
      let S₂' : GlVSeq P W L := { S₂ with antForm := S₀.antForm + Taf }
      obtain ⟨d₁', h₁⟩ := ih d₁ (le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hle))
        { S₂' with antForm := (x, A) ::ₘ S₂'.antForm } Taf Tae Tsf hIn hSph hSub (by simp [S₂'])
        hAE hSF hSE
      obtain ⟨d₂', h₂⟩ := ih d₂ (le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hle))
        { S₂' with antForm := (x, B) ::ₘ S₂'.antForm } Taf Tae Tsf hIn hSph hSub (by simp [S₂'])
        hAE hSF hSE
      exact ⟨(orL d₁' d₂').cast (by ext <;> simp [S₂', hAF]),
        by simpa [height] using Nat.succ_le_succ (max_le h₁ h₂)⟩
    | @orR x A B S₀ d₁ =>
      let S₂' : GlVSeq P W L := { S₂ with sucForm := S₀.sucForm + Tsf }
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle)
        { S₂' with sucForm := (x, A) ::ₘ (x, B) ::ₘ S₂'.sucForm } Taf Tae Tsf hIn hSph hSub hAF
        hAE (by simp [S₂']) hSE
      exact ⟨(orR d₁').cast (by ext <;> simp [S₂', hSF]), by simpa [height] using h₁⟩
    | @andL x A B S₀ d₁ =>
      let S₂' : GlVSeq P W L := { S₂ with antForm := S₀.antForm + Taf }
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle)
        { S₂' with antForm := (x, A) ::ₘ (x, B) ::ₘ S₂'.antForm } Taf Tae Tsf hIn hSph hSub
        (by simp [S₂']) hAE hSF hSE
      exact ⟨(andL d₁').cast (by ext <;> simp [S₂', hAF]), by simpa [height] using h₁⟩
    | @andR x A B S₀ d₁ d₂ =>
      let S₂' : GlVSeq P W L := { S₂ with sucForm := S₀.sucForm + Tsf }
      obtain ⟨d₁', h₁⟩ := ih d₁ (le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hle))
        { S₂' with sucForm := (x, A) ::ₘ S₂'.sucForm } Taf Tae Tsf hIn hSph hSub hAF hAE
        (by simp [S₂']) hSE
      obtain ⟨d₂', h₂⟩ := ih d₂ (le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hle))
        { S₂' with sucForm := (x, B) ::ₘ S₂'.sucForm } Taf Tae Tsf hIn hSph hSub hAF hAE
        (by simp [S₂']) hSE
      exact ⟨(andR d₁' d₂').cast (by ext <;> simp [S₂', hSF]),
        by simpa [height] using Nat.succ_le_succ (max_le h₁ h₂)⟩
    | @impL x A B S₀ d₁ d₂ =>
      let S₂' : GlVSeq P W L := { S₂ with antForm := S₀.antForm + Taf }
      obtain ⟨d₁', h₁⟩ := ih d₁ (le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hle))
        { S₂' with sucForm := (x, A) ::ₘ S₂'.sucForm } Taf Tae Tsf hIn hSph hSub rfl hAE
        (by simp [S₂', hSF]) hSE
      obtain ⟨d₂', h₂⟩ := ih d₂ (le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hle))
        { S₂' with antForm := (x, B) ::ₘ S₂'.antForm } Taf Tae Tsf hIn hSph hSub (by simp [S₂'])
        hAE hSF hSE
      exact ⟨(impL d₁' d₂').cast (by ext <;> simp [S₂', hAF]),
        by simpa [height] using Nat.succ_le_succ (max_le h₁ h₂)⟩
    | @impR x A B S₀ d₁ =>
      let S₂' : GlVSeq P W L := { S₂ with sucForm := S₀.sucForm + Tsf }
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle)
        { S₂' with antForm := (x, A) ::ₘ S₂'.antForm, sucForm := (x, B) ::ₘ S₂'.sucForm }
        Taf Tae Tsf hIn hSph hSub (by simp [S₂', hAF]) hAE (by simp [S₂']) hSE
      exact ⟨(impR d₁').cast (by ext <;> simp [S₂', hSF]), by simpa [height] using h₁⟩
    | @antExistsL x a A S₀ hx d₁ =>
      classical
      let S₂' : GlVSeq P W L := { S₂ with antExists := S₀.antExists + Tae }
      obtain ⟨z, hz⟩ := S₂'.exists_fresh_world
      let f : W → W := Function.update _root_.id x z
      have hEqS : S₀.mapLabels f _root_.id = S₀ := by
        conv_rhs => rw [← GlVSeq.mapLabels_id S₀]
        exact GlVSeq.mapLabels_eq_of_eqOn (fun y hy ↦ by
          have hyx : y ≠ x := fun h ↦ hx (h ▸ hy); simp [f, hyx]) (fun _ _ ↦ rfl)
      obtain ⟨d₁s, hs⟩ := substLabels_aux n d₁ (Nat.le_of_succ_le_succ hle) f _root_.id
      have hPremS : ({ S₀ with
          inSphere := (x, a) ::ₘ S₀.inSphere, antForm := (x, A) ::ₘ S₀.antForm }).mapLabels f
            _root_.id = ({ S₀ with
              inSphere := (z, a) ::ₘ S₀.inSphere
              antForm := (z, A) ::ₘ S₀.antForm } : GlVSeq P W L) := by
        conv_rhs => rw [← hEqS]
        ext <;> simp [GlVSeq.mapLabels, f]
      obtain ⟨d₁', h₁⟩ := ih (d₁s.cast hPremS) (by simpa using hs)
        { S₂' with inSphere := (z, a) ::ₘ S₂'.inSphere, antForm := (z, A) ::ₘ S₂'.antForm }
        Taf Tae Tsf (mem_cons_mono hIn) hSph hSub (by simp [S₂', hAF]) rfl hSF hSE
      exact ⟨(antExistsL hz d₁').cast (by ext <;> simp [S₂', hAE]), by simpa [height] using h₁⟩
    | @sucExistsR x a A S₀ hIn₀ hSE₀ d₁ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle)
        { S₂ with sucForm := (x, A) ::ₘ S₂.sucForm } Taf Tae Tsf hIn hSph hSub hAF hAE
        (by simp [hSF]) hSE
      exact ⟨.sucExistsR (hIn _ hIn₀) (hSE _ hSE₀) d₁', Nat.succ_le_succ h₁⟩
    | @plR x a A B S₀ ha d₁ =>
      classical
      let S₂' : GlVSeq P W L := { S₂ with sucForm := S₀.sucForm + Tsf }
      obtain ⟨b, hb⟩ := S₂'.exists_fresh_sphere
      let g : L → L := Function.update _root_.id a b
      have hEqS : S₀.mapLabels _root_.id g = S₀ := by
        conv_rhs => rw [← GlVSeq.mapLabels_id S₀]
        exact GlVSeq.mapLabels_eq_of_eqOn (fun _ _ ↦ rfl) (fun c hc ↦ by
          have hca : c ≠ a := fun h ↦ ha (h ▸ hc); simp [g, hca])
      obtain ⟨d₁s, hs⟩ := substLabels_aux n d₁ (Nat.le_of_succ_le_succ hle) _root_.id g
      have hPremS : ({ S₀ with
          sphereOf := (a, x) ::ₘ S₀.sphereOf, antExists := (a, B) ::ₘ S₀.antExists
          sucExists := (a, A) ::ₘ S₀.sucExists }).mapLabels _root_.id g = ({ S₀ with
            sphereOf := (b, x) ::ₘ S₀.sphereOf, antExists := (b, B) ::ₘ S₀.antExists
            sucExists := (b, A) ::ₘ S₀.sucExists } : GlVSeq P W L) := by
        conv_rhs => rw [← hEqS]
        ext <;> simp [GlVSeq.mapLabels, g]
      obtain ⟨d₁', h₁⟩ := ih (d₁s.cast hPremS) (by simpa using hs)
        { S₂' with
          sphereOf := (b, x) ::ₘ S₂'.sphereOf, antExists := (b, B) ::ₘ S₂'.antExists
          sucExists := (b, A) ::ₘ S₂'.sucExists }
        Taf Tae Tsf hIn (mem_cons_mono hSph) hSub hAF (by simp [S₂', hAE]) rfl (mem_cons_mono hSE)
      exact ⟨(plR hb d₁').cast (by ext <;> simp [S₂', hSF]), by simpa [height] using h₁⟩
    | @plL x a A B S₀ hSph₀ hAF₀ d₁ d₂ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hle))
        { S₂ with sucExists := (a, B) ::ₘ S₂.sucExists } Taf Tae Tsf hIn hSph hSub hAF hAE hSF
        (mem_cons_mono hSE)
      obtain ⟨d₂', h₂⟩ := ih d₂ (le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hle))
        { S₂ with antExists := (a, A) ::ₘ S₂.antExists } Taf Tae Tsf hIn hSph hSub hAF
        (by simp [hAE]) hSF hSE
      exact ⟨.plL (hSph _ hSph₀)
        (Eq.mpr (congrArg ((x, A.pl B) ∈ ·) hAF) (Multiset.mem_add.mpr (Or.inl hAF₀))) d₁' d₂',
        Nat.succ_le_succ (max_le h₁ h₂)⟩
    | @subL x a b S₀ hIn₀ hSub₀ d₁ =>
      obtain ⟨d₁', h₁⟩ := ih d₁ (Nat.le_of_succ_le_succ hle)
        { S₂ with inSphere := (x, b) ::ₘ S₂.inSphere } Taf Tae Tsf
        (mem_cons_mono hIn) hSph hSub hAF hAE hSF hSE
      exact ⟨.subL (hIn _ hIn₀) (hSub _ hSub₀) d₁', Nat.succ_le_succ h₁⟩
    | @nes x a b S₀ h₁ h₂ d₁ d₂ =>
      obtain ⟨d₁', hd₁⟩ := ih d₁ (le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hle))
        { S₂ with subSphere := (a, b) ::ₘ S₂.subSphere } Taf Tae Tsf hIn hSph
        (mem_cons_mono hSub) hAF hAE hSF hSE
      obtain ⟨d₂', hd₂⟩ := ih d₂ (le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hle))
        { S₂ with subSphere := (b, a) ::ₘ S₂.subSphere } Taf Tae Tsf hIn hSph
        (mem_cons_mono hSub) hAF hAE hSF hSE
      exact ⟨.nes (hSph _ h₁) (hSph _ h₂) d₁' d₂', Nat.succ_le_succ (max_le hd₁ hd₂)⟩

/-- Admissibility of weakening in `G_{lV}`. -/
theorem weaken [Infinite W] [Infinite L] {S : GlVSeq P W L} (d : GlVDeriv S) (T : GlVSeq P W L) :
    Nonempty (GlVDeriv (S + T)) := by
  obtain ⟨d', _⟩ := lift_aux d.height d le_rfl (S + T) T.antForm T.antExists T.sucForm
    (fun _ h ↦ Multiset.mem_add.mpr (Or.inl h)) (fun _ h ↦ Multiset.mem_add.mpr (Or.inl h))
    (fun _ h ↦ Multiset.mem_add.mpr (Or.inl h)) rfl rfl rfl
    (fun _ h ↦ Multiset.mem_add.mpr (Or.inl h))
  exact ⟨d'⟩

/-- Admissibility of weakening and contraction on the non-decomposing components (`inSphere`,
`sphereOf`, `subSphere`, `sucExists`) while preserving `antForm`, `antExists`, and `sucForm`. -/
theorem liftNonDecomp [Infinite W] [Infinite L] {S₁ S₂ : GlVSeq P W L} (d : GlVDeriv S₁)
    (hIn : ∀ p, p ∈ S₁.inSphere → p ∈ S₂.inSphere)
    (hSph : ∀ p, p ∈ S₁.sphereOf → p ∈ S₂.sphereOf)
    (hSub : ∀ p, p ∈ S₁.subSphere → p ∈ S₂.subSphere)
    (hAF : S₂.antForm = S₁.antForm) (hAE : S₂.antExists = S₁.antExists)
    (hSF : S₂.sucForm = S₁.sucForm)
    (hSE : ∀ p, p ∈ S₁.sucExists → p ∈ S₂.sucExists) : Nonempty (GlVDeriv S₂) := by
  obtain ⟨d', _⟩ := lift_aux d.height d le_rfl S₂ 0 0 0 hIn hSph hSub
    (by simp [hAF]) (by simp [hAE]) (by simp [hSF]) hSE
  exact ⟨d'⟩

/-- Structural induction for `(Mon∃)` admissibility in `G_{lV}`. -/
private theorem monExists_aux [Infinite W] [Infinite L] {a b : L} {A : CondFormula P} :
    ∀ {S₁ : GlVSeq P W L} (_ : GlVDeriv S₁) (E : Multiset (L × CondFormula P)),
      (∀ p, p ∈ S₁.sucExists ↔ p ∈ E ∨ p = (a, A)) →
      (a, b) ∈ S₁.subSphere → (b, A) ∈ E → Nonempty (GlVDeriv { S₁ with sucExists := E }) := by
  intro S₁ d; induction d with
  | id x p hA hS => intro E _ _ _; exact ⟨.id x p hA hS⟩
  | @negL _ _ S₀ _ ih =>
    intro E hSE hab hbA; obtain ⟨d'⟩ := ih E hSE hab hbA
    exact ⟨negL (S := { S₀ with sucExists := E }) d'⟩
  | @negR _ _ S₀ _ ih =>
    intro E hSE hab hbA; obtain ⟨d'⟩ := ih E hSE hab hbA
    exact ⟨negR (S := { S₀ with sucExists := E }) d'⟩
  | @orL _ _ _ S₀ _ _ ih₁ ih₂ =>
    intro E hSE hab hbA; obtain ⟨d₁⟩ := ih₁ E hSE hab hbA; obtain ⟨d₂⟩ := ih₂ E hSE hab hbA
    exact ⟨orL (S := { S₀ with sucExists := E }) d₁ d₂⟩
  | @orR _ _ _ S₀ _ ih =>
    intro E hSE hab hbA; obtain ⟨d'⟩ := ih E hSE hab hbA
    exact ⟨orR (S := { S₀ with sucExists := E }) d'⟩
  | @andL _ _ _ S₀ _ ih =>
    intro E hSE hab hbA; obtain ⟨d'⟩ := ih E hSE hab hbA
    exact ⟨andL (S := { S₀ with sucExists := E }) d'⟩
  | @andR _ _ _ S₀ _ _ ih₁ ih₂ =>
    intro E hSE hab hbA; obtain ⟨d₁⟩ := ih₁ E hSE hab hbA; obtain ⟨d₂⟩ := ih₂ E hSE hab hbA
    exact ⟨andR (S := { S₀ with sucExists := E }) d₁ d₂⟩
  | @impL _ _ _ S₀ _ _ ih₁ ih₂ =>
    intro E hSE hab hbA; obtain ⟨d₁⟩ := ih₁ E hSE hab hbA; obtain ⟨d₂⟩ := ih₂ E hSE hab hbA
    exact ⟨impL (S := { S₀ with sucExists := E }) d₁ d₂⟩
  | @impR _ _ _ S₀ _ ih =>
    intro E hSE hab hbA; obtain ⟨d'⟩ := ih E hSE hab hbA
    exact ⟨impR (S := { S₀ with sucExists := E }) d'⟩
  | @antExistsL _ _ _ S₀ hx _ ih =>
    intro E hSE hab hbA; obtain ⟨d'⟩ := ih E hSE hab hbA
    exact ⟨antExistsL (S := { S₀ with sucExists := E }) hx d'⟩
  | @sucExistsR x c C S₀ hIn₀ hSE₀ _ ih =>
    intro E hSE hab hbA; obtain ⟨d'⟩ := ih E hSE hab hbA
    rcases (hSE _).mp hSE₀ with hcC | hEqP
    · exact ⟨.sucExistsR hIn₀ hcC d'⟩
    · cases hEqP
      obtain ⟨dw⟩ := liftNonDecomp (S₂ := { S₀ with
          inSphere := (x, b) ::ₘ S₀.inSphere, sucForm := (x, A) ::ₘ S₀.sucForm, sucExists := E })
        d' (fun _ h ↦ Multiset.mem_cons_of_mem h) (fun _ h ↦ h) (fun _ h ↦ h) rfl rfl rfl
        (fun _ h ↦ h)
      exact ⟨.subL hIn₀ hab (.sucExistsR (S := { S₀ with
        inSphere := (x, b) ::ₘ S₀.inSphere, sucExists := E }) (Multiset.mem_cons_self _ _) hbA dw)⟩
  | @plR x c C D S₀ hc _ ih =>
    intro E hSE hab hbA
    have hc' : ¬ ({ S₀ with sucExists := E }).occursSphere c := by
      rintro (⟨y, h⟩ | ⟨y, h⟩ | ⟨d, h⟩ | ⟨d, h⟩ | ⟨F, h⟩ | ⟨F, h⟩)
      · exact hc (Or.inl ⟨y, h⟩)
      · exact hc (Or.inr <| Or.inl ⟨y, h⟩)
      · exact hc (Or.inr <| Or.inr <| Or.inl ⟨d, h⟩)
      · exact hc (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨d, h⟩)
      · exact hc (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨F, h⟩)
      · exact hc (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨F, (hSE _).mpr (Or.inl h)⟩)
    obtain ⟨d'⟩ := ih ((c, C) ::ₘ E) (fun p ↦ by simp only [Multiset.mem_cons, hSE]; tauto) hab
      (Multiset.mem_cons_of_mem hbA)
    exact ⟨.plR hc' d'⟩
  | @plL _ c _ D _ hSph₀ hAF₀ _ _ ih₁ ih₂ =>
    intro E hSE hab hbA
    obtain ⟨d₁⟩ := ih₁ ((c, D) ::ₘ E) (fun p ↦ by simp only [Multiset.mem_cons, hSE]; tauto) hab
      (Multiset.mem_cons_of_mem hbA)
    obtain ⟨d₂⟩ := ih₂ E hSE hab hbA; exact ⟨.plL hSph₀ hAF₀ d₁ d₂⟩
  | subL hIn₀ hSub₀ _ ih =>
    intro E hSE hab hbA; obtain ⟨d'⟩ := ih E hSE hab hbA; exact ⟨.subL hIn₀ hSub₀ d'⟩
  | nes h₁ h₂ _ _ ih₁ ih₂ =>
    intro E hSE hab hbA
    obtain ⟨d₁⟩ := ih₁ E hSE (Multiset.mem_cons_of_mem hab) hbA
    obtain ⟨d₂⟩ := ih₂ E hSE (Multiset.mem_cons_of_mem hab) hbA
    exact ⟨.nes h₁ h₂ d₁ d₂⟩

/-- Admissibility of `(Mon∃)` in `G_{lV}`: from $a \subseteq b, \Gamma \Rightarrow \Delta,
a \Vdash^\exists A, b \Vdash^\exists A$, derive $a \subseteq b, \Gamma \Rightarrow \Delta,
b \Vdash^\exists A$. -/
theorem monExists [Infinite W] [Infinite L] {S : GlVSeq P W L} {a b : L} {A : CondFormula P}
    (hab : (a, b) ∈ S.subSphere) (hbA : (b, A) ∈ S.sucExists)
    (d : GlVDeriv { S with sucExists := (a, A) ::ₘ S.sucExists }) : Nonempty (GlVDeriv S) := by
  obtain ⟨d'⟩ := monExists_aux d S.sucExists (fun p ↦ by simp [or_comm]) hab hbA
  exact ⟨d'.cast (by ext <;> rfl)⟩

/-- Iterated `(Mon∃)` over a multiset of formulas `Φ`. -/
theorem monExistsMultiset [Infinite W] [Infinite L] {a b : L} (Φ : Multiset (CondFormula P)) :
    ∀ {S : GlVSeq P W L},
      (a, b) ∈ S.subSphere → (∀ D ∈ Φ, (b, D) ∈ S.sucExists) →
      GlVDeriv { S with sucExists := Φ.map (a, ·) + S.sucExists } → Nonempty (GlVDeriv S) := by
  induction Φ using Multiset.induction_on with
  | empty => intro S _ _ d; exact ⟨d.cast (by ext <;> simp)⟩
  | cons C Φ ih =>
    intro S hab hbΦ d
    let S' : GlVSeq P W L := { S with sucExists := Φ.map (a, ·) + S.sucExists }
    have hEq : { S with sucExists := (C ::ₘ Φ).map (a, ·) + S.sucExists } =
        { S' with sucExists := (a, C) ::ₘ S'.sucExists } := by ext <;> simp [S']
    obtain ⟨d₁⟩ := monExists (S := S') hab
      (Multiset.mem_add.mpr (Or.inr (hbΦ C (Multiset.mem_cons_self _ _)))) (d.cast hEq)
    exact ih hab (fun D hD ↦ hbΦ D (Multiset.mem_cons_of_mem hD)) d₁

/-- Iterated `(R⊩^∃)` over a multiset of formulas `Φ`. -/
theorem sucExistsRMultiset {y : W} {a : L} (Φ : Multiset (CondFormula P)) :
    ∀ {S : GlVSeq P W L},
      (y, a) ∈ S.inSphere → (∀ D ∈ Φ, (a, D) ∈ S.sucExists) →
      GlVDeriv { S with sucForm := Φ.map (y, ·) + S.sucForm } → Nonempty (GlVDeriv S) := by
  induction Φ using Multiset.induction_on with
  | empty => intro S _ _ d; exact ⟨d.cast (by ext <;> simp)⟩
  | cons C Φ ih =>
    intro S hya haΦ d
    let S' : GlVSeq P W L := { S with sucForm := Φ.map (y, ·) + S.sucForm }
    have hEq : { S with sucForm := (C ::ₘ Φ).map (y, ·) + S.sucForm } =
        { S' with sucForm := (y, C) ::ₘ S'.sucForm } := by ext <;> simp [S']
    exact ih hya (fun D hD ↦ haΦ D (Multiset.mem_cons_of_mem hD))
      (.sucExistsR (S := S') hya (haΦ C (Multiset.mem_cons_self _ _)) (d.cast hEq))

end GlVDeriv

/-! ### Translation $t(S)^{x, \bar{a}}$ from `IG(V)` to `G_{lV}` -/

section ForwardTranslation

variable {P : Type u} {W : Type v} {L : Type w}

/-- Collect all succedent assertions $a_i \Vdash^\exists \Sigma_i$ for a list of labeled blocks
`B : List (CondBlock P × L)`. -/
def translateBlocksSucExists : List (CondBlock P × L) → Multiset (L × CondFormula P)
  | [] => 0
  | (b, a) :: rest => b.lhs.map (a, ·) + translateBlocksSucExists rest

@[simp] lemma translateBlocksSucExists_nil :
    translateBlocksSucExists ([] : List (CondBlock P × L)) = 0 := rfl

@[simp] lemma translateBlocksSucExists_cons (b : CondBlock P) (a : L)
    (rest : List (CondBlock P × L)) :
    translateBlocksSucExists ((b, a) :: rest) = b.lhs.map (a, ·) + translateBlocksSucExists rest :=
  rfl

/-- `translateBlocksSucExists` is invariant under list permutations. -/
lemma translateBlocksSucExists_perm {B₁ B₂ : List (CondBlock P × L)} (h : B₁.Perm B₂) :
    translateBlocksSucExists B₁ = translateBlocksSucExists B₂ := by
  induction h with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨b, a⟩; simp [ih]
  | swap p₁ p₂ l =>
    rcases p₁ with ⟨b₁, a₁⟩; rcases p₂ with ⟨b₂, a₂⟩
    simp only [translateBlocksSucExists_cons, ← Multiset.add_assoc]
    rw [Multiset.add_comm (b₂.lhs.map (a₂, ·))]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Membership in `translateBlocksSucExists B`. -/
lemma mem_translateBlocksSucExists_iff {B : List (CondBlock P × L)} {p : L × CondFormula P} :
    p ∈ translateBlocksSucExists B ↔ ∃ b, (b, p.1) ∈ B ∧ p.2 ∈ b.lhs := by
  induction B with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨b, a⟩
    simp only [translateBlocksSucExists_cons, Multiset.mem_add, Multiset.mem_map, ih,
      List.mem_cons]
    constructor
    · rintro (⟨D, hD, hEq⟩ | ⟨b', hb', hD⟩)
      · cases hEq; exact ⟨b, Or.inl rfl, hD⟩
      · exact ⟨b', Or.inr hb', hD⟩
    · rintro ⟨b', (hEq | hb'), hD⟩
      · cases hEq; exact Or.inl ⟨p.2, hD, rfl⟩
      · exact Or.inr ⟨b', hb', hD⟩

/-- The sequent translation $t(\Gamma \Rightarrow \Delta, [\Sigma_1 \triangleleft B_1], \dots,
[\Sigma_n \triangleleft B_n])^{x, a_1, \dots, a_n}$ of Section 3.5. -/
def translateIGSeq (x : W) (Γ Δ : Multiset (CondFormula P)) (B : List (CondBlock P × L)) :
    GlVSeq P W L where
  inSphere := 0
  sphereOf := (B.map fun p ↦ (p.2, x) : Multiset (L × W))
  subSphere := 0
  antForm := Γ.map (x, ·)
  antExists := (B.map fun p ↦ (p.2, p.1.rhs) : Multiset (L × CondFormula P))
  sucForm := Δ.map (x, ·)
  sucExists := translateBlocksSucExists B

/-- `translateIGSeq` is invariant under permuting the labeled block list `B`. -/
theorem translateIGSeq_perm (x : W) (Γ Δ : Multiset (CondFormula P))
    {B₁ B₂ : List (CondBlock P × L)} (h : B₁.Perm B₂) :
    translateIGSeq x Γ Δ B₁ = translateIGSeq x Γ Δ B₂ := by
  ext <;> simp only [translateIGSeq]
  · exact Multiset.coe_eq_coe.mpr (h.map _)
  · exact Multiset.coe_eq_coe.mpr (h.map _)
  · exact translateBlocksSucExists_perm h

/-- Any sphere label outside `B.map Prod.snd` is fresh in `translateIGSeq x Γ Δ B`. -/
lemma not_occursSphere_translateIGSeq (x : W) (Γ Δ : Multiset (CondFormula P))
    {B : List (CondBlock P × L)} {a : L} (ha : a ∉ B.map Prod.snd) :
    ¬ (translateIGSeq x Γ Δ B).occursSphere a := by
  rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
  · simp [translateIGSeq] at h
  · simp only [translateIGSeq, Multiset.mem_coe, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨p, hp, rfl, _⟩ := h; exact ha (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · simp [translateIGSeq] at h
  · simp [translateIGSeq] at h
  · simp only [translateIGSeq, Multiset.mem_coe, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨p, hp, rfl, _⟩ := h; exact ha (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · obtain ⟨b, hb, _⟩ := mem_translateBlocksSucExists_iff.mp h
    exact ha (List.mem_map.mpr ⟨(b, a), hb, rfl⟩)

/-- Any world label `y ≠ x` is fresh in `translateIGSeq x Γ Δ B`. -/
lemma not_occursWorld_translateIGSeq {x y : W} (hyx : y ≠ x) (Γ Δ : Multiset (CondFormula P))
    (B : List (CondBlock P × L)) : ¬ (translateIGSeq x Γ Δ B).occursWorld y := by
  rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
  · simp [translateIGSeq] at h
  · simp only [translateIGSeq, Multiset.mem_coe, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, _, _, hEq⟩ := h; exact hyx hEq.symm
  · simp only [translateIGSeq, Multiset.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, _, hEq, _⟩ := h; exact hyx hEq.symm
  · simp only [translateIGSeq, Multiset.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, _, hEq, _⟩ := h; exact hyx hEq.symm

private lemma extract_labeled_block {B : List (CondBlock P × L)} {b : CondBlock P}
    {Θ : Multiset (CondBlock P)}
    (hB : (B.map Prod.fst : Multiset (CondBlock P)) = b ::ₘ Θ)
    (hNodup : (B.map Prod.snd).Nodup) :
    ∃ a B', B.Perm ((b, a) :: B') ∧ (B'.map Prod.fst : Multiset (CondBlock P)) = Θ ∧
      a ∉ B'.map Prod.snd ∧ (B'.map Prod.snd).Nodup := by
  have hbMem : b ∈ B.map Prod.fst := Multiset.mem_coe.mp (hB ▸ Multiset.mem_cons_self _ _)
  obtain ⟨⟨b', a⟩, hMem, rfl⟩ := List.mem_map.mp hbMem
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hMem
  refine ⟨a, l₁ ++ l₂, List.perm_middle, ?_, ?_⟩
  · have hP : ((l₁ ++ (b', a) :: l₂).map Prod.fst : Multiset (CondBlock P)) =
        b' ::ₘ ((l₁ ++ l₂).map Prod.fst : Multiset (CondBlock P)) := by simp
    exact (Multiset.cons_inj_right b').mp (hP.symm.trans hB)
  · exact List.nodup_cons.mp (((List.perm_middle.map Prod.snd).nodup_iff).mp hNodup)

/-- Main Translation Theorem (Section 3.5): every derivation $\mathcal{D}$ of a sequent $S$ in the
structured calculus `IG(V)` translates to a derivation $\{\mathcal{D}\}^{x,\bar{a}}$ of
$t(S)^{x,\bar{a}}$ in the labeled calculus `G_{lV}`, for any world label `x` and pairwise distinct
sphere labels $\bar{a}$ assigned to the blocks of $S$. -/
theorem translateIGVDeriv [Infinite W] [Infinite L] {S : IGSeq P} (d : IGVDeriv S) :
    ∀ (x : W) (B : List (CondBlock P × L)),
      (B.map Prod.fst : Multiset (CondBlock P)) = S.blocks → (B.map Prod.snd).Nodup →
      Nonempty (GlVDeriv (translateIGSeq x S.ant S.suc B)) := by
  induction d with
  | id p Γ Δ Θ =>
    intro x B _ _; exact ⟨.id x p (by simp [translateIGSeq]) (by simp [translateIGSeq])⟩
  | @negL A Γ Δ _ _ ih =>
    intro x B hB hN; obtain ⟨d'⟩ := ih x B hB hN
    exact ⟨(GlVDeriv.negL (x := x) (A := A) (S := translateIGSeq x Γ Δ B)
      (d'.cast (by ext <;> simp [translateIGSeq]))).cast (by ext <;> simp [translateIGSeq])⟩
  | @negR A Γ Δ _ _ ih =>
    intro x B hB hN; obtain ⟨d'⟩ := ih x B hB hN
    exact ⟨(GlVDeriv.negR (x := x) (A := A) (S := translateIGSeq x Γ Δ B)
      (d'.cast (by ext <;> simp [translateIGSeq]))).cast (by ext <;> simp [translateIGSeq])⟩
  | @orL A B₀ Γ Δ _ _ _ ih₁ ih₂ =>
    intro x B hB hN; obtain ⟨d₁⟩ := ih₁ x B hB hN; obtain ⟨d₂⟩ := ih₂ x B hB hN
    exact ⟨(GlVDeriv.orL (x := x) (A := A) (B := B₀) (S := translateIGSeq x Γ Δ B)
      (d₁.cast (by ext <;> simp [translateIGSeq]))
      (d₂.cast (by ext <;> simp [translateIGSeq]))).cast (by ext <;> simp [translateIGSeq])⟩
  | @orR A B₀ Γ Δ _ _ ih =>
    intro x B hB hN; obtain ⟨d'⟩ := ih x B hB hN
    exact ⟨(GlVDeriv.orR (x := x) (A := A) (B := B₀) (S := translateIGSeq x Γ Δ B)
      (d'.cast (by ext <;> simp [translateIGSeq]))).cast (by ext <;> simp [translateIGSeq])⟩
  | @andL A B₀ Γ Δ _ _ ih =>
    intro x B hB hN; obtain ⟨d'⟩ := ih x B hB hN
    exact ⟨(GlVDeriv.andL (x := x) (A := A) (B := B₀) (S := translateIGSeq x Γ Δ B)
      (d'.cast (by ext <;> simp [translateIGSeq]))).cast (by ext <;> simp [translateIGSeq])⟩
  | @andR A B₀ Γ Δ _ _ _ ih₁ ih₂ =>
    intro x B hB hN; obtain ⟨d₁⟩ := ih₁ x B hB hN; obtain ⟨d₂⟩ := ih₂ x B hB hN
    exact ⟨(GlVDeriv.andR (x := x) (A := A) (B := B₀) (S := translateIGSeq x Γ Δ B)
      (d₁.cast (by ext <;> simp [translateIGSeq]))
      (d₂.cast (by ext <;> simp [translateIGSeq]))).cast (by ext <;> simp [translateIGSeq])⟩
  | @impL A B₀ Γ Δ _ _ _ ih₁ ih₂ =>
    intro x B hB hN; obtain ⟨d₁⟩ := ih₁ x B hB hN; obtain ⟨d₂⟩ := ih₂ x B hB hN
    exact ⟨(GlVDeriv.impL (x := x) (A := A) (B := B₀) (S := translateIGSeq x Γ Δ B)
      (d₁.cast (by ext <;> simp [translateIGSeq]))
      (d₂.cast (by ext <;> simp [translateIGSeq]))).cast (by ext <;> simp [translateIGSeq])⟩
  | @impR A B₀ Γ Δ _ _ ih =>
    intro x B hB hN; obtain ⟨d'⟩ := ih x B hB hN
    exact ⟨(GlVDeriv.impR (x := x) (A := A) (B := B₀) (S := translateIGSeq x Γ Δ B)
      (d'.cast (by ext <;> simp [translateIGSeq]))).cast (by ext <;> simp [translateIGSeq])⟩
  | @plR A B₀ Γ Δ Θ _ ih =>
    intro x B hB hN; classical
    obtain ⟨a, ha⟩ := (B.map Prod.snd).toFinset.exists_notMem
    have ha' : a ∉ B.map Prod.snd := by simpa using ha
    obtain ⟨d'⟩ := ih x ((⟨{A}, B₀⟩, a) :: B)
      (by simp only [List.map_cons, ← Multiset.cons_coe]; exact congrArg _ hB)
      (List.nodup_cons.mpr ⟨ha', hN⟩)
    exact ⟨(GlVDeriv.plR (x := x) (a := a) (A := A) (B := B₀) (S := translateIGSeq x Γ Δ B)
      (not_occursSphere_translateIGSeq x Γ Δ ha')
      (d'.cast (by ext <;> simp [translateIGSeq]))).cast (by ext <;> simp [translateIGSeq])⟩
  | @plL A B₀ C Γ Δ Φ Θ _ _ ih₁ ih₂ =>
    intro x B hB hN; classical
    obtain ⟨c, B', hPerm, hB', hc, hN'⟩ := extract_labeled_block hB hN
    rw [translateIGSeq_perm x _ _ hPerm]
    have hN₁ : (((⟨B₀ ::ₘ Φ, C⟩, c) :: B').map Prod.snd).Nodup := List.nodup_cons.mpr ⟨hc, hN'⟩
    obtain ⟨d₁⟩ := ih₁ x ((⟨B₀ ::ₘ Φ, C⟩, c) :: B')
      (by simp only [List.map_cons, ← Multiset.cons_coe]; exact congrArg _ hB') hN₁
    obtain ⟨a, ha⟩ := (c :: B'.map Prod.snd).toFinset.exists_notMem
    have haList : a ∉ c :: B'.map Prod.snd := by simpa using ha
    have hac : a ≠ c := fun h ↦ haList (h ▸ List.mem_cons_self ..)
    have haB' : a ∉ B'.map Prod.snd := fun h ↦ haList (List.mem_cons_of_mem _ h)
    obtain ⟨d₂⟩ := ih₂ x ((⟨Φ, A⟩, a) :: (⟨Φ, C⟩, c) :: B')
      (by simp only [List.map_cons, ← Multiset.cons_coe]; exact congrArg _ (congrArg _ hB'))
      (List.nodup_cons.mpr ⟨haList, hN₁⟩)
    let g : L → L := Function.update (id : L → L) a c
    obtain ⟨d₂s⟩ := GlVDeriv.substSphere d₂ g
    have hB'Eq : (translateIGSeq x Γ Δ B').mapLabels id g = translateIGSeq x Γ Δ B' := by
      conv_rhs => rw [← GlVSeq.mapLabels_id (translateIGSeq x Γ Δ B')]
      exact GlVSeq.mapLabels_eq_of_eqOn (fun _ _ ↦ rfl) fun d hd ↦ by
        have hda : d ≠ a := fun h ↦ not_occursSphere_translateIGSeq x Γ Δ haB' (h ▸ hd)
        simp [g, hda]
    have hSphB' := congrArg GlVSeq.sphereOf hB'Eq
    have hAEB' := congrArg GlVSeq.antExists hB'Eq
    have hSEB' := congrArg GlVSeq.sucExists hB'Eq
    have hgc : g c = c := by simp [g, hac.symm]
    have hga : g a = c := by simp [g]
    have hMapΦa : (Φ.map (a, ·)).map (fun p ↦ (g p.1, p.2)) = Φ.map (c, ·) := by
      simp [Multiset.map_map, hga]
    have hMapΦc : (Φ.map (c, ·)).map (fun p ↦ (g p.1, p.2)) = Φ.map (c, ·) := by
      simp [Multiset.map_map, hgc]
    obtain ⟨d₂c⟩ := GlVDeriv.liftNonDecomp
      (S₂ := { translateIGSeq x (A.pl B₀ ::ₘ Γ) Δ ((⟨Φ, C⟩, c) :: B') with
        antExists := (c, A) ::ₘ
          (translateIGSeq x (A.pl B₀ ::ₘ Γ) Δ ((⟨Φ, C⟩, c) :: B')).antExists }) d₂s
      (fun _ h ↦ by simp [GlVSeq.mapLabels, translateIGSeq] at h)
      (fun p hp ↦ by
        simp only [GlVSeq.mapLabels, translateIGSeq, List.map_cons, ← Multiset.cons_coe,
          Multiset.map_cons, hga, hgc, Multiset.mem_cons] at hp ⊢
        simp only [GlVSeq.mapLabels, translateIGSeq] at hSphB'; rw [hSphB'] at hp; tauto)
      (fun _ h ↦ by simp [GlVSeq.mapLabels, translateIGSeq] at h)
      (by simp [GlVSeq.mapLabels, translateIGSeq])
      (by simp only [GlVSeq.mapLabels, translateIGSeq] at hAEB' ⊢
          simp only [List.map_cons, ← Multiset.cons_coe, Multiset.map_cons, hga, hgc, hAEB'])
      (by simp [GlVSeq.mapLabels, translateIGSeq])
      (fun p hp ↦ by
        simp only [GlVSeq.mapLabels, translateIGSeq, translateBlocksSucExists_cons,
          Multiset.map_add, hMapΦa, hMapΦc, Multiset.mem_add] at hp ⊢
        simp only [GlVSeq.mapLabels, translateIGSeq] at hSEB'; rw [hSEB'] at hp; tauto)
    exact ⟨.plL (x := x) (a := c) (A := A) (B := B₀) (by simp [translateIGSeq])
      (by simp [translateIGSeq]) (d₁.cast (by ext <;> simp [translateIGSeq])) d₂c⟩
  | @com A B₀ Γ Δ Φ₁ Φ₂ Θ _ _ ih₁ ih₂ =>
    intro x B hB hN
    obtain ⟨b, B₁, hPerm₁, hB₁, _, hN₁⟩ := extract_labeled_block hB hN
    obtain ⟨c, B', hPerm₂, hB', _, _⟩ := extract_labeled_block hB₁ hN₁
    have hPerm : B.Perm ((⟨Φ₁, A⟩, b) :: (⟨Φ₂, B₀⟩, c) :: B') := hPerm₁.trans (hPerm₂.cons _)
    have hN₂ : (((⟨Φ₁, A⟩, b) :: (⟨Φ₂, B₀⟩, c) :: B').map Prod.snd).Nodup :=
      ((hPerm.map Prod.snd).nodup_iff).mp hN
    rw [translateIGSeq_perm x _ _ hPerm]
    obtain ⟨d₁⟩ := ih₁ x ((⟨Φ₁ + Φ₂, A⟩, b) :: (⟨Φ₂, B₀⟩, c) :: B')
      (by simp only [List.map_cons, ← Multiset.cons_coe]; exact congrArg _ (congrArg _ hB')) hN₂
    obtain ⟨d₂⟩ := ih₂ x ((⟨Φ₁, A⟩, b) :: (⟨Φ₁ + Φ₂, B₀⟩, c) :: B')
      (by simp only [List.map_cons, ← Multiset.cons_coe]; exact congrArg _ (congrArg _ hB')) hN₂
    let Sbase := translateIGSeq x Γ Δ ((⟨Φ₁, A⟩, b) :: (⟨Φ₂, B₀⟩, c) :: B')
    obtain ⟨d₁w⟩ := GlVDeriv.liftNonDecomp
      (S₂ := { { Sbase with subSphere := (b, c) ::ₘ Sbase.subSphere } with
        sucExists := Φ₂.map (b, ·) + Sbase.sucExists }) d₁
      (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ Multiset.mem_cons_of_mem h) rfl rfl rfl
      (fun p hp ↦ by
        simp only [Sbase, translateIGSeq, translateBlocksSucExists_cons, Multiset.map_add,
          Multiset.mem_add] at hp ⊢; tauto)
    obtain ⟨d₁'⟩ := GlVDeriv.monExistsMultiset
      (S := { Sbase with subSphere := (b, c) ::ₘ Sbase.subSphere }) Φ₂
      (show (b, c) ∈ (b, c) ::ₘ Sbase.subSphere from Multiset.mem_cons_self _ _)
      (fun D hD ↦ by
        simp only [Sbase, translateIGSeq, translateBlocksSucExists_cons, Multiset.mem_add,
          Multiset.mem_map]; exact Or.inr <| Or.inl ⟨D, hD, rfl⟩) d₁w
    obtain ⟨d₂w⟩ := GlVDeriv.liftNonDecomp
      (S₂ := { { Sbase with subSphere := (c, b) ::ₘ Sbase.subSphere } with
        sucExists := Φ₁.map (c, ·) + Sbase.sucExists }) d₂
      (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ Multiset.mem_cons_of_mem h) rfl rfl rfl
      (fun p hp ↦ by
        simp only [Sbase, translateIGSeq, translateBlocksSucExists_cons, Multiset.map_add,
          Multiset.mem_add] at hp ⊢; tauto)
    obtain ⟨d₂'⟩ := GlVDeriv.monExistsMultiset
      (S := { Sbase with subSphere := (c, b) ::ₘ Sbase.subSphere }) Φ₁
      (show (c, b) ∈ (c, b) ::ₘ Sbase.subSphere from Multiset.mem_cons_self _ _)
      (fun D hD ↦ by
        simp only [Sbase, translateIGSeq, translateBlocksSucExists_cons, Multiset.mem_add,
          Multiset.mem_map]; exact Or.inl ⟨D, hD, rfl⟩) d₂w
    exact ⟨.nes (x := x) (a := b) (b := c) (by simp [translateIGSeq]) (by simp [translateIGSeq])
      d₁' d₂'⟩
  | @jump A Γ Δ Φ Θ _ ih =>
    intro x B hB hN; classical
    obtain ⟨a, B', hPerm, _, _, _⟩ := extract_labeled_block hB hN
    rw [translateIGSeq_perm x _ _ hPerm]
    obtain ⟨y, hy⟩ := ({x} : Finset W).exists_notMem
    have hyx : y ≠ x := by simpa using hy
    obtain ⟨dPrem⟩ := ih y [] rfl List.nodup_nil
    let S₀ : GlVSeq P W L := { translateIGSeq x Γ Δ B' with
      sphereOf := (a, x) ::ₘ (translateIGSeq x Γ Δ B').sphereOf
      sucExists := Φ.map (a, ·) + (translateIGSeq x Γ Δ B').sucExists }
    obtain ⟨dw⟩ := GlVDeriv.weaken dPrem { S₀ with inSphere := {(y, a)} }
    obtain ⟨dR⟩ := GlVDeriv.sucExistsRMultiset (y := y) (a := a)
      (S := { S₀ with inSphere := (y, a) ::ₘ S₀.inSphere, antForm := (y, A) ::ₘ S₀.antForm }) Φ
      (show (y, a) ∈ (y, a) ::ₘ S₀.inSphere from Multiset.mem_cons_self _ _)
      (fun D hD ↦ by simp only [S₀, Multiset.mem_add, Multiset.mem_map]; exact Or.inl ⟨D, hD, rfl⟩)
      (dw.cast (by ext <;> simp [translateIGSeq, S₀]))
    have hyFresh : ¬ S₀.occursWorld y := by
      rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
      · exact not_occursWorld_translateIGSeq hyx Γ Δ B' (Or.inl ⟨_, h⟩)
      · simp only [S₀, Multiset.mem_cons] at h
        rcases h with hEq | h'
        · exact hyx (congrArg Prod.snd hEq)
        · exact not_occursWorld_translateIGSeq hyx Γ Δ B' (Or.inr <| Or.inl ⟨_, h'⟩)
      · exact not_occursWorld_translateIGSeq hyx Γ Δ B' (Or.inr <| Or.inr <| Or.inl ⟨_, h⟩)
      · exact not_occursWorld_translateIGSeq hyx Γ Δ B' (Or.inr <| Or.inr <| Or.inr ⟨_, h⟩)
    exact ⟨(GlVDeriv.antExistsL hyFresh dR).cast (by ext <;> simp [S₀, translateIGSeq])⟩

/-- Formula-level specialization of the translation theorem: every formula derivable in `IG(V)` is
derivable at any world label `x` in `G_{lV}`. -/
theorem translateIGVDeriv_formula [Infinite W] [Infinite L] {A : CondFormula P}
    (d : IGVDeriv ⟨0, {A}, 0⟩) (x : W) :
    Nonempty (GlVDeriv (GlVSeq.singleFormulaSeq (L := L) x A)) := by
  obtain ⟨d'⟩ := translateIGVDeriv (L := L) d x [] rfl List.nodup_nil
  exact ⟨d'.cast (by ext <;> simp [translateIGSeq, GlVSeq.singleFormulaSeq])⟩

/-- Translated worked example from Section 3.5: for arbitrary formulas `A` and `B`,
$\Rightarrow x : (A \preceq B) \lor (B \preceq A)$ is derivable in `G_{lV}`. -/
theorem exampleCO_glV [Infinite W] [Infinite L] (x : W) (A B : CondFormula P) :
    Nonempty (GlVDeriv (GlVSeq.singleFormulaSeq (L := L) x ((A.pl B).or (B.pl A)))) :=
  translateIGVDeriv_formula (IGVDeriv.exampleCO A B) x

end ForwardTranslation

/-! ### Reverse Sequent Reassembly $G_{lV} \to \mathrm{IG}(V)$ and Section 3.5 Example -/

section ReverseReassembly

variable {P : Type u} {W : Type v} {L : Type w}

/-- Reassemble a single block $[\Sigma \triangleleft A]$ for an antecedent assertion
$a \Vdash^\exists A$ in `S`, collecting every $D$ with $b \Vdash^\exists D$ in the succedent such
that $b = a$ or $a \subseteq b$ occurs in `S.subSphere`. -/
def reassembleBlock [DecidableEq L] (S : GlVSeq P W L) (a : L) (A : CondFormula P) :
    CondBlock P :=
  ⟨(S.sucExists.filter fun p ↦ p.1 = a ∨ (a, p.1) ∈ S.subSphere).map Prod.snd, A⟩

/-- Reverse sequent translation reassembling an `IG(V)` sequent from a single-world labeled
sequent `S` of `G_{lV}` by grouping succedent $b \Vdash^\exists D$ formulas into blocks along
sphere-inclusion edges $a \subseteq b$. -/
def reassembleIGSeq [DecidableEq L] (S : GlVSeq P W L) : IGSeq P where
  ant := S.antForm.map Prod.snd
  suc := S.sucForm.map Prod.snd
  blocks := S.antExists.map fun p ↦ reassembleBlock S p.1 p.2

private lemma filter_map_pair_of_forall {c : L} (Φ : Multiset (CondFormula P))
    (q : L × CondFormula P → Prop) [DecidablePred q] (hq : ∀ D, q (c, D)) :
    (Φ.map (c, ·)).filter q = Φ.map (c, ·) := by
  rw [Multiset.filter_eq_self]
  rintro p hp; obtain ⟨D, _, rfl⟩ := Multiset.mem_map.mp hp; exact hq D

private lemma filter_map_pair_of_forall_not {c : L} (Φ : Multiset (CondFormula P))
    (q : L × CondFormula P → Prop) [DecidablePred q] (hq : ∀ D, ¬ q (c, D)) :
    (Φ.map (c, ·)).filter q = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro p hp; obtain ⟨hpMem, hqP⟩ := Multiset.mem_filter.mp hp
  obtain ⟨D, _, rfl⟩ := Multiset.mem_map.mp hpMem; exact hq D hqP

private lemma filter_translateBlocksSucExists_eq_zero [DecidableEq L]
    {B : List (CondBlock P × L)} {a : L} (ha : a ∉ B.map Prod.snd) :
    (translateBlocksSucExists B).filter (fun p ↦ p.1 = a) = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro p hp; obtain ⟨hpMem, rfl⟩ := Multiset.mem_filter.mp hp
  obtain ⟨b, hb, _⟩ := mem_translateBlocksSucExists_iff.mp hpMem
  exact ha (List.mem_map.mpr ⟨(b, p.1), hb, rfl⟩)

/-- `reassembleIGSeq` is a left inverse to `translateIGSeq` whenever the sphere labels assigned to
blocks are pairwise distinct. -/
theorem reassembleIGSeq_translateIGSeq [DecidableEq L] (x : W) (Γ Δ : Multiset (CondFormula P))
    (B : List (CondBlock P × L)) (hNodup : (B.map Prod.snd).Nodup) :
    reassembleIGSeq (translateIGSeq x Γ Δ B) =
      ⟨Γ, Δ, (B.map Prod.fst : Multiset (CondBlock P))⟩ := by
  ext <;> simp only [reassembleIGSeq]
  · simp [translateIGSeq, Multiset.map_map]
  · simp [translateIGSeq, Multiset.map_map]
  · change ((B.map fun p ↦ (p.2, p.1.rhs) : Multiset (L × CondFormula P)).map
      fun p ↦ reassembleBlock (translateIGSeq x Γ Δ B) p.1 p.2) = _
    rw [Multiset.map_coe, List.map_map]
    refine Multiset.coe_eq_coe.mpr (List.Perm.of_eq ?_)
    have hStep : ∀ (B₁ B₂ : List (CondBlock P × L)),
        (B₁.map Prod.snd).Nodup → (∀ p ∈ B₁, p.2 ∉ B₂.map Prod.snd) →
        B₁.map (fun p ↦ reassembleBlock (translateIGSeq x Γ Δ (B₁ ++ B₂)) p.2 p.1.rhs) =
          B₁.map Prod.fst := by
      intro B₁; induction B₁ with
      | nil => intro _ _ _; rfl
      | cons hd tl ih =>
        intro B₂ hN hDisj; rcases hd with ⟨b, a⟩
        obtain ⟨haTl, hNTl⟩ := List.nodup_cons.mp hN
        have haRest : a ∉ (tl ++ B₂).map Prod.snd := by
          simp only [List.map_append, List.mem_append, not_or]
          exact ⟨haTl, hDisj (b, a) (List.mem_cons_self ..)⟩
        simp only [List.map_cons, List.cons.injEq]; constructor
        · ext
          · simp only [reassembleBlock, translateIGSeq, List.cons_append,
              translateBlocksSucExists_cons, Multiset.notMem_zero, or_false, Multiset.filter_add,
              filter_translateBlocksSucExists_eq_zero haRest, Multiset.add_zero]
            rw [filter_map_pair_of_forall b.lhs _ (fun _ ↦ rfl), Multiset.map_map]; simp
          · rfl
        · have hEqSeq : translateIGSeq x Γ Δ ((b, a) :: (tl ++ B₂)) =
              translateIGSeq x Γ Δ (tl ++ (b, a) :: B₂) :=
            translateIGSeq_perm x Γ Δ List.perm_middle.symm
          have hDisj' : ∀ p ∈ tl, p.2 ∉ ((b, a) :: B₂).map Prod.snd := by
            intro p hp; simp only [List.map_cons, List.mem_cons, not_or]
            exact ⟨fun hEq ↦ haTl (hEq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩),
              hDisj p (List.mem_cons_of_mem _ hp)⟩
          simpa only [List.cons_append, hEqSeq] using ih ((b, a) :: B₂) hNTl hDisj'
    simpa [Function.comp_def] using hStep B [] hNodup (by simp)

/-- Semantic soundness of `reassembleIGSeq` for single-world labeled sequents at `x`: if the
reassembled `IG(V)` sequent holds at `(M, ρW x)`, then the labeled sequent holds under `(ρW, ρL)`.
-/
theorem reassembleIGSeq_sound [DecidableEq L] {U : Type w'} (M : SphereModel P U)
    (ρW : W → U) (ρL : L → Set U) (x : W) {S : GlVSeq P W L}
    (hAntW : ∀ p ∈ S.antForm, p.1 = x) (hSucW : ∀ p ∈ S.sucForm, p.1 = x)
    (hAntSph : ∀ p ∈ S.antExists, (p.1, x) ∈ S.sphereOf)
    (hIG : (reassembleIGSeq S).SphereHoldsAt M (ρW x)) : S.HoldsAt M ρW ρL := by
  intro _ hSph hSub hAF hAE
  have hAntIG : ∀ A ∈ (reassembleIGSeq S).ant, A.Satisfies M (ρW x) := fun A hA ↦ by
    obtain ⟨⟨y, A'⟩, hp, rfl⟩ := Multiset.mem_map.mp hA; exact (hAntW _ hp) ▸ hAF _ hp
  rcases (IGSeq.sphereHoldsAt_iff M (ρW x) _).mp hIG hAntIG with ⟨B, hB, hBsat⟩ | ⟨blk, hblk, hSat⟩
  · obtain ⟨⟨y, B'⟩, hp, rfl⟩ := Multiset.mem_map.mp hB
    exact Or.inl ⟨(y, B'), hp, (hSucW _ hp).symm ▸ hBsat⟩
  · obtain ⟨⟨a, A⟩, haA, rfl⟩ := Multiset.mem_map.mp hblk
    obtain ⟨D, hD, haD⟩ := hSat (ρL a) (hSph _ (hAntSph _ haA)) (hAE _ haA)
    simp only [reassembleBlock, Multiset.mem_map, Multiset.mem_filter] at hD
    obtain ⟨⟨b, D'⟩, ⟨hbD, hRel⟩, rfl⟩ := hD
    rcases hRel with rfl | hab
    · exact Or.inr ⟨(b, D'), hbD, haD⟩
    · exact Or.inr ⟨(b, D'), hbD, haD.mono (hSub _ hab)⟩

/-- The Section 3.5 example labeled sequent
$a_1 \subseteq a_2, a_2 \subseteq a_3, a_1 \subseteq a_3, a_1 \in S(x), a_2 \in S(x),
a_3 \in S(x), a_1 \Vdash^\exists A_1, a_2 \Vdash^\exists A_2, a_3 \Vdash^\exists A_3, x : \Gamma
\Rightarrow x : \Delta, a_1 \Vdash^\exists \Sigma_1, a_2 \Vdash^\exists \Sigma_2,
a_3 \Vdash^\exists \Sigma_3$. -/
def exampleReassembleSeq (x : W) (a₁ a₂ a₃ : L)
    (Γ Δ : Multiset (CondFormula P)) (A₁ A₂ A₃ : CondFormula P)
    (Φ₁ Φ₂ Φ₃ : Multiset (CondFormula P)) : GlVSeq P W L where
  inSphere := 0
  sphereOf := {(a₁, x), (a₂, x), (a₃, x)}
  subSphere := {(a₁, a₂), (a₂, a₃), (a₁, a₃)}
  antForm := Γ.map (x, ·)
  antExists := {(a₁, A₁), (a₂, A₂), (a₃, A₃)}
  sucForm := Δ.map (x, ·)
  sucExists := Φ₁.map (a₁, ·) + Φ₂.map (a₂, ·) + Φ₃.map (a₃, ·)

/-- Verification of the Section 3.5 reverse-translation example: for pairwise distinct sphere
labels `a₁, a₂, a₃`, `reassembleIGSeq` maps `exampleReassembleSeq` to
$\Gamma \Rightarrow \Delta, [\Sigma_1, \Sigma_2, \Sigma_3 \triangleleft A_1],
[\Sigma_2, \Sigma_3 \triangleleft A_2], [\Sigma_3 \triangleleft A_3]$. -/
theorem reassembleIGSeq_example [DecidableEq L] (x : W) {a₁ a₂ a₃ : L}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (Γ Δ : Multiset (CondFormula P)) (A₁ A₂ A₃ : CondFormula P)
    (Φ₁ Φ₂ Φ₃ : Multiset (CondFormula P)) :
    reassembleIGSeq (exampleReassembleSeq x a₁ a₂ a₃ Γ Δ A₁ A₂ A₃ Φ₁ Φ₂ Φ₃) =
      ⟨Γ, Δ, {⟨Φ₁ + Φ₂ + Φ₃, A₁⟩, ⟨Φ₂ + Φ₃, A₂⟩, ⟨Φ₃, A₃⟩}⟩ := by
  let S := exampleReassembleSeq x a₁ a₂ a₃ Γ Δ A₁ A₂ A₃ Φ₁ Φ₂ Φ₃
  have hSuc : S.sucExists = Φ₁.map (a₁, ·) + Φ₂.map (a₂, ·) + Φ₃.map (a₃, ·) := rfl
  have hb₁ : reassembleBlock S a₁ A₁ = ⟨Φ₁ + Φ₂ + Φ₃, A₁⟩ := by
    ext <;> [simp only [reassembleBlock, hSuc, Multiset.filter_add]; rfl]
    rw [filter_map_pair_of_forall Φ₁ _ (fun _ ↦ Or.inl rfl),
      filter_map_pair_of_forall Φ₂ _ (fun _ ↦ Or.inr (by simp [S, exampleReassembleSeq])),
      filter_map_pair_of_forall Φ₃ _ (fun _ ↦ Or.inr (by simp [S, exampleReassembleSeq]))]
    simp [Multiset.map_add, Multiset.map_map]
  have hb₂ : reassembleBlock S a₂ A₂ = ⟨Φ₂ + Φ₃, A₂⟩ := by
    ext <;> [simp only [reassembleBlock, hSuc, Multiset.filter_add]; rfl]
    rw [filter_map_pair_of_forall_not Φ₁ _
        (fun _ ↦ by simp [S, exampleReassembleSeq, h₁₂, h₁₂.symm, h₁₃]),
      filter_map_pair_of_forall Φ₂ _ (fun _ ↦ Or.inl rfl),
      filter_map_pair_of_forall Φ₃ _ (fun _ ↦ Or.inr (by simp [S, exampleReassembleSeq]))]
    simp [Multiset.map_add, Multiset.map_map]
  have hb₃ : reassembleBlock S a₃ A₃ = ⟨Φ₃, A₃⟩ := by
    ext <;> [simp only [reassembleBlock, hSuc, Multiset.filter_add]; rfl]
    rw [filter_map_pair_of_forall_not Φ₁ _
        (fun _ ↦ by simp [S, exampleReassembleSeq, h₁₂, h₁₃, h₁₃.symm, h₂₃.symm]),
      filter_map_pair_of_forall_not Φ₂ _
        (fun _ ↦ by simp [S, exampleReassembleSeq, h₁₃.symm, h₂₃, h₂₃.symm]),
      filter_map_pair_of_forall Φ₃ _ (fun _ ↦ Or.inl rfl)]
    simp [Multiset.map_map]
  change reassembleIGSeq S = _
  ext <;> simp only [reassembleIGSeq]
  · simp [S, exampleReassembleSeq, Multiset.map_map]
  · simp [S, exampleReassembleSeq, Multiset.map_map]
  · have hAE : S.antExists = {(a₁, A₁), (a₂, A₂), (a₃, A₃)} := rfl
    rw [hAE]; simp [hb₁, hb₂, hb₃]

end ReverseReassembly

end Papers.arxiv_2312_03426
