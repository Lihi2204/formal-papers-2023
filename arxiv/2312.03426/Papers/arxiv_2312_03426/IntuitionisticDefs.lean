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

public import PaperLib.Logic.Intuitionistic.Kripke
public import Mathlib.Data.Multiset.Sum

/-!
# Intuitionistic Logic IL: Semantics, `S(IL)`, `N(IL)`, and Formula Translation

Formalizes the intuitionistic logic foundations and internal calculi from Lyon et al.
(`arXiv:2312.03426`, published DOI `10.18778/0138-0680.2025.02`):

- Section 1.3: Semantic bridge connecting persistent Kripke valuations on nonempty preorders to
  `PaperLib.Logic.Intuitionistic.Kripke` (`IntFormula`, `IntFormula.Forces`,
  `IntFormula.ValidInKripke`, `IntFormula.KripkeEntails`), plus finite list connectives.
- Section 2.1: Multi-succedent Gentzen calculus $\mathsf{S(IL)}$
  (`SILDerivH`, `SILDeriv`), Kripke soundness, generalized identity, height-preserving weakening,
  invertibility, contraction, and syntactic cut-admissibility (`SILDeriv.cut`).
- Section 2.5: Unordered nested sequents (`IntNestedSeq`),
  contexts (`IntNestedCtx`), nested calculus $\mathsf{N(IL)}$ (`NILDeriv`), worked derivation of
  $(p \supset q) \supset (p \supset q)$ (`NILDeriv.exampleImpSelf`), and soundness.
- Section 4.1: Formula translation $\tau$ (`nilFormula`) and semantic
  equivalence (`forces_nilFormula_iff`).

## Main declarations

- `persistentValuation`, `IsIntValid`, `isIntValid_iff_kripkeEntails_empty`, `intFormulaSize`,
  `intListAnd`, `intListOr`.
- `SILSeq`, `SILDerivH`, `SILDeriv`, `SILDeriv.sound`, `SILDeriv.genId`, `SILDeriv.wkL`,
  `SILDeriv.wkR`, `SILDeriv.ctrL`, `SILDeriv.ctrR`, `SILDeriv.cut`.
- `IntNestedSeq`, `IntNestedCtx`, `NILDeriv`, `NILDeriv.exampleImpSelf`, `NILDeriv.sound`.
- `nilFormula`, `forces_nilFormula_iff`.

## Source correspondence

- `main_BSL.tex` (§1.3, lines 440–468): `persistentValuation`, `IsIntValid`,
  `isIntValid_iff_kripkeEntails_empty`, `isIntValid_iff_persistent`.
- `main_BSL.tex` (§2.1, lines 901–942): `SILSeq`, `SILDeriv`, `SILDeriv.sound`, `SILDeriv.cut`.
- `main_BSL.tex` (§2.5, lines 1592–1684): `IntNestedSeq`, `NILDeriv`,
  `NILDeriv.exampleImpSelf`, `NILDeriv.sound`.
- `main_BSL.tex` (§4.1, line 4352): `nilFormula`, `forces_nilFormula_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03426

universe u v w

/-! ### Multiset Splitting Helpers -/

section MultisetHelpers

/-- Splitting a multiset equality `s₁ + {a} = s₂ + {b}` according to whether `a = b`. -/
lemma multiset_add_singleton_eq {α : Type*} {s₁ s₂ : Multiset α} {a b : α}
    (h : s₁ + {a} = s₂ + {b}) :
    (a = b ∧ s₁ = s₂) ∨ ∃ t, s₁ = t + {b} ∧ s₂ = t + {a} := by
  classical
  by_cases hab : a = b
  · subst hab; exact Or.inl ⟨rfl, add_right_cancel h⟩
  · have hb : b ∈ s₁ := by
      have hmem : b ∈ s₁ + {a} := by rw [h]; simp
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hmem
      exact hmem.resolve_right (Ne.symm hab)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hb
    have hcons : b ::ₘ t = t + {b} := by rw [add_comm, Multiset.singleton_add]
    refine Or.inr ⟨t, hcons, ?_⟩
    rw [hcons] at h
    exact (add_right_cancel (by rw [add_right_comm]; exact h)).symm

/-- Splitting a duplicated-element equality `s₁ + {c} + {c} = s₂ + {x}`. -/
lemma multiset_add_dup_eq {α : Type*} {s₁ s₂ : Multiset α} {c x : α}
    (h : s₁ + {c} + {c} = s₂ + {x}) :
    (c = x ∧ s₁ + {c} = s₂) ∨ ∃ t, s₁ = t + {x} ∧ s₂ = t + {c} + {c} := by
  rcases multiset_add_singleton_eq h with ⟨rfl, h₁⟩ | ⟨t₁, ht₁, rfl⟩
  · exact Or.inl ⟨rfl, h₁⟩
  · rcases multiset_add_singleton_eq ht₁ with ⟨rfl, rfl⟩ | ⟨t₂, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨t₂, rfl, rfl⟩

end MultisetHelpers

/-! ### Section 1.3: Intuitionistic Logic Semantics Bridge -/

section IntuitionisticSemantics

variable {P : Type u} {W : Type w}

/-- Package a persistent set-valued valuation `V : P → Set W` on a preorder `W` as an
`UpperSet`-valued valuation matching `IntFormula.Forces`. -/
def persistentValuation [Preorder W] (V : P → Set W) (hV : ∀ p, IsUpperSet (V p)) :
    P → UpperSet W :=
  fun p ↦ ⟨V p, hV p⟩

/-- Definitional expansion of `persistentValuation`. -/
lemma persistentValuation_def [Preorder W] (V : P → Set W) (hV : ∀ p, IsUpperSet (V p)) :
    persistentValuation V hV = fun p ↦ ⟨V p, hV p⟩ := by rfl

/-- Membership in `persistentValuation V hV p` is membership in `V p`. -/
@[simp]
lemma mem_persistentValuation [Preorder W] (V : P → Set W) (hV : ∀ p, IsUpperSet (V p))
    (w : W) (p : P) : w ∈ persistentValuation V hV p ↔ w ∈ V p := Iff.rfl

/-- Atomic forcing under `persistentValuation V hV` is membership in `V p`. -/
lemma forces_persistentValuation_var [Preorder W] (V : P → Set W) (hV : ∀ p, IsUpperSet (V p))
    (w : W) (p : P) : IntFormula.Forces (persistentValuation V hV) w (.var p) ↔ w ∈ V p := Iff.rfl

/-- An intuitionistic formula `A : IntFormula P` is intuitionistically valid (Section 1.3) iff it
holds at every world of every nonempty preorder Kripke model in universe `u`. -/
@[expose] def IsIntValid (A : IntFormula P) : Prop :=
  ∀ (W : Type u) [Nonempty W] [Preorder W] (V : P → UpperSet W), IntFormula.ValidInKripke V A

/-- Definitional unfolding of `IsIntValid`. -/
lemma isIntValid_def (A : IntFormula P) :
    IsIntValid A =
      ∀ (W : Type u) [Nonempty W] [Preorder W] (V : P → UpperSet W),
        IntFormula.ValidInKripke V A := by rfl

/-- `IsIntValid` coincides with canonical `IntFormula.KripkeEntails ∅`. -/
theorem isIntValid_iff_kripkeEntails_empty (A : IntFormula P) :
    IsIntValid A ↔ IntFormula.KripkeEntails ∅ A :=
  ⟨fun h W _ V w _ ↦ have : Nonempty W := ⟨w⟩; h W V w, fun h W _ _ V w ↦ h W V w (by simp)⟩

/-- `IsIntValid` expressed directly via persistent set-valued valuations `V : P → Set W`. -/
theorem isIntValid_iff_persistent (A : IntFormula P) :
    IsIntValid A ↔
      ∀ (W : Type u) [Nonempty W] [Preorder W] (V : P → Set W) (hV : ∀ p, IsUpperSet (V p))
        (w : W), IntFormula.Forces (persistentValuation V hV) w A :=
  ⟨fun h W _ _ V hV w ↦ h W (persistentValuation V hV) w,
    fun h W _ _ V w ↦ h W (fun p ↦ (V p : Set W)) (fun p ↦ (V p).upper) w⟩

/-- Structural size of an `IntFormula P` (strictly positive on every formula). -/
def intFormulaSize : IntFormula P → ℕ
  | .var _ | .bot => 1
  | .and A B | .or A B | .imp A B => intFormulaSize A + intFormulaSize B + 1

/-- Structural size of an atomic variable is `1`. -/
@[simp] lemma intFormulaSize_var (p : P) : intFormulaSize (IntFormula.var p) = 1 := by rfl
/-- Structural size of falsum is `1`. -/
@[simp] lemma intFormulaSize_bot : intFormulaSize (IntFormula.bot : IntFormula P) = 1 := by rfl
/-- Structural size of a conjunction. -/
@[simp] lemma intFormulaSize_and (A B : IntFormula P) :
    intFormulaSize (A.and B) = intFormulaSize A + intFormulaSize B + 1 := by rfl
/-- Structural size of a disjunction. -/
@[simp] lemma intFormulaSize_or (A B : IntFormula P) :
    intFormulaSize (A.or B) = intFormulaSize A + intFormulaSize B + 1 := by rfl
/-- Structural size of an implication. -/
@[simp] lemma intFormulaSize_imp (A B : IntFormula P) :
    intFormulaSize (A.imp B) = intFormulaSize A + intFormulaSize B + 1 := by rfl
/-- Every formula has strictly positive structural size. -/
lemma intFormulaSize_pos (A : IntFormula P) : 0 < intFormulaSize A := by cases A <;> simp

/-- Finite conjunction $\bigwedge l$ of a list of intuitionistic formulas (`IntFormula.top` on
`[]`). -/
@[expose] def intListAnd : List (IntFormula P) → IntFormula P
  | [] => .top
  | A :: As => A.and (intListAnd As)

/-- Empty list conjunction is `IntFormula.top`. -/
@[simp] lemma intListAnd_nil : intListAnd ([] : List (IntFormula P)) = .top := by rfl
/-- Cons clause for `intListAnd`. -/
@[simp] lemma intListAnd_cons (A : IntFormula P) (As : List (IntFormula P)) :
    intListAnd (A :: As) = A.and (intListAnd As) := by rfl

/-- Kripke forcing of `intListAnd l` holds iff every formula in `l` is forced. -/
@[simp]
theorem forces_intListAnd_iff [Preorder W] (V : P → UpperSet W) (w : W)
    (l : List (IntFormula P)) :
    IntFormula.Forces V w (intListAnd l) ↔ ∀ A ∈ l, IntFormula.Forces V w A := by
  induction l with | nil => simp | cons A As ih => simp [ih]

/-- Finite disjunction $\bigvee l$ of a list of intuitionistic formulas (`IntFormula.bot` on
`[]`). -/
@[expose] def intListOr : List (IntFormula P) → IntFormula P
  | [] => .bot
  | A :: As => A.or (intListOr As)

/-- Empty list disjunction is `IntFormula.bot`. -/
@[simp] lemma intListOr_nil : intListOr ([] : List (IntFormula P)) = .bot := by rfl
/-- Cons clause for `intListOr`. -/
@[simp] lemma intListOr_cons (A : IntFormula P) (As : List (IntFormula P)) :
    intListOr (A :: As) = A.or (intListOr As) := by rfl

/-- Kripke forcing of `intListOr l` holds iff some formula in `l` is forced. -/
@[simp]
theorem forces_intListOr_iff [Preorder W] (V : P → UpperSet W) (w : W)
    (l : List (IntFormula P)) :
    IntFormula.Forces V w (intListOr l) ↔ ∃ A ∈ l, IntFormula.Forces V w A := by
  induction l with | nil => simp | cons A As ih => simp [ih]

end IntuitionisticSemantics

/-! ### Section 2.1: Multi-Succedent Gentzen Sequent Calculus `S(IL)` -/

section GentzenSIL

/-- A two-sided Gentzen sequent $\Gamma \Rightarrow \Delta$ over `IntFormula P`. -/
abbrev SILSeq (P : Type u) : Type u := Multiset (IntFormula P) × Multiset (IntFormula P)

/-- Kripke satisfaction of a Gentzen sequent $\Gamma \Rightarrow \Delta$ at world `w`. -/
def SILSeq.Holds {P : Type u} {W : Type w} [Preorder W] (V : P → UpperSet W) (w : W)
    (s : SILSeq P) : Prop :=
  (∀ A ∈ s.1, IntFormula.Forces V w A) → ∃ B ∈ s.2, IntFormula.Forces V w B

/-- Characterization of `SILSeq.Holds`. -/
lemma SILSeq.holds_iff {P : Type u} {W : Type w} [Preorder W] (V : P → UpperSet W) (w : W)
    (Γ Δ : Multiset (IntFormula P)) :
    SILSeq.Holds V w (Γ, Δ) ↔
      ((∀ A ∈ Γ, IntFormula.Forces V w A) → ∃ B ∈ Δ, IntFormula.Forces V w B) := Iff.rfl

/-- Height-indexed derivability in the multi-succedent Gentzen sequent calculus $\mathsf{S(IL)}$
(Figure `IntNUOVO`, `main_BSL.tex:907-930`). -/
inductive SILDerivH {P : Type u} : ℕ → SILSeq P → Prop where
  /-- Initial sequent $\Gamma, p \Rightarrow p, \Delta$. -/
  | id {n : ℕ} (p : P) (Γ Δ : Multiset (IntFormula P)) :
      SILDerivH n (Γ + {.var p}, Δ + {.var p})
  /-- Falsum left $\Gamma, \bot \Rightarrow \Delta$. -/
  | botL {n : ℕ} (Γ Δ : Multiset (IntFormula P)) :
      SILDerivH n (Γ + {.bot}, Δ)
  /-- Disjunction left. -/
  | orL {n : ℕ} {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)} :
      SILDerivH n (Γ + {A}, Δ) → SILDerivH n (Γ + {B}, Δ) → SILDerivH (n + 1) (Γ + {A.or B}, Δ)
  /-- Disjunction right. -/
  | orR {n : ℕ} {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)} :
      SILDerivH n (Γ, Δ + {A} + {B}) → SILDerivH (n + 1) (Γ, Δ + {A.or B})
  /-- Conjunction left. -/
  | andL {n : ℕ} {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)} :
      SILDerivH n (Γ + {A} + {B}, Δ) → SILDerivH (n + 1) (Γ + {A.and B}, Δ)
  /-- Conjunction right. -/
  | andR {n : ℕ} {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)} :
      SILDerivH n (Γ, Δ + {A}) → SILDerivH n (Γ, Δ + {B}) → SILDerivH (n + 1) (Γ, Δ + {A.and B})
  /-- Implication right (clearing side succedent $\Delta$ in the premise). -/
  | impR {n : ℕ} {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)} :
      SILDerivH n (Γ + {A}, {B}) → SILDerivH (n + 1) (Γ, Δ + {A.imp B})
  /-- Implication left (retaining principal $A \supset B$ in both premises). -/
  | impL {n : ℕ} {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)} :
      SILDerivH n (Γ + {A.imp B} + {B}, Δ) → SILDerivH n (Γ + {A.imp B}, Δ + {A}) →
      SILDerivH (n + 1) (Γ + {A.imp B}, Δ)

/-- Derivability in $\mathsf{S(IL)}$ (existential over derivation height). -/
@[expose] def SILDeriv {P : Type u} (s : SILSeq P) : Prop := ∃ n, SILDerivH n s

/-- Characterization of `SILDeriv`. -/
lemma silDeriv_iff {P : Type u} {s : SILSeq P} : SILDeriv s ↔ ∃ n, SILDerivH n s := Iff.rfl

private lemma forall_mem_add_singleton {α : Type*} {p : α → Prop} {s : Multiset α} {a : α}
    (hs : ∀ x ∈ s, p x) (ha : p a) : ∀ x ∈ s + {a}, p x := fun x hx ↦ by
  rcases Multiset.mem_add.mp hx with hx | hx
  · exact hs x hx
  · exact Multiset.mem_singleton.mp hx ▸ ha

namespace SILDerivH

variable {P : Type u}

private lemma castL {n : ℕ} {Γ₁ Γ₂ Δ : Multiset (IntFormula P)} (h : Γ₁ = Γ₂)
    (d : SILDerivH n (Γ₁, Δ)) : SILDerivH n (Γ₂, Δ) := h ▸ d

private lemma castR {n : ℕ} {Γ Δ₁ Δ₂ : Multiset (IntFormula P)} (h : Δ₁ = Δ₂)
    (d : SILDerivH n (Γ, Δ₁)) : SILDerivH n (Γ, Δ₂) := h ▸ d

/-- Height monotonicity for `SILDerivH`. -/
theorem mono {n m : ℕ} {s : SILSeq P} (hnm : n ≤ m) (d : SILDerivH n s) : SILDerivH m s := by
  induction d generalizing m with
  | id p Γ Δ => exact .id p Γ Δ
  | botL Γ Δ => exact .botL Γ Δ
  | orL _ _ ih₁ ih₂ =>
    cases m with | zero => omega | succ _ => exact .orL (ih₁ (by omega)) (ih₂ (by omega))
  | orR _ ih => cases m with | zero => omega | succ _ => exact .orR (ih (by omega))
  | andL _ ih => cases m with | zero => omega | succ _ => exact .andL (ih (by omega))
  | andR _ _ ih₁ ih₂ =>
    cases m with | zero => omega | succ _ => exact .andR (ih₁ (by omega)) (ih₂ (by omega))
  | impR _ ih => cases m with | zero => omega | succ _ => exact .impR (ih (by omega))
  | impL _ _ ih₁ ih₂ =>
    cases m with | zero => omega | succ _ => exact .impL (ih₁ (by omega)) (ih₂ (by omega))

/-- Soundness of height-indexed $\mathsf{S(IL)}$ wrt intuitionistic Kripke models. -/
theorem sound {W : Type w} [Preorder W] (V : P → UpperSet W) {n : ℕ} {s : SILSeq P}
    (d : SILDerivH n s) : ∀ w : W, SILSeq.Holds V w s := by
  induction d with
  | id p _ _ => intro w hΓ; exact ⟨.var p, by simp, hΓ (.var p) (by simp)⟩
  | botL _ _ => intro w hΓ; exact (IntFormula.forces_bot V w (hΓ .bot (by simp))).elim
  | @orL _ A B Γ _ _ _ ih₁ ih₂ =>
    intro w hΓ
    have hΓ' : ∀ C ∈ Γ, IntFormula.Forces V w C := fun C hC ↦ hΓ C (by simp [hC])
    rcases hΓ (A.or B) (by simp) with hA | hB
    · exact ih₁ w (forall_mem_add_singleton hΓ' hA)
    · exact ih₂ w (forall_mem_add_singleton hΓ' hB)
  | @orR _ A B _ _ _ ih =>
    intro w hΓ
    obtain ⟨C, hC, hFC⟩ := ih w hΓ
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hC
    rcases hC with (hC | rfl) | rfl
    · exact ⟨C, by simp [hC], hFC⟩
    · exact ⟨C.or B, by simp, Or.inl hFC⟩
    · exact ⟨A.or C, by simp, Or.inr hFC⟩
  | @andL _ A B _ _ _ ih =>
    intro w hΓ
    have hAB := hΓ (A.and B) (by simp)
    exact ih w (forall_mem_add_singleton
      (forall_mem_add_singleton (fun C hC ↦ hΓ C (by simp [hC])) hAB.1) hAB.2)
  | @andR _ A B _ _ _ _ ih₁ ih₂ =>
    intro w hΓ
    obtain ⟨C₁, hC₁, hFC₁⟩ := ih₁ w hΓ
    obtain ⟨C₂, hC₂, hFC₂⟩ := ih₂ w hΓ
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hC₁ hC₂
    rcases hC₁ with hC₁ | rfl
    · exact ⟨C₁, by simp [hC₁], hFC₁⟩
    · rcases hC₂ with hC₂ | rfl
      · exact ⟨C₂, by simp [hC₂], hFC₂⟩
      · exact ⟨C₁.and C₂, by simp, ⟨hFC₁, hFC₂⟩⟩
  | @impR _ A B _ _ _ ih =>
    intro w hΓ
    refine ⟨A.imp B, by simp, fun u hwu huA ↦ ?_⟩
    obtain ⟨C, hC, hFC⟩ := ih u (forall_mem_add_singleton (fun D hD ↦ (hΓ D hD).mono hwu) huA)
    exact Multiset.mem_singleton.mp hC ▸ hFC
  | @impL _ A B _ _ _ _ ih₁ ih₂ =>
    intro w hΓ
    have hImp : IntFormula.Forces V w (A.imp B) := hΓ (A.imp B) (by simp)
    obtain ⟨C, hC, hFC⟩ := ih₂ w hΓ
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hC
    rcases hC with hC | rfl
    · exact ⟨C, hC, hFC⟩
    · exact ih₁ w (forall_mem_add_singleton hΓ (hImp le_rfl hFC))

/-- Height-preserving left weakening in $\mathsf{S(IL)}$. -/
theorem wkL {n : ℕ} {Γ Δ : Multiset (IntFormula P)} (d : SILDerivH n (Γ, Δ)) (C : IntFormula P) :
    SILDerivH n (Γ + {C}, Δ) := by
  generalize hs : (Γ, Δ) = s at d
  induction d generalizing Γ Δ with
  | id p Γ₀ Δ₀ => cases hs; exact (id p (Γ₀ + {C}) Δ₀).castL (by ac_rfl)
  | botL Γ₀ Δ₀ => cases hs; exact (botL (Γ₀ + {C}) Δ₀).castL (by ac_rfl)
  | @orL _ A B Γ₀ Δ₀ _ _ ih₁ ih₂ =>
    cases hs; exact (orL (A := A) (B := B) (Γ := Γ₀ + {C}) ((ih₁ rfl).castL (by ac_rfl))
      ((ih₂ rfl).castL (by ac_rfl))).castL (by ac_rfl)
  | orR _ ih => cases hs; exact orR (ih rfl)
  | @andL _ A B Γ₀ Δ₀ _ ih =>
    cases hs; exact (andL (A := A) (B := B) (Γ := Γ₀ + {C})
      ((ih rfl).castL (by ac_rfl))).castL (by ac_rfl)
  | andR _ _ ih₁ ih₂ => cases hs; exact andR (ih₁ rfl) (ih₂ rfl)
  | @impR _ A B Γ₀ Δ₀ _ ih =>
    cases hs; exact impR (A := A) (B := B) (Γ := Γ₀ + {C}) ((ih rfl).castL (by ac_rfl))
  | @impL _ A B Γ₀ Δ₀ _ _ ih₁ ih₂ =>
    cases hs; exact (impL (A := A) (B := B) (Γ := Γ₀ + {C}) ((ih₁ rfl).castL (by ac_rfl))
      ((ih₂ rfl).castL (by ac_rfl))).castL (by ac_rfl)

/-- Height-preserving right weakening in $\mathsf{S(IL)}$. -/
theorem wkR {n : ℕ} {Γ Δ : Multiset (IntFormula P)} (d : SILDerivH n (Γ, Δ)) (C : IntFormula P) :
    SILDerivH n (Γ, Δ + {C}) := by
  generalize hs : (Γ, Δ) = s at d
  induction d generalizing Γ Δ with
  | id p Γ₀ Δ₀ => cases hs; exact (id p Γ₀ (Δ₀ + {C})).castR (by ac_rfl)
  | botL Γ₀ Δ₀ => cases hs; exact botL Γ₀ (Δ₀ + {C})
  | orL _ _ ih₁ ih₂ => cases hs; exact orL (ih₁ rfl) (ih₂ rfl)
  | @orR _ A B Γ₀ Δ₀ _ ih =>
    cases hs; exact (orR (A := A) (B := B) (Δ := Δ₀ + {C})
      ((ih rfl).castR (by ac_rfl))).castR (by ac_rfl)
  | andL _ ih => cases hs; exact andL (ih rfl)
  | @andR _ A B Γ₀ Δ₀ _ _ ih₁ ih₂ =>
    cases hs; exact (andR (A := A) (B := B) (Δ := Δ₀ + {C}) ((ih₁ rfl).castR (by ac_rfl))
      ((ih₂ rfl).castR (by ac_rfl))).castR (by ac_rfl)
  | @impR _ A B Γ₀ Δ₀ d₀ _ =>
    cases hs; exact (impR (A := A) (B := B) (Δ := Δ₀ + {C}) d₀).castR (by ac_rfl)
  | @impL _ A B Γ₀ Δ₀ _ _ ih₁ ih₂ =>
    cases hs; exact impL (A := A) (B := B) (Δ := Δ₀ + {C}) (ih₁ rfl) ((ih₂ rfl).castR (by ac_rfl))

/-- Height-preserving multiset left weakening in $\mathsf{S(IL)}$. -/
theorem wkLMultiset {n : ℕ} {Γ Δ : Multiset (IntFormula P)} (d : SILDerivH n (Γ, Δ))
    (Θ : Multiset (IntFormula P)) : SILDerivH n (Γ + Θ, Δ) := by
  induction Θ using Multiset.induction_on generalizing Γ with
  | empty => exact d.castL (add_zero Γ).symm
  | cons A Θ ih => exact (ih (d.wkL A)).castL (by rw [← Multiset.singleton_add]; ac_rfl)

/-- Height-preserving multiset right weakening in $\mathsf{S(IL)}$. -/
theorem wkRMultiset {n : ℕ} {Γ Δ : Multiset (IntFormula P)} (d : SILDerivH n (Γ, Δ))
    (Θ : Multiset (IntFormula P)) : SILDerivH n (Γ, Δ + Θ) := by
  induction Θ using Multiset.induction_on generalizing Δ with
  | empty => exact d.castR (add_zero Δ).symm
  | cons A Θ ih => exact (ih (d.wkR A)).castR (by rw [← Multiset.singleton_add]; ac_rfl)

/-- Height-preserving invertibility of `orL` in $\mathsf{S(IL)}$. -/
theorem inv_orL {n : ℕ} {Γ Δ : Multiset (IntFormula P)} {A B : IntFormula P}
    (d : SILDerivH n (Γ + {A.or B}, Δ)) :
    SILDerivH n (Γ + {A}, Δ) ∧ SILDerivH n (Γ + {B}, Δ) := by
  generalize hs : (Γ + {A.or B}, Δ) = s at d
  induction d generalizing Γ Δ with
  | id p _ _ =>
    obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΓ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    exact ⟨(id p (t + {A}) _).castL (by ac_rfl), (id p (t + {B}) _).castL (by ac_rfl)⟩
  | botL _ _ =>
    obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΓ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    exact ⟨(botL (t + {A}) _).castL (by ac_rfl), (botL (t + {B}) _).castL (by ac_rfl)⟩
  | @orL k C D _ _ d₁ d₂ ih₁ ih₂ =>
    obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΓ with ⟨hEq, rfl⟩ | ⟨t, rfl, rfl⟩
    · cases hEq; exact ⟨d₁.mono (Nat.le_succ k), d₂.mono (Nat.le_succ k)⟩
    · have p₁ := ih₁ (Γ := t + {C}) (Δ := Δ) (Prod.ext (by ac_rfl) rfl)
      have p₂ := ih₂ (Γ := t + {D}) (Δ := Δ) (Prod.ext (by ac_rfl) rfl)
      exact ⟨(orL (A := C) (B := D) (Γ := t + {A}) (p₁.1.castL (by ac_rfl))
          (p₂.1.castL (by ac_rfl))).castL (by ac_rfl),
        (orL (A := C) (B := D) (Γ := t + {B}) (p₁.2.castL (by ac_rfl))
          (p₂.2.castL (by ac_rfl))).castL (by ac_rfl)⟩
  | orR _ ih => obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs; have p := ih rfl; exact ⟨orR p.1, orR p.2⟩
  | @andL _ C D _ _ _ ih =>
    obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΓ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    have p := ih (Γ := t + {C} + {D}) (Δ := Δ) (Prod.ext (by ac_rfl) rfl)
    exact ⟨(andL (A := C) (B := D) (Γ := t + {A}) (p.1.castL (by ac_rfl))).castL (by ac_rfl),
      (andL (A := C) (B := D) (Γ := t + {B}) (p.2.castL (by ac_rfl))).castL (by ac_rfl)⟩
  | andR _ _ ih₁ ih₂ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs; have p₁ := ih₁ rfl; have p₂ := ih₂ rfl
    exact ⟨andR p₁.1 p₂.1, andR p₁.2 p₂.2⟩
  | @impR _ C D _ _ _ ih =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    have p := ih (Γ := Γ + {C}) (Δ := {D}) (Prod.ext (by ac_rfl) rfl)
    exact ⟨impR (A := C) (B := D) (Γ := Γ + {A}) (p.1.castL (by ac_rfl)),
      impR (A := C) (B := D) (Γ := Γ + {B}) (p.2.castL (by ac_rfl))⟩
  | @impL _ C D _ _ _ _ ih₁ ih₂ =>
    obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΓ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    have p₁ := ih₁ (Γ := t + {C.imp D} + {D}) (Δ := Δ) (Prod.ext (by ac_rfl) rfl)
    have p₂ := ih₂ (Γ := t + {C.imp D}) (Δ := Δ + {C}) (Prod.ext (by ac_rfl) rfl)
    exact ⟨(impL (A := C) (B := D) (Γ := t + {A}) (p₁.1.castL (by ac_rfl))
        (p₂.1.castL (by ac_rfl))).castL (by ac_rfl),
      (impL (A := C) (B := D) (Γ := t + {B}) (p₁.2.castL (by ac_rfl))
        (p₂.2.castL (by ac_rfl))).castL (by ac_rfl)⟩

/-- Height-preserving invertibility of `andL` in $\mathsf{S(IL)}$. -/
theorem inv_andL {n : ℕ} {Γ Δ : Multiset (IntFormula P)} {A B : IntFormula P}
    (d : SILDerivH n (Γ + {A.and B}, Δ)) : SILDerivH n (Γ + {A} + {B}, Δ) := by
  generalize hs : (Γ + {A.and B}, Δ) = s at d
  induction d generalizing Γ Δ with
  | id p _ _ =>
    obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΓ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    exact (id p (t + {A} + {B}) _).castL (by ac_rfl)
  | botL _ _ =>
    obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΓ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    exact (botL (t + {A} + {B}) _).castL (by ac_rfl)
  | @orL _ C D _ _ _ _ ih₁ ih₂ =>
    obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΓ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    have p₁ := ih₁ (Γ := t + {C}) (Δ := Δ) (Prod.ext (by ac_rfl) rfl)
    have p₂ := ih₂ (Γ := t + {D}) (Δ := Δ) (Prod.ext (by ac_rfl) rfl)
    exact (orL (A := C) (B := D) (Γ := t + {A} + {B}) (p₁.castL (by ac_rfl))
      (p₂.castL (by ac_rfl))).castL (by ac_rfl)
  | orR _ ih => obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs; exact orR (ih rfl)
  | @andL k C D _ _ d₀ ih =>
    obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΓ with ⟨hEq, rfl⟩ | ⟨t, rfl, rfl⟩
    · cases hEq; exact d₀.mono (Nat.le_succ k)
    · have p := ih (Γ := t + {C} + {D}) (Δ := Δ) (Prod.ext (by ac_rfl) rfl)
      exact (andL (A := C) (B := D) (Γ := t + {A} + {B}) (p.castL (by ac_rfl))).castL (by ac_rfl)
  | andR _ _ ih₁ ih₂ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs; exact andR (ih₁ rfl) (ih₂ rfl)
  | @impR _ C D _ _ _ ih =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    exact impR (A := C) (B := D) (Γ := Γ + {A} + {B})
      ((ih (Γ := Γ + {C}) (Δ := {D}) (Prod.ext (by ac_rfl) rfl)).castL (by ac_rfl))
  | @impL _ C D _ _ _ _ ih₁ ih₂ =>
    obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΓ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    have p₁ := ih₁ (Γ := t + {C.imp D} + {D}) (Δ := Δ) (Prod.ext (by ac_rfl) rfl)
    have p₂ := ih₂ (Γ := t + {C.imp D}) (Δ := Δ + {C}) (Prod.ext (by ac_rfl) rfl)
    exact (impL (A := C) (B := D) (Γ := t + {A} + {B}) (p₁.castL (by ac_rfl))
      (p₂.castL (by ac_rfl))).castL (by ac_rfl)

/-- Height-preserving invertibility of `orR` in $\mathsf{S(IL)}$. -/
theorem inv_orR {n : ℕ} {Γ Δ : Multiset (IntFormula P)} {A B : IntFormula P}
    (d : SILDerivH n (Γ, Δ + {A.or B})) : SILDerivH n (Γ, Δ + {A} + {B}) := by
  generalize hs : (Γ, Δ + {A.or B}) = s at d
  induction d generalizing Γ Δ with
  | id p _ _ =>
    obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΔ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    exact (id p _ (t + {A} + {B})).castR (by ac_rfl)
  | botL _ _ => obtain ⟨rfl, _⟩ := Prod.mk.inj hs; exact botL _ (Δ + {A} + {B})
  | orL _ _ ih₁ ih₂ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs; exact orL (ih₁ rfl) (ih₂ rfl)
  | @orR k C D _ _ d₀ ih =>
    obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΔ with ⟨hEq, rfl⟩ | ⟨t, rfl, rfl⟩
    · cases hEq; exact d₀.mono (Nat.le_succ k)
    · have p := ih (Γ := Γ) (Δ := t + {C} + {D}) (Prod.ext rfl (by ac_rfl))
      exact (orR (A := C) (B := D) (Δ := t + {A} + {B}) (p.castR (by ac_rfl))).castR (by ac_rfl)
  | andL _ ih => obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs; exact andL (ih rfl)
  | @andR _ C D _ _ _ _ ih₁ ih₂ =>
    obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΔ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    have p₁ := ih₁ (Γ := Γ) (Δ := t + {C}) (Prod.ext rfl (by ac_rfl))
    have p₂ := ih₂ (Γ := Γ) (Δ := t + {D}) (Prod.ext rfl (by ac_rfl))
    exact (andR (A := C) (B := D) (Δ := t + {A} + {B}) (p₁.castR (by ac_rfl))
      (p₂.castR (by ac_rfl))).castR (by ac_rfl)
  | @impR _ C D _ _ d₀ _ =>
    obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΔ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    exact (impR (A := C) (B := D) (Δ := t + {A} + {B}) d₀).castR (by ac_rfl)
  | @impL _ C D Γ₀ _ _ _ ih₁ ih₂ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    exact impL (A := C) (B := D) (Δ := Δ + {A} + {B}) (ih₁ rfl)
      ((ih₂ (Γ := Γ₀ + {C.imp D}) (Δ := Δ + {C}) (Prod.ext rfl (by ac_rfl))).castR (by ac_rfl))

/-- Height-preserving invertibility of `andR` in $\mathsf{S(IL)}$. -/
theorem inv_andR {n : ℕ} {Γ Δ : Multiset (IntFormula P)} {A B : IntFormula P}
    (d : SILDerivH n (Γ, Δ + {A.and B})) :
    SILDerivH n (Γ, Δ + {A}) ∧ SILDerivH n (Γ, Δ + {B}) := by
  generalize hs : (Γ, Δ + {A.and B}) = s at d
  induction d generalizing Γ Δ with
  | id p _ _ =>
    obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΔ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    exact ⟨(id p _ (t + {A})).castR (by ac_rfl), (id p _ (t + {B})).castR (by ac_rfl)⟩
  | botL _ _ => obtain ⟨rfl, _⟩ := Prod.mk.inj hs; exact ⟨botL _ _, botL _ _⟩
  | orL _ _ ih₁ ih₂ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs; have p₁ := ih₁ rfl; have p₂ := ih₂ rfl
    exact ⟨orL p₁.1 p₂.1, orL p₁.2 p₂.2⟩
  | @orR _ C D _ _ _ ih =>
    obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΔ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    have p := ih (Γ := Γ) (Δ := t + {C} + {D}) (Prod.ext rfl (by ac_rfl))
    exact ⟨(orR (A := C) (B := D) (Δ := t + {A}) (p.1.castR (by ac_rfl))).castR (by ac_rfl),
      (orR (A := C) (B := D) (Δ := t + {B}) (p.2.castR (by ac_rfl))).castR (by ac_rfl)⟩
  | andL _ ih =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs; have p := ih rfl; exact ⟨andL p.1, andL p.2⟩
  | @andR k C D _ _ d₁ d₂ ih₁ ih₂ =>
    obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΔ with ⟨hEq, rfl⟩ | ⟨t, rfl, rfl⟩
    · cases hEq; exact ⟨d₁.mono (Nat.le_succ k), d₂.mono (Nat.le_succ k)⟩
    · have p₁ := ih₁ (Γ := Γ) (Δ := t + {C}) (Prod.ext rfl (by ac_rfl))
      have p₂ := ih₂ (Γ := Γ) (Δ := t + {D}) (Prod.ext rfl (by ac_rfl))
      exact ⟨(andR (A := C) (B := D) (Δ := t + {A}) (p₁.1.castR (by ac_rfl))
          (p₂.1.castR (by ac_rfl))).castR (by ac_rfl),
        (andR (A := C) (B := D) (Δ := t + {B}) (p₁.2.castR (by ac_rfl))
          (p₂.2.castR (by ac_rfl))).castR (by ac_rfl)⟩
  | @impR _ C D _ _ d₀ _ =>
    obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs
    rcases multiset_add_singleton_eq hΔ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
    exact ⟨(impR (A := C) (B := D) (Δ := t + {A}) d₀).castR (by ac_rfl),
      (impR (A := C) (B := D) (Δ := t + {B}) d₀).castR (by ac_rfl)⟩
  | @impL _ C D Γ₀ _ _ _ ih₁ ih₂ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    have p₁ := ih₁ rfl
    have p₂ := ih₂ (Γ := Γ₀ + {C.imp D}) (Δ := Δ + {C}) (Prod.ext rfl (by ac_rfl))
    exact ⟨impL (A := C) (B := D) (Δ := Δ + {A}) p₁.1 (p₂.1.castR (by ac_rfl)),
      impL (A := C) (B := D) (Δ := Δ + {B}) p₁.2 (p₂.2.castR (by ac_rfl))⟩

/-- Height-preserving left contraction in $\mathsf{S(IL)}$. -/
theorem ctrL {n : ℕ} {Γ Δ : Multiset (IntFormula P)} {C : IntFormula P}
    (d : SILDerivH n (Γ + {C} + {C}, Δ)) : SILDerivH n (Γ + {C}, Δ) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ C with
  | ind n ih =>
    generalize hs : (Γ + {C} + {C}, Δ) = s at d
    cases d with
    | id p _ _ =>
      obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
      rcases multiset_add_dup_eq hΓ with ⟨rfl, _⟩ | ⟨t, rfl, rfl⟩
      · exact id p Γ _
      · exact (id p (t + {C}) _).castL (by ac_rfl)
    | botL _ _ =>
      obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
      rcases multiset_add_dup_eq hΓ with ⟨rfl, _⟩ | ⟨t, rfl, rfl⟩
      · exact botL Γ _
      · exact (botL (t + {C}) _).castL (by ac_rfl)
    | @orL k A B _ _ d₁ d₂ =>
      obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
      rcases multiset_add_dup_eq hΓ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · exact orL (ih k (Nat.lt_succ_self k) (inv_orL (Γ := Γ + {A}) (d₁.castL (by ac_rfl))).1)
          (ih k (Nat.lt_succ_self k) (inv_orL (Γ := Γ + {B}) (d₂.castL (by ac_rfl))).2)
      · exact (orL (A := A) (B := B) (Γ := t + {C})
          ((ih k (Nat.lt_succ_self k) (Γ := t + {A}) (C := C) (d₁.castL (by ac_rfl))).castL
            (by ac_rfl))
          ((ih k (Nat.lt_succ_self k) (Γ := t + {B}) (C := C) (d₂.castL (by ac_rfl))).castL
            (by ac_rfl))).castL (by ac_rfl)
    | @orR k _ _ _ _ d₀ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs; exact orR (ih k (Nat.lt_succ_self k) d₀)
    | @andL k A B _ _ d₀ =>
      obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
      rcases multiset_add_dup_eq hΓ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · have p := inv_andL (Γ := Γ + {A} + {B}) (d₀.castL (by ac_rfl))
        have c₁ := ih k (Nat.lt_succ_self k) (Γ := Γ + {B} + {B}) (C := A) (p.castL (by ac_rfl))
        exact andL (ih k (Nat.lt_succ_self k) (Γ := Γ + {A}) (C := B) (c₁.castL (by ac_rfl)))
      · exact (andL (A := A) (B := B) (Γ := t + {C})
          ((ih k (Nat.lt_succ_self k) (Γ := t + {A} + {B}) (C := C) (d₀.castL (by ac_rfl))).castL
            (by ac_rfl))).castL (by ac_rfl)
    | @andR k _ _ _ _ d₁ d₂ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      exact andR (ih k (Nat.lt_succ_self k) d₁) (ih k (Nat.lt_succ_self k) d₂)
    | @impR k A B _ _ d₀ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      exact impR (A := A) (B := B) (Γ := Γ + {C})
        ((ih k (Nat.lt_succ_self k) (Γ := Γ + {A}) (C := C) (d₀.castL (by ac_rfl))).castL
          (by ac_rfl))
    | @impL k A B _ _ d₁ d₂ =>
      obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hs
      rcases multiset_add_dup_eq hΓ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · exact impL (A := A) (B := B) (Γ := Γ)
          ((ih k (Nat.lt_succ_self k) (Γ := Γ + {B}) (C := A.imp B) (d₁.castL (by ac_rfl))).castL
            (by ac_rfl))
          (ih k (Nat.lt_succ_self k) d₂)
      · exact (impL (A := A) (B := B) (Γ := t + {C})
          ((ih k (Nat.lt_succ_self k) (Γ := t + {A.imp B} + {B}) (C := C)
            (d₁.castL (by ac_rfl))).castL (by ac_rfl))
          ((ih k (Nat.lt_succ_self k) (Γ := t + {A.imp B}) (C := C)
            (d₂.castL (by ac_rfl))).castL (by ac_rfl))).castL (by ac_rfl)

/-- Height-preserving right contraction in $\mathsf{S(IL)}$. -/
theorem ctrR {n : ℕ} {Γ Δ : Multiset (IntFormula P)} {C : IntFormula P}
    (d : SILDerivH n (Γ, Δ + {C} + {C})) : SILDerivH n (Γ, Δ + {C}) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ C with
  | ind n ih =>
    generalize hs : (Γ, Δ + {C} + {C}) = s at d
    cases d with
    | id p _ _ =>
      obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs
      rcases multiset_add_dup_eq hΔ with ⟨rfl, _⟩ | ⟨t, rfl, rfl⟩
      · exact id p _ Δ
      · exact (id p _ (t + {C})).castR (by ac_rfl)
    | botL _ _ => obtain ⟨rfl, _⟩ := Prod.mk.inj hs; exact botL _ (Δ + {C})
    | @orL k _ _ _ _ d₁ d₂ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      exact orL (ih k (Nat.lt_succ_self k) d₁) (ih k (Nat.lt_succ_self k) d₂)
    | @orR k A B _ _ d₀ =>
      obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs
      rcases multiset_add_dup_eq hΔ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · have p := inv_orR (Δ := Δ + {A} + {B}) (d₀.castR (by ac_rfl))
        have c₁ := ih k (Nat.lt_succ_self k) (Δ := Δ + {B} + {B}) (C := A) (p.castR (by ac_rfl))
        exact orR (ih k (Nat.lt_succ_self k) (Δ := Δ + {A}) (C := B) (c₁.castR (by ac_rfl)))
      · exact (orR (A := A) (B := B) (Δ := t + {C})
          ((ih k (Nat.lt_succ_self k) (Δ := t + {A} + {B}) (C := C) (d₀.castR (by ac_rfl))).castR
            (by ac_rfl))).castR (by ac_rfl)
    | @andL k _ _ _ _ d₀ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs; exact andL (ih k (Nat.lt_succ_self k) d₀)
    | @andR k A B _ _ d₁ d₂ =>
      obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs
      rcases multiset_add_dup_eq hΔ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · exact andR (ih k (Nat.lt_succ_self k) (inv_andR (Δ := Δ + {A}) (d₁.castR (by ac_rfl))).1)
          (ih k (Nat.lt_succ_self k) (inv_andR (Δ := Δ + {B}) (d₂.castR (by ac_rfl))).2)
      · exact (andR (A := A) (B := B) (Δ := t + {C})
          ((ih k (Nat.lt_succ_self k) (Δ := t + {A}) (C := C) (d₁.castR (by ac_rfl))).castR
            (by ac_rfl))
          ((ih k (Nat.lt_succ_self k) (Δ := t + {B}) (C := C) (d₂.castR (by ac_rfl))).castR
            (by ac_rfl))).castR (by ac_rfl)
    | @impR _ A B _ _ d₀ =>
      obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs
      rcases multiset_add_dup_eq hΔ with ⟨rfl, _⟩ | ⟨t, rfl, rfl⟩
      · exact impR (Δ := Δ) d₀
      · exact (impR (A := A) (B := B) (Δ := t + {C}) d₀).castR (by ac_rfl)
    | @impL k A B _ _ d₁ d₂ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      exact impL (A := A) (B := B) (Δ := Δ + {C}) (ih k (Nat.lt_succ_self k) d₁)
        ((ih k (Nat.lt_succ_self k) (Δ := Δ + {A}) (C := C) (d₂.castR (by ac_rfl))).castR
          (by ac_rfl))

private theorem cut_aux :
    ∀ (sz h : ℕ) {Γ Δ : Multiset (IntFormula P)} (A : IntFormula P) {n₁ n₂ : ℕ},
      SILDerivH n₁ (Γ, Δ + {A}) → SILDerivH n₂ (Γ + {A}, Δ) →
      intFormulaSize A ≤ sz → n₁ + n₂ ≤ h → SILDeriv (Γ, Δ)
  | 0, _, _, _, A, _, _, _, _, hsz, _ => absurd hsz (by have := intFormulaSize_pos A; omega)
  | sz + 1, h, Γ, Δ, A, n₁, n₂, d₁, d₂, hsz, hh => by
    generalize hs₁ : (Γ, Δ + {A}) = s₁ at d₁
    cases d₁ with
    | id p Γ₀ _ =>
      obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs₁
      rcases multiset_add_singleton_eq hΔ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · exact ⟨n₂, d₂.ctrL⟩
      · exact ⟨0, id p Γ₀ t⟩
    | botL Γ₀ _ => obtain ⟨rfl, _⟩ := Prod.mk.inj hs₁; exact ⟨0, botL Γ₀ Δ⟩
    | @orL k₁ B C Γ₀ _ d₁a d₁b =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs₁
      cases h with | zero => omega | succ h' =>
      have p₂ := inv_orL (Γ := Γ₀ + {A}) (A := B) (B := C) (d₂.castL (by ac_rfl))
      obtain ⟨m₁, e₁⟩ := cut_aux (sz + 1) h' A d₁a (p₂.1.castL (by ac_rfl)) hsz (by omega)
      obtain ⟨m₂, e₂⟩ := cut_aux (sz + 1) h' A d₁b (p₂.2.castL (by ac_rfl)) hsz (by omega)
      exact ⟨max m₁ m₂ + 1, orL (e₁.mono (le_max_left _ _)) (e₂.mono (le_max_right _ _))⟩
    | @orR k₁ B C _ _ d₁₀ =>
      obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs₁
      rcases multiset_add_singleton_eq hΔ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · have p₂ := inv_orL d₂
        have hB : intFormulaSize B ≤ sz := by simp at hsz; omega
        have hC : intFormulaSize C ≤ sz := by simp at hsz; omega
        obtain ⟨m₁, e₁⟩ := cut_aux sz (k₁ + n₂) B (d₁₀.castR (by ac_rfl)) (p₂.1.wkR C) hB le_rfl
        exact cut_aux sz (m₁ + n₂) C e₁ p₂.2 hC le_rfl
      · cases h with | zero => omega | succ h' =>
        obtain ⟨m, e⟩ := cut_aux (sz + 1) h' A (d₁₀.castR (by ac_rfl)) d₂.inv_orR hsz (by omega)
        exact ⟨m + 1, orR e⟩
    | @andL k₁ B C Γ₀ _ d₁₀ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs₁
      cases h with | zero => omega | succ h' =>
      have p₂ := inv_andL (Γ := Γ₀ + {A}) (A := B) (B := C) (d₂.castL (by ac_rfl))
      obtain ⟨m, e⟩ := cut_aux (sz + 1) h' A d₁₀ (p₂.castL (by ac_rfl)) hsz (by omega)
      exact ⟨m + 1, andL e⟩
    | @andR k₁ B C _ _ d₁a d₁b =>
      obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs₁
      rcases multiset_add_singleton_eq hΔ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · have p₂ := inv_andL d₂
        have hB : intFormulaSize B ≤ sz := by simp at hsz; omega
        have hC : intFormulaSize C ≤ sz := by simp at hsz; omega
        obtain ⟨m₁, e₁⟩ := cut_aux sz (k₁ + n₂) C (d₁b.wkL B) p₂ hC le_rfl
        exact cut_aux sz (k₁ + m₁) B d₁a e₁ hB le_rfl
      · cases h with | zero => omega | succ h' =>
        have p₂ := d₂.inv_andR
        obtain ⟨m₁, e₁⟩ := cut_aux (sz + 1) h' A (d₁a.castR (by ac_rfl)) p₂.1 hsz (by omega)
        obtain ⟨m₂, e₂⟩ := cut_aux (sz + 1) h' A (d₁b.castR (by ac_rfl)) p₂.2 hsz (by omega)
        exact ⟨max m₁ m₂ + 1, andR (e₁.mono (le_max_left _ _)) (e₂.mono (le_max_right _ _))⟩
    | @impL k₁ B C Γ₀ _ d₁a d₁b =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs₁
      cases h with | zero => omega | succ h' =>
      obtain ⟨m₁, e₁⟩ := cut_aux (sz + 1) h' A d₁a ((d₂.wkL C).castL (by ac_rfl)) hsz (by omega)
      obtain ⟨m₂, e₂⟩ := cut_aux (sz + 1) h' A (d₁b.castR (by ac_rfl)) (d₂.wkR B) hsz (by omega)
      exact ⟨max m₁ m₂ + 1, impL (e₁.mono (le_max_left _ _)) (e₂.mono (le_max_right _ _))⟩
    | @impR k₁ B C _ _ d₁₀ =>
      obtain ⟨rfl, hΔ⟩ := Prod.mk.inj hs₁
      rcases multiset_add_singleton_eq hΔ with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · generalize hs₂ : (Γ + {B.imp C}, Δ) = s₂ at d₂
        cases d₂ with
        | id p _ Δ₀ =>
          obtain ⟨hΓ₂, rfl⟩ := Prod.mk.inj hs₂
          rcases multiset_add_singleton_eq hΓ₂ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
          exact ⟨0, id p t Δ₀⟩
        | botL _ _ =>
          obtain ⟨hΓ₂, rfl⟩ := Prod.mk.inj hs₂
          rcases multiset_add_singleton_eq hΓ₂ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
          exact ⟨0, botL t Δ⟩
        | @orL k₂ D E _ _ d₂a d₂b =>
          obtain ⟨hΓ₂, rfl⟩ := Prod.mk.inj hs₂
          rcases multiset_add_singleton_eq hΓ₂ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
          cases h with | zero => omega | succ h' =>
          have p₁ := inv_orL (Γ := t + {B}) (A := D) (B := E) (d₁₀.castL (by ac_rfl))
          obtain ⟨m₁, e₁⟩ := cut_aux (sz + 1) h' (B.imp C)
            (impR (Γ := t + {D}) (Δ := Δ) (p₁.1.castL (by ac_rfl))) (d₂a.castL (by ac_rfl))
            hsz (by omega)
          obtain ⟨m₂, e₂⟩ := cut_aux (sz + 1) h' (B.imp C)
            (impR (Γ := t + {E}) (Δ := Δ) (p₁.2.castL (by ac_rfl))) (d₂b.castL (by ac_rfl))
            hsz (by omega)
          exact ⟨max m₁ m₂ + 1, orL (e₁.mono (le_max_left _ _)) (e₂.mono (le_max_right _ _))⟩
        | @orR k₂ D E _ Δ₁ d₂₀ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs₂
          cases h with | zero => omega | succ h' =>
          obtain ⟨m, e⟩ := cut_aux (sz + 1) h' (B.imp C)
            (impR (Δ := Δ₁ + {D} + {E}) d₁₀) d₂₀ hsz (by omega)
          exact ⟨m + 1, orR e⟩
        | @andL k₂ D E _ _ d₂₀ =>
          obtain ⟨hΓ₂, rfl⟩ := Prod.mk.inj hs₂
          rcases multiset_add_singleton_eq hΓ₂ with ⟨⟨⟩, _⟩ | ⟨t, rfl, rfl⟩
          cases h with | zero => omega | succ h' =>
          have p₁ := inv_andL (Γ := t + {B}) (A := D) (B := E) (d₁₀.castL (by ac_rfl))
          obtain ⟨m, e⟩ := cut_aux (sz + 1) h' (B.imp C)
            (impR (Γ := t + {D} + {E}) (Δ := Δ) (p₁.castL (by ac_rfl))) (d₂₀.castL (by ac_rfl))
            hsz (by omega)
          exact ⟨m + 1, andL e⟩
        | @andR k₂ D E _ Δ₁ d₂a d₂b =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs₂
          cases h with | zero => omega | succ h' =>
          obtain ⟨m₁, e₁⟩ := cut_aux (sz + 1) h' (B.imp C)
            (impR (Δ := Δ₁ + {D}) d₁₀) d₂a hsz (by omega)
          obtain ⟨m₂, e₂⟩ := cut_aux (sz + 1) h' (B.imp C)
            (impR (Δ := Δ₁ + {E}) d₁₀) d₂b hsz (by omega)
          exact ⟨max m₁ m₂ + 1, andR (e₁.mono (le_max_left _ _)) (e₂.mono (le_max_right _ _))⟩
        | @impR k₂ D E _ _ d₂₀ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs₂
          cases h with | zero => omega | succ h' =>
          obtain ⟨m, e⟩ := cut_aux (sz + 1) h' (B.imp C)
            (((impR (Δ := {E}) d₁₀).wkL D).castL (by ac_rfl)) (d₂₀.castL (by ac_rfl)) hsz (by omega)
          exact ⟨m + 1, impR e⟩
        | @impL k₂ D E _ _ d₂a d₂b =>
          obtain ⟨hΓ₂, rfl⟩ := Prod.mk.inj hs₂
          cases h with | zero => omega | succ h' =>
          rcases multiset_add_singleton_eq hΓ₂ with ⟨hEq, rfl⟩ | ⟨t, rfl, rfl⟩
          · cases hEq
            have hB : intFormulaSize B ≤ sz := by simp at hsz; omega
            have hC : intFormulaSize C ≤ sz := by simp at hsz; omega
            obtain ⟨m₁, e₁⟩ := cut_aux (sz + 1) h' (B.imp C)
              ((impR (Δ := Δ) d₁₀).wkL C) (d₂a.castL (by ac_rfl)) hsz (by omega)
            obtain ⟨m₂, e₂⟩ := cut_aux (sz + 1) h' (B.imp C)
              (impR (Δ := Δ + {B}) d₁₀) d₂b hsz (by omega)
            have d₁w := (d₁₀.wkRMultiset Δ).castR (add_comm _ _)
            obtain ⟨m₃, e₃⟩ := cut_aux sz (m₂ + k₁) B ((e₂.wkR C).castR (by ac_rfl)) d₁w hB le_rfl
            exact cut_aux sz (m₃ + m₁) C e₃ e₁ hC le_rfl
          · obtain ⟨m₁, e₁⟩ := cut_aux (sz + 1) h' (B.imp C)
              (((impR (Δ := Δ) d₁₀).wkL E).castL (by ac_rfl)) (d₂a.castL (by ac_rfl)) hsz (by omega)
            obtain ⟨m₂, e₂⟩ := cut_aux (sz + 1) h' (B.imp C)
              (impR (Δ := Δ + {D}) d₁₀) (d₂b.castL (by ac_rfl)) hsz (by omega)
            exact ⟨max m₁ m₂ + 1, impL ((e₁.castL (by ac_rfl)).mono (le_max_left _ _))
              (e₂.mono (le_max_right _ _))⟩
      · exact ⟨k₁ + 1, impR (Δ := t) d₁₀⟩

end SILDerivH

namespace SILDeriv

variable {P : Type u}

/-- Axiom `id` in $\mathsf{S(IL)}$. -/
lemma id (p : P) (Γ Δ : Multiset (IntFormula P)) : SILDeriv (Γ + {.var p}, Δ + {.var p}) :=
  ⟨0, .id p Γ Δ⟩
/-- Axiom `botL` in $\mathsf{S(IL)}$. -/
lemma botL (Γ Δ : Multiset (IntFormula P)) : SILDeriv (Γ + {.bot}, Δ) := ⟨0, .botL Γ Δ⟩
/-- Rule `orL` in $\mathsf{S(IL)}$. -/
lemma orL {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)}
    (d₁ : SILDeriv (Γ + {A}, Δ)) (d₂ : SILDeriv (Γ + {B}, Δ)) : SILDeriv (Γ + {A.or B}, Δ) := by
  obtain ⟨n₁, h₁⟩ := d₁; obtain ⟨n₂, h₂⟩ := d₂
  exact ⟨max n₁ n₂ + 1, .orL (h₁.mono (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩
/-- Rule `orR` in $\mathsf{S(IL)}$. -/
lemma orR {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)}
    (d : SILDeriv (Γ, Δ + {A} + {B})) : SILDeriv (Γ, Δ + {A.or B}) :=
  let ⟨n, h⟩ := d; ⟨n + 1, .orR h⟩
/-- Rule `andL` in $\mathsf{S(IL)}$. -/
lemma andL {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)}
    (d : SILDeriv (Γ + {A} + {B}, Δ)) : SILDeriv (Γ + {A.and B}, Δ) :=
  let ⟨n, h⟩ := d; ⟨n + 1, .andL h⟩
/-- Rule `andR` in $\mathsf{S(IL)}$. -/
lemma andR {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)}
    (d₁ : SILDeriv (Γ, Δ + {A})) (d₂ : SILDeriv (Γ, Δ + {B})) : SILDeriv (Γ, Δ + {A.and B}) := by
  obtain ⟨n₁, h₁⟩ := d₁; obtain ⟨n₂, h₂⟩ := d₂
  exact ⟨max n₁ n₂ + 1, .andR (h₁.mono (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩
/-- Rule `impR` in $\mathsf{S(IL)}$. -/
lemma impR {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)}
    (d : SILDeriv (Γ + {A}, {B})) : SILDeriv (Γ, Δ + {A.imp B}) :=
  let ⟨n, h⟩ := d; ⟨n + 1, .impR h⟩
/-- Rule `impL` in $\mathsf{S(IL)}$. -/
lemma impL {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)}
    (d₁ : SILDeriv (Γ + {A.imp B} + {B}, Δ)) (d₂ : SILDeriv (Γ + {A.imp B}, Δ + {A})) :
    SILDeriv (Γ + {A.imp B}, Δ) := by
  obtain ⟨n₁, h₁⟩ := d₁; obtain ⟨n₂, h₂⟩ := d₂
  exact ⟨max n₁ n₂ + 1, .impL (h₁.mono (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

/-- Soundness of $\mathsf{S(IL)}$ with respect to intuitionistic Kripke models. -/
theorem sound {W : Type w} [Preorder W] (V : P → UpperSet W) {s : SILSeq P}
    (d : SILDeriv s) : ∀ w : W, SILSeq.Holds V w s := by obtain ⟨_, h⟩ := d; exact h.sound V
/-- Every formula derivable in $\mathsf{S(IL)}$ is intuitionistically valid. -/
theorem sound_formula {A : IntFormula P} (d : SILDeriv (0, {A})) : IsIntValid A := by
  intro W _ _ V w; obtain ⟨B, hB, hFB⟩ := d.sound V w (by simp)
  exact Multiset.mem_singleton.mp hB ▸ hFB
/-- Left weakening in $\mathsf{S(IL)}$. -/
theorem wkL {Γ Δ : Multiset (IntFormula P)} (d : SILDeriv (Γ, Δ)) (C : IntFormula P) :
    SILDeriv (Γ + {C}, Δ) := d.imp fun _ h ↦ h.wkL C
/-- Right weakening in $\mathsf{S(IL)}$. -/
theorem wkR {Γ Δ : Multiset (IntFormula P)} (d : SILDeriv (Γ, Δ)) (C : IntFormula P) :
    SILDeriv (Γ, Δ + {C}) := d.imp fun _ h ↦ h.wkR C
/-- Multiset left weakening in $\mathsf{S(IL)}$. -/
theorem wkLMultiset {Γ Δ : Multiset (IntFormula P)} (d : SILDeriv (Γ, Δ))
    (Θ : Multiset (IntFormula P)) : SILDeriv (Γ + Θ, Δ) := d.imp fun _ h ↦ h.wkLMultiset Θ
/-- Multiset right weakening in $\mathsf{S(IL)}$. -/
theorem wkRMultiset {Γ Δ : Multiset (IntFormula P)} (d : SILDeriv (Γ, Δ))
    (Θ : Multiset (IntFormula P)) : SILDeriv (Γ, Δ + Θ) := d.imp fun _ h ↦ h.wkRMultiset Θ
/-- Left contraction in $\mathsf{S(IL)}$. -/
theorem ctrL {Γ Δ : Multiset (IntFormula P)} {C : IntFormula P}
    (d : SILDeriv (Γ + {C} + {C}, Δ)) : SILDeriv (Γ + {C}, Δ) := d.imp fun _ h ↦ h.ctrL
/-- Right contraction in $\mathsf{S(IL)}$. -/
theorem ctrR {Γ Δ : Multiset (IntFormula P)} {C : IntFormula P}
    (d : SILDeriv (Γ, Δ + {C} + {C})) : SILDeriv (Γ, Δ + {C}) := d.imp fun _ h ↦ h.ctrR

/-- Generalized identity $\Gamma, A \Rightarrow A, \Delta$ is derivable in $\mathsf{S(IL)}$. -/
theorem genId (A : IntFormula P) (Γ Δ : Multiset (IntFormula P)) :
    SILDeriv (Γ + {A}, Δ + {A}) := by
  induction A generalizing Γ Δ with
  | var p => exact id p Γ Δ
  | bot => exact botL Γ (Δ + {.bot})
  | and A B ihA ihB =>
    have hA : SILDeriv (Γ + {A} + {B}, Δ + {A}) := by rw [add_right_comm]; exact ihA (Γ + {B}) Δ
    exact andL (andR hA (ihB (Γ + {A}) Δ))
  | or A B ihA ihB =>
    have hA : SILDeriv (Γ + {A}, Δ + {A} + {B}) := by rw [add_right_comm]; exact ihA Γ (Δ + {B})
    exact orR (orL hA (ihB Γ (Δ + {A})))
  | imp A B ihA ihB =>
    refine impR ?_
    have hB : SILDeriv (Γ + {A} + {A.imp B} + {B}, {B}) := by
      simpa using ihB (Γ + {A} + {A.imp B}) 0
    have hA : SILDeriv (Γ + {A} + {A.imp B}, {B} + {A}) := by
      rw [add_right_comm]; exact ihA (Γ + {A.imp B}) {B}
    have h : SILDeriv (Γ + {A} + {A.imp B}, {B}) := impL hB hA
    rw [add_right_comm]; exact h

/-- Cut-admissibility for $\mathsf{S(IL)}$ (`main_BSL.tex:931-942`): from
$\Gamma \Rightarrow \Delta, A$ and $\Gamma, A \Rightarrow \Delta$, derive
$\Gamma \Rightarrow \Delta$. -/
theorem cut {Γ Δ : Multiset (IntFormula P)} (A : IntFormula P)
    (d₁ : SILDeriv (Γ, Δ + {A})) (d₂ : SILDeriv (Γ + {A}, Δ)) : SILDeriv (Γ, Δ) := by
  obtain ⟨n₁, h₁⟩ := d₁; obtain ⟨n₂, h₂⟩ := d₂
  exact SILDerivH.cut_aux (intFormulaSize A) (n₁ + n₂) A h₁ h₂ le_rfl le_rfl

end SILDeriv
end GentzenSIL

/-! ### Section 2.5: Unordered Nested Sequents and `N(IL)` -/

section NestedNIL

/-- Ordered raw intuitionistic nested-sequent trees prior to quotienting by child permutation. -/
inductive IntRawNestedSeq (P : Type u) : Type u where
  /-- A node with antecedent `ant`, succedent `suc`, and ordered list of children. -/
  | mk (ant suc : Multiset (IntFormula P)) (children : List (IntRawNestedSeq P))

mutual
  /-- Structural equivalence of raw nested trees modulo recursive child permutation. -/
  inductive IntRawNestedSeq.Equiv {P : Type u} :
      IntRawNestedSeq P → IntRawNestedSeq P → Prop where
    /-- Equal local sequents and permutation-equivalent child lists yield equivalent trees. -/
    | mk {Γ Δ : Multiset (IntFormula P)} {l₁ l₂ : List (IntRawNestedSeq P)} :
        IntRawNestedSeq.ListPermEquiv l₁ l₂ → IntRawNestedSeq.Equiv (.mk Γ Δ l₁) (.mk Γ Δ l₂)
  /-- Permutation equivalence on child lists lifted from `IntRawNestedSeq.Equiv`. -/
  inductive IntRawNestedSeq.ListPermEquiv {P : Type u} :
      List (IntRawNestedSeq P) → List (IntRawNestedSeq P) → Prop where
    /-- Empty lists are equivalent. -/
    | nil : IntRawNestedSeq.ListPermEquiv [] []
    /-- Cons preserves equivalence. -/
    | cons {x y : IntRawNestedSeq P} {xs ys : List (IntRawNestedSeq P)} :
        IntRawNestedSeq.Equiv x y → IntRawNestedSeq.ListPermEquiv xs ys →
        IntRawNestedSeq.ListPermEquiv (x :: xs) (y :: ys)
    /-- Adjacent transposition preserves equivalence. -/
    | swap (x y : IntRawNestedSeq P) (xs : List (IntRawNestedSeq P)) :
        IntRawNestedSeq.ListPermEquiv (x :: y :: xs) (y :: x :: xs)
    /-- Transitivity of list permutation equivalence. -/
    | trans {xs ys zs : List (IntRawNestedSeq P)} :
        IntRawNestedSeq.ListPermEquiv xs ys → IntRawNestedSeq.ListPermEquiv ys zs →
        IntRawNestedSeq.ListPermEquiv xs zs
end

namespace IntRawNestedSeq

/-- Total number of nodes in a raw nested sequent tree. -/
def size {P : Type u} : IntRawNestedSeq P → ℕ
  | .mk _ _ cs => 1 + (cs.map size).sum

mutual
  /-- Reflexivity of `IntRawNestedSeq.Equiv`. -/
  lemma Equiv.refl {P : Type u} : ∀ t : IntRawNestedSeq P, Equiv t t
    | .mk _ _ cs => .mk (ListPermEquiv.refl cs)
  /-- Reflexivity of `IntRawNestedSeq.ListPermEquiv`. -/
  lemma ListPermEquiv.refl {P : Type u} : ∀ l : List (IntRawNestedSeq P), ListPermEquiv l l
    | [] => .nil
    | x :: xs => .cons (Equiv.refl x) (ListPermEquiv.refl xs)
end

/-- Symmetry of `IntRawNestedSeq.Equiv`. -/
lemma Equiv.symm {P : Type u} {t₁ t₂ : IntRawNestedSeq P} (h : Equiv t₁ t₂) : Equiv t₂ t₁ :=
  @Equiv.rec P (fun a b _ ↦ Equiv b a) (fun a b _ ↦ ListPermEquiv b a)
    (fun _ ih ↦ .mk ih) .nil (fun _ _ ihx ihxs ↦ .cons ihx ihxs)
    (fun x y xs ↦ .swap y x xs) (fun _ _ ih₁ ih₂ ↦ .trans ih₂ ih₁) t₁ t₂ h

/-- Transitivity of `IntRawNestedSeq.Equiv`. -/
lemma Equiv.trans {P : Type u} {t₁ t₂ t₃ : IntRawNestedSeq P}
    (h₁ : Equiv t₁ t₂) (h₂ : Equiv t₂ t₃) : Equiv t₁ t₃ := by
  cases h₁ with | mk hl₁ => cases h₂ with | mk hl₂ => exact .mk (.trans hl₁ hl₂)

/-- Every `List.Perm` induces `IntRawNestedSeq.ListPermEquiv`. -/
lemma ListPermEquiv.of_perm {P : Type u} {l₁ l₂ : List (IntRawNestedSeq P)}
    (h : l₁.Perm l₂) : ListPermEquiv l₁ l₂ := by
  induction h with
  | nil => exact .nil | cons x _ ih => exact .cons (Equiv.refl x) ih
  | swap x y xs => exact .swap y x xs | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Equivalent raw trees have identical node counts. -/
lemma Equiv.size_eq {P : Type u} {t₁ t₂ : IntRawNestedSeq P} (h : Equiv t₁ t₂) :
    t₁.size = t₂.size :=
  @Equiv.rec P (fun a b _ ↦ a.size = b.size)
    (fun l₁ l₂ _ ↦ (l₁.map size).sum = (l₂.map size).sum)
    (fun _ ih ↦ by simp [size, ih]) rfl (fun _ _ ihx ihxs ↦ by simp [ihx, ihxs])
    (fun x y xs ↦ by simp [add_left_comm]) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂) t₁ t₂ h

/-- Setoid on `IntRawNestedSeq P` given by recursive child permutation. -/
@[expose] def setoid (P : Type u) : Setoid (IntRawNestedSeq P) :=
  ⟨Equiv, ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩⟩

end IntRawNestedSeq

/-- Unordered intuitionistic nested sequents $\Sigma ::= \Gamma \Rightarrow \Delta \mid
\Sigma, [\Sigma]_w$ (`main_BSL.tex:1678-1684`), defined as finite rooted trees with multisets of
formulas and multisets of children (quotient of `IntRawNestedSeq` by recursive child
permutation). -/
@[expose] def IntNestedSeq (P : Type u) : Type u := Quotient (IntRawNestedSeq.setoid P)

namespace IntNestedSeq

variable {P : Type u}

/-- Quotient projection from a raw tree to `IntNestedSeq P`. -/
@[expose] def ofRaw (t : IntRawNestedSeq P) : IntNestedSeq P :=
  Quotient.mk (IntRawNestedSeq.setoid P) t
/-- Representative extraction from `IntNestedSeq P` back to `IntRawNestedSeq P`. -/
@[expose] noncomputable def toRaw (S : IntNestedSeq P) : IntRawNestedSeq P :=
  Quotient.out (s := IntRawNestedSeq.setoid P) S
private lemma ofRaw_toRaw (S : IntNestedSeq P) : ofRaw (toRaw S) = S :=
  Quotient.out_eq (s := IntRawNestedSeq.setoid P) S

private lemma listPermEquiv_map_ofRaw {l₁ l₂ : List (IntRawNestedSeq P)}
    (h : IntRawNestedSeq.ListPermEquiv l₁ l₂) :
    (l₁.map ofRaw : Multiset (IntNestedSeq P)) = (l₂.map ofRaw : Multiset (IntNestedSeq P)) :=
  @IntRawNestedSeq.ListPermEquiv.rec P (fun a b _ ↦ ofRaw a = ofRaw b)
    (fun a b _ ↦ (a.map ofRaw : Multiset (IntNestedSeq P)) =
      (b.map ofRaw : Multiset (IntNestedSeq P)))
    (fun h _ ↦ Quotient.sound (.mk h)) rfl
    (fun _ _ ihx ihxs ↦ by
      simp only [List.map_cons, Multiset.coe_eq_coe] at ihxs ⊢
      rw [ihx]; exact List.Perm.cons _ ihxs)
    (fun _ _ _ ↦ Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _))
    (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂) l₁ l₂ h

private lemma listPermEquiv_of_map_ofRaw_eq :
    ∀ {l₁ l₂ : List (IntRawNestedSeq P)},
      (l₁.map ofRaw : Multiset (IntNestedSeq P)) = (l₂.map ofRaw : Multiset (IntNestedSeq P)) →
      IntRawNestedSeq.ListPermEquiv l₁ l₂
  | [], l₂, h => by
    cases l₂ with
    | nil => exact .nil
    | cons y ys =>
      have h0 : (0 : Multiset (IntNestedSeq P)) = ((y :: ys).map ofRaw : Multiset _) := h
      have : ofRaw y ∈ (0 : Multiset (IntNestedSeq P)) := by rw [h0]; simp
      simp at this
  | x :: xs, l₂, h => by
    have hmem : ofRaw x ∈ (l₂.map ofRaw : Multiset (IntNestedSeq P)) := by rw [← h]; simp
    rw [Multiset.mem_coe, List.mem_map] at hmem
    obtain ⟨y, hy, hxy⟩ := hmem
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hy
    have hperm : (a ++ y :: b).Perm (y :: (a ++ b)) := List.perm_middle
    have heq : IntRawNestedSeq.Equiv x y :=
      Quotient.exact (s := IntRawNestedSeq.setoid P) hxy.symm
    have htail :
        (xs.map ofRaw : Multiset (IntNestedSeq P)) =
          ((a ++ b).map ofRaw : Multiset (IntNestedSeq P)) := by
      have h' : ((x :: xs).map ofRaw : Multiset (IntNestedSeq P)) =
          ((y :: (a ++ b)).map ofRaw : Multiset (IntNestedSeq P)) := by
        rw [h]; exact Multiset.coe_eq_coe.mpr (hperm.map ofRaw)
      simp only [List.map_cons, hxy, ← Multiset.cons_coe, Multiset.cons_inj_right] at h'
      exact h'
    exact .trans (.cons heq (listPermEquiv_of_map_ofRaw_eq htail)) (.of_perm hperm.symm)

/-- Root antecedent multiset $\Gamma$ of a nested sequent. -/
def ant : IntNestedSeq P → Multiset (IntFormula P) :=
  Quotient.lift (fun t ↦ match t with | .mk Γ _ _ => Γ) (fun _ _ h ↦ by cases h; rfl)
/-- Root succedent multiset $\Delta$ of a nested sequent. -/
def suc : IntNestedSeq P → Multiset (IntFormula P) :=
  Quotient.lift (fun t ↦ match t with | .mk _ Δ _ => Δ) (fun _ _ h ↦ by cases h; rfl)
/-- Multiset of child nested sequents of a nested sequent. -/
def children : IntNestedSeq P → Multiset (IntNestedSeq P) :=
  Quotient.lift (fun t ↦ match t with | .mk _ _ cs => (cs.map ofRaw : Multiset _))
    (fun _ _ h ↦ by cases h with | mk hl => exact listPermEquiv_map_ofRaw hl)
/-- Total number of nodes in an `IntNestedSeq`. -/
def size : IntNestedSeq P → ℕ :=
  Quotient.lift IntRawNestedSeq.size (fun _ _ h ↦ h.size_eq)

/-- Construct a nested sequent node from antecedent `Γ`, succedent `Δ`, and children `cs`. -/
@[expose] noncomputable def node (Γ Δ : Multiset (IntFormula P))
    (cs : Multiset (IntNestedSeq P)) : IntNestedSeq P :=
  Quot.liftOn cs (fun l ↦ ofRaw (.mk Γ Δ (l.map toRaw)))
    (fun _ _ h ↦ Quotient.sound (.mk (.of_perm (h.map toRaw))))

/-- Antecedent of `node Γ Δ cs` is `Γ`. -/
@[simp] lemma ant_node (Γ Δ : Multiset (IntFormula P)) (cs : Multiset (IntNestedSeq P)) :
    (node Γ Δ cs).ant = Γ := Quot.induction_on cs (fun _ ↦ rfl)
/-- Succedent of `node Γ Δ cs` is `Δ`. -/
@[simp] lemma suc_node (Γ Δ : Multiset (IntFormula P)) (cs : Multiset (IntNestedSeq P)) :
    (node Γ Δ cs).suc = Δ := Quot.induction_on cs (fun _ ↦ rfl)
/-- Children of `node Γ Δ cs` are `cs`. -/
@[simp] lemma children_node (Γ Δ : Multiset (IntFormula P)) (cs : Multiset (IntNestedSeq P)) :
    (node Γ Δ cs).children = cs := by
  refine Quot.induction_on cs fun l ↦ ?_
  have hcomp : ofRaw ∘ toRaw = (id : IntNestedSeq P → IntNestedSeq P) := funext ofRaw_toRaw
  calc (node Γ Δ (Quot.mk _ l)).children
      = ((l.map toRaw).map ofRaw : Multiset (IntNestedSeq P)) := rfl
    _ = ((l.map (ofRaw ∘ toRaw)) : Multiset (IntNestedSeq P)) := by rw [List.map_map]
    _ = (l : Multiset (IntNestedSeq P)) := by rw [hcomp, List.map_id]

/-- Extensionality for `IntNestedSeq`. -/
@[ext]
theorem ext {S₁ S₂ : IntNestedSeq P} (h₁ : S₁.ant = S₂.ant) (h₂ : S₁.suc = S₂.suc)
    (h₃ : S₁.children = S₂.children) : S₁ = S₂ := by
  refine Quotient.inductionOn₂ S₁ S₂ (fun t₁ t₂ h₁ h₂ h₃ ↦ ?_) h₁ h₂ h₃
  cases t₁ with | mk Γ₁ Δ₁ cs₁ =>
  cases t₂ with | mk Γ₂ Δ₂ cs₂ =>
  change Γ₁ = Γ₂ at h₁; change Δ₁ = Δ₂ at h₂; subst h₁; subst h₂
  exact Quotient.sound (.mk (listPermEquiv_of_map_ofRaw_eq h₃))

/-- Every nested sequent reconstructs from its root components via `node`. -/
@[simp] lemma node_ant_suc_children (S : IntNestedSeq P) :
    node S.ant S.suc S.children = S := by ext <;> simp

/-- Node count of `node Γ Δ cs`. -/
@[simp]
lemma size_node (Γ Δ : Multiset (IntFormula P)) (cs : Multiset (IntNestedSeq P)) :
    (node Γ Δ cs).size = 1 + (cs.map size).sum := by
  refine Quot.induction_on cs fun l ↦ ?_
  calc (node Γ Δ (Quot.mk _ l)).size
      = IntRawNestedSeq.size (.mk Γ Δ (l.map toRaw)) := rfl
    _ = 1 + ((l.map toRaw).map IntRawNestedSeq.size).sum := by rw [IntRawNestedSeq.size]
    _ = 1 + (l.map size).sum := by
        rw [List.map_map]; congr 2
        refine List.map_congr_left fun x _ ↦ ?_
        change size (ofRaw (toRaw x)) = size x; rw [ofRaw_toRaw]
    _ = 1 + (Multiset.map size (Quot.mk _ l)).sum := rfl

/-- Every child of a nested sequent has strictly smaller node count. -/
lemma size_lt_of_mem_children {S c : IntNestedSeq P} (hc : c ∈ S.children) : c.size < S.size := by
  rw [← node_ant_suc_children S, size_node]
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (Multiset.mem_map_of_mem size hc)
  rw [ht, Multiset.sum_cons]; omega

/-- Single-hole nested sequent context $\Sigma\{\cdot\}_w$. -/
inductive IntNestedCtx (P : Type u) : Type u where
  /-- The empty context $\square$. -/
  | hole : IntNestedCtx P
  /-- Descend into a distinguished child of a node with formulas `(ant, suc)` and siblings. -/
  | child (ant suc : Multiset (IntFormula P))
      (siblings : Multiset (IntNestedSeq P)) (inner : IntNestedCtx P) : IntNestedCtx P

namespace IntNestedCtx

/-- Plug a nested sequent `S` into a context `C`. -/
@[expose] noncomputable def fill : IntNestedCtx P → IntNestedSeq P → IntNestedSeq P
  | .hole, S => S
  | .child Γ Δ sibs C, S => node Γ Δ (sibs + {C.fill S})

/-- Filling the empty context is the identity. -/
@[simp] lemma fill_hole (S : IntNestedSeq P) : (hole : IntNestedCtx P).fill S = S := by rfl
/-- Filling a child context constructs a node with the plugged inner context. -/
@[simp] lemma fill_child (Γ Δ : Multiset (IntFormula P)) (sibs : Multiset (IntNestedSeq P))
    (C : IntNestedCtx P) (S : IntNestedSeq P) :
    (child Γ Δ sibs C).fill S = node Γ Δ (sibs + {C.fill S}) := by rfl

/-- Compose two nested contexts outer-to-inner. -/
def comp : IntNestedCtx P → IntNestedCtx P → IntNestedCtx P
  | .hole, C₂ => C₂
  | .child Γ Δ sibs C₁, C₂ => .child Γ Δ sibs (C₁.comp C₂)

/-- Context composition corresponds to sequential filling. -/
@[simp] lemma fill_comp (C₁ C₂ : IntNestedCtx P) (S : IntNestedSeq P) :
    (C₁.comp C₂).fill S = C₁.fill (C₂.fill S) := by
  induction C₁ with | hole => rfl | child Γ Δ sibs C₁ ih => simp [comp, fill, ih]

/-- Multiset of all antecedent formulas occurring on strict ancestors of the hole of `C`. -/
def ancAnts : IntNestedCtx P → Multiset (IntFormula P)
  | .hole => 0
  | .child Γ _ _ C => Γ + C.ancAnts

/-- `ancAnts` of the empty context is `0`. -/
@[simp] lemma ancAnts_hole : (hole : IntNestedCtx P).ancAnts = 0 := by rfl
/-- `ancAnts` of a child context adds the node's antecedent. -/
@[simp] lemma ancAnts_child (Γ Δ : Multiset (IntFormula P)) (sibs : Multiset (IntNestedSeq P))
    (C : IntNestedCtx P) : (child Γ Δ sibs C).ancAnts = Γ + C.ancAnts := by rfl
/-- `ancAnts` distributes over context composition. -/
@[simp] lemma ancAnts_comp (C₁ C₂ : IntNestedCtx P) :
    (C₁.comp C₂).ancAnts = C₁.ancAnts + C₂.ancAnts := by
  induction C₁ with | hole => simp [comp] | child Γ _ _ C₁ ih => simp [comp, ih, add_assoc]

end IntNestedCtx

/-- Kripke satisfaction of a nested sequent `S` at world `w` under persistent valuation `V`
(matching the Section 4.1 formula interpretation $\tau$). -/
def Satisfies {W : Type w} [Preorder W] (V : P → UpperSet W) (w : W)
    (S : IntNestedSeq P) : Prop :=
  ∀ u : W, w ≤ u → (∀ A ∈ S.ant, IntFormula.Forces V u A) →
    (∃ B ∈ S.suc, IntFormula.Forces V u B) ∨ ∃ c : {c // c ∈ S.children}, Satisfies V u c.1
termination_by S.size
decreasing_by exact size_lt_of_mem_children c.2

/-- Unfolding characterization of `IntNestedSeq.Satisfies`. -/
theorem satisfies_iff {W : Type w} [Preorder W] (V : P → UpperSet W) (w : W)
    (S : IntNestedSeq P) :
    S.Satisfies V w ↔
      ∀ u : W, w ≤ u → (∀ A ∈ S.ant, IntFormula.Forces V u A) →
        (∃ B ∈ S.suc, IntFormula.Forces V u B) ∨ ∃ c ∈ S.children, c.Satisfies V u := by
  rw [Satisfies]
  exact ⟨fun h u hwu hΓ ↦ (h u hwu hΓ).imp_right fun ⟨⟨c, hc⟩, hs⟩ ↦ ⟨c, hc, hs⟩,
    fun h u hwu hΓ ↦ (h u hwu hΓ).imp_right fun ⟨c, hc, hs⟩ ↦ ⟨⟨c, hc⟩, hs⟩⟩

/-- Persistence of nested sequent satisfaction along the preorder. -/
theorem Satisfies.mono {W : Type w} [Preorder W] {V : P → UpperSet W} {S : IntNestedSeq P}
    {w w' : W} (hww' : w ≤ w') (h : S.Satisfies V w) : S.Satisfies V w' := by
  rw [satisfies_iff] at h ⊢; exact fun u hw'u hΓ ↦ h u (hww'.trans hw'u) hΓ

/-- Monotone lifting of binary rules through a nested context `C`. -/
theorem Satisfies.ctx_mono₂ {W : Type w} [Preorder W] {V : P → UpperSet W}
    (C : IntNestedCtx P) {S₁ S₂ S₃ : IntNestedSeq P}
    (hstep : ∀ u : W, (∀ F ∈ C.ancAnts, IntFormula.Forces V u F) →
      S₁.Satisfies V u → S₂.Satisfies V u → S₃.Satisfies V u) :
    ∀ w : W, (C.fill S₁).Satisfies V w → (C.fill S₂).Satisfies V w →
      (C.fill S₃).Satisfies V w := by
  have haux : ∀ (C : IntNestedCtx P) (w₀ : W),
      (∀ u : W, w₀ ≤ u → (∀ F ∈ C.ancAnts, IntFormula.Forces V u F) →
        S₁.Satisfies V u → S₂.Satisfies V u → S₃.Satisfies V u) →
      (C.fill S₁).Satisfies V w₀ → (C.fill S₂).Satisfies V w₀ → (C.fill S₃).Satisfies V w₀ := by
    intro C; induction C with
    | hole => exact fun w₀ h h₁ h₂ ↦ h w₀ le_rfl (by simp) h₁ h₂
    | child Γ Δ sibs C ih =>
      intro w₀ h h₁ h₂
      rw [IntNestedCtx.fill_child, satisfies_iff] at h₁ h₂ ⊢
      intro u hwu hΓ; simp only [ant_node, suc_node, children_node] at hΓ h₁ h₂ ⊢
      rcases h₁ u hwu hΓ with hΔ | ⟨c₁, hc₁, hSat₁⟩
      · exact Or.inl hΔ
      · rcases Multiset.mem_add.mp hc₁ with hc₁ | hc₁
        · exact Or.inr ⟨c₁, by simp [hc₁], hSat₁⟩
        · obtain rfl := Multiset.mem_singleton.mp hc₁
          rcases h₂ u hwu hΓ with hΔ | ⟨c₂, hc₂, hSat₂⟩
          · exact Or.inl hΔ
          · rcases Multiset.mem_add.mp hc₂ with hc₂ | hc₂
            · exact Or.inr ⟨c₂, by simp [hc₂], hSat₂⟩
            · obtain rfl := Multiset.mem_singleton.mp hc₂
              refine Or.inr ⟨C.fill S₃, by simp, ih u (fun v huv hC ↦ h v (hwu.trans huv)
                (fun F hF ↦ (Multiset.mem_add.mp hF).elim (fun h ↦ (hΓ F h).mono huv) (hC F)))
                hSat₁ hSat₂⟩
  exact fun w h₁ h₂ ↦ haux C w (fun u _ hC ↦ hstep u hC) h₁ h₂

/-- Monotone lifting of unary rules through a nested context `C`. -/
theorem Satisfies.ctx_mono {W : Type w} [Preorder W] {V : P → UpperSet W}
    (C : IntNestedCtx P) {S₁ S₂ : IntNestedSeq P}
    (hstep : ∀ u : W, (∀ F ∈ C.ancAnts, IntFormula.Forces V u F) →
      S₁.Satisfies V u → S₂.Satisfies V u) :
    ∀ w : W, (C.fill S₁).Satisfies V w → (C.fill S₂).Satisfies V w :=
  fun w h₁ ↦ Satisfies.ctx_mono₂ C (fun u hC h _ ↦ hstep u hC h) w h₁ h₁

/-- Context introduction for `IntNestedSeq.Satisfies`. -/
theorem Satisfies.ctx_intro {W : Type w} [Preorder W] {V : P → UpperSet W}
    (C : IntNestedCtx P) {S : IntNestedSeq P}
    (hS : ∀ u : W, (∀ F ∈ C.ancAnts, IntFormula.Forces V u F) → S.Satisfies V u) :
    ∀ w : W, (C.fill S).Satisfies V w := by
  have htop : ∀ (C' : IntNestedCtx P) (w : W), (C'.fill (.node 0 {.top} 0)).Satisfies V w := by
    intro C'; induction C' with
    | hole =>
      intro w; rw [IntNestedCtx.fill_hole, satisfies_iff]
      exact fun _ _ _ ↦ Or.inl ⟨.top, by simp, by simp⟩
    | child Γ Δ sibs C' ih =>
      intro w; rw [IntNestedCtx.fill_child, satisfies_iff]
      exact fun u _ _ ↦ Or.inr ⟨C'.fill (.node 0 {.top} 0), by simp, ih u⟩
  exact fun w ↦ Satisfies.ctx_mono C (fun u hC _ ↦ hS u hC) w (htop C w)

end IntNestedSeq

/-- Alias `IntNestedCtx` at namespace root for ergonomic access. -/
abbrev IntNestedCtx (P : Type u) : Type u := IntNestedSeq.IntNestedCtx P

/-- Derivability in the nested sequent calculus $\mathsf{N(IL)}$
(Figure `fig:nested-calculus-Int`, `main_BSL.tex:1592-1670`). Reachability of `u` from `w` in the
nested sequent tree splits into the distance-0 case `u = w` (`idSame`, `impLSame`) and the
strict-descendant case (`idReach`, `impLReach`). -/
inductive NILDeriv {P : Type u} : IntNestedSeq P → Prop where
  /-- Reachability axiom $\mathsf{id}^\dagger$ at distance `0` ($u = w$). -/
  | idSame (C : IntNestedCtx P) (p : P) (Γ Δ : Multiset (IntFormula P))
      (cs : Multiset (IntNestedSeq P)) :
      NILDeriv (C.fill (.node (Γ + {.var p}) (Δ + {.var p}) cs))
  /-- Reachability axiom $\mathsf{id}^\dagger$ with $u$ a strict descendant of $w$. -/
  | idReach (C₁ C₂ : IntNestedCtx P) (p : P) (Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (IntFormula P))
      (cs₁ cs₂ : Multiset (IntNestedSeq P)) :
      NILDeriv (C₁.fill (.node (Γ₁ + {.var p}) Δ₁
        (cs₁ + {C₂.fill (.node Γ₂ (Δ₂ + {.var p}) cs₂)})))
  /-- Falsum left $\bot_l$. -/
  | botL (C : IntNestedCtx P) (Γ Δ : Multiset (IntFormula P))
      (cs : Multiset (IntNestedSeq P)) :
      NILDeriv (C.fill (.node (Γ + {.bot}) Δ cs))
  /-- Disjunction left $\lor_l$. -/
  | orL (C : IntNestedCtx P) {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)}
      {cs : Multiset (IntNestedSeq P)} :
      NILDeriv (C.fill (.node (Γ + {A}) Δ cs)) → NILDeriv (C.fill (.node (Γ + {B}) Δ cs)) →
      NILDeriv (C.fill (.node (Γ + {A.or B}) Δ cs))
  /-- Disjunction right $\lor_r$. -/
  | orR (C : IntNestedCtx P) {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)}
      {cs : Multiset (IntNestedSeq P)} :
      NILDeriv (C.fill (.node Γ (Δ + {A} + {B}) cs)) →
      NILDeriv (C.fill (.node Γ (Δ + {A.or B}) cs))
  /-- Conjunction left $\land_l$. -/
  | andL (C : IntNestedCtx P) {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)}
      {cs : Multiset (IntNestedSeq P)} :
      NILDeriv (C.fill (.node (Γ + {A} + {B}) Δ cs)) →
      NILDeriv (C.fill (.node (Γ + {A.and B}) Δ cs))
  /-- Conjunction right $\land_r$. -/
  | andR (C : IntNestedCtx P) {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)}
      {cs : Multiset (IntNestedSeq P)} :
      NILDeriv (C.fill (.node Γ (Δ + {A}) cs)) → NILDeriv (C.fill (.node Γ (Δ + {B}) cs)) →
      NILDeriv (C.fill (.node Γ (Δ + {A.and B}) cs))
  /-- Propagation rule $\supset_l^\dagger$ at distance `0` ($u = w$). -/
  | impLSame (C : IntNestedCtx P) {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)}
      {cs : Multiset (IntNestedSeq P)} :
      NILDeriv (C.fill (.node (Γ + {A.imp B} + {B}) Δ cs)) →
      NILDeriv (C.fill (.node (Γ + {A.imp B}) (Δ + {A}) cs)) →
      NILDeriv (C.fill (.node (Γ + {A.imp B}) Δ cs))
  /-- Propagation rule $\supset_l^\dagger$ with $u$ a strict descendant of $w$. -/
  | impLReach (C₁ C₂ : IntNestedCtx P) {A B : IntFormula P}
      {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (IntFormula P)} {cs₁ cs₂ : Multiset (IntNestedSeq P)} :
      NILDeriv (C₁.fill (.node (Γ₁ + {A.imp B}) Δ₁
        (cs₁ + {C₂.fill (.node (Γ₂ + {B}) Δ₂ cs₂)}))) →
      NILDeriv (C₁.fill (.node (Γ₁ + {A.imp B}) Δ₁
        (cs₁ + {C₂.fill (.node Γ₂ (Δ₂ + {A}) cs₂)}))) →
      NILDeriv (C₁.fill (.node (Γ₁ + {A.imp B}) Δ₁
        (cs₁ + {C₂.fill (.node Γ₂ Δ₂ cs₂)})))
  /-- Implication right $\supset_r$, creating a new child $[A \Rightarrow B]$. -/
  | impR (C : IntNestedCtx P) {A B : IntFormula P} {Γ Δ : Multiset (IntFormula P)}
      {cs : Multiset (IntNestedSeq P)} :
      NILDeriv (C.fill (.node Γ Δ (cs + {.node {A} {B} 0}))) →
      NILDeriv (C.fill (.node Γ (Δ + {A.imp B}) cs))

namespace NILDeriv

variable {P : Type u}

/-- Worked example (`main_BSL.tex:1686-1702`): derivation of
$\emptyset \Rightarrow (p \supset q) \supset (p \supset q)$ in $\mathsf{N(IL)}$. -/
theorem exampleImpSelf (p q : P) :
    NILDeriv (.node 0 {((IntFormula.var p).imp (.var q)).imp ((IntFormula.var p).imp (.var q))}
      0) := by
  let P₀ : IntFormula P := .var p; let Q₀ : IntFormula P := .var q
  change NILDeriv (.node 0 {(P₀.imp Q₀).imp (P₀.imp Q₀)} 0)
  have h1 := impR (P := P) .hole (A := P₀.imp Q₀) (B := P₀.imp Q₀) (Γ := 0) (Δ := 0) (cs := 0)
  have h2 := impR (P := P) (.child 0 0 0 .hole) (A := P₀) (B := Q₀)
    (Γ := {P₀.imp Q₀}) (Δ := 0) (cs := 0)
  have h3 := impLReach (P := P) (.child 0 0 0 .hole) .hole (A := P₀) (B := Q₀)
    (Γ₁ := 0) (Δ₁ := 0) (Γ₂ := {P₀}) (Δ₂ := {Q₀}) (cs₁ := 0) (cs₂ := 0)
  have dL : NILDeriv (.node 0 0 {.node {P₀.imp Q₀} 0 {.node ({P₀} + {Q₀}) {Q₀} 0}}) := by
    simpa [P₀, Q₀] using idSame (.child 0 0 0 (.child {P₀.imp Q₀} 0 0 .hole)) q {P₀} 0 0
  have dR : NILDeriv (.node 0 0 {.node {P₀.imp Q₀} 0 {.node {P₀} ({Q₀} + {P₀}) 0}}) := by
    simpa [P₀, Q₀, add_comm] using idSame (.child 0 0 0 (.child {P₀.imp Q₀} 0 0 .hole)) p 0 {Q₀} 0
  simpa using h1 (by simpa using h2 (by simpa using h3 (by simpa using dL) (by simpa using dR)))

/-- Soundness of $\mathsf{N(IL)}$ with respect to intuitionistic Kripke models. -/
theorem sound {W : Type w} [Preorder W] (V : P → UpperSet W) {S : IntNestedSeq P}
    (d : NILDeriv S) : ∀ w : W, S.Satisfies V w := by
  induction d with
  | idSame C p Γ Δ cs =>
    refine IntNestedSeq.Satisfies.ctx_intro C fun u _ ↦ ?_
    rw [IntNestedSeq.satisfies_iff]; intro v _ hΓ
    exact Or.inl ⟨.var p, by simp, hΓ (.var p) (by simp)⟩
  | idReach C₁ C₂ p Γ₁ Δ₁ Γ₂ Δ₂ cs₁ cs₂ =>
    rw [← IntNestedSeq.IntNestedCtx.fill_child, ← IntNestedSeq.IntNestedCtx.fill_comp]
    refine IntNestedSeq.Satisfies.ctx_intro _ fun u hAnc ↦ ?_
    rw [IntNestedSeq.satisfies_iff]; intro v huv _
    exact Or.inl ⟨.var p, by simp, (hAnc (.var p) (by simp)).mono huv⟩
  | botL C Γ Δ cs =>
    refine IntNestedSeq.Satisfies.ctx_intro C fun u _ ↦ ?_
    rw [IntNestedSeq.satisfies_iff]; intro v _ hΓ
    exact (IntFormula.forces_bot V v (hΓ .bot (by simp))).elim
  | @orL C A B Γ Δ cs _ _ ih₁ ih₂ =>
    intro w; refine IntNestedSeq.Satisfies.ctx_mono₂ C (fun u _ h₁ h₂ ↦ ?_) w (ih₁ w) (ih₂ w)
    rw [IntNestedSeq.satisfies_iff] at h₁ h₂ ⊢; intro v huv hΓ
    simp only [IntNestedSeq.ant_node, IntNestedSeq.suc_node, IntNestedSeq.children_node] at *
    have hΓ' : ∀ F ∈ Γ, IntFormula.Forces V v F := fun F hF ↦ hΓ F (by simp [hF])
    rcases hΓ (A.or B) (by simp) with hA | hB
    · exact h₁ v huv (forall_mem_add_singleton hΓ' hA)
    · exact h₂ v huv (forall_mem_add_singleton hΓ' hB)
  | @orR C A B Γ Δ cs _ ih =>
    intro w; refine IntNestedSeq.Satisfies.ctx_mono C (fun u _ h₁ ↦ ?_) w (ih w)
    rw [IntNestedSeq.satisfies_iff] at h₁ ⊢; intro v huv hΓ
    simp only [IntNestedSeq.ant_node, IntNestedSeq.suc_node, IntNestedSeq.children_node] at *
    rcases h₁ v huv hΓ with ⟨F, hF, hFv⟩ | hcs
    · simp only [Multiset.mem_add, Multiset.mem_singleton] at hF
      rcases hF with (hF | rfl) | rfl
      · exact Or.inl ⟨F, by simp [hF], hFv⟩
      · exact Or.inl ⟨F.or B, by simp, Or.inl hFv⟩
      · exact Or.inl ⟨A.or F, by simp, Or.inr hFv⟩
    · exact Or.inr hcs
  | @andL C A B Γ Δ cs _ ih =>
    intro w; refine IntNestedSeq.Satisfies.ctx_mono C (fun u _ h₁ ↦ ?_) w (ih w)
    rw [IntNestedSeq.satisfies_iff] at h₁ ⊢; intro v huv hΓ
    simp only [IntNestedSeq.ant_node, IntNestedSeq.suc_node, IntNestedSeq.children_node] at *
    have hAB := hΓ (A.and B) (by simp)
    exact h₁ v huv (forall_mem_add_singleton
      (forall_mem_add_singleton (fun F hF ↦ hΓ F (by simp [hF])) hAB.1) hAB.2)
  | @andR C A B Γ Δ cs _ _ ih₁ ih₂ =>
    intro w; refine IntNestedSeq.Satisfies.ctx_mono₂ C (fun u _ h₁ h₂ ↦ ?_) w (ih₁ w) (ih₂ w)
    rw [IntNestedSeq.satisfies_iff] at h₁ h₂ ⊢; intro v huv hΓ
    simp only [IntNestedSeq.ant_node, IntNestedSeq.suc_node, IntNestedSeq.children_node] at *
    rcases h₁ v huv hΓ with ⟨F₁, hF₁, hFv₁⟩ | hcs₁
    · rcases Multiset.mem_add.mp hF₁ with hF₁ | hF₁
      · exact Or.inl ⟨F₁, by simp [hF₁], hFv₁⟩
      · obtain rfl := Multiset.mem_singleton.mp hF₁
        rcases h₂ v huv hΓ with ⟨F₂, hF₂, hFv₂⟩ | hcs₂
        · rcases Multiset.mem_add.mp hF₂ with hF₂ | hF₂
          · exact Or.inl ⟨F₂, by simp [hF₂], hFv₂⟩
          · obtain rfl := Multiset.mem_singleton.mp hF₂
            exact Or.inl ⟨F₁.and F₂, by simp, ⟨hFv₁, hFv₂⟩⟩
        · exact Or.inr hcs₂
    · exact Or.inr hcs₁
  | @impLSame C A B Γ Δ cs _ _ ih₁ ih₂ =>
    intro w; refine IntNestedSeq.Satisfies.ctx_mono₂ C (fun u _ h₁ h₂ ↦ ?_) w (ih₁ w) (ih₂ w)
    rw [IntNestedSeq.satisfies_iff] at h₁ h₂ ⊢; intro v huv hΓ
    simp only [IntNestedSeq.ant_node, IntNestedSeq.suc_node, IntNestedSeq.children_node] at *
    have hImp : IntFormula.Forces V v (A.imp B) := hΓ (A.imp B) (by simp)
    rcases h₂ v huv hΓ with ⟨F, hF, hFv⟩ | hcs
    · rcases Multiset.mem_add.mp hF with hF | hF
      · exact Or.inl ⟨F, hF, hFv⟩
      · obtain rfl := Multiset.mem_singleton.mp hF
        exact h₁ v huv (forall_mem_add_singleton hΓ (hImp le_rfl hFv))
    · exact Or.inr hcs
  | @impLReach C₁ C₂ A B Γ₁ Δ₁ Γ₂ Δ₂ cs₁ cs₂ _ _ ih₁ ih₂ =>
    intro w
    rw [← IntNestedSeq.IntNestedCtx.fill_child, ← IntNestedSeq.IntNestedCtx.fill_comp]
    have ih₁' := ih₁ w; have ih₂' := ih₂ w
    rw [← IntNestedSeq.IntNestedCtx.fill_child, ← IntNestedSeq.IntNestedCtx.fill_comp] at ih₁' ih₂'
    refine IntNestedSeq.Satisfies.ctx_mono₂ _ (fun u hAnc h₁ h₂ ↦ ?_) w ih₁' ih₂'
    rw [IntNestedSeq.satisfies_iff] at h₁ h₂ ⊢; intro v huv hΓ₂
    simp only [IntNestedSeq.ant_node, IntNestedSeq.suc_node, IntNestedSeq.children_node] at *
    have hImp : IntFormula.Forces V v (A.imp B) := (hAnc (A.imp B) (by simp)).mono huv
    rcases h₂ v huv hΓ₂ with ⟨F, hF, hFv⟩ | hcs
    · rcases Multiset.mem_add.mp hF with hF | hF
      · exact Or.inl ⟨F, hF, hFv⟩
      · obtain rfl := Multiset.mem_singleton.mp hF
        exact h₁ v huv (forall_mem_add_singleton hΓ₂ (hImp le_rfl hFv))
    · exact Or.inr hcs
  | @impR C A B Γ Δ cs _ ih =>
    intro w; refine IntNestedSeq.Satisfies.ctx_mono C (fun u _ h₁ ↦ ?_) w (ih w)
    rw [IntNestedSeq.satisfies_iff] at h₁ ⊢; intro v huv hΓ
    simp only [IntNestedSeq.ant_node, IntNestedSeq.suc_node, IntNestedSeq.children_node] at *
    rcases h₁ v huv hΓ with ⟨F, hF, hFv⟩ | ⟨c, hc, hSat⟩
    · exact Or.inl ⟨F, by simp [hF], hFv⟩
    · rcases Multiset.mem_add.mp hc with hc | hc
      · exact Or.inr ⟨c, hc, hSat⟩
      · obtain rfl := Multiset.mem_singleton.mp hc
        refine Or.inl ⟨A.imp B, by simp, fun z hvz hzA ↦ ?_⟩
        rw [IntNestedSeq.satisfies_iff] at hSat
        rcases hSat z hvz (by simp [hzA]) with ⟨F, hF, hFz⟩ | ⟨_, hc, _⟩
        · exact Multiset.mem_singleton.mp (by simpa using hF) ▸ hFz
        · simp at hc

/-- Every formula derivable in $\mathsf{N(IL)}$ is intuitionistically valid. -/
theorem sound_formula {A : IntFormula P} (d : NILDeriv (.node 0 {A} 0)) : IsIntValid A := by
  intro W _ _ V w
  have h := d.sound V w
  rw [IntNestedSeq.satisfies_iff] at h
  rcases h w le_rfl (by simp) with ⟨B, hB, hBw⟩ | ⟨_, hc, _⟩
  · exact Multiset.mem_singleton.mp (by simpa using hB) ▸ hBw
  · simp at hc

end NILDeriv

end NestedNIL

/-! ### Section 4.1: Formula Translation `τ` for Nested Sequents -/

section NestedFormulaTranslation

variable {P : Type u} {W : Type w}

/-- Section 4.1 formula translation $\tau$ (`main_BSL.tex:4351-4352`) mapping a nested sequent
$\Gamma \Rightarrow \Delta, [\Sigma_1], \dots, [\Sigma_n]$ to
$\bigwedge \Gamma \supset (\bigvee \Delta \lor \bigvee_i \tau(\Sigma_i))$. -/
noncomputable def nilFormula (S : IntNestedSeq P) : IntFormula P :=
  (intListAnd S.ant.toList).imp
    ((intListOr S.suc.toList).or
      (intListOr (S.children.toList.attach.map fun ⟨c, _⟩ ↦ nilFormula c)))
termination_by S.size
decreasing_by exact IntNestedSeq.size_lt_of_mem_children (Multiset.mem_toList.mp ‹_›)

/-- Unfolding equation for `nilFormula`. -/
theorem nilFormula_eq (S : IntNestedSeq P) :
    nilFormula S =
      (intListAnd S.ant.toList).imp
        ((intListOr S.suc.toList).or (intListOr (S.children.toList.map nilFormula))) := by
  rw [nilFormula]; congr 2; congr 1; simp

/-- Exact semantic equivalence of the Section 4.1 formula translation $\tau$ (`nilFormula`) with
Kripke satisfaction `IntNestedSeq.Satisfies`. -/
theorem forces_nilFormula_iff [Preorder W] (V : P → UpperSet W) (w : W) (S : IntNestedSeq P) :
    IntFormula.Forces V w (nilFormula S) ↔ S.Satisfies V w := by
  induction hn : S.size using Nat.strong_induction_on generalizing S w with
  | ind n ih =>
    rw [nilFormula_eq, IntNestedSeq.satisfies_iff]
    simp only [IntFormula.forces_imp, forces_intListAnd_iff, Multiset.mem_toList,
      IntFormula.forces_or, forces_intListOr_iff, List.mem_map]
    constructor
    · intro h u hwu hΓ
      rcases h hwu hΓ with hΔ | ⟨_, ⟨c, hc, rfl⟩, hFc⟩
      · exact Or.inl hΔ
      · have hlt : c.size < n := hn ▸ IntNestedSeq.size_lt_of_mem_children hc
        exact Or.inr ⟨c, hc, (ih c.size hlt u c rfl).mp hFc⟩
    · intro h u hwu hΓ
      rcases h u hwu hΓ with hΔ | ⟨c, hc, hSat⟩
      · exact Or.inl hΔ
      · have hlt : c.size < n := hn ▸ IntNestedSeq.size_lt_of_mem_children hc
        exact Or.inr ⟨nilFormula c, ⟨c, hc, rfl⟩, (ih c.size hlt u c rfl).mpr hSat⟩

end NestedFormulaTranslation

end Papers.arxiv_2312_03426
