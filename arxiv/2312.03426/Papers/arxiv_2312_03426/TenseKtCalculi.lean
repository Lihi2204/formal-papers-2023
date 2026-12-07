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

public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Image
public import Papers.arxiv_2312_03426.TenseKtDefs

/-!
# Tense Logic Kt: Display Calculus D(Kt) and Labeled Calculus L(Kt)

This module formalizes Kashima's shallow-inference one-sided display calculus $\mathsf{D(Kt)}$
and the labeled sequent calculus $\mathsf{L(Kt)}$ for the minimal tense logic $\mathsf{Kt}$ from
Lyon et al. (`arXiv:2312.03426`, published DOI `10.18778/0138-0680.2025.02`):

- Section 2.6: the one-sided display calculus $\mathsf{D(Kt)}$ (`DKtDeriv`) with shallow logical
  rules and residuation display rules `(rf)` and `(rp)`, display-rule derivations
  (`KtDisplayDeriv`), display equivalence (`KtDisplayEquiv`), and soundness (`DKtDeriv.sound`,
  `DKtDeriv.sound_formula`).
- Section 2.7: labeled sequents (`LKtSeq`), sequent composition (`LKtSeq.seqComp`), relational
  and active label sets (`LKtSeq.relLabels`, `LKtSeq.activeLabels`), per-label formula projections
  (`LKtSeq.formsAt`), Kripke semantics (`LKtSeq.Satisfies`, `LKtSeq.ValidInModel`), the labeled
  calculus $\mathsf{L(Kt)}$ (`LKtDeriv`) with freshness side conditions on `(□)` and `(■)`, and
  soundness (`LKtDeriv.sound`, `LKtDeriv.sound_formula`).

## Main declarations

- `Papers.arxiv_2312_03426.DKtDeriv`, `Papers.arxiv_2312_03426.KtDisplayDeriv`,
  `Papers.arxiv_2312_03426.KtDisplayEquiv`, `Papers.arxiv_2312_03426.DKtDeriv.sound`,
  `Papers.arxiv_2312_03426.DKtDeriv.sound_formula`.
- `Papers.arxiv_2312_03426.LKtSeq`, `Papers.arxiv_2312_03426.LKtSeq.seqComp`,
  `Papers.arxiv_2312_03426.LKtSeq.relLabels`, `Papers.arxiv_2312_03426.LKtSeq.activeLabels`,
  `Papers.arxiv_2312_03426.LKtSeq.formsAt`, `Papers.arxiv_2312_03426.LKtSeq.Satisfies`,
  `Papers.arxiv_2312_03426.LKtDeriv`, `Papers.arxiv_2312_03426.LKtDeriv.sound`,
  `Papers.arxiv_2312_03426.LKtDeriv.sound_formula`.

## Source correspondence

- `main_BSL.tex` (§2.6, lines 1825–1856, rules `(rf)`, `(rp)`, `(◇)`, `(◆)` of `D(Kt)`):
  `DKtDeriv`, `KtDisplayDeriv`, `KtDisplayEquiv`, `DKtDeriv.sound`.
- `main_BSL.tex` (§2.7, lines 1864–1963):
  `LKtSeq`, `LKtDeriv`, `LKtDeriv.sound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03426

universe u v w

/-! ### Section 2.6: One-Sided Display Calculus $\mathsf{D(Kt)}$ -/

section DisplayCalculus

/-- Derivations in Kashima's shallow-inference one-sided display calculus $\mathsf{D(Kt)}$. -/
inductive DKtDeriv {P : Type u} : KtNestedSeq P → Type u where
  /-- Shallow axiom `(id)`: $\Gamma, p, \neg p$. -/
  | id (Γ : KtNestedSeq P) (p : P) :
      DKtDeriv ((Γ.addForm (.posAtom p)).addForm (.negAtom p))
  /-- Shallow disjunction rule `(∨)`. -/
  | or (Γ : KtNestedSeq P) (A B : KtFormula P) :
      DKtDeriv ((Γ.addForm A).addForm B) →
      DKtDeriv (Γ.addForm (.or A B))
  /-- Shallow conjunction rule `(∧)`. -/
  | and (Γ : KtNestedSeq P) (A B : KtFormula P) :
      DKtDeriv (Γ.addForm A) →
      DKtDeriv (Γ.addForm B) →
      DKtDeriv (Γ.addForm (.and A B))
  /-- Shallow future box rule `(□)`. -/
  | box (Γ : KtNestedSeq P) (A : KtFormula P) :
      DKtDeriv (Γ.addFwd (.ofFormula A)) →
      DKtDeriv (Γ.addForm (.box A))
  /-- Shallow past box rule `(■)`. -/
  | pastBox (Γ : KtNestedSeq P) (A : KtFormula P) :
      DKtDeriv (Γ.addBwd (.ofFormula A)) →
      DKtDeriv (Γ.addForm (.pastBox A))
  /-- Shallow future diamond rule `(◇)`. -/
  | dia (Γ Δ : KtNestedSeq P) (A : KtFormula P) :
      DKtDeriv ((Γ.addForm (.dia A)).addFwd (Δ.addForm A)) →
      DKtDeriv ((Γ.addForm (.dia A)).addFwd Δ)
  /-- Shallow past diamond rule `(◆)`. -/
  | pastDia (Γ Δ : KtNestedSeq P) (A : KtFormula P) :
      DKtDeriv ((Γ.addForm (.pastDia A)).addBwd (Δ.addForm A)) →
      DKtDeriv ((Γ.addForm (.pastDia A)).addBwd Δ)
  /-- Forward residuation display rule `(rf)`: from $\Gamma, \circ[\Delta]$ infer
  $\bullet[\Gamma], \Delta$. -/
  | rf (Γ Δ : KtNestedSeq P) :
      DKtDeriv (Γ.addFwd Δ) →
      DKtDeriv (Δ.addBwd Γ)
  /-- Past residuation display rule `(rp)`: from $\Gamma, \bullet[\Delta]$ infer
  $\circ[\Gamma], \Delta$. -/
  | rp (Γ Δ : KtNestedSeq P) :
      DKtDeriv (Γ.addBwd Δ) →
      DKtDeriv (Δ.addFwd Γ)

/-- Derivation between $\mathsf{D(Kt)}$ display sequents using exclusively the residuation display
rules `(rf)` and `(rp)`. -/
inductive KtDisplayDeriv {P : Type u} : KtNestedSeq P → KtNestedSeq P → Type u where
  /-- Zero display steps. -/
  | refl (S : KtNestedSeq P) : KtDisplayDeriv S S
  /-- Single application of `(rf)`. -/
  | rf (Γ Δ : KtNestedSeq P) : KtDisplayDeriv (Γ.addFwd Δ) (Δ.addBwd Γ)
  /-- Single application of `(rp)`. -/
  | rp (Γ Δ : KtNestedSeq P) : KtDisplayDeriv (Γ.addBwd Δ) (Δ.addFwd Γ)
  /-- Sequential composition of display derivations. -/
  | trans {S₁ S₂ S₃ : KtNestedSeq P} :
      KtDisplayDeriv S₁ S₂ → KtDisplayDeriv S₂ S₃ → KtDisplayDeriv S₁ S₃

namespace KtDisplayDeriv

/-- Every display-rule derivation is invertible (reversing `(rf)` and `(rp)`). -/
def symm {P : Type u} {S₁ S₂ : KtNestedSeq P} : KtDisplayDeriv S₁ S₂ → KtDisplayDeriv S₂ S₁
  | refl S => refl S
  | rf Γ Δ => rp Δ Γ
  | rp Γ Δ => rf Δ Γ
  | trans d₁ d₂ => trans d₂.symm d₁.symm

/-- Replay a display-rule derivation on top of a $\mathsf{D(Kt)}$ derivation. -/
def toDKtDeriv {P : Type u} {S₁ S₂ : KtNestedSeq P} :
    KtDisplayDeriv S₁ S₂ → DKtDeriv S₁ → DKtDeriv S₂
  | refl _, d => d
  | rf Γ Δ, d => DKtDeriv.rf Γ Δ d
  | rp Γ Δ, d => DKtDeriv.rp Γ Δ d
  | trans d₁ d₂, d => d₂.toDKtDeriv (d₁.toDKtDeriv d)

/-- Display rules `(rf)` and `(rp)` preserve Kripke model validity. -/
theorem sound {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {S₁ S₂ : KtNestedSeq P} (d : KtDisplayDeriv S₁ S₂) :
    S₁.ValidInModel R V → S₂.ValidInModel R V := by
  induction d with
  | refl _ => exact id
  | rf Γ Δ =>
    intro h u
    simp only [KtNestedSeq.satisfies_addBwd]
    by_cases hΔ : Δ.Satisfies R V u
    · exact Or.inr hΔ
    · refine Or.inl fun w hwu ↦ ?_
      have hw := h w
      simp only [KtNestedSeq.satisfies_addFwd] at hw
      exact hw.resolve_left (fun hf ↦ hΔ (hf u hwu))
  | rp Γ Δ =>
    intro h u
    simp only [KtNestedSeq.satisfies_addFwd]
    by_cases hΔ : Δ.Satisfies R V u
    · exact Or.inr hΔ
    · refine Or.inl fun w huw ↦ ?_
      have hw := h w
      simp only [KtNestedSeq.satisfies_addBwd] at hw
      exact hw.resolve_left (fun hb ↦ hΔ (hb u huw))
  | trans _ _ ih₁ ih₂ => exact fun h ↦ ih₂ (ih₁ h)

end KtDisplayDeriv

/-- Two $\mathsf{D(Kt)}$ display sequents are *display equivalent* iff each is derivable from the
other using only the residuation display rules `(rf)` and `(rp)`. -/
def KtDisplayEquiv {P : Type u} (S₁ S₂ : KtNestedSeq P) : Prop :=
  Nonempty (KtDisplayDeriv S₁ S₂) ∧ Nonempty (KtDisplayDeriv S₂ S₁)

namespace KtDisplayEquiv

/-- Characterization of $\mathsf{D(Kt)}$ display equivalence. -/
lemma iff_nonempty {P : Type u} {S₁ S₂ : KtNestedSeq P} :
    KtDisplayEquiv S₁ S₂ ↔ Nonempty (KtDisplayDeriv S₁ S₂) ∧ Nonempty (KtDisplayDeriv S₂ S₁) :=
  Iff.rfl

/-- Construct display equivalence from a single display derivation (by invertibility). -/
lemma of_ktDisplayDeriv {P : Type u} {S₁ S₂ : KtNestedSeq P} (d : KtDisplayDeriv S₁ S₂) :
    KtDisplayEquiv S₁ S₂ := ⟨⟨d⟩, ⟨d.symm⟩⟩

/-- Reflexivity of display equivalence. -/
lemma refl {P : Type u} (S : KtNestedSeq P) : KtDisplayEquiv S S :=
  of_ktDisplayDeriv (.refl S)

/-- Symmetry of display equivalence. -/
lemma symm {P : Type u} {S₁ S₂ : KtNestedSeq P} (h : KtDisplayEquiv S₁ S₂) :
    KtDisplayEquiv S₂ S₁ := ⟨h.2, h.1⟩

/-- Transitivity of display equivalence. -/
lemma trans {P : Type u} {S₁ S₂ S₃ : KtNestedSeq P}
    (h₁ : KtDisplayEquiv S₁ S₂) (h₂ : KtDisplayEquiv S₂ S₃) :
    KtDisplayEquiv S₁ S₃ :=
  ⟨⟨h₁.1.some.trans h₂.1.some⟩, ⟨h₂.2.some.trans h₁.2.some⟩⟩

/-- Forward residuation pair $(\Gamma, \circ[\Delta])$ and $(\bullet[\Gamma], \Delta)$ are
display equivalent. -/
lemma rf {P : Type u} (Γ Δ : KtNestedSeq P) : KtDisplayEquiv (Γ.addFwd Δ) (Δ.addBwd Γ) :=
  of_ktDisplayDeriv (.rf Γ Δ)

/-- Past residuation pair $(\Gamma, \bullet[\Delta])$ and $(\circ[\Gamma], \Delta)$ are
display equivalent. -/
lemma rp {P : Type u} (Γ Δ : KtNestedSeq P) : KtDisplayEquiv (Γ.addBwd Δ) (Δ.addFwd Γ) :=
  of_ktDisplayDeriv (.rp Γ Δ)

/-- Transport a $\mathsf{D(Kt)}$ derivation along a display equivalence. -/
noncomputable def toDKtDeriv {P : Type u} {S₁ S₂ : KtNestedSeq P}
    (h : KtDisplayEquiv S₁ S₂) (d : DKtDeriv S₁) : DKtDeriv S₂ :=
  h.1.some.toDKtDeriv d

/-- Display-equivalent sequents have the same Kripke model validity. -/
theorem validInModel_iff {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {S₁ S₂ : KtNestedSeq P} (h : KtDisplayEquiv S₁ S₂) :
    S₁.ValidInModel R V ↔ S₂.ValidInModel R V :=
  ⟨h.1.some.sound, h.2.some.sound⟩

end KtDisplayEquiv

namespace DKtDeriv

/-- Transport a $\mathsf{D(Kt)}$ derivation along a display equivalence. -/
noncomputable def ofKtDisplayEquiv {P : Type u} {S₁ S₂ : KtNestedSeq P}
    (h : KtDisplayEquiv S₁ S₂) (d : DKtDeriv S₁) : DKtDeriv S₂ :=
  h.toDKtDeriv d

/-- Soundness of $\mathsf{D(Kt)}$ with respect to Kripke models. -/
theorem sound {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {S : KtNestedSeq P} (d : DKtDeriv S) : S.ValidInModel R V := by
  induction d with
  | id Γ p =>
    intro w
    simp only [KtNestedSeq.satisfies_addForm, KtFormula.satisfies_negAtom,
      KtFormula.satisfies_posAtom]
    by_cases hp : w ∈ V p
    · exact Or.inr (Or.inl hp)
    · exact Or.inl hp
  | or Γ A B _ ih =>
    intro w
    have hw := ih w
    simp only [KtNestedSeq.satisfies_addForm, KtFormula.satisfies_or] at hw ⊢
    tauto
  | and Γ A B _ _ ih₁ ih₂ =>
    intro w
    have h1 := ih₁ w
    have h2 := ih₂ w
    simp only [KtNestedSeq.satisfies_addForm, KtFormula.satisfies_and] at h1 h2 ⊢
    tauto
  | box Γ A _ ih =>
    intro w
    simpa only [KtNestedSeq.satisfies_addFwd, KtNestedSeq.satisfies_ofFormula,
      KtNestedSeq.satisfies_addForm, KtFormula.satisfies_box] using ih w
  | pastBox Γ A _ ih =>
    intro w
    simpa only [KtNestedSeq.satisfies_addBwd, KtNestedSeq.satisfies_ofFormula,
      KtNestedSeq.satisfies_addForm, KtFormula.satisfies_pastBox] using ih w
  | dia Γ Δ A _ ih =>
    intro w
    have hw := ih w
    simp only [KtNestedSeq.satisfies_addFwd, KtNestedSeq.satisfies_addForm,
      KtFormula.satisfies_dia] at hw ⊢
    rcases hw with hfwd | hdia | hΓ
    · by_cases hex : ∃ u : W, (w, u) ∈ R ∧ KtFormula.Satisfies R V u A
      · exact Or.inr (Or.inl hex)
      · refine Or.inl fun u hwu ↦ ?_
        rcases hfwd u hwu with hA | hΔ
        · exact absurd ⟨u, hwu, hA⟩ hex
        · exact hΔ
    · exact Or.inr (Or.inl hdia)
    · exact Or.inr (Or.inr hΓ)
  | pastDia Γ Δ A _ ih =>
    intro w
    have hw := ih w
    simp only [KtNestedSeq.satisfies_addBwd, KtNestedSeq.satisfies_addForm,
      KtFormula.satisfies_pastDia] at hw ⊢
    rcases hw with hbwd | hdia | hΓ
    · by_cases hex : ∃ u : W, (u, w) ∈ R ∧ KtFormula.Satisfies R V u A
      · exact Or.inr (Or.inl hex)
      · refine Or.inl fun u huw ↦ ?_
        rcases hbwd u huw with hA | hΔ
        · exact absurd ⟨u, huw, hA⟩ hex
        · exact hΔ
    · exact Or.inr (Or.inl hdia)
    · exact Or.inr (Or.inr hΓ)
  | rf Γ Δ _ ih => exact (KtDisplayDeriv.rf Γ Δ).sound ih
  | rp Γ Δ _ ih => exact (KtDisplayDeriv.rp Γ Δ).sound ih

/-- Every formula derivable in $\mathsf{D(Kt)}$ is $\mathsf{Kt}$-valid. -/
theorem sound_formula {P : Type u} {A : KtFormula P} (d : DKtDeriv (.ofFormula A)) :
    KtFormula.IsKtValid.{u, w} A :=
  fun _ _ R V ↦ (KtNestedSeq.validInModel_ofFormula_iff).mp (d.sound (R := R) (V := V))

end DKtDeriv

end DisplayCalculus

/-! ### Section 2.7: Labeled Sequents and Calculus $\mathsf{L(Kt)}$ -/

section LabeledCalculus

/-- One-sided labeled sequent $\mathcal{R} \Rightarrow \Gamma$ for $\mathsf{Kt}$, consisting of
a multiset `rel` of relational atoms $wRu$ and a multiset `forms` of labeled formulas $w : A$. -/
@[ext]
structure LKtSeq (P : Type u) (L : Type v) : Type (max u v) where
  /-- Multiset of relational atoms $wRu$. -/
  rel : Multiset (L × L)
  /-- Multiset of labeled formulas $w : A$. -/
  forms : Multiset (L × KtFormula P)

namespace LKtSeq

/-- Sequent composition $\Lambda_1 \odot \Lambda_2$ combining relational atoms and labeled
formulas. -/
@[expose] def seqComp {P : Type u} {L : Type v} (Λ₁ Λ₂ : LKtSeq P L) : LKtSeq P L :=
  ⟨Λ₁.rel + Λ₂.rel, Λ₁.forms + Λ₂.forms⟩

@[simp] lemma seqComp_rel {P : Type u} {L : Type v} (Λ₁ Λ₂ : LKtSeq P L) :
    (seqComp Λ₁ Λ₂).rel = Λ₁.rel + Λ₂.rel := by rfl

@[simp] lemma seqComp_forms {P : Type u} {L : Type v} (Λ₁ Λ₂ : LKtSeq P L) :
    (seqComp Λ₁ Λ₂).forms = Λ₁.forms + Λ₂.forms := by rfl

/-- Sequent composition is commutative. -/
lemma seqComp_comm {P : Type u} {L : Type v} (Λ₁ Λ₂ : LKtSeq P L) :
    seqComp Λ₁ Λ₂ = seqComp Λ₂ Λ₁ := by
  ext <;> simp [Multiset.add_comm]

/-- Sequent composition is associative. -/
lemma seqComp_assoc {P : Type u} {L : Type v} (Λ₁ Λ₂ Λ₃ : LKtSeq P L) :
    seqComp (seqComp Λ₁ Λ₂) Λ₃ = seqComp Λ₁ (seqComp Λ₂ Λ₃) := by
  ext <;> simp [Multiset.add_assoc]

/-- Finite set of all labels occurring in relational atoms `Λ.rel`. -/
@[expose] noncomputable def relLabels {P : Type u} {L : Type v} (Λ : LKtSeq P L) : Finset L :=
  have := Classical.decEq L
  Λ.rel.toFinset.image Prod.fst ∪ Λ.rel.toFinset.image Prod.snd

/-- Membership in `relLabels` holds iff the label occurs as an endpoint of some relational atom. -/
@[simp]
theorem mem_relLabels_iff {P : Type u} {L : Type v} {Λ : LKtSeq P L} {w : L} :
    w ∈ Λ.relLabels ↔ ∃ u : L, (w, u) ∈ Λ.rel ∨ (u, w) ∈ Λ.rel := by
  classical
  simp only [relLabels, Finset.mem_union, Finset.mem_image, Multiset.mem_toFinset, Prod.exists]
  constructor
  · rintro (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · exact ⟨b, Or.inl hab⟩
    · exact ⟨a, Or.inr hab⟩
  · rintro ⟨u, hwu | huw⟩
    · exact Or.inl ⟨w, u, hwu, rfl⟩
    · exact Or.inr ⟨u, w, huw, rfl⟩

/-- `Λ.relLabels` is empty iff `Λ.rel = 0`. -/
@[simp]
lemma relLabels_eq_empty_iff {P : Type u} {L : Type v} {Λ : LKtSeq P L} :
    Λ.relLabels = ∅ ↔ Λ.rel = 0 := by
  constructor
  · intro h
    rw [Multiset.eq_zero_iff_forall_notMem]
    rintro ⟨a, b⟩ hab
    have ha : a ∈ Λ.relLabels := mem_relLabels_iff.mpr ⟨b, Or.inl hab⟩
    rw [h] at ha
    exact Finset.notMem_empty a ha
  · intro h
    ext w
    simp [h]

/-- Predicate expressing that label `w` occurs in some relational atom or labeled formula of
`Λ`. -/
def OccursIn {P : Type u} {L : Type v} (Λ : LKtSeq P L) (w : L) : Prop :=
  (∃ u : L, (w, u) ∈ Λ.rel ∨ (u, w) ∈ Λ.rel) ∨ ∃ A : KtFormula P, (w, A) ∈ Λ.forms

/-- Definitional characterization of `LKtSeq.OccursIn`. -/
lemma occursIn_iff {P : Type u} {L : Type v} {Λ : LKtSeq P L} {w : L} :
    Λ.OccursIn w ↔
      (∃ u : L, (w, u) ∈ Λ.rel ∨ (u, w) ∈ Λ.rel) ∨ ∃ A : KtFormula P, (w, A) ∈ Λ.forms :=
  Iff.rfl

/-- Finite set of all labels occurring in `Λ` (in either `Λ.rel` or `Λ.forms`). -/
noncomputable def activeLabels {P : Type u} {L : Type v} (Λ : LKtSeq P L) : Finset L :=
  have := Classical.decEq L
  have := Classical.decEq (KtFormula P)
  Λ.relLabels ∪ Λ.forms.toFinset.image Prod.fst

/-- Membership in `activeLabels` coincides with `OccursIn`. -/
@[simp]
theorem mem_activeLabels_iff {P : Type u} {L : Type v} {Λ : LKtSeq P L} {w : L} :
    w ∈ Λ.activeLabels ↔ Λ.OccursIn w := by
  classical
  simp only [activeLabels, OccursIn, Finset.mem_union, mem_relLabels_iff, Finset.mem_image,
    Multiset.mem_toFinset, Prod.exists]
  constructor
  · rintro (h | ⟨a, A, haA, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨A, haA⟩
  · rintro (h | ⟨A, hwA⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, A, hwA, rfl⟩

/-- Every label occurring in `Λ.rel` is an active label of `Λ`. -/
lemma relLabels_subset_activeLabels {P : Type u} {L : Type v} (Λ : LKtSeq P L) :
    Λ.relLabels ⊆ Λ.activeLabels := by
  intro w hw
  rw [mem_activeLabels_iff]
  exact Or.inl (mem_relLabels_iff.mp hw)

/-- The source of a relational atom in `Λ.rel` is an active label of `Λ`. -/
lemma mem_activeLabels_of_mem_rel_left {P : Type u} {L : Type v} {Λ : LKtSeq P L}
    {w u : L} (h : (w, u) ∈ Λ.rel) : w ∈ Λ.activeLabels :=
  mem_activeLabels_iff.mpr (Or.inl ⟨u, Or.inl h⟩)

/-- The target of a relational atom in `Λ.rel` is an active label of `Λ`. -/
lemma mem_activeLabels_of_mem_rel_right {P : Type u} {L : Type v} {Λ : LKtSeq P L}
    {w u : L} (h : (w, u) ∈ Λ.rel) : u ∈ Λ.activeLabels :=
  mem_activeLabels_iff.mpr (Or.inl ⟨w, Or.inr h⟩)

/-- The label of a formula in `Λ.forms` is an active label of `Λ`. -/
lemma mem_activeLabels_of_mem_forms {P : Type u} {L : Type v} {Λ : LKtSeq P L}
    {w : L} {A : KtFormula P} (h : (w, A) ∈ Λ.forms) : w ∈ Λ.activeLabels :=
  mem_activeLabels_iff.mpr (Or.inr ⟨A, h⟩)

@[simp]
lemma activeLabels_zero_singleton {P : Type u} {L : Type v} (w : L) (A : KtFormula P) :
    (⟨0, {(w, A)}⟩ : LKtSeq P L).activeLabels = {w} := by
  ext x
  simp [OccursIn]

/-- Multiset $\Gamma \restriction w$ of all formulas in `Λ.forms` annotated with label `w`. -/
@[expose] noncomputable def formsAt {P : Type u} {L : Type v} (Λ : LKtSeq P L) (w : L) :
    Multiset (KtFormula P) :=
  have := Classical.decEq L
  (Λ.forms.filter fun p ↦ p.1 = w).map Prod.snd

/-- Definitional expansion of `LKtSeq.formsAt`. -/
lemma formsAt_def {P : Type u} {L : Type v} (Λ : LKtSeq P L) (w : L) :
    have := Classical.decEq L
    Λ.formsAt w = (Λ.forms.filter fun p ↦ p.1 = w).map Prod.snd := by rfl

@[simp]
lemma formsAt_mk_zero {P : Type u} {L : Type v} (R : Multiset (L × L)) (w : L) :
    (⟨R, 0⟩ : LKtSeq P L).formsAt w = 0 := by
  simp [formsAt]

@[simp]
lemma formsAt_cons_self {P : Type u} {L : Type v} (R : Multiset (L × L))
    (Γ : Multiset (L × KtFormula P)) (w : L) (A : KtFormula P) :
    (⟨R, (w, A) ::ₘ Γ⟩ : LKtSeq P L).formsAt w = A ::ₘ (⟨R, Γ⟩ : LKtSeq P L).formsAt w := by
  classical
  simp [formsAt]

/-- Prepending a formula at a distinct label leaves `formsAt w` unchanged. -/
lemma formsAt_cons_of_ne {P : Type u} {L : Type v} (R : Multiset (L × L))
    (Γ : Multiset (L × KtFormula P)) {u w : L} (hne : u ≠ w) (A : KtFormula P) :
    (⟨R, (u, A) ::ₘ Γ⟩ : LKtSeq P L).formsAt w = (⟨R, Γ⟩ : LKtSeq P L).formsAt w := by
  classical
  simp [formsAt, hne]

@[simp]
lemma formsAt_singleton_self {P : Type u} {L : Type v} (R : Multiset (L × L))
    (w : L) (A : KtFormula P) :
    (⟨R, {(w, A)}⟩ : LKtSeq P L).formsAt w = {A} := by
  simpa using formsAt_cons_self R 0 w A

/-- A singleton labeled formula at a distinct label yields empty `formsAt w`. -/
lemma formsAt_singleton_of_ne {P : Type u} {L : Type v} (R : Multiset (L × L))
    {u w : L} (hne : u ≠ w) (A : KtFormula P) :
    (⟨R, {(u, A)}⟩ : LKtSeq P L).formsAt w = 0 := by
  simpa using formsAt_cons_of_ne R 0 hne A

@[simp]
lemma formsAt_add {P : Type u} {L : Type v} (R : Multiset (L × L))
    (Γ₁ Γ₂ : Multiset (L × KtFormula P)) (w : L) :
    (⟨R, Γ₁ + Γ₂⟩ : LKtSeq P L).formsAt w =
      (⟨R, Γ₁⟩ : LKtSeq P L).formsAt w + (⟨R, Γ₂⟩ : LKtSeq P L).formsAt w := by
  classical
  simp [formsAt]

/-- `formsAt` does not depend on the relational component `rel`. -/
lemma formsAt_rel_indep {P : Type u} {L : Type v} (R₁ R₂ : Multiset (L × L))
    (Γ : Multiset (L × KtFormula P)) (w : L) :
    (⟨R₁, Γ⟩ : LKtSeq P L).formsAt w = (⟨R₂, Γ⟩ : LKtSeq P L).formsAt w := by rfl

@[simp]
lemma mem_formsAt_iff {P : Type u} {L : Type v} {Λ : LKtSeq P L} {w : L} {A : KtFormula P} :
    A ∈ Λ.formsAt w ↔ (w, A) ∈ Λ.forms := by
  classical
  simp only [formsAt, Multiset.mem_map, Multiset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, B, ⟨hab, rfl⟩, rfl⟩; exact hab
  · intro h; exact ⟨w, A, ⟨h, rfl⟩, rfl⟩

/-- If no formula in `Λ.forms` is labeled with `w`, then `Λ.formsAt w = 0`. -/
lemma formsAt_eq_zero_of_forall_ne {P : Type u} {L : Type v} {Λ : LKtSeq P L} {w : L}
    (h : ∀ lf ∈ Λ.forms, lf.1 ≠ w) : Λ.formsAt w = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro A hA
  exact h (w, A) (mem_formsAt_iff.mp hA) rfl

/-- Filtering `Λ.forms` by a predicate depending only on the label commutes with `formsAt`. -/
lemma formsAt_filter_fst {P : Type u} {L : Type v} (R : Multiset (L × L))
    (Γ : Multiset (L × KtFormula P)) (p : L → Prop) [DecidablePred p] (w : L) :
    (⟨R, Γ.filter fun lf ↦ p lf.1⟩ : LKtSeq P L).formsAt w =
      if p w then (⟨R, Γ⟩ : LKtSeq P L).formsAt w else 0 := by
  classical
  split_ifs with hp
  · simp only [formsAt, Multiset.filter_filter]
    congr 1
    refine Multiset.filter_congr fun lf _ ↦ ?_
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hp⟩⟩
  · refine formsAt_eq_zero_of_forall_ne fun lf hlf heq ↦ ?_
    exact hp (heq ▸ (Multiset.mem_filter.mp hlf).2)

/-- If `w` is not an active label of `Λ`, then `Λ.formsAt w = 0`. -/
lemma formsAt_eq_zero_of_notMem_activeLabels {P : Type u} {L : Type v} {Λ : LKtSeq P L} {w : L}
    (h : w ∉ Λ.activeLabels) : Λ.formsAt w = 0 :=
  formsAt_eq_zero_of_forall_ne fun ⟨a, A⟩ hlf heq ↦ by
    subst heq
    exact h (mem_activeLabels_of_mem_forms hlf)

/-- Kripke satisfaction of a labeled sequent under an assignment `ι : L → W`: if `ι` maps
every relational atom in `Λ.rel` into `R`, then some labeled formula `(w, A) ∈ Λ.forms` holds
at `ι w`. -/
def Satisfies {P : Type u} {L : Type v} {W : Type w}
    (R : SetRel W W) (V : P → Set W) (ι : L → W) (Λ : LKtSeq P L) : Prop :=
  (∀ e ∈ Λ.rel, (ι e.1, ι e.2) ∈ R) → ∃ lf ∈ Λ.forms, KtFormula.Satisfies R V (ι lf.1) lf.2

/-- Characterization of labeled sequent satisfaction. -/
lemma satisfies_iff {P : Type u} {L : Type v} {W : Type w}
    {R : SetRel W W} {V : P → Set W} {ι : L → W} {Λ : LKtSeq P L} :
    Λ.Satisfies R V ι ↔
      ((∀ e ∈ Λ.rel, (ι e.1, ι e.2) ∈ R) →
        ∃ lf ∈ Λ.forms, KtFormula.Satisfies R V (ι lf.1) lf.2) := Iff.rfl

/-- A labeled sequent is valid in a Kripke model $(W, R, V)$ iff it is satisfied under every
label assignment `ι : L → W`. -/
def ValidInModel {P : Type u} {L : Type v} {W : Type w}
    (R : SetRel W W) (V : P → Set W) (Λ : LKtSeq P L) : Prop :=
  ∀ ι : L → W, Λ.Satisfies R V ι

/-- Characterization of model validity for labeled sequents. -/
lemma validInModel_iff {P : Type u} {L : Type v} {W : Type w}
    {R : SetRel W W} {V : P → Set W} {Λ : LKtSeq P L} :
    Λ.ValidInModel R V ↔ ∀ ι : L → W, Λ.Satisfies R V ι := Iff.rfl

@[simp]
theorem validInModel_singleton_iff {P : Type u} {L : Type v} {W : Type w}
    {R : SetRel W W} {V : P → Set W} {w : L} {A : KtFormula P} :
    (⟨0, {(w, A)}⟩ : LKtSeq P L).ValidInModel R V ↔ KtFormula.ValidInModel R V A := by
  constructor
  · intro h v
    obtain ⟨lf, hlf, hsat⟩ := h (fun _ ↦ v) (by simp)
    rw [Multiset.mem_singleton] at hlf
    subst hlf
    exact hsat
  · intro h ι _
    exact ⟨(w, A), Multiset.mem_singleton_self _, h (ι w)⟩

end LKtSeq

/-- Derivations in the labeled sequent calculus $\mathsf{L(Kt)}$ (Section 2.7 of Lyon et al.,
Figure `fig:labeled-calculus-K`). The rules `(□)` and `(■)` enforce the freshness side condition
that the introduced label `u` does not occur in the conclusion. -/
inductive LKtDeriv {P : Type u} {L : Type v} : LKtSeq P L → Type (max u v) where
  /-- Axiom `(id)`: $\mathcal{R} \Rightarrow w : p, w : \neg p, \Gamma$. -/
  | id (R : Multiset (L × L)) (Γ : Multiset (L × KtFormula P)) (w : L) (p : P) :
      LKtDeriv ⟨R, (w, .posAtom p) ::ₘ (w, .negAtom p) ::ₘ Γ⟩
  /-- Disjunction rule `(∨)`. -/
  | or (R : Multiset (L × L)) (Γ : Multiset (L × KtFormula P)) (w : L) (A B : KtFormula P) :
      LKtDeriv ⟨R, (w, A) ::ₘ (w, B) ::ₘ Γ⟩ →
      LKtDeriv ⟨R, (w, .or A B) ::ₘ Γ⟩
  /-- Conjunction rule `(∧)`. -/
  | and (R : Multiset (L × L)) (Γ : Multiset (L × KtFormula P)) (w : L) (A B : KtFormula P) :
      LKtDeriv ⟨R, (w, A) ::ₘ Γ⟩ →
      LKtDeriv ⟨R, (w, B) ::ₘ Γ⟩ →
      LKtDeriv ⟨R, (w, .and A B) ::ₘ Γ⟩
  /-- Future diamond rule `(◇)`. -/
  | dia (R : Multiset (L × L)) (Γ : Multiset (L × KtFormula P)) (w u : L) (A : KtFormula P) :
      LKtDeriv ⟨(w, u) ::ₘ R, (w, .dia A) ::ₘ (u, A) ::ₘ Γ⟩ →
      LKtDeriv ⟨(w, u) ::ₘ R, (w, .dia A) ::ₘ Γ⟩
  /-- Past diamond rule `(◆)`. -/
  | pastDia (R : Multiset (L × L)) (Γ : Multiset (L × KtFormula P)) (w u : L) (A : KtFormula P) :
      LKtDeriv ⟨(u, w) ::ₘ R, (w, .pastDia A) ::ₘ (u, A) ::ₘ Γ⟩ →
      LKtDeriv ⟨(u, w) ::ₘ R, (w, .pastDia A) ::ₘ Γ⟩
  /-- Future box rule `(□)` with freshness side condition `u ∉ activeLabels` of conclusion. -/
  | box (R : Multiset (L × L)) (Γ : Multiset (L × KtFormula P)) (w u : L) (A : KtFormula P)
      (hfresh : u ∉ (⟨R, (w, .box A) ::ₘ Γ⟩ : LKtSeq P L).activeLabels) :
      LKtDeriv ⟨(w, u) ::ₘ R, (u, A) ::ₘ Γ⟩ →
      LKtDeriv ⟨R, (w, .box A) ::ₘ Γ⟩
  /-- Past box rule `(■)` with freshness side condition `u ∉ activeLabels` of conclusion. -/
  | pastBox (R : Multiset (L × L)) (Γ : Multiset (L × KtFormula P)) (w u : L) (A : KtFormula P)
      (hfresh : u ∉ (⟨R, (w, .pastBox A) ::ₘ Γ⟩ : LKtSeq P L).activeLabels) :
      LKtDeriv ⟨(u, w) ::ₘ R, (u, A) ::ₘ Γ⟩ →
      LKtDeriv ⟨R, (w, .pastBox A) ::ₘ Γ⟩

namespace LKtDeriv

/-- Soundness of $\mathsf{L(Kt)}$ with respect to Kripke models. -/
theorem sound {P : Type u} {L : Type v} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {Λ : LKtSeq P L} (d : LKtDeriv Λ) : Λ.ValidInModel R V := by
  classical
  induction d with
  | id Rseq Γ w p =>
    intro ι _
    by_cases hp : ι w ∈ V p
    · exact ⟨(w, .posAtom p), Multiset.mem_cons_self _ _, hp⟩
    · exact ⟨(w, .negAtom p), Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), hp⟩
  | or Rseq Γ w A B _ ih =>
    intro ι hR
    obtain ⟨lf, hlf, hsat⟩ := ih ι hR
    simp only [Multiset.mem_cons] at hlf
    rcases hlf with rfl | rfl | hΓ
    · exact ⟨(w, .or A B), Multiset.mem_cons_self _ _, Or.inl hsat⟩
    · exact ⟨(w, .or A B), Multiset.mem_cons_self _ _, Or.inr hsat⟩
    · exact ⟨lf, Multiset.mem_cons_of_mem hΓ, hsat⟩
  | and Rseq Γ w A B _ _ ih₁ ih₂ =>
    intro ι hR
    obtain ⟨lf₁, hlf₁, hsat₁⟩ := ih₁ ι hR
    simp only [Multiset.mem_cons] at hlf₁
    rcases hlf₁ with rfl | hΓ₁
    · obtain ⟨lf₂, hlf₂, hsat₂⟩ := ih₂ ι hR
      simp only [Multiset.mem_cons] at hlf₂
      rcases hlf₂ with rfl | hΓ₂
      · exact ⟨(w, .and A B), Multiset.mem_cons_self _ _, ⟨hsat₁, hsat₂⟩⟩
      · exact ⟨lf₂, Multiset.mem_cons_of_mem hΓ₂, hsat₂⟩
    · exact ⟨lf₁, Multiset.mem_cons_of_mem hΓ₁, hsat₁⟩
  | dia Rseq Γ w u A _ ih =>
    intro ι hR
    obtain ⟨lf, hlf, hsat⟩ := ih ι hR
    simp only [Multiset.mem_cons] at hlf
    rcases hlf with rfl | rfl | hΓ
    · exact ⟨(w, .dia A), Multiset.mem_cons_self _ _, hsat⟩
    · exact ⟨(w, .dia A), Multiset.mem_cons_self _ _,
        ⟨ι u, hR (w, u) (Multiset.mem_cons_self _ _), hsat⟩⟩
    · exact ⟨lf, Multiset.mem_cons_of_mem hΓ, hsat⟩
  | pastDia Rseq Γ w u A _ ih =>
    intro ι hR
    obtain ⟨lf, hlf, hsat⟩ := ih ι hR
    simp only [Multiset.mem_cons] at hlf
    rcases hlf with rfl | rfl | hΓ
    · exact ⟨(w, .pastDia A), Multiset.mem_cons_self _ _, hsat⟩
    · exact ⟨(w, .pastDia A), Multiset.mem_cons_self _ _,
        ⟨ι u, hR (u, w) (Multiset.mem_cons_self _ _), hsat⟩⟩
    · exact ⟨lf, Multiset.mem_cons_of_mem hΓ, hsat⟩
  | box Rseq Γ w u A hfresh _ ih =>
    intro ι hR
    by_cases hΓ : ∃ lf ∈ Γ, KtFormula.Satisfies R V (ι lf.1) lf.2
    · obtain ⟨lf, hlf, hsat⟩ := hΓ
      exact ⟨lf, Multiset.mem_cons_of_mem hlf, hsat⟩
    · refine ⟨(w, .box A), Multiset.mem_cons_self _ _, fun v hvw ↦ ?_⟩
      have huw : u ≠ w := fun h ↦ by
        subst h
        exact hfresh (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _))
      let ι' : L → W := Function.update ι u v
      have hR' : ∀ e ∈ (w, u) ::ₘ Rseq, (ι' e.1, ι' e.2) ∈ R := by
        intro e he
        rw [Multiset.mem_cons] at he
        rcases he with rfl | heR
        · simpa [ι', Function.update, huw.symm] using hvw
        · have he1 : e.1 ≠ u := fun h ↦
            hfresh (h ▸ LKtSeq.mem_activeLabels_of_mem_rel_left heR)
          have he2 : e.2 ≠ u := fun h ↦
            hfresh (h ▸ LKtSeq.mem_activeLabels_of_mem_rel_right heR)
          simpa [ι', Function.update, he1, he2] using hR e heR
      obtain ⟨lf, hlf, hsat⟩ := ih ι' hR'
      rw [Multiset.mem_cons] at hlf
      rcases hlf with rfl | hlfΓ
      · simpa [ι', Function.update] using hsat
      · have hne : lf.1 ≠ u := fun h ↦
          hfresh (h ▸ LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_of_mem hlfΓ))
        simp only [ι', Function.update, hne, ↓reduceDIte] at hsat
        exact absurd ⟨lf, hlfΓ, hsat⟩ hΓ
  | pastBox Rseq Γ w u A hfresh _ ih =>
    intro ι hR
    by_cases hΓ : ∃ lf ∈ Γ, KtFormula.Satisfies R V (ι lf.1) lf.2
    · obtain ⟨lf, hlf, hsat⟩ := hΓ
      exact ⟨lf, Multiset.mem_cons_of_mem hlf, hsat⟩
    · refine ⟨(w, .pastBox A), Multiset.mem_cons_self _ _, fun v hvw ↦ ?_⟩
      have huw : u ≠ w := fun h ↦ by
        subst h
        exact hfresh (LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_self _ _))
      let ι' : L → W := Function.update ι u v
      have hR' : ∀ e ∈ (u, w) ::ₘ Rseq, (ι' e.1, ι' e.2) ∈ R := by
        intro e he
        rw [Multiset.mem_cons] at he
        rcases he with rfl | heR
        · simpa [ι', Function.update, huw.symm] using hvw
        · have he1 : e.1 ≠ u := fun h ↦
            hfresh (h ▸ LKtSeq.mem_activeLabels_of_mem_rel_left heR)
          have he2 : e.2 ≠ u := fun h ↦
            hfresh (h ▸ LKtSeq.mem_activeLabels_of_mem_rel_right heR)
          simpa [ι', Function.update, he1, he2] using hR e heR
      obtain ⟨lf, hlf, hsat⟩ := ih ι' hR'
      rw [Multiset.mem_cons] at hlf
      rcases hlf with rfl | hlfΓ
      · simpa [ι', Function.update] using hsat
      · have hne : lf.1 ≠ u := fun h ↦
          hfresh (h ▸ LKtSeq.mem_activeLabels_of_mem_forms (Multiset.mem_cons_of_mem hlfΓ))
        simp only [ι', Function.update, hne, ↓reduceDIte] at hsat
        exact absurd ⟨lf, hlfΓ, hsat⟩ hΓ

/-- Every formula derivable in $\mathsf{L(Kt)}$ from the singleton sequent $\emptyset \Rightarrow
w : A$ is $\mathsf{Kt}$-valid. -/
theorem sound_formula {P : Type u} {L : Type v} {w : L} {A : KtFormula P}
    (d : LKtDeriv (⟨0, {(w, A)}⟩ : LKtSeq P L)) :
    KtFormula.IsKtValid.{u, w} A :=
  fun _ _ R V ↦ (LKtSeq.validInModel_singleton_iff).mp (d.sound (R := R) (V := V))

end LKtDeriv

end LabeledCalculus

end Papers.arxiv_2312_03426
