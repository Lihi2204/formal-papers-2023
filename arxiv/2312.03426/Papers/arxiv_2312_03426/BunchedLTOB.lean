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

public import Papers.arxiv_2312_03426.BunchedGBI
import Mathlib.Data.Multiset.Filter

/-!
# Bunched Implications Logic BI: Labeled-to-Bunched Translation `LTOB`

This module formalizes the labeled-to-bunched (`LTOB`) reverse translation analysis from
`\label{sec:translating-bunches}` (`\label{def:BI-TranslationThm-LTOB}`, and the failure and
contravariance discussion following
`\label{fig:gbi-example-one}`) of Lyon et al. (`arXiv:2312.03426`), verified under standard Lean
axioms:

- The atomic label predicate `BILabel.IsAtomic` ($\mathcal{L}^0_L = L \cup \{\mathrm{m},
  \mathrm{a}, \varpi\}$) and the partition of labels into compound and atomic labels.
- Multiset additive conjunction `IsConjOf`, antecedent extraction `GBISeq.formulasAt`, and the
  inductive reverse translation relation `LTOBRel` (and sequent relation `LTOBSeqRel`)
  formalizing Definition `\label{def:BI-TranslationThm-LTOB}`.
- The worked translation `ltobRel_example` on `ltobExampleSeq` from Example
  `\label{ex:example-ltob-with-tp}`, together with uniqueness of the resulting bunch.
- Failure witnesses on `ltobFailureSeq` (the premise of `(I_{\mathfrak{a}})` in
  `\label{fig:gbi-example-one}`): root ambiguity (`ltobFailureSeq_ambiguous_root`,
  `ltobFailureSeq_nonunique`), a minimal finite acyclic non-uniqueness witness
  (`ltobRel_nonunique_example`), and self-loop non-termination (`ltobFailureSeq_has_selfLoop`,
  `not_ltobRel_selfLoop`).
- A concrete `ResourceMonoid` on `Fin 5` (`contravarianceResourceMonoid`) witnessing that
  $w_1 \otimes w_2 \sqsubseteq w$ does not imply comparability between $w$ and either $w_1$ or
  $w_2$ (`contravarianceResourceMonoid_witness`, `exists_resourceMonoid_mul_le_incomparable`).

## Main declarations

- `Papers.arxiv_2312_03426.BILabel.IsAtomic`, `Papers.arxiv_2312_03426.IsConjOf`,
  `Papers.arxiv_2312_03426.GBISeq.formulasAt`, `Papers.arxiv_2312_03426.GBISeq.NoConstraintTo`.
- `Papers.arxiv_2312_03426.LTOBRel`, `Papers.arxiv_2312_03426.LTOBSeqRel`.
- `Papers.arxiv_2312_03426.ltobExampleSeq`, `Papers.arxiv_2312_03426.ltobExampleBunch`,
  `Papers.arxiv_2312_03426.ltobRel_example`, `Papers.arxiv_2312_03426.ltobSeqRel_example`,
  `Papers.arxiv_2312_03426.ltobRel_example_unique`.
- `Papers.arxiv_2312_03426.ltobFailureSeq`,
  `Papers.arxiv_2312_03426.ltobFailureSeq_ambiguous_root`,
  `Papers.arxiv_2312_03426.ltobFailureSeq_nonunique`,
  `Papers.arxiv_2312_03426.ltobAmbiguousSeq`,
  `Papers.arxiv_2312_03426.ltobRel_nonunique_example`,
  `Papers.arxiv_2312_03426.ltobFailureSeq_has_selfLoop`,
  `Papers.arxiv_2312_03426.not_ltobRel_selfLoop`.
- `Papers.arxiv_2312_03426.contravarianceResourceMonoid`,
  `Papers.arxiv_2312_03426.contravarianceResourceMonoid_witness`,
  `Papers.arxiv_2312_03426.exists_resourceMonoid_mul_le_incomparable`.

## Source correspondence

- `main.tex`:
  `BILabel.IsAtomic`, `IsConjOf`, `GBISeq.formulasAt`, `GBISeq.NoConstraintTo`, `LTOBRel`,
  `LTOBSeqRel`.
- `main.tex`: `ltobExampleSeq`, `ltobExampleBunch`,
  `ltobRel_example`, `ltobSeqRel_example`, `ltobRel_example_unique`.
- `main.tex` (`\label{fig:gbi-example-one}` and the subsequent failure/contravariance analysis):
  `ltobFailureSeq`, `ltobFailureSeq_ambiguous_root`, `ltobFailureSeq_nonunique`,
  `ltobAmbiguousSeq`, `ltobRel_nonunique_example`, `ltobFailureSeq_has_selfLoop`,
  `not_ltobRel_selfLoop`, `contravarianceResourceMonoid`,
  `contravarianceResourceMonoid_witness`, `exists_resourceMonoid_mul_le_incomparable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03426

universe u v w

/-! ### Atomic Labels ($\mathcal{L}^0_L = L \cup \{\mathrm{m}, \mathrm{a}, \varpi\}$) -/

section AtomicLabels

variable {L : Type v}

/-- Atomic label predicate $\ell \in \mathcal{L}^0_L = L \cup \{\mathrm{m}, \mathrm{a}, \varpi\}$
characterizing label letters and the three label units, coinciding with `BILabel.isAtomic`. -/
def BILabel.IsAtomic (ℓ : BILabel L) : Prop :=
  ℓ.isAtomic

/-- `BILabel.IsAtomic` agrees definitionally with `BILabel.isAtomic`. -/
@[simp]
theorem BILabel.isAtomic_iff_isAtomic (ℓ : BILabel L) :
    ℓ.IsAtomic ↔ ℓ.isAtomic := by
  rfl

/-- Constructor characterization of atomic labels $\ell \in \mathcal{L}^0_L$. -/
theorem BILabel.isAtomic_iff (ℓ : BILabel L) :
    ℓ.IsAtomic ↔ (∃ l, ℓ = .letter l) ∨ ℓ = .mUnit ∨ ℓ = .aUnit ∨ ℓ = .bot := by
  cases ℓ <;> simp

/-- Every label is either a multiplicative application, an additive application, or atomic. -/
theorem BILabel.cases_compound_or_atomic (ℓ : BILabel L) :
    (∃ ℓ₁ ℓ₂, ℓ = .mApp ℓ₁ ℓ₂) ∨ (∃ ℓ₁ ℓ₂, ℓ = .aApp ℓ₁ ℓ₂) ∨ ℓ.IsAtomic := by
  cases ℓ <;> simp

end AtomicLabels

/-! ### Additive Conjunction of Antecedent Formulas and `LTOBRel` -/

section LTOBRelation

variable {P : Type u} {L : Type v}

/-- Permutation-invariant additive conjunction $\bigwedge M$ of a multiset `M` of `BI` formulas,
with $\bigwedge \varnothing = \top_{\mathfrak{a}}$ and $\bigwedge \{A\} = A$. -/
inductive IsConjOf : Multiset (BIFormula P) → BIFormula P → Prop where
  /-- Empty conjunction $\bigwedge \varnothing = \top_{\mathfrak{a}}$. -/
  | empty : IsConjOf 0 .aTop
  /-- Singleton conjunction $\bigwedge \{A\} = A$. -/
  | single (A : BIFormula P) : IsConjOf {A} A
  /-- Conjunction step $\bigwedge (A ::ₘ M) = A \land \bigwedge M$ for nonempty `M`. -/
  | cons {A B : BIFormula P} {M : Multiset (BIFormula P)} (hM : M ≠ 0) :
      IsConjOf M B → IsConjOf (A ::ₘ M) (.aAnd A B)

/-- The only additive conjunction of the empty multiset is $\top_{\mathfrak{a}}$. -/
@[simp]
theorem isConjOf_zero_iff {A : BIFormula P} :
    IsConjOf (0 : Multiset (BIFormula P)) A ↔ A = .aTop := by
  constructor
  · intro h
    generalize hM : (0 : Multiset (BIFormula P)) = M at h
    cases h with
    | empty => rfl
    | single => exact absurd hM.symm (Multiset.singleton_ne_zero A)
    | @cons _ _ _ _ _ => exact absurd hM.symm Multiset.cons_ne_zero
  · rintro rfl
    exact .empty

/-- The only additive conjunction of a singleton multiset `{B}` is `B`. -/
@[simp]
theorem isConjOf_singleton_iff {B A : BIFormula P} :
    IsConjOf ({B} : Multiset (BIFormula P)) A ↔ A = B := by
  constructor
  · intro h
    generalize hM : ({B} : Multiset (BIFormula P)) = M at h
    cases h with
    | empty => exact absurd hM (Multiset.singleton_ne_zero B)
    | single => exact (Multiset.singleton_inj.mp hM).symm
    | @cons A' C M' hM' _ =>
      have hcard := congrArg Multiset.card hM
      simp only [Multiset.card_singleton, Multiset.card_cons] at hcard
      have hM0 : M' = 0 := Multiset.card_eq_zero.mp (by omega)
      exact absurd hM0 hM'
  · rintro rfl
    exact .single A

/-- Every finite multiset of `BI` formulas admits an additive conjunction. -/
theorem exists_isConjOf (M : Multiset (BIFormula P)) : ∃ A, IsConjOf M A := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨.aTop, .empty⟩
  | cons A M ih =>
    by_cases hM : M = 0
    · subst hM
      exact ⟨A, .single A⟩
    · obtain ⟨B, hB⟩ := ih
      exact ⟨.aAnd A B, .cons hM hB⟩

/-- Any representative of `IsConjOf M` has the same forcing semantics as the conjunction of all
formulas in `M` in every resource monoid model. -/
theorem IsConjOf.forces_iff {W : Type w} (M_rm : ResourceMonoid W)
    (I : ResourceInterp P M_rm) (w : W) {M : Multiset (BIFormula P)} {A : BIFormula P}
    (h : IsConjOf M A) :
    BIFormula.Forces M_rm I w A ↔ ∀ B ∈ M, BIFormula.Forces M_rm I w B := by
  induction h with
  | empty =>
    simp [M_rm.zero_le]
  | single A =>
    simp
  | @cons A B M _ _ ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp, ← ih]
    constructor
    · rintro ⟨u, v, huv, hA, hB⟩
      exact ⟨hA.mono (M_rm.le_trans (M_rm.le_add u v) huv),
        hB.mono (M_rm.le_trans (M_rm.le_add_right u v) huv)⟩
    · rintro ⟨hA, hB⟩
      exact ⟨w, w, M_rm.add_self_le w, hA, hB⟩

/-- The multiset of antecedent formulas attached to label `ℓ` in a `GBI` sequent `s`. -/
noncomputable def GBISeq.formulasAt (s : GBISeq P L) (ℓ : BILabel L) :
    Multiset (BIFormula P) := by
  classical
  exact s.ant.filterMap (fun p ↦ if p.2 = ℓ then some p.1 else none)

/-- Membership characterization for `GBISeq.formulasAt`. -/
@[simp]
theorem GBISeq.mem_formulasAt_iff (s : GBISeq P L) (ℓ : BILabel L) (A : BIFormula P) :
    A ∈ s.formulasAt ℓ ↔ (A, ℓ) ∈ s.ant := by
  classical
  simp only [GBISeq.formulasAt, Multiset.mem_filterMap]
  constructor
  · rintro ⟨⟨B, ℓ'⟩, hmem, hsome⟩
    dsimp only at hsome
    split_ifs at hsome with hℓ
    cases hsome
    simpa [hℓ] using hmem
  · intro hmem
    exact ⟨(A, ℓ), hmem, by simp⟩

/-- A sequent with empty antecedent has empty `formulasAt` at every label. -/
@[simp]
theorem GBISeq.formulasAt_zero (C : Multiset (BILabel L × BILabel L))
    (Δ : Multiset (BIFormula P × BILabel L)) (ℓ : BILabel L) :
    (⟨C, 0, Δ⟩ : GBISeq P L).formulasAt ℓ = 0 := by
  classical
  simp [GBISeq.formulasAt]

/-- Prepending a formula labeled `ℓ` to the antecedent adds it to `formulasAt ℓ`. -/
@[simp]
theorem GBISeq.formulasAt_cons_ant_eq (C : Multiset (BILabel L × BILabel L))
    (A : BIFormula P) (ℓ : BILabel L)
    (Γ Δ : Multiset (BIFormula P × BILabel L)) :
    (⟨C, (A, ℓ) ::ₘ Γ, Δ⟩ : GBISeq P L).formulasAt ℓ =
      A ::ₘ (⟨C, Γ, Δ⟩ : GBISeq P L).formulasAt ℓ := by
  classical
  simp [GBISeq.formulasAt]

/-- Prepending a formula with a different label `ℓ' ≠ ℓ` leaves `formulasAt ℓ` unchanged. -/
theorem GBISeq.formulasAt_cons_ant_ne (C : Multiset (BILabel L × BILabel L))
    (A : BIFormula P) {ℓ' ℓ : BILabel L} (hne : ℓ' ≠ ℓ)
    (Γ Δ : Multiset (BIFormula P × BILabel L)) :
    (⟨C, (A, ℓ') ::ₘ Γ, Δ⟩ : GBISeq P L).formulasAt ℓ =
      (⟨C, Γ, Δ⟩ : GBISeq P L).formulasAt ℓ := by
  classical
  simp [GBISeq.formulasAt, hne]

/-- A singleton antecedent `{(A, ℓ)}` yields `{A}` at label `ℓ`. -/
@[simp]
theorem GBISeq.formulasAt_singleton_ant_eq (C : Multiset (BILabel L × BILabel L))
    (A : BIFormula P) (ℓ : BILabel L)
    (Δ : Multiset (BIFormula P × BILabel L)) :
    (⟨C, {(A, ℓ)}, Δ⟩ : GBISeq P L).formulasAt ℓ = {A} := by
  rw [← Multiset.cons_zero, GBISeq.formulasAt_cons_ant_eq, GBISeq.formulasAt_zero]
  rfl

/-- A singleton antecedent `{(A, ℓ')}` with `ℓ' ≠ ℓ` yields `0` at label `ℓ`. -/
theorem GBISeq.formulasAt_singleton_ant_ne (C : Multiset (BILabel L × BILabel L))
    (A : BIFormula P) {ℓ' ℓ : BILabel L} (hne : ℓ' ≠ ℓ)
    (Δ : Multiset (BIFormula P × BILabel L)) :
    (⟨C, {(A, ℓ')}, Δ⟩ : GBISeq P L).formulasAt ℓ = 0 := by
  rw [← Multiset.cons_zero, GBISeq.formulasAt_cons_ant_ne _ _ hne, GBISeq.formulasAt_zero]

/-- Predicate asserting that no constraint in `s.cons` targets label `ℓ` on the right-hand side. -/
def GBISeq.NoConstraintTo (s : GBISeq P L) (ℓ : BILabel L) : Prop :=
  ∀ c ∈ s.cons, c.2 ≠ ℓ

/-- Definitional characterization of `GBISeq.NoConstraintTo`. -/
@[simp]
theorem GBISeq.noConstraintTo_iff (s : GBISeq P L) (ℓ : BILabel L) :
    s.NoConstraintTo ℓ ↔ ∀ c ∈ s.cons, c.2 ≠ ℓ := by
  rfl

/-- Having no constraint targeting `ℓ` is equivalent to none of the three constraint-matching
clauses of `LTOBRel` (multiplicative, additive, or atomic jump) applying at `ℓ`. -/
theorem GBISeq.noConstraintTo_iff_noClause (s : GBISeq P L) (ℓ : BILabel L) :
    s.NoConstraintTo ℓ ↔
      (¬ ∃ ℓ₁ ℓ₂, (.mApp ℓ₁ ℓ₂, ℓ) ∈ s.cons) ∧
      (¬ ∃ ℓ₁ ℓ₂, (.aApp ℓ₁ ℓ₂, ℓ) ∈ s.cons) ∧
      (¬ ∃ ℓ', ℓ'.IsAtomic ∧ (ℓ', ℓ) ∈ s.cons) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨ℓ₁, ℓ₂, hc⟩; exact h _ hc rfl
    · rintro ⟨ℓ₁, ℓ₂, hc⟩; exact h _ hc rfl
    · rintro ⟨ℓ', _, hc⟩; exact h _ hc rfl
  · rintro ⟨hm, ha, hj⟩ ⟨ℓ', ℓ₂⟩ hc h2
    subst h2
    rcases ℓ'.cases_compound_or_atomic with ⟨ℓ₁, ℓ₂, rfl⟩ | ⟨ℓ₁, ℓ₂, rfl⟩ | hat
    · exact hm ⟨ℓ₁, ℓ₂, hc⟩
    · exact ha ⟨ℓ₁, ℓ₂, hc⟩
    · exact hj ⟨ℓ', hat, hc⟩

/-- Relational formalization of the label-to-bunch translation $\mathrm{ltob}(s, \ell)$ from
Definition `\label{def:BI-TranslationThm-LTOB}`, capturing all four clauses (multiplicative
decomposition, additive decomposition, atomic jump, and the otherwise base cases for
$\mathrm{m}$, $\mathrm{a}$, and formula conjunctions). -/
inductive LTOBRel (s : GBISeq P L) : BILabel L → Bunch P → Prop where
  /-- Multiplicative decomposition: if $\mathfrak{m}(\ell_1, \ell_2) \leqslant \ell \in s$,
  then $\mathrm{ltob}(\ell) = (\mathrm{ltob}(\ell_1), \mathrm{ltob}(\ell_2))$. -/
  | mApp {ℓ₁ ℓ₂ ℓ : BILabel L} {Γ₁ Γ₂ : Bunch P} :
      (.mApp ℓ₁ ℓ₂, ℓ) ∈ s.cons →
      LTOBRel s ℓ₁ Γ₁ →
      LTOBRel s ℓ₂ Γ₂ →
      LTOBRel s ℓ (.mComb Γ₁ Γ₂)
  /-- Additive decomposition: if $\mathfrak{a}(\ell_1, \ell_2) \leqslant \ell \in s$,
  then $\mathrm{ltob}(\ell) = (\mathrm{ltob}(\ell_1); \mathrm{ltob}(\ell_2))$. -/
  | aApp {ℓ₁ ℓ₂ ℓ : BILabel L} {Γ₁ Γ₂ : Bunch P} :
      (.aApp ℓ₁ ℓ₂, ℓ) ∈ s.cons →
      LTOBRel s ℓ₁ Γ₁ →
      LTOBRel s ℓ₂ Γ₂ →
      LTOBRel s ℓ (.aComb Γ₁ Γ₂)
  /-- Atomic jump: if $\ell' \leqslant \ell \in s$ with $\ell' \in \mathcal{L}^0$,
  then $\mathrm{ltob}(\ell) = \mathrm{ltob}(\ell')$. -/
  | jump {ℓ' ℓ : BILabel L} {Γ : Bunch P} :
      (ℓ', ℓ) ∈ s.cons →
      ℓ'.IsAtomic →
      LTOBRel s ℓ' Γ →
      LTOBRel s ℓ Γ
  /-- Otherwise, multiplicative unit: $\mathrm{ltob}(\mathrm{m}) = \varnothing_{\mathfrak{m}}$. -/
  | mUnit :
      s.NoConstraintTo .mUnit →
      LTOBRel s .mUnit .mEmpty
  /-- Otherwise, additive unit: $\mathrm{ltob}(\mathrm{a}) = \varnothing_{\mathfrak{a}}$. -/
  | aUnit :
      s.NoConstraintTo .aUnit →
      LTOBRel s .aUnit .aEmpty
  /-- Otherwise, for $\ell \notin \{\mathrm{m}, \mathrm{a}\}$:
  $\mathrm{ltob}(\ell) = \bigwedge \{A \mid A : \ell \in s\}$ with
  $\bigwedge \varnothing = \top_{\mathfrak{a}}$. -/
  | form {ℓ : BILabel L} {A : BIFormula P} :
      s.NoConstraintTo ℓ →
      ℓ ≠ .mUnit →
      ℓ ≠ .aUnit →
      IsConjOf (s.formulasAt ℓ) A →
      LTOBRel s ℓ (.form A)

/-- Sequent-level label-to-bunch translation $\mathrm{ltob}(s) = (\Gamma \Rightarrow A)$:
`Γ` translates `s` starting from the label `ℓ` of a succedent formula `(A, ℓ) ∈ s.suc`. -/
def LTOBSeqRel (s : GBISeq P L) (Γ : Bunch P) (A : BIFormula P) : Prop :=
  ∃ ℓ : BILabel L, (A, ℓ) ∈ s.suc ∧ LTOBRel s ℓ Γ

/-- Definitional characterization of `LTOBSeqRel`. -/
@[simp]
theorem ltobSeqRel_iff (s : GBISeq P L) (Γ : Bunch P) (A : BIFormula P) :
    LTOBSeqRel s Γ A ↔ ∃ ℓ : BILabel L, (A, ℓ) ∈ s.suc ∧ LTOBRel s ℓ Γ := by
  rfl

end LTOBRelation

/-! ### Worked Translation Example -/

section WorkedExample

variable {P : Type u}

/-- The labeled sequent traced in Example `\label{ex:example-ltob-with-tp}` (the sequent at the
bottom of the $(\land_l)$ rule, equivalently the premise of $(\ast_l)$, in
`\label{fig:gbi-example-one}` and `gbiExampleDeriv`). -/
def ltobExampleSeq (p q r : P) : GBISeq P ℕ where
  cons :=
    (.mApp (.letter 3) (.letter 4), .letter 1) ::ₘ
    (.mApp (.letter 0) (.letter 1), .letter 2) ::ₘ
    {(.mUnit, .letter 0)}
  ant :=
    (.aAnd (.mImp (.atom p) (.aImp (.atom q) (.atom r))) (.mImp (.atom p) (.atom q)),
      .letter 3) ::ₘ
    {(.atom p, .letter 4)}
  suc := {(.atom r, .letter 2)}

/-- Constraints of `ltobExampleSeq`. -/
theorem ltobExampleSeq_cons (p q r : P) :
    (ltobExampleSeq p q r).cons =
      (.mApp (.letter 3) (.letter 4), .letter 1) ::ₘ
      (.mApp (.letter 0) (.letter 1), .letter 2) ::ₘ
      {(.mUnit, .letter 0)} := by
  rfl

/-- Antecedent formulas of `ltobExampleSeq`. -/
theorem ltobExampleSeq_ant (p q r : P) :
    (ltobExampleSeq p q r).ant =
      (.aAnd (.mImp (.atom p) (.aImp (.atom q) (.atom r))) (.mImp (.atom p) (.atom q)),
        .letter 3) ::ₘ
      {(.atom p, .letter 4)} := by
  rfl

/-- Succedent formulas of `ltobExampleSeq`. -/
theorem ltobExampleSeq_suc (p q r : P) :
    (ltobExampleSeq p q r).suc = {(.atom r, .letter 2)} := by
  rfl

/-- Target bunch $(\varnothing_{\mathfrak{m}}, ((p -\!\ast (q \supset r) \land p -\!\ast q), p))$
produced by `LTOBRel` on `ltobExampleSeq` in Example `\label{ex:example-ltob-with-tp}`. -/
def ltobExampleBunch (p q r : P) : Bunch P :=
  .mComb .mEmpty
    (.mComb
      (.form (.aAnd (.mImp (.atom p) (.aImp (.atom q) (.atom r))) (.mImp (.atom p) (.atom q))))
      (.form (.atom p)))

/-- Definitional expansion of `ltobExampleBunch`. -/
theorem ltobExampleBunch_def (p q r : P) :
    ltobExampleBunch p q r =
      .mComb .mEmpty
        (.mComb
          (.form (.aAnd (.mImp (.atom p) (.aImp (.atom q) (.atom r)))
            (.mImp (.atom p) (.atom q))))
          (.form (.atom p))) := by
  rfl

private lemma ltobExampleSeq_formulasAt_3 (p q r : P) :
    (ltobExampleSeq p q r).formulasAt (.letter 3) =
      {.aAnd (.mImp (.atom p) (.aImp (.atom q) (.atom r))) (.mImp (.atom p) (.atom q))} := by
  have h43 : (BILabel.letter 4 : BILabel ℕ) ≠ .letter 3 := by decide
  rw [ltobExampleSeq, GBISeq.formulasAt_cons_ant_eq, GBISeq.formulasAt_singleton_ant_ne _ _ h43]
  rfl

private lemma ltobExampleSeq_formulasAt_4 (p q r : P) :
    (ltobExampleSeq p q r).formulasAt (.letter 4) = {.atom p} := by
  have h34 : (BILabel.letter 3 : BILabel ℕ) ≠ .letter 4 := by decide
  rw [ltobExampleSeq, GBISeq.formulasAt_cons_ant_ne _ _ h34, GBISeq.formulasAt_singleton_ant_eq]

/-- Steps 1–7 of Example `\label{ex:example-ltob-with-tp}`: translating `ltobExampleSeq` at
$\ell_2$ yields `ltobExampleBunch`. -/
theorem ltobRel_example (p q r : P) :
    LTOBRel (ltobExampleSeq p q r) (.letter 2)
      (.mComb .mEmpty
        (.mComb
          (.form (.aAnd (.mImp (.atom p) (.aImp (.atom q) (.atom r)))
            (.mImp (.atom p) (.atom q))))
          (.form (.atom p)))) := by
  have hcons0 : (.mUnit, .letter (0 : ℕ)) ∈ (ltobExampleSeq p q r).cons := by
    simp [ltobExampleSeq_cons]
  have hcons1 : (.mApp (.letter 3) (.letter 4), .letter (1 : ℕ)) ∈ (ltobExampleSeq p q r).cons := by
    simp [ltobExampleSeq_cons]
  have hcons2 : (.mApp (.letter 0) (.letter 1), .letter (2 : ℕ)) ∈ (ltobExampleSeq p q r).cons := by
    simp [ltobExampleSeq_cons]
  have hnoM : (ltobExampleSeq p q r).NoConstraintTo .mUnit := by
    intro c hc; simp only [ltobExampleSeq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have hno3 : (ltobExampleSeq p q r).NoConstraintTo (.letter 3) := by
    intro c hc; simp only [ltobExampleSeq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have hno4 : (ltobExampleSeq p q r).NoConstraintTo (.letter 4) := by
    intro c hc; simp only [ltobExampleSeq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  -- Step 1 -> 2: m(l_0, l_1) <= l_2
  refine LTOBRel.mApp hcons2 ?_ ?_
  · -- Step 2 -> 3 -> 4: m <= l_0, then ltob(m) = \varnothing_m
    exact LTOBRel.jump hcons0 (by simp) (LTOBRel.mUnit hnoM)
  · -- Step 4 -> 5: m(l_3, l_4) <= l_1
    refine LTOBRel.mApp hcons1 ?_ ?_
    · -- Step 5 -> 6: formula at l_3
      exact LTOBRel.form hno3 (by decide) (by decide)
        (ltobExampleSeq_formulasAt_3 p q r ▸ IsConjOf.single _)
    · -- Step 6 -> 7: formula at l_4
      exact LTOBRel.form hno4 (by decide) (by decide)
        (ltobExampleSeq_formulasAt_4 p q r ▸ IsConjOf.single _)

/-- Sequent-level translation for Example `\label{ex:example-ltob-with-tp}`. -/
theorem ltobSeqRel_example (p q r : P) :
    LTOBSeqRel (ltobExampleSeq p q r) (ltobExampleBunch p q r) (.atom r) :=
  ⟨.letter 2, by simp [ltobExampleSeq_suc], by
    rw [ltobExampleBunch_def]; exact ltobRel_example p q r⟩

private lemma ltobRel_example_at_mUnit (p q r : P) {Γ : Bunch P}
    (h : LTOBRel (ltobExampleSeq p q r) .mUnit Γ) : Γ = .mEmpty := by
  cases h with
  | mApp hc _ _ | aApp hc _ _ | jump hc _ _ =>
    simp [ltobExampleSeq_cons] at hc
  | mUnit _ => rfl
  | form _ hne _ _ => exact absurd rfl hne

private lemma ltobRel_example_at_0 (p q r : P) {Γ : Bunch P}
    (h : LTOBRel (ltobExampleSeq p q r) (.letter 0) Γ) : Γ = .mEmpty := by
  cases h with
  | mApp hc _ _ | aApp hc _ _ =>
    simp [ltobExampleSeq_cons] at hc
  | jump hc _ h' =>
    simp only [ltobExampleSeq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Prod.mk.injEq] at hc
    rcases hc with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨rfl, _⟩
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact ltobRel_example_at_mUnit p q r h'
  | form hno _ _ _ =>
    exact absurd rfl (hno (.mUnit, .letter 0) (by simp [ltobExampleSeq_cons]))

private lemma ltobRel_example_at_3 (p q r : P) {Γ : Bunch P}
    (h : LTOBRel (ltobExampleSeq p q r) (.letter 3) Γ) :
    Γ = .form (.aAnd (.mImp (.atom p) (.aImp (.atom q) (.atom r)))
      (.mImp (.atom p) (.atom q))) := by
  cases h with
  | mApp hc _ _ | aApp hc _ _ | jump hc _ _ =>
    simp [ltobExampleSeq_cons] at hc
  | form _ _ _ hconj =>
    rw [ltobExampleSeq_formulasAt_3, isConjOf_singleton_iff] at hconj
    rw [hconj]

private lemma ltobRel_example_at_4 (p q r : P) {Γ : Bunch P}
    (h : LTOBRel (ltobExampleSeq p q r) (.letter 4) Γ) : Γ = .form (.atom p) := by
  cases h with
  | mApp hc _ _ | aApp hc _ _ | jump hc _ _ =>
    simp [ltobExampleSeq_cons] at hc
  | form _ _ _ hconj =>
    rw [ltobExampleSeq_formulasAt_4, isConjOf_singleton_iff] at hconj
    rw [hconj]

private lemma ltobRel_example_at_1 (p q r : P) {Γ : Bunch P}
    (h : LTOBRel (ltobExampleSeq p q r) (.letter 1) Γ) :
    Γ = .mComb
      (.form (.aAnd (.mImp (.atom p) (.aImp (.atom q) (.atom r))) (.mImp (.atom p) (.atom q))))
      (.form (.atom p)) := by
  cases h with
  | mApp hc h₁ h₂ =>
    simp only [ltobExampleSeq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Prod.mk.injEq] at hc
    rcases hc with ⟨h0, _⟩ | ⟨_, h0⟩ | ⟨_, h0⟩
    · cases h0; rw [ltobRel_example_at_3 p q r h₁, ltobRel_example_at_4 p q r h₂]
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
  | aApp hc _ _ =>
    simp [ltobExampleSeq_cons] at hc
  | jump hc hat _ =>
    simp only [ltobExampleSeq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, _⟩ | ⟨_, h0⟩ | ⟨_, h0⟩
    · exact False.elim hat
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
  | form hno _ _ _ =>
    exact absurd rfl (hno (.mApp (.letter 3) (.letter 4), .letter 1)
      (by simp [ltobExampleSeq_cons]))

/-- On `ltobExampleSeq`, `LTOBRel` determines a unique bunch at $\ell_2$, namely
`ltobExampleBunch`. -/
theorem ltobRel_example_unique (p q r : P) (Γ : Bunch P) :
    LTOBRel (ltobExampleSeq p q r) (.letter 2) Γ ↔ Γ = ltobExampleBunch p q r := by
  constructor
  · intro h
    cases h with
    | mApp hc h₁ h₂ =>
      simp only [ltobExampleSeq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        Prod.mk.injEq] at hc
      rcases hc with ⟨_, h0⟩ | ⟨h0, _⟩ | ⟨_, h0⟩
      · exact absurd h0 (by decide)
      · cases h0
        rw [ltobRel_example_at_0 p q r h₁, ltobRel_example_at_1 p q r h₂, ltobExampleBunch_def]
      · exact absurd h0 (by decide)
    | aApp hc _ _ =>
      simp [ltobExampleSeq_cons] at hc
    | jump hc hat _ =>
      simp only [ltobExampleSeq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        Prod.mk.injEq] at hc
      rcases hc with ⟨_, h0⟩ | ⟨rfl, _⟩ | ⟨_, h0⟩
      · exact absurd h0 (by decide)
      · exact False.elim hat
      · exact absurd h0 (by decide)
    | form hno _ _ _ =>
      exact absurd rfl (hno (.mApp (.letter 0) (.letter 1), .letter 2)
        (by simp [ltobExampleSeq_cons]))
  · rintro rfl
    rw [ltobExampleBunch_def]
    exact ltobRel_example p q r

end WorkedExample

/-! ### Failure Witnesses on the Premise of $(I_{\mathfrak{a}})$ -/

section FailureWitnesses

variable {P : Type u} {L : Type v}

/-- The exact premise sequent of the $(I_{\mathfrak{a}})$ rule in `\label{fig:gbi-example-one}`
(and `gbiExampleDeriv`), containing both multiple constraints targeting $\ell_2$ (including
$\ell_1 \leqslant \ell_2$ and $\mathfrak{m}(\ell_0, \ell_1) \leqslant \ell_2$) and the self-loop
$\mathfrak{a}(\ell_1, \ell_1) \leqslant \ell_1$. -/
def ltobFailureSeq (p q r : P) : GBISeq P ℕ where
  cons :=
    (.aApp (.letter 1) (.letter 1), .letter 1) ::ₘ
    (.letter 1, .letter 2) ::ₘ
    (.mApp .mUnit (.letter 1), .letter 2) ::ₘ
    (.mApp (.letter 5) (.letter 4), .letter 1) ::ₘ
    (.mApp (.letter 6) (.letter 4), .letter 1) ::ₘ
    (.letter 5, .letter 3) ::ₘ
    (.letter 6, .letter 3) ::ₘ
    (.aApp (.letter 5) (.letter 6), .letter 3) ::ₘ
    (.mApp (.letter 3) (.letter 4), .letter 1) ::ₘ
    (.mApp (.letter 0) (.letter 1), .letter 2) ::ₘ
    {(.mUnit, .letter 0)}
  ant :=
    (.atom q, .letter 1) ::ₘ
    (.aImp (.atom q) (.atom r), .letter 1) ::ₘ
    (.mImp (.atom p) (.aImp (.atom q) (.atom r)), .letter 5) ::ₘ
    (.mImp (.atom p) (.atom q), .letter 6) ::ₘ
    {(.atom p, .letter 4)}
  suc := {(.atom r, .letter 2)}

/-- Constraints of `ltobFailureSeq`. -/
theorem ltobFailureSeq_cons (p q r : P) :
    (ltobFailureSeq p q r).cons =
      (.aApp (.letter 1) (.letter 1), .letter 1) ::ₘ
      (.letter 1, .letter 2) ::ₘ
      (.mApp .mUnit (.letter 1), .letter 2) ::ₘ
      (.mApp (.letter 5) (.letter 4), .letter 1) ::ₘ
      (.mApp (.letter 6) (.letter 4), .letter 1) ::ₘ
      (.letter 5, .letter 3) ::ₘ
      (.letter 6, .letter 3) ::ₘ
      (.aApp (.letter 5) (.letter 6), .letter 3) ::ₘ
      (.mApp (.letter 3) (.letter 4), .letter 1) ::ₘ
      (.mApp (.letter 0) (.letter 1), .letter 2) ::ₘ
      {(.mUnit, .letter 0)} := by
  rfl

/-- Antecedent formulas of `ltobFailureSeq`. -/
theorem ltobFailureSeq_ant (p q r : P) :
    (ltobFailureSeq p q r).ant =
      (.atom q, .letter 1) ::ₘ
      (.aImp (.atom q) (.atom r), .letter 1) ::ₘ
      (.mImp (.atom p) (.aImp (.atom q) (.atom r)), .letter 5) ::ₘ
      (.mImp (.atom p) (.atom q), .letter 6) ::ₘ
      {(.atom p, .letter 4)} := by
  rfl

/-- Succedent formulas of `ltobFailureSeq`. -/
theorem ltobFailureSeq_suc (p q r : P) :
    (ltobFailureSeq p q r).suc = {(.atom r, .letter 2)} := by
  rfl

/-- Failure point (1) on `ltobFailureSeq`: $\ell_2$ is simultaneously the right-hand side of the
atomic jump $\ell_1 \leqslant \ell_2$ and the multiplicative decomposition
$\mathfrak{m}(\ell_0, \ell_1) \leqslant \ell_2$. -/
theorem ltobFailureSeq_ambiguous_root (p q r : P) :
    (.letter 1, .letter 2) ∈ (ltobFailureSeq p q r).cons ∧
    (BILabel.letter (1 : ℕ)).IsAtomic ∧
    (.mApp (.letter 0) (.letter 1), .letter 2) ∈ (ltobFailureSeq p q r).cons ∧
    (BILabel.letter (1 : ℕ)) ≠ .mApp (.letter 0) (.letter 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ltobFailureSeq_cons]
  · simp
  · simp [ltobFailureSeq_cons]
  · decide

/-- On `ltobFailureSeq` itself, `LTOBRel` already yields two distinct bunches at $\ell_2$ by
choosing either the jump $\ell_1 \leqslant \ell_2$ or the decomposition
$\mathfrak{m}(\ell_0, \ell_1) \leqslant \ell_2$ (both resolving $\ell_1$ via
$\mathfrak{m}(\ell_5, \ell_4) \leqslant \ell_1$). -/
theorem ltobFailureSeq_nonunique (p q r : P) :
    ∃ Γ₁ Γ₂ : Bunch P,
      Γ₁ ≠ Γ₂ ∧
      LTOBRel (ltobFailureSeq p q r) (.letter 2) Γ₁ ∧
      LTOBRel (ltobFailureSeq p q r) (.letter 2) Γ₂ := by
  have hnoM : (ltobFailureSeq p q r).NoConstraintTo .mUnit := by
    intro c hc
    simp only [ltobFailureSeq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hno5 : (ltobFailureSeq p q r).NoConstraintTo (.letter 5) := by
    intro c hc
    simp only [ltobFailureSeq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hno4 : (ltobFailureSeq p q r).NoConstraintTo (.letter 4) := by
    intro c hc
    simp only [ltobFailureSeq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h5 : LTOBRel (ltobFailureSeq p q r) (.letter 5)
      (.form (.mImp (.atom p) (.aImp (.atom q) (.atom r)))) := by
    have hf5 : (ltobFailureSeq p q r).formulasAt (.letter 5) =
        {.mImp (.atom p) (.aImp (.atom q) (.atom r))} := by
      have h15 : (BILabel.letter 1 : BILabel ℕ) ≠ .letter 5 := by decide
      have h65 : (BILabel.letter 6 : BILabel ℕ) ≠ .letter 5 := by decide
      have h45 : (BILabel.letter 4 : BILabel ℕ) ≠ .letter 5 := by decide
      rw [ltobFailureSeq, GBISeq.formulasAt_cons_ant_ne _ _ h15,
        GBISeq.formulasAt_cons_ant_ne _ _ h15, GBISeq.formulasAt_cons_ant_eq,
        GBISeq.formulasAt_cons_ant_ne _ _ h65, GBISeq.formulasAt_singleton_ant_ne _ _ h45]
      rfl
    exact LTOBRel.form hno5 (by decide) (by decide) (hf5 ▸ IsConjOf.single _)
  have h4 : LTOBRel (ltobFailureSeq p q r) (.letter 4) (.form (.atom p)) := by
    have hf4 : (ltobFailureSeq p q r).formulasAt (.letter 4) = {.atom p} := by
      have h14 : (BILabel.letter 1 : BILabel ℕ) ≠ .letter 4 := by decide
      have h54 : (BILabel.letter 5 : BILabel ℕ) ≠ .letter 4 := by decide
      have h64 : (BILabel.letter 6 : BILabel ℕ) ≠ .letter 4 := by decide
      rw [ltobFailureSeq, GBISeq.formulasAt_cons_ant_ne _ _ h14,
        GBISeq.formulasAt_cons_ant_ne _ _ h14, GBISeq.formulasAt_cons_ant_ne _ _ h54,
        GBISeq.formulasAt_cons_ant_ne _ _ h64, GBISeq.formulasAt_singleton_ant_eq]
    exact LTOBRel.form hno4 (by decide) (by decide) (hf4 ▸ IsConjOf.single _)
  have h1 : LTOBRel (ltobFailureSeq p q r) (.letter 1)
      (.mComb (.form (.mImp (.atom p) (.aImp (.atom q) (.atom r)))) (.form (.atom p))) :=
    LTOBRel.mApp (by simp [ltobFailureSeq_cons]) h5 h4
  have h0 : LTOBRel (ltobFailureSeq p q r) (.letter 0) .mEmpty :=
    LTOBRel.jump (by simp [ltobFailureSeq_cons]) (by simp) (LTOBRel.mUnit hnoM)
  refine ⟨_, _, ?_, LTOBRel.jump (by simp [ltobFailureSeq_cons]) (by simp) h1,
    LTOBRel.mApp (by simp [ltobFailureSeq_cons]) h0 h1⟩
  intro hEq
  cases hEq

/-- Minimal finite acyclic sequent carrying both $\ell_1 \leqslant \ell_2$ and
$\mathfrak{m}(\ell_0, \ell_1) \leqslant \ell_2$ (with $\mathrm{m} \leqslant \ell_0$), isolating
failure point (1) without cycles. -/
def ltobAmbiguousSeq (p : P) : GBISeq P ℕ where
  cons :=
    (.letter 1, .letter 2) ::ₘ
    (.mApp (.letter 0) (.letter 1), .letter 2) ::ₘ
    {(.mUnit, .letter 0)}
  ant := {(.atom p, .letter 1)}
  suc := {(.atom p, .letter 2)}

/-- Constraints of `ltobAmbiguousSeq`. -/
theorem ltobAmbiguousSeq_cons (p : P) :
    (ltobAmbiguousSeq p).cons =
      (.letter 1, .letter 2) ::ₘ
      (.mApp (.letter 0) (.letter 1), .letter 2) ::ₘ
      {(.mUnit, .letter 0)} := by
  rfl

/-- Non-uniqueness of `LTOBRel` on a finite acyclic sequent: at $\ell_2$, `ltobAmbiguousSeq`
relates to both `p` (via the jump $\ell_1 \leqslant \ell_2$) and $(\varnothing_{\mathfrak{m}}, p)$
(via $\mathfrak{m}(\ell_0, \ell_1) \leqslant \ell_2$). -/
theorem ltobRel_nonunique_example (p : P) :
    ∃ Γ₁ Γ₂ : Bunch P,
      Γ₁ ≠ Γ₂ ∧
      LTOBRel (ltobAmbiguousSeq p) (.letter 2) Γ₁ ∧
      LTOBRel (ltobAmbiguousSeq p) (.letter 2) Γ₂ := by
  have hnoM : (ltobAmbiguousSeq p).NoConstraintTo .mUnit := by
    intro c hc; simp only [ltobAmbiguousSeq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have hno1 : (ltobAmbiguousSeq p).NoConstraintTo (.letter 1) := by
    intro c hc; simp only [ltobAmbiguousSeq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have h1 : LTOBRel (ltobAmbiguousSeq p) (.letter 1) (.form (.atom p)) := by
    have hf1 : (ltobAmbiguousSeq p).formulasAt (.letter 1) = {.atom p} := by
      rw [ltobAmbiguousSeq, GBISeq.formulasAt_singleton_ant_eq]
    exact LTOBRel.form hno1 (by decide) (by decide) (hf1 ▸ IsConjOf.single _)
  have h0 : LTOBRel (ltobAmbiguousSeq p) (.letter 0) .mEmpty :=
    LTOBRel.jump (by simp [ltobAmbiguousSeq_cons]) (by simp) (LTOBRel.mUnit hnoM)
  refine ⟨.form (.atom p), .mComb .mEmpty (.form (.atom p)), ?_,
    LTOBRel.jump (by simp [ltobAmbiguousSeq_cons]) (by simp) h1,
    LTOBRel.mApp (by simp [ltobAmbiguousSeq_cons]) h0 h1⟩
  intro hEq
  cases hEq

/-- Failure point (2) on `ltobFailureSeq`: the sequent contains the cyclic self-loop
$\mathfrak{a}(\ell_1, \ell_1) \leqslant \ell_1$. -/
theorem ltobFailureSeq_has_selfLoop (p q r : P) :
    (.aApp (.letter 1) (.letter 1), .letter 1) ∈ (ltobFailureSeq p q r).cons := by
  simp [ltobFailureSeq_cons]

/-- Non-termination under an isolated self-loop: on any sequent `s` where the only constraint
targeting `ℓ₁` is the self-loop $\mathfrak{a}(\ell_1, \ell_1) \leqslant \ell_1$, no finite
`LTOBRel` derivation produces a bunch at `ℓ₁`. -/
theorem not_ltobRel_selfLoop (s : GBISeq P L) (ℓ₁ : BILabel L)
    (hmem : (.aApp ℓ₁ ℓ₁, ℓ₁) ∈ s.cons)
    (honly : ∀ c ∈ s.cons, c.2 = ℓ₁ → c.1 = .aApp ℓ₁ ℓ₁) :
    ¬ ∃ Γ, LTOBRel s ℓ₁ Γ := by
  rintro ⟨Γ, h⟩
  have aux : ∀ {ℓ : BILabel L} {Δ : Bunch P}, LTOBRel s ℓ Δ → ℓ₁ = ℓ → False := by
    intro ℓ Δ hrel
    induction hrel with
    | mApp hc _ _ _ _ =>
      rintro rfl
      have heq : BILabel.mApp _ _ = .aApp ℓ₁ ℓ₁ := honly _ hc rfl
      cases heq
    | aApp hc _ _ ih₁ _ =>
      rintro rfl
      have heq : BILabel.aApp _ _ = .aApp ℓ₁ ℓ₁ := honly _ hc rfl
      cases heq
      exact ih₁ rfl
    | @jump ℓ' _ _ hc hat _ _ =>
      rintro rfl
      have heq : ℓ' = .aApp ℓ₁ ℓ₁ := honly (ℓ', ℓ₁) hc rfl
      rw [heq] at hat
      exact hat
    | mUnit hno =>
      rintro rfl
      exact hno _ hmem rfl
    | aUnit hno =>
      rintro rfl
      exact hno _ hmem rfl
    | form hno _ _ _ =>
      rintro rfl
      exact hno _ hmem rfl
  exact aux h rfl

end FailureWitnesses

/-! ### Syntactic vs. Semantic Contravariance Witness -/

section Contravariance

private def contravarianceMul (x y : Fin 5) : Fin 5 :=
  if x = 4 ∨ y = 4 then 4
  else if x = 0 ∨ y = 0 then 0
  else if x = 1 then y
  else if y = 1 then x
  else if x = 2 ∧ y = 2 then 3
  else if x = 3 ∧ y = 3 then 2
  else 1

private def contravarianceAdd (x y : Fin 5) : Fin 5 :=
  if x = 0 then y
  else if y = 0 then x
  else if x = 4 ∨ y = 4 then 4
  else if x = y then x
  else 4

private def contravarianceLe (x y : Fin 5) : Prop :=
  x = 0 ∨ y = 4 ∨ x = y

private instance instDecidableContravarianceLe (x y : Fin 5) :
    Decidable (contravarianceLe x y) :=
  inferInstanceAs (Decidable (x = 0 ∨ y = 4 ∨ x = y))

/-- A concrete 5-element resource monoid on `Fin 5` formed by adjoining a bottom `0` and an
absorbing top `4` to the cyclic group $\mathbb{Z}/3\mathbb{Z} = \{1, 2, 3\}$ (with multiplicative
unit `1` and additive join on the resulting diamond lattice $M_3$). -/
def contravarianceResourceMonoid : ResourceMonoid (Fin 5) where
  mul := contravarianceMul
  one := 1
  add := contravarianceAdd
  zero := 0
  top := 4
  le := contravarianceLe
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  le_refl := by decide
  le_trans := by decide
  le_top := by decide
  top_le_mul := by decide
  le_add := by decide
  add_self_le := by decide
  mul_mono := by decide
  add_mono := by decide

/-- In `contravarianceResourceMonoid`, the elements `w₁ = 2`, `w₂ = 3`, `w = 1` satisfy
$w_1 \otimes w_2 \sqsubseteq w$ while $w$ is incomparable with both $w_1$ and $w_2$. -/
theorem contravarianceResourceMonoid_witness :
    contravarianceResourceMonoid.le (contravarianceResourceMonoid.mul 2 3) 1 ∧
    ¬ contravarianceResourceMonoid.le 1 2 ∧
    ¬ contravarianceResourceMonoid.le 2 1 ∧
    ¬ contravarianceResourceMonoid.le 1 3 ∧
    ¬ contravarianceResourceMonoid.le 3 1 := by
  dsimp [contravarianceResourceMonoid]
  decide

/-- Semantic contravariance/incomparability in `BI` resource semantics: the semantic reading
$w_1 \otimes w_2 \sqsubseteq w$ of the $(\ast_l)$ constraint
$\mathfrak{m}(\ell_1, \ell_2) \leqslant \ell$ does not entail $w \sqsubseteq w_i$ or
$w_i \sqsubseteq w$ for either $i \in \{1, 2\}$. -/
theorem exists_resourceMonoid_mul_le_incomparable :
    ∃ (W : Type) (M : ResourceMonoid W) (w₁ w₂ w : W),
      M.le (M.mul w₁ w₂) w ∧
      ¬ M.le w w₁ ∧ ¬ M.le w₁ w ∧
      ¬ M.le w w₂ ∧ ¬ M.le w₂ w :=
  ⟨Fin 5, contravarianceResourceMonoid, 2, 3, 1, contravarianceResourceMonoid_witness⟩

end Contravariance

end Papers.arxiv_2312_03426
