module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Lewitzka, Vinícius Pinto, "Belief,
   knowledge and evidence", arXiv:2304.01283, https://arxiv.org/abs/2304.01283. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Defs
public import Papers.arxiv_2304_01283.AlgebraicSemantics

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Insert
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Zorn

/-!
# Algebraic Completeness of `S5BKE`

Formalization of the Lindenbaum–Tarski construction and Completeness Theorem (Theorem 3.8) of
Steffen Lewitzka and Vinícius Pinto, *"Belief, knowledge and evidence"*
(`arXiv:2304.01283`).

## Main definitions

* `Papers.arxiv_2304_01283.Consistent` and `Papers.arxiv_2304_01283.MaximalConsistent`:
  syntactic consistency and maximal consistent sets of formulas.

## Main results

* `Papers.arxiv_2304_01283.derivable_iff_exists_finset`: compactness of `S5BKE` derivability.
* `Papers.arxiv_2304_01283.exists_maximalConsistent_superset`: every consistent set of formulas
  extends to a maximal consistent set (via Zorn's Lemma).
* `Papers.arxiv_2304_01283.satisfiable_of_consistent`: every consistent set of formulas is
  satisfiable in an algebraic model (in any universe `u`).
* `Papers.arxiv_2304_01283.completeness`: algebraic completeness `Φ ⊩ φ → Φ ⊢ φ`
  (Theorem 3.8).
* `Papers.arxiv_2304_01283.derivable_iff_semConseq`: `Φ ⊢ φ ↔ Φ ⊩ φ`.
-/

public section

namespace Papers.arxiv_2304_01283

universe u

/-- A set of formulas `Φ` is consistent iff `⊥` is not derivable from `Φ`. -/
def Consistent (Φ : Set Formula) : Prop :=
  ¬ Derivable Φ .bot

/-- A set of formulas `Γ` is maximal consistent iff it is consistent and has no strictly larger
consistent superset. -/
def MaximalConsistent (Γ : Set Formula) : Prop :=
  Consistent Γ ∧ ∀ Δ : Set Formula, Consistent Δ → Γ ⊆ Δ → Δ = Γ

/-- Compactness of derivability: every derivation uses only finitely many premises. -/
theorem derivable_iff_exists_finset {Φ : Set Formula} {φ : Formula} :
    Derivable Φ φ ↔
      ∃ s : Finset Formula, (s : Set Formula) ⊆ Φ ∧ Derivable (s : Set Formula) φ := by
  constructor
  · intro h
    rw [derivable_iff_indDerivable] at h
    induction h with
    | @hyp α hmem =>
      refine ⟨{α}, ?_, derivable_hyp (by simp)⟩
      simpa using hmem
    | @ax α hax =>
      exact ⟨∅, by simp, derivable_ax hax⟩
    | @an α hax =>
      exact ⟨∅, by simp, derivable_an hax⟩
    | @mp α β _ _ ih₁ ih₂ =>
      classical
      rcases ih₁ with ⟨s₁, hs₁, hd₁⟩
      rcases ih₂ with ⟨s₂, hs₂, hd₂⟩
      refine ⟨s₁ ∪ s₂, ?_, ?_⟩
      · rw [Finset.coe_union]
        exact Set.union_subset hs₁ hs₂
      · refine derivable_mp (derivable_mono ?_ hd₁) (derivable_mono ?_ hd₂)
        · rw [Finset.coe_union]; exact Set.subset_union_left
        · rw [Finset.coe_union]; exact Set.subset_union_right
  · rintro ⟨s, hs, hd⟩
    exact derivable_mono hs hd

private lemma finset_subset_mem_of_chain {C : Set (Set Formula)} (hC : IsChain (· ⊆ ·) C)
    (hne : C.Nonempty) (s : Finset Formula) (hs : (s : Set Formula) ⊆ ⋃₀ C) :
    ∃ Δ ∈ C, (s : Set Formula) ⊆ Δ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases hne with ⟨Δ, hΔ⟩
    exact ⟨Δ, hΔ, by simp⟩
  | @insert a s _ ih =>
    have ha : a ∈ ⋃₀ C := hs (by simp)
    have hs' : (s : Set Formula) ⊆ ⋃₀ C := fun x hx => hs (by simp [hx])
    rcases Set.mem_sUnion.mp ha with ⟨Δ₁, hΔ₁, haΔ₁⟩
    rcases ih hs' with ⟨Δ₂, hΔ₂, hsΔ₂⟩
    rcases hC.total hΔ₁ hΔ₂ with h12 | h21
    · refine ⟨Δ₂, hΔ₂, ?_⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset (h12 haΔ₁) hsΔ₂
    · refine ⟨Δ₁, hΔ₁, ?_⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset haΔ₁ (hsΔ₂.trans h21)

/-- Lindenbaum's Lemma via Zorn's Lemma: every consistent set of formulas extends to a maximal
consistent set. -/
theorem exists_maximalConsistent_superset {Ψ : Set Formula} (hΨ : Consistent Ψ) :
    ∃ Γ : Set Formula, Ψ ⊆ Γ ∧ MaximalConsistent Γ := by
  have hzorn := zorn_subset_nonempty {Δ : Set Formula | Consistent Δ}
    (fun C hCsub hCchain hCne => by
      refine ⟨⋃₀ C, ?_, fun _ hmem => Set.subset_sUnion_of_mem hmem⟩
      intro hbot
      rcases derivable_iff_exists_finset.mp hbot with ⟨s, hs, hd⟩
      rcases finset_subset_mem_of_chain hCchain hCne s hs with ⟨Δ, hΔ, hsΔ⟩
      exact hCsub hΔ (derivable_mono hsΔ hd))
    Ψ hΨ
  rcases hzorn with ⟨Γ, hΨΓ, hmax⟩
  refine ⟨Γ, hΨΓ, hmax.prop, fun Δ hΔ hΓΔ => ?_⟩
  exact Set.Subset.antisymm (hmax.le_of_ge hΔ hΓΔ) hΓΔ

private lemma taut_of_forall {φ : Formula} (h : ∀ a : Formula → Bool, φ.evalBool a = true) :
    φ.IsClassicalTautology :=
  Formula.IsClassicalTautology.of_evalBool h

private lemma derivable_taut_of {Φ : Set Formula} {φ : Formula}
    (h : ∀ a : Formula → Bool, φ.evalBool a = true) : Derivable Φ φ :=
  derivable_taut (taut_of_forall h)

private lemma consistent_insert_neg_of_not_derivable {Φ : Set Formula} {φ : Formula}
    (h : ¬ Derivable Φ φ) : Consistent (insert (.neg φ) Φ) := by
  intro hbot
  apply h
  have himp : Derivable Φ (.imp (.neg φ) .bot) := deduction_theorem.mp hbot
  have htaut : Derivable Φ (.imp (.imp (.neg φ) .bot) φ) :=
    derivable_taut_of fun a => by
      simp only [Formula.evalBool_imp, Formula.evalBool_neg, Formula.evalBool_bot]
      cases φ.evalBool a <;> rfl
  exact derivable_mp htaut himp

private lemma mc_deductively_closed {Γ : Set Formula} (hΓ : MaximalConsistent Γ)
    {φ : Formula} : Derivable Γ φ ↔ φ ∈ Γ := by
  constructor
  · intro hd
    have hcons : Consistent (insert φ Γ) := by
      intro hbot
      exact hΓ.1 (derivable_mp (deduction_theorem.mp hbot) hd)
    have heq : insert φ Γ = Γ := hΓ.2 _ hcons (Set.subset_insert φ Γ)
    rw [← heq]
    exact Set.mem_insert φ Γ
  · exact derivable_hyp

private lemma mc_neg_mem_iff {Γ : Set Formula} (hΓ : MaximalConsistent Γ) {φ : Formula} :
    Formula.neg φ ∈ Γ ↔ φ ∉ Γ := by
  constructor
  · intro hneg hpos
    have hexpl : Derivable Γ (.imp φ (.imp (.neg φ) .bot)) :=
      derivable_taut_of fun a => by
        simp only [Formula.evalBool_imp, Formula.evalBool_neg, Formula.evalBool_bot]
        cases φ.evalBool a <;> rfl
    exact hΓ.1 (derivable_mp (derivable_mp hexpl (derivable_hyp hpos)) (derivable_hyp hneg))
  · intro hnot
    have hcons : Consistent (insert (.neg φ) Γ) :=
      consistent_insert_neg_of_not_derivable fun hd => hnot ((mc_deductively_closed hΓ).mp hd)
    have heq : insert (.neg φ) Γ = Γ := hΓ.2 _ hcons (Set.subset_insert _ Γ)
    rw [← heq]
    exact Set.mem_insert _ Γ

private lemma derivable_box_combine {Γ : Set Formula} {α β γ : Formula}
    (ht : ∀ a : Formula → Bool, (Formula.imp α (.imp β γ)).evalBool a = true)
    (h₁ : Derivable Γ (.box α)) (h₂ : Derivable Γ (.box β)) :
    Derivable Γ (.box γ) := by
  have hbox : Provable (.box (.imp α (.imp β γ))) := necessitation (derivable_taut_of ht)
  have h1 : Derivable Γ (.imp (.box α) (.box (.imp β γ))) :=
    derivable_box_imp (derivable_of_provable hbox)
  exact derivable_mp (derivable_box_imp (derivable_mp h1 h₁)) h₂

private lemma derivable_box_mono {Γ : Set Formula} {α β : Formula}
    (ht : ∀ a : Formula → Bool, (Formula.imp α β).evalBool a = true)
    (h : Derivable Γ (.box α)) : Derivable Γ (.box β) :=
  derivable_mp (derivable_of_provable (provable_box_mono (derivable_taut_of ht))) h

private def lindenbaumSetoid (Γ : Set Formula) : Setoid Formula where
  r φ ψ := Derivable Γ (.equiv φ ψ)
  iseqv :=
    { refl := fun φ =>
        derivable_of_provable <| necessitation <| derivable_taut_of fun a => by
          simp only [Formula.evalBool_iff]
          cases φ.evalBool a <;> rfl
      symm := fun {φ ψ} h =>
        derivable_box_mono (fun a => by
          simp only [Formula.evalBool_imp, Formula.evalBool_iff]
          cases φ.evalBool a <;> cases ψ.evalBool a <;> rfl) h
      trans := fun {φ ψ χ} h₁ h₂ =>
        derivable_box_combine (fun a => by
          simp only [Formula.evalBool_imp, Formula.evalBool_iff]
          cases φ.evalBool a <;> cases ψ.evalBool a <;> cases χ.evalBool a <;> rfl) h₁ h₂ }

private abbrev LindenbaumCarrier (Γ : Set Formula) : Type :=
  Quotient (lindenbaumSetoid Γ)

private def mkQ (Γ : Set Formula) (φ : Formula) : LindenbaumCarrier Γ :=
  Quotient.mk (lindenbaumSetoid Γ) φ

private lemma mkQ_eq_iff {Γ : Set Formula} {φ ψ : Formula} :
    mkQ Γ φ = mkQ Γ ψ ↔ Derivable Γ (.equiv φ ψ) :=
  Quotient.eq (r := lindenbaumSetoid Γ)

private lemma mkQ_eq_of_taut {Γ : Set Formula} {φ ψ : Formula}
    (ht : ∀ a : Formula → Bool, (Formula.iff φ ψ).evalBool a = true) :
    mkQ Γ φ = mkQ Γ ψ :=
  mkQ_eq_iff.mpr (derivable_of_provable (necessitation (derivable_taut_of ht)))

private lemma equiv_or {Γ : Set Formula} {φ₁ ψ₁ φ₂ ψ₂ : Formula}
    (h₁ : Derivable Γ (.equiv φ₁ ψ₁)) (h₂ : Derivable Γ (.equiv φ₂ ψ₂)) :
    Derivable Γ (.equiv (φ₁.or φ₂) (ψ₁.or ψ₂)) :=
  derivable_box_combine (fun a => by
    simp only [Formula.evalBool_imp, Formula.evalBool_iff, Formula.evalBool_or]
    cases φ₁.evalBool a <;> cases ψ₁.evalBool a <;>
      cases φ₂.evalBool a <;> cases ψ₂.evalBool a <;> rfl) h₁ h₂

private lemma equiv_and {Γ : Set Formula} {φ₁ ψ₁ φ₂ ψ₂ : Formula}
    (h₁ : Derivable Γ (.equiv φ₁ ψ₁)) (h₂ : Derivable Γ (.equiv φ₂ ψ₂)) :
    Derivable Γ (.equiv (φ₁.and φ₂) (ψ₁.and ψ₂)) :=
  derivable_box_combine (fun a => by
    simp only [Formula.evalBool_imp, Formula.evalBool_iff, Formula.evalBool_and]
    cases φ₁.evalBool a <;> cases ψ₁.evalBool a <;>
      cases φ₂.evalBool a <;> cases ψ₂.evalBool a <;> rfl) h₁ h₂

private lemma equiv_sdiff {Γ : Set Formula} {φ₁ ψ₁ φ₂ ψ₂ : Formula}
    (h₁ : Derivable Γ (.equiv φ₁ ψ₁)) (h₂ : Derivable Γ (.equiv φ₂ ψ₂)) :
    Derivable Γ (.equiv (φ₁.and φ₂.neg) (ψ₁.and ψ₂.neg)) :=
  derivable_box_combine (fun a => by
    simp only [Formula.evalBool_imp, Formula.evalBool_iff, Formula.evalBool_and,
      Formula.evalBool_neg]
    cases φ₁.evalBool a <;> cases ψ₁.evalBool a <;>
      cases φ₂.evalBool a <;> cases ψ₂.evalBool a <;> rfl) h₁ h₂

private lemma equiv_imp {Γ : Set Formula} {φ₁ ψ₁ φ₂ ψ₂ : Formula}
    (h₁ : Derivable Γ (.equiv φ₁ ψ₁)) (h₂ : Derivable Γ (.equiv φ₂ ψ₂)) :
    Derivable Γ (.equiv (.imp φ₁ φ₂) (.imp ψ₁ ψ₂)) :=
  derivable_mp (derivable_mp (derivable_of_provable (provable_equiv_imp φ₁ ψ₁ φ₂ ψ₂)) h₁) h₂

private lemma equiv_box_imp_iff {Γ : Set Formula} {φ₁ ψ₁ φ₂ ψ₂ : Formula}
    (h₁ : Derivable Γ (.equiv φ₁ ψ₁)) (h₂ : Derivable Γ (.equiv φ₂ ψ₂)) :
    Derivable Γ (.box (.imp φ₁ φ₂)) ↔ Derivable Γ (.box (.imp ψ₁ ψ₂)) := by
  have heq := equiv_imp h₁ h₂
  have hbox := derivable_mp (derivable_of_provable (provable_equiv_box _ _)) heq
  have hiff := derivable_mp (derivable_of_provable (provable_box_imp_self _)) hbox
  constructor
  · intro h
    have hfwd : Derivable Γ (.imp (.iff (.box (.imp φ₁ φ₂)) (.box (.imp ψ₁ ψ₂)))
        (.imp (.box (.imp φ₁ φ₂)) (.box (.imp ψ₁ ψ₂)))) :=
      derivable_taut_of fun a => by
        simp only [Formula.evalBool_imp, Formula.evalBool_iff]
        cases (Formula.box (.imp φ₁ φ₂)).evalBool a <;>
          cases (Formula.box (.imp ψ₁ ψ₂)).evalBool a <;> rfl
    exact derivable_mp (derivable_mp hfwd hiff) h
  · intro h
    have hbwd : Derivable Γ (.imp (.iff (.box (.imp φ₁ φ₂)) (.box (.imp ψ₁ ψ₂)))
        (.imp (.box (.imp ψ₁ ψ₂)) (.box (.imp φ₁ φ₂)))) :=
      derivable_taut_of fun a => by
        simp only [Formula.evalBool_imp, Formula.evalBool_iff]
        cases (Formula.box (.imp φ₁ φ₂)).evalBool a <;>
          cases (Formula.box (.imp ψ₁ ψ₂)).evalBool a <;> rfl
    exact derivable_mp (derivable_mp hbwd hiff) h

private local instance instBooleanAlgebraLindenbaum (Γ : Set Formula) :
    BooleanAlgebra (LindenbaumCarrier Γ) where
  sup := Quotient.lift₂ (fun φ ψ => mkQ Γ (φ.or ψ)) fun _ _ _ _ h₁ h₂ =>
    Quotient.sound (equiv_or h₁ h₂)
  inf := Quotient.lift₂ (fun φ ψ => mkQ Γ (φ.and ψ)) fun _ _ _ _ h₁ h₂ =>
    Quotient.sound (equiv_and h₁ h₂)
  compl := Quotient.lift (fun φ => mkQ Γ (.neg φ)) fun _ _ h =>
    Quotient.sound (derivable_mp (derivable_of_provable (provable_equiv_neg _ _)) h)
  sdiff := Quotient.lift₂ (fun φ ψ => mkQ Γ (φ.and ψ.neg)) fun _ _ _ _ h₁ h₂ =>
    Quotient.sound (equiv_sdiff h₁ h₂)
  himp := Quotient.lift₂ (fun φ ψ => mkQ Γ (.imp φ ψ)) fun _ _ _ _ h₁ h₂ =>
    Quotient.sound (equiv_imp h₁ h₂)
  top := mkQ Γ .top
  bot := mkQ Γ .bot
  le := Quotient.lift₂ (fun φ ψ => Derivable Γ (.box (.imp φ ψ))) fun _ _ _ _ h₁ h₂ =>
    propext (equiv_box_imp_iff h₁ h₂)
  le_refl := fun a => Quotient.inductionOn a fun φ =>
    derivable_of_provable <| necessitation <| derivable_taut_of fun v => by
      simp only [Formula.evalBool_imp]; cases φ.evalBool v <;> rfl
  le_trans := fun a b c => Quotient.inductionOn₃ a b c fun φ ψ χ h₁ h₂ =>
    derivable_box_combine (fun v => by
      simp only [Formula.evalBool_imp]
      cases φ.evalBool v <;> cases ψ.evalBool v <;> cases χ.evalBool v <;> rfl) h₁ h₂
  le_antisymm := fun a b => Quotient.inductionOn₂ a b fun φ ψ h₁ h₂ =>
    mkQ_eq_iff.mpr <| derivable_box_combine (fun v => by
      simp only [Formula.evalBool_imp, Formula.evalBool_iff]
      cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl) h₁ h₂
  le_sup_left := fun a b => Quotient.inductionOn₂ a b fun φ ψ =>
    derivable_of_provable <| necessitation <| derivable_taut_of fun v => by
      simp only [Formula.evalBool_imp, Formula.evalBool_or]
      cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
  le_sup_right := fun a b => Quotient.inductionOn₂ a b fun φ ψ =>
    derivable_of_provable <| necessitation <| derivable_taut_of fun v => by
      simp only [Formula.evalBool_imp, Formula.evalBool_or]
      cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
  sup_le := fun a b c => Quotient.inductionOn₃ a b c fun φ ψ χ h₁ h₂ =>
    derivable_box_combine (fun v => by
      simp only [Formula.evalBool_imp, Formula.evalBool_or]
      cases φ.evalBool v <;> cases ψ.evalBool v <;> cases χ.evalBool v <;> rfl) h₁ h₂
  inf_le_left := fun a b => Quotient.inductionOn₂ a b fun φ ψ =>
    derivable_of_provable <| necessitation <| derivable_taut_of fun v => by
      simp only [Formula.evalBool_imp, Formula.evalBool_and]
      cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
  inf_le_right := fun a b => Quotient.inductionOn₂ a b fun φ ψ =>
    derivable_of_provable <| necessitation <| derivable_taut_of fun v => by
      simp only [Formula.evalBool_imp, Formula.evalBool_and]
      cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
  le_inf := fun a b c => Quotient.inductionOn₃ a b c fun φ ψ χ h₁ h₂ =>
    derivable_box_combine (fun v => by
      simp only [Formula.evalBool_imp, Formula.evalBool_and]
      cases φ.evalBool v <;> cases ψ.evalBool v <;> cases χ.evalBool v <;> rfl) h₁ h₂
  le_sup_inf := fun a b c => Quotient.inductionOn₃ a b c fun φ ψ χ =>
    derivable_of_provable <| necessitation <| derivable_taut_of fun v => by
      simp only [Formula.evalBool_imp, Formula.evalBool_or, Formula.evalBool_and]
      cases φ.evalBool v <;> cases ψ.evalBool v <;> cases χ.evalBool v <;> rfl
  inf_compl_le_bot := fun a => Quotient.inductionOn a fun φ =>
    derivable_of_provable <| necessitation <| derivable_taut_of fun v => by
      simp only [Formula.evalBool_imp, Formula.evalBool_and, Formula.evalBool_neg,
        Formula.evalBool_bot]
      cases φ.evalBool v <;> rfl
  top_le_sup_compl := fun a => Quotient.inductionOn a fun φ =>
    derivable_of_provable <| necessitation <| derivable_taut_of fun v => by
      simp only [Formula.evalBool_imp, Formula.evalBool_or, Formula.evalBool_neg,
        Formula.evalBool_top]
      cases φ.evalBool v <;> rfl
  le_top := fun a => Quotient.inductionOn a fun φ =>
    derivable_of_provable <| necessitation <| derivable_taut_of fun v => by
      simp only [Formula.evalBool_imp, Formula.evalBool_top]
      cases φ.evalBool v <;> rfl
  bot_le := fun a => Quotient.inductionOn a fun φ =>
    derivable_of_provable <| necessitation <| derivable_taut_of fun v => by
      simp only [Formula.evalBool_imp, Formula.evalBool_bot]
      cases φ.evalBool v <;> rfl
  sdiff_eq := fun a b => Quotient.inductionOn₂ a b fun _ _ => rfl
  himp_eq := fun a b => Quotient.inductionOn₂ a b fun φ ψ =>
    mkQ_eq_of_taut fun v => by
      simp only [Formula.evalBool_iff, Formula.evalBool_imp, Formula.evalBool_or,
        Formula.evalBool_neg]
      cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl

private def lindenbaumBox (Γ : Set Formula) : LindenbaumCarrier Γ → LindenbaumCarrier Γ :=
  Quotient.lift (fun φ => mkQ Γ (.box φ)) fun _ _ h =>
    Quotient.sound (derivable_mp (derivable_of_provable (provable_equiv_box _ _)) h)

private def lindenbaumKnow (Γ : Set Formula) : LindenbaumCarrier Γ → LindenbaumCarrier Γ :=
  Quotient.lift (fun φ => mkQ Γ (.know φ)) fun _ _ h =>
    Quotient.sound (derivable_mp (derivable_of_provable (provable_equiv_know _ _)) h)

private def lindenbaumBel (Γ : Set Formula) : LindenbaumCarrier Γ → LindenbaumCarrier Γ :=
  Quotient.lift (fun φ => mkQ Γ (.bel φ)) fun _ _ h =>
    Quotient.sound (derivable_mp (derivable_of_provable (provable_equiv_bel _ _)) h)

private lemma lindenbaum_mem_congr {Γ : Set Formula} (hΓ : MaximalConsistent Γ)
    {φ ψ : Formula} (h : Derivable Γ (.equiv φ ψ)) : φ ∈ Γ ↔ ψ ∈ Γ := by
  have hiff : Derivable Γ (.iff φ ψ) :=
    derivable_mp (derivable_of_provable (provable_box_imp_self _)) h
  constructor
  · intro hφ
    have hfwd : Derivable Γ (.imp (.iff φ ψ) (.imp φ ψ)) :=
      derivable_taut_of fun v => by
        simp only [Formula.evalBool_imp, Formula.evalBool_iff]
        cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
    exact (mc_deductively_closed hΓ).mp (derivable_mp (derivable_mp hfwd hiff) (derivable_hyp hφ))
  · intro hψ
    have hbwd : Derivable Γ (.imp (.iff φ ψ) (.imp ψ φ)) :=
      derivable_taut_of fun v => by
        simp only [Formula.evalBool_imp, Formula.evalBool_iff]
        cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
    exact (mc_deductively_closed hΓ).mp (derivable_mp (derivable_mp hbwd hiff) (derivable_hyp hψ))

private def lindenbaumTruePred {Γ : Set Formula} (hΓ : MaximalConsistent Γ) :
    LindenbaumCarrier Γ → Prop :=
  Quotient.lift (· ∈ Γ) fun _ _ h => propext (lindenbaum_mem_congr hΓ h)

private def lindenbaumTrueFilter {Γ : Set Formula} (hΓ : MaximalConsistent Γ) :
    BoolUltrafilter (LindenbaumCarrier Γ) :=
  let S : Set (LindenbaumCarrier Γ) := {a | lindenbaumTruePred hΓ a}
  have hS : Order.IsPFilter S := by
    refine Order.IsPFilter.of_def ?_ ?_ ?_
    · refine ⟨⊤, ?_⟩
      change Formula.top ∈ Γ
      exact (mc_deductively_closed hΓ).mp <| derivable_taut_of fun _ => by simp
    · intro a ha b hb
      refine ⟨a ⊓ b, ?_, inf_le_left, inf_le_right⟩
      refine Quotient.inductionOn₂ a b (fun φ ψ hφ hψ => ?_) ha hb
      change φ.and ψ ∈ Γ
      have hcomb : Derivable Γ (.imp φ (.imp ψ (φ.and ψ))) :=
        derivable_taut_of fun v => by
          simp only [Formula.evalBool_imp, Formula.evalBool_and]
          cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl
      exact (mc_deductively_closed hΓ).mp
        (derivable_mp (derivable_mp hcomb (derivable_hyp hφ)) (derivable_hyp hψ))
    · intro a b hab ha
      refine Quotient.inductionOn₂ a b (fun φ ψ hle hφ => ?_) hab ha
      have himp : Derivable Γ (.imp φ ψ) :=
        derivable_mp (derivable_of_provable (provable_box_imp_self _)) hle
      exact (mc_deductively_closed hΓ).mp (derivable_mp himp (derivable_hyp hφ))
  BoolUltrafilter.ofMemOrComplMem hS.toPFilter
    (fun hbot => hΓ.1 (derivable_hyp hbot))
    (fun a => Quotient.inductionOn a fun φ => by
      by_cases hφ : φ ∈ Γ
      · exact Or.inl hφ
      · exact Or.inr ((mc_neg_mem_iff hΓ).mpr hφ))

private lemma lindenbaum_eq_top_iff_box_mem {Γ : Set Formula} (hΓ : MaximalConsistent Γ)
    (φ : Formula) : mkQ Γ φ = ⊤ ↔ Formula.box φ ∈ Γ := by
  rw [show (⊤ : LindenbaumCarrier Γ) = mkQ Γ .top from rfl, mkQ_eq_iff,
    mc_deductively_closed hΓ]
  have h650 : Derivable Γ (.iff (.box φ) (.equiv φ .top)) :=
    derivable_of_provable (box_iff_equiv_top φ)
  constructor
  · intro heq
    have hbwd : Derivable Γ (.imp (.iff (.box φ) (.equiv φ .top))
        (.imp (.equiv φ .top) (.box φ))) :=
      derivable_taut_of fun v => by
        simp only [Formula.evalBool_imp, Formula.evalBool_iff]
        cases φ.box.evalBool v <;> cases (φ.equiv .top).evalBool v <;> rfl
    exact (mc_deductively_closed hΓ).mp
      (derivable_mp (derivable_mp hbwd h650) (derivable_hyp heq))
  · intro hbox
    have hfwd : Derivable Γ (.imp (.iff (.box φ) (.equiv φ .top))
        (.imp (.box φ) (.equiv φ .top))) :=
      derivable_taut_of fun v => by
        simp only [Formula.evalBool_imp, Formula.evalBool_iff]
        cases φ.box.evalBool v <;> cases (φ.equiv .top).evalBool v <;> rfl
    exact (mc_deductively_closed hΓ).mp
      (derivable_mp (derivable_mp hfwd h650) (derivable_hyp hbox))

private lemma modal_op_isPFilter {α : Type*} [BooleanAlgebra α]
    (op : α → α) (htop : op ⊤ = ⊤) (hdist : ∀ a b : α, op (a ⇨ b) ≤ op a ⇨ op b)
    (U : BoolUltrafilter α) : Order.IsPFilter {a : α | op a ∈ U} := by
  have hmono : ∀ {a b : α}, a ≤ b → op a ≤ op b := by
    intro a b hab
    have h1 : op (a ⇨ b) = ⊤ := by rw [himp_eq_top_iff.mpr hab, htop]
    have h2 : ⊤ ≤ op a ⇨ op b := h1 ▸ hdist a b
    exact himp_eq_top_iff.mp (top_le_iff.mp h2)
  have hinf : ∀ a b : α, op a ⊓ op b ≤ op (a ⊓ b) := by
    intro a b
    have h1 : a ⇨ (b ⇨ (a ⊓ b)) = ⊤ := by
      rw [himp_eq_top_iff, le_himp_iff]
    have h2 : op a ≤ op (b ⇨ (a ⊓ b)) := by
      have := hdist a (b ⇨ (a ⊓ b))
      rw [h1, htop, top_le_iff, himp_eq_top_iff] at this
      exact this
    have h3 : op a ≤ op b ⇨ op (a ⊓ b) := h2.trans (hdist b (a ⊓ b))
    exact le_himp_iff.mp h3
  refine Order.IsPFilter.of_def ?_ ?_ ?_
  · exact ⟨⊤, by rw [Set.mem_ofPred_eq, htop]; exact U.top_mem⟩
  · intro a ha b hb
    refine ⟨a ⊓ b, ?_, inf_le_left, inf_le_right⟩
    exact U.mem_of_le (hinf a b) (U.inf_mem_iff.mpr ⟨ha, hb⟩)
  · intro a b hab ha
    exact U.mem_of_le (hmono hab) ha

private def lindenbaumModel {Γ : Set Formula} (hΓ : MaximalConsistent Γ) : Model.{0} where
  Carrier := LindenbaumCarrier Γ
  boolAlg := instBooleanAlgebraLindenbaum Γ
  trueFilter := lindenbaumTrueFilter hΓ
  boxOp := lindenbaumBox Γ
  belOp := lindenbaumBel Γ
  knowOp := lindenbaumKnow Γ
  boxOp_top := by
    change mkQ Γ (.box .top) = ⊤
    rw [lindenbaum_eq_top_iff_box_mem hΓ]
    exact (mc_deductively_closed hΓ).mp <|
      derivable_of_provable <| necessitation <| necessitation <|
        derivable_taut_of fun _ => by simp
  boxOp_eq_bot_of_ne_top := by
    intro a
    refine Quotient.inductionOn a fun φ hne => ?_
    have hnotbox : Formula.box φ ∉ Γ := fun h => hne ((lindenbaum_eq_top_iff_box_mem hΓ φ).mpr h)
    have hnegbox : Formula.neg (.box φ) ∈ Γ := (mc_neg_mem_iff hΓ).mpr hnotbox
    have hboxneg : Formula.box (.neg (.box φ)) ∈ Γ :=
      (mc_deductively_closed hΓ).mp <|
        derivable_mp (derivable_ax (.boxFive φ)) (derivable_hyp hnegbox)
    have hctop : (mkQ Γ (.box φ))ᶜ = ⊤ :=
      (lindenbaum_eq_top_iff_box_mem hΓ (.neg (.box φ))).mpr hboxneg
    calc lindenbaumBox Γ (mkQ Γ φ) = ((mkQ Γ (.box φ))ᶜ)ᶜ := (compl_compl _).symm
      _ = ⊤ᶜ := by rw [hctop]
      _ = ⊥ := compl_top
  knowSet_isPFilter := fun U =>
    modal_op_isPFilter (lindenbaumKnow Γ)
      (by
        change mkQ Γ (.know .top) = mkQ Γ .top
        rw [mkQ_eq_iff]
        have hKtop : Provable (.know .top) :=
          derivable_mp (derivable_ax (.boxImpKnow .top))
            (necessitation (derivable_taut_of fun _ => by simp))
        have hiff : Provable (.iff (.know .top) .top) :=
          derivable_mp (derivable_taut_of fun v => by
            simp only [Formula.evalBool_imp, Formula.evalBool_iff, Formula.evalBool_top]
            cases (Formula.know .top).evalBool v <;> rfl) hKtop
        exact derivable_of_provable (necessitation hiff))
      (fun a b => Quotient.inductionOn₂ a b fun φ ψ =>
        derivable_an (.knowDist φ ψ))
      U
  belSet_isPFilter := fun U =>
    modal_op_isPFilter (lindenbaumBel Γ)
      (by
        change mkQ Γ (.bel .top) = mkQ Γ .top
        rw [mkQ_eq_iff]
        have hBtop : Provable (.bel .top) :=
          derivable_mp (provable_box_imp_bel .top)
            (necessitation (derivable_taut_of fun _ => by simp))
        have hiff : Provable (.iff (.bel .top) .top) :=
          derivable_mp (derivable_taut_of fun v => by
            simp only [Formula.evalBool_imp, Formula.evalBool_iff, Formula.evalBool_top]
            cases (Formula.bel .top).evalBool v <;> rfl) hBtop
        exact derivable_of_provable (necessitation hiff))
      (fun a b => Quotient.inductionOn₂ a b fun φ ψ =>
        derivable_an (.belDist φ ψ))
      U
  belSet_proper := fun U hbot => by
    have hBbot : lindenbaumBel Γ ⊥ = ⊥ := by
      change mkQ Γ (.bel .bot) = mkQ Γ .bot
      rw [mkQ_eq_iff]
      have hneg : Provable (.neg (.bel .bot)) := derivable_ax .belCons
      have hiff : Provable (.iff (.bel .bot) .bot) :=
        derivable_mp (derivable_taut_of fun v => by
          simp only [Formula.evalBool_imp, Formula.evalBool_neg, Formula.evalBool_iff,
            Formula.evalBool_bot]
          cases (Formula.bel .bot).evalBool v <;> rfl) hneg
      exact derivable_of_provable (necessitation hiff)
    rw [Set.mem_ofPred_eq, hBbot] at hbot
    exact U.bot_notMem hbot
  knowSet_subset_self := fun U a ha => by
    have hle : lindenbaumKnow Γ a ≤ a :=
      Quotient.inductionOn a fun φ => derivable_an (.factivity φ)
    exact U.mem_of_le hle ha
  knowSet_subset_belSet := fun U a ha => by
    have hle : lindenbaumKnow Γ a ≤ lindenbaumBel Γ a :=
      Quotient.inductionOn a fun φ => derivable_an (.knowImpBel φ)
    exact U.mem_of_le hle ha

/-- Every consistent set of formulas is satisfiable in an algebraic model (in any universe `u`). -/
theorem satisfiable_of_consistent {Ψ : Set Formula} (hΨ : Consistent Ψ) :
    ∃ (M : Model.{u}) (γ : ℕ → M.Carrier), M.SatisfiesSet γ Ψ := by
  rcases exists_maximalConsistent_superset hΨ with ⟨Γ, hΨΓ, hΓ⟩
  let M₀ := lindenbaumModel hΓ
  let γ₀ : ℕ → M₀.Carrier := fun n => mkQ Γ (.var n)
  have heval : ∀ φ : Formula, M₀.eval γ₀ φ = mkQ Γ φ := by
    intro φ
    induction φ with
    | var n => rfl
    | neg φ ih =>
      change (M₀.eval γ₀ φ)ᶜ = mkQ Γ (.neg φ)
      rw [ih]; rfl
    | imp φ ψ ih₁ ih₂ =>
      change (M₀.eval γ₀ φ ⇨ M₀.eval γ₀ ψ) = mkQ Γ (.imp φ ψ)
      rw [ih₁, ih₂]; rfl
    | box φ ih =>
      change lindenbaumBox Γ (M₀.eval γ₀ φ) = mkQ Γ (.box φ)
      rw [ih]; rfl
    | know φ ih =>
      change lindenbaumKnow Γ (M₀.eval γ₀ φ) = mkQ Γ (.know φ)
      rw [ih]; rfl
    | bel φ ih =>
      change lindenbaumBel Γ (M₀.eval γ₀ φ) = mkQ Γ (.bel φ)
      rw [ih]; rfl
  have hsat₀ : M₀.SatisfiesSet γ₀ Ψ := by
    rw [Model.satisfiesSet_iff]
    intro φ hφ
    rw [Model.satisfies_iff, heval φ]
    exact (BoolUltrafilter.mem_ofMemOrComplMem _ _ _).mpr (hΨΓ hφ)
  rcases Model.exists_ulift.{u, 0} M₀ γ₀ with ⟨M, γ, hiff⟩
  refine ⟨M, γ, (Model.satisfiesSet_iff M γ Ψ).mpr ?_⟩
  exact fun φ hφ => (hiff φ).mpr ((Model.satisfiesSet_iff M₀ γ₀ Ψ).mp hsat₀ φ hφ)

/-- **Theorem 3.8 (`\label{660}`, Completeness)**: Algebraic logical consequence `Φ ⊩ φ` implies
derivability `Φ ⊢ φ`. -/
theorem completeness {Φ : Set Formula} {φ : Formula} (h : SemConseq.{u} Φ φ) :
    Derivable Φ φ := by
  by_contra hnot
  have hcons : Consistent (insert (.neg φ) Φ) := consistent_insert_neg_of_not_derivable hnot
  rcases satisfiable_of_consistent.{u} hcons with ⟨M, γ, hsat⟩
  rw [Model.satisfiesSet_iff] at hsat
  have hΦ : M.SatisfiesSet γ Φ :=
    (Model.satisfiesSet_iff M γ Φ).mpr fun ψ hψ => hsat ψ (Set.mem_insert_of_mem _ hψ)
  have hφ : M.Satisfies γ φ := (semConseq_iff.mp h) M γ hΦ
  have hneg : M.Satisfies γ (.neg φ) := hsat (.neg φ) (Set.mem_insert _ Φ)
  exact (M.satisfies_neg_iff γ φ).mp hneg hφ

/-- Soundness and completeness of `S5BKE` with respect to algebraic semantics:
`Φ ⊢ φ ↔ Φ ⊩ φ`. -/
theorem derivable_iff_semConseq {Φ : Set Formula} {φ : Formula} :
    Derivable Φ φ ↔ SemConseq.{u} Φ φ :=
  ⟨soundness, completeness⟩

end Papers.arxiv_2304_01283
