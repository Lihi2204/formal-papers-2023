module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Game semantics for the
   constructive $\mu$-calculus", arXiv:2308.16697v1, https://arxiv.org/abs/2308.16697v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16697.MuIS5

import Mathlib.Order.Zorn

/-!
# Canonical $\mu\mathsf{IS5}$-Model, Truth Lemma, and Completeness on Collapsible Formulas

Formalization under standard Lean axioms of Section 5.3 of `arXiv:2308.16697v1`: prime consistent
$\mu\mathsf{IS5}$-theories, the canonical $\mu\mathsf{IS5}$-model $M_c$, unconditional equivalence
and backward confluence of $\equiv_c$, verification that $M_c$ is an $\mathsf{IS5}$-model, the
4-world counterexample to setting $\Sigma := \Gamma^\Box$ directly on $\mu\mathsf{IS5}$-theories,
the repaired Truth Lemma on $M_c$, and completeness of $\mu\mathsf{IS5}$ on closed collapsible
formulas.

## Main declarations

- `MuIS5Entails`: finitary entailment from sets of well-formed $\mu$-formulas over `MuIS5Provable`,
  deduction (`MuIS5Entails.deduct`), and finite-list characterization
  (`MuIS5Entails.iff_exists_list`, `MuIS5Entails.compact_union_dia`).
- `IsMuIS5Theory`, `CanonicalMuIS5World`, `canonicalMuIS5Le`, `canonicalMuIS5Rel`,
  `canonicalMuIS5Val`, `exists_isMuIS5Theory_extension_notMem`: prime consistent
  $\mu\mathsf{IS5}$-theories, canonical worlds $W_c$, canonical relations $\preceq_c, \equiv_c$,
  and Zorn extension.
- `canonicalMuIS5Rel_isEquivRel`, `exists_canonicalMuIS5_world_le_and_rel`,
  `canonicalMuIS5Rel_isBackwardConfluent`, `canonicalMuIS5Model`: unconditional proofs of Lemmas
  18, 19, and 20 for the canonical $\mu\mathsf{IS5}$-model $M_c$.
- `counterexampleMuIS5Theory`, `counterexampleMuIS5Theory_isMuIS5Theory`,
  `counterexample_muIS5_boxSet_not_prime`, `counterexample_no_rel_muIS5Theory_omits_true`: 4-world
  counterexample showing $\Gamma^\Box$ fails primality and no $\equiv_c$-related
  $\mu\mathsf{IS5}$-theory can omit $P$ without extending $\Gamma$.
- `muIS5_truthLemma_box_witness`, `muIS5_truthLemma_dia_witness`,
  `canonicalMuIS5Model_truthSet_modal_iff`, `canonicalMuIS5Model_truthSet_collapsible_iff`:
  repaired Truth Lemma on $M_c$ for all modal formulas and closed collapsible $\mu$-formulas.
- `muIS5Provable_iff_is5Provable_collapseToModal`, `muIS5_completeness_collapsible`,
  `example_muIS5_collapsible_benchmark`: completeness of $\mu\mathsf{IS5}$ on closed collapsible
  formulas via Zorn extension in $M_c$, and non-vacuous benchmark witnesses.

## Source correspondence

- `mu-game-semantics.tex` (`\label{sec::mu-is5}`, L999–1222):
  - $\mu\mathsf{IS5}$-theories and canonical model $M_c$ (L1000–1013): `IsMuIS5Theory`,
    `CanonicalMuIS5World`, `canonicalMuIS5Le`, `canonicalMuIS5Rel`, `canonicalMuIS5Val`,
    `canonicalMuIS5Model`.
  - `\label{lem::equiv_is_equiv}` (Lemma 18, L1015–1044): `canonicalMuIS5Rel_isEquivRel`.
  - `\label{lem::equiv_is_confluent}` (Lemma 19, L1046–1085):
    `exists_canonicalMuIS5_world_le_and_rel`, `canonicalMuIS5Rel_isBackwardConfluent`.
  - `\label{lem::mc-is-canonical}` (Lemma 20, L1088–1098): `canonicalMuIS5Model`.
  - `\label{lem::truth-lemma}` (Lemma 21, L1102–1214): `canonicalMuIS5Model_truthSet_modal_iff`,
    `canonicalMuIS5Model_truthSet_collapsible_iff`.
  - `\label{thm::completeness-muisf}` (Theorem 13, L897–900, L1216–1222):
    `muIS5_completeness_collapsible`.

## Formalization Notes

- In Lemma 19 (`\label{lem::equiv_is_confluent}`, L1065–1077), the primality check switches between
  $\Sigma$ and $\Phi$; `exists_canonicalMuIS5_world_le_and_rel` proves primality directly via
  `MuIS5Entails.box_or_distrib` and `IsMuIS5Theory.or_mem`.
- In Lemma 21 (`\label{lem::truth-lemma}`, L1161–1172), setting $\Sigma := \Gamma^\Box$ fails on
  $\mu\mathsf{IS5}$-theories (`counterexample_muIS5_boxSet_not_prime`,
  `counterexample_no_rel_muIS5Theory_omits_true`); `muIS5_truthLemma_box_witness` extends
  $\Gamma^\Box$ to a prime $\mu\mathsf{IS5}$-theory $\Xi$ omitting $\psi$ and constructs
  $\Delta \supseteq \Gamma$ with $\Delta \equiv_c \Xi$.
- Because unrestricted provable collapse fails (`disproof_muIS5Collapse_phiNegImp`,
  `disproof_muIS5Collapse_phiPosMu`), the fixed-point cases of Lemma 21 (`L1198–1211`) and the
  completeness argument of Theorem 13 (`L1216–1222`) establish Truth Lemma and completeness on the
  closed collapsible fragment `Formula.IsCollapsible`.
-/

@[expose] public section

namespace Papers.arxiv_2308_16697

universe u v w

/-! ### Finitary Entailment in $\mu\mathsf{IS5}$ -/

/-- Finitary Hilbert entailment in $\mu\mathsf{IS5}$ from a set of well-formed formulas `Γ`. -/
inductive MuIS5Entails {P : Type u} {V : Type v} [DecidableEq V]
    (Γ : Set (Formula P V)) : Formula P V → Prop
  /-- Every `MuIS5Provable` theorem is entailed by `Γ`. -/
  | of_provable {φ : Formula P V} : MuIS5Provable φ → MuIS5Entails Γ φ
  /-- Every well-formed formula in `Γ` is entailed by `Γ`. -/
  | hyp {φ : Formula P V} : φ ∈ Γ → φ.IsWf → MuIS5Entails Γ φ
  /-- Closure under modus ponens. -/
  | mp {φ ψ : Formula P V} :
      MuIS5Entails Γ (φ.imp ψ) → MuIS5Entails Γ φ → MuIS5Entails Γ ψ

namespace MuIS5Entails

variable {P : Type u} {V : Type v} [DecidableEq V]

/-- Every formula entailed via `MuIS5Entails` is syntactically well-formed. -/
lemma isWf {Γ : Set (Formula P V)} {φ : Formula P V} (h : MuIS5Entails Γ φ) : φ.IsWf := by
  induction h with
  | of_provable hp => exact hp.isWf
  | hyp _ hw => exact hw
  | mp _ _ ih _ => exact ih.2

/-- Monotonicity of `MuIS5Entails` in the assumption set. -/
lemma mono {Γ Δ : Set (Formula P V)} (hsub : Γ ⊆ Δ) {φ : Formula P V}
    (h : MuIS5Entails Γ φ) : MuIS5Entails Δ φ := by
  induction h with
  | of_provable hp => exact of_provable hp
  | hyp hm hw => exact hyp (hsub hm) hw
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂

/-- Deduction theorem for `MuIS5Entails`. -/
theorem deduct {Γ : Set (Formula P V)} {φ ψ : Formula P V}
    (h : MuIS5Entails (insert φ Γ) ψ) (hφ : φ.IsWf) : MuIS5Entails Γ (φ.imp ψ) := by
  induction h with
  | of_provable hp => exact mp (of_provable (MuIS5Provable.K hp.isWf hφ)) (of_provable hp)
  | hyp hmem hw =>
      rcases hmem with rfl | hΓ
      · exact of_provable (MuIS5Provable.imp_refl hφ)
      · exact mp (of_provable (MuIS5Provable.K hw hφ)) (hyp hΓ hw)
  | mp _ h₂ ih₁ ih₂ =>
      exact mp (mp (of_provable (MuIS5Provable.S hφ h₂.isWf ih₁.isWf.2.2)) ih₁) ih₂

/-- Entailment from the empty set coincides with `MuIS5Provable`. -/
lemma provable_of_empty {φ : Formula P V} (h : MuIS5Entails (∅ : Set (Formula P V)) φ) :
    MuIS5Provable φ := by
  induction h with
  | of_provable hp => exact hp
  | hyp hmem _ => exact False.elim hmem
  | mp _ _ ih₁ ih₂ => exact MuIS5Provable.mp ih₁ ih₂

/-- Finite-list compactness for `MuIS5Entails`. -/
lemma compact_list {Γ : Set (Formula P V)} {φ : Formula P V} (h : MuIS5Entails Γ φ) :
    ∃ l : List (Formula P V), (∀ ψ ∈ l, ψ ∈ Γ ∧ ψ.IsWf) ∧
      MuIS5Entails {ψ | ψ ∈ l} φ := by
  induction h with
  | of_provable hp => exact ⟨[], fun _ hmem ↦ by simp at hmem, of_provable hp⟩
  | hyp hmem hw =>
      exact ⟨[_], fun _ hψ ↦ by simp only [List.mem_singleton] at hψ; subst hψ; exact ⟨hmem, hw⟩,
        hyp (by simp) hw⟩
  | mp _ _ ih₁ ih₂ =>
      obtain ⟨l₁, hl₁, he₁⟩ := ih₁
      obtain ⟨l₂, hl₂, he₂⟩ := ih₂
      refine ⟨l₁ ++ l₂, fun ψ hψ ↦ ?_, mp (mono ?_ he₁) (mono ?_ he₂)⟩
      · simp only [List.mem_append] at hψ; exact hψ.elim (hl₁ ψ) (hl₂ ψ)
      · intro ψ hψ; exact List.mem_append.2 (Or.inl hψ)
      · intro ψ hψ; exact List.mem_append.2 (Or.inr hψ)

private lemma foldr_imp_isWf :
    ∀ {l : List (Formula P V)} {χ : Formula P V},
      (∀ a ∈ l, a.IsWf) → χ.IsWf → (l.foldr Formula.imp χ).IsWf
  | [], _, _, hχ => hχ
  | a :: t, _, hl, hχ => ⟨hl a (by simp), foldr_imp_isWf (fun x hx ↦ hl x (by simp [hx])) hχ⟩

private lemma foldr_imp_comm_cons_ax :
    ∀ (l : List (Formula P V)) {a χ : Formula P V},
      (∀ x ∈ l, x.IsWf) → a.IsWf → χ.IsWf →
      MuIS5Provable ((l.foldr Formula.imp (a.imp χ)).imp (a.imp (l.foldr Formula.imp χ)))
  | [], a, χ, _, ha, hχ => MuIS5Provable.imp_refl (by simp [ha, hχ])
  | b :: t, a, χ, hl, ha, hχ => by
      have hb : b.IsWf := hl b (by simp)
      have ht : ∀ x ∈ t, x.IsWf := fun x hx ↦ hl x (by simp [hx])
      have hB : (t.foldr Formula.imp (a.imp χ)).IsWf := foldr_imp_isWf ht (by simp [ha, hχ])
      have ih := foldr_imp_comm_cons_ax t ht ha hχ
      apply provable_of_empty
      refine deduct (deduct (deduct ?_ hb) ha) (by simp [hb, hB])
      exact mp (mp (of_provable ih)
        (mp (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (by simp [hb, hB])) (hyp (Set.mem_insert _ _) hb)))
        (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) ha)

/-- Commuting a single premise from the inner head of `List.foldr Formula.imp` to the front. -/
lemma foldr_imp_comm_cons {l : List (Formula P V)} {a χ : Formula P V}
    (hl : ∀ x ∈ l, x.IsWf) (ha : a.IsWf) (hχ : χ.IsWf)
    (h : MuIS5Provable (l.foldr Formula.imp (a.imp χ))) :
    MuIS5Provable (a.imp (l.foldr Formula.imp χ)) :=
  MuIS5Provable.mp (foldr_imp_comm_cons_ax l hl ha hχ) h

private lemma entails_of_provable_foldr {Γ : Set (Formula P V)}
    {l : List (Formula P V)} {χ : Formula P V}
    (hl : ∀ ψ ∈ l, ψ ∈ Γ) (hp : MuIS5Provable (l.foldr Formula.imp χ)) : MuIS5Entails Γ χ := by
  have he : MuIS5Entails Γ (l.foldr Formula.imp χ) := of_provable hp
  clear hp
  induction l generalizing χ with
  | nil => exact he
  | cons a t ih =>
      exact ih (fun ψ hψ ↦ hl ψ (by simp [hψ]))
        (mp he (hyp (hl a (by simp)) he.isWf.1))

private lemma provable_foldr_of_entails :
    ∀ {l : List (Formula P V)} {χ : Formula P V},
      (∀ ψ ∈ l, ψ.IsWf) → MuIS5Entails {ψ | ψ ∈ l} χ → MuIS5Provable (l.foldr Formula.imp χ)
  | [], _, _, h => provable_of_empty (mono (fun _ hmem ↦ by simp at hmem) h)
  | a :: t, χ, hl, h => by
      have ha : a.IsWf := hl a (by simp)
      have ht : ∀ x ∈ t, x.IsWf := fun x hx ↦ hl x (by simp [hx])
      have hd : MuIS5Entails {ψ | ψ ∈ t} (a.imp χ) :=
        deduct (mono (fun x hx ↦ by simp_all) h) ha
      exact foldr_imp_comm_cons ht ha h.isWf (provable_foldr_of_entails ht hd)

/-- Equivalence between `MuIS5Entails` and finite-list implication derivability. -/
theorem iff_exists_list {Γ : Set (Formula P V)} {φ : Formula P V} :
    MuIS5Entails Γ φ ↔
      ∃ l : List (Formula P V), (∀ ψ ∈ l, ψ ∈ Γ) ∧ MuIS5Provable (l.foldr Formula.imp φ) := by
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := compact_list h
    exact ⟨l, fun ψ hψ ↦ (hl ψ hψ).1, provable_foldr_of_entails (fun ψ hψ ↦ (hl ψ hψ).2) he⟩
  · rintro ⟨l, hl, hp⟩
    exact entails_of_provable_foldr hl hp

private lemma compact_union_dia_entails {Γ Ψ : Set (Formula P V)} {χ : Formula P V}
    (h : MuIS5Entails (Γ ∪ Formula.dia '' Ψ) χ) :
    ∃ (lΓ ls : List (Formula P V)),
      (∀ a ∈ lΓ, a ∈ Γ ∧ a.IsWf) ∧ (∀ b ∈ ls, b ∈ Ψ ∧ b.IsWf) ∧
      MuIS5Entails {x | x ∈ ls.map Formula.dia ++ lΓ} χ := by
  induction h with
  | of_provable hp =>
      exact ⟨[], [], fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, of_provable hp⟩
  | @hyp φ hmem hw =>
      rcases hmem with hΓ | ⟨b, hb, rfl⟩
      · exact ⟨[φ], [], fun _ h ↦ by simp only [List.mem_singleton] at h; subst h; exact ⟨hΓ, hw⟩,
          fun _ h ↦ by simp at h, hyp (by simp) hw⟩
      · exact ⟨[], [b], fun _ h ↦ by simp at h,
          fun _ h ↦ by simp only [List.mem_singleton] at h; subst h; exact ⟨hb, hw⟩,
          hyp (by simp) hw⟩
  | mp _ _ ih₁ ih₂ =>
      obtain ⟨lΓ₁, ls₁, hΓ₁, hs₁, he₁⟩ := ih₁
      obtain ⟨lΓ₂, ls₂, hΓ₂, hs₂, he₂⟩ := ih₂
      refine ⟨lΓ₁ ++ lΓ₂, ls₁ ++ ls₂, fun a ha ↦ ?_, fun b hb ↦ ?_, mp (mono ?_ he₁) (mono ?_ he₂)⟩
      · simp only [List.mem_append] at ha; exact ha.elim (hΓ₁ a) (hΓ₂ a)
      · simp only [List.mem_append] at hb; exact hb.elim (hs₁ b) (hs₂ b)
      · intro x hx; simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_map] at hx ⊢
        rcases hx with ⟨b, hb, rfl⟩ | hΓ
        exacts [Or.inl ⟨b, Or.inl hb, rfl⟩, Or.inr (Or.inl hΓ)]
      · intro x hx; simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_map] at hx ⊢
        rcases hx with ⟨b, hb, rfl⟩ | hΓ
        exacts [Or.inl ⟨b, Or.inr hb, rfl⟩, Or.inr (Or.inr hΓ)]

/-- Finite-list decomposition of derivations in `MuIS5Entails` from `Γ ∪ ◇''Ψ`. -/
lemma compact_union_dia {Γ Ψ : Set (Formula P V)} {χ : Formula P V}
    (h : MuIS5Entails (Γ ∪ Formula.dia '' Ψ) χ) :
    ∃ (lΓ ls : List (Formula P V)),
      (∀ a ∈ lΓ, a ∈ Γ ∧ a.IsWf) ∧ (∀ b ∈ ls, b ∈ Ψ ∧ b.IsWf) ∧
      MuIS5Provable ((ls.map Formula.dia).foldr Formula.imp (lΓ.foldr Formula.imp χ)) := by
  obtain ⟨lΓ, ls, hΓ, hs, he⟩ := compact_union_dia_entails h
  have hw : ∀ x ∈ ls.map Formula.dia ++ lΓ, x.IsWf := by
    intro x hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ⟨b, hb, rfl⟩ | ha
    · exact (hs b hb).2
    · exact (hΓ x ha).2
  have hp := provable_foldr_of_entails hw he
  rw [List.foldr_append] at hp
  exact ⟨lΓ, ls, hΓ, hs, hp⟩

/-- Composition inside the consequent in `MuIS5Provable`: from $\vdash \psi \to \chi$ deduce
$\vdash (\varphi \to \psi) \to (\varphi \to \chi)$. -/
lemma imp_comp_right_provable {φ ψ χ : Formula P V}
    (hφ : φ.IsWf) (h : MuIS5Provable (ψ.imp χ)) :
    MuIS5Provable ((φ.imp ψ).imp (φ.imp χ)) :=
  MuIS5Provable.mp (MuIS5Provable.imp_prefix hφ h.isWf.1 h.isWf.2) h

/-- Box distribution over `List.foldr Formula.imp` (implication form). -/
lemma box_foldr_imp_ax :
    ∀ (l : List (Formula P V)) {χ : Formula P V},
      (∀ a ∈ l, a.IsWf) → χ.IsWf →
      MuIS5Provable ((l.foldr Formula.imp χ).box.imp ((l.map Formula.box).foldr Formula.imp χ.box))
  | [], _, _, hχ => MuIS5Provable.imp_refl (by simp [hχ])
  | a :: t, χ, hl, hχ => by
      have ha : a.IsWf := hl a (by simp)
      have ht : ∀ x ∈ t, x.IsWf := fun x hx ↦ hl x (by simp [hx])
      have hk := MuIS5Provable.K_box ha (foldr_imp_isWf ht hχ)
      have ih := box_foldr_imp_ax t ht hχ
      exact MuIS5Provable.imp_trans hk (imp_comp_right_provable (by simp [ha]) ih)

/-- Box distribution over `List.foldr Formula.imp` in `MuIS5Provable`. -/
lemma box_foldr_imp {l : List (Formula P V)} {χ : Formula P V}
    (hl : ∀ a ∈ l, a.IsWf) (hχ : χ.IsWf) (h : MuIS5Provable (l.foldr Formula.imp χ)) :
    MuIS5Provable ((l.map Formula.box).foldr Formula.imp χ.box) :=
  MuIS5Provable.mp (box_foldr_imp_ax l hl hχ) (MuIS5Provable.nec h)

private lemma foldr_imp_map_conseq_ax :
    ∀ (l : List (Formula P V)) {ψ χ : Formula P V},
      (∀ a ∈ l, a.IsWf) → MuIS5Provable (ψ.imp χ) →
      MuIS5Provable ((l.foldr Formula.imp ψ).imp (l.foldr Formula.imp χ))
  | [], _, _, _, himp => himp
  | a :: t, _, _, hl, himp =>
      imp_comp_right_provable (hl a (by simp))
        (foldr_imp_map_conseq_ax t (fun x hx ↦ hl x (by simp [hx])) himp)

/-- Lifting an implication at the innermost consequent of `List.foldr Formula.imp`. -/
lemma foldr_imp_map_conseq {l : List (Formula P V)} {ψ χ : Formula P V}
    (hl : ∀ a ∈ l, a.IsWf) (himp : MuIS5Provable (ψ.imp χ))
    (hp : MuIS5Provable (l.foldr Formula.imp ψ)) : MuIS5Provable (l.foldr Formula.imp χ) :=
  MuIS5Provable.mp (foldr_imp_map_conseq_ax l hl himp) hp

/-- Finite conjunction of well-formed formulas is well-formed. -/
lemma bigAnd_isWf {l : List (Formula P V)} (hl : ∀ a ∈ l, a.IsWf) :
    (IS5Entails.bigAnd l).IsWf := by
  induction l with
  | nil => simp
  | cons a t ih => exact ⟨hl a (by simp), ih (fun x hx ↦ hl x (by simp [hx]))⟩

/-- Implication from curried list implication to `IS5Entails.bigAnd`-antecedent implication in
`MuIS5Provable`. -/
lemma bigAnd_imp_foldr_ax :
    ∀ (l : List (Formula P V)) {χ : Formula P V},
      (∀ a ∈ l, a.IsWf) → χ.IsWf →
      MuIS5Provable ((l.foldr Formula.imp χ).imp ((IS5Entails.bigAnd l).imp χ))
  | [], χ, _, hχ => MuIS5Provable.K hχ (by simp)
  | a :: t, χ, hl, hχ => by
      have ha : a.IsWf := hl a (by simp)
      have ht : ∀ x ∈ t, x.IsWf := fun x hx ↦ hl x (by simp [hx])
      have hba : (IS5Entails.bigAnd t).IsWf := bigAnd_isWf ht
      have htf : (t.foldr Formula.imp χ).IsWf := foldr_imp_isWf ht hχ
      have ih := bigAnd_imp_foldr_ax t ht hχ
      apply provable_of_empty
      refine deduct (deduct ?_ (by simp [ha, hba])) (by simp [ha, htf])
      exact mp (mp (of_provable ih)
        (mp (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simp [ha, htf]))
          (mp (of_provable (MuIS5Provable.and_elim₁ ha hba))
            (hyp (Set.mem_insert _ _) (by simp [ha, hba])))))
        (mp (of_provable (MuIS5Provable.and_elim₂ ha hba))
          (hyp (Set.mem_insert _ _) (by simp [ha, hba])))

/-- Box distributes over disjunction in the upward direction in `MuIS5Provable`:
$\Box\varphi \lor \Box\psi \to \Box(\varphi \lor \psi)$. -/
lemma box_or_distrib {φ ψ : Formula P V} (hφ : φ.IsWf) (hψ : ψ.IsWf) :
    MuIS5Provable ((φ.box.or ψ.box).imp (φ.or ψ).box) := by
  have h₁ : MuIS5Provable (φ.box.imp (φ.or ψ).box) :=
    MuIS5Provable.box_mono (MuIS5Provable.or_intro₁ hφ hψ)
  have h₂ : MuIS5Provable (ψ.box.imp (φ.or ψ).box) :=
    MuIS5Provable.box_mono (MuIS5Provable.or_intro₂ hφ hψ)
  exact MuIS5Provable.mp (MuIS5Provable.mp (MuIS5Provable.or_elim (by simp [hφ]) (by simp [hψ])
    (by simp [hφ, hψ])) h₁) h₂

end MuIS5Entails

/-! ### Prime Consistent $\mu\mathsf{IS5}$-Theories and the Canonical Model $M_c$ -/

/-- A prime, consistent $\mu\mathsf{IS5}$-theory of well-formed constructive $\mu$-formulas. -/
structure IsMuIS5Theory {P : Type u} {V : Type v} [DecidableEq V] (Γ : Set (Formula P V)) : Prop
    where
  /-- Every formula in `Γ` is syntactically well-formed (`Formula.IsWf`). -/
  isWf : ∀ {φ : Formula P V}, φ ∈ Γ → φ.IsWf
  /-- `Γ` contains every `MuIS5Provable` theorem (including all axioms of $\mu\mathsf{IS5}$). -/
  provable_mem : ∀ {φ : Formula P V}, MuIS5Provable φ → φ ∈ Γ
  /-- `Γ` is closed under modus ponens. -/
  mp_mem : ∀ {φ ψ : Formula P V}, φ.imp ψ ∈ Γ → φ ∈ Γ → ψ ∈ Γ
  /-- `Γ` is consistent (`⊥ ∉ Γ`). -/
  bot_notMem : Formula.bot ∉ Γ
  /-- `Γ` satisfies the disjunction property (primality). -/
  or_mem : ∀ {φ ψ : Formula P V}, φ.or ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ

namespace IsMuIS5Theory

variable {P : Type u} {V : Type v} [DecidableEq V]

/-- Characterization of `IsMuIS5Theory` as the conjunction of its five defining clauses. -/
lemma iff_conj (Γ : Set (Formula P V)) :
    IsMuIS5Theory Γ ↔
      (∀ φ ∈ Γ, φ.IsWf) ∧
      (∀ φ, MuIS5Provable φ → φ ∈ Γ) ∧
      (∀ φ ψ, φ.imp ψ ∈ Γ → φ ∈ Γ → ψ ∈ Γ) ∧
      Formula.bot ∉ Γ ∧
      (∀ φ ψ, φ.or ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ) :=
  ⟨fun h ↦ ⟨fun _ ↦ h.isWf, fun _ ↦ h.provable_mem, fun _ _ ↦ h.mp_mem, h.bot_notMem,
      fun _ _ ↦ h.or_mem⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨fun h ↦ h1 _ h, fun h ↦ h2 _ h, fun h₁ h₂ ↦ h3 _ _ h₁ h₂, h4,
      fun h ↦ h5 _ _ h⟩⟩

/-- Every formula entailed by a subset of an `IsMuIS5Theory` belongs to it. -/
lemma entails_mem {Γ S : Set (Formula P V)} (hΓ : IsMuIS5Theory Γ) (hsub : S ⊆ Γ)
    {φ : Formula P V} (h : MuIS5Entails S φ) : φ ∈ Γ := by
  induction h with
  | of_provable hp => exact hΓ.provable_mem hp
  | hyp hm _ => exact hsub hm
  | mp _ _ ih₁ ih₂ => exact hΓ.mp_mem ih₁ ih₂

/-- Any formula entailed by `Γ` itself belongs to `Γ`. -/
lemma entails_self_mem {Γ : Set (Formula P V)} (hΓ : IsMuIS5Theory Γ) {φ : Formula P V}
    (h : MuIS5Entails Γ φ) : φ ∈ Γ :=
  hΓ.entails_mem Set.Subset.rfl h

/-- Finite conjunctions of elements of an `IsMuIS5Theory` belong to the theory. -/
lemma bigAnd_mem {Γ : Set (Formula P V)} (hΓ : IsMuIS5Theory Γ) :
    ∀ l : List (Formula P V), (∀ a ∈ l, a ∈ Γ) → IS5Entails.bigAnd l ∈ Γ
  | [], _ => hΓ.provable_mem MuIS5Provable.top_intro
  | a :: t, hl => by
      have ha : a ∈ Γ := hl a (by simp)
      have ht : IS5Entails.bigAnd t ∈ Γ := bigAnd_mem hΓ t (fun x hx ↦ hl x (by simp [hx]))
      exact hΓ.mp_mem (hΓ.mp_mem (hΓ.provable_mem (MuIS5Provable.and_intro (hΓ.isWf ha)
        (hΓ.isWf ht))) ha) ht

/-- If `φ ∈ Γ` for an `IsMuIS5Theory Γ`, then `□◇φ ∈ Γ`. -/
lemma dia_box_mem {Γ : Set (Formula P V)} (hΓ : IsMuIS5Theory Γ) {φ : Formula P V}
    (h : φ ∈ Γ) : φ.dia.box ∈ Γ := by
  have hw := hΓ.isWf h
  exact hΓ.mp_mem (hΓ.provable_mem (MuIS5Provable.ax5_dia hw))
    (hΓ.mp_mem (hΓ.provable_mem (MuIS5Provable.T_dia hw)) h)

/-- If `◇□φ ∈ Γ` for an `IsMuIS5Theory Γ`, then `φ ∈ Γ`. -/
lemma of_dia_box_mem {Γ : Set (Formula P V)} (hΓ : IsMuIS5Theory Γ) {φ : Formula P V}
    (h : φ.box.dia ∈ Γ) : φ ∈ Γ := by
  have hw : φ.IsWf := hΓ.isWf (φ := φ.box.dia) h
  exact hΓ.mp_mem (hΓ.provable_mem (MuIS5Provable.T_box hw))
    (hΓ.mp_mem (hΓ.provable_mem (MuIS5Provable.ax5_box hw)) h)

end IsMuIS5Theory

/-- Worlds $W_c$ of the canonical $\mu\mathsf{IS5}$-model $M_c$: prime consistent
$\mu\mathsf{IS5}$-theories. -/
abbrev CanonicalMuIS5World (P : Type u) (V : Type v) [DecidableEq V] : Type (max u v) :=
  { Γ : Set (Formula P V) // IsMuIS5Theory Γ }

/-- Intuitionistic persistence order $\preceq_c$ on canonical $\mu\mathsf{IS5}$-worlds: set
inclusion $\Gamma \subseteq \Delta$. -/
def canonicalMuIS5Le {P : Type u} {V : Type v} [DecidableEq V]
    (Γ Δ : CanonicalMuIS5World P V) : Prop :=
  Γ.1 ⊆ Δ.1

/-- Modal equivalence relation $\equiv_c$ on canonical $\mu\mathsf{IS5}$-worlds:
$\Gamma^\Box \subseteq \Delta$ and $\Delta \subseteq \Gamma^\Diamond$. -/
def canonicalMuIS5Rel (P : Type u) (V : Type v) [DecidableEq V] :
    SetRel (CanonicalMuIS5World P V) (CanonicalMuIS5World P V) :=
  { p | (∀ φ, Formula.box φ ∈ p.1.1 → φ ∈ p.2.1) ∧ (∀ φ, φ ∈ p.2.1 → Formula.dia φ ∈ p.1.1) }

/-- Canonical atomic valuation $V_c$ on $M_c$: atom $p$ holds at $\Gamma$ iff $p \in \Gamma$. -/
def canonicalMuIS5Val {P : Type u} {V : Type v} [DecidableEq V] (p : P) :
    Set (CanonicalMuIS5World P V) :=
  { Γ | Formula.prop p ∈ Γ.1 }

private lemma muIS5Entails_of_provable_closed {P : Type u} {V : Type v} [DecidableEq V]
    {Φ : Set (Formula P V)}
    (hprov : ∀ {θ : Formula P V}, MuIS5Provable θ → θ ∈ Φ)
    (hmp : ∀ {α β : Formula P V}, α.imp β ∈ Φ → α ∈ Φ → β ∈ Φ)
    {θ : Formula P V} (h : MuIS5Entails Φ θ) : θ ∈ Φ := by
  induction h with
  | of_provable hp => exact hprov hp
  | hyp hm _ => exact hm
  | mp _ _ ih₁ ih₂ => exact hmp ih₁ ih₂

private lemma zorn_extend_muIS5_mp_closed {P : Type u} {V : Type v} [DecidableEq V]
    {S : Set (Formula P V)} (hS : ∀ θ ∈ S, θ.IsWf)
    (R : Formula P V → Prop) (hR0 : ∀ θ : Formula P V, MuIS5Entails S θ → R θ) :
    ∃ M : Set (Formula P V), S ⊆ M ∧ (∀ θ ∈ M, θ.IsWf) ∧
      (∀ θ, MuIS5Provable θ → θ ∈ M) ∧ (∀ α β, α.imp β ∈ M → α ∈ M → β ∈ M) ∧
      (∀ θ ∈ M, R θ) ∧
      (∀ γ : Formula P V, γ.IsWf → γ ∉ M → ∃ θ : Formula P V, γ.imp θ ∈ M ∧ ¬ R θ) := by
  let family : Set (Set (Formula P V)) :=
    { Φ | S ⊆ Φ ∧ (∀ θ ∈ Φ, θ.IsWf) ∧ (∀ θ, MuIS5Provable θ → θ ∈ Φ) ∧
      (∀ α β, α.imp β ∈ Φ → α ∈ Φ → β ∈ Φ) ∧ (∀ θ ∈ Φ, R θ) }
  let Φ₀ : Set (Formula P V) := { θ | MuIS5Entails S θ }
  have hΦ₀ : Φ₀ ∈ family :=
    ⟨fun θ hθ ↦ MuIS5Entails.hyp hθ (hS θ hθ), fun _ h ↦ h.isWf,
     fun _ h ↦ MuIS5Entails.of_provable h, fun _ _ h₁ h₂ ↦ MuIS5Entails.mp h₁ h₂, hR0⟩
  have hzorn : ∃ M, Φ₀ ⊆ M ∧ Maximal (· ∈ family) M := by
    refine zorn_subset_nonempty family ?_ Φ₀ hΦ₀
    intro c hcS hchain ⟨Φ₁, hΦ₁c⟩
    have hΦ₁ := hcS hΦ₁c
    refine ⟨⋃₀ c, ⟨Set.Subset.trans hΦ₁.1 (Set.subset_sUnion_of_mem hΦ₁c), ?_, ?_, ?_, ?_⟩,
      fun Φ hΦ ↦ Set.subset_sUnion_of_mem hΦ⟩
    · rintro θ ⟨Φ, hΦc, hθΦ⟩; exact (hcS hΦc).2.1 θ hθΦ
    · intro θ hp; exact Set.mem_sUnion_of_mem (hΦ₁.2.2.1 θ hp) hΦ₁c
    · rintro α β ⟨Φa, hΦa, hab⟩ ⟨Φb, hΦb, ha⟩
      rcases hchain.total hΦa hΦb with hsub' | hsub'
      · exact Set.mem_sUnion_of_mem ((hcS hΦb).2.2.2.1 α β (hsub' hab) ha) hΦb
      · exact Set.mem_sUnion_of_mem ((hcS hΦa).2.2.2.1 α β hab (hsub' ha)) hΦa
    · rintro θ ⟨Φ, hΦc, hθΦ⟩; exact (hcS hΦc).2.2.2.2 θ hθΦ
  obtain ⟨M, hΦ₀M, hMmax⟩ := hzorn
  have hM := hMmax.prop
  have hSsubM : S ⊆ M := hΦ₀.1.trans hΦ₀M
  refine ⟨M, hSsubM, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2, ?_⟩
  intro γ hγ hγnot
  let M' : Set (Formula P V) := { θ | MuIS5Entails (insert γ M) θ }
  have hnotR : ¬ (∀ θ ∈ M', R θ) := by
    intro hR'
    have hM'fam : M' ∈ family :=
      ⟨Set.Subset.trans hSsubM (Set.Subset.trans (Set.subset_insert γ M)
          (fun θ hθ ↦ MuIS5Entails.hyp hθ (by
            rcases hθ with rfl | hθM
            · exact hγ
            · exact hM.2.1 _ hθM))),
       fun _ h ↦ h.isWf, fun _ h ↦ MuIS5Entails.of_provable h,
       fun _ _ h₁ h₂ ↦ MuIS5Entails.mp h₁ h₂, hR'⟩
    have hMM' : M ⊆ M' := fun θ hθ ↦
      MuIS5Entails.hyp (Set.mem_insert_of_mem γ hθ) (hM.2.1 _ hθ)
    exact hγnot (hMmax.eq_of_le hM'fam hMM' ▸ MuIS5Entails.hyp (Set.mem_insert γ M) hγ)
  push Not at hnotR
  obtain ⟨θ, hθe, hθnot⟩ := hnotR
  exact ⟨θ, muIS5Entails_of_provable_closed (fun h ↦ hM.2.2.1 _ h)
    (fun h₁ h₂ ↦ hM.2.2.2.1 _ _ h₁ h₂) (MuIS5Entails.deduct hθe hγ), hθnot⟩

/-- Zorn extension lemma for $\mu\mathsf{IS5}$: any well-formed formula set `S` not entailing
well-formed `ψ` extends to a canonical $\mu\mathsf{IS5}$-world omitting `ψ`. -/
theorem exists_isMuIS5Theory_extension_notMem {P : Type u} {V : Type v} [DecidableEq V]
    {S : Set (Formula P V)} (hS : ∀ θ ∈ S, θ.IsWf)
    {ψ : Formula P V} (hψ : ψ.IsWf) (hnot : ¬ MuIS5Entails S ψ) :
    ∃ W_ext : CanonicalMuIS5World P V, S ⊆ W_ext.1 ∧ ψ ∉ W_ext.1 := by
  obtain ⟨M, hSsubM, hwf, hprov, hmp, hR, hstep⟩ :=
    zorn_extend_muIS5_mp_closed hS (fun θ ↦ θ ≠ ψ) fun θ h heq ↦ hnot (heq ▸ h)
  have hψnot : ψ ∉ M := fun h ↦ hR ψ h rfl
  have hMtheory : IsMuIS5Theory M := by
    refine ⟨fun h ↦ hwf _ h, fun h ↦ hprov _ h, fun h₁ h₂ ↦ hmp _ _ h₁ h₂, ?_, ?_⟩
    · intro hbot
      exact hψnot (hmp _ _ (hprov _ (MuIS5Provable.bot_elim hψ)) hbot)
    · intro α β hor
      by_contra hneither
      have hwα : α.IsWf := (hwf _ hor).1
      have hwβ : β.IsWf := (hwf _ hor).2
      obtain ⟨θ₁, himp₁, hθ₁not⟩ := hstep α hwα fun h ↦ hneither (Or.inl h)
      obtain ⟨θ₂, himp₂, hθ₂not⟩ := hstep β hwβ fun h ↦ hneither (Or.inr h)
      push Not at hθ₁not hθ₂not
      subst hθ₁not hθ₂not
      exact hψnot (hmp _ _ (hmp _ _ (hmp _ _ (hprov _ (MuIS5Provable.or_elim hwα hwβ hψ)) himp₁)
        himp₂) hor)
  exact ⟨⟨M, hMtheory⟩, hSsubM, hψnot⟩

private lemma muIS5_box_mem_entails_union_dia {P : Type u} {V : Type v} [DecidableEq V]
    {Γ Ξ : CanonicalMuIS5World P V}
    (hsub : ∀ φ : Formula P V, φ.box ∈ Γ.1 → φ ∈ Ξ.1)
    {θ : Formula P V} (h : MuIS5Entails (Γ.1 ∪ Formula.dia '' Ξ.1) θ.box) :
    θ ∈ Ξ.1 := by
  obtain ⟨lΓ, ls, hlΓ, hls, hp⟩ := MuIS5Entails.compact_union_dia h
  have hθ : θ.IsWf := h.isWf
  have hba_w : (IS5Entails.bigAnd lΓ).IsWf :=
    MuIS5Entails.bigAnd_isWf (fun a ha ↦ (hlΓ a ha).2)
  have hls_dia : ∀ d ∈ ls.map Formula.dia, d.IsWf := by
    intro d hd; simp only [List.mem_map] at hd
    rcases hd with ⟨b, hb, rfl⟩; exact (hls b hb).2
  have hp1 : MuIS5Provable ((ls.map Formula.dia).foldr Formula.imp
      ((IS5Entails.bigAnd lΓ).imp θ.box)) :=
    MuIS5Entails.foldr_imp_map_conseq hls_dia
      (MuIS5Entails.bigAnd_imp_foldr_ax lΓ (fun a ha ↦ (hlΓ a ha).2) (by simp [hθ])) hp
  have hp2 : MuIS5Provable (((ls.map Formula.dia).map Formula.box).foldr Formula.imp
      ((IS5Entails.bigAnd lΓ).imp θ.box).box) :=
    MuIS5Entails.box_foldr_imp hls_dia (by simp [hba_w, hθ]) hp1
  have hls_box : ∀ d ∈ (ls.map Formula.dia).map Formula.box, d.IsWf := by
    intro d hd; simp only [List.mem_map] at hd
    rcases hd with ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact (hls b hb).2
  have hp3 : MuIS5Provable (((ls.map Formula.dia).map Formula.box).foldr Formula.imp
      ((IS5Entails.bigAnd lΓ).dia.imp θ.box.dia)) :=
    MuIS5Entails.foldr_imp_map_conseq hls_box (MuIS5Provable.K_dia hba_w (by simp [hθ])) hp2
  have hmem_box : ∀ d ∈ (ls.map Formula.dia).map Formula.box, d ∈ Ξ.1 := by
    intro d hd; simp only [List.mem_map] at hd
    rcases hd with ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact Ξ.2.dia_box_mem (hls b hb).1
  have h_imp_mem : (IS5Entails.bigAnd lΓ).dia.imp θ.box.dia ∈ Ξ.1 :=
    Ξ.2.entails_self_mem (MuIS5Entails.iff_exists_list.2 ⟨_, hmem_box, hp3⟩)
  have hba_Γ : IS5Entails.bigAnd lΓ ∈ Γ.1 := Γ.2.bigAnd_mem lΓ (fun a ha ↦ (hlΓ a ha).1)
  have hba_dia_Ξ : (IS5Entails.bigAnd lΓ).dia ∈ Ξ.1 := hsub _ (Γ.2.dia_box_mem hba_Γ)
  exact Ξ.2.of_dia_box_mem (Ξ.2.mp_mem h_imp_mem hba_dia_Ξ)

/-! ### Lemmas 18, 19, and 20: Frame Properties of the Canonical $\mu\mathsf{IS5}$-Model $M_c$ -/

/-- Core canonical step on $\mu\mathsf{IS5}$-theories: whenever $\Gamma^\Box \subseteq \Xi$,
$\Gamma$ extends to a canonical $\mu\mathsf{IS5}$-world $\Delta \succeq_c \Gamma$ with
$\Delta \equiv_c \Xi$. -/
theorem exists_canonicalMuIS5_world_le_and_rel {P : Type u} {V : Type v} [DecidableEq V]
    {Γ Ξ : CanonicalMuIS5World P V}
    (hsub : ∀ φ : Formula P V, φ.box ∈ Γ.1 → φ ∈ Ξ.1) :
    ∃ Δ : CanonicalMuIS5World P V, canonicalMuIS5Le Γ Δ ∧ (Δ, Ξ) ∈ canonicalMuIS5Rel P V := by
  let S : Set (Formula P V) := Γ.1 ∪ Formula.dia '' Ξ.1
  have hS : ∀ θ ∈ S, θ.IsWf := by
    rintro θ (hθ | ⟨b, hb, rfl⟩)
    · exact Γ.2.isWf hθ
    · simpa using Ξ.2.isWf hb
  obtain ⟨M, hSsubM, hwf, hprov, hmp, hR, hstep⟩ :=
    zorn_extend_muIS5_mp_closed hS (fun x ↦ ∀ θ : Formula P V, x = θ.box → θ ∈ Ξ.1)
      (by rintro _ h θ rfl; exact muIS5_box_mem_entails_union_dia hsub h)
  have hMtheory : IsMuIS5Theory M := by
    refine ⟨fun h ↦ hwf _ h, fun h ↦ hprov _ h, fun h₁ h₂ ↦ hmp _ _ h₁ h₂, ?_, ?_⟩
    · intro hbot
      have hboxbot : Formula.bot.box ∈ M :=
        hmp _ _ (hprov _ (MuIS5Provable.bot_elim (by simp))) hbot
      exact Ξ.2.bot_notMem (hR _ hboxbot _ rfl)
    · intro α β hor
      by_contra hneither
      have hwα : α.IsWf := (hwf _ hor).1
      have hwβ : β.IsWf := (hwf _ hor).2
      obtain ⟨x₁, himp₁, hx₁⟩ := hstep α hwα fun h ↦ hneither (Or.inl h)
      obtain ⟨x₂, himp₂, hx₂⟩ := hstep β hwβ fun h ↦ hneither (Or.inr h)
      push Not at hx₁ hx₂
      obtain ⟨θ₁, rfl, hθ₁not⟩ := hx₁
      obtain ⟨θ₂, rfl, hθ₂not⟩ := hx₂
      have hwθ₁ : θ₁.IsWf := (hwf _ himp₁).2
      have hwθ₂ : θ₂.IsWf := (hwf _ himp₂).2
      have hi₁ : α.imp (θ₁.box.or θ₂.box) ∈ M :=
        hmp _ _ (hprov _ (MuIS5Entails.imp_comp_right_provable hwα
          (MuIS5Provable.or_intro₁ (by simp [hwθ₁]) (by simp [hwθ₂])))) himp₁
      have hi₂ : β.imp (θ₁.box.or θ₂.box) ∈ M :=
        hmp _ _ (hprov _ (MuIS5Entails.imp_comp_right_provable hwβ
          (MuIS5Provable.or_intro₂ (by simp [hwθ₁]) (by simp [hwθ₂])))) himp₂
      have hdisj_box : θ₁.box.or θ₂.box ∈ M :=
        hmp _ _ (hmp _ _ (hmp _ _ (hprov _ (MuIS5Provable.or_elim hwα hwβ
          (by simp [hwθ₁, hwθ₂]))) hi₁) hi₂) hor
      have hbox_or : (θ₁.or θ₂).box ∈ M :=
        hmp _ _ (hprov _ (MuIS5Entails.box_or_distrib hwθ₁ hwθ₂)) hdisj_box
      rcases Ξ.2.or_mem (hR _ hbox_or _ rfl) with h1 | h2
      · exact hθ₁not h1
      · exact hθ₂not h2
  refine ⟨⟨M, hMtheory⟩, fun φ hφ ↦ hSsubM (Or.inl hφ),
    fun φ hφ ↦ hR _ hφ _ rfl, fun φ hφ ↦ hSsubM (Or.inr ⟨φ, hφ, rfl⟩)⟩

/-- Unconditional equivalence of $\equiv_c$ on the canonical $\mu\mathsf{IS5}$-model $M_c$. -/
theorem canonicalMuIS5Rel_isEquivRel (P : Type u) (V : Type v) [DecidableEq V] :
    Equivalence (fun Γ Δ : CanonicalMuIS5World P V ↦ (Γ, Δ) ∈ canonicalMuIS5Rel P V) where
  refl Γ :=
    ⟨fun φ hφ ↦ Γ.2.mp_mem (Γ.2.provable_mem (MuIS5Provable.T_box (Γ.2.isWf (φ := φ.box) hφ))) hφ,
     fun φ hφ ↦ Γ.2.mp_mem (Γ.2.provable_mem (MuIS5Provable.T_dia (Γ.2.isWf hφ))) hφ⟩
  symm {Γ Δ} h := by
    refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
    · exact Γ.2.of_dia_box_mem (h.2 φ.box hφ)
    · exact h.1 φ.dia (Γ.2.dia_box_mem hφ)
  trans {Γ Δ Ξ} h₁ h₂ := by
    refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
    · have h4 : φ.box.box ∈ Γ.1 :=
        Γ.2.mp_mem (Γ.2.provable_mem (MuIS5Provable.ax4_box (Γ.2.isWf (φ := φ.box) hφ))) hφ
      exact h₂.1 φ (h₁.1 φ.box h4)
    · have hdd : φ.dia.dia ∈ Γ.1 := h₁.2 φ.dia (h₂.2 φ hφ)
      exact Γ.2.mp_mem (Γ.2.provable_mem (MuIS5Provable.ax4_dia (Ξ.2.isWf hφ))) hdd

/-- Unconditional backward confluence of $\equiv_c$ with respect to $\preceq_c$ on the canonical
$\mu\mathsf{IS5}$-model $M_c$. -/
theorem canonicalMuIS5Rel_isBackwardConfluent (P : Type u) (V : Type v) [DecidableEq V] :
    ∀ ⦃Γ Δ Ξ : CanonicalMuIS5World P V⦄,
      (Γ, Δ) ∈ canonicalMuIS5Rel P V → canonicalMuIS5Le Δ Ξ →
      ∃ Φ : CanonicalMuIS5World P V, canonicalMuIS5Le Γ Φ ∧ (Φ, Ξ) ∈ canonicalMuIS5Rel P V :=
  fun _ _ _ hrel hle ↦ exists_canonicalMuIS5_world_le_and_rel fun _ hbox ↦ hle (hrel.1 _ hbox)

/-- The canonical $\mu\mathsf{IS5}$-model $M_c$ is unconditionally an `IS5Model` over proposition
symbols `P` and variable symbols `V`. -/
def canonicalMuIS5Model (P : Type u) (V : Type v) [DecidableEq V] : IS5Model.{u, max u v} P :=
  IS5Model.ofBackwardConfluent
    { W := CanonicalMuIS5World P V
      fallible := ∅
      le := canonicalMuIS5Le
      le_refl := fun _ ↦ Set.Subset.rfl
      le_trans := fun h₁ h₂ ↦ Set.Subset.trans h₁ h₂
      rel := canonicalMuIS5Rel P V
      val := canonicalMuIS5Val
      val_mono := fun _ _ _ hle hw ↦ hle hw
      fallible_subset_val := fun _ ↦ Set.empty_subset _
      fallible_closed_le := fun _ _ _ h ↦ h.elim
      fallible_closed_rel := fun _ _ _ h ↦ h.elim }
    rfl (canonicalMuIS5Rel_isEquivRel P V) (canonicalMuIS5Rel_isBackwardConfluent P V)

/-! ### Four-World Counterexample to $\Sigma := \Gamma^\Box$ on $\mu\mathsf{IS5}$-Theories -/

/-- The prime consistent $\mu\mathsf{IS5}$-theory of well-formed $\mu$-formulas true at world `0`
of `counterexampleModel`. -/
def counterexampleMuIS5Theory (V : Type v) [DecidableEq V] : Set (Formula Bool V) :=
  { θ | θ.IsWf ∧
    ((0 : Fin 4) : counterexampleModel.W) ∈ θ.truthSet counterexampleModel.toCKModel (fun _ ↦ ∅) }

/-- `counterexampleMuIS5Theory V` is a genuine `IsMuIS5Theory` (hence a world of $M_c$). -/
theorem counterexampleMuIS5Theory_isMuIS5Theory (V : Type v) [DecidableEq V] :
    IsMuIS5Theory (counterexampleMuIS5Theory V) where
  isWf h := h.1
  provable_mem hp :=
    ⟨hp.isWf, by
      rw [hp.sound counterexampleModel (fun _ ↦ ∅)
        fun _ ↦ counterexampleModel.toCKModel.isPersistent_empty]
      trivial⟩
  mp_mem h₁ h₂ := ⟨h₁.1.2, h₁.2 ((0 : Fin 4) : counterexampleModel.W) (Or.inl rfl) h₂.2⟩
  bot_notMem := fun ⟨_, h⟩ ↦ h
  or_mem h := h.2.elim (fun h1 ↦ Or.inl ⟨h.1.1, h1⟩) (fun h2 ↦ Or.inr ⟨h.1.2, h2⟩)

/-- World `0` of `counterexampleModel` forces $\Box(P \lor Q)$ in `counterexampleMuIS5Theory V`
while falsifying both $\Box P$ and $\Box Q$. -/
theorem counterexample_muIS5_box_or_mem (V : Type v) [DecidableEq V] :
    Formula.box (Formula.or (.prop true) (.prop false)) ∈ counterexampleMuIS5Theory V ∧
    Formula.box (.prop true) ∉ counterexampleMuIS5Theory V ∧
    Formula.box (.prop false) ∉ counterexampleMuIS5Theory V := by
  have hmod := counterexample_box_or_mem V
  exact ⟨⟨by simp, hmod.1.2⟩,
    fun ⟨_, h⟩ ↦ hmod.2.1 ⟨by simp, h⟩,
    fun ⟨_, h⟩ ↦ hmod.2.2 ⟨by simp, h⟩⟩

/-- The box-projection `(counterexampleMuIS5Theory V)^□` fails the disjunction property. -/
theorem counterexample_muIS5_boxSet_not_prime (V : Type v) [DecidableEq V] :
    ∃ φ ψ : Formula Bool V,
      Formula.box (φ.or ψ) ∈ counterexampleMuIS5Theory V ∧
      Formula.box φ ∉ counterexampleMuIS5Theory V ∧
      Formula.box ψ ∉ counterexampleMuIS5Theory V :=
  ⟨.prop true, .prop false, counterexample_muIS5_box_or_mem V⟩

/-- No $\mu\mathsf{IS5}$-theory `T` satisfying `Γ^□ ⊆ T` and `T ⊆ Γ^◇` for
`Γ = counterexampleMuIS5Theory V` can omit `P = .prop true`. -/
theorem counterexample_no_rel_muIS5Theory_omits_true (V : Type v) [DecidableEq V]
    (T : Set (Formula Bool V)) (hT : IsMuIS5Theory T)
    (hbox : ∀ θ : Formula Bool V, θ.box ∈ counterexampleMuIS5Theory V → θ ∈ T)
    (hdia : ∀ θ : Formula Bool V, θ ∈ T → θ.dia ∈ counterexampleMuIS5Theory V) :
    Formula.prop true ∈ T := by
  have hor : Formula.or (.prop true) (.prop false) ∈ T :=
    hbox _ (counterexample_muIS5_box_or_mem V).1
  rcases hT.or_mem hor with hp | hq
  · exact hp
  · exfalso
    obtain ⟨u, hrel, hu⟩ := (hdia _ hq).2 ((2 : Fin 4) : counterexampleModel.W)
      (Or.inr ⟨rfl, Or.inr rfl⟩)
    change ((2 : Fin 4) = (u : Fin 4)) ∨
      ((2 : Fin 4).val = 1 ∧ (u : Fin 4).val = 3) ∨
      ((2 : Fin 4).val = 3 ∧ (u : Fin 4).val = 1) at hrel
    change (u : Fin 4).val = 3 at hu
    rcases hrel with h2u | ⟨h2, _⟩ | ⟨h2, _⟩
    · have h2u' : (2 : Fin 4).val = (u : Fin 4).val := congrArg Fin.val h2u
      omega
    · omega
    · omega

/-! ### Repaired Lemma 21 Truth Lemma and Theorem 13 Completeness on $M_c$ -/

/-- Repaired canonical $\Box$-witness in $M_c$: if $\Box\psi \notin \Gamma$ for well-formed $\psi$,
there exist canonical $\mu\mathsf{IS5}$-worlds $\Delta \succeq_c \Gamma$ and $\Xi \equiv_c \Delta$
with $\psi \notin \Xi$. -/
theorem muIS5_truthLemma_box_witness {P : Type u} {V : Type v} [DecidableEq V]
    (Γ : CanonicalMuIS5World P V) {ψ : Formula P V} (hψ : ψ.IsWf) (hnot : ψ.box ∉ Γ.1) :
    ∃ Δ Ξ : CanonicalMuIS5World P V,
      canonicalMuIS5Le Γ Δ ∧ (Δ, Ξ) ∈ canonicalMuIS5Rel P V ∧ ψ ∉ Ξ.1 := by
  let S : Set (Formula P V) := { θ | θ.box ∈ Γ.1 }
  have hS : ∀ θ ∈ S, θ.IsWf := fun θ hθ ↦ Γ.2.isWf (φ := θ.box) hθ
  have hnotS : ¬ MuIS5Entails S ψ := by
    intro h
    obtain ⟨l, hl, hp⟩ := MuIS5Entails.iff_exists_list.1 h
    have hwl : ∀ a ∈ l, a.IsWf := fun a ha ↦ hS a (hl a ha)
    have hbox : MuIS5Provable ((l.map Formula.box).foldr Formula.imp ψ.box) :=
      MuIS5Entails.box_foldr_imp hwl hψ hp
    have hmems : ∀ b ∈ l.map Formula.box, b ∈ Γ.1 := by
      intro b hb; simp only [List.mem_map] at hb; rcases hb with ⟨a, ha, rfl⟩; exact hl a ha
    exact hnot (Γ.2.entails_self_mem (MuIS5Entails.iff_exists_list.2 ⟨_, hmems, hbox⟩))
  obtain ⟨Ξ, hSΞ, hψΞ⟩ := exists_isMuIS5Theory_extension_notMem hS hψ hnotS
  obtain ⟨Δ, hle, hrel⟩ := exists_canonicalMuIS5_world_le_and_rel (Γ := Γ) (Ξ := Ξ) hSΞ
  exact ⟨Δ, Ξ, hle, hrel, hψΞ⟩

private lemma muIS5_dia_mem_of_entails_box_insert {P : Type u} {V : Type v} [DecidableEq V]
    (Δ : CanonicalMuIS5World P V) {ψ θ : Formula P V} (hψd : ψ.dia ∈ Δ.1)
    (h : MuIS5Entails (insert ψ { ξ | ξ.box ∈ Δ.1 }) θ) : θ.dia ∈ Δ.1 := by
  have hψ : ψ.IsWf := Δ.2.isWf (φ := ψ.dia) hψd
  have hd : MuIS5Entails { ξ : Formula P V | ξ.box ∈ Δ.1 } (ψ.imp θ) := MuIS5Entails.deduct h hψ
  obtain ⟨l, hl, hp⟩ := MuIS5Entails.iff_exists_list.1 hd
  have hwl : ∀ a ∈ l, a.IsWf := fun a ha ↦ Δ.2.isWf (φ := a.box) (hl a ha)
  have hθ : θ.IsWf := h.isWf
  have hp1 : MuIS5Provable ((l.map Formula.box).foldr Formula.imp (ψ.imp θ).box) :=
    MuIS5Entails.box_foldr_imp hwl (by simp [hψ, hθ]) hp
  have hw_box : ∀ b ∈ l.map Formula.box, b.IsWf := by
    intro b hb; simp only [List.mem_map] at hb; rcases hb with ⟨a, ha, rfl⟩; exact hwl a ha
  have hp2 : MuIS5Provable ((l.map Formula.box).foldr Formula.imp (ψ.dia.imp θ.dia)) :=
    MuIS5Entails.foldr_imp_map_conseq hw_box (MuIS5Provable.K_dia hψ hθ) hp1
  have hmems : ∀ b ∈ l.map Formula.box, b ∈ Δ.1 := by
    intro b hb; simp only [List.mem_map] at hb; rcases hb with ⟨a, ha, rfl⟩; exact hl a ha
  have himp : ψ.dia.imp θ.dia ∈ Δ.1 :=
    Δ.2.entails_self_mem (MuIS5Entails.iff_exists_list.2 ⟨_, hmems, hp2⟩)
  exact Δ.2.mp_mem himp hψd

/-- Repaired canonical $\Diamond$-witness in $M_c$: if $\Diamond\psi \in \Delta$, there exists a
canonical $\mu\mathsf{IS5}$-world $\Xi \equiv_c \Delta$ with $\psi \in \Xi$. -/
theorem muIS5_truthLemma_dia_witness {P : Type u} {V : Type v} [DecidableEq V]
    (Δ : CanonicalMuIS5World P V) {ψ : Formula P V} (hψd : ψ.dia ∈ Δ.1) :
    ∃ Ξ : CanonicalMuIS5World P V, (Δ, Ξ) ∈ canonicalMuIS5Rel P V ∧ ψ ∈ Ξ.1 := by
  let S : Set (Formula P V) := insert ψ { ξ | ξ.box ∈ Δ.1 }
  have hS : ∀ θ ∈ S, θ.IsWf := by
    rintro θ (rfl | hθ)
    · exact Δ.2.isWf (φ := θ.dia) hψd
    · exact Δ.2.isWf (φ := θ.box) hθ
  obtain ⟨M, hSsubM, hwf, hprov, hmp, hR, hstep⟩ :=
    zorn_extend_muIS5_mp_closed hS (fun θ ↦ θ.dia ∈ Δ.1)
      fun _ h ↦ muIS5_dia_mem_of_entails_box_insert Δ hψd h
  have hMtheory : IsMuIS5Theory M := by
    refine ⟨fun h ↦ hwf _ h, fun h ↦ hprov _ h, fun h₁ h₂ ↦ hmp _ _ h₁ h₂, ?_, ?_⟩
    · intro hbot
      have hdb : Formula.bot.dia ∈ Δ.1 := hR _ hbot
      exact Δ.2.bot_notMem (Δ.2.mp_mem (Δ.2.mp_mem (Δ.2.provable_mem
        (MuIS5Provable.neg_elim (by simp))) (Δ.2.provable_mem MuIS5Provable.N)) hdb)
    · intro α β hor
      by_contra hneither
      have hwα : α.IsWf := (hwf _ hor).1
      have hwβ : β.IsWf := (hwf _ hor).2
      obtain ⟨θ₁, himp₁, hθ₁not⟩ := hstep α hwα fun h ↦ hneither (Or.inl h)
      obtain ⟨θ₂, himp₂, hθ₂not⟩ := hstep β hwβ fun h ↦ hneither (Or.inr h)
      have hwθ₁ : θ₁.IsWf := (hwf _ himp₁).2
      have hwθ₂ : θ₂.IsWf := (hwf _ himp₂).2
      have hi₁ : α.imp (θ₁.or θ₂) ∈ M :=
        hmp _ _ (hprov _ (MuIS5Entails.imp_comp_right_provable hwα
          (MuIS5Provable.or_intro₁ hwθ₁ hwθ₂))) himp₁
      have hi₂ : β.imp (θ₁.or θ₂) ∈ M :=
        hmp _ _ (hprov _ (MuIS5Entails.imp_comp_right_provable hwβ
          (MuIS5Provable.or_intro₂ hwθ₁ hwθ₂))) himp₂
      have hθ_or : θ₁.or θ₂ ∈ M := hmp _ _
        (hmp _ _ (hmp _ _ (hprov _ (MuIS5Provable.or_elim hwα hwβ
          (by simp [hwθ₁, hwθ₂]))) hi₁) hi₂) hor
      have hdp : θ₁.dia.or θ₂.dia ∈ Δ.1 :=
        Δ.2.mp_mem (Δ.2.provable_mem (MuIS5Provable.DP hwθ₁ hwθ₂)) (hR _ hθ_or)
      rcases Δ.2.or_mem hdp with h1 | h2
      · exact hθ₁not h1
      · exact hθ₂not h2
  exact ⟨⟨M, hMtheory⟩, ⟨fun φ hφ ↦ hSsubM (Set.mem_insert_of_mem _ hφ), fun φ hφ ↦ hR φ hφ⟩,
    hSsubM (Set.mem_insert ψ _)⟩

/-- Truth Lemma in the canonical $\mu\mathsf{IS5}$-model $M_c$ for all modal formulas:
$M_c, \Gamma \models \varphi \iff \varphi \in \Gamma$. -/
theorem canonicalMuIS5Model_truthSet_modal_iff {P : Type u} {V : Type v} [DecidableEq V]
    {φ : Formula P V} (hφ : φ.IsModal) (Γ : CanonicalMuIS5World P V) :
    Γ ∈ φ.truthSet (canonicalMuIS5Model P V).toCKModel (fun x ↦ { Δ | Formula.var x ∈ Δ.1 }) ↔
      φ ∈ Γ.1 := by
  let env : V → Set (CanonicalMuIS5World P V) := fun x ↦ { Δ | Formula.var x ∈ Δ.1 }
  induction φ generalizing Γ with
  | prop p => rfl
  | var x => rfl
  | bot => exact ⟨fun h ↦ False.elim h, fun h ↦ Γ.2.bot_notMem h⟩
  | top => exact ⟨fun _ ↦ Γ.2.provable_mem MuIS5Provable.top_intro, fun _ ↦ trivial⟩
  | neg ψ ih =>
      have hψ : ψ.IsModal := hφ
      constructor
      · intro h
        by_contra hnot
        have hnot_imp : ψ.imp Formula.bot ∉ Γ.1 := fun himp ↦
          hnot (Γ.2.mp_mem (Γ.2.provable_mem (MuIS5Provable.neg_intro hψ.isWf)) himp)
        have hnot_ent : ¬ MuIS5Entails (insert ψ Γ.1) Formula.bot := fun hent ↦
          hnot_imp (Γ.2.entails_self_mem (MuIS5Entails.deduct hent hψ.isWf))
        obtain ⟨Δ, hle, _⟩ := exists_isMuIS5Theory_extension_notMem (S := insert ψ Γ.1)
          (fun θ hθ ↦ by rcases hθ with rfl | hΓ; exacts [hψ.isWf, Γ.2.isWf hΓ])
          (by simp : Formula.bot.IsWf) hnot_ent
        have hψΔ : Δ ∈ ψ.truthSet (canonicalMuIS5Model P V).toCKModel env :=
          (ih hψ Δ).2 (hle (Set.mem_insert _ _))
        exact h Δ (fun θ hθ ↦ hle (Set.mem_insert_of_mem _ hθ)) hψΔ
      · intro hneg Δ hle hψΔ
        have hψΓ := (ih hψ Δ).1 hψΔ
        have hbot : Formula.bot ∈ Δ.1 :=
          Δ.2.mp_mem (Δ.2.mp_mem (Δ.2.provable_mem (MuIS5Provable.neg_elim hψ.isWf)) (hle hneg)) hψΓ
        exact Δ.2.bot_notMem hbot
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      constructor
      · rintro ⟨h1, h2⟩
        exact Γ.2.mp_mem (Γ.2.mp_mem (Γ.2.provable_mem
          (MuIS5Provable.and_intro hφ.1.isWf hφ.2.isWf)) ((ih₁ hφ.1 Γ).1 h1)) ((ih₂ hφ.2 Γ).1 h2)
      · intro h
        exact ⟨(ih₁ hφ.1 Γ).2 (Γ.2.mp_mem (Γ.2.provable_mem
            (MuIS5Provable.and_elim₁ hφ.1.isWf hφ.2.isWf)) h),
          (ih₂ hφ.2 Γ).2 (Γ.2.mp_mem (Γ.2.provable_mem
            (MuIS5Provable.and_elim₂ hφ.1.isWf hφ.2.isWf)) h)⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
      constructor
      · rintro (h1 | h2)
        · exact Γ.2.mp_mem (Γ.2.provable_mem (MuIS5Provable.or_intro₁ hφ.1.isWf hφ.2.isWf))
            ((ih₁ hφ.1 Γ).1 h1)
        · exact Γ.2.mp_mem (Γ.2.provable_mem (MuIS5Provable.or_intro₂ hφ.1.isWf hφ.2.isWf))
            ((ih₂ hφ.2 Γ).1 h2)
      · intro h
        rcases Γ.2.or_mem h with h1 | h2
        · exact Or.inl ((ih₁ hφ.1 Γ).2 h1)
        · exact Or.inr ((ih₂ hφ.2 Γ).2 h2)
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
      constructor
      · intro h
        by_contra hnot
        have hnot_ent : ¬ MuIS5Entails (insert ψ₁ Γ.1) ψ₂ := fun hent ↦
          hnot (Γ.2.entails_self_mem (MuIS5Entails.deduct hent hφ.1.isWf))
        obtain ⟨Δ, hle, hψ₂not⟩ := exists_isMuIS5Theory_extension_notMem (S := insert ψ₁ Γ.1)
          (fun θ hθ ↦ by rcases hθ with rfl | hΓ; exacts [hφ.1.isWf, Γ.2.isWf hΓ])
          hφ.2.isWf hnot_ent
        have h1 : Δ ∈ ψ₁.truthSet (canonicalMuIS5Model P V).toCKModel env :=
          (ih₁ hφ.1 Δ).2 (hle (Set.mem_insert _ _))
        exact hψ₂not ((ih₂ hφ.2 Δ).1 (h Δ (fun θ hθ ↦ hle (Set.mem_insert_of_mem _ hθ)) h1))
      · intro himp Δ hle hψ₁
        exact (ih₂ hφ.2 Δ).2 (Δ.2.mp_mem (hle himp) ((ih₁ hφ.1 Δ).1 hψ₁))
  | box ψ ih =>
      have hψ : ψ.IsModal := hφ
      constructor
      · intro h
        by_contra hnot
        obtain ⟨Δ, Ξ, hle, hrel, hψnot⟩ := muIS5_truthLemma_box_witness Γ hψ.isWf hnot
        exact hψnot ((ih hψ Ξ).1 (h Δ Ξ hle hrel))
      · intro hbox Δ Ξ hle hrel
        exact (ih hψ Ξ).2 (hrel.1 ψ (hle hbox))
  | dia ψ ih =>
      have hψ : ψ.IsModal := hφ
      constructor
      · intro h
        obtain ⟨Ξ, hrel, hψΞ⟩ := h Γ Set.Subset.rfl
        exact hrel.2 ψ ((ih hψ Ξ).1 hψΞ)
      · intro hdia Δ hle
        obtain ⟨Ξ, hrel, hψΞ⟩ := muIS5_truthLemma_dia_witness Δ (hle hdia)
        exact ⟨Ξ, hrel, (ih hψ Ξ).2 hψΞ⟩
  | mu _ _ | nu _ _ => cases hφ

/-- Repaired Truth Lemma in the canonical $\mu\mathsf{IS5}$-model $M_c$: for every closed
collapsible formula `φ` and every $\mu\mathsf{IS5}$-theory `Γ` in $W_c$,
$M_c, \Gamma \models \varphi \iff \varphi \in \Gamma$. -/
theorem canonicalMuIS5Model_truthSet_collapsible_iff {P : Type u} {V : Type v} [DecidableEq V]
    {φ : Formula P V} (hc : φ.IsCollapsible) (hcl : φ.IsClosed)
    (Γ : CanonicalMuIS5World P V) :
    Γ ∈ φ.truthSet (canonicalMuIS5Model P V).toCKModel
        (fun x ↦ { Δ | Formula.var x ∈ Δ.1 }) ↔
      φ ∈ Γ.1 := by
  have hbiimp := MuIS5Provable.collapsible_biimp_of_isClosed hc hcl
  have hmp₁ : φ.imp φ.collapseToModal ∈ Γ.1 := Γ.2.provable_mem (MuIS5Provable.biimp_mp hbiimp)
  have hmp₂ : φ.collapseToModal.imp φ ∈ Γ.1 := Γ.2.provable_mem (MuIS5Provable.biimp_mpr hbiimp)
  have hmem_iff : φ.collapseToModal ∈ Γ.1 ↔ φ ∈ Γ.1 :=
    ⟨Γ.2.mp_mem hmp₂, Γ.2.mp_mem hmp₁⟩
  rw [← is5_collapsible_to_isModal_of_isClosed (canonicalMuIS5Model P V)
      (fun x ↦ { Δ | Formula.var x ∈ Δ.1 }) hc hcl,
    canonicalMuIS5Model_truthSet_modal_iff (Formula.collapseToModal_isModal φ) Γ]
  exact hmem_iff

/-- Repaired Truth Lemma in `canonicalIS5Model` (modal-theory projection): for every closed
collapsible formula `φ` and modal `CanonicalIS5World` `Γ`, truth at `Γ` coincides with membership of
`φ.collapseToModal` in `Γ`. -/
theorem canonicalIS5Model_truthSet_collapsible_iff {P : Type u} {V : Type v} [DecidableEq V]
    {φ : Formula P V} (hc : φ.IsCollapsible) (hcl : φ.IsClosed)
    (Γ : CanonicalIS5World P V) :
    Γ ∈ φ.truthSet (canonicalIS5Model P V).toCKModel
        (fun x ↦ { Δ | Formula.var x ∈ Δ.1 }) ↔
      φ.collapseToModal ∈ Γ.1 := by
  rw [← is5_collapsible_to_isModal_of_isClosed (canonicalIS5Model P V)
    (fun x ↦ { Δ | Formula.var x ∈ Δ.1 }) hc hcl]
  exact canonicalIS5Model_truthSet_iff (Formula.collapseToModal_isModal φ) Γ

/-- Provability reduction for closed collapsible formulas: `MuIS5Provable φ` iff
`IS5Provable φ.collapseToModal`. -/
theorem muIS5Provable_iff_is5Provable_collapseToModal {P : Type u} {V : Type v} [DecidableEq V]
    {φ : Formula P V} (hc : φ.IsCollapsible) (hcl : φ.IsClosed) :
    MuIS5Provable φ ↔ IS5Provable φ.collapseToModal := by
  constructor
  · intro hp
    refine (is5_completeness_closed (Formula.collapseToModal_isModal φ) hcl.collapseToModal).2
      fun M env ↦ ?_
    rw [is5_collapsible_to_isModal_of_isClosed M env hc hcl]
    exact hp.sound_closed hcl M env
  · intro his5
    exact MuIS5Provable.mp
      (MuIS5Provable.biimp_mpr (MuIS5Provable.collapsible_biimp_of_isClosed hc hcl))
      his5.toMuIS5

/-- Completeness of $\mu\mathsf{IS5}$ with respect to all $\mathsf{IS5}$-models for closed
formulas in the collapsible fragment `Formula.IsCollapsible`, proved directly via Zorn extension to
a canonical $\mu\mathsf{IS5}$-theory in $M_c$ (`canonicalMuIS5Model`). -/
theorem muIS5_completeness_collapsible {P : Type u} {V : Type v} [DecidableEq V]
    {φ : Formula P V} (hc : φ.IsCollapsible) (hcl : φ.IsClosed) :
    MuIS5Provable φ ↔
      ∀ (M : IS5Model.{u, max u v} P) (env : V → Set M.W),
        φ.truthSet M.toCKModel env = Set.univ := by
  constructor
  · intro hp M env
    exact hp.sound_closed hcl M env
  · intro hvalid
    by_contra hnot
    have hnot_ent : ¬ MuIS5Entails (∅ : Set (Formula P V)) φ := fun h ↦
      hnot (MuIS5Entails.provable_of_empty h)
    obtain ⟨Γ, _, hφnot⟩ :=
      exists_isMuIS5Theory_extension_notMem (S := ∅) (fun _ h ↦ False.elim h) hc.isWf hnot_ent
    let env : V → Set (canonicalMuIS5Model P V).W := fun x ↦ { Δ | Formula.var x ∈ Δ.1 }
    have hmem : Γ ∈ φ.truthSet (canonicalMuIS5Model P V).toCKModel env := by
      rw [hvalid (canonicalMuIS5Model P V) env]
      trivial
    exact hφnot ((canonicalMuIS5Model_truthSet_collapsible_iff hc hcl Γ).1 hmem)

/-! ### Non-Vacuity Benchmark Witness -/

/-- Concrete benchmark witness instantiating `canonicalMuIS5Model_truthSet_collapsible_iff`,
`MuIS5Provable.collapsible_biimp_of_isClosed`, and `muIS5_completeness_collapsible` on non-modal
closed collapsible formulas (both valid and falsifiable). -/
theorem example_muIS5_collapsible_benchmark :
    let φValid : Formula Bool ℕ := Formula.nu 0 (.dia ((Formula.top).or (.var 0)))
    let φFail : Formula Bool ℕ := Formula.mu 0 (.box ((Formula.prop false).and (.var 0)))
    ¬ φValid.IsModal ∧ φValid.IsClosed ∧ φValid.IsCollapsible ∧
      MuIS5Provable (φValid.biimp φValid.collapseToModal) ∧ MuIS5Provable φValid ∧
    ¬ φFail.IsModal ∧ φFail.IsClosed ∧ φFail.IsCollapsible ∧
      MuIS5Provable (φFail.biimp φFail.collapseToModal) ∧ ¬ MuIS5Provable φFail ∧
      (∃ Γ : CanonicalMuIS5World Bool ℕ,
        φFail ∉ Γ.1 ∧
        Γ ∉ φFail.truthSet (canonicalMuIS5Model Bool ℕ).toCKModel
          (fun x ↦ { Δ | Formula.var x ∈ Δ.1 })) := by
  intro φValid φFail
  have hvc : φValid.IsClosed := by rw [Formula.isClosed_iff]; simp [φValid]
  have hvcol : φValid.IsCollapsible := by simp [φValid]
  have hfc : φFail.IsClosed := by rw [Formula.isClosed_iff]; simp [φFail]
  have hfcol : φFail.IsCollapsible := by simp [φFail]
  have hnot_fail : ¬ MuIS5Provable φFail := by
    intro hp
    have hvalid := hp.sound_closed hfc exampleIS5Model (fun _ ↦ ∅)
    have hpre : (Formula.box ((Formula.prop false).and (.var 0))).truthSet
        exampleIS5Model.toCKModel (Function.update (fun _ : ℕ ↦ (∅ : Set exampleIS5Model.W)) 0 ∅)
        ⊆ (∅ : Set exampleIS5Model.W) := by
      intro w hw
      have hmem := hw w w (exampleIS5Model.le_refl w) (exampleIS5Model.rel_refl w)
      simp only [Formula.truthSet_and, Formula.truthSet_var, Function.update_self,
        Set.mem_inter_iff, Set.mem_empty_iff_false] at hmem
      exact hmem.2
    have hempty := Formula.truthSet_mu_le exampleIS5Model.toCKModel (fun _ ↦ ∅) hpre
    have h0 : ((0, 0) : Fin 2 × Fin 2) ∈ φFail.truthSet exampleIS5Model.toCKModel (fun _ ↦ ∅) := by
      rw [hvalid]; trivial
    exact hempty h0
  refine ⟨by simp [φValid], hvc, hvcol,
    MuIS5Provable.collapsible_biimp_of_isClosed hvcol hvc, ?_,
    by simp [φFail], hfc, hfcol,
    MuIS5Provable.collapsible_biimp_of_isClosed hfcol hfc, hnot_fail, ?_⟩
  · refine (muIS5_completeness_collapsible hvcol hvc).2 fun M env ↦ ?_
    rw [Set.eq_univ_iff_forall]
    intro w
    refine Formula.truthSet_le_nu M.toCKModel env ?_ (Set.mem_univ w)
    intro u _ v _
    exact ⟨v, M.rel_refl v, Or.inl trivial⟩
  · have hnot_ent : ¬ MuIS5Entails (∅ : Set (Formula Bool ℕ)) φFail := fun h ↦
      hnot_fail (MuIS5Entails.provable_of_empty h)
    obtain ⟨Γ, _, hφnot⟩ :=
      exists_isMuIS5Theory_extension_notMem (S := ∅) (fun _ h ↦ False.elim h) hfcol.isWf hnot_ent
    exact ⟨Γ, hφnot, fun hmem ↦
      hφnot ((canonicalMuIS5Model_truthSet_collapsible_iff hfcol hfc Γ).1 hmem)⟩

end Papers.arxiv_2308_16697

end
