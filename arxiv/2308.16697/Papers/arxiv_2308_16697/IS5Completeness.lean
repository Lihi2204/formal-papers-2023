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

public import Papers.arxiv_2308_16697.Models

import Mathlib.Order.Zorn

/-!
# Hilbert Calculus, Canonical Model, Counterexample, and Completeness for $\mathsf{IS5}$

Formalization of the Hilbert calculus $\mathsf{IS5}$, soundness over $\mathsf{IS5}$-models, the
canonical $\mathsf{IS5}$-model $M_c$, an explicit 4-world counterexample showing that the canonical
$\Box$-step proof in the paper cannot take $\Sigma := \Gamma^\Box$ without extending $\Gamma$, the
repaired Truth Lemma, and Ono--Fischer Servi completeness for $\mathsf{IS5}$.

## Main declarations

- `IS5Provable`, `IS5Entails`: Hilbert derivability for modal formulas in $\mathsf{IS5}$ and
  deduction from assumption sets (`IS5Entails.deduct`, `IS5Entails.iff_exists_list`).
- `IS5Provable.sound`, `IS5Provable.sound_closed`: soundness over every `IS5Model`.
- `IsIS5Theory`, `CanonicalIS5World`, `canonicalIS5Le`, `canonicalIS5Rel`, `canonicalIS5Val`:
  prime consistent $\mathsf{IS5}$-theories and the canonical bi-relational frame/valuation.
- `canonicalIS5Rel_isEquivRel`, `canonicalIS5Rel_isBackwardConfluent`, `canonicalIS5Model`:
  equivalence, backward confluence, and canonical `IS5Model` verification.
- `counterexampleModel`, `counterexampleTheory`, `counterexample_boxSet_not_prime`,
  `counterexample_no_rel_theory_omits_true`: 4-world counterexample to using $\Sigma := \Gamma^\Box$
  directly in the canonical $\Box$-step.
- `canonicalIS5Model_truthSet_iff`, `is5_completeness`, `is5_completeness_closed`: repaired Truth
  Lemma and Ono--Fischer Servi completeness theorem for $\mathsf{IS5}$.

## Source correspondence

- `mu-game-semantics.tex`:
  - Axioms and rules of $\mathsf{CK}$ and $\mathsf{IS5}$ (L276–308): `IS5Provable`.
  - Theorem 3 (Ono--Fischer Servi completeness, L346–348): `IS5Provable.sound`,
    `is5_completeness`, `is5_completeness_closed`.
- `mu-game-semantics.tex`:
  - $\mathsf{IS5}$-theories and canonical model $M_c$ (L1000–1013): `IsIS5Theory`,
    `CanonicalIS5World`, `canonicalIS5Model`.
  - `\label{lem::equiv_is_equiv}` (Lemma 18, L1015–1044): `canonicalIS5Rel_isEquivRel`.
  - `\label{lem::equiv_is_confluent}` (Lemma 19, L1046–1085): `canonicalIS5Rel_isBackwardConfluent`.
  - `\label{lem::mc-is-canonical}` (Lemma 20, L1088–1098): `canonicalIS5Model`.
  - Truth Lemma (modal fragment of Lemma 21 / `\label{lem::truth-lemma}`, L1102–1197):
    `canonicalIS5Model_truthSet_iff`.

## Formalization Notes

- In Lemma 19 (`\label{lem::equiv_is_confluent}`, L1065–1077), the backward-confluence argument
  switches between $\Sigma$ and $\Phi$ when checking primality ($\Phi \cup \{\varphi\}$ vs.
  $\Diamond\varphi \in \Sigma$); `exists_canonical_world_le_and_rel` proves primality directly via
  `box_or_distrib` and `IsIS5Theory.or_mem`.
- In the canonical $\Box$-step of Lemma 21 (L1161–1172), setting $\Sigma := \Gamma^\Box$ fails
  because $\Gamma^\Box$ need not be prime (`counterexample_boxSet_not_prime`) and in fact no
  $\mathsf{IS5}$-theory $\Sigma$ with $\Gamma \equiv_c \Sigma$ can omit $P$
  (`counterexample_no_rel_theory_omits_true`). The repaired proof first extends $\Gamma^\Box$ to a
  prime theory $\Sigma$ omitting $\psi$ and then constructs $\Delta \supseteq \Gamma$ with
  $\Delta \equiv_c \Sigma$.
- In the canonical $\Diamond$-step of Lemma 21 (L1176–1188), the closure $\Upsilon$ of
  $\Delta^\Box \cup \{\psi\}$ contains typos ($\Upsilon^\Box \subseteq \Sigma$ and
  $\chi \in \Upsilon^\Box$) and omits the verification via $DP$ and $N$ that Zorn's Lemma
  preserves $\Sigma \subseteq \Delta^\Diamond$, consistency, and primality; the repaired proof
  establishes these properties directly.
-/

@[expose] public section

namespace Papers.arxiv_2308_16697

universe u v w

/-! ### Hilbert Calculus $\mathsf{IS5}$ and Deduction Theorem -/

/-- Hilbert derivability for modal formulas in the intuitionistic modal logic $\mathsf{IS5}$. -/
inductive IS5Provable {P : Type u} {V : Type v} : Formula P V → Prop
  /-- Intuitionistic axiom `K`: $\varphi \to (\psi \to \varphi)$. -/
  | K {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal → IS5Provable (φ.imp (ψ.imp φ))
  /-- Intuitionistic axiom `S`:
  $(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$. -/
  | S {φ ψ χ : Formula P V} : φ.IsModal → ψ.IsModal → χ.IsModal →
      IS5Provable ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Conjunction left elimination: $(\varphi \land \psi) \to \varphi$. -/
  | and_elim₁ {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal → IS5Provable ((φ.and ψ).imp φ)
  /-- Conjunction right elimination: $(\varphi \land \psi) \to \psi$. -/
  | and_elim₂ {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal → IS5Provable ((φ.and ψ).imp ψ)
  /-- Conjunction introduction: $\varphi \to (\psi \to (\varphi \land \psi))$. -/
  | and_intro {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal →
      IS5Provable (φ.imp (ψ.imp (φ.and ψ)))
  /-- Disjunction left introduction: $\varphi \to (\varphi \lor \psi)$. -/
  | or_intro₁ {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal → IS5Provable (φ.imp (φ.or ψ))
  /-- Disjunction right introduction: $\psi \to (\varphi \lor \psi)$. -/
  | or_intro₂ {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal → IS5Provable (ψ.imp (φ.or ψ))
  /-- Disjunction elimination:
  $(\varphi \to \chi) \to ((\psi \to \chi) \to ((\varphi \lor \psi) \to \chi))$. -/
  | or_elim {φ ψ χ : Formula P V} : φ.IsModal → ψ.IsModal → χ.IsModal →
      IS5Provable ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Ex falso quodlibet: $\bot \to \varphi$. -/
  | bot_elim {φ : Formula P V} : φ.IsModal → IS5Provable (Formula.bot.imp φ)
  /-- Verum introduction: $\top$. -/
  | top_intro : IS5Provable Formula.top
  /-- Negation introduction: $(\varphi \to \bot) \to \neg \varphi$. -/
  | neg_intro {φ : Formula P V} : φ.IsModal → IS5Provable ((φ.imp .bot).imp φ.neg)
  /-- Negation elimination: $\neg \varphi \to (\varphi \to \bot)$. -/
  | neg_elim {φ : Formula P V} : φ.IsModal → IS5Provable (φ.neg.imp (φ.imp .bot))
  /-- Box normality axiom $K_\Box$: $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$. -/
  | K_box {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal →
      IS5Provable ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- Diamond normality axiom $K_\Diamond$:
  $\Box(\varphi \to \psi) \to (\Diamond\varphi \to \Diamond\psi)$. -/
  | K_dia {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal →
      IS5Provable ((φ.imp ψ).box.imp (φ.dia.imp ψ.dia))
  /-- Fischer Servi axiom $FS$: $(\Diamond\varphi \to \Box\psi) \to \Box(\varphi \to \psi)$. -/
  | FS {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal →
      IS5Provable ((φ.dia.imp ψ.box).imp (φ.imp ψ).box)
  /-- Disjunction property modal axiom $DP$:
  $\Diamond(\varphi \lor \psi) \to (\Diamond\varphi \lor \Diamond\psi)$. -/
  | DP {φ ψ : Formula P V} : φ.IsModal → ψ.IsModal →
      IS5Provable ((φ.or ψ).dia.imp (φ.dia.or ψ.dia))
  /-- Null-possibility axiom $N$: $\neg \Diamond \bot$. -/
  | N : IS5Provable (Formula.bot.dia.neg)
  /-- Truth axiom $T_\Box$: $\Box\varphi \to \varphi$. -/
  | T_box {φ : Formula P V} : φ.IsModal → IS5Provable (φ.box.imp φ)
  /-- Dual truth axiom $T_\Diamond$: $\varphi \to \Diamond\varphi$. -/
  | T_dia {φ : Formula P V} : φ.IsModal → IS5Provable (φ.imp φ.dia)
  /-- Positive introspection axiom $4_\Box$: $\Box\varphi \to \Box\Box\varphi$. -/
  | ax4_box {φ : Formula P V} : φ.IsModal → IS5Provable (φ.box.imp φ.box.box)
  /-- Positive introspection axiom $4_\Diamond$: $\Diamond\Diamond\varphi \to \Diamond\varphi$. -/
  | ax4_dia {φ : Formula P V} : φ.IsModal → IS5Provable (φ.dia.dia.imp φ.dia)
  /-- Negative introspection axiom $5_\Diamond$: $\Diamond\varphi \to \Box\Diamond\varphi$. -/
  | ax5_dia {φ : Formula P V} : φ.IsModal → IS5Provable (φ.dia.imp φ.dia.box)
  /-- Negative introspection axiom $5_\Box$: $\Diamond\Box\varphi \to \Box\varphi$. -/
  | ax5_box {φ : Formula P V} : φ.IsModal → IS5Provable (φ.box.dia.imp φ.box)
  /-- Necessitation rule: from $\vdash \varphi$ deduce $\vdash \Box\varphi$. -/
  | nec {φ : Formula P V} : IS5Provable φ → IS5Provable φ.box
  /-- Modus ponens: from $\vdash \varphi \to \psi$ and $\vdash \varphi$ deduce $\vdash \psi$. -/
  | mp {φ ψ : Formula P V} : IS5Provable (φ.imp ψ) → IS5Provable φ → IS5Provable ψ

namespace IS5Provable

variable {P : Type u} {V : Type v}

/-- Every `IS5Provable` formula is modal (free of fixed-point operators). -/
lemma isModal {φ : Formula P V} (h : IS5Provable φ) : φ.IsModal := by
  induction h with
  | K h₁ h₂ | and_elim₁ h₁ h₂ | and_elim₂ h₁ h₂ | and_intro h₁ h₂ | or_intro₁ h₁ h₂
  | or_intro₂ h₁ h₂ | K_box h₁ h₂ | K_dia h₁ h₂ | FS h₁ h₂ | DP h₁ h₂ =>
      simp [h₁, h₂]
  | S h₁ h₂ h₃ | or_elim h₁ h₂ h₃ => simp [h₁, h₂, h₃]
  | bot_elim h₁ | neg_intro h₁ | neg_elim h₁ | T_box h₁ | T_dia h₁ | ax4_box h₁ | ax4_dia h₁
  | ax5_dia h₁ | ax5_box h₁ => simp [h₁]
  | top_intro | N => simp
  | nec _ ih => simp [ih]
  | mp _ _ ih₁ _ => exact ih₁.2

/-- Combinator identity: $\varphi \to \varphi$. -/
lemma imp_refl {φ : Formula P V} (hφ : φ.IsModal) : IS5Provable (φ.imp φ) := by
  have hs := S hφ (by simp [hφ] : (φ.imp φ).IsModal) hφ
  exact mp (mp hs (K hφ (by simp [hφ]))) (K hφ hφ)

/-- Weakening rule: from $\vdash \psi$ deduce $\vdash \varphi \to \psi$. -/
lemma imp_of_right {φ ψ : Formula P V} (hφ : φ.IsModal) (hψ : IS5Provable ψ) :
    IS5Provable (φ.imp ψ) :=
  mp (K hψ.isModal hφ) hψ

/-- Implication prefixing: $(\psi \to \chi) \to ((\varphi \to \psi) \to (\varphi \to \chi))$. -/
lemma imp_prefix {φ ψ χ : Formula P V}
    (hφ : φ.IsModal) (hψ : ψ.IsModal) (hχ : χ.IsModal) :
    IS5Provable ((ψ.imp χ).imp ((φ.imp ψ).imp (φ.imp χ))) :=
  mp (mp (S (φ := ψ.imp χ) (ψ := φ.imp (ψ.imp χ)) (χ := (φ.imp ψ).imp (φ.imp χ))
      (by simp [hψ, hχ]) (by simp [hφ, hψ, hχ]) (by simp [hφ, hψ, hχ]))
    (mp (K (φ := (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))) (ψ := ψ.imp χ)
      (by simp [hφ, hψ, hχ]) (by simp [hψ, hχ])) (S hφ hψ hχ)))
    (K (φ := ψ.imp χ) (ψ := φ) (by simp [hψ, hχ]) hφ)

/-- Implication transitivity rule: from $\vdash \varphi \to \psi$ and $\vdash \psi \to \chi$
deduce $\vdash \varphi \to \chi$. -/
lemma imp_trans {φ ψ χ : Formula P V}
    (h₁ : IS5Provable (φ.imp ψ)) (h₂ : IS5Provable (ψ.imp χ)) :
    IS5Provable (φ.imp χ) :=
  mp (mp (imp_prefix h₁.isModal.1 h₁.isModal.2 h₂.isModal.2) h₂) h₁

/-- Modus ponens rule for box: from $\vdash \varphi \to \psi$ deduce
$\vdash \Box\varphi \to \Box\psi$. -/
lemma box_mono {φ ψ : Formula P V} (h : IS5Provable (φ.imp ψ)) :
    IS5Provable (φ.box.imp ψ.box) :=
  mp (K_box h.isModal.1 h.isModal.2) (nec h)

/-- Modus ponens rule for diamond: from $\vdash \varphi \to \psi$ deduce
$\vdash \Diamond\varphi \to \Diamond\psi$. -/
lemma dia_mono {φ ψ : Formula P V} (h : IS5Provable (φ.imp ψ)) :
    IS5Provable (φ.dia.imp ψ.dia) :=
  mp (K_dia h.isModal.1 h.isModal.2) (nec h)

end IS5Provable

/-- Entailment from a set of assumptions in $\mathsf{IS5}$ via `IS5Provable` and `mp`. -/
inductive IS5Entails {P : Type u} {V : Type v} (Γ : Set (Formula P V)) : Formula P V → Prop
  /-- Any `IS5Provable` formula is entailed by `Γ`. -/
  | of_provable {φ : Formula P V} : IS5Provable φ → IS5Entails Γ φ
  /-- Any modal formula in `Γ` is entailed by `Γ`. -/
  | hyp {φ : Formula P V} : φ ∈ Γ → φ.IsModal → IS5Entails Γ φ
  /-- Modus ponens under assumptions `Γ`. -/
  | mp {φ ψ : Formula P V} : IS5Entails Γ (φ.imp ψ) → IS5Entails Γ φ → IS5Entails Γ ψ

namespace IS5Entails

variable {P : Type u} {V : Type v}

/-- Every formula entailed by `Γ` in $\mathsf{IS5}$ is modal. -/
lemma isModal {Γ : Set (Formula P V)} {φ : Formula P V} (h : IS5Entails Γ φ) : φ.IsModal := by
  induction h with
  | of_provable hp => exact hp.isModal
  | hyp _ hm => exact hm
  | mp _ _ ih₁ _ => exact ih₁.2

/-- Monotonicity of `IS5Entails` with respect to assumption sets. -/
lemma mono {Γ Δ : Set (Formula P V)} (hsub : Γ ⊆ Δ) {φ : Formula P V}
    (h : IS5Entails Γ φ) : IS5Entails Δ φ := by
  induction h with
  | of_provable hp => exact of_provable hp
  | hyp hm hmod => exact hyp (hsub hm) hmod
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂

/-- Deduction theorem for `IS5Entails` (forward direction). -/
lemma deduct {Γ : Set (Formula P V)} {φ ψ : Formula P V}
    (h : IS5Entails (insert φ Γ) ψ) (hφ : φ.IsModal) :
    IS5Entails Γ (φ.imp ψ) := by
  induction h with
  | of_provable hp =>
      exact mp (of_provable (IS5Provable.K hp.isModal hφ)) (of_provable hp)
  | hyp hmem hm =>
      rcases hmem with rfl | hmem
      · exact of_provable (IS5Provable.imp_refl hφ)
      · exact mp (of_provable (IS5Provable.K hm hφ)) (hyp hmem hm)
  | mp h₁ h₂ ih₁ ih₂ =>
      exact mp (mp (of_provable (IS5Provable.S hφ h₂.isModal h₁.isModal.2)) ih₁) ih₂

/-- Equivalence form of the deduction theorem for `IS5Entails`. -/
lemma deduct_iff {Γ : Set (Formula P V)} {φ ψ : Formula P V} (hφ : φ.IsModal) :
    IS5Entails (insert φ Γ) ψ ↔ IS5Entails Γ (φ.imp ψ) :=
  ⟨fun h ↦ deduct h hφ, fun h ↦ mp (mono (Set.subset_insert φ Γ) h) (hyp (Set.mem_insert φ Γ) hφ)⟩

/-- Entailment from the empty set coincides with `IS5Provable`. -/
lemma provable_of_empty {φ : Formula P V} (h : IS5Entails (∅ : Set (Formula P V)) φ) :
    IS5Provable φ := by
  induction h with
  | of_provable hp => exact hp
  | hyp hmem _ => exact False.elim hmem
  | mp _ _ ih₁ ih₂ => exact IS5Provable.mp ih₁ ih₂

/-- Finite-list compactness for `IS5Entails`. -/
lemma compact_list {Γ : Set (Formula P V)} {φ : Formula P V} (h : IS5Entails Γ φ) :
    ∃ l : List (Formula P V), (∀ ψ ∈ l, ψ ∈ Γ ∧ ψ.IsModal) ∧
      IS5Entails {ψ | ψ ∈ l} φ := by
  induction h with
  | of_provable hp => exact ⟨[], fun _ hmem ↦ by simp at hmem, of_provable hp⟩
  | hyp hmem hm =>
      exact ⟨[_], fun _ hψ ↦ by simp only [List.mem_singleton] at hψ; subst hψ; exact ⟨hmem, hm⟩,
        hyp (by simp) hm⟩
  | mp _ _ ih₁ ih₂ =>
      obtain ⟨l₁, hl₁, he₁⟩ := ih₁
      obtain ⟨l₂, hl₂, he₂⟩ := ih₂
      refine ⟨l₁ ++ l₂, fun ψ hψ ↦ ?_, mp (mono ?_ he₁) (mono ?_ he₂)⟩
      · simp only [List.mem_append] at hψ; exact hψ.elim (hl₁ ψ) (hl₂ ψ)
      · intro ψ hψ; exact List.mem_append.2 (Or.inl hψ)
      · intro ψ hψ; exact List.mem_append.2 (Or.inr hψ)

private lemma foldr_imp_isModal :
    ∀ {l : List (Formula P V)} {χ : Formula P V},
      (∀ a ∈ l, a.IsModal) → χ.IsModal → (l.foldr Formula.imp χ).IsModal
  | [], _, _, hχ => hχ
  | a :: t, _, hl, hχ => ⟨hl a (by simp), foldr_imp_isModal (fun x hx ↦ hl x (by simp [hx])) hχ⟩

private lemma foldr_imp_comm_cons_ax :
    ∀ (l : List (Formula P V)) {a χ : Formula P V},
      (∀ x ∈ l, x.IsModal) → a.IsModal → χ.IsModal →
      IS5Provable ((l.foldr Formula.imp (a.imp χ)).imp (a.imp (l.foldr Formula.imp χ)))
  | [], a, χ, _, ha, hχ => IS5Provable.imp_refl (by simp [ha, hχ])
  | b :: t, a, χ, hl, ha, hχ => by
      have hb : b.IsModal := hl b (by simp)
      have ht : ∀ x ∈ t, x.IsModal := fun x hx ↦ hl x (by simp [hx])
      have hB : (t.foldr Formula.imp (a.imp χ)).IsModal := foldr_imp_isModal ht (by simp [ha, hχ])
      have ih := foldr_imp_comm_cons_ax t ht ha hχ
      apply provable_of_empty
      refine deduct (deduct (deduct ?_ hb) ha) (by simp [hb, hB])
      exact mp (mp (of_provable ih)
        (mp (hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (by simp [hb, hB])) (hyp (Set.mem_insert _ _) hb)))
        (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) ha)

/-- Commuting a single premise from the inner head of `List.foldr Formula.imp` to the front. -/
lemma foldr_imp_comm_cons {l : List (Formula P V)} {a χ : Formula P V}
    (hl : ∀ x ∈ l, x.IsModal) (ha : a.IsModal) (hχ : χ.IsModal)
    (h : IS5Provable (l.foldr Formula.imp (a.imp χ))) :
    IS5Provable (a.imp (l.foldr Formula.imp χ)) :=
  IS5Provable.mp (foldr_imp_comm_cons_ax l hl ha hχ) h

private lemma entails_of_provable_foldr {Γ : Set (Formula P V)}
    {l : List (Formula P V)} {χ : Formula P V}
    (hl : ∀ ψ ∈ l, ψ ∈ Γ) (hp : IS5Provable (l.foldr Formula.imp χ)) : IS5Entails Γ χ := by
  have he : IS5Entails Γ (l.foldr Formula.imp χ) := of_provable hp
  clear hp
  induction l generalizing χ with
  | nil => exact he
  | cons a t ih =>
      exact ih (fun ψ hψ ↦ hl ψ (by simp [hψ]))
        (mp he (hyp (hl a (by simp)) he.isModal.1))

private lemma provable_foldr_of_entails :
    ∀ {l : List (Formula P V)} {χ : Formula P V},
      (∀ ψ ∈ l, ψ.IsModal) → IS5Entails {ψ | ψ ∈ l} χ → IS5Provable (l.foldr Formula.imp χ)
  | [], _, _, h => provable_of_empty (mono (fun _ hmem ↦ by simp at hmem) h)
  | a :: t, χ, hl, h => by
      have ha : a.IsModal := hl a (by simp)
      have ht : ∀ x ∈ t, x.IsModal := fun x hx ↦ hl x (by simp [hx])
      have hd : IS5Entails {ψ | ψ ∈ t} (a.imp χ) :=
        deduct (mono (fun x hx ↦ by simp_all) h) ha
      exact foldr_imp_comm_cons ht ha h.isModal (provable_foldr_of_entails ht hd)

/-- Equivalence between `IS5Entails` and finite-list implication derivability. -/
theorem iff_exists_list {Γ : Set (Formula P V)} {φ : Formula P V} :
    IS5Entails Γ φ ↔
      ∃ l : List (Formula P V), (∀ ψ ∈ l, ψ ∈ Γ) ∧ IS5Provable (l.foldr Formula.imp φ) := by
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := compact_list h
    exact ⟨l, fun ψ hψ ↦ (hl ψ hψ).1, provable_foldr_of_entails (fun ψ hψ ↦ (hl ψ hψ).2) he⟩
  · rintro ⟨l, hl, hp⟩
    exact entails_of_provable_foldr hl hp

private lemma compact_union_dia_entails {Γ Ψ : Set (Formula P V)} {χ : Formula P V}
    (h : IS5Entails (Γ ∪ Formula.dia '' Ψ) χ) :
    ∃ (lΓ ls : List (Formula P V)),
      (∀ a ∈ lΓ, a ∈ Γ ∧ a.IsModal) ∧ (∀ b ∈ ls, b ∈ Ψ ∧ b.IsModal) ∧
      IS5Entails {x | x ∈ ls.map Formula.dia ++ lΓ} χ := by
  induction h with
  | of_provable hp => exact ⟨[], [], fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, of_provable hp⟩
  | @hyp φ hmem hm =>
      rcases hmem with hΓ | ⟨b, hb, rfl⟩
      · exact ⟨[φ], [], fun _ h ↦ by simp only [List.mem_singleton] at h; subst h; exact ⟨hΓ, hm⟩,
          fun _ h ↦ by simp at h, hyp (by simp) hm⟩
      · exact ⟨[], [b], fun _ h ↦ by simp at h,
          fun _ h ↦ by simp only [List.mem_singleton] at h; subst h; exact ⟨hb, hm⟩,
          hyp (by simp) hm⟩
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

/-- Finite-list decomposition of derivations from `Γ ∪ ◇''Ψ`. -/
lemma compact_union_dia {Γ Ψ : Set (Formula P V)} {χ : Formula P V}
    (h : IS5Entails (Γ ∪ Formula.dia '' Ψ) χ) :
    ∃ (lΓ ls : List (Formula P V)),
      (∀ a ∈ lΓ, a ∈ Γ ∧ a.IsModal) ∧ (∀ b ∈ ls, b ∈ Ψ ∧ b.IsModal) ∧
      IS5Provable ((ls.map Formula.dia).foldr Formula.imp (lΓ.foldr Formula.imp χ)) := by
  obtain ⟨lΓ, ls, hΓ, hs, he⟩ := compact_union_dia_entails h
  have hm : ∀ x ∈ ls.map Formula.dia ++ lΓ, x.IsModal := by
    intro x hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ⟨b, hb, rfl⟩ | ha
    · exact (hs b hb).2
    · exact (hΓ x ha).2
  have hp := provable_foldr_of_entails hm he
  rw [List.foldr_append] at hp
  exact ⟨lΓ, ls, hΓ, hs, hp⟩

/-- Composition inside the consequent: from $\vdash \psi \to \chi$ deduce
$\vdash (\varphi \to \psi) \to (\varphi \to \chi)$. -/
lemma imp_comp_right_provable {φ ψ χ : Formula P V}
    (hφ : φ.IsModal) (h : IS5Provable (ψ.imp χ)) :
    IS5Provable ((φ.imp ψ).imp (φ.imp χ)) :=
  IS5Provable.mp (IS5Provable.imp_prefix hφ h.isModal.1 h.isModal.2) h

/-- Box distribution over `List.foldr Formula.imp` (implication form). -/
lemma box_foldr_imp_ax :
    ∀ (l : List (Formula P V)) {χ : Formula P V},
      (∀ a ∈ l, a.IsModal) → χ.IsModal →
      IS5Provable ((l.foldr Formula.imp χ).box.imp ((l.map Formula.box).foldr Formula.imp χ.box))
  | [], _, _, hχ => IS5Provable.imp_refl (by simp [hχ])
  | a :: t, χ, hl, hχ => by
      have ha : a.IsModal := hl a (by simp)
      have ht : ∀ x ∈ t, x.IsModal := fun x hx ↦ hl x (by simp [hx])
      have hk := IS5Provable.K_box ha (foldr_imp_isModal ht hχ)
      have ih := box_foldr_imp_ax t ht hχ
      exact IS5Provable.imp_trans hk (imp_comp_right_provable (by simp [ha]) ih)

/-- Box distribution over `List.foldr Formula.imp`. -/
lemma box_foldr_imp {l : List (Formula P V)} {χ : Formula P V}
    (hl : ∀ a ∈ l, a.IsModal) (hχ : χ.IsModal) (h : IS5Provable (l.foldr Formula.imp χ)) :
    IS5Provable ((l.map Formula.box).foldr Formula.imp χ.box) :=
  IS5Provable.mp (box_foldr_imp_ax l hl hχ) (IS5Provable.nec h)

private lemma foldr_imp_map_conseq_ax :
    ∀ (l : List (Formula P V)) {ψ χ : Formula P V},
      (∀ a ∈ l, a.IsModal) → IS5Provable (ψ.imp χ) →
      IS5Provable ((l.foldr Formula.imp ψ).imp (l.foldr Formula.imp χ))
  | [], _, _, _, himp => himp
  | a :: t, _, _, hl, himp =>
      imp_comp_right_provable (hl a (by simp))
        (foldr_imp_map_conseq_ax t (fun x hx ↦ hl x (by simp [hx])) himp)

/-- Lifting an implication at the innermost consequent of `List.foldr Formula.imp`. -/
lemma foldr_imp_map_conseq {l : List (Formula P V)} {ψ χ : Formula P V}
    (hl : ∀ a ∈ l, a.IsModal) (himp : IS5Provable (ψ.imp χ))
    (hp : IS5Provable (l.foldr Formula.imp ψ)) : IS5Provable (l.foldr Formula.imp χ) :=
  IS5Provable.mp (foldr_imp_map_conseq_ax l hl himp) hp

/-- Finite conjunction of a list of formulas (`top` on `[]`). -/
def bigAnd : List (Formula P V) → Formula P V
  | [] => .top
  | a :: t => a.and (bigAnd t)

/-- Base case for finite conjunction `bigAnd []`. -/
@[simp] lemma bigAnd_nil : (bigAnd ([] : List (Formula P V))) = .top := rfl

/-- Recursive step for finite conjunction `bigAnd (a :: t)`. -/
@[simp] lemma bigAnd_cons (a : Formula P V) (t : List (Formula P V)) :
    bigAnd (a :: t) = a.and (bigAnd t) := rfl

/-- Finite conjunction of modal formulas is modal. -/
lemma bigAnd_isModal {l : List (Formula P V)} (hl : ∀ a ∈ l, a.IsModal) :
    (bigAnd l).IsModal := by
  induction l with
  | nil => simp
  | cons a t ih => exact ⟨hl a (by simp), ih (fun x hx ↦ hl x (by simp [hx]))⟩

/-- Implication from curried list implication to `bigAnd`-antecedent implication. -/
lemma bigAnd_imp_foldr_ax :
    ∀ (l : List (Formula P V)) {χ : Formula P V},
      (∀ a ∈ l, a.IsModal) → χ.IsModal →
      IS5Provable ((l.foldr Formula.imp χ).imp ((bigAnd l).imp χ))
  | [], χ, _, hχ => IS5Provable.K hχ (by simp)
  | a :: t, χ, hl, hχ => by
      have ha : a.IsModal := hl a (by simp)
      have ht : ∀ x ∈ t, x.IsModal := fun x hx ↦ hl x (by simp [hx])
      have hba : (bigAnd t).IsModal := bigAnd_isModal ht
      have htf : (t.foldr Formula.imp χ).IsModal := foldr_imp_isModal ht hχ
      have ih := bigAnd_imp_foldr_ax t ht hχ
      apply provable_of_empty
      refine deduct (deduct ?_ (by simp [ha, hba])) (by simp [ha, htf])
      exact mp (mp (of_provable ih)
        (mp (hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simp [ha, htf]))
          (mp (of_provable (IS5Provable.and_elim₁ ha hba))
            (hyp (Set.mem_insert _ _) (by simp [ha, hba])))))
        (mp (of_provable (IS5Provable.and_elim₂ ha hba))
          (hyp (Set.mem_insert _ _) (by simp [ha, hba])))

/-- Convert a curried list-implication theorem into an implication from `bigAnd l`. -/
lemma bigAnd_imp_of_foldr {l : List (Formula P V)} {χ : Formula P V}
    (hl : ∀ a ∈ l, a.IsModal) (hχ : χ.IsModal)
    (h : IS5Provable (l.foldr Formula.imp χ)) : IS5Provable ((bigAnd l).imp χ) :=
  IS5Provable.mp (bigAnd_imp_foldr_ax l hl hχ) h

/-- Box distributes over disjunction in the upward direction:
$\Box\varphi \lor \Box\psi \to \Box(\varphi \lor \psi)$. -/
lemma box_or_distrib {φ ψ : Formula P V} (hφ : φ.IsModal) (hψ : ψ.IsModal) :
    IS5Provable ((φ.box.or ψ.box).imp (φ.or ψ).box) := by
  have h₁ : IS5Provable (φ.box.imp (φ.or ψ).box) :=
    IS5Provable.box_mono (IS5Provable.or_intro₁ hφ hψ)
  have h₂ : IS5Provable (ψ.box.imp (φ.or ψ).box) :=
    IS5Provable.box_mono (IS5Provable.or_intro₂ hφ hψ)
  exact IS5Provable.mp (IS5Provable.mp (IS5Provable.or_elim (by simp [hφ]) (by simp [hψ])
    (by simp [hφ, hψ])) h₁) h₂

end IS5Entails

/-! ### Soundness of $\mathsf{IS5}$ -/

namespace IS5Provable

variable {P : Type u} {V : Type v}

/-- Soundness of `IS5Provable` over every `IS5Model P` under persistent valuations. -/
theorem sound [DecidableEq V] {φ : Formula P V} (hp : IS5Provable φ)
    (M : IS5Model.{u, w} P) (env : V → Set M.W)
    (henv : ∀ y : V, M.toCKModel.IsPersistent (env y)) :
    φ.truthSet M.toCKModel env = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  induction hp with
  | K hφ _ =>
      intro w v _ hv u hvu _
      exact Formula.truthSet_isPersistent M.toCKModel hφ.isWf (fun y _ ↦ henv y) hvu hv
  | S _ _ _ =>
      intro w v _ hv₁ u hvu hv₂ z huz hvz
      exact hv₁ z (M.le_trans hvu huz) hvz z (M.le_refl z) (hv₂ z huz hvz)
  | and_elim₁ _ _ => intro w v _ hv; exact hv.1
  | and_elim₂ _ _ => intro w v _ hv; exact hv.2
  | and_intro hφ _ =>
      intro w v _ hv u hvu hu
      exact ⟨Formula.truthSet_isPersistent M.toCKModel hφ.isWf (fun y _ ↦ henv y) hvu hv, hu⟩
  | or_intro₁ _ _ => intro w v _ hv; exact Or.inl hv
  | or_intro₂ _ _ => intro w v _ hv; exact Or.inr hv
  | or_elim _ _ _ =>
      intro w v _ h₁ u hvu h₂ z huz hdisj
      rcases hdisj with hz | hz
      · exact h₁ z (M.le_trans hvu huz) hz
      · exact h₂ z huz hz
  | bot_elim _ =>
      intro w v _ hv
      rw [Formula.truthSet_bot, M.fallible_eq_empty] at hv
      exact hv.elim
  | top_intro => intro w; trivial
  | neg_intro _ =>
      intro w v _ hv u hvu hu
      have hbot := hv u hvu hu
      rw [Formula.truthSet_bot, M.fallible_eq_empty] at hbot
      exact hbot
  | neg_elim _ =>
      intro w v _ hv u hvu hu
      exfalso
      exact hv u hvu hu
  | K_box _ _ =>
      intro w v _ hv₁ u hvu hv₂ z x huz hzx
      exact hv₁ z x (M.le_trans hvu huz) hzx x (M.le_refl x) (hv₂ z x huz hzx)
  | K_dia _ _ =>
      intro w v _ hv₁ u hvu hv₂ z huz
      obtain ⟨x, hzx, hx⟩ := hv₂ z huz
      have himp := hv₁ z x (M.le_trans hvu huz) hzx
      exact ⟨x, hzx, himp x (M.le_refl x) hx⟩
  | @FS φ ψ hφ _ =>
      intro w v _ hv u x hvu hux y hyx hy
      obtain ⟨z, hxz, hzy⟩ := M.isBackwardConfluent hux hyx
      have hz_dia : z ∈ (Formula.dia φ).truthSet M.toCKModel env := by
        intro r hzr
        obtain ⟨s, hys, hrs⟩ := M.isForwardConfluent hzy hzr
        exact ⟨s, hrs, Formula.truthSet_isPersistent M.toCKModel hφ.isWf (fun k _ ↦ henv k) hys hy⟩
      exact hv z (M.le_trans hvu hxz) hz_dia z y (M.le_refl z) hzy
  | DP hφ hψ =>
      intro w v _ hv
      obtain ⟨u, hvu, hu⟩ := hv v (M.le_refl v)
      rcases hu with hu | hu
      · refine Or.inl fun z hvz ↦ ?_
        obtain ⟨u', huu', hzu'⟩ := M.isForwardConfluent hvu hvz
        exact ⟨u', hzu',
          Formula.truthSet_isPersistent M.toCKModel hφ.isWf (fun k _ ↦ henv k) huu' hu⟩
      · refine Or.inr fun z hvz ↦ ?_
        obtain ⟨u', huu', hzu'⟩ := M.isForwardConfluent hvu hvz
        exact ⟨u', hzu',
          Formula.truthSet_isPersistent M.toCKModel hψ.isWf (fun k _ ↦ henv k) huu' hu⟩
  | N =>
      intro w v _ hv
      obtain ⟨u, _, hu⟩ := hv v (M.le_refl v)
      rw [Formula.truthSet_bot, M.fallible_eq_empty] at hu
      exact hu
  | T_box _ => intro w v _ hv; exact hv v v (M.le_refl v) (M.rel_refl v)
  | T_dia hφ =>
      intro w v _ hv u hvu
      exact ⟨u, M.rel_refl u,
        Formula.truthSet_isPersistent M.toCKModel hφ.isWf (fun k _ ↦ henv k) hvu hv⟩
  | ax4_box _ =>
      intro w v _ hv u x hvu hux y r hxy hyr
      obtain ⟨z, hvz, hzr⟩ := M.compRel_trans ⟨u, hvu, hux⟩ ⟨y, hxy, hyr⟩
      exact hv z r hvz hzr
  | ax4_dia _ =>
      intro w v _ hv u hvu
      obtain ⟨x, hux, hx⟩ := hv u hvu
      obtain ⟨y, hxy, hy⟩ := hx x (M.le_refl x)
      exact ⟨y, M.rel_trans hux hxy, hy⟩
  | ax5_dia hφ =>
      intro w v _ hv u x hvu hux y hyx
      obtain ⟨z, huz, hz⟩ := hv u hvu
      have hxz : (x, z) ∈ M.rel := M.rel_trans (M.rel_symm hux) huz
      obtain ⟨z', hzz', hyz'⟩ := M.isForwardConfluent hxz hyx
      exact ⟨z', hyz',
        Formula.truthSet_isPersistent M.toCKModel hφ.isWf (fun k _ ↦ henv k) hzz' hz⟩
  | ax5_box _ =>
      intro w v _ hv u x hvu hux
      obtain ⟨z, huz, hz⟩ := hv u hvu
      exact hz z x (M.le_refl z) (M.rel_trans (M.rel_symm huz) hux)
  | nec _ ih =>
      intro w v u _ _; exact ih u
  | mp _ _ ih₁ ih₂ =>
      intro w; exact ih₁ w w (M.le_refl w) (ih₂ w)

/-- Closed `IS5Provable` formulas hold on every `IS5Model` under any valuation `env`. -/
theorem sound_closed [DecidableEq V] {φ : Formula P V} (hp : IS5Provable φ)
    (hc : φ.IsClosed) (M : IS5Model.{u, w} P) (env : V → Set M.W) :
    φ.truthSet M.toCKModel env = Set.univ := by
  have hcongr : φ.truthSet M.toCKModel env = φ.truthSet M.toCKModel (fun _ ↦ ∅) :=
    Formula.truthSet_congr M.toCKModel fun y hy ↦ by
      rw [(Formula.isClosed_iff φ).1 hc] at hy; simp at hy
  rw [hcongr]
  exact hp.sound M (fun _ ↦ ∅) fun _ ↦ M.toCKModel.isPersistent_empty

end IS5Provable

/-! ### Canonical $\mathsf{IS5}$ Model and Frame Properties -/

/-- A prime, consistent $\mathsf{IS5}$-theory of modal formulas. -/
structure IsIS5Theory {P : Type u} {V : Type v} (Γ : Set (Formula P V)) : Prop where
  /-- Every formula in `Γ` is modal. -/
  isModal : ∀ {φ : Formula P V}, φ ∈ Γ → φ.IsModal
  /-- `Γ` contains every `IS5Provable` formula. -/
  provable_mem : ∀ {φ : Formula P V}, IS5Provable φ → φ ∈ Γ
  /-- `Γ` is closed under modus ponens. -/
  mp_mem : ∀ {φ ψ : Formula P V}, φ.imp ψ ∈ Γ → φ ∈ Γ → ψ ∈ Γ
  /-- `Γ` is consistent (`⊥ ∉ Γ`). -/
  bot_notMem : Formula.bot ∉ Γ
  /-- `Γ` has the disjunction property. -/
  or_mem : ∀ {φ ψ : Formula P V}, φ.or ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ

namespace IsIS5Theory

variable {P : Type u} {V : Type v}

/-- Characterization of `IsIS5Theory` as a conjunction of its defining conditions. -/
lemma iff_conj (Γ : Set (Formula P V)) :
    IsIS5Theory Γ ↔
      (∀ φ ∈ Γ, φ.IsModal) ∧
      (∀ φ, IS5Provable φ → φ ∈ Γ) ∧
      (∀ φ ψ, φ.imp ψ ∈ Γ → φ ∈ Γ → ψ ∈ Γ) ∧
      Formula.bot ∉ Γ ∧
      (∀ φ ψ, φ.or ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ) :=
  ⟨fun h ↦ ⟨fun _ ↦ h.isModal, fun _ ↦ h.provable_mem, fun _ _ ↦ h.mp_mem, h.bot_notMem,
      fun _ _ ↦ h.or_mem⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨fun h ↦ h1 _ h, fun h ↦ h2 _ h, fun h₁ h₂ ↦ h3 _ _ h₁ h₂, h4,
      fun h ↦ h5 _ _ h⟩⟩

/-- Every formula entailed by a subset of an `IsIS5Theory` belongs to it. -/
lemma entails_mem {Γ S : Set (Formula P V)} (hΓ : IsIS5Theory Γ) (hsub : S ⊆ Γ)
    {φ : Formula P V} (h : IS5Entails S φ) : φ ∈ Γ := by
  induction h with
  | of_provable hp => exact hΓ.provable_mem hp
  | hyp hm _ => exact hsub hm
  | mp _ _ ih₁ ih₂ => exact hΓ.mp_mem ih₁ ih₂

/-- Any formula entailed by `Γ` itself belongs to `Γ`. -/
lemma entails_self_mem {Γ : Set (Formula P V)} (hΓ : IsIS5Theory Γ) {φ : Formula P V}
    (h : IS5Entails Γ φ) : φ ∈ Γ :=
  hΓ.entails_mem Set.Subset.rfl h

/-- Finite conjunctions of elements of an `IsIS5Theory` belong to the theory. -/
lemma bigAnd_mem {Γ : Set (Formula P V)} (hΓ : IsIS5Theory Γ) :
    ∀ l : List (Formula P V), (∀ a ∈ l, a ∈ Γ) → IS5Entails.bigAnd l ∈ Γ
  | [], _ => hΓ.provable_mem IS5Provable.top_intro
  | a :: t, hl => by
      have ha : a ∈ Γ := hl a (by simp)
      have ht : IS5Entails.bigAnd t ∈ Γ := bigAnd_mem hΓ t (fun x hx ↦ hl x (by simp [hx]))
      exact hΓ.mp_mem (hΓ.mp_mem (hΓ.provable_mem (IS5Provable.and_intro (hΓ.isModal ha)
        (hΓ.isModal ht))) ha) ht

/-- If `φ ∈ Γ` for an `IsIS5Theory Γ`, then `□◇φ ∈ Γ`. -/
lemma dia_box_mem {Γ : Set (Formula P V)} (hΓ : IsIS5Theory Γ) {φ : Formula P V}
    (h : φ ∈ Γ) : φ.dia.box ∈ Γ := by
  have hm := hΓ.isModal h
  exact hΓ.mp_mem (hΓ.provable_mem (IS5Provable.ax5_dia hm))
    (hΓ.mp_mem (hΓ.provable_mem (IS5Provable.T_dia hm)) h)

/-- If `◇□φ ∈ Γ` for an `IsIS5Theory Γ`, then `φ ∈ Γ`. -/
lemma of_dia_box_mem {Γ : Set (Formula P V)} (hΓ : IsIS5Theory Γ) {φ : Formula P V}
    (h : φ.box.dia ∈ Γ) : φ ∈ Γ := by
  have hm : φ.IsModal := hΓ.isModal (φ := φ.box.dia) h
  exact hΓ.mp_mem (hΓ.provable_mem (IS5Provable.T_box hm))
    (hΓ.mp_mem (hΓ.provable_mem (IS5Provable.ax5_box hm)) h)

end IsIS5Theory

/-- Worlds of the canonical $\mathsf{IS5}$-model: prime consistent $\mathsf{IS5}$-theories. -/
abbrev CanonicalIS5World (P : Type u) (V : Type v) : Type (max u v) :=
  { Γ : Set (Formula P V) // IsIS5Theory Γ }

/-- Intuitionistic order on canonical worlds: set inclusion $\Gamma \subseteq \Delta$. -/
def canonicalIS5Le {P : Type u} {V : Type v} (Γ Δ : CanonicalIS5World P V) : Prop :=
  Γ.1 ⊆ Δ.1

/-- Modal equivalence relation on canonical worlds: $\Gamma^\Box \subseteq \Delta$ and
$\Delta \subseteq \Gamma^\Diamond$. -/
def canonicalIS5Rel (P : Type u) (V : Type v) :
    SetRel (CanonicalIS5World P V) (CanonicalIS5World P V) :=
  { p | (∀ φ, Formula.box φ ∈ p.1.1 → φ ∈ p.2.1) ∧ (∀ φ, φ ∈ p.2.1 → Formula.dia φ ∈ p.1.1) }

/-- Canonical valuation: atom $p$ holds at $\Gamma$ iff $p \in \Gamma$. -/
def canonicalIS5Val {P : Type u} {V : Type v} (p : P) : Set (CanonicalIS5World P V) :=
  { Γ | Formula.prop p ∈ Γ.1 }

private lemma entails_of_provable_closed {P : Type u} {V : Type v} {Φ : Set (Formula P V)}
    (hprov : ∀ {θ : Formula P V}, IS5Provable θ → θ ∈ Φ)
    (hmp : ∀ {α β : Formula P V}, α.imp β ∈ Φ → α ∈ Φ → β ∈ Φ)
    {θ : Formula P V} (h : IS5Entails Φ θ) : θ ∈ Φ := by
  induction h with
  | of_provable hp => exact hprov hp
  | hyp hm _ => exact hm
  | mp _ _ ih₁ ih₂ => exact hmp ih₁ ih₂

private lemma zorn_extend_mp_closed {P : Type u} {V : Type v}
    {S : Set (Formula P V)} (hS : ∀ θ ∈ S, θ.IsModal)
    (R : Formula P V → Prop) (hR0 : ∀ θ : Formula P V, IS5Entails S θ → R θ) :
    ∃ M : Set (Formula P V), S ⊆ M ∧ (∀ θ ∈ M, θ.IsModal) ∧
      (∀ θ, IS5Provable θ → θ ∈ M) ∧ (∀ α β, α.imp β ∈ M → α ∈ M → β ∈ M) ∧
      (∀ θ ∈ M, R θ) ∧
      (∀ γ : Formula P V, γ.IsModal → γ ∉ M → ∃ θ : Formula P V, γ.imp θ ∈ M ∧ ¬ R θ) := by
  let family : Set (Set (Formula P V)) :=
    { Φ | S ⊆ Φ ∧ (∀ θ ∈ Φ, θ.IsModal) ∧ (∀ θ, IS5Provable θ → θ ∈ Φ) ∧
      (∀ α β, α.imp β ∈ Φ → α ∈ Φ → β ∈ Φ) ∧ (∀ θ ∈ Φ, R θ) }
  let Φ₀ : Set (Formula P V) := { θ | IS5Entails S θ }
  have hΦ₀ : Φ₀ ∈ family :=
    ⟨fun θ hθ ↦ IS5Entails.hyp hθ (hS θ hθ), fun _ h ↦ h.isModal,
     fun _ h ↦ IS5Entails.of_provable h, fun _ _ h₁ h₂ ↦ IS5Entails.mp h₁ h₂, hR0⟩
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
  let M' : Set (Formula P V) := { θ | IS5Entails (insert γ M) θ }
  have hnotR : ¬ (∀ θ ∈ M', R θ) := by
    intro hR'
    have hM'fam : M' ∈ family :=
      ⟨Set.Subset.trans hSsubM (Set.Subset.trans (Set.subset_insert γ M)
          (fun θ hθ ↦ IS5Entails.hyp hθ (by
            rcases hθ with rfl | hθM
            · exact hγ
            · exact hM.2.1 _ hθM))),
       fun _ h ↦ h.isModal, fun _ h ↦ IS5Entails.of_provable h,
       fun _ _ h₁ h₂ ↦ IS5Entails.mp h₁ h₂, hR'⟩
    have hMM' : M ⊆ M' := fun θ hθ ↦
      IS5Entails.hyp (Set.mem_insert_of_mem γ hθ) (hM.2.1 _ hθ)
    exact hγnot (hMmax.eq_of_le hM'fam hMM' ▸ IS5Entails.hyp (Set.mem_insert γ M) hγ)
  push Not at hnotR
  obtain ⟨θ, hθe, hθnot⟩ := hnotR
  exact ⟨θ, entails_of_provable_closed (fun h ↦ hM.2.2.1 _ h)
    (fun h₁ h₂ ↦ hM.2.2.2.1 _ _ h₁ h₂) (IS5Entails.deduct hθe hγ), hθnot⟩

/-- Zorn extension lemma: any modal set `S` not entailing modal `ψ` extends to a canonical
world omitting `ψ`. -/
theorem exists_isIS5Theory_extension_notMem {P : Type u} {V : Type v}
    {S : Set (Formula P V)} (hS : ∀ θ ∈ S, θ.IsModal)
    {ψ : Formula P V} (hψ : ψ.IsModal) (hnot : ¬ IS5Entails S ψ) :
    ∃ W_ext : CanonicalIS5World P V, S ⊆ W_ext.1 ∧ ψ ∉ W_ext.1 := by
  obtain ⟨M, hSsubM, hmod, hprov, hmp, hR, hstep⟩ :=
    zorn_extend_mp_closed hS (fun θ ↦ θ ≠ ψ) fun θ h heq ↦ hnot (heq ▸ h)
  have hψnot : ψ ∉ M := fun h ↦ hR ψ h rfl
  have hMtheory : IsIS5Theory M := by
    refine ⟨fun h ↦ hmod _ h, fun h ↦ hprov _ h, fun h₁ h₂ ↦ hmp _ _ h₁ h₂, ?_, ?_⟩
    · intro hbot
      exact hψnot (hmp _ _ (hprov _ (IS5Provable.bot_elim hψ)) hbot)
    · intro α β hor
      by_contra hneither
      have hmα : α.IsModal := (hmod _ hor).1
      have hmβ : β.IsModal := (hmod _ hor).2
      obtain ⟨θ₁, himp₁, hθ₁not⟩ := hstep α hmα fun h ↦ hneither (Or.inl h)
      obtain ⟨θ₂, himp₂, hθ₂not⟩ := hstep β hmβ fun h ↦ hneither (Or.inr h)
      push Not at hθ₁not hθ₂not
      subst hθ₁not hθ₂not
      exact hψnot (hmp _ _ (hmp _ _ (hmp _ _ (hprov _ (IS5Provable.or_elim hmα hmβ hψ)) himp₁)
        himp₂) hor)
  exact ⟨⟨M, hMtheory⟩, hSsubM, hψnot⟩

private lemma box_mem_entails_union_dia {P : Type u} {V : Type v}
    {Γ Ξ : CanonicalIS5World P V}
    (hsub : ∀ φ : Formula P V, φ.box ∈ Γ.1 → φ ∈ Ξ.1)
    {θ : Formula P V} (h : IS5Entails (Γ.1 ∪ Formula.dia '' Ξ.1) θ.box) :
    θ ∈ Ξ.1 := by
  obtain ⟨lΓ, ls, hlΓ, hls, hp⟩ := IS5Entails.compact_union_dia h
  have hθ : θ.IsModal := h.isModal
  have hba_m : (IS5Entails.bigAnd lΓ).IsModal :=
    IS5Entails.bigAnd_isModal (fun a ha ↦ (hlΓ a ha).2)
  have hls_dia : ∀ d ∈ ls.map Formula.dia, d.IsModal := by
    intro d hd; simp only [List.mem_map] at hd
    rcases hd with ⟨b, hb, rfl⟩; exact (hls b hb).2
  have hp1 : IS5Provable ((ls.map Formula.dia).foldr Formula.imp
      ((IS5Entails.bigAnd lΓ).imp θ.box)) :=
    IS5Entails.foldr_imp_map_conseq hls_dia
      (IS5Entails.bigAnd_imp_foldr_ax lΓ (fun a ha ↦ (hlΓ a ha).2) (by simp [hθ])) hp
  have hp2 : IS5Provable (((ls.map Formula.dia).map Formula.box).foldr Formula.imp
      ((IS5Entails.bigAnd lΓ).imp θ.box).box) :=
    IS5Entails.box_foldr_imp hls_dia (by simp [hba_m, hθ]) hp1
  have hls_box : ∀ d ∈ (ls.map Formula.dia).map Formula.box, d.IsModal := by
    intro d hd; simp only [List.mem_map] at hd
    rcases hd with ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact (hls b hb).2
  have hp3 : IS5Provable (((ls.map Formula.dia).map Formula.box).foldr Formula.imp
      ((IS5Entails.bigAnd lΓ).dia.imp θ.box.dia)) :=
    IS5Entails.foldr_imp_map_conseq hls_box (IS5Provable.K_dia hba_m (by simp [hθ])) hp2
  have hmem_box : ∀ d ∈ (ls.map Formula.dia).map Formula.box, d ∈ Ξ.1 := by
    intro d hd; simp only [List.mem_map] at hd
    rcases hd with ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact Ξ.2.dia_box_mem (hls b hb).1
  have h_imp_mem : (IS5Entails.bigAnd lΓ).dia.imp θ.box.dia ∈ Ξ.1 :=
    Ξ.2.entails_self_mem (IS5Entails.iff_exists_list.2 ⟨_, hmem_box, hp3⟩)
  have hba_Γ : IS5Entails.bigAnd lΓ ∈ Γ.1 := Γ.2.bigAnd_mem lΓ (fun a ha ↦ (hlΓ a ha).1)
  have hba_dia_Ξ : (IS5Entails.bigAnd lΓ).dia ∈ Ξ.1 := hsub _ (Γ.2.dia_box_mem hba_Γ)
  exact Ξ.2.of_dia_box_mem (Ξ.2.mp_mem h_imp_mem hba_dia_Ξ)

/-- Core canonical step: whenever `Γ^□ ⊆ Ξ`, `Γ` extends to a canonical world `Δ` with
`(Δ, Ξ) ∈ canonicalIS5Rel`. -/
theorem exists_canonical_world_le_and_rel {P : Type u} {V : Type v}
    {Γ Ξ : CanonicalIS5World P V}
    (hsub : ∀ φ : Formula P V, φ.box ∈ Γ.1 → φ ∈ Ξ.1) :
    ∃ Δ : CanonicalIS5World P V, canonicalIS5Le Γ Δ ∧ (Δ, Ξ) ∈ canonicalIS5Rel P V := by
  let S : Set (Formula P V) := Γ.1 ∪ Formula.dia '' Ξ.1
  have hS : ∀ θ ∈ S, θ.IsModal := by
    rintro θ (hθ | ⟨b, hb, rfl⟩)
    · exact Γ.2.isModal hθ
    · simpa using Ξ.2.isModal hb
  obtain ⟨M, hSsubM, hmod, hprov, hmp, hR, hstep⟩ :=
    zorn_extend_mp_closed hS (fun x ↦ ∀ θ : Formula P V, x = θ.box → θ ∈ Ξ.1)
      (by rintro _ h θ rfl; exact box_mem_entails_union_dia hsub h)
  have hMtheory : IsIS5Theory M := by
    refine ⟨fun h ↦ hmod _ h, fun h ↦ hprov _ h, fun h₁ h₂ ↦ hmp _ _ h₁ h₂, ?_, ?_⟩
    · intro hbot
      have hboxbot : Formula.bot.box ∈ M :=
        hmp _ _ (hprov _ (IS5Provable.bot_elim (by simp))) hbot
      exact Ξ.2.bot_notMem (hR _ hboxbot _ rfl)
    · intro α β hor
      by_contra hneither
      have hmα : α.IsModal := (hmod _ hor).1
      have hmβ : β.IsModal := (hmod _ hor).2
      obtain ⟨x₁, himp₁, hx₁⟩ := hstep α hmα fun h ↦ hneither (Or.inl h)
      obtain ⟨x₂, himp₂, hx₂⟩ := hstep β hmβ fun h ↦ hneither (Or.inr h)
      push Not at hx₁ hx₂
      obtain ⟨θ₁, rfl, hθ₁not⟩ := hx₁
      obtain ⟨θ₂, rfl, hθ₂not⟩ := hx₂
      have hmθ₁ : θ₁.IsModal := (hmod _ himp₁).2
      have hmθ₂ : θ₂.IsModal := (hmod _ himp₂).2
      have hi₁ : α.imp (θ₁.box.or θ₂.box) ∈ M :=
        hmp _ _ (hprov _ (IS5Entails.imp_comp_right_provable hmα
          (IS5Provable.or_intro₁ (by simp [hmθ₁]) (by simp [hmθ₂])))) himp₁
      have hi₂ : β.imp (θ₁.box.or θ₂.box) ∈ M :=
        hmp _ _ (hprov _ (IS5Entails.imp_comp_right_provable hmβ
          (IS5Provable.or_intro₂ (by simp [hmθ₁]) (by simp [hmθ₂])))) himp₂
      have hdisj_box : θ₁.box.or θ₂.box ∈ M :=
        hmp _ _ (hmp _ _ (hmp _ _ (hprov _ (IS5Provable.or_elim hmα hmβ
          (by simp [hmθ₁, hmθ₂]))) hi₁) hi₂) hor
      have hbox_or : (θ₁.or θ₂).box ∈ M :=
        hmp _ _ (hprov _ (IS5Entails.box_or_distrib hmθ₁ hmθ₂)) hdisj_box
      rcases Ξ.2.or_mem (hR _ hbox_or _ rfl) with h1 | h2
      · exact hθ₁not h1
      · exact hθ₂not h2
  refine ⟨⟨M, hMtheory⟩, fun φ hφ ↦ hSsubM (Or.inl hφ),
    fun φ hφ ↦ hR _ hφ _ rfl, fun φ hφ ↦ hSsubM (Or.inr ⟨φ, hφ, rfl⟩)⟩

/-- The canonical modal relation `canonicalIS5Rel` is an equivalence relation. -/
theorem canonicalIS5Rel_isEquivRel (P : Type u) (V : Type v) :
    Equivalence (fun Γ Δ : CanonicalIS5World P V ↦ (Γ, Δ) ∈ canonicalIS5Rel P V) where
  refl Γ :=
    ⟨fun φ hφ ↦ Γ.2.mp_mem (Γ.2.provable_mem (IS5Provable.T_box (Γ.2.isModal (φ := φ.box) hφ))) hφ,
     fun φ hφ ↦ Γ.2.mp_mem (Γ.2.provable_mem (IS5Provable.T_dia (Γ.2.isModal hφ))) hφ⟩
  symm {Γ Δ} h := by
    refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
    · have hdia : φ.box.dia ∈ Γ.1 := h.2 φ.box hφ
      exact Γ.2.of_dia_box_mem hdia
    · have hboxdia : φ.dia.box ∈ Γ.1 := Γ.2.dia_box_mem hφ
      exact h.1 φ.dia hboxdia
  trans {Γ Δ Ξ} h₁ h₂ := by
    refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
    · have h4 : φ.box.box ∈ Γ.1 :=
        Γ.2.mp_mem (Γ.2.provable_mem (IS5Provable.ax4_box (Γ.2.isModal (φ := φ.box) hφ))) hφ
      exact h₂.1 φ (h₁.1 φ.box h4)
    · have hdia : φ.dia ∈ Δ.1 := h₂.2 φ hφ
      have hdd : φ.dia.dia ∈ Γ.1 := h₁.2 φ.dia hdia
      exact Γ.2.mp_mem (Γ.2.provable_mem (IS5Provable.ax4_dia (Ξ.2.isModal hφ))) hdd

/-- The canonical modal relation `canonicalIS5Rel` is backward confluent wrt `canonicalIS5Le`. -/
theorem canonicalIS5Rel_isBackwardConfluent (P : Type u) (V : Type v) :
    ∀ ⦃Γ Δ Ξ : CanonicalIS5World P V⦄,
      (Γ, Δ) ∈ canonicalIS5Rel P V → canonicalIS5Le Δ Ξ →
      ∃ Φ : CanonicalIS5World P V, canonicalIS5Le Γ Φ ∧ (Φ, Ξ) ∈ canonicalIS5Rel P V :=
  fun _ _ _ hrel hle ↦ exists_canonical_world_le_and_rel fun _ hbox ↦ hle (hrel.1 _ hbox)

/-- The canonical `IS5Model` over proposition symbols `P` and variables `V`. -/
def canonicalIS5Model (P : Type u) (V : Type v) : IS5Model.{u, max u v} P :=
  IS5Model.ofBackwardConfluent
    { W := CanonicalIS5World P V
      fallible := ∅
      le := canonicalIS5Le
      le_refl := fun _ ↦ Set.Subset.rfl
      le_trans := fun h₁ h₂ ↦ Set.Subset.trans h₁ h₂
      rel := canonicalIS5Rel P V
      val := canonicalIS5Val
      val_mono := fun _ _ _ hle hw ↦ hle hw
      fallible_subset_val := fun _ ↦ Set.empty_subset _
      fallible_closed_le := fun _ _ _ h ↦ h.elim
      fallible_closed_rel := fun _ _ _ h ↦ h.elim }
    rfl (canonicalIS5Rel_isEquivRel P V) (canonicalIS5Rel_isBackwardConfluent P V)

/-! ### Four-World Counterexample to Setting $\Sigma := \Gamma^\Box$ Directly -/

/-- Explicit four-world `IS5Model Bool` on `Fin 4` (`w=0`, `v₁=1`, `v₂=2`, `u₁=3`) with
`0 ≤ 1`, `0 ≤ 2`, `1 ≡ 3`, `P = {0, 1, 2}`, and `Q = {3}`. -/
def counterexampleModel : IS5Model.{0, 0} Bool where
  W := Fin 4
  fallible := ∅
  le a b := a = b ∨ (a.val = 0 ∧ (b.val = 1 ∨ b.val = 2))
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro a b c (rfl | ⟨ha, hb⟩) (rfl | ⟨hb', hc⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb', hc⟩
    · exact Or.inr ⟨ha, hb⟩
    · omega
  rel := { p | p.1 = p.2 ∨ (p.1.val = 1 ∧ p.2.val = 3) ∨ (p.1.val = 3 ∧ p.2.val = 1) }
  val b := if b then { x : Fin 4 | x.val ≤ 2 } else { x : Fin 4 | x.val = 3 }
  val_mono := by
    intro b w v hle hw
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hw ⊢
    · rcases hle with rfl | ⟨_, _ | _⟩ <;> [exact hw; omega; omega]
    · rcases hle with rfl | ⟨_, h | h⟩ <;> [exact hw; omega; omega]
  fallible_subset_val _ := Set.empty_subset _
  fallible_closed_le _ _ _ h := h.elim
  fallible_closed_rel _ _ _ h := h.elim
  fallible_eq_empty := rfl
  rel_refl _ := Set.mem_ofPred_eq.mpr (Or.inl rfl)
  rel_symm := by
    intro a b h
    simp only [Set.mem_ofPred_eq] at h ⊢
    rcases h with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl heq.symm, Or.inr (Or.inr ⟨h2, h1⟩), Or.inr (Or.inl ⟨h2, h1⟩)]
  rel_trans := by
    intro a b c h₁ h₂
    simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rcases h₁ with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h₂ with rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h3, h4⟩)
    · exact Or.inr (Or.inr ⟨h3, h4⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · omega
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inl (Fin.ext (by omega))
    · omega
  isForwardConfluent := by
    intro w v w' hwv hww'
    simp only [Set.mem_ofPred_eq] at hwv ⊢
    rcases hwv with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hww' with rfl | ⟨h3, h4⟩
    · exact ⟨w, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨w', Or.inr ⟨h3, h4⟩, Or.inl rfl⟩
    · exact ⟨v, Or.inl rfl, Or.inr (Or.inl ⟨h1, h2⟩)⟩
    · omega
    · exact ⟨v, Or.inl rfl, Or.inr (Or.inr ⟨h1, h2⟩)⟩
    · omega
  isBackwardConfluent := by
    intro w v v' hwv hvv'
    simp only [Set.mem_ofPred_eq] at hwv ⊢
    rcases hwv with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hvv' with rfl | ⟨h3, h4⟩
    · exact ⟨w, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨v', Or.inr ⟨h3, h4⟩, Or.inl rfl⟩
    · exact ⟨w, Or.inl rfl, Or.inr (Or.inl ⟨h1, h2⟩)⟩
    · omega
    · exact ⟨w, Or.inl rfl, Or.inr (Or.inr ⟨h1, h2⟩)⟩
    · omega

/-- The prime consistent $\mathsf{IS5}$-theory of modal formulas true at world `0` of
`counterexampleModel`. -/
def counterexampleTheory (V : Type v) [DecidableEq V] : Set (Formula Bool V) :=
  { θ | θ.IsModal ∧
    ((0 : Fin 4) : counterexampleModel.W) ∈ θ.truthSet counterexampleModel.toCKModel (fun _ ↦ ∅) }

/-- `counterexampleTheory V` is a genuine `IsIS5Theory`. -/
theorem counterexampleTheory_isIS5Theory (V : Type v) [DecidableEq V] :
    IsIS5Theory (counterexampleTheory V) where
  isModal h := h.1
  provable_mem hp :=
    ⟨hp.isModal, by
      rw [hp.sound counterexampleModel (fun _ ↦ ∅)
        fun _ ↦ counterexampleModel.toCKModel.isPersistent_empty]
      trivial⟩
  mp_mem h₁ h₂ := ⟨h₁.1.2, h₁.2 ((0 : Fin 4) : counterexampleModel.W) (Or.inl rfl) h₂.2⟩
  bot_notMem := fun ⟨_, h⟩ ↦ h
  or_mem {φ ψ} h := by
    rcases h.2 with h1 | h2
    · exact Or.inl ⟨h.1.1, h1⟩
    · exact Or.inr ⟨h.1.2, h2⟩

/-- World `0` of `counterexampleModel` forces $\Box(P \lor Q)$ while falsifying $\Box P$ and
$\Box Q$. -/
theorem counterexample_box_or_mem (V : Type v) [DecidableEq V] :
    Formula.box (Formula.or (.prop true) (.prop false)) ∈ counterexampleTheory V ∧
    Formula.box (.prop true) ∉ counterexampleTheory V ∧
    Formula.box (.prop false) ∉ counterexampleTheory V := by
  refine ⟨⟨by simp, fun v u _ _ ↦ ?_⟩, ?_, ?_⟩
  · have hu : (u : Fin 4).val < 4 := u.isLt
    change (u : Fin 4).val ≤ 2 ∨ (u : Fin 4).val = 3
    omega
  · intro ⟨_, h⟩
    have h3 := h ((1 : Fin 4) : counterexampleModel.W) ((3 : Fin 4) : counterexampleModel.W)
      (Or.inr ⟨rfl, Or.inl rfl⟩) (Set.mem_ofPred_eq.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    change (3 : Fin 4).val ≤ 2 at h3
    omega
  · intro ⟨_, h⟩
    have h0 := h ((0 : Fin 4) : counterexampleModel.W) ((0 : Fin 4) : counterexampleModel.W)
      (Or.inl rfl) (Set.mem_ofPred_eq.mpr (Or.inl rfl))
    change (0 : Fin 4).val = 3 at h0
    omega

/-- The box-projection `(counterexampleTheory V)^□` fails the disjunction property. -/
theorem counterexample_boxSet_not_prime (V : Type v) [DecidableEq V] :
    ∃ φ ψ : Formula Bool V,
      Formula.box (φ.or ψ) ∈ counterexampleTheory V ∧
      Formula.box φ ∉ counterexampleTheory V ∧
      Formula.box ψ ∉ counterexampleTheory V :=
  ⟨.prop true, .prop false, counterexample_box_or_mem V⟩

/-- No `IS5`-theory `T` satisfying `Γ^□ ⊆ T` and `T ⊆ Γ^◇` for `Γ = counterexampleTheory V` can
omit `P = .prop true`, demonstrating why advancing from `Γ` to `Δ ⊇ Γ` is unavoidable. -/
theorem counterexample_no_rel_theory_omits_true (V : Type v) [DecidableEq V]
    (T : Set (Formula Bool V)) (hT : IsIS5Theory T)
    (hbox : ∀ θ : Formula Bool V, θ.box ∈ counterexampleTheory V → θ ∈ T)
    (hdia : ∀ θ : Formula Bool V, θ ∈ T → θ.dia ∈ counterexampleTheory V) :
    Formula.prop true ∈ T := by
  have hor : Formula.or (.prop true) (.prop false) ∈ T :=
    hbox _ (counterexample_box_or_mem V).1
  rcases hT.or_mem hor with hp | hq
  · exact hp
  · exfalso
    have hdiaq := hdia _ hq
    obtain ⟨u, hrel, hu⟩ := hdiaq.2 ((2 : Fin 4) : counterexampleModel.W)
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

/-! ### Repaired Truth Lemma and Completeness of $\mathsf{IS5}$ -/

/-- Repaired canonical $\Box$-witness: if $\Box\psi \notin \Gamma$, there exist canonical worlds
$\Delta \succeq_c \Gamma$ and $\Xi \equiv_c \Delta$ with $\psi \notin \Xi$. -/
theorem truthLemma_box_witness {P : Type u} {V : Type v}
    (Γ : CanonicalIS5World P V) {ψ : Formula P V} (hψ : ψ.IsModal) (hnot : ψ.box ∉ Γ.1) :
    ∃ Δ Ξ : CanonicalIS5World P V,
      canonicalIS5Le Γ Δ ∧ (Δ, Ξ) ∈ canonicalIS5Rel P V ∧ ψ ∉ Ξ.1 := by
  let S : Set (Formula P V) := { θ | θ.box ∈ Γ.1 }
  have hS : ∀ θ ∈ S, θ.IsModal := fun θ hθ ↦ Γ.2.isModal (φ := θ.box) hθ
  have hnotS : ¬ IS5Entails S ψ := by
    intro h
    obtain ⟨l, hl, hp⟩ := IS5Entails.iff_exists_list.1 h
    have hml : ∀ a ∈ l, a.IsModal := fun a ha ↦ hS a (hl a ha)
    have hbox : IS5Provable ((l.map Formula.box).foldr Formula.imp ψ.box) :=
      IS5Entails.box_foldr_imp hml hψ hp
    have hmems : ∀ b ∈ l.map Formula.box, b ∈ Γ.1 := by
      intro b hb; simp only [List.mem_map] at hb; rcases hb with ⟨a, ha, rfl⟩; exact hl a ha
    exact hnot (Γ.2.entails_self_mem (IS5Entails.iff_exists_list.2 ⟨_, hmems, hbox⟩))
  obtain ⟨Ξ, hSΞ, hψΞ⟩ := exists_isIS5Theory_extension_notMem hS hψ hnotS
  obtain ⟨Δ, hle, hrel⟩ := exists_canonical_world_le_and_rel (Γ := Γ) (Ξ := Ξ) hSΞ
  exact ⟨Δ, Ξ, hle, hrel, hψΞ⟩

private lemma dia_mem_of_entails_box_insert {P : Type u} {V : Type v}
    (Δ : CanonicalIS5World P V) {ψ θ : Formula P V} (hψd : ψ.dia ∈ Δ.1)
    (h : IS5Entails (insert ψ { ξ | ξ.box ∈ Δ.1 }) θ) : θ.dia ∈ Δ.1 := by
  have hψ : ψ.IsModal := Δ.2.isModal (φ := ψ.dia) hψd
  have hd : IS5Entails { ξ : Formula P V | ξ.box ∈ Δ.1 } (ψ.imp θ) := IS5Entails.deduct h hψ
  obtain ⟨l, hl, hp⟩ := IS5Entails.iff_exists_list.1 hd
  have hml : ∀ a ∈ l, a.IsModal := fun a ha ↦ Δ.2.isModal (φ := a.box) (hl a ha)
  have hθ : θ.IsModal := h.isModal
  have hp1 : IS5Provable ((l.map Formula.box).foldr Formula.imp (ψ.imp θ).box) :=
    IS5Entails.box_foldr_imp hml (by simp [hψ, hθ]) hp
  have hm_box : ∀ b ∈ l.map Formula.box, b.IsModal := by
    intro b hb; simp only [List.mem_map] at hb; rcases hb with ⟨a, ha, rfl⟩; exact hml a ha
  have hp2 : IS5Provable ((l.map Formula.box).foldr Formula.imp (ψ.dia.imp θ.dia)) :=
    IS5Entails.foldr_imp_map_conseq hm_box (IS5Provable.K_dia hψ hθ) hp1
  have hmems : ∀ b ∈ l.map Formula.box, b ∈ Δ.1 := by
    intro b hb; simp only [List.mem_map] at hb; rcases hb with ⟨a, ha, rfl⟩; exact hl a ha
  have himp : ψ.dia.imp θ.dia ∈ Δ.1 :=
    Δ.2.entails_self_mem (IS5Entails.iff_exists_list.2 ⟨_, hmems, hp2⟩)
  exact Δ.2.mp_mem himp hψd

/-- Repaired canonical $\Diamond$-witness: if $\Diamond\psi \in \Delta$, there exists a canonical
world $\Xi \equiv_c \Delta$ with $\psi \in \Xi$. -/
theorem truthLemma_dia_witness {P : Type u} {V : Type v}
    (Δ : CanonicalIS5World P V) {ψ : Formula P V} (hψd : ψ.dia ∈ Δ.1) :
    ∃ Ξ : CanonicalIS5World P V, (Δ, Ξ) ∈ canonicalIS5Rel P V ∧ ψ ∈ Ξ.1 := by
  let S : Set (Formula P V) := insert ψ { ξ | ξ.box ∈ Δ.1 }
  have hS : ∀ θ ∈ S, θ.IsModal := by
    rintro θ (rfl | hθ)
    · exact Δ.2.isModal (φ := θ.dia) hψd
    · exact Δ.2.isModal (φ := θ.box) hθ
  obtain ⟨M, hSsubM, hmod, hprov, hmp, hR, hstep⟩ :=
    zorn_extend_mp_closed hS (fun θ ↦ θ.dia ∈ Δ.1)
      fun _ h ↦ dia_mem_of_entails_box_insert Δ hψd h
  have hMtheory : IsIS5Theory M := by
    refine ⟨fun h ↦ hmod _ h, fun h ↦ hprov _ h, fun h₁ h₂ ↦ hmp _ _ h₁ h₂, ?_, ?_⟩
    · intro hbot
      have hdb : Formula.bot.dia ∈ Δ.1 := hR _ hbot
      exact Δ.2.bot_notMem (Δ.2.mp_mem (Δ.2.mp_mem (Δ.2.provable_mem
        (IS5Provable.neg_elim (by simp))) (Δ.2.provable_mem IS5Provable.N)) hdb)
    · intro α β hor
      by_contra hneither
      have hmα : α.IsModal := (hmod _ hor).1
      have hmβ : β.IsModal := (hmod _ hor).2
      obtain ⟨θ₁, himp₁, hθ₁not⟩ := hstep α hmα fun h ↦ hneither (Or.inl h)
      obtain ⟨θ₂, himp₂, hθ₂not⟩ := hstep β hmβ fun h ↦ hneither (Or.inr h)
      have hmθ₁ : θ₁.IsModal := (hmod _ himp₁).2
      have hmθ₂ : θ₂.IsModal := (hmod _ himp₂).2
      have hi₁ : α.imp (θ₁.or θ₂) ∈ M :=
        hmp _ _ (hprov _ (IS5Entails.imp_comp_right_provable hmα
          (IS5Provable.or_intro₁ hmθ₁ hmθ₂))) himp₁
      have hi₂ : β.imp (θ₁.or θ₂) ∈ M :=
        hmp _ _ (hprov _ (IS5Entails.imp_comp_right_provable hmβ
          (IS5Provable.or_intro₂ hmθ₁ hmθ₂))) himp₂
      have hθ_or : θ₁.or θ₂ ∈ M := hmp _ _
        (hmp _ _ (hmp _ _ (hprov _ (IS5Provable.or_elim hmα hmβ
          (by simp [hmθ₁, hmθ₂]))) hi₁) hi₂) hor
      have hdp : θ₁.dia.or θ₂.dia ∈ Δ.1 :=
        Δ.2.mp_mem (Δ.2.provable_mem (IS5Provable.DP hmθ₁ hmθ₂)) (hR _ hθ_or)
      rcases Δ.2.or_mem hdp with h1 | h2
      · exact hθ₁not h1
      · exact hθ₂not h2
  exact ⟨⟨M, hMtheory⟩, ⟨fun φ hφ ↦ hSsubM (Set.mem_insert_of_mem _ hφ), fun φ hφ ↦ hR φ hφ⟩,
    hSsubM (Set.mem_insert ψ _)⟩

/-- Truth Lemma for all modal formulas in the canonical $\mathsf{IS5}$-model. -/
theorem canonicalIS5Model_truthSet_iff {P : Type u} {V : Type v} [DecidableEq V]
    {φ : Formula P V} (hφ : φ.IsModal) (Γ : CanonicalIS5World P V) :
    Γ ∈ φ.truthSet (canonicalIS5Model P V).toCKModel (fun x ↦ { Δ | Formula.var x ∈ Δ.1 }) ↔
      φ ∈ Γ.1 := by
  let env : V → Set (CanonicalIS5World P V) := fun x ↦ { Δ | Formula.var x ∈ Δ.1 }
  induction φ generalizing Γ with
  | prop p => rfl
  | var x => rfl
  | bot =>
      exact ⟨fun h ↦ False.elim h, fun h ↦ Γ.2.bot_notMem h⟩
  | top =>
      exact ⟨fun _ ↦ Γ.2.provable_mem IS5Provable.top_intro, fun _ ↦ trivial⟩
  | neg ψ ih =>
      have hψ : ψ.IsModal := hφ
      constructor
      · intro h
        by_contra hnot
        have hnot_imp : ψ.imp Formula.bot ∉ Γ.1 := fun himp ↦
          hnot (Γ.2.mp_mem (Γ.2.provable_mem (IS5Provable.neg_intro hψ)) himp)
        have hnot_ent : ¬ IS5Entails (insert ψ Γ.1) Formula.bot := fun hent ↦
          hnot_imp (Γ.2.entails_self_mem (IS5Entails.deduct hent hψ))
        obtain ⟨Δ, hle, _⟩ := exists_isIS5Theory_extension_notMem (S := insert ψ Γ.1)
          (fun θ hθ ↦ by rcases hθ with rfl | hΓ; exacts [hψ, Γ.2.isModal hΓ])
          (by simp : Formula.bot.IsModal) hnot_ent
        have hψΔ : Δ ∈ ψ.truthSet (canonicalIS5Model P V).toCKModel env :=
          (ih hψ Δ).2 (hle (Set.mem_insert _ _))
        exact h Δ (fun θ hθ ↦ hle (Set.mem_insert_of_mem _ hθ)) hψΔ
      · intro hneg Δ hle hψΔ
        have hψΓ := (ih hψ Δ).1 hψΔ
        have hbot : Formula.bot ∈ Δ.1 :=
          Δ.2.mp_mem (Δ.2.mp_mem (Δ.2.provable_mem (IS5Provable.neg_elim hψ)) (hle hneg)) hψΓ
        exact Δ.2.bot_notMem hbot
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      constructor
      · rintro ⟨h1, h2⟩
        have h₁ := (ih₁ hφ.1 Γ).1 h1
        have h₂ := (ih₂ hφ.2 Γ).1 h2
        exact Γ.2.mp_mem (Γ.2.mp_mem (Γ.2.provable_mem (IS5Provable.and_intro hφ.1 hφ.2)) h₁) h₂
      · intro h
        exact ⟨(ih₁ hφ.1 Γ).2 (Γ.2.mp_mem (Γ.2.provable_mem (IS5Provable.and_elim₁ hφ.1 hφ.2)) h),
          (ih₂ hφ.2 Γ).2 (Γ.2.mp_mem (Γ.2.provable_mem (IS5Provable.and_elim₂ hφ.1 hφ.2)) h)⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
      constructor
      · rintro (h1 | h2)
        · exact Γ.2.mp_mem (Γ.2.provable_mem (IS5Provable.or_intro₁ hφ.1 hφ.2))
            ((ih₁ hφ.1 Γ).1 h1)
        · exact Γ.2.mp_mem (Γ.2.provable_mem (IS5Provable.or_intro₂ hφ.1 hφ.2))
            ((ih₂ hφ.2 Γ).1 h2)
      · intro h
        rcases Γ.2.or_mem h with h1 | h2
        · exact Or.inl ((ih₁ hφ.1 Γ).2 h1)
        · exact Or.inr ((ih₂ hφ.2 Γ).2 h2)
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
      constructor
      · intro h
        by_contra hnot
        have hnot_ent : ¬ IS5Entails (insert ψ₁ Γ.1) ψ₂ := fun hent ↦
          hnot (Γ.2.entails_self_mem (IS5Entails.deduct hent hφ.1))
        obtain ⟨Δ, hle, hψ₂not⟩ := exists_isIS5Theory_extension_notMem (S := insert ψ₁ Γ.1)
          (fun θ hθ ↦ by rcases hθ with rfl | hΓ; exacts [hφ.1, Γ.2.isModal hΓ])
          hφ.2 hnot_ent
        have h1 : Δ ∈ ψ₁.truthSet (canonicalIS5Model P V).toCKModel env :=
          (ih₁ hφ.1 Δ).2 (hle (Set.mem_insert _ _))
        exact hψ₂not ((ih₂ hφ.2 Δ).1 (h Δ (fun θ hθ ↦ hle (Set.mem_insert_of_mem _ hθ)) h1))
      · intro himp Δ hle hψ₁
        have h1 := (ih₁ hφ.1 Δ).1 hψ₁
        exact (ih₂ hφ.2 Δ).2 (Δ.2.mp_mem (hle himp) h1)
  | box ψ ih =>
      have hψ : ψ.IsModal := hφ
      constructor
      · intro h
        by_contra hnot
        obtain ⟨Δ, Ξ, hle, hrel, hψnot⟩ := truthLemma_box_witness Γ hψ hnot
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
        obtain ⟨Ξ, hrel, hψΞ⟩ := truthLemma_dia_witness Δ (hle hdia)
        exact ⟨Ξ, hrel, (ih hψ Ξ).2 hψΞ⟩
  | mu _ _ | nu _ _ => cases hφ

/-- Soundness and completeness for $\mathsf{IS5}$ with respect to `IS5Model`s over modal
formulas and persistent valuations. -/
theorem is5_completeness {P : Type u} {V : Type v} [DecidableEq V]
    {φ : Formula P V} (hm : φ.IsModal) :
    IS5Provable φ ↔
      ∀ (M : IS5Model.{u, max u v} P) (env : V → Set M.W),
        (∀ y : V, M.toCKModel.IsPersistent (env y)) → φ.truthSet M.toCKModel env = Set.univ := by
  constructor
  · intro hp M env henv
    exact hp.sound M env henv
  · intro hvalid
    by_contra hnot
    have hnot_ent : ¬ IS5Entails (∅ : Set (Formula P V)) φ := fun h ↦
      hnot (IS5Entails.provable_of_empty h)
    obtain ⟨Γ, _, hφnot⟩ :=
      exists_isIS5Theory_extension_notMem (S := ∅) (fun _ h ↦ False.elim h) hm hnot_ent
    let env : V → Set (canonicalIS5Model P V).W := fun x ↦ { Δ | Formula.var x ∈ Δ.1 }
    have henv : ∀ y : V, (canonicalIS5Model P V).toCKModel.IsPersistent (env y) :=
      fun _ _ _ hle h ↦ hle h
    have hmem : Γ ∈ φ.truthSet (canonicalIS5Model P V).toCKModel env := by
      rw [hvalid (canonicalIS5Model P V) env henv]
      trivial
    exact hφnot ((canonicalIS5Model_truthSet_iff hm Γ).1 hmem)

/-- Completeness for closed modal formulas in $\mathsf{IS5}$ without persistence assumptions on
valuations. -/
theorem is5_completeness_closed {P : Type u} {V : Type v} [DecidableEq V]
    {φ : Formula P V} (hm : φ.IsModal) (hc : φ.IsClosed) :
    IS5Provable φ ↔
      ∀ (M : IS5Model.{u, max u v} P) (env : V → Set M.W),
        φ.truthSet M.toCKModel env = Set.univ := by
  constructor
  · intro hp M env
    exact hp.sound_closed hc M env
  · intro hvalid
    exact (is5_completeness hm).2 fun M env _ ↦ hvalid M env

end Papers.arxiv_2308_16697

end
