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

public import Papers.arxiv_2308_16697.IS5Completeness
public import Papers.arxiv_2308_16697.CollapseRepaired
public import Papers.arxiv_2308_16697.CollapseDisproofs

/-!
# Hilbert Calculus $\mu\mathsf{IS5}$, Soundness, Provable Monotonicity, and Provable Collapse

Formalization under standard Lean axioms of the Hilbert calculus $\mu\mathsf{IS5}$ and Sections
5.1–5.2 of `arXiv:2308.16697v1`, together with syntactic disproofs of the unrestricted provable
collapse claims and their sharp repaired counterparts on `Formula.IsCollapsible` (see
`MuIS5Canonical` for Section 5.3's canonical $\mu\mathsf{IS5}$-model $M_c$, Truth Lemma, and
completeness theorem).

## Main declarations

- `MuIS5Provable`, `MuIS5Provable.isWf`, `IS5Provable.toMuIS5`: Hilbert calculus $\mu\mathsf{IS5}$
  over well-formed formulas (`Formula.IsWf`), intuitionistic and modal derived rules.
- `MuIS5Provable.sound`, `MuIS5Provable.sound_closed`: soundness over every `IS5Model`.
- `provable_monotonicity`, `provable_monotonicity_pos`, `provable_monotonicity_neg`: syntactic
  monotonicity and antitonicity for modal templates in $\mu\mathsf{IS5}$.
- `disproof_muIS5TwoStep_literal_top_bot_swap`, `disproof_muIS5TwoStep_mu_varPosNonNegCtx`,
  `disproof_muIS5TwoStep_nu_imp`, `disproof_muIS5TwoStep_posModal`,
  `disproof_muIS5Collapse_phiNegImp`, `disproof_muIS5Collapse_phiPosMu`: syntactic disproofs of
  unrestricted two-step and modal collapse in $\mu\mathsf{IS5}$.
- `muIS5_nu_twoStep_collapse`, `muIS5_mu_twoStep_collapse`, `Formula.AllFixDisjoint`,
  `MuIS5Provable.collapsible_biimp_of_uniqueBinders`,
  `MuIS5Provable.collapsible_biimp_of_isClosed`: sharp repaired two-step and recursive provable
  collapse on `Formula.IsCollapsible`.

## Source correspondence

- `mu-game-semantics.tex` (`\label{sec::preliminaries}`,
  L377–392, and `\label{sec::mu-is5}`, L906–996):
  - Fixed-point calculus $\mu\mathsf{IS5}$ (L377–392): `MuIS5Provable`.
  - Lemma 14 (`\label{lem::soundness}`, L908–927): `MuIS5Provable.sound`,
    `MuIS5Provable.sound_closed`.
  - Lemma 15 (`\label{lem::provable_monotonicity}`, L933–970): `provable_monotonicity_pos`,
    `provable_monotonicity_neg`.
  - Repaired Lemma 16 (`\label{lem::provable_collapse}`, L974–989): `muIS5_nu_twoStep_collapse`,
    `muIS5_mu_twoStep_collapse`.
  - Repaired Theorem 17 (`\label{thm::the_provable-collapse_for_CS5}`, L992–996):
    `MuIS5Provable.collapsible_biimp_of_uniqueBinders`,
    `MuIS5Provable.collapsible_biimp_of_isClosed`.

## Formalization Notes

- In Lemma 15 (`\label{lem::provable_monotonicity}`, L968), the implication case prints
  `(\neg \psi(A) \to \neg \psi(B))` instead of `(\psi(A) \to \theta(A)) \to (\psi(B) \to
  \theta(B))`.
- Lemma 16 (`\label{lem::provable_collapse}`, L974–977) omits the required single-occurrence and
  path conditions (`SingleVarOcc`, `VarPosNonNegCtx` for $\nu$, `DiaPathPos ∨ OneModPathPos` for
  $\mu$) and relies on the swapped $\top/\bot$ statement
  (`disproof_muIS5TwoStep_literal_top_bot_swap`, `disproof_muIS5TwoStep_mu_varPosNonNegCtx`,
  `disproof_muIS5TwoStep_nu_imp`, `disproof_muIS5TwoStep_posModal`).
- Theorem 17 (`\label{thm::the_provable-collapse_for_CS5}`, L992–996) fails for general closed
  formulas, including closed guarded pure-positive single-occurrence formulas
  (`disproof_muIS5Collapse_phiNegImp`, `disproof_muIS5Collapse_phiPosMu`).
-/

@[expose] public section

namespace Papers.arxiv_2308_16697

universe u v w

/-! ### Hilbert Calculus $\mu\mathsf{IS5}$ -/

/-- Hilbert derivability for well-formed constructive $\mu$-formulas in $\mu\mathsf{IS5}$. -/
inductive MuIS5Provable {P : Type u} {V : Type v} [DecidableEq V] : Formula P V → Prop
  /-- Intuitionistic axiom `K`: $\varphi \to (\psi \to \varphi)$. -/
  | K {φ ψ : Formula P V} : φ.IsWf → ψ.IsWf → MuIS5Provable (φ.imp (ψ.imp φ))
  /-- Intuitionistic axiom `S`:
  $(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$. -/
  | S {φ ψ χ : Formula P V} : φ.IsWf → ψ.IsWf → χ.IsWf →
      MuIS5Provable ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Conjunction left elimination: $(\varphi \land \psi) \to \varphi$. -/
  | and_elim₁ {φ ψ : Formula P V} : φ.IsWf → ψ.IsWf → MuIS5Provable ((φ.and ψ).imp φ)
  /-- Conjunction right elimination: $(\varphi \land \psi) \to \psi$. -/
  | and_elim₂ {φ ψ : Formula P V} : φ.IsWf → ψ.IsWf → MuIS5Provable ((φ.and ψ).imp ψ)
  /-- Conjunction introduction: $\varphi \to (\psi \to (\varphi \land \psi))$. -/
  | and_intro {φ ψ : Formula P V} : φ.IsWf → ψ.IsWf →
      MuIS5Provable (φ.imp (ψ.imp (φ.and ψ)))
  /-- Disjunction left introduction: $\varphi \to (\varphi \lor \psi)$. -/
  | or_intro₁ {φ ψ : Formula P V} : φ.IsWf → ψ.IsWf → MuIS5Provable (φ.imp (φ.or ψ))
  /-- Disjunction right introduction: $\psi \to (\varphi \lor \psi)$. -/
  | or_intro₂ {φ ψ : Formula P V} : φ.IsWf → ψ.IsWf → MuIS5Provable (ψ.imp (φ.or ψ))
  /-- Disjunction elimination:
  $(\varphi \to \chi) \to ((\psi \to \chi) \to ((\varphi \lor \psi) \to \chi))$. -/
  | or_elim {φ ψ χ : Formula P V} : φ.IsWf → ψ.IsWf → χ.IsWf →
      MuIS5Provable ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Ex falso quodlibet: $\bot \to \varphi$. -/
  | bot_elim {φ : Formula P V} : φ.IsWf → MuIS5Provable (Formula.bot.imp φ)
  /-- Verum introduction: $\top$. -/
  | top_intro : MuIS5Provable Formula.top
  /-- Negation introduction: $(\varphi \to \bot) \to \neg \varphi$. -/
  | neg_intro {φ : Formula P V} : φ.IsWf → MuIS5Provable ((φ.imp .bot).imp φ.neg)
  /-- Negation elimination: $\neg \varphi \to (\varphi \to \bot)$. -/
  | neg_elim {φ : Formula P V} : φ.IsWf → MuIS5Provable (φ.neg.imp (φ.imp .bot))
  /-- Box normality axiom $K_\Box$: $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$. -/
  | K_box {φ ψ : Formula P V} : φ.IsWf → ψ.IsWf →
      MuIS5Provable ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  /-- Diamond normality axiom $K_\Diamond$:
  $\Box(\varphi \to \psi) \to (\Diamond\varphi \to \Diamond\psi)$. -/
  | K_dia {φ ψ : Formula P V} : φ.IsWf → ψ.IsWf →
      MuIS5Provable ((φ.imp ψ).box.imp (φ.dia.imp ψ.dia))
  /-- Fischer Servi axiom $FS$: $(\Diamond\varphi \to \Box\psi) \to \Box(\varphi \to \psi)$. -/
  | FS {φ ψ : Formula P V} : φ.IsWf → ψ.IsWf →
      MuIS5Provable ((φ.dia.imp ψ.box).imp (φ.imp ψ).box)
  /-- Disjunction property modal axiom $DP$:
  $\Diamond(\varphi \lor \psi) \to (\Diamond\varphi \lor \Diamond\psi)$. -/
  | DP {φ ψ : Formula P V} : φ.IsWf → ψ.IsWf →
      MuIS5Provable ((φ.or ψ).dia.imp (φ.dia.or ψ.dia))
  /-- Null-possibility axiom $N$: $\neg \Diamond \bot$. -/
  | N : MuIS5Provable (Formula.bot.dia.neg)
  /-- Truth axiom $T_\Box$: $\Box\varphi \to \varphi$. -/
  | T_box {φ : Formula P V} : φ.IsWf → MuIS5Provable (φ.box.imp φ)
  /-- Dual truth axiom $T_\Diamond$: $\varphi \to \Diamond\varphi$. -/
  | T_dia {φ : Formula P V} : φ.IsWf → MuIS5Provable (φ.imp φ.dia)
  /-- Positive introspection axiom $4_\Box$: $\Box\varphi \to \Box\Box\varphi$. -/
  | ax4_box {φ : Formula P V} : φ.IsWf → MuIS5Provable (φ.box.imp φ.box.box)
  /-- Positive introspection axiom $4_\Diamond$: $\Diamond\Diamond\varphi \to \Diamond\varphi$. -/
  | ax4_dia {φ : Formula P V} : φ.IsWf → MuIS5Provable (φ.dia.dia.imp φ.dia)
  /-- Negative introspection axiom $5_\Diamond$: $\Diamond\varphi \to \Box\Diamond\varphi$. -/
  | ax5_dia {φ : Formula P V} : φ.IsWf → MuIS5Provable (φ.dia.imp φ.dia.box)
  /-- Negative introspection axiom $5_\Box$: $\Diamond\Box\varphi \to \Box\varphi$. -/
  | ax5_box {φ : Formula P V} : φ.IsWf → MuIS5Provable (φ.box.dia.imp φ.box)
  /-- Greatest fixed-point unfolding axiom $\nu FP$:
  $\nu X.\varphi \to \varphi(\nu X.\varphi)$. -/
  | nu_fp {φ : Formula P V} {x : V} : φ.IsWf → OccursPos x φ →
      Disjoint φ.boundVars (Formula.nu x φ).freeVars →
      MuIS5Provable ((Formula.nu x φ).imp (Formula.subst x (Formula.nu x φ) φ))
  /-- Least fixed-point unfolding axiom $\mu FP$:
  $\varphi(\mu X.\varphi) \to \mu X.\varphi$. -/
  | mu_fp {φ : Formula P V} {x : V} : φ.IsWf → OccursPos x φ →
      Disjoint φ.boundVars (Formula.mu x φ).freeVars →
      MuIS5Provable ((Formula.subst x (Formula.mu x φ) φ).imp (Formula.mu x φ))
  /-- Greatest fixed-point coinduction rule $\nu\mathrm{Ind}$:
  from $\vdash \psi \to \varphi(\psi)$ deduce $\vdash \psi \to \nu X.\varphi$. -/
  | nu_ind {φ ψ : Formula P V} {x : V} : φ.IsWf → ψ.IsWf → OccursPos x φ →
      Disjoint φ.boundVars ψ.freeVars →
      MuIS5Provable (ψ.imp (Formula.subst x ψ φ)) →
      MuIS5Provable (ψ.imp (Formula.nu x φ))
  /-- Least fixed-point induction rule $\mu\mathrm{Ind}$:
  from $\vdash \varphi(\psi) \to \psi$ deduce $\vdash \mu X.\varphi \to \psi$. -/
  | mu_ind {φ ψ : Formula P V} {x : V} : φ.IsWf → ψ.IsWf → OccursPos x φ →
      Disjoint φ.boundVars ψ.freeVars →
      MuIS5Provable ((Formula.subst x ψ φ).imp ψ) →
      MuIS5Provable ((Formula.mu x φ).imp ψ)
  /-- Necessitation rule: from $\vdash \varphi$ deduce $\vdash \Box\varphi$. -/
  | nec {φ : Formula P V} : MuIS5Provable φ → MuIS5Provable φ.box
  /-- Modus ponens: from $\vdash \varphi \to \psi$ and $\vdash \varphi$ deduce $\vdash \psi$. -/
  | mp {φ ψ : Formula P V} : MuIS5Provable (φ.imp ψ) → MuIS5Provable φ → MuIS5Provable ψ

namespace MuIS5Provable

variable {P : Type u} {V : Type v} [DecidableEq V]

/-- Every `MuIS5Provable` formula is syntactically well-formed (`Formula.IsWf`). -/
lemma isWf {φ : Formula P V} (h : MuIS5Provable φ) : φ.IsWf := by
  induction h with
  | K h₁ h₂ | and_elim₁ h₁ h₂ | and_elim₂ h₁ h₂ | and_intro h₁ h₂ | or_intro₁ h₁ h₂
  | or_intro₂ h₁ h₂ | K_box h₁ h₂ | K_dia h₁ h₂ | FS h₁ h₂ | DP h₁ h₂ =>
      simp [h₁, h₂]
  | S h₁ h₂ h₃ | or_elim h₁ h₂ h₃ => simp [h₁, h₂, h₃]
  | bot_elim h₁ | neg_intro h₁ | neg_elim h₁ | T_box h₁ | T_dia h₁ | ax4_box h₁ | ax4_dia h₁
  | ax5_dia h₁ | ax5_box h₁ => simp [h₁]
  | top_intro | N => simp
  | nu_fp hφ hpos hdisj =>
      have hnu : (Formula.nu _ _).IsWf := ⟨hpos, hφ⟩
      exact ⟨hnu, Formula.IsWf.subst_of_disjoint hφ hnu hdisj⟩
  | mu_fp hφ hpos hdisj =>
      have hmu : (Formula.mu _ _).IsWf := ⟨hpos, hφ⟩
      exact ⟨Formula.IsWf.subst_of_disjoint hφ hmu hdisj, hmu⟩
  | nu_ind hφ hψ hpos _ _ => exact ⟨hψ, hpos, hφ⟩
  | mu_ind hφ hψ hpos _ _ => exact ⟨⟨hpos, hφ⟩, hψ⟩
  | nec _ ih => simp [ih]
  | mp _ _ ih₁ _ => exact ih₁.2

end MuIS5Provable

/-- Every `IS5Provable` modal formula is provable in `MuIS5Provable`. -/
theorem IS5Provable.toMuIS5 {P : Type u} {V : Type v} [DecidableEq V]
    {φ : Formula P V} (h : IS5Provable φ) : MuIS5Provable φ := by
  induction h with
  | K h₁ h₂ => exact MuIS5Provable.K h₁.isWf h₂.isWf
  | S h₁ h₂ h₃ => exact MuIS5Provable.S h₁.isWf h₂.isWf h₃.isWf
  | and_elim₁ h₁ h₂ => exact MuIS5Provable.and_elim₁ h₁.isWf h₂.isWf
  | and_elim₂ h₁ h₂ => exact MuIS5Provable.and_elim₂ h₁.isWf h₂.isWf
  | and_intro h₁ h₂ => exact MuIS5Provable.and_intro h₁.isWf h₂.isWf
  | or_intro₁ h₁ h₂ => exact MuIS5Provable.or_intro₁ h₁.isWf h₂.isWf
  | or_intro₂ h₁ h₂ => exact MuIS5Provable.or_intro₂ h₁.isWf h₂.isWf
  | or_elim h₁ h₂ h₃ => exact MuIS5Provable.or_elim h₁.isWf h₂.isWf h₃.isWf
  | bot_elim h₁ => exact MuIS5Provable.bot_elim h₁.isWf
  | top_intro => exact MuIS5Provable.top_intro
  | neg_intro h₁ => exact MuIS5Provable.neg_intro h₁.isWf
  | neg_elim h₁ => exact MuIS5Provable.neg_elim h₁.isWf
  | K_box h₁ h₂ => exact MuIS5Provable.K_box h₁.isWf h₂.isWf
  | K_dia h₁ h₂ => exact MuIS5Provable.K_dia h₁.isWf h₂.isWf
  | FS h₁ h₂ => exact MuIS5Provable.FS h₁.isWf h₂.isWf
  | DP h₁ h₂ => exact MuIS5Provable.DP h₁.isWf h₂.isWf
  | N => exact MuIS5Provable.N
  | T_box h₁ => exact MuIS5Provable.T_box h₁.isWf
  | T_dia h₁ => exact MuIS5Provable.T_dia h₁.isWf
  | ax4_box h₁ => exact MuIS5Provable.ax4_box h₁.isWf
  | ax4_dia h₁ => exact MuIS5Provable.ax4_dia h₁.isWf
  | ax5_dia h₁ => exact MuIS5Provable.ax5_dia h₁.isWf
  | ax5_box h₁ => exact MuIS5Provable.ax5_box h₁.isWf
  | nec _ ih => exact MuIS5Provable.nec ih
  | mp _ _ ih₁ ih₂ => exact MuIS5Provable.mp ih₁ ih₂

/-! ### Derived Intuitionistic and Modal Rules for $\mu\mathsf{IS5}$ -/

namespace MuIS5Provable

variable {P : Type u} {V : Type v} [DecidableEq V]

/-- Combinator identity: $\varphi \to \varphi$. -/
lemma imp_refl {φ : Formula P V} (hφ : φ.IsWf) : MuIS5Provable (φ.imp φ) := by
  have hs := S hφ (by simp [hφ] : (φ.imp φ).IsWf) hφ
  exact mp (mp hs (K hφ (by simp [hφ]))) (K hφ hφ)

/-- Weakening rule: from $\vdash \psi$ deduce $\vdash \varphi \to \psi$. -/
lemma imp_of_right {φ ψ : Formula P V} (hφ : φ.IsWf) (hψ : MuIS5Provable ψ) :
    MuIS5Provable (φ.imp ψ) :=
  mp (K hψ.isWf hφ) hψ

/-- Implication prefixing: $(\psi \to \chi) \to ((\varphi \to \psi) \to (\varphi \to \chi))$. -/
lemma imp_prefix {φ ψ χ : Formula P V}
    (hφ : φ.IsWf) (hψ : ψ.IsWf) (hχ : χ.IsWf) :
    MuIS5Provable ((ψ.imp χ).imp ((φ.imp ψ).imp (φ.imp χ))) :=
  mp (mp (S (φ := ψ.imp χ) (ψ := φ.imp (ψ.imp χ)) (χ := (φ.imp ψ).imp (φ.imp χ))
      (by simp [hψ, hχ]) (by simp [hφ, hψ, hχ]) (by simp [hφ, hψ, hχ]))
    (mp (K (φ := (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))) (ψ := ψ.imp χ)
      (by simp [hφ, hψ, hχ]) (by simp [hψ, hχ])) (S hφ hψ hχ)))
    (K (φ := ψ.imp χ) (ψ := φ) (by simp [hψ, hχ]) hφ)

/-- Implication transitivity: from $\vdash \varphi \to \psi$ and $\vdash \psi \to \chi$ deduce
$\vdash \varphi \to \chi$. -/
lemma imp_trans {φ ψ χ : Formula P V}
    (h₁ : MuIS5Provable (φ.imp ψ)) (h₂ : MuIS5Provable (ψ.imp χ)) :
    MuIS5Provable (φ.imp χ) :=
  mp (mp (imp_prefix h₁.isWf.1 h₁.isWf.2 h₂.isWf.2) h₂) h₁

/-- Box monotonicity: from $\vdash \varphi \to \psi$ deduce $\vdash \Box\varphi \to \Box\psi$.
-/
lemma box_mono {φ ψ : Formula P V} (h : MuIS5Provable (φ.imp ψ)) :
    MuIS5Provable (φ.box.imp ψ.box) :=
  mp (K_box h.isWf.1 h.isWf.2) (nec h)

/-- Diamond monotonicity: from $\vdash \varphi \to \psi$ deduce
$\vdash \Diamond\varphi \to \Diamond\psi$. -/
lemma dia_mono {φ ψ : Formula P V} (h : MuIS5Provable (φ.imp ψ)) :
    MuIS5Provable (φ.dia.imp ψ.dia) :=
  mp (K_dia h.isWf.1 h.isWf.2) (nec h)

private inductive Entails (Γ : Set (Formula P V)) : Formula P V → Prop
  | of_prov {φ : Formula P V} : MuIS5Provable φ → Entails Γ φ
  | hyp {φ : Formula P V} : φ ∈ Γ → φ.IsWf → Entails Γ φ
  | mp {φ ψ : Formula P V} : Entails Γ (φ.imp ψ) → Entails Γ φ → Entails Γ ψ

private lemma entails_isWf {Γ : Set (Formula P V)} {φ : Formula P V} (h : Entails Γ φ) :
    φ.IsWf := by
  induction h with
  | of_prov hp => exact hp.isWf
  | hyp _ hw => exact hw
  | mp _ _ ih _ => exact ih.2

private lemma entails_mono {Γ Δ : Set (Formula P V)} (hsub : Γ ⊆ Δ) {φ : Formula P V}
    (h : Entails Γ φ) : Entails Δ φ := by
  induction h with
  | of_prov hp => exact .of_prov hp
  | hyp hm hw => exact .hyp (hsub hm) hw
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

private lemma entails_deduct {Γ : Set (Formula P V)} {φ ψ : Formula P V}
    (h : Entails (insert φ Γ) ψ) (hφ : φ.IsWf) : Entails Γ (φ.imp ψ) := by
  induction h with
  | of_prov hp => exact .mp (.of_prov (K hp.isWf hφ)) (.of_prov hp)
  | hyp hm hw =>
      rcases hm with rfl | hm
      · exact .of_prov (imp_refl hφ)
      · exact .mp (.of_prov (K hw hφ)) (.hyp hm hw)
  | mp _ h₂ ih₁ ih₂ =>
      exact .mp (.mp (.of_prov (S hφ (entails_isWf h₂) (entails_isWf ih₁).2.2)) ih₁) ih₂

private lemma provable_of_entails_empty {φ : Formula P V} (h : Entails (∅ : Set (Formula P V)) φ) :
    MuIS5Provable φ := by
  induction h with
  | of_prov hp => exact hp
  | hyp hm _ => exact False.elim hm
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂

private lemma neg_anti {φ ψ : Formula P V} (h : MuIS5Provable (ψ.imp φ)) :
    MuIS5Provable (φ.neg.imp ψ.neg) := by
  have hφ : φ.IsWf := h.isWf.2
  have hψ : ψ.IsWf := h.isWf.1
  apply provable_of_entails_empty
  refine entails_deduct (.mp (.of_prov (neg_intro hψ)) (entails_deduct ?_ hψ)) (by simp [hφ])
  exact .mp (.mp (.of_prov (neg_elim hφ)) (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (by simp [hφ]))) (.mp (.of_prov h) (.hyp (Set.mem_insert _ _) hψ))

private lemma and_mono {φ₁ ψ₁ φ₂ ψ₂ : Formula P V}
    (h₁ : MuIS5Provable (φ₁.imp ψ₁)) (h₂ : MuIS5Provable (φ₂.imp ψ₂)) :
    MuIS5Provable ((φ₁.and φ₂).imp (ψ₁.and ψ₂)) := by
  have hφ : (φ₁.and φ₂).IsWf := by simp [h₁.isWf.1, h₂.isWf.1]
  apply provable_of_entails_empty
  refine entails_deduct (.mp (.mp (.of_prov (and_intro h₁.isWf.2 h₂.isWf.2))
    (.mp (.of_prov (imp_trans (and_elim₁ h₁.isWf.1 h₂.isWf.1) h₁))
      (.hyp (Set.mem_insert _ _) hφ)))
    (.mp (.of_prov (imp_trans (and_elim₂ h₁.isWf.1 h₂.isWf.1) h₂))
      (.hyp (Set.mem_insert _ _) hφ))) hφ

private lemma or_mono {φ₁ ψ₁ φ₂ ψ₂ : Formula P V}
    (h₁ : MuIS5Provable (φ₁.imp ψ₁)) (h₂ : MuIS5Provable (φ₂.imp ψ₂)) :
    MuIS5Provable ((φ₁.or φ₂).imp (ψ₁.or ψ₂)) :=
  mp (mp (or_elim h₁.isWf.1 h₂.isWf.1 (by simp [h₁.isWf.2, h₂.isWf.2]))
    (imp_trans h₁ (or_intro₁ h₁.isWf.2 h₂.isWf.2)))
    (imp_trans h₂ (or_intro₂ h₁.isWf.2 h₂.isWf.2))

private lemma imp_mono {φ₁ ψ₁ φ₂ ψ₂ : Formula P V}
    (h₁ : MuIS5Provable (ψ₁.imp φ₁)) (h₂ : MuIS5Provable (φ₂.imp ψ₂)) :
    MuIS5Provable ((φ₁.imp φ₂).imp (ψ₁.imp ψ₂)) := by
  have h12 : (φ₁.imp φ₂).IsWf := by simp [h₁.isWf.2, h₂.isWf.1]
  apply provable_of_entails_empty
  refine entails_deduct (entails_deduct ?_ h₁.isWf.1) h12
  exact .mp (.of_prov h₂) (.mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) h12)
    (.mp (.of_prov h₁) (.hyp (Set.mem_insert _ _) h₁.isWf.1)))

/-- Introduction rule for provable bi-implication. -/
lemma biimp_intro {φ ψ : Formula P V}
    (h₁ : MuIS5Provable (φ.imp ψ)) (h₂ : MuIS5Provable (ψ.imp φ)) :
    MuIS5Provable (φ.biimp ψ) := by
  rw [Formula.biimp_def]
  exact mp (mp (and_intro h₁.isWf h₂.isWf) h₁) h₂

/-- Forward projection of provable bi-implication:
from $\vdash \varphi \leftrightarrow \psi$ deduce $\vdash \varphi \to \psi$. -/
lemma biimp_mp {φ ψ : Formula P V} (h : MuIS5Provable (φ.biimp ψ)) :
    MuIS5Provable (φ.imp ψ) := by
  have hw := h.isWf
  rw [Formula.biimp_def] at hw h
  exact mp (and_elim₁ hw.1 hw.2) h

/-- Backward projection of provable bi-implication:
from $\vdash \varphi \leftrightarrow \psi$ deduce $\vdash \psi \to \varphi$. -/
lemma biimp_mpr {φ ψ : Formula P V} (h : MuIS5Provable (φ.biimp ψ)) :
    MuIS5Provable (ψ.imp φ) := by
  have hw := h.isWf
  rw [Formula.biimp_def] at hw h
  exact mp (and_elim₂ hw.1 hw.2) h

/-- Reflexivity of provable bi-implication: $\vdash \varphi \leftrightarrow \varphi$. -/
lemma biimp_refl {φ : Formula P V} (hφ : φ.IsWf) : MuIS5Provable (φ.biimp φ) :=
  biimp_intro (imp_refl hφ) (imp_refl hφ)

/-- Symmetry of provable bi-implication. -/
lemma biimp_symm {φ ψ : Formula P V} (h : MuIS5Provable (φ.biimp ψ)) :
    MuIS5Provable (ψ.biimp φ) :=
  biimp_intro (biimp_mpr h) (biimp_mp h)

/-- Transitivity of provable bi-implication. -/
lemma biimp_trans {φ ψ χ : Formula P V}
    (h₁ : MuIS5Provable (φ.biimp ψ)) (h₂ : MuIS5Provable (ψ.biimp χ)) :
    MuIS5Provable (φ.biimp χ) :=
  biimp_intro (imp_trans (biimp_mp h₁) (biimp_mp h₂)) (imp_trans (biimp_mpr h₂) (biimp_mpr h₁))

/-- Congruence of provable bi-implication under negation. -/
lemma biimp_neg {φ ψ : Formula P V} (h : MuIS5Provable (φ.biimp ψ)) :
    MuIS5Provable (φ.neg.biimp ψ.neg) :=
  biimp_intro (neg_anti (biimp_mpr h)) (neg_anti (biimp_mp h))

/-- Congruence of provable bi-implication under conjunction. -/
lemma biimp_and {φ₁ ψ₁ φ₂ ψ₂ : Formula P V}
    (h₁ : MuIS5Provable (φ₁.biimp ψ₁)) (h₂ : MuIS5Provable (φ₂.biimp ψ₂)) :
    MuIS5Provable ((φ₁.and φ₂).biimp (ψ₁.and ψ₂)) :=
  biimp_intro (and_mono (biimp_mp h₁) (biimp_mp h₂)) (and_mono (biimp_mpr h₁) (biimp_mpr h₂))

/-- Congruence of provable bi-implication under disjunction. -/
lemma biimp_or {φ₁ ψ₁ φ₂ ψ₂ : Formula P V}
    (h₁ : MuIS5Provable (φ₁.biimp ψ₁)) (h₂ : MuIS5Provable (φ₂.biimp ψ₂)) :
    MuIS5Provable ((φ₁.or φ₂).biimp (ψ₁.or ψ₂)) :=
  biimp_intro (or_mono (biimp_mp h₁) (biimp_mp h₂)) (or_mono (biimp_mpr h₁) (biimp_mpr h₂))

/-- Congruence of provable bi-implication under implication. -/
lemma biimp_imp {φ₁ ψ₁ φ₂ ψ₂ : Formula P V}
    (h₁ : MuIS5Provable (φ₁.biimp ψ₁)) (h₂ : MuIS5Provable (φ₂.biimp ψ₂)) :
    MuIS5Provable ((φ₁.imp φ₂).biimp (ψ₁.imp ψ₂)) :=
  biimp_intro (imp_mono (biimp_mpr h₁) (biimp_mp h₂)) (imp_mono (biimp_mp h₁) (biimp_mpr h₂))

/-- Congruence of provable bi-implication under necessity $\Box$. -/
lemma biimp_box {φ ψ : Formula P V} (h : MuIS5Provable (φ.biimp ψ)) :
    MuIS5Provable (φ.box.biimp ψ.box) :=
  biimp_intro (box_mono (biimp_mp h)) (box_mono (biimp_mpr h))

/-- Congruence of provable bi-implication under possibility $\Diamond$. -/
lemma biimp_dia {φ ψ : Formula P V} (h : MuIS5Provable (φ.biimp ψ)) :
    MuIS5Provable (φ.dia.biimp ψ.dia) :=
  biimp_intro (dia_mono (biimp_mp h)) (dia_mono (biimp_mpr h))

/-! ### Lemma 14: Soundness of $\mu\mathsf{IS5}$ -/

/-- Soundness of `MuIS5Provable` over every `IS5Model P` under persistent valuations. -/
theorem sound {φ : Formula P V} (hp : MuIS5Provable φ)
    (M : IS5Model.{u, w} P) (env : V → Set M.W)
    (henv : ∀ y : V, M.toCKModel.IsPersistent (env y)) :
    φ.truthSet M.toCKModel env = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  induction hp with
  | K hφ _ =>
      intro w v _ hv u hvu _
      exact Formula.truthSet_isPersistent M.toCKModel hφ (fun y _ ↦ henv y) hvu hv
  | S _ _ _ =>
      intro w v _ hv₁ u hvu hv₂ z huz hvz
      exact hv₁ z (M.le_trans hvu huz) hvz z (M.le_refl z) (hv₂ z huz hvz)
  | and_elim₁ _ _ => intro w v _ hv; exact hv.1
  | and_elim₂ _ _ => intro w v _ hv; exact hv.2
  | and_intro hφ _ =>
      intro w v _ hv u hvu hu
      exact ⟨Formula.truthSet_isPersistent M.toCKModel hφ (fun y _ ↦ henv y) hvu hv, hu⟩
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
      intro w v _ hv u hvu hu; exfalso; exact hv u hvu hu
  | K_box _ _ =>
      intro w v _ hv₁ u hvu hv₂ z x huz hzx
      exact hv₁ z x (M.le_trans hvu huz) hzx x (M.le_refl x) (hv₂ z x huz hzx)
  | K_dia _ _ =>
      intro w v _ hv₁ u hvu hv₂ z huz
      obtain ⟨x, hzx, hx⟩ := hv₂ z huz
      exact ⟨x, hzx, hv₁ z x (M.le_trans hvu huz) hzx x (M.le_refl x) hx⟩
  | @FS φ ψ hφ _ =>
      intro w v _ hv u x hvu hux y hyx hy
      obtain ⟨z, hxz, hzy⟩ := M.isBackwardConfluent hux hyx
      have hz_dia : z ∈ (Formula.dia φ).truthSet M.toCKModel env := by
        intro r hzr
        obtain ⟨s, hys, hrs⟩ := M.isForwardConfluent hzy hzr
        exact ⟨s, hrs, Formula.truthSet_isPersistent M.toCKModel hφ (fun k _ ↦ henv k) hys hy⟩
      exact hv z (M.le_trans hvu hxz) hz_dia z y (M.le_refl z) hzy
  | DP hφ hψ =>
      intro w v _ hv
      obtain ⟨u, hvu, hu⟩ := hv v (M.le_refl v)
      rcases hu with hu | hu
      · refine Or.inl fun z hvz ↦ ?_
        obtain ⟨u', huu', hzu'⟩ := M.isForwardConfluent hvu hvz
        exact ⟨u', hzu', Formula.truthSet_isPersistent M.toCKModel hφ (fun k _ ↦ henv k) huu' hu⟩
      · refine Or.inr fun z hvz ↦ ?_
        obtain ⟨u', huu', hzu'⟩ := M.isForwardConfluent hvu hvz
        exact ⟨u', hzu', Formula.truthSet_isPersistent M.toCKModel hψ (fun k _ ↦ henv k) huu' hu⟩
  | N =>
      intro w v _ hv
      obtain ⟨u, _, hu⟩ := hv v (M.le_refl v)
      rw [Formula.truthSet_bot, M.fallible_eq_empty] at hu
      exact hu
  | T_box _ => intro w v _ hv; exact hv v v (M.le_refl v) (M.rel_refl v)
  | T_dia hφ =>
      intro w v _ hv u hvu
      exact ⟨u, M.rel_refl u,
        Formula.truthSet_isPersistent M.toCKModel hφ (fun k _ ↦ henv k) hvu hv⟩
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
      exact ⟨z', hyz', Formula.truthSet_isPersistent M.toCKModel hφ (fun k _ ↦ henv k) hzz' hz⟩
  | ax5_box _ =>
      intro w v _ hv u x hvu hux
      obtain ⟨z, huz, hz⟩ := hv u hvu
      exact hz z x (M.le_refl z) (M.rel_trans (M.rel_symm huz) hux)
  | @nu_fp φ x _ hpos hdisj =>
      intro w v _ hv
      rw [Formula.truthSet_subst M.toCKModel env hdisj,
        ← Formula.truthSet_nu_unfold M.toCKModel env hpos]
      exact hv
  | @mu_fp φ x _ hpos hdisj =>
      intro w v _ hv
      rw [Formula.truthSet_subst M.toCKModel env hdisj,
        ← Formula.truthSet_mu_unfold M.toCKModel env hpos] at hv
      exact hv
  | @nu_ind φ ψ x _ _ _ hdisj _ ih =>
      have hpost : ψ.truthSet M.toCKModel env ⊆
          φ.truthSet M.toCKModel (Function.update env x (ψ.truthSet M.toCKModel env)) := by
        intro u hu
        have hsub := ih u u (M.le_refl u) hu
        rwa [Formula.truthSet_subst M.toCKModel env hdisj] at hsub
      intro w v _ hv
      exact Formula.truthSet_le_nu M.toCKModel env hpost hv
  | @mu_ind φ ψ x _ _ _ hdisj _ ih =>
      have hpre : φ.truthSet M.toCKModel (Function.update env x (ψ.truthSet M.toCKModel env)) ⊆
          ψ.truthSet M.toCKModel env := by
        intro u hu
        rw [← Formula.truthSet_subst M.toCKModel env hdisj] at hu
        exact ih u u (M.le_refl u) hu
      intro w v _ hv
      exact Formula.truthSet_mu_le M.toCKModel env hpre hv
  | nec _ ih => intro w v u _ _; exact ih u
  | mp _ _ ih₁ ih₂ => intro w; exact ih₁ w w (M.le_refl w) (ih₂ w)

/-- Closed `MuIS5Provable` formulas hold on every `IS5Model` under any valuation `env`. -/
theorem sound_closed {φ : Formula P V} (hp : MuIS5Provable φ)
    (hc : φ.IsClosed) (M : IS5Model.{u, w} P) (env : V → Set M.W) :
    φ.truthSet M.toCKModel env = Set.univ := by
  have hcongr : φ.truthSet M.toCKModel env = φ.truthSet M.toCKModel (fun _ ↦ ∅) :=
    Formula.truthSet_congr M.toCKModel fun y hy ↦ by
      rw [(Formula.isClosed_iff φ).1 hc] at hy; simp at hy
  rw [hcongr]
  exact hp.sound M (fun _ ↦ ∅) fun _ ↦ M.toCKModel.isPersistent_empty

end MuIS5Provable

/-! ### Lemma 15: Provable Monotonicity on Modal Templates -/

section ProvableMonotonicity

variable {P : Type u} {V : Type v} [DecidableEq V]

private lemma provable_monotonicity_aux {A B : Formula P V}
    (hAB : MuIS5Provable (A.imp B)) (x : V) {φ : Formula P V} (hm : φ.IsModal) :
    (OccursPos x φ → MuIS5Provable ((Formula.subst x A φ).imp (Formula.subst x B φ))) ∧
    (OccursNeg x φ → MuIS5Provable ((Formula.subst x B φ).imp (Formula.subst x A φ))) := by
  have hA : A.IsWf := hAB.isWf.1
  have hB : B.IsWf := hAB.isWf.2
  induction φ with
  | prop _ | bot | top =>
      exact ⟨fun _ ↦ MuIS5Provable.imp_refl (by simp), fun _ ↦ MuIS5Provable.imp_refl (by simp)⟩
  | var y =>
      by_cases hy : y = x
      · subst hy
        refine ⟨fun _ ↦ by simpa using hAB, fun hneg ↦ ?_⟩
        simp only [occursNeg_var, ne_eq, not_true_eq_false] at hneg
      · exact ⟨fun _ ↦ by simpa [hy] using MuIS5Provable.imp_refl (by simp : (Formula.var y).IsWf),
          fun _ ↦ by simpa [hy] using MuIS5Provable.imp_refl (by simp : (Formula.var y).IsWf)⟩
  | neg ψ ih =>
      simp only [Formula.subst_neg, occursPos_neg, occursNeg_neg]
      exact ⟨fun h ↦ MuIS5Provable.neg_anti ((ih hm).2 h),
        fun h ↦ MuIS5Provable.neg_anti ((ih hm).1 h)⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [Formula.subst_and, occursPos_and, occursNeg_and]
      exact ⟨fun h ↦ MuIS5Provable.and_mono ((ih₁ hm.1).1 h.1) ((ih₂ hm.2).1 h.2),
        fun h ↦ MuIS5Provable.and_mono ((ih₁ hm.1).2 h.1) ((ih₂ hm.2).2 h.2)⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [Formula.subst_or, occursPos_or, occursNeg_or]
      exact ⟨fun h ↦ MuIS5Provable.or_mono ((ih₁ hm.1).1 h.1) ((ih₂ hm.2).1 h.2),
        fun h ↦ MuIS5Provable.or_mono ((ih₁ hm.1).2 h.1) ((ih₂ hm.2).2 h.2)⟩
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [Formula.subst_imp, occursPos_imp, occursNeg_imp]
      exact ⟨fun h ↦ MuIS5Provable.imp_mono ((ih₁ hm.1).2 h.1) ((ih₂ hm.2).1 h.2),
        fun h ↦ MuIS5Provable.imp_mono ((ih₁ hm.1).1 h.1) ((ih₂ hm.2).2 h.2)⟩
  | box ψ ih =>
      simp only [Formula.subst_box, occursPos_box, occursNeg_box]
      exact ⟨fun h ↦ MuIS5Provable.box_mono ((ih hm).1 h),
        fun h ↦ MuIS5Provable.box_mono ((ih hm).2 h)⟩
  | dia ψ ih =>
      simp only [Formula.subst_dia, occursPos_dia, occursNeg_dia]
      exact ⟨fun h ↦ MuIS5Provable.dia_mono ((ih hm).1 h),
        fun h ↦ MuIS5Provable.dia_mono ((ih hm).2 h)⟩
  | mu _ _ | nu _ _ => cases hm

/-- Combined syntactic monotonicity and antitonicity in $\mu\mathsf{IS5}$ for modal templates.
-/
theorem provable_monotonicity {A B : Formula P V}
    (hAB : MuIS5Provable (A.imp B)) (x : V) {φ : Formula P V} (hm : φ.IsModal) :
    (OccursPos x φ → MuIS5Provable ((Formula.subst x A φ).imp (Formula.subst x B φ))) ∧
    (OccursNeg x φ → MuIS5Provable ((Formula.subst x B φ).imp (Formula.subst x A φ))) :=
  provable_monotonicity_aux hAB x hm

/-- Positive syntactic monotonicity in $\mu\mathsf{IS5}$ for modal templates: if
$\vdash A \to B$ and $X$ occurs positively in modal $\varphi$, then $\vdash \varphi(A) \to
\varphi(B)$. -/
theorem provable_monotonicity_pos {A B : Formula P V}
    (hAB : MuIS5Provable (A.imp B)) {x : V} {φ : Formula P V}
    (hm : φ.IsModal) (hpos : OccursPos x φ) :
    MuIS5Provable ((Formula.subst x A φ).imp (Formula.subst x B φ)) :=
  (provable_monotonicity hAB x hm).1 hpos

/-- Negative syntactic antitonicity in $\mu\mathsf{IS5}$ for modal templates: if
$\vdash A \to B$ and $X$ occurs negatively in modal $\varphi$, then $\vdash \varphi(B) \to
\varphi(A)$. -/
theorem provable_monotonicity_neg {A B : Formula P V}
    (hAB : MuIS5Provable (A.imp B)) {x : V} {φ : Formula P V}
    (hm : φ.IsModal) (hneg : OccursNeg x φ) :
    MuIS5Provable ((Formula.subst x B φ).imp (Formula.subst x A φ)) :=
  (provable_monotonicity hAB x hm).2 hneg

end ProvableMonotonicity

/-! ### Disproofs of Unrestricted Lemma 16 and Theorem 17 in $\mu\mathsf{IS5}$ -/

section Disproofs

private lemma truthSet_eq_of_muIS5Provable_biimp {P : Type u} {V : Type v} [DecidableEq V]
    {α β : Formula P V} (h : MuIS5Provable (α.biimp β))
    (M : IS5Model.{u, w} P) (env : V → Set M.W)
    (henv : ∀ y : V, M.toCKModel.IsPersistent (env y)) :
    α.truthSet M.toCKModel env = β.truthSet M.toCKModel env := by
  have hs := h.sound M env henv
  ext z
  have hmem : z ∈ (α.biimp β).truthSet M.toCKModel env := by rw [hs]; trivial
  rw [Formula.truthSet_biimp] at hmem
  exact ⟨fun hα ↦ hmem.1 z (M.le_refl z) hα, fun hβ ↦ hmem.2 z (M.le_refl z) hβ⟩

/-- Replace every variable occurrence in a formula by falsum `.bot`. -/
def replaceVarWithBot {P : Type u} {V : Type v} : Formula P V → Formula P V
  | .prop p => .prop p
  | .var _ => .bot
  | .bot => .bot
  | .top => .top
  | .neg φ => .neg (replaceVarWithBot φ)
  | .and φ ψ => .and (replaceVarWithBot φ) (replaceVarWithBot ψ)
  | .or φ ψ => .or (replaceVarWithBot φ) (replaceVarWithBot ψ)
  | .imp φ ψ => .imp (replaceVarWithBot φ) (replaceVarWithBot ψ)
  | .box φ => .box (replaceVarWithBot φ)
  | .dia φ => .dia (replaceVarWithBot φ)
  | .mu x φ => .mu x (replaceVarWithBot φ)
  | .nu x φ => .nu x (replaceVarWithBot φ)

/-- `replaceVarWithBot ψ` is always a closed formula. -/
lemma replaceVarWithBot_isClosed {P : Type u} {V : Type v} [DecidableEq V]
    (ψ : Formula P V) : (replaceVarWithBot ψ).IsClosed := by
  rw [Formula.isClosed_iff]
  induction ψ with
  | prop _ | var _ | bot | top => simp [replaceVarWithBot]
  | neg _ ih | box _ ih | dia _ ih => simp [replaceVarWithBot, ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [replaceVarWithBot, ih₁, ih₂]
  | mu _ _ ih | nu _ _ ih => simp [replaceVarWithBot, ih]

/-- `replaceVarWithBot` preserves modality (`IsModal`). -/
lemma replaceVarWithBot_isModal {P : Type u} {V : Type v} {ψ : Formula P V}
    (hm : ψ.IsModal) : (replaceVarWithBot ψ).IsModal := by
  induction ψ with
  | prop _ | var _ | bot | top => simp [replaceVarWithBot]
  | neg _ ih | box _ ih | dia _ ih => exact ih hm
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hm.1, ih₂ hm.2⟩
  | mu _ _ | nu _ _ => cases hm

/-- Over any `IS5Model` under the empty variable valuation `fun _ ↦ ∅`, `replaceVarWithBot ψ`
has the same truth set as modal `ψ`. -/
lemma truthSet_replaceVarWithBot_empty {P : Type u} {V : Type v} [DecidableEq V]
    (M : IS5Model.{u, w} P) {ψ : Formula P V} (hm : ψ.IsModal) :
    (replaceVarWithBot ψ).truthSet M.toCKModel (fun _ ↦ ∅) =
      ψ.truthSet M.toCKModel (fun _ ↦ ∅) := by
  induction ψ with
  | prop _ | bot | top => rfl
  | var _ => simp [replaceVarWithBot, M.fallible_eq_empty]
  | neg _ ih => simp [replaceVarWithBot, ih hm]
  | and _ _ ih₁ ih₂ => simp [replaceVarWithBot, ih₁ hm.1, ih₂ hm.2]
  | or _ _ ih₁ ih₂ => simp [replaceVarWithBot, ih₁ hm.1, ih₂ hm.2]
  | imp _ _ ih₁ ih₂ => simp [replaceVarWithBot, ih₁ hm.1, ih₂ hm.2]
  | box _ ih => simp [replaceVarWithBot, ih hm]
  | dia _ ih => simp [replaceVarWithBot, ih hm]
  | mu _ _ | nu _ _ => cases hm

/-- Syntactic refutation of both literal $\top$/$\bot$-swapped two-step equivalences in
`MuIS5Provable` for `φ = .var ()`. -/
theorem disproof_muIS5TwoStep_literal_top_bot_swap :
    let φ : Formula Unit Unit := .var ()
    φ.IsModal ∧ φ.IsPosModal ∧ φ.SingleVarOcc () ∧ φ.VarPosNonNegCtx () ∧
      φ.OneModPathPos () ∧ φ.DiaPathPos () ∧ OccursPos () φ ∧
      ¬ MuIS5Provable
        ((Formula.mu () φ).biimp (Formula.subst () (Formula.subst () .top φ) φ)) ∧
      ¬ MuIS5Provable
        ((Formula.nu () φ).biimp (Formula.subst () (Formula.subst () .bot φ) φ)) := by
  intro φ
  have hdis := disproof_twoStep_literal_top_bot_swap (fun _ ↦ ∅)
  refine ⟨hdis.1, hdis.2.1, hdis.2.2.1, hdis.2.2.2.1, hdis.2.2.2.2.1, hdis.2.2.2.2.2.1,
    hdis.2.2.2.2.2.2.1, fun hp ↦ hdis.2.2.2.2.2.2.2.1 ?_, fun hp ↦ hdis.2.2.2.2.2.2.2.2 ?_⟩
  · exact truthSet_eq_of_muIS5Provable_biimp hp oneWorldIS5Model (fun _ ↦ ∅)
      fun _ ↦ oneWorldIS5Model.toCKModel.isPersistent_empty
  · exact truthSet_eq_of_muIS5Provable_biimp hp oneWorldIS5Model (fun _ ↦ ∅)
      fun _ ↦ oneWorldIS5Model.toCKModel.isPersistent_empty

/-- Syntactic refutation of corrected two-step $\mu$-collapse in `MuIS5Provable` for
`φ = (prop ()).imp (.dia (.var ()))` (satisfying `IsModal`, `SingleVarOcc`, `VarPosNonNegCtx`,
and `OccursPos`). -/
theorem disproof_muIS5TwoStep_mu_varPosNonNegCtx :
    let φ : Formula Unit Unit := (Formula.prop ()).imp (.dia (.var ()))
    φ.IsModal ∧ φ.SingleVarOcc () ∧ φ.VarPosNonNegCtx () ∧ OccursPos () φ ∧
      ¬ MuIS5Provable
        ((Formula.mu () φ).biimp (Formula.subst () (Formula.subst () .bot φ) φ)) := by
  intro φ
  have hdis := disproof_twoStep_mu_varPosNonNegCtx (fun _ ↦ ∅)
  refine ⟨hdis.1, hdis.2.1, hdis.2.2.1, hdis.2.2.2.1, fun hp ↦ ?_⟩
  have heq := truthSet_eq_of_muIS5Provable_biimp hp fin4ImpDiaIS5Model (fun _ ↦ ∅)
    fun _ ↦ fin4ImpDiaIS5Model.toCKModel.isPersistent_empty
  exact hdis.2.2.2.2.2.2.2 (heq ▸ hdis.2.2.2.2.2.2.1)

/-- Syntactic refutation of corrected two-step $\nu$-collapse in `MuIS5Provable` for
`φ = ((box ((var ()).imp (prop 0))).or (prop 1)).imp (prop 2)`. -/
theorem disproof_muIS5TwoStep_nu_imp :
    let φ : Formula (Fin 3) Unit :=
      ((Formula.box ((Formula.var ()).imp (Formula.prop 0))).or (Formula.prop 1)).imp
        (Formula.prop 2)
    φ.IsModal ∧ φ.SingleVarOcc () ∧ OccursPos () φ ∧ ¬ φ.VarPosNonNegCtx () ∧
      ¬ MuIS5Provable
        ((Formula.nu () φ).biimp (Formula.subst () (Formula.subst () .top φ) φ)) := by
  intro φ
  have hdis := disproof_twoStep_nu_imp (fun _ ↦ ∅)
  refine ⟨hdis.1, hdis.2.1, hdis.2.2.1, hdis.2.2.2.1, fun hp ↦ ?_⟩
  have heq := truthSet_eq_of_muIS5Provable_biimp hp grid2x3IS5Model (fun _ ↦ ∅)
    fun _ ↦ grid2x3IS5Model.toCKModel.isPersistent_empty
  exact hdis.2.2.2.2.2.2.2.2 (heq ▸ hdis.2.2.2.2.2.2.2.1)

/-- Syntactic refutation of corrected two-step $\mu$-collapse in `MuIS5Provable` for the pure
positive single-occurrence template `phiPos`. -/
theorem disproof_muIS5TwoStep_posModal :
    phiPos.IsPosModalOnly ∧ phiPos.SingleVarOcc () ∧ phiPos.VarPosNonNegCtx () ∧
      OccursPos () phiPos ∧
      ¬ MuIS5Provable
        ((Formula.mu () phiPos).biimp (Formula.subst () (Formula.subst () .bot phiPos) phiPos)) :=
  by
  have hs := phiPos_syntax
  have hdis := disproof_twoStep_posModal (fun _ ↦ ∅)
  refine ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, fun hp ↦ ?_⟩
  have heq := truthSet_eq_of_muIS5Provable_biimp hp (triangleIS5Model 4) (fun _ ↦ ∅)
    fun _ ↦ (triangleIS5Model 4).toCKModel.isPersistent_empty
  exact hdis.2 (heq ▸ hdis.1)

/-- Syntactic disproof of unrestricted modal collapse: the closed guarded single-occurrence
formula `phiNegImp` ($\mu X.\Diamond(P \to X)$) is not provably equivalent in $\mu\mathsf{IS5}$
to any modal formula. -/
theorem disproof_muIS5Collapse_phiNegImp :
    ¬ ∃ ψ : Formula Unit Unit, ψ.IsModal ∧ MuIS5Provable (phiNegImp.biimp ψ) := by
  rintro ⟨ψ, hm, hp⟩
  refine not_isModal_collapse_is5
    ⟨replaceVarWithBot ψ, replaceVarWithBot_isModal hm, replaceVarWithBot_isClosed ψ,
      fun M w ↦ ?_⟩
  have heq := truthSet_eq_of_muIS5Provable_biimp hp M (fun _ ↦ ∅)
    fun _ ↦ M.toCKModel.isPersistent_empty
  rw [truthSet_replaceVarWithBot_empty M hm, ← heq]

/-- Syntactic disproof of unrestricted modal collapse even on pure-positive syntax: the closed
guarded `IsPosModal` single-occurrence formula `phiPosMu` is not provably equivalent in
$\mu\mathsf{IS5}$ to any modal formula (even using $\to$ and $\neg$). -/
theorem disproof_muIS5Collapse_phiPosMu :
    ¬ ∃ ψ : Formula (Fin 3) Unit, ψ.IsModal ∧ MuIS5Provable (phiPosMu.biimp ψ) := by
  rintro ⟨ψ, hm, hp⟩
  refine not_isModal_collapse_is5_posModal
    ⟨replaceVarWithBot ψ, replaceVarWithBot_isModal hm, replaceVarWithBot_isClosed ψ,
      fun M w ↦ ?_⟩
  have heq := truthSet_eq_of_muIS5Provable_biimp hp M (fun _ ↦ ∅)
    fun _ ↦ M.toCKModel.isPersistent_empty
  rw [truthSet_replaceVarWithBot_empty M hm, ← heq]

end Disproofs

/-! ### Repaired Lemma 16: Two-Step Provable Collapse in $\mu\mathsf{IS5}$ -/

section RepairedTwoStep

variable {P : Type u} {V : Type v} [DecidableEq V]

private lemma modal_disjoint_boundVars {φ θ : Formula P V} (hm : φ.IsModal) :
    Disjoint φ.boundVars θ.freeVars := by
  rw [hm.boundVars_eq_empty]
  exact Finset.disjoint_empty_left _

/-- Repaired two-step $\nu$-collapse in $\mu\mathsf{IS5}$ for modal bodies satisfying
`Formula.SingleVarOcc` and `Formula.VarPosNonNegCtx`. -/
theorem muIS5_nu_twoStep_collapse {x : V} {φ : Formula P V}
    (hm : φ.IsModal) (hsing : φ.SingleVarOcc x) (hpos : φ.VarPosNonNegCtx x) :
    MuIS5Provable ((Formula.nu x φ).biimp (Formula.subst x (Formula.subst x .top φ) φ)) := by
  have hnu_wf : (Formula.nu x φ).IsWf := ⟨hpos.occursPos, hm.isWf⟩
  have hfp := MuIS5Provable.nu_fp hm.isWf hpos.occursPos (modal_disjoint_boundVars hm)
  have h1 : MuIS5Provable ((Formula.nu x φ).imp (Formula.subst x .top φ)) :=
    MuIS5Provable.imp_trans hfp
      (provable_monotonicity_pos (MuIS5Provable.imp_of_right hnu_wf MuIS5Provable.top_intro)
        hm hpos.occursPos)
  have hleft : MuIS5Provable ((Formula.nu x φ).imp (Formula.subst x (Formula.subst x .top φ) φ)) :=
    MuIS5Provable.imp_trans hfp (provable_monotonicity_pos h1 hm hpos.occursPos)
  let T : Formula P V := Formula.subst x .top φ
  let T₂ : Formula P V := Formula.subst x T φ
  let T₃ : Formula P V := Formula.subst x T₂ φ
  have hTm : T.IsModal := hm.subst trivial
  have hT₂m : T₂.IsModal := hm.subst hTm
  have hT₃m : T₃.IsModal := hm.subst hT₂m
  have hvalid : ∀ (M : IS5Model.{u, max u v} P) (env : V → Set M.W),
      (∀ y : V, M.toCKModel.IsPersistent (env y)) →
      (T₂.imp T₃).truthSet M.toCKModel env = Set.univ := by
    intro M env henv
    rw [Set.eq_univ_iff_forall]
    intro w v _ hv
    have hsub := (is5_nu_twoStep_collapse_set M env hm hsing hpos (fun y _ ↦ henv y)).2
    have hT₂eq : T₂.truthSet M.toCKModel env =
        φ.truthSet M.toCKModel (Function.update env x
          (φ.truthSet M.toCKModel (Function.update env x Set.univ))) := by
      dsimp only [T₂, T]
      rw [Formula.truthSet_subst M.toCKModel env (modal_disjoint_boundVars hm),
        Formula.truthSet_subst M.toCKModel env (modal_disjoint_boundVars hm),
        Formula.truthSet_top]
    have hT₃eq : T₃.truthSet M.toCKModel env =
        φ.truthSet M.toCKModel (Function.update env x (T₂.truthSet M.toCKModel env)) :=
      Formula.truthSet_subst M.toCKModel env (modal_disjoint_boundVars hm)
    rw [hT₃eq, hT₂eq]
    rw [hT₂eq] at hv
    exact hsub hv
  have his5 : IS5Provable (T₂.imp T₃) := (is5_completeness (by simp [hT₂m, hT₃m])).2 hvalid
  have hright : MuIS5Provable (T₂.imp (Formula.nu x φ)) :=
    MuIS5Provable.nu_ind hm.isWf hT₂m.isWf hpos.occursPos (modal_disjoint_boundVars hm)
      his5.toMuIS5
  exact MuIS5Provable.biimp_intro hleft hright

/-- Repaired two-step $\mu$-collapse in $\mu\mathsf{IS5}$ for modal bodies satisfying
`Formula.SingleVarOcc` and `Formula.DiaPathPos x ∨ Formula.OneModPathPos x`. -/
theorem muIS5_mu_twoStep_collapse {x : V} {φ : Formula P V}
    (hm : φ.IsModal) (hsing : φ.SingleVarOcc x)
    (hpath : φ.DiaPathPos x ∨ φ.OneModPathPos x) :
    MuIS5Provable ((Formula.mu x φ).biimp (Formula.subst x (Formula.subst x .bot φ) φ)) := by
  have hpos : OccursPos x φ :=
    hpath.elim Formula.DiaPathPos.occursPos Formula.OneModPathPos.occursPos
  have hmu_wf : (Formula.mu x φ).IsWf := ⟨hpos, hm.isWf⟩
  have hfp := MuIS5Provable.mu_fp hm.isWf hpos (modal_disjoint_boundVars hm)
  have h1 : MuIS5Provable ((Formula.subst x .bot φ).imp (Formula.mu x φ)) :=
    MuIS5Provable.imp_trans
      (provable_monotonicity_pos (MuIS5Provable.bot_elim hmu_wf) hm hpos) hfp
  have hright : MuIS5Provable ((Formula.subst x (Formula.subst x .bot φ) φ).imp (Formula.mu x φ)) :=
    MuIS5Provable.imp_trans (provable_monotonicity_pos h1 hm hpos) hfp
  let B : Formula P V := Formula.subst x .bot φ
  let B₂ : Formula P V := Formula.subst x B φ
  let B₃ : Formula P V := Formula.subst x B₂ φ
  have hBm : B.IsModal := hm.subst trivial
  have hB₂m : B₂.IsModal := hm.subst hBm
  have hB₃m : B₃.IsModal := hm.subst hB₂m
  have hvalid : ∀ (M : IS5Model.{u, max u v} P) (env : V → Set M.W),
      (∀ y : V, M.toCKModel.IsPersistent (env y)) →
      (B₃.imp B₂).truthSet M.toCKModel env = Set.univ := by
    intro M env henv
    rw [Set.eq_univ_iff_forall]
    intro w v _ hv
    have hsub := (is5_mu_twoStep_collapse_set M env hm hsing hpath (fun y _ ↦ henv y)).2
    have hB₂eq : B₂.truthSet M.toCKModel env =
        φ.truthSet M.toCKModel (Function.update env x
          (φ.truthSet M.toCKModel (Function.update env x ∅))) := by
      dsimp only [B₂, B]
      rw [Formula.truthSet_subst M.toCKModel env (modal_disjoint_boundVars hm),
        Formula.truthSet_subst M.toCKModel env (modal_disjoint_boundVars hm),
        Formula.truthSet_bot, M.fallible_eq_empty]
    have hB₃eq : B₃.truthSet M.toCKModel env =
        φ.truthSet M.toCKModel (Function.update env x (B₂.truthSet M.toCKModel env)) :=
      Formula.truthSet_subst M.toCKModel env (modal_disjoint_boundVars hm)
    rw [hB₂eq]
    rw [hB₃eq, hB₂eq] at hv
    exact hsub hv
  have his5 : IS5Provable (B₃.imp B₂) := (is5_completeness (by simp [hB₃m, hB₂m])).2 hvalid
  have hleft : MuIS5Provable ((Formula.mu x φ).imp B₂) :=
    MuIS5Provable.mu_ind hm.isWf hB₂m.isWf hpos (modal_disjoint_boundVars hm) his5.toMuIS5
  exact MuIS5Provable.biimp_intro hleft hright

end RepairedTwoStep

/-! ### Repaired Theorem 17: Recursive Provable Collapse on `Formula.IsCollapsible` -/

namespace Formula

section AllFixDisjointDefs

variable {P : Type u} {V : Type v} [DecidableEq V]

/-- Every fixed-point subformula $\eta X.\psi$ of $\varphi$ satisfies
`Disjoint ψ.boundVars (fixOp op X ψ).freeVars`. -/
@[simp, grind =]
def AllFixDisjoint : Formula P V → Prop
  | .prop _ | .var _ | .bot | .top => True
  | .neg φ | .box φ | .dia φ => φ.AllFixDisjoint
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.AllFixDisjoint ∧ ψ.AllFixDisjoint
  | .mu x φ | .nu x φ => Disjoint φ.boundVars (φ.freeVars.erase x) ∧ φ.AllFixDisjoint

/-- Characterization of `AllFixDisjoint` on `fixOp op x φ`. -/
@[simp, grind =]
lemma allFixDisjoint_fixOp (op : FixOp) (x : V) (φ : Formula P V) :
    (fixOp op x φ).AllFixDisjoint ↔
      Disjoint φ.boundVars (fixOp op x φ).freeVars ∧ φ.AllFixDisjoint := by
  cases op <;> simp

/-- `UniqueBinders` implies `AllFixDisjoint`. -/
lemma UniqueBinders.allFixDisjoint {φ : Formula P V} (hu : φ.UniqueBinders) :
    φ.AllFixDisjoint := by
  induction φ with
  | prop _ | var _ | bot | top => trivial
  | neg _ ih | box _ ih | dia _ ih => exact ih hu
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | imp φ₁ φ₂ ih₁ ih₂ =>
      obtain ⟨hnodup, hdisj⟩ := hu
      change (φ₁.bindersList ++ φ₂.bindersList).Nodup at hnodup
      rw [List.nodup_append] at hnodup
      change Disjoint (φ₁.boundVars ∪ φ₂.boundVars) (φ₁.freeVars ∪ φ₂.freeVars) at hdisj
      simp only [Finset.disjoint_union_left, Finset.disjoint_union_right] at hdisj
      exact ⟨ih₁ ⟨hnodup.1, hdisj.1.1⟩, ih₂ ⟨hnodup.2.1, hdisj.2.2⟩⟩
  | mu x ψ ih | nu x ψ ih =>
      obtain ⟨hnodup, hdisj⟩ := hu
      change (x :: ψ.bindersList).Nodup at hnodup
      rw [List.nodup_cons, mem_bindersList_iff_mem_boundVars] at hnodup
      have hdisjSub : Disjoint ψ.boundVars (ψ.freeVars.erase x) :=
        Finset.disjoint_left.2 fun z hzb hzf ↦
          Finset.disjoint_left.1 hdisj (Finset.mem_insert.2 (Or.inr hzb)) hzf
      have huψ : ψ.UniqueBinders := by
        refine ⟨hnodup.2, Finset.disjoint_left.2 fun z hzb hzf ↦ ?_⟩
        have hzx : z ≠ x := fun hzx ↦ hnodup.1 (hzx ▸ hzb)
        exact Finset.disjoint_left.1 hdisjSub hzb (Finset.mem_erase.2 ⟨hzx, hzf⟩)
      exact ⟨hdisjSub, ih huψ⟩

private def AllFixFreeSubset (S : Finset V) : Formula P V → Prop
  | .prop _ | .var _ | .bot | .top => True
  | .neg φ | .box φ | .dia φ => φ.AllFixFreeSubset S
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.AllFixFreeSubset S ∧ ψ.AllFixFreeSubset S
  | .mu x φ | .nu x φ => φ.freeVars.erase x ⊆ S ∧ φ.AllFixFreeSubset S

private lemma allFixFreeSubset_mono {S T : Finset V} (hST : S ⊆ T) {φ : Formula P V}
    (h : φ.AllFixFreeSubset S) : φ.AllFixFreeSubset T := by
  induction φ with
  | prop _ | var _ | bot | top => trivial
  | neg _ ih | box _ ih | dia _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mu _ _ ih | nu _ _ ih => exact ⟨h.1.trans hST, ih h.2⟩

private lemma allFixFreeSubset_erase {x : V} {S : Finset V} {φ : Formula P V}
    (hc : φ.IsCollapsible) (hnfa : φ.HasNoFixAbove x) (hsub : φ.AllFixFreeSubset S) :
    φ.AllFixFreeSubset (S.erase x) := by
  induction φ with
  | prop _ | var _ | bot | top => trivial
  | neg _ ih | box _ ih | dia _ ih => exact ih hc hnfa hsub
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      exact ⟨ih₁ hc.1 hnfa.1 hsub.1, ih₂ hc.2 hnfa.2 hsub.2⟩
  | mu y ψ ih | nu y ψ ih =>
      have hxn : x ∉ ψ.freeVars.erase y := by
        change (if y = x then True else x ∉ ψ.freeVars) at hnfa
        split_ifs at hnfa with hy
        · subst hy; exact Finset.notMem_erase _ _
        · exact fun hmem ↦ hnfa (Finset.mem_erase.1 hmem).2
      have hsub' : ψ.freeVars.erase y ⊆ S.erase x := fun z hz ↦
        Finset.mem_erase.2 ⟨fun hzx ↦ hxn (hzx ▸ hz), hsub.1 hz⟩
      have hnfa' : ψ.HasNoFixAbove x := by
        by_cases hy : y = x
        · subst hy; exact hc.2.2.2.2
        · exact HasNoFixAbove.of_not_free fun hmem ↦ hxn (Finset.mem_erase.2 ⟨Ne.symm hy, hmem⟩)
      exact ⟨hsub', ih hc.2.1 hnfa' hsub.2⟩

private lemma isCollapsible_allFixFreeSubset {φ : Formula P V} (hc : φ.IsCollapsible) :
    φ.AllFixFreeSubset φ.freeVars := by
  induction φ with
  | prop _ | var _ | bot | top => trivial
  | neg _ ih | box _ ih | dia _ ih => exact ih hc
  | and α β ih₁ ih₂ | or α β ih₁ ih₂ | imp α β ih₁ ih₂ =>
      exact ⟨allFixFreeSubset_mono Finset.subset_union_left (ih₁ hc.1),
        allFixFreeSubset_mono Finset.subset_union_right (ih₂ hc.2)⟩
  | mu x ψ ih | nu x ψ ih =>
      exact ⟨Finset.Subset.rfl, allFixFreeSubset_erase hc.2.1 hc.2.2.2.2 (ih hc.2.1)⟩

private lemma allFixFreeSubset_of_mem_subformulas [DecidableEq P] {S : Finset V}
    {φ ψ : Formula P V} (hsub : φ.AllFixFreeSubset S) (hmem : ψ ∈ φ.subformulas) :
    ψ.AllFixFreeSubset S := by
  induction φ with
  | prop p =>
      change ψ ∈ ({prop p} : Finset _) at hmem
      rw [Finset.mem_singleton] at hmem; subst hmem; exact hsub
  | var x =>
      change ψ ∈ ({var x} : Finset _) at hmem
      rw [Finset.mem_singleton] at hmem; subst hmem; exact hsub
  | bot =>
      change ψ ∈ ({bot} : Finset _) at hmem
      rw [Finset.mem_singleton] at hmem; subst hmem; exact hsub
  | top =>
      change ψ ∈ ({top} : Finset _) at hmem
      rw [Finset.mem_singleton] at hmem; subst hmem; exact hsub
  | neg α ih =>
      change ψ ∈ insert α.neg α.subformulas at hmem
      rcases Finset.mem_insert.1 hmem with rfl | hmem; exacts [hsub, ih hsub hmem]
  | box α ih =>
      change ψ ∈ insert α.box α.subformulas at hmem
      rcases Finset.mem_insert.1 hmem with rfl | hmem; exacts [hsub, ih hsub hmem]
  | dia α ih =>
      change ψ ∈ insert α.dia α.subformulas at hmem
      rcases Finset.mem_insert.1 hmem with rfl | hmem; exacts [hsub, ih hsub hmem]
  | and α β ih₁ ih₂ =>
      change ψ ∈ insert (α.and β) (α.subformulas ∪ β.subformulas) at hmem
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      · exact hsub
      · rcases Finset.mem_union.1 hmem with h₁ | h₂; exacts [ih₁ hsub.1 h₁, ih₂ hsub.2 h₂]
  | or α β ih₁ ih₂ =>
      change ψ ∈ insert (α.or β) (α.subformulas ∪ β.subformulas) at hmem
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      · exact hsub
      · rcases Finset.mem_union.1 hmem with h₁ | h₂; exacts [ih₁ hsub.1 h₁, ih₂ hsub.2 h₂]
  | imp α β ih₁ ih₂ =>
      change ψ ∈ insert (α.imp β) (α.subformulas ∪ β.subformulas) at hmem
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      · exact hsub
      · rcases Finset.mem_union.1 hmem with h₁ | h₂; exacts [ih₁ hsub.1 h₁, ih₂ hsub.2 h₂]
  | mu x α ih =>
      change ψ ∈ insert (mu x α) α.subformulas at hmem
      rcases Finset.mem_insert.1 hmem with rfl | hmem; exacts [hsub, ih hsub.2 hmem]
  | nu x α ih =>
      change ψ ∈ insert (nu x α) α.subformulas at hmem
      rcases Finset.mem_insert.1 hmem with rfl | hmem; exacts [hsub, ih hsub.2 hmem]

/-- In a collapsible formula `φ`, every fixed-point subformula `fixOp op x ψ` has all of its
free variables already free in `φ`. -/
lemma IsCollapsible.freeVars_fixOp_subset_of_mem_subformulas [DecidableEq P]
    {φ ψ : Formula P V} {op : FixOp} {x : V}
    (hc : φ.IsCollapsible) (hmem : fixOp op x ψ ∈ φ.subformulas) :
    (fixOp op x ψ).freeVars ⊆ φ.freeVars := by
  have h := allFixFreeSubset_of_mem_subformulas (isCollapsible_allFixFreeSubset hc) hmem
  cases op <;> simpa using h.1

private lemma allFixDisjoint_of_allFixFreeEmpty {φ : Formula P V}
    (h : φ.AllFixFreeSubset ∅) : φ.AllFixDisjoint := by
  induction φ with
  | prop _ | var _ | bot | top => trivial
  | neg _ ih | box _ ih | dia _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mu x ψ ih | nu x ψ ih =>
      have hempty : ψ.freeVars.erase x = ∅ := Finset.subset_empty.1 h.1
      exact ⟨by rw [hempty]; exact Finset.disjoint_empty_right _, ih h.2⟩

/-- Any closed collapsible formula satisfies `AllFixDisjoint`. -/
lemma IsCollapsible.allFixDisjoint_of_isClosed {φ : Formula P V}
    (hc : φ.IsCollapsible) (hcl : φ.IsClosed) : φ.AllFixDisjoint := by
  have hsub := isCollapsible_allFixFreeSubset hc
  rw [(isClosed_iff φ).1 hcl] at hsub
  exact allFixDisjoint_of_allFixFreeEmpty hsub

end AllFixDisjointDefs

end Formula

section RepairedCollapse

variable {P : Type u} {V : Type v} [DecidableEq V]

private lemma collapsible_biimp_aux (φ : Formula P V) :
    φ.IsCollapsible → φ.AllFixDisjoint →
      MuIS5Provable (φ.biimp φ.collapseToModal) ∧
      ∀ (x : V) (θ : Formula P V), θ.IsWf → φ.HasNoFixAbove x →
        MuIS5Provable
          ((Formula.subst x θ φ).biimp (Formula.subst x θ φ.collapseToModal)) := by
  induction φ with
  | prop _ | bot | top =>
      intro _ _
      exact ⟨MuIS5Provable.biimp_refl (by simp),
        fun _ _ _ _ ↦ MuIS5Provable.biimp_refl (by simp)⟩
  | var y =>
      intro _ _
      refine ⟨MuIS5Provable.biimp_refl (by simp), fun x θ hθ _ ↦ ?_⟩
      by_cases hy : y = x
      · subst hy; simpa using MuIS5Provable.biimp_refl hθ
      · simp [hy, MuIS5Provable.biimp_refl (by simp : (Formula.var y).IsWf)]
  | neg α ih =>
      intro hc had
      obtain ⟨hb, hs⟩ := ih hc had
      exact ⟨MuIS5Provable.biimp_neg hb,
        fun x θ hθ hnfa ↦ MuIS5Provable.biimp_neg (hs x θ hθ hnfa)⟩
  | box α ih =>
      intro hc had
      obtain ⟨hb, hs⟩ := ih hc had
      exact ⟨MuIS5Provable.biimp_box hb,
        fun x θ hθ hnfa ↦ MuIS5Provable.biimp_box (hs x θ hθ hnfa)⟩
  | dia α ih =>
      intro hc had
      obtain ⟨hb, hs⟩ := ih hc had
      exact ⟨MuIS5Provable.biimp_dia hb,
        fun x θ hθ hnfa ↦ MuIS5Provable.biimp_dia (hs x θ hθ hnfa)⟩
  | and α β ih₁ ih₂ =>
      intro hc had
      obtain ⟨hb₁, hs₁⟩ := ih₁ hc.1 had.1
      obtain ⟨hb₂, hs₂⟩ := ih₂ hc.2 had.2
      exact ⟨MuIS5Provable.biimp_and hb₁ hb₂,
        fun x θ hθ hnfa ↦ MuIS5Provable.biimp_and (hs₁ x θ hθ hnfa.1) (hs₂ x θ hθ hnfa.2)⟩
  | or α β ih₁ ih₂ =>
      intro hc had
      obtain ⟨hb₁, hs₁⟩ := ih₁ hc.1 had.1
      obtain ⟨hb₂, hs₂⟩ := ih₂ hc.2 had.2
      exact ⟨MuIS5Provable.biimp_or hb₁ hb₂,
        fun x θ hθ hnfa ↦ MuIS5Provable.biimp_or (hs₁ x θ hθ hnfa.1) (hs₂ x θ hθ hnfa.2)⟩
  | imp α β ih₁ ih₂ =>
      intro hc had
      obtain ⟨hb₁, hs₁⟩ := ih₁ hc.1 had.1
      obtain ⟨hb₂, hs₂⟩ := ih₂ hc.2 had.2
      exact ⟨MuIS5Provable.biimp_imp hb₁ hb₂,
        fun x θ hθ hnfa ↦ MuIS5Provable.biimp_imp (hs₁ x θ hθ hnfa.1) (hs₂ x θ hθ hnfa.2)⟩
  | nu y α ih =>
      intro hc had
      obtain ⟨hwfα, hcα, hsocc, hvp, hnfa_y⟩ := hc
      obtain ⟨hdisj_y, hadα⟩ := had
      have hdisj_nu : Disjoint α.boundVars (Formula.nu y α).freeVars := by simpa using hdisj_y
      obtain ⟨_, hsubst⟩ := ih hcα hadα
      let β := α.collapseToModal
      have hβm : β.IsModal := Formula.collapseToModal_isModal α
      have hβpos : β.VarPosNonNegCtx y := hvp.collapseToModal hnfa_y
      have hβocc : β.SingleVarOcc y := hsocc.collapseToModal hnfa_y
      have hnu_wf : (Formula.nu y α).IsWf := ⟨hvp.occursPos, hwfα⟩
      have hnuβ_wf : (Formula.nu y β).IsWf := ⟨hβpos.occursPos, hβm.isWf⟩
      have hdisj_β1 : Disjoint β.boundVars (Formula.nu y α).freeVars := by
        rw [hβm.boundVars_eq_empty]; exact Finset.disjoint_empty_left _
      have hdisj_β2 : Disjoint α.boundVars (Formula.nu y β).freeVars :=
        Disjoint.mono_right
          (Finset.erase_subset_erase y (Formula.freeVars_collapseToModal_subset α))
          hdisj_nu
      have hleft_step : MuIS5Provable ((Formula.nu y α).imp (Formula.nu y β)) :=
        MuIS5Provable.nu_ind hβm.isWf hnu_wf hβpos.occursPos hdisj_β1
          (MuIS5Provable.imp_trans (MuIS5Provable.nu_fp hwfα hvp.occursPos hdisj_nu)
            (MuIS5Provable.biimp_mp (hsubst y (Formula.nu y α) hnu_wf hnfa_y)))
      have hdisj_β0 : Disjoint β.boundVars (Formula.nu y β).freeVars := by
        rw [hβm.boundVars_eq_empty]; exact Finset.disjoint_empty_left _
      have hright_step : MuIS5Provable ((Formula.nu y β).imp (Formula.nu y α)) :=
        MuIS5Provable.nu_ind hwfα hnuβ_wf hvp.occursPos hdisj_β2
          (MuIS5Provable.imp_trans
            (MuIS5Provable.nu_fp hβm.isWf hβpos.occursPos hdisj_β0)
            (MuIS5Provable.biimp_mpr (hsubst y (Formula.nu y β) hnuβ_wf hnfa_y)))
      have hbiimp : MuIS5Provable ((Formula.nu y α).biimp (Formula.nu y α).collapseToModal) :=
        MuIS5Provable.biimp_trans (MuIS5Provable.biimp_intro hleft_step hright_step)
          (muIS5_nu_twoStep_collapse hβm hβocc hβpos)
      refine ⟨hbiimp, fun x θ _ hnfa_x ↦ ?_⟩
      have hxn : x ∉ (Formula.nu y α).freeVars := by
        change (Formula.fixOp .nu y α).HasNoFixAbove x at hnfa_x
        rw [Formula.hasNoFixAbove_fixOp] at hnfa_x
        rcases hnfa_x with rfl | hmem <;> simp [*]
      have hxnc : x ∉ (Formula.nu y α).collapseToModal.freeVars := fun hmem ↦
        hxn (Formula.freeVars_collapseToModal_subset (Formula.nu y α) hmem)
      rw [Formula.subst_of_not_mem_freeVars hxn, Formula.subst_of_not_mem_freeVars hxnc]
      exact hbiimp
  | mu y α ih =>
      intro hc had
      obtain ⟨hwfα, hcα, hsocc, hpath, hnfa_y⟩ := hc
      obtain ⟨hdisj_y, hadα⟩ := had
      have hposα : OccursPos y α :=
        hpath.elim Formula.DiaPathPos.occursPos Formula.OneModPathPos.occursPos
      obtain ⟨_, hsubst⟩ := ih hcα hadα
      let β := α.collapseToModal
      have hβm : β.IsModal := Formula.collapseToModal_isModal α
      have hβpath : β.DiaPathPos y ∨ β.OneModPathPos y :=
        hpath.elim (fun h ↦ Or.inl (h.collapseToModal hnfa_y))
          (fun h ↦ Or.inr (h.collapseToModal hnfa_y))
      have hβpos : OccursPos y β :=
        hβpath.elim Formula.DiaPathPos.occursPos Formula.OneModPathPos.occursPos
      have hβocc : β.SingleVarOcc y := hsocc.collapseToModal hnfa_y
      have hmu_wf : (Formula.mu y α).IsWf := ⟨hposα, hwfα⟩
      have hmuβ_wf : (Formula.mu y β).IsWf := ⟨hβpos, hβm.isWf⟩
      have hdisj_β1 : Disjoint β.boundVars (Formula.mu y α).freeVars := by
        rw [hβm.boundVars_eq_empty]; exact Finset.disjoint_empty_left _
      have hdisj_β2 : Disjoint α.boundVars (Formula.mu y β).freeVars :=
        Disjoint.mono_right
          (Finset.erase_subset_erase y (Formula.freeVars_collapseToModal_subset α))
          hdisj_y
      have hdisj_β0 : Disjoint β.boundVars (Formula.mu y β).freeVars := by
        rw [hβm.boundVars_eq_empty]; exact Finset.disjoint_empty_left _
      have hleft_step : MuIS5Provable ((Formula.mu y α).imp (Formula.mu y β)) :=
        MuIS5Provable.mu_ind hwfα hmuβ_wf hposα hdisj_β2
          (MuIS5Provable.imp_trans
            (MuIS5Provable.biimp_mp (hsubst y (Formula.mu y β) hmuβ_wf hnfa_y))
            (MuIS5Provable.mu_fp hβm.isWf hβpos hdisj_β0))
      have hright_step : MuIS5Provable ((Formula.mu y β).imp (Formula.mu y α)) :=
        MuIS5Provable.mu_ind hβm.isWf hmu_wf hβpos hdisj_β1
          (MuIS5Provable.imp_trans
            (MuIS5Provable.biimp_mpr (hsubst y (Formula.mu y α) hmu_wf hnfa_y))
            (MuIS5Provable.mu_fp hwfα hposα hdisj_y))
      have hbiimp : MuIS5Provable ((Formula.mu y α).biimp (Formula.mu y α).collapseToModal) :=
        MuIS5Provable.biimp_trans (MuIS5Provable.biimp_intro hleft_step hright_step)
          (muIS5_mu_twoStep_collapse hβm hβocc hβpath)
      refine ⟨hbiimp, fun x θ _ hnfa_x ↦ ?_⟩
      have hxn : x ∉ (Formula.mu y α).freeVars := by
        change (Formula.fixOp .mu y α).HasNoFixAbove x at hnfa_x
        rw [Formula.hasNoFixAbove_fixOp] at hnfa_x
        rcases hnfa_x with rfl | hmem <;> simp [*]
      have hxnc : x ∉ (Formula.mu y α).collapseToModal.freeVars := fun hmem ↦
        hxn (Formula.freeVars_collapseToModal_subset (Formula.mu y α) hmem)
      rw [Formula.subst_of_not_mem_freeVars hxn, Formula.subst_of_not_mem_freeVars hxnc]
      exact hbiimp

/-- Repaired syntactic modal collapse (unique-binders form): every collapsible formula with unique
bound variables is provably equivalent in $\mu\mathsf{IS5}$ to the modal formula
`φ.collapseToModal`. -/
theorem MuIS5Provable.collapsible_biimp_of_uniqueBinders {φ : Formula P V}
    (hc : φ.IsCollapsible) (hu : φ.UniqueBinders) :
    MuIS5Provable (φ.biimp φ.collapseToModal) :=
  (collapsible_biimp_aux φ hc hu.allFixDisjoint).1

/-- Repaired syntactic modal collapse (closed-formula form): every closed collapsible formula is
provably equivalent in $\mu\mathsf{IS5}$ to the closed modal formula `φ.collapseToModal`. -/
theorem MuIS5Provable.collapsible_biimp_of_isClosed {φ : Formula P V}
    (hc : φ.IsCollapsible) (hcl : φ.IsClosed) :
    MuIS5Provable (φ.biimp φ.collapseToModal) :=
  (collapsible_biimp_aux φ hc (hc.allFixDisjoint_of_isClosed hcl)).1

end RepairedCollapse

end Papers.arxiv_2308_16697

end
