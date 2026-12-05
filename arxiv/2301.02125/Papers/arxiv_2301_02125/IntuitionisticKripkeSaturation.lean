module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v1,
   https://arxiv.org/abs/2301.02125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02125.IntuitionisticRJPlus

import Mathlib.Tactic.FinCases

/-!
# World-Free Multiple-Conclusion Sequents and Finite Kripke Countermodel Saturation

Formalizes the world-free multiple-conclusion calculus `RJPlusFormProves` over `iplBotAlphabet`,
its structural admissibility (weakening, right/left inversions, right contraction, multiset-subset
transfer, and lifting to `RJPlusProves`), and finite subformula Kripke saturation yielding
completeness of `RJPlusFormProves` (and hence `RJ⁺` and `RJ`) against both `iplFrameSemantics` and
transitive Kripke preorder models across arbitrary universes without countability or nonemptiness
restrictions, supporting Section 6.4 of Alexander V. Gheorghiu and David J. Pym, *Defining Logical
Systems via Algebraic Constraints on Proofs* (`arXiv:2301.02125v1`).

## Main declarations

- World-free calculus over `iplBotAlphabet`: `RJPlusFormProves`, `RJPlusFormProves.weaken`,
  `RJPlusFormProves.inv_botR`, `RJPlusFormProves.inv_topL`, `RJPlusFormProves.inv_andR`,
  `RJPlusFormProves.inv_orR`, `RJPlusFormProves.contrR`, `RJPlusFormProves.of_subset`,
  `RJPlusFormProves.to_rjPlusProves`, `rjPlusProves_of_rjPlusFormProves`.
- Subformula closure and finite Kripke saturation: `exprSubformulas`, `self_mem_exprSubformulas`,
  `rjPlusFormProves_of_kripke_valid`, `rjPlusFormProves_of_iplFrameSemantics_valid`,
  `rjPlusFormProves_context_of_valid`.

## Source correspondence

- `main.tex` (Section 6.4, ,
  , and Kripke preorder discussion on lines 2165–2171):
  `RJPlusFormProves`, `rjPlusProves_of_rjPlusFormProves`, `rjPlusFormProves_of_kripke_valid`,
  `rjPlusFormProves_context_of_valid`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v w u'

/-! ### World-Free Multiple-Conclusion Calculus `RJPlusFormProves` -/

section RJPlusFormCalculus
variable {A : Type u} {V : Type w}

/-- World-free multiple-conclusion intuitionistic sequent calculus over `iplBotAlphabet A`
obtained by projecting single-world `RJ⁺` derivations to formula multisets. -/
inductive RJPlusFormProves :
    Multiset (PropExpr (iplBotAlphabet A)) → Multiset (PropExpr (iplBotAlphabet A)) → Prop
  /-- Left contraction. -/
  | cont {φ : PropExpr (iplBotAlphabet A)} {L R} :
      RJPlusFormProves (φ ::ₘ φ ::ₘ L) R → RJPlusFormProves (φ ::ₘ L) R
  /-- Identity axiom. -/
  | taut (φ : PropExpr (iplBotAlphabet A)) (L R) : RJPlusFormProves (φ ::ₘ L) (φ ::ₘ R)
  /-- Falsum-left axiom. -/
  | botL (L R) : RJPlusFormProves (iplBot ::ₘ L) R
  /-- Conjunction-left rule. -/
  | andL (φ ψ : PropExpr (iplBotAlphabet A)) {L R} :
      RJPlusFormProves (φ ::ₘ ψ ::ₘ L) R → RJPlusFormProves (iplBotAnd φ ψ ::ₘ L) R
  /-- Conjunction-right rule. -/
  | andR (φ ψ : PropExpr (iplBotAlphabet A)) {L R} :
      RJPlusFormProves L (φ ::ₘ R) → RJPlusFormProves L (ψ ::ₘ R) →
      RJPlusFormProves L (iplBotAnd φ ψ ::ₘ R)
  /-- Disjunction-left rule. -/
  | orL (φ ψ : PropExpr (iplBotAlphabet A)) {L R} :
      RJPlusFormProves (φ ::ₘ L) R → RJPlusFormProves (ψ ::ₘ L) R →
      RJPlusFormProves (iplBotOr φ ψ ::ₘ L) R
  /-- Disjunction-right rule. -/
  | orR (φ ψ : PropExpr (iplBotAlphabet A)) {L R} :
      RJPlusFormProves L (φ ::ₘ ψ ::ₘ R) → RJPlusFormProves L (iplBotOr φ ψ ::ₘ R)
  /-- Implication-left rule. -/
  | impL (φ ψ : PropExpr (iplBotAlphabet A)) {L R} :
      RJPlusFormProves L (φ ::ₘ R) → RJPlusFormProves (ψ ::ₘ L) R →
      RJPlusFormProves (iplBotImp φ ψ ::ₘ L) R
  /-- Single-succedent implication-right rule. -/
  | impR (φ ψ : PropExpr (iplBotAlphabet A)) {L R} :
      RJPlusFormProves (φ ::ₘ L) {ψ} → RJPlusFormProves L (iplBotImp φ ψ ::ₘ R)

/-- Simultaneous left and right weakening in `RJPlusFormProves`. -/
theorem RJPlusFormProves.weaken {L R : Multiset (PropExpr (iplBotAlphabet A))}
    (h : RJPlusFormProves L R) (L_ext R_ext : Multiset (PropExpr (iplBotAlphabet A))) :
    RJPlusFormProves (L + L_ext) (R + R_ext) := by
  induction h generalizing L_ext R_ext with
  | cont _ ih => simpa using RJPlusFormProves.cont (by simpa using ih L_ext R_ext)
  | taut φ _ _ => simpa using RJPlusFormProves.taut φ _ _
  | botL _ _ => simpa using RJPlusFormProves.botL _ _
  | andL φ ψ _ ih => simpa using RJPlusFormProves.andL φ ψ (by simpa using ih L_ext R_ext)
  | andR φ ψ _ _ ih₁ ih₂ =>
      simpa using RJPlusFormProves.andR φ ψ
        (by simpa using ih₁ L_ext R_ext) (by simpa using ih₂ L_ext R_ext)
  | orL φ ψ _ _ ih₁ ih₂ =>
      simpa using RJPlusFormProves.orL φ ψ
        (by simpa using ih₁ L_ext R_ext) (by simpa using ih₂ L_ext R_ext)
  | orR φ ψ _ ih => simpa using RJPlusFormProves.orR φ ψ (by simpa using ih L_ext R_ext)
  | impL φ ψ _ _ ih₁ ih₂ =>
      simpa using RJPlusFormProves.impL φ ψ
        (by simpa using ih₁ L_ext R_ext) (by simpa using ih₂ L_ext R_ext)
  | impR φ ψ _ ih =>
      simpa using RJPlusFormProves.impR φ ψ (by simpa using ih L_ext 0)

private theorem iplBotAnd_ne_bot (φ ψ : PropExpr (iplBotAlphabet A)) : iplBotAnd φ ψ ≠ iplBot := by
  intro h; nomatch h
private theorem iplBotOr_ne_bot (φ ψ : PropExpr (iplBotAlphabet A)) : iplBotOr φ ψ ≠ iplBot := by
  intro h; nomatch h
private theorem iplBotImp_ne_bot (φ ψ : PropExpr (iplBotAlphabet A)) : iplBotImp φ ψ ≠ iplBot := by
  intro h; nomatch h
private theorem iplBotAnd_ne_or (φ ψ α β : PropExpr (iplBotAlphabet A)) :
    iplBotAnd φ ψ ≠ iplBotOr α β := by intro h; nomatch h
private theorem iplBotAnd_ne_imp (φ ψ α β : PropExpr (iplBotAlphabet A)) :
    iplBotAnd φ ψ ≠ iplBotImp α β := by intro h; nomatch h
private theorem iplBotOr_ne_imp (φ ψ α β : PropExpr (iplBotAlphabet A)) :
    iplBotOr φ ψ ≠ iplBotImp α β := by intro h; nomatch h

private theorem cons_eq_cons_cases {α : Type*} {a b : α} {s t : Multiset α}
    (h : a ::ₘ s = b ::ₘ t) :
    (a = b ∧ s = t) ∨ (a ≠ b ∧ ∃ u, s = b ::ₘ u ∧ t = a ::ₘ u) := by
  classical
  by_cases hab : a = b
  · subst hab; exact Or.inl ⟨rfl, (Multiset.cons_inj_right a).mp h⟩
  · have hb : b ∈ a ::ₘ s := h ▸ Multiset.mem_cons_self b t
    have hbs : b ∈ s := (Multiset.mem_cons.mp hb).resolve_left (Ne.symm hab)
    rcases Multiset.exists_cons_of_mem hbs with ⟨u, rfl⟩
    rw [Multiset.cons_swap] at h
    exact Or.inr ⟨hab, u, rfl, ((Multiset.cons_inj_right b).mp h).symm⟩

private theorem cons_eq_dup_cases {α : Type*} {a χ : α} {R₁ R : Multiset α}
    (h : a ::ₘ R₁ = χ ::ₘ χ ::ₘ R) :
    (a = χ ∧ R₁ = χ ::ₘ R) ∨ (a ≠ χ ∧ ∃ u, R₁ = χ ::ₘ χ ::ₘ u ∧ R = a ::ₘ u) := by
  rcases cons_eq_cons_cases h with ⟨rfl, rfl⟩ | ⟨hne, v, rfl, h2⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases cons_eq_cons_cases h2 with ⟨hab, _⟩ | ⟨_, u, rfl, rfl⟩
    · exact False.elim (hne hab.symm)
    · exact Or.inr ⟨hne, u, rfl, rfl⟩

private theorem swap2_head {α : Type*} (x a b : α) (s : Multiset α) :
    x ::ₘ a ::ₘ b ::ₘ s = a ::ₘ b ::ₘ x ::ₘ s := by
  rw [Multiset.cons_swap x a, Multiset.cons_inj_right, Multiset.cons_swap]

private theorem swap2_2 {α : Type*} (x y a b : α) (s : Multiset α) :
    x ::ₘ y ::ₘ a ::ₘ b ::ₘ s = a ::ₘ b ::ₘ x ::ₘ y ::ₘ s := by
  rw [swap2_head y a b s, swap2_head x a b (y ::ₘ s)]

/-- Right inversion for `⊥`: `iplBot` can be deleted from the succedent of `RJPlusFormProves`. -/
theorem RJPlusFormProves.inv_botR {L R : Multiset (PropExpr (iplBotAlphabet A))}
    (h : RJPlusFormProves L (iplBot ::ₘ R)) : RJPlusFormProves L R := by
  have hgen : ∀ {L₀ R₀ : Multiset (PropExpr (iplBotAlphabet A))}, RJPlusFormProves L₀ R₀ →
      ∀ R', R₀ = iplBot ::ₘ R' → RJPlusFormProves L₀ R' := by
    intro L₀ R₀ hd; induction hd with
    | cont _ ih => exact fun R' he ↦ .cont (ih R' he)
    | taut φ L' R₁ =>
        intro R' he; rcases cons_eq_cons_cases he with ⟨rfl, _⟩ | ⟨_, u, rfl, rfl⟩
        · exact .botL L' R'
        · exact .taut φ L' u
    | botL L' _ => exact fun R' _ ↦ .botL L' R'
    | andL φ ψ _ ih => exact fun R' he ↦ .andL φ ψ (ih R' he)
    | andR φ ψ _ _ ih₁ ih₂ =>
        intro R' he; rcases cons_eq_cons_cases he with ⟨hab, _⟩ | ⟨_, u, rfl, rfl⟩
        · exact False.elim (iplBotAnd_ne_bot φ ψ hab)
        · exact .andR φ ψ (ih₁ (φ ::ₘ u) (Multiset.cons_swap _ _ _))
            (ih₂ (ψ ::ₘ u) (Multiset.cons_swap _ _ _))
    | orL φ ψ _ _ ih₁ ih₂ => exact fun R' he ↦ .orL φ ψ (ih₁ R' he) (ih₂ R' he)
    | orR φ ψ _ ih =>
        intro R' he; rcases cons_eq_cons_cases he with ⟨hab, _⟩ | ⟨_, u, rfl, rfl⟩
        · exact False.elim (iplBotOr_ne_bot φ ψ hab)
        · exact .orR φ ψ (ih (φ ::ₘ ψ ::ₘ u) (swap2_head iplBot φ ψ u).symm)
    | impL φ ψ _ _ ih₁ ih₂ =>
        intro R' he; subst he
        exact .impL φ ψ (ih₁ (φ ::ₘ R') (Multiset.cons_swap _ _ _)) (ih₂ R' rfl)
    | impR φ ψ hp _ =>
        intro R' he; rcases cons_eq_cons_cases he with ⟨hab, _⟩ | ⟨_, u, rfl, rfl⟩
        · exact False.elim (iplBotImp_ne_bot φ ψ hab)
        · exact .impR φ ψ hp
  exact hgen h R rfl

private theorem filter_ne_top_pos [DecidableEq (PropExpr (iplBotAlphabet A))]
    {φ : PropExpr (iplBotAlphabet A)} (L : Multiset (PropExpr (iplBotAlphabet A)))
    (h : φ ≠ iplBotTop) :
    (φ ::ₘ L).filter (· ≠ iplBotTop) = φ ::ₘ L.filter (· ≠ iplBotTop) :=
  Multiset.filter_cons_of_pos (p := (· ≠ iplBotTop)) L h

private theorem filter_ne_top_neg [DecidableEq (PropExpr (iplBotAlphabet A))]
    {φ : PropExpr (iplBotAlphabet A)} (L : Multiset (PropExpr (iplBotAlphabet A)))
    (h : ¬ φ ≠ iplBotTop) :
    (φ ::ₘ L).filter (· ≠ iplBotTop) = L.filter (· ≠ iplBotTop) :=
  Multiset.filter_cons_of_neg (p := (· ≠ iplBotTop)) L h

private theorem cons_or_weaken_topL [DecidableEq (PropExpr (iplBotAlphabet A))]
    {φ : PropExpr (iplBotAlphabet A)} {L R : Multiset (PropExpr (iplBotAlphabet A))}
    (h : RJPlusFormProves ((φ ::ₘ L).filter (· ≠ iplBotTop)) R) :
    RJPlusFormProves (φ ::ₘ L.filter (· ≠ iplBotTop)) R := by
  by_cases hne : φ ≠ iplBotTop
  · rwa [filter_ne_top_pos L hne] at h
  · rw [filter_ne_top_neg L hne] at h
    have hw := h.weaken {φ} 0
    rwa [add_comm, Multiset.singleton_add, Multiset.add_zero] at hw

private theorem filter_ne_topL [DecidableEq (PropExpr (iplBotAlphabet A))]
    {L R : Multiset (PropExpr (iplBotAlphabet A))} (h : RJPlusFormProves L R) :
    RJPlusFormProves (L.filter (· ≠ iplBotTop)) R := by
  induction h with
  | @cont φ L' R' _ ih =>
      by_cases hne : φ ≠ iplBotTop
      · rw [filter_ne_top_pos L' hne]
        rw [filter_ne_top_pos (φ ::ₘ L') hne, filter_ne_top_pos L' hne] at ih
        exact .cont ih
      · rw [filter_ne_top_neg L' hne]
        rwa [filter_ne_top_neg (φ ::ₘ L') hne, filter_ne_top_neg L' hne] at ih
  | taut φ L' R' =>
      by_cases hne : φ ≠ iplBotTop
      · rw [filter_ne_top_pos L' hne]; exact .taut φ _ _
      · rw [filter_ne_top_neg L' hne]
        push Not at hne; subst hne
        exact .impR iplBot iplBot (.taut iplBot _ 0)
  | botL L' R' =>
      have hne : (iplBot : PropExpr (iplBotAlphabet A)) ≠ iplBotTop :=
        (iplBotImp_ne_bot iplBot iplBot).symm
      rw [filter_ne_top_pos L' hne]
      exact .botL _ _
  | @andL φ ψ L' R' _ ih =>
      have hne : iplBotAnd φ ψ ≠ iplBotTop := iplBotAnd_ne_imp φ ψ iplBot iplBot
      rw [filter_ne_top_pos L' hne]
      have h1 := cons_or_weaken_topL ih
      by_cases hψ : ψ ≠ iplBotTop
      · rw [filter_ne_top_pos L' hψ] at h1
        exact .andL φ ψ h1
      · rw [filter_ne_top_neg L' hψ] at h1
        have hw := h1.weaken {ψ} 0
        rw [Multiset.cons_add, add_comm, Multiset.singleton_add, Multiset.add_zero] at hw
        exact .andL φ ψ hw
  | andR φ ψ _ _ ih₁ ih₂ => exact .andR φ ψ ih₁ ih₂
  | @orL φ ψ L' R' _ _ ih₁ ih₂ =>
      have hne : iplBotOr φ ψ ≠ iplBotTop := iplBotOr_ne_imp φ ψ iplBot iplBot
      rw [filter_ne_top_pos L' hne]
      exact .orL φ ψ (cons_or_weaken_topL ih₁) (cons_or_weaken_topL ih₂)
  | orR φ ψ _ ih => exact .orR φ ψ ih
  | @impL φ ψ L' R' _ _ ih₁ ih₂ =>
      by_cases hne : iplBotImp φ ψ ≠ iplBotTop
      · rw [filter_ne_top_pos L' hne]
        exact .impL φ ψ ih₁ (cons_or_weaken_topL ih₂)
      · rw [filter_ne_top_neg L' hne]
        push Not at hne
        change iplBotImp φ ψ = iplBotImp iplBot iplBot at hne
        rcases iplBotImp_inj.mp hne with ⟨rfl, rfl⟩
        exact ih₁.inv_botR
  | impR φ ψ _ ih => exact .impR φ ψ (cons_or_weaken_topL ih)

/-- Left inversion for `⊤ := ⊥ → ⊥`: `iplBotTop` can be deleted from the antecedent of
`RJPlusFormProves`. -/
theorem RJPlusFormProves.inv_topL {L R : Multiset (PropExpr (iplBotAlphabet A))}
    (h : RJPlusFormProves (iplBotTop ::ₘ L) R) : RJPlusFormProves L R := by
  classical
  have hf := filter_ne_topL h
  rw [filter_ne_top_neg L (not_not.mpr rfl)] at hf
  have hw := hf.weaken (L.filter fun x ↦ ¬ (x ≠ iplBotTop)) 0
  rwa [Multiset.filter_add_not, Multiset.add_zero] at hw

/-- Right inversion for conjunction in `RJPlusFormProves`. -/
theorem RJPlusFormProves.inv_andR {φ ψ : PropExpr (iplBotAlphabet A)}
    {L R : Multiset (PropExpr (iplBotAlphabet A))}
    (h : RJPlusFormProves L (iplBotAnd φ ψ ::ₘ R)) :
    RJPlusFormProves L (φ ::ₘ R) ∧ RJPlusFormProves L (ψ ::ₘ R) := by
  have hgen : ∀ {L₀ R₀ : Multiset (PropExpr (iplBotAlphabet A))}, RJPlusFormProves L₀ R₀ →
      ∀ R', R₀ = iplBotAnd φ ψ ::ₘ R' →
        RJPlusFormProves L₀ (φ ::ₘ R') ∧ RJPlusFormProves L₀ (ψ ::ₘ R') := by
    intro L₀ R₀ hd; induction hd with
    | cont _ ih =>
        exact fun R' he ↦ ⟨.cont (ih R' he).1, .cont (ih R' he).2⟩
    | taut χ L' R₁ =>
        intro R' he; rcases cons_eq_cons_cases he with ⟨rfl, _⟩ | ⟨_, u, rfl, rfl⟩
        · exact ⟨.andL φ ψ (.taut φ (ψ ::ₘ L') R'),
            .andL φ ψ (Multiset.cons_swap ψ φ L' ▸ .taut ψ (φ ::ₘ L') R')⟩
        · exact ⟨Multiset.cons_swap χ φ u ▸ .taut χ L' (φ ::ₘ u),
            Multiset.cons_swap χ ψ u ▸ .taut χ L' (ψ ::ₘ u)⟩
    | botL L' _ => exact fun R' _ ↦ ⟨.botL L' _, .botL L' _⟩
    | andL α β _ ih =>
        exact fun R' he ↦ ⟨.andL α β (ih R' he).1, .andL α β (ih R' he).2⟩
    | andR α β hp₁ hp₂ ih₁ ih₂ =>
        intro R' he; rcases cons_eq_cons_cases he with ⟨hab, rfl⟩ | ⟨_, u, rfl, rfl⟩
        · rcases iplBotAnd_inj.mp hab with ⟨rfl, rfl⟩; exact ⟨hp₁, hp₂⟩
        · have h1 := ih₁ (α ::ₘ u) (Multiset.cons_swap _ _ _)
          have h2 := ih₂ (β ::ₘ u) (Multiset.cons_swap _ _ _)
          exact ⟨Multiset.cons_swap (iplBotAnd α β) φ u ▸
              .andR α β (Multiset.cons_swap φ α u ▸ h1.1) (Multiset.cons_swap φ β u ▸ h2.1),
            Multiset.cons_swap (iplBotAnd α β) ψ u ▸
              .andR α β (Multiset.cons_swap ψ α u ▸ h1.2) (Multiset.cons_swap ψ β u ▸ h2.2)⟩
    | orL α β _ _ ih₁ ih₂ =>
        exact fun R' he ↦ ⟨.orL α β (ih₁ R' he).1 (ih₂ R' he).1,
          .orL α β (ih₁ R' he).2 (ih₂ R' he).2⟩
    | orR α β _ ih =>
        intro R' he; rcases cons_eq_cons_cases he with ⟨hab, _⟩ | ⟨_, u, rfl, rfl⟩
        · exact False.elim (iplBotAnd_ne_or φ ψ α β hab.symm)
        · have h12 := ih (α ::ₘ β ::ₘ u) (swap2_head (iplBotAnd φ ψ) α β u).symm
          exact ⟨Multiset.cons_swap (iplBotOr α β) φ u ▸ .orR α β (swap2_head φ α β u ▸ h12.1),
            Multiset.cons_swap (iplBotOr α β) ψ u ▸ .orR α β (swap2_head ψ α β u ▸ h12.2)⟩
    | impL α β _ _ ih₁ ih₂ =>
        intro R' he; subst he
        have h1 := ih₁ (α ::ₘ R') (Multiset.cons_swap _ _ _)
        have h2 := ih₂ R' rfl
        exact ⟨.impL α β (Multiset.cons_swap φ α R' ▸ h1.1) h2.1,
          .impL α β (Multiset.cons_swap ψ α R' ▸ h1.2) h2.2⟩
    | impR α β hp _ =>
        intro R' he; rcases cons_eq_cons_cases he with ⟨hab, _⟩ | ⟨_, u, rfl, rfl⟩
        · exact False.elim (iplBotAnd_ne_imp φ ψ α β hab.symm)
        · exact ⟨Multiset.cons_swap (iplBotImp α β) φ u ▸ .impR α β hp,
            Multiset.cons_swap (iplBotImp α β) ψ u ▸ .impR α β hp⟩
  exact hgen h R rfl

/-- Right inversion for disjunction in `RJPlusFormProves`. -/
theorem RJPlusFormProves.inv_orR {φ ψ : PropExpr (iplBotAlphabet A)}
    {L R : Multiset (PropExpr (iplBotAlphabet A))}
    (h : RJPlusFormProves L (iplBotOr φ ψ ::ₘ R)) :
    RJPlusFormProves L (φ ::ₘ ψ ::ₘ R) := by
  have hgen : ∀ {L₀ R₀ : Multiset (PropExpr (iplBotAlphabet A))}, RJPlusFormProves L₀ R₀ →
      ∀ R', R₀ = iplBotOr φ ψ ::ₘ R' → RJPlusFormProves L₀ (φ ::ₘ ψ ::ₘ R') := by
    intro L₀ R₀ hd; induction hd with
    | cont _ ih => exact fun R' he ↦ .cont (ih R' he)
    | taut χ L' R₁ =>
        intro R' he; rcases cons_eq_cons_cases he with ⟨rfl, _⟩ | ⟨_, u, rfl, rfl⟩
        · exact .orL φ ψ (.taut φ L' (ψ ::ₘ R'))
            (Multiset.cons_swap ψ φ R' ▸ .taut ψ L' (φ ::ₘ R'))
        · exact swap2_head χ φ ψ u ▸ .taut χ L' (φ ::ₘ ψ ::ₘ u)
    | botL L' _ => exact fun R' _ ↦ .botL L' _
    | andL α β _ ih => exact fun R' he ↦ .andL α β (ih R' he)
    | andR α β _ _ ih₁ ih₂ =>
        intro R' he; rcases cons_eq_cons_cases he with ⟨hab, _⟩ | ⟨_, u, rfl, rfl⟩
        · exact False.elim (iplBotAnd_ne_or α β φ ψ hab)
        · exact swap2_head (iplBotAnd α β) φ ψ u ▸
            .andR α β ((swap2_head α φ ψ u).symm ▸ ih₁ (α ::ₘ u) (Multiset.cons_swap _ _ _))
              ((swap2_head β φ ψ u).symm ▸ ih₂ (β ::ₘ u) (Multiset.cons_swap _ _ _))
    | orL α β _ _ ih₁ ih₂ => exact fun R' he ↦ .orL α β (ih₁ R' he) (ih₂ R' he)
    | orR α β hp ih =>
        intro R' he; rcases cons_eq_cons_cases he with ⟨hab, rfl⟩ | ⟨_, u, rfl, rfl⟩
        · rcases iplBotOr_inj.mp hab with ⟨rfl, rfl⟩; exact hp
        · have h1 := ih (α ::ₘ β ::ₘ u) (swap2_head (iplBotOr φ ψ) α β u).symm
          exact swap2_head (iplBotOr α β) φ ψ u ▸ .orR α β (swap2_2 φ ψ α β u ▸ h1)
    | impL α β _ _ ih₁ ih₂ =>
        intro R' he; subst he
        exact .impL α β ((swap2_head α φ ψ R').symm ▸ ih₁ (α ::ₘ R') (Multiset.cons_swap _ _ _))
          (ih₂ R' rfl)
    | impR α β hp _ =>
        intro R' he; rcases cons_eq_cons_cases he with ⟨hab, _⟩ | ⟨_, u, rfl, rfl⟩
        · exact False.elim (iplBotOr_ne_imp φ ψ α β hab.symm)
        · exact swap2_head (iplBotImp α β) φ ψ u ▸ .impR α β hp
  exact hgen h R rfl

private theorem contrR_atom (p : A) {L R : Multiset (PropExpr (iplBotAlphabet A))}
    (h : RJPlusFormProves L (.atom p ::ₘ .atom p ::ₘ R)) :
    RJPlusFormProves L (.atom p ::ₘ R) := by
  have hgen : ∀ {L₀ R₀ : Multiset (PropExpr (iplBotAlphabet A))}, RJPlusFormProves L₀ R₀ →
      ∀ R', R₀ = .atom p ::ₘ .atom p ::ₘ R' → RJPlusFormProves L₀ (.atom p ::ₘ R') := by
    intro L₀ R₀ hd; induction hd with
    | cont _ ih => exact fun R' he ↦ .cont (ih R' he)
    | taut χ L' R₁ =>
        intro R' he; rcases cons_eq_dup_cases he with ⟨rfl, rfl⟩ | ⟨_, u, rfl, rfl⟩
        · exact .taut (.atom p) L' R'
        · exact Multiset.cons_swap χ (.atom p) u ▸ .taut χ L' (.atom p ::ₘ u)
    | botL L' _ => exact fun R' _ ↦ .botL L' _
    | andL α β _ ih => exact fun R' he ↦ .andL α β (ih R' he)
    | andR α β _ _ ih₁ ih₂ =>
        intro R' he; rcases cons_eq_dup_cases he with ⟨hab, _⟩ | ⟨_, u, rfl, rfl⟩
        · nomatch hab
        · exact Multiset.cons_swap (iplBotAnd α β) (.atom p) u ▸
            .andR α β (Multiset.cons_swap (.atom p) α u ▸
                ih₁ (α ::ₘ u) (swap2_head α (.atom p) (.atom p) u))
              (Multiset.cons_swap (.atom p) β u ▸
                ih₂ (β ::ₘ u) (swap2_head β (.atom p) (.atom p) u))
    | orL α β _ _ ih₁ ih₂ => exact fun R' he ↦ .orL α β (ih₁ R' he) (ih₂ R' he)
    | orR α β _ ih =>
        intro R' he; rcases cons_eq_dup_cases he with ⟨hab, _⟩ | ⟨_, u, rfl, rfl⟩
        · nomatch hab
        · exact Multiset.cons_swap (iplBotOr α β) (.atom p) u ▸
            .orR α β (swap2_head (.atom p) α β u ▸
              ih (α ::ₘ β ::ₘ u) (swap2_2 α β (.atom p) (.atom p) u))
    | impL α β _ _ ih₁ ih₂ =>
        intro R' he; subst he
        exact .impL α β (Multiset.cons_swap (.atom p) α R' ▸
            ih₁ (α ::ₘ R') (swap2_head α (.atom p) (.atom p) R')) (ih₂ R' rfl)
    | impR α β hp _ =>
        intro R' he; rcases cons_eq_dup_cases he with ⟨hab, _⟩ | ⟨_, u, rfl, rfl⟩
        · nomatch hab
        · exact Multiset.cons_swap (iplBotImp α β) (.atom p) u ▸ .impR α β hp
  exact hgen h R rfl

private theorem contrR_imp (φ ψ : PropExpr (iplBotAlphabet A))
    {L R : Multiset (PropExpr (iplBotAlphabet A))}
    (h : RJPlusFormProves L (iplBotImp φ ψ ::ₘ iplBotImp φ ψ ::ₘ R)) :
    RJPlusFormProves L (iplBotImp φ ψ ::ₘ R) := by
  let χ₀ := iplBotImp φ ψ
  have hgen : ∀ {L₀ R₀ : Multiset (PropExpr (iplBotAlphabet A))}, RJPlusFormProves L₀ R₀ →
      ∀ R', R₀ = χ₀ ::ₘ χ₀ ::ₘ R' → RJPlusFormProves L₀ (χ₀ ::ₘ R') := by
    intro L₀ R₀ hd; induction hd with
    | cont _ ih => exact fun R' he ↦ .cont (ih R' he)
    | taut χ L' R₁ =>
        intro R' he; rcases cons_eq_dup_cases he with ⟨rfl, rfl⟩ | ⟨_, u, rfl, rfl⟩
        · exact .taut χ₀ L' R'
        · exact Multiset.cons_swap χ χ₀ u ▸ .taut χ L' (χ₀ ::ₘ u)
    | botL L' _ => exact fun R' _ ↦ .botL L' _
    | andL α β _ ih => exact fun R' he ↦ .andL α β (ih R' he)
    | andR α β _ _ ih₁ ih₂ =>
        intro R' he; rcases cons_eq_dup_cases he with ⟨hab, _⟩ | ⟨_, u, rfl, rfl⟩
        · exact False.elim (iplBotAnd_ne_imp α β φ ψ hab)
        · exact Multiset.cons_swap (iplBotAnd α β) χ₀ u ▸
            .andR α β (Multiset.cons_swap χ₀ α u ▸ ih₁ (α ::ₘ u) (swap2_head α χ₀ χ₀ u))
              (Multiset.cons_swap χ₀ β u ▸ ih₂ (β ::ₘ u) (swap2_head β χ₀ χ₀ u))
    | orL α β _ _ ih₁ ih₂ => exact fun R' he ↦ .orL α β (ih₁ R' he) (ih₂ R' he)
    | orR α β _ ih =>
        intro R' he; rcases cons_eq_dup_cases he with ⟨hab, _⟩ | ⟨_, u, rfl, rfl⟩
        · exact False.elim (iplBotOr_ne_imp α β φ ψ hab)
        · exact Multiset.cons_swap (iplBotOr α β) χ₀ u ▸
            .orR α β (swap2_head χ₀ α β u ▸ ih (α ::ₘ β ::ₘ u) (swap2_2 α β χ₀ χ₀ u))
    | impL α β _ _ ih₁ ih₂ =>
        intro R' he; subst he
        exact .impL α β (Multiset.cons_swap χ₀ α R' ▸ ih₁ (α ::ₘ R') (swap2_head α χ₀ χ₀ R'))
          (ih₂ R' rfl)
    | impR α β hp _ =>
        intro R' he; rcases cons_eq_dup_cases he with ⟨hab, rfl⟩ | ⟨_, u, rfl, rfl⟩
        · rcases iplBotImp_inj.mp hab with ⟨rfl, rfl⟩; exact .impR _ _ hp
        · exact Multiset.cons_swap (iplBotImp α β) χ₀ u ▸ .impR α β hp
  exact hgen h R rfl

/-- Admissibility of right contraction in `RJPlusFormProves`. -/
theorem RJPlusFormProves.contrR (χ : PropExpr (iplBotAlphabet A)) :
    ∀ {L R : Multiset (PropExpr (iplBotAlphabet A))},
      RJPlusFormProves L (χ ::ₘ χ ::ₘ R) → RJPlusFormProves L (χ ::ₘ R) := by
  induction χ with
  | atom p => exact fun h ↦ contrR_atom p h
  | op o args ih =>
      cases o with
      | bot =>
          have hbot : PropExpr.op (P := iplBotAlphabet A) IPLBotOp.bot args = iplBot :=
            congrArg (PropExpr.op (P := iplBotAlphabet A) IPLBotOp.bot)
              (funext fun i : Fin 0 ↦ i.elim0)
          rw [hbot]; intro L R h; exact h.inv_botR
      | and =>
          let φ := args ⟨0, Nat.zero_lt_two⟩
          let ψ := args ⟨1, Nat.one_lt_two⟩
          have hand : PropExpr.op (P := iplBotAlphabet A) IPLBotOp.and args = iplBotAnd φ ψ :=
            congrArg (PropExpr.op (P := iplBotAlphabet A) IPLBotOp.and)
              (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          rw [hand]; intro L R h
          rcases h.inv_andR with ⟨h₁, h₂⟩
          have h₁' := (Multiset.cons_swap φ (iplBotAnd φ ψ) R ▸ h₁).inv_andR.1
          have h₂' := (Multiset.cons_swap ψ (iplBotAnd φ ψ) R ▸ h₂).inv_andR.2
          exact .andR φ ψ (ih ⟨0, Nat.zero_lt_two⟩ h₁') (ih ⟨1, Nat.one_lt_two⟩ h₂')
      | or =>
          let φ := args ⟨0, Nat.zero_lt_two⟩
          let ψ := args ⟨1, Nat.one_lt_two⟩
          have hor : PropExpr.op (P := iplBotAlphabet A) IPLBotOp.or args = iplBotOr φ ψ :=
            congrArg (PropExpr.op (P := iplBotAlphabet A) IPLBotOp.or)
              (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          rw [hor]; intro L R h
          have h₁ := h.inv_orR
          have h₂ := (swap2_head (iplBotOr φ ψ) φ ψ R ▸ h₁).inv_orR
          have hswap₂ : φ ::ₘ ψ ::ₘ φ ::ₘ ψ ::ₘ R = φ ::ₘ φ ::ₘ ψ ::ₘ ψ ::ₘ R := by
            rw [Multiset.cons_inj_right, Multiset.cons_swap ψ φ]
          have h₃ := ih ⟨0, Nat.zero_lt_two⟩ (hswap₂ ▸ h₂)
          have h₄ := ih ⟨1, Nat.one_lt_two⟩ ((swap2_head φ ψ ψ R).symm ▸ h₃)
          exact .orR φ ψ (Multiset.cons_swap φ ψ R ▸ h₄)
      | imp =>
          let φ := args ⟨0, Nat.zero_lt_two⟩
          let ψ := args ⟨1, Nat.one_lt_two⟩
          have himp : PropExpr.op (P := iplBotAlphabet A) IPLBotOp.imp args = iplBotImp φ ψ :=
            congrArg (PropExpr.op (P := iplBotAlphabet A) IPLBotOp.imp)
              (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          rw [himp]; intro L R h; exact contrR_imp φ ψ h

/-- Support-inclusion transfer for `RJPlusFormProves`: if `M₁ ▷ M₂` is provable and every element
of `M₁` (resp. `M₂`) occurs in `L` (resp. `R`), then `L ▷ R` is provable. -/
theorem RJPlusFormProves.of_subset {M₁ M₂ L R : Multiset (PropExpr (iplBotAlphabet A))}
    (hL : ∀ ξ ∈ M₁, ξ ∈ L) (hR : ∀ η ∈ M₂, η ∈ R) (hp : RJPlusFormProves M₁ M₂) :
    RJPlusFormProves L R := by
  classical
  have hleft : ∀ {N₁ R₀ : Multiset (PropExpr (iplBotAlphabet A))},
      (∀ ξ ∈ N₁, ξ ∈ L) → RJPlusFormProves (N₁ + L) R₀ → RJPlusFormProves L R₀ := by
    intro N₁; induction N₁ using Multiset.induction_on with
    | empty => intro R₀ _ h; simpa using h
    | cons ξ N₁' ih =>
        intro R₀ hsub h
        rcases Multiset.exists_cons_of_mem (hsub ξ (Multiset.mem_cons_self _ _)) with ⟨K, hK⟩
        have heq : (ξ ::ₘ N₁') + L = ξ ::ₘ ξ ::ₘ (N₁' + K) := by
          rw [hK, Multiset.cons_add, Multiset.add_cons]
        have h1 : RJPlusFormProves (N₁' + L) R₀ := by
          have hc := RJPlusFormProves.cont (heq ▸ h)
          rwa [hK, Multiset.add_cons]
        exact ih (fun x hx ↦ hsub x (Multiset.mem_cons_of_mem hx)) h1
  have hright : ∀ {N₂ : Multiset (PropExpr (iplBotAlphabet A))},
      (∀ η ∈ N₂, η ∈ R) → RJPlusFormProves L (N₂ + R) → RJPlusFormProves L R := by
    intro N₂; induction N₂ using Multiset.induction_on with
    | empty => intro _ h; simpa using h
    | cons η N₂' ih =>
        intro hsub h
        rcases Multiset.exists_cons_of_mem (hsub η (Multiset.mem_cons_self _ _)) with ⟨K, hK⟩
        have heq : (η ::ₘ N₂') + R = η ::ₘ η ::ₘ (N₂' + K) := by
          rw [hK, Multiset.cons_add, Multiset.add_cons]
        have h1 : RJPlusFormProves L (N₂' + R) := by
          have hc := RJPlusFormProves.contrR η (heq ▸ h)
          rwa [hK, Multiset.add_cons]
        exact ih (fun x hx ↦ hsub x (Multiset.mem_cons_of_mem hx)) h1
  exact hright hR (hleft hL (hp.weaken L R))

/-- Lifting a world-free `RJPlusFormProves` derivation to world `x` in `RJPlusProves`. -/
theorem RJPlusFormProves.to_rjPlusProves (x : V) {L R : Multiset (PropExpr (iplBotAlphabet A))}
    (h : RJPlusFormProves L R) :
    RJPlusProves (L.map (iplSatForm x)) (R.map (iplSatForm x)) := by
  induction h with
  | cont _ ih => simpa using RJPlusProves.cont (by simpa using ih)
  | taut φ _ _ => simpa using RJPlusProves.taut (iplSatForm x φ) _ _
  | botL _ _ => simpa using RJPlusProves.botL x (RJPlusProves.bot _ _)
  | andL φ ψ _ ih => simpa using RJPlusProves.andL x φ ψ (by simpa using ih)
  | andR φ ψ _ _ ih₁ ih₂ =>
      simpa using RJPlusProves.andR x φ ψ (by simpa using ih₁) (by simpa using ih₂)
  | orL φ ψ _ _ ih₁ ih₂ =>
      simpa using RJPlusProves.orL x φ ψ (by simpa using ih₁) (by simpa using ih₂)
  | orR φ ψ _ ih => simpa using RJPlusProves.orR x φ ψ (by simpa using ih)
  | impL φ ψ _ _ ih₁ ih₂ =>
      simpa using RJPlusProves.impL x φ ψ (by simpa using ih₁) (by simpa using ih₂)
  | @impR φ ψ L' R' _ ih =>
      have hclean : IsSatCleanAt x (L'.map (iplSatForm x)) := by
        intro χ hχ _
        rcases Multiset.mem_map.mp hχ with ⟨ξ, _, rfl⟩
        exact ⟨.form ξ, rfl⟩
      simpa using RJPlusProves.impR x x φ ψ hclean (fun _ _ _ ↦ rfl) (by simpa using ih)

private theorem rjPlus_fold_commaL (w : V) {Γ : PropContext (iplBotAlphabet A)}
    (hΓ : IsBotCommaContext Γ) :
    ∀ {L' R' : Multiset (MetaFormula (iplFusionLang A) V)},
      RJPlusProves ((Multiset.ofList (botContextFormulas Γ)).map (iplSatForm w) + L') R' →
      RJPlusProves (iplSatCtx w Γ ::ₘ L') R' := by
  induction hΓ with
  | form φ =>
      intro L' R' h
      rw [botContextFormulas_form, Multiset.coe_singleton, Multiset.map_singleton,
        Multiset.singleton_add] at h
      exact h
  | @comma Γ₁ Γ₂ _ _ ih₁ ih₂ =>
      intro L' R' h
      rw [botContextFormulas_comma, ← Multiset.coe_add, Multiset.map_add, add_assoc] at h
      have h1 := ih₁ h
      have h1' : RJPlusProves ((Multiset.ofList (botContextFormulas Γ₂)).map (iplSatForm w) +
          (iplSatCtx w Γ₁ ::ₘ L')) R' := by
        have heq : iplSatCtx w Γ₁ ::ₘ
            ((Multiset.ofList (botContextFormulas Γ₂)).map (iplSatForm w) + L') =
            (Multiset.ofList (botContextFormulas Γ₂)).map (iplSatForm w) +
              (iplSatCtx w Γ₁ ::ₘ L') := by simp
        exact heq ▸ h1
      have h2 := ih₂ h1'
      exact .commaL w Γ₁ Γ₂ (Multiset.cons_swap (iplSatCtx w Γ₁) (iplSatCtx w Γ₂) L' ▸ h2)

private theorem rjPlus_fold_semiR (w : V) {Δ : PropContext (iplBotAlphabet A)}
    (hΔ : IsBotSemiContext Δ) :
    ∀ {L' R' : Multiset (MetaFormula (iplFusionLang A) V)},
      RJPlusProves L' ((Multiset.ofList (botContextFormulas Δ)).map (iplSatForm w) + R') →
      RJPlusProves L' (iplSatCtx w Δ ::ₘ R') := by
  induction hΔ with
  | form ψ =>
      intro L' R' h
      rw [botContextFormulas_form, Multiset.coe_singleton, Multiset.map_singleton,
        Multiset.singleton_add] at h
      exact h
  | @semi Δ₁ Δ₂ _ _ ih₁ ih₂ =>
      intro L' R' h
      rw [botContextFormulas_semi, ← Multiset.coe_add, Multiset.map_add, add_assoc] at h
      have h1 := ih₁ h
      have h1' : RJPlusProves L' ((Multiset.ofList (botContextFormulas Δ₂)).map (iplSatForm w) +
          (iplSatCtx w Δ₁ ::ₘ R')) := by
        have heq : iplSatCtx w Δ₁ ::ₘ
            ((Multiset.ofList (botContextFormulas Δ₂)).map (iplSatForm w) + R') =
            (Multiset.ofList (botContextFormulas Δ₂)).map (iplSatForm w) +
              (iplSatCtx w Δ₁ ::ₘ R') := by simp
        exact heq ▸ h1
      have h2 := ih₂ h1'
      exact .semiR w Δ₁ Δ₂ (Multiset.cons_swap (iplSatCtx w Δ₁) (iplSatCtx w Δ₂) R' ▸ h2)

/-- Lifting an object-level `RJPlusFormProves` proof on leaf formulas of `Γ` and `Δ` into a
context-level `RJPlusProves` proof of `{iplSatCtx w Γ} ▷ {iplSatCtx w Δ}`. -/
theorem rjPlusProves_of_rjPlusFormProves (w : V) {Γ Δ : PropContext (iplBotAlphabet A)}
    (hΓ : IsBotCommaContext Γ) (hΔ : IsBotSemiContext Δ)
    (h : RJPlusFormProves (Multiset.ofList (botContextFormulas Γ))
      (Multiset.ofList (botContextFormulas Δ))) :
    RJPlusProves {iplSatCtx w Γ} {iplSatCtx w Δ} := by
  have hp := h.to_rjPlusProves w
  have hp₁ := rjPlus_fold_commaL w hΓ (L' := 0) (by simpa using hp)
  exact rjPlus_fold_semiR w hΔ (R' := 0) (by simpa using hp₁)
end RJPlusFormCalculus

/-! ### Finite Subformula Kripke Countermodel Saturation -/

section KripkeSaturation
variable {A : Type u}

/-- List of all subformulas of an intuitionistic formula over `iplBotAlphabet A`. -/
def exprSubformulas : PropExpr (iplBotAlphabet A) → List (PropExpr (iplBotAlphabet A))
  | .atom p => [.atom p]
  | .op IPLBotOp.bot args => [.op IPLBotOp.bot args]
  | .op IPLBotOp.and args =>
      .op IPLBotOp.and args ::
        (exprSubformulas (args ⟨0, Nat.zero_lt_two⟩) ++
          exprSubformulas (args ⟨1, Nat.one_lt_two⟩))
  | .op IPLBotOp.or args =>
      .op IPLBotOp.or args ::
        (exprSubformulas (args ⟨0, Nat.zero_lt_two⟩) ++
          exprSubformulas (args ⟨1, Nat.one_lt_two⟩))
  | .op IPLBotOp.imp args =>
      .op IPLBotOp.imp args ::
        (exprSubformulas (args ⟨0, Nat.zero_lt_two⟩) ++
          exprSubformulas (args ⟨1, Nat.one_lt_two⟩))

/-- Every formula is a member of its own subformula list. -/
theorem self_mem_exprSubformulas (φ : PropExpr (iplBotAlphabet A)) :
    φ ∈ exprSubformulas φ := by
  cases φ with
  | atom _ => simp [exprSubformulas]
  | op o _ => cases o <;> simp [exprSubformulas]

private theorem subformulas_closed_op2 {o : IPLBotOp} {φ ψ χ : PropExpr (iplBotAlphabet A)}
    (ho : o = .and ∨ o = .or ∨ o = .imp)
    (hm : PropExpr.op (P := iplBotAlphabet A) o
      (fun i : Fin ((iplBotAlphabet A).opArity o) ↦ if i.val = 0 then φ else ψ) ∈
        exprSubformulas χ) :
    φ ∈ exprSubformulas χ ∧ ψ ∈ exprSubformulas χ := by
  induction χ with
  | atom q =>
      simp only [exprSubformulas, List.mem_singleton] at hm; nomatch hm
  | op o' args ih =>
      cases o' with
      | bot =>
          simp only [exprSubformulas, List.mem_singleton] at hm
          rcases ho with rfl | rfl | rfl <;> nomatch hm
      | and | or | imp =>
          simp only [exprSubformulas, List.mem_cons, List.mem_append] at hm
          rcases hm with heq | h0 | h1
          · injection heq with ho_eq hargs
            subst ho_eq
            have hfn := eq_of_heq hargs
            have hφ : φ = args ⟨0, Nat.zero_lt_two⟩ := congrFun hfn ⟨0, Nat.zero_lt_two⟩
            have hψ : ψ = args ⟨1, Nat.one_lt_two⟩ := congrFun hfn ⟨1, Nat.one_lt_two⟩
            subst hφ hψ
            exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (self_mem_exprSubformulas _)),
              List.mem_cons_of_mem _ (List.mem_append_right _ (self_mem_exprSubformulas _))⟩
          · rcases ih ⟨0, Nat.zero_lt_two⟩ h0 with ⟨ha, hb⟩
            exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ ha),
              List.mem_cons_of_mem _ (List.mem_append_left _ hb)⟩
          · rcases ih ⟨1, Nat.one_lt_two⟩ h1 with ⟨ha, hb⟩
            exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ ha),
              List.mem_cons_of_mem _ (List.mem_append_right _ hb)⟩

private def IsSubfClosed (U : Finset (PropExpr (iplBotAlphabet A))) : Prop :=
  (∀ φ ψ, iplBotAnd φ ψ ∈ U → φ ∈ U ∧ ψ ∈ U) ∧
  (∀ φ ψ, iplBotOr φ ψ ∈ U → φ ∈ U ∧ ψ ∈ U) ∧
  ∀ φ ψ, iplBotImp φ ψ ∈ U → φ ∈ U ∧ ψ ∈ U

private def IsLocalSat (L R : Finset (PropExpr (iplBotAlphabet A))) : Prop :=
  (∀ φ ψ, iplBotAnd φ ψ ∈ L → φ ∈ L ∧ ψ ∈ L) ∧
  (∀ φ ψ, iplBotAnd φ ψ ∈ R → φ ∈ R ∨ ψ ∈ R) ∧
  (∀ φ ψ, iplBotOr φ ψ ∈ L → φ ∈ L ∨ ψ ∈ L) ∧
  (∀ φ ψ, iplBotOr φ ψ ∈ R → φ ∈ R ∧ ψ ∈ R) ∧
  ∀ φ ψ, iplBotImp φ ψ ∈ L → φ ∈ R ∨ ψ ∈ L

private theorem mem_insert_or_mem [DecidableEq (PropExpr (iplBotAlphabet A))]
    {a : PropExpr (iplBotAlphabet A)} {S : Finset (PropExpr (iplBotAlphabet A))} :
    ∀ x ∈ (insert a S).val, x ∈ a ::ₘ S.val := by
  intro x hx
  rw [← Finset.mem_def, Finset.mem_insert] at hx
  rcases hx with rfl | hx
  · exact Multiset.mem_cons_self _ _
  · exact Multiset.mem_cons_of_mem hx

private theorem mem_insert2_or_mem [DecidableEq (PropExpr (iplBotAlphabet A))]
    {a b : PropExpr (iplBotAlphabet A)} {S : Finset (PropExpr (iplBotAlphabet A))} :
    ∀ x ∈ (insert a (insert b S)).val, x ∈ a ::ₘ b ::ₘ S.val := by
  intro x hx
  rw [← Finset.mem_def, Finset.mem_insert, Finset.mem_insert] at hx
  rcases hx with rfl | rfl | hx
  · exact Multiset.mem_cons_self _ _
  · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)

private theorem saturate_pair {U : Finset (PropExpr (iplBotAlphabet A))} (hU : IsSubfClosed U) :
    ∀ (n : ℕ) {L R : Finset (PropExpr (iplBotAlphabet A))},
      (U.card - L.card) + (U.card - R.card) ≤ n →
      L ⊆ U → R ⊆ U → ¬ RJPlusFormProves L.val R.val →
      ∃ L' R' : Finset (PropExpr (iplBotAlphabet A)),
        L ⊆ L' ∧ R ⊆ R' ∧ L' ⊆ U ∧ R' ⊆ U ∧
        IsLocalSat L' R' ∧ ¬ RJPlusFormProves L'.val R'.val := by
  classical
  intro n; induction n with
  | zero =>
      intro L R hmeas hLU hRU hnp
      by_cases hsat : IsLocalSat L R
      · exact ⟨L, R, Finset.Subset.refl L, Finset.Subset.refl R, hLU, hRU, hsat, hnp⟩
      · exfalso
        have hLU_eq : L = U := Finset.eq_of_subset_of_card_le hLU (by omega)
        have hRU_eq : R = U := Finset.eq_of_subset_of_card_le hRU (by omega)
        subst hLU_eq hRU_eq
        exact hsat ⟨fun φ ψ h ↦ hU.1 φ ψ h, fun φ ψ h ↦ Or.inl (hU.1 φ ψ h).1,
          fun φ ψ h ↦ Or.inl (hU.2.1 φ ψ h).1, fun φ ψ h ↦ hU.2.1 φ ψ h,
          fun φ ψ h ↦ Or.inl (hU.2.2 φ ψ h).1⟩
  | succ m ih =>
      intro L R hmeas hLU hRU hnp
      by_cases hsat : IsLocalSat L R
      · exact ⟨L, R, Finset.Subset.refl L, Finset.Subset.refl R, hLU, hRU, hsat, hnp⟩
      · simp only [IsLocalSat, not_and_or, not_forall, not_or] at hsat
        have card_lt_L : ∀ {L₁ : Finset (PropExpr (iplBotAlphabet A))},
            L ⊂ L₁ → L₁ ⊆ U → (U.card - L₁.card) + (U.card - R.card) ≤ m := by
          intro L₁ hss h₁U
          have hlt := Finset.card_lt_card hss
          have hle := Finset.card_le_card h₁U
          omega
        have card_lt_R : ∀ {R₁ : Finset (PropExpr (iplBotAlphabet A))},
            R ⊂ R₁ → R₁ ⊆ U → (U.card - L.card) + (U.card - R₁.card) ≤ m := by
          intro R₁ hss h₁U
          have hlt := Finset.card_lt_card hss
          have hle := Finset.card_le_card h₁U
          omega
        rcases hsat with ⟨φ, ψ, hin, hn⟩ | ⟨φ, ψ, hin, hnφ, hnψ⟩ |
            ⟨φ, ψ, hin, hnφ, hnψ⟩ | ⟨φ, ψ, hin, hn⟩ | ⟨φ, ψ, hin, hnφ, hnψ⟩
        · rcases hU.1 φ ψ (hLU hin) with ⟨hφU, hψU⟩
          let L₁ := insert φ (insert ψ L)
          have hsub : L ⊆ L₁ := (Finset.subset_insert ψ L).trans (Finset.subset_insert φ _)
          have hss : L ⊂ L₁ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e ↦
            (not_and_or.mpr hn) ⟨e ▸ Finset.mem_insert_self φ _,
              e ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ψ L)⟩⟩
          have h₁U : L₁ ⊆ U := Finset.insert_subset_iff.mpr
            ⟨hφU, Finset.insert_subset_iff.mpr ⟨hψU, hLU⟩⟩
          have hnp₁ : ¬ RJPlusFormProves L₁.val R.val := fun hp ↦ hnp <|
            RJPlusFormProves.of_subset
              (fun ξ hξ ↦ (Multiset.mem_cons.mp hξ).elim (· ▸ hin) id) (fun _ h ↦ h)
              (.andL φ ψ (RJPlusFormProves.of_subset mem_insert2_or_mem (fun _ h ↦ h) hp))
          rcases ih (card_lt_L hss h₁U) h₁U hRU hnp₁ with ⟨L', R', h₁, h₂, h₃, h₄, h₅, h₆⟩
          exact ⟨L', R', hsub.trans h₁, h₂, h₃, h₄, h₅, h₆⟩
        · rcases hU.1 φ ψ (hRU hin) with ⟨hφU, hψU⟩
          by_cases hpφ : RJPlusFormProves L.val (insert φ R).val
          · have hnpψ : ¬ RJPlusFormProves L.val (insert ψ R).val := fun hpψ ↦ hnp <|
              RJPlusFormProves.of_subset (fun _ h ↦ h)
                (fun η hη ↦ (Multiset.mem_cons.mp hη).elim (· ▸ hin) id)
                (.andR φ ψ
                  (RJPlusFormProves.of_subset (fun _ h ↦ h) mem_insert_or_mem hpφ)
                  (RJPlusFormProves.of_subset (fun _ h ↦ h) mem_insert_or_mem hpψ))
            have hss : R ⊂ insert ψ R := Finset.ssubset_insert hnψ
            have h₁U : insert ψ R ⊆ U := Finset.insert_subset_iff.mpr ⟨hψU, hRU⟩
            rcases ih (card_lt_R hss h₁U) hLU h₁U hnpψ with ⟨L', R', h₁, h₂, h₃, h₄, h₅, h₆⟩
            exact ⟨L', R', h₁, (Finset.subset_insert ψ R).trans h₂, h₃, h₄, h₅, h₆⟩
          · have hss : R ⊂ insert φ R := Finset.ssubset_insert hnφ
            have h₁U : insert φ R ⊆ U := Finset.insert_subset_iff.mpr ⟨hφU, hRU⟩
            rcases ih (card_lt_R hss h₁U) hLU h₁U hpφ with ⟨L', R', h₁, h₂, h₃, h₄, h₅, h₆⟩
            exact ⟨L', R', h₁, (Finset.subset_insert φ R).trans h₂, h₃, h₄, h₅, h₆⟩
        · rcases hU.2.1 φ ψ (hLU hin) with ⟨hφU, hψU⟩
          by_cases hpφ : RJPlusFormProves (insert φ L).val R.val
          · have hnpψ : ¬ RJPlusFormProves (insert ψ L).val R.val := fun hpψ ↦ hnp <|
              RJPlusFormProves.of_subset
                (fun ξ hξ ↦ (Multiset.mem_cons.mp hξ).elim (· ▸ hin) id) (fun _ h ↦ h)
                (.orL φ ψ
                  (RJPlusFormProves.of_subset mem_insert_or_mem (fun _ h ↦ h) hpφ)
                  (RJPlusFormProves.of_subset mem_insert_or_mem (fun _ h ↦ h) hpψ))
            have hss : L ⊂ insert ψ L := Finset.ssubset_insert hnψ
            have h₁U : insert ψ L ⊆ U := Finset.insert_subset_iff.mpr ⟨hψU, hLU⟩
            rcases ih (card_lt_L hss h₁U) h₁U hRU hnpψ with ⟨L', R', h₁, h₂, h₃, h₄, h₅, h₆⟩
            exact ⟨L', R', (Finset.subset_insert ψ L).trans h₁, h₂, h₃, h₄, h₅, h₆⟩
          · have hss : L ⊂ insert φ L := Finset.ssubset_insert hnφ
            have h₁U : insert φ L ⊆ U := Finset.insert_subset_iff.mpr ⟨hφU, hLU⟩
            rcases ih (card_lt_L hss h₁U) h₁U hRU hpφ with ⟨L', R', h₁, h₂, h₃, h₄, h₅, h₆⟩
            exact ⟨L', R', (Finset.subset_insert φ L).trans h₁, h₂, h₃, h₄, h₅, h₆⟩
        · rcases hU.2.1 φ ψ (hRU hin) with ⟨hφU, hψU⟩
          let R₁ := insert φ (insert ψ R)
          have hsub : R ⊆ R₁ := (Finset.subset_insert ψ R).trans (Finset.subset_insert φ _)
          have hss : R ⊂ R₁ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e ↦
            (not_and_or.mpr hn) ⟨e ▸ Finset.mem_insert_self φ _,
              e ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ψ R)⟩⟩
          have h₁U : R₁ ⊆ U := Finset.insert_subset_iff.mpr
            ⟨hφU, Finset.insert_subset_iff.mpr ⟨hψU, hRU⟩⟩
          have hnp₁ : ¬ RJPlusFormProves L.val R₁.val := fun hp ↦ hnp <|
            RJPlusFormProves.of_subset (fun _ h ↦ h)
              (fun η hη ↦ (Multiset.mem_cons.mp hη).elim (· ▸ hin) id)
              (.orR φ ψ (RJPlusFormProves.of_subset (fun _ h ↦ h) mem_insert2_or_mem hp))
          rcases ih (card_lt_R hss h₁U) hLU h₁U hnp₁ with ⟨L', R', h₁, h₂, h₃, h₄, h₅, h₆⟩
          exact ⟨L', R', h₁, hsub.trans h₂, h₃, h₄, h₅, h₆⟩
        · rcases hU.2.2 φ ψ (hLU hin) with ⟨hφU, hψU⟩
          by_cases hpφ : RJPlusFormProves L.val (insert φ R).val
          · have hnpψ : ¬ RJPlusFormProves (insert ψ L).val R.val := fun hpψ ↦ hnp <|
              RJPlusFormProves.of_subset
                (fun ξ hξ ↦ (Multiset.mem_cons.mp hξ).elim (· ▸ hin) id) (fun _ h ↦ h)
                (.impL φ ψ
                  (RJPlusFormProves.of_subset (fun _ h ↦ h) mem_insert_or_mem hpφ)
                  (RJPlusFormProves.of_subset mem_insert_or_mem (fun _ h ↦ h) hpψ))
            have hss : L ⊂ insert ψ L := Finset.ssubset_insert hnψ
            have h₁U : insert ψ L ⊆ U := Finset.insert_subset_iff.mpr ⟨hψU, hLU⟩
            rcases ih (card_lt_L hss h₁U) h₁U hRU hnpψ with ⟨L', R', h₁, h₂, h₃, h₄, h₅, h₆⟩
            exact ⟨L', R', (Finset.subset_insert ψ L).trans h₁, h₂, h₃, h₄, h₅, h₆⟩
          · have hss : R ⊂ insert φ R := Finset.ssubset_insert hnφ
            have h₁U : insert φ R ⊆ U := Finset.insert_subset_iff.mpr ⟨hφU, hRU⟩
            rcases ih (card_lt_R hss h₁U) hLU h₁U hpφ with ⟨L', R', h₁, h₂, h₃, h₄, h₅, h₆⟩
            exact ⟨L', R', h₁, (Finset.subset_insert φ R).trans h₂, h₃, h₄, h₅, h₆⟩

private abbrev SatWorld (U : Finset (PropExpr (iplBotAlphabet A))) :=
  { p : Finset (PropExpr (iplBotAlphabet A)) × Finset (PropExpr (iplBotAlphabet A)) //
      p.1 ⊆ U ∧ p.2 ⊆ U ∧ IsLocalSat p.1 p.2 ∧ ¬ RJPlusFormProves p.1.val p.2.val }

@[reducible]
private def satPreModel (U : Finset (PropExpr (iplBotAlphabet A))) :
    PreModel.{u, 0, 0, u} [2] (iplBotAlphabet A) where
  frame :=
    { World := SatWorld U
      rel := fun ⟨0, _⟩ ↦ { f | (f ⟨0, Nat.zero_lt_two⟩).1.1 ⊆ (f ⟨1, Nat.one_lt_two⟩).1.1 } }
  assign p := { w : SatWorld U | PropExpr.atom p ∈ w.1.1 }

private theorem satPreModel_isKripke (U : Finset (PropExpr (iplBotAlphabet A))) :
    IsKripkeIntuitionisticModel (satPreModel U) :=
  ⟨fun w ↦ Finset.Subset.refl w.1.1,
    fun _ _ _ h₁ h₂ ↦ Finset.Subset.trans h₁ h₂,
    fun _ _ _ hwv hp ↦ hwv hp⟩

private theorem satPreModel_truth {U : Finset (PropExpr (iplBotAlphabet A))} (hU : IsSubfClosed U)
    (χ : PropExpr (iplBotAlphabet A)) (hχU : χ ∈ U) (w : SatWorld U) :
    (χ ∈ w.1.1 → iplExprSat (satPreModel U) w χ) ∧
      (χ ∈ w.1.2 → ¬ iplExprSat (satPreModel U) w χ) := by
  classical
  induction χ generalizing w with
  | atom p =>
      refine ⟨fun hp ↦ hp, fun hpR hpL ↦ w.2.2.2.2 ?_⟩
      exact RJPlusFormProves.of_subset
        (fun ξ hξ ↦ (Multiset.mem_singleton.mp hξ) ▸ hpL)
        (fun η hη ↦ (Multiset.mem_singleton.mp hη) ▸ hpR)
        (.taut (.atom p) 0 0)
  | op o args ih =>
      cases o with
      | bot =>
          have hbot : PropExpr.op (P := iplBotAlphabet A) IPLBotOp.bot args = iplBot :=
            congrArg (PropExpr.op (P := iplBotAlphabet A) IPLBotOp.bot)
              (funext fun i : Fin 0 ↦ i.elim0)
          rw [hbot]
          refine ⟨fun hbL ↦ False.elim (w.2.2.2.2 ?_), fun _ hb ↦ hb⟩
          exact RJPlusFormProves.of_subset
            (fun ξ hξ ↦ (Multiset.mem_singleton.mp hξ) ▸ hbL)
            (fun _ h ↦ False.elim (Multiset.notMem_zero _ h))
            (.botL 0 0)
      | and =>
          let φ := args ⟨0, Nat.zero_lt_two⟩
          let ψ := args ⟨1, Nat.one_lt_two⟩
          have hand : PropExpr.op (P := iplBotAlphabet A) IPLBotOp.and args = iplBotAnd φ ψ :=
            congrArg (PropExpr.op (P := iplBotAlphabet A) IPLBotOp.and)
              (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          rw [hand] at hχU ⊢
          rcases hU.1 φ ψ hχU with ⟨hφU, hψU⟩
          refine ⟨fun hL ↦ ?_, fun hR hsat ↦ ?_⟩
          · rcases w.2.2.2.1.1 φ ψ hL with ⟨hφL, hψL⟩
            exact ⟨(ih ⟨0, Nat.zero_lt_two⟩ hφU w).1 hφL, (ih ⟨1, Nat.one_lt_two⟩ hψU w).1 hψL⟩
          · rcases w.2.2.2.1.2.1 φ ψ hR with hφR | hψR
            · exact (ih ⟨0, Nat.zero_lt_two⟩ hφU w).2 hφR hsat.1
            · exact (ih ⟨1, Nat.one_lt_two⟩ hψU w).2 hψR hsat.2
      | or =>
          let φ := args ⟨0, Nat.zero_lt_two⟩
          let ψ := args ⟨1, Nat.one_lt_two⟩
          have hor : PropExpr.op (P := iplBotAlphabet A) IPLBotOp.or args = iplBotOr φ ψ :=
            congrArg (PropExpr.op (P := iplBotAlphabet A) IPLBotOp.or)
              (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          rw [hor] at hχU ⊢
          rcases hU.2.1 φ ψ hχU with ⟨hφU, hψU⟩
          refine ⟨fun hL ↦ ?_, fun hR hsat ↦ ?_⟩
          · rcases w.2.2.2.1.2.2.1 φ ψ hL with hφL | hψL
            · exact Or.inl ((ih ⟨0, Nat.zero_lt_two⟩ hφU w).1 hφL)
            · exact Or.inr ((ih ⟨1, Nat.one_lt_two⟩ hψU w).1 hψL)
          · rcases w.2.2.2.1.2.2.2.1 φ ψ hR with ⟨hφR, hψR⟩
            exact hsat.elim ((ih ⟨0, Nat.zero_lt_two⟩ hφU w).2 hφR)
              ((ih ⟨1, Nat.one_lt_two⟩ hψU w).2 hψR)
      | imp =>
          let φ := args ⟨0, Nat.zero_lt_two⟩
          let ψ := args ⟨1, Nat.one_lt_two⟩
          have himp : PropExpr.op (P := iplBotAlphabet A) IPLBotOp.imp args = iplBotImp φ ψ :=
            congrArg (PropExpr.op (P := iplBotAlphabet A) IPLBotOp.imp)
              (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          rw [himp] at hχU ⊢
          rcases hU.2.2 φ ψ hχU with ⟨hφU, hψU⟩
          refine ⟨fun hL u hwu hφu ↦ ?_, fun hR hsat ↦ ?_⟩
          · have hLu : iplBotImp φ ψ ∈ u.1.1 := hwu hL
            rcases u.2.2.2.1.2.2.2.2 φ ψ hLu with hφR | hψL
            · exact False.elim ((ih ⟨0, Nat.zero_lt_two⟩ hφU u).2 hφR hφu)
            · exact (ih ⟨1, Nat.one_lt_two⟩ hψU u).1 hψL
          · have h₁U : insert φ w.1.1 ⊆ U := Finset.insert_subset_iff.mpr ⟨hφU, w.2.1⟩
            have h₂U : ({ψ} : Finset _) ⊆ U := Finset.singleton_subset_iff.mpr hψU
            have hnp : ¬ RJPlusFormProves (insert φ w.1.1).val ({ψ} : Finset _).val := fun hp ↦
              w.2.2.2.2 <| RJPlusFormProves.of_subset (fun _ h ↦ h)
                (fun η hη ↦ (Multiset.mem_singleton.mp hη) ▸ hR)
                (.impR φ ψ (RJPlusFormProves.of_subset mem_insert_or_mem
                  (fun η hη ↦ by simpa using hη) hp))
            rcases saturate_pair hU (U.card + U.card) (by omega) h₁U h₂U hnp with
              ⟨L', R', hsubL, hsubR, hL'U, hR'U, hloc, hnp'⟩
            let u : SatWorld U := ⟨(L', R'), hL'U, hR'U, hloc, hnp'⟩
            have hwu : modalAcc (satPreModel U) w u :=
              (Finset.subset_insert φ w.1.1).trans hsubL
            have hφu : iplExprSat (satPreModel U) u φ :=
              (ih ⟨0, Nat.zero_lt_two⟩ hφU u).1 (hsubL (Finset.mem_insert_self φ w.1.1))
            have hnψu : ¬ iplExprSat (satPreModel U) u ψ :=
              (ih ⟨1, Nat.one_lt_two⟩ hψU u).2 (hsubR (Finset.mem_singleton_self ψ))
            exact hnψu (hsat u hwu hφu)

@[reducible]
private def transportPreModel {W : Type u'} (K : PreModel.{u, 0, 0, u} [2] (iplBotAlphabet A))
    (e : W ≃ K.frame.World) : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A) where
  frame :=
    { World := W
      rel := fun ⟨0, h0⟩ ↦ {f | (fun i ↦ e (f i)) ∈ K.frame.rel ⟨0, h0⟩} }
  assign p := { w : W | e w ∈ K.assign p }

private theorem transportPreModel_modalAcc {W : Type u'}
    (K : PreModel.{u, 0, 0, u} [2] (iplBotAlphabet A)) (e : W ≃ K.frame.World) (w u : W) :
    modalAcc (transportPreModel K e) w u ↔ modalAcc K (e w) (e u) := by
  have h : (fun i : Fin 2 ↦ e (if i.val = 0 then w else u)) =
      (fun i : Fin 2 ↦ if i.val = 0 then e w else e u) := by
    ext i; fin_cases i <;> rfl
  change (fun i : Fin 2 ↦ e (if i.val = 0 then w else u)) ∈ K.frame.rel ⟨0, by decide⟩ ↔
    (fun i : Fin 2 ↦ if i.val = 0 then e w else e u) ∈ K.frame.rel ⟨0, by decide⟩
  rw [h]

private theorem transportPreModel_isKripke {W : Type u'}
    {K : PreModel.{u, 0, 0, u} [2] (iplBotAlphabet A)} (hK : IsKripkeIntuitionisticModel K)
    (e : W ≃ K.frame.World) : IsKripkeIntuitionisticModel (transportPreModel K e) :=
  ⟨fun w ↦ (transportPreModel_modalAcc K e w w).mpr (hK.1 (e w)),
    fun w u v h₁ h₂ ↦ (transportPreModel_modalAcc K e w v).mpr
      (hK.2.1 (e w) (e u) (e v) ((transportPreModel_modalAcc K e w u).mp h₁)
        ((transportPreModel_modalAcc K e u v).mp h₂)),
    fun w v p hwv hp ↦ hK.2.2 (e w) (e v) p ((transportPreModel_modalAcc K e w v).mp hwv) hp⟩

private theorem transportPreModel_exprSat_iff {W : Type u'}
    (K : PreModel.{u, 0, 0, u} [2] (iplBotAlphabet A)) (e : W ≃ K.frame.World)
    (w : W) (φ : PropExpr (iplBotAlphabet A)) :
    iplExprSat (transportPreModel K e) w φ ↔ iplExprSat K (e w) φ := by
  induction φ generalizing w with
  | atom _ => exact Iff.rfl
  | op o _ ih =>
      cases o with
      | bot => exact Iff.rfl
      | and => exact and_congr (ih ⟨0, Nat.zero_lt_two⟩ w) (ih ⟨1, Nat.one_lt_two⟩ w)
      | or => exact or_congr (ih ⟨0, Nat.zero_lt_two⟩ w) (ih ⟨1, Nat.one_lt_two⟩ w)
      | imp =>
          refine ⟨fun h u' hacc hφ ↦ ?_, fun h u hacc hφ ↦ ?_⟩
          · have h1 := h (e.symm u')
              ((transportPreModel_modalAcc K e w (e.symm u')).mpr (by simpa using hacc))
              ((ih ⟨0, Nat.zero_lt_two⟩ (e.symm u')).mpr (by simpa using hφ))
            simpa using (ih ⟨1, Nat.one_lt_two⟩ (e.symm u')).mp h1
          · exact (ih ⟨1, Nat.one_lt_two⟩ u).mpr
              (h (e u) ((transportPreModel_modalAcc K e w u).mp hacc)
                ((ih ⟨0, Nat.zero_lt_two⟩ u).mp hφ))

/-- Completeness of `RJPlusFormProves` with respect to transitive Kripke intuitionistic models in
an arbitrary world universe `u'`. -/
theorem rjPlusFormProves_of_kripke_valid {L R : Multiset (PropExpr (iplBotAlphabet A))}
    (hval : ∀ M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A),
      IsKripkeIntuitionisticModel M → ∀ w : M.frame.World,
        (∀ φ ∈ L, iplExprSat M w φ) → ∃ ψ ∈ R, iplExprSat M w ψ) :
    RJPlusFormProves L R := by
  classical
  by_contra hnp
  let subM : Multiset (PropExpr (iplBotAlphabet A)) :=
    (L + R).bind fun χ ↦ Multiset.ofList (exprSubformulas χ)
  let U : Finset (PropExpr (iplBotAlphabet A)) := subM.toFinset
  have hU : IsSubfClosed U := by
    have hcl : ∀ {o : IPLBotOp}, (o = .and ∨ o = .or ∨ o = .imp) →
        ∀ φ ψ, PropExpr.op (P := iplBotAlphabet A) o
          (fun i ↦ if i.val = 0 then φ else ψ) ∈ U → φ ∈ U ∧ ψ ∈ U := by
      intro o ho φ ψ hm
      rw [Multiset.mem_toFinset, Multiset.mem_bind] at hm
      rcases hm with ⟨χ, hχ, hsub⟩
      rcases subformulas_closed_op2 ho hsub with ⟨hφ, hψ⟩
      exact ⟨Multiset.mem_toFinset.mpr (Multiset.mem_bind.mpr ⟨χ, hχ, hφ⟩),
        Multiset.mem_toFinset.mpr (Multiset.mem_bind.mpr ⟨χ, hχ, hψ⟩)⟩
    exact ⟨hcl (Or.inl rfl), hcl (Or.inr (Or.inl rfl)), hcl (Or.inr (Or.inr rfl))⟩
  let L₀ : Finset (PropExpr (iplBotAlphabet A)) := L.toFinset
  let R₀ : Finset (PropExpr (iplBotAlphabet A)) := R.toFinset
  have hL₀U : L₀ ⊆ U := fun φ hφ ↦ Multiset.mem_toFinset.mpr (Multiset.mem_bind.mpr
    ⟨φ, Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp hφ)),
      self_mem_exprSubformulas φ⟩)
  have hR₀U : R₀ ⊆ U := fun ψ hψ ↦ Multiset.mem_toFinset.mpr (Multiset.mem_bind.mpr
    ⟨ψ, Multiset.mem_add.mpr (Or.inr (Multiset.mem_toFinset.mp hψ)),
      self_mem_exprSubformulas ψ⟩)
  have hnp₀ : ¬ RJPlusFormProves L₀.val R₀.val := fun hp ↦ hnp <|
    RJPlusFormProves.of_subset
      (fun ξ hξ ↦ Multiset.mem_toFinset.mp hξ)
      (fun η hη ↦ Multiset.mem_toFinset.mp hη) hp
  rcases saturate_pair hU (U.card + U.card) (by omega) hL₀U hR₀U hnp₀ with
    ⟨L', R', hsubL, hsubR, hL'U, hR'U, hloc, hnp'⟩
  let w₀ : SatWorld U := ⟨(L', R'), hL'U, hR'U, hloc, hnp'⟩
  have hfin : Finite (SatWorld U) := by
    let emb : SatWorld U → ↥(U.powerset ×ˢ U.powerset) := fun w ↦
      ⟨w.1, Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr w.2.1,
        Finset.mem_powerset.mpr w.2.2.1⟩⟩
    exact Finite.of_injective emb fun w₁ w₂ heq ↦
      Subtype.ext (congrArg (Subtype.val : ↥(U.powerset ×ˢ U.powerset) → _) heq)
  obtain ⟨n, ⟨e_fin⟩⟩ := Finite.exists_equiv_fin (SatWorld U)
  let e : ULift.{u'} (Fin n) ≃ SatWorld U := Equiv.ulift.trans e_fin.symm
  let M := transportPreModel.{u, u'} (satPreModel U) e
  have hMK : IsKripkeIntuitionisticModel M :=
    transportPreModel_isKripke (satPreModel_isKripke U) e
  have hsatL : ∀ φ ∈ L, iplExprSat M (e.symm w₀) φ := fun φ hφ ↦ by
    rw [transportPreModel_exprSat_iff, Equiv.apply_symm_apply]
    have hφL₀ : φ ∈ L₀ := Multiset.mem_toFinset.mpr hφ
    exact (satPreModel_truth hU φ (hL₀U hφL₀) w₀).1 (hsubL hφL₀)
  rcases hval M hMK (e.symm w₀) hsatL with ⟨ψ, hψR, hsatψ⟩
  rw [transportPreModel_exprSat_iff, Equiv.apply_symm_apply] at hsatψ
  have hψR₀ : ψ ∈ R₀ := Multiset.mem_toFinset.mpr hψR
  exact (satPreModel_truth hU ψ (hR₀U hψR₀) w₀).2 (hsubR hψR₀) hsatψ

/-- Completeness of `RJPlusFormProves` against `iplFrameSemantics` in any world universe `u'`. -/
theorem rjPlusFormProves_of_iplFrameSemantics_valid
    {L R : Multiset (PropExpr (iplBotAlphabet A))}
    (hval : ∀ M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A),
      IsIntuitionisticModel M → ∀ w : M.frame.World,
        (∀ φ ∈ L, iplExprSat M w φ) → ∃ ψ ∈ R, iplExprSat M w ψ) :
    RJPlusFormProves L R :=
  rjPlusFormProves_of_kripke_valid fun M hK ↦ hval M hK.to_isIntuitionisticModel

/-- Context-level completeness of `RJPlusFormProves` on comma/semicolon contexts valid in
`iplFrameSemantics.{u, u'} A`. -/
theorem rjPlusFormProves_context_of_valid {Γ Δ : PropContext (iplBotAlphabet A)}
    (hΓ : IsBotCommaContext Γ) (hΔ : IsBotSemiContext Δ)
    (hval : (iplFrameSemantics.{u, u'} A).Valid Γ Δ) :
    RJPlusFormProves (Multiset.ofList (botContextFormulas Γ))
      (Multiset.ofList (botContextFormulas Δ)) := by
  refine rjPlusFormProves_of_iplFrameSemantics_valid.{u, u'} fun M hM w hL ↦ ?_
  have hsatΓ : iplContextSat M w Γ :=
    (hΓ.sat_iff).mpr fun φ hφ ↦ hL φ (Multiset.mem_coe.mpr hφ)
  have hsatΔ : iplContextSat M w Δ := (iplFrameSemantics_valid_iff Γ Δ).mp hval M hM w hsatΓ
  rcases (hΔ.sat_iff).mp hsatΔ with ⟨ψ, hψ, hs⟩
  exact ⟨ψ, Multiset.mem_coe.mpr hψ, hs⟩
end KripkeSaturation

end Papers.arxiv_2301_02125
