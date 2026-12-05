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

public import Papers.arxiv_2301_02125.IntuitionisticLJ

/-!
# Multiple-Conclusion Intuitionistic Sequent Calculus `LJ⁺`

Formalization of the multiple-conclusion intuitionistic sequent calculus `LJ⁺` and its
soundness and completeness with respect to Gentzen's single-conclusion calculus `LJ` from
Section 6.2 of Gheorghiu and Pym, *Defining Logical Systems via Algebraic Constraints on Proofs*
(`arXiv:2301.02125v1`).

## Main declarations

- Multiple-conclusion calculus `LJ⁺`: `LJPlusProves`, `LJPlusRule`, `ljPlusCalculus`,
  `seqProves_ljPlusCalculus_iff`.
- Disjunctive succedent folding and equivalence with `LJ`: `semiToOr`,
  `ljPlusProves_to_ljProves_semiToOr`, `ljProves_to_ljPlusProves`,
  `ljProves_iff_ljPlusProves`, `ljProves_iff_ljPlusProves_succedent`.
- Counterexample witness for Figure 11 `→_R`: `LJPlusLitImpRProves`,
  `ljPlusLitImpR_not_complete_for_lj`.

## Source correspondence

- `main.tex` (, Figure 11
  , Proposition 6.10 ): `LJPlusProves`, `LJPlusRule`,
  `ljPlusCalculus`, `seqProves_ljPlusCalculus_iff`, `semiToOr`, `ljPlusProves_to_ljProves_semiToOr`,
  `ljProves_to_ljPlusProves`, `ljProves_iff_ljPlusProves`.

## Formalization Notes

- In Figure 11, the premise of `→_R` is typeset with `;` instead of `,`
  (`Γ ; φ ▷ ψ` in place of `Γ , φ ▷ ψ`), which prevents deriving the `LJ`-provable sequent
  `p ▷ q → (p ∧ q)` (`ljPlusLitImpR_not_complete_for_lj`). Using `,` in `LJPlusProves.impR` and
  `LJPlusRule.impR` recovers Dummett's multiple-conclusion calculus and yields Proposition 6.10
  under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u

/-! ### Multiple-Conclusion Sequent Calculus `LJ⁺` -/

/-- Provability in the multiple-conclusion intuitionistic sequent calculus `LJ⁺` with `,` in the
premise antecedent of `→_R`. -/
inductive LJPlusProves {A : Type u} :
    PropContext (iplAlphabet A) → PropContext (iplAlphabet A) → Prop where
  | ax (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusProves (iplComma (.form φ) Γ) (iplSemi Δ (.form φ))
  | wL (φ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusProves Γ Δ → LJPlusProves (iplComma (.form φ) Γ) Δ
  | wR (φ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusProves Γ Δ → LJPlusProves Γ (iplSemi Δ (.form φ))
  | cL (φ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusProves (iplComma (.form φ) (iplComma (.form φ) Γ)) Δ →
        LJPlusProves (iplComma (.form φ) Γ) Δ
  | exch {Γ Γ' Δ Δ' : PropContext (iplAlphabet A)} :
      IPLContextEquiv Γ Γ' → IPLContextEquiv Δ Δ' →
        LJPlusProves Γ' Δ' → LJPlusProves Γ Δ
  | negL (φ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusProves Γ (iplSemi Δ (.form φ)) → LJPlusProves (iplComma (.form (iplNeg φ)) Γ) Δ
  | negR (φ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusProves (iplComma (.form φ) Γ) iplEmpty → LJPlusProves Γ (iplSemi Δ (.form (iplNeg φ)))
  | andL (φ ψ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusProves (iplComma (.form φ) (iplComma (.form ψ) Γ)) Δ →
        LJPlusProves (iplComma (.form (iplAnd φ ψ)) Γ) Δ
  | andR (φ ψ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusProves Γ (iplSemi Δ (.form φ)) → LJPlusProves Γ (iplSemi Δ (.form ψ)) →
        LJPlusProves Γ (iplSemi Δ (.form (iplAnd φ ψ)))
  | orL (φ ψ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusProves (iplComma (.form φ) Γ) Δ → LJPlusProves (iplComma (.form ψ) Γ) Δ →
        LJPlusProves (iplComma (.form (iplOr φ ψ)) Γ) Δ
  | orR (φ ψ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusProves Γ (iplSemi (.form φ) (iplSemi (.form ψ) Δ)) →
        LJPlusProves Γ (iplSemi (.form (iplOr φ ψ)) Δ)
  | impL (φ ψ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusProves Γ (iplSemi Δ (.form φ)) → LJPlusProves (iplComma (.form ψ) Γ) Δ →
        LJPlusProves (iplComma (.form (iplImp φ ψ)) Γ) Δ
  | impR (φ ψ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusProves (iplComma Γ (.form φ)) (.form ψ) →
        LJPlusProves Γ (iplSemi (.form (iplImp φ ψ)) Δ)

/-- Rule relation of `LJ⁺` on `PropSequent (iplAlphabet A)`. -/
inductive LJPlusRule (A : Type u) : SeqRule (PropSequent (iplAlphabet A)) where
  | ax (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusRule A (iplComma (.form φ) Γ, iplSemi Δ (.form φ)) []
  | wL (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusRule A (iplComma (.form φ) Γ, Δ) [(Γ, Δ)]
  | wR (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusRule A (Γ, iplSemi Δ (.form φ)) [(Γ, Δ)]
  | cL (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusRule A (iplComma (.form φ) Γ, Δ)
        [(iplComma (.form φ) (iplComma (.form φ) Γ), Δ)]
  | exch (Γ Γ' Δ Δ' : PropContext (iplAlphabet A))
      (hΓ : IPLContextEquiv Γ Γ') (hΔ : IPLContextEquiv Δ Δ') :
      LJPlusRule A (Γ, Δ) [(Γ', Δ')]
  | negL (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusRule A (iplComma (.form (iplNeg φ)) Γ, Δ) [(Γ, iplSemi Δ (.form φ))]
  | negR (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusRule A (Γ, iplSemi Δ (.form (iplNeg φ))) [(iplComma (.form φ) Γ, iplEmpty)]
  | andL (φ ψ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusRule A (iplComma (.form (iplAnd φ ψ)) Γ, Δ)
        [(iplComma (.form φ) (iplComma (.form ψ) Γ), Δ)]
  | andR (φ ψ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusRule A (Γ, iplSemi Δ (.form (iplAnd φ ψ)))
        [(Γ, iplSemi Δ (.form φ)), (Γ, iplSemi Δ (.form ψ))]
  | orL (φ ψ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusRule A (iplComma (.form (iplOr φ ψ)) Γ, Δ)
        [(iplComma (.form φ) Γ, Δ), (iplComma (.form ψ) Γ, Δ)]
  | orR (φ ψ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusRule A (Γ, iplSemi (.form (iplOr φ ψ)) Δ)
        [(Γ, iplSemi (.form φ) (iplSemi (.form ψ) Δ))]
  | impL (φ ψ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusRule A (iplComma (.form (iplImp φ ψ)) Γ, Δ)
        [(Γ, iplSemi Δ (.form φ)), (iplComma (.form ψ) Γ, Δ)]
  | impR (φ ψ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusRule A (Γ, iplSemi (.form (iplImp φ ψ)) Δ)
        [(iplComma Γ (.form φ), .form ψ)]

/-- Multiple-conclusion calculus `LJ⁺` packaged as a `SeqCalculus`. -/
def ljPlusCalculus (A : Type u) [Nonempty A] : SeqCalculus (PropSequent (iplAlphabet A)) where
  rules := {LJPlusRule A}
  hasAxiom :=
    let p := Classical.arbitrary A
    ⟨LJPlusRule A, rfl, ⟨(iplComma (.form (.atom p)) iplEmpty,
      iplSemi iplEmpty (.form (.atom p))), .ax (.atom p) iplEmpty iplEmpty⟩⟩

@[simp, grind =] theorem ljPlusCalculus_rules (A : Type u) [Nonempty A] :
    (ljPlusCalculus A).rules = {LJPlusRule A} := rfl

private theorem seqTree_single_root_p {S : Type*} {ts : List (SeqTree S)} {p : S}
    (hm : ts.map SeqTree.root = [p]) : ∃ t₁, ts = [t₁] ∧ t₁.root = p := by
  rcases ts with _ | ⟨t₁, _ | _⟩
  · cases hm
  · injection hm with h1; exact ⟨t₁, rfl, h1⟩
  · injection hm with _ h2; cases h2

private theorem seqTree_pair_root_p {S : Type*} {ts : List (SeqTree S)} {p₁ p₂ : S}
    (hm : ts.map SeqTree.root = [p₁, p₂]) :
    ∃ t₁ t₂, ts = [t₁, t₂] ∧ t₁.root = p₁ ∧ t₂.root = p₂ := by
  rcases ts with _ | ⟨t₁, _ | ⟨t₂, _ | _⟩⟩
  · cases hm
  · injection hm with _ h2; cases h2
  · injection hm with h1 h2; injection h2 with h21; exact ⟨t₁, t₂, rfl, h1, h21⟩
  · injection hm with _ h2; injection h2 with _ h3; cases h3

private theorem isSeqProof_step0_p {S : Type*} {L : SeqCalculus S} {r : SeqRule S}
    (hr : r ∈ L.rules) {s : S} (happ : r s []) : SeqProves L s :=
  ⟨.node s [], rfl, .step r hr happ (fun _ h => absurd h List.not_mem_nil)⟩

private theorem isSeqProof_step1_p {S : Type*} {L : SeqCalculus S} {r : SeqRule S}
    (hr : r ∈ L.rules) {s p₁ : S} (happ : r s [p₁]) (h₁ : SeqProves L p₁) : SeqProves L s := by
  rcases h₁ with ⟨t₁, hr₁, hp₁⟩
  refine ⟨.node s [t₁], rfl, .step r hr ?_ ?_⟩
  · simpa only [List.map_cons, List.map_nil, hr₁] using happ
  · intro t ht; rcases List.mem_singleton.mp ht with rfl; exact hp₁

private theorem isSeqProof_step2_p {S : Type*} {L : SeqCalculus S} {r : SeqRule S}
    (hr : r ∈ L.rules) {s p₁ p₂ : S} (happ : r s [p₁, p₂])
    (h₁ : SeqProves L p₁) (h₂ : SeqProves L p₂) : SeqProves L s := by
  rcases h₁ with ⟨t₁, hr₁, hp₁⟩; rcases h₂ with ⟨t₂, hr₂, hp₂⟩
  refine ⟨.node s [t₁, t₂], rfl, .step r hr ?_ ?_⟩
  · simpa only [List.map_cons, List.map_nil, hr₁, hr₂] using happ
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hp₁
    · rcases List.mem_singleton.mp ht' with rfl; exact hp₂

/-- Tree-based provability in `ljPlusCalculus A` coincides with `LJPlusProves`. -/
theorem seqProves_ljPlusCalculus_iff {A : Type u} [Nonempty A]
    (Γ Δ : PropContext (iplAlphabet A)) :
    SeqProves (ljPlusCalculus A) (Γ, Δ) ↔ LJPlusProves Γ Δ := by
  constructor
  · rintro ⟨t, hroot, hproof⟩
    have hrec : ∀ t', IsSeqProof (ljPlusCalculus A) t' → LJPlusProves t'.root.1 t'.root.2 := by
      intro t' hp
      induction hp with
      | @step s ts r hr happ _ ih =>
          rw [ljPlusCalculus, Set.mem_singleton_iff] at hr; subst hr
          have h1 {p : PropSequent (iplAlphabet A)} (hm : ts.map SeqTree.root = [p]) :
              LJPlusProves p.1 p.2 := by
            rcases seqTree_single_root_p hm with ⟨t₁, rfl, hr₁⟩
            exact hr₁ ▸ ih t₁ (List.mem_singleton.mpr rfl)
          have h2 {p₁ p₂ : PropSequent (iplAlphabet A)} (hm : ts.map SeqTree.root = [p₁, p₂]) :
              LJPlusProves p₁.1 p₁.2 ∧ LJPlusProves p₂.1 p₂.2 := by
            rcases seqTree_pair_root_p hm with ⟨t₁, t₂, rfl, hr₁, hr₂⟩
            exact ⟨hr₁ ▸ ih t₁ (List.mem_cons_self ..),
              hr₂ ▸ ih t₂ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))⟩
          generalize hm : ts.map SeqTree.root = ps at happ
          cases happ with
          | ax φ Γ₀ Δ₀ => exact .ax φ Γ₀ Δ₀
          | wL φ _ _ => exact .wL φ (h1 hm)
          | wR φ _ _ => exact .wR φ (h1 hm)
          | cL φ _ _ => exact .cL φ (h1 hm)
          | exch _ _ _ _ hΓ hΔ => exact .exch hΓ hΔ (h1 hm)
          | negL φ _ _ => exact .negL φ (h1 hm)
          | negR φ _ _ => exact .negR φ (h1 hm)
          | andL φ ψ _ _ => exact .andL φ ψ (h1 hm)
          | andR φ ψ _ _ => exact .andR φ ψ (h2 hm).1 (h2 hm).2
          | orL φ ψ _ _ => exact .orL φ ψ (h2 hm).1 (h2 hm).2
          | orR φ ψ _ _ => exact .orR φ ψ (h1 hm)
          | impL φ ψ _ _ => exact .impL φ ψ (h2 hm).1 (h2 hm).2
          | impR φ ψ _ _ => exact .impR φ ψ (h1 hm)
    have h := hrec t hproof; rwa [hroot] at h
  · intro hp
    have hm : LJPlusRule A ∈ (ljPlusCalculus A).rules := Set.mem_singleton _
    induction hp with
    | ax φ Γ₀ Δ₀ => exact isSeqProof_step0_p hm (.ax φ Γ₀ Δ₀)
    | wL φ _ ih => exact isSeqProof_step1_p hm (.wL φ _ _) ih
    | wR φ _ ih => exact isSeqProof_step1_p hm (.wR φ _ _) ih
    | cL φ _ ih => exact isSeqProof_step1_p hm (.cL φ _ _) ih
    | exch hΓ hΔ _ ih => exact isSeqProof_step1_p hm (.exch _ _ _ _ hΓ hΔ) ih
    | negL φ _ ih => exact isSeqProof_step1_p hm (.negL φ _ _) ih
    | negR φ _ ih => exact isSeqProof_step1_p hm (.negR φ _ _) ih
    | andL φ ψ _ ih => exact isSeqProof_step1_p hm (.andL φ ψ _ _) ih
    | andR φ ψ _ _ ih₁ ih₂ => exact isSeqProof_step2_p hm (.andR φ ψ _ _) ih₁ ih₂
    | orL φ ψ _ _ ih₁ ih₂ => exact isSeqProof_step2_p hm (.orL φ ψ _ _) ih₁ ih₂
    | orR φ ψ _ ih => exact isSeqProof_step1_p hm (.orR φ ψ _ _) ih
    | impL φ ψ _ _ ih₁ ih₂ => exact isSeqProof_step2_p hm (.impL φ ψ _ _) ih₁ ih₂
    | impR φ ψ _ ih => exact isSeqProof_step1_p hm (.impR φ ψ _ _) ih

/-! ### Disjunctive Succedent Folding and Equivalence with `LJ` -/

/-- Disjunctive folding of a `J`-context into an `LJ` succedent (`∅` if empty, or the
disjunction of all formulas occurring in the context). -/
def semiToOr {A : Type u} : PropContext (iplAlphabet A) → PropContext (iplAlphabet A)
  | .form φ => .form φ
  | .ctor .empty _ => iplEmpty
  | .ctor .comma args =>
      match semiToOr (args ⟨0, Nat.zero_lt_two⟩), semiToOr (args ⟨1, Nat.one_lt_two⟩) with
      | .form φ, .form ψ => .form (iplOr φ ψ)
      | .form φ, _ => .form φ
      | _, .form ψ => .form ψ
      | _, _ => iplEmpty
  | .ctor .semi args =>
      match semiToOr (args ⟨0, Nat.zero_lt_two⟩), semiToOr (args ⟨1, Nat.one_lt_two⟩) with
      | .form φ, .form ψ => .form (iplOr φ ψ)
      | .form φ, _ => .form φ
      | _, .form ψ => .form ψ
      | _, _ => iplEmpty

private def combineOr {A : Type u} :
    PropContext (iplAlphabet A) → PropContext (iplAlphabet A) → PropContext (iplAlphabet A)
  | .form φ, .form ψ => .form (iplOr φ ψ)
  | .form φ, _ => .form φ
  | _, .form ψ => .form ψ
  | _, _ => iplEmpty

@[simp] theorem semiToOr_form {A : Type u} (φ : PropExpr (iplAlphabet A)) :
    semiToOr (.form φ) = .form φ := rfl
@[simp] theorem semiToOr_empty {A : Type u} :
    semiToOr (iplEmpty (A := A)) = iplEmpty := rfl

private theorem semiToOr_isLJSuccedent {A : Type u} (Δ : PropContext (iplAlphabet A)) :
    IsLJSuccedent (semiToOr Δ) := by
  induction Δ with
  | form φ => exact isLJSuccedent_form φ
  | ctor c args _ =>
      cases c with
      | empty => exact isLJSuccedent_empty
      | comma | semi =>
          change IsLJSuccedent (combineOr (semiToOr (args ⟨0, Nat.zero_lt_two⟩))
            (semiToOr (args ⟨1, Nat.one_lt_two⟩)))
          cases semiToOr (args ⟨0, Nat.zero_lt_two⟩) <;>
            cases semiToOr (args ⟨1, Nat.one_lt_two⟩) <;> simp [combineOr]

private theorem combineOr_isLJSuccedent {A : Type u} {d₁ d₂ : PropContext (iplAlphabet A)}
    (hd₁ : IsLJSuccedent d₁) (hd₂ : IsLJSuccedent d₂) : IsLJSuccedent (combineOr d₁ d₂) := by
  rcases hd₁ with ⟨φ, rfl⟩ | rfl <;> rcases hd₂ with ⟨ψ, rfl⟩ | rfl
  · exact isLJSuccedent_form _
  · exact isLJSuccedent_form _
  · exact isLJSuccedent_form _
  · exact isLJSuccedent_empty

private theorem ljProves_combine_left {A : Type u} {Γ d₁ d₂ : PropContext (iplAlphabet A)}
    (hd₁ : IsLJSuccedent d₁) (hd₂ : IsLJSuccedent d₂) (h : LJProves Γ d₁) :
    LJProves Γ (combineOr d₁ d₂) := by
  rcases hd₁ with ⟨φ, rfl⟩ | rfl <;> rcases hd₂ with ⟨ψ, rfl⟩ | rfl <;> simp only [combineOr]
  · exact .orR1 φ ψ h
  · exact h
  · exact .wR ψ h
  · exact h

private theorem ljProves_combine_right {A : Type u} {Γ d₁ d₂ : PropContext (iplAlphabet A)}
    (hd₁ : IsLJSuccedent d₁) (hd₂ : IsLJSuccedent d₂) (h : LJProves Γ d₂) :
    LJProves Γ (combineOr d₁ d₂) := by
  rcases hd₁ with ⟨φ, rfl⟩ | rfl <;> rcases hd₂ with ⟨ψ, rfl⟩ | rfl <;> simp only [combineOr]
  · exact .orR2 φ ψ h
  · exact .wR φ h
  · exact h
  · exact h

private theorem ljProves_combine_elim {A : Type u} {Γ d₁ d₂ Θ : PropContext (iplAlphabet A)}
    (hd₁ : IsLJSuccedent d₁) (hd₂ : IsLJSuccedent d₂) (hΘ : IsLJSuccedent Θ)
    (h : LJProves Γ (combineOr d₁ d₂))
    (hl : ∀ φ, d₁ = .form φ → LJProves (iplComma (.form φ) Γ) Θ)
    (hr : ∀ ψ, d₂ = .form ψ → LJProves (iplComma (.form ψ) Γ) Θ) :
    LJProves Γ Θ := by
  rcases hd₁ with ⟨φ, rfl⟩ | rfl <;> rcases hd₂ with ⟨ψ, rfl⟩ | rfl <;>
    simp only [combineOr] at h
  · exact h.cut_same (.orL φ ψ hΘ (hl φ rfl) (hr ψ rfl))
  · exact h.cut_same (hl φ rfl)
  · exact h.cut_same (hr ψ rfl)
  · exact h.weaken_empty_succedent hΘ

private def LJSuccEquiv {A : Type u} (d₁ d₂ : PropContext (iplAlphabet A)) : Prop :=
  IsLJSuccedent d₁ ∧ IsLJSuccedent d₂ ∧
    ∀ Γ, (LJProves Γ d₁ → LJProves Γ d₂) ∧ (LJProves Γ d₂ → LJProves Γ d₁)

private theorem ljSuccEquiv_refl {A : Type u} {d : PropContext (iplAlphabet A)}
    (hd : IsLJSuccedent d) : LJSuccEquiv d d := ⟨hd, hd, fun _ => ⟨id, id⟩⟩

private theorem ljSuccEquiv_symm {A : Type u} {d₁ d₂ : PropContext (iplAlphabet A)}
    (h : LJSuccEquiv d₁ d₂) : LJSuccEquiv d₂ d₁ :=
  ⟨h.2.1, h.1, fun Γ => ⟨(h.2.2 Γ).2, (h.2.2 Γ).1⟩⟩

private theorem ljSuccEquiv_trans {A : Type u} {d₁ d₂ d₃ : PropContext (iplAlphabet A)}
    (h₁ : LJSuccEquiv d₁ d₂) (h₂ : LJSuccEquiv d₂ d₃) : LJSuccEquiv d₁ d₃ :=
  ⟨h₁.1, h₂.2.1, fun Γ => ⟨(h₂.2.2 Γ).1 ∘ (h₁.2.2 Γ).1, (h₁.2.2 Γ).2 ∘ (h₂.2.2 Γ).2⟩⟩

private theorem ljSuccEquiv_combine_congr {A : Type u}
    {a₁ a₂ b₁ b₂ : PropContext (iplAlphabet A)}
    (ha : LJSuccEquiv a₁ a₂) (hb : LJSuccEquiv b₁ b₂) :
    LJSuccEquiv (combineOr a₁ b₁) (combineOr a₂ b₂) := by
  refine ⟨combineOr_isLJSuccedent ha.1 hb.1, combineOr_isLJSuccedent ha.2.1 hb.2.1, fun Γ => ?_⟩
  have step : ∀ {x₁ x₂ y₁ y₂ : PropContext (iplAlphabet A)},
      LJSuccEquiv x₁ x₂ → LJSuccEquiv y₁ y₂ →
      LJProves Γ (combineOr x₁ y₁) → LJProves Γ (combineOr x₂ y₂) := by
    intro x₁ x₂ y₁ y₂ hx hy h
    exact ljProves_combine_elim hx.1 hy.1 (combineOr_isLJSuccedent hx.2.1 hy.2.1) h
      (fun φ hφ => by
        subst hφ
        exact ljProves_combine_left hx.2.1 hy.2.1
          ((hx.2.2 _).1 ((LJProves.ax φ).weaken_of_provable h)))
      (fun ψ hψ => by
        subst hψ
        exact ljProves_combine_right hx.2.1 hy.2.1
          ((hy.2.2 _).1 ((LJProves.ax ψ).weaken_of_provable h)))
  exact ⟨step ha hb, step (ljSuccEquiv_symm ha) (ljSuccEquiv_symm hb)⟩

private theorem ljSuccEquiv_combine_comm {A : Type u} {d₁ d₂ : PropContext (iplAlphabet A)}
    (hd₁ : IsLJSuccedent d₁) (hd₂ : IsLJSuccedent d₂) :
    LJSuccEquiv (combineOr d₁ d₂) (combineOr d₂ d₁) := by
  refine ⟨combineOr_isLJSuccedent hd₁ hd₂, combineOr_isLJSuccedent hd₂ hd₁, fun Γ => ?_⟩
  have swap : ∀ {x y : PropContext (iplAlphabet A)}, IsLJSuccedent x → IsLJSuccedent y →
      LJProves Γ (combineOr x y) → LJProves Γ (combineOr y x) := by
    intro x y hx hy h
    exact ljProves_combine_elim hx hy (combineOr_isLJSuccedent hy hx) h
      (fun φ hφ => by
        subst hφ; exact ljProves_combine_right hy hx ((LJProves.ax φ).weaken_of_provable h))
      (fun ψ hψ => by
        subst hψ; exact ljProves_combine_left hy hx ((LJProves.ax ψ).weaken_of_provable h))
  exact ⟨swap hd₁ hd₂, swap hd₂ hd₁⟩

private theorem ljSuccEquiv_combine_assoc {A : Type u} {d₁ d₂ d₃ : PropContext (iplAlphabet A)}
    (hd₁ : IsLJSuccedent d₁) (hd₂ : IsLJSuccedent d₂) (hd₃ : IsLJSuccedent d₃) :
    LJSuccEquiv (combineOr (combineOr d₁ d₂) d₃) (combineOr d₁ (combineOr d₂ d₃)) := by
  have h12 := combineOr_isLJSuccedent hd₁ hd₂
  have h23 := combineOr_isLJSuccedent hd₂ hd₃
  refine ⟨combineOr_isLJSuccedent h12 hd₃, combineOr_isLJSuccedent hd₁ h23, fun Γ => ⟨?_, ?_⟩⟩
  · intro h
    refine ljProves_combine_elim h12 hd₃ (combineOr_isLJSuccedent hd₁ h23) h ?_ ?_
    · intro φ hφ
      have h12p : LJProves (iplComma (.form φ) Γ) (combineOr d₁ d₂) :=
        hφ ▸ (LJProves.ax φ).weaken_of_provable h
      refine ljProves_combine_elim hd₁ hd₂ (combineOr_isLJSuccedent hd₁ h23) h12p ?_ ?_
      · intro α hα; subst hα
        exact ljProves_combine_left hd₁ h23 ((LJProves.ax α).weaken_of_provable h12p)
      · intro β hβ; subst hβ
        exact ljProves_combine_right hd₁ h23
          (ljProves_combine_left hd₂ hd₃ ((LJProves.ax β).weaken_of_provable h12p))
    · intro γ hγ; subst hγ
      exact ljProves_combine_right hd₁ h23
        (ljProves_combine_right hd₂ hd₃ ((LJProves.ax γ).weaken_of_provable h))
  · intro h
    refine ljProves_combine_elim hd₁ h23 (combineOr_isLJSuccedent h12 hd₃) h ?_ ?_
    · intro α hα; subst hα
      exact ljProves_combine_left h12 hd₃
        (ljProves_combine_left hd₁ hd₂ ((LJProves.ax α).weaken_of_provable h))
    · intro φ hφ
      have h23p : LJProves (iplComma (.form φ) Γ) (combineOr d₂ d₃) :=
        hφ ▸ (LJProves.ax φ).weaken_of_provable h
      refine ljProves_combine_elim hd₂ hd₃ (combineOr_isLJSuccedent h12 hd₃) h23p ?_ ?_
      · intro β hβ; subst hβ
        exact ljProves_combine_left h12 hd₃
          (ljProves_combine_right hd₁ hd₂ ((LJProves.ax β).weaken_of_provable h23p))
      · intro γ hγ; subst hγ
        exact ljProves_combine_right h12 hd₃ ((LJProves.ax γ).weaken_of_provable h23p)

private theorem ljSuccEquiv_combine_empty_left {A : Type u} {d : PropContext (iplAlphabet A)}
    (hd : IsLJSuccedent d) : LJSuccEquiv (combineOr iplEmpty d) d := by
  rcases hd with ⟨φ, rfl⟩ | rfl
  · exact ljSuccEquiv_refl (isLJSuccedent_form φ)
  · exact ljSuccEquiv_refl isLJSuccedent_empty

private theorem ljSuccEquiv_combine_empty_right {A : Type u} {d : PropContext (iplAlphabet A)}
    (hd : IsLJSuccedent d) : LJSuccEquiv (combineOr d iplEmpty) d := by
  rcases hd with ⟨φ, rfl⟩ | rfl
  · exact ljSuccEquiv_refl (isLJSuccedent_form φ)
  · exact ljSuccEquiv_refl isLJSuccedent_empty

private theorem semiToOr_ljSuccEquiv {A : Type u} {Δ₁ Δ₂ : PropContext (iplAlphabet A)}
    (h : IPLContextEquiv Δ₁ Δ₂) : LJSuccEquiv (semiToOr Δ₁) (semiToOr Δ₂) := by
  induction h with
  | refl Δ => exact ljSuccEquiv_refl (semiToOr_isLJSuccedent Δ)
  | symm _ ih => exact ljSuccEquiv_symm ih
  | trans _ _ ih₁ ih₂ => exact ljSuccEquiv_trans ih₁ ih₂
  | comma_congr _ _ ih₁ ih₂ | semi_congr _ _ ih₁ ih₂ =>
      exact ljSuccEquiv_combine_congr ih₁ ih₂
  | comma_assoc Δ₁ Δ₂ Δ₃ | semi_assoc Δ₁ Δ₂ Δ₃ =>
      exact ljSuccEquiv_combine_assoc
        (semiToOr_isLJSuccedent Δ₁) (semiToOr_isLJSuccedent Δ₂) (semiToOr_isLJSuccedent Δ₃)
  | comma_comm Δ₁ Δ₂ | semi_comm Δ₁ Δ₂ =>
      exact ljSuccEquiv_combine_comm (semiToOr_isLJSuccedent Δ₁) (semiToOr_isLJSuccedent Δ₂)
  | comma_empty_left Δ | semi_empty_left Δ =>
      exact ljSuccEquiv_combine_empty_left (semiToOr_isLJSuccedent Δ)
  | comma_empty_right Δ | semi_empty_right Δ =>
      exact ljSuccEquiv_combine_empty_right (semiToOr_isLJSuccedent Δ)

private theorem ljProves_equiv_comma_of_comma_form {A : Type u}
    {φ : PropExpr (iplAlphabet A)} {Γ : PropContext (iplAlphabet A)}
    (h : ∃ Γc, IsCommaContext Γc ∧ IPLContextEquiv (iplComma (.form φ) Γ) Γc) :
    ∃ Γ', IsCommaContext Γ' ∧ IPLContextEquiv Γ Γ' := by
  rcases h with ⟨Γc, hΓc, he⟩
  exact (IPLContextEquiv.comma_components_equiv_isCommaContext hΓc he).2

private theorem ljProves_add_form_equiv_comma {A : Type u}
    (φ : PropExpr (iplAlphabet A)) {Γ : PropContext (iplAlphabet A)}
    (h : ∃ Γc, IsCommaContext Γc ∧ IPLContextEquiv Γ Γc) :
    ∃ Γc, IsCommaContext Γc ∧ IPLContextEquiv (iplComma (.form φ) Γ) Γc := by
  rcases h with ⟨Γc, hΓc, he⟩
  exact ⟨iplComma (.form φ) Γc, .comma (.form φ) hΓc, .comma_congr (.refl _) he⟩

/-- Soundness of `LJ⁺` into `LJ` via disjunctive succedent folding `semiToOr`: for any
comma-built antecedent `Γ`, `Γ ▷_{LJ⁺} Δ` implies `Γ ▷_{LJ} semiToOr Δ`. -/
theorem ljPlusProves_to_ljProves_semiToOr {A : Type u} {Γ Δ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) (h : LJPlusProves Γ Δ) : LJProves Γ (semiToOr Δ) := by
  have hmain : ∀ {Γ' Δ' : PropContext (iplAlphabet A)}, LJPlusProves Γ' Δ' →
      (∃ Γ₀, IsCommaContext Γ₀ ∧ IPLContextEquiv Γ' Γ₀) → LJProves Γ' (semiToOr Δ') := by
    intro Γ' Δ' hp
    induction hp with
    | ax φ Γ₀ Δ₀ =>
        intro hc
        have hΓ₀ := ljProves_equiv_comma_of_comma_form hc
        have hax : LJProves (iplComma (.form φ) Γ₀) (.form φ) :=
          .exch (isLJSuccedent_form φ) (.comma_comm (.form φ) Γ₀) (.refl _)
            ((LJProves.ax φ).weaken_left_of_equiv_comma hΓ₀)
        exact ljProves_combine_right (semiToOr_isLJSuccedent Δ₀) (isLJSuccedent_form φ) hax
    | wL φ _ ih =>
        intro hc
        exact .wL φ (semiToOr_isLJSuccedent _) (ih (ljProves_equiv_comma_of_comma_form hc))
    | wR φ _ ih =>
        intro hc
        exact ljProves_combine_left (semiToOr_isLJSuccedent _) (isLJSuccedent_form φ) (ih hc)
    | cL φ _ ih =>
        intro hc
        exact .cL φ (semiToOr_isLJSuccedent _) (ih (ljProves_add_form_equiv_comma φ hc))
    | exch hΓe hΔe _ ih =>
        intro ⟨Γc, hΓc, he⟩
        have h1 := ih ⟨Γc, hΓc, .trans (.symm hΓe) he⟩
        exact .exch (semiToOr_isLJSuccedent _) hΓe (.refl _)
          (((semiToOr_ljSuccEquiv hΔe).2.2 _).2 h1)
    | @negL φ Γ₀ Δ₀ _ ih =>
        intro hc
        have hΓ₀ := ljProves_equiv_comma_of_comma_form hc
        have hprem : LJProves Γ₀ (combineOr (semiToOr Δ₀) (.form φ)) := ih hΓ₀
        have hpremW : LJProves (iplComma (.form (iplNeg φ)) Γ₀)
            (combineOr (semiToOr Δ₀) (.form φ)) :=
          .wL (iplNeg φ) (combineOr_isLJSuccedent (semiToOr_isLJSuccedent Δ₀)
            (isLJSuccedent_form φ)) hprem
        refine ljProves_combine_elim (semiToOr_isLJSuccedent Δ₀) (isLJSuccedent_form φ)
          (semiToOr_isLJSuccedent Δ₀) hpremW ?_ ?_
        · intro δ hδ; rw [hδ]
          exact .exch (isLJSuccedent_form δ) (.refl _) (.refl _)
            ((LJProves.ax δ).weaken_of_provable hpremW)
        · intro ψ hψ; injection hψ with hψeq; subst hψeq
          have hbot : LJProves (iplComma (.form (iplNeg φ)) (.form φ)) iplEmpty :=
            .negL φ (.ax φ)
          have hbot' : LJProves (iplComma (.form φ) (iplComma (.form (iplNeg φ)) Γ₀)) iplEmpty :=
            .exch isLJSuccedent_empty
              (.trans (.comma_comm (.form φ) (iplComma (.form (iplNeg φ)) Γ₀))
                (.trans (.comma_assoc (.form (iplNeg φ)) Γ₀ (.form φ))
                  (.trans (.comma_congr (.refl _) (.comma_comm Γ₀ (.form φ)))
                    (.trans (.symm (.comma_assoc (.form (iplNeg φ)) (.form φ) Γ₀))
                      (.comma_comm (iplComma (.form (iplNeg φ)) (.form φ)) Γ₀)))))
              (.refl _) (hbot.weaken_left_of_equiv_comma hΓ₀)
          exact hbot'.weaken_empty_succedent (semiToOr_isLJSuccedent Δ₀)
    | @negR φ Γ₀ Δ₀ _ ih =>
        intro hc
        have h1 : LJProves (iplComma (.form φ) Γ₀) iplEmpty :=
          ih (ljProves_add_form_equiv_comma φ hc)
        exact ljProves_combine_right (semiToOr_isLJSuccedent Δ₀) (isLJSuccedent_form (iplNeg φ))
          (.negR φ h1)
    | @andL φ ψ Γ₀ Δ₀ _ ih =>
        intro hc
        have hΓ₀ := ljProves_equiv_comma_of_comma_form hc
        have h1 : LJProves (iplComma (.form φ) (iplComma (.form ψ) Γ₀)) (semiToOr Δ₀) :=
          ih (ljProves_add_form_equiv_comma φ (ljProves_add_form_equiv_comma ψ hΓ₀))
        have h2 : LJProves (iplComma (.form (iplAnd φ ψ)) (iplComma (.form ψ) Γ₀)) (semiToOr Δ₀) :=
          .andL1 φ ψ (semiToOr_isLJSuccedent Δ₀) h1
        have h3 : LJProves (iplComma (.form ψ) (iplComma (.form (iplAnd φ ψ)) Γ₀)) (semiToOr Δ₀) :=
          .exch (semiToOr_isLJSuccedent Δ₀)
            (.trans (.symm (.comma_assoc (.form ψ) (.form (iplAnd φ ψ)) Γ₀))
              (.trans (.comma_congr (.comma_comm (.form ψ) (.form (iplAnd φ ψ))) (.refl _))
                (.comma_assoc (.form (iplAnd φ ψ)) (.form ψ) Γ₀))) (.refl _) h2
        exact .cL (iplAnd φ ψ) (semiToOr_isLJSuccedent Δ₀)
          (.andL2 φ ψ (semiToOr_isLJSuccedent Δ₀) h3)
    | @andR φ ψ Γ₀ Δ₀ _ _ ih₁ ih₂ =>
        intro hc
        have h1 : LJProves Γ₀ (combineOr (semiToOr Δ₀) (.form φ)) := ih₁ hc
        have h2 : LJProves Γ₀ (combineOr (semiToOr Δ₀) (.form ψ)) := ih₂ hc
        have hgoal := combineOr_isLJSuccedent (semiToOr_isLJSuccedent Δ₀)
          (isLJSuccedent_form (iplAnd φ ψ))
        refine ljProves_combine_elim (semiToOr_isLJSuccedent Δ₀) (isLJSuccedent_form φ) hgoal h1
          ?_ ?_
        · intro δ hδ
          change LJProves (iplComma (.form δ) Γ₀)
            (combineOr (semiToOr Δ₀) (.form (iplAnd φ ψ)))
          rw [hδ]
          exact ljProves_combine_left (isLJSuccedent_form δ) (isLJSuccedent_form (iplAnd φ ψ))
            ((LJProves.ax δ).weaken_of_provable h1)
        · intro φ' hφ'; injection hφ' with hfeq; subst hfeq
          have h2w : LJProves (iplComma (.form φ) Γ₀) (combineOr (semiToOr Δ₀) (.form ψ)) :=
            .wL φ (combineOr_isLJSuccedent (semiToOr_isLJSuccedent Δ₀)
              (isLJSuccedent_form ψ)) h2
          refine ljProves_combine_elim (semiToOr_isLJSuccedent Δ₀) (isLJSuccedent_form ψ)
            hgoal h2w ?_ ?_
          · intro δ hδ
            change LJProves (iplComma (.form δ) (iplComma (.form φ) Γ₀))
              (combineOr (semiToOr Δ₀) (.form (iplAnd φ ψ)))
            rw [hδ]
            exact ljProves_combine_left (isLJSuccedent_form δ) (isLJSuccedent_form (iplAnd φ ψ))
              ((LJProves.ax δ).weaken_of_provable h2w)
          · intro ψ' hψ'; injection hψ' with hpeq; subst hpeq
            have hφ_ax : LJProves (iplComma (.form ψ) (iplComma (.form φ) Γ₀)) (.form φ) :=
              .wL ψ (isLJSuccedent_form φ) ((LJProves.ax φ).weaken_of_provable h1)
            have hψ_ax : LJProves (iplComma (.form ψ) (iplComma (.form φ) Γ₀)) (.form ψ) :=
              (LJProves.ax ψ).weaken_of_provable h2w
            exact ljProves_combine_right (semiToOr_isLJSuccedent Δ₀)
              (isLJSuccedent_form (iplAnd φ ψ)) (.andR hφ_ax hψ_ax)
    | @orL φ ψ Γ₀ Δ₀ _ _ ih₁ ih₂ =>
        intro hc
        have hΓ₀ := ljProves_equiv_comma_of_comma_form hc
        exact .orL φ ψ (semiToOr_isLJSuccedent Δ₀)
          (ih₁ (ljProves_add_form_equiv_comma φ hΓ₀)) (ih₂ (ljProves_add_form_equiv_comma ψ hΓ₀))
    | @orR φ ψ Γ₀ Δ₀ _ ih =>
        intro hc
        have h1 : LJProves Γ₀ (combineOr (.form φ) (combineOr (.form ψ) (semiToOr Δ₀))) := ih hc
        have hassoc := (ljSuccEquiv_combine_assoc (isLJSuccedent_form φ) (isLJSuccedent_form ψ)
          (semiToOr_isLJSuccedent Δ₀)).2.2 Γ₀
        exact hassoc.2 h1
    | @impL φ ψ Γ₀ Δ₀ _ _ ih₁ ih₂ =>
        intro hc
        have hΓ₀ := ljProves_equiv_comma_of_comma_form hc
        have h1 : LJProves Γ₀ (combineOr (semiToOr Δ₀) (.form φ)) := ih₁ hΓ₀
        have h2 : LJProves (iplComma (.form ψ) Γ₀) (semiToOr Δ₀) :=
          ih₂ (ljProves_add_form_equiv_comma ψ hΓ₀)
        have h1w : LJProves (iplComma (.form (iplImp φ ψ)) Γ₀)
            (combineOr (semiToOr Δ₀) (.form φ)) :=
          .wL (iplImp φ ψ) (combineOr_isLJSuccedent (semiToOr_isLJSuccedent Δ₀)
            (isLJSuccedent_form φ)) h1
        refine ljProves_combine_elim (semiToOr_isLJSuccedent Δ₀) (isLJSuccedent_form φ)
          (semiToOr_isLJSuccedent Δ₀) h1w ?_ ?_
        · intro δ hδ; rw [hδ]
          exact (LJProves.ax δ).weaken_of_provable h1w
        · intro φ' hφ'; injection hφ' with hfeq; subst hfeq
          have himp := LJProves.impL φ ψ (semiToOr_isLJSuccedent Δ₀) (.ax φ) h2
          exact .exch (semiToOr_isLJSuccedent Δ₀)
            (.trans (.symm (.comma_assoc (.form φ) (.form (iplImp φ ψ)) Γ₀))
              (.trans (.comma_congr (.comma_comm (.form φ) (.form (iplImp φ ψ))) (.refl _))
                (.comma_assoc (.form (iplImp φ ψ)) (.form φ) Γ₀))) (.refl _) himp
    | @impR φ ψ Γ₀ Δ₀ _ ih =>
        intro hc
        rcases hc with ⟨Γc, hΓc, he⟩
        have h1 : LJProves (iplComma Γ₀ (.form φ)) (.form ψ) :=
          ih ⟨iplComma Γc (.form φ), .comma hΓc (.form φ), .comma_congr he (.refl _)⟩
        have h2 : LJProves Γ₀ (.form (iplImp φ ψ)) :=
          .impR φ ψ (.exch (isLJSuccedent_form ψ) (.comma_comm (.form φ) Γ₀) (.refl _) h1)
        exact ljProves_combine_left (isLJSuccedent_form (iplImp φ ψ))
          (semiToOr_isLJSuccedent Δ₀) h2
  exact hmain h ⟨Γ, hΓ, .refl Γ⟩

private theorem LJPlusProves.weaken_left {A : Type u} {Γ₁ Γ₂ Δ : PropContext (iplAlphabet A)}
    (h₁ : IsCommaContext Γ₁) (h : LJPlusProves Γ₂ Δ) : LJPlusProves (iplComma Γ₁ Γ₂) Δ := by
  induction h₁ generalizing Γ₂ with
  | form φ => exact .wL φ h
  | empty => exact .exch (.comma_empty_left Γ₂) (.refl _) h
  | comma _ _ ih₁ ih₂ => exact .exch (.comma_assoc _ _ Γ₂) (.refl _) (ih₁ (ih₂ h))

private theorem LJPlusProves.weaken_right {A : Type u} {Γ Δ₁ Δ₂ : PropContext (iplAlphabet A)}
    (h₂ : IsSemiContext Δ₂) (h : LJPlusProves Γ Δ₁) : LJPlusProves Γ (iplSemi Δ₁ Δ₂) := by
  induction h₂ generalizing Δ₁ with
  | form φ => exact .wR φ h
  | empty => exact .exch (.refl _) (.semi_empty_right Δ₁) h
  | semi _ _ ih₁ ih₂ => exact .exch (.refl _) (.symm (.semi_assoc Δ₁ _ _)) (ih₂ (ih₁ h))

/-- Every `LJ`-provable sequent is provable in `LJ⁺`. -/
theorem ljProves_to_ljPlusProves {A : Type u} {Γ Δ : PropContext (iplAlphabet A)}
    (h : LJProves Γ Δ) : LJPlusProves Γ Δ := by
  induction h with
  | ax φ =>
      exact .exch (.symm (.comma_empty_right (.form φ))) (.symm (.semi_empty_left (.form φ)))
        (.ax φ iplEmpty iplEmpty)
  | wL φ _ _ ih => exact .wL φ ih
  | wR φ _ ih => exact .exch (.refl _) (.symm (.semi_empty_left (.form φ))) (.wR φ ih)
  | cL φ _ _ ih => exact .cL φ ih
  | exch _ hΓ hΔ _ ih => exact .exch hΓ hΔ ih
  | @andR Γ₀ φ ψ _ _ ih₁ ih₂ =>
      exact .exch (.refl _) (.symm (.semi_empty_left _))
        (.andR φ ψ (.exch (.refl _) (.semi_empty_left _) ih₁)
          (.exch (.refl _) (.semi_empty_left _) ih₂))
  | @andL1 Γ₀ Δ₀ φ ψ _ _ ih =>
      exact .andL φ ψ (.exch
        (.trans (.symm (.comma_assoc (.form φ) (.form ψ) Γ₀))
          (.trans (.comma_congr (.comma_comm (.form φ) (.form ψ)) (.refl _))
            (.comma_assoc (.form ψ) (.form φ) Γ₀))) (.refl _) (.wL ψ ih))
  | @andL2 Γ₀ Δ₀ φ ψ _ _ ih => exact .andL φ ψ (.wL φ ih)
  | @negR Γ₀ φ _ ih =>
      exact .exch (.refl _) (.symm (.semi_empty_left _)) (.negR φ ih)
  | orL φ ψ _ _ _ ih₁ ih₂ => exact .orL φ ψ ih₁ ih₂
  | @orR1 Γ₀ φ ψ _ ih =>
      exact .exch (.refl _) (.symm (.semi_empty_right _))
        (.orR φ ψ (.exch (.refl _)
          (.semi_congr (.refl _) (.semi_empty_right (.form ψ))) (.wR ψ ih)))
  | @orR2 Γ₀ φ ψ _ ih =>
      exact .exch (.refl _) (.symm (.semi_empty_right _))
        (.orR φ ψ (.exch (.refl _)
          (.trans (.semi_comm (.form φ) (iplSemi (.form ψ) iplEmpty))
            (.semi_congr (.semi_empty_right (.form ψ)) (.refl _)))
          (.wR φ ih)))
  | @negL Γ₀ φ _ ih =>
      exact .negL φ (.exch (.refl _) (.semi_empty_left (.form φ)) ih)
  | @impR Γ₀ φ ψ _ ih =>
      exact .exch (.refl _) (.symm (.semi_empty_right _))
        (.impR φ ψ (.exch (.comma_comm Γ₀ (.form φ)) (.refl _) ih))
  | @impL Γ₁ Γ₂ Δ₀ φ ψ _ h₁ h₂ ih₁ ih₂ =>
      rcases h₁.exists_isCommaContext_equiv with ⟨Γ₁', hc₁, he₁⟩
      rcases h₂.exists_isCommaContext_equiv with ⟨Γ₂c, hΓ₂c, he₂c⟩
      rcases (IPLContextEquiv.comma_components_equiv_isCommaContext hΓ₂c he₂c).2 with
        ⟨Γ₂', hc₂, he₂⟩
      have h1' : LJPlusProves (iplComma Γ₁ Γ₂) (iplSemi Δ₀ (.form φ)) :=
        .exch (.trans (.comma_comm Γ₁ Γ₂) (.comma_congr he₂ (.refl _)))
          (.semi_comm Δ₀ (.form φ))
          ((ih₁.weaken_left hc₂).weaken_right h₂.isLJSuccedent.isSemiContext)
      have h2' : LJPlusProves (iplComma (.form ψ) (iplComma Γ₁ Γ₂)) Δ₀ :=
        .exch (.trans (.symm (.comma_assoc (.form ψ) Γ₁ Γ₂))
          (.trans (.comma_congr (.comma_comm (.form ψ) Γ₁) (.refl _))
            (.trans (.comma_assoc Γ₁ (.form ψ) Γ₂) (.comma_congr he₁ (.refl _)))))
          (.refl _) (ih₂.weaken_left hc₁)
      exact .impL φ ψ h1' h2'

/-- `LJ⁺` is sound and complete for `LJ` on all single-formula succedents with comma-built
antecedents. -/
theorem ljProves_iff_ljPlusProves {A : Type u} {Γ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) (φ : PropExpr (iplAlphabet A)) :
    LJProves Γ (.form φ) ↔ LJPlusProves Γ (.form φ) :=
  ⟨ljProves_to_ljPlusProves, fun h => ljPlusProves_to_ljProves_semiToOr hΓ h⟩

/-- Equivalence of `LJ` and `LJ⁺` on arbitrary `LJ` succedents (`φ` or `∅`) with comma-built
antecedents. -/
theorem ljProves_iff_ljPlusProves_succedent {A : Type u} {Γ Δ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) (hΔ : IsLJSuccedent Δ) :
    LJProves Γ Δ ↔ LJPlusProves Γ Δ := by
  rcases hΔ with ⟨φ, rfl⟩ | rfl
  · exact ljProves_iff_ljPlusProves hΓ φ
  · exact ⟨ljProves_to_ljPlusProves, fun h => ljPlusProves_to_ljProves_semiToOr hΓ h⟩

/-! ### Counterexample Witness for Semicolon Premise in `→_R` -/

/-- Variant of `LJ⁺` in which the premise of `→_R` places `;` (`iplSemi`) rather than `,`
(`iplComma`) in the antecedent (`Γ ; φ ▷ ψ`). -/
inductive LJPlusLitImpRProves {A : Type u} :
    PropContext (iplAlphabet A) → PropContext (iplAlphabet A) → Prop where
  | ax (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      LJPlusLitImpRProves (iplComma (.form φ) Γ) (iplSemi Δ (.form φ))
  | wL (φ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusLitImpRProves Γ Δ → LJPlusLitImpRProves (iplComma (.form φ) Γ) Δ
  | wR (φ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusLitImpRProves Γ Δ → LJPlusLitImpRProves Γ (iplSemi Δ (.form φ))
  | cL (φ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusLitImpRProves (iplComma (.form φ) (iplComma (.form φ) Γ)) Δ →
        LJPlusLitImpRProves (iplComma (.form φ) Γ) Δ
  | exch {Γ Γ' Δ Δ' : PropContext (iplAlphabet A)} :
      IPLContextEquiv Γ Γ' → IPLContextEquiv Δ Δ' →
        LJPlusLitImpRProves Γ' Δ' → LJPlusLitImpRProves Γ Δ
  | negL (φ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusLitImpRProves Γ (iplSemi Δ (.form φ)) →
        LJPlusLitImpRProves (iplComma (.form (iplNeg φ)) Γ) Δ
  | negR (φ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusLitImpRProves (iplComma (.form φ) Γ) iplEmpty →
        LJPlusLitImpRProves Γ (iplSemi Δ (.form (iplNeg φ)))
  | andL (φ ψ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusLitImpRProves (iplComma (.form φ) (iplComma (.form ψ) Γ)) Δ →
        LJPlusLitImpRProves (iplComma (.form (iplAnd φ ψ)) Γ) Δ
  | andR (φ ψ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusLitImpRProves Γ (iplSemi Δ (.form φ)) →
        LJPlusLitImpRProves Γ (iplSemi Δ (.form ψ)) →
        LJPlusLitImpRProves Γ (iplSemi Δ (.form (iplAnd φ ψ)))
  | orL (φ ψ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusLitImpRProves (iplComma (.form φ) Γ) Δ →
        LJPlusLitImpRProves (iplComma (.form ψ) Γ) Δ →
        LJPlusLitImpRProves (iplComma (.form (iplOr φ ψ)) Γ) Δ
  | orR (φ ψ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusLitImpRProves Γ (iplSemi (.form φ) (iplSemi (.form ψ) Δ)) →
        LJPlusLitImpRProves Γ (iplSemi (.form (iplOr φ ψ)) Δ)
  | impL (φ ψ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusLitImpRProves Γ (iplSemi Δ (.form φ)) →
        LJPlusLitImpRProves (iplComma (.form ψ) Γ) Δ →
        LJPlusLitImpRProves (iplComma (.form (iplImp φ ψ)) Γ) Δ
  | impR (φ ψ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      LJPlusLitImpRProves (iplSemi Γ (.form φ)) (.form ψ) →
        LJPlusLitImpRProves Γ (iplSemi (.form (iplImp φ ψ)) Δ)

private def litBoolForm {A : Type u} (v : A → Bool) : PropExpr (iplAlphabet A) → Bool
  | .atom a => v a
  | .op .and f => litBoolForm v (f ⟨0, Nat.zero_lt_two⟩) && litBoolForm v (f ⟨1, Nat.one_lt_two⟩)
  | .op .or f => litBoolForm v (f ⟨0, Nat.zero_lt_two⟩) || litBoolForm v (f ⟨1, Nat.one_lt_two⟩)
  | .op .imp f => !litBoolForm v (f ⟨0, Nat.zero_lt_two⟩) || litBoolForm v (f ⟨1, Nat.one_lt_two⟩)
  | .op .neg f => !litBoolForm v (f ⟨0, Nat.zero_lt_one⟩)

private theorem litBoolForm_atom {A : Type u} (v : A → Bool) (a : A) :
    litBoolForm v (.atom a) = v a := rfl
private theorem litBoolForm_and {A : Type u} (v : A → Bool) (φ ψ : PropExpr (iplAlphabet A)) :
    litBoolForm v (iplAnd φ ψ) = (litBoolForm v φ && litBoolForm v ψ) := rfl
private theorem litBoolForm_or {A : Type u} (v : A → Bool) (φ ψ : PropExpr (iplAlphabet A)) :
    litBoolForm v (iplOr φ ψ) = (litBoolForm v φ || litBoolForm v ψ) := rfl
private theorem litBoolForm_imp {A : Type u} (v : A → Bool) (φ ψ : PropExpr (iplAlphabet A)) :
    litBoolForm v (iplImp φ ψ) = (!litBoolForm v φ || litBoolForm v ψ) := rfl
private theorem litBoolForm_neg {A : Type u} (v : A → Bool) (φ : PropExpr (iplAlphabet A)) :
    litBoolForm v (iplNeg φ) = !litBoolForm v φ := rfl

private def litOptAnd : Option Bool → Option Bool → Option Bool
  | none, b => b
  | a, none => a
  | some a, some b => some (a && b)

private def litOptOr : Option Bool → Option Bool → Option Bool
  | none, b => b
  | a, none => a
  | some a, some b => some (a || b)

private def litBoolCtx {A : Type u} (v : A → Bool) : PropContext (iplAlphabet A) → Option Bool
  | .form φ => some (litBoolForm v φ)
  | .ctor .empty _ => none
  | .ctor .comma f => litOptAnd (litBoolCtx v (f ⟨0, Nat.zero_lt_two⟩))
      (litBoolCtx v (f ⟨1, Nat.one_lt_two⟩))
  | .ctor .semi f => litOptOr (litBoolCtx v (f ⟨0, Nat.zero_lt_two⟩))
      (litBoolCtx v (f ⟨1, Nat.one_lt_two⟩))

private theorem litBoolCtx_form {A : Type u} (v : A → Bool) (φ : PropExpr (iplAlphabet A)) :
    litBoolCtx v (.form φ) = some (litBoolForm v φ) := rfl
private theorem litBoolCtx_empty {A : Type u} (v : A → Bool) :
    litBoolCtx v (iplEmpty (A := A)) = none := rfl
private theorem litBoolCtx_comma {A : Type u} (v : A → Bool)
    (Γ Δ : PropContext (iplAlphabet A)) :
    litBoolCtx v (iplComma Γ Δ) = litOptAnd (litBoolCtx v Γ) (litBoolCtx v Δ) := rfl
private theorem litBoolCtx_semi {A : Type u} (v : A → Bool)
    (Γ Δ : PropContext (iplAlphabet A)) :
    litBoolCtx v (iplSemi Γ Δ) = litOptOr (litBoolCtx v Γ) (litBoolCtx v Δ) := rfl

private theorem litBoolCtx_equiv {A : Type u} (v : A → Bool)
    {Γ Δ : PropContext (iplAlphabet A)} (h : IPLContextEquiv Γ Δ) :
    litBoolCtx v Γ = litBoolCtx v Δ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comma_congr _ _ ih₁ ih₂ => rw [litBoolCtx_comma, litBoolCtx_comma, ih₁, ih₂]
  | semi_congr _ _ ih₁ ih₂ => rw [litBoolCtx_semi, litBoolCtx_semi, ih₁, ih₂]
  | comma_assoc a b c =>
      simp only [litBoolCtx_comma]
      cases litBoolCtx v a <;> cases litBoolCtx v b <;> cases litBoolCtx v c <;>
        simp [litOptAnd, Bool.and_assoc]
  | comma_comm a b =>
      simp only [litBoolCtx_comma]
      cases litBoolCtx v a <;> cases litBoolCtx v b <;> simp [litOptAnd, Bool.and_comm]
  | comma_empty_left a => rw [litBoolCtx_comma, litBoolCtx_empty]; rfl
  | comma_empty_right a =>
      rw [litBoolCtx_comma, litBoolCtx_empty]; cases litBoolCtx v a <;> rfl
  | semi_assoc a b c =>
      simp only [litBoolCtx_semi]
      cases litBoolCtx v a <;> cases litBoolCtx v b <;> cases litBoolCtx v c <;>
        simp [litOptOr, Bool.or_assoc]
  | semi_comm a b =>
      simp only [litBoolCtx_semi]
      cases litBoolCtx v a <;> cases litBoolCtx v b <;> simp [litOptOr, Bool.or_comm]
  | semi_empty_left a => rw [litBoolCtx_semi, litBoolCtx_empty]; rfl
  | semi_empty_right a =>
      rw [litBoolCtx_semi, litBoolCtx_empty]; cases litBoolCtx v a <;> rfl

private theorem ljPlusLitImpRProves_bool_sound {A : Type u} (v : A → Bool)
    {Γ Δ : PropContext (iplAlphabet A)} (h : LJPlusLitImpRProves Γ Δ) :
    (litBoolCtx v Γ).getD true = true → (litBoolCtx v Δ).getD false = true := by
  have hc (x y : PropContext (iplAlphabet A)) :
      (litBoolCtx v (iplComma x y)).getD true =
        ((litBoolCtx v x).getD true && (litBoolCtx v y).getD true) := by
    rw [litBoolCtx_comma]; cases litBoolCtx v x <;> cases litBoolCtx v y <;> simp [litOptAnd]
  have hs (x y : PropContext (iplAlphabet A)) :
      (litBoolCtx v (iplSemi x y)).getD false =
        ((litBoolCtx v x).getD false || (litBoolCtx v y).getD false) := by
    rw [litBoolCtx_semi]; cases litBoolCtx v x <;> cases litBoolCtx v y <;> simp [litOptOr]
  have hfT (φ : PropExpr (iplAlphabet A)) :
      (litBoolCtx v (.form φ)).getD true = litBoolForm v φ := rfl
  have hfF (φ : PropExpr (iplAlphabet A)) :
      (litBoolCtx v (.form φ)).getD false = litBoolForm v φ := rfl
  induction h with
  | ax φ Γ₀ Δ₀ =>
      rw [hc, hs, hfT, hfF]
      cases litBoolForm v φ <;> simp
  | wL φ _ ih =>
      rw [hc]; intro hg; exact ih (Bool.and_eq_true_iff.mp hg).2
  | wR φ _ ih =>
      rw [hs]; intro hg; exact Bool.or_eq_true_iff.mpr (Or.inl (ih hg))
  | cL φ _ ih =>
      rw [hc, hc, ← Bool.and_assoc, Bool.and_self] at ih; rwa [hc]
  | exch hΓ hΔ _ ih =>
      rwa [litBoolCtx_equiv v hΓ, litBoolCtx_equiv v hΔ]
  | negL φ _ ih =>
      rw [hc, hfT, litBoolForm_neg]; rw [hs, hfF] at ih
      intro hg
      rcases Bool.and_eq_true_iff.mp hg with ⟨hφ, hΓ⟩
      rcases Bool.or_eq_true_iff.mp (ih hΓ) with hΔ | hφ'
      · exact hΔ
      · rw [hφ'] at hφ; cases hφ
  | negR φ _ ih =>
      rw [hs, hfF, litBoolForm_neg]
      rw [hc, hfT, litBoolCtx_empty] at ih
      intro hΓ
      cases hφ : litBoolForm v φ
      · simp
      · have hf : (none : Option Bool).getD false = true :=
          ih (Bool.and_eq_true_iff.mpr ⟨hφ, hΓ⟩)
        cases hf
  | andL φ ψ _ ih =>
      rw [hc, hfT, litBoolForm_and]; rw [hc, hc, hfT, hfT] at ih
      rwa [Bool.and_assoc]
  | andR φ ψ _ _ ih₁ ih₂ =>
      rw [hs, hfF, litBoolForm_and]; rw [hs, hfF] at ih₁ ih₂
      intro hΓ
      rcases Bool.or_eq_true_iff.mp (ih₁ hΓ) with hΔ | hφ
      · exact Bool.or_eq_true_iff.mpr (Or.inl hΔ)
      · rcases Bool.or_eq_true_iff.mp (ih₂ hΓ) with hΔ | hψ
        · exact Bool.or_eq_true_iff.mpr (Or.inl hΔ)
        · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨hφ, hψ⟩))
  | orL φ ψ _ _ ih₁ ih₂ =>
      rw [hc, hfT, litBoolForm_or]; rw [hc, hfT] at ih₁ ih₂
      intro hg
      rcases Bool.and_eq_true_iff.mp hg with ⟨hφψ, hΓ⟩
      rcases Bool.or_eq_true_iff.mp hφψ with hφ | hψ
      · exact ih₁ (Bool.and_eq_true_iff.mpr ⟨hφ, hΓ⟩)
      · exact ih₂ (Bool.and_eq_true_iff.mpr ⟨hψ, hΓ⟩)
  | orR φ ψ _ ih =>
      rw [hs, hfF, litBoolForm_or]; rw [hs, hs, hfF, hfF] at ih
      rwa [Bool.or_assoc]
  | impL φ ψ _ _ ih₁ ih₂ =>
      rw [hc, hfT, litBoolForm_imp]; rw [hs, hfF] at ih₁; rw [hc, hfT] at ih₂
      intro hg
      rcases Bool.and_eq_true_iff.mp hg with ⟨himp, hΓ⟩
      rcases Bool.or_eq_true_iff.mp himp with hnφ | hψ
      · rcases Bool.or_eq_true_iff.mp (ih₁ hΓ) with hΔ | hφ
        · exact hΔ
        · rw [hφ] at hnφ; cases hnφ
      · exact ih₂ (Bool.and_eq_true_iff.mpr ⟨hψ, hΓ⟩)
  | @impR φ ψ Γ₀ Δ₀ _ ih =>
      rw [hs, hfF, litBoolForm_imp]; rw [hfF] at ih
      intro _
      cases hφ : litBoolForm v φ
      · simp
      · have hsemi : (litBoolCtx v (iplSemi Γ₀ (.form φ))).getD true = true := by
          rw [litBoolCtx_semi, litBoolCtx_form, hφ]
          cases litBoolCtx v Γ₀ <;> simp [litOptOr]
        have hψ : litBoolForm v ψ = true := ih hsemi
        simp [hψ]

private def AllCtxFormsEq {A : Type u} (θ : PropExpr (iplAlphabet A)) :
    PropContext (iplAlphabet A) → Prop
  | .form φ => φ = θ
  | .ctor .empty _ => True
  | .ctor .comma f =>
      AllCtxFormsEq θ (f ⟨0, Nat.zero_lt_two⟩) ∧ AllCtxFormsEq θ (f ⟨1, Nat.one_lt_two⟩)
  | .ctor .semi f =>
      AllCtxFormsEq θ (f ⟨0, Nat.zero_lt_two⟩) ∧ AllCtxFormsEq θ (f ⟨1, Nat.one_lt_two⟩)

private theorem allCtxFormsEq_form {A : Type u} (θ φ : PropExpr (iplAlphabet A)) :
    AllCtxFormsEq θ (.form φ) ↔ φ = θ := Iff.rfl
private theorem allCtxFormsEq_empty {A : Type u} (θ : PropExpr (iplAlphabet A)) :
    AllCtxFormsEq θ iplEmpty ↔ True := Iff.rfl
private theorem allCtxFormsEq_comma {A : Type u} (θ : PropExpr (iplAlphabet A))
    (Γ Δ : PropContext (iplAlphabet A)) :
    AllCtxFormsEq θ (iplComma Γ Δ) ↔ AllCtxFormsEq θ Γ ∧ AllCtxFormsEq θ Δ := Iff.rfl
private theorem allCtxFormsEq_semi {A : Type u} (θ : PropExpr (iplAlphabet A))
    (Γ Δ : PropContext (iplAlphabet A)) :
    AllCtxFormsEq θ (iplSemi Γ Δ) ↔ AllCtxFormsEq θ Γ ∧ AllCtxFormsEq θ Δ := Iff.rfl

private theorem allCtxFormsEq_equiv {A : Type u} (θ : PropExpr (iplAlphabet A))
    {Γ Δ : PropContext (iplAlphabet A)} (h : IPLContextEquiv Γ Δ) :
    AllCtxFormsEq θ Γ ↔ AllCtxFormsEq θ Δ := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comma_congr _ _ ih₁ ih₂ =>
      rw [allCtxFormsEq_comma, allCtxFormsEq_comma]; exact and_congr ih₁ ih₂
  | semi_congr _ _ ih₁ ih₂ =>
      rw [allCtxFormsEq_semi, allCtxFormsEq_semi]; exact and_congr ih₁ ih₂
  | comma_assoc _ _ _ =>
      simp only [allCtxFormsEq_comma]; exact and_assoc
  | comma_comm _ _ =>
      simp only [allCtxFormsEq_comma]; exact and_comm
  | comma_empty_left _ =>
      rw [allCtxFormsEq_comma, allCtxFormsEq_empty]; exact iff_of_eq (true_and _)
  | comma_empty_right _ =>
      rw [allCtxFormsEq_comma, allCtxFormsEq_empty]; exact iff_of_eq (and_true _)
  | semi_assoc _ _ _ =>
      simp only [allCtxFormsEq_semi]; exact and_assoc
  | semi_comm _ _ =>
      simp only [allCtxFormsEq_semi]; exact and_comm
  | semi_empty_left _ =>
      rw [allCtxFormsEq_semi, allCtxFormsEq_empty]; exact iff_of_eq (true_and _)
  | semi_empty_right _ =>
      rw [allCtxFormsEq_semi, allCtxFormsEq_empty]; exact iff_of_eq (and_true _)

private def iplHeadTag {A : Type u} : PropExpr (iplAlphabet A) → ℕ
  | .atom _ => 0
  | .op .and _ => 1
  | .op .or _ => 2
  | .op .imp _ => 3
  | .op .neg _ => 4

/-- When `→_R` places `;` rather than `,` in its premise antecedent, the `LJ`-provable sequent
`p ▷ q → (p ∧ q)` is unprovable (`LJPlusLitImpRProves`) for distinct atoms `p ≠ q`. -/
theorem ljPlusLitImpR_not_complete_for_lj {A : Type u} {p q : A} (hpq : p ≠ q) :
    LJProves (.form (.atom p)) (.form (iplImp (.atom q) (iplAnd (.atom p) (.atom q)))) ∧
      ¬ LJPlusLitImpRProves (.form (.atom p))
          (.form (iplImp (.atom q) (iplAnd (.atom p) (.atom q)))) := by
  let target : PropExpr (iplAlphabet A) := iplImp (.atom q) (iplAnd (.atom p) (.atom q))
  refine ⟨?_, ?_⟩
  · refine .impR (.atom q) (iplAnd (.atom p) (.atom q)) (.andR ?_ ?_)
    · exact .wL (.atom q) (isLJSuccedent_form (.atom p)) (.ax (.atom p))
    · exact .exch (isLJSuccedent_form (.atom q)) (.comma_comm (.form (.atom q)) (.form (.atom p)))
        (.refl _) (.wL (.atom p) (isLJSuccedent_form (.atom q)) (.ax (.atom q)))
  · have hno : ∀ {Γ Δ : PropContext (iplAlphabet A)}, LJPlusLitImpRProves Γ Δ →
        AllCtxFormsEq (.atom p) Γ → AllCtxFormsEq target Δ → False := by
      intro Γ Δ hd
      induction hd with
      | ax φ Γ₀ Δ₀ =>
          intro hΓ hΔ
          have h1 : φ = .atom p := (allCtxFormsEq_comma _ _ _).mp hΓ |>.1
          have h2 : φ = target := (allCtxFormsEq_semi _ _ _).mp hΔ |>.2
          have ht := congrArg iplHeadTag (h1.symm.trans h2)
          cases ht
      | wL _ _ ih =>
          intro hΓ hΔ; exact ih ((allCtxFormsEq_comma _ _ _).mp hΓ).2 hΔ
      | wR _ _ ih =>
          intro hΓ hΔ; exact ih hΓ ((allCtxFormsEq_semi _ _ _).mp hΔ).1
      | cL _ _ ih =>
          intro hΓ hΔ
          rcases (allCtxFormsEq_comma _ _ _).mp hΓ with ⟨hp, hΓ₀⟩
          exact ih ((allCtxFormsEq_comma _ _ _).mpr ⟨hp, (allCtxFormsEq_comma _ _ _).mpr ⟨hp, hΓ₀⟩⟩)
            hΔ
      | exch hΓe hΔe _ ih =>
          intro hΓ hΔ
          exact ih ((allCtxFormsEq_equiv _ hΓe).mp hΓ) ((allCtxFormsEq_equiv _ hΔe).mp hΔ)
      | negL _ _ _ | andL _ _ _ _ | orL _ _ _ _ _ _ | impL _ _ _ _ _ _ =>
          intro hΓ _
          have ht := congrArg iplHeadTag ((allCtxFormsEq_comma _ _ _).mp hΓ).1
          cases ht
      | negR _ _ _ | andR _ _ _ _ _ _ =>
          intro _ hΔ
          have ht := congrArg iplHeadTag ((allCtxFormsEq_semi _ _ _).mp hΔ).2
          cases ht
      | orR _ _ _ _ =>
          intro _ hΔ
          have ht := congrArg iplHeadTag ((allCtxFormsEq_semi _ _ _).mp hΔ).1
          cases ht
      | @impR φ ψ Γ₀ Δ₀ hprem _ =>
          intro _ hΔ
          have heq : iplImp φ ψ = target := (allCtxFormsEq_semi _ _ _).mp hΔ |>.1
          rcases iplImp_inj.mp heq with ⟨rfl, rfl⟩
          classical
          let v : A → Bool := fun a => decide (a = q)
          have hsemi : (litBoolCtx v (iplSemi Γ₀ (.form (.atom q)))).getD true = true := by
            rw [litBoolCtx_semi, litBoolCtx_form, litBoolForm_atom]
            cases litBoolCtx v Γ₀ <;> simp [litOptOr, v]
          have hs := ljPlusLitImpRProves_bool_sound v hprem hsemi
          rw [litBoolCtx_form, litBoolForm_and, litBoolForm_atom, litBoolForm_atom] at hs
          simp [v, hpq] at hs
    exact fun h => hno h rfl rfl

end Papers.arxiv_2301_02125
