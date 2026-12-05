module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastián Urciuoli, "A Formal Proof of the Strong Normalization Theorem for System T in Agda",
arXiv:2303.13258 (EPTCS 376, 2023, pp. 81-99, DOI: 10.4204/EPTCS.376.8),
https://arxiv.org/abs/2303.13258. Original paper copyright (c) 2023 Sebastián Urciuoli, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_13258/README.md. -/

public import Papers.arxiv_2303_13258.Reducibility

/-!
# Simply-Typed Lambda Calculus and Strong Normalization

This module instantiates the first-order lambda calculus framework on pure lambda terms (`PureTerm`)
with beta-contraction (`BetaContraction`) and beta-reduction (`BetaStep`) to formalize the
simply-typed lambda calculus (STLC) and Girard's proof of the Strong Normalization Theorem.

## Main declarations

- `Papers.arxiv_2303_13258.STLC.HasType`: inductive typing judgment `Γ ⊢ M : α` for STLC over
  `PureTerm` and `SimpleType`.
- `Papers.arxiv_2303_13258.STLC.condContr_beta`: regularity condition verifying no variable-headed
  spine is a beta-redex.
- `Papers.arxiv_2303_13258.STLC.compatSubst_betaStep`,
  `Papers.arxiv_2303_13258.STLC.commAlpha_betaStep`,
  `Papers.arxiv_2303_13258.STLC.betaStep_props`: substitution compatibility and
  alpha-commutativity for beta-reduction on pure lambda terms.
- `Papers.arxiv_2303_13258.STLC.neutral_lam_app`: neutrality of any beta-redex `(λ x. M) N`.
- `Papers.arxiv_2303_13258.STLC.red_lam_app`: abstraction reducibility lemma showing `(λ x. M) N`
  is reducible whenever `M` and `N` are strongly normalizing, `N` is reducible, and `M [P / x]`
  preserves reducibility.
- `Papers.arxiv_2303_13258.STLC.red_subst_of_hasType`: fundamental lemma showing `M.subst σ` is
  reducible for every well-typed term `M` and reducible substitution `σ`.
- `Papers.arxiv_2303_13258.STLC.strongNorm_of_hasType`: Strong Normalization Theorem for STLC.
- `Papers.arxiv_2303_13258.STLC.hasType_id_example`,
  `Papers.arxiv_2303_13258.STLC.strongNorm_id_example`,
  `Papers.arxiv_2303_13258.STLC.hasType_const_example`,
  `Papers.arxiv_2303_13258.STLC.strongNorm_const_example`,
  `Papers.arxiv_2303_13258.STLC.not_hasType_omega`: positive typing/normalization benchmarks and
  untypability of the looping combinator `Ω`.

## Source correspondence

- `main.tex` (`arXiv:2303.13258`, EPTCS 376, 2023):
  -  (lines 757–776): `HasType`.
  -  (lines 777–879): `condContr_beta`, `betaStep_props`,
    `neutral_lam_app`, `red_lam_app`, `red_subst_of_hasType`, `strongNorm_of_hasType`.
  - , :
    `compatSubst_betaStep`, `commAlpha_betaStep`, `betaStep_props`.
  - : `red_lam_app`.
  - : `red_subst_of_hasType`.
  - : `strongNorm_of_hasType`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13258.STLC

/-! ### Typing Judgment in STLC -/

/-- Inductive typing judgment `Γ ⊢ M : α` for the simply-typed lambda calculus on pure lambda
terms `PureTerm` and simple types `SimpleType`. -/
inductive HasType : Cxt → PureTerm → SimpleType → Prop where
  /-- Variable lookup rule using the leftmost context membership witness `k : MemCxt x Γ`. -/
  | var {Γ : Cxt} {x : ℕ} (k : MemCxt x Γ) : HasType Γ (.v x) (Γ.lookup k)
  /-- Lambda abstraction rule extending context `Γ` with `(x, α)`. -/
  | abs {Γ : Cxt} {x : ℕ} {M : PureTerm} {α β : SimpleType} :
      HasType ((x, α) :: Γ) M β → HasType Γ (.lam x M) (.arrow α β)
  /-- Function application rule. -/
  | app {Γ : Cxt} {M N : PureTerm} {α β : SimpleType} :
      HasType Γ M (.arrow α β) → HasType Γ N α → HasType Γ (.app M N) β

/-! ### Framework Instantiation and Neutrality -/

/-- Beta-contraction on pure lambda terms satisfies `CondContr`: no variable-headed application
spine is a beta-redex. -/
theorem condContr_beta : CondContr (@BetaContraction Empty) := by
  intro x N hV Q hcontr
  cases hcontr with
  | @beta y M' P' =>
    have hhead := hV.appHead_eq
    simp at hhead

/-- One-step beta-reduction on pure lambda terms is alpha-compatible with substitution. -/
theorem compatSubst_betaStep : CompatSubst (@BetaStep Empty) :=
  Papers.arxiv_2303_13258.compatSubst_betaStep

/-- One-step beta-reduction on pure lambda terms commutes with alpha-conversion. -/
theorem commAlpha_betaStep : CommAlpha (@BetaStep Empty) :=
  Papers.arxiv_2303_13258.commAlpha_betaStep

/-- Bundled substitution-compatibility and alpha-commutativity properties for `BetaStep` on pure
lambda terms. -/
theorem betaStep_props : CompatSubst (@BetaStep Empty) ∧ CommAlpha (@BetaStep Empty) :=
  ⟨compatSubst_betaStep, commAlpha_betaStep⟩

/-- Every beta-redex `(λ x. M) N` is neutral under `BetaContraction`. -/
theorem neutral_lam_app {x : ℕ} {M N : PureTerm} :
    Neutral (@BetaContraction Empty) (.app (.lam x M) N) := by
  intro V hV P Q hcontr
  cases hcontr
  have harity := hV.appArity_le
  simp only [Term.appArity_app, Term.appArity_lam] at harity
  omega

/-! ### Abstraction Lemma and Strong Normalization for STLC -/

/-- Abstraction reducibility lemma: `(λ x. M) N` is reducible at `β` whenever `M` and `N` are
strongly normalizing, `N` is reducible at `α`, and `M [P / x]` is reducible at `β` for every
reducible argument `P` of type `α`. -/
theorem red_lam_app {x : ℕ} {M N : PureTerm} {α β : SimpleType}
    (hsnM : StrongNorm (@BetaStep Empty) M)
    (hsnN : StrongNorm (@BetaStep Empty) N)
    (hsub : ∀ {P : PureTerm}, Red (@BetaStep Empty) α P → Red (@BetaStep Empty) β (M.subst1 P x))
    (hN : Red (@BetaStep Empty) α N) :
    Red (@BetaStep Empty) β (.app (.lam x M) N) := by
  induction Relation.isNormalizingAt_iff.mp hsnM generalizing N with
  | intro M haccM ihM =>
    induction Relation.isNormalizingAt_iff.mp hsnN with
    | intro N haccN ihN =>
      refine cr3 condContr_beta neutral_lam_app fun {R} hR ↦ ?_
      rw [redStep_app_iff] at hR
      rcases hR with hcontr | ⟨L, rfl, hL⟩ | ⟨N', rfl, hN'⟩
      · rw [betaContraction_iff] at hcontr
        rcases hcontr with ⟨y, M', N', hEq1, rfl⟩
        cases hEq1
        exact hsub hN
      · rw [redStep_lam_iff] at hL
        rcases hL with hcontr | ⟨M', rfl, hM'⟩
        · cases hcontr
        · refine ihM M' hM' (Relation.isNormalizingAt_iff.mpr (haccM M' hM'))
            (StrongNorm.intro fun Q hQ ↦ StrongNorm.inv ?_ hQ) ?_ hN
          · exact cr1 condContr_beta hN
          · intro P hP
            obtain ⟨Q, hQstep, hQα⟩ := compatSubst_betaStep hM'
              (σ := Subst.update Subst.iota x P)
            rw [← Term.subst1_def] at hQstep hQα
            exact (cr2 condContr_beta (hsub hP) hQstep).closure_alpha commAlpha_betaStep hQα
      · exact ihN N' hN' (Relation.isNormalizingAt_iff.mpr (haccN N' hN'))
          (cr2 condContr_beta hN hN')

/-- Fundamental reducibility lemma for STLC: for every derivable typing judgment `Γ ⊢ M : α` and
reducible substitution `σ` under `Γ`, `M.subst σ` is reducible at `α`. -/
theorem red_subst_of_hasType {α : SimpleType} {M : PureTerm} {σ : Subst Empty} {Γ : Cxt}
    (ht : HasType Γ M α) (hσ : RedSubst (@BetaStep Empty) σ Γ) :
    Red (@BetaStep Empty) α (M.subst σ) := by
  induction ht generalizing σ with
  | var k =>
    exact hσ _ k
  | @abs Γ x M' α β _ ih =>
    intro N hN
    simp only [Term.subst_lam]
    let y := chooseFresh σ (.lam x M')
    have hsnBody : StrongNorm (@BetaStep Empty) (M'.subst (Subst.update σ x (.v y))) := by
      apply cr1 condContr_beta
      apply ih
      refine redSubst_update hσ x ?_
      refine cr3 condContr_beta (fun hV _ _ hc ↦ condContr_beta (AppVec.cons hV) hc) ?_
      intro Q hQ
      exact False.elim (condContr_beta AppVec.nil (redStep_v_iff.mp hQ))
    have hsnN : StrongNorm (@BetaStep Empty) N := cr1 condContr_beta hN
    refine red_lam_app hsnBody hsnN ?_ hN
    intro P hP
    have hRedBody : Red (@BetaStep Empty) β (M'.subst (Subst.update σ x P)) :=
      ih (redSubst_update hσ x hP)
    have hα : Alpha ((M'.subst (Subst.update σ x P)))
        ((M'.subst (Subst.update σ x (.v y))).subst1 P y) :=
      (alpha_subst_subst1_of_freshRestr (freshRestr_chooseFresh σ (.lam x M'))).symm
    exact hRedBody.closure_alpha commAlpha_betaStep hα
  | app _ _ ihM ihN =>
    exact ihM hσ (ihN hσ)

/-- Strong Normalization Theorem for STLC: every well-typed pure lambda term is strongly
normalizing under beta-reduction. -/
theorem strongNorm_of_hasType {Γ : Cxt} {M : PureTerm} {α : SimpleType}
    (ht : HasType Γ M α) : StrongNorm (@BetaStep Empty) M := by
  have hRed : Red (@BetaStep Empty) α (M.subst Subst.iota) :=
    red_subst_of_hasType ht (redSubst_iota condContr_beta)
  have hsn : StrongNorm (@BetaStep Empty) (M.subst Subst.iota) := cr1 condContr_beta hRed
  exact hsn.closure_alpha commAlpha_betaStep (Alpha.subst_iota M).symm

/-! ### Non-Vacuity and Untypability Benchmark Examples -/

/-- Positive benchmark: the identity term `λ v₀. v₀` has type `base ⇒ base` in the empty context.
-/
theorem hasType_id_example :
    HasType [] (.lam 0 (.v 0)) (.arrow .base .base) :=
  HasType.abs (HasType.var MemCxt.here)

/-- Positive benchmark: the identity term `λ v₀. v₀` is strongly normalizing by STLC typing. -/
theorem strongNorm_id_example : StrongNorm (@BetaStep Empty) (.lam 0 (.v 0)) :=
  strongNorm_of_hasType hasType_id_example

/-- Positive benchmark: the constant combinator `λ v₀. λ v₁. v₀` has type `base ⇒ base ⇒ base` in
the empty context. -/
theorem hasType_const_example :
    HasType [] (.lam 0 (.lam 1 (.v 0))) (.arrow .base (.arrow .base .base)) :=
  HasType.abs (HasType.abs (HasType.var (MemCxt.there (by decide : (0 : ℕ) ≠ 1) MemCxt.here)))

/-- Positive benchmark: the constant combinator `λ v₀. λ v₁. v₀` is strongly normalizing by STLC
typing. -/
theorem strongNorm_const_example :
    StrongNorm (@BetaStep Empty) (.lam 0 (.lam 1 (.v 0))) :=
  strongNorm_of_hasType hasType_const_example

/-- Negative benchmark: the self-application term `(λ v₀. v₀ v₀) (λ v₀. v₀ v₀)` is untypable in
every STLC context and at every simple type. -/
theorem not_hasType_omega (Γ : Cxt) (α : SimpleType) :
    ¬ HasType Γ (.app (.lam 0 (.app (.v 0) (.v 0))) (.lam 0 (.app (.v 0) (.v 0)))) α :=
  fun ht ↦ not_strongNorm_betaStep_omega (strongNorm_of_hasType ht)

end Papers.arxiv_2303_13258.STLC
