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

public import Papers.arxiv_2301_02125.IntuitionisticKripkeSaturation

/-!
# Completeness of Intuitionistic Sequent Calculi via Relational Calculi

Completes the Section 6.4 soundness-and-completeness chain of Alexander V. Gheorghiu and David J.
Pym, *Defining Logical Systems via Algebraic Constraints on Proofs* (`arXiv:2301.02125v1`),
establishing:
1. Soundness and completeness of `RJ` and equivalence of `RJ` and `RJ⁺` over
   `iplFrameSemantics` across arbitrary universes.
2. Propositional encoding of the basic relational calculus `rjPlusBasicCalculus` into
   `ljPlusCalculus` and its faithfulness and adequacy.
3. Analytic decoding of `RJPlusFormProves` into `LJPlusProves`, yielding unconditional soundness
   and completeness of `LJ⁺` and Gentzen's `LJ` (`Theorem 6.22`) for `IPLSequentValid` without
   countability or nonemptiness restrictions on atoms.

## Main declarations

- `RJ` and `RJ⁺` completeness: `RJPlusFormProves.sound_ipl`,
  `iplFrameSemantics_valid_iff_rjPlusProves`, `iplFrameSemantics_valid_iff_rjProves`,
  `rjProves_iff_rjPlusProves`.
- Propositional encoding of `RJ⁺` into `LJ⁺`: `iplBasicEncoding`, `RJPlusBasicRule`,
  `rjPlusBasicCalculus`, `rjPlusBasicCalculus_isWorldInvariant`,
  `rjPlusBasicCalculus_encode_eq_ljPlusCalculus`, `rjPlusBasicCalculus_faithful_adequate`.
- Analytic decoding and completeness of `LJ⁺` and `LJ`: `embIPLToBot_ne_bot`,
  `embIPLToBot_injective`, `rjPlusProves_iff_ljPlusProves_emb`, `rjProves_iff_ljPlusProves_emb`,
  `ljPlusProves_of_iplSequentValid`, `ljPlusProves_iff_iplSequentValid`,
  `ljProves_of_iplSequentValid`, `ljProves_iff_iplSequentValid`, `ljProves_complete_ipl_form`.

## Source correspondence

- `main.tex` (Section 6.4, Corollary 6.16 ,
  Proposition 6.20 , Corollary 6.21 , and
  Theorem 6.22 Completeness): `iplFrameSemantics_valid_iff_rjProves`, `rjProves_iff_rjPlusProves`,
  `rjPlusBasicCalculus_faithful_adequate`, `ljProves_of_iplSequentValid`,
  `ljProves_iff_iplSequentValid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v w u'

/-! ### Completeness of `RJ` and `RJ⁺` for `iplFrameSemantics` -/

section RJAndRJPlusCompleteness
variable {A : Type u} {V : Type w}

/-- Direct soundness of `RJPlusFormProves` across all intuitionistic models in any world universe
`u'`. -/
theorem RJPlusFormProves.sound_ipl {L R : Multiset (PropExpr (iplBotAlphabet A))}
    (h : RJPlusFormProves L R) (M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (hM : IsIntuitionisticModel M) (w : M.frame.World)
    (hL : ∀ φ ∈ L, iplExprSat M w φ) : ∃ ψ ∈ R, iplExprSat M w ψ := by
  induction h generalizing w with
  | cont _ ih =>
      exact ih w fun ξ hξ ↦ hL ξ
        ((Multiset.mem_cons.mp hξ).elim (· ▸ Multiset.mem_cons_self _ _) id)
  | taut φ _ _ =>
      exact ⟨φ, Multiset.mem_cons_self _ _, hL φ (Multiset.mem_cons_self _ _)⟩
  | botL _ _ =>
      exact False.elim (hL iplBot (Multiset.mem_cons_self _ _))
  | andL φ ψ _ ih =>
      have hand := hL (iplBotAnd φ ψ) (Multiset.mem_cons_self _ _)
      exact ih w fun ξ hξ ↦ (Multiset.mem_cons.mp hξ).elim (· ▸ hand.1) fun h2 ↦
        (Multiset.mem_cons.mp h2).elim (· ▸ hand.2) (fun h3 ↦ hL ξ (Multiset.mem_cons_of_mem h3))
  | andR φ ψ _ _ ih₁ ih₂ =>
      rcases ih₁ w hL with ⟨ξ₁, hξ₁, hs₁⟩
      rcases Multiset.mem_cons.mp hξ₁ with rfl | hξ₁
      · rcases ih₂ w hL with ⟨ξ₂, hξ₂, hs₂⟩
        rcases Multiset.mem_cons.mp hξ₂ with rfl | hξ₂
        · exact ⟨iplBotAnd ξ₁ ξ₂, Multiset.mem_cons_self _ _, hs₁, hs₂⟩
        · exact ⟨ξ₂, Multiset.mem_cons_of_mem hξ₂, hs₂⟩
      · exact ⟨ξ₁, Multiset.mem_cons_of_mem hξ₁, hs₁⟩
  | orL φ ψ _ _ ih₁ ih₂ =>
      exact (hL (iplBotOr φ ψ) (Multiset.mem_cons_self _ _)).elim
        (fun hφ ↦ ih₁ w fun ξ hξ ↦ (Multiset.mem_cons.mp hξ).elim (· ▸ hφ)
          (fun h ↦ hL ξ (Multiset.mem_cons_of_mem h)))
        (fun hψ ↦ ih₂ w fun ξ hξ ↦ (Multiset.mem_cons.mp hξ).elim (· ▸ hψ)
          (fun h ↦ hL ξ (Multiset.mem_cons_of_mem h)))
  | orR φ ψ _ ih =>
      rcases ih w hL with ⟨ξ, hξ, hs⟩
      rcases Multiset.mem_cons.mp hξ with rfl | hξ
      · exact ⟨iplBotOr ξ ψ, Multiset.mem_cons_self _ _, Or.inl hs⟩
      · rcases Multiset.mem_cons.mp hξ with rfl | hξ
        · exact ⟨iplBotOr φ ξ, Multiset.mem_cons_self _ _, Or.inr hs⟩
        · exact ⟨ξ, Multiset.mem_cons_of_mem hξ, hs⟩
  | impL φ ψ _ _ ih₁ ih₂ =>
      have htail : ∀ ξ ∈ _, iplExprSat M w ξ := fun ξ hξ ↦ hL ξ (Multiset.mem_cons_of_mem hξ)
      rcases ih₁ w htail with ⟨ξ, hξ, hs⟩
      rcases Multiset.mem_cons.mp hξ with rfl | hξ
      · have hψ := hL (iplBotImp ξ ψ) (Multiset.mem_cons_self _ _) w (hM.refl w) hs
        exact ih₂ w fun η hη ↦ (Multiset.mem_cons.mp hη).elim (· ▸ hψ) (htail η)
      · exact ⟨ξ, hξ, hs⟩
  | impR φ ψ _ ih =>
      refine ⟨iplBotImp φ ψ, Multiset.mem_cons_self _ _, fun u hwu hφu ↦ ?_⟩
      rcases ih u (fun ξ hξ ↦ (Multiset.mem_cons.mp hξ).elim (· ▸ hφu)
        (fun h ↦ hM.pers hwu (hL ξ h))) with ⟨η, hη, hs⟩
      exact (Multiset.mem_singleton.mp hη) ▸ hs

/-- Soundness and completeness of `RJPlusProves` for `iplFrameSemantics` across arbitrary world
universes `u'` and arbitrary world-variable types `V`. -/
theorem iplFrameSemantics_valid_iff_rjPlusProves (w : V) {Γ Δ : PropContext (iplBotAlphabet A)}
    (hΓ : IsBotCommaContext Γ) (hΔ : IsBotSemiContext Δ) :
    (iplFrameSemantics.{u, u'} A).Valid Γ Δ ↔ RJPlusProves {iplSatCtx w Γ} {iplSatCtx w Δ} := by
  refine ⟨fun hval ↦ rjPlusProves_of_rjPlusFormProves w hΓ hΔ
    (rjPlusFormProves_context_of_valid.{u, u'} hΓ hΔ hval), fun hp ↦ ?_⟩
  have hform := rjPlusFormProves_context_of_valid.{u, max u w} hΓ hΔ (hp.sound_iplFrameSemantics w)
  refine (iplFrameSemantics_valid_iff Γ Δ).mpr fun M hM w₀ hsatΓ ↦ ?_
  rcases hform.sound_ipl M hM w₀ (fun φ hφ ↦ (hΓ.sat_iff.mp hsatΓ) φ (Multiset.mem_coe.mp hφ))
    with ⟨ψ, hψ, hs⟩
  exact hΔ.sat_iff.mpr ⟨ψ, Multiset.mem_coe.mp hψ, hs⟩

/-- Soundness and completeness of `RJProves` for `iplFrameSemantics` on comma/semicolon contexts
over infinite world-variable supplies: `Γ ⊩_IPL Δ` if and only if `(w : Γ) ⊢_RJ (w : Δ)`. -/
theorem iplFrameSemantics_valid_iff_rjProves [Infinite V] (w : V)
    {Γ Δ : PropContext (iplBotAlphabet A)}
    (hΓ : IsBotCommaContext Γ) (hΔ : IsBotSemiContext Δ) :
    (iplFrameSemantics.{u, u'} A).Valid Γ Δ ↔ RJProves {iplSatCtx w Γ} {iplSatCtx w Δ} := by
  refine ⟨fun hval ↦
    ((iplFrameSemantics_valid_iff_rjPlusProves.{u, w, u'} w hΓ hΔ).mp hval).to_rjProves,
    fun hp ↦ ?_⟩
  have hform := rjPlusFormProves_context_of_valid.{u, max u w} hΓ hΔ (hp.sound_iplFrameSemantics w)
  exact (iplFrameSemantics_valid_iff_rjPlusProves.{u, w, u'} w hΓ hΔ).mpr
    (rjPlusProves_of_rjPlusFormProves w hΓ hΔ hform)

/-- Equivalence of `RJ` and `RJ⁺` on world-labelled comma/semicolon context sequents over
infinite world-variable supplies. -/
theorem rjProves_iff_rjPlusProves [Infinite V] (w : V) {Γ Δ : PropContext (iplBotAlphabet A)}
    (hΓ : IsBotCommaContext Γ) (hΔ : IsBotSemiContext Δ) :
    RJProves {iplSatCtx w Γ} {iplSatCtx w Δ} ↔ RJPlusProves {iplSatCtx w Γ} {iplSatCtx w Δ} :=
  ⟨fun hp ↦ rjPlusProves_of_rjPlusFormProves w hΓ hΔ
    (rjPlusFormProves_context_of_valid.{u, max u w} hΓ hΔ (hp.sound_iplFrameSemantics w)),
    RJPlusProves.to_rjProves⟩

end RJAndRJPlusCompleteness

/-! ### Propositional Encoding of `RJ⁺` into `LJ⁺` (`cor:rjplusandljplus`) -/

section PropositionalEncodingRJPlus

/-- Canonical `BasicEncoding` for `iplAlphabet A` folding antecedents with `iplComma` (`,`) and
succedents with `iplSemi` (`;`) over `iplEmpty` (`∅`). -/
def iplBasicEncoding (A : Type u) : BasicEncoding (iplAlphabet A) where
  emptyL := iplEmpty
  opL := iplComma
  emptyR := iplEmpty
  opR := iplSemi

/-- Basic validity sequent rules of `RJ⁺` over `iplAlphabet A` and world-variable type `V`, with
antecedent `,` and succedent `;` folded modulo invertible `,L`/`;R` context constructors and with
`impR` transitioning from conclusion world `s.world` to an arbitrary premise world `s₁.world`. -/
inductive RJPlusBasicRule (A : Type u) (V : Type w) : BasicRule (iplAlphabet A) V where
  /-- Identity rule `(x : φ), (x : Γ) ▷ (x : Δ), (x : φ)`. -/
  | ax {s : BasicValiditySequent (iplAlphabet A) V}
      (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      foldLeftCtx (iplBasicEncoding A) s.left = iplComma (.form φ) Γ →
      foldRightCtx (iplBasicEncoding A) s.right = iplSemi Δ (.form φ) →
      RJPlusBasicRule A V s []
  /-- Left weakening rule. -/
  | wL {s s₁ : BasicValiditySequent (iplAlphabet A) V}
      (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      foldLeftCtx (iplBasicEncoding A) s.left = iplComma (.form φ) Γ →
      foldRightCtx (iplBasicEncoding A) s.right = Δ →
      foldLeftCtx (iplBasicEncoding A) s₁.left = Γ →
      foldRightCtx (iplBasicEncoding A) s₁.right = Δ →
      RJPlusBasicRule A V s [s₁]
  /-- Right weakening rule. -/
  | wR {s s₁ : BasicValiditySequent (iplAlphabet A) V}
      (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      foldLeftCtx (iplBasicEncoding A) s.left = Γ →
      foldRightCtx (iplBasicEncoding A) s.right = iplSemi Δ (.form φ) →
      foldLeftCtx (iplBasicEncoding A) s₁.left = Γ →
      foldRightCtx (iplBasicEncoding A) s₁.right = Δ →
      RJPlusBasicRule A V s [s₁]
  /-- Left contraction rule. -/
  | cL {s s₁ : BasicValiditySequent (iplAlphabet A) V}
      (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      foldLeftCtx (iplBasicEncoding A) s.left = iplComma (.form φ) Γ →
      foldRightCtx (iplBasicEncoding A) s.right = Δ →
      foldLeftCtx (iplBasicEncoding A) s₁.left = iplComma (.form φ) (iplComma (.form φ) Γ) →
      foldRightCtx (iplBasicEncoding A) s₁.right = Δ →
      RJPlusBasicRule A V s [s₁]
  /-- Structural context-equivalence rule. -/
  | exch {s s₁ : BasicValiditySequent (iplAlphabet A) V}
      (Γ Γ' Δ Δ' : PropContext (iplAlphabet A))
      (hΓ : IPLContextEquiv Γ Γ') (hΔ : IPLContextEquiv Δ Δ') :
      foldLeftCtx (iplBasicEncoding A) s.left = Γ →
      foldRightCtx (iplBasicEncoding A) s.right = Δ →
      foldLeftCtx (iplBasicEncoding A) s₁.left = Γ' →
      foldRightCtx (iplBasicEncoding A) s₁.right = Δ' →
      RJPlusBasicRule A V s [s₁]
  /-- Negation-left rule `(x : ¬ φ), (x : Γ) ▷ (x : Δ)` from `(x : Γ) ▷ (x : Δ), (x : φ)`. -/
  | negL {s s₁ : BasicValiditySequent (iplAlphabet A) V}
      (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      foldLeftCtx (iplBasicEncoding A) s.left = iplComma (.form (iplNeg φ)) Γ →
      foldRightCtx (iplBasicEncoding A) s.right = Δ →
      foldLeftCtx (iplBasicEncoding A) s₁.left = Γ →
      foldRightCtx (iplBasicEncoding A) s₁.right = iplSemi Δ (.form φ) →
      RJPlusBasicRule A V s [s₁]
  /-- Negation-right rule `(x : Γ) ▷ (x : Δ), (x : ¬ φ)` from `(y : φ), (y : Γ) ▷ (y : ∅)`. -/
  | negR {s s₁ : BasicValiditySequent (iplAlphabet A) V}
      (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      foldLeftCtx (iplBasicEncoding A) s.left = Γ →
      foldRightCtx (iplBasicEncoding A) s.right = iplSemi Δ (.form (iplNeg φ)) →
      foldLeftCtx (iplBasicEncoding A) s₁.left = iplComma (.form φ) Γ →
      foldRightCtx (iplBasicEncoding A) s₁.right = iplEmpty →
      RJPlusBasicRule A V s [s₁]
  /-- Conjunction-left rule. -/
  | andL {s s₁ : BasicValiditySequent (iplAlphabet A) V}
      (φ ψ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      foldLeftCtx (iplBasicEncoding A) s.left = iplComma (.form (iplAnd φ ψ)) Γ →
      foldRightCtx (iplBasicEncoding A) s.right = Δ →
      foldLeftCtx (iplBasicEncoding A) s₁.left = iplComma (.form φ) (iplComma (.form ψ) Γ) →
      foldRightCtx (iplBasicEncoding A) s₁.right = Δ →
      RJPlusBasicRule A V s [s₁]
  /-- Conjunction-right rule. -/
  | andR {s s₁ s₂ : BasicValiditySequent (iplAlphabet A) V}
      (φ ψ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      foldLeftCtx (iplBasicEncoding A) s.left = Γ →
      foldRightCtx (iplBasicEncoding A) s.right = iplSemi Δ (.form (iplAnd φ ψ)) →
      foldLeftCtx (iplBasicEncoding A) s₁.left = Γ →
      foldRightCtx (iplBasicEncoding A) s₁.right = iplSemi Δ (.form φ) →
      foldLeftCtx (iplBasicEncoding A) s₂.left = Γ →
      foldRightCtx (iplBasicEncoding A) s₂.right = iplSemi Δ (.form ψ) →
      RJPlusBasicRule A V s [s₁, s₂]
  /-- Disjunction-left rule. -/
  | orL {s s₁ s₂ : BasicValiditySequent (iplAlphabet A) V}
      (φ ψ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      foldLeftCtx (iplBasicEncoding A) s.left = iplComma (.form (iplOr φ ψ)) Γ →
      foldRightCtx (iplBasicEncoding A) s.right = Δ →
      foldLeftCtx (iplBasicEncoding A) s₁.left = iplComma (.form φ) Γ →
      foldRightCtx (iplBasicEncoding A) s₁.right = Δ →
      foldLeftCtx (iplBasicEncoding A) s₂.left = iplComma (.form ψ) Γ →
      foldRightCtx (iplBasicEncoding A) s₂.right = Δ →
      RJPlusBasicRule A V s [s₁, s₂]
  /-- Disjunction-right rule. -/
  | orR {s s₁ : BasicValiditySequent (iplAlphabet A) V}
      (φ ψ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      foldLeftCtx (iplBasicEncoding A) s.left = Γ →
      foldRightCtx (iplBasicEncoding A) s.right = iplSemi (.form (iplOr φ ψ)) Δ →
      foldLeftCtx (iplBasicEncoding A) s₁.left = Γ →
      foldRightCtx (iplBasicEncoding A) s₁.right = iplSemi (.form φ) (iplSemi (.form ψ) Δ) →
      RJPlusBasicRule A V s [s₁]
  /-- Implication-left rule `(x : φ → ψ), (x : Γ) ▷ (x : Δ)`. -/
  | impL {s s₁ s₂ : BasicValiditySequent (iplAlphabet A) V}
      (φ ψ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      foldLeftCtx (iplBasicEncoding A) s.left = iplComma (.form (iplImp φ ψ)) Γ →
      foldRightCtx (iplBasicEncoding A) s.right = Δ →
      foldLeftCtx (iplBasicEncoding A) s₁.left = Γ →
      foldRightCtx (iplBasicEncoding A) s₁.right = iplSemi Δ (.form φ) →
      foldLeftCtx (iplBasicEncoding A) s₂.left = iplComma (.form ψ) Γ →
      foldRightCtx (iplBasicEncoding A) s₂.right = Δ →
      RJPlusBasicRule A V s [s₁, s₂]
  /-- Implication-right rule `(x : Γ) ▷ (x : φ → ψ), (x : Δ)` from `(y : Γ), (y : φ) ▷ (y : ψ)`. -/
  | impR {s s₁ : BasicValiditySequent (iplAlphabet A) V}
      (φ ψ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) :
      foldLeftCtx (iplBasicEncoding A) s.left = Γ →
      foldRightCtx (iplBasicEncoding A) s.right = iplSemi (.form (iplImp φ ψ)) Δ →
      foldLeftCtx (iplBasicEncoding A) s₁.left = iplComma Γ (.form φ) →
      foldRightCtx (iplBasicEncoding A) s₁.right = .form ψ →
      RJPlusBasicRule A V s [s₁]

/-- Basic relational calculus `RJ⁺` packaged over `BasicValiditySequent (iplAlphabet A) V`. -/
def rjPlusBasicCalculus (A : Type u) (V : Type w) [Nonempty A] [Nonempty V] :
    BasicRelationalCalculus (iplAlphabet A) V where
  rules := {RJPlusBasicRule A V}
  hasAxiom :=
    let p := Classical.arbitrary A
    let w₀ := Classical.arbitrary V
    ⟨RJPlusBasicRule A V, rfl,
      ⟨⟨w₀, [iplComma (.form (.atom p)) iplEmpty], [iplSemi iplEmpty (.form (.atom p))]⟩,
        .ax (.atom p) iplEmpty iplEmpty rfl rfl⟩⟩

private theorem encode_eq_pair {A : Type u} {V : Type w}
    {s s' : BasicValiditySequent (iplAlphabet A) V}
    (h : s.encode (iplBasicEncoding A) = s'.encode (iplBasicEncoding A)) :
    foldLeftCtx (iplBasicEncoding A) s'.left = foldLeftCtx (iplBasicEncoding A) s.left ∧
      foldRightCtx (iplBasicEncoding A) s'.right = foldRightCtx (iplBasicEncoding A) s.right :=
  ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩

/-- `rjPlusBasicCalculus A V` is world-invariant with respect to `iplBasicEncoding A`. -/
theorem rjPlusBasicCalculus_isWorldInvariant (A : Type u) (V : Type w) [Nonempty A] [Nonempty V] :
    (rjPlusBasicCalculus A V).IsWorldInvariant (iplBasicEncoding A) := by
  intro r hr s s' ps ps' hrs hs hps
  have hr_eq : r = RJPlusBasicRule A V := hr
  subst hr_eq
  rcases encode_eq_pair hs with ⟨hsL, hsR⟩
  have hnil : ps = [] → ps' = [] := fun hp ↦ by subst hp; cases ps' <;> first | rfl | cases hps
  have h1 : ∀ {a : BasicValiditySequent (iplAlphabet A) V}, ps = [a] →
      ∃ b, ps' = [b] ∧
        foldLeftCtx (iplBasicEncoding A) b.left = foldLeftCtx (iplBasicEncoding A) a.left ∧
        foldRightCtx (iplBasicEncoding A) b.right = foldRightCtx (iplBasicEncoding A) a.right := by
    intro a hp; subst hp
    rcases ps' with _ | ⟨b, _ | _⟩
    · cases hps
    · injection hps with hba; exact ⟨b, rfl, encode_eq_pair hba⟩
    · injection hps with _ htl; cases htl
  have h2 : ∀ {a₁ a₂ : BasicValiditySequent (iplAlphabet A) V}, ps = [a₁, a₂] →
      ∃ b₁ b₂, ps' = [b₁, b₂] ∧
        (foldLeftCtx (iplBasicEncoding A) b₁.left = foldLeftCtx (iplBasicEncoding A) a₁.left ∧
          foldRightCtx (iplBasicEncoding A) b₁.right = foldRightCtx (iplBasicEncoding A) a₁.right) ∧
        (foldLeftCtx (iplBasicEncoding A) b₂.left = foldLeftCtx (iplBasicEncoding A) a₂.left ∧
          foldRightCtx (iplBasicEncoding A) b₂.right =
            foldRightCtx (iplBasicEncoding A) a₂.right) := by
    intro a₁ a₂ hp; subst hp
    rcases ps' with _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩
    · cases hps
    · injection hps with _ htl; cases htl
    · injection hps with h₁ htl; injection htl with h₂
      exact ⟨b₁, b₂, rfl, encode_eq_pair h₁, encode_eq_pair h₂⟩
    · injection hps with _ htl; injection htl with _ htl₂; cases htl₂
  generalize hps_def : ps = qs at hrs
  cases hrs with
  | ax φ Γ Δ eL eR =>
      rw [hnil hps_def]; exact .ax φ Γ Δ (hsL.trans eL) (hsR.trans eR)
  | wL φ Γ Δ eL eR e₁L e₁R =>
      rcases h1 hps_def with ⟨b, rfl, hbL, hbR⟩
      exact .wL φ Γ Δ (hsL.trans eL) (hsR.trans eR) (hbL.trans e₁L) (hbR.trans e₁R)
  | wR φ Γ Δ eL eR e₁L e₁R =>
      rcases h1 hps_def with ⟨b, rfl, hbL, hbR⟩
      exact .wR φ Γ Δ (hsL.trans eL) (hsR.trans eR) (hbL.trans e₁L) (hbR.trans e₁R)
  | cL φ Γ Δ eL eR e₁L e₁R =>
      rcases h1 hps_def with ⟨b, rfl, hbL, hbR⟩
      exact .cL φ Γ Δ (hsL.trans eL) (hsR.trans eR) (hbL.trans e₁L) (hbR.trans e₁R)
  | exch Γ Γ' Δ Δ' hΓe hΔe eL eR e₁L e₁R =>
      rcases h1 hps_def with ⟨b, rfl, hbL, hbR⟩
      exact .exch Γ Γ' Δ Δ' hΓe hΔe (hsL.trans eL) (hsR.trans eR) (hbL.trans e₁L) (hbR.trans e₁R)
  | negL φ Γ Δ eL eR e₁L e₁R =>
      rcases h1 hps_def with ⟨b, rfl, hbL, hbR⟩
      exact .negL φ Γ Δ (hsL.trans eL) (hsR.trans eR) (hbL.trans e₁L) (hbR.trans e₁R)
  | negR φ Γ Δ eL eR e₁L e₁R =>
      rcases h1 hps_def with ⟨b, rfl, hbL, hbR⟩
      exact .negR φ Γ Δ (hsL.trans eL) (hsR.trans eR) (hbL.trans e₁L) (hbR.trans e₁R)
  | andL φ ψ Γ Δ eL eR e₁L e₁R =>
      rcases h1 hps_def with ⟨b, rfl, hbL, hbR⟩
      exact .andL φ ψ Γ Δ (hsL.trans eL) (hsR.trans eR) (hbL.trans e₁L) (hbR.trans e₁R)
  | andR φ ψ Γ Δ eL eR e₁L e₁R e₂L e₂R =>
      rcases h2 hps_def with ⟨b₁, b₂, rfl, ⟨hb₁L, hb₁R⟩, ⟨hb₂L, hb₂R⟩⟩
      exact .andR φ ψ Γ Δ (hsL.trans eL) (hsR.trans eR) (hb₁L.trans e₁L) (hb₁R.trans e₁R)
        (hb₂L.trans e₂L) (hb₂R.trans e₂R)
  | orL φ ψ Γ Δ eL eR e₁L e₁R e₂L e₂R =>
      rcases h2 hps_def with ⟨b₁, b₂, rfl, ⟨hb₁L, hb₁R⟩, ⟨hb₂L, hb₂R⟩⟩
      exact .orL φ ψ Γ Δ (hsL.trans eL) (hsR.trans eR) (hb₁L.trans e₁L) (hb₁R.trans e₁R)
        (hb₂L.trans e₂L) (hb₂R.trans e₂R)
  | orR φ ψ Γ Δ eL eR e₁L e₁R =>
      rcases h1 hps_def with ⟨b, rfl, hbL, hbR⟩
      exact .orR φ ψ Γ Δ (hsL.trans eL) (hsR.trans eR) (hbL.trans e₁L) (hbR.trans e₁R)
  | impL φ ψ Γ Δ eL eR e₁L e₁R e₂L e₂R =>
      rcases h2 hps_def with ⟨b₁, b₂, rfl, ⟨hb₁L, hb₁R⟩, ⟨hb₂L, hb₂R⟩⟩
      exact .impL φ ψ Γ Δ (hsL.trans eL) (hsR.trans eR) (hb₁L.trans e₁L) (hb₁R.trans e₁R)
        (hb₂L.trans e₂L) (hb₂R.trans e₂R)
  | impR φ ψ Γ Δ eL eR e₁L e₁R =>
      rcases h1 hps_def with ⟨b, rfl, hbL, hbR⟩
      exact .impR φ ψ Γ Δ (hsL.trans eL) (hsR.trans eR) (hbL.trans e₁L) (hbR.trans e₁R)

private theorem rjPlusBasicRule_encode_eq_ljPlusRule (A : Type u) (V : Type w) [Nonempty V] :
    BasicRule.encode (iplBasicEncoding A) (RJPlusBasicRule A V) = LJPlusRule A := by
  ext s₀ ps₀
  constructor
  · rintro ⟨s, ps, hr, rfl, rfl⟩
    have enc_eq : ∀ b : BasicValiditySequent (iplAlphabet A) V,
        b.encode (iplBasicEncoding A) =
          (foldLeftCtx (iplBasicEncoding A) b.left, foldRightCtx (iplBasicEncoding A) b.right) :=
      fun _ ↦ rfl
    cases hr with
    | ax φ Γ Δ eL eR => rw [enc_eq, eL, eR]; exact .ax φ Γ Δ
    | wL φ Γ Δ eL eR e₁L e₁R =>
        simp only [List.map_cons, List.map_nil, enc_eq, eL, eR, e₁L, e₁R]; exact .wL φ Γ Δ
    | wR φ Γ Δ eL eR e₁L e₁R =>
        simp only [List.map_cons, List.map_nil, enc_eq, eL, eR, e₁L, e₁R]; exact .wR φ Γ Δ
    | cL φ Γ Δ eL eR e₁L e₁R =>
        simp only [List.map_cons, List.map_nil, enc_eq, eL, eR, e₁L, e₁R]; exact .cL φ Γ Δ
    | exch Γ Γ' Δ Δ' hΓe hΔe eL eR e₁L e₁R =>
        simp only [List.map_cons, List.map_nil, enc_eq, eL, eR, e₁L, e₁R]
        exact .exch Γ Γ' Δ Δ' hΓe hΔe
    | negL φ Γ Δ eL eR e₁L e₁R =>
        simp only [List.map_cons, List.map_nil, enc_eq, eL, eR, e₁L, e₁R]; exact .negL φ Γ Δ
    | negR φ Γ Δ eL eR e₁L e₁R =>
        simp only [List.map_cons, List.map_nil, enc_eq, eL, eR, e₁L, e₁R]; exact .negR φ Γ Δ
    | andL φ ψ Γ Δ eL eR e₁L e₁R =>
        simp only [List.map_cons, List.map_nil, enc_eq, eL, eR, e₁L, e₁R]; exact .andL φ ψ Γ Δ
    | andR φ ψ Γ Δ eL eR e₁L e₁R e₂L e₂R =>
        simp only [List.map_cons, List.map_nil, enc_eq, eL, eR, e₁L, e₁R, e₂L, e₂R]
        exact .andR φ ψ Γ Δ
    | orL φ ψ Γ Δ eL eR e₁L e₁R e₂L e₂R =>
        simp only [List.map_cons, List.map_nil, enc_eq, eL, eR, e₁L, e₁R, e₂L, e₂R]
        exact .orL φ ψ Γ Δ
    | orR φ ψ Γ Δ eL eR e₁L e₁R =>
        simp only [List.map_cons, List.map_nil, enc_eq, eL, eR, e₁L, e₁R]; exact .orR φ ψ Γ Δ
    | impL φ ψ Γ Δ eL eR e₁L e₁R e₂L e₂R =>
        simp only [List.map_cons, List.map_nil, enc_eq, eL, eR, e₁L, e₁R, e₂L, e₂R]
        exact .impL φ ψ Γ Δ
    | impR φ ψ Γ Δ eL eR e₁L e₁R =>
        simp only [List.map_cons, List.map_nil, enc_eq, eL, eR, e₁L, e₁R]; exact .impR φ ψ Γ Δ
  · intro hl
    let w₀ := Classical.arbitrary V
    let mkBVS (L R : PropContext (iplAlphabet A)) : BasicValiditySequent (iplAlphabet A) V :=
      ⟨w₀, [L], [R]⟩
    cases hl with
    | ax φ Γ Δ =>
        exact ⟨mkBVS (iplComma (.form φ) Γ) (iplSemi Δ (.form φ)), [],
          .ax φ Γ Δ rfl rfl, rfl, rfl⟩
    | wL φ Γ Δ =>
        exact ⟨mkBVS (iplComma (.form φ) Γ) Δ, [mkBVS Γ Δ],
          .wL φ Γ Δ rfl rfl rfl rfl, rfl, rfl⟩
    | wR φ Γ Δ =>
        exact ⟨mkBVS Γ (iplSemi Δ (.form φ)), [mkBVS Γ Δ],
          .wR φ Γ Δ rfl rfl rfl rfl, rfl, rfl⟩
    | cL φ Γ Δ =>
        exact ⟨mkBVS (iplComma (.form φ) Γ) Δ,
          [mkBVS (iplComma (.form φ) (iplComma (.form φ) Γ)) Δ],
          .cL φ Γ Δ rfl rfl rfl rfl, rfl, rfl⟩
    | exch Γ Γ' Δ Δ' hΓe hΔe =>
        exact ⟨mkBVS Γ Δ, [mkBVS Γ' Δ'],
          .exch Γ Γ' Δ Δ' hΓe hΔe rfl rfl rfl rfl, rfl, rfl⟩
    | negL φ Γ Δ =>
        exact ⟨mkBVS (iplComma (.form (iplNeg φ)) Γ) Δ, [mkBVS Γ (iplSemi Δ (.form φ))],
          .negL φ Γ Δ rfl rfl rfl rfl, rfl, rfl⟩
    | negR φ Γ Δ =>
        exact ⟨mkBVS Γ (iplSemi Δ (.form (iplNeg φ))), [mkBVS (iplComma (.form φ) Γ) iplEmpty],
          .negR φ Γ Δ rfl rfl rfl rfl, rfl, rfl⟩
    | andL φ ψ Γ Δ =>
        exact ⟨mkBVS (iplComma (.form (iplAnd φ ψ)) Γ) Δ,
          [mkBVS (iplComma (.form φ) (iplComma (.form ψ) Γ)) Δ],
          .andL φ ψ Γ Δ rfl rfl rfl rfl, rfl, rfl⟩
    | andR φ ψ Γ Δ =>
        exact ⟨mkBVS Γ (iplSemi Δ (.form (iplAnd φ ψ))),
          [mkBVS Γ (iplSemi Δ (.form φ)), mkBVS Γ (iplSemi Δ (.form ψ))],
          .andR φ ψ Γ Δ rfl rfl rfl rfl rfl rfl, rfl, rfl⟩
    | orL φ ψ Γ Δ =>
        exact ⟨mkBVS (iplComma (.form (iplOr φ ψ)) Γ) Δ,
          [mkBVS (iplComma (.form φ) Γ) Δ, mkBVS (iplComma (.form ψ) Γ) Δ],
          .orL φ ψ Γ Δ rfl rfl rfl rfl rfl rfl, rfl, rfl⟩
    | orR φ ψ Γ Δ =>
        exact ⟨mkBVS Γ (iplSemi (.form (iplOr φ ψ)) Δ),
          [mkBVS Γ (iplSemi (.form φ) (iplSemi (.form ψ) Δ))],
          .orR φ ψ Γ Δ rfl rfl rfl rfl, rfl, rfl⟩
    | impL φ ψ Γ Δ =>
        exact ⟨mkBVS (iplComma (.form (iplImp φ ψ)) Γ) Δ,
          [mkBVS Γ (iplSemi Δ (.form φ)), mkBVS (iplComma (.form ψ) Γ) Δ],
          .impL φ ψ Γ Δ rfl rfl rfl rfl rfl rfl, rfl, rfl⟩
    | impR φ ψ Γ Δ =>
        exact ⟨mkBVS Γ (iplSemi (.form (iplImp φ ψ)) Δ),
          [mkBVS (iplComma Γ (.form φ)) (.form ψ)],
          .impR φ ψ Γ Δ rfl rfl rfl rfl, rfl, rfl⟩

/-- The propositional encoding of `rjPlusBasicCalculus A V` is identically `ljPlusCalculus A`. -/
theorem rjPlusBasicCalculus_encode_eq_ljPlusCalculus (A : Type u) (V : Type w)
    [Nonempty A] [Nonempty V] :
    (rjPlusBasicCalculus A V).encode (iplBasicEncoding A) = ljPlusCalculus A := by
  have hrules : ((rjPlusBasicCalculus A V).encode (iplBasicEncoding A)).rules =
      (ljPlusCalculus A).rules := by
    change BasicRule.encode (iplBasicEncoding A) '' {RJPlusBasicRule A V} = {LJPlusRule A}
    rw [Set.image_singleton, rjPlusBasicRule_encode_eq_ljPlusRule]
  rcases h₁ : (rjPlusBasicCalculus A V).encode (iplBasicEncoding A) with ⟨r₁, ha₁⟩
  rcases h₂ : ljPlusCalculus A with ⟨r₂, ha₂⟩
  rw [h₁, h₂] at hrules
  dsimp only at hrules; subst hrules; rfl

/-- `rjPlusBasicCalculus A V` is both faithful and adequate with respect to `ljPlusCalculus A`. -/
theorem rjPlusBasicCalculus_faithful_adequate (A : Type u) (V : Type w) [Nonempty A] [Nonempty V] :
    (rjPlusBasicCalculus A V).toConstraintCalculus.IsFaithfulTo
      emptyHolds (basicErgo (iplBasicEncoding A)) (ljPlusCalculus A) ∧
    (rjPlusBasicCalculus A V).toConstraintCalculus.IsAdequateFor
      emptyHolds (basicErgo (iplBasicEncoding A)) (ljPlusCalculus A) := by
  rw [← rjPlusBasicCalculus_encode_eq_ljPlusCalculus A V]
  exact ⟨basicRelationalCalculus_faithful (iplBasicEncoding A) (rjPlusBasicCalculus A V),
    basicRelationalCalculus_adequate (iplBasicEncoding A) (rjPlusBasicCalculus A V)
      (rjPlusBasicCalculus_isWorldInvariant A V)⟩

end PropositionalEncodingRJPlus

/-! ### Analytic Decoding to `LJ⁺` and `LJ` Completeness (`Theorem 6.22`) -/

section AnalyticDecodingAndCompleteness
variable {A : Type u} {V : Type w}

private theorem orig_fin2_eq {α : Type*} (f : Fin 2 → α) :
    f = (fun i ↦ if i.val = 0 then f ⟨0, Nat.zero_lt_two⟩ else f ⟨1, Nat.one_lt_two⟩) :=
  funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem orig_and_eq
    (args : Fin ((iplAlphabet A).opArity IPLOp.and) → PropExpr (iplAlphabet A)) :
    PropExpr.op (P := iplAlphabet A) IPLOp.and args =
      iplAnd (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩) :=
  congrArg (PropExpr.op (P := iplAlphabet A) IPLOp.and) (orig_fin2_eq args)

private theorem orig_or_eq
    (args : Fin ((iplAlphabet A).opArity IPLOp.or) → PropExpr (iplAlphabet A)) :
    PropExpr.op (P := iplAlphabet A) IPLOp.or args =
      iplOr (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩) :=
  congrArg (PropExpr.op (P := iplAlphabet A) IPLOp.or) (orig_fin2_eq args)

private theorem orig_imp_eq
    (args : Fin ((iplAlphabet A).opArity IPLOp.imp) → PropExpr (iplAlphabet A)) :
    PropExpr.op (P := iplAlphabet A) IPLOp.imp args =
      iplImp (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩) :=
  congrArg (PropExpr.op (P := iplAlphabet A) IPLOp.imp) (orig_fin2_eq args)

private theorem orig_neg_eq
    (args : Fin ((iplAlphabet A).opArity IPLOp.neg) → PropExpr (iplAlphabet A)) :
    PropExpr.op (P := iplAlphabet A) IPLOp.neg args = iplNeg (args ⟨0, Nat.zero_lt_one⟩) :=
  congrArg (PropExpr.op (P := iplAlphabet A) IPLOp.neg) (funext fun | ⟨0, _⟩ => rfl)

/-- No formula over `iplAlphabet A` embeds to `iplBot` under `embIPLToBot`. -/
theorem embIPLToBot_ne_bot (φ : PropExpr (iplAlphabet A)) : embIPLToBot φ ≠ iplBot := by
  cases φ with
  | atom p => intro h; nomatch h
  | op o args =>
      cases o
      · rw [orig_and_eq, embIPLToBot_and]; intro h; nomatch h
      · rw [orig_or_eq, embIPLToBot_or]; intro h; nomatch h
      · rw [orig_imp_eq, embIPLToBot_imp]; intro h; nomatch h
      · rw [orig_neg_eq, embIPLToBot_neg]; intro h; nomatch h

/-- `embIPLToBot` is injective on `PropExpr (iplAlphabet A)`. -/
theorem embIPLToBot_injective : Function.Injective (embIPLToBot (A := A)) := by
  intro φ₁
  induction φ₁ with
  | atom p₁ =>
      intro φ₂ h
      cases φ₂ with
      | atom p₂ => injection h with hp; subst hp; rfl
      | op o₂ args₂ =>
          cases o₂
          · rw [orig_and_eq, embIPLToBot_and] at h; nomatch h
          · rw [orig_or_eq, embIPLToBot_or] at h; nomatch h
          · rw [orig_imp_eq, embIPLToBot_imp] at h; nomatch h
          · rw [orig_neg_eq, embIPLToBot_neg] at h; nomatch h
  | op o₁ args₁ ih =>
      intro φ₂ h
      cases φ₂ with
      | atom p₂ =>
          cases o₁
          · rw [orig_and_eq, embIPLToBot_and] at h; nomatch h
          · rw [orig_or_eq, embIPLToBot_or] at h; nomatch h
          · rw [orig_imp_eq, embIPLToBot_imp] at h; nomatch h
          · rw [orig_neg_eq, embIPLToBot_neg] at h; nomatch h
      | op o₂ args₂ =>
          cases o₁ <;> cases o₂
          · rw [orig_and_eq args₁, orig_and_eq args₂] at h ⊢
            rcases iplBotAnd_inj.mp h with ⟨h₀, h₁⟩
            exact congrArg₂ iplAnd (ih ⟨0, Nat.zero_lt_two⟩ h₀) (ih ⟨1, Nat.one_lt_two⟩ h₁)
          · rw [orig_and_eq, orig_or_eq] at h; nomatch h
          · rw [orig_and_eq, orig_imp_eq] at h; nomatch h
          · rw [orig_and_eq, orig_neg_eq] at h; nomatch h
          · rw [orig_or_eq, orig_and_eq] at h; nomatch h
          · rw [orig_or_eq args₁, orig_or_eq args₂] at h ⊢
            rcases iplBotOr_inj.mp h with ⟨h₀, h₁⟩
            exact congrArg₂ iplOr (ih ⟨0, Nat.zero_lt_two⟩ h₀) (ih ⟨1, Nat.one_lt_two⟩ h₁)
          · rw [orig_or_eq, orig_imp_eq] at h; nomatch h
          · rw [orig_or_eq, orig_neg_eq] at h; nomatch h
          · rw [orig_imp_eq, orig_and_eq] at h; nomatch h
          · rw [orig_imp_eq, orig_or_eq] at h; nomatch h
          · rw [orig_imp_eq args₁, orig_imp_eq args₂] at h ⊢
            rcases iplBotImp_inj.mp h with ⟨h₀, h₁⟩
            exact congrArg₂ iplImp (ih ⟨0, Nat.zero_lt_two⟩ h₀) (ih ⟨1, Nat.one_lt_two⟩ h₁)
          · rw [orig_imp_eq, orig_neg_eq, embIPLToBot_imp, embIPLToBot_neg] at h
            rcases iplBotImp_inj.mp h with ⟨_, h₁⟩
            exact False.elim (embIPLToBot_ne_bot _ h₁)
          · rw [orig_neg_eq, orig_and_eq] at h; nomatch h
          · rw [orig_neg_eq, orig_or_eq] at h; nomatch h
          · rw [orig_neg_eq, orig_imp_eq, embIPLToBot_neg, embIPLToBot_imp] at h
            rcases iplBotImp_inj.mp h with ⟨_, h₁⟩
            exact False.elim (embIPLToBot_ne_bot _ h₁.symm)
          · rw [orig_neg_eq args₁, orig_neg_eq args₂] at h ⊢
            rcases iplBotImp_inj.mp h with ⟨h₀, _⟩
            exact congrArg iplNeg (ih ⟨0, Nat.zero_lt_one⟩ h₀)

private theorem embIPLToBot_eq_and_inv {χ : PropExpr (iplAlphabet A)}
    {φ₀ ψ₀ : PropExpr (iplBotAlphabet A)} (h : embIPLToBot χ = iplBotAnd φ₀ ψ₀) :
    ∃ α β, χ = iplAnd α β ∧ φ₀ = embIPLToBot α ∧ ψ₀ = embIPLToBot β := by
  cases χ with
  | atom _ => nomatch h
  | op o args =>
      cases o
      · rw [orig_and_eq] at h ⊢
        rcases iplBotAnd_inj.mp h with ⟨rfl, rfl⟩; exact ⟨_, _, rfl, rfl, rfl⟩
      · rw [orig_or_eq] at h; nomatch h
      · rw [orig_imp_eq] at h; nomatch h
      · rw [orig_neg_eq] at h; nomatch h

private theorem embIPLToBot_eq_or_inv {χ : PropExpr (iplAlphabet A)}
    {φ₀ ψ₀ : PropExpr (iplBotAlphabet A)} (h : embIPLToBot χ = iplBotOr φ₀ ψ₀) :
    ∃ α β, χ = iplOr α β ∧ φ₀ = embIPLToBot α ∧ ψ₀ = embIPLToBot β := by
  cases χ with
  | atom _ => nomatch h
  | op o args =>
      cases o
      · rw [orig_and_eq] at h; nomatch h
      · rw [orig_or_eq] at h ⊢
        rcases iplBotOr_inj.mp h with ⟨rfl, rfl⟩; exact ⟨_, _, rfl, rfl, rfl⟩
      · rw [orig_imp_eq] at h; nomatch h
      · rw [orig_neg_eq] at h; nomatch h

private theorem embIPLToBot_eq_imp_inv {χ : PropExpr (iplAlphabet A)}
    {φ₀ ψ₀ : PropExpr (iplBotAlphabet A)} (h : embIPLToBot χ = iplBotImp φ₀ ψ₀) :
    (∃ α β, χ = iplImp α β ∧ φ₀ = embIPLToBot α ∧ ψ₀ = embIPLToBot β) ∨
      (∃ α, χ = iplNeg α ∧ φ₀ = embIPLToBot α ∧ ψ₀ = iplBot) := by
  cases χ with
  | atom _ => nomatch h
  | op o args =>
      cases o
      · rw [orig_and_eq] at h; nomatch h
      · rw [orig_or_eq] at h; nomatch h
      · rw [orig_imp_eq] at h ⊢
        rcases iplBotImp_inj.mp h with ⟨rfl, rfl⟩; exact Or.inl ⟨_, _, rfl, rfl, rfl⟩
      · rw [orig_neg_eq] at h ⊢
        rcases iplBotImp_inj.mp h with ⟨rfl, rfl⟩; exact Or.inr ⟨_, rfl, rfl, rfl⟩

private def commaList : List (PropExpr (iplAlphabet A)) → PropContext (iplAlphabet A)
  | [] => iplEmpty
  | φ :: L => iplComma (.form φ) (commaList L)

private def semiList : List (PropExpr (iplAlphabet A)) → PropContext (iplAlphabet A)
  | [] => iplEmpty
  | ψ :: R => iplSemi (.form ψ) (semiList R)

private theorem commaList_append (L₁ L₂ : List (PropExpr (iplAlphabet A))) :
    IPLContextEquiv (iplComma (commaList L₁) (commaList L₂)) (commaList (L₁ ++ L₂)) := by
  induction L₁ with
  | nil => exact .comma_empty_left _
  | cons φ _ ih => exact .trans (.comma_assoc (.form φ) _ _) (.comma_congr (.refl _) ih)

private theorem semiList_append (R₁ R₂ : List (PropExpr (iplAlphabet A))) :
    IPLContextEquiv (iplSemi (semiList R₁) (semiList R₂)) (semiList (R₁ ++ R₂)) := by
  induction R₁ with
  | nil => exact .semi_empty_left _
  | cons ψ _ ih => exact .trans (.semi_assoc (.form ψ) _ _) (.semi_congr (.refl _) ih)

private theorem commaList_perm {L₁ L₂ : List (PropExpr (iplAlphabet A))} (hp : L₁.Perm L₂) :
    IPLContextEquiv (commaList L₁) (commaList L₂) := by
  induction hp with
  | nil => exact .refl _
  | cons _ _ ih => exact .comma_congr (.refl _) ih
  | swap φ ψ L =>
      exact .trans (.symm (.comma_assoc (.form ψ) (.form φ) (commaList L)))
        (.trans (.comma_congr (.comma_comm (.form ψ) (.form φ)) (.refl _))
          (.comma_assoc (.form φ) (.form ψ) (commaList L)))
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private theorem semiList_perm {R₁ R₂ : List (PropExpr (iplAlphabet A))} (hp : R₁.Perm R₂) :
    IPLContextEquiv (semiList R₁) (semiList R₂) := by
  induction hp with
  | nil => exact .refl _
  | cons _ _ ih => exact .semi_congr (.refl _) ih
  | swap φ ψ R =>
      exact .trans (.symm (.semi_assoc (.form ψ) (.form φ) (semiList R)))
        (.trans (.semi_congr (.semi_comm (.form ψ) (.form φ)) (.refl _))
          (.semi_assoc (.form φ) (.form ψ) (semiList R)))
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private theorem isCommaContext_equiv_commaList {Γ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) : IPLContextEquiv Γ (commaList (iplContextFormulas Γ)) := by
  induction hΓ with
  | form φ => exact .symm (.comma_empty_right (.form φ))
  | empty => exact .refl iplEmpty
  | comma _ _ ih₁ ih₂ =>
      exact .trans (.comma_congr ih₁ ih₂) (commaList_append _ _)

private theorem isSemiContext_equiv_semiList {Δ : PropContext (iplAlphabet A)}
    (hΔ : IsSemiContext Δ) : IPLContextEquiv Δ (semiList (iplContextFormulas Δ)) := by
  induction hΔ with
  | form ψ => exact .symm (.semi_empty_right (.form ψ))
  | empty => exact .refl iplEmpty
  | semi _ _ ih₁ ih₂ =>
      exact .trans (.semi_congr ih₁ ih₂) (semiList_append _ _)

private theorem list_exists_perm_cons {α : Type*} {x : α} {L : List α} (h : x ∈ L) :
    ∃ L', L.Perm (x :: L') := by
  induction L with
  | nil => nomatch h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · exact ⟨ys, .refl _⟩
      · rcases ih hmem with ⟨L', hp⟩
        exact ⟨y :: L', (hp.cons y).trans (List.Perm.swap x y L')⟩

private theorem extract_left_mem {ξ : PropExpr (iplBotAlphabet A)}
    {L₀' : Multiset (PropExpr (iplBotAlphabet A))} {L : List (PropExpr (iplAlphabet A))}
    (heq : ξ ::ₘ L₀' = (Multiset.ofList L).map embIPLToBot) :
    ∃ (χ : PropExpr (iplAlphabet A)) (L' : List (PropExpr (iplAlphabet A))),
      embIPLToBot χ = ξ ∧ L.Perm (χ :: L') ∧ L₀' = (Multiset.ofList L').map embIPLToBot := by
  classical
  have hmem : ξ ∈ (Multiset.ofList L).map embIPLToBot := heq ▸ Multiset.mem_cons_self _ _
  rcases Multiset.mem_map.mp hmem with ⟨χ, hχm, rfl⟩
  have hχ : χ ∈ L := Multiset.mem_coe.mp hχm
  rcases list_exists_perm_cons hχ with ⟨L', hp⟩
  have hmap : (Multiset.ofList L).map embIPLToBot =
      embIPLToBot χ ::ₘ (Multiset.ofList L').map embIPLToBot := by
    rw [Multiset.coe_eq_coe.mpr hp]; rfl
  rw [hmap] at heq
  exact ⟨χ, L', rfl, hp, (Multiset.cons_inj_right _).mp heq⟩

private theorem extract_right_mem {ξ : PropExpr (iplBotAlphabet A)} (hne : ξ ≠ iplBot)
    {R₀' : Multiset (PropExpr (iplBotAlphabet A))} {R : List (PropExpr (iplAlphabet A))} {k : ℕ}
    (heq : ξ ::ₘ R₀' = (Multiset.ofList R).map embIPLToBot + Multiset.replicate k iplBot) :
    ∃ (χ : PropExpr (iplAlphabet A)) (R' : List (PropExpr (iplAlphabet A))),
      embIPLToBot χ = ξ ∧ R.Perm (χ :: R') ∧
        R₀' = (Multiset.ofList R').map embIPLToBot + Multiset.replicate k iplBot := by
  classical
  have hmem : ξ ∈ (Multiset.ofList R).map embIPLToBot + Multiset.replicate k iplBot :=
    heq ▸ Multiset.mem_cons_self _ _
  have hmemL : ξ ∈ (Multiset.ofList R).map embIPLToBot :=
    (Multiset.mem_add.mp hmem).resolve_right fun hr ↦ hne (Multiset.eq_of_mem_replicate hr)
  rcases Multiset.mem_map.mp hmemL with ⟨χ, hχm, rfl⟩
  have hχ : χ ∈ R := Multiset.mem_coe.mp hχm
  rcases list_exists_perm_cons hχ with ⟨R', hp⟩
  have hmap : (Multiset.ofList R).map embIPLToBot + Multiset.replicate k iplBot =
      embIPLToBot χ ::ₘ ((Multiset.ofList R').map embIPLToBot + Multiset.replicate k iplBot) := by
    rw [Multiset.coe_eq_coe.mpr hp, ← Multiset.cons_coe, Multiset.map_cons, Multiset.cons_add]
  rw [hmap] at heq
  exact ⟨χ, R', rfl, hp, (Multiset.cons_inj_right _).mp heq⟩

private theorem decode_rjPlusFormProves_to_ljPlusProves
    {L₀ R₀ : Multiset (PropExpr (iplBotAlphabet A))} (hd : RJPlusFormProves L₀ R₀) :
    ∀ (L R : List (PropExpr (iplAlphabet A))) (k : ℕ),
      L₀ = (Multiset.ofList L).map embIPLToBot →
      R₀ = (Multiset.ofList R).map embIPLToBot + Multiset.replicate k iplBot →
      LJPlusProves (commaList L) (semiList R) := by
  induction hd with
  | @cont φ₀ L₀' R₀' _ ih =>
      intro L R k hL hR
      rcases extract_left_mem hL with ⟨α, L', rfl, hpL, hL'⟩
      have hprem := ih (α :: α :: L') R k (by rw [hL']; rfl) hR
      exact .exch (commaList_perm hpL) (.refl _) (.cL α hprem)
  | taut φ₀ L₀' R₀' =>
      intro L R k hL hR
      rcases extract_left_mem hL with ⟨α, L', hα_eq, hpL, _⟩
      rcases extract_right_mem (hα_eq ▸ embIPLToBot_ne_bot α) hR with ⟨α', R', heq, hpR, _⟩
      have hα : α' = α := embIPLToBot_injective (heq.trans hα_eq.symm)
      rw [hα] at hpR
      exact .exch (commaList_perm hpL)
        (.trans (semiList_perm hpR) (.semi_comm (.form α) (semiList R')))
        (.ax α (commaList L') (semiList R'))
  | botL L₀' R₀' =>
      intro L _ _ hL _
      rcases extract_left_mem hL with ⟨α, _, hbot, _, _⟩
      exact False.elim (embIPLToBot_ne_bot α hbot)
  | andL φ₀ ψ₀ _ ih =>
      intro L R k hL hR
      rcases extract_left_mem hL with ⟨χ, L', heq, hpL, hL'⟩
      rcases embIPLToBot_eq_and_inv heq with ⟨α, β, rfl, rfl, rfl⟩
      have hprem := ih (α :: β :: L') R k (by rw [hL']; rfl) hR
      exact .exch (commaList_perm hpL) (.refl _) (.andL α β hprem)
  | andR φ₀ ψ₀ _ _ ih₁ ih₂ =>
      intro L R k hL hR
      have hne : iplBotAnd φ₀ ψ₀ ≠ iplBot := by intro h; nomatch h
      rcases extract_right_mem hne hR with ⟨χ, R', heq, hpR, hR'⟩
      rcases embIPLToBot_eq_and_inv heq with ⟨α, β, rfl, rfl, rfl⟩
      have h₁ : LJPlusProves (commaList L) (iplSemi (semiList R') (.form α)) :=
        .exch (.refl _) (.semi_comm (semiList R') (.form α))
          (ih₁ L (α :: R') k hL (by rw [hR']; rfl))
      have h₂ : LJPlusProves (commaList L) (iplSemi (semiList R') (.form β)) :=
        .exch (.refl _) (.semi_comm (semiList R') (.form β))
          (ih₂ L (β :: R') k hL (by rw [hR']; rfl))
      exact .exch (.refl _)
        (.trans (semiList_perm hpR) (.semi_comm (.form (iplAnd α β)) (semiList R')))
        (.andR α β h₁ h₂)
  | orL φ₀ ψ₀ _ _ ih₁ ih₂ =>
      intro L R k hL hR
      rcases extract_left_mem hL with ⟨χ, L', heq, hpL, hL'⟩
      rcases embIPLToBot_eq_or_inv heq with ⟨α, β, rfl, rfl, rfl⟩
      have h₁ := ih₁ (α :: L') R k (by rw [hL']; rfl) hR
      have h₂ := ih₂ (β :: L') R k (by rw [hL']; rfl) hR
      exact .exch (commaList_perm hpL) (.refl _) (.orL α β h₁ h₂)
  | orR φ₀ ψ₀ _ ih =>
      intro L R k hL hR
      have hne : iplBotOr φ₀ ψ₀ ≠ iplBot := by intro h; nomatch h
      rcases extract_right_mem hne hR with ⟨χ, R', heq, hpR, hR'⟩
      rcases embIPLToBot_eq_or_inv heq with ⟨α, β, rfl, rfl, rfl⟩
      have hprem := ih L (α :: β :: R') k hL (by rw [hR']; rfl)
      exact .exch (.refl _) (semiList_perm hpR) (.orR α β hprem)
  | impL φ₀ ψ₀ _ _ ih₁ ih₂ =>
      intro L R k hL hR
      rcases extract_left_mem hL with ⟨χ, L', heq, hpL, hL'⟩
      rcases embIPLToBot_eq_imp_inv heq with ⟨α, β, rfl, rfl, rfl⟩ | ⟨α, rfl, rfl, rfl⟩
      · have h₁ : LJPlusProves (commaList L') (iplSemi (semiList R) (.form α)) :=
          .exch (.refl _) (.semi_comm (semiList R) (.form α))
            (ih₁ L' (α :: R) k hL' (by rw [hR]; rfl))
        have h₂ := ih₂ (β :: L') R k (by rw [hL']; rfl) hR
        exact .exch (commaList_perm hpL) (.refl _) (.impL α β h₁ h₂)
      · have h₁ : LJPlusProves (commaList L') (iplSemi (semiList R) (.form α)) :=
          .exch (.refl _) (.semi_comm (semiList R) (.form α))
            (ih₁ L' (α :: R) k hL' (by rw [hR]; rfl))
        exact .exch (commaList_perm hpL) (.refl _) (.negL α h₁)
  | impR φ₀ ψ₀ _ ih =>
      intro L R k hL hR
      have hne : iplBotImp φ₀ ψ₀ ≠ iplBot := by intro h; nomatch h
      rcases extract_right_mem hne hR with ⟨χ, R', heq, hpR, _⟩
      rcases embIPLToBot_eq_imp_inv heq with ⟨α, β, rfl, rfl, rfl⟩ | ⟨α, rfl, rfl, rfl⟩
      · have hprem : LJPlusProves (iplComma (commaList L) (.form α)) (.form β) :=
          .exch (.comma_comm (commaList L) (.form α)) (.symm (.semi_empty_right (.form β)))
            (ih (α :: L) [β] 0 (by rw [hL]; rfl) rfl)
        exact .exch (.refl _) (semiList_perm hpR) (.impR α β hprem)
      · have hprem : LJPlusProves (iplComma (.form α) (commaList L)) iplEmpty :=
          ih (α :: L) [] 1 (by rw [hL]; rfl) rfl
        exact .exch (.refl _)
          (.trans (semiList_perm hpR) (.semi_comm (.form (iplNeg α)) (semiList R')))
          (.negR α hprem)

private theorem botContextFormulas_embIPLLeftCtx {Γ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) :
    ∃ k : ℕ, Multiset.ofList (botContextFormulas (embIPLLeftCtx Γ)) =
      (Multiset.ofList (iplContextFormulas Γ)).map embIPLToBot +
        Multiset.replicate k iplBotTop := by
  induction hΓ with
  | form φ => exact ⟨0, by simp⟩
  | empty => exact ⟨1, by simp⟩
  | comma _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨k₁, hk₁⟩; rcases ih₂ with ⟨k₂, hk₂⟩
      refine ⟨k₁ + k₂, ?_⟩
      rw [embIPLLeftCtx_comma, botContextFormulas_comma, ← Multiset.coe_add, hk₁, hk₂,
        iplContextFormulas_comma, ← Multiset.coe_add, Multiset.map_add, Multiset.replicate_add]
      ac_rfl

private theorem botContextFormulas_embIPLRightCtx {Δ : PropContext (iplAlphabet A)}
    (hΔ : IsSemiContext Δ) :
    ∃ k : ℕ, Multiset.ofList (botContextFormulas (embIPLRightCtx Δ)) =
      (Multiset.ofList (iplContextFormulas Δ)).map embIPLToBot + Multiset.replicate k iplBot := by
  induction hΔ with
  | form ψ => exact ⟨0, by simp⟩
  | empty => exact ⟨1, by simp⟩
  | semi _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨k₁, hk₁⟩; rcases ih₂ with ⟨k₂, hk₂⟩
      refine ⟨k₁ + k₂, ?_⟩
      rw [embIPLRightCtx_semi, botContextFormulas_semi, ← Multiset.coe_add, hk₁, hk₂,
        iplContextFormulas_semi, ← Multiset.coe_add, Multiset.map_add, Multiset.replicate_add]
      ac_rfl

private theorem strip_replicate_topL {L R : Multiset (PropExpr (iplBotAlphabet A))} :
    ∀ k : ℕ, RJPlusFormProves (L + Multiset.replicate k iplBotTop) R → RJPlusFormProves L R
  | 0, h => by simpa using h
  | k + 1, h => by
      rw [Multiset.replicate_succ, Multiset.add_cons] at h
      exact strip_replicate_topL k h.inv_topL

/-- Completeness of `LJPlusProves` for `IPLSequentValid` across any world universe `u'`. -/
theorem ljPlusProves_of_iplSequentValid {Γ Δ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) (hΔ : IsSemiContext Δ)
    (hval : IPLSequentValid.{u, u'} Γ Δ) : LJPlusProves Γ Δ := by
  have hval_emb := (iplSequentValid_iff_valid_emb.{u, u'} hΓ hΔ).mp hval
  have hform := rjPlusFormProves_context_of_valid.{u, u'} hΓ.embIPLLeftCtx hΔ.embIPLRightCtx
    hval_emb
  rcases botContextFormulas_embIPLLeftCtx hΓ with ⟨kL, hkL⟩
  rcases botContextFormulas_embIPLRightCtx hΔ with ⟨kR, hkR⟩
  rw [hkL] at hform
  have hform' := strip_replicate_topL kL hform
  have hlj := decode_rjPlusFormProves_to_ljPlusProves hform'
    (iplContextFormulas Γ) (iplContextFormulas Δ) kR rfl hkR
  exact .exch (isCommaContext_equiv_commaList hΓ) (isSemiContext_equiv_semiList hΔ) hlj

/-- Soundness and completeness of `LJPlusProves` for `IPLSequentValid`. -/
theorem ljPlusProves_iff_iplSequentValid {Γ Δ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) (hΔ : IsSemiContext Δ) :
    LJPlusProves Γ Δ ↔ IPLSequentValid.{u, u'} Γ Δ :=
  ⟨LJPlusProves.sound_ipl, ljPlusProves_of_iplSequentValid hΓ hΔ⟩

/-- Equivalence of `RJPlusProves` (at world `w` under `embIPLLeftCtx`/`embIPLRightCtx`) and
`LJPlusProves` without nonemptiness or countability assumptions. -/
theorem rjPlusProves_iff_ljPlusProves_emb (w : V) {Γ Δ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) (hΔ : IsSemiContext Δ) :
    RJPlusProves {iplSatCtx w (embIPLLeftCtx Γ)} {iplSatCtx w (embIPLRightCtx Δ)} ↔
      LJPlusProves Γ Δ := by
  rw [← iplFrameSemantics_valid_iff_rjPlusProves.{u, w, 0} w hΓ.embIPLLeftCtx hΔ.embIPLRightCtx,
    ← iplSequentValid_iff_valid_emb.{u, 0} hΓ hΔ, ljPlusProves_iff_iplSequentValid.{u, 0} hΓ hΔ]

/-- Equivalence of `RJProves` (at world `w` over `[Infinite V]`) and `LJPlusProves`. -/
theorem rjProves_iff_ljPlusProves_emb [Infinite V] (w : V) {Γ Δ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) (hΔ : IsSemiContext Δ) :
    RJProves {iplSatCtx w (embIPLLeftCtx Γ)} {iplSatCtx w (embIPLRightCtx Δ)} ↔
      LJPlusProves Γ Δ :=
  (rjProves_iff_rjPlusProves w hΓ.embIPLLeftCtx hΔ.embIPLRightCtx).trans
    (rjPlusProves_iff_ljPlusProves_emb w hΓ hΔ)

/-- Completeness of Gentzen's `LJ`: if `Γ ⊩_IPL Δ` for a comma-built antecedent `Γ` and an `LJ`
succedent `Δ`, then `Γ ⊢_LJ Δ`. -/
theorem ljProves_of_iplSequentValid {Γ Δ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) (hΔ : IsLJSuccedent Δ)
    (hval : IPLSequentValid.{u, u'} Γ Δ) : LJProves Γ Δ :=
  (ljProves_iff_ljPlusProves_succedent hΓ hΔ).mpr
    (ljPlusProves_of_iplSequentValid hΓ hΔ.isSemiContext hval)

/-- Soundness and completeness of Gentzen's `LJ` for `IPLSequentValid` on `LJ` sequents. -/
theorem ljProves_iff_iplSequentValid {Γ Δ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) (hΔ : IsLJSuccedent Δ) :
    LJProves Γ Δ ↔ IPLSequentValid.{u, u'} Γ Δ :=
  ⟨LJProves.sound_ipl, ljProves_of_iplSequentValid hΓ hΔ⟩

/-- Formula-level completeness of `LJ`: every IPL-valid formula `φ` is provable from `∅` in `LJ`. -/
theorem ljProves_complete_ipl_form {φ : PropExpr (iplAlphabet A)}
    (hval : IPLSequentValid.{u, u'} iplEmpty (.form φ)) : LJProves iplEmpty (.form φ) :=
  ljProves_of_iplSequentValid .empty (isLJSuccedent_form φ) hval

end AnalyticDecodingAndCompleteness

end Papers.arxiv_2301_02125
