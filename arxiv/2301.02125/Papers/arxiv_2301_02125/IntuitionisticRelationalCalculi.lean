module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v3,
   https://arxiv.org/abs/2301.02125v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02125.IntuitionisticSemantics
public import Papers.arxiv_2301_02125.BasicRelationalCalculi

import Mathlib.Tactic.FinCases

/-!
# Intuitionistic Relational Calculus $\mathrm{RJ}$ and World-Independence Splitting

Formalizes context predicates over `iplBotAlphabet`, world-variable renaming and substitution
$\Pi[x \mapsto y]$, the relational calculus $\mathrm{RJ}$ (Definition 6.15, Figure 13), its
soundness and structural properties (world-permutation equivariance and weakening), and semantic
admissibility of world-independent rule splitting from Section 6.4 of Alexander V. Gheorghiu and
David J. Pym, *Defining Logical Systems via Algebraic Constraints on Proofs* (`arXiv:2301.02125v3`).

## Main declarations

- Context predicates over `iplBotAlphabet`: `IsBotCommaContext`, `IsBotSemiContext`,
  `botContextFormulas`, `IsCommaContext.embIPLLeftCtx`, `IsSemiContext.embIPLRightCtx`,
  `IsBotCommaContext.sat_iff`, `IsBotSemiContext.sat_iff`.
- World renaming and substitution: `relabel_iplAccAtom`, `relabel_iplSatCtx`, `relabel_iplSatForm`,
  `substWorldMap`, `substWorldMultiset`, `IsSatCleanAt`, `IsSatCleanAll`.
- Relational calculus $\mathrm{RJ}$: `RJProves`, `RJProves.sound_meta`,
  `RJProves.sound_iplFrameSemantics`, `RJProves.equivPerm`, `RJProves.weaken`.
- World-independence rule splitting: `worldIndependent_rule_split_meta`.

## Source correspondence

- `main.tex` (Section 6.4, , Definition of
  $\mathrm{RJ}$ and ): `RJProves`, `RJProves.sound_meta`,
  `RJProves.sound_iplFrameSemantics`, `RJProves.equivPerm`, `RJProves.weaken`.
- `main.tex` (Section 6.4, rule-splitting discussion after
  Definition of World-independence, lines 2039–2049): `worldIndependent_rule_split_meta`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v w u'
open FirstOrder FirstOrder.Language

/-! ### Context Predicates over `iplBotAlphabet` -/

section BotContexts
variable {A : Type u}

/-- Contexts over `iplBotAlphabet A` built solely from formulas and `,` (`iplBotComma`). -/
inductive IsBotCommaContext : PropContext (iplBotAlphabet A) → Prop
  | form (φ : PropExpr (iplBotAlphabet A)) : IsBotCommaContext (.form φ)
  | comma {Γ₁ Γ₂ : PropContext (iplBotAlphabet A)} :
      IsBotCommaContext Γ₁ → IsBotCommaContext Γ₂ → IsBotCommaContext (iplBotComma Γ₁ Γ₂)

/-- Contexts over `iplBotAlphabet A` built solely from formulas and `;` (`iplBotSemi`). -/
inductive IsBotSemiContext : PropContext (iplBotAlphabet A) → Prop
  | form (φ : PropExpr (iplBotAlphabet A)) : IsBotSemiContext (.form φ)
  | semi {Δ₁ Δ₂ : PropContext (iplBotAlphabet A)} :
      IsBotSemiContext Δ₁ → IsBotSemiContext Δ₂ → IsBotSemiContext (iplBotSemi Δ₁ Δ₂)

/-- Antecedent embedding `embIPLLeftCtx` maps `IsCommaContext` into `IsBotCommaContext`. -/
theorem IsCommaContext.embIPLLeftCtx {Γ : PropContext (iplAlphabet A)} (h : IsCommaContext Γ) :
    IsBotCommaContext (embIPLLeftCtx Γ) := by
  induction h with
  | form φ => exact .form (embIPLToBot φ)
  | empty => exact .form iplBotTop
  | comma _ _ ih₁ ih₂ => exact .comma ih₁ ih₂

/-- Succedent embedding `embIPLRightCtx` maps `IsSemiContext` into `IsBotSemiContext`. -/
theorem IsSemiContext.embIPLRightCtx {Δ : PropContext (iplAlphabet A)} (h : IsSemiContext Δ) :
    IsBotSemiContext (embIPLRightCtx Δ) := by
  induction h with
  | form φ => exact .form (embIPLToBot φ)
  | empty => exact .form iplBot
  | semi _ _ ih₁ ih₂ => exact .semi ih₁ ih₂

/-- Ordered list of leaf formulas occurring in a context over `iplBotAlphabet A`. -/
def botContextFormulas : PropContext (iplBotAlphabet A) → List (PropExpr (iplBotAlphabet A))
  | .form φ => [φ]
  | .ctor .comma args | .ctor .semi args =>
      botContextFormulas (args ⟨0, Nat.zero_lt_two⟩) ++
        botContextFormulas (args ⟨1, Nat.one_lt_two⟩)

@[simp] theorem botContextFormulas_form (φ : PropExpr (iplBotAlphabet A)) :
    botContextFormulas (.form φ) = [φ] := rfl
@[simp] theorem botContextFormulas_comma (Γ₁ Γ₂ : PropContext (iplBotAlphabet A)) :
    botContextFormulas (iplBotComma Γ₁ Γ₂) = botContextFormulas Γ₁ ++ botContextFormulas Γ₂ := rfl
@[simp] theorem botContextFormulas_semi (Δ₁ Δ₂ : PropContext (iplBotAlphabet A)) :
    botContextFormulas (iplBotSemi Δ₁ Δ₂) = botContextFormulas Δ₁ ++ botContextFormulas Δ₂ := rfl

/-- Satisfaction of a comma-built context is conjunction over `botContextFormulas`. -/
theorem IsBotCommaContext.sat_iff {M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)}
    {w : M.frame.World} {Γ : PropContext (iplBotAlphabet A)} (hΓ : IsBotCommaContext Γ) :
    iplContextSat M w Γ ↔ ∀ φ ∈ botContextFormulas Γ, iplExprSat M w φ := by
  induction hΓ with
  | form φ => simp
  | comma _ _ ih₁ ih₂ =>
      simp only [iplContextSat_comma, botContextFormulas_comma, List.mem_append, ih₁, ih₂]
      exact ⟨fun ⟨h₁, h₂⟩ φ h ↦ h.elim (h₁ φ) (h₂ φ),
        fun h ↦ ⟨fun φ h₁ ↦ h φ (Or.inl h₁), fun φ h₂ ↦ h φ (Or.inr h₂)⟩⟩

/-- Satisfaction of a semicolon-built context is disjunction over `botContextFormulas`. -/
theorem IsBotSemiContext.sat_iff {M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)}
    {w : M.frame.World} {Δ : PropContext (iplBotAlphabet A)} (hΔ : IsBotSemiContext Δ) :
    iplContextSat M w Δ ↔ ∃ ψ ∈ botContextFormulas Δ, iplExprSat M w ψ := by
  induction hΔ with
  | form φ => simp
  | semi _ _ ih₁ ih₂ =>
      simp only [iplContextSat_semi, botContextFormulas_semi, List.mem_append, ih₁, ih₂]
      exact ⟨fun h ↦ h.elim (fun ⟨ψ, h₁, hs⟩ ↦ ⟨ψ, Or.inl h₁, hs⟩)
        (fun ⟨ψ, h₂, hs⟩ ↦ ⟨ψ, Or.inr h₂, hs⟩),
        fun ⟨ψ, h, hs⟩ ↦ h.elim (fun h₁ ↦ Or.inl ⟨ψ, h₁, hs⟩) (fun h₂ ↦ Or.inr ⟨ψ, h₂, hs⟩)⟩
end BotContexts

/-! ### World Renaming and Substitution -/

section WorldSubstitution
variable {A : Type u} {V : Type w} {V' : Type*}

/-- Relabeling free world variables in an accessibility atom `iplAccAtom x y`. -/
@[simp] theorem relabel_iplAccAtom (f : V → V') (x y : V) :
    (iplAccAtom (A := A) x y).relabel f = iplAccAtom (f x) (f y) := by
  change (BoundedMetaFormula.atom (L := iplFusionLang A)
      (FusionRel.frameRel ModalFrameRel.acc) ![.var (.inl x), .var (.inl y)]).relabel f =
    BoundedMetaFormula.atom (L := iplFusionLang A)
      (FusionRel.frameRel ModalFrameRel.acc) ![.var (.inl (f x)), .var (.inl (f y))]
  rw [BoundedMetaFormula.relabel_atom]
  congr 1; ext i; fin_cases i <;> rfl

/-- Relabeling free world variables in a context-satisfaction atom `iplSatCtx x Γ`. -/
@[simp] theorem relabel_iplSatCtx (f : V → V') (x : V) (Γ : PropContext (iplBotAlphabet A)) :
    (iplSatCtx x Γ).relabel f = iplSatCtx (f x) Γ := by
  change (BoundedMetaFormula.atom (L := iplFusionLang A) FusionRel.sat
      ![(Term.var x).relabel Sum.inl,
        (Γ.toFusionTerm (F := modalFrameLang)).relabel Sum.inl]).relabel f =
    BoundedMetaFormula.atom (L := iplFusionLang A) FusionRel.sat
      ![(Term.var (f x)).relabel Sum.inl,
        (Γ.toFusionTerm (F := modalFrameLang)).relabel Sum.inl]
  rw [BoundedMetaFormula.relabel_atom]
  congr 1; ext i; fin_cases i
  · rfl
  · dsimp
    rw [Term.relabel_relabel, propContext_toFusionTerm_relabel, propContext_toFusionTerm_relabel]

/-- Relabeling free world variables in a formula-satisfaction atom `iplSatForm x φ`. -/
@[simp] theorem relabel_iplSatForm (f : V → V') (x : V) (φ : PropExpr (iplBotAlphabet A)) :
    (iplSatForm x φ).relabel f = iplSatForm (f x) φ := relabel_iplSatCtx f x (.form φ)

/-- Composition law for `BoundedMetaFormula.relabel`. -/
theorem BoundedMetaFormula.relabel_relabel {L : FirstOrder.Language} {W₁ W₂ W₃ : Type*}
    (f : W₁ → W₂) (g : W₂ → W₃) :
    ∀ {k : ℕ} (φ : BoundedMetaFormula L W₁ k), (φ.relabel f).relabel g = φ.relabel (g ∘ f)
  | _, .atom _ _ => by
      simp only [BoundedMetaFormula.relabel_atom, Term.relabel_relabel]
      congr 1; ext i; congr 1; ext z; rcases z with a | j <;> rfl
  | _, .bot => rfl
  | _, .and φ ψ => by
      simp [BoundedMetaFormula.relabel_relabel f g φ, BoundedMetaFormula.relabel_relabel f g ψ]
  | _, .or φ ψ => by
      simp [BoundedMetaFormula.relabel_relabel f g φ, BoundedMetaFormula.relabel_relabel f g ψ]
  | _, .imp φ ψ => by
      simp [BoundedMetaFormula.relabel_relabel f g φ, BoundedMetaFormula.relabel_relabel f g ψ]
  | _, .all φ => by simp [BoundedMetaFormula.relabel_relabel f g φ]
  | _, .ex φ => by simp [BoundedMetaFormula.relabel_relabel f g φ]

/-- Free variables of a relabeled `BoundedMetaFormula`. -/
theorem BoundedMetaFormula.freeVars_relabel {L : FirstOrder.Language} {W₁ W₂ : Type*}
    (f : W₁ → W₂) :
    ∀ {k : ℕ} (φ : BoundedMetaFormula L W₁ k), (φ.relabel f).freeVars = f '' φ.freeVars
  | _, .atom _ _ => by
      have hterm : ∀ {k : ℕ} (t : L.Term (W₁ ⊕ Fin k)),
          termFreeVars (t.relabel (Sum.map f id)) = f '' termFreeVars t := by
        intro k t; induction t with
        | var z => rcases z with a | j <;> simp
        | func _ args ih =>
            change (⋃ i, termFreeVars ((args i).relabel (Sum.map f id))) =
              f '' ⋃ i, termFreeVars (args i)
            rw [Set.image_iUnion]; simp only [ih]
      rw [BoundedMetaFormula.relabel_atom, BoundedMetaFormula.freeVars_atom,
        BoundedMetaFormula.freeVars_atom, Set.image_iUnion]
      simp only [hterm]
  | _, .bot => by simp
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => by
      simp [BoundedMetaFormula.freeVars_relabel f φ,
        BoundedMetaFormula.freeVars_relabel f ψ, Set.image_union]
  | _, .all φ | _, .ex φ => by simp [BoundedMetaFormula.freeVars_relabel f φ]

/-- Congruence of `BoundedMetaFormula.relabel` for maps agreeing on `freeVars`. -/
theorem BoundedMetaFormula.relabel_congr_freeVars {L : FirstOrder.Language} {W₁ W₂ : Type*}
    {f g : W₁ → W₂} :
    ∀ {k : ℕ} (φ : BoundedMetaFormula L W₁ k),
      (∀ z ∈ φ.freeVars, f z = g z) → φ.relabel f = φ.relabel g
  | _, .atom _ ts, h => by
      have hterm : ∀ {k : ℕ} (t : L.Term (W₁ ⊕ Fin k)),
          (∀ z ∈ termFreeVars t, f z = g z) →
          t.relabel (Sum.map f id) = t.relabel (Sum.map g id) := by
        intro k t ht; induction t with
        | var z =>
            rcases z with a | j
            · simp [ht a (by simp)]
            · rfl
        | func _ _ ih =>
            simp only [Term.relabel]; congr 1; ext j
            exact ih j fun z hz ↦ ht z (Set.mem_iUnion.mpr ⟨j, hz⟩)
      simp only [BoundedMetaFormula.relabel_atom]; congr 1; ext i
      exact hterm (ts i) fun z hz ↦ h z (Set.mem_iUnion.mpr ⟨i, hz⟩)
  | _, .bot, _ => rfl
  | _, .and φ ψ, h => by
      simp [BoundedMetaFormula.relabel_congr_freeVars φ fun z hz ↦ h z (Or.inl hz),
        BoundedMetaFormula.relabel_congr_freeVars ψ fun z hz ↦ h z (Or.inr hz)]
  | _, .or φ ψ, h => by
      simp [BoundedMetaFormula.relabel_congr_freeVars φ fun z hz ↦ h z (Or.inl hz),
        BoundedMetaFormula.relabel_congr_freeVars ψ fun z hz ↦ h z (Or.inr hz)]
  | _, .imp φ ψ, h => by
      simp [BoundedMetaFormula.relabel_congr_freeVars φ fun z hz ↦ h z (Or.inl hz),
        BoundedMetaFormula.relabel_congr_freeVars ψ fun z hz ↦ h z (Or.inr hz)]
  | _, .all φ, h => by simp [BoundedMetaFormula.relabel_congr_freeVars φ h]
  | _, .ex φ, h => by simp [BoundedMetaFormula.relabel_congr_freeVars φ h]

/-- Congruence of multiset `BoundedMetaFormula.relabel` for maps agreeing on free variables. -/
theorem map_relabel_eq_of_eqOn {L : FirstOrder.Language} {W₁ W₂ : Type*}
    {f g : W₁ → W₂} {L₀ : Multiset (MetaFormula L W₁)}
    (h : ∀ φ ∈ L₀, ∀ z ∈ φ.freeVars, f z = g z) :
    L₀.map (BoundedMetaFormula.relabel f) = L₀.map (BoundedMetaFormula.relabel g) := by
  induction L₀ using Multiset.induction_on with
  | empty => rfl
  | cons φ L' ih =>
      simp only [Multiset.map_cons]
      rw [BoundedMetaFormula.relabel_congr_freeVars φ (h φ (Multiset.mem_cons_self _ _)),
        ih fun ψ hψ ↦ h ψ (Multiset.mem_cons_of_mem hψ)]

/-- World-variable substitution map `[x ↦ y]` fixing all variables distinct from `x`. -/
noncomputable def substWorldMap (x y z : V) : V := by
  classical exact if z = x then y else z

@[simp] theorem substWorldMap_self (x y : V) : substWorldMap x y x = y := by simp [substWorldMap]

/-- Values of `substWorldMap x y` away from `x`. -/
theorem substWorldMap_of_ne {x y z : V} (h : z ≠ x) : substWorldMap x y z = z := by
  simp [substWorldMap, h]

@[simp] theorem substWorldMap_same (x : V) : substWorldMap x x = id := by
  ext z; by_cases h : z = x <;> simp [substWorldMap, h]

/-- Multiset world-variable substitution `L₀[x ↦ y]` relabeling free occurrences of `x` to `y`. -/
noncomputable def substWorldMultiset (x y : V)
    (L₀ : Multiset (MetaFormula (iplFusionLang A) V)) :
    Multiset (MetaFormula (iplFusionLang A) V) :=
  L₀.map (BoundedMetaFormula.relabel (substWorldMap x y))

@[simp] theorem substWorldMultiset_zero (x y : V) :
    substWorldMultiset (A := A) x y 0 = 0 := rfl
@[simp] theorem substWorldMultiset_cons (x y : V) (φ : MetaFormula (iplFusionLang A) V)
    (L₀ : Multiset (MetaFormula (iplFusionLang A) V)) :
    substWorldMultiset x y (φ ::ₘ L₀) =
      φ.relabel (substWorldMap x y) ::ₘ substWorldMultiset x y L₀ :=
  Multiset.map_cons _ _ _
@[simp] theorem substWorldMultiset_add (x y : V)
    (L₁ L₂ : Multiset (MetaFormula (iplFusionLang A) V)) :
    substWorldMultiset x y (L₁ + L₂) = substWorldMultiset x y L₁ + substWorldMultiset x y L₂ :=
  Multiset.map_add _ _ _
@[simp] theorem substWorldMultiset_same (x : V)
    (L₀ : Multiset (MetaFormula (iplFusionLang A) V)) :
    substWorldMultiset x x L₀ = L₀ := by simp [substWorldMultiset]

/-- Every formula in `L₀` mentioning `x` is a context-satisfaction atom `(x : Γ)`. -/
def IsSatCleanAt (x : V) (L₀ : Multiset (MetaFormula (iplFusionLang A) V)) : Prop :=
  ∀ χ ∈ L₀, x ∈ χ.freeVars → ∃ Γ, χ = iplSatCtx x Γ

/-- Every formula in `L₀` is either a context-satisfaction atom `(z : Γ)` or `.bot`. -/
def IsSatCleanAll (L₀ : Multiset (MetaFormula (iplFusionLang A) V)) : Prop :=
  ∀ χ ∈ L₀, (∃ z Γ, χ = iplSatCtx z Γ) ∨ χ = .bot

/-- `IsSatCleanAll` implies `IsSatCleanAt x` at every world variable `x`. -/
theorem IsSatCleanAll.at_world {L₀ : Multiset (MetaFormula (iplFusionLang A) V)}
    (h : IsSatCleanAll L₀) (x : V) : IsSatCleanAt x L₀ := by
  intro χ hχ hx
  rcases h χ hχ with ⟨z, Γ, rfl⟩ | rfl
  · rw [freeVars_iplSatCtx, Set.mem_singleton_iff] at hx; subst hx; exact ⟨Γ, rfl⟩
  · simp at hx

/-- `IsSatCleanAll` is closed under multiset addition. -/
theorem IsSatCleanAll.add {L₁ L₂ : Multiset (MetaFormula (iplFusionLang A) V)}
    (h₁ : IsSatCleanAll L₁) (h₂ : IsSatCleanAll L₂) : IsSatCleanAll (L₁ + L₂) :=
  fun χ hχ ↦ (Multiset.mem_add.mp hχ).elim (h₁ χ) (h₂ χ)

/-- `IsSatCleanAll` is closed under world-variable relabeling. -/
theorem IsSatCleanAll.relabel {L₀ : Multiset (MetaFormula (iplFusionLang A) V)}
    (h : IsSatCleanAll L₀) (f : V → V) :
    IsSatCleanAll (L₀.map (BoundedMetaFormula.relabel f)) := by
  intro χ hχ
  rcases Multiset.mem_map.mp hχ with ⟨η, hη, rfl⟩
  rcases h η hη with ⟨z, Γ, rfl⟩ | rfl
  · exact Or.inl ⟨f z, Γ, by simp⟩
  · exact Or.inr rfl
end WorldSubstitution

/-! ### Relational Calculus $\mathrm{RJ}$ (Definition 6.15, Figure 13) -/

section RelationalCalculusRJ
variable {A : Type u} {V : Type w}

/-- Provability `L₀ ⊢_{RJ} R₀` in the intuitionistic relational calculus `RJ` with invertible
`,`_L and `;`_R context rules. -/
inductive RJProves :
    Multiset (MetaFormula (iplFusionLang A) V) →
      Multiset (MetaFormula (iplFusionLang A) V) → Prop
  /-- Left contraction `c`. -/
  | cont {Φ : MetaFormula (iplFusionLang A) V} {L₀ R₀} :
      RJProves (Φ ::ₘ Φ ::ₘ L₀) R₀ → RJProves (Φ ::ₘ L₀) R₀
  /-- Identity axiom `taut`. -/
  | taut (Φ : MetaFormula (iplFusionLang A) V) (L₀ R₀) : RJProves (Φ ::ₘ L₀) (Φ ::ₘ R₀)
  /-- Meta-falsum axiom `⊥`. -/
  | bot (L₀ R₀) : RJProves (.bot ::ₘ L₀) R₀
  /-- Reflexivity axiom `ref`: `L₀ ▷ R₀, x R x`. -/
  | ref (x : V) (L₀ R₀) : RJProves L₀ (iplAccAtom x x ::ₘ R₀)
  /-- Conjunction-left `∧_L`. -/
  | andL (x : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJProves (iplSatForm x φ ::ₘ iplSatForm x ψ ::ₘ L₀) R₀ →
      RJProves (iplSatForm x (iplBotAnd φ ψ) ::ₘ L₀) R₀
  /-- Conjunction-right `∧_R`. -/
  | andR (x : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJProves L₀ (iplSatForm x φ ::ₘ R₀) → RJProves L₀ (iplSatForm x ψ ::ₘ R₀) →
      RJProves L₀ (iplSatForm x (iplBotAnd φ ψ) ::ₘ R₀)
  /-- Disjunction-left `∨_L`. -/
  | orL (x : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJProves (iplSatForm x φ ::ₘ L₀) R₀ → RJProves (iplSatForm x ψ ::ₘ L₀) R₀ →
      RJProves (iplSatForm x (iplBotOr φ ψ) ::ₘ L₀) R₀
  /-- Disjunction-right `∨_R`. -/
  | orR (x : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJProves L₀ (iplSatForm x φ ::ₘ iplSatForm x ψ ::ₘ R₀) →
      RJProves L₀ (iplSatForm x (iplBotOr φ ψ) ::ₘ R₀)
  /-- Implication-left `→_L` with witness world `y`. -/
  | impL (x y : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      RJProves L₀ (iplAccAtom x y ::ₘ R₀) →
      RJProves L₀ (iplSatForm y φ ::ₘ R₀) →
      RJProves (iplSatForm y ψ ::ₘ L₀) R₀ →
      RJProves (iplSatForm x (iplBotImp φ ψ) ::ₘ L₀) R₀
  /-- Implication-right `→_R` with fresh world variable `y`. -/
  | impR (x y : V) (φ ψ : PropExpr (iplBotAlphabet A)) {L₀ R₀} :
      y ∉ sequentFreeVars L₀ (iplSatForm x (iplBotImp φ ψ) ::ₘ R₀) →
      RJProves (iplAccAtom x y ::ₘ iplSatForm y φ ::ₘ L₀) (iplSatForm y ψ ::ₘ R₀) →
      RJProves L₀ (iplSatForm x (iplBotImp φ ψ) ::ₘ R₀)
  /-- Context persistence `pers`. -/
  | pers (x y : V) (Γ : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJProves (iplAccAtom x y ::ₘ iplSatCtx x Γ ::ₘ iplSatCtx y Γ ::ₘ L₀) R₀ →
      RJProves (iplAccAtom x y ::ₘ iplSatCtx x Γ ::ₘ L₀) R₀
  /-- Object falsum-left `⊥_L`. -/
  | botL (x : V) {L₀ R₀} : RJProves (.bot ::ₘ L₀) R₀ → RJProves (iplSatForm x iplBot ::ₘ L₀) R₀
  /-- Object falsum-right `⊥_R`. -/
  | botR (x : V) {L₀ R₀} : RJProves L₀ (.bot ::ₘ R₀) → RJProves L₀ (iplSatForm x iplBot ::ₘ R₀)
  /-- Comma-left `,`_L. -/
  | commaL (x : V) (Γ Γ' : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJProves (iplSatCtx x Γ ::ₘ iplSatCtx x Γ' ::ₘ L₀) R₀ →
      RJProves (iplSatCtx x (iplBotComma Γ Γ') ::ₘ L₀) R₀
  /-- Inverse of invertible `,`_L. -/
  | commaLInv (x : V) (Γ Γ' : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJProves (iplSatCtx x (iplBotComma Γ Γ') ::ₘ L₀) R₀ →
      RJProves (iplSatCtx x Γ ::ₘ iplSatCtx x Γ' ::ₘ L₀) R₀
  /-- Semicolon-right `;`_R. -/
  | semiR (x : V) (Δ Δ' : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJProves L₀ (iplSatCtx x Δ ::ₘ iplSatCtx x Δ' ::ₘ R₀) →
      RJProves L₀ (iplSatCtx x (iplBotSemi Δ Δ') ::ₘ R₀)
  /-- Inverse of invertible `;`_R. -/
  | semiRInv (x : V) (Δ Δ' : PropContext (iplBotAlphabet A)) {L₀ R₀} :
      RJProves L₀ (iplSatCtx x (iplBotSemi Δ Δ') ::ₘ R₀) →
      RJProves L₀ (iplSatCtx x Δ ::ₘ iplSatCtx x Δ' ::ₘ R₀)

/-- Semantic laws extracted from any `(iplFusionLang A)`-structure realizing `iplTheory A V`. -/
theorem iplTheory_clauses_realize {M : Type*} [(iplFusionLang A).Structure M] (v : V → M)
    (hΩ : ∀ φ ∈ iplTheory A V, φ.Realize v Fin.elim0) :
    (∀ w : M, Structure.RelMap (L := iplFusionLang A)
      (FusionRel.frameRel ModalFrameRel.acc) ![w, w]) ∧
    (∀ (w u : M) (Γ : PropContext (iplBotAlphabet A)),
      Structure.RelMap (L := iplFusionLang A) (FusionRel.frameRel ModalFrameRel.acc) ![w, u] →
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, (Γ.toFusionTerm (F := modalFrameLang)).realize v] →
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![u, (Γ.toFusionTerm (F := modalFrameLang)).realize v]) ∧
    (∀ (w : M) (φ ψ : PropExpr (iplBotAlphabet A)),
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, ((iplBotAnd φ ψ).toFusionTerm (F := modalFrameLang)).realize v] ↔
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, (φ.toFusionTerm (F := modalFrameLang)).realize v] ∧
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, (ψ.toFusionTerm (F := modalFrameLang)).realize v]) ∧
    (∀ (w : M) (φ ψ : PropExpr (iplBotAlphabet A)),
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, ((iplBotOr φ ψ).toFusionTerm (F := modalFrameLang)).realize v] ↔
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, (φ.toFusionTerm (F := modalFrameLang)).realize v] ∨
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, (ψ.toFusionTerm (F := modalFrameLang)).realize v]) ∧
    (∀ w : M, ¬ Structure.RelMap (L := iplFusionLang A) FusionRel.sat
      ![w, ((iplBot : PropExpr (iplBotAlphabet A)).toFusionTerm (F := modalFrameLang)).realize v]) ∧
    (∀ (w : M) (φ ψ : PropExpr (iplBotAlphabet A)),
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, ((iplBotImp φ ψ).toFusionTerm (F := modalFrameLang)).realize v] ↔
      ∀ u : M,
        Structure.RelMap (L := iplFusionLang A) (FusionRel.frameRel ModalFrameRel.acc) ![w, u] →
        Structure.RelMap (L := iplFusionLang A) FusionRel.sat
          ![u, (φ.toFusionTerm (F := modalFrameLang)).realize v] →
        Structure.RelMap (L := iplFusionLang A) FusionRel.sat
          ![u, (ψ.toFusionTerm (F := modalFrameLang)).realize v]) ∧
    (∀ (w : M) (Γ₁ Γ₂ : PropContext (iplBotAlphabet A)),
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, ((iplBotComma Γ₁ Γ₂).toFusionTerm (F := modalFrameLang)).realize v] ↔
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, (Γ₁.toFusionTerm (F := modalFrameLang)).realize v] ∧
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, (Γ₂.toFusionTerm (F := modalFrameLang)).realize v]) ∧
    (∀ (w : M) (Δ₁ Δ₂ : PropContext (iplBotAlphabet A)),
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, ((iplBotSemi Δ₁ Δ₂).toFusionTerm (F := modalFrameLang)).realize v] ↔
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, (Δ₁.toFusionTerm (F := modalFrameLang)).realize v] ∨
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, (Δ₂.toFusionTerm (F := modalFrameLang)).realize v]) := by
  have hRefl := hΩ (iplReflAx A V) (mem_iplTheory_iff.mpr (by simp))
  have hPers := hΩ (iplPersAx A V) (mem_iplTheory_iff.mpr (by simp))
  have hAndF := hΩ (iplAndFwd A V) (mem_iplTheory_iff.mpr (by simp))
  have hAndB := hΩ (iplAndBwd A V) (mem_iplTheory_iff.mpr (by simp))
  have hOrF := hΩ (iplOrFwd A V) (mem_iplTheory_iff.mpr (by simp))
  have hOrB := hΩ (iplOrBwd A V) (mem_iplTheory_iff.mpr (by simp))
  have hBotF := hΩ (iplBotFwd A V) (mem_iplTheory_iff.mpr (by simp))
  have hImpF := hΩ (iplImpFwd A V) (mem_iplTheory_iff.mpr (by simp))
  have hImpB := hΩ (iplImpBwd A V) (mem_iplTheory_iff.mpr (by simp))
  have hComF := hΩ (iplCommaFwd A V) (mem_iplTheory_iff.mpr (by simp))
  have hComB := hΩ (iplCommaBwd A V) (mem_iplTheory_iff.mpr (by simp))
  have hSemF := hΩ (iplSemiFwd A V) (mem_iplTheory_iff.mpr (by simp))
  have hSemB := hΩ (iplSemiBwd A V) (mem_iplTheory_iff.mpr (by simp))
  have eq2 : ∀ {R : (iplFusionLang A).Relations 2} {f g : Fin 2 → M},
      (∀ i, f i = g i) → (Structure.RelMap R f ↔ Structure.RelMap R g) :=
    fun h ↦ iff_of_eq (congrArg _ (funext h))
  refine ⟨fun w ↦ (eq2 fun i ↦ by fin_cases i <;> rfl).mp (hRefl w),
    fun w u Γ hwu hsat ↦ ?_, fun w φ ψ ↦ ?_, fun w φ ψ ↦ ?_, fun w ↦ ?_, fun w φ ψ ↦ ?_,
    fun w Γ₁ Γ₂ ↦ ?_, fun w Δ₁ Δ₂ ↦ ?_⟩
  · have hp := hPers w u ((eq2 fun i ↦ by fin_cases i <;> rfl).mpr hwu)
      ((Γ.toFusionTerm (F := modalFrameLang)).realize v)
      ((eq2 fun i ↦ by fin_cases i <;> rfl).mpr hsat)
    exact (eq2 fun i ↦ by fin_cases i <;> rfl).mp hp
  · have heq : ((iplBotAnd φ ψ).toFusionTerm (F := modalFrameLang)).realize v =
        Structure.funMap (L := iplFusionLang A) (FusionFunc.op (P := iplBotAlphabet A) .and)
          ![(φ.toFusionTerm (F := modalFrameLang)).realize v,
            (ψ.toFusionTerm (F := modalFrameLang)).realize v] :=
      congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)
    rw [heq]; refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hf := hAndF w ((φ.toFusionTerm (F := modalFrameLang)).realize v)
        ((ψ.toFusionTerm (F := modalFrameLang)).realize v)
        ((eq2 fun i ↦ by
          fin_cases i
          · rfl
          · exact congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)).mpr h)
      exact ⟨(eq2 fun i ↦ by fin_cases i <;> rfl).mp hf.1,
        (eq2 fun i ↦ by fin_cases i <;> rfl).mp hf.2⟩
    · have hb := hAndB w ((φ.toFusionTerm (F := modalFrameLang)).realize v)
        ((ψ.toFusionTerm (F := modalFrameLang)).realize v)
        ⟨(eq2 fun i ↦ by fin_cases i <;> rfl).mpr h1, (eq2 fun i ↦ by fin_cases i <;> rfl).mpr h2⟩
      exact (eq2 fun i ↦ by
        fin_cases i
        · rfl
        · exact congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)).mp hb
  · have heq : ((iplBotOr φ ψ).toFusionTerm (F := modalFrameLang)).realize v =
        Structure.funMap (L := iplFusionLang A) (FusionFunc.op (P := iplBotAlphabet A) .or)
          ![(φ.toFusionTerm (F := modalFrameLang)).realize v,
            (ψ.toFusionTerm (F := modalFrameLang)).realize v] :=
      congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)
    rw [heq]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hf := hOrF w ((φ.toFusionTerm (F := modalFrameLang)).realize v)
        ((ψ.toFusionTerm (F := modalFrameLang)).realize v)
        ((eq2 fun i ↦ by
          fin_cases i
          · rfl
          · exact congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)).mpr h)
      exact hf.imp (fun h1 ↦ (eq2 fun i ↦ by fin_cases i <;> rfl).mp h1)
        (fun h2 ↦ (eq2 fun i ↦ by fin_cases i <;> rfl).mp h2)
    · have hb := hOrB w ((φ.toFusionTerm (F := modalFrameLang)).realize v)
        ((ψ.toFusionTerm (F := modalFrameLang)).realize v)
        (h.imp (fun h1 ↦ (eq2 fun i ↦ by fin_cases i <;> rfl).mpr h1)
          (fun h2 ↦ (eq2 fun i ↦ by fin_cases i <;> rfl).mpr h2))
      exact (eq2 fun i ↦ by
        fin_cases i
        · rfl
        · exact congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)).mp hb
  · have heq : ((iplBot : PropExpr (iplBotAlphabet A)).toFusionTerm
        (F := modalFrameLang)).realize v =
        Structure.funMap (L := iplFusionLang A)
          (FusionFunc.op (P := iplBotAlphabet A) .bot) Fin.elim0 :=
      congrArg (Structure.funMap _) (funext fun j ↦ Fin.elim0 j)
    rw [heq]; intro h; refine hBotF w ?_
    exact (eq2 fun i ↦ by
      fin_cases i
      · rfl
      · exact congrArg (Structure.funMap _) (funext fun j ↦ Fin.elim0 j)).mpr h
  · have heq : ((iplBotImp φ ψ).toFusionTerm (F := modalFrameLang)).realize v =
        Structure.funMap (L := iplFusionLang A) (FusionFunc.op (P := iplBotAlphabet A) .imp)
          ![(φ.toFusionTerm (F := modalFrameLang)).realize v,
            (ψ.toFusionTerm (F := modalFrameLang)).realize v] :=
      congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)
    rw [heq]; refine ⟨fun h u hwu hφ ↦ ?_, fun hall ↦ ?_⟩
    · have hf := hImpF w ((φ.toFusionTerm (F := modalFrameLang)).realize v)
        ((ψ.toFusionTerm (F := modalFrameLang)).realize v)
        ((eq2 fun i ↦ by
          fin_cases i
          · rfl
          · exact congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)).mpr h)
        u ⟨(eq2 fun i ↦ by fin_cases i <;> rfl).mpr hwu,
          (eq2 fun i ↦ by fin_cases i <;> rfl).mpr hφ⟩
      exact (eq2 fun i ↦ by fin_cases i <;> rfl).mp hf
    · have hb := hImpB w ((φ.toFusionTerm (F := modalFrameLang)).realize v)
        ((ψ.toFusionTerm (F := modalFrameLang)).realize v) fun u ⟨hwu, hφ⟩ ↦
          (eq2 fun i ↦ by fin_cases i <;> rfl).mpr
            (hall u ((eq2 fun i ↦ by fin_cases i <;> rfl).mp hwu)
              ((eq2 fun i ↦ by fin_cases i <;> rfl).mp hφ))
      exact (eq2 fun i ↦ by
        fin_cases i
        · rfl
        · exact congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)).mp hb
  · have heq : ((iplBotComma Γ₁ Γ₂).toFusionTerm (F := modalFrameLang)).realize v =
        Structure.funMap (L := iplFusionLang A) (FusionFunc.ctor (P := iplBotAlphabet A) .comma)
          ![(Γ₁.toFusionTerm (F := modalFrameLang)).realize v,
            (Γ₂.toFusionTerm (F := modalFrameLang)).realize v] :=
      congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)
    rw [heq]; refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hf := hComF w ((Γ₁.toFusionTerm (F := modalFrameLang)).realize v)
        ((Γ₂.toFusionTerm (F := modalFrameLang)).realize v)
        ((eq2 fun i ↦ by
          fin_cases i
          · rfl
          · exact congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)).mpr h)
      exact ⟨(eq2 fun i ↦ by fin_cases i <;> rfl).mp hf.1,
        (eq2 fun i ↦ by fin_cases i <;> rfl).mp hf.2⟩
    · have hb := hComB w ((Γ₁.toFusionTerm (F := modalFrameLang)).realize v)
        ((Γ₂.toFusionTerm (F := modalFrameLang)).realize v)
        ⟨(eq2 fun i ↦ by fin_cases i <;> rfl).mpr h1, (eq2 fun i ↦ by fin_cases i <;> rfl).mpr h2⟩
      exact (eq2 fun i ↦ by
        fin_cases i
        · rfl
        · exact congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)).mp hb
  · have heq : ((iplBotSemi Δ₁ Δ₂).toFusionTerm (F := modalFrameLang)).realize v =
        Structure.funMap (L := iplFusionLang A) (FusionFunc.ctor (P := iplBotAlphabet A) .semi)
          ![(Δ₁.toFusionTerm (F := modalFrameLang)).realize v,
            (Δ₂.toFusionTerm (F := modalFrameLang)).realize v] :=
      congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)
    rw [heq]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hf := hSemF w ((Δ₁.toFusionTerm (F := modalFrameLang)).realize v)
        ((Δ₂.toFusionTerm (F := modalFrameLang)).realize v)
        ((eq2 fun i ↦ by
          fin_cases i
          · rfl
          · exact congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)).mpr h)
      exact hf.imp (fun h1 ↦ (eq2 fun i ↦ by fin_cases i <;> rfl).mp h1)
        (fun h2 ↦ (eq2 fun i ↦ by fin_cases i <;> rfl).mp h2)
    · have hb := hSemB w ((Δ₁.toFusionTerm (F := modalFrameLang)).realize v)
        ((Δ₂.toFusionTerm (F := modalFrameLang)).realize v)
        (h.imp (fun h1 ↦ (eq2 fun i ↦ by fin_cases i <;> rfl).mpr h1)
          (fun h2 ↦ (eq2 fun i ↦ by fin_cases i <;> rfl).mpr h2))
      exact (eq2 fun i ↦ by
        fin_cases i
        · rfl
        · exact congrArg (Structure.funMap _) (funext fun j ↦ by fin_cases j <;> rfl)).mp hb

/-- Closed context fusion terms evaluate independently of the world-variable valuation `v`. -/
theorem iplFusion_closedTerm_realize_congr {M : Type*} [(iplFusionLang A).Structure M]
    (v₁ v₂ : V → M) (Γ : PropContext (iplBotAlphabet A)) :
    (Γ.toFusionTerm (F := modalFrameLang)).realize v₁ =
      (Γ.toFusionTerm (F := modalFrameLang)).realize v₂ := by
  have hterm : ∀ (t : (iplFusionLang A).Term V), termVars t = ∅ → t.realize v₁ = t.realize v₂ := by
    intro t ht; induction t with
    | var x =>
        exfalso; have hx : x ∈ (∅ : Set V) := ht ▸ Set.mem_singleton x; exact hx
    | func _ _ ih =>
        simp only [Term.realize_func]; congr 1; ext i
        exact ih i (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          Set.eq_empty_iff_forall_notMem.mp ht x (Set.mem_iUnion.mpr ⟨i, hx⟩))
  exact hterm _ (termVars_propContext_toFusionTerm Γ)

/-- Closed formula fusion terms evaluate independently of the world-variable valuation `v`. -/
theorem iplFusion_closedExpr_realize_congr {M : Type*} [(iplFusionLang A).Structure M]
    (v₁ v₂ : V → M) (φ : PropExpr (iplBotAlphabet A)) :
    (φ.toFusionTerm (F := modalFrameLang)).realize v₁ =
      (φ.toFusionTerm (F := modalFrameLang)).realize v₂ :=
  iplFusion_closedTerm_realize_congr v₁ v₂ (.form φ)

/-- Soundness of `RJProves` with respect to classical meta-consequence modulo `iplTheory A V`. -/
theorem RJProves.sound_meta {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)}
    (h : RJProves L₀ R₀) : MetaConsequence (iplTheory A V + L₀) R₀ := by
  rw [metaConsequence_def]; intro M _ _ v₀ hv₀
  have hΩ_all : ∀ v' : V → M, ∀ φ ∈ iplTheory A V, φ.Realize v' Fin.elim0 := fun v' φ hφ ↦
    (BoundedMetaFormula.realize_congr_freeVars φ
      (fun z hz ↦ False.elim (by rw [iplTheory_sentences φ hφ] at hz; exact hz)) Fin.elim0).mpr
      (hv₀ φ (Multiset.mem_add.mpr (Or.inl hφ)))
  have hmain : ∀ {L R : Multiset (MetaFormula (iplFusionLang A) V)}, RJProves L R → ∀ v' : V → M,
      (∀ χ ∈ L, χ.Realize v' Fin.elim0) → ∃ ψ ∈ R, ψ.Realize v' Fin.elim0 := by
    intro L R hd; induction hd with
    | cont _ ih =>
        exact fun v' hv' ↦ ih v' fun χ hχ ↦ hv' χ ((Multiset.mem_cons.mp hχ).elim
          (· ▸ Multiset.mem_cons_self _ _) id)
    | taut Φ _ _ =>
        exact fun v' hv' ↦ ⟨Φ, Multiset.mem_cons_self _ _, hv' Φ (Multiset.mem_cons_self _ _)⟩
    | bot _ _ => exact fun v' hv' ↦ False.elim (hv' .bot (Multiset.mem_cons_self _ _))
    | ref x _ _ =>
        exact fun v' _ ↦ ⟨iplAccAtom x x, Multiset.mem_cons_self _ _,
          (realize_iplAccAtom v' x x).mpr ((iplTheory_clauses_realize v' (hΩ_all v')).1 (v' x))⟩
    | andL x φ ψ _ ih =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.1 (v' x) φ ψ
        have hs := hc.mp ((realize_iplSatForm v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))
        refine ih v' fun χ hχ ↦ ?_
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact (realize_iplSatForm v' x φ).mpr hs.1
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact (realize_iplSatForm v' x ψ).mpr hs.2
          · exact hv' χ (Multiset.mem_cons_of_mem hχ)
    | andR x φ ψ _ _ ih₁ ih₂ =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.1 (v' x) φ ψ
        rcases ih₁ v' hv' with ⟨χ, hχ, hs₁⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · rcases ih₂ v' hv' with ⟨η, hη, hs₂⟩
          rcases Multiset.mem_cons.mp hη with rfl | hη
          · exact ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatForm v' x _).mpr
              (hc.mpr ⟨(realize_iplSatForm v' x φ).mp hs₁, (realize_iplSatForm v' x ψ).mp hs₂⟩)⟩
          · exact ⟨η, Multiset.mem_cons_of_mem hη, hs₂⟩
        · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hs₁⟩
    | orL x φ ψ _ _ ih₁ ih₂ =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.1 (v' x) φ ψ
        rcases hc.mp ((realize_iplSatForm v' x _).mp (hv' _ (Multiset.mem_cons_self _ _))) with
          h1 | h2
        · exact ih₁ v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
            (· ▸ (realize_iplSatForm v' x φ).mpr h1) (fun h ↦ hv' χ (Multiset.mem_cons_of_mem h))
        · exact ih₂ v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
            (· ▸ (realize_iplSatForm v' x ψ).mpr h2) (fun h ↦ hv' χ (Multiset.mem_cons_of_mem h))
    | orR x φ ψ _ ih =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.1 (v' x) φ ψ
        rcases ih v' hv' with ⟨χ, hχ, hs⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatForm v' x _).mpr
            (hc.mpr (Or.inl ((realize_iplSatForm v' x φ).mp hs)))⟩
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatForm v' x _).mpr
              (hc.mpr (Or.inr ((realize_iplSatForm v' x ψ).mp hs)))⟩
          · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hs⟩
    | @impL x y φ ψ L' R' _ _ _ ih₁ ih₂ ih₃ =>
        intro v' hv'; have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.2.2.1 (v' x) φ ψ
        have himp := hc.mp ((realize_iplSatForm v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))
        have hv_tail : ∀ χ ∈ L', χ.Realize v' Fin.elim0 :=
          fun χ hχ ↦ hv' χ (Multiset.mem_cons_of_mem hχ)
        rcases ih₁ v' hv_tail with ⟨χ, hχ, hs₁⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · rcases ih₂ v' hv_tail with ⟨η, hη, hs₂⟩
          rcases Multiset.mem_cons.mp hη with rfl | hη
          · have hψ := himp (v' y) ((realize_iplAccAtom v' x y).mp hs₁)
              ((realize_iplSatForm v' y φ).mp hs₂)
            exact ih₃ v' fun ξ hξ ↦ (Multiset.mem_cons.mp hξ).elim
              (· ▸ (realize_iplSatForm v' y ψ).mpr hψ) (hv_tail ξ)
          · exact ⟨η, hη, hs₂⟩
        · exact ⟨χ, hχ, hs₁⟩
    | @impR x y φ ψ L' R' hy _ ih =>
        intro v' hv'; classical
        by_cases hR : ∃ ξ ∈ R', ξ.Realize v' Fin.elim0
        · rcases hR with ⟨ξ, hξ, hs⟩; exact ⟨ξ, Multiset.mem_cons_of_mem hξ, hs⟩
        · push Not at hR
          have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.2.2.1 (v' x) φ ψ
          refine ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatForm v' x _).mpr
            (hc.mpr fun u hwu hφu ↦ ?_)⟩
          have hxy : x ≠ y := fun heq ↦ by
            subst heq; refine hy (mem_sequentFreeVars_iff.mpr (Or.inr
              ⟨iplSatForm x (iplBotImp φ ψ), Multiset.mem_cons_self _ _, by simp⟩))
          have hupd : ∀ χ : MetaFormula (iplFusionLang A) V, y ∉ χ.freeVars →
              (χ.Realize (Function.update v' y u) Fin.elim0 ↔ χ.Realize v' Fin.elim0) :=
            fun χ hχ ↦ BoundedMetaFormula.realize_congr_freeVars χ
              (fun z hz ↦ Function.update_of_ne (fun (e : z = y) ↦ hχ (e ▸ hz)) u v') Fin.elim0
          have hv_upd : ∀ χ ∈ iplAccAtom x y ::ₘ iplSatForm y φ ::ₘ L',
              χ.Realize (Function.update v' y u) Fin.elim0 := fun χ hχ ↦ by
            rcases Multiset.mem_cons.mp hχ with rfl | hχ
            · rwa [realize_iplAccAtom, Function.update_of_ne hxy, Function.update_self]
            · rcases Multiset.mem_cons.mp hχ with rfl | hχ
              · rw [realize_iplSatForm, Function.update_self,
                  iplFusion_closedExpr_realize_congr _ v' φ]; exact hφu
              · exact (hupd χ fun hz ↦ hy (mem_sequentFreeVars_iff.mpr
                  (Or.inl ⟨χ, hχ, hz⟩))).mpr (hv' χ hχ)
          rcases ih (Function.update v' y u) hv_upd with ⟨ξ, hξ, hs⟩
          rcases Multiset.mem_cons.mp hξ with rfl | hξ
          · rw [realize_iplSatForm, Function.update_self,
              iplFusion_closedExpr_realize_congr _ v' ψ] at hs; exact hs
          · exact False.elim (hR ξ hξ ((hupd ξ fun hz ↦ hy (mem_sequentFreeVars_iff.mpr
              (Or.inr ⟨ξ, Multiset.mem_cons_of_mem hξ, hz⟩))).mp hs))
    | pers x y Γ _ ih =>
        intro v' hv'; have hp := (iplTheory_clauses_realize v' (hΩ_all v')).2.1 (v' x) (v' y) Γ
        have hacc := (realize_iplAccAtom v' x y).mp (hv' _ (Multiset.mem_cons_self _ _))
        have hx := (realize_iplSatCtx v' x Γ).mp
          (hv' _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
        refine ih v' fun χ hχ ↦ ?_
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact hv' _ (Multiset.mem_cons_self _ _)
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact hv' _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          · rcases Multiset.mem_cons.mp hχ with rfl | hχ
            · exact (realize_iplSatCtx v' y Γ).mpr (hp hacc hx)
            · exact hv' χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ))
    | botL x _ _ =>
        intro v' hv'; exact False.elim ((iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.2.1 (v' x)
          ((realize_iplSatForm v' x iplBot).mp (hv' _ (Multiset.mem_cons_self _ _))))
    | botR x _ ih =>
        intro v' hv'; rcases ih v' hv' with ⟨χ, hχ, hs⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact False.elim hs
        · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hs⟩
    | commaL x Γ₁ Γ₂ _ ih =>
        intro v' hv'
        have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.2.2.2.1 (v' x) Γ₁ Γ₂
        have hs := hc.mp ((realize_iplSatCtx v' x _).mp (hv' _ (Multiset.mem_cons_self _ _)))
        refine ih v' fun χ hχ ↦ ?_
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact (realize_iplSatCtx v' x Γ₁).mpr hs.1
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact (realize_iplSatCtx v' x Γ₂).mpr hs.2
          · exact hv' χ (Multiset.mem_cons_of_mem hχ)
    | commaLInv x Γ₁ Γ₂ _ ih =>
        intro v' hv'
        have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.2.2.2.1 (v' x) Γ₁ Γ₂
        have h1 := (realize_iplSatCtx v' x Γ₁).mp (hv' _ (Multiset.mem_cons_self _ _))
        have h2 := (realize_iplSatCtx v' x Γ₂).mp
          (hv' _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
        refine ih v' fun χ hχ ↦ (Multiset.mem_cons.mp hχ).elim
          (· ▸ (realize_iplSatCtx v' x _).mpr (hc.mpr ⟨h1, h2⟩))
          (fun h ↦ hv' χ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))
    | semiR x Δ₁ Δ₂ _ ih =>
        intro v' hv'
        have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.2.2.2.2 (v' x) Δ₁ Δ₂
        rcases ih v' hv' with ⟨χ, hχ, hs⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatCtx v' x _).mpr
            (hc.mpr (Or.inl ((realize_iplSatCtx v' x Δ₁).mp hs)))⟩
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · exact ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatCtx v' x _).mpr
              (hc.mpr (Or.inr ((realize_iplSatCtx v' x Δ₂).mp hs)))⟩
          · exact ⟨χ, Multiset.mem_cons_of_mem hχ, hs⟩
    | semiRInv x Δ₁ Δ₂ _ ih =>
        intro v' hv'
        have hc := (iplTheory_clauses_realize v' (hΩ_all v')).2.2.2.2.2.2.2 (v' x) Δ₁ Δ₂
        rcases ih v' hv' with ⟨χ, hχ, hs⟩
        rcases Multiset.mem_cons.mp hχ with rfl | hχ
        · exact (hc.mp ((realize_iplSatCtx v' x _).mp hs)).elim
            (fun h1 ↦ ⟨_, Multiset.mem_cons_self _ _, (realize_iplSatCtx v' x Δ₁).mpr h1⟩)
            (fun h2 ↦ ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
              (realize_iplSatCtx v' x Δ₂).mpr h2⟩)
        · exact ⟨χ, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hχ), hs⟩
  exact hmain h v₀ fun χ hχ ↦ hv₀ χ (Multiset.mem_add.mpr (Or.inr hχ))

/-- Frame-semantic soundness of `RJProves` on world-labelled context sequents. -/
theorem RJProves.sound_iplFrameSemantics (w : V) {Γ Δ : PropContext (iplBotAlphabet A)}
    (h : RJProves {iplSatCtx w Γ} {iplSatCtx w Δ}) :
    (iplFrameSemantics.{u, max u w} A).Valid Γ Δ :=
  ((iplTheory_defines_iplFrameSemantics A V).2 w Γ Δ).mp h.sound_meta

/-- Equivariance of `RJProves` under world-variable permutations `Equiv.Perm V`. -/
theorem RJProves.equivPerm {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)}
    (h : RJProves L₀ R₀) (σ : Equiv.Perm V) :
    RJProves (L₀.map (BoundedMetaFormula.relabel σ)) (R₀.map (BoundedMetaFormula.relabel σ)) := by
  induction h generalizing σ with
  | cont _ ih => simpa using RJProves.cont (by simpa using ih σ)
  | taut Φ _ _ => simpa using RJProves.taut (Φ.relabel σ) _ _
  | bot _ _ => simpa using RJProves.bot _ _
  | ref x L' R' =>
      simpa using RJProves.ref (σ x) (L'.map (BoundedMetaFormula.relabel σ))
        (R'.map (BoundedMetaFormula.relabel σ))
  | andL x φ ψ _ ih => simpa using RJProves.andL (σ x) φ ψ (by simpa using ih σ)
  | andR x φ ψ _ _ ih₁ ih₂ =>
      simpa using RJProves.andR (σ x) φ ψ (by simpa using ih₁ σ) (by simpa using ih₂ σ)
  | orL x φ ψ _ _ ih₁ ih₂ =>
      simpa using RJProves.orL (σ x) φ ψ (by simpa using ih₁ σ) (by simpa using ih₂ σ)
  | orR x φ ψ _ ih => simpa using RJProves.orR (σ x) φ ψ (by simpa using ih σ)
  | impL x y φ ψ _ _ _ ih₁ ih₂ ih₃ =>
      simpa using RJProves.impL (σ x) (σ y) φ ψ
        (by simpa using ih₁ σ) (by simpa using ih₂ σ) (by simpa using ih₃ σ)
  | @impR x y φ ψ L' R' hy _ ih =>
      have hy' : σ y ∉ sequentFreeVars (L'.map (BoundedMetaFormula.relabel σ))
          (iplSatForm (σ x) (iplBotImp φ ψ) ::ₘ R'.map (BoundedMetaFormula.relabel σ)) := by
        intro hmem; rw [mem_sequentFreeVars_iff] at hmem
        rcases hmem with ⟨χ, hχ, hz⟩ | ⟨χ, hχ, hz⟩
        · rcases Multiset.mem_map.mp hχ with ⟨η, hη, rfl⟩
          rw [BoundedMetaFormula.freeVars_relabel] at hz; rcases hz with ⟨z, hz, heq⟩
          exact hy (mem_sequentFreeVars_iff.mpr (Or.inl ⟨η, hη, σ.injective heq ▸ hz⟩))
        · rcases Multiset.mem_cons.mp hχ with rfl | hχ
          · rw [freeVars_iplSatForm, Set.mem_singleton_iff] at hz
            exact hy (mem_sequentFreeVars_iff.mpr (Or.inr
              ⟨iplSatForm x (iplBotImp φ ψ), Multiset.mem_cons_self _ _,
                by simp [σ.injective hz]⟩))
          · rcases Multiset.mem_map.mp hχ with ⟨η, hη, rfl⟩
            rw [BoundedMetaFormula.freeVars_relabel] at hz; rcases hz with ⟨z, hz, heq⟩
            exact hy (mem_sequentFreeVars_iff.mpr (Or.inr
              ⟨η, Multiset.mem_cons_of_mem hη, σ.injective heq ▸ hz⟩))
      simpa using RJProves.impR (σ x) (σ y) φ ψ hy' (by simpa using ih σ)
  | pers x y Γ _ ih => simpa using RJProves.pers (σ x) (σ y) Γ (by simpa using ih σ)
  | botL x _ ih => simpa using RJProves.botL (σ x) (by simpa using ih σ)
  | botR x _ ih => simpa using RJProves.botR (σ x) (by simpa using ih σ)
  | commaL x Γ₁ Γ₂ _ ih => simpa using RJProves.commaL (σ x) Γ₁ Γ₂ (by simpa using ih σ)
  | commaLInv x Γ₁ Γ₂ _ ih => simpa using RJProves.commaLInv (σ x) Γ₁ Γ₂ (by simpa using ih σ)
  | semiR x Δ₁ Δ₂ _ ih => simpa using RJProves.semiR (σ x) Δ₁ Δ₂ (by simpa using ih σ)
  | semiRInv x Δ₁ Δ₂ _ ih => simpa using RJProves.semiRInv (σ x) Δ₁ Δ₂ (by simpa using ih σ)

/-- Admissibility of simultaneous left and right weakening in `RJProves` over infinite world
supplies. -/
theorem RJProves.weaken [Infinite V] {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)}
    (h : RJProves L₀ R₀) (L_ext R_ext : Multiset (MetaFormula (iplFusionLang A) V)) :
    RJProves (L₀ + L_ext) (R₀ + R_ext) := by
  classical
  have hgen : ∀ (σ : Equiv.Perm V) (L_ext R_ext : Multiset (MetaFormula (iplFusionLang A) V)),
      RJProves (L₀.map (BoundedMetaFormula.relabel σ) + L_ext)
        (R₀.map (BoundedMetaFormula.relabel σ) + R_ext) := by
    induction h with
    | cont _ ih => intro σ L_ext R_ext; simpa using RJProves.cont (by simpa using ih σ L_ext R_ext)
    | taut Φ _ _ => intro σ L_ext R_ext; simpa using RJProves.taut (Φ.relabel σ) _ _
    | bot _ _ => intro σ L_ext R_ext; simpa using RJProves.bot _ _
    | ref x _ _ => intro σ L_ext R_ext; simpa using RJProves.ref (σ x) _ _
    | andL x φ ψ _ ih =>
        intro σ L_ext R_ext; simpa using RJProves.andL (σ x) φ ψ (by simpa using ih σ L_ext R_ext)
    | andR x φ ψ _ _ ih₁ ih₂ =>
        intro σ L_ext R_ext
        simpa using RJProves.andR (σ x) φ ψ
          (by simpa using ih₁ σ L_ext R_ext) (by simpa using ih₂ σ L_ext R_ext)
    | orL x φ ψ _ _ ih₁ ih₂ =>
        intro σ L_ext R_ext
        simpa using RJProves.orL (σ x) φ ψ
          (by simpa using ih₁ σ L_ext R_ext) (by simpa using ih₂ σ L_ext R_ext)
    | orR x φ ψ _ ih =>
        intro σ L_ext R_ext; simpa using RJProves.orR (σ x) φ ψ (by simpa using ih σ L_ext R_ext)
    | impL x y φ ψ _ _ _ ih₁ ih₂ ih₃ =>
        intro σ L_ext R_ext
        simpa using RJProves.impL (σ x) (σ y) φ ψ
          (by simpa using ih₁ σ L_ext R_ext)
          (by simpa using ih₂ σ L_ext R_ext)
          (by simpa using ih₃ σ L_ext R_ext)
    | @impR x y φ ψ L' R' hy _ ih =>
        intro σ L_ext R_ext
        let avoid : Finset V :=
          insert (σ x) (insert (σ y)
            (sequentFreeVarsFinset (L'.map (BoundedMetaFormula.relabel σ) + L_ext)
              (R'.map (BoundedMetaFormula.relabel σ) + R_ext)))
        obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset avoid
        have hy'_ne_x : y' ≠ σ x := fun e ↦ hy' (by simp [avoid, e])
        have hy'_not_seq : y' ∉ sequentFreeVars (L'.map (BoundedMetaFormula.relabel σ) + L_ext)
            (R'.map (BoundedMetaFormula.relabel σ) + R_ext) := by
          rw [← coe_sequentFreeVarsFinset]; intro hm
          exact hy' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
        have hxy : σ x ≠ σ y := fun e ↦ hy (mem_sequentFreeVars_iff.mpr
          (Or.inr ⟨iplSatForm x (iplBotImp φ ψ), Multiset.mem_cons_self _ _,
            by simp [σ.injective e]⟩))
        let σ' : Equiv.Perm V := σ.trans (Equiv.swap (σ y) y')
        have hσ'y : σ' y = y' := by simp [σ']
        have hσ'x : σ' x = σ x := by
          simp [σ', Equiv.swap_apply_of_ne_of_ne hxy hy'_ne_x.symm]
        have hL_eq : L'.map (BoundedMetaFormula.relabel σ') =
            L'.map (BoundedMetaFormula.relabel σ) := by
          refine map_relabel_eq_of_eqOn fun χ hχ z hz ↦ ?_
          have hzy : σ z ≠ σ y := fun e ↦ hy (mem_sequentFreeVars_iff.mpr
            (Or.inl ⟨χ, hχ, σ.injective e ▸ hz⟩))
          have hzy' : σ z ≠ y' := fun e ↦ hy'_not_seq (mem_sequentFreeVars_iff.mpr
            (Or.inl ⟨χ.relabel σ,
              Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨χ, hχ, rfl⟩)),
              by rw [BoundedMetaFormula.freeVars_relabel]; exact ⟨z, hz, e⟩⟩))
          simp [σ', Equiv.swap_apply_of_ne_of_ne hzy hzy']
        have hR_eq : R'.map (BoundedMetaFormula.relabel σ') =
            R'.map (BoundedMetaFormula.relabel σ) := by
          refine map_relabel_eq_of_eqOn fun χ hχ z hz ↦ ?_
          have hzy : σ z ≠ σ y := fun e ↦ hy (mem_sequentFreeVars_iff.mpr
            (Or.inr ⟨χ, Multiset.mem_cons_of_mem hχ, σ.injective e ▸ hz⟩))
          have hzy' : σ z ≠ y' := fun e ↦ hy'_not_seq (mem_sequentFreeVars_iff.mpr
            (Or.inr ⟨χ.relabel σ,
              Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨χ, hχ, rfl⟩)),
              by rw [BoundedMetaFormula.freeVars_relabel]; exact ⟨z, hz, e⟩⟩))
          simp [σ', Equiv.swap_apply_of_ne_of_ne hzy hzy']
        have hfresh : y' ∉ sequentFreeVars (L'.map (BoundedMetaFormula.relabel σ) + L_ext)
            (iplSatForm (σ x) (iplBotImp φ ψ) ::ₘ
              (R'.map (BoundedMetaFormula.relabel σ) + R_ext)) := by
          intro hm; rw [mem_sequentFreeVars_iff] at hm
          rcases hm with ⟨χ, hχ, hz⟩ | ⟨χ, hχ, hz⟩
          · exact hy'_not_seq (mem_sequentFreeVars_iff.mpr (Or.inl ⟨χ, hχ, hz⟩))
          · rcases Multiset.mem_cons.mp hχ with rfl | hχ
            · rw [freeVars_iplSatForm, Set.mem_singleton_iff] at hz; exact hy'_ne_x hz
            · exact hy'_not_seq (mem_sequentFreeVars_iff.mpr (Or.inr ⟨χ, hχ, hz⟩))
        have hprem := ih σ' L_ext R_ext
        simp only [Multiset.map_cons, relabel_iplAccAtom, relabel_iplSatForm, hσ'x, hσ'y,
          hL_eq, hR_eq, Multiset.cons_add] at hprem
        simpa only [Multiset.map_cons, relabel_iplSatForm, Multiset.cons_add] using
          RJProves.impR (σ x) y' φ ψ hfresh hprem
    | pers x y Γ _ ih =>
        intro σ L_ext R_ext
        simpa using RJProves.pers (σ x) (σ y) Γ (by simpa using ih σ L_ext R_ext)
    | botL x _ ih =>
        intro σ L_ext R_ext; simpa using RJProves.botL (σ x) (by simpa using ih σ L_ext R_ext)
    | botR x _ ih =>
        intro σ L_ext R_ext; simpa using RJProves.botR (σ x) (by simpa using ih σ L_ext R_ext)
    | commaL x Γ₁ Γ₂ _ ih =>
        intro σ L_ext R_ext
        simpa using RJProves.commaL (σ x) Γ₁ Γ₂ (by simpa using ih σ L_ext R_ext)
    | commaLInv x Γ₁ Γ₂ _ ih =>
        intro σ L_ext R_ext
        simpa using RJProves.commaLInv (σ x) Γ₁ Γ₂ (by simpa using ih σ L_ext R_ext)
    | semiR x Δ₁ Δ₂ _ ih =>
        intro σ L_ext R_ext
        simpa using RJProves.semiR (σ x) Δ₁ Δ₂ (by simpa using ih σ L_ext R_ext)
    | semiRInv x Δ₁ Δ₂ _ ih =>
        intro σ L_ext R_ext
        simpa using RJProves.semiRInv (σ x) Δ₁ Δ₂ (by simpa using ih σ L_ext R_ext)
  simpa using hgen (.refl V) L_ext R_ext
end RelationalCalculusRJ

/-! ### World-Independence Rule Splitting (Section 6.4) -/

section RuleSplitting
variable {A : Type u} {V : Type w}

/-- Semantic admissibility of splitting an `n`-premise rule with world-independent premise
partitions into two `n`-premise rules over `iplTheory A V`. -/
theorem worldIndependent_rule_split_meta {n : ℕ}
    {L₀ R₀ : Multiset (MetaFormula (iplFusionLang A) V)}
    (L₁ R₁ L₂ R₂ : Fin n → Multiset (MetaFormula (iplFusionLang A) V))
    (hL₁ : ∀ i, ∀ φ ∈ L₁ i, IsWorldLabelledFormula φ)
    (hR₁ : ∀ i, ∀ φ ∈ R₁ i, IsWorldLabelledFormula φ)
    (hL₂ : ∀ i, ∀ φ ∈ L₂ i, IsWorldLabelledFormula φ)
    (hR₂ : ∀ i, ∀ φ ∈ R₂ i, IsWorldLabelledFormula φ)
    (hind : ∀ i, AreWorldIndependent (L₁ i) (R₁ i) (L₂ i) (R₂ i))
    (hrule : (∀ i, MetaConsequence (iplTheory A V + L₁ i + L₂ i) (R₁ i + R₂ i)) →
      MetaConsequence (iplTheory A V + L₀) R₀) :
    ((∀ i, MetaConsequence (iplTheory A V + L₁ i) (R₁ i)) ∨
      (∀ i, MetaConsequence (iplTheory A V + L₂ i) (R₂ i)) →
      MetaConsequence (iplTheory A V + L₀) R₀) ∧
    ∀ i, MetaConsequence (iplTheory A V + L₁ i + L₂ i) (R₁ i + R₂ i) ↔
      MetaConsequence (iplTheory A V + L₁ i) (R₁ i) ∨
        MetaConsequence (iplTheory A V + L₂ i) (R₂ i) := by
  have hsplit : ∀ i, MetaConsequence (iplTheory A V + L₁ i + L₂ i) (R₁ i + R₂ i) ↔
      MetaConsequence (iplTheory A V + L₁ i) (R₁ i) ∨
        MetaConsequence (iplTheory A V + L₂ i) (R₂ i) := by
    intro i; refine ⟨iplTheory_worldIndependence (hL₁ i) (hR₁ i) (hL₂ i) (hR₂ i) (hind i), ?_⟩
    rintro (h1 | h2) M _ _ v hv
    · rcases (metaConsequence_def _ _).mp h1 M v
        (fun χ hχ ↦ hv χ (Multiset.mem_add.mpr (Or.inl hχ))) with ⟨ψ, hψ, hs⟩
      exact ⟨ψ, Multiset.mem_add.mpr (Or.inl hψ), hs⟩
    · rcases (metaConsequence_def _ _).mp h2 M v
        (fun χ hχ ↦ hv χ ((Multiset.mem_add.mp hχ).elim
          (fun hΩ ↦ Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hΩ))))
          (fun hP₂ ↦ Multiset.mem_add.mpr (Or.inr hP₂)))) with ⟨ψ, hψ, hs⟩
      exact ⟨ψ, Multiset.mem_add.mpr (Or.inr hψ), hs⟩
  refine ⟨fun h ↦ hrule fun i ↦ (hsplit i).mpr ?_, hsplit⟩
  exact h.elim (fun h1 ↦ Or.inl (h1 i)) (fun h2 ↦ Or.inr (h2 i))
end RuleSplitting

end Papers.arxiv_2301_02125
