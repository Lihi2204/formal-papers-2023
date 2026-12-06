module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Goubault, Roman Kniazev, Jérémy
   Ledent, "A many-sorted epistemic logic for chromatic hypergraphs", arXiv:2308.00477 (v1),
   https://arxiv.org/abs/2308.00477. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00477.FrameEquivalence
public import Papers.arxiv_2308_00477.KB4System
public import Papers.arxiv_2308_00477.ProofSystem
import Papers.arxiv_2308_00477.Completeness

/-!
# Translation from `KB4_n` to `2CH`, Conservative Extension, and Safe Knowledge

This module formalizes Section 4.2 of Éric Goubault, Roman Kniazev, and Jérémy Ledent,
*A many-sorted epistemic logic for chromatic hypergraphs* (`arXiv:2308.00477v1`), on canonical
`PaperLib` and `2CH` carriers under standard Lean axioms:
1. **Translation $\ulcorner - \urcorner$**: `translateKB4` from `MultiModal.Formula A ApE` to
   `WorldFormula A Ap ApE` (sending $K_a$ to $K_a^{\mathrm{unsafe}} = \mathsf{A}_a \mathsf{K}_a$),
   connective equations, and tautology preservation (`propEval_translateKB4`,
   `IsPropositionalTautology.translateKB4`).
2. **Semantic equivalence (Proposition 27 & Corollary 28)**: satisfaction via $\eta$ and $\kappa$
   (`satisfies_iff_etaModel_satisfiesWorld_translateKB4`,
   `kappaModel_satisfies_iff_satisfiesWorld_translateKB4`), agent-valuation invariance
   (`satisfiesWorld_translateKB4_congr_valAgent`), and model/frame/global validity equivalences.
3. **Conservative extension (Theorem 29 & Corollary)**: `2CH` rules for `unsafeKnowledge`
   ($\mathsf{Nec}$, $\mathsf{K}$, $\mathsf{B}$, $\mathsf{4}$, $\mathsf{NE}$),
   `KB4NEProvable.provableWorld_translateKB4`, and `kb4NEProvable_iff_provableWorld_translateKB4`.
4. **Safe knowledge $K_a^{\mathrm{safe}} = \mathsf{E}_a \mathsf{K}_a$ (Remark 30)**:
   unconditional $\mathsf{K}$, $\mathsf{T}$, $\mathsf{4}$; alive-relativized and subsingleton
   $\mathsf{B}$; general disproofs when `a ≠ b`; and concrete witnesses on `exampleM1`.

## Main declarations
- `Papers.arxiv_2308_00477.translateKB4`, `propEval_translateKB4`,
  `IsPropositionalTautology.translateKB4`
- `Papers.arxiv_2308_00477.satisfies_iff_etaModel_satisfiesWorld_translateKB4`,
  `kappaModel_satisfies_iff_satisfiesWorld_translateKB4`,
  `validOnFrame_iff_etaObj_validWorld_forall_valAgent_translateKB4`,
  `validInAllModels_iff_validWorld_translateKB4`
- `Papers.arxiv_2308_00477.KB4NEProvable.provableWorld_translateKB4`,
  `kb4NEProvable_iff_provableWorld_translateKB4`
- `Papers.arxiv_2308_00477.provableWorld_safeKnowledge_four`,
  `provableWorld_alive_imp_safeKnowledge_B`, `not_provableWorld_safeKnowledge_B_top_of_ne`

## Source correspondence
- Sec. 4.2 translation ↔ `translateKB4`, `propEval_translateKB4`,
  `IsPropositionalTautology.translateKB4`
- Section 4.2, Proposition 27 (`arxiv.tex:910–912`) ↔
  `satisfies_iff_etaModel_satisfiesWorld_translateKB4`,
  `kappaModel_satisfiesWorld_unsafeKnowledge_iff`,
  `kappaModel_satisfies_iff_satisfiesWorld_translateKB4`,
  `satisfiesWorld_translateKB4_congr_valAgent`
- Section 4.2, Corollary 28 (`arxiv.tex:923–925`) ↔
  `validInModel_iff_etaModel_validWorldInModel_translateKB4`,
  `kappaModel_validInModel_iff_validWorldInModel_translateKB4`,
  `validOnFrame_iff_etaObj_validWorld_translateKB4`,
  `validOnFrame_iff_etaObj_validWorld_forall_valAgent_translateKB4`,
  `validInAllModels_iff_validWorld_translateKB4`
- Section 4.2, Theorem 29 & Cor. (`arxiv.tex:929–937`) ↔ `provableWorld_unsafeKnowledge_nec`,
  `provableWorld_unsafeKnowledge_K`, `provableWorld_unsafeKnowledge_B`,
  `provableWorld_unsafeKnowledge_four`, `provableWorld_unsafeKnowledge_ne`,
  `KB4NEProvable.provableWorld_translateKB4`, `kb4NEProvable_iff_provableWorld_translateKB4`
- Sec. 4.2, Remark 30 ↔ `provableWorld_safeKnowledge_K`, `provableWorld_safeKnowledge_T`,
  `provableWorld_safeKnowledge_four`, `provableWorld_alive_imp_safeKnowledge_B`,
  `provableWorld_safeKnowledge_B_of_finite_subsingleton`,
  `not_provableWorld_safeKnowledge_top_of_ne`, `not_provableWorld_safeKnowledge_B_top_of_ne`,
  `not_satisfiesWorld_exampleM1_safeKnowledge_top`,
  `not_provableWorld_exampleM1_safeKnowledge_top`,
  `not_satisfiesWorld_exampleM1_safeKnowledge_B_top`,
  `not_provableWorld_exampleM1_safeKnowledge_B_top`

## Formalization Notes
- `arxiv.tex:944` (`arXiv:2308.00477v1`, Section 4.2, Remark 30): asserts that
  $K_a^{\mathrm{safe}} = \mathsf{E}_a \mathsf{K}_a$ satisfies $\mathsf{K}$, $\mathsf{T}$, and
  $\mathsf{B}$ rather than $\mathsf{4}$. In fact, `2CH` proves $\mathsf{4}$ unconditionally
  (`provableWorld_safeKnowledge_four`), whereas unrelativized $\mathsf{B}$ fails whenever there
  exist two distinct agents (`not_provableWorld_safeKnowledge_B_top_of_ne`,
  `not_provableWorld_exampleM1_safeKnowledge_B_top`) and holds either relativized to
  $\mathsf{alive}(a)$ (`provableWorld_alive_imp_safeKnowledge_B`) or under `[Finite A]
  [Subsingleton A]` (`provableWorld_safeKnowledge_B_of_finite_subsingleton`).
-/

public section

namespace Papers.arxiv_2308_00477

universe u v w₁ w₂ w₃

/-! ### Section 4.2: Translation from `KB4_n` to `2CH` -/

section FormulaTranslation

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}

/-- Recursive translation $\ulcorner \Phi \urcorner$ from multimodal epistemic formulas
`MultiModal.Formula A ApE` into world formulas `WorldFormula A Ap ApE` of `2CH`, interpreting
knowledge $K_a$ as unsafe knowledge $K_a^{\mathrm{unsafe}} = \mathsf{A}_a \mathsf{K}_a$. -/
def translateKB4 : MultiModal.Formula A ApE → WorldFormula A Ap ApE
  | .bot => .bot
  | .var p => .var p
  | .neg Φ => .neg (translateKB4 Φ)
  | .and Φ Ψ => .conj (translateKB4 Φ) (translateKB4 Ψ)
  | .box a Φ => .unsafeKnowledge a (translateKB4 Φ)

/-- Definitional expansion of `translateKB4`. -/
lemma translateKB4_def (Φ : MultiModal.Formula A ApE) :
    translateKB4 (Ap := Ap) Φ = match Φ with
      | .bot => .bot
      | .var p => .var p
      | .neg Ψ => .neg (translateKB4 (Ap := Ap) Ψ)
      | .and Ψ Χ => .conj (translateKB4 (Ap := Ap) Ψ) (translateKB4 (Ap := Ap) Χ)
      | .box a Ψ => .unsafeKnowledge a (translateKB4 (Ap := Ap) Ψ) := by
  cases Φ <;> rw [translateKB4]

/-- Translation of an atomic proposition $\ulcorner p \urcorner = p$. -/
@[simp, grind =] theorem translateKB4_var (p : ApE) :
    translateKB4 (Ap := Ap) (.var p : MultiModal.Formula A ApE) = .var p := by rw [translateKB4]

/-- Translation of falsum $\ulcorner \bot \urcorner = \bot$. -/
@[simp, grind =] theorem translateKB4_bot :
    translateKB4 (Ap := Ap) (.bot : MultiModal.Formula A ApE) = .bot := by rw [translateKB4]

/-- Translation commutes with negation. -/
@[simp, grind =] theorem translateKB4_neg (Φ : MultiModal.Formula A ApE) :
    translateKB4 (Ap := Ap) Φ.neg = (translateKB4 (Ap := Ap) Φ).neg := by rw [translateKB4]

/-- Translation commutes with conjunction. -/
@[simp, grind =] theorem translateKB4_and (Φ Ψ : MultiModal.Formula A ApE) :
    translateKB4 (Ap := Ap) (Φ.and Ψ) =
      (translateKB4 (Ap := Ap) Φ).conj (translateKB4 (Ap := Ap) Ψ) := by rw [translateKB4]

/-- Translation sends $\Box_a \Phi$ to $K_a^{\mathrm{unsafe}} \ulcorner \Phi \urcorner$. -/
@[simp, grind =] theorem translateKB4_box (a : A) (Φ : MultiModal.Formula A ApE) :
    translateKB4 (Ap := Ap) (.box a Φ) = .unsafeKnowledge a (translateKB4 (Ap := Ap) Φ) := by
  rw [translateKB4]

/-- Translation commutes with verum $\ulcorner \top \urcorner = \top$. -/
@[simp, grind =] theorem translateKB4_top :
    translateKB4 (Ap := Ap) (.top : MultiModal.Formula A ApE) = .top := by
  rw [MultiModal.Formula.top_def, WorldFormula.top_def, translateKB4_neg, translateKB4_bot]

/-- Translation commutes with disjunction. -/
@[simp, grind =] theorem translateKB4_or (Φ Ψ : MultiModal.Formula A ApE) :
    translateKB4 (Ap := Ap) (Φ.or Ψ) =
      (translateKB4 (Ap := Ap) Φ).disj (translateKB4 (Ap := Ap) Ψ) := by
  rw [MultiModal.Formula.or_def, WorldFormula.disj_def]
  simp only [translateKB4_neg, translateKB4_and]

/-- Translation commutes with implication. -/
@[simp, grind =] theorem translateKB4_imp (Φ Ψ : MultiModal.Formula A ApE) :
    translateKB4 (Ap := Ap) (Φ.imp Ψ) =
      (translateKB4 (Ap := Ap) Φ).imp (translateKB4 (Ap := Ap) Ψ) := by
  rw [MultiModal.Formula.imp_def, WorldFormula.imp_def]
  simp only [translateKB4_neg, translateKB4_and]

/-- Translation commutes with bi-implication. -/
@[simp, grind =] theorem translateKB4_iff (Φ Ψ : MultiModal.Formula A ApE) :
    translateKB4 (Ap := Ap) (Φ.iff Ψ) =
      (translateKB4 (Ap := Ap) Φ).biImp (translateKB4 (Ap := Ap) Ψ) := by
  rw [MultiModal.Formula.iff_def, WorldFormula.biImp_def, translateKB4_and,
    translateKB4_imp, translateKB4_imp]

/-- Translation sends $\Diamond_a \Phi$ to
$\neg K_a^{\mathrm{unsafe}} \neg \ulcorner \Phi \urcorner$. -/
@[simp, grind =] theorem translateKB4_dia (a : A) (Φ : MultiModal.Formula A ApE) :
    translateKB4 (Ap := Ap) (.dia a Φ) =
      .neg (.unsafeKnowledge a (.neg (translateKB4 (Ap := Ap) Φ))) := by
  rw [MultiModal.Formula.dia_def, translateKB4_neg, translateKB4_box, translateKB4_neg]

/-- Translation commutes with finite list conjunctions. -/
@[simp, grind =] theorem translateKB4_conjList (Φs : List (MultiModal.Formula A ApE)) :
    translateKB4 (Ap := Ap) (.conjList Φs) =
      WorldFormula.conjList (Φs.map (translateKB4 (Ap := Ap))) := by
  induction Φs <;> simp [MultiModal.Formula.conjList_nil, MultiModal.Formula.conjList_cons,
    WorldFormula.conjList_nil, WorldFormula.conjList_cons, *]

/-- Translation commutes with finite list disjunctions. -/
@[simp, grind =] theorem translateKB4_disjList (Φs : List (MultiModal.Formula A ApE)) :
    translateKB4 (Ap := Ap) (.disjList Φs) =
      WorldFormula.disjList (Φs.map (translateKB4 (Ap := Ap))) := by
  induction Φs <;> simp [MultiModal.Formula.disjList_nil, MultiModal.Formula.disjList_cons,
    WorldFormula.disjList_nil, WorldFormula.disjList_cons, *]

/-- Translation of symmetry axiom $\mathsf{B}_a(\Phi)$. -/
@[simp, grind =] theorem translateKB4_axiomB (a : A) (Φ : MultiModal.Formula A ApE) :
    translateKB4 (Ap := Ap) (axiomB a Φ) =
      (translateKB4 (Ap := Ap) Φ).imp
        (.unsafeKnowledge a (.neg (.unsafeKnowledge a (.neg (translateKB4 (Ap := Ap) Φ))))) := by
  rw [axiomB_def, translateKB4_imp, translateKB4_box, translateKB4_dia]

/-- Translation of non-emptiness axiom $\mathsf{NE}$ over a list of agents. -/
@[simp, grind =] theorem translateKB4_axiomNE (agents : List A) :
    translateKB4 (Ap := Ap) (axiomNE (ApE := ApE) agents) =
      WorldFormula.disjList (agents.map fun a => .neg (.unsafeKnowledge a .bot)) := by
  rw [axiomNE_def, translateKB4_disjList, List.map_map]; simp [Function.comp_def]

/-- Propositional evaluation of a translated formula $\ulcorner \Phi \urcorner$ agrees with
propositional evaluation of $\Phi$ under the induced assignment on translated subformulas. -/
theorem propEval_translateKB4 (v : WorldFormula A Ap ApE → Prop)
    (Φ : MultiModal.Formula A ApE) :
    (translateKB4 (Ap := Ap) Φ).propEval v ↔
      Φ.propEval fun Ψ => (translateKB4 (Ap := Ap) Ψ).propEval v := by
  induction Φ with
  | bot => simp
  | var p => simp
  | neg Φ ih => simp [ih]
  | and Φ Ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | box a Φ _ => simp

/-- The translation $\ulcorner - \urcorner$ maps every propositional tautology of
`MultiModal.Formula` to a propositional tautology of `WorldFormula`. -/
theorem translateKB4_isTautology_of_isPropositionalTautology {Φ : MultiModal.Formula A ApE}
    (h : Φ.IsPropositionalTautology) : (translateKB4 (Ap := Ap) Φ).IsTautology :=
  (WorldFormula.isTautology_iff _).2 fun v =>
    (propEval_translateKB4 (Ap := Ap) v Φ).2
      ((MultiModal.Formula.isPropositionalTautology_iff.1 h) fun Ψ =>
        (translateKB4 (Ap := Ap) Ψ).propEval v)

/-- The translation $\ulcorner - \urcorner$ preserves classical propositional tautologies. -/
theorem IsPropositionalTautology.translateKB4 {Φ : MultiModal.Formula A ApE}
    (h : Φ.IsPropositionalTautology) : (translateKB4 (Ap := Ap) Φ).IsTautology :=
  translateKB4_isTautology_of_isPropositionalTautology h

end FormulaTranslation

/-! ### Section 4.2: Semantic Equivalence (Proposition 27 and Corollary 28) -/

section SemanticTranslation

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}

/-- For any partial epistemic model $\mathcal{M}$, world $w \in \mathcal{M}$, and formula $\Phi$,
$\mathcal{M}, w \models \Phi$ if and only if
$\eta(\mathcal{M}), w \models_e \ulcorner \Phi \urcorner$. -/
theorem satisfies_iff_etaModel_satisfiesWorld_translateKB4
    (M : PartialEpistemicModel.{u, v, w₂} A ApE) (w : M.World)
    (Φ : MultiModal.Formula A ApE) :
    M.satisfies w Φ ↔
      (etaModel (Ap := Ap) M).satisfiesWorld w (translateKB4 (Ap := Ap) Φ) := by
  induction Φ generalizing w with
  | bot => simp
  | var p => simp
  | neg Φ ih => simp [ih]
  | and Φ Ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | box a Φ ih =>
    simp only [PartialEpistemicModel.satisfies_box_iff, translateKB4_box,
      etaModel_satisfiesWorld_unsafeKnowledge_iff, ih]

/-- In any chromatic hypergraph model $H$, unsafe knowledge $K_a^{\mathrm{unsafe}} \Psi$ holds
at hyperedge $e$ if and only if $\Psi$ holds at every hyperedge $e'$ related to $e$ in
$\kappa(H)$. -/
theorem kappaModel_satisfiesWorld_unsafeKnowledge_iff
    (H : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) (e : H.Edge) (a : A)
    (Ψ : WorldFormula A Ap ApE) :
    H.satisfiesWorld e (.unsafeKnowledge a Ψ) ↔
      ∀ e' : H.Edge, (kappaModel H).rel a e e' → H.satisfiesWorld e' Ψ := by
  rw [ChromaticHypergraphModel.satisfiesWorld_unsafeKnowledge_iff]
  exact ⟨fun h e' ⟨v, he, he'⟩ => h v he e' he', fun h v he e' he' => h e' ⟨v, he, he'⟩⟩

/-- For any chromatic hypergraph model $H$, hyperedge $e$, and formula $\Phi$,
$\kappa(H), e \models \Phi$ if and only if $H, e \models_e \ulcorner \Phi \urcorner$. -/
theorem kappaModel_satisfies_iff_satisfiesWorld_translateKB4
    (H : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) (e : H.Edge)
    (Φ : MultiModal.Formula A ApE) :
    (kappaModel H).satisfies e Φ ↔ H.satisfiesWorld e (translateKB4 (Ap := Ap) Φ) := by
  induction Φ generalizing e with
  | bot => simp
  | var p => simp [H.satisfiesWorld_var]
  | neg Φ ih => simp [ih]
  | and Φ Ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | box a Φ ih =>
    simp only [PartialEpistemicModel.satisfies_box_iff, translateKB4_box,
      kappaModel_satisfiesWorld_unsafeKnowledge_iff]
    exact forall_congr' fun e' => imp_congr_right fun _ => ih e'

/-- Satisfaction of a translated formula $\ulcorner \Phi \urcorner$ in a chromatic hypergraph
model is invariant under changing the agent valuation whenever the underlying chromatic hypergraph
and world valuation coincide. -/
theorem satisfiesWorld_translateKB4_congr_valAgent
    (M : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE)
    {Ap' : A → Type w₃} (valAgent' : ∀ a : A, Ap' a → Set (M.View a))
    (e : M.Edge) (Φ : MultiModal.Formula A ApE) :
    M.satisfiesWorld e (translateKB4 (Ap := Ap) Φ) ↔
      ({ toChromaticHypergraph := M.toChromaticHypergraph
         valAgent := valAgent'
         valWorld := M.valWorld } :
        ChromaticHypergraphModel.{u, v, w₃, w₂} A Ap' ApE).satisfiesWorld e
          (translateKB4 (Ap := Ap') Φ) :=
  (kappaModel_satisfies_iff_satisfiesWorld_translateKB4 M e Φ).symm.trans
    (kappaModel_satisfies_iff_satisfiesWorld_translateKB4
      { toChromaticHypergraph := M.toChromaticHypergraph
        valAgent := valAgent'
        valWorld := M.valWorld } e Φ)

/-- A formula $\Phi$ is valid in a partial epistemic model $\mathcal{M}$ if and only if
$\ulcorner \Phi \urcorner$ is valid in $\eta(\mathcal{M})$. -/
theorem validInModel_iff_etaModel_validWorldInModel_translateKB4
    (M : PartialEpistemicModel.{u, v, w₂} A ApE) (Φ : MultiModal.Formula A ApE) :
    M.ValidInModel Φ ↔
      (etaModel (Ap := Ap) M).ValidWorldInModel (translateKB4 (Ap := Ap) Φ) := by
  rw [PartialEpistemicModel.validInModel_iff, ChromaticHypergraphModel.validWorldInModel_iff]
  exact forall_congr' fun w => satisfies_iff_etaModel_satisfiesWorld_translateKB4 M w Φ

/-- For any chromatic hypergraph model $H$, $\Phi$ is valid in $\kappa(H)$ if and only if
$\ulcorner \Phi \urcorner$ is valid in $H$. -/
theorem kappaModel_validInModel_iff_validWorldInModel_translateKB4
    (H : ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE) (Φ : MultiModal.Formula A ApE) :
    (kappaModel H).ValidInModel Φ ↔ H.ValidWorldInModel (translateKB4 (Ap := Ap) Φ) := by
  rw [PartialEpistemicModel.validInModel_iff, ChromaticHypergraphModel.validWorldInModel_iff]
  exact forall_congr' fun e => kappaModel_satisfies_iff_satisfiesWorld_translateKB4 H e Φ

/-- Frame validity of $\Phi$ on a partial epistemic frame $F$ is equivalent to world-model
validity of $\ulcorner \Phi \urcorner$ in $\eta(F, \mathrm{val})$ across all world
valuations. -/
theorem validOnFrame_iff_etaObj_validWorld_translateKB4
    (F : PartialEpistemicFrame.{u, v} A) (Φ : MultiModal.Formula A ApE) :
    F.ValidOnFrame Φ ↔
      ∀ val : ApE → Set F.World,
        (etaModel (Ap := Ap) (PartialEpistemicModel.mk F val)).ValidWorldInModel
          (translateKB4 (Ap := Ap) Φ) := by
  rw [PartialEpistemicFrame.validOnFrame_iff]
  refine forall_congr' fun val => ?_
  rw [ChromaticHypergraphModel.validWorldInModel_iff]
  exact forall_congr' fun w =>
    satisfies_iff_etaModel_satisfiesWorld_translateKB4 (PartialEpistemicModel.mk F val) w Φ

/-- Frame validity of $\Phi$ on a partial epistemic frame $F$ is equivalent to world-model
validity of $\ulcorner \Phi \urcorner$ on $\eta(F)$ across all world valuations and all agent
valuations. -/
theorem validOnFrame_iff_etaObj_validWorld_forall_valAgent_translateKB4
    (F : PartialEpistemicFrame.{u, v} A) (Φ : MultiModal.Formula A ApE) :
    F.ValidOnFrame Φ ↔
      ∀ (val : ApE → Set F.World)
        (valAgent : ∀ a : A, Ap a → Set ((etaObj F).View a)),
        ({ toChromaticHypergraph := etaObj F
           valAgent := valAgent
           valWorld := val } :
          ChromaticHypergraphModel.{u, v, w₁, w₂} A Ap ApE).ValidWorldInModel
            (translateKB4 (Ap := Ap) Φ) := by
  rw [validOnFrame_iff_etaObj_validWorld_translateKB4 (Ap := Ap)]
  refine ⟨fun h val valAgent => ?_, fun h val => h val (fun _ _ => ∅)⟩
  rw [ChromaticHypergraphModel.validWorldInModel_iff]
  intro e
  have hval := (ChromaticHypergraphModel.validWorldInModel_iff _ _).1 (h val) e
  exact (satisfiesWorld_translateKB4_congr_valAgent
    (etaModel (Ap := Ap) (PartialEpistemicModel.mk F val)) valAgent e Φ).1 hval

/-- Global validity of a multimodal formula $\Phi$ across all partial epistemic models is
equivalent to global world validity (`ValidWorld`) of $\ulcorner \Phi \urcorner$ across all
chromatic hypergraph models. -/
theorem validInAllModels_iff_validWorld_translateKB4 (Φ : MultiModal.Formula A ApE) :
    PartialEpistemicModel.ValidInAllModels.{u, v, w₂} Φ ↔
      ValidWorld.{u, v, w₁, w₂} (translateKB4 (Ap := Ap) Φ) := by
  rw [PartialEpistemicModel.validInAllModels_iff, validWorld_iff]
  exact ⟨fun h H e =>
      (kappaModel_satisfies_iff_satisfiesWorld_translateKB4 H e Φ).1 (h (kappaModel H) e),
    fun h M w =>
      (satisfies_iff_etaModel_satisfiesWorld_translateKB4 (Ap := Ap) M w Φ).2
        (h (etaModel (Ap := Ap) M) w)⟩

end SemanticTranslation

/-! ### Section 4.2: Syntactic Embedding and Conservative Extension (Theorem 29) -/

section SyntacticEmbedding

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}

private theorem provableAgent_taut {a : A} {φ : AgentFormula A Ap ApE a}
    (h : ∀ v, φ.propEval v) : ProvableAgent φ :=
  ProvableAgent.taut ((AgentFormula.isTautology_iff φ).2 h)

private theorem provableWorld_taut {Φ : WorldFormula A Ap ApE} (h : ∀ v, Φ.propEval v) :
    ProvableWorld Φ :=
  ProvableWorld.taut ((WorldFormula.isTautology_iff Φ).2 h)

/-- Necessitation in `2CH` for the combined unsafe knowledge modality
$K_a^{\mathrm{unsafe}} = \mathsf{A}_a \mathsf{K}_a$. -/
theorem provableWorld_unsafeKnowledge_nec (a : A) {Φ : WorldFormula A Ap ApE}
    (h : ProvableWorld Φ) : ProvableWorld (.unsafeKnowledge a Φ) := by
  rw [WorldFormula.unsafeKnowledge_def]
  exact ProvableWorld.nec_world (ProvableAgent.nec_agent a h)

/-- Monotonicity rule (`RM`) in `2CH` for unsafe knowledge
$K_a^{\mathrm{unsafe}} = \mathsf{A}_a \mathsf{K}_a$. -/
theorem provableWorld_rm_unsafeKnowledge (a : A) {Φ Ψ : WorldFormula A Ap ApE}
    (h : ProvableWorld (Φ.imp Ψ)) :
    ProvableWorld ((WorldFormula.unsafeKnowledge a Φ).imp (.unsafeKnowledge a Ψ)) := by
  rw [WorldFormula.unsafeKnowledge_def, WorldFormula.unsafeKnowledge_def]
  exact ProvableWorld.rm_forallAgent (ProvableAgent.rm_boxWorld a h)

/-- The combined modality $K_a^{\mathrm{unsafe}} = \mathsf{A}_a \mathsf{K}_a$ satisfies modal
axiom $\mathsf{K}$ in `2CH`. -/
theorem provableWorld_unsafeKnowledge_K (a : A) (Φ Ψ : WorldFormula A Ap ApE) :
    ProvableWorld ((WorldFormula.unsafeKnowledge a (Φ.imp Ψ)).imp
      ((WorldFormula.unsafeKnowledge a Φ).imp (.unsafeKnowledge a Ψ))) := by
  simp only [WorldFormula.unsafeKnowledge_def]
  exact provableWorld_imp_trans (ProvableWorld.rm_forallAgent (provable_K_boxWorld a Φ Ψ))
    (provable_K_forallAgent (.boxWorld a Φ) (.boxWorld a Ψ))

/-- The combined modality $K_a^{\mathrm{unsafe}} = \mathsf{A}_a \mathsf{K}_a$ satisfies modal
axiom $\mathsf{B}$ in `2CH`. -/
theorem provableWorld_unsafeKnowledge_B (a : A) (Φ : WorldFormula A Ap ApE) :
    ProvableWorld (Φ.imp (.unsafeKnowledge a (.neg (.unsafeKnowledge a (.neg Φ))))) := by
  have hDiaToNegBox :
      ProvableAgent ((AgentFormula.diaWorld a Φ).imp (.neg (.boxWorld a Φ.neg))) :=
    provableAgent_imp_trans
      (ProvableAgent.rm_diaWorld a (provableWorld_taut (Φ := Φ.imp Φ.neg.neg) fun v => by simp))
      (provableAgent_taut fun v => by simp [AgentFormula.boxWorld_def])
  have hExToNegUnsafe :
      ProvableWorld
        ((WorldFormula.existsAgent a (.diaWorld a Φ)).imp (.neg (.unsafeKnowledge a Φ.neg))) :=
    provableWorld_imp_trans (ProvableWorld.rm_existsAgent hDiaToNegBox)
      (provableWorld_taut fun v => by
        simp [WorldFormula.unsafeKnowledge_def, WorldFormula.forallAgent_def])
  have hAgentStep :
      ProvableAgent
        ((AgentFormula.diaWorld a Φ).imp (.boxWorld a (.neg (.unsafeKnowledge a Φ.neg)))) :=
    provableAgent_imp_trans (provable_imp_boxWorld_existsAgent (.diaWorld a Φ))
      (ProvableAgent.rm_boxWorld a hExToNegUnsafe)
  rw [WorldFormula.unsafeKnowledge_def]
  exact provableWorld_imp_trans (provable_imp_forallAgent_diaWorld a Φ)
    (ProvableWorld.rm_forallAgent hAgentStep)

/-- The combined modality $K_a^{\mathrm{unsafe}} = \mathsf{A}_a \mathsf{K}_a$ satisfies modal
axiom $\mathsf{4}$ in `2CH`. -/
theorem provableWorld_unsafeKnowledge_four (a : A) (Φ : WorldFormula A Ap ApE) :
    ProvableWorld
      ((WorldFormula.unsafeKnowledge a Φ).imp (.unsafeKnowledge a (.unsafeKnowledge a Φ))) := by
  have hExToUnsafe : ProvableWorld
      ((WorldFormula.existsAgent a (.boxWorld a Φ)).imp (.unsafeKnowledge a Φ)) := by
    rw [WorldFormula.unsafeKnowledge_def]
    exact provable_existsAgent_imp_forallAgent (.boxWorld a Φ)
  have hWorld := ProvableWorld.rm_forallAgent
    (provableAgent_imp_trans (provable_boxWorld_imp_boxWorld_existsAgent_boxWorld a Φ)
      (ProvableAgent.rm_boxWorld a hExToUnsafe))
  rw [← WorldFormula.unsafeKnowledge_def, ← WorldFormula.unsafeKnowledge_def] at hWorld
  exact hWorld

/-- In `2CH`, $\mathsf{alive}(a)$ implies $\neg K_a^{\mathrm{unsafe}} \bot$. -/
theorem provableWorld_alive_imp_neg_unsafeKnowledge_bot (a : A) :
    ProvableWorld (Ap := Ap) (ApE := ApE)
      ((WorldFormula.alive a).imp (.neg (.unsafeKnowledge a .bot))) := by
  have hBoxBot :
      ProvableAgent (Ap := Ap) (ApE := ApE) ((AgentFormula.boxWorld a .bot).imp .bot) :=
    provableAgent_imp_trans (provable_boxWorld_imp_diaWorld a .bot)
      (ProvableAgent.adj1_mp (provableWorld_taut fun v => by simp))
  have hTopImpNegBox :
      ProvableAgent (Ap := Ap) (ApE := ApE) (AgentFormula.top.imp (.neg (.boxWorld a .bot))) :=
    ProvableAgent.mp (provableAgent_taut fun v => by simp) hBoxBot
  rw [WorldFormula.alive_def, WorldFormula.unsafeKnowledge_def]
  exact provableWorld_imp_trans (ProvableWorld.rm_existsAgent hTopImpNegBox)
    (provableWorld_taut fun v => by simp [WorldFormula.forallAgent_def])

private theorem provableWorld_disjList_map_imp {α : Type*} (l : List α)
    (f g : α → WorldFormula A Ap ApE) (hfg : ∀ x ∈ l, ProvableWorld ((f x).imp (g x))) :
    ProvableWorld ((WorldFormula.disjList (l.map f)).imp (WorldFormula.disjList (l.map g))) := by
  induction l with
  | nil => simp only [List.map_nil, WorldFormula.disjList_nil]; exact provableWorld_imp_self .bot
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, WorldFormula.disjList_cons, WorldFormula.disjList_cons]
    exact ProvableWorld.mp
      (ProvableWorld.mp (provableWorld_taut fun v => by simp; tauto)
        (hfg x List.mem_cons_self))
      (ih fun y hy => hfg y (List.mem_cons_of_mem x hy))

/-- The non-emptiness axiom $\mathsf{NE}$ ($\bigvee_{a \in \mathcal{A}} \neg K_a^{\mathrm{unsafe}}
\bot$) is derivable in `2CH`. -/
theorem provableWorld_unsafeKnowledge_ne (agents : List A) (hcover : ∀ a : A, a ∈ agents) :
    ProvableWorld (Ap := Ap) (ApE := ApE)
      (WorldFormula.disjList (agents.map fun a => .neg (.unsafeKnowledge a .bot))) :=
  ProvableWorld.mp
    (provableWorld_disjList_map_imp agents WorldFormula.alive
      (fun a => .neg (.unsafeKnowledge a .bot))
      fun a _ => provableWorld_alive_imp_neg_unsafeKnowledge_bot a)
    (ProvableWorld.ax_nonemptiness agents hcover)

/-- Forward syntactic embedding: every theorem of $\mathsf{KB4}_n + \mathsf{NE}$ translates to a
provable world theorem of `2CH`. -/
theorem KB4NEProvable.provableWorld_translateKB4 {Φ : MultiModal.Formula A ApE}
    (h : KB4NEProvable Φ) : ProvableWorld (translateKB4 (Ap := Ap) Φ) := by
  induction h with
  | taut ht => exact ProvableWorld.taut (IsPropositionalTautology.translateKB4 ht)
  | mp _ _ ih₁ ih₂ => rw [translateKB4_imp] at ih₁; exact ProvableWorld.mp ih₁ ih₂
  | nec a _ ih => rw [translateKB4_box]; exact provableWorld_unsafeKnowledge_nec a ih
  | ax_K a Φ Ψ =>
    rw [MultiModal.Formula.axiomK_def, translateKB4_imp, translateKB4_imp,
      translateKB4_box, translateKB4_box, translateKB4_box, translateKB4_imp]
    exact provableWorld_unsafeKnowledge_K a _ _
  | ax_B a Φ =>
    rw [translateKB4_axiomB]
    exact provableWorld_unsafeKnowledge_B a (translateKB4 (Ap := Ap) Φ)
  | ax_four a Φ =>
    rw [MultiModal.Formula.axiomFour_def, translateKB4_imp, translateKB4_box,
      translateKB4_box, translateKB4_box]
    exact provableWorld_unsafeKnowledge_four a (translateKB4 (Ap := Ap) Φ)
  | ax_ne agents hcover =>
    rw [translateKB4_axiomNE]
    exact provableWorld_unsafeKnowledge_ne agents hcover

/-- Conservative extension theorem: over any finite agent type `A`,
$\vdash_{\mathsf{KB4}_n + \mathsf{NE}} \Phi$ if and only if
$\vdash_e \ulcorner \Phi \urcorner$. -/
theorem kb4NEProvable_iff_provableWorld_translateKB4 [Finite A]
    (Φ : MultiModal.Formula A ApE) :
    KB4NEProvable Φ ↔ ProvableWorld (translateKB4 (Ap := Ap) Φ) :=
  ⟨KB4NEProvable.provableWorld_translateKB4, fun hProv =>
    kb4NEProvable_of_validInAllModels
      ((validInAllModels_iff_validWorld_translateKB4 (Ap := Ap) Φ).2 hProv.validWorld)⟩

end SyntacticEmbedding

/-! ### Section 4.2: Safe Knowledge $K_a^{\mathrm{safe}}$ Disproof and Repair -/

section SafeKnowledgeProperties

variable {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}

/-- Modal distribution of $\mathsf{A}_a$ over $\mathsf{E}_a$:
$\vdash_e \mathsf{A}_a(\varphi \Rightarrow \psi) \Rightarrow
(\mathsf{E}_a \varphi \Rightarrow \mathsf{E}_a \psi)$. -/
theorem provableWorld_forallAgent_imp_existsAgent_imp (a : A)
    (φ ψ : AgentFormula A Ap ApE a) :
    ProvableWorld ((WorldFormula.forallAgent a (φ.imp ψ)).imp
      ((WorldFormula.existsAgent a φ).imp (.existsAgent a ψ))) := by
  have hContrapos : ProvableWorld
      ((WorldFormula.forallAgent a (φ.imp ψ)).imp
        ((WorldFormula.forallAgent a ψ.neg).imp (.forallAgent a φ.neg))) :=
    provableWorld_imp_trans
      (ProvableWorld.rm_forallAgent (provableAgent_taut fun v => by simp; tauto))
      (provable_K_forallAgent ψ.neg φ.neg)
  have hExToNegForall : ProvableWorld
      ((WorldFormula.existsAgent a φ).imp (.neg (.forallAgent a φ.neg))) :=
    provableWorld_imp_trans
      (ProvableWorld.rm_existsAgent (provableAgent_taut (φ := φ.imp φ.neg.neg) fun v => by simp))
      (provableWorld_taut fun v => by simp [WorldFormula.forallAgent_def])
  have hNegForallToEx : ProvableWorld
      ((WorldFormula.forallAgent a ψ.neg).neg.imp (.existsAgent a ψ)) :=
    provableWorld_imp_trans
      (provableWorld_taut
        (Φ := (WorldFormula.forallAgent a ψ.neg).neg.imp (.existsAgent a ψ.neg.neg))
        fun v => by simp [WorldFormula.forallAgent_def])
      (ProvableWorld.rm_existsAgent (provableAgent_taut fun v => by simp))
  exact ProvableWorld.mp
    (ProvableWorld.mp (ProvableWorld.mp (provableWorld_taut fun v => by simp; tauto) hContrapos)
      hExToNegForall)
    hNegForallToEx

/-- The existential agent modality $\mathsf{E}_a$ satisfies modal axiom $\mathsf{K}$ in
`2CH`. -/
theorem provableWorld_K_existsAgent (a : A) (φ ψ : AgentFormula A Ap ApE a) :
    ProvableWorld ((WorldFormula.existsAgent a (φ.imp ψ)).imp
      ((WorldFormula.existsAgent a φ).imp (.existsAgent a ψ))) :=
  provableWorld_imp_trans (provable_existsAgent_imp_forallAgent (φ.imp ψ))
    (provableWorld_forallAgent_imp_existsAgent_imp a φ ψ)

/-- When agent $a$ is alive ($\mathsf{alive}(a)$), $\mathsf{A}_a \varphi$ implies
$\mathsf{E}_a \varphi$. -/
theorem provableWorld_alive_imp_forallAgent_imp_existsAgent (a : A)
    (φ : AgentFormula A Ap ApE a) :
    ProvableWorld ((WorldFormula.alive a).imp
      ((WorldFormula.forallAgent a φ).imp (.existsAgent a φ))) := by
  have hStep : ProvableWorld
      ((WorldFormula.forallAgent a φ).imp
        ((WorldFormula.existsAgent a .top).imp (.existsAgent a φ))) :=
    provableWorld_imp_trans
      (ProvableWorld.rm_forallAgent (provableAgent_taut fun v => by simp))
      (provableWorld_forallAgent_imp_existsAgent_imp a .top φ)
  rw [WorldFormula.alive_def]
  exact ProvableWorld.mp (provableWorld_taut fun v => by simp; tauto) hStep

/-- Safe knowledge $K_a^{\mathrm{safe}} \Phi$ implies unsafe knowledge
$K_a^{\mathrm{unsafe}} \Phi$ in `2CH`. -/
theorem provableWorld_safeKnowledge_imp_unsafeKnowledge (a : A) (Φ : WorldFormula A Ap ApE) :
    ProvableWorld ((WorldFormula.safeKnowledge a Φ).imp (.unsafeKnowledge a Φ)) := by
  rw [WorldFormula.safeKnowledge_def, WorldFormula.unsafeKnowledge_def]
  exact provable_existsAgent_imp_forallAgent (.boxWorld a Φ)

/-- When agent $a$ is alive ($\mathsf{alive}(a)$), unsafe knowledge implies safe knowledge in
`2CH`. -/
theorem provableWorld_alive_imp_unsafeKnowledge_imp_safeKnowledge (a : A)
    (Φ : WorldFormula A Ap ApE) :
    ProvableWorld ((WorldFormula.alive a).imp
      ((WorldFormula.unsafeKnowledge a Φ).imp (.safeKnowledge a Φ))) := by
  rw [WorldFormula.unsafeKnowledge_def, WorldFormula.safeKnowledge_def]
  exact provableWorld_alive_imp_forallAgent_imp_existsAgent a (.boxWorld a Φ)

/-- Monotonicity rule (`RM`) in `2CH` for safe knowledge
$K_a^{\mathrm{safe}} = \mathsf{E}_a \mathsf{K}_a$. -/
theorem provableWorld_rm_safeKnowledge (a : A) {Φ Ψ : WorldFormula A Ap ApE}
    (h : ProvableWorld (Φ.imp Ψ)) :
    ProvableWorld ((WorldFormula.safeKnowledge a Φ).imp (.safeKnowledge a Ψ)) := by
  rw [WorldFormula.safeKnowledge_def, WorldFormula.safeKnowledge_def]
  exact ProvableWorld.rm_existsAgent (ProvableAgent.rm_boxWorld a h)

/-- Safe knowledge $K_a^{\mathrm{safe}} = \mathsf{E}_a \mathsf{K}_a$ satisfies modal axiom
$\mathsf{K}$ in `2CH`. -/
theorem provableWorld_safeKnowledge_K (a : A) (Φ Ψ : WorldFormula A Ap ApE) :
    ProvableWorld ((WorldFormula.safeKnowledge a (Φ.imp Ψ)).imp
      ((WorldFormula.safeKnowledge a Φ).imp (.safeKnowledge a Ψ))) := by
  simp only [WorldFormula.safeKnowledge_def]
  exact provableWorld_imp_trans (ProvableWorld.rm_existsAgent (provable_K_boxWorld a Φ Ψ))
    (provableWorld_K_existsAgent a (.boxWorld a Φ) (.boxWorld a Ψ))

/-- Safe knowledge $K_a^{\mathrm{safe}} = \mathsf{E}_a \mathsf{K}_a$ satisfies veracity (modal
axiom $\mathsf{T}$) in `2CH`. -/
theorem provableWorld_safeKnowledge_T (a : A) (Φ : WorldFormula A Ap ApE) :
    ProvableWorld ((WorldFormula.safeKnowledge a Φ).imp Φ) := by
  rw [WorldFormula.safeKnowledge_def]
  exact provable_existsAgent_boxWorld_imp a Φ

/-- Safe knowledge $K_a^{\mathrm{safe}} = \mathsf{E}_a \mathsf{K}_a$ satisfies positive
introspection (modal axiom $\mathsf{4}$) unconditionally in `2CH`, refuting the claim that
$\mathsf{4}$ fails for safe knowledge. -/
theorem provableWorld_safeKnowledge_four (a : A) (Φ : WorldFormula A Ap ApE) :
    ProvableWorld
      ((WorldFormula.safeKnowledge a Φ).imp (.safeKnowledge a (.safeKnowledge a Φ))) := by
  have hAgent :
      ProvableAgent ((AgentFormula.boxWorld a Φ).imp (.boxWorld a (.safeKnowledge a Φ))) := by
    rw [WorldFormula.safeKnowledge_def]
    exact provable_boxWorld_imp_boxWorld_existsAgent_boxWorld a Φ
  have hWorld := ProvableWorld.rm_existsAgent hAgent
  rw [← WorldFormula.safeKnowledge_def, ← WorldFormula.safeKnowledge_def] at hWorld
  exact hWorld

/-- When agent $a$ is alive ($\mathsf{alive}(a)$), safe knowledge $K_a^{\mathrm{safe}}$
satisfies modal axiom $\mathsf{B}$ in `2CH`. -/
theorem provableWorld_alive_imp_safeKnowledge_B (a : A) (Φ : WorldFormula A Ap ApE) :
    ProvableWorld ((WorldFormula.alive a).imp
      (Φ.imp (.safeKnowledge a (.neg (.safeKnowledge a (.neg Φ)))))) := by
  have hNegUnsafeToNegSafe : ProvableWorld
      ((WorldFormula.unsafeKnowledge a Φ.neg).neg.imp (.neg (.safeKnowledge a Φ.neg))) :=
    ProvableWorld.mp (provableWorld_taut fun v => by simp; tauto)
      (provableWorld_safeKnowledge_imp_unsafeKnowledge a Φ.neg)
  have hΦToUnsafeNegSafe : ProvableWorld
      (Φ.imp (.unsafeKnowledge a (.neg (.safeKnowledge a Φ.neg)))) :=
    provableWorld_imp_trans (provableWorld_unsafeKnowledge_B a Φ)
      (provableWorld_rm_unsafeKnowledge a hNegUnsafeToNegSafe)
  have hAliveConv : ProvableWorld
      ((WorldFormula.alive a).imp
        ((WorldFormula.unsafeKnowledge a (.neg (.safeKnowledge a Φ.neg))).imp
          (.safeKnowledge a (.neg (.safeKnowledge a Φ.neg))))) :=
    provableWorld_alive_imp_unsafeKnowledge_imp_safeKnowledge a (.neg (.safeKnowledge a Φ.neg))
  exact ProvableWorld.mp
    (ProvableWorld.mp (provableWorld_taut fun v => by simp; tauto) hΦToUnsafeNegSafe) hAliveConv

/-- When `A` has at most one agent, every world keeps that agent alive, so safe knowledge
$K_a^{\mathrm{safe}}$ satisfies modal axiom $\mathsf{B}$ unconditionally in `2CH`. -/
theorem provableWorld_safeKnowledge_B_of_finite_subsingleton [Finite A] [Subsingleton A]
    (a : A) (Φ : WorldFormula A Ap ApE) :
    ProvableWorld (Φ.imp (.safeKnowledge a (.neg (.safeKnowledge a (.neg Φ))))) := by
  cases nonempty_fintype A
  have halive : ProvableWorld (Ap := Ap) (ApE := ApE) (.alive a) :=
    ProvableWorld.mp
      (provableWorld_disjList_imp _ fun Ψ hΨ => by
        rcases List.mem_map.1 hΨ with ⟨b, _, rfl⟩
        rw [Subsingleton.elim b a]
        exact provableWorld_imp_self _)
      (provableWorld_nonemptiness_univ (A := A) (Ap := Ap) (ApE := ApE))
  exact ProvableWorld.mp (provableWorld_alive_imp_safeKnowledge_B a Φ) halive

private noncomputable def deadAgentOneEdgeModel {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}
    (b : A) : ChromaticHypergraphModel.{u, 0, w₁, w₂} A Ap ApE where
  Edge := Unit
  View c := PLift (c = b)
  proj c _ :=
    let _ := Classical.propDecidable (c = b)
    if h : c = b then some (PLift.up h) else none
  proj_surj c v := ⟨(), by dsimp only; split_ifs with h <;> first | rfl | exact absurd v.down h⟩
  exists_proj_isSome _ :=
    ⟨b, by dsimp only; split_ifs with h <;> first | rfl | exact absurd rfl h⟩
  valAgent _ _ := ∅
  valWorld _ := ∅

private theorem deadAgentOneEdgeModel_proj_ne {A : Type u} {Ap : A → Type w₁} {ApE : Type w₂}
    {a b : A} (hne : a ≠ b) :
    (deadAgentOneEdgeModel (Ap := Ap) (ApE := ApE) b).proj a () = none := by
  dsimp only [deadAgentOneEdgeModel]; split_ifs with h <;> first | exact absurd h hne | rfl

/-- Failure of necessitation for safe knowledge whenever `a ≠ b`. -/
theorem not_provableWorld_safeKnowledge_top_of_ne {a b : A} (hne : a ≠ b) :
    ¬ ProvableWorld (Ap := Ap) (ApE := ApE) (.safeKnowledge a .top) := by
  intro h
  let M := deadAgentOneEdgeModel (Ap := Ap) (ApE := ApE) b
  have hsat := (M.validWorldInModel_iff _).1 (h.sound (M := M)) ()
  exact M.not_satisfiesWorld_safeKnowledge_of_isDead (deadAgentOneEdgeModel_proj_ne hne) .top hsat

/-- Failure of unrelativized axiom $\mathsf{B}$ for safe knowledge whenever `a ≠ b`. -/
theorem not_provableWorld_safeKnowledge_B_top_of_ne {a b : A} (hne : a ≠ b) :
    ¬ ProvableWorld (Ap := Ap) (ApE := ApE)
      (WorldFormula.top.imp (.safeKnowledge a (.neg (.safeKnowledge a (.neg .top))))) := by
  intro h
  let M := deadAgentOneEdgeModel (Ap := Ap) (ApE := ApE) b
  have hsat := (M.validWorldInModel_iff _).1 (h.sound (M := M)) ()
  have htop : M.satisfiesWorld ( () : M.Edge ) .top := (M.satisfiesWorld_top ()).2 trivial
  exact M.not_satisfiesWorld_safeKnowledge_of_isDead (deadAgentOneEdgeModel_proj_ne hne) _
    ((M.satisfiesWorld_imp ( () : M.Edge ) _ _).1 hsat htop)

/-- In `exampleM1` at hyperedge `exampleH1Ab` (where agent `c` is dead), safe knowledge
$K_c^{\mathrm{safe}} \top$ fails. -/
theorem not_satisfiesWorld_exampleM1_safeKnowledge_top :
    ¬ exampleM1.satisfiesWorld exampleH1Ab (.safeKnowledge ThreeAgent.c .top) :=
  exampleM1.not_satisfiesWorld_safeKnowledge_of_isDead (by decide) .top

/-- Failure of necessitation for safe knowledge witnessed by `exampleM1`. -/
theorem not_provableWorld_exampleM1_safeKnowledge_top :
    ¬ ProvableWorld (A := ThreeAgent) (Ap := fun _ => Unit) (ApE := Unit)
        (.safeKnowledge ThreeAgent.c .top) :=
  fun h => not_satisfiesWorld_exampleM1_safeKnowledge_top
    ((exampleM1.validWorldInModel_iff _).1 (h.sound (M := exampleM1)) exampleH1Ab)

/-- In `exampleM1` at hyperedge `exampleH1Ab`, unrelativized axiom $\mathsf{B}$ for safe
knowledge fails for dead agent `c`. -/
theorem not_satisfiesWorld_exampleM1_safeKnowledge_B_top :
    ¬ exampleM1.satisfiesWorld exampleH1Ab
        (WorldFormula.top.imp
          (.safeKnowledge ThreeAgent.c (.neg (.safeKnowledge ThreeAgent.c (.neg .top))))) := by
  rw [exampleM1.satisfiesWorld_imp, exampleM1.satisfiesWorld_top]
  intro h
  exact exampleM1.not_satisfiesWorld_safeKnowledge_of_isDead (by decide) _ (h trivial)

/-- Failure of unrelativized axiom $\mathsf{B}$ for safe knowledge witnessed by `exampleM1`. -/
theorem not_provableWorld_exampleM1_safeKnowledge_B_top :
    ¬ ProvableWorld (A := ThreeAgent) (Ap := fun _ => Unit) (ApE := Unit)
        (WorldFormula.top.imp
          (.safeKnowledge ThreeAgent.c (.neg (.safeKnowledge ThreeAgent.c (.neg .top))))) :=
  fun h => not_satisfiesWorld_exampleM1_safeKnowledge_B_top
    ((exampleM1.validWorldInModel_iff _).1 (h.sound (M := exampleM1)) exampleH1Ab)

end SafeKnowledgeProperties

end Papers.arxiv_2308_00477
