module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Dominic P. Mulligan, "A
   modest proposal: explicit support for foundational pluralism", arXiv:2302.10137,
   https://arxiv.org/abs/2302.10137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10137.Semantics

/-!
# Semantic Soundness and Consistency of Repaired Pluralistic HOL

Using the standard HOL semantics defined in `Papers.arxiv_2302_10137.Semantics`, this module
proves semantic soundness and logical consistency (`¬ (∅ ⊢ ⊥ : ℓ)`) for the repaired pluralistic
deduction systems `PluralBoolND`, `PluralND`, `ClassicalND`, and `CoreND`.

This contrasts directly with the inconsistency of unamended Figure 2 (`LiteralND`) proved in
`Papers.arxiv_2302_10137.SourceNotes` via unamended `(NexE)`.

## Main definitions

* `Papers.arxiv_2302_10137.classicalToPlural`: taint-label embedding from `{I, C}` into
  `{I, W, C, Ch}`.

## Main results

* `pluralBoolND_sound`: every theorem of `PluralBoolND` is valid in every standard `HOLModel`.
* `pluralBoolND_consistent`: `¬ PluralBoolND ∅ Term.bot ℓ`.
* `pluralND_consistent`: `¬ PluralND ∅ Term.bot ℓ`.
* `classicalND_consistent`: `¬ ClassicalND ∅ Term.bot ℓ`.
* `coreND_consistent`: `¬ CoreND A extraEq ∅ Term.bot ℓ`.
-/

public section

namespace Papers.arxiv_2302_10137

/-- Semantic soundness of `PluralBoolND`: every derivable sequent `Γ ⊢ φ : ℓ` (including Excluded
Middle, Weak Excluded Middle, Axiom of Choice, and `Bool` recursor axioms) is valid in every
standard `HOLModel`. -/
theorem pluralBoolND_sound {Γ : Context} {φ : Term} {ℓ : PluralLabel}
    (h : PluralBoolND Γ φ ℓ) :
    ∀ (M : HOLModel) (env : SemEnv M),
      (∀ ψ ∈ Γ, evalFormula M env ψ) → evalFormula M env φ := by
  induction h with
  | init _ hmem => intro M env hΓ; exact hΓ _ hmem
  | trueI _ => intro M env _; rw [evalFormula_top]; trivial
  | falseE _ _ ih =>
    intro M env hΓ
    have hbot := ih M env hΓ
    rw [evalFormula_bot] at hbot
    exact False.elim hbot
  | lift _ _ ih => exact ih
  | refl _ hr =>
    intro M env _
    rw [evalFormula_eq M env hr hr]
  | sym h₁ ih =>
    intro M env hΓ
    obtain ⟨hr, hs, _⟩ := HasType.eq_inv (ND.wellTyped wellFormedAx_pluralBool h₁)
    rw [evalFormula_eq M env hs hr]
    have h1 := ih M env hΓ
    rw [evalFormula_eq M env hr hs] at h1
    exact h1.symm
  | trans h₁ h₂ ih₁ ih₂ =>
    intro M env hΓ
    obtain ⟨hr, hs, _⟩ := HasType.eq_inv (ND.wellTyped wellFormedAx_pluralBool h₁)
    obtain ⟨_, ht, _⟩ := HasType.eq_inv (ND.wellTyped wellFormedAx_pluralBool h₂)
    rw [evalFormula_eq M env hr ht]
    have e1 := ih₁ M env hΓ; rw [evalFormula_eq M env hr hs] at e1
    have e2 := ih₂ M env hΓ; rw [evalFormula_eq M env hs ht] at e2
    exact e1.trans e2
  | @lamCong Γ₀ r s x τ τ' ℓ₀ h₁ hτ hfv ih =>
    intro M env hΓ
    obtain ⟨hr, hs, _⟩ := HasType.eq_inv (ND.wellTyped wellFormedAx_pluralBool h₁)
    rw [evalFormula_eq M env (HasType.lam hr hτ) (HasType.lam hs hτ),
      evalTerm_lam M env hr hτ, evalTerm_lam M env hs hτ]
    funext a
    have hΓ' : ∀ ψ ∈ Γ₀, evalFormula M (updateEnv env ⟨x, τ⟩ a) ψ := by
      intro ψ hψ
      have hnot : ⟨x, τ⟩ ∉ ψ.fv := fun hv => hfv (Context.mem_fv_of_mem hψ hv)
      have hcongr : evalFormula M (updateEnv env ⟨x, τ⟩ a) ψ = evalFormula M env ψ :=
        evalFormula_congr_env
          (fun v hv => updateEnv_ne env (fun (heq : v = ⟨x, τ⟩) => hnot (heq ▸ hv)) a)
      rw [hcongr]
      exact hΓ ψ hψ
    have e := ih M (updateEnv env ⟨x, τ⟩ a) hΓ'
    rwa [evalFormula_eq M _ hr hs] at e
  | appCong h₁ h₂ hfr ih₁ ih₂ =>
    intro M env hΓ
    obtain ⟨hf, hg, _⟩ := HasType.eq_inv (ND.wellTyped wellFormedAx_pluralBool h₁)
    obtain ⟨hr, hs, _⟩ := HasType.eq_inv (ND.wellTyped wellFormedAx_pluralBool h₂)
    rw [evalFormula_eq M env hfr (HasType.app hg hs),
      evalTerm_app M env hr, evalTerm_app M env hs]
    have e1 := ih₁ M env hΓ; rw [evalFormula_eq M env hf hg] at e1
    have e2 := ih₂ M env hΓ; rw [evalFormula_eq M env hr hs] at e2
    rw [e1, e2]
  | @subst Γ₀ φ₀ r₀ x τ ℓ₀ h₁ hr ih =>
    intro M env hΓ
    have hφ := ND.wellTyped wellFormedAx_pluralBool h₁
    have hΓv := ND.context_valid wellFormedAx_pluralBool h₁
    rw [evalFormula_subst M env hφ hr]
    refine ih M (updateEnv env ⟨x, τ⟩ (evalTerm M env r₀ τ)) (fun ψ hψ => ?_)
    have hsub := hΓ (ψ.subst ⟨x, τ⟩ r₀) (Context.mem_subst_of_mem hψ)
    rwa [evalFormula_subst M env (Context.hasType_of_mem hΓv hψ) hr] at hsub
  | beta _ hlam hs =>
    intro M env _
    obtain ⟨_, heq, hr, hτ⟩ := HasType.lam_inv hlam
    cases (PreType.arrow_inj heq).2
    rw [evalFormula_eq M env (HasType.app hlam hs) (HasType.subst hr hs),
      evalTerm_app M env hs, evalTerm_lam M env hr hτ, evalTerm_subst M env hr hs]
  | @tySubst Γ₀ φ₀ β τ ℓ₀ h₁ hτ ih =>
    intro M env hΓ
    have hφ := ND.wellTyped wellFormedAx_pluralBool h₁
    have hΓv := ND.context_valid wellFormedAx_pluralBool h₁
    rw [evalFormula_typeSubst M env hφ hτ]
    refine ih (M.pullback β τ hτ) (pullbackEnv env β τ hτ) (fun ψ hψ => ?_)
    have hsub := hΓ (ψ.typeSubst β τ) (Context.mem_typeSubst_of_mem hψ)
    rwa [evalFormula_typeSubst M env (Context.hasType_of_mem hΓv hψ) hτ] at hsub
  | @eta Γ₀ f x τ τ' _ hlam hfv =>
    intro M env _
    obtain ⟨_, heq, happ, hτ⟩ := HasType.lam_inv hlam
    cases (PreType.arrow_inj heq).2
    obtain ⟨σ, hf, hx⟩ := HasType.app_inv happ
    obtain ⟨hx_eq, _⟩ := HasType.var_inv hx
    cases hx_eq
    rw [evalFormula_eq M env hlam hf, evalTerm_lam M env happ hτ]
    funext a
    rw [evalTerm_app M _ (HasType.var hτ), evalTerm_var, updateEnv_self]
    have hcongr : evalTerm M (updateEnv env ⟨x, τ⟩ a) f (τ.arrow τ') =
        evalTerm M env f (τ.arrow τ') :=
      evalTerm_congr_env
        (fun v hv => updateEnv_ne env (fun (heq : v = ⟨x, τ⟩) => hfv (heq ▸ hv)) a)
    rw [hcongr]
  | @negI Γ₀ φ₀ _ h₁ ih =>
    intro M env hΓ
    have hφ : HasType φ₀ .prop :=
      Context.hasType_of_valid_union_singleton (ND.context_valid wellFormedAx_pluralBool h₁)
    rw [evalFormula_not M env hφ]
    intro hφ_true
    have hbot := ih M env (fun ψ hψ => by
      rcases Finset.mem_union.mp hψ with h | h
      · exact hΓ ψ h
      · rw [Finset.mem_singleton.mp h]; exact hφ_true)
    rwa [evalFormula_bot] at hbot
  | negE h₁ _ ih₁ ih₂ =>
    intro M env hΓ
    have hφ := ND.wellTyped wellFormedAx_pluralBool h₁
    rw [evalFormula_bot]
    have h2 := ih₂ M env hΓ
    rw [evalFormula_not M env hφ] at h2
    exact h2 (ih₁ M env hΓ)
  | iffE1 h₁ _ ih₁ ih₂ =>
    intro M env hΓ
    obtain ⟨hφ, hψ⟩ := HasType.iff_inv (ND.wellTyped wellFormedAx_pluralBool h₁)
    have e := ih₁ M env hΓ
    rw [evalFormula_iff M env hφ hψ] at e
    exact e ▸ ih₂ M env hΓ
  | wk _ _ ih =>
    intro M env hΓ
    exact ih M env (fun χ hχ => hΓ χ (Finset.mem_union_left _ hχ))
  | iffE2 h₁ _ ih₁ ih₂ =>
    intro M env hΓ
    obtain ⟨hφ, hψ⟩ := HasType.iff_inv (ND.wellTyped wellFormedAx_pluralBool h₁)
    have e := ih₁ M env hΓ
    rw [evalFormula_iff M env hφ hψ] at e
    exact e.symm ▸ ih₂ M env hΓ
  | @iffI Γ₀ φ₀ ψ₀ _ h₁ h₂ ih₁ ih₂ =>
    intro M env hΓ
    have hφ := ND.wellTyped wellFormedAx_pluralBool h₁
    have hψ := ND.wellTyped wellFormedAx_pluralBool h₂
    rw [evalFormula_iff M env hφ hψ]
    refine propext ⟨fun hφt => ih₂ M env (fun χ hχ => ?_), fun hψt => ih₁ M env (fun χ hχ => ?_)⟩
    · rcases Finset.mem_union.mp hχ with h | h
      · exact hΓ χ h
      · rw [Finset.mem_singleton.mp h]; exact hφt
    · rcases Finset.mem_union.mp hχ with h | h
      · exact hΓ χ h
      · rw [Finset.mem_singleton.mp h]; exact hψt
  | conjI h₁ h₂ ih₁ ih₂ =>
    intro M env hΓ
    rw [evalFormula_and M env (ND.wellTyped wellFormedAx_pluralBool h₁)
      (ND.wellTyped wellFormedAx_pluralBool h₂)]
    exact ⟨ih₁ M env hΓ, ih₂ M env hΓ⟩
  | conjE1 h₁ ih =>
    intro M env hΓ
    obtain ⟨hφ, hψ⟩ := HasType.and_inv (ND.wellTyped wellFormedAx_pluralBool h₁)
    have h := ih M env hΓ
    rw [evalFormula_and M env hφ hψ] at h
    exact h.1
  | conjE2 h₁ ih =>
    intro M env hΓ
    obtain ⟨hφ, hψ⟩ := HasType.and_inv (ND.wellTyped wellFormedAx_pluralBool h₁)
    have h := ih M env hΓ
    rw [evalFormula_and M env hφ hψ] at h
    exact h.2
  | disjI1 h₁ hψ ih =>
    intro M env hΓ
    rw [evalFormula_or M env (ND.wellTyped wellFormedAx_pluralBool h₁) hψ]
    exact Or.inl (ih M env hΓ)
  | @disjE Γ₀ φ₀ ψ₀ _ _ h₁ _ _ ih₁ ih₂ ih₃ =>
    intro M env hΓ
    obtain ⟨hφ, hψ⟩ := HasType.or_inv (ND.wellTyped wellFormedAx_pluralBool h₁)
    have hd := ih₁ M env hΓ
    rw [evalFormula_or M env hφ hψ] at hd
    rcases hd with hφt | hψt
    · exact ih₂ M env (fun χ hχ => (Finset.mem_union.mp hχ).elim (hΓ χ)
        (fun h => Finset.mem_singleton.mp h ▸ hφt))
    · exact ih₃ M env (fun χ hχ => (Finset.mem_union.mp hχ).elim (hΓ χ)
        (fun h => Finset.mem_singleton.mp h ▸ hψt))
  | disjI2 h₁ hφ ih =>
    intro M env hΓ
    rw [evalFormula_or M env hφ (ND.wellTyped wellFormedAx_pluralBool h₁)]
    exact Or.inr (ih M env hΓ)
  | @impI Γ₀ φ₀ ψ₀ _ h₁ ih =>
    intro M env hΓ
    have hφ :=
      Context.hasType_of_valid_union_singleton (ND.context_valid wellFormedAx_pluralBool h₁)
    have hψ := ND.wellTyped wellFormedAx_pluralBool h₁
    rw [evalFormula_imp M env hφ hψ]
    intro hφt
    exact ih M env (fun χ hχ => (Finset.mem_union.mp hχ).elim (hΓ χ)
      (fun h => Finset.mem_singleton.mp h ▸ hφt))
  | impE h₁ _ ih₁ ih₂ =>
    intro M env hΓ
    obtain ⟨hφ, hψ⟩ := HasType.imp_inv (ND.wellTyped wellFormedAx_pluralBool h₁)
    have hi := ih₁ M env hΓ
    rw [evalFormula_imp M env hφ hψ] at hi
    exact hi (ih₂ M env hΓ)
  | @allE Γ₀ φ₀ r x τ _ h₁ hr ih =>
    intro M env hΓ
    obtain ⟨hφ, hτ⟩ := HasType.all_inv (ND.wellTyped wellFormedAx_pluralBool h₁)
    have ha := ih M env hΓ
    rw [evalFormula_all M env hφ hτ] at ha
    rw [evalFormula_subst M env hφ hr]
    exact ha (evalTerm M env r τ)
  | @allI Γ₀ φ₀ x τ _ h₁ hτ hfv ih =>
    intro M env hΓ
    have hφ := ND.wellTyped wellFormedAx_pluralBool h₁
    rw [evalFormula_all M env hφ hτ]
    intro a
    refine ih M (updateEnv env ⟨x, τ⟩ a) (fun ψ hψ => ?_)
    have hnot : ⟨x, τ⟩ ∉ ψ.fv := fun hv => hfv (Context.mem_fv_of_mem hψ hv)
    have hcongr : evalFormula M (updateEnv env ⟨x, τ⟩ a) ψ = evalFormula M env ψ :=
      evalFormula_congr_env
        (fun v hv => updateEnv_ne env (fun (heq : v = ⟨x, τ⟩) => hnot (heq ▸ hv)) a)
    rw [hcongr]
    exact hΓ ψ hψ
  | @exI Γ₀ φ₀ r x τ _ h₁ hr ih =>
    intro M env hΓ
    have hφ := HasType.of_subst (ND.wellTyped wellFormedAx_pluralBool h₁) hr
    rw [evalFormula_ex M env hφ hr.implies_kinding]
    refine ⟨evalTerm M env r τ, ?_⟩
    have h := ih M env hΓ
    rwa [evalFormula_subst M env hφ hr] at h
  | @exE Γ₀ φ₀ ψ₀ x y τ _ h₁ h₂ hfv ih₁ ih₂ =>
    intro M env hΓ
    obtain ⟨hφ, hτ⟩ := HasType.ex_inv (ND.wellTyped wellFormedAx_pluralBool h₁)
    have hex := ih₁ M env hΓ
    rw [evalFormula_ex M env hφ hτ] at hex
    obtain ⟨a, ha⟩ := hex
    simp only [Finset.mem_union, not_or] at hfv
    have hΓ' : ∀ χ ∈ Γ₀ ∪ {φ₀.subst ⟨x, τ⟩ (Term.var y τ)},
        evalFormula M (updateEnv env ⟨y, τ⟩ a) χ := by
      intro χ hχ
      rcases Finset.mem_union.mp hχ with hmem | hsing
      · have hnot : ⟨y, τ⟩ ∉ χ.fv := fun hv => hfv.1.1 (Context.mem_fv_of_mem hmem hv)
        have hcongr : evalFormula M (updateEnv env ⟨y, τ⟩ a) χ = evalFormula M env χ :=
          evalFormula_congr_env
            (fun v hv => updateEnv_ne env (fun (heq : v = ⟨y, τ⟩) => hnot (heq ▸ hv)) a)
        rw [hcongr]
        exact hΓ χ hmem
      · rw [Finset.mem_singleton.mp hsing,
          evalFormula_subst M _ hφ (HasType.var hτ), evalTerm_var, updateEnv_self]
        have hcongr : evalFormula M (updateEnv (updateEnv env ⟨y, τ⟩ a) ⟨x, τ⟩ a) φ₀ =
            evalFormula M (updateEnv env ⟨x, τ⟩ a) φ₀ := by
          refine evalFormula_congr_env (fun v hv => ?_)
          by_cases hvx : v = ⟨x, τ⟩
          · subst hvx; simp
          · have hvy : v ≠ ⟨y, τ⟩ := fun heq => hfv.1.2 (heq ▸ hv)
            simp [hvx, hvy]
        rwa [hcongr]
    have hψ_a := ih₂ M (updateEnv env ⟨y, τ⟩ a) hΓ'
    have hcongr : evalFormula M (updateEnv env ⟨y, τ⟩ a) ψ₀ = evalFormula M env ψ₀ :=
      evalFormula_congr_env
        (fun v hv => updateEnv_ne env (fun (heq : v = ⟨y, τ⟩) => hfv.2 (heq ▸ hv)) a)
    rwa [hcongr] at hψ_a
  | ax hax =>
    intro M env _
    cases hax with
    | plural hp =>
      cases hp with
      | lem _ hφ =>
        rw [evalFormula_or M env hφ (HasType.not hφ), evalFormula_not M env hφ]
        exact Classical.em _
      | wem _ hφ =>
        rw [evalFormula_or M env (HasType.not hφ) (HasType.not (HasType.not hφ)),
          evalFormula_not M env (HasType.not hφ), evalFormula_not M env hφ]
        exact Classical.em _
      | @choice P x y f τ₁ τ₂ _ hP hxP hyP hfP hxy =>
        have hkP := hP.implies_kinding
        have hτ₁ : HasKind τ₁ .star := (HasKind.arrow_inv hkP).2.1
        have hτ₂ : HasKind τ₂ .star := (HasKind.arrow_inv (HasKind.arrow_inv hkP).2.2).2.1
        have hτ₁₂ : HasKind (τ₁.arrow τ₂) .star := HasKind.arrow hτ₁ hτ₂
        have hPxy : HasType (Term.app (Term.app P (Term.var x τ₁)) (Term.var y τ₂)) .prop :=
          HasType.app (HasType.app hP (HasType.var hτ₁)) (HasType.var hτ₂)
        have hPxfx : HasType
            (Term.app (Term.app P (Term.var x τ₁))
              (Term.app (Term.var f (τ₁.arrow τ₂)) (Term.var x τ₁))) .prop :=
          HasType.app (HasType.app hP (HasType.var hτ₁))
            (HasType.app (HasType.var hτ₁₂) (HasType.var hτ₁))
        rw [evalFormula_choiceFormula M env hP]
        intro htot
        have hsk : ∀ a : (interpTy M.tyVal τ₁).carrier,
            ∃ b : (interpTy M.tyVal τ₂).carrier,
              (evalTerm M env P (τ₁.arrow (τ₂.arrow .prop))) a b := by
          intro a
          have ha := htot a
          rw [evalFormula_ex M _ hPxy hτ₂] at ha
          obtain ⟨b, hb⟩ := ha
          refine ⟨b, ?_⟩
          rw [evalFormula_app M _ (HasType.var hτ₂), evalTerm_app M _ (HasType.var hτ₁),
            evalTerm_var, evalTerm_var, updateEnv_self, updateEnv_ne _ hxy, updateEnv_self] at hb
          have hPeq : evalTerm M (updateEnv (updateEnv env ⟨x, τ₁⟩ a) ⟨y, τ₂⟩ b) P
              (τ₁.arrow (τ₂.arrow .prop)) =
              evalTerm M env P (τ₁.arrow (τ₂.arrow .prop)) :=
            evalTerm_congr_env (fun v hv => by
              have hvy : v ≠ ⟨y, τ₂⟩ := fun heq => hyP (heq ▸ hv)
              have hvx : v ≠ ⟨x, τ₁⟩ := fun heq => hxP (heq ▸ hv)
              simp [hvy, hvx])
          rwa [hPeq] at hb
        obtain ⟨g, hg⟩ := Classical.skolem.mp hsk
        let g' : (interpTy M.tyVal (τ₁.arrow τ₂)).carrier := g
        refine ⟨g', ?_⟩
        rw [evalFormula_all M _ hPxfx hτ₁]
        intro a
        have hxf : (⟨x, τ₁⟩ : TermVar) ≠ ⟨f, τ₁.arrow τ₂⟩ := fun h =>
          PreType.ne_arrow_left τ₁ τ₂ (congrArg TermVar.ty h)
        rw [evalFormula_app M _ (HasType.app (HasType.var hτ₁₂) (HasType.var hτ₁)),
          evalTerm_app M _ (HasType.var hτ₁), evalTerm_app M _ (HasType.var hτ₁),
          evalTerm_var, evalTerm_var, updateEnv_self, updateEnv_ne _ hxf.symm, updateEnv_self]
        have hPeq : evalTerm M (updateEnv (updateEnv env ⟨f, τ₁.arrow τ₂⟩ g') ⟨x, τ₁⟩ a) P
            (τ₁.arrow (τ₂.arrow .prop)) =
            evalTerm M env P (τ₁.arrow (τ₂.arrow .prop)) :=
          evalTerm_congr_env (fun v hv => by
            have hvx : v ≠ ⟨x, τ₁⟩ := fun heq => hxP (heq ▸ hv)
            have hvf : v ≠ ⟨f, τ₁.arrow τ₂⟩ := fun heq => hfP (heq ▸ hv)
            simp [hvx, hvf])
        rw [hPeq]
        exact hg a
    | @iteTrue t f τ _ ht hf =>
      have hτ := ht.implies_kinding
      have hite : HasType (Term.ite τ Term.btrue t f) τ :=
        HasType.app (HasType.app (HasType.app
          (HasType.const (HasKind.arrow HasKind.bool (HasKind.arrow hτ (HasKind.arrow hτ hτ))))
          hasType_btrue) ht) hf
      rw [evalFormula_eq M env hite ht, evalTerm_ite M env hasType_btrue ht hf, evalTerm_btrue]
      rfl
    | @iteFalse t f τ _ ht hf =>
      have hτ := ht.implies_kinding
      have hite : HasType (Term.ite τ Term.bfalse t f) τ :=
        HasType.app (HasType.app (HasType.app
          (HasType.const (HasKind.arrow HasKind.bool (HasKind.arrow hτ (HasKind.arrow hτ hτ))))
          hasType_bfalse) ht) hf
      rw [evalFormula_eq M env hite hf, evalTerm_ite M env hasType_bfalse ht hf, evalTerm_bfalse]
      rfl

/-- Logical consistency of `PluralBoolND`: `⊥` is not derivable in the empty context at any
taint-label `ℓ`. -/
theorem pluralBoolND_consistent (ℓ : PluralLabel) : ¬ PluralBoolND ∅ Term.bot ℓ := by
  intro h
  let env : SemEnv HOLModel.std := fun v => (interpTy HOLModel.std.tyVal v.ty).default
  have hbot := pluralBoolND_sound h HOLModel.std env (fun _ hmem => by cases hmem)
  rwa [evalFormula_bot] at hbot

/-- Logical consistency of `PluralND`: `⊥` is not derivable in `{I, W, C, Ch}` at any label. -/
theorem pluralND_consistent (ℓ : PluralLabel) : ¬ PluralND ∅ Term.bot ℓ := by
  intro h
  exact pluralBoolND_consistent ℓ
    (ND.mono (fun _ _ e => e) (fun _ _ _ a => PluralBoolAx.plural a) h)

/-- Translation of `{I, C}` taint labels into `{I, W, C, Ch}`. -/
def classicalToPlural : ClassicalLabel → PluralLabel
  | .base => .base
  | .atom () => PluralLabel.C
  | .join ℓ₁ ℓ₂ => .join (classicalToPlural ℓ₁) (classicalToPlural ℓ₂)

private theorem classicalToPlural_equiv {ℓ ℓ' : ClassicalLabel}
    (h : TaintEquiv (TaintExpr.algebra Unit) ClassicalEq ℓ ℓ') :
    TaintEquiv (TaintExpr.algebra PluralAtom) PluralEq
      (classicalToPlural ℓ) (classicalToPlural ℓ') := by
  induction h with
  | refl _ => exact .refl trivial
  | sym _ ih => exact .sym ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | idem _ => exact .idem trivial
  | comm _ _ => exact .comm trivial trivial
  | assoc _ _ _ => exact .assoc trivial trivial trivial
  | cong _ _ ih₁ ih₂ => exact .cong ih₁ ih₂
  | base _ => exact .base trivial
  | ax hax _ _ =>
    cases hax
    exact TaintEquiv.trans (TaintEquiv.comm trivial trivial) (TaintEquiv.base trivial)

/-- Logical consistency of `ClassicalND`: `⊥` is not derivable in `{I, C}` at any label. -/
theorem classicalND_consistent (ℓ : ClassicalLabel) : ¬ ClassicalND ∅ Term.bot ℓ := by
  intro h
  have htr : ∀ {Γ φ l}, ClassicalND Γ φ l → PluralND Γ φ (classicalToPlural l) := by
    intro Γ φ l hd
    induction hd with
    | init hΓ hmem => exact .init hΓ hmem
    | trueI hΓ => exact .trueI hΓ
    | falseE _ hφ ih => exact .falseE ih hφ
    | lift _ hle ih =>
      exact .lift ih ((TaintLe.iff_equiv trivial).mpr (classicalToPlural_equiv hle.to_equiv))
    | refl hΓ hr => exact .refl hΓ hr
    | sym _ ih => exact .sym ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | lamCong _ hτ hfv ih => exact .lamCong ih hτ hfv
    | appCong _ _ hfr ih₁ ih₂ => exact .appCong ih₁ ih₂ hfr
    | subst _ hr ih => exact .subst ih hr
    | beta hΓ hlam hs => exact .beta hΓ hlam hs
    | tySubst _ hτ ih => exact .tySubst ih hτ
    | eta hΓ hlam hfv => exact .eta hΓ hlam hfv
    | negI _ ih => exact .negI ih
    | negE _ _ ih₁ ih₂ => exact .negE ih₁ ih₂
    | iffE1 _ _ ih₁ ih₂ => exact .iffE1 ih₁ ih₂
    | wk _ hψ ih => exact .wk ih hψ
    | iffE2 _ _ ih₁ ih₂ => exact .iffE2 ih₁ ih₂
    | iffI _ _ ih₁ ih₂ => exact .iffI ih₁ ih₂
    | conjI _ _ ih₁ ih₂ => exact .conjI ih₁ ih₂
    | conjE1 _ ih => exact .conjE1 ih
    | conjE2 _ ih => exact .conjE2 ih
    | disjI1 _ hψ ih => exact .disjI1 ih hψ
    | disjE _ _ _ ih₁ ih₂ ih₃ => exact .disjE ih₁ ih₂ ih₃
    | disjI2 _ hφ ih => exact .disjI2 ih hφ
    | impI _ ih => exact .impI ih
    | impE _ _ ih₁ ih₂ => exact .impE ih₁ ih₂
    | allE _ hr ih => exact .allE ih hr
    | allI _ hτ hfv ih => exact .allI ih hτ hfv
    | exI _ hr ih => exact .exI ih hr
    | exE _ _ hfv ih₁ ih₂ => exact .exE ih₁ ih₂ hfv
    | ax hax =>
      cases hax with
      | lem hΓ hφ => exact .ax (.lem hΓ hφ)
  exact pluralND_consistent (classicalToPlural ℓ) (htr h)

/-- Logical consistency of `CoreND` over any taint algebra `A` and extra equations `extraEq`:
`⊥` is not derivable in the empty context at any label `ℓ`. -/
theorem coreND_consistent {α : Type*} {A : TaintAlgebra α} {extraEq : α → α → Prop} (ℓ : α) :
    ¬ CoreND A extraEq ∅ Term.bot ℓ := by
  intro h
  have htr : ∀ {Γ φ l}, CoreND A extraEq Γ φ l → ClassicalND Γ φ ClassicalLabel.I := by
    intro Γ φ l hd
    induction hd with
    | init hΓ hmem => exact .init hΓ hmem
    | trueI hΓ => exact .trueI hΓ
    | falseE _ hφ ih => exact .falseE ih hφ
    | lift _ _ ih => exact ih
    | refl hΓ hr => exact .refl hΓ hr
    | sym _ ih => exact .sym ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | lamCong _ hτ hfv ih => exact .lamCong ih hτ hfv
    | appCong _ _ hfr ih₁ ih₂ => exact .appCong ih₁ ih₂ hfr
    | subst _ hr ih => exact .subst ih hr
    | beta hΓ hlam hs => exact .beta hΓ hlam hs
    | tySubst _ hτ ih => exact .tySubst ih hτ
    | eta hΓ hlam hfv => exact .eta hΓ hlam hfv
    | negI _ ih => exact .negI ih
    | negE _ _ ih₁ ih₂ => exact .negE ih₁ ih₂
    | iffE1 _ _ ih₁ ih₂ => exact .iffE1 ih₁ ih₂
    | wk _ hψ ih => exact .wk ih hψ
    | iffE2 _ _ ih₁ ih₂ => exact .iffE2 ih₁ ih₂
    | iffI _ _ ih₁ ih₂ => exact .iffI ih₁ ih₂
    | conjI _ _ ih₁ ih₂ => exact .conjI ih₁ ih₂
    | conjE1 _ ih => exact .conjE1 ih
    | conjE2 _ ih => exact .conjE2 ih
    | disjI1 _ hψ ih => exact .disjI1 ih hψ
    | disjE _ _ _ ih₁ ih₂ ih₃ => exact .disjE ih₁ ih₂ ih₃
    | disjI2 _ hφ ih => exact .disjI2 ih hφ
    | impI _ ih => exact .impI ih
    | impE _ _ ih₁ ih₂ => exact .impE ih₁ ih₂
    | allE _ hr ih => exact .allE ih hr
    | allI _ hτ hfv ih => exact .allI ih hτ hfv
    | exI _ hr ih => exact .exI ih hr
    | exE _ _ hfv ih₁ ih₂ => exact .exE ih₁ ih₂ hfv
    | ax hax => exact False.elim (not_coreAx hax)
  exact classicalND_consistent ClassicalLabel.I (htr h)

end Papers.arxiv_2302_10137

end
