module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahiro Yamada, "Wright's Strict
   Finitistic Logic in the Classical Metatheory: The Propositional Case", arXiv:2301.12070 (v1),
   https://arxiv.org/abs/2301.12070, DOI: https://doi.org/10.1007/s10992-022-09698-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.HereThere
public import Papers.arxiv_2301_12070.SequentCalculus

/-!
# Relations Between Strict Finitistic Logic, Classical Logic, and Intermediate Logics

Formalization of the first part of Section 2.5 (together with the intermediate-logic comparison in
Section 1.5) of Yamada (2023): the theorem set `sfLogic` of strict finitistic logic $\mathbf{SF}$,
strict inclusion $\mathbf{SF} \subsetneq \mathbf{CPC}$, the classical part $\mathrm{cl}(v)$ of
an `SFModel`, the stability criterion for classical theorems to be $\mathbf{SF}$-theorems,
equivalence of universal assertibility with $\mathbf{CPC}$, two-world valuation transfer comparing
intuitionistic and strict finitistic forcing on `Bool`, strict inclusions $\mathbf{HT} \subsetneq
\mathbf{SF} \subsetneq \mathbf{CPC}$ and $L \subsetneq \mathbf{SF}$ for every proper
intermediate logic $L < \mathbf{CPC}$, and non-closure of $\mathbf{SF}$ under Modus Ponens.

## Main declarations

- `Papers.arxiv_2301_12070.sfLogic`: theorem set `{A : SFForm | SFDeriv [] [A]}` of
  $\mathbf{SF}$, with semantic equivalences `mem_sfLogic_iff_sfValid` and
  `mem_sfLogic_iff_sfTwoValid`.
- `Papers.arxiv_2301_12070.forall_twoNode_isStable_iff_sfDeriv_negNeg`,
  `Papers.arxiv_2301_12070.forall_twoNode_isStable_iff_em_mem_sfLogic`: characterization of
  $\mathcal{W}_2$-stability by $\neg\neg A \vdash_{\mathbf{SF}} A$ and $\vdash_{\mathbf{SF}} A
  \lor \neg A$.
- `Papers.arxiv_2301_12070.SFModel.classicalPart`,
  `Papers.arxiv_2301_12070.SFModel.eval_classicalPart_iff`: the classical Boolean valuation
  associated with variable assertibility in `W : SFModel`.
- `Papers.arxiv_2301_12070.mem_sfLogic_of_mem_cpcLogic_of_twoNode_isStable`: every classical
  theorem stable across $\mathcal{W}_2$ is a theorem of $\mathbf{SF}$.
- `Papers.arxiv_2301_12070.sfAssertible_iff_mem_cpcLogic`,
  `Papers.arxiv_2301_12070.sfAssertible_iff_negNeg_mem_sfLogic`: coincidence of universal strict
  finitistic assertibility $\models_{\mathcal{W}}^A A$ with $\mathbf{CPC}$ theoremhood and
  $\vdash_{\mathbf{SF}} \neg\neg A$.
- `Papers.arxiv_2301_12070.intForces_true_iff_ofBoolValuation`,
  `Papers.arxiv_2301_12070.ofBoolValuation_forces_false_of_intForces`,
  `Papers.arxiv_2301_12070.sfTwoValid_of_kripkeValidOn_bool`: two-world valuation transfer
  between intuitionistic and strict finitistic forcing on `Bool`.
- `Papers.arxiv_2301_12070.htLogic_subset_sfLogic`,
  `Papers.arxiv_2301_12070.htLogic_ssubset_sfLogic`,
  `Papers.arxiv_2301_12070.sfLogic_ssubset_cpcLogic`,
  `Papers.arxiv_2301_12070.ssubset_sfLogic_of_lt_cpcLogic`: strict inclusion chain
  $\mathbf{HT} \subsetneq \mathbf{SF} \subsetneq \mathbf{CPC}$ and containment of all proper
  intermediate logics strictly below $\mathbf{CPC}$.
- `Papers.arxiv_2301_12070.not_mp_closed_sfLogic`,
  `Papers.arxiv_2301_12070.not_exists_intermediateLogic_eq_sfLogic`: failure of Modus Ponens in
  `sfLogic`, showing `sfLogic` is not itself an intermediate logic.

## Source correspondence

- `SF_Prop_26Dec2022.tex`:
  - Theorem set $\mathbf{SF}$ and $\mathcal{V}_2$-stability equivalences: `sfLogic`,
    `forall_twoNode_isStable_iff_sfDeriv_negNeg`,
    `forall_twoNode_isStable_iff_em_mem_sfLogic`.
  - Classical part $\mathrm{cl}(v)$ and $\mathbf{SF} \subsetneq \mathbf{CPC}$:
    `SFModel.classicalPart`, `SFModel.eval_classicalPart_iff`, `sfLogic_subset_cpcLogic`,
    `sfLogic_ssubset_cpcLogic`.
  - Stability sufficiency for classical theorems ($\vdash_{\mathbf{CPC}} A$ and $A$ stable in
    $\mathcal{V}_2$ imply $\vdash_{\mathbf{SF}} A$):
    `mem_sfLogic_of_mem_cpcLogic_of_twoNode_isStable`.
  - `\label{corollary: Assertibility is CPC}`: `sfAssertible_iff_mem_cpcLogic`,
    `sfAssertible_iff_negNeg_mem_sfLogic`.
  - Intuitionistic vs strict finitistic forcing on `Bool` (`\Vvdash_v` vs `\models_v`):
    `intForces_true_iff_ofBoolValuation`, `ofBoolValuation_forces_false_of_intForces`,
    `ofBoolValuation_valid_of_intValidInKripke`, `sfTwoValid_of_kripkeValidOn_bool`.
  - `\label{proposition: HT subseteq SF}`: `htLogic_subset_sfLogic`, `htLogic_ssubset_sfLogic`,
    `htLogic_ssubset_sfLogic_ssubset_cpcLogic`.
  - Section 1.5 (`L ⊊ SF` for every proper intermediate logic and Footnote 12):
    `ssubset_sfLogic_of_lt_cpcLogic`, `not_mp_closed_sfLogic`,
    `not_exists_intermediateLogic_eq_sfLogic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12070

/-! ### The Theorem Set $\mathbf{SF}$ and $\mathcal{W}_2$-Stability -/

/-- Set of theorems of strict finitistic propositional logic $\mathbf{SF}$: formulas `A` with
$\vdash_{\mathbf{SF}} A$. -/
def sfLogic : Set SFForm := {A : SFForm | SFDeriv [] [A]}

/-- Definitional unfolding of `sfLogic`. -/
lemma sfLogic_def : sfLogic = {A : SFForm | SFDeriv [] [A]} := rfl

/-- Membership characterization of `sfLogic`. -/
@[simp, grind =] lemma mem_sfLogic_iff {A : SFForm} : A ∈ sfLogic ↔ SFDeriv [] [A] := Iff.rfl

/-- Membership in `sfLogic` coincides with universal strict finitistic validity `SFValid`. -/
theorem mem_sfLogic_iff_sfValid {A : SFForm} : A ∈ sfLogic ↔ SFValid A :=
  sfDeriv_empty_singleton_iff_sfValid

/-- Membership in `sfLogic` coincides with 2-node strict finitistic validity `SFTwoValid`. -/
theorem mem_sfLogic_iff_sfTwoValid {A : SFForm} : A ∈ sfLogic ↔ SFTwoValid A :=
  sfDeriv_empty_singleton_iff_sfTwoValid

/-- Stability of `A` across all 2-node models $\mathcal{W}_2$ is equivalent to
$\neg\neg A \vdash_{\mathbf{SF}} A$. -/
theorem forall_twoNode_isStable_iff_sfDeriv_negNeg {A : SFForm} :
    (∀ W : SFModel, W.IsTwoNode → W.IsStable A) ↔ SFDeriv [A.neg.neg] [A] := by
  refine ⟨fun h ↦ SFDeriv.complete_twoNode ?_, fun h W _ ↦ ?_⟩
  · intro W hW k hk
    exact h W hW k fun B hB ↦ hk B (by simpa using hB)
  · intro k hk
    exact h.sound W k fun B hB ↦ hk B (by simpa using hB)

/-- Stability of `A` across all models $\mathcal{W}$ is equivalent to
$\neg\neg A \vdash_{\mathbf{SF}} A$. -/
theorem forall_sfModel_isStable_iff_sfDeriv_negNeg {A : SFForm} :
    (∀ W : SFModel, W.IsStable A) ↔ SFDeriv [A.neg.neg] [A] :=
  ⟨fun h ↦ forall_twoNode_isStable_iff_sfDeriv_negNeg.mp fun W _ ↦ h W,
   fun h W k hk ↦ h.sound W k fun B hB ↦ hk B (by simpa using hB)⟩

/-- Stability of `A` across $\mathcal{W}_2$ is equivalent to $\vdash_{\mathbf{SF}} A \lor \neg A$.
-/
theorem forall_twoNode_isStable_iff_em_mem_sfLogic {A : SFForm} :
    (∀ W : SFModel, W.IsTwoNode → W.IsStable A) ↔ A.or A.neg ∈ sfLogic :=
  forall_twoNode_isStable_iff_sfDeriv_negNeg.trans (SFDeriv.negNeg_to_iff_em A)

/-- Every formula in `IsST` is $\mathbf{SF}$-stable across all models $\mathcal{W}$. -/
theorem forall_sfModel_isStable_of_isST {A : SFForm} (h : IsST A) :
    ∀ W : SFModel, W.IsStable A :=
  fun _ ↦ SFModel.isStable_of_isST h

/-! ### Classical Part $\mathrm{cl}(v)$, Classical Inclusion, and Assertibility -/

private lemma bool_inf_eq_true {a b : Bool} : (a ⊓ b = true) ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private lemma bool_sup_eq_true {a b : Bool} : (a ⊔ b = true) ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

private lemma bool_himp_eq_true {a b : Bool} : (a ⇨ b = true) ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private lemma bool_compl_compl_eq_true {a : Bool} : aᶜᶜ = true ↔ a = true := by
  cases a <;> decide

namespace SFModel

/-- Classical part $\mathrm{cl}(v) : \mathbb{N} \to \mathbb{B}$ of the valuation of `W : SFModel`,
assigning `true` to variable `p` iff $p$ is prevalent (equivalently, assertible) in `W`. -/
noncomputable def classicalPart (W : SFModel) (p : ℕ) : Bool := by
  classical
  exact decide (W.Prevalent (.var p))

/-- Definitional characterization of `W.classicalPart p = true`. -/
@[simp, grind =] theorem classicalPart_eq_true_iff (W : SFModel) (p : ℕ) :
    W.classicalPart p = true ↔ W.Prevalent (.var p) := by
  classical
  simp [classicalPart]

/-- Evaluating `A` under `W.classicalPart` yields `true` iff `A` is assertible in `W`. -/
@[simp, grind =] theorem eval_classicalPart_iff (W : SFModel) (A : SFForm) :
    A.eval W.classicalPart = true ↔ W.Assertible A := by
  induction A with
  | var p =>
    simp [classicalPart_eq_true_iff, prevalent_iff_assertible]
  | bot =>
    change false = true ↔ W.Assertible .bot
    simp [not_assertible_bot]
  | and B C ihB ihC =>
    rw [IntFormula.eval_and, bool_inf_eq_true, assertible_and_iff, ihB, ihC]
  | or B C ihB ihC =>
    rw [IntFormula.eval_or, bool_sup_eq_true, assertible_or_iff, ihB, ihC]
  | imp B C ihB ihC =>
    rw [IntFormula.eval_imp, bool_himp_eq_true, assertible_imp_iff, ihB, ihC, imp_iff_not_or]

end SFModel

/-- Every theorem of $\mathbf{SF}$ is a classical tautology (`sfLogic ⊆ cpcLogic`). -/
theorem sfLogic_subset_cpcLogic : sfLogic ⊆ (cpcLogic : Set SFForm) := fun _ h ↦
  mem_cpcLogic_iff.mpr (SFDeriv.classicIntProvable_of_empty h)

/-- Strict inclusion $\mathbf{SF} \subsetneq \mathbf{CPC}$: excluded middle for `var 0` belongs
to `cpcLogic` but not to `sfLogic`. -/
theorem sfLogic_ssubset_cpcLogic : sfLogic ⊂ (cpcLogic : Set SFForm) := by
  refine ⟨sfLogic_subset_cpcLogic, fun hsub ↦ ?_⟩
  let em0 : SFForm := (IntFormula.var 0).or (IntFormula.var 0).neg
  have hcpc : em0 ∈ cpcLogic := mem_cpcLogic_iff_heytingValid_bool.mpr heytingValid_bool_em
  have hsf : SFValid em0 := mem_sfLogic_iff_sfValid.mp (hsub hcpc)
  exact SFModel.twoNodeVarZero_not_valid_em (hsf SFModel.twoNodeVarZero)

/-- Double negation of every classical tautology is universally valid in $\mathcal{W}$,
and hence a theorem of $\mathbf{SF}$. -/
theorem negNeg_mem_sfLogic_of_mem_cpcLogic {A : SFForm} (hcpc : A ∈ cpcLogic) :
    A.neg.neg ∈ sfLogic := by
  refine mem_sfLogic_iff_sfValid.mpr fun W ↦ ?_
  rw [SFModel.valid_neg_neg_iff_assertible, ← W.eval_classicalPart_iff A]
  exact mem_cpcLogic_iff_heytingValid_bool.mp hcpc W.classicalPart

/-- Stability criterion: if `A ∈ cpcLogic` and `A` is stable across $\mathcal{W}_2$, then
`A ∈ sfLogic`. -/
theorem mem_sfLogic_of_mem_cpcLogic_of_twoNode_isStable {A : SFForm} (hcpc : A ∈ cpcLogic)
    (hstab : ∀ W : SFModel, W.IsTwoNode → W.IsStable A) : A ∈ sfLogic :=
  SFDeriv.cut (negNeg_mem_sfLogic_of_mem_cpcLogic hcpc)
    (forall_twoNode_isStable_iff_sfDeriv_negNeg.mp hstab)

/-- Every classically valid formula belonging to $\mathrm{ST}$ is a theorem of $\mathbf{SF}$. -/
theorem mem_sfLogic_of_mem_cpcLogic_of_isST {A : SFForm} (hcpc : A ∈ cpcLogic) (hST : IsST A) :
    A ∈ sfLogic :=
  mem_sfLogic_of_mem_cpcLogic_of_twoNode_isStable hcpc fun _ _ ↦ SFModel.isStable_of_isST hST

/-- Universal strict finitistic assertibility coincides with $\mathbf{SF}$-derivability of double
negation ($\models_{\mathcal{W}}^A A \iff \vdash_{\mathbf{SF}} \neg\neg A$). -/
theorem sfAssertible_iff_negNeg_mem_sfLogic {A : SFForm} :
    SFAssertible A ↔ A.neg.neg ∈ sfLogic := by
  rw [mem_sfLogic_iff_sfValid, sfValid_iff, sfAssertible_iff]
  refine forall_congr' fun W ↦ ?_
  exact SFModel.valid_neg_neg_iff_assertible.symm

/-- Universal strict finitistic assertibility coincides with classical propositional logic
($\models_{\mathcal{W}}^A A \iff \vdash_{\mathbf{CPC}} A$). -/
theorem sfAssertible_iff_mem_cpcLogic {A : SFForm} : SFAssertible A ↔ A ∈ cpcLogic := by
  refine ⟨fun h ↦ mem_cpcLogic_iff_heytingValid_bool.mpr fun v ↦ ?_, fun h W ↦ ?_⟩
  · have hnn : A.neg.neg ∈ cpcLogic :=
      sfLogic_subset_cpcLogic (sfAssertible_iff_negNeg_mem_sfLogic.mp h)
    have hbv : (A.neg.neg).eval v = true := mem_cpcLogic_iff_heytingValid_bool.mp hnn v
    rw [IntFormula.eval_neg, IntFormula.eval_neg, bool_compl_compl_eq_true] at hbv
    exact hbv
  · exact (W.eval_classicalPart_iff A).mp (mem_cpcLogic_iff_heytingValid_bool.mp h W.classicalPart)

/-- Separation witness: `var 0 ∨ ¬ var 0` is universally assertible and classically valid, yet
not a theorem of $\mathbf{SF}$. -/
theorem sfAssertible_em_not_mem_sfLogic :
    let em0 : SFForm := (IntFormula.var 0).or (IntFormula.var 0).neg
    SFAssertible em0 ∧ em0 ∈ cpcLogic ∧ em0 ∉ sfLogic := by
  intro em0
  have hcpc : em0 ∈ cpcLogic := mem_cpcLogic_iff_heytingValid_bool.mpr heytingValid_bool_em
  refine ⟨sfAssertible_iff_mem_cpcLogic.mpr hcpc, hcpc, fun hsf ↦ ?_⟩
  exact SFModel.twoNodeVarZero_not_valid_em (mem_sfLogic_iff_sfValid.mp hsf SFModel.twoNodeVarZero)

/-! ### Comparison with Here-and-There $\mathbf{HT}$ and Proper Intermediate Logics -/

/-- On a 2-node model `Bool` (`false < true`), intuitionistic forcing and strict finitistic forcing
agree at `true`. -/
theorem intForces_true_iff_ofBoolValuation (v : ℕ → UpperSet Bool)
    (hfin : ∀ b : Bool, {p : ℕ | b ∈ v p}.Finite) (A : SFForm) :
    IntFormula.Forces v true A ↔ (SFModel.ofBoolValuation v hfin).Forces true A := by
  induction A with
  | var p => rfl
  | bot => rfl
  | and B C ihB ihC => exact and_congr ihB ihC
  | or B C ihB ihC => exact or_congr ihB ihC
  | imp B C ihB ihC =>
    rw [IntFormula.forces_imp]
    refine ⟨fun h b hb hBb ↦ ?_, fun h b hb hBb ↦ ?_⟩
    · have hbeq : b = true := le_antisymm (Bool.le_true b) hb
      subst b
      exact ⟨true, le_rfl, ihC.mp (h le_rfl (ihB.mpr hBb))⟩
    · have hbeq : b = true := le_antisymm (Bool.le_true b) hb
      subst b
      obtain ⟨b', hb', hCb'⟩ := h true le_rfl (ihB.mp hBb)
      have hb'eq : b' = true := le_antisymm (Bool.le_true b') hb'
      exact ihC.mpr (hb'eq ▸ hCb')

/-- On a 2-node model `Bool` (`false < true`), intuitionistic forcing at the root `false` implies
strict finitistic forcing at `false`. -/
theorem ofBoolValuation_forces_false_of_intForces (v : ℕ → UpperSet Bool)
    (hfin : ∀ b : Bool, {p : ℕ | b ∈ v p}.Finite) (A : SFForm) :
    IntFormula.Forces v false A → (SFModel.ofBoolValuation v hfin).Forces false A := by
  induction A with
  | var p => exact id
  | bot => exact id
  | and B C ihB ihC => exact fun ⟨hB, hC⟩ ↦ ⟨ihB hB, ihC hC⟩
  | or B C ihB ihC => exact fun h ↦ h.elim (Or.inl ∘ ihB) (Or.inr ∘ ihC)
  | imp B C _ _ =>
    intro h b _ hBb
    have hBt_sf : (SFModel.ofBoolValuation v hfin).Forces true B :=
      hBb.mono (Bool.le_true b)
    have hBt_int : IntFormula.Forces v true B :=
      (intForces_true_iff_ofBoolValuation v hfin B).mpr hBt_sf
    have hCt_int : IntFormula.Forces v true C := h (Bool.false_le true) hBt_int
    exact ⟨true, Bool.le_true b,
      (intForces_true_iff_ofBoolValuation v hfin C).mp hCt_int⟩

/-- Sharpness witness: strict finitistic forcing at `false` in `twoNodeVarZero` holds for
`peirceFormula` whereas intuitionistic forcing at `false` fails. -/
theorem twoNodeVarZero_forces_peirce_not_intForces :
    let v : ℕ → UpperSet Bool := fun p ↦ if p = 0 then UpperSet.Ici true else ⊤
    SFModel.twoNodeVarZero.Forces false peirceFormula ∧
      ¬ IntFormula.Forces v false peirceFormula := by
  intro v
  refine ⟨SFModel.valid_peirce SFModel.twoNodeVarZero (.var 0) (.var 1) false, fun h ↦ ?_⟩
  have h1 :
      IntFormula.Forces v false (((IntFormula.var 0).imp (IntFormula.var 1)).imp (.var 0)) := by
    intro b _ h01
    cases b
    · exfalso
      have h0t : IntFormula.Forces v true (.var 0) := by
        simp [v, UpperSet.mem_Ici_iff]
      have h1t : IntFormula.Forces v true (.var 1) := h01 (Bool.false_le true) h0t
      simp [v] at h1t
    · exfalso
      have h0t : IntFormula.Forces v true (.var 0) := by
        simp [v, UpperSet.mem_Ici_iff]
      have h1t : IntFormula.Forces v true (.var 1) := h01 le_rfl h0t
      simp [v] at h1t
  have h0f : IntFormula.Forces v false (.var 0) := h (le_rfl) h1
  have hlt : true ≤ false := by simpa [v, UpperSet.mem_Ici_iff] using h0f
  exact absurd hlt (by decide)

/-- Intuitionistic validity under a 2-node valuation `v` on `Bool` implies strict finitistic
validity in `SFModel.ofBoolValuation v hfin`. -/
theorem ofBoolValuation_valid_of_intValidInKripke (v : ℕ → UpperSet Bool)
    (hfin : ∀ b : Bool, {p : ℕ | b ∈ v p}.Finite) {A : SFForm}
    (h : IntFormula.ValidInKripke v A) : (SFModel.ofBoolValuation v hfin).Valid A := by
  rw [SFModel.valid_iff_root_forces, SFModel.ofBoolValuation_root]
  exact ofBoolValuation_forces_false_of_intForces v hfin A (h false)

/-- Intuitionistic validity on the 2-world chain `Bool` implies 2-node strict finitistic validity
`SFTwoValid`. -/
theorem sfTwoValid_of_kripkeValidOn_bool {A : SFForm} (h : IntFormula.KripkeValidOn Bool A) :
    SFTwoValid A := by
  rw [SFModel.twoNode_valid_iff_ofBoolValuation]
  intro v hfin _
  exact ofBoolValuation_valid_of_intValidInKripke v hfin (h v)

/-- Every theorem of Here-and-There $\mathbf{HT}$ is a theorem of $\mathbf{SF}$
(`htLogic ⊆ sfLogic`). -/
theorem htLogic_subset_sfLogic : (htLogic : Set SFForm) ⊆ sfLogic := fun _ h ↦
  mem_sfLogic_iff_sfTwoValid.mpr
    (sfTwoValid_of_kripkeValidOn_bool (mem_htLogic_iff_kripkeValidOn_bool.mp h))

/-- Peirce's law `peirceFormula` is a theorem of $\mathbf{SF}$. -/
theorem peirceFormula_mem_sfLogic : peirceFormula ∈ sfLogic :=
  SFDeriv.peirce (.var 0) (.var 1)

/-- Strict inclusion $\mathbf{HT} \subsetneq \mathbf{SF}$: `peirceFormula` belongs to `sfLogic`
but not to `htLogic`. -/
theorem htLogic_ssubset_sfLogic : (htLogic : Set SFForm) ⊂ sfLogic :=
  ⟨htLogic_subset_sfLogic,
   fun hsub ↦ peirceFormula_not_mem_htLogic (hsub peirceFormula_mem_sfLogic)⟩

/-- Strict inclusion chain $\mathbf{HT} \subsetneq \mathbf{SF} \subsetneq \mathbf{CPC}$. -/
theorem htLogic_ssubset_sfLogic_ssubset_cpcLogic :
    (htLogic : Set SFForm) ⊂ sfLogic ∧ sfLogic ⊂ (cpcLogic : Set SFForm) :=
  ⟨htLogic_ssubset_sfLogic, sfLogic_ssubset_cpcLogic⟩

/-- Every proper intermediate logic `L < cpcLogic` is strictly contained in `sfLogic`. -/
theorem ssubset_sfLogic_of_lt_cpcLogic {L : IntermediateLogic} (hL : L < cpcLogic) :
    (L : Set SFForm) ⊂ sfLogic := by
  have hLht : (L : Set SFForm) ⊆ (htLogic : Set SFForm) := le_htLogic_of_lt_cpcLogic hL
  exact ⟨hLht.trans htLogic_subset_sfLogic,
    fun hsf ↦ peirceFormula_not_mem_htLogic (hLht (hsf peirceFormula_mem_sfLogic))⟩

/-- Non-closure under Modus Ponens: there exist `A, B : SFForm` with `B.imp A ∈ sfLogic` and
`B ∈ sfLogic`, yet `A ∉ sfLogic`. -/
theorem not_mp_closed_sfLogic :
    ¬ ∀ A B : SFForm, B.imp A ∈ sfLogic → B ∈ sfLogic → A ∈ sfLogic := by
  intro hmp
  obtain ⟨A, B, hBA, hB, hA⟩ := SFModel.exists_not_sfValid_mp
  exact hA (mem_sfLogic_iff_sfValid.mp
    (hmp A B (mem_sfLogic_iff_sfValid.mpr hBA) (mem_sfLogic_iff_sfValid.mpr hB)))

/-- $\mathbf{SF}$ is not an intermediate logic: no `L : IntermediateLogic` has theorem set
equal to `sfLogic`. -/
theorem not_exists_intermediateLogic_eq_sfLogic :
    ¬ ∃ L : IntermediateLogic, (L : Set SFForm) = sfLogic := by
  rintro ⟨L, hL⟩
  apply not_mp_closed_sfLogic
  intro A B hBA hB
  rw [← hL, SetLike.mem_coe] at hBA hB ⊢
  exact L.mp_mem hBA hB

/-- Consistency of `sfLogic`: falsum `.bot` is not a theorem of $\mathbf{SF}$. -/
theorem bot_notMem_sfLogic : (.bot : SFForm) ∉ sfLogic := fun h ↦
  SFModel.not_valid_bot SFModel.twoNodeVarZero (mem_sfLogic_iff_sfValid.mp h SFModel.twoNodeVarZero)

/-- `htAxiom` belongs to `sfLogic` while remaining outside `ipcLogic`. -/
theorem htAxiom_mem_sfLogic : htAxiom ∈ sfLogic :=
  htLogic_subset_sfLogic htAxiom_mem_htLogic

end Papers.arxiv_2301_12070
