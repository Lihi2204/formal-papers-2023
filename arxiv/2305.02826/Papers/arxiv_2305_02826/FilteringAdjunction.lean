module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Virgo, "Unifilar Machines and the
   Adjoint Structure of Bayesian Filtering", arXiv:2305.02826 (v2),
   https://arxiv.org/abs/2305.02826, DOI: https://doi.org/10.4204/EPTCS.397.18. Original paper
   copyright (c) 2023 Nathaniel Virgo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.MarkovCategory.Representable
public import Papers.arxiv_2305_02826.Machines

/-!
# The Bayesian Filtering Functor, Adjunction, and Jacobs' Filtering Equation

Formalization of the Bayesian filtering functors, forgetful-filtering adjunctions, POMDP belief
MDPs, interpretation maps, Jacobs' filtering equations, and expected-behaviour monad algebras on
terminal unifilar machines in Section 2 (lines 1115–1886) and Section 3 (lines 2365–2372) of
Nathaniel Virgo, *Unifilar Machines and the Adjoint Structure of Bayesian Filtering*
(`arXiv:2305.02826v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_02826.bayesianFilterStep`, `bayesianFilterComb`, `beliefMDP`:
  the Bayesian filtering transition morphism, functor `CombMachine C I O ⥤ UnifilarComb C I O`,
  update-map `gasSource` factorization and g.a.s. uniqueness, and belief-MDP construction.
* `Papers.arxiv_2305_02826.forgetUnifilarCombAdj`:
  the adjunction `forgetUnifilarComb ⊣ bayesianFilterComb` with unit `dirac` and counit `samp`.
* `Papers.arxiv_2305_02826.jacobs_filtering_eq`, `exists_hom_bayesianFilterComb_detLift_iff`,
  `unifilarCombOfInterpretation`: interpretation maps and Jacobs' filtering equation for comb
  machines, proved unconditionally via `CombMachine.Hom.gasSource_readout_eq`.
* `Papers.arxiv_2305_02826.bayesianFilterStepMealy`, `bayesianFilterMealy`,
  `forgetUnifilarMealyAdj`, `jacobs_filtering_mealy_eq`: Mealy machine filtering functor,
  adjunction, commutation with forgetful functors from comb machines, and Mealy Jacobs equation.
* `Papers.arxiv_2305_02826.terminalExpectedBehaviourAlgebraComb`,
  `terminalExpectedBehaviourAlgebraMealy`: canonical and unique Eilenberg–Moore algebra structures
  for the expected-behaviour monad on terminal unifilar machines.

## Source correspondence

* `act2023.tex` (`arXiv:2305.02826v2`, Sections 2 and 3):
  - Definition 2.5 (`\label{b-definition}`, Eq. `(10)` `\label{action-of-b-on-objects}`):
    `bayesianFilterStep`, `bayesianFilterStep_comp_samp`, `isDeterministicGiven_bayesianFilterStep`.
  - Proposition 2.6 (`\label{b-is-a-functor}`, Eq. `(11)` `\label{epistemic-readout}`, proof
    diagrams Eqs. `(12)`–`(13)`): `samp_readout_eq_distMap_samp`, `marginalFst_bayesianFilterStep`,
    `marginalFst_bayesianFilterStep_distMap`, `bayesianFilterComb`.
  - Eq. `(14)` and belief MDP (lines 1367–1483):
    `bayesianFilterComb_step_eq_gasSource`,
    `isGASEq_deterministic_of_isUpdateMap_bayesianFilterComb`,
    `isGASEq_of_isUpdateMap_bayesianFilterComb`, `beliefMDP`.
  - Theorem 2.7 (`\label{adjunction-result}`, proof diagrams Eqs. `(15)`–`(16)`):
    `forgetUnifilarCombAdj`, `forgetUnifilarCombAdj_unit_app_hom`,
    `forgetUnifilarCombAdj_counit_app_hom`.
  - Eqs. `(17)`–`(19)` (Eq. `(17)` and Eq. `(19)` `\label{jacobs-equation-for-filtering}`,
    lines 1669–1824): `exists_hom_bayesianFilterComb_detLift_iff`, `jacobs_filtering_eq`,
    `isGASEq_deterministic_of_hom_bayesianFilterComb`, `unifilarCombOfInterpretation`,
    `exists_hom_bayesianFilterComb_unifilarCombOfInterpretation_iff`.
  - Mealy version & Eq. `(20)` (`\label{jacobs-equation-for-filtering-mealy-version}`,
    lines 1831–1886): `bayesianFilterStepMealy`, `bayesianFilterMealy`, `forgetUnifilarMealyAdj`,
    `bayesianFilterComb_comp_unifilarCombToMealy`, `exists_hom_bayesianFilterMealy_detLift_iff`,
    `jacobs_filtering_mealy_eq`, `unifilarMealyOfInterpretation`.
  - Expected-behaviour monad algebra on terminal transducers (Section 3, lines 2365–2372):
    `terminalExpectedBehaviourAlgebraComb`, `terminalExpectedBehaviourAlgebraComb_unique`,
    `isTerminal_terminalExpectedBehaviourAlgebraComb`, `terminalExpectedBehaviourAlgebraMealy`,
    `terminalExpectedBehaviourAlgebraMealy_unique`.

## Formalization notes

* Section 2, line 1749: marginalising Eq. `(17)` yields
  `(ε[I] ⊗ₘ M.readout) ≫ (λ_ O).hom = (ε[I] ⊗ₘ (ψ ≫ K.readout)) ≫ (λ_ O).hom` unconditionally
  (and `M.readout = ψ ≫ K.readout` when `[IsSplitEpi ε[I]]`, cf. Appendix A.2 in
  `Papers/arxiv_2305_02826/README.md` under `## Formalization Notes`). Using
  `CombMachine.Hom.gasSource_readout_eq`, this suffices to derive
  `gasSource M.readout I = gasSource (ψ ≫ K.readout) I` and Eq. `(19)` unconditionally for every
  input object `I`.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2305_02826

open CategoryTheory CategoryTheory.MarkovCategory MonoidalCategory CopyDiscardCategory ComonObj
open PaperLib.CategoryTheory.MarkovCategory
  BraidedCategory

section Helpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

private lemma comonObj_tensor_comul_eq (X Y : C) :
    @ComonObj.comul C _ _ (X ⊗ Y) (Comon.instComonObjTensorObj X Y) =
      @ComonObj.comul C _ _ (X ⊗ Y) (CopyDiscardCategory.comonObj (X ⊗ Y)) := by
  rw [Comon.tensorObj_comul, copy_tensor]

private lemma nested_comul_eq (O I S : C) :
    @ComonObj.comul C _ _ (O ⊗ (I ⊗ S))
        (@Comon.instComonObjTensorObj C _ _ _ O (I ⊗ S) (CopyDiscardCategory.comonObj O)
          (CopyDiscardCategory.comonObj (I ⊗ S))) =
      @ComonObj.comul C _ _ (O ⊗ (I ⊗ S))
        (@Comon.instComonObjTensorObj C _ _ _ O (I ⊗ S) (CopyDiscardCategory.comonObj O)
          (Comon.instComonObjTensorObj I S)) := by
  rw [Comon.tensorObj_comul, Comon.tensorObj_comul, comonObj_tensor_comul_eq]

private lemma deterministic_of_eq_copy {A B : C} (k : B ⟶ A) (h : k ≫ Δ[A] = Δ[B] ≫ (k ⊗ₘ k)) :
    Deterministic k := ⟨by simp, h⟩

private lemma isDeterministicGiven_id_tensor_comp {I A X Y : C} {f : I ⊗ A ⟶ X ⊗ Y}
    (hf : IsDeterministicGiven f) {B : C} (g : B ⟶ A) [Deterministic g] :
    IsDeterministicGiven ((𝟙 I ⊗ₘ g) ≫ f) := by
  let _ := deterministic_of_eq_copy (B := I ⊗ B) (A := I ⊗ A) (𝟙 I ⊗ₘ g) (by
    rw [copy_tensor I A, copy_tensor I B, ← Category.assoc,
      show (𝟙 I ⊗ₘ g) ≫ (Δ[I] ⊗ₘ Δ[A]) = (Δ[I] ⊗ₘ Δ[B]) ≫ ((𝟙 I ⊗ₘ 𝟙 I) ⊗ₘ (g ⊗ₘ g)) by
        rw [tensorHom_comp_tensorHom, Deterministic.copy_natural (𝟙 I),
          Deterministic.copy_natural g, ← tensorHom_comp_tensorHom],
      Category.assoc, tensorμ_natural, Category.assoc])
  exact hf.deterministic_comp (𝟙 I ⊗ₘ g)

private lemma condDist_samp_comm [StronglyRepresentableMarkovCategory C] {I O S T : C}
    {α : I ⊗ S ⟶ O ⊗ S} {β : I ⊗ T ⟶ O ⊗ T} {f : S ⟶ T}
    (hcomm : α ≫ (𝟙 O ⊗ₘ f) = (𝟙 I ⊗ₘ f) ≫ β) :
    condDist ((𝟙 I ⊗ₘ samp S) ≫ α) ≫ (𝟙 O ⊗ₘ distMap f) =
      (𝟙 I ⊗ₘ distMap f) ≫ condDist ((𝟙 I ⊗ₘ samp T) ≫ β) := by
  refine eq_of_isDeterministicGiven_comp_samp
    ((isDeterministicGiven_condDist _).comp_id_tensor (distMap f))
    (isDeterministicGiven_id_tensor_comp (isDeterministicGiven_condDist _) (distMap f)) ?_
  calc
    (condDist ((𝟙 I ⊗ₘ samp S) ≫ α) ≫ (𝟙 O ⊗ₘ distMap f)) ≫ (𝟙 O ⊗ₘ samp T)
        = (condDist ((𝟙 I ⊗ₘ samp S) ≫ α) ≫ (𝟙 O ⊗ₘ samp S)) ≫ (𝟙 O ⊗ₘ f) := by
          rw [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, distMap_samp,
            Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
    _ = (𝟙 I ⊗ₘ (distMap f ≫ samp T)) ≫ β := by
          rw [condDist_comp_samp, Category.assoc, hcomm, ← Category.assoc,
            tensorHom_comp_tensorHom, Category.id_comp, distMap_samp]
    _ = ((𝟙 I ⊗ₘ distMap f) ≫ condDist ((𝟙 I ⊗ₘ samp T) ≫ β)) ≫ (𝟙 O ⊗ₘ samp T) := by
          rw [Category.assoc, condDist_comp_samp, ← Category.assoc,
            tensorHom_comp_tensorHom, Category.id_comp]

private lemma step_comm_detLift_iff_aux [StronglyRepresentableMarkovCategory C] {I O S T : C}
    {α : I ⊗ S ⟶ O ⊗ S} (hα : IsDeterministicGiven α) (β : I ⊗ T ⟶ O ⊗ T) (ψ : S ⟶ T) :
    α ≫ (𝟙 O ⊗ₘ detLift ψ) = (𝟙 I ⊗ₘ detLift ψ) ≫ condDist ((𝟙 I ⊗ₘ samp T) ≫ β) ↔
      α ≫ (𝟙 O ⊗ₘ ψ) = (𝟙 I ⊗ₘ ψ) ≫ β := by
  constructor
  · intro h
    calc
      α ≫ (𝟙 O ⊗ₘ ψ) = (α ≫ (𝟙 O ⊗ₘ detLift ψ)) ≫ (𝟙 O ⊗ₘ samp T) := by
        rw [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, detLift_samp]
      _ = (𝟙 I ⊗ₘ ψ) ≫ β := by
        rw [h, Category.assoc, condDist_comp_samp, ← Category.assoc, tensorHom_comp_tensorHom,
          Category.id_comp, detLift_samp]
  · intro h
    refine eq_of_isDeterministicGiven_comp_samp (hα.comp_id_tensor (detLift ψ))
      (isDeterministicGiven_id_tensor_comp (isDeterministicGiven_condDist _) (detLift ψ)) ?_
    calc
      (α ≫ (𝟙 O ⊗ₘ detLift ψ)) ≫ (𝟙 O ⊗ₘ samp T) = (𝟙 I ⊗ₘ ψ) ≫ β := by
        rw [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, detLift_samp, h]
      _ = ((𝟙 I ⊗ₘ detLift ψ) ≫ condDist ((𝟙 I ⊗ₘ samp T) ≫ β)) ≫ (𝟙 O ⊗ₘ samp T) := by
        rw [Category.assoc, condDist_comp_samp, ← Category.assoc, tensorHom_comp_tensorHom,
          Category.id_comp, detLift_samp]

end Helpers

/-! ### 1. Bayesian filtering functor on comb machines and belief MDPs -/

section CombFiltering

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
  [StronglyRepresentableMarkovCategory C]

/-- The Bayesian-filtered transition-output morphism `I ⊗ distObj M.state ⟶ O ⊗ distObj M.state`
of a comb machine `M`, defined as `condDist ((𝟙 I ⊗ₘ samp M.state) ≫ M.step)`. -/
def bayesianFilterStep {I O : C} (M : CombMachine C I O) :
    I ⊗ distObj M.state ⟶ O ⊗ distObj M.state :=
  condDist ((𝟙 I ⊗ₘ samp M.state) ≫ M.step)

/-- Definitional formula for `bayesianFilterStep`. -/
theorem bayesianFilterStep_def {I O : C} (M : CombMachine C I O) :
    bayesianFilterStep M = condDist ((𝟙 I ⊗ₘ samp M.state) ≫ M.step) := rfl

/-- Sampling the posterior state distribution of `bayesianFilterStep M` recovers sampling the
prior state distribution followed by `M.step`. -/
@[reassoc]
theorem bayesianFilterStep_comp_samp {I O : C} (M : CombMachine C I O) :
    bayesianFilterStep M ≫ (𝟙 O ⊗ₘ samp M.state) = (𝟙 I ⊗ₘ samp M.state) ≫ M.step :=
  condDist_comp_samp _

@[reassoc (attr := simp)]
theorem bayesianFilterStep_comp_whiskerLeft_samp {I O : C} (M : CombMachine C I O) :
    bayesianFilterStep M ≫ (O ◁ samp M.state) = (I ◁ samp M.state) ≫ M.step := by
  rw [← id_tensorHom, ← id_tensorHom, bayesianFilterStep_comp_samp]

/-- `bayesianFilterStep M` is deterministic given the output `O`. -/
theorem isDeterministicGiven_bayesianFilterStep {I O : C} (M : CombMachine C I O) :
    IsDeterministicGiven (bayesianFilterStep M) :=
  isDeterministicGiven_condDist _

/-- Sampling the state distribution and applying `M.readout` equals pushing forward along
`M.readout` and sampling `O`. -/
theorem samp_readout_eq_distMap_samp {I O : C} (M : CombMachine C I O) :
    samp M.state ≫ M.readout = distMap M.readout ≫ samp O :=
  (distMap_samp M.readout).symm

/-- The `O`-marginal of `bayesianFilterStep M` factors through `samp M.state ≫ M.readout`
independently of `I`. -/
theorem marginalFst_bayesianFilterStep {I O : C} (M : CombMachine C I O) :
    marginalFst (bayesianFilterStep M) =
      (ε[I] ⊗ₘ (samp M.state ≫ M.readout)) ≫ (λ_ O).hom := by
  rw [bayesianFilterStep_def, marginalFst_condDist, marginalFst_comp, M.marginalFst_step,
    ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]

/-- The `O`-marginal of `bayesianFilterStep M` written via `distMap M.readout ≫ samp O`. -/
theorem marginalFst_bayesianFilterStep_distMap {I O : C} (M : CombMachine C I O) :
    marginalFst (bayesianFilterStep M) =
      (ε[I] ⊗ₘ (distMap M.readout ≫ samp O)) ≫ (λ_ O).hom := by
  rw [marginalFst_bayesianFilterStep, samp_readout_eq_distMap_samp]

/-- Pushforward `distMap f.hom` commutes with `bayesianFilterStep` for any `f : M ⟶ N`. -/
theorem bayesianFilterStep_comm {I O : C} {M N : CombMachine C I O} (f : M ⟶ N) :
    bayesianFilterStep M ≫ (𝟙 O ⊗ₘ distMap f.hom) =
      (𝟙 I ⊗ₘ distMap f.hom) ≫ bayesianFilterStep N :=
  condDist_samp_comm f.comm

/-- The Bayesian filtering functor `B : CombMachine C I O ⥤ UnifilarComb C I O` sending `(H, κ)`
to `(distObj H, bayesianFilterStep (H, κ))` and `f` to `distMap f.hom`. -/
@[simps, implicit_reducible]
def bayesianFilterComb {I O : C} : CombMachine C I O ⥤ UnifilarComb C I O where
  obj M :=
    { toComb := ⟨distObj M.state, bayesianFilterStep M, samp M.state ≫ M.readout,
        marginalFst_bayesianFilterStep M⟩
      isDeterministicGiven := isDeterministicGiven_bayesianFilterStep M }
  map f := { hom := distMap f.hom, comm := bayesianFilterStep_comm f }
  map_id M := by ext; exact distMap_id M.state
  map_comp f g := by ext; exact distMap_comp f.hom g.hom

/-- The readout map of `bayesianFilterComb.obj K` equals `distMap K.readout ≫ samp O`. -/
theorem bayesianFilterComb_obj_readout_eq_distMap_samp {I O : C} (K : CombMachine C I O) :
    (bayesianFilterComb.obj K).readout = distMap K.readout ≫ samp O :=
  samp_readout_eq_distMap_samp K

/-- Every Bayesian-filtered comb machine `bayesianFilterComb.obj K` admits an update map. -/
theorem exists_isUpdateMap_bayesianFilterComb {I O : C} (K : CombMachine C I O) :
    ∃ u : O ⊗ (I ⊗ distObj K.state) ⟶ distObj K.state,
      (bayesianFilterComb.obj K).toComb.IsUpdateMap u :=
  CombMachine.exists_isUpdateMap (bayesianFilterComb.obj K).toComb

/-- Factorization of `(bayesianFilterComb.obj K).step` through `distMap K.readout ≫ samp O` and
any Bayesian-filtering update map `u`. -/
theorem bayesianFilterComb_step_eq_gasSource {I O : C} (K : CombMachine C I O)
    {u : O ⊗ (I ⊗ distObj K.state) ⟶ distObj K.state}
    (hu : (bayesianFilterComb.obj K).toComb.IsUpdateMap u) :
    (bayesianFilterComb.obj K).step =
      (β_ I (distObj K.state)).hom ≫ gasSource (distMap K.readout ≫ samp O) I ≫ (𝟙 O ⊗ₘ u) := by
  change (bayesianFilterComb.obj K).toComb.step = _
  rw [hu.step_eq_gasSource]; dsimp [bayesianFilterComb]; rw [samp_readout_eq_distMap_samp]

/-- Any update map `u` of `(bayesianFilterComb.obj K).toComb` is
`(distMap K.readout ≫ samp O)`-generalised-almost-surely deterministic. -/
theorem isGASEq_deterministic_of_isUpdateMap_bayesianFilterComb {I O : C} (K : CombMachine C I O)
    {u : O ⊗ (I ⊗ distObj K.state) ⟶ distObj K.state}
    (hu : (bayesianFilterComb.obj K).toComb.IsUpdateMap u) :
    IsGASEq (distMap K.readout ≫ samp O) (u ≫ Δ[distObj K.state])
      (Δ[O ⊗ (I ⊗ distObj K.state)] ≫ (u ⊗ₘ u)) := by
  have hd := (bayesianFilterComb.obj K).isConditionalDeterministic_of_isUpdateMap hu
  rw [isConditionalDeterministic_iff_isGASEq₂,
    show marginalFst (bayesianFilterComb.obj K).step =
      (ε[I] ⊗ₘ (distMap K.readout ≫ samp O)) ≫ (λ_ O).hom from
      marginalFst_bayesianFilterStep_distMap K,
    isGASEq₂_discard_tensor_iff_isGASEq] at hd
  change IsGASEq (distMap K.readout ≫ samp O) (u ≫ Δ[distObj K.state])
    (@ComonObj.comul C _ _ (O ⊗ (I ⊗ distObj K.state))
      (@Comon.instComonObjTensorObj C _ _ _ O (I ⊗ distObj K.state)
        (CopyDiscardCategory.comonObj O) (CopyDiscardCategory.comonObj (I ⊗ distObj K.state))) ≫
      (u ⊗ₘ u)) at hd
  rwa [nested_comul_eq O I (distObj K.state)] at hd

/-- Any two update maps of `(bayesianFilterComb.obj K).toComb` are
`(distMap K.readout ≫ samp O)`-generalised-almost-surely equal. -/
theorem isGASEq_of_isUpdateMap_bayesianFilterComb {I O : C} (K : CombMachine C I O)
    {u₁ u₂ : O ⊗ (I ⊗ distObj K.state) ⟶ distObj K.state}
    (h₁ : (bayesianFilterComb.obj K).toComb.IsUpdateMap u₁)
    (h₂ : (bayesianFilterComb.obj K).toComb.IsUpdateMap u₂) :
    IsGASEq (distMap K.readout ≫ samp O) u₁ u₂ :=
  bayesianFilterComb_obj_readout_eq_distMap_samp K ▸ h₁.isGASEq h₂

/-- The belief-MDP `CombMachine C I (𝟙_ C)` associated to a comb machine `K : CombMachine C I O`,
obtained from `bayesianFilterStep K` by discarding the observation `O`. -/
@[simps]
def beliefMDP {I O : C} (K : CombMachine C I O) : CombMachine C I (𝟙_ C) where
  state := distObj K.state
  step := marginalSnd (bayesianFilterStep K) ≫ (λ_ (distObj K.state)).inv
  readout := ε[distObj K.state]
  marginalFst_step := (eq_discard _ _).trans (eq_discard _ _).symm

/-- `(beliefMDP K).step` equals discarding the `O` output of `bayesianFilterStep K`. -/
theorem beliefMDP_step_eq_discard_fst {I O : C} (K : CombMachine C I O) :
    (beliefMDP K).step = bayesianFilterStep K ≫ (ε[O] ⊗ₘ 𝟙 (distObj K.state)) := by
  simp [beliefMDP, marginalSnd_def]

end CombFiltering

/-! ### 2. The adjunction `forgetUnifilarComb ⊣ bayesianFilterComb` -/

section CombAdjunction
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
  [StronglyRepresentableMarkovCategory C]

/-- A morphism `ψ : M.state ⟶ K.state` commutes with the step morphisms of `M : UnifilarComb C I O`
and `K : CombMachine C I O` iff `detLift ψ` commutes with `M` and `bayesianFilterComb.obj K`. -/
theorem step_comm_detLift_iff {I O : C} (M : UnifilarComb C I O) (K : CombMachine C I O)
    (ψ : M.state ⟶ K.state) :
    M.step ≫ (𝟙 O ⊗ₘ detLift ψ) = (𝟙 I ⊗ₘ detLift ψ) ≫ bayesianFilterStep K ↔
      M.step ≫ (𝟙 O ⊗ₘ ψ) = (𝟙 I ⊗ₘ ψ) ≫ K.step :=
  step_comm_detLift_iff_aux M.isDeterministicGiven K.step ψ

/-- The Bayesian filtering adjunction `forgetUnifilarComb ⊣ bayesianFilterComb` (`F ⊣ B`) between
unifilar comb machines and comb machines in a strongly representable Markov category. -/
def forgetUnifilarCombAdj {I O : C} :
    forgetUnifilarComb (C := C) (I := I) (O := O) ⊣ bayesianFilterComb :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M K ↦
        { toFun := fun f ↦
            { hom := detLift (f.hom : M.state ⟶ K.state)
              comm := (step_comm_detLift_iff M K (f.hom : M.state ⟶ K.state)).mpr f.comm
              det := RepresentableMarkovCategory.det_detLift (f.hom : M.state ⟶ K.state) }
          invFun := fun g ↦
            { hom := g.hom ≫ samp K.state
              comm := by
                have hcomm : M.step ≫ (𝟙 O ⊗ₘ g.hom) = (𝟙 I ⊗ₘ g.hom) ≫ bayesianFilterStep K :=
                  g.comm
                let _ : Deterministic (g.hom : M.state ⟶ distObj K.state) := g.det
                rw [detLift_unique (g.hom : M.state ⟶ distObj K.state) rfl] at hcomm
                exact (step_comm_detLift_iff M K (g.hom ≫ samp K.state)).mp hcomm }
          left_inv := fun f ↦ by ext; exact detLift_samp (f.hom : M.state ⟶ K.state)
          right_inv := fun g ↦ by
            ext; let _ : Deterministic (g.hom : M.state ⟶ distObj K.state) := g.det
            exact (detLift_unique (g.hom : M.state ⟶ distObj K.state) rfl).symm }
      homEquiv_naturality_left_symm := fun k g ↦ by ext; exact Category.assoc k.hom g.hom (samp _)
      homEquiv_naturality_right := fun f h ↦ by
        ext; exact (detLift_comp_distMap (f.hom : _ ⟶ _) h.hom).symm }

/-- The unit of `forgetUnifilarCombAdj` at `M` has underlying state morphism `dirac M.state`. -/
@[simp]
theorem forgetUnifilarCombAdj_unit_app_hom {I O : C} (M : UnifilarComb C I O) :
    (forgetUnifilarCombAdj.unit.app M).hom = dirac M.state := by
  simp only [forgetUnifilarCombAdj, Adjunction.mkOfHomEquiv_unit_app]
  rw [dirac_def]
  rfl

/-- The counit of `forgetUnifilarCombAdj` at `K` has underlying state morphism `samp K.state`. -/
@[simp]
theorem forgetUnifilarCombAdj_counit_app_hom {I O : C} (K : CombMachine C I O) :
    (forgetUnifilarCombAdj.counit.app K).hom = samp K.state := by
  simp only [forgetUnifilarCombAdj, Adjunction.mkOfHomEquiv_counit_app]
  exact Category.id_comp (samp K.state)

/-- The unit of `forgetUnifilarCombAdj` at `M` has the same underlying state morphism as the
unit of `detInclAdjunction C` at `⟨M.state⟩`. -/
theorem forgetUnifilarCombAdj_unit_app_hom_eq_detInclAdjunction {I O : C}
    (M : UnifilarComb C I O) :
    (forgetUnifilarCombAdj.unit.app M).hom =
      (detInclusion C).map ((detInclAdjunction C).unit.app ⟨M.state⟩) := by
  rw [forgetUnifilarCombAdj_unit_app_hom]
  exact (distMonad_η_app_map ⟨M.state⟩).symm

/-- The counit of `forgetUnifilarCombAdj` at `K` has the same underlying state morphism as the
counit of `detInclAdjunction C` at `K.state`. -/
theorem forgetUnifilarCombAdj_counit_app_hom_eq_detInclAdjunction {I O : C}
    (K : CombMachine C I O) :
    (forgetUnifilarCombAdj.counit.app K).hom = (detInclAdjunction C).counit.app K.state := by
  rw [forgetUnifilarCombAdj_counit_app_hom, detInclAdjunction_counit_app]
  change samp K.state = 𝟙 (distObj K.state) ≫ samp K.state
  exact (Category.id_comp (samp K.state)).symm

@[simp]
theorem forgetUnifilarCombAdj_homEquiv_apply_hom {I O : C} {M : UnifilarComb C I O}
    {K : CombMachine C I O} (f : forgetUnifilarComb.obj M ⟶ K) :
    ((forgetUnifilarCombAdj.homEquiv M K) f).hom = detLift (f.hom : M.state ⟶ K.state) := by
  rw [Adjunction.homEquiv_unit, UnifilarComb.comp_hom, forgetUnifilarCombAdj_unit_app_hom,
    bayesianFilterComb_map_hom]
  exact dirac_distMap (f.hom : M.state ⟶ K.state)

@[simp]
theorem forgetUnifilarCombAdj_homEquiv_symm_apply_hom {I O : C} {M : UnifilarComb C I O}
    {K : CombMachine C I O} (g : M ⟶ bayesianFilterComb.obj K) :
    ((forgetUnifilarCombAdj.homEquiv M K).symm g).hom = g.hom ≫ samp K.state := by
  rw [Adjunction.homEquiv_counit, CombMachine.comp_hom, forgetUnifilarComb_map_hom,
    forgetUnifilarCombAdj_counit_app_hom]; rfl

end CombAdjunction

/-! ### 3. Interpretation maps and Jacobs' filtering equation for comb machines -/

section CombJacobsGeneral
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- If `ψ` underlies `forgetUnifilarComb.obj M ⟶ K`, then for every update map `u` of `M.toComb`
and every input object `I`, Jacobs' filtering equation holds unconditionally together with
`(ψ ≫ K.readout)`-g.a.s. determinism of `u`. -/
theorem jacobs_filtering_eq_and_isGASEq_of_hom {I O : C} {M : UnifilarComb C I O}
    {K : CombMachine C I O} {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : M.toComb.IsUpdateMap u)
    {ψ : M.state ⟶ K.state} (f : forgetUnifilarComb.obj M ⟶ K) (hf : f.hom = ψ) :
    (𝟙 I ⊗ₘ ψ) ≫ K.step =
        (β_ I M.state).hom ≫ gasSource (ψ ≫ K.readout) I ≫ (𝟙 O ⊗ₘ (u ≫ ψ)) ∧
      IsGASEq (ψ ≫ K.readout) (u ≫ Δ[M.state]) (Δ[O ⊗ (I ⊗ M.state)] ≫ (u ⊗ₘ u)) := by
  have hf' : (f.hom : M.state ⟶ K.state) = ψ := hf
  have hgas : gasSource M.toComb.readout I = gasSource (ψ ≫ K.readout) I :=
    hf' ▸ f.gasSource_readout_eq
  have hcomm : M.toComb.step ≫ (𝟙 O ⊗ₘ ψ) = (𝟙 I ⊗ₘ ψ) ≫ K.step := hf' ▸ f.comm
  refine ⟨by rw [← hcomm, hu.step_eq_gasSource, hgas, Category.assoc, Category.assoc,
    tensorHom_comp_tensorHom, Category.id_comp], ?_⟩
  have hd := M.isConditionalDeterministic_of_isUpdateMap hu
  rw [isConditionalDeterministic_iff_isGASEq₂, M.toComb.marginalFst_step,
    isGASEq₂_discard_tensor_iff_isGASEq] at hd
  change IsGASEq M.toComb.readout (u ≫ Δ[M.state])
    (@ComonObj.comul C _ _ (O ⊗ (I ⊗ M.state))
      (@Comon.instComonObjTensorObj C _ _ _ O (I ⊗ M.state)
        (CopyDiscardCategory.comonObj O) (CopyDiscardCategory.comonObj (I ⊗ M.state))) ≫
      (u ⊗ₘ u)) at hd
  rw [nested_comul_eq O I M.state, isGASEq_iff, hgas] at hd
  exact (isGASEq_iff _ _ _).mpr hd

/-- Construct a `UnifilarComb C I O` from a physical state space `S`, an interpretation map
`ψ : S ⟶ K.state`, and a `(ψ ≫ K.readout)`-g.a.s. deterministic update map `u : O ⊗ (I ⊗ S) ⟶ S`. -/
@[simps, implicit_reducible]
def unifilarCombOfInterpretation {I O : C} (K : CombMachine C I O) {S : C}
    (ψ : S ⟶ K.state) (u : O ⊗ (I ⊗ S) ⟶ S)
    (hu_det : IsGASEq (ψ ≫ K.readout) (u ≫ Δ[S]) (Δ[O ⊗ (I ⊗ S)] ≫ (u ⊗ₘ u))) :
    UnifilarComb C I O where
  toComb :=
    { state := S
      step := (β_ I S).hom ≫ gasSource (ψ ≫ K.readout) I ≫ (𝟙 O ⊗ₘ u)
      readout := ψ ≫ K.readout
      marginalFst_step := by
        rw [← Category.assoc, ← condSource_discard_tensor_eq_braiding_gasSource,
          marginalFst_comp_tensorHom, Category.comp_id, marginalFst_condSource] }
  isDeterministicGiven := by
    have hc : IsConditional ((β_ I S).hom ≫ gasSource (ψ ≫ K.readout) I ≫ (𝟙 O ⊗ₘ u)) u := by
      apply isConditional_of_condSource_comp (p := (ε[I] ⊗ₘ (ψ ≫ K.readout)) ≫ (λ_ O).hom)
      rw [condSource_discard_tensor_eq_braiding_gasSource, Category.assoc]
    refine ⟨u, hc, ?_⟩
    rw [isConditionalDeterministic_iff_isGASEq₂,
      show marginalFst ((β_ I S).hom ≫ gasSource (ψ ≫ K.readout) I ≫ (𝟙 O ⊗ₘ u)) =
        (ε[I] ⊗ₘ (ψ ≫ K.readout)) ≫ (λ_ O).hom by
        rw [← Category.assoc, ← condSource_discard_tensor_eq_braiding_gasSource,
          marginalFst_comp_tensorHom, Category.comp_id, marginalFst_condSource],
      isGASEq₂_discard_tensor_iff_isGASEq]
    change IsGASEq (ψ ≫ K.readout) (u ≫ Δ[S])
      (@ComonObj.comul C _ _ (O ⊗ (I ⊗ S))
        (@Comon.instComonObjTensorObj C _ _ _ O (I ⊗ S)
          (CopyDiscardCategory.comonObj O) (CopyDiscardCategory.comonObj (I ⊗ S))) ≫ (u ⊗ₘ u))
    rwa [nested_comul_eq O I S]

/-- `u` is an update map of `(unifilarCombOfInterpretation K ψ u hu_det).toComb`. -/
theorem isUpdateMap_unifilarCombOfInterpretation {I O : C} (K : CombMachine C I O) {S : C}
    (ψ : S ⟶ K.state) (u : O ⊗ (I ⊗ S) ⟶ S)
    (hu_det : IsGASEq (ψ ≫ K.readout) (u ≫ Δ[S]) (Δ[O ⊗ (I ⊗ S)] ≫ (u ⊗ₘ u))) :
    (unifilarCombOfInterpretation K ψ u hu_det).toComb.IsUpdateMap u := by
  rw [CombMachine.isUpdateMap_iff]; dsimp [unifilarCombOfInterpretation]
  rw [condSource_discard_tensor_eq_braiding_gasSource, Category.assoc, id_tensorHom]

end CombJacobsGeneral

section CombJacobsRepresentable
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
  [StronglyRepresentableMarkovCategory C]

/-- Unconditional equivalence between `detLift ψ` underlying a morphism
`M ⟶ bayesianFilterComb.obj K` and `ψ` underlying `forgetUnifilarComb.obj M ⟶ K`. -/
theorem exists_hom_bayesianFilterComb_detLift_iff_forget {I O : C} (M : UnifilarComb C I O)
    (K : CombMachine C I O) (ψ : M.state ⟶ K.state) :
    (∃ g : M ⟶ bayesianFilterComb.obj K, g.hom = detLift ψ) ↔
      (∃ f : forgetUnifilarComb.obj M ⟶ K, f.hom = ψ) :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨(forgetUnifilarCombAdj.homEquiv M K).symm g,
      by rw [forgetUnifilarCombAdj_homEquiv_symm_apply_hom, hg, detLift_samp]⟩,
   fun ⟨f, hf⟩ ↦ ⟨(forgetUnifilarCombAdj.homEquiv M K) f, by
      rw [forgetUnifilarCombAdj_homEquiv_apply_hom]
      exact congr_arg detLift (hf : (f.hom : M.state ⟶ K.state) = ψ)⟩⟩

/-- Jacobs' filtering equation derived unconditionally from `g : M ⟶ bayesianFilterComb.obj K`
with `g.hom = detLift ψ`. -/
theorem jacobs_filtering_eq {I O : C} {M : UnifilarComb C I O} {K : CombMachine C I O}
    {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : M.toComb.IsUpdateMap u) {ψ : M.state ⟶ K.state}
    (g : M ⟶ bayesianFilterComb.obj K) (hg : g.hom = detLift ψ) :
    (𝟙 I ⊗ₘ ψ) ≫ K.step =
      (β_ I M.state).hom ≫ gasSource (ψ ≫ K.readout) I ≫ (𝟙 O ⊗ₘ (u ≫ ψ)) := by
  obtain ⟨f, hf⟩ := (exists_hom_bayesianFilterComb_detLift_iff_forget M K ψ).mp ⟨g, hg⟩
  exact (jacobs_filtering_eq_and_isGASEq_of_hom hu f hf).1

/-- Generalised `(ψ ≫ K.readout)`-almost-sure determinism of any update map `u` of `M.toComb` when
`g : M ⟶ bayesianFilterComb.obj K` has `g.hom = detLift ψ`. -/
theorem isGASEq_deterministic_of_hom_bayesianFilterComb {I O : C} {M : UnifilarComb C I O}
    {K : CombMachine C I O} {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : M.toComb.IsUpdateMap u)
    {ψ : M.state ⟶ K.state} (g : M ⟶ bayesianFilterComb.obj K) (hg : g.hom = detLift ψ) :
    IsGASEq (ψ ≫ K.readout) (u ≫ Δ[M.state]) (Δ[O ⊗ (I ⊗ M.state)] ≫ (u ⊗ₘ u)) := by
  obtain ⟨f, hf⟩ := (exists_hom_bayesianFilterComb_detLift_iff_forget M K ψ).mp ⟨g, hg⟩
  exact (jacobs_filtering_eq_and_isGASEq_of_hom hu f hf).2

/-- Unconditional characterization for an arbitrary `M : UnifilarComb C I O` with update map `u`:
`detLift ψ` underlies `M ⟶ bayesianFilterComb.obj K` iff `M` satisfies readout-marginal
compatibility and Jacobs' filtering equation. -/
theorem exists_hom_bayesianFilterComb_detLift_iff {I O : C} (M : UnifilarComb C I O)
    (K : CombMachine C I O) {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : M.toComb.IsUpdateMap u)
    (ψ : M.state ⟶ K.state) :
    (∃ g : M ⟶ bayesianFilterComb.obj K, g.hom = detLift ψ) ↔
      (ε[I] ⊗ₘ M.readout) ≫ (λ_ O).hom = (ε[I] ⊗ₘ (ψ ≫ K.readout)) ≫ (λ_ O).hom ∧
        (𝟙 I ⊗ₘ ψ) ≫ K.step =
          (β_ I M.state).hom ≫ gasSource (ψ ≫ K.readout) I ≫ (𝟙 O ⊗ₘ (u ≫ ψ)) := by
  rw [exists_hom_bayesianFilterComb_detLift_iff_forget]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨hf ▸ f.discard_tensor_readout,
    (jacobs_filtering_eq_and_isGASEq_of_hom hu f hf).1⟩, fun ⟨hread, hjac⟩ ↦ ?_⟩
  have hgas : gasSource M.toComb.readout I = gasSource (ψ ≫ K.readout) I :=
    (cancel_epi (β_ I M.state).hom).mp (by
      rw [← condSource_discard_tensor_eq_braiding_gasSource,
        ← condSource_discard_tensor_eq_braiding_gasSource, hread])
  refine ⟨{ hom := ψ, comm := ?_ }, rfl⟩
  change M.toComb.step ≫ (𝟙 O ⊗ₘ ψ) = (𝟙 I ⊗ₘ ψ) ≫ K.step
  rw [hjac, hu.step_eq_gasSource, hgas, Category.assoc, Category.assoc,
    tensorHom_comp_tensorHom, Category.id_comp]

/-- When `M.readout = ψ ≫ K.readout`, `detLift ψ` underlies `M ⟶ bayesianFilterComb.obj K`
unconditionally iff Jacobs' filtering equation holds. -/
theorem exists_hom_bayesianFilterComb_detLift_iff_of_readout_eq {I O : C} (M : UnifilarComb C I O)
    (K : CombMachine C I O) {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : M.toComb.IsUpdateMap u)
    (ψ : M.state ⟶ K.state) (hr : M.readout = ψ ≫ K.readout) :
    (∃ g : M ⟶ bayesianFilterComb.obj K, g.hom = detLift ψ) ↔
      (𝟙 I ⊗ₘ ψ) ≫ K.step =
        (β_ I M.state).hom ≫ gasSource (ψ ≫ K.readout) I ≫ (𝟙 O ⊗ₘ (u ≫ ψ)) := by
  rw [exists_hom_bayesianFilterComb_detLift_iff M K hu ψ, hr]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- For `unifilarCombOfInterpretation K ψ u hu_det`, `detLift ψ` underlies a morphism into
`bayesianFilterComb.obj K` if and only if Jacobs' filtering equation holds. -/
theorem exists_hom_bayesianFilterComb_unifilarCombOfInterpretation_iff {I O : C}
    (K : CombMachine C I O) {S : C} (ψ : S ⟶ K.state) (u : O ⊗ (I ⊗ S) ⟶ S)
    (hu_det : IsGASEq (ψ ≫ K.readout) (u ≫ Δ[S]) (Δ[O ⊗ (I ⊗ S)] ≫ (u ⊗ₘ u))) :
    (∃ g : unifilarCombOfInterpretation K ψ u hu_det ⟶ bayesianFilterComb.obj K,
      g.hom = detLift ψ) ↔
      (𝟙 I ⊗ₘ ψ) ≫ K.step =
        (β_ I S).hom ≫ gasSource (ψ ≫ K.readout) I ≫ (𝟙 O ⊗ₘ (u ≫ ψ)) :=
  exists_hom_bayesianFilterComb_detLift_iff_of_readout_eq
    (unifilarCombOfInterpretation K ψ u hu_det) K
    (isUpdateMap_unifilarCombOfInterpretation K ψ u hu_det) ψ rfl

end CombJacobsRepresentable

/-! ### 4. Mealy machine filtering functor, adjunction, and Jacobs equation -/

section MealyInterpretation
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- Construct a `UnifilarMealy C I O` from an interpretation map `ψ : S ⟶ K.state` and a physical
update map `u : O ⊗ (I ⊗ S) ⟶ S` that is `((𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step)`-g.a.s.
deterministic. -/
@[simps, implicit_reducible]
def unifilarMealyOfInterpretation {I O : C} (K : MealyMachine C I O) {S : C}
    (ψ : S ⟶ K.state) (u : O ⊗ (I ⊗ S) ⟶ S)
    (hu_det : IsGASEq₂ ((𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step) (u ≫ Δ[S])
      (Δ[O ⊗ (I ⊗ S)] ≫ (u ⊗ₘ u))) :
    UnifilarMealy C I O where
  toMealy := { state := S, step := condSource ((𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step) ≫ (𝟙 O ⊗ₘ u) }
  isDeterministicGiven := by
    refine ⟨u, isConditional_of_condSource_comp rfl, ?_⟩
    rw [isConditionalDeterministic_iff_isGASEq₂, marginalFst_comp_tensorHom, Category.comp_id,
      marginalFst_condSource]
    change IsGASEq₂ ((𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step) (u ≫ Δ[S])
      (@ComonObj.comul C _ _ (O ⊗ (I ⊗ S))
        (@Comon.instComonObjTensorObj C _ _ _ O (I ⊗ S)
          (CopyDiscardCategory.comonObj O) (CopyDiscardCategory.comonObj (I ⊗ S))) ≫ (u ⊗ₘ u))
    rwa [nested_comul_eq O I S]

end MealyInterpretation

section MealyFiltering
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
  [StronglyRepresentableMarkovCategory C]

/-- The Bayesian-filtered transition-output morphism `I ⊗ distObj M.state ⟶ O ⊗ distObj M.state`
of a Mealy machine `M`. -/
def bayesianFilterStepMealy {I O : C} (M : MealyMachine C I O) :
    I ⊗ distObj M.state ⟶ O ⊗ distObj M.state :=
  condDist ((𝟙 I ⊗ₘ samp M.state) ≫ M.step)

theorem bayesianFilterStepMealy_def {I O : C} (M : MealyMachine C I O) :
    bayesianFilterStepMealy M = condDist ((𝟙 I ⊗ₘ samp M.state) ≫ M.step) := rfl

@[reassoc]
theorem bayesianFilterStepMealy_comp_samp {I O : C} (M : MealyMachine C I O) :
    bayesianFilterStepMealy M ≫ (𝟙 O ⊗ₘ samp M.state) = (𝟙 I ⊗ₘ samp M.state) ≫ M.step :=
  condDist_comp_samp _

@[reassoc (attr := simp)]
theorem bayesianFilterStepMealy_comp_whiskerLeft_samp {I O : C} (M : MealyMachine C I O) :
    bayesianFilterStepMealy M ≫ (O ◁ samp M.state) = (I ◁ samp M.state) ≫ M.step := by
  rw [← id_tensorHom, ← id_tensorHom, bayesianFilterStepMealy_comp_samp]

theorem isDeterministicGiven_bayesianFilterStepMealy {I O : C} (M : MealyMachine C I O) :
    IsDeterministicGiven (bayesianFilterStepMealy M) :=
  isDeterministicGiven_condDist _

@[simp]
theorem marginalFst_bayesianFilterStepMealy {I O : C} (M : MealyMachine C I O) :
    marginalFst (bayesianFilterStepMealy M) = (𝟙 I ⊗ₘ samp M.state) ≫ marginalFst M.step := by
  rw [bayesianFilterStepMealy_def, marginalFst_condDist, marginalFst_comp]

theorem bayesianFilterStepMealy_comm {I O : C} {M N : MealyMachine C I O} (f : M ⟶ N) :
    bayesianFilterStepMealy M ≫ (𝟙 O ⊗ₘ distMap f.hom) =
      (𝟙 I ⊗ₘ distMap f.hom) ≫ bayesianFilterStepMealy N :=
  condDist_samp_comm f.comm

/-- The Bayesian filtering functor `B : MealyMachine C I O ⥤ UnifilarMealy C I O`. -/
@[simps, implicit_reducible]
def bayesianFilterMealy {I O : C} : MealyMachine C I O ⥤ UnifilarMealy C I O where
  obj M :=
    ⟨⟨distObj M.state, bayesianFilterStepMealy M⟩, isDeterministicGiven_bayesianFilterStepMealy M⟩
  map f := { hom := distMap f.hom, comm := bayesianFilterStepMealy_comm f }
  map_id M := by ext; exact distMap_id M.state
  map_comp f g := by ext; exact distMap_comp f.hom g.hom

/-- `bayesianFilterComb` commutes strictly with the forgetful functors to Mealy machines:
`bayesianFilterComb ⋙ unifilarCombToMealy = combToMealy ⋙ bayesianFilterMealy`. -/
theorem bayesianFilterComb_comp_unifilarCombToMealy {I O : C} :
    (bayesianFilterComb (C := C) (I := I) (O := O)) ⋙ unifilarCombToMealy =
      combToMealy ⋙ bayesianFilterMealy := rfl

theorem step_comm_detLift_mealy_iff {I O : C} (M : UnifilarMealy C I O) (K : MealyMachine C I O)
    (ψ : M.state ⟶ K.state) :
    M.step ≫ (𝟙 O ⊗ₘ detLift ψ) = (𝟙 I ⊗ₘ detLift ψ) ≫ bayesianFilterStepMealy K ↔
      M.step ≫ (𝟙 O ⊗ₘ ψ) = (𝟙 I ⊗ₘ ψ) ≫ K.step :=
  step_comm_detLift_iff_aux M.isDeterministicGiven K.step ψ

/-- The Bayesian filtering adjunction `forgetUnifilarMealy ⊣ bayesianFilterMealy` on stochastic
Mealy machines. -/
def forgetUnifilarMealyAdj {I O : C} :
    forgetUnifilarMealy (C := C) (I := I) (O := O) ⊣ bayesianFilterMealy :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M K ↦
        { toFun := fun f ↦
            { hom := detLift (f.hom : M.state ⟶ K.state)
              comm := (step_comm_detLift_mealy_iff M K (f.hom : M.state ⟶ K.state)).mpr f.comm
              det := RepresentableMarkovCategory.det_detLift (f.hom : M.state ⟶ K.state) }
          invFun := fun g ↦
            { hom := g.hom ≫ samp K.state
              comm := by
                have hcomm : M.step ≫ (𝟙 O ⊗ₘ g.hom) = (𝟙 I ⊗ₘ g.hom) ≫ bayesianFilterStepMealy K :=
                  g.comm
                let _ : Deterministic (g.hom : M.state ⟶ distObj K.state) := g.det
                rw [detLift_unique (g.hom : M.state ⟶ distObj K.state) rfl] at hcomm
                exact (step_comm_detLift_mealy_iff M K (g.hom ≫ samp K.state)).mp hcomm }
          left_inv := fun f ↦ by ext; exact detLift_samp (f.hom : M.state ⟶ K.state)
          right_inv := fun g ↦ by
            ext; let _ : Deterministic (g.hom : M.state ⟶ distObj K.state) := g.det
            exact (detLift_unique (g.hom : M.state ⟶ distObj K.state) rfl).symm }
      homEquiv_naturality_left_symm := fun k g ↦ by ext; exact Category.assoc k.hom g.hom (samp _)
      homEquiv_naturality_right := fun f h ↦ by
        ext; exact (detLift_comp_distMap (f.hom : _ ⟶ _) h.hom).symm }

/-- The unit of `forgetUnifilarMealyAdj` at `M` has underlying state morphism `dirac M.state`. -/
@[simp]
theorem forgetUnifilarMealyAdj_unit_app_hom {I O : C} (M : UnifilarMealy C I O) :
    (forgetUnifilarMealyAdj.unit.app M).hom = dirac M.state := by
  simp only [forgetUnifilarMealyAdj, Adjunction.mkOfHomEquiv_unit_app]
  rw [dirac_def]
  rfl

/-- The counit of `forgetUnifilarMealyAdj` at `K` has underlying state morphism `samp K.state`. -/
@[simp]
theorem forgetUnifilarMealyAdj_counit_app_hom {I O : C} (K : MealyMachine C I O) :
    (forgetUnifilarMealyAdj.counit.app K).hom = samp K.state := by
  simp only [forgetUnifilarMealyAdj, Adjunction.mkOfHomEquiv_counit_app]
  exact Category.id_comp (samp K.state)

/-- `unifilarCombToMealy` preserves the adjunction units. -/
theorem unifilarCombToMealy_map_unit_app {I O : C} (M : UnifilarComb C I O) :
    unifilarCombToMealy.map (forgetUnifilarCombAdj.unit.app M) =
      forgetUnifilarMealyAdj.unit.app (unifilarCombToMealy.obj M) := by
  ext; rw [unifilarCombToMealy_map_hom, forgetUnifilarCombAdj_unit_app_hom,
    forgetUnifilarMealyAdj_unit_app_hom]; rfl

/-- `combToMealy` preserves the adjunction counits. -/
theorem combToMealy_map_counit_app {I O : C} (K : CombMachine C I O) :
    combToMealy.map (forgetUnifilarCombAdj.counit.app K) =
      forgetUnifilarMealyAdj.counit.app (combToMealy.obj K) := by
  ext; rw [combToMealy_map_hom, forgetUnifilarCombAdj_counit_app_hom,
    forgetUnifilarMealyAdj_counit_app_hom]; rfl

/-- Equivalence for an arbitrary `M : UnifilarMealy C I O` with conditional `u` of `M.step`:
`detLift ψ` underlies `M ⟶ bayesianFilterMealy.obj K` iff `M` satisfies output-marginal
compatibility and the Mealy version of Jacobs' filtering equation. -/
theorem exists_hom_bayesianFilterMealy_detLift_iff {I O : C} (M : UnifilarMealy C I O)
    (K : MealyMachine C I O) {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : IsConditional M.step u)
    (ψ : M.state ⟶ K.state) :
    (∃ g : M ⟶ bayesianFilterMealy.obj K, g.hom = detLift ψ) ↔
      marginalFst M.step = (𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step ∧
        (𝟙 I ⊗ₘ ψ) ≫ K.step =
          condSource ((𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step) ≫ (𝟙 O ⊗ₘ (u ≫ ψ)) := by
  constructor
  · rintro ⟨g, hg⟩
    have gc : M.step ≫ (𝟙 O ⊗ₘ g.hom) = (𝟙 I ⊗ₘ g.hom) ≫ bayesianFilterStepMealy K := g.comm
    have hcomm : M.step ≫ (𝟙 O ⊗ₘ ψ) = (𝟙 I ⊗ₘ ψ) ≫ K.step :=
      (step_comm_detLift_mealy_iff M K ψ).mp (hg ▸ gc)
    have hmarg : marginalFst M.step = (𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step := by
      have hm := congr_arg marginalFst hcomm
      rwa [marginalFst_comp_tensorHom, Category.comp_id, marginalFst_comp] at hm
    exact ⟨hmarg, by rw [← hcomm, ← hu.eq, hmarg, Category.assoc, tensorHom_comp_tensorHom,
      Category.id_comp]⟩
  · rintro ⟨hmarg, hjac⟩
    have hcomm : M.step ≫ (𝟙 O ⊗ₘ ψ) = (𝟙 I ⊗ₘ ψ) ≫ K.step := by
      rw [hjac, ← hu.eq, hmarg, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
    exact ⟨{ hom := detLift ψ, comm := (step_comm_detLift_mealy_iff M K ψ).mpr hcomm }, rfl⟩

/-- The Mealy version of Jacobs' filtering equation derived from any morphism
`g : M ⟶ bayesianFilterMealy.obj K` with `g.hom = detLift ψ`. -/
theorem jacobs_filtering_mealy_eq {I O : C} {M : UnifilarMealy C I O} {K : MealyMachine C I O}
    {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : IsConditional M.step u) {ψ : M.state ⟶ K.state}
    (g : M ⟶ bayesianFilterMealy.obj K) (hg : g.hom = detLift ψ) :
    (𝟙 I ⊗ₘ ψ) ≫ K.step =
      condSource ((𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step) ≫ (𝟙 O ⊗ₘ (u ≫ ψ)) :=
  ((exists_hom_bayesianFilterMealy_detLift_iff M K hu ψ).mp ⟨g, hg⟩).2

/-- Generalised `((𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step)`-almost-sure determinism of any conditional
`u` of `M.step` when `g : M ⟶ bayesianFilterMealy.obj K` has `g.hom = detLift ψ`. -/
theorem isGASEq₂_deterministic_of_hom_bayesianFilterMealy {I O : C} {M : UnifilarMealy C I O}
    {K : MealyMachine C I O} {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : IsConditional M.step u)
    {ψ : M.state ⟶ K.state} (g : M ⟶ bayesianFilterMealy.obj K) (hg : g.hom = detLift ψ) :
    IsGASEq₂ ((𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step) (u ≫ Δ[M.state])
      (Δ[O ⊗ (I ⊗ M.state)] ≫ (u ⊗ₘ u)) := by
  have hmarg : marginalFst M.step = (𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step :=
    ((exists_hom_bayesianFilterMealy_detLift_iff M K hu ψ).mp ⟨g, hg⟩).1
  have hd := (isDeterministicGiven_iff_of_isConditional hu).mp M.isDeterministicGiven
  rw [isConditionalDeterministic_iff_isGASEq₂, hmarg] at hd
  change IsGASEq₂ ((𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step) (u ≫ Δ[M.state])
    (@ComonObj.comul C _ _ (O ⊗ (I ⊗ M.state))
      (@Comon.instComonObjTensorObj C _ _ _ O (I ⊗ M.state)
        (CopyDiscardCategory.comonObj O) (CopyDiscardCategory.comonObj (I ⊗ M.state))) ≫
      (u ⊗ₘ u)) at hd
  rwa [nested_comul_eq O I M.state] at hd

/-- For `unifilarMealyOfInterpretation K ψ u hu_det`, `detLift ψ` underlies a morphism into
`bayesianFilterMealy.obj K` if and only if the Mealy Jacobs filtering equation holds. -/
theorem exists_hom_bayesianFilterMealy_unifilarMealyOfInterpretation_iff {I O : C}
    (K : MealyMachine C I O) {S : C} (ψ : S ⟶ K.state) (u : O ⊗ (I ⊗ S) ⟶ S)
    (hu_det : IsGASEq₂ ((𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step) (u ≫ Δ[S])
      (Δ[O ⊗ (I ⊗ S)] ≫ (u ⊗ₘ u))) :
    (∃ g : unifilarMealyOfInterpretation K ψ u hu_det ⟶ bayesianFilterMealy.obj K,
      g.hom = detLift ψ) ↔
      (𝟙 I ⊗ₘ ψ) ≫ K.step =
        condSource ((𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step) ≫ (𝟙 O ⊗ₘ (u ≫ ψ)) := by
  have hc : IsConditional (unifilarMealyOfInterpretation K ψ u hu_det).step u :=
    isConditional_of_condSource_comp rfl
  rw [exists_hom_bayesianFilterMealy_detLift_iff _ K hc ψ]
  have hm : marginalFst (unifilarMealyOfInterpretation K ψ u hu_det).step =
      (𝟙 I ⊗ₘ ψ) ≫ marginalFst K.step := by
    dsimp [unifilarMealyOfInterpretation]
    rw [marginalFst_comp_tensorHom, Category.comp_id, marginalFst_condSource]
  rw [hm]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

end MealyFiltering

/-! ### 5. Expected-behaviour monad algebras on terminal unifilar machines -/

section TerminalMonadAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
  [StronglyRepresentableMarkovCategory C]

/-- Any terminal object `T` in `UnifilarComb C I O` carries a canonical Eilenberg–Moore algebra
for the expected-behaviour monad `(forgetUnifilarCombAdj (C := C) (I := I) (O := O)).toMonad`,
whose structure map `bayesianFilterComb.obj (forgetUnifilarComb.obj T) ⟶ T` computes the expected
behaviour of a distribution over transducers. -/
@[simps]
noncomputable def terminalExpectedBehaviourAlgebraComb {I O : C} {T : UnifilarComb C I O}
    (hT : Limits.IsTerminal T) :
    Monad.Algebra (forgetUnifilarCombAdj (C := C) (I := I) (O := O)).toMonad where
  A := T
  a := hT.from ((forgetUnifilarCombAdj (C := C) (I := I) (O := O)).toMonad.obj T)
  unit := hT.hom_ext _ _
  assoc := hT.hom_ext _ _

/-- Uniqueness of the `(forgetUnifilarCombAdj (C := C) (I := I) (O := O)).toMonad`-algebra
structure on a terminal object `T : UnifilarComb C I O`. -/
theorem terminalExpectedBehaviourAlgebraComb_unique {I O : C} {T : UnifilarComb C I O}
    (hT : Limits.IsTerminal T)
    (alg : Monad.Algebra (forgetUnifilarCombAdj (C := C) (I := I) (O := O)).toMonad)
    (hA : alg.A = T) :
    alg = terminalExpectedBehaviourAlgebraComb hT := by
  cases alg with | mk A a unit assoc => subst hA; congr; exact hT.hom_ext _ _

/-- `terminalExpectedBehaviourAlgebraComb hT` is terminal in the Eilenberg–Moore category of
`(forgetUnifilarCombAdj (C := C) (I := I) (O := O)).toMonad`. -/
noncomputable def isTerminal_terminalExpectedBehaviourAlgebraComb {I O : C}
    {T : UnifilarComb C I O} (hT : Limits.IsTerminal T) :
    Limits.IsTerminal (terminalExpectedBehaviourAlgebraComb hT) :=
  Limits.IsTerminal.ofUniqueHom (fun X ↦ { f := hT.from X.A, h := hT.hom_ext _ _ })
    (fun _ _ ↦ Monad.Algebra.Hom.ext (hT.hom_ext _ _))

/-- Any terminal object `T` in `UnifilarMealy C I O` carries a canonical Eilenberg–Moore algebra
for `(forgetUnifilarMealyAdj (C := C) (I := I) (O := O)).toMonad`. -/
@[simps]
noncomputable def terminalExpectedBehaviourAlgebraMealy {I O : C} {T : UnifilarMealy C I O}
    (hT : Limits.IsTerminal T) :
    Monad.Algebra (forgetUnifilarMealyAdj (C := C) (I := I) (O := O)).toMonad where
  A := T
  a := hT.from ((forgetUnifilarMealyAdj (C := C) (I := I) (O := O)).toMonad.obj T)
  unit := hT.hom_ext _ _
  assoc := hT.hom_ext _ _

/-- Uniqueness of the `(forgetUnifilarMealyAdj (C := C) (I := I) (O := O)).toMonad`-algebra
structure on a terminal object `T : UnifilarMealy C I O`. -/
theorem terminalExpectedBehaviourAlgebraMealy_unique {I O : C} {T : UnifilarMealy C I O}
    (hT : Limits.IsTerminal T)
    (alg : Monad.Algebra (forgetUnifilarMealyAdj (C := C) (I := I) (O := O)).toMonad)
    (hA : alg.A = T) :
    alg = terminalExpectedBehaviourAlgebraMealy hT := by
  cases alg with | mk A a unit assoc => subst hA; congr; exact hT.hom_ext _ _

/-- `terminalExpectedBehaviourAlgebraMealy hT` is terminal in the Eilenberg–Moore category of
`(forgetUnifilarMealyAdj (C := C) (I := I) (O := O)).toMonad`. -/
noncomputable def isTerminal_terminalExpectedBehaviourAlgebraMealy {I O : C}
    {T : UnifilarMealy C I O} (hT : Limits.IsTerminal T) :
    Limits.IsTerminal (terminalExpectedBehaviourAlgebraMealy hT) :=
  Limits.IsTerminal.ofUniqueHom (fun X ↦ { f := hT.from X.A, h := hT.hom_ext _ _ })
    (fun _ _ ↦ Monad.Algebra.Hom.ext (hT.hom_ext _ _))

end TerminalMonadAlgebra

end Papers.arxiv_2305_02826
