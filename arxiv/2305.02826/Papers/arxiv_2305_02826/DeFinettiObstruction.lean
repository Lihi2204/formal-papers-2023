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

public import PaperLib.CategoryTheory.Monoidal.MarkovCategory.BorelStoch
public import Papers.arxiv_2305_02826.BayesianInference

/-!
# Markov-Category Obstruction and Refutation of Unrestricted Generator Terminality

Formalization of the general Markov-category obstruction to unrestricted generator terminality and
concrete counterexamples in `BorelStoch.{0}`, `Stoch.{0}`, and `MealyMachine` for the claim in
`act2023.tex` (Section 2.1, lines 2195–2212) of Nathaniel Virgo,
*Unifilar Machines and the Adjoint Structure of Bayesian Filtering* (`arXiv:2305.02826v2`),
under standard Lean axioms.

## Main declarations

* `marginalFst_generatorTwoStep_swap_of_hom`, `isEmpty_hom_of_not_swap_of_isExchangeable`,
  `isEmpty_isTerminal_of_isExchangeable_of_exists_nonSwap`: general Markov-category obstruction
  showing that any generator admitting a morphism into an exchangeable generator has swap-invariant
  two-step output marginal.
* `stochOf`, `stochOfKernel`, `stochOfKernel_hom_hom`, `stoch_comp_hom_hom`,
  `stoch_tensorHom_hom_hom`, `stoch_braiding_hom_hom`, `stoch_comul_hom_hom`,
  `stoch_leftUnitor_hom_hom`, `stoch_leftUnitor_inv_hom`, `stoch_marginalFst_hom_hom`,
  `stoch_whiskerLeft_hom_hom`, `stoch_whiskerRight_hom_hom`: kernel-level helper API for `Stoch`.
* `toggleBoolBorel`, `toggleBoolStoch`, `sampStochBool`, `sampGeneratorStochBool`,
  `isExchangeable_sampGeneratorStochBool`: concrete Boolean toggle and sampling generators in
  `BorelStoch.{0}` and `Stoch.{0}`.
* `isEmpty_isTerminal_sampGenerator_borelStoch_bool`, `isEmpty_isTerminal_sampGeneratorStochBool`,
  `isEmpty_isTerminal_combToMealy_sampGenerator_borelStoch_bool`,
  `isEmpty_isTerminal_combToMealy_sampGeneratorStochBool`: refutation of literal unrestricted
  terminality in both generator and terminal-input Mealy categories over `BorelStoch.{0}` and
  `Stoch.{0}`.
-/

public section

universe v u

namespace Papers.arxiv_2305_02826

open CategoryTheory CategoryTheory.MarkovCategory MonoidalCategory CopyDiscardCategory ComonObj
open PaperLib.CategoryTheory.MarkovCategory
  BraidedCategory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### 1. General Markov-category obstruction to unrestricted generator terminality -/

section Obstruction

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

private lemma generatorStep_hom_comm {O : C} {M N : Generator C O} (f : M ⟶ N) :
    generatorStep M ≫ (𝟙 O ⊗ₘ f.hom) = f.hom ≫ generatorStep N := by
  rw [generatorStep_def, generatorStep_def, Category.assoc, f.comm]
  slice_lhs 1 2 => rw [id_tensorHom, ← leftUnitor_inv_naturality]
  rw [Category.assoc]

private lemma generatorTwoStep_hom_comm {O : C} {M N : Generator C O} (f : M ⟶ N) :
    generatorTwoStep M ≫ (𝟙 (O ⊗ O) ⊗ₘ f.hom) = f.hom ≫ generatorTwoStep N := by
  rw [generatorTwoStep_def, generatorTwoStep_def]
  simp only [Category.assoc]
  rw [id_tensorHom (O ⊗ O) f.hom, ← associator_inv_naturality_right, ← id_tensorHom O (O ◁ f.hom),
    ← Category.assoc (𝟙 O ⊗ₘ generatorStep M), tensorHom_comp_tensorHom, Category.id_comp,
    ← id_tensorHom O f.hom, generatorStep_hom_comm f, id_tensorHom O (f.hom ≫ generatorStep N),
    whiskerLeft_comp, ← id_tensorHom O f.hom, ← id_tensorHom O (generatorStep N),
    ← Category.assoc (generatorStep M), reassoc_of% (generatorStep_hom_comm f), Category.assoc,
    Category.assoc]

/-- **General Markov-category obstruction to unrestricted generator terminality**: if a generator
`M : Generator C O` admits a morphism `f : M ⟶ N` into an exchangeable generator `N`, then the
two-step output marginal `marginalFst (generatorTwoStep M) : M.state ⟶ O ⊗ O` is invariant under
swapping the two emitted `O` factors. -/
theorem marginalFst_generatorTwoStep_swap_of_hom {O : C} {M N : Generator C O} (f : M ⟶ N)
    (hN : IsExchangeableGenerator N) :
    marginalFst (generatorTwoStep M) ≫ (β_ O O).hom = marginalFst (generatorTwoStep M) := by
  have hmarg : marginalFst (generatorTwoStep M) = f.hom ≫ marginalFst (generatorTwoStep N) := by
    have h1 := congr_arg marginalFst (generatorTwoStep_hom_comm f)
    rwa [marginalFst_comp_tensorHom, Category.comp_id, marginalFst_comp] at h1
  have hN_marg :
      marginalFst (generatorTwoStep N) ≫ (β_ O O).hom = marginalFst (generatorTwoStep N) := by
    have h2 := congr_arg marginalFst hN
    rwa [marginalFst_comp_whiskerRight] at h2
  rw [hmarg, Category.assoc, hN_marg]

/-- Any generator `M : Generator C O` whose two-step output marginal is not swap-invariant admits
no morphism into any exchangeable generator `N : Generator C O`. -/
theorem isEmpty_hom_of_not_swap_of_isExchangeable {O : C} {M N : Generator C O}
    (hM : marginalFst (generatorTwoStep M) ≫ (β_ O O).hom ≠
      marginalFst (generatorTwoStep M))
    (hN : IsExchangeableGenerator N) : IsEmpty (M ⟶ N) :=
  ⟨fun f ↦ hM (marginalFst_generatorTwoStep_swap_of_hom f hN)⟩

/-- Any exchangeable generator `N : Generator C O` cannot be terminal in `Generator C O` whenever
there exists a generator `M : Generator C O` whose two-step output marginal fails
swap-invariance. -/
theorem isEmpty_isTerminal_of_isExchangeable_of_exists_nonSwap {O : C} {N : Generator C O}
    (hN : IsExchangeableGenerator N)
    (hM : ∃ M : Generator C O,
      marginalFst (generatorTwoStep M) ≫ (β_ O O).hom ≠ marginalFst (generatorTwoStep M)) :
    IsEmpty (Limits.IsTerminal N) :=
  ⟨fun hT ↦
    let ⟨M, hM⟩ := hM
    (isEmpty_hom_of_not_swap_of_isExchangeable hM hN).false (hT.from M)⟩

end Obstruction

/-! ### 2. `Stoch` kernel helpers and counterexamples in `BorelStoch`, `Stoch`,
  and `MealyMachine` -/

section Counterexamples

/-- Bundle a measurable space `X` as an object of `Stoch.{u}`. -/
abbrev stochOf (X : Type u) [MeasurableSpace X] : Stoch.{u} := ⟨SFinKer.of X⟩

/-- Bundle a Markov kernel `κ : Kernel X.obj Y.obj` as a morphism `X ⟶ Y` in `Stoch.{u}`. -/
@[expose] def stochOfKernel {X Y : Stoch.{u}} (κ : Kernel X.obj Y.obj) [IsMarkovKernel κ] :
    X ⟶ Y :=
  ⟨⟨κ, inferInstance⟩, inferInstance⟩

/-- Underlying Markov kernel of `stochOfKernel κ`. -/
@[simp]
theorem stochOfKernel_hom_hom {X Y : Stoch.{u}} (κ : Kernel X.obj Y.obj) [IsMarkovKernel κ] :
    (stochOfKernel (X := X) (Y := Y) κ).hom.hom = κ := rfl

/-- Underlying Markov kernel of a composite morphism in `Stoch.{u}`. -/
theorem stoch_comp_hom_hom {X Y Z : Stoch.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom.hom = g.hom.hom ∘ₖ f.hom.hom := rfl

/-- Underlying Markov kernel of a tensor product of morphisms in `Stoch.{u}`. -/
theorem stoch_tensorHom_hom_hom {X₁ Y₁ X₂ Y₂ : Stoch.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).hom.hom = f.hom.hom ∥ₖ g.hom.hom := by
  change (Kernel.id ∥ₖ g.hom.hom) ∘ₖ (f.hom.hom ∥ₖ Kernel.id) = f.hom.hom ∥ₖ g.hom.hom
  exact Kernel.id_parallelComp_comp_parallelComp_id

/-- Underlying Markov kernel of the braiding isomorphism in `Stoch.{u}`. -/
theorem stoch_braiding_hom_hom (X Y : Stoch.{u}) :
    (β_ X Y).hom.hom.hom = Kernel.swap X.obj Y.obj := rfl

/-- Underlying Markov kernel of the comultiplication in `Stoch.{u}`. -/
theorem stoch_comul_hom_hom (X : Stoch.{u}) :
    (Δ[X]).hom.hom = Kernel.copy X.obj := rfl

/-- Underlying Markov kernel of the left unitor `(λ_ X).hom` in `Stoch.{u}`. -/
theorem stoch_leftUnitor_hom_hom (X : Stoch.{u}) :
    (λ_ X).hom.hom.hom = Kernel.deterministic Prod.snd measurable_snd := by
  change Kernel.id.map Prod.snd = _
  rw [Kernel.id_map measurable_snd]
  exact Kernel.deterministic_congr rfl

/-- Underlying Markov kernel of the inverse left unitor `(λ_ X).inv` in `Stoch.{u}`. -/
theorem stoch_leftUnitor_inv_hom (X : Stoch.{u}) :
    (λ_ X).inv.hom.hom = Kernel.deterministic (fun x : X.obj ↦ (PUnit.unit, x))
      (measurable_const.prodMk measurable_id) := by
  ext x s hs
  have hpre : MeasurableSet ((fun x : X.obj.carrier ↦ (PUnit.unit, x)) ⁻¹' s) :=
    (measurable_const.prodMk measurable_id) hs
  change (Kernel.id.map (fun x : X.obj.carrier ↦ (PUnit.unit, x))) x s = _
  rw [Kernel.map_apply' _ (by fun_prop) _ hs, Kernel.id_apply, Measure.dirac_apply' x hpre,
    Kernel.deterministic_apply' _ _ hs]
  rfl

/-- Underlying Markov kernel of `marginalFst f` in `Stoch.{u}`. -/
theorem stoch_marginalFst_hom_hom {A X Y : Stoch.{u}} (f : A ⟶ X ⊗ Y) :
    (marginalFst f).hom.hom = Kernel.fst f.hom.hom := by
  rw [marginalFst_def, stoch_comp_hom_hom, stoch_comp_hom_hom, stoch_tensorHom_hom_hom,
    Kernel.fst_eq]
  have h1 : (𝟙 X : X ⟶ X).hom.hom = Kernel.id := rfl
  have h2 : (ε[Y]).hom.hom = Kernel.discard Y.obj := rfl
  have h3 : (ρ_ X).hom.hom.hom = Kernel.deterministic Prod.fst measurable_fst := by
    change Kernel.id.map Prod.fst = _
    rw [Kernel.id_map measurable_fst]
    exact Kernel.deterministic_congr rfl
  rw [h1, h2, h3, Kernel.deterministic_comp_eq_map, ← Kernel.fst_eq]
  ext a s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.map_apply' _ measurable_fst _ hs]
  simp_rw [Kernel.fst_apply' _ _ hs]
  let κ : Kernel (X.obj.carrier × Y.obj.carrier) (X.obj.carrier × PUnit.{u + 1}) :=
    Kernel.id ∥ₖ Kernel.discard Y.obj.carrier
  have h4 : ∀ p : X.obj.carrier × Y.obj.carrier,
      κ p {q | q.1 ∈ s} =
        (Prod.fst ⁻¹' s).indicator (1 : X.obj.carrier × Y.obj.carrier → ℝ≥0∞) p := fun p ↦ by
    trans κ p (s ×ˢ Set.univ)
    · congr 1; ext; simp
    rw [Kernel.parallelComp_apply_prod, Kernel.id_apply, Kernel.discard_apply,
      Measure.dirac_apply' _ hs, measure_univ, mul_one]
    by_cases hp : p.1 ∈ s <;> simp [hp]
  change ∫⁻ b, κ b {q | q.1 ∈ s} ∂f.hom.hom a = f.hom.hom a (Prod.fst ⁻¹' s)
  simp_rw [h4]
  exact lintegral_indicator_one (measurable_fst hs)

/-- Underlying Markov kernel of left whiskering `X ◁ f` in `Stoch.{u}`. -/
theorem stoch_whiskerLeft_hom_hom (X : Stoch.{u}) {Y₁ Y₂ : Stoch.{u}} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).hom.hom = Kernel.id ∥ₖ f.hom.hom := by
  rw [← id_tensorHom, stoch_tensorHom_hom_hom]; rfl

/-- Underlying Markov kernel of right whiskering `f ▷ Y` in `Stoch.{u}`. -/
theorem stoch_whiskerRight_hom_hom {X₁ X₂ : Stoch.{u}} (f : X₁ ⟶ X₂) (Y : Stoch.{u}) :
    (f ▷ Y).hom.hom = f.hom.hom ∥ₖ Kernel.id := by
  rw [← tensorHom_id, stoch_tensorHom_hom_hom]; rfl

private lemma marginalFst_generatorTwoStep {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] {O : C} (M : Generator C O) :
    marginalFst (generatorTwoStep M) =
      generatorStep M ≫ (𝟙 O ⊗ₘ marginalFst (generatorStep M)) := by
  rw [generatorTwoStep_def, marginalFst_def, Category.assoc, Category.assoc]
  have hassoc : (α_ O O M.state).inv ≫ (𝟙 (O ⊗ O) ⊗ₘ ε[M.state]) ≫ (ρ_ (O ⊗ O)).hom =
      𝟙 O ⊗ₘ ((𝟙 O ⊗ₘ ε[M.state]) ≫ (ρ_ O).hom) := by
    rw [id_tensorHom, id_tensorHom, whiskerLeft_comp, ← Category.assoc]
    slice_lhs 1 2 => rw [← associator_inv_naturality_right]
    slice_lhs 2 3 =>
      rw [show (α_ O O (𝟙_ C)).inv ≫ (ρ_ (O ⊗ O)).hom = O ◁ (ρ_ O).hom by monoidal_coherence]
    rw [id_tensorHom]
  rw [← Category.assoc, hassoc, Category.assoc (generatorStep M), tensorHom_comp_tensorHom,
    Category.id_comp, ← marginalFst_def]

/-- Deterministic bit-toggling generator on `Bool` in `BorelStoch.{0}`: from state `b`, it emits
`b` and transitions to `!b`. -/
noncomputable abbrev toggleBoolBorel : Generator BorelStoch.{0} (BorelStoch.of Bool) where
  state := BorelStoch.of Bool
  step := BorelStoch.ofMeasurable (fun p : PUnit.{1} × Bool ↦ (p.2, !p.2))
    (measurable_snd.prodMk ((measurable_of_countable Bool.not).comp measurable_snd))
  readout := 𝟙 (BorelStoch.of Bool)
  marginalFst_step := by
    rw [discard_unit, id_tensorHom_id, Category.id_comp]
    ext1
    rw [BorelStoch.marginalFst_hom, BorelStoch.ofMeasurable_hom, BorelStoch.leftUnitor_hom_hom,
      Kernel.fst_eq, Kernel.deterministic_map _ measurable_fst]
    exact Kernel.deterministic_congr rfl

/-- Deterministic bit-toggling generator on `Bool` in `Stoch.{0}`: from state `b`, it emits `b`
and transitions to `!b`. -/
noncomputable abbrev toggleBoolStoch : Generator Stoch.{0} boolStoch where
  state := boolStoch
  step := stochOfKernel (X := 𝟙_ Stoch.{0} ⊗ boolStoch) (Y := boolStoch ⊗ boolStoch)
    (Kernel.deterministic (fun p : PUnit.{1} × Bool ↦ (p.2, !p.2))
      (measurable_snd.prodMk ((measurable_of_countable Bool.not).comp measurable_snd)))
  readout := 𝟙 boolStoch
  marginalFst_step := by
    rw [discard_unit, id_tensorHom_id, Category.id_comp]
    ext : 2
    rw [stoch_marginalFst_hom_hom, stochOfKernel_hom_hom, stoch_leftUnitor_hom_hom,
      Kernel.fst_eq, Kernel.deterministic_map _ measurable_fst]
    exact Kernel.deterministic_congr rfl

/-- The canonical Boolean sampling morphism `ProbabilityMeasure Bool ⟶ boolStoch` in `Stoch.{0}`. -/
noncomputable abbrev sampStochBool : stochOf (ProbabilityMeasure Bool) ⟶ boolStoch :=
  stochOfKernel (X := stochOf (ProbabilityMeasure Bool)) (Y := boolStoch)
    (TauCeti.Probability.samplingKernel Bool)

/-- The nonparametric Boolean sampling generator `(samp_Bool)^\circ` in `Stoch.{0}`. -/
noncomputable abbrev sampGeneratorStochBool : Generator Stoch.{0} boolStoch :=
  statModelComb sampStochBool

/-- `sampGeneratorStochBool` is an exchangeable generator in `Stoch.{0}`. -/
theorem isExchangeable_sampGeneratorStochBool :
    IsExchangeableGenerator sampGeneratorStochBool :=
  isExchangeable_statModelComb sampStochBool

private lemma marginalFst_generatorTwoStep_toggleBoolBorel_hom :
    (marginalFst (generatorTwoStep toggleBoolBorel)).hom =
      Kernel.deterministic (fun b : Bool ↦ (b, !b))
        (measurable_id.prodMk (measurable_of_countable Bool.not)) := by
  have hmeas : Measurable (fun b : Bool ↦ (b, !b)) :=
    measurable_id.prodMk (measurable_of_countable Bool.not)
  have hstep : (generatorStep toggleBoolBorel).hom =
      Kernel.deterministic (fun b : Bool ↦ (b, !b)) hmeas := by
    rw [generatorStep_def, BorelStoch.comp_hom, BorelStoch.ofMeasurable_hom,
      BorelStoch.leftUnitor_inv_hom, Kernel.deterministic_comp_deterministic]
    exact Kernel.deterministic_congr rfl
  have hmarg : (marginalFst (generatorStep toggleBoolBorel)).hom = Kernel.id := by
    rw [BorelStoch.marginalFst_hom, hstep, Kernel.fst_eq,
      Kernel.deterministic_map hmeas measurable_fst, Kernel.id]
    exact Kernel.deterministic_congr rfl
  rw [marginalFst_generatorTwoStep, BorelStoch.comp_hom, BorelStoch.tensorHom_hom,
    BorelStoch.id_hom, hmarg, Kernel.id_parallelComp_id, Kernel.id_comp, hstep]

private lemma marginalFst_generatorTwoStep_toggleBoolStoch_hom :
    (marginalFst (generatorTwoStep toggleBoolStoch)).hom.hom =
      Kernel.deterministic (fun b : Bool ↦ (b, !b))
        (measurable_id.prodMk (measurable_of_countable Bool.not)) := by
  have hmeas : Measurable (fun b : Bool ↦ (b, !b)) :=
    measurable_id.prodMk (measurable_of_countable Bool.not)
  have hstep : (generatorStep toggleBoolStoch).hom.hom =
      Kernel.deterministic (fun b : Bool ↦ (b, !b)) hmeas := by
    rw [generatorStep_def, stoch_comp_hom_hom, stochOfKernel_hom_hom,
      stoch_leftUnitor_inv_hom, Kernel.deterministic_comp_deterministic]
    exact Kernel.deterministic_congr rfl
  have hmarg : (marginalFst (generatorStep toggleBoolStoch)).hom.hom = Kernel.id := by
    rw [stoch_marginalFst_hom_hom, hstep, Kernel.fst_eq,
      Kernel.deterministic_map hmeas measurable_fst, Kernel.id]
    exact Kernel.deterministic_congr rfl
  rw [marginalFst_generatorTwoStep, stoch_comp_hom_hom, stoch_tensorHom_hom_hom]
  have hid : (𝟙 boolStoch : boolStoch ⟶ boolStoch).hom.hom = Kernel.id := rfl
  rw [hid, hmarg, Kernel.id_parallelComp_id, Kernel.id_comp, hstep]

/-- `toggleBoolBorel` fails swap-invariance of its two-step output marginal. -/
theorem not_marginalFst_generatorTwoStep_swap_toggleBoolBorel :
    marginalFst (generatorTwoStep toggleBoolBorel) ≫
        (β_ (BorelStoch.of Bool) (BorelStoch.of Bool)).hom ≠
      marginalFst (generatorTwoStep toggleBoolBorel) := by
  intro heq
  have hev := congr_arg (fun m : BorelStoch.of Bool ⟶ BorelStoch.of Bool ⊗ BorelStoch.of Bool ↦
    m.hom false {(false, true)}) heq
  rw [BorelStoch.comp_hom, BorelStoch.braiding_hom_hom,
    marginalFst_generatorTwoStep_toggleBoolBorel_hom] at hev
  change (Kernel.swap Bool Bool ∘ₖ Kernel.deterministic (fun b : Bool ↦ (b, !b)) _)
      false {(false, true)} =
    Kernel.deterministic (fun b : Bool ↦ (b, !b)) _ false {(false, true)} at hev
  rw [Kernel.swap, Kernel.deterministic_comp_deterministic,
    Kernel.deterministic_apply' _ _ (measurableSet_singleton _),
    Kernel.deterministic_apply' _ _ (measurableSet_singleton _)] at hev
  simp at hev

/-- `toggleBoolStoch` fails swap-invariance of its two-step output marginal. -/
theorem not_marginalFst_generatorTwoStep_swap_toggleBoolStoch :
    marginalFst (generatorTwoStep toggleBoolStoch) ≫ (β_ boolStoch boolStoch).hom ≠
      marginalFst (generatorTwoStep toggleBoolStoch) := by
  intro heq
  have hev := congr_arg (fun m : boolStoch ⟶ boolStoch ⊗ boolStoch ↦
    m.hom.hom false {(false, true)}) heq
  rw [stoch_comp_hom_hom, stoch_braiding_hom_hom,
    marginalFst_generatorTwoStep_toggleBoolStoch_hom] at hev
  change (Kernel.swap Bool Bool ∘ₖ Kernel.deterministic (fun b : Bool ↦ (b, !b)) _)
      false {(false, true)} =
    Kernel.deterministic (fun b : Bool ↦ (b, !b)) _ false {(false, true)} at hev
  rw [Kernel.swap, Kernel.deterministic_comp_deterministic,
    Kernel.deterministic_apply' _ _ (measurableSet_singleton _),
    Kernel.deterministic_apply' _ _ (measurableSet_singleton _)] at hev
  simp at hev

/-- `toggleBoolBorel` admits no morphism into any exchangeable generator in `BorelStoch.{0}`. -/
theorem isEmpty_hom_toggleBoolBorel_of_isExchangeable
    {N : Generator BorelStoch.{0} (BorelStoch.of Bool)} (hN : IsExchangeableGenerator N) :
    IsEmpty (toggleBoolBorel ⟶ N) :=
  isEmpty_hom_of_not_swap_of_isExchangeable not_marginalFst_generatorTwoStep_swap_toggleBoolBorel hN

/-- `toggleBoolStoch` admits no morphism into any exchangeable generator in `Stoch.{0}`. -/
theorem isEmpty_hom_toggleBoolStoch_of_isExchangeable
    {N : Generator Stoch.{0} boolStoch} (hN : IsExchangeableGenerator N) :
    IsEmpty (toggleBoolStoch ⟶ N) :=
  isEmpty_hom_of_not_swap_of_isExchangeable not_marginalFst_generatorTwoStep_swap_toggleBoolStoch hN

/-- Counterexample (`BorelStoch`, Section 2.1 line 2195): the nonparametric Boolean sampling
generator `sampGenerator (BorelStoch.of Bool)` is **not** terminal in the unrestricted category
`Generator BorelStoch.{0} (BorelStoch.of Bool)`. -/
theorem isEmpty_isTerminal_sampGenerator_borelStoch_bool :
    IsEmpty (Limits.IsTerminal (sampGenerator (BorelStoch.of Bool))) :=
  isEmpty_isTerminal_of_isExchangeable_of_exists_nonSwap
    (isExchangeable_sampGenerator (BorelStoch.of Bool))
    ⟨toggleBoolBorel, not_marginalFst_generatorTwoStep_swap_toggleBoolBorel⟩

/-- Counterexample (`Stoch`, Section 2.1 line 2195): the nonparametric Boolean sampling generator
`sampGeneratorStochBool` is **not** terminal in the unrestricted category
`Generator Stoch.{0} boolStoch`. -/
theorem isEmpty_isTerminal_sampGeneratorStochBool :
    IsEmpty (Limits.IsTerminal sampGeneratorStochBool) :=
  isEmpty_isTerminal_of_isExchangeable_of_exists_nonSwap
    isExchangeable_sampGeneratorStochBool
    ⟨toggleBoolStoch, not_marginalFst_generatorTwoStep_swap_toggleBoolStoch⟩

private def isTerminalOfCombToMealy {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] {O : C} {N : Generator C O}
    (hT : Limits.IsTerminal (combToMealy.obj N)) : Limits.IsTerminal N :=
  Limits.IsTerminal.ofUniqueHom
    (fun M ↦
      combUnitInputEquivMealy.unitIso.hom.app M ≫
        combUnitInputEquivMealy.inverse.map (hT.from (combToMealy.obj M)) ≫
        combUnitInputEquivMealy.unitIso.inv.app N)
    (fun M f ↦ by
      rw [← hT.hom_ext (combToMealy.map f) (hT.from (combToMealy.obj M))]
      change f = combUnitInputEquivMealy.unitIso.hom.app M ≫
        (combUnitInputEquivMealy.functor ⋙ combUnitInputEquivMealy.inverse).map f ≫
        combUnitInputEquivMealy.unitIso.inv.app N
      rw [← combUnitInputEquivMealy.unitIso.hom.naturality_assoc f,
        Iso.hom_inv_id_app, Category.comp_id]; rfl)

/-- Counterexample (`BorelStoch`, Mealy category): `combToMealy.obj (sampGenerator
(BorelStoch.of Bool))` is **not** terminal in the unrestricted Mealy category
`MealyMachine BorelStoch.{0} (𝟙_ BorelStoch.{0}) (BorelStoch.of Bool)`. -/
theorem isEmpty_isTerminal_combToMealy_sampGenerator_borelStoch_bool :
    IsEmpty (Limits.IsTerminal (combToMealy.obj (sampGenerator (BorelStoch.of Bool)))) :=
  ⟨fun hT ↦ isEmpty_isTerminal_sampGenerator_borelStoch_bool.false
    (isTerminalOfCombToMealy hT)⟩

/-- Counterexample (`Stoch`, Mealy category): `combToMealy.obj sampGeneratorStochBool` is **not**
terminal in the unrestricted Mealy category `MealyMachine Stoch.{0} (𝟙_ Stoch.{0}) boolStoch`. -/
theorem isEmpty_isTerminal_combToMealy_sampGeneratorStochBool :
    IsEmpty (Limits.IsTerminal (combToMealy.obj sampGeneratorStochBool)) :=
  ⟨fun hT ↦ isEmpty_isTerminal_sampGeneratorStochBool.false
    (isTerminalOfCombToMealy hT)⟩

end Counterexamples

end Papers.arxiv_2305_02826
