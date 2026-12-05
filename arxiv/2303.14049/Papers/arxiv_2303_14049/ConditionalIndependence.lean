module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Fritz, Fabio Gadducci, Paolo
   Perrone, Davide Trotta, "Weakly Markov categories and weakly affine monads",
   arXiv:2303.14049, https://arxiv.org/abs/2303.14049, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2023.16. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.14049/README.md.
-/

public import Papers.arxiv_2303_14049.CopyDiscard

/-!
# Conditional Independence and Localised Independence in Weakly Markov Categories

This module develops the theory of conditional independence in Markov categories and weakly Markov
categories under standard Lean axioms. In a Markov category, a morphism exhibits conditional
independence if and only if it equals the copy-product of its marginals. In a weakly Markov
category, a morphism with at least one output exhibits conditional independence if and only if it
is effect-equivalent to the copy-product of its marginals, yielding an explicit equation for
binary conditional independence and the localised independence property for ternary morphisms.

## Main declarations

* `marginal_copyProdTuple_of_markovCategory`, `exhibitsCondIndep_iff_eq_copyProdTuple_marginal`,
  `exhibitsCondIndep₂_iff_eq_copyProd_marginals`, `exhibitsCondIndep₃_iff_eq_copyProd_marginals`:
  in a Markov category, conditional independence holds if and only if a morphism equals the
  copy-product of its marginals.
* `EffectEquiv.copyProdTuple`, `ExhibitsCondIndep.effectEquiv_copyProdTuple_marginal`,
  `exhibitsCondIndep_iff_effectEquiv_marginals`, `exhibitsCondIndep₂_iff_effectEquiv_marginals`,
  `exhibitsCondIndep₃_iff_effectEquiv_marginals`: characterization of conditional independence in
  weakly Markov categories up to effect equivalence with the product of marginals.
* `exhibitsCondIndep₂_iff_mass_smul_eq`, `exhibitsCondIndep₂_iff_diagram`: binary conditional
  independence in weakly Markov categories via rescaling by the morphism's mass and the
  corresponding string-diagram identity.
* `HasLocalisedIndependence`, `localised_independence`, `localised_independence_left`,
  `hasLocalisedIndependence_of_isWeaklyMarkov`, `exhibitsCondIndep₃_iff_localised`: the localised
  independence property in weakly Markov categories and marginal compatibility across monoidal
  reassociation.

## Source correspondence

Formalizes material from Tobias Fritz, Fabio Gadducci, Paolo Perrone, and Davide Trotta,
*Weakly Markov categories and weakly affine monads*, `arXiv:2303.14049`:
* Section 4 (`\label{secindep}`, lines 623–626): product-of-marginals characterization in Markov
  categories (`marginal_copyProdTuple_of_markovCategory`,
  `exhibitsCondIndep_iff_eq_copyProdTuple_marginal`,
  `exhibitsCondIndep₂_iff_eq_copyProd_marginals`,
  `exhibitsCondIndep₃_iff_eq_copyProd_marginals`).
* Proposition 4.5 (`\label{eqcondind}`, lines 664–677, `figures/cond-ind-proof.tikz`,
  `figures/cond-ind-proof2.tikz`): equivalence between conditional independence and effect
  equivalence with the product of marginals
  (`ExhibitsCondIndep.effectEquiv_copyProdTuple_marginal`,
  `effectEquiv_marginal_of_eq_copyProdTuple`, `exhibitsCondIndep_of_smul_copyProdTuple_marginal`,
  `exhibitsCondIndep_iff_effectEquiv_marginals`, `exhibitsCondIndep₂_iff_effectEquiv_marginals`,
  `exhibitsCondIndep₃_iff_effectEquiv_marginals`).
* Remark 4.6 (lines 679–684, `figures/cond-ind2.tikz`): binary conditional independence via mass
  scaling and explicit string-diagram equation (`exhibitsCondIndep₂_iff_mass_smul_eq`,
  `exhibitsCondIndep₂_iff_diagram`).
* Lemma 4.8 (`\label{local}`, lines 712–720): localised independence property in weakly Markov
  categories (`HasLocalisedIndependence`, `localised_independence`, `localised_independence_left`,
  `hasLocalisedIndependence_of_isWeaklyMarkov`).
-/

public section

universe v u

namespace Papers.arxiv_2303_14049

open CategoryTheory MonoidalCategory ComonObj

/-! ### Product-of-marginals characterization in Markov categories -/

section MarkovProductOfMarginals

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- In a Markov category, every morphism has unit mass. -/
@[simp, grind =]
theorem mass_eq_one_of_markovCategory {X Y : C} (f : X ⟶ Y) :
    mass f = 1 :=
  Subsingleton.elim (mass f) 1

/-- In a Markov category, the first marginal of `copyProd f g` equals `f`. -/
theorem marginalFst_copyProd_of_markovCategory {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) :
    marginalFst (copyProd f g) = f := by
  simp

/-- In a Markov category, the second marginal of `copyProd f g` equals `g`. -/
theorem marginalSnd_copyProd_of_markovCategory {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) :
    marginalSnd (copyProd f g) = g := by
  simp

/-- In a Markov category, the `i`-th marginal of an `n`-ary copy-product `copyProdTuple g`
recovers the `i`-th factor `g i`. -/
theorem marginal_copyProdTuple_of_markovCategory {n : ℕ} {A : C} {X : Fin n → C}
    (g : (i : Fin n) → (A ⟶ X i)) (i : Fin n) :
    marginal (copyProdTuple g) i = g i := by
  rw [marginal_copyProdTuple, Subsingleton.elim (∏ j ∈ Finset.univ.erase i, mass (g j)) 1,
    one_smul]

/-- In a Markov category, a morphism `f : A ⟶ tensorTuple X` exhibits conditional independence if
and only if it equals the copy-product of its marginals. -/
theorem exhibitsCondIndep_iff_eq_copyProdTuple_marginal {n : ℕ} {A : C} {X : Fin n → C}
    (f : A ⟶ tensorTuple X) :
    ExhibitsCondIndep f ↔ f = copyProdTuple (marginal f) := by
  rw [exhibitsCondIndep_def]
  constructor
  · rintro ⟨g, rfl⟩
    congr 1
    funext i
    exact (marginal_copyProdTuple_of_markovCategory g i).symm
  · intro hf
    exact ⟨marginal f, hf⟩

/-- In a Markov category, a binary morphism `f : A ⟶ X ⊗ Y` exhibits conditional independence if
and only if it equals `copyProd (marginalFst f) (marginalSnd f)`. -/
theorem exhibitsCondIndep₂_iff_eq_copyProd_marginals {A X Y : C} (f : A ⟶ X ⊗ Y) :
    ExhibitsCondIndep₂ f ↔ f = copyProd (marginalFst f) (marginalSnd f) := by
  refine (exhibitsCondIndep_pair_iff f).symm.trans
    ((exhibitsCondIndep_iff_eq_copyProdTuple_marginal (X := ![X, Y]) f).trans ?_)
  change (f = copyProd (marginal (X := ![X, Y]) f 0) (marginal (X := ![X, Y]) f 1)) ↔ _
  rw [marginal_pair_zero, marginal_pair_one]
  exact Iff.rfl

/-- In a Markov category, a ternary morphism `f : A ⟶ X ⊗ (Y ⊗ Z)` exhibits conditional
independence if and only if it equals the iterated copy-product of its three marginals. -/
theorem exhibitsCondIndep₃_iff_eq_copyProd_marginals {A X Y Z : C} (f : A ⟶ X ⊗ (Y ⊗ Z)) :
    ExhibitsCondIndep₃ f ↔
      f = copyProd (marginalFst f)
        (copyProd (marginalFst (marginalSnd f)) (marginalSnd (marginalSnd f))) := by
  refine (exhibitsCondIndep_triple_iff f).symm.trans
    ((exhibitsCondIndep_iff_eq_copyProdTuple_marginal (X := ![X, Y, Z]) f).trans ?_)
  change (f = copyProd (marginal (X := ![X, Y, Z]) f 0)
    (copyProd (marginal (X := ![X, Y, Z]) f 1) (marginal (X := ![X, Y, Z]) f 2))) ↔ _
  rw [marginal_triple_zero, marginal_triple_one, marginal_triple_two]
  exact Iff.rfl

end MarkovProductOfMarginals

/-! ### Conditional independence up to effect equivalence in weakly Markov categories -/

section WeaklyMarkovCondIndep

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- Effect equivalence is preserved componentwise by `n`-ary copy-products in any copy-discard
category. -/
theorem EffectEquiv.copyProdTuple {A : C} :
    ∀ {n : ℕ} {X : Fin n → C} {g₁ g₂ : (i : Fin n) → (A ⟶ X i)},
      (∀ i : Fin n, EffectEquiv (g₁ i) (g₂ i)) →
        EffectEquiv (copyProdTuple g₁) (copyProdTuple g₂)
  | 0, _, _, _, _ => EffectEquiv.refl ε[A]
  | 1, _, _, _, h => h 0
  | _ + 2, _, _, _, h =>
      (h 0).copyProd (EffectEquiv.copyProdTuple (fun j ↦ h j.succ))

/-- If `f = copyProdTuple g`, then each factor `g i` scales to the `i`-th marginal `marginal f i`
via the product of the masses of all other factors. -/
theorem effectEquiv_factor_marginal_of_eq_copyProdTuple {n : ℕ} {A : C} {X : Fin n → C}
    {f : A ⟶ tensorTuple X} {g : (i : Fin n) → (A ⟶ X i)} (hf : f = copyProdTuple g)
    (i : Fin n) :
    EffectEquiv (g i) (marginal f i) := by
  subst hf
  rw [effectEquiv_def]
  exact ⟨∏ j ∈ Finset.univ.erase i, mass (g j), (marginal_copyProdTuple g i).symm⟩

/-- In a weakly Markov category, if `f = copyProdTuple g`, then each marginal `marginal f i` is
effect-equivalent to the corresponding factor `g i`. -/
theorem effectEquiv_marginal_of_eq_copyProdTuple [IsWeaklyMarkov C] {n : ℕ} {A : C}
    {X : Fin n → C} {f : A ⟶ tensorTuple X} {g : (i : Fin n) → (A ⟶ X i)}
    (hf : f = copyProdTuple g) (i : Fin n) :
    EffectEquiv (marginal f i) (g i) :=
  (effectEquiv_factor_marginal_of_eq_copyProdTuple hf i).symm

/-- In any copy-discard category, any morphism exhibiting conditional independence is
effect-equivalent to the copy-product of its marginals. -/
theorem ExhibitsCondIndep.effectEquiv_copyProdTuple_marginal {n : ℕ} {A : C} {X : Fin n → C}
    {f : A ⟶ tensorTuple X} (hf : ExhibitsCondIndep f) :
    EffectEquiv f (copyProdTuple (marginal f)) := by
  rw [exhibitsCondIndep_def] at hf
  obtain ⟨g, rfl⟩ := hf
  exact EffectEquiv.copyProdTuple (effectEquiv_factor_marginal_of_eq_copyProdTuple rfl)

/-- In any copy-discard category, if `f` is obtained by scaling the copy-product of its `n ≥ 1`
marginals by an effect `a : Effect A`, then `f` exhibits conditional independence by absorbing `a`
into the last factor. -/
theorem exhibitsCondIndep_of_smul_copyProdTuple_marginal {n : ℕ} [NeZero n] {A : C}
    {X : Fin n → C} {f : A ⟶ tensorTuple X} {a : Effect A}
    (ha : a • copyProdTuple (marginal f) = f) :
    ExhibitsCondIndep f := by
  classical
  have hn : n ≠ 0 := NeZero.ne n
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_one_lt hn⟩
  let g : (i : Fin n) → (A ⟶ X i) :=
    fun i ↦ if (i : ℕ) < n - 1 then marginal f i else a • marginal f i
  have hg : ∀ i : Fin n, g i = (if i = lastIdx then a else 1) • marginal f i := by
    intro i
    by_cases hi : (i : ℕ) < n - 1
    · have hne : i ≠ lastIdx := fun hEq ↦ by
        have hval := congrArg Fin.val hEq; dsimp [lastIdx] at hval; omega
      simp [g, hi, hne]
    · have hEq : i = lastIdx := by ext; dsimp [lastIdx]; omega
      have hlt : ¬ (lastIdx : ℕ) < n - 1 := by dsimp [lastIdx]; omega
      simp [g, hEq, hlt]
  rw [exhibitsCondIndep_def]
  refine ⟨g, ?_⟩
  calc
    f = a • copyProdTuple (marginal f) := ha.symm
    _ = (∏ i : Fin n, if i = lastIdx then a else 1) • copyProdTuple (marginal f) := by simp
    _ = copyProdTuple (fun i ↦ (if i = lastIdx then a else 1) • marginal f i) :=
      (copyProdTuple_smul _ _).symm
    _ = copyProdTuple g := congrArg copyProdTuple (funext fun i ↦ (hg i).symm)

/-- In a weakly Markov category, a morphism `f : A ⟶ tensorTuple X` with `n ≥ 1` outputs exhibits
conditional independence of the `X i` given `A` if and only if it is effect-equivalent to the
copy-product of all its marginals. -/
theorem exhibitsCondIndep_iff_effectEquiv_marginals [IsWeaklyMarkov C] {n : ℕ} [NeZero n]
    {A : C} {X : Fin n → C} (f : A ⟶ tensorTuple X) :
    ExhibitsCondIndep f ↔ EffectEquiv f (copyProdTuple (marginal f)) := by
  constructor
  · exact ExhibitsCondIndep.effectEquiv_copyProdTuple_marginal
  · intro heq
    have hsymm := heq.symm
    rw [effectEquiv_def] at hsymm
    obtain ⟨a, ha⟩ := hsymm
    exact exhibitsCondIndep_of_smul_copyProdTuple_marginal ha

/-- In any copy-discard category, a binary morphism exhibiting conditional independence is
effect-equivalent to `copyProd (marginalFst f) (marginalSnd f)`. -/
theorem ExhibitsCondIndep₂.effectEquiv_copyProd_marginals {A X Y : C} {f : A ⟶ X ⊗ Y}
    (hf : ExhibitsCondIndep₂ f) :
    EffectEquiv f (copyProd (marginalFst f) (marginalSnd f)) := by
  have hf' : ExhibitsCondIndep (X := ![X, Y]) f := (exhibitsCondIndep_pair_iff f).mpr hf
  have heq := hf'.effectEquiv_copyProdTuple_marginal
  change EffectEquiv f (copyProd (marginal (X := ![X, Y]) f 0) (marginal (X := ![X, Y]) f 1))
    at heq
  rwa [marginal_pair_zero, marginal_pair_one] at heq

/-- In a weakly Markov category, a binary morphism `f : A ⟶ X ⊗ Y` exhibits conditional
independence of `X` and `Y` given `A` if and only if it is effect-equivalent to
`copyProd (marginalFst f) (marginalSnd f)`. -/
theorem exhibitsCondIndep₂_iff_effectEquiv_marginals [IsWeaklyMarkov C] {A X Y : C}
    (f : A ⟶ X ⊗ Y) :
    ExhibitsCondIndep₂ f ↔ EffectEquiv f (copyProd (marginalFst f) (marginalSnd f)) := by
  refine (exhibitsCondIndep_pair_iff f).symm.trans
    ((exhibitsCondIndep_iff_effectEquiv_marginals (X := ![X, Y]) f).trans ?_)
  change EffectEquiv f (copyProd (marginal (X := ![X, Y]) f 0) (marginal (X := ![X, Y]) f 1)) ↔ _
  rw [marginal_pair_zero, marginal_pair_one]

/-- In any copy-discard category, a ternary morphism exhibiting conditional independence is
effect-equivalent to the iterated copy-product of its three marginals. -/
theorem ExhibitsCondIndep₃.effectEquiv_copyProd_marginals {A X Y Z : C} {f : A ⟶ X ⊗ (Y ⊗ Z)}
    (hf : ExhibitsCondIndep₃ f) :
    EffectEquiv f
      (copyProd (marginalFst f)
        (copyProd (marginalFst (marginalSnd f)) (marginalSnd (marginalSnd f)))) := by
  have hf' : ExhibitsCondIndep (X := ![X, Y, Z]) f := (exhibitsCondIndep_triple_iff f).mpr hf
  have heq := hf'.effectEquiv_copyProdTuple_marginal
  change EffectEquiv f
    (copyProd (marginal (X := ![X, Y, Z]) f 0)
      (copyProd (marginal (X := ![X, Y, Z]) f 1) (marginal (X := ![X, Y, Z]) f 2))) at heq
  rwa [marginal_triple_zero, marginal_triple_one, marginal_triple_two] at heq

/-- In a weakly Markov category, a ternary morphism `f : A ⟶ X ⊗ (Y ⊗ Z)` exhibits conditional
independence of `X`, `Y`, and `Z` given `A` if and only if it is effect-equivalent to the iterated
copy-product of its three marginals. -/
theorem exhibitsCondIndep₃_iff_effectEquiv_marginals [IsWeaklyMarkov C] {A X Y Z : C}
    (f : A ⟶ X ⊗ (Y ⊗ Z)) :
    ExhibitsCondIndep₃ f ↔
      EffectEquiv f
        (copyProd (marginalFst f)
          (copyProd (marginalFst (marginalSnd f)) (marginalSnd (marginalSnd f)))) := by
  refine (exhibitsCondIndep_triple_iff f).symm.trans
    ((exhibitsCondIndep_iff_effectEquiv_marginals (X := ![X, Y, Z]) f).trans ?_)
  change EffectEquiv f
    (copyProd (marginal (X := ![X, Y, Z]) f 0)
      (copyProd (marginal (X := ![X, Y, Z]) f 1) (marginal (X := ![X, Y, Z]) f 2))) ↔ _
  rw [marginal_triple_zero, marginal_triple_one, marginal_triple_two]

/-! ### Binary mass-scaling and string-diagram characterization -/

/-- In any copy-discard category, if `f : A ⟶ X ⊗ Y` exhibits conditional independence, then
scaling `f` by its own mass produces the copy-product of its two marginals. -/
theorem ExhibitsCondIndep₂.mass_smul_eq {A X Y : C} {f : A ⟶ X ⊗ Y} (hf : ExhibitsCondIndep₂ f) :
    mass f • f = copyProd (marginalFst f) (marginalSnd f) := by
  rw [exhibitsCondIndep₂_def] at hf
  obtain ⟨g₁, g₂, rfl⟩ := hf
  rw [marginalFst_copyProd, marginalSnd_copyProd, copyProd_smul_left, copyProd_smul_right,
    ← mul_smul, mul_comm, mass_copyProd]

/-- In a weakly Markov category, `f : A ⟶ X ⊗ Y` exhibits conditional independence of `X` and `Y`
given `A` if and only if `mass f • f = copyProd (marginalFst f) (marginalSnd f)`, deduced by
comparing masses in `Effect A`. -/
theorem exhibitsCondIndep₂_iff_mass_smul_eq [IsWeaklyMarkov C] {A X Y : C} (f : A ⟶ X ⊗ Y) :
    ExhibitsCondIndep₂ f ↔ mass f • f = copyProd (marginalFst f) (marginalSnd f) := by
  rw [exhibitsCondIndep₂_iff_effectEquiv_marginals, effectEquiv_def]
  constructor
  · rintro ⟨a, ha⟩
    have hm : a * mass f = mass f * mass f := by
      calc
        a * mass f = mass (a • f) := (mass_smul a f).symm
        _ = mass (copyProd (marginalFst f) (marginalSnd f)) := by rw [ha]
        _ = mass f * mass f := by rw [mass_copyProd, mass_marginalFst, mass_marginalSnd]
    have ha_eq : a = mass f := mul_right_cancel hm
    rwa [← ha_eq]
  · intro h
    exact ⟨mass f, h⟩

/-- Explicit string-diagram characterization of binary conditional independence in a weakly Markov
category: copying `A` and evaluating `f` alongside its discarded copy equals copying `A` and
evaluating the two marginals of `f` in parallel. -/
theorem exhibitsCondIndep₂_iff_diagram [IsWeaklyMarkov C] {A X Y : C} (f : A ⟶ X ⊗ Y) :
    ExhibitsCondIndep₂ f ↔
      Δ[A] ≫ (f ⊗ₘ (f ≫ (ε[X] ⊗ₘ ε[Y]) ≫ (λ_ (𝟙_ C)).hom)) ≫ (ρ_ (X ⊗ Y)).hom =
        Δ[A] ≫ ((f ≫ (X ◁ ε[Y]) ≫ (ρ_ X).hom) ⊗ₘ (f ≫ (ε[X] ▷ Y) ≫ (λ_ Y).hom)) := by
  rw [exhibitsCondIndep₂_iff_mass_smul_eq, Effect.smul_eq_right, mass_hom,
    CopyDiscardCategory.discard_tensor, copyProd_def, marginalFst_def, marginalSnd_def]

end WeaklyMarkovCondIndep

/-! ### Localised independence property -/

section LocalisedIndependence

/-- A copy-discard category satisfies the localised independence property if every ternary
morphism `f : A ⟶ X ⊗ (Y ⊗ Z)` exhibiting conditional independence both of `X ⊗ Y` and `Z` given
`A` and of `X` and `Y ⊗ Z` given `A` also exhibits joint conditional independence of `X`, `Y`,
and `Z` given `A`. -/
def HasLocalisedIndependence (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory.{v} C] : Prop :=
  ∀ ⦃A X Y Z : C⦄ (f : A ⟶ X ⊗ (Y ⊗ Z)),
    ExhibitsCondIndep₂ (f ≫ (α_ X Y Z).inv) → ExhibitsCondIndep₂ f → ExhibitsCondIndep₃ f

/-- Unfolding equation for `HasLocalisedIndependence`. -/
theorem hasLocalisedIndependence_def (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory.{v} C] :
    HasLocalisedIndependence C =
      (∀ ⦃A X Y Z : C⦄ (f : A ⟶ X ⊗ (Y ⊗ Z)),
        ExhibitsCondIndep₂ (f ≫ (α_ X Y Z).inv) →
          ExhibitsCondIndep₂ f → ExhibitsCondIndep₃ f) := by
  rfl

@[simp, grind =]
theorem hasLocalisedIndependence_iff (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory.{v} C] :
    HasLocalisedIndependence C ↔
      ∀ ⦃A X Y Z : C⦄ (f : A ⟶ X ⊗ (Y ⊗ Z)),
        ExhibitsCondIndep₂ (f ≫ (α_ X Y Z).inv) →
          ExhibitsCondIndep₂ f → ExhibitsCondIndep₃ f := by
  rfl

section MarginalReassociation

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

private theorem assoc_hom_discard_left (X Y Z : C) :
    (α_ X Y Z).hom ≫ (ε[X] ▷ (Y ⊗ Z)) ≫ (λ_ (Y ⊗ Z)).hom =
      ((ε[X] ▷ Y) ≫ (λ_ Y).hom) ▷ Z := by
  have hnat : (α_ X Y Z).hom ≫ (ε[X] ▷ (Y ⊗ Z)) = ((ε[X] ▷ Y) ▷ Z) ≫ (α_ (𝟙_ C) Y Z).hom := by
    simp
  rw [reassoc_of% hnat, leftUnitor_tensor_hom, Iso.hom_inv_id_assoc, comp_whiskerRight]

private theorem assoc_inv_discard_right (X Y Z : C) :
    (α_ X Y Z).inv ≫ ((X ⊗ Y) ◁ ε[Z]) ≫ (ρ_ (X ⊗ Y)).hom =
      X ◁ ((Y ◁ ε[Z]) ≫ (ρ_ Y).hom) := by
  have hnat : (α_ X Y Z).inv ≫ ((X ⊗ Y) ◁ ε[Z]) = (X ◁ (Y ◁ ε[Z])) ≫ (α_ X Y (𝟙_ C)).inv := by
    simp
  rw [reassoc_of% hnat, rightUnitor_tensor_hom, Iso.inv_hom_id_assoc, whiskerLeft_comp]

private theorem whiskerLeft_discard_rightUnitor (X Y Z : C) :
    ((X ⊗ Y) ◁ ε[Z]) ≫ (ρ_ (X ⊗ Y)).hom =
      (α_ X Y Z).hom ≫ (X ◁ ((Y ◁ ε[Z]) ≫ (ρ_ Y).hom)) := by
  rw [← assoc_inv_discard_right, Iso.hom_inv_id_assoc]

/-- Marginalizing `X` out of `copyProd g₁₂ g₃ ≫ (α_ X Y Z).hom` yields
`copyProd (marginalSnd g₁₂) g₃`. -/
@[simp, grind =]
theorem marginalSnd_copyProd_comp_associator_hom {A X Y Z : C}
    (g₁₂ : A ⟶ X ⊗ Y) (g₃ : A ⟶ Z) :
    marginalSnd (copyProd g₁₂ g₃ ≫ (α_ X Y Z).hom) = copyProd (marginalSnd g₁₂) g₃ := by
  rw [marginalSnd_def, Category.assoc, assoc_hom_discard_left, ← tensorHom_id,
    copyProd_comp_tensorHom, Category.comp_id, marginalSnd_def]

/-- Marginalizing `Z` out of `copyProd g₁ g₂₃ ≫ (α_ X Y Z).inv` yields
`copyProd g₁ (marginalFst g₂₃)`. -/
@[simp, grind =]
theorem marginalFst_copyProd_comp_associator_inv {A X Y Z : C}
    (g₁ : A ⟶ X) (g₂₃ : A ⟶ Y ⊗ Z) :
    marginalFst (copyProd g₁ g₂₃ ≫ (α_ X Y Z).inv) = copyProd g₁ (marginalFst g₂₃) := by
  rw [marginalFst_def, Category.assoc, assoc_inv_discard_right, ← id_tensorHom,
    copyProd_comp_tensorHom, Category.comp_id, marginalFst_def]

/-- Coherence of first marginals across `(α_ X Y Z).inv`: discarding `Z` then `Y` agrees with
discarding `Y ⊗ Z` directly. -/
@[simp, grind =]
theorem marginalFst_marginalFst_comp_associator_inv {A X Y Z : C} (f : A ⟶ X ⊗ (Y ⊗ Z)) :
    marginalFst (marginalFst (f ≫ (α_ X Y Z).inv)) = marginalFst f := by
  have hd := (isDiscardable_iff ((Y ◁ ε[Z]) ≫ (ρ_ Y).hom)).mp
    (((IsDiscardable.discard Z).whiskerLeft Y).comp (IsDiscardable.rightUnitor_hom Y))
  rw [marginalFst_def (f ≫ (α_ X Y Z).inv), marginalFst_def, marginalFst_def,
    whiskerLeft_discard_rightUnitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (X ◁ _), ← whiskerLeft_comp, hd]

/-- Coherence of middle marginals across `(α_ X Y Z).inv`: discarding `Z` then `X` agrees with
discarding `X` then `Z`. -/
@[simp, grind =]
theorem marginalSnd_marginalFst_comp_associator_inv {A X Y Z : C} (f : A ⟶ X ⊗ (Y ⊗ Z)) :
    marginalSnd (marginalFst (f ≫ (α_ X Y Z).inv)) = marginalFst (marginalSnd f) := by
  rw [marginalFst_def (f ≫ (α_ X Y Z).inv), marginalSnd_def, marginalFst_def, marginalSnd_def,
    whiskerLeft_discard_rightUnitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]

/-- Coherence of last marginals across `(α_ X Y Z).inv`: discarding `X ⊗ Y` agrees with discarding
`X` then `Y`. -/
@[simp, grind =]
theorem marginalSnd_comp_associator_inv {A X Y Z : C} (f : A ⟶ X ⊗ (Y ⊗ Z)) :
    marginalSnd (f ≫ (α_ X Y Z).inv) = marginalSnd (marginalSnd f) := by
  have hd := (isDiscardable_iff ((ε[X] ▷ Y) ≫ (λ_ Y).hom)).mp
    (((IsDiscardable.discard X).whiskerRight Y).comp (IsDiscardable.leftUnitor_hom Y))
  rw [marginalSnd_def (f ≫ (α_ X Y Z).inv), marginalSnd_def, marginalSnd_def, ← hd,
    comp_whiskerRight]
  simp only [Category.assoc]
  rw [← reassoc_of% (assoc_hom_discard_left X Y Z), Iso.inv_hom_id_assoc]

/-- In any copy-discard category, if `f : A ⟶ X ⊗ (Y ⊗ Z)` exhibits conditional independence of
`X ⊗ Y` (jointly) and `Z` given `A`, then marginalizing out `X` yields binary conditional
independence of `Y` and `Z` given `A` for `marginalSnd f`. -/
theorem ExhibitsCondIndep₂.marginalSnd_of_comp_associator_inv {A X Y Z : C}
    {f : A ⟶ X ⊗ (Y ⊗ Z)} (h : ExhibitsCondIndep₂ (f ≫ (α_ X Y Z).inv)) :
    ExhibitsCondIndep₂ (marginalSnd f) := by
  rw [exhibitsCondIndep₂_def] at h ⊢
  obtain ⟨g₁₂, g₃, hg⟩ := h
  have hf : f = copyProd g₁₂ g₃ ≫ (α_ X Y Z).hom := by
    rw [← hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hf, marginalSnd_copyProd_comp_associator_hom]
  exact ⟨marginalSnd g₁₂, g₃, rfl⟩

/-- Symmetrically, in any copy-discard category, if `f : A ⟶ X ⊗ (Y ⊗ Z)` exhibits conditional
independence of `X` and `Y ⊗ Z` given `A`, then marginalizing out `Z` yields binary conditional
independence of `X` and `Y` given `A` for `marginalFst (f ≫ (α_ X Y Z).inv)`. -/
theorem ExhibitsCondIndep₂.marginalFst_comp_associator_inv {A X Y Z : C}
    {f : A ⟶ X ⊗ (Y ⊗ Z)} (h : ExhibitsCondIndep₂ f) :
    ExhibitsCondIndep₂ (marginalFst (f ≫ (α_ X Y Z).inv)) := by
  rw [exhibitsCondIndep₂_def] at h ⊢
  obtain ⟨g₁, g₂₃, rfl⟩ := h
  rw [marginalFst_copyProd_comp_associator_inv]
  exact ⟨g₁, marginalFst g₂₃, rfl⟩

/-- Every morphism exhibiting ternary conditional independence also exhibits binary conditional
independence of `X` and `Y ⊗ Z`. -/
theorem ExhibitsCondIndep₃.exhibitsCondIndep₂ {A X Y Z : C} {f : A ⟶ X ⊗ (Y ⊗ Z)}
    (h : ExhibitsCondIndep₃ f) :
    ExhibitsCondIndep₂ f := by
  rw [exhibitsCondIndep₃_def] at h
  rw [exhibitsCondIndep₂_def]
  obtain ⟨g₁, g₂, g₃, rfl⟩ := h
  exact ⟨g₁, copyProd g₂ g₃, rfl⟩

/-- Every morphism exhibiting ternary conditional independence also exhibits binary conditional
independence of `X ⊗ Y` and `Z` upon reassociation. -/
theorem ExhibitsCondIndep₃.exhibitsCondIndep₂_comp_associator_inv {A X Y Z : C}
    {f : A ⟶ X ⊗ (Y ⊗ Z)} (h : ExhibitsCondIndep₃ f) :
    ExhibitsCondIndep₂ (f ≫ (α_ X Y Z).inv) := by
  rw [exhibitsCondIndep₃_def] at h
  rw [exhibitsCondIndep₂_def]
  obtain ⟨g₁, g₂, g₃, rfl⟩ := h
  refine ⟨copyProd g₁ g₂, g₃, ?_⟩
  rw [← copyProd_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Left-associated ternary conditional independence for `f : A ⟶ (X ⊗ Y) ⊗ Z` via
`(α_ X Y Z).hom` is equivalent to factoring as `copyProd (copyProd g₁ g₂) g₃`. -/
theorem exhibitsCondIndep₃_comp_associator_hom_iff {A X Y Z : C} (f : A ⟶ (X ⊗ Y) ⊗ Z) :
    ExhibitsCondIndep₃ (f ≫ (α_ X Y Z).hom) ↔
      ∃ (g₁ : A ⟶ X) (g₂ : A ⟶ Y) (g₃ : A ⟶ Z), f = copyProd (copyProd g₁ g₂) g₃ := by
  rw [exhibitsCondIndep₃_def]
  constructor
  · rintro ⟨g₁, g₂, g₃, h⟩
    refine ⟨g₁, g₂, g₃, ?_⟩
    calc
      f = (f ≫ (α_ X Y Z).hom) ≫ (α_ X Y Z).inv := by simp
      _ = copyProd g₁ (copyProd g₂ g₃) ≫ (α_ X Y Z).inv := by rw [h]
      _ = copyProd (copyProd g₁ g₂) g₃ := by
        rw [← copyProd_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rintro ⟨g₁, g₂, g₃, rfl⟩
    exact ⟨g₁, g₂, g₃, copyProd_assoc g₁ g₂ g₃⟩

end MarginalReassociation

section WeaklyMarkovLocalised

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]
  [IsWeaklyMarkov C]

/-- Localised independence property: in a weakly Markov category, if `f : A ⟶ X ⊗ (Y ⊗ Z)`
exhibits conditional independence of `X ⊗ Y` (jointly) and `Z` given `A` as well as conditional
independence of `X` and `Y ⊗ Z` given `A`, then `f` exhibits conditional independence of `X`, `Y`,
and `Z` given `A`. -/
theorem localised_independence {A X Y Z : C} {f : A ⟶ X ⊗ (Y ⊗ Z)}
    (hXY_Z : ExhibitsCondIndep₂ (f ≫ (α_ X Y Z).inv)) (hX_YZ : ExhibitsCondIndep₂ f) :
    ExhibitsCondIndep₃ f := by
  have hYZ : ExhibitsCondIndep₂ (marginalSnd f) :=
    hXY_Z.marginalSnd_of_comp_associator_inv
  have heq_f : EffectEquiv f (copyProd (marginalFst f) (marginalSnd f)) :=
    (exhibitsCondIndep₂_iff_effectEquiv_marginals f).mp hX_YZ
  have heq_YZ :
      EffectEquiv (marginalSnd f)
        (copyProd (marginalFst (marginalSnd f)) (marginalSnd (marginalSnd f))) :=
    (exhibitsCondIndep₂_iff_effectEquiv_marginals (marginalSnd f)).mp hYZ
  have heq_all :
      EffectEquiv f
        (copyProd (marginalFst f)
          (copyProd (marginalFst (marginalSnd f)) (marginalSnd (marginalSnd f)))) :=
    heq_f.trans ((EffectEquiv.refl (marginalFst f)).copyProd heq_YZ)
  exact (exhibitsCondIndep₃_iff_effectEquiv_marginals f).mpr heq_all

/-- Every weakly Markov category satisfies the localised independence property. -/
theorem hasLocalisedIndependence_of_isWeaklyMarkov : HasLocalisedIndependence C := by
  rw [hasLocalisedIndependence_iff]
  exact fun _ _ _ _ _ hXY_Z hX_YZ ↦ localised_independence hXY_Z hX_YZ

/-- Left-associated localised independence property for a morphism `f : A ⟶ (X ⊗ Y) ⊗ Z` in a
weakly Markov category. -/
theorem localised_independence_left {A X Y Z : C} {f : A ⟶ (X ⊗ Y) ⊗ Z}
    (hXY_Z : ExhibitsCondIndep₂ f) (hX_YZ : ExhibitsCondIndep₂ (f ≫ (α_ X Y Z).hom)) :
    ExhibitsCondIndep₃ (f ≫ (α_ X Y Z).hom) :=
  localised_independence (by simpa using hXY_Z) hX_YZ

/-- In a weakly Markov category, ternary conditional independence of `X`, `Y`, and `Z` given `A`
holds if and only if both binary bipartite conditional independences hold. -/
theorem exhibitsCondIndep₃_iff_localised {A X Y Z : C} (f : A ⟶ X ⊗ (Y ⊗ Z)) :
    ExhibitsCondIndep₃ f ↔
      ExhibitsCondIndep₂ (f ≫ (α_ X Y Z).inv) ∧ ExhibitsCondIndep₂ f :=
  ⟨fun h ↦ ⟨h.exhibitsCondIndep₂_comp_associator_inv, h.exhibitsCondIndep₂⟩,
    fun ⟨hXY_Z, hX_YZ⟩ ↦ localised_independence hXY_Z hX_YZ⟩

end WeaklyMarkovLocalised

end LocalisedIndependence

end Papers.arxiv_2303_14049
