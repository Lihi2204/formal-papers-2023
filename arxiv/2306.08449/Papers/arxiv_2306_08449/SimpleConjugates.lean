module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, Ezio
   Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology",
   arXiv:2306.08449, https://arxiv.org/abs/2306.08449, DOI:
   https://doi.org/10.1007/s00220-023-04919-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Papers.arxiv_2306_08449.TensorBraiding

/-!
# Simple Covariant 1-Cocycles and Conjugates

Formalization of the first half of Section 3.6 (, equations `(ceq)`,
`(con:0)`–`(con:3)`, `(con:5)`, the conjugate Roberts cocycle lemma, Lemma `\ref{con:2a}`, and
Theorem `\ref{con:4}`) of *Where Charged Sectors are Localizable: A Viewpoint from Covariant
Cohomology* (`arXiv:2306.08449`), under standard Lean axioms.

## Main declarations

* `IsConjugatePair`, `isConjugatePair_iff_app`, `IsConjugatePair.symm`,
  `IsConjugatePair.exactPairing`, `IsConjugatePair.exactPairingSymm`,
  `IsConjugatePair.ofExactPairing`
* `CovariantCocycle.HasConjugate`, `CovariantCocycle.hasConjugate_iff_exists_exactPairing`,
  `CovariantCocycle.hasConjugate_iff_hasRightDual`,
  `CovariantCocycle.hasConjugate_iff_hasLeftDual`, `unitCocycle_hasConjugate`,
  `CovariantCocycle.HasConjugate.of_unitaryIso`, `CovariantCocycle.HasConjugate.tensor`
* `CovariantCocycle.IsSimpleWith`, `CovariantCocycle.IsSimple`, `unitCocycle_isSimpleWith`,
  `CovariantCocycle.IsSimpleWith.of_unitaryIso`, `CovariantCocycle.IsSimpleWith.evalRhoAt_left`,
  `CovariantCocycle.IsSimpleWith.evalRhoAt_right`,
  `CovariantCocycle.IsSimpleWith.conj_transporter_evalPath_left`,
  `CovariantCocycle.IsSimpleWith.conj_transporter_evalPath_right`
* `CovariantCocycle.simpleConjRoberts`, `CovariantCocycle.simpleConjRoberts_eq_of_perp`,
  `CovariantCocycle.simpleConjRoberts_mem_alg`, `CovariantCocycle.simpleConjRoberts_cocycle`
* `CovariantCocycle.simpleConjEvalPath`, `CovariantCocycle.simpleConjTransporter`,
  `CovariantCocycle.simpleConjRhoAt`, `CovariantCocycle.simpleConjRhoAt_rhoAt`,
  `CovariantCocycle.rhoAt_simpleConjRhoAt`
* `CovariantCocycle.simpleConjCocycle`, `CovariantCocycle.tensor_simpleConjCocycle`,
  `CovariantCocycle.simpleConjCocycle_tensor`, `isConjugatePair_simpleConjCocycle`,
  `CovariantCocycle.IsSimple.hasConjugate`, `CovariantCocycle.IsSimple.isIrreducible`,
  `CovariantCocycle.IsSimpleWith.simpleConjCocycle`,
  `CovariantCocycle.IsSimpleWith.braidOp_simpleConjCocycle_right`,
  `CovariantCocycle.IsSimpleWith.braidOp_simpleConjCocycle_left`

## Source correspondence

* Section 3.6 (`eq. ceq`): `IsConjugatePair`, `isConjugatePair_iff_app`,
  `IsConjugatePair.exactPairing`, `CovariantCocycle.HasConjugate`.
* Section 3.6 (`Def. con:0`, `eqs. con:1–con:2`): `CovariantCocycle.IsSimpleWith`,
  `CovariantCocycle.IsSimple`, `CovariantCocycle.IsSimpleWith.evalRhoAt_left`,
  `CovariantCocycle.IsSimpleWith.evalRhoAt_right`,
  `CovariantCocycle.IsSimpleWith.conj_transporter_evalPath_left`,
  `CovariantCocycle.IsSimpleWith.conj_transporter_evalPath_right`.
* Section 3.6 (Lemma on `\bar X_b`): `CovariantCocycle.simpleConjRoberts`,
  `CovariantCocycle.simpleConjRoberts_eq_of_perp`,
  `CovariantCocycle.simpleConjRoberts_mem_alg`,
  `CovariantCocycle.simpleConjRoberts_cocycle`.
* Section 3.6 (`Lemma con:2a`, `eq. con:3`): `CovariantCocycle.simpleConjEvalPath_eq_of_inSet_perp`,
  `CovariantCocycle.simpleConjRhoAt_rhoAt`, `CovariantCocycle.rhoAt_simpleConjRhoAt`.
* Section 3.6 (`Theorem con:4`, `eq. con:5`): `CovariantCocycle.simpleConjCocycle`,
  `CovariantCocycle.tensor_simpleConjCocycle`, `CovariantCocycle.simpleConjCocycle_tensor`,
  `isConjugatePair_simpleConjCocycle`, `CovariantCocycle.IsSimple.hasConjugate`,
  `CovariantCocycle.IsSimple.isIrreducible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_08449

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open scoped Papers.arxiv_2306_08449

universe uK uP uH

/-! ### Conjugate equations `(ceq)` and Mathlib `ExactPairing` bridge -/

section ConjugateEquations
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

private theorem whiskerLeft_app (X : CovariantCocycle net) {Y Z : CovariantCocycle net}
    (f : Y ⟶ Z) (a : K) : (X ◁ f).app a = X.rhoAt a a (f.app a) := by
  change ((Intertwiner.id X).tensor f).app a = _; simp
private theorem whiskerRight_app {X Y : CovariantCocycle net} (f : X ⟶ Y)
    (Z : CovariantCocycle net) (a : K) : (f ▷ Z).app a = f.app a := by
  change (f.tensor (Intertwiner.id Z)).app a = _; simp
private theorem leftUnitor_hom_app (X : CovariantCocycle net) (a : K) :
    (λ_ X).hom.app a = 1 := eqToHom_app (unitCocycle_tensor X) a
private theorem leftUnitor_inv_app (X : CovariantCocycle net) (a : K) :
    (λ_ X).inv.app a = 1 := eqToHom_app (unitCocycle_tensor X).symm a
private theorem rightUnitor_hom_app (X : CovariantCocycle net) (a : K) :
    (ρ_ X).hom.app a = 1 := eqToHom_app (tensor_unitCocycle X) a
private theorem rightUnitor_inv_app (X : CovariantCocycle net) (a : K) :
    (ρ_ X).inv.app a = 1 := eqToHom_app (tensor_unitCocycle X).symm a
private theorem assoc_hom_app (X Y Z : CovariantCocycle net) (a : K) :
    (α_ X Y Z).hom.app a = 1 := eqToHom_app (tensor_assoc X Y Z) a
private theorem assoc_inv_app (X Y Z : CovariantCocycle net) (a : K) :
    (α_ X Y Z).inv.app a = 1 := eqToHom_app (tensor_assoc X Y Z).symm a

/-- Categorical conjugate equations on a pair of covariant 1-cocycles `(X, Xbar)` and intertwiners
`r ∈ (I, Xbar ⊗ X)`, `rbar ∈ (I, X ⊗ Xbar)`:
`(rbar^* ⊗ 1_X) ∘ (1_X ⊗ r) = 1_X` and `(r^* ⊗ 1_{Xbar}) ∘ (1_{Xbar} ⊗ rbar) = 1_{Xbar}`. -/
def IsConjugatePair (X Xbar : CovariantCocycle net)
    (r : Intertwiner (unitCocycle net) (Xbar.tensor X))
    (rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)) : Prop :=
  ((ρ_ X).inv ≫ (X ◁ r) ≫ (α_ X Xbar X).inv ≫ (rbar.star ▷ X) ≫ (λ_ X).hom = 𝟙 X) ∧
    ((ρ_ Xbar).inv ≫ (Xbar ◁ rbar) ≫ (α_ Xbar X Xbar).inv ≫
      (r.star ▷ Xbar) ≫ (λ_ Xbar).hom = 𝟙 Xbar)

theorem isConjugatePair_def (X Xbar : CovariantCocycle net)
    (r : Intertwiner (unitCocycle net) (Xbar.tensor X))
    (rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)) :
    IsConjugatePair X Xbar r rbar =
      (((ρ_ X).inv ≫ (X ◁ r) ≫ (α_ X Xbar X).inv ≫ (rbar.star ▷ X) ≫ (λ_ X).hom = 𝟙 X) ∧
        ((ρ_ Xbar).inv ≫ (Xbar ◁ rbar) ≫ (α_ Xbar X Xbar).inv ≫
          (r.star ▷ Xbar) ≫ (λ_ Xbar).hom = 𝟙 Xbar)) := rfl

/-- Componentwise operator characterization of `IsConjugatePair`: at every `a ∈ K`,
`(rbar_a)^* ρ^X,(a)_a(r_a) = 1` and `(r_a)^* ρ^{Xbar},(a)_a(rbar_a) = 1`. -/
theorem isConjugatePair_iff_app {X Xbar : CovariantCocycle net}
    {r : Intertwiner (unitCocycle net) (Xbar.tensor X)}
    {rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)} :
    IsConjugatePair X Xbar r rbar ↔
      (∀ a : K, star (rbar.app a) * X.rhoAt a a (r.app a) = 1) ∧
        (∀ a : K, star (r.app a) * Xbar.rhoAt a a (rbar.app a) = 1) := by
  rw [isConjugatePair_def]
  refine and_congr ⟨fun h a => ?_, fun h => Intertwiner.ext (funext fun a => ?_)⟩
    ⟨fun h a => ?_, fun h => Intertwiner.ext (funext fun a => ?_)⟩
  · simpa only [category_comp_app, category_id_app, whiskerLeft_app, whiskerRight_app,
      leftUnitor_hom_app, rightUnitor_inv_app, assoc_inv_app, Intertwiner.star_app,
      one_mul, mul_one] using congrArg (fun t => t.app a) h
  · simp only [category_comp_app, category_id_app, whiskerLeft_app, whiskerRight_app,
      leftUnitor_hom_app, rightUnitor_inv_app, assoc_inv_app, Intertwiner.star_app,
      one_mul, mul_one]
    exact h a
  · simpa only [category_comp_app, category_id_app, whiskerLeft_app, whiskerRight_app,
      leftUnitor_hom_app, rightUnitor_inv_app, assoc_inv_app, Intertwiner.star_app,
      one_mul, mul_one] using congrArg (fun t => t.app a) h
  · simp only [category_comp_app, category_id_app, whiskerLeft_app, whiskerRight_app,
      leftUnitor_hom_app, rightUnitor_inv_app, assoc_inv_app, Intertwiner.star_app,
      one_mul, mul_one]
    exact h a

/-- Symmetry of the conjugate equations swapping `(X, r)` and `(Xbar, rbar)`. -/
theorem IsConjugatePair.symm {X Xbar : CovariantCocycle net}
    {r : Intertwiner (unitCocycle net) (Xbar.tensor X)}
    {rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)}
    (h : IsConjugatePair X Xbar r rbar) : IsConjugatePair Xbar X rbar r :=
  ⟨h.2, h.1⟩

theorem IsConjugatePair.coevaluation_evaluation {X Xbar : CovariantCocycle net}
    {r : Intertwiner (unitCocycle net) (Xbar.tensor X)}
    {rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)}
    (h : IsConjugatePair X Xbar r rbar) :
    (Xbar ◁ (rbar : 𝟙_ (CovariantCocycle net) ⟶ X ⊗ Xbar)) ≫ (α_ Xbar X Xbar).inv ≫
      ((r.star : Xbar ⊗ X ⟶ 𝟙_ (CovariantCocycle net)) ▷ Xbar) =
        (ρ_ Xbar).hom ≫ (λ_ Xbar).inv := by
  have happ := (isConjugatePair_iff_app.mp h).2
  refine Intertwiner.ext (funext fun a => ?_)
  simp only [category_comp_app, whiskerLeft_app, whiskerRight_app, assoc_inv_app,
    rightUnitor_hom_app, leftUnitor_inv_app, Intertwiner.star_app, mul_one]
  exact happ a

theorem IsConjugatePair.evaluation_coevaluation {X Xbar : CovariantCocycle net}
    {r : Intertwiner (unitCocycle net) (Xbar.tensor X)}
    {rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)}
    (h : IsConjugatePair X Xbar r rbar) :
    ((rbar : 𝟙_ (CovariantCocycle net) ⟶ X ⊗ Xbar) ▷ X) ≫ (α_ X Xbar X).hom ≫
      (X ◁ (r.star : Xbar ⊗ X ⟶ 𝟙_ (CovariantCocycle net))) =
        (λ_ X).hom ≫ (ρ_ X).inv := by
  have happ := (isConjugatePair_iff_app.mp h).1
  refine Intertwiner.ext (funext fun a => ?_)
  simp only [category_comp_app, whiskerLeft_app, whiskerRight_app, assoc_hom_app,
    leftUnitor_hom_app, rightUnitor_inv_app, Intertwiner.star_app, mul_one]
  simpa only [star_mul, star_star, ← X.rhoAt_star, star_one] using congrArg star (happ a)

/-- Any solution `(r, rbar)` of `IsConjugatePair X Xbar r rbar` induces a Mathlib `ExactPairing`
between `X` and `Xbar` with coevaluation `rbar` and evaluation `r^*`. -/
@[implicit_reducible]
noncomputable def IsConjugatePair.exactPairing {X Xbar : CovariantCocycle net}
    {r : Intertwiner (unitCocycle net) (Xbar.tensor X)}
    {rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)}
    (h : IsConjugatePair X Xbar r rbar) : ExactPairing X Xbar where
  coevaluation' := rbar
  evaluation' := r.star
  coevaluation_evaluation' := h.coevaluation_evaluation
  evaluation_coevaluation' := h.evaluation_coevaluation

/-- Symmetric `ExactPairing Xbar X` induced by `IsConjugatePair X Xbar r rbar`. -/
@[implicit_reducible]
noncomputable def IsConjugatePair.exactPairingSymm {X Xbar : CovariantCocycle net}
    {r : Intertwiner (unitCocycle net) (Xbar.tensor X)}
    {rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)}
    (h : IsConjugatePair X Xbar r rbar) : ExactPairing Xbar X :=
  h.symm.exactPairing

/-- Every categorical `ExactPairing X Xbar` in `CovariantCocycle net` yields a solution
`((ε_ X Xbar)^*, η_ X Xbar)` of the `C^*`-conjugate equations `IsConjugatePair`. -/
theorem IsConjugatePair.ofExactPairing (X Xbar : CovariantCocycle net) [ExactPairing X Xbar] :
    IsConjugatePair X Xbar (ExactPairing.evaluation X Xbar).star
      (ExactPairing.coevaluation X Xbar) := by
  rw [isConjugatePair_iff_app]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · simpa only [category_comp_app, whiskerLeft_app, whiskerRight_app, assoc_hom_app,
      leftUnitor_hom_app, rightUnitor_inv_app, Intertwiner.star_app, one_mul, mul_one,
      star_mul, ← X.rhoAt_star, star_one] using
      congrArg (fun t => star (t.app a)) (ExactPairing.evaluation_coevaluation X Xbar)
  · simpa only [category_comp_app, whiskerLeft_app, whiskerRight_app, assoc_inv_app,
      rightUnitor_hom_app, leftUnitor_inv_app, Intertwiner.star_app, star_star,
      one_mul, mul_one] using
      congrArg (fun t => t.app a) (ExactPairing.coevaluation_evaluation X Xbar)

/-- Predicate that a covariant 1-cocycle `X` admits a conjugate object `Xbar` satisfying the
conjugate equations. -/
def CovariantCocycle.HasConjugate (X : CovariantCocycle net) : Prop :=
  ∃ (Xbar : CovariantCocycle net)
    (r : Intertwiner (unitCocycle net) (Xbar.tensor X))
    (rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)),
    IsConjugatePair X Xbar r rbar

theorem CovariantCocycle.hasConjugate_def (X : CovariantCocycle net) :
    X.HasConjugate =
      ∃ (Xbar : CovariantCocycle net)
        (r : Intertwiner (unitCocycle net) (Xbar.tensor X))
        (rbar : Intertwiner (unitCocycle net) (X.tensor Xbar)),
        IsConjugatePair X Xbar r rbar := rfl

/-- `X` admits a `C^*`-conjugate if and only if it admits a categorical `ExactPairing`. -/
theorem CovariantCocycle.hasConjugate_iff_exists_exactPairing (X : CovariantCocycle net) :
    X.HasConjugate ↔ ∃ Xbar : CovariantCocycle net, Nonempty (ExactPairing X Xbar) :=
  ⟨fun ⟨Xbar, _, _, h⟩ => ⟨Xbar, ⟨h.exactPairing⟩⟩,
   fun ⟨Xbar, ⟨h⟩⟩ => ⟨Xbar, _, _, @IsConjugatePair.ofExactPairing _ _ _ _ _ _ _ _ _ _ X Xbar h⟩⟩

/-- Right dual witness extracted from `X.HasConjugate`. -/
@[implicit_reducible]
noncomputable def CovariantCocycle.HasConjugate.hasRightDual {X : CovariantCocycle net}
    (h : X.HasConjugate) : HasRightDual X :=
  { rightDual := h.choose, exact := h.choose_spec.choose_spec.choose_spec.exactPairing }

/-- Left dual witness extracted from `X.HasConjugate`. -/
@[implicit_reducible]
noncomputable def CovariantCocycle.HasConjugate.hasLeftDual {X : CovariantCocycle net}
    (h : X.HasConjugate) : HasLeftDual X :=
  { leftDual := h.choose, exact := h.choose_spec.choose_spec.choose_spec.exactPairingSymm }

/-- `X` has a conjugate if and only if it has a categorical right dual in `CovariantCocycle net`. -/
theorem CovariantCocycle.hasConjugate_iff_hasRightDual (X : CovariantCocycle net) :
    X.HasConjugate ↔ Nonempty (HasRightDual X) :=
  ⟨fun h => ⟨h.hasRightDual⟩, fun ⟨h⟩ =>
    (X.hasConjugate_iff_exists_exactPairing).mpr ⟨h.rightDual, ⟨h.exact⟩⟩⟩

/-- `X` has a conjugate if and only if it has a categorical left dual in `CovariantCocycle net`. -/
theorem CovariantCocycle.hasConjugate_iff_hasLeftDual (X : CovariantCocycle net) :
    X.HasConjugate ↔ Nonempty (HasLeftDual X) :=
  ⟨fun h => ⟨h.hasLeftDual⟩, fun ⟨h⟩ =>
    ⟨h.leftDual, _, _, (@IsConjugatePair.ofExactPairing _ _ _ _ _ _ _ _ _ _ h.leftDual X
      h.exact).symm⟩⟩

/-- The identity cocycle `unitCocycle net` has a conjugate (itself). -/
theorem unitCocycle_hasConjugate : (unitCocycle net).HasConjugate :=
  ((unitCocycle net).hasConjugate_iff_exists_exactPairing).mpr
    ⟨unitCocycle net, ⟨exactPairingUnit⟩⟩

/-- Existence of conjugates is invariant under categorical isomorphism. -/
theorem CovariantCocycle.HasConjugate.of_iso {X Y : CovariantCocycle net}
    (i : X ≅ Y) (hX : X.HasConjugate) : Y.HasConjugate := by
  rw [CovariantCocycle.hasConjugate_iff_exists_exactPairing] at hX ⊢
  obtain ⟨Xbar, ⟨hp⟩⟩ := hX
  exact ⟨Xbar, ⟨@exactPairingCongrLeft _ _ _ Y X Xbar hp i.symm⟩⟩

/-- Existence of conjugates is invariant under unitary isomorphism in `Z^1_c(\mathcal{A}_K)`. -/
theorem CovariantCocycle.HasConjugate.of_unitaryIso {X Y : CovariantCocycle net}
    (u : (covariantCocycleCStarCategory net).UnitaryIso X Y) (hX : X.HasConjugate) :
    Y.HasConjugate :=
  hX.of_iso ⟨u.hom, u.hom.star, u.starHom_comp_hom, u.hom_comp_starHom⟩

/-- The tensor product of two cocycles having conjugates also has a conjugate. -/
theorem CovariantCocycle.HasConjugate.tensor {X Y : CovariantCocycle net}
    (hX : X.HasConjugate) (hY : Y.HasConjugate) : (X.tensor Y).HasConjugate := by
  rw [CovariantCocycle.hasConjugate_iff_exists_exactPairing] at hX hY ⊢
  obtain ⟨Xbar, ⟨hpX⟩⟩ := hX; obtain ⟨Ybar, ⟨hpY⟩⟩ := hY
  exact ⟨Ybar.tensor Xbar, ⟨@ExactPairing.tensor _ _ _ X Y Xbar Ybar hpX hpY⟩⟩

end ConjugateEquations

/-! ### Simple cocycles (`Def. con:0`) and transport relations `(con:1)`–`(con:2)` -/

section SimpleCocycles
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

private theorem intCast_mul_self_of_sign {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) :
    (χ : ℂ) * (χ : ℂ) = 1 := by rcases hχ with rfl | rfl <;> simp

private theorem smul_smul_of_sign {E : Type*} [MulAction ℂ E] {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) (x : E) : (χ : ℂ) • ((χ : ℂ) • x) = x := by
  rw [smul_smul, intCast_mul_self_of_sign hχ, one_smul]

/-- A covariant 1-cocycle `X` is simple with statistics sign `χ ∈ {1, -1}` if its self-braiding
satisfies `ε(X, X) = χ · 1_{X ⊗ X}`. -/
def CovariantCocycle.IsSimpleWith (X : CovariantCocycle net) (χ : ℤ) : Prop :=
  (χ = 1 ∨ χ = -1) ∧ braiding X X = (χ : ℂ) • Intertwiner.id (X.tensor X)

theorem CovariantCocycle.isSimpleWith_def (X : CovariantCocycle net) (χ : ℤ) :
    X.IsSimpleWith χ =
      ((χ = 1 ∨ χ = -1) ∧ braiding X X = (χ : ℂ) • Intertwiner.id (X.tensor X)) := rfl

/-- A covariant 1-cocycle `X` is simple if `ε(X, X) = χ · 1_{X ⊗ X}` for some `χ ∈ {1, -1}`. -/
def CovariantCocycle.IsSimple (X : CovariantCocycle net) : Prop :=
  ∃ χ : ℤ, X.IsSimpleWith χ

theorem CovariantCocycle.isSimple_def (X : CovariantCocycle net) :
    X.IsSimple = ∃ χ : ℤ, X.IsSimpleWith χ := rfl

/-- The identity cocycle `unitCocycle net` is simple with Bose sign `χ = 1`. -/
theorem unitCocycle_isSimpleWith : (unitCocycle net).IsSimpleWith 1 :=
  ⟨Or.inl rfl, Intertwiner.ext (funext fun a => by simp)⟩

/-- The identity cocycle `unitCocycle net` is simple. -/
theorem unitCocycle_isSimple : (unitCocycle net).IsSimple := ⟨1, unitCocycle_isSimpleWith⟩

namespace CovariantCocycle

theorem IsSimpleWith.sign {X : CovariantCocycle net} {χ : ℤ} (hX : X.IsSimpleWith χ) :
    χ = 1 ∨ χ = -1 := hX.1
theorem IsSimpleWith.braiding_eq {X : CovariantCocycle net} {χ : ℤ} (hX : X.IsSimpleWith χ) :
    braiding X X = (χ : ℂ) • Intertwiner.id (X.tensor X) := hX.2
theorem IsSimpleWith.isSimple {X : CovariantCocycle net} {χ : ℤ} (hX : X.IsSimpleWith χ) :
    X.IsSimple := ⟨χ, hX⟩

theorem IsSimpleWith.braidOp_eq {X : CovariantCocycle net} {χ : ℤ}
    (hX : X.IsSimpleWith χ) (a : K) : braidOp X X a = (χ : ℂ) • 1 := by
  simpa only [braiding_app, Intertwiner.smul_app, Intertwiner.id_app] using
    congrArg (fun t => t.app a) hX.2

/-- `IsSimpleWith χ` is preserved under unitary isomorphism in `Z^1_c(\mathcal{A}_K)`. -/
theorem IsSimpleWith.of_unitaryIso {X Y : CovariantCocycle net} {χ : ℤ}
    (u : (covariantCocycleCStarCategory net).UnitaryIso X Y) (hX : X.IsSimpleWith χ) :
    Y.IsSimpleWith χ := by
  refine ⟨hX.1, ?_⟩
  let uh : Intertwiner X Y := u.hom
  have huY : uh.comp uh.star = Intertwiner.id Y := u.hom_comp_starHom
  have hunit : (uh.tensor uh).comp (uh.star.tensor uh.star) = Intertwiner.id (Y.tensor Y) := by
    rw [← Intertwiner.tensor_comp, huY, Intertwiner.tensor_id]
  calc braiding Y Y
      = ((braiding Y Y).comp (uh.tensor uh)).comp (uh.star.tensor uh.star) := by
          rw [Intertwiner.comp_assoc, hunit, Intertwiner.comp_id]
    _ = ((uh.tensor uh).comp (braiding X X)).comp (uh.star.tensor uh.star) := by
          rw [← braiding_naturality uh uh]
    _ = (χ : ℂ) • Intertwiner.id (Y.tensor Y) := by
          rw [hX.2, Intertwiner.comp_smul, Intertwiner.comp_id, Intertwiner.smul_comp, hunit]

/-- `IsSimple` is preserved under unitary isomorphism in `Z^1_c(\mathcal{A}_K)`. -/
theorem IsSimple.of_unitaryIso {X Y : CovariantCocycle net}
    (u : (covariantCocycleCStarCategory net).UnitaryIso X Y) (hX : X.IsSimple) :
    Y.IsSimple :=
  let ⟨χ, hXχ⟩ := hX; ⟨χ, hXχ.of_unitaryIso u⟩

/-- Left-endpoint transport relation for a simple cocycle: for `o ⊥ o'` and any path
`p : o → o'`, `evalRhoAt X X o p = χ • X.evalPath p`. -/
theorem IsSimpleWith.evalRhoAt_left {X : CovariantCocycle net} {χ : ℤ}
    (hX : X.IsSimpleWith χ) {o o' : K} (hperp : CausalPoset.perp o o')
    (p : CausalPath K o o') : X.evalRhoAt X o p = (χ : ℂ) • X.evalPath p := by
  let q : CausalPath K o o := CausalPath.single (Simplex1.degen o)
  have hbraid : (χ : ℂ) • (1 : H →L[ℂ] H) = star (X.evalPath p) * X.evalRhoAt X o p := by
    rw [← hX.braidOp_eq o, braidOp_eq_of_perp X X hperp q p,
      X.crossPath_degen_right X p q, X.crossPath_degen_left X q p]
  calc X.evalRhoAt X o p
      = X.evalPath p * (star (X.evalPath p) * X.evalRhoAt X o p) := by
          rw [← mul_assoc, X.evalPath_mul_star, one_mul]
    _ = (χ : ℂ) • X.evalPath p := by rw [← hbraid, mul_smul_comm, mul_one]

/-- Right-endpoint transport relation for a simple cocycle: for `o ⊥ o'` and any path
`p : o → o'`, `evalRhoAt X X o' p = χ • X.evalPath p`. -/
theorem IsSimpleWith.evalRhoAt_right {X : CovariantCocycle net} {χ : ℤ}
    (hX : X.IsSimpleWith χ) {o o' : K} (hperp : CausalPoset.perp o o')
    (p : CausalPath K o o') : X.evalRhoAt X o' p = (χ : ℂ) • X.evalPath p := by
  have hrev := hX.evalRhoAt_left (CausalPoset.perp_symm hperp) p.rev
  rw [X.evalRhoAt_rev, X.evalPath_rev] at hrev
  simpa only [star_star, star_smul, star_intCast] using congrArg star hrev

/-- Left-endpoint transporter-conjugation relation for a simple cocycle along a path `p : o → o'`
in the causal complement of `a` (`o ⊥ o'`). -/
theorem IsSimpleWith.conj_transporter_evalPath_left {X : CovariantCocycle net} {χ : ℤ}
    (hX : X.IsSimpleWith χ) {a o o' : K} (hperp : CausalPoset.perp o o')
    {p : CausalPath K o o'} (hp : p.InSet { x | CausalPoset.perp a x }) :
    X.transporter a o * X.evalPath p * star (X.transporter a o) = (χ : ℂ) • X.evalPath p := by
  rw [← evalRhoAt_eq_conj_transporter_of_inSet_perp X X hp, hX.evalRhoAt_left hperp p]

/-- Right-endpoint transporter-conjugation relation for a simple cocycle along a path `p : o → o'`
in the causal complement of `a` (`o ⊥ o'`). -/
theorem IsSimpleWith.conj_transporter_evalPath_right {X : CovariantCocycle net} {χ : ℤ}
    (hX : X.IsSimpleWith χ) {a o o' : K} (hperp : CausalPoset.perp o o')
    {p : CausalPath K o o'} (hp : p.InSet { x | CausalPoset.perp a x }) :
    X.transporter a o' * X.evalPath p * star (X.transporter a o') = (χ : ℂ) • X.evalPath p := by
  rw [← evalRhoAt_eq_conj_transporter_of_inSet_perp X X hp, hX.evalRhoAt_right hperp p]

/-- Localized morphism form at `o` for a path `p : o → o'` (`o ⊥ o'`) contained in `↓s`. -/
theorem IsSimpleWith.rhoAt_evalPath_left {X : CovariantCocycle net} {χ : ℤ}
    (hX : X.IsSimpleWith χ) {s o o' : K} (hperp : CausalPoset.perp o o')
    {p : CausalPath K o o'} (hp : p.InSet { x | x ≤ s }) :
    X.rhoAt o s (X.evalPath p) = (χ : ℂ) • X.evalPath p :=
  hX.conj_transporter_evalPath_left hperp
    (CausalPath.inSet_mono (fun _ hx => CausalPoset.perp_right_mono (perp_perpWitness s) hx) hp)

/-- Localized morphism form at `o'` for a path `p : o → o'` (`o ⊥ o'`) contained in `↓s`. -/
theorem IsSimpleWith.rhoAt_evalPath_right {X : CovariantCocycle net} {χ : ℤ}
    (hX : X.IsSimpleWith χ) {s o o' : K} (hperp : CausalPoset.perp o o')
    {p : CausalPath K o o'} (hp : p.InSet { x | x ≤ s }) :
    X.rhoAt o' s (X.evalPath p) = (χ : ℂ) • X.evalPath p :=
  hX.conj_transporter_evalPath_right hperp
    (CausalPath.inSet_mono (fun _ hx => CausalPoset.perp_right_mono (perp_perpWitness s) hx) hp)

end CovariantCocycle
end SimpleCocycles

/-! ### Conjugate Roberts 1-cocycle `\bar X_b` -/

namespace CovariantCocycle

section SimpleConjRoberts
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Conjugate Roberts 1-cocycle `\bar X_b := X_{p_{a, ∂₀ b}} X_{p_{∂₁ b, a}}` evaluated at the
canonical witness `a = perpWitness |b| ⊥ |b|`. -/
noncomputable def simpleConjRoberts (X : CovariantCocycle net) (b : Simplex1 K) : H →L[ℂ] H :=
  X.transporter b.d0 (perpWitness b.supp) * X.transporter (perpWitness b.supp) b.d1

theorem simpleConjRoberts_def (X : CovariantCocycle net) (b : Simplex1 K) :
    X.simpleConjRoberts b =
      X.transporter b.d0 (perpWitness b.supp) * X.transporter (perpWitness b.supp) b.d1 := rfl
@[simp] theorem simpleConjRoberts_mem_unitary (X : CovariantCocycle net) (b : Simplex1 K) :
    X.simpleConjRoberts b ∈ unitary (H →L[ℂ] H) :=
  mul_mem (X.transporter_mem_unitary _ _) (X.transporter_mem_unitary _ _)
theorem star_simpleConjRoberts_mul_self (X : CovariantCocycle net) (b : Simplex1 K) :
    star (X.simpleConjRoberts b) * X.simpleConjRoberts b = 1 :=
  Unitary.coe_star_mul_self ⟨_, X.simpleConjRoberts_mem_unitary b⟩
theorem simpleConjRoberts_mul_star_self (X : CovariantCocycle net) (b : Simplex1 K) :
    X.simpleConjRoberts b * star (X.simpleConjRoberts b) = 1 :=
  Unitary.coe_mul_star_self ⟨_, X.simpleConjRoberts_mem_unitary b⟩
theorem simpleConjRoberts_mem_globalCStar (X : CovariantCocycle net) (b : Simplex1 K) :
    X.simpleConjRoberts b ∈ net.globalCStar :=
  mul_mem (X.transporter_mem_globalCStar _ _) (X.transporter_mem_globalCStar _ _)
theorem simpleConjRoberts_mem_globalVN (X : CovariantCocycle net) (b : Simplex1 K) :
    X.simpleConjRoberts b ∈ net.globalVN :=
  net.mem_globalVN_of_mem_globalCStar (X.simpleConjRoberts_mem_globalCStar b)
@[simp] theorem simpleConjRoberts_eq_one_of_isDegenerate (X : CovariantCocycle net)
    {b : Simplex1 K} (hb : b.IsDegenerate) : X.simpleConjRoberts b = 1 := by
  rw [simpleConjRoberts_def, hb, X.transporter_comp, X.transporter_self]
@[simp] theorem star_simpleConjRoberts (X : CovariantCocycle net) (b : Simplex1 K) :
    star (X.simpleConjRoberts b) = X.simpleConjRoberts b.rev := by
  simp [simpleConjRoberts_def, star_mul]

/-- Applying `X.rhoAt b.d1 b.supp` to `X.simpleConjRoberts b` recovers `star (X.roberts b)`. -/
theorem rhoAt_simpleConjRoberts (X : CovariantCocycle net) (b : Simplex1 K) :
    X.rhoAt b.d1 b.supp (X.simpleConjRoberts b) = star (X.roberts b) := by
  rw [rhoAt_def, simpleConjRoberts_def]
  calc X.transporter (perpWitness b.supp) b.d1 *
        (X.transporter b.d0 (perpWitness b.supp) * X.transporter (perpWitness b.supp) b.d1) *
          star (X.transporter (perpWitness b.supp) b.d1)
      = (X.transporter (perpWitness b.supp) b.d1 * X.transporter b.d0 (perpWitness b.supp)) *
          (X.transporter (perpWitness b.supp) b.d1 *
            star (X.transporter (perpWitness b.supp) b.d1)) := by simp only [mul_assoc]
    _ = X.transporter b.d0 b.d1 := by rw [X.transporter_comp, X.transporter_mul_star, mul_one]
    _ = star (X.roberts b) := by rw [← X.star_transporter, X.transporter_single]

private theorem evalRhoAt_eq_evalPath_of_inSet_perp (X Y : CovariantCocycle net) {o : K} :
    ∀ {a₂ o₂ : K} {q : CausalPath K a₂ o₂},
      q.InSet { x | CausalPoset.perp x o } → X.evalRhoAt Y o q = Y.evalPath q
  | _, _, .single d, hq => X.rhoAt_eq_self_of_perp hq (Y.roberts_mem_alg d)
  | _, _, .step d _, hq => by
    rw [evalRhoAt_step, evalPath_step, X.rhoAt_eq_self_of_perp hq.1 (Y.roberts_mem_alg d),
      evalRhoAt_eq_evalPath_of_inSet_perp X Y hq.2]

private theorem simpleConjRoberts_aux_perp {X : CovariantCocycle net} {χ : ℤ}
    (hX : X.IsSimpleWith χ) (b : Simplex1 K) {a a' : K}
    (ha : CausalPoset.perp a b.supp) (ha' : CausalPoset.perp a' b.supp)
    (haa' : CausalPoset.perp a a') :
    X.transporter b.d0 a * X.transporter a b.d1 =
      X.transporter b.d0 a' * X.transporter a' b.d1 := by
  obtain ⟨p, hp⟩ := CausalPoset.k6_complement b.supp a a' ha ha'
  have hp0 : p.InSet { x | CausalPoset.perp x b.d0 } :=
    CausalPath.inSet_mono (fun _ hx => CausalPoset.perp_right_mono hx b.d0_le) hp
  have hp1 : p.InSet { x | CausalPoset.perp x b.d1 } :=
    CausalPath.inSet_mono (fun _ hx => CausalPoset.perp_right_mono hx b.d1_le) hp
  have ht0 : X.transporter b.d0 a = star (X.evalPath p) * X.transporter b.d0 a' := by
    rw [X.evalPath_eq_transporter p, X.star_transporter, X.transporter_comp]
  have ht1 : X.transporter a b.d1 = X.transporter a' b.d1 * X.evalPath p := by
    rw [X.evalPath_eq_transporter p, X.transporter_comp]
  have heval : X.evalPath p = (χ : ℂ) • X.evalRhoAt X a' p := by
    rw [hX.evalRhoAt_right haa' p, smul_smul_of_sign hX.1]
  have heval_star : star (X.evalPath p) = (χ : ℂ) • X.evalRhoAt X a' p.rev := by
    rw [X.evalRhoAt_rev, heval, star_smul, star_intCast]
  calc X.transporter b.d0 a * X.transporter a b.d1
      = ((χ : ℂ) • X.evalRhoAt X a' p.rev * X.transporter b.d0 a') *
          (X.transporter a' b.d1 * ((χ : ℂ) • X.evalRhoAt X a' p)) := by
          rw [ht0, ht1, heval_star, heval]
    _ = ((χ : ℂ) * (χ : ℂ)) •
          ((X.evalRhoAt X a' p.rev * X.transporter b.d0 a') *
            (X.transporter a' b.d1 * X.evalRhoAt X a' p)) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = (X.transporter b.d0 a' * X.evalRhoAt X b.d0 p.rev) *
          (X.evalRhoAt X b.d1 p * X.transporter a' b.d1) := by
          rw [intCast_mul_self_of_sign hX.1, one_smul,
            ← X.transporter_mul_evalRhoAt X b.d0 a' p.rev,
            X.transporter_mul_evalRhoAt X a' b.d1 p]
    _ = X.transporter b.d0 a' * (star (X.evalPath p) * X.evalPath p) *
          X.transporter a' b.d1 := by
          rw [X.evalRhoAt_rev, evalRhoAt_eq_evalPath_of_inSet_perp X X hp0,
            evalRhoAt_eq_evalPath_of_inSet_perp X X hp1]; simp only [mul_assoc]
    _ = X.transporter b.d0 a' * X.transporter a' b.d1 := by rw [X.star_evalPath_mul, mul_one]

private theorem simpleConjRoberts_aux_step {X : CovariantCocycle net} {χ : ℤ}
    (hX : X.IsSimpleWith χ) (b : Simplex1 K) {d : Simplex1 K}
    (hd : CausalPoset.perp d.supp b.supp) :
    X.transporter b.d0 d.d1 * X.transporter d.d1 b.d1 =
      X.transporter b.d0 d.d0 * X.transporter d.d0 b.d1 := by
  obtain ⟨o, hod, hob⟩ := (CausalPoset.k4 d.supp b.supp).1 hd
  exact (simpleConjRoberts_aux_perp hX b (CausalPoset.k2 hd d.d1_le) hob
    (CausalPoset.perp_symm (CausalPoset.perp_right_mono hod d.d1_le))).trans
    (simpleConjRoberts_aux_perp hX b hob (CausalPoset.k2 hd d.d0_le)
      (CausalPoset.perp_right_mono hod d.d0_le))

private theorem simpleConjRoberts_aux_path {X : CovariantCocycle net} {χ : ℤ}
    (hX : X.IsSimpleWith χ) (b : Simplex1 K) :
    ∀ {a a' : K} {q : CausalPath K a a'},
      q.InSet { x | CausalPoset.perp x b.supp } →
      X.transporter b.d0 a * X.transporter a b.d1 =
        X.transporter b.d0 a' * X.transporter a' b.d1
  | _, _, .single _, hq => simpleConjRoberts_aux_step hX b hq
  | _, _, .step _ _, hq =>
    (simpleConjRoberts_aux_path hX b hq.2).trans (simpleConjRoberts_aux_step hX b hq.1)

/-- Independence of `\bar X_b = X_{p_{a, ∂₀ b}} X_{p_{∂₁ b, a}}` from the choice of `a ⊥ |b|`
for any simple covariant 1-cocycle `X`. -/
theorem simpleConjRoberts_eq_of_perp {X : CovariantCocycle net} (hX : X.IsSimple)
    {b : Simplex1 K} {a : K} (ha : CausalPoset.perp a b.supp) :
    X.simpleConjRoberts b = X.transporter b.d0 a * X.transporter a b.d1 := by
  obtain ⟨χ, hXχ⟩ := hX
  obtain ⟨q, hq⟩ := CausalPoset.k6_complement b.supp (perpWitness b.supp) a
    (perp_perpWitness b.supp) ha
  exact simpleConjRoberts_aux_path hXχ b hq

alias IsSimple.simpleConjRoberts_eq_of_perp := simpleConjRoberts_eq_of_perp

/-- Local algebra membership `\bar X_b ∈ 𝒜(|b|)` for a simple covariant 1-cocycle `X`. -/
theorem simpleConjRoberts_mem_alg {X : CovariantCocycle net} (hX : X.IsSimple)
    (b : Simplex1 K) : X.simpleConjRoberts b ∈ net.alg b.supp := by
  refine net.mem_alg_of_commute_perp (X.simpleConjRoberts_mem_globalVN b) fun d hd A hA => ?_
  obtain ⟨a, had, hab⟩ := (CausalPoset.k4 d b.supp).1 hd
  obtain ⟨p₁, hp₁⟩ := CausalPoset.k6_complement d b.d0 a
    (CausalPoset.perp_symm (CausalPoset.perp_right_mono hd b.d0_le)) had
  obtain ⟨p₂, hp₂⟩ := CausalPoset.k6_complement d a b.d1 had
    (CausalPoset.perp_symm (CausalPoset.perp_right_mono hd b.d1_le))
  rw [X.simpleConjRoberts_eq_of_perp hX hab, ← X.evalPath_eq_transporter p₁,
    ← X.evalPath_eq_transporter p₂, mul_assoc, X.commute_of_inSet_perp hp₂ hA,
    ← mul_assoc, X.commute_of_inSet_perp hp₁ hA, mul_assoc]

alias IsSimple.simpleConjRoberts_mem_alg := simpleConjRoberts_mem_alg

/-- Roberts 1-cocycle identity `\bar X_{∂₀ c} \bar X_{∂₂ c} = \bar X_{∂₁ c}` for a simple
covariant 1-cocycle `X`. -/
theorem simpleConjRoberts_cocycle {X : CovariantCocycle net} (hX : X.IsSimple)
    (c : Simplex2 K) :
    X.simpleConjRoberts c.d0 * X.simpleConjRoberts c.d2 = X.simpleConjRoberts c.d1 := by
  let a : K := perpWitness c.supp
  have hac : CausalPoset.perp a c.supp := perp_perpWitness c.supp
  rw [X.simpleConjRoberts_eq_of_perp hX (CausalPoset.perp_right_mono hac c.d0_le),
    X.simpleConjRoberts_eq_of_perp hX (CausalPoset.perp_right_mono hac c.d2_le),
    X.simpleConjRoberts_eq_of_perp hX (CausalPoset.perp_right_mono hac c.d1_le),
    c.d0_d0, c.d1_d0, ← c.d1_d1]
  calc (X.transporter c.d1.d0 a * X.transporter a c.d2.d0) *
        (X.transporter c.d2.d0 a * X.transporter a c.d1.d1)
      = X.transporter c.d1.d0 a * (X.transporter a c.d2.d0 * X.transporter c.d2.d0 a) *
          X.transporter a c.d1.d1 := by simp only [mul_assoc]
    _ = X.transporter c.d1.d0 a * X.transporter a c.d1.d1 := by
          rw [X.transporter_comp, X.transporter_self, mul_one]

alias IsSimple.simpleConjRoberts_cocycle := simpleConjRoberts_cocycle

end SimpleConjRoberts

/-! ### Inverse localized net morphism `\bar ρ` and `Lemma con:2a` -/

section SimpleConjRhoAt
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Path evaluation `\bar X_p` of `simpleConjRoberts` along a simplicial path `p : a → o`. -/
noncomputable def simpleConjEvalPath (X : CovariantCocycle net) :
    {a o : K} → CausalPath K a o → (H →L[ℂ] H)
  | _, _, .single b => X.simpleConjRoberts b
  | _, _, .step b p => X.simpleConjRoberts b * X.simpleConjEvalPath p

@[simp] theorem simpleConjEvalPath_single (X : CovariantCocycle net) (b : Simplex1 K) :
    X.simpleConjEvalPath (.single b) = X.simpleConjRoberts b := rfl
@[simp] theorem simpleConjEvalPath_step (X : CovariantCocycle net) {a : K} (b : Simplex1 K)
    (p : CausalPath K a b.d1) :
    X.simpleConjEvalPath (.step b p) = X.simpleConjRoberts b * X.simpleConjEvalPath p := rfl
@[simp] theorem simpleConjEvalPath_cast (X : CovariantCocycle net) {a a' o o' : K}
    (ha : a = a') (ho : o = o') (p : CausalPath K a o) :
    X.simpleConjEvalPath (p.cast ha ho) = X.simpleConjEvalPath p := by subst ha ho; rfl
@[simp] theorem simpleConjEvalPath_comp (X : CovariantCocycle net) {a o o' : K}
    (q : CausalPath K o o') (p : CausalPath K a o) :
    X.simpleConjEvalPath (q.comp p) = X.simpleConjEvalPath q * X.simpleConjEvalPath p := by
  induction q with
  | single _ => rfl
  | step _ _ ih =>
    rw [CausalPath.comp_step, simpleConjEvalPath_step, simpleConjEvalPath_step, ih, mul_assoc]
@[simp] theorem simpleConjEvalPath_mem_unitary (X : CovariantCocycle net) {a o : K}
    (p : CausalPath K a o) : X.simpleConjEvalPath p ∈ unitary (H →L[ℂ] H) := by
  induction p with
  | single b => exact X.simpleConjRoberts_mem_unitary b
  | step b _ ih => exact mul_mem (X.simpleConjRoberts_mem_unitary b) ih
theorem star_simpleConjEvalPath_mul (X : CovariantCocycle net) {a o : K}
    (p : CausalPath K a o) : star (X.simpleConjEvalPath p) * X.simpleConjEvalPath p = 1 :=
  Unitary.coe_star_mul_self ⟨_, X.simpleConjEvalPath_mem_unitary p⟩
theorem simpleConjEvalPath_mul_star (X : CovariantCocycle net) {a o : K}
    (p : CausalPath K a o) : X.simpleConjEvalPath p * star (X.simpleConjEvalPath p) = 1 :=
  Unitary.coe_mul_star_self ⟨_, X.simpleConjEvalPath_mem_unitary p⟩
theorem simpleConjEvalPath_mem_globalCStar (X : CovariantCocycle net) {a o : K}
    (p : CausalPath K a o) : X.simpleConjEvalPath p ∈ net.globalCStar := by
  induction p with
  | single b => exact X.simpleConjRoberts_mem_globalCStar b
  | step b _ ih => exact mul_mem (X.simpleConjRoberts_mem_globalCStar b) ih
theorem simpleConjEvalPath_mem_globalVN (X : CovariantCocycle net) {a o : K}
    (p : CausalPath K a o) : X.simpleConjEvalPath p ∈ net.globalVN :=
  net.mem_globalVN_of_mem_globalCStar (X.simpleConjEvalPath_mem_globalCStar p)

/-- Telescoping evaluation `\bar X_p = X_{p_{a, o'}} X_{p_{o, a}}` for any path `p : o → o'`
in the causal complement of `a`. -/
theorem simpleConjEvalPath_eq_of_inSet_perp {X : CovariantCocycle net} (hX : X.IsSimple)
    {a : K} : ∀ {o o' : K} {p : CausalPath K o o'},
      p.InSet { x | CausalPoset.perp a x } →
      X.simpleConjEvalPath p = X.transporter o' a * X.transporter a o
  | _, _, .single b, hp => X.simpleConjRoberts_eq_of_perp hX hp
  | o, _, .step b _, hp => by
    rw [simpleConjEvalPath_step, X.simpleConjRoberts_eq_of_perp hX hp.1,
      simpleConjEvalPath_eq_of_inSet_perp hX hp.2]
    calc (X.transporter b.d0 a * X.transporter a b.d1) *
          (X.transporter b.d1 a * X.transporter a o)
        = X.transporter b.d0 a * (X.transporter a b.d1 * X.transporter b.d1 a) *
            X.transporter a o := by simp only [mul_assoc]
      _ = X.transporter b.d0 a * X.transporter a o := by
            rw [X.transporter_comp, X.transporter_self, mul_one]

theorem simpleConjEvalPath_commute_of_inSet_perp {X : CovariantCocycle net} (hX : X.IsSimple)
    {c a o : K} {p : CausalPath K a o} (hp : p.InSet { x | CausalPoset.perp x c })
    {A : H →L[ℂ] H} (hA : A ∈ net.alg c) :
    X.simpleConjEvalPath p * A = A * X.simpleConjEvalPath p := by
  induction p with
  | single b => exact net.causality_comm hp (X.simpleConjRoberts_mem_alg hX b) hA
  | step b _ ih =>
    rw [simpleConjEvalPath_step, mul_assoc, ih hp.2, ← mul_assoc,
      net.causality_comm hp.1 (X.simpleConjRoberts_mem_alg hX b) hA, mul_assoc]

theorem simpleConjEvalPath_pairPath {X : CovariantCocycle net} (hX : X.IsSimple)
    (c : Simplex2 K) : X.simpleConjEvalPath c.pairPath = X.simpleConjRoberts c.d1 := by
  change X.simpleConjEvalPath ((CausalPath.step c.d0
    ((CausalPath.single c.d2).cast rfl c.d1_d0.symm)).cast c.d1_d1.symm c.d0_d0) = _
  rw [simpleConjEvalPath_cast, simpleConjEvalPath_step, simpleConjEvalPath_cast,
    simpleConjEvalPath_single]
  exact X.simpleConjRoberts_cocycle hX c

theorem simpleConjEvalPath_eq_of_elemDeform {X : CovariantCocycle net} (hX : X.IsSimple)
    {a o : K} {p q : CausalPath K a o} (h : CausalPath.ElemDeform p q) :
    X.simpleConjEvalPath p = X.simpleConjEvalPath q := by
  induction h with
  | single_expand c => exact (X.simpleConjEvalPath_pairPath hX c).symm
  | single_contract c => exact X.simpleConjEvalPath_pairPath hX c
  | step_expand c _ =>
    rw [simpleConjEvalPath_step, simpleConjEvalPath_comp, X.simpleConjEvalPath_pairPath hX c]
  | step_contract c _ =>
    rw [simpleConjEvalPath_comp, X.simpleConjEvalPath_pairPath hX c, simpleConjEvalPath_step]
  | step_tail _ _ ih => rw [simpleConjEvalPath_step, simpleConjEvalPath_step, ih]

theorem simpleConjEvalPath_eq_of_homotopic {X : CovariantCocycle net} (hX : X.IsSimple)
    {a o : K} {p q : CausalPath K a o} (h : CausalPath.Homotopic p q) :
    X.simpleConjEvalPath p = X.simpleConjEvalPath q :=
  Relation.EqvGen.rec (motive := fun x y _ => X.simpleConjEvalPath x = X.simpleConjEvalPath y)
    (fun _ _ h => X.simpleConjEvalPath_eq_of_elemDeform hX h) (fun _ => rfl)
    (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ => Eq.trans)
    ((CausalPath.homotopic_def p q).mp h)

theorem simpleConjEvalPath_eq_of_endpoints {X : CovariantCocycle net} (hX : X.IsSimple)
    {a o : K} (p q : CausalPath K a o) :
    X.simpleConjEvalPath p = X.simpleConjEvalPath q :=
  X.simpleConjEvalPath_eq_of_homotopic hX (CausalPoset.k7 p q)

/-- Canonical charge transporter `\bar X(a → o)` associated with `simpleConjRoberts`. -/
noncomputable def simpleConjTransporter (X : CovariantCocycle net) (a o : K) : H →L[ℂ] H :=
  X.simpleConjEvalPath (CausalPoset.k6_total a o).some

theorem simpleConjTransporter_def (X : CovariantCocycle net) (a o : K) :
    X.simpleConjTransporter a o = X.simpleConjEvalPath (CausalPoset.k6_total a o).some := rfl
@[simp] theorem simpleConjTransporter_mem_unitary (X : CovariantCocycle net) (a o : K) :
    X.simpleConjTransporter a o ∈ unitary (H →L[ℂ] H) := X.simpleConjEvalPath_mem_unitary _
theorem star_simpleConjTransporter_mul (X : CovariantCocycle net) (a o : K) :
    star (X.simpleConjTransporter a o) * X.simpleConjTransporter a o = 1 :=
  X.star_simpleConjEvalPath_mul _
theorem simpleConjTransporter_mul_star (X : CovariantCocycle net) (a o : K) :
    X.simpleConjTransporter a o * star (X.simpleConjTransporter a o) = 1 :=
  X.simpleConjEvalPath_mul_star _
theorem simpleConjTransporter_mem_globalCStar (X : CovariantCocycle net) (a o : K) :
    X.simpleConjTransporter a o ∈ net.globalCStar := X.simpleConjEvalPath_mem_globalCStar _
theorem simpleConjTransporter_mem_globalVN (X : CovariantCocycle net) (a o : K) :
    X.simpleConjTransporter a o ∈ net.globalVN := X.simpleConjEvalPath_mem_globalVN _
theorem simpleConjEvalPath_eq_simpleConjTransporter {X : CovariantCocycle net}
    (hX : X.IsSimple) {a o : K} (p : CausalPath K a o) :
    X.simpleConjEvalPath p = X.simpleConjTransporter a o :=
  X.simpleConjEvalPath_eq_of_endpoints hX p _
theorem simpleConjTransporter_single {X : CovariantCocycle net} (hX : X.IsSimple)
    (b : Simplex1 K) : X.simpleConjTransporter b.d1 b.d0 = X.simpleConjRoberts b :=
  (X.simpleConjEvalPath_eq_simpleConjTransporter hX (.single b)).symm
theorem simpleConjTransporter_self {X : CovariantCocycle net} (hX : X.IsSimple) (o : K) :
    X.simpleConjTransporter o o = 1 :=
  (X.simpleConjEvalPath_eq_simpleConjTransporter hX
    (CausalPath.single (Simplex1.degen o))).symm.trans
    (X.simpleConjRoberts_eq_one_of_isDegenerate (Simplex1.isDegenerate_degen o))

theorem simpleConjTransporter_comp {X : CovariantCocycle net} (hX : X.IsSimple)
    (a o' o : K) :
    X.simpleConjTransporter o' o * X.simpleConjTransporter a o' =
      X.simpleConjTransporter a o := by
  let p := (CausalPoset.k6_total a o').some; let q := (CausalPoset.k6_total o' o).some
  rw [← X.simpleConjEvalPath_eq_simpleConjTransporter hX p,
    ← X.simpleConjEvalPath_eq_simpleConjTransporter hX q, ← simpleConjEvalPath_comp,
    X.simpleConjEvalPath_eq_simpleConjTransporter hX (q.comp p)]

theorem star_simpleConjTransporter {X : CovariantCocycle net} (hX : X.IsSimple)
    (a o : K) : star (X.simpleConjTransporter a o) = X.simpleConjTransporter o a := by
  have hloop : X.simpleConjTransporter o a * X.simpleConjTransporter a o = 1 := by
    rw [X.simpleConjTransporter_comp hX a o a, X.simpleConjTransporter_self hX]
  calc star (X.simpleConjTransporter a o)
      = (X.simpleConjTransporter o a * X.simpleConjTransporter a o) *
          star (X.simpleConjTransporter a o) := by rw [hloop, one_mul]
    _ = X.simpleConjTransporter o a := by
          rw [mul_assoc, X.simpleConjTransporter_mul_star, mul_one]

/-- When `a ⊥ o` and `a ⊥ o'`, `\bar X(o → o') = X(o' → a) X(a → o)`. -/
theorem simpleConjTransporter_eq_of_perp {X : CovariantCocycle net} (hX : X.IsSimple)
    {a o o' : K} (ho : CausalPoset.perp a o) (ho' : CausalPoset.perp a o') :
    X.simpleConjTransporter o o' = X.transporter o' a * X.transporter a o := by
  obtain ⟨p, hp⟩ := CausalPoset.k6_complement a o o'
    (CausalPoset.perp_symm ho) (CausalPoset.perp_symm ho')
  rw [← X.simpleConjEvalPath_eq_simpleConjTransporter hX p,
    X.simpleConjEvalPath_eq_of_inSet_perp hX
      (CausalPath.inSet_mono (fun _ hx => CausalPoset.perp_symm hx) hp)]

/-- Localized net morphism `\bar ρ^(o)_s(A) := \bar X(s~ → o) A \bar X(s~ → o)^*` associated with
`simpleConjRoberts`. -/
noncomputable def simpleConjRhoAt (X : CovariantCocycle net) (o s : K) (A : H →L[ℂ] H) :
    H →L[ℂ] H :=
  X.simpleConjTransporter (perpWitness s) o * A *
    star (X.simpleConjTransporter (perpWitness s) o)

theorem simpleConjRhoAt_def (X : CovariantCocycle net) (o s : K) (A : H →L[ℂ] H) :
    X.simpleConjRhoAt o s A =
      X.simpleConjTransporter (perpWitness s) o * A *
        star (X.simpleConjTransporter (perpWitness s) o) := rfl

/-- `X.simpleConjRhoAt o s` bundled as a unital `⋆`-algebra automorphism of `B(H)`. -/
noncomputable def simpleConjRhoAtStarAlgEquiv (X : CovariantCocycle net) (o s : K) :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H) :=
  Unitary.conjStarAlgAut ℂ (H →L[ℂ] H)
    ⟨X.simpleConjTransporter (perpWitness s) o, X.simpleConjTransporter_mem_unitary _ _⟩

/-- `X.simpleConjRhoAt o s` bundled as a unital `⋆`-algebra endomorphism of `B(H)`. -/
noncomputable def simpleConjRhoAtStarAlgHom (X : CovariantCocycle net) (o s : K) :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (X.simpleConjRhoAtStarAlgEquiv o s).toStarAlgHom

@[simp] theorem simpleConjRhoAtStarAlgEquiv_apply (X : CovariantCocycle net) (o s : K)
    (A : H →L[ℂ] H) : X.simpleConjRhoAtStarAlgEquiv o s A = X.simpleConjRhoAt o s A := rfl
@[simp] theorem simpleConjRhoAtStarAlgHom_apply (X : CovariantCocycle net) (o s : K)
    (A : H →L[ℂ] H) : X.simpleConjRhoAtStarAlgHom o s A = X.simpleConjRhoAt o s A := rfl
@[simp] theorem simpleConjRhoAt_zero (X : CovariantCocycle net) (o s : K) :
    X.simpleConjRhoAt o s 0 = 0 := map_zero (X.simpleConjRhoAtStarAlgEquiv o s)
@[simp] theorem simpleConjRhoAt_one (X : CovariantCocycle net) (o s : K) :
    X.simpleConjRhoAt o s 1 = 1 := map_one (X.simpleConjRhoAtStarAlgEquiv o s)
@[simp] theorem simpleConjRhoAt_add (X : CovariantCocycle net) (o s : K) (A B : H →L[ℂ] H) :
    X.simpleConjRhoAt o s (A + B) = X.simpleConjRhoAt o s A + X.simpleConjRhoAt o s B :=
  map_add (X.simpleConjRhoAtStarAlgEquiv o s) A B
@[simp] theorem simpleConjRhoAt_neg (X : CovariantCocycle net) (o s : K) (A : H →L[ℂ] H) :
    X.simpleConjRhoAt o s (-A) = -X.simpleConjRhoAt o s A :=
  map_neg (X.simpleConjRhoAtStarAlgEquiv o s) A
@[simp] theorem simpleConjRhoAt_sub (X : CovariantCocycle net) (o s : K) (A B : H →L[ℂ] H) :
    X.simpleConjRhoAt o s (A - B) = X.simpleConjRhoAt o s A - X.simpleConjRhoAt o s B :=
  map_sub (X.simpleConjRhoAtStarAlgEquiv o s) A B
@[simp] theorem simpleConjRhoAt_smul (X : CovariantCocycle net) (o s : K) (c : ℂ)
    (A : H →L[ℂ] H) : X.simpleConjRhoAt o s (c • A) = c • X.simpleConjRhoAt o s A :=
  map_smul (X.simpleConjRhoAtStarAlgEquiv o s) c A
@[simp] theorem simpleConjRhoAt_mul (X : CovariantCocycle net) (o s : K) (A B : H →L[ℂ] H) :
    X.simpleConjRhoAt o s (A * B) = X.simpleConjRhoAt o s A * X.simpleConjRhoAt o s B :=
  map_mul (X.simpleConjRhoAtStarAlgEquiv o s) A B
@[simp] theorem simpleConjRhoAt_star (X : CovariantCocycle net) (o s : K) (A : H →L[ℂ] H) :
    X.simpleConjRhoAt o s (star A) = star (X.simpleConjRhoAt o s A) :=
  map_star (X.simpleConjRhoAtStarAlgEquiv o s) A
theorem simpleConjRhoAt_injective (X : CovariantCocycle net) (o s : K) :
    Function.Injective (X.simpleConjRhoAt o s) :=
  (X.simpleConjRhoAtStarAlgEquiv o s).injective
theorem simpleConjRhoAt_mem_globalCStar (X : CovariantCocycle net) (o : K) {s : K}
    {A : H →L[ℂ] H} (hA : A ∈ net.alg s) : X.simpleConjRhoAt o s A ∈ net.globalCStar :=
  mul_mem
    (mul_mem (X.simpleConjTransporter_mem_globalCStar _ _) (net.mem_globalCStar_of_mem hA))
    (star_mem (X.simpleConjTransporter_mem_globalCStar _ _))
theorem simpleConjRhoAt_mem_globalVN (X : CovariantCocycle net) (o : K) {s : K}
    {A : H →L[ℂ] H} (hA : A ∈ net.alg s) : X.simpleConjRhoAt o s A ∈ net.globalVN :=
  net.mem_globalVN_of_mem_globalCStar (X.simpleConjRhoAt_mem_globalCStar o hA)

/-- Independence of `\bar ρ^(o)_s(A)` from the choice of `c ⊥ s` for `A ∈ 𝒜(s)`. -/
theorem simpleConjRhoAt_eq_of_perp {X : CovariantCocycle net} (hX : X.IsSimple)
    {o s c : K} (hc : CausalPoset.perp c s) {A : H →L[ℂ] H} (hA : A ∈ net.alg s) :
    X.simpleConjRhoAt o s A =
      X.simpleConjTransporter c o * A * star (X.simpleConjTransporter c o) := by
  obtain ⟨p, hp⟩ := CausalPoset.k6_complement s (perpWitness s) c (perp_perpWitness s) hc
  have hcomm : X.simpleConjTransporter (perpWitness s) c * A =
      A * X.simpleConjTransporter (perpWitness s) c := by
    rw [← X.simpleConjEvalPath_eq_simpleConjTransporter hX p]
    exact X.simpleConjEvalPath_commute_of_inSet_perp hX hp hA
  rw [simpleConjRhoAt_def]
  calc X.simpleConjTransporter (perpWitness s) o * A *
        star (X.simpleConjTransporter (perpWitness s) o)
      = (X.simpleConjTransporter c o * X.simpleConjTransporter (perpWitness s) c) * A *
          star (X.simpleConjTransporter c o * X.simpleConjTransporter (perpWitness s) c) := by
          rw [X.simpleConjTransporter_comp hX (perpWitness s) c o]
    _ = X.simpleConjTransporter c o * (X.simpleConjTransporter (perpWitness s) c * A) *
          (star (X.simpleConjTransporter (perpWitness s) c) *
            star (X.simpleConjTransporter c o)) := by simp only [star_mul, mul_assoc]
    _ = X.simpleConjTransporter c o *
          (A * (X.simpleConjTransporter (perpWitness s) c *
            star (X.simpleConjTransporter (perpWitness s) c))) *
              star (X.simpleConjTransporter c o) := by rw [hcomm]; simp only [mul_assoc]
    _ = X.simpleConjTransporter c o * A * star (X.simpleConjTransporter c o) := by
          rw [X.simpleConjTransporter_mul_star, mul_one]

alias IsSimple.simpleConjRhoAt_eq_of_perp := simpleConjRhoAt_eq_of_perp

/-- Compatibility of `\bar ρ^(o)` with region inclusions `s ≤ s'` on `𝒜(s)`. -/
theorem simpleConjRhoAt_eq_of_le {X : CovariantCocycle net} (hX : X.IsSimple)
    {o s s' : K} (hs : s ≤ s') {A : H →L[ℂ] H} (hA : A ∈ net.alg s) :
    X.simpleConjRhoAt o s' A = X.simpleConjRhoAt o s A := by
  rw [X.simpleConjRhoAt_eq_of_perp hX (CausalPoset.perp_right_mono (perp_perpWitness s') hs) hA,
    simpleConjRhoAt_def]

alias IsSimple.simpleConjRhoAt_eq_of_le := simpleConjRhoAt_eq_of_le

/-- Localization property `\bar ρ^(o)_s(A) = A` when `s ⊥ o` and `A ∈ 𝒜(s)`. -/
theorem simpleConjRhoAt_eq_self_of_perp {X : CovariantCocycle net} (hX : X.IsSimple)
    {o s : K} (h : CausalPoset.perp s o) {A : H →L[ℂ] H} (hA : A ∈ net.alg s) :
    X.simpleConjRhoAt o s A = A := by
  obtain ⟨c, hcs, _⟩ := (CausalPoset.k4 s o).1 h
  obtain ⟨p, hp⟩ := CausalPoset.k6_complement s c o hcs (CausalPoset.perp_symm h)
  rw [X.simpleConjRhoAt_eq_of_perp hX hcs hA,
    ← X.simpleConjEvalPath_eq_simpleConjTransporter hX p,
    X.simpleConjEvalPath_commute_of_inSet_perp hX hp hA,
    mul_assoc, X.simpleConjEvalPath_mul_star, mul_one]

/-- Stability `\bar ρ^(o)_{o'}(𝒜(o')) ⊆ 𝒜(o')` when `o ≤ o'`. -/
theorem simpleConjRhoAt_mem_alg_of_le {X : CovariantCocycle net} (hX : X.IsSimple)
    {o o' : K} (ho : o ≤ o') {A : H →L[ℂ] H} (hA : A ∈ net.alg o') :
    X.simpleConjRhoAt o o' A ∈ net.alg o' := by
  refine net.mem_alg_of_commute_perp (X.simpleConjRhoAt_mem_globalVN o hA) fun a ha C hC => ?_
  have hC_self : X.simpleConjRhoAt o a C = C :=
    X.simpleConjRhoAt_eq_self_of_perp hX (CausalPoset.perp_right_mono ha ho) hC
  obtain ⟨c, hco', hca⟩ := (CausalPoset.k4 o' a).1 (CausalPoset.perp_symm ha)
  have hAC : A * C = C * A := net.causality_comm (CausalPoset.perp_symm ha) hA hC
  calc X.simpleConjRhoAt o o' A * C
      = (X.simpleConjTransporter c o * A * star (X.simpleConjTransporter c o)) *
          (X.simpleConjTransporter c o * C * star (X.simpleConjTransporter c o)) := by
          rw [← X.simpleConjRhoAt_eq_of_perp hX hco' hA,
            ← X.simpleConjRhoAt_eq_of_perp hX hca hC, hC_self]
    _ = X.simpleConjTransporter c o *
          (A * (star (X.simpleConjTransporter c o) * X.simpleConjTransporter c o) * C) *
            star (X.simpleConjTransporter c o) := by simp only [mul_assoc]
    _ = X.simpleConjTransporter c o * (C * A) * star (X.simpleConjTransporter c o) := by
          rw [X.star_simpleConjTransporter_mul, mul_one, hAC]
    _ = X.simpleConjTransporter c o *
          (C * (star (X.simpleConjTransporter c o) * X.simpleConjTransporter c o) * A) *
            star (X.simpleConjTransporter c o) := by
          rw [X.star_simpleConjTransporter_mul, mul_one]
    _ = (X.simpleConjTransporter c o * C * star (X.simpleConjTransporter c o)) *
          (X.simpleConjTransporter c o * A * star (X.simpleConjTransporter c o)) := by
          simp only [mul_assoc]
    _ = C * X.simpleConjRhoAt o o' A := by
          rw [← X.simpleConjRhoAt_eq_of_perp hX hca hC,
            ← X.simpleConjRhoAt_eq_of_perp hX hco' hA, hC_self]

alias IsSimple.simpleConjRhoAt_mem_alg_of_le := simpleConjRhoAt_mem_alg_of_le

/-- Left-inverse relation `\bar ρ^(o)_{o'}(ρ^(o)_{o'}(A)) = A` for `o ≤ o'` and `A ∈ 𝒜(o')`. -/
theorem simpleConjRhoAt_rhoAt {X : CovariantCocycle net} (hX : X.IsSimple)
    {o o' : K} (ho : o ≤ o') {A : H →L[ℂ] H} (hA : A ∈ net.alg o') :
    X.simpleConjRhoAt o o' (X.rhoAt o o' A) = A := by
  let a : K := perpWitness o'
  have hao' : CausalPoset.perp a o' := perp_perpWitness o'
  obtain ⟨ahat, hahat_a, hahat_o'⟩ := (CausalPoset.k4 a o').1 hao'
  have hB : X.rhoAt o o' A ∈ net.alg o' := X.rhoAt_mem_alg_of_le ho hA
  obtain ⟨q, hq⟩ := CausalPoset.k6_complement o' ahat a hahat_o' hao'
  have hconj : X.transporter ahat a * X.rhoAt o o' A * star (X.transporter ahat a) =
      X.rhoAt o o' A := by
    rw [← X.evalPath_eq_transporter q, X.commute_of_inSet_perp hq hB,
      mul_assoc, X.evalPath_mul_star, mul_one]
  rw [simpleConjRhoAt_def,
    X.simpleConjTransporter_eq_of_perp hX hahat_a (CausalPoset.perp_right_mono hahat_o' ho)]
  calc (X.transporter o ahat * X.transporter ahat a) * X.rhoAt o o' A *
        star (X.transporter o ahat * X.transporter ahat a)
      = X.transporter o ahat *
          (X.transporter ahat a * X.rhoAt o o' A * star (X.transporter ahat a)) *
            star (X.transporter o ahat) := by simp only [star_mul, mul_assoc]
    _ = X.rhoAt ahat o' A := by rw [hconj, X.conj_transporter_rhoAt o ahat o' A]
    _ = A := X.rhoAt_eq_self_of_perp (CausalPoset.perp_symm hahat_o') hA

alias IsSimple.simpleConjRhoAt_rhoAt := simpleConjRhoAt_rhoAt

/-- Right-inverse relation `ρ^(o)_{o'}(\bar ρ^(o)_{o'}(A)) = A` for `o ≤ o'` and `A ∈ 𝒜(o')`. -/
theorem rhoAt_simpleConjRhoAt {X : CovariantCocycle net} (hX : X.IsSimple)
    {o o' : K} (ho : o ≤ o') {A : H →L[ℂ] H} (hA : A ∈ net.alg o') :
    X.rhoAt o o' (X.simpleConjRhoAt o o' A) = A :=
  X.simpleConjRhoAt_injective o o'
    (X.simpleConjRhoAt_rhoAt hX ho (X.simpleConjRhoAt_mem_alg_of_le hX ho hA))

alias IsSimple.rhoAt_simpleConjRhoAt := rhoAt_simpleConjRhoAt

end SimpleConjRhoAt

/-! ### Conjugate covariant 1-cocycle (`Theorem con:4` & `eq. con:5`) -/

section SimpleConjCocycle
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

theorem simpleConjCocycle_cocycle_eq {X : CovariantCocycle net} (hX : X.IsSimple)
    (c : Simplex2 K) (σ g : P) :
    X.simpleConjRhoAt c.d1.d1 c.d1.supp (star (X.op (σ * g) c.d1)) =
      net.autInv g
        (X.simpleConjRhoAt (g • c.d0).d1 (g • c.d0).supp (star (X.op σ (g • c.d0)))) *
          X.simpleConjRhoAt c.d2.d1 c.d2.supp (star (X.op g c.d2)) := by
  let B₀ : H →L[ℂ] H :=
    X.simpleConjRhoAt (g • c.d0).d1 (g • c.d0).supp (star (X.op σ (g • c.d0)))
  have hB₀_alg : B₀ ∈ net.alg (g • c.d0).supp :=
    X.simpleConjRhoAt_mem_alg_of_le hX (g • c.d0).d1_le (star_mem (X.op_mem_alg σ (g • c.d0)))
  rw [Simplex1.smul_supp] at hB₀_alg
  have hB₀_mem : B₀ ∈ net.alg (g • c.supp) :=
    net.isotony (CausalSymmetry.smul_mono g c.d0_le) hB₀_alg
  have hshift := congrArg star (X.op_mul_rhoAt_autInv g c.d2 (a := c.supp) (star_mem hB₀_mem))
  simp only [star_mul, ← X.rhoAt_star, ← ObservableNet.autInv_star, star_star, ← c.d1_d0] at hshift
  have hB₀_rho : X.rhoAt (g • c.d0.d1) (g • c.supp) B₀ = star (X.op σ (g • c.d0)) := by
    have hEq : B₀ = X.simpleConjRhoAt (g • c.d0.d1) (g • c.supp) (star (X.op σ (g • c.d0))) := by
      simpa only [B₀, Simplex1.smul_d1, Simplex1.smul_supp] using
        (X.simpleConjRhoAt_eq_of_le hX (CausalSymmetry.smul_mono g c.d0_le)
          (by simpa only [Simplex1.smul_supp] using star_mem (X.op_mem_alg σ (g • c.d0)))).symm
    rw [hEq]
    exact X.rhoAt_simpleConjRhoAt hX
      ((CausalSymmetry.smul_mono g c.d0.d1_le).trans (CausalSymmetry.smul_mono g c.d0_le))
      (net.isotony (CausalSymmetry.smul_mono g c.d0_le)
        (by simpa only [Simplex1.smul_supp] using star_mem (X.op_mem_alg σ (g • c.d0))))
  refine X.rhoAt_injective c.d2.d1 c.supp ?_
  rw [c.d1_d1, ← X.simpleConjRhoAt_eq_of_le hX c.d1_le (star_mem (X.op_mem_alg (σ * g) c.d1)),
    X.rhoAt_simpleConjRhoAt hX (c.d2.d1_le.trans c.d2_le)
      (net.isotony c.d1_le (star_mem (X.op_mem_alg (σ * g) c.d1))),
    X.cocycle_eq c σ g, star_mul, ← ObservableNet.autInv_star, X.rhoAt_mul,
    ← X.simpleConjRhoAt_eq_of_le hX c.d2_le (star_mem (X.op_mem_alg g c.d2)),
    X.rhoAt_simpleConjRhoAt hX (c.d2.d1_le.trans c.d2_le)
      (net.isotony c.d2_le (star_mem (X.op_mem_alg g c.d2))),
    hshift, hB₀_rho]

/-- Conjugate covariant 1-cocycle `\bar X_b(g) := \bar ρ^(∂₁ b)_{|b|}(X_b(g)^*)` associated with
a simple covariant 1-cocycle `X`. -/
noncomputable def simpleConjCocycle (X : CovariantCocycle net) (hX : X.IsSimple) :
    CovariantCocycle net where
  op g b := X.simpleConjRhoAt b.d1 b.supp (star (X.op g b))
  op_mem_alg g b := X.simpleConjRhoAt_mem_alg_of_le hX b.d1_le (star_mem (X.op_mem_alg g b))
  star_op_mul_op g b := by
    rw [← X.simpleConjRhoAt_star, star_star, ← X.simpleConjRhoAt_mul, X.op_mul_star_op,
      X.simpleConjRhoAt_one]
  op_mul_star_op g b := by
    rw [← X.simpleConjRhoAt_star, star_star, ← X.simpleConjRhoAt_mul, X.star_op_mul_op,
      X.simpleConjRhoAt_one]
  cocycle_eq := X.simpleConjCocycle_cocycle_eq hX

@[simp] theorem simpleConjCocycle_op (X : CovariantCocycle net) (hX : X.IsSimple)
    (g : P) (b : Simplex1 K) :
    (X.simpleConjCocycle hX).op g b = X.simpleConjRhoAt b.d1 b.supp (star (X.op g b)) := rfl
@[simp] theorem simpleConjCocycle_roberts (X : CovariantCocycle net) (hX : X.IsSimple)
    (b : Simplex1 K) : (X.simpleConjCocycle hX).roberts b = X.simpleConjRoberts b := by
  change X.simpleConjRhoAt b.d1 b.supp (star (X.roberts b)) = _
  rw [← X.rhoAt_simpleConjRoberts b,
    X.simpleConjRhoAt_rhoAt hX b.d1_le (X.simpleConjRoberts_mem_alg hX b)]
@[simp] theorem simpleConjCocycle_evalPath (X : CovariantCocycle net) (hX : X.IsSimple)
    {a o : K} (p : CausalPath K a o) :
    (X.simpleConjCocycle hX).evalPath p = X.simpleConjEvalPath p := by
  induction p with
  | single b => exact X.simpleConjCocycle_roberts hX b
  | step b _ ih =>
    rw [evalPath_step, simpleConjEvalPath_step, X.simpleConjCocycle_roberts hX b, ih]
@[simp] theorem simpleConjCocycle_transporter (X : CovariantCocycle net) (hX : X.IsSimple)
    (a o : K) : (X.simpleConjCocycle hX).transporter a o = X.simpleConjTransporter a o :=
  X.simpleConjCocycle_evalPath hX _
@[simp] theorem simpleConjCocycle_rhoAt (X : CovariantCocycle net) (hX : X.IsSimple)
    (o s : K) (A : H →L[ℂ] H) :
    (X.simpleConjCocycle hX).rhoAt o s A = X.simpleConjRhoAt o s A := by
  simp [rhoAt_def, simpleConjRhoAt_def, X.simpleConjCocycle_transporter hX]

/-- Strict right-inverse identity `X ⊗ \bar X = I` for a simple covariant 1-cocycle `X`. -/
@[simp] theorem tensor_simpleConjCocycle {X : CovariantCocycle net} (hX : X.IsSimple) :
    X.tensor (X.simpleConjCocycle hX) = unitCocycle net := by
  refine CovariantCocycle.ext (funext₂ fun g b => ?_)
  rw [tensor_op, simpleConjCocycle_op,
    X.rhoAt_simpleConjRhoAt hX b.d1_le (star_mem (X.op_mem_alg g b)),
    X.op_mul_star_op, unitCocycle_op]

/-- Strict left-inverse identity `\bar X ⊗ X = I` for a simple covariant 1-cocycle `X`. -/
@[simp] theorem simpleConjCocycle_tensor {X : CovariantCocycle net} (hX : X.IsSimple) :
    (X.simpleConjCocycle hX).tensor X = unitCocycle net := by
  refine CovariantCocycle.ext (funext₂ fun g b => ?_)
  rw [tensor_op, simpleConjCocycle_op, simpleConjCocycle_rhoAt, ← X.simpleConjRhoAt_mul,
    X.star_op_mul_op, X.simpleConjRhoAt_one, unitCocycle_op]

end SimpleConjCocycle
end CovariantCocycle

section SimpleConjugateConsequences
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- The pair `(X, X.simpleConjCocycle hX)` satisfies the conjugate equations via the identity
intertwiners induced by `\bar X ⊗ X = I` and `X ⊗ \bar X = I`. -/
theorem isConjugatePair_simpleConjCocycle {X : CovariantCocycle net} (hX : X.IsSimple) :
    IsConjugatePair X (X.simpleConjCocycle hX)
      (eqToHom (CovariantCocycle.simpleConjCocycle_tensor hX).symm)
      (eqToHom (CovariantCocycle.tensor_simpleConjCocycle hX).symm) := by
  rw [isConjugatePair_iff_app]; exact ⟨fun a => by simp, fun a => by simp⟩

/-- Every simple covariant 1-cocycle admits a conjugate in `Z^1_c(\mathcal{A}_K)`. -/
theorem CovariantCocycle.IsSimple.hasConjugate {X : CovariantCocycle net}
    (hX : X.IsSimple) : X.HasConjugate :=
  ⟨X.simpleConjCocycle hX, _, _, isConjugatePair_simpleConjCocycle hX⟩

/-- Every simple covariant 1-cocycle is irreducible. -/
theorem CovariantCocycle.IsSimple.isIrreducible {X : CovariantCocycle net}
    (hX : X.IsSimple) : X.IsIrreducible := by
  obtain ⟨χ, hXχ⟩ := hX
  have hX' : X.IsSimple := ⟨χ, hXχ⟩
  intro t
  have hrho : ∀ o : K, X.rhoAt o o (t.app o) = t.app o := fun o => by
    have hnat := congrArg (fun f => (χ : ℂ) • f.app o)
      (braiding_naturality (Intertwiner.id X) t)
    rw [hXχ.braiding_eq] at hnat
    simpa only [Intertwiner.comp_app, Intertwiner.smul_app, Intertwiner.id_app,
      Intertwiner.tensor_app, CovariantCocycle.rhoAt_one, mul_one, one_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul_of_sign hXχ.1] using hnat.symm
  have hconj : ∀ o : K, (X.simpleConjCocycle hX').rhoAt o o (t.app o) = t.app o := fun o => by
    calc (X.simpleConjCocycle hX').rhoAt o o (t.app o)
        = X.simpleConjRhoAt o o (X.rhoAt o o (t.app o)) := by
            rw [CovariantCocycle.simpleConjCocycle_rhoAt, hrho o]
      _ = t.app o := X.simpleConjRhoAt_rhoAt hX' le_rfl (t.mem_alg o)
  let s : Intertwiner ((X.simpleConjCocycle hX').tensor X)
      ((X.simpleConjCocycle hX').tensor X) :=
    (Intertwiner.id (X.simpleConjCocycle hX')).tensor t
  have hs_app : ∀ o : K, s.app o = t.app o := fun o => by
    simp only [s, Intertwiner.tensor_app, Intertwiner.id_app, one_mul, hconj o]
  let o₀ : K := CausalPoset.nonempty.some
  have hconst : ∀ a : K, t.app a = t.app o₀ := fun a => by
    obtain ⟨p⟩ := CausalPoset.k6_total o₀ a
    have hp := s.app_eq_conj_evalPath p
    rw [hs_app a, hs_app o₀, CovariantCocycle.simpleConjCocycle_tensor hX',
      unitCocycle_evalPath, one_mul, star_one, mul_one] at hp
    exact hp
  obtain ⟨c, hc⟩ := net.eq_smul_one_of_forall_mem_alg fun a => hconst a ▸ t.mem_alg a
  exact ⟨c, Intertwiner.ext (funext fun a => by simp [hconst a, hc])⟩

/-- Componentwise right-tensor hexagon identity `ε(X, Y ⊗ Z)_a = ρ^Y,(a)_a(ε(X, Z)_a) ε(X, Y)_a`. -/
theorem braidOp_tensor_right (X Y Z : CovariantCocycle net) (a : K) :
    braidOp X (Y.tensor Z) a = Y.rhoAt a a (braidOp X Z a) * braidOp X Y a := by
  have h := congrArg (fun t => t.app a) (hexagon_forward X Y Z)
  simp only [category_comp_app, assoc_hom_app, whiskerLeft_app, whiskerRight_app,
    braidingIso_hom, braiding_app, one_mul, mul_one] at h
  exact h

/-- Componentwise left-tensor hexagon identity `ε(X ⊗ Y, Z)_a = ε(X, Z)_a ρ^X,(a)_a(ε(Y, Z)_a)`. -/
theorem braidOp_tensor_left (X Y Z : CovariantCocycle net) (a : K) :
    braidOp (X.tensor Y) Z a = braidOp X Z a * X.rhoAt a a (braidOp Y Z a) := by
  have h := congrArg star (braidOp_tensor_right Z X Y a)
  simpa only [braidOp_star, star_mul, ← X.rhoAt_star] using h

namespace CovariantCocycle.IsSimpleWith

/-- If `X` is simple with sign `χ`, then `ε(X, \bar X)_a = χ • 1`. -/
theorem braidOp_simpleConjCocycle_right {X : CovariantCocycle net} {χ : ℤ}
    (hX : X.IsSimpleWith χ) (a : K) :
    braidOp X (X.simpleConjCocycle ⟨χ, hX⟩) a = (χ : ℂ) • 1 := by
  have hhex := braidOp_tensor_right X X (X.simpleConjCocycle ⟨χ, hX⟩) a
  rw [CovariantCocycle.tensor_simpleConjCocycle ⟨χ, hX⟩, braidOp_unitCocycle_right,
    hX.braidOp_eq a, mul_smul_comm, mul_one] at hhex
  have hsmul := congrArg (fun z : H →L[ℂ] H => (χ : ℂ) • z) hhex.symm
  rw [smul_smul_of_sign hX.1] at hsmul
  exact X.rhoAt_injective a a (by simpa only [X.rhoAt_smul, X.rhoAt_one] using hsmul)

/-- If `X` is simple with sign `χ`, then `ε(\bar X, X)_a = χ • 1`. -/
theorem braidOp_simpleConjCocycle_left {X : CovariantCocycle net} {χ : ℤ}
    (hX : X.IsSimpleWith χ) (a : K) :
    braidOp (X.simpleConjCocycle ⟨χ, hX⟩) X a = (χ : ℂ) • 1 := by
  rw [← braidOp_star X (X.simpleConjCocycle ⟨χ, hX⟩) a,
    hX.braidOp_simpleConjCocycle_right a, star_smul, star_intCast, star_one]

/-- If `X` is simple with statistics sign `χ`, then its conjugate `X.simpleConjCocycle ⟨χ, hX⟩`
is also simple with the same sign `χ`. -/
theorem simpleConjCocycle {X : CovariantCocycle net} {χ : ℤ}
    (hX : X.IsSimpleWith χ) :
    (X.simpleConjCocycle ⟨χ, hX⟩).IsSimpleWith χ := by
  let Xbar := X.simpleConjCocycle ⟨χ, hX⟩
  refine ⟨hX.1, Intertwiner.ext (funext fun a => ?_)⟩
  have hhex := braidOp_tensor_right Xbar X Xbar a
  rw [CovariantCocycle.tensor_simpleConjCocycle ⟨χ, hX⟩, braidOp_unitCocycle_right,
    hX.braidOp_simpleConjCocycle_left a, mul_smul_comm, mul_one] at hhex
  have hsmul := congrArg (fun z : H →L[ℂ] H => (χ : ℂ) • z) hhex.symm
  rw [smul_smul_of_sign hX.1] at hsmul
  have hbraid : braidOp Xbar Xbar a = (χ : ℂ) • 1 :=
    X.rhoAt_injective a a (by simpa only [X.rhoAt_smul, X.rhoAt_one] using hsmul)
  simpa only [braiding_app, Intertwiner.smul_app, Intertwiner.id_app] using hbraid

end CovariantCocycle.IsSimpleWith

/-- The conjugate `X.simpleConjCocycle hX` of a simple cocycle is simple. -/
theorem CovariantCocycle.IsSimple.simpleConjCocycle_isSimple {X : CovariantCocycle net}
    (hX : X.IsSimple) : (X.simpleConjCocycle hX).IsSimple :=
  let ⟨χ, hXχ⟩ := hX; ⟨χ, hXχ.simpleConjCocycle⟩

/-- The conjugate `X.simpleConjCocycle hX` of a simple cocycle is irreducible. -/
theorem CovariantCocycle.IsSimple.simpleConjCocycle_isIrreducible {X : CovariantCocycle net}
    (hX : X.IsSimple) : (X.simpleConjCocycle hX).IsIrreducible :=
  hX.simpleConjCocycle_isSimple.isIrreducible

end SimpleConjugateConsequences

end Papers.arxiv_2306_08449
