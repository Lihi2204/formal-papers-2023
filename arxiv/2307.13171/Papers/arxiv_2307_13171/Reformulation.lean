module

public import Papers.arxiv_2307_13171.Defs

import TauCeti.Analysis.Convex.Caratheodory

/-!
# Extra-Player GNEP Reformulation of Projected Generalized Nash Equilibria

This module formalizes Subsection 3.3 ("Equivalence between Nash equilibrium theorems") of Carlos
Calderón and John Cotrina, *Remarks on projected solutions for generalized Nash games*
(`main.tex`, lines 410–483).

Given a finite-player generalized Nash equilibrium problem over player set `N : Type u` with
strategy spaces `E : N → Type u`, strategy sets `K : ∀ ν, Set (E ν)`, constraint correspondences
`X : ∀ ν, (∀ μ, E μ) → Set (E ν)`, loss functions `θ : N → (∀ ν, E ν) → ℝ`, and a seminorm
`p : Seminorm ℝ (∀ ν, E ν)`, we construct the augmented `(p + 1)`-player game indexed by
`Option N`, where `some ν` represents player `ν ∈ N` and `none` represents the extra player `p + 1`
choosing a projected profile in `Set.pi Set.univ K`:

1. **Augmented space and profiles**: `GameTheory.augmentedSpace`, compatible algebraic,
   topological, normed, and finite-dimensional instances on `augmentedSpace E μ`, projections
   `GameTheory.augmentedBase` and `GameTheory.augmentedLast`, constructor
   `GameTheory.mkAugmentedProfile`, bundled equivalence `GameTheory.augmentedProfileEquiv`, and
   bundled homeomorphism `GameTheory.augmentedProfileHomeomorph`.
2. **Augmented game data**: `GameTheory.augmentedStrategySet`,
   `GameTheory.augmentedConstraint`, and `GameTheory.augmentedLoss`, together with `_def` and
   `@[simp, grind =]` `_some`/`_none` API lemmas.
3. **Unconditional equivalence**: `GameTheory.mem_psgnepSet_of_mem_gnepSet_augmented`,
   `GameTheory.exists_mem_gnepSet_augmented_of_mem_psgnepSet`, and
   `GameTheory.image_augmentedLast_gnepSet_eq_psgnepSet`, showing that `augmentedLast` maps
   the augmented GNEP solution set onto `psgnepSet p K X θ`.
4. **Regularity transfer and reduction theorem**: convexity, compactness, nonemptiness, self-map,
   hemicontinuity, pseudo-continuity, and unilateral quasiconvexity transfer lemmas, culminating in
   `GameTheory.compactProjectedSolutionExistence_of_arrowDebreuPseudocontinuousGNEP`, proving
   `CompactProjectedSolutionExistence` from `ArrowDebreuPseudocontinuousGNEP`.

## Main declarations

- `GameTheory.augmentedSpace`, `GameTheory.augmentedBase`, `GameTheory.augmentedBase_def`,
  `GameTheory.augmentedBase_apply`, `GameTheory.augmentedLast`, `GameTheory.augmentedLast_def`,
  `GameTheory.mkAugmentedProfile`, `GameTheory.mkAugmentedProfile_def`,
  `GameTheory.mkAugmentedProfile_some`, `GameTheory.mkAugmentedProfile_none`,
  `GameTheory.augmentedBase_mkAugmentedProfile`, `GameTheory.augmentedLast_mkAugmentedProfile`,
  `GameTheory.mkAugmentedProfile_eta`, `GameTheory.augmentedBase_updateStrategy_some`,
  `GameTheory.augmentedBase_updateStrategy_none`, `GameTheory.augmentedLast_updateStrategy_some`,
  `GameTheory.augmentedLast_updateStrategy_none`, `GameTheory.augmentedProfileEquiv`,
  `GameTheory.augmentedProfileEquiv_apply`, `GameTheory.augmentedProfileEquiv_symm_apply`,
  `GameTheory.continuous_augmentedBase`, `GameTheory.continuous_augmentedLast`,
  `GameTheory.continuous_mkAugmentedProfile`, `GameTheory.augmentedProfileHomeomorph`,
  `GameTheory.augmentedProfileHomeomorph_apply`,
  `GameTheory.augmentedProfileHomeomorph_symm_apply`,
  `GameTheory.augmentedProfileHomeomorph_toEquiv`: augmented `(p + 1)`-player product spaces,
  projections, unilateral update identities, and equivalences.
- `GameTheory.augmentedStrategySet`, `GameTheory.augmentedStrategySet_def`,
  `GameTheory.augmentedStrategySet_some`, `GameTheory.augmentedStrategySet_none`,
  `GameTheory.augmentedLast_mem_pi_of_mem_pi_augmentedStrategySet`,
  `GameTheory.mapsTo_augmentedLast_pi_augmentedStrategySet`,
  `GameTheory.augmentedConstraint`, `GameTheory.augmentedConstraint_def`,
  `GameTheory.augmentedConstraint_some`, `GameTheory.augmentedConstraint_none`,
  `GameTheory.augmentedLoss`, `GameTheory.augmentedLoss_def`,
  `GameTheory.augmentedLoss_some`, `GameTheory.augmentedLoss_none`: augmented strategy sets,
  constraint correspondences, and loss functions.
- `GameTheory.mem_psgnepSet_of_mem_gnepSet_augmented`,
  `GameTheory.exists_mem_gnepSet_augmented_of_mem_psgnepSet`,
  `GameTheory.image_augmentedLast_gnepSet_eq_psgnepSet`: equivalence between projected solutions of
  the original game and generalized Nash equilibria of the augmented game.
- `GameTheory.convex_augmentedStrategySet`, `GameTheory.isCompact_augmentedStrategySet`,
  `GameTheory.nonempty_augmentedStrategySet`,
  `GameTheory.augmentedConstraint_subset_augmentedStrategySet`,
  `GameTheory.upperHemicontinuousOn_augmentedConstraint`,
  `GameTheory.lowerHemicontinuousOn_augmentedConstraint`, `GameTheory.convex_augmentedConstraint`,
  `GameTheory.isCompact_augmentedConstraint`, `GameTheory.nonempty_augmentedConstraint`,
  `GameTheory.isPseudocontinuous_augmentedLoss`, `GameTheory.quasiconvexOn_augmentedLoss`,
  `GameTheory.compactProjectedSolutionExistence_of_arrowDebreuPseudocontinuousGNEP`: regularity
  transfer and derivation of compact projected solution existence from Arrow–Debreu GNEP existence.

## Source correspondence

Anchored to `main.tex`, Subsection 3.3 (`lines 410–483`):

- Augmented `(p + 1)`-player game construction (`lines 415–438`): `GameTheory.augmentedSpace`,
  `GameTheory.augmentedBase`, `GameTheory.augmentedLast`, `GameTheory.mkAugmentedProfile`,
  `GameTheory.augmentedStrategySet`, `GameTheory.augmentedConstraint`, and
  `GameTheory.augmentedLoss`.
- `\label{reformulation}` (`lines 439–465`): `GameTheory.mem_psgnepSet_of_mem_gnepSet_augmented`,
  `GameTheory.exists_mem_gnepSet_augmented_of_mem_psgnepSet`, and
  `GameTheory.image_augmentedLast_gnepSet_eq_psgnepSet`.
- Corollary-to-theorem reduction (`lines 469–482`):
  `Papers.«arxiv_2307_13171».compactProjectedSolutionExistence_of_arrowDebreuPseudocontinuousGNEP`
  and the preceding regularity-transfer lemmas.
-/

@[expose] public section

open Set Topology

namespace Papers.«arxiv_2307_13171»

universe u

/-! ### 1. Augmented `(p + 1)`-Player Space and Typeclass Instances -/

section AugmentedSpace

variable {N : Type u} (E : N → Type u)

/-- Strategy space of player `μ : Option N` in the augmented `(p + 1)`-player game: `E ν` when
`μ = some ν`, and the original product space `∀ ν, E ν` when `μ = none`. -/
def augmentedSpace : Option N → Type u
  | some ν => E ν
  | none => ∀ ν, E ν

/-- Product-compatible `TopologicalSpace` instance on `augmentedSpace E μ`. -/
instance instTopologicalSpaceAugmentedSpace [∀ ν, TopologicalSpace (E ν)] (μ : Option N) :
    TopologicalSpace (augmentedSpace E μ) :=
  match μ with
  | some ν => (inferInstance : TopologicalSpace (E ν))
  | none => (inferInstance : TopologicalSpace (∀ ν, E ν))

/-- Product-compatible `AddCommGroup` instance on `augmentedSpace E μ`. -/
noncomputable instance instAddCommGroupAugmentedSpace [∀ ν, AddCommGroup (E ν)]
    (μ : Option N) : AddCommGroup (augmentedSpace E μ) :=
  match μ with
  | some ν => (inferInstance : AddCommGroup (E ν))
  | none => (inferInstance : AddCommGroup (∀ ν, E ν))

/-- Product-compatible `Module ℝ` instance on `augmentedSpace E μ`. -/
noncomputable instance instModuleAugmentedSpace [∀ ν, AddCommGroup (E ν)]
    [∀ ν, Module ℝ (E ν)] (μ : Option N) : Module ℝ (augmentedSpace E μ) :=
  match μ with
  | some ν => (inferInstance : Module ℝ (E ν))
  | none => (inferInstance : Module ℝ (∀ ν, E ν))

/-- `NormedAddCommGroup` instance on `augmentedSpace E μ`, reusing
`instAddCommGroupAugmentedSpace` and `instTopologicalSpaceAugmentedSpace` for strict judgmental
compatibility. -/
noncomputable instance instNormedAddCommGroupAugmentedSpace [Fintype N]
    [∀ ν, NormedAddCommGroup (E ν)] (μ : Option N) :
    NormedAddCommGroup (augmentedSpace E μ) :=
  let base : NormedAddCommGroup (augmentedSpace E μ) :=
    match μ with
    | some ν => (inferInstance : NormedAddCommGroup (E ν))
    | none => (inferInstance : NormedAddCommGroup (∀ ν, E ν))
  { base with
    toAddCommGroup := instAddCommGroupAugmentedSpace E μ
    toMetricSpace :=
      { base.toMetricSpace with
        toUniformSpace :=
          { base.toUniformSpace with
            toTopologicalSpace := instTopologicalSpaceAugmentedSpace E μ
            nhds_eq_comap_uniformity := by
              cases μ
              · exact UniformSpace.nhds_eq_comap_uniformity
              · exact UniformSpace.nhds_eq_comap_uniformity }
        eq_of_dist_eq_zero := base.eq_of_dist_eq_zero }
    dist_eq := by
      cases μ
      · exact (inferInstance : NormedAddCommGroup (∀ ν, E ν)).dist_eq
      · exact (inferInstance : NormedAddCommGroup (E _)).dist_eq }

/-- `NormedSpace ℝ` instance on `augmentedSpace E μ`, reusing `instModuleAugmentedSpace` for
strict judgmental compatibility. -/
noncomputable instance instNormedSpaceAugmentedSpace [Fintype N]
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)] (μ : Option N) :
    NormedSpace ℝ (augmentedSpace E μ) :=
  { toModule := instModuleAugmentedSpace E μ
    norm_smul_le := by
      cases μ with
      | some ν => exact (inferInstance : NormedSpace ℝ (E ν)).norm_smul_le
      | none => exact (inferInstance : NormedSpace ℝ (∀ ν, E ν)).norm_smul_le }

/-- `FiniteDimensional ℝ` instance on `augmentedSpace E μ` when `N` is finite and each factor
`E ν` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalAugmentedSpace [Finite N] [∀ ν, AddCommGroup (E ν)]
    [∀ ν, Module ℝ (E ν)] [∀ ν, FiniteDimensional ℝ (E ν)] (μ : Option N) :
    FiniteDimensional ℝ (augmentedSpace E μ) :=
  match μ with
  | some ν => (inferInstance : FiniteDimensional ℝ (E ν))
  | none => (Module.Finite.pi : FiniteDimensional ℝ (∀ ν, E ν))

end AugmentedSpace

/-! ### 2. Profile Projections, Constructor, and Equivalences -/

section AugmentedProfiles

variable {N : Type u} {E : N → Type u}

/-- Original-player projection extracting `fun ν ↦ xHat (some ν)` from an augmented profile
`xHat : ∀ μ : Option N, augmentedSpace E μ`. -/
def augmentedBase (xHat : ∀ μ : Option N, augmentedSpace E μ) : ∀ ν, E ν :=
  fun ν ↦ xHat (some ν)

/-- Definitional unfolding of `GameTheory.augmentedBase`. -/
theorem augmentedBase_def (xHat : ∀ μ : Option N, augmentedSpace E μ) :
    augmentedBase xHat = fun ν ↦ xHat (some ν) :=
  rfl

/-- Coordinate evaluation of `GameTheory.augmentedBase`. -/
@[simp, grind =]
theorem augmentedBase_apply (xHat : ∀ μ : Option N, augmentedSpace E μ) (ν : N) :
    augmentedBase xHat ν = xHat (some ν) :=
  rfl

/-- Extra-player coordinate `xHat none` of an augmented profile
`xHat : ∀ μ : Option N, augmentedSpace E μ`. -/
def augmentedLast (xHat : ∀ μ : Option N, augmentedSpace E μ) : ∀ ν, E ν :=
  xHat none

/-- Definitional unfolding of `GameTheory.augmentedLast`. -/
theorem augmentedLast_def (xHat : ∀ μ : Option N, augmentedSpace E μ) :
    augmentedLast xHat = xHat none :=
  rfl

/-- Constructor assembling an augmented profile `(y, x) : ∀ μ : Option N, augmentedSpace E μ`
from an original-player profile `y : ∀ ν, E ν` and an extra-player strategy `x : ∀ ν, E ν`. -/
def mkAugmentedProfile (y x : ∀ ν, E ν) : ∀ μ : Option N, augmentedSpace E μ
  | some ν => y ν
  | none => x

/-- Definitional unfolding of `GameTheory.mkAugmentedProfile`. -/
theorem mkAugmentedProfile_def (y x : ∀ ν, E ν) (μ : Option N) :
    mkAugmentedProfile y x μ = match μ with | some ν => y ν | none => x :=
  rfl

/-- Evaluating `mkAugmentedProfile y x` at an original player `some ν` gives `y ν`. -/
@[simp, grind =]
theorem mkAugmentedProfile_some (y x : ∀ ν, E ν) (ν : N) :
    mkAugmentedProfile y x (some ν) = y ν :=
  rfl

/-- Evaluating `mkAugmentedProfile y x` at the extra player `none` gives `x`. -/
@[simp, grind =]
theorem mkAugmentedProfile_none (y x : ∀ ν, E ν) :
    mkAugmentedProfile y x none = x :=
  rfl

/-- `augmentedBase` recovers the first argument of `mkAugmentedProfile`. -/
@[simp, grind =]
theorem augmentedBase_mkAugmentedProfile (y x : ∀ ν, E ν) :
    augmentedBase (mkAugmentedProfile y x) = y :=
  rfl

/-- `augmentedLast` recovers the second argument of `mkAugmentedProfile`. -/
@[simp, grind =]
theorem augmentedLast_mkAugmentedProfile (y x : ∀ ν, E ν) :
    augmentedLast (mkAugmentedProfile y x) = x :=
  rfl

/-- Reconstruction (`η`-rule) of an augmented profile from `augmentedBase` and
`augmentedLast`. -/
@[simp, grind =]
theorem mkAugmentedProfile_eta (xHat : ∀ μ : Option N, augmentedSpace E μ) :
    mkAugmentedProfile (augmentedBase xHat) (augmentedLast xHat) = xHat := by
  ext μ
  cases μ <;> rfl

/-- Unilateral update of `xHat` at an original player `some ν` updates `augmentedBase xHat` at
`ν`. -/
@[simp, grind =]
theorem augmentedBase_updateStrategy_some (xHat : ∀ μ : Option N, augmentedSpace E μ)
    (ν : N) (z : E ν) :
    augmentedBase (updateStrategy xHat (some ν) z) = updateStrategy (augmentedBase xHat) ν z := by
  ext ρ
  by_cases h : ρ = ν
  · subst h
    exact (updateStrategy_self xHat (some ρ) z).trans
      (updateStrategy_self (augmentedBase xHat) ρ z).symm
  · exact (updateStrategy_of_ne (by simp [h])).trans
      (updateStrategy_of_ne h : updateStrategy (augmentedBase xHat) ν z ρ = _).symm

/-- Unilateral update of `xHat` at the extra player `none` leaves `augmentedBase xHat`
unchanged. -/
@[simp, grind =]
theorem augmentedBase_updateStrategy_none (xHat : ∀ μ : Option N, augmentedSpace E μ)
    (z : ∀ ν, E ν) :
    augmentedBase (updateStrategy xHat none z) = augmentedBase xHat := by
  ext ν
  exact updateStrategy_of_ne (by simp)

/-- Unilateral update of `xHat` at an original player `some ν` leaves `augmentedLast xHat`
unchanged. -/
@[simp, grind =]
theorem augmentedLast_updateStrategy_some (xHat : ∀ μ : Option N, augmentedSpace E μ)
    (ν : N) (z : E ν) :
    augmentedLast (updateStrategy xHat (some ν) z) = augmentedLast xHat :=
  updateStrategy_of_ne (by simp)

/-- Unilateral update of `xHat` at the extra player `none` replaces `augmentedLast xHat` by
`z`. -/
@[simp, grind =]
theorem augmentedLast_updateStrategy_none (xHat : ∀ μ : Option N, augmentedSpace E μ)
    (z : ∀ ν, E ν) :
    augmentedLast (updateStrategy xHat none z) = z :=
  updateStrategy_self xHat none z

/-- Bundled equivalence between augmented profiles `∀ μ : Option N, augmentedSpace E μ` and pairs
`(∀ ν, E ν) × (∀ ν, E ν)`. -/
def augmentedProfileEquiv (E : N → Type u) :
    (∀ μ : Option N, augmentedSpace E μ) ≃ (∀ ν, E ν) × (∀ ν, E ν) where
  toFun xHat := (augmentedBase xHat, augmentedLast xHat)
  invFun p := mkAugmentedProfile p.1 p.2
  left_inv xHat := mkAugmentedProfile_eta xHat
  right_inv _ := rfl

/-- Forward application of `GameTheory.augmentedProfileEquiv`. -/
@[simp, grind =]
theorem augmentedProfileEquiv_apply (xHat : ∀ μ : Option N, augmentedSpace E μ) :
    augmentedProfileEquiv E xHat = (augmentedBase xHat, augmentedLast xHat) :=
  rfl

/-- Inverse application of `GameTheory.augmentedProfileEquiv`. -/
@[simp, grind =]
theorem augmentedProfileEquiv_symm_apply (p : (∀ ν, E ν) × (∀ ν, E ν)) :
    (augmentedProfileEquiv E).symm p = mkAugmentedProfile p.1 p.2 :=
  rfl

section Topology

variable [∀ ν, TopologicalSpace (E ν)]

/-- Continuity of `GameTheory.augmentedBase` for the product topology. -/
theorem continuous_augmentedBase : Continuous (augmentedBase (E := E)) :=
  continuous_pi fun ν ↦ continuous_apply (some ν)

/-- Continuity of `GameTheory.augmentedLast` for the product topology. -/
theorem continuous_augmentedLast : Continuous (augmentedLast (E := E)) :=
  continuous_apply none

/-- Continuity of `(y, x) ↦ mkAugmentedProfile y x` for the product topology. -/
theorem continuous_mkAugmentedProfile :
    Continuous (fun p : (∀ ν, E ν) × (∀ ν, E ν) ↦ mkAugmentedProfile p.1 p.2) := by
  rw [continuous_pi_iff]
  intro μ
  cases μ with
  | some ν => exact (continuous_apply ν).comp continuous_fst
  | none => exact continuous_snd

/-- Bundled homeomorphism between `∀ μ : Option N, augmentedSpace E μ` and
`(∀ ν, E ν) × (∀ ν, E ν)` when each `E ν` is a topological space. -/
def augmentedProfileHomeomorph (E : N → Type u) [∀ ν, TopologicalSpace (E ν)] :
    (∀ μ : Option N, augmentedSpace E μ) ≃ₜ (∀ ν, E ν) × (∀ ν, E ν) where
  toEquiv := augmentedProfileEquiv E
  continuous_toFun := continuous_augmentedBase.prodMk continuous_augmentedLast
  continuous_invFun := continuous_mkAugmentedProfile

/-- Forward application of `GameTheory.augmentedProfileHomeomorph`. -/
@[simp, grind =]
theorem augmentedProfileHomeomorph_apply (xHat : ∀ μ : Option N, augmentedSpace E μ) :
    augmentedProfileHomeomorph E xHat = (augmentedBase xHat, augmentedLast xHat) :=
  rfl

/-- Inverse application of `GameTheory.augmentedProfileHomeomorph`. -/
@[simp, grind =]
theorem augmentedProfileHomeomorph_symm_apply (p : (∀ ν, E ν) × (∀ ν, E ν)) :
    (augmentedProfileHomeomorph E).symm p = mkAugmentedProfile p.1 p.2 :=
  rfl

/-- Underlying equivalence of `GameTheory.augmentedProfileHomeomorph`. -/
theorem augmentedProfileHomeomorph_toEquiv :
    (augmentedProfileHomeomorph E).toEquiv = augmentedProfileEquiv E :=
  rfl

end Topology

end AugmentedProfiles

/-! ### 3. Augmented Strategy Sets, Constraints, and Loss Functions -/

section AugmentedGame

variable {N : Type u} {E : N → Type u}

section StrategyAndConstraint

variable [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]

/-- Strategy set `K̂_μ` of player `μ : Option N` in the augmented `(p + 1)`-player game:
`convexHull ℝ (K ν ∪ ⋃ x ∈ Set.pi Set.univ K, X ν x)` for `μ = some ν`, and `Set.pi Set.univ K`
for `μ = none`. -/
noncomputable def augmentedStrategySet (K : ∀ ν, Set (E ν))
    (X : ∀ ν, (∀ μ, E μ) → Set (E ν)) : ∀ μ : Option N, Set (augmentedSpace E μ)
  | some ν => convexHull ℝ (K ν ∪ ⋃ x ∈ Set.pi Set.univ K, X ν x)
  | none => Set.pi Set.univ K

/-- Definitional unfolding of `GameTheory.augmentedStrategySet`. -/
theorem augmentedStrategySet_def (K : ∀ ν, Set (E ν)) (X : ∀ ν, (∀ μ, E μ) → Set (E ν))
    (μ : Option N) :
    augmentedStrategySet K X μ =
      match μ with
      | some ν => convexHull ℝ (K ν ∪ ⋃ x ∈ Set.pi Set.univ K, X ν x)
      | none => Set.pi Set.univ K :=
  rfl

/-- Evaluation of `GameTheory.augmentedStrategySet` at an original player `some ν`. -/
@[simp, grind =]
theorem augmentedStrategySet_some (K : ∀ ν, Set (E ν)) (X : ∀ ν, (∀ μ, E μ) → Set (E ν))
    (ν : N) :
    augmentedStrategySet K X (some ν) = convexHull ℝ (K ν ∪ ⋃ x ∈ Set.pi Set.univ K, X ν x) :=
  rfl

/-- Evaluation of `GameTheory.augmentedStrategySet` at the extra player `none`. -/
@[simp, grind =]
theorem augmentedStrategySet_none (K : ∀ ν, Set (E ν)) (X : ∀ ν, (∀ μ, E μ) → Set (E ν)) :
    augmentedStrategySet K X none = Set.pi Set.univ K :=
  rfl

/-- Any augmented profile in `Set.pi Set.univ (augmentedStrategySet K X)` has `augmentedLast`
component in `Set.pi Set.univ K`. -/
theorem augmentedLast_mem_pi_of_mem_pi_augmentedStrategySet {K : ∀ ν, Set (E ν)}
    {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {xHat : ∀ μ : Option N, augmentedSpace E μ}
    (hxHat : xHat ∈ Set.pi Set.univ (augmentedStrategySet K X)) :
    augmentedLast xHat ∈ Set.pi Set.univ K :=
  hxHat none (Set.mem_univ none)

/-- `augmentedLast` maps `Set.pi Set.univ (augmentedStrategySet K X)` into `Set.pi Set.univ K`. -/
theorem mapsTo_augmentedLast_pi_augmentedStrategySet (K : ∀ ν, Set (E ν))
    (X : ∀ ν, (∀ μ, E μ) → Set (E ν)) :
    MapsTo (augmentedLast (E := E))
      (Set.pi Set.univ (augmentedStrategySet K X)) (Set.pi Set.univ K) :=
  fun _ hxHat ↦ augmentedLast_mem_pi_of_mem_pi_augmentedStrategySet hxHat

end StrategyAndConstraint

section ConstraintAndLoss

/-- Constraint correspondence `X̂_μ` of player `μ : Option N` in the augmented `(p + 1)`-player
game: `X ν (augmentedLast xHat)` for `μ = some ν`, and the constant correspondence
`Set.pi Set.univ K` for `μ = none`. -/
def augmentedConstraint (K : ∀ ν, Set (E ν)) (X : ∀ ν, (∀ μ, E μ) → Set (E ν)) :
    ∀ μ : Option N, (∀ ρ, augmentedSpace E ρ) → Set (augmentedSpace E μ)
  | some ν, xHat => X ν (augmentedLast xHat)
  | none, _ => Set.pi Set.univ K

/-- Definitional unfolding of `GameTheory.augmentedConstraint`. -/
theorem augmentedConstraint_def (K : ∀ ν, Set (E ν)) (X : ∀ ν, (∀ μ, E μ) → Set (E ν))
    (μ : Option N) (xHat : ∀ ρ, augmentedSpace E ρ) :
    augmentedConstraint K X μ xHat =
      match μ with
      | some ν => X ν (augmentedLast xHat)
      | none => Set.pi Set.univ K := by
  cases μ <;> rfl

/-- Evaluation of `GameTheory.augmentedConstraint` at an original player `some ν`. -/
@[simp, grind =]
theorem augmentedConstraint_some (K : ∀ ν, Set (E ν)) (X : ∀ ν, (∀ μ, E μ) → Set (E ν))
    (ν : N) (xHat : ∀ ρ, augmentedSpace E ρ) :
    augmentedConstraint K X (some ν) xHat = X ν (augmentedLast xHat) :=
  rfl

/-- Evaluation of `GameTheory.augmentedConstraint` at the extra player `none`. -/
@[simp, grind =]
theorem augmentedConstraint_none (K : ∀ ν, Set (E ν)) (X : ∀ ν, (∀ μ, E μ) → Set (E ν))
    (xHat : ∀ ρ, augmentedSpace E ρ) :
    augmentedConstraint K X none xHat = Set.pi Set.univ K :=
  rfl

section Loss

variable [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]

/-- Loss function `θ̂_μ` of player `μ : Option N` in the augmented `(p + 1)`-player game:
`θ ν (augmentedBase xHat)` for `μ = some ν`, and `p (augmentedBase xHat - augmentedLast xHat)` for
`μ = none`. -/
def augmentedLoss (p : Seminorm ℝ (∀ ν, E ν)) (θ : N → (∀ ν, E ν) → ℝ) :
    Option N → (∀ ρ, augmentedSpace E ρ) → ℝ
  | some ν, xHat => θ ν (augmentedBase xHat)
  | none, xHat => p (augmentedBase xHat - augmentedLast xHat)

/-- Definitional unfolding of `GameTheory.augmentedLoss`. -/
theorem augmentedLoss_def (p : Seminorm ℝ (∀ ν, E ν)) (θ : N → (∀ ν, E ν) → ℝ)
    (μ : Option N) (xHat : ∀ ρ, augmentedSpace E ρ) :
    augmentedLoss p θ μ xHat =
      match μ with
      | some ν => θ ν (augmentedBase xHat)
      | none => p (augmentedBase xHat - augmentedLast xHat) := by
  cases μ <;> rfl

/-- Evaluation of `GameTheory.augmentedLoss` at an original player `some ν`. -/
@[simp, grind =]
theorem augmentedLoss_some (p : Seminorm ℝ (∀ ν, E ν)) (θ : N → (∀ ν, E ν) → ℝ)
    (ν : N) (xHat : ∀ ρ, augmentedSpace E ρ) :
    augmentedLoss p θ (some ν) xHat = θ ν (augmentedBase xHat) :=
  rfl

/-- Evaluation of `GameTheory.augmentedLoss` at the extra player `none`. -/
@[simp, grind =]
theorem augmentedLoss_none (p : Seminorm ℝ (∀ ν, E ν)) (θ : N → (∀ ν, E ν) → ℝ)
    (xHat : ∀ ρ, augmentedSpace E ρ) :
    augmentedLoss p θ none xHat = p (augmentedBase xHat - augmentedLast xHat) :=
  rfl

end Loss

end ConstraintAndLoss

end AugmentedGame

/-! ### 4. Equivalence Between Projected Solutions and Augmented GNEPs -/

section ReformulationEquivalence

variable {N : Type u} {E : N → Type u} [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]

/-- If `xHat` is a generalized Nash equilibrium of the augmented `(p + 1)`-player game, then its
extra-player component `augmentedLast xHat` is a `p`-projected solution of the original game. -/
theorem mem_psgnepSet_of_mem_gnepSet_augmented {p : Seminorm ℝ (∀ ν, E ν)}
    {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ ν, E ν) → ℝ}
    {xHat : ∀ μ : Option N, augmentedSpace E μ}
    (hxHat : xHat ∈ gnepSet (augmentedStrategySet K X) (augmentedConstraint K X)
      (augmentedLoss p θ)) :
    augmentedLast xHat ∈ psgnepSet p K X θ := by
  rw [mem_gnepSet_iff] at hxHat
  rcases hxHat with ⟨hxHat_pi, hxHat_eq⟩
  have hlastK : augmentedLast xHat ∈ Set.pi Set.univ K :=
    augmentedLast_mem_pi_of_mem_pi_augmentedStrategySet hxHat_pi
  refine mem_psgnepSet_iff.mpr ⟨hlastK, augmentedBase xHat, ?_, ?_, ?_⟩
  · refine mem_jointConstraint_iff.mpr fun ν ↦ ?_
    exact (hxHat_eq (some ν)).1
  · refine Seminorm.mem_projSet_iff.mpr ⟨hlastK, fun z hzK ↦ ?_⟩
    have hzK' : z ∈ augmentedConstraint K X none xHat := hzK
    have hnone := (hxHat_eq none).2 z hzK'
    rw [augmentedLoss_none, augmentedLoss_none, augmentedBase_updateStrategy_none,
      augmentedLast_updateStrategy_none] at hnone
    exact hnone
  · refine mem_nepSet_iff.mpr ⟨fun ν _ ↦ ?_, fun ν z hzX ↦ ?_⟩
    · exact (hxHat_eq (some ν)).1
    · have hzX' : z ∈ augmentedConstraint K X (some ν) xHat := hzX
      have hsome := (hxHat_eq (some ν)).2 z hzX'
      rw [augmentedLoss_some, augmentedLoss_some, augmentedBase_updateStrategy_some] at hsome
      exact hsome

/-- If `x` is a `p`-projected solution of the original game, then there exists `y : ∀ ν, E ν`
such that `mkAugmentedProfile y x` is a generalized Nash equilibrium of the augmented
`(p + 1)`-player game. -/
theorem exists_mem_gnepSet_augmented_of_mem_psgnepSet {p : Seminorm ℝ (∀ ν, E ν)}
    {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ ν, E ν) → ℝ}
    {x : ∀ ν, E ν} (hx : x ∈ psgnepSet p K X θ) :
    ∃ y : ∀ ν, E ν,
      mkAugmentedProfile y x ∈
        gnepSet (augmentedStrategySet K X) (augmentedConstraint K X) (augmentedLoss p θ) := by
  rw [mem_psgnepSet_iff] at hx
  rcases hx with ⟨hxK, y, hyX, hx_proj, hy_nep⟩
  rw [mem_jointConstraint_iff] at hyX
  rw [Seminorm.mem_projSet_iff] at hx_proj
  rw [mem_nepSet_iff] at hy_nep
  refine ⟨y, mem_gnepSet_iff.mpr ⟨fun μ _ ↦ ?_, fun μ ↦ ?_⟩⟩
  · cases μ with
    | some ν =>
      have hmem : y ν ∈ convexHull ℝ (K ν ∪ ⋃ x' ∈ Set.pi Set.univ K, X ν x') :=
        subset_convexHull ℝ _ (Or.inr (Set.mem_biUnion hxK (hyX ν)))
      exact hmem
    | none => exact hxK
  · cases μ with
    | some ν =>
      refine ⟨hyX ν, fun (z : E ν) hz ↦ ?_⟩
      have hle : θ ν y ≤ θ ν (updateStrategy y ν z) := hy_nep.2 ν z hz
      have hbase : augmentedBase (mkAugmentedProfile y x) = y :=
        augmentedBase_mkAugmentedProfile y x
      have hupd : augmentedBase (updateStrategy (mkAugmentedProfile y x) (some ν) z) =
          updateStrategy y ν z := by
        rw [augmentedBase_updateStrategy_some, hbase]
      change θ ν (augmentedBase (mkAugmentedProfile y x)) ≤
        θ ν (augmentedBase (updateStrategy (mkAugmentedProfile y x) (some ν) z))
      rw [hbase, hupd]
      exact hle
    | none =>
      refine ⟨hxK, fun (z : ∀ ν, E ν) hz ↦ ?_⟩
      have hle : p (y - x) ≤ p (y - z) := hx_proj.2 z hz
      have hbase : augmentedBase (mkAugmentedProfile y x) = y :=
        augmentedBase_mkAugmentedProfile y x
      have hlast : augmentedLast (mkAugmentedProfile y x) = x :=
        augmentedLast_mkAugmentedProfile y x
      have hupdB : augmentedBase (updateStrategy (mkAugmentedProfile y x) none z) = y := by
        rw [augmentedBase_updateStrategy_none, hbase]
      have hupdL : augmentedLast (updateStrategy (mkAugmentedProfile y x) none z) = z :=
        augmentedLast_updateStrategy_none _ z
      change p (augmentedBase (mkAugmentedProfile y x) - augmentedLast (mkAugmentedProfile y x)) ≤
        p (augmentedBase (updateStrategy (mkAugmentedProfile y x) none z) -
          augmentedLast (updateStrategy (mkAugmentedProfile y x) none z))
      rw [hbase, hlast, hupdB, hupdL]
      exact hle

/-- Exact image characterization of `psgnepSet`: `augmentedLast` maps the generalized Nash
equilibrium set of the augmented `(p + 1)`-player game onto `psgnepSet p K X θ`. -/
theorem image_augmentedLast_gnepSet_eq_psgnepSet (p : Seminorm ℝ (∀ ν, E ν))
    (K : ∀ ν, Set (E ν)) (X : ∀ ν, (∀ μ, E μ) → Set (E ν)) (θ : N → (∀ ν, E ν) → ℝ) :
    augmentedLast ''
        gnepSet (augmentedStrategySet K X) (augmentedConstraint K X) (augmentedLoss p θ) =
      psgnepSet p K X θ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨xHat, hxHat, rfl⟩
    exact mem_psgnepSet_of_mem_gnepSet_augmented hxHat
  · intro x hx
    obtain ⟨y, hy⟩ := exists_mem_gnepSet_augmented_of_mem_psgnepSet hx
    exact ⟨mkAugmentedProfile y x, hy, augmentedLast_mkAugmentedProfile y x⟩

end ReformulationEquivalence

/-! ### 5. Regularity Transfer and Existence Reduction -/

section RegularityTransfer

variable {N : Type u} {E : N → Type u}

/-- Convexity transfer: if every `K ν` is convex over `ℝ`, then `augmentedStrategySet K X μ` is
convex over `ℝ` for every `μ : Option N`. -/
theorem convex_augmentedStrategySet [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]
    {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)}
    (hK_conv : ∀ ν, Convex ℝ (K ν)) :
    ∀ μ, Convex ℝ (augmentedStrategySet K X μ) := by
  intro μ
  cases μ with
  | some ν =>
    rw [augmentedStrategySet_some]
    exact convex_convexHull ℝ _
  | none =>
    rw [augmentedStrategySet_none]
    exact convex_pi fun ν _ ↦ hK_conv ν

/-- Compactness transfer: if each `K ν` is compact and each `X ν` is upper hemicontinuous on
`Set.pi Set.univ K` with compact values in a finite-dimensional real topological vector space `E ν`,
then `augmentedStrategySet K X μ` is compact for every `μ : Option N`. -/
theorem isCompact_augmentedStrategySet [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]
    [∀ ν, TopologicalSpace (E ν)] [∀ ν, IsTopologicalAddGroup (E ν)] [∀ ν, ContinuousSMul ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)] {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)}
    (hK_cpt : ∀ ν, IsCompact (K ν))
    (hX_uhc : ∀ ν, UpperHemicontinuousOn (X ν) (Set.pi Set.univ K))
    (hX_cpt : ∀ ν, ∀ x ∈ Set.pi Set.univ K, IsCompact (X ν x)) :
    ∀ μ, IsCompact (augmentedStrategySet K X μ) := by
  intro μ
  cases μ with
  | some ν =>
    rw [augmentedStrategySet_some]
    have hImg : IsCompact (⋃ x ∈ Set.pi Set.univ K, X ν x) :=
      (isCompact_univ_pi hK_cpt).biUnion_of_upperHemicontinuousOn (hX_uhc ν) (hX_cpt ν)
    exact ((hK_cpt ν).union hImg).convexHull
  | none =>
    rw [augmentedStrategySet_none]
    exact isCompact_univ_pi hK_cpt

/-- Nonemptiness transfer: if every `K ν` is nonempty, then `augmentedStrategySet K X μ` is
nonempty for every `μ : Option N`. -/
theorem nonempty_augmentedStrategySet [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]
    {K : ∀ ν, Set (E ν)} (X : ∀ ν, (∀ μ, E μ) → Set (E ν))
    (hK_ne : ∀ ν, (K ν).Nonempty) :
    ∀ μ, (augmentedStrategySet K X μ).Nonempty := by
  intro μ
  cases μ with
  | some ν =>
    have hsub : K ν ⊆ convexHull ℝ (K ν ∪ ⋃ x ∈ Set.pi Set.univ K, X ν x) :=
      Set.subset_union_left.trans (subset_convexHull ℝ _)
    exact (hK_ne ν).mono hsub
  | none =>
    rw [augmentedStrategySet_none]
    exact Set.univ_pi_nonempty_iff.mpr hK_ne

/-- Unconditional self-map containment: for every `μ : Option N` and every
`xHat ∈ Set.pi Set.univ (augmentedStrategySet K X)`, `augmentedConstraint K X μ xHat` is contained
in `augmentedStrategySet K X μ`. -/
theorem augmentedConstraint_subset_augmentedStrategySet [∀ ν, AddCommGroup (E ν)]
    [∀ ν, Module ℝ (E ν)] (K : ∀ ν, Set (E ν)) (X : ∀ ν, (∀ μ, E μ) → Set (E ν)) :
    ∀ μ, ∀ xHat ∈ Set.pi Set.univ (augmentedStrategySet K X),
      augmentedConstraint K X μ xHat ⊆ augmentedStrategySet K X μ := by
  intro μ xHat hxHat
  cases μ with
  | some ν =>
    rw [augmentedConstraint_some, augmentedStrategySet_some]
    have hlastK := augmentedLast_mem_pi_of_mem_pi_augmentedStrategySet hxHat
    exact (Set.subset_biUnion_of_mem hlastK).trans
      (Set.subset_union_right.trans (subset_convexHull ℝ _))
  | none => exact Subset.rfl

/-- Upper hemicontinuity transfer for `augmentedConstraint`: if each `X ν` is upper
hemicontinuous on `Set.pi Set.univ K`, then `augmentedConstraint K X μ` is upper hemicontinuous
on `Set.pi Set.univ (augmentedStrategySet K X)` for every `μ : Option N`. -/
theorem upperHemicontinuousOn_augmentedConstraint [∀ ν, AddCommGroup (E ν)]
    [∀ ν, Module ℝ (E ν)] [∀ ν, TopologicalSpace (E ν)]
    {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)}
    (hX_uhc : ∀ ν, UpperHemicontinuousOn (X ν) (Set.pi Set.univ K)) :
    ∀ μ, UpperHemicontinuousOn (augmentedConstraint K X μ)
      (Set.pi Set.univ (augmentedStrategySet K X)) := by
  intro μ
  cases μ with
  | some ν =>
    exact (hX_uhc ν).comp continuous_augmentedLast.continuousOn
      (mapsTo_augmentedLast_pi_augmentedStrategySet K X)
  | none => exact UpperHemicontinuousOn.const

/-- Lower hemicontinuity transfer for `augmentedConstraint`: if each `X ν` is lower
hemicontinuous on `Set.pi Set.univ K`, then `augmentedConstraint K X μ` is lower hemicontinuous
on `Set.pi Set.univ (augmentedStrategySet K X)` for every `μ : Option N`. -/
theorem lowerHemicontinuousOn_augmentedConstraint [∀ ν, AddCommGroup (E ν)]
    [∀ ν, Module ℝ (E ν)] [∀ ν, TopologicalSpace (E ν)]
    {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)}
    (hX_lhc : ∀ ν, LowerHemicontinuousOn (X ν) (Set.pi Set.univ K)) :
    ∀ μ, LowerHemicontinuousOn (augmentedConstraint K X μ)
      (Set.pi Set.univ (augmentedStrategySet K X)) := by
  intro μ
  cases μ with
  | some ν =>
    exact (hX_lhc ν).comp continuous_augmentedLast.continuousOn
      (mapsTo_augmentedLast_pi_augmentedStrategySet K X)
  | none => exact LowerHemicontinuousOn.const

/-- Convexity transfer for values of `augmentedConstraint`: if every `K ν` is convex and each
`X ν x` is convex on `Set.pi Set.univ K`, then `augmentedConstraint K X μ xHat` is convex for every
`μ : Option N` and `xHat ∈ Set.pi Set.univ (augmentedStrategySet K X)`. -/
theorem convex_augmentedConstraint [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]
    {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)}
    (hK_conv : ∀ ν, Convex ℝ (K ν))
    (hX_conv : ∀ ν, ∀ x ∈ Set.pi Set.univ K, Convex ℝ (X ν x)) :
    ∀ μ, ∀ xHat ∈ Set.pi Set.univ (augmentedStrategySet K X),
      Convex ℝ (augmentedConstraint K X μ xHat) := by
  intro μ xHat hxHat
  cases μ with
  | some ν =>
    rw [augmentedConstraint_some]
    exact hX_conv ν (augmentedLast xHat) (augmentedLast_mem_pi_of_mem_pi_augmentedStrategySet hxHat)
  | none =>
    rw [augmentedConstraint_none]
    exact convex_pi fun ν _ ↦ hK_conv ν

/-- Compactness transfer for values of `augmentedConstraint`: if every `K ν` is compact and each
`X ν x` is compact on `Set.pi Set.univ K`, then `augmentedConstraint K X μ xHat` is compact for
every `μ : Option N` and `xHat ∈ Set.pi Set.univ (augmentedStrategySet K X)`. -/
theorem isCompact_augmentedConstraint [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]
    [∀ ν, TopologicalSpace (E ν)] {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)}
    (hK_cpt : ∀ ν, IsCompact (K ν))
    (hX_cpt : ∀ ν, ∀ x ∈ Set.pi Set.univ K, IsCompact (X ν x)) :
    ∀ μ, ∀ xHat ∈ Set.pi Set.univ (augmentedStrategySet K X),
      IsCompact (augmentedConstraint K X μ xHat) := by
  intro μ xHat hxHat
  cases μ with
  | some ν =>
    rw [augmentedConstraint_some]
    exact hX_cpt ν (augmentedLast xHat) (augmentedLast_mem_pi_of_mem_pi_augmentedStrategySet hxHat)
  | none =>
    rw [augmentedConstraint_none]
    exact isCompact_univ_pi hK_cpt

/-- Nonemptiness transfer for values of `augmentedConstraint`: if every `K ν` is nonempty and each
`X ν x` is nonempty on `Set.pi Set.univ K`, then `augmentedConstraint K X μ xHat` is nonempty for
every `μ : Option N` and `xHat ∈ Set.pi Set.univ (augmentedStrategySet K X)`. -/
theorem nonempty_augmentedConstraint [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]
    {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)}
    (hK_ne : ∀ ν, (K ν).Nonempty)
    (hX_ne : ∀ ν, ∀ x ∈ Set.pi Set.univ K, (X ν x).Nonempty) :
    ∀ μ, ∀ xHat ∈ Set.pi Set.univ (augmentedStrategySet K X),
      (augmentedConstraint K X μ xHat).Nonempty := by
  intro μ xHat hxHat
  cases μ with
  | some ν =>
    rw [augmentedConstraint_some]
    exact hX_ne ν (augmentedLast xHat) (augmentedLast_mem_pi_of_mem_pi_augmentedStrategySet hxHat)
  | none =>
    rw [augmentedConstraint_none]
    exact Set.univ_pi_nonempty_iff.mpr hK_ne

/-- Pseudo-continuity transfer for `augmentedLoss`: if `N` is finite, each `E ν` is a
finite-dimensional Hausdorff real topological vector space, and each `θ ν` is pseudo-continuous,
then `augmentedLoss p θ μ` is pseudo-continuous for every `μ : Option N`. -/
theorem isPseudocontinuous_augmentedLoss [Finite N] [∀ ν, AddCommGroup (E ν)]
    [∀ ν, Module ℝ (E ν)] [∀ ν, TopologicalSpace (E ν)] [∀ ν, IsTopologicalAddGroup (E ν)]
    [∀ ν, ContinuousSMul ℝ (E ν)] [∀ ν, T2Space (E ν)] [∀ ν, FiniteDimensional ℝ (E ν)]
    (p : Seminorm ℝ (∀ ν, E ν)) (θ : N → (∀ ν, E ν) → ℝ)
    (hθ_pc : ∀ ν, IsPseudocontinuous (θ ν)) :
    ∀ μ, IsPseudocontinuous (augmentedLoss p θ μ) := by
  intro μ
  cases μ with
  | some ν => exact (hθ_pc ν).comp_continuous continuous_augmentedBase
  | none =>
    have hcont :
        Continuous (fun xHat : ∀ ρ : Option N, augmentedSpace E ρ ↦
          p (augmentedBase xHat - augmentedLast xHat)) :=
      (Seminorm.continuous_of_finiteDimensional p).comp
        (continuous_augmentedBase.sub continuous_augmentedLast)
    exact hcont.isPseudocontinuous

private lemma quasiconvexOn_seminorm_sub_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Seminorm ℝ V) (y : V) :
    QuasiconvexOn ℝ Set.univ (fun z : V ↦ p (y - z)) := by
  refine ConvexOn.quasiconvexOn ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hsub : y - (a • z₁ + b • z₂) = a • (y - z₁) + b • (y - z₂) := by
    calc
      y - (a • z₁ + b • z₂) = (a + b) • y - (a • z₁ + b • z₂) := by rw [hab, one_smul]
      _ = a • (y - z₁) + b • (y - z₂) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  calc
    p (y - (a • z₁ + b • z₂)) = p (a • (y - z₁) + b • (y - z₂)) := by rw [hsub]
    _ ≤ p (a • (y - z₁)) + p (b • (y - z₂)) := map_add_le_add p _ _
    _ = a * p (y - z₁) + b * p (y - z₂) := by
      simp only [map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Unilateral quasiconvexity transfer for `augmentedLoss`: if each `θ ν` is unilaterally
quasiconvex on `Set.univ`, then `z ↦ augmentedLoss p θ μ (updateStrategy xHat μ z)` is
quasiconvex on `Set.univ` for every `μ : Option N` and `xHat : ∀ ρ, augmentedSpace E ρ`. -/
theorem quasiconvexOn_augmentedLoss [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]
    (p : Seminorm ℝ (∀ ν, E ν)) (θ : N → (∀ ν, E ν) → ℝ)
    (hθ_qc : ∀ ν (x : ∀ μ, E μ), QuasiconvexOn ℝ Set.univ (fun z ↦ θ ν (updateStrategy x ν z))) :
    ∀ μ (xHat : ∀ ρ, augmentedSpace E ρ),
      QuasiconvexOn ℝ Set.univ (fun z ↦ augmentedLoss p θ μ (updateStrategy xHat μ z)) := by
  intro μ xHat
  cases μ with
  | some ν =>
    have heq : (fun z : E ν ↦ augmentedLoss p θ (some ν) (updateStrategy xHat (some ν) z)) =
        fun z : E ν ↦ θ ν (updateStrategy (augmentedBase xHat) ν z) := by
      ext z
      rw [augmentedLoss_some, augmentedBase_updateStrategy_some]
    have hq : QuasiconvexOn ℝ Set.univ
        (fun z : E ν ↦ θ ν (updateStrategy (augmentedBase xHat) ν z)) :=
      hθ_qc ν (augmentedBase xHat)
    rw [← heq] at hq
    exact hq
  | none =>
    have heq : (fun z : ∀ ν, E ν ↦ augmentedLoss p θ none (updateStrategy xHat none z)) =
        fun z : ∀ ν, E ν ↦ p (augmentedBase xHat - z) := by
      ext z
      rw [augmentedLoss_none, augmentedBase_updateStrategy_none, augmentedLast_updateStrategy_none]
    have hq : QuasiconvexOn ℝ Set.univ (fun z : ∀ ν, E ν ↦ p (augmentedBase xHat - z)) :=
      quasiconvexOn_seminorm_sub_left p (augmentedBase xHat)
    rw [← heq] at hq
    exact hq

/-- Reduction from Arrow–Debreu pseudo-continuous generalized Nash equilibrium existence to
compact projected solution existence via the augmented `(p + 1)`-player game over `Option N`. -/
theorem compactProjectedSolutionExistence_of_arrowDebreuPseudocontinuousGNEP :
    ArrowDebreuPseudocontinuousGNEP.{u} → CompactProjectedSolutionExistence.{u} := by
  rw [arrowDebreuPseudocontinuousGNEP_def, compactProjectedSolutionExistence_def]
  intro hCor N _ _ E _ _ _ p _ K X θ hK_conv hK_cpt hK_ne hX_uhc hX_lhc hX_conv hX_cpt hX_ne
    hθ_pc hθ_qc
  obtain ⟨xHat, hxHat⟩ := hCor (N := Option N) (E := augmentedSpace E)
    (K := augmentedStrategySet K X) (X := augmentedConstraint K X) (θ := augmentedLoss p θ)
    (convex_augmentedStrategySet hK_conv)
    (isCompact_augmentedStrategySet hK_cpt hX_uhc hX_cpt)
    (nonempty_augmentedStrategySet X hK_ne)
    (augmentedConstraint_subset_augmentedStrategySet K X)
    (upperHemicontinuousOn_augmentedConstraint hX_uhc)
    (lowerHemicontinuousOn_augmentedConstraint hX_lhc)
    (convex_augmentedConstraint hK_conv hX_conv)
    (isCompact_augmentedConstraint hK_cpt hX_cpt)
    (nonempty_augmentedConstraint hK_ne hX_ne)
    (isPseudocontinuous_augmentedLoss p θ hθ_pc)
    (quasiconvexOn_augmentedLoss p θ hθ_qc)
  exact ⟨augmentedLast xHat, mem_psgnepSet_of_mem_gnepSet_augmented hxHat⟩

end RegularityTransfer

end Papers.«arxiv_2307_13171»
