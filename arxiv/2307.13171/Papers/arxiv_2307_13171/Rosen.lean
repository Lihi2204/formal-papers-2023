module

public import Papers.arxiv_2307_13171.Defs

/-!
# Rosen Coupled-Constraint Generalized Nash Games and Equivalence with Projected Solutions

This module formalizes Subsection 3.2 ("The jointly convex case") of Carlos Calderón and John
Cotrina, *Remarks on projected solutions for generalized Nash games*
(`main.tex`):

1. **Rosen coupled-constraint GNEP and slice correspondences**: `GameTheory.rosenGnepSet`
   formalizes generalized Nash equilibria in the sense of Rosen on a shared coupled feasible set
   `X : Set (∀ ν, E ν)`. `GameTheory.rosenCoordProj` defines the coordinate projections
   $K_\nu$, `GameTheory.rosenSlice` defines the unilateral slice map $X_\nu(x)$, and
   `GameTheory.rosenPsgnepSet` defines the corresponding projected solution set onto `X` with
   respect to a real seminorm `p`.
2. **Barycentric slice identity and equality of solution sets**: for a finite nonempty player set
   `N` and a definite real seminorm `p` (`∀ v, p v = 0 → v = 0`) on `∀ ν, E ν`, the identity
   `∑ ν, updateStrategy x ν (y ν) = y + ((Fintype.card N : ℝ) - 1) • x` expresses any convex
   combination `t • x + (1 - t) • y` with `(Fintype.card N - 1 : ℝ) / Fintype.card N ≤ t ≤ 1`
   as a convex combination of `x ∈ X` and the slices `updateStrategy x ν (y ν) ∈ X`. When
   `t < 1`, this strictly contracts the `p`-distance to `y`, yielding `y = x` whenever
   `x ∈ p.projSet X y` and hence `rosenPsgnepSet p X θ = rosenGnepSet X θ` (with explicit
   `EuclideanSpace` specialization `rosenPsgnepSet_euclideanSpace_subset_rosenGnepSet`).
3. **Intended-domain non-product coupled witness**: on the coupled planar simplex
   `GameTheory.coupledSimplexSet`, we verify convexity, nonemptiness, failure of
   `jointConstraint (rosenSlice coupledSimplexSet)` to be a self-map of `coupledSimplexSet`, and
   exact equality `rosenPsgnepSet (euclideanProdSeminorm _) coupledSimplexSet (fun ν x ↦ x ν) = {0}`
   and `rosenGnepSet coupledSimplexSet (fun ν x ↦ x ν) = {0}`.

## Main declarations

- `GameTheory.rosenGnepSet`, `GameTheory.rosenGnepSet_def`, `GameTheory.mem_rosenGnepSet_iff`,
  `GameTheory.mem_of_mem_rosenGnepSet`: Rosen coupled-constraint GNEP solution set.
- `GameTheory.rosenCoordProj`, `GameTheory.rosenCoordProj_def`,
  `GameTheory.mem_rosenCoordProj_iff`, `GameTheory.subset_pi_rosenCoordProj`,
  `GameTheory.convex_rosenCoordProj`, `GameTheory.nonempty_rosenCoordProj`: coordinate
  projections $K_\nu$ of the shared feasible set `X`.
- `GameTheory.rosenSlice`, `GameTheory.rosenSlice_def`, `GameTheory.mem_rosenSlice_iff`,
  `GameTheory.self_mem_rosenSlice`, `GameTheory.rosenSlice_subset_rosenCoordProj`,
  `GameTheory.convex_rosenSlice`, `GameTheory.mem_rosenGnepSet_iff_mem_nepSet_rosenSlice`:
  unilateral slice correspondences $X_\nu(x)$ and fixed-slice NEP equivalence.
- `GameTheory.rosenPsgnepSet`, `GameTheory.rosenPsgnepSet_def`,
  `GameTheory.mem_rosenPsgnepSet_iff`, `GameTheory.mem_of_mem_rosenPsgnepSet`,
  `GameTheory.mem_rosenPsgnepSet_iff_exists_nepSet`,
  `GameTheory.rosenGnepSet_subset_rosenPsgnepSet`: projected solutions onto the coupled feasible
  set `X`.
- `GameTheory.sum_updateStrategy_eq`, `GameTheory.convex_combo_mem_of_mem_rosenSlice`,
  `GameTheory.seminorm_sub_convex_combo_of_nonneg`,
  `GameTheory.mem_and_seminorm_sub_of_mem_jointConstraint_rosenSlice`,
  `GameTheory.eq_of_mem_jointConstraint_rosenSlice_of_mem_projSet`,
  `GameTheory.not_exists_ne_mem_rosenSlice_projSet`,
  `GameTheory.rosenPsgnepSet_subset_rosenGnepSet`, `GameTheory.rosenPsgnepSet_eq_rosenGnepSet`,
  `GameTheory.rosenPsgnepSet_euclideanSpace_subset_rosenGnepSet`,
  `GameTheory.rosenPsgnepSet_euclideanSpace_eq_rosenGnepSet`: barycentric slice identity and
  coincidence of projected solutions and Rosen equilibria.
- `GameTheory.coupledSimplexSet`, `GameTheory.coupledSimplexSet_def`,
  `GameTheory.mem_coupledSimplexSet_iff`, `GameTheory.convex_coupledSimplexSet`,
  `GameTheory.nonempty_coupledSimplexSet`, `GameTheory.zero_mem_coupledSimplexSet`,
  `GameTheory.ones_mem_jointConstraint_rosenSlice_coupledSimplexSet`,
  `GameTheory.ones_notMem_coupledSimplexSet`,
  `GameTheory.not_mapsTo_jointConstraint_rosenSlice_coupledSimplexSet`,
  `GameTheory.rosenGnepSet_coupledSimplexSet_coord`,
  `GameTheory.rosenPsgnepSet_coupledSimplexSet_coord`: non-product coupled simplex witness.

## Source correspondence

Anchored to `main.tex`:

- Subsection 3.2, `\label{RGNEP}` (`lines 302–333`): `GameTheory.rosenGnepSet`,
  `GameTheory.rosenCoordProj`, `GameTheory.rosenSlice`, `GameTheory.rosenPsgnepSet`, and
  `GameTheory.rosenGnepSet_subset_rosenPsgnepSet`.
- Subsection 3.2 (`line 327`): `GameTheory.coupledSimplexSet`,
  `GameTheory.not_mapsTo_jointConstraint_rosenSlice_coupledSimplexSet`,
  `GameTheory.rosenGnepSet_coupledSimplexSet_coord`, and
  `GameTheory.rosenPsgnepSet_coupledSimplexSet_coord`.
- Subsection 3.2 (`lines 383–408`): `Papers.«arxiv_2307_13171».sum_updateStrategy_eq`,
  `Papers.«arxiv_2307_13171».convex_combo_mem_of_mem_rosenSlice`,
  `Papers.«arxiv_2307_13171».eq_of_mem_jointConstraint_rosenSlice_of_mem_projSet`,
  `Papers.«arxiv_2307_13171».not_exists_ne_mem_rosenSlice_projSet`,
  `Papers.«arxiv_2307_13171».rosenPsgnepSet_subset_rosenGnepSet`,
  `Papers.«arxiv_2307_13171».rosenPsgnepSet_eq_rosenGnepSet`,
  `Papers.«arxiv_2307_13171».rosenPsgnepSet_euclideanSpace_subset_rosenGnepSet`, and
  `Papers.«arxiv_2307_13171».rosenPsgnepSet_euclideanSpace_eq_rosenGnepSet`.
-/

@[expose] public section

open Set

namespace Papers.«arxiv_2307_13171»

/-! ### 1. Rosen Coupled-Constraint GNEP and Slice Correspondences -/

section RosenDefinitions

variable {N : Type*} {E : N → Type*}

/-- Solution set of the coupled-constraint generalized Nash equilibrium problem in the sense of
Rosen on a shared feasible set `X : Set (∀ ν, E ν)` with player loss functions
`θ : N → (∀ ν, E ν) → ℝ`. -/
def rosenGnepSet (X : Set (∀ ν, E ν)) (θ : N → (∀ ν, E ν) → ℝ) : Set (∀ ν, E ν) :=
  {x | x ∈ X ∧ ∀ ν (yν : E ν), updateStrategy x ν yν ∈ X → θ ν x ≤ θ ν (updateStrategy x ν yν)}

/-- Definitional unfolding of `GameTheory.rosenGnepSet`. -/
theorem rosenGnepSet_def (X : Set (∀ ν, E ν)) (θ : N → (∀ ν, E ν) → ℝ) :
    rosenGnepSet X θ =
      {x | x ∈ X ∧
        ∀ ν (yν : E ν), updateStrategy x ν yν ∈ X → θ ν x ≤ θ ν (updateStrategy x ν yν)} :=
  rfl

/-- Membership characterization for `GameTheory.rosenGnepSet`. -/
@[simp, grind =]
theorem mem_rosenGnepSet_iff {X : Set (∀ ν, E ν)} {θ : N → (∀ ν, E ν) → ℝ} {x : ∀ ν, E ν} :
    x ∈ rosenGnepSet X θ ↔
      x ∈ X ∧ ∀ ν (yν : E ν), updateStrategy x ν yν ∈ X → θ ν x ≤ θ ν (updateStrategy x ν yν) :=
  Iff.rfl

/-- Every Rosen generalized Nash equilibrium in `rosenGnepSet X θ` belongs to `X`. -/
theorem mem_of_mem_rosenGnepSet {X : Set (∀ ν, E ν)} {θ : N → (∀ ν, E ν) → ℝ} {x : ∀ ν, E ν}
    (hx : x ∈ rosenGnepSet X θ) : x ∈ X :=
  hx.1

/-- Coordinate projection $K_\nu = \{x^\nu \mid x \in X\}$ of a coupled strategy set
`X : Set (∀ μ, E μ)` onto player `ν`'s strategy space `E ν`. -/
def rosenCoordProj (X : Set (∀ μ, E μ)) (ν : N) : Set (E ν) :=
  (fun x ↦ x ν) '' X

/-- Definitional unfolding of `GameTheory.rosenCoordProj`. -/
theorem rosenCoordProj_def (X : Set (∀ μ, E μ)) (ν : N) :
    rosenCoordProj X ν = (fun x ↦ x ν) '' X :=
  rfl

/-- Membership characterization for `GameTheory.rosenCoordProj`. -/
@[simp, grind =]
theorem mem_rosenCoordProj_iff {X : Set (∀ μ, E μ)} {ν : N} {yν : E ν} :
    yν ∈ rosenCoordProj X ν ↔ ∃ x ∈ X, x ν = yν :=
  Iff.rfl

/-- Every coupled feasible set `X` is contained in the Cartesian product `Set.pi Set.univ` of its
coordinate projections `rosenCoordProj X`. -/
theorem subset_pi_rosenCoordProj (X : Set (∀ μ, E μ)) :
    X ⊆ Set.pi Set.univ (rosenCoordProj X) :=
  fun x hx _ _ ↦ ⟨x, hx, rfl⟩

/-- Nonemptiness of the coordinate projection `rosenCoordProj X ν` when `X` is nonempty. -/
theorem nonempty_rosenCoordProj {X : Set (∀ μ, E μ)} (hX : X.Nonempty) (ν : N) :
    (rosenCoordProj X ν).Nonempty :=
  let ⟨x, hx⟩ := hX
  ⟨x ν, x, hx, rfl⟩

/-- Unilateral constraint slice $X_\nu(x) = \{y^\nu \in E_\nu \mid (y^\nu, x^{-\nu}) \in X\}$
induced by a coupled feasible set `X : Set (∀ μ, E μ)`. -/
def rosenSlice (X : Set (∀ μ, E μ)) (ν : N) (x : ∀ μ, E μ) : Set (E ν) :=
  {yν : E ν | updateStrategy x ν yν ∈ X}

/-- Definitional unfolding of `GameTheory.rosenSlice`. -/
theorem rosenSlice_def (X : Set (∀ μ, E μ)) (ν : N) (x : ∀ μ, E μ) :
    rosenSlice X ν x = {yν : E ν | updateStrategy x ν yν ∈ X} :=
  rfl

/-- Membership characterization for `GameTheory.rosenSlice`. -/
@[simp, grind =]
theorem mem_rosenSlice_iff {X : Set (∀ μ, E μ)} {ν : N} {x : ∀ μ, E μ} {yν : E ν} :
    yν ∈ rosenSlice X ν x ↔ updateStrategy x ν yν ∈ X :=
  Iff.rfl

/-- At `x ∈ X`, player `ν`'s coordinate `x ν` belongs to the slice `rosenSlice X ν x`. -/
theorem self_mem_rosenSlice {X : Set (∀ μ, E μ)} {ν : N} {x : ∀ μ, E μ} (hx : x ∈ X) :
    x ν ∈ rosenSlice X ν x := by
  simpa only [mem_rosenSlice_iff, updateStrategy_eq_self] using hx

/-- Every unilateral slice `rosenSlice X ν x` is contained in the coordinate projection
`rosenCoordProj X ν`. -/
theorem rosenSlice_subset_rosenCoordProj (X : Set (∀ μ, E μ)) (ν : N) (x : ∀ μ, E μ) :
    rosenSlice X ν x ⊆ rosenCoordProj X ν :=
  fun yν hy ↦ ⟨updateStrategy x ν yν, hy, updateStrategy_self x ν yν⟩

/-- Fixed-slice Nash equilibrium characterization of `rosenGnepSet`: `x ∈ rosenGnepSet X θ` if and
only if `x ∈ X` and `x ∈ nepSet (fun ν ↦ rosenSlice X ν x) θ`. -/
theorem mem_rosenGnepSet_iff_mem_nepSet_rosenSlice {X : Set (∀ μ, E μ)}
    {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ} :
    x ∈ rosenGnepSet X θ ↔ x ∈ X ∧ x ∈ nepSet (fun ν ↦ rosenSlice X ν x) θ := by
  rw [mem_rosenGnepSet_iff, mem_nepSet_iff]
  refine ⟨fun ⟨hxX, hopt⟩ ↦ ⟨hxX, ⟨fun ν _ ↦ self_mem_rosenSlice hxX, ?_⟩⟩, ?_⟩
  · intro ν yν hy
    exact hopt ν yν (mem_rosenSlice_iff.mp hy)
  · rintro ⟨hxX, _, hopt⟩
    exact ⟨hxX, fun ν yν hy ↦ hopt ν yν (mem_rosenSlice_iff.mpr hy)⟩

section Convexity

variable [∀ μ, AddCommMonoid (E μ)] [∀ μ, Module ℝ (E μ)]

/-- Convexity of each coordinate projection `rosenCoordProj X ν` when `X` is convex over `ℝ`. -/
theorem convex_rosenCoordProj {X : Set (∀ μ, E μ)} (hX : Convex ℝ X) (ν : N) :
    Convex ℝ (rosenCoordProj X ν) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨a • x + b • y, hX hx hy ha hb hab, rfl⟩

/-- Convexity of each unilateral slice `rosenSlice X ν x` when `X` is convex over `ℝ`. -/
theorem convex_rosenSlice {X : Set (∀ μ, E μ)} (hX : Convex ℝ X) (ν : N) (x : ∀ μ, E μ) :
    Convex ℝ (rosenSlice X ν x) := by
  classical
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_rosenSlice_iff] at hy₁ hy₂ ⊢
  have hcomb :
      updateStrategy x ν (a • y₁ + b • y₂) =
        a • updateStrategy x ν y₁ + b • updateStrategy x ν y₂ := by
    funext μ
    by_cases hμν : μ = ν
    · subst hμν
      simp only [updateStrategy_self, Pi.add_apply, Pi.smul_apply]
    · simp only [updateStrategy_of_ne hμν, Pi.add_apply, Pi.smul_apply]
      rw [← add_smul, hab, one_smul]
  rw [hcomb]
  exact hX hy₁ hy₂ ha hb hab

end Convexity

section ProjectedSolutions

variable [∀ μ, AddCommGroup (E μ)] [∀ μ, Module ℝ (E μ)]

/-- Projected solution set for a Rosen coupled-constraint game on `X : Set (∀ μ, E μ)` with
respect to a real seminorm `p` on `∀ μ, E μ`: profiles `x ∈ X` admitting
`y ∈ jointConstraint (rosenSlice X) x` such that `x ∈ p.projSet X y` and
`y ∈ nepSet (fun ν ↦ rosenSlice X ν x) θ`. -/
def rosenPsgnepSet (p : Seminorm ℝ (∀ μ, E μ)) (X : Set (∀ μ, E μ))
    (θ : N → (∀ μ, E μ) → ℝ) : Set (∀ μ, E μ) :=
  {x | x ∈ X ∧
    ∃ y ∈ jointConstraint (rosenSlice X) x,
      x ∈ p.projSet X y ∧ y ∈ nepSet (fun ν ↦ rosenSlice X ν x) θ}

/-- Definitional unfolding of `GameTheory.rosenPsgnepSet`. -/
theorem rosenPsgnepSet_def (p : Seminorm ℝ (∀ μ, E μ)) (X : Set (∀ μ, E μ))
    (θ : N → (∀ μ, E μ) → ℝ) :
    rosenPsgnepSet p X θ =
      {x | x ∈ X ∧
        ∃ y ∈ jointConstraint (rosenSlice X) x,
          x ∈ p.projSet X y ∧ y ∈ nepSet (fun ν ↦ rosenSlice X ν x) θ} :=
  rfl

/-- Membership characterization for `GameTheory.rosenPsgnepSet`. -/
@[simp, grind =]
theorem mem_rosenPsgnepSet_iff {p : Seminorm ℝ (∀ μ, E μ)} {X : Set (∀ μ, E μ)}
    {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ} :
    x ∈ rosenPsgnepSet p X θ ↔
      x ∈ X ∧
        ∃ y ∈ jointConstraint (rosenSlice X) x,
          x ∈ p.projSet X y ∧ y ∈ nepSet (fun ν ↦ rosenSlice X ν x) θ :=
  Iff.rfl

/-- Every projected solution in `rosenPsgnepSet p X θ` belongs to `X`. -/
theorem mem_of_mem_rosenPsgnepSet {p : Seminorm ℝ (∀ μ, E μ)} {X : Set (∀ μ, E μ)}
    {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ} (hx : x ∈ rosenPsgnepSet p X θ) : x ∈ X :=
  hx.1

/-- Reduced existential characterization of `rosenPsgnepSet`: `x ∈ rosenPsgnepSet p X θ` holds if
and only if there exists `y` such that `x ∈ p.projSet X y` and
`y ∈ nepSet (fun ν ↦ rosenSlice X ν x) θ`. -/
theorem mem_rosenPsgnepSet_iff_exists_nepSet {p : Seminorm ℝ (∀ μ, E μ)} {X : Set (∀ μ, E μ)}
    {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ} :
    x ∈ rosenPsgnepSet p X θ ↔
      ∃ y, x ∈ p.projSet X y ∧ y ∈ nepSet (fun ν ↦ rosenSlice X ν x) θ :=
  ⟨fun ⟨_, y, _, hx_proj, hy_nep⟩ ↦ ⟨y, hx_proj, hy_nep⟩,
    fun ⟨y, hx_proj, hy_nep⟩ ↦
      ⟨p.projSet_subset X y hx_proj, y,
        mem_jointConstraint_iff.mpr fun ν ↦ mem_pi_of_mem_nepSet hy_nep ν (Set.mem_univ ν),
        hx_proj, hy_nep⟩⟩

/-- Every Rosen generalized Nash equilibrium is a projected solution onto `X` (witnessed by
`y = x`) for any real seminorm `p` on `∀ μ, E μ`. -/
theorem rosenGnepSet_subset_rosenPsgnepSet (p : Seminorm ℝ (∀ μ, E μ)) (X : Set (∀ μ, E μ))
    (θ : N → (∀ μ, E μ) → ℝ) :
    rosenGnepSet X θ ⊆ rosenPsgnepSet p X θ := by
  intro x hx
  obtain ⟨hxX, hx_nep⟩ := mem_rosenGnepSet_iff_mem_nepSet_rosenSlice.mp hx
  exact mem_rosenPsgnepSet_iff_exists_nepSet.mpr ⟨x, p.self_mem_projSet hxX, hx_nep⟩

end ProjectedSolutions

end RosenDefinitions

/-! ### 2. Barycentric Slice Identity and Projected-to-Rosen Equivalence -/

section BarycentricSlice

/-- Residual identity along the segment `t • x + (1 - t) • y`: `y - (t • x + (1 - t) • y)`
equals `t • (y - x)`, so any real seminorm `p` scales the residual by `t` when `0 ≤ t`. -/
theorem seminorm_sub_convex_combo_of_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Seminorm ℝ V) (x y : V) {t : ℝ} (ht : 0 ≤ t) :
    p (y - (t • x + (1 - t) • y)) = t * p (y - x) := by
  have hsub : y - (t • x + (1 - t) • y) = t • (y - x) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hsub, map_smul_eq_mul, Real.norm_of_nonneg ht]

section FintypePlayers

variable {N : Type*} [Fintype N] {E : N → Type*}
  [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]

/-- Exact coordinate sum identity for unilateral slice replacements: summing
`updateStrategy x ν (y ν)` over all players `ν : N` equals `y + ((Fintype.card N : ℝ) - 1) • x`. -/
theorem sum_updateStrategy_eq (x y : ∀ ν, E ν) :
    ∑ ν : N, updateStrategy x ν (y ν) = y + ((Fintype.card N : ℝ) - 1) • x := by
  classical
  funext μ
  rw [Finset.sum_apply, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ μ),
    updateStrategy_self]
  have hrest : ∑ ν ∈ Finset.univ \ ({μ} : Finset N), updateStrategy x ν (y ν) μ =
      ∑ _ ∈ Finset.univ \ ({μ} : Finset N), x μ :=
    Finset.sum_congr rfl fun ν hν ↦
      updateStrategy_of_ne fun hEq ↦
        (Finset.mem_sdiff.mp hν).2 (Finset.mem_singleton.mpr hEq.symm)
  rw [hrest, Finset.sum_const, Finset.sdiff_singleton_eq_erase,
    Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ]
  have hcard : 1 ≤ Fintype.card N := Finset.card_pos.mpr ⟨μ, Finset.mem_univ μ⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub hcard, Nat.cast_one]
  rfl

section NonemptyFintypePlayers

variable [Nonempty N]

/-- Barycentric slice convex-combination membership: if `X` is convex over `ℝ`, `x ∈ X`, and
`y ∈ jointConstraint (rosenSlice X) x`, then `t • x + (1 - t) • y ∈ X` for every `t : ℝ`
satisfying `((Fintype.card N : ℝ) - 1) / Fintype.card N ≤ t` and `t ≤ 1`. -/
theorem convex_combo_mem_of_mem_rosenSlice {X : Set (∀ ν, E ν)} (hX : Convex ℝ X)
    {x y : ∀ ν, E ν} (hx : x ∈ X) (hy : y ∈ jointConstraint (rosenSlice X) x)
    {t : ℝ} (ht_lo : ((Fintype.card N : ℝ) - 1) / Fintype.card N ≤ t) (ht_hi : t ≤ 1) :
    t • x + (1 - t) • y ∈ X := by
  let p : ℝ := Fintype.card N
  have hp_pos : 0 < p := Nat.cast_pos.mpr Fintype.card_pos
  let w : Option N → ℝ := fun i ↦ Option.elim i (t - (1 - t) * (p - 1)) (fun _ ↦ 1 - t)
  let z : Option N → ∀ ν, E ν := fun i ↦ Option.elim i x (fun ν ↦ updateStrategy x ν (y ν))
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Option N)), 0 ≤ w i := by
    intro i _
    cases i with
    | none =>
      have hmul : p - 1 ≤ p * t := (div_le_iff₀' hp_pos).mp ht_lo
      dsimp only [w, Option.elim_none]
      linarith
    | some ν =>
      dsimp only [w, Option.elim_some]
      exact sub_nonneg.mpr ht_hi
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Option N)), w i = 1 := by
    rw [Fintype.sum_option]
    dsimp only [w, Option.elim_none, Option.elim_some]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change t - (1 - t) * (p - 1) + p * (1 - t) = 1
    ring
  have hz_mem : ∀ i ∈ (Finset.univ : Finset (Option N)), z i ∈ X := by
    intro i _
    cases i with
    | none => exact hx
    | some ν =>
      exact mem_rosenSlice_iff.mp (mem_jointConstraint_iff.mp hy ν)
  have hsum_eq :
      ∑ i ∈ (Finset.univ : Finset (Option N)), w i • z i = t • x + (1 - t) • y := by
    rw [Fintype.sum_option]
    dsimp only [w, z, Option.elim_none, Option.elim_some]
    rw [← Finset.smul_sum, sum_updateStrategy_eq]
    change (t - (1 - t) * (p - 1)) • x + (1 - t) • (y + (p - 1) • x) = t • x + (1 - t) • y
    module
  rw [← hsum_eq]
  exact hX.sum_mem hw_nonneg hw_sum hz_mem

/-- For any `t : ℝ` in `[((Fintype.card N : ℝ) - 1) / Fintype.card N, 1]`, the convex combination
`z_t := t • x + (1 - t) • y` belongs to `X`, satisfies `y - z_t = t • (y - x)`, and has
`p (y - z_t) = t * p (y - x)`. -/
theorem mem_and_seminorm_sub_of_mem_jointConstraint_rosenSlice (p : Seminorm ℝ (∀ ν, E ν))
    {X : Set (∀ ν, E ν)} (hX : Convex ℝ X) {x y : ∀ ν, E ν} (hx : x ∈ X)
    (hy : y ∈ jointConstraint (rosenSlice X) x)
    {t : ℝ} (ht_lo : ((Fintype.card N : ℝ) - 1) / Fintype.card N ≤ t) (ht_hi : t ≤ 1) :
    t • x + (1 - t) • y ∈ X ∧
      y - (t • x + (1 - t) • y) = t • (y - x) ∧
      p (y - (t • x + (1 - t) • y)) = t * p (y - x) := by
  have hcard : (1 : ℝ) ≤ Fintype.card N := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have ht_nonneg : 0 ≤ t :=
    (div_nonneg (sub_nonneg.mpr hcard) (by positivity)).trans ht_lo
  have hsub : y - (t • x + (1 - t) • y) = t • (y - x) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  exact ⟨convex_combo_mem_of_mem_rosenSlice hX hx hy ht_lo ht_hi, hsub,
    seminorm_sub_convex_combo_of_nonneg p x y ht_nonneg⟩

end NonemptyFintypePlayers

end FintypePlayers

section FinitePlayers

variable {N : Type*} [Finite N] [Nonempty N] {E : N → Type*}
  [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]

/-- If `X` is convex over `ℝ`, `p` is a definite real seminorm (`p v = 0 → v = 0`), `x ∈ X`,
`y ∈ jointConstraint (rosenSlice X) x`, and `x ∈ p.projSet X y`, then `y = x`. -/
theorem eq_of_mem_jointConstraint_rosenSlice_of_mem_projSet
    {p : Seminorm ℝ (∀ ν, E ν)} (hp : ∀ v, p v = 0 → v = 0)
    {X : Set (∀ ν, E ν)} (hX : Convex ℝ X) {x y : ∀ ν, E ν}
    (hx : x ∈ X) (hy : y ∈ jointConstraint (rosenSlice X) x) (hproj : x ∈ p.projSet X y) :
    y = x := by
  let _ : Fintype N := Fintype.ofFinite N
  let t : ℝ := ((Fintype.card N : ℝ) - 1) / Fintype.card N
  have hp_pos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  have ht_lt : t < 1 := (div_lt_one hp_pos).mpr (sub_lt_self _ zero_lt_one)
  obtain ⟨hzX, -, hp_eq⟩ :=
    mem_and_seminorm_sub_of_mem_jointConstraint_rosenSlice p hX hx hy le_rfl ht_lt.le
  have hle : p (y - x) ≤ p (y - (t • x + (1 - t) • y)) :=
    (Seminorm.mem_projSet_iff.mp hproj).2 _ hzX
  rw [hp_eq] at hle
  have hprod_nonpos : (1 - t) * p (y - x) ≤ 0 := by linarith
  have hnonneg : 0 ≤ p (y - x) := apply_nonneg p (y - x)
  have hp_zero : p (y - x) = 0 := by
    nlinarith [sub_pos.mpr ht_lt]
  exact sub_eq_zero.mp (hp (y - x) hp_zero)

/-- Negative answer to the off-diagonal projected-solution question for jointly convex games:
under a definite real seminorm `p` and convex `X`, there do not exist `x ∈ X` and
`y ∈ jointConstraint (rosenSlice X) x \ {x}` such that `x ∈ p.projSet X y` and
`y ∈ nepSet (fun ν ↦ rosenSlice X ν x) θ`. -/
theorem not_exists_ne_mem_rosenSlice_projSet
    {p : Seminorm ℝ (∀ ν, E ν)} (hp : ∀ v, p v = 0 → v = 0)
    {X : Set (∀ ν, E ν)} (hX : Convex ℝ X) (θ : N → (∀ ν, E ν) → ℝ) :
    ¬ ∃ x ∈ X, ∃ y ∈ jointConstraint (rosenSlice X) x \ ({x} : Set (∀ ν, E ν)),
      x ∈ p.projSet X y ∧ y ∈ nepSet (fun ν ↦ rosenSlice X ν x) θ := by
  rintro ⟨x, hx, y, ⟨hy, hyne⟩, hproj, -⟩
  exact hyne (eq_of_mem_jointConstraint_rosenSlice_of_mem_projSet hp hX hx hy hproj)

/-- When `X` is convex over `ℝ` and `p` is a definite real seminorm on `∀ ν, E ν`, every
projected solution in `rosenPsgnepSet p X θ` is a Rosen generalized Nash equilibrium in
`rosenGnepSet X θ`. -/
theorem rosenPsgnepSet_subset_rosenGnepSet
    {p : Seminorm ℝ (∀ ν, E ν)} (hp : ∀ v, p v = 0 → v = 0)
    {X : Set (∀ ν, E ν)} (hX : Convex ℝ X) (θ : N → (∀ ν, E ν) → ℝ) :
    rosenPsgnepSet p X θ ⊆ rosenGnepSet X θ := by
  intro x hx
  obtain ⟨hxX, y, hy, hproj, hy_nep⟩ := mem_rosenPsgnepSet_iff.mp hx
  have hy_eq : y = x := eq_of_mem_jointConstraint_rosenSlice_of_mem_projSet hp hX hxX hy hproj
  subst hy_eq
  exact mem_rosenGnepSet_iff_mem_nepSet_rosenSlice.mpr ⟨hxX, hy_nep⟩

/-- When `X` is convex over `ℝ` and `p` is a definite real seminorm on `∀ ν, E ν`, projected
solutions `rosenPsgnepSet p X θ` coincide with classical Rosen generalized Nash equilibria
`rosenGnepSet X θ`. -/
theorem rosenPsgnepSet_eq_rosenGnepSet
    {p : Seminorm ℝ (∀ ν, E ν)} (hp : ∀ v, p v = 0 → v = 0)
    {X : Set (∀ ν, E ν)} (hX : Convex ℝ X) (θ : N → (∀ ν, E ν) → ℝ) :
    rosenPsgnepSet p X θ = rosenGnepSet X θ :=
  Subset.antisymm (rosenPsgnepSet_subset_rosenGnepSet hp hX θ)
    (rosenGnepSet_subset_rosenPsgnepSet p X θ)

end FinitePlayers

/-- Specialization of the Rosen equivalence to products of finite-dimensional Euclidean spaces
`EuclideanSpace ℝ (Fin (n ν))` under `euclideanProdSeminorm`. -/
theorem rosenPsgnepSet_euclideanSpace_subset_rosenGnepSet
    {N : Type*} [Fintype N] [Nonempty N] (n : N → ℕ)
    {X : Set (∀ ν, EuclideanSpace ℝ (Fin (n ν)))} (hX : Convex ℝ X)
    (θ : N → (∀ ν, EuclideanSpace ℝ (Fin (n ν))) → ℝ) :
    rosenPsgnepSet (euclideanProdSeminorm (fun ν ↦ EuclideanSpace ℝ (Fin (n ν)))) X θ ⊆
      rosenGnepSet X θ :=
  rosenPsgnepSet_subset_rosenGnepSet
    (fun _ hx ↦ eq_zero_of_euclideanProdSeminorm_eq_zero hx) hX θ

/-- Exact coincidence of projected solutions and Rosen equilibria on products of finite-dimensional
Euclidean spaces `EuclideanSpace ℝ (Fin (n ν))` under `euclideanProdSeminorm`. -/
theorem rosenPsgnepSet_euclideanSpace_eq_rosenGnepSet
    {N : Type*} [Fintype N] [Nonempty N] (n : N → ℕ)
    {X : Set (∀ ν, EuclideanSpace ℝ (Fin (n ν)))} (hX : Convex ℝ X)
    (θ : N → (∀ ν, EuclideanSpace ℝ (Fin (n ν))) → ℝ) :
    rosenPsgnepSet (euclideanProdSeminorm (fun ν ↦ EuclideanSpace ℝ (Fin (n ν)))) X θ =
      rosenGnepSet X θ :=
  rosenPsgnepSet_eq_rosenGnepSet
    (fun _ hx ↦ eq_zero_of_euclideanProdSeminorm_eq_zero hx) hX θ

end BarycentricSlice

/-! ### 3. Intended-Domain Non-Product Coupled Witness -/

section CoupledSimplexWitness

/-- Coupled planar simplex `{x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}` serving as a
non-product convex shared constraint set. -/
def coupledSimplexSet : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

/-- Definitional unfolding of `GameTheory.coupledSimplexSet`. -/
theorem coupledSimplexSet_def :
    coupledSimplexSet = {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} :=
  rfl

/-- Membership characterization for `GameTheory.coupledSimplexSet`. -/
@[simp, grind =]
theorem mem_coupledSimplexSet_iff {x : Fin 2 → ℝ} :
    x ∈ coupledSimplexSet ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 :=
  Iff.rfl

/-- The coupled simplex `coupledSimplexSet` is convex over `ℝ`. -/
theorem convex_coupledSimplexSet : Convex ℝ coupledSimplexSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_coupledSimplexSet_iff] at hx hy ⊢
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.1, hy.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.2.1, hy.2.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.2.2, hy.2.2]

/-- The origin `0 : Fin 2 → ℝ` belongs to `coupledSimplexSet`. -/
theorem zero_mem_coupledSimplexSet : (0 : Fin 2 → ℝ) ∈ coupledSimplexSet := by
  rw [mem_coupledSimplexSet_iff]
  norm_num

/-- The coupled simplex `coupledSimplexSet` is nonempty. -/
theorem nonempty_coupledSimplexSet : coupledSimplexSet.Nonempty :=
  ⟨0, zero_mem_coupledSimplexSet⟩

/-- At `x = 0`, the off-simplex corner `![1, 1]` belongs to
`jointConstraint (rosenSlice coupledSimplexSet) 0`. -/
theorem ones_mem_jointConstraint_rosenSlice_coupledSimplexSet :
    (![1, 1] : Fin 2 → ℝ) ∈ jointConstraint (rosenSlice coupledSimplexSet) 0 := by
  rw [mem_jointConstraint_iff, Fin.forall_fin_two]
  simp only [mem_rosenSlice_iff, mem_coupledSimplexSet_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, updateStrategy_self, updateStrategy_of_ne Fin.zero_ne_one,
    updateStrategy_of_ne Fin.zero_ne_one.symm, Pi.zero_apply]
  constructor <;> norm_num

/-- The corner `![1, 1]` does not belong to `coupledSimplexSet`. -/
theorem ones_notMem_coupledSimplexSet : (![1, 1] : Fin 2 → ℝ) ∉ coupledSimplexSet := by
  rw [mem_coupledSimplexSet_iff]
  norm_num

/-- The joint slice correspondence `jointConstraint (rosenSlice coupledSimplexSet)` is not a
self-map of `coupledSimplexSet`: `0 ∈ coupledSimplexSet` yet `![1, 1]` lies in
`jointConstraint (rosenSlice coupledSimplexSet) 0` outside `coupledSimplexSet`. -/
theorem not_mapsTo_jointConstraint_rosenSlice_coupledSimplexSet :
    ¬ ∀ x ∈ coupledSimplexSet,
      jointConstraint (rosenSlice coupledSimplexSet) x ⊆ coupledSimplexSet :=
  fun h ↦ ones_notMem_coupledSimplexSet
    (h 0 zero_mem_coupledSimplexSet ones_mem_jointConstraint_rosenSlice_coupledSimplexSet)

/-- On `coupledSimplexSet` with coordinate loss profile `θ ν x = x ν`, the unique Rosen
generalized Nash equilibrium is `0`. -/
theorem rosenGnepSet_coupledSimplexSet_coord :
    rosenGnepSet coupledSimplexSet (fun ν x ↦ x ν) = {0} := by
  ext x
  rw [mem_rosenGnepSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxX, hopt⟩ ↦ ?_, ?_⟩
  · have hx := mem_coupledSimplexSet_iff.mp hxX
    have h0_mem : updateStrategy x 0 0 ∈ coupledSimplexSet := by
      rw [mem_coupledSimplexSet_iff, updateStrategy_self,
        updateStrategy_of_ne Fin.zero_ne_one.symm]
      exact ⟨le_rfl, hx.2.1, by linarith [hx.1, hx.2.2]⟩
    have h1_mem : updateStrategy x 1 0 ∈ coupledSimplexSet := by
      rw [mem_coupledSimplexSet_iff, updateStrategy_of_ne Fin.zero_ne_one, updateStrategy_self]
      exact ⟨hx.1, le_rfl, by linarith [hx.2.1, hx.2.2]⟩
    have hx0_le : x 0 ≤ 0 := by
      simpa only [updateStrategy_self] using hopt 0 0 h0_mem
    have hx1_le : x 1 ≤ 0 := by
      simpa only [updateStrategy_self] using hopt 1 0 h1_mem
    exact funext (Fin.forall_fin_two.mpr
      ⟨by dsimp only [Pi.zero_apply]; linarith [hx.1],
       by dsimp only [Pi.zero_apply]; linarith [hx.2.1]⟩)
  · rintro rfl
    refine ⟨zero_mem_coupledSimplexSet,
      Fin.forall_fin_two.mpr ⟨fun _ hy0 ↦ ?_, fun _ hy1 ↦ ?_⟩⟩
    · have hy0' := mem_coupledSimplexSet_iff.mp hy0
      simpa only [Pi.zero_apply, updateStrategy_self] using hy0'.1
    · have hy1' := mem_coupledSimplexSet_iff.mp hy1
      simpa only [Pi.zero_apply, updateStrategy_self] using hy1'.2.1

/-- On `coupledSimplexSet` with coordinate loss profile `θ ν x = x ν` and the Euclidean product
seminorm, the unique projected solution is `0`. -/
theorem rosenPsgnepSet_coupledSimplexSet_coord :
    rosenPsgnepSet (euclideanProdSeminorm _) coupledSimplexSet (fun ν x ↦ x ν) = {0} := by
  rw [rosenPsgnepSet_eq_rosenGnepSet (fun _ hv ↦ eq_zero_of_euclideanProdSeminorm_eq_zero hv)
    convex_coupledSimplexSet, rosenGnepSet_coupledSimplexSet_coord]

end CoupledSimplexWitness

end Papers.«arxiv_2307_13171»
