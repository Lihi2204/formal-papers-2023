module

public import PaperLib.Optimization.GameTheory.NormalMap
public import PaperLib.Topology.FixedPoint.Lassonde
public import PaperLib.Topology.Semicontinuity.Pseudocontinuity
public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Definitions and Equilibrium Formulations for Projected Solutions of Generalized Nash Games

This module establishes the shared game-theoretic and variational definitions for Carlos Calderón
and John Cotrina, *Remarks on projected solutions for generalized Nash games*
(`main.tex`):

1. **Unilateral strategy replacement**: `GameTheory.updateStrategy` provides a `DecidableEq`-free
   unilateral deviation operator $(z^\nu, x^{-\nu})$ on dependent product spaces `∀ μ, E μ`, with
   algebraic simplification rules, product-set invariance, and joint/swapped continuity lemmas.
2. **Euclidean product seminorm**: `GameTheory.euclideanProdSeminorm` packages the $\ell^2$ product
   norm `x ↦ ‖(WithLp.toLp 2 x : PiLp 2 E)‖` on finite Cartesian products `∀ ν, E ν` as a
   `Seminorm ℝ (∀ ν, E ν)`, together with sum-of-squares identities, definiteness on normed factors,
   and singleton Hilbert-projection characterization of `Seminorm.projSet`.
3. **Nash, generalized Nash, and projected Generalized Nash solution sets**: `GameTheory.nepSet`,
   `GameTheory.jointConstraint`, `GameTheory.gnepSet`, and `GameTheory.psgnepSet`, with bridges to
   `GameTheory.IsCostNashEquilibriumOn` and `GameTheory.IsNashEquilibriumOn`, fixed-point
   containment in `jointConstraint`, inclusion `gnepSet ⊆ psgnepSet`, and equality under self-map
   constraints and definite seminorms.
4. **Shared existence statements**: `GameTheory.ArrowDebreuPseudocontinuousGNEP` and
   `GameTheory.CompactProjectedSolutionExistence`, capturing the universally quantified statements
   proved directly in the existence theory and linked via the extra-player reformulation.

## Main declarations

- `GameTheory.updateStrategy`, `GameTheory.updateStrategy_def`, `GameTheory.updateStrategy_self`,
  `GameTheory.updateStrategy_of_ne`, `GameTheory.updateStrategy_eq_self`,
  `GameTheory.updateStrategy_idem`, `GameTheory.updateStrategy_comm`,
  `GameTheory.updateStrategy_eq_update`, `GameTheory.mem_pi_updateStrategy`,
  `GameTheory.continuous_updateStrategy`, `GameTheory.continuous_uncurry_updateStrategy`,
  `GameTheory.continuous_swap_updateStrategy`: `DecidableEq`-free unilateral strategy replacement
  and continuity API.
- `GameTheory.euclideanProdSeminorm`, `GameTheory.euclideanProdSeminorm_def`,
  `GameTheory.euclideanProdSeminorm_apply`, `GameTheory.euclideanProdSeminorm_sq`,
  `GameTheory.euclideanProdSeminorm_euclideanSpace_sq`,
  `GameTheory.euclideanProdSeminorm_eq_zero_iff`,
  `GameTheory.eq_zero_of_euclideanProdSeminorm_eq_zero`,
  `GameTheory.projSet_euclideanProdSeminorm_eq_singleton`,
  `GameTheory.continuous_euclideanProdProj`: $\ell^2$ product seminorm and Hilbert metric projection
  bridge on `∀ ν, E ν`.
- `GameTheory.nepSet`, `GameTheory.jointConstraint`, `GameTheory.gnepSet`, `GameTheory.psgnepSet`,
  `GameTheory.mem_nepSet_iff_isCostNashEquilibriumOn`,
  `GameTheory.mem_nepSet_iff_isNashEquilibriumOn_neg`, `GameTheory.mem_gnepSet_iff_mem_nepSet`,
  `GameTheory.mapsTo_jointConstraint`, `GameTheory.mem_jointConstraint_of_mem_gnepSet`,
  `GameTheory.mem_psgnepSet_iff_exists_nepSet`, `GameTheory.gnepSet_subset_psgnepSet`,
  `GameTheory.psgnepSet_eq_gnepSet_of_subset`: Nash equilibria, joint constraint correspondences,
  generalized Nash equilibria, and projected solutions.
- `GameTheory.ArrowDebreuPseudocontinuousGNEP`, `GameTheory.arrowDebreuPseudocontinuousGNEP_def`,
  `GameTheory.CompactProjectedSolutionExistence`,
  `GameTheory.compactProjectedSolutionExistence_def`: shared universally quantified existence
  propositions for generalized Nash equilibria and projected solutions.

## Source correspondence

Anchored to `main.tex`:

- `\label{preli}` (`lines 111–134`): metric projections via `Seminorm.projSet`,
  `GameTheory.euclideanProdSeminorm`, `GameTheory.projSet_euclideanProdSeminorm_eq_singleton`, and
  `GameTheory.continuous_euclideanProdProj`.
- `\label{Main-section}`, `\label{NEP}` (`lines 137–148`): `GameTheory.updateStrategy`,
  `GameTheory.nepSet`, `GameTheory.mem_nepSet_iff_isCostNashEquilibriumOn`, and
  `GameTheory.mem_nepSet_iff_isNashEquilibriumOn_neg`.
- `\label{GNEP}` (`lines 151–173` and `line 438`): `GameTheory.jointConstraint`,
  `GameTheory.gnepSet`, `GameTheory.mem_gnepSet_iff_mem_nepSet`,
  `GameTheory.mapsTo_jointConstraint`, `GameTheory.mem_jointConstraint_of_mem_gnepSet`,
  `GameTheory.psgnepSet`, `GameTheory.mem_psgnepSet_iff_exists_nepSet`,
  `GameTheory.gnepSet_subset_psgnepSet`, and `GameTheory.psgnepSet_eq_gnepSet_of_subset`.
- `\label{MS}`, `\label{cor-PS}`, and Section 3.3 (`lines 198–245` and `lines 469–482`):
  `Papers.«arxiv_2307_13171».CompactProjectedSolutionExistence` and
  `Papers.«arxiv_2307_13171».ArrowDebreuPseudocontinuousGNEP`.
-/

@[expose] public section

open Set Topology GameTheory

namespace Papers.«arxiv_2307_13171»

/-! ### 1. Unilateral Strategy Replacement -/

section UpdateStrategy

variable {N : Type*} {E : N → Type*}

/-- Unilateral strategy replacement $(z^\nu, x^{-\nu})$ on a product strategy space `∀ μ, E μ`,
updating player `ν`'s coordinate to `z` without requiring a `[DecidableEq N]` typeclass binder. -/
noncomputable def updateStrategy (x : ∀ μ, E μ) (ν : N) (z : E ν) : ∀ μ, E μ :=
  @Function.update N E (Classical.decEq N) x ν z

/-- Definitional unfolding of `GameTheory.updateStrategy`. -/
theorem updateStrategy_def (x : ∀ μ, E μ) (ν : N) (z : E ν) :
    updateStrategy x ν z = @Function.update N E (Classical.decEq N) x ν z :=
  rfl

/-- Bridge from `GameTheory.updateStrategy` to `Function.update` in the presence of any
`[DecidableEq N]` instance. -/
theorem updateStrategy_eq_update [DecidableEq N] (x : ∀ μ, E μ) (ν : N) (z : E ν) :
    updateStrategy x ν z = Function.update x ν z := by
  rw [updateStrategy_def]
  congr
  exact Subsingleton.elim _ _

/-- Evaluating `updateStrategy x ν z` at the updated player `ν` returns `z`. -/
@[simp, grind =]
theorem updateStrategy_self (x : ∀ μ, E μ) (ν : N) (z : E ν) :
    updateStrategy x ν z ν = z := by
  classical
  rw [updateStrategy_eq_update, Function.update_self]

/-- Evaluating `updateStrategy x ν z` at any rival player `μ ≠ ν` returns `x μ`. -/
@[grind =]
theorem updateStrategy_of_ne {x : ∀ ρ, E ρ} {ν μ : N} {z : E ν} (h : μ ≠ ν) :
    updateStrategy x ν z μ = x μ := by
  classical
  rw [updateStrategy_eq_update, Function.update_of_ne h]

/-- Replacing player `ν`'s strategy by `x ν` leaves the profile `x` unchanged. -/
@[simp]
theorem updateStrategy_eq_self (x : ∀ μ, E μ) (ν : N) :
    updateStrategy x ν (x ν) = x := by
  classical
  rw [updateStrategy_eq_update, Function.update_eq_self]

/-- Updating player `ν`'s coordinate twice in succession keeps only the second replacement. -/
@[simp]
theorem updateStrategy_idem (x : ∀ μ, E μ) (ν : N) (z w : E ν) :
    updateStrategy (updateStrategy x ν z) ν w = updateStrategy x ν w := by
  classical
  simp only [updateStrategy_eq_update, Function.update_idem]

/-- Unilateral replacements at distinct players `ν ≠ μ` commute. -/
theorem updateStrategy_comm {x : ∀ ρ, E ρ} {ν μ : N} {z : E ν} {w : E μ} (h : ν ≠ μ) :
    updateStrategy (updateStrategy x ν z) μ w =
      updateStrategy (updateStrategy x μ w) ν z := by
  classical
  simp only [updateStrategy_eq_update]
  exact Function.update_comm h z w x

/-- Product-set invariance of `updateStrategy`: if `x ∈ Set.pi Set.univ K` and `z ∈ K ν`, then
`updateStrategy x ν z ∈ Set.pi Set.univ K`. -/
theorem mem_pi_updateStrategy {K : ∀ μ, Set (E μ)} {x : ∀ μ, E μ}
    (hx : x ∈ Set.pi Set.univ K) {ν : N} {z : E ν} (hz : z ∈ K ν) :
    updateStrategy x ν z ∈ Set.pi Set.univ K := by
  intro μ _
  by_cases h : μ = ν
  · subst h
    simpa only [updateStrategy_self] using hz
  · simpa only [updateStrategy_of_ne h] using hx μ (Set.mem_univ μ)

section Continuity

variable [∀ μ, TopologicalSpace (E μ)]

/-- Joint continuity of `(x, z) ↦ updateStrategy x ν z` on `(∀ μ, E μ) × E ν` for the product
topology. -/
theorem continuous_uncurry_updateStrategy (ν : N) :
    Continuous (fun p : (∀ μ, E μ) × E ν ↦ updateStrategy p.1 ν p.2) := by
  rw [continuous_pi_iff]
  intro μ
  by_cases h : μ = ν
  · subst h
    simpa only [updateStrategy_self] using continuous_snd
  · simpa only [Function.comp_def, updateStrategy_of_ne h] using
      (continuous_apply μ).comp continuous_fst

/-- Continuity of the unilateral slice map `z ↦ updateStrategy x ν z` for a fixed profile `x`. -/
theorem continuous_updateStrategy (x : ∀ μ, E μ) (ν : N) :
    Continuous (fun z : E ν ↦ updateStrategy x ν z) :=
  (continuous_uncurry_updateStrategy ν).comp (continuous_const.prodMk continuous_id)

/-- Joint continuity of the swapped unilateral replacement `(z, x) ↦ updateStrategy x ν z` on
`E ν × (∀ μ, E μ)`. -/
theorem continuous_swap_updateStrategy (ν : N) :
    Continuous (fun p : E ν × (∀ μ, E μ) ↦ updateStrategy p.2 ν p.1) :=
  (continuous_uncurry_updateStrategy ν).comp continuous_swap

end Continuity

end UpdateStrategy

/-! ### 2. Euclidean Product Seminorm on Finite Strategy Products -/

section EuclideanProdSeminorm

variable {N : Type*} [Fintype N]

section Seminormed

variable (E : N → Type*) [∀ ν, SeminormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)]

/-- The Euclidean $\ell^2$ product seminorm `x ↦ ‖(WithLp.toLp 2 x : PiLp 2 E)‖` on a finite
product `∀ ν, E ν` of real seminormed spaces. -/
noncomputable def euclideanProdSeminorm : Seminorm ℝ (∀ ν, E ν) :=
  Seminorm.of (fun x : ∀ ν, E ν ↦ ‖(WithLp.toLp 2 x : PiLp 2 E)‖)
    (fun x y ↦ norm_add_le (WithLp.toLp 2 x : PiLp 2 E) (WithLp.toLp 2 y : PiLp 2 E))
    (fun a x ↦ norm_smul a (WithLp.toLp 2 x : PiLp 2 E))

/-- Coercion formula for `GameTheory.euclideanProdSeminorm`. -/
theorem euclideanProdSeminorm_def :
    ⇑(euclideanProdSeminorm E) = fun x : ∀ ν, E ν ↦ ‖(WithLp.toLp 2 x : PiLp 2 E)‖ :=
  rfl

end Seminormed

section SeminormedApply

variable {E : N → Type*} [∀ ν, SeminormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)]

/-- Pointwise evaluation formula for `GameTheory.euclideanProdSeminorm`. -/
@[simp, grind =]
theorem euclideanProdSeminorm_apply (x : ∀ ν, E ν) :
    euclideanProdSeminorm E x = ‖(WithLp.toLp 2 x : PiLp 2 E)‖ :=
  rfl

/-- Squared Euclidean product seminorm as the finite sum of squared factor norms. -/
theorem euclideanProdSeminorm_sq (x : ∀ ν, E ν) :
    (euclideanProdSeminorm E x) ^ 2 = ∑ ν, ‖x ν‖ ^ 2 := by
  rw [euclideanProdSeminorm_apply, PiLp.norm_sq_eq_of_L2]

end SeminormedApply

/-- On a product of finite-dimensional `EuclideanSpace ℝ (Fin (n ν))` factors, the squared
`euclideanProdSeminorm` equals the double sum of squared coordinates. -/
theorem euclideanProdSeminorm_euclideanSpace_sq (n : N → ℕ)
    (x : ∀ ν, EuclideanSpace ℝ (Fin (n ν))) :
    (euclideanProdSeminorm (fun ν ↦ EuclideanSpace ℝ (Fin (n ν))) x) ^ 2 =
      ∑ ν, ∑ i : Fin (n ν), (x ν i) ^ 2 := by
  rw [euclideanProdSeminorm_sq]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

section Normed

variable {E : N → Type*} [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)]

/-- On a finite product of normed spaces, `euclideanProdSeminorm E x = 0` holds if and only if
`x = 0`. -/
theorem euclideanProdSeminorm_eq_zero_iff {x : ∀ ν, E ν} :
    euclideanProdSeminorm E x = 0 ↔ x = 0 := by
  rw [euclideanProdSeminorm_apply, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by subst h; rfl⟩

/-- Definiteness of `euclideanProdSeminorm` on a finite product of normed spaces. -/
theorem eq_zero_of_euclideanProdSeminorm_eq_zero {x : ∀ ν, E ν}
    (hx : euclideanProdSeminorm E x = 0) : x = 0 :=
  euclideanProdSeminorm_eq_zero_iff.mp hx

end Normed

section HilbertProjection

variable {E : N → Type*} [∀ ν, NormedAddCommGroup (E ν)]
  [∀ ν, InnerProductSpace ℝ (E ν)] [∀ ν, CompleteSpace (E ν)]

/-- On a product of nonempty closed convex subsets of complete real inner product spaces, the
`euclideanProdSeminorm` metric projection set onto `Set.pi Set.univ K` at `y` is the singleton
generated by `hilbertProjection` on `piLpStrategySet K`. -/
theorem projSet_euclideanProdSeminorm_eq_singleton {K : ∀ ν, Set (E ν)}
    (hne : ∀ ν, (K ν).Nonempty) (hclosed : ∀ ν, IsClosed (K ν)) (hconv : ∀ ν, Convex ℝ (K ν))
    (y : ∀ ν, E ν) :
    (euclideanProdSeminorm E).projSet (Set.pi Set.univ K) y =
      {WithLp.ofLp
        (hilbertProjection (piLpStrategySet K) (nonempty_piLpStrategySet hne)
          (isComplete_piLpStrategySet hclosed) (convex_piLpStrategySet hconv)
          (WithLp.toLp 2 y))} := by
  set yLp : PiLp 2 E := WithLp.toLp 2 y
  set pLp : PiLp 2 E := hilbertProjection (piLpStrategySet K) (nonempty_piLpStrategySet hne)
    (isComplete_piLpStrategySet hclosed) (convex_piLpStrategySet hconv) yLp
  have hpyth : ∀ zLp ∈ piLpStrategySet K,
      ‖yLp - pLp‖ ^ 2 + ‖zLp - pLp‖ ^ 2 ≤ ‖yLp - zLp‖ ^ 2 := by
    intro zLp hzLp
    have hinner : inner ℝ (yLp - pLp) (zLp - pLp) ≤ 0 :=
      inner_hilbertProjection_le_zero (nonempty_piLpStrategySet hne)
        (isComplete_piLpStrategySet hclosed) (convex_piLpStrategySet hconv) yLp hzLp
    have hsub : yLp - zLp = (yLp - pLp) - (zLp - pLp) := by abel
    have hsq := norm_sub_sq_real (yLp - pLp) (zLp - pLp)
    rw [← hsub] at hsq
    linarith
  ext w
  rw [Seminorm.mem_projSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hwK, hw_min⟩ ↦ ?_, ?_⟩
  · have hwLp : (WithLp.toLp 2 w : PiLp 2 E) ∈ piLpStrategySet K :=
      mem_piLpStrategySet_iff.mpr fun ν ↦ hwK ν (Set.mem_univ ν)
    have hpK : WithLp.ofLp pLp ∈ Set.pi Set.univ K := fun ν _ ↦
      mem_piLpStrategySet_iff.mp
        (hilbertProjection_mem (piLpStrategySet K) (nonempty_piLpStrategySet hne)
          (isComplete_piLpStrategySet hclosed) (convex_piLpStrategySet hconv) yLp) ν
    have hle : ‖yLp - WithLp.toLp 2 w‖ ≤ ‖yLp - pLp‖ := by
      simpa only [euclideanProdSeminorm_apply, WithLp.toLp_sub, WithLp.toLp_ofLp] using
        hw_min (WithLp.ofLp pLp) hpK
    have hle_sq : ‖yLp - WithLp.toLp 2 w‖ ^ 2 ≤ ‖yLp - pLp‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hdiff_nonpos : ‖WithLp.toLp 2 w - pLp‖ ^ 2 ≤ 0 := by
      linarith [hpyth (WithLp.toLp 2 w) hwLp]
    have hdiff_zero : ‖WithLp.toLp 2 w - pLp‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hdiff_nonpos (sq_nonneg _))
    exact congrArg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero))
  · rintro rfl
    refine ⟨fun ν _ ↦ mem_piLpStrategySet_iff.mp
      (hilbertProjection_mem (piLpStrategySet K) (nonempty_piLpStrategySet hne)
        (isComplete_piLpStrategySet hclosed) (convex_piLpStrategySet hconv) yLp) ν,
      fun x hxK ↦ ?_⟩
    have hxLp : (WithLp.toLp 2 x : PiLp 2 E) ∈ piLpStrategySet K :=
      mem_piLpStrategySet_iff.mpr fun ν ↦ hxK ν (Set.mem_univ ν)
    have hsq_le : ‖yLp - pLp‖ ^ 2 ≤ ‖yLp - WithLp.toLp 2 x‖ ^ 2 := by
      linarith [hpyth (WithLp.toLp 2 x) hxLp, sq_nonneg ‖WithLp.toLp 2 x - pLp‖]
    have hnorm_le : ‖yLp - pLp‖ ≤ ‖yLp - WithLp.toLp 2 x‖ :=
      le_of_sq_le_sq hsq_le (norm_nonneg _)
    simpa only [euclideanProdSeminorm_apply, WithLp.toLp_sub, WithLp.toLp_ofLp] using hnorm_le

/-- Continuity of the single-valued Euclidean product projection
`y ↦ WithLp.ofLp (hilbertProjection (piLpStrategySet K) ... (WithLp.toLp 2 y))` onto a product of
nonempty closed convex sets in complete real inner product spaces. -/
theorem continuous_euclideanProdProj {K : ∀ ν, Set (E ν)}
    (hne : ∀ ν, (K ν).Nonempty) (hclosed : ∀ ν, IsClosed (K ν)) (hconv : ∀ ν, Convex ℝ (K ν)) :
    Continuous (fun y : ∀ ν, E ν ↦
      WithLp.ofLp
        (hilbertProjection (piLpStrategySet K) (nonempty_piLpStrategySet hne)
          (isComplete_piLpStrategySet hclosed) (convex_piLpStrategySet hconv)
          (WithLp.toLp 2 y))) :=
  (PiLp.continuous_ofLp 2 E).comp
    ((continuous_hilbertProjection (piLpStrategySet K) (nonempty_piLpStrategySet hne)
      (isComplete_piLpStrategySet hclosed) (convex_piLpStrategySet hconv)).comp
      (PiLp.continuous_toLp 2 E))

end HilbertProjection

end EuclideanProdSeminorm

/-! ### 3. NEP, Joint Constraints, GNEP, and Projected Solutions -/

section EquilibriumSets

variable {N : Type*} {E : N → Type*}

/-- Solution set $\mathrm{NEP}(\{\theta_\nu, K_\nu\}_{\nu \in N})$ of a cost-minimization Nash
equilibrium problem on product strategy sets `K : ∀ ν, Set (E ν)` with player loss functions
`θ : N → (∀ μ, E μ) → ℝ`. -/
def nepSet (K : ∀ ν, Set (E ν)) (θ : N → (∀ μ, E μ) → ℝ) : Set (∀ μ, E μ) :=
  {x | x ∈ Set.pi Set.univ K ∧ ∀ ν, ∀ z ∈ K ν, θ ν x ≤ θ ν (updateStrategy x ν z)}

/-- Definitional unfolding of `GameTheory.nepSet`. -/
theorem nepSet_def (K : ∀ ν, Set (E ν)) (θ : N → (∀ μ, E μ) → ℝ) :
    nepSet K θ =
      {x | x ∈ Set.pi Set.univ K ∧ ∀ ν, ∀ z ∈ K ν, θ ν x ≤ θ ν (updateStrategy x ν z)} :=
  rfl

/-- Membership characterization for `GameTheory.nepSet`. -/
@[simp, grind =]
theorem mem_nepSet_iff {K : ∀ ν, Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ} :
    x ∈ nepSet K θ ↔
      x ∈ Set.pi Set.univ K ∧ ∀ ν, ∀ z ∈ K ν, θ ν x ≤ θ ν (updateStrategy x ν z) :=
  Iff.rfl

/-- Every Nash equilibrium in `nepSet K θ` belongs to the product feasible set
`Set.pi Set.univ K`. -/
theorem mem_pi_of_mem_nepSet {K : ∀ ν, Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ}
    (hx : x ∈ nepSet K θ) : x ∈ Set.pi Set.univ K :=
  hx.1

/-- Bridge between `GameTheory.nepSet` and `GameTheory.IsCostNashEquilibriumOn` when `N` carries a
`DecidableEq` instance. -/
theorem mem_nepSet_iff_isCostNashEquilibriumOn [DecidableEq N] {K : ∀ ν, Set (E ν)}
    {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ} :
    x ∈ nepSet K θ ↔ IsCostNashEquilibriumOn K θ x := by
  rw [mem_nepSet_iff, isCostNashEquilibriumOn_iff]
  simp only [Set.mem_pi, Set.mem_univ, forall_const, updateStrategy_eq_update]

/-- Bridge between `GameTheory.nepSet` and `GameTheory.IsNashEquilibriumOn` for negated payoffs
when `N` carries a `DecidableEq` instance. -/
theorem mem_nepSet_iff_isNashEquilibriumOn_neg [DecidableEq N] {K : ∀ ν, Set (E ν)}
    {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ} :
    x ∈ nepSet K θ ↔ IsNashEquilibriumOn K (fun ν y ↦ -θ ν y) x :=
  mem_nepSet_iff_isCostNashEquilibriumOn.trans isCostNashEquilibriumOn_iff_isNashEquilibriumOn_neg

/-- Joint constraint correspondence $\mathcal{X}(x) := \prod_{\nu \in N} X_\nu(x)$ induced by the
individual player constraint maps `X : ∀ ν, (∀ μ, E μ) → Set (E ν)`. -/
def jointConstraint (X : ∀ ν, (∀ μ, E μ) → Set (E ν)) (x : ∀ μ, E μ) : Set (∀ μ, E μ) :=
  Set.pi Set.univ (fun ν ↦ X ν x)

/-- Definitional unfolding of `GameTheory.jointConstraint`. -/
theorem jointConstraint_def (X : ∀ ν, (∀ μ, E μ) → Set (E ν)) (x : ∀ μ, E μ) :
    jointConstraint X x = Set.pi Set.univ (fun ν ↦ X ν x) :=
  rfl

/-- Coordinatewise membership characterization for `GameTheory.jointConstraint`. -/
@[simp, grind =]
theorem mem_jointConstraint_iff {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {x y : ∀ μ, E μ} :
    y ∈ jointConstraint X x ↔ ∀ ν, y ν ∈ X ν x := by
  simp only [jointConstraint_def, Set.mem_pi, Set.mem_univ, forall_const]

/-- Solution set $\mathrm{GNEP}(\{\theta_\nu, X_\nu\}_{\nu \in N})$ of a generalized Nash
equilibrium problem on strategy sets `K` with coupled constraint maps `X` and loss functions `θ`. -/
def gnepSet (K : ∀ ν, Set (E ν)) (X : ∀ ν, (∀ μ, E μ) → Set (E ν))
    (θ : N → (∀ μ, E μ) → ℝ) : Set (∀ μ, E μ) :=
  {x | x ∈ Set.pi Set.univ K ∧
    ∀ ν, x ν ∈ X ν x ∧ ∀ z ∈ X ν x, θ ν x ≤ θ ν (updateStrategy x ν z)}

/-- Definitional unfolding of `GameTheory.gnepSet`. -/
theorem gnepSet_def (K : ∀ ν, Set (E ν)) (X : ∀ ν, (∀ μ, E μ) → Set (E ν))
    (θ : N → (∀ μ, E μ) → ℝ) :
    gnepSet K X θ =
      {x | x ∈ Set.pi Set.univ K ∧
        ∀ ν, x ν ∈ X ν x ∧ ∀ z ∈ X ν x, θ ν x ≤ θ ν (updateStrategy x ν z)} :=
  rfl

/-- Membership characterization for `GameTheory.gnepSet`. -/
@[simp, grind =]
theorem mem_gnepSet_iff {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)}
    {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ} :
    x ∈ gnepSet K X θ ↔
      x ∈ Set.pi Set.univ K ∧
        ∀ ν, x ν ∈ X ν x ∧ ∀ z ∈ X ν x, θ ν x ≤ θ ν (updateStrategy x ν z) :=
  Iff.rfl

/-- Every generalized Nash equilibrium in `gnepSet K X θ` belongs to `Set.pi Set.univ K`. -/
theorem mem_pi_of_mem_gnepSet {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)}
    {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ} (hx : x ∈ gnepSet K X θ) :
    x ∈ Set.pi Set.univ K :=
  hx.1

/-- Fixed-constraint NEP characterization of `gnepSet`: `x ∈ gnepSet K X θ` holds if and only if
`x ∈ Set.pi Set.univ K` and `x` is a Nash equilibrium for the frozen constraint sets
`fun ν ↦ X ν x`. -/
theorem mem_gnepSet_iff_mem_nepSet {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)}
    {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ} :
    x ∈ gnepSet K X θ ↔ x ∈ Set.pi Set.univ K ∧ x ∈ nepSet (fun ν ↦ X ν x) θ := by
  rw [mem_gnepSet_iff, mem_nepSet_iff]
  simp only [Set.mem_pi, Set.mem_univ, forall_const, forall_and]

/-- Self-map property of `jointConstraint`: if `X ν x ⊆ K ν` for every player `ν` and every
`x ∈ Set.pi Set.univ K`, then `jointConstraint X x ⊆ Set.pi Set.univ K` for every
`x ∈ Set.pi Set.univ K`. -/
theorem mapsTo_jointConstraint {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)}
    (hsub : ∀ ν, ∀ x ∈ Set.pi Set.univ K, X ν x ⊆ K ν) :
    ∀ x ∈ Set.pi Set.univ K, jointConstraint X x ⊆ Set.pi Set.univ K :=
  fun x hx _ hy ν _ ↦ hsub ν x hx (mem_jointConstraint_iff.mp hy ν)

/-- Every generalized Nash equilibrium `x ∈ gnepSet K X θ` is a fixed point of the joint constraint
correspondence `jointConstraint X`, i.e., `x ∈ jointConstraint X x`. -/
theorem mem_jointConstraint_of_mem_gnepSet {K : ∀ ν, Set (E ν)}
    {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ}
    (hx : x ∈ gnepSet K X θ) : x ∈ jointConstraint X x :=
  mem_jointConstraint_iff.mpr fun ν ↦ (hx.2 ν).1

section ProjectedSolutions

variable [∀ ν, AddCommGroup (E ν)] [∀ ν, Module ℝ (E ν)]

/-- Set $\mathrm{PSGNEP}(\{\theta_\nu, X_\nu\}_{\nu \in N})$ of projected solutions to a
generalized Nash equilibrium problem with respect to a real seminorm `p` on `∀ μ, E μ`: profiles
`x ∈ Set.pi Set.univ K` admitting a vector `y ∈ jointConstraint X x` such that `x` is a `p`-metric
projection of `y` onto `Set.pi Set.univ K` and `y ∈ nepSet (fun ν ↦ X ν x) θ`. -/
def psgnepSet (p : Seminorm ℝ (∀ μ, E μ)) (K : ∀ ν, Set (E ν))
    (X : ∀ ν, (∀ μ, E μ) → Set (E ν)) (θ : N → (∀ μ, E μ) → ℝ) : Set (∀ μ, E μ) :=
  {x | x ∈ Set.pi Set.univ K ∧
    ∃ y ∈ jointConstraint X x,
      x ∈ p.projSet (Set.pi Set.univ K) y ∧ y ∈ nepSet (fun ν ↦ X ν x) θ}

/-- Definitional unfolding of `GameTheory.psgnepSet`. -/
theorem psgnepSet_def (p : Seminorm ℝ (∀ μ, E μ)) (K : ∀ ν, Set (E ν))
    (X : ∀ ν, (∀ μ, E μ) → Set (E ν)) (θ : N → (∀ μ, E μ) → ℝ) :
    psgnepSet p K X θ =
      {x | x ∈ Set.pi Set.univ K ∧
        ∃ y ∈ jointConstraint X x,
          x ∈ p.projSet (Set.pi Set.univ K) y ∧ y ∈ nepSet (fun ν ↦ X ν x) θ} :=
  rfl

/-- Membership characterization for `GameTheory.psgnepSet`. -/
@[simp, grind =]
theorem mem_psgnepSet_iff {p : Seminorm ℝ (∀ μ, E μ)} {K : ∀ ν, Set (E ν)}
    {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ} :
    x ∈ psgnepSet p K X θ ↔
      x ∈ Set.pi Set.univ K ∧
        ∃ y ∈ jointConstraint X x,
          x ∈ p.projSet (Set.pi Set.univ K) y ∧ y ∈ nepSet (fun ν ↦ X ν x) θ :=
  Iff.rfl

/-- Reduced existential characterization of `psgnepSet`: `x ∈ psgnepSet p K X θ` holds if and only
if there exists `y` such that `x ∈ p.projSet (Set.pi Set.univ K) y` and
`y ∈ nepSet (fun ν ↦ X ν x) θ` (since these already entail `x ∈ Set.pi Set.univ K` and
`y ∈ jointConstraint X x`). -/
theorem mem_psgnepSet_iff_exists_nepSet {p : Seminorm ℝ (∀ μ, E μ)} {K : ∀ ν, Set (E ν)}
    {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ} :
    x ∈ psgnepSet p K X θ ↔
      ∃ y, x ∈ p.projSet (Set.pi Set.univ K) y ∧ y ∈ nepSet (fun ν ↦ X ν x) θ :=
  ⟨fun ⟨_, y, _, hx_proj, hy_nep⟩ ↦ ⟨y, hx_proj, hy_nep⟩,
    fun ⟨y, hx_proj, hy_nep⟩ ↦
      ⟨p.projSet_subset _ y hx_proj, y,
        mem_jointConstraint_iff.mpr fun ν ↦ hy_nep.1 ν (Set.mem_univ ν), hx_proj, hy_nep⟩⟩

/-- Every projected solution in `psgnepSet p K X θ` belongs to `Set.pi Set.univ K`. -/
theorem mem_pi_of_mem_psgnepSet {p : Seminorm ℝ (∀ μ, E μ)} {K : ∀ ν, Set (E ν)}
    {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ} {x : ∀ μ, E μ}
    (hx : x ∈ psgnepSet p K X θ) : x ∈ Set.pi Set.univ K :=
  hx.1

/-- Every generalized Nash equilibrium is a projected solution (`y = x`) for any real seminorm `p`
on `∀ μ, E μ`. -/
theorem gnepSet_subset_psgnepSet (p : Seminorm ℝ (∀ μ, E μ)) (K : ∀ ν, Set (E ν))
    (X : ∀ ν, (∀ μ, E μ) → Set (E ν)) (θ : N → (∀ μ, E μ) → ℝ) :
    gnepSet K X θ ⊆ psgnepSet p K X θ := by
  intro x hx
  obtain ⟨hxK, hx_nep⟩ := mem_gnepSet_iff_mem_nepSet.mp hx
  exact mem_psgnepSet_iff_exists_nepSet.mpr ⟨x, p.self_mem_projSet hxK, hx_nep⟩

/-- When the seminorm `p` is definite (`p v = 0 → v = 0`) and each constraint correspondence `X ν`
maps `Set.pi Set.univ K` into `K ν`, projected solutions coincide with classical generalized Nash
equilibria. -/
theorem psgnepSet_eq_gnepSet_of_subset {p : Seminorm ℝ (∀ μ, E μ)} {K : ∀ ν, Set (E ν)}
    {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ}
    (hp : ∀ v, p v = 0 → v = 0)
    (hsub : ∀ ν, ∀ x ∈ Set.pi Set.univ K, X ν x ⊆ K ν) :
    psgnepSet p K X θ = gnepSet K X θ := by
  refine Subset.antisymm ?_ (gnepSet_subset_psgnepSet p K X θ)
  intro x hx
  obtain ⟨hxK, y, hyX, hx_proj, hy_nep⟩ := mem_psgnepSet_iff.mp hx
  have hyK : y ∈ Set.pi Set.univ K := mapsTo_jointConstraint hsub x hxK hyX
  have hxy : x = y := Seminorm.eq_of_mem_projSet_of_mem hyK hx_proj hp
  subst hxy
  exact mem_gnepSet_iff_mem_nepSet.mpr ⟨hxK, hy_nep⟩

end ProjectedSolutions

end EquilibriumSets

/-! ### 4. Universally Quantified Existence Propositions -/

section ExistenceStatements

universe u

/-- Universally quantified existence statement for Arrow–Debreu generalized Nash equilibria under
compact convex strategy sets, continuous compact-convex-nonempty self-map constraints, and
pseudo-continuous unilaterally quasiconvex loss functions in finite-dimensional real normed spaces
within universe `u`. -/
def ArrowDebreuPseudocontinuousGNEP : Prop :=
  ∀ {N : Type u} [Fintype N] [Nonempty N]
    {E : N → Type u} [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)]
    {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ},
    (∀ ν, Convex ℝ (K ν)) →
    (∀ ν, IsCompact (K ν)) →
    (∀ ν, (K ν).Nonempty) →
    (∀ ν, ∀ x ∈ Set.pi Set.univ K, X ν x ⊆ K ν) →
    (∀ ν, UpperHemicontinuousOn (X ν) (Set.pi Set.univ K)) →
    (∀ ν, LowerHemicontinuousOn (X ν) (Set.pi Set.univ K)) →
    (∀ ν, ∀ x ∈ Set.pi Set.univ K, Convex ℝ (X ν x)) →
    (∀ ν, ∀ x ∈ Set.pi Set.univ K, IsCompact (X ν x)) →
    (∀ ν, ∀ x ∈ Set.pi Set.univ K, (X ν x).Nonempty) →
    (∀ ν, IsPseudocontinuous (θ ν)) →
    (∀ ν (x : ∀ μ, E μ), QuasiconvexOn ℝ Set.univ (fun z ↦ θ ν (updateStrategy x ν z))) →
    (gnepSet K X θ).Nonempty

/-- Definitional unfolding of `GameTheory.ArrowDebreuPseudocontinuousGNEP`. -/
theorem arrowDebreuPseudocontinuousGNEP_def :
    ArrowDebreuPseudocontinuousGNEP.{u} =
      (∀ {N : Type u} [Fintype N] [Nonempty N]
        {E : N → Type u} [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)]
        [∀ ν, FiniteDimensional ℝ (E ν)]
        {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ},
        (∀ ν, Convex ℝ (K ν)) →
        (∀ ν, IsCompact (K ν)) →
        (∀ ν, (K ν).Nonempty) →
        (∀ ν, ∀ x ∈ Set.pi Set.univ K, X ν x ⊆ K ν) →
        (∀ ν, UpperHemicontinuousOn (X ν) (Set.pi Set.univ K)) →
        (∀ ν, LowerHemicontinuousOn (X ν) (Set.pi Set.univ K)) →
        (∀ ν, ∀ x ∈ Set.pi Set.univ K, Convex ℝ (X ν x)) →
        (∀ ν, ∀ x ∈ Set.pi Set.univ K, IsCompact (X ν x)) →
        (∀ ν, ∀ x ∈ Set.pi Set.univ K, (X ν x).Nonempty) →
        (∀ ν, IsPseudocontinuous (θ ν)) →
        (∀ ν (x : ∀ μ, E μ), QuasiconvexOn ℝ Set.univ (fun z ↦ θ ν (updateStrategy x ν z))) →
        (gnepSet K X θ).Nonempty) :=
  rfl

/-- Universally quantified existence statement for projected solutions to generalized Nash
equilibrium problems under any definite real seminorm (norm) on `∀ ν, E ν`, compact convex strategy
sets, continuous compact-convex-nonempty constraint correspondences, and pseudo-continuous
unilaterally quasiconvex loss functions in finite-dimensional real normed spaces within universe
`u`. -/
def CompactProjectedSolutionExistence : Prop :=
  ∀ {N : Type u} [Fintype N] [Nonempty N]
    {E : N → Type u} [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)]
    [∀ ν, FiniteDimensional ℝ (E ν)]
    (p : Seminorm ℝ (∀ ν, E ν)),
    (∀ x, p x = 0 → x = 0) →
    ∀ {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ},
    (∀ ν, Convex ℝ (K ν)) →
    (∀ ν, IsCompact (K ν)) →
    (∀ ν, (K ν).Nonempty) →
    (∀ ν, UpperHemicontinuousOn (X ν) (Set.pi Set.univ K)) →
    (∀ ν, LowerHemicontinuousOn (X ν) (Set.pi Set.univ K)) →
    (∀ ν, ∀ x ∈ Set.pi Set.univ K, Convex ℝ (X ν x)) →
    (∀ ν, ∀ x ∈ Set.pi Set.univ K, IsCompact (X ν x)) →
    (∀ ν, ∀ x ∈ Set.pi Set.univ K, (X ν x).Nonempty) →
    (∀ ν, IsPseudocontinuous (θ ν)) →
    (∀ ν (x : ∀ μ, E μ), QuasiconvexOn ℝ Set.univ (fun z ↦ θ ν (updateStrategy x ν z))) →
    (psgnepSet p K X θ).Nonempty

/-- Definitional unfolding of `GameTheory.CompactProjectedSolutionExistence`. -/
theorem compactProjectedSolutionExistence_def :
    CompactProjectedSolutionExistence.{u} =
      (∀ {N : Type u} [Fintype N] [Nonempty N]
        {E : N → Type u} [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, NormedSpace ℝ (E ν)]
        [∀ ν, FiniteDimensional ℝ (E ν)]
        (p : Seminorm ℝ (∀ ν, E ν)),
        (∀ x, p x = 0 → x = 0) →
        ∀ {K : ∀ ν, Set (E ν)} {X : ∀ ν, (∀ μ, E μ) → Set (E ν)} {θ : N → (∀ μ, E μ) → ℝ},
        (∀ ν, Convex ℝ (K ν)) →
        (∀ ν, IsCompact (K ν)) →
        (∀ ν, (K ν).Nonempty) →
        (∀ ν, UpperHemicontinuousOn (X ν) (Set.pi Set.univ K)) →
        (∀ ν, LowerHemicontinuousOn (X ν) (Set.pi Set.univ K)) →
        (∀ ν, ∀ x ∈ Set.pi Set.univ K, Convex ℝ (X ν x)) →
        (∀ ν, ∀ x ∈ Set.pi Set.univ K, IsCompact (X ν x)) →
        (∀ ν, ∀ x ∈ Set.pi Set.univ K, (X ν x).Nonempty) →
        (∀ ν, IsPseudocontinuous (θ ν)) →
        (∀ ν (x : ∀ μ, E μ), QuasiconvexOn ℝ Set.univ (fun z ↦ θ ν (updateStrategy x ν z))) →
        (psgnepSet p K X θ).Nonempty) :=
  rfl

end ExistenceStatements

end Papers.«arxiv_2307_13171»
