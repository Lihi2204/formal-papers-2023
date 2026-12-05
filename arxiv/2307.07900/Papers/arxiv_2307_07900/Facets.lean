module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Doolittle, Alex McDonough,
   "Fragmenting any Parallelepiped into a Signed Tiling", arXiv:2307.07900,
   https://arxiv.org/abs/2307.07900, DOI: https://doi.org/10.1007/s00454-024-00664-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2307_07900.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact

/-!
# Tile Facets, Projections, and Facet Groupings

This module formalizes in Lean under standard Lean axioms Sections 5.1–5.2 of Joseph Doolittle and
Alex McDonough, *Fragmenting any Parallelepiped into a Signed Tiling* (`arXiv:2307.07900`):

1. **Combinatorial facet indices, geometric facets, and tilde re-indexing**: `FacetIndex`,
   `facetCoordBox`, `facetSet` ($\mathcal{F}(\mathbf{z}, \sigma, j, s)$), Minkowski-sum shift
   between $s = 0$ and $s = 1$, local finiteness of facet intersections with bounded sets, and
   re-indexed `tildeFacet` ($\widetilde{\mathcal{F}}(\mathbf{z}, \sigma, j, s)$).
2. **Projections of columns and facets**: column projections of $S_\sigma(M)$, block-inverse
   coordinate identities and invertibility of $C_\sigma(M)$ and
   $\overline{C}_{\widehat{\sigma}}(M)$, Cartesian projection splitting of `facetSet`, and the
   explicit projection formulas for $\widetilde{\mathcal{F}}(\mathbf{z}, \sigma, j, 0)$ and
   $\widetilde{\mathcal{F}}(\mathbf{z}, \sigma, j, 1)$.
3. **Grouping facets and relative interior projections**: finite collections `facetGroupTau`
   ($\mathbf{F}(\mathbf{z}, \tau)$) and `facetGroupGamma`
   ($\overline{\mathbf{F}}(\mathbf{z}, \gamma)$), unique group membership, full partition of
   `FacetIndex r k` both as an explicit `Equiv` and as a pairwise-disjoint union of sets,
   topological boundary of `tile` and intrinsic interior/frontier of `facetSet`, and common
   relative-interior projection formulas.

## Main declarations

* `Papers.arxiv_2307_07900.FacetIndex`, `facetCoordBox`, `facetSet`, `facetSet_one_eq`,
  `finite_facetSet_inter_of_isBounded`, `finite_facetSet_containing`, `tildeFacet`
* `Papers.arxiv_2307_07900.projFirst_col_fragmentMatrix`, `projLast_col_fragmentMatrix`,
  `isUnit_det_topSubmatrix_of_fragmentMatrix`, `isUnit_det_botSubmatrix_of_fragmentMatrix`,
  `inv_fragmentMatrix_mulVec_of_mem`, `inv_fragmentMatrix_mulVec_of_mem_complFragment`,
  `mem_facetSet_iff_projFirst_mem_and_projLast_mem`, `projFirst_tildeFacet_zero`,
  `projLast_tildeFacet_zero`, `projFirst_tildeFacet_one`, `projLast_tildeFacet_one`
* `Papers.arxiv_2307_07900.facetGroupTau`, `facetGroupGamma`, `mem_facetGroupTau_of_mem`,
  `mem_facetGroupGamma_of_notMem`, `facetGroupsEquiv`, `iUnion_facetGroups_eq_univ`,
  `intrinsicInterior_facetSet`, `closure_facetSet`, `frontier_tile`,
  `intrinsicInterior_projFirst_facetSet_of_mem_facetGroupTau`,
  `intrinsicInterior_projLast_facetSet_of_mem_facetGroupGamma`

## Source correspondence

* Section 5.1 -> `FacetIndex`, `facetCoordBox`, `facetSet`,
  `tildeFacet`, `projFirst_col_fragmentMatrix`, `projLast_col_fragmentMatrix`,
  `projFirst_tildeFacet_zero`, `projLast_tildeFacet_zero`, `projFirst_tildeFacet_one`,
  `projLast_tildeFacet_one`
* Section 5.2 -> `facetGroupTau`, `facetGroupGamma`, `mem_facetGroupTau_of_mem`,
  `mem_facetGroupGamma_of_notMem`, `facetGroupsEquiv`, `iUnion_facetGroups_eq_univ`,
  `intrinsicInterior_projFirst_facetSet_of_mem_facetGroupTau`,
  `intrinsicInterior_projLast_facetSet_of_mem_facetGroupGamma`

## Formalization Notes

* In `\label{prop:sameproj}`, nonemptiness of a facet $F$ (and thus of its projected relative
  interior) requires `IsUnit (fragmentMatrix M f.σ).det` since singular fragments define empty
  facets by `\label{def:facets}`; moreover, the $\widehat{p}_k(F)$ formula for
  $F \in \overline{\mathbf{F}}(\mathbf{z}, \gamma)$ sums over $i \in \widehat{\gamma}$ using the
  negated bottom column vectors $\overline{\mathbf{c}}_i$ (`colLastNeg`, i.e. `botSubmatrix`) in
  $\mathbb{R}^k$ rather than $\mathbf{c}_i \in \mathbb{R}^r$, matching `\label{lem:proj}` and
  `\label{lem:proj2}`.
-/

@[expose] public section

open Function Matrix Set

namespace Papers.arxiv_2307_07900

private theorem mulVec_nonsing_inv {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N *ᵥ (N⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hN, Matrix.one_mulVec]

private theorem nonsing_inv_mulVec {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N⁻¹ *ᵥ (N *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hN, Matrix.one_mulVec]

/-! ### 1. Combinatorial Facet Indices, Geometric Facets, and Tilde Re-indexing -/

/-- Combinatorial parameter tuple `(z, σ, j, s)` indexing a facet of the tile
$\mathcal{T}(\mathbf{z}, \sigma)$ in $\mathbb{R}^{r+k}$. -/
@[ext]
structure FacetIndex (r k : ℕ) where
  /-- Integer lattice translation vector $\mathbf{z} \in \mathbb{Z}^{r+k}$. -/
  z : Fin (r + k) → ℤ
  /-- Fragment column subset $\sigma \in \binom{[r+k]}{r}$. -/
  σ : Set.powersetCard (Fin (r + k)) r
  /-- Excluded generator index $j \in [r+k]$. -/
  j : Fin (r + k)
  /-- Choice `0` (lower facet) or `1` (upper facet). -/
  s : Fin 2
  deriving DecidableEq

/-- Half-open unit facet coordinate box in $\mathbb{R}^d$: coordinate `j` is fixed to `(s.val : ℝ)`,
while every coordinate `i ≠ j` lies in `(0, 1]` when `c i < 0` and in `[0, 1)` when `0 < c i`. -/
def facetCoordBox {d : ℕ} (c : Fin d → ℝ) (j : Fin d) (s : Fin 2) : Set (Fin d → ℝ) :=
  {x | x j = (s.val : ℝ) ∧
    ∀ i ≠ j, (c i < 0 → 0 < x i ∧ x i ≤ 1) ∧ (0 < c i → 0 ≤ x i ∧ x i < 1)}

theorem facetCoordBox_def {d : ℕ} (c : Fin d → ℝ) (j : Fin d) (s : Fin 2) :
    facetCoordBox c j s =
      {x | x j = (s.val : ℝ) ∧
        ∀ i ≠ j, (c i < 0 → 0 < x i ∧ x i ≤ 1) ∧ (0 < c i → 0 ≤ x i ∧ x i < 1)} := rfl

@[simp] theorem mem_facetCoordBox_iff {d : ℕ} (c : Fin d → ℝ) (j : Fin d) (s : Fin 2)
    (x : Fin d → ℝ) :
    x ∈ facetCoordBox c j s ↔
      x j = (s.val : ℝ) ∧
        ∀ i ≠ j, (c i < 0 → 0 < x i ∧ x i ≤ 1) ∧ (0 < c i → 0 ≤ x i ∧ x i < 1) := Iff.rfl

/-- Geometric facet $\mathcal{F}(\mathbf{z}, \sigma, j, s) \subseteq \mathbb{R}^{r+k}$ associated
to `f : FacetIndex r k`, equal to $\emptyset$ when $S_\sigma(M)$ is singular. -/
noncomputable def facetSet {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (f : FacetIndex r k) : Set (Fin (r + k) → ℝ) :=
  @ite _ (IsUnit (fragmentMatrix M f.σ).det) (Classical.propDecidable _)
    ((fun x ↦ fragmentMatrix M f.σ *ᵥ x + M *ᵥ intVec f.z) ''
      facetCoordBox ((fragmentMatrix M f.σ)⁻¹ *ᵥ w) f.j f.s)
    ∅

theorem facetSet_def {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (f : FacetIndex r k) :
    facetSet M w f =
      @ite _ (IsUnit (fragmentMatrix M f.σ).det) (Classical.propDecidable _)
        ((fun x ↦ fragmentMatrix M f.σ *ᵥ x + M *ᵥ intVec f.z) ''
          facetCoordBox ((fragmentMatrix M f.σ)⁻¹ *ᵥ w) f.j f.s)
        ∅ := rfl

theorem facetSet_of_isUnit_det {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    (w : Fin (r + k) → ℝ) {f : FacetIndex r k} (hσ : IsUnit (fragmentMatrix M f.σ).det) :
    facetSet M w f =
      (fun x ↦ fragmentMatrix M f.σ *ᵥ x + M *ᵥ intVec f.z) ''
        facetCoordBox ((fragmentMatrix M f.σ)⁻¹ *ᵥ w) f.j f.s := by
  rw [facetSet_def, ite_eq_left hσ]

theorem facetSet_of_not_isUnit_det {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    (w : Fin (r + k) → ℝ) {f : FacetIndex r k} (hσ : ¬ IsUnit (fragmentMatrix M f.σ).det) :
    facetSet M w f = ∅ := by
  rw [facetSet_def, ite_eq_right hσ]

/-- The upper facet $\mathcal{F}(\mathbf{z}, \sigma, j, 1)$ is the Minkowski translate of the lower
facet $\mathcal{F}(\mathbf{z}, \sigma, j, 0)$ by the $j$-th column $S_\sigma(M)_j$. -/
theorem facetSet_one_eq {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r)
    (j : Fin (r + k)) :
    facetSet M w ⟨z, σ, j, 1⟩ =
      (· + (fragmentMatrix M σ).col j) '' facetSet M w ⟨z, σ, j, 0⟩ := by
  by_cases hσ : IsUnit (fragmentMatrix M σ).det
  · rw [facetSet_of_isUnit_det (f := ⟨z, σ, j, 1⟩) w hσ,
      facetSet_of_isUnit_det (f := ⟨z, σ, j, 0⟩) w hσ]
    ext p; simp only [Set.mem_image]; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fragmentMatrix M σ *ᵥ (x - Pi.single j 1) + M *ᵥ intVec z,
        ⟨x - Pi.single j 1, ⟨by simp [hx.1],
          fun i hij ↦ by simpa [Pi.single_eq_of_ne hij] using hx.2 i hij⟩, rfl⟩, ?_⟩
      rw [Matrix.mulVec_sub, Matrix.mulVec_single_one]; abel
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x + Pi.single j 1, ⟨by simp [hx.1],
        fun i hij ↦ by simpa [Pi.single_eq_of_ne hij] using hx.2 i hij⟩, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_single_one]; abel
  · rw [facetSet_of_not_isUnit_det (f := ⟨z, σ, j, 1⟩) w hσ,
      facetSet_of_not_isUnit_det (f := ⟨z, σ, j, 0⟩) w hσ, Set.image_empty]

private theorem finTwo_val_bounds (s : Fin 2) : 0 ≤ (s.val : ℝ) ∧ (s.val : ℝ) ≤ 1 := by
  fin_cases s <;> norm_num

private theorem facetSet_subset_translate_closedZonotope {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (f : FacetIndex r k) :
    facetSet M w f ⊆ (· + M *ᵥ intVec f.z) '' closedZonotope (fragmentMatrix M f.σ) := by
  by_cases hσ : IsUnit (fragmentMatrix M f.σ).det
  · rw [facetSet_of_isUnit_det w hσ]
    have hc := (isColGeneric_iff_inv_mulVec_ne_zero (fragmentMatrix M f.σ) hσ w).mp
      (hw.fragmentMatrix f.σ)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fragmentMatrix M f.σ *ᵥ x,
      (mem_closedZonotope_iff _ _).mpr ⟨x, fun i ↦ ?_, rfl⟩, rfl⟩
    by_cases hij : i = f.j
    · subst hij; rw [hx.1]; exact finTwo_val_bounds f.s
    · rcases lt_or_gt_of_ne (hc i) with hneg | hpos
      · exact ⟨le_of_lt ((hx.2 i hij).1 hneg).1, ((hx.2 i hij).1 hneg).2⟩
      · exact ⟨((hx.2 i hij).2 hpos).1, le_of_lt ((hx.2 i hij).2 hpos).2⟩
  · rw [facetSet_of_not_isUnit_det w hσ]; exact Set.empty_subset _

/-- Local finiteness of geometric facets: when `M` is invertible, `w` is a generic orientation
direction for `M`, and `K` is bounded, only finitely many `f : FacetIndex r k` satisfy
`(facetSet M w f ∩ K).Nonempty`. -/
theorem finite_facetSet_inter_of_isBounded {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    {K : Set (Fin (r + k) → ℝ)} (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    (hK : Bornology.IsBounded K) :
    {f : FacetIndex r k | (facetSet M w f ∩ K).Nonempty}.Finite := by
  let idxType := Set.powersetCard (Fin (r + k)) r × Fin (r + k) × Fin 2
  have hfin : ∀ t : idxType, {z : Fin (r + k) → ℤ |
      (facetSet M w ⟨z, t.1, t.2.1, t.2.2⟩ ∩ K).Nonempty}.Finite := fun ⟨σ, j, s⟩ ↦
    (finite_intVec_translates_inter_of_isBounded hM
      (isBounded_closedZonotope (fragmentMatrix M σ)) hK).subset fun z hz ↦
      hz.mono (Set.inter_subset_inter_left K
        (facetSet_subset_translate_closedZonotope hw ⟨z, σ, j, s⟩))
  exact (Set.finite_iUnion fun t : idxType ↦
    (hfin t).image (fun z ↦ (⟨z, t.1, t.2.1, t.2.2⟩ : FacetIndex r k))).subset
    fun f hf ↦ Set.mem_iUnion.mpr ⟨(f.σ, f.j, f.s), f.z, hf, rfl⟩

/-- When `M` is invertible and `w` is generic, any point `q` belongs to at most finitely many
geometric facets `facetSet M w f`. -/
theorem finite_facetSet_containing {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w) (q : Fin (r + k) → ℝ) :
    {f : FacetIndex r k | q ∈ facetSet M w f}.Finite :=
  (finite_facetSet_inter_of_isBounded hM hw (Bornology.isBounded_singleton (x := q))).subset
    fun _ hq ↦ ⟨q, hq, rfl⟩

/-- Re-indexed combinatorial facet $\widetilde{\mathcal{F}}(\mathbf{z}, \sigma, j, s)$, shifting
`z` by `-s • e_j` when `j ∈ σ` and by `+s • e_j` otherwise. -/
def tildeFacet {r k : ℕ} (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r)
    (j : Fin (r + k)) (s : Fin 2) : FacetIndex r k :=
  ⟨if j ∈ σ.val then z - (s.val : ℤ) • Pi.single j 1 else z + (s.val : ℤ) • Pi.single j 1,
    σ, j, s⟩

theorem tildeFacet_def {r k : ℕ} (z : Fin (r + k) → ℤ)
    (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) (s : Fin 2) :
    tildeFacet z σ j s =
      ⟨if j ∈ σ.val then z - (s.val : ℤ) • Pi.single j 1 else z + (s.val : ℤ) • Pi.single j 1,
        σ, j, s⟩ := rfl

@[simp] theorem tildeFacet_zero {r k : ℕ} (z : Fin (r + k) → ℤ)
    (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) :
    tildeFacet z σ j 0 = ⟨z, σ, j, 0⟩ := by ext <;> simp [tildeFacet_def]

theorem tildeFacet_of_mem {r k : ℕ} (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} {j : Fin (r + k)} (hj : j ∈ σ) (s : Fin 2) :
    tildeFacet z σ j s = ⟨z - (s.val : ℤ) • Pi.single j 1, σ, j, s⟩ := by
  have hjv : j ∈ σ.val := hj; rw [tildeFacet_def, ite_eq_left hjv]

theorem tildeFacet_of_notMem {r k : ℕ} (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} {j : Fin (r + k)} (hj : j ∉ σ) (s : Fin 2) :
    tildeFacet z σ j s = ⟨z + (s.val : ℤ) • Pi.single j 1, σ, j, s⟩ := by
  have hjv : j ∉ σ.val := hj; rw [tildeFacet_def, ite_eq_right hjv]

@[simp] theorem tildeFacet_σ {r k : ℕ} (z : Fin (r + k) → ℤ)
    (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) (s : Fin 2) :
    (tildeFacet z σ j s).σ = σ := rfl

@[simp] theorem tildeFacet_j {r k : ℕ} (z : Fin (r + k) → ℤ)
    (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) (s : Fin 2) :
    (tildeFacet z σ j s).j = j := rfl

@[simp] theorem tildeFacet_s {r k : ℕ} (z : Fin (r + k) → ℤ)
    (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) (s : Fin 2) :
    (tildeFacet z σ j s).s = s := rfl

/-! ### 2. Projections of Columns and Facets -/

private theorem sum_orderEmb_eq {n m : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (s : Set.powersetCard (Fin n) m) (x : Fin n → ℝ) (f : Fin n → V) :
    (∑ a : Fin m, x (s.val.orderEmbOfFin s.prop a) • f (s.val.orderEmbOfFin s.prop a)) =
      ∑ i ∈ s.val, x i • f i :=
  Finset.sum_nbij (s.val.orderEmbOfFin s.prop)
    (fun a _ ↦ Finset.orderEmbOfFin_mem s.val s.prop a)
    (fun _ _ _ _ h ↦ (s.val.orderEmbOfFin s.prop).injective h)
    (fun i hi ↦ by
      obtain ⟨a, rfl⟩ := (Finset.range_orderEmbOfFin s.val s.prop).symm.subset hi
      exact ⟨a, Finset.mem_univ a, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Projection of the $j$-th column of $S_\sigma(M)$ onto the first $r$ coordinates. -/
theorem projFirst_col_fragmentMatrix {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) :
    projFirst ((fragmentMatrix M σ).col j) = if j ∈ σ.val then colFirst M j else 0 := by
  rw [col_fragmentMatrix]; by_cases h : j ∈ σ.val <;> simp [h]

/-- Projection of the $j$-th column of $S_\sigma(M)$ onto the last $k$ coordinates. -/
theorem projLast_col_fragmentMatrix {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) :
    projLast ((fragmentMatrix M σ).col j) = if j ∈ σ.val then 0 else colLastNeg M j := by
  rw [col_fragmentMatrix]; by_cases h : j ∈ σ.val <;> simp [h]

/-- Action of `projFirst` on $S_\sigma(M)\mathbf{x}$ extracts $C_\sigma(M)$ applied to the
$\sigma$-coordinates of $\mathbf{x}$. -/
theorem projFirst_fragmentMatrix_mulVec {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) (x : Fin (r + k) → ℝ) :
    projFirst (fragmentMatrix M σ *ᵥ x) =
      topSubmatrix M σ *ᵥ fun a ↦ x (σ.val.orderEmbOfFin σ.prop a) := by
  rw [mulVec_eq_sum_col, map_sum, mulVec_eq_sum_col]
  simp_rw [map_smul, projFirst_col_fragmentMatrix]
  rw [← Finset.sum_subset (Finset.subset_univ σ.val)]
  · exact (Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi]).trans
      (sum_orderEmb_eq σ x (colFirst M)).symm
  · intro i _ hi; rw [ite_eq_right hi, smul_zero]

/-- Action of `projLast` on $S_\sigma(M)\mathbf{x}$ extracts $\overline{C}_{\widehat{\sigma}}(M)$
applied to the $\widehat{\sigma}$-coordinates of $\mathbf{x}$. -/
theorem projLast_fragmentMatrix_mulVec {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) (x : Fin (r + k) → ℝ) :
    projLast (fragmentMatrix M σ *ᵥ x) =
      botSubmatrix M (complFragment σ) *ᵥ
        fun b ↦ x ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b) := by
  rw [mulVec_eq_sum_col, map_sum, mulVec_eq_sum_col]
  simp_rw [map_smul, projLast_col_fragmentMatrix]
  rw [← Finset.sum_subset (Finset.subset_univ (complFragment σ).val)]
  · exact (Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.mem_compl.mp hi)]).trans
      (sum_orderEmb_eq (complFragment σ) x (colLastNeg M)).symm
  · intro i _ hi
    have hmem : i ∈ σ.val := by simpa [val_complFragment] using hi
    rw [ite_eq_left hmem, smul_zero]

/-- Coordinate merging function splitting `Fin (r + k) → α` along `σ` and `complFragment σ`. -/
private noncomputable def combineFragmentVec {r k : ℕ} {α : Type*}
    (σ : Set.powersetCard (Fin (r + k)) r) (u : Fin r → α) (v : Fin k → α) : Fin (r + k) → α :=
  fun i ↦ Fin.addCases u v ((twoPartPerm (d := r + k) rfl σ).symm i)

@[simp] private theorem combineFragmentVec_orderEmb_mem {r k : ℕ} {α : Type*}
    (σ : Set.powersetCard (Fin (r + k)) r) (u : Fin r → α) (v : Fin k → α) (a : Fin r) :
    combineFragmentVec σ u v (σ.val.orderEmbOfFin σ.prop a) = u a := by
  dsimp only [combineFragmentVec]
  have h : twoPartPerm (d := r + k) rfl σ (Fin.castAdd k a) = σ.val.orderEmbOfFin σ.prop a := by
    simpa using twoPartPerm_cast_castAdd (d := r + k) (m := r) (l := k) rfl σ a
  rw [← h, Equiv.symm_apply_apply, Fin.addCases_left]

@[simp] private theorem combineFragmentVec_orderEmb_compl_val {r k : ℕ} {α : Type*}
    (σ : Set.powersetCard (Fin (r + k)) r) (u : Fin r → α) (v : Fin k → α)
    (hcard : σ.valᶜ.card = k) (b : Fin k) :
    combineFragmentVec σ u v (σ.valᶜ.orderEmbOfFin hcard b) = v b := by
  dsimp only [combineFragmentVec]
  have h : twoPartPerm (d := r + k) rfl σ (Fin.natAdd r b) = σ.valᶜ.orderEmbOfFin hcard b := by
    simpa using twoPartPerm_cast_natAdd (d := r + k) (m := r) (l := k) rfl σ b
  rw [← h, Equiv.symm_apply_apply, Fin.addCases_right]

private theorem combineFragmentVec_orderEmb_compl {r k : ℕ} {α : Type*}
    (σ : Set.powersetCard (Fin (r + k)) r) (u : Fin r → α) (v : Fin k → α) (b : Fin k) :
    combineFragmentVec σ u v
      ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b) = v b :=
  combineFragmentVec_orderEmb_compl_val σ u v (complFragment σ).prop b

private theorem isUnit_det_of_mulVec_injective {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    (hinj : Function.Injective N.mulVec) : IsUnit N.det := by
  by_contra hnot
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (by by_contra hne; exact hnot (Ne.isUnit hne))
  exact hv_ne (hinj (by simpa using hv0))

/-- If $S_\sigma(M)$ is invertible, then its top $r \times r$ block $C_\sigma(M)$ is invertible. -/
theorem isUnit_det_topSubmatrix_of_fragmentMatrix {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {σ : Set.powersetCard (Fin (r + k)) r}
    (hσ : IsUnit (fragmentMatrix M σ).det) :
    IsUnit (topSubmatrix M σ).det := by
  refine isUnit_det_of_mulVec_injective fun u₁ u₂ hu ↦ ?_
  have hmul : fragmentMatrix M σ *ᵥ combineFragmentVec σ u₁ 0 =
      fragmentMatrix M σ *ᵥ combineFragmentVec σ u₂ 0 :=
    ext_projFirst_projLast
      (by rw [projFirst_fragmentMatrix_mulVec, projFirst_fragmentMatrix_mulVec]; simpa using hu)
      (by rw [projLast_fragmentMatrix_mulVec, projLast_fragmentMatrix_mulVec]; simp)
  have heq : combineFragmentVec σ u₁ 0 = combineFragmentVec σ u₂ 0 := by
    rw [← nonsing_inv_mulVec (fragmentMatrix M σ) (combineFragmentVec σ u₁ 0) hσ, hmul,
      nonsing_inv_mulVec (fragmentMatrix M σ) (combineFragmentVec σ u₂ 0) hσ]
  ext a; simpa using congrFun heq (σ.val.orderEmbOfFin σ.prop a)

/-- If $S_\sigma(M)$ is invertible, then its bottom $k \times k$ block
$\overline{C}_{\widehat{\sigma}}(M)$ is invertible. -/
theorem isUnit_det_botSubmatrix_of_fragmentMatrix {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {σ : Set.powersetCard (Fin (r + k)) r}
    (hσ : IsUnit (fragmentMatrix M σ).det) :
    IsUnit (botSubmatrix M (complFragment σ)).det := by
  refine isUnit_det_of_mulVec_injective fun v₁ v₂ hv ↦ ?_
  have hmul : fragmentMatrix M σ *ᵥ combineFragmentVec σ 0 v₁ =
      fragmentMatrix M σ *ᵥ combineFragmentVec σ 0 v₂ :=
    ext_projFirst_projLast
      (by rw [projFirst_fragmentMatrix_mulVec, projFirst_fragmentMatrix_mulVec]; simp)
      (by rw [projLast_fragmentMatrix_mulVec, projLast_fragmentMatrix_mulVec]; simpa using hv)
  have heq : combineFragmentVec σ 0 v₁ = combineFragmentVec σ 0 v₂ := by
    rw [← nonsing_inv_mulVec (fragmentMatrix M σ) (combineFragmentVec σ 0 v₁) hσ, hmul,
      nonsing_inv_mulVec (fragmentMatrix M σ) (combineFragmentVec σ 0 v₂) hσ]
  ext b; simpa using congrFun heq ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b)

/-- Block-inverse coordinate identity on $\sigma$. -/
theorem inv_fragmentMatrix_mulVec_of_mem {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {σ : Set.powersetCard (Fin (r + k)) r}
    (w : Fin (r + k) → ℝ) (hσ : IsUnit (fragmentMatrix M σ).det) (a : Fin r) :
    ((fragmentMatrix M σ)⁻¹ *ᵥ w) (σ.val.orderEmbOfFin σ.prop a) =
      ((topSubmatrix M σ)⁻¹ *ᵥ wFirst w) a := by
  have htop := isUnit_det_topSubmatrix_of_fragmentMatrix hσ
  have hproj := projFirst_fragmentMatrix_mulVec M σ ((fragmentMatrix M σ)⁻¹ *ᵥ w)
  rw [mulVec_nonsing_inv (fragmentMatrix M σ) w hσ] at hproj
  have heq := congrArg ((topSubmatrix M σ)⁻¹ *ᵥ ·) hproj
  rw [nonsing_inv_mulVec (topSubmatrix M σ) _ htop] at heq
  exact (congrFun heq a).symm

/-- Block-inverse coordinate identity on $\widehat{\sigma}$. -/
theorem inv_fragmentMatrix_mulVec_of_mem_complFragment {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {σ : Set.powersetCard (Fin (r + k)) r}
    (w : Fin (r + k) → ℝ) (hσ : IsUnit (fragmentMatrix M σ).det) (b : Fin k) :
    ((fragmentMatrix M σ)⁻¹ *ᵥ w)
        ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b) =
      ((botSubmatrix M (complFragment σ))⁻¹ *ᵥ wLast w) b := by
  have hbot := isUnit_det_botSubmatrix_of_fragmentMatrix hσ
  have hproj := projLast_fragmentMatrix_mulVec M σ ((fragmentMatrix M σ)⁻¹ *ᵥ w)
  rw [mulVec_nonsing_inv (fragmentMatrix M σ) w hσ] at hproj
  have heq := congrArg ((botSubmatrix M (complFragment σ))⁻¹ *ᵥ ·) hproj
  rw [nonsing_inv_mulVec (botSubmatrix M (complFragment σ)) _ hbot] at heq
  exact (congrFun heq b).symm

/-- Cartesian product decomposition of `facetSet`. -/
theorem mem_facetSet_iff_projFirst_mem_and_projLast_mem {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} (w : Fin (r + k) → ℝ) {f : FacetIndex r k}
    (hσ : IsUnit (fragmentMatrix M f.σ).det) (p : Fin (r + k) → ℝ) :
    p ∈ facetSet M w f ↔
      projFirst p ∈ projFirst '' facetSet M w f ∧
        projLast p ∈ projLast '' facetSet M w f := by
  refine ⟨fun hp ↦ ⟨Set.mem_image_of_mem _ hp, Set.mem_image_of_mem _ hp⟩, ?_⟩
  rintro ⟨⟨p₁, hp₁, hproj₁⟩, ⟨p₂, hp₂, hproj₂⟩⟩
  rw [facetSet_of_isUnit_det w hσ] at hp₁ hp₂ ⊢
  obtain ⟨x₁, hx₁, rfl⟩ := hp₁; obtain ⟨x₂, hx₂, rfl⟩ := hp₂
  let cs := complFragment f.σ
  let x := combineFragmentVec f.σ
    (fun a ↦ x₁ (f.σ.val.orderEmbOfFin f.σ.prop a))
    (fun b ↦ x₂ (cs.val.orderEmbOfFin cs.prop b))
  refine ⟨x, ⟨?_, fun i hij ↦ ?_⟩, ext_projFirst_projLast ?_ ?_⟩
  · by_cases hmem : f.j ∈ f.σ.val
    · obtain ⟨a, ha⟩ := (Finset.range_orderEmbOfFin f.σ.val f.σ.prop).symm.subset hmem
      dsimp only [x]; rw [← ha, combineFragmentVec_orderEmb_mem, ha, hx₁.1]
    · obtain ⟨b, hb⟩ := (Finset.range_orderEmbOfFin cs.val cs.prop).symm.subset
        (Finset.mem_compl.mpr hmem)
      dsimp only [x, cs]; rw [← hb, combineFragmentVec_orderEmb_compl, hb, hx₂.1]
  · by_cases hmem : i ∈ f.σ.val
    · obtain ⟨a, rfl⟩ := (Finset.range_orderEmbOfFin f.σ.val f.σ.prop).symm.subset hmem
      dsimp only [x]; rw [combineFragmentVec_orderEmb_mem]; exact hx₁.2 _ hij
    · obtain ⟨b, rfl⟩ := (Finset.range_orderEmbOfFin cs.val cs.prop).symm.subset
        (Finset.mem_compl.mpr hmem)
      dsimp only [x, cs]; rw [combineFragmentVec_orderEmb_compl]; exact hx₂.2 _ hij
  · rw [map_add, projFirst_fragmentMatrix_mulVec]
    simp only [x, combineFragmentVec_orderEmb_mem]
    rw [← projFirst_fragmentMatrix_mulVec, ← map_add, hproj₁]
  · rw [map_add, projLast_fragmentMatrix_mulVec]
    have hfun :
        (fun b ↦ x ((complFragment f.σ).val.orderEmbOfFin (complFragment f.σ).prop b)) =
          fun b ↦ x₂ ((complFragment f.σ).val.orderEmbOfFin (complFragment f.σ).prop b) :=
      funext fun b ↦ combineFragmentVec_orderEmb_compl f.σ _ _ b
    rw [hfun, ← projLast_fragmentMatrix_mulVec, ← map_add, hproj₂]

theorem facetSet_add_intVec {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (z z₀ : Fin (r + k) → ℤ)
    (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) (s : Fin 2) :
    facetSet M w ⟨z + z₀, σ, j, s⟩ =
      (· + M *ᵥ intVec z₀) '' facetSet M w ⟨z, σ, j, s⟩ := by
  by_cases hσ : IsUnit (fragmentMatrix M σ).det
  · rw [facetSet_of_isUnit_det (f := ⟨z + z₀, σ, j, s⟩) w hσ,
      facetSet_of_isUnit_det (f := ⟨z, σ, j, s⟩) w hσ]
    ext p; simp only [Set.mem_image, intVec_add, Matrix.mulVec_add]; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨fragmentMatrix M σ *ᵥ x + M *ᵥ intVec z, ⟨x, hx, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by abel⟩
  · rw [facetSet_of_not_isUnit_det (f := ⟨z + z₀, σ, j, s⟩) w hσ,
      facetSet_of_not_isUnit_det (f := ⟨z, σ, j, s⟩) w hσ, Set.image_empty]

private theorem defaultVec_mem_facetCoordBox {d : ℕ} (c : Fin d → ℝ) (j : Fin d) (s : Fin 2) :
    (fun i ↦ if i = j then (s.val : ℝ) else if c i < 0 then 1 else 0) ∈
      facetCoordBox c j s := by
  refine ⟨by simp, fun i hij ↦ ?_⟩; dsimp only; rw [ite_eq_right hij]
  exact ⟨fun hneg ↦ by rw [ite_eq_left hneg]; norm_num,
    fun hpos ↦ by rw [ite_eq_right (not_lt_of_gt hpos)]; norm_num⟩

/-- Projection of $\widetilde{\mathcal{F}}(\mathbf{z}, \sigma, j, 0)$ onto the first $r$
coordinates when $S_\sigma(M)$ is invertible. -/
theorem projFirst_tildeFacet_zero {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) {σ : Set.powersetCard (Fin (r + k)) r} (j : Fin (r + k))
    (hσ : IsUnit (fragmentMatrix M σ).det) :
    projFirst '' facetSet M w (tildeFacet z σ j 0) =
      (· + projFirst (M *ᵥ intVec z)) ''
        {u : Fin r → ℝ | ∃ x : Fin (r + k) → ℝ,
          (∀ a : Fin r, σ.val.orderEmbOfFin σ.prop a ≠ j →
            (((topSubmatrix M σ)⁻¹ *ᵥ wFirst w) a < 0 →
              0 < x (σ.val.orderEmbOfFin σ.prop a) ∧
                x (σ.val.orderEmbOfFin σ.prop a) ≤ 1) ∧
            (0 < ((topSubmatrix M σ)⁻¹ *ᵥ wFirst w) a →
              0 ≤ x (σ.val.orderEmbOfFin σ.prop a) ∧
                x (σ.val.orderEmbOfFin σ.prop a) < 1)) ∧
          ∑ i ∈ σ.val.erase j, x i • colFirst M i = u} := by
  rw [tildeFacet_zero, facetSet_of_isUnit_det (f := ⟨z, σ, j, 0⟩) w hσ]
  let c := (fragmentMatrix M σ)⁻¹ *ᵥ w
  have hsum_eq : ∀ x : Fin (r + k) → ℝ, x j = 0 →
      projFirst (fragmentMatrix M σ *ᵥ x) = ∑ i ∈ σ.val.erase j, x i • colFirst M i := by
    intro x hxj; rw [mulVec_eq_sum_col, map_sum]; simp_rw [map_smul, projFirst_col_fragmentMatrix]
    rw [← Finset.sum_subset (Finset.subset_univ (σ.val.erase j))]
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left (Finset.mem_of_mem_erase hi)]
    · intro i _ hi
      by_cases his : i ∈ σ.val
      · have hij : i = j := by by_contra hne; exact hi (Finset.mem_erase.mpr ⟨hne, his⟩)
        subst hij; simp [hxj]
      · rw [ite_eq_right his, smul_zero]
  ext p; simp only [Set.mem_image]; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨projFirst (fragmentMatrix M σ *ᵥ x), ⟨x, fun a ha ↦ ?_,
      (hsum_eq x (by simpa using hx.1)).symm⟩, (map_add projFirst _ _).symm⟩
    rw [← inv_fragmentMatrix_mulVec_of_mem w hσ a]; exact hx.2 _ ha
  · rintro ⟨u, ⟨x₀, hx₀, rfl⟩, rfl⟩
    let d := fun i ↦ if i = j then (0 : ℝ) else if c i < 0 then 1 else 0
    have hd : d ∈ facetCoordBox c j 0 := by simpa [d] using defaultVec_mem_facetCoordBox c j 0
    let x : Fin (r + k) → ℝ := fun i ↦ if i ∈ σ.val.erase j then x₀ i else d i
    have hxj : x j = 0 := by
      dsimp only [x]; rw [ite_eq_right (Finset.notMem_erase j σ.val)]; simp [d]
    refine ⟨fragmentMatrix M σ *ᵥ x + M *ᵥ intVec z, ⟨x, ⟨by simpa using hxj, fun i hij ↦ ?_⟩, rfl⟩,
      ?_⟩
    · dsimp only [x]
      by_cases his : i ∈ σ.val
      · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hij, his⟩)]
        obtain ⟨a, rfl⟩ := (Finset.range_orderEmbOfFin σ.val σ.prop).symm.subset his
        have hc_eq := inv_fragmentMatrix_mulVec_of_mem w hσ a
        simpa [c, hc_eq] using hx₀ a hij
      · rw [ite_eq_right fun h ↦ his (Finset.mem_of_mem_erase h)]
        exact hd.2 i hij
    · rw [map_add, hsum_eq x hxj]; congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by dsimp only [x]; rw [ite_eq_left hi]

/-- Projection of $\widetilde{\mathcal{F}}(\mathbf{z}, \sigma, j, 0)$ onto the last $k$
coordinates when $S_\sigma(M)$ is invertible. -/
theorem projLast_tildeFacet_zero {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) {σ : Set.powersetCard (Fin (r + k)) r} (j : Fin (r + k))
    (hσ : IsUnit (fragmentMatrix M σ).det) :
    projLast '' facetSet M w (tildeFacet z σ j 0) =
      (· + projLast (M *ᵥ intVec z)) ''
        {v : Fin k → ℝ | ∃ x : Fin (r + k) → ℝ,
          (∀ b : Fin k,
            (complFragment σ).val.orderEmbOfFin (complFragment σ).prop b ≠ j →
            (((botSubmatrix M (complFragment σ))⁻¹ *ᵥ wLast w) b < 0 →
              0 < x ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b) ∧
                x ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b) ≤ 1) ∧
            (0 < ((botSubmatrix M (complFragment σ))⁻¹ *ᵥ wLast w) b →
              0 ≤ x ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b) ∧
                x ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b) < 1)) ∧
          ∑ i ∈ (complFragment σ).val.erase j, x i • colLastNeg M i = v} := by
  rw [tildeFacet_zero, facetSet_of_isUnit_det (f := ⟨z, σ, j, 0⟩) w hσ]
  let c := (fragmentMatrix M σ)⁻¹ *ᵥ w
  let cs := complFragment σ
  have hsum_eq : ∀ x : Fin (r + k) → ℝ, x j = 0 →
      projLast (fragmentMatrix M σ *ᵥ x) = ∑ i ∈ cs.val.erase j, x i • colLastNeg M i := by
    intro x hxj; rw [mulVec_eq_sum_col, map_sum]; simp_rw [map_smul, projLast_col_fragmentMatrix]
    rw [← Finset.sum_subset (Finset.subset_univ (cs.val.erase j))]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        rw [ite_eq_right (Finset.mem_compl.mp (Finset.mem_of_mem_erase hi))]
    · intro i _ hi
      by_cases his : i ∈ σ.val
      · rw [ite_eq_left his, smul_zero]
      · have hij : i = j := by
          by_contra hne; exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_compl.mpr his⟩)
        subst hij; simp [hxj]
  ext p; simp only [Set.mem_image]; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨projLast (fragmentMatrix M σ *ᵥ x), ⟨x, fun b hb ↦ ?_,
      (hsum_eq x (by simpa using hx.1)).symm⟩, (map_add projLast _ _).symm⟩
    rw [← inv_fragmentMatrix_mulVec_of_mem_complFragment w hσ b]; exact hx.2 _ hb
  · rintro ⟨v, ⟨x₀, hx₀, rfl⟩, rfl⟩
    let d := fun i ↦ if i = j then (0 : ℝ) else if c i < 0 then 1 else 0
    have hd : d ∈ facetCoordBox c j 0 := by simpa [d] using defaultVec_mem_facetCoordBox c j 0
    let x : Fin (r + k) → ℝ := fun i ↦ if i ∈ cs.val.erase j then x₀ i else d i
    have hxj : x j = 0 := by
      dsimp only [x]; rw [ite_eq_right (Finset.notMem_erase j cs.val)]; simp [d]
    refine ⟨fragmentMatrix M σ *ᵥ x + M *ᵥ intVec z, ⟨x, ⟨by simpa using hxj, fun i hij ↦ ?_⟩, rfl⟩,
      ?_⟩
    · dsimp only [x]
      by_cases hics : i ∈ cs.val
      · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hij, hics⟩)]
        obtain ⟨b, rfl⟩ := (Finset.range_orderEmbOfFin cs.val cs.prop).symm.subset hics
        have hc_eq := inv_fragmentMatrix_mulVec_of_mem_complFragment w hσ b
        dsimp only [c, cs] at hc_eq ⊢; rw [hc_eq]; exact hx₀ b hij
      · rw [ite_eq_right fun h ↦ hics (Finset.mem_of_mem_erase h)]
        exact hd.2 i hij
    · rw [map_add, hsum_eq x hxj]; congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by dsimp only [x]; rw [ite_eq_left hi]

/-- Specialization of `projLast_tildeFacet_zero` when $\sigma = \tau \cup \{j\}$. -/
theorem projLast_tildeFacet_zero_insertTau {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (j : Fin (r + k)) (hj : j ∈ complTau hr τ)
    (hσ : IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det) :
    projLast '' facetSet M w (tildeFacet z (insertTau hr τ j hj) j 0) =
      (· + projLast (M *ᵥ intVec z)) ''
        halfOpenParallelepiped (botSubmatrix M (eraseComplTau hr τ j hj)) (wLast w) := by
  have hcs_eq := eraseComplTau_eq_complFragment_insertTau hr τ j hj
  have hbot : IsUnit (botSubmatrix M (eraseComplTau hr τ j hj)).det :=
    hcs_eq ▸ isUnit_det_botSubmatrix_of_fragmentMatrix hσ
  rw [projLast_tildeFacet_zero w z j hσ,
    halfOpenParallelepiped_eq_of_isUnit_det (hw.botSubmatrix _) hbot, hcs_eq]
  congr 1; set cs := complFragment (insertTau hr τ j hj)
  have hj_notMem : j ∉ cs.val := by
    change j ∉ (insert j τ.val)ᶜ; rw [Finset.mem_compl, not_not]; exact Finset.mem_insert_self j _
  ext v; simp only [Set.mem_image, mem_halfOpenCoordBox_iff, Set.mem_ofPred_eq]
  rw [Finset.erase_eq_of_notMem hj_notMem]; constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun b ↦ x (cs.val.orderEmbOfFin cs.prop b),
      fun b ↦ hx b fun h ↦ hj_notMem (h ▸ Finset.orderEmbOfFin_mem cs.val cs.prop b), ?_⟩
    rw [mulVec_eq_sum_col]; exact sum_orderEmb_eq cs x (colLastNeg M)
  · rintro ⟨y, hy, rfl⟩
    refine ⟨combineFragmentVec (insertTau hr τ j hj) 0 y, fun b _ ↦ ?_, ?_⟩
    · rw [combineFragmentVec_orderEmb_compl]; exact hy b
    · rw [mulVec_eq_sum_col, ← sum_orderEmb_eq cs _ (colLastNeg M)]
      exact Finset.sum_congr rfl fun b _ ↦ by
        dsimp only [col_botSubmatrix, cs]; rw [combineFragmentVec_orderEmb_compl]

/-- Specialization of `projFirst_tildeFacet_zero` when $\sigma = \gamma \setminus \{j\}$. -/
theorem projFirst_tildeFacet_zero_eraseGamma {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (j : Fin (r + k)) (hj : j ∈ γ)
    (hσ : IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det) :
    projFirst '' facetSet M w (tildeFacet z (eraseGamma γ j hj) j 0) =
      (· + projFirst (M *ᵥ intVec z)) ''
        halfOpenParallelepiped (topSubmatrix M (eraseGamma γ j hj)) (wFirst w) := by
  have htop := isUnit_det_topSubmatrix_of_fragmentMatrix hσ
  rw [projFirst_tildeFacet_zero w z j hσ,
    halfOpenParallelepiped_eq_of_isUnit_det (hw.topSubmatrix _) htop]
  congr 1; set σ := eraseGamma γ j hj
  have hj_notMem : j ∉ σ.val := Finset.notMem_erase j γ.val
  ext u; simp only [Set.mem_image, mem_halfOpenCoordBox_iff, Set.mem_ofPred_eq]
  rw [Finset.erase_eq_of_notMem hj_notMem]; constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun a ↦ x (σ.val.orderEmbOfFin σ.prop a),
      fun a ↦ hx a fun h ↦ hj_notMem (h ▸ Finset.orderEmbOfFin_mem σ.val σ.prop a), ?_⟩
    rw [mulVec_eq_sum_col]; exact sum_orderEmb_eq σ x (colFirst M)
  · rintro ⟨y, hy, rfl⟩
    refine ⟨combineFragmentVec σ y 0, fun a _ ↦ ?_, ?_⟩
    · rw [combineFragmentVec_orderEmb_mem]; exact hy a
    · rw [mulVec_eq_sum_col, ← sum_orderEmb_eq σ _ (colFirst M)]
      exact Finset.sum_congr rfl fun a _ ↦ by
        dsimp only [col_topSubmatrix]; rw [combineFragmentVec_orderEmb_mem]

private theorem facetSet_tildeFacet_one_eq {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) :
    facetSet M w (tildeFacet z σ j 1) =
      (· + ((fragmentMatrix M σ).col j +
        if j ∈ σ.val then -M.col j else M.col j)) ''
        facetSet M w (tildeFacet z σ j 0) := by
  rw [tildeFacet_zero]
  by_cases hj : j ∈ σ.val
  · rw [tildeFacet_of_mem z hj 1]
    change facetSet M w ⟨z - (1 : ℤ) • Pi.single j 1, σ, j, 1⟩ = _
    rw [one_smul, sub_eq_add_neg, facetSet_add_intVec, facetSet_one_eq, ite_eq_left hj,
      Set.image_image, intVec_neg, intVec_single, Matrix.mulVec_neg, Int.cast_one,
      Matrix.mulVec_single_one]
    ext p; simp [add_assoc]
  · rw [tildeFacet_of_notMem z hj 1]
    change facetSet M w ⟨z + (1 : ℤ) • Pi.single j 1, σ, j, 1⟩ = _
    rw [one_smul, facetSet_add_intVec, facetSet_one_eq, ite_eq_right hj, Set.image_image,
      intVec_single, Int.cast_one, Matrix.mulVec_single_one]
    ext p; simp [add_assoc]

/-- Projection of $\widetilde{\mathcal{F}}(\mathbf{z}, \sigma, j, 1)$ onto the first $r$
coordinates in terms of $\widetilde{\mathcal{F}}(\mathbf{z}, \sigma, j, 0)$. -/
theorem projFirst_tildeFacet_one {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) :
    projFirst '' facetSet M w (tildeFacet z σ j 1) =
      if j ∈ σ.val then projFirst '' facetSet M w (tildeFacet z σ j 0)
      else (· + colFirst M j) '' (projFirst '' facetSet M w (tildeFacet z σ j 0)) := by
  rw [facetSet_tildeFacet_one_eq, ← Set.image_comp]
  by_cases hj : j ∈ σ.val
  · rw [ite_eq_left hj, ite_eq_left hj]
    congr 1; ext i row; simp [hj]
  · rw [ite_eq_right hj, ite_eq_right hj, ← Set.image_comp]
    congr 1; ext i row; simp [hj]

/-- Projection of $\widetilde{\mathcal{F}}(\mathbf{z}, \sigma, j, 1)$ onto the last $k$
coordinates in terms of $\widetilde{\mathcal{F}}(\mathbf{z}, \sigma, j, 0)$. -/
theorem projLast_tildeFacet_one {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (z : Fin (r + k) → ℤ) (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) :
    projLast '' facetSet M w (tildeFacet z σ j 1) =
      if j ∈ σ.val then
        (· + colLastNeg M j) '' (projLast '' facetSet M w (tildeFacet z σ j 0))
      else projLast '' facetSet M w (tildeFacet z σ j 0) := by
  rw [facetSet_tildeFacet_one_eq, ← Set.image_comp]
  by_cases hj : j ∈ σ.val
  · rw [ite_eq_left hj, ite_eq_left hj, ← Set.image_comp]
    congr 1; ext i row; simp [hj]
  · rw [ite_eq_right hj, ite_eq_right hj]
    congr 1; ext i row; simp [hj]

/-! ### 3. Grouping Facets and Relative Interior Projections -/

/-- Parameter map `(j, s) ↦ tildeFacet z (insertTau hr τ j hj) j s` indexing `facetGroupTau`. -/
def facetGroupTauEntry {r k : ℕ} (hr : 0 < r) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (js : {j : Fin (r + k) // j ∈ (complTau hr τ).val} × Fin 2) : FacetIndex r k :=
  tildeFacet z (insertTau hr τ js.1.val js.1.prop) js.1.val js.2

theorem facetGroupTauEntry_injective {r k : ℕ} (hr : 0 < r) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) :
    Function.Injective (facetGroupTauEntry hr z τ) := by
  rintro ⟨⟨j₁, hj₁⟩, s₁⟩ ⟨⟨j₂, hj₂⟩, s₂⟩ h
  have hj_eq : j₁ = j₂ := congrArg FacetIndex.j h
  have hs_eq : s₁ = s₂ := congrArg FacetIndex.s h
  subst hj_eq hs_eq; rfl

/-- Finite collection $\mathbf{F}(\mathbf{z}, \tau)$ of $2(k+1)$ facets parameterized by
$j \in \widehat{\tau}$ and $s \in \{0, 1\}$. -/
def facetGroupTau {r k : ℕ} (hr : 0 < r) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) : Finset (FacetIndex r k) :=
  ((complTau hr τ).val.attach ×ˢ (Finset.univ : Finset (Fin 2))).map
    ⟨facetGroupTauEntry hr z τ, facetGroupTauEntry_injective hr z τ⟩

theorem mem_facetGroupTau_iff {r k : ℕ} (hr : 0 < r) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (f : FacetIndex r k) :
    f ∈ facetGroupTau hr z τ ↔
      ∃ (j : Fin (r + k)) (hj : j ∈ complTau hr τ) (s : Fin 2),
        f = tildeFacet z (insertTau hr τ j hj) j s := by
  simp only [facetGroupTau, Finset.mem_map, Finset.mem_product, Finset.mem_attach, Finset.mem_univ,
    and_self, true_and, Function.Embedding.coeFn_mk, Prod.exists, Subtype.exists]
  exact ⟨fun ⟨j, hj, s, h⟩ ↦ ⟨j, hj, s, h.symm⟩, fun ⟨j, hj, s, h⟩ ↦ ⟨j, hj, s, h.symm⟩⟩

/-- Parameter map `(j, s) ↦ tildeFacet z (eraseGamma γ j hj) j s` indexing `facetGroupGamma`. -/
def facetGroupGammaEntry {r k : ℕ} (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (js : {j : Fin (r + k) // j ∈ γ.val} × Fin 2) : FacetIndex r k :=
  tildeFacet z (eraseGamma γ js.1.val js.1.prop) js.1.val js.2

theorem facetGroupGammaEntry_injective {r k : ℕ} (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) :
    Function.Injective (facetGroupGammaEntry z γ) := by
  rintro ⟨⟨j₁, hj₁⟩, s₁⟩ ⟨⟨j₂, hj₂⟩, s₂⟩ h
  have hj_eq : j₁ = j₂ := congrArg FacetIndex.j h
  have hs_eq : s₁ = s₂ := congrArg FacetIndex.s h
  subst hj_eq hs_eq; rfl

/-- Finite collection $\overline{\mathbf{F}}(\mathbf{z}, \gamma)$ of $2(r+1)$ facets parameterized
by $j \in \gamma$ and $s \in \{0, 1\}$. -/
def facetGroupGamma {r k : ℕ} (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) : Finset (FacetIndex r k) :=
  (γ.val.attach ×ˢ (Finset.univ : Finset (Fin 2))).map
    ⟨facetGroupGammaEntry z γ, facetGroupGammaEntry_injective z γ⟩

theorem mem_facetGroupGamma_iff {r k : ℕ} (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (f : FacetIndex r k) :
    f ∈ facetGroupGamma z γ ↔
      ∃ (j : Fin (r + k)) (hj : j ∈ γ) (s : Fin 2),
        f = tildeFacet z (eraseGamma γ j hj) j s := by
  simp only [facetGroupGamma, Finset.mem_map, Finset.mem_product, Finset.mem_attach,
    Finset.mem_univ, and_self, true_and, Function.Embedding.coeFn_mk, Prod.exists, Subtype.exists]
  exact ⟨fun ⟨j, hj, s, h⟩ ↦ ⟨j, hj, s, h.symm⟩, fun ⟨j, hj, s, h⟩ ↦ ⟨j, hj, s, h.symm⟩⟩

/-- Erase $j \in \sigma$ from an $r$-subset $\sigma$ to obtain an $(r-1)$-subset. -/
def eraseFragment {r k : ℕ} (σ : Set.powersetCard (Fin (r + k)) r)
    (j : Fin (r + k)) (hj : j ∈ σ) : Set.powersetCard (Fin (r + k)) (r - 1) :=
  ⟨σ.val.erase j, by rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hj, σ.prop]⟩

@[simp] theorem val_eraseFragment {r k : ℕ} (σ : Set.powersetCard (Fin (r + k)) r)
    (j : Fin (r + k)) (hj : j ∈ σ) : (eraseFragment σ j hj).val = σ.val.erase j := rfl

theorem mem_complTau_eraseFragment {r k : ℕ} (hr : 0 < r) (σ : Set.powersetCard (Fin (r + k)) r)
    (j : Fin (r + k)) (hj : j ∈ σ) : j ∈ complTau hr (eraseFragment σ j hj) := by
  rw [mem_complTau]; exact Finset.notMem_erase j σ.val

@[simp] theorem insertTau_eraseFragment {r k : ℕ} (hr : 0 < r)
    (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) (hj : j ∈ σ) :
    insertTau hr (eraseFragment σ j hj) j (mem_complTau_eraseFragment hr σ j hj) = σ :=
  Subtype.ext (Finset.insert_erase hj)

@[simp] theorem eraseFragment_insertTau {r k : ℕ} (hr : 0 < r)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (j : Fin (r + k)) (hj : j ∈ complTau hr τ)
    (hmem : j ∈ insertTau hr τ j hj) :
    eraseFragment (insertTau hr τ j hj) j hmem = τ :=
  Subtype.ext (Finset.erase_insert ((mem_complTau hr τ j).mp hj))

/-- Insert $j \notin \sigma$ into an $r$-subset $\sigma$ to obtain an $(r+1)$-subset. -/
def insertFragment {r k : ℕ} (σ : Set.powersetCard (Fin (r + k)) r)
    (j : Fin (r + k)) (hj : j ∉ σ) : Set.powersetCard (Fin (r + k)) (r + 1) :=
  ⟨insert j σ.val, by rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hj, σ.prop]⟩

@[simp] theorem val_insertFragment {r k : ℕ} (σ : Set.powersetCard (Fin (r + k)) r)
    (j : Fin (r + k)) (hj : j ∉ σ) : (insertFragment σ j hj).val = insert j σ.val := rfl

theorem mem_insertFragment_self {r k : ℕ} (σ : Set.powersetCard (Fin (r + k)) r)
    (j : Fin (r + k)) (hj : j ∉ σ) : j ∈ insertFragment σ j hj :=
  Finset.mem_insert_self j σ.val

@[simp] theorem eraseGamma_insertFragment {r k : ℕ} (σ : Set.powersetCard (Fin (r + k)) r)
    (j : Fin (r + k)) (hj : j ∉ σ) :
    eraseGamma (insertFragment σ j hj) j (mem_insertFragment_self σ j hj) = σ :=
  Subtype.ext (Finset.erase_insert hj)

@[simp] theorem insertFragment_eraseGamma {r k : ℕ}
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (j : Fin (r + k)) (hj : j ∈ γ)
    (hnot : j ∉ eraseGamma γ j hj) :
    insertFragment (eraseGamma γ j hj) j hnot = γ :=
  Subtype.ext (Finset.insert_erase hj)

/-- When $j \in \sigma$, the facet `(z, σ, j, s)` coincides with
`tildeFacet (z + s • e_j) σ j s` and belongs to `facetGroupTau hr (z + s • e_j) (σ \ {j})`. -/
theorem mem_facetGroupTau_of_mem {r k : ℕ} (hr : 0 < r) (z : Fin (r + k) → ℤ)
    (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) (hj : j ∈ σ) (s : Fin 2) :
    (⟨z, σ, j, s⟩ : FacetIndex r k) = tildeFacet (z + (s.val : ℤ) • Pi.single j 1) σ j s ∧
      (⟨z, σ, j, s⟩ : FacetIndex r k) ∈
        facetGroupTau hr (z + (s.val : ℤ) • Pi.single j 1) (eraseFragment σ j hj) := by
  have heq : (⟨z, σ, j, s⟩ : FacetIndex r k) =
      tildeFacet (z + (s.val : ℤ) • Pi.single j 1) σ j s := by
    rw [tildeFacet_of_mem _ hj s, add_sub_cancel_right]
  refine ⟨heq, (mem_facetGroupTau_iff hr _ _ _).mpr ⟨j, mem_complTau_eraseFragment hr σ j hj, s,
    by rw [insertTau_eraseFragment]; exact heq⟩⟩

/-- When $j \notin \sigma$, the facet `(z, σ, j, s)` coincides with
`tildeFacet (z - s • e_j) σ j s` and belongs to `facetGroupGamma (z - s • e_j) (σ ∪ {j})`. -/
theorem mem_facetGroupGamma_of_notMem {r k : ℕ} (z : Fin (r + k) → ℤ)
    (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) (hj : j ∉ σ) (s : Fin 2) :
    (⟨z, σ, j, s⟩ : FacetIndex r k) = tildeFacet (z - (s.val : ℤ) • Pi.single j 1) σ j s ∧
      (⟨z, σ, j, s⟩ : FacetIndex r k) ∈
        facetGroupGamma (z - (s.val : ℤ) • Pi.single j 1) (insertFragment σ j hj) := by
  have heq : (⟨z, σ, j, s⟩ : FacetIndex r k) =
      tildeFacet (z - (s.val : ℤ) • Pi.single j 1) σ j s := by
    rw [tildeFacet_of_notMem _ hj s, sub_add_cancel]
  refine ⟨heq, (mem_facetGroupGamma_iff _ _ _).mpr ⟨j, mem_insertFragment_self σ j hj, s,
    by rw [eraseGamma_insertFragment]; exact heq⟩⟩

/-- Disjoint-sum index type for all `facetGroupTau` and `facetGroupGamma` elements across all
`z`, `τ`, and `γ`. -/
abbrev FacetGroupsSum (r k : ℕ) (hr : 0 < r) : Type :=
  (Σ (p : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) (r - 1)),
    {f : FacetIndex r k // f ∈ facetGroupTau hr p.1 p.2}) ⊕
  (Σ (p : (Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) (r + 1)),
    {f : FacetIndex r k // f ∈ facetGroupGamma p.1 p.2})

/-- Canonical bijection between the disjoint union of all `facetGroupTau` and `facetGroupGamma`
collections and `FacetIndex r k`. -/
def facetGroupsEquiv {r k : ℕ} (hr : 0 < r) : FacetGroupsSum r k hr ≃ FacetIndex r k where
  toFun
    | .inl ⟨_, f⟩ => f.val
    | .inr ⟨_, f⟩ => f.val
  invFun f :=
    if hj : f.j ∈ f.σ.val then
      .inl ⟨(f.z + (f.s.val : ℤ) • Pi.single f.j 1, eraseFragment f.σ f.j hj),
        ⟨f, (mem_facetGroupTau_of_mem hr f.z f.σ f.j hj f.s).2⟩⟩
    else
      .inr ⟨(f.z - (f.s.val : ℤ) • Pi.single f.j 1, insertFragment f.σ f.j hj),
        ⟨f, (mem_facetGroupGamma_of_notMem f.z f.σ f.j hj f.s).2⟩⟩
  left_inv x := by
    rcases x with ⟨⟨z, τ⟩, ⟨f, hf⟩⟩ | ⟨⟨z, γ⟩, ⟨f, hf⟩⟩
    · obtain ⟨j, hj, s, rfl⟩ := (mem_facetGroupTau_iff hr z τ f).mp hf
      have hmem : j ∈ (insertTau hr τ j hj).val := Finset.mem_insert_self j τ.val
      dsimp only; split_ifs with hmem'
      · congr 1
        have hz : (tildeFacet z (insertTau hr τ j hj) j s).z + (s.val : ℤ) • Pi.single j 1 = z :=
          by rw [tildeFacet_of_mem z hmem s]; exact sub_add_cancel _ _
        exact Sigma.subtype_ext (Prod.ext hz (eraseFragment_insertTau hr τ j hj hmem')) rfl
      · exact False.elim (hmem' hmem)
    · obtain ⟨j, hj, s, rfl⟩ := (mem_facetGroupGamma_iff z γ f).mp hf
      have hnot : j ∉ (eraseGamma γ j hj).val := Finset.notMem_erase j γ.val
      dsimp only; split_ifs with hmem'
      · exact False.elim (hnot hmem')
      · congr 1
        have hz : (tildeFacet z (eraseGamma γ j hj) j s).z - (s.val : ℤ) • Pi.single j 1 = z :=
          by rw [tildeFacet_of_notMem z hnot s]; exact add_sub_cancel_right _ _
        exact Sigma.subtype_ext (Prod.ext hz (insertFragment_eraseGamma γ j hj hmem')) rfl
  right_inv f := by by_cases hj : f.j ∈ f.σ.val <;> simp [hj]

/-- Index type for all facet groups `(z, τ)` and `(z, γ)`. -/
abbrev FacetGroupKey (r k : ℕ) : Type :=
  ((Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) (r - 1)) ⊕
    ((Fin (r + k) → ℤ) × Set.powersetCard (Fin (r + k)) (r + 1))

/-- Indexed set family mapping each `(z, τ)` or `(z, γ)` to the corresponding subset of
`FacetIndex r k`. -/
def facetGroupFamily (r k : ℕ) (hr : 0 < r) : FacetGroupKey r k → Set (FacetIndex r k)
  | .inl (z, τ) => (facetGroupTau hr z τ : Set (FacetIndex r k))
  | .inr (z, γ) => (facetGroupGamma z γ : Set (FacetIndex r k))

/-- Set-partition of `FacetIndex r k`: the collections `facetGroupTau` and `facetGroupGamma` are
pairwise disjoint and their union covers `Set.univ : Set (FacetIndex r k)`. -/
theorem iUnion_facetGroups_eq_univ {r k : ℕ} (hr : 0 < r) :
    (⋃ idx : FacetGroupKey r k, facetGroupFamily r k hr idx) = Set.univ ∧
      Pairwise (Disjoint on facetGroupFamily r k hr) := by
  refine ⟨Set.eq_univ_of_forall fun f ↦ ?_,
    fun idx₁ idx₂ hne ↦ Set.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_⟩
  · have hg := (facetGroupsEquiv (k := k) hr).apply_symm_apply f
    rcases h : (facetGroupsEquiv (k := k) hr).symm f with ⟨p, g⟩ | ⟨p, g⟩ <;>
      (rw [h] at hg; change g.val = f at hg)
    · exact Set.mem_iUnion.mpr ⟨.inl p, hg ▸ g.prop⟩
    · exact Set.mem_iUnion.mpr ⟨.inr p, hg ▸ g.prop⟩
  · rcases idx₁ with ⟨z₁, τ₁⟩ | ⟨z₁, γ₁⟩ <;> rcases idx₂ with ⟨z₂, τ₂⟩ | ⟨z₂, γ₂⟩
    · have hx := ((facetGroupsEquiv hr).symm_apply_eq.mpr
        (rfl : facetGroupsEquiv hr (.inl ⟨(z₁, τ₁), ⟨f, hf₁⟩⟩) = f)).symm.trans
        ((facetGroupsEquiv hr).symm_apply_eq.mpr
          (rfl : facetGroupsEquiv hr (.inl ⟨(z₂, τ₂), ⟨f, hf₂⟩⟩) = f))
      exact congrArg Sum.inl (congrArg Sigma.fst (Sum.inl.inj hx))
    · exact nomatch ((facetGroupsEquiv hr).symm_apply_eq.mpr
        (rfl : facetGroupsEquiv hr (.inl ⟨(z₁, τ₁), ⟨f, hf₁⟩⟩) = f)).symm.trans
        ((facetGroupsEquiv hr).symm_apply_eq.mpr
          (rfl : facetGroupsEquiv hr (.inr ⟨(z₂, γ₂), ⟨f, hf₂⟩⟩) = f))
    · exact nomatch ((facetGroupsEquiv hr).symm_apply_eq.mpr
        (rfl : facetGroupsEquiv hr (.inr ⟨(z₁, γ₁), ⟨f, hf₁⟩⟩) = f)).symm.trans
        ((facetGroupsEquiv hr).symm_apply_eq.mpr
          (rfl : facetGroupsEquiv hr (.inl ⟨(z₂, τ₂), ⟨f, hf₂⟩⟩) = f))
    · have hx := ((facetGroupsEquiv hr).symm_apply_eq.mpr
        (rfl : facetGroupsEquiv hr (.inr ⟨(z₁, γ₁), ⟨f, hf₁⟩⟩) = f)).symm.trans
        ((facetGroupsEquiv hr).symm_apply_eq.mpr
          (rfl : facetGroupsEquiv hr (.inr ⟨(z₂, γ₂), ⟨f, hf₂⟩⟩) = f))
      exact congrArg Sum.inr (congrArg Sigma.fst (Sum.inr.inj hx))

private theorem intrinsicInterior_eq_interior_of_nonempty_interior
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V}
    (hs : (interior s).Nonempty) :
    intrinsicInterior ℝ s = interior s := by
  have htop : affineSpan ℝ s = ⊤ :=
    top_unique <| (isOpen_interior.affineSpan_eq_top hs) ▸ affineSpan_mono ℝ interior_subset
  let he : Homeomorph (affineSpan ℝ s) V :=
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, htop.symm ▸ AffineSubspace.mem_top ℝ V x⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val, continuous_invFun := continuous_id.subtype_mk _ }
  ext x; simp only [mem_intrinsicInterior]; constructor
  · rintro ⟨y, hy, rfl⟩
    have hpre : ((↑) ⁻¹' s : Set (affineSpan ℝ s)) = he ⁻¹' s := rfl
    rw [hpre, ← he.preimage_interior, Set.mem_preimage] at hy; exact hy
  · intro hx; refine ⟨he.symm x, ?_, rfl⟩
    have hpre : ((↑) ⁻¹' s : Set (affineSpan ℝ s)) = he ⁻¹' s := rfl
    rw [hpre, ← he.preimage_interior, Set.mem_preimage]; exact hx

private def piSplitAtLinearEquiv (d : ℕ) (j : Fin d) :
    (Fin d → ℝ) ≃ₗ[ℝ] ℝ × ({i : Fin d // i ≠ j} → ℝ) where
  toFun x := (x j, fun i ↦ x i.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p i := if hi : i = j then p.1 else p.2 ⟨i, hi⟩
  left_inv x := by ext i; by_cases hi : i = j <;> simp [hi]
  right_inv p := by
    ext
    · simp
    · rename_i i; exact dite_eq_right i.prop

private theorem coord_interval_interior_closure {c : ℝ} (hc : c ≠ 0) :
    let I : Set ℝ := {t | (c < 0 → 0 < t ∧ t ≤ 1) ∧ (0 < c → 0 ≤ t ∧ t < 1)}
    interior I = Set.Ioo 0 1 ∧ closure I = Set.Icc 0 1 := by
  intro I
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hI : I = Set.Ioc 0 1 := by ext t; simp [I, hneg, not_lt_of_gt hneg, Set.mem_Ioc]
    rw [hI, interior_Ioc, closure_Ioc zero_ne_one]; exact ⟨rfl, rfl⟩
  · have hI : I = Set.Ico 0 1 := by ext t; simp [I, hpos, not_lt_of_gt hpos, Set.mem_Ico]
    rw [hI, interior_Ico, closure_Ico zero_ne_one]; exact ⟨rfl, rfl⟩

private theorem intrinsicInterior_facetCoordBox {d : ℕ} {c : Fin d → ℝ}
    (hc : ∀ i, c i ≠ 0) (j : Fin d) (s : Fin 2) :
    intrinsicInterior ℝ (facetCoordBox c j s) =
      {x | x j = (s.val : ℝ) ∧ ∀ i ≠ j, 0 < x i ∧ x i < 1} := by
  let φ := (piSplitAtLinearEquiv d j).toAffineEquiv
  let B : Set ({i : Fin d // i ≠ j} → ℝ) :=
    Set.pi Set.univ fun i ↦
      {t : ℝ | (c i.val < 0 → 0 < t ∧ t ≤ 1) ∧ (0 < c i.val → 0 ≤ t ∧ t < 1)}
  have himg : φ '' facetCoordBox c j s = {(s.val : ℝ)} ×ˢ B := by
    ext ⟨r, y⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, B, Set.mem_univ_pi]
    constructor
    · rintro ⟨x, hx, heq⟩
      have hy : (fun i : {i // i ≠ j} ↦ x i.val) = y := congrArg Prod.snd heq
      exact ⟨(congrArg Prod.fst heq).symm.trans hx.1,
        fun i ↦ by rw [← congrFun hy i]; exact hx.2 i.val i.prop⟩
    · rintro ⟨rfl, hy⟩
      let x₀ : Fin d → ℝ := fun i ↦ if hi : i = j then (s.val : ℝ) else y ⟨i, hi⟩
      refine ⟨x₀, ⟨by simp [x₀], fun i hij ↦ ?_⟩, ?_⟩
      · dsimp only [x₀]; rw [dite_eq_right hij]; exact hy ⟨i, hij⟩
      · change (x₀ j, fun i : {i // i ≠ j} ↦ x₀ i.val) = ((s.val : ℝ), y)
        ext
        · simp [x₀]
        · rename_i i; exact dite_eq_right i.prop
  have hintB : interior B = Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1 := by
    rw [interior_pi_set Set.finite_univ]; ext y; simp only [Set.mem_univ_pi]
    exact forall_congr' fun i ↦ by rw [(coord_interval_interior_closure (hc i.val)).1]
  have hneB : (interior B).Nonempty := by rw [hintB]; exact ⟨fun _ ↦ 1 / 2, fun _ _ ↦ by norm_num⟩
  have hφ_int := AffineEquiv.intrinsicInterior_image φ (facetCoordBox c j s)
  rw [himg, intrinsicInterior_prod_eq, intrinsicInterior_singleton,
    intrinsicInterior_eq_interior_of_nonempty_interior hneB, hintB] at hφ_int
  ext x; rw [← φ.injective.mem_set_image, ← hφ_int]
  simp only [φ, LinearEquiv.coe_toAffineEquiv, piSplitAtLinearEquiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ_pi,
    Set.mem_Ioo, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hij ↦ h2 ⟨i, hij⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ h2 i.val i.prop⟩⟩

private theorem closure_facetCoordBox {d : ℕ} {c : Fin d → ℝ}
    (hc : ∀ i, c i ≠ 0) (j : Fin d) (s : Fin 2) :
    closure (facetCoordBox c j s) =
      {x | x j = (s.val : ℝ) ∧ ∀ i ≠ j, 0 ≤ x i ∧ x i ≤ 1} := by
  have hpi : facetCoordBox c j s = Set.pi Set.univ fun i ↦
      if i = j then {(s.val : ℝ)}
      else {t : ℝ | (c i < 0 → 0 < t ∧ t ≤ 1) ∧ (0 < c i → 0 ≤ t ∧ t < 1)} := by
    ext x; simp only [mem_facetCoordBox_iff, Set.mem_univ_pi]; constructor
    · rintro ⟨hxj, hxi⟩ i; by_cases hij : i = j
      · subst hij; simp [hxj]
      · rw [ite_eq_right hij]; exact hxi i hij
    · intro hx; refine ⟨by simpa using hx j, fun i hij ↦ ?_⟩
      have hi := hx i; rw [ite_eq_right hij] at hi; exact hi
  rw [hpi, closure_pi_set]; ext x; simp only [Set.mem_univ_pi, Set.mem_ofPred_eq]; constructor
  · intro hx; refine ⟨by simpa using hx j, fun i hij ↦ ?_⟩
    have hi := hx i
    rw [ite_eq_right hij, (coord_interval_interior_closure (hc i)).2, Set.mem_Icc] at hi; exact hi
  · rintro ⟨hxj, hxi⟩ i; by_cases hij : i = j
    · subst hij; simp [hxj]
    · rw [ite_eq_right hij, (coord_interval_interior_closure (hc i)).2, Set.mem_Icc]
      exact hxi i hij

private noncomputable def matrixTranslateAffineEquiv {d : ℕ}
    (N : Matrix (Fin d) (Fin d) ℝ) (hN : IsUnit N.det) (v : Fin d → ℝ) :
    (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) :=
  (N.toLinearEquiv (Pi.basisFun ℝ (Fin d)) hN).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ (Fin d → ℝ) v)

private theorem matrixTranslateAffineEquiv_apply {d : ℕ}
    (N : Matrix (Fin d) (Fin d) ℝ) (hN : IsUnit N.det) (v x : Fin d → ℝ) :
    matrixTranslateAffineEquiv N hN v x = N *ᵥ x + v := by
  simp [matrixTranslateAffineEquiv, Matrix.toLinearEquiv, Matrix.toLin_eq_toLin',
    Matrix.toLin'_apply, vadd_eq_add, add_comm]

/-- Explicit coordinate description of the relative interior of a nondegenerate facet. -/
theorem intrinsicInterior_facetSet {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) {f : FacetIndex r k}
    (hσ : IsUnit (fragmentMatrix M f.σ).det) :
    intrinsicInterior ℝ (facetSet M w f) =
      (fun x ↦ fragmentMatrix M f.σ *ᵥ x + M *ᵥ intVec f.z) ''
        {x | x f.j = (f.s.val : ℝ) ∧ ∀ i ≠ f.j, 0 < x i ∧ x i < 1} := by
  have hc := (isColGeneric_iff_inv_mulVec_ne_zero (fragmentMatrix M f.σ) hσ w).mp
    (hw.fragmentMatrix f.σ)
  let Φ := matrixTranslateAffineEquiv (fragmentMatrix M f.σ) hσ (M *ᵥ intVec f.z)
  have hΦ : (fun x ↦ fragmentMatrix M f.σ *ᵥ x + M *ᵥ intVec f.z) = ⇑Φ :=
    funext (fun x ↦ (matrixTranslateAffineEquiv_apply _ hσ _ x).symm)
  rw [facetSet_of_isUnit_det w hσ, hΦ, AffineEquiv.intrinsicInterior_image,
    intrinsicInterior_facetCoordBox hc]

/-- Explicit coordinate description of the topological closure of a nondegenerate facet. -/
theorem closure_facetSet {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) {f : FacetIndex r k}
    (hσ : IsUnit (fragmentMatrix M f.σ).det) :
    closure (facetSet M w f) =
      (fun x ↦ fragmentMatrix M f.σ *ᵥ x + M *ᵥ intVec f.z) ''
        {x | x f.j = (f.s.val : ℝ) ∧ ∀ i ≠ f.j, 0 ≤ x i ∧ x i ≤ 1} := by
  have hc := (isColGeneric_iff_inv_mulVec_ne_zero (fragmentMatrix M f.σ) hσ w).mp
    (hw.fragmentMatrix f.σ)
  let Φ := (AffineEquiv.toContinuousAffineEquiv
    (matrixTranslateAffineEquiv (fragmentMatrix M f.σ) hσ (M *ᵥ intVec f.z))).toHomeomorph
  have hΦ : (fun x ↦ fragmentMatrix M f.σ *ᵥ x + M *ᵥ intVec f.z) = ⇑Φ :=
    funext (fun x ↦ (matrixTranslateAffineEquiv_apply _ hσ _ x).symm)
  rw [facetSet_of_isUnit_det w hσ, hΦ, ← Φ.image_closure, closure_facetCoordBox hc]

/-- Every nondegenerate facet has nonempty relative interior. -/
theorem nonempty_intrinsicInterior_facetSet {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) {f : FacetIndex r k}
    (hσ : IsUnit (fragmentMatrix M f.σ).det) :
    (intrinsicInterior ℝ (facetSet M w f)).Nonempty := by
  rw [intrinsicInterior_facetSet hw hσ]
  refine Set.Nonempty.image _ ⟨fun i ↦ if i = f.j then (f.s.val : ℝ) else 1 / 2, by simp,
    fun i hij ↦ ?_⟩
  dsimp only; rw [ite_eq_right hij]; norm_num

/-- A point `p ∈ facetSet M w f` lies in `intrinsicInterior ℝ (facetSet M w f)` if and only if
`p ∉ intrinsicFrontier ℝ (facetSet M w f)`. -/
theorem mem_intrinsicInterior_facetSet_iff_notMem_intrinsicFrontier {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    {f : FacetIndex r k} {p : Fin (r + k) → ℝ} (hp : p ∈ facetSet M w f) :
    p ∈ intrinsicInterior ℝ (facetSet M w f) ↔
      p ∉ intrinsicFrontier ℝ (facetSet M w f) := by
  have hp_cl : p ∈ intrinsicClosure ℝ (facetSet M w f) := subset_intrinsicClosure hp
  rw [← intrinsicClosure_sdiff_intrinsicInterior (s := facetSet M w f) (𝕜 := ℝ), Set.mem_sdiff,
    not_and, not_not]
  exact ⟨fun h _ ↦ h, fun h ↦ h hp_cl⟩

/-- The topological frontier of a nondegenerate tile $\mathcal{T}(\mathbf{z}, \sigma)$ is the union
of the closures of its $2(r+k)$ facets. -/
theorem frontier_tile {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} (hσ : IsUnit (fragmentMatrix M σ).det) :
    frontier (tile M w z σ) =
      ⋃ (j : Fin (r + k)) (s : Fin 2), closure (facetSet M w ⟨z, σ, j, s⟩) := by
  have hc := (isColGeneric_iff_inv_mulVec_ne_zero (fragmentMatrix M σ) hσ w).mp
    (hw.fragmentMatrix σ)
  let Φ := (AffineEquiv.toContinuousAffineEquiv
    (matrixTranslateAffineEquiv (fragmentMatrix M σ) hσ (M *ᵥ intVec z))).toHomeomorph
  have hΦ : (fun x ↦ fragmentMatrix M σ *ᵥ x + M *ᵥ intVec z) = ⇑Φ :=
    funext (fun x ↦ (matrixTranslateAffineEquiv_apply _ hσ _ x).symm)
  have htile : tile M w z σ = Φ '' halfOpenCoordBox ((fragmentMatrix M σ)⁻¹ *ᵥ w) := by
    rw [tile_def, halfOpenParallelepiped_eq_of_isUnit_det (hw.fragmentMatrix σ) hσ,
      Set.image_image, hΦ]
  have hbox_pi : halfOpenCoordBox ((fragmentMatrix M σ)⁻¹ *ᵥ w) = Set.pi Set.univ fun i ↦
      {t : ℝ | (((fragmentMatrix M σ)⁻¹ *ᵥ w) i < 0 → 0 < t ∧ t ≤ 1) ∧
        (0 < ((fragmentMatrix M σ)⁻¹ *ᵥ w) i → 0 ≤ t ∧ t < 1)} := by
    ext x; simp [mem_halfOpenCoordBox_iff]
  have hcl_box : closure (halfOpenCoordBox ((fragmentMatrix M σ)⁻¹ *ᵥ w)) =
      Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
    rw [hbox_pi, closure_pi_set]; ext x; simp only [Set.mem_univ_pi]
    exact forall_congr' fun i ↦ by rw [(coord_interval_interior_closure (hc i)).2]
  have hint_box : interior (halfOpenCoordBox ((fragmentMatrix M σ)⁻¹ *ᵥ w)) =
      Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1 := by
    rw [hbox_pi, interior_pi_set Set.finite_univ]; ext x; simp only [Set.mem_univ_pi]
    exact forall_congr' fun i ↦ by rw [(coord_interval_interior_closure (hc i)).1]
  rw [htile, ← Φ.image_frontier, frontier, hcl_box, hint_box]
  have hcl_f : ∀ j s, closure (facetSet M w ⟨z, σ, j, s⟩) =
      Φ '' {x | x j = (s.val : ℝ) ∧ ∀ i ≠ j, 0 ≤ x i ∧ x i ≤ 1} := fun j s ↦ by
    rw [closure_facetSet (f := ⟨z, σ, j, s⟩) hw hσ, hΦ]
  simp_rw [hcl_f, ← Set.image_iUnion]; congr 1
  ext x; simp only [Set.mem_sdiff, Set.mem_univ_pi, Set.mem_Icc, Set.mem_Ioo, Set.mem_iUnion,
    Set.mem_ofPred_eq]; constructor
  · rintro ⟨hIcc, hnotIoo⟩; push Not at hnotIoo; obtain ⟨j, hj_bdy⟩ := hnotIoo
    rcases eq_or_lt_of_le (hIcc j).1 with hj0 | hj_pos
    · exact ⟨j, 0, by simpa using hj0.symm, fun i _ ↦ hIcc i⟩
    · exact ⟨j, 1, by simpa using le_antisymm (hIcc j).2 (hj_bdy hj_pos), fun i _ ↦ hIcc i⟩
  · rintro ⟨j, s, hxj, hxi⟩; refine ⟨fun i ↦ ?_, fun hall ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij; rw [hxj]; exact finTwo_val_bounds s
      · exact hxi i hij
    · have hj_oo := hall j; rw [hxj] at hj_oo; fin_cases s <;> norm_num at hj_oo

private theorem intrinsicInterior_halfOpenZonotope_submatrix
    {d m : ℕ} (N : Matrix (Fin d) (Fin m) ℝ) (hlin : LinearIndependent ℝ N.col)
    (S : Set (Fin d → ℝ))
    (hopen_sub : {u | ∃ x : Fin m → ℝ, (∀ a, 0 < x a ∧ x a < 1) ∧ N *ᵥ x = u} ⊆ S)
    (hclosed_sub : S ⊆ {u | ∃ x : Fin m → ℝ, (∀ a, 0 ≤ x a ∧ x a ≤ 1) ∧ N *ᵥ x = u}) :
    intrinsicInterior ℝ S =
      {u | ∃ x : Fin m → ℝ, (∀ a, 0 < x a ∧ x a < 1) ∧ N *ᵥ x = u} := by
  have hinj : Function.Injective N.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; change N *ᵥ x = 0 at hx
    rw [mulVec_eq_sum_col] at hx; exact funext (Fintype.linearIndependent_iff.mp hlin x hx)
  let W := LinearMap.range N.mulVecLin
  let eH : (Fin m → ℝ) ≃ₜ W :=
    ((LinearEquiv.ofInjective N.mulVecLin hinj).toContinuousLinearEquiv).toHomeomorph
  let U0 : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1
  let K0 : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hU0_open : IsOpen U0 := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hK0_int : interior K0 = U0 := by
    rw [interior_pi_set Set.finite_univ]; ext x; simp [U0, interior_Icc]
  have hspan : affineSpan ℝ S = W.toAffineSubspace := by
    apply le_antisymm
    · rw [affineSpan_le]; rintro u hu; obtain ⟨x, _, rfl⟩ := hclosed_sub hu; exact ⟨x, rfl⟩
    · have hU_sub : (N *ᵥ ·) '' U0 ⊆ (affineSpan ℝ S : Set (Fin d → ℝ)) := by
        rintro _ ⟨x, hx, rfl⟩; exact subset_affineSpan ℝ S (hopen_sub ⟨x, fun a ↦ hx a ⟨⟩, rfl⟩)
      have h0_mem : (0 : Fin d → ℝ) ∈ affineSpan ℝ S := by
        let e1 : Fin m → ℝ := fun _ ↦ 1
        have hp₁ : N *ᵥ ((1 / 3 : ℝ) • e1) ∈ affineSpan ℝ S :=
          hU_sub ⟨(1 / 3 : ℝ) • e1, fun _ _ ↦ by norm_num [e1], rfl⟩
        have hp₂ : N *ᵥ ((2 / 3 : ℝ) • e1) ∈ affineSpan ℝ S :=
          hU_sub ⟨(2 / 3 : ℝ) • e1, fun _ _ ↦ by norm_num [e1], rfl⟩
        have hmem := AffineSubspace.vadd_mem_of_mem_direction
          ((affineSpan ℝ S).direction.smul_mem (2 : ℝ)
            (AffineSubspace.vsub_mem_direction hp₁ hp₂)) hp₂
        have heq0 : ((2 : ℝ) • (N *ᵥ ((1 / 3 : ℝ) • e1) -ᵥ N *ᵥ ((2 / 3 : ℝ) • e1))) +ᵥ
            (N *ᵥ ((2 / 3 : ℝ) • e1)) = 0 := by
          simp only [Matrix.mulVec_smul, vsub_eq_sub, vadd_eq_add]
          ext row; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
            smul_eq_mul]; ring
        rwa [heq0] at hmem
      rintro u ⟨x, rfl⟩; change N *ᵥ x ∈ affineSpan ℝ S
      let c : Fin m → ℝ := fun _ ↦ 1 / 2
      have hc_mem : N *ᵥ c ∈ affineSpan ℝ S := hU_sub ⟨c, fun _ _ ↦ by norm_num [c], rfl⟩
      let M_b : ℝ := 1 + ∑ a : Fin m, |x a|
      have hM_pos : 0 < M_b := by
        have : 0 ≤ ∑ a : Fin m, |x a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      let t : ℝ := 1 / (4 * M_b)
      have ht_pos : 0 < t := by positivity
      have hct_mem : c + t • x ∈ U0 := fun a _ ↦ by
        have hxa : |x a| ≤ M_b - 1 := by
          have := Finset.single_le_sum (f := fun b : Fin m ↦ |x b|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
          linarith [M_b]
        have htx : |t * x a| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_pos ht_pos]
          calc t * |x a| ≤ t * M_b := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht_pos)
            _ = 1 / 4 := by dsimp [t]; field_simp
        have hb := abs_le.mp htx
        simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Ioo]
        constructor <;> linarith
      have hpt_mem : N *ᵥ (c + t • x) ∈ affineSpan ℝ S := hU_sub ⟨c + t • x, hct_mem, rfl⟩
      have hdir : t • (N *ᵥ x) ∈ (affineSpan ℝ S).direction := by
        simpa [Matrix.mulVec_add, Matrix.mulVec_smul, vsub_eq_sub] using
          AffineSubspace.vsub_mem_direction hpt_mem hc_mem
      have hdir_x : N *ᵥ x ∈ (affineSpan ℝ S).direction := by
        have hs := (affineSpan ℝ S).direction.smul_mem t⁻¹ hdir
        rwa [inv_smul_smul₀ (ne_of_gt ht_pos)] at hs
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hdir_x h0_mem
  have hspan_mem : ∀ v : Fin d → ℝ, v ∈ affineSpan ℝ S ↔ v ∈ W := fun v ↦ by
    change v ∈ (affineSpan ℝ S : Set (Fin d → ℝ)) ↔ v ∈ (W.toAffineSubspace : Set (Fin d → ℝ))
    rw [hspan]
  let isoSpan : affineSpan ℝ S ≃ₜ W :=
    { toFun := fun p ↦ ⟨p.val, (hspan_mem p.val).mp p.prop⟩
      invFun := fun q ↦ ⟨q.val, (hspan_mem q.val).mpr q.prop⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let φ : (Fin m → ℝ) ≃ₜ affineSpan ℝ S := eH.trans isoSpan.symm
  have hφ_val : ∀ x : Fin m → ℝ, ((φ x : affineSpan ℝ S) : Fin d → ℝ) = N *ᵥ x := fun _ ↦ rfl
  have hint_pre : interior (φ ⁻¹' ((↑) ⁻¹' S)) = U0 := by
    apply Subset.antisymm
    · rw [← hK0_int]; refine interior_mono fun x hx ↦ ?_
      change ((φ x : affineSpan ℝ S) : Fin d → ℝ) ∈ S at hx; rw [hφ_val] at hx
      obtain ⟨y, hy, hyx⟩ := hclosed_sub hx
      have heq := hinj hyx; subst heq; exact fun a _ ↦ hy a
    · refine hU0_open.subset_interior_iff.mpr fun x hx ↦ ?_
      change ((φ x : affineSpan ℝ S) : Fin d → ℝ) ∈ S; rw [hφ_val]
      exact hopen_sub ⟨x, fun a ↦ hx a ⟨⟩, rfl⟩
  ext u; simp only [mem_intrinsicInterior, Set.mem_ofPred_eq]; constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : φ.symm y ∈ U0 := by
      rw [← hint_pre, ← φ.preimage_interior, Set.mem_preimage, φ.apply_symm_apply]; exact hy
    refine ⟨φ.symm y, fun a ↦ hy' a ⟨⟩, ?_⟩
    have hv := hφ_val (φ.symm y); rw [φ.apply_symm_apply] at hv; exact hv.symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨φ x, ?_, hφ_val x⟩
    have hxU : x ∈ interior (φ ⁻¹' ((↑) ⁻¹' S)) := by rw [hint_pre]; exact fun a _ ↦ hx a
    rw [← φ.preimage_interior, Set.mem_preimage] at hxU; exact hxU

private theorem linearIndependent_col_of_sub_isUnit {n d m₁ m₂ : ℕ}
    (f : Fin n → Fin d → ℝ) (s₁ : Set.powersetCard (Fin n) m₁) (s₂ : Set.powersetCard (Fin n) m₂)
    (hsub : s₁.val ⊆ s₂.val)
    (hinj : Function.Injective
      (Matrix.of fun row (col : Fin m₂) ↦ f (s₂.val.orderEmbOfFin s₂.prop col) row).mulVec) :
    LinearIndependent ℝ
      (Matrix.of fun row (col : Fin m₁) ↦ f (s₁.val.orderEmbOfFin s₁.prop col) row).col := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  let x : Fin n → ℝ := fun i ↦
    if hi : i ∈ s₁.val then g ((s₁.val.orderIsoOfFin s₁.prop).symm ⟨i, hi⟩) else 0
  have hx_emb : ∀ a : Fin m₁, x (s₁.val.orderEmbOfFin s₁.prop a) = g a := fun a ↦ by
    have hmem := Finset.orderEmbOfFin_mem s₁.val s₁.prop a
    have hiso : (s₁.val.orderIsoOfFin s₁.prop).symm ⟨s₁.val.orderEmbOfFin s₁.prop a, hmem⟩ = a :=
      (s₁.val.orderIsoOfFin s₁.prop).symm_apply_apply a
    dsimp only [x]; rw [dite_eq_left hmem, hiso]
  have h1 : ∑ i ∈ s₁.val, x i • f i = 0 := by
    rw [← sum_orderEmb_eq s₁ x f, ← hg]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hx_emb a]; rfl
  have h2 : (Matrix.of fun row (col : Fin m₂) ↦ f (s₂.val.orderEmbOfFin s₂.prop col) row) *ᵥ
      (fun b ↦ x (s₂.val.orderEmbOfFin s₂.prop b)) = 0 := by
    rw [mulVec_eq_sum_col]
    have heq : ∑ b : Fin m₂, x (s₂.val.orderEmbOfFin s₂.prop b) •
        (Matrix.of fun row (col : Fin m₂) ↦ f (s₂.val.orderEmbOfFin s₂.prop col) row).col b =
        ∑ i ∈ s₂.val, x i • f i := sum_orderEmb_eq s₂ x f
    rw [heq, ← Finset.sum_subset hsub]
    · exact h1
    · intro i _ hi; dsimp only [x]; rw [dite_eq_right hi, zero_smul]
  have hx0 := hinj (h2.trans (Matrix.mulVec_zero _).symm)
  intro a
  obtain ⟨b, hb⟩ := (Finset.range_orderEmbOfFin s₂.val s₂.prop).symm.subset
    (hsub (Finset.orderEmbOfFin_mem s₁.val s₁.prop a))
  rw [← hx_emb a, ← hb]; exact congrFun hx0 b

/-- Common relative interior of `projFirst '' facetSet M w f` for every invertible facet
`f ∈ facetGroupTau hr z τ`. -/
theorem intrinsicInterior_projFirst_facetSet_of_mem_facetGroupTau {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) {f : FacetIndex r k}
    (hf : f ∈ facetGroupTau hr z τ) (hσ : IsUnit (fragmentMatrix M f.σ).det) :
    intrinsicInterior ℝ (projFirst '' facetSet M w f) =
      (· + projFirst (M *ᵥ intVec z)) ''
        {u : Fin r → ℝ | ∃ x : Fin (r - 1) → ℝ,
          (∀ a, 0 < x a ∧ x a < 1) ∧ topSubmatrix M τ *ᵥ x = u} := by
  obtain ⟨j, hj, s, rfl⟩ := (mem_facetGroupTau_iff hr z τ f).mp hf
  change IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det at hσ
  have hmem : j ∈ (insertTau hr τ j hj).val := Finset.mem_insert_self j τ.val
  have hproj_eq : projFirst '' facetSet M w (tildeFacet z (insertTau hr τ j hj) j s) =
      projFirst '' facetSet M w (tildeFacet z (insertTau hr τ j hj) j 0) := by
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s₀, rfl⟩
    · rfl
    · rw [Fin.eq_zero s₀]; change projFirst '' facetSet M w (tildeFacet z _ j 1) = _
      rw [projFirst_tildeFacet_one, ite_eq_left hmem]
  rw [hproj_eq, projFirst_tildeFacet_zero w z j hσ]
  let T := AffineEquiv.constVAdd ℝ (Fin r → ℝ) (projFirst (M *ᵥ intVec z))
  have hT : (· + projFirst (M *ᵥ intVec z)) = ⇑T := funext fun _ ↦ add_comm _ _
  rw [hT, AffineEquiv.intrinsicInterior_image]; congr 1
  set σ := insertTau hr τ j hj
  have htop := isUnit_det_topSubmatrix_of_fragmentMatrix hσ
  have hc_top := (isColGeneric_iff_inv_mulVec_ne_zero (topSubmatrix M σ) htop (wFirst w)).mp
    (hw.topSubmatrix σ)
  have hlin : LinearIndependent ℝ (topSubmatrix M τ).col :=
    linearIndependent_col_of_sub_isUnit (colFirst M) τ σ (Finset.subset_insert j τ.val)
      fun u₁ u₂ hu ↦ by
        change topSubmatrix M σ *ᵥ u₁ = topSubmatrix M σ *ᵥ u₂ at hu
        rw [← nonsing_inv_mulVec (topSubmatrix M σ) u₁ htop, hu,
          nonsing_inv_mulVec (topSubmatrix M σ) u₂ htop]
  have herase : σ.val.erase j = τ.val := Finset.erase_insert ((mem_complTau hr τ j).mp hj)
  refine intrinsicInterior_halfOpenZonotope_submatrix (topSubmatrix M τ) hlin _ ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    let x : Fin (r + k) → ℝ := fun i ↦
      if hi : i ∈ τ.val then y ((τ.val.orderIsoOfFin τ.prop).symm ⟨i, hi⟩) else 0
    refine ⟨x, fun a ha ↦ ?_, ?_⟩
    · have his : σ.val.orderEmbOfFin σ.prop a ∈ τ.val :=
        (Finset.mem_insert.mp (Finset.orderEmbOfFin_mem σ.val σ.prop a)).resolve_left ha
      have hb := hy ((τ.val.orderIsoOfFin τ.prop).symm ⟨_, his⟩)
      dsimp only [x]; rw [dite_eq_left his]
      exact ⟨fun _ ↦ ⟨hb.1, le_of_lt hb.2⟩, fun _ ↦ ⟨le_of_lt hb.1, hb.2⟩⟩
    · rw [herase, mulVec_eq_sum_col, ← sum_orderEmb_eq τ x (colFirst M)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hmem_t := Finset.orderEmbOfFin_mem τ.val τ.prop a
      have hiso :
          (τ.val.orderIsoOfFin τ.prop).symm ⟨τ.val.orderEmbOfFin τ.prop a, hmem_t⟩ = a :=
        (τ.val.orderIsoOfFin τ.prop).symm_apply_apply a
      dsimp only [x, col_topSubmatrix]; rw [dite_eq_left hmem_t, hiso]
  · rintro _ ⟨x, hx, rfl⟩
    rw [herase]; refine ⟨fun a ↦ x (τ.val.orderEmbOfFin τ.prop a), fun a ↦ ?_, ?_⟩
    · have hmem_t := Finset.orderEmbOfFin_mem τ.val τ.prop a
      have hne_j : τ.val.orderEmbOfFin τ.prop a ≠ j := fun heq ↦
        (mem_complTau hr τ j).mp hj (heq ▸ hmem_t)
      obtain ⟨b, hb⟩ :=
        (Finset.range_orderEmbOfFin σ.val σ.prop).symm.subset (Finset.mem_insert_of_mem hmem_t)
      dsimp only; rw [← hb]
      rcases lt_or_gt_of_ne (hc_top b) with hneg | hpos
      · have h := (hx b (hb ▸ hne_j)).1 hneg; exact ⟨le_of_lt h.1, h.2⟩
      · have h := (hx b (hb ▸ hne_j)).2 hpos; exact ⟨h.1, le_of_lt h.2⟩
    · rw [mulVec_eq_sum_col]; exact sum_orderEmb_eq τ x (colFirst M)

/-- Common relative interior of `projLast '' facetSet M w f` for every invertible facet
`f ∈ facetGroupGamma z γ` (`0 < k`). -/
theorem intrinsicInterior_projLast_facetSet_of_mem_facetGroupGamma {r k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) {f : FacetIndex r k}
    (hf : f ∈ facetGroupGamma z γ) (hσ : IsUnit (fragmentMatrix M f.σ).det) :
    intrinsicInterior ℝ (projLast '' facetSet M w f) =
      (· + projLast (M *ᵥ intVec z)) ''
        {v : Fin k → ℝ | ∃ x : Fin (k - 1) → ℝ,
          (∀ b, 0 < x b ∧ x b < 1) ∧ botSubmatrix M (complGamma hk γ) *ᵥ x = v} := by
  obtain ⟨j, hj, s, rfl⟩ := (mem_facetGroupGamma_iff z γ f).mp hf
  change IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det at hσ
  have hnot : j ∉ (eraseGamma γ j hj).val := Finset.notMem_erase j γ.val
  have hproj_eq : projLast '' facetSet M w (tildeFacet z (eraseGamma γ j hj) j s) =
      projLast '' facetSet M w (tildeFacet z (eraseGamma γ j hj) j 0) := by
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s₀, rfl⟩
    · rfl
    · rw [Fin.eq_zero s₀]; change projLast '' facetSet M w (tildeFacet z _ j 1) = _
      rw [projLast_tildeFacet_one, ite_eq_right hnot]
  rw [hproj_eq, projLast_tildeFacet_zero w z j hσ]
  let T := AffineEquiv.constVAdd ℝ (Fin k → ℝ) (projLast (M *ᵥ intVec z))
  have hT : (· + projLast (M *ᵥ intVec z)) = ⇑T := funext fun _ ↦ add_comm _ _
  rw [hT, AffineEquiv.intrinsicInterior_image]; congr 1
  have hcs_val : (complFragment (eraseGamma γ j hj)).val = insert j (complGamma hk γ).val := by
    rw [← insertComplGamma_eq_complFragment_eraseGamma hk γ j hj, val_insertComplGamma]
  set cs := complFragment (eraseGamma γ j hj)
  set cg := complGamma hk γ
  have hbot : IsUnit (botSubmatrix M cs).det := isUnit_det_botSubmatrix_of_fragmentMatrix hσ
  have hc_bot := (isColGeneric_iff_inv_mulVec_ne_zero (botSubmatrix M cs) hbot (wLast w)).mp
    (hw.botSubmatrix cs)
  have hsub_cg : cg.val ⊆ cs.val := by rw [hcs_val]; exact Finset.subset_insert j _
  have hj_not_cg : j ∉ cg.val := Finset.notMem_compl.mpr hj
  have herase : cs.val.erase j = cg.val := by rw [hcs_val]; exact Finset.erase_insert hj_not_cg
  have hlin : LinearIndependent ℝ (botSubmatrix M cg).col :=
    linearIndependent_col_of_sub_isUnit (colLastNeg M) cg cs hsub_cg
      fun v₁ v₂ hv ↦ by
        change botSubmatrix M cs *ᵥ v₁ = botSubmatrix M cs *ᵥ v₂ at hv
        rw [← nonsing_inv_mulVec (botSubmatrix M cs) v₁ hbot, hv,
          nonsing_inv_mulVec (botSubmatrix M cs) v₂ hbot]
  refine intrinsicInterior_halfOpenZonotope_submatrix (botSubmatrix M cg) hlin _ ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    let x : Fin (r + k) → ℝ := fun i ↦
      if hi : i ∈ cg.val then y ((cg.val.orderIsoOfFin cg.prop).symm ⟨i, hi⟩) else 0
    refine ⟨x, fun b hb ↦ ?_, ?_⟩
    · have hmem_s : cs.val.orderEmbOfFin cs.prop b ∈ insert j cg.val :=
        hcs_val ▸ Finset.orderEmbOfFin_mem cs.val cs.prop b
      have hics : cs.val.orderEmbOfFin cs.prop b ∈ cg.val :=
        (Finset.mem_insert.mp hmem_s).resolve_left hb
      have hbounds := hy ((cg.val.orderIsoOfFin cg.prop).symm ⟨_, hics⟩)
      dsimp only [x]; rw [dite_eq_left hics]
      exact ⟨fun _ ↦ ⟨hbounds.1, le_of_lt hbounds.2⟩, fun _ ↦ ⟨le_of_lt hbounds.1, hbounds.2⟩⟩
    · rw [herase, mulVec_eq_sum_col, ← sum_orderEmb_eq cg x (colLastNeg M)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hmem_g := Finset.orderEmbOfFin_mem cg.val cg.prop b
      have hiso :
          (cg.val.orderIsoOfFin cg.prop).symm ⟨cg.val.orderEmbOfFin cg.prop b, hmem_g⟩ = b :=
        (cg.val.orderIsoOfFin cg.prop).symm_apply_apply b
      dsimp only [x, col_botSubmatrix]; rw [dite_eq_left hmem_g, hiso]
  · rintro _ ⟨x, hx, rfl⟩
    rw [herase]; refine ⟨fun b ↦ x (cg.val.orderEmbOfFin cg.prop b), fun b ↦ ?_, ?_⟩
    · have hmem_g := Finset.orderEmbOfFin_mem cg.val cg.prop b
      have hne_j : cg.val.orderEmbOfFin cg.prop b ≠ j := fun heq ↦ hj_not_cg (heq ▸ hmem_g)
      obtain ⟨c_idx, hc_idx⟩ :=
        (Finset.range_orderEmbOfFin cs.val cs.prop).symm.subset (hsub_cg hmem_g)
      dsimp only; rw [← hc_idx]
      rcases lt_or_gt_of_ne (hc_bot c_idx) with hneg | hpos
      · have h := (hx c_idx (hc_idx ▸ hne_j)).1 hneg; exact ⟨le_of_lt h.1, h.2⟩
      · have h := (hx c_idx (hc_idx ▸ hne_j)).2 hpos; exact ⟨h.1, le_of_lt h.2⟩
    · rw [mulVec_eq_sum_col]; exact sum_orderEmb_eq cg x (colLastNeg M)

/-- If `p` lies in the relative interior of an invertible facet `f ∈ facetGroupTau hr z τ`, then
`projFirst p` lies in the open `(r - 1)`-parallelepiped over `τ` translated by
`projFirst (M *ᵥ intVec z)`. -/
theorem projFirst_mem_openParallelepiped_of_mem_intrinsicInterior_facetGroupTau
    {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) {z : Fin (r + k) → ℤ}
    {τ : Set.powersetCard (Fin (r + k)) (r - 1)} {f : FacetIndex r k}
    (hf : f ∈ facetGroupTau hr z τ) (hσ : IsUnit (fragmentMatrix M f.σ).det)
    {p : Fin (r + k) → ℝ} (hp : p ∈ intrinsicInterior ℝ (facetSet M w f)) :
    projFirst p ∈
      (· + projFirst (M *ᵥ intVec z)) ''
        {u : Fin r → ℝ | ∃ x : Fin (r - 1) → ℝ,
          (∀ a, 0 < x a ∧ x a < 1) ∧ topSubmatrix M τ *ᵥ x = u} := by
  obtain ⟨j, hj, s, rfl⟩ := (mem_facetGroupTau_iff hr z τ f).mp hf
  have hmem : j ∈ (insertTau hr τ j hj).val := Finset.mem_insert_self j τ.val
  have hnij : j ∉ τ.val := (mem_complTau hr τ j).mp hj
  rw [intrinsicInterior_facetSet hw hσ] at hp
  obtain ⟨x, ⟨hxj, hxi⟩, rfl⟩ := hp
  change x j = (s.val : ℝ) at hxj; change ∀ i ≠ j, 0 < x i ∧ x i < 1 at hxi
  refine ⟨∑ i ∈ τ.val, x i • colFirst M i, ⟨fun a ↦ x (τ.val.orderEmbOfFin τ.prop a),
    fun a ↦ hxi _ fun heq ↦ hnij (heq ▸ Finset.orderEmbOfFin_mem τ.val τ.prop a), ?_⟩, ?_⟩
  · rw [mulVec_eq_sum_col]; exact sum_orderEmb_eq τ x (colFirst M)
  · dsimp only [tildeFacet_σ]
    rw [map_add, projFirst_fragmentMatrix_mulVec, mulVec_eq_sum_col (topSubmatrix M _)]
    have hsum_s :
        (∑ a : Fin r, x ((insertTau hr τ j hj).val.orderEmbOfFin (insertTau hr τ j hj).prop a) •
          (topSubmatrix M (insertTau hr τ j hj)).col a) =
          ∑ i ∈ (insertTau hr τ j hj).val, x i • colFirst M i :=
      sum_orderEmb_eq (insertTau hr τ j hj) x (colFirst M)
    rw [hsum_s, val_insertTau, Finset.sum_insert hnij, tildeFacet_of_mem z hmem s]
    dsimp only; rw [hxj, intVec_sub, Matrix.mulVec_sub, map_sub]
    have hs_eq : M *ᵥ intVec ((s.val : ℤ) • Pi.single j 1) = (s.val : ℝ) • M.col j := by
      have h1 : intVec ((s.val : ℤ) • Pi.single j 1) = (s.val : ℝ) • Pi.single j 1 := by
        ext i; by_cases h : i = j <;> simp [h]
      rw [h1, Matrix.mulVec_smul, Matrix.mulVec_single_one]
    rw [hs_eq, map_smul, projFirst_col]; abel

/-- If `p` lies in the relative interior of an invertible facet `f ∈ facetGroupGamma z γ` (`0 < k`),
then `projLast p` lies in the open `(k - 1)`-parallelepiped over `complGamma hk γ` translated by
`projLast (M *ᵥ intVec z)`. -/
theorem projLast_mem_openParallelepiped_of_mem_intrinsicInterior_facetGroupGamma
    {r k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) {z : Fin (r + k) → ℤ}
    {γ : Set.powersetCard (Fin (r + k)) (r + 1)} {f : FacetIndex r k}
    (hf : f ∈ facetGroupGamma z γ) (hσ : IsUnit (fragmentMatrix M f.σ).det)
    {p : Fin (r + k) → ℝ} (hp : p ∈ intrinsicInterior ℝ (facetSet M w f)) :
    projLast p ∈
      (· + projLast (M *ᵥ intVec z)) ''
        {v : Fin k → ℝ | ∃ x : Fin (k - 1) → ℝ,
          (∀ b, 0 < x b ∧ x b < 1) ∧ botSubmatrix M (complGamma hk γ) *ᵥ x = v} := by
  obtain ⟨j, hj, s, rfl⟩ := (mem_facetGroupGamma_iff z γ f).mp hf
  set cg := complGamma hk γ
  have hnot : j ∉ (eraseGamma γ j hj).val := Finset.notMem_erase j γ.val
  have hj_not_cg : j ∉ cg.val := Finset.notMem_compl.mpr hj
  rw [intrinsicInterior_facetSet hw hσ] at hp
  obtain ⟨x, ⟨hxj, hxi⟩, rfl⟩ := hp
  change x j = (s.val : ℝ) at hxj; change ∀ i ≠ j, 0 < x i ∧ x i < 1 at hxi
  refine ⟨∑ i ∈ cg.val, x i • colLastNeg M i, ⟨fun b ↦ x (cg.val.orderEmbOfFin cg.prop b),
    fun b ↦ hxi _ fun heq ↦ hj_not_cg (heq ▸ Finset.orderEmbOfFin_mem cg.val cg.prop b), ?_⟩, ?_⟩
  · rw [mulVec_eq_sum_col]; exact sum_orderEmb_eq cg x (colLastNeg M)
  · dsimp only [tildeFacet_σ]
    rw [map_add, projLast_fragmentMatrix_mulVec, mulVec_eq_sum_col (botSubmatrix M _)]
    have hcs_val : (complFragment (eraseGamma γ j hj)).val = insert j cg.val := by
      rw [← insertComplGamma_eq_complFragment_eraseGamma hk γ j hj, val_insertComplGamma]
    have hsum_s :
        (∑ b : Fin k, x ((complFragment (eraseGamma γ j hj)).val.orderEmbOfFin
          (complFragment (eraseGamma γ j hj)).prop b) •
          (botSubmatrix M (complFragment (eraseGamma γ j hj))).col b) =
          ∑ i ∈ insert j cg.val, x i • colLastNeg M i := by
      rw [← hcs_val]; exact sum_orderEmb_eq (complFragment (eraseGamma γ j hj)) x (colLastNeg M)
    rw [hsum_s, Finset.sum_insert hj_not_cg, tildeFacet_of_notMem z hnot s]
    dsimp only; rw [hxj, intVec_add, Matrix.mulVec_add, map_add]
    have hs_eq : M *ᵥ intVec ((s.val : ℤ) • Pi.single j 1) = (s.val : ℝ) • M.col j := by
      have h1 : intVec ((s.val : ℤ) • Pi.single j 1) = (s.val : ℝ) • Pi.single j 1 := by
        ext i; by_cases h : i = j <;> simp [h]
      rw [h1, Matrix.mulVec_smul, Matrix.mulVec_single_one]
    rw [hs_eq, map_smul, projLast_col, smul_neg]; abel

end Papers.arxiv_2307_07900

