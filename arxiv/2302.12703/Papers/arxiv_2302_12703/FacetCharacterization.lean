module

public import Papers.arxiv_2302_12703.PolymatroidPolytope

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Herzog, Takayuki Hibi, "Reflexive
   polytopes and discrete polymatroids", arXiv:2302.12703 (v1), https://arxiv.org/abs/2302.12703v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_12703/README.md.
-/

/-!
# Closed and Inseparable Subsets and Facets of the Independence Polytope

Establishes the irredundant H-representation of the independence polytope of a discrete polymatroid
in terms of `ρ`-closed and `ρ`-inseparable subsets, and proves that each coordinate hyperplane
`x_i = 0` and each closed-inseparable rank hyperplane `∑_{i ∈ A} x_i = ρ(A)` defines a facet.

## Main declarations

- `Papers.arxiv_2302_12703.IsRhoClosed`, `Papers.arxiv_2302_12703.IsRhoInseparable`,
  `Papers.arxiv_2302_12703.closedInseparable`: `ρ`-closed and `ρ`-inseparable nonempty subsets
  of `Fin d`.
- `Papers.arxiv_2302_12703.IsDiscretePolymatroid.mem_independencePolytope_iff_closedInseparable`:
  irredundant inequality description over `closedInseparable P`.
- `Papers.arxiv_2302_12703.indVec`, `Papers.arxiv_2302_12703.coordFacet`,
  `Papers.arxiv_2302_12703.rankFacet`, `Papers.arxiv_2302_12703.isFacet_coordFacet`,
  `Papers.arxiv_2302_12703.isFacet_rankFacet`: coordinate and rank facets of
  `independencePolytope P`.

## Source correspondence

- `main.tex` (`arXiv:2302.12703v1`, Section 1, lines 295–298 and
  310–318): `ρ`-closed and `ρ`-inseparable subsets and facet inequalities, following J. Herzog and
  T. Hibi, *Discrete polymatroids*, J. Algebraic Combin. 16 (2002), 239–268 (pp. 257–258,
  Proposition 7.2).

## Formalization Notes

None.
-/

public section

open Set Finset Function
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2302_12703

private lemma finset_sum_smul_apply' {α : Type*} {d : ℕ} (s : Finset α) (w : α → ℝ)
    (z : α → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ a ∈ s, w a • z a) i = ∑ a ∈ s, w a * z a i := by
  classical
  induction s using Finset.induction_on <;> simp_all

/-! ### 1. `ρ`-closed and `ρ`-inseparable sets -/

section ClosedInseparable

/-- A nonempty subset `A ⊆ Fin d` is `ρ`-closed for `P` if adding any element `i ∉ A` strictly
increases `groundRank P`. -/
def IsRhoClosed {d : ℕ} (P : Finset (Fin d → ℕ)) (A : Finset (Fin d)) : Prop :=
  A.Nonempty ∧ ∀ i ∉ A, groundRank P A < groundRank P (insert i A)

/-- Definitional unfolding of `IsRhoClosed`. -/
theorem isRhoClosed_def {d : ℕ} (P : Finset (Fin d → ℕ)) (A : Finset (Fin d)) :
    IsRhoClosed P A = (A.Nonempty ∧ ∀ i ∉ A, groundRank P A < groundRank P (insert i A)) := by rfl

/-- Logical equivalence unfolding `IsRhoClosed`. -/
@[grind =] theorem isRhoClosed_iff {d : ℕ} {P : Finset (Fin d → ℕ)} {A : Finset (Fin d)} :
    IsRhoClosed P A ↔ A.Nonempty ∧ ∀ i ∉ A, groundRank P A < groundRank P (insert i A) := by rfl

/-- Characterization of `IsRhoClosed P A` by strict monotonicity over all strict supersets `A ⊂ B`.
-/
theorem isRhoClosed_iff_ssubset {d : ℕ} (P : Finset (Fin d → ℕ)) (A : Finset (Fin d)) :
    IsRhoClosed P A ↔
      A.Nonempty ∧ ∀ B : Finset (Fin d), A ⊂ B → groundRank P A < groundRank P B := by
  rw [isRhoClosed_def]
  refine and_congr_right fun _ ↦ ⟨fun h B hAB ↦ ?_, fun h i hiA ↦ ?_⟩
  · obtain ⟨i, hiB, hiA⟩ := Finset.exists_of_ssubset hAB
    have hsub : insert i A ⊆ B := Finset.insert_subset_iff.mpr ⟨hiB, hAB.subset⟩
    exact (h i hiA).trans_le (groundRank_mono P hsub)
  · exact h (insert i A) (Finset.ssubset_insert hiA)

/-- A nonempty subset `A ⊆ Fin d` is `ρ`-inseparable for `P` if for every decomposition
`A = A₁ ∪ A₂` into nonempty disjoint subsets,
`groundRank P A < groundRank P A₁ + groundRank P A₂`. -/
def IsRhoInseparable {d : ℕ} (P : Finset (Fin d → ℕ)) (A : Finset (Fin d)) : Prop :=
  A.Nonempty ∧ ∀ A₁ A₂ : Finset (Fin d), A₁.Nonempty → A₂.Nonempty →
    Disjoint A₁ A₂ → A₁ ∪ A₂ = A → groundRank P A < groundRank P A₁ + groundRank P A₂

/-- Definitional unfolding of `IsRhoInseparable`. -/
theorem isRhoInseparable_def {d : ℕ} (P : Finset (Fin d → ℕ)) (A : Finset (Fin d)) :
    IsRhoInseparable P A = (A.Nonempty ∧ ∀ A₁ A₂ : Finset (Fin d), A₁.Nonempty → A₂.Nonempty →
      Disjoint A₁ A₂ → A₁ ∪ A₂ = A → groundRank P A < groundRank P A₁ + groundRank P A₂) := by rfl

/-- Logical equivalence unfolding `IsRhoInseparable`. -/
@[grind =] theorem isRhoInseparable_iff {d : ℕ} {P : Finset (Fin d → ℕ)} {A : Finset (Fin d)} :
    IsRhoInseparable P A ↔ A.Nonempty ∧ ∀ A₁ A₂ : Finset (Fin d), A₁.Nonempty → A₂.Nonempty →
      Disjoint A₁ A₂ → A₁ ∪ A₂ = A → groundRank P A < groundRank P A₁ + groundRank P A₂ := by rfl

/-- The finite collection of `ρ`-closed and `ρ`-inseparable subsets of `Fin d` for `P`. -/
noncomputable def closedInseparable {d : ℕ} (P : Finset (Fin d → ℕ)) :
    Finset (Finset (Fin d)) := by
  classical
  exact Finset.univ.filter fun A ↦ IsRhoClosed P A ∧ IsRhoInseparable P A

/-- Membership characterization for `closedInseparable P`. -/
@[simp, grind =] theorem mem_closedInseparable_iff {d : ℕ} {P : Finset (Fin d → ℕ)}
    {A : Finset (Fin d)} :
    A ∈ closedInseparable P ↔ IsRhoClosed P A ∧ IsRhoInseparable P A := by
  classical
  simp [closedInseparable]

/-- Every member of `closedInseparable P` is nonempty. -/
theorem closedInseparable_nonempty {d : ℕ} {P : Finset (Fin d → ℕ)} {A : Finset (Fin d)}
    (hA : A ∈ closedInseparable P) : A.Nonempty :=
  (isRhoClosed_iff.mp (mem_closedInseparable_iff.mp hA).1).1

/-- Under `∀ i, unitVec d i ∈ P`, every nonempty subset `A` has `1 ≤ groundRank P A`. -/
theorem groundRank_pos_of_nonempty {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hunit : ∀ i : Fin d, unitVec d i ∈ P) {A : Finset (Fin d)} (hAne : A.Nonempty) :
    1 ≤ groundRank P A := by
  obtain ⟨i, hiA⟩ := hAne
  exact (one_le_groundRank_singleton hunit i).trans
    (groundRank_mono P (Finset.singleton_subset_iff.mpr hiA))

/-- Any full-dimensional independence polytope of a discrete polymatroid satisfies
`∀ i, unitVec d i ∈ P`. -/
theorem IsDiscretePolymatroid.unitVec_mem_of_isFullDimensional {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) (hfull : Convex.IsFullDimensional (independencePolytope P))
    (i : Fin d) : unitVec d i ∈ P := by
  by_contra hiP
  have hzero : ∀ u ∈ P, u i = 0 := fun u hu ↦ by
    by_contra hui
    have hle : ∀ j, unitVec d i j ≤ u j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [unitVec_apply, ↓reduceIte]; omega
      · simp [unitVec_apply, hji]
    exact hiP (hP.mem_of_le hu hle)
  have hcoord0 : ∀ x ∈ independencePolytope P, x i = 0 := fun x hx ↦ by
    have hnn := (hP.mem_independencePolytope_iff.mp hx).1 i
    have hrk := (hP.mem_independencePolytope_iff.mp hx).2 {i}
    have hgr0 : groundRank P {i} = 0 := by
      rw [groundRank_def]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun u hu ↦ by simp [hzero u hu])
    simp only [Finset.sum_singleton, hgr0, Nat.cast_zero] at hrk
    linarith
  have he_mem : EuclideanSpace.single i (1 : ℝ) ∈ affineSpan ℝ (independencePolytope P) := by
    rw [Convex.isFullDimensional_iff.mp hfull]
    trivial
  let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsub : affineSpan ℝ (independencePolytope P) ≤ φ.ker.toAffineSubspace := by
    refine affineSpan_le.mpr fun x hx ↦ ?_
    change x i = 0
    exact hcoord0 x hx
  have hcontr : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i = 0 :=
    hsub he_mem
  have h1 : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i = 1 := by
    rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]; simp
  linarith

/-- Induction step reducing linear inequalities on arbitrary subsets `X` to `closedInseparable P`.
-/
theorem IsDiscretePolymatroid.sum_le_groundRank_of_closedInseparable {d : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hunit : ∀ i : Fin d, unitVec d i ∈ P) {x : EuclideanSpace ℝ (Fin d)}
    (hx_nn : ∀ i : Fin d, 0 ≤ x i)
    (hbound : ∀ A ∈ closedInseparable P, ∑ i ∈ A, x i ≤ (groundRank P A : ℝ))
    (X : Finset (Fin d)) : ∑ i ∈ X, x i ≤ (groundRank P X : ℝ) := by
  suffices h : ∀ m : ℕ, ∀ Y : Finset (Fin d),
      groundRank P Y * (d + 1) + (d - Y.card) ≤ m →
      ∑ i ∈ Y, x i ≤ (groundRank P Y : ℝ) from h _ X le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Y hm
    rcases Y.eq_empty_or_nonempty with rfl | hYne
    · simp
    · by_cases hYcl : IsRhoClosed P Y
      · by_cases hYin : IsRhoInseparable P Y
        · exact hbound Y (mem_closedInseparable_iff.mpr ⟨hYcl, hYin⟩)
        · simp only [isRhoInseparable_def, hYne, true_and, not_forall, not_lt] at hYin
          obtain ⟨A₁, A₂, hA₁ne, hA₂ne, hdisj, hunion, hle⟩ := hYin
          have hsub := hP.groundRank_submod A₁ A₂
          rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, hunion, groundRank_empty P, zero_add]
            at hsub
          have heq_rk : groundRank P Y = groundRank P A₁ + groundRank P A₂ := le_antisymm hsub hle
          have h1 : 1 ≤ groundRank P A₁ := groundRank_pos_of_nonempty hunit hA₁ne
          have h2 : 1 ≤ groundRank P A₂ := groundRank_pos_of_nonempty hunit hA₂ne
          have hm1 : groundRank P A₁ * (d + 1) + (d - A₁.card) < m := by
            have hc : d - A₁.card < d + 1 := by omega
            have hmul : groundRank P A₁ * (d + 1) + (d + 1) ≤ groundRank P Y * (d + 1) := by
              rw [heq_rk, add_mul]; nlinarith
            omega
          have hm2 : groundRank P A₂ * (d + 1) + (d - A₂.card) < m := by
            have hc : d - A₂.card < d + 1 := by omega
            have hmul : groundRank P A₂ * (d + 1) + (d + 1) ≤ groundRank P Y * (d + 1) := by
              rw [heq_rk, add_mul]; nlinarith
            omega
          have hsum1 := ih _ hm1 A₁ le_rfl
          have hsum2 := ih _ hm2 A₂ le_rfl
          rw [← hunion, Finset.sum_union hdisj, hunion]
          have hcast : (groundRank P Y : ℝ) = (groundRank P A₁ : ℝ) + (groundRank P A₂ : ℝ) := by
            exact_mod_cast heq_rk
          linarith
      · simp only [isRhoClosed_def, hYne, true_and, not_forall, not_lt] at hYcl
        obtain ⟨i, hiY, hle⟩ := hYcl
        have hmono := groundRank_mono P (Finset.subset_insert i Y)
        have heq_rk : groundRank P (insert i Y) = groundRank P Y := le_antisymm hle hmono
        have hcard_le : (insert i Y).card ≤ d := by
          simpa using Finset.card_le_univ (insert i Y)
        have hcard_eq : (insert i Y).card = Y.card + 1 := Finset.card_insert_of_notMem hiY
        have hm' : groundRank P (insert i Y) * (d + 1) + (d - (insert i Y).card) < m := by
          rw [heq_rk, hcard_eq]; omega
        have hsum := ih _ hm' (insert i Y) le_rfl
        rw [Finset.sum_insert hiY, heq_rk] at hsum
        linarith [hx_nn i]

/-- Irredundant H-representation of `independencePolytope P`: under `∀ i, unitVec d i ∈ P`,
`x ∈ independencePolytope P` if and only if `0 ≤ x i` for all `i` and
`∑ i ∈ A, x i ≤ groundRank P A` for all `A ∈ closedInseparable P`. -/
theorem IsDiscretePolymatroid.mem_independencePolytope_iff_closedInseparable {d : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hunit : ∀ i : Fin d, unitVec d i ∈ P) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ independencePolytope P ↔
      (∀ i : Fin d, 0 ≤ x i) ∧ ∀ A ∈ closedInseparable P, ∑ i ∈ A, x i ≤ (groundRank P A : ℝ) :=
  ⟨fun hx ↦ let h := hP.mem_independencePolytope_iff.mp hx; ⟨h.1, fun A _ ↦ h.2 A⟩,
   fun ⟨hx_nn, hbound⟩ ↦ hP.mem_independencePolytope_iff.mpr
     ⟨hx_nn, hP.sum_le_groundRank_of_closedInseparable hunit hx_nn hbound⟩⟩

/-- If `A.card + 1 ≤ groundRank P A` holds on `closedInseparable P`, then it holds on every
nonempty subset `X : Finset (Fin d)`. -/
theorem IsDiscretePolymatroid.card_add_one_le_groundRank_of_forall {d : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hunit : ∀ i : Fin d, unitVec d i ∈ P)
    (hbound : ∀ A ∈ closedInseparable P, A.card + 1 ≤ groundRank P A)
    {X : Finset (Fin d)} (hXne : X.Nonempty) : X.card + 1 ≤ groundRank P X := by
  suffices h : ∀ m : ℕ, ∀ Y : Finset (Fin d), Y.Nonempty →
      groundRank P Y * (d + 1) + (d - Y.card) ≤ m → Y.card + 1 ≤ groundRank P Y from
    h _ X hXne le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Y hYne hm
    by_cases hYcl : IsRhoClosed P Y
    · by_cases hYin : IsRhoInseparable P Y
      · exact hbound Y (mem_closedInseparable_iff.mpr ⟨hYcl, hYin⟩)
      · simp only [isRhoInseparable_def, hYne, true_and, not_forall, not_lt] at hYin
        obtain ⟨A₁, A₂, hA₁ne, hA₂ne, hdisj, hunion, hle⟩ := hYin
        have hsub := hP.groundRank_submod A₁ A₂
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, hunion, groundRank_empty P, zero_add]
          at hsub
        have heq_rk : groundRank P Y = groundRank P A₁ + groundRank P A₂ := le_antisymm hsub hle
        have h1 : 1 ≤ groundRank P A₁ := groundRank_pos_of_nonempty hunit hA₁ne
        have h2 : 1 ≤ groundRank P A₂ := groundRank_pos_of_nonempty hunit hA₂ne
        have hm1 : groundRank P A₁ * (d + 1) + (d - A₁.card) < m := by
          have hc : d - A₁.card < d + 1 := by omega
          have hmul : groundRank P A₁ * (d + 1) + (d + 1) ≤ groundRank P Y * (d + 1) := by
            rw [heq_rk, add_mul]; nlinarith
          omega
        have hm2 : groundRank P A₂ * (d + 1) + (d - A₂.card) < m := by
          have hc : d - A₂.card < d + 1 := by omega
          have hmul : groundRank P A₂ * (d + 1) + (d + 1) ≤ groundRank P Y * (d + 1) := by
            rw [heq_rk, add_mul]; nlinarith
          omega
        have hk1 := ih _ hm1 A₁ hA₁ne le_rfl
        have hk2 := ih _ hm2 A₂ hA₂ne le_rfl
        have hcard : Y.card = A₁.card + A₂.card := by
          rw [← hunion, Finset.card_union_of_disjoint hdisj]
        omega
    · simp only [isRhoClosed_def, hYne, true_and, not_forall, not_lt] at hYcl
      obtain ⟨i, hiY, hle⟩ := hYcl
      have heq_rk : groundRank P (insert i Y) = groundRank P Y :=
        le_antisymm hle (groundRank_mono P (Finset.subset_insert i Y))
      have hcard_le : (insert i Y).card ≤ d := by simpa using Finset.card_le_univ (insert i Y)
      have hcard_eq : (insert i Y).card = Y.card + 1 := Finset.card_insert_of_notMem hiY
      have hm' : groundRank P (insert i Y) * (d + 1) + (d - (insert i Y).card) < m := by
        rw [heq_rk, hcard_eq]; omega
      have hstep := ih _ hm' (insert i Y) (Finset.insert_nonempty i Y) le_rfl
      omega

/-- Any nonempty subset `X ∉ closedInseparable P` strictly exceeds `X.card + 1` in rank whenever
`∀ A ∈ closedInseparable P, A.card + 1 ≤ groundRank P A`. -/
theorem IsDiscretePolymatroid.card_add_one_lt_groundRank_of_notMem_closedInseparable {d : ℕ}
    {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hunit : ∀ i : Fin d, unitVec d i ∈ P)
    (hbound : ∀ A ∈ closedInseparable P, A.card + 1 ≤ groundRank P A)
    {X : Finset (Fin d)} (hXne : X.Nonempty) (hXnot : X ∉ closedInseparable P) :
    X.card + 1 < groundRank P X := by
  by_cases hXcl : IsRhoClosed P X
  · have hXin : ¬ IsRhoInseparable P X := fun h ↦
      hXnot (mem_closedInseparable_iff.mpr ⟨hXcl, h⟩)
    simp only [isRhoInseparable_def, hXne, true_and, not_forall, not_lt] at hXin
    obtain ⟨A₁, A₂, hA₁ne, hA₂ne, hdisj, hunion, hle⟩ := hXin
    have hk1 := hP.card_add_one_le_groundRank_of_forall hunit hbound hA₁ne
    have hk2 := hP.card_add_one_le_groundRank_of_forall hunit hbound hA₂ne
    have hcard : X.card = A₁.card + A₂.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    omega
  · simp only [isRhoClosed_def, hXne, true_and, not_forall, not_lt] at hXcl
    obtain ⟨i, hiX, hle⟩ := hXcl
    have hk := hP.card_add_one_le_groundRank_of_forall hunit hbound (Finset.insert_nonempty i X)
    rw [Finset.card_insert_of_notMem hiX] at hk
    omega

end ClosedInseparable

/-! ### 2. Facets of the independence polytope -/

section Facets

/-- Indicator vector `∑ i ∈ A, e_i` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def indVec {d : ℕ} (A : Finset (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ A, EuclideanSpace.single i (1 : ℝ)

/-- Definitional unfolding of `indVec`. -/
theorem indVec_def {d : ℕ} (A : Finset (Fin d)) :
    indVec A = ∑ i ∈ A, EuclideanSpace.single i (1 : ℝ) := by rfl

/-- Coordinate evaluation of `indVec A`. -/
@[simp, grind =] theorem indVec_apply {d : ℕ} (A : Finset (Fin d)) (j : Fin d) :
    indVec A j = if j ∈ A then 1 else 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [indVec]
  | @insert a s has ih =>
    rw [indVec, Finset.sum_insert has, PiLp.add_apply]
    change (EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin d)) j + indVec s j = _
    rw [ih, ← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]
    by_cases hja : j = a
    · subst hja; simp [has]
    · simp [hja]

/-- Inner product with `indVec A` is the sum over `A`. -/
@[simp, grind =] theorem inner_indVec_left {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (A : Finset (Fin d)) : inner ℝ x (indVec A) = ∑ i ∈ A, x i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [indVec]
  | @insert a s has ih =>
    rw [indVec, Finset.sum_insert has, inner_add_right]
    have hsingle : inner ℝ x (EuclideanSpace.single a (1 : ℝ)) = x a := by
      rw [← natToEuclidean_unitVec, PiLp.inner_apply]
      have hterm : ∀ j : Fin d, inner ℝ (x j) ((natToEuclidean (unitVec d a)) j) =
          if j = a then x a else 0 := fun j ↦ by
        rw [natToEuclidean_apply, unitVec_apply]
        by_cases hja : j = a
        · subst hja; simp
        · simp [hja]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsingle]
    change x a + inner ℝ x (indVec s) = ∑ i ∈ insert a s, x i
    rw [ih, Finset.sum_insert has]

/-- Singleton specialization of `indVec`. -/
@[simp] theorem indVec_singleton {d : ℕ} (i : Fin d) :
    indVec ({i} : Finset (Fin d)) = EuclideanSpace.single i (1 : ℝ) := by
  simp [indVec]

/-- If `A` is nonempty, `indVec A ≠ 0`. -/
theorem indVec_ne_zero {d : ℕ} {A : Finset (Fin d)} (hAne : A.Nonempty) : indVec A ≠ 0 := by
  obtain ⟨i, hiA⟩ := hAne
  intro h0
  have := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) h0
  simp [hiA] at this

/-- Coordinate facet `F_i = {x ∈ independencePolytope P | x i = 0}`. -/
noncomputable def coordFacet {d : ℕ} (P : Finset (Fin d → ℕ)) (i : Fin d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Convex.supportFaceSet (independencePolytope P) (-EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `coordFacet`. -/
theorem coordFacet_def {d : ℕ} (P : Finset (Fin d → ℕ)) (i : Fin d) :
    coordFacet P i =
      Convex.supportFaceSet (independencePolytope P) (-EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- Membership characterization for `coordFacet P i`. -/
theorem mem_coordFacet_iff {d : ℕ} {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ coordFacet P i ↔ x ∈ independencePolytope P ∧ x i = 0 := by
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      inner ℝ y (-EuclideanSpace.single i (1 : ℝ)) = -y i := fun y ↦ by
    rw [inner_neg_right, ← natToEuclidean_unitVec, PiLp.inner_apply]
    have hterm : ∀ j : Fin d, inner ℝ (y j) ((natToEuclidean (unitVec d i)) j) =
        if j = i then y i else 0 := fun j ↦ by
      rw [natToEuclidean_apply, unitVec_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [coordFacet, Convex.mem_supportFaceSet_iff, hinner, neg_le_neg_iff]
  refine and_congr_right fun hx ↦ ⟨fun hmin ↦ ?_, fun hxi y hy ↦ ?_⟩
  · have h0P : (0 : EuclideanSpace ℝ (Fin d)) ∈ independencePolytope P := by
      simpa using natToEuclidean_mem_independencePolytope hP.zero_mem
    have hle := hmin 0 h0P
    have hge := (hP.mem_independencePolytope_iff.mp hx).1 i
    simp only [PiLp.zero_apply] at hle
    linarith
  · rw [hxi]
    exact (hP.mem_independencePolytope_iff.mp hy).1 i

/-- Vector span of `coordFacet P i` equals `{e_i}ᗮ`. -/
theorem vectorSpan_coordFacet {d : ℕ} {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hunit : ∀ j : Fin d, unitVec d j ∈ P) (i : Fin d) :
    vectorSpan ℝ (coordFacet P i) =
      (Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)})ᗮ := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
      ← natToEuclidean_unitVec, PiLp.inner_apply]
    simp_rw [PiLp.sub_apply]
    have hxi := (mem_coordFacet_iff hP i).mp hx |>.2
    have hyi := (mem_coordFacet_iff hP i).mp hy |>.2
    have hterm : ∀ j : Fin d,
        inner ℝ ((natToEuclidean (unitVec d i)) j) (x j - y j) = 0 := fun j ↦ by
      rw [natToEuclidean_apply, unitVec_apply]
      by_cases hji : j = i
      · subst hji; simp [hxi, hyi]
      · simp [hji]
    simp_rw [hterm, Finset.sum_const_zero]
  · intro w hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw
    have hwi : w i = 0 := by
      have h1 : inner ℝ w (EuclideanSpace.single i (1 : ℝ)) = w i := by
        simpa [indVec] using inner_indVec_left w {i}
      linarith [h1]
    have h0F : (0 : EuclideanSpace ℝ (Fin d)) ∈ coordFacet P i := (mem_coordFacet_iff hP i).mpr
      ⟨by simpa using natToEuclidean_mem_independencePolytope hP.zero_mem, by simp⟩
    have hej : ∀ j : Fin d, j ≠ i →
        EuclideanSpace.single j (1 : ℝ) ∈ vectorSpan ℝ (coordFacet P i) := fun j hji ↦ by
      have hjF : EuclideanSpace.single j (1 : ℝ) ∈ coordFacet P i := by
        refine (mem_coordFacet_iff hP i).mpr ⟨by
          simpa using natToEuclidean_mem_independencePolytope (hunit j), ?_⟩
        rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]
        simp [hji.symm]
      simpa [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ hjF h0F
    have hw_sum : w = ∑ j ∈ Finset.univ.erase i, w j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      rw [finset_sum_smul_apply']
      by_cases hki : k = i
      · subst hki
        rw [hwi]
        symm
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : k ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]
        simp [hjk]
      · have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
        have hterm : ∀ j : Fin d,
            w j * (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) k =
              if j = k then w k else 0 := fun j ↦ by
          rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk, Ne.symm hjk]
        simp_rw [hterm, Finset.sum_ite_eq', hk_mem, ite_true]
    rw [hw_sum]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ (w j) (hej j (Finset.mem_erase.mp hj).1)

/-- Under `∀ j, unitVec d j ∈ P`, `coordFacet P i` is a facet of `independencePolytope P`. -/
theorem isFacet_coordFacet {d : ℕ} {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hunit : ∀ j : Fin d, unitVec d j ∈ P) (i : Fin d) :
    Convex.IsFacet (independencePolytope P) (coordFacet P i) := by
  rw [Convex.isFacet_iff_finrank_vectorSpan]
  have hne_zero : EuclideanSpace.single i (1 : ℝ) ≠ 0 := by simp
  have hdim_orth := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)})
  rw [finrank_span_singleton hne_zero, finrank_euclideanSpace_fin, add_comm] at hdim_orth
  refine ⟨by rw [coordFacet_def]; exact Convex.isFace_supportFaceSet _ _,
    ⟨0, (mem_coordFacet_iff hP i).mpr
      ⟨by simpa using natToEuclidean_mem_independencePolytope hP.zero_mem, by simp⟩⟩, ?_⟩
  rw [vectorSpan_coordFacet hP hunit i, finrank_vectorSpan_independencePolytope hP hunit]
  exact hdim_orth

/-- Rank facet `H_A = {x ∈ independencePolytope P | ∑ i ∈ A, x i = groundRank P A}`. -/
noncomputable def rankFacet {d : ℕ} (P : Finset (Fin d → ℕ)) (A : Finset (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Convex.supportFaceSet (independencePolytope P) (indVec A)

/-- Definitional unfolding of `rankFacet`. -/
theorem rankFacet_def {d : ℕ} (P : Finset (Fin d → ℕ)) (A : Finset (Fin d)) :
    rankFacet P A = Convex.supportFaceSet (independencePolytope P) (indVec A) := by rfl

/-- Membership characterization for `rankFacet P A`. -/
theorem mem_rankFacet_iff {d : ℕ} {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (A : Finset (Fin d)) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ rankFacet P A ↔
      x ∈ independencePolytope P ∧ ∑ i ∈ A, x i = (groundRank P A : ℝ) := by
  simp only [rankFacet, Convex.mem_supportFaceSet_iff, inner_indVec_left]
  refine and_congr_right fun hx ↦ ⟨fun hmax ↦ ?_, fun heq y hy ↦ ?_⟩
  · obtain ⟨b, hb, hbsum⟩ := hP.exists_base_sum_eq_groundRank A
    have hle := (hP.mem_independencePolytope_iff.mp hx).2 A
    have hge := hmax (natToEuclidean b) (natToEuclidean_mem_independencePolytope
      (discreteBases_subset P hb))
    have hsum_b : ∑ i ∈ A, (natToEuclidean b) i = (groundRank P A : ℝ) := by
      simp only [natToEuclidean_apply]; exact_mod_cast hbsum
    linarith
  · rw [heq]; exact (hP.mem_independencePolytope_iff.mp hy).2 A

/-- `rankFacet P A` is nonempty for any discrete polymatroid `P` and subset `A`. -/
theorem rankFacet_nonempty {d : ℕ} {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (A : Finset (Fin d)) : (rankFacet P A).Nonempty := by
  obtain ⟨b, hb, hbsum⟩ := hP.exists_base_sum_eq_groundRank A
  refine ⟨natToEuclidean b, (mem_rankFacet_iff hP A).mpr
    ⟨natToEuclidean_mem_independencePolytope (discreteBases_subset P hb), ?_⟩⟩
  simp only [natToEuclidean_apply]
  exact_mod_cast hbsum

private lemma single_mem_vectorSpan_rankFacet {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) {A : Finset (Fin d)} (hAcl : IsRhoClosed P A)
    {j : Fin d} (hjA : j ∉ A) :
    EuclideanSpace.single j (1 : ℝ) ∈ vectorSpan ℝ (rankFacet P A) := by
  obtain ⟨u, huP, husum⟩ := exists_mem_sum_eq_groundRank ⟨0, hP.zero_mem⟩ A
  let u' : Fin d → ℕ := fun i ↦ if i ∈ A then u i else 0
  have hu'P : u' ∈ P := hP.mem_of_le huP fun i ↦ by
    by_cases hiA : i ∈ A <;> simp [u', hiA]
  have hu'sum : ∑ i ∈ A, u' i = groundRank P A := by
    rw [← husum]; exact Finset.sum_congr rfl fun i hiA ↦ by simp [u', hiA]
  have hlt : groundRank P A < groundRank P (insert j A) := (isRhoClosed_iff.mp hAcl).2 j hjA
  obtain ⟨v, hvP, hvsum⟩ := exists_mem_sum_eq_groundRank ⟨0, hP.zero_mem⟩ (insert j A)
  let v' : Fin d → ℕ := fun i ↦ if i ∈ insert j A then v i else 0
  have hv'P : v' ∈ P := hP.mem_of_le hvP fun i ↦ by
    dsimp only [v']; split_ifs <;> omega
  have hv'sum : ∑ i, v' i = groundRank P (insert j A) := by
    rw [← hvsum]
    have hsplit : ∑ i, v' i = ∑ i ∈ insert j A, v' i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ (insert j A)) fun i _ hi ↦ ?_
      dsimp only [v']
      by_cases h : i ∈ insert j A
      · exact (hi h).elim
      · simp [h]
    rw [hsplit]
    exact Finset.sum_congr rfl fun i hi ↦ by
      dsimp only [v']
      by_cases h : i ∈ insert j A
      · simp [h]
      · exact (h hi).elim
  have hu'tot : ∑ i, u' i = groundRank P A := by
    rw [← hu'sum]
    symm
    exact Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ by simp [u', hi]
  obtain ⟨k, hkv, hkP⟩ := hP.augment hu'P hv'P (by omega)
  have hk_in : k ∈ insert j A := by
    by_contra hk
    have hv'k : v' k = 0 := by
      dsimp only [v']
      by_cases h : k ∈ insert j A
      · exact (hk h).elim
      · simp [h]
    omega
  have hk_not_A : k ∉ A := fun hkA ↦ by
    have hle := sum_le_groundRank hkP A
    have hsum_A : ∑ i ∈ A, (u' + unitVec d k) i = groundRank P A + 1 := by
      simp [Finset.sum_add_distrib, hu'sum, hkA]
    omega
  have hkj : k = j := (Finset.mem_insert.mp hk_in).resolve_right hk_not_A
  subst hkj
  have hu'_fac : natToEuclidean u' ∈ rankFacet P A := by
    refine (mem_rankFacet_iff hP A).mpr ⟨natToEuclidean_mem_independencePolytope hu'P, ?_⟩
    simp only [natToEuclidean_apply]; exact_mod_cast hu'sum
  have huk_fac : natToEuclidean (u' + unitVec d k) ∈ rankFacet P A := by
    refine (mem_rankFacet_iff hP A).mpr ⟨natToEuclidean_mem_independencePolytope hkP, ?_⟩
    simp only [natToEuclidean_apply, Pi.add_apply, unitVec_apply]
    have hterm : ∀ i ∈ A, ((u' i + if i = k then 1 else 0 : ℕ) : ℝ) =
        (u' i : ℝ) + (if i = k then (1 : ℝ) else 0) := fun i _ ↦ by
      by_cases hik : i = k <;> simp [hik]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [hk_not_A, ↓reduceIte, add_zero]
    exact_mod_cast hu'sum
  have hdiff : natToEuclidean (u' + unitVec d k) - natToEuclidean u' =
      EuclideanSpace.single k (1 : ℝ) := by
    rw [natToEuclidean_add, add_sub_cancel_left, natToEuclidean_unitVec]
  simpa [hdiff] using vsub_mem_vectorSpan ℝ huk_fac hu'_fac

private lemma single_sub_single_mem_vectorSpan_rankFacet {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) {A : Finset (Fin d)} (hAin : IsRhoInseparable P A)
    {i₀ : Fin d} (hi₀ : i₀ ∈ A) :
    ∀ k ∈ A, EuclideanSpace.single k (1 : ℝ) - EuclideanSpace.single i₀ (1 : ℝ) ∈
      vectorSpan ℝ (rankFacet P A) := by
  classical
  let A₁ : Finset (Fin d) := A.filter fun k ↦
    EuclideanSpace.single k (1 : ℝ) - EuclideanSpace.single i₀ (1 : ℝ) ∈
      vectorSpan ℝ (rankFacet P A)
  let A₂ : Finset (Fin d) := A \ A₁
  by_contra hnot
  push Not at hnot
  obtain ⟨k₀, hk₀A, hk₀⟩ := hnot
  have hk₀_A₂ : k₀ ∈ A₂ := Finset.mem_sdiff.mpr ⟨hk₀A, fun hk ↦ hk₀ (Finset.mem_filter.mp hk).2⟩
  have hA₁_ne : A₁.Nonempty := ⟨i₀, Finset.mem_filter.mpr
    ⟨hi₀, by rw [sub_self]; exact Submodule.zero_mem _⟩⟩
  have hA₂_ne : A₂.Nonempty := ⟨k₀, hk₀_A₂⟩
  have hdisj : Disjoint A₁ A₂ := disjoint_sdiff_self_right
  have hunion : A₁ ∪ A₂ = A := Finset.union_sdiff_of_subset (Finset.filter_subset _ A)
  have hrk_lt : groundRank P A < groundRank P A₁ + groundRank P A₂ :=
    (isRhoInseparable_iff.mp hAin).2 A₁ A₂ hA₁_ne hA₂_ne hdisj hunion
  let PA : Finset (Fin d → ℕ) := P.filter fun u ↦ ∀ j ∉ A, u j = 0
  have hPA : IsDiscretePolymatroid PA := by
    rw [isDiscretePolymatroid_def]
    refine ⟨⟨0, Finset.mem_filter.mpr ⟨hP.zero_mem, fun _ _ ↦ rfl⟩⟩, fun u hu v hvu ↦ ?_,
      fun u hu v hv hlt ↦ ?_⟩
    · refine Finset.mem_filter.mpr ⟨hP.mem_of_le (Finset.mem_filter.mp hu).1 hvu, fun j hjA ↦ ?_⟩
      have huj := (Finset.mem_filter.mp hu).2 j hjA
      have hvj := hvu j
      omega
    · obtain ⟨k, hkuv, hkP⟩ :=
        hP.augment (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 hlt
      have hkA : k ∈ A := by
        by_contra hkA
        have hvk := (Finset.mem_filter.mp hv).2 k hkA
        omega
      refine ⟨k, hkuv, Finset.mem_filter.mpr ⟨hkP, fun j hjA ↦ ?_⟩⟩
      have hjk : j ≠ k := fun h ↦ hjA (h ▸ hkA)
      simp [(Finset.mem_filter.mp hu).2 j hjA, hjk]
  have hPA_rk : ∀ S : Finset (Fin d), groundRank PA S = groundRank P (S ∩ A) := fun S ↦ by
    refine le_antisymm ?_ ?_
    · rw [groundRank_def]
      refine Finset.sup_le fun u hu ↦ ?_
      have huP : u ∈ P := (Finset.mem_filter.mp hu).1
      have hu0 : ∀ j ∉ A, u j = 0 := (Finset.mem_filter.mp hu).2
      have hsum : ∑ i ∈ S, u i = ∑ i ∈ S ∩ A, u i := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun i hiS hiIA ↦ ?_
        exact hu0 i fun hiA ↦ hiIA (Finset.mem_inter.mpr ⟨hiS, hiA⟩)
      rw [hsum]
      exact sum_le_groundRank huP (S ∩ A)
    · obtain ⟨u, huP, husum⟩ := exists_mem_sum_eq_groundRank ⟨0, hP.zero_mem⟩ (S ∩ A)
      let u' : Fin d → ℕ := fun i ↦ if i ∈ A then u i else 0
      have hu'PA : u' ∈ PA := Finset.mem_filter.mpr
        ⟨hP.mem_of_le huP fun i ↦ by by_cases hi : i ∈ A <;> simp [u', hi],
         fun j hj ↦ by simp [u', hj]⟩
      have hsum : ∑ i ∈ S, u' i = groundRank P (S ∩ A) := by
        rw [← husum]
        calc ∑ i ∈ S, u' i = ∑ i ∈ S ∩ A, u' i := by
              symm; refine Finset.sum_subset Finset.inter_subset_left fun i hiS hi ↦ ?_
              simp only [u']
              split_ifs with hiA
              · exact (hi (Finset.mem_inter.mpr ⟨hiS, hiA⟩)).elim
              · rfl
          _ = ∑ i ∈ S ∩ A, u i := Finset.sum_congr rfl fun i hi ↦ by
                simp [u', (Finset.mem_inter.mp hi).2]
      exact hsum ▸ sum_le_groundRank hu'PA S
  have hPA_rk_univ : groundRank PA Finset.univ = groundRank P A := by
    rw [hPA_rk, Finset.univ_inter]
  have hPA_rk_A₁ : groundRank PA A₁ = groundRank P A₁ := by
    rw [hPA_rk, Finset.inter_eq_left.mpr (Finset.filter_subset _ A)]
  have hPA_rk_A₂ : groundRank PA A₂ = groundRank P A₂ := by
    rw [hPA_rk, Finset.inter_eq_left.mpr Finset.sdiff_subset]
  have hbase_fac : ∀ c ∈ discreteBases PA, natToEuclidean c ∈ rankFacet P A := fun c hc ↦ by
    have hcPA : c ∈ PA := discreteBases_subset PA hc
    have hctot := (mem_discreteBases_iff.mp hc).2
    rw [hPA_rk_univ] at hctot
    refine (mem_rankFacet_iff hP A).mpr ⟨natToEuclidean_mem_independencePolytope
      (Finset.mem_filter.mp hcPA).1, ?_⟩
    have hsum : ∑ i ∈ A, c i = groundRank P A := by
      rw [← hctot]
      exact Finset.sum_subset (Finset.subset_univ A) fun j _ hjA ↦
        (Finset.mem_filter.mp hcPA).2 j hjA
    simp only [natToEuclidean_apply]; exact_mod_cast hsum
  obtain ⟨a, ha, ha₁⟩ := hPA.exists_base_sum_eq_groundRank A₁
  rw [hPA_rk_A₁] at ha₁
  let BA₂ := (discreteBases PA).filter fun c ↦ ∑ i ∈ A₂, c i = groundRank PA A₂
  obtain ⟨b₀, hb₀, hb₀₂⟩ := hPA.exists_base_sum_eq_groundRank A₂
  have hBA₂ : BA₂.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hb₀₂⟩⟩
  obtain ⟨b, hbBA₂, hbmin⟩ :=
    BA₂.exists_min_image (fun c ↦ ∑ e : Fin d, (natToInt a e - natToInt c e).natAbs) hBA₂
  obtain ⟨hb, hb₂⟩ := Finset.mem_filter.mp hbBA₂
  rw [hPA_rk_A₂] at hb₂
  have hb_sumA : ∑ i ∈ A, b i = groundRank P A := by
    have hbtot := (mem_discreteBases_iff.mp hb).2
    rw [hPA_rk_univ] at hbtot
    rw [← hbtot]
    exact Finset.sum_subset (Finset.subset_univ A) fun j _ hjA ↦
      (Finset.mem_filter.mp (discreteBases_subset PA hb)).2 j hjA
  have hb₁_lt : ∑ i ∈ A₁, b i < ∑ i ∈ A₁, a i := by
    have hsplit : ∑ i ∈ A, b i = ∑ i ∈ A₁, b i + ∑ i ∈ A₂, b i := by
      rw [← hunion, Finset.sum_union hdisj]
    omega
  obtain ⟨i, hiA₁, hbi⟩ := Finset.exists_lt_of_sum_lt hb₁_lt
  obtain ⟨j, haj, hb'⟩ := hPA.basis_exchange_step ha hb hbi
  let b' : Fin d → ℕ := fun m ↦ if m = i then b i + 1 else if m = j then b j - 1 else b m
  change b' ∈ discreteBases PA at hb'
  have hjA : j ∈ A := by
    by_contra hjA
    have hbj0 := (Finset.mem_filter.mp (discreteBases_subset PA hb)).2 j hjA
    omega
  have hji : j ≠ i := fun h ↦ by subst h; omega
  have hbj_pos : 1 ≤ b j := by omega
  have hdiff_fac : EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) ∈
      vectorSpan ℝ (rankFacet P A) := by
    have hvec : natToEuclidean b' - natToEuclidean b =
        EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) := by
      ext m
      rw [PiLp.sub_apply, natToEuclidean_apply, natToEuclidean_apply, PiLp.sub_apply,
        ← natToEuclidean_unitVec, ← natToEuclidean_unitVec, natToEuclidean_apply,
        natToEuclidean_apply, unitVec_apply, unitVec_apply]
      by_cases hmi : m = i
      · subst hmi; simp [b', hji.symm]
      · by_cases hmj : m = j
        · subst hmj; simp only [b', hmi, ↓reduceIte, Nat.cast_sub hbj_pos, Nat.cast_one]; ring
        · simp [b', hmi, hmj]
    rw [← hvec]
    exact vsub_mem_vectorSpan ℝ (hbase_fac b' hb') (hbase_fac b hb)
  by_cases hjA₁ : j ∈ A₁
  · have hiA₂ : i ∉ A₂ := Finset.disjoint_left.mp hdisj hiA₁
    have hjA₂ : j ∉ A₂ := Finset.disjoint_left.mp hdisj hjA₁
    have hb'₂ : ∑ m ∈ A₂, b' m = groundRank PA A₂ := by
      rw [hPA_rk_A₂, ← hb₂]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmi : m ≠ i := fun h ↦ hiA₂ (h ▸ hm)
      have hmj : m ≠ j := fun h ↦ hjA₂ (h ▸ hm)
      simp [b', hmi, hmj]
    have hmin := hbmin b' (Finset.mem_filter.mpr ⟨hb', hb'₂⟩)
    have hj_erase : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ (fun e ↦ (natToInt a e - natToInt b' e).natAbs)
        (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i)
        (fun e ↦ (natToInt a e - natToInt b' e).natAbs) hj_erase,
      ← Finset.add_sum_erase Finset.univ (fun e ↦ (natToInt a e - natToInt b e).natAbs)
        (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i)
        (fun e ↦ (natToInt a e - natToInt b e).natAbs) hj_erase] at hmin
    have hrest : ∑ e ∈ (Finset.univ.erase i).erase j, (natToInt a e - natToInt b' e).natAbs =
        ∑ e ∈ (Finset.univ.erase i).erase j, (natToInt a e - natToInt b e).natAbs :=
      Finset.sum_congr rfl fun e he ↦ by
        have hej : e ≠ j := (Finset.mem_erase.mp he).1
        have hei : e ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
        simp [b', hei, hej]
    have hci : (natToInt a i - natToInt b' i).natAbs + 1 =
        (natToInt a i - natToInt b i).natAbs := by simp [b', natToInt_apply]; omega
    have hcj : (natToInt a j - natToInt b' j).natAbs + 1 =
        (natToInt a j - natToInt b j).natAbs := by simp [b', hji, natToInt_apply]; omega
    omega
  · have hi_diff : EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single i₀ (1 : ℝ) ∈
        vectorSpan ℝ (rankFacet P A) := (Finset.mem_filter.mp hiA₁).2
    have hj_diff : EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single i₀ (1 : ℝ) ∈
        vectorSpan ℝ (rankFacet P A) := by
      rw [show EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single i₀ (1 : ℝ) =
        (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single i₀ (1 : ℝ)) -
        (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) by abel]
      exact Submodule.sub_mem _ hi_diff hdiff_fac
    exact hjA₁ (Finset.mem_filter.mpr ⟨hjA, hj_diff⟩)

/-- For `A ∈ closedInseparable P`, the vector span of `rankFacet P A` is `{indVec A}ᗮ`. -/
theorem vectorSpan_rankFacet {d : ℕ} {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    {A : Finset (Fin d)} (hA : A ∈ closedInseparable P) :
    vectorSpan ℝ (rankFacet P A) = (Submodule.span ℝ {indVec A})ᗮ := by
  obtain ⟨hAcl, hAin⟩ := mem_closedInseparable_iff.mp hA
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
      real_inner_comm, inner_sub_left, inner_indVec_left, inner_indVec_left]
    rw [(mem_rankFacet_iff hP A).mp hx |>.2, (mem_rankFacet_iff hP A).mp hy |>.2, sub_self]
  · intro w hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_indVec_left] at hw
    obtain ⟨i₀, hi₀⟩ := (isRhoClosed_iff.mp hAcl).1
    have hw_exp : w =
        (∑ j ∈ Finset.univ \ A, w j • EuclideanSpace.single j (1 : ℝ)) +
          ∑ i ∈ A, w i • (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single i₀ (1 : ℝ)) := by
      have hsub_sum : ∑ i ∈ A,
          w i • (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single i₀ (1 : ℝ)) =
          (∑ i ∈ A, w i • EuclideanSpace.single i (1 : ℝ)) -
            (∑ i ∈ A, w i) • EuclideanSpace.single i₀ (1 : ℝ) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [hsub_sum, hw, zero_smul, sub_zero]
      ext k
      rw [PiLp.add_apply, finset_sum_smul_apply', finset_sum_smul_apply']
      have hterm : ∀ (S : Finset (Fin d)),
          ∑ j ∈ S, w j * (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) k =
            if k ∈ S then w k else 0 := fun S ↦ by
        have hpt : ∀ j : Fin d,
            w j * (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) k =
              if j = k then w k else 0 := fun j ↦ by
          rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk, Ne.symm hjk]
        simp_rw [hpt, Finset.sum_ite_eq']
      rw [hterm, hterm]
      by_cases hkA : k ∈ A <;> simp [hkA]
    rw [hw_exp]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ (w j) ?_
      exact single_mem_vectorSpan_rankFacet hP hAcl (Finset.mem_sdiff.mp hj).2
    · refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ (w i) ?_
      exact single_sub_single_mem_vectorSpan_rankFacet hP hAin hi₀ i hi

/-- For `A ∈ closedInseparable P`, `rankFacet P A` is a facet of `independencePolytope P`. -/
theorem isFacet_rankFacet {d : ℕ} {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hunit : ∀ i : Fin d, unitVec d i ∈ P) {A : Finset (Fin d)} (hA : A ∈ closedInseparable P) :
    Convex.IsFacet (independencePolytope P) (rankFacet P A) := by
  rw [Convex.isFacet_iff_finrank_vectorSpan]
  have hAne := closedInseparable_nonempty hA
  have hdim_orth := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {indVec A})
  rw [finrank_span_singleton (indVec_ne_zero hAne), finrank_euclideanSpace_fin, add_comm]
    at hdim_orth
  refine ⟨by rw [rankFacet_def]; exact Convex.isFace_supportFaceSet _ _,
    rankFacet_nonempty hP A, ?_⟩
  rw [vectorSpan_rankFacet hP hA, finrank_vectorSpan_independencePolytope hP hunit]
  exact hdim_orth

end Facets

end Papers.arxiv_2302_12703
