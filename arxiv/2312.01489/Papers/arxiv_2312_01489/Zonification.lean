module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiali Deng, Giovanni Pantuso, "Zonification and Pricing in Carsharing", arXiv:2312.01489v1,
https://arxiv.org/abs/2312.01489v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Discrete Tessellations and the Zonification Integer Program

Formalization of Section 3, Section 5.1.1, and the furthest-station valid inequalities of
Section 5.1.2 of Jiali Deng and Giovanni Pantuso, *Zonification and Pricing in Carsharing*
(`arXiv:2312.01489v1`).

## Main declarations

- **Discrete tessellations (Definition 3.1)**:
  `Papers.arxiv_2312_01489.IsDiscreteTessellation`,
  `Papers.arxiv_2312_01489.isDiscreteTessellation_def`,
  `Papers.arxiv_2312_01489.isDiscreteTessellation_iff`,
  `Papers.arxiv_2312_01489.IsDiscreteTessellation.exists_unique_cell`,
  `Papers.arxiv_2312_01489.IsDiscreteTessellation.ncard_inter_generators_eq_one`,
  `Papers.arxiv_2312_01489.IsDiscreteTessellation.exists_unique_cell_of_generator`.
- **Disjoint convex-hull interiors (Proposition 3.1)**:
  `Papers.arxiv_2312_01489.disjoint_interior_convexHull_of_isDiscreteTessellation` (proved over
  Euclidean space `EuclideanSpace ℝ (Fin n)` via Voronoi halfspace separation), together with the
  sharpness counterexample `exists_nonEuclidean_disjoint_interior_convexHull_false`
  showing the Euclidean metric is essential (fails under the $\ell_\infty$ metric on
  $\mathbb{R}^2$).
- **Binary integer programming formulation of $\mathcal{T}$ (Section 3 & Section 5.1.1)**:
  `Papers.arxiv_2312_01489.IsTessellationMatrix`,
  `Papers.arxiv_2312_01489.IsRefinedTessellationMatrix`,
  `Papers.arxiv_2312_01489.isTessellationMatrix_iff_isRefinedTessellationMatrix`,
  `Papers.arxiv_2312_01489.tessellationGenerators`,
  `Papers.arxiv_2312_01489.tessellationCell`,
  `Papers.arxiv_2312_01489.tessellationPartition`,
  `Papers.arxiv_2312_01489.isDiscreteTessellation_tessellationPartition`,
  `Papers.arxiv_2312_01489.exists_isTessellationMatrix_of_isDiscreteTessellation`.
- **Furthest-station valid inequalities (Section 5.1.2, Eq. (7))**:
  `Papers.arxiv_2312_01489.strictlyCloserStations`, `Papers.arxiv_2312_01489.furthestStations`,
  `Papers.arxiv_2312_01489.sum_furthestStations_eq_zero_of_isTessellationMatrix`,
  and `Papers.arxiv_2312_01489.exists_furthestValidIneq_false_with_ties` (sharpness counterexample
  when distances have ties).
- **Non-vacuity witnesses**: `Papers.arxiv_2312_01489.exists_nontrivial_isTessellationMatrix`,
  `Papers.arxiv_2312_01489.exists_nontrivial_disjoint_interior_convexHull`.

## Source correspondence

- Definition 3.1: `Papers.arxiv_2312_01489.IsDiscreteTessellation`
- Proposition 3.1: `Papers.arxiv_2312_01489.disjoint_interior_convexHull_of_isDiscreteTessellation`
- Section 3 ($\mathcal{T}$, Problem (2)): `Papers.arxiv_2312_01489.IsTessellationMatrix`,
  `Papers.arxiv_2312_01489.tessellationPartition`,
  `Papers.arxiv_2312_01489.isDiscreteTessellation_tessellationPartition`,
  `Papers.arxiv_2312_01489.exists_isTessellationMatrix_of_isDiscreteTessellation`
- Section 5.1.1, Eq. (6): `Papers.arxiv_2312_01489.IsRefinedTessellationMatrix`,
  `Papers.arxiv_2312_01489.isTessellationMatrix_iff_isRefinedTessellationMatrix`
- Section 5.1.2, Eq. (7): `sum_furthestStations_eq_zero_of_isTessellationMatrix`
-/

@[expose] public section

namespace Papers.arxiv_2312_01489

/-! ### 1. Discrete tessellations (`\label{def:partition}`) -/

section DiscreteTessellation

variable {X : Type*} [PseudoMetricSpace X]

/-- A collection `V : Set (Set X)` of subsets of `I : Set X` is a discrete tessellation of `I`
induced by generators `G ⊆ I` (`\label{def:partition}`) if:
1. Every member of `V` is a subset of `I`;
2. Distinct members of `V` are pairwise disjoint;
3. The union `⋃₀ V` covers `I`;
4. Every member `C ∈ V` contains a unique generator `c ∈ C ∩ G`;
5. Every point `v ∈ C` is at least as close to the unique generator `c` of `C` as to any other
   generator `k ∈ G`. -/
def IsDiscreteTessellation (I G : Set X) (V : Set (Set X)) : Prop :=
  G ⊆ I ∧
    (∀ C ∈ V, C ⊆ I) ∧
    V.PairwiseDisjoint id ∧
    ⋃₀ V = I ∧
    (∀ C ∈ V, ∃! c, c ∈ C ∩ G) ∧
    (∀ C ∈ V, ∀ c, c ∈ C ∩ G → ∀ v ∈ C, ∀ k ∈ G, dist v c ≤ dist v k)

lemma isDiscreteTessellation_def (I G : Set X) (V : Set (Set X)) :
    IsDiscreteTessellation I G V =
      (G ⊆ I ∧
        (∀ C ∈ V, C ⊆ I) ∧
        V.PairwiseDisjoint id ∧
        ⋃₀ V = I ∧
        (∀ C ∈ V, ∃! c, c ∈ C ∩ G) ∧
        (∀ C ∈ V, ∀ c, c ∈ C ∩ G → ∀ v ∈ C, ∀ k ∈ G, dist v c ≤ dist v k)) := rfl

@[simp, grind =]
lemma isDiscreteTessellation_iff (I G : Set X) (V : Set (Set X)) :
    IsDiscreteTessellation I G V ↔
      G ⊆ I ∧
        (∀ C ∈ V, C ⊆ I) ∧
        V.PairwiseDisjoint id ∧
        ⋃₀ V = I ∧
        (∀ C ∈ V, ∃! c, c ∈ C ∩ G) ∧
        (∀ C ∈ V, ∀ c, c ∈ C ∩ G → ∀ v ∈ C, ∀ k ∈ G, dist v c ≤ dist v k) := Iff.rfl

/-- Every element `v ∈ I` lies in a unique cell `C ∈ V` of a discrete tessellation. -/
theorem IsDiscreteTessellation.exists_unique_cell {I G : Set X} {V : Set (Set X)}
    (hV : IsDiscreteTessellation I G V) {v : X} (hv : v ∈ I) :
    ∃! C, C ∈ V ∧ v ∈ C := by
  have hvU : v ∈ ⋃₀ V := hV.2.2.2.1.symm ▸ hv
  rcases Set.mem_sUnion.mp hvU with ⟨C, hCV, hvC⟩
  refine ⟨C, ⟨hCV, hvC⟩, ?_⟩
  rintro C' ⟨hC'V, hvC'⟩
  by_contra hne
  exact Set.disjoint_left.mp (hV.2.2.1 hC'V hCV hne) hvC' hvC

/-- In a discrete tessellation, the unique generator of each cell `C ∈ V` satisfies
`(C ∩ G).ncard = 1`, matching the paper's condition $|\mathcal{V} \cap \mathcal{G}| = 1$. -/
theorem IsDiscreteTessellation.ncard_inter_generators_eq_one {I G : Set X} {V : Set (Set X)}
    (hV : IsDiscreteTessellation I G V) {C : Set X} (hCV : C ∈ V) :
    (C ∩ G).ncard = 1 := by
  rcases hV.2.2.2.2.1 C hCV with ⟨c, hc, huniq⟩
  have hEq : C ∩ G = {c} := Set.ext fun x ↦ ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ hc⟩
  rw [hEq, Set.ncard_singleton]

/-- Every generator `g ∈ G` belongs to a unique cell `C ∈ V`, giving a bijection between cells and
generators. -/
theorem IsDiscreteTessellation.exists_unique_cell_of_generator {I G : Set X} {V : Set (Set X)}
    (hV : IsDiscreteTessellation I G V) {g : X} (hg : g ∈ G) :
    ∃! C, C ∈ V ∧ g ∈ C :=
  hV.exists_unique_cell (hV.1 hg)

end DiscreteTessellation

/-! ### 2. Disjoint convex-hull interiors in Euclidean space -/

section DisjointConvexHulls

/-- **Voronoi halfspace lemma in Euclidean space**: for points `x, c₁, c₂` in an inner product
space over `ℝ`, `dist x c₁ ≤ dist x c₂` if and only if
`inner ℝ x (c₂ - c₁) ≤ (‖c₂‖ ^ 2 - ‖c₁‖ ^ 2) / 2`. -/
theorem dist_le_dist_iff_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x c₁ c₂ : E) :
    dist x c₁ ≤ dist x c₂ ↔
      inner ℝ x (c₂ - c₁) ≤ (‖c₂‖ ^ 2 - ‖c₁‖ ^ 2) / 2 := by
  have hSq : dist x c₁ ≤ dist x c₂ ↔ ‖x - c₁‖ ^ 2 ≤ ‖x - c₂‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  rw [hSq, norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- **Strict Voronoi halfspace characterization**: for distinct generators `c₁ ≠ c₂` in an inner
product space over `ℝ`, the closed Voronoi halfspace `{x | dist x c₁ ≤ dist x c₂}` is convex and
its interior is contained in `{x | dist x c₁ < dist x c₂}`. -/
theorem convex_voronoiHalfspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c₁ c₂ : E) :
    Convex ℝ {x : E | dist x c₁ ≤ dist x c₂} := by
  have hEq : {x : E | dist x c₁ ≤ dist x c₂} =
      {x : E | inner ℝ x (c₂ - c₁) ≤ (‖c₂‖ ^ 2 - ‖c₁‖ ^ 2) / 2} := by
    ext x
    exact dist_le_dist_iff_inner_le x c₁ c₂
  rw [hEq]
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith

/-- Any point in the interior of `{x | dist x c₁ ≤ dist x c₂}` with `c₁ ≠ c₂` satisfies the strict
inequality `dist x c₁ < dist x c₂`. -/
theorem dist_lt_dist_of_mem_interior_voronoiHalfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c₁ c₂ x : E} (hne : c₁ ≠ c₂)
    (hx : x ∈ interior {y : E | dist y c₁ ≤ dist y c₂}) :
    dist x c₁ < dist x c₂ := by
  have hneSub : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hPos : 0 < ‖c₂ - c₁‖ := norm_pos_iff.mpr hneSub
  obtain ⟨r, hrPos, hrBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let t : ℝ := r / (2 * ‖c₂ - c₁‖)
  have htPos : 0 < t := div_pos hrPos (mul_pos two_pos hPos)
  let x' : E := x + t • (c₂ - c₁)
  have hx'Ball : x' ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, show x' - x = t • (c₂ - c₁) by simp [x'],
      norm_smul, Real.norm_of_nonneg htPos.le]
    have hEq : t * ‖c₂ - c₁‖ = r / 2 := by
      dsimp [t]
      field_simp [hPos.ne']
    linarith
  have hx'Mem : dist x' c₁ ≤ dist x' c₂ := interior_subset (hrBall hx'Ball)
  have hInner' := (dist_le_dist_iff_inner_le x' c₁ c₂).mp hx'Mem
  have hExpand : inner ℝ x' (c₂ - c₁) = inner ℝ x (c₂ - c₁) + t * ‖c₂ - c₁‖ ^ 2 := by
    simp only [x', inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hStrictInner : inner ℝ x (c₂ - c₁) < (‖c₂‖ ^ 2 - ‖c₁‖ ^ 2) / 2 := by
    have hTermPos : 0 < t * ‖c₂ - c₁‖ ^ 2 := mul_pos htPos (sq_pos_of_pos hPos)
    linarith
  by_contra hGe
  have hLe : dist x c₂ ≤ dist x c₁ := le_of_not_gt hGe
  have hOpp := (dist_le_dist_iff_inner_le x c₂ c₁).mp hLe
  have hNeg : inner ℝ x (c₁ - c₂) = -inner ℝ x (c₂ - c₁) := by
    rw [← neg_sub c₂ c₁, inner_neg_right]
  linarith

/-- **Disjoint convex-hull interiors (`\label{prop:disjoint_convex_hulls}`)**: for any discrete
tessellation `V` of a subset `I` of Euclidean space `EuclideanSpace ℝ (Fin n)` induced by
generators `G ⊆ I`, distinct cells `C₁, C₂ ∈ V` have disjoint convex-hull interiors:
`interior (convexHull ℝ C₁) ∩ interior (convexHull ℝ C₂) = ∅`.

Finiteness of `I` is not required for this separation argument, so the theorem holds for all subsets
`I : Set (EuclideanSpace ℝ (Fin n))` (generalizing the paper's finite-set hypothesis). -/
theorem disjoint_interior_convexHull_of_isDiscreteTessellation {n : ℕ}
    {I G : Set (EuclideanSpace ℝ (Fin n))} {V : Set (Set (EuclideanSpace ℝ (Fin n)))}
    (hV : IsDiscreteTessellation I G V) {C₁ C₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hC₁ : C₁ ∈ V) (hC₂ : C₂ ∈ V) (hne : C₁ ≠ C₂) :
    interior (convexHull ℝ C₁) ∩ interior (convexHull ℝ C₂) = ∅ := by
  rcases hV.2.2.2.2.1 C₁ hC₁ with ⟨c₁, hc₁, _⟩
  rcases hV.2.2.2.2.1 C₂ hC₂ with ⟨c₂, hc₂, _⟩
  have hcNe : c₁ ≠ c₂ := by
    intro hEq
    exact Set.disjoint_left.mp (hV.2.2.1 hC₁ hC₂ hne) hc₁.1 (hEq ▸ hc₂.1)
  have hSub₁ : C₁ ⊆ {x | dist x c₁ ≤ dist x c₂} :=
    fun x hx ↦ hV.2.2.2.2.2 C₁ hC₁ c₁ hc₁ x hx c₂ hc₂.2
  have hSub₂ : C₂ ⊆ {x | dist x c₂ ≤ dist x c₁} :=
    fun x hx ↦ hV.2.2.2.2.2 C₂ hC₂ c₂ hc₂ x hx c₁ hc₁.2
  have hHull₁ : convexHull ℝ C₁ ⊆ {x | dist x c₁ ≤ dist x c₂} :=
    convexHull_min hSub₁ (convex_voronoiHalfspace c₁ c₂)
  have hHull₂ : convexHull ℝ C₂ ⊆ {x | dist x c₂ ≤ dist x c₁} :=
    convexHull_min hSub₂ (convex_voronoiHalfspace c₂ c₁)
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx₁ hx₂
  have hLt₁ : dist x c₁ < dist x c₂ :=
    dist_lt_dist_of_mem_interior_voronoiHalfspace hcNe (interior_mono hHull₁ hx₁)
  have hLt₂ : dist x c₂ < dist x c₁ :=
    dist_lt_dist_of_mem_interior_voronoiHalfspace hcNe.symm (interior_mono hHull₂ hx₂)
  linarith

/-- **Sharpness counterexample (non-Euclidean $\ell_\infty$ metric on $\mathbb{R}^2$)**:
the disjoint convex-hull interiors property fails if $\mathbb{R}^2$ is equipped with the
$\ell_\infty$ (`Fin 2 → ℝ`) metric instead of the Euclidean metric. Taking generators
$c_1 = (0, 0)$ and $c_2 = (2, 0)$ with $C_1 = \{(0, 0), (2, 2), (2, -2)\}$ and
$C_2 = \{(2, 0), (1, 1), (1, -1)\}$, every point in $C_1$ is at least as close to $c_1$ as to
$c_2$ ($\|(2, \pm 2) - (0, 0)\|_\infty = 2 = \|(2, \pm 2) - (2, 0)\|_\infty$) and every point in
$C_2$ is at least as close to $c_2$ as to $c_1$
($\|(1, \pm 1) - (2, 0)\|_\infty = 1 = \|(1, \pm 1) - (0, 0)\|_\infty$), yet $(1.5, 0)$ lies in
both `interior (convexHull ℝ C₁)` and `interior (convexHull ℝ C₂)`. -/
theorem exists_nonEuclidean_disjoint_interior_convexHull_false :
    ∃ (I G : Set (Fin 2 → ℝ)) (V : Set (Set (Fin 2 → ℝ)))
      (C₁ C₂ : Set (Fin 2 → ℝ)),
      I.Finite ∧
      IsDiscreteTessellation I G V ∧
      C₁ ∈ V ∧ C₂ ∈ V ∧ C₁ ≠ C₂ ∧
      (interior (convexHull ℝ C₁) ∩ interior (convexHull ℝ C₂)).Nonempty := by
  let p₀ : Fin 2 → ℝ := ![0, 0]
  let p₁ : Fin 2 → ℝ := ![2, 2]
  let p₂ : Fin 2 → ℝ := ![2, -2]
  let q₀ : Fin 2 → ℝ := ![2, 0]
  let q₁ : Fin 2 → ℝ := ![1, 1]
  let q₂ : Fin 2 → ℝ := ![1, -1]
  let C₁ : Set (Fin 2 → ℝ) := {p₀, p₁, p₂}
  let C₂ : Set (Fin 2 → ℝ) := {q₀, q₁, q₂}
  let G : Set (Fin 2 → ℝ) := {p₀, q₀}
  let I : Set (Fin 2 → ℝ) := C₁ ∪ C₂
  let V : Set (Set (Fin 2 → ℝ)) := {C₁, C₂}
  have hDist (a b : Fin 2 → ℝ) :
      dist a b = max |a 0 - b 0| |a 1 - b 1| := by
    have hNonneg : 0 ≤ max |a 0 - b 0| |a 1 - b 1| := le_max_of_le_left (abs_nonneg _)
    refine le_antisymm ?_ ?_
    · rw [dist_pi_le_iff hNonneg]
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (dist_le_pi_dist a b 0) (dist_le_pi_dist a b 1)
  have hDisj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with h | h | h
    · have := congrFun h 0; norm_num [p₀, q₀] at this
    · have := congrFun h 0; norm_num [p₀, q₁] at this
    · have := congrFun h 0; norm_num [p₀, q₂] at this
    · have := congrFun h 1; norm_num [p₁, q₀] at this
    · have := congrFun h 0; norm_num [p₁, q₁] at this
    · have := congrFun h 0; norm_num [p₁, q₂] at this
    · have := congrFun h 1; norm_num [p₂, q₀] at this
    · have := congrFun h 0; norm_num [p₂, q₁] at this
    · have := congrFun h 0; norm_num [p₂, q₂] at this
  have hC₁NeC₂ : C₁ ≠ C₂ := by
    intro hEq
    exact Set.disjoint_left.mp hDisj (Set.mem_insert p₀ _) (hEq ▸ Set.mem_insert p₀ _)
  have hGSub : G ⊆ I := by
    rintro x (rfl | rfl)
    · exact Or.inl (by simp [C₁])
    · exact Or.inr (by simp [C₂])
  have hTess : IsDiscreteTessellation I G V := by
    refine ⟨hGSub, ?_, ?_, ?_, ?_, ?_⟩
    · rintro C (rfl | rfl)
      · exact Set.subset_union_left
      · exact Set.subset_union_right
    · intro A hA B hB hne
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact (hne rfl).elim
      · exact hDisj
      · exact hDisj.symm
      · exact (hne rfl).elim
    · simp [V, I]
    · rintro C (rfl | rfl)
      · refine ⟨p₀, ⟨by simp [C₁], by simp [G]⟩, ?_⟩
        rintro x ⟨hxC, rfl | rfl⟩
        · rfl
        · exfalso; exact Set.disjoint_left.mp hDisj hxC (by simp [C₂])
      · refine ⟨q₀, ⟨by simp [C₂], by simp [G]⟩, ?_⟩
        rintro x ⟨hxC, rfl | rfl⟩
        · exfalso; exact Set.disjoint_left.mp hDisj (by simp [C₁]) hxC
        · rfl
    · rintro C (rfl | rfl) c ⟨hcC, hcG⟩ v hvC k hkG
      · have hcp : c = p₀ := by
          rcases hcG with rfl | rfl
          · rfl
          · exfalso; exact Set.disjoint_left.mp hDisj hcC (by simp [C₂])
        subst hcp
        rcases hvC with rfl | rfl | rfl <;> rcases hkG with rfl | rfl <;>
          simp [hDist, p₀, p₁, p₂, q₀]
      · have hcq : c = q₀ := by
          rcases hcG with rfl | rfl
          · exfalso; exact Set.disjoint_left.mp hDisj (by simp [C₁]) hcC
          · rfl
        subst hcq
        rcases hvC with rfl | rfl | rfl <;> rcases hkG with rfl | rfl
        · simp [hDist, p₀, q₀]
        · simp [q₀]
        · simp [hDist, p₀, q₀, q₁]; norm_num
        · simp [hDist, q₀, q₁]
        · simp [hDist, p₀, q₀, q₂]; norm_num
        · simp [hDist, q₀, q₂]
  -- Every point of the open box `(1.4, 1.6) × (-0.1, 0.1)` lies in both `convexHull ℝ C₁` and
  -- `convexHull ℝ C₂`.
  let U : Set (Fin 2 → ℝ) :=
    {x | 1.4 < x 0 ∧ x 0 < 1.6 ∧ -0.1 < x 1 ∧ x 1 < 0.1}
  have hUOpen : IsOpen U := by
    have h0 : Continuous (fun x : Fin 2 → ℝ ↦ x 0) := continuous_apply 0
    have h1 : Continuous (fun x : Fin 2 → ℝ ↦ x 1) := continuous_apply 1
    have hEq : U = ({x : Fin 2 → ℝ | 1.4 < x 0} ∩ {x : Fin 2 → ℝ | x 0 < 1.6}) ∩
        ({x : Fin 2 → ℝ | -0.1 < x 1} ∩ {x : Fin 2 → ℝ | x 1 < 0.1}) := by
      ext x
      simp [U, and_assoc]
    rw [hEq]
    exact ((isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const))
  have hUSub₁ : U ⊆ convexHull ℝ C₁ := by
    intro x ⟨hx0L, hx0U, hx1L, hx1U⟩
    let w₀ : ℝ := 1 - x 0 / 2
    let w₁ : ℝ := (x 0 + x 1) / 4
    let w₂ : ℝ := (x 0 - x 1) / 4
    have hw₀ : 0 ≤ w₀ := by dsimp [w₀]; linarith
    have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; linarith
    have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; linarith
    have hwSum : w₀ + (w₁ + w₂) = 1 := by dsimp [w₀, w₁, w₂]; ring
    have hp₀ : p₀ ∈ convexHull ℝ C₁ := subset_convexHull ℝ C₁ (by simp [C₁])
    have hp₁ : p₁ ∈ convexHull ℝ C₁ := subset_convexHull ℝ C₁ (by simp [C₁])
    have hp₂ : p₂ ∈ convexHull ℝ C₁ := subset_convexHull ℝ C₁ (by simp [C₁])
    have hPos : 0 < w₁ + w₂ := by dsimp [w₁, w₂]; linarith
    have hMid : (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂ ∈ convexHull ℝ C₁ :=
      convex_convexHull ℝ C₁ hp₁ hp₂ (div_nonneg hw₁ hPos.le) (div_nonneg hw₂ hPos.le) (by
        rw [← add_div, div_self hPos.ne'])
    have hComb := convex_convexHull ℝ C₁ hp₀ hMid hw₀ hPos.le hwSum
    have hEq : w₀ • p₀ + (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂) = x := by
      ext i
      fin_cases i
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p₀, p₁, p₂]
        have hne : w₁ + w₂ ≠ 0 := hPos.ne'
        field_simp [hne]
        dsimp [w₀, w₁, w₂]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p₀, p₁, p₂]
        have hne : w₁ + w₂ ≠ 0 := hPos.ne'
        field_simp [hne]
        dsimp [w₀, w₁, w₂]
        ring
    rwa [hEq] at hComb
  have hUSub₂ : U ⊆ convexHull ℝ C₂ := by
    intro x ⟨hx0L, hx0U, hx1L, hx1U⟩
    let w₀ : ℝ := x 0 - 1
    let w₁ : ℝ := (2 - x 0 + x 1) / 2
    let w₂ : ℝ := (2 - x 0 - x 1) / 2
    have hw₀ : 0 ≤ w₀ := by dsimp [w₀]; linarith
    have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; linarith
    have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; linarith
    have hwSum : w₀ + (w₁ + w₂) = 1 := by dsimp [w₀, w₁, w₂]; ring
    have hq₀ : q₀ ∈ convexHull ℝ C₂ := subset_convexHull ℝ C₂ (by simp [C₂])
    have hq₁ : q₁ ∈ convexHull ℝ C₂ := subset_convexHull ℝ C₂ (by simp [C₂])
    have hq₂ : q₂ ∈ convexHull ℝ C₂ := subset_convexHull ℝ C₂ (by simp [C₂])
    have hPos : 0 < w₁ + w₂ := by dsimp [w₁, w₂]; linarith
    have hMid : (w₁ / (w₁ + w₂)) • q₁ + (w₂ / (w₁ + w₂)) • q₂ ∈ convexHull ℝ C₂ :=
      convex_convexHull ℝ C₂ hq₁ hq₂ (div_nonneg hw₁ hPos.le) (div_nonneg hw₂ hPos.le) (by
        rw [← add_div, div_self hPos.ne'])
    have hComb := convex_convexHull ℝ C₂ hq₀ hMid hw₀ hPos.le hwSum
    have hEq : w₀ • q₀ + (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • q₁ + (w₂ / (w₁ + w₂)) • q₂) = x := by
      ext i
      fin_cases i
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q₀, q₁, q₂]
        have hne : w₁ + w₂ ≠ 0 := hPos.ne'
        field_simp [hne]
        dsimp [w₀, w₁, w₂]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q₀, q₁, q₂]
        have hne : w₁ + w₂ ≠ 0 := hPos.ne'
        field_simp [hne]
        dsimp [w₀, w₁, w₂]
        ring
    rwa [hEq] at hComb
  have hMidMem : (![1.5, 0] : Fin 2 → ℝ) ∈ U := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨I, G, V, C₁, C₂, ?_, hTess, by simp [V], by simp [V], hC₁NeC₂, ?_⟩
  · exact ((Set.finite_singleton p₂).insert p₁ |>.insert p₀).union
      ((Set.finite_singleton q₂).insert q₁ |>.insert q₀)
  · exact ⟨![1.5, 0],
      interior_maximal hUSub₁ hUOpen hMidMem,
      interior_maximal hUSub₂ hUOpen hMidMem⟩

end DisjointConvexHulls

/-! ### 3. Binary integer programming formulation of $\mathcal{T}$ and §5.1.1 reformulation -/

section TessellationMIP

variable {ι : Type*} [Fintype ι]

/-- Binary integer programming feasibility for the discrete tessellation set $\mathcal{T}$ of
Section 3 with `S` zones on a finite metric space `(ι, d)`.

Here `a i j ∈ {0, 1}` indicates that station `i` is assigned to the zone generated by `j`, and
`a j j = 1` indicates that `j` is chosen as a generator. Note that the zone-count constraint is
`∑ i : ι, a i i = S` (correcting the printed index `∑_{j ∈ I} a_{ii} = S` in Section 3,
Section 5.1.1, and Appendix B of `arXiv:2312.01489v1`). -/
def IsTessellationMatrix (d : ι → ι → ℝ) (S : ℕ) (a : ι → ι → ℝ) : Prop :=
  (∀ i j, a i j = 0 ∨ a i j = 1) ∧
    (∑ i : ι, a i i = (S : ℝ)) ∧
    (∀ i, ∑ j : ι, a i j = 1) ∧
    (∀ i j, a i j ≤ a j j) ∧
    (∀ i j₁ j₂, d i j₁ * a i j₁ ≤ d i j₂ * a j₂ j₂ + d i j₁ * (1 - a j₂ j₂))

lemma isTessellationMatrix_def (d : ι → ι → ℝ) (S : ℕ) (a : ι → ι → ℝ) :
    IsTessellationMatrix d S a =
      ((∀ i j, a i j = 0 ∨ a i j = 1) ∧
        (∑ i : ι, a i i = (S : ℝ)) ∧
        (∀ i, ∑ j : ι, a i j = 1) ∧
        (∀ i j, a i j ≤ a j j) ∧
        (∀ i j₁ j₂, d i j₁ * a i j₁ ≤ d i j₂ * a j₂ j₂ + d i j₁ * (1 - a j₂ j₂))) := rfl

@[simp, grind =]
lemma isTessellationMatrix_iff (d : ι → ι → ℝ) (S : ℕ) (a : ι → ι → ℝ) :
    IsTessellationMatrix d S a ↔
      (∀ i j, a i j = 0 ∨ a i j = 1) ∧
        (∑ i : ι, a i i = (S : ℝ)) ∧
        (∀ i, ∑ j : ι, a i j = 1) ∧
        (∀ i j, a i j ≤ a j j) ∧
        (∀ i j₁ j₂, d i j₁ * a i j₁ ≤ d i j₂ * a j₂ j₂ + d i j₁ * (1 - a j₂ j₂)) := Iff.rfl

/-- Reformulated binary integer programming characterization of $\mathcal{T}$ from Section 5.1.1
(`\label{sec:reformulation}`), replacing the distance-weighted constraint by the unweighted linear
inequality `a i j₁ ≤ 1 - a j₂ j₂` whenever `d i j₂ < d i j₁`. -/
def IsRefinedTessellationMatrix (d : ι → ι → ℝ) (S : ℕ) (a : ι → ι → ℝ) : Prop :=
  (∀ i j, a i j = 0 ∨ a i j = 1) ∧
    (∑ i : ι, a i i = (S : ℝ)) ∧
    (∀ i, ∑ j : ι, a i j = 1) ∧
    (∀ i j, a i j ≤ a j j) ∧
    (∀ i j₁ j₂, d i j₂ < d i j₁ → a i j₁ ≤ 1 - a j₂ j₂)

lemma isRefinedTessellationMatrix_def (d : ι → ι → ℝ) (S : ℕ) (a : ι → ι → ℝ) :
    IsRefinedTessellationMatrix d S a =
      ((∀ i j, a i j = 0 ∨ a i j = 1) ∧
        (∑ i : ι, a i i = (S : ℝ)) ∧
        (∀ i, ∑ j : ι, a i j = 1) ∧
        (∀ i j, a i j ≤ a j j) ∧
        (∀ i j₁ j₂, d i j₂ < d i j₁ → a i j₁ ≤ 1 - a j₂ j₂)) := rfl

@[simp, grind =]
lemma isRefinedTessellationMatrix_iff (d : ι → ι → ℝ) (S : ℕ) (a : ι → ι → ℝ) :
    IsRefinedTessellationMatrix d S a ↔
      (∀ i j, a i j = 0 ∨ a i j = 1) ∧
        (∑ i : ι, a i i = (S : ℝ)) ∧
        (∀ i, ∑ j : ι, a i j = 1) ∧
        (∀ i j, a i j ≤ a j j) ∧
        (∀ i j₁ j₂, d i j₂ < d i j₁ → a i j₁ ≤ 1 - a j₂ j₂) := Iff.rfl

/-- **Exact equivalence of the Section 3 and Section 5.1.1 formulations of $\mathcal{T}$**:
for any nonnegative dissimilarity `d : ι → ι → ℝ`, a binary matrix `a` satisfies
`IsTessellationMatrix d S a` if and only if it satisfies `IsRefinedTessellationMatrix d S a`.
Notice this proof does not divide by `d i j₁` and therefore avoids the division-by-zero edge case
at `d i j₁ = 0` in `\label{eq:transformed_constr}`. -/
theorem isTessellationMatrix_iff_isRefinedTessellationMatrix {d : ι → ι → ℝ}
    (hd : ∀ i j, 0 ≤ d i j) {S : ℕ} {a : ι → ι → ℝ} :
    IsTessellationMatrix d S a ↔ IsRefinedTessellationMatrix d S a := by
  constructor
  · rintro ⟨hBin, hCard, hRow, hGen, hDist⟩
    refine ⟨hBin, hCard, hRow, hGen, fun i j₁ j₂ hlt ↦ ?_⟩
    have hIneq := hDist i j₁ j₂
    rcases hBin i j₁ with h1 | h1 <;> rcases hBin j₂ j₂ with h2 | h2
    · rw [h1, h2]; norm_num
    · rw [h1, h2]; norm_num
    · rw [h1, h2]; norm_num
    · rw [h1, h2] at hIneq
      linarith
  · rintro ⟨hBin, hCard, hRow, hGen, hRef⟩
    refine ⟨hBin, hCard, hRow, hGen, fun i j₁ j₂ ↦ ?_⟩
    rcases hBin i j₁ with h1 | h1 <;> rcases hBin j₂ j₂ with h2 | h2
    · rw [h1, h2]; nlinarith [hd i j₁]
    · rw [h1, h2]; nlinarith [hd i j₂]
    · rw [h1, h2]; ring_nf; exact le_rfl
    · by_cases hlt : d i j₂ < d i j₁
      · have hFalse := hRef i j₁ j₂ hlt
        rw [h1, h2] at hFalse
        linarith
      · rw [h1, h2]; linarith

/-- Helper: in any feasible tessellation matrix, every station `i` has a unique assigned generator
`j` with `a i j = 1`. -/
theorem IsTessellationMatrix.exists_unique_assigned {d : ι → ι → ℝ} {S : ℕ} {a : ι → ι → ℝ}
    (ha : IsTessellationMatrix d S a) (i : ι) :
    ∃! j : ι, a i j = 1 := by
  have hNonneg : ∀ j : ι, 0 ≤ a i j := fun j ↦ by
    rcases ha.1 i j with h0 | h1 <;> linarith
  have hExists : ∃ j : ι, a i j = 1 := by
    by_contra hNone
    push Not at hNone
    have hAllZero : ∀ j : ι, a i j = 0 := fun j ↦ by
      rcases ha.1 i j with h0 | h1
      · exact h0
      · exact (hNone j h1).elim
    have hSum : ∑ j : ι, a i j = 0 := Finset.sum_eq_zero fun j _ ↦ hAllZero j
    linarith [ha.2.2.1 i]
  rcases hExists with ⟨j, hj⟩
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  classical
  have hPair : a i j' + a i j ≤ ∑ k : ι, a i k := by
    have hSub : ({j', j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hLe := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun k _ _ ↦ hNonneg k)
    rwa [Finset.sum_pair hne] at hLe
  linarith [ha.2.2.1 i]

/-- If `a` is a feasible tessellation matrix and `d j j = 0` with `d j k > 0` for `k ≠ j` (i.e. a
metric), then every chosen generator `j` (`a j j = 1`) is assigned to itself (`a j j = 1`), and
no other generator `k ≠ j` has `a j k = 1`. Even without strict positivity, `a j j = 1` already
forces `a j k = 0` for all `k ≠ j` because `∑_k a j k = 1` and `a j k ≥ 0`. -/
theorem IsTessellationMatrix.eq_zero_of_ne_of_eq_one {d : ι → ι → ℝ} {S : ℕ} {a : ι → ι → ℝ}
    (ha : IsTessellationMatrix d S a) {i j k : ι} (hij : a i j = 1) (hne : k ≠ j) :
    a i k = 0 := by
  rcases ha.1 i k with h0 | h1
  · exact h0
  · exfalso
    rcases ha.exists_unique_assigned i with ⟨j₀, _, huniq⟩
    exact hne ((huniq k h1).trans (huniq j hij).symm)

end TessellationMIP

section TessellationSets

variable {ι : Type*}

/-- The generator set $\mathcal{G}(a) = \{i \in \iota : a_{ii} = 1\}$ extracted from `a`. -/
def tessellationGenerators (a : ι → ι → ℝ) : Set ι :=
  {i : ι | a i i = 1}

lemma tessellationGenerators_def (a : ι → ι → ℝ) :
    tessellationGenerators a = {i : ι | a i i = 1} := rfl

@[simp, grind =]
lemma mem_tessellationGenerators_iff (a : ι → ι → ℝ) (i : ι) :
    i ∈ tessellationGenerators a ↔ a i i = 1 := Iff.rfl

/-- The zone (cell) $\mathcal{V}_g(a) = \{i \in \iota : a_{ig} = 1\}$ generated by `g`.
Since `a g g = 1` for every generator `g ∈ tessellationGenerators a`, `{i | a i g = 1}` already
contains `g`. -/
def tessellationCell (a : ι → ι → ℝ) (g : ι) : Set ι :=
  {i : ι | a i g = 1}

lemma tessellationCell_def (a : ι → ι → ℝ) (g : ι) :
    tessellationCell a g = {i : ι | a i g = 1} := rfl

@[simp, grind =]
lemma mem_tessellationCell_iff (a : ι → ι → ℝ) (g i : ι) :
    i ∈ tessellationCell a g ↔ a i g = 1 := Iff.rfl

/-- The partition $\mathcal{V}(\mathcal{G}(a)) = \{\mathcal{V}_g(a) : g \in \mathcal{G}(a)\}$
induced by a matrix `a`. -/
def tessellationPartition (a : ι → ι → ℝ) : Set (Set ι) :=
  tessellationCell a '' tessellationGenerators a

lemma tessellationPartition_def (a : ι → ι → ℝ) :
    tessellationPartition a = tessellationCell a '' tessellationGenerators a := rfl

@[simp, grind =]
lemma mem_tessellationPartition_iff (a : ι → ι → ℝ) (C : Set ι) :
    C ∈ tessellationPartition a ↔ ∃ g ∈ tessellationGenerators a, tessellationCell a g = C :=
  Iff.rfl

end TessellationSets

section TessellationBridge

variable {ι : Type*} [Fintype ι]

/-- The number of generators in `tessellationGenerators a` equals `S`. -/
theorem IsTessellationMatrix.ncard_generators_eq {d : ι → ι → ℝ} {S : ℕ} {a : ι → ι → ℝ}
    (ha : IsTessellationMatrix d S a) :
    (tessellationGenerators a).ncard = S := by
  classical
  have hSetEq : tessellationGenerators a =
      ((Finset.univ.filter fun i : ι ↦ a i i = 1) : Set ι) := by
    ext i
    simp
  have hFin : (tessellationGenerators a).ncard =
      (Finset.univ.filter fun i : ι ↦ a i i = 1).card := by
    rw [hSetEq, Set.ncard_coe_finset]
  rw [hFin]
  have hCast : ((Finset.univ.filter fun i : ι ↦ a i i = 1).card : ℝ) = (S : ℝ) := by
    rw [← ha.2.1, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases ha.1 i i with h0 | h1
    · simp [h0]
    · simp [h1]
  exact Nat.cast_injective hCast

/-- **Soundness of the MIP formulation of $\mathcal{T}$ (Section 3)**:
for any finite metric space `ι` and any feasible `a` satisfying `IsTessellationMatrix dist S a`,
the induced collection `tessellationPartition a` is a discrete tessellation of `Set.univ` with
generator set `tessellationGenerators a` of cardinality `S`. -/
theorem isDiscreteTessellation_tessellationPartition [PseudoMetricSpace ι] {S : ℕ}
    {a : ι → ι → ℝ} (ha : IsTessellationMatrix (fun i j : ι ↦ dist i j) S a) :
    IsDiscreteTessellation (Set.univ : Set ι) (tessellationGenerators a)
      (tessellationPartition a) := by
  refine ⟨Set.subset_univ _, fun _ _ ↦ Set.subset_univ _, ?_, ?_, ?_, ?_⟩
  · rintro C₁ ⟨g₁, hg₁, rfl⟩ C₂ ⟨g₂, hg₂, rfl⟩ hne
    change Disjoint (tessellationCell a g₁) (tessellationCell a g₂)
    rw [Set.disjoint_left]
    intro i hi₁ hi₂
    have hgEq : g₁ = g₂ := by
      rcases ha.exists_unique_assigned i with ⟨g₀, _, huniq⟩
      exact (huniq g₁ hi₁).trans (huniq g₂ hi₂).symm
    exact hne (by rw [hgEq])
  · ext i
    simp only [Set.mem_sUnion, mem_tessellationPartition_iff, mem_tessellationGenerators_iff,
      Set.mem_univ, iff_true]
    rcases ha.exists_unique_assigned i with ⟨g, hig, _⟩
    have hgg : a g g = 1 := by
      have hLe : a i g ≤ a g g := ha.2.2.2.1 i g
      rcases ha.1 g g with h0 | h1
      · linarith
      · exact h1
    exact ⟨tessellationCell a g, ⟨g, hgg, rfl⟩, hig⟩
  · rintro C ⟨g, hg, rfl⟩
    refine ⟨g, ⟨hg, hg⟩, ?_⟩
    rintro g' ⟨hg'Cell, hg'Gen⟩
    by_contra hne
    have hZero : a g' g = 0 := ha.eq_zero_of_ne_of_eq_one hg'Gen (Ne.symm hne)
    rw [mem_tessellationCell_iff] at hg'Cell
    linarith
  · rintro C ⟨g, hg, rfl⟩ c ⟨hcCell, hcGen⟩ v hv k hk
    have hcg : c = g := by
      by_contra hne
      have hZero : a c g = 0 := ha.eq_zero_of_ne_of_eq_one hcGen (Ne.symm hne)
      rw [mem_tessellationCell_iff] at hcCell
      linarith
    subst hcg
    have hIneq := ha.2.2.2.2 v c k
    rw [mem_tessellationCell_iff] at hv
    rw [mem_tessellationGenerators_iff] at hk
    rw [hv, hk] at hIneq
    linarith

/-- **Completeness of the MIP formulation of $\mathcal{T}$ (Section 3)**:
every discrete tessellation `V` of `Set.univ : Set ι` with `S` generators (`G.ncard = S`) arises
from a feasible binary matrix `a` satisfying `IsTessellationMatrix dist S a`, with
`tessellationGenerators a = G` and `tessellationPartition a = V`. -/
theorem exists_isTessellationMatrix_of_isDiscreteTessellation [PseudoMetricSpace ι]
    {G : Set ι} {V : Set (Set ι)} {S : ℕ}
    (hV : IsDiscreteTessellation (Set.univ : Set ι) G V) (hCard : G.ncard = S) :
    ∃ a : ι → ι → ℝ,
      IsTessellationMatrix (fun i j : ι ↦ dist i j) S a ∧
      tessellationGenerators a = G ∧
      tessellationPartition a = V := by
  classical
  let a : ι → ι → ℝ := fun i j ↦
    if ∃ C ∈ V, i ∈ C ∧ j ∈ C ∩ G then 1 else 0
  have haBin : ∀ i j, a i j = 0 ∨ a i j = 1 := fun i j ↦ by
    dsimp [a]; split_ifs <;> simp
  have haDiag : ∀ i, a i i = 1 ↔ i ∈ G := fun i ↦ by
    dsimp [a]
    split_ifs with h
    · simp only [true_iff]
      rcases h with ⟨_, _, _, _, hiG⟩
      exact hiG
    · simp only [zero_ne_one, false_iff]
      intro hiG
      rcases hV.exists_unique_cell_of_generator hiG with ⟨C, ⟨hCV, hiC⟩, _⟩
      exact h ⟨C, hCV, hiC, hiC, hiG⟩
  have haGenEq : tessellationGenerators a = G := by
    ext i; exact haDiag i
  have haDiagSum : ∑ i : ι, a i i = (S : ℝ) := by
    have hEq : ∑ i : ι, a i i =
        ((Finset.univ.filter fun i : ι ↦ i ∈ G).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hiG : i ∈ G
      · rw [ite_eq_left hiG, (haDiag i).mpr hiG]; simp
      · rw [ite_eq_right hiG]
        rcases haBin i i with h0 | h1
        · exact h0
        · exact (hiG ((haDiag i).mp h1)).elim
    rw [hEq, ← hCard]
    congr 1
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    congr 1
    ext i
    simp
  have haRow : ∀ i, ∑ j : ι, a i j = 1 := fun i ↦ by
    rcases hV.exists_unique_cell (Set.mem_univ i) with ⟨C, ⟨hCV, hiC⟩, hUniqC⟩
    rcases hV.2.2.2.2.1 C hCV with ⟨c, ⟨hcC, hcG⟩, hUniqG⟩
    have hcOne : a i c = 1 := ite_eq_left ⟨C, hCV, hiC, hcC, hcG⟩
    have hOthers : ∀ j : ι, j ≠ c → a i j = 0 := fun j hne ↦ by
      refine ite_eq_right ?_
      rintro ⟨C', hC'V, hiC', hjC', hjG⟩
      have hCEq : C' = C := hUniqC C' ⟨hC'V, hiC'⟩
      subst hCEq
      exact hne (hUniqG j ⟨hjC', hjG⟩)
    rw [Finset.sum_eq_single c (fun j _ hne ↦ hOthers j hne) (fun h ↦ (h (Finset.mem_univ c)).elim),
      hcOne]
  have haLeGen : ∀ i j, a i j ≤ a j j := fun i j ↦ by
    rcases haBin i j with h0 | h1
    · rw [h0]; rcases haBin j j with h | h <;> linarith
    · have hjG : j ∈ G := by
        dsimp [a] at h1
        split_ifs at h1 with h
        · rcases h with ⟨_, _, _, _, hjG⟩; exact hjG
        · norm_num at h1
      rw [h1, (haDiag j).mpr hjG]
  have haDist : ∀ i j₁ j₂,
      dist i j₁ * a i j₁ ≤ dist i j₂ * a j₂ j₂ + dist i j₁ * (1 - a j₂ j₂) := by
    intro i j₁ j₂
    rcases haBin i j₁ with h1 | h1 <;> rcases haBin j₂ j₂ with h2 | h2
    · rw [h1, h2]; nlinarith [dist_nonneg (x := i) (y := j₁)]
    · rw [h1, h2]; nlinarith [dist_nonneg (x := i) (y := j₂)]
    · rw [h1, h2]; ring_nf; exact le_rfl
    · have hj₂G : j₂ ∈ G := (haDiag j₂).mp h2
      have hCell : ∃ C ∈ V, i ∈ C ∧ j₁ ∈ C ∩ G := by
        dsimp [a] at h1
        split_ifs at h1 with h
        · exact h
        · norm_num at h1
      rcases hCell with ⟨C, hCV, hiC, hj₁CG⟩
      have hLe := hV.2.2.2.2.2 C hCV j₁ hj₁CG i hiC j₂ hj₂G
      rw [h1, h2]
      linarith
  have haPartEq : tessellationPartition a = V := by
    ext C
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hgG : g ∈ G := (haDiag g).mp hg
      rcases hV.exists_unique_cell_of_generator hgG with ⟨C₀, ⟨hC₀V, hgC₀⟩, hUniqC₀⟩
      have hEq : tessellationCell a g = C₀ := by
        ext i
        rw [mem_tessellationCell_iff]
        constructor
        · intro hig
          dsimp [a] at hig
          split_ifs at hig with h
          · rcases h with ⟨C', hC'V, hiC', hgC', _⟩
            have hC'Eq : C' = C₀ := hUniqC₀ C' ⟨hC'V, hgC'⟩
            exact hC'Eq ▸ hiC'
          · norm_num at hig
        · intro hiC₀
          exact ite_eq_left ⟨C₀, hC₀V, hiC₀, hgC₀, hgG⟩
      rwa [hEq]
    · intro hCV
      rcases hV.2.2.2.2.1 C hCV with ⟨g, ⟨hgC, hgG⟩, _⟩
      refine ⟨g, (haDiag g).mpr hgG, ?_⟩
      ext i
      rw [mem_tessellationCell_iff]
      constructor
      · intro hig
        dsimp [a] at hig
        split_ifs at hig with h
        · rcases h with ⟨C', hC'V, hiC', hgC', _⟩
          have hCEq : C' = C := by
            rcases hV.exists_unique_cell_of_generator hgG with ⟨C₀, _, hUniq⟩
            exact (hUniq C' ⟨hC'V, hgC'⟩).trans (hUniq C ⟨hCV, hgC⟩).symm
          exact hCEq ▸ hiC'
        · norm_num at hig
      · intro hiC
        exact ite_eq_left ⟨C, hCV, hiC, hgC, hgG⟩
  exact ⟨a, ⟨haBin, haDiagSum, haRow, haLeGen, haDist⟩, haGenEq, haPartEq⟩

end TessellationBridge

/-! ### 4. Furthest-station valid inequalities (Section 5.1.2, `\label{eq:vi:furthestzones}`) -/

section FurthestValidInequalities

variable {ι : Type*} [Fintype ι]

/-- The finset of stations `k` strictly closer to `j` than `i` is: `{k : d j k < d j i}`. -/
noncomputable def strictlyCloserStations (d : ι → ι → ℝ) (j i : ι) : Finset ι :=
  Finset.univ.filter fun k ↦ d j k < d j i

lemma strictlyCloserStations_def (d : ι → ι → ℝ) (j i : ι) :
    strictlyCloserStations d j i = Finset.univ.filter fun k ↦ d j k < d j i := rfl

@[simp, grind =]
lemma mem_strictlyCloserStations_iff (d : ι → ι → ℝ) (j i k : ι) :
    k ∈ strictlyCloserStations d j i ↔ d j k < d j i := by
  simp [strictlyCloserStations]

/-- The set of stations `j` for which at least `|ι| - S + 1` stations `k` are strictly closer to
`j` than `i` is (`d j k < d j i`). This is a repaired form of the set $\mathcal{J}_i$ in
Section 5.1.2 (Eq. (7)): rather than taking the `S - 1` stations furthest from `i` (which
compares distances from `i`), it counts stations strictly closer to `j` than `i` is, ensuring by
pigeonhole that at least one chosen generator is strictly closer to `j` than `i` is. -/
noncomputable def furthestStations (d : ι → ι → ℝ) (S : ℕ) (i : ι) : Finset ι :=
  Finset.univ.filter fun j ↦ Fintype.card ι - S + 1 ≤ (strictlyCloserStations d j i).card

lemma furthestStations_def (d : ι → ι → ℝ) (S : ℕ) (i : ι) :
    furthestStations d S i =
      Finset.univ.filter fun j ↦ Fintype.card ι - S + 1 ≤ (strictlyCloserStations d j i).card := rfl

@[simp, grind =]
lemma mem_furthestStations_iff (d : ι → ι → ℝ) (S : ℕ) (i j : ι) :
    j ∈ furthestStations d S i ↔ Fintype.card ι - S + 1 ≤ (strictlyCloserStations d j i).card := by
  simp [furthestStations]

/-- **Valid inequality `\label{eq:vi:furthestzones}` (repaired with strict distance count)**:
if `a` is a feasible tessellation matrix with `S ≤ Fintype.card ι` and `j ∈ furthestStations d S i`
(meaning at least `|ι| - S + 1` stations are strictly closer to `j` than `i`), then by pigeonhole
at least one of those strictly closer stations must be a chosen generator (`a k k = 1`), forcing
`a j i = 0`. Consequently `∑ j ∈ furthestStations d S i, a j i = 0`. -/
theorem eq_zero_of_mem_furthestStations {d : ι → ι → ℝ} (hd : ∀ u v, 0 ≤ d u v) {S : ℕ}
    {a : ι → ι → ℝ} (ha : IsTessellationMatrix d S a) (hS : S ≤ Fintype.card ι)
    {i j : ι} (hj : j ∈ furthestStations d S i) :
    a j i = 0 := by
  classical
  have haRef := (isTessellationMatrix_iff_isRefinedTessellationMatrix hd).mp ha
  let Gfin : Finset ι := Finset.univ.filter fun k ↦ a k k = 1
  have hGCard : Gfin.card = S := by
    have hN : (tessellationGenerators a).ncard = S := ha.ncard_generators_eq
    have hEq : (Gfin : Set ι) = tessellationGenerators a := by
      ext k; simp [Gfin]
    rwa [← hEq, Set.ncard_coe_finset] at hN
  have hInterNonempty : (strictlyCloserStations d j i ∩ Gfin).Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hDisj : Disjoint (strictlyCloserStations d j i) Gfin :=
      Finset.disjoint_iff_inter_eq_empty.mpr hEmpty
    have hCardSum : (strictlyCloserStations d j i).card + Gfin.card ≤ Fintype.card ι := by
      rw [← Finset.card_union_of_disjoint hDisj]
      exact Finset.card_le_univ _
    have hBound : Fintype.card ι - S + 1 ≤ (strictlyCloserStations d j i).card :=
      (mem_furthestStations_iff d S i j).mp hj
    omega
  rcases hInterNonempty with ⟨k, hk⟩
  rw [Finset.mem_inter, mem_strictlyCloserStations_iff] at hk
  have hkk : a k k = 1 := (Finset.mem_filter.mp hk.2).2
  have hLe : a j i ≤ 1 - a k k := haRef.2.2.2.2 j i k hk.1
  rcases ha.1 j i with h0 | h1
  · exact h0
  · linarith

/-- **Sum form of valid inequality `\label{eq:vi:furthestzones}`**:
`∑ j ∈ furthestStations d S i, a j i = 0` for every station `i` and every feasible tessellation
matrix `a` with `S ≤ Fintype.card ι`. -/
theorem sum_furthestStations_eq_zero_of_isTessellationMatrix {d : ι → ι → ℝ}
    (hd : ∀ u v, 0 ≤ d u v) {S : ℕ} {a : ι → ι → ℝ} (ha : IsTessellationMatrix d S a)
    (hS : S ≤ Fintype.card ι) (i : ι) :
    ∑ j ∈ furthestStations d S i, a j i = 0 :=
  Finset.sum_eq_zero fun _ hj ↦ eq_zero_of_mem_furthestStations hd ha hS hj

/-- **Sharpness counterexample for `\label{eq:vi:furthestzones}` under distance ties**:
on an equilateral triangle of 3 stations (`Fin 3`) with unit pairwise distances and `S = 2` zones,
every order-statistic set $\mathcal{J}_0$ of size $S - 1 = 1$ (selecting one of the two stations
different from $0$) contains a station $j \ne 0$ that can legally be assigned to generator $0$
(`a j 0 = 1`), so $\sum_{j \in \mathcal{J}_0} a_{j0} = 1 \neq 0$. Thus the valid inequality
`\label{eq:vi:furthestzones}` as stated with weak order statistics $d(i, j^{(1)}_i) \le \cdots$
fails when distances tie. -/
theorem exists_furthestValidIneq_false_with_ties :
    let d : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u = v then 0 else 1
    ∀ j : Fin 3, j ≠ 0 →
      ∃ a : Fin 3 → Fin 3 → ℝ,
        IsTessellationMatrix d 2 a ∧ a j 0 = 1 := by
  intro d j hj
  have hkEx : ∃ k : Fin 3, k ≠ 0 ∧ k ≠ j := by
    fin_cases j
    · exact (hj rfl).elim
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  rcases hkEx with ⟨k, hk0, hkj⟩
  let a : Fin 3 → Fin 3 → ℝ := fun u v ↦
    if (u = 0 ∧ v = 0) ∨ (u = j ∧ v = 0) ∨ (u = k ∧ v = k) then 1 else 0
  have hd : ∀ u v, 0 ≤ d u v := fun u v ↦ by dsimp [d]; split_ifs <;> norm_num
  have haRef : IsRefinedTessellationMatrix d 2 a := by
    refine ⟨fun u v ↦ by dsimp [a]; split_ifs <;> simp, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      fin_cases j <;> fin_cases k <;> simp_all [a] <;> norm_num
    · intro u
      rw [Fin.sum_univ_three]
      fin_cases j <;> fin_cases k <;> fin_cases u <;> simp_all [a]
    · intro u v
      fin_cases j <;> fin_cases k <;> fin_cases u <;> fin_cases v <;> simp_all [a]
    · intro u v₁ v₂ hlt
      fin_cases j <;> fin_cases k <;> fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;>
        simp_all [a, d]
      all_goals norm_num at hlt
  exact ⟨a, (isTessellationMatrix_iff_isRefinedTessellationMatrix hd).mpr haRef, by simp [a]⟩

end FurthestValidInequalities

/-! ### 5. Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness for `IsTessellationMatrix` and `IsRefinedTessellationMatrix` on 3
collinear Euclidean stations `0, 1, 4 ∈ ℝ` with `S = 2` zones (generators `0` and `4`, with `1`
assigned to `0`). -/
theorem exists_nontrivial_isTessellationMatrix :
    let pts : Fin 3 → ℝ := ![0, 1, 4]
    let d : Fin 3 → Fin 3 → ℝ := fun i j ↦ |pts i - pts j|
    ∃ a : Fin 3 → Fin 3 → ℝ,
      IsTessellationMatrix d 2 a ∧
      IsRefinedTessellationMatrix d 2 a ∧
      a 0 0 = 1 ∧ a 1 0 = 1 ∧ a 2 2 = 1 ∧
      2 ∈ furthestStations d 2 0 ∧
      a 2 0 = 0 := by
  intro pts d
  let a : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0
  have hd : ∀ i j, 0 ≤ d i j := fun i j ↦ abs_nonneg _
  have haRef : IsRefinedTessellationMatrix d 2 a := by
    refine ⟨fun i j ↦ by dsimp [a]; split_ifs <;> simp, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_three]; norm_num [a]
    · intro i; fin_cases i <;> (rw [Fin.sum_univ_three]; norm_num [a])
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [a]
    · intro i j₁ j₂ hlt
      fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
        (simp only [d, pts] at hlt; norm_num at hlt)
      all_goals norm_num [a]
  have ha : IsTessellationMatrix d 2 a :=
    (isTessellationMatrix_iff_isRefinedTessellationMatrix hd).mpr haRef
  have h2Furth : (2 : Fin 3) ∈ furthestStations d 2 0 := by
    rw [mem_furthestStations_iff]
    have hCard : (strictlyCloserStations d 2 0).card = 2 := by
      have hEq : strictlyCloserStations d 2 0 = {1, 2} := by
        ext k
        fin_cases k <;> simp [strictlyCloserStations, d, pts]; norm_num
      rw [hEq]
      decide
    simp [hCard]
  exact ⟨a, ha, haRef, by norm_num [a], by norm_num [a], by norm_num [a], h2Furth,
    eq_zero_of_mem_furthestStations hd ha (by decide) h2Furth⟩

/-- Non-vacuity witness for `disjoint_interior_convexHull_of_isDiscreteTessellation` in
`EuclideanSpace ℝ (Fin 2)`: four stations at `(0, 0), (1, 1), (4, 0), (4, 2)` partitioned into
two Euclidean Voronoi cells around `(0, 0)` and `(4, 0)` satisfy `IsDiscreteTessellation` and
have disjoint convex-hull interiors. -/
theorem exists_nontrivial_disjoint_interior_convexHull :
    ∃ (I G : Set (EuclideanSpace ℝ (Fin 2))) (V : Set (Set (EuclideanSpace ℝ (Fin 2))))
      (C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))),
      I.Finite ∧ IsDiscreteTessellation I G V ∧ C₁ ∈ V ∧ C₂ ∈ V ∧ C₁ ≠ C₂ ∧
      interior (convexHull ℝ C₁) ∩ interior (convexHull ℝ C₂) = ∅ := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 2]
  let C₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁}
  let C₂ : Set (EuclideanSpace ℝ (Fin 2)) := {q₀, q₁}
  let G : Set (EuclideanSpace ℝ (Fin 2)) := {p₀, q₀}
  let I : Set (EuclideanSpace ℝ (Fin 2)) := C₁ ∪ C₂
  let V : Set (Set (EuclideanSpace ℝ (Fin 2))) := {C₁, C₂}
  have hp₁p₀ : dist p₁ p₀ = Real.sqrt 2 := by
    rw [EuclideanSpace.dist_eq]
    simp [p₁, p₀]
    norm_num
  have hp₁q₀ : dist p₁ q₀ = Real.sqrt 10 := by
    rw [EuclideanSpace.dist_eq]
    simp [p₁, q₀, Real.dist_eq]
    norm_num
  have hq₁q₀ : dist q₁ q₀ = 2 := by
    rw [EuclideanSpace.dist_eq]
    simp [q₁, q₀]
  have hq₁p₀ : dist q₁ p₀ = Real.sqrt 20 := by
    rw [EuclideanSpace.dist_eq]
    simp [q₁, p₀]
    norm_num
  have hDisj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h0 : x 0 = 0 ∨ x 0 = 1 := by
      rcases hx₁ with rfl | rfl <;> simp [p₀, p₁]
    have h4 : x 0 = 4 := by
      rcases hx₂ with rfl | rfl <;> simp [q₀, q₁]
    rcases h0 with h0 | h0 <;> linarith
  have hNe : C₁ ≠ C₂ := fun hEq ↦
    Set.disjoint_left.mp hDisj (Set.mem_insert p₀ _) (hEq ▸ Set.mem_insert p₀ _)
  have hTess : IsDiscreteTessellation I G V := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x (rfl | rfl)
      · exact Or.inl (by simp [C₁])
      · exact Or.inr (by simp [C₂])
    · rintro C (rfl | rfl)
      · exact Set.subset_union_left
      · exact Set.subset_union_right
    · intro A hA B hB hne
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact (hne rfl).elim
      · exact hDisj
      · exact hDisj.symm
      · exact (hne rfl).elim
    · simp [V, I]
    · rintro C (rfl | rfl)
      · refine ⟨p₀, ⟨by simp [C₁], by simp [G]⟩, ?_⟩
        rintro x ⟨hxC, rfl | rfl⟩
        · rfl
        · exfalso; exact Set.disjoint_left.mp hDisj hxC (by simp [C₂])
      · refine ⟨q₀, ⟨by simp [C₂], by simp [G]⟩, ?_⟩
        rintro x ⟨hxC, rfl | rfl⟩
        · exfalso; exact Set.disjoint_left.mp hDisj (by simp [C₁]) hxC
        · rfl
    · rintro C (rfl | rfl) c ⟨hcC, hcG⟩ v hvC k hkG
      · have hcp : c = p₀ := by
          rcases hcG with rfl | rfl
          · rfl
          · exfalso; exact Set.disjoint_left.mp hDisj hcC (by simp [C₂])
        subst hcp
        rcases hvC with rfl | rfl <;> rcases hkG with rfl | rfl
        · exact le_rfl
        · rw [dist_self]; exact dist_nonneg
        · exact le_rfl
        · rw [hp₁p₀, hp₁q₀]
          exact Real.sqrt_le_sqrt (by norm_num)
      · have hcq : c = q₀ := by
          rcases hcG with rfl | rfl
          · exfalso; exact Set.disjoint_left.mp hDisj (by simp [C₁]) hcC
          · rfl
        subst hcq
        rcases hvC with rfl | rfl <;> rcases hkG with rfl | rfl
        · rw [dist_self]; exact dist_nonneg
        · exact le_rfl
        · rw [hq₁q₀, hq₁p₀]
          calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt 20 := Real.sqrt_le_sqrt (by norm_num)
        · exact le_rfl
  exact ⟨I, G, V, C₁, C₂,
    ((Set.finite_singleton p₁).insert p₀).union ((Set.finite_singleton q₁).insert q₀),
    hTess, by simp [V], by simp [V], hNe,
    disjoint_interior_convexHull_of_isDiscreteTessellation hTess
      (by simp [V]) (by simp [V]) hNe⟩

end Witnesses

end Papers.arxiv_2312_01489
