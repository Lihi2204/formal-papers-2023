module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Anghelina, Radu Miculescu, María
   Antonia Navascués, "On the range of fractal interpolation functions", arXiv:2311.09515,
   https://arxiv.org/abs/2311.09515v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2311_09515.Framework

/-!
# Rhombus Coverings and Range Enclosures for Affine Fractal Interpolation Functions

Formalizes Theorem 3.1, Theorem 3.2, and Corollary 3.1
of Bogdan Anghelina, Radu Miculescu, and María Antonia Navascués, *On the range of fractal
interpolation functions* (`arXiv:2311.09515`):
1. **Theorem 3.1**: `graphAffineFIF_subset_graphCovering` proving that for any
   relabeling $\sigma$ sorting $s_{\sigma(0)} \le \dots \le s_{\sigma(m+1)}$, the graph $G_f$ of
   the affine fractal interpolation function $f$ is contained in the finite rhombus covering
   $\mathcal{C}_\mathcal{S}$.
2. **Theorem 3.2**: `image_affineFIF_subset_Icc` proving
   $\mathrm{Im}(f) \subseteq [A, B]$.
3. **Corollary 3.1**: `graphAffineFIF_subset_Icc_prod` proving $G_f \subseteq [a, b] \times [A, B]$.

## Main declarations

- `Papers.arxiv_2311_09515.branchLip`,
  `Papers.arxiv_2311_09515.exists_branchLip_sorting_perm`,
  `Papers.arxiv_2311_09515.fixedPointDiameter`,
  `Papers.arxiv_2311_09515.rhombusRadius`,
  `Papers.arxiv_2311_09515.graphCovering`,
  `Papers.arxiv_2311_09515.graphAffineFIF_subset_graphCovering`.
- `Papers.arxiv_2311_09515.rangeLowerBound`,
  `Papers.arxiv_2311_09515.rangeUpperBound`,
  `Papers.arxiv_2311_09515.image_affineFIF_subset_Icc`,
  `Papers.arxiv_2311_09515.graphAffineFIF_subset_Icc_prod`.

## Source correspondence

- `On_the_range_of_fractal_interpolation_functions.tex`:
  - Theorem 3.1: `branchLip`, `fixedPointDiameter`, `rhombusRadius`,
    `graphCovering`, `graphAffineFIF_subset_graphCovering`
  - Theorem 3.2: `rangeLowerBound`, `rangeUpperBound`,
    `image_affineFIF_subset_Icc`
  - Corollary 3.1: `graphAffineFIF_subset_Icc_prod`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09515

section RhombusCoveringTheorem

open Set Metric
open scoped NNReal

variable {m : ℕ}

/-- Branch Lipschitz constant $s_k = \max\{d_k, a_k + \theta |c_k|\}$ of $f_k$ with respect to
$\rho$. -/
@[expose] noncomputable def branchLip (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (k : Fin (m + 2)) : ℝ :=
  max (d k) (coeffA x k + weightTheta x y d * |coeffC x y d k|)

/-- Agreement of `branchLip x y d k` with `lipConst (weightedAffineMap x y d k)`. -/
lemma branchLip_eq_lipConst_weightedAffineMap {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (k : Fin (m + 2)) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    branchLip x y d k = lipConst (weightedAffineMap x y d k) :=
  (lipConst_weightedAffineMap hx y hd_nonneg k).symm

/-- Nonnegativity $0 \le s_k$. -/
lemma branchLip_nonneg {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (x y : Fin (m + 3) → ℝ) (k : Fin (m + 2)) :
    0 ≤ branchLip x y d k :=
  (hd_nonneg k).trans (le_max_left _ _)

/-- Strict contractivity $s_k < 1$. -/
lemma branchLip_lt_one {x : Fin (m + 3) → ℝ} (hx : StrictMono x) (y : Fin (m + 3) → ℝ)
    {d : Fin (m + 2) → ℝ} (hd_lt : ∀ k, d k < 1) (k : Fin (m + 2)) :
    branchLip x y d k < 1 :=
  max_lt (hd_lt k) (coeffA_add_weightTheta_mul_abs_coeffC_lt_one hx y d k)

/-- Existence of a permutation $\sigma$ sorting the branch Lipschitz constants $s_k$. -/
theorem exists_branchLip_sorting_perm (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ) :
    ∃ σ : Fin (m + 2) ≃ Fin (m + 2), Monotone (branchLip x y d ∘ σ) :=
  ⟨Tuple.sort (branchLip x y d), Tuple.monotone_sort (branchLip x y d)⟩

/-- Fixed-point diameter
$M = \max_{i, j \in \mathrm{Fin}\,(m+2)} \rho(\gamma_i, \gamma_j)$ in Theorem 3.1. -/
@[expose] noncomputable def fixedPointDiameter (x y : Fin (m + 3) → ℝ)
    (d : Fin (m + 2) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin (m + 2) × Fin (m + 2) ↦
    weightedRho (weightTheta x y d) (fixedPoint x y d p.1) (fixedPoint x y d p.2)

/-- Agreement of `fixedPointDiameter x y d` with `Dynamics.fixedPointMaxDist` after any
permutation $\sigma$ of the branch fixed points. -/
lemma fixedPointDiameter_eq_fixedPointMaxDist {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ) (σ : Fin (m + 2) ≃ Fin (m + 2)) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    fixedPointDiameter x y d =
      Dynamics.fixedPointMaxDist
        (fun k : Fin (m + 2) ↦
          (Dynamics.WeightedSkewProd.ofProd (fixedPoint x y d (σ k)) :
            WeightedPlane (weightTheta x y d))) := by
  dsimp only
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  rw [fixedPointDiameter, Dynamics.fixedPointMaxDist_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    rintro ⟨i, j⟩ _
    have hd : weightedRho (weightTheta x y d) (fixedPoint x y d i) (fixedPoint x y d j) =
        dist (Dynamics.WeightedSkewProd.ofProd (fixedPoint x y d (σ (σ.symm i))) :
              WeightedPlane (weightTheta x y d))
          (Dynamics.WeightedSkewProd.ofProd (fixedPoint x y d (σ (σ.symm j)))) := by
      simp [weightedRho_eq_weightedSkewDist, Dynamics.WeightedSkewProd.dist_ofProd]
    rw [hd]
    exact Finset.le_sup'
      (fun p : Fin (m + 2) × Fin (m + 2) ↦
        dist (Dynamics.WeightedSkewProd.ofProd (fixedPoint x y d (σ p.1)) :
              WeightedPlane (weightTheta x y d))
          (Dynamics.WeightedSkewProd.ofProd (fixedPoint x y d (σ p.2))))
      (Finset.mem_univ (σ.symm i, σ.symm j))
  · rw [Finset.sup'_le_iff]
    rintro ⟨i, j⟩ _
    have hd : dist (Dynamics.WeightedSkewProd.ofProd (fixedPoint x y d (σ i)) :
              WeightedPlane (weightTheta x y d))
          (Dynamics.WeightedSkewProd.ofProd (fixedPoint x y d (σ j))) =
        weightedRho (weightTheta x y d) (fixedPoint x y d (σ i)) (fixedPoint x y d (σ j)) := by
      simp [weightedRho_eq_weightedSkewDist, Dynamics.WeightedSkewProd.dist_ofProd]
    rw [hd]
    exact Finset.le_sup'
      (fun p : Fin (m + 2) × Fin (m + 2) ↦
        weightedRho (weightTheta x y d) (fixedPoint x y d p.1) (fixedPoint x y d p.2))
      (Finset.mem_univ (σ i, σ j))

/-- Rhombus radius $r_{\sigma(k)}$ in Theorem 3.1 for sorted Lipschitz constants
$s_{\sigma(0)} \le \dots \le s_{\sigma(m+1)}$. -/
@[expose] noncomputable def rhombusRadius (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (σ : Fin (m + 2) ≃ Fin (m + 2)) (k : Fin (m + 2)) : ℝ :=
  if k = Fin.last (m + 1) then
    fixedPointDiameter x y d * branchLip x y d (σ (Fin.last (m + 1))) *
      (1 + branchLip x y d (σ (Fin.last m).castSucc)) /
      (1 - branchLip x y d (σ (Fin.last m).castSucc) *
        branchLip x y d (σ (Fin.last (m + 1))))
  else
    fixedPointDiameter x y d * branchLip x y d (σ k) *
      (1 + branchLip x y d (σ (Fin.last (m + 1)))) /
      (1 - branchLip x y d (σ (Fin.last m).castSucc) *
        branchLip x y d (σ (Fin.last (m + 1))))

/-- Agreement of `rhombusRadius` with `Dynamics.localizationBallRadius`. -/
lemma rhombusRadius_eq_localizationBallRadius {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ) (σ : Fin (m + 2) ≃ Fin (m + 2))
    (k : Fin (m + 2)) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    rhombusRadius x y d σ k =
      Dynamics.localizationBallRadius (branchLip x y d ∘ σ)
        (Dynamics.fixedPointMaxDist
          (fun j : Fin (m + 2) ↦
            (Dynamics.WeightedSkewProd.ofProd (fixedPoint x y d (σ j)) :
              WeightedPlane (weightTheta x y d)))) k := by
  dsimp only
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  have hM := fixedPointDiameter_eq_fixedPointMaxDist hx y d σ
  dsimp only at hM
  rw [rhombusRadius, Dynamics.localizationBallRadius_def, ← hM]
  rfl

/-- Nonnegativity of `rhombusRadius`. -/
lemma rhombusRadius_nonneg {x : Fin (m + 3) → ℝ} (hx : StrictMono x) (y : Fin (m + 3) → ℝ)
    {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k) (hd_lt : ∀ k, d k < 1)
    (σ : Fin (m + 2) ≃ Fin (m + 2)) (k : Fin (m + 2)) :
    0 ≤ rhombusRadius x y d σ k := by
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  have hr := rhombusRadius_eq_localizationBallRadius hx y d σ k
  dsimp only at hr
  rw [hr]
  exact Dynamics.localizationBallRadius_nonneg
    (fun j ↦ branchLip_nonneg hd_nonneg x y (σ j))
    (fun j ↦ branchLip_lt_one hx y hd_lt (σ j))
    (Dynamics.fixedPointMaxDist_nonneg _) k

/-- The rhombus covering $\mathcal{C}_\mathcal{S}$ of Theorem 3.1:
$$\mathcal{C}_\mathcal{S} = \left(\bigcup_{k=0}^{m} R[\gamma_{\sigma(k)}, r_{\sigma(k)}]\right)
\cup R[\gamma_{\sigma(m+1)}, r_{\sigma(m+1)}].$$ -/
@[expose] noncomputable def graphCovering (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (σ : Fin (m + 2) ≃ Fin (m + 2)) : Set (ℝ × ℝ) :=
  (⋃ k : Fin (m + 1),
    rhombus (weightTheta x y d) (fixedPoint x y d (σ k.castSucc))
      (rhombusRadius x y d σ k.castSucc)) ∪
    rhombus (weightTheta x y d) (fixedPoint x y d (σ (Fin.last (m + 1))))
      (rhombusRadius x y d σ (Fin.last (m + 1)))

/-- Equality of `graphCovering x y d σ` with the union over all $k \in \mathrm{Fin}\,(m + 2)$. -/
lemma graphCovering_eq_iUnion (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (σ : Fin (m + 2) ≃ Fin (m + 2)) :
    graphCovering x y d σ =
      ⋃ k : Fin (m + 2),
        rhombus (weightTheta x y d) (fixedPoint x y d (σ k)) (rhombusRadius x y d σ k) := by
  ext p
  simp only [graphCovering, mem_union, mem_iUnion]
  constructor
  · rintro (⟨k, hk⟩ | hlast)
    · exact ⟨k.castSucc, hk⟩
    · exact ⟨Fin.last (m + 1), hlast⟩
  · rintro ⟨k, hk⟩
    by_cases hlast : k = Fin.last (m + 1)
    · right; rwa [← hlast]
    · left
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
      exact ⟨j, hk⟩

/-- Identification of `graphCovering x y d σ` as the `toProd` image of
`Dynamics.localizationCovering` on `WeightedPlane (weightTheta x y d)`. -/
theorem graphCovering_eq_toProd_localizationCovering {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ) (σ : Fin (m + 2) ≃ Fin (m + 2)) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    graphCovering x y d σ =
      Dynamics.WeightedSkewProd.toProd ''
        Dynamics.localizationCovering
          (fun k : Fin (m + 2) ↦
            (Dynamics.WeightedSkewProd.ofProd (fixedPoint x y d (σ k)) :
              WeightedPlane (weightTheta x y d)))
          (branchLip x y d ∘ σ) := by
  dsimp only
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  rw [graphCovering_eq_iUnion, Dynamics.localizationCovering_def, image_iUnion]
  refine iUnion_congr fun k ↦ ?_
  have hr := rhombusRadius_eq_localizationBallRadius hx y d σ k
  have hb := rhombus_eq_toProd_closedBall (weightTheta_pos hx y d)
    (fixedPoint x y d (σ k)) (rhombusRadius x y d σ k)
  dsimp only at hr hb
  rw [hb, hr]

private theorem attractor_weightedAffineMap_subset_localizationCovering {x : Fin (m + 3) → ℝ}
    (hx : StrictMono x) (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (σ : Fin (m + 2) ≃ Fin (m + 2))
    (hσ : Monotone (branchLip x y d ∘ σ)) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    ((isHyperbolicIFS_weightedAffineMap hx y hd_nonneg hd_lt).attractor :
        Set (WeightedPlane (weightTheta x y d))) ⊆
      Dynamics.localizationCovering
        (fun k : Fin (m + 2) ↦
          (Dynamics.WeightedSkewProd.ofProd (fixedPoint x y d (σ k)) :
            WeightedPlane (weightTheta x y d)))
        (branchLip x y d ∘ σ) := by
  dsimp only
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  refine Dynamics.attractor_subset_localizationCovering_perm
    (isHyperbolicIFS_weightedAffineMap hx y hd_nonneg hd_lt)
    (fun k ↦ congrArg Dynamics.WeightedSkewProd.ofProd (affineMap_fixedPoint hx y hd_lt k))
    (fun k ↦ branchLip_nonneg hd_nonneg x y k)
    (fun k ↦ branchLip_lt_one hx y hd_lt k)
    (fun k u v ↦ ?_) σ hσ
  have hlip := lipschitzWith_weightedGeneralAffineMap
    (b := coeffB x k) (c := coeffC x y d k) (e := coeffE x y d k)
    (weightTheta_pos hx y d) (coeffA_pos hx k).le (hd_nonneg k)
  dsimp only at hlip
  exact hlip.dist_le_mul u v

/-- **Theorem 3.1**: For any permutation $\sigma$ ordering
$s_{\sigma(0)} \le \dots \le s_{\sigma(m+1)}$, the graph $G_f$ of the affine fractal
interpolation function is contained in the finite rhombus covering $\mathcal{C}_\mathcal{S}$:
$$G_f \subseteq \left(\bigcup_{k=0}^{m} R\left[\gamma_{\sigma(k)}, M s_{\sigma(k)}
\frac{1 + s_{\sigma(m+1)}}{1 - s_{\sigma(m)} s_{\sigma(m+1)}}\right]\right) \cup
R\left[\gamma_{\sigma(m+1)}, M s_{\sigma(m+1)}
\frac{1 + s_{\sigma(m)}}{1 - s_{\sigma(m)} s_{\sigma(m+1)}}\right].$$ -/
theorem graphAffineFIF_subset_graphCovering {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (σ : Fin (m + 2) ≃ Fin (m + 2))
    (hσ : Monotone (branchLip x y d ∘ σ)) :
    graphAffineFIF hx y hd_nonneg hd_lt ⊆ graphCovering x y d σ := by
  have h1 := toProd_image_attractor_eq_graphAffineFIF hx y hd_nonneg hd_lt
  have h2 := graphCovering_eq_toProd_localizationCovering hx y d σ
  have h3 := attractor_weightedAffineMap_subset_localizationCovering hx y hd_nonneg hd_lt σ hσ
  dsimp only at h1 h2 h3
  rw [← h1, h2]
  exact image_mono h3

end RhombusCoveringTheorem

section RangeBoundsAndBoxEnclosure

open Set Metric
open scoped NNReal

variable {m : ℕ}

/-- Lower range bound $A$ in Theorem 3.2 for a sorting permutation
$\sigma$ of the branch Lipschitz constants. -/
@[expose] noncomputable def rangeLowerBound (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (σ : Fin (m + 2) ≃ Fin (m + 2)) : ℝ :=
  min
    (Finset.univ.inf' Finset.univ_nonempty fun k : Fin (m + 1) ↦
      (fixedPoint x y d (σ k.castSucc)).2 -
        rhombusRadius x y d σ k.castSucc / weightTheta x y d)
    ((fixedPoint x y d (σ (Fin.last (m + 1)))).2 -
      rhombusRadius x y d σ (Fin.last (m + 1)) / weightTheta x y d)

/-- Upper range bound $B$ in Theorem 3.2 for a sorting permutation
$\sigma$ of the branch Lipschitz constants. -/
@[expose] noncomputable def rangeUpperBound (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (σ : Fin (m + 2) ≃ Fin (m + 2)) : ℝ :=
  max
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 1) ↦
      (fixedPoint x y d (σ k.castSucc)).2 +
        rhombusRadius x y d σ k.castSucc / weightTheta x y d)
    ((fixedPoint x y d (σ (Fin.last (m + 1)))).2 +
      rhombusRadius x y d σ (Fin.last (m + 1)) / weightTheta x y d)

/-- Equivalence of `rangeLowerBound` with the infimum over all $k \in \mathrm{Fin}\,(m + 2)$. -/
lemma rangeLowerBound_eq_inf' (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (σ : Fin (m + 2) ≃ Fin (m + 2)) :
    rangeLowerBound x y d σ =
      Finset.univ.inf' Finset.univ_nonempty fun k : Fin (m + 2) ↦
        (fixedPoint x y d (σ k)).2 - rhombusRadius x y d σ k / weightTheta x y d := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro k _
    by_cases hlast : k = Fin.last (m + 1)
    · rw [hlast]
      exact min_le_right _ _
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
      exact (min_le_left _ _).trans
        (Finset.inf'_le
          (fun i : Fin (m + 1) ↦
            (fixedPoint x y d (σ i.castSucc)).2 -
              rhombusRadius x y d σ i.castSucc / weightTheta x y d)
          (Finset.mem_univ j))
  · refine le_min ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro j _
      exact Finset.inf'_le
        (fun k : Fin (m + 2) ↦
          (fixedPoint x y d (σ k)).2 - rhombusRadius x y d σ k / weightTheta x y d)
        (Finset.mem_univ j.castSucc)
    · exact Finset.inf'_le
        (fun k : Fin (m + 2) ↦
          (fixedPoint x y d (σ k)).2 - rhombusRadius x y d σ k / weightTheta x y d)
        (Finset.mem_univ (Fin.last (m + 1)))

/-- Equivalence of `rangeUpperBound` with the supremum over all $k \in \mathrm{Fin}\,(m + 2)$. -/
lemma rangeUpperBound_eq_sup' (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (σ : Fin (m + 2) ≃ Fin (m + 2)) :
    rangeUpperBound x y d σ =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 2) ↦
        (fixedPoint x y d (σ k)).2 + rhombusRadius x y d σ k / weightTheta x y d := by
  refine le_antisymm ?_ ?_
  · refine max_le ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro j _
      exact Finset.le_sup'
        (fun k : Fin (m + 2) ↦
          (fixedPoint x y d (σ k)).2 + rhombusRadius x y d σ k / weightTheta x y d)
        (Finset.mem_univ j.castSucc)
    · exact Finset.le_sup'
        (fun k : Fin (m + 2) ↦
          (fixedPoint x y d (σ k)).2 + rhombusRadius x y d σ k / weightTheta x y d)
        (Finset.mem_univ (Fin.last (m + 1)))
  · rw [Finset.sup'_le_iff]
    intro k _
    by_cases hlast : k = Fin.last (m + 1)
    · rw [hlast]
      exact le_max_right _ _
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
      exact (Finset.le_sup'
        (fun i : Fin (m + 1) ↦
          (fixedPoint x y d (σ i.castSucc)).2 +
            rhombusRadius x y d σ i.castSucc / weightTheta x y d)
        (Finset.mem_univ j)).trans (le_max_left _ _)

/-- **Theorem 3.2**: For any sorting permutation $\sigma$ ordering
$s_{\sigma(0)} \le \dots \le s_{\sigma(m+1)}$, the range $\mathrm{Im}(f) = f([x_0, x_{m+2}])$ of
the affine fractal interpolation function is enclosed in $[A, B]$:
$$\mathrm{Im}(f) \subseteq [\mathrm{rangeLowerBound}\ x\ y\ d\ \sigma,\
\mathrm{rangeUpperBound}\ x\ y\ d\ \sigma].$$ -/
theorem image_affineFIF_subset_Icc {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (σ : Fin (m + 2) ≃ Fin (m + 2))
    (hσ : Monotone (branchLip x y d ∘ σ)) :
    affineFIF hx y hd_nonneg hd_lt '' Icc (x 0) (x (Fin.last (m + 2))) ⊆
      Icc (rangeLowerBound x y d σ) (rangeUpperBound x y d σ) := by
  rintro _ ⟨t, ht, rfl⟩
  have hpt : (t, affineFIF hx y hd_nonneg hd_lt t) ∈ graphCovering x y d σ :=
    graphAffineFIF_subset_graphCovering hx y hd_nonneg hd_lt σ hσ ⟨t, ht, rfl⟩
  rw [graphCovering_eq_iUnion, mem_iUnion] at hpt
  obtain ⟨k, hk⟩ := hpt
  have hθ : 0 < weightTheta x y d := weightTheta_pos hx y d
  have hr : 0 ≤ rhombusRadius x y d σ k := rhombusRadius_nonneg hx y hd_nonneg hd_lt σ k
  have hmemS : affineFIF hx y hd_nonneg hd_lt t ∈
      {v : ℝ | ∃ u : ℝ, (u, v) ∈
        rhombus (weightTheta x y d) (fixedPoint x y d (σ k)) (rhombusRadius x y d σ k)} :=
    ⟨t, hk⟩
  have hbdd_above : BddAbove
      {v : ℝ | ∃ u : ℝ, (u, v) ∈
        rhombus (weightTheta x y d) (fixedPoint x y d (σ k)) (rhombusRadius x y d σ k)} := by
    refine ⟨(fixedPoint x y d (σ k)).2 + rhombusRadius x y d σ k / weightTheta x y d, ?_⟩
    rintro v ⟨u, huv⟩
    rw [mem_rhombus_iff] at huv
    have hv : weightTheta x y d * |(fixedPoint x y d (σ k)).2 - v| ≤
        rhombusRadius x y d σ k := by
      linarith [abs_nonneg ((fixedPoint x y d (σ k)).1 - u)]
    have habs : |v - (fixedPoint x y d (σ k)).2| ≤
        rhombusRadius x y d σ k / weightTheta x y d := by
      rw [abs_sub_comm, le_div_iff₀ hθ]
      linarith
    linarith [(abs_le.mp habs).2]
  have hbdd_below : BddBelow
      {v : ℝ | ∃ u : ℝ, (u, v) ∈
        rhombus (weightTheta x y d) (fixedPoint x y d (σ k)) (rhombusRadius x y d σ k)} := by
    refine ⟨(fixedPoint x y d (σ k)).2 - rhombusRadius x y d σ k / weightTheta x y d, ?_⟩
    rintro v ⟨u, huv⟩
    rw [mem_rhombus_iff] at huv
    have hv : weightTheta x y d * |(fixedPoint x y d (σ k)).2 - v| ≤
        rhombusRadius x y d σ k := by
      linarith [abs_nonneg ((fixedPoint x y d (σ k)).1 - u)]
    have habs : |v - (fixedPoint x y d (σ k)).2| ≤
        rhombusRadius x y d σ k / weightTheta x y d := by
      rw [abs_sub_comm, le_div_iff₀ hθ]
      linarith
    linarith [(abs_le.mp habs).1]
  have hlower_k :
      (fixedPoint x y d (σ k)).2 - rhombusRadius x y d σ k / weightTheta x y d ≤
        affineFIF hx y hd_nonneg hd_lt t := by
    rw [← sInf_snd_rhombus hθ hr (fixedPoint x y d (σ k))]
    exact csInf_le hbdd_below hmemS
  have hupper_k :
      affineFIF hx y hd_nonneg hd_lt t ≤
        (fixedPoint x y d (σ k)).2 + rhombusRadius x y d σ k / weightTheta x y d := by
    rw [← sSup_snd_rhombus hθ hr (fixedPoint x y d (σ k))]
    exact le_csSup hbdd_above hmemS
  rw [mem_Icc, rangeLowerBound_eq_inf', rangeUpperBound_eq_sup']
  exact ⟨(Finset.inf'_le
      (fun j : Fin (m + 2) ↦
        (fixedPoint x y d (σ j)).2 - rhombusRadius x y d σ j / weightTheta x y d)
      (Finset.mem_univ k)).trans hlower_k,
    hupper_k.trans (Finset.le_sup'
      (fun j : Fin (m + 2) ↦
        (fixedPoint x y d (σ j)).2 + rhombusRadius x y d σ j / weightTheta x y d)
      (Finset.mem_univ k))⟩

/-- **Corollary 3.1**: The graph $G_f$ of the affine fractal interpolation function is
contained in the rectangle $[a, b] \times [A, B]$:
$$G_f \subseteq [x_0, x_{m+2}] \times [\mathrm{rangeLowerBound}\ x\ y\ d\ \sigma,\
\mathrm{rangeUpperBound}\ x\ y\ d\ \sigma].$$ -/
theorem graphAffineFIF_subset_Icc_prod {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (σ : Fin (m + 2) ≃ Fin (m + 2))
    (hσ : Monotone (branchLip x y d ∘ σ)) :
    graphAffineFIF hx y hd_nonneg hd_lt ⊆
      Icc (x 0) (x (Fin.last (m + 2))) ×ˢ
        Icc (rangeLowerBound x y d σ) (rangeUpperBound x y d σ) := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨ht, image_affineFIF_subset_Icc hx y hd_nonneg hd_lt σ hσ ⟨t, ht, rfl⟩⟩

end RangeBoundsAndBoxEnclosure

end Papers.arxiv_2311_09515
