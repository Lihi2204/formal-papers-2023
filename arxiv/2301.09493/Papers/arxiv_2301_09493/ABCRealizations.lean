module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Dallard, Vadim Lozin, Martin
   Milanič, Kenny Štorgel, Viktor Zamaraev, "Functionality of box intersection graphs",
   arXiv:2301.09493, https://arxiv.org/abs/2301.09493v1, DOI:
   https://doi.org/10.1007/s00025-023-02075-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.Basic
public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.Functionality
public import Papers.arxiv_2301_09493.ABCGraph
public import Papers.arxiv_2301_09493.HighSymmDiffGraph

/-!
# Interval and Planar Unit-Box Realizations of ABC Graphs

Realizations of ABC graphs as closed-interval graphs (hence box intersection graphs in
$\mathbb{R}^d$ for $d \ge 1$) and as unit-box intersection graphs in $\mathbb{R}^2$ (hence in
$\mathbb{R}^d$ for $d \ge 2$), together with the resulting unbounded symmetric-difference
corollaries.

## Main declarations

- **Interval and box realizations ($\mathbb{R}^d$, $d \ge 1$)**:
  `Papers.arxiv_2301_09493.IsABCGraph.isIntervalGraph`,
  `Papers.arxiv_2301_09493.abcGraphClass_subset_intervalGraphClass`,
  `Papers.arxiv_2301_09493.hasUnboundedSymmDiff_intervalGraphClass`,
  `Papers.arxiv_2301_09493.hasUnboundedSymmDiff_boxIntersectionClass_of_pos`.
- **Planar unit-box realizations ($\mathbb{R}^d$, $d \ge 2$)**:
  `Papers.arxiv_2301_09493.IsABCGraph.isUnitBoxIntersectionGraph_two`,
  `Papers.arxiv_2301_09493.abcGraphClass_subset_unitBoxIntersectionClass_two`,
  `Papers.arxiv_2301_09493.hasUnboundedSymmDiff_unitBoxIntersectionClass_two`,
  `Papers.arxiv_2301_09493.hasUnboundedSymmDiff_unitBoxIntersectionClass_of_two_le`,
  `Papers.arxiv_2301_09493.nonvacuity_abcRealizations`.

## Source correspondence

Formalizes the remainder of Section 5 (, lines 531–604) of Clément Dallard, Vadim
Lozin, Martin Milanič, Kenny Štorgel, and Viktor Zamaraev, *Functionality of box intersection
graphs* (`arXiv:2301.09493v1`, `main.tex`):
- Bonnet et al. interval realization and Corollary 5.3:
  `Papers.arxiv_2301_09493.IsABCGraph.isIntervalGraph`,
  `Papers.arxiv_2301_09493.abcGraphClass_subset_intervalGraphClass`,
  `Papers.arxiv_2301_09493.hasUnboundedSymmDiff_intervalGraphClass`,
  `Papers.arxiv_2301_09493.hasUnboundedSymmDiff_boxIntersectionClass_of_pos`.
- Proposition 5.4 (, Figure 2
  ):
  `Papers.arxiv_2301_09493.IsABCGraph.isUnitBoxIntersectionGraph_two`.
- Corollary 5.5 ( and Table 1  for $d \ge 2$):
  `Papers.arxiv_2301_09493.abcGraphClass_subset_unitBoxIntersectionClass_two`,
  `Papers.arxiv_2301_09493.hasUnboundedSymmDiff_unitBoxIntersectionClass_two`,
  `Papers.arxiv_2301_09493.hasUnboundedSymmDiff_unitBoxIntersectionClass_of_two_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_09493

open SimpleGraph PaperLib.SimpleGraph PaperLib.EuclideanSpace

/-! ### 1. Closed-Interval Realization of ABC Graphs and Unbounded Symmetric Difference -/

section IntervalAndBoxes

private lemma isClosedIntervalGraph_modelABCGraph {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin n)) : IsClosedIntervalGraph (modelABCGraph n σ) := by
  rw [isClosedIntervalGraph_iff_le]
  let l : Fin n ⊕ Fin n ⊕ Fin n → ℝ :=
    Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun j ↦ (n : ℝ) - (j : ℝ) + 1 / 2)
        (fun m ↦ 3 * (n : ℝ) - (m : ℝ) + 1 / 2))
  let r : Fin n ⊕ Fin n ⊕ Fin n → ℝ :=
    Sum.elim (fun i ↦ (n : ℝ) - (i : ℝ))
      (Sum.elim (fun j ↦ 3 * (n : ℝ) - (σ j : ℝ)) (fun _ ↦ 4 * (n : ℝ)))
  have hlt_le : ∀ u v : Fin n, (u < v ↔ (u : ℝ) + 1 / 2 ≤ (v : ℝ)) := fun u v ↦
    ⟨fun huv ↦ by have : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast Nat.succ_le_of_lt huv
                  linarith,
     fun hle ↦ Fin.lt_def.mpr (by exact_mod_cast (by linarith : (u : ℝ) < (v : ℝ)))⟩
  have hfin_le : ∀ i : Fin n, (i : ℝ) + 1 ≤ (n : ℝ) := fun i ↦ by exact_mod_cast i.isLt
  have hfin_nn : ∀ i : Fin n, (0 : ℝ) ≤ (i : ℝ) := fun i ↦ Nat.cast_nonneg i.1
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨l, r, fun v ↦ ?_, modelABCGraph_adj_iff_of_symm (fun u v ↦ l u ≤ r v ∧ l v ≤ r u)
    (fun _ _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)
    (fun i₁ i₂ _ ↦ ⟨by dsimp [l, r]; linarith [hfin_le i₂],
      by dsimp [l, r]; linarith [hfin_le i₁]⟩)
    (fun j₁ j₂ _ ↦ ⟨by dsimp [l, r]; linarith [hfin_nn j₁, hfin_le (σ j₂)],
      by dsimp [l, r]; linarith [hfin_nn j₂, hfin_le (σ j₁)]⟩)
    (fun m₁ m₂ _ ↦ ⟨by dsimp [l, r]; linarith [hfin_nn m₁],
      by dsimp [l, r]; linarith [hfin_nn m₂]⟩)
    (fun i j ↦ (hlt_le i j).trans ⟨fun h ↦ ⟨by dsimp [l, r]; linarith [hfin_le (σ j)],
      by dsimp [l, r]; linarith⟩, fun ⟨_, h⟩ ↦ by dsimp [l, r] at h; linarith⟩)
    (fun j m ↦ (hlt_le (σ j) m).trans ⟨fun h ↦ ⟨by dsimp [l, r]; linarith [hfin_nn j],
      by dsimp [l, r]; linarith⟩, fun ⟨_, h⟩ ↦ by dsimp [l, r] at h; linarith⟩)
    (fun i m ⟨_, h⟩ ↦ by dsimp [l, r] at h; linarith [hfin_nn i, hfin_le m])⟩
  rcases v with i | (j | m)
  · dsimp only [l, r, Sum.elim_inl]; linarith [hfin_le i]
  · dsimp only [l, r, Sum.elim_inr, Sum.elim_inl]; linarith [hfin_nn j, hfin_le (σ j)]
  · dsimp only [l, r, Sum.elim_inr]; linarith [hfin_nn m]

/-- Every ABC graph is a closed-interval graph. -/
theorem IsABCGraph.isIntervalGraph {V : Type*} {G : SimpleGraph V} (hG : IsABCGraph G) :
    IsClosedIntervalGraph G := by
  obtain ⟨n, hn, σ, ⟨e⟩⟩ := isABCGraph_iff_exists_iso_modelABCGraph.mp hG
  exact (PaperLib.SimpleGraph.Iso.isClosedIntervalGraph_iff e).mpr
    (isClosedIntervalGraph_modelABCGraph hn σ)

/-- The class of ABC graphs is contained in the class of closed-interval graphs. -/
theorem abcGraphClass_subset_intervalGraphClass :
    abcGraphClass.Subset closedIntervalGraphClass :=
  (SimpleGraph.GraphClass.subset_def _ _).mpr fun _ G hG ↦
    (closedIntervalGraphClass_apply G).mpr (((abcGraphClass_apply G).mp hG).isIntervalGraph)

/-- The class of closed-interval graphs has unbounded symmetric difference. -/
theorem hasUnboundedSymmDiff_intervalGraphClass :
    PaperLib.SimpleGraph.GraphClass.HasUnboundedSymmDiff closedIntervalGraphClass :=
  PaperLib.SimpleGraph.GraphClass.Subset.hasUnboundedSymmDiff
    abcGraphClass_subset_intervalGraphClass hasUnboundedSymmDiff_abcGraphClass

/-- For every ambient dimension `d ≥ 1`, the class of box intersection graphs in $\mathbb{R}^d$ has
unbounded symmetric difference. -/
theorem hasUnboundedSymmDiff_boxIntersectionClass_of_pos {d : ℕ} (hd : 1 ≤ d) :
    PaperLib.SimpleGraph.GraphClass.HasUnboundedSymmDiff (boxIntersectionClass d) := by
  have hsub : closedIntervalGraphClass.Subset (boxIntersectionClass d) :=
    (SimpleGraph.GraphClass.subset_def _ _).mpr fun _ G hG ↦
      (boxIntersectionClass_apply d G).mpr
        ((isClosedIntervalGraph_iff_isBoxIntersectionGraph_one.mp
          ((closedIntervalGraphClass_apply G).mp hG)).mono_dim hd)
  exact PaperLib.SimpleGraph.GraphClass.Subset.hasUnboundedSymmDiff hsub
    hasUnboundedSymmDiff_intervalGraphClass

end IntervalAndBoxes

/-! ### 2. Planar Unit Box Realization of ABC Graphs -/

section PlanarUnitBoxes

private lemma unit_step_bounds {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    0 < (1 / (4 * (n : ℝ))) ∧
      (1 / (4 * (n : ℝ))) ≤ ((n : ℝ) - (i : ℝ)) * (1 / (4 * (n : ℝ))) ∧
      ((n : ℝ) - (i : ℝ)) * (1 / (4 * (n : ℝ))) ≤ 1 / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hε_pos : 0 < (1 / (4 * (n : ℝ))) := div_pos zero_lt_one (by positivity)
  have hi_le : (1 : ℝ) ≤ (n : ℝ) - (i : ℝ) := by
    have : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
    linarith
  have hi_hi : (n : ℝ) - (i : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
  refine ⟨hε_pos, by simpa using mul_le_mul_of_nonneg_right hi_le hε_pos.le, ?_⟩
  calc ((n : ℝ) - (i : ℝ)) * (1 / (4 * (n : ℝ)))
      ≤ (n : ℝ) * (1 / (4 * (n : ℝ))) := mul_le_mul_of_nonneg_right hi_hi hε_pos.le
    _ = 1 / 4 := by field_simp [hn_pos.ne']

private lemma abs_unit_step_le_one {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    |((n : ℝ) - (i : ℝ)) * (1 / (4 * (n : ℝ)))| ≤ 1 := by
  obtain ⟨hε, hlo, hhi⟩ := unit_step_bounds hn i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_unit_step_diff_le_one {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    |((n : ℝ) - (i : ℝ)) * (1 / (4 * (n : ℝ))) -
      ((n : ℝ) - (j : ℝ)) * (1 / (4 * (n : ℝ)))| ≤ 1 := by
  obtain ⟨hε, hi_lo, hi_hi⟩ := unit_step_bounds hn i
  obtain ⟨_, hj_lo, hj_hi⟩ := unit_step_bounds hn j
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_unit_half_graph_le_one_iff {n : ℕ} (hn : 1 ≤ n) (u v : Fin n) :
    |(((n : ℝ) - (u : ℝ)) * (1 / (4 * (n : ℝ))) - 1 - (1 / (4 * (n : ℝ))) / 2) -
      ((n : ℝ) - (v : ℝ)) * (1 / (4 * (n : ℝ)))| ≤ 1 ↔ u < v := by
  set ε : ℝ := 1 / (4 * (n : ℝ))
  obtain ⟨hε_pos, hu_lo, hu_hi⟩ := unit_step_bounds hn u
  obtain ⟨_, hv_lo, hv_hi⟩ := unit_step_bounds hn v
  rw [abs_le, and_iff_left (by linarith)]
  have hlin :
      (-1 ≤ (((n : ℝ) - (u : ℝ)) * ε - 1 - ε / 2) - ((n : ℝ) - (v : ℝ)) * ε) ↔
        ((u : ℝ) - (v : ℝ) + 1 / 2) * ε ≤ 0 := by
    have : ((n : ℝ) - (v : ℝ)) * ε - ((n : ℝ) - (u : ℝ)) * ε + ε / 2 =
        ((u : ℝ) - (v : ℝ) + 1 / 2) * ε := by ring
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  rw [hlin]
  refine ⟨fun h ↦ ?_, fun huv ↦ ?_⟩
  · have : (u : ℝ) - (v : ℝ) + 1 / 2 ≤ 0 := by nlinarith
    exact Fin.lt_def.mpr (by exact_mod_cast (by linarith : (u : ℝ) < (v : ℝ)))
  · have : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast Nat.succ_le_of_lt huv
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hε_pos.le

private lemma isUnitBoxIntersectionGraph_two_modelABCGraph {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    IsUnitBoxIntersectionGraph (modelABCGraph n σ) 2 := by
  let ε : ℝ := 1 / (4 * (n : ℝ))
  let t : Fin n → ℝ := fun i ↦ ((n : ℝ) - (i : ℝ)) * ε
  let L : Fin n ⊕ Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin 2) :=
    Sum.elim (fun i ↦ WithLp.toLp 2 ![0, t i - 1 - ε / 2])
      (Sum.elim (fun j ↦ WithLp.toLp 2 ![t (σ j), t j])
        (fun m ↦ WithLp.toLp 2 ![t m + 1 + ε / 2, 0]))
  refine ⟨fun v ↦ AxisBox.unitOfLower (L v),
    fun v ↦ AxisBox.isUnit_unitOfLower (L v), fun u v hne ↦ ?_⟩
  rw [(AxisBox.isUnit_unitOfLower (L u)).intersects_iff
    (AxisBox.isUnit_unitOfLower (L v)), Fin.forall_fin_two]
  simp only [AxisBox.unitOfLower_lower]
  refine modelABCGraph_adj_iff_of_symm (fun x y ↦ |L x 0 - L y 0| ≤ 1 ∧ |L x 1 - L y 1| ≤ 1)
    (fun x y ⟨h0, h1⟩ ↦ ⟨by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩)
    (fun i₁ i₂ _ ↦ ⟨by simp [L], by
      have : L (.inl i₁) 1 - L (.inl i₂) 1 = t i₁ - t i₂ := by simp [L]
      rw [this]; exact abs_unit_step_diff_le_one hn i₁ i₂⟩)
    (fun j₁ j₂ _ ↦ ⟨abs_unit_step_diff_le_one hn (σ j₁) (σ j₂),
      abs_unit_step_diff_le_one hn j₁ j₂⟩)
    (fun m₁ m₂ _ ↦ ⟨by
      have : L (.inr (.inr m₁)) 0 - L (.inr (.inr m₂)) 0 = t m₁ - t m₂ := by simp [L]
      rw [this]; exact abs_unit_step_diff_le_one hn m₁ m₂, by simp [L]⟩)
    (fun i j ↦ by
      rw [and_iff_right (by simpa [L, t, ε] using abs_unit_step_le_one hn (σ j))]
      exact (abs_unit_half_graph_le_one_iff hn i j).symm)
    (fun j m ↦ by
      rw [and_iff_left (by simpa [L, t, ε] using abs_unit_step_le_one hn j)]
      have hsub :
          L (.inr (.inl j)) 0 - L (.inr (.inr m)) 0 = (t (σ j) - 1 - ε / 2) - t m := by
        simp only [L, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero]; ring
      rw [hsub]; exact (abs_unit_half_graph_le_one_iff hn (σ j) m).symm)
    (fun i m ⟨h0, _⟩ ↦ by
      obtain ⟨hε, hlo, _⟩ := unit_step_bounds hn m
      simp only [L, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, zero_sub, abs_neg, t, ε]
        at h0
      linarith [(abs_le.mp h0).2]) u v hne

/-- Every ABC graph is a unit box intersection graph in $\mathbb{R}^2$. -/
theorem IsABCGraph.isUnitBoxIntersectionGraph_two {V : Type*} {G : SimpleGraph V}
    (hG : IsABCGraph G) : IsUnitBoxIntersectionGraph G 2 := by
  obtain ⟨n, hn, σ, ⟨e⟩⟩ := isABCGraph_iff_exists_iso_modelABCGraph.mp hG
  exact (PaperLib.SimpleGraph.Iso.isUnitBoxIntersectionGraph_iff e).mpr
    (isUnitBoxIntersectionGraph_two_modelABCGraph hn σ)

/-- The class of ABC graphs is contained in the class of unit box intersection graphs in
$\mathbb{R}^2$. -/
theorem abcGraphClass_subset_unitBoxIntersectionClass_two :
    abcGraphClass.Subset (unitBoxIntersectionClass 2) :=
  (SimpleGraph.GraphClass.subset_def _ _).mpr fun _ G hG ↦
    (unitBoxIntersectionClass_apply 2 G).mpr
      (((abcGraphClass_apply G).mp hG).isUnitBoxIntersectionGraph_two)

/-- The class of unit box intersection graphs in $\mathbb{R}^2$ has unbounded symmetric
difference. -/
theorem hasUnboundedSymmDiff_unitBoxIntersectionClass_two :
    PaperLib.SimpleGraph.GraphClass.HasUnboundedSymmDiff (unitBoxIntersectionClass 2) :=
  PaperLib.SimpleGraph.GraphClass.Subset.hasUnboundedSymmDiff
    abcGraphClass_subset_unitBoxIntersectionClass_two hasUnboundedSymmDiff_abcGraphClass

/-- For every ambient dimension `d ≥ 2`, the class of unit box intersection graphs in
$\mathbb{R}^d$ has unbounded symmetric difference. -/
theorem hasUnboundedSymmDiff_unitBoxIntersectionClass_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    PaperLib.SimpleGraph.GraphClass.HasUnboundedSymmDiff (unitBoxIntersectionClass d) := by
  have hsub : (unitBoxIntersectionClass 2).Subset (unitBoxIntersectionClass d) :=
    (SimpleGraph.GraphClass.subset_def _ _).mpr fun _ G hG ↦
      (unitBoxIntersectionClass_apply d G).mpr
        (((unitBoxIntersectionClass_apply 2 G).mp hG).mono_dim hd)
  exact PaperLib.SimpleGraph.GraphClass.Subset.hasUnboundedSymmDiff hsub
    hasUnboundedSymmDiff_unitBoxIntersectionClass_two

/-- Joint non-vacuity witness for Section 5 realizations and symmetric difference lower bound:
`G := modelABCGraph (2 ^ 4) (highSymmDiffPerm 2)` is a finite `48`-vertex ABC graph that is
simultaneously a closed-interval graph, a unit box intersection graph in $\mathbb{R}^2$, and
satisfies `2 ≤ symmDiffParam G`. -/
theorem nonvacuity_abcRealizations :
    let G := modelABCGraph (2 ^ 4) (highSymmDiffPerm 2)
    IsClosedIntervalGraph G ∧ IsUnitBoxIntersectionGraph G 2 ∧
      IsABCGraph G ∧ 2 ≤ symmDiffParam G := by
  have hG : IsABCGraph (modelABCGraph (2 ^ 4) (highSymmDiffPerm 2)) :=
    isABCGraph_modelABCGraph (by decide) (highSymmDiffPerm 2)
  exact ⟨hG.isIntervalGraph, hG.isUnitBoxIntersectionGraph_two, hG,
    le_symmDiffParam_modelABCGraph_highSymmDiffPerm le_rfl⟩

end PlanarUnitBoxes

end Papers.arxiv_2301_09493
