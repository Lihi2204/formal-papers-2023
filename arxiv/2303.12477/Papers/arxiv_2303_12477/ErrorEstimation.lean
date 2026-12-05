module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Grieshammer, Lukas Pflug, Michael
   Stingl, Andrian Uihlein, "The Continuous Stochastic Gradient Method: Part II -- Application
   and Numerics", arXiv:2303.12477 (v1), https://arxiv.org/abs/2303.12477v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Online Error Estimation and Two-Level Gradient Error Bounds for CSG

This module formalizes the a posteriori online error estimation bounds and the nested-expectation
two-level gradient error decomposition for the Continuous Stochastic Gradient (CSG) method under
standard Lean axioms:

- `Papers.arxiv_2303_12477.csgGradEst`: design-dependent gradient estimator built from stored
  partial gradients and integration weights.
- `Papers.arxiv_2303_12477.nnDist`: nearest-neighbor joint distance $Z_n(x)$ to past iterates,
  with nonnegativity, upper bounds at past iterates, and `1`-Lipschitz continuity.
- `Papers.arxiv_2303_12477.voronoiCell`: strict product-metric Voronoi cells $M_k \subseteq X$,
  with subset inclusion, pairwise disjointness, measurability, and exact formula for $Z_n$ on
  each cell.
- `Papers.arxiv_2303_12477.norm_integral_sub_csgGradEst_le_voronoi`: exact-weight Voronoi
  approximation error bound in terms of cell measures and cell suprema of $Z_n$.
- `Papers.arxiv_2303_12477.norm_integral_sub_csgGradEst_le_sSup`: global supremum online error
  bound $\Vert \nabla J(u_n) - \hat{G}_n \Vert \le L_j \sup_{x \in X} Z_n(x)$ for sub-probability
  measures.
- `Papers.arxiv_2303_12477.sampleMax_nnDist_le_sSup`: sample-maximum lower bound on
  $\sup_{x \in X} Z_n(x)$.
- `Papers.arxiv_2303_12477.norm_integral_sub_csgGradEst_le_wasserstein_add_weighted_step` and
  `Papers.arxiv_2303_12477.norm_integral_sub_csgGradEst_le_wasserstein_add_integral_nnDist`:
  Kantorovich-Rubinstein `1`-Wasserstein + nearest-neighbor gradient approximation bounds.
- `Papers.arxiv_2303_12477.nestedEstimatorDiff_bound` and
  `Papers.arxiv_2303_12477.twoLevelGradError_bound`: two-level nested-expectation error
  decomposition and combined gradient approximation bound.

## Source correspondence

From `main.tex`, Sections 3 and 4:

* Section 3 (, lines 523–569): `csgGradEst`, `nnDist`, `voronoiCell`,
  `norm_integral_sub_csgGradEst_le_voronoi`, `voronoi_sum_sSup_le_sSup`,
  `norm_integral_sub_csgGradEst_le_sSup`, `sampleMax_nnDist_le_sSup`, and
  `norm_integral_sub_csgGradEst_eq_voronoi_sum`.
* Section 4.1 (line 600): `csgSampleMeasure`,
  `norm_integral_sub_csgGradEst_le_wasserstein_add_weighted_step`, and
  `norm_integral_sub_csgGradEst_le_wasserstein_add_integral_nnDist`.
* Section 4.3 (, lines 706–742): `nestedInnerValEst`,
  `nestedInnerGradEst`, `twoLevelCsgGradEst`, `nestedEstimatorDiff_bound`, and
  `twoLevelGradError_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_12477

open MeasureTheory

/-! ### CSG Gradient Estimator, Nearest-Neighbor Distance, and Voronoi Cells -/

/-- CSG design-dependent gradient estimator
$\hat{G}_n = \sum_{k < n} \alpha_k \nabla_1 j(u_k, x_k)$ formed from stored gradient evaluations
and integration weights. -/
@[expose] def csgGradEst {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
    (α : ℕ → ℝ) (grad₁j : E_u → E_x → E_u) (u : ℕ → E_u) (xSeq : ℕ → E_x) (n : ℕ) : E_u :=
  ∑ k ∈ Finset.range n, α k • grad₁j (u k) (xSeq k)

theorem csgGradEst_def {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] :
    (csgGradEst : (ℕ → ℝ) → (E_u → E_x → E_u) → (ℕ → E_u) → (ℕ → E_x) → ℕ → E_u) =
      fun α grad₁j u xSeq n ↦ ∑ k ∈ Finset.range n, α k • grad₁j (u k) (xSeq k) := rfl

@[simp, grind =]
theorem csgGradEst_apply {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
    (α : ℕ → ℝ) (grad₁j : E_u → E_x → E_u) (u : ℕ → E_u) (xSeq : ℕ → E_x) (n : ℕ) :
    csgGradEst α grad₁j u xSeq n = ∑ k ∈ Finset.range n, α k • grad₁j (u k) (xSeq k) := rfl

/-- Nearest-neighbor joint distance $Z_n(x) = \min_{k < n} (\Vert u_n - u_k \Vert +
\Vert x - x_k \Vert)$ from $(u_n, x)$ to the stored evaluation points $\{(u_k, x_k)\}_{k < n}$,
totalized to $0$ when $n = 0$. -/
@[expose] def nnDist {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    (u : ℕ → E_u) (xSeq : ℕ → E_x) (n : ℕ) (x : E_x) : ℝ :=
  if h : 0 < n then
    (Finset.range n).inf' (Finset.nonempty_range_iff.mpr h.ne')
      (fun k ↦ ‖u n - u k‖ + ‖x - xSeq k‖)
  else 0

theorem nnDist_def {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedAddCommGroup E_x] :
    (nnDist : (ℕ → E_u) → (ℕ → E_x) → ℕ → E_x → ℝ) =
      fun u xSeq n x ↦
        if h : 0 < n then
          (Finset.range n).inf' (Finset.nonempty_range_iff.mpr h.ne')
            (fun k ↦ ‖u n - u k‖ + ‖x - xSeq k‖)
        else 0 := rfl

@[simp, grind =]
theorem nnDist_apply {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    (u : ℕ → E_u) (xSeq : ℕ → E_x) (n : ℕ) (x : E_x) :
    nnDist u xSeq n x =
      if h : 0 < n then
        (Finset.range n).inf' (Finset.nonempty_range_iff.mpr h.ne')
          (fun k ↦ ‖u n - u k‖ + ‖x - xSeq k‖)
      else 0 := rfl

theorem nnDist_zero {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    (u : ℕ → E_u) (xSeq : ℕ → E_x) (x : E_x) :
    nnDist u xSeq 0 x = 0 := by
  simp [nnDist_apply]

theorem nnDist_of_pos {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    (u : ℕ → E_u) (xSeq : ℕ → E_x) {n : ℕ} (hn : 0 < n) (x : E_x) :
    nnDist u xSeq n x =
      (Finset.range n).inf' (Finset.nonempty_range_iff.mpr hn.ne')
        (fun k ↦ ‖u n - u k‖ + ‖x - xSeq k‖) := by
  simp [nnDist_apply, hn]

/-- Nonnegativity of the nearest-neighbor joint distance $Z_n(x)$. -/
theorem nnDist_nonneg {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    (u : ℕ → E_u) (xSeq : ℕ → E_x) (n : ℕ) (x : E_x) :
    0 ≤ nnDist u xSeq n x := by
  by_cases hn : 0 < n
  · rw [nnDist_of_pos u xSeq hn]
    refine Finset.le_inf' _ _ fun k _ ↦ ?_
    positivity
  · simp [nnDist_apply, hn]

/-- The nearest-neighbor joint distance $Z_n(x)$ is bounded above by the product distance to any
stored pair $(u_k, x_k)$ with $k < n$. -/
theorem nnDist_le_of_lt {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    (u : ℕ → E_u) (xSeq : ℕ → E_x) {n k : ℕ} (hk : k < n) (x : E_x) :
    nnDist u xSeq n x ≤ ‖u n - u k‖ + ‖x - xSeq k‖ := by
  have hn : 0 < n := Nat.zero_lt_of_lt hk
  rw [nnDist_of_pos u xSeq hn]
  exact Finset.inf'_le _ (Finset.mem_range.mpr hk)

/-- The nearest-neighbor joint distance $x \mapsto Z_n(x)$ is `1`-Lipschitz for every $n$. -/
theorem lipschitzWith_nnDist {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    (u : ℕ → E_u) (xSeq : ℕ → E_x) (n : ℕ) :
    LipschitzWith 1 (nnDist u xSeq n) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  by_cases hn : 0 < n
  · have hstep : ∀ a b : E_x, nnDist u xSeq n a ≤ nnDist u xSeq n b + ‖a - b‖ := by
      intro a b
      rw [nnDist_of_pos u xSeq hn a, nnDist_of_pos u xSeq hn b]
      have hsub :
          (Finset.range n).inf' (Finset.nonempty_range_iff.mpr hn.ne')
            (fun k ↦ ‖u n - u k‖ + ‖a - xSeq k‖) - ‖a - b‖ ≤
          (Finset.range n).inf' (Finset.nonempty_range_iff.mpr hn.ne')
            (fun k ↦ ‖u n - u k‖ + ‖b - xSeq k‖) := by
        refine Finset.le_inf' _ _ fun k hk ↦ ?_
        have hle :
            (Finset.range n).inf' (Finset.nonempty_range_iff.mpr hn.ne')
              (fun j ↦ ‖u n - u j‖ + ‖a - xSeq j‖) ≤ ‖u n - u k‖ + ‖a - xSeq k‖ :=
          Finset.inf'_le _ hk
        have htri : ‖a - xSeq k‖ ≤ ‖a - b‖ + ‖b - xSeq k‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (a - b) (b - xSeq k)
        linarith
      linarith
    have hxy := hstep x y
    have hyx : nnDist u xSeq n y ≤ nnDist u xSeq n x + ‖x - y‖ := by
      simpa [norm_sub_rev] using hstep y x
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · simp [nnDist_apply, hn]

/-- Continuity of $x \mapsto Z_n(x)$. -/
theorem continuous_nnDist {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    (u : ℕ → E_u) (xSeq : ℕ → E_x) (n : ℕ) :
    Continuous (nnDist u xSeq n) :=
  (lipschitzWith_nnDist u xSeq n).continuous

/-- Boundedness from above of $Z_n(X)$ when $X$ is bornologically bounded. -/
theorem bddAbove_nnDist_image_of_isBounded {E_u E_x : Type*}
    [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    (u : ℕ → E_u) (xSeq : ℕ → E_x) (n : ℕ) {X : Set E_x} (hX : Bornology.IsBounded X) :
    BddAbove (nnDist u xSeq n '' X) :=
  ((lipschitzWith_nnDist u xSeq n).isBounded_image hX).bddAbove

/-- Strict product-metric Voronoi cell $M_k \subseteq X$ consisting of points $x \in X$ strictly
closer in the sum norm to $(u_k, x_k)$ than to $(u_j, x_j)$ for every $j < n$ with $j \neq k$. -/
@[expose] def voronoiCell {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    (X : Set E_x) (u : ℕ → E_u) (xSeq : ℕ → E_x) (n k : ℕ) : Set E_x :=
  {x ∈ X | k < n ∧ ∀ j ∈ Finset.range n, j ≠ k →
    ‖u n - u k‖ + ‖x - xSeq k‖ < ‖u n - u j‖ + ‖x - xSeq j‖}

theorem voronoiCell_def {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedAddCommGroup E_x] :
    (voronoiCell : Set E_x → (ℕ → E_u) → (ℕ → E_x) → ℕ → ℕ → Set E_x) =
      fun X u xSeq n k ↦
        {x ∈ X | k < n ∧ ∀ j ∈ Finset.range n, j ≠ k →
          ‖u n - u k‖ + ‖x - xSeq k‖ < ‖u n - u j‖ + ‖x - xSeq j‖} := rfl

@[simp, grind =]
theorem mem_voronoiCell_iff {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    {X : Set E_x} {u : ℕ → E_u} {xSeq : ℕ → E_x} {n k : ℕ} {x : E_x} :
    x ∈ voronoiCell X u xSeq n k ↔
      x ∈ X ∧ k < n ∧ ∀ j ∈ Finset.range n, j ≠ k →
        ‖u n - u k‖ + ‖x - xSeq k‖ < ‖u n - u j‖ + ‖x - xSeq j‖ := Iff.rfl

/-- Every Voronoi cell $M_k$ is a subset of $X$. -/
theorem voronoiCell_subset {E_u E_x : Type*} [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    (X : Set E_x) (u : ℕ → E_u) (xSeq : ℕ → E_x) (n k : ℕ) :
    voronoiCell X u xSeq n k ⊆ X :=
  fun _ hx ↦ hx.1

/-- The strict Voronoi cells $\{M_k\}_{k < n}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_voronoiCell {E_u E_x : Type*}
    [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    (X : Set E_x) (u : ℕ → E_u) (xSeq : ℕ → E_x) (n : ℕ) :
    (Finset.range n : Set ℕ).PairwiseDisjoint (voronoiCell X u xSeq n) := by
  intro k hk j hj hkj
  rw [Function.onFun, Set.disjoint_left]
  intro x hxk hxj
  have hlt₁ := hxk.2.2 j hj hkj.symm
  have hlt₂ := hxj.2.2 k hk hkj
  linarith

/-- On the $k$-th Voronoi cell $M_k$, the nearest-neighbor distance $Z_n(x)$ equals the product
distance $\Vert u_n - u_k \Vert + \Vert x - x_k \Vert$. -/
theorem nnDist_eq_of_mem_voronoiCell {E_u E_x : Type*}
    [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    {X : Set E_x} {u : ℕ → E_u} {xSeq : ℕ → E_x} {n k : ℕ} {x : E_x}
    (hx : x ∈ voronoiCell X u xSeq n k) :
    nnDist u xSeq n x = ‖u n - u k‖ + ‖x - xSeq k‖ := by
  have hk : k < n := hx.2.1
  have hn : 0 < n := Nat.zero_lt_of_lt hk
  refine le_antisymm (nnDist_le_of_lt u xSeq hk x) ?_
  rw [nnDist_of_pos u xSeq hn]
  refine Finset.le_inf' _ _ fun j hj ↦ ?_
  by_cases hjk : j = k
  · subst hjk; exact le_rfl
  · exact (hx.2.2 j hj hjk).le

/-- Measurability of each strict Voronoi cell $M_k$ when $X$ is measurable. -/
theorem measurableSet_voronoiCell {E_u E_x : Type*}
    [NormedAddCommGroup E_u] [NormedAddCommGroup E_x] [MeasurableSpace E_x]
    [OpensMeasurableSpace E_x]
    {X : Set E_x} (hX : MeasurableSet X) (u : ℕ → E_u) (xSeq : ℕ → E_x) (n k : ℕ) :
    MeasurableSet (voronoiCell X u xSeq n k) := by
  have heq : voronoiCell X u xSeq n k =
      X ∩ {x | k < n} ∩
        ⋂ j ∈ Finset.range n, ⋂ (_ : j ≠ k),
          {x | ‖u n - u k‖ + ‖x - xSeq k‖ < ‖u n - u j‖ + ‖x - xSeq j‖} := by
    ext x
    simp only [mem_voronoiCell_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    tauto
  rw [heq]
  refine (hX.inter (MeasurableSet.const (k < n))).inter ?_
  refine Finset.measurableSet_biInter _ fun j _ ↦ MeasurableSet.iInter fun _ ↦ ?_
  refine IsOpen.measurableSet (isOpen_lt ?_ ?_)
  · exact continuous_const.add (continuous_norm.comp (continuous_id.sub continuous_const))
  · exact continuous_const.add (continuous_norm.comp (continuous_id.sub continuous_const))

/-! ### Exact-Weight Voronoi Online Error Bounds -/

/-- Exact-weight Voronoi cell online error bound: when the strict Voronoi cells $\{M_i\}_{i < n}$
partition $X$ up to a $\mu$-null set and $\alpha_i = \mu(M_i)$, the gradient approximation error
is bounded by $L_j \sum_{i < n} \mu(M_i) \sup_{x \in M_i} Z_n(x)$. -/
theorem norm_integral_sub_csgGradEst_le_voronoi {E_u E_x : Type*}
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] [CompleteSpace E_u]
    [NormedAddCommGroup E_x] [MeasurableSpace E_x] [OpensMeasurableSpace E_x]
    {μ : Measure E_x} {X : Set E_x} (hX_meas : MeasurableSet X) (hμX : μ X ≠ ⊤)
    {grad₁j : E_u → E_x → E_u} {L_j : ℝ} (hLj : 0 ≤ L_j)
    (hLip : ∀ u₁ u₂ x₁ x₂, ‖grad₁j u₁ x₁ - grad₁j u₂ x₂‖ ≤ L_j * (‖u₁ - u₂‖ + ‖x₁ - x₂‖))
    {u : ℕ → E_u} {xSeq : ℕ → E_x} {n : ℕ}
    (hInt : IntegrableOn (grad₁j (u n)) X μ)
    (hPart : μ (X \ ⋃ i ∈ Finset.range n, voronoiCell X u xSeq n i) = 0)
    (hBdd : BddAbove (nnDist u xSeq n '' X)) :
    ‖(∫ x in X, grad₁j (u n) x ∂μ) -
      csgGradEst (fun i ↦ μ.real (voronoiCell X u xSeq n i)) grad₁j u xSeq n‖ ≤
      L_j * ∑ i ∈ Finset.range n,
        μ.real (voronoiCell X u xSeq n i) *
          sSup (nnDist u xSeq n '' voronoiCell X u xSeq n i) := by
  let M : ℕ → Set E_x := voronoiCell X u xSeq n
  have hM_sub : ∀ i, M i ⊆ X := fun i ↦ voronoiCell_subset X u xSeq n i
  have hM_meas : ∀ i ∈ Finset.range n, MeasurableSet (M i) :=
    fun i _ ↦ measurableSet_voronoiCell hX_meas u xSeq n i
  have hUnion_sub : (⋃ i ∈ Finset.range n, M i) ⊆ X :=
    Set.iUnion₂_subset fun i _ ↦ hM_sub i
  have hae_eq : (⋃ i ∈ Finset.range n, M i) =ᵐ[μ] X :=
    ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hUnion_sub, measure_empty], hPart⟩
  have hint_eq : (∫ x in X, grad₁j (u n) x ∂μ) =
      ∑ i ∈ Finset.range n, ∫ x in M i, grad₁j (u n) x ∂μ := by
    rw [← setIntegral_congr_set hae_eq,
      integral_biUnion_finset (Finset.range n) hM_meas
        (pairwiseDisjoint_voronoiCell X u xSeq n)
        (fun i _ ↦ hInt.mono_set (hM_sub i))]
  have hμM_lt : ∀ i, μ (M i) < ⊤ :=
    fun i ↦ lt_of_le_of_lt (measure_mono (hM_sub i)) hμX.lt_top
  have hcell_bound : ∀ i ∈ Finset.range n,
      ‖(∫ x in M i, grad₁j (u n) x ∂μ) - μ.real (M i) • grad₁j (u i) (xSeq i)‖ ≤
        L_j * (μ.real (M i) * sSup (nnDist u xSeq n '' M i)) := by
    intro i hi
    have hconst : μ.real (M i) • grad₁j (u i) (xSeq i) =
        ∫ _ in M i, grad₁j (u i) (xSeq i) ∂μ :=
      (setIntegral_const (grad₁j (u i) (xSeq i))).symm
    have hsub_int : (∫ x in M i, grad₁j (u n) x ∂μ) - μ.real (M i) • grad₁j (u i) (xSeq i) =
        ∫ x in M i, (grad₁j (u n) x - grad₁j (u i) (xSeq i)) ∂μ := by
      rw [hconst, ← integral_sub (hInt.mono_set (hM_sub i))
        (integrableOn_const (hμM_lt i).ne)]
    rw [hsub_int]
    have hBdd_i : BddAbove (nnDist u xSeq n '' M i) :=
      hBdd.mono (Set.image_mono (hM_sub i))
    have hpt : ∀ x ∈ M i,
        ‖grad₁j (u n) x - grad₁j (u i) (xSeq i)‖ ≤ L_j * sSup (nnDist u xSeq n '' M i) := by
      intro x hx
      calc ‖grad₁j (u n) x - grad₁j (u i) (xSeq i)‖
        _ ≤ L_j * (‖u n - u i‖ + ‖x - xSeq i‖) := hLip (u n) (u i) x (xSeq i)
        _ = L_j * nnDist u xSeq n x := by rw [nnDist_eq_of_mem_voronoiCell hx]
        _ ≤ L_j * sSup (nnDist u xSeq n '' M i) :=
            mul_le_mul_of_nonneg_left (le_csSup hBdd_i ⟨x, hx, rfl⟩) hLj
    calc ‖∫ x in M i, (grad₁j (u n) x - grad₁j (u i) (xSeq i)) ∂μ‖
      _ ≤ ∫ x in M i, ‖grad₁j (u n) x - grad₁j (u i) (xSeq i)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in M i, (L_j * sSup (nnDist u xSeq n '' M i)) ∂μ :=
          setIntegral_mono_on ((hInt.mono_set (hM_sub i)).sub
            (integrableOn_const (hμM_lt i).ne)).norm
            (integrableOn_const (hμM_lt i).ne) (hM_meas i hi) hpt
      _ = μ.real (M i) * (L_j * sSup (nnDist u xSeq n '' M i)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ = L_j * (μ.real (M i) * sSup (nnDist u xSeq n '' M i)) := by ring
  rw [csgGradEst_apply, hint_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hcell_bound)

/-- Second step of the exact-weight Voronoi online error bound: when $\mu(X) \le 1$, the
Voronoi-weighted sum of cell suprema is bounded by $L_j \sup_{x \in X} Z_n(x)$. -/
theorem voronoi_sum_sSup_le_sSup {E_u E_x : Type*}
    [NormedAddCommGroup E_u] [NormedAddCommGroup E_x] [MeasurableSpace E_x]
    [OpensMeasurableSpace E_x]
    {μ : Measure E_x} {X : Set E_x} (hX_meas : MeasurableSet X) (hμX : μ X ≠ ⊤)
    (hμX_le : μ.real X ≤ 1)
    {L_j : ℝ} (hLj : 0 ≤ L_j)
    (u : ℕ → E_u) (xSeq : ℕ → E_x) (n : ℕ)
    (hBdd : BddAbove (nnDist u xSeq n '' X)) :
    L_j * ∑ i ∈ Finset.range n,
        μ.real (voronoiCell X u xSeq n i) * sSup (nnDist u xSeq n '' voronoiCell X u xSeq n i) ≤
      L_j * sSup (nnDist u xSeq n '' X) := by
  by_cases hX_ne : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hX_ne
    have hsSup_nonneg : 0 ≤ sSup (nnDist u xSeq n '' X) :=
      (nnDist_nonneg u xSeq n x₀).trans (le_csSup hBdd ⟨x₀, hx₀, rfl⟩)
    let M : ℕ → Set E_x := voronoiCell X u xSeq n
    have hM_sub : ∀ i, M i ⊆ X := fun i ↦ voronoiCell_subset X u xSeq n i
    have hM_meas : ∀ i ∈ Finset.range n, MeasurableSet (M i) :=
      fun i _ ↦ measurableSet_voronoiCell hX_meas u xSeq n i
    have hterm : ∀ i ∈ Finset.range n,
        μ.real (M i) * sSup (nnDist u xSeq n '' M i) ≤
          μ.real (M i) * sSup (nnDist u xSeq n '' X) := by
      intro i _
      by_cases hMi : (M i).Nonempty
      · refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        exact csSup_le_csSup hBdd (hMi.image _) (Set.image_mono (hM_sub i))
      · rw [Set.not_nonempty_iff_eq_empty] at hMi
        simp [hMi]
    have hsum_measure : ∑ i ∈ Finset.range n, μ.real (M i) ≤ 1 := by
      have hdisj := pairwiseDisjoint_voronoiCell X u xSeq n
      have hunion_sub : (⋃ i ∈ Finset.range n, M i) ⊆ X :=
        Set.iUnion₂_subset fun i _ ↦ hM_sub i
      have hfin : ∀ i ∈ Finset.range n, μ (M i) ≠ ⊤ :=
        fun i _ ↦ (lt_of_le_of_lt (measure_mono (hM_sub i)) hμX.lt_top).ne
      calc ∑ i ∈ Finset.range n, μ.real (M i)
        _ = μ.real (⋃ i ∈ Finset.range n, M i) :=
            (measureReal_biUnion_finset hdisj hM_meas hfin).symm
        _ ≤ μ.real X := measureReal_mono hunion_sub hμX
        _ ≤ 1 := hμX_le
    calc L_j * ∑ i ∈ Finset.range n, μ.real (M i) * sSup (nnDist u xSeq n '' M i)
      _ ≤ L_j * ∑ i ∈ Finset.range n, μ.real (M i) * sSup (nnDist u xSeq n '' X) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hLj
      _ = L_j * ((∑ i ∈ Finset.range n, μ.real (M i)) * sSup (nnDist u xSeq n '' X)) := by
          rw [Finset.sum_mul]
      _ ≤ L_j * (1 * sSup (nnDist u xSeq n '' X)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_measure hsSup_nonneg) hLj
      _ = L_j * sSup (nnDist u xSeq n '' X) := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hX_ne
    subst hX_ne
    have hM_empty : ∀ i, voronoiCell (∅ : Set E_x) u xSeq n i = ∅ :=
      fun i ↦ Set.subset_empty_iff.mp (voronoiCell_subset ∅ u xSeq n i)
    simp [hM_empty]

/-- Combined exact-weight Voronoi online error bound
$\Vert \nabla J(u_n) - \hat{G}_n \Vert \le L_j \sup_{x \in X} Z_n(x)$ for a sub-probability
measure $\mu$ with $\mu(X) \le 1$. -/
theorem norm_integral_sub_csgGradEst_le_sSup {E_u E_x : Type*}
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] [CompleteSpace E_u]
    [NormedAddCommGroup E_x] [MeasurableSpace E_x] [OpensMeasurableSpace E_x]
    {μ : Measure E_x} {X : Set E_x} (hX_meas : MeasurableSet X) (hμX : μ X ≠ ⊤)
    (hμX_le : μ.real X ≤ 1)
    {grad₁j : E_u → E_x → E_u} {L_j : ℝ} (hLj : 0 ≤ L_j)
    (hLip : ∀ u₁ u₂ x₁ x₂, ‖grad₁j u₁ x₁ - grad₁j u₂ x₂‖ ≤ L_j * (‖u₁ - u₂‖ + ‖x₁ - x₂‖))
    {u : ℕ → E_u} {xSeq : ℕ → E_x} {n : ℕ}
    (hInt : IntegrableOn (grad₁j (u n)) X μ)
    (hPart : μ (X \ ⋃ i ∈ Finset.range n, voronoiCell X u xSeq n i) = 0)
    (hBdd : BddAbove (nnDist u xSeq n '' X)) :
    ‖(∫ x in X, grad₁j (u n) x ∂μ) -
      csgGradEst (fun i ↦ μ.real (voronoiCell X u xSeq n i)) grad₁j u xSeq n‖ ≤
      L_j * sSup (nnDist u xSeq n '' X) :=
  (norm_integral_sub_csgGradEst_le_voronoi hX_meas hμX hLj hLip hInt hPart hBdd).trans
    (voronoi_sum_sSup_le_sSup hX_meas hμX hμX_le hLj u xSeq n hBdd)

/-- Sample-maximum lower bound on the supremum nearest-neighbor distance:
$\max_{k < n} Z_n(x_k) \le \sup_{x \in X} Z_n(x)$ whenever $x_k \in X$ for all $k < n$. -/
theorem sampleMax_nnDist_le_sSup {E_u E_x : Type*}
    [NormedAddCommGroup E_u] [NormedAddCommGroup E_x]
    {X : Set E_x} {u : ℕ → E_u} {xSeq : ℕ → E_x} {n : ℕ} (hn : 0 < n)
    (hxSeq : ∀ k < n, xSeq k ∈ X) (hBdd : BddAbove (nnDist u xSeq n '' X)) :
    (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne')
      (fun k ↦ nnDist u xSeq n (xSeq k)) ≤ sSup (nnDist u xSeq n '' X) :=
  Finset.sup'_le _ _ fun k hk ↦
    le_csSup hBdd ⟨xSeq k, hxSeq k (Finset.mem_range.mp hk), rfl⟩

/-! ### Nested-Expectation Two-Level Gradient Error Decomposition -/

/-- Two-level inner estimator difference decomposition: bounds $|\hat{f}_n - \hat{f}_k|$ via
the triangle inequality and Lipschitz continuity of $f_2$. -/
theorem nestedEstimatorDiff_bound {E_u : Type*} [NormedAddCommGroup E_u]
    {u : ℕ → E_u} {f f_hat supZ₂ dW₂ : ℕ → ℝ} {L_f₂ C₂ : ℝ} {n k : ℕ}
    (hLf₂ : L_f₂ ≤ C₂)
    (hn : |f_hat n - f n| ≤ C₂ * (supZ₂ n + dW₂ n))
    (hk : |f_hat k - f k| ≤ C₂ * (supZ₂ k + dW₂ k))
    (hLip : |f n - f k| ≤ L_f₂ * ‖u n - u k‖) :
    |f_hat n - f_hat k| ≤ C₂ * (‖u n - u k‖ + supZ₂ n + supZ₂ k + dW₂ n + dW₂ k) := by
  have hLip' : |f n - f k| ≤ C₂ * ‖u n - u k‖ :=
    hLip.trans (mul_le_mul_of_nonneg_right hLf₂ (norm_nonneg _))
  calc |f_hat n - f_hat k|
    _ = |(f_hat n - f n) + (f n - f k) - (f_hat k - f k)| := by ring_nf
    _ ≤ |(f_hat n - f n) + (f n - f k)| + |f_hat k - f k| := abs_sub _ _
    _ ≤ |f_hat n - f n| + |f n - f k| + |f_hat k - f k| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ C₂ * (supZ₂ n + dW₂ n) + C₂ * ‖u n - u k‖ + C₂ * (supZ₂ k + dW₂ k) := by linarith
    _ = C₂ * (‖u n - u k‖ + supZ₂ n + supZ₂ k + dW₂ n + dW₂ k) := by ring

/-- Combined two-level nested-expectation gradient error bound: inserts the inner estimator
difference bound and comparability of $\sup_{y \in X_2} Z_k(y)$ and $d_W(\mu_2, \nu_k^\alpha)$
into the outer gradient approximation inequality. -/
theorem twoLevelGradError_bound {E_u E_x₁ : Type*}
    [NormedAddCommGroup E_u] [NormedAddCommGroup E_x₁]
    {X₁ : Set E_x₁} (hX₁ : X₁.Nonempty)
    {u : ℕ → E_u} {xSeq₁ : ℕ → E_x₁} {n : ℕ} (hn : 0 < n)
    (hBdd₁ : BddAbove (nnDist u xSeq₁ n '' X₁))
    {gradJ_un G_hat_n : E_u}
    {f f_hat dW₁ supZ₂ dW₂ : ℕ → ℝ}
    {C₁ L_f₂ C₂ C₃ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hLf₂ : L_f₂ ≤ C₂)
    (hdW₁ : 0 ≤ dW₁ n) (hsupZ₂ : 0 ≤ supZ₂ n) (hdW₂ : 0 ≤ dW₂ n)
    (hOuter : ‖gradJ_un - G_hat_n‖ ≤
      C₁ * (dW₁ n + sSup ((fun x ↦
        (Finset.range n).inf' (Finset.nonempty_range_iff.mpr hn.ne')
          (fun k ↦ ‖u n - u k‖ + ‖x - xSeq₁ k‖ + |f_hat n - f_hat k|)) '' X₁)))
    (hfn : |f_hat n - f n| ≤ C₂ * (supZ₂ n + dW₂ n))
    (hfk : ∀ k < n, |f_hat k - f k| ≤ C₂ * (supZ₂ k + dW₂ k))
    (hLip : ∀ k < n, |f n - f k| ≤ L_f₂ * ‖u n - u k‖)
    (hCompZ : ∀ k < n, supZ₂ k ≤ C₃ * supZ₂ n)
    (hCompW : ∀ k < n, dW₂ k ≤ C₃ * dW₂ n) :
    ‖gradJ_un - G_hat_n‖ ≤
      C₁ * (1 + C₂ + C₂ * C₃) *
        (dW₁ n + dW₂ n + sSup (nnDist u xSeq₁ n '' X₁) + supZ₂ n) := by
  let hne := Finset.nonempty_range_iff.mpr hn.ne'
  have h1C₂_pos : 0 < 1 + C₂ := by linarith
  have hinner_x : ∀ x ∈ X₁,
      (Finset.range n).inf' hne
        (fun k ↦ ‖u n - u k‖ + ‖x - xSeq₁ k‖ + |f_hat n - f_hat k|) ≤
      (1 + C₂) * nnDist u xSeq₁ n x + C₂ * (1 + C₃) * (supZ₂ n + dW₂ n) := by
    intro x _
    have hk_le : ∀ k ∈ Finset.range n,
        ((Finset.range n).inf' hne
          (fun j ↦ ‖u n - u j‖ + ‖x - xSeq₁ j‖ + |f_hat n - f_hat j|) -
          C₂ * (1 + C₃) * (supZ₂ n + dW₂ n)) / (1 + C₂) ≤
        ‖u n - u k‖ + ‖x - xSeq₁ k‖ := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hdiff := nestedEstimatorDiff_bound hLf₂ hfn (hfk k hk_lt) (hLip k hk_lt)
      have hcompZ := hCompZ k hk_lt
      have hcompW := hCompW k hk_lt
      have hinf_le :
          (Finset.range n).inf' hne
            (fun j ↦ ‖u n - u j‖ + ‖x - xSeq₁ j‖ + |f_hat n - f_hat j|) ≤
          ‖u n - u k‖ + ‖x - xSeq₁ k‖ + |f_hat n - f_hat k| :=
        Finset.inf'_le _ hk
      have hcomb : ‖u n - u k‖ + ‖x - xSeq₁ k‖ + |f_hat n - f_hat k| ≤
          (1 + C₂) * (‖u n - u k‖ + ‖x - xSeq₁ k‖) + C₂ * (1 + C₃) * (supZ₂ n + dW₂ n) := by
        nlinarith [norm_nonneg (x - xSeq₁ k)]
      rw [div_le_iff₀ h1C₂_pos]
      linarith
    have hle_nn :
        ((Finset.range n).inf' hne
          (fun j ↦ ‖u n - u j‖ + ‖x - xSeq₁ j‖ + |f_hat n - f_hat j|) -
          C₂ * (1 + C₃) * (supZ₂ n + dW₂ n)) / (1 + C₂) ≤
        nnDist u xSeq₁ n x := by
      rw [nnDist_of_pos u xSeq₁ hn]
      exact Finset.le_inf' _ _ hk_le
    rw [div_le_iff₀ h1C₂_pos] at hle_nn
    linarith
  have hsSup_le :
      sSup ((fun x ↦ (Finset.range n).inf' hne
        (fun k ↦ ‖u n - u k‖ + ‖x - xSeq₁ k‖ + |f_hat n - f_hat k|)) '' X₁) ≤
      (1 + C₂) * sSup (nnDist u xSeq₁ n '' X₁) + C₂ * (1 + C₃) * (supZ₂ n + dW₂ n) := by
    refine csSup_le (hX₁.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hinner_x x hx).trans (by
      gcongr
      exact le_csSup hBdd₁ ⟨x, hx, rfl⟩)
  obtain ⟨x₀, hx₀⟩ := hX₁
  have hsSup₁_nonneg : 0 ≤ sSup (nnDist u xSeq₁ n '' X₁) :=
    (nnDist_nonneg u xSeq₁ n x₀).trans (le_csSup hBdd₁ ⟨x₀, hx₀, rfl⟩)
  have hC₂C₃ : 0 ≤ C₂ * C₃ := mul_nonneg hC₂ hC₃
  have hcombine :
      dW₁ n + ((1 + C₂) * sSup (nnDist u xSeq₁ n '' X₁) + C₂ * (1 + C₃) * (supZ₂ n + dW₂ n)) ≤
        (1 + C₂ + C₂ * C₃) * (dW₁ n + dW₂ n + sSup (nnDist u xSeq₁ n '' X₁) + supZ₂ n) := by
    nlinarith
  calc ‖gradJ_un - G_hat_n‖
    _ ≤ C₁ * (dW₁ n + sSup ((fun x ↦ (Finset.range n).inf' hne
          (fun k ↦ ‖u n - u k‖ + ‖x - xSeq₁ k‖ + |f_hat n - f_hat k|)) '' X₁)) := hOuter
    _ ≤ C₁ * (dW₁ n + ((1 + C₂) * sSup (nnDist u xSeq₁ n '' X₁) +
          C₂ * (1 + C₃) * (supZ₂ n + dW₂ n))) := by
        gcongr
    _ ≤ C₁ * ((1 + C₂ + C₂ * C₃) *
          (dW₁ n + dW₂ n + sSup (nnDist u xSeq₁ n '' X₁) + supZ₂ n)) :=
        mul_le_mul_of_nonneg_left hcombine hC₁
    _ = C₁ * (1 + C₂ + C₂ * C₃) *
          (dW₁ n + dW₂ n + sSup (nnDist u xSeq₁ n '' X₁) + supZ₂ n) := by ring

/-! ### General `ν_n`-Weighted Voronoi Identity, `W_1 + ∫ Z_n` Bound, and Two-Level Estimators -/

/-- General `ν_n`-weighted Voronoi identity: when the strict Voronoi cells `{M_i}_{i < n}`
partition `X` up to a `μ`-null set and `α_i = ν_n.real (M_i)`, the gradient approximation error
decomposes into cellwise differences between `μ`-integrals and `ν_n`-weighted evaluations. -/
theorem norm_integral_sub_csgGradEst_eq_voronoi_sum {E_u E_x : Type*}
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
    [NormedAddCommGroup E_x] [MeasurableSpace E_x] [OpensMeasurableSpace E_x]
    {μ ν_n : Measure E_x} {X : Set E_x} (hX_meas : MeasurableSet X)
    (grad₁j : E_u → E_x → E_u) (u : ℕ → E_u) (xSeq : ℕ → E_x) (n : ℕ)
    (hInt : IntegrableOn (grad₁j (u n)) X μ)
    (hPart : μ (X \ ⋃ i ∈ Finset.range n, voronoiCell X u xSeq n i) = 0) :
    ‖(∫ x in X, grad₁j (u n) x ∂μ) -
      csgGradEst (fun i ↦ ν_n.real (voronoiCell X u xSeq n i)) grad₁j u xSeq n‖ =
      ‖∑ i ∈ Finset.range n,
        ((∫ x in voronoiCell X u xSeq n i, grad₁j (u n) x ∂μ) -
          ν_n.real (voronoiCell X u xSeq n i) • grad₁j (u i) (xSeq i))‖ := by
  let M : ℕ → Set E_x := voronoiCell X u xSeq n
  have hM_sub : ∀ i, M i ⊆ X := fun i ↦ voronoiCell_subset X u xSeq n i
  have hM_meas : ∀ i ∈ Finset.range n, MeasurableSet (M i) :=
    fun i _ ↦ measurableSet_voronoiCell hX_meas u xSeq n i
  have hUnion_sub : (⋃ i ∈ Finset.range n, M i) ⊆ X :=
    Set.iUnion₂_subset fun i _ ↦ hM_sub i
  have hae_eq : (⋃ i ∈ Finset.range n, M i) =ᵐ[μ] X :=
    ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hUnion_sub, measure_empty], hPart⟩
  have hint_eq : (∫ x in X, grad₁j (u n) x ∂μ) =
      ∑ i ∈ Finset.range n, ∫ x in M i, grad₁j (u n) x ∂μ := by
    rw [← setIntegral_congr_set hae_eq,
      integral_biUnion_finset (Finset.range n) hM_meas
        (pairwiseDisjoint_voronoiCell X u xSeq n)
        (fun i _ ↦ hInt.mono_set (hM_sub i))]
  rw [csgGradEst_apply, hint_eq, ← Finset.sum_sub_distrib]

/-- Empirical / discrete weighted measure
`ν_n = ∑ k < n, ENNReal.ofReal (α k) • Measure.dirac (x_k)`
associated to CSG integration weights `α` and sample locations `xSeq`. -/
@[expose] noncomputable def csgSampleMeasure {E_x : Type*} [MeasurableSpace E_x]
    (α : ℕ → ℝ) (xSeq : ℕ → E_x) (n : ℕ) : Measure E_x :=
  ∑ k ∈ Finset.range n, ENNReal.ofReal (α k) • Measure.dirac (xSeq k)

theorem csgSampleMeasure_def {E_x : Type*} [MeasurableSpace E_x]
    (α : ℕ → ℝ) (xSeq : ℕ → E_x) (n : ℕ) :
    csgSampleMeasure α xSeq n =
      ∑ k ∈ Finset.range n, ENNReal.ofReal (α k) • Measure.dirac (xSeq k) := rfl

@[simp]
theorem csgSampleMeasure_apply {E_x : Type*} [MeasurableSpace E_x]
    (α : ℕ → ℝ) (xSeq : ℕ → E_x) (n : ℕ) :
    csgSampleMeasure α xSeq n =
      ∑ k ∈ Finset.range n, ENNReal.ofReal (α k) • Measure.dirac (xSeq k) := rfl

/-- Vector-valued Kantorovich-Rubinstein + weighted step-deviation gradient approximation bound:
for nonnegative weights `α` and a jointly `L_j`-Lipschitz partial gradient `grad₁j`, the
gradient approximation error satisfies
`‖∫ x, grad₁j (u n) x ∂μ - csgGradEst α grad₁j u xSeq n‖ ≤
  L_j * ((∑ k ∈ Finset.range n, α k * ‖u n - u k‖) +
    (TauCeti.wassersteinEDist 1 μ (csgSampleMeasure α xSeq n)).toReal)`. -/
theorem norm_integral_sub_csgGradEst_le_wasserstein_add_weighted_step {E_u E_x : Type*}
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] [CompleteSpace E_u]
    [NormedAddCommGroup E_x] [MeasurableSpace E_x] [BorelSpace E_x]
    {μ : Measure E_x}
    {grad₁j : E_u → E_x → E_u} {L_j : ℝ} (hLj : 0 < L_j)
    (hLip : ∀ u₁ u₂ x₁ x₂, ‖grad₁j u₁ x₁ - grad₁j u₂ x₂‖ ≤ L_j * (‖u₁ - u₂‖ + ‖x₁ - x₂‖))
    {u : ℕ → E_u} {xSeq : ℕ → E_x} {α : ℕ → ℝ} {n : ℕ}
    (hα_nn : ∀ k < n, 0 ≤ α k)
    (hInt_grad : Integrable (grad₁j (u n)) μ)
    (hW1 : TauCeti.wassersteinEDist 1 μ (csgSampleMeasure α xSeq n) ≠ ⊤) :
    ‖(∫ x, grad₁j (u n) x ∂μ) - csgGradEst α grad₁j u xSeq n‖ ≤
      L_j * ((∑ k ∈ Finset.range n, α k * ‖u n - u k‖) +
        (TauCeti.wassersteinEDist 1 μ (csgSampleMeasure α xSeq n)).toReal) := by
  let ν_n : Measure E_x := csgSampleMeasure α xSeq n
  let err : E_u := (∫ x, grad₁j (u n) x ∂μ) - csgGradEst α grad₁j u xSeq n
  obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector'' ℝ err
  have hℓ_grad_int : Integrable (fun x ↦ ℓ (grad₁j (u n) x)) μ := ℓ.integrable_comp hInt_grad
  have hℓ_int_comm : ℓ (∫ x, grad₁j (u n) x ∂μ) = ∫ x, ℓ (grad₁j (u n) x) ∂μ :=
    (ℓ.integral_comp_comm hInt_grad).symm
  have hℓ_est : ℓ (csgGradEst α grad₁j u xSeq n) =
      ∑ k ∈ Finset.range n, α k * ℓ (grad₁j (u k) (xSeq k)) := by
    rw [csgGradEst_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  let g : E_x → ℝ := fun x ↦ ℓ (grad₁j (u n) x) / L_j
  have hg_lip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have hsub : g x - g y = ℓ (grad₁j (u n) x - grad₁j (u n) y) / L_j := by
      simp only [g, map_sub, sub_div]
    rw [hsub, abs_div, abs_of_pos hLj, div_le_iff₀ hLj]
    calc |ℓ (grad₁j (u n) x - grad₁j (u n) y)|
      _ ≤ ‖ℓ‖ * ‖grad₁j (u n) x - grad₁j (u n) y‖ := ℓ.le_opNorm _
      _ ≤ 1 * (L_j * (‖u n - u n‖ + ‖x - y‖)) :=
          mul_le_mul hℓ_norm (hLip (u n) (u n) x y) (norm_nonneg _) zero_le_one
      _ = L_j * ‖x - y‖ := by simp
      _ = ‖x - y‖ * L_j := mul_comm _ _
  have hν_int_aux : ∀ (m : ℕ) (f : E_x → ℝ),
      Integrable f (∑ k ∈ Finset.range m, ENNReal.ofReal (α k) • Measure.dirac (xSeq k)) := by
    intro m f
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact ih.add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hν_int : ∀ f : E_x → ℝ, Integrable f ν_n := fun f ↦ hν_int_aux n f
  have hν_integral_aux : ∀ (m : ℕ) (f : E_x → ℝ),
      (∀ k < m, 0 ≤ α k) →
      (∫ x, f x ∂∑ k ∈ Finset.range m, ENNReal.ofReal (α k) • Measure.dirac (xSeq k)) =
        ∑ k ∈ Finset.range m, α k * f (xSeq k) := by
    intro m f hαm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        integral_add_measure (hν_int_aux k f)
          ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
        ih (fun j hj ↦ hαm j (Nat.lt_succ_of_lt hj)),
        integral_smul_measure, integral_dirac, smul_eq_mul,
        ENNReal.toReal_ofReal (hαm k (Nat.lt_succ_self k))]
  have hν_integral : ∀ f : E_x → ℝ, ∫ x, f x ∂ν_n = ∑ k ∈ Finset.range n, α k * f (xSeq k) :=
    fun f ↦ hν_integral_aux n f hα_nn
  have hkr : (∫ x, g x ∂μ) - (∫ x, g x ∂ν_n) ≤
      (TauCeti.wassersteinEDist 1 μ ν_n).toReal := by
    have hofReal := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      hg_lip (hℓ_grad_int.div_const L_j) (hν_int g)
    exact (ENNReal.ofReal_le_iff_le_toReal hW1).1 hofReal
  have hkr_scaled : (∫ x, ℓ (grad₁j (u n) x) ∂μ) - (∫ x, ℓ (grad₁j (u n) x) ∂ν_n) ≤
      L_j * (TauCeti.wassersteinEDist 1 μ ν_n).toReal := by
    have hg_mu : ∫ x, g x ∂μ = (∫ x, ℓ (grad₁j (u n) x) ∂μ) / L_j := by
      simp only [g, integral_div]
    have hg_nu : ∫ x, g x ∂ν_n = (∫ x, ℓ (grad₁j (u n) x) ∂ν_n) / L_j := by
      simp only [g, integral_div]
    rw [hg_mu, hg_nu, ← sub_div, div_le_iff₀ hLj] at hkr
    linarith
  have hdisc_diff : (∫ x, ℓ (grad₁j (u n) x) ∂ν_n) - ℓ (csgGradEst α grad₁j u xSeq n) ≤
      L_j * ∑ k ∈ Finset.range n, α k * ‖u n - u k‖ := by
    rw [hν_integral, hℓ_est, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hαk : 0 ≤ α k := hα_nn k hk_lt
    have hsub : ℓ (grad₁j (u n) (xSeq k)) - ℓ (grad₁j (u k) (xSeq k)) ≤
        L_j * ‖u n - u k‖ := by
      rw [← map_sub]
      calc ℓ (grad₁j (u n) (xSeq k) - grad₁j (u k) (xSeq k))
        _ ≤ ‖ℓ (grad₁j (u n) (xSeq k) - grad₁j (u k) (xSeq k))‖ := Real.le_norm_self _
        _ ≤ ‖ℓ‖ * ‖grad₁j (u n) (xSeq k) - grad₁j (u k) (xSeq k)‖ := ℓ.le_opNorm _
        _ ≤ 1 * (L_j * (‖u n - u k‖ + ‖xSeq k - xSeq k‖)) :=
            mul_le_mul hℓ_norm (hLip (u n) (u k) (xSeq k) (xSeq k)) (norm_nonneg _) zero_le_one
        _ = L_j * ‖u n - u k‖ := by simp
    have hmul : α k * (ℓ (grad₁j (u n) (xSeq k)) - ℓ (grad₁j (u k) (xSeq k))) ≤
        α k * (L_j * ‖u n - u k‖) :=
      mul_le_mul_of_nonneg_left hsub hαk
    linarith
  calc ‖err‖
    _ = ℓ err := hℓ_apply.symm
    _ = ℓ (∫ x, grad₁j (u n) x ∂μ) - ℓ (csgGradEst α grad₁j u xSeq n) := map_sub _ _ _
    _ = ((∫ x, ℓ (grad₁j (u n) x) ∂μ) - (∫ x, ℓ (grad₁j (u n) x) ∂ν_n)) +
          ((∫ x, ℓ (grad₁j (u n) x) ∂ν_n) - ℓ (csgGradEst α grad₁j u xSeq n)) := by
        rw [hℓ_int_comm]; ring
    _ ≤ L_j * (TauCeti.wassersteinEDist 1 μ ν_n).toReal +
          L_j * ∑ k ∈ Finset.range n, α k * ‖u n - u k‖ :=
        add_le_add hkr_scaled hdisc_diff
    _ = L_j * ((∑ k ∈ Finset.range n, α k * ‖u n - u k‖) +
          (TauCeti.wassersteinEDist 1 μ ν_n).toReal) := by
        ring

/-- Voronoi-weighted Kantorovich-Rubinstein + nearest-neighbor gradient error bound:
when `α_i = ν_n(M_i)` for a finite measure `ν_n` concentrated on the strict Voronoi cells
`{M_i}_{i < n}` in `X`,
`‖∫ x, grad₁j (u n) x ∂μ - csgGradEst α grad₁j u xSeq n‖ ≤
  L_j * ((∫ x, nnDist u xSeq n x ∂μ) +
    (TauCeti.wassersteinEDist 1 μ ν_n).toReal +
    (TauCeti.wassersteinEDist 1 ν_n μ).toReal)`. -/
theorem norm_integral_sub_csgGradEst_le_wasserstein_add_integral_nnDist {E_u E_x : Type*}
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] [CompleteSpace E_u]
    [NormedAddCommGroup E_x] [MeasurableSpace E_x] [OpensMeasurableSpace E_x]
    {μ ν_n : Measure E_x} {X : Set E_x} (hX_meas : MeasurableSet X) (hνX : ν_n X ≠ ⊤)
    (hν_compl : ν_n Xᶜ = 0)
    {grad₁j : E_u → E_x → E_u} {L_j : ℝ} (hLj : 0 < L_j)
    (hLip : ∀ u₁ u₂ x₁ x₂, ‖grad₁j u₁ x₁ - grad₁j u₂ x₂‖ ≤ L_j * (‖u₁ - u₂‖ + ‖x₁ - x₂‖))
    {u : ℕ → E_u} {xSeq : ℕ → E_x} {n : ℕ}
    (hPart : ν_n (X \ ⋃ i ∈ Finset.range n, voronoiCell X u xSeq n i) = 0)
    (hInt_grad_μ : Integrable (grad₁j (u n)) μ)
    (hInt_grad_ν : Integrable (grad₁j (u n)) ν_n)
    (hInt_nn_μ : Integrable (nnDist u xSeq n) μ)
    (hInt_nn_ν : Integrable (nnDist u xSeq n) ν_n)
    (hW1 : TauCeti.wassersteinEDist 1 μ ν_n ≠ ⊤)
    (hW1_symm : TauCeti.wassersteinEDist 1 ν_n μ ≠ ⊤) :
    ‖(∫ x, grad₁j (u n) x ∂μ) -
      csgGradEst (fun i ↦ ν_n.real (voronoiCell X u xSeq n i)) grad₁j u xSeq n‖ ≤
      L_j * ((∫ x, nnDist u xSeq n x ∂μ) +
        (TauCeti.wassersteinEDist 1 μ ν_n).toReal +
        (TauCeti.wassersteinEDist 1 ν_n μ).toReal) := by
  let M : ℕ → Set E_x := voronoiCell X u xSeq n
  let err : E_u :=
    (∫ x, grad₁j (u n) x ∂μ) - csgGradEst (fun i ↦ ν_n.real (M i)) grad₁j u xSeq n
  obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector'' ℝ err
  have hℓ_grad_int_μ : Integrable (fun x ↦ ℓ (grad₁j (u n) x)) μ :=
    ℓ.integrable_comp hInt_grad_μ
  have hℓ_grad_int_ν : Integrable (fun x ↦ ℓ (grad₁j (u n) x)) ν_n :=
    ℓ.integrable_comp hInt_grad_ν
  have hℓ_int_comm : ℓ (∫ x, grad₁j (u n) x ∂μ) = ∫ x, ℓ (grad₁j (u n) x) ∂μ :=
    (ℓ.integral_comp_comm hInt_grad_μ).symm
  have hℓ_est : ℓ (csgGradEst (fun i ↦ ν_n.real (M i)) grad₁j u xSeq n) =
      ∑ i ∈ Finset.range n, ν_n.real (M i) * ℓ (grad₁j (u i) (xSeq i)) := by
    rw [csgGradEst_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  let g : E_x → ℝ := fun x ↦ ℓ (grad₁j (u n) x) / L_j
  have hg_lip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have hsub : g x - g y = ℓ (grad₁j (u n) x - grad₁j (u n) y) / L_j := by
      simp only [g, map_sub, sub_div]
    rw [hsub, abs_div, abs_of_pos hLj, div_le_iff₀ hLj]
    calc |ℓ (grad₁j (u n) x - grad₁j (u n) y)|
      _ ≤ ‖ℓ‖ * ‖grad₁j (u n) x - grad₁j (u n) y‖ := ℓ.le_opNorm _
      _ ≤ 1 * (L_j * (‖u n - u n‖ + ‖x - y‖)) :=
          mul_le_mul hℓ_norm (hLip (u n) (u n) x y) (norm_nonneg _) zero_le_one
      _ = L_j * ‖x - y‖ := by simp
      _ = ‖x - y‖ * L_j := mul_comm _ _
  have hkr : (∫ x, g x ∂μ) - (∫ x, g x ∂ν_n) ≤
      (TauCeti.wassersteinEDist 1 μ ν_n).toReal := by
    have hofReal := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      hg_lip (hℓ_grad_int_μ.div_const L_j) (hℓ_grad_int_ν.div_const L_j)
    exact (ENNReal.ofReal_le_iff_le_toReal hW1).1 hofReal
  have hkr_scaled : (∫ x, ℓ (grad₁j (u n) x) ∂μ) - (∫ x, ℓ (grad₁j (u n) x) ∂ν_n) ≤
      L_j * (TauCeti.wassersteinEDist 1 μ ν_n).toReal := by
    have hg_mu : ∫ x, g x ∂μ = (∫ x, ℓ (grad₁j (u n) x) ∂μ) / L_j := by
      simp only [g, integral_div]
    have hg_nu : ∫ x, g x ∂ν_n = (∫ x, ℓ (grad₁j (u n) x) ∂ν_n) / L_j := by
      simp only [g, integral_div]
    rw [hg_mu, hg_nu, ← sub_div, div_le_iff₀ hLj] at hkr
    linarith
  have hM_sub : ∀ i, M i ⊆ X := fun i ↦ voronoiCell_subset X u xSeq n i
  have hM_meas : ∀ i ∈ Finset.range n, MeasurableSet (M i) :=
    fun i _ ↦ measurableSet_voronoiCell hX_meas u xSeq n i
  have hae_univ : (⋃ i ∈ Finset.range n, M i) =ᵐ[ν_n] Set.univ := by
    refine ae_eq_set.mpr ⟨by simp, ?_⟩
    have hsub : Set.univ \ ⋃ i ∈ Finset.range n, M i ⊆
        Xᶜ ∪ (X \ ⋃ i ∈ Finset.range n, M i) := by
      intro x _
      by_cases hx : x ∈ X
      · exact Or.inr ⟨hx, by simp_all⟩
      · exact Or.inl hx
    exact measure_mono_null hsub (measure_union_null hν_compl hPart)
  have hνM_lt : ∀ i, ν_n (M i) < ⊤ :=
    fun i ↦ lt_of_le_of_lt (measure_mono (hM_sub i)) hνX.lt_top
  have hcell_bound : ∀ i ∈ Finset.range n,
      (∫ x in M i, ℓ (grad₁j (u n) x) ∂ν_n) - ν_n.real (M i) * ℓ (grad₁j (u i) (xSeq i)) ≤
        ∫ x in M i, L_j * nnDist u xSeq n x ∂ν_n := by
    intro i hi
    have hconst : ν_n.real (M i) * ℓ (grad₁j (u i) (xSeq i)) =
        ∫ _ in M i, ℓ (grad₁j (u i) (xSeq i)) ∂ν_n := by
      rw [setIntegral_const, smul_eq_mul]
    rw [hconst, ← integral_sub hℓ_grad_int_ν.integrableOn (integrableOn_const (hνM_lt i).ne)]
    refine setIntegral_mono_on
      (hℓ_grad_int_ν.integrableOn.sub (integrableOn_const (hνM_lt i).ne))
      (hInt_nn_ν.const_mul L_j).integrableOn (hM_meas i hi) fun x hx ↦ ?_
    rw [← map_sub]
    calc ℓ (grad₁j (u n) x - grad₁j (u i) (xSeq i))
      _ ≤ ‖ℓ (grad₁j (u n) x - grad₁j (u i) (xSeq i))‖ := Real.le_norm_self _
      _ ≤ ‖ℓ‖ * ‖grad₁j (u n) x - grad₁j (u i) (xSeq i)‖ := ℓ.le_opNorm _
      _ ≤ 1 * (L_j * (‖u n - u i‖ + ‖x - xSeq i‖)) :=
          mul_le_mul hℓ_norm (hLip (u n) (u i) x (xSeq i)) (norm_nonneg _) zero_le_one
      _ = L_j * nnDist u xSeq n x := by rw [one_mul, nnDist_eq_of_mem_voronoiCell hx]
  have hnu_diff : (∫ x, ℓ (grad₁j (u n) x) ∂ν_n) -
      ℓ (csgGradEst (fun i ↦ ν_n.real (M i)) grad₁j u xSeq n) ≤
      L_j * ∫ x, nnDist u xSeq n x ∂ν_n := by
    have hint_grad_eq : ∫ x, ℓ (grad₁j (u n) x) ∂ν_n =
        ∑ i ∈ Finset.range n, ∫ x in M i, ℓ (grad₁j (u n) x) ∂ν_n := by
      rw [← setIntegral_univ, ← setIntegral_congr_set hae_univ,
        integral_biUnion_finset (Finset.range n) hM_meas
          (pairwiseDisjoint_voronoiCell X u xSeq n)
          (fun i _ ↦ hℓ_grad_int_ν.integrableOn)]
    have hint_nn_eq : L_j * ∫ x, nnDist u xSeq n x ∂ν_n =
        ∑ i ∈ Finset.range n, ∫ x in M i, L_j * nnDist u xSeq n x ∂ν_n := by
      rw [← integral_const_mul, ← setIntegral_univ, ← setIntegral_congr_set hae_univ,
        integral_biUnion_finset (Finset.range n) hM_meas
          (pairwiseDisjoint_voronoiCell X u xSeq n)
          (fun i _ ↦ (hInt_nn_ν.const_mul L_j).integrableOn)]
    rw [hint_grad_eq, hℓ_est, hint_nn_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hcell_bound
  have hkr_nn : (∫ x, nnDist u xSeq n x ∂ν_n) - (∫ x, nnDist u xSeq n x ∂μ) ≤
      (TauCeti.wassersteinEDist 1 ν_n μ).toReal := by
    have hofReal := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (lipschitzWith_nnDist u xSeq n) hInt_nn_ν hInt_nn_μ
    exact (ENNReal.ofReal_le_iff_le_toReal hW1_symm).1 hofReal
  have hkr_nn_scaled : L_j * ∫ x, nnDist u xSeq n x ∂ν_n ≤
      L_j * ((∫ x, nnDist u xSeq n x ∂μ) + (TauCeti.wassersteinEDist 1 ν_n μ).toReal) := by
    have hle : ∫ x, nnDist u xSeq n x ∂ν_n ≤
        (∫ x, nnDist u xSeq n x ∂μ) + (TauCeti.wassersteinEDist 1 ν_n μ).toReal := by
      linarith
    exact mul_le_mul_of_nonneg_left hle hLj.le
  calc ‖err‖
    _ = ℓ err := hℓ_apply.symm
    _ = ℓ (∫ x, grad₁j (u n) x ∂μ) -
          ℓ (csgGradEst (fun i ↦ ν_n.real (M i)) grad₁j u xSeq n) := map_sub _ _ _
    _ = ((∫ x, ℓ (grad₁j (u n) x) ∂μ) - (∫ x, ℓ (grad₁j (u n) x) ∂ν_n)) +
          ((∫ x, ℓ (grad₁j (u n) x) ∂ν_n) -
            ℓ (csgGradEst (fun i ↦ ν_n.real (M i)) grad₁j u xSeq n)) := by
        rw [hℓ_int_comm]; ring
    _ ≤ L_j * (TauCeti.wassersteinEDist 1 μ ν_n).toReal +
          L_j * ((∫ x, nnDist u xSeq n x ∂μ) + (TauCeti.wassersteinEDist 1 ν_n μ).toReal) :=
        add_le_add hkr_scaled (hnu_diff.trans hkr_nn_scaled)
    _ = L_j * ((∫ x, nnDist u xSeq n x ∂μ) +
          (TauCeti.wassersteinEDist 1 μ ν_n).toReal +
          (TauCeti.wassersteinEDist 1 ν_n μ).toReal) := by
        ring

/-- Inner nested-expectation value estimator
`f_hat_n = ∑ i < n, α_i * f₂(u_i, y_i)` for two-level CSG. -/
@[expose] def nestedInnerValEst {E_u E_x₂ : Type*}
    (α : ℕ → ℝ) (f₂ : E_u → E_x₂ → ℝ) (u : ℕ → E_u) (ySeq : ℕ → E_x₂) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, α i * f₂ (u i) (ySeq i)

theorem nestedInnerValEst_def {E_u E_x₂ : Type*}
    (α : ℕ → ℝ) (f₂ : E_u → E_x₂ → ℝ) (u : ℕ → E_u) (ySeq : ℕ → E_x₂) (n : ℕ) :
    nestedInnerValEst α f₂ u ySeq n = ∑ i ∈ Finset.range n, α i * f₂ (u i) (ySeq i) := rfl

@[simp, grind =]
theorem nestedInnerValEst_apply {E_u E_x₂ : Type*}
    (α : ℕ → ℝ) (f₂ : E_u → E_x₂ → ℝ) (u : ℕ → E_u) (ySeq : ℕ → E_x₂) (n : ℕ) :
    nestedInnerValEst α f₂ u ySeq n = ∑ i ∈ Finset.range n, α i * f₂ (u i) (ySeq i) := rfl

/-- Inner nested-expectation gradient estimator
`g_hat_n = ∑ i < n, α_i • grad₁f₂(u_i, y_i)` for two-level CSG. -/
@[expose] def nestedInnerGradEst {E_u E_x₂ : Type*} [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
    (α : ℕ → ℝ) (grad₁f₂ : E_u → E_x₂ → E_u) (u : ℕ → E_u) (ySeq : ℕ → E_x₂) (n : ℕ) : E_u :=
  ∑ i ∈ Finset.range n, α i • grad₁f₂ (u i) (ySeq i)

theorem nestedInnerGradEst_def {E_u E_x₂ : Type*} [NormedAddCommGroup E_u] [NormedSpace ℝ E_u] :
    (nestedInnerGradEst : (ℕ → ℝ) → (E_u → E_x₂ → E_u) → (ℕ → E_u) → (ℕ → E_x₂) → ℕ → E_u) =
      fun α grad₁f₂ u ySeq n ↦ ∑ i ∈ Finset.range n, α i • grad₁f₂ (u i) (ySeq i) := rfl

@[simp, grind =]
theorem nestedInnerGradEst_apply {E_u E_x₂ : Type*} [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
    (α : ℕ → ℝ) (grad₁f₂ : E_u → E_x₂ → E_u) (u : ℕ → E_u) (ySeq : ℕ → E_x₂) (n : ℕ) :
    nestedInnerGradEst α grad₁f₂ u ySeq n =
      ∑ i ∈ Finset.range n, α i • grad₁f₂ (u i) (ySeq i) := rfl

/-- Outer two-level CSG gradient estimator
`G_hat_n = ∑ i < n, β_i • (grad₁f₁(u_i, x_i, f_hat_i) + ∂₃f₁(u_i, x_i, f_hat_i) • g_hat_i)`. -/
@[expose] def twoLevelCsgGradEst {E_u E_x₁ E_x₂ : Type*}
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
    (α β : ℕ → ℝ) (f₂ : E_u → E_x₂ → ℝ) (grad₁f₂ : E_u → E_x₂ → E_u)
    (grad₁f₁ : E_u → E_x₁ → ℝ → E_u) (d₃f₁ : E_u → E_x₁ → ℝ → ℝ)
    (u : ℕ → E_u) (xSeq : ℕ → E_x₁) (ySeq : ℕ → E_x₂) (n : ℕ) : E_u :=
  ∑ i ∈ Finset.range n,
    β i • (grad₁f₁ (u i) (xSeq i) (nestedInnerValEst α f₂ u ySeq i) +
      d₃f₁ (u i) (xSeq i) (nestedInnerValEst α f₂ u ySeq i) •
        nestedInnerGradEst α grad₁f₂ u ySeq i)

theorem twoLevelCsgGradEst_def {E_u E_x₁ E_x₂ : Type*}
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
    (α β : ℕ → ℝ) (f₂ : E_u → E_x₂ → ℝ) (grad₁f₂ : E_u → E_x₂ → E_u)
    (grad₁f₁ : E_u → E_x₁ → ℝ → E_u) (d₃f₁ : E_u → E_x₁ → ℝ → ℝ)
    (u : ℕ → E_u) (xSeq : ℕ → E_x₁) (ySeq : ℕ → E_x₂) (n : ℕ) :
    twoLevelCsgGradEst α β f₂ grad₁f₂ grad₁f₁ d₃f₁ u xSeq ySeq n =
      ∑ i ∈ Finset.range n,
        β i • (grad₁f₁ (u i) (xSeq i) (nestedInnerValEst α f₂ u ySeq i) +
          d₃f₁ (u i) (xSeq i) (nestedInnerValEst α f₂ u ySeq i) •
            nestedInnerGradEst α grad₁f₂ u ySeq i) := rfl

@[simp, grind =]
theorem twoLevelCsgGradEst_apply {E_u E_x₁ E_x₂ : Type*}
    [NormedAddCommGroup E_u] [NormedSpace ℝ E_u]
    (α β : ℕ → ℝ) (f₂ : E_u → E_x₂ → ℝ) (grad₁f₂ : E_u → E_x₂ → E_u)
    (grad₁f₁ : E_u → E_x₁ → ℝ → E_u) (d₃f₁ : E_u → E_x₁ → ℝ → ℝ)
    (u : ℕ → E_u) (xSeq : ℕ → E_x₁) (ySeq : ℕ → E_x₂) (n : ℕ) :
    twoLevelCsgGradEst α β f₂ grad₁f₂ grad₁f₁ d₃f₁ u xSeq ySeq n =
      ∑ i ∈ Finset.range n,
        β i • (grad₁f₁ (u i) (xSeq i) (nestedInnerValEst α f₂ u ySeq i) +
          d₃f₁ (u i) (xSeq i) (nestedInnerValEst α f₂ u ySeq i) •
            nestedInnerGradEst α grad₁f₂ u ySeq i) := rfl

end Papers.arxiv_2303_12477
