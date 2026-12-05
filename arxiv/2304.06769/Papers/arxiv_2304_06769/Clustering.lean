module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Tyrone Vincent, Eilyan
   Bitar, "A Multi-Battery Model for the Aggregate Flexibility of Heterogeneous Electric
   Vehicles", arXiv:2304.06769 (v1), https://arxiv.org/abs/2304.06769. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06769.Lipschitz

/-!
# Polytope Clustering, K-Means Surrogate, and Centroid Base Sets (Section III-B)

This module formalizes Section III-B (`Clustering.tex`) of `arXiv:2304.06769v1` on canonical
`Seminorm`, `PiLp`, and
`Metric.hausdorffDist` types:

1. **Polytope clustering & K-means surrogate (Eqs. (7) and (9))**:
   - Polytope clustering loss
     $\sum_{k \in \mathcal{K}} \sum_{i \in \mathcal{C}_k} d_{\mathrm{H}}(\mathbb{U}_i,
     \mathbb{B}_k)^2$ (`polytopeClusteringLoss`).
   - Right-hand side Euclidean $K$-means clustering loss
     $\sum_{k \in \mathcal{K}} \sum_{i \in \mathcal{C}_k} \|h_i - b_k\|_2^2$
     (`rhsClusteringLoss`).
   - Surrogate upper bound via Lemma 1
     (`polytopeClusteringLoss_le_lipschitz_sq_mul_rhsClusteringLoss`, and ambient norm
     specialization `hausdorffDist_sq_sum_le_lipschitz_sq_mul_rhsClusteringLoss`).
2. **Cluster centroid base sets and Minkowski average outer approximation (Eqs. (10)–(11))**:
   - Cluster centroid right-hand side
     $b_k := \frac{1}{|\mathcal{C}_k|} \sum_{i \in \mathcal{C}_k} h_i$
     (`clusterCentroidRhs`) and least-squares optimality
     (`sum_lp2_sq_clusterCentroidRhs_le`).
   - Minkowski average outer approximation
     $\frac{1}{|\mathcal{C}_k|} \sum_{i \in \mathcal{C}_k} \mathbb{U}_i \subseteq \mathbb{B}_k$
     (`minkowskiAverage_subset_clusterBaseSet`, Eq. (11) `\label{eq:outer_approx}`), unnormalized
     form $\sum_{i \in \mathcal{C}_k} \mathbb{U}_i \subseteq |\mathcal{C}_k| \mathbb{B}_k$
     (`clusterSum_subset_card_smul_clusterBaseSet`), and guaranteed nonemptiness of centroid base
     sets (`clusterBaseSet_nonempty`).

## Main declarations

- `Papers.arxiv_2304_06769.polytopeClusteringLoss`,
  `Papers.arxiv_2304_06769.rhsClusteringLoss`,
  `Papers.arxiv_2304_06769.polytopeClusteringLoss_le_lipschitz_sq_mul_rhsClusteringLoss`,
  `Papers.arxiv_2304_06769.hausdorffDist_sq_sum_le_lipschitz_sq_mul_rhsClusteringLoss`
- `Papers.arxiv_2304_06769.clusterCentroidRhs`,
  `Papers.arxiv_2304_06769.card_smul_clusterCentroidRhs`,
  `Papers.arxiv_2304_06769.sum_lp2_sq_clusterCentroidRhs_le`
- `Papers.arxiv_2304_06769.minkowskiAverage_subset_clusterBaseSet`,
  `Papers.arxiv_2304_06769.clusterSum_subset_card_smul_clusterBaseSet`,
  `Papers.arxiv_2304_06769.clusterBaseSet_nonempty`

## Source correspondence

- `Clustering.tex`: Section III,
  Eq., surrogate upper bound (lines 26–30),
  Eq., Eq.,
  Eq., and nonemptiness of centroid base sets (lines 44–49).

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped Pointwise ENNReal

namespace Papers.arxiv_2304_06769

section Clustering

/-- The polytope clustering loss function
$\sum_{k \in \mathcal{K}} \sum_{i \in \mathcal{C}_k} d_{\mathrm{H}}(\mathbb{U}_i, \mathbb{B}_k)^2$
(Eq. (7)), measured in `Metric.hausdorffDist` induced by an arbitrary
norm `NP : Seminorm ℝ (Fin T → ℝ)` (`hNP : NP.IsDefinite`). -/
noncomputable def polytopeClusteringLoss {ι κ : Type*} [Fintype κ] {T : ℕ}
    (NP : Seminorm ℝ (Fin T → ℝ)) (hNP : NP.IsDefinite) (δ : ℝ) (C : κ → Finset ι)
    (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ) : ℝ :=
  ∑ k : κ, ∑ i ∈ C k,
    Metric.hausdorffDist
      (Seminorm.NormedSpace.toSeminorm NP hNP '' flexibilityPolytope δ (h i))
      (Seminorm.NormedSpace.toSeminorm NP hNP '' flexibilityPolytope δ (b k)) ^ 2

/-- The $K$-means within-cluster variation in the right-hand side data
$\sum_{k \in \mathcal{K}} \sum_{i \in \mathcal{C}_k} \|h_i - b_k\|_2^2$
(Eq. (9)). -/
noncomputable def rhsClusteringLoss {ι κ : Type*} [Fintype κ] {T : ℕ}
    (C : κ → Finset ι) (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ) : ℝ :=
  ∑ k : κ, ∑ i ∈ C k, lpSeminorm (n := Fin 4 × Fin T) 2 (h i - b k) ^ 2

/-- Definitional equality for `polytopeClusteringLoss`. -/
lemma polytopeClusteringLoss_def {ι κ : Type*} [Fintype κ] {T : ℕ}
    (NP : Seminorm ℝ (Fin T → ℝ)) (hNP : NP.IsDefinite) (δ : ℝ) (C : κ → Finset ι)
    (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ) :
    polytopeClusteringLoss NP hNP δ C h b =
      ∑ k : κ, ∑ i ∈ C k,
        Metric.hausdorffDist
          (Seminorm.NormedSpace.toSeminorm NP hNP '' flexibilityPolytope δ (h i))
          (Seminorm.NormedSpace.toSeminorm NP hNP '' flexibilityPolytope δ (b k)) ^ 2 := by
  rfl

/-- Definitional equality for `rhsClusteringLoss`. -/
lemma rhsClusteringLoss_def {ι κ : Type*} [Fintype κ] {T : ℕ}
    (C : κ → Finset ι) (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ) :
    rhsClusteringLoss C h b =
      ∑ k : κ, ∑ i ∈ C k, lpSeminorm (n := Fin 4 × Fin T) 2 (h i - b k) ^ 2 := by
  rfl

/-- **Euclidean surrogate upper bound on the polytope clustering loss (`Clustering.tex`,
lines 26–30).**
$$\sum_{k \in \mathcal{K}} \sum_{i \in \mathcal{C}_k} d_{\mathrm{H}}(\mathbb{U}_i, \mathbb{B}_k)^2
\le L(H)^2 \sum_{k \in \mathcal{K}} \sum_{i \in \mathcal{C}_k} \|h_i - b_k\|_2^2.$$ -/
theorem polytopeClusteringLoss_le_lipschitz_sq_mul_rhsClusteringLoss
    {ι κ : Type*} [Fintype κ] {T : ℕ}
    (NP : Seminorm ℝ (Fin T → ℝ)) (hNP : NP.IsDefinite) (δ : ℝ)
    (C : κ → Finset ι) {h : ι → Fin 4 × Fin T → ℝ} {b : κ → Fin 4 × Fin T → ℝ}
    (hUne : ∀ i, (flexibilityPolytope δ (h i)).Nonempty)
    (hBne : ∀ k, (flexibilityPolytope δ (b k)).Nonempty) :
    polytopeClusteringLoss NP hNP δ C h b ≤
      polytopeLipschitzConst NP hNP
        (lpSeminorm (n := Fin 4 × Fin T) 2) (isDefinite_lpSeminorm 2)
        (batteryMatrix T δ) ^ 2 * rhsClusteringLoss C h b := by
  rw [polytopeClusteringLoss_def, rhsClusteringLoss_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hUi_comp : IsCompact (flexibilityPolytope δ (h i)) :=
    isCompact_flexibilityPolytope δ (h i)
  have hBk_comp : IsCompact (flexibilityPolytope δ (b k)) :=
    isCompact_flexibilityPolytope δ (b k)
  simp only [flexibilityPolytope_def] at hUi_comp hBk_comp ⊢
  have hUi_ne : (Matrix.matrixPolyhedron (batteryMatrix T δ) (h i)).Nonempty := by
    simpa [flexibilityPolytope_def] using hUne i
  have hBk_ne : (Matrix.matrixPolyhedron (batteryMatrix T δ) (b k)).Nonempty := by
    simpa [flexibilityPolytope_def] using hBne k
  have hle := hausdorffDist_seminorm_matrixPolyhedron_le hNP
    (isDefinite_lpSeminorm (n := Fin 4 × Fin T) 2)
    (batteryMatrix T δ) hUi_comp hUi_ne hBk_comp hBk_ne
  calc
    Metric.hausdorffDist
        (Seminorm.NormedSpace.toSeminorm NP hNP ''
          Matrix.matrixPolyhedron (batteryMatrix T δ) (h i))
        (Seminorm.NormedSpace.toSeminorm NP hNP ''
          Matrix.matrixPolyhedron (batteryMatrix T δ) (b k)) ^ 2 ≤
        (polytopeLipschitzConst NP hNP
          (lpSeminorm (n := Fin 4 × Fin T) 2) (isDefinite_lpSeminorm 2)
          (batteryMatrix T δ) *
          lpSeminorm (n := Fin 4 × Fin T) 2 (h i - b k)) ^ 2 :=
      pow_le_pow_left₀ Metric.hausdorffDist_nonneg hle 2
    _ = polytopeLipschitzConst NP hNP
          (lpSeminorm (n := Fin 4 × Fin T) 2) (isDefinite_lpSeminorm 2)
          (batteryMatrix T δ) ^ 2 *
          lpSeminorm (n := Fin 4 × Fin T) 2 (h i - b k) ^ 2 := by ring

/-- Ambient-norm specialization of the Euclidean surrogate upper bound for `Metric.hausdorffDist`
directly on `Fin T → ℝ`. -/
theorem hausdorffDist_sq_sum_le_lipschitz_sq_mul_rhsClusteringLoss
    {ι κ : Type*} [Fintype κ] {T : ℕ} (δ : ℝ) (C : κ → Finset ι)
    {h : ι → Fin 4 × Fin T → ℝ} {b : κ → Fin 4 × Fin T → ℝ}
    (hUne : ∀ i, (flexibilityPolytope δ (h i)).Nonempty)
    (hBne : ∀ k, (flexibilityPolytope δ (b k)).Nonempty) :
    (∑ k : κ, ∑ i ∈ C k,
        Metric.hausdorffDist (flexibilityPolytope δ (h i)) (flexibilityPolytope δ (b k)) ^ 2) ≤
      polytopeLipschitzConst (normSeminorm ℝ (Fin T → ℝ))
        (Seminorm.isDefinite_normSeminorm ℝ (Fin T → ℝ))
        (lpSeminorm (n := Fin 4 × Fin T) 2) (isDefinite_lpSeminorm 2)
        (batteryMatrix T δ) ^ 2 * rhsClusteringLoss C h b := by
  have hisom :=
    (Seminorm.NormedSpace.linearIsometryEquivNormSeminorm (Fin T → ℝ)).isometry
  have heq :
      (∑ k : κ, ∑ i ∈ C k,
        Metric.hausdorffDist (flexibilityPolytope δ (h i)) (flexibilityPolytope δ (b k)) ^ 2) =
      polytopeClusteringLoss (normSeminorm ℝ (Fin T → ℝ))
        (Seminorm.isDefinite_normSeminorm ℝ (Fin T → ℝ)) δ C h b := by
    rw [polytopeClusteringLoss_def]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Metric.hausdorffDist_image hisom]
    rfl
  rw [heq]
  exact polytopeClusteringLoss_le_lipschitz_sq_mul_rhsClusteringLoss
    (normSeminorm ℝ (Fin T → ℝ)) (Seminorm.isDefinite_normSeminorm ℝ (Fin T → ℝ))
    δ C hUne hBne

/-- The cluster centroid right-hand side vector
$b_k := \frac{1}{|\mathcal{C}_k|} \sum_{i \in \mathcal{C}_k} h_i$
(Eq. (10)). -/
noncomputable def clusterCentroidRhs {ι : Type*} {T : ℕ}
    (Ck : Finset ι) (h : ι → Fin 4 × Fin T → ℝ) : Fin 4 × Fin T → ℝ :=
  (Ck.card : ℝ)⁻¹ • ∑ i ∈ Ck, h i

/-- Definitional equality for `clusterCentroidRhs`. -/
lemma clusterCentroidRhs_def {ι : Type*} {T : ℕ}
    (Ck : Finset ι) (h : ι → Fin 4 × Fin T → ℝ) :
    clusterCentroidRhs Ck h = (Ck.card : ℝ)⁻¹ • ∑ i ∈ Ck, h i := by
  rfl

@[simp, grind =]
lemma clusterCentroidRhs_apply {ι : Type*} {T : ℕ}
    (Ck : Finset ι) (h : ι → Fin 4 × Fin T → ℝ) (p : Fin 4 × Fin T) :
    clusterCentroidRhs Ck h p = (Ck.card : ℝ)⁻¹ * ∑ i ∈ Ck, h i p := by
  simp [clusterCentroidRhs_def, Finset.sum_apply]

/-- For a nonempty cluster `Ck`, multiplying `clusterCentroidRhs Ck h` by `Ck.card` recovers
$\sum_{i \in \mathcal{C}_k} h_i$. -/
theorem card_smul_clusterCentroidRhs {ι : Type*} {T : ℕ}
    {Ck : Finset ι} (hCk : Ck.Nonempty) (h : ι → Fin 4 × Fin T → ℝ) :
    (Ck.card : ℝ) • clusterCentroidRhs Ck h = ∑ i ∈ Ck, h i := by
  have hcard : (Ck.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCk.card_ne_zero
  rw [clusterCentroidRhs_def, smul_inv_smul₀ hcard]

/-- Within-cluster $K$-means centroid optimality (Eqs. (9)–(10)): for any nonempty cluster
$\mathcal{C}_k$ and any vector $b \in \mathbb{R}^{4T}$, the cluster mean
$b_k = \frac{1}{|\mathcal{C}_k|} \sum_{i \in \mathcal{C}_k} h_i$ minimizes the within-cluster
sum of squared Euclidean distances $\sum_{i \in \mathcal{C}_k} \|h_i - b\|_2^2$. -/
theorem sum_lp2_sq_clusterCentroidRhs_le {ι : Type*} {T : ℕ}
    {Ck : Finset ι} (hCk : Ck.Nonempty) (h : ι → Fin 4 × Fin T → ℝ)
    (b : Fin 4 × Fin T → ℝ) :
    ∑ i ∈ Ck, lpSeminorm (n := Fin 4 × Fin T) 2 (h i - clusterCentroidRhs Ck h) ^ 2 ≤
      ∑ i ∈ Ck, lpSeminorm (n := Fin 4 × Fin T) 2 (h i - b) ^ 2 := by
  simp only [lpSeminorm_two_sq]
  rw [Finset.sum_comm, Finset.sum_comm (s := Ck)]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  let μp : ℝ := clusterCentroidRhs Ck h p
  have hcard : (Ck.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCk.card_ne_zero
  have hsum_eq : ∑ i ∈ Ck, h i p = (Ck.card : ℝ) * μp := by
    dsimp [μp]
    rw [clusterCentroidRhs_apply, mul_inv_cancel_left₀ hcard]
  have hzero : ∑ i ∈ Ck, (h i p - μp) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, Finset.sum_const, nsmul_eq_mul, sub_self]
  have hdecomp :
      ∑ i ∈ Ck, (h i p - b p) ^ 2 =
        (∑ i ∈ Ck, (h i p - μp) ^ 2) + (Ck.card : ℝ) * (μp - b p) ^ 2 := by
    have hterm : ∀ i ∈ Ck,
        (h i p - b p) ^ 2 =
          (h i p - μp) ^ 2 + 2 * (μp - b p) * (h i p - μp) + (μp - b p) ^ 2 := by
      intro i _
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hzero, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hnonneg : 0 ≤ (Ck.card : ℝ) * (μp - b p) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg Ck.card) (sq_nonneg _)
  simp only [Pi.sub_apply]
  linarith

/-- **Minkowski average outer approximation (Eq. (11)).**
For every cluster $\mathcal{C}_k$, the base set $\mathbb{B}_k$ defined by the cluster centroid
$b_k = \frac{1}{|\mathcal{C}_k|} \sum_{i \in \mathcal{C}_k} h_i$ contains the Minkowski average
of the individual flexibility sets in $\mathcal{C}_k$:
$$\frac{1}{|\mathcal{C}_k|} \sum_{i \in \mathcal{C}_k} \mathbb{U}_i \subseteq \mathbb{B}_k.$$ -/
theorem minkowskiAverage_subset_clusterBaseSet {ι : Type*} {T : ℕ} (δ : ℝ)
    (Ck : Finset ι) (h : ι → Fin 4 × Fin T → ℝ) :
    (Ck.card : ℝ)⁻¹ • (∑ i ∈ Ck, flexibilityPolytope δ (h i)) ⊆
      flexibilityPolytope δ (clusterCentroidRhs Ck h) := by
  rintro u ⟨w, hw, rfl⟩
  rcases (mem_finset_sum_set_iff Ck (fun i ↦ flexibilityPolytope δ (h i)) w).mp hw with
    ⟨f, hf, rfl⟩
  rw [mem_flexibilityPolytope_iff, mulVec_smul, mulVec_sum]
  intro p
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, clusterCentroidRhs_apply]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i hi ↦ mem_flexibilityPolytope_iff.mp (hf i hi) p)
    (inv_nonneg.mpr (Nat.cast_nonneg Ck.card))

/-- Unnormalized form of Eq. (11): for any nonempty cluster
$\mathcal{C}_k$,
$$\sum_{i \in \mathcal{C}_k} \mathbb{U}_i \subseteq |\mathcal{C}_k| \mathbb{B}_k.$$ -/
theorem clusterSum_subset_card_smul_clusterBaseSet {ι : Type*} {T : ℕ} (δ : ℝ)
    {Ck : Finset ι} (hCk : Ck.Nonempty) (h : ι → Fin 4 × Fin T → ℝ) :
    (∑ i ∈ Ck, flexibilityPolytope δ (h i)) ⊆
      (Ck.card : ℝ) • flexibilityPolytope δ (clusterCentroidRhs Ck h) := by
  intro u hu
  have hcard : (Ck.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCk.card_ne_zero
  refine ⟨(Ck.card : ℝ)⁻¹ • u, ?_, smul_inv_smul₀ hcard u⟩
  exact minkowskiAverage_subset_clusterBaseSet δ Ck h (mem_smul_set.mpr ⟨u, hu, rfl⟩)

/-- **Guaranteed nonemptiness of centroid base sets (`Clustering.tex`, lines 44–49).**
If the individual flexibility sets $\mathbb{U}_i$ in a cluster $\mathcal{C}_k$ are
nonempty, then the corresponding centroid base set $\mathbb{B}_k$ is nonempty. -/
theorem clusterBaseSet_nonempty {ι : Type*} {T : ℕ} {δ : ℝ}
    (Ck : Finset ι) {h : ι → Fin 4 × Fin T → ℝ}
    (hUne : ∀ i ∈ Ck, (flexibilityPolytope δ (h i)).Nonempty) :
    (flexibilityPolytope δ (clusterCentroidRhs Ck h)).Nonempty := by
  classical
  choose f hf using fun i : Ck ↦ hUne i.1 i.2
  let g : ι → Fin T → ℝ := fun i ↦ if hi : i ∈ Ck then f ⟨i, hi⟩ else 0
  have hsum_mem : (∑ i ∈ Ck, g i) ∈ ∑ i ∈ Ck, flexibilityPolytope δ (h i) := by
    refine (mem_finset_sum_set_iff Ck (fun i ↦ flexibilityPolytope δ (h i)) _).mpr ?_
    refine ⟨g, fun i hi ↦ ?_, rfl⟩
    simpa [g, hi] using hf ⟨i, hi⟩
  exact ⟨(Ck.card : ℝ)⁻¹ • ∑ i ∈ Ck, g i,
    minkowskiAverage_subset_clusterBaseSet δ Ck h ⟨∑ i ∈ Ck, g i, hsum_mem, rfl⟩⟩

end Clustering

end Papers.arxiv_2304_06769
