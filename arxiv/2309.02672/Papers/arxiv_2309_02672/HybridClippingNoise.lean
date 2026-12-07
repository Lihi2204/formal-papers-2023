module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Jun Wan, Srinivas Devadas,
   "Geometry of Sensitivity: Twice Sampling and Hybrid Clipping in Differential Privacy with
   Optimal Gaussian Noise and Application to Deep Learning", arXiv:2309.02672 (v2),
   https://arxiv.org/abs/2309.02672v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02672.OptimalGaussianNoise

/-!
# Hybrid Subspace Clipping Sensitivity Sets and Optimal Gaussian Noise

This module formalizes Theorem 4.6 (`\label{thm: hybrid clipping}`, Appendix D) and the subspace
partition API from Section 4 of *Geometry of Sensitivity: Twice Sampling and Hybrid Clipping in
Differential Privacy with Optimal Gaussian Noise and Application to Deep Learning*
(`arXiv:2309.02672v2`) under standard Lean axioms.

Given an orthonormal basis $U = (\bm{u}_1, \dots, \bm{u}_d)$ of $\mathbb{R}^d$ partitioned into
$m$ orthogonal subspace blocks $R_1, \dots, R_m$ of ranks $r_j = |R_j|$ with per-subspace
$\ell_2$-clipping budgets $c_{2,1}, \dots, c_{2,m} \ge 0$, the hybrid clipping sensitivity set is
$\mathsf{S} = \{\bm{s} \in \mathbb{R}^d \mid \forall j,
\sum_{l \in R_j} \langle \bm{s}, \bm{u}_l \rangle^2 \le c_{2,j}^2\}$.
The optimal $(\alpha, \varepsilon)$-RDP Gaussian noise aligns with $U$ and allocates variance
$\sigma_l^2 = \frac{\alpha}{2\varepsilon} \frac{c_{2,j} S}{\sqrt{r_j}}$ for $l \in R_j$, where
$S = \sum_{k=1}^m c_{2,k} \sqrt{r_k}$, achieving minimum total variance
$\frac{\alpha}{2\varepsilon} S^2 \le \frac{\alpha}{2\varepsilon} m \sum_{j=1}^m c_{2,j}^2 r_j$.

## Main declarations

- `Papers.arxiv_2309_02672.blockIndices` and `Papers.arxiv_2309_02672.blockRank`: subspace
  index fibers $R_j$ and ranks $r_j = |R_j|$, with partition identities `sum_blockRank`,
  `sum_over_blocks`, and `sum_const_block`.
- `Papers.arxiv_2309_02672.hybridClippingSet`: hybrid subspace $\ell_2$-clipping sensitivity
  set, with boundedness (`isBounded_hybridClippingSet`) and hypercube specialization
  (`hybridClippingSet_id_eq_hypercubeSet`).
- `Papers.arxiv_2309_02672.sq_sum_le_gaussianSetLoss_hybridClippingSet`,
  `Papers.arxiv_2309_02672.gaussianSetLoss_hybridClippingSet_optimal`, and
  `Papers.arxiv_2309_02672.optimal_gaussian_variance_hybridClippingSet`: optimal unit-trace and
  $(\alpha, \varepsilon)$-RDP Gaussian noise for hybrid subspace clipping.
- `Papers.arxiv_2309_02672.hybridClipping_variance_le_composition_variance`: variance improvement
  over standard per-subspace Gaussian composition.

## Source correspondence

- Equation and Theorem:
  `hybridClippingSet`, `sq_sum_le_gaussianSetLoss_hybridClippingSet`,
  `gaussianSetLoss_hybridClippingSet_optimal`, `optimal_gaussian_variance_hybridClippingSet`,
  `hybridClipping_variance_le_composition_variance`.
-/

public section

open scoped RealInnerProductSpace BigOperators Pointwise

namespace Papers.arxiv_2309_02672

private theorem mul_sqrt_div {x c : ℝ} (hc : 0 < c) :
    c * Real.sqrt (x / c) = Real.sqrt (x * c) := by
  have h_eq : x * c = c ^ 2 * (x / c) := by have hc_ne : c ≠ 0 := ne_of_gt hc; field_simp
  rw [h_eq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc)]

/-! ### Section 4: Hybrid Subspace Clipping Sensitivity Set & Theorem 4.6 -/

/-- Basis index fiber $R_j = \{l \in \{1, \dots, d\} \mid \mathrm{blockOf}(l) = j\}$ of the $j$-th
orthogonal subspace block in a hybrid clipping partition of $\mathbb{R}^d$. -/
def blockIndices {d m : ℕ} (blockOf : Fin d → Fin m) (j : Fin m) : Finset (Fin d) :=
  Finset.univ.filter (fun l ↦ blockOf l = j)
theorem blockIndices_def {d m : ℕ} (blockOf : Fin d → Fin m) (j : Fin m) :
    blockIndices blockOf j = Finset.univ.filter (fun l ↦ blockOf l = j) := by rfl
@[simp, grind =]
theorem mem_blockIndices_iff {d m : ℕ} {blockOf : Fin d → Fin m} {j : Fin m} {l : Fin d} :
    l ∈ blockIndices blockOf j ↔ blockOf l = j := by simp [blockIndices]

/-- Dimension (rank) $r_j = |R_j|$ of the $j$-th orthogonal subspace in a hybrid clipping
partition. -/
def blockRank {d m : ℕ} (blockOf : Fin d → Fin m) (j : Fin m) : ℕ := (blockIndices blockOf j).card
theorem blockRank_def {d m : ℕ} (blockOf : Fin d → Fin m) (j : Fin m) :
    blockRank blockOf j = (blockIndices blockOf j).card := by rfl

/-- Partitioning $\{1, \dots, d\}$ into $m$ orthogonal subspace blocks satisfies
$\sum_{j=1}^m r_j = d$. -/
theorem sum_blockRank {d m : ℕ} (blockOf : Fin d → Fin m) :
    ∑ j : Fin m, blockRank blockOf j = d := by
  unfold blockRank blockIndices
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin d))) (t := (Finset.univ : Finset (Fin m)))
    (f := blockOf) (fun l _ ↦ Finset.mem_univ (blockOf l))
  simpa using h.symm

/-- Fiberwise summation over all subspace blocks $R_1, \dots, R_m$ recovers the full sum over
$\{1, \dots, d\}$. -/
theorem sum_over_blocks {d m : ℕ} (blockOf : Fin d → Fin m) (f : Fin d → ℝ) :
    (∑ j : Fin m, ∑ l ∈ blockIndices blockOf j, f l) = ∑ l : Fin d, f l :=
  Finset.sum_fiberwise_of_maps_to (fun l _ ↦ Finset.mem_univ (blockOf l)) f

/-- Summing a block-constant function $l \mapsto g(\mathrm{blockOf}(l))$ over $\{1, \dots, d\}$
equals $\sum_{j=1}^m r_j g(j)$. -/
theorem sum_const_block {d m : ℕ} (blockOf : Fin d → Fin m) (g : Fin m → ℝ) :
    (∑ l : Fin d, g (blockOf l)) = ∑ j : Fin m, (blockRank blockOf j : ℝ) * g j := by
  rw [← sum_over_blocks blockOf (fun l ↦ g (blockOf l))]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h_eq : ∑ l ∈ blockIndices blockOf j, g (blockOf l) = ∑ _l ∈ blockIndices blockOf j, g j :=
    Finset.sum_congr rfl fun l hl ↦ by rw [mem_blockIndices_iff.mp hl]
  rw [h_eq, Finset.sum_const, nsmul_eq_mul, blockRank_def]

/-- Hybrid clipping sensitivity set
$\mathsf{S} = \{\bm{s} \in \mathbb{R}^d \mid \forall j,
\sum_{l \in R_j} \langle \bm{s}, \bm{u}_l \rangle^2 \le c_{2j}^2\}$
associated with an orthonormal basis $U$, subspace partition `blockOf`, and per-subspace
$\ell_2$-clipping budgets $c_{2,1}, \dots, c_{2,m}$. -/
def hybridClippingSet {d m : ℕ} (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (c₂ : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  { s | ∀ j : Fin m, ∑ l ∈ blockIndices blockOf j, ⟪s, U l⟫ ^ 2 ≤ (c₂ j) ^ 2 }
theorem hybridClippingSet_def {d m : ℕ} (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (c₂ : Fin m → ℝ) : hybridClippingSet U blockOf c₂ =
      { s | ∀ j : Fin m, ∑ l ∈ blockIndices blockOf j, ⟪s, U l⟫ ^ 2 ≤ (c₂ j) ^ 2 } := by rfl
@[simp, grind =]
theorem mem_hybridClippingSet_iff {d m : ℕ}
    {U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
    {blockOf : Fin d → Fin m} {c₂ : Fin m → ℝ} {s : EuclideanSpace ℝ (Fin d)} :
    s ∈ hybridClippingSet U blockOf c₂ ↔
      ∀ j : Fin m, ∑ l ∈ blockIndices blockOf j, ⟪s, U l⟫ ^ 2 ≤ (c₂ j) ^ 2 := by rfl
theorem zero_mem_hybridClippingSet {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (c₂ : Fin m → ℝ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ hybridClippingSet U blockOf c₂ := fun j ↦ by
  simp [sq_nonneg (c₂ j)]
theorem nonempty_hybridClippingSet {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (c₂ : Fin m → ℝ) :
    (hybridClippingSet U blockOf c₂).Nonempty := ⟨0, zero_mem_hybridClippingSet U blockOf c₂⟩

/-- Every hybrid clipping sensitivity set `hybridClippingSet U blockOf c₂` is bounded in
$\mathbb{R}^d$. -/
theorem isBounded_hybridClippingSet {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (c₂ : Fin m → ℝ) :
    Bornology.IsBounded (hybridClippingSet U blockOf c₂) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨Real.sqrt (∑ j : Fin m, (c₂ j) ^ 2), ?_⟩
  intro s hs; rw [Metric.mem_closedBall, dist_zero_right]
  have h_parseval : ‖s‖ ^ 2 = ∑ l : Fin d, ⟪s, U l⟫ ^ 2 := by
    have h := U.sum_inner_mul_inner s s
    simpa [sq, real_inner_comm s, real_inner_self_eq_norm_sq] using h.symm
  have h_le : ‖s‖ ^ 2 ≤ ∑ j : Fin m, (c₂ j) ^ 2 := by
    rw [h_parseval, ← sum_over_blocks blockOf (fun l ↦ ⟪s, U l⟫ ^ 2)]
    exact Finset.sum_le_sum fun j _ ↦ hs j
  exact Real.le_sqrt_of_sq_le h_le

/-- When the subspace partition assigns each basis vector $\bm{u}_l$ to its own rank-$1$ block
(`blockOf = id`), `hybridClippingSet U id V` coincides with `hypercubeSet U V` (for $V_l \ge 0$). -/
theorem hybridClippingSet_id_eq_hypercubeSet {d : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {V : Fin d → ℝ} (hV : ∀ l : Fin d, 0 ≤ V l) :
    hybridClippingSet U (id : Fin d → Fin d) V = hypercubeSet U V := by
  ext s; simp only [mem_hybridClippingSet_iff, mem_hypercubeSet_iff]
  refine forall_congr' fun j ↦ ?_
  have h_block : blockIndices (id : Fin d → Fin d) j = {j} := by ext l; simp [blockIndices]
  rw [h_block, Finset.sum_singleton, ← sq_abs ⟪s, U j⟫]; exact sq_le_sq₀ (abs_nonneg _) (hV j)
private theorem blockRank_blockOf_pos {d m : ℕ} (blockOf : Fin d → Fin m) (l : Fin d) :
    0 < blockRank blockOf (blockOf l) :=
  Finset.card_pos.mpr ⟨l, mem_blockIndices_iff.mpr rfl⟩

private theorem inner_eq_zero_of_mem_hybridClippingSet {d m : ℕ}
    {U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} {blockOf : Fin d → Fin m}
    {c₂ : Fin m → ℝ} {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ hybridClippingSet U blockOf c₂)
    {l : Fin d} (hc : c₂ (blockOf l) = 0) : ⟪s, U l⟫ = 0 := by
  have h1 : ⟪s, U l⟫ ^ 2 ≤ ∑ k ∈ blockIndices blockOf (blockOf l), ⟪s, U k⟫ ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ ⟪s, U k⟫ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (mem_blockIndices_iff.mpr rfl)
  exact sq_eq_zero_iff.mp (le_antisymm (h1.trans (by simpa [hc] using hs (blockOf l)))
    (sq_nonneg _))

private theorem smul_basis_mem_hybridClippingSet {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (blockOf : Fin d → Fin m)
    (c₂ : Fin m → ℝ) (l : Fin d) :
    c₂ (blockOf l) • U l ∈ hybridClippingSet U blockOf c₂ := fun j ↦ by
  have hterm : ∀ k ∈ blockIndices blockOf j, ⟪c₂ (blockOf l) • U l, U k⟫ ^ 2 =
      if l = k then (c₂ j) ^ 2 else 0 := fun k hk ↦ by
    rw [real_inner_smul_left, orthonormal_iff_ite.mp U.orthonormal l k]
    by_cases hlk : l = k
    · subst hlk; simp [mem_blockIndices_iff.mp hk]
    · simp [hlk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs <;> simp [sq_nonneg]

private theorem sum_hybrid_inscribed_side {d m : ℕ} (blockOf : Fin d → Fin m) (c₂ : Fin m → ℝ) :
    (∑ l : Fin d, c₂ (blockOf l) / Real.sqrt (blockRank blockOf (blockOf l) : ℝ)) =
      ∑ j : Fin m, c₂ j * Real.sqrt (blockRank blockOf j : ℝ) := by
  rw [sum_const_block blockOf (fun j ↦ c₂ j / Real.sqrt (blockRank blockOf j : ℝ))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hrj : blockRank blockOf j = 0
  · simp [hrj]
  · have hr_pos : (0 : ℝ) < (blockRank blockOf j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrj)
    have h_sqrt_ne : Real.sqrt (blockRank blockOf j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    calc (blockRank blockOf j : ℝ) * (c₂ j / Real.sqrt (blockRank blockOf j : ℝ))
      _ = (Real.sqrt (blockRank blockOf j : ℝ)) ^ 2 *
          (c₂ j / Real.sqrt (blockRank blockOf j : ℝ)) := by rw [Real.sq_sqrt hr_pos.le]
      _ = c₂ j * Real.sqrt (blockRank blockOf j : ℝ) := by field_simp

private theorem hypercubeSet_subset_hybridClippingSet {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) {c₂ : Fin m → ℝ} (hc₂ : ∀ j : Fin m, 0 ≤ c₂ j) :
    hypercubeSet U (fun l ↦ c₂ (blockOf l) / Real.sqrt (blockRank blockOf (blockOf l) : ℝ)) ⊆
      hybridClippingSet U blockOf c₂ := by
  intro s hs j
  by_cases hrj : blockRank blockOf j = 0
  · rw [Finset.card_eq_zero.mp hrj, Finset.sum_empty]; exact sq_nonneg (c₂ j)
  · have hr_pos : (0 : ℝ) < (blockRank blockOf j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrj)
    calc ∑ l ∈ blockIndices blockOf j, ⟪s, U l⟫ ^ 2
      _ ≤ ∑ l ∈ blockIndices blockOf j,
          (c₂ (blockOf l) / Real.sqrt (blockRank blockOf (blockOf l) : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun l _ ↦ by
          rw [← sq_abs]
          have ha_nn : 0 ≤ c₂ (blockOf l) / Real.sqrt (blockRank blockOf (blockOf l) : ℝ) :=
            div_nonneg (hc₂ (blockOf l)) (Real.sqrt_nonneg _)
          exact sq_le_sq' (by linarith [abs_nonneg ⟪s, U l⟫]) (mem_hypercubeSet_iff.mp hs l)
      _ = ∑ _l ∈ blockIndices blockOf j, (c₂ j) ^ 2 / (blockRank blockOf j : ℝ) :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [mem_blockIndices_iff.mp hl, div_pow, Real.sq_sqrt hr_pos.le]
      _ = (c₂ j) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← blockRank_def, mul_div_cancel₀ _ hr_pos.ne']

/-- Universal lower bound on the Gaussian privacy loss over a hybrid clipping sensitivity set: for
any orthonormal bases $U, W$, subspace partition `blockOf`, clipping radii $c_{2,j} \ge 0$, and
unit-trace standard deviation vector $\bm{\sigma}$ whose zero-variance directions are orthogonal
to `hybridClippingSet U blockOf c₂`, $(\sum_{j=1}^m c_{2,j} \sqrt{r_j})^2 \le
\mathcal{L}(W, \bm{\sigma}, \mathrm{hybridClippingSet}(U, \mathrm{blockOf}, \bm{c}_2))$. -/
theorem sq_sum_le_gaussianSetLoss_hybridClippingSet {d m : ℕ}
    (U W : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) {c₂ : Fin m → ℝ} (hc₂ : ∀ j : Fin m, 0 ≤ c₂ j)
    {σ : Fin d → ℝ}
    (hσ : ∀ s ∈ hybridClippingSet U blockOf c₂, ∀ i : Fin d, σ i = 0 → ⟪s, W i⟫ = 0)
    (hσ_sum : ∑ i : Fin d, (σ i) ^ 2 = 1) :
    (∑ j : Fin m, c₂ j * Real.sqrt (blockRank blockOf j : ℝ)) ^ 2 ≤
      gaussianSetLoss W σ (hybridClippingSet U blockOf c₂) := by
  let a (l : Fin d) : ℝ := c₂ (blockOf l) / Real.sqrt (blockRank blockOf (blockOf l) : ℝ)
  have ha_nn : ∀ l : Fin d, 0 ≤ a l := fun l ↦ div_nonneg (hc₂ (blockOf l)) (Real.sqrt_nonneg _)
  have h_sub := hypercubeSet_subset_hybridClippingSet U blockOf hc₂
  have h_mono : gaussianSetLoss W σ (hypercubeSet U a) ≤
      gaussianSetLoss W σ (hybridClippingSet U blockOf c₂) := by
    rw [gaussianSetLoss_def, gaussianSetLoss_def]
    exact csSup_le_csSup
      (bddAbove_image_gaussianPointLoss_of_isBounded W σ
        (isBounded_hybridClippingSet U blockOf c₂)) ((nonempty_hypercubeSet U ha_nn).image _)
      (Set.image_mono h_sub)
  rw [← sum_hybrid_inscribed_side blockOf c₂]
  exact (sq_sum_le_gaussianSetLoss_hypercubeSet U W ha_nn
    (fun s hs i hi ↦ hσ s (h_sub hs) i hi) hσ_sum).trans h_mono

/-- Optimal unit-trace Gaussian noise for `hybridClippingSet U blockOf c₂` ($c_{2,j} \ge 0$ with
some active block having $c_{2, \mathrm{blockOf}(l)} > 0$): choosing basis $U$ and
$\sigma_l = \sqrt{c_{2,j} / (\sqrt{r_j} \sum_{k=1}^m c_{2,k} \sqrt{r_k})}$ for $l \in R_j$
keeps zero-variance directions orthogonal to `hybridClippingSet U blockOf c₂`, satisfies
$\sum_{l=1}^d \sigma_l^2 = 1$, and achieves the exact minimum worst-case privacy loss
$(\sum_{j=1}^m c_{2,j} \sqrt{r_j})^2$. -/
theorem gaussianSetLoss_hybridClippingSet_optimal {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) {c₂ : Fin m → ℝ} (hc₂ : ∀ j : Fin m, 0 ≤ c₂ j)
    (hc₂_pos : ∃ l : Fin d, 0 < c₂ (blockOf l)) :
    let S_sum : ℝ := ∑ k : Fin m, c₂ k * Real.sqrt (blockRank blockOf k : ℝ)
    let σ_hyb : Fin d → ℝ := fun l ↦ Real.sqrt (c₂ (blockOf l) /
        (Real.sqrt (blockRank blockOf (blockOf l) : ℝ) * S_sum))
    (∀ s ∈ hybridClippingSet U blockOf c₂, ∀ l : Fin d, σ_hyb l = 0 → ⟪s, U l⟫ = 0) ∧
      (∑ l : Fin d, (σ_hyb l) ^ 2 = 1) ∧
      gaussianSetLoss U σ_hyb (hybridClippingSet U blockOf c₂) = S_sum ^ 2 ∧
      (∀ (W : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ),
        (∀ s ∈ hybridClippingSet U blockOf c₂, ∀ i : Fin d, σ i = 0 → ⟪s, W i⟫ = 0) →
        (∑ i : Fin d, (σ i) ^ 2 = 1) →
        gaussianSetLoss U σ_hyb (hybridClippingSet U blockOf c₂) ≤
          gaussianSetLoss W σ (hybridClippingSet U blockOf c₂)) := by
  intro S_sum σ_hyb
  let a (l : Fin d) : ℝ := c₂ (blockOf l) / Real.sqrt (blockRank blockOf (blockOf l) : ℝ)
  have ha_nn : ∀ l : Fin d, 0 ≤ a l := fun l ↦ div_nonneg (hc₂ (blockOf l)) (Real.sqrt_nonneg _)
  have ha_pos : ∃ l : Fin d, 0 < a l := by
    rcases hc₂_pos with ⟨l₀, hl₀⟩
    exact ⟨l₀, div_pos hl₀
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (blockRank_blockOf_pos blockOf l₀)))⟩
  have ha_sum : (∑ l : Fin d, a l) = S_sum := sum_hybrid_inscribed_side blockOf c₂
  have hS_pos : 0 < S_sum := by
    rw [← ha_sum]; rcases ha_pos with ⟨l₀, hl₀⟩
    exact lt_of_lt_of_le hl₀ (Finset.single_le_sum (fun l _ ↦ ha_nn l) (Finset.mem_univ l₀))
  have hσ_eq_cube : σ_hyb = fun l ↦ Real.sqrt (a l / ∑ k : Fin d, a k) := by
    ext l; dsimp [σ_hyb, a]; rw [ha_sum, div_div]
  have h_cube_opt := gaussianSetLoss_hypercubeSet_optimal U ha_nn ha_pos
  have h_orth : ∀ s ∈ hybridClippingSet U blockOf c₂, ∀ l : Fin d, σ_hyb l = 0 → ⟪s, U l⟫ = 0 := by
    intro s hs l hl
    have hden_pos : 0 < Real.sqrt (blockRank blockOf (blockOf l) : ℝ) * S_sum :=
      mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (blockRank_blockOf_pos blockOf l))) hS_pos
    have hdiv0 : c₂ (blockOf l) / (Real.sqrt (blockRank blockOf (blockOf l) : ℝ) * S_sum) = 0 := by
      rw [← Real.sq_sqrt (div_nonneg (hc₂ (blockOf l)) hden_pos.le), show Real.sqrt _ = σ_hyb l
        from rfl, hl, zero_pow two_ne_zero]
    exact inner_eq_zero_of_mem_hybridClippingSet hs ((div_eq_zero_iff.mp hdiv0).resolve_right
      hden_pos.ne')
  have h_loss_eq : gaussianSetLoss U σ_hyb (hybridClippingSet U blockOf c₂) = S_sum ^ 2 := by
    apply le_antisymm
    · rw [gaussianSetLoss_le_iff U σ_hyb (nonempty_hybridClippingSet U blockOf c₂)
        (isBounded_hybridClippingSet U blockOf c₂)]
      intro s hs; rw [gaussianPointLoss_def]
      rw [← sum_over_blocks blockOf (fun l ↦ (⟪s, U l⟫ / σ_hyb l) ^ 2)]
      have h_block_le : ∀ j : Fin m, (∑ l ∈ blockIndices blockOf j, (⟪s, U l⟫ / σ_hyb l) ^ 2) ≤
            c₂ j * Real.sqrt (blockRank blockOf j : ℝ) * S_sum := fun j ↦ by
        by_cases hc₂j : c₂ j = 0
        · have h0 : ∀ l ∈ blockIndices blockOf j, (⟪s, U l⟫ / σ_hyb l) ^ 2 = 0 := fun l hl ↦ by
            have hin0 := inner_eq_zero_of_mem_hybridClippingSet hs
              (by rw [mem_blockIndices_iff.mp hl, hc₂j])
            simp [hin0]
          rw [Finset.sum_eq_zero h0]; simp [hc₂j]
        · have h_sq_j : ∀ l ∈ blockIndices blockOf j,
              (σ_hyb l) ^ 2 = c₂ j / (Real.sqrt (blockRank blockOf j : ℝ) * S_sum) := fun l hl ↦ by
            dsimp [σ_hyb]; rw [mem_blockIndices_iff.mp hl]
            exact Real.sq_sqrt (div_nonneg (hc₂ j) (mul_nonneg (Real.sqrt_nonneg _) hS_pos.le))
          have h_sum_j : (∑ l ∈ blockIndices blockOf j, (⟪s, U l⟫ / σ_hyb l) ^ 2) =
                (∑ l ∈ blockIndices blockOf j, ⟪s, U l⟫ ^ 2) *
                  (Real.sqrt (blockRank blockOf j : ℝ) * S_sum / c₂ j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l hl ↦ ?_
            rw [div_pow, h_sq_j l hl, div_div_eq_mul_div, mul_div_assoc]
          rw [h_sum_j]
          have h_fac_nn : 0 ≤ Real.sqrt (blockRank blockOf j : ℝ) * S_sum / c₂ j :=
            div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hS_pos.le) (hc₂ j)
          calc (∑ l ∈ blockIndices blockOf j, ⟪s, U l⟫ ^ 2) *
                (Real.sqrt (blockRank blockOf j : ℝ) * S_sum / c₂ j)
            _ ≤ (c₂ j) ^ 2 * (Real.sqrt (blockRank blockOf j : ℝ) * S_sum / c₂ j) :=
              mul_le_mul_of_nonneg_right (hs j) h_fac_nn
            _ = c₂ j * Real.sqrt (blockRank blockOf j : ℝ) * S_sum := by field_simp [hc₂j]
      calc (∑ j : Fin m, ∑ l ∈ blockIndices blockOf j, (⟪s, U l⟫ / σ_hyb l) ^ 2)
        _ ≤ ∑ j : Fin m, c₂ j * Real.sqrt (blockRank blockOf j : ℝ) * S_sum :=
          Finset.sum_le_sum fun j _ ↦ h_block_le j
        _ = S_sum ^ 2 := by rw [← Finset.sum_mul, sq]
    · have h_mono : gaussianSetLoss U σ_hyb (hypercubeSet U a) ≤
          gaussianSetLoss U σ_hyb (hybridClippingSet U blockOf c₂) := by
        rw [gaussianSetLoss_def, gaussianSetLoss_def]
        exact csSup_le_csSup
          (bddAbove_image_gaussianPointLoss_of_isBounded U σ_hyb
            (isBounded_hybridClippingSet U blockOf c₂)) ((nonempty_hypercubeSet U ha_nn).image _)
          (Set.image_mono (hypercubeSet_subset_hybridClippingSet U blockOf hc₂))
      have h_cube_eq : gaussianSetLoss U σ_hyb (hypercubeSet U a) = S_sum ^ 2 := by
        rw [hσ_eq_cube, h_cube_opt.2.2.1, ha_sum]
      linarith
  refine ⟨h_orth, by rw [hσ_eq_cube]; exact h_cube_opt.2.1, h_loss_eq, fun W σ hσ hσ_sum ↦ ?_⟩
  rw [h_loss_eq]; exact sq_sum_le_gaussianSetLoss_hybridClippingSet U W blockOf hc₂ hσ hσ_sum

/-- Optimal $(\alpha, \varepsilon)$-RDP Gaussian noise variance for hybrid subspace clipping
`hybridClippingSet U blockOf c₂` ($c_{2,j} \ge 0$): with $b_0 = \sqrt{\alpha / (2 \varepsilon)}$
and $\sigma_l = b_0 \sqrt{c_{2, \mathrm{blockOf}(l)} S / \sqrt{r_{\mathrm{blockOf}(l)}}}$ where
$S = \sum_{k=1}^m c_{2,k} \sqrt{r_k}$, zero-variance directions are orthogonal to the sensitivity
set, the noise satisfies $(\alpha, \varepsilon)$-RDP (with equality whenever some active block has
$c_{2, \mathrm{blockOf}(l)} > 0$), and it minimizes total variance
$\sum_{l=1}^d \sigma_l^2 = b_0^2 S^2$. -/
theorem optimal_gaussian_variance_hybridClippingSet {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) {c₂ : Fin m → ℝ} (hc₂ : ∀ j : Fin m, 0 ≤ c₂ j)
    {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    let b₀ := Real.sqrt (α / (2 * ε))
    let S_sum : ℝ := ∑ k : Fin m, c₂ k * Real.sqrt (blockRank blockOf k : ℝ)
    let σ_sub : Fin m → ℝ := fun j ↦
      b₀ * Real.sqrt (c₂ j * S_sum / Real.sqrt (blockRank blockOf j : ℝ))
    let σ_opt : Fin d → ℝ := fun l ↦ σ_sub (blockOf l)
    (∀ s ∈ hybridClippingSet U blockOf c₂, ∀ l : Fin d, σ_opt l = 0 → ⟪s, U l⟫ = 0) ∧
      (α / 2) * gaussianSetLoss U σ_opt (hybridClippingSet U blockOf c₂) ≤ ε ∧
      ((∃ l : Fin d, 0 < c₂ (blockOf l)) →
        (α / 2) * gaussianSetLoss U σ_opt (hybridClippingSet U blockOf c₂) = ε) ∧
      (∑ l : Fin d, (σ_opt l) ^ 2 = b₀ ^ 2 * S_sum ^ 2) ∧
      (∀ (W : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ),
        (∀ s ∈ hybridClippingSet U blockOf c₂, ∀ i : Fin d, σ i = 0 → ⟪s, W i⟫ = 0) →
        (α / 2) * gaussianSetLoss W σ (hybridClippingSet U blockOf c₂) ≤ ε →
        ∑ l : Fin d, (σ_opt l) ^ 2 ≤ ∑ i : Fin d, (σ i) ^ 2) := by
  intro b₀ S_sum σ_sub σ_opt
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hb₀_pos : 0 < b₀ := Real.sqrt_pos.mpr (div_pos hα_pos (by linarith))
  have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc₂ k) (Real.sqrt_nonneg _)
  have hb₀_sq : b₀ ^ 2 = α / (2 * ε) := Real.sq_sqrt (div_nonneg hα_pos.le (by linarith))
  have h_orth : ∀ s ∈ hybridClippingSet U blockOf c₂, ∀ l : Fin d, σ_opt l = 0 → ⟪s, U l⟫ = 0 := by
    intro s hs l hl
    have hr_pos : 0 < Real.sqrt (blockRank blockOf (blockOf l) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (blockRank_blockOf_pos blockOf l))
    have hsqrt0 : Real.sqrt (c₂ (blockOf l) * S_sum / Real.sqrt (blockRank blockOf (blockOf l) : ℝ))
        = 0 := (mul_eq_zero.mp hl).resolve_left hb₀_pos.ne'
    have hmul0 : c₂ (blockOf l) * S_sum = 0 := by
      have hdiv0 : c₂ (blockOf l) * S_sum / Real.sqrt (blockRank blockOf (blockOf l) : ℝ) = 0 := by
        rw [← Real.sq_sqrt (div_nonneg (mul_nonneg (hc₂ _) hS_nn) hr_pos.le), hsqrt0,
          zero_pow two_ne_zero]
      exact (div_eq_zero_iff.mp hdiv0).resolve_right hr_pos.ne'
    have hc0 : c₂ (blockOf l) = 0 := (mul_eq_zero.mp hmul0).elim id fun hS0 ↦ by
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hc₂ k) (Real.sqrt_nonneg _)).mp hS0 (blockOf l) (Finset.mem_univ _)
      exact (mul_eq_zero.mp ht0).resolve_right hr_pos.ne'
    exact inner_eq_zero_of_mem_hybridClippingSet hs hc0
  have h_eq : (∃ l : Fin d, 0 < c₂ (blockOf l)) →
      (α / 2) * gaussianSetLoss U σ_opt (hybridClippingSet U blockOf c₂) = ε := fun hc₂_pos ↦ by
    rcases hc₂_pos with ⟨l₀, hl₀⟩
    have hS_pos : 0 < S_sum := lt_of_lt_of_le
      (mul_pos hl₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (blockRank_blockOf_pos blockOf l₀))))
      (Finset.single_le_sum (f := fun k ↦ c₂ k * Real.sqrt (blockRank blockOf k : ℝ))
        (fun k _ ↦ mul_nonneg (hc₂ k) (Real.sqrt_nonneg _)) (Finset.mem_univ (blockOf l₀)))
    let σ_hyb : Fin d → ℝ := fun l ↦ Real.sqrt (c₂ (blockOf l) /
        (Real.sqrt (blockRank blockOf (blockOf l) : ℝ) * S_sum))
    have h_scale : σ_opt = fun l ↦ (b₀ * S_sum) * σ_hyb l := by
      ext l; dsimp [σ_opt, σ_sub, σ_hyb]
      rw [mul_assoc, div_mul_eq_div_div, mul_sqrt_div hS_pos, mul_div_right_comm]
    rw [h_scale, gaussianSetLoss_smul_sigma,
      (gaussianSetLoss_hybridClippingSet_optimal U blockOf hc₂ ⟨l₀, hl₀⟩).2.2.1]
    have hS_ne : S_sum ≠ 0 := hS_pos.ne'
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    rw [mul_pow, hb₀_sq]; field_simp; rfl
  have h_le : (α / 2) * gaussianSetLoss U σ_opt (hybridClippingSet U blockOf c₂) ≤ ε := by
    by_cases hc₂_pos : ∃ l : Fin d, 0 < c₂ (blockOf l)
    · exact le_of_eq (h_eq hc₂_pos)
    · have hloss0 : gaussianSetLoss U σ_opt (hybridClippingSet U blockOf c₂) ≤ 0 := by
        rw [gaussianSetLoss_le_iff U σ_opt (nonempty_hybridClippingSet U blockOf c₂)
          (isBounded_hybridClippingSet U blockOf c₂)]
        intro s hs; rw [gaussianPointLoss_def]
        exact Finset.sum_nonpos fun l _ ↦ by
          have hc0 : c₂ (blockOf l) = 0 :=
            le_antisymm (not_lt.mp fun h ↦ hc₂_pos ⟨l, h⟩) (hc₂ (blockOf l))
          simp [inner_eq_zero_of_mem_hybridClippingSet hs hc0]
      nlinarith
  have h_opt_sum : ∑ l : Fin d, (σ_opt l) ^ 2 = b₀ ^ 2 * S_sum ^ 2 := by
    rw [sum_const_block blockOf (fun j ↦ (σ_sub j) ^ 2)]
    calc ∑ j : Fin m, (blockRank blockOf j : ℝ) * (σ_sub j) ^ 2
      _ = ∑ j : Fin m, b₀ ^ 2 * (c₂ j * Real.sqrt (blockRank blockOf j : ℝ) * S_sum) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hrj : blockRank blockOf j = 0
        · simp [hrj]
        · have hr_pos : (0 : ℝ) < (blockRank blockOf j : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrj)
          have h_sqrt_ne : Real.sqrt (blockRank blockOf j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
          dsimp [σ_sub]
          rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (hc₂ j) hS_nn) (Real.sqrt_nonneg _))]
          calc (blockRank blockOf j : ℝ) *
                (b₀ ^ 2 * (c₂ j * S_sum / Real.sqrt (blockRank blockOf j : ℝ)))
            _ = (Real.sqrt (blockRank blockOf j : ℝ)) ^ 2 *
                (b₀ ^ 2 * (c₂ j * S_sum / Real.sqrt (blockRank blockOf j : ℝ))) := by
              rw [Real.sq_sqrt hr_pos.le]
            _ = b₀ ^ 2 * (c₂ j * Real.sqrt (blockRank blockOf j : ℝ) * S_sum) := by field_simp
      _ = b₀ ^ 2 * S_sum ^ 2 := by rw [← Finset.mul_sum, ← Finset.sum_mul]; dsimp [S_sum]; ring
  refine ⟨h_orth, h_le, h_eq, h_opt_sum, fun W σ hσ h_rdp ↦ ?_⟩
  rw [h_opt_sum]
  exact variance_ge_of_unit_trace_lower_bound W
    (fun σ_u h_u_orth h_u_sum ↦
      sq_sum_le_gaussianSetLoss_hybridClippingSet U W blockOf hc₂ h_u_orth h_u_sum)
    (fun hzero ↦ by
      have hS0 : S_sum = 0 := Finset.sum_eq_zero fun j _ ↦ by
        by_cases hrj : blockRank blockOf j = 0
        · simp [hrj]
        · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hrj) with ⟨l, hl⟩
          have h1 := hzero (c₂ (blockOf l) • U l) (smul_basis_mem_hybridClippingSet U blockOf c₂ l)
          have hc0 : c₂ j = 0 := by
            rw [← mem_blockIndices_iff.mp hl]
            exact (smul_eq_zero.mp h1).resolve_right
              (norm_ne_zero_iff.mp (by rw [U.orthonormal.1 l]; norm_num))
          simp [hc0]
      exact (sq_eq_zero_iff.mpr hS0).le) hα hε hσ h_rdp

/-- Comparison between the optimal hybrid-clipping variance factor
$(\sum_{j=1}^m c_{2,j} \sqrt{r_j})^2$ and the standard per-subspace Gaussian composition variance
factor $m \sum_{j=1}^m c_{2,j}^2 r_j$: optimal hybrid clipping never exceeds the composition
bound and strictly improves it by up to a factor of $m$ when subspace powers are nonuniform. -/
theorem hybridClipping_variance_le_composition_variance {d m : ℕ}
    (blockOf : Fin d → Fin m) (c₂ : Fin m → ℝ) :
    (∑ j : Fin m, c₂ j * Real.sqrt (blockRank blockOf j : ℝ)) ^ 2 ≤
      (m : ℝ) * ∑ j : Fin m, (c₂ j) ^ 2 * (blockRank blockOf j : ℝ) := by
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin m ↦ (1 : ℝ)) (fun j : Fin m ↦ c₂ j * Real.sqrt (blockRank blockOf j : ℝ))
  have h_rhs : (∑ j : Fin m, (c₂ j * Real.sqrt (blockRank blockOf j : ℝ)) ^ 2) =
        ∑ j : Fin m, (c₂ j) ^ 2 * (blockRank blockOf j : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa [h_rhs] using h_cs

end Papers.arxiv_2309_02672
