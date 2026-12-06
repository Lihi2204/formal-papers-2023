module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiichi Morikuni, Koya Sakakibara, Asuka
   Takatsu, "Error estimate for regularized optimal transport problems via Bregman divergence",
   arXiv:2309.11666, https://arxiv.org/abs/2309.11666. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.EReal.Operations
public import TauCeti.Data.Matrix.Scaling.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Transport Polytopes, Extreme Points, and Suboptimality Gap

This module formalizes under standard Lean axioms the finite-dimensional optimal transport
polytope, its polyhedral vertex structure, linear-programming optimal plans, the nontriviality
condition, the suboptimality gap, the optimal/suboptimal convex decomposition of feasible plans,
and positive-marginal scaling identities for Morikuni, Sakakibara, and Takatsu
(`arXiv:2309.11666`).

## Main declarations

* `Papers.arxiv_2309_11666.probSimplex`: the probability simplex
  $\mathcal{P}_K = \{z \in \mathbb{R}^K \mid \forall k,\, z_k \ge 0 \text{ and } \sum_k z_k = 1\}$,
  together with coordinate bounds, convexity, and compactness.
* `Papers.arxiv_2309_11666.vecSupport` and `Papers.arxiv_2309_11666.matSupport`: strict
  positivity supports $\mathrm{spt}(z)$ and $\mathrm{spt}(\Pi)$ for vectors and matrices.
* `Papers.arxiv_2309_11666.prodPlan` and `Papers.arxiv_2309_11666.transportPlans`: the product
  coupling $x \otimes y$ and the transport polytope $\Pi(x, y)$, with compactness, convexity, and
  support inclusion $\mathrm{spt}(\Pi) \subseteq \mathrm{spt}(x) \times \mathrm{spt}(y) =
  \mathrm{spt}(x \otimes y)$.
* `Papers.arxiv_2309_11666.transportCost`, `Papers.arxiv_2309_11666.optimalValue`, and
  `Papers.arxiv_2309_11666.optimalPlans`: the linear transport pairing $\langle C, \Pi \rangle$,
  the optimal transport cost, and the compact convex set of optimal transport plans.
* `Papers.arxiv_2309_11666.transportVertices`,
  `Papers.arxiv_2309_11666.finite_transportVertices`,
  `Papers.arxiv_2309_11666.convexHull_transportVertices`, and
  `Papers.arxiv_2309_11666.optimalVertices`: extreme points $V(x, y)$ of $\Pi(x, y)$, their
  finiteness via active-constraint injectivity, Krein–Milman convex-hull representation
  $\mathrm{conv}(V(x, y)) = \Pi(x, y)$, and vertex attainment of the optimal cost.
* `Papers.arxiv_2309_11666.IsNontrivialTransport`,
  `Papers.arxiv_2309_11666.suboptimalityGapEReal`,
  `Papers.arxiv_2309_11666.suboptimalityGap`, and
  `Papers.arxiv_2309_11666.exists_optimal_suboptimal_decomposition`: the nontriviality condition
  $\Pi(x, y) \neq \mathrm{argmin}_{\Pi \in \Pi(x, y)} \langle C, \Pi \rangle$, dimension lower
  bounds $I, J \ge 2$, strict positivity of the suboptimality gap $\Delta_C(x, y)$, and the
  decomposition of any feasible plan into optimal and suboptimal components.
* `Papers.arxiv_2309_11666.transportPlans_smul`,
  `Papers.arxiv_2309_11666.transportVertices_smul`,
  `Papers.arxiv_2309_11666.optimalPlans_smul`, and
  `Papers.arxiv_2309_11666.suboptimalityGap_smul`: positive-scaling covariance of the transport
  polytope, its vertices, optimal plans, and suboptimality gap.

## Source correspondence

* Section 1 (`main.tex`, lines 91–141, 189–191, 212–225): definitions of $\mathcal{P}_K$,
  $x \otimes y$, $\Pi(x, y)$, $\langle C, \Pi \rangle$, the linear optimal transport problem,
  Assumption 1.2, and Definition 1.5.
* Section 2, Lemma 2.2 (lines 401–412) and Appendix B (lines 1830–1846): support inclusion
  $\mathrm{spt}(\Pi) \subseteq \mathrm{spt}(x) \times \mathrm{spt}(y)$ and equality
  $\mathrm{spt}(x) \times \mathrm{spt}(y) = \mathrm{spt}(x \otimes y)$.
* Subsection 2.1 (lines 414–424) and Section 4 (`main.tex`, lines 999–1001): existence of a plan
  distinct from $x \otimes y$, nonemptiness of suboptimal vertices, strict positivity and
  finiteness of $\Delta_C(x, y)$, and dimension bounds $I, J \ge 2$, $I J \ge 4$.
* Section 3 (`main.tex`, lines 700–774): convex-combination decomposition of a transport plan into
  an optimal plan and a convex combination of suboptimal vertices, yielding the linear lower bound
  $t \Delta_C(x, y) \le \langle C, \Pi \rangle - \langle C, \Pi^\ast \rangle$.
* Subsection 4.2 (lines 1113–1135, 1238–1240, 1275–1276): scaling laws
  $\Pi(a x, a y) = a \Pi(x, y)$, $V(a x, a y) = a V(x, y)$, and
  $\Delta_C(a x, a y) = a \Delta_C(x, y)$ for $a > 0$.
-/

public section

open Set
open scoped BigOperators Pointwise

namespace Papers.arxiv_2309_11666

/-! ### Probability simplex and strict supports -/

/-- The probability simplex $\mathcal{P}_K$ in $\mathbb{R}^K$, consisting of entrywise nonnegative
vectors whose coordinates sum to $1$. -/
@[expose] def probSimplex (K : ℕ) : Set (Fin K → ℝ) :=
  {z | (∀ k, 0 ≤ z k) ∧ ∑ k, z k = 1}

/-- Explicit set-builder characterization of `probSimplex`. -/
theorem probSimplex_def (K : ℕ) :
    probSimplex K = {z | (∀ k, 0 ≤ z k) ∧ ∑ k, z k = 1} :=
  rfl

/-- Membership in `probSimplex K` means entrywise nonnegativity and unit coordinate sum. -/
@[simp, grind =]
theorem mem_probSimplex_iff {K : ℕ} {z : Fin K → ℝ} :
    z ∈ probSimplex K ↔ (∀ k, 0 ≤ z k) ∧ ∑ k, z k = 1 :=
  Iff.rfl

/-- Every coordinate of a probability vector is nonnegative. -/
theorem nonneg_of_mem_probSimplex {K : ℕ} {z : Fin K → ℝ} (hz : z ∈ probSimplex K) (k : Fin K) :
    0 ≤ z k :=
  hz.1 k

/-- The coordinates of any vector in `probSimplex K` sum to $1$. -/
theorem sum_eq_one_of_mem_probSimplex {K : ℕ} {z : Fin K → ℝ} (hz : z ∈ probSimplex K) :
    ∑ k, z k = 1 :=
  hz.2

/-- Every coordinate of a probability vector is at most $1$. -/
theorem le_one_of_mem_probSimplex {K : ℕ} {z : Fin K → ℝ} (hz : z ∈ probSimplex K) (k : Fin K) :
    z k ≤ 1 :=
  hz.2 ▸ Finset.single_le_sum (fun l _ ↦ hz.1 l) (Finset.mem_univ k)

/-- Every coordinate of a probability vector lies in $[0, 1]$. -/
theorem mem_Icc_of_mem_probSimplex {K : ℕ} {z : Fin K → ℝ} (hz : z ∈ probSimplex K) (k : Fin K) :
    z k ∈ Icc 0 1 :=
  ⟨nonneg_of_mem_probSimplex hz k, le_one_of_mem_probSimplex hz k⟩

/-- If `probSimplex K` contains a point, then the dimension $K$ is strictly positive. -/
theorem pos_of_mem_probSimplex {K : ℕ} {z : Fin K → ℝ} (hz : z ∈ probSimplex K) : 0 < K :=
  Nat.pos_of_ne_zero fun hK ↦ by
    subst hK
    simpa using hz.2

/-- The probability simplex $\mathcal{P}_K$ is convex over $\mathbb{R}$. -/
theorem convex_probSimplex (K : ℕ) : Convex ℝ (probSimplex K) := by
  rintro z₁ ⟨hz₁0, hz₁1⟩ z₂ ⟨hz₂0, hz₂1⟩ a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hz₁0 k)) (mul_nonneg hb (hz₂0 k)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hz₁1, hz₂1, mul_one, hab]

/-- The probability simplex $\mathcal{P}_K$ is compact in $\mathbb{R}^K$. -/
theorem isCompact_probSimplex (K : ℕ) : IsCompact (probSimplex K) := by
  have hbox : IsCompact (univ.pi fun _ : Fin K ↦ Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hnonneg : IsClosed {z : Fin K → ℝ | ∀ k, 0 ≤ z k} := by
    have h : {z : Fin K → ℝ | ∀ k, 0 ≤ z k} = ⋂ k : Fin K, {z | 0 ≤ z k} := by
      ext z
      simp
    rw [h]
    exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)
  have hsum : IsClosed {z : Fin K → ℝ | ∑ k, z k = 1} :=
    isClosed_eq (f := fun z : Fin K → ℝ ↦ ∑ k, z k) (g := fun _ ↦ (1 : ℝ))
      (by fun_prop) continuous_const
  exact IsCompact.of_isClosed_subset hbox (hnonneg.inter hsum)
    fun z hz k _ ↦ mem_Icc_of_mem_probSimplex hz k

/-- The strict positivity support $\mathrm{spt}(z) = \{k \mid z_k > 0\}$ of a vector $z$. -/
@[expose] def vecSupport {K : ℕ} (z : Fin K → ℝ) : Set (Fin K) :=
  {k | 0 < z k}

/-- Explicit set-builder characterization of `vecSupport`. -/
theorem vecSupport_def {K : ℕ} (z : Fin K → ℝ) : vecSupport z = {k | 0 < z k} :=
  rfl

/-- An index belongs to `vecSupport z` if and only if $z_k > 0$. -/
@[simp, grind =]
theorem mem_vecSupport_iff {K : ℕ} {z : Fin K → ℝ} {k : Fin K} :
    k ∈ vecSupport z ↔ 0 < z k :=
  Iff.rfl

/-- The strict positivity support $\mathrm{spt}(P) = \{(i, j) \mid P_{ij} > 0\}$ of a real
matrix $P$. -/
@[expose] def matSupport {I J : ℕ} (P : Matrix (Fin I) (Fin J) ℝ) : Set (Fin I × Fin J) :=
  {p | 0 < P p.1 p.2}

/-- Explicit set-builder characterization of `matSupport`. -/
theorem matSupport_def {I J : ℕ} (P : Matrix (Fin I) (Fin J) ℝ) :
    matSupport P = {p | 0 < P p.1 p.2} :=
  rfl

/-- A pair $(i, j)$ belongs to `matSupport P` if and only if $P_{ij} > 0$. -/
@[simp, grind =]
theorem mem_matSupport_iff {I J : ℕ} {P : Matrix (Fin I) (Fin J) ℝ} {p : Fin I × Fin J} :
    p ∈ matSupport P ↔ 0 < P p.1 p.2 :=
  Iff.rfl

/-! ### Product plan and transport polytope -/

/-- The rank-one product matrix $(x \otimes y)_{ij} = x_i y_j$. -/
@[expose] def prodPlan {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) : Matrix (Fin I) (Fin J) ℝ :=
  Matrix.of fun i j ↦ x i * y j

/-- Explicit definition of `prodPlan`. -/
theorem prodPlan_def {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    prodPlan x y = Matrix.of fun i j ↦ x i * y j :=
  rfl

/-- Entrywise evaluation of `prodPlan`: $(x \otimes y)_{ij} = x_i y_j$. -/
@[simp, grind =]
theorem prodPlan_apply {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) (i : Fin I) (j : Fin J) :
    prodPlan x y i j = x i * y j :=
  rfl

/-- The transport polytope $\Pi(x, y)$ of entrywise nonnegative $I \times J$ matrices with row sums
$x$ and column sums $y$. -/
@[expose] def transportPlans {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    Set (Matrix (Fin I) (Fin J) ℝ) :=
  {P | (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = x i) ∧ (∀ j, ∑ i, P i j = y j)}

/-- Explicit set-builder characterization of `transportPlans`. -/
theorem transportPlans_def {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    transportPlans x y =
      {P | (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = x i) ∧ (∀ j, ∑ i, P i j = y j)} :=
  rfl

/-- Membership in `transportPlans x y` is entrywise nonnegativity together with prescribed row and
column sums. -/
@[simp, grind =]
theorem mem_transportPlans_iff {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    {P : Matrix (Fin I) (Fin J) ℝ} :
    P ∈ transportPlans x y ↔
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = x i) ∧ (∀ j, ∑ i, P i j = y j) :=
  Iff.rfl

/-- Characterization of `transportPlans x y` via `Matrix.HasMarginals`. -/
theorem mem_transportPlans_iff_hasMarginals {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    {P : Matrix (Fin I) (Fin J) ℝ} :
    P ∈ transportPlans x y ↔ (∀ i j, 0 ≤ P i j) ∧ P.HasMarginals x y := by
  simp [Matrix.hasMarginals_def]

/-- Equality of `transportPlans x y` with the set of nonnegative matrices satisfying
`Matrix.HasMarginals`. -/
theorem transportPlans_eq_setOf_hasMarginals {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    transportPlans x y = {P | (∀ i j, 0 ≤ P i j) ∧ P.HasMarginals x y} := by
  ext P
  exact mem_transportPlans_iff_hasMarginals

/-- Any transport plan in `transportPlans x y` has row sums `x` and column sums `y`. -/
theorem hasMarginals_of_mem_transportPlans {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y) :
    P.HasMarginals x y :=
  (mem_transportPlans_iff_hasMarginals.mp hP).2

/-- The total entry sum of any matrix in `transportPlans x y` equals the sum of `x`. -/
theorem sum_sum_eq_sum_left_of_mem_transportPlans {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y) :
    ∑ i, ∑ j, P i j = ∑ i, x i :=
  (hasMarginals_of_mem_transportPlans hP).sum_sum_eq

/-- When `x` lies in `probSimplex I`, every matrix in `transportPlans x y` has total sum $1$. -/
theorem sum_sum_eq_one_of_mem_transportPlans {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    {P : Matrix (Fin I) (Fin J) ℝ} (hx : x ∈ probSimplex I) (hP : P ∈ transportPlans x y) :
    ∑ i, ∑ j, P i j = 1 :=
  (sum_sum_eq_sum_left_of_mem_transportPlans hP).trans hx.2

/-- When `x` belongs to `probSimplex I`, membership in `transportPlans x y` is equivalent to lying
in the joint probability simplex of $I \times J$ matrices with row sums `x` and column sums `y`. -/
theorem mem_transportPlans_iff_sum_eq_one {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) {P : Matrix (Fin I) (Fin J) ℝ} :
    P ∈ transportPlans x y ↔
      ((∀ i j, 0 ≤ P i j) ∧ ∑ i, ∑ j, P i j = 1) ∧
        (∀ i, ∑ j, P i j = x i) ∧ (∀ j, ∑ i, P i j = y j) :=
  ⟨fun hP ↦ ⟨⟨hP.1, sum_sum_eq_one_of_mem_transportPlans hx hP⟩, hP.2⟩,
    fun ⟨⟨hP0, _⟩, hrow, hcol⟩ ↦ ⟨hP0, hrow, hcol⟩⟩

/-- Every entry of a transport plan is bounded above by the corresponding row and column
marginals. -/
theorem entry_le_marginals_of_mem_transportPlans {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y) (i : Fin I) (j : Fin J) :
    P i j ≤ x i ∧ P i j ≤ y j :=
  (hasMarginals_of_mem_transportPlans hP).apply_le hP.1 i j

/-- When `x` belongs to `probSimplex I`, every entry of $P \in \Pi(x, y)$ lies in $[0, 1]$. -/
theorem entry_mem_Icc_of_mem_transportPlans {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    {P : Matrix (Fin I) (Fin J) ℝ} (hx : x ∈ probSimplex I) (hP : P ∈ transportPlans x y)
    (i : Fin I) (j : Fin J) :
    P i j ∈ Icc 0 1 :=
  ⟨hP.1 i j,
    (entry_le_marginals_of_mem_transportPlans hP i j).1.trans (le_one_of_mem_probSimplex hx i)⟩

/-- For probability vectors $x \in \mathcal{P}_I$ and $y \in \mathcal{P}_J$, the product plan
$x \otimes y$ belongs to $\Pi(x, y)$. -/
theorem prodPlan_mem_transportPlans {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    prodPlan x y ∈ transportPlans x y := by
  refine ⟨fun i j ↦ mul_nonneg (hx.1 i) (hy.1 j), fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [← Finset.mul_sum, hy.2]
  · simp [← Finset.sum_mul, hx.2]

/-- The transport polytope $\Pi(x, y)$ is nonempty whenever $x \in \mathcal{P}_I$ and
$y \in \mathcal{P}_J$. -/
theorem transportPlans_nonempty {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    (transportPlans x y).Nonempty :=
  ⟨prodPlan x y, prodPlan_mem_transportPlans hx hy⟩

/-- The transport polytope $\Pi(x, y)$ is convex over $\mathbb{R}$. -/
theorem convex_transportPlans {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    Convex ℝ (transportPlans x y) := by
  rw [transportPlans_eq_setOf_hasMarginals]
  exact Matrix.convex_setOf_nonneg_hasMarginals x y

/-- The transport polytope $\Pi(x, y)$ is compact in $\mathbb{R}^{I \times J}$. -/
theorem isCompact_transportPlans {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    IsCompact (transportPlans x y) := by
  rw [transportPlans_eq_setOf_hasMarginals]
  exact Matrix.isCompact_setOf_nonneg_hasMarginals x y

/-- The transport polytope $\Pi(x, y)$ is closed in $\mathbb{R}^{I \times J}$. -/
theorem isClosed_transportPlans {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    IsClosed (transportPlans x y) :=
  (isCompact_transportPlans x y).isClosed

/-- The support of any transport plan $P \in \Pi(x, y)$ is contained in the Cartesian product of
the supports of $x$ and $y$. -/
theorem matSupport_subset_prod_vecSupport {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y) :
    matSupport P ⊆ vecSupport x ×ˢ vecSupport y := by
  rintro ⟨i, j⟩ hp
  rw [mem_matSupport_iff] at hp
  have hle := entry_le_marginals_of_mem_transportPlans hP i j
  exact ⟨hp.trans_le hle.1, hp.trans_le hle.2⟩

/-- For entrywise nonnegative vectors $x$ and $y$, the product of their supports equals the matrix
support of $x \otimes y$. -/
theorem vecSupport_prod_eq_matSupport_prodPlan {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    vecSupport x ×ˢ vecSupport y = matSupport (prodPlan x y) := by
  ext ⟨i, j⟩
  simp only [mem_prod, mem_vecSupport_iff, mem_matSupport_iff, prodPlan_apply]
  refine ⟨fun ⟨hxi, hyj⟩ ↦ mul_pos hxi hyj, fun hxy ↦ ?_⟩
  refine ⟨(hx i).lt_of_ne' fun hi ↦ ?_, (hy j).lt_of_ne' fun hj ↦ ?_⟩
  · simp [hi] at hxy
  · simp [hj] at hxy

/-- For probability vectors $x \in \mathcal{P}_I$ and $y \in \mathcal{P}_J$,
$\mathrm{spt}(x) \times \mathrm{spt}(y) = \mathrm{spt}(x \otimes y)$. -/
theorem vecSupport_prod_eq_matSupport_prodPlan_of_mem_probSimplex {I J : ℕ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    vecSupport x ×ˢ vecSupport y = matSupport (prodPlan x y) :=
  vecSupport_prod_eq_matSupport_prodPlan hx.1 hy.1

/-- Any transport plan $P \in \Pi(x, y)$ vanishes at every entry where $x \otimes y$ vanishes. -/
theorem eq_zero_of_prodPlan_eq_zero {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y) {i : Fin I} {j : Fin J}
    (hxy : prodPlan x y i j = 0) :
    P i j = 0 := by
  have hle := entry_le_marginals_of_mem_transportPlans hP i j
  rcases mul_eq_zero.mp hxy with hxi | hyj
  · exact le_antisymm (hxi ▸ hle.1) (hP.1 i j)
  · exact le_antisymm (hyj ▸ hle.2) (hP.1 i j)

/-! ### Linear transport cost and optimal transport plans -/

/-- The Frobenius pairing $\langle C, P \rangle = \sum_{i, j} C_{ij} P_{ij}$ representing the
linear transport cost of a plan $P$ against cost matrix $C$. -/
@[expose] def transportCost {I J : ℕ} (C P : Matrix (Fin I) (Fin J) ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * P i j

/-- Explicit formula for `transportCost`. -/
theorem transportCost_def {I J : ℕ} (C P : Matrix (Fin I) (Fin J) ℝ) :
    transportCost C P = ∑ i, ∑ j, C i j * P i j :=
  rfl

/-- The transport cost of the zero matrix is zero. -/
@[simp]
theorem transportCost_zero {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) :
    transportCost C 0 = 0 := by
  simp [transportCost]

/-- Additivity of `transportCost` in the transport plan argument. -/
theorem transportCost_add {I J : ℕ} (C P Q : Matrix (Fin I) (Fin J) ℝ) :
    transportCost C (P + Q) = transportCost C P + transportCost C Q := by
  simp only [transportCost, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Homogeneity of `transportCost` with respect to scalar multiplication of the plan. -/
theorem transportCost_smul {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) (a : ℝ)
    (P : Matrix (Fin I) (Fin J) ℝ) :
    transportCost C (a • P) = a * transportCost C P := by
  simp only [transportCost, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Homogeneity of `transportCost` with respect to scalar multiplication of the cost matrix. -/
theorem transportCost_smul_left {I J : ℕ} (a : ℝ) (C P : Matrix (Fin I) (Fin J) ℝ) :
    transportCost (a • C) P = a * transportCost C P := by
  simp only [transportCost, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Compatibility of `transportCost` with subtraction of plans. -/
theorem transportCost_sub {I J : ℕ} (C P Q : Matrix (Fin I) (Fin J) ℝ) :
    transportCost C (P - Q) = transportCost C P - transportCost C Q := by
  simp only [sub_eq_add_neg, transportCost_add]
  have hneg : transportCost C (-Q) = -transportCost C Q := by
    simpa using transportCost_smul C (-1) Q
  rw [hneg]

/-- Linearity of `transportCost` across finite sums of matrices. -/
theorem transportCost_sum {I J : ℕ} {α : Type*} (C : Matrix (Fin I) (Fin J) ℝ) (s : Finset α)
    (f : α → Matrix (Fin I) (Fin J) ℝ) :
    transportCost C (∑ a ∈ s, f a) = ∑ a ∈ s, transportCost C (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, transportCost_add, ih]

/-- Continuity of the linear functional `transportCost C`. -/
theorem continuous_transportCost {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) :
    Continuous (transportCost C) := by
  unfold transportCost
  fun_prop

/-- The optimal value $\inf_{\Pi \in \Pi(x, y)} \langle C, \Pi \rangle$ of the unregularized
optimal transport problem. -/
@[expose] noncomputable def optimalValue {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) : ℝ :=
  sInf (transportCost C '' transportPlans x y)

/-- Explicit definition of `optimalValue`. -/
theorem optimalValue_def {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    optimalValue C x y = sInf (transportCost C '' transportPlans x y) :=
  rfl

/-- The set $\mathrm{argmin}_{\Pi \in \Pi(x, y)} \langle C, \Pi \rangle$ of optimal transport
plans between $x$ and $y$ for cost matrix $C$. -/
@[expose] def optimalPlans {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) : Set (Matrix (Fin I) (Fin J) ℝ) :=
  {P ∈ transportPlans x y | IsMinOn (transportCost C) (transportPlans x y) P}

/-- Explicit set-builder characterization of `optimalPlans`. -/
theorem optimalPlans_def {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    optimalPlans C x y =
      {P ∈ transportPlans x y | IsMinOn (transportCost C) (transportPlans x y) P} :=
  rfl

/-- Membership in `optimalPlans C x y` means feasibility in `transportPlans x y` and minimizing
`transportCost C` over `transportPlans x y`. -/
@[simp, grind =]
theorem mem_optimalPlans_iff {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} {P : Matrix (Fin I) (Fin J) ℝ} :
    P ∈ optimalPlans C x y ↔
      P ∈ transportPlans x y ∧ IsMinOn (transportCost C) (transportPlans x y) P :=
  Iff.rfl

/-- Every optimal transport plan is a feasible transport plan. -/
theorem optimalPlans_subset_transportPlans {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    optimalPlans C x y ⊆ transportPlans x y :=
  fun _ hP ↦ hP.1

/-- The set of transport costs over `transportPlans x y` is bounded below. -/
theorem bddBelow_image_transportCost {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    BddBelow (transportCost C '' transportPlans x y) :=
  ((isCompact_transportPlans x y).image (continuous_transportCost C)).bddBelow

/-- The optimal value is a lower bound for the cost of every feasible transport plan. -/
theorem optimalValue_le_transportCost {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} {P : Matrix (Fin I) (Fin J) ℝ}
    (hP : P ∈ transportPlans x y) :
    optimalValue C x y ≤ transportCost C P :=
  csInf_le (bddBelow_image_transportCost C x y) ⟨P, hP, rfl⟩

/-- Whenever `transportPlans x y` is nonempty, an optimal transport plan exists. -/
theorem optimalPlans_nonempty {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hne : (transportPlans x y).Nonempty) :
    (optimalPlans C x y).Nonempty :=
  (isCompact_transportPlans x y).exists_isMinOn hne (continuous_transportCost C).continuousOn

/-- For probability marginals $x \in \mathcal{P}_I$ and $y \in \mathcal{P}_J$, an optimal
transport plan always exists. -/
theorem optimalPlans_nonempty_of_mem_probSimplex {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    (optimalPlans C x y).Nonempty :=
  optimalPlans_nonempty C (transportPlans_nonempty hx hy)

/-- A matrix is an optimal transport plan if and only if it belongs to `transportPlans x y` and
attains `optimalValue C x y`. -/
theorem mem_optimalPlans_iff_transportCost_eq {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} {P : Matrix (Fin I) (Fin J) ℝ} :
    P ∈ optimalPlans C x y ↔ P ∈ transportPlans x y ∧ transportCost C P = optimalValue C x y := by
  refine ⟨fun ⟨hP, hmin⟩ ↦ ⟨hP, le_antisymm ?_ (optimalValue_le_transportCost hP)⟩,
    fun ⟨hP, heq⟩ ↦ ⟨hP, isMinOn_iff.mpr fun Q hQ ↦
      heq.trans_le (optimalValue_le_transportCost hQ)⟩⟩
  refine le_csInf ⟨transportCost C P, P, hP, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact isMinOn_iff.mp hmin Q hQ

/-- The set of optimal transport plans is compact. -/
theorem isCompact_optimalPlans {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    IsCompact (optimalPlans C x y) := by
  have heq : optimalPlans C x y =
      transportPlans x y ∩ {P | transportCost C P = optimalValue C x y} := by
    ext P
    exact mem_optimalPlans_iff_transportCost_eq
  rw [heq]
  exact (isCompact_transportPlans x y).inter_right
    (isClosed_eq (continuous_transportCost C) continuous_const)

/-- The set of optimal transport plans is convex over $\mathbb{R}$. -/
theorem convex_optimalPlans {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    Convex ℝ (optimalPlans C x y) := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  rw [mem_optimalPlans_iff_transportCost_eq] at hP₁ hP₂ ⊢
  refine ⟨convex_transportPlans x y hP₁.1 hP₂.1 ha hb hab, ?_⟩
  rw [transportCost_add, transportCost_smul, transportCost_smul, hP₁.2, hP₂.2, ← add_mul, hab,
    one_mul]

/-! ### Vertices of the transport polytope and Krein–Milman representation -/

/-- The vertex set $V(x, y)$ of extreme points of the transport polytope $\Pi(x, y)$. -/
@[expose] def transportVertices {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    Set (Matrix (Fin I) (Fin J) ℝ) :=
  (transportPlans x y).extremePoints ℝ

/-- Explicit definition of `transportVertices`. -/
theorem transportVertices_def {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    transportVertices x y = (transportPlans x y).extremePoints ℝ :=
  rfl

/-- Membership in `transportVertices x y` means being an $\mathbb{R}$-extreme point of
`transportPlans x y`. -/
@[simp, grind =]
theorem mem_transportVertices_iff {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    {V : Matrix (Fin I) (Fin J) ℝ} :
    V ∈ transportVertices x y ↔ V ∈ (transportPlans x y).extremePoints ℝ :=
  Iff.rfl

/-- Every vertex of the transport polytope belongs to `transportPlans x y`. -/
theorem transportVertices_subset {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    transportVertices x y ⊆ transportPlans x y :=
  extremePoints_subset

/-- Finite index type for the half-space inequalities cutting out `transportPlans x y`:
$I J$ entrywise nonnegativity constraints together with upper and lower inequalities for the $I$
row sums and $J$ column sums. -/
private abbrev ConstraintIdx (I J : ℕ) : Type :=
  (Fin I × Fin J) ⊕ Fin I ⊕ Fin I ⊕ Fin J ⊕ Fin J

/-- Linear functionals defining the half-space representation of `transportPlans x y`. -/
private def transportFunctional {I J : ℕ} :
    ConstraintIdx I J → Module.Dual ℝ (Matrix (Fin I) (Fin J) ℝ)
  | Sum.inl (i, j) =>
    { toFun := fun P ↦ P i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  | Sum.inr (Sum.inl i) =>
    { toFun := fun P ↦ ∑ j, P i j
      map_add' := fun P Q ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun a P ↦ by simp [Finset.mul_sum] }
  | Sum.inr (Sum.inr (Sum.inl i)) =>
    { toFun := fun P ↦ -∑ j, P i j
      map_add' := fun P Q ↦ by simp [Finset.sum_add_distrib, add_comm]
      map_smul' := fun a P ↦ by simp [Finset.mul_sum] }
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
    { toFun := fun P ↦ ∑ i, P i j
      map_add' := fun P Q ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun a P ↦ by simp [Finset.mul_sum] }
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) =>
    { toFun := fun P ↦ -∑ i, P i j
      map_add' := fun P Q ↦ by simp [Finset.sum_add_distrib, add_comm]
      map_smul' := fun a P ↦ by simp [Finset.mul_sum] }

/-- Right-hand thresholds for the half-space representation of `transportPlans x y`. -/
private def transportBound {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    ConstraintIdx I J → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl i) => x i
  | Sum.inr (Sum.inr (Sum.inl i)) => -x i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => y j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => -y j

/-- Identification of `transportPlans x y` with `TauCeti.polyhedron` over `ConstraintIdx I J`. -/
private theorem transportPlans_eq_polyhedron {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    transportPlans x y = TauCeti.polyhedron transportFunctional (transportBound x y) := by
  ext P
  rw [mem_transportPlans_iff, TauCeti.mem_polyhedron]
  constructor
  · rintro ⟨hP0, hrow, hcol⟩ idx
    rcases idx with ⟨i, j⟩ | i | i | j | j
    · exact hP0 i j
    · exact (hrow i).ge
    · exact neg_le_neg (hrow i).le
    · exact (hcol j).ge
    · exact neg_le_neg (hcol j).le
  · intro h
    refine ⟨fun i j ↦ h (Sum.inl (i, j)), fun i ↦ ?_, fun j ↦ ?_⟩
    · exact le_antisymm (neg_le_neg_iff.mp (h (Sum.inr (Sum.inr (Sum.inl i)))))
        (h (Sum.inr (Sum.inl i)))
    · exact le_antisymm (neg_le_neg_iff.mp (h (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))))
        (h (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))

/-- Active-constraint map injectivity on extreme points of a finite polyhedron. -/
private theorem injOn_activeSet_transportVertices {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    Set.InjOn (TauCeti.activeSet transportFunctional (transportBound x y))
      (transportVertices x y) := by
  intro V₁ hV₁ V₂ hV₂ hact
  rw [mem_transportVertices_iff, transportPlans_eq_polyhedron,
    TauCeti.mem_extremePoints_polyhedron_iff] at hV₁ hV₂
  refine sub_eq_zero.mp (hV₁.2 (V₁ - V₂) fun idx hidx ↦ ?_)
  have h₁ : transportFunctional idx V₁ = transportBound x y idx :=
    TauCeti.mem_activeSet.mp hidx
  have h₂ : transportFunctional idx V₂ = transportBound x y idx :=
    TauCeti.mem_activeSet.mp (hact ▸ hidx)
  rw [map_sub, h₁, h₂, sub_self]

/-- The set $V(x, y)$ of vertices of the transport polytope $\Pi(x, y)$ is finite. -/
theorem finite_transportVertices {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    (transportVertices x y).Finite :=
  Set.Finite.of_injOn
    (fun V _ ↦ Set.mem_univ (TauCeti.activeSet transportFunctional (transportBound x y) V))
    (injOn_activeSet_transportVertices x y) Set.finite_univ

/-- Local `LocallyConvexSpace` instance on real matrices via the underlying function space. -/
private local instance matrixLocallyConvexSpace {I J : ℕ} :
    LocallyConvexSpace ℝ (Matrix (Fin I) (Fin J) ℝ) :=
  inferInstanceAs (LocallyConvexSpace ℝ (Fin I → Fin J → ℝ))

/-- The transport polytope $\Pi(x, y)$ equals the convex hull of its vertex set $V(x, y)$. -/
theorem convexHull_transportVertices {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    convexHull ℝ (transportVertices x y) = transportPlans x y := by
  have hkm : closure (convexHull ℝ (transportVertices x y)) = transportPlans x y :=
    closure_convexHull_extremePoints (isCompact_transportPlans x y) (convex_transportPlans x y)
  rwa [((finite_transportVertices x y).isClosed_convexHull ℝ).closure_eq] at hkm

/-- Whenever `transportPlans x y` is nonempty, `transportVertices x y` is nonempty. -/
theorem transportVertices_nonempty {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hne : (transportPlans x y).Nonempty) :
    (transportVertices x y).Nonempty :=
  (isCompact_transportPlans x y).extremePoints_nonempty hne

/-- For probability marginals $x \in \mathcal{P}_I$ and $y \in \mathcal{P}_J$, the vertex set
$V(x, y)$ is nonempty. -/
theorem transportVertices_nonempty_of_mem_probSimplex {I J : ℕ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    (transportVertices x y).Nonempty :=
  transportVertices_nonempty (transportPlans_nonempty hx hy)

/-- Every transport plan $P \in \Pi(x, y)$ is a finite convex combination of the vertices in
`(finite_transportVertices x y).toFinset`. -/
theorem exists_convex_comb_transportVertices {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y) :
    ∃ t : Matrix (Fin I) (Fin J) ℝ → ℝ,
      (∀ V ∈ (finite_transportVertices x y).toFinset, 0 ≤ t V) ∧
      (∑ V ∈ (finite_transportVertices x y).toFinset, t V = 1) ∧
      ∑ V ∈ (finite_transportVertices x y).toFinset, t V • V = P := by
  have hmem : P ∈ convexHull ℝ ((finite_transportVertices x y).toFinset : Set _) := by
    rw [Set.Finite.coe_toFinset, convexHull_transportVertices]
    exact hP
  exact Finset.mem_convexHull'.mp hmem

/-- When `transportPlans x y` is nonempty, the infimum of the linear cost `transportCost C` over
the vertex set $V(x, y)$ coincides with `optimalValue C x y`. -/
theorem sInf_transportVertices_eq_optimalValue {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hne : (transportPlans x y).Nonempty) :
    sInf (transportCost C '' transportVertices x y) = optimalValue C x y := by
  have hVne : (transportVertices x y).Nonempty := transportVertices_nonempty hne
  have hVbdd : BddBelow (transportCost C '' transportVertices x y) :=
    (bddBelow_image_transportCost C x y).mono (Set.image_mono (transportVertices_subset x y))
  refine le_antisymm ?_
    (csInf_le_csInf (bddBelow_image_transportCost C x y) (hVne.image _)
      (Set.image_mono (transportVertices_subset x y)))
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨t, ht0, ht1, rfl⟩ := exists_convex_comb_transportVertices hP
  set v₀ := sInf (transportCost C '' transportVertices x y)
  calc
    v₀ = (∑ V ∈ (finite_transportVertices x y).toFinset, t V) * v₀ := by rw [ht1, one_mul]
    _ = ∑ V ∈ (finite_transportVertices x y).toFinset, t V * v₀ := Finset.sum_mul ..
    _ ≤ ∑ V ∈ (finite_transportVertices x y).toFinset, t V * transportCost C V := by
      refine Finset.sum_le_sum fun V hV ↦ mul_le_mul_of_nonneg_left ?_ (ht0 V hV)
      exact csInf_le hVbdd ⟨V, (finite_transportVertices x y).mem_toFinset.mp hV, rfl⟩
    _ = transportCost C (∑ V ∈ (finite_transportVertices x y).toFinset, t V • V) := by
      simp [transportCost_sum, transportCost_smul]

/-- For probability marginals $x \in \mathcal{P}_I$ and $y \in \mathcal{P}_J$, the infimum of
`transportCost C` over $V(x, y)$ equals `optimalValue C x y`. -/
theorem sInf_transportVertices_eq_optimalValue_of_mem_probSimplex {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    sInf (transportCost C '' transportVertices x y) = optimalValue C x y :=
  sInf_transportVertices_eq_optimalValue C (transportPlans_nonempty hx hy)

/-- The set $V_0(x, y) = \mathrm{argmin}_{V \in V(x, y)} \langle C, V \rangle$ of vertices of
$\Pi(x, y)$ minimizing `transportCost C` among all vertices. -/
@[expose] def optimalVertices {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) : Set (Matrix (Fin I) (Fin J) ℝ) :=
  {V ∈ transportVertices x y | IsMinOn (transportCost C) (transportVertices x y) V}

/-- Explicit set-builder characterization of `optimalVertices`. -/
theorem optimalVertices_def {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    optimalVertices C x y =
      {V ∈ transportVertices x y | IsMinOn (transportCost C) (transportVertices x y) V} :=
  rfl

/-- Membership in `optimalVertices C x y` means being a vertex of $\Pi(x, y)$ that minimizes
`transportCost C` on `transportVertices x y`. -/
@[simp, grind =]
theorem mem_optimalVertices_iff {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} {V : Matrix (Fin I) (Fin J) ℝ} :
    V ∈ optimalVertices C x y ↔
      V ∈ transportVertices x y ∧ IsMinOn (transportCost C) (transportVertices x y) V :=
  Iff.rfl

/-- Every optimal vertex is a vertex of $\Pi(x, y)$, and optimal vertices are exactly the vertices
that are optimal transport plans. -/
theorem optimalVertices_eq_inter {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    optimalVertices C x y = transportVertices x y ∩ optimalPlans C x y := by
  ext V
  rw [mem_optimalVertices_iff, mem_inter_iff, mem_optimalPlans_iff_transportCost_eq]
  refine and_congr_right fun hV ↦ ?_
  have hP : V ∈ transportPlans x y := transportVertices_subset x y hV
  have hsInf : sInf (transportCost C '' transportVertices x y) = optimalValue C x y :=
    sInf_transportVertices_eq_optimalValue C ⟨V, hP⟩
  have hVbdd : BddBelow (transportCost C '' transportVertices x y) :=
    (bddBelow_image_transportCost C x y).mono (Set.image_mono (transportVertices_subset x y))
  constructor
  · intro hmin
    refine ⟨hP, le_antisymm ?_ (optimalValue_le_transportCost hP)⟩
    rw [← hsInf]
    refine le_csInf ⟨transportCost C V, V, hV, rfl⟩ ?_
    rintro _ ⟨W, hW, rfl⟩
    exact isMinOn_iff.mp hmin W hW
  · rintro ⟨_, heq⟩
    refine isMinOn_iff.mpr fun W hW ↦ ?_
    rw [heq, ← hsInf]
    exact csInf_le hVbdd ⟨W, hW, rfl⟩

/-- Whenever `transportPlans x y` is nonempty, `optimalVertices C x y` is nonempty. -/
theorem optimalVertices_nonempty {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hne : (transportPlans x y).Nonempty) :
    (optimalVertices C x y).Nonempty :=
  (finite_transportVertices x y).isCompact.exists_isMinOn (transportVertices_nonempty hne)
    (continuous_transportCost C).continuousOn

/-- For probability marginals $x \in \mathcal{P}_I$ and $y \in \mathcal{P}_J$, at least one
optimal vertex exists. -/
theorem optimalVertices_nonempty_of_mem_probSimplex {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    (optimalVertices C x y).Nonempty :=
  optimalVertices_nonempty C (transportPlans_nonempty hx hy)

/-! ### Nontriviality and suboptimality gap -/

/-- The nontriviality assumption $\Pi(x, y) \neq \mathrm{argmin}_{\Pi \in \Pi(x, y)} \langle C, \Pi
\rangle$, ensuring that not every feasible transport plan is already optimal. -/
@[expose] def IsNontrivialTransport {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) : Prop :=
  transportPlans x y ≠ optimalPlans C x y

/-- Explicit definition of `IsNontrivialTransport`. -/
theorem isNontrivialTransport_def {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    IsNontrivialTransport C x y ↔ transportPlans x y ≠ optimalPlans C x y :=
  Iff.rfl

/-- Simp characterization of `IsNontrivialTransport`. -/
@[simp, grind =]
theorem isNontrivialTransport_iff {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} :
    IsNontrivialTransport C x y ↔ transportPlans x y ≠ optimalPlans C x y :=
  Iff.rfl

/-- Under `IsNontrivialTransport C x y`, the feasible set `transportPlans x y` is nonempty. -/
theorem IsNontrivialTransport.transportPlans_nonempty {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hxy : IsNontrivialTransport C x y) :
    (transportPlans x y).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro hemp
  apply hxy
  exact Subset.antisymm (hemp ▸ empty_subset _)
    ((optimalPlans_subset_transportPlans C x y).trans (hemp ▸ Subset.rfl))

/-- If $I \le 1$, then $\Pi(x, y) = \{x \otimes y\}$ for all $x \in \mathcal{P}_I$ and
$y \in \mathcal{P}_J$. -/
private theorem transportPlans_eq_singleton_prodPlan_of_rows_le_one {I J : ℕ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    (hI : I ≤ 1) :
    transportPlans x y = {prodPlan x y} := by
  refine Subset.antisymm (fun P hP ↦ mem_singleton_iff.mpr ?_)
    (singleton_subset_iff.mpr (prodPlan_mem_transportPlans hx hy))
  ext i j
  have hxi : x i = 1 := by
    have hsum : ∑ i' : Fin I, x i' = x i :=
      Finset.sum_eq_single i (fun i' _ hi' ↦ absurd (Fin.ext (by omega)) hi')
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    exact hsum.symm.trans hx.2
  have hPij : P i j = y j := by
    have hsum : ∑ i' : Fin I, P i' j = P i j :=
      Finset.sum_eq_single i (fun i' _ hi' ↦ absurd (Fin.ext (by omega)) hi')
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    exact hsum.symm.trans (hP.2.2 j)
  simp [hPij, hxi]

/-- If $J \le 1$, then $\Pi(x, y) = \{x \otimes y\}$ for all $x \in \mathcal{P}_I$ and
$y \in \mathcal{P}_J$. -/
private theorem transportPlans_eq_singleton_prodPlan_of_cols_le_one {I J : ℕ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    (hJ : J ≤ 1) :
    transportPlans x y = {prodPlan x y} := by
  refine Subset.antisymm (fun P hP ↦ mem_singleton_iff.mpr ?_)
    (singleton_subset_iff.mpr (prodPlan_mem_transportPlans hx hy))
  ext i j
  have hyj : y j = 1 := by
    have hsum : ∑ j' : Fin J, y j' = y j :=
      Finset.sum_eq_single j (fun j' _ hj' ↦ absurd (Fin.ext (by omega)) hj')
        (fun hj ↦ absurd (Finset.mem_univ j) hj)
    exact hsum.symm.trans hy.2
  have hPij : P i j = x i := by
    have hsum : ∑ j' : Fin J, P i j' = P i j :=
      Finset.sum_eq_single j (fun j' _ hj' ↦ absurd (Fin.ext (by omega)) hj')
        (fun hj ↦ absurd (Finset.mem_univ j) hj)
    exact hsum.symm.trans (hP.2.1 i)
  simp [hPij, hyj]

/-- Under `IsNontrivialTransport C x y` for probability marginals $x \in \mathcal{P}_I$ and
$y \in \mathcal{P}_J$, there exists a feasible transport plan distinct from $x \otimes y$. -/
theorem exists_mem_transportPlans_ne_prodPlan {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    (hxy : IsNontrivialTransport C x y) :
    ∃ P ∈ transportPlans x y, P ≠ prodPlan x y := by
  by_contra h
  push Not at h
  have hsing : transportPlans x y = {prodPlan x y} :=
    Subset.antisymm (fun P hP ↦ mem_singleton_iff.mpr (h P hP))
      (singleton_subset_iff.mpr (prodPlan_mem_transportPlans hx hy))
  apply hxy
  refine Subset.antisymm (fun P hP ↦ ⟨hP, isMinOn_iff.mpr fun Q hQ ↦ ?_⟩)
    (optimalPlans_subset_transportPlans C x y)
  rw [hsing] at hP hQ
  rw [mem_singleton_iff.mp hP, mem_singleton_iff.mp hQ]

/-- Under `IsNontrivialTransport C x y` for probability marginals $x \in \mathcal{P}_I$ and
$y \in \mathcal{P}_J$, both dimensions satisfy $I \ge 2$ and $J \ge 2$, hence $I J \ge 4$. -/
theorem two_le_rows_and_cols {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    (hxy : IsNontrivialTransport C x y) :
    2 ≤ I ∧ 2 ≤ J ∧ 4 ≤ I * J := by
  obtain ⟨P, hP, hne⟩ := exists_mem_transportPlans_ne_prodPlan hx hy hxy
  have hI : 2 ≤ I := by
    by_contra h
    have hsing := transportPlans_eq_singleton_prodPlan_of_rows_le_one hx hy (by omega)
    exact hne (mem_singleton_iff.mp (hsing ▸ hP))
  have hJ : 2 ≤ J := by
    by_contra h
    have hsing := transportPlans_eq_singleton_prodPlan_of_cols_le_one hx hy (by omega)
    exact hne (mem_singleton_iff.mp (hsing ▸ hP))
  exact ⟨hI, hJ, Nat.mul_le_mul hI hJ⟩

/-- Under `IsNontrivialTransport C x y`, the set $V(x, y) \setminus V_0(x, y)$ of suboptimal
vertices is nonempty. -/
theorem suboptimalVertices_nonempty {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hxy : IsNontrivialTransport C x y) :
    (transportVertices x y \ optimalVertices C x y).Nonempty := by
  rw [nonempty_iff_ne_empty, ne_eq, sdiff_eq_empty]
  intro hsub
  apply hxy
  refine Subset.antisymm ?_ (optimalPlans_subset_transportPlans C x y)
  rw [← convexHull_transportVertices x y]
  refine convexHull_min ?_ (convex_optimalPlans C x y)
  exact hsub.trans ((optimalVertices_eq_inter C x y).trans_subset inter_subset_right)

/-- Extended-real suboptimality gap
$\Delta_C(x, y) = \inf_{V' \in V(x, y) \setminus V_0(x, y)} \langle C, V' \rangle -
\inf_{V \in V(x, y)} \langle C, V \rangle \in [-\infty, \infty]$, taking the value $\infty$ when no
suboptimal vertex exists. -/
@[expose] noncomputable def suboptimalityGapEReal {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) : EReal :=
  sInf ((fun V ↦ (transportCost C V : EReal)) '' (transportVertices x y \ optimalVertices C x y)) -
    ((sInf (transportCost C '' transportVertices x y) : ℝ) : EReal)

/-- Explicit definition of `suboptimalityGapEReal`. -/
theorem suboptimalityGapEReal_def {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    suboptimalityGapEReal C x y =
      sInf ((fun V ↦ (transportCost C V : EReal)) ''
          (transportVertices x y \ optimalVertices C x y)) -
        ((sInf (transportCost C '' transportVertices x y) : ℝ) : EReal) :=
  rfl

/-- Real-valued suboptimality gap
$\Delta_C(x, y) = \inf_{V' \in V(x, y) \setminus V_0(x, y)} \langle C, V' \rangle -
\inf_{V \in V(x, y)} \langle C, V \rangle$. -/
@[expose] noncomputable def suboptimalityGap {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) : ℝ :=
  sInf (transportCost C '' (transportVertices x y \ optimalVertices C x y)) -
    sInf (transportCost C '' transportVertices x y)

/-- Explicit definition of `suboptimalityGap`. -/
theorem suboptimalityGap_def {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    suboptimalityGap C x y =
      sInf (transportCost C '' (transportVertices x y \ optimalVertices C x y)) -
        sInf (transportCost C '' transportVertices x y) :=
  rfl

/-- Existence of a minimizer attaining `sInf` of a real function over a nonempty finite set. -/
private theorem exists_mem_eq_sInf_of_finite {α : Type*} {s : Set α} (hs : s.Finite)
    (hne : s.Nonempty) (f : α → ℝ) :
    ∃ a₀ ∈ s, f a₀ = sInf (f '' s) ∧ ∀ a ∈ s, f a₀ ≤ f a := by
  obtain ⟨a₀, ha₀, hmin⟩ := hs.toFinset.exists_min_image f (hs.toFinset_nonempty.mpr hne)
  have ha₀s : a₀ ∈ s := hs.mem_toFinset.mp ha₀
  have hall : ∀ a ∈ s, f a₀ ≤ f a := fun a ha ↦ hmin a (hs.mem_toFinset.mpr ha)
  refine ⟨a₀, ha₀s, le_antisymm ?_ (csInf_le (hs.image f).bddBelow ⟨a₀, ha₀s, rfl⟩), hall⟩
  refine le_csInf (hne.image f) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact hall a ha

/-- Compatibility of `Real.toEReal` with `sInf` over a nonempty finite set. -/
private theorem sInf_coe_ereal_image_eq {α : Type*} {s : Set α} (hs : s.Finite)
    (hne : s.Nonempty) (f : α → ℝ) :
    sInf ((fun a ↦ (f a : EReal)) '' s) = ((sInf (f '' s) : ℝ) : EReal) := by
  obtain ⟨a₀, ha₀, heq, hall⟩ := exists_mem_eq_sInf_of_finite hs hne f
  rw [← heq]
  refine le_antisymm (sInf_le ⟨a₀, ha₀, rfl⟩) (le_sInf ?_)
  rintro _ ⟨a, ha, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hall a ha)

/-- When `IsNontrivialTransport C x y` fails, every vertex is optimal and the extended-real
suboptimality gap equals $\infty$. -/
theorem suboptimalityGapEReal_eq_top_of_not_isNontrivialTransport {I J : ℕ}
    {C : Matrix (Fin I) (Fin J) ℝ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hxy : ¬ IsNontrivialTransport C x y) :
    suboptimalityGapEReal C x y = ⊤ := by
  have heq : transportPlans x y = optimalPlans C x y := not_not.mp hxy
  have hdiff : transportVertices x y \ optimalVertices C x y = ∅ := by
    rw [optimalVertices_eq_inter, ← heq,
      inter_eq_left.mpr (transportVertices_subset x y), Set.sdiff_self]
  simp [suboptimalityGapEReal, hdiff]

/-- Under `IsNontrivialTransport C x y`, the extended-real suboptimality gap coincides with the
coercion of the finite real `suboptimalityGap C x y`. -/
theorem suboptimalityGapEReal_eq_coe_of_isNontrivialTransport {I J : ℕ}
    {C : Matrix (Fin I) (Fin J) ℝ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hxy : IsNontrivialTransport C x y) :
    suboptimalityGapEReal C x y = (suboptimalityGap C x y : EReal) := by
  have hsfin : (transportVertices x y \ optimalVertices C x y).Finite :=
    (finite_transportVertices x y).subset sdiff_subset
  rw [suboptimalityGapEReal, suboptimalityGap, EReal.coe_sub,
    sInf_coe_ereal_image_eq hsfin (suboptimalVertices_nonempty hxy)]

/-- Under `IsNontrivialTransport C x y`, the suboptimality gap $\Delta_C(x, y)$ is strictly
positive. -/
theorem suboptimalityGap_pos {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hxy : IsNontrivialTransport C x y) :
    0 < suboptimalityGap C x y := by
  have hsfin : (transportVertices x y \ optimalVertices C x y).Finite :=
    (finite_transportVertices x y).subset sdiff_subset
  obtain ⟨V₀, ⟨hV₀, hV₀not⟩, heq, _⟩ :=
    exists_mem_eq_sInf_of_finite hsfin (suboptimalVertices_nonempty hxy) (transportCost C)
  rw [suboptimalityGap, ← heq,
    sInf_transportVertices_eq_optimalValue C hxy.transportPlans_nonempty, sub_pos]
  have hV₀plan : V₀ ∈ transportPlans x y := transportVertices_subset x y hV₀
  have hV₀notOpt : V₀ ∉ optimalPlans C x y := fun hopt ↦
    hV₀not (by rw [optimalVertices_eq_inter]; exact ⟨hV₀, hopt⟩)
  have hne : optimalValue C x y ≠ transportCost C V₀ := fun h ↦
    hV₀notOpt (mem_optimalPlans_iff_transportCost_eq.mpr ⟨hV₀plan, h.symm⟩)
  exact (optimalValue_le_transportCost hV₀plan).lt_of_ne hne

/-- For every suboptimal vertex $V' \in V(x, y) \setminus V_0(x, y)$, the suboptimality gap bounds
$\langle C, V' \rangle - \inf_{\Pi \in \Pi(x, y)} \langle C, \Pi \rangle$ from below. -/
theorem suboptimalityGap_le_sub_optimalValue {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} {V' : Matrix (Fin I) (Fin J) ℝ}
    (hV' : V' ∈ transportVertices x y \ optimalVertices C x y) :
    suboptimalityGap C x y ≤ transportCost C V' - optimalValue C x y := by
  have hne : (transportPlans x y).Nonempty := ⟨V', transportVertices_subset x y hV'.1⟩
  have hsfin : (transportVertices x y \ optimalVertices C x y).Finite :=
    (finite_transportVertices x y).subset sdiff_subset
  rw [suboptimalityGap, sInf_transportVertices_eq_optimalValue C hne]
  exact sub_le_sub_right
    (csInf_le (hsfin.image (transportCost C)).bddBelow ⟨V', hV', rfl⟩) _

/-- Under `IsNontrivialTransport C x y`, every feasible transport plan $P \in \Pi(x, y)$ decomposes
as $P = (1 - t) P_{\mathrm{opt}} + t P_{\mathrm{sub}}$ with $t \in [0, 1]$, an optimal plan
$P_{\mathrm{opt}} \in \mathrm{argmin}_{\Pi \in \Pi(x, y)} \langle C, \Pi \rangle$, and a feasible
plan $P_{\mathrm{sub}} \in \Pi(x, y)$ satisfying
$t \Delta_C(x, y) \le \langle C, P \rangle - \inf_{\Pi \in \Pi(x, y)} \langle C, \Pi \rangle$, with
$t > 0$ whenever $P$ is not optimal. -/
theorem exists_optimal_suboptimal_decomposition {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hxy : IsNontrivialTransport C x y)
    {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ P_opt ∈ optimalPlans C x y, ∃ P_sub ∈ transportPlans x y,
      P = (1 - t) • P_opt + t • P_sub ∧
      t * suboptimalityGap C x y ≤ transportCost C P - optimalValue C x y ∧
      (P ∉ optimalPlans C x y → 0 < t) := by
  classical
  set Vfin := (finite_transportVertices x y).toFinset
  obtain ⟨w, hw0, hw1, hwP⟩ := exists_convex_comb_transportVertices hP
  set V0 := Vfin.filter (· ∈ optimalVertices C x y)
  set V1 := Vfin.filter (· ∉ optimalVertices C x y)
  set t : ℝ := ∑ V ∈ V1, w V
  have hsplit_w : (∑ V ∈ V0, w V) + t = 1 := by
    rw [← hw1]
    exact Finset.sum_filter_add_sum_filter_not Vfin (· ∈ optimalVertices C x y) w
  have hsplit_V : (∑ V ∈ V0, w V • V) + (∑ V ∈ V1, w V • V) = P := by
    rw [← hwP]
    exact Finset.sum_filter_add_sum_filter_not Vfin (· ∈ optimalVertices C x y) (fun V ↦ w V • V)
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun V hV ↦ hw0 V (Finset.mem_of_mem_filter V hV)
  have h1mt : ∑ V ∈ V0, w V = 1 - t := eq_sub_of_add_eq hsplit_w
  have ht1 : t ≤ 1 := by
    have h0 : 0 ≤ ∑ V ∈ V0, w V :=
      Finset.sum_nonneg fun V hV ↦ hw0 V (Finset.mem_of_mem_filter V hV)
    linarith
  have hopt_ex : ∃ P_opt ∈ optimalPlans C x y, (1 - t) • P_opt = ∑ V ∈ V0, w V • V := by
    rcases (sub_nonneg.mpr ht1).eq_or_lt with h1mt0 | h1mt_pos
    · obtain ⟨V_star, hV_star⟩ := optimalVertices_nonempty C ⟨P, hP⟩
      have hwV0 : ∀ V ∈ V0, w V = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun V hV ↦
          hw0 V (Finset.mem_of_mem_filter V hV)).mp (h1mt.trans h1mt0.symm)
      refine ⟨V_star, ((optimalVertices_eq_inter C x y) ▸ hV_star).2, ?_⟩
      rw [← h1mt0, zero_smul, eq_comm]
      exact Finset.sum_eq_zero fun V hV ↦ by simp [hwV0 V hV]
    · set P_opt := ∑ V ∈ V0, ((1 - t)⁻¹ * w V) • V
      have hmem_hull : P_opt ∈ convexHull ℝ (V0 : Set (Matrix (Fin I) (Fin J) ℝ)) := by
        refine Finset.mem_convexHull'.mpr ⟨fun V ↦ (1 - t)⁻¹ * w V, fun V hV ↦ ?_, ?_, rfl⟩
        · exact mul_nonneg (inv_nonneg.mpr h1mt_pos.le) (hw0 V (Finset.mem_of_mem_filter V hV))
        · rw [← Finset.mul_sum, h1mt, inv_mul_cancel₀ h1mt_pos.ne']
      have hP_opt : P_opt ∈ optimalPlans C x y := by
        refine convexHull_min ?_ (convex_optimalPlans C x y) hmem_hull
        intro V hV
        have hVopt : V ∈ optimalVertices C x y := (Finset.mem_filter.mp hV).2
        exact ((optimalVertices_eq_inter C x y) ▸ hVopt).2
      refine ⟨P_opt, hP_opt, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      rw [smul_smul, mul_inv_cancel_left₀ h1mt_pos.ne']
  have hsub_ex : ∃ P_sub ∈ transportPlans x y,
      t • P_sub = ∑ V ∈ V1, w V • V ∧
        suboptimalityGap C x y ≤ transportCost C P_sub - optimalValue C x y := by
    rcases ht0.eq_or_lt with ht_zero | ht_pos
    · obtain ⟨V', hV'⟩ := suboptimalVertices_nonempty hxy
      have hwV1 : ∀ V ∈ V1, w V = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun V hV ↦
          hw0 V (Finset.mem_of_mem_filter V hV)).mp ht_zero.symm
      refine ⟨V', transportVertices_subset x y hV'.1, ?_, suboptimalityGap_le_sub_optimalValue hV'⟩
      rw [← ht_zero, zero_smul, eq_comm]
      exact Finset.sum_eq_zero fun V hV ↦ by simp [hwV1 V hV]
    · set P_sub := ∑ V ∈ V1, (t⁻¹ * w V) • V
      have hsum1 : ∑ V ∈ V1, t⁻¹ * w V = 1 := by
        rw [← Finset.mul_sum, inv_mul_cancel₀ ht_pos.ne']
      have hmem_hull : P_sub ∈ convexHull ℝ (V1 : Set (Matrix (Fin I) (Fin J) ℝ)) := by
        refine Finset.mem_convexHull'.mpr ⟨fun V ↦ t⁻¹ * w V, fun V hV ↦ ?_, hsum1, rfl⟩
        exact mul_nonneg (inv_nonneg.mpr ht_pos.le) (hw0 V (Finset.mem_of_mem_filter V hV))
      have hP_sub : P_sub ∈ transportPlans x y := by
        refine convexHull_min ?_ (convex_transportPlans x y) hmem_hull
        intro V hV
        have hVvert : V ∈ transportVertices x y :=
          (finite_transportVertices x y).mem_toFinset.mp (Finset.mem_filter.mp hV).1
        exact transportVertices_subset x y hVvert
      have hsmul : t • P_sub = ∑ V ∈ V1, w V • V := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun V _ ↦ ?_
        rw [smul_smul, mul_inv_cancel_left₀ ht_pos.ne']
      have hgap : suboptimalityGap C x y ≤ transportCost C P_sub - optimalValue C x y := by
        rw [le_sub_iff_add_le]
        calc
          suboptimalityGap C x y + optimalValue C x y
              = (∑ V ∈ V1, t⁻¹ * w V) * (suboptimalityGap C x y + optimalValue C x y) := by
                rw [hsum1, one_mul]
          _ = ∑ V ∈ V1, (t⁻¹ * w V) * (suboptimalityGap C x y + optimalValue C x y) :=
                Finset.sum_mul ..
          _ ≤ ∑ V ∈ V1, (t⁻¹ * w V) * transportCost C V := by
                refine Finset.sum_le_sum fun V hV ↦ mul_le_mul_of_nonneg_left ?_
                  (mul_nonneg (inv_nonneg.mpr ht_pos.le) (hw0 V (Finset.mem_of_mem_filter V hV)))
                have hVdiff : V ∈ transportVertices x y \ optimalVertices C x y :=
                  ⟨(finite_transportVertices x y).mem_toFinset.mp (Finset.mem_filter.mp hV).1,
                    (Finset.mem_filter.mp hV).2⟩
                linarith [suboptimalityGap_le_sub_optimalValue hVdiff]
          _ = transportCost C P_sub := by simp [P_sub, transportCost_sum, transportCost_smul]
      exact ⟨P_sub, hP_sub, hsmul, hgap⟩
  obtain ⟨P_opt, hP_opt, hP_opt_eq⟩ := hopt_ex
  obtain ⟨P_sub, hP_sub, hP_sub_eq, hgap_sub⟩ := hsub_ex
  have hdecomp : P = (1 - t) • P_opt + t • P_sub := by
    rw [hP_opt_eq, hP_sub_eq, hsplit_V]
  have hcost_opt : transportCost C P_opt = optimalValue C x y :=
    (mem_optimalPlans_iff_transportCost_eq.mp hP_opt).2
  have hcost_diff : transportCost C P - optimalValue C x y =
      t * (transportCost C P_sub - optimalValue C x y) := by
    calc
      transportCost C P - optimalValue C x y
          = (1 - t) * transportCost C P_opt + t * transportCost C P_sub - optimalValue C x y := by
            rw [hdecomp, transportCost_add, transportCost_smul, transportCost_smul]
      _ = (1 - t) * optimalValue C x y + t * transportCost C P_sub - optimalValue C x y := by
            rw [hcost_opt]
      _ = t * (transportCost C P_sub - optimalValue C x y) := by ring
  refine ⟨t, ⟨ht0, ht1⟩, P_opt, hP_opt, P_sub, hP_sub, hdecomp, ?_, fun hnotOpt ↦ ?_⟩
  · rw [hcost_diff]
    exact mul_le_mul_of_nonneg_left hgap_sub ht0
  · refine ht0.lt_of_ne' fun ht_eq ↦ hnotOpt ?_
    have hPP : P = P_opt := by simpa [ht_eq] using hdecomp
    exact hPP ▸ hP_opt

/-! ### Positive-marginal scaling identities -/

/-- Scaling both marginals by $a > 0$ scales the transport polytope pointwise:
$\Pi(a x, a y) = a \Pi(x, y)$. -/
theorem transportPlans_smul {I J : ℕ} {a : ℝ} (ha : 0 < a) (x : Fin I → ℝ) (y : Fin J → ℝ) :
    transportPlans (a • x) (a • y) = a • transportPlans x y := by
  ext Q
  constructor
  · intro hQ
    refine ⟨a⁻¹ • Q, ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr ha.le) (hQ.1 i j), fun i ↦ ?_,
      fun j ↦ ?_⟩, smul_inv_smul₀ ha.ne' Q⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hQ.2.1 i, Pi.smul_apply,
        inv_mul_cancel_left₀ ha.ne']
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hQ.2.2 j, Pi.smul_apply,
        inv_mul_cancel_left₀ ha.ne']
  · rintro ⟨P, hP, rfl⟩
    refine ⟨fun i j ↦ mul_nonneg ha.le (hP.1 i j), fun i ↦ ?_, fun j ↦ ?_⟩
    · simp [← Finset.mul_sum, hP.2.1 i]
    · simp [← Finset.mul_sum, hP.2.2 j]

/-- For $a > 0$ and probability marginals $x \in \mathcal{P}_I$, $y \in \mathcal{P}_J$, the scaled
product coupling $a (x \otimes y)$ lies in $\Pi(a x, a y)$. -/
theorem smul_prodPlan_mem_transportPlans {I J : ℕ} {a : ℝ} (ha : 0 < a)
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    a • prodPlan x y ∈ transportPlans (a • x) (a • y) := by
  rw [transportPlans_smul ha]
  exact Set.smul_mem_smul_set (prodPlan_mem_transportPlans hx hy)

/-- Scaling both marginals by $a > 0$ scales the vertex set pointwise:
$V(a x, a y) = a V(x, y)$. -/
theorem transportVertices_smul {I J : ℕ} {a : ℝ} (ha : 0 < a) (x : Fin I → ℝ) (y : Fin J → ℝ) :
    transportVertices (a • x) (a • y) = a • transportVertices x y := by
  let e : Matrix (Fin I) (Fin J) ℝ ≃ₗ[ℝ] Matrix (Fin I) (Fin J) ℝ :=
    DistribMulAction.toLinearEquiv ℝ (Matrix (Fin I) (Fin J) ℝ) (Units.mk0 a ha.ne')
  have himg : ∀ s : Set (Matrix (Fin I) (Fin J) ℝ), e '' s = a • s := fun s ↦ by
    ext P
    simp [e, Units.smul_def, mem_smul_set]
  rw [transportVertices, transportVertices, transportPlans_smul ha, ← himg, ← himg,
    image_extremePoints]

/-- Auxiliary inclusion: scaling an optimal plan by $a > 0$ yields an optimal plan for scaled
marginals. -/
private theorem smul_mem_optimalPlans {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) {a : ℝ} (ha : 0 < a)
    {x : Fin I → ℝ} {y : Fin J → ℝ} {P : Matrix (Fin I) (Fin J) ℝ}
    (hP : P ∈ optimalPlans C x y) :
    a • P ∈ optimalPlans C (a • x) (a • y) := by
  refine ⟨by rw [transportPlans_smul ha]; exact Set.smul_mem_smul_set hP.1,
    isMinOn_iff.mpr fun Q' hQ' ↦ ?_⟩
  rw [transportPlans_smul ha] at hQ'
  obtain ⟨Q, hQ, rfl⟩ := hQ'
  rw [transportCost_smul, transportCost_smul]
  exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hP.2 Q hQ) ha.le

/-- When `transportPlans x y` is nonempty and $a > 0$, the optimal transport cost scales linearly:
$\inf_{\widetilde{\Pi} \in \Pi(a x, a y)} \langle C, \widetilde{\Pi} \rangle =
a \inf_{\Pi \in \Pi(x, y)} \langle C, \Pi \rangle$. -/
theorem optimalValue_smul {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) {a : ℝ} (ha : 0 < a)
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hne : (transportPlans x y).Nonempty) :
    optimalValue C (a • x) (a • y) = a * optimalValue C x y := by
  obtain ⟨P, hP⟩ := optimalPlans_nonempty C hne
  have haP : a • P ∈ optimalPlans C (a • x) (a • y) := smul_mem_optimalPlans C ha hP
  rw [← (mem_optimalPlans_iff_transportCost_eq.mp haP).2, transportCost_smul,
    (mem_optimalPlans_iff_transportCost_eq.mp hP).2]

/-- Scaling both marginals by $a > 0$ scales the set of optimal transport plans pointwise. -/
theorem optimalPlans_smul {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) {a : ℝ} (ha : 0 < a)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    optimalPlans C (a • x) (a • y) = a • optimalPlans C x y := by
  ext Q
  constructor
  · intro hQ
    have hinv : a⁻¹ • Q ∈ optimalPlans C x y := by
      simpa [inv_smul_smul₀ ha.ne'] using smul_mem_optimalPlans C (inv_pos.mpr ha) hQ
    exact ⟨a⁻¹ • Q, hinv, smul_inv_smul₀ ha.ne' Q⟩
  · rintro ⟨P, hP, rfl⟩
    exact smul_mem_optimalPlans C ha hP

/-- Scaling both marginals by $a > 0$ scales the set of optimal vertices pointwise. -/
theorem optimalVertices_smul {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) {a : ℝ} (ha : 0 < a)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    optimalVertices C (a • x) (a • y) = a • optimalVertices C x y := by
  ext Q
  rw [optimalVertices_eq_inter, optimalVertices_eq_inter, transportVertices_smul ha,
    optimalPlans_smul C ha]
  constructor
  · rintro ⟨⟨V₁, hV₁, rfl⟩, ⟨V₂, hV₂, hEq⟩⟩
    have hV₁₂ : V₁ = V₂ := (smul_right_injective _ ha.ne') hEq.symm
    exact ⟨V₁, ⟨hV₁, hV₁₂ ▸ hV₂⟩, rfl⟩
  · rintro ⟨V, ⟨hV₁, hV₂⟩, rfl⟩
    exact ⟨Set.smul_mem_smul_set hV₁, Set.smul_mem_smul_set hV₂⟩

/-- For $a > 0$, nontriviality of the optimal transport problem is invariant under scaling both
marginals by $a$. -/
theorem isNontrivialTransport_smul_iff {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    {a : ℝ} (ha : 0 < a) (x : Fin I → ℝ) (y : Fin J → ℝ) :
    IsNontrivialTransport C (a • x) (a • y) ↔ IsNontrivialTransport C x y := by
  rw [isNontrivialTransport_iff, isNontrivialTransport_iff, transportPlans_smul ha,
    optimalPlans_smul C ha]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ congrArg (a • ·) h⟩
  have hinv := congrArg (a⁻¹ • ·) h
  simpa [smul_smul, inv_mul_cancel₀ ha.ne'] using hinv

/-- Under `IsNontrivialTransport C x y` and $a > 0$, the suboptimality gap scales linearly:
$\Delta_C(a x, a y) = a \Delta_C(x, y)$. -/
theorem suboptimalityGap_smul {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) {a : ℝ} (ha : 0 < a)
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hxy : IsNontrivialTransport C x y) :
    suboptimalityGap C (a • x) (a • y) = a * suboptimalityGap C x y := by
  have hsdiff : transportVertices (a • x) (a • y) \ optimalVertices C (a • x) (a • y) =
      a • (transportVertices x y \ optimalVertices C x y) := by
    rw [transportVertices_smul ha, optimalVertices_smul C ha]
    ext Q
    constructor
    · rintro ⟨⟨V, hV, rfl⟩, hnot⟩
      exact ⟨V, ⟨hV, fun hopt ↦ hnot (Set.smul_mem_smul_set hopt)⟩, rfl⟩
    · rintro ⟨V, ⟨hV, hnot⟩, rfl⟩
      refine ⟨Set.smul_mem_smul_set hV, ?_⟩
      rintro ⟨W, hW, hEq⟩
      exact hnot ((smul_right_injective _ ha.ne' hEq) ▸ hW)
  have hsfin : (transportVertices x y \ optimalVertices C x y).Finite :=
    (finite_transportVertices x y).subset sdiff_subset
  obtain ⟨V₀, hV₀, heq, hall⟩ :=
    exists_mem_eq_sInf_of_finite hsfin (suboptimalVertices_nonempty hxy) (transportCost C)
  have hasInf : sInf (transportCost C '' (a • (transportVertices x y \ optimalVertices C x y))) =
      a * transportCost C V₀ := by
    refine le_antisymm ?_ ?_
    · rw [← transportCost_smul]
      exact csInf_le ((hsfin.map _).image (transportCost C)).bddBelow
        ⟨a • V₀, Set.smul_mem_smul_set hV₀, rfl⟩
    · refine le_csInf ⟨transportCost C (a • V₀), a • V₀, Set.smul_mem_smul_set hV₀, rfl⟩ ?_
      rintro _ ⟨_, ⟨V, hV, rfl⟩, rfl⟩
      rw [transportCost_smul]
      exact mul_le_mul_of_nonneg_left (hall V hV) ha.le
  obtain ⟨P₀, hP₀⟩ := hxy.transportPlans_nonempty
  have hne : (transportPlans x y).Nonempty := ⟨P₀, hP₀⟩
  have hane : (transportPlans (a • x) (a • y)).Nonempty := by
    rw [transportPlans_smul ha]
    exact ⟨a • P₀, Set.smul_mem_smul_set hP₀⟩
  rw [suboptimalityGap, hsdiff, hasInf, heq, sInf_transportVertices_eq_optimalValue C hane,
    optimalValue_smul C ha hne, ← mul_sub, suboptimalityGap,
    sInf_transportVertices_eq_optimalValue C hne]

end Papers.arxiv_2309_11666
