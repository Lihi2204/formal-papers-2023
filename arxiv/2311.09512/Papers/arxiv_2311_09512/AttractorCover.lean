module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Anghelina, Radu Miculescu, "Covers
   of fractal interpolation surfaces with finite families of octahedrons", arXiv:2311.09512v1,
   https://arxiv.org/abs/2311.09512. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Closed-Ball Covers of the Attractor of an Iterated Function System

This module formalizes Section 2 (*Preliminaries*) and Section 3 (*Covers with a finite family of
closed balls of the attractor of an IFS*) of Bogdan Anghelina and Radu Miculescu, *"Covers of
fractal interpolation surfaces with finite families of octahedrons"* (`arXiv:2311.09512v1`):

1. **Section 2 (Definition 2.1 & Proposition 2.1)**:
   - `Papers.arxiv_2311_09512.fractalOperator`: the fractal (Hutchinson) operator
     $F_{\mathcal{S}}(K) = \bigcup_{i \in I} f_i(K)$ on `TopologicalSpace.NonemptyCompacts X`.
   - `Papers.arxiv_2311_09512.contractingWith_fractalOperator`,
     `Papers.arxiv_2311_09512.existsUnique_fixedPoint_fractalOperator`, and
     `Papers.arxiv_2311_09512.tendsto_iterate_fractalOperator`: Proposition 2.1 establishing
     that $F_{\mathcal{S}}$ is a contraction with respect to the Hausdorff–Pompeiu metric whose
     unique fixed point $\mathcal{A}_{\mathcal{S}}$ is the limit of $F_{\mathcal{S}}^{[n]}(K)$ for
     every $K \in P_{cp}(X)$.
2. **Section 3 (Propositions 3.1 & 3.2, Claim, Theorem 3.1, and Remark 3.1)**:
   - `Papers.arxiv_2311_09512.maxFixedPointDist`, `Papers.arxiv_2311_09512.maxOther`, and
     `Papers.arxiv_2311_09512.IsRadiusSystemSolution`: the fixed-point diameter
     $M = \max_{i, j} d(\gamma_i, \gamma_j)$ and the radius system $\mathfrak{S}$,
     $\rho_i = c_i(M + \max_{j \ne i} \rho_j)$.
   - `Papers.arxiv_2311_09512.attractor_subset_iUnion_closedBall_of_solution`: Proposition 3.1
     proving $\mathcal{A}_{\mathcal{S}} \subseteq \bigcup_i B[\gamma_i, \rho_i]$ for every solution
     $\rho$ of $\mathfrak{S}$.
   - `Papers.arxiv_2311_09512.twoMaxRadius`,
     `Papers.arxiv_2311_09512.twoMaxRadius_second_le_first`,
     `Papers.arxiv_2311_09512.twoMaxRadius_le_second`,
     `Papers.arxiv_2311_09512.maxOther_twoMaxRadius_first`,
     `Papers.arxiv_2311_09512.maxOther_twoMaxRadius_of_ne`, and
     `Papers.arxiv_2311_09512.isRadiusSystemSolution_twoMaxRadius`: the two-maximum radius
     formula, the ordering Claim $\rho_{i'} \ge \rho_{i''} \ge \rho_i$, equations (1)–(2), and
     Proposition 3.2.
   - `Papers.arxiv_2311_09512.twoMaxBallCover` and
     `Papers.arxiv_2311_09512.attractor_subset_twoMaxBallCover`: Theorem 3.1.
   - `Papers.arxiv_2311_09512.iteratedBranch`, `Papers.arxiv_2311_09512.iteratedContraction`,
     `Papers.arxiv_2311_09512.attractor_iteratedBranch_eq`,
     `Papers.arxiv_2311_09512.dist_iteratedBranch_le`,
     `Papers.arxiv_2311_09512.iteratedContraction_le_pow`,
     `Papers.arxiv_2311_09512.tendsto_pow_max_contraction`, and
     `Papers.arxiv_2311_09512.twoMaxRadius_iteratedBranch_le`: Remark 3.1.
-/

public section

namespace Papers.arxiv_2311_09512

open Set Filter Metric TopologicalSpace Dynamics
open scoped NNReal Topology BigOperators

/-! ## Section 2: Preliminaries (Definition 2.1 and Proposition 2.1) -/

section Preliminaries

variable {ι X : Type*} [MetricSpace X] [Finite ι] [Nonempty ι]

/-- **Definition 2.1**: The fractal operator (Hutchinson operator)
$F_{\mathcal{S}} : P_{cp}(X) \to P_{cp}(X)$ associated with an iterated function system
$\mathcal{S} = ((X, d), (f_i)_{i \in I})$, defined by
$F_{\mathcal{S}}(K) = \bigcup_{i \in I} f_i(K)$ for every nonempty compact set
$K \in P_{cp}(X)$. -/
@[expose]
def fractalOperator (f : ι → X → X) (hf : ∀ i : ι, Continuous (f i))
    (K : NonemptyCompacts X) : NonemptyCompacts X :=
  hutchinsonOp f hf K

/-- Definitional unfolding of `fractalOperator`. -/
lemma fractalOperator_def (f : ι → X → X) (hf : ∀ i : ι, Continuous (f i))
    (K : NonemptyCompacts X) :
    fractalOperator f hf K = hutchinsonOp f hf K := by
  rfl

/-- Coercion of `fractalOperator f hf K` to `Set X` equals $\bigcup_{i \in I} f_i(K)$. -/
@[simp]
lemma coe_fractalOperator (f : ι → X → X) (hf : ∀ i : ι, Continuous (f i))
    (K : NonemptyCompacts X) :
    (fractalOperator f hf K : Set X) = ⋃ i : ι, f i '' (K : Set X) := by
  rfl

/-- Membership characterization for `fractalOperator`. -/
@[simp]
lemma mem_fractalOperator_iff (f : ι → X → X) (hf : ∀ i : ι, Continuous (f i))
    (K : NonemptyCompacts X) {x : X} :
    x ∈ fractalOperator f hf K ↔ ∃ i : ι, ∃ y ∈ K, f i y = x :=
  mem_hutchinsonOp f hf K

/-- **Proposition 2.1 (`\label{2:picard}`, contraction part)**: If $\mathcal{S} = ((X, d), (f_i))$
is an iterated function system of contractions with uniform contraction factor $r < 1$, then the
fractal operator $F_{\mathcal{S}}$ is a contraction with factor $r$ with respect to the
Hausdorff–Pompeiu metric on $P_{cp}(X)$. -/
theorem contractingWith_fractalOperator {r : ℝ≥0} {f : ι → X → X}
    (hr : IsHyperbolicIFSWith r f) :
    ContractingWith r (fractalOperator f hr.continuous) :=
  contractingWith_hutchinsonOp hr

/-- **Proposition 2.1 (`\label{2:picard}`, existence and uniqueness of the attractor)**: On a
nonempty complete metric space $X$, the fractal operator $F_{\mathcal{S}}$ of a hyperbolic iterated
function system has a unique fixed point $\mathcal{A}_{\mathcal{S}} \in P_{cp}(X)$. -/
theorem existsUnique_fixedPoint_fractalOperator [CompleteSpace X] [Nonempty X]
    {f : ι → X → X} (hf : IsHyperbolicIFS f) :
    ∃! A : NonemptyCompacts X, fractalOperator f hf.continuous A = A :=
  existsUnique_fixedPoint_hutchinsonOp hf

/-- For any hyperbolic IFS, there exists $r \in [0, 1)$ such that $F_{\mathcal{S}}$ is an
$r$-contraction with respect to the Hausdorff–Pompeiu metric (Proposition 2.1).
-/
theorem exists_contractingWith_fractalOperator {f : ι → X → X} (hf : IsHyperbolicIFS f) :
    ∃ r : ℝ≥0, ContractingWith r (fractalOperator f hf.continuous) := by
  obtain ⟨r, hr⟩ := hf
  exact ⟨r, contractingWith_fractalOperator hr⟩

/-- The attractor `hf.attractor` is a fixed point of `fractalOperator f hf.continuous`
(Proposition 2.1). -/
@[simp]
theorem fractalOperator_attractor [CompleteSpace X] [Nonempty X]
    {f : ι → X → X} (hf : IsHyperbolicIFS f) :
    fractalOperator f hf.continuous hf.attractor = hf.attractor := by
  ext x
  simp only [coe_fractalOperator]
  rw [iUnion_image_attractor hf]

/-- **Proposition 2.1 (`\label{2:picard}`, convergence of iterates)**: On a nonempty complete
metric space $X$, for every nonempty compact set $K \in P_{cp}(X)$, the $n$-fold iterates
$F_{\mathcal{S}}^{[n]}(K)$ converge in the Hausdorff–Pompeiu metric to the attractor
$\mathcal{A}_{\mathcal{S}} = \text{hf.attractor}$ as $n \to \infty$. -/
theorem tendsto_iterate_fractalOperator [CompleteSpace X] [Nonempty X]
    {f : ι → X → X} (hf : IsHyperbolicIFS f) (K : NonemptyCompacts X) :
    Tendsto (fun n ↦ (fractalOperator f hf.continuous)^[n] K) atTop (𝓝 hf.attractor) :=
  tendsto_iterate_hutchinsonOp hf K

end Preliminaries

/-! ## Section 3: Covers with a Finite Family of Closed Balls of the Attractor of an IFS -/

section AttractorBallCovers

variable {ι X : Type*}

/-- Fixed-point diameter $M := \max_{i, j \in \iota} d(\gamma_i, \gamma_j)$ of the branch fixed
points $\gamma : \iota \to X$ (Section 3, line 138). -/
noncomputable def maxFixedPointDist [MetricSpace X] [Finite ι] [Nontrivial ι] (γ : ι → X) : ℝ :=
  let _ : Fintype ι := Fintype.ofFinite ι
  Finset.univ.sup' Finset.univ_nonempty fun p : ι × ι ↦ dist (γ p.1) (γ p.2)

/-- Every pairwise distance $d(\gamma_i, \gamma_j)$ is bounded above by `maxFixedPointDist γ`. -/
lemma dist_le_maxFixedPointDist [MetricSpace X] [Finite ι] [Nontrivial ι] (γ : ι → X) (i j : ι) :
    dist (γ i) (γ j) ≤ maxFixedPointDist γ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  change dist (γ i) (γ j) ≤
    Finset.univ.sup' Finset.univ_nonempty fun p : ι × ι ↦ dist (γ p.1) (γ p.2)
  exact Finset.le_sup' (fun p : ι × ι ↦ dist (γ p.1) (γ p.2)) (Finset.mem_univ (i, j))

/-- Nonnegativity of `maxFixedPointDist γ`. -/
lemma maxFixedPointDist_nonneg [MetricSpace X] [Finite ι] [Nontrivial ι] (γ : ι → X) :
    0 ≤ maxFixedPointDist γ := by
  obtain ⟨i, _⟩ := ‹Nontrivial ι›
  exact dist_nonneg.trans (dist_le_maxFixedPointDist γ i i)

/-- Upper bound characterization for `maxFixedPointDist γ`. -/
@[simp]
lemma maxFixedPointDist_le_iff [MetricSpace X] [Finite ι] [Nontrivial ι] {γ : ι → X} {b : ℝ} :
    maxFixedPointDist γ ≤ b ↔ ∀ i j : ι, dist (γ i) (γ j) ≤ b := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  change (Finset.univ.sup' Finset.univ_nonempty fun p : ι × ι ↦ dist (γ p.1) (γ p.2)) ≤ b ↔ _
  rw [Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_const, Prod.forall]

/-- The maximum $\max_{j \in \iota \setminus \{i\}} \rho_j$ over all indices $j \ne i$
(Section 3, line 139). -/
noncomputable def maxOther [Finite ι] [Nontrivial ι] (ρ : ι → ℝ) (i : ι) : ℝ :=
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  have hne : (Finset.univ.erase i).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
  (Finset.univ.erase i).sup' hne ρ

/-- If $j \ne i$, then $\rho_j \le \max_{k \ne i} \rho_k$. -/
lemma le_maxOther_of_ne [Finite ι] [Nontrivial ι] (ρ : ι → ℝ) {i j : ι} (hij : j ≠ i) :
    ρ j ≤ maxOther ρ i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  dsimp [maxOther]
  exact Finset.le_sup' ρ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)

/-- Upper bound characterization for `maxOther ρ i`. -/
@[simp]
lemma maxOther_le_iff [Finite ι] [Nontrivial ι] {ρ : ι → ℝ} {i : ι} {b : ℝ} :
    maxOther ρ i ≤ b ↔ ∀ j : ι, j ≠ i → ρ j ≤ b := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  dsimp [maxOther]
  rw [Finset.sup'_le_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- The system $\mathfrak{S}$ of $n$ equations in unknowns $\rho_i$ ($i \in \iota$):
$\rho_i = c_i \bigl(M + \max_{j \in \iota \setminus \{i\}} \rho_j\bigr)$
(Section 3, line 139). -/
def IsRadiusSystemSolution [Finite ι] [Nontrivial ι] (c : ι → ℝ) (M : ℝ) (ρ : ι → ℝ) : Prop :=
  ∀ i : ι, ρ i = c i * (M + maxOther ρ i)

/-- Definitional unfolding of `IsRadiusSystemSolution`. -/
lemma isRadiusSystemSolution_def [Finite ι] [Nontrivial ι] (c : ι → ℝ) (M : ℝ) (ρ : ι → ℝ) :
    IsRadiusSystemSolution c M ρ = ∀ i : ι, ρ i = c i * (M + maxOther ρ i) := by
  rfl

/-- Simp characterization of `IsRadiusSystemSolution`. -/
@[simp]
lemma isRadiusSystemSolution_iff [Finite ι] [Nontrivial ι] {c : ι → ℝ} {M : ℝ} {ρ : ι → ℝ} :
    IsRadiusSystemSolution c M ρ ↔ ∀ i : ι, ρ i = c i * (M + maxOther ρ i) :=
  Iff.rfl

/-- Every real solution $\rho$ of the system $\mathfrak{S}$ with $c_i \in [0, 1)$ and $M \ge 0$
has nonnegative components $\rho_i \ge 0$. -/
lemma IsRadiusSystemSolution.nonneg [Finite ι] [Nontrivial ι] {c : ι → ℝ} {M : ℝ} {ρ : ι → ℝ}
    (hsol : IsRadiusSystemSolution c M ρ) (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    (hM : 0 ≤ M) (i : ι) : 0 ≤ ρ i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ ρ Finset.univ_nonempty
  have hi₀_nonneg : 0 ≤ ρ i₀ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj⟩ := exists_ne i₀
    have hmin_j : ρ i₀ ≤ ρ j := hi₀ j (Finset.mem_univ j)
    have hmax : ρ i₀ ≤ maxOther ρ i₀ := hmin_j.trans (le_maxOther_of_ne ρ hj)
    have hsum : ρ i₀ ≤ M + maxOther ρ i₀ := by linarith
    have heq := hsol i₀
    by_cases hpos : 0 ≤ M + maxOther ρ i₀
    · have : 0 ≤ c i₀ * (M + maxOther ρ i₀) := mul_nonneg (hc₀ i₀) hpos
      linarith
    · push Not at hpos
      have : c i₀ * (M + maxOther ρ i₀) > 1 * (M + maxOther ρ i₀) :=
        mul_lt_mul_of_neg_right (hc₁ i₀) hpos
      linarith
  exact hi₀_nonneg.trans (hi₀ i (Finset.mem_univ i))

/-- Construct `IsHyperbolicIFS` on a finite nonempty index type from individual contraction factors
$c_i \in [0, 1)$ satisfying $d(f_i(x), f_i(y)) \le c_i\, d(x, y)$. -/
lemma isHyperbolicIFS_of_contractions [MetricSpace X] [Finite ι] [Nonempty ι]
    {f : ι → X → X} {c : ι → ℝ}
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    (hlip : ∀ i x y, dist (f i x) (f i y) ≤ c i * dist x y) :
    IsHyperbolicIFS f := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty c
  have hcmax₀ : 0 ≤ cmax := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hc₀ i).trans (Finset.le_sup' c (Finset.mem_univ i))
  have hcmax₁ : cmax < 1 := by
    rw [Finset.sup'_lt_iff]
    intro i _
    exact hc₁ i
  refine ⟨⟨cmax, hcmax₀⟩, ?_⟩
  refine isHyperbolicIFSWith_of_dist_le hcmax₀ hcmax₁ fun i x y ↦ ?_
  exact (hlip i x y).trans (mul_le_mul_of_nonneg_right (Finset.le_sup' c (Finset.mem_univ i))
    dist_nonneg)

/-- **Proposition 3.1**: For an iterated function system
$\mathcal{S} = ((X, d), (f_i)_{i \in \iota})$ of contractions on a nonempty complete metric space
$X$ with fixed points $\gamma_i$ and contraction constants $c_i \in [0, 1)$, we have
$\mathcal{A}_{\mathcal{S}} \subseteq \bigcup_{i \in \iota} B[\gamma_i, \rho_i]$ for every solution
$\rho$ of the system $\mathfrak{S}$. -/
theorem attractor_subset_iUnion_closedBall_of_solution
    [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nontrivial ι]
    {f : ι → X → X} (hf : IsHyperbolicIFS f) {γ : ι → X} (hfix : ∀ i, f i (γ i) = γ i)
    {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    (hlip : ∀ i x y, dist (f i x) (f i y) ≤ c i * dist x y)
    {ρ : ι → ℝ} (hsol : IsRadiusSystemSolution c (maxFixedPointDist γ) ρ) :
    (hf.attractor : Set X) ⊆ ⋃ i : ι, closedBall (γ i) (ρ i) := by
  have hρ_nonneg : ∀ i, 0 ≤ ρ i :=
    hsol.nonneg hc₀ hc₁ (maxFixedPointDist_nonneg γ)
  have hclosed : IsClosed (⋃ i : ι, closedBall (γ i) (ρ i)) :=
    isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall
  have hne : (⋃ i : ι, closedBall (γ i) (ρ i)).Nonempty := by
    obtain ⟨i₀, _⟩ := ‹Nontrivial ι›
    exact ⟨γ i₀, subset_iUnion (fun i ↦ closedBall (γ i) (ρ i)) i₀
      (mem_closedBall_self (hρ_nonneg i₀))⟩
  refine attractor_subset_of_mapsTo hf hclosed hne fun i x hx ↦ ?_
  simp only [mem_iUnion, mem_closedBall] at hx ⊢
  obtain ⟨j, hxj⟩ := hx
  refine ⟨i, ?_⟩
  by_cases hij : j = i
  · subst hij
    calc dist (f j x) (γ j)
        = dist (f j x) (f j (γ j)) := by rw [hfix j]
      _ ≤ c j * dist x (γ j) := hlip j x (γ j)
      _ ≤ 1 * ρ j := mul_le_mul (hc₁ j).le hxj dist_nonneg zero_le_one
      _ = ρ j := one_mul _
  · calc dist (f i x) (γ i)
        = dist (f i x) (f i (γ i)) := by rw [hfix i]
      _ ≤ c i * dist x (γ i) := hlip i x (γ i)
      _ ≤ c i * (dist (γ i) (γ j) + dist x (γ j)) := by
          refine mul_le_mul_of_nonneg_left ?_ (hc₀ i)
          rw [dist_comm (γ i) (γ j), add_comm]
          exact dist_triangle x (γ j) (γ i)
      _ ≤ c i * (maxFixedPointDist γ + maxOther ρ i) := by
          refine mul_le_mul_of_nonneg_left ?_ (hc₀ i)
          exact add_le_add (dist_le_maxFixedPointDist γ i j)
            (hxj.trans (le_maxOther_of_ne ρ hij))
      _ = ρ i := (hsol i).symm

/-- Existence of a maximizing index $i' \in \iota$ and a second-maximizing index
$i'' \in \iota \setminus \{i'\}$ for any family $c : \iota \to \mathbb{R}$ on a nontrivial finite
index type (Section 3, lines 136–137). -/
lemma exists_two_max_indices [Finite ι] [Nontrivial ι] (c : ι → ℝ) :
    ∃ i' i'' : ι, i'' ≠ i' ∧ (∀ i : ι, c i ≤ c i') ∧ (∀ i : ι, i ≠ i' → c i ≤ c i'') := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i', _, hi'⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  have hne : (Finset.univ.erase i').Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i'
    exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
  obtain ⟨i'', hi''_mem, hi''⟩ := Finset.exists_max_image (Finset.univ.erase i') c hne
  rw [Finset.mem_erase] at hi''_mem
  refine ⟨i', i'', hi''_mem.1, fun i ↦ hi' i (Finset.mem_univ i), fun i hi ↦ ?_⟩
  exact hi'' i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

/-- Explicit two-maximum radius formula of Proposition 3.2 (Section 3, lines 149–151):
$$\rho_{i'} = M c_{i'} \frac{1 + c_{i''}}{1 - c_{i'} c_{i''}}, \qquad
  \rho_i = M c_i \frac{1 + c_{i'}}{1 - c_{i'} c_{i''}} \quad (i \ne i').$$ -/
noncomputable def twoMaxRadius (c : ι → ℝ) (M : ℝ) (i' i'' : ι) (i : ι) : ℝ :=
  @ite ℝ (i = i') (Classical.propDecidable (i = i'))
    (M * c i' * (1 + c i'') / (1 - c i' * c i''))
    (M * c i * (1 + c i') / (1 - c i' * c i''))

/-- Definitional unfolding of `twoMaxRadius`. -/
lemma twoMaxRadius_def [DecidableEq ι] (c : ι → ℝ) (M : ℝ) (i' i'' : ι) (i : ι) :
    twoMaxRadius c M i' i'' i =
      if i = i' then
        M * c i' * (1 + c i'') / (1 - c i' * c i'')
      else
        M * c i * (1 + c i') / (1 - c i' * c i'') := by
  dsimp [twoMaxRadius]
  split_ifs <;> rfl

/-- Evaluation of `twoMaxRadius` at the maximizing index $i'$. -/
@[simp]
lemma twoMaxRadius_first (c : ι → ℝ) (M : ℝ) (i' i'' : ι) :
    twoMaxRadius c M i' i'' i' = M * c i' * (1 + c i'') / (1 - c i' * c i'') := by
  simp [twoMaxRadius]

/-- Evaluation of `twoMaxRadius` at any index $i \ne i'$. -/
@[simp]
lemma twoMaxRadius_of_ne (c : ι → ℝ) (M : ℝ) {i' i'' i : ι} (hi : i ≠ i') :
    twoMaxRadius c M i' i'' i = M * c i * (1 + c i') / (1 - c i' * c i'') := by
  simp [twoMaxRadius, hi]

private lemma one_sub_mul_pos_of_lt_one {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hb₀ : 0 ≤ b) (hb₁ : b < 1) : 0 < 1 - a * b := by
  have : a * b < 1 * 1 := mul_lt_mul'' ha₁ hb₁ ha₀ hb₀
  linarith

/-- Nonnegativity of `twoMaxRadius` when $M \ge 0$ and $c_i \in [0, 1)$. -/
lemma twoMaxRadius_nonneg {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    {M : ℝ} (hM : 0 ≤ M) (i' i'' i : ι) :
    0 ≤ twoMaxRadius c M i' i'' i := by
  have hden : 0 < 1 - c i' * c i'' :=
    one_sub_mul_pos_of_lt_one (hc₀ i') (hc₁ i') (hc₀ i'') (hc₁ i'')
  dsimp [twoMaxRadius]
  split_ifs
  · exact div_nonneg (mul_nonneg (mul_nonneg hM (hc₀ i')) (by linarith [hc₀ i''])) hden.le
  · exact div_nonneg (mul_nonneg (mul_nonneg hM (hc₀ i)) (by linarith [hc₀ i'])) hden.le

/-- **Section 3 Claim (part 1, lines 158–165)**: $\rho_{i''} \le \rho_{i'}$ when $M \ge 0$,
$c_i \in [0, 1)$, $i'' \ne i'$, and $c_{i''} \le c_{i'}$. -/
theorem twoMaxRadius_second_le_first {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    {M : ℝ} (hM : 0 ≤ M) {i' i'' : ι} (hne : i'' ≠ i') (hle : c i'' ≤ c i') :
    twoMaxRadius c M i' i'' i'' ≤ twoMaxRadius c M i' i'' i' := by
  have hden : 0 < 1 - c i' * c i'' :=
    one_sub_mul_pos_of_lt_one (hc₀ i') (hc₁ i') (hc₀ i'') (hc₁ i'')
  rw [twoMaxRadius_of_ne c M hne, twoMaxRadius_first]
  refine div_le_div_of_nonneg_right ?_ hden.le
  have h1 : c i'' * (1 + c i') ≤ c i' * (1 + c i'') := by linarith
  calc M * c i'' * (1 + c i')
      = M * (c i'' * (1 + c i')) := by ring
    _ ≤ M * (c i' * (1 + c i'')) := mul_le_mul_of_nonneg_left h1 hM
    _ = M * c i' * (1 + c i'') := by ring

/-- **Section 3 Claim (part 2, lines 158 & 167–170)**: $\rho_i \le \rho_{i''}$ for all
$i \in \iota \setminus \{i'\}$ when $M \ge 0$, $c_i \in [0, 1)$, $i'' \ne i'$, and
$c_i \le c_{i''}$. -/
theorem twoMaxRadius_le_second {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    {M : ℝ} (hM : 0 ≤ M) {i' i'' : ι} (hne : i'' ≠ i')
    (hi'' : ∀ i : ι, i ≠ i' → c i ≤ c i'') {i : ι} (hi : i ≠ i') :
    twoMaxRadius c M i' i'' i ≤ twoMaxRadius c M i' i'' i'' := by
  have hden : 0 < 1 - c i' * c i'' :=
    one_sub_mul_pos_of_lt_one (hc₀ i') (hc₁ i') (hc₀ i'') (hc₁ i'')
  rw [twoMaxRadius_of_ne c M hi, twoMaxRadius_of_ne c M hne]
  refine div_le_div_of_nonneg_right ?_ hden.le
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hi'' i hi) hM) ?_
  linarith [hc₀ i']

/-- **Section 3 Claim (combined inequality chain, line 158)**:
$\rho_{i'} \ge \rho_{i''} \ge \rho_i$ for all $i \in \iota \setminus \{i'\}$. -/
theorem claim_twoMaxRadius_chain {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    {M : ℝ} (hM : 0 ≤ M) {i' i'' : ι} (hne : i'' ≠ i') (hi' : ∀ i : ι, c i ≤ c i')
    (hi'' : ∀ i : ι, i ≠ i' → c i ≤ c i'') {i : ι} (hi : i ≠ i') :
    twoMaxRadius c M i' i'' i ≤ twoMaxRadius c M i' i'' i'' ∧
      twoMaxRadius c M i' i'' i'' ≤ twoMaxRadius c M i' i'' i' :=
  ⟨twoMaxRadius_le_second hc₀ hc₁ hM hne hi'' hi,
    twoMaxRadius_second_le_first hc₀ hc₁ hM hne (hi' i'')⟩

/-- **Equation (1) in the proof of Proposition 3.2 (line 174)**:
$\max_{j \in \iota \setminus \{i'\}} \rho_j = \rho_{i''}$. -/
theorem maxOther_twoMaxRadius_first [Finite ι] [Nontrivial ι]
    {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    {M : ℝ} (hM : 0 ≤ M) {i' i'' : ι} (hne : i'' ≠ i')
    (hi'' : ∀ i : ι, i ≠ i' → c i ≤ c i'') :
    maxOther (twoMaxRadius c M i' i'') i' = twoMaxRadius c M i' i'' i'' := by
  refine le_antisymm ?_ (le_maxOther_of_ne _ hne)
  rw [maxOther_le_iff]
  intro j hj
  exact twoMaxRadius_le_second hc₀ hc₁ hM hne hi'' hj

/-- **Equation (2) in the proof of Proposition 3.2 (line 176)**:
$\max_{j \in \iota \setminus \{i\}} \rho_j = \rho_{i'}$ for all $i \in \iota \setminus \{i'\}$. -/
theorem maxOther_twoMaxRadius_of_ne [Finite ι] [Nontrivial ι]
    {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    {M : ℝ} (hM : 0 ≤ M) {i' i'' : ι} (hne : i'' ≠ i') (hi' : ∀ i : ι, c i ≤ c i')
    (hi'' : ∀ i : ι, i ≠ i' → c i ≤ c i'') {i : ι} (hi : i ≠ i') :
    maxOther (twoMaxRadius c M i' i'') i = twoMaxRadius c M i' i'' i' := by
  refine le_antisymm ?_ (le_maxOther_of_ne _ hi.symm)
  rw [maxOther_le_iff]
  intro j _
  by_cases hj : j = i'
  · subst hj; exact le_rfl
  · exact (twoMaxRadius_le_second hc₀ hc₁ hM hne hi'' hj).trans
      (twoMaxRadius_second_le_first hc₀ hc₁ hM hne (hi' i''))

/-- **Proposition 3.2 (`\label{prop2}`, lines 147–153)**: The radii
$\rho_{i'} = M c_{i'} \frac{1 + c_{i''}}{1 - c_{i'} c_{i''}}$ and
$\rho_i = M c_i \frac{1 + c_{i'}}{1 - c_{i'} c_{i''}}$ ($i \in \iota \setminus \{i'\}$)
form a solution of the system $\mathfrak{S}$. -/
theorem isRadiusSystemSolution_twoMaxRadius [Finite ι] [Nontrivial ι]
    {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i)
    (hc₁ : ∀ i, c i < 1) {M : ℝ} (hM : 0 ≤ M) {i' i'' : ι} (hne : i'' ≠ i')
    (hi' : ∀ i : ι, c i ≤ c i') (hi'' : ∀ i : ι, i ≠ i' → c i ≤ c i'') :
    IsRadiusSystemSolution c M (twoMaxRadius c M i' i'') := by
  have hden : 0 < 1 - c i' * c i'' :=
    one_sub_mul_pos_of_lt_one (hc₀ i') (hc₁ i') (hc₀ i'') (hc₁ i'')
  intro i
  by_cases hi : i = i'
  · subst hi
    rw [maxOther_twoMaxRadius_first hc₀ hc₁ hM hne hi'', twoMaxRadius_first,
      twoMaxRadius_of_ne c M hne]
    rw [add_div' _ _ _ hden.ne']
    ring_nf
  · rw [maxOther_twoMaxRadius_of_ne hc₀ hc₁ hM hne hi' hi'' hi,
      twoMaxRadius_of_ne c M hi, twoMaxRadius_first]
    rw [add_div' _ _ _ hden.ne']
    ring_nf

/-- The closed-ball cover of Theorem 3.1 (lines 190–192):
$$\left(\bigcup_{i \in \iota \setminus \{i'\}}
  B\left[\gamma_i, M c_i \frac{1 + c_{i'}}{1 - c_{i'} c_{i''}}\right]\right) \cup
  B\left[\gamma_{i'}, M c_{i'} \frac{1 + c_{i''}}{1 - c_{i'} c_{i''}}\right].$$ -/
noncomputable def twoMaxBallCover [MetricSpace X] [Finite ι] [Nontrivial ι]
    (γ : ι → X) (c : ι → ℝ) (i' i'' : ι) : Set X :=
  (⋃ (i : ι) (_ : i ≠ i'),
    closedBall (γ i)
      (maxFixedPointDist γ * c i * (1 + c i') / (1 - c i' * c i''))) ∪
    closedBall (γ i')
      (maxFixedPointDist γ * c i' * (1 + c i'') / (1 - c i' * c i''))

/-- Definitional unfolding of `twoMaxBallCover`. -/
lemma twoMaxBallCover_def [MetricSpace X] [Finite ι] [Nontrivial ι]
    (γ : ι → X) (c : ι → ℝ) (i' i'' : ι) :
    twoMaxBallCover γ c i' i'' =
      (⋃ (i : ι) (_ : i ≠ i'),
        closedBall (γ i)
          (maxFixedPointDist γ * c i * (1 + c i') / (1 - c i' * c i''))) ∪
        closedBall (γ i')
          (maxFixedPointDist γ * c i' * (1 + c i'') / (1 - c i' * c i'')) := by
  rfl

/-- `twoMaxBallCover γ c i' i''` coincides with the full union
$\bigcup_{i \in \iota} B[\gamma_i, \rho_i]$ where $\rho$ is `twoMaxRadius`. -/
theorem twoMaxBallCover_eq_iUnion_twoMaxRadius [MetricSpace X] [Finite ι] [Nontrivial ι]
    (γ : ι → X) (c : ι → ℝ) (i' i'' : ι) :
    twoMaxBallCover γ c i' i'' =
      ⋃ i : ι, closedBall (γ i) (twoMaxRadius c (maxFixedPointDist γ) i' i'' i) := by
  ext x
  simp only [twoMaxBallCover_def, mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro (⟨i, hi, hx⟩ | hx)
    · refine ⟨i, ?_⟩
      simpa [twoMaxRadius_of_ne c (maxFixedPointDist γ) hi] using hx
    · refine ⟨i', ?_⟩
      simpa [twoMaxRadius_first] using hx
  · rintro ⟨i, hx⟩
    by_cases hi : i = i'
    · subst hi
      right
      simpa [twoMaxRadius_first] using hx
    · left
      refine ⟨i, hi, ?_⟩
      simpa [twoMaxRadius_of_ne c (maxFixedPointDist γ) hi] using hx

/-- **Theorem 3.1 (lines 189–192)**: Combining Propositions 3.1 and 3.2, the attractor
$\mathcal{A}_{\mathcal{S}}$ of the iterated function system $\mathcal{S}$ is contained in
$$\left(\bigcup_{i \in \iota \setminus \{i'\}}
  B\left[\gamma_i, M c_i \frac{1 + c_{i'}}{1 - c_{i'} c_{i''}}\right]\right) \cup
  B\left[\gamma_{i'}, M c_{i'} \frac{1 + c_{i''}}{1 - c_{i'} c_{i''}}\right].$$ -/
theorem attractor_subset_twoMaxBallCover
    [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nontrivial ι]
    {f : ι → X → X} (hf : IsHyperbolicIFS f) {γ : ι → X} (hfix : ∀ i, f i (γ i) = γ i)
    {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    (hlip : ∀ i x y, dist (f i x) (f i y) ≤ c i * dist x y)
    {i' i'' : ι} (hne : i'' ≠ i') (hi' : ∀ i : ι, c i ≤ c i')
    (hi'' : ∀ i : ι, i ≠ i' → c i ≤ c i'') :
    (hf.attractor : Set X) ⊆ twoMaxBallCover γ c i' i'' := by
  rw [twoMaxBallCover_eq_iUnion_twoMaxRadius]
  exact attractor_subset_iUnion_closedBall_of_solution hf hfix hc₀ hc₁ hlip
    (isRadiusSystemSolution_twoMaxRadius hc₀ hc₁ (maxFixedPointDist_nonneg γ) hne hi' hi'')

end AttractorBallCovers

/-! ## Remark 3.1: Iterated Systems $\mathcal{S}_p$ and Arbitrarily Small Radii -/

section IteratedSystemRemark

variable {ι X : Type*}

/-- For $p \in \mathbb{N}$ and a word $\omega = (i_1, \dots, i_p) : \mathrm{Fin}\,p \to \iota$,
`iteratedBranch f ω` is the $p$-fold composition $f_{\omega(0)} \circ \dots \circ f_{\omega(p-1)}$
occurring in the iterated function system $\mathcal{S}_p$ of Remark 3.1 (line 195). -/
@[expose]
def iteratedBranch (f : ι → X → X) : ∀ {p : ℕ}, (Fin p → ι) → X → X
  | 0, _, x => x
  | _ + 1, ω, x => f (ω 0) (iteratedBranch f (fun k ↦ ω k.succ) x)

/-- Base case $p = 0$ of `iteratedBranch`. -/
@[simp]
lemma iteratedBranch_zero (f : ι → X → X) (ω : Fin 0 → ι) (x : X) :
    iteratedBranch f ω x = x := by
  rfl

/-- Inductive step $p + 1$ of `iteratedBranch`. -/
@[simp]
lemma iteratedBranch_succ {p : ℕ} (f : ι → X → X) (ω : Fin (p + 1) → ι) (x : X) :
    iteratedBranch f ω x = f (ω 0) (iteratedBranch f (fun k ↦ ω k.succ) x) := by
  rfl

/-- Product contraction constant $c_{i_1} \cdots c_{i_p}$ for a word
$\omega : \mathrm{Fin}\,p \to \iota$ in $\mathcal{S}_p$ (Remark 3.1, line 200). -/
@[expose]
def iteratedContraction (c : ι → ℝ) {p : ℕ} (ω : Fin p → ι) : ℝ :=
  ∏ k : Fin p, c (ω k)

/-- Definitional unfolding of `iteratedContraction`. -/
lemma iteratedContraction_def (c : ι → ℝ) {p : ℕ} (ω : Fin p → ι) :
    iteratedContraction c ω = ∏ k : Fin p, c (ω k) := by
  rfl

/-- Base case $p = 0$ of `iteratedContraction`. -/
@[simp]
lemma iteratedContraction_zero (c : ι → ℝ) (ω : Fin 0 → ι) :
    iteratedContraction c ω = 1 := by
  simp [iteratedContraction_def]

/-- Inductive step $p + 1$ of `iteratedContraction`. -/
lemma iteratedContraction_succ {p : ℕ} (c : ι → ℝ) (ω : Fin (p + 1) → ι) :
    iteratedContraction c ω = c (ω 0) * iteratedContraction c (fun k ↦ ω k.succ) := by
  simp [iteratedContraction_def, Fin.prod_univ_succ]

/-- Nonnegativity of `iteratedContraction c ω` when $c_i \ge 0$. -/
lemma iteratedContraction_nonneg {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) {p : ℕ} (ω : Fin p → ι) :
    0 ≤ iteratedContraction c ω :=
  Finset.prod_nonneg fun k _ ↦ hc₀ (ω k)

/-- **Remark 3.1 ($\beta$, lines 200–201)**:
$d((f_{i_1} \circ \dots \circ f_{i_p})(x), (f_{i_1} \circ \dots \circ f_{i_p})(y)) \le
c_{i_1} \cdots c_{i_p}\, d(x, y)$ for all $x, y \in X$ and words
$\omega : \mathrm{Fin}\,p \to \iota$. -/
theorem dist_iteratedBranch_le [MetricSpace X] {f : ι → X → X} {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i)
    (hlip : ∀ i x y, dist (f i x) (f i y) ≤ c i * dist x y) :
    ∀ {p : ℕ} (ω : Fin p → ι) (x y : X),
      dist (iteratedBranch f ω x) (iteratedBranch f ω y) ≤
        iteratedContraction c ω * dist x y
  | 0, ω, x, y => by simp
  | p + 1, ω, x, y => by
    rw [iteratedBranch_succ, iteratedBranch_succ, iteratedContraction_succ, mul_assoc]
    calc dist (f (ω 0) (iteratedBranch f (fun k ↦ ω k.succ) x))
          (f (ω 0) (iteratedBranch f (fun k ↦ ω k.succ) y))
        ≤ c (ω 0) * dist (iteratedBranch f (fun k ↦ ω k.succ) x)
            (iteratedBranch f (fun k ↦ ω k.succ) y) := hlip (ω 0) _ _
      _ ≤ c (ω 0) * (iteratedContraction c (fun k ↦ ω k.succ) * dist x y) :=
          mul_le_mul_of_nonneg_left (dist_iteratedBranch_le hc₀ hlip (fun k ↦ ω k.succ) x y)
            (hc₀ (ω 0))

/-- **Remark 3.1 (line 204)**: $c_{i_1} \cdots c_{i_p} \le c_{i'}^p$ whenever
$0 \le c_i \le c_{i'}$. -/
theorem iteratedContraction_le_pow {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) {i' : ι}
    (hi' : ∀ i, c i ≤ c i') :
    ∀ {p : ℕ} (ω : Fin p → ι), iteratedContraction c ω ≤ (c i') ^ p
  | 0, _ => by simp
  | p + 1, ω => by
    rw [iteratedContraction_succ, pow_succ']
    exact mul_le_mul (hi' (ω 0)) (iteratedContraction_le_pow hc₀ hi' (fun k ↦ ω k.succ))
      (iteratedContraction_nonneg hc₀ _) ((hc₀ i').trans (hi' i'))

/-- For $p \ge 1$, every composed contraction factor satisfies $c_{i_1} \cdots c_{i_p} < 1$. -/
lemma iteratedContraction_lt_one {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    {i' : ι} (hi' : ∀ i, c i ≤ c i') {p : ℕ} (hp : 1 ≤ p) (ω : Fin p → ι) :
    iteratedContraction c ω < 1 :=
  (iteratedContraction_le_pow hc₀ hi' ω).trans_lt
    (pow_lt_one₀ (hc₀ i') (hc₁ i') (by omega))

/-- **Remark 3.1 (line 205)**: $\lim_{p \to \infty} c_{i'}^p = 0$ for $c_{i'} \in [0, 1)$. -/
theorem tendsto_pow_max_contraction {c : ι → ℝ} {i' : ι} (hc₀ : 0 ≤ c i') (hc₁ : c i' < 1) :
    Tendsto (fun p : ℕ ↦ (c i') ^ p) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁

/-- If every branch $f_i$ is $r$-Lipschitz, then for every $p \in \mathbb{N}$ and every word
$\omega : \mathrm{Fin}\,p \to \iota$, the composed branch `iteratedBranch f ω` is
$r^p$-Lipschitz. -/
theorem lipschitzWith_iteratedBranch [MetricSpace X] {r : ℝ≥0} {f : ι → X → X}
    (hr : ∀ i : ι, LipschitzWith r (f i)) :
    ∀ {p : ℕ} (ω : Fin p → ι), LipschitzWith (r ^ p) (iteratedBranch f ω)
  | 0, _ => fun x y ↦ by simp
  | p + 1, ω => by
    rw [pow_succ']
    intro x y
    rw [iteratedBranch_succ, iteratedBranch_succ]
    exact ((hr (ω 0)).comp (lipschitzWith_iteratedBranch hr (fun k : Fin p ↦ ω k.succ))) x y

/-- If $f : \iota \to X \to X$ is hyperbolic with factor $r < 1$, then for every $p \ge 1$, the
$p$-th iterated system $\mathcal{S}_p$ (`iteratedBranch f (p := p)`) is hyperbolic with factor
$r^p < 1$. -/
theorem isHyperbolicIFSWith_iteratedBranch [MetricSpace X] {r : ℝ≥0} {f : ι → X → X}
    (hr : IsHyperbolicIFSWith r f) {p : ℕ} (hp : 1 ≤ p) :
    IsHyperbolicIFSWith (r ^ p) (iteratedBranch f (p := p)) :=
  ⟨by exact_mod_cast pow_lt_one₀ r.coe_nonneg (by exact_mod_cast hr.lt_one) (by omega),
    lipschitzWith_iteratedBranch hr.lipschitzWith⟩

/-- If $f : \iota \to X \to X$ is a hyperbolic IFS, then for every $p \ge 1$, the $p$-th iterated
system $\mathcal{S}_p$ is a hyperbolic IFS. -/
theorem isHyperbolicIFS_iteratedBranch [MetricSpace X] {f : ι → X → X} (hf : IsHyperbolicIFS f)
    {p : ℕ} (hp : 1 ≤ p) :
    IsHyperbolicIFS (iteratedBranch f (p := p)) := by
  obtain ⟨r, hr⟩ := hf
  exact ⟨r ^ p, isHyperbolicIFSWith_iteratedBranch hr hp⟩

/-- For any set $A \subseteq X$ satisfying $\bigcup_{i \in \iota} f_i(A) = A$, the $p$-th iterated
branches satisfy $\bigcup_{\omega : \mathrm{Fin}\,p \to \iota} f_\omega(A) = A$ for all
$p \in \mathbb{N}$. -/
lemma iUnion_image_iteratedBranch_eq [Nonempty ι] {f : ι → X → X} {A : Set X}
    (hA : (⋃ i : ι, f i '' A) = A) :
    ∀ p : ℕ, (⋃ ω : Fin p → ι, iteratedBranch f ω '' A) = A
  | 0 => by
    ext x
    simp [iteratedBranch_zero]
  | p + 1 => by
    have ih := iUnion_image_iteratedBranch_eq hA p
    ext x
    simp only [mem_iUnion, mem_image, iteratedBranch_succ]
    constructor
    · rintro ⟨ω, y, hy, rfl⟩
      have hsub : iteratedBranch f (fun k ↦ ω k.succ) y ∈ A := by
        rw [← ih]
        exact mem_iUnion.mpr ⟨fun k ↦ ω k.succ, y, hy, rfl⟩
      rw [← hA]
      exact mem_iUnion.mpr ⟨ω 0, _, hsub, rfl⟩
    · intro hx
      rw [← hA] at hx
      rw [mem_iUnion] at hx
      obtain ⟨i₀, z, hz, rfl⟩ := hx
      rw [← ih] at hz
      rw [mem_iUnion] at hz
      obtain ⟨ω', y, hy, rfl⟩ := hz
      refine ⟨Fin.cons i₀ ω', y, hy, ?_⟩
      simp

/-- **Remark 3.1 ($\alpha$, line 199)**: $\mathcal{A}_{\mathcal{S}_p} = \mathcal{A}_{\mathcal{S}}$
for every $p \ge 1$. -/
theorem attractor_iteratedBranch_eq [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι]
    {f : ι → X → X} (hf : IsHyperbolicIFS f) {p : ℕ} (hp : 1 ≤ p) :
    (isHyperbolicIFS_iteratedBranch hf hp).attractor = hf.attractor := by
  symm
  exact eq_attractor_of_iUnion_image_eq (isHyperbolicIFS_iteratedBranch hf hp)
    (iUnion_image_iteratedBranch_eq (iUnion_image_attractor hf) p)

/-- Any fixed point $x = f_i(x)$ of a branch of a hyperbolic IFS lies in the attractor
$\mathcal{A}_{\mathcal{S}}$. -/
lemma fixedPoint_mem_attractor [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι]
    {f : ι → X → X} (hf : IsHyperbolicIFS f) {i : ι} {γ : X} (hfix : f i γ = γ) :
    γ ∈ (hf.attractor : Set X) := by
  obtain ⟨x₀, hx₀⟩ := NonemptyCompacts.nonempty hf.attractor
  have hiter : ∀ n : ℕ, (f i)^[n] x₀ ∈ (hf.attractor : Set X) := by
    intro n
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact image_attractor_subset hf i (mem_image_of_mem _ ih)
  have hclosed : IsClosed (hf.attractor : Set X) := hf.attractor.isCompact.isClosed
  obtain ⟨r, hr⟩ := hf
  have hc : ContractingWith r (f i) := hr.contractingWith i
  have hfp : hc.fixedPoint (f i) = γ := (hc.fixedPoint_unique hfix).symm
  have htend : Tendsto (fun n ↦ (f i)^[n] x₀) atTop (𝓝 γ) :=
    hfp ▸ hc.tendsto_iterate_fixedPoint x₀
  exact hclosed.mem_of_tendsto htend (Eventually.of_forall hiter)

/-- **Remark 3.1 (lines 204–206, arbitrarily small covering radii)**: If all branch fixed points
$\gamma^{(p)}_\omega$ of $\mathcal{S}_p$ lie in a bounded set $A$ (in particular
$A = \mathcal{A}_{\mathcal{S}}$), then every Theorem 3.1 ball radius for $\mathcal{S}_p$ is bounded
above by $\mathrm{diam}(A) \cdot c_{i'}^p \frac{1 + c_{i'}^p}{1 - c_{i'}^{2p}}$. -/
theorem twoMaxRadius_iteratedBranch_le [MetricSpace X] [Finite ι] [Nontrivial ι]
    {A : Set X} (hA_bdd : Bornology.IsBounded A)
    {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    {i' : ι} (hi' : ∀ i, c i ≤ c i') {p : ℕ} [NeZero p]
    {γp : (Fin p → ι) → X} (hγA : ∀ ω, γp ω ∈ A)
    {ω' ω'' : Fin p → ι} (ω : Fin p → ι) :
    twoMaxRadius (iteratedContraction c (p := p)) (maxFixedPointDist γp) ω' ω'' ω ≤
      diam A * (c i') ^ p * (1 + (c i') ^ p) / (1 - (c i') ^ p * (c i') ^ p) := by
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hM_le : maxFixedPointDist γp ≤ diam A := by
    classical
    let _ : Fintype (Fin p → ι) := Fintype.ofFinite (Fin p → ι)
    change (Finset.univ.sup' Finset.univ_nonempty fun q : (Fin p → ι) × (Fin p → ι) ↦
      dist (γp q.1) (γp q.2)) ≤ diam A
    rw [Finset.sup'_le_iff]
    rintro ⟨u, v⟩ _
    exact dist_le_diam_of_mem hA_bdd (hγA u) (hγA v)
  have hcp_le : ∀ u : Fin p → ι, iteratedContraction c u ≤ (c i') ^ p :=
    iteratedContraction_le_pow hc₀ hi'
  have hcp_nonneg : ∀ u : Fin p → ι, 0 ≤ iteratedContraction c u :=
    iteratedContraction_nonneg hc₀
  have hpow_nonneg : 0 ≤ (c i') ^ p := pow_nonneg (hc₀ i') p
  have hpow_lt : (c i') ^ p < 1 := pow_lt_one₀ (hc₀ i') (hc₁ i') (by omega)
  have hden_pow : 0 < 1 - (c i') ^ p * (c i') ^ p :=
    one_sub_mul_pos_of_lt_one hpow_nonneg hpow_lt hpow_nonneg hpow_lt
  have hden_le : 1 - (c i') ^ p * (c i') ^ p ≤
      1 - iteratedContraction c ω' * iteratedContraction c ω'' := by
    have : iteratedContraction c ω' * iteratedContraction c ω'' ≤ (c i') ^ p * (c i') ^ p :=
      mul_le_mul (hcp_le ω') (hcp_le ω'') (hcp_nonneg ω'') hpow_nonneg
    linarith
  dsimp [twoMaxRadius]
  split_ifs
  · have hnum : maxFixedPointDist γp * iteratedContraction c ω' * (1 + iteratedContraction c ω'') ≤
        diam A * (c i') ^ p * (1 + (c i') ^ p) := by
      refine mul_le_mul (mul_le_mul hM_le (hcp_le ω') (hcp_nonneg ω') diam_nonneg)
        (by linarith [hcp_le ω'']) (by linarith [hcp_nonneg ω''])
        (mul_nonneg diam_nonneg hpow_nonneg)
    exact (div_le_div_of_nonneg_right hnum (hden_pow.trans_le hden_le).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg diam_nonneg hpow_nonneg)
        (by linarith)) hden_pow hden_le)
  · have hnum : maxFixedPointDist γp * iteratedContraction c ω * (1 + iteratedContraction c ω') ≤
        diam A * (c i') ^ p * (1 + (c i') ^ p) := by
      refine mul_le_mul (mul_le_mul hM_le (hcp_le ω) (hcp_nonneg ω) diam_nonneg)
        (by linarith [hcp_le ω']) (by linarith [hcp_nonneg ω'])
        (mul_nonneg diam_nonneg hpow_nonneg)
    exact (div_le_div_of_nonneg_right hnum (hden_pow.trans_le hden_le).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg diam_nonneg hpow_nonneg)
        (by linarith)) hden_pow hden_le)

/-- The upper bound $\mathrm{diam}(A) \cdot c_{i'}^p \frac{1 + c_{i'}^p}{1 - c_{i'}^{2p}}$ on the
Theorem 3.1 covering radii for $\mathcal{S}_p$ converges to $0$ as $p \to \infty$ (Remark 3.1,
lines 205–206). -/
theorem tendsto_iteratedRadiusBound (D : ℝ) {c : ι → ℝ} {i' : ι}
    (hc₀ : 0 ≤ c i') (hc₁ : c i' < 1) :
    Tendsto (fun p : ℕ ↦ D * (c i') ^ p * (1 + (c i') ^ p) / (1 - (c i') ^ p * (c i') ^ p))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun p : ℕ ↦ (c i') ^ p) atTop (𝓝 0) :=
    tendsto_pow_max_contraction hc₀ hc₁
  have hnum : Tendsto (fun p : ℕ ↦ D * (c i') ^ p * (1 + (c i') ^ p))
      atTop (𝓝 (D * 0 * (1 + 0))) :=
    ((tendsto_const_nhds.mul hpow).mul (tendsto_const_nhds.add hpow))
  have hden : Tendsto (fun p : ℕ ↦ 1 - (c i') ^ p * (c i') ^ p)
      atTop (𝓝 (1 - 0 * 0)) :=
    tendsto_const_nhds.sub (hpow.mul hpow)
  have hdiv : Tendsto
      (fun p : ℕ ↦ D * (c i') ^ p * (1 + (c i') ^ p) / (1 - (c i') ^ p * (c i') ^ p))
      atTop (𝓝 ((D * 0 * (1 + 0)) / (1 - 0 * 0))) :=
    Filter.Tendsto.div hnum hden (by norm_num)
  simpa using hdiv

/-- **Remark 3.1 (lines 204–206, explicit $\varepsilon$-formulation)**: For any bounded set $A$
containing all level-$p$ fixed points (e.g. $A = \mathcal{A}_{\mathcal{S}}$) and every
$\varepsilon > 0$, there exists $p \ge 1$ such that all Theorem 3.1 covering ball radii for
$\mathcal{S}_p$ are strictly less than $\varepsilon$. -/
theorem exists_iteratedRadius_lt [MetricSpace X] [Finite ι] [Nontrivial ι]
    {A : Set X} (hA_bdd : Bornology.IsBounded A)
    {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    {i' : ι} (hi' : ∀ i, c i ≤ c i') {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ [NeZero p] (γp : (Fin p → ι) → X),
      (∀ ω, γp ω ∈ A) → ∀ ω' ω'' ω : Fin p → ι,
        twoMaxRadius (iteratedContraction c (p := p)) (maxFixedPointDist γp) ω' ω'' ω < ε := by
  have htend := tendsto_iteratedRadiusBound (diam A) (hc₀ i') (hc₁ i')
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨max N 1, le_max_right N 1, fun γp hγA ω' ω'' ω ↦ ?_⟩
  have hle := twoMaxRadius_iteratedBranch_le hA_bdd hc₀ hc₁ hi' hγA (ω' := ω') (ω'' := ω'') ω
  have hlt := hN (max N 1) (le_max_left N 1)
  rw [Real.dist_eq, sub_zero] at hlt
  exact hle.trans_lt ((le_abs_self _).trans_lt hlt)

/-- **Remark 3.1 (lines 204–207, combined cover and small-radii theorem)**: On a nonempty complete
metric space $X$, for any hyperbolic IFS of contractions $f_i$ ($c_i \in [0, 1)$) and any
$\varepsilon > 0$, there exists $p \ge 1$ together with level-$p$ fixed points $\gamma^{(p)}$ and
maximizing/second-maximizing words $\omega', \omega''$ such that $\mathcal{A}_{\mathcal{S}}$ is
covered by the Theorem 3.1 closed-ball family for $\mathcal{S}_p$ and every ball radius is
strictly less than $\varepsilon$. -/
theorem exists_iteratedBallCover_radii_lt
    [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nontrivial ι]
    {f : ι → X → X} (hf : IsHyperbolicIFS f)
    {c : ι → ℝ} (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i < 1)
    (hlip : ∀ i x y, dist (f i x) (f i y) ≤ c i * dist x y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (_ : NeZero p), 1 ≤ p ∧
      ∃ (γp : (Fin p → ι) → X) (ω' ω'' : Fin p → ι),
        ω'' ≠ ω' ∧
        (∀ ω, iteratedBranch f ω (γp ω) = γp ω) ∧
        (hf.attractor : Set X) ⊆
          twoMaxBallCover γp (iteratedContraction c (p := p)) ω' ω'' ∧
        ∀ ω : Fin p → ι,
          twoMaxRadius (iteratedContraction c (p := p)) (maxFixedPointDist γp) ω' ω'' ω < ε := by
  obtain ⟨i', _, _, hi', _⟩ := exists_two_max_indices c
  obtain ⟨p, hp, hrad⟩ :=
    exists_iteratedRadius_lt hf.attractor.isCompact.isBounded hc₀ hc₁ hi' hε
  have hpne : NeZero p := ⟨by omega⟩
  obtain ⟨rp, hrp⟩ := isHyperbolicIFS_iteratedBranch hf hp
  let γp : (Fin p → ι) → X := fun ω ↦
    (hrp.contractingWith ω).fixedPoint (iteratedBranch f ω)
  have hfixp : ∀ ω, iteratedBranch f ω (γp ω) = γp ω :=
    fun ω ↦ ContractingWith.fixedPoint_isFixedPt _
  have hγA : ∀ ω, γp ω ∈ (hf.attractor : Set X) := by
    intro ω
    rw [← attractor_iteratedBranch_eq hf hp]
    exact fixedPoint_mem_attractor (isHyperbolicIFS_iteratedBranch hf hp) (hfixp ω)
  obtain ⟨ω', ω'', hne, h1, h2⟩ := exists_two_max_indices (iteratedContraction c (p := p))
  have hsub := attractor_subset_twoMaxBallCover
    (isHyperbolicIFS_iteratedBranch hf hp) hfixp
    (iteratedContraction_nonneg hc₀) (iteratedContraction_lt_one hc₀ hc₁ hi' hp)
    (dist_iteratedBranch_le hc₀ hlip) hne h1 h2
  rw [attractor_iteratedBranch_eq hf hp] at hsub
  exact ⟨p, hpne, hp, γp, ω', ω'', hne, hfixp, hsub, hrad γp hγA ω' ω''⟩

end IteratedSystemRemark

end Papers.arxiv_2311_09512
