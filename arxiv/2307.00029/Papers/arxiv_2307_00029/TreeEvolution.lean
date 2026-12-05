module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon J. A. Malham, "Coagulation,
   non-associative algebras and binary trees", arXiv:2307.00029 (v1),
   https://arxiv.org/abs/2307.00029. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00029.BranchingOperators
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Smoluchowski Tree Evolution, Branching Powers, and Linearised Flow

This module formalizes the recursive grafting identity, branching operator power expansion,
pronilpotent operator exponential and graded resolvent, Smoluchowski tree initial value problem
(existence, three equivalent representations, linear branching evolution, uniqueness, and
low-grade expansion), and the linearised budding flow prescription from Section 2 and Section 4 of
Simon J. A. Malham, *"Coagulation, non-associative algebras and binary trees"*,
`arXiv:2307.00029v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_00029.grafting_identity`: binomial root-grafting recursion for `𝔤_{n+1}`.
* `Papers.arxiv_2307_00029.branchOp_weightedGradeSum`,
  `Papers.arxiv_2307_00029.branchOp_iterate_bullet`,
  `Papers.arxiv_2307_00029.gradedBranchOp_iterate_bullet`: action of `B_∨` and `B̂_∨` iterates
  on `•` and `𝔤_n`.
* `Papers.arxiv_2307_00029.expBranchOp`, `Papers.arxiv_2307_00029.oneSubGradedBranch`,
  `Papers.arxiv_2307_00029.oneSubGradedBranchEquiv`: pronilpotent operator exponential
  `exp(t B_∨)` and two-sided linear equivalence `id - t B̂_∨` on `TreeSeries ℝ`.
* `Papers.arxiv_2307_00029.IsSmoluchowskiTreeSol`,
  `Papers.arxiv_2307_00029.smoluchowskiTreeSol`,
  `Papers.arxiv_2307_00029.isSmoluchowskiTreeSol_smoluchowskiTreeSol`,
  `Papers.arxiv_2307_00029.eq_smoluchowskiTreeSol_of_isSmoluchowskiTreeSol`: solution of
  `∂_t 𝔤 = 𝔤 * 𝔤` with `𝔤(0) = •`, equivalence with `exp(t B_∨)(•)` and `(id - t B̂_∨)⁻¹(•)`,
  linear evolution `∂_t 𝔤 = B_∨(𝔤)`, grafting-branching equilibrium, global uniqueness, and
  explicit evaluation up to grade `3`.
* `Papers.arxiv_2307_00029.SatisfiesLinearisedFlow`,
  `Papers.arxiv_2307_00029.satisfiesLinearisedFlow_iff`: existence and complete characterization
  of the linearised budding flow `(p, Q, g)`.

## Source correspondence

* Section 1, Equation `eq:formalsoln` (`coagtrees.tex:167-210`).
* Section 2, Definition `def:Smoluchowskitree`, Equation `eq:coagtrees` (`coagtrees.tex:295-309`),
  Lemma `lemma:grafting` (`coagtrees.tex:548-567`), Lemma `lemma:branchpower`
  (`coagtrees.tex:572-629`), Theorem `thm:main` and Remarks (`coagtrees.tex:635-697`).
* Section 4, Prescription `prescription:linearisedflow` (`coagtrees.tex:1028-1049`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_00029

open scoped BinaryTree

/-! ### Grafting identity and powers of the branching operator -/

/-- Binomial root-grafting recursion expressing `𝔤_{n+1}` as the sum of `(n.choose k) • (𝔤_{n-k} *
𝔤_k)` over `0 ≤ k ≤ n`. -/
theorem grafting_identity (n : ℕ) :
    weightedGradeSum (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) • (weightedGradeSum (n - k) * weightedGradeSum k) := by
  rw [weightedGradeSum_def, sum_treesOfNumNodesEq_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ ∑ τ₁ ∈ BinaryTree.treesOfNumNodesEq i,
        ∑ τ₂ ∈ BinaryTree.treesOfNumNodesEq j,
          (weightChar (τ₁ △ τ₂) : ℝ) • basisTree ℝ (τ₁ △ τ₂)),
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.succ_sub_one, Nat.sub_sub_self hkle]
  rw [weightedGradeSum_def, weightedGradeSum_def, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ₁ hτ₁ ↦ ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ₂ hτ₂ ↦ ?_
  have h₁ : τ₁.numNodes = n - k := BinaryTree.mem_treesOfNumNodesEq.mp hτ₁
  have h₂ : τ₂.numNodes = k := BinaryTree.mem_treesOfNumNodesEq.mp hτ₂
  have hchoose : (τ₁.numNodes + τ₂.numNodes).choose τ₁.numNodes = n.choose k := by
    rw [show τ₁.numNodes + τ₂.numNodes = n by omega, h₁, Nat.choose_symm hkle]
  rw [smul_mul_assoc, mul_smul_comm, basisTree_mul_basisTree, smul_smul, smul_smul]
  congr 1
  rw [weightChar_node, hchoose]; push_cast; ring

/-- The branching operator `B_∨` maps the grade-`n` weighted sum `𝔤_n` to `𝔤_{n+1}`. -/
theorem branchOp_weightedGradeSum (n : ℕ) :
    branchOp (weightedGradeSum n) = weightedGradeSum (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [weightedGradeSum_zero, branchOp_basisTree, attachToTree_bullet, grafting_identity 0,
        Finset.sum_range_one, Nat.sub_zero, Nat.choose_self, Nat.cast_one, one_smul,
        weightedGradeSum_zero, basisTree_mul_basisTree, ← vee_def]
    | succ m =>
      let F : ℕ → TreeSeries ℝ := fun k ↦ weightedGradeSum (m + 1 - k) * weightedGradeSum k
      rw [grafting_identity m, map_sum]
      have hstep :
          (∑ k ∈ Finset.range (m + 1),
            branchOp ((m.choose k : ℝ) • (weightedGradeSum (m - k) * weightedGradeSum k))) =
          (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) • F k) +
            (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) • F (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [map_smul, branchOp_mul, ih (m - k) (by omega), ih k (by omega),
          show m - k + 1 = m + 1 - k by omega, smul_add]
        dsimp only [F]; rw [← show m - k = m + 1 - (k + 1) by omega]
      have hPascal :
          (∑ j ∈ Finset.range m, (m.choose (j + 1) : ℝ) • F (j + 1)) +
            (∑ j ∈ Finset.range m, (m.choose j : ℝ) • F (j + 1)) =
          ∑ j ∈ Finset.range m, ((m + 1).choose (j + 1) : ℝ) • F (j + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← add_smul, Nat.choose_succ_succ m j]; push_cast; rw [add_comm ((m.choose j : ℝ))]
      rw [hstep, Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m, grafting_identity (m + 1)]
      change _ = ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) • F k
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_zero_right, Nat.choose_self,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul, one_smul, ← hPascal]
      abel

/-- Iterating the branching operator `n` times on the single-leaf tree `•` yields the weighted
grade-`n` sum `𝔤_n = ∑_{|τ|=n} ω(τ) • τ`. -/
theorem branchOp_iterate_bullet (n : ℕ) :
    (branchOp^[n]) (basisTree ℝ bullet) = weightedGradeSum n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, branchOp_weightedGradeSum]

/-- The grade operator `G` scales `𝔤_{n+1}` by `(n + 1)⁻¹`. -/
theorem gradeOp_weightedGradeSum_succ (n : ℕ) :
    gradeOp (weightedGradeSum (n + 1)) = ((n + 1 : ℕ) : ℝ)⁻¹ • weightedGradeSum (n + 1) := by
  ext τ
  rw [coeff_gradeOp, TreeSeries.coeff_smul, coeff_weightedGradeSum, smul_eq_mul]
  by_cases h : τ.numNodes = n + 1
  · rw [ite_eq_right_iff.mpr fun h0 ↦ by omega, ite_eq_left_iff.mpr fun hn ↦ absurd h hn, h]
  · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h, mul_zero]; split_ifs <;> simp

/-- The graded branching operator `B̂_∨ = G ∘ B_∨` maps `𝔤_n` to `(n + 1)⁻¹ • 𝔤_{n+1}`. -/
theorem gradedBranchOp_weightedGradeSum (n : ℕ) :
    gradedBranchOp (weightedGradeSum n) = ((n + 1 : ℕ) : ℝ)⁻¹ • weightedGradeSum (n + 1) := by
  rw [gradedBranchOp_def, LinearMap.comp_apply, branchOp_weightedGradeSum,
    gradeOp_weightedGradeSum_succ]

/-- Iterating the graded branching operator `B̂_∨` `n` times on `•` rescales `(B_∨^[n])(•)` by
`(n!)⁻¹`. -/
theorem gradedBranchOp_iterate_bullet (n : ℕ) :
    (gradedBranchOp^[n]) (basisTree ℝ bullet) =
      (n.factorial : ℝ)⁻¹ • (branchOp^[n]) (basisTree ℝ bullet) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, branchOp_iterate_bullet,
      gradedBranchOp_weightedGradeSum, smul_smul, Function.iterate_succ_apply',
      branchOp_iterate_bullet, branchOp_weightedGradeSum, Nat.factorial_succ]
    congr 1; push_cast; rw [mul_inv, mul_comm]

/-! ### Grade filtration, pronilpotence, operator exponential, and graded resolvent -/

/-- The coefficient of `B_∨ f` at `τ` depends only on coefficients of `f` at trees of strictly
smaller grade `< |τ|`. -/
theorem coeff_branchOp_congr_lt {f g : TreeSeries ℝ} {τ : BinaryTree Unit}
    (h : ∀ σ : BinaryTree Unit, σ.numNodes < τ.numNodes → f.coeff σ = g.coeff σ) :
    (branchOp f).coeff τ = (branchOp g).coeff τ := by
  rw [branchOp_def, coeff_treeAttachOp, coeff_treeAttachOp]
  split_ifs with hle
  · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hnum := BinaryTree.mem_treesOfNumNodesEq.mp hσ
    rw [numNodes_vee] at hle hnum; rw [h σ (by omega)]
  · rfl

/-- The coefficient of `B̂_∨ f` at `τ` depends only on coefficients of `f` at trees of strictly
smaller grade `< |τ|`. -/
theorem coeff_gradedBranchOp_congr_lt {f g : TreeSeries ℝ} {τ : BinaryTree Unit}
    (h : ∀ σ : BinaryTree Unit, σ.numNodes < τ.numNodes → f.coeff σ = g.coeff σ) :
    (gradedBranchOp f).coeff τ = (gradedBranchOp g).coeff τ := by
  rw [gradedBranchOp_def, LinearMap.comp_apply, LinearMap.comp_apply, coeff_gradeOp,
    coeff_gradeOp, coeff_branchOp_congr_lt h]

/-- If `f` vanishes on all trees of grade `< k`, then `B_∨ f` vanishes on all trees of grade
`< k + 1`. -/
theorem coeff_branchOp_eq_zero_of_lt {f : TreeSeries ℝ} {k : ℕ}
    (hf : ∀ σ : BinaryTree Unit, σ.numNodes < k → f.coeff σ = 0) {τ : BinaryTree Unit}
    (hτ : τ.numNodes < k + 1) : (branchOp f).coeff τ = 0 := by
  rw [coeff_branchOp_congr_lt (g := 0) fun σ hσ ↦ hf σ (by omega), map_zero,
    TreeSeries.coeff_zero]

/-- If `f` vanishes on all trees of grade `< k`, then `B̂_∨ f` vanishes on all trees of grade
`< k + 1`. -/
theorem coeff_gradedBranchOp_eq_zero_of_lt {f : TreeSeries ℝ} {k : ℕ}
    (hf : ∀ σ : BinaryTree Unit, σ.numNodes < k → f.coeff σ = 0) {τ : BinaryTree Unit}
    (hτ : τ.numNodes < k + 1) : (gradedBranchOp f).coeff τ = 0 := by
  rw [coeff_gradedBranchOp_congr_lt (g := 0) fun σ hσ ↦ hf σ (by omega), map_zero,
    TreeSeries.coeff_zero]

/-- The `n`-th iterate `B_∨^[n] f` vanishes on every planar binary tree of grade `< n`. -/
theorem coeff_branchOp_iterate_eq_zero_of_lt (f : TreeSeries ℝ) (n : ℕ) {τ : BinaryTree Unit}
    (hτ : τ.numNodes < n) : ((branchOp^[n]) f).coeff τ = 0 := by
  induction n generalizing τ with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply']; exact coeff_branchOp_eq_zero_of_lt (fun _ ↦ ih) hτ

/-- The `n`-th iterate `B̂_∨^[n] f` vanishes on every planar binary tree of grade `< n`. -/
theorem coeff_gradedBranchOp_iterate_eq_zero_of_lt (f : TreeSeries ℝ) (n : ℕ)
    {τ : BinaryTree Unit} (hτ : τ.numNodes < n) : ((gradedBranchOp^[n]) f).coeff τ = 0 := by
  induction n generalizing τ with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply']; exact coeff_gradedBranchOp_eq_zero_of_lt (fun _ ↦ ih) hτ

private theorem linearMap_iterate_add (L : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ) (n : ℕ)
    (f g : TreeSeries ℝ) : (L^[n]) (f + g) = (L^[n]) f + (L^[n]) g := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [Function.iterate_succ_apply', ih, map_add]

private theorem linearMap_iterate_sub (L : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ) (n : ℕ)
    (f g : TreeSeries ℝ) : (L^[n]) (f - g) = (L^[n]) f - (L^[n]) g := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [Function.iterate_succ_apply', ih, map_sub]

private theorem linearMap_iterate_smul (L : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ) (n : ℕ)
    (c : ℝ) (f : TreeSeries ℝ) : (L^[n]) (c • f) = c • (L^[n]) f := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [Function.iterate_succ_apply', ih, map_smul]

private theorem tsum_expBranchOp_eq (t : ℝ) (f : TreeSeries ℝ) (τ : BinaryTree Unit) :
    (∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * ((branchOp^[n]) f).coeff τ) =
      ∑ n ∈ Finset.range (τ.numNodes + 1),
        (t ^ n / (n.factorial : ℝ)) * ((branchOp^[n]) f).coeff τ :=
  tsum_eq_sum fun n hn ↦ by
    rw [Finset.mem_range] at hn
    rw [coeff_branchOp_iterate_eq_zero_of_lt f n (by omega), mul_zero]

private theorem tsum_resolvent_eq (t : ℝ) (f : TreeSeries ℝ) (τ : BinaryTree Unit) :
    (∑' n : ℕ, t ^ n * ((gradedBranchOp^[n]) f).coeff τ) =
      ∑ n ∈ Finset.range (τ.numNodes + 1), t ^ n * ((gradedBranchOp^[n]) f).coeff τ :=
  tsum_eq_sum fun n hn ↦ by
    rw [Finset.mem_range] at hn
    rw [coeff_gradedBranchOp_iterate_eq_zero_of_lt f n (by omega), mul_zero]

/-- Coordinatewise summability of the exponential series `∑' n, (t^n / n!) * ((B_∨^[n]) f)_τ`,
which has finite support contained in `{0, …, |τ|}`. -/
theorem summable_expBranchOp_term (t : ℝ) (f : TreeSeries ℝ) (τ : BinaryTree Unit) :
    Summable (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * ((branchOp^[n]) f).coeff τ) := by
  refine summable_of_ne_finset_zero (s := Finset.range (τ.numNodes + 1)) fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  rw [coeff_branchOp_iterate_eq_zero_of_lt f n (by omega), mul_zero]

/-- Pronilpotent operator exponential `exp(t B_∨) : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ`, defined
coordinatewise by `∑' n, (t^n / n!) ((B_∨^[n]) f)_τ`. -/
noncomputable def expBranchOp (t : ℝ) : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ where
  toFun f := ⟨fun τ ↦ ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * ((branchOp^[n]) f).coeff τ⟩
  map_add' f g := by
    ext τ; simp only [TreeSeries.coeff_add, tsum_expBranchOp_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [linearMap_iterate_add, TreeSeries.coeff_add, mul_add]
  map_smul' c f := by
    ext τ
    simp only [TreeSeries.coeff_smul, RingHom.id_apply, smul_eq_mul, tsum_expBranchOp_eq,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [linearMap_iterate_smul, TreeSeries.coeff_smul, smul_eq_mul]; ring

/-- Coordinate formula for the operator exponential `exp(t B_∨)`. -/
@[simp]
theorem coeff_expBranchOp (t : ℝ) (f : TreeSeries ℝ) (τ : BinaryTree Unit) :
    (expBranchOp t f).coeff τ =
      ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * ((branchOp^[n]) f).coeff τ := rfl

/-- Finite-sum evaluation of `(exp(t B_∨) f)_τ` truncated at grade `|τ|`. -/
theorem coeff_expBranchOp_eq_sum_range (t : ℝ) (f : TreeSeries ℝ) (τ : BinaryTree Unit) :
    (expBranchOp t f).coeff τ =
      ∑ n ∈ Finset.range (τ.numNodes + 1),
        (t ^ n / (n.factorial : ℝ)) * ((branchOp^[n]) f).coeff τ :=
  tsum_expBranchOp_eq t f τ

/-- Coordinatewise summability of the Neumann resolvent series `∑' n, t^n * ((B̂_∨^[n]) f)_τ` for
every `t : ℝ`. -/
theorem summable_resolventGradedBranch_term (t : ℝ) (f : TreeSeries ℝ) (τ : BinaryTree Unit) :
    Summable (fun n : ℕ ↦ t ^ n * ((gradedBranchOp^[n]) f).coeff τ) := by
  refine summable_of_ne_finset_zero (s := Finset.range (τ.numNodes + 1)) fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  rw [coeff_gradedBranchOp_iterate_eq_zero_of_lt f n (by omega), mul_zero]

/-- The linear endomorphism `id - t B̂_∨` on `TreeSeries ℝ`. -/
noncomputable def oneSubGradedBranch (t : ℝ) : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ :=
  LinearMap.id - t • gradedBranchOp

/-- Explicit evaluation of `oneSubGradedBranch t` on a formal tree series `f`. -/
theorem oneSubGradedBranch_apply (t : ℝ) (f : TreeSeries ℝ) :
    oneSubGradedBranch t f = f - t • gradedBranchOp f := rfl

/-- At `t = 0`, `id - t B̂_∨` reduces to the identity linear map. -/
theorem oneSubGradedBranch_zero : oneSubGradedBranch 0 = LinearMap.id := by
  ext f τ; simp [oneSubGradedBranch]

/-- Pronilpotent Neumann inverse series `∑' n, t^n (B̂_∨^[n])` as an `ℝ`-linear map on
`TreeSeries ℝ`. -/
noncomputable def resolventGradedBranch (t : ℝ) : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ where
  toFun f := ⟨fun τ ↦ ∑' n : ℕ, t ^ n * ((gradedBranchOp^[n]) f).coeff τ⟩
  map_add' f g := by
    ext τ; simp only [TreeSeries.coeff_add, tsum_resolvent_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [linearMap_iterate_add, TreeSeries.coeff_add, mul_add]
  map_smul' c f := by
    ext τ
    simp only [TreeSeries.coeff_smul, RingHom.id_apply, smul_eq_mul, tsum_resolvent_eq,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [linearMap_iterate_smul, TreeSeries.coeff_smul, smul_eq_mul]; ring

/-- Finite-sum evaluation of `(resolventGradedBranch t f)_τ` truncated at grade `|τ|`. -/
theorem coeff_resolventGradedBranch_eq_sum_range (t : ℝ) (f : TreeSeries ℝ)
    (τ : BinaryTree Unit) :
    (resolventGradedBranch t f).coeff τ =
      ∑ n ∈ Finset.range (τ.numNodes + 1), t ^ n * ((gradedBranchOp^[n]) f).coeff τ :=
  tsum_resolvent_eq t f τ

/-- Two-sided linear equivalence `id - t B̂_∨ : TreeSeries ℝ ≃ₗ[ℝ] TreeSeries ℝ` for all `t : ℝ`,
with inverse given coordinatewise by the pronilpotent Neumann series `∑' n, t^n ((B̂_∨^[n]) f)_τ`.
-/
noncomputable def oneSubGradedBranchEquiv (t : ℝ) : TreeSeries ℝ ≃ₗ[ℝ] TreeSeries ℝ :=
  LinearEquiv.ofLinearMap (oneSubGradedBranch t) (resolventGradedBranch t)
    (by
      ext f τ
      simp only [LinearMap.comp_apply, LinearMap.id_apply, oneSubGradedBranch_apply,
        TreeSeries.coeff_sub, TreeSeries.coeff_smul, smul_eq_mul]
      have htrunc : (gradedBranchOp (resolventGradedBranch t f)).coeff τ =
          (gradedBranchOp (∑ n ∈ Finset.range (τ.numNodes + 1),
            (t ^ n) • (gradedBranchOp^[n]) f)).coeff τ := by
        refine coeff_gradedBranchOp_congr_lt fun σ hσ ↦ ?_
        rw [coeff_resolventGradedBranch_eq_sum_range, TreeSeries.coeff_sum]
        simp only [TreeSeries.coeff_smul, smul_eq_mul]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot ↦ ?_
        rw [Finset.mem_range] at hnot
        rw [coeff_gradedBranchOp_iterate_eq_zero_of_lt f n (by omega), mul_zero]
      rw [coeff_resolventGradedBranch_eq_sum_range, htrunc, map_sum, TreeSeries.coeff_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      trans ∑ x ∈ Finset.range (τ.numNodes + 1),
        (t ^ x * ((gradedBranchOp^[x]) f).coeff τ -
          t ^ (x + 1) * ((gradedBranchOp^[x + 1]) f).coeff τ)
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_smul, TreeSeries.coeff_smul, smul_eq_mul,
          ← Function.iterate_succ_apply' gradedBranchOp x f]; ring
      · rw [Finset.sum_range_sub' (fun n ↦ t ^ n * ((gradedBranchOp^[n]) f).coeff τ),
          pow_zero, one_mul, Function.iterate_zero_apply,
          coeff_gradedBranchOp_iterate_eq_zero_of_lt f (τ.numNodes + 1) (Nat.lt_succ_self _),
          mul_zero, sub_zero])
    (by
      ext f τ
      simp only [LinearMap.comp_apply, LinearMap.id_apply, oneSubGradedBranch_apply,
        coeff_resolventGradedBranch_eq_sum_range]
      trans ∑ n ∈ Finset.range (τ.numNodes + 1),
        (t ^ n * ((gradedBranchOp^[n]) f).coeff τ -
          t ^ (n + 1) * ((gradedBranchOp^[n + 1]) f).coeff τ)
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [linearMap_iterate_sub, linearMap_iterate_smul,
          ← Function.iterate_succ_apply gradedBranchOp n f, TreeSeries.coeff_sub,
          TreeSeries.coeff_smul, smul_eq_mul]; ring
      · rw [Finset.sum_range_sub' (fun n ↦ t ^ n * ((gradedBranchOp^[n]) f).coeff τ),
          pow_zero, one_mul, Function.iterate_zero_apply,
          coeff_gradedBranchOp_iterate_eq_zero_of_lt f (τ.numNodes + 1) (Nat.lt_succ_self _),
          mul_zero, sub_zero])

/-- Applying `oneSubGradedBranchEquiv t` evaluates `oneSubGradedBranch t`. -/
@[simp]
theorem oneSubGradedBranchEquiv_apply (t : ℝ) (f : TreeSeries ℝ) :
    oneSubGradedBranchEquiv t f = oneSubGradedBranch t f := rfl

/-- Coordinatewise formula for the inverse `(id - t B̂_∨)⁻¹` on `TreeSeries ℝ`. -/
@[simp]
theorem coeff_oneSubGradedBranchEquiv_symm (t : ℝ) (f : TreeSeries ℝ) (τ : BinaryTree Unit) :
    ((oneSubGradedBranchEquiv t).symm f).coeff τ =
      ∑' n : ℕ, t ^ n * ((gradedBranchOp^[n]) f).coeff τ := rfl

/-! ### Smoluchowski tree equation, three equivalent solution forms, and uniqueness -/

/-- Componentwise time differentiability of a curve `g : ℝ → TreeSeries ℝ` with derivative `g'` at
time `t`. -/
def HasTreeSeriesDerivAt (g : ℝ → TreeSeries ℝ) (g' : TreeSeries ℝ) (t : ℝ) : Prop :=
  ∀ τ : BinaryTree Unit, HasDerivAt (fun s ↦ (g s).coeff τ) (g'.coeff τ) t

/-- Componentwise time derivative `∂_t g` of a curve `g : ℝ → TreeSeries ℝ`. -/
noncomputable def treeSeriesDeriv (g : ℝ → TreeSeries ℝ) (t : ℝ) : TreeSeries ℝ where
  coeff τ := deriv (fun s ↦ (g s).coeff τ) t

/-- Coordinate formula for `treeSeriesDeriv`. -/
@[simp]
theorem coeff_treeSeriesDeriv (g : ℝ → TreeSeries ℝ) (t : ℝ) (τ : BinaryTree Unit) :
    (treeSeriesDeriv g t).coeff τ = deriv (fun s ↦ (g s).coeff τ) t := rfl

/-- If `g` has componentwise derivative `g'` at `t`, then `treeSeriesDeriv g t = g'`. -/
theorem HasTreeSeriesDerivAt.treeSeriesDeriv {g : ℝ → TreeSeries ℝ} {g' : TreeSeries ℝ} {t : ℝ}
    (h : HasTreeSeriesDerivAt g g' t) : treeSeriesDeriv g t = g' := by
  ext τ; exact (h τ).deriv

/-- Uniqueness of the componentwise derivative of a curve in `TreeSeries ℝ`. -/
theorem HasTreeSeriesDerivAt.unique {g : ℝ → TreeSeries ℝ} {g₁' g₂' : TreeSeries ℝ} {t : ℝ}
    (h₁ : HasTreeSeriesDerivAt g g₁' t) (h₂ : HasTreeSeriesDerivAt g g₂' t) : g₁' = g₂' := by
  ext τ; exact (h₁ τ).unique (h₂ τ)

/-- Solution predicate for the Smoluchowski tree initial value problem `∂_t g = g * g` on
`TreeSeries ℝ` with initial condition `g(0) = •`. -/
def IsSmoluchowskiTreeSol (g : ℝ → TreeSeries ℝ) : Prop :=
  g 0 = basisTree ℝ bullet ∧ ∀ t : ℝ, HasTreeSeriesDerivAt g (g t * g t) t

/-- Exponential tree series solution `𝔤(t) = ∑_τ (ω(τ) / |τ|!) t^{|τ|} • τ` to the Smoluchowski
tree equation. -/
noncomputable def smoluchowskiTreeSol (t : ℝ) : TreeSeries ℝ :=
  expTreeSeries (fun τ ↦ t ^ τ.numNodes)

/-- Coordinate formula for `smoluchowskiTreeSol`. -/
@[simp]
theorem coeff_smoluchowskiTreeSol (t : ℝ) (τ : BinaryTree Unit) :
    (smoluchowskiTreeSol t).coeff τ =
      (weightChar τ : ℝ) / (τ.numNodes.factorial : ℝ) * t ^ τ.numNodes := rfl

/-- At `t = 0`, `smoluchowskiTreeSol` attains the initial tree `•`. -/
theorem smoluchowskiTreeSol_zero : smoluchowskiTreeSol 0 = basisTree ℝ bullet := by
  ext τ; rw [coeff_smoluchowskiTreeSol, coeff_basisTree]
  cases τ with
  | nil => rw [← bullet_def, numNodes_bullet, weightChar_bullet]; simp
  | node v l r =>
    cases v
    have hne : BinaryTree.node () l r ≠ bullet := by rw [bullet_def]; simp
    rw [ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hne]; simp [BinaryTree.numNodes]

/-- Grade-wise series decomposition `(𝔤(t))_τ = ∑' n, (t^n / n!) (𝔤_n)_τ`. -/
theorem smoluchowskiTreeSol_eq_sum_grades (t : ℝ) (τ : BinaryTree Unit) :
    (smoluchowskiTreeSol t).coeff τ =
      ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * (weightedGradeSum n).coeff τ := by
  symm; rw [tsum_eq_single τ.numNodes]
  · rw [coeff_weightedGradeSum, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      coeff_smoluchowskiTreeSol]; ring
  · intro n hn
    rw [coeff_weightedGradeSum, ite_eq_right_iff.mpr fun hEq ↦ absurd hEq.symm hn, mul_zero]

/-- Exponential branching representation `𝔤(t) = exp(t B_∨)(•)` of the Smoluchowski tree
solution. -/
theorem smoluchowskiTreeSol_eq_expBranchOp (t : ℝ) :
    smoluchowskiTreeSol t = expBranchOp t (basisTree ℝ bullet) := by
  ext τ; rw [smoluchowskiTreeSol_eq_sum_grades, coeff_expBranchOp]
  exact tsum_congr fun n ↦ by rw [branchOp_iterate_bullet]

/-- Graded resolvent representation `𝔤(t) = (id - t B̂_∨)⁻¹(•)` of the Smoluchowski tree
solution. -/
theorem smoluchowskiTreeSol_eq_resolvent (t : ℝ) :
    smoluchowskiTreeSol t = (oneSubGradedBranchEquiv t).symm (basisTree ℝ bullet) := by
  ext τ; rw [smoluchowskiTreeSol_eq_sum_grades, coeff_oneSubGradedBranchEquiv_symm]
  refine tsum_congr fun n ↦ ?_
  rw [gradedBranchOp_iterate_bullet, branchOp_iterate_bullet, TreeSeries.coeff_smul, smul_eq_mul]
  ring

private theorem hasDerivAt_coeff_smoluchowskiTreeSol_node (t : ℝ) (l r : BinaryTree Unit) :
    HasDerivAt (fun s ↦ (smoluchowskiTreeSol s).coeff (l △ r))
      ((t ^ (l.numNodes + r.numNodes) / ((l.numNodes + r.numNodes).factorial : ℝ)) *
        (weightedGradeSum (l.numNodes + r.numNodes + 1)).coeff (l △ r)) t := by
  set n := l.numNodes + r.numNodes
  have hnum : (l △ r).numNodes = n + 1 := rfl
  have hfun : (fun s : ℝ ↦ (smoluchowskiTreeSol s).coeff (l △ r)) =
      fun s ↦ ((weightChar (l △ r) : ℝ) / ((n + 1).factorial : ℝ)) * s ^ (n + 1) := by
    funext s; rw [coeff_smoluchowskiTreeSol, hnum]
  rw [hfun]
  have hpow := (hasDerivAt_pow (n + 1) t).const_mul
    ((weightChar (l △ r) : ℝ) / ((n + 1).factorial : ℝ))
  rw [Nat.add_sub_cancel] at hpow
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hval :
      ((weightChar (l △ r) : ℝ) / ((n + 1).factorial : ℝ)) * (((n + 1 : ℕ) : ℝ) * t ^ n) =
        (t ^ n / (n.factorial : ℝ)) * (weightedGradeSum (n + 1)).coeff (l △ r) := by
    rw [coeff_weightedGradeSum, ite_eq_left_iff.mpr fun h ↦ absurd hnum h, hfac]
    field_simp [hpos]
  rwa [hval] at hpow

/-- The exponential tree series `smoluchowskiTreeSol` solves the quadratic Smoluchowski tree
initial value problem `∂_t 𝔤 = 𝔤 * 𝔤` with `𝔤(0) = •`. -/
theorem isSmoluchowskiTreeSol_smoluchowskiTreeSol :
    IsSmoluchowskiTreeSol smoluchowskiTreeSol := by
  refine ⟨smoluchowskiTreeSol_zero, fun t τ ↦ ?_⟩
  cases τ with
  | nil =>
    have hconst : (fun s : ℝ ↦ (smoluchowskiTreeSol s).coeff .nil) = fun _ ↦ 1 := by
      funext s; simp [coeff_smoluchowskiTreeSol]
    rw [hconst, TreeSeries.coeff_mul_nil]; exact hasDerivAt_const t 1
  | node v l r =>
    cases v
    set n := l.numNodes + r.numNodes
    have hd := hasDerivAt_coeff_smoluchowskiTreeSol_node t l r
    have hval :
        (t ^ n / (n.factorial : ℝ)) * (weightedGradeSum (n + 1)).coeff (l △ r) =
          (smoluchowskiTreeSol t * smoluchowskiTreeSol t).coeff (l △ r) := by
      rw [grafting_identity n, TreeSeries.coeff_sum]
      have hsingle :
          (∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℝ) • (weightedGradeSum (n - k) * weightedGradeSum k)).coeff (l △ r)) =
          (n.choose r.numNodes : ℝ) * ((weightChar l : ℝ) * (weightChar r : ℝ)) := by
        rw [Finset.sum_eq_single r.numNodes]
        · rw [TreeSeries.coeff_smul, smul_eq_mul, TreeSeries.coeff_mul_node,
            show n - r.numNodes = l.numNodes by omega, coeff_weightedGradeSum,
            coeff_weightedGradeSum, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · intro k _ hkr
          rw [TreeSeries.coeff_smul, smul_eq_mul, TreeSeries.coeff_mul_node,
            coeff_weightedGradeSum k r,
            ite_eq_right_iff.mpr fun hEq ↦ absurd hEq.symm hkr, mul_zero, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [hsingle]
      have hbinom :
          (n.choose r.numNodes : ℝ) * (r.numNodes.factorial : ℝ) *
            (l.numNodes.factorial : ℝ) = (n.factorial : ℝ) := by
        have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r.numNodes l.numNodes)
        rw [show n - r.numNodes = l.numNodes by omega] at hc; exact_mod_cast hc
      have hcfac : (n.choose r.numNodes : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_left _ _)))
      change (t ^ n / (n.factorial : ℝ)) *
          ((n.choose r.numNodes : ℝ) * ((weightChar l : ℝ) * (weightChar r : ℝ))) =
        (smoluchowskiTreeSol t).coeff l * (smoluchowskiTreeSol t).coeff r
      rw [coeff_smoluchowskiTreeSol, coeff_smoluchowskiTreeSol,
        show t ^ n = t ^ l.numNodes * t ^ r.numNodes by rw [← pow_add], ← hbinom]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l.numNodes),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r.numNodes), hcfac]
    rwa [hval] at hd

/-- The Smoluchowski tree solution also satisfies the linear branching evolution equation
`∂_t 𝔤 = B_∨(𝔤)`. -/
theorem hasTreeSeriesDerivAt_smoluchowskiTreeSol_branchOp (t : ℝ) :
    HasTreeSeriesDerivAt smoluchowskiTreeSol (branchOp (smoluchowskiTreeSol t)) t := by
  intro τ
  have htrunc : (branchOp (smoluchowskiTreeSol t)).coeff τ =
      (branchOp (∑ n ∈ Finset.range τ.numNodes,
        (t ^ n / (n.factorial : ℝ)) • weightedGradeSum n)).coeff τ := by
    refine coeff_branchOp_congr_lt fun σ hσ ↦ ?_
    rw [TreeSeries.coeff_sum, Finset.sum_eq_single σ.numNodes]
    · rw [TreeSeries.coeff_smul, smul_eq_mul, coeff_weightedGradeSum,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coeff_smoluchowskiTreeSol]; ring
    · intro n _ hn
      rw [TreeSeries.coeff_smul, smul_eq_mul, coeff_weightedGradeSum,
        ite_eq_right_iff.mpr fun hEq ↦ absurd hEq.symm hn, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hσ) hnot
  rw [htrunc, map_sum, TreeSeries.coeff_sum]
  cases τ with
  | nil =>
    have hconst : (fun s : ℝ ↦ (smoluchowskiTreeSol s).coeff .nil) = fun _ ↦ 1 := by
      funext s; simp [coeff_smoluchowskiTreeSol]
    rw [hconst]; simp only [BinaryTree.numNodes, Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const t 1
  | node v l r =>
    cases v
    set m := l.numNodes + r.numNodes
    have hnum : (l △ r).numNodes = m + 1 := rfl
    have hsum :
        (∑ n ∈ Finset.range (l △ r).numNodes,
          (branchOp ((t ^ n / (n.factorial : ℝ)) • weightedGradeSum n)).coeff (l △ r)) =
        (t ^ m / (m.factorial : ℝ)) * (weightedGradeSum (m + 1)).coeff (l △ r) := by
      rw [hnum, Finset.sum_eq_single m]
      · rw [map_smul, branchOp_weightedGradeSum, TreeSeries.coeff_smul, smul_eq_mul]
      · intro n _ hnm
        rw [map_smul, branchOp_weightedGradeSum, TreeSeries.coeff_smul, smul_eq_mul,
          coeff_weightedGradeSum,
          ite_eq_right_iff.mpr fun hEq ↦ absurd (by omega : n = m) hnm, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
    rw [hsum]; exact hasDerivAt_coeff_smoluchowskiTreeSol_node t l r

/-- Grafting-branching equilibrium: along `smoluchowskiTreeSol`, the linear branching operator
`B_∨(𝔤(t))` coincides identically with quadratic root-grafting `𝔤(t) * 𝔤(t)`. -/
theorem branchOp_smoluchowskiTreeSol_eq_mul (t : ℝ) :
    branchOp (smoluchowskiTreeSol t) = smoluchowskiTreeSol t * smoluchowskiTreeSol t :=
  (hasTreeSeriesDerivAt_smoluchowskiTreeSol_branchOp t).unique
    (isSmoluchowskiTreeSol_smoluchowskiTreeSol.2 t)

/-- Global uniqueness for the Smoluchowski tree initial value problem: every curve
`g : ℝ → TreeSeries ℝ` satisfying `IsSmoluchowskiTreeSol g` coincides with `smoluchowskiTreeSol`
for all `t : ℝ`. -/
theorem eq_smoluchowskiTreeSol_of_isSmoluchowskiTreeSol {g : ℝ → TreeSeries ℝ}
    (hg : IsSmoluchowskiTreeSol g) (t : ℝ) : g t = smoluchowskiTreeSol t := by
  have hs := isSmoluchowskiTreeSol_smoluchowskiTreeSol
  suffices hgrade : ∀ n : ℕ, ∀ τ : BinaryTree Unit, τ.numNodes = n →
      ∀ s : ℝ, (g s).coeff τ = (smoluchowskiTreeSol s).coeff τ by
    ext τ; exact hgrade τ.numNodes τ rfl t
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro τ hτ s
    let d : ℝ → ℝ := fun u ↦ (g u).coeff τ - (smoluchowskiTreeSol u).coeff τ
    have hd_deriv : ∀ u : ℝ, HasDerivAt d 0 u := fun u ↦ by
      have hsub := (hg.2 u τ).sub (hs.2 u τ)
      have hmul_eq : (g u * g u).coeff τ =
          (smoluchowskiTreeSol u * smoluchowskiTreeSol u).coeff τ := by
        cases τ with
        | nil => simp
        | node v l r =>
          cases v; simp only [BinaryTree.numNodes] at hτ
          simp only [TreeSeries.coeff_mul_node, ih l.numNodes (by omega) l rfl u,
            ih r.numNodes (by omega) r rfl u]
      rwa [hmul_eq, sub_self] at hsub
    have hd_const : d s = d 0 :=
      is_const_of_deriv_eq_zero (fun u ↦ (hd_deriv u).differentiableAt)
        (fun u ↦ (hd_deriv u).deriv) s 0
    have hd0 : d 0 = 0 := by dsimp only [d]; rw [hg.1, hs.1, sub_self]
    exact sub_eq_zero.mp (hd_const.trans hd0)

/-- Complete characterization of solutions to the Smoluchowski tree equation on `TreeSeries ℝ`. -/
theorem isSmoluchowskiTreeSol_iff {g : ℝ → TreeSeries ℝ} :
    IsSmoluchowskiTreeSol g ↔ ∀ t : ℝ, g t = smoluchowskiTreeSol t := by
  refine ⟨fun hg t ↦ eq_smoluchowskiTreeSol_of_isSmoluchowskiTreeSol hg t, fun h ↦ ?_⟩
  rw [funext h]; exact isSmoluchowskiTreeSol_smoluchowskiTreeSol

/-- Explicit evaluation of `smoluchowskiTreeSol t` on all nine rooted planar binary trees of grade
at most `3`, together with the truncated grade-`≤ 3` polynomial expansion. -/
theorem smoluchowskiTreeSol_low_grades (t : ℝ) :
    (smoluchowskiTreeSol t).coeff bullet = 1 ∧
      (smoluchowskiTreeSol t).coeff vee = t ∧
      (smoluchowskiTreeSol t).coeff (bullet △ vee) = t ^ 2 / 2 ∧
      (smoluchowskiTreeSol t).coeff (vee △ bullet) = t ^ 2 / 2 ∧
      (smoluchowskiTreeSol t).coeff (bullet △ (bullet △ vee)) = t ^ 3 / 6 ∧
      (smoluchowskiTreeSol t).coeff (bullet △ (vee △ bullet)) = t ^ 3 / 6 ∧
      (smoluchowskiTreeSol t).coeff (vee △ vee) = t ^ 3 / 3 ∧
      (smoluchowskiTreeSol t).coeff ((bullet △ vee) △ bullet) = t ^ 3 / 6 ∧
      (smoluchowskiTreeSol t).coeff ((vee △ bullet) △ bullet) = t ^ 3 / 6 ∧
      (∑ n ∈ Finset.range 4, (t ^ n / (n.factorial : ℝ)) • weightedGradeSum n) =
        basisTree ℝ bullet + t • basisTree ℝ vee +
          (t ^ 2 / 2) • (basisTree ℝ (bullet △ vee) + basisTree ℝ (vee △ bullet)) +
          (t ^ 3 / 6) •
            (basisTree ℝ (bullet △ (bullet △ vee)) +
              basisTree ℝ (bullet △ (vee △ bullet)) +
              (2 : ℝ) • basisTree ℝ (vee △ vee) +
              basisTree ℝ ((bullet △ vee) △ bullet) +
              basisTree ℝ ((vee △ bullet) △ bullet)) := by
  have hex := branchOp_and_gradedBranchOp_examples
  have hw1 : weightedGradeSum 1 = basisTree ℝ vee := by
    rw [← branchOp_iterate_bullet 1, Function.iterate_one, hex.1]
  have hw2 : weightedGradeSum 2 = basisTree ℝ (bullet △ vee) + basisTree ℝ (vee △ bullet) := by
    rw [← branchOp_iterate_bullet 2]
    change branchOp (branchOp (basisTree ℝ bullet)) = _; rw [hex.1, hex.2.1]
  have hw3 : weightedGradeSum 3 =
      basisTree ℝ (bullet △ (bullet △ vee)) + basisTree ℝ (bullet △ (vee △ bullet)) +
        (2 : ℝ) • basisTree ℝ (vee △ vee) + basisTree ℝ ((bullet △ vee) △ bullet) +
        basisTree ℝ ((vee △ bullet) △ bullet) := by
    rw [← branchOp_iterate_bullet 3]
    change branchOp (branchOp (branchOp (basisTree ℝ bullet))) = _; rw [hex.1, hex.2.2.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [coeff_smoluchowskiTreeSol, weightChar_bullet, numNodes_bullet]; norm_num
  · simp only [coeff_smoluchowskiTreeSol, weightChar_vee, numNodes_vee]; norm_num
  all_goals
    try (simp only [coeff_smoluchowskiTreeSol, weightChar_node, weightChar_bullet, weightChar_vee,
      BinaryTree.numNodes, numNodes_bullet, numNodes_vee]; norm_num; ring)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    weightedGradeSum_zero, hw1, hw2, hw3]
  ext τ; simp only [TreeSeries.coeff_add, TreeSeries.coeff_smul, smul_eq_mul]; norm_num

/-! ### Linearised budding flow system and its characterization -/

/-- Componentwise time differentiability of a curve of linear operators
`Q : ℝ → (TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ)` with operator derivative `Q'` at time `t`. -/
def HasTreeOpDerivAt (Q : ℝ → (TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ))
    (Q' : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ) (t : ℝ) : Prop :=
  ∀ (f : TreeSeries ℝ) (τ : BinaryTree Unit),
    HasDerivAt (fun s ↦ (Q s f).coeff τ) ((Q' f).coeff τ) t

/-- Linearised coagulation flow system for `(p, Q, g)`: `p(0) = •`, `Q(0) = id`, `∂_t p = 0`,
`∂_t Q = -B̂_p`, and `p(t) = Q(t)(g(t))` for all `t : ℝ`. -/
def SatisfiesLinearisedFlow (p : ℝ → TreeSeries ℝ)
    (Q : ℝ → (TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ)) (g : ℝ → TreeSeries ℝ) : Prop :=
  p 0 = basisTree ℝ bullet ∧
    Q 0 = LinearMap.id ∧
    (∀ t : ℝ, HasTreeSeriesDerivAt p 0 t) ∧
    (∀ t : ℝ, HasTreeOpDerivAt Q (-gradedBuddingOp (p t)) t) ∧
    (∀ t : ℝ, p t = Q t (g t))

/-- The operator family `t ↦ id - t B̂_∨` has time derivative `-B̂_∨` everywhere on `ℝ`. -/
theorem hasTreeOpDerivAt_oneSubGradedBranch (t : ℝ) :
    HasTreeOpDerivAt oneSubGradedBranch (-gradedBranchOp) t := by
  intro f τ
  change HasDerivAt (fun s ↦ f.coeff τ - s * (gradedBranchOp f).coeff τ)
    (-(gradedBranchOp f).coeff τ) t
  have hd := (hasDerivAt_const t (f.coeff τ)).sub
    ((hasDerivAt_id' t).mul_const ((gradedBranchOp f).coeff τ))
  rw [one_mul, zero_sub] at hd; exact hd

/-- Existence of the linearised flow: the constant tree state `p(t) = •`, linear operator flow
`Q(t) = id - t B̂_∨`, and exponential tree series `g(t) = smoluchowskiTreeSol t` satisfy
`SatisfiesLinearisedFlow`. -/
theorem satisfiesLinearisedFlow_canonical :
    SatisfiesLinearisedFlow (fun _ ↦ basisTree ℝ bullet) oneSubGradedBranch
      smoluchowskiTreeSol := by
  refine ⟨rfl, oneSubGradedBranch_zero, fun t τ ↦ hasDerivAt_const t _, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [gradedBuddingOp_bullet_eq_gradedBranchOp]; exact hasTreeOpDerivAt_oneSubGradedBranch t
  · rw [smoluchowskiTreeSol_eq_resolvent t, ← oneSubGradedBranchEquiv_apply,
      LinearEquiv.apply_symm_apply]

/-- Complete characterization of the linearised budding flow: `(p, Q, g)` satisfies
`SatisfiesLinearisedFlow p Q g` if and only if `p(t) = •`, `Q(t) = id - t B̂_∨`, and
`g(t) = smoluchowskiTreeSol t` for all `t : ℝ`. -/
theorem satisfiesLinearisedFlow_iff {p : ℝ → TreeSeries ℝ}
    {Q : ℝ → (TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ)} {g : ℝ → TreeSeries ℝ} :
    SatisfiesLinearisedFlow p Q g ↔
      (∀ t : ℝ, p t = basisTree ℝ bullet) ∧
        (∀ t : ℝ, Q t = oneSubGradedBranch t) ∧
        (∀ t : ℝ, g t = smoluchowskiTreeSol t) := by
  refine ⟨?_, fun ⟨hp, hQ, hg⟩ ↦ ?_⟩
  · rintro ⟨hp0, hQ0, hp', hQ', hpQg⟩
    have hp : ∀ t : ℝ, p t = basisTree ℝ bullet := fun t ↦ by
      ext τ
      have hconst := is_const_of_deriv_eq_zero
        (fun s ↦ (hp' s τ).differentiableAt) (fun s ↦ (hp' s τ).deriv) t 0
      rw [hconst, hp0]
    have hQ : ∀ t : ℝ, Q t = oneSubGradedBranch t := fun t ↦ by
      ext f τ
      let d : ℝ → ℝ := fun s ↦ (Q s f).coeff τ - (oneSubGradedBranch s f).coeff τ
      have hd : ∀ s : ℝ, HasDerivAt d 0 s := fun s ↦ by
        have hQs := hQ' s f τ
        rw [hp s, gradedBuddingOp_bullet_eq_gradedBranchOp] at hQs
        have hsub := hQs.sub (hasTreeOpDerivAt_oneSubGradedBranch s f τ)
        rwa [sub_self] at hsub
      have hconst := is_const_of_deriv_eq_zero
        (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
      have hd0 : d 0 = 0 := by dsimp only [d]; rw [hQ0, oneSubGradedBranch_zero, sub_self]
      exact sub_eq_zero.mp (hconst.trans hd0)
    have hg : ∀ t : ℝ, g t = smoluchowskiTreeSol t := fun t ↦ by
      have heq := hpQg t
      rw [hp t, hQ t, ← oneSubGradedBranchEquiv_apply] at heq
      have hsymm := congrArg (oneSubGradedBranchEquiv t).symm heq
      rw [LinearEquiv.symm_apply_apply] at hsymm; rw [← hsymm, smoluchowskiTreeSol_eq_resolvent]
    exact ⟨hp, hQ, hg⟩
  · rw [funext hp, funext hQ, funext hg]; exact satisfiesLinearisedFlow_canonical

end Papers.arxiv_2307_00029
