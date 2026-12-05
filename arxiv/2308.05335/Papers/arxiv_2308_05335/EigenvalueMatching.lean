module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, Alessandro Borghi,
   "Match-based solution of general parametric eigenvalue problems", arXiv:2308.05335,
   https://arxiv.org/abs/2308.05335, DOI: https://doi.org/10.1016/j.jcp.2024.113384. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Optimization.BipartiteAssignment
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic

/-!
# Parametric Eigenvalue Exactness and Balanced Matching

Formalization of the exactness assumption and balanced eigenvalue matching strategy from Davide
Pradovera and Alessandro Borghi, *"Match-based solution of general parametric eigenvalue problems"*
(`arXiv:2308.05335`, `ex_article.tex`).

All definitions and theorems are established in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Exactness**: `Papers.arxiv_2308_05335.IsExactEigenvalueSample`,
  `Papers.arxiv_2308_05335.mem_range_of_isExactEigenvalueSample`,
  `Papers.arxiv_2308_05335.mem_range_of_isExactEigenvalueSample_of_analyticAt`.
- **Balanced matching**: `Papers.arxiv_2308_05335.eigenvalueCost`,
  `Papers.arxiv_2308_05335.matrixPairLoss`, `Papers.arxiv_2308_05335.balancedPairLoss`,
  `Papers.arxiv_2308_05335.IsOptimalPairMatch`,
  `Papers.arxiv_2308_05335.isOptimalPairMatch_iff_isMinWeightMatching`,
  `Papers.arxiv_2308_05335.exists_isOptimalPairMatch`,
  `Papers.arxiv_2308_05335.minBalancedLoss`,
  `Papers.arxiv_2308_05335.minBalancedLoss_eq_zero_iff_multiset`.
- **Affine & eigenvector matching**: `Papers.arxiv_2308_05335.affineMatchedCurve`,
  `Papers.arxiv_2308_05335.unique_affine_line_interpolant`,
  `Papers.arxiv_2308_05335.eigenvectorPairLoss`,
  `Papers.arxiv_2308_05335.eigenvectorPairLoss_phase_invariant`,
  `Papers.arxiv_2308_05335.eigenvectorPairLoss_separates_orthogonal_crossing`.

## Source correspondence

Corresponds to `ex_article.tex`:
- `\label{as:exactness}`: `IsExactEigenvalueSample`, `mem_range_of_isExactEigenvalueSample`,
  `mem_range_of_isExactEigenvalueSample_of_analyticAt`.
- `\label{sec:2:1}`, `\label{eq:lossfunction}`:
  `eigenvalueCost`, `matrixPairLoss`, `balancedPairLoss`, `matrixPairLoss_eq_matchingWeight`,
  `matrixPairLoss_mul_right`, `IsOptimalPairMatch`, `isOptimalPairMatch_iff_isMinWeightMatching`,
  `exists_isOptimalPairMatch`, `minBalancedLoss`, `minBalancedLoss_symm`,
  `minBalancedLoss_triangle`, `minBalancedLoss_eq_zero_iff_multiset`, `affineMatchedCurve`,
  `unique_affine_line_interpolant`.
- `\label{rem:vectors}`: `eigenvectorPairLoss`, `eigenvectorPairLoss_phase_invariant`,
  `eigenvectorPairLoss_separates_orthogonal_crossing`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_05335

/-! ### Exactness and multiplicity sampling -/

/-- A tuple `lam : Fin N → ℂ` is an exact eigenvalue sample of `detF` on `D` if every entry is a
root in `D` and every root `z ∈ D` appears with multiplicity `analyticOrderNatAt detF z`. -/
def IsExactEigenvalueSample (detF : ℂ → ℂ) (D : Set ℂ) {N : ℕ} (lam : Fin N → ℂ) : Prop :=
  (∀ i, lam i ∈ D ∧ detF (lam i) = 0) ∧
    (∀ z ∈ D, detF z = 0 →
      (Finset.univ.filter (fun i ↦ lam i = z)).card = analyticOrderNatAt detF z)

lemma isExactEigenvalueSample_def (detF : ℂ → ℂ) (D : Set ℂ) {N : ℕ} (lam : Fin N → ℂ) :
    IsExactEigenvalueSample detF D lam ↔ (∀ i, lam i ∈ D ∧ detF (lam i) = 0) ∧
      (∀ z ∈ D, detF z = 0 →
        (Finset.univ.filter (fun i ↦ lam i = z)).card = analyticOrderNatAt detF z) := Iff.rfl

@[simp, grind =]
lemma isExactEigenvalueSample_iff (detF : ℂ → ℂ) (D : Set ℂ) {N : ℕ} (lam : Fin N → ℂ) :
    IsExactEigenvalueSample detF D lam ↔ (∀ i, lam i ∈ D ∧ detF (lam i) = 0) ∧
      (∀ z ∈ D, detF z = 0 →
        (Finset.univ.filter (fun i ↦ lam i = z)).card = analyticOrderNatAt detF z) := Iff.rfl

/-- Exact eigenvalue sampling is invariant under permuting sample indices. -/
lemma isExactEigenvalueSample_perm {detF : ℂ → ℂ} {D : Set ℂ} {N : ℕ}
    {lam : Fin N → ℂ} (σ : Equiv.Perm (Fin N)) :
    IsExactEigenvalueSample detF D (lam ∘ σ) ↔ IsExactEigenvalueSample detF D lam := by
  simp only [isExactEigenvalueSample_iff]
  refine and_congr ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩ ?_
  refine forall_congr' fun z ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hcard : (Finset.univ.filter (fun i ↦ (lam ∘ σ) i = z)).card =
      (Finset.univ.filter (fun i ↦ lam i = z)).card :=
    Finset.card_bij (fun i _ ↦ σ i) (fun _ hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ σ.injective h) (fun j hj ↦ ⟨σ.symm j, by simpa using hj, by simp⟩)
  rw [hcard]

/-- When every root `z ∈ D` of `detF` has nonzero finite vanishing order, every root in `D`
appears in `Set.range lam`. -/
theorem mem_range_of_isExactEigenvalueSample {detF : ℂ → ℂ} {D : Set ℂ} {N : ℕ}
    {lam : Fin N → ℂ} (h : IsExactEigenvalueSample detF D lam)
    (hord : ∀ z ∈ D, detF z = 0 → analyticOrderNatAt detF z ≠ 0)
    {z : ℂ} (hzD : z ∈ D) (hz : detF z = 0) : z ∈ Set.range lam := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp
    (by rw [h.2 z hzD hz]; exact Nat.pos_of_ne_zero (hord z hzD hz))
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- If `detF` is analytic at a root `z ∈ D` with finite vanishing order, then `z ∈ Set.range lam`
for any exact eigenvalue sample `lam`. -/
theorem mem_range_of_isExactEigenvalueSample_of_analyticAt {detF : ℂ → ℂ} {D : Set ℂ} {N : ℕ}
    {lam : Fin N → ℂ} (h : IsExactEigenvalueSample detF D lam) {z : ℂ} (hzD : z ∈ D)
    (hana : AnalyticAt ℂ detF z) (hne : analyticOrderAt detF z ≠ ⊤) (hz : detF z = 0) :
    z ∈ Set.range lam := by
  have hord : analyticOrderNatAt detF z ≠ 0 := fun h0 ↦ by
    have htop := Nat.cast_analyticOrderNatAt hne
    rw [h0, Nat.cast_zero] at htop; exact hana.analyticOrderAt_ne_zero.mpr hz htop.symm
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [h.2 z hzD hz]; exact Nat.pos_of_ne_zero hord)
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-! ### Cost matrix, balanced pair loss, and bipartite assignment bridge -/

/-- Entrywise distance cost `‖lam₁ i - lam₂ k‖` between sampled eigenvalues. -/
def eigenvalueCost {N₁ N₂ : ℕ} (lam₁ : Fin N₁ → ℂ) (lam₂ : Fin N₂ → ℂ)
    (i : Fin N₁) (k : Fin N₂) : ℝ := ‖lam₁ i - lam₂ k‖

lemma eigenvalueCost_def {N₁ N₂ : ℕ} (lam₁ : Fin N₁ → ℂ) (lam₂ : Fin N₂ → ℂ)
    (i : Fin N₁) (k : Fin N₂) : eigenvalueCost lam₁ lam₂ i k = ‖lam₁ i - lam₂ k‖ := rfl

@[simp, grind =]
lemma eigenvalueCost_apply {N₁ N₂ : ℕ} (lam₁ : Fin N₁ → ℂ) (lam₂ : Fin N₂ → ℂ)
    (i : Fin N₁) (k : Fin N₂) : eigenvalueCost lam₁ lam₂ i k = ‖lam₁ i - lam₂ k‖ := rfl

lemma eigenvalueCost_nonneg {N₁ N₂ : ℕ} (lam₁ : Fin N₁ → ℂ) (lam₂ : Fin N₂ → ℂ)
    (i : Fin N₁) (k : Fin N₂) : 0 ≤ eigenvalueCost lam₁ lam₂ i k := norm_nonneg _

lemma eigenvalueCost_symm {N₁ N₂ : ℕ} (lam₁ : Fin N₁ → ℂ) (lam₂ : Fin N₂ → ℂ)
    (i : Fin N₁) (k : Fin N₂) :
    eigenvalueCost lam₁ lam₂ i k = eigenvalueCost lam₂ lam₁ k i := by simp [norm_sub_rev]

/-- Total cost `∑ i, C (σ i) (τ i)` for pairing permutations `σ` and `τ`. -/
def matrixPairLoss {N : ℕ} (C : Fin N → Fin N → ℝ) (σ τ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, C (σ i) (τ i)

lemma matrixPairLoss_def {N : ℕ} (C : Fin N → Fin N → ℝ) (σ τ : Equiv.Perm (Fin N)) :
    matrixPairLoss C σ τ = ∑ i : Fin N, C (σ i) (τ i) := rfl

@[simp, grind =]
lemma matrixPairLoss_apply {N : ℕ} (C : Fin N → Fin N → ℝ) (σ τ : Equiv.Perm (Fin N)) :
    matrixPairLoss C σ τ = ∑ i : Fin N, C (σ i) (τ i) := rfl

/-- Total balanced matching loss `∑ i, ‖lam₁ (σ i) - lam₂ (τ i)‖`. -/
def balancedPairLoss {N : ℕ} (lam₁ lam₂ : Fin N → ℂ) (σ τ : Equiv.Perm (Fin N)) : ℝ :=
  matrixPairLoss (eigenvalueCost lam₁ lam₂) σ τ

lemma balancedPairLoss_def {N : ℕ} (lam₁ lam₂ : Fin N → ℂ) (σ τ : Equiv.Perm (Fin N)) :
    balancedPairLoss lam₁ lam₂ σ τ = matrixPairLoss (eigenvalueCost lam₁ lam₂) σ τ := rfl

@[simp, grind =]
lemma balancedPairLoss_apply {N : ℕ} (lam₁ lam₂ : Fin N → ℂ) (σ τ : Equiv.Perm (Fin N)) :
    balancedPairLoss lam₁ lam₂ σ τ = ∑ i : Fin N, ‖lam₁ (σ i) - lam₂ (τ i)‖ := rfl

/-- Bridge from two-permutation pair loss to `BipartiteAssignment.matchingWeight`. -/
theorem matrixPairLoss_eq_matchingWeight {N : ℕ} (C : Fin N → Fin N → ℝ)
    (σ τ : Equiv.Perm (Fin N)) :
    matrixPairLoss C σ τ = BipartiteAssignment.matchingWeight C (σ.symm.trans τ) := by
  rw [matrixPairLoss_def, BipartiteAssignment.matchingWeight_def]
  exact (Finset.sum_congr rfl fun _ _ ↦ by simp).trans
    (Equiv.sum_comp σ fun j ↦ C j ((σ.symm.trans τ) j))

/-- Right-reindexing invariance of `matrixPairLoss`. -/
theorem matrixPairLoss_mul_right {N : ℕ} (C : Fin N → Fin N → ℝ) (σ τ ρ : Equiv.Perm (Fin N)) :
    matrixPairLoss C (σ * ρ) (τ * ρ) = matrixPairLoss C σ τ := by
  simp only [matrixPairLoss_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  exact Equiv.sum_comp ρ fun i ↦ C (σ i) (τ i)

/-- Left-`Equiv.trans` form of right-reindexing invariance (`ρ.trans σ = σ * ρ`). -/
theorem matrixPairLoss_trans_left {N : ℕ} (C : Fin N → Fin N → ℝ) (σ τ ρ : Equiv.Perm (Fin N)) :
    matrixPairLoss C (ρ.trans σ) (ρ.trans τ) = matrixPairLoss C σ τ :=
  matrixPairLoss_mul_right C σ τ ρ

/-- Symmetry of `balancedPairLoss` under swapping eigenvalue samples and permutations. -/
theorem balancedPairLoss_symm {N : ℕ} (lam₁ lam₂ : Fin N → ℂ) (σ τ : Equiv.Perm (Fin N)) :
    balancedPairLoss lam₁ lam₂ σ τ = balancedPairLoss lam₂ lam₁ τ σ := by simp [norm_sub_rev]

/-- A pair `(σ, τ)` is optimal for `C` if it minimizes `matrixPairLoss C`. -/
def IsOptimalPairMatch {N : ℕ} (C : Fin N → Fin N → ℝ) (σ τ : Equiv.Perm (Fin N)) : Prop :=
  ∀ σ' τ' : Equiv.Perm (Fin N), matrixPairLoss C σ τ ≤ matrixPairLoss C σ' τ'

lemma isOptimalPairMatch_def {N : ℕ} (C : Fin N → Fin N → ℝ) (σ τ : Equiv.Perm (Fin N)) :
    IsOptimalPairMatch C σ τ ↔
      ∀ σ' τ' : Equiv.Perm (Fin N), matrixPairLoss C σ τ ≤ matrixPairLoss C σ' τ' := Iff.rfl

@[simp, grind =]
lemma isOptimalPairMatch_iff {N : ℕ} (C : Fin N → Fin N → ℝ) (σ τ : Equiv.Perm (Fin N)) :
    IsOptimalPairMatch C σ τ ↔
      ∀ σ' τ' : Equiv.Perm (Fin N), matrixPairLoss C σ τ ≤ matrixPairLoss C σ' τ' := Iff.rfl

/-- Equivalence between `IsOptimalPairMatch` and `BipartiteAssignment.IsMinWeightMatching`. -/
theorem isOptimalPairMatch_iff_isMinWeightMatching {N : ℕ} (C : Fin N → Fin N → ℝ)
    (σ τ : Equiv.Perm (Fin N)) :
    IsOptimalPairMatch C σ τ ↔
      BipartiteAssignment.IsMinWeightMatching (fun _ _ ↦ True) C (σ.symm.trans τ) := by
  rw [isOptimalPairMatch_iff, BipartiteAssignment.isMinWeightMatching_iff]
  refine ⟨fun h ↦ ⟨fun _ ↦ trivial, fun m' _ ↦ ?_⟩, fun ⟨_, hmin⟩ σ' τ' ↦ ?_⟩
  · rw [← matrixPairLoss_eq_matchingWeight C σ τ]
    have hm' : BipartiteAssignment.matchingWeight C m' =
        matrixPairLoss C (Equiv.refl (Fin N)) m' := by rw [matrixPairLoss_eq_matchingWeight]; simp
    rw [hm']; exact h (Equiv.refl (Fin N)) m'
  · rw [matrixPairLoss_eq_matchingWeight C σ τ, matrixPairLoss_eq_matchingWeight C σ' τ']
    exact hmin (σ'.symm.trans τ') (fun _ ↦ trivial)

/-- Unconditional attainment of an optimal pair match for any real `N × N` cost matrix. -/
theorem exists_isOptimalPairMatch {N : ℕ} (C : Fin N → Fin N → ℝ) :
    ∃ σ τ : Equiv.Perm (Fin N), IsOptimalPairMatch C σ τ := by
  obtain ⟨m, hm⟩ := BipartiteAssignment.exists_isMinWeightMatching_of_exists
    (R := fun _ _ : Fin N ↦ True) C ⟨Equiv.refl (Fin N), fun _ ↦ trivial⟩
  exact ⟨Equiv.refl (Fin N), m,
    (isOptimalPairMatch_iff_isMinWeightMatching C _ m).mpr (by simpa using hm)⟩

/-- Optimal balanced matching distance between two `N`-tuples of eigenvalues. -/
def minBalancedLoss {N : ℕ} (lam₁ lam₂ : Fin N → ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun τ : Equiv.Perm (Fin N) ↦ balancedPairLoss lam₁ lam₂ 1 τ)

lemma minBalancedLoss_def {N : ℕ} (lam₁ lam₂ : Fin N → ℂ) :
    minBalancedLoss lam₁ lam₂ = Finset.univ.inf' Finset.univ_nonempty
      (fun τ : Equiv.Perm (Fin N) ↦ balancedPairLoss lam₁ lam₂ 1 τ) := rfl

lemma minBalancedLoss_le {N : ℕ} (lam₁ lam₂ : Fin N → ℂ) (σ τ : Equiv.Perm (Fin N)) :
    minBalancedLoss lam₁ lam₂ ≤ balancedPairLoss lam₁ lam₂ σ τ := by
  have hrew : balancedPairLoss lam₁ lam₂ σ τ = balancedPairLoss lam₁ lam₂ 1 (σ.symm.trans τ) := by
    simpa [balancedPairLoss_def, Equiv.Perm.mul_def] using
      (matrixPairLoss_mul_right (eigenvalueCost lam₁ lam₂) σ τ σ⁻¹).symm
  rw [minBalancedLoss_def, hrew]; exact Finset.inf'_le _ (Finset.mem_univ _)

/-- Existence of an optimal balanced pair match achieving `minBalancedLoss`. -/
theorem exists_isOptimalPairMatch_balanced {N : ℕ} (lam₁ lam₂ : Fin N → ℂ) :
    ∃ σ τ : Equiv.Perm (Fin N), IsOptimalPairMatch (eigenvalueCost lam₁ lam₂) σ τ ∧
      balancedPairLoss lam₁ lam₂ σ τ = minBalancedLoss lam₁ lam₂ := by
  obtain ⟨τ, -, hτ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun τ : Equiv.Perm (Fin N) ↦ balancedPairLoss lam₁ lam₂ 1 τ)
  exact ⟨1, τ, fun σ' τ' ↦
    le_trans (by rw [← balancedPairLoss_def, ← hτ]; rfl) (minBalancedLoss_le lam₁ lam₂ σ' τ'),
    hτ.symm⟩

/-- `(σ, τ)` is optimal for `eigenvalueCost lam₁ lam₂` iff its loss equals `minBalancedLoss`. -/
theorem isOptimalPairMatch_balanced_iff_eq {N : ℕ} (lam₁ lam₂ : Fin N → ℂ)
    (σ τ : Equiv.Perm (Fin N)) :
    IsOptimalPairMatch (eigenvalueCost lam₁ lam₂) σ τ ↔
      balancedPairLoss lam₁ lam₂ σ τ = minBalancedLoss lam₁ lam₂ := by
  refine ⟨fun h ↦ le_antisymm ?_ (minBalancedLoss_le lam₁ lam₂ σ τ), fun h σ' τ' ↦ ?_⟩
  · obtain ⟨σ₀, τ₀, _, h₀⟩ := exists_isOptimalPairMatch_balanced lam₁ lam₂
    simpa [← h₀] using h σ₀ τ₀
  · rw [← balancedPairLoss_def, h]; exact minBalancedLoss_le lam₁ lam₂ σ' τ'

theorem minBalancedLoss_nonneg {N : ℕ} (lam₁ lam₂ : Fin N → ℂ) : 0 ≤ minBalancedLoss lam₁ lam₂ := by
  obtain ⟨_, _, _, h⟩ := exists_isOptimalPairMatch_balanced lam₁ lam₂
  rw [← h, balancedPairLoss_apply]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =]
theorem minBalancedLoss_self {N : ℕ} (lam : Fin N → ℂ) : minBalancedLoss lam lam = 0 :=
  le_antisymm (by simpa [balancedPairLoss_apply] using minBalancedLoss_le lam lam 1 1)
    (minBalancedLoss_nonneg lam lam)

/-- Symmetry of the optimal balanced eigenvalue distance. -/
theorem minBalancedLoss_symm {N : ℕ} (lam₁ lam₂ : Fin N → ℂ) :
    minBalancedLoss lam₁ lam₂ = minBalancedLoss lam₂ lam₁ := by
  obtain ⟨σ₁, τ₁, _, h₁⟩ := exists_isOptimalPairMatch_balanced lam₁ lam₂
  obtain ⟨σ₂, τ₂, _, h₂⟩ := exists_isOptimalPairMatch_balanced lam₂ lam₁
  refine le_antisymm ?_ ?_
  · rw [← h₂, balancedPairLoss_symm]; exact minBalancedLoss_le lam₁ lam₂ τ₂ σ₂
  · rw [← h₁, balancedPairLoss_symm]; exact minBalancedLoss_le lam₂ lam₁ τ₁ σ₁

/-- Triangle inequality for the optimal balanced eigenvalue distance. -/
theorem minBalancedLoss_triangle {N : ℕ} (lam₁ lam₂ lam₃ : Fin N → ℂ) :
    minBalancedLoss lam₁ lam₃ ≤ minBalancedLoss lam₁ lam₂ + minBalancedLoss lam₂ lam₃ := by
  obtain ⟨σ₁, τ₁, _, h₁⟩ := exists_isOptimalPairMatch_balanced lam₁ lam₂
  obtain ⟨σ₂, τ₂, _, h₂⟩ := exists_isOptimalPairMatch_balanced lam₂ lam₃
  let ρ := σ₁.symm.trans τ₁; let η := σ₂.symm.trans τ₂
  have hrew {u v : Fin N → ℂ} {σ τ : Equiv.Perm (Fin N)}
      (heq : balancedPairLoss u v σ τ = minBalancedLoss u v) :
      balancedPairLoss u v 1 (σ.symm.trans τ) = minBalancedLoss u v := by
    rw [← heq]; simpa [balancedPairLoss_def, Equiv.Perm.mul_def] using
      matrixPairLoss_mul_right (eigenvalueCost u v) σ τ σ⁻¹
  calc minBalancedLoss lam₁ lam₃
      ≤ balancedPairLoss lam₁ lam₃ 1 (ρ.trans η) := minBalancedLoss_le lam₁ lam₃ 1 (ρ.trans η)
    _ ≤ balancedPairLoss lam₁ lam₂ 1 ρ + balancedPairLoss lam₂ lam₃ 1 η := by
        simp only [balancedPairLoss_apply, Equiv.Perm.coe_one, id_eq, Equiv.trans_apply]
        rw [← Equiv.sum_comp ρ fun j ↦ ‖lam₂ j - lam₃ (η j)‖, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by
          simpa [dist_eq_norm] using dist_triangle (lam₁ i) (lam₂ (ρ i)) (lam₃ (η (ρ i)))
    _ = minBalancedLoss lam₁ lam₂ + minBalancedLoss lam₂ lam₃ := by rw [hrew h₁, hrew h₂]

/-- Zero optimal balanced loss holds iff the two tuples differ by a permutation. -/
theorem minBalancedLoss_eq_zero_iff_perm {N : ℕ} (lam₁ lam₂ : Fin N → ℂ) :
    minBalancedLoss lam₁ lam₂ = 0 ↔ ∃ τ : Equiv.Perm (Fin N), ∀ i, lam₁ i = lam₂ (τ i) := by
  refine ⟨fun h0 ↦ ?_, fun ⟨τ, hτ⟩ ↦ le_antisymm (le_trans (minBalancedLoss_le lam₁ lam₂ 1 τ)
      (by simp [balancedPairLoss_apply, hτ])) (minBalancedLoss_nonneg lam₁ lam₂)⟩
  obtain ⟨τ, -, hτ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun τ : Equiv.Perm (Fin N) ↦ balancedPairLoss lam₁ lam₂ 1 τ)
  rw [← minBalancedLoss_def, h0] at hτ
  have hsum : ∑ i : Fin N, ‖lam₁ i - lam₂ (τ i)‖ = 0 := by
    simpa [balancedPairLoss_apply] using hτ.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _] at hsum
  exact ⟨τ, fun i ↦ sub_eq_zero.mp (norm_eq_zero.mp (hsum i (Finset.mem_univ i)))⟩

private lemma exists_perm_of_list_perm {N : ℕ} {α : Type*} {f g : Fin N → α}
    (hperm : List.Perm (List.ofFn f) (List.ofFn g)) :
    ∃ τ : Equiv.Perm (Fin N), ∀ i, f i = g (τ i) := by
  classical
  have hcount (z : α) : Fintype.card {i : Fin N // f i = z} =
      Fintype.card {j : Fin N // g j = z} := by
    have hcard (u : Fin N → α) : Fintype.card {i : Fin N // u i = z} = (List.ofFn u).count z := by
      rw [Fintype.card_subtype]; simp
    rw [hcard f, hcard g, hperm.count_eq]
  let e := fun z ↦ Fintype.equivOfCardEq (hcount z)
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)),
    fun i ↦ ((e (f i) ⟨i, rfl⟩).2).symm⟩

/-- Zero optimal balanced loss characterizes equality of the eigenvalue multisets. -/
theorem minBalancedLoss_eq_zero_iff_multiset {N : ℕ} (lam₁ lam₂ : Fin N → ℂ) :
    minBalancedLoss lam₁ lam₂ = 0 ↔
      (List.ofFn lam₁ : Multiset ℂ) = (List.ofFn lam₂ : Multiset ℂ) := by
  rw [minBalancedLoss_eq_zero_iff_perm]
  refine ⟨?_, fun hmult ↦ exists_perm_of_list_perm (Multiset.coe_eq_coe.mp hmult)⟩
  rintro ⟨τ, hτ⟩; have hfun : lam₁ = lam₂ ∘ τ := funext hτ
  rw [hfun, Multiset.coe_eq_coe]; exact τ.ofFn_comp_perm lam₂

/-! ### Affine curve interpolation and eigenvector-augmented loss -/

/-- Straight-line interpolation between `lam₁ (σ i)` at `p₁` and `lam₂ (τ i)` at `p₂`. -/
def affineMatchedCurve {N : ℕ} (p₁ p₂ : ℝ) (lam₁ lam₂ : Fin N → ℂ)
    (σ τ : Equiv.Perm (Fin N)) (i : Fin N) (p : ℝ) : ℂ :=
  (((p₂ - p) / (p₂ - p₁) : ℝ) : ℂ) * lam₁ (σ i) +
    (((p - p₁) / (p₂ - p₁) : ℝ) : ℂ) * lam₂ (τ i)

lemma affineMatchedCurve_def {N : ℕ} (p₁ p₂ : ℝ) (lam₁ lam₂ : Fin N → ℂ)
    (σ τ : Equiv.Perm (Fin N)) (i : Fin N) (p : ℝ) : affineMatchedCurve p₁ p₂ lam₁ lam₂ σ τ i p =
    (((p₂ - p) / (p₂ - p₁) : ℝ) : ℂ) * lam₁ (σ i) +
      (((p - p₁) / (p₂ - p₁) : ℝ) : ℂ) * lam₂ (τ i) := rfl

@[simp, grind =]
lemma affineMatchedCurve_apply {N : ℕ} (p₁ p₂ : ℝ) (lam₁ lam₂ : Fin N → ℂ)
    (σ τ : Equiv.Perm (Fin N)) (i : Fin N) (p : ℝ) : affineMatchedCurve p₁ p₂ lam₁ lam₂ σ τ i p =
    (((p₂ - p) / (p₂ - p₁) : ℝ) : ℂ) * lam₁ (σ i) +
      (((p - p₁) / (p₂ - p₁) : ℝ) : ℂ) * lam₂ (τ i) := rfl

theorem affineMatchedCurve_at_left {N : ℕ} {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂)
    (lam₁ lam₂ : Fin N → ℂ) (σ τ : Equiv.Perm (Fin N)) (i : Fin N) :
    affineMatchedCurve p₁ p₂ lam₁ lam₂ σ τ i p₁ = lam₁ (σ i) := by
  simp [affineMatchedCurve_apply, div_self (sub_ne_zero.mpr hp.symm)]

theorem affineMatchedCurve_at_right {N : ℕ} {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂)
    (lam₁ lam₂ : Fin N → ℂ) (σ τ : Equiv.Perm (Fin N)) (i : Fin N) :
    affineMatchedCurve p₁ p₂ lam₁ lam₂ σ τ i p₂ = lam₂ (τ i) := by
  simp [affineMatchedCurve_apply, div_self (sub_ne_zero.mpr hp.symm)]

theorem affineMatchedCurve_symm_left {N : ℕ} {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂)
    (lam₁ lam₂ : Fin N → ℂ) (σ τ : Equiv.Perm (Fin N)) (j : Fin N) :
    affineMatchedCurve p₁ p₂ lam₁ lam₂ σ τ (σ.symm j) p₁ = lam₁ j := by
  simpa using affineMatchedCurve_at_left hp lam₁ lam₂ σ τ (σ.symm j)

theorem affineMatchedCurve_symm_right {N : ℕ} {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂)
    (lam₁ lam₂ : Fin N → ℂ) (σ τ : Equiv.Perm (Fin N)) (j : Fin N) :
    affineMatchedCurve p₁ p₂ lam₁ lam₂ σ τ (τ.symm j) p₂ = lam₂ j := by
  simpa using affineMatchedCurve_at_right hp lam₁ lam₂ σ τ (τ.symm j)

theorem affineMatchedCurve_mul_right {N : ℕ} (p₁ p₂ : ℝ) (lam₁ lam₂ : Fin N → ℂ)
    (σ τ ρ : Equiv.Perm (Fin N)) (i : Fin N) (p : ℝ) :
    affineMatchedCurve p₁ p₂ lam₁ lam₂ (σ * ρ) (τ * ρ) i p =
      affineMatchedCurve p₁ p₂ lam₁ lam₂ σ τ (ρ i) p := by simp

theorem affineMatchedCurve_continuous {N : ℕ} (p₁ p₂ : ℝ) (lam₁ lam₂ : Fin N → ℂ)
    (σ τ : Equiv.Perm (Fin N)) (i : Fin N) :
    Continuous (affineMatchedCurve p₁ p₂ lam₁ lam₂ σ τ i) := by
  unfold affineMatchedCurve; fun_prop

/-- Uniqueness of the straight line `p ↦ a + (p : ℂ) * b` interpolating `(p₁, z₁)` and `(p₂, z₂)`
when `p₁ ≠ p₂`. -/
theorem unique_affine_line_interpolant {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂) (a b z₁ z₂ : ℂ)
    (h₁ : a + (p₁ : ℂ) * b = z₁) (h₂ : a + (p₂ : ℂ) * b = z₂) (p : ℝ) :
    a + (p : ℂ) * b =
      (((p₂ - p) / (p₂ - p₁) : ℝ) : ℂ) * z₁ + (((p - p₁) / (p₂ - p₁) : ℝ) : ℂ) * z₂ := by
  have hne : (p₂ : ℂ) - (p₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.symm)
  rw [← h₁, ← h₂]; push_cast; field_simp; ring

/-- Any affine function matching `lam₁ (σ i)` at `p₁` and `lam₂ (τ i)` at `p₂` coincides with
`affineMatchedCurve p₁ p₂ lam₁ lam₂ σ τ i`. -/
theorem affineMatchedCurve_unique {N : ℕ} {p₁ p₂ : ℝ} (hp : p₁ ≠ p₂)
    (lam₁ lam₂ : Fin N → ℂ) (σ τ : Equiv.Perm (Fin N)) (i : Fin N) (a b : ℂ)
    (h₁ : a + (p₁ : ℂ) * b = lam₁ (σ i)) (h₂ : a + (p₂ : ℂ) * b = lam₂ (τ i)) (p : ℝ) :
    a + (p : ℂ) * b = affineMatchedCurve p₁ p₂ lam₁ lam₂ σ τ i p :=
  unique_affine_line_interpolant hp a b (lam₁ (σ i)) (lam₂ (τ i)) h₁ h₂ p

/-- Eigenvector-augmented matching loss incorporating Hermitian inner products weighted by `γ`. -/
def eigenvectorPairLoss {N n : ℕ} (lam₁ lam₂ : Fin N → ℂ)
    (x₁ x₂ : Fin N → Fin n → ℂ) (γ : ℝ) (σ τ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, (‖lam₁ (σ i) - lam₂ (τ i)‖ - γ * ‖dotProduct (star (x₁ (σ i))) (x₂ (τ i))‖)

lemma eigenvectorPairLoss_def {N n : ℕ} (lam₁ lam₂ : Fin N → ℂ)
    (x₁ x₂ : Fin N → Fin n → ℂ) (γ : ℝ) (σ τ : Equiv.Perm (Fin N)) :
    eigenvectorPairLoss lam₁ lam₂ x₁ x₂ γ σ τ = ∑ i : Fin N,
      (‖lam₁ (σ i) - lam₂ (τ i)‖ - γ * ‖dotProduct (star (x₁ (σ i))) (x₂ (τ i))‖) := rfl

@[simp, grind =]
lemma eigenvectorPairLoss_apply {N n : ℕ} (lam₁ lam₂ : Fin N → ℂ)
    (x₁ x₂ : Fin N → Fin n → ℂ) (γ : ℝ) (σ τ : Equiv.Perm (Fin N)) :
    eigenvectorPairLoss lam₁ lam₂ x₁ x₂ γ σ τ = ∑ i : Fin N,
      (‖lam₁ (σ i) - lam₂ (τ i)‖ - γ * ‖dotProduct (star (x₁ (σ i))) (x₂ (τ i))‖) := rfl

/-- Phase invariance of `eigenvectorPairLoss` under unit-modulus eigenvector rescalings. -/
theorem eigenvectorPairLoss_phase_invariant {N n : ℕ} (lam₁ lam₂ : Fin N → ℂ)
    (x₁ x₂ : Fin N → Fin n → ℂ) (θ₁ θ₂ : Fin N → ℂ)
    (hθ₁ : ∀ i, ‖θ₁ i‖ = 1) (hθ₂ : ∀ i, ‖θ₂ i‖ = 1) (γ : ℝ) (σ τ : Equiv.Perm (Fin N)) :
    eigenvectorPairLoss lam₁ lam₂ (fun i ↦ θ₁ i • x₁ i) (fun i ↦ θ₂ i • x₂ i) γ σ τ =
      eigenvectorPairLoss lam₁ lam₂ x₁ x₂ γ σ τ := by
  simp only [eigenvectorPairLoss_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdot : dotProduct (star (θ₁ (σ i) • x₁ (σ i))) (θ₂ (τ i) • x₂ (τ i)) =
      star (θ₁ (σ i)) * θ₂ (τ i) * dotProduct (star (x₁ (σ i))) (x₂ (τ i)) := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot, norm_mul, norm_mul, norm_star, hθ₁ (σ i), hθ₂ (τ i), one_mul, one_mul]

/-- Orthogonal eigenvalue crossing on `Fin 2`: `balancedPairLoss` ties at `4` between the smooth
crossing match `(1, 1)` and the kinked match `(1, Equiv.swap 0 1)`, whereas for every `γ > 0`,
`eigenvectorPairLoss` strictly favors `(1, 1)`. -/
theorem eigenvectorPairLoss_separates_orthogonal_crossing :
    let lam₁ : Fin 2 → ℂ := ![0, 1]
    let lam₂ : Fin 2 → ℂ := ![3, 2]
    let x : Fin 2 → Fin 2 → ℂ := fun i j ↦ if i = j then 1 else 0
    (∀ i, dotProduct (star (x i)) (x i) = 1) ∧ balancedPairLoss lam₁ lam₂ 1 1 = 4 ∧
      balancedPairLoss lam₁ lam₂ 1 (Equiv.swap 0 1) = 4 ∧
      ∀ γ : ℝ, 0 < γ → eigenvectorPairLoss lam₁ lam₂ x x γ 1 1 <
        eigenvectorPairLoss lam₁ lam₂ x x γ 1 (Equiv.swap 0 1) := by
  intro lam₁ lam₂ x
  have hunit : ∀ i, dotProduct (star (x i)) (x i) = 1 := fun i ↦ by
    fin_cases i <;> simp [x, dotProduct]
  have hbal_id : balancedPairLoss lam₁ lam₂ 1 1 = 4 := by
    simp only [balancedPairLoss_apply, Fin.sum_univ_two, Equiv.Perm.coe_one, id_eq,
      lam₁, lam₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [show (0 : ℂ) - 3 = ((-3 : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) - 2 = ((-1 : ℝ) : ℂ) by norm_num]
  have hbal_swap : balancedPairLoss lam₁ lam₂ 1 (Equiv.swap 0 1) = 4 := by
    simp only [balancedPairLoss_apply, Fin.sum_univ_two, Equiv.Perm.coe_one, id_eq,
      Equiv.swap_apply_left, Equiv.swap_apply_right, lam₁, lam₂,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [show (0 : ℂ) - 2 = ((-2 : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) - 3 = ((-2 : ℝ) : ℂ) by norm_num]
  refine ⟨hunit, hbal_id, hbal_swap, fun γ hγ ↦ ?_⟩
  have hev_id : eigenvectorPairLoss lam₁ lam₂ x x γ 1 1 = 4 - 2 * γ := by
    simp only [eigenvectorPairLoss_apply, Fin.sum_univ_two, Equiv.Perm.coe_one, id_eq,
      hunit 0, hunit 1, norm_one, mul_one]
    linarith [show ‖lam₁ 0 - lam₂ 0‖ + ‖lam₁ 1 - lam₂ 1‖ = 4 by
      simpa [balancedPairLoss_apply, Fin.sum_univ_two] using hbal_id]
  have hev_swap : eigenvectorPairLoss lam₁ lam₂ x x γ 1 (Equiv.swap 0 1) = 4 := by
    have h01 : dotProduct (star (x 0)) (x 1) = 0 := by simp [x, dotProduct]
    have h10 : dotProduct (star (x 1)) (x 0) = 0 := by simp [x, dotProduct]
    simp only [eigenvectorPairLoss_apply, Fin.sum_univ_two, Equiv.Perm.coe_one, id_eq,
      Equiv.swap_apply_left, Equiv.swap_apply_right, h01, h10, norm_zero, mul_zero, sub_zero]
    simpa [balancedPairLoss_apply, Fin.sum_univ_two] using hbal_swap
  linarith

end Papers.arxiv_2308_05335
