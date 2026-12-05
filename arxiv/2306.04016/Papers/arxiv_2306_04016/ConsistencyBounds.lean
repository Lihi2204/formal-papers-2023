module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyao Meng, Mengqi Lou, Jianyu Lin, Vince
   Lyzinski, Donniell E. Fishkind, "On seeded subgraph-to-subgraph matching: The ssSGM Algorithm
   and matchability information theory", arXiv:2306.04016 (v2),
   https://arxiv.org/abs/2306.04016v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04016.Defs
public import Papers.arxiv_2306_04016.BernoulliConcentration

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Per-Pair Discrepancy Bounds and Cardinality Inequalities for Consistency

This module formalizes the fixed-pair discrepancy decomposition and combinatorial cardinality
inequalities from Appendix A (`\label{appendixA}`, proof of Lemma 3 `\label{lemma:main}`,
lines 870–975) of Meng, Lou, Lin, Lyzinski, and Fishkind (`arXiv:2306.04016v2`), under standard
Lean axioms:

- **Bilinear matching trace & discrepancy `Y_{PQ}`**: `bilinearMatchingTrace A B P Q`
  (`tr(A * P * B * Qᵀ)`) and `discrepancyRV θ P Q ω`, decomposed as the difference of sums over
  `S_I \ (S ∪ S')` and `S_{PQ} \ (S ∪ S')`.
- **Cardinality bounds (`\label{eqn:four}`–`\label{eqn:ten}`)**: upper and
  lower bounds `β` and `γ` on `|S_I \ (S ∪ S')|` and `|S_{PQ} \ (S ∪ S')|` via AM-GM and concave
  quadratic endpoint interpolation, showing `0 < (1/2)(K - t_{PQ})(K - 6) ≤ β` and `γ ≤ 2 β` for
  `K ≥ 8`.

## Main declarations

- `Papers.arxiv_2306_04016.bilinearMatchingTrace`: bilinear trace objective `tr(A * P * B * Qᵀ)`.
- `Papers.arxiv_2306_04016.discrepancyRV`: discrepancy random variable `Y_{PQ}(ω)`.
- `Papers.arxiv_2306_04016.coreFixedCount`: count `t_{PQ}` of core indices fixed by both `P`
  and `Q`.
- `Papers.arxiv_2306_04016.discrepancyRV_eq_diff_sdiff`: decomposition `(eqn:sum)` of `Y_{PQ}`.
- `Papers.arxiv_2306_04016.card_setSI_sdiff_bounds`,
  `Papers.arxiv_2306_04016.card_setSPQ_sdiff_bounds`: cardinality bounds `(eqn:seven)` and
  `(eqn:eight)`.
- `Papers.arxiv_2306_04016.betaBound_ge_half_mul`,
  `Papers.arxiv_2306_04016.beta_pos_and_gamma_le_two_beta`: lower bound `(eqn:ten)`, positivity
  `β > 0`, and comparability `γ ≤ 2 β`.

## Source correspondence

- `ssSGM.tex`, Appendix A (`\label{appendixA}`, proof of Lemma 3
  `\label{lemma:main}`, Equations `(eqn:sum)`–`(eqn:gamma)`, lines 870–975).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2306_04016

/-! ### 1. Bilinear Trace Objective and Discrepancy Random Variable -/

section DiscrepancyDef

/-- The bilinear graph-matching trace objective `tr(A * P * B * Qᵀ)`. -/
@[expose] def bilinearMatchingTrace {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (P Q : Matrix α β ℝ) : ℝ :=
  Matrix.trace (A * P * B * Qᵀ)

/-- Definitional equality for `bilinearMatchingTrace`. -/
lemma bilinearMatchingTrace_def {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (P Q : Matrix α β ℝ) :
    bilinearMatchingTrace A B P Q = Matrix.trace (A * P * B * Qᵀ) := rfl

/-- When `P = Q = X`, `bilinearMatchingTrace A B X X` coincides with `matchingTraceObj A B X`. -/
theorem bilinearMatchingTrace_self {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (X : Matrix α β ℝ) :
    bilinearMatchingTrace A B X X = matchingTraceObj A B X := rfl

/-- The discrepancy random variable
`Y_{PQ}(ω) = tr(A(ω) I₀ B(ω) I₀ᵀ) - tr(A(ω) P B(ω) Qᵀ)` for zero-diagonal `±1`-adjacency
matrices of `(couplingGraphG θ ω, couplingGraphH θ ω)`. -/
@[expose] noncomputable def discrepancyRV (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) (ω : CouplingCoord θ → Bool) : ℝ :=
  let A := zeroDiagSignedAdjMatrix (couplingGraphG θ ω)
  let B := zeroDiagSignedAdjMatrix (couplingGraphH θ ω)
  let I₀ := canonicalCoreMatrix θ.m θ.n θ.K
  bilinearMatchingTrace A B I₀ I₀ - bilinearMatchingTrace A B P Q

/-- Definitional equality for `discrepancyRV`. -/
lemma discrepancyRV_def (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) (ω : CouplingCoord θ → Bool) :
    discrepancyRV θ P Q ω =
      bilinearMatchingTrace (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω))
        (canonicalCoreMatrix θ.m θ.n θ.K) (canonicalCoreMatrix θ.m θ.n θ.K) -
      bilinearMatchingTrace (zeroDiagSignedAdjMatrix (couplingGraphG θ ω))
        (zeroDiagSignedAdjMatrix (couplingGraphH θ ω)) P Q := rfl

/-- The subset `T_{PQ} = {i ∈ [K] : P_{ii} = 1 ∧ Q_{ii} = 1}` of core vertices fixed by both
`P` and `Q`. -/
@[expose] noncomputable def coreFixedSet (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) : Finset (Fin θ.K) := by
  classical
  exact Finset.univ.filter fun i : Fin θ.K ↦
    P (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_n i) = 1 ∧
      Q (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_n i) = 1

/-- Membership characterization for `coreFixedSet`. -/
@[simp]
theorem mem_coreFixedSet_iff (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) (i : Fin θ.K) :
    i ∈ coreFixedSet θ P Q ↔
      P (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_n i) = 1 ∧
        Q (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_n i) = 1 := by
  classical
  change i ∈ Finset.univ.filter _ ↔ _
  simp

/-- Cardinality `t_{PQ} = |T_{PQ}|` of core vertices fixed by both `P` and `Q`. -/
@[expose] noncomputable def coreFixedCount (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) : ℕ :=
  (coreFixedSet θ P Q).card

/-- Definitional equality for `coreFixedCount`. -/
lemma coreFixedCount_def (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) :
    coreFixedCount θ P Q = (coreFixedSet θ P Q).card := rfl

end DiscrepancyDef

/-! ### 2. Partial Permutation Bijection Extraction and Sum Decomposition -/

section DiscrepancyDecomposition

private lemma perm_row_unique {m n K : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : P ∈ partialPermMatrices m n K) {i : Fin m} {j₁ j₂ : Fin n}
    (h1 : P i j₁ = 1) (h2 : P i j₂ = 1) : j₁ = j₂ := by
  rcases mem_partialPermMatrices_iff.mp hP with ⟨h01, hrow, _, _⟩
  by_contra hne
  have hnonneg : ∀ j, 0 ≤ P i j := fun j ↦ (h01 i j).elim (fun h ↦ by rw [h]) (fun h ↦ by linarith)
  have hle : ∑ j ∈ ({j₁, j₂} : Finset (Fin n)), P i j ≤ ∑ j : Fin n, P i j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hnonneg j
  rw [Finset.sum_pair hne, h1, h2] at hle
  linarith [hrow i]

private lemma perm_col_unique {m n K : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : P ∈ partialPermMatrices m n K) {j : Fin n} {i₁ i₂ : Fin m}
    (h1 : P i₁ j = 1) (h2 : P i₂ j = 1) : i₁ = i₂ := by
  rcases mem_partialPermMatrices_iff.mp hP with ⟨h01, _, hcol, _⟩
  by_contra hne
  have hnonneg : ∀ i, 0 ≤ P i j := fun i ↦ (h01 i j).elim (fun h ↦ by rw [h]) (fun h ↦ by linarith)
  have hle : ∑ i ∈ ({i₁, i₂} : Finset (Fin m)), P i j ≤ ∑ i : Fin m, P i j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hnonneg i
  rw [Finset.sum_pair hne, h1, h2] at hle
  linarith [hcol j]

/-- Active row support `Ω_P = {i ∈ [m] : ∃ j ∈ [n], P_{ij} = 1}` of a partial permutation matrix
`P`. -/
noncomputable def permRowSet {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦ ∃ j : Fin n, P i j = 1

private noncomputable def permColSet {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin m, P i j = 1

/-- Membership characterization for `permRowSet`. -/
@[simp]
theorem mem_permRowSet_iff {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} :
    i ∈ permRowSet P ↔ ∃ j : Fin n, P i j = 1 := by
  classical
  change i ∈ Finset.univ.filter _ ↔ _
  simp

private lemma mem_permColSet_iff {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ} {j : Fin n} :
    j ∈ permColSet P ↔ ∃ i : Fin m, P i j = 1 := by
  classical
  change j ∈ Finset.univ.filter _ ↔ _
  simp

/-- The partial matching bijection `φ_P : Ω_P → [n]` mapping each active row `i ∈ permRowSet P`
to its unique column `j` with `P_{ij} = 1`. -/
noncomputable def permMap {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ)
    {i : Fin m} (hi : i ∈ permRowSet P) : Fin n :=
  Classical.choose (mem_permRowSet_iff.mp hi)

/-- Characterization of `permMap P hi = j` as `P i j = 1` for `P ∈ Π_{m,n,K}`. -/
theorem permMap_eq_iff {m n K : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : P ∈ partialPermMatrices m n K) {i : Fin m} (hi : i ∈ permRowSet P) (j : Fin n) :
    permMap P hi = j ↔ P i j = 1 := by
  have hex : ∃ j' : Fin n, P i j' = 1 := mem_permRowSet_iff.mp hi
  exact ⟨fun h ↦ h ▸ Classical.choose_spec hex,
    fun h1 ↦ perm_row_unique hP (Classical.choose_spec hex) h1⟩

private lemma permMap_mem_permColSet {m n K : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : P ∈ partialPermMatrices m n K) {i : Fin m} (hi : i ∈ permRowSet P) :
    permMap P hi ∈ permColSet P :=
  mem_permColSet_iff.mpr ⟨i, (permMap_eq_iff hP hi _).mp rfl⟩

/-- Injectivity of `permMap P` on `permRowSet P` for `P ∈ Π_{m,n,K}`. -/
theorem permMap_injOn {m n K : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : P ∈ partialPermMatrices m n K) :
    ∀ {i₁ : Fin m} (hi₁ : i₁ ∈ permRowSet P) {i₂ : Fin m} (hi₂ : i₂ ∈ permRowSet P),
      permMap P hi₁ = permMap P hi₂ → i₁ = i₂ := by
  intro i₁ hi₁ i₂ hi₂ heq
  have h1 : P i₁ (permMap P hi₁) = 1 := (permMap_eq_iff hP hi₁ _).mp rfl
  have h2 : P i₂ (permMap P hi₁) = 1 := heq ▸ (permMap_eq_iff hP hi₂ _).mp rfl
  exact perm_col_unique hP h1 h2

/-- Every partial permutation matrix `P ∈ Π_{m,n,K}` has `|permRowSet P| = K`. -/
theorem permRowSet_card {m n K : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : P ∈ partialPermMatrices m n K) : (permRowSet P).card = K := by
  classical
  rcases mem_partialPermMatrices_iff.mp hP with ⟨h01, _, _, hsum⟩
  have hrow_eq : ∀ i : Fin m, (∑ j : Fin n, P i j) = if i ∈ permRowSet P then 1 else 0 := by
    intro i
    by_cases hi : i ∈ permRowSet P
    · simp only [hi, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ := mem_permRowSet_iff.mp hi
      rw [Finset.sum_eq_single j₀]
      · exact hj₀
      · intro j _ hj
        exact (h01 i j).elim id fun h ↦ False.elim (hj (perm_row_unique hP h hj₀))
      · intro hm; exact False.elim (hm (Finset.mem_univ j₀))
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact (h01 i j).elim id fun h ↦ False.elim (hi (mem_permRowSet_iff.mpr ⟨j, h⟩))
  simp_rw [hrow_eq, ← Finset.sum_filter] at hsum
  simp only [Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
    nsmul_eq_mul, mul_one] at hsum
  exact Nat.cast_injective hsum

private lemma permColSet_card {m n K : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : P ∈ partialPermMatrices m n K) : (permColSet P).card = K := by
  have hbij : (permRowSet P).card = (permColSet P).card := by
    refine Finset.card_bij (fun i hi ↦ permMap P hi)
      (fun i hi ↦ permMap_mem_permColSet hP hi)
      (fun i₁ hi₁ i₂ hi₂ h ↦ permMap_injOn hP hi₁ hi₂ h)
      (fun j hj ↦ ?_)
    obtain ⟨i, hi⟩ := mem_permColSet_iff.mp hj
    have hiR : i ∈ permRowSet P := mem_permRowSet_iff.mpr ⟨j, hi⟩
    exact ⟨i, hiR, (permMap_eq_iff hP hiR j).mpr hi⟩
  rw [← hbij, permRowSet_card hP]

private lemma bilinearMatchingTrace_eq_sum_pairs {m n K : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hAsymm : A.IsSymm) (hAdiag : ∀ i, A i i = 0)
    {B : Matrix (Fin n) (Fin n) ℝ} (hBdiag : ∀ j, B j j = 0)
    {P Q : Matrix (Fin m) (Fin n) ℝ}
    (hP : P ∈ partialPermMatrices m n K) (hQ : Q ∈ partialPermMatrices m n K) :
    bilinearMatchingTrace A B P Q =
      ∑ p ∈ permRowSet P ×ˢ permRowSet Q,
        if hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q then
          if p.1 ≠ p.2 ∧ permMap P hp.1 ≠ permMap Q hp.2 then
            A p.1 p.2 * B (permMap P hp.1) (permMap Q hp.2)
          else 0
        else 0 := by
  classical
  rw [bilinearMatchingTrace_def]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  have hquad : ∀ i₁ i₂ : Fin m,
      (∑ k : Fin n, (∑ l : Fin n, (∑ r : Fin m, A i₁ r * P r l) * B l k) * Q i₂ k) =
        ∑ r : Fin m, ∑ l : Fin n, ∑ k : Fin n,
          A i₁ r * P r l * B l k * Q i₂ k := by
    intro i₁ i₂
    calc
      (∑ k : Fin n, (∑ l : Fin n, (∑ r : Fin m, A i₁ r * P r l) * B l k) * Q i₂ k)
        = ∑ k : Fin n, ∑ l : Fin n, ∑ r : Fin m, (A i₁ r * P r l) * B l k * Q i₂ k := by
            simp only [Finset.sum_mul]
      _ = ∑ l : Fin n, ∑ k : Fin n, ∑ r : Fin m, (A i₁ r * P r l) * B l k * Q i₂ k :=
            Finset.sum_comm
      _ = ∑ l : Fin n, ∑ r : Fin m, ∑ k : Fin n, (A i₁ r * P r l) * B l k * Q i₂ k :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin m, ∑ l : Fin n, ∑ k : Fin n, A i₁ r * P r l * B l k * Q i₂ k :=
            Finset.sum_comm
  have htrace_reorder :
      (∑ i : Fin m, ∑ k : Fin n, (∑ l : Fin n, (∑ r : Fin m, A i r * P r l) * B l k) * Q i k) =
        ∑ p : Fin m × Fin m, ∑ l : Fin n, ∑ k : Fin n,
          A p.2 p.1 * P p.1 l * B l k * Q p.2 k := by
    simp_rw [hquad]
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin m) (Fin m))]
    simp only [Fintype.sum_prod_type, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [htrace_reorder]
  have hterm : ∀ p : Fin m × Fin m,
      (∑ l : Fin n, ∑ k : Fin n, A p.2 p.1 * P p.1 l * B l k * Q p.2 k) =
        if hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q then
          if p.1 ≠ p.2 ∧ permMap P hp.1 ≠ permMap Q hp.2 then
            A p.1 p.2 * B (permMap P hp.1) (permMap Q hp.2)
          else 0
        else 0 := by
    intro p
    by_cases hp1 : p.1 ∈ permRowSet P
    · by_cases hp2 : p.2 ∈ permRowSet Q
      · have hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q := ⟨hp1, hp2⟩
        simp only [hp, and_self, ↓reduceDIte]
        have hP1 : P p.1 (permMap P hp1) = 1 := (permMap_eq_iff hP hp1 _).mp rfl
        have hQ1 : Q p.2 (permMap Q hp2) = 1 := (permMap_eq_iff hQ hp2 _).mp rfl
        rw [Finset.sum_eq_single (permMap P hp1)]
        · rw [Finset.sum_eq_single (permMap Q hp2)]
          · simp only [hP1, hQ1, mul_one]
            by_cases hne1 : p.1 = p.2
            · simp [hne1, hAdiag]
            · by_cases hne2 : permMap P hp1 = permMap Q hp2
              · simp [hne1, hne2, hBdiag]
              · have hcond : p.1 ≠ p.2 ∧ permMap P hp1 ≠ permMap Q hp2 := ⟨hne1, hne2⟩
                rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), hAsymm.apply p.2 p.1]
          · intro k _ hk
            have hQ0 : Q p.2 k = 0 :=
              ((mem_partialPermMatrices_iff.mp hQ).1 p.2 k).elim id fun h ↦
                False.elim (hk (perm_row_unique hQ h hQ1))
            simp [hQ0]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro l _ hl
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hP0 : P p.1 l = 0 :=
            ((mem_partialPermMatrices_iff.mp hP).1 p.1 l).elim id fun h ↦
              False.elim (hl (perm_row_unique hP h hP1))
          simp [hP0]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · have hQ0 : ∀ k : Fin n, Q p.2 k = 0 := fun k ↦
          ((mem_partialPermMatrices_iff.mp hQ).1 p.2 k).elim id fun h ↦
            False.elim (hp2 (mem_permRowSet_iff.mpr ⟨k, h⟩))
        have hzero : (∑ l : Fin n, ∑ k : Fin n, A p.2 p.1 * P p.1 l * B l k * Q p.2 k) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hQ0 k]
        rw [hzero]
        simp [hp2]
    · have hP0 : ∀ l : Fin n, P p.1 l = 0 := fun l ↦
        ((mem_partialPermMatrices_iff.mp hP).1 p.1 l).elim id fun h ↦
          False.elim (hp1 (mem_permRowSet_iff.mpr ⟨l, h⟩))
      have hzero : (∑ l : Fin n, ∑ k : Fin n, A p.2 p.1 * P p.1 l * B l k * Q p.2 k) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hP0 l]
      rw [hzero]
      simp [hp1]
  simp_rw [hterm]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp_not ↦ ?_
  rw [dite_eq_right_iff]
  intro hp
  exact False.elim (hp_not (Finset.mem_product.mpr hp))

/-- Ordered distinct core index pairs `S_I = {(i, j) ∈ [K] × [K] : i ≠ j}`. -/
noncomputable def setSI (θ : CorrelatedBernoulliParams) : Finset (Fin θ.m × Fin θ.m) := by
  classical
  exact Finset.univ.filter fun p : Fin θ.m × Fin θ.m ↦
    (p.1 : ℕ) < θ.K ∧ (p.2 : ℕ) < θ.K ∧ p.1 ≠ p.2

/-- Membership characterization for `setSI`. -/
@[simp]
theorem mem_setSI_iff {θ : CorrelatedBernoulliParams} {p : Fin θ.m × Fin θ.m} :
    p ∈ setSI θ ↔ (p.1 : ℕ) < θ.K ∧ (p.2 : ℕ) < θ.K ∧ p.1 ≠ p.2 := by
  classical
  change p ∈ Finset.univ.filter _ ↔ _
  simp

/-- Permuted distinct index pairs `S_{PQ} = {(i, j) ∈ Ω_P × Ω_Q : i ≠ j ∧ φ_P(i) ≠ φ_Q(j)}`. -/
noncomputable def setSPQ {θ : CorrelatedBernoulliParams}
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) : Finset (Fin θ.m × Fin θ.m) := by
  classical
  exact (permRowSet P ×ˢ permRowSet Q).filter fun p : Fin θ.m × Fin θ.m ↦
    p.1 ≠ p.2 ∧
      if hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q then
        permMap P hp.1 ≠ permMap Q hp.2
      else False

/-- Membership characterization for `setSPQ`. -/
theorem mem_setSPQ_iff {θ : CorrelatedBernoulliParams}
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ} {p : Fin θ.m × Fin θ.m} :
    p ∈ setSPQ P Q ↔
      ∃ hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q,
        p.1 ≠ p.2 ∧ permMap P hp.1 ≠ permMap Q hp.2 := by
  classical
  change p ∈ (permRowSet P ×ˢ permRowSet Q).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨hp, hne, hmap⟩
    refine ⟨hp, hne, ?_⟩
    simpa only [hp, and_self, ↓reduceDIte] using hmap
  · rintro ⟨hp, hne, hmap⟩
    refine ⟨hp, hne, ?_⟩
    simpa only [hp, and_self, ↓reduceDIte] using hmap

/-- The aligned cancellation subset `S = {(i, j) ∈ S_I : φ_P(i) = i ∧ φ_Q(j) = j}`. -/
noncomputable def setSSame {θ : CorrelatedBernoulliParams}
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) : Finset (Fin θ.m × Fin θ.m) := by
  classical
  exact (setSI θ).filter fun p : Fin θ.m × Fin θ.m ↦
    ∃ hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q,
      (permMap P hp.1 : ℕ) = (p.1 : ℕ) ∧ (permMap Q hp.2 : ℕ) = (p.2 : ℕ)

/-- Membership characterization for `setSSame`. -/
theorem mem_setSSame_iff {θ : CorrelatedBernoulliParams}
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ} {p : Fin θ.m × Fin θ.m} :
    p ∈ setSSame P Q ↔
      p ∈ setSI θ ∧
        ∃ hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q,
          (permMap P hp.1 : ℕ) = (p.1 : ℕ) ∧ (permMap Q hp.2 : ℕ) = (p.2 : ℕ) := by
  classical
  change p ∈ (setSI θ).filter _ ↔ _
  simp

/-- The swapped cancellation subset `S' = {(i, j) ∈ S_I : φ_P(i) = j ∧ φ_Q(j) = i}`. -/
noncomputable def setSSwap {θ : CorrelatedBernoulliParams}
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) : Finset (Fin θ.m × Fin θ.m) := by
  classical
  exact (setSI θ).filter fun p : Fin θ.m × Fin θ.m ↦
    ∃ hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q,
      (permMap P hp.1 : ℕ) = (p.2 : ℕ) ∧ (permMap Q hp.2 : ℕ) = (p.1 : ℕ)

/-- Membership characterization for `setSSwap`. -/
theorem mem_setSSwap_iff {θ : CorrelatedBernoulliParams}
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ} {p : Fin θ.m × Fin θ.m} :
    p ∈ setSSwap P Q ↔
      p ∈ setSI θ ∧
        ∃ hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q,
          (permMap P hp.1 : ℕ) = (p.2 : ℕ) ∧ (permMap Q hp.2 : ℕ) = (p.1 : ℕ) := by
  classical
  change p ∈ (setSI θ).filter _ ↔ _
  simp

private lemma setSI_eq_setSPQ_core (θ : CorrelatedBernoulliParams) :
    setSI θ = setSPQ (canonicalCoreMatrix θ.m θ.n θ.K) (canonicalCoreMatrix θ.m θ.n θ.K) := by
  classical
  have hI := canonicalCoreMatrix_mem_partialPermMatrices θ.K_le_m θ.K_le_n
  ext p
  simp only [mem_setSI_iff, mem_setSPQ_iff]
  constructor
  · rintro ⟨hp1, hp2, hne⟩
    have hex1 : p.1 ∈ permRowSet (canonicalCoreMatrix θ.m θ.n θ.K) :=
      mem_permRowSet_iff.mpr ⟨⟨p.1, lt_of_lt_of_le hp1 θ.K_le_n⟩,
        by simp [canonicalCoreMatrix_apply, hp1]⟩
    have hex2 : p.2 ∈ permRowSet (canonicalCoreMatrix θ.m θ.n θ.K) :=
      mem_permRowSet_iff.mpr ⟨⟨p.2, lt_of_lt_of_le hp2 θ.K_le_n⟩,
        by simp [canonicalCoreMatrix_apply, hp2]⟩
    refine ⟨⟨hex1, hex2⟩, hne, ?_⟩
    intro heq
    apply hne
    have h1 := (permMap_eq_iff hI hex1 ⟨p.1, lt_of_lt_of_le hp1 θ.K_le_n⟩).mpr
      (by simp [canonicalCoreMatrix_apply, hp1])
    have h2 := (permMap_eq_iff hI hex2 ⟨p.2, lt_of_lt_of_le hp2 θ.K_le_n⟩).mpr
      (by simp [canonicalCoreMatrix_apply, hp2])
    rw [h1, h2] at heq
    exact Fin.ext (congrArg (Fin.val : Fin θ.n → ℕ) heq)
  · rintro ⟨⟨hp1, hp2⟩, hne, _⟩
    obtain ⟨j₁, hj₁⟩ := mem_permRowSet_iff.mp hp1
    obtain ⟨j₂, hj₂⟩ := mem_permRowSet_iff.mp hp2
    simp only [canonicalCoreMatrix_apply] at hj₁ hj₂
    split_ifs at hj₁ with h₁
    · split_ifs at hj₂ with h₂
      · exact ⟨h₁.1, h₂.1, hne⟩
      · norm_num at hj₂
    · norm_num at hj₁

/-- The cancellation subsets `setSSame P Q` and `setSSwap P Q` are disjoint. -/
theorem setSSame_disjoint_setSSwap {θ : CorrelatedBernoulliParams}
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) :
    Disjoint (setSSame P Q) (setSSwap P Q) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [mem_setSSame_iff, mem_setSI_iff] at hp1
  rw [mem_setSSwap_iff] at hp2
  rcases hp1 with ⟨⟨_, _, hne⟩, _, h1, _⟩
  rcases hp2 with ⟨_, _, h2, _⟩
  exact hne (Fin.ext (h1.symm.trans h2))

/-- The union `setSSame P Q ∪ setSSwap P Q` is contained in `setSI θ`. -/
theorem setSSame_union_setSSwap_subset_setSI {θ : CorrelatedBernoulliParams}
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) :
    setSSame P Q ∪ setSSwap P Q ⊆ setSI θ := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact (mem_setSSame_iff.mp hp).1
  · exact (mem_setSSwap_iff.mp hp).1

/-- The union `setSSame P Q ∪ setSSwap P Q` is contained in `setSPQ P Q`. -/
theorem setSSame_union_setSSwap_subset_setSPQ {θ : CorrelatedBernoulliParams}
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) :
    setSSame P Q ∪ setSSwap P Q ⊆ setSPQ P Q := by
  intro p hp
  rw [mem_setSPQ_iff]
  rcases Finset.mem_union.mp hp with hp | hp
  · rw [mem_setSSame_iff, mem_setSI_iff] at hp
    rcases hp with ⟨⟨_, _, hne⟩, hp12, h1, h2⟩
    refine ⟨hp12, hne, ?_⟩
    intro heq
    apply hne
    have hval : (permMap P hp12.1 : ℕ) = (permMap Q hp12.2 : ℕ) :=
      congrArg (Fin.val : Fin θ.n → ℕ) heq
    exact Fin.ext (h1.symm.trans (hval.trans h2))
  · rw [mem_setSSwap_iff, mem_setSI_iff] at hp
    rcases hp with ⟨⟨_, _, hne⟩, hp12, h1, h2⟩
    refine ⟨hp12, hne, ?_⟩
    intro heq
    apply hne
    have hval : (permMap P hp12.1 : ℕ) = (permMap Q hp12.2 : ℕ) :=
      congrArg (Fin.val : Fin θ.n → ℕ) heq
    exact Fin.ext (h2.symm.trans (hval.symm.trans h1))

/-- Core pairwise product `A_{ij} B_{ij}` for `p = (i, j) ∈ [K] × [K]` (and `0` outside `[K]`). -/
@[expose] noncomputable def coreProd (θ : CorrelatedBernoulliParams)
    (A : Matrix (Fin θ.m) (Fin θ.m) ℝ) (B : Matrix (Fin θ.n) (Fin θ.n) ℝ)
    (p : Fin θ.m × Fin θ.m) : ℝ :=
  if h : (p.1 : ℕ) < θ.K ∧ (p.2 : ℕ) < θ.K then
    A p.1 p.2 * B ⟨p.1, lt_of_lt_of_le h.1 θ.K_le_n⟩ ⟨p.2, lt_of_lt_of_le h.2 θ.K_le_n⟩
  else 0

/-- Definitional equality for `coreProd`. -/
lemma coreProd_def (θ : CorrelatedBernoulliParams)
    (A : Matrix (Fin θ.m) (Fin θ.m) ℝ) (B : Matrix (Fin θ.n) (Fin θ.n) ℝ)
    (p : Fin θ.m × Fin θ.m) :
    coreProd θ A B p =
      if h : (p.1 : ℕ) < θ.K ∧ (p.2 : ℕ) < θ.K then
        A p.1 p.2 * B ⟨p.1, lt_of_lt_of_le h.1 θ.K_le_n⟩ ⟨p.2, lt_of_lt_of_le h.2 θ.K_le_n⟩
      else 0 := rfl

/-- Evaluation of `coreProd` when both coordinates of `p` lie below `θ.K`. -/
theorem coreProd_of_lt {θ : CorrelatedBernoulliParams}
    (A : Matrix (Fin θ.m) (Fin θ.m) ℝ) (B : Matrix (Fin θ.n) (Fin θ.n) ℝ)
    {p : Fin θ.m × Fin θ.m} (h1 : (p.1 : ℕ) < θ.K) (h2 : (p.2 : ℕ) < θ.K) :
    coreProd θ A B p =
      A p.1 p.2 * B ⟨p.1, lt_of_lt_of_le h1 θ.K_le_n⟩ ⟨p.2, lt_of_lt_of_le h2 θ.K_le_n⟩ := by
  have h : (p.1 : ℕ) < θ.K ∧ (p.2 : ℕ) < θ.K := ⟨h1, h2⟩
  simp only [coreProd, h, and_self, ↓reduceDIte]

/-- Permuted pairwise product `A_{ij} B_{φ_P(i), φ_Q(j)}` for `p = (i, j) ∈ Ω_P × Ω_Q` (and `0`
elsewhere). -/
@[expose] noncomputable def permProd (θ : CorrelatedBernoulliParams)
    (A : Matrix (Fin θ.m) (Fin θ.m) ℝ) (B : Matrix (Fin θ.n) (Fin θ.n) ℝ)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) (p : Fin θ.m × Fin θ.m) : ℝ :=
  if hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q then
    A p.1 p.2 * B (permMap P hp.1) (permMap Q hp.2)
  else 0

/-- Definitional equality for `permProd`. -/
lemma permProd_def (θ : CorrelatedBernoulliParams)
    (A : Matrix (Fin θ.m) (Fin θ.m) ℝ) (B : Matrix (Fin θ.n) (Fin θ.n) ℝ)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) (p : Fin θ.m × Fin θ.m) :
    permProd θ A B P Q p =
      if hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q then
        A p.1 p.2 * B (permMap P hp.1) (permMap Q hp.2)
      else 0 := rfl

/-- Evaluation of `permProd` on active row pairs `(p.1, p.2) ∈ permRowSet P ×ˢ permRowSet Q`. -/
theorem permProd_of_mem {θ : CorrelatedBernoulliParams}
    (A : Matrix (Fin θ.m) (Fin θ.m) ℝ) (B : Matrix (Fin θ.n) (Fin θ.n) ℝ)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ} {p : Fin θ.m × Fin θ.m}
    (hp1 : p.1 ∈ permRowSet P) (hp2 : p.2 ∈ permRowSet Q) :
    permProd θ A B P Q p = A p.1 p.2 * B (permMap P hp1) (permMap Q hp2) := by
  have hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q := ⟨hp1, hp2⟩
  simp only [permProd, hp, and_self, ↓reduceDIte]

/-- Decomposition `(eqn:sum)` of `discrepancyRV θ P Q ω` as the difference of sums over
`setSI θ \ (setSSame P Q ∪ setSSwap P Q)` and `setSPQ P Q \ (setSSame P Q ∪ setSSwap P Q)`. -/
theorem discrepancyRV_eq_diff_sdiff (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K)
    (ω : CouplingCoord θ → Bool) :
    let A := zeroDiagSignedAdjMatrix (couplingGraphG θ ω)
    let B := zeroDiagSignedAdjMatrix (couplingGraphH θ ω)
    let U := setSSame P Q ∪ setSSwap P Q
    discrepancyRV θ P Q ω =
      (∑ p ∈ setSI θ \ U, coreProd θ A B p) -
      (∑ p ∈ setSPQ P Q \ U, permProd θ A B P Q p) := by
  classical
  intro A B U
  have hAdiag : ∀ i : Fin θ.m, A i i = 0 := fun i ↦ by simp [A]
  have hBdiag : ∀ j : Fin θ.n, B j j = 0 := fun j ↦ by simp [B]
  let hI := canonicalCoreMatrix_mem_partialPermMatrices θ.K_le_m θ.K_le_n
  have htr_spq : ∀ R S : Matrix (Fin θ.m) (Fin θ.n) ℝ,
      R ∈ partialPermMatrices θ.m θ.n θ.K →
      S ∈ partialPermMatrices θ.m θ.n θ.K →
      bilinearMatchingTrace A B R S = ∑ p ∈ setSPQ R S, permProd θ A B R S p := by
    intro R S hR hS
    rw [bilinearMatchingTrace_eq_sum_pairs (zeroDiagSignedAdjMatrix_isSymm (couplingGraphG θ ω))
      hAdiag hBdiag hR hS, setSPQ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp_mem ↦ ?_
    have hp : p.1 ∈ permRowSet R ∧ p.2 ∈ permRowSet S := Finset.mem_product.mp hp_mem
    simp only [hp, permProd]
    split_ifs <;> rfl
  have htrI : bilinearMatchingTrace A B (canonicalCoreMatrix θ.m θ.n θ.K)
      (canonicalCoreMatrix θ.m θ.n θ.K) =
      ∑ p ∈ setSI θ, coreProd θ A B p := by
    rw [htr_spq _ _ hI hI, ← setSI_eq_setSPQ_core θ]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpK := mem_setSI_iff.mp hp
    have hspq : p ∈ setSPQ (canonicalCoreMatrix θ.m θ.n θ.K)
        (canonicalCoreMatrix θ.m θ.n θ.K) := (setSI_eq_setSPQ_core θ) ▸ hp
    have hp12 : p.1 ∈ permRowSet (canonicalCoreMatrix θ.m θ.n θ.K) ∧
        p.2 ∈ permRowSet (canonicalCoreMatrix θ.m θ.n θ.K) :=
      (mem_setSPQ_iff.mp hspq).1
    rw [permProd_of_mem A B hp12.1 hp12.2, coreProd_of_lt A B hpK.1 hpK.2.1]
    have hmap1 : permMap (canonicalCoreMatrix θ.m θ.n θ.K) hp12.1 =
        ⟨p.1, lt_of_lt_of_le hpK.1 θ.K_le_n⟩ :=
      (permMap_eq_iff hI hp12.1 _).mpr (by simp [canonicalCoreMatrix_apply, hpK.1])
    have hmap2 : permMap (canonicalCoreMatrix θ.m θ.n θ.K) hp12.2 =
        ⟨p.2, lt_of_lt_of_le hpK.2.1 θ.K_le_n⟩ :=
      (permMap_eq_iff hI hp12.2 _).mpr (by simp [canonicalCoreMatrix_apply, hpK.2.1])
    rw [hmap1, hmap2]
  have htrPQ : bilinearMatchingTrace A B P Q =
      ∑ p ∈ setSPQ P Q, permProd θ A B P Q p :=
    htr_spq P Q hP hQ
  have hU_cancel :
      (∑ p ∈ U, coreProd θ A B p) = ∑ p ∈ U, permProd θ A B P Q p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpSI : p ∈ setSI θ := setSSame_union_setSSwap_subset_setSI P Q hp
    have hpK := mem_setSI_iff.mp hpSI
    have hpSPQ : p ∈ setSPQ P Q := setSSame_union_setSSwap_subset_setSPQ P Q hp
    have hp12 : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q := (mem_setSPQ_iff.mp hpSPQ).1
    rw [coreProd_of_lt A B hpK.1 hpK.2.1, permProd_of_mem A B hp12.1 hp12.2]
    congr 1
    rcases Finset.mem_union.mp hp with hp | hp
    · rw [mem_setSSame_iff] at hp
      rcases hp with ⟨_, _, h1, h2⟩
      have h1' : permMap P hp12.1 = ⟨p.1, lt_of_lt_of_le hpK.1 θ.K_le_n⟩ := Fin.ext h1
      have h2' : permMap Q hp12.2 = ⟨p.2, lt_of_lt_of_le hpK.2.1 θ.K_le_n⟩ := Fin.ext h2
      rw [h1', h2']
    · rw [mem_setSSwap_iff] at hp
      rcases hp with ⟨_, _, h1, h2⟩
      have h1' : permMap P hp12.1 = ⟨p.2, lt_of_lt_of_le hpK.2.1 θ.K_le_n⟩ := Fin.ext h1
      have h2' : permMap Q hp12.2 = ⟨p.1, lt_of_lt_of_le hpK.1 θ.K_le_n⟩ := Fin.ext h2
      rw [h1', h2']
      exact (zeroDiagSignedAdjMatrix_isSymm (couplingGraphH θ ω)).apply _ _
  have hsplitI := Finset.sum_sdiff (setSSame_union_setSSwap_subset_setSI P Q)
    (f := fun p : Fin θ.m × Fin θ.m ↦ coreProd θ A B p)
  have hsplitPQ := Finset.sum_sdiff (setSSame_union_setSSwap_subset_setSPQ P Q)
    (f := fun p : Fin θ.m × Fin θ.m ↦ permProd θ A B P Q p)
  rw [discrepancyRV_def]
  change bilinearMatchingTrace A B _ _ - bilinearMatchingTrace A B P Q = _
  rw [htrI, htrPQ, ← hsplitI, ← hsplitPQ, hU_cancel]
  ring

end DiscrepancyDecomposition

/-! ### 3. Cardinality Bounds (`\label{eqn:four}`–`\label{eqn:ten}`) -/

section CardinalityBounds

/-- Any pair `(P, Q) ∈ Π_{m,n,K} × Π_{m,n,K}` distinct from `(I₀, I₀)` fixes strictly fewer than
`θ.K` core indices simultaneously. -/
theorem coreFixedCount_lt_K (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K)
    (hne : (P, Q) ≠ (canonicalCoreMatrix θ.m θ.n θ.K, canonicalCoreMatrix θ.m θ.n θ.K)) :
    coreFixedCount θ P Q < θ.K := by
  classical
  have hle : coreFixedCount θ P Q ≤ θ.K := by
    calc
      (coreFixedSet θ P Q).card ≤ (Finset.univ : Finset (Fin θ.K)).card :=
        Finset.card_le_univ _
      _ = θ.K := Fintype.card_fin θ.K
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have huniv : coreFixedSet θ P Q = Finset.univ :=
    Finset.eq_univ_of_card (coreFixedSet θ P Q) (heq.trans (Fintype.card_fin θ.K).symm)
  have hdiag : ∀ k : Fin θ.K,
      P (Fin.castLE θ.K_le_m k) (Fin.castLE θ.K_le_n k) = 1 ∧
        Q (Fin.castLE θ.K_le_m k) (Fin.castLE θ.K_le_n k) = 1 := by
    intro k
    have hk : k ∈ coreFixedSet θ P Q := huniv ▸ Finset.mem_univ k
    exact (Finset.mem_filter.mp hk).2
  have heq_of_diag : ∀ R ∈ partialPermMatrices θ.m θ.n θ.K,
      (∀ k : Fin θ.K, R (Fin.castLE θ.K_le_m k) (Fin.castLE θ.K_le_n k) = 1) →
      R = canonicalCoreMatrix θ.m θ.n θ.K := by
    intro R hR hRdiag
    ext i j
    by_cases hij : (i : ℕ) < θ.K ∧ (i : ℕ) = (j : ℕ)
    · have hjK : (j : ℕ) < θ.K := hij.2 ▸ hij.1
      have hcan : canonicalCoreMatrix θ.m θ.n θ.K i j = 1 := by
        simp [canonicalCoreMatrix_apply, hjK, hij.2]
      let k : Fin θ.K := ⟨i, hij.1⟩
      have hi : Fin.castLE θ.K_le_m k = i := Fin.ext rfl
      have hj : Fin.castLE θ.K_le_n k = j := Fin.ext hij.2
      rw [hcan, ← hi, ← hj]
      exact hRdiag k
    · simp only [canonicalCoreMatrix_apply, hij]
      by_cases hiK : (i : ℕ) < θ.K
      · let k : Fin θ.K := ⟨i, hiK⟩
        have h1 : R i (Fin.castLE θ.K_le_n k) = 1 := by
          simpa [show Fin.castLE θ.K_le_m k = i from Fin.ext rfl] using hRdiag k
        refine ((mem_partialPermMatrices_iff.mp hR).1 i j).elim id fun h2 ↦ False.elim (hij ?_)
        refine ⟨hiK, ?_⟩
        have hj_eq : Fin.castLE θ.K_le_n k = j := perm_row_unique hR h1 h2
        exact congrArg (Fin.val : Fin θ.n → ℕ) hj_eq
      · have hrow0 : ∑ j' : Fin θ.n, R i j' = 0 := by
          have hcore_sum : ∑ i' : Fin θ.m, ∑ j' : Fin θ.n, R i' j' = (θ.K : ℝ) :=
            (mem_partialPermMatrices_iff.mp hR).2.2.2
          have hsub_sum : ∑ i' ∈ (Finset.univ : Finset (Fin θ.m)).filter
              (fun i' : Fin θ.m ↦ (i' : ℕ) < θ.K),
              ∑ j' : Fin θ.n, R i' j' = (θ.K : ℝ) := by
            have hterm : ∀ i' ∈ (Finset.univ : Finset (Fin θ.m)).filter
                (fun i' : Fin θ.m ↦ (i' : ℕ) < θ.K),
                (∑ j' : Fin θ.n, R i' j') = 1 := by
              intro i' hi'
              have hi'K : (i' : ℕ) < θ.K := (Finset.mem_filter.mp hi').2
              let k : Fin θ.K := ⟨i', hi'K⟩
              have h1 : R i' (Fin.castLE θ.K_le_n k) = 1 := by
                simpa [show Fin.castLE θ.K_le_m k = i' from Fin.ext rfl] using hRdiag k
              have hnonneg : ∀ j', 0 ≤ R i' j' := fun j' ↦
                ((mem_partialPermMatrices_iff.mp hR).1 i' j').elim
                  (fun h ↦ by rw [h]) (fun h ↦ by linarith)
              have hge : 1 ≤ ∑ j' : Fin θ.n, R i' j' := by
                rw [← h1]
                exact Finset.single_le_sum (fun j' _ ↦ hnonneg j') (Finset.mem_univ _)
              exact le_antisymm ((mem_partialPermMatrices_iff.mp hR).2.1 i') hge
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard : ((Finset.univ : Finset (Fin θ.m)).filter
                (fun i' : Fin θ.m ↦ (i' : ℕ) < θ.K)).card = θ.K := by
              refine (Finset.card_bij
                (fun (i' : Fin θ.m) hi' ↦ (⟨i', (Finset.mem_filter.mp hi').2⟩ : Fin θ.K))
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin θ.K → ℕ) h))
                (fun k _ ↦ ⟨Fin.castLE θ.K_le_m k,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ (Fin.castLE θ.K_le_m k), k.isLt⟩,
                  Fin.ext rfl⟩)).trans (Fintype.card_fin θ.K)
            rw [hcard]
          have hnonneg : ∀ i' : Fin θ.m, 0 ≤ ∑ j' : Fin θ.n, R i' j' := fun i' ↦
            Finset.sum_nonneg fun j' _ ↦
              ((mem_partialPermMatrices_iff.mp hR).1 i' j').elim
                (fun h ↦ by rw [h]) (fun h ↦ by linarith)
          have hsplit := Finset.sum_filter_add_sum_filter_not
            (s := (Finset.univ : Finset (Fin θ.m)))
            (p := fun i' : Fin θ.m ↦ (i' : ℕ) < θ.K)
            (f := fun i' : Fin θ.m ↦ ∑ j' : Fin θ.n, R i' j')
          rw [hcore_sum, hsub_sum] at hsplit
          have hrest0 : ∑ i' ∈ (Finset.univ : Finset (Fin θ.m)).filter
              (fun i' : Fin θ.m ↦ ¬((i' : ℕ) < θ.K)),
              ∑ j' : Fin θ.n, R i' j' = 0 := by linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hnonneg i').mp hrest0 i
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiK⟩)
        exact ((mem_partialPermMatrices_iff.mp hR).1 i j).elim id fun h1 ↦ False.elim (by
          have hnonneg : ∀ j', 0 ≤ R i j' := fun j' ↦
            ((mem_partialPermMatrices_iff.mp hR).1 i j').elim
              (fun h ↦ by rw [h]) (fun h ↦ by linarith)
          have hge : 1 ≤ ∑ j' : Fin θ.n, R i j' := by
            rw [← h1]
            exact Finset.single_le_sum (fun j' _ ↦ hnonneg j') (Finset.mem_univ j)
          linarith)
  exact Prod.ext
    (heq_of_diag P hP fun k ↦ (hdiag k).1)
    (heq_of_diag Q hQ fun k ↦ (hdiag k).2)

private lemma quadratic_concave_min_endpoints (K t : ℝ) (ht0 : 0 ≤ t) (htK : t ≤ K - 1)
    (hK : 8 ≤ K) :
    0 ≤ (3 / 4 : ℝ) * K ^ 2 - 6 * K + 6 * t - (1 / 2 : ℝ) * K * t - (1 / 4 : ℝ) * t ^ 2 := by
  have hK1 : 0 < K - 1 := by linarith
  have hid :
      (K - 1) * ((3 / 4 : ℝ) * K ^ 2 - 6 * K + 6 * t - (1 / 2 : ℝ) * K * t - (1 / 4 : ℝ) * t ^ 2) =
        (K - 1 - t) * ((3 / 4 : ℝ) * K ^ 2 - 6 * K) +
          t * (K - 25 / 4) + (1 / 4 : ℝ) * (K - 1) * t * (K - 1 - t) := by
    ring
  have h0 : 0 ≤ (3 / 4 : ℝ) * K ^ 2 - 6 * K := by nlinarith
  have h1 : 0 ≤ K - 25 / 4 := by linarith
  have h2 : 0 ≤ K - 1 - t := by linarith
  have hprod : 0 ≤ (K - 1) *
      ((3 / 4 : ℝ) * K ^ 2 - 6 * K + 6 * t - (1 / 2 : ℝ) * K * t - (1 / 4 : ℝ) * t ^ 2) := by
    rw [hid]
    have ht1 : 0 ≤ (K - 1 - t) * ((3 / 4 : ℝ) * K ^ 2 - 6 * K) := mul_nonneg h2 h0
    have ht2 : 0 ≤ t * (K - 25 / 4) := mul_nonneg ht0 h1
    have ht3 : 0 ≤ (1 / 4 : ℝ) * (K - 1) * t * (K - 1 - t) := by
      have : 0 ≤ (1 / 4 : ℝ) * (K - 1) * t := by positivity
      exact mul_nonneg this h2
    linarith
  exact nonneg_of_mul_nonneg_right hprod hK1

/-- The subset `T_P = {i ∈ [K] : P_{ii} = 1} \ T_{PQ}` of core vertices fixed only by `P`. -/
@[expose] noncomputable def corePFixedSet (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) : Finset (Fin θ.K) := by
  classical
  exact Finset.univ.filter fun i : Fin θ.K ↦
    P (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_n i) = 1 ∧
      Q (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_n i) ≠ 1

/-- Membership characterization for `corePFixedSet`. -/
@[simp]
theorem mem_corePFixedSet_iff (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) (i : Fin θ.K) :
    i ∈ corePFixedSet θ P Q ↔
      P (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_n i) = 1 ∧
        Q (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_n i) ≠ 1 := by
  classical
  change i ∈ Finset.univ.filter _ ↔ _
  simp

/-- Cardinality `t_P = |T_P|` of core vertices fixed by `P` but not `Q`. -/
@[expose] noncomputable def corePFixedCount (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) : ℕ :=
  (corePFixedSet θ P Q).card

/-- Definitional equality for `corePFixedCount`. -/
lemma corePFixedCount_def (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) :
    corePFixedCount θ P Q = (corePFixedSet θ P Q).card := rfl

/-- The subset `T_Q = {i ∈ [K] : Q_{ii} = 1} \ T_{PQ}` of core vertices fixed only by `Q`. -/
@[expose] noncomputable def coreQFixedSet (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) : Finset (Fin θ.K) := by
  classical
  exact Finset.univ.filter fun i : Fin θ.K ↦
    P (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_n i) ≠ 1 ∧
      Q (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_n i) = 1

/-- Membership characterization for `coreQFixedSet`. -/
@[simp]
theorem mem_coreQFixedSet_iff (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) (i : Fin θ.K) :
    i ∈ coreQFixedSet θ P Q ↔
      P (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_n i) ≠ 1 ∧
        Q (Fin.castLE θ.K_le_m i) (Fin.castLE θ.K_le_n i) = 1 := by
  classical
  change i ∈ Finset.univ.filter _ ↔ _
  simp

/-- Cardinality `t_Q = |T_Q|` of core vertices fixed by `Q` but not `P`. -/
@[expose] noncomputable def coreQFixedCount (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) : ℕ :=
  (coreQFixedSet θ P Q).card

/-- Definitional equality for `coreQFixedCount`. -/
lemma coreQFixedCount_def (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) :
    coreQFixedCount θ P Q = (coreQFixedSet θ P Q).card := rfl

/-- Equation `(eqn:four)`: `t_{PQ} + t_P + t_Q ≤ K`. -/
theorem coreFixedCount_add_le_K (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) :
    coreFixedCount θ P Q + corePFixedCount θ P Q + coreQFixedCount θ P Q ≤ θ.K := by
  have hdPQ : Disjoint (coreFixedSet θ P Q) (corePFixedSet θ P Q) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (mem_corePFixedSet_iff θ P Q i).mp hi2 |>.2 ((mem_coreFixedSet_iff θ P Q i).mp hi1).2
  have hdPQ' : Disjoint (coreFixedSet θ P Q ∪ corePFixedSet θ P Q) (coreQFixedSet θ P Q) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_union.mp hi1 with h1 | h1
    · exact (mem_coreQFixedSet_iff θ P Q i).mp hi2 |>.1 ((mem_coreFixedSet_iff θ P Q i).mp h1).1
    · exact (mem_coreQFixedSet_iff θ P Q i).mp hi2 |>.1 ((mem_corePFixedSet_iff θ P Q i).mp h1).1
  calc
    coreFixedCount θ P Q + corePFixedCount θ P Q + coreQFixedCount θ P Q
        = (coreFixedSet θ P Q ∪ corePFixedSet θ P Q ∪ coreQFixedSet θ P Q).card := by
          rw [coreFixedCount_def, corePFixedCount_def, coreQFixedCount_def,
            ← Finset.card_union_of_disjoint hdPQ, ← Finset.card_union_of_disjoint hdPQ']
    _ ≤ (Finset.univ : Finset (Fin θ.K)).card := Finset.card_le_univ _
    _ = θ.K := Fintype.card_fin θ.K

/-- Equation `(eqn:nine)`: `|S_I| = K^2 - K`. -/
theorem setSI_card (θ : CorrelatedBernoulliParams) :
    (setSI θ).card = θ.K * θ.K - θ.K := by
  have hbij : (setSI θ).card = (Finset.univ : Finset (Fin θ.K)).offDiag.card := by
    refine Finset.card_bij
      (fun p hp ↦ (⟨p.1, (mem_setSI_iff.mp hp).1⟩, ⟨p.2, (mem_setSI_iff.mp hp).2.1⟩))
      (fun p hp ↦ by
        simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, ne_eq]
        intro h1
        exact (mem_setSI_iff.mp hp).2.2 (Fin.ext (congrArg (Fin.val : Fin θ.K → ℕ) h1)))
      (fun p₁ _ p₂ _ h ↦ by
        have h1 : (p₁.1 : ℕ) = (p₂.1 : ℕ) := congrArg (fun x ↦ (x.1 : ℕ)) h
        have h2 : (p₁.2 : ℕ) = (p₂.2 : ℕ) := congrArg (fun x ↦ (x.2 : ℕ)) h
        exact Prod.ext (Fin.ext h1) (Fin.ext h2))
      (fun q hq ↦ by
        refine ⟨(Fin.castLE θ.K_le_m q.1, Fin.castLE θ.K_le_m q.2), ?_, by ext <;> rfl⟩
        rw [mem_setSI_iff]
        refine ⟨q.1.isLt, q.2.isLt, fun h ↦ ?_⟩
        exact (Finset.mem_offDiag.mp hq).2.2 (Fin.ext (congrArg (Fin.val : Fin θ.m → ℕ) h)))
  rw [hbij, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]

/-- Upper bound `|S'| ≤ K - t_{PQ}`. -/
theorem setSSwap_card_le (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K) :
    (setSSwap P Q).card ≤ θ.K - coreFixedCount θ P Q := by
  classical
  let f : Fin θ.m × Fin θ.m → Fin θ.K := fun p ↦
    if h : (p.1 : ℕ) < θ.K then ⟨p.1, h⟩ else ⟨0, θ.K_pos⟩
  have hle : (setSSwap P Q).card ≤ (Finset.univ \ coreFixedSet θ P Q).card := by
    refine Finset.card_le_card_of_injOn f (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · rw [Finset.mem_coe, mem_setSSwap_iff, mem_setSI_iff] at hp
      rcases hp with ⟨⟨hp1, _, hne⟩, hp12, hPeq, _⟩
      simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
        Finset.mem_coe, mem_coreFixedSet_iff, not_and, true_and, f, hp1, ↓reduceDIte]
      intro hP1
      have hmap1 : (permMap P hp12.1 : ℕ) = (p.1 : ℕ) := by
        have hk : Fin.castLE θ.K_le_m ⟨p.1, hp1⟩ = p.1 := Fin.ext rfl
        rw [hk] at hP1
        have heqm := (permMap_eq_iff hP hp12.1 (Fin.castLE θ.K_le_n ⟨p.1, hp1⟩)).mpr hP1
        exact congrArg (Fin.val : Fin θ.n → ℕ) heqm
      exact False.elim (hne (Fin.ext (hmap1.symm.trans hPeq)))
    · rw [Finset.mem_coe, mem_setSSwap_iff, mem_setSI_iff] at hp₁ hp₂
      rcases hp₁ with ⟨⟨hp11, _, _⟩, hp12_1, hPeq1, _⟩
      rcases hp₂ with ⟨⟨hp12, _, _⟩, hp12_2, hPeq2, _⟩
      simp only [f, hp11, hp12, ↓reduceDIte, Fin.mk.injEq] at heq
      have hf1 : p₁.1 = p₂.1 := Fin.ext heq
      have h1P : P p₁.1 (permMap P hp12_1.1) = 1 := (permMap_eq_iff hP hp12_1.1 _).mp rfl
      have h2P : P p₁.1 (permMap P hp12_2.1) = 1 := by
        rw [hf1]
        exact (permMap_eq_iff hP hp12_2.1 _).mp rfl
      have hm : permMap P hp12_1.1 = permMap P hp12_2.1 := perm_row_unique hP h1P h2P
      have hf2 : p₁.2 = p₂.2 := Fin.ext (hPeq1.symm.trans
        ((congrArg (Fin.val : Fin θ.n → ℕ) hm).trans hPeq2))
      exact Prod.ext hf1 hf2
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin] at hle
  rwa [coreFixedCount_def]

/-- Exact cardinality of `S`:
`|S| = (t_{PQ} + t_P) * (t_{PQ} + t_Q) - t_{PQ}`. -/
theorem setSSame_card (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K) :
    (setSSame P Q).card =
      (coreFixedCount θ P Q + corePFixedCount θ P Q) *
        (coreFixedCount θ P Q + coreQFixedCount θ P Q) - coreFixedCount θ P Q := by
  classical
  let A : Finset (Fin θ.K) := coreFixedSet θ P Q ∪ corePFixedSet θ P Q
  let B : Finset (Fin θ.K) := coreFixedSet θ P Q ∪ coreQFixedSet θ P Q
  let D : Finset (Fin θ.K × Fin θ.K) :=
    (coreFixedSet θ P Q).image fun k ↦ (k, k)
  have hDsub : D ⊆ A ×ˢ B := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ hk, Finset.mem_union_left _ hk⟩
  have hdA : Disjoint (coreFixedSet θ P Q) (corePFixedSet θ P Q) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact (mem_corePFixedSet_iff θ P Q k).mp hk2 |>.2 ((mem_coreFixedSet_iff θ P Q k).mp hk1).2
  have hdB : Disjoint (coreFixedSet θ P Q) (coreQFixedSet θ P Q) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    exact (mem_coreQFixedSet_iff θ P Q k).mp hk2 |>.1 ((mem_coreFixedSet_iff θ P Q k).mp hk1).1
  have hAcard : A.card = coreFixedCount θ P Q + corePFixedCount θ P Q := by
    rw [Finset.card_union_of_disjoint hdA, coreFixedCount_def, corePFixedCount_def]
  have hBcard : B.card = coreFixedCount θ P Q + coreQFixedCount θ P Q := by
    rw [Finset.card_union_of_disjoint hdB, coreFixedCount_def, coreQFixedCount_def]
  have hDcard : D.card = coreFixedCount θ P Q := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), coreFixedCount_def]
  have hbij : (setSSame P Q).card = ((A ×ˢ B) \ D).card := by
    refine Finset.card_bij
      (fun p hp ↦ (⟨p.1, (mem_setSI_iff.mp (mem_setSSame_iff.mp hp).1).1⟩,
        ⟨p.2, (mem_setSI_iff.mp (mem_setSSame_iff.mp hp).1).2.1⟩))
      (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ by
        have h1 : (p₁.1 : ℕ) = (p₂.1 : ℕ) := congrArg (fun x ↦ (x.1 : ℕ)) h
        have h2 : (p₁.2 : ℕ) = (p₂.2 : ℕ) := congrArg (fun x ↦ (x.2 : ℕ)) h
        exact Prod.ext (Fin.ext h1) (Fin.ext h2))
      (fun q hq ↦ ?_)
    · rw [mem_setSSame_iff, mem_setSI_iff] at hp
      rcases hp with ⟨⟨hp1, hp2, hne⟩, hp12, hPeq, hQeq⟩
      have hP1 : P (Fin.castLE θ.K_le_m ⟨p.1, hp1⟩) (Fin.castLE θ.K_le_n ⟨p.1, hp1⟩) = 1 := by
        have heq1 : permMap P hp12.1 = Fin.castLE θ.K_le_n ⟨p.1, hp1⟩ := Fin.ext hPeq
        exact (permMap_eq_iff hP hp12.1 _).mp heq1
      have hQ1 : Q (Fin.castLE θ.K_le_m ⟨p.2, hp2⟩) (Fin.castLE θ.K_le_n ⟨p.2, hp2⟩) = 1 := by
        have heq2 : permMap Q hp12.2 = Fin.castLE θ.K_le_n ⟨p.2, hp2⟩ := Fin.ext hQeq
        exact (permMap_eq_iff hQ hp12.2 _).mp heq2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, fun hmemD ↦ ?_⟩
      · by_cases hQ1' :
            Q (Fin.castLE θ.K_le_m ⟨p.1, hp1⟩) (Fin.castLE θ.K_le_n ⟨p.1, hp1⟩) = 1
        · exact Finset.mem_union_left _ ((mem_coreFixedSet_iff θ P Q _).mpr ⟨hP1, hQ1'⟩)
        · exact Finset.mem_union_right _ ((mem_corePFixedSet_iff θ P Q _).mpr ⟨hP1, hQ1'⟩)
      · by_cases hP1' :
            P (Fin.castLE θ.K_le_m ⟨p.2, hp2⟩) (Fin.castLE θ.K_le_n ⟨p.2, hp2⟩) = 1
        · exact Finset.mem_union_left _ ((mem_coreFixedSet_iff θ P Q _).mpr ⟨hP1', hQ1⟩)
        · exact Finset.mem_union_right _ ((mem_coreQFixedSet_iff θ P Q _).mpr ⟨hP1', hQ1⟩)
      · rcases Finset.mem_image.mp hmemD with ⟨k, _, hk⟩
        have h12 : (p.1 : ℕ) = (p.2 : ℕ) :=
          (congrArg (fun x : Fin θ.K × Fin θ.K ↦ (x.1 : ℕ)) hk).symm.trans
            (congrArg (fun x : Fin θ.K × Fin θ.K ↦ (x.2 : ℕ)) hk)
        exact hne (Fin.ext h12)
    · rcases Finset.mem_sdiff.mp hq with ⟨hqAB, hqD⟩
      rcases Finset.mem_product.mp hqAB with ⟨hqA, hqB⟩
      have hP1 : P (Fin.castLE θ.K_le_m q.1) (Fin.castLE θ.K_le_n q.1) = 1 := by
        rcases Finset.mem_union.mp hqA with h1 | h1
        · exact ((mem_coreFixedSet_iff θ P Q q.1).mp h1).1
        · exact ((mem_corePFixedSet_iff θ P Q q.1).mp h1).1
      have hQ1 : Q (Fin.castLE θ.K_le_m q.2) (Fin.castLE θ.K_le_n q.2) = 1 := by
        rcases Finset.mem_union.mp hqB with h2 | h2
        · exact ((mem_coreFixedSet_iff θ P Q q.2).mp h2).2
        · exact ((mem_coreQFixedSet_iff θ P Q q.2).mp h2).2
      have hne : q.1 ≠ q.2 := by
        intro heq
        apply hqD
        refine Finset.mem_image.mpr ⟨q.1, ?_, Prod.ext rfl heq⟩
        rw [mem_coreFixedSet_iff]
        exact ⟨hP1, heq ▸ hQ1⟩
      refine ⟨(Fin.castLE θ.K_le_m q.1, Fin.castLE θ.K_le_m q.2), ?_, by ext <;> rfl⟩
      rw [mem_setSSame_iff, mem_setSI_iff]
      have h1p : Fin.castLE θ.K_le_m q.1 ∈ permRowSet P :=
        mem_permRowSet_iff.mpr ⟨Fin.castLE θ.K_le_n q.1, hP1⟩
      have h2q : Fin.castLE θ.K_le_m q.2 ∈ permRowSet Q :=
        mem_permRowSet_iff.mpr ⟨Fin.castLE θ.K_le_n q.2, hQ1⟩
      refine ⟨⟨q.1.isLt, q.2.isLt, fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin θ.m → ℕ) h))⟩,
        ⟨h1p, h2q⟩, ?_, ?_⟩
      · exact congrArg (Fin.val : Fin θ.n → ℕ) ((permMap_eq_iff hP h1p _).mpr hP1)
      · exact congrArg (Fin.val : Fin θ.n → ℕ) ((permMap_eq_iff hQ h2q _).mpr hQ1)
  rw [hbij, Finset.card_sdiff_of_subset hDsub, Finset.card_product, hAcard, hBcard, hDcard]

/-- Equation `(eqn:three)`: AM-GM upper bound on `|S|`. -/
theorem setSSame_card_le (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K) :
    ((setSSame P Q).card : ℝ) ≤
      (θ.K : ℝ) ^ 2 / 4 + (θ.K : ℝ) * (coreFixedCount θ P Q : ℝ) / 2 +
        (coreFixedCount θ P Q : ℝ) ^ 2 / 4 - (coreFixedCount θ P Q : ℝ) := by
  have hcard := setSSame_card θ hP hQ
  have hsum := coreFixedCount_add_le_K θ P Q
  set tPQ : ℝ := (coreFixedCount θ P Q : ℝ)
  set tP : ℝ := (corePFixedCount θ P Q : ℝ)
  set tQ : ℝ := (coreQFixedCount θ P Q : ℝ)
  set K : ℝ := (θ.K : ℝ)
  have hle_cast : coreFixedCount θ P Q ≤
      (coreFixedCount θ P Q + corePFixedCount θ P Q) *
        (coreFixedCount θ P Q + coreQFixedCount θ P Q) := by
    by_cases h0 : coreFixedCount θ P Q = 0
    · simp [h0]
    · calc
        coreFixedCount θ P Q = coreFixedCount θ P Q * 1 := (Nat.mul_one _).symm
        _ ≤ (coreFixedCount θ P Q + corePFixedCount θ P Q) * 1 :=
            Nat.mul_le_mul_right 1 (Nat.le_add_right _ _)
        _ ≤ (coreFixedCount θ P Q + corePFixedCount θ P Q) *
              (coreFixedCount θ P Q + coreQFixedCount θ P Q) :=
            Nat.mul_le_mul_left _ (Nat.le_trans (Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0))
              (Nat.le_add_right _ _))
  have hreal_eq : ((setSSame P Q).card : ℝ) =
      tPQ * (tPQ - 1) + tPQ * (tP + tQ) + tP * tQ := by
    rw [hcard, Nat.cast_sub hle_cast]
    push_cast
    ring
  have hsum_r : tPQ + tP + tQ ≤ K := by
    dsimp [tPQ, tP, tQ, K]
    exact_mod_cast hsum
  have htPQ0 : 0 ≤ tPQ := Nat.cast_nonneg _
  have htPQ_le : tP + tQ ≤ K - tPQ := by linarith
  have hamgm : 4 * (tP * tQ) ≤ (tP + tQ) ^ 2 := by nlinarith [sq_nonneg (tP - tQ)]
  have hsq_le : (tP + tQ) ^ 2 ≤ (K - tPQ) ^ 2 := by
    have h0 : 0 ≤ tP + tQ := by positivity
    nlinarith
  have htPQ_mul : tPQ * (tP + tQ) ≤ tPQ * (K - tPQ) := mul_le_mul_of_nonneg_left htPQ_le htPQ0
  rw [hreal_eq]
  change tPQ * (tPQ - 1) + tPQ * (tP + tQ) + tP * tQ ≤
    K ^ 2 / 4 + K * tPQ / 2 + tPQ ^ 2 / 4 - tPQ
  nlinarith

/-- Equation `(eqn:one)`: `|S_{PQ}| ≤ K^2 - t_{PQ}`. -/
theorem setSPQ_card_le (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K) :
    (setSPQ P Q).card ≤ θ.K * θ.K - coreFixedCount θ P Q := by
  classical
  let diagFixed : Finset (Fin θ.m × Fin θ.m) :=
    (coreFixedSet θ P Q).image fun k ↦ (Fin.castLE θ.K_le_m k, Fin.castLE θ.K_le_m k)
  have hsub_prod : diagFixed ⊆ permRowSet P ×ˢ permRowSet Q := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    obtain ⟨hP1, hQ1⟩ := (mem_coreFixedSet_iff θ P Q k).mp hk
    exact Finset.mem_product.mpr
      ⟨mem_permRowSet_iff.mpr ⟨_, hP1⟩, mem_permRowSet_iff.mpr ⟨_, hQ1⟩⟩
  have hdisj : Disjoint (setSPQ P Q) diagFixed := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp2 with ⟨k, _, rfl⟩
    exact (mem_setSPQ_iff.mp hp1).2.1 rfl
  have hsub : setSPQ P Q ⊆ (permRowSet P ×ˢ permRowSet Q) \ diagFixed := by
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨?_, fun hm ↦ Finset.disjoint_left.mp hdisj hp hm⟩
    obtain ⟨hp12, _, _⟩ := mem_setSPQ_iff.mp hp
    exact Finset.mem_product.mpr hp12
  have hdiag_card : diagFixed.card = coreFixedCount θ P Q := by
    refine (Finset.card_image_of_injective (coreFixedSet θ P Q) fun a b h ↦ ?_).trans
      (coreFixedCount_def θ P Q).symm
    exact Fin.ext (congrArg (Fin.val : Fin θ.m → ℕ) (Prod.mk.inj h).1)
  calc
    (setSPQ P Q).card ≤ ((permRowSet P ×ˢ permRowSet Q) \ diagFixed).card :=
      Finset.card_le_card hsub
    _ = (permRowSet P).card * (permRowSet Q).card - diagFixed.card := by
      rw [Finset.card_sdiff_of_subset hsub_prod, Finset.card_product]
    _ = θ.K * θ.K - coreFixedCount θ P Q := by
      rw [permRowSet_card hP, permRowSet_card hQ, hdiag_card]

/-- Equation `(eqn:two)`: `K^2 - 2 K + t_{PQ} ≤ |S_{PQ}|`. -/
theorem setSPQ_card_ge (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K) :
    (θ.K : ℝ) ^ 2 - 2 * (θ.K : ℝ) + (coreFixedCount θ P Q : ℝ) ≤ ((setSPQ P Q).card : ℝ) := by
  classical
  let D : Finset (Fin θ.m × Fin θ.m) :=
    (permRowSet P ×ˢ permRowSet Q).filter fun p ↦ p.1 ≠ p.2
  let C : Finset (Fin θ.m × Fin θ.m) :=
    (permRowSet P ×ˢ permRowSet Q).filter fun p ↦
      p.1 ≠ p.2 ∧
        if hp : p.1 ∈ permRowSet P ∧ p.2 ∈ permRowSet Q then
          permMap P hp.1 = permMap Q hp.2
        else False
  have hdiag_le : ((permRowSet P ×ˢ permRowSet Q) \ D).card ≤ θ.K := by
    calc
      ((permRowSet P ×ˢ permRowSet Q) \ D).card ≤ (permRowSet P).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        · exact (Finset.mem_product.mp (Finset.mem_sdiff.mp hp).1).1
        · have hp1 := Finset.mem_sdiff.mp hp₁
          have hp2 := Finset.mem_sdiff.mp hp₂
          have h1 : p₁.1 = p₁.2 := by
            by_contra hne
            exact hp1.2 (Finset.mem_filter.mpr ⟨hp1.1, hne⟩)
          have h2 : p₂.1 = p₂.2 := by
            by_contra hne
            exact hp2.2 (Finset.mem_filter.mpr ⟨hp2.1, hne⟩)
          exact Prod.ext heq (h1.symm.trans (heq.trans h2))
      _ = θ.K := permRowSet_card hP
  have hD_ge : θ.K * θ.K - θ.K ≤ D.card := by
    have hDsub : D ⊆ permRowSet P ×ˢ permRowSet Q := Finset.filter_subset _ _
    have hsum := Finset.card_sdiff_add_card_eq_card hDsub
    rw [Finset.card_product, permRowSet_card hP, permRowSet_card hQ] at hsum
    omega
  let fixedP : Finset (Fin θ.m) :=
    (coreFixedSet θ P Q).image fun k ↦ Fin.castLE θ.K_le_m k
  have hfixedP_sub : fixedP ⊆ permRowSet P := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    exact mem_permRowSet_iff.mpr ⟨_, ((mem_coreFixedSet_iff θ P Q k).mp hk).1⟩
  have hfixedP_card : fixedP.card = coreFixedCount θ P Q := by
    refine (Finset.card_image_of_injective (coreFixedSet θ P Q) fun a b h ↦ ?_).trans
      (coreFixedCount_def θ P Q).symm
    exact Fin.ext (congrArg (Fin.val : Fin θ.m → ℕ) h)
  have hC_le : C.card ≤ θ.K - coreFixedCount θ P Q := by
    have hle : C.card ≤ (permRowSet P \ fixedP).card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      · obtain ⟨hpProd, hne, hmap⟩ := Finset.mem_filter.mp hp
        have hp12 := Finset.mem_product.mp hpProd
        split_ifs at hmap
        refine Finset.mem_sdiff.mpr ⟨hp12.1, fun hmem ↦ ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨k, hk, hpk⟩
        obtain ⟨hP1, hQ1⟩ := (mem_coreFixedSet_iff θ P Q k).mp hk
        have hp1Q : p.1 ∈ permRowSet Q :=
          mem_permRowSet_iff.mpr ⟨Fin.castLE θ.K_le_n k, hpk ▸ hQ1⟩
        have hmP : permMap P hp12.1 = Fin.castLE θ.K_le_n k :=
          (permMap_eq_iff hP hp12.1 _).mpr (hpk ▸ hP1)
        have hmQ : permMap Q hp1Q = Fin.castLE θ.K_le_n k :=
          (permMap_eq_iff hQ hp1Q _).mpr (hpk ▸ hQ1)
        exact hne (permMap_injOn hQ hp1Q hp12.2 (hmQ.trans (hmP.symm.trans hmap)))
      · obtain ⟨hpProd₁, _, hmap₁⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hpProd₂, _, hmap₂⟩ := Finset.mem_filter.mp hp₂
        have hp12_1 := Finset.mem_product.mp hpProd₁
        have hp12_2 := Finset.mem_product.mp hpProd₂
        split_ifs at hmap₁
        split_ifs at hmap₂
        have hP1 : P p₁.1 (permMap P hp12_1.1) = 1 :=
          (permMap_eq_iff hP hp12_1.1 _).mp rfl
        have hP2 : P p₁.1 (permMap P hp12_2.1) = 1 := by
          rw [heq]
          exact (permMap_eq_iff hP hp12_2.1 _).mp rfl
        have hm : permMap Q hp12_1.2 = permMap Q hp12_2.2 :=
          hmap₁.symm.trans ((perm_row_unique hP hP1 hP2).trans hmap₂)
        exact Prod.ext heq (permMap_injOn hQ hp12_1.2 hp12_2.2 hm)
    rwa [Finset.card_sdiff_of_subset hfixedP_sub, permRowSet_card hP, hfixedP_card] at hle
  have hCsubD : C ⊆ D := fun p hp ↦ by
    obtain ⟨hpProd, hne, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpProd, hne⟩
  have hSPQ_eq : setSPQ P Q = D \ C := by
    ext p
    simp only [setSPQ, D, C, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨hpProd, hne, hmap⟩
      refine ⟨⟨hpProd, hne⟩, fun ⟨_, _, hmap'⟩ ↦ ?_⟩
      have hp12 := Finset.mem_product.mp hpProd
      split_ifs at hmap hmap'
      exact hmap hmap'
    · rintro ⟨⟨hpProd, hne⟩, hnot⟩
      have hp12 := Finset.mem_product.mp hpProd
      refine ⟨hpProd, hne, ?_⟩
      split_ifs
      intro heq
      apply hnot
      refine ⟨hpProd, hne, ?_⟩
      split_ifs
      exact heq
  have hD_card : D.card = (setSPQ P Q).card + C.card := by
    rw [hSPQ_eq, Finset.card_sdiff_add_card_eq_card hCsubD]
  have hK_le_sq : θ.K ≤ θ.K * θ.K := Nat.le_mul_self θ.K
  have h_nat : θ.K * θ.K - θ.K ≤ (setSPQ P Q).card + (θ.K - coreFixedCount θ P Q) := by
    omega
  have hK_le_fixed : coreFixedCount θ P Q ≤ θ.K := by
    have := coreFixedCount_add_le_K θ P Q
    omega
  have h_real : ((θ.K * θ.K - θ.K : ℕ) : ℝ) ≤
      ((setSPQ P Q).card : ℝ) + ((θ.K - coreFixedCount θ P Q : ℕ) : ℝ) := by
    exact_mod_cast h_nat
  rw [Nat.cast_sub hK_le_sq, Nat.cast_sub hK_le_fixed] at h_real
  push_cast at h_real
  linarith

/-- Lower cardinality bound `β = K^2 - 3 K + 2 t_{PQ} - |S|`. -/
@[expose] noncomputable def betaBound (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) : ℝ :=
  (θ.K : ℝ) ^ 2 - 3 * (θ.K : ℝ) + 2 * (coreFixedCount θ P Q : ℝ) - ((setSSame P Q).card : ℝ)

/-- Definitional equality for `betaBound`. -/
lemma betaBound_def (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) :
    betaBound θ P Q =
      (θ.K : ℝ) ^ 2 - 3 * (θ.K : ℝ) + 2 * (coreFixedCount θ P Q : ℝ) -
        ((setSSame P Q).card : ℝ) := rfl

/-- Upper cardinality bound `γ = K^2 - t_{PQ} - |S|`. -/
@[expose] noncomputable def gammaBound (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) : ℝ :=
  (θ.K : ℝ) ^ 2 - (coreFixedCount θ P Q : ℝ) - ((setSSame P Q).card : ℝ)

/-- Definitional equality for `gammaBound`. -/
lemma gammaBound_def (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) :
    gammaBound θ P Q =
      (θ.K : ℝ) ^ 2 - (coreFixedCount θ P Q : ℝ) - ((setSSame P Q).card : ℝ) := rfl

/-- Relationship `γ - β = 3 * (K - t_{PQ})`. -/
theorem gammaBound_sub_betaBound (θ : CorrelatedBernoulliParams)
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) :
    gammaBound θ P Q - betaBound θ P Q = 3 * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) := by
  rw [gammaBound_def, betaBound_def]
  ring

/-- Equation `(eqn:seven)`: `β ≤ |S_I \ (S ∪ S')| ≤ γ`. -/
theorem card_setSI_sdiff_bounds (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K) :
    betaBound θ P Q ≤ ((setSI θ \ (setSSame P Q ∪ setSSwap P Q)).card : ℝ) ∧
      ((setSI θ \ (setSSame P Q ∪ setSSwap P Q)).card : ℝ) ≤ gammaBound θ P Q := by
  have hsub := setSSame_union_setSSwap_subset_setSI (θ := θ) P Q
  have hdisj := setSSame_disjoint_setSSwap (θ := θ) P Q
  have hcard_sdiff : (setSI θ \ (setSSame P Q ∪ setSSwap P Q)).card +
      ((setSSame P Q).card + (setSSwap P Q).card) = (setSI θ).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hSI := setSI_card θ
  have hSwap := setSSwap_card_le θ hP (Q := Q)
  have hK_le_sq : θ.K ≤ θ.K * θ.K := Nat.le_mul_self θ.K
  have h_fixed_le : coreFixedCount θ P Q ≤ θ.K := by
    have := coreFixedCount_add_le_K θ P Q
    omega
  have hsdiff_r : ((setSI θ \ (setSSame P Q ∪ setSSwap P Q)).card : ℝ) =
      (θ.K : ℝ) ^ 2 - (θ.K : ℝ) - ((setSSame P Q).card : ℝ) - ((setSSwap P Q).card : ℝ) := by
    have hcast : ((setSI θ \ (setSSame P Q ∪ setSSwap P Q)).card : ℝ) +
        (((setSSame P Q).card : ℝ) + ((setSSwap P Q).card : ℝ)) = ((setSI θ).card : ℝ) := by
      exact_mod_cast hcard_sdiff
    rw [hSI, Nat.cast_sub hK_le_sq] at hcast
    push_cast at hcast
    linarith
  have hSwap_r : ((setSSwap P Q).card : ℝ) ≤ (θ.K : ℝ) - (coreFixedCount θ P Q : ℝ) := by
    have hcast : ((setSSwap P Q).card : ℝ) ≤ ((θ.K - coreFixedCount θ P Q : ℕ) : ℝ) := by
      exact_mod_cast hSwap
    rwa [Nat.cast_sub h_fixed_le] at hcast
  have ht_le_K : (coreFixedCount θ P Q : ℝ) ≤ (θ.K : ℝ) := by exact_mod_cast h_fixed_le
  rw [hsdiff_r, betaBound_def, gammaBound_def]
  constructor
  · linarith
  · have h0 : (0 : ℝ) ≤ ((setSSwap P Q).card : ℝ) := Nat.cast_nonneg _
    linarith

/-- Equation `(eqn:eight)`: `β ≤ |S_{PQ} \ (S ∪ S')| ≤ γ`. -/
theorem card_setSPQ_sdiff_bounds (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K) :
    betaBound θ P Q ≤ ((setSPQ P Q \ (setSSame P Q ∪ setSSwap P Q)).card : ℝ) ∧
      ((setSPQ P Q \ (setSSame P Q ∪ setSSwap P Q)).card : ℝ) ≤ gammaBound θ P Q := by
  have hsub := setSSame_union_setSSwap_subset_setSPQ (θ := θ) P Q
  have hdisj := setSSame_disjoint_setSSwap (θ := θ) P Q
  have hcard_sdiff : (setSPQ P Q \ (setSSame P Q ∪ setSSwap P Q)).card +
      ((setSSame P Q).card + (setSSwap P Q).card) = (setSPQ P Q).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hSPQ_le := setSPQ_card_le θ hP hQ
  have hSPQ_ge := setSPQ_card_ge θ hP hQ
  have hSwap := setSSwap_card_le θ hP (Q := Q)
  have h_fixed_le : coreFixedCount θ P Q ≤ θ.K := by
    have := coreFixedCount_add_le_K θ P Q
    omega
  have h_fixed_sq : coreFixedCount θ P Q ≤ θ.K * θ.K :=
    le_trans h_fixed_le (Nat.le_mul_self θ.K)
  have hsdiff_r : ((setSPQ P Q \ (setSSame P Q ∪ setSSwap P Q)).card : ℝ) =
      ((setSPQ P Q).card : ℝ) - ((setSSame P Q).card : ℝ) - ((setSSwap P Q).card : ℝ) := by
    have hcast : ((setSPQ P Q \ (setSSame P Q ∪ setSSwap P Q)).card : ℝ) +
        (((setSSame P Q).card : ℝ) + ((setSSwap P Q).card : ℝ)) = ((setSPQ P Q).card : ℝ) := by
      exact_mod_cast hcard_sdiff
    linarith
  have hSPQ_le_r : ((setSPQ P Q).card : ℝ) ≤ (θ.K : ℝ) ^ 2 - (coreFixedCount θ P Q : ℝ) := by
    have hcast : ((setSPQ P Q).card : ℝ) ≤ ((θ.K * θ.K - coreFixedCount θ P Q : ℕ) : ℝ) := by
      exact_mod_cast hSPQ_le
    rw [Nat.cast_sub h_fixed_sq] at hcast
    push_cast at hcast
    linarith
  have hSwap_r : ((setSSwap P Q).card : ℝ) ≤ (θ.K : ℝ) - (coreFixedCount θ P Q : ℝ) := by
    have hcast : ((setSSwap P Q).card : ℝ) ≤ ((θ.K - coreFixedCount θ P Q : ℕ) : ℝ) := by
      exact_mod_cast hSwap
    rwa [Nat.cast_sub h_fixed_le] at hcast
  rw [hsdiff_r, betaBound_def, gammaBound_def]
  constructor
  · linarith
  · have h0 : (0 : ℝ) ≤ ((setSSwap P Q).card : ℝ) := Nat.cast_nonneg _
    linarith

/-- Equation `(eqn:ten)`: `(1/2) (K - t_{PQ}) (K - 6) ≤ β`. -/
theorem betaBound_ge_half_mul (θ : CorrelatedBernoulliParams)
    {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K) :
    (1 / 2 : ℝ) * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) * ((θ.K : ℝ) - 6) ≤
      betaBound θ P Q := by
  have hS := setSSame_card_le θ hP hQ
  have h_fixed_le : coreFixedCount θ P Q ≤ θ.K := by
    have := coreFixedCount_add_le_K θ P Q
    omega
  have ht_le_K : (coreFixedCount θ P Q : ℝ) ≤ (θ.K : ℝ) := by exact_mod_cast h_fixed_le
  have ht0 : (0 : ℝ) ≤ (coreFixedCount θ P Q : ℝ) := Nat.cast_nonneg _
  rw [betaBound_def]
  have h1 : (3 / 4 : ℝ) * (θ.K : ℝ) ^ 2 - 3 * (θ.K : ℝ) + 3 * (coreFixedCount θ P Q : ℝ) -
      (1 / 2 : ℝ) * (θ.K : ℝ) * (coreFixedCount θ P Q : ℝ) -
      (1 / 4 : ℝ) * (coreFixedCount θ P Q : ℝ) ^ 2 ≤
      (θ.K : ℝ) ^ 2 - 3 * (θ.K : ℝ) + 2 * (coreFixedCount θ P Q : ℝ) -
      ((setSSame P Q).card : ℝ) := by
    linarith
  have h2 : (coreFixedCount θ P Q : ℝ) ^ 2 ≤ (θ.K : ℝ) ^ 2 := by nlinarith
  have h3 : (1 / 2 : ℝ) * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) * ((θ.K : ℝ) - 6) ≤
      (3 / 4 : ℝ) * (θ.K : ℝ) ^ 2 - 3 * (θ.K : ℝ) + 3 * (coreFixedCount θ P Q : ℝ) -
        (1 / 2 : ℝ) * (θ.K : ℝ) * (coreFixedCount θ P Q : ℝ) -
        (1 / 4 : ℝ) * (coreFixedCount θ P Q : ℝ) ^ 2 := by
    nlinarith
  linarith

/-- Equation `(eqn:gamma)`: for `8 ≤ θ.K` and `(P, Q) ≠ (I₀, I₀)`, we have `0 < β` and
`γ ≤ 2 β`. -/
theorem beta_pos_and_gamma_le_two_beta (θ : CorrelatedBernoulliParams)
    (hK : 8 ≤ θ.K) {P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ}
    (hP : P ∈ partialPermMatrices θ.m θ.n θ.K)
    (hQ : Q ∈ partialPermMatrices θ.m θ.n θ.K)
    (hne : (P, Q) ≠ (canonicalCoreMatrix θ.m θ.n θ.K, canonicalCoreMatrix θ.m θ.n θ.K)) :
    0 < betaBound θ P Q ∧ gammaBound θ P Q ≤ 2 * betaBound θ P Q := by
  have ht_lt : coreFixedCount θ P Q < θ.K := coreFixedCount_lt_K θ hP hQ hne
  have ht_le_pred : (coreFixedCount θ P Q : ℝ) ≤ (θ.K : ℝ) - 1 := by
    have : coreFixedCount θ P Q + 1 ≤ θ.K := ht_lt
    have hcast : (coreFixedCount θ P Q : ℝ) + 1 ≤ (θ.K : ℝ) := by exact_mod_cast this
    linarith
  have ht0 : (0 : ℝ) ≤ (coreFixedCount θ P Q : ℝ) := Nat.cast_nonneg _
  have hKr : (8 : ℝ) ≤ (θ.K : ℝ) := by exact_mod_cast hK
  have hbeta_ge := betaBound_ge_half_mul θ hP hQ
  have hbeta_pos : 0 < betaBound θ P Q := by
    have hdiff1 : (0 : ℝ) < (θ.K : ℝ) - (coreFixedCount θ P Q : ℝ) := by linarith
    have hdiff2 : (0 : ℝ) < (θ.K : ℝ) - 6 := by linarith
    have hmul : 0 < (1 / 2 : ℝ) * ((θ.K : ℝ) - (coreFixedCount θ P Q : ℝ)) * ((θ.K : ℝ) - 6) :=
      by positivity
    linarith
  have hS := setSSame_card_le θ hP hQ
  have hquad := quadratic_concave_min_endpoints (θ.K : ℝ) (coreFixedCount θ P Q : ℝ)
    ht0 ht_le_pred hKr
  have h2bg : 0 ≤ 2 * betaBound θ P Q - gammaBound θ P Q := by
    rw [betaBound_def, gammaBound_def]
    linarith
  exact ⟨hbeta_pos, by linarith⟩

end CardinalityBounds

end Papers.arxiv_2306_04016
