module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaïl Baaj, "Chebyshev distances
   associated to the second members of systems of Max-product/Lukasiewicz Fuzzy relational
   equations", arXiv:2302.08554 (v1), https://arxiv.org/abs/2302.08554v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08554.ChebyshevDistance
public import Papers.arxiv_2302_08554.Inequalities

/-!
# Analytical Chebyshev Distance Formulas for $\max$-Product and $\max$-Łukasiewicz Systems

This module formalizes Section 4 of Ismaïl Baaj, "Chebyshev distances associated to the second
members of systems of Max-product/Lukasiewicz Fuzzy relational equations" (`arXiv:2302.08554v1`),
deriving explicit closed-form expressions for the Chebyshev distance $\Delta(A, b)$ in terms of
the entries of $A \in [0, 1]^{n \times m}$ and $b \in [0, 1]^n$:

1. **Row and entry decomposition (Section 4 Notation)**:
   For a continuous t-norm $T$, row index $i$, and column index $j$,
   $$K_i = \{\delta \in [0, 1] \mid \underline{b}(\delta)_i \le F(\overline{b}(\delta))_i\}
     = \bigcup_{1 \le j \le m} W_{ij}^T,$$
   where
   $W_{ij}^T = \{\delta \in [0, 1] \mid \underline{b}(\delta)_i \le T(a_{ij}, \beta_j(\delta))\}$
   and $\beta_j(\delta) = \min_{1 \le k \le n} \mathcal{I}_T(a_{kj}, \overline{b}(\delta)_k)$.
2. **$\max$-product analytical formula (Section 4.1, Theorem 4)**:
   $$\Delta(T_P, A, b) = \max_{1 \le i \le n} \min_{1 \le j \le m} \max_{1 \le k \le n}
     \sigma_{GG}(a_{ij}, b_i, a_{kj}, b_k).$$
3. **$\max$-Łukasiewicz analytical formula (Section 4.2, Theorem 5)**:
   $$\Delta(T_L, A, b) = \max_{1 \le i \le n} \min_{1 \le j \le m} \max_{1 \le k \le n}
     \sigma_L(1 - a_{ij}, b_i, a_{kj}, b_k).$$

## Main declarations

- `rowFeasibleShiftSet`, `entryFeasibleShiftSet`,
  `mem_feasibleShiftSet_iff_forall_mem_rowFeasibleShiftSet`,
  `rowFeasibleShiftSet_eq_iUnion_entryFeasibleShiftSet`: row sets $K_i$ and entry sets $W_{ij}^T$.
- `chebyshevRowDistGG`, `chebyshevDistFormulaGG`, `mem_entryFeasibleShiftSet_product_iff`,
  `mem_rowFeasibleShiftSet_product_iff`, `mem_feasibleShiftSet_product_iff`,
  `chebyshevDist_product_eq`: Section 4.1 analytical formula and Theorem 4.
- `chebyshevRowDistL`, `chebyshevDistFormulaL`, `mem_entryFeasibleShiftSet_lukasiewicz_iff`,
  `mem_rowFeasibleShiftSet_lukasiewicz_iff`, `mem_feasibleShiftSet_lukasiewicz_iff`,
  `chebyshevDist_lukasiewicz_eq`: Section 4.2 analytical formula and Theorem 5.

## Source correspondence

From `main.tex` (Section 4.1–4.2):

- Section 4 Notation /  / : `rowFeasibleShiftSet`,
  `entryFeasibleShiftSet`, `mem_feasibleShiftSet_iff_forall_mem_rowFeasibleShiftSet`,
  `rowFeasibleShiftSet_eq_iUnion_entryFeasibleShiftSet`.
- : `mem_entryFeasibleShiftSet_product_iff`.
-  /  / : `chebyshevRowDistGG`,
  `chebyshevDistFormulaGG`, `mem_rowFeasibleShiftSet_product_iff`,
  `mem_feasibleShiftSet_product_iff`, `chebyshevDist_product_eq`.
- : `mem_entryFeasibleShiftSet_lukasiewicz_iff`.
-  /  / : `chebyshevRowDistL`,
  `chebyshevDistFormulaL`, `mem_rowFeasibleShiftSet_lukasiewicz_iff`,
  `mem_feasibleShiftSet_lukasiewicz_iff`, `chebyshevDist_lukasiewicz_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_08554

open unitInterval

/-! ### Row and entry feasible shift sets $K_i$ and $W_{ij}^T$ -/

section Decomposition

/-- The $i$-th row feasible shift set
$K_i = \{\delta \in [0, 1] \mid \underline{b}(\delta)_i \le F(\overline{b}(\delta))_i\}$. -/
def rowFeasibleShiftSet {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) (i : Fin n) :
    Set unitInterval :=
  {δ : unitInterval | lowerShiftVec b δ i ≤ consistencyOp T A (upperShiftVec b δ) i}

/-- Membership criterion for `rowFeasibleShiftSet`. -/
@[simp, grind =]
lemma mem_rowFeasibleShiftSet_iff {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval)
    (i : Fin n) (δ : unitInterval) :
    δ ∈ rowFeasibleShiftSet T A b i ↔
      lowerShiftVec b δ i ≤ consistencyOp T A (upperShiftVec b δ) i := Iff.rfl

/-- Global shift feasibility holds iff $\delta \in K_i$ for every row $i$. -/
lemma mem_feasibleShiftSet_iff_forall_mem_rowFeasibleShiftSet {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) (δ : unitInterval) :
    δ ∈ feasibleShiftSet T A b ↔ ∀ i : Fin n, δ ∈ rowFeasibleShiftSet T A b i := Iff.rfl

/-- The $(i, j)$-th entry feasible shift set
$W_{ij}^T = \{\delta \in [0, 1] \mid \underline{b}(\delta)_i \le T(a_{ij}, \beta_j(\delta))\}$,
where $\beta_j(\delta) = \bigsqcap_{k} \mathcal{I}_T(a_{kj}, \overline{b}(\delta)_k)$. -/
def entryFeasibleShiftSet {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval)
    (i : Fin n) (j : Fin m) : Set unitInterval :=
  {δ : unitInterval |
    lowerShiftVec b δ i ≤ T (A i j) (minResidProd T A (upperShiftVec b δ) j)}

/-- Membership criterion for `entryFeasibleShiftSet`. -/
@[simp, grind =]
lemma mem_entryFeasibleShiftSet_iff {n m : ℕ} (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval)
    (i : Fin n) (j : Fin m) (δ : unitInterval) :
    δ ∈ entryFeasibleShiftSet T A b i j ↔
      lowerShiftVec b δ i ≤ T (A i j) (minResidProd T A (upperShiftVec b δ) j) := Iff.rfl

/-- Union decomposition $K_i = \bigcup_{1 \le j \le m} W_{ij}^T$. -/
theorem rowFeasibleShiftSet_eq_iUnion_entryFeasibleShiftSet {n m : ℕ} [NeZero m] (T : TNorm)
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) (i : Fin n) :
    rowFeasibleShiftSet T A b i = ⋃ j : Fin m, entryFeasibleShiftSet T A b i j := by
  ext δ
  simp only [mem_rowFeasibleShiftSet_iff, consistencyOp_eq_maxTProd_minResidProd,
    maxTProd_apply_eq_sup', Finset.le_sup'_iff Finset.univ_nonempty, Finset.mem_univ, true_and,
    Set.mem_iUnion, mem_entryFeasibleShiftSet_iff]

private lemma monotone_map_finset_inf' {ι α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) {s : Finset ι} (hs : s.Nonempty) (g : ι → α) :
    f (s.inf' hs g) = s.inf' hs (fun k ↦ f (g k)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs' ih => simp only [Finset.inf'_cons hs', hf.map_min, ih]

end Decomposition

/-! ### Section 4.1: Analytical formula for $\max$-product systems $A \Box_{T_P}^{\max} x = b$ -/

section MaxProductFormula

/-- Characterization of $W_{ij}^{T_P}$ via $\sigma_{GG}$. -/
theorem mem_entryFeasibleShiftSet_product_iff {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval)
    (i : Fin n) (j : Fin m) (δ : unitInterval) :
    δ ∈ entryFeasibleShiftSet TNorm.product A b i j ↔
      ∀ k : Fin n, sigmaGG (A i j) (b i) (A k j) (b k) ≤ δ := by
  simp only [mem_entryFeasibleShiftSet_iff, lowerShiftVec_apply,
    minResidProd_apply_eq_inf' TNorm.product A (upperShiftVec b δ) j, upperShiftVec_apply]
  rw [monotone_map_finset_inf' (TNorm.product.mono_right (A i j)) Finset.univ_nonempty,
    Finset.le_inf'_iff Finset.univ_nonempty]
  simp only [Finset.mem_univ, forall_true_left, lowerShift_le_product_resid_upperShift_iff]

/-- Row-wise minimax term
$\delta_i = \min_{1 \le j \le m} \max_{1 \le k \le n} \sigma_{GG}(a_{ij}, b_i, a_{kj}, b_k)$. -/
noncomputable def chebyshevRowDistGG {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval)
    (i : Fin n) : unitInterval :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin m ↦
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
      sigmaGG (A i j) (b i) (A k j) (b k)

/-- Explicit analytical formula
$\max_{1 \le i \le n} \min_{1 \le j \le m} \max_{1 \le k \le n}
\sigma_{GG}(a_{ij}, b_i, a_{kj}, b_k)$ for the $\max$-product Chebyshev distance. -/
noncomputable def chebyshevDistFormulaGG {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) : unitInterval :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ chebyshevRowDistGG A b i

/-- Characterization of $K_i$ for $T = T_P$: $\delta \in K_i \iff \delta_i \le \delta$. -/
theorem mem_rowFeasibleShiftSet_product_iff {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval)
    (i : Fin n) (δ : unitInterval) :
    δ ∈ rowFeasibleShiftSet TNorm.product A b i ↔ chebyshevRowDistGG A b i ≤ δ := by
  rw [rowFeasibleShiftSet_eq_iUnion_entryFeasibleShiftSet]
  simp only [Set.mem_iUnion, mem_entryFeasibleShiftSet_product_iff]
  have hsup : ∀ j : Fin m,
      (∀ k : Fin n, sigmaGG (A i j) (b i) (A k j) (b k) ≤ δ) ↔
        (Finset.univ.sup' Finset.univ_nonempty
          fun k : Fin n ↦ sigmaGG (A i j) (b i) (A k j) (b k)) ≤ δ := by
    intro j
    rw [Finset.sup'_le_iff Finset.univ_nonempty]
    simp
  simp_rw [hsup]
  rw [chebyshevRowDistGG, Finset.inf'_le_iff Finset.univ_nonempty]
  simp

/-- Global shift feasibility for $T = T_P$:
$\underline{b}(\delta) \le F(\overline{b}(\delta)) \iff
\text{chebyshevDistFormulaGG}(A, b) \le \delta$. -/
theorem mem_feasibleShiftSet_product_iff {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) (δ : unitInterval) :
    δ ∈ feasibleShiftSet TNorm.product A b ↔ chebyshevDistFormulaGG A b ≤ δ := by
  rw [mem_feasibleShiftSet_iff_forall_mem_rowFeasibleShiftSet]
  simp_rw [mem_rowFeasibleShiftSet_product_iff]
  rw [chebyshevDistFormulaGG, Finset.sup'_le_iff Finset.univ_nonempty]
  simp

/-- **Theorem 4**: For any matrix $A \in [0, 1]^{n \times m}$ and vector
$b \in [0, 1]^n$ ($n, m \ge 1$), the Chebyshev distance associated to the second member $b$ of the
$\max$-product system $A \Box_{T_P}^{\max} x = b$ is
$$\Delta(T_P, A, b) = \max_{1 \le i \le n} \min_{1 \le j \le m} \max_{1 \le k \le n}
  \sigma_{GG}(a_{ij}, b_i, a_{kj}, b_k).$$ -/
theorem chebyshevDist_product_eq {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    chebyshevDist TNorm.product A b = chebyshevDistFormulaGG A b := by
  apply le_antisymm
  · exact (chebyshevDist_le_iff_mem_feasibleShiftSet TNorm.product
      TNorm.continuous_product A b _).mpr
      ((mem_feasibleShiftSet_product_iff A b _).mpr le_rfl)
  · exact (mem_feasibleShiftSet_product_iff A b _).mp
      (isLeast_feasibleShiftSet_chebyshevDist TNorm.product
        TNorm.continuous_product A b).1

end MaxProductFormula

/-! ### Section 4.2: Analytical formula for $\max$-Łukasiewicz systems
$A \Box_{T_L}^{\max} x = b$ -/

section MaxLukasiewiczFormula

/-- Characterization of $W_{ij}^{T_L}$ via $\sigma_L$. -/
theorem mem_entryFeasibleShiftSet_lukasiewicz_iff {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval)
    (i : Fin n) (j : Fin m) (δ : unitInterval) :
    δ ∈ entryFeasibleShiftSet TNorm.lukasiewicz A b i j ↔
      ∀ k : Fin n, sigmaL (unitInterval.symm (A i j)) (b i) (A k j) (b k) ≤ δ := by
  simp only [mem_entryFeasibleShiftSet_iff, lowerShiftVec_apply,
    minResidProd_apply_eq_inf' TNorm.lukasiewicz A (upperShiftVec b δ) j, upperShiftVec_apply]
  rw [monotone_map_finset_inf' (TNorm.lukasiewicz.mono_right (A i j)) Finset.univ_nonempty,
    Finset.le_inf'_iff Finset.univ_nonempty]
  have hsymm : unitInterval.symm (unitInterval.symm (A i j)) = A i j :=
    unitInterval.symm_symm (A i j)
  simp only [Finset.mem_univ, forall_true_left, ← lowerShift_le_lukasiewicz_resid_upperShift_iff,
    hsymm]

/-- Row-wise minimax term
$\delta_i = \min_{1 \le j \le m} \max_{1 \le k \le n}
\sigma_L(1 - a_{ij}, b_i, a_{kj}, b_k)$. -/
noncomputable def chebyshevRowDistL {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval)
    (i : Fin n) : unitInterval :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin m ↦
    Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
      sigmaL (unitInterval.symm (A i j)) (b i) (A k j) (b k)

/-- Explicit analytical formula
$\max_{1 \le i \le n} \min_{1 \le j \le m} \max_{1 \le k \le n}
\sigma_L(1 - a_{ij}, b_i, a_{kj}, b_k)$ for the $\max$-Łukasiewicz Chebyshev distance. -/
noncomputable def chebyshevDistFormulaL {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) : unitInterval :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ chebyshevRowDistL A b i

/-- Characterization of $K_i$ for $T = T_L$: $\delta \in K_i \iff \delta_i \le \delta$. -/
theorem mem_rowFeasibleShiftSet_lukasiewicz_iff {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval)
    (i : Fin n) (δ : unitInterval) :
    δ ∈ rowFeasibleShiftSet TNorm.lukasiewicz A b i ↔ chebyshevRowDistL A b i ≤ δ := by
  rw [rowFeasibleShiftSet_eq_iUnion_entryFeasibleShiftSet]
  simp only [Set.mem_iUnion, mem_entryFeasibleShiftSet_lukasiewicz_iff]
  have hsup : ∀ j : Fin m,
      (∀ k : Fin n, sigmaL (unitInterval.symm (A i j)) (b i) (A k j) (b k) ≤ δ) ↔
        (Finset.univ.sup' Finset.univ_nonempty
          fun k : Fin n ↦ sigmaL (unitInterval.symm (A i j)) (b i) (A k j) (b k)) ≤ δ := by
    intro j
    rw [Finset.sup'_le_iff Finset.univ_nonempty]
    simp
  simp_rw [hsup]
  rw [chebyshevRowDistL, Finset.inf'_le_iff Finset.univ_nonempty]
  simp

/-- Global shift feasibility for $T = T_L$:
$\underline{b}(\delta) \le F(\overline{b}(\delta)) \iff
\text{chebyshevDistFormulaL}(A, b) \le \delta$. -/
theorem mem_feasibleShiftSet_lukasiewicz_iff {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) (δ : unitInterval) :
    δ ∈ feasibleShiftSet TNorm.lukasiewicz A b ↔ chebyshevDistFormulaL A b ≤ δ := by
  rw [mem_feasibleShiftSet_iff_forall_mem_rowFeasibleShiftSet]
  simp_rw [mem_rowFeasibleShiftSet_lukasiewicz_iff]
  rw [chebyshevDistFormulaL, Finset.sup'_le_iff Finset.univ_nonempty]
  simp

/-- **Theorem 5**: For any matrix $A \in [0, 1]^{n \times m}$ and vector
$b \in [0, 1]^n$ ($n, m \ge 1$), the Chebyshev distance associated to the second member $b$ of the
$\max$-Łukasiewicz system $A \Box_{T_L}^{\max} x = b$ is
$$\Delta(T_L, A, b) = \max_{1 \le i \le n} \min_{1 \le j \le m} \max_{1 \le k \le n}
  \sigma_L(1 - a_{ij}, b_i, a_{kj}, b_k).$$ -/
theorem chebyshevDist_lukasiewicz_eq {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) unitInterval) (b : Fin n → unitInterval) :
    chebyshevDist TNorm.lukasiewicz A b = chebyshevDistFormulaL A b := by
  apply le_antisymm
  · exact (chebyshevDist_le_iff_mem_feasibleShiftSet TNorm.lukasiewicz
      TNorm.continuous_lukasiewicz A b _).mpr
      ((mem_feasibleShiftSet_lukasiewicz_iff A b _).mpr le_rfl)
  · exact (mem_feasibleShiftSet_lukasiewicz_iff A b _).mp
      (isLeast_feasibleShiftSet_chebyshevDist TNorm.lukasiewicz
        TNorm.continuous_lukasiewicz A b).1

end MaxLukasiewiczFormula

end Papers.arxiv_2302_08554
