module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhen Li, Yang Tang, Yongqing Fan, and
Tingwen Huang, "Formation Control with Unknown Directions and General Coupling Coefficients",
arXiv:2306.02132 (v1), https://arxiv.org/abs/2306.02132v1. Original paper copyright (c) 2023
Zhen Li, Yang Tang, Yongqing Fan, and Tingwen Huang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPhi.OneNorm

/-!
# Signed Digraphs, General Coupling Matrices, and Ergodic Coefficients

Formalization of Subsection II-A (signed graphs, neighbor sharing, general stochastic matrices,
and $\mathbb{S}_\beta$), the general coupling-weight regime of Subsection II-B, and the
ergodic-coefficient contraction estimates of Appendix III–IV of Zhen Li, Yang Tang, Yongqing Fan,
and Tingwen Huang, *Formation Control with Unknown Directions and General Coupling Coefficients*
(`arXiv:2306.02132v1`), proved under standard Lean axioms.

- **Signed directed graphs**: `posEdgeSet`, `negEdgeSet`, `signedEdgeSet`,
  `inNeighborSet`, `IsNeighborShared`, `IsStrictNeighborShared`, `posUndirectedGraph`,
  `preconnected_posUndirectedGraph_of_isNeighborShared`.
- **General coupling matrices**: `IsGeneralCouplingMatrix` and projection lemmas.
- **General stochastic matrices and ergodic coefficients** (`\label{S21}`, `\label{eql31}`–
  `\label{eql33}`): `generalStochastic`, `ergodicCoeff`,
  `ergodicCoeff_eq_dobrushinCoeff`, `generalStochasticBeta`,
  `generalStochasticBeta_zero_eq_rowStochastic`, `one_sub_outLaplacian_mem_generalStochasticBeta`,
  `ergodicCoeff_one_sub_outLaplacian_le`.
- **Operator-norm bridges**: `maxColL1Norm_eq_sup'`, `norm_mulVec_le_maxRowL1Norm`,
  `sum_abs_mulVec_le_maxColL1Norm`, `maxColL1Norm_outLaplacian_transpose_kronecker_le`.
- **Source discrepancies (`arXiv:2306.02132v1`)**: Subsection II-A prints $\ell^{ii} = -\sum_j
  a^{ij}$ and
  $(i, j) \in \mathcal{E}$ for $a^{ij} \neq 0$, whereas Subsection II-B uses `Matrix.outLaplacian`
  ($\ell^{ii} = +\sum_{j \neq i} a^{ij}$) and `inNeighborSet` ($(j, i) \in \mathcal{E}$);
  `IsGeneralCouplingMatrix` writes $-\beta \le \sum_{j : a^{ij} < 0} a^{ij}$ unconditionally so
  rows without negative incoming arcs (including $\beta = 0$) are admitted, and proves
  `IsGeneralCouplingMatrix.sum_neg_mem_Ico` when at least one negative arc exists.
-/

public section

namespace Papers.arxiv_2306_02132

open Matrix
open scoped Kronecker NNReal

/-! ### 1. Signed Directed Graphs and Neighbor Sharing -/

section SignedDigraph
variable {ι : Type*}

/-- Positive edge set $\mathcal{E}^+$: `(j, i) ∈ posEdgeSet A` iff `j ≠ i` and `0 < A i j`. -/
@[expose] def posEdgeSet (A : Matrix ι ι ℝ) : Set (ι × ι) :=
  {e | e.1 ≠ e.2 ∧ 0 < A e.2 e.1}

/-- Definitional expansion of `posEdgeSet`. -/
theorem posEdgeSet_def (A : Matrix ι ι ℝ) :
    posEdgeSet A = {e | e.1 ≠ e.2 ∧ 0 < A e.2 e.1} := rfl

/-- Membership characterization for `posEdgeSet`. -/
@[simp, grind =] theorem mem_posEdgeSet_iff (A : Matrix ι ι ℝ) (e : ι × ι) :
    e ∈ posEdgeSet A ↔ e.1 ≠ e.2 ∧ 0 < A e.2 e.1 := Iff.rfl

/-- Negative edge set $\mathcal{E}^-$: `(j, i) ∈ negEdgeSet A` iff `j ≠ i` and `A i j < 0`. -/
@[expose] def negEdgeSet (A : Matrix ι ι ℝ) : Set (ι × ι) :=
  {e | e.1 ≠ e.2 ∧ A e.2 e.1 < 0}

/-- Definitional expansion of `negEdgeSet`. -/
theorem negEdgeSet_def (A : Matrix ι ι ℝ) :
    negEdgeSet A = {e | e.1 ≠ e.2 ∧ A e.2 e.1 < 0} := rfl

/-- Membership characterization for `negEdgeSet`. -/
@[simp, grind =] theorem mem_negEdgeSet_iff (A : Matrix ι ι ℝ) (e : ι × ι) :
    e ∈ negEdgeSet A ↔ e.1 ≠ e.2 ∧ A e.2 e.1 < 0 := Iff.rfl

/-- Signed edge set $\mathcal{E} = \mathcal{E}^+ \cup \mathcal{E}^-$ of `A`. -/
@[expose] def signedEdgeSet (A : Matrix ι ι ℝ) : Set (ι × ι) :=
  posEdgeSet A ∪ negEdgeSet A

/-- Definitional expansion of `signedEdgeSet`. -/
theorem signedEdgeSet_def (A : Matrix ι ι ℝ) :
    signedEdgeSet A = posEdgeSet A ∪ negEdgeSet A := rfl

/-- An ordered pair `e = (j, i)` belongs to `signedEdgeSet A` iff `j ≠ i` and `A i j ≠ 0`. -/
@[simp, grind =] theorem mem_signedEdgeSet_iff (A : Matrix ι ι ℝ) (e : ι × ι) :
    e ∈ signedEdgeSet A ↔ e.1 ≠ e.2 ∧ A e.2 e.1 ≠ 0 := by
  simp only [signedEdgeSet_def, Set.mem_union, mem_posEdgeSet_iff, mem_negEdgeSet_iff,
    ← and_or_left, ne_iff_lt_or_gt, or_comm]

/-- The positive and negative edge sets of `A` are disjoint. -/
theorem disjoint_posEdgeSet_negEdgeSet (A : Matrix ι ι ℝ) :
    Disjoint (posEdgeSet A) (negEdgeSet A) :=
  Set.disjoint_left.mpr fun _ hp hn ↦ lt_asymm hp.2 hn.2

/-- Signed in-neighbor set $\mathcal{N}^i = \{j \mid (j, i) \in \mathcal{E}\}$ of vertex `i`. -/
@[expose] def inNeighborSet (A : Matrix ι ι ℝ) (i : ι) : Set ι :=
  {j | (j, i) ∈ signedEdgeSet A}

/-- Definitional expansion of `inNeighborSet`. -/
theorem inNeighborSet_def (A : Matrix ι ι ℝ) (i : ι) :
    inNeighborSet A i = {j | (j, i) ∈ signedEdgeSet A} := rfl

/-- Membership characterization for `inNeighborSet`. -/
@[simp, grind =] theorem mem_inNeighborSet_iff (A : Matrix ι ι ℝ) (i j : ι) :
    j ∈ inNeighborSet A i ↔ j ≠ i ∧ A i j ≠ 0 :=
  mem_signedEdgeSet_iff A (j, i)

/-- A signed directed graph `A` is *neighbor shared* if every distinct `p ≠ q` has a common
positive in-neighbor `i` (allowing `i = p` or `i = q`). -/
@[expose] def IsNeighborShared (A : Matrix ι ι ℝ) : Prop :=
  ∀ ⦃p q : ι⦄, p ≠ q →
    ∃ i : ι, (p ≠ i → (i, p) ∈ posEdgeSet A) ∧ (q ≠ i → (i, q) ∈ posEdgeSet A)

/-- Definitional expansion of `IsNeighborShared`. -/
theorem isNeighborShared_def (A : Matrix ι ι ℝ) :
    IsNeighborShared A ↔
      ∀ ⦃p q : ι⦄, p ≠ q →
        ∃ i : ι, (p ≠ i → (i, p) ∈ posEdgeSet A) ∧ (q ≠ i → (i, q) ∈ posEdgeSet A) :=
  Iff.rfl

/-- Simplified entrywise characterization of `IsNeighborShared`. -/
@[simp, grind =] theorem isNeighborShared_iff {A : Matrix ι ι ℝ} :
    IsNeighborShared A ↔
      ∀ ⦃p q : ι⦄, p ≠ q → ∃ i : ι, (p ≠ i → 0 < A p i) ∧ (q ≠ i → 0 < A q i) := by
  simp only [isNeighborShared_def, mem_posEdgeSet_iff]
  refine ⟨fun h p q hpq ↦ ?_, fun h p q hpq ↦ ?_⟩
  · obtain ⟨i, hp, hq⟩ := h hpq
    exact ⟨i, fun hpi ↦ (hp hpi).2, fun hqi ↦ (hq hqi).2⟩
  · obtain ⟨i, hp, hq⟩ := h hpq
    exact ⟨i, fun hpi ↦ ⟨hpi.symm, hp hpi⟩, fun hqi ↦ ⟨hqi.symm, hq hqi⟩⟩

/-- Strict neighbor-sharing: every `p ≠ q` has a vertex `i ∉ {p, q}` with positive arcs to both. -/
@[expose] def IsStrictNeighborShared (A : Matrix ι ι ℝ) : Prop :=
  ∀ ⦃p q : ι⦄, p ≠ q →
    ∃ i : ι, p ≠ i ∧ q ≠ i ∧ (i, p) ∈ posEdgeSet A ∧ (i, q) ∈ posEdgeSet A

/-- Definitional expansion of `IsStrictNeighborShared`. -/
theorem isStrictNeighborShared_def (A : Matrix ι ι ℝ) :
    IsStrictNeighborShared A ↔
      ∀ ⦃p q : ι⦄, p ≠ q →
        ∃ i : ι, p ≠ i ∧ q ≠ i ∧ (i, p) ∈ posEdgeSet A ∧ (i, q) ∈ posEdgeSet A :=
  Iff.rfl

/-- Simplified entrywise characterization of `IsStrictNeighborShared`. -/
@[simp, grind =] theorem isStrictNeighborShared_iff {A : Matrix ι ι ℝ} :
    IsStrictNeighborShared A ↔
      ∀ ⦃p q : ι⦄, p ≠ q → ∃ i : ι, p ≠ i ∧ q ≠ i ∧ 0 < A p i ∧ 0 < A q i := by
  simp only [isStrictNeighborShared_def, mem_posEdgeSet_iff]
  refine ⟨fun h p q hpq ↦ ?_, fun h p q hpq ↦ ?_⟩
  · obtain ⟨i, hpi, hqi, hp, hq⟩ := h hpq
    exact ⟨i, hpi, hqi, hp.2, hq.2⟩
  · obtain ⟨i, hpi, hqi, hp, hq⟩ := h hpq
    exact ⟨i, hpi, hqi, ⟨hpi.symm, hp⟩, ⟨hqi.symm, hq⟩⟩

/-- Strict neighbor-sharing implies neighbor-sharing. -/
theorem isNeighborShared_of_strict {A : Matrix ι ι ℝ}
    (h : IsStrictNeighborShared A) : IsNeighborShared A := by
  rw [isNeighborShared_def]
  intro p q hpq
  obtain ⟨i, _, _, hip, hiq⟩ := h hpq
  exact ⟨i, fun _ ↦ hip, fun _ ↦ hiq⟩

/-- Underlying simple graph generated by `posEdgeSet A`. -/
@[expose] def posUndirectedGraph (A : Matrix ι ι ℝ) : SimpleGraph ι :=
  SimpleGraph.fromRel (fun p q ↦ (p, q) ∈ posEdgeSet A)

/-- Definitional expansion of `posUndirectedGraph`. -/
theorem posUndirectedGraph_def (A : Matrix ι ι ℝ) :
    posUndirectedGraph A = SimpleGraph.fromRel (fun p q ↦ (p, q) ∈ posEdgeSet A) := rfl

/-- Adjacency characterization for `posUndirectedGraph`. -/
@[simp, grind =] theorem posUndirectedGraph_adj (A : Matrix ι ι ℝ) (p q : ι) :
    (posUndirectedGraph A).Adj p q ↔ p ≠ q ∧ (0 < A q p ∨ 0 < A p q) := by
  simp only [posUndirectedGraph_def, SimpleGraph.fromRel_adj, mem_posEdgeSet_iff]
  grind

/-- Every neighbor-shared matrix has a preconnected positive underlying simple graph. -/
theorem preconnected_posUndirectedGraph_of_isNeighborShared {A : Matrix ι ι ℝ}
    (h : IsNeighborShared A) : (posUndirectedGraph A).Preconnected := by
  intro p q
  by_cases hpq : p = q
  · subst hpq; exact .refl _
  · obtain ⟨i, hip, hiq⟩ := h hpq
    have hpi : (posUndirectedGraph A).Reachable p i := by
      by_cases hne : p = i
      · subst hne; exact .refl _
      · exact SimpleGraph.Adj.reachable (by rw [posUndirectedGraph_adj]; exact ⟨hne,
        Or.inr (hip hne).2⟩)
    have hiq' : (posUndirectedGraph A).Reachable i q := by
      by_cases hne : q = i
      · subst hne; exact .refl _
      · exact SimpleGraph.Adj.reachable (by rw [posUndirectedGraph_adj]; exact ⟨Ne.symm hne,
        Or.inl (hiq hne).2⟩)
    exact hpi.trans hiq'

end SignedDigraph

/-! ### 2. General Coupling Matrices -/

section GeneralCoupling
variable {ι : Type*} [Fintype ι]

/-- General signed coupling-weight conditions with `α ∈ (0, 1 / 2]` and `β ∈ [0, α / 2)`. -/
@[expose] def IsGeneralCouplingMatrix (α β : ℝ) (A : Matrix ι ι ℝ) : Prop :=
  α ∈ Set.Ioc 0 (1 / 2) ∧ β ∈ Set.Ico 0 (α / 2) ∧ (∀ i, A i i = 0) ∧
    (∀ i j, 0 < A i j → A i j ∈ Set.Ico α 1) ∧
    (∀ i, (∑ j with 0 < A i j, A i j) ≤ 1 - α) ∧
    (∀ i, -β ≤ ∑ j with A i j < 0, A i j)

/-- Definitional expansion of `IsGeneralCouplingMatrix`. -/
theorem isGeneralCouplingMatrix_def (α β : ℝ) (A : Matrix ι ι ℝ) :
    IsGeneralCouplingMatrix α β A ↔
      α ∈ Set.Ioc 0 (1 / 2) ∧ β ∈ Set.Ico 0 (α / 2) ∧ (∀ i, A i i = 0) ∧
        (∀ i j, 0 < A i j → A i j ∈ Set.Ico α 1) ∧
        (∀ i, (∑ j with 0 < A i j, A i j) ≤ 1 - α) ∧
        (∀ i, -β ≤ ∑ j with A i j < 0, A i j) :=
  Iff.rfl

/-- Characterization of `IsGeneralCouplingMatrix`. -/
theorem isGeneralCouplingMatrix_iff {α β : ℝ} {A : Matrix ι ι ℝ} :
    IsGeneralCouplingMatrix α β A ↔
      α ∈ Set.Ioc 0 (1 / 2) ∧ β ∈ Set.Ico 0 (α / 2) ∧ (∀ i, A i i = 0) ∧
        (∀ i j, 0 < A i j → A i j ∈ Set.Ico α 1) ∧
        (∀ i, (∑ j with 0 < A i j, A i j) ≤ 1 - α) ∧
        (∀ i, -β ≤ ∑ j with A i j < 0, A i j) :=
  Iff.rfl

namespace IsGeneralCouplingMatrix
variable {α β : ℝ} {A : Matrix ι ι ℝ}

/-- Positive threshold `α` lies in `(0, 1 / 2]`. -/
theorem alpha_mem_Ioc (hA : IsGeneralCouplingMatrix α β A) : α ∈ Set.Ioc 0 (1 / 2) := hA.1

/-- Negative budget `β` lies in `[0, α / 2)`. -/
theorem beta_mem_Ico (hA : IsGeneralCouplingMatrix α β A) : β ∈ Set.Ico 0 (α / 2) := hA.2.1

/-- Positive threshold `α` is strictly positive. -/
theorem alpha_pos (hA : IsGeneralCouplingMatrix α β A) : 0 < α := hA.1.1

/-- Positive threshold `α` is at most `1 / 2`. -/
theorem alpha_le_half (hA : IsGeneralCouplingMatrix α β A) : α ≤ 1 / 2 := hA.1.2

/-- Negative budget `β` is nonnegative. -/
theorem beta_nonneg (hA : IsGeneralCouplingMatrix α β A) : 0 ≤ β := hA.2.1.1

/-- Negative budget `β` is strictly less than `α / 2`. -/
theorem beta_lt_half_alpha (hA : IsGeneralCouplingMatrix α β A) : β < α / 2 := hA.2.1.2

/-- Diagonal entries of a general coupling matrix vanish. -/
theorem diag_eq_zero (hA : IsGeneralCouplingMatrix α β A) (i : ι) : A i i = 0 := hA.2.2.1 i

/-- Every strictly positive entry of `A` lies in `[α, 1)`. -/
theorem mem_Ico_of_pos (hA : IsGeneralCouplingMatrix α β A) {i j : ι} (hij : 0 < A i j) :
    A i j ∈ Set.Ico α 1 := hA.2.2.2.1 i j hij

/-- Sum of strictly positive entries in row `i` is bounded above by `1 - α`. -/
theorem sum_pos_le (hA : IsGeneralCouplingMatrix α β A) (i : ι) :
    (∑ j with 0 < A i j, A i j) ≤ 1 - α := hA.2.2.2.2.1 i

/-- Sum of strictly negative entries in row `i` is bounded below by `-β`. -/
theorem neg_beta_le_sum_neg (hA : IsGeneralCouplingMatrix α β A) (i : ι) :
    -β ≤ ∑ j with A i j < 0, A i j := hA.2.2.2.2.2 i

/-- When row `i` has a positive entry, its positive entry sum lies in `[α, 1 - α]`. -/
theorem sum_pos_mem_Icc (hA : IsGeneralCouplingMatrix α β A) {i : ι} (hpos : ∃ j, 0 < A i j) :
    (∑ j with 0 < A i j, A i j) ∈ Set.Icc α (1 - α) := by
  obtain ⟨j₀, hj₀⟩ := hpos
  refine ⟨?_, hA.sum_pos_le i⟩
  calc α ≤ A i j₀ := (hA.mem_Ico_of_pos hj₀).1
    _ ≤ ∑ j with 0 < A i j, A i j :=
      Finset.single_le_sum (fun j hj ↦ (Finset.mem_filter.mp hj).2.le)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩)

/-- When row `i` has a negative entry, its negative entry sum lies in `[-β, 0)`. -/
theorem sum_neg_mem_Ico (hA : IsGeneralCouplingMatrix α β A) {i : ι} (hneg : ∃ j, A i j < 0) :
    (∑ j with A i j < 0, A i j) ∈ Set.Ico (-β) 0 := by
  obtain ⟨j₀, hj₀⟩ := hneg
  exact ⟨hA.neg_beta_le_sum_neg i, Finset.sum_neg (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩⟩

/-- Under `IsGeneralCouplingMatrix α β A`, the gap `α - 2 * β` is strictly positive. -/
theorem alpha_sub_two_mul_beta_pos (hA : IsGeneralCouplingMatrix α β A) : 0 < α - 2 * β := by
  linarith [hA.beta_lt_half_alpha]

/-- Under `IsGeneralCouplingMatrix α β A`, the contraction bound `1 - α + 2 * β` is `< 1`. -/
theorem one_sub_alpha_add_two_mul_beta_lt_one (hA : IsGeneralCouplingMatrix α β A) :
    1 - α + 2 * β < 1 := by
  linarith [hA.beta_lt_half_alpha]

end IsGeneralCouplingMatrix
end GeneralCoupling

/-! ### 3. General Stochastic Matrices, $\mathbb{S}_\beta$, and Ergodic Coefficients -/

section GeneralStochastic

/-- Submonoid of general (possibly signed) row-stochastic matrices `{M | M *ᵥ 1 = 1}`. -/
@[expose] def generalStochastic (R ι : Type*) [Fintype ι] [DecidableEq ι] [Semiring R] :
    Submonoid (Matrix ι ι R) where
  carrier := {M | M *ᵥ 1 = 1}
  mul_mem' {M N} hM hN := by change (M * N) *ᵥ 1 = 1; rw [← mulVec_mulVec, hN, hM]
  one_mem' := one_mulVec 1

/-- Membership characterization for `generalStochastic`. -/
@[simp, grind =] theorem mem_generalStochastic {R ι : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] {M : Matrix ι ι R} :
    M ∈ generalStochastic R ι ↔ M *ᵥ 1 = 1 := Iff.rfl

/-- A matrix belongs to `generalStochastic R ι` iff every row sums to `1`. -/
theorem mem_generalStochastic_iff_sum {R ι : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    {M : Matrix ι ι R} :
    M ∈ generalStochastic R ι ↔ ∀ i, ∑ j, M i j = 1 := by
  simp [mem_generalStochastic, funext_iff, mulVec, dotProduct]

/-- Every row of `M ∈ generalStochastic R ι` sums to `1`. -/
theorem sum_row_of_mem_generalStochastic {R ι : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    {M : Matrix ι ι R} (hM : M ∈ generalStochastic R ι) (i : ι) :
    ∑ j, M i j = 1 := (mem_generalStochastic_iff_sum.mp hM) i

/-- Every nonnegative row-stochastic matrix is general row-stochastic. -/
theorem rowStochastic_le_generalStochastic (R ι : Type*) [Fintype ι] [DecidableEq ι]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    rowStochastic R ι ≤ generalStochastic R ι := fun _ hM ↦ hM.2

/-- Ergodic coefficient $\eta(S) = \max_{p, q} \frac{1}{2} \sum_i |S_{pi} - S_{qi}|$. -/
@[expose] noncomputable def ergodicCoeff {ι : Type*} [Fintype ι] [Nonempty ι] (S : Matrix ι ι ℝ) :
    ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun pq : ι × ι ↦ (∑ i : ι, |S pq.1 i - S pq.2 i|) / 2)

/-- Definitional expansion of `ergodicCoeff`. -/
theorem ergodicCoeff_def {ι : Type*} [Fintype ι] [Nonempty ι] (S : Matrix ι ι ℝ) :
    ergodicCoeff S =
      Finset.univ.sup' Finset.univ_nonempty
        (fun pq : ι × ι ↦ (∑ i : ι, |S pq.1 i - S pq.2 i|) / 2) := rfl

/-- For `S ∈ generalStochastic ℝ ι`, `ergodicCoeff S = dobrushinCoeff S`. -/
theorem ergodicCoeff_eq_dobrushinCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S ∈ generalStochastic ℝ ι) :
    ergodicCoeff S = dobrushinCoeff S := by
  rw [ergodicCoeff_def, dobrushinCoeff_eq_sup']
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun pq ↦ ?_)
  have hp : ∑ i : ι, S pq.1 i = 1 := sum_row_of_mem_generalStochastic hS pq.1
  have hq : ∑ i : ι, S pq.2 i = 1 := sum_row_of_mem_generalStochastic hS pq.2
  have hterm : ∀ i : ι,
      |S pq.1 i - S pq.2 i| = S pq.1 i + S pq.2 i - 2 * min (S pq.1 i) (S pq.2 i) := fun i ↦ by
    rcases le_total (S pq.1 i) (S pq.2 i) with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
  calc (∑ i : ι, |S pq.1 i - S pq.2 i|) / 2
      = (∑ i : ι, (S pq.1 i + S pq.2 i - 2 * min (S pq.1 i) (S pq.2 i))) / 2 := by simp_rw [hterm]
    _ = ((∑ i : ι, S pq.1 i) +
      (∑ i : ι, S pq.2 i) - 2 * ∑ i : ι, min (S pq.1 i) (S pq.2 i)) / 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 1 - ∑ i : ι, min (S pq.1 i) (S pq.2 i) := by rw [hp, hq]; ring

/-- Class $\mathbb{S}_\beta$ of general row-stochastic matrices with negative row sum `≥ -β`. -/
@[expose] def generalStochasticBeta (ι : Type*) [Fintype ι] (β : ℝ) : Set (Matrix ι ι ℝ) :=
  {S | (∀ i, ∑ j, S i j = 1) ∧ (∀ i, -β ≤ ∑ j, min (S i j) 0)}

/-- Definitional expansion of `generalStochasticBeta`. -/
theorem generalStochasticBeta_def (ι : Type*) [Fintype ι] (β : ℝ) :
    generalStochasticBeta ι β =
      {S | (∀ i, ∑ j, S i j = 1) ∧ (∀ i, -β ≤ ∑ j, min (S i j) 0)} := rfl

/-- Membership characterization for `generalStochasticBeta`. -/
@[simp, grind =] theorem mem_generalStochasticBeta_iff {ι : Type*} [Fintype ι] {β : ℝ}
    {S : Matrix ι ι ℝ} :
    S ∈ generalStochasticBeta ι β ↔
      (∀ i, ∑ j, S i j = 1) ∧ (∀ i, -β ≤ ∑ j, min (S i j) 0) := Iff.rfl

/-- Every matrix in `generalStochasticBeta ι β` belongs to `generalStochastic ℝ ι`. -/
theorem mem_generalStochastic_of_mem_generalStochasticBeta {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ℝ} {S : Matrix ι ι ℝ} (hS : S ∈ generalStochasticBeta ι β) :
    S ∈ generalStochastic ℝ ι := mem_generalStochastic_iff_sum.mpr hS.1

/-- At `β = 0`, `generalStochasticBeta ι 0` coincides with `Matrix.rowStochastic ℝ ι`. -/
theorem generalStochasticBeta_zero_eq_rowStochastic (ι : Type*) [Fintype ι] [DecidableEq ι] :
    generalStochasticBeta ι 0 = (rowStochastic ℝ ι : Set (Matrix ι ι ℝ)) := by
  ext S
  rw [mem_generalStochasticBeta_iff, SetLike.mem_coe, mem_rowStochastic_iff_sum]
  refine ⟨fun ⟨hrow, hmin⟩ ↦ ⟨fun i j ↦ ?_, hrow⟩, fun ⟨hnn, hrow⟩ ↦ ⟨hrow, fun i ↦ ?_⟩⟩
  · have hsum_zero : ∑ k : ι, (-min (S i k) 0) = 0 := by
      have hnonpos : ∑ k : ι, min (S i k) 0 ≤ 0 := Finset.sum_nonpos fun k _ ↦ min_le_right _ _
      rw [Finset.sum_neg_distrib]; linarith [hmin i]
    have hterm_zero : -min (S i j) 0 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        neg_nonneg.mpr (min_le_right _ _)).mp hsum_zero j (Finset.mem_univ j)
    exact min_eq_right_iff.mp (neg_eq_zero.mp hterm_zero)
  · have hzero : ∑ j : ι, min (S i j) 0 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ min_eq_right (hnn i j)
    linarith

/-- Row $\ell_1$ bound on `S ∈ generalStochasticBeta ι β`: `∑ j, |S i j| ≤ 1 + 2 * β`. -/
theorem sum_abs_row_le_of_mem_generalStochasticBeta {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    {β : ℝ} (hS : S ∈ generalStochasticBeta ι β) (i : ι) :
    ∑ j, |S i j| ≤ 1 + 2 * β := by
  have hident : ∀ j : ι, |S i j| = S i j - 2 * min (S i j) 0 := fun j ↦ by
    rcases le_total (S i j) 0 with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos hle]; ring
    · rw [min_eq_right hle, abs_of_nonneg hle]; ring
  have hsum : ∑ j, |S i j| = (∑ j, S i j) - 2 * ∑ j, min (S i j) 0 := by
    simp_rw [hident]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith [hS.1 i, hS.2 i]

private lemma sum_row_eq_pos_add_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i : ι) :
    ∑ j, A i j = (∑ j with 0 < A i j, A i j) + ∑ j with A i j < 0, A i j := by
  have h1 : ∑ j, A i j = (∑ j with 0 < A i j, A i j) + ∑ j with ¬ 0 < A i j, A i j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < A i j) (A i)).symm
  have h2 : (∑ j with ¬ 0 < A i j, A i j) = ∑ j with A i j < 0, A i j := by
    refine (Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)).symm
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mpr (Finset.mem_filter.mp hj).2.le⟩
    · exact le_antisymm (not_lt.mp (Finset.mem_filter.mp hj).2)
        (not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩))
  exact h1.trans (congrArg _ h2)

private lemma sum_abs_row_eq_pos_sub_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i : ι) :
    ∑ j, |A i j| = (∑ j with 0 < A i j, A i j) - ∑ j with A i j < 0, A i j := by
  have h1 : ∑ j, |A i j| = (∑ j with 0 < A i j, |A i j|) + ∑ j with ¬ 0 < A i j, |A i j| :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < A i j) (fun j ↦ |A i j|)).symm
  have hpos : (∑ j with 0 < A i j, |A i j|) = ∑ j with 0 < A i j, A i j :=
    Finset.sum_congr rfl fun j hj ↦ abs_of_pos (Finset.mem_filter.mp hj).2
  have hneg : (∑ j with ¬ 0 < A i j, |A i j|) = -∑ j with A i j < 0, A i j := by
    have hsub : (∑ j with ¬ 0 < A i j, |A i j|) = ∑ j with A i j < 0, |A i j| := by
      refine (Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)).symm
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mpr (Finset.mem_filter.mp hj).2.le⟩
      · rw [le_antisymm (not_lt.mp (Finset.mem_filter.mp hj).2)
          (not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)), abs_zero]
    rw [hsub, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ abs_of_neg (Finset.mem_filter.mp hj).2
  rw [h1, hpos, hneg, sub_eq_add_neg]

/-- Diagonal lower bound `(1 - A.outLaplacian) i i ≥ α` for a general coupling matrix `A`. -/
theorem alpha_le_one_sub_outLaplacian_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ℝ} {A : Matrix ι ι ℝ} (hA : IsGeneralCouplingMatrix α β A) (i : ι) :
    α ≤ (1 - A.outLaplacian) i i := by
  rw [Matrix.sub_apply, Matrix.one_apply_eq, A.outLaplacian_diag, hA.diag_eq_zero i, sub_zero,
    A.outWeight_def, sum_row_eq_pos_add_neg A i]
  have hneg_nonpos : (∑ j with A i j < 0, A i j) ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ (Finset.mem_filter.mp hj).2.le
  linarith [hA.sum_pos_le i]

/-- For a general coupling matrix `A`, `1 - A.outLaplacian ∈ generalStochasticBeta ι β`. -/
theorem one_sub_outLaplacian_mem_generalStochasticBeta {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ℝ} {A : Matrix ι ι ℝ} (hA : IsGeneralCouplingMatrix α β A) :
    1 - A.outLaplacian ∈ generalStochasticBeta ι β := by
  rw [mem_generalStochasticBeta_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hmul : ((1 - A.outLaplacian) *ᵥ (fun _ : ι ↦ (1 : ℝ))) i = 1 := by
      rw [sub_mulVec, one_mulVec, A.outLaplacian_mulVec_const, sub_zero]
    simpa [mulVec, dotProduct] using hmul
  · have hmin_eq : ∀ j : ι, min ((1 - A.outLaplacian) i j) 0 = min (A i j) 0 := fun j ↦ by
      by_cases hij : i = j
      · subst hij
        rw [min_eq_right (hA.alpha_pos.le.trans (alpha_le_one_sub_outLaplacian_diag hA i)),
          hA.diag_eq_zero i, min_self]
      · simp [hij, Matrix.one_apply_ne hij]
    simp_rw [hmin_eq]
    have hsum_min : (∑ j : ι, min (A i j) 0) = ∑ j with A i j < 0, A i j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ A i j < 0)]
      have h1 : (∑ j with A i j < 0, min (A i j) 0) = ∑ j with A i j < 0, A i j :=
        Finset.sum_congr rfl fun j hj ↦ min_eq_left (Finset.mem_filter.mp hj).2.le
      have h2 : (∑ j with ¬ A i j < 0, min (A i j) 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ min_eq_right (not_lt.mp (Finset.mem_filter.mp hj).2)
      rw [h1, h2, add_zero]
    rw [hsum_min]
    exact hA.neg_beta_le_sum_neg i

/-- Row $\ell_1$ bound on `A.outLaplacian`: `∑ j, |A.outLaplacian i j| ≤ 2 * (1 - α + β)`. -/
theorem sum_abs_outLaplacian_row_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ℝ} {A : Matrix ι ι ℝ} (hA : IsGeneralCouplingMatrix α β A) (i : ι) :
    ∑ j, |A.outLaplacian i j| ≤ 2 * (1 - α + β) := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |A.outLaplacian i j|) (Finset.mem_univ i)]
  have hdiag : |A.outLaplacian i i| ≤ ∑ j, |A i j| := by
    rw [A.outLaplacian_diag, hA.diag_eq_zero i, sub_zero, A.outWeight_def]
    exact Finset.abs_sum_le_sum_abs _ _
  have hoff : ∑ j ∈ Finset.univ.erase i, |A.outLaplacian i j| = ∑ j, |A i j| := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |A i j|) (Finset.mem_univ i),
      hA.diag_eq_zero i, abs_zero, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [A.outLaplacian_apply_of_ne (Finset.mem_erase.mp hj).1.symm, abs_neg]
  have habs : ∑ j, |A i j| ≤ 1 - α + β := by
    rw [sum_abs_row_eq_pos_sub_neg]
    linarith [hA.sum_pos_le i, hA.neg_beta_le_sum_neg i]
  linarith

/-- Dobrushin / ergodic contraction bound: `ergodicCoeff (1 - A.outLaplacian) ≤ 1 - α + 2 * β`. -/
theorem ergodicCoeff_one_sub_outLaplacian_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α β : ℝ} {A : Matrix ι ι ℝ} (hA : IsGeneralCouplingMatrix α β A)
    (hns : IsNeighborShared A) :
    ergodicCoeff (1 - A.outLaplacian) ≤ 1 - α + 2 * β := by
  set S : Matrix ι ι ℝ := 1 - A.outLaplacian
  have hSβ : S ∈ generalStochasticBeta ι β := one_sub_outLaplacian_mem_generalStochasticBeta hA
  rw [ergodicCoeff_eq_dobrushinCoeff (mem_generalStochastic_of_mem_generalStochasticBeta hSβ),
    dobrushinCoeff_eq_sup']
  refine Finset.sup'_le _ _ fun ⟨p, q⟩ _ ↦ ?_
  by_cases hpq : p = q
  · subst hpq
    have hrow : ∑ z : ι, min (S p z) (S p z) = 1 := by simpa using hSβ.1 p
    rw [hrow]
    linarith [hA.alpha_le_half, hA.beta_nonneg]
  · obtain ⟨i₀, hpi₀, hqi₀⟩ := hns hpq
    have hSi₀_p : α ≤ S p i₀ := by
      by_cases hp : p = i₀
      · subst hp; exact alpha_le_one_sub_outLaplacian_diag hA p
      · have hval : S p i₀ = A p i₀ := by simp [S, hp, Matrix.one_apply_ne hp]
        rw [hval]; exact (hA.mem_Ico_of_pos (hpi₀ hp).2).1
    have hSi₀_q : α ≤ S q i₀ := by
      by_cases hq : q = i₀
      · subst hq; exact alpha_le_one_sub_outLaplacian_diag hA q
      · have hval : S q i₀ = A q i₀ := by simp [S, hq, Matrix.one_apply_ne hq]
        rw [hval]; exact (hA.mem_Ico_of_pos (hqi₀ hq).2).1
    have hmin_i₀ : α ≤ min (S p i₀) (S q i₀) := le_min hSi₀_p hSi₀_q
    have hmin_pair : ∀ z : ι, min (S p z) 0 + min (S q z) 0 ≤ min (S p z) (S q z) := fun z ↦ by
      rcases le_total (S p z) (S q z) with hle | hle
      · rw [min_eq_left hle]; linarith [min_le_left (S p z) 0, min_le_right (S q z) 0]
      · rw [min_eq_right hle]; linarith [min_le_right (S p z) 0, min_le_left (S q z) 0]
    have herase_p : -β ≤ ∑ z ∈ Finset.univ.erase i₀, min (S p z) 0 := by
      have hfull := hSβ.2 p
      rw [← Finset.add_sum_erase Finset.univ (fun z ↦ min (S p z) 0) (Finset.mem_univ i₀),
        min_eq_right (hA.alpha_pos.le.trans hSi₀_p), zero_add] at hfull
      exact hfull
    have herase_q : -β ≤ ∑ z ∈ Finset.univ.erase i₀, min (S q z) 0 := by
      have hfull := hSβ.2 q
      rw [← Finset.add_sum_erase Finset.univ (fun z ↦ min (S q z) 0) (Finset.mem_univ i₀),
        min_eq_right (hA.alpha_pos.le.trans hSi₀_q), zero_add] at hfull
      exact hfull
    have herase_min :
        (∑ z ∈ Finset.univ.erase i₀, min (S p z) 0) +
          (∑ z ∈ Finset.univ.erase i₀, min (S q z) 0) ≤
          ∑ z ∈ Finset.univ.erase i₀, min (S p z) (S q z) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun z _ ↦ hmin_pair z
    have htotal : α - 2 * β ≤ ∑ z : ι, min (S p z) (S q z) := by
      rw [← Finset.add_sum_erase Finset.univ (fun z ↦ min (S p z) (S q z)) (Finset.mem_univ i₀)]
      linarith
    linarith

end GeneralStochastic

/-! ### 4. Canonical Matrix Operator-Norm Bridges -/

section MatrixOpNorms
variable {m n : Type*} [Fintype m] [Fintype n]

/-- On a nonempty column index set, `Matrix.maxColL1Norm M` equals `sup'_j ∑_i |M i j|`. -/
theorem maxColL1Norm_eq_sup' [Nonempty n] (M : Matrix m n ℝ) :
    maxColL1Norm M = Finset.univ.sup' Finset.univ_nonempty (fun j : n ↦ ∑ i : m, |M i j|) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · obtain ⟨j₀⟩ := ‹Nonempty n›
    have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : n ↦ ∑ i : m, |M i j|) :=
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg (M i j₀)).trans
        (Finset.le_sup' (fun j : n ↦ ∑ i : m, |M i j|) (Finset.mem_univ j₀))
    refine (maxColL1Norm_le_iff M).mpr ⟨hnn, fun j ↦ ?_⟩
    simpa only [colL1Norm_def, Real.norm_eq_abs] using
      Finset.le_sup' (fun j : n ↦ ∑ i : m, |M i j|) (Finset.mem_univ j)
  · simpa only [colL1Norm_def, Real.norm_eq_abs] using colL1Norm_le_maxColL1Norm M j

/-- Supremum-norm bound on real matrix-vector multiplication: `‖M *ᵥ v‖ ≤ maxRowL1Norm M * ‖v‖`. -/
theorem norm_mulVec_le_maxRowL1Norm (M : Matrix m n ℝ) (v : n → ℝ) :
    ‖M *ᵥ v‖ ≤ maxRowL1Norm M * ‖v‖ :=
  Matrix.norm_mulVec_le_maxRowL1Norm_mul M v

/-- Vector $\ell_1$ bound on real matrix-vector multiplication:
`∑ i, |(M *ᵥ v) i| ≤ maxColL1Norm M * ∑ j, |v j|`. -/
theorem sum_abs_mulVec_le_maxColL1Norm (M : Matrix m n ℝ) (v : n → ℝ) :
    (∑ i, |(M *ᵥ v) i|) ≤ maxColL1Norm M * ∑ j, |v j| := by
  simpa only [Real.norm_eq_abs] using Matrix.sum_norm_mulVec_le_maxColL1Norm_mul M v

/-- Induced $\ell_1$ norm bound `maxColL1Norm (A.outLaplacianᵀ ⊗ₖ 1) ≤ 2 * (1 - α + β)`. -/
theorem maxColL1Norm_outLaplacian_transpose_kronecker_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ℝ} {A : Matrix ι ι ℝ} (hA : IsGeneralCouplingMatrix α β A) :
    maxColL1Norm (A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 2 * (1 - α + β) := by
  have hc : 0 ≤ 2 * (1 - α + β) := by linarith [hA.alpha_le_half, hA.beta_nonneg]
  refine (maxColL1Norm_le_iff _).mpr ⟨hc, ?_⟩
  rintro ⟨j, b⟩
  rw [colL1Norm_def, Fintype.sum_prod_type]
  have hcol : ∀ i : ι,
      ∑ a : Fin 2, ‖(A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (i, a) (j, b)‖ =
        |A.outLaplacian j i| := fun i ↦ by
    rw [Finset.sum_eq_single b]
    · simp [Real.norm_eq_abs]
    · intro a _ hab
      rw [kronecker_apply, Matrix.one_apply_ne hab, mul_zero, norm_zero]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  simp_rw [hcol]
  exact sum_abs_outLaplacian_row_le hA j

end MatrixOpNorms

end Papers.arxiv_2306_02132
