module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tong Guanchun and Michael Muehlebach, "A Dynamical Systems Perspective on Discrete Optimization",
arXiv:2305.08536 (v1), https://arxiv.org/abs/2305.08536v1. Original paper copyright (c) 2023
Tong Guanchun and Michael Muehlebach, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Zero-Field Graph Ising Hamiltonian and Max-Cut Equivalence

Formalization of Sections 2.1–2.2 of Tong Guanchun and Michael Muehlebach, *A Dynamical Systems
Perspective on Discrete Optimization* (`arXiv:2305.08536v1`):

1. **Zero-field graph Ising Hamiltonian** (Section 2.1, Eq. `\eqref{ising-hamiltonian}`):
   `Papers.arxiv_2305_08536.isingGraphHamiltonian`, spin-flip invariance
   `Papers.arxiv_2305_08536.isingGraphHamiltonian_neg`, complete-graph reduction
   `Papers.arxiv_2305_08536.isingGraphHamiltonian_eq_top_of_eq_zero`, and upper-triangular
   `Fin n` formulas `Papers.arxiv_2305_08536.isingGraphHamiltonian_fin_eq` and
   `Papers.arxiv_2305_08536.isingGraphHamiltonian_fin_eq_of_eq_zero`.
2. **Proper cuts, spin-bipartition correspondence, and Ising Max-Cut equivalence** (Section 2.2,
   Definition 1 and Proposition 2, Eq. `\eqref{eq:ising-maxcut}`):
   `Papers.arxiv_2305_08536.IsProperCut`, `Papers.arxiv_2305_08536.spinPosFinset`,
   `Papers.arxiv_2305_08536.spinNegFinset`, `Papers.arxiv_2305_08536.cutSpinVec`,
   `Papers.arxiv_2305_08536.isingMaxCutObj`, the $S_1 + S_2 - S_{\mathrm{cut}}$ edge-trichotomy
   identities `Papers.arxiv_2305_08536.isingMaxCutObj_eq_induce_sub_cutEdgeCount` and
   `Papers.arxiv_2305_08536.isingMaxCutObj_eq_card_edgeFinset_sub_two_mul_cutEdgeCount`, and
   global minimization equivalences
   (`Papers.arxiv_2305_08536.isMinOn_isingMaxCutObj_iff_isMaxCut`, optimal value, and proper-cut
   refinements).
3. **Concrete $K_3$ Ising Max-Cut benchmark**:
   `Papers.arxiv_2305_08536.maxCutSize_top_fin_three`,
   `Papers.arxiv_2305_08536.isProperCut_and_isMaxCut_top_fin_three`, and
   `Papers.arxiv_2305_08536.isingMaxCutObj_top_fin_three_min`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08536

/-! ### Helper for symmetric off-diagonal sums on `Fin n` -/

private lemma sum_erase_eq_two_mul_sum_Ioi {n : ℕ} (F : Fin n → Fin n → ℝ)
    (hF : ∀ i j : Fin n, F j i = F i j) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
  have hsplit : ∀ i : Fin n,
      Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]
    exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i ↦ by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
  have hpart :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j) =
        (∑ i : Fin n, ∑ j ∈ Finset.Iio i, F i j) +
          ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsplit i, Finset.sum_union (hdisj i)]
  have hswap :
      (∑ i : Fin n, ∑ j ∈ Finset.Iio i, F i j) =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
    have h1 : ∀ i : Fin n,
        ∑ j ∈ Finset.Iio i, F i j = ∑ j : Fin n, if j < i then F i j else 0 := fun i ↦ by
      rw [← Finset.sum_filter]
      congr 1; ext j; simp
    have h2 : ∀ i : Fin n,
        ∑ j ∈ Finset.Ioi i, F i j = ∑ j : Fin n, if i < j then F i j else 0 := fun i ↦ by
      rw [← Finset.sum_filter]
      congr 1; ext j; simp
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hF i j]
  rw [hpart, hswap, two_mul]

private lemma sum_eq_two_mul_sum_Ioi_of_diag_zero {n : ℕ} (F : Fin n → Fin n → ℝ)
    (hF : ∀ i j : Fin n, F j i = F i j) (hdiag : ∀ i : Fin n, F i i = 0) :
    (∑ i : Fin n, ∑ j : Fin n, F i j) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
  rw [← sum_erase_eq_two_mul_sum_Ioi F hF]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (F i) (Finset.mem_univ i), hdiag i, zero_add]

/-! ### 1. Zero-Field Graph Ising Hamiltonian -/

section IsingHamiltonian

variable {V : Type*}

/-- The zero-field Ising Hamiltonian on a finite simple graph `G` with coupling matrix `J` and spin
configuration `σ`:
$$H(\sigma; G, J) = -\frac{1}{2} \sum_{i, j \in V,\; i \sim j} J_{ij} \sigma_i \sigma_j.$$ -/
noncomputable def isingGraphHamiltonian (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (J : Matrix V V ℝ) (σ : V → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : V, ∑ j : V, if G.Adj i j then J i j * σ i * σ j else 0

/-- Definitional unfolding of `isingGraphHamiltonian`. -/
theorem isingGraphHamiltonian_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (J : Matrix V V ℝ) (σ : V → ℝ) :
    isingGraphHamiltonian G J σ =
      -(1 / 2 : ℝ) * ∑ i : V, ∑ j : V, if G.Adj i j then J i j * σ i * σ j else 0 := by
  rw [isingGraphHamiltonian]

/-- Global spin-flip invariance of the zero-field Ising Hamiltonian: negating every spin leaves the
energy unchanged. -/
@[simp]
theorem isingGraphHamiltonian_neg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (J : Matrix V V ℝ) (σ : V → ℝ) :
    isingGraphHamiltonian G J (-σ) = isingGraphHamiltonian G J σ := by
  rw [isingGraphHamiltonian_def, isingGraphHamiltonian_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · simp only [Pi.neg_apply]; ring
  · rfl

@[simp]
theorem isingGraphHamiltonian_bot [Fintype V] (J : Matrix V V ℝ) (σ : V → ℝ) :
    isingGraphHamiltonian (⊥ : SimpleGraph V) J σ = 0 := by
  simp [isingGraphHamiltonian_def]

@[simp]
theorem isingGraphHamiltonian_zero_matrix (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (σ : V → ℝ) :
    isingGraphHamiltonian G 0 σ = 0 := by
  simp [isingGraphHamiltonian_def]

/-- On `⊤ : SimpleGraph V`, the graph Ising Hamiltonian sums over all distinct pairs `j ≠ i`. -/
theorem isingGraphHamiltonian_top [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) (σ : V → ℝ) :
    isingGraphHamiltonian (⊤ : SimpleGraph V) J σ =
      -(1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ Finset.univ.erase i, J i j * σ i * σ j := by
  rw [isingGraphHamiltonian_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [SimpleGraph.top_adj, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [(Finset.ne_of_mem_erase hj).symm]

/-- When off-diagonal couplings vanish on non-edges of `G`, `isingGraphHamiltonian G J σ` agrees
with the complete-graph Ising Hamiltonian `isingGraphHamiltonian (⊤ : SimpleGraph V) J σ`. -/
theorem isingGraphHamiltonian_eq_top_of_eq_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {J : Matrix V V ℝ}
    (hJ_zero : ∀ i j : V, i ≠ j → ¬ G.Adj i j → J i j = 0) (σ : V → ℝ) :
    isingGraphHamiltonian G J σ = isingGraphHamiltonian (⊤ : SimpleGraph V) J σ := by
  rw [isingGraphHamiltonian_def, isingGraphHamiltonian_top]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [SimpleGraph.irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases hadj : G.Adj i j
  · simp [hadj]
  · simp [hadj, hJ_zero i j (Finset.ne_of_mem_erase hj).symm hadj]

/-- On `Fin n` with a symmetric coupling matrix `J`, the zero-field graph Ising Hamiltonian equals
the upper-triangular edge sum $-\sum_{i < j,\, i \sim j} J_{ij} \sigma_i \sigma_j$. -/
theorem isingGraphHamiltonian_fin_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsSymm) (σ : Fin n → ℝ) :
    isingGraphHamiltonian G J σ =
      -∑ i : Fin n, ∑ j ∈ Finset.Ioi i, if G.Adj i j then J i j * σ i * σ j else 0 := by
  rw [isingGraphHamiltonian_def]
  have hsum := sum_eq_two_mul_sum_Ioi_of_diag_zero
    (fun i j ↦ if G.Adj i j then J i j * σ i * σ j else 0)
    (fun i j ↦ by
      by_cases hadj : G.Adj i j
      · simp only [hadj, hadj.symm, ↓reduceIte, hJ.apply i j]; ring
      · have hnot : ¬ G.Adj j i := fun h ↦ hadj h.symm
        simp [hadj, hnot])
    (fun i ↦ by simp)
  rw [hsum]; ring

/-- On `Fin n` with a symmetric coupling matrix `J` that vanishes on non-adjacent distinct vertex
pairs, `isingGraphHamiltonian G J σ` simplifies to $-\sum_{i < j} J_{ij} \sigma_i \sigma_j$. -/
theorem isingGraphHamiltonian_fin_eq_of_eq_zero {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsSymm)
    (hJ_zero : ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → J i j = 0) (σ : Fin n → ℝ) :
    isingGraphHamiltonian G J σ =
      -∑ i : Fin n, ∑ j ∈ Finset.Ioi i, J i j * σ i * σ j := by
  rw [isingGraphHamiltonian_fin_eq G hJ σ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases hadj : G.Adj i j
  · simp [hadj]
  · simp [hadj, hJ_zero i j (ne_of_lt (Finset.mem_Ioi.mp hj)) hadj]

end IsingHamiltonian

/-! ### 2. Proper Cuts, Spin Configurations, and Max-Cut Equivalence -/

section ProperCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A pair `(V₁, V₂)` of finite vertex subsets is a *proper cut* of `V` if `V₁` is nonempty and
`(V₁, V₂)` forms a disjoint bipartition `V₁ ∪ V₂ = V`. -/
@[expose] def IsProperCut (V₁ V₂ : Finset V) : Prop :=
  V₁.Nonempty ∧ SimpleGraph.IsBipartition V₁ V₂

/-- Decidability instance for `IsProperCut`. -/
instance instDecidableIsProperCut (V₁ V₂ : Finset V) : Decidable (IsProperCut V₁ V₂) :=
  inferInstanceAs (Decidable (V₁.Nonempty ∧ SimpleGraph.IsBipartition V₁ V₂))

/-- Definitional unfolding of `IsProperCut`. -/
theorem isProperCut_def (V₁ V₂ : Finset V) :
    IsProperCut V₁ V₂ ↔ V₁.Nonempty ∧ SimpleGraph.IsBipartition V₁ V₂ :=
  Iff.rfl

@[simp, grind =]
theorem isProperCut_iff {V₁ V₂ : Finset V} :
    IsProperCut V₁ V₂ ↔ V₁.Nonempty ∧ SimpleGraph.IsBipartition V₁ V₂ :=
  Iff.rfl

/-- The first part of a proper cut is nonempty. -/
theorem IsProperCut.nonempty {V₁ V₂ : Finset V} (h : IsProperCut V₁ V₂) : V₁.Nonempty :=
  h.1

/-- Every proper cut is a vertex bipartition. -/
theorem IsProperCut.isBipartition {V₁ V₂ : Finset V} (h : IsProperCut V₁ V₂) :
    SimpleGraph.IsBipartition V₁ V₂ :=
  h.2

/-- Every proper cut has at most `G.maxCutSize` crossing edges. -/
theorem IsProperCut.cutEdgeCount_le_maxCutSize (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ : Finset V} (h : IsProperCut V₁ V₂) :
    G.cutEdgeCount V₁ V₂ ≤ G.maxCutSize :=
  G.cutEdgeCount_le_maxCutSize h.2

/-- Every finite graph on a nonempty vertex set admits a proper cut attaining `G.maxCutSize`. -/
theorem exists_isProperCut_cutEdgeCount_eq_maxCutSize [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ V₁ V₂ : Finset V, IsProperCut V₁ V₂ ∧ G.cutEdgeCount V₁ V₂ = G.maxCutSize := by
  obtain ⟨X, Y, hXY⟩ := G.exists_isMaxCut
  obtain ⟨hbip, hcut⟩ := (G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hXY
  by_cases hX : X.Nonempty
  · exact ⟨X, Y, ⟨hX, hbip⟩, hcut⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    have hY : Y = Finset.univ := by
      have hu := (SimpleGraph.isBipartition_iff.mp hbip).2
      rwa [hX, Finset.empty_union] at hu
    refine ⟨Y, X, ⟨hY ▸ Finset.univ_nonempty, hbip.symm⟩, ?_⟩
    rw [G.cutEdgeCount_comm, hcut]

end ProperCut

section SpinCutCorrespondence

variable {V : Type*}

/-- The finset of vertices assigned spin `+1` under `σ : V → ℝ`. -/
noncomputable def spinPosFinset [Fintype V] (σ : V → ℝ) : Finset V :=
  @Finset.filter V (fun i ↦ σ i = 1) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `spinPosFinset`. -/
theorem spinPosFinset_def [Fintype V] (σ : V → ℝ) [DecidablePred fun i ↦ σ i = 1] :
    spinPosFinset σ = Finset.univ.filter fun i ↦ σ i = 1 := by
  simp only [spinPosFinset]
  congr

@[simp, grind =]
theorem mem_spinPosFinset [Fintype V] {σ : V → ℝ} {i : V} :
    i ∈ spinPosFinset σ ↔ σ i = 1 := by
  simp [spinPosFinset]

/-- The finset of vertices assigned spin `-1` under `σ : V → ℝ`. -/
noncomputable def spinNegFinset [Fintype V] (σ : V → ℝ) : Finset V :=
  @Finset.filter V (fun i ↦ σ i = -1) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `spinNegFinset`. -/
theorem spinNegFinset_def [Fintype V] (σ : V → ℝ) [DecidablePred fun i ↦ σ i = -1] :
    spinNegFinset σ = Finset.univ.filter fun i ↦ σ i = -1 := by
  simp only [spinNegFinset]
  congr

@[simp, grind =]
theorem mem_spinNegFinset [Fintype V] {σ : V → ℝ} {i : V} :
    i ∈ spinNegFinset σ ↔ σ i = -1 := by
  simp [spinNegFinset]

@[simp]
theorem spinPosFinset_neg [Fintype V] (σ : V → ℝ) :
    spinPosFinset (-σ) = spinNegFinset σ := by
  ext i
  simp [neg_eq_iff_eq_neg]

@[simp]
theorem spinNegFinset_neg [Fintype V] (σ : V → ℝ) :
    spinNegFinset (-σ) = spinPosFinset σ := by
  ext i
  simp

/-- The `+1` and `-1` level sets of any real-valued vertex function are disjoint. -/
theorem disjoint_spinPosFinset_spinNegFinset [Fintype V] (σ : V → ℝ) :
    Disjoint (spinPosFinset σ) (spinNegFinset σ) := by
  rw [Finset.disjoint_left]
  intro i hpos hneg
  rw [mem_spinPosFinset] at hpos
  rw [mem_spinNegFinset] at hneg
  linarith

/-- For any Ising spin configuration `σ ∈ {-1, 1}^V`, `(spinPosFinset σ, spinNegFinset σ)` is a
bipartition of `V`. -/
theorem isBipartition_spinPosFinset_spinNegFinset [Fintype V] [DecidableEq V]
    {σ : V → ℝ} (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    SimpleGraph.IsBipartition (spinPosFinset σ) (spinNegFinset σ) := by
  rw [SimpleGraph.isBipartition_iff]
  refine ⟨disjoint_spinPosFinset_spinNegFinset σ, ?_⟩
  ext i
  simp only [Finset.mem_union, mem_spinPosFinset, mem_spinNegFinset, Finset.mem_univ, iff_true]
  exact (Optimization.Qubo.isIsingSpinVec_iff σ).mp hσ i

/-- The Ising spin configuration associated to a vertex subset `V₁`, taking value `+1` on `V₁` and
`-1` outside `V₁`. -/
noncomputable def cutSpinVec (V₁ : Finset V) (i : V) : ℝ :=
  @ite ℝ (i ∈ V₁) (Classical.propDecidable _) 1 (-1)

/-- Definitional unfolding of `cutSpinVec`. -/
theorem cutSpinVec_def [DecidableEq V] (V₁ : Finset V) (i : V) :
    cutSpinVec V₁ i = if i ∈ V₁ then 1 else -1 := by
  simp only [cutSpinVec]
  congr

@[simp, grind =]
theorem cutSpinVec_apply_of_mem {V₁ : Finset V} {i : V} (hi : i ∈ V₁) :
    cutSpinVec V₁ i = 1 := by
  simp [cutSpinVec, hi]

@[simp, grind =]
theorem cutSpinVec_apply_of_notMem {V₁ : Finset V} {i : V} (hi : i ∉ V₁) :
    cutSpinVec V₁ i = -1 := by
  simp [cutSpinVec, hi]

/-- For every finite vertex subset `V₁`, `cutSpinVec V₁` is an Ising spin vector. -/
theorem isIsingSpinVec_cutSpinVec (V₁ : Finset V) :
    Optimization.Qubo.IsIsingSpinVec (cutSpinVec V₁) := by
  rw [Optimization.Qubo.isIsingSpinVec_iff]
  intro i
  by_cases hi : i ∈ V₁
  · exact Or.inl (cutSpinVec_apply_of_mem hi)
  · exact Or.inr (cutSpinVec_apply_of_notMem hi)

/-- Recovering the `+1` vertex set of `cutSpinVec V₁` yields `V₁`. -/
@[simp]
theorem spinPosFinset_cutSpinVec [Fintype V] (V₁ : Finset V) :
    spinPosFinset (cutSpinVec V₁) = V₁ := by
  ext i
  rw [mem_spinPosFinset]
  by_cases hi : i ∈ V₁
  · simp [hi]
  · rw [cutSpinVec_apply_of_notMem hi]
    exact ⟨fun h ↦ by norm_num at h, fun h ↦ (hi h).elim⟩

/-- Recovering the `-1` vertex set of `cutSpinVec V₁` yields the complement `V₁ᶜ`. -/
@[simp]
theorem spinNegFinset_cutSpinVec [Fintype V] [DecidableEq V] (V₁ : Finset V) :
    spinNegFinset (cutSpinVec V₁) = V₁ᶜ := by
  ext i
  rw [mem_spinNegFinset, Finset.mem_compl]
  by_cases hi : i ∈ V₁
  · rw [cutSpinVec_apply_of_mem hi]
    exact ⟨fun h ↦ by norm_num at h, fun h ↦ (h hi).elim⟩
  · simp [hi]

/-- For a bipartition `(V₁, V₂)`, the `-1` vertex set of `cutSpinVec V₁` equals `V₂`. -/
theorem spinNegFinset_cutSpinVec_of_isBipartition [Fintype V] [DecidableEq V]
    {V₁ V₂ : Finset V} (h : SimpleGraph.IsBipartition V₁ V₂) :
    spinNegFinset (cutSpinVec V₁) = V₂ := by
  rw [spinNegFinset_cutSpinVec, h.compl_eq]

/-- Reconstructing the spin vector from `spinPosFinset σ` recovers any Ising spin vector `σ`. -/
theorem cutSpinVec_spinPosFinset [Fintype V] {σ : V → ℝ}
    (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    cutSpinVec (spinPosFinset σ) = σ := by
  ext i
  rcases (Optimization.Qubo.isIsingSpinVec_iff σ).mp hσ i with h1 | hm1
  · rw [cutSpinVec_apply_of_mem (mem_spinPosFinset.mpr h1), h1]
  · have hnot : i ∉ spinPosFinset σ := by rw [mem_spinPosFinset, hm1]; norm_num
    rw [cutSpinVec_apply_of_notMem hnot, hm1]

end SpinCutCorrespondence

section IsingMaxCut

variable {V : Type*}

/-- The Ising Max-Cut objective on a finite simple graph `G`:
$$\frac{1}{2} \sum_{i, j \in V} A_{ij} \sigma_i \sigma_j,$$
where $A$ is the real adjacency matrix of `G`. -/
noncomputable def isingMaxCutObj (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (σ : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * σ i * σ j

/-- Definitional unfolding of `isingMaxCutObj`. -/
theorem isingMaxCutObj_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (σ : V → ℝ) :
    isingMaxCutObj G σ = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * σ i * σ j := by
  rw [isingMaxCutObj]

/-- The Ising Max-Cut objective equals the zero-field graph Ising Hamiltonian with antiferromagnetic
unit coupling $J = -A$. -/
theorem isingMaxCutObj_eq_isingGraphHamiltonian (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (σ : V → ℝ) :
    isingMaxCutObj G σ = isingGraphHamiltonian G (-G.adjMatrix ℝ) σ := by
  rw [isingMaxCutObj_def, isingGraphHamiltonian_def]
  have hterm : ∀ i j : V,
      (if G.Adj i j then (-G.adjMatrix ℝ) i j * σ i * σ j else 0) =
        -(G.adjMatrix ℝ i j * σ i * σ j) := fun i j ↦ by
    by_cases hadj : G.Adj i j <;> simp [hadj]
  simp_rw [hterm, Finset.sum_neg_distrib]
  ring

@[simp]
theorem isingMaxCutObj_neg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (σ : V → ℝ) :
    isingMaxCutObj G (-σ) = isingMaxCutObj G σ := by
  rw [isingMaxCutObj_eq_isingGraphHamiltonian, isingGraphHamiltonian_neg,
    ← isingMaxCutObj_eq_isingGraphHamiltonian]

@[simp]
theorem isingMaxCutObj_bot [Fintype V] (σ : V → ℝ) :
    isingMaxCutObj (⊥ : SimpleGraph V) σ = 0 := by
  simp [isingMaxCutObj_def]

/-- On `Fin n`, `isingMaxCutObj G σ` equals the upper-triangular sum
$\sum_{i < j} A_{ij} \sigma_i \sigma_j$. -/
theorem isingMaxCutObj_fin_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Fin n → ℝ) :
    isingMaxCutObj G σ = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, G.adjMatrix ℝ i j * σ i * σ j := by
  rw [isingMaxCutObj_eq_isingGraphHamiltonian,
    isingGraphHamiltonian_fin_eq_of_eq_zero G (G.isSymm_adjMatrix (α := ℝ)).neg
      (fun i j _ hadj ↦ by simp [hadj])]
  simp [Finset.sum_neg_distrib]

private lemma sum_adjMatrix_eq_degreeIn (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (i : V) :
    ∑ j ∈ Y, G.adjMatrix ℝ i j = (G.degreeIn Y i : ℝ) := by
  simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole, SimpleGraph.degreeIn_def,
    SimpleGraph.neighborFinsetIn_def]

private lemma double_sum_adjMatrix_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) :
    ∑ i ∈ X, ∑ j ∈ X, G.adjMatrix ℝ i j = 2 * ((G.induce (X : Set V)).edgeFinset.card : ℝ) := by
  simp_rw [sum_adjMatrix_eq_degreeIn]
  exact_mod_cast G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce X

private lemma double_sum_adjMatrix_between (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    ∑ i ∈ X, ∑ j ∈ Y, G.adjMatrix ℝ i j = (G.cutEdgeCount X Y : ℝ) := by
  simp_rw [sum_adjMatrix_eq_degreeIn]
  exact_mod_cast (G.cutEdgeCount_eq_sum_degreeIn_left X Y).symm

/-- **Edge-trichotomy identity ($S_1 + S_2 - S_{\mathrm{cut}}$)** for the Ising Max-Cut objective:
for any Ising spin configuration `σ ∈ {-1, 1}^V`, `isingMaxCutObj G σ` equals the number of edges
within `spinPosFinset σ` plus the number of edges within `spinNegFinset σ` minus the number of cut
edges crossing between them. -/
theorem isingMaxCutObj_eq_induce_sub_cutEdgeCount [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {σ : V → ℝ}
    (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    isingMaxCutObj G σ =
      ((G.induce (spinPosFinset σ : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (spinNegFinset σ : Set V)).edgeFinset.card : ℝ) -
        (G.cutEdgeCount (spinPosFinset σ) (spinNegFinset σ) : ℝ) := by
  classical
  set V₁ := spinPosFinset σ
  set V₂ := spinNegFinset σ
  obtain ⟨hdisj, hunion⟩ :=
    SimpleGraph.isBipartition_iff.mp (isBipartition_spinPosFinset_spinNegFinset hσ)
  rw [isingMaxCutObj_def]
  have hsplit_outer :
      (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * σ i * σ j) =
        (∑ i ∈ V₁, ∑ j ∈ V₁, G.adjMatrix ℝ i j * σ i * σ j) +
          (∑ i ∈ V₁, ∑ j ∈ V₂, G.adjMatrix ℝ i j * σ i * σ j) +
          (∑ i ∈ V₂, ∑ j ∈ V₁, G.adjMatrix ℝ i j * σ i * σ j) +
          (∑ i ∈ V₂, ∑ j ∈ V₂, G.adjMatrix ℝ i j * σ i * σ j) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hinner : ∀ S : Finset V,
        (∑ i ∈ S, ∑ j ∈ V₁ ∪ V₂, G.adjMatrix ℝ i j * σ i * σ j) =
          (∑ i ∈ S, ∑ j ∈ V₁, G.adjMatrix ℝ i j * σ i * σ j) +
            ∑ i ∈ S, ∑ j ∈ V₂, G.adjMatrix ℝ i j * σ i * σ j := fun S ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_union hdisj
    rw [hinner V₁, hinner V₂]; ring
  have h11 : ∑ i ∈ V₁, ∑ j ∈ V₁, G.adjMatrix ℝ i j * σ i * σ j =
      2 * ((G.induce (V₁ : Set V)).edgeFinset.card : ℝ) := by
    rw [← double_sum_adjMatrix_self G V₁]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_spinPosFinset.mp hi, mem_spinPosFinset.mp hj, mul_one, mul_one]
  have h22 : ∑ i ∈ V₂, ∑ j ∈ V₂, G.adjMatrix ℝ i j * σ i * σ j =
      2 * ((G.induce (V₂ : Set V)).edgeFinset.card : ℝ) := by
    rw [← double_sum_adjMatrix_self G V₂]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_spinNegFinset.mp hi, mem_spinNegFinset.mp hj]; ring
  have h12 : ∑ i ∈ V₁, ∑ j ∈ V₂, G.adjMatrix ℝ i j * σ i * σ j =
      -(G.cutEdgeCount V₁ V₂ : ℝ) := by
    rw [← double_sum_adjMatrix_between G V₁ V₂, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_spinPosFinset.mp hi, mem_spinNegFinset.mp hj]; ring
  have h21 : ∑ i ∈ V₂, ∑ j ∈ V₁, G.adjMatrix ℝ i j * σ i * σ j =
      -(G.cutEdgeCount V₁ V₂ : ℝ) := by
    rw [G.cutEdgeCount_comm V₁ V₂, ← double_sum_adjMatrix_between G V₂ V₁,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_spinNegFinset.mp hi, mem_spinPosFinset.mp hj]; ring
  rw [hsplit_outer, h11, h22, h12, h21]; ring

/-- **Edge-count reduction ($|E| - 2 S_{\mathrm{cut}}$)** for the Ising Max-Cut objective: for any
Ising spin configuration `σ ∈ {-1, 1}^V`,
$$\mathrm{isingMaxCutObj}(G, \sigma) = |E(G)| - 2 \cdot G.\mathrm{cutEdgeCount}(V_1, V_2).$$ -/
theorem isingMaxCutObj_eq_card_edgeFinset_sub_two_mul_cutEdgeCount [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {σ : V → ℝ}
    (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    isingMaxCutObj G σ =
      (G.edgeFinset.card : ℝ) -
        2 * (G.cutEdgeCount (spinPosFinset σ) (spinNegFinset σ) : ℝ) := by
  classical
  have htri := isingMaxCutObj_eq_induce_sub_cutEdgeCount G hσ
  have htot : (G.cutEdgeCount (spinPosFinset σ) (spinNegFinset σ) : ℝ) +
      ((G.induce (spinPosFinset σ : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (spinNegFinset σ : Set V)).edgeFinset.card : ℝ) =
      (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.cutEdgeCount_add_induce_eq_card_edgeFinset
      (isBipartition_spinPosFinset_spinNegFinset hσ)
  linarith

/-- For any bipartition `(V₁, V₂)`, evaluating `isingMaxCutObj G` at `cutSpinVec V₁` gives
`|E(G)| - 2 * G.cutEdgeCount V₁ V₂`. -/
theorem isingMaxCutObj_cutSpinVec [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {V₁ V₂ : Finset V}
    (h : SimpleGraph.IsBipartition V₁ V₂) :
    isingMaxCutObj G (cutSpinVec V₁) =
      (G.edgeFinset.card : ℝ) - 2 * (G.cutEdgeCount V₁ V₂ : ℝ) := by
  rw [isingMaxCutObj_eq_card_edgeFinset_sub_two_mul_cutEdgeCount G (isIsingSpinVec_cutSpinVec V₁),
    spinPosFinset_cutSpinVec, spinNegFinset_cutSpinVec_of_isBipartition h]

/-- An Ising spin vector `σ ∈ {-1, 1}^V` minimizes `isingMaxCutObj G` over all Ising spin vectors
if and only if `(spinPosFinset σ, spinNegFinset σ)` is a maximum cut of `G`. -/
theorem isMinOn_isingMaxCutObj_iff_isMaxCut [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {σ : V → ℝ}
    (hσ : Optimization.Qubo.IsIsingSpinVec σ) :
    IsMinOn (isingMaxCutObj G) {τ | Optimization.Qubo.IsIsingSpinVec τ} σ ↔
      G.IsMaxCut (spinPosFinset σ) (spinNegFinset σ) := by
  rw [isMinOn_iff, SimpleGraph.isMaxCut_iff]
  constructor
  · intro hmin
    refine ⟨isBipartition_spinPosFinset_spinNegFinset hσ, fun A B hAB ↦ ?_⟩
    have hle := hmin (cutSpinVec A) (isIsingSpinVec_cutSpinVec A)
    rw [isingMaxCutObj_eq_card_edgeFinset_sub_two_mul_cutEdgeCount G hσ,
      isingMaxCutObj_cutSpinVec G hAB] at hle
    have hreal : (G.cutEdgeCount A B : ℝ) ≤
        (G.cutEdgeCount (spinPosFinset σ) (spinNegFinset σ) : ℝ) := by linarith
    exact_mod_cast hreal
  · rintro ⟨_, hmax⟩ τ hτ
    have hτ_mem : Optimization.Qubo.IsIsingSpinVec τ := hτ
    have hcut : G.cutEdgeCount (spinPosFinset τ) (spinNegFinset τ) ≤
        G.cutEdgeCount (spinPosFinset σ) (spinNegFinset σ) :=
      hmax _ _ (isBipartition_spinPosFinset_spinNegFinset hτ_mem)
    have hcut_r : (G.cutEdgeCount (spinPosFinset τ) (spinNegFinset τ) : ℝ) ≤
        (G.cutEdgeCount (spinPosFinset σ) (spinNegFinset σ) : ℝ) := by
      exact_mod_cast hcut
    rw [isingMaxCutObj_eq_card_edgeFinset_sub_two_mul_cutEdgeCount G hσ,
      isingMaxCutObj_eq_card_edgeFinset_sub_two_mul_cutEdgeCount G hτ_mem]
    linarith

/-- Constrained minimization of `isingMaxCutObj G` on `{τ | IsIsingSpinVec τ}` (bundling
feasibility `IsIsingSpinVec σ`) is equivalent to `(spinPosFinset σ, spinNegFinset σ)` being a
maximum cut. -/
theorem isIsingSpinVec_and_isMinOn_isingMaxCutObj_iff_isMaxCut [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℝ) :
    (Optimization.Qubo.IsIsingSpinVec σ ∧
        IsMinOn (isingMaxCutObj G) {τ | Optimization.Qubo.IsIsingSpinVec τ} σ) ↔
      (Optimization.Qubo.IsIsingSpinVec σ ∧
        G.IsMaxCut (spinPosFinset σ) (spinNegFinset σ)) :=
  and_congr_right fun hσ ↦ isMinOn_isingMaxCutObj_iff_isMaxCut G hσ

/-- Every Ising spin minimizer of `isingMaxCutObj G` achieves objective value
`|E(G)| - 2 * G.maxCutSize`. -/
theorem isingMaxCutObj_eq_of_isMinOn [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {σ : V → ℝ}
    (hσ : Optimization.Qubo.IsIsingSpinVec σ)
    (hmin : IsMinOn (isingMaxCutObj G) {τ | Optimization.Qubo.IsIsingSpinVec τ} σ) :
    isingMaxCutObj G σ = (G.edgeFinset.card : ℝ) - 2 * (G.maxCutSize : ℝ) := by
  have hmc := (isMinOn_isingMaxCutObj_iff_isMaxCut G hσ).mp hmin
  have hcut := ((G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hmc).2
  rw [isingMaxCutObj_eq_card_edgeFinset_sub_two_mul_cutEdgeCount G hσ, hcut]

/-- On a nonempty vertex set, for any Ising spin minimizer `σ` of `isingMaxCutObj G`, either `σ` or
its global spin flip `-σ` induces a proper cut attaining `G.maxCutSize`. -/
theorem isProperCut_or_neg_of_isMinOn_isingMaxCutObj [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {σ : V → ℝ}
    (hσ : Optimization.Qubo.IsIsingSpinVec σ)
    (hmin : IsMinOn (isingMaxCutObj G) {τ | Optimization.Qubo.IsIsingSpinVec τ} σ) :
    (IsProperCut (spinPosFinset σ) (spinNegFinset σ) ∧
        G.cutEdgeCount (spinPosFinset σ) (spinNegFinset σ) = G.maxCutSize) ∨
      (IsProperCut (spinPosFinset (-σ)) (spinNegFinset (-σ)) ∧
        G.cutEdgeCount (spinPosFinset (-σ)) (spinNegFinset (-σ)) = G.maxCutSize) := by
  have hmc := (isMinOn_isingMaxCutObj_iff_isMaxCut G hσ).mp hmin
  obtain ⟨hbip, hcut⟩ := (G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hmc
  by_cases hpos : (spinPosFinset σ).Nonempty
  · exact Or.inl ⟨⟨hpos, hbip⟩, hcut⟩
  · right
    rw [Finset.not_nonempty_iff_eq_empty] at hpos
    have hneg_univ : spinNegFinset σ = Finset.univ := by
      have hu := (SimpleGraph.isBipartition_iff.mp hbip).2
      rwa [hpos, Finset.empty_union] at hu
    rw [spinPosFinset_neg, spinNegFinset_neg]
    exact ⟨⟨hneg_univ ▸ Finset.univ_nonempty, hbip.symm⟩, by rw [G.cutEdgeCount_comm, hcut]⟩

/-- Whenever `G` has at least one edge, every Ising spin minimizer `σ` of `isingMaxCutObj G` has
both `spinPosFinset σ` and `spinNegFinset σ` nonempty directly without flipping spins. -/
theorem nonempty_spinPosFinset_and_spinNegFinset_of_isMinOn [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) {σ : V → ℝ}
    (hσ : Optimization.Qubo.IsIsingSpinVec σ)
    (hmin : IsMinOn (isingMaxCutObj G) {τ | Optimization.Qubo.IsIsingSpinVec τ} σ) :
    (spinPosFinset σ).Nonempty ∧ (spinNegFinset σ).Nonempty := by
  classical
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeFinset] at he
  have hmc := (isMinOn_isingMaxCutObj_iff_isMaxCut G hσ).mp hmin
  have hcut := ((G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hmc).2
  have h1 : 1 ≤ G.cutEdgeCount ({u} : Finset V) ({u} : Finset V)ᶜ := by
    rw [SimpleGraph.cutEdgeCount_def]
    refine Finset.one_le_card.mpr ⟨(u, v), ?_⟩
    rw [SimpleGraph.mk_mem_interedges_iff]
    exact ⟨Finset.mem_singleton_self u,
      Finset.mem_compl.mpr (Finset.notMem_singleton.mpr he.ne'), he⟩
  have hpos_cut : 1 ≤ G.cutEdgeCount (spinPosFinset σ) (spinNegFinset σ) := by
    rw [hcut]
    exact h1.trans (G.cutEdgeCount_compl_le_maxCutSize {u})
  constructor
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, SimpleGraph.cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_empty] at hpos_cut
    omega
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, SimpleGraph.cutEdgeCount_eq_sum_degreeIn_right, Finset.sum_empty] at hpos_cut
    omega

end IsingMaxCut

/-! ### 3. Concrete Ising Max-Cut Benchmark on $K_3$ (`⊤ : SimpleGraph (Fin 3)`) -/

section K3Benchmark

private lemma card_edgeFinset_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
  decide

/-- The maximum cut size of $K_3$ (`⊤ : SimpleGraph (Fin 3)`) is `2`. -/
theorem maxCutSize_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).maxCutSize = 2 := by
  decide

/-- The partition `({0}, {1, 2})` is a proper maximum cut of $K_3$ with `2` cut edges. -/
theorem isProperCut_and_isMaxCut_top_fin_three :
    IsProperCut ({0} : Finset (Fin 3)) {1, 2} ∧
      (⊤ : SimpleGraph (Fin 3)).IsMaxCut {0} {1, 2} := by
  refine ⟨by decide, ?_⟩
  rw [SimpleGraph.isMaxCut_iff_cutEdgeCount_eq_maxCutSize, maxCutSize_top_fin_three]
  decide

/-- On $K_3$, the spin vector `![1, -1, -1]` is a global minimizer of `isingMaxCutObj` over
`{-1, 1}^3` attaining minimum Ising objective value `3 - 2 * 2 = -1`, whereas the ferromagnetic
all-ones configuration `1` is suboptimal with objective value `3`. -/
theorem isingMaxCutObj_top_fin_three_min :
    Optimization.Qubo.IsIsingSpinVec (![1, -1, -1] : Fin 3 → ℝ) ∧
      IsMinOn (isingMaxCutObj (⊤ : SimpleGraph (Fin 3)))
        {σ | Optimization.Qubo.IsIsingSpinVec σ} ![1, -1, -1] ∧
      isingMaxCutObj (⊤ : SimpleGraph (Fin 3)) ![1, -1, -1] = -1 ∧
      isingMaxCutObj (⊤ : SimpleGraph (Fin 3)) 1 = 3 := by
  have hcut : (![1, -1, -1] : Fin 3 → ℝ) = cutSpinVec ({0} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp
  have hσ : Optimization.Qubo.IsIsingSpinVec (![1, -1, -1] : Fin 3 → ℝ) :=
    hcut ▸ isIsingSpinVec_cutSpinVec {0}
  have hmin : IsMinOn (isingMaxCutObj (⊤ : SimpleGraph (Fin 3)))
      {σ | Optimization.Qubo.IsIsingSpinVec σ} ![1, -1, -1] := by
    rw [isMinOn_isingMaxCutObj_iff_isMaxCut (⊤ : SimpleGraph (Fin 3)) hσ, hcut,
      spinPosFinset_cutSpinVec,
      spinNegFinset_cutSpinVec_of_isBipartition isProperCut_and_isMaxCut_top_fin_three.1.2]
    exact isProperCut_and_isMaxCut_top_fin_three.2
  have hval : isingMaxCutObj (⊤ : SimpleGraph (Fin 3)) ![1, -1, -1] = -1 := by
    rw [isingMaxCutObj_eq_of_isMinOn (⊤ : SimpleGraph (Fin 3)) hσ hmin,
      card_edgeFinset_top_fin_three, maxCutSize_top_fin_three]
    norm_num
  have hone : isingMaxCutObj (⊤ : SimpleGraph (Fin 3)) 1 = 3 := by
    have h1 := Optimization.Qubo.isIsingSpinVec_one (ι := Fin 3) (R := ℝ)
    have hp1 : spinPosFinset (1 : Fin 3 → ℝ) = Finset.univ := by ext i; simp
    have hn1 : spinNegFinset (1 : Fin 3 → ℝ) = ∅ := by
      ext i
      simp only [mem_spinNegFinset, Pi.one_apply, Finset.notMem_empty, iff_false]
      norm_num
    rw [isingMaxCutObj_eq_card_edgeFinset_sub_two_mul_cutEdgeCount (⊤ : SimpleGraph (Fin 3)) h1,
      card_edgeFinset_top_fin_three, hp1, hn1, SimpleGraph.cutEdgeCount_eq_sum_degreeIn_right,
      Finset.sum_empty]
    norm_num
  exact ⟨hσ, hmin, hval, hone⟩

end K3Benchmark

end Papers.arxiv_2305_08536
