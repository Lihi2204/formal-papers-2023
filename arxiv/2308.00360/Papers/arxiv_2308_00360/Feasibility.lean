module

public import Papers.arxiv_2308_00360.Formulation

/-!
# Feasible Sets, Relaxation Polytope, Global Optimality, and Coordinate Flattening

Lean 4 formalization of the discrete QSAP feasible set, the continuous simplex-product relaxation
polytope, global attainment for QSAP and RQSAP, and the flattening linear equivalence to
`Fin (∑ i, l i) → ℝ` in Sections 2–3 of Yukai Zheng, Weikun Chen, and Qingna Li,
*An Efficient Algorithm for Computational Protein Design Problem*
(`arXiv:2308.00360v2`, 2023-08-01, CC0 1.0, `https://arxiv.org/abs/2308.00360`).

## Main declarations

- **Feasible sets and relaxation polytope**: `Papers.arxiv_2308_00360.IsQSAPFeasible`,
  `Papers.arxiv_2308_00360.qsapFeasibleSet`,
  `Papers.arxiv_2308_00360.IsRelaxationFeasible`,
  `Papers.arxiv_2308_00360.relaxationFeasibleSet`,
  `Papers.arxiv_2308_00360.IsQSAPFeasible.isRelaxationFeasible`,
  `Papers.arxiv_2308_00360.qsapFeasibleSet_subset_relaxationFeasibleSet`,
  `Papers.arxiv_2308_00360.IsRelaxationFeasible.le_one`,
  `Papers.arxiv_2308_00360.IsRelaxationFeasible.blockPosSupport_nonempty`,
  `Papers.arxiv_2308_00360.IsRelaxationFeasible.l0Norm_ge`,
  `Papers.arxiv_2308_00360.IsQSAPFeasible.existsUnique_eq_one`,
  `Papers.arxiv_2308_00360.isQSAPFeasible_iff_isRelaxationFeasible_and_l0Norm_eq`,
  `Papers.arxiv_2308_00360.posSupport_eq_argmaxSupport_of_isQSAPFeasible`,
  `Papers.arxiv_2308_00360.isRelaxationFeasible_blockUpdate`,
  `Papers.arxiv_2308_00360.isRelaxationFeasible_blockUpdate_single`,
  `Papers.arxiv_2308_00360.isQSAPFeasible_of_choice`,
  `Papers.arxiv_2308_00360.nonempty_qsapFeasibleSet`,
  `Papers.arxiv_2308_00360.nonempty_relaxationFeasibleSet`,
  `Papers.arxiv_2308_00360.finite_qsapFeasibleSet`,
  `Papers.arxiv_2308_00360.isRelaxationFeasible_iff_blockVec_mem_stdSimplex`,
  `Papers.arxiv_2308_00360.convex_relaxationFeasibleSet`,
  `Papers.arxiv_2308_00360.isCompact_relaxationFeasibleSet`,
  `Papers.arxiv_2308_00360.isClosed_relaxationFeasibleSet`,
  `Papers.arxiv_2308_00360.isCompact_relaxationFeasibleSet_lp`.
- **Optimality and attainment**: `Papers.arxiv_2308_00360.IsQSAPOptimal`,
  `Papers.arxiv_2308_00360.IsRelaxationOptimal`, `Papers.arxiv_2308_00360.IsCPDOptimal`,
  `Papers.arxiv_2308_00360.isCPDOptimal_iff_isQSAPOptimal`,
  `Papers.arxiv_2308_00360.exists_isQSAPOptimal`,
  `Papers.arxiv_2308_00360.exists_isRelaxationOptimal`.
- **Flattening bridge**: `Papers.arxiv_2308_00360.flattenVec`,
  `Papers.arxiv_2308_00360.flattenMat`, `Papers.arxiv_2308_00360.flattenVec_dotProduct`,
  `Papers.arxiv_2308_00360.flattenMat_mulVec`,
  `Papers.arxiv_2308_00360.isSymm_flattenMat_iff`,
  `Papers.arxiv_2308_00360.qsapObj_flattenVec`,
  `Papers.arxiv_2308_00360.isQSAPFeasible_flattenVec_iff`,
  `Papers.arxiv_2308_00360.isRelaxationFeasible_flattenVec_iff`,
  `Papers.arxiv_2308_00360.l0Norm_flattenVec`,
  `Papers.arxiv_2308_00360.isQSAPOptimal_flattenVec_iff`,
  `Papers.arxiv_2308_00360.isRelaxationOptimal_flattenVec_iff`.

## Source correspondence

Source file: `interactnlmsample.tex` (`arXiv:2308.00360v2`):

- Section 2, Eqs. (1) and (4):
  - Discrete feasibility and optimality: `IsQSAPFeasible`, `qsapFeasibleSet`, `IsQSAPOptimal`,
    `IsCPDOptimal`, `isCPDOptimal_iff_isQSAPOptimal`, `exists_isQSAPOptimal`.
  - Flat coordinate realization in $\mathbb{R}^m$ with $m = \sum_i l_i$: `flattenVec`,
    `flattenMat`, `flattenVec_dotProduct`, `flattenMat_mulVec`, `isSymm_flattenMat_iff`,
    `qsapObj_flattenVec`, `isQSAPFeasible_flattenVec_iff`,
    `isRelaxationFeasible_flattenVec_iff`, `l0Norm_flattenVec`, `isQSAPOptimal_flattenVec_iff`,
    `isRelaxationOptimal_flattenVec_iff`.
- Section 3, Eq. (5):
  - Continuous relaxation polytope and optimality: `IsRelaxationFeasible`,
    `relaxationFeasibleSet`, `IsRelaxationOptimal`, `exists_isRelaxationOptimal`,
    `isRelaxationFeasible_iff_blockVec_mem_stdSimplex`, `convex_relaxationFeasibleSet`,
    `isClosed_relaxationFeasibleSet`, `isCompact_relaxationFeasibleSet`,
    `isCompact_relaxationFeasibleSet_lp`,
    `isQSAPFeasible_iff_isRelaxationFeasible_and_l0Norm_eq`,
    `posSupport_eq_argmaxSupport_of_isQSAPFeasible`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2308_00360

/-! ### 1. Feasible Sets, Relaxation Polytope, and Optimality -/

section FeasibilityAndOptimality

variable {ι : Type*} {κ : ι → Type*}

/-- Binary block-assignment feasibility predicate for the QSAP: each block sums to `1` and every
entry lies in `{0, 1}`. -/
def IsQSAPFeasible [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ℝ) : Prop :=
  (∀ i, ∑ r, x ⟨i, r⟩ = 1) ∧ (∀ i r, x ⟨i, r⟩ = 0 ∨ x ⟨i, r⟩ = 1)

/-- Definitional unfolding of `Papers.arxiv_2308_00360.IsQSAPFeasible`. -/
theorem isQSAPFeasible_def [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ℝ) :
    IsQSAPFeasible x = ((∀ i, ∑ r, x ⟨i, r⟩ = 1) ∧ (∀ i r, x ⟨i, r⟩ = 0 ∨ x ⟨i, r⟩ = 1)) := rfl

/-- Characterization of `Papers.arxiv_2308_00360.IsQSAPFeasible`. -/
@[simp, grind =]
lemma isQSAPFeasible_iff [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ} :
    IsQSAPFeasible x ↔ (∀ i, ∑ r, x ⟨i, r⟩ = 1) ∧ (∀ i r, x ⟨i, r⟩ = 0 ∨ x ⟨i, r⟩ = 1) :=
  Iff.rfl

/-- Each block of a QSAP-feasible vector sums to `1`. -/
lemma IsQSAPFeasible.sum_eq_one [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ}
    (hx : IsQSAPFeasible x) (i : ι) : ∑ r, x ⟨i, r⟩ = 1 :=
  hx.1 i

/-- Every coordinate of a QSAP-feasible vector equals `0` or `1`. -/
lemma IsQSAPFeasible.eq_zero_or_eq_one [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ}
    (hx : IsQSAPFeasible x) (i : ι) (r : κ i) : x ⟨i, r⟩ = 0 ∨ x ⟨i, r⟩ = 1 :=
  hx.2 i r

/-- Feasible set of the discrete QSAP. -/
def qsapFeasibleSet [∀ i, Fintype (κ i)] : Set ((Σ i, κ i) → ℝ) :=
  {x | IsQSAPFeasible x}

/-- Definitional unfolding of `Papers.arxiv_2308_00360.qsapFeasibleSet`. -/
theorem qsapFeasibleSet_def [∀ i, Fintype (κ i)] :
    (qsapFeasibleSet (ι := ι) (κ := κ)) = {x | IsQSAPFeasible x} := rfl

/-- Membership characterization for `Papers.arxiv_2308_00360.qsapFeasibleSet`. -/
@[simp, grind =]
lemma mem_qsapFeasibleSet_iff [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ} :
    x ∈ qsapFeasibleSet ↔ IsQSAPFeasible x := Iff.rfl

/-- Continuous-relaxation feasibility predicate (RQSAP): each block sums to `1` and every entry is
nonnegative. -/
def IsRelaxationFeasible [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ℝ) : Prop :=
  (∀ i, ∑ r, x ⟨i, r⟩ = 1) ∧ (∀ i r, 0 ≤ x ⟨i, r⟩)

/-- Definitional unfolding of `Papers.arxiv_2308_00360.IsRelaxationFeasible`. -/
theorem isRelaxationFeasible_def [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ℝ) :
    IsRelaxationFeasible x = ((∀ i, ∑ r, x ⟨i, r⟩ = 1) ∧ (∀ i r, 0 ≤ x ⟨i, r⟩)) := rfl

/-- Characterization of `Papers.arxiv_2308_00360.IsRelaxationFeasible`. -/
@[simp, grind =]
lemma isRelaxationFeasible_iff [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ} :
    IsRelaxationFeasible x ↔ (∀ i, ∑ r, x ⟨i, r⟩ = 1) ∧ (∀ i r, 0 ≤ x ⟨i, r⟩) :=
  Iff.rfl

/-- Each block of a relaxation-feasible vector sums to `1`. -/
lemma IsRelaxationFeasible.sum_eq_one [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ}
    (hx : IsRelaxationFeasible x) (i : ι) : ∑ r, x ⟨i, r⟩ = 1 :=
  hx.1 i

/-- Every coordinate of a relaxation-feasible vector is nonnegative. -/
lemma IsRelaxationFeasible.nonneg [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ}
    (hx : IsRelaxationFeasible x) (i : ι) (r : κ i) : 0 ≤ x ⟨i, r⟩ :=
  hx.2 i r

/-- Feasible polytope of the continuous relaxation RQSAP. -/
def relaxationFeasibleSet [∀ i, Fintype (κ i)] : Set ((Σ i, κ i) → ℝ) :=
  {x | IsRelaxationFeasible x}

/-- Definitional unfolding of `Papers.arxiv_2308_00360.relaxationFeasibleSet`. -/
theorem relaxationFeasibleSet_def [∀ i, Fintype (κ i)] :
    (relaxationFeasibleSet (ι := ι) (κ := κ)) = {x | IsRelaxationFeasible x} := rfl

/-- Membership characterization for `Papers.arxiv_2308_00360.relaxationFeasibleSet`. -/
@[simp, grind =]
lemma mem_relaxationFeasibleSet_iff [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ} :
    x ∈ relaxationFeasibleSet ↔ IsRelaxationFeasible x := Iff.rfl

/-- Every QSAP-feasible vector is feasible for the continuous relaxation. -/
theorem IsQSAPFeasible.isRelaxationFeasible [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ}
    (hx : IsQSAPFeasible x) : IsRelaxationFeasible x :=
  ⟨hx.1, fun i r ↦ by rcases hx.2 i r with h0 | h1 <;> linarith⟩

/-- The QSAP feasible set is contained in the relaxation polytope. -/
theorem qsapFeasibleSet_subset_relaxationFeasibleSet [∀ i, Fintype (κ i)] :
    (qsapFeasibleSet (ι := ι) (κ := κ)) ⊆ relaxationFeasibleSet :=
  fun _ hx ↦ hx.isRelaxationFeasible

/-- Every coordinate of a relaxation-feasible vector is at most `1`. -/
theorem IsRelaxationFeasible.le_one [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ}
    (hx : IsRelaxationFeasible x) (i : ι) (r : κ i) : x ⟨i, r⟩ ≤ 1 := by
  rw [← hx.sum_eq_one i]
  exact Finset.single_le_sum (fun s _ ↦ hx.nonneg i s) (Finset.mem_univ r)

/-- Every block of a relaxation-feasible vector has nonempty positive support. -/
theorem IsRelaxationFeasible.blockPosSupport_nonempty [∀ i, Fintype (κ i)]
    {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationFeasible x) (i : ι) :
    (blockPosSupport x i).Nonempty := by
  by_contra hne
  have hzero : ∀ r, x ⟨i, r⟩ = 0 := by
    intro r
    have hnot : r ∉ blockPosSupport x i := fun hr ↦ hne ⟨r, hr⟩
    rw [mem_blockPosSupport_iff, not_lt] at hnot
    exact le_antisymm hnot (hx.nonneg i r)
  have hsum : (∑ r, x ⟨i, r⟩) = 0 := Finset.sum_eq_zero fun r _ ↦ hzero r
  linarith [hx.sum_eq_one i]

/-- Every relaxation-feasible vector has at least `Fintype.card ι` nonzero entries. -/
theorem IsRelaxationFeasible.l0Norm_ge [Fintype ι] [∀ i, Fintype (κ i)]
    {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationFeasible x) :
    Fintype.card ι ≤ l0Norm x := by
  have hcard : Fintype.card ι = ∑ _i : ι, (1 : ℕ) := by simp
  rw [l0Norm_eq_sum_blockL0Norm, hcard]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨r, hr⟩ := hx.blockPosSupport_nonempty i
  rw [mem_blockPosSupport_iff] at hr
  rw [blockL0Norm_def]
  exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr.ne'⟩⟩

/-- In each block of a QSAP-feasible vector, there is a unique rotamer assigned value `1`. -/
theorem IsQSAPFeasible.existsUnique_eq_one [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ}
    (hx : IsQSAPFeasible x) (i : ι) : ∃! r : κ i, x ⟨i, r⟩ = 1 := by
  classical
  obtain ⟨r₀, hr₀⟩ := hx.isRelaxationFeasible.blockPosSupport_nonempty i
  rw [mem_blockPosSupport_iff] at hr₀
  have hr₀_eq : x ⟨i, r₀⟩ = 1 := by
    rcases hx.eq_zero_or_eq_one i r₀ with h0 | h1
    · linarith
    · exact h1
  refine ⟨r₀, hr₀_eq, fun r hr ↦ ?_⟩
  by_contra hne
  have hle : x ⟨i, r₀⟩ + x ⟨i, r⟩ ≤ ∑ s, x ⟨i, s⟩ := by
    have hsub : {r₀, r} ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun s _ _ ↦ hx.isRelaxationFeasible.nonneg i s)
    rwa [Finset.sum_pair (Ne.symm hne)] at hsum
  linarith [hx.sum_eq_one i]

/-- A vector is QSAP-feasible if and only if it is relaxation-feasible and has exact $\ell_0$
sparsity `Fintype.card ι`. -/
theorem isQSAPFeasible_iff_isRelaxationFeasible_and_l0Norm_eq [Fintype ι] [∀ i, Fintype (κ i)]
    {x : (Σ i, κ i) → ℝ} :
    IsQSAPFeasible x ↔ IsRelaxationFeasible x ∧ l0Norm x = Fintype.card ι := by
  classical
  constructor
  · intro hx
    refine ⟨hx.isRelaxationFeasible, ?_⟩
    have hcard : Fintype.card ι = ∑ _i : ι, (1 : ℕ) := by simp
    rw [l0Norm_eq_sum_blockL0Norm, hcard]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨r₀, hr₀, huniq⟩ := hx.existsUnique_eq_one i
    rw [blockL0Norm_def]
    have hfilter : (Finset.univ.filter fun r : κ i ↦ x ⟨i, r⟩ ≠ 0) = {r₀} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hne
        rcases hx.eq_zero_or_eq_one i r with h0 | h1
        · exact absurd h0 hne
        · exact huniq r h1
      · rintro rfl
        linarith
    rw [hfilter, Finset.card_singleton]
  · rintro ⟨hx, hl0⟩
    refine ⟨hx.1, fun i r ↦ ?_⟩
    have hge1 : ∀ j, 1 ≤ blockL0Norm x j := fun j ↦ by
      obtain ⟨s, hs⟩ := hx.blockPosSupport_nonempty j
      rw [mem_blockPosSupport_iff] at hs
      rw [blockL0Norm_def]
      exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.ne'⟩⟩
    have hsum1 : ∑ j : ι, blockL0Norm x j = ∑ _j : ι, (1 : ℕ) := by
      simpa [l0Norm_eq_sum_blockL0Norm] using hl0
    have hall1 : ∀ j : ι, blockL0Norm x j = 1 := fun j ↦ by
      have hle : ∀ k ∈ Finset.univ, 1 ≤ blockL0Norm x k := fun k _ ↦ hge1 k
      exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum1.symm j (Finset.mem_univ j)).symm
    have hall1_i := hall1 i
    rw [blockL0Norm_def] at hall1_i
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hall1_i
    have hmem : ∀ s : κ i, x ⟨i, s⟩ ≠ 0 ↔ s = r₀ := fun s ↦ by
      have hs : s ∈ Finset.univ.filter (fun t ↦ x ⟨i, t⟩ ≠ 0) ↔ s ∈ ({r₀} : Finset (κ i)) := by
        rw [hr₀]
      simpa using hs
    by_cases hrs : r = r₀
    · right
      have hother : ∀ s ∈ Finset.univ.erase r₀, x ⟨i, s⟩ = 0 := fun s hs ↦ by
        by_contra hne
        exact (Finset.mem_erase.mp hs).1 ((hmem s).mp hne)
      have hsum := hx.sum_eq_one i
      rw [← Finset.add_sum_erase Finset.univ (fun s ↦ x ⟨i, s⟩) (Finset.mem_univ r₀),
        Finset.sum_eq_zero hother, add_zero] at hsum
      rwa [hrs]
    · left
      by_contra hne
      exact hrs ((hmem r).mp hne)

/-- For any QSAP-feasible vector, the positive support coincides with the global argmax set. -/
theorem posSupport_eq_argmaxSupport_of_isQSAPFeasible [Fintype ι] [∀ i, Fintype (κ i)]
    {x : (Σ i, κ i) → ℝ} (hx : IsQSAPFeasible x) :
    posSupport x = argmaxSupport x := by
  ext ⟨i, r⟩
  simp only [mem_posSupport_iff, mem_argmaxSupport_iff, mem_blockArgmax_iff]
  obtain ⟨r₀, hr₀, -⟩ := hx.existsUnique_eq_one i
  constructor
  · intro hpos s
    have hr1 : x ⟨i, r⟩ = 1 := by
      rcases hx.eq_zero_or_eq_one i r with h0 | h1
      · linarith
      · exact h1
    rw [hr1]
    exact hx.isRelaxationFeasible.le_one i s
  · intro hmax
    have hle : 1 ≤ x ⟨i, r⟩ := by simpa [hr₀] using hmax r₀
    linarith

/-- Updating block `j` of a relaxation-feasible vector with a simplex-feasible block `u`
preserves relaxation feasibility. -/
theorem isRelaxationFeasible_blockUpdate [DecidableEq ι] [∀ i, Fintype (κ i)]
    {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationFeasible x) (j : ι) {u : κ j → ℝ}
    (hu_sum : ∑ r, u r = 1) (hu_nn : ∀ r, 0 ≤ u r) :
    IsRelaxationFeasible (blockUpdate x j u) := by
  refine ⟨fun i ↦ ?_, fun i r ↦ ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · simpa using hu_sum
    · simpa [hij] using hx.sum_eq_one i
  · rcases eq_or_ne i j with rfl | hij
    · simpa using hu_nn r
    · simpa [hij] using hx.nonneg i r

/-- Updating block `j` of a relaxation-feasible vector to a single-rotamer basis vector
`Pi.single s₀ (1 : ℝ)` preserves relaxation feasibility. -/
theorem isRelaxationFeasible_blockUpdate_single [DecidableEq ι] [∀ i, Fintype (κ i)]
    {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationFeasible x) (j : ι) [DecidableEq (κ j)]
    (s₀ : κ j) :
    IsRelaxationFeasible (blockUpdate x j (Pi.single s₀ (1 : ℝ))) := by
  refine isRelaxationFeasible_blockUpdate hx j (by simp) fun r ↦ ?_
  rcases eq_or_ne r s₀ with rfl | hrs
  · simp
  · simp [hrs]

/-- Any rotamer selection function `sel : (i : ι) → κ i` defines a QSAP-feasible vector. -/
theorem isQSAPFeasible_of_choice [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (sel : (i : ι) → κ i) :
    IsQSAPFeasible (fun p : Σ i, κ i ↦ if p.2 = sel p.1 then (1 : ℝ) else 0) := by
  refine ⟨fun i ↦ by simp, fun i r ↦ ?_⟩
  dsimp only
  split_ifs <;> simp

/-- When every block has at least one rotamer, the QSAP feasible set is nonempty. -/
theorem nonempty_qsapFeasibleSet [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] :
    (qsapFeasibleSet (ι := ι) (κ := κ)).Nonempty := by
  classical
  let sel : (i : ι) → κ i := fun i ↦ Classical.arbitrary (κ i)
  exact ⟨fun p ↦ if p.2 = sel p.1 then 1 else 0, isQSAPFeasible_of_choice sel⟩

/-- When every block has at least one rotamer, the relaxation polytope is nonempty. -/
theorem nonempty_relaxationFeasibleSet [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] :
    (relaxationFeasibleSet (ι := ι) (κ := κ)).Nonempty :=
  nonempty_qsapFeasibleSet.mono qsapFeasibleSet_subset_relaxationFeasibleSet

/-- The QSAP feasible set is finite. -/
theorem finite_qsapFeasibleSet [Finite ι] [∀ i, Fintype (κ i)] :
    (qsapFeasibleSet (ι := ι) (κ := κ)).Finite := by
  refine Set.Finite.subset (Set.Finite.pi fun _ : Σ i, κ i ↦
    (Set.finite_singleton (1 : ℝ)).insert 0) ?_
  intro x hx p _
  rcases hx.eq_zero_or_eq_one p.1 p.2 with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Bridge between relaxation feasibility and `Convexity.StdSimplex ℝ (κ i)`: a vector is
relaxation-feasible if and only if each block slice lies in the standard simplex weights. -/
theorem isRelaxationFeasible_iff_blockVec_mem_stdSimplex [∀ i, Fintype (κ i)]
    {x : (Σ i, κ i) → ℝ} :
    IsRelaxationFeasible x ↔
      ∀ i, blockVec x i ∈ Set.range (fun t : Convexity.StdSimplex ℝ (κ i) ↦ ⇑t.weights) := by
  simp only [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff, isRelaxationFeasible_iff,
    blockVec_apply]
  constructor
  · rintro ⟨hsum, hnonneg⟩ i
    exact ⟨hnonneg i, hsum i⟩
  · intro h
    exact ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩

/-- The continuous-relaxation feasible polytope `relaxationFeasibleSet` is convex. -/
theorem convex_relaxationFeasibleSet [∀ i, Fintype (κ i)] :
    Convex ℝ (relaxationFeasibleSet (ι := ι) (κ := κ)) := by
  intro x hx y hy a b ha hb hab
  rw [mem_relaxationFeasibleSet_iff, isRelaxationFeasible_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, fun i r ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.1 i, hy.1 i, mul_one, hab]
  · exact add_nonneg (mul_nonneg ha (hx.2 i r)) (mul_nonneg hb (hy.2 i r))

private def blockHomeomorph : ((Σ i, κ i) → ℝ) ≃ₜ (∀ i, κ i → ℝ) where
  toFun := blockVec
  invFun y p := y p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun r ↦
    continuous_apply (⟨i, r⟩ : Σ i, κ i)
  continuous_invFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)

/-- The continuous-relaxation feasible polytope `relaxationFeasibleSet` is compact. -/
theorem isCompact_relaxationFeasibleSet [∀ i, Fintype (κ i)] :
    IsCompact (relaxationFeasibleSet (ι := ι) (κ := κ)) := by
  have heq : (relaxationFeasibleSet (ι := ι) (κ := κ)) =
      blockHomeomorph ⁻¹' (Set.univ.pi fun i ↦
        Set.range (fun t : Convexity.StdSimplex ℝ (κ i) ↦ ⇑t.weights)) := by
    ext x
    simp only [mem_relaxationFeasibleSet_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_const]
    exact isRelaxationFeasible_iff_blockVec_mem_stdSimplex
  rw [heq, blockHomeomorph.isCompact_preimage]
  exact isCompact_univ_pi fun i ↦
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (κ i)).continuous

/-- The continuous-relaxation feasible polytope `relaxationFeasibleSet` is closed. -/
theorem isClosed_relaxationFeasibleSet [∀ i, Fintype (κ i)] :
    IsClosed (relaxationFeasibleSet (ι := ι) (κ := κ)) :=
  isCompact_relaxationFeasibleSet.isClosed

/-- In `EuclideanSpace ℝ (Σ i, κ i)`, the relaxation feasible set is compact. -/
theorem isCompact_relaxationFeasibleSet_lp [∀ i, Fintype (κ i)] :
    IsCompact ((WithLp.equiv 2 ((Σ i, κ i) → ℝ)) ⁻¹'
      (relaxationFeasibleSet (ι := ι) (κ := κ))) :=
  (PiLp.homeomorph 2 (fun _ : Σ i, κ i ↦ ℝ)).isCompact_preimage.mpr
    isCompact_relaxationFeasibleSet

/-- Global optimality predicate for the discrete quadratic semi-assignment problem. -/
def IsQSAPOptimal [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) (x : (Σ i, κ i) → ℝ) : Prop :=
  IsQSAPFeasible x ∧ ∀ y, IsQSAPFeasible y → qsapObj a B x ≤ qsapObj a B y

/-- Definitional unfolding of `Papers.arxiv_2308_00360.IsQSAPOptimal`. -/
theorem isQSAPOptimal_def [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) (x : (Σ i, κ i) → ℝ) :
    IsQSAPOptimal a B x =
      (IsQSAPFeasible x ∧ ∀ y, IsQSAPFeasible y → qsapObj a B x ≤ qsapObj a B y) := rfl

/-- Characterization of `Papers.arxiv_2308_00360.IsQSAPOptimal`. -/
@[simp, grind =]
lemma isQSAPOptimal_iff [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ} {x : (Σ i, κ i) → ℝ} :
    IsQSAPOptimal a B x ↔
      IsQSAPFeasible x ∧ ∀ y, IsQSAPFeasible y → qsapObj a B x ≤ qsapObj a B y :=
  Iff.rfl

/-- A QSAP-optimal vector is QSAP-feasible. -/
lemma IsQSAPOptimal.isQSAPFeasible [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ} {x : (Σ i, κ i) → ℝ}
    (hx : IsQSAPOptimal a B x) : IsQSAPFeasible x :=
  hx.1

/-- A QSAP-optimal vector attains a minimum objective value over all QSAP-feasible vectors. -/
lemma IsQSAPOptimal.le_of_isQSAPFeasible [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ} {x : (Σ i, κ i) → ℝ}
    (hx : IsQSAPOptimal a B x) {y : (Σ i, κ i) → ℝ} (hy : IsQSAPFeasible y) :
    qsapObj a B x ≤ qsapObj a B y :=
  hx.2 y hy

/-- Global optimality predicate for the continuous simplex-product relaxation of the QSAP. -/
def IsRelaxationOptimal [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) (x : (Σ i, κ i) → ℝ) : Prop :=
  IsRelaxationFeasible x ∧ ∀ y, IsRelaxationFeasible y → qsapObj a B x ≤ qsapObj a B y

/-- Definitional unfolding of `Papers.arxiv_2308_00360.IsRelaxationOptimal`. -/
theorem isRelaxationOptimal_def [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) (x : (Σ i, κ i) → ℝ) :
    IsRelaxationOptimal a B x =
      (IsRelaxationFeasible x ∧ ∀ y, IsRelaxationFeasible y → qsapObj a B x ≤ qsapObj a B y) :=
  rfl

/-- Characterization of `Papers.arxiv_2308_00360.IsRelaxationOptimal`. -/
@[simp, grind =]
lemma isRelaxationOptimal_iff [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ} {x : (Σ i, κ i) → ℝ} :
    IsRelaxationOptimal a B x ↔
      IsRelaxationFeasible x ∧ ∀ y, IsRelaxationFeasible y → qsapObj a B x ≤ qsapObj a B y :=
  Iff.rfl

/-- A relaxation-optimal vector is relaxation-feasible. -/
lemma IsRelaxationOptimal.isRelaxationFeasible [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ} {x : (Σ i, κ i) → ℝ}
    (hx : IsRelaxationOptimal a B x) : IsRelaxationFeasible x :=
  hx.1

/-- A relaxation-optimal vector attains a minimum objective value over all relaxation-feasible
vectors. -/
lemma IsRelaxationOptimal.le_of_isRelaxationFeasible [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ} {x : (Σ i, κ i) → ℝ}
    (hx : IsRelaxationOptimal a B x) {y : (Σ i, κ i) → ℝ} (hy : IsRelaxationFeasible y) :
    qsapObj a B x ≤ qsapObj a B y :=
  hx.2 y hy

/-- Global optimality predicate for the direct computational protein design (CPD) energy model. -/
def IsCPDOptimal [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (u : (i : ι) → κ i → ℝ) (w : (i j : ι) → i < j → κ i → κ j → ℝ)
    (x : (Σ i, κ i) → ℝ) : Prop :=
  IsQSAPFeasible x ∧ ∀ y, IsQSAPFeasible y → cpdObj u w x ≤ cpdObj u w y

/-- Definitional unfolding of `Papers.arxiv_2308_00360.IsCPDOptimal`. -/
theorem isCPDOptimal_def [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (u : (i : ι) → κ i → ℝ) (w : (i j : ι) → i < j → κ i → κ j → ℝ)
    (x : (Σ i, κ i) → ℝ) :
    IsCPDOptimal u w x =
      (IsQSAPFeasible x ∧ ∀ y, IsQSAPFeasible y → cpdObj u w x ≤ cpdObj u w y) := rfl

/-- Characterization of `Papers.arxiv_2308_00360.IsCPDOptimal`. -/
@[simp, grind =]
lemma isCPDOptimal_iff [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    {u : (i : ι) → κ i → ℝ} {w : (i j : ι) → i < j → κ i → κ j → ℝ}
    {x : (Σ i, κ i) → ℝ} :
    IsCPDOptimal u w x ↔
      IsQSAPFeasible x ∧ ∀ y, IsQSAPFeasible y → cpdObj u w x ≤ cpdObj u w y :=
  Iff.rfl

/-- A CPD-optimal vector is QSAP-feasible. -/
lemma IsCPDOptimal.isQSAPFeasible [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    {u : (i : ι) → κ i → ℝ} {w : (i j : ι) → i < j → κ i → κ j → ℝ}
    {x : (Σ i, κ i) → ℝ} (hx : IsCPDOptimal u w x) : IsQSAPFeasible x :=
  hx.1

/-- A CPD-optimal vector attains a minimum CPD energy over all QSAP-feasible vectors. -/
lemma IsCPDOptimal.le_of_isQSAPFeasible [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    {u : (i : ι) → κ i → ℝ} {w : (i j : ι) → i < j → κ i → κ j → ℝ}
    {x : (Σ i, κ i) → ℝ} (hx : IsCPDOptimal u w x) {y : (Σ i, κ i) → ℝ}
    (hy : IsQSAPFeasible y) :
    cpdObj u w x ≤ cpdObj u w y :=
  hx.2 y hy

/-- Direct CPD optimality is equivalent to QSAP optimality for `(cpdLinearVec u,
cpdInteractionMat w)`. -/
theorem isCPDOptimal_iff_isQSAPOptimal [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    {u : (i : ι) → κ i → ℝ} {w : (i j : ι) → i < j → κ i → κ j → ℝ}
    {x : (Σ i, κ i) → ℝ} :
    IsCPDOptimal u w x ↔ IsQSAPOptimal (cpdLinearVec u) (cpdInteractionMat w) x := by
  simp only [isCPDOptimal_iff, isQSAPOptimal_iff, qsapObj_cpd_eq_cpdObj]

/-- Whenever every position has at least one rotamer, the discrete QSAP admits a global
optimal solution. -/
theorem exists_isQSAPOptimal [Fintype ι] [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) :
    ∃ x, IsQSAPOptimal a B x := by
  have hfin : (qsapFeasibleSet (ι := ι) (κ := κ)).Finite := finite_qsapFeasibleSet
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := nonempty_qsapFeasibleSet (ι := ι) (κ := κ)
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  obtain ⟨x, hx_mem, hx_min⟩ := hfin.toFinset.exists_min_image (qsapObj a B) hne
  exact ⟨x, hfin.mem_toFinset.mp hx_mem,
    fun y hy ↦ hx_min y (hfin.mem_toFinset.mpr hy)⟩

/-- Whenever every position has at least one rotamer, the continuous relaxation RQSAP admits a
global optimal solution. -/
theorem exists_isRelaxationOptimal [Fintype ι] [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) :
    ∃ x, IsRelaxationOptimal a B x := by
  obtain ⟨x, hx_mem, hx_min⟩ := isCompact_relaxationFeasibleSet.exists_isMinOn
    (nonempty_relaxationFeasibleSet (ι := ι) (κ := κ)) (continuous_qsapObj a B).continuousOn
  exact ⟨x, hx_mem, fun y hy ↦ hx_min hy⟩

end FeasibilityAndOptimality

/-! ### 2. Flattening Bridge (`Fin n`, `Fin (l i)`, `Fin m`) -/

section FlatteningBridge

variable {n : ℕ} {l : Fin n → ℕ}

/-- Linear equivalence flattening a block-indexed vector `(Σ i : Fin n, Fin (l i)) → ℝ` to a
vector in `Fin (∑ i, l i) → ℝ` via `finSigmaFinEquiv`. -/
def flattenVec : ((Σ i : Fin n, Fin (l i)) → ℝ) ≃ₗ[ℝ] (Fin (∑ i, l i) → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ finSigmaFinEquiv.symm

/-- Definitional unfolding of `Papers.arxiv_2308_00360.flattenVec`. -/
theorem flattenVec_def :
    (flattenVec (n := n) (l := l)) =
      LinearEquiv.funCongrLeft ℝ ℝ finSigmaFinEquiv.symm := rfl

/-- Coordinate evaluation of `Papers.arxiv_2308_00360.flattenVec`. -/
@[simp, grind =]
lemma flattenVec_apply (x : (Σ i : Fin n, Fin (l i)) → ℝ) (k : Fin (∑ i, l i)) :
    flattenVec x k = x (finSigmaFinEquiv.symm k) := rfl

/-- Coordinate evaluation of `(Papers.arxiv_2308_00360.flattenVec).symm`. -/
@[simp, grind =]
lemma flattenVec_symm_apply (y : Fin (∑ i, l i) → ℝ) (p : Σ i : Fin n, Fin (l i)) :
    flattenVec.symm y p = y (finSigmaFinEquiv p) := rfl

/-- Linear equivalence flattening a block-indexed matrix to `Matrix (Fin m) (Fin m) ℝ` with
`m = ∑ i, l i` via `Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv`. -/
def flattenMat :
    Matrix (Σ i : Fin n, Fin (l i)) (Σ i : Fin n, Fin (l i)) ℝ ≃ₗ[ℝ]
      Matrix (Fin (∑ i, l i)) (Fin (∑ i, l i)) ℝ :=
  Matrix.reindexLinearEquiv ℝ ℝ finSigmaFinEquiv finSigmaFinEquiv

/-- Definitional unfolding of `Papers.arxiv_2308_00360.flattenMat`. -/
theorem flattenMat_def (B : Matrix (Σ i : Fin n, Fin (l i)) (Σ i : Fin n, Fin (l i)) ℝ) :
    flattenMat B = Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv B := rfl

/-- Entrywise evaluation of `Papers.arxiv_2308_00360.flattenMat`. -/
@[simp, grind =]
lemma flattenMat_apply (B : Matrix (Σ i : Fin n, Fin (l i)) (Σ i : Fin n, Fin (l i)) ℝ)
    (i j : Fin (∑ k, l k)) :
    flattenMat B i j = B (finSigmaFinEquiv.symm i) (finSigmaFinEquiv.symm j) := rfl

/-- Entrywise evaluation of `(Papers.arxiv_2308_00360.flattenMat).symm`. -/
@[simp, grind =]
lemma flattenMat_symm_apply (C : Matrix (Fin (∑ k, l k)) (Fin (∑ k, l k)) ℝ)
    (p q : Σ i : Fin n, Fin (l i)) :
    flattenMat.symm C p q = C (finSigmaFinEquiv p) (finSigmaFinEquiv q) := rfl

/-- `flattenVec` preserves Euclidean dot products. -/
theorem flattenVec_dotProduct (x y : (Σ i : Fin n, Fin (l i)) → ℝ) :
    flattenVec x ⬝ᵥ flattenVec y = x ⬝ᵥ y := by
  simp only [dotProduct, flattenVec_apply]
  exact Equiv.sum_comp finSigmaFinEquiv.symm fun p ↦ x p * y p

/-- `flattenMat` and `flattenVec` intertwine matrix-vector multiplication. -/
theorem flattenMat_mulVec (B : Matrix (Σ i : Fin n, Fin (l i)) (Σ i : Fin n, Fin (l i)) ℝ)
    (x : (Σ i : Fin n, Fin (l i)) → ℝ) :
    flattenMat B *ᵥ flattenVec x = flattenVec (B *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, flattenMat_apply, flattenVec_apply]
  exact Equiv.sum_comp finSigmaFinEquiv.symm fun q ↦ B (finSigmaFinEquiv.symm k) q * x q

/-- `flattenMat B` is symmetric if and only if `B` is symmetric. -/
theorem isSymm_flattenMat_iff
    (B : Matrix (Σ i : Fin n, Fin (l i)) (Σ i : Fin n, Fin (l i)) ℝ) :
    (flattenMat B).IsSymm ↔ B.IsSymm := by
  rw [Matrix.IsSymm, Matrix.IsSymm]
  have htr : (flattenMat B)ᵀ = flattenMat Bᵀ :=
    Matrix.transpose_reindex finSigmaFinEquiv finSigmaFinEquiv B
  rw [htr]
  exact flattenMat.injective.eq_iff

/-- `flattenVec` and `flattenMat` preserve the QSAP objective `qsapObj`. -/
theorem qsapObj_flattenVec (a : (Σ i : Fin n, Fin (l i)) → ℝ)
    (B : Matrix (Σ i : Fin n, Fin (l i)) (Σ i : Fin n, Fin (l i)) ℝ)
    (x : (Σ i : Fin n, Fin (l i)) → ℝ) :
    (1 / 2 : ℝ) * (flattenVec x ⬝ᵥ (flattenMat B *ᵥ flattenVec x)) +
        flattenVec a ⬝ᵥ flattenVec x = qsapObj a B x := by
  rw [qsapObj_def, flattenMat_mulVec, flattenVec_dotProduct, flattenVec_dotProduct]

/-- QSAP feasibility in block coordinates is equivalent to the flattened constraints on
`Fin (∑ i, l i) → ℝ`. -/
theorem isQSAPFeasible_flattenVec_iff (x : (Σ i : Fin n, Fin (l i)) → ℝ) :
    IsQSAPFeasible x ↔
      (∀ i : Fin n, ∑ r : Fin (l i), flattenVec x (finSigmaFinEquiv ⟨i, r⟩) = 1) ∧
        (∀ k : Fin (∑ i, l i), flattenVec x k = 0 ∨ flattenVec x k = 1) := by
  rw [isQSAPFeasible_iff]
  constructor
  · rintro ⟨hsum, hbin⟩
    refine ⟨fun i ↦ by simpa using hsum i, fun k ↦ ?_⟩
    simpa using hbin (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  · rintro ⟨hsum, hbin⟩
    refine ⟨fun i ↦ by simpa using hsum i, fun i r ↦ ?_⟩
    simpa using hbin (finSigmaFinEquiv ⟨i, r⟩)

/-- Relaxation feasibility in block coordinates is equivalent to the flattened simplex constraints
on `Fin (∑ i, l i) → ℝ`. -/
theorem isRelaxationFeasible_flattenVec_iff (x : (Σ i : Fin n, Fin (l i)) → ℝ) :
    IsRelaxationFeasible x ↔
      (∀ i : Fin n, ∑ r : Fin (l i), flattenVec x (finSigmaFinEquiv ⟨i, r⟩) = 1) ∧
        (∀ k : Fin (∑ i, l i), 0 ≤ flattenVec x k) := by
  rw [isRelaxationFeasible_iff]
  constructor
  · rintro ⟨hsum, hnn⟩
    refine ⟨fun i ↦ by simpa using hsum i, fun k ↦ ?_⟩
    simpa using hnn (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  · rintro ⟨hsum, hnn⟩
    refine ⟨fun i ↦ by simpa using hsum i, fun i r ↦ ?_⟩
    simpa using hnn (finSigmaFinEquiv ⟨i, r⟩)

/-- `flattenVec` preserves the $\ell_0$ support cardinality. -/
theorem l0Norm_flattenVec (x : (Σ i : Fin n, Fin (l i)) → ℝ) :
    (Finset.univ.filter fun k : Fin (∑ i, l i) ↦ flattenVec x k ≠ 0).card = l0Norm x := by
  rw [l0Norm_def]
  refine Finset.card_bij (fun k _ ↦ finSigmaFinEquiv.symm k) ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
  · intro k₁ _ k₂ _ h
    exact finSigmaFinEquiv.symm.injective h
  · intro p hp
    refine ⟨finSigmaFinEquiv p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      finSigmaFinEquiv.symm_apply_apply p⟩
    simpa using (Finset.mem_filter.mp hp).2

/-- QSAP optimality is preserved under the flattening equivalence `(flattenVec, flattenMat)`. -/
theorem isQSAPOptimal_flattenVec_iff (a : (Σ i : Fin n, Fin (l i)) → ℝ)
    (B : Matrix (Σ i : Fin n, Fin (l i)) (Σ i : Fin n, Fin (l i)) ℝ)
    (x : (Σ i : Fin n, Fin (l i)) → ℝ) :
    IsQSAPOptimal a B x ↔
      (∀ i : Fin n, ∑ r : Fin (l i), flattenVec x (finSigmaFinEquiv ⟨i, r⟩) = 1) ∧
        (∀ k : Fin (∑ i, l i), flattenVec x k = 0 ∨ flattenVec x k = 1) ∧
        ∀ y : Fin (∑ i, l i) → ℝ,
          (∀ i : Fin n, ∑ r : Fin (l i), y (finSigmaFinEquiv ⟨i, r⟩) = 1) →
          (∀ k : Fin (∑ i, l i), y k = 0 ∨ y k = 1) →
          (1 / 2 : ℝ) * (flattenVec x ⬝ᵥ (flattenMat B *ᵥ flattenVec x)) +
              flattenVec a ⬝ᵥ flattenVec x ≤
            (1 / 2 : ℝ) * (y ⬝ᵥ (flattenMat B *ᵥ y)) + flattenVec a ⬝ᵥ y := by
  rw [isQSAPOptimal_iff, isQSAPFeasible_flattenVec_iff, qsapObj_flattenVec]
  constructor
  · rintro ⟨⟨hsum, hbin⟩, hmin⟩
    refine ⟨hsum, hbin, fun y hysum hybin ↦ ?_⟩
    have hy' : IsQSAPFeasible (flattenVec.symm y) :=
      (isQSAPFeasible_flattenVec_iff (flattenVec.symm y)).mpr (by simpa using ⟨hysum, hybin⟩)
    have hmin_y := hmin (flattenVec.symm y) hy'
    rw [← qsapObj_flattenVec a B (flattenVec.symm y)] at hmin_y
    simpa using hmin_y
  · rintro ⟨hsum, hbin, hmin⟩
    refine ⟨⟨hsum, hbin⟩, fun z hz ↦ ?_⟩
    obtain ⟨hzsum, hzbin⟩ := (isQSAPFeasible_flattenVec_iff z).mp hz
    rw [← qsapObj_flattenVec a B z]
    exact hmin (flattenVec z) hzsum hzbin

/-- Continuous-relaxation optimality is preserved under the flattening equivalence
`(flattenVec, flattenMat)`. -/
theorem isRelaxationOptimal_flattenVec_iff (a : (Σ i : Fin n, Fin (l i)) → ℝ)
    (B : Matrix (Σ i : Fin n, Fin (l i)) (Σ i : Fin n, Fin (l i)) ℝ)
    (x : (Σ i : Fin n, Fin (l i)) → ℝ) :
    IsRelaxationOptimal a B x ↔
      (∀ i : Fin n, ∑ r : Fin (l i), flattenVec x (finSigmaFinEquiv ⟨i, r⟩) = 1) ∧
        (∀ k : Fin (∑ i, l i), 0 ≤ flattenVec x k) ∧
        ∀ y : Fin (∑ i, l i) → ℝ,
          (∀ i : Fin n, ∑ r : Fin (l i), y (finSigmaFinEquiv ⟨i, r⟩) = 1) →
          (∀ k : Fin (∑ i, l i), 0 ≤ y k) →
          (1 / 2 : ℝ) * (flattenVec x ⬝ᵥ (flattenMat B *ᵥ flattenVec x)) +
              flattenVec a ⬝ᵥ flattenVec x ≤
            (1 / 2 : ℝ) * (y ⬝ᵥ (flattenMat B *ᵥ y)) + flattenVec a ⬝ᵥ y := by
  rw [isRelaxationOptimal_iff, isRelaxationFeasible_flattenVec_iff, qsapObj_flattenVec]
  constructor
  · rintro ⟨⟨hsum, hnn⟩, hmin⟩
    refine ⟨hsum, hnn, fun y hysum hynn ↦ ?_⟩
    have hy' : IsRelaxationFeasible (flattenVec.symm y) :=
      (isRelaxationFeasible_flattenVec_iff (flattenVec.symm y)).mpr (by simpa using ⟨hysum, hynn⟩)
    have hmin_y := hmin (flattenVec.symm y) hy'
    rw [← qsapObj_flattenVec a B (flattenVec.symm y)] at hmin_y
    simpa using hmin_y
  · rintro ⟨hsum, hnn, hmin⟩
    refine ⟨⟨hsum, hnn⟩, fun z hz ↦ ?_⟩
    obtain ⟨hzsum, hznn⟩ := (isRelaxationFeasible_flattenVec_iff z).mp hz
    rw [← qsapObj_flattenVec a B z]
    exact hmin (flattenVec z) hzsum hznn

end FlatteningBridge

end Papers.arxiv_2308_00360
