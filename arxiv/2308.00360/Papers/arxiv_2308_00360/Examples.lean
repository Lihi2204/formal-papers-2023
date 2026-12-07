module

public import Papers.arxiv_2308_00360.Feasibility

/-!
# Concrete Non-Vacuity Examples for CPD and QSAP (`l = ![2, 3]`)

Concrete unequal-block, genuinely interacting computational protein design (CPD) instance on
`Fin 2` with block sizes `![2, 3]` (`m = 5`), demonstrating joint intended-domain non-vacuity for
the direct CPD model, the QSAP matrix formulation, the continuous relaxation RQSAP, coordinate
flattening to `Fin 5`, and strict failure of self-energy-greedy selection due to pairwise
interactions, following Sections 2–4 of Yukai Zheng, Weikun Chen, and Qingna Li,
*An Efficient Algorithm for Computational Protein Design Problem*
(`arXiv:2308.00360v2`, 2023-08-01, CC0 1.0, `https://arxiv.org/abs/2308.00360`).

## Main declarations

- **Unequal-block position sizes**: `Papers.arxiv_2308_00360.sampleRotamerCount`,
  `Papers.arxiv_2308_00360.sum_sampleRotamerCount`, `Papers.arxiv_2308_00360.card_sampleIndex`,
  `Papers.arxiv_2308_00360.isRelaxationFeasible_sample_iff`,
  `Papers.arxiv_2308_00360.isQSAPFeasible_sample_iff`.
- **Instance 1 (unique QSAP and relaxation optimum shifted by pairwise interactions)**:
  `Papers.arxiv_2308_00360.sampleSelfEnergy`, `Papers.arxiv_2308_00360.samplePairEnergy`,
  `Papers.arxiv_2308_00360.isSymm_cpdInteractionMat_sample`,
  `Papers.arxiv_2308_00360.isBlockHollow_cpdInteractionMat_sample`,
  `Papers.arxiv_2308_00360.cpdInteractionMat_sample_ne_zero`,
  `Papers.arxiv_2308_00360.cpdLinearVec_sample_ne_zero`,
  `Papers.arxiv_2308_00360.isSymm_flattenMat_sample`,
  `Papers.arxiv_2308_00360.sampleQSAPOpt`, `Papers.arxiv_2308_00360.l0Norm_sampleQSAPOpt`,
  `Papers.arxiv_2308_00360.isRelaxationOptimal_sampleQSAPOpt`,
  `Papers.arxiv_2308_00360.isQSAPOptimal_sampleQSAPOpt`,
  `Papers.arxiv_2308_00360.isCPDOptimal_sampleQSAPOpt`,
  `Papers.arxiv_2308_00360.eq_sampleQSAPOpt_of_isRelaxationOptimal`,
  `Papers.arxiv_2308_00360.sampleSelfGreedy`,
  `Papers.arxiv_2308_00360.not_isQSAPOptimal_sampleSelfGreedy`,
  `Papers.arxiv_2308_00360.flatten_sampleQSAPOpt`.

## Source correspondence

Source file: `interactnlmsample.tex` (`arXiv:2308.00360v2`):

- Section 2, Eqs. (1)–(4):
  unequal-block interacting instance `(sampleSelfEnergy, samplePairEnergy)` with `l = ![2, 3]`
  (`m = 5`), nonzero symmetric block-hollow `cpdInteractionMat`, and flattened `Fin 5`
  realizations (`isSymm_flattenMat_sample`, `flatten_sampleQSAPOpt`).
- Section 3, Eq. (5), Theorem 3.2:
  exact QSAP/RQSAP optimality witness (`sampleQSAPOpt`, `isCPDOptimal_sampleQSAPOpt`) and
  self-energy-greedy non-optimality (`sampleSelfGreedy`, `not_isQSAPOptimal_sampleSelfGreedy`).
- Section 4, Theorem 4.3(i):
  unique sparsity-`n` minimizer regime `‖z‖₀ = n` (`eq_sampleQSAPOpt_of_isRelaxationOptimal`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2308_00360

/-! ### 1. Unequal-Block Index Space (`n = 2`, `l = ![2, 3]`, `m = 5`) -/

/-- Unequal rotamer counts `(2, 3)` for a two-position CPD instance (`m = 5`). -/
def sampleRotamerCount : Fin 2 → ℕ := ![2, 3]

/-- Definitional unfolding of `Papers.arxiv_2308_00360.sampleRotamerCount`. -/
theorem sampleRotamerCount_def : sampleRotamerCount = ![2, 3] := rfl

/-- First block has `2` rotamers. -/
@[simp]
lemma sampleRotamerCount_zero : sampleRotamerCount 0 = 2 := rfl

/-- Second block has `3` rotamers. -/
@[simp]
lemma sampleRotamerCount_one : sampleRotamerCount 1 = 3 := rfl

/-- Every position in `sampleRotamerCount` has at least one rotamer. -/
instance instNeZeroSampleRotamerCount (i : Fin 2) : NeZero (sampleRotamerCount i) := by
  fin_cases i <;> exact ⟨by simp⟩

/-- Total dimension `m = ∑ i, sampleRotamerCount i = 5`. -/
theorem sum_sampleRotamerCount : ∑ i : Fin 2, sampleRotamerCount i = 5 := by
  simp [Fin.sum_univ_two]

/-- Cardinality of the dependent block-rotamer index type is `5`. -/
theorem card_sampleIndex : Fintype.card (Σ i : Fin 2, Fin (sampleRotamerCount i)) = 5 := by
  rw [Fintype.card_sigma]
  simp [Fin.sum_univ_two]

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · left; rfl
  · right; rfl

private lemma fin_sample_zero_cases (r : Fin (sampleRotamerCount 0)) : r = 0 ∨ r = 1 := by
  fin_cases r
  · left; ext; simp
  · right; ext; simp

private lemma fin_sample_one_cases (s : Fin (sampleRotamerCount 1)) :
    s = 0 ∨ s = 1 ∨ s = 2 := by
  fin_cases s
  · left; ext; simp
  · right; left; ext; simp
  · right; right; ext; simp

private lemma sum_sample_block_zero (g : Fin (sampleRotamerCount 0) → ℝ) :
    ∑ r, g r = g 0 + g 1 :=
  Fin.sum_univ_two g

private lemma sum_sample_block_one (g : Fin (sampleRotamerCount 1) → ℝ) :
    ∑ r, g r = g 0 + g 1 + g 2 :=
  Fin.sum_univ_three g

/-- Coordinatewise characterization of relaxation feasibility on `l = ![2, 3]`. -/
theorem isRelaxationFeasible_sample_iff
    {x : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ} :
    IsRelaxationFeasible x ↔
      (x ⟨0, 0⟩ + x ⟨0, 1⟩ = 1 ∧ x ⟨1, 0⟩ + x ⟨1, 1⟩ + x ⟨1, 2⟩ = 1) ∧
      (0 ≤ x ⟨0, 0⟩ ∧ 0 ≤ x ⟨0, 1⟩ ∧
       0 ≤ x ⟨1, 0⟩ ∧ 0 ≤ x ⟨1, 1⟩ ∧ 0 ≤ x ⟨1, 2⟩) := by
  rw [isRelaxationFeasible_iff]
  constructor
  · rintro ⟨hsum, hnn⟩
    have h0 := hsum 0
    have h1 := hsum 1
    rw [sum_sample_block_zero] at h0
    rw [sum_sample_block_one] at h1
    exact ⟨⟨h0, h1⟩, hnn 0 0, hnn 0 1, hnn 1 0, hnn 1 1, hnn 1 2⟩
  · rintro ⟨⟨h0, h1⟩, h00, h01, h10, h11, h12⟩
    refine ⟨fun i ↦ ?_, fun i r ↦ ?_⟩
    · rcases fin_two_cases i with rfl | rfl
      · rw [sum_sample_block_zero]; exact h0
      · rw [sum_sample_block_one]; exact h1
    · rcases fin_two_cases i with rfl | rfl
      · rcases fin_sample_zero_cases r with rfl | rfl <;> assumption
      · rcases fin_sample_one_cases r with rfl | rfl | rfl <;> assumption

/-- Coordinatewise characterization of discrete QSAP feasibility on `l = ![2, 3]`. -/
theorem isQSAPFeasible_sample_iff
    {x : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ} :
    IsQSAPFeasible x ↔
      (x ⟨0, 0⟩ + x ⟨0, 1⟩ = 1 ∧ x ⟨1, 0⟩ + x ⟨1, 1⟩ + x ⟨1, 2⟩ = 1) ∧
      ((x ⟨0, 0⟩ = 0 ∨ x ⟨0, 0⟩ = 1) ∧
       (x ⟨0, 1⟩ = 0 ∨ x ⟨0, 1⟩ = 1) ∧
       (x ⟨1, 0⟩ = 0 ∨ x ⟨1, 0⟩ = 1) ∧
       (x ⟨1, 1⟩ = 0 ∨ x ⟨1, 1⟩ = 1) ∧
       (x ⟨1, 2⟩ = 0 ∨ x ⟨1, 2⟩ = 1)) := by
  rw [isQSAPFeasible_iff]
  constructor
  · rintro ⟨hsum, hbin⟩
    have h0 := hsum 0
    have h1 := hsum 1
    rw [sum_sample_block_zero] at h0
    rw [sum_sample_block_one] at h1
    exact ⟨⟨h0, h1⟩, hbin 0 0, hbin 0 1, hbin 1 0, hbin 1 1, hbin 1 2⟩
  · rintro ⟨⟨h0, h1⟩, h00, h01, h10, h11, h12⟩
    refine ⟨fun i ↦ ?_, fun i r ↦ ?_⟩
    · rcases fin_two_cases i with rfl | rfl
      · rw [sum_sample_block_zero]; exact h0
      · rw [sum_sample_block_one]; exact h1
    · rcases fin_two_cases i with rfl | rfl
      · rcases fin_sample_zero_cases r with rfl | rfl <;> assumption
      · rcases fin_sample_one_cases r with rfl | rfl | rfl <;> assumption

/-! ### 2. Instance 1: Unique Interacting QSAP and Relaxation Optimum -/

/-- Nonzero rotamer self-energies `u` on `sampleRotamerCount = ![2, 3]` where self-energy alone
would prefer rotamer `1` at both positions (`u 0 = ![2, 1]`, `u 1 = ![2, 1, 3]`). -/
def sampleSelfEnergy (i : Fin 2) (r : Fin (sampleRotamerCount i)) : ℝ :=
  if i = 0 then (if r.1 = 0 then 2 else 1)
  else (if r.1 = 0 then 2 else if r.1 = 1 then 1 else 3)

/-- Definitional unfolding of `Papers.arxiv_2308_00360.sampleSelfEnergy`. -/
theorem sampleSelfEnergy_def (i : Fin 2) (r : Fin (sampleRotamerCount i)) :
    sampleSelfEnergy i r =
      if i = 0 then (if r.1 = 0 then 2 else 1)
      else (if r.1 = 0 then 2 else if r.1 = 1 then 1 else 3) := rfl

private lemma sampleSelfEnergy_00 : sampleSelfEnergy 0 0 = 2 := by
  rw [sampleSelfEnergy_def]; simp

private lemma sampleSelfEnergy_01 : sampleSelfEnergy 0 1 = 1 := by
  rw [sampleSelfEnergy_def]; simp

private lemma sampleSelfEnergy_10 : sampleSelfEnergy 1 0 = 2 := by
  rw [sampleSelfEnergy_def]; simp

private lemma sampleSelfEnergy_11 : sampleSelfEnergy 1 1 = 1 := by
  rw [sampleSelfEnergy_def]; simp

private lemma sampleSelfEnergy_12 : sampleSelfEnergy 1 2 = 3 := by
  rw [sampleSelfEnergy_def]; simp

/-- Nonzero pairwise interaction energies `w` (`i < j`) on `sampleRotamerCount = ![2, 3]` with
matrix `[[1, 5, 6], [4, 7, 8]]`, shifting the global optimum from `(1, 1)` to `(0, 0)`. -/
def samplePairEnergy (i j : Fin 2) (_ : i < j)
    (r : Fin (sampleRotamerCount i)) (s : Fin (sampleRotamerCount j)) : ℝ :=
  if r.1 = 0 then (if s.1 = 0 then 1 else if s.1 = 1 then 5 else 6)
  else (if s.1 = 0 then 4 else if s.1 = 1 then 7 else 8)

/-- Definitional unfolding of `Papers.arxiv_2308_00360.samplePairEnergy`. -/
theorem samplePairEnergy_def (i j : Fin 2) (hij : i < j)
    (r : Fin (sampleRotamerCount i)) (s : Fin (sampleRotamerCount j)) :
    samplePairEnergy i j hij r s =
      if r.1 = 0 then (if s.1 = 0 then 1 else if s.1 = 1 then 5 else 6)
      else (if s.1 = 0 then 4 else if s.1 = 1 then 7 else 8) := rfl

private lemma samplePairEnergy_00 (h : (0 : Fin 2) < 1) :
    samplePairEnergy 0 1 h 0 0 = 1 := by
  rw [samplePairEnergy_def]; simp

private lemma samplePairEnergy_01 (h : (0 : Fin 2) < 1) :
    samplePairEnergy 0 1 h 0 1 = 5 := by
  rw [samplePairEnergy_def]; simp

private lemma samplePairEnergy_02 (h : (0 : Fin 2) < 1) :
    samplePairEnergy 0 1 h 0 2 = 6 := by
  rw [samplePairEnergy_def]; simp

private lemma samplePairEnergy_10 (h : (0 : Fin 2) < 1) :
    samplePairEnergy 0 1 h 1 0 = 4 := by
  rw [samplePairEnergy_def]; simp

private lemma samplePairEnergy_11 (h : (0 : Fin 2) < 1) :
    samplePairEnergy 0 1 h 1 1 = 7 := by
  rw [samplePairEnergy_def]; simp

private lemma samplePairEnergy_12 (h : (0 : Fin 2) < 1) :
    samplePairEnergy 0 1 h 1 2 = 8 := by
  rw [samplePairEnergy_def]; simp

/-- The interaction matrix `cpdInteractionMat samplePairEnergy` is symmetric. -/
theorem isSymm_cpdInteractionMat_sample :
    (cpdInteractionMat samplePairEnergy).IsSymm :=
  isSymm_cpdInteractionMat samplePairEnergy

/-- The interaction matrix `cpdInteractionMat samplePairEnergy` is block-hollow. -/
theorem isBlockHollow_cpdInteractionMat_sample :
    IsBlockHollow (cpdInteractionMat samplePairEnergy) :=
  isBlockHollow_cpdInteractionMat samplePairEnergy

/-- The interaction matrix `cpdInteractionMat samplePairEnergy` is nonzero. -/
theorem cpdInteractionMat_sample_ne_zero :
    cpdInteractionMat samplePairEnergy ≠ 0 := by
  intro hzero
  have hent := congr_fun (congr_fun hzero ⟨0, 0⟩) ⟨1, 0⟩
  have hlt : (0 : Fin 2) < 1 := by decide
  rw [Matrix.zero_apply, cpdInteractionMat_apply_lt samplePairEnergy hlt, samplePairEnergy_00]
    at hent
  norm_num at hent

/-- The linear cost vector `cpdLinearVec sampleSelfEnergy` is nonzero. -/
theorem cpdLinearVec_sample_ne_zero :
    cpdLinearVec sampleSelfEnergy ≠ 0 := by
  intro hzero
  have hent := congr_fun hzero ⟨0, 0⟩
  rw [Pi.zero_apply, cpdLinearVec_apply, sampleSelfEnergy_00] at hent
  norm_num at hent

/-- The flattened `5 × 5` interaction matrix is symmetric and nonzero. -/
theorem isSymm_flattenMat_sample :
    (flattenMat (cpdInteractionMat samplePairEnergy)).IsSymm ∧
      flattenMat (cpdInteractionMat samplePairEnergy) ≠ 0 := by
  refine ⟨(isSymm_flattenMat_iff _).mpr isSymm_cpdInteractionMat_sample, fun hzero ↦ ?_⟩
  exact cpdInteractionMat_sample_ne_zero (flattenMat.map_eq_zero_iff.mp hzero)

private lemma cpdObj_sample_eq (x : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ) :
    cpdObj sampleSelfEnergy samplePairEnergy x =
      (2 * x ⟨0, 0⟩ + x ⟨0, 1⟩) +
      (2 * x ⟨1, 0⟩ + x ⟨1, 1⟩ + 3 * x ⟨1, 2⟩) +
      (x ⟨0, 0⟩ * x ⟨1, 0⟩ + 5 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 6 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
       4 * x ⟨0, 1⟩ * x ⟨1, 0⟩ + 7 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 8 * x ⟨0, 1⟩ * x ⟨1, 2⟩) := by
  rw [cpdObj_def]
  have hlin : (∑ i : Fin 2, ∑ r : Fin (sampleRotamerCount i),
      sampleSelfEnergy i r * x ⟨i, r⟩) =
      (2 * x ⟨0, 0⟩ + x ⟨0, 1⟩) + (2 * x ⟨1, 0⟩ + x ⟨1, 1⟩ + 3 * x ⟨1, 2⟩) := by
    rw [Fin.sum_univ_two, sum_sample_block_zero, sum_sample_block_one,
      sampleSelfEnergy_00, sampleSelfEnergy_01, sampleSelfEnergy_10,
      sampleSelfEnergy_11, sampleSelfEnergy_12]
    ring
  have hquad : (∑ i : Fin 2, ∑ j : Fin 2,
      if h : i < j then ∑ r, ∑ s, samplePairEnergy i j h r s * x ⟨i, r⟩ * x ⟨j, s⟩ else 0) =
      x ⟨0, 0⟩ * x ⟨1, 0⟩ + 5 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 6 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
      4 * x ⟨0, 1⟩ * x ⟨1, 0⟩ + 7 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 8 * x ⟨0, 1⟩ * x ⟨1, 2⟩ := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : ¬ (0 : Fin 2) < 0 := by decide
    have h01 : (0 : Fin 2) < 1 := by decide
    have h10 : ¬ (1 : Fin 2) < 0 := by decide
    have h11 : ¬ (1 : Fin 2) < 1 := by decide
    simp only [h00, ↓reduceDIte, h01, h10, h11, zero_add, add_zero]
    rw [sum_sample_block_zero, sum_sample_block_one, sum_sample_block_one,
      samplePairEnergy_00, samplePairEnergy_01, samplePairEnergy_02,
      samplePairEnergy_10, samplePairEnergy_11, samplePairEnergy_12]
    ring
  rw [hlin, hquad]

private lemma cpdObj_sample_eq_of_isRelaxationFeasible
    {x : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ} (hx : IsRelaxationFeasible x) :
    cpdObj sampleSelfEnergy samplePairEnergy x =
      5 + 3 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 6 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
        2 * x ⟨0, 1⟩ * x ⟨1, 0⟩ + 4 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 7 * x ⟨0, 1⟩ * x ⟨1, 2⟩ := by
  obtain ⟨⟨h0, h1⟩, _⟩ := isRelaxationFeasible_sample_iff.mp hx
  rw [cpdObj_sample_eq]
  calc
    (2 * x ⟨0, 0⟩ + x ⟨0, 1⟩) + (2 * x ⟨1, 0⟩ + x ⟨1, 1⟩ + 3 * x ⟨1, 2⟩) +
      (x ⟨0, 0⟩ * x ⟨1, 0⟩ + 5 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 6 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
       4 * x ⟨0, 1⟩ * x ⟨1, 0⟩ + 7 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 8 * x ⟨0, 1⟩ * x ⟨1, 2⟩)
      = (2 * x ⟨0, 0⟩ + x ⟨0, 1⟩) * (x ⟨1, 0⟩ + x ⟨1, 1⟩ + x ⟨1, 2⟩) +
        (x ⟨0, 0⟩ + x ⟨0, 1⟩) * (2 * x ⟨1, 0⟩ + x ⟨1, 1⟩ + 3 * x ⟨1, 2⟩) +
        (x ⟨0, 0⟩ * x ⟨1, 0⟩ + 5 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 6 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
         4 * x ⟨0, 1⟩ * x ⟨1, 0⟩ + 7 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 8 * x ⟨0, 1⟩ * x ⟨1, 2⟩) := by
          rw [h0, h1]
          ring
    _ = 5 * (x ⟨0, 0⟩ + x ⟨0, 1⟩) * (x ⟨1, 0⟩ + x ⟨1, 1⟩ + x ⟨1, 2⟩) +
        3 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 6 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
        2 * x ⟨0, 1⟩ * x ⟨1, 0⟩ + 4 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 7 * x ⟨0, 1⟩ * x ⟨1, 2⟩ := by ring
    _ = 5 + 3 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 6 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
        2 * x ⟨0, 1⟩ * x ⟨1, 0⟩ + 4 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 7 * x ⟨0, 1⟩ * x ⟨1, 2⟩ := by
          rw [h0, h1]
          ring

/-- Optimal discrete assignment `sampleQSAPOpt` selecting rotamer `0` at both positions:
`(1, 0; 1, 0, 0)`. -/
def sampleQSAPOpt : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ :=
  fun p ↦ if p.2.1 = 0 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2308_00360.sampleQSAPOpt`. -/
theorem sampleQSAPOpt_def :
    sampleQSAPOpt = fun p : Σ i : Fin 2, Fin (sampleRotamerCount i) ↦
      if p.2.1 = 0 then (1 : ℝ) else 0 := rfl

private lemma sampleQSAPOpt_00 : sampleQSAPOpt ⟨0, 0⟩ = 1 := by rw [sampleQSAPOpt_def]; simp
private lemma sampleQSAPOpt_01 : sampleQSAPOpt ⟨0, 1⟩ = 0 := by rw [sampleQSAPOpt_def]; simp
private lemma sampleQSAPOpt_10 : sampleQSAPOpt ⟨1, 0⟩ = 1 := by rw [sampleQSAPOpt_def]; simp
private lemma sampleQSAPOpt_11 : sampleQSAPOpt ⟨1, 1⟩ = 0 := by rw [sampleQSAPOpt_def]; simp
private lemma sampleQSAPOpt_12 : sampleQSAPOpt ⟨1, 2⟩ = 0 := by rw [sampleQSAPOpt_def]; simp

/-- `sampleQSAPOpt` is QSAP-feasible. -/
theorem isQSAPFeasible_sampleQSAPOpt : IsQSAPFeasible sampleQSAPOpt := by
  rw [isQSAPFeasible_sample_iff, sampleQSAPOpt_00, sampleQSAPOpt_01,
    sampleQSAPOpt_10, sampleQSAPOpt_11, sampleQSAPOpt_12]
  norm_num

/-- Exact CPD energy of `sampleQSAPOpt` is `5`. -/
theorem cpdObj_sampleQSAPOpt :
    cpdObj sampleSelfEnergy samplePairEnergy sampleQSAPOpt = 5 := by
  rw [cpdObj_sample_eq_of_isRelaxationFeasible isQSAPFeasible_sampleQSAPOpt.isRelaxationFeasible,
    sampleQSAPOpt_00, sampleQSAPOpt_01, sampleQSAPOpt_10, sampleQSAPOpt_11, sampleQSAPOpt_12]
  norm_num

/-- Exact QSAP objective of `sampleQSAPOpt` is `5`. -/
theorem qsapObj_sampleQSAPOpt :
    qsapObj (cpdLinearVec sampleSelfEnergy) (cpdInteractionMat samplePairEnergy)
      sampleQSAPOpt = 5 := by
  rw [qsapObj_cpd_eq_cpdObj, cpdObj_sampleQSAPOpt]

/-- `sampleQSAPOpt` has $\ell_0$ sparsity `2 = Fintype.card (Fin 2)`. -/
theorem l0Norm_sampleQSAPOpt : l0Norm sampleQSAPOpt = 2 :=
  (isQSAPFeasible_iff_isRelaxationFeasible_and_l0Norm_eq.mp isQSAPFeasible_sampleQSAPOpt).2

/-- `sampleQSAPOpt` is globally optimal for the continuous relaxation RQSAP. -/
theorem isRelaxationOptimal_sampleQSAPOpt :
    IsRelaxationOptimal (cpdLinearVec sampleSelfEnergy) (cpdInteractionMat samplePairEnergy)
      sampleQSAPOpt := by
  rw [isRelaxationOptimal_iff]
  refine ⟨isQSAPFeasible_sampleQSAPOpt.isRelaxationFeasible, fun y hy ↦ ?_⟩
  rw [qsapObj_sampleQSAPOpt, qsapObj_cpd_eq_cpdObj, cpdObj_sample_eq_of_isRelaxationFeasible hy]
  obtain ⟨_, h00, h01, h10, h11, h12⟩ := isRelaxationFeasible_sample_iff.mp hy
  have h1 : 0 ≤ 3 * y ⟨0, 0⟩ * y ⟨1, 1⟩ := by positivity
  have h2 : 0 ≤ 6 * y ⟨0, 0⟩ * y ⟨1, 2⟩ := by positivity
  have h3 : 0 ≤ 2 * y ⟨0, 1⟩ * y ⟨1, 0⟩ := by positivity
  have h4 : 0 ≤ 4 * y ⟨0, 1⟩ * y ⟨1, 1⟩ := by positivity
  have h5 : 0 ≤ 7 * y ⟨0, 1⟩ * y ⟨1, 2⟩ := by positivity
  linarith

/-- `sampleQSAPOpt` is globally optimal for the discrete QSAP. -/
theorem isQSAPOptimal_sampleQSAPOpt :
    IsQSAPOptimal (cpdLinearVec sampleSelfEnergy) (cpdInteractionMat samplePairEnergy)
      sampleQSAPOpt := by
  rw [isQSAPOptimal_iff]
  exact ⟨isQSAPFeasible_sampleQSAPOpt, fun y hy ↦
    isRelaxationOptimal_sampleQSAPOpt.le_of_isRelaxationFeasible hy.isRelaxationFeasible⟩

/-- `sampleQSAPOpt` is globally optimal for the direct CPD problem. -/
theorem isCPDOptimal_sampleQSAPOpt :
    IsCPDOptimal sampleSelfEnergy samplePairEnergy sampleQSAPOpt :=
  isCPDOptimal_iff_isQSAPOptimal.mpr isQSAPOptimal_sampleQSAPOpt

/-- `sampleQSAPOpt` is the unique global minimizer of the continuous relaxation on Instance 1,
witnessing the `‖z‖₀ = n` regime (`|Γ(z)| = |J(z)| = 2`). -/
theorem eq_sampleQSAPOpt_of_isRelaxationOptimal
    {z : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ}
    (hz : IsRelaxationOptimal (cpdLinearVec sampleSelfEnergy)
      (cpdInteractionMat samplePairEnergy) z) :
    z = sampleQSAPOpt := by
  have hle :
      qsapObj (cpdLinearVec sampleSelfEnergy) (cpdInteractionMat samplePairEnergy) z ≤ 5 := by
    rw [← qsapObj_sampleQSAPOpt]
    exact hz.le_of_isRelaxationFeasible isQSAPFeasible_sampleQSAPOpt.isRelaxationFeasible
  rw [qsapObj_cpd_eq_cpdObj,
    cpdObj_sample_eq_of_isRelaxationFeasible hz.isRelaxationFeasible] at hle
  obtain ⟨⟨hsum0, hsum1⟩, h00, h01, h10, h11, h12⟩ :=
    isRelaxationFeasible_sample_iff.mp hz.isRelaxationFeasible
  have t1 : 0 ≤ 3 * z ⟨0, 0⟩ * z ⟨1, 1⟩ := by positivity
  have t2 : 0 ≤ 6 * z ⟨0, 0⟩ * z ⟨1, 2⟩ := by positivity
  have t3 : 0 ≤ 2 * z ⟨0, 1⟩ * z ⟨1, 0⟩ := by positivity
  have t4 : 0 ≤ 4 * z ⟨0, 1⟩ * z ⟨1, 1⟩ := by positivity
  have t5 : 0 ≤ 7 * z ⟨0, 1⟩ * z ⟨1, 2⟩ := by positivity
  have hz00_11 : z ⟨0, 0⟩ * z ⟨1, 1⟩ = 0 := by linarith
  have hz00_12 : z ⟨0, 0⟩ * z ⟨1, 2⟩ = 0 := by linarith
  have hz01_10 : z ⟨0, 1⟩ * z ⟨1, 0⟩ = 0 := by linarith
  have hz01_11 : z ⟨0, 1⟩ * z ⟨1, 1⟩ = 0 := by linarith
  have hz01_12 : z ⟨0, 1⟩ * z ⟨1, 2⟩ = 0 := by linarith
  have hz01 : z ⟨0, 1⟩ = 0 := by
    calc
      z ⟨0, 1⟩ = z ⟨0, 1⟩ * (z ⟨1, 0⟩ + z ⟨1, 1⟩ + z ⟨1, 2⟩) := by rw [hsum1, mul_one]
      _ = z ⟨0, 1⟩ * z ⟨1, 0⟩ + z ⟨0, 1⟩ * z ⟨1, 1⟩ + z ⟨0, 1⟩ * z ⟨1, 2⟩ := by ring
      _ = 0 := by rw [hz01_10, hz01_11, hz01_12]; ring
  have hz00 : z ⟨0, 0⟩ = 1 := by linarith
  have hz11 : z ⟨1, 1⟩ = 0 := by
    rw [hz00, one_mul] at hz00_11
    exact hz00_11
  have hz12 : z ⟨1, 2⟩ = 0 := by
    rw [hz00, one_mul] at hz00_12
    exact hz00_12
  have hz10 : z ⟨1, 0⟩ = 1 := by linarith
  ext ⟨i, r⟩
  rcases fin_two_cases i with rfl | rfl
  · rcases fin_sample_zero_cases r with rfl | rfl
    · rw [hz00, sampleQSAPOpt_00]
    · rw [hz01, sampleQSAPOpt_01]
  · rcases fin_sample_one_cases r with rfl | rfl | rfl
    · rw [hz10, sampleQSAPOpt_10]
    · rw [hz11, sampleQSAPOpt_11]
    · rw [hz12, sampleQSAPOpt_12]

/-- Self-energy-greedy assignment `(0, 1; 0, 1, 0)` selecting rotamer `1` at both positions. -/
def sampleSelfGreedy : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ :=
  fun p ↦ if p.2.1 = 1 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2308_00360.sampleSelfGreedy`. -/
theorem sampleSelfGreedy_def :
    sampleSelfGreedy = fun p : Σ i : Fin 2, Fin (sampleRotamerCount i) ↦
      if p.2.1 = 1 then (1 : ℝ) else 0 := rfl

private lemma sampleSelfGreedy_00 : sampleSelfGreedy ⟨0, 0⟩ = 0 := by
  rw [sampleSelfGreedy_def]; simp
private lemma sampleSelfGreedy_01 : sampleSelfGreedy ⟨0, 1⟩ = 1 := by
  rw [sampleSelfGreedy_def]; simp
private lemma sampleSelfGreedy_10 : sampleSelfGreedy ⟨1, 0⟩ = 0 := by
  rw [sampleSelfGreedy_def]; simp
private lemma sampleSelfGreedy_11 : sampleSelfGreedy ⟨1, 1⟩ = 1 := by
  rw [sampleSelfGreedy_def]; simp
private lemma sampleSelfGreedy_12 : sampleSelfGreedy ⟨1, 2⟩ = 0 := by
  rw [sampleSelfGreedy_def]; simp

/-- `sampleSelfGreedy` is QSAP-feasible. -/
theorem isQSAPFeasible_sampleSelfGreedy : IsQSAPFeasible sampleSelfGreedy := by
  rw [isQSAPFeasible_sample_iff, sampleSelfGreedy_00, sampleSelfGreedy_01,
    sampleSelfGreedy_10, sampleSelfGreedy_11, sampleSelfGreedy_12]
  norm_num

/-- Because of the nonzero pairwise interaction `samplePairEnergy`, the self-energy-greedy choice
`sampleSelfGreedy` has energy `9 > 5` and is not QSAP-optimal. -/
theorem not_isQSAPOptimal_sampleSelfGreedy :
    ¬ IsQSAPOptimal (cpdLinearVec sampleSelfEnergy) (cpdInteractionMat samplePairEnergy)
      sampleSelfGreedy := by
  intro hopt
  have hle := hopt.le_of_isQSAPFeasible isQSAPFeasible_sampleQSAPOpt
  rw [qsapObj_cpd_eq_cpdObj, qsapObj_cpd_eq_cpdObj, cpdObj_sampleQSAPOpt,
    cpdObj_sample_eq_of_isRelaxationFeasible isQSAPFeasible_sampleSelfGreedy.isRelaxationFeasible,
    sampleSelfGreedy_00, sampleSelfGreedy_01, sampleSelfGreedy_10,
    sampleSelfGreedy_11, sampleSelfGreedy_12] at hle
  norm_num at hle

/-- Flattened `Fin 5` realization of `sampleQSAPOpt` has $\ell_0$ norm `2` and achieves the
optimal flattened QSAP objective `5`. -/
theorem flatten_sampleQSAPOpt :
    (Finset.univ.filter fun k : Fin (∑ i, sampleRotamerCount i) ↦
      flattenVec sampleQSAPOpt k ≠ 0).card = 2 ∧
    (1 / 2 : ℝ) * (flattenVec sampleQSAPOpt ⬝ᵥ
      (flattenMat (cpdInteractionMat samplePairEnergy) *ᵥ flattenVec sampleQSAPOpt)) +
      flattenVec (cpdLinearVec sampleSelfEnergy) ⬝ᵥ flattenVec sampleQSAPOpt = 5 := by
  refine ⟨?_, ?_⟩
  · rw [l0Norm_flattenVec, l0Norm_sampleQSAPOpt]
  · rw [qsapObj_flattenVec, qsapObj_sampleQSAPOpt]

end Papers.arxiv_2308_00360
