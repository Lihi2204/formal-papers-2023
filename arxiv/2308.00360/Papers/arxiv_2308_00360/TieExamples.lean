module

public import Papers.arxiv_2308_00360.Examples

/-!
# Fractional Relaxation Optima with Unique and Tied Blockwise Argmax

Concrete unequal-block, genuinely interacting computational protein design (CPD) instance on
`Fin 2` with block sizes `![2, 3]` (`m = 5`), illustrating fractional global optima of the
continuous relaxation RQSAP with unique blockwise argmax (`‖z‖₀ > n`, `∀ i, |J_i(z)| = 1`) and
with tied blockwise argmax (`‖z‖₀ > n`, `1 < |J_0(z)|`), as well as rounding to distinct
QSAP-optimal discrete solutions, following Sections 2–4 of Yukai Zheng, Weikun Chen, and Qingna Li,
*An Efficient Algorithm for Computational Protein Design Problem*
(`arXiv:2308.00360v1`, 2023-08-01, CC0 1.0, `https://arxiv.org/abs/2308.00360`).

## Main declarations

- **Instance 2 (fractional relaxation optima with unique and tied blockwise argmax)**:
  `Papers.arxiv_2308_00360.tieSelfEnergy`, `Papers.arxiv_2308_00360.tiePairEnergy`,
  `Papers.arxiv_2308_00360.isSymm_cpdInteractionMat_tie`,
  `Papers.arxiv_2308_00360.isBlockHollow_cpdInteractionMat_tie`,
  `Papers.arxiv_2308_00360.cpdInteractionMat_tie_ne_zero`,
  `Papers.arxiv_2308_00360.tieQSAPOpt`, `Papers.arxiv_2308_00360.tieQSAPAlt`,
  `Papers.arxiv_2308_00360.isCPDOptimal_tieQSAPOpt`,
  `Papers.arxiv_2308_00360.isQSAPOptimal_tieQSAPOpt`,
  `Papers.arxiv_2308_00360.isRelaxationOptimal_tieQSAPOpt`,
  `Papers.arxiv_2308_00360.isCPDOptimal_tieQSAPAlt`,
  `Papers.arxiv_2308_00360.tieUniqueArgmaxFrac`,
  `Papers.arxiv_2308_00360.isRelaxationOptimal_tieUniqueArgmaxFrac`,
  `Papers.arxiv_2308_00360.l0Norm_tieUniqueArgmaxFrac`,
  `Papers.arxiv_2308_00360.not_isQSAPFeasible_tieUniqueArgmaxFrac`,
  `Papers.arxiv_2308_00360.card_blockArgmax_tieUniqueArgmaxFrac`,
  `Papers.arxiv_2308_00360.argmaxSupport_tieUniqueArgmaxFrac_eq_posSupport`,
  `Papers.arxiv_2308_00360.blockUpdate_tieUniqueArgmaxFrac_eq`,
  `Papers.arxiv_2308_00360.tieMultiArgmaxFrac`,
  `Papers.arxiv_2308_00360.isRelaxationOptimal_tieMultiArgmaxFrac`,
  `Papers.arxiv_2308_00360.l0Norm_tieMultiArgmaxFrac`,
  `Papers.arxiv_2308_00360.not_isQSAPFeasible_tieMultiArgmaxFrac`,
  `Papers.arxiv_2308_00360.card_blockArgmax_tieMultiArgmaxFrac_zero`,
  `Papers.arxiv_2308_00360.card_blockArgmax_tieMultiArgmaxFrac_one`,
  `Papers.arxiv_2308_00360.posSupport_tieQSAP_subset_argmaxSupport`.

## Source correspondence

Source file: `interactnlmsample.tex` (`arXiv:2308.00360v1`):

- Section 2, eqs. `\label{CPD}`–`\label{assignment}`:
  unequal-block interacting instance `(tieSelfEnergy, tiePairEnergy)` with `l = ![2, 3]` (`m = 5`)
  and nonzero symmetric block-hollow `cpdInteractionMat`.
- Section 3, eq. `\label{relaxation}`, `\label{algorithm1}`:
  exact QSAP/RQSAP optimality witnesses (`tieQSAPOpt`, `tieQSAPAlt`), fractional relaxation
  optima (`tieUniqueArgmaxFrac`, `tieMultiArgmaxFrac`), and blockwise rounding via `blockUpdate`
  (`blockUpdate_tieUniqueArgmaxFrac_eq`).
- Section 4, `\label{theorem3}`(ii)–(iii):
  regimes `‖z‖₀ > n` with `∀ i, |J_i(z)| = 1` (`tieUniqueArgmaxFrac`,
  `argmaxSupport_tieUniqueArgmaxFrac_eq_posSupport`) and `‖z‖₀ > n` with `∃ i, |J_i(z)| > 1`
  (`tieMultiArgmaxFrac`, `posSupport_tieQSAP_subset_argmaxSupport`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2308_00360

/-! ### Instance 2: Fractional Relaxation Optima (`‖z‖₀ > n`, Unique and Tied Argmax) -/

private lemma tie_fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · left; rfl
  · right; rfl

private lemma tie_fin_zero_cases (r : Fin (sampleRotamerCount 0)) : r = 0 ∨ r = 1 := by
  fin_cases r
  · left; ext; simp
  · right; ext; simp

private lemma tie_fin_one_cases (s : Fin (sampleRotamerCount 1)) :
    s = 0 ∨ s = 1 ∨ s = 2 := by
  fin_cases s
  · left; ext; simp
  · right; left; ext; simp
  · right; right; ext; simp

private lemma sum_tie_block_zero (g : Fin (sampleRotamerCount 0) → ℝ) :
    ∑ r, g r = g 0 + g 1 :=
  Fin.sum_univ_two g

private lemma sum_tie_block_one (g : Fin (sampleRotamerCount 1) → ℝ) :
    ∑ r, g r = g 0 + g 1 + g 2 :=
  Fin.sum_univ_three g

/-- Nonzero rotamer self-energies `u` on `sampleRotamerCount = ![2, 3]` (`u 0 = ![2, 1]`,
`u 1 = ![1, 3, 4]`). -/
def tieSelfEnergy (i : Fin 2) (r : Fin (sampleRotamerCount i)) : ℝ :=
  if i = 0 then (if r.1 = 0 then 2 else 1)
  else (if r.1 = 0 then 1 else if r.1 = 1 then 3 else 4)

/-- Definitional unfolding of `Papers.arxiv_2308_00360.tieSelfEnergy`. -/
theorem tieSelfEnergy_def (i : Fin 2) (r : Fin (sampleRotamerCount i)) :
    tieSelfEnergy i r =
      if i = 0 then (if r.1 = 0 then 2 else 1)
      else (if r.1 = 0 then 1 else if r.1 = 1 then 3 else 4) := rfl

private lemma tieSelfEnergy_00 : tieSelfEnergy 0 0 = 2 := by rw [tieSelfEnergy_def]; simp
private lemma tieSelfEnergy_01 : tieSelfEnergy 0 1 = 1 := by rw [tieSelfEnergy_def]; simp
private lemma tieSelfEnergy_10 : tieSelfEnergy 1 0 = 1 := by rw [tieSelfEnergy_def]; simp
private lemma tieSelfEnergy_11 : tieSelfEnergy 1 1 = 3 := by rw [tieSelfEnergy_def]; simp
private lemma tieSelfEnergy_12 : tieSelfEnergy 1 2 = 4 := by rw [tieSelfEnergy_def]; simp

/-- Nonzero pairwise interaction energies `w` (`i < j`) on `sampleRotamerCount = ![2, 3]` with
matrix `[[1, 2, 3], [2, 5, 6]]`, creating an exact tie between `(0, 0)` and `(0, 1)` when
position `1` selects rotamer `0`. -/
def tiePairEnergy (i j : Fin 2) (_ : i < j)
    (r : Fin (sampleRotamerCount i)) (s : Fin (sampleRotamerCount j)) : ℝ :=
  if r.1 = 0 then (if s.1 = 0 then 1 else if s.1 = 1 then 2 else 3)
  else (if s.1 = 0 then 2 else if s.1 = 1 then 5 else 6)

/-- Definitional unfolding of `Papers.arxiv_2308_00360.tiePairEnergy`. -/
theorem tiePairEnergy_def (i j : Fin 2) (hij : i < j)
    (r : Fin (sampleRotamerCount i)) (s : Fin (sampleRotamerCount j)) :
    tiePairEnergy i j hij r s =
      if r.1 = 0 then (if s.1 = 0 then 1 else if s.1 = 1 then 2 else 3)
      else (if s.1 = 0 then 2 else if s.1 = 1 then 5 else 6) := rfl

private lemma tiePairEnergy_00 (h : (0 : Fin 2) < 1) : tiePairEnergy 0 1 h 0 0 = 1 := by
  rw [tiePairEnergy_def]; simp
private lemma tiePairEnergy_01 (h : (0 : Fin 2) < 1) : tiePairEnergy 0 1 h 0 1 = 2 := by
  rw [tiePairEnergy_def]; simp
private lemma tiePairEnergy_02 (h : (0 : Fin 2) < 1) : tiePairEnergy 0 1 h 0 2 = 3 := by
  rw [tiePairEnergy_def]; simp
private lemma tiePairEnergy_10 (h : (0 : Fin 2) < 1) : tiePairEnergy 0 1 h 1 0 = 2 := by
  rw [tiePairEnergy_def]; simp
private lemma tiePairEnergy_11 (h : (0 : Fin 2) < 1) : tiePairEnergy 0 1 h 1 1 = 5 := by
  rw [tiePairEnergy_def]; simp
private lemma tiePairEnergy_12 (h : (0 : Fin 2) < 1) : tiePairEnergy 0 1 h 1 2 = 6 := by
  rw [tiePairEnergy_def]; simp

/-- The interaction matrix `cpdInteractionMat tiePairEnergy` is symmetric. -/
theorem isSymm_cpdInteractionMat_tie :
    (cpdInteractionMat tiePairEnergy).IsSymm :=
  isSymm_cpdInteractionMat tiePairEnergy

/-- The interaction matrix `cpdInteractionMat tiePairEnergy` is block-hollow. -/
theorem isBlockHollow_cpdInteractionMat_tie :
    IsBlockHollow (cpdInteractionMat tiePairEnergy) :=
  isBlockHollow_cpdInteractionMat tiePairEnergy

/-- The interaction matrix `cpdInteractionMat tiePairEnergy` is nonzero. -/
theorem cpdInteractionMat_tie_ne_zero :
    cpdInteractionMat tiePairEnergy ≠ 0 := by
  intro hzero
  have hent := congr_fun (congr_fun hzero ⟨0, 0⟩) ⟨1, 0⟩
  have hlt : (0 : Fin 2) < 1 := by decide
  rw [Matrix.zero_apply, cpdInteractionMat_apply_lt tiePairEnergy hlt, tiePairEnergy_00] at hent
  norm_num at hent

private lemma cpdObj_tie_eq (x : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ) :
    cpdObj tieSelfEnergy tiePairEnergy x =
      (2 * x ⟨0, 0⟩ + x ⟨0, 1⟩) +
      (x ⟨1, 0⟩ + 3 * x ⟨1, 1⟩ + 4 * x ⟨1, 2⟩) +
      (x ⟨0, 0⟩ * x ⟨1, 0⟩ + 2 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 3 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
       2 * x ⟨0, 1⟩ * x ⟨1, 0⟩ + 5 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 6 * x ⟨0, 1⟩ * x ⟨1, 2⟩) := by
  rw [cpdObj_def]
  have hlin : (∑ i : Fin 2, ∑ r : Fin (sampleRotamerCount i),
      tieSelfEnergy i r * x ⟨i, r⟩) =
      (2 * x ⟨0, 0⟩ + x ⟨0, 1⟩) + (x ⟨1, 0⟩ + 3 * x ⟨1, 1⟩ + 4 * x ⟨1, 2⟩) := by
    rw [Fin.sum_univ_two, sum_tie_block_zero, sum_tie_block_one,
      tieSelfEnergy_00, tieSelfEnergy_01, tieSelfEnergy_10, tieSelfEnergy_11, tieSelfEnergy_12]
    ring
  have hquad : (∑ i : Fin 2, ∑ j : Fin 2,
      if h : i < j then ∑ r, ∑ s, tiePairEnergy i j h r s * x ⟨i, r⟩ * x ⟨j, s⟩ else 0) =
      x ⟨0, 0⟩ * x ⟨1, 0⟩ + 2 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 3 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
      2 * x ⟨0, 1⟩ * x ⟨1, 0⟩ + 5 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 6 * x ⟨0, 1⟩ * x ⟨1, 2⟩ := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : ¬ (0 : Fin 2) < 0 := by decide
    have h01 : (0 : Fin 2) < 1 := by decide
    have h10 : ¬ (1 : Fin 2) < 0 := by decide
    have h11 : ¬ (1 : Fin 2) < 1 := by decide
    simp only [h00, ↓reduceDIte, h01, h10, h11, zero_add, add_zero]
    rw [sum_tie_block_zero, sum_tie_block_one, sum_tie_block_one,
      tiePairEnergy_00, tiePairEnergy_01, tiePairEnergy_02,
      tiePairEnergy_10, tiePairEnergy_11, tiePairEnergy_12]
    ring
  rw [hlin, hquad]

private lemma cpdObj_tie_eq_of_isRelaxationFeasible
    {x : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ} (hx : IsRelaxationFeasible x) :
    cpdObj tieSelfEnergy tiePairEnergy x =
      4 + 3 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 5 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
        5 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 7 * x ⟨0, 1⟩ * x ⟨1, 2⟩ := by
  obtain ⟨⟨h0, h1⟩, _⟩ := isRelaxationFeasible_sample_iff.mp hx
  rw [cpdObj_tie_eq]
  calc
    (2 * x ⟨0, 0⟩ + x ⟨0, 1⟩) + (x ⟨1, 0⟩ + 3 * x ⟨1, 1⟩ + 4 * x ⟨1, 2⟩) +
      (x ⟨0, 0⟩ * x ⟨1, 0⟩ + 2 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 3 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
       2 * x ⟨0, 1⟩ * x ⟨1, 0⟩ + 5 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 6 * x ⟨0, 1⟩ * x ⟨1, 2⟩)
      = (2 * x ⟨0, 0⟩ + x ⟨0, 1⟩) * (x ⟨1, 0⟩ + x ⟨1, 1⟩ + x ⟨1, 2⟩) +
        (x ⟨0, 0⟩ + x ⟨0, 1⟩) * (x ⟨1, 0⟩ + 3 * x ⟨1, 1⟩ + 4 * x ⟨1, 2⟩) +
        (x ⟨0, 0⟩ * x ⟨1, 0⟩ + 2 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 3 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
         2 * x ⟨0, 1⟩ * x ⟨1, 0⟩ + 5 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 6 * x ⟨0, 1⟩ * x ⟨1, 2⟩) := by
          rw [h0, h1]
          ring
    _ = 4 * (x ⟨0, 0⟩ + x ⟨0, 1⟩) * (x ⟨1, 0⟩ + x ⟨1, 1⟩ + x ⟨1, 2⟩) +
        3 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 5 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
        5 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 7 * x ⟨0, 1⟩ * x ⟨1, 2⟩ := by ring
    _ = 4 + 3 * x ⟨0, 0⟩ * x ⟨1, 1⟩ + 5 * x ⟨0, 0⟩ * x ⟨1, 2⟩ +
        5 * x ⟨0, 1⟩ * x ⟨1, 1⟩ + 7 * x ⟨0, 1⟩ * x ⟨1, 2⟩ := by
          rw [h0, h1]
          ring

private lemma four_le_qsapObj_tie_of_isRelaxationFeasible
    {y : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ} (hy : IsRelaxationFeasible y) :
    4 ≤ qsapObj (cpdLinearVec tieSelfEnergy) (cpdInteractionMat tiePairEnergy) y := by
  rw [qsapObj_cpd_eq_cpdObj, cpdObj_tie_eq_of_isRelaxationFeasible hy]
  obtain ⟨_, h00, h01, h10, h11, h12⟩ := isRelaxationFeasible_sample_iff.mp hy
  have h1 : 0 ≤ 3 * y ⟨0, 0⟩ * y ⟨1, 1⟩ := by positivity
  have h2 : 0 ≤ 5 * y ⟨0, 0⟩ * y ⟨1, 2⟩ := by positivity
  have h3 : 0 ≤ 5 * y ⟨0, 1⟩ * y ⟨1, 1⟩ := by positivity
  have h4 : 0 ≤ 7 * y ⟨0, 1⟩ * y ⟨1, 2⟩ := by positivity
  linarith

/-- First discrete optimal assignment for Instance 2: `(1, 0; 1, 0, 0)`. -/
def tieQSAPOpt : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ :=
  fun p ↦ if p.2.1 = 0 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2308_00360.tieQSAPOpt`. -/
theorem tieQSAPOpt_def :
    tieQSAPOpt = fun p : Σ i : Fin 2, Fin (sampleRotamerCount i) ↦
      if p.2.1 = 0 then (1 : ℝ) else 0 := rfl

private lemma tieQSAPOpt_00 : tieQSAPOpt ⟨0, 0⟩ = 1 := by rw [tieQSAPOpt_def]; simp
private lemma tieQSAPOpt_01 : tieQSAPOpt ⟨0, 1⟩ = 0 := by rw [tieQSAPOpt_def]; simp
private lemma tieQSAPOpt_10 : tieQSAPOpt ⟨1, 0⟩ = 1 := by rw [tieQSAPOpt_def]; simp
private lemma tieQSAPOpt_11 : tieQSAPOpt ⟨1, 1⟩ = 0 := by rw [tieQSAPOpt_def]; simp
private lemma tieQSAPOpt_12 : tieQSAPOpt ⟨1, 2⟩ = 0 := by rw [tieQSAPOpt_def]; simp

/-- Second discrete optimal assignment for Instance 2: `(0, 1; 1, 0, 0)`. -/
def tieQSAPAlt : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ :=
  fun p ↦ if p.1 = 0 then (if p.2.1 = 1 then 1 else 0) else (if p.2.1 = 0 then 1 else 0)

/-- Definitional unfolding of `Papers.arxiv_2308_00360.tieQSAPAlt`. -/
theorem tieQSAPAlt_def :
    tieQSAPAlt = fun p : Σ i : Fin 2, Fin (sampleRotamerCount i) ↦
      if p.1 = 0 then (if p.2.1 = 1 then (1 : ℝ) else 0)
      else (if p.2.1 = 0 then 1 else 0) := rfl

private lemma tieQSAPAlt_00 : tieQSAPAlt ⟨0, 0⟩ = 0 := by rw [tieQSAPAlt_def]; simp
private lemma tieQSAPAlt_01 : tieQSAPAlt ⟨0, 1⟩ = 1 := by rw [tieQSAPAlt_def]; simp
private lemma tieQSAPAlt_10 : tieQSAPAlt ⟨1, 0⟩ = 1 := by rw [tieQSAPAlt_def]; simp
private lemma tieQSAPAlt_11 : tieQSAPAlt ⟨1, 1⟩ = 0 := by rw [tieQSAPAlt_def]; simp
private lemma tieQSAPAlt_12 : tieQSAPAlt ⟨1, 2⟩ = 0 := by rw [tieQSAPAlt_def]; simp

/-- `tieQSAPOpt` is QSAP-feasible. -/
theorem isQSAPFeasible_tieQSAPOpt : IsQSAPFeasible tieQSAPOpt := by
  rw [isQSAPFeasible_sample_iff, tieQSAPOpt_00, tieQSAPOpt_01,
    tieQSAPOpt_10, tieQSAPOpt_11, tieQSAPOpt_12]
  norm_num

/-- `tieQSAPAlt` is QSAP-feasible. -/
theorem isQSAPFeasible_tieQSAPAlt : IsQSAPFeasible tieQSAPAlt := by
  rw [isQSAPFeasible_sample_iff, tieQSAPAlt_00, tieQSAPAlt_01,
    tieQSAPAlt_10, tieQSAPAlt_11, tieQSAPAlt_12]
  norm_num

/-- `tieQSAPOpt` is relaxation-optimal with objective `4`. -/
theorem isRelaxationOptimal_tieQSAPOpt :
    IsRelaxationOptimal (cpdLinearVec tieSelfEnergy) (cpdInteractionMat tiePairEnergy)
      tieQSAPOpt := by
  rw [isRelaxationOptimal_iff]
  refine ⟨isQSAPFeasible_tieQSAPOpt.isRelaxationFeasible, fun y hy ↦ ?_⟩
  have hval : qsapObj (cpdLinearVec tieSelfEnergy) (cpdInteractionMat tiePairEnergy)
      tieQSAPOpt = 4 := by
    rw [qsapObj_cpd_eq_cpdObj,
      cpdObj_tie_eq_of_isRelaxationFeasible isQSAPFeasible_tieQSAPOpt.isRelaxationFeasible,
      tieQSAPOpt_00, tieQSAPOpt_01, tieQSAPOpt_11, tieQSAPOpt_12]
    norm_num
  rw [hval]
  exact four_le_qsapObj_tie_of_isRelaxationFeasible hy

/-- `tieQSAPOpt` is QSAP-optimal on Instance 2. -/
theorem isQSAPOptimal_tieQSAPOpt :
    IsQSAPOptimal (cpdLinearVec tieSelfEnergy) (cpdInteractionMat tiePairEnergy)
      tieQSAPOpt :=
  ⟨isQSAPFeasible_tieQSAPOpt, fun _ hy ↦
    isRelaxationOptimal_tieQSAPOpt.le_of_isRelaxationFeasible hy.isRelaxationFeasible⟩

/-- `tieQSAPOpt` is CPD-optimal on Instance 2. -/
theorem isCPDOptimal_tieQSAPOpt :
    IsCPDOptimal tieSelfEnergy tiePairEnergy tieQSAPOpt :=
  isCPDOptimal_iff_isQSAPOptimal.mpr isQSAPOptimal_tieQSAPOpt

/-- `tieQSAPAlt` is also CPD-optimal on Instance 2 (with objective `4`), distinct from
`tieQSAPOpt`. -/
theorem isCPDOptimal_tieQSAPAlt :
    IsCPDOptimal tieSelfEnergy tiePairEnergy tieQSAPAlt ∧ tieQSAPAlt ≠ tieQSAPOpt := by
  refine ⟨isCPDOptimal_iff_isQSAPOptimal.mpr ⟨isQSAPFeasible_tieQSAPAlt, fun y hy ↦ ?_⟩, ?_⟩
  · have hval : qsapObj (cpdLinearVec tieSelfEnergy) (cpdInteractionMat tiePairEnergy)
        tieQSAPAlt = 4 := by
      rw [qsapObj_cpd_eq_cpdObj,
        cpdObj_tie_eq_of_isRelaxationFeasible isQSAPFeasible_tieQSAPAlt.isRelaxationFeasible,
        tieQSAPAlt_00, tieQSAPAlt_01, tieQSAPAlt_11, tieQSAPAlt_12]
      norm_num
    rw [hval]
    exact four_le_qsapObj_tie_of_isRelaxationFeasible hy.isRelaxationFeasible
  · intro heq
    have h0 := congr_fun heq ⟨0, 0⟩
    rw [tieQSAPAlt_00, tieQSAPOpt_00] at h0
    norm_num at h0

/-- Fractional relaxation optimum `(2/3, 1/3; 1, 0, 0)` with `‖z‖₀ = 3 > 2` and unique blockwise
argmax `|J_i(z)| = 1` for every position `i`. -/
noncomputable def tieUniqueArgmaxFrac : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ :=
  fun p ↦
    if p.1 = 0 then (if p.2.1 = 0 then (2 / 3 : ℝ) else 1 / 3)
    else (if p.2.1 = 0 then 1 else 0)

/-- Definitional unfolding of `Papers.arxiv_2308_00360.tieUniqueArgmaxFrac`. -/
theorem tieUniqueArgmaxFrac_def :
    tieUniqueArgmaxFrac = fun p : Σ i : Fin 2, Fin (sampleRotamerCount i) ↦
      if p.1 = 0 then (if p.2.1 = 0 then (2 / 3 : ℝ) else 1 / 3)
      else (if p.2.1 = 0 then 1 else 0) := rfl

private lemma tieUniqueArgmaxFrac_00 : tieUniqueArgmaxFrac ⟨0, 0⟩ = 2 / 3 := by
  rw [tieUniqueArgmaxFrac_def]; simp
private lemma tieUniqueArgmaxFrac_01 : tieUniqueArgmaxFrac ⟨0, 1⟩ = 1 / 3 := by
  rw [tieUniqueArgmaxFrac_def]; simp
private lemma tieUniqueArgmaxFrac_10 : tieUniqueArgmaxFrac ⟨1, 0⟩ = 1 := by
  rw [tieUniqueArgmaxFrac_def]; simp
private lemma tieUniqueArgmaxFrac_11 : tieUniqueArgmaxFrac ⟨1, 1⟩ = 0 := by
  rw [tieUniqueArgmaxFrac_def]; simp
private lemma tieUniqueArgmaxFrac_12 : tieUniqueArgmaxFrac ⟨1, 2⟩ = 0 := by
  rw [tieUniqueArgmaxFrac_def]; simp

/-- `tieUniqueArgmaxFrac` is relaxation-feasible. -/
theorem isRelaxationFeasible_tieUniqueArgmaxFrac :
    IsRelaxationFeasible tieUniqueArgmaxFrac := by
  rw [isRelaxationFeasible_sample_iff, tieUniqueArgmaxFrac_00, tieUniqueArgmaxFrac_01,
    tieUniqueArgmaxFrac_10, tieUniqueArgmaxFrac_11, tieUniqueArgmaxFrac_12]
  norm_num

/-- `tieUniqueArgmaxFrac` is globally optimal for the continuous relaxation RQSAP (objective `4`).
-/
theorem isRelaxationOptimal_tieUniqueArgmaxFrac :
    IsRelaxationOptimal (cpdLinearVec tieSelfEnergy) (cpdInteractionMat tiePairEnergy)
      tieUniqueArgmaxFrac := by
  rw [isRelaxationOptimal_iff]
  refine ⟨isRelaxationFeasible_tieUniqueArgmaxFrac, fun y hy ↦ ?_⟩
  have hval : qsapObj (cpdLinearVec tieSelfEnergy) (cpdInteractionMat tiePairEnergy)
      tieUniqueArgmaxFrac = 4 := by
    rw [qsapObj_cpd_eq_cpdObj,
      cpdObj_tie_eq_of_isRelaxationFeasible isRelaxationFeasible_tieUniqueArgmaxFrac,
      tieUniqueArgmaxFrac_00, tieUniqueArgmaxFrac_01, tieUniqueArgmaxFrac_11,
      tieUniqueArgmaxFrac_12]
    norm_num
  rw [hval]
  exact four_le_qsapObj_tie_of_isRelaxationFeasible hy

/-- `tieUniqueArgmaxFrac` has strict fractional sparsity `‖z‖₀ = 3 > 2`. -/
theorem l0Norm_tieUniqueArgmaxFrac : l0Norm tieUniqueArgmaxFrac = 3 := by
  classical
  rw [l0Norm_eq_sum_blockL0Norm, Fin.sum_univ_two, blockL0Norm_def, blockL0Norm_def]
  have h0 : (Finset.univ.filter fun r : Fin (sampleRotamerCount 0) ↦
      tieUniqueArgmaxFrac ⟨0, r⟩ ≠ 0) = Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases tie_fin_zero_cases r with rfl | rfl
    · rw [tieUniqueArgmaxFrac_00]; norm_num
    · rw [tieUniqueArgmaxFrac_01]; norm_num
  have h1 : (Finset.univ.filter fun r : Fin (sampleRotamerCount 1) ↦
      tieUniqueArgmaxFrac ⟨1, r⟩ ≠ 0) = {0} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases tie_fin_one_cases r with rfl | rfl | rfl
    · rw [tieUniqueArgmaxFrac_10]; constructor <;> intro _ <;> [rfl; norm_num]
    · rw [tieUniqueArgmaxFrac_11]
      exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd (congrArg Fin.val h) (by simp)⟩
    · rw [tieUniqueArgmaxFrac_12]
      exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd (congrArg Fin.val h) (by simp)⟩
  rw [h0, h1, Finset.card_univ, Fintype.card_fin, sampleRotamerCount_zero, Finset.card_singleton]

/-- `tieUniqueArgmaxFrac` is not QSAP-feasible because `l0Norm tieUniqueArgmaxFrac = 3 ≠ 2`. -/
theorem not_isQSAPFeasible_tieUniqueArgmaxFrac : ¬ IsQSAPFeasible tieUniqueArgmaxFrac := by
  intro hq
  have hl0 := (isQSAPFeasible_iff_isRelaxationFeasible_and_l0Norm_eq.mp hq).2
  rw [l0Norm_tieUniqueArgmaxFrac, Fintype.card_fin] at hl0
  omega

/-- Every block of `tieUniqueArgmaxFrac` has a unique argmax rotamer (`|J_i(z)| = 1`). -/
theorem card_blockArgmax_tieUniqueArgmaxFrac (i : Fin 2) :
    (blockArgmax tieUniqueArgmaxFrac i).card = 1 := by
  classical
  rcases tie_fin_two_cases i with rfl | rfl
  · have h0 : blockArgmax tieUniqueArgmaxFrac 0 = {0} := by
      ext r
      rw [mem_blockArgmax_iff, Finset.mem_singleton]
      rcases tie_fin_zero_cases r with rfl | rfl
      · refine ⟨fun _ ↦ rfl, fun _ s ↦ ?_⟩
        rcases tie_fin_zero_cases s with rfl | rfl
        · rfl
        · rw [tieUniqueArgmaxFrac_01, tieUniqueArgmaxFrac_00]; norm_num
      · refine ⟨fun h ↦ ?_, fun h ↦ absurd (congrArg Fin.val h) (by simp)⟩
        have hle := h 0
        rw [tieUniqueArgmaxFrac_00, tieUniqueArgmaxFrac_01] at hle
        norm_num at hle
    rw [h0, Finset.card_singleton]
  · have h1 : blockArgmax tieUniqueArgmaxFrac 1 = {0} := by
      ext r
      rw [mem_blockArgmax_iff, Finset.mem_singleton]
      rcases tie_fin_one_cases r with rfl | rfl | rfl
      · refine ⟨fun _ ↦ rfl, fun _ s ↦ ?_⟩
        rcases tie_fin_one_cases s with rfl | rfl | rfl
        · rfl
        · rw [tieUniqueArgmaxFrac_11, tieUniqueArgmaxFrac_10]; norm_num
        · rw [tieUniqueArgmaxFrac_12, tieUniqueArgmaxFrac_10]; norm_num
      · refine ⟨fun h ↦ ?_, fun h ↦ absurd (congrArg Fin.val h) (by simp)⟩
        have hle := h 0
        rw [tieUniqueArgmaxFrac_10, tieUniqueArgmaxFrac_11] at hle
        norm_num at hle
      · refine ⟨fun h ↦ ?_, fun h ↦ absurd (congrArg Fin.val h) (by simp)⟩
        have hle := h 0
        rw [tieUniqueArgmaxFrac_10, tieUniqueArgmaxFrac_12] at hle
        norm_num at hle
    rw [h1, Finset.card_singleton]

/-- The argmax support of `tieUniqueArgmaxFrac` equals the positive support of the QSAP-optimal
solution `tieQSAPOpt`, realizing the unique-argmax fractional convergence regime. -/
theorem argmaxSupport_tieUniqueArgmaxFrac_eq_posSupport :
    argmaxSupport tieUniqueArgmaxFrac = posSupport tieQSAPOpt := by
  ext ⟨i, r⟩
  rw [mem_argmaxSupport_iff, mem_posSupport_iff, mem_blockArgmax_iff]
  rcases tie_fin_two_cases i with rfl | rfl
  · rcases tie_fin_zero_cases r with rfl | rfl
    · refine ⟨fun _ ↦ by rw [tieQSAPOpt_00]; norm_num, fun _ s ↦ ?_⟩
      rcases tie_fin_zero_cases s with rfl | rfl
      · rfl
      · rw [tieUniqueArgmaxFrac_01, tieUniqueArgmaxFrac_00]; norm_num
    · constructor
      · intro h
        have hle := h 0
        rw [tieUniqueArgmaxFrac_00, tieUniqueArgmaxFrac_01] at hle
        norm_num at hle
      · intro hpos
        rw [tieQSAPOpt_01] at hpos
        norm_num at hpos
  · rcases tie_fin_one_cases r with rfl | rfl | rfl
    · refine ⟨fun _ ↦ by rw [tieQSAPOpt_10]; norm_num, fun _ s ↦ ?_⟩
      rcases tie_fin_one_cases s with rfl | rfl | rfl
      · rfl
      · rw [tieUniqueArgmaxFrac_11, tieUniqueArgmaxFrac_10]; norm_num
      · rw [tieUniqueArgmaxFrac_12, tieUniqueArgmaxFrac_10]; norm_num
    · constructor
      · intro h
        have hle := h 0
        rw [tieUniqueArgmaxFrac_10, tieUniqueArgmaxFrac_11] at hle
        norm_num at hle
      · intro hpos
        rw [tieQSAPOpt_11] at hpos
        norm_num at hpos
    · constructor
      · intro h
        have hle := h 0
        rw [tieUniqueArgmaxFrac_10, tieUniqueArgmaxFrac_12] at hle
        norm_num at hle
      · intro hpos
        rw [tieQSAPOpt_12] at hpos
        norm_num at hpos

/-- Rounding block `0` of `tieUniqueArgmaxFrac` to the unique argmax rotamer `0` via
`blockUpdate` yields the discrete optimal solution `tieQSAPOpt` and strictly decreases `l0Norm`.
-/
theorem blockUpdate_tieUniqueArgmaxFrac_eq :
    blockUpdate tieUniqueArgmaxFrac 0 (Pi.single 0 (1 : ℝ)) = tieQSAPOpt ∧
      l0Norm tieQSAPOpt < l0Norm tieUniqueArgmaxFrac := by
  have heq : blockUpdate tieUniqueArgmaxFrac 0 (Pi.single 0 (1 : ℝ)) = tieQSAPOpt := by
    ext ⟨i, r⟩
    rcases tie_fin_two_cases i with rfl | rfl
    · rw [blockUpdate_same]
      rcases tie_fin_zero_cases r with rfl | rfl
      · rw [Pi.single_eq_same, tieQSAPOpt_00]
      · have hne0 : (1 : Fin (sampleRotamerCount 0)) ≠ 0 := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        rw [Pi.single_eq_of_ne hne0, tieQSAPOpt_01]
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      rw [blockUpdate_ne tieUniqueArgmaxFrac hne]
      rcases tie_fin_one_cases r with rfl | rfl | rfl
      · rw [tieUniqueArgmaxFrac_10, tieQSAPOpt_10]
      · rw [tieUniqueArgmaxFrac_11, tieQSAPOpt_11]
      · rw [tieUniqueArgmaxFrac_12, tieQSAPOpt_12]
  refine ⟨heq, ?_⟩
  have hblock : 1 < blockL0Norm tieUniqueArgmaxFrac 0 := by
    rw [blockL0Norm_def]
    have h0 : (Finset.univ.filter fun r : Fin (sampleRotamerCount 0) ↦
        tieUniqueArgmaxFrac ⟨0, r⟩ ≠ 0) = Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases tie_fin_zero_cases r with rfl | rfl
      · rw [tieUniqueArgmaxFrac_00]; norm_num
      · rw [tieUniqueArgmaxFrac_01]; norm_num
    rw [h0, Finset.card_univ, Fintype.card_fin, sampleRotamerCount_zero]
    decide
  rw [← heq]
  exact l0Norm_blockUpdate_single_lt hblock 0

/-- Fractional relaxation optimum `(1/2, 1/2; 1, 0, 0)` with `‖z‖₀ = 3 > 2` and a tied blockwise
argmax `|J_0(z)| = 2 > 1` at position `0`. -/
noncomputable def tieMultiArgmaxFrac : (Σ i : Fin 2, Fin (sampleRotamerCount i)) → ℝ :=
  fun p ↦
    if p.1 = 0 then (1 / 2 : ℝ)
    else (if p.2.1 = 0 then 1 else 0)

/-- Definitional unfolding of `Papers.arxiv_2308_00360.tieMultiArgmaxFrac`. -/
theorem tieMultiArgmaxFrac_def :
    tieMultiArgmaxFrac = fun p : Σ i : Fin 2, Fin (sampleRotamerCount i) ↦
      if p.1 = 0 then (1 / 2 : ℝ)
      else (if p.2.1 = 0 then 1 else 0) := rfl

private lemma tieMultiArgmaxFrac_00 : tieMultiArgmaxFrac ⟨0, 0⟩ = 1 / 2 := by
  rw [tieMultiArgmaxFrac_def]; simp
private lemma tieMultiArgmaxFrac_01 : tieMultiArgmaxFrac ⟨0, 1⟩ = 1 / 2 := by
  rw [tieMultiArgmaxFrac_def]; simp
private lemma tieMultiArgmaxFrac_10 : tieMultiArgmaxFrac ⟨1, 0⟩ = 1 := by
  rw [tieMultiArgmaxFrac_def]; simp
private lemma tieMultiArgmaxFrac_11 : tieMultiArgmaxFrac ⟨1, 1⟩ = 0 := by
  rw [tieMultiArgmaxFrac_def]; simp
private lemma tieMultiArgmaxFrac_12 : tieMultiArgmaxFrac ⟨1, 2⟩ = 0 := by
  rw [tieMultiArgmaxFrac_def]; simp

/-- `tieMultiArgmaxFrac` is relaxation-feasible. -/
theorem isRelaxationFeasible_tieMultiArgmaxFrac :
    IsRelaxationFeasible tieMultiArgmaxFrac := by
  rw [isRelaxationFeasible_sample_iff, tieMultiArgmaxFrac_00, tieMultiArgmaxFrac_01,
    tieMultiArgmaxFrac_10, tieMultiArgmaxFrac_11, tieMultiArgmaxFrac_12]
  norm_num

/-- `tieMultiArgmaxFrac` is globally optimal for the continuous relaxation RQSAP (objective `4`).
-/
theorem isRelaxationOptimal_tieMultiArgmaxFrac :
    IsRelaxationOptimal (cpdLinearVec tieSelfEnergy) (cpdInteractionMat tiePairEnergy)
      tieMultiArgmaxFrac := by
  rw [isRelaxationOptimal_iff]
  refine ⟨isRelaxationFeasible_tieMultiArgmaxFrac, fun y hy ↦ ?_⟩
  have hval : qsapObj (cpdLinearVec tieSelfEnergy) (cpdInteractionMat tiePairEnergy)
      tieMultiArgmaxFrac = 4 := by
    rw [qsapObj_cpd_eq_cpdObj,
      cpdObj_tie_eq_of_isRelaxationFeasible isRelaxationFeasible_tieMultiArgmaxFrac,
      tieMultiArgmaxFrac_00, tieMultiArgmaxFrac_01, tieMultiArgmaxFrac_11,
      tieMultiArgmaxFrac_12]
    norm_num
  rw [hval]
  exact four_le_qsapObj_tie_of_isRelaxationFeasible hy

/-- `tieMultiArgmaxFrac` has strict fractional sparsity `‖z‖₀ = 3 > 2`. -/
theorem l0Norm_tieMultiArgmaxFrac : l0Norm tieMultiArgmaxFrac = 3 := by
  classical
  rw [l0Norm_eq_sum_blockL0Norm, Fin.sum_univ_two, blockL0Norm_def, blockL0Norm_def]
  have h0 : (Finset.univ.filter fun r : Fin (sampleRotamerCount 0) ↦
      tieMultiArgmaxFrac ⟨0, r⟩ ≠ 0) = Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases tie_fin_zero_cases r with rfl | rfl
    · rw [tieMultiArgmaxFrac_00]; norm_num
    · rw [tieMultiArgmaxFrac_01]; norm_num
  have h1 : (Finset.univ.filter fun r : Fin (sampleRotamerCount 1) ↦
      tieMultiArgmaxFrac ⟨1, r⟩ ≠ 0) = {0} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases tie_fin_one_cases r with rfl | rfl | rfl
    · rw [tieMultiArgmaxFrac_10]; constructor <;> intro _ <;> [rfl; norm_num]
    · rw [tieMultiArgmaxFrac_11]
      exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd (congrArg Fin.val h) (by simp)⟩
    · rw [tieMultiArgmaxFrac_12]
      exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd (congrArg Fin.val h) (by simp)⟩
  rw [h0, h1, Finset.card_univ, Fintype.card_fin, sampleRotamerCount_zero, Finset.card_singleton]

/-- `tieMultiArgmaxFrac` is not QSAP-feasible because `l0Norm tieMultiArgmaxFrac = 3 ≠ 2`. -/
theorem not_isQSAPFeasible_tieMultiArgmaxFrac : ¬ IsQSAPFeasible tieMultiArgmaxFrac := by
  intro hq
  have hl0 := (isQSAPFeasible_iff_isRelaxationFeasible_and_l0Norm_eq.mp hq).2
  rw [l0Norm_tieMultiArgmaxFrac, Fintype.card_fin] at hl0
  omega

/-- Block `0` of `tieMultiArgmaxFrac` has `2 > 1` argmax rotamers (`|J_0(z)| = 2`). -/
theorem card_blockArgmax_tieMultiArgmaxFrac_zero :
    (blockArgmax tieMultiArgmaxFrac 0).card = 2 := by
  have h0 : blockArgmax tieMultiArgmaxFrac 0 = Finset.univ := by
    ext r
    rw [mem_blockArgmax_iff]
    refine ⟨fun _ ↦ Finset.mem_univ r, fun _ s ↦ ?_⟩
    rcases tie_fin_zero_cases r with rfl | rfl <;>
      rcases tie_fin_zero_cases s with rfl | rfl
    · rfl
    · rw [tieMultiArgmaxFrac_01, tieMultiArgmaxFrac_00]
    · rw [tieMultiArgmaxFrac_00, tieMultiArgmaxFrac_01]
    · rfl
  rw [h0, Finset.card_univ, Fintype.card_fin, sampleRotamerCount_zero]

/-- Block `1` of `tieMultiArgmaxFrac` has a unique argmax rotamer (`|J_1(z)| = 1`). -/
theorem card_blockArgmax_tieMultiArgmaxFrac_one :
    (blockArgmax tieMultiArgmaxFrac 1).card = 1 := by
  classical
  have h1 : blockArgmax tieMultiArgmaxFrac 1 = {0} := by
    ext r
    rw [mem_blockArgmax_iff, Finset.mem_singleton]
    rcases tie_fin_one_cases r with rfl | rfl | rfl
    · refine ⟨fun _ ↦ rfl, fun _ s ↦ ?_⟩
      rcases tie_fin_one_cases s with rfl | rfl | rfl
      · rfl
      · rw [tieMultiArgmaxFrac_11, tieMultiArgmaxFrac_10]; norm_num
      · rw [tieMultiArgmaxFrac_12, tieMultiArgmaxFrac_10]; norm_num
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd (congrArg Fin.val h) (by simp)⟩
      have hle := h 0
      rw [tieMultiArgmaxFrac_10, tieMultiArgmaxFrac_11] at hle
      norm_num at hle
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd (congrArg Fin.val h) (by simp)⟩
      have hle := h 0
      rw [tieMultiArgmaxFrac_10, tieMultiArgmaxFrac_12] at hle
      norm_num at hle
  rw [h1, Finset.card_singleton]

/-- Both distinct QSAP-optimal rounded points `tieQSAPOpt` and `tieQSAPAlt` have their positive
supports contained in `argmaxSupport tieMultiArgmaxFrac`. -/
theorem posSupport_tieQSAP_subset_argmaxSupport :
    posSupport tieQSAPOpt ⊆ argmaxSupport tieMultiArgmaxFrac ∧
      posSupport tieQSAPAlt ⊆ argmaxSupport tieMultiArgmaxFrac := by
  constructor
  · intro ⟨i, r⟩ hp
    rw [mem_posSupport_iff] at hp
    rw [mem_argmaxSupport_iff, mem_blockArgmax_iff]
    rcases tie_fin_two_cases i with rfl | rfl
    · rcases tie_fin_zero_cases r with rfl | rfl
      · intro s
        rcases tie_fin_zero_cases s with rfl | rfl
        · rfl
        · rw [tieMultiArgmaxFrac_01, tieMultiArgmaxFrac_00]
      · rw [tieQSAPOpt_01] at hp; exact absurd hp (by norm_num)
    · rcases tie_fin_one_cases r with rfl | rfl | rfl
      · intro s
        rcases tie_fin_one_cases s with rfl | rfl | rfl
        · rfl
        · rw [tieMultiArgmaxFrac_11, tieMultiArgmaxFrac_10]; norm_num
        · rw [tieMultiArgmaxFrac_12, tieMultiArgmaxFrac_10]; norm_num
      · rw [tieQSAPOpt_11] at hp; exact absurd hp (by norm_num)
      · rw [tieQSAPOpt_12] at hp; exact absurd hp (by norm_num)
  · intro ⟨i, r⟩ hp
    rw [mem_posSupport_iff] at hp
    rw [mem_argmaxSupport_iff, mem_blockArgmax_iff]
    rcases tie_fin_two_cases i with rfl | rfl
    · rcases tie_fin_zero_cases r with rfl | rfl
      · rw [tieQSAPAlt_00] at hp; exact absurd hp (by norm_num)
      · intro s
        rcases tie_fin_zero_cases s with rfl | rfl
        · rw [tieMultiArgmaxFrac_00, tieMultiArgmaxFrac_01]
        · rfl
    · rcases tie_fin_one_cases r with rfl | rfl | rfl
      · intro s
        rcases tie_fin_one_cases s with rfl | rfl | rfl
        · rfl
        · rw [tieMultiArgmaxFrac_11, tieMultiArgmaxFrac_10]; norm_num
        · rw [tieMultiArgmaxFrac_12, tieMultiArgmaxFrac_10]; norm_num
      · rw [tieQSAPAlt_11] at hp; exact absurd hp (by norm_num)
      · rw [tieQSAPAlt_12] at hp; exact absurd hp (by norm_num)

end Papers.arxiv_2308_00360
