module

public import Papers.arxiv_2308_00360.Feasibility
public import Papers.arxiv_2308_00360.Relaxation

/-!
# Exact Relaxation Theorem and Finite-Step Rounding Algorithm

Lean 4 formalization of the block-simplex rounding theorem and rounding algorithm in Section 3 of
Yukai Zheng, Weikun Chen, and Qingna Li,
*An Efficient Algorithm for Computational Protein Design Problem*
(`arXiv:2308.00360v2`, 2023-08-01, CC0 1.0, `https://arxiv.org/abs/2308.00360`).

## Main declarations

- **Blockwise simplex LP optimality**:
  `Papers.arxiv_2308_00360.blockGrad_le_of_isRelaxationOptimal`,
  `Papers.arxiv_2308_00360.qsapObj_blockUpdate_single_eq_of_isRelaxationOptimal`,
  `Papers.arxiv_2308_00360.isRelaxationOptimal_blockUpdate_single`.
- **Equivalence of QSAP and RQSAP**: `Papers.arxiv_2308_00360.basisVec`,
  `Papers.arxiv_2308_00360.basisVec_def`, `Papers.arxiv_2308_00360.isQSAPFeasible_basisVec`,
  `Papers.arxiv_2308_00360.isQSAPOptimal_of_blockChoice`,
  `Papers.arxiv_2308_00360.exists_isQSAPOptimal_subset_posSupport`,
  `Papers.arxiv_2308_00360.exists_isRelaxationOptimal_and_isQSAPOptimal`,
  `Papers.arxiv_2308_00360.isQSAPOptimal_iff_isRelaxationOptimal_and_isQSAPFeasible`,
  `Papers.arxiv_2308_00360.sInf_qsapObj_qsapFeasibleSet_eq_relaxationFeasibleSet`.
- **Deterministic rounding algorithm**: `Papers.arxiv_2308_00360.alg1Step`,
  `Papers.arxiv_2308_00360.alg1Step_def`, `Papers.arxiv_2308_00360.alg1`,
  `Papers.arxiv_2308_00360.alg1_def`, `Papers.arxiv_2308_00360.alg1Steps`,
  `Papers.arxiv_2308_00360.alg1_isQSAPFeasible`,
  `Papers.arxiv_2308_00360.alg1_posSupport_subset`,
  `Papers.arxiv_2308_00360.alg1_isQSAPOptimal`,
  `Papers.arxiv_2308_00360.alg1Steps_le`,
  `Papers.arxiv_2308_00360.exists_isQSAPOptimal_of_isRelaxationOptimal`.

## Source correspondence

Source file: `interactnlmsample.tex` (`arXiv:2308.00360v2`):

- Section 3:
  - Simplex LP rounding and Theorem 1:
    `blockGrad_le_of_isRelaxationOptimal`,
    `qsapObj_blockUpdate_single_eq_of_isRelaxationOptimal`,
    `isRelaxationOptimal_blockUpdate_single`, `basisVec`, `isQSAPFeasible_basisVec`,
    `isQSAPOptimal_of_blockChoice`, `exists_isQSAPOptimal_subset_posSupport`,
    `exists_isRelaxationOptimal_and_isQSAPOptimal`,
    `isQSAPOptimal_iff_isRelaxationOptimal_and_isQSAPFeasible`,
    `sInf_qsapObj_qsapFeasibleSet_eq_relaxationFeasibleSet`.
  - Rounding procedure and Remark 2 (lines 322–324):
    `alg1Step`, `alg1`, `alg1Steps`, `alg1_isQSAPFeasible`, `alg1_posSupport_subset`,
    `alg1_isQSAPOptimal`, `alg1Steps_le`,
    `exists_isQSAPOptimal_of_isRelaxationOptimal`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2308_00360

/-! ### 1. Simplex LP Optimality and Equivalence of QSAP and RQSAP -/

section TheoremOne

variable {ι : Type*} {κ : ι → Type*}

/-- At any relaxation-optimal point `x`, every rotamer `s₀ ∈ blockPosSupport x j` minimizes the
block gradient `blockGrad a B x j` over `κ j`. -/
theorem blockGrad_le_of_isRelaxationOptimal [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationOptimal a B x)
    (j : ι) {s₀ : κ j} (hs₀ : 0 < x ⟨j, s₀⟩) (r : κ j) :
    blockGrad a B x j s₀ ≤ blockGrad a B x j r := by
  classical
  by_contra hlt
  push Not at hlt
  let eps : ℝ := x ⟨j, s₀⟩
  let u : κ j → ℝ := fun t ↦ blockVec x j t + (if t = r then eps else 0) -
    (if t = s₀ then eps else 0)
  have hne : r ≠ s₀ := fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hu_sum : ∑ t, u t = 1 := by
    dsimp [u]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hx.isRelaxationFeasible.sum_eq_one j]
    ring
  have hu_nn : ∀ t, 0 ≤ u t := by
    intro t
    dsimp [u, eps]
    change 0 ≤ (blockVec x j t + if t = r then x ⟨j, s₀⟩ else 0) -
      if t = s₀ then x ⟨j, s₀⟩ else 0
    rw [blockVec_apply]
    by_cases htr : t = r
    · subst htr
      simp only [↓reduceIte, hne]
      linarith [hx.isRelaxationFeasible.nonneg j t, hs₀]
    · by_cases hts : t = s₀
      · subst hts
        simp only [htr, ↓reduceIte, add_zero, sub_self, le_refl]
      · simp only [htr, hts, ↓reduceIte, add_zero, sub_zero]
        exact hx.isRelaxationFeasible.nonneg j t
  have hy_feas : IsRelaxationFeasible (blockUpdate x j u) :=
    isRelaxationFeasible_blockUpdate hx.isRelaxationFeasible j hu_sum hu_nn
  have hopt_le := hx.le_of_isRelaxationFeasible hy_feas
  rw [qsapObj_eq_blockGrad_dot_add_blockRest a hsym hhol x j,
    qsapObj_blockUpdate a hsym hhol] at hopt_le
  have hdot_diff :
      blockGrad a B x j ⬝ᵥ u - blockGrad a B x j ⬝ᵥ blockVec x j =
        eps * (blockGrad a B x j r - blockGrad a B x j s₀) := by
    simp only [dotProduct, u, blockVec_apply]
    have hcalc : (∑ t, blockGrad a B x j t *
        (x ⟨j, t⟩ + (if t = r then eps else 0) - (if t = s₀ then eps else 0))) -
        ∑ t, blockGrad a B x j t * x ⟨j, t⟩ =
        (∑ t, blockGrad a B x j t * (if t = r then eps else 0)) -
          ∑ t, blockGrad a B x j t * (if t = s₀ then eps else 0) := by
      rw [← Finset.sum_sub_distrib]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hcalc]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hstrict : blockGrad a B x j ⬝ᵥ u < blockGrad a B x j ⬝ᵥ blockVec x j := by
    have hneg : eps * (blockGrad a B x j r - blockGrad a B x j s₀) < 0 :=
      mul_neg_of_pos_of_neg hs₀ (sub_neg.mpr hlt)
    linarith
  linarith

/-- Replacing block `j` of a relaxation-optimal vector `x` by the single-rotamer basis vector
`Pi.single s₀ (1 : ℝ)` for any `s₀` with `0 < x ⟨j, s₀⟩` leaves the objective unchanged. -/
theorem qsapObj_blockUpdate_single_eq_of_isRelaxationOptimal [DecidableEq ι] [Fintype ι]
    [∀ i, Fintype (κ i)] {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationOptimal a B x)
    (j : ι) [DecidableEq (κ j)] {s₀ : κ j} (hs₀ : 0 < x ⟨j, s₀⟩) :
    qsapObj a B (blockUpdate x j (Pi.single s₀ (1 : ℝ))) = qsapObj a B x := by
  have hfeas := isRelaxationFeasible_blockUpdate_single hx.isRelaxationFeasible j s₀
  have hge : qsapObj a B x ≤ qsapObj a B (blockUpdate x j (Pi.single s₀ (1 : ℝ))) :=
    hx.le_of_isRelaxationFeasible hfeas
  have hgrad_min : ∀ r : κ j, blockGrad a B x j s₀ ≤ blockGrad a B x j r :=
    blockGrad_le_of_isRelaxationOptimal hsym hhol hx j hs₀
  have hdot_le : blockGrad a B x j ⬝ᵥ (Pi.single s₀ (1 : ℝ)) ≤
      blockGrad a B x j ⬝ᵥ blockVec x j := by
    have hsingle : blockGrad a B x j ⬝ᵥ (Pi.single s₀ (1 : ℝ)) = blockGrad a B x j s₀ := by
      simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsingle]
    calc
      blockGrad a B x j s₀ = blockGrad a B x j s₀ * ∑ r, x ⟨j, r⟩ := by
        rw [hx.isRelaxationFeasible.sum_eq_one j, mul_one]
      _ = ∑ r, blockGrad a B x j s₀ * x ⟨j, r⟩ := Finset.mul_sum _ _ _
      _ ≤ ∑ r, blockGrad a B x j r * x ⟨j, r⟩ := by
        refine Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_right (hgrad_min r) (hx.isRelaxationFeasible.nonneg j r)
      _ = blockGrad a B x j ⬝ᵥ blockVec x j := rfl
  have hle : qsapObj a B (blockUpdate x j (Pi.single s₀ (1 : ℝ))) ≤ qsapObj a B x := by
    rw [qsapObj_blockUpdate a hsym hhol, qsapObj_eq_blockGrad_dot_add_blockRest a hsym hhol x j]
    linarith
  exact le_antisymm hle hge

/-- Replacing block `j` of a relaxation-optimal vector `x` by `Pi.single s₀ (1 : ℝ)` for any
`s₀` with `0 < x ⟨j, s₀⟩` preserves relaxation optimality. -/
theorem isRelaxationOptimal_blockUpdate_single [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationOptimal a B x)
    (j : ι) [DecidableEq (κ j)] {s₀ : κ j} (hs₀ : 0 < x ⟨j, s₀⟩) :
    IsRelaxationOptimal a B (blockUpdate x j (Pi.single s₀ (1 : ℝ))) := by
  refine ⟨isRelaxationFeasible_blockUpdate_single hx.isRelaxationFeasible j s₀, fun y hy ↦ ?_⟩
  rw [qsapObj_blockUpdate_single_eq_of_isRelaxationOptimal hsym hhol hx j hs₀]
  exact hx.le_of_isRelaxationFeasible hy

/-- Binary block-basis vector assigning `1` to `sel i` in each block `i` and `0` elsewhere. -/
def basisVec [∀ i, DecidableEq (κ i)] (sel : (i : ι) → κ i) : (Σ i, κ i) → ℝ :=
  fun p ↦ if p.2 = sel p.1 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2308_00360.basisVec`. -/
theorem basisVec_def [∀ i, DecidableEq (κ i)] (sel : (i : ι) → κ i) :
    basisVec sel = fun p : Σ i, κ i ↦ if p.2 = sel p.1 then (1 : ℝ) else 0 := rfl

/-- Coordinate evaluation of `Papers.arxiv_2308_00360.basisVec`. -/
@[simp, grind =]
lemma basisVec_apply [∀ i, DecidableEq (κ i)] (sel : (i : ι) → κ i) (p : Σ i, κ i) :
    basisVec sel p = if p.2 = sel p.1 then 1 else 0 := rfl

/-- Every `basisVec sel` is QSAP-feasible. -/
theorem isQSAPFeasible_basisVec [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (sel : (i : ι) → κ i) :
    IsQSAPFeasible (basisVec sel) :=
  isQSAPFeasible_of_choice sel

private theorem isRelaxationOptimal_roundSet [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationOptimal a B x)
    (sel : (i : ι) → κ i) (hsel : ∀ i, 0 < x ⟨i, sel i⟩) (S : Finset ι) :
    let y : (Σ i, κ i) → ℝ := fun p ↦ if p.1 ∈ S then basisVec sel p else x p
    IsRelaxationOptimal a B y ∧ qsapObj a B y = qsapObj a B x := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨hx, ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte]
  | @insert j S hj ih =>
    intro y
    let yprev : (Σ i, κ i) → ℝ := fun p ↦ if p.1 ∈ S then basisVec sel p else x p
    have hyprev_opt : IsRelaxationOptimal a B yprev := ih.1
    have hyprev_obj : qsapObj a B yprev = qsapObj a B x := ih.2
    have hy_eq : y = blockUpdate yprev j (Pi.single (sel j) (1 : ℝ)) := by
      ext ⟨i, r⟩
      by_cases hij : i = j
      · subst hij
        rw [blockUpdate_same]
        simp only [y, Finset.mem_insert, true_or, ↓reduceIte, basisVec_apply, Pi.single_apply]
      · rw [blockUpdate_ne yprev hij]
        simp only [y, yprev, Finset.mem_insert, hij, false_or]
    have hyprev_j : 0 < yprev ⟨j, sel j⟩ := by
      simp only [yprev, hj, ↓reduceIte]
      exact hsel j
    rw [hy_eq]
    refine ⟨isRelaxationOptimal_blockUpdate_single hsym hhol hyprev_opt j hyprev_j, ?_⟩
    rw [qsapObj_blockUpdate_single_eq_of_isRelaxationOptimal hsym hhol hyprev_opt j hyprev_j,
      hyprev_obj]

/-- Choosing any rotamer `sel i ∈ blockPosSupport x i` from each block of a relaxation-optimal
vector `x` produces a discrete QSAP-optimal and relaxation-optimal solution `basisVec sel` with
the same objective value. -/
theorem isQSAPOptimal_of_blockChoice [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationOptimal a B x)
    (sel : (i : ι) → κ i) (hsel : ∀ i, sel i ∈ blockPosSupport x i) :
    IsRelaxationOptimal a B (basisVec sel) ∧
      IsQSAPOptimal a B (basisVec sel) ∧
      qsapObj a B (basisVec sel) = qsapObj a B x := by
  classical
  have hpos : ∀ i, 0 < x ⟨i, sel i⟩ := fun i ↦ (mem_blockPosSupport_iff.mp (hsel i))
  have hS := isRelaxationOptimal_roundSet hsym hhol hx sel hpos Finset.univ
  have hbasis_eq :
      (fun p : Σ i, κ i ↦ if p.1 ∈ (Finset.univ : Finset ι) then basisVec sel p else x p) =
        basisVec sel := by
    ext p; simp
  rw [hbasis_eq] at hS
  have hqsap_opt : IsQSAPOptimal a B (basisVec sel) :=
    ⟨isQSAPFeasible_basisVec sel, fun y hy ↦
      hS.1.le_of_isRelaxationFeasible hy.isRelaxationFeasible⟩
  exact ⟨hS.1, hqsap_opt, hS.2⟩

/-- Given any relaxation-optimal vector `x`, there exists `xStar` that is both relaxation-optimal
and QSAP-optimal, has `posSupport xStar ⊆ posSupport x`, and preserves the objective value. -/
theorem exists_isQSAPOptimal_subset_posSupport [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationOptimal a B x) :
    ∃ xStar, IsRelaxationOptimal a B xStar ∧ IsQSAPOptimal a B xStar ∧
      qsapObj a B xStar = qsapObj a B x ∧ posSupport xStar ⊆ posSupport x := by
  classical
  have hne : ∀ i, (blockPosSupport x i).Nonempty :=
    fun i ↦ hx.isRelaxationFeasible.blockPosSupport_nonempty i
  choose sel hsel using hne
  obtain ⟨hrel_opt, hqsap_opt, hobj⟩ := isQSAPOptimal_of_blockChoice hsym hhol hx sel hsel
  refine ⟨basisVec sel, hrel_opt, hqsap_opt, hobj, fun ⟨i, r⟩ hp ↦ ?_⟩
  rw [mem_posSupport_iff] at hp ⊢
  rw [basisVec_apply] at hp
  by_cases hrs : r = sel i
  · subst hrs
    exact mem_blockPosSupport_iff.mp (hsel i)
  · simp [hrs] at hp

/-- Exact equivalence of continuous relaxation and discrete QSAP: under symmetry and
block-hollowness of `B`, there exists an optimal solution `xStar` of the continuous relaxation with
`l0Norm xStar = Fintype.card ι`, which is also an optimal solution of the discrete QSAP. -/
theorem exists_isRelaxationOptimal_and_isQSAPOptimal [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, Nonempty (κ i)] {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B) :
    ∃ xStar, IsRelaxationOptimal a B xStar ∧ l0Norm xStar = Fintype.card ι ∧
      IsQSAPOptimal a B xStar := by
  obtain ⟨x, hx⟩ := exists_isRelaxationOptimal a B (ι := ι) (κ := κ)
  obtain ⟨xStar, hrel, hqsap, -, -⟩ := exists_isQSAPOptimal_subset_posSupport hsym hhol hx
  have hl0 := (isQSAPFeasible_iff_isRelaxationFeasible_and_l0Norm_eq.mp hqsap.isQSAPFeasible).2
  exact ⟨xStar, hrel, hl0, hqsap⟩

/-- Under symmetry and block-hollowness of `B`, a vector is QSAP-optimal if and only if it is
both relaxation-optimal and QSAP-feasible. -/
theorem isQSAPOptimal_iff_isRelaxationOptimal_and_isQSAPFeasible [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, Nonempty (κ i)] {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B) {x : (Σ i, κ i) → ℝ} :
    IsQSAPOptimal a B x ↔ IsRelaxationOptimal a B x ∧ IsQSAPFeasible x := by
  constructor
  · intro hx
    obtain ⟨xStar, hrel_star, -, hqsap_star⟩ :=
      exists_isRelaxationOptimal_and_isQSAPOptimal hsym hhol (a := a)
    have heq : qsapObj a B x = qsapObj a B xStar :=
      le_antisymm (hx.le_of_isQSAPFeasible hqsap_star.isQSAPFeasible)
        (hqsap_star.le_of_isQSAPFeasible hx.isQSAPFeasible)
    refine ⟨⟨hx.isQSAPFeasible.isRelaxationFeasible, fun y hy ↦ ?_⟩, hx.isQSAPFeasible⟩
    rw [heq]
    exact hrel_star.le_of_isRelaxationFeasible hy
  · rintro ⟨hrel, hfeas⟩
    exact ⟨hfeas, fun y hy ↦ hrel.le_of_isRelaxationFeasible hy.isRelaxationFeasible⟩

/-- Exact relaxation value equivalence: the infimum of `qsapObj a B` over `qsapFeasibleSet`
equals its infimum over `relaxationFeasibleSet`. -/
theorem sInf_qsapObj_qsapFeasibleSet_eq_relaxationFeasibleSet [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, Nonempty (κ i)] {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B) :
    sInf (qsapObj a B '' qsapFeasibleSet) = sInf (qsapObj a B '' relaxationFeasibleSet) := by
  obtain ⟨xStar, hrel_star, -, hqsap_star⟩ :=
    exists_isRelaxationOptimal_and_isQSAPOptimal hsym hhol (a := a)
  have h1 : sInf (qsapObj a B '' qsapFeasibleSet) = qsapObj a B xStar := by
    refine le_antisymm ?_ ?_
    · exact csInf_le (finite_qsapFeasibleSet.image _).bddBelow
        ⟨xStar, hqsap_star.isQSAPFeasible, rfl⟩
    · refine le_csInf ⟨qsapObj a B xStar, xStar, hqsap_star.isQSAPFeasible, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hqsap_star.le_of_isQSAPFeasible hy
  have h2 : sInf (qsapObj a B '' relaxationFeasibleSet) = qsapObj a B xStar := by
    refine le_antisymm ?_ ?_
    · have hbdd : BddBelow (qsapObj a B '' relaxationFeasibleSet) := by
        refine ⟨qsapObj a B xStar, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact hrel_star.le_of_isRelaxationFeasible hy
      exact csInf_le hbdd ⟨xStar, hrel_star.isRelaxationFeasible, rfl⟩
    · refine le_csInf ⟨qsapObj a B xStar, xStar, hrel_star.isRelaxationFeasible, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hrel_star.le_of_isRelaxationFeasible hy
  rw [h1, h2]

end TheoremOne

/-! ### 2. Deterministic Rounding Algorithm and Feasibility Preservation -/

section AlgorithmOne

variable {ι : Type*} {κ : ι → Type*}

/-- One step of the iterative blockwise rounding procedure: if `l0Norm x > Fintype.card ι` (some
block `j` has `1 < blockL0Norm x j`), select the first such block `j` under `LinearOrder ι` and
pick a positive-support index `s₀ ∈ blockPosSupport x j`, replacing block `j` with `Pi.single s₀ 1`.
-/
noncomputable def alg1Step [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (x : (Σ i, κ i) → ℝ) : (Σ i, κ i) → ℝ :=
  let blocks : Finset ι := Finset.univ.filter fun i ↦ 1 < blockL0Norm x i
  if hblocks : blocks.Nonempty then
    let j := blocks.min' hblocks
    if hpos : (blockPosSupport x j).Nonempty then
      blockUpdate x j (Pi.single hpos.choose (1 : ℝ))
    else x
  else x

/-- Definitional unfolding of `Papers.arxiv_2308_00360.alg1Step`. -/
theorem alg1Step_def [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (x : (Σ i, κ i) → ℝ) :
    alg1Step x =
      let blocks : Finset ι := Finset.univ.filter fun i ↦ 1 < blockL0Norm x i
      if hblocks : blocks.Nonempty then
        let j := blocks.min' hblocks
        if hpos : (blockPosSupport x j).Nonempty then
          blockUpdate x j (Pi.single hpos.choose (1 : ℝ))
        else x
      else x := rfl

private lemma fractionalBlocks_nonempty [Fintype ι] [∀ i, Fintype (κ i)]
    {x : (Σ i, κ i) → ℝ} (hl0 : Fintype.card ι < l0Norm x) :
    (Finset.univ.filter fun i : ι ↦ 1 < blockL0Norm x i).Nonempty := by
  by_contra hne
  have hle1 : ∀ i : ι, blockL0Norm x i ≤ 1 := by
    intro i
    by_contra hgt
    push Not at hgt
    exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩⟩
  have hsum_le : l0Norm x ≤ Fintype.card ι := by
    rw [l0Norm_eq_sum_blockL0Norm]
    calc
      ∑ i : ι, blockL0Norm x i ≤ ∑ _i : ι, (1 : ℕ) := Finset.sum_le_sum fun i _ ↦ hle1 i
      _ = Fintype.card ι := by simp
  omega

private theorem l0Norm_alg1Step_lt [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] {x : (Σ i, κ i) → ℝ}
    (hx : IsRelaxationFeasible x) (hl0 : Fintype.card ι < l0Norm x) :
    l0Norm (alg1Step x) < l0Norm x := by
  have hex : (Finset.univ.filter fun i : ι ↦ 1 < blockL0Norm x i).Nonempty :=
    fractionalBlocks_nonempty hl0
  rw [alg1Step_def]
  simp only [hex, ↓reduceDIte]
  set j := (Finset.univ.filter fun i ↦ 1 < blockL0Norm x i).min' hex
  have hj_mem : j ∈ Finset.univ.filter fun i ↦ 1 < blockL0Norm x i := Finset.min'_mem _ hex
  have hj_gt : 1 < blockL0Norm x j := (Finset.mem_filter.mp hj_mem).2
  have hpos : (blockPosSupport x j).Nonempty := hx.blockPosSupport_nonempty j
  simp only [hpos, ↓reduceDIte]
  exact l0Norm_blockUpdate_single_lt hj_gt hpos.choose

/-- Iterative blockwise rounding procedure starting from `x : (Σ i, κ i) → ℝ`. -/
noncomputable def alg1 [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (x : (Σ i, κ i) → ℝ) : (Σ i, κ i) → ℝ :=
  @ite _ (IsRelaxationFeasible x ∧ Fintype.card ι < l0Norm x) (Classical.propDecidable _)
    (if _hlt : l0Norm (alg1Step x) < l0Norm x then alg1 (alg1Step x) else x) x
termination_by l0Norm x
decreasing_by exact _hlt

/-- Definitional unfolding of `Papers.arxiv_2308_00360.alg1`. -/
theorem alg1_def [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (x : (Σ i, κ i) → ℝ) :
    alg1 x =
      @ite _ (IsRelaxationFeasible x ∧ Fintype.card ι < l0Norm x) (Classical.propDecidable _)
        (if _hlt : l0Norm (alg1Step x) < l0Norm x then alg1 (alg1Step x) else x) x := by
  conv_lhs => rw [alg1]

/-- Number of rounding steps executed by `alg1` starting from `x`. -/
noncomputable def alg1Steps [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (x : (Σ i, κ i) → ℝ) : ℕ :=
  @ite _ (IsRelaxationFeasible x ∧ Fintype.card ι < l0Norm x) (Classical.propDecidable _)
    (if _hlt : l0Norm (alg1Step x) < l0Norm x then alg1Steps (alg1Step x) + 1 else 0) 0
termination_by l0Norm x
decreasing_by exact _hlt

/-- Number of blocks with `blockL0Norm x i > 1`. -/
private noncomputable def fractionalBlockCount [∀ i, Fintype (κ i)] [Fintype ι]
    (x : (Σ i, κ i) → ℝ) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ 1 < blockL0Norm x i).card

private theorem alg1Step_preserves_feasibility [LinearOrder ι] [Fintype ι]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {x : (Σ i, κ i) → ℝ}
    (hx : IsRelaxationFeasible x) :
    IsRelaxationFeasible (alg1Step x) := by
  rw [alg1Step_def]
  dsimp only
  split_ifs with hblocks hpos
  · exact isRelaxationFeasible_blockUpdate_single hx _ hpos.choose
  · exact hx
  · exact hx

private theorem alg1Step_posSupport_subset [LinearOrder ι] [Fintype ι]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {x : (Σ i, κ i) → ℝ} :
    posSupport (alg1Step x) ⊆ posSupport x := by
  rw [alg1Step_def]
  dsimp only
  split_ifs with hblocks hpos
  · set j := (Finset.univ.filter fun i ↦ 1 < blockL0Norm x i).min' hblocks
    intro ⟨i, r⟩ hr
    rw [mem_posSupport_iff] at hr ⊢
    by_cases hij : i = j
    · subst hij
      rw [blockUpdate_same] at hr
      by_cases hrs : r = hpos.choose
      · subst hrs
        exact mem_blockPosSupport_iff.mp hpos.choose_spec
      · simp [hrs] at hr
    · rwa [blockUpdate_ne x hij] at hr
  · exact Set.Subset.rfl
  · exact Set.Subset.rfl

private theorem fractionalBlockCount_alg1Step_lt [LinearOrder ι] [Fintype ι]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {x : (Σ i, κ i) → ℝ}
    (hx : IsRelaxationFeasible x) (hl0 : Fintype.card ι < l0Norm x) :
    fractionalBlockCount (alg1Step x) < fractionalBlockCount x := by
  have hex : (Finset.univ.filter fun i : ι ↦ 1 < blockL0Norm x i).Nonempty :=
    fractionalBlocks_nonempty hl0
  rw [fractionalBlockCount, fractionalBlockCount, alg1Step_def]
  simp only [hex, ↓reduceDIte]
  set j := (Finset.univ.filter fun i ↦ 1 < blockL0Norm x i).min' hex
  have hpos : (blockPosSupport x j).Nonempty := hx.blockPosSupport_nonempty j
  simp only [hpos, ↓reduceDIte]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · have hj_mem : j ∈ Finset.univ.filter fun i ↦ 1 < blockL0Norm x i :=
      Finset.min'_mem _ hex
    refine ⟨j, hj_mem, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockL0Norm_blockUpdate_single,
      not_lt, le_refl]
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases eq_or_ne i j with rfl | hij
    · rw [blockL0Norm_blockUpdate_single] at hi
      omega
    · rwa [blockL0Norm_blockUpdate_ne x hij] at hi

/-- For any relaxation-feasible vector `x`, the rounded vector `alg1 x` is QSAP-feasible. -/
theorem alg1_isQSAPFeasible [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationFeasible x) :
    IsQSAPFeasible (alg1 x) := by
  classical
  rw [alg1_def]
  split_ifs with hcond hlt
  · exact alg1_isQSAPFeasible (alg1Step_preserves_feasibility hx)
  · exact absurd (l0Norm_alg1Step_lt hx hcond.2) hlt
  · rw [isQSAPFeasible_iff_isRelaxationFeasible_and_l0Norm_eq]
    have hl0_ge := hx.l0Norm_ge
    have hl0_le : l0Norm x ≤ Fintype.card ι := by
      by_contra hgt
      push Not at hgt
      exact hcond ⟨hx, hgt⟩
    exact ⟨hx, le_antisymm hl0_le hl0_ge⟩
termination_by l0Norm x

/-- Iterative blockwise rounding never introduces new positive coordinates:
`posSupport (alg1 x) ⊆ posSupport x`. -/
theorem alg1_posSupport_subset [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (x : (Σ i, κ i) → ℝ) :
    posSupport (alg1 x) ⊆ posSupport x := by
  classical
  rw [alg1_def]
  split_ifs with hcond hlt
  · exact (alg1_posSupport_subset (alg1Step x)).trans alg1Step_posSupport_subset
  · exact Set.Subset.rfl
  · exact Set.Subset.rfl
termination_by l0Norm x

/-- For any relaxation-optimal input `x` when `B` is symmetric and block-hollow, `alg1 x` is
both QSAP-optimal and relaxation-optimal with `qsapObj a B (alg1 x) = qsapObj a B x`. -/
theorem alg1_isQSAPOptimal [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationOptimal a B x) :
    IsRelaxationOptimal a B (alg1 x) ∧ IsQSAPOptimal a B (alg1 x) ∧
      qsapObj a B (alg1 x) = qsapObj a B x := by
  classical
  rw [alg1_def]
  split_ifs with hcond hlt
  · have hstep_opt : IsRelaxationOptimal a B (alg1Step x) ∧
        qsapObj a B (alg1Step x) = qsapObj a B x := by
      rw [alg1Step_def]
      have hex : (Finset.univ.filter fun i : ι ↦ 1 < blockL0Norm x i).Nonempty :=
        fractionalBlocks_nonempty hcond.2
      simp only [hex, ↓reduceDIte]
      set j := (Finset.univ.filter fun i ↦ 1 < blockL0Norm x i).min' hex
      have hpos : (blockPosSupport x j).Nonempty :=
        hx.isRelaxationFeasible.blockPosSupport_nonempty j
      simp only [hpos, ↓reduceDIte]
      have hpos_val : 0 < x ⟨j, hpos.choose⟩ := mem_blockPosSupport_iff.mp hpos.choose_spec
      exact ⟨isRelaxationOptimal_blockUpdate_single hsym hhol hx j hpos_val,
        qsapObj_blockUpdate_single_eq_of_isRelaxationOptimal hsym hhol hx j hpos_val⟩
    obtain ⟨ih1, ih2, ih3⟩ := alg1_isQSAPOptimal hsym hhol hstep_opt.1
    exact ⟨ih1, ih2, ih3.trans hstep_opt.2⟩
  · exact absurd (l0Norm_alg1Step_lt hx.isRelaxationFeasible hcond.2) hlt
  · have hl0 : l0Norm x = Fintype.card ι := by
      have hge := hx.isRelaxationFeasible.l0Norm_ge
      have hle : l0Norm x ≤ Fintype.card ι := by
        by_contra hgt
        push Not at hgt
        exact hcond ⟨hx.isRelaxationFeasible, hgt⟩
      exact le_antisymm hle hge
    have hqsap : IsQSAPFeasible x :=
      isQSAPFeasible_iff_isRelaxationFeasible_and_l0Norm_eq.mpr ⟨hx.isRelaxationFeasible, hl0⟩
    exact ⟨hx, ⟨hqsap, fun y hy ↦ hx.le_of_isRelaxationFeasible hy.isRelaxationFeasible⟩, rfl⟩
termination_by l0Norm x

private theorem alg1Steps_le_fractionalBlockCount [LinearOrder ι] [Fintype ι]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (x : (Σ i, κ i) → ℝ) :
    alg1Steps x ≤ fractionalBlockCount x := by
  classical
  rw [alg1Steps]
  split_ifs with hcond hlt
  · have ih := alg1Steps_le_fractionalBlockCount (alg1Step x)
    have hdrop := fractionalBlockCount_alg1Step_lt hcond.1 hcond.2
    omega
  · exact Nat.zero_le _
  · exact Nat.zero_le _
termination_by l0Norm x

/-- Iterative blockwise rounding terminates in at most `Fintype.card ι` iterations. -/
theorem alg1Steps_le [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (x : (Σ i, κ i) → ℝ) :
    alg1Steps x ≤ Fintype.card ι :=
  le_trans (alg1Steps_le_fractionalBlockCount x) (Finset.card_filter_le _ _ |>.trans (by simp))

/-- Given any relaxation-optimal vector `x` with symmetric block-hollow `B`, there exists a
QSAP-optimal solution `xStar` with the same objective value. -/
theorem exists_isQSAPOptimal_of_isRelaxationOptimal [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationOptimal a B x) :
    ∃ xStar, IsQSAPOptimal a B xStar ∧ qsapObj a B xStar = qsapObj a B x := by
  obtain ⟨xStar, -, hqsap, hobj, -⟩ := exists_isQSAPOptimal_subset_posSupport hsym hhol hx
  exact ⟨xStar, hqsap, hobj⟩

end AlgorithmOne

end Papers.arxiv_2308_00360
