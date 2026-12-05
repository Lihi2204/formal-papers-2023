module

public import Papers.arxiv_2308_00360.Feasibility

/-!
# Quadratic Penalty Subproblem, Attainment, and Geometric Schedules

Lean 4 formalization of the quadratic penalty subproblem and geometric penalty sequence generation
in Section 4 of Yukai Zheng, Weikun Chen, and Qingna Li,
*An Efficient Algorithm for Computational Protein Design Problem*
(`arXiv:2308.00360v1`, 2023-08-01, CC0 1.0, `https://arxiv.org/abs/2308.00360`).

## Main declarations

- **Quadratic penalty subproblem**: `Papers.arxiv_2308_00360.penaltyObj`,
  `Papers.arxiv_2308_00360.continuous_penaltyObj`,
  `Papers.arxiv_2308_00360.penaltyObj_eq_qsapObj_of_isRelaxationFeasible`,
  `Papers.arxiv_2308_00360.qsapObj_le_penaltyObj`,
  `Papers.arxiv_2308_00360.penaltyObj_eq_qsapObj_iff`,
  `Papers.arxiv_2308_00360.IsPenaltyFeasible`,
  `Papers.arxiv_2308_00360.IsRelaxationFeasible.isPenaltyFeasible`,
  `Papers.arxiv_2308_00360.isPenaltyFeasible_zero`,
  `Papers.arxiv_2308_00360.IsPenaltyOptimal`,
  `Papers.arxiv_2308_00360.penaltyObj_lower_bound`,
  `Papers.arxiv_2308_00360.exists_isPenaltyOptimal_of_bound`,
  `Papers.arxiv_2308_00360.exists_isPenaltyOptimal_of_large_penalty`.
- **Geometric penalty schedules and minimizer sequences**:
  `Papers.arxiv_2308_00360.IsGeometricPenaltySeq`,
  `Papers.arxiv_2308_00360.IsGeometricPenaltySeq.eq_mul_pow`,
  `Papers.arxiv_2308_00360.IsGeometricPenaltySeq.pos`,
  `Papers.arxiv_2308_00360.IsGeometricPenaltySeq.tendsto_atTop`,
  `Papers.arxiv_2308_00360.IsPenaltyMinimizerSeq`,
  `Papers.arxiv_2308_00360.exists_isPenaltyMinimizerSeq`.

## Source correspondence

Source file: `interactnlmsample.tex` (`arXiv:2308.00360v1`):

- Section 4, eqs. `\label{penalty}` and `\label{algorithm2}`:
  - Quadratic penalty objective and nonnegativity constraints:
    `penaltyObj`, `IsPenaltyFeasible`, `IsPenaltyOptimal`,
    `exists_isPenaltyOptimal_of_bound`, `exists_isPenaltyOptimal_of_large_penalty`.
  - Geometric penalty sequence and penalty minimizer sequence:
    `IsGeometricPenaltySeq`, `IsPenaltyMinimizerSeq`, `exists_isPenaltyMinimizerSeq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2308_00360

/-! ### 1. Quadratic Penalty Subproblem -/

section PenaltySubproblem

variable {ι : Type*} {κ : ι → Type*}

/-- Quadratic penalty objective
`f(x) + (σ / 2) * ∑ i, (∑ r, x ⟨i, r⟩ - 1) ^ 2` penalizing the block-sum constraints. -/
noncomputable def penaltyObj [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) (σ : ℝ)
    (x : (Σ i, κ i) → ℝ) : ℝ :=
  qsapObj a B x + (σ / 2) * ∑ i, (∑ r, x ⟨i, r⟩ - 1) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2308_00360.penaltyObj`. -/
theorem penaltyObj_def [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) (σ : ℝ)
    (x : (Σ i, κ i) → ℝ) :
    penaltyObj a B σ x = qsapObj a B x + (σ / 2) * ∑ i, (∑ r, x ⟨i, r⟩ - 1) ^ 2 := rfl

/-- The quadratic penalty objective `penaltyObj a B σ` is continuous on `(Σ i, κ i) → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_penaltyObj [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) (σ : ℝ) :
    Continuous (penaltyObj a B σ) := by
  rw [show penaltyObj a B σ =
      fun x ↦ qsapObj a B x + (σ / 2) * ∑ i, (∑ r, x ⟨i, r⟩ - 1) ^ 2
    from funext fun _ ↦ rfl]
  fun_prop

/-- On any relaxation-feasible vector, the quadratic penalty term vanishes and `penaltyObj`
equals `qsapObj`. -/
theorem penaltyObj_eq_qsapObj_of_isRelaxationFeasible [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) (σ : ℝ)
    {x : (Σ i, κ i) → ℝ} (hx : IsRelaxationFeasible x) :
    penaltyObj a B σ x = qsapObj a B x := by
  rw [penaltyObj_def]
  have hzero : (∑ i, (∑ r, x ⟨i, r⟩ - 1) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hx.sum_eq_one i, sub_self, sq_eq_zero_iff]
  rw [hzero, mul_zero, add_zero]

/-- For a nonnegative penalty parameter `0 ≤ σ`, the QSAP objective is bounded above by the
quadratic penalty objective. -/
theorem qsapObj_le_penaltyObj [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (x : (Σ i, κ i) → ℝ) :
    qsapObj a B x ≤ penaltyObj a B σ x := by
  rw [penaltyObj_def]
  have hpen : 0 ≤ (σ / 2) * ∑ i, (∑ r, x ⟨i, r⟩ - 1) ^ 2 :=
    mul_nonneg (div_nonneg hσ (by norm_num)) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

/-- When `0 < σ`, the quadratic penalty objective equals `qsapObj` if and only if every block
sums to `1`. -/
theorem penaltyObj_eq_qsapObj_iff [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) {σ : ℝ} (hσ : 0 < σ)
    (x : (Σ i, κ i) → ℝ) :
    penaltyObj a B σ x = qsapObj a B x ↔ ∀ i, ∑ r, x ⟨i, r⟩ = 1 := by
  rw [penaltyObj_def]
  have hhalf : (σ / 2 : ℝ) ≠ 0 := (half_pos hσ).ne'
  constructor
  · intro h i
    have hmul : (σ / 2) * ∑ j, (∑ r, x ⟨j, r⟩ - 1) ^ 2 = 0 := by linarith
    have hsum : (∑ j, (∑ r, x ⟨j, r⟩ - 1) ^ 2) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hhalf
    have hsq : (∑ r, x ⟨i, r⟩ - 1) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h
    have hzero : (∑ j, (∑ r, x ⟨j, r⟩ - 1) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [h j, sub_self, sq_eq_zero_iff]
    rw [hzero, mul_zero, add_zero]

/-- Nonnegativity feasibility predicate `0 ≤ x` for the quadratic penalty subproblem. -/
def IsPenaltyFeasible (x : (Σ i, κ i) → ℝ) : Prop :=
  ∀ p, 0 ≤ x p

/-- Definitional unfolding of `Papers.arxiv_2308_00360.IsPenaltyFeasible`. -/
theorem isPenaltyFeasible_def (x : (Σ i, κ i) → ℝ) :
    IsPenaltyFeasible x = (∀ p, 0 ≤ x p) := rfl

/-- Characterization of `Papers.arxiv_2308_00360.IsPenaltyFeasible`. -/
@[simp, grind =]
lemma isPenaltyFeasible_iff {x : (Σ i, κ i) → ℝ} :
    IsPenaltyFeasible x ↔ ∀ p, 0 ≤ x p := Iff.rfl

/-- Every entry of a penalty-feasible vector is nonnegative. -/
lemma IsPenaltyFeasible.nonneg {x : (Σ i, κ i) → ℝ} (hx : IsPenaltyFeasible x)
    (p : Σ i, κ i) : 0 ≤ x p :=
  hx p

/-- Every relaxation-feasible vector is penalty-feasible. -/
theorem IsRelaxationFeasible.isPenaltyFeasible [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ}
    (hx : IsRelaxationFeasible x) : IsPenaltyFeasible x :=
  fun p ↦ hx.nonneg p.1 p.2

/-- The zero vector is penalty-feasible. -/
theorem isPenaltyFeasible_zero : IsPenaltyFeasible (0 : (Σ i, κ i) → ℝ) :=
  fun _ ↦ le_rfl

/-- Global optimality predicate for the quadratic penalty subproblem on `0 ≤ x`. -/
def IsPenaltyOptimal [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) (σ : ℝ)
    (x : (Σ i, κ i) → ℝ) : Prop :=
  IsPenaltyFeasible x ∧ ∀ y, IsPenaltyFeasible y → penaltyObj a B σ x ≤ penaltyObj a B σ y

/-- Definitional unfolding of `Papers.arxiv_2308_00360.IsPenaltyOptimal`. -/
theorem isPenaltyOptimal_def [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) (σ : ℝ)
    (x : (Σ i, κ i) → ℝ) :
    IsPenaltyOptimal a B σ x =
      (IsPenaltyFeasible x ∧ ∀ y, IsPenaltyFeasible y → penaltyObj a B σ x ≤ penaltyObj a B σ y) :=
  rfl

/-- Characterization of `Papers.arxiv_2308_00360.IsPenaltyOptimal`. -/
@[simp, grind =]
lemma isPenaltyOptimal_iff [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ} {σ : ℝ}
    {x : (Σ i, κ i) → ℝ} :
    IsPenaltyOptimal a B σ x ↔
      IsPenaltyFeasible x ∧ ∀ y, IsPenaltyFeasible y → penaltyObj a B σ x ≤ penaltyObj a B σ y :=
  Iff.rfl

/-- A penalty-optimal vector is penalty-feasible. -/
lemma IsPenaltyOptimal.isPenaltyFeasible [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ} {σ : ℝ}
    {x : (Σ i, κ i) → ℝ} (hx : IsPenaltyOptimal a B σ x) :
    IsPenaltyFeasible x :=
  hx.1

/-- A penalty-optimal vector minimizes `penaltyObj` over all penalty-feasible vectors. -/
lemma IsPenaltyOptimal.le_of_isPenaltyFeasible [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ} {σ : ℝ}
    {x : (Σ i, κ i) → ℝ} (hx : IsPenaltyOptimal a B σ x)
    {y : (Σ i, κ i) → ℝ} (hy : IsPenaltyFeasible y) :
    penaltyObj a B σ x ≤ penaltyObj a B σ y :=
  hx.2 y hy

/-- Coercivity lower bound on `penaltyObj` in terms of the block sums `s_i = ∑ r, y ⟨i, r⟩`. -/
theorem penaltyObj_lower_bound [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ)
    {M A σ : ℝ} (hM : 0 ≤ M) (hB : ∀ p q, |B p q| ≤ M)
    (ha : ∀ p, |a p| ≤ A)
    {y : (Σ i, κ i) → ℝ} (hy : IsPenaltyFeasible y) :
    ∑ i : ι, (((σ - (Fintype.card ι : ℝ) * M) / 2) * (∑ r, y ⟨i, r⟩) ^ 2 -
        (σ + A) * (∑ r, y ⟨i, r⟩) + σ / 2) ≤
      penaltyObj a B σ y := by
  let s : ι → ℝ := fun i ↦ ∑ r, y ⟨i, r⟩
  have hsum_eq : ∑ p, y p = ∑ i, s i := Fintype.sum_sigma y
  have hquad_abs : |y ⬝ᵥ (B *ᵥ y)| ≤ M * (∑ i, s i) ^ 2 := by
    calc
      |y ⬝ᵥ (B *ᵥ y)| = |∑ p, y p * ∑ q, B p q * y q| := rfl
      _ ≤ ∑ p, |y p * ∑ q, B p q * y q| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p, y p * |∑ q, B p q * y q| := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hy.nonneg p)]
      _ ≤ ∑ p, y p * ∑ q, |B p q * y q| := by
        refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          (Finset.abs_sum_le_sum_abs _ _) (hy.nonneg p)
      _ ≤ ∑ p, y p * ∑ q, M * y q := by
        refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun q _ ↦ ?_) (hy.nonneg p)
        rw [abs_mul, abs_of_nonneg (hy.nonneg q)]
        exact mul_le_mul_of_nonneg_right (hB p q) (hy.nonneg q)
      _ = M * (∑ p, y p) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring
      _ = M * (∑ i, s i) ^ 2 := by rw [hsum_eq]
  have hcs : (∑ i, s i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (s i) ^ 2 := by
    have hsq_nonneg : 0 ≤ ∑ i : ι, ∑ j : ι, (s i - s j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hid : ∑ i : ι, ∑ j : ι, (s i - s j) ^ 2 =
        2 * ((Fintype.card ι : ℝ) * ∑ i, (s i) ^ 2 - (∑ i, s i) ^ 2) := by
      have h1 : ∑ i : ι, ∑ j : ι, (s i - s j) ^ 2 =
          (∑ i : ι, ∑ _j : ι, (s i) ^ 2) - 2 * (∑ i : ι, ∑ j : ι, s i * s j) +
          (∑ _i : ι, ∑ j : ι, (s j) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
          mul_assoc]
      have ha : (∑ i : ι, ∑ _j : ι, (s i) ^ 2) = (Fintype.card ι : ℝ) * ∑ i, (s i) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      have hb : (∑ _i : ι, ∑ j : ι, (s j) ^ 2) = (Fintype.card ι : ℝ) * ∑ j, (s j) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hc : (∑ i : ι, ∑ j : ι, s i * s j) = (∑ i, s i) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [h1, ha, hb, hc]; ring
    linarith
  have hquad : -((Fintype.card ι : ℝ) * M / 2) * ∑ i, (s i) ^ 2 ≤
      (1 / 2 : ℝ) * (y ⬝ᵥ (B *ᵥ y)) := by
    have h1 := neg_le_of_abs_le hquad_abs
    have h2 : M * (∑ i, s i) ^ 2 ≤ M * ((Fintype.card ι : ℝ) * ∑ i, (s i) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs hM
    linarith
  have hlin_abs : |a ⬝ᵥ y| ≤ A * ∑ i, s i := by
    calc
      |a ⬝ᵥ y| = |∑ p, a p * y p| := rfl
      _ ≤ ∑ p, |a p * y p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, A * y p := Finset.sum_le_sum fun p _ ↦ by
        rw [abs_mul, abs_of_nonneg (hy.nonneg p)]
        exact mul_le_mul_of_nonneg_right (ha p) (hy.nonneg p)
      _ = A * ∑ i, s i := by rw [← Finset.mul_sum, hsum_eq]
  have hlin : -A * ∑ i, s i ≤ a ⬝ᵥ y := by
    have habs := neg_le_of_abs_le hlin_abs
    linarith
  have hpen_eq : (σ / 2) * ∑ i, (s i - 1) ^ 2 =
      ∑ i, ((σ / 2) * (s i) ^ 2 - σ * s i + σ / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [penaltyObj_def, qsapObj_def]
  change (∑ i, (((σ - (Fintype.card ι : ℝ) * M) / 2) * (s i) ^ 2 - (σ + A) * s i + σ / 2)) ≤
    (1 / 2 : ℝ) * (y ⬝ᵥ (B *ᵥ y)) + a ⬝ᵥ y + (σ / 2) * ∑ i, (s i - 1) ^ 2
  rw [hpen_eq]
  have hsplit : ∑ i, (((σ - (Fintype.card ι : ℝ) * M) / 2) * (s i) ^ 2 - (σ + A) * s i + σ / 2) =
      -((Fintype.card ι : ℝ) * M / 2) * ∑ i, (s i) ^ 2 + (-A * ∑ i, s i) +
      ∑ i, ((σ / 2) * (s i) ^ 2 - σ * s i + σ / 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsum1 : ∑ i : ι, (σ - (Fintype.card ι : ℝ) * M) / 2 * (s i) ^ 2 =
        -((Fintype.card ι : ℝ) * M / 2) * ∑ i, (s i) ^ 2 + ∑ i, (σ / 2) * (s i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 : ∑ i : ι, (σ + A) * s i = A * ∑ i, s i + ∑ i, σ * s i := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum1, hsum2]; ring
  rw [hsplit]
  linarith

/-- Whenever `σ` strictly exceeds `(Fintype.card ι : ℝ) * M` for an entrywise bound `M ≥ 0` on
`B`, the quadratic penalty subproblem attains a global minimum on `0 ≤ x`. -/
theorem exists_isPenaltyOptimal_of_bound [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ)
    {M σ : ℝ} (hM : 0 ≤ M) (hB : ∀ p q, |B p q| ≤ M)
    (hσ : (Fintype.card ι : ℝ) * M < σ) :
    ∃ x, IsPenaltyOptimal a B σ x := by
  classical
  by_cases hι : IsEmpty ι
  · refine ⟨0, isPenaltyFeasible_zero, fun y _ ↦ ?_⟩
    have hy0 : y = 0 := funext fun p ↦ (IsEmpty.false p.1).elim
    subst hy0
    exact le_rfl
  · rw [not_isEmpty_iff] at hι
    have hσ_pos : 0 < σ := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hM) hσ
    let A : ℝ := ∑ p, |a p|
    have ha : ∀ p, |a p| ≤ A := fun p ↦
      Finset.single_le_sum (fun q _ ↦ abs_nonneg (a q)) (Finset.mem_univ p)
    let c : ℝ := (σ - (Fintype.card ι : ℝ) * M) / 2
    have hc : 0 < c := by dsimp [c]; linarith
    let b : ℝ := σ + A
    let C₀ : ℝ := penaltyObj a B σ 0
    let K_quad : ℝ := b ^ 2 / (4 * c)
    let R : ℝ := max ((b + 1) / c) ((Fintype.card ι : ℝ) * K_quad + |C₀| + 1)
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun p _ ↦ abs_nonneg (a p)
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hK_quad : 0 ≤ K_quad := div_nonneg (sq_nonneg b) (by positivity)
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let box : Set ((Σ i, κ i) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 R
    have hzero_mem : (0 : (Σ i, κ i) → ℝ) ∈ box := fun _ _ ↦ ⟨le_rfl, hR_pos.le⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
      ⟨0, hzero_mem⟩ (continuous_penaltyObj a B σ).continuousOn
    refine ⟨x₀, fun p ↦ (hx₀_mem p (Set.mem_univ p)).1, fun y hy ↦ ?_⟩
    by_cases hy_box : y ∈ box
    · exact hx₀_min hy_box
    · have hgt : ∃ p, R < y p := by
        by_contra hnot; push Not at hnot; exact hy_box fun p _ ↦ ⟨hy.nonneg p, hnot p⟩
      obtain ⟨p₀, hp₀⟩ := hgt
      let s : ι → ℝ := fun i ↦ ∑ r, y ⟨i, r⟩
      have hsi₀ : R < s p₀.1 := lt_of_lt_of_le hp₀
        (Finset.single_le_sum (fun r _ ↦ hy.nonneg ⟨p₀.1, r⟩) (Finset.mem_univ p₀.2))
      have hquad_term : ∀ j : ι, -K_quad ≤ c * (s j) ^ 2 - b * s j + σ / 2 := fun j ↦ by
        have hsq : 0 ≤ c * (s j - b / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
        have hid : c * (s j) ^ 2 - b * s j + K_quad = c * (s j - b / (2 * c)) ^ 2 := by
          dsimp [K_quad]; field_simp; ring
        linarith
      have hbig : (Fintype.card ι : ℝ) * K_quad + |C₀| < c * (s p₀.1) ^ 2 - b * s p₀.1 + σ / 2 := by
        have h1 : (b + 1) / c < s p₀.1 := lt_of_le_of_lt (le_max_left _ _) hsi₀
        have h2 : 1 < c * s p₀.1 - b := by have := (div_lt_iff₀ hc).mp h1; linarith
        have h3 : s p₀.1 < (c * s p₀.1 - b) * s p₀.1 :=
          lt_mul_of_one_lt_left (lt_trans hR_pos hsi₀) h2
        have h4 : (Fintype.card ι : ℝ) * K_quad + |C₀| + 1 ≤ R := le_max_right _ _
        have h6 : (c * s p₀.1 - b) * s p₀.1 = c * (s p₀.1) ^ 2 - b * s p₀.1 := by ring
        linarith
      have hrest : -(((Fintype.card ι : ℝ) - 1) * K_quad) ≤
          ∑ j ∈ Finset.univ.erase p₀.1, (c * (s j) ^ 2 - b * s j + σ / 2) := by
        have hsum_le := Finset.sum_le_sum (s := Finset.univ.erase p₀.1) (f := fun _ ↦ -K_quad)
          (g := fun j ↦ c * (s j) ^ 2 - b * s j + σ / 2) fun j _ ↦ hquad_term j
        have hcard : ((Finset.univ.erase p₀.1 : Finset ι).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p₀.1), Finset.card_univ,
            Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨p₀.1⟩)]
          norm_num
        rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum_le
        linarith
      have hsum_gt : C₀ < ∑ j : ι, (c * (s j) ^ 2 - b * s j + σ / 2) := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c * (s j) ^ 2 - b * s j + σ / 2)
          (Finset.mem_univ p₀.1)]
        linarith [le_abs_self C₀]
      exact le_trans (hx₀_min hzero_mem)
        (le_trans hsum_gt.le (penaltyObj_lower_bound a B (σ := σ) hM hB ha hy))

/-- For every QSAP instance `(a, B)`, there exists a threshold `σ₀ > 0` above which the quadratic
penalty subproblem attains a global minimum on `0 ≤ x`. -/
theorem exists_isPenaltyOptimal_of_large_penalty [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) :
    ∃ σ₀ > 0, ∀ σ, σ₀ ≤ σ → ∃ x, IsPenaltyOptimal a B σ x := by
  let M : ℝ := ∑ p, ∑ q, |B p q|
  have hM : 0 ≤ M := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ abs_nonneg _
  have hB : ∀ p q, |B p q| ≤ M := fun p q ↦
    le_trans (Finset.single_le_sum (fun r _ ↦ abs_nonneg (B p r)) (Finset.mem_univ q))
      (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ abs_nonneg (B r s))
        (Finset.mem_univ p))
  refine ⟨(Fintype.card ι : ℝ) * M + 1, by positivity, fun σ hσ ↦ ?_⟩
  exact exists_isPenaltyOptimal_of_bound a B hM hB (by linarith)

end PenaltySubproblem

/-! ### 2. Geometric Penalty Schedules and Minimizer Sequences -/

section GeometricSchedules

variable {ι : Type*} {κ : ι → Type*}

/-- Geometric penalty parameter schedule `σ₀ > 0`, `ρ > 1`, `σ 0 = σ₀`, and
`σ (k + 1) = ρ * σ k`. -/
def IsGeometricPenaltySeq (σ₀ ρ : ℝ) (σ : ℕ → ℝ) : Prop :=
  0 < σ₀ ∧ 1 < ρ ∧ σ 0 = σ₀ ∧ ∀ k, σ (k + 1) = ρ * σ k

/-- Definitional unfolding of `Papers.arxiv_2308_00360.IsGeometricPenaltySeq`. -/
theorem isGeometricPenaltySeq_def (σ₀ ρ : ℝ) (σ : ℕ → ℝ) :
    IsGeometricPenaltySeq σ₀ ρ σ =
      (0 < σ₀ ∧ 1 < ρ ∧ σ 0 = σ₀ ∧ ∀ k, σ (k + 1) = ρ * σ k) := rfl

/-- Characterization of `Papers.arxiv_2308_00360.IsGeometricPenaltySeq`. -/
@[simp, grind =]
lemma isGeometricPenaltySeq_iff {σ₀ ρ : ℝ} {σ : ℕ → ℝ} :
    IsGeometricPenaltySeq σ₀ ρ σ ↔
      0 < σ₀ ∧ 1 < ρ ∧ σ 0 = σ₀ ∧ ∀ k, σ (k + 1) = ρ * σ k := Iff.rfl

/-- Explicit closed form `σ k = σ₀ * ρ ^ k` for a geometric penalty sequence. -/
theorem IsGeometricPenaltySeq.eq_mul_pow {σ₀ ρ : ℝ} {σ : ℕ → ℝ}
    (hσ : IsGeometricPenaltySeq σ₀ ρ σ) (k : ℕ) :
    σ k = σ₀ * ρ ^ k := by
  induction k with
  | zero => simp [hσ.2.2.1]
  | succ k ih => rw [hσ.2.2.2 k, ih, pow_succ]; ring

/-- Every term of a geometric penalty sequence is strictly positive. -/
theorem IsGeometricPenaltySeq.pos {σ₀ ρ : ℝ} {σ : ℕ → ℝ}
    (hσ : IsGeometricPenaltySeq σ₀ ρ σ) (k : ℕ) :
    0 < σ k := by
  rw [hσ.eq_mul_pow k]
  exact mul_pos hσ.1 (pow_pos (lt_trans zero_lt_one hσ.2.1) k)

/-- A geometric penalty sequence with `σ₀ > 0` and `ρ > 1` diverges to `+∞`. -/
theorem IsGeometricPenaltySeq.tendsto_atTop {σ₀ ρ : ℝ} {σ : ℕ → ℝ}
    (hσ : IsGeometricPenaltySeq σ₀ ρ σ) :
    Filter.Tendsto σ Filter.atTop Filter.atTop := by
  have heq : σ = fun k ↦ σ₀ * ρ ^ k := funext hσ.eq_mul_pow
  rw [heq]
  exact Filter.Tendsto.const_mul_atTop hσ.1 (tendsto_pow_atTop_atTop_of_one_lt hσ.2.1)

/-- Predicate asserting that `(σ, x)` is a penalty-minimizer sequence generated by solving the
quadratic penalty subproblem globally at each step with `σ k > 0` and `σ k → +∞`. -/
def IsPenaltyMinimizerSeq [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ)
    (σ : ℕ → ℝ) (x : ℕ → (Σ i, κ i) → ℝ) : Prop :=
  (∀ k, 0 < σ k) ∧ Filter.Tendsto σ Filter.atTop Filter.atTop ∧
    IsPenaltyFeasible (x 0) ∧ ∀ k, IsPenaltyOptimal a B (σ k) (x (k + 1))

/-- Definitional unfolding of `Papers.arxiv_2308_00360.IsPenaltyMinimizerSeq`. -/
theorem isPenaltyMinimizerSeq_def [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ)
    (σ : ℕ → ℝ) (x : ℕ → (Σ i, κ i) → ℝ) :
    IsPenaltyMinimizerSeq a B σ x =
      ((∀ k, 0 < σ k) ∧ Filter.Tendsto σ Filter.atTop Filter.atTop ∧
        IsPenaltyFeasible (x 0) ∧ ∀ k, IsPenaltyOptimal a B (σ k) (x (k + 1))) := rfl

/-- Characterization of `Papers.arxiv_2308_00360.IsPenaltyMinimizerSeq`. -/
@[simp, grind =]
lemma isPenaltyMinimizerSeq_iff [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    {σ : ℕ → ℝ} {x : ℕ → (Σ i, κ i) → ℝ} :
    IsPenaltyMinimizerSeq a B σ x ↔
      (∀ k, 0 < σ k) ∧ Filter.Tendsto σ Filter.atTop Filter.atTop ∧
        IsPenaltyFeasible (x 0) ∧ ∀ k, IsPenaltyOptimal a B (σ k) (x (k + 1)) := Iff.rfl

/-- Every penalty parameter in a penalty-minimizer sequence is strictly positive. -/
lemma IsPenaltyMinimizerSeq.sigma_pos [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    {σ : ℕ → ℝ} {x : ℕ → (Σ i, κ i) → ℝ} (h : IsPenaltyMinimizerSeq a B σ x) (k : ℕ) :
    0 < σ k :=
  h.1 k

/-- The penalty parameters in a penalty-minimizer sequence diverge to `+∞`. -/
lemma IsPenaltyMinimizerSeq.sigma_tendsto_atTop [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    {σ : ℕ → ℝ} {x : ℕ → (Σ i, κ i) → ℝ} (h : IsPenaltyMinimizerSeq a B σ x) :
    Filter.Tendsto σ Filter.atTop Filter.atTop :=
  h.2.1

/-- The initial point of a penalty-minimizer sequence is penalty-feasible. -/
lemma IsPenaltyMinimizerSeq.isPenaltyFeasible_zero [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    {σ : ℕ → ℝ} {x : ℕ → (Σ i, κ i) → ℝ} (h : IsPenaltyMinimizerSeq a B σ x) :
    IsPenaltyFeasible (x 0) :=
  h.2.2.1

/-- Each iterate `x (k + 1)` of a penalty-minimizer sequence is globally penalty-optimal at `σ k`.
-/
lemma IsPenaltyMinimizerSeq.isPenaltyOptimal_succ [Fintype ι] [∀ i, Fintype (κ i)]
    {a : (Σ i, κ i) → ℝ} {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    {σ : ℕ → ℝ} {x : ℕ → (Σ i, κ i) → ℝ} (h : IsPenaltyMinimizerSeq a B σ x) (k : ℕ) :
    IsPenaltyOptimal a B (σ k) (x (k + 1)) :=
  h.2.2.2 k

/-- Every QSAP instance `(a, B)` admits a geometric penalty sequence and an associated global
penalty-minimizer sequence satisfying `IsPenaltyMinimizerSeq`. -/
theorem exists_isPenaltyMinimizerSeq [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) :
    ∃ σ₀ ρ, ∃ σ x, IsGeometricPenaltySeq σ₀ ρ σ ∧ IsPenaltyMinimizerSeq a B σ x := by
  classical
  obtain ⟨σ₀, hσ₀_pos, hopt⟩ := exists_isPenaltyOptimal_of_large_penalty a B
  let σ : ℕ → ℝ := fun k ↦ σ₀ * (2 : ℝ) ^ k
  have hgeom : IsGeometricPenaltySeq σ₀ 2 σ :=
    ⟨hσ₀_pos, by norm_num, by simp [σ], fun k ↦ by dsimp [σ]; rw [pow_succ]; ring⟩
  have hσ_ge : ∀ k, σ₀ ≤ σ k := fun k ↦ by
    rw [hgeom.eq_mul_pow k]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  choose xstep hxstep using fun k ↦ hopt (σ k) (hσ_ge k)
  let x : ℕ → (Σ i, κ i) → ℝ := fun k ↦ match k with
    | 0 => 0
    | k + 1 => xstep k
  exact ⟨σ₀, 2, σ, x, hgeom,
    ⟨hgeom.pos, hgeom.tendsto_atTop, isPenaltyFeasible_zero, fun k ↦ hxstep k⟩⟩

end GeometricSchedules

end Papers.arxiv_2308_00360
