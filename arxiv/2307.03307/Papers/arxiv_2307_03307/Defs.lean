module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ju, Serif Yesil, Mengyuan Sun,
   Chandra Chekuri, Edgar Solomonik, "Efficient parallel implementation of the multiplicative
   weight update method for graph-based linear programs", arXiv:2307.03307 (v1),
   https://arxiv.org/abs/2307.03307. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2307_03307.SmoothExtrema

/-!
# Positive Linear Programs and MWU Primitives

This module formalizes the linear-programming carriers and multiplicative-weight-update (MWU)
primitives of `arXiv:2307.03307v1` (Ju, Yesil, Sun, Chekuri, and Solomonik), re-exporting smooth
maximum/minimum primitives from `SmoothExtrema.lean`:

1. **General, mixed packing-covering, and pure positive linear programs**:
   - Standard inequality linear programs (`IsLPFeasible`, `IsLPOptimal`).
   - Normalized mixed packing and covering feasibility LPs (`IsMixedPCFeasible`), `(1 + ε)`-relative
     approximations (`IsMixedPCRelApprox`), and maximum constraint violation (`maxViolation`).
   - Pure packing and pure covering optimization LPs (`IsPurePackingFeasible`,
     `IsPurePackingOptimal`, `IsPureCoveringFeasible`, `IsPureCoveringOptimal`,
     `purePackingCoverMatrix`, and `purePackingUpperBound`).
2. **MWU initialization, Lagrangian relaxation, step direction, and bang-for-buck**:
   - Smoothing parameter `mwuEta`, column `ℓ_∞` norm `colInfNorm`, initial iterate `mwuInit`,
     packing/covering gradients `packingGrad` and `coveringGradOn`, Lagrangian relaxation
     `IsLagrangianRelaxFeasible`, multiplicative step factor `mwuGamma`, update direction
     `mwuDirection`, and line-search functionals `mwuPotentialOn`, `lineSearchPhiOn`,
     `lineSearchPsi`, `bangForBuckOn`, `purePackingBangForBuck`, and `pureCoveringBangForBuck`.

## Main declarations

- `Papers.arxiv_2307_03307.IsLPFeasible`, `Papers.arxiv_2307_03307.IsLPOptimal`,
  `Papers.arxiv_2307_03307.IsMixedPCFeasible`, `Papers.arxiv_2307_03307.IsMixedPCRelApprox`,
  `Papers.arxiv_2307_03307.maxViolation`, `Papers.arxiv_2307_03307.maxViolation_eq_zero_iff`
- `Papers.arxiv_2307_03307.IsPurePackingFeasible`,
  `Papers.arxiv_2307_03307.IsPurePackingOptimal`,
  `Papers.arxiv_2307_03307.IsPureCoveringFeasible`,
  `Papers.arxiv_2307_03307.IsPureCoveringOptimal`,
  `Papers.arxiv_2307_03307.isMixedPCFeasible_purePackingCoverMatrix_iff`,
  `Papers.arxiv_2307_03307.sum_le_purePackingUpperBound`
- `Papers.arxiv_2307_03307.mwuEta`, `Papers.arxiv_2307_03307.colInfNorm`,
  `Papers.arxiv_2307_03307.mwuInit`, `Papers.arxiv_2307_03307.mulVec_mwuInit_le`,
  `Papers.arxiv_2307_03307.packingGrad`, `Papers.arxiv_2307_03307.coveringGradOn`,
  `Papers.arxiv_2307_03307.IsLagrangianRelaxFeasible`,
  `Papers.arxiv_2307_03307.mwuGamma`, `Papers.arxiv_2307_03307.mwuDirection`,
  `Papers.arxiv_2307_03307.mwuPotentialOn`, `Papers.arxiv_2307_03307.lineSearchPhiOn`,
  `Papers.arxiv_2307_03307.lineSearchPsi`, `Papers.arxiv_2307_03307.bangForBuckOn`,
  `Papers.arxiv_2307_03307.purePackingBangForBuck`,
  `Papers.arxiv_2307_03307.pureCoveringBangForBuck`

## Source correspondence

- `sample-authordraft.tex:350-355`: `IsLPFeasible`, `IsLPOptimal`.
- `sample-authordraft.tex:612-618` and `2452-2459`: `IsMixedPCFeasible`, `IsMixedPCRelApprox`,
  `maxViolation`,
  `maxViolation_eq_zero_iff`.
- `sample-authordraft.tex:688-771`: `mwuEta`,
  `colInfNorm`, `mwuInit`, `mulVec_mwuInit_le`, `packingGrad`, `coveringGradOn`,
  `IsLagrangianRelaxFeasible`, `IsMixedPCFeasible.isLagrangianRelaxFeasible`, `mwuGamma`,
  `mwuDirection`, `IsPurePackingFeasible`, `IsPurePackingOptimal`, `IsPureCoveringFeasible`,
  `IsPureCoveringOptimal`, `purePackingCoverMatrix`,
  `isMixedPCFeasible_purePackingCoverMatrix_iff`, `purePackingUpperBound`,
  `sum_le_purePackingUpperBound`.
- `sample-authordraft.tex:1304-1334`: `mwuPotentialOn`, `lineSearchPhiOn`,
  `lineSearchPsi`, `bangForBuckOn`, `purePackingBangForBuck`, `pureCoveringBangForBuck`.

## Formalization Notes

See `README.md#formalization-notes` for statement discrepancies and counterexamples analyzed in
`LineSearch.lean` and `Convergence.lean`. In `mwuGamma`, `h i ≤ 0` evaluates to `0` so variables
absent from all active covering constraints are not increased due to totalized division by zero.
-/

public section

namespace Papers.arxiv_2307_03307

open scoped BigOperators Matrix

/-! ### 1. General, Mixed Packing-Covering, and Pure Positive Linear Programs -/

/-- Feasibility of `x : n → ℝ` for the inequality linear program `A *ᵥ x ≤ b`. -/
def IsLPFeasible {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Prop :=
  A *ᵥ x ≤ b

lemma isLPFeasible_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsLPFeasible A b x = (A *ᵥ x ≤ b) := by rfl

@[simp]
lemma isLPFeasible_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    IsLPFeasible A b x ↔ ∀ i, (A *ᵥ x) i ≤ b i := by rfl

/-- Optimality of `x : n → ℝ` for maximizing `c ⬝ᵥ x` subject to `A *ᵥ x ≤ b`. -/
def IsLPOptimal {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (x : n → ℝ) : Prop :=
  IsLPFeasible A b x ∧ ∀ x', IsLPFeasible A b x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x

lemma isLPOptimal_def {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (x : n → ℝ) :
    IsLPOptimal A b c x =
      (IsLPFeasible A b x ∧ ∀ x', IsLPFeasible A b x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x) := by rfl

@[simp]
lemma isLPOptimal_iff {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} :
    IsLPOptimal A b c x ↔
      IsLPFeasible A b x ∧ ∀ x', IsLPFeasible A b x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x := by rfl

/-- Feasibility of `x : n → ℝ` for the normalized mixed packing and covering LP
`x ≥ 0, P *ᵥ x ≤ 1, 1 ≤ C *ᵥ x`. -/
def IsMixedPCFeasible {mP mC n : Type*} [Fintype n]
    (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (x : n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ j, (P *ᵥ x) j ≤ 1) ∧ ∀ k, 1 ≤ (C *ᵥ x) k

lemma isMixedPCFeasible_def {mP mC n : Type*} [Fintype n]
    (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (x : n → ℝ) :
    IsMixedPCFeasible P C x =
      ((∀ i, 0 ≤ x i) ∧ (∀ j, (P *ᵥ x) j ≤ 1) ∧ ∀ k, 1 ≤ (C *ᵥ x) k) := by rfl

@[simp]
lemma isMixedPCFeasible_iff {mP mC n : Type*} [Fintype n]
    {P : Matrix mP n ℝ} {C : Matrix mC n ℝ} {x : n → ℝ} :
    IsMixedPCFeasible P C x ↔
      (∀ i, 0 ≤ x i) ∧ (∀ j, (P *ᵥ x) j ≤ 1) ∧ ∀ k, 1 ≤ (C *ᵥ x) k := by rfl

/-- `(1 + ε)`-relative approximate feasibility `x ≥ 0, P *ᵥ x ≤ (1 + ε) • 1, 1 ≤ C *ᵥ x`
for the mixed packing and covering LP. -/
def IsMixedPCRelApprox {mP mC n : Type*} [Fintype n]
    (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (ε : ℝ) (x : n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ j, (P *ᵥ x) j ≤ 1 + ε) ∧ ∀ k, 1 ≤ (C *ᵥ x) k

lemma isMixedPCRelApprox_def {mP mC n : Type*} [Fintype n]
    (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (ε : ℝ) (x : n → ℝ) :
    IsMixedPCRelApprox P C ε x =
      ((∀ i, 0 ≤ x i) ∧ (∀ j, (P *ᵥ x) j ≤ 1 + ε) ∧ ∀ k, 1 ≤ (C *ᵥ x) k) := by rfl

@[simp]
lemma isMixedPCRelApprox_iff {mP mC n : Type*} [Fintype n]
    {P : Matrix mP n ℝ} {C : Matrix mC n ℝ} {ε : ℝ} {x : n → ℝ} :
    IsMixedPCRelApprox P C ε x ↔
      (∀ i, 0 ≤ x i) ∧ (∀ j, (P *ᵥ x) j ≤ 1 + ε) ∧ ∀ k, 1 ≤ (C *ᵥ x) k := by rfl

/-- Exact feasibility implies `(1 + ε)`-relative approximate feasibility for every `0 ≤ ε`. -/
theorem IsMixedPCFeasible.to_relApprox {mP mC n : Type*} [Fintype n]
    {P : Matrix mP n ℝ} {C : Matrix mC n ℝ} {x : n → ℝ}
    (hx : IsMixedPCFeasible P C x) {ε : ℝ} (hε : 0 ≤ ε) :
    IsMixedPCRelApprox P C ε x :=
  ⟨hx.1, fun j ↦ (hx.2.1 j).trans (by linarith), hx.2.2⟩

/-- Maximum constraint violation `max {0, max(P x) - 1, 1 - min(C x)}`, handling empty constraint
index types via `0`. -/
noncomputable def maxViolation {mP mC n : Type*} [Fintype mP] [Fintype mC] [Fintype n]
    (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (x : n → ℝ) : ℝ :=
  let pViol :=
    if hP : (Finset.univ : Finset mP).Nonempty then
      (Finset.univ.sup' hP fun j ↦ (P *ᵥ x) j) - 1
    else 0
  let cViol :=
    if hC : (Finset.univ : Finset mC).Nonempty then
      1 - (Finset.univ.inf' hC fun k ↦ (C *ᵥ x) k)
    else 0
  max 0 (max pViol cViol)

lemma maxViolation_def {mP mC n : Type*} [Fintype mP] [Fintype mC] [Fintype n]
    (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (x : n → ℝ) :
    maxViolation P C x =
      max 0 (max
        (if hP : (Finset.univ : Finset mP).Nonempty then
          (Finset.univ.sup' hP fun j ↦ (P *ᵥ x) j) - 1 else 0)
        (if hC : (Finset.univ : Finset mC).Nonempty then
          1 - (Finset.univ.inf' hC fun k ↦ (C *ᵥ x) k) else 0)) := by rfl

/-- The maximum constraint violation is always nonnegative. -/
theorem maxViolation_nonneg {mP mC n : Type*} [Fintype mP] [Fintype mC] [Fintype n]
    (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (x : n → ℝ) :
    0 ≤ maxViolation P C x := le_max_left _ _

/-- For `x ≥ 0`, `maxViolation P C x = 0` iff `IsMixedPCFeasible P C x`. -/
theorem maxViolation_eq_zero_iff {mP mC n : Type*} [Fintype mP] [Fintype mC] [Fintype n]
    {P : Matrix mP n ℝ} {C : Matrix mC n ℝ} {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    maxViolation P C x = 0 ↔ IsMixedPCFeasible P C x := by
  rw [maxViolation_def, max_eq_left_iff, max_le_iff, isMixedPCFeasible_iff]
  constructor
  · rintro ⟨hP, hC⟩
    refine ⟨hx, fun j ↦ ?_, fun k ↦ ?_⟩
    · have hne : (Finset.univ : Finset mP).Nonempty := ⟨j, Finset.mem_univ j⟩
      simp only [hne, ↓reduceDIte, sub_nonpos] at hP
      exact (Finset.le_sup' (fun r ↦ (P *ᵥ x) r) (Finset.mem_univ j)).trans hP
    · have hne : (Finset.univ : Finset mC).Nonempty := ⟨k, Finset.mem_univ k⟩
      simp only [hne, ↓reduceDIte, sub_nonpos] at hC
      exact hC.trans (Finset.inf'_le (fun r ↦ (C *ᵥ x) r) (Finset.mem_univ k))
  · rintro ⟨_, hP, hC⟩
    constructor
    · split_ifs with hne
      · rw [sub_nonpos]; exact Finset.sup'_le hne _ fun j _ ↦ hP j
      · exact le_rfl
    · split_ifs with hne
      · rw [sub_nonpos]; exact Finset.le_inf' hne _ fun k _ ↦ hC k
      · exact le_rfl

/-- Feasibility of `x : n → ℝ` for the pure packing LP `x ≥ 0, P *ᵥ x ≤ 1`. -/
def IsPurePackingFeasible {mP n : Type*} [Fintype n] (P : Matrix mP n ℝ) (x : n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ j, (P *ᵥ x) j ≤ 1

lemma isPurePackingFeasible_def {mP n : Type*} [Fintype n] (P : Matrix mP n ℝ) (x : n → ℝ) :
    IsPurePackingFeasible P x = ((∀ i, 0 ≤ x i) ∧ ∀ j, (P *ᵥ x) j ≤ 1) := by rfl

@[simp]
lemma isPurePackingFeasible_iff {mP n : Type*} [Fintype n] {P : Matrix mP n ℝ} {x : n → ℝ} :
    IsPurePackingFeasible P x ↔ (∀ i, 0 ≤ x i) ∧ ∀ j, (P *ᵥ x) j ≤ 1 := by rfl

/-- Optimality of `x : n → ℝ` for the pure packing LP `max {∑ i, x i : P *ᵥ x ≤ 1, x ≥ 0}`. -/
def IsPurePackingOptimal {mP n : Type*} [Fintype n] (P : Matrix mP n ℝ) (x : n → ℝ) : Prop :=
  IsPurePackingFeasible P x ∧ ∀ x', IsPurePackingFeasible P x' → (∑ i, x' i) ≤ ∑ i, x i

lemma isPurePackingOptimal_def {mP n : Type*} [Fintype n] (P : Matrix mP n ℝ) (x : n → ℝ) :
    IsPurePackingOptimal P x =
      (IsPurePackingFeasible P x ∧ ∀ x', IsPurePackingFeasible P x' → (∑ i, x' i) ≤ ∑ i, x i) := by
  rfl

@[simp]
lemma isPurePackingOptimal_iff {mP n : Type*} [Fintype n] {P : Matrix mP n ℝ} {x : n → ℝ} :
    IsPurePackingOptimal P x ↔
      IsPurePackingFeasible P x ∧ ∀ x', IsPurePackingFeasible P x' → (∑ i, x' i) ≤ ∑ i, x i := by
  rfl

/-- Feasibility of `x : n → ℝ` for the pure covering LP `x ≥ 0, 1 ≤ C *ᵥ x`. -/
def IsPureCoveringFeasible {mC n : Type*} [Fintype n] (C : Matrix mC n ℝ) (x : n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ k, 1 ≤ (C *ᵥ x) k

lemma isPureCoveringFeasible_def {mC n : Type*} [Fintype n] (C : Matrix mC n ℝ) (x : n → ℝ) :
    IsPureCoveringFeasible C x = ((∀ i, 0 ≤ x i) ∧ ∀ k, 1 ≤ (C *ᵥ x) k) := by rfl

@[simp]
lemma isPureCoveringFeasible_iff {mC n : Type*} [Fintype n] {C : Matrix mC n ℝ} {x : n → ℝ} :
    IsPureCoveringFeasible C x ↔ (∀ i, 0 ≤ x i) ∧ ∀ k, 1 ≤ (C *ᵥ x) k := by rfl

/-- Optimality of `x : n → ℝ` for the pure covering LP `min {∑ i, x i : 1 ≤ C *ᵥ x, x ≥ 0}`. -/
def IsPureCoveringOptimal {mC n : Type*} [Fintype n] (C : Matrix mC n ℝ) (x : n → ℝ) : Prop :=
  IsPureCoveringFeasible C x ∧ ∀ x', IsPureCoveringFeasible C x' → (∑ i, x i) ≤ ∑ i, x' i

lemma isPureCoveringOptimal_def {mC n : Type*} [Fintype n] (C : Matrix mC n ℝ) (x : n → ℝ) :
    IsPureCoveringOptimal C x =
      (IsPureCoveringFeasible C x ∧
        ∀ x', IsPureCoveringFeasible C x' → (∑ i, x i) ≤ ∑ i, x' i) := by
  rfl

@[simp]
lemma isPureCoveringOptimal_iff {mC n : Type*} [Fintype n] {C : Matrix mC n ℝ} {x : n → ℝ} :
    IsPureCoveringOptimal C x ↔
      IsPureCoveringFeasible C x ∧
        ∀ x', IsPureCoveringFeasible C x' → (∑ i, x i) ≤ ∑ i, x' i := by
  rfl

/-- Single-row matrix `(1 / M) • 1ᵀ` embedding a pure packing target value `M` as a single covering
constraint `(1 / M) * ∑ i, x i ≥ 1`. -/
noncomputable def purePackingCoverMatrix (n : Type*) (M : ℝ) : Matrix Unit n ℝ :=
  Matrix.of fun _ _ ↦ 1 / M

@[simp]
lemma purePackingCoverMatrix_apply (n : Type*) (M : ℝ) (u : Unit) (i : n) :
    purePackingCoverMatrix n M u i = 1 / M := by rfl

/-- For `0 < M`, `IsMixedPCFeasible P (purePackingCoverMatrix n M) x` holds iff `x` is pure-packing
feasible and achieves objective value `M ≤ ∑ i, x i`. -/
theorem isMixedPCFeasible_purePackingCoverMatrix_iff {mP n : Type*} [Fintype n]
    {P : Matrix mP n ℝ} {M : ℝ} (hM : 0 < M) {x : n → ℝ} :
    IsMixedPCFeasible P (purePackingCoverMatrix n M) x ↔
      IsPurePackingFeasible P x ∧ M ≤ ∑ i, x i := by
  simp only [isMixedPCFeasible_iff, isPurePackingFeasible_iff, Matrix.mulVec, dotProduct,
    purePackingCoverMatrix_apply, one_div_mul_eq_div, ← Finset.sum_div]
  constructor
  · rintro ⟨hx, hP, hC⟩
    exact ⟨⟨hx, hP⟩, (one_le_div hM).mp (hC ())⟩
  · rintro ⟨⟨hx, hP⟩, hMle⟩
    exact ⟨hx, hP, fun _ ↦ (one_le_div hM).mpr hMle⟩

/-- Column `ℓ_∞` norm `‖P_{:,i}‖_∞ = max_j |P_{j,i}|` (`0` when `mP` is empty). -/
noncomputable def colInfNorm {mP n : Type*} [Fintype mP] (P : Matrix mP n ℝ) (i : n) : ℝ :=
  if hP : (Finset.univ : Finset mP).Nonempty then
    Finset.univ.sup' hP fun j ↦ |P j i|
  else 0

lemma colInfNorm_def {mP n : Type*} [Fintype mP] (P : Matrix mP n ℝ) (i : n) :
    colInfNorm P i =
      if hP : (Finset.univ : Finset mP).Nonempty then
        Finset.univ.sup' hP fun j ↦ |P j i|
      else 0 := by rfl

/-- Every entry magnitude `|P j i|` is bounded above by `colInfNorm P i`. -/
theorem le_colInfNorm {mP n : Type*} [Fintype mP] (P : Matrix mP n ℝ) (j : mP) (i : n) :
    |P j i| ≤ colInfNorm P i := by
  have hne : (Finset.univ : Finset mP).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [colInfNorm_def]; simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun r ↦ |P r i|) (Finset.mem_univ j)

/-- Every entry `P j i` is bounded above by `colInfNorm P i`. -/
theorem entry_le_colInfNorm {mP n : Type*} [Fintype mP] (P : Matrix mP n ℝ) (j : mP) (i : n) :
    P j i ≤ colInfNorm P i := (le_abs_self (P j i)).trans (le_colInfNorm P j i)

/-- If column `i` of `P` has at least one strictly positive entry, `0 < colInfNorm P i`. -/
theorem colInfNorm_pos_of_exists_pos {mP n : Type*} [Fintype mP] {P : Matrix mP n ℝ} {i : n}
    (hcol : ∃ j, 0 < P j i) : 0 < colInfNorm P i := by
  rcases hcol with ⟨j, hj⟩
  exact hj.trans_le (entry_le_colInfNorm P j i)

/-- Column-wise reciprocal upper-bound estimate `∑ i, max_{j : P_{j,i} > 0} (1 / P_{j,i})` for pure
packing optimization binary search over `M`. -/
noncomputable def purePackingUpperBound {mP n : Type*} [Fintype mP] [Fintype n]
    (P : Matrix mP n ℝ) : ℝ :=
  ∑ i : n,
    if h : (Finset.univ.filter fun j : mP ↦ 0 < P j i).Nonempty then
      (Finset.univ.filter fun j : mP ↦ 0 < P j i).sup' h fun j ↦ 1 / P j i
    else 0

lemma purePackingUpperBound_def {mP n : Type*} [Fintype mP] [Fintype n] (P : Matrix mP n ℝ) :
    purePackingUpperBound P =
      ∑ i : n,
        if h : (Finset.univ.filter fun j : mP ↦ 0 < P j i).Nonempty then
          (Finset.univ.filter fun j : mP ↦ 0 < P j i).sup' h fun j ↦ 1 / P j i
        else 0 := by rfl

/-- Every feasible pure-packing solution `x` satisfies `∑ i, x i ≤ purePackingUpperBound P` when
`P` is nonnegative and has no all-zero columns. -/
theorem sum_le_purePackingUpperBound {mP n : Type*} [Fintype mP] [Fintype n]
    {P : Matrix mP n ℝ} (hP_nonneg : ∀ j i, 0 ≤ P j i) (hP_col : ∀ i, ∃ j, 0 < P j i)
    {x : n → ℝ} (hx : IsPurePackingFeasible P x) :
    (∑ i, x i) ≤ purePackingUpperBound P := by
  rw [purePackingUpperBound_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases hP_col i with ⟨j₀, hj₀⟩
  have hmem : j₀ ∈ Finset.univ.filter fun j : mP ↦ 0 < P j i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
  have hne : (Finset.univ.filter fun j : mP ↦ 0 < P j i).Nonempty := ⟨j₀, hmem⟩
  simp only [hne, ↓reduceDIte]
  have hrow : P j₀ i * x i ≤ 1 := by
    have hle : P j₀ i * x i ≤ ∑ r, P j₀ r * x r :=
      Finset.single_le_sum (fun r _ ↦ mul_nonneg (hP_nonneg j₀ r) (hx.1 r)) (Finset.mem_univ i)
    exact hle.trans (hx.2 j₀)
  have hxi : x i ≤ 1 / P j₀ i := (le_div_iff₀' hj₀).mpr hrow
  exact hxi.trans (Finset.le_sup' (fun j ↦ 1 / P j i) hmem)

/-! ### 2. MWU Parameters, Initialization, Gradients, Direction, and Bang-for-Buck -/

/-- Smoothing parameter `η = 10 * log(m) / ε`. -/
noncomputable def mwuEta (m : ℕ) (ε : ℝ) : ℝ :=
  10 * Real.log m / ε

lemma mwuEta_def (m : ℕ) (ε : ℝ) : mwuEta m ε = 10 * Real.log m / ε := by rfl

/-- Initial iterate `x_i = ε / (|n| * ‖P_{:,i}‖_∞)`. -/
noncomputable def mwuInit {mP n : Type*} [Fintype mP] [Fintype n]
    (ε : ℝ) (P : Matrix mP n ℝ) (i : n) : ℝ :=
  ε / ((Fintype.card n : ℝ) * colInfNorm P i)

lemma mwuInit_def {mP n : Type*} [Fintype mP] [Fintype n] (ε : ℝ) (P : Matrix mP n ℝ) :
    mwuInit ε P = fun i ↦ ε / ((Fintype.card n : ℝ) * colInfNorm P i) := by rfl

@[simp]
lemma mwuInit_apply {mP n : Type*} [Fintype mP] [Fintype n]
    (ε : ℝ) (P : Matrix mP n ℝ) (i : n) :
    mwuInit ε P i = ε / ((Fintype.card n : ℝ) * colInfNorm P i) := by rfl

/-- When `0 < ε`, `n` is nonempty, and every column of `P` has a positive entry, every coordinate
of `mwuInit ε P` is strictly positive. -/
theorem mwuInit_pos {mP n : Type*} [Fintype mP] [Fintype n] [Nonempty n]
    {ε : ℝ} (hε : 0 < ε) {P : Matrix mP n ℝ} (hcol : ∀ i, ∃ j, 0 < P j i) (i : n) :
    0 < mwuInit ε P i :=
  div_pos hε (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (colInfNorm_pos_of_exists_pos (hcol i)))

/-- Initial packing bound `(P *ᵥ mwuInit ε P) j ≤ ε` for every packing row `j`. -/
theorem mulVec_mwuInit_le {mP n : Type*} [Fintype mP] [Fintype n] [Nonempty n]
    {ε : ℝ} (hε : 0 ≤ ε) {P : Matrix mP n ℝ} (hcol : ∀ i, ∃ j, 0 < P j i) (j : mP) :
    (P *ᵥ mwuInit ε P) j ≤ ε := by
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  calc
    (P *ᵥ mwuInit ε P) j
        = ∑ i : n, P j i * (ε / ((Fintype.card n : ℝ) * colInfNorm P i)) := by rfl
    _ ≤ ∑ _i : n, ε / (Fintype.card n : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hci : 0 < colInfNorm P i := colInfNorm_pos_of_exists_pos (hcol i)
        have hle : P j i ≤ colInfNorm P i := entry_le_colInfNorm P j i
        calc
          P j i * (ε / ((Fintype.card n : ℝ) * colInfNorm P i))
              ≤ colInfNorm P i * (ε / ((Fintype.card n : ℝ) * colInfNorm P i)) :=
                mul_le_mul_of_nonneg_right hle (div_nonneg hε (mul_pos hn hci).le)
          _ = ε / (Fintype.card n : ℝ) := by field_simp [hci.ne', hn.ne']
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']

/-- Packing gradient `g = Pᵀ *ᵥ gradSmax η y`. -/
noncomputable def packingGrad {mP n : Type*} [Fintype mP]
    (η : ℝ) (P : Matrix mP n ℝ) (y : mP → ℝ) : n → ℝ :=
  Pᵀ *ᵥ gradSmax η y

lemma packingGrad_def {mP n : Type*} [Fintype mP]
    (η : ℝ) (P : Matrix mP n ℝ) (y : mP → ℝ) :
    packingGrad η P y = Pᵀ *ᵥ gradSmax η y := by rfl

@[simp]
lemma packingGrad_apply {mP n : Type*} [Fintype mP]
    (η : ℝ) (P : Matrix mP n ℝ) (y : mP → ℝ) (i : n) :
    packingGrad η P y i = ∑ j : mP, P j i * gradSmax η y j := by rfl

/-- Covering gradient `h = Cᵀ *ᵥ gradSminOn S η z` over active covering constraints `S`. -/
noncomputable def coveringGradOn {mC n : Type*} [Fintype mC] [DecidableEq mC]
    (S : Finset mC) (η : ℝ) (C : Matrix mC n ℝ) (z : mC → ℝ) : n → ℝ :=
  Cᵀ *ᵥ gradSminOn S η z

lemma coveringGradOn_def {mC n : Type*} [Fintype mC] [DecidableEq mC]
    (S : Finset mC) (η : ℝ) (C : Matrix mC n ℝ) (z : mC → ℝ) :
    coveringGradOn S η C z = Cᵀ *ᵥ gradSminOn S η z := by rfl

@[simp]
lemma coveringGradOn_apply {mC n : Type*} [Fintype mC] [DecidableEq mC]
    (S : Finset mC) (η : ℝ) (C : Matrix mC n ℝ) (z : mC → ℝ) (i : n) :
    coveringGradOn S η C z i = ∑ k ∈ S, C k i * S.softmax (fun r ↦ -(η * z r)) k := by
  change (∑ k : mC, C k i * gradSminOn S η z k) = _
  have hsplit : (∑ k : mC, C k i * gradSminOn S η z k) =
      ∑ k ∈ Finset.univ.filter (· ∈ S), C k i * gradSminOn S η z k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ S <;> simp [hk]
  rw [hsplit]
  have hfeq : Finset.univ.filter (· ∈ S) = S := by ext k; simp
  rw [hfeq]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [gradSminOn_of_mem _ _ hk]

/-- Covering gradient over all covering rows `Finset.univ`. -/
noncomputable def coveringGrad {mC n : Type*} [Fintype mC]
    (η : ℝ) (C : Matrix mC n ℝ) (z : mC → ℝ) : n → ℝ :=
  Cᵀ *ᵥ gradSmin η z

lemma coveringGrad_def {mC n : Type*} [Fintype mC] (η : ℝ) (C : Matrix mC n ℝ) (z : mC → ℝ) :
    coveringGrad η C z = Cᵀ *ᵥ gradSmin η z := by rfl

/-- Feasibility of `d : n → ℝ` for the Lagrangian relaxation
`d ≥ 0, packingGrad η P (P x) ⬝ᵥ d ≤ 1, 1 ≤ coveringGradOn S η C (C x) ⬝ᵥ d`. -/
def IsLagrangianRelaxFeasible {mP mC n : Type*} [Fintype mP] [Fintype mC] [DecidableEq mC]
    [Fintype n] (S : Finset mC) (η : ℝ) (P : Matrix mP n ℝ) (C : Matrix mC n ℝ)
    (x d : n → ℝ) : Prop :=
  (∀ i, 0 ≤ d i) ∧ packingGrad η P (P *ᵥ x) ⬝ᵥ d ≤ 1 ∧
    1 ≤ coveringGradOn S η C (C *ᵥ x) ⬝ᵥ d

lemma isLagrangianRelaxFeasible_def {mP mC n : Type*} [Fintype mP] [Fintype mC] [DecidableEq mC]
    [Fintype n] (S : Finset mC) (η : ℝ) (P : Matrix mP n ℝ) (C : Matrix mC n ℝ)
    (x d : n → ℝ) :
    IsLagrangianRelaxFeasible S η P C x d =
      ((∀ i, 0 ≤ d i) ∧ packingGrad η P (P *ᵥ x) ⬝ᵥ d ≤ 1 ∧
        1 ≤ coveringGradOn S η C (C *ᵥ x) ⬝ᵥ d) := by rfl

/-- Any feasible solution `xStar` to the mixed packing-covering LP `(P, C)` satisfies the
Lagrangian relaxation at every iterate `x` and nonempty active covering set `S`. -/
theorem IsMixedPCFeasible.isLagrangianRelaxFeasible {mP mC n : Type*} [Fintype mP] [Nonempty mP]
    [Fintype mC] [DecidableEq mC] [Fintype n] {P : Matrix mP n ℝ} {C : Matrix mC n ℝ}
    {xStar : n → ℝ} (hfeas : IsMixedPCFeasible P C xStar) {S : Finset mC} (hS : S.Nonempty)
    (η : ℝ) (x : n → ℝ) :
    IsLagrangianRelaxFeasible S η P C x xStar := by
  refine ⟨hfeas.1, ?_, ?_⟩
  · have hswap : packingGrad η P (P *ᵥ x) ⬝ᵥ xStar = gradSmax η (P *ᵥ x) ⬝ᵥ (P *ᵥ xStar) := by
      rw [packingGrad_def, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_comm]
    rw [hswap]
    calc
      gradSmax η (P *ᵥ x) ⬝ᵥ (P *ᵥ xStar)
          ≤ ∑ j : mP, gradSmax η (P *ᵥ x) j * 1 :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hfeas.2.1 j) (gradSmax_nonneg η _ j)
      _ = 1 := by simp
  · have hswap : coveringGradOn S η C (C *ᵥ x) ⬝ᵥ xStar =
        gradSminOn S η (C *ᵥ x) ⬝ᵥ (C *ᵥ xStar) := by
      rw [coveringGradOn_def, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_comm]
    rw [hswap]
    calc
      1 = ∑ k ∈ S, gradSminOn S η (C *ᵥ x) k * 1 := by simp [sum_gradSminOn hS]
      _ ≤ ∑ k ∈ S, gradSminOn S η (C *ᵥ x) k * (C *ᵥ xStar) k :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hfeas.2.2 k) (gradSminOn_nonneg S η _ k)
      _ ≤ gradSminOn S η (C *ᵥ x) ⬝ᵥ (C *ᵥ xStar) :=
            Finset.sum_le_univ_sum_of_nonneg fun k ↦ by
              by_cases hk : k ∈ S
              · exact mul_nonneg (gradSminOn_nonneg S η _ k) (zero_le_one.trans (hfeas.2.2 k))
              · simp [hk]

/-- Truncated coordinate ratio `γ_i = max(0, 1 - g_i / h_i)`, guarded to `0` when `h_i ≤ 0`. -/
noncomputable def mwuGamma {n : Type*} (g h : n → ℝ) (i : n) : ℝ :=
  if 0 < h i then max 0 (1 - g i / h i) else 0

lemma mwuGamma_def {n : Type*} (g h : n → ℝ) :
    mwuGamma g h = fun i ↦ if 0 < h i then max 0 (1 - g i / h i) else 0 := by rfl

@[simp]
lemma mwuGamma_of_pos {n : Type*} {g h : n → ℝ} {i : n} (hi : 0 < h i) :
    mwuGamma g h i = max 0 (1 - g i / h i) := by simp [mwuGamma, hi]

@[simp]
lemma mwuGamma_of_nonpos {n : Type*} {g h : n → ℝ} {i : n} (hi : h i ≤ 0) :
    mwuGamma g h i = 0 := by simp [mwuGamma, not_lt.mpr hi]

/-- `mwuGamma g h i` is always nonnegative. -/
theorem mwuGamma_nonneg {n : Type*} (g h : n → ℝ) (i : n) : 0 ≤ mwuGamma g h i := by
  by_cases hi : 0 < h i
  · rw [mwuGamma_of_pos hi]; exact le_max_left 0 _
  · rw [mwuGamma_of_nonpos (not_lt.mp hi)]

/-- When `0 ≤ g i`, `mwuGamma g h i ≤ 1`. -/
theorem mwuGamma_le_one {n : Type*} {g h : n → ℝ} {i : n} (hg : 0 ≤ g i) :
    mwuGamma g h i ≤ 1 := by
  by_cases hi : 0 < h i
  · rw [mwuGamma_of_pos hi]
    exact max_le zero_le_one (sub_le_self 1 (div_nonneg hg hi.le))
  · rw [mwuGamma_of_nonpos (not_lt.mp hi)]; exact zero_le_one

/-- Pointwise dominance `h i - g i ≤ mwuGamma g h i * h i` whenever `0 ≤ g i` and `0 ≤ h i`. -/
theorem sub_le_mwuGamma_mul {n : Type*} {g h : n → ℝ} {i : n} (hg : 0 ≤ g i) (hh : 0 ≤ h i) :
    h i - g i ≤ mwuGamma g h i * h i := by
  rcases hh.eq_or_lt with hzero | hpos
  · have hhi : h i = 0 := hzero.symm
    rw [hhi]; linarith
  · rw [mwuGamma_of_pos hpos]
    have hmul : (1 - g i / h i) * h i = h i - g i := by field_simp [hpos.ne']
    exact hmul ▸ mul_le_mul_of_nonneg_right (le_max_right 0 _) hpos.le

/-- MWU step direction `d_i = (1 / (2 η)) * mwuGamma g h i * x_i`. -/
noncomputable def mwuDirection {n : Type*} (η : ℝ) (g h x : n → ℝ) (i : n) : ℝ :=
  (1 / (2 * η)) * mwuGamma g h i * x i

lemma mwuDirection_def {n : Type*} (η : ℝ) (g h x : n → ℝ) :
    mwuDirection η g h x = fun i ↦ (1 / (2 * η)) * mwuGamma g h i * x i := by rfl

@[simp]
lemma mwuDirection_apply {n : Type*} (η : ℝ) (g h x : n → ℝ) (i : n) :
    mwuDirection η g h x i = (1 / (2 * η)) * mwuGamma g h i * x i := by rfl

/-- When `0 < η` and `x ≥ 0`, every coordinate of `mwuDirection η g h x` is nonnegative. -/
theorem mwuDirection_nonneg {n : Type*} {η : ℝ} (hη : 0 < η) (g h : n → ℝ)
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (i : n) :
    0 ≤ mwuDirection η g h x i :=
  mul_nonneg (mul_nonneg (by positivity) (mwuGamma_nonneg g h i)) (hx i)

/-- Exact identity `g i * mwuDirection η g h x i = (1 - mwuGamma g h i) * h i * d i`. -/
theorem mul_mwuDirection_eq {n : Type*} (η : ℝ) (g h x : n → ℝ) (i : n) :
    g i * mwuDirection η g h x i = (1 - mwuGamma g h i) * h i * mwuDirection η g h x i := by
  by_cases hh : 0 < h i
  · by_cases hrat : 0 < 1 - g i / h i
    · have hgam : mwuGamma g h i = 1 - g i / h i := by
        rw [mwuGamma_of_pos hh, max_eq_right hrat.le]
      rw [hgam]
      have hgh : (1 - (1 - g i / h i)) * h i = g i := by
        have hne : h i ≠ 0 := hh.ne'
        field_simp [hne]; ring
      rw [hgh]
    · have hgam : mwuGamma g h i = 0 := by
        rw [mwuGamma_of_pos hh, max_eq_left (not_lt.mp hrat)]
      simp [mwuDirection_apply, hgam]
  · simp [mwuDirection_apply, mwuGamma_of_nonpos (not_lt.mp hh)]

/-- Potential difference `smax η (P *ᵥ x) - sminOn S η (C *ᵥ x)`. -/
noncomputable def mwuPotentialOn {mP mC n : Type*} [Fintype mP] [Fintype n]
    (S : Finset mC) (η : ℝ) (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (x : n → ℝ) : ℝ :=
  smax η (P *ᵥ x) - sminOn S η (C *ᵥ x)

lemma mwuPotentialOn_def {mP mC n : Type*} [Fintype mP] [Fintype n]
    (S : Finset mC) (η : ℝ) (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (x : n → ℝ) :
    mwuPotentialOn S η P C x = smax η (P *ᵥ x) - sminOn S η (C *ᵥ x) := by rfl

/-- Covering progress functional `Φ(α) = sminOn S η (z + α • dz) - sminOn S η z`. -/
noncomputable def lineSearchPhiOn {mC : Type*} (S : Finset mC) (η : ℝ) (z dz : mC → ℝ)
    (α : ℝ) : ℝ :=
  sminOn S η (z + α • dz) - sminOn S η z

lemma lineSearchPhiOn_def {mC : Type*} (S : Finset mC) (η : ℝ) (z dz : mC → ℝ) (α : ℝ) :
    lineSearchPhiOn S η z dz α = sminOn S η (z + α • dz) - sminOn S η z := by rfl

@[simp]
lemma lineSearchPhiOn_zero {mC : Type*} (S : Finset mC) (η : ℝ) (z dz : mC → ℝ) :
    lineSearchPhiOn S η z dz 0 = 0 := by simp [lineSearchPhiOn_def]

/-- Packing cost functional `Ψ(α) = smax η (y + α • dy) - smax η y`. -/
noncomputable def lineSearchPsi {mP : Type*} [Fintype mP] (η : ℝ) (y dy : mP → ℝ) (α : ℝ) : ℝ :=
  smax η (y + α • dy) - smax η y

lemma lineSearchPsi_def {mP : Type*} [Fintype mP] (η : ℝ) (y dy : mP → ℝ) (α : ℝ) :
    lineSearchPsi η y dy α = smax η (y + α • dy) - smax η y := by rfl

@[simp]
lemma lineSearchPsi_zero {mP : Type*} [Fintype mP] (η : ℝ) (y dy : mP → ℝ) :
    lineSearchPsi η y dy 0 = 0 := by simp [lineSearchPsi_def]

/-- Bang-for-buck ratio `f(α) = Φ(α) / Ψ(α)`. -/
noncomputable def bangForBuckOn {mP mC : Type*} [Fintype mP]
    (S : Finset mC) (η : ℝ) (y dy : mP → ℝ) (z dz : mC → ℝ) (α : ℝ) : ℝ :=
  lineSearchPhiOn S η z dz α / lineSearchPsi η y dy α

lemma bangForBuckOn_def {mP mC : Type*} [Fintype mP]
    (S : Finset mC) (η : ℝ) (y dy : mP → ℝ) (z dz : mC → ℝ) (α : ℝ) :
    bangForBuckOn S η y dy z dz α = lineSearchPhiOn S η z dz α / lineSearchPsi η y dy α := by rfl

/-- Pure packing bang-for-buck ratio `(α * ∑ i, d i) / Ψ(α)`. -/
noncomputable def purePackingBangForBuck {mP n : Type*} [Fintype mP] [Fintype n]
    (η : ℝ) (y dy : mP → ℝ) (d : n → ℝ) (α : ℝ) : ℝ :=
  (α * ∑ i : n, d i) / lineSearchPsi η y dy α

lemma purePackingBangForBuck_def {mP n : Type*} [Fintype mP] [Fintype n]
    (η : ℝ) (y dy : mP → ℝ) (d : n → ℝ) (α : ℝ) :
    purePackingBangForBuck η y dy d α = (α * ∑ i : n, d i) / lineSearchPsi η y dy α := by rfl

/-- Pure covering bang-for-buck ratio `(α * ∑ i, d i) / Φ(α)`. -/
noncomputable def pureCoveringBangForBuck {mC n : Type*} [Fintype n]
    (S : Finset mC) (η : ℝ) (z dz : mC → ℝ) (d : n → ℝ) (α : ℝ) : ℝ :=
  (α * ∑ i : n, d i) / lineSearchPhiOn S η z dz α

lemma pureCoveringBangForBuck_def {mC n : Type*} [Fintype n]
    (S : Finset mC) (η : ℝ) (z dz : mC → ℝ) (d : n → ℝ) (α : ℝ) :
    pureCoveringBangForBuck S η z dz d α = (α * ∑ i : n, d i) / lineSearchPhiOn S η z dz α := by rfl

end Papers.arxiv_2307_03307
