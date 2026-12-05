module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassidy K. Buhler, Hande Y. Benson,
   "Efficient Solution of Portfolio Optimization Problems via Dimension Reduction and
   Sparsification", arXiv:2306.12639 (v1), https://arxiv.org/abs/2306.12639v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12639.PortfolioModel
public import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Vanderbei LP `L¹`-MAD Reformulation, Strong Duality, and Parametric Frontier

This module formalizes Section 2.2 and Equation  of Buhler and Benson,
*"Efficient Solution of Portfolio Optimization Problems via Dimension Reduction and
Sparsification"* (`arXiv:2306.12639v1`) under standard Lean axioms:

1. **`L¹`-MAD portfolio objective and attainability**: `madRisk`, `lpMadObj`, `IsLPMadOptimal`,
   and `lpMadVal`, proving continuity, boundedness above on `Optimization.piStdSimplex ι`, and
   global attainment `exists_isLPMadOptimal` on any nonempty finite asset universe.
2. **Epigraph auxiliary LP equivalence**: `IsLPAuxFeasible`, `lpAuxObj`, and `IsLPAuxOptimal`,
   proving epigraph dominance `lpAuxObj_le_lpMadObj_of_feasible`, slack tightening
   `eq_abs_mulVec_of_isLPAuxOptimal`, and exact equivalence `isLPMadOptimal_iff_isLPAuxOptimal`
   and `isLPAuxOptimal_iff_isLPMadOptimal_and_eq_abs` whenever `0 < scale`.
3. **Inequality-form LP reduction and strong duality**: `vanderbeiLPMatrix`, `vanderbeiLPRhs`, and
   `vanderbeiLPCost`, establishing primal feasibility and optimality equivalences with
   `LinearProgramming.IsIneqPrimalOptimal` and strong duality
   `exists_vanderbei_primal_and_dual_optimal` for all `0 ≤ scale`.
4. **Parametric frontier monotonicity, scale invariance, and discrepancy separation**:
   `IsLPFrontierAsset`, `lpFrontierTarget`, frontier monotonicity `lpFrontier_mono_of_lt` in
   `γ ≥ 0`, positive scale reparametrization `lpMadObj_smul_scale`, `isLPMadOptimal_scale_equiv`,
   `isLPFrontierAsset_iff_scale_one`, and `isLPFrontierAsset_iff_inv_card` (reconciling the
   unscaled objective at `main.tex:351` with the `1/T`-scaled Equation  at
   `main.tex:359`), and concrete `2 × 2` separation
   `exists_deviationMatrix_transpose_collapse_vs_madRisk_pos` for the `Aᵀ w` vs `A w`
   discrepancy in `main.tex` lines 351 and 360.

## Main declarations

- `madRisk`, `lpMadObj`, `IsLPMadOptimal`, `lpMadVal`, `continuous_lpMadObj`,
  `bddAbove_lpMadObj_image_stdSimplex`, `IsLPMadOptimal.lpMadObj_eq_lpMadVal`,
  `exists_isLPMadOptimal`.
- `IsLPAuxFeasible`, `lpAuxObj`, `IsLPAuxOptimal`, `lpAuxObj_le_lpMadObj_of_feasible`,
  `eq_abs_mulVec_of_isLPAuxOptimal`, `isLPMadOptimal_iff_isLPAuxOptimal`,
  `isLPAuxOptimal_iff_isLPMadOptimal_and_eq_abs`.
- `vanderbeiLPMatrix`, `vanderbeiLPRhs`, `vanderbeiLPCost`, `vanderbeiLPCost_dotProduct`,
  `isIneqPrimalFeasible_vanderbei_iff`, `isIneqPrimalOptimal_vanderbei_iff`,
  `exists_vanderbei_primal_and_dual_optimal`.
- `IsLPFrontierAsset`, `lpFrontierTarget`, `lpFrontierTarget_eq_one_iff`,
  `lpFrontierTarget_eq_zero_iff`, `lpFrontier_mono_of_lt`, `lpMadObj_smul_scale`,
  `isLPMadOptimal_scale_equiv`, `isLPFrontierAsset_iff_scale_one`,
  `isLPFrontierAsset_iff_inv_card`,
  `deviationMatrix_transpose_mulVec_const_eq_zero`,
  `deviationMatrix_transpose_mulVec_uniform_eq_zero`,
  `exists_deviationMatrix_transpose_collapse_vs_madRisk_pos`.

## Source correspondence

- `main.tex` (`arXiv:2306.12639v1`), Section
  (lines 340–367) and Equation  (lines 357–365).
-/

@[expose] public section

namespace Papers.arxiv_2306_12639

open Matrix Optimization ProbabilityTheory

/-! ### 1. `L¹`-MAD Objective and Attainability -/

section LPMadDefinitions

variable {τ ι : Type*} [Fintype τ] [Fintype ι]

/-- `L¹` Mean Absolute Deviation (MAD) risk functional `‖A *ᵥ w‖₁ = ∑ t, |(A *ᵥ w) t|`. -/
def madRisk (A : Matrix τ ι ℝ) (w : ι → ℝ) : ℝ :=
  ∑ t : τ, |(A *ᵥ w) t|

lemma madRisk_def (A : Matrix τ ι ℝ) (w : ι → ℝ) :
    madRisk A w = ∑ t : τ, |(A *ᵥ w) t| :=
  rfl

@[simp, grind =]
lemma madRisk_apply (A : Matrix τ ι ℝ) (w : ι → ℝ) :
    madRisk A w = ∑ t : τ, |∑ j : ι, A t j * w j| :=
  rfl

/-- The `L¹`-MAD risk of the zero portfolio is `0`. -/
theorem madRisk_zero (A : Matrix τ ι ℝ) : madRisk A 0 = 0 := by
  simp

/-- The `L¹`-MAD risk of any portfolio is nonnegative. -/
theorem madRisk_nonneg (A : Matrix τ ι ℝ) (w : ι → ℝ) : 0 ≤ madRisk A w :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Positive homogeneity of `madRisk`: `madRisk A (c • w) = |c| * madRisk A w`. -/
theorem madRisk_smul (A : Matrix τ ι ℝ) (c : ℝ) (w : ι → ℝ) :
    madRisk A (c • w) = |c| * madRisk A w := by
  simp only [madRisk_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    ← Finset.mul_sum]

/-- Vanderbei `L¹`-MAD portfolio objective `γ * (μ ⬝ᵥ w) - scale * madRisk A w`. -/
def lpMadObj (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma scale : ℝ) (w : ι → ℝ) : ℝ :=
  gamma * expectedReturn μ w - scale * madRisk A w

lemma lpMadObj_def (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma scale : ℝ) (w : ι → ℝ) :
    lpMadObj μ A gamma scale w = gamma * expectedReturn μ w - scale * madRisk A w :=
  rfl

@[simp, grind =]
lemma lpMadObj_zero (μ : ι → ℝ) (A : Matrix τ ι ℝ) (scale : ℝ) (w : ι → ℝ) :
    lpMadObj μ A 0 scale w = -scale * madRisk A w := by
  simp [lpMadObj_def]

/-- Optimality predicate for the Vanderbei `L¹`-MAD problem over `Optimization.piStdSimplex ι`. -/
def IsLPMadOptimal (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma scale : ℝ) (w : ι → ℝ) : Prop :=
  w ∈ Optimization.piStdSimplex ι ∧
    ∀ w' ∈ Optimization.piStdSimplex ι, lpMadObj μ A gamma scale w' ≤ lpMadObj μ A gamma scale w

lemma isLPMadOptimal_def (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma scale : ℝ) (w : ι → ℝ) :
    IsLPMadOptimal μ A gamma scale w =
      (w ∈ Optimization.piStdSimplex ι ∧
        ∀ w' ∈ Optimization.piStdSimplex ι,
          lpMadObj μ A gamma scale w' ≤ lpMadObj μ A gamma scale w) :=
  rfl

@[simp, grind =]
lemma isLPMadOptimal_iff {μ : ι → ℝ} {A : Matrix τ ι ℝ} {gamma scale : ℝ} {w : ι → ℝ} :
    IsLPMadOptimal μ A gamma scale w ↔
      w ∈ Optimization.piStdSimplex ι ∧
        ∀ w' ∈ Optimization.piStdSimplex ι,
          lpMadObj μ A gamma scale w' ≤ lpMadObj μ A gamma scale w :=
  Iff.rfl

/-- Membership in `Optimization.piStdSimplex ι` from `IsLPMadOptimal`. -/
theorem IsLPMadOptimal.mem_stdSimplex {μ : ι → ℝ} {A : Matrix τ ι ℝ} {gamma scale : ℝ}
    {w : ι → ℝ} (hw : IsLPMadOptimal μ A gamma scale w) :
    w ∈ Optimization.piStdSimplex ι :=
  hw.1

/-- Optimal value `sSup (lpMadObj μ A gamma scale '' Optimization.piStdSimplex ι)`. -/
noncomputable def lpMadVal (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma scale : ℝ) : ℝ :=
  sSup (lpMadObj μ A gamma scale '' Optimization.piStdSimplex ι)

lemma lpMadVal_def (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma scale : ℝ) :
    lpMadVal μ A gamma scale = sSup (lpMadObj μ A gamma scale '' Optimization.piStdSimplex ι) :=
  rfl

/-- Continuity of `lpMadObj μ A gamma scale` on `ι → ℝ`. -/
theorem continuous_lpMadObj (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma scale : ℝ) :
    Continuous (lpMadObj μ A gamma scale) := by
  have heq : lpMadObj μ A gamma scale =
      fun w ↦ gamma * (∑ j : ι, μ j * w j) - scale * (∑ t : τ, |∑ j : ι, A t j * w j|) := by
    ext w
    rw [lpMadObj_def, expectedReturn_apply, madRisk_apply]
  rw [heq]
  have hret : Continuous fun w : ι → ℝ ↦ ∑ j : ι, μ j * w j :=
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hmad : Continuous fun w : ι → ℝ ↦ ∑ t : τ, |∑ j : ι, A t j * w j| :=
    continuous_finsetSum Finset.univ fun t _ ↦
      (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)).abs
  exact (continuous_const.mul hret).sub (continuous_const.mul hmad)

/-- Boundedness above of `lpMadObj` on `Optimization.piStdSimplex ι`. -/
theorem bddAbove_lpMadObj_image_stdSimplex (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma scale : ℝ) :
    BddAbove (lpMadObj μ A gamma scale '' Optimization.piStdSimplex ι) :=
  (Optimization.isCompact_piStdSimplex.image (continuous_lpMadObj μ A gamma scale)).bddAbove

/-- Any `IsLPMadOptimal` portfolio attains `lpMadVal`. -/
theorem IsLPMadOptimal.lpMadObj_eq_lpMadVal {μ : ι → ℝ} {A : Matrix τ ι ℝ} {gamma scale : ℝ}
    {w : ι → ℝ} (hw : IsLPMadOptimal μ A gamma scale w) :
    lpMadObj μ A gamma scale w = lpMadVal μ A gamma scale := by
  refine le_antisymm
    (le_csSup (bddAbove_lpMadObj_image_stdSimplex μ A gamma scale) ⟨w, hw.1, rfl⟩) ?_
  rw [lpMadVal_def]
  refine csSup_le ⟨lpMadObj μ A gamma scale w, w, hw.1, rfl⟩ ?_
  rintro _ ⟨w', hw', rfl⟩
  exact hw.2 w' hw'

/-- Whenever `ι` is nonempty, the Vanderbei `L¹`-MAD problem attains its global maximum on
`Optimization.piStdSimplex ι`. -/
theorem exists_isLPMadOptimal [Nonempty ι] (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma scale : ℝ) :
    ∃ w, IsLPMadOptimal μ A gamma scale w :=
  Optimization.isCompact_piStdSimplex.exists_isMaxOn Optimization.nonempty_piStdSimplex
    (continuous_lpMadObj μ A gamma scale).continuousOn

end LPMadDefinitions

/-! ### 2. Epigraph Auxiliary LP Equivalence -/

section LPAuxiliaryEquivalence

variable {τ ι : Type*} [Fintype ι]

/-- Auxiliary LP feasibility predicate: `w ∈ piStdSimplex ι`, `0 ≤ v`, and
`-v t ≤ (A *ᵥ w) t ≤ v t` for all `t`. -/
def IsLPAuxFeasible (A : Matrix τ ι ℝ) (w : ι → ℝ) (v : τ → ℝ) : Prop :=
  w ∈ Optimization.piStdSimplex ι ∧ (∀ t : τ, 0 ≤ v t) ∧
    ∀ t : τ, -v t ≤ (A *ᵥ w) t ∧ (A *ᵥ w) t ≤ v t

lemma isLPAuxFeasible_def (A : Matrix τ ι ℝ) (w : ι → ℝ) (v : τ → ℝ) :
    IsLPAuxFeasible A w v =
      (w ∈ Optimization.piStdSimplex ι ∧ (∀ t : τ, 0 ≤ v t) ∧
        ∀ t : τ, -v t ≤ (A *ᵥ w) t ∧ (A *ᵥ w) t ≤ v t) :=
  rfl

@[simp, grind =]
lemma isLPAuxFeasible_iff {A : Matrix τ ι ℝ} {w : ι → ℝ} {v : τ → ℝ} :
    IsLPAuxFeasible A w v ↔
      w ∈ Optimization.piStdSimplex ι ∧ (∀ t : τ, 0 ≤ v t) ∧
        ∀ t : τ, -v t ≤ (A *ᵥ w) t ∧ (A *ᵥ w) t ≤ v t :=
  Iff.rfl

private lemma isLPAuxFeasible_abs (A : Matrix τ ι ℝ) {w : ι → ℝ}
    (hw : w ∈ Optimization.piStdSimplex ι) :
    IsLPAuxFeasible A w (fun t ↦ |(A *ᵥ w) t|) :=
  ⟨hw, fun t ↦ abs_nonneg ((A *ᵥ w) t), fun t ↦ ⟨neg_abs_le ((A *ᵥ w) t), le_abs_self _⟩⟩

variable [Fintype τ]

/-- Auxiliary LP objective `γ * (μ ⬝ᵥ w) - scale * ∑ t, v t`. -/
def lpAuxObj (μ : ι → ℝ) (gamma scale : ℝ) (w : ι → ℝ) (v : τ → ℝ) : ℝ :=
  gamma * expectedReturn μ w - scale * ∑ t : τ, v t

lemma lpAuxObj_def (μ : ι → ℝ) (gamma scale : ℝ) (w : ι → ℝ) (v : τ → ℝ) :
    lpAuxObj μ gamma scale w v = gamma * expectedReturn μ w - scale * ∑ t : τ, v t :=
  rfl

/-- Auxiliary epigraph LP optimality predicate. -/
def IsLPAuxOptimal (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma scale : ℝ)
    (w : ι → ℝ) (v : τ → ℝ) : Prop :=
  IsLPAuxFeasible A w v ∧
    ∀ w' v', IsLPAuxFeasible A w' v' → lpAuxObj μ gamma scale w' v' ≤ lpAuxObj μ gamma scale w v

lemma isLPAuxOptimal_def (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma scale : ℝ)
    (w : ι → ℝ) (v : τ → ℝ) :
    IsLPAuxOptimal μ A gamma scale w v =
      (IsLPAuxFeasible A w v ∧
        ∀ w' v', IsLPAuxFeasible A w' v' →
          lpAuxObj μ gamma scale w' v' ≤ lpAuxObj μ gamma scale w v) :=
  rfl

@[simp, grind =]
lemma isLPAuxOptimal_iff {μ : ι → ℝ} {A : Matrix τ ι ℝ} {gamma scale : ℝ}
    {w : ι → ℝ} {v : τ → ℝ} :
    IsLPAuxOptimal μ A gamma scale w v ↔
      IsLPAuxFeasible A w v ∧
        ∀ w' v', IsLPAuxFeasible A w' v' →
          lpAuxObj μ gamma scale w' v' ≤ lpAuxObj μ gamma scale w v :=
  Iff.rfl

@[simp]
private lemma lpAuxObj_abs_eq_lpMadObj (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma scale : ℝ)
    (w : ι → ℝ) :
    lpAuxObj μ gamma scale w (fun t ↦ |(A *ᵥ w) t|) = lpMadObj μ A gamma scale w := by
  rw [lpAuxObj_def, lpMadObj_def, madRisk_def]

/-- For `0 ≤ scale`, every auxiliary LP feasible pair `(w, v)` satisfies
`lpAuxObj μ gamma scale w v ≤ lpMadObj μ A gamma scale w`. -/
theorem lpAuxObj_le_lpMadObj_of_feasible {μ : ι → ℝ} {A : Matrix τ ι ℝ} {gamma scale : ℝ}
    (hscale : 0 ≤ scale) {w : ι → ℝ} {v : τ → ℝ} (hf : IsLPAuxFeasible A w v) :
    lpAuxObj μ gamma scale w v ≤ lpMadObj μ A gamma scale w := by
  rw [lpAuxObj_def, lpMadObj_def, madRisk_def]
  have hsum : ∑ t : τ, |(A *ᵥ w) t| ≤ ∑ t : τ, v t :=
    Finset.sum_le_sum fun t _ ↦ abs_le.mpr (hf.2.2 t)
  linarith [mul_le_mul_of_nonneg_left hsum hscale]

/-- At any auxiliary LP optimal solution `(w, v)` with `0 < scale`, the auxiliary variables
tighten to `v t = |(A *ᵥ w) t|`. -/
theorem eq_abs_mulVec_of_isLPAuxOptimal {μ : ι → ℝ} {A : Matrix τ ι ℝ} {gamma scale : ℝ}
    (hscale : 0 < scale) {w : ι → ℝ} {v : τ → ℝ} (hopt : IsLPAuxOptimal μ A gamma scale w v) :
    ∀ t : τ, v t = |(A *ᵥ w) t| := by
  have hle : lpAuxObj μ gamma scale w (fun t ↦ |(A *ᵥ w) t|) ≤ lpAuxObj μ gamma scale w v :=
    hopt.2 w (fun t ↦ |(A *ᵥ w) t|) (isLPAuxFeasible_abs A hopt.1.1)
  rw [lpAuxObj_def, lpAuxObj_def] at hle
  have hsum_le : ∑ t : τ, v t ≤ ∑ t : τ, |(A *ᵥ w) t| := by
    have hmul : scale * ∑ t : τ, v t ≤ scale * ∑ t : τ, |(A *ᵥ w) t| := by linarith
    exact le_of_mul_le_mul_left hmul hscale
  have hdiff_nonpos : ∑ t : τ, (v t - |(A *ᵥ w) t|) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hdiff_nonneg : ∀ t : τ, 0 ≤ v t - |(A *ᵥ w) t| := fun t ↦
    sub_nonneg.mpr (abs_le.mpr (hopt.1.2.2 t))
  have hsum_eq : ∑ t : τ, (v t - |(A *ᵥ w) t|) = 0 :=
    le_antisymm hdiff_nonpos (Finset.sum_nonneg fun t _ ↦ hdiff_nonneg t)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ hdiff_nonneg t).mp hsum_eq
  intro t
  exact sub_eq_zero.mp (hzero t (Finset.mem_univ t))

/-- Exact correspondence between `IsLPMadOptimal` and `IsLPAuxOptimal` with `v = |A *ᵥ w|` when
`0 < scale`. -/
theorem isLPMadOptimal_iff_isLPAuxOptimal {μ : ι → ℝ} {A : Matrix τ ι ℝ} {gamma scale : ℝ}
    (hscale : 0 < scale) {w : ι → ℝ} :
    IsLPMadOptimal μ A gamma scale w ↔ IsLPAuxOptimal μ A gamma scale w (fun t ↦ |(A *ᵥ w) t|) := by
  constructor
  · intro hw
    refine ⟨isLPAuxFeasible_abs A hw.1, fun w' v' hf' ↦ ?_⟩
    rw [lpAuxObj_abs_eq_lpMadObj]
    exact (lpAuxObj_le_lpMadObj_of_feasible hscale.le hf').trans (hw.2 w' hf'.1)
  · intro haux
    refine ⟨haux.1.1, fun w' hw' ↦ ?_⟩
    rw [← lpAuxObj_abs_eq_lpMadObj, ← lpAuxObj_abs_eq_lpMadObj μ A gamma scale w]
    exact haux.2 w' (fun t ↦ |(A *ᵥ w') t|) (isLPAuxFeasible_abs A hw')

/-- Full equivalence characterizing auxiliary LP optimality `IsLPAuxOptimal μ A gamma scale w v`
when `0 < scale`. -/
theorem isLPAuxOptimal_iff_isLPMadOptimal_and_eq_abs {μ : ι → ℝ} {A : Matrix τ ι ℝ}
    {gamma scale : ℝ} (hscale : 0 < scale) {w : ι → ℝ} {v : τ → ℝ} :
    IsLPAuxOptimal μ A gamma scale w v ↔
      IsLPMadOptimal μ A gamma scale w ∧ ∀ t : τ, v t = |(A *ᵥ w) t| := by
  constructor
  · intro hopt
    have heq : v = fun t ↦ |(A *ᵥ w) t| := funext (eq_abs_mulVec_of_isLPAuxOptimal hscale hopt)
    subst heq
    exact ⟨(isLPMadOptimal_iff_isLPAuxOptimal hscale).mpr hopt, fun _ ↦ rfl⟩
  · rintro ⟨hw, hv⟩
    have heq : v = fun t ↦ |(A *ᵥ w) t| := funext hv
    rw [heq]
    exact (isLPMadOptimal_iff_isLPAuxOptimal hscale).mp hw

end LPAuxiliaryEquivalence

/-! ### 3. Inequality-Form Vanderbei LP and Strong Duality -/

section VanderbeiStrongDualityBridge

variable {τ ι : Type*}

/-- Constraint matrix for the inequality-form LP `(vanderbeiLPMatrix A) *ᵥ x ≥ vanderbeiLPRhs`,
encoding `∑ j, w j = 1` and `-v t ≤ (A *ᵥ w) t ≤ v t`. -/
noncomputable def vanderbeiLPMatrix (A : Matrix τ ι ℝ) :
    Matrix ((Unit ⊕ Unit) ⊕ (τ ⊕ τ)) (ι ⊕ τ) ℝ :=
  let _ := Classical.decEq τ
  Matrix.of fun r c ↦ match r, c with
    | .inl (.inl ()), .inl _ => 1
    | .inl (.inl ()), .inr _ => 0
    | .inl (.inr ()), .inl _ => -1
    | .inl (.inr ()), .inr _ => 0
    | .inr (.inl t), .inl j => A t j
    | .inr (.inl t), .inr t' => if t = t' then 1 else 0
    | .inr (.inr t), .inl j => -A t j
    | .inr (.inr t), .inr t' => if t = t' then 1 else 0

lemma vanderbeiLPMatrix_def (A : Matrix τ ι ℝ) :
    vanderbeiLPMatrix A =
      (let _ := Classical.decEq τ
      Matrix.of fun r c ↦ match r, c with
        | .inl (.inl ()), .inl _ => 1
        | .inl (.inl ()), .inr _ => 0
        | .inl (.inr ()), .inl _ => -1
        | .inl (.inr ()), .inr _ => 0
        | .inr (.inl t), .inl j => A t j
        | .inr (.inl t), .inr t' => if t = t' then 1 else 0
        | .inr (.inr t), .inl j => -A t j
        | .inr (.inr t), .inr t' => if t = t' then 1 else 0) :=
  rfl

/-- Right-hand side vector for the inequality-form Vanderbei LP. -/
def vanderbeiLPRhs : (Unit ⊕ Unit) ⊕ (τ ⊕ τ) → ℝ
  | .inl (.inl ()) => 1
  | .inl (.inr ()) => -1
  | .inr (.inl _) => 0
  | .inr (.inr _) => 0

lemma vanderbeiLPRhs_def :
    (vanderbeiLPRhs : (Unit ⊕ Unit) ⊕ (τ ⊕ τ) → ℝ) = fun
      | .inl (.inl ()) => 1
      | .inl (.inr ()) => -1
      | .inr (.inl _) => 0
      | .inr (.inr _) => 0 :=
  rfl

/-- Minimization cost vector for the inequality-form Vanderbei LP, equal to `-lpAuxObj`. -/
def vanderbeiLPCost (μ : ι → ℝ) (gamma scale : ℝ) : ι ⊕ τ → ℝ :=
  Sum.elim (fun j ↦ -(gamma * μ j)) (fun _ ↦ scale)

lemma vanderbeiLPCost_def (μ : ι → ℝ) (gamma scale : ℝ) :
    vanderbeiLPCost (τ := τ) μ gamma scale =
      Sum.elim (fun j ↦ -(gamma * μ j)) (fun _ ↦ scale) :=
  rfl

section BridgeProofs

variable [Fintype τ] [Fintype ι]

private lemma vanderbeiLPMatrix_mulVec_inl_inl (A : Matrix τ ι ℝ) (x : ι ⊕ τ → ℝ) :
    (vanderbeiLPMatrix A *ᵥ x) (.inl (.inl ())) = ∑ j : ι, x (.inl j) := by
  classical
  simp [vanderbeiLPMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma vanderbeiLPMatrix_mulVec_inl_inr (A : Matrix τ ι ℝ) (x : ι ⊕ τ → ℝ) :
    (vanderbeiLPMatrix A *ᵥ x) (.inl (.inr ())) = -∑ j : ι, x (.inl j) := by
  classical
  simp [vanderbeiLPMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.sum_neg_distrib]

private lemma vanderbeiLPMatrix_mulVec_inr_inl (A : Matrix τ ι ℝ) (x : ι ⊕ τ → ℝ) (t : τ) :
    (vanderbeiLPMatrix A *ᵥ x) (.inr (.inl t)) =
      (A *ᵥ fun j ↦ x (.inl j)) t + x (.inr t) := by
  classical
  simp [vanderbeiLPMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul]

private lemma vanderbeiLPMatrix_mulVec_inr_inr (A : Matrix τ ι ℝ) (x : ι ⊕ τ → ℝ) (t : τ) :
    (vanderbeiLPMatrix A *ᵥ x) (.inr (.inr t)) =
      -(A *ᵥ fun j ↦ x (.inl j)) t + x (.inr t) := by
  classical
  simp [vanderbeiLPMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul,
    Finset.sum_neg_distrib]

/-- Exact dot-product identity `vanderbeiLPCost μ gamma scale ⬝ᵥ x = -lpAuxObj ...`. -/
theorem vanderbeiLPCost_dotProduct (μ : ι → ℝ) (gamma scale : ℝ) (x : ι ⊕ τ → ℝ) :
    vanderbeiLPCost μ gamma scale ⬝ᵥ x =
      -lpAuxObj μ gamma scale (fun j ↦ x (.inl j)) (fun t ↦ x (.inr t)) := by
  rw [vanderbeiLPCost_def, lpAuxObj_def, expectedReturn_apply, dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, mul_assoc,
    ← Finset.mul_sum]
  ring

/-- Equivalence between `LinearProgramming.IsIneqPrimalFeasible` for `vanderbeiLPMatrix A` and
auxiliary LP feasibility `IsLPAuxFeasible`. -/
theorem isIneqPrimalFeasible_vanderbei_iff (A : Matrix τ ι ℝ) (x : ι ⊕ τ → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (vanderbeiLPMatrix A) vanderbeiLPRhs x ↔
      IsLPAuxFeasible A (fun j ↦ x (.inl j)) (fun t ↦ x (.inr t)) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isLPAuxFeasible_iff,
    Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
  constructor
  · rintro ⟨hcon, hnn⟩
    refine ⟨⟨fun j ↦ hnn (.inl j), le_antisymm ?_ ?_⟩, fun t ↦ hnn (.inr t), fun t ↦ ⟨?_, ?_⟩⟩
    · have h := hcon (.inl (.inr ()))
      rw [vanderbeiLPRhs, vanderbeiLPMatrix_mulVec_inl_inr] at h
      linarith
    · have h := hcon (.inl (.inl ()))
      rw [vanderbeiLPRhs, vanderbeiLPMatrix_mulVec_inl_inl] at h
      linarith
    · have h := hcon (.inr (.inl t))
      rw [vanderbeiLPRhs, vanderbeiLPMatrix_mulVec_inr_inl] at h
      linarith
    · have h := hcon (.inr (.inr t))
      rw [vanderbeiLPRhs, vanderbeiLPMatrix_mulVec_inr_inr] at h
      linarith
  · rintro ⟨⟨hw0, hw1⟩, hv0, hbound⟩
    refine ⟨fun r ↦ ?_, Sum.rec hw0 hv0⟩
    rcases r with (⟨⟩ | ⟨⟩) | (t | t)
    · rw [vanderbeiLPRhs, vanderbeiLPMatrix_mulVec_inl_inl]; exact hw1.ge
    · rw [vanderbeiLPRhs, vanderbeiLPMatrix_mulVec_inl_inr]; linarith
    · rw [vanderbeiLPRhs, vanderbeiLPMatrix_mulVec_inr_inl]; linarith [(hbound t).1]
    · rw [vanderbeiLPRhs, vanderbeiLPMatrix_mulVec_inr_inr]; linarith [(hbound t).2]

/-- Equivalence between `LinearProgramming.IsIneqPrimalOptimal` for the Vanderbei LP and
auxiliary LP optimality `IsLPAuxOptimal`. -/
theorem isIneqPrimalOptimal_vanderbei_iff (μ : ι → ℝ) (A : Matrix τ ι ℝ)
    (gamma scale : ℝ) (x : ι ⊕ τ → ℝ) :
    LinearProgramming.IsIneqPrimalOptimal (vanderbeiLPMatrix A) vanderbeiLPRhs
        (vanderbeiLPCost μ gamma scale) x ↔
      IsLPAuxOptimal μ A gamma scale (fun j ↦ x (.inl j)) (fun t ↦ x (.inr t)) := by
  rw [LinearProgramming.isIneqPrimalOptimal_iff, isLPAuxOptimal_iff,
    isIneqPrimalFeasible_vanderbei_iff]
  refine and_congr Iff.rfl ⟨fun hopt w' v' hf' ↦ ?_, fun hopt x' hx' ↦ ?_⟩
  · have hfeas : LinearProgramming.IsIneqPrimalFeasible (vanderbeiLPMatrix A) vanderbeiLPRhs
        (Sum.elim w' v') := (isIneqPrimalFeasible_vanderbei_iff A (Sum.elim w' v')).mpr hf'
    have hle := hopt (Sum.elim w' v') hfeas
    rw [vanderbeiLPCost_dotProduct, vanderbeiLPCost_dotProduct] at hle
    simpa using hle
  · have hf' : IsLPAuxFeasible A (fun j ↦ x' (.inl j)) (fun t ↦ x' (.inr t)) :=
      (isIneqPrimalFeasible_vanderbei_iff A x').mp hx'
    have hle := hopt _ _ hf'
    rw [vanderbeiLPCost_dotProduct, vanderbeiLPCost_dotProduct]
    linarith

/-- **Strong duality for the Vanderbei `L¹`-MAD LP**: whenever `ι` is nonempty and `0 ≤ scale`,
both the inequality-form primal and dual Vanderbei LPs attain optimal solutions with zero duality
gap, certifying an auxiliary LP optimal portfolio `(w, v)`. -/
theorem exists_vanderbei_primal_and_dual_optimal [Nonempty ι]
    (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma : ℝ) {scale : ℝ} (hscale : 0 ≤ scale) :
    ∃ (x : ι ⊕ τ → ℝ) (y : (Unit ⊕ Unit) ⊕ (τ ⊕ τ) → ℝ),
      LinearProgramming.IsIneqPrimalOptimal (vanderbeiLPMatrix A) vanderbeiLPRhs
        (vanderbeiLPCost μ gamma scale) x ∧
      LinearProgramming.IsIneqDualOptimal (vanderbeiLPMatrix A) vanderbeiLPRhs
        (vanderbeiLPCost μ gamma scale) y ∧
      vanderbeiLPCost μ gamma scale ⬝ᵥ x = vanderbeiLPRhs ⬝ᵥ y ∧
      IsLPAuxOptimal μ A gamma scale (fun j ↦ x (.inl j)) (fun t ↦ x (.inr t)) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let w₀ : ι → ℝ := Pi.single i₀ 1
  let v₀ : τ → ℝ := fun t ↦ |(A *ᵥ w₀) t|
  have hfeas : ∃ x : ι ⊕ τ → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (vanderbeiLPMatrix A) vanderbeiLPRhs x := by
    refine ⟨Sum.elim w₀ v₀, (isIneqPrimalFeasible_vanderbei_iff A _).mpr ?_⟩
    exact isLPAuxFeasible_abs A (Optimization.single_mem_piStdSimplex i₀)
  let Mabs : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |μ j|)
  have hbdd : BddBelow ((vanderbeiLPCost μ gamma scale ⬝ᵥ ·) ''
      {x : ι ⊕ τ → ℝ |
        LinearProgramming.IsIneqPrimalFeasible (vanderbeiLPMatrix A) vanderbeiLPRhs x}) := by
    refine ⟨-(|gamma| * Mabs), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hf := (isIneqPrimalFeasible_vanderbei_iff A x).mp hx
    dsimp only
    rw [vanderbeiLPCost_dotProduct, lpAuxObj_def]
    have hprob : ProbabilityTheory.IsProbDist (fun j ↦ x (.inl j)) :=
      Optimization.mem_piStdSimplex_iff.mp hf.1
    have hexp_abs : |expectedReturn μ (fun j ↦ x (.inl j))| ≤ Mabs := by
      rw [expectedReturn_apply]
      calc |∑ j : ι, μ j * x (.inl j)|
          ≤ ∑ j : ι, |μ j * x (.inl j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : ι, |μ j| * x (.inl j) := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (hprob.nonneg j)]
        _ ≤ ∑ j : ι, Mabs * x (.inl j) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' (fun k ↦ |μ k|) (Finset.mem_univ j))
              (hprob.nonneg j)
        _ = Mabs * ∑ j : ι, x (.inl j) := (Finset.mul_sum _ _ _).symm
        _ = Mabs := by rw [hprob.sum_eq_one, mul_one]
    have hgamma_bound : -(gamma * expectedReturn μ (fun j ↦ x (.inl j))) ≥ -(|gamma| * Mabs) := by
      have h1 : gamma * expectedReturn μ (fun j ↦ x (.inl j)) ≤
          |gamma * expectedReturn μ (fun j ↦ x (.inl j))| := le_abs_self _
      have h2 : |gamma * expectedReturn μ (fun j ↦ x (.inl j))| ≤ |gamma| * Mabs := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hexp_abs (abs_nonneg gamma)
      linarith
    have hv_nonneg : 0 ≤ scale * ∑ t : τ, x (.inr t) :=
      mul_nonneg hscale (Finset.sum_nonneg fun t _ ↦ hf.2.1 t)
    linarith
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas hbdd
  exact ⟨x, y, hx, hy, hEq, (isIneqPrimalOptimal_vanderbei_iff μ A gamma scale x).mp hx⟩

end BridgeProofs

end VanderbeiStrongDualityBridge

/-! ### 4. Parametric Frontier Monotonicity, Scale Invariance, and Discrepancy Witness -/

section LPFrontierAndErratumWitness

variable {τ ι : Type*} [Fintype τ] [Fintype ι]

/-- Asset `i` is active on the Vanderbei `L¹`-MAD efficient frontier if there exists `γ ≥ 0` and an
LP-optimal portfolio `w` with `w i ≠ 0`. -/
def IsLPFrontierAsset (μ : ι → ℝ) (A : Matrix τ ι ℝ) (scale : ℝ) (i : ι) : Prop :=
  ∃ gamma : ℝ, 0 ≤ gamma ∧ ∃ w, IsLPMadOptimal μ A gamma scale w ∧ w i ≠ 0

lemma isLPFrontierAsset_def (μ : ι → ℝ) (A : Matrix τ ι ℝ) (scale : ℝ) (i : ι) :
    IsLPFrontierAsset μ A scale i =
      ∃ gamma : ℝ, 0 ≤ gamma ∧ ∃ w, IsLPMadOptimal μ A gamma scale w ∧ w i ≠ 0 :=
  rfl

@[simp, grind =]
lemma isLPFrontierAsset_iff {μ : ι → ℝ} {A : Matrix τ ι ℝ} {scale : ℝ} {i : ι} :
    IsLPFrontierAsset μ A scale i ↔
      ∃ gamma : ℝ, 0 ≤ gamma ∧ ∃ w, IsLPMadOptimal μ A gamma scale w ∧ w i ≠ 0 :=
  Iff.rfl

/-- Binary indicator `lpFrontierTarget` for assets selected along the Vanderbei LP frontier. -/
noncomputable def lpFrontierTarget (μ : ι → ℝ) (A : Matrix τ ι ℝ) (scale : ℝ) (i : ι) : ℝ :=
  by classical exact if IsLPFrontierAsset μ A scale i then 1 else 0

lemma lpFrontierTarget_def (μ : ι → ℝ) (A : Matrix τ ι ℝ) (scale : ℝ) (i : ι) :
    lpFrontierTarget μ A scale i =
      (by classical exact if IsLPFrontierAsset μ A scale i then 1 else 0) :=
  rfl

/-- Characterization of `lpFrontierTarget μ A scale i = 1`. -/
theorem lpFrontierTarget_eq_one_iff (μ : ι → ℝ) (A : Matrix τ ι ℝ) (scale : ℝ) (i : ι) :
    lpFrontierTarget μ A scale i = 1 ↔ IsLPFrontierAsset μ A scale i := by
  classical
  rw [lpFrontierTarget_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Characterization of `lpFrontierTarget μ A scale i = 0`. -/
theorem lpFrontierTarget_eq_zero_iff (μ : ι → ℝ) (A : Matrix τ ι ℝ) (scale : ℝ) (i : ι) :
    lpFrontierTarget μ A scale i = 0 ↔ ¬IsLPFrontierAsset μ A scale i := by
  classical
  rw [lpFrontierTarget_def]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- **Parametric LP frontier monotonicity**: as the return weight `γ ≥ 0` increases from `gamma₁`
to `gamma₂` at a fixed positive risk scale, both optimal expected return `μ ⬝ᵥ w` and optimal
`L¹`-MAD risk `madRisk A w` are nondecreasing. -/
theorem lpFrontier_mono_of_lt {μ : ι → ℝ} {A : Matrix τ ι ℝ} {gamma₁ gamma₂ scale : ℝ}
    (hgamma₁ : 0 ≤ gamma₁) (hlt : gamma₁ < gamma₂) (hscale : 0 < scale) {w₁ w₂ : ι → ℝ}
    (hw₁ : IsLPMadOptimal μ A gamma₁ scale w₁) (hw₂ : IsLPMadOptimal μ A gamma₂ scale w₂) :
    expectedReturn μ w₁ ≤ expectedReturn μ w₂ ∧ madRisk A w₁ ≤ madRisk A w₂ := by
  have h1 : lpMadObj μ A gamma₁ scale w₂ ≤ lpMadObj μ A gamma₁ scale w₁ := hw₁.2 w₂ hw₂.1
  have h2 : lpMadObj μ A gamma₂ scale w₁ ≤ lpMadObj μ A gamma₂ scale w₂ := hw₂.2 w₁ hw₁.1
  simp only [lpMadObj_def] at h1 h2
  have hdiff : 0 ≤ (gamma₂ - gamma₁) * (expectedReturn μ w₂ - expectedReturn μ w₁) := by
    linarith
  have hret : expectedReturn μ w₁ ≤ expectedReturn μ w₂ := by
    nlinarith [sub_pos.mpr hlt]
  have hrisk : madRisk A w₁ ≤ madRisk A w₂ := by
    have hmul : 0 ≤ gamma₁ * (expectedReturn μ w₂ - expectedReturn μ w₁) :=
      mul_nonneg hgamma₁ (sub_nonneg.mpr hret)
    nlinarith
  exact ⟨hret, hrisk⟩

/-- Rescaling identity dividing the Vanderbei `L¹`-MAD objective by any nonzero `scale`:
`scale⁻¹ * lpMadObj μ A gamma scale w = lpMadObj μ A (gamma / scale) 1 w`. -/
theorem lpMadObj_smul_scale (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma : ℝ) {scale : ℝ}
    (hscale : scale ≠ 0) (w : ι → ℝ) :
    scale⁻¹ * lpMadObj μ A gamma scale w = lpMadObj μ A (gamma / scale) 1 w := by
  simp only [lpMadObj_def, one_mul, div_eq_mul_inv]
  calc scale⁻¹ * (gamma * expectedReturn μ w - scale * madRisk A w)
      = gamma * scale⁻¹ * expectedReturn μ w - (scale⁻¹ * scale) * madRisk A w := by ring
    _ = gamma * scale⁻¹ * expectedReturn μ w - madRisk A w := by
        rw [inv_mul_cancel₀ hscale, one_mul]

/-- Positive scale invariance of Vanderbei `L¹`-MAD optimality: for `0 < scale`, optimizing with
parameters `(gamma, scale)` is equivalent to optimizing with unit risk scale `(gamma / scale, 1)`.
-/
theorem isLPMadOptimal_scale_equiv (μ : ι → ℝ) (A : Matrix τ ι ℝ) (gamma : ℝ) {scale : ℝ}
    (hscale : 0 < scale) (w : ι → ℝ) :
    IsLPMadOptimal μ A gamma scale w ↔ IsLPMadOptimal μ A (gamma / scale) 1 w := by
  have hinv : 0 < scale⁻¹ := inv_pos.mpr hscale
  simp only [isLPMadOptimal_iff]
  refine and_congr Iff.rfl (forall₂_congr fun w' _ ↦ ?_)
  rw [← mul_le_mul_iff_of_pos_left hinv, lpMadObj_smul_scale μ A gamma hscale.ne' w',
    lpMadObj_smul_scale μ A gamma hscale.ne' w]

/-- Positive scale invariance of the Vanderbei LP active-asset set: any positive risk scale
`0 < scale` yields the exact same frontier support as `scale = 1` under `γ ↦ γ / scale`. -/
theorem isLPFrontierAsset_iff_scale_one (μ : ι → ℝ) (A : Matrix τ ι ℝ) {scale : ℝ}
    (hscale : 0 < scale) (i : ι) :
    IsLPFrontierAsset μ A scale i ↔ IsLPFrontierAsset μ A 1 i := by
  constructor
  · rintro ⟨gamma, hgamma, w, hw, hwi⟩
    exact ⟨gamma / scale, div_nonneg hgamma hscale.le, w,
      (isLPMadOptimal_scale_equiv μ A gamma hscale w).mp hw, hwi⟩
  · rintro ⟨gamma', hgamma', w, hw', hwi⟩
    refine ⟨gamma' * scale, mul_nonneg hgamma' hscale.le, w, ?_, hwi⟩
    refine (isLPMadOptimal_scale_equiv μ A (gamma' * scale) hscale w).mpr ?_
    rwa [mul_div_cancel_right₀ gamma' hscale.ne']

/-- Time-averaged scale invariance of the Vanderbei LP active-asset set: whenever `τ` is nonempty,
using the `1 / |τ|` risk scale `(Fintype.card τ : ℝ)⁻¹` yields the exact same frontier support as
`scale = 1`. -/
theorem isLPFrontierAsset_iff_inv_card [Nonempty τ] (μ : ι → ℝ) (A : Matrix τ ι ℝ)
    (i : ι) :
    IsLPFrontierAsset μ A (Fintype.card τ : ℝ)⁻¹ i ↔ IsLPFrontierAsset μ A 1 i :=
  isLPFrontierAsset_iff_scale_one μ A (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) i

/-- For any return matrix `X`, multiplying `(deviationMatrix X)ᵀ` by any constant vector `fun _ ↦ c`
collapses identically to zero because every column of `deviationMatrix X` sums to zero. -/
theorem deviationMatrix_transpose_mulVec_const_eq_zero {τ' ι' : Type*} [Fintype τ']
    (X : Matrix τ' ι' ℝ) (c : ℝ) :
    (deviationMatrix X)ᵀ *ᵥ (fun _ : τ' ↦ c) = 0 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
  rw [← Finset.sum_mul, deviationMatrix_col_sum_eq_zero X j, zero_mul]

/-- For any square `N × N` return matrix `X`, applying `(deviationMatrix X)ᵀ` to the uniform
portfolio `fun _ ↦ (N : ℝ)⁻¹` yields `0`. -/
theorem deviationMatrix_transpose_mulVec_uniform_eq_zero {N : ℕ}
    (X : Matrix (Fin N) (Fin N) ℝ) :
    (deviationMatrix X)ᵀ *ᵥ (fun _ : Fin N ↦ (N : ℝ)⁻¹) = 0 :=
  deviationMatrix_transpose_mulVec_const_eq_zero X (N : ℝ)⁻¹

/-- Concrete `2 × 2` separation witness for the `Aᵀ w` vs `A w` discrepancy: on the uniform
portfolio `w = (1/2, 1/2) ∈ Optimization.piStdSimplex (Fin 2)`, the transposed formulation
collapses to `madRisk (deviationMatrix X)ᵀ w = 0`, whereas `madRisk (deviationMatrix X) w = 2 > 0`.
-/
theorem exists_deviationMatrix_transpose_collapse_vs_madRisk_pos :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ),
      w ∈ Optimization.piStdSimplex (Fin 2) ∧
        madRisk (deviationMatrix X)ᵀ w = 0 ∧
        madRisk (deviationMatrix X) w = 2 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun t _ ↦ if t = 0 then 1 else -1
  let w : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  refine ⟨X, w, ?_, ?_, ?_⟩
  · rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    simp [w]
  · rw [madRisk_def]
    dsimp only [w]
    rw [deviationMatrix_transpose_mulVec_const_eq_zero X (2 : ℝ)⁻¹]
    simp
  · have hdev : deviationMatrix X = X := by
      ext t j
      rw [deviationMatrix_apply, sampleMeanReturns_apply]
      fin_cases t <;> simp [X, Fin.sum_univ_two]
    rw [madRisk_def, hdev]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, X, w]
    norm_num

end LPFrontierAndErratumWitness

end Papers.arxiv_2306_12639
