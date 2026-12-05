module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cavoretto, Alessandra De Rossi,
   Sandro Lancellotti, "Bayesian Approach for Radial Kernel Parameter Tuning", arXiv:2311.04311,
   https://arxiv.org/abs/2311.04311. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04311.RBFTheory
public import Papers.arxiv_2311_04311.GaussianProcessBO
public import Papers.arxiv_2311_04311.WendlandPosDef

/-!
# Bayesian Optimization and RBF-BO Shape-Parameter Selection Algorithms

Formalization under standard Lean axioms of Section 4 (Algorithms) of Roberto Cavoretto,
Alessandra De Rossi, and Sandro Lancellotti, *"Bayesian Approach for Radial Kernel Parameter
Tuning"* (`arXiv:2311.04311`).

## Main declarations

* `Papers.arxiv_2311_04311.trainSize`, `Papers.arxiv_2311_04311.valSize`,
  `Papers.arxiv_2311_04311.trainSize_eq_natFloor`, `Papers.arxiv_2311_04311.valSize_eq_natCeil`,
  `Papers.arxiv_2311_04311.trainSize_add_valSize`, `Papers.arxiv_2311_04311.trainIndex`,
  `Papers.arxiv_2311_04311.valIndex`, `Papers.arxiv_2311_04311.splitTrain`,
  `Papers.arxiv_2311_04311.splitVal`, `Papers.arxiv_2311_04311.range_splitTrain_subset`:
  the 80%/20% training/validation index partition, floor/ceiling cardinalities, injectivity
  preservation, and center-prefix inclusion under splitting.
* `Papers.arxiv_2311_04311.validationMAE`, `Papers.arxiv_2311_04311.validationMAE_nonneg`,
  `Papers.arxiv_2311_04311.abs_sub_le_validationMAE`,
  `Papers.arxiv_2311_04311.validationMAE_eq_zero_iff`,
  `Papers.arxiv_2311_04311.isMaxOn_neg_validationMAE_iff`:
  validation maximum absolute error $\mathrm{MAE}_{X_{\mathrm{val}}, F_{\mathrm{val}}}$ and
  equivalence between maximizing $-\mathrm{MAE}$ and minimizing $\mathrm{MAE}$.
* `Papers.arxiv_2311_04311.rbfEval`, `Papers.arxiv_2311_04311.rbfEval_self`,
  `Papers.arxiv_2311_04311.rbfEval_of_ne`, `Papers.arxiv_2311_04311.rbfEval_interp_exact`,
  `Papers.arxiv_2311_04311.rbfEval_approx_leastSquares`:
  unified RBF evaluation procedure dispatching between exact kernel interpolation when
  $\tilde{X} = X$ and full-rank least-squares RBF approximation otherwise.
* `Papers.arxiv_2311_04311.BOState`, `Papers.arxiv_2311_04311.boInit`,
  `Papers.arxiv_2311_04311.boBestIdx`, `Papers.arxiv_2311_04311.boBestValue`,
  `Papers.arxiv_2311_04311.boBestParam`, `Papers.arxiv_2311_04311.boAcqScore`,
  `Papers.arxiv_2311_04311.boStep`, `Papers.arxiv_2311_04311.boRun`,
  `Papers.arxiv_2311_04311.boRun_length`, `Papers.arxiv_2311_04311.boRun_values_eq`,
  `Papers.arxiv_2311_04311.boRun_mem_domain`, `Papers.arxiv_2311_04311.boBestValue_le_boStep`,
  `Papers.arxiv_2311_04311.boBestValue_mono`, `Papers.arxiv_2311_04311.boBestParam_isMaxOn`:
  Bayesian optimization state, Expected Improvement acquisition scoring, sequential updates,
  domain invariance, monotone incumbent improvement, and empirical maximality.
* `Papers.arxiv_2311_04311.rbfBOObjective`, `Papers.arxiv_2311_04311.rbfBO`,
  `Papers.arxiv_2311_04311.rbfBO_param_mem_domain`,
  `Papers.arxiv_2311_04311.rbfBO_valMAE_optimal`,
  `Papers.arxiv_2311_04311.rbfBO_interp_exact_and_powerBound`,
  `Papers.arxiv_2311_04311.rbfBO_approx_unique_leastSquares`,
  `Papers.arxiv_2311_04311.exists_planar_rbfBO_interpolation_and_approx_witness`:
  end-to-end $\mathrm{RBF\text{-}BO}$ shape-parameter tuning pipeline, validation MAE optimality,
  native-space power-function error bounds in interpolation, unique full-rank least-squares
  recovery in approximation, and a planar Wendland-$C^2$ / Matérn-$5/2$ witness.

## Source correspondence

`revised_jcam_paper_clean_version.tex`, Section 4
(`\label{algorithms}`, lines 441--558):
* Training/validation split (lines 450--455): `trainSize`, `valSize`, `trainSize_eq_natFloor`,
  `valSize_eq_natCeil`, `trainSize_add_valSize`, `trainIndex`, `valIndex`, `splitTrain`, `splitVal`,
  `range_splitTrain_subset`.
* Validation Maximum Absolute Error (`\eqref{MAE}`, lines 495--500): `validationMAE` and its
  nonnegativity, entrywise bound, zero characterization, and sign-reversal optimality equivalence.
* Algorithm 2 (`\textbf{RBF}`, lines 503--526): `rbfEval`, `rbfEval_self`,
  `rbfEval_of_ne`, `rbfEval_interp_exact`, `rbfEval_approx_leastSquares`.
* Algorithm 1 (`\textbf{BO}`, lines 459--491): `BOState`, `boInit`, `boBestIdx`,
  `boBestValue`, `boBestParam`, `boAcqScore`, `boStep`, `boRun`, and trajectory invariants.
* Algorithm 3 (`\textbf{RBF-BO}`, lines 533--557): `rbfBOObjective`, `rbfBO`,
  and end-to-end optimality, interpolation, and least-squares approximation theorems.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2311_04311

/-! ### 1. 80%/20% Training and Validation Split -/

section TrainValSplit

/-- Training set size $\lfloor 0.8 \times N \rfloor = \lfloor 4N / 5 \rfloor$ for $N$ points. -/
def trainSize (N : ℕ) : ℕ := (4 * N) / 5

/-- Definitional unfolding of `trainSize`. -/
theorem trainSize_def (N : ℕ) : trainSize N = (4 * N) / 5 := rfl

/-- Evaluation equation for `trainSize`. -/
@[simp, grind =] theorem trainSize_apply (N : ℕ) : trainSize N = (4 * N) / 5 := rfl

/-- Validation set size $\lceil 0.2 \times N \rceil = \lfloor (N + 4) / 5 \rfloor$ for $N$
points. -/
def valSize (N : ℕ) : ℕ := (N + 4) / 5

/-- Definitional unfolding of `valSize`. -/
theorem valSize_def (N : ℕ) : valSize N = (N + 4) / 5 := rfl

/-- Evaluation equation for `valSize`. -/
@[simp, grind =] theorem valSize_apply (N : ℕ) : valSize N = (N + 4) / 5 := rfl

/-- Exact equality `((trainSize N : ℕ) : ℤ) = Int.floor ((0.8 : ℝ) * N)` for all `N : ℕ`. -/
theorem trainSize_eq_natFloor (N : ℕ) :
    ((trainSize N : ℕ) : ℤ) = Int.floor ((0.8 : ℝ) * N) := by
  symm; rw [Int.floor_eq_iff]
  have hloR : (5 : ℝ) * (trainSize N : ℝ) ≤ 4 * (N : ℝ) := by
    exact_mod_cast (by rw [trainSize_def]; omega : 5 * trainSize N ≤ 4 * N)
  have hhiR : (4 : ℝ) * (N : ℝ) + 1 ≤ 5 * ((trainSize N : ℝ) + 1) := by
    exact_mod_cast (by rw [trainSize_def]; omega : 4 * N + 1 ≤ 5 * (trainSize N + 1))
  push_cast; constructor <;> linarith

/-- Exact equality `((valSize N : ℕ) : ℤ) = Int.ceil ((0.2 : ℝ) * N)` for all `N : ℕ`. -/
theorem valSize_eq_natCeil (N : ℕ) :
    ((valSize N : ℕ) : ℤ) = Int.ceil ((0.2 : ℝ) * N) := by
  symm; rw [Int.ceil_eq_iff]
  have hloR : (5 : ℝ) * ((valSize N : ℝ) - 1) + 1 ≤ (N : ℝ) := by
    exact_mod_cast (by rw [valSize_def]; omega : 5 * ((valSize N : ℤ) - 1) + 1 ≤ (N : ℤ))
  have hhiR : (N : ℝ) ≤ 5 * (valSize N : ℝ) := by
    exact_mod_cast (by rw [valSize_def]; omega : (N : ℤ) ≤ 5 * (valSize N : ℤ))
  push_cast; constructor <;> linarith

/-- The training and validation sizes partition `N`: `trainSize N + valSize N = N`. -/
theorem trainSize_add_valSize (N : ℕ) : trainSize N + valSize N = N := by
  rw [trainSize_def, valSize_def]; omega

/-- Upper bound `trainSize N ≤ N`. -/
theorem trainSize_le (N : ℕ) : trainSize N ≤ N := by rw [trainSize_def]; omega

/-- Upper bound `valSize N ≤ N`. -/
theorem valSize_le (N : ℕ) : valSize N ≤ N := by rw [valSize_def]; omega

/-- For `N ≥ 2`, the training set is nonempty (`0 < trainSize N`). -/
theorem trainSize_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : 0 < trainSize N := by
  rw [trainSize_def]; omega

/-- For `N ≥ 1`, the validation set is nonempty (`0 < valSize N`). -/
theorem valSize_pos_of_pos {N : ℕ} (hN : 0 < N) : 0 < valSize N := by rw [valSize_def]; omega

/-- Monotonicity of `trainSize` in the sample count. -/
theorem trainSize_mono : Monotone trainSize := fun _ _ hmn ↦ by
  rw [trainSize_def, trainSize_def]; omega

/-- Monotonicity of `valSize` in the sample count. -/
theorem valSize_mono : Monotone valSize := fun _ _ hmn ↦ by
  rw [valSize_def, valSize_def]; omega

/-- Prefix embedding of training indices `Fin (trainSize N) ↪ Fin N`. -/
def trainIndex (N : ℕ) : Fin (trainSize N) ↪ Fin N where
  toFun i := ⟨i.1, lt_of_lt_of_le i.2 (trainSize_le N)⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)

/-- Suffix embedding of validation indices `Fin (valSize N) ↪ Fin N`. -/
def valIndex (N : ℕ) : Fin (valSize N) ↪ Fin N where
  toFun j := ⟨trainSize N + j.1, by
    have hj := j.2; have hsum := trainSize_add_valSize N; omega⟩
  inj' j₁ j₂ h := Fin.ext (by have hmk := Fin.mk.inj h; omega)

/-- Training and validation indices are pairwise disjoint in `Fin N`. -/
theorem trainIndex_ne_valIndex (N : ℕ) (i : Fin (trainSize N)) (j : Fin (valSize N)) :
    trainIndex N i ≠ valIndex N j := by
  intro h; have hi := i.2; have hmk := Fin.mk.inj h; omega

/-- Every index in `Fin N` belongs either to `trainIndex N` or to `valIndex N`. -/
theorem exists_trainIndex_or_valIndex (N : ℕ) (k : Fin N) :
    (∃ i : Fin (trainSize N), trainIndex N i = k) ∨
      (∃ j : Fin (valSize N), valIndex N j = k) := by
  by_cases hk : k.1 < trainSize N
  · exact Or.inl ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
  · have hsum := trainSize_add_valSize N; have hkN := k.2
    refine Or.inr ⟨⟨k.1 - trainSize N, by omega⟩, Fin.ext ?_⟩
    change trainSize N + (k.1 - trainSize N) = k.1; omega

/-- Restriction of a data tuple `x : Fin N → α` to the 80% training split. -/
def splitTrain {α : Type*} {N : ℕ} (x : Fin N → α) : Fin (trainSize N) → α :=
  fun i ↦ x (trainIndex N i)

/-- Definitional unfolding of `splitTrain`. -/
theorem splitTrain_def {α : Type*} {N : ℕ} (x : Fin N → α) :
    splitTrain x = fun i ↦ x (trainIndex N i) := rfl

/-- Evaluation equation for `splitTrain`. -/
@[simp, grind =] theorem splitTrain_apply {α : Type*} {N : ℕ} (x : Fin N → α)
    (i : Fin (trainSize N)) : splitTrain x i = x (trainIndex N i) := rfl

/-- Restriction of a data tuple `x : Fin N → α` to the 20% validation split. -/
def splitVal {α : Type*} {N : ℕ} (x : Fin N → α) : Fin (valSize N) → α :=
  fun j ↦ x (valIndex N j)

/-- Definitional unfolding of `splitVal`. -/
theorem splitVal_def {α : Type*} {N : ℕ} (x : Fin N → α) :
    splitVal x = fun j ↦ x (valIndex N j) := rfl

/-- Evaluation equation for `splitVal`. -/
@[simp, grind =] theorem splitVal_apply {α : Type*} {N : ℕ} (x : Fin N → α) (j : Fin (valSize N)) :
    splitVal x j = x (valIndex N j) := rfl

/-- Reindexed validation tuple `Fin (valSize N - 1 + 1) → α` for nonempty sample sizes `0 < N`. -/
@[reducible]
def valSplit {α : Type*} {N : ℕ} (hN : 0 < N) (x : Fin N → α) : Fin (valSize N - 1 + 1) → α :=
  fun j ↦ splitVal x (Fin.cast (Nat.sub_add_cancel (valSize_pos_of_pos hN)) j)

/-- Definitional unfolding of `valSplit`. -/
theorem valSplit_def {α : Type*} {N : ℕ} (hN : 0 < N) (x : Fin N → α) :
    valSplit hN x =
      fun j ↦ splitVal x (Fin.cast (Nat.sub_add_cancel (valSize_pos_of_pos hN)) j) := rfl

/-- Evaluation equation for `valSplit`. -/
theorem valSplit_apply {α : Type*} {N : ℕ} (hN : 0 < N) (x : Fin N → α)
    (j : Fin (valSize N - 1 + 1)) :
    valSplit hN x j = splitVal x (Fin.cast (Nat.sub_add_cancel (valSize_pos_of_pos hN)) j) := rfl

/-- Splitting preserves injectivity on the training subset. -/
theorem injective_splitTrain {α : Type*} {N : ℕ} {x : Fin N → α} (hx : Function.Injective x) :
    Function.Injective (splitTrain x) := hx.comp (trainIndex N).injective

/-- Splitting preserves injectivity on the validation subset. -/
theorem injective_splitVal {α : Type*} {N : ℕ} {x : Fin N → α} (hx : Function.Injective x) :
    Function.Injective (splitVal x) := hx.comp (valIndex N).injective

/-- Reindexed validation splitting preserves injectivity for `0 < N`. -/
theorem injective_valSplit {α : Type*} {N : ℕ} (hN : 0 < N) {x : Fin N → α}
    (hx : Function.Injective x) : Function.Injective (valSplit hN x) :=
  (injective_splitVal hx).comp (Fin.cast_injective _)

/-- When `m ≤ n` and `xTilde` is a prefix of `x`, the training centers `splitTrain xTilde` form a
subset of the training data nodes `splitTrain x`. -/
theorem range_splitTrain_subset {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    {x : Fin n → α} {xTilde : Fin m → α} (hprefix : ∀ i : Fin m, xTilde i = x (Fin.castLE hmn i)) :
    Set.range (splitTrain xTilde) ⊆ Set.range (splitTrain x) := by
  rintro _ ⟨i, rfl⟩
  refine ⟨⟨i.1, lt_of_lt_of_le i.2 (trainSize_mono hmn)⟩, ?_⟩
  rw [splitTrain_apply, splitTrain_apply, hprefix (trainIndex m i)]; congr 1

/-- The range of `splitTrain x` is contained in `Set.range x`. -/
theorem range_splitTrain_subset_range {α : Type*} {N : ℕ} (x : Fin N → α) :
    Set.range (splitTrain x) ⊆ Set.range x := by rintro _ ⟨i, rfl⟩; exact ⟨trainIndex N i, rfl⟩

/-- The range of `splitVal x` is contained in `Set.range x`. -/
theorem range_splitVal_subset_range {α : Type*} {N : ℕ} (x : Fin N → α) :
    Set.range (splitVal x) ⊆ Set.range x := by rintro _ ⟨j, rfl⟩; exact ⟨valIndex N j, rfl⟩

/-- For injective `x`, the training and validation point sets are disjoint. -/
theorem disjoint_range_splitTrain_splitVal {α : Type*} {N : ℕ} {x : Fin N → α}
    (hx : Function.Injective x) :
    Disjoint (Set.range (splitTrain x)) (Set.range (splitVal x)) := by
  rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  exact trainIndex_ne_valIndex N i j (hx hj.symm)

end TrainValSplit

/-! ### 2. Validation Maximum Absolute Error -/

section ValidationMAE

/-- Maximum Absolute Error on a nonempty validation set:
$\mathrm{MAE}_{X_{\mathrm{val}}, F_{\mathrm{val}}}(\mathbf{P}_{\mathbf{f}}) =
\max_{i} |P_f(x_i) - f_i|$. -/
def validationMAE {k : ℕ} (pred vals : Fin (k + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |pred i - vals i|

/-- Definitional unfolding of `validationMAE`. -/
theorem validationMAE_def {k : ℕ} (pred vals : Fin (k + 1) → ℝ) :
    validationMAE pred vals =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ |pred i - vals i| := rfl

/-- Evaluation equation for `validationMAE`. -/
@[simp, grind =] theorem validationMAE_apply {k : ℕ} (pred vals : Fin (k + 1) → ℝ) :
    validationMAE pred vals =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ |pred i - vals i| := rfl

/-- Nonnegativity of `validationMAE`. -/
theorem validationMAE_nonneg {k : ℕ} (pred vals : Fin (k + 1) → ℝ) :
    0 ≤ validationMAE pred vals :=
  le_trans (abs_nonneg (pred 0 - vals 0))
    (Finset.le_sup' (fun i ↦ |pred i - vals i|) (Finset.mem_univ 0))

/-- Entrywise absolute error bound $|P_f(x_i) - f_i| \le \mathrm{MAE}$. -/
theorem abs_sub_le_validationMAE {k : ℕ} (pred vals : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    |pred i - vals i| ≤ validationMAE pred vals :=
  Finset.le_sup' (fun j ↦ |pred j - vals j|) (Finset.mem_univ i)

/-- Universal characterization of upper bounds on `validationMAE`. -/
theorem validationMAE_le_iff {k : ℕ} (pred vals : Fin (k + 1) → ℝ) {r : ℝ} :
    validationMAE pred vals ≤ r ↔ ∀ i : Fin (k + 1), |pred i - vals i| ≤ r := by
  rw [validationMAE_def, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _hi ↦ h i⟩

/-- Vanishing of `validationMAE` characterizes exact agreement `pred = vals` on all validation
nodes. -/
theorem validationMAE_eq_zero_iff {k : ℕ} (pred vals : Fin (k + 1) → ℝ) :
    validationMAE pred vals = 0 ↔ pred = vals :=
  ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (abs_nonpos_iff.mp
    ((abs_sub_le_validationMAE pred vals i).trans_eq h)),
   fun h ↦ h ▸ le_antisymm ((validationMAE_le_iff pred pred).mpr fun i ↦ by simp)
     (validationMAE_nonneg pred pred)⟩

/-- Maximizing $-\mathrm{MAE}_{X_{\mathrm{val}}, F_{\mathrm{val}}}$ over any candidate domain `s` is
equivalent to minimizing $\mathrm{MAE}_{X_{\mathrm{val}}, F_{\mathrm{val}}}$ over `s`. -/
theorem isMaxOn_neg_validationMAE_iff {α : Type*} {k : ℕ}
    (pred : α → Fin (k + 1) → ℝ) (vals : Fin (k + 1) → ℝ) (s : Set α) (a : α) :
    IsMaxOn (fun ε ↦ -validationMAE (pred ε) vals) s a ↔
      IsMinOn (fun ε ↦ validationMAE (pred ε) vals) s a := by
  simp [IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter]

end ValidationMAE

/-! ### 3. Algorithm 2: Unified RBF Evaluation (`RBF`) -/

section AlgorithmRBF

/-- Algorithm 2 (`RBF`): evaluates the kernel interpolant `rbfInterpolant κ x f` at `xBar` when
the center tuple `xTilde` matches `x` (`∃ hnm : m = n, ∀ i, xTilde i = x ⟨i.1, hnm ▸ i.2⟩`), and
evaluates the least-squares approximant `rbfApproximant κ x xTilde f` otherwise. -/
noncomputable def rbfEval {V : Type*} {n m k : ℕ} (κ : V → V → ℝ)
    (x : Fin n → V) (xTilde : Fin m → V) (f : Fin n → ℝ) (xBar : Fin k → V) : Fin k → ℝ :=
  @ite (Fin k → ℝ) (∃ hnm : m = n, ∀ i : Fin m, xTilde i = x ⟨i.1, hnm ▸ i.2⟩)
    (Classical.propDecidable _)
    (fun j ↦ rbfInterpolant κ x f (xBar j))
    (fun j ↦ rbfApproximant κ x xTilde f (xBar j))

/-- Definitional unfolding of `rbfEval`. -/
theorem rbfEval_def {V : Type*} {n m k : ℕ} (κ : V → V → ℝ)
    (x : Fin n → V) (xTilde : Fin m → V) (f : Fin n → ℝ) (xBar : Fin k → V) :
    rbfEval κ x xTilde f xBar =
      @ite (Fin k → ℝ) (∃ hnm : m = n, ∀ i : Fin m, xTilde i = x ⟨i.1, hnm ▸ i.2⟩)
        (Classical.propDecidable _)
        (fun j ↦ rbfInterpolant κ x f (xBar j))
        (fun j ↦ rbfApproximant κ x xTilde f (xBar j)) := rfl

/-- Pointwise evaluation of `rbfEval`. -/
@[simp, grind =] theorem rbfEval_apply {V : Type*} {n m k : ℕ} (κ : V → V → ℝ)
    (x : Fin n → V) (xTilde : Fin m → V) (f : Fin n → ℝ) (xBar : Fin k → V) (j : Fin k) :
    rbfEval κ x xTilde f xBar j =
      @ite ℝ (∃ hnm : m = n, ∀ i : Fin m, xTilde i = x ⟨i.1, hnm ▸ i.2⟩)
        (Classical.propDecidable _)
        (rbfInterpolant κ x f (xBar j))
        (rbfApproximant κ x xTilde f (xBar j)) := by
  rw [rbfEval_def]; split_ifs <;> rfl

/-- When `m = n` and `xTilde` agrees entrywise with `x`, `rbfEval` reduces to `rbfInterpolant`. -/
theorem rbfEval_of_eq {V : Type*} {n m k : ℕ} (κ : V → V → ℝ) (x : Fin n → V)
    (xTilde : Fin m → V) (f : Fin n → ℝ) (xBar : Fin k → V)
    (heq : ∃ hnm : m = n, ∀ i : Fin m, xTilde i = x ⟨i.1, hnm ▸ i.2⟩) :
    rbfEval κ x xTilde f xBar = fun j ↦ rbfInterpolant κ x f (xBar j) := by
  rw [rbfEval_def]; split_ifs; rfl

/-- When `xTilde = x`, `rbfEval κ x x f xBar` evaluates the kernel interpolant `rbfInterpolant`. -/
theorem rbfEval_self {V : Type*} {n k : ℕ} (κ : V → V → ℝ) (x : Fin n → V) (f : Fin n → ℝ)
    (xBar : Fin k → V) : rbfEval κ x x f xBar = fun j ↦ rbfInterpolant κ x f (xBar j) :=
  rbfEval_of_eq κ x x f xBar ⟨rfl, fun _i ↦ rfl⟩

/-- When `xTilde` does not match `x`, `rbfEval` evaluates `rbfApproximant`. -/
theorem rbfEval_of_ne {V : Type*} {n m k : ℕ} (κ : V → V → ℝ) (x : Fin n → V)
    (xTilde : Fin m → V) (f : Fin n → ℝ) (xBar : Fin k → V)
    (hne : ¬ ∃ hnm : m = n, ∀ i : Fin m, xTilde i = x ⟨i.1, hnm ▸ i.2⟩) :
    rbfEval κ x xTilde f xBar = fun j ↦ rbfApproximant κ x xTilde f (xBar j) := by
  rw [rbfEval_def]; split_ifs; rfl

/-- For any strictly positive-definite kernel and injective data nodes `x`, `rbfEval` agrees
pointwise with `rbfApproximant` across both branches. -/
theorem rbfEval_eq_rbfApproximant {V : Type*} {n m k : ℕ} {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    (xTilde : Fin m → V) (f : Fin n → ℝ) (xBar : Fin k → V) :
    rbfEval κ x xTilde f xBar = fun j ↦ rbfApproximant κ x xTilde f (xBar j) := by
  by_cases hex : ∃ hnm : m = n, ∀ i : Fin m, xTilde i = x ⟨i.1, hnm ▸ i.2⟩
  · obtain ⟨hnm, hxt⟩ := hex; subst hnm; have hxeq : xTilde = x := funext hxt; subst hxeq
    rw [rbfEval_self, rbfApproximant_self hκ hx f]
  · exact rbfEval_of_ne κ x xTilde f xBar hex

/-- **Exact nodal interpolation for Algorithm 2 (`RBF`)**: when `κ` is strictly positive definite
and `x` is injective, `rbfEval κ x x f x i = f i` for every `i : Fin n`. -/
theorem rbfEval_interp_exact {V : Type*} {n : ℕ} {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    (f : Fin n → ℝ) (i : Fin n) : rbfEval κ x x f x i = f i := by
  rw [rbfEval_self]; exact rbfInterpolant_apply_node hκ hx f i

/-- **Unique full-rank least-squares approximation for Algorithm 2 (`RBF`)**: when `κ` is
strictly positive definite, `x` and `xTilde` are injective, and `Set.range xTilde ⊆ Set.range x`,
the rectangular collocation matrix has full column rank `m`, there is a unique Euclidean
least-squares minimizer `cTilde`, and `rbfEval κ x xTilde f xBar` evaluates the corresponding
least-squares RBF approximant at every point of `xBar`. -/
theorem rbfEval_approx_leastSquares {V : Type*} {n m k : ℕ} {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin n → V} (hx : Function.Injective x)
    {xTilde : Fin m → V} (hxTilde : Function.Injective xTilde)
    (hsub : Set.range xTilde ⊆ Set.range x) (f : Fin n → ℝ) (xBar : Fin k → V) :
    (rbfRectCollocationMatrix κ x xTilde).rank = m ∧
      rbfEval κ x xTilde f xBar = (fun j ↦ rbfApproximant κ x xTilde f (xBar j)) ∧
      (∃! cTilde : EuclideanSpace ℝ (Fin m),
        (rbfRectCollocationMatrix κ x xTilde).IsLeastSquaresSol (WithLp.toLp 2 f) cTilde) ∧
      ∀ (cTilde : EuclideanSpace ℝ (Fin m)),
        (rbfRectCollocationMatrix κ x xTilde).IsLeastSquaresSol (WithLp.toLp 2 f) cTilde →
        ∀ j : Fin k,
          rbfEval κ x xTilde f xBar j = ∑ i : Fin m, cTilde i * κ (xBar j) (xTilde i) := by
  refine ⟨rank_rbfRectCollocationMatrix_of_subset hκ hx hxTilde hsub,
    rbfEval_eq_rbfApproximant hκ hx xTilde f xBar,
    existsUnique_rbfLeastSquaresSol_of_subset hκ hx hxTilde hsub f, fun cTilde hc j ↦ ?_⟩
  have hc_eq : cTilde = WithLp.toLp 2 (rbfApproxCoeffs κ x xTilde f) :=
    (rbfLeastSquaresSol_iff_eq_of_subset hκ hx hxTilde hsub f cTilde).mp hc
  rw [rbfEval_eq_rbfApproximant hκ hx xTilde f xBar]; dsimp only
  rw [rbfApproximant_apply, hc_eq]

end AlgorithmRBF

/-! ### 4. Algorithm 1: Bayesian Optimization (`BO`) -/

section AlgorithmBO

/-- State of Bayesian optimization storing evaluated shape parameters `epsilons` and objective
values `values` of equal length. -/
@[ext]
structure BOState where
  /-- List of evaluated candidate shape parameters $\varepsilon_j$. -/
  epsilons : List ℝ
  /-- List of corresponding objective function evaluations $g(\varepsilon_j)$. -/
  values : List ℝ
  length_eq : epsilons.length = values.length

/-- View `st.epsilons` as a finite tuple `Fin st.epsilons.length → ℝ`. -/
def BOState.epsilonVec (st : BOState) : Fin st.epsilons.length → ℝ := fun i ↦ st.epsilons[i.1]

/-- View `st.values` as a finite tuple `Fin st.epsilons.length → ℝ`. -/
def BOState.valueVec (st : BOState) : Fin st.epsilons.length → ℝ :=
  fun i ↦ st.values[i.1]'(st.length_eq ▸ i.2)

/-- Initial Bayesian optimization state obtained by evaluating objective `g` on `epsInit`. -/
def boInit (g : ℝ → ℝ) (epsInit : List ℝ) : BOState where
  epsilons := epsInit
  values := epsInit.map g
  length_eq := (List.length_map g).symm

/-- Definitional unfolding of `boInit`. -/
theorem boInit_def (g : ℝ → ℝ) (epsInit : List ℝ) :
    boInit g epsInit = ⟨epsInit, epsInit.map g, (List.length_map g).symm⟩ := rfl

/-- Evaluation equation for `boInit`. -/
@[simp, grind =] theorem boInit_apply (g : ℝ → ℝ) (epsInit : List ℝ) :
    boInit g epsInit = ⟨epsInit, epsInit.map g, (List.length_map g).symm⟩ := rfl

/-- Recursive argmax over a nonempty list of candidate parameters with scoring function `score`. -/
noncomputable def boSelectCandAux (score : ℝ → ℝ) (best : ℝ) : List ℝ → ℝ
  | [] => best
  | x :: xs =>
    if score best < score x then boSelectCandAux score x xs else boSelectCandAux score best xs

private lemma boSelectCandAux_mem (score : ℝ → ℝ) (best : ℝ) (xs : List ℝ) :
    boSelectCandAux score best xs ∈ best :: xs := by
  induction xs generalizing best with
  | nil => simp [boSelectCandAux]
  | cons x xs ih =>
    rw [boSelectCandAux]; split_ifs
    · exact List.mem_cons_of_mem best (ih x)
    · rcases List.mem_cons.mp (ih best) with h | hmem
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem x hmem)

private lemma le_boSelectCandAux (score : ℝ → ℝ) (best : ℝ) (xs : List ℝ) :
    score best ≤ score (boSelectCandAux score best xs) ∧
      ∀ y ∈ xs, score y ≤ score (boSelectCandAux score best xs) := by
  induction xs generalizing best with
  | nil => simp [boSelectCandAux]
  | cons x xs ih =>
    rw [boSelectCandAux]; split_ifs with hlt
    · obtain ⟨hbx, hxs⟩ := ih x
      exact ⟨le_trans hlt.le hbx, fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hbx) (hxs y)⟩
    · obtain ⟨hbb, hxs⟩ := ih best
      exact ⟨hbb, fun y hy ↦
        (List.mem_cons.mp hy).elim (· ▸ le_trans (not_lt.mp hlt) hbb) (hxs y)⟩

/-- Recursive scan returning the index of the maximum entry in a list of real values. -/
noncomputable def boBestIdxAux (values : List ℝ) (bestIdx : ℕ) (bestVal : ℝ) (curIdx : ℕ) : ℕ :=
  match values with
  | [] => bestIdx
  | v :: vs =>
    if bestVal < v then boBestIdxAux vs curIdx v (curIdx + 1)
    else boBestIdxAux vs bestIdx bestVal (curIdx + 1)

private lemma boBestIdxAux_lt_and_le (allVals : ℕ → ℝ) (totalLen : ℕ)
    (values : List ℝ) (bestIdx : ℕ) (bestVal : ℝ) (curIdx : ℕ)
    (hbest : bestIdx < totalLen) (hlen : curIdx + values.length = totalLen)
    (hbestVal : allVals bestIdx = bestVal)
    (hcur : ∀ k (hk : k < values.length), allVals (curIdx + k) = values[k]) :
    let idx := boBestIdxAux values bestIdx bestVal curIdx
    idx < totalLen ∧ allVals bestIdx ≤ allVals idx ∧
      ∀ k (_hk : k < values.length), allVals (curIdx + k) ≤ allVals idx := by
  induction values generalizing bestIdx bestVal curIdx with
  | nil =>
    simp only [boBestIdxAux, List.length_nil]
    exact ⟨hbest, le_rfl, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
  | cons v vs ih =>
    simp only [boBestIdxAux]
    have hcur0 : curIdx < totalLen := by simp only [List.length_cons] at hlen; omega
    have hlen' : (curIdx + 1) + vs.length = totalLen := by
      simp only [List.length_cons] at hlen; omega
    have hvs : ∀ k (hk : k < vs.length), allVals ((curIdx + 1) + k) = vs[k] := by
      intro k hk; have h1 := hcur (k + 1) (by simp [hk])
      rwa [show curIdx + (k + 1) = (curIdx + 1) + k by omega] at h1
    have hv0 : allVals curIdx = v := hcur 0 (by simp)
    split_ifs with hlt
    · obtain ⟨hidx, hcur_le, hvs_le⟩ := ih curIdx v (curIdx + 1) hcur0 hlen' hv0 hvs
      refine ⟨hidx, le_trans (by rw [hbestVal, hv0]; exact hlt.le) hcur_le, fun k hk ↦ ?_⟩
      rcases k with _ | k'
      · simpa using hcur_le
      · rw [show curIdx + (k' + 1) = (curIdx + 1) + k' by omega]
        exact hvs_le k' (Nat.succ_lt_succ_iff.mp hk)
    · obtain ⟨hidx, hbest_le, hvs_le⟩ := ih bestIdx bestVal (curIdx + 1) hbest hlen' hbestVal hvs
      refine ⟨hidx, hbest_le, fun k hk ↦ ?_⟩
      rcases k with _ | k'
      · simpa using le_trans (show allVals curIdx ≤ allVals bestIdx by
          rw [hv0, hbestVal]; exact not_lt.mp hlt) hbest_le
      · rw [show curIdx + (k' + 1) = (curIdx + 1) + k' by omega]
        exact hvs_le k' (Nat.succ_lt_succ_iff.mp hk)

/-- Index of the maximum observed objective value in `st.values` (defaulting to `0` when empty). -/
noncomputable def boBestIdx (st : BOState) : ℕ :=
  match st.values with | [] => 0 | v :: _ => boBestIdxAux st.values 0 v 0

/-- Definitional unfolding of `boBestIdx`. -/
theorem boBestIdx_def (st : BOState) :
    boBestIdx st = match st.values with | [] => 0 | v :: _ => boBestIdxAux st.values 0 v 0 := rfl

/-- For any nonempty `BOState`, `boBestIdx st` is a valid index into `st.epsilons`. -/
theorem boBestIdx_lt (st : BOState) (hne : st.epsilons ≠ []) :
    boBestIdx st < st.epsilons.length := by
  have hvne : st.values ≠ [] := fun h ↦
    hne (List.length_eq_zero_iff.mp (st.length_eq.trans (List.length_eq_zero_iff.mpr h)))
  obtain ⟨v, vs, hv⟩ := List.exists_cons_of_ne_nil hvne
  let allVals : ℕ → ℝ := fun k ↦ if hk : k < st.values.length then st.values[k] else 0
  have hspec := boBestIdxAux_lt_and_le allVals st.values.length st.values 0 v 0
    (by rw [hv]; simp) (by simp) (by simp [allVals, hv]) (fun k hk ↦ by simp [allVals, hk])
  rw [← show boBestIdxAux st.values 0 v 0 = boBestIdx st by rw [boBestIdx_def, hv]]
  exact st.length_eq ▸ hspec.1

/-- Incumbent maximum observed objective value in `st` (defaulting to `0` when empty). -/
noncomputable def boBestValue (st : BOState) : ℝ :=
  if h : boBestIdx st < st.values.length then st.values[boBestIdx st] else 0

/-- Definitional unfolding of `boBestValue`. -/
theorem boBestValue_def (st : BOState) :
    boBestValue st = if h : boBestIdx st < st.values.length then st.values[boBestIdx st] else 0 :=
  rfl

/-- Evaluation equation for `boBestValue`. -/
@[simp, grind =] theorem boBestValue_apply (st : BOState) :
    boBestValue st = if h : boBestIdx st < st.values.length then st.values[boBestIdx st] else 0 :=
  rfl

/-- Incumbent best shape parameter $\varepsilon^*$ attaining the maximum observed objective value in
`st` (defaulting to `0` when empty). -/
noncomputable def boBestParam (st : BOState) : ℝ :=
  if h : boBestIdx st < st.epsilons.length then st.epsilons[boBestIdx st] else 0

/-- Definitional unfolding of `boBestParam`. -/
theorem boBestParam_def (st : BOState) :
    boBestParam st =
      if h : boBestIdx st < st.epsilons.length then st.epsilons[boBestIdx st] else 0 := rfl

/-- Evaluation equation for `boBestParam`. -/
@[simp, grind =] theorem boBestParam_apply (st : BOState) :
    boBestParam st =
      if h : boBestIdx st < st.epsilons.length then st.epsilons[boBestIdx st] else 0 := rfl

/-- For any nonempty `BOState`, `boBestParam st` belongs to `st.epsilons`. -/
theorem boBestParam_mem (st : BOState) (hne : st.epsilons ≠ []) :
    boBestParam st ∈ st.epsilons := by
  have hidx := boBestIdx_lt st hne; rw [boBestParam_def]; split_ifs; exact List.getElem_mem hidx

/-- For any nonempty `BOState`, `boBestValue st` belongs to `st.values`. -/
theorem boBestValue_mem (st : BOState) (hne : st.epsilons ≠ []) :
    boBestValue st ∈ st.values := by
  have hidx := st.length_eq ▸ boBestIdx_lt st hne
  rw [boBestValue_def]; split_ifs; exact List.getElem_mem hidx

/-- Every observed value in `st.values` is bounded above by `boBestValue st`. -/
theorem le_boBestValue (st : BOState) (i : ℕ) (hi : i < st.values.length) :
    st.values[i] ≤ boBestValue st := by
  have hvne : st.values ≠ [] := fun h ↦ by simp [h] at hi
  obtain ⟨v, vs, hv⟩ := List.exists_cons_of_ne_nil hvne
  let allVals : ℕ → ℝ := fun k ↦ if hk : k < st.values.length then st.values[k] else 0
  have hspec := boBestIdxAux_lt_and_le allVals st.values.length st.values 0 v 0
    (by rw [hv]; simp) (by simp) (by simp [allVals, hv]) (fun k hk ↦ by simp [allVals, hk])
  rw [show boBestIdxAux st.values 0 v 0 = boBestIdx st by rw [boBestIdx_def, hv]] at hspec
  have hidx : boBestIdx st < st.values.length := hspec.1
  have h2 := hspec.2.2 i hi
  dsimp only [allVals] at h2; rw [Nat.zero_add] at h2; split_ifs at h2
  rw [boBestValue_def]; split_ifs; exact h2

/-- Expected Improvement acquisition score at candidate parameter `ε` given GP prior mean `μPrior`,
GP covariance kernel `kGP`, trade-off parameter `ξ`, and observation state `st`. -/
noncomputable def boAcqScore (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (st : BOState) (ε : ℝ) : ℝ :=
  expectedImprovementTradeOff (boBestValue st)
    (gpPosteriorMean μPrior kGP st.epsilonVec st.valueVec ε)
    (gpPosteriorStd kGP st.epsilonVec ε) ξ

/-- Definitional unfolding of `boAcqScore`. -/
theorem boAcqScore_def (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ) (st : BOState) (ε : ℝ) :
    boAcqScore μPrior kGP ξ st ε = expectedImprovementTradeOff (boBestValue st)
      (gpPosteriorMean μPrior kGP st.epsilonVec st.valueVec ε)
      (gpPosteriorStd kGP st.epsilonVec ε) ξ := rfl

/-- Evaluation equation for `boAcqScore`. -/
@[simp, grind =] theorem boAcqScore_apply (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (st : BOState) (ε : ℝ) :
    boAcqScore μPrior kGP ξ st ε = expectedImprovementTradeOff (boBestValue st)
      (gpPosteriorMean μPrior kGP st.epsilonVec st.valueVec ε)
      (gpPosteriorStd kGP st.epsilonVec ε) ξ := rfl

/-- Nonnegativity of `boAcqScore`. -/
theorem boAcqScore_nonneg (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ) (st : BOState) (ε : ℝ) :
    0 ≤ boAcqScore μPrior kGP ξ st ε := by
  rw [boAcqScore_def]; exact expectedImprovementTradeOff_nonneg _ _ _ _

/-- Candidate selection maximizing `boAcqScore μPrior kGP ξ st` over `cand` (falling back to
`boBestParam st` if `cand = []`). -/
noncomputable def boSelectCand (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (cand : List ℝ) (st : BOState) : ℝ := match cand with
  | [] => boBestParam st | c :: cs => boSelectCandAux (boAcqScore μPrior kGP ξ st) c cs

/-- Definitional unfolding of `boSelectCand`. -/
theorem boSelectCand_def (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (cand : List ℝ) (st : BOState) : boSelectCand μPrior kGP ξ cand st = match cand with
  | [] => boBestParam st | c :: cs => boSelectCandAux (boAcqScore μPrior kGP ξ st) c cs := rfl

/-- For nonempty candidate lists, `boSelectCand` returns a member of `cand`. -/
theorem boSelectCand_mem_of_ne_nil (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    {cand : List ℝ} (hcand : cand ≠ []) (st : BOState) :
    boSelectCand μPrior kGP ξ cand st ∈ cand := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hcand
  rw [boSelectCand_def]; exact boSelectCandAux_mem (boAcqScore μPrior kGP ξ st) c cs

/-- `boSelectCand` maximizes `boAcqScore μPrior kGP ξ st` over all elements of `cand`. -/
theorem le_boAcqScore_boSelectCand (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (cand : List ℝ) (st : BOState) :
    ∀ c ∈ cand, boAcqScore μPrior kGP ξ st c ≤
      boAcqScore μPrior kGP ξ st (boSelectCand μPrior kGP ξ cand st) := by
  cases cand with
  | nil => intro c hc; simp at hc
  | cons c₀ cs =>
    intro c hc; rw [boSelectCand_def]
    obtain ⟨h0, hcs⟩ := le_boSelectCandAux (boAcqScore μPrior kGP ξ st) c₀ cs
    rcases List.mem_cons.mp hc with rfl | hmem <;> [exact h0; exact hcs c hmem]

/-- Single Bayesian optimization iteration: selects `εHat` maximizing `boAcqScore` over `cand`
(or `boBestParam st` if `cand = []`), evaluates `g εHat`, and appends `(εHat, g εHat)` to `st`. -/
noncomputable def boStep (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (cand : List ℝ) (st : BOState) : BOState :=
  let εHat := boSelectCand μPrior kGP ξ cand st
  { epsilons := st.epsilons ++ [εHat], values := st.values ++ [g εHat],
    length_eq := by simp [st.length_eq] }

/-- Definitional unfolding of `boStep`. -/
theorem boStep_def (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (cand : List ℝ) (st : BOState) :
    boStep g μPrior kGP ξ cand st =
      let εHat := boSelectCand μPrior kGP ξ cand st
      { epsilons := st.epsilons ++ [εHat], values := st.values ++ [g εHat],
        length_eq := by simp [st.length_eq] } := rfl

/-- Evaluation equation for `boStep`. -/
@[simp, grind =] theorem boStep_apply (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (cand : List ℝ) (st : BOState) :
    boStep g μPrior kGP ξ cand st =
      let εHat := boSelectCand μPrior kGP ξ cand st
      { epsilons := st.epsilons ++ [εHat], values := st.values ++ [g εHat],
        length_eq := by simp [st.length_eq] } := rfl

/-- Algorithm 1 (`BO`): initializes from `epsInit` and performs `nIter` Bayesian optimization
steps using candidate batches `cands 0, ..., cands (nIter - 1)`. -/
noncomputable def boRun (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (epsInit : List ℝ) (cands : ℕ → List ℝ) (nIter : ℕ) : BOState :=
  Nat.rec (boInit g epsInit) (fun t st ↦ boStep g μPrior kGP ξ (cands t) st) nIter

/-- Definitional unfolding of `boRun`. -/
theorem boRun_def (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (epsInit : List ℝ) (cands : ℕ → List ℝ) (nIter : ℕ) :
    boRun g μPrior kGP ξ epsInit cands nIter =
      Nat.rec (boInit g epsInit) (fun t st ↦ boStep g μPrior kGP ξ (cands t) st) nIter := rfl

/-- Evaluation equation for `boRun`. -/
@[simp, grind =] theorem boRun_apply (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (epsInit : List ℝ) (cands : ℕ → List ℝ) (nIter : ℕ) :
    boRun g μPrior kGP ξ epsInit cands nIter =
      Nat.rec (boInit g epsInit) (fun t st ↦ boStep g μPrior kGP ξ (cands t) st) nIter := rfl

/-- Zero-iteration evaluation of `boRun`. -/
theorem boRun_zero (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (epsInit : List ℝ) (cands : ℕ → List ℝ) :
    boRun g μPrior kGP ξ epsInit cands 0 = boInit g epsInit := rfl

/-- Inductive step equation of `boRun`. -/
theorem boRun_succ (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (epsInit : List ℝ) (cands : ℕ → List ℝ) (t : ℕ) :
    boRun g μPrior kGP ξ epsInit cands (t + 1) =
      boStep g μPrior kGP ξ (cands t) (boRun g μPrior kGP ξ epsInit cands t) := rfl

/-- Total number of evaluated points after `nIter` iterations of `boRun`. -/
theorem boRun_length (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (epsInit : List ℝ) (cands : ℕ → List ℝ) (nIter : ℕ) :
    (boRun g μPrior kGP ξ epsInit cands nIter).epsilons.length = epsInit.length + nIter := by
  induction nIter with
  | zero => rw [boRun_zero, boInit_apply]; simp
  | succ t ih =>
    rw [boRun_succ, boStep_apply]; dsimp only
    rw [List.length_append, List.length_singleton, ih, Nat.add_assoc]

/-- Nonemptiness of `epsInit` is preserved throughout `boRun`. -/
theorem boRun_ne_nil_of_ne_nil (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    {epsInit : List ℝ} (hne : epsInit ≠ []) (cands : ℕ → List ℝ) (nIter : ℕ) :
    (boRun g μPrior kGP ξ epsInit cands nIter).epsilons ≠ [] := by
  intro hnil; have hlen := boRun_length g μPrior kGP ξ epsInit cands nIter
  rw [hnil, List.length_nil] at hlen; have hpos := List.length_pos_of_ne_nil hne; omega

/-- Every stored entry `values[i]` along `boRun` equals the true objective value
`g (epsilons[i])`. -/
theorem boRun_values_eq (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (epsInit : List ℝ) (cands : ℕ → List ℝ) (nIter : ℕ) :
    ∀ i (hi : i < (boRun g μPrior kGP ξ epsInit cands nIter).epsilons.length),
      (boRun g μPrior kGP ξ epsInit cands nIter).values[i]'(
        (boRun g μPrior kGP ξ epsInit cands nIter).length_eq ▸ hi) =
        g ((boRun g μPrior kGP ξ epsInit cands nIter).epsilons[i]) := by
  induction nIter with
  | zero => intro i hi; exact List.getElem_map g
  | succ t ih =>
    intro i hi
    set st := boRun g μPrior kGP ξ epsInit cands t
    set εHat := boSelectCand μPrior kGP ξ (cands t) st
    have hi' : i < (st.epsilons ++ [εHat]).length := hi
    have hvi' : i < (st.values ++ [g εHat]).length := by simpa [st.length_eq] using hi'
    change (st.values ++ [g εHat])[i]'hvi' = g ((st.epsilons ++ [εHat])[i]'hi')
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hi') with hlt | rfl
    · rw [List.getElem_append_left (st.length_eq ▸ hlt), List.getElem_append_left hlt]
      exact ih i hlt
    · have hv := st.length_eq
      rw [List.getElem_append_right (by omega), List.getElem_append_right le_rfl]; simp [hv]

/-- Search-domain invariance: if `epsInit` is nonempty and all points in `epsInit` and `cands t`
(`t < nIter`) belong to `mathcalX`, then all evaluated parameters and `boBestParam` lie in
`mathcalX`. -/
theorem boRun_mem_domain (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    {epsInit : List ℝ} (hne : epsInit ≠ []) (cands : ℕ → List ℝ) (nIter : ℕ)
    {mathcalX : Set ℝ} (heps : ∀ ε ∈ epsInit, ε ∈ mathcalX)
    (hcands : ∀ t < nIter, ∀ ε ∈ cands t, ε ∈ mathcalX) :
    (∀ ε ∈ (boRun g μPrior kGP ξ epsInit cands nIter).epsilons, ε ∈ mathcalX) ∧
      boBestParam (boRun g μPrior kGP ξ epsInit cands nIter) ∈ mathcalX := by
  induction nIter with
  | zero =>
    have hmem : ∀ ε ∈ (boRun g μPrior kGP ξ epsInit cands 0).epsilons, ε ∈ mathcalX := by
      simpa [boRun_zero, boInit_apply] using heps
    exact ⟨hmem, hmem _ (boBestParam_mem _ (boRun_ne_nil_of_ne_nil g μPrior kGP ξ hne cands 0))⟩
  | succ t ih =>
    obtain ⟨ih_mem, ih_best⟩ := ih (fun s hs ↦ hcands s (Nat.lt_succ_of_lt hs))
    set st := boRun g μPrior kGP ξ epsInit cands t
    set εHat := boSelectCand μPrior kGP ξ (cands t) st
    have hεHat : εHat ∈ mathcalX := by
      by_cases hct : cands t = []
      · rw [show εHat = boBestParam st by simp [εHat, boSelectCand_def, hct]]; exact ih_best
      · exact hcands t (Nat.lt_succ_self t) εHat (boSelectCand_mem_of_ne_nil _ _ _ hct st)
    have hmem : ∀ ε ∈ (boRun g μPrior kGP ξ epsInit cands (t + 1)).epsilons, ε ∈ mathcalX := by
      rw [boRun_succ, boStep_apply]; intro ε hε
      exact (List.mem_append.mp hε).elim (ih_mem ε)
        (fun h ↦ (List.mem_singleton.mp h) ▸ hεHat)
    exact ⟨hmem, hmem _ (boBestParam_mem _
      (boRun_ne_nil_of_ne_nil g μPrior kGP ξ hne cands (t + 1)))⟩

/-- Each step of `boStep` produces a non-decreasing incumbent best value on any nonempty state. -/
theorem boBestValue_le_boStep (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (cand : List ℝ) {st : BOState} (hne : st.epsilons ≠ []) :
    boBestValue st ≤ boBestValue (boStep g μPrior kGP ξ cand st) := by
  have hidx_val : boBestIdx st < st.values.length := st.length_eq ▸ boBestIdx_lt st hne
  let st' := boStep g μPrior kGP ξ cand st
  have hidx' : boBestIdx st < st'.values.length := by
    simp [st', boStep_apply, Nat.lt_succ_of_lt hidx_val]
  calc boBestValue st = st.values[boBestIdx st] := by rw [boBestValue_def]; split_ifs; rfl
    _ = st'.values[boBestIdx st]'hidx' := (List.getElem_append_left hidx_val).symm
    _ ≤ boBestValue st' := le_boBestValue st' (boBestIdx st) hidx'

/-- Monotone non-decreasing incumbent best value across iterations of `boRun` when `epsInit` is
nonempty. -/
theorem boBestValue_mono (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    {epsInit : List ℝ} (hne : epsInit ≠ []) (cands : ℕ → List ℝ) :
    Monotone fun nIter ↦ boBestValue (boRun g μPrior kGP ξ epsInit cands nIter) :=
  monotone_nat_of_le_succ fun t ↦ by
    rw [boRun_succ]
    exact boBestValue_le_boStep g μPrior kGP ξ (cands t)
      (boRun_ne_nil_of_ne_nil g μPrior kGP ξ hne cands t)

/-- Monotone non-decreasing incumbent best value across positive iteration indices `0 < m ≤ n`
even without assuming `epsInit ≠ []`. -/
theorem boBestValue_le_of_pos_le (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (epsInit : List ℝ) (cands : ℕ → List ℝ) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    boBestValue (boRun g μPrior kGP ξ epsInit cands m) ≤
      boBestValue (boRun g μPrior kGP ξ epsInit cands n) := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    refine le_trans ih ?_; rw [boRun_succ]
    refine boBestValue_le_boStep g μPrior kGP ξ (cands k) fun hnil ↦ ?_
    have hlen := boRun_length g μPrior kGP ξ epsInit cands k
    rw [hnil, List.length_nil] at hlen; have hk : 0 < k := lt_of_lt_of_le hm hmk; omega

/-- **Empirical maximality of `boBestParam`**: for every shape parameter `ε` evaluated during
`boRun`, `g ε ≤ g (boBestParam (boRun ...))`. -/
theorem boBestParam_isMaxOn (g : ℝ → ℝ) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    (epsInit : List ℝ) (cands : ℕ → List ℝ) (nIter : ℕ) :
    ∀ ε ∈ (boRun g μPrior kGP ξ epsInit cands nIter).epsilons,
      g ε ≤ g (boBestParam (boRun g μPrior kGP ξ epsInit cands nIter)) := by
  set st := boRun g μPrior kGP ξ epsInit cands nIter
  intro ε hε; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hε
  have hidx := boBestIdx_lt st (List.ne_nil_of_mem hε)
  have hidx_val : boBestIdx st < st.values.length := st.length_eq ▸ hidx
  have hparam : boBestParam st = st.epsilons[boBestIdx st] := by
    rw [boBestParam_def]; split_ifs; rfl
  have hval : boBestValue st = st.values[boBestIdx st]'hidx_val := by
    rw [boBestValue_def]; split_ifs; rfl
  have hvals := boRun_values_eq g μPrior kGP ξ epsInit cands nIter
  rw [hparam, ← hvals (boBestIdx st) hidx, ← hval, ← hvals i hi]
  exact le_boBestValue st i (st.length_eq ▸ hi)

end AlgorithmBO

/-! ### 5. Algorithm 3: RBF-BO Pipeline and End-to-End Theorems -/

section AlgorithmRBFBO

/-- Objective function maximized by Bayesian optimization in Algorithm 3 (`RBF-BO`):
$g(\varepsilon) =
-\mathrm{MAE}_{X_{\mathrm{val}}, F_{\mathrm{val}}}(\mathbf{P}_{\mathbf{f}_\varepsilon})$. -/
noncomputable def rbfBOObjective {V : Type*} {nTrain mTrain kVal : ℕ} (κ : ℝ → V → V → ℝ)
    (xTrain : Fin nTrain → V) (xTildeTrain : Fin mTrain → V) (fTrain : Fin nTrain → ℝ)
    (xVal : Fin (kVal + 1) → V) (fVal : Fin (kVal + 1) → ℝ) (ε : ℝ) : ℝ :=
  -validationMAE (rbfEval (κ ε) xTrain xTildeTrain fTrain xVal) fVal

/-- Definitional unfolding of `rbfBOObjective`. -/
theorem rbfBOObjective_def {V : Type*} {nTrain mTrain kVal : ℕ} (κ : ℝ → V → V → ℝ)
    (xTrain : Fin nTrain → V) (xTildeTrain : Fin mTrain → V) (fTrain : Fin nTrain → ℝ)
    (xVal : Fin (kVal + 1) → V) (fVal : Fin (kVal + 1) → ℝ) (ε : ℝ) :
    rbfBOObjective κ xTrain xTildeTrain fTrain xVal fVal ε =
      -validationMAE (rbfEval (κ ε) xTrain xTildeTrain fTrain xVal) fVal := rfl

/-- Evaluation equation for `rbfBOObjective`. -/
@[simp, grind =] theorem rbfBOObjective_apply {V : Type*} {nTrain mTrain kVal : ℕ}
    (κ : ℝ → V → V → ℝ) (xTrain : Fin nTrain → V) (xTildeTrain : Fin mTrain → V)
    (fTrain : Fin nTrain → ℝ) (xVal : Fin (kVal + 1) → V) (fVal : Fin (kVal + 1) → ℝ)
    (ε : ℝ) : rbfBOObjective κ xTrain xTildeTrain fTrain xVal fVal ε =
      -validationMAE (rbfEval (κ ε) xTrain xTildeTrain fTrain xVal) fVal := rfl

/-- Algorithm 3 (`RBF-BO`): partitions `(x, xTilde, f)` via the 80%/20% split, optimizes
`rbfBOObjective` via `boRun` to obtain `εStar`, and returns
`(εStar, rbfEval (κ εStar) x xTilde f xBar)`. -/
noncomputable def rbfBO {V : Type*} {n m k : ℕ} (hn : 2 ≤ n) (κ : ℝ → V → V → ℝ)
    (x : Fin n → V) (xTilde : Fin m → V) (f : Fin n → ℝ) (xBar : Fin k → V) (μPrior : ℝ → ℝ)
    (kGP : ℝ → ℝ → ℝ) (ξ : ℝ) (epsInit : List ℝ) (cands : ℕ → List ℝ) (nIter : ℕ) :
    ℝ × (Fin k → ℝ) :=
  let hnPos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  let g := rbfBOObjective κ (splitTrain x) (splitTrain xTilde) (splitTrain f)
    (valSplit hnPos x) (valSplit hnPos f)
  let εStar := boBestParam (boRun g μPrior kGP ξ epsInit cands nIter)
  (εStar, rbfEval (κ εStar) x xTilde f xBar)

/-- Definitional unfolding of `rbfBO`. -/
theorem rbfBO_def {V : Type*} {n m k : ℕ} (hn : 2 ≤ n) (κ : ℝ → V → V → ℝ) (x : Fin n → V)
    (xTilde : Fin m → V) (f : Fin n → ℝ) (xBar : Fin k → V) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ)
    (ξ : ℝ) (epsInit : List ℝ) (cands : ℕ → List ℝ) (nIter : ℕ) :
    rbfBO hn κ x xTilde f xBar μPrior kGP ξ epsInit cands nIter =
      let hnPos : 0 < n := lt_of_lt_of_le (by norm_num) hn
      let g := rbfBOObjective κ (splitTrain x) (splitTrain xTilde) (splitTrain f)
        (valSplit hnPos x) (valSplit hnPos f)
      let εStar := boBestParam (boRun g μPrior kGP ξ epsInit cands nIter)
      (εStar, rbfEval (κ εStar) x xTilde f xBar) := rfl

/-- Evaluation equation for `rbfBO`. -/
@[simp, grind =] theorem rbfBO_apply {V : Type*} {n m k : ℕ} (hn : 2 ≤ n) (κ : ℝ → V → V → ℝ)
    (x : Fin n → V) (xTilde : Fin m → V) (f : Fin n → ℝ) (xBar : Fin k → V) (μPrior : ℝ → ℝ)
    (kGP : ℝ → ℝ → ℝ) (ξ : ℝ) (epsInit : List ℝ) (cands : ℕ → List ℝ) (nIter : ℕ) :
    rbfBO hn κ x xTilde f xBar μPrior kGP ξ epsInit cands nIter =
      let hnPos : 0 < n := lt_of_lt_of_le (by norm_num) hn
      let g := rbfBOObjective κ (splitTrain x) (splitTrain xTilde) (splitTrain f)
        (valSplit hnPos x) (valSplit hnPos f)
      let εStar := boBestParam (boRun g μPrior kGP ξ epsInit cands nIter)
      (εStar, rbfEval (κ εStar) x xTilde f xBar) := rfl

/-- **Search-domain membership for `rbfBO`**: when `epsInit` is nonempty and all initial and
candidate parameters belong to `mathcalX`, the selected parameter `εStar = (rbfBO ...).1` lies in
`mathcalX`. -/
theorem rbfBO_param_mem_domain {V : Type*} {n m k : ℕ} (hn : 2 ≤ n) (κ : ℝ → V → V → ℝ)
    (x : Fin n → V) (xTilde : Fin m → V) (f : Fin n → ℝ) (xBar : Fin k → V) (μPrior : ℝ → ℝ)
    (kGP : ℝ → ℝ → ℝ) (ξ : ℝ) {epsInit : List ℝ} (hne : epsInit ≠ []) (cands : ℕ → List ℝ)
    (nIter : ℕ) {mathcalX : Set ℝ} (heps : ∀ ε ∈ epsInit, ε ∈ mathcalX)
    (hcands : ∀ t < nIter, ∀ ε ∈ cands t, ε ∈ mathcalX) :
    (rbfBO hn κ x xTilde f xBar μPrior kGP ξ epsInit cands nIter).1 ∈ mathcalX := by
  rw [rbfBO_def]; exact (boRun_mem_domain _ μPrior kGP ξ hne cands nIter heps hcands).2

/-- **Positivity of the tuned shape parameter**: when the search domain `mathcalX ⊆ (0, ∞)`
(as in $\mathcal{X} = (0, \varepsilon_{\max}]$), `rbfBO` selects a strictly positive shape
parameter `0 < (rbfBO ...).1`. -/
theorem rbfBO_param_pos {V : Type*} {n m k : ℕ} (hn : 2 ≤ n) (κ : ℝ → V → V → ℝ)
    (x : Fin n → V) (xTilde : Fin m → V) (f : Fin n → ℝ) (xBar : Fin k → V) (μPrior : ℝ → ℝ)
    (kGP : ℝ → ℝ → ℝ) (ξ : ℝ) {epsInit : List ℝ} (hne : epsInit ≠ []) (cands : ℕ → List ℝ)
    (nIter : ℕ) {mathcalX : Set ℝ} (hX : mathcalX ⊆ Set.Ioi 0)
    (heps : ∀ ε ∈ epsInit, ε ∈ mathcalX) (hcands : ∀ t < nIter, ∀ ε ∈ cands t, ε ∈ mathcalX) :
    0 < (rbfBO hn κ x xTilde f xBar μPrior kGP ξ epsInit cands nIter).1 :=
  hX (rbfBO_param_mem_domain hn κ x xTilde f xBar μPrior kGP ξ hne cands nIter heps hcands)

/-- **Validation MAE optimality of `rbfBO`**: among all shape parameters `ε` evaluated along the
Bayesian optimization run, `εStar = (rbfBO ...).1` minimizes the validation Maximum Absolute Error
$\mathrm{MAE}_{X_{\mathrm{val}}, F_{\mathrm{val}}}$. -/
theorem rbfBO_valMAE_optimal {V : Type*} {n m k : ℕ} (hn : 2 ≤ n) (κ : ℝ → V → V → ℝ)
    (x : Fin n → V) (xTilde : Fin m → V) (f : Fin n → ℝ) (xBar : Fin k → V) (μPrior : ℝ → ℝ)
    (kGP : ℝ → ℝ → ℝ) (ξ : ℝ) (epsInit : List ℝ) (cands : ℕ → List ℝ) (nIter : ℕ) :
    let hnPos : 0 < n := lt_of_lt_of_le (by norm_num) hn
    let xTrain := splitTrain x; let xTildeTrain := splitTrain xTilde; let fTrain := splitTrain f
    let xVal := valSplit hnPos x; let fVal := valSplit hnPos f
    let st := boRun (rbfBOObjective κ xTrain xTildeTrain fTrain xVal fVal)
      μPrior kGP ξ epsInit cands nIter
    let εStar := (rbfBO hn κ x xTilde f xBar μPrior kGP ξ epsInit cands nIter).1
    ∀ ε ∈ st.epsilons,
      validationMAE (rbfEval (κ εStar) xTrain xTildeTrain fTrain xVal) fVal ≤
        validationMAE (rbfEval (κ ε) xTrain xTildeTrain fTrain xVal) fVal := by
  intro hnPos xTrain xTildeTrain fTrain xVal fVal st εStar ε hε
  have hmax := boBestParam_isMaxOn (rbfBOObjective κ xTrain xTildeTrain fTrain xVal fVal)
    μPrior kGP ξ epsInit cands nIter ε hε
  change rbfBOObjective κ xTrain xTildeTrain fTrain xVal fVal ε ≤
    rbfBOObjective κ xTrain xTildeTrain fTrain xVal fVal εStar at hmax
  simpa only [rbfBOObjective_apply, neg_le_neg_iff] using hmax

/-- **End-to-end exact interpolation and RKHS power-function error bound for `rbfBO`**: when
`xTilde = x`, `κ ε` is strictly positive definite for all `ε > 0`, `x` is injective, and the search
domain satisfies `mathcalX ⊆ (0, ∞)`, `rbfBO` selects `εStar > 0` and evaluates an interpolant
$P_f$ matching `f` at every node `x i` and satisfying the native-space power-function error bound
$|h(\bar{x}_j) - P_f(\bar{x}_j)| \le P_{\kappa_{\varepsilon^*}, X}(\bar{x}_j)
\|h\|_{\mathcal{N}_{\kappa_{\varepsilon^*}}}$ for every native-space interpolant $h$ of $(x, f)$. -/
theorem rbfBO_interp_exact_and_powerBound {V : Type*} {n k : ℕ} (hn : 2 ≤ n)
    (κ : ℝ → V → V → ℝ) (hκ : ∀ ε : ℝ, 0 < ε → Matrix.IsStrictlyPosDefKernel (κ ε))
    {x : Fin n → V} (hx : Function.Injective x) (f : Fin n → ℝ) (xBar : Fin k → V)
    (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ) {epsInit : List ℝ} (hne : epsInit ≠ [])
    (cands : ℕ → List ℝ) (nIter : ℕ) {mathcalX : Set ℝ} (hX : mathcalX ⊆ Set.Ioi 0)
    (heps : ∀ ε ∈ epsInit, ε ∈ mathcalX) (hcands : ∀ t < nIter, ∀ ε ∈ cands t, ε ∈ mathcalX) :
    let res := rbfBO hn κ x x f xBar μPrior kGP ξ epsInit cands nIter
    let εStar := res.1
    ∃ hε : 0 < εStar,
      let hk := (hκ εStar hε).posSemidef
      let : RKHS ℝ hk.KolmogorovSpace V ℝ := hk.rkhs
      res.2 = (fun j ↦ rbfInterpolant (κ εStar) x f (xBar j)) ∧
        (∀ i : Fin n, rbfInterpolant (κ εStar) x f (x i) = f i) ∧
        (∀ (h : hk.KolmogorovSpace), (∀ i : Fin n, h (x i) = f i) →
          ∀ j : Fin k, |h (xBar j) - res.2 j| ≤
            RKHS.powerFunction hk.KolmogorovSpace x (xBar j) * ‖h‖) := by
  intro res εStar
  have hε := rbfBO_param_pos hn κ x x f xBar μPrior kGP ξ hne cands nIter hX heps hcands
  refine ⟨hε, ?_⟩
  intro hk instRKHS
  have hres2 : res.2 = fun j ↦ rbfInterpolant (κ εStar) x f (xBar j) :=
    rbfEval_self (κ εStar) x f xBar
  refine ⟨hres2, rbfInterpolant_apply_node (hκ εStar hε) hx f, fun h hh j ↦ ?_⟩
  have hfun : (fun i : Fin n ↦ h (x i)) = f := funext hh
  rw [hres2]; dsimp only; rw [← hfun]
  exact abs_sub_rbfInterpolant_le_powerFunction_mul_norm_of_spd (hκ εStar hε) hx h (xBar j)

/-- Index-cast variant of `rbfBO_interp_exact_and_powerBound` for explicit `m = n` and
`∀ i : Fin m, xTilde i = x ⟨i.1, hmn ▸ i.2⟩`. -/
theorem rbfBO_interp_exact_and_powerBound_of_index_eq {V : Type*} {n m k : ℕ} (hn : 2 ≤ n)
    (hmn : m = n) (κ : ℝ → V → V → ℝ)
    (hκ : ∀ ε : ℝ, 0 < ε → Matrix.IsStrictlyPosDefKernel (κ ε))
    {x : Fin n → V} (hx : Function.Injective x) (xTilde : Fin m → V)
    (hxTilde : ∀ i : Fin m, xTilde i = x ⟨i.1, hmn ▸ i.2⟩) (f : Fin n → ℝ) (xBar : Fin k → V)
    (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ) {epsInit : List ℝ} (hne : epsInit ≠ [])
    (cands : ℕ → List ℝ) (nIter : ℕ) {mathcalX : Set ℝ} (hX : mathcalX ⊆ Set.Ioi 0)
    (heps : ∀ ε ∈ epsInit, ε ∈ mathcalX) (hcands : ∀ t < nIter, ∀ ε ∈ cands t, ε ∈ mathcalX) :
    let res := rbfBO hn κ x xTilde f xBar μPrior kGP ξ epsInit cands nIter
    let εStar := res.1
    ∃ hε : 0 < εStar,
      let hk := (hκ εStar hε).posSemidef
      let : RKHS ℝ hk.KolmogorovSpace V ℝ := hk.rkhs
      res.2 = (fun j ↦ rbfInterpolant (κ εStar) x f (xBar j)) ∧
        (∀ i : Fin n, rbfInterpolant (κ εStar) x f (x i) = f i) ∧
        (∀ (h : hk.KolmogorovSpace), (∀ i : Fin n, h (x i) = f i) →
          ∀ j : Fin k, |h (xBar j) - res.2 j| ≤
            RKHS.powerFunction hk.KolmogorovSpace x (xBar j) * ‖h‖) := by
  subst hmn; have hxt : xTilde = x := funext hxTilde; subst hxt
  exact rbfBO_interp_exact_and_powerBound hn κ hκ hx f xBar μPrior kGP ξ hne cands nIter hX
    heps hcands

/-- **End-to-end unique full-rank least-squares approximation for `rbfBO`**: when `x` and `xTilde`
are injective with `Set.range xTilde ⊆ Set.range x`, `κ ε` is strictly positive definite for all
`ε > 0`, and `mathcalX ⊆ (0, ∞)`, `rbfBO` selects `εStar > 0` such that the rectangular
collocation matrix has full column rank `m` and `(rbfBO ...).2` evaluates the unique Euclidean
least-squares RBF approximant at every point of `xBar`. -/
theorem rbfBO_approx_unique_leastSquares {V : Type*} {n m k : ℕ} (hn : 2 ≤ n)
    (κ : ℝ → V → V → ℝ) (hκ : ∀ ε : ℝ, 0 < ε → Matrix.IsStrictlyPosDefKernel (κ ε))
    {x : Fin n → V} (hx : Function.Injective x) {xTilde : Fin m → V}
    (hxTilde : Function.Injective xTilde) (hsub : Set.range xTilde ⊆ Set.range x)
    (f : Fin n → ℝ) (xBar : Fin k → V) (μPrior : ℝ → ℝ) (kGP : ℝ → ℝ → ℝ) (ξ : ℝ)
    {epsInit : List ℝ} (hne : epsInit ≠ []) (cands : ℕ → List ℝ) (nIter : ℕ)
    {mathcalX : Set ℝ} (hX : mathcalX ⊆ Set.Ioi 0) (heps : ∀ ε ∈ epsInit, ε ∈ mathcalX)
    (hcands : ∀ t < nIter, ∀ ε ∈ cands t, ε ∈ mathcalX) :
    let res := rbfBO hn κ x xTilde f xBar μPrior kGP ξ epsInit cands nIter
    let εStar := res.1
    0 < εStar ∧ (rbfRectCollocationMatrix (κ εStar) x xTilde).rank = m ∧
      res.2 = (fun j ↦ rbfApproximant (κ εStar) x xTilde f (xBar j)) ∧
      (∃! cTilde : EuclideanSpace ℝ (Fin m),
        (rbfRectCollocationMatrix (κ εStar) x xTilde).IsLeastSquaresSol
          (WithLp.toLp 2 f) cTilde) ∧
      ∀ (cTilde : EuclideanSpace ℝ (Fin m)),
        (rbfRectCollocationMatrix (κ εStar) x xTilde).IsLeastSquaresSol
          (WithLp.toLp 2 f) cTilde →
        ∀ j : Fin k, res.2 j = ∑ i : Fin m, cTilde i * κ εStar (xBar j) (xTilde i) := by
  intro res εStar
  have hε := rbfBO_param_pos hn κ x xTilde f xBar μPrior kGP ξ hne cands nIter hX heps hcands
  exact ⟨hε, rbfEval_approx_leastSquares (hκ εStar hε) hx hxTilde hsub f xBar⟩

end AlgorithmRBFBO

/-! ### 6. Planar Wendland-$C^2$ and Matérn-$5/2$ End-to-End Benchmark Witness -/

section PlanarWitness

/-- **Non-degenerate planar `RBF-BO` benchmark witness**: on $\mathbb{R}^2$ (`EuclideanSpace ℝ
(Fin 2)`) with the Wendland-$C^2$ radial kernel `wendlandC2Kernel`, Matérn-$5/2$ Gaussian process
covariance `matern52Kernel 1`, parameter search interval $\mathcal{X} = (0, 20]$, trade-off
$\xi = 0.01$, $5$ distinct scattered nodes $X$ (`trainSize 5 = 4`, `valSize 5 = 1`), and $3$
prefix centers $\tilde{X} \subsetneq X$ (`trainSize 3 = 2`), both the interpolation (`xTilde = x`)
and least-squares approximation (`xTilde`) `RBF-BO` pipelines produce shape parameters in
$(0, 20]$, satisfy exact nodal interpolation and native-space power-function error bounds in
interpolation, and yield full-rank unique least-squares approximations on both the full $5 \times 3$
and training $4 \times 2$ systems. -/
theorem exists_planar_rbfBO_interpolation_and_approx_witness :
    let V := EuclideanSpace ℝ (Fin 2)
    let κ : ℝ → V → V → ℝ := wendlandC2Kernel
    let pt : ℝ × ℝ → V := fun p ↦ WithLp.toLp 2 fun | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
    let x : Fin 5 → V := fun
      | ⟨0, _⟩ => pt (0, 0)
      | ⟨1, _⟩ => pt (1, 0)
      | ⟨2, _⟩ => pt (0, 1)
      | ⟨3, _⟩ => pt (1, 1)
      | ⟨4, _⟩ => pt (1 / 2, 0)
    let xTilde : Fin 3 → V := fun i ↦ x (Fin.castLE (by norm_num : 3 ≤ 5) i)
    let f : Fin 5 → ℝ := ![1, 2, 3, 4, 5 / 2]
    let xBar : Fin 2 → V := ![pt (1 / 4, 0), pt (0, 1 / 2)]
    let μPrior : ℝ → ℝ := fun _ ↦ 0; let kGP : ℝ → ℝ → ℝ := matern52Kernel 1
    let ξ : ℝ := 1 / 100; let epsInit : List ℝ := [1, 2]
    let cands : ℕ → List ℝ := fun _ ↦ [1 / 2, 4]; let hn : 2 ≤ (5 : ℕ) := by norm_num
    let resInterp := rbfBO hn κ x x f xBar μPrior kGP ξ epsInit cands 2
    let resApprox := rbfBO hn κ x xTilde f xBar μPrior kGP ξ epsInit cands 2
    resInterp.1 ∈ Set.Ioc (0 : ℝ) 20 ∧ resApprox.1 ∈ Set.Ioc (0 : ℝ) 20 ∧
      (∀ i : Fin 5, rbfInterpolant (κ resInterp.1) x f (x i) = f i) ∧
      (rbfRectCollocationMatrix (κ resApprox.1) x xTilde).rank = 3 ∧
      (rbfRectCollocationMatrix (κ resApprox.1) (splitTrain x) (splitTrain xTilde)).rank = 2 ∧
      (∃! cTilde : EuclideanSpace ℝ (Fin 3),
        (rbfRectCollocationMatrix (κ resApprox.1) x xTilde).IsLeastSquaresSol
          (WithLp.toLp 2 f) cTilde) := by
  intro V κ pt x xTilde f xBar μPrior kGP ξ epsInit cands hn resInterp resApprox
  have hκ : ∀ ε : ℝ, 0 < ε → Matrix.IsStrictlyPosDefKernel (κ ε) :=
    fun ε hε ↦ isStrictlyPosDefKernel_wendlandC2Kernel (d := 2) (by norm_num) hε
  have hx : Function.Injective x := by
    intro i j hij
    have h01 : x i ⟨0, by norm_num⟩ = x j ⟨0, by norm_num⟩ ∧
        x i ⟨1, by norm_num⟩ = x j ⟨1, by norm_num⟩ :=
      ⟨congrArg (fun v : V ↦ v ⟨0, by norm_num⟩) hij,
       congrArg (fun v : V ↦ v ⟨1, by norm_num⟩) hij⟩
    fin_cases i <;> fin_cases j <;> dsimp only [x, pt] at h01 <;> first | rfl | norm_num at h01
  have hprefix : ∀ i : Fin 3, xTilde i = x (Fin.castLE (by norm_num : 3 ≤ 5) i) := fun _ ↦ rfl
  have hxTilde : Function.Injective xTilde := fun i j hij ↦
    Fin.castLE_injective (by norm_num : 3 ≤ 5) (hx (by rwa [← hprefix i, ← hprefix j]))
  have hsub : Set.range xTilde ⊆ Set.range x := by
    rintro _ ⟨i, rfl⟩; exact ⟨Fin.castLE (by norm_num : 3 ≤ 5) i, (hprefix i).symm⟩
  have hX : Set.Ioc (0 : ℝ) 20 ⊆ Set.Ioi 0 := fun _ hz ↦ hz.1
  have heps : ∀ ε ∈ epsInit, ε ∈ Set.Ioc (0 : ℝ) 20 := fun ε hε ↦ by
    simp only [epsInit, List.mem_cons, List.not_mem_nil, or_false] at hε
    rcases hε with rfl | rfl <;> norm_num
  have hcands : ∀ t < 2, ∀ ε ∈ cands t, ε ∈ Set.Ioc (0 : ℝ) 20 := fun t _ht ε hε ↦ by
    simp only [cands, List.mem_cons, List.not_mem_nil, or_false] at hε
    rcases hε with rfl | rfl <;> norm_num
  have hepsInit : epsInit ≠ [] := by simp [epsInit]
  have hdomI := rbfBO_param_mem_domain hn κ x x f xBar μPrior kGP ξ hepsInit cands 2 heps hcands
  have hdomA :=
    rbfBO_param_mem_domain hn κ x xTilde f xBar μPrior kGP ξ hepsInit cands 2 heps hcands
  obtain ⟨hεI, _, hinterp, _⟩ :=
    rbfBO_interp_exact_and_powerBound hn κ hκ hx f xBar μPrior kGP ξ hepsInit cands 2 hX heps hcands
  obtain ⟨hεA, hrank3, _, huniq, _⟩ := rbfBO_approx_unique_leastSquares hn κ hκ hx hxTilde hsub
    f xBar μPrior kGP ξ hepsInit cands 2 hX heps hcands
  have hrankTrain :
      (rbfRectCollocationMatrix (κ resApprox.1) (splitTrain x) (splitTrain xTilde)).rank = 2 := by
    simpa [trainSize_apply] using rank_rbfRectCollocationMatrix_of_subset (hκ resApprox.1 hεA)
      (injective_splitTrain hx) (injective_splitTrain hxTilde)
      (range_splitTrain_subset (by norm_num : 3 ≤ 5) hprefix)
  exact ⟨hdomI, hdomA, hinterp, hrank3, hrankTrain, huniq⟩

end PlanarWitness

end Papers.arxiv_2311_04311
