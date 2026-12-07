module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Boetius, Stefan Leue, Tobias Sutter,
   "A Robust Optimisation Perspective on Counterexample-Guided Repair of Neural Networks",
   arXiv:2301.11342 (v2), https://arxiv.org/abs/2301.11342v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11342.ElementwiseMonotoneTermination
public import Papers.arxiv_2301_11342.LinearTermination
public import Papers.arxiv_2301_11342.OptimalityAndNonTermination
public import Papers.arxiv_2301_11342.ProblemFormulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Benchmark Specifications, Non-Vacuity Witnesses, and Source Discrepancy Counterexamples

This module formalizes Appendix C of Boetius, Leue, and Sutter (`arXiv:2301.11342v2`), covering
`L_∞` adversarial robustness, ACAS Xu safety property `φ_2`, and Recursive Model Index (RMI)
first- and second-stage specifications, together with non-degenerate intended-domain
instantiations of the main termination theorems and compiling counterexamples for the four compiled
source discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2301_11342.linfBall`, `Papers.arxiv_2301_11342.linfRobustnessProperty`,
  `Papers.arxiv_2301_11342.specRepairLinfFSat`,
  `Papers.arxiv_2301_11342.isSatisfactionFunction_specRepairLinfFSat`,
  `Papers.arxiv_2301_11342.linfRobustnessProperty_split_iff`: Appendix C.1 `L_∞` adversarial
  robustness specification, SpecRepair satisfaction function, and linear split.
* `Papers.arxiv_2301_11342.acasXuPhi2OutputSetPrinted`,
  `Papers.arxiv_2301_11342.specRepairAcasXuPhi2FSatPrinted`,
  `Papers.arxiv_2301_11342.acasXuPhi2Property`,
  `Papers.arxiv_2301_11342.acasXuPhi2BoundedProperty`,
  `Papers.arxiv_2301_11342.specRepairAcasXuPhi2FSat`,
  `Papers.arxiv_2301_11342.isSatisfactionFunction_specRepairAcasXuPhi2FSat`: Appendix C.2 ACAS Xu
  `φ_2` safety property, printed vacuous forms, and repaired SpecRepair satisfaction function.
* `Papers.arxiv_2301_11342.rmiFirstStageProperty`,
  `Papers.arxiv_2301_11342.rmiSecondStageBoxProperty`,
  `Papers.arxiv_2301_11342.rmiSecondStageLowerProperty`,
  `Papers.arxiv_2301_11342.rmiSecondStageUpperProperty`,
  `Papers.arxiv_2301_11342.rmiSecondStageBoxSpec`,
  `Papers.arxiv_2301_11342.rmiSecondStageSplitSpec`,
  `Papers.arxiv_2301_11342.modelsSpec_rmiSecondStageBoxSpec_iff_split`,
  `Papers.arxiv_2301_11342.isLinearSpecification_rmiSecondStageSplitSpec`,
  `Papers.arxiv_2301_11342.rmiSecondStageLowerFSat`,
  `Papers.arxiv_2301_11342.rmiSecondStageUpperFSat`: Appendix C.3 RMI specifications and
  repaired linear satisfaction functions.
* `Papers.arxiv_2301_11342.nonVacuity_linearRegression_witness`,
  `Papers.arxiv_2301_11342.nonVacuity_deepLinearNet_witness`,
  `Papers.arxiv_2301_11342.nonVacuity_singleReluNeuron_witness`: concrete non-degenerate
  intended-domain witnesses for the linear regression, deep linear network, and element-wise
  monotone termination theorems.
* `Papers.arxiv_2301_11342.erratum1_rmi_printed_fsat_counterexample`,
  `Papers.arxiv_2301_11342.erratum2_lin_term_nonvertex_minimizer_counterexample`,
  `Papers.arxiv_2301_11342.erratum3_lemmaA1_local_min_terminating_counterexample`,
  `Papers.arxiv_2301_11342.example1_local_min_terminating_counterexample`,
  `Papers.arxiv_2301_11342.erratum4_acasXu_printed_vacuous_counterexample`,
  `Papers.arxiv_2301_11342.lin_term_infeasible_no_terminating_run`,
  `Papers.arxiv_2301_11342.lin_term_no_cr_min_no_terminating_run`: compiling
  counterexamples for the source discrepancies and implicit-domain necessity witnesses in
  `README.md#formalization-notes`.

## Source correspondence

* Appendix C.1, Equations (31)–(32): `linfBall`, `linfRobustnessProperty`,
  `linfRobustnessSpec`, `specRepairLinfFSat`, `isSatisfactionFunction_specRepairLinfFSat`,
  `linfRobustnessProperty_split_iff`, `isLinearProperty_linfRobustnessSplit`.
* Appendix C.2, Equations (33)–(34): `acasXuPhi2OutputSetPrinted`,
  `specRepairAcasXuPhi2FSatPrinted`, `acasXuPhi2Property`, `acasXuPhi2BoundedProperty`,
  `specRepairAcasXuPhi2FSat`, `isSatisfactionFunction_specRepairAcasXuPhi2FSat`.
* Appendix C.3, Equations (35)–(37): `rmiFirstStageProperty`, `rmiFirstStageSpec`,
  `rmiSecondStageBoxProperty`, `rmiSecondStageLowerProperty`, `rmiSecondStageUpperProperty`,
  `rmiSecondStageBoxSpec`, `rmiSecondStageSplitSpec`, `rmiSecondStage_split_iff`,
  `modelsSpec_rmiSecondStageBoxSpec_iff_split`, `isLinearSpecification_rmiSecondStageSplitSpec`,
  `rmiSecondStageLowerFSat`, `rmiSecondStageUpperFSat`.

## Formalization Notes

* Appendix C.3 (`main.tex:2790`): the printed satisfaction function `y - p_i - ε` for `φ_i` fails
  at `y = p_i` for `ε > 0`; repaired to `y - p_i + ε` in `rmiSecondStageLowerFSat`.
* Appendix A.3 (`main.tex:2092`): the intermediate proof claim `x^{(N)} ∈ vert(X_φ)` fails without
  vertex tie-breaking (`erratum2_lin_term_nonvertex_minimizer_counterexample`), though Theorem 4.3
  remains true via active minimising vertex faces (`LinearTermination.lean`).
* Appendix A.2 (`main.tex:1916-1917`, `2068-2079`): under Algorithm 1's literal local-minimiser
  step, `θ^{(1)} = -1` in Lemma A.1 (`erratum3_lemmaA1_local_min_terminating_counterexample`) and
  `θ^{(1)} = 1` in Example 1 (`example1_local_min_terminating_counterexample`) are valid local
  minimisers of `CR_1` yielding 2-step terminating runs, whereas universal divergence holds for
  global minimisers of `CR_N`.
* Appendix C.2 (`main.tex:2725, 2737`): the printed ACAS Xu `φ_2` disjunction and satisfaction
  function include `i = 1` (`y 0 ≤ y 0`), collapsing `acasXuPhi2OutputSetPrinted` to `Set.univ`
  and making `0 ≤ specRepairAcasXuPhi2FSatPrinted y` everywhere
  (`erratum4_acasXu_printed_vacuous_counterexample`); repaired to exclude index `0` (`i ≠ 0` in
  0-indexed `Fin 5`) so Clear-of-Conflict (`y 0`) is not the strictly maximal score.
* Theorems 4.3–4.4 (`main.tex:1092-1107`, `1148-1164`): Algorithm 1 implicitly assumes that `R` is
  feasible and every feasible `CR_k` step admits a local minimiser; dropping either hypothesis
  breaks termination-run existence even on `[0, 1]` (`lin_term_infeasible_no_terminating_run`,
  `lin_term_no_cr_min_no_terminating_run`).
-/

public section

namespace Papers.arxiv_2301_11342

/-! ### Appendix C.1: `L_∞` Adversarial Robustness -/

/-- Closed `L_∞` ball `{x' ∈ ℝ^n | ∀ i, |x' i - x₀ i| ≤ ε}` of radius `ε` around `x₀`. -/
def linfBall {n : ℕ} (x₀ : Fin n → ℝ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, |x i - x₀ i| ≤ ε}

/-- Unfolding lemma for `linfBall`. -/
theorem mem_linfBall_iff {n : ℕ} {x₀ x : Fin n → ℝ} {ε : ℝ} :
    x ∈ linfBall x₀ ε ↔ ∀ i : Fin n, |x i - x₀ i| ≤ ε := by
  rfl

/-- An `L_∞` ball around `x₀` of radius `ε` equals the hyper-rectangle `[x₀ - ε, x₀ + ε]`. -/
theorem linfBall_eq_hyperRectangle {n : ℕ} (x₀ : Fin n → ℝ) (ε : ℝ) :
    linfBall x₀ ε = hyperRectangle (fun i => x₀ i - ε) (fun i => x₀ i + ε) := by
  ext x
  rw [mem_linfBall_iff, mem_hyperRectangle_iff]
  refine forall_congr' fun i => ?_
  rw [abs_sub_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Every `L_∞` ball is compact. -/
theorem isCompact_linfBall {n : ℕ} (x₀ : Fin n → ℝ) (ε : ℝ) :
    IsCompact (linfBall x₀ ε) := by
  rw [linfBall_eq_hyperRectangle]
  exact isCompact_hyperRectangle _ _

/-- Every `L_∞` ball is a convex polyhedron. -/
theorem isConvexPolyhedron_linfBall {n : ℕ} (x₀ : Fin n → ℝ) (ε : ℝ) :
    TauCeti.IsConvexPolyhedron (linfBall x₀ ε) := by
  rw [linfBall_eq_hyperRectangle]
  exact isConvexPolyhedron_hyperRectangle _ _

/-- `L_∞` adversarial robustness property `φ(x₀, c)` with radius `ε` and target class `c`. -/
def linfRobustnessProperty {n m : ℕ} (x₀ : Fin n → ℝ) (c : Fin m) (ε : ℝ) : Property n m where
  inputSet := linfBall x₀ ε
  outputSet := {y | ∀ i : Fin m, y i ≤ y c}

/-- Unfolding lemma for `linfRobustnessProperty`. -/
theorem linfRobustnessProperty_def {n m : ℕ} (x₀ : Fin n → ℝ) (c : Fin m) (ε : ℝ) :
    linfRobustnessProperty x₀ c ε = ⟨linfBall x₀ ε, {y | ∀ i : Fin m, y i ≤ y c}⟩ := by
  rfl

/-- `L_∞` adversarial robustness specification `Φ = {φ(x₀, c) | (x₀, c) ∈ D}` of radius `ε`. -/
def linfRobustnessSpec {n m : ℕ} (D : Set ((Fin n → ℝ) × Fin m)) (ε : ℝ) : Specification n m :=
  {φ | ∃ p ∈ D, φ = linfRobustnessProperty p.1 p.2 ε}

/-- SpecRepair satisfaction function `f_Sat(y) = min_{i=1}^m (y_c - y_i)` for `L_∞` robustness. -/
def specRepairLinfFSat {m : ℕ} [NeZero m] (c : Fin m) (y : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => y c - y i)

/-- Unfolding lemma for `specRepairLinfFSat`. -/
theorem specRepairLinfFSat_def {m : ℕ} [NeZero m] (c : Fin m) (y : Fin m → ℝ) :
    specRepairLinfFSat c y = Finset.univ.inf' Finset.univ_nonempty (fun i => y c - y i) := by
  rfl

/-- `specRepairLinfFSat c` is a valid satisfaction function for `linfRobustnessProperty x₀ c ε`. -/
theorem isSatisfactionFunction_specRepairLinfFSat {n m : ℕ} [NeZero m]
    (x₀ : Fin n → ℝ) (c : Fin m) (ε : ℝ) :
    IsSatisfactionFunction (linfRobustnessProperty x₀ c ε) (specRepairLinfFSat c) := by
  rw [isSatisfactionFunction_iff]
  intro y
  rw [specRepairLinfFSat_def, Finset.le_inf'_iff]
  change (∀ i : Fin m, y i ≤ y c) ↔ ∀ i ∈ Finset.univ, 0 ≤ y c - y i
  simp only [Finset.mem_univ, forall_true_left, sub_nonneg]

/-- Single-constraint linear property `φ_i(x₀, c)` requiring `y_i ≤ y_c` on `linfBall x₀ ε`. -/
def linfRobustnessSplitProperty {n m : ℕ} (x₀ : Fin n → ℝ) (c i : Fin m) (ε : ℝ) :
    Property n m where
  inputSet := linfBall x₀ ε
  outputSet := {y | y i ≤ y c}

/-- Affine satisfaction function `y ↦ y_c - y_i` for the single-constraint split property. -/
def linfRobustnessSplitFSat {m : ℕ} (c i : Fin m) (y : Fin m → ℝ) : ℝ :=
  y c - y i

/-- Unfolding lemma for `linfRobustnessSplitFSat`. -/
theorem linfRobustnessSplitFSat_def {m : ℕ} (c i : Fin m) (y : Fin m → ℝ) :
    linfRobustnessSplitFSat c i y = y c - y i := by
  rfl

/-- Splitting `linfRobustnessProperty x₀ c ε` into `m` single-constraint properties preserves
property satisfaction (`net ⊨ φ(x₀, c) ↔ ∀ i, net ⊨ φ_i(x₀, c)`). -/
theorem linfRobustnessProperty_split_iff {n m : ℕ} {net : (Fin n → ℝ) → (Fin m → ℝ)}
    (x₀ : Fin n → ℝ) (c : Fin m) (ε : ℝ) :
    ModelsProperty net (linfRobustnessProperty x₀ c ε) ↔
      ∀ i : Fin m, ModelsProperty net (linfRobustnessSplitProperty x₀ c i ε) := by
  simp only [modelsProperty_iff, linfRobustnessProperty, linfRobustnessSplitProperty,
    Set.mem_ofPred_eq]
  exact ⟨fun h i x hx => h x hx i, fun h x hx i => h i x hx⟩

/-- Each split property `linfRobustnessSplitProperty x₀ c i ε` with `linfRobustnessSplitFSat c i`
is a linear property. -/
theorem isLinearProperty_linfRobustnessSplit {n m : ℕ} (x₀ : Fin n → ℝ) (c i : Fin m) (ε : ℝ) :
    IsLinearProperty (linfRobustnessSplitProperty x₀ c i ε) (linfRobustnessSplitFSat c i) := by
  rw [isLinearProperty_iff]
  refine ⟨fun y => ?_, isConvexPolyhedron_linfBall x₀ ε, ?_⟩
  · change y i ≤ y c ↔ 0 ≤ y c - y i
    exact sub_nonneg.symm
  · refine isAffineReal_iff.2 ⟨LinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ => ℝ) c -
        LinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ => ℝ) i, 0, fun y => ?_⟩
    simp [linfRobustnessSplitFSat_def]

/-! ### Appendix C.2: ACAS Xu Safety Property `φ_2` -/

/-- Unbounded input region `[55947.691, ∞) × ℝ^2 × [1145, ∞) × (-∞, 60]` of ACAS Xu `φ_2`. -/
def acasXuPhi2InputSet : Set (Fin 5 → ℝ) :=
  {x | 55947.691 ≤ x 0 ∧ 1145 ≤ x 3 ∧ x 4 ≤ 60}

/-- Unfolding lemma for `acasXuPhi2InputSet`. -/
theorem mem_acasXuPhi2InputSet_iff {x : Fin 5 → ℝ} :
    x ∈ acasXuPhi2InputSet ↔ 55947.691 ≤ x 0 ∧ 1145 ≤ x 3 ∧ x 4 ≤ 60 := by
  rfl

/-- Literal printed output set `{y ∈ ℝ^5 | ∃ i, y_0 ≤ y_i}` in `main.tex:2725`, which
includes `i = 0` (`y_0 ≤ y_0`) and therefore collapses to `Set.univ`. -/
def acasXuPhi2OutputSetPrinted : Set (Fin 5 → ℝ) :=
  {y | ∃ i : Fin 5, y 0 ≤ y i}

/-- Unfolding lemma for `acasXuPhi2OutputSetPrinted`. -/
theorem mem_acasXuPhi2OutputSetPrinted_iff {y : Fin 5 → ℝ} :
    y ∈ acasXuPhi2OutputSetPrinted ↔ ∃ i : Fin 5, y 0 ≤ y i := by
  rfl

/-- Disjunctive output set `{y ∈ ℝ^5 | ∃ i ≠ 0, y_0 ≤ y_i}` of ACAS Xu `φ_2` (Clear-of-Conflict
is not the strictly maximal score, matching the prose at `main.tex:2729-2730`). -/
def acasXuPhi2OutputSet : Set (Fin 5 → ℝ) :=
  {y | ∃ i : Fin 5, i ≠ 0 ∧ y 0 ≤ y i}

/-- Unfolding lemma for `acasXuPhi2OutputSet`. -/
theorem mem_acasXuPhi2OutputSet_iff {y : Fin 5 → ℝ} :
    y ∈ acasXuPhi2OutputSet ↔ ∃ i : Fin 5, i ≠ 0 ∧ y 0 ≤ y i := by
  rfl

/-- ACAS Xu safety property `φ_2` requiring Clear-of-Conflict (`y 0`) not to be the strictly
maximal output score on `acasXuPhi2InputSet`. -/
def acasXuPhi2Property : Property 5 5 where
  inputSet := acasXuPhi2InputSet
  outputSet := acasXuPhi2OutputSet

/-- Bounded-domain ACAS Xu safety property `φ_2` obtained by intersecting `acasXuPhi2InputSet`
with an ACAS Xu hyper-rectangle input domain `[l, u]`. -/
def acasXuPhi2BoundedProperty (l u : Fin 5 → ℝ) : Property 5 5 where
  inputSet := acasXuPhi2InputSet ∩ hyperRectangle l u
  outputSet := acasXuPhi2OutputSet

/-- Literal printed SpecRepair satisfaction function `f_Sat(y) = max_{i=0}^4 (y_i - y_0)` in
`main.tex:2737`, which includes `i = 0` (`y_0 - y_0 = 0`) and is everywhere non-negative. -/
def specRepairAcasXuPhi2FSatPrinted (y : Fin 5 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => y i - y 0)

/-- Unfolding lemma for `specRepairAcasXuPhi2FSatPrinted`. -/
theorem specRepairAcasXuPhi2FSatPrinted_def (y : Fin 5 → ℝ) :
    specRepairAcasXuPhi2FSatPrinted y =
      Finset.univ.sup' Finset.univ_nonempty (fun i => y i - y 0) := by
  rfl

/-- Repaired SpecRepair satisfaction function `f_Sat(y) = max_{i ≠ 0} (y_i - y_0)` for ACAS Xu
`φ_2`, excluding Clear-of-Conflict index `0`. -/
def specRepairAcasXuPhi2FSat (y : Fin 5 → ℝ) : ℝ :=
  (Finset.univ.erase (0 : Fin 5)).sup' (by decide) (fun i => y i - y 0)

/-- Unfolding lemma for `specRepairAcasXuPhi2FSat`. -/
theorem specRepairAcasXuPhi2FSat_def (y : Fin 5 → ℝ) :
    specRepairAcasXuPhi2FSat y =
      (Finset.univ.erase (0 : Fin 5)).sup' (by decide) (fun i => y i - y 0) := by
  rfl

/-- `specRepairAcasXuPhi2FSat` is a satisfaction function for `acasXuPhi2Property`. -/
theorem isSatisfactionFunction_specRepairAcasXuPhi2FSat :
    IsSatisfactionFunction acasXuPhi2Property specRepairAcasXuPhi2FSat := by
  rw [isSatisfactionFunction_iff]
  intro y
  rw [specRepairAcasXuPhi2FSat_def, Finset.le_sup'_iff]
  change (∃ i : Fin 5, i ≠ 0 ∧ y 0 ≤ y i) ↔
    ∃ i ∈ Finset.univ.erase (0 : Fin 5), 0 ≤ y i - y 0
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, sub_nonneg]

/-- `specRepairAcasXuPhi2FSat` is also a satisfaction function for
`acasXuPhi2BoundedProperty l u`. -/
theorem isSatisfactionFunction_specRepairAcasXuPhi2Bounded (l u : Fin 5 → ℝ) :
    IsSatisfactionFunction (acasXuPhi2BoundedProperty l u) specRepairAcasXuPhi2FSat :=
  isSatisfactionFunction_specRepairAcasXuPhi2FSat

/-! ### Appendix C.3: Integer Dataset RMI Error Bounds -/

/-- First-stage RMI property `φ_i` for block `i : Fin K` (0-indexed): keys in `[l i, u i]` must
map into `[max 1 i.1, min (i.1 + 2) K]` (corresponding to `[max(1, i - 1), min(i + 1, K)]` in
1-based block numbering). -/
def rmiFirstStageProperty (K : ℕ) (l u : Fin K → ℝ) (i : Fin K) : Property 1 1 where
  inputSet := {x | x 0 ∈ Set.Icc (l i) (u i)}
  outputSet := {y | y 0 ∈ Set.Icc ((max 1 i.1 : ℕ) : ℝ) ((min (i.1 + 2) K : ℕ) : ℝ)}

/-- First-stage RMI specification `Φ = {φ_i | i : Fin K}` across all `K` blocks. -/
def rmiFirstStageSpec (K : ℕ) (l u : Fin K → ℝ) : Specification 1 1 :=
  Set.range (rmiFirstStageProperty K l u)

/-- Input interval `[min(k_{i-1} + 1, k_i), max(k_{i+1} - 1, k_i)]` for a second-stage RMI key
`k_i` with neighbours `k_{i-1}` and `k_{i+1}`. -/
def rmiKeyInterval (k_prev k_curr k_next : ℝ) : Set (Fin 1 → ℝ) :=
  {x | x 0 ∈ Set.Icc (min (k_prev + 1) k_curr) (max (k_next - 1) k_curr)}

/-- Unfolding lemma for `rmiKeyInterval`. -/
theorem mem_rmiKeyInterval_iff {k_prev k_curr k_next : ℝ} {x : Fin 1 → ℝ} :
    x ∈ rmiKeyInterval k_prev k_curr k_next ↔
      x 0 ∈ Set.Icc (min (k_prev + 1) k_curr) (max (k_next - 1) k_curr) := by
  rfl

/-- The lower endpoint of `rmiKeyInterval` is always at most its upper endpoint. -/
theorem rmiKeyInterval_endpoints_le (k_prev k_curr k_next : ℝ) :
    min (k_prev + 1) k_curr ≤ max (k_next - 1) k_curr :=
  (min_le_right _ _).trans (le_max_right _ _)

/-- Every `rmiKeyInterval` is a compact convex polyhedron. -/
theorem isCompact_and_polyhedron_rmiKeyInterval (k_prev k_curr k_next : ℝ) :
    IsCompact (rmiKeyInterval k_prev k_curr k_next) ∧
      TauCeti.IsConvexPolyhedron (rmiKeyInterval k_prev k_curr k_next) :=
  ⟨isCompact_inputSet_Icc _ _, isConvexPolyhedron_inputSet_Icc _ _⟩

/-- Two-sided second-stage RMI property
`([min(k_{i-1}+1, k_i), max(k_{i+1}-1, k_i)], [p_i - ε, p_i + ε])`. -/
def rmiSecondStageBoxProperty (k_prev k_curr k_next p_i ε : ℝ) : Property 1 1 where
  inputSet := rmiKeyInterval k_prev k_curr k_next
  outputSet := {y | y 0 ∈ Set.Icc (p_i - ε) (p_i + ε)}

/-- Lower single-constraint second-stage RMI property `φ_i` requiring `y_0 ≥ p_i - ε`. -/
def rmiSecondStageLowerProperty (k_prev k_curr k_next p_i ε : ℝ) : Property 1 1 where
  inputSet := rmiKeyInterval k_prev k_curr k_next
  outputSet := {y | p_i - ε ≤ y 0}

/-- Upper single-constraint second-stage RMI property `ψ_i` requiring `y_0 ≤ p_i + ε`. -/
def rmiSecondStageUpperProperty (k_prev k_curr k_next p_i ε : ℝ) : Property 1 1 where
  inputSet := rmiKeyInterval k_prev k_curr k_next
  outputSet := {y | y 0 ≤ p_i + ε}

/-- Splitting `rmiSecondStageBoxProperty` into the lower property `φ_i` and upper property `ψ_i`
preserves property satisfaction. -/
theorem rmiSecondStage_split_iff {net : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    (k_prev k_curr k_next p_i ε : ℝ) :
    ModelsProperty net (rmiSecondStageBoxProperty k_prev k_curr k_next p_i ε) ↔
      ModelsProperty net (rmiSecondStageLowerProperty k_prev k_curr k_next p_i ε) ∧
        ModelsProperty net (rmiSecondStageUpperProperty k_prev k_curr k_next p_i ε) := by
  simp only [modelsProperty_iff, rmiSecondStageBoxProperty, rmiSecondStageLowerProperty,
    rmiSecondStageUpperProperty, Set.mem_ofPred_eq, Set.mem_Icc]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
    fun ⟨h1, h2⟩ x hx => ⟨h1 x hx, h2 x hx⟩⟩

/-- Repaired affine satisfaction function `f_Sat(y) = y_0 - p_i + ε` for
`rmiSecondStageLowerProperty` (correcting the sign error `y_0 - p_i - ε` in `main.tex:2790`). -/
def rmiSecondStageLowerFSat (p_i ε : ℝ) (y : Fin 1 → ℝ) : ℝ :=
  y 0 - p_i + ε

/-- Unfolding lemma for `rmiSecondStageLowerFSat`. -/
theorem rmiSecondStageLowerFSat_def (p_i ε : ℝ) (y : Fin 1 → ℝ) :
    rmiSecondStageLowerFSat p_i ε y = y 0 - p_i + ε := by
  rfl

/-- Affine satisfaction function `f_Sat(y) = p_i + ε - y_0` for `rmiSecondStageUpperProperty`. -/
def rmiSecondStageUpperFSat (p_i ε : ℝ) (y : Fin 1 → ℝ) : ℝ :=
  p_i + ε - y 0

/-- Unfolding lemma for `rmiSecondStageUpperFSat`. -/
theorem rmiSecondStageUpperFSat_def (p_i ε : ℝ) (y : Fin 1 → ℝ) :
    rmiSecondStageUpperFSat p_i ε y = p_i + ε - y 0 := by
  rfl

/-- `rmiSecondStageLowerFSat p_i ε` is an exact satisfaction function for
`rmiSecondStageLowerProperty`. -/
theorem isSatisfactionFunction_rmiSecondStageLowerFSat (k_prev k_curr k_next p_i ε : ℝ) :
    IsSatisfactionFunction (rmiSecondStageLowerProperty k_prev k_curr k_next p_i ε)
      (rmiSecondStageLowerFSat p_i ε) := by
  rw [isSatisfactionFunction_iff]
  intro y
  change p_i - ε ≤ y 0 ↔ 0 ≤ y 0 - p_i + ε
  constructor <;> intro h <;> linarith

/-- `rmiSecondStageUpperFSat p_i ε` is an exact satisfaction function for
`rmiSecondStageUpperProperty`. -/
theorem isSatisfactionFunction_rmiSecondStageUpperFSat (k_prev k_curr k_next p_i ε : ℝ) :
    IsSatisfactionFunction (rmiSecondStageUpperProperty k_prev k_curr k_next p_i ε)
      (rmiSecondStageUpperFSat p_i ε) := by
  rw [isSatisfactionFunction_iff]
  intro y
  change y 0 ≤ p_i + ε ↔ 0 ≤ p_i + ε - y 0
  constructor <;> intro h <;> linarith

/-- `rmiSecondStageLowerProperty` with `rmiSecondStageLowerFSat` is a linear property. -/
theorem isLinearProperty_rmiSecondStageLower (k_prev k_curr k_next p_i ε : ℝ) :
    IsLinearProperty (rmiSecondStageLowerProperty k_prev k_curr k_next p_i ε)
      (rmiSecondStageLowerFSat p_i ε) := by
  rw [isLinearProperty_iff]
  refine ⟨isSatisfactionFunction_rmiSecondStageLowerFSat k_prev k_curr k_next p_i ε,
    (isCompact_and_polyhedron_rmiKeyInterval k_prev k_curr k_next).2, ?_⟩
  refine isAffineReal_iff.2 ⟨LinearMap.proj (R := ℝ) (0 : Fin 1), -p_i + ε, fun y => ?_⟩
  simp only [rmiSecondStageLowerFSat_def, LinearMap.proj_apply]
  ring

/-- `rmiSecondStageUpperProperty` with `rmiSecondStageUpperFSat` is a linear property. -/
theorem isLinearProperty_rmiSecondStageUpper (k_prev k_curr k_next p_i ε : ℝ) :
    IsLinearProperty (rmiSecondStageUpperProperty k_prev k_curr k_next p_i ε)
      (rmiSecondStageUpperFSat p_i ε) := by
  rw [isLinearProperty_iff]
  refine ⟨isSatisfactionFunction_rmiSecondStageUpperFSat k_prev k_curr k_next p_i ε,
    (isCompact_and_polyhedron_rmiKeyInterval k_prev k_curr k_next).2, ?_⟩
  refine isAffineReal_iff.2 ⟨-LinearMap.proj (R := ℝ) (0 : Fin 1), p_i + ε, fun y => ?_⟩
  simp only [rmiSecondStageUpperFSat_def, LinearMap.neg_apply, LinearMap.proj_apply]
  ring

/-- Two-sided second-stage RMI specification `Φ = {φ_i | i : ι}` (`main.tex:2768-2769`). -/
def rmiSecondStageBoxSpec {ι : Type*} (k_prev k_curr k_next p : ι → ℝ) (ε : ℝ) :
    Specification 1 1 :=
  Set.range fun i => rmiSecondStageBoxProperty (k_prev i) (k_curr i) (k_next i) (p i) ε

/-- Split linear second-stage RMI specification `Φ = {φ_i | i : ι} ∪ {ψ_i | i : ι}`
(`main.tex:2784`). -/
def rmiSecondStageSplitSpec {ι : Type*} (k_prev k_curr k_next p : ι → ℝ) (ε : ℝ) :
    Specification 1 1 :=
  (Set.range fun i => rmiSecondStageLowerProperty (k_prev i) (k_curr i) (k_next i) (p i) ε) ∪
    (Set.range fun i => rmiSecondStageUpperProperty (k_prev i) (k_curr i) (k_next i) (p i) ε)

/-- A network models `rmiSecondStageBoxSpec` if and only if it models the split single-constraint
specification `rmiSecondStageSplitSpec`. -/
theorem modelsSpec_rmiSecondStageBoxSpec_iff_split {ι : Type*}
    {net : (Fin 1 → ℝ) → (Fin 1 → ℝ)} (k_prev k_curr k_next p : ι → ℝ) (ε : ℝ) :
    ModelsSpec net (rmiSecondStageBoxSpec k_prev k_curr k_next p ε) ↔
      ModelsSpec net (rmiSecondStageSplitSpec k_prev k_curr k_next p ε) := by
  simp only [modelsSpec_iff, rmiSecondStageBoxSpec, rmiSecondStageSplitSpec,
    Set.mem_union, Set.mem_range]
  constructor
  · intro h φ hφ
    rcases hφ with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (rmiSecondStage_split_iff (k_prev i) (k_curr i) (k_next i) (p i) ε).1
        (h _ ⟨i, rfl⟩) |>.1
    · exact (rmiSecondStage_split_iff (k_prev i) (k_curr i) (k_next i) (p i) ε).1
        (h _ ⟨i, rfl⟩) |>.2
  · rintro h φ ⟨i, rfl⟩
    exact (rmiSecondStage_split_iff (k_prev i) (k_curr i) (k_next i) (p i) ε).2
      ⟨h _ (Or.inl ⟨i, rfl⟩), h _ (Or.inr ⟨i, rfl⟩)⟩

/-- The split second-stage RMI specification `rmiSecondStageSplitSpec` is a linear specification
when paired with `rmiSecondStageLowerFSat` on lower constraints and `rmiSecondStageUpperFSat`
on upper constraints. -/
theorem isLinearSpecification_rmiSecondStageSplitSpec {ι : Type*}
    (k_prev k_curr k_next p : ι → ℝ) (ε : ℝ) :
    ∃ fSat : Property 1 1 → (Fin 1 → ℝ) → ℝ,
      IsLinearSpecification (rmiSecondStageSplitSpec k_prev k_curr k_next p ε) fSat := by
  classical
  let lowerProp : ι → Property 1 1 := fun i =>
    rmiSecondStageLowerProperty (k_prev i) (k_curr i) (k_next i) (p i) ε
  let upperProp : ι → Property 1 1 := fun i =>
    rmiSecondStageUpperProperty (k_prev i) (k_curr i) (k_next i) (p i) ε
  refine ⟨fun φ =>
    if hL : φ ∈ Set.range lowerProp then rmiSecondStageLowerFSat (p (Classical.choose hL)) ε
    else if hU : φ ∈ Set.range upperProp then rmiSecondStageUpperFSat (p (Classical.choose hU)) ε
    else fun _ => 0, ?_⟩
  rw [isLinearSpecification_iff]
  intro φ hφ
  split_ifs with hL hU
  · exact Eq.ndrec (motive := fun ψ =>
        IsLinearProperty ψ (rmiSecondStageLowerFSat (p (Classical.choose hL)) ε))
      (isLinearProperty_rmiSecondStageLower (k_prev _) (k_curr _) (k_next _) (p _) ε)
      (Classical.choose_spec hL)
  · exact Eq.ndrec (motive := fun ψ =>
        IsLinearProperty ψ (rmiSecondStageUpperFSat (p (Classical.choose hU)) ε))
      (isLinearProperty_rmiSecondStageUpper (k_prev _) (k_curr _) (k_next _) (p _) ε)
      (Classical.choose_spec hU)
  · exfalso
    rcases hφ with h1 | h2
    · exact hL h1
    · exact hU h2

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Non-degenerate 2D linear regression repair problem on `[-1, 1]^2` with MSE objective
targeting `1` at `0` and output requirement `y_0 ≥ 1`. -/
noncomputable def nonVacuityLinearRegProblem : RepairProblem ((Fin 2 → ℝ) × ℝ) 2 1 where
  net := linearRegressionNet
  property := ⟨hyperRectangle ![-1, -1] ![1, 1], {y | 1 ≤ y 0}⟩
  fSat := fun y => y 0 - 1
  objective := mseObjective ![0] (fun _ => 1)

@[simp]
theorem nonVacuityLinearRegProblem_net :
    nonVacuityLinearRegProblem.net = linearRegressionNet := by rfl

@[simp]
theorem nonVacuityLinearRegProblem_property :
    nonVacuityLinearRegProblem.property = ⟨hyperRectangle ![-1, -1] ![1, 1], {y | 1 ≤ y 0}⟩ := by
  rfl

@[simp]
theorem nonVacuityLinearRegProblem_fSat :
    nonVacuityLinearRegProblem.fSat = fun y : Fin 1 → ℝ => y 0 - 1 := by rfl

@[simp]
theorem nonVacuityLinearRegProblem_objective :
    nonVacuityLinearRegProblem.objective = mseObjective ![0] (fun _ => 1) := by rfl

/-- Joint intended-domain non-vacuity witness for linear-constraint termination
(`lin_term_exists_terminating_run` and `linearRegression_terminating_run_bound_and_optimality`): on
`[-1, 1]^2` with a 2D linear regression model and MSE objective, all hypotheses hold simultaneously
and CGR terminates in at most `2 ^ |vert([-1, 1]^2)|` steps with a verified, locally optimal linear
regression model. -/
theorem nonVacuity_linearRegression_witness :
    ∃ nBar ≤ 2 ^ (finite_extremePoints_of_isConvexPolyhedron
        (isConvexPolyhedron_hyperRectangle (![-1, -1] : Fin 2 → ℝ) ![1, 1])).toFinset.card,
      ∃ θ x, IsCgrTerminatingRun nonVacuityLinearRegProblem θ x nBar ∧
        ModelsProperty (nonVacuityLinearRegProblem.net (θ (nBar - 1)))
          nonVacuityLinearRegProblem.property ∧
        IsRepairLocalMin nonVacuityLinearRegProblem (θ (nBar - 1)) := by
  have hcomp : IsCompact nonVacuityLinearRegProblem.property.inputSet := by
    rw [nonVacuityLinearRegProblem_property]
    exact isCompact_hyperRectangle _ _
  have hpoly : TauCeti.IsConvexPolyhedron nonVacuityLinearRegProblem.property.inputSet := by
    rw [nonVacuityLinearRegProblem_property]
    exact isConvexPolyhedron_hyperRectangle _ _
  have hf : IsSatisfactionFunction nonVacuityLinearRegProblem.property
      nonVacuityLinearRegProblem.fSat := by
    intro y
    rw [nonVacuityLinearRegProblem_property, nonVacuityLinearRegProblem_fSat]
    change 1 ≤ y 0 ↔ 0 ≤ y 0 - 1
    exact sub_nonneg.symm
  have hlin : IsLinearProperty nonVacuityLinearRegProblem.property
      nonVacuityLinearRegProblem.fSat := by
    rw [isLinearProperty_iff]
    refine ⟨hf, hpoly, isAffineReal_iff.2 ⟨LinearMap.proj (R := ℝ) (0 : Fin 1), -1, fun y => ?_⟩⟩
    simp only [nonVacuityLinearRegProblem_fSat, LinearMap.proj_apply]
    ring
  have haff : ∀ θ', IsAffineReal (fun x => nonVacuityLinearRegProblem.fSat
      (nonVacuityLinearRegProblem.net θ' x)) := by
    intro θ'
    simp only [nonVacuityLinearRegProblem_net]
    exact isAffineReal_fSat_linearRegressionNet hlin θ'
  have hne : nonVacuityLinearRegProblem.property.inputSet.Nonempty := by
    rw [nonVacuityLinearRegProblem_property]
    refine ⟨0, fun i _ => ?_⟩
    fin_cases i <;> simp
  have hfeas : (repairFeasibleSet nonVacuityLinearRegProblem).Nonempty := by
    refine ⟨(0, 1), mem_repairFeasibleSet_iff.2 fun x _ => ?_⟩
    rw [nonVacuityLinearRegProblem_fSat, nonVacuityLinearRegProblem_net]
    change 0 ≤ linearRegressionNet (0, 1) x 0 - 1
    simp [linearRegressionNet_apply]
  have hmin_cr : ∀ (k : ℕ) (xs : Fin k → (Fin 2 → ℝ)),
      (∀ i, xs i ∈ nonVacuityLinearRegProblem.property.inputSet) →
      (crFeasibleSet nonVacuityLinearRegProblem xs).Nonempty →
      ∃ θ₀, IsLocalMinCR nonVacuityLinearRegProblem xs θ₀ := by
    intro k xs _ _
    have hmem : ((0 : Fin 2 → ℝ), (1 : ℝ)) ∈ crFeasibleSet nonVacuityLinearRegProblem xs := by
      rw [mem_crFeasibleSet_iff]
      intro i
      rw [nonVacuityLinearRegProblem_net, nonVacuityLinearRegProblem_fSat]
      change 0 ≤ linearRegressionNet (0, 1) (xs i) 0 - 1
      simp [linearRegressionNet_apply]
    refine ⟨(0, 1), IsGlobalMinCR.isLocalMinCR ?_⟩
    rw [isGlobalMinCR_iff]
    refine ⟨hmem, fun θ' _ => ?_⟩
    simp only [nonVacuityLinearRegProblem_objective, mseObjective_def, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, linearRegressionNet_apply, Pi.zero_apply,
      Matrix.cons_val_zero, zero_mul, Finset.sum_const_zero, zero_add, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.cast_one, div_one]
    exact sq_nonneg _
  obtain ⟨nBar, hbound, θ, x, hterm, hmod⟩ :=
    lin_term_exists_terminating_run hf hne hcomp hpoly haff hfeas hmin_cr
  have hopt := (linearRegression_terminating_run_bound_and_optimality
    nonVacuityLinearRegProblem_net hlin hcomp hterm).2.2
  refine ⟨nBar, ?_, θ, x, hterm, hmod, hopt⟩
  convert hbound
  rw [nonVacuityLinearRegProblem_property]

/-- Joint intended-domain non-vacuity witness for deep linear network termination
(`deepLinearNet_terminating_run_bound_and_optimality`): on `[-1, 1]^2`, a 2-layer deep linear
network `TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) ![2, 2, 1]` starts at an initially
violating parameter `θ₀ = 0` (`f_Sat = -1 < 0`) and terminates in `2` CGR steps at a verified,
globally optimal deep linear network (`f_Sat = 0 ≥ 0`), while satisfying the linear-termination
step bound and optimality guarantees. -/
theorem nonVacuity_deepLinearNet_witness :
    let d : Fin 3 → ℕ := ![2, 2, 1]
    let hd0 : d 0 = 2 := rfl
    let hdm : d (Fin.last 2) = 1 := rfl
    let A := TauCeti.Neuromanifold.MLPSpec.linear (K := ℝ) d
    let j0 : Fin (A.width (1 : Fin 2).succ) :=
      ⟨0, by rw [TauCeti.Neuromanifold.MLPSpec.linear_width]; decide⟩
    let φ : Property 2 1 := ⟨hyperRectangle ![-1, -1] ![1, 1], {y | 1 ≤ y 0}⟩
    let fSat : (Fin 1 → ℝ) → ℝ := fun y => y 0 - 1
    let J : A.Parameters → ℝ :=
      fun θ =>
        2 * (∑ i, ∑ j, (θ 0).1 i j ^ 2) +
          2 * (∑ i, (θ 0).2 i ^ 2) +
          2 * (∑ i, ∑ j, (θ 1).1 i j ^ 2) +
          ((θ 1).2 j0) ^ 2
    let R : RepairProblem A.Parameters 2 1 :=
      ⟨deepLinearNet d hd0 hdm, φ, fSat, J⟩
    ∃ θ x, IsCgrGlobalTerminatingRun R θ x 2 ∧
      R.fSat (R.net (θ 0) (x 0)) < 0 ∧
      ModelsProperty (R.net (θ 1)) φ ∧
      IsRepairGlobalMin R (θ 1) ∧
      IsRepairLocalMin R (θ 1) := by
  intro d hd0 hdm A j0 φ fSat J R
  let h1 : A.width (1 : Fin 2).castSucc = 2 := by
    rw [TauCeti.Neuromanifold.MLPSpec.linear_width]
    rfl
  let h2 : A.width (1 : Fin 2).succ = 1 := by
    rw [TauCeti.Neuromanifold.MLPSpec.linear_width]
    rfl
  let e1 : Fin (A.width (1 : Fin 2).castSucc) ≃ Fin 2 := finCongr h1
  let e2 : Fin (A.width (1 : Fin 2).succ) ≃ Fin 1 := finCongr h2
  let i0 : Fin (A.width (1 : Fin 2).castSucc) := e1.symm 0
  let i1 : Fin (A.width (1 : Fin 2).castSucc) := e1.symm 1
  let θ₀ : A.Parameters := fun layer =>
    match layer with
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (0, 0)
  let θ₁ : A.Parameters := fun layer =>
    match layer with
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (0, fun _ => 1)
  let θ : ℕ → A.Parameters := fun k => if k = 0 then θ₀ else θ₁
  let x : ℕ → (Fin 2 → ℝ) := fun _ => 0
  have hreal_zero :
      ∀ p : A.Parameters,
        deepLinearNet d hd0 hdm p 0 0 =
          (p 1).1 j0 i0 * (p 0).2 i0 + (p 1).1 j0 i1 * (p 0).2 i1 + (p 1).2 j0 := by
    intro p
    rw [deepLinearNet_apply]
    have hin : (fun i : Fin (A.width 0) => (0 : Fin 2 → ℝ)
        (i.cast ((congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) 0).trans hd0))) = 0 :=
      rfl
    have hout : ((0 : Fin 1).cast
        ((congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) (Fin.last 2)).trans hdm).symm) =
        j0 :=
      Fin.ext rfl
    rw [hin, hout, TauCeti.Neuromanifold.MLPSpec.realize_succ]
    have hpref : A.evalPrefix p 0 (Fin.last 1).castSucc = (p 0).2 := by
      change A.evalPrefix p 0 (0 : Fin 2).succ = (p 0).2
      rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ]
      dsimp only [A]
      simp only [Fin.castSucc_zero, TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero,
        TauCeti.Neuromanifold.MLPSpec.layerActivation_linear, Matrix.mulVec_zero, Pi.zero_apply,
        zero_add, id_eq]
    rw [hpref]
    change (Matrix.mulVec (p 1).1 (p 0).2 + (p 1).2) j0 =
      (p 1).1 j0 i0 * (p 0).2 i0 + (p 1).1 j0 i1 * (p 0).2 i1 + (p 1).2 j0
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    have hsum : (∑ k : Fin (A.width (1 : Fin 2).castSucc), (p 1).1 j0 k * (p 0).2 k) =
        (p 1).1 j0 i0 * (p 0).2 i0 + (p 1).1 j0 i1 * (p 0).2 i1 := by
      refine (Fintype.sum_equiv e1 _
        (fun k => (p 1).1 j0 (e1.symm k) * (p 0).2 (e1.symm k)) fun k => by simp).trans ?_
      rw [Fin.sum_univ_two]
    rw [hsum]
  have hθ₀_eval :
      ∀ z : Fin 2 → ℝ, deepLinearNet d hd0 hdm θ₀ z 0 = 0 := by
    intro z
    rw [deepLinearNet_apply]
    have hout : ((0 : Fin 1).cast
        ((congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) (Fin.last 2)).trans hdm).symm) =
        j0 :=
      Fin.ext rfl
    rw [hout, TauCeti.Neuromanifold.MLPSpec.realize_succ]
    have h10 : (θ₀ (Fin.last 1)).1 = 0 := rfl
    have h11 : (θ₀ (Fin.last 1)).2 = 0 := rfl
    rw [h10, h11]
    simp
  have hθ₁_eval :
      ∀ z : Fin 2 → ℝ, deepLinearNet d hd0 hdm θ₁ z 0 = 1 := by
    intro z
    rw [deepLinearNet_apply]
    have hout : ((0 : Fin 1).cast
        ((congrFun (TauCeti.Neuromanifold.MLPSpec.linear_width d) (Fin.last 2)).trans hdm).symm) =
        j0 :=
      Fin.ext rfl
    rw [hout, TauCeti.Neuromanifold.MLPSpec.realize_succ]
    have h10 : (θ₁ (Fin.last 1)).1 = 0 := rfl
    have h11 : (θ₁ (Fin.last 1)).2 = fun _ => 1 := rfl
    rw [h10, h11]
    simp
  have hx_mem : (0 : Fin 2 → ℝ) ∈ φ.inputSet := by
    intro i _
    fin_cases i <;> norm_num
  have hJ_nonneg : ∀ p, 0 ≤ J p := fun p => by
    dsimp only [J]
    positivity
  have hJ_θ₀ : J θ₀ = 0 := by
    simp [J, θ₀]
  have hJ_θ₁ : J θ₁ = 1 := by
    simp [J, θ₁]
  have hJ_ge_one :
      ∀ p : A.Parameters,
        0 ≤ fSat (deepLinearNet d hd0 hdm p 0) → 1 ≤ J p := by
    intro p hp
    have hp' :
        1 ≤ (p 1).1 j0 i0 * (p 0).2 i0 + (p 1).1 j0 i1 * (p 0).2 i1 + (p 1).2 j0 := by
      dsimp only [fSat] at hp
      rw [hreal_zero] at hp
      linarith
    set a0 : ℝ := (p 1).1 j0 i0
    set a1 : ℝ := (p 1).1 j0 i1
    set u0 : ℝ := (p 0).2 i0
    set u1 : ℝ := (p 0).2 i1
    set c : ℝ := (p 1).2 j0
    have hw0_nonneg : 0 ≤ ∑ i, ∑ j, (p 0).1 i j ^ 2 := by positivity
    have hb0_sum : (∑ i, (p 0).2 i ^ 2) = u0 ^ 2 + u1 ^ 2 := by
      refine (Fintype.sum_equiv e1 _
        (fun k => (p 0).2 (e1.symm k) ^ 2) fun k => by simp).trans ?_
      rw [Fin.sum_univ_two]
    have hw1_sum : (∑ i, ∑ j, (p 1).1 i j ^ 2) = a0 ^ 2 + a1 ^ 2 := by
      refine (Fintype.sum_equiv e2 _
        (fun i => ∑ j, (p 1).1 (e2.symm i) j ^ 2) fun i => by simp).trans ?_
      rw [Fin.sum_univ_one]
      have hj0_eq : e2.symm 0 = j0 := Fin.ext rfl
      rw [hj0_eq]
      refine (Fintype.sum_equiv e1 _
        (fun j => (p 1).1 j0 (e1.symm j) ^ 2) fun j => by simp).trans ?_
      rw [Fin.sum_univ_two]
    have hquad : 1 ≤ 2 * (u0 ^ 2 + u1 ^ 2) + 2 * (a0 ^ 2 + a1 ^ 2) + c ^ 2 := by
      nlinarith [sq_nonneg (a0 - u0), sq_nonneg (a1 - u1), sq_nonneg (1 - c)]
    dsimp only [J]
    rw [hb0_sum, hw1_sum]
    linarith
  have hterm : IsCgrGlobalTerminatingRun R θ x 2 := by
    refine ⟨by norm_num, fun k hk => ?_, fun k hk => ?_, ?_⟩
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · refine ⟨?_, ?_⟩
        · rw [isGlobalMinCR_iff]
          refine ⟨by simp [crFeasibleSet_zero], fun p _ => ?_⟩
          dsimp only [R]
          simp only [θ, ↓reduceIte, hJ_θ₀]
          exact hJ_nonneg p
        · rw [isGlobalMinV_iff]
          refine ⟨hx_mem, fun z _ => ?_⟩
          dsimp only [R, fSat]
          simp only [θ, x, ↓reduceIte, hθ₀_eval, le_refl]
          trivial
      · refine ⟨?_, ?_⟩
        · rw [isGlobalMinCR_iff]
          refine ⟨?_, fun p hp => ?_⟩
          · rw [mem_crFeasibleSet_iff]
            intro i
            fin_cases i
            dsimp only [R, fSat]
            simp only [θ, x, one_ne_zero, ↓reduceIte, hθ₁_eval]
            norm_num
          · have hp0 := mem_crFeasibleSet_iff.1 hp ⟨0, Nat.zero_lt_one⟩
            dsimp only [R] at hp0 ⊢
            simp only [θ, x, one_ne_zero, ↓reduceIte, hJ_θ₁] at hp0 ⊢
            exact hJ_ge_one p hp0
        · rw [isGlobalMinV_iff]
          refine ⟨hx_mem, fun z _ => ?_⟩
          dsimp only [R, fSat]
          simp only [θ, x, one_ne_zero, ↓reduceIte, hθ₁_eval, le_refl]
          trivial
    · have hk0 : k = 0 := by omega
      subst hk0
      dsimp only [R, fSat]
      simp only [θ, x, ↓reduceIte, hθ₀_eval]
      norm_num
    · dsimp only [R, fSat]
      simp only [θ, x, Nat.reduceSubDiff, one_ne_zero, ↓reduceIte, hθ₁_eval]
      norm_num
  have hcomp : IsCompact φ.inputSet := isCompact_hyperRectangle _ _
  have hpoly : TauCeti.IsConvexPolyhedron φ.inputSet := isConvexPolyhedron_hyperRectangle _ _
  have hf : IsSatisfactionFunction φ fSat := fun y => by
    change 1 ≤ y 0 ↔ 0 ≤ y 0 - 1
    exact sub_nonneg.symm
  have hlin : IsLinearProperty φ fSat := by
    rw [isLinearProperty_iff]
    refine ⟨hf, hpoly, isAffineReal_iff.2 ⟨LinearMap.proj (R := ℝ) (0 : Fin 1), -1, fun y => ?_⟩⟩
    simp only [fSat, LinearMap.proj_apply]
    ring
  obtain ⟨_, hmod, hloc⟩ :=
    deepLinearNet_terminating_run_bound_and_optimality d hd0 hdm rfl hlin hcomp
      hterm.isCgrTerminatingRun
  exact ⟨θ, x, hterm, hterm.2.2.1 0 (by norm_num), hmod,
    cgr_terminating_run_global_optimal hterm, hloc⟩

/-- Joint intended-domain non-vacuity witness for element-wise monotone termination
(`singleReluRepairProblem_terminating_run`): on `[-1, 1]^2` (with 4 extreme points), a 2D single
ReLU neuron (`TauCeti.Neuromanifold.MLPSpec ℝ 2` with widths `![2, 1, 1]`) starts at an initially
violating parameter `θ₀ = 0` (`f_Sat = -1 < 0`) and terminates in `2` CGR steps at a verified,
globally optimal repaired neuron (`f_Sat = 0 ≥ 0`). -/
theorem nonVacuity_singleReluNeuron_witness :
    let φ : Property 2 1 := ⟨hyperRectangle ![-1, -1] ![1, 1], {y | 1 ≤ y 0}⟩
    let i0 : Fin ((singleReluNeuronSpec 2).width 1) := ⟨0, Nat.zero_lt_one⟩
    let j0 : Fin ((singleReluNeuronSpec 2).width (Fin.last 2)) := ⟨0, Nat.zero_lt_one⟩
    let k0 : Fin ((singleReluNeuronSpec 2).width 0) := ⟨0, Nat.zero_lt_two⟩
    let k1 : Fin ((singleReluNeuronSpec 2).width 0) := ⟨1, Nat.one_lt_two⟩
    let J : (singleReluNeuronSpec 2).Parameters → ℝ :=
      fun θ => 2 * ((θ 0).1 i0 k0) ^ 2 + 2 * ((θ 0).1 i0 k1) ^ 2 + 2 * ((θ 0).2 i0) ^ 2 +
        2 * ((θ 1).1 j0 i0) ^ 2 + ((θ 1).2 j0) ^ 2
    ∃ θ x, IsCgrGlobalTerminatingRun (singleReluRepairProblem 2 φ (fun y => y 0 - 1) J) θ x 2 ∧
      (∀ k < 2, PrefersVertexGlobalMinV
        (singleReluRepairProblem 2 φ (fun y => y 0 - 1) J) (θ k) (x k)) ∧
      ModelsProperty ((singleReluRepairProblem 2 φ (fun y => y 0 - 1) J).net (θ 1)) φ ∧
      IsRepairGlobalMin (singleReluRepairProblem 2 φ (fun y => y 0 - 1) J) (θ 1) := by
  intro φ i0 j0 k0 k1 J
  let θ₀ : (singleReluNeuronSpec 2).Parameters := fun layer =>
    match layer with
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (0, 0)
  let θ₁ : (singleReluNeuronSpec 2).Parameters := fun layer =>
    match layer with
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (0, fun _ => 1)
  let x₀ : Fin 2 → ℝ := ![-1, -1]
  let x₁ : Fin 2 → ℝ := ![1, 1]
  let θ : ℕ → (singleReluNeuronSpec 2).Parameters := fun k => if k = 0 then θ₀ else θ₁
  let x : ℕ → (Fin 2 → ℝ) := fun k => if k = 0 then x₀ else x₁
  have hθ₀_eval : ∀ z : Fin 2 → ℝ,
      fcnnRealize (m := 1) (singleReluNeuronSpec 2) rfl rfl θ₀ z 0 = 0 := by
    intro z
    rw [fcnnRealize_singleReluNeuronSpec_apply]
    simp [θ₀]
  have hθ₁_eval : ∀ z : Fin 2 → ℝ,
      fcnnRealize (m := 1) (singleReluNeuronSpec 2) rfl rfl θ₁ z 0 = 1 := by
    intro z
    rw [fcnnRealize_singleReluNeuronSpec_apply]
    simp [θ₁]
  have hbox_le : ∀ i : Fin 2, (![-1, -1] : Fin 2 → ℝ) i ≤ (![1, 1] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hx₀_ext : x₀ ∈ Set.extremePoints ℝ φ.inputSet := by
    change x₀ ∈ Set.extremePoints ℝ (hyperRectangle ![-1, -1] ![1, 1])
    rw [extremePoints_hyperRectangle _ _ hbox_le]
    intro i _
    fin_cases i <;> simp [x₀]
  have hx₁_ext : x₁ ∈ Set.extremePoints ℝ φ.inputSet := by
    change x₁ ∈ Set.extremePoints ℝ (hyperRectangle ![-1, -1] ![1, 1])
    rw [extremePoints_hyperRectangle _ _ hbox_le]
    intro i _
    fin_cases i <;> simp [x₁]
  have hJ_nonneg : ∀ p : (singleReluNeuronSpec 2).Parameters, 0 ≤ J p := fun p => by
    dsimp only [J]
    positivity
  have hJ_θ₀ : J θ₀ = 0 := by simp [J, θ₀]
  have hJ_θ₁ : J θ₁ = 1 := by simp [J, θ₁]
  have hJ_ge_one : ∀ p : (singleReluNeuronSpec 2).Parameters,
      0 ≤ fcnnRealize (m := 1) (singleReluNeuronSpec 2) rfl rfl p x₀ 0 - 1 → 1 ≤ J p := by
    intro p hp
    set w0 := (p 0).1 i0 k0
    set w1 := (p 0).1 i0 k1
    set b1 := (p 0).2 i0
    set w2 := (p 1).1 j0 i0
    set b2 := (p 1).2 j0
    set u := w0 * x₀ 0 + w1 * x₀ 1 + b1
    have hu_sum : singleNeuronAffine (fun i : Fin 2 => (p 0).1 i0 i) b1 x₀ = u := by
      rw [singleNeuronAffine_def, Fin.sum_univ_two]
      rfl
    have hp' : 0 ≤ w2 * reluScalar u + b2 - 1 := by
      rw [fcnnRealize_singleReluNeuronSpec_apply] at hp
      have hp1 : 0 ≤ w2 * reluNeuron (fun i : Fin 2 => (p 0).1 i0 i) b1 x₀ + b2 - 1 := hp
      rwa [reluNeuron_def, hu_sum] at hp1
    by_cases hb2 : 1 ≤ b2
    · have hsq : 1 ≤ b2 ^ 2 := by nlinarith
      have hrest : 0 ≤ 2 * w0 ^ 2 + 2 * w1 ^ 2 + 2 * b1 ^ 2 + 2 * w2 ^ 2 := by positivity
      change 1 ≤ 2 * w0 ^ 2 + 2 * w1 ^ 2 + 2 * b1 ^ 2 + 2 * w2 ^ 2 + b2 ^ 2
      linarith
    · push Not at hb2
      have hprod : 0 < w2 * reluScalar u := by linarith
      have hru_nonneg : 0 ≤ reluScalar u := reluScalar_nonneg u
      have hw2_pos : 0 < w2 := by
        by_contra! hw2
        have : w2 * reluScalar u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw2 hru_nonneg
        linarith
      have hru_pos : 0 < reluScalar u := by
        by_contra! hru
        have : w2 * reluScalar u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw2_pos.le hru
        linarith
      have hu_pos : 0 < u := by
        by_contra! hu
        rw [reluScalar_of_nonpos hu] at hru_pos
        exact lt_irrefl 0 hru_pos
      rw [reluScalar_of_nonneg hu_pos.le] at hp'
      have hu_eq : u = -w0 - w1 + b1 := by
        simp only [u, x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hcs : u ^ 2 ≤ 3 * (w0 ^ 2 + w1 ^ 2 + b1 ^ 2) := by
        rw [hu_eq]
        nlinarith [sq_nonneg (w0 - w1), sq_nonneg (w0 + b1), sq_nonneg (w1 + b1)]
      have hamgm : 6 * (w2 * u) ≤ 6 * w2 ^ 2 + 2 * u ^ 2 := by
        nlinarith [sq_nonneg (2 * w2 - u), sq_nonneg u]
      have h1_le : 1 - b2 ≤ w2 * u := by linarith
      have hquad : 1 ≤ 2 * (1 - b2) + b2 ^ 2 := by nlinarith [sq_nonneg (1 - b2)]
      change 1 ≤ 2 * w0 ^ 2 + 2 * w1 ^ 2 + 2 * b1 ^ 2 + 2 * w2 ^ 2 + b2 ^ 2
      linarith
  have hterm : IsCgrGlobalTerminatingRun
      (singleReluRepairProblem 2 φ (fun y => y 0 - 1) J) θ x 2 := by
    refine ⟨by omega, fun k hk => ?_, fun k hk => ?_, ?_⟩
    · have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · refine ⟨?_, ?_⟩
        · rw [isGlobalMinCR_iff]
          refine ⟨by simp [crFeasibleSet_zero], fun p _ => ?_⟩
          simp only [singleReluRepairProblem_objective, θ, ↓reduceIte, hJ_θ₀]
          exact hJ_nonneg p
        · rw [isGlobalMinV_iff]
          refine ⟨extremePoints_subset hx₀_ext, fun z _ => ?_⟩
          simp only [singleReluRepairProblem_net, singleReluRepairProblem_fSat,
            θ, x, ↓reduceIte, hθ₀_eval]
          exact le_refl _
      · refine ⟨?_, ?_⟩
        · rw [isGlobalMinCR_iff]
          refine ⟨?_, fun p hp => ?_⟩
          · rw [mem_crFeasibleSet_iff]
            intro i
            fin_cases i
            simp only [singleReluRepairProblem_net, singleReluRepairProblem_fSat,
              θ, x, one_ne_zero, ↓reduceIte, hθ₁_eval]
            norm_num
          · have hp0 := mem_crFeasibleSet_iff.1 hp ⟨0, Nat.zero_lt_one⟩
            simp only [singleReluRepairProblem_net, singleReluRepairProblem_fSat,
              x, ↓reduceIte] at hp0
            simp only [singleReluRepairProblem_objective, θ, one_ne_zero, ↓reduceIte, hJ_θ₁]
            exact hJ_ge_one p hp0
        · rw [isGlobalMinV_iff]
          refine ⟨extremePoints_subset hx₁_ext, fun z _ => ?_⟩
          simp only [singleReluRepairProblem_net, singleReluRepairProblem_fSat,
            θ, x, one_ne_zero, ↓reduceIte, hθ₁_eval]
          exact le_refl _
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [singleReluRepairProblem_net, singleReluRepairProblem_fSat,
        θ, x, ↓reduceIte, hθ₀_eval]
      norm_num
    · simp only [singleReluRepairProblem_net, singleReluRepairProblem_fSat,
        θ, x, Nat.reduceSubDiff, one_ne_zero, ↓reduceIte, hθ₁_eval]
      norm_num
  have hpref : ∀ k < 2, PrefersVertexGlobalMinV
      (singleReluRepairProblem 2 φ (fun y => y 0 - 1) J) (θ k) (x k) := by
    intro k hk
    rw [prefersVertexGlobalMinV_iff]
    intro _
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · simpa only [singleReluRepairProblem_property, x, ↓reduceIte] using hx₀_ext
    · simpa only [singleReluRepairProblem_property, x, one_ne_zero, ↓reduceIte] using hx₁_ext
  have hf : IsSatisfactionFunction φ (fun y : Fin 1 → ℝ => y 0 - 1) := by
    intro y
    change 1 ≤ y 0 ↔ 0 ≤ y 0 - 1
    exact sub_nonneg.symm
  exact ⟨θ, x, hterm, hpref,
    cgr_terminating_run_modelsProperty hf hterm.isCgrTerminatingRun,
    cgr_terminating_run_global_optimal hterm⟩

/-! ### Compiling Counterexamples for `README.md#formalization-notes` -/

/-- Printed satisfaction function `f_Sat(y) = y_0 - p_i - ε`, which has the opposite sign on `ε`
relative to `y_0 ≥ p_i - ε`. -/
def rmiSecondStageLowerFSatPrinted (p_i ε : ℝ) (y : Fin 1 → ℝ) : ℝ :=
  y 0 - p_i - ε

/-- Counterexample for the printed second-stage RMI lower satisfaction function: for any `p_i : ℝ`
and any `ε > 0` (such as `ε = 100` or `ε = 150`), at `y = fun _ => p_i`, `y` lies in the output
set `{y | p_i - ε ≤ y 0}` of `rmiSecondStageLowerProperty`, yet
`rmiSecondStageLowerFSatPrinted p_i ε y = -ε < 0`, refuting `IsSatisfactionFunction`. -/
theorem erratum1_rmi_printed_fsat_counterexample (k_prev k_curr k_next p_i ε : ℝ) (hε : 0 < ε) :
    ¬ IsSatisfactionFunction (rmiSecondStageLowerProperty k_prev k_curr k_next p_i ε)
        (rmiSecondStageLowerFSatPrinted p_i ε) := by
  intro hsat
  let y : Fin 1 → ℝ := fun _ => p_i
  have hy_in : y ∈ (rmiSecondStageLowerProperty k_prev k_curr k_next p_i ε).outputSet := by
    change p_i - ε ≤ y 0
    simp only [y]
    linarith
  have hy_nonneg : 0 ≤ rmiSecondStageLowerFSatPrinted p_i ε y := (hsat y).mp hy_in
  change 0 ≤ y 0 - p_i - ε at hy_nonneg
  simp only [y, sub_self, zero_sub] at hy_nonneg
  linarith

/-- Counterexample for non-vertex global minimisers in linear verification subproblems: on the
compact convex polytope `[0, 1]^2`, for the linear repair problem with
`net_θ(x) = (θ + x_0 - 1)`, `f_Sat(y) = y_0`, and `J(θ) = θ^2`, at `θ = 0` the edge midpoint
`x^(1) = (0, 1/2)` is a genuine global minimiser of `V_1` (`IsGlobalMinV`) that is NOT a vertex
of `[0, 1]^2`, refuting `x^(N) ∈ vert(X_φ)` when no vertex tie-breaking is enforced. -/
theorem erratum2_lin_term_nonvertex_minimizer_counterexample :
    let X : Set (Fin 2 → ℝ) := hyperRectangle ![0, 0] ![1, 1]
    let φ : Property 2 1 := ⟨X, {y | 0 ≤ y 0}⟩
    let net : ℝ → (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun θ x _ => θ + x 0 - 1
    let fSat : (Fin 1 → ℝ) → ℝ := fun y => y 0
    let xMid : Fin 2 → ℝ := ![0, 1 / 2]
    IsCompact X ∧
      TauCeti.IsConvexPolyhedron X ∧
      (∀ θ, IsAffineReal (fun x => fSat (net θ x))) ∧
      IsGlobalMinV (net 0) φ fSat xMid ∧
      fSat (net 0 xMid) < 0 ∧
      xMid ∉ Set.extremePoints ℝ X := by
  intro X φ net fSat xMid
  have h01 : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i ≤ (![1, 1] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  refine ⟨isCompact_hyperRectangle _ _, isConvexPolyhedron_hyperRectangle _ _,
    fun θ => ?_, ?_, ?_, ?_⟩
  · refine isAffineReal_iff.2 ⟨LinearMap.proj (R := ℝ) (0 : Fin 2), θ - 1, fun x => ?_⟩
    simp only [fSat, net, LinearMap.proj_apply]
    ring
  · rw [isGlobalMinV_iff]
    refine ⟨?_, fun z hz => ?_⟩
    · intro i _
      fin_cases i <;> norm_num [xMid]
    · have hz0 : 0 ≤ z 0 := (hz (0 : Fin 2) trivial).1
      change (0 : ℝ) + xMid 0 - 1 ≤ 0 + z 0 - 1
      simp only [xMid, Matrix.cons_val_zero]
      linarith
  · change (0 : ℝ) + xMid 0 - 1 < 0
    simp only [xMid, Matrix.cons_val_zero]
    norm_num
  · intro hext
    have hmem := hext
    change xMid ∈ Set.extremePoints ℝ (hyperRectangle ![0, 0] ![1, 1]) at hmem
    rw [extremePoints_hyperRectangle _ _ h01] at hmem
    have h1 := hmem (1 : Fin 2) trivial
    simp only [xMid, Matrix.cons_val_one, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h1
    norm_num at h1

/-- Counterexample for local vs. global minimisers of `CR_N` in the 1D ReLU non-termination
construction: under Algorithm 1's literal specification (`θ^{(N)}` a local minimiser of `CR_N`), on
`lemmaA1RepairProblem`, the iterates `θ = (0, -1, ...)`, `x = (0, 0, ...)` form a valid 2-step
terminating execution (`IsCgrTerminatingRun lemmaA1RepairProblem θ x 2`) with `θ 1 = -1 < 0`,
refuting the claim that every local minimiser `θ^{(N)}` of `CR_N` is positive (which holds for
global minimisers of `CR_N`, as proved in `lemmaA1_global_step_divergence`). -/
theorem erratum3_lemmaA1_local_min_terminating_counterexample :
    ∃ θ x, IsCgrTerminatingRun lemmaA1RepairProblem θ x 2 ∧ θ 1 < 0 :=
  ⟨fun k => if k = 0 then 0 else -1, fun _ _ => 0, lemmaA1_local_terminating_run, by norm_num⟩

/-- Counterexample for the printed ACAS Xu `φ_2` output set and satisfaction function
(`main.tex:2725, 2737`): because the printed disjunction and maximum range over `i ∈ Fin 5`
including `i = 0` (`y_0 ≤ y_0` and `y_0 - y_0 = 0`), `acasXuPhi2OutputSetPrinted = Set.univ`
and `0 ≤ specRepairAcasXuPhi2FSatPrinted y` for all `y : Fin 5 → ℝ`, whereas the vector
`![1, 0, 0, 0, 0]` (where Clear-of-Conflict `y_0 = 1` is strictly maximal) does not lie in the
intended output set `acasXuPhi2OutputSet`, refuting
`IsSatisfactionFunction acasXuPhi2Property specRepairAcasXuPhi2FSatPrinted`. -/
theorem erratum4_acasXu_printed_vacuous_counterexample :
    acasXuPhi2OutputSetPrinted = Set.univ ∧
      (∀ y : Fin 5 → ℝ, 0 ≤ specRepairAcasXuPhi2FSatPrinted y) ∧
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) ∉ acasXuPhi2OutputSet ∧
      ¬ IsSatisfactionFunction acasXuPhi2Property specRepairAcasXuPhi2FSatPrinted := by
  have huniv : acasXuPhi2OutputSetPrinted = Set.univ := by
    ext y
    simp only [acasXuPhi2OutputSetPrinted, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨0, le_rfl⟩
  have hnonneg : ∀ y : Fin 5 → ℝ, 0 ≤ specRepairAcasXuPhi2FSatPrinted y := by
    intro y
    rw [specRepairAcasXuPhi2FSatPrinted_def]
    have h0 := Finset.le_sup' (fun i : Fin 5 => y i - y 0) (Finset.mem_univ (0 : Fin 5))
    linarith
  have hnotmem : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) ∉ acasXuPhi2OutputSet := by
    rw [mem_acasXuPhi2OutputSet_iff]
    rintro ⟨i, hi0, hle⟩
    fin_cases i
    · exact hi0 rfl
    all_goals norm_num at hle
  refine ⟨huniv, hnonneg, hnotmem, fun hsat => ?_⟩
  exact hnotmem ((hsat ![1, 0, 0, 0, 0]).mpr (hnonneg ![1, 0, 0, 0, 0]))

/-- Counterexample for local vs. global minimisers of `CR_N` in Example 1 (`main.tex:1042-1073`,
`2068-2079`): under Algorithm 1's literal local-minimiser step on `example1RepairProblem`, the
iterates `θ = (2, 1, ...)`, `x = (0, 0, ...)` form a valid 2-step terminating execution with
`θ 1 = 1` (whereas all global-minimiser iterates satisfy `2 ≤ θ k` and diverge). -/
theorem example1_local_min_terminating_counterexample :
    ∃ θ x, IsCgrTerminatingRun example1RepairProblem θ x 2 ∧ θ 1 = 1 :=
  ⟨fun k => if k = 0 then 2 else 1, fun _ _ => 0, example1_local_terminating_run, by norm_num⟩

/-- Necessity of `(repairFeasibleSet R).Nonempty` in `lin_term_exists_terminating_run` and
`elem_monot_hyperrect_exists_terminating_run`: on `[0, 1]`, the infeasible constant repair problem
`net θ x = fun _ => -1`, `fSat y = y 0`, `J θ = θ ^ 2` satisfies all regularity, linearity,
element-wise monotonicity, and conditional `CR_k`-solvability hypotheses, yet admits no terminating
CGR execution. -/
theorem lin_term_infeasible_no_terminating_run :
    let φ : Property 1 1 := ⟨hyperRectangle ![0] ![1], {y | 0 ≤ y 0}⟩
    let R : RepairProblem ℝ 1 1 :=
      ⟨fun _ _ _ => -1, φ, fun y => y 0, fun θ => θ ^ 2⟩
    IsSatisfactionFunction R.property R.fSat ∧
      R.property.inputSet.Nonempty ∧
      IsCompact R.property.inputSet ∧
      TauCeti.IsConvexPolyhedron R.property.inputSet ∧
      (∀ θ', IsAffineReal (fun x => R.fSat (R.net θ' x))) ∧
      (∀ θ', ContinuousOn (fun x => R.fSat (R.net θ' x)) (hyperRectangle ![0] ![1])) ∧
      (∀ θ', IsElementwiseMonotoneOn (hyperRectangle ![0] ![1])
        (fun x => R.fSat (R.net θ' x))) ∧
      (∀ (k : ℕ) (xs : Fin k → (Fin 1 → ℝ)),
        (∀ i, xs i ∈ R.property.inputSet) → (crFeasibleSet R xs).Nonempty →
        ∃ θ₀, IsLocalMinCR R xs θ₀) ∧
      repairFeasibleSet R = ∅ ∧
      ¬ ∃ θ x nBar, IsCgrTerminatingRun R θ x nBar := by
  intro φ R
  have hx0 : (0 : Fin 1 → ℝ) ∈ R.property.inputSet := fun i _ => by fin_cases i; norm_num
  refine ⟨by exact fun _ => Iff.rfl, ⟨0, hx0⟩, isCompact_hyperRectangle _ _,
    isConvexPolyhedron_hyperRectangle _ _, fun _ => IsAffineReal.const (-1),
    fun _ => continuousOn_const,
    fun _ => isElementwiseMonotoneOn_iff.2 fun i _ _ => Or.inl (fun _ _ _ _ _ => le_rfl),
    ?_, ?_, ?_⟩
  · intro k xs _ hcr
    cases k with
    | zero =>
      refine ⟨0, IsGlobalMinCR.isLocalMinCR (isGlobalMinCR_iff.2 ?_)⟩
      refine ⟨by simp [crFeasibleSet_zero], fun θ' _ => ?_⟩
      change (0 : ℝ) ^ 2 ≤ θ' ^ 2
      nlinarith
    | succ m =>
      exfalso
      obtain ⟨θ', hθ'⟩ := hcr
      have h0 := mem_crFeasibleSet_iff.1 hθ' ⟨0, Nat.succ_pos m⟩
      change 0 ≤ (-1 : ℝ) at h0
      norm_num at h0
  · refine Set.eq_empty_iff_forall_notMem.2 fun θ hmem => ?_
    have h0 := mem_repairFeasibleSet_iff.1 hmem 0 hx0
    change 0 ≤ (-1 : ℝ) at h0
    norm_num at h0
  · rintro ⟨θ, x, nBar, hterm⟩
    have hlast := hterm.2.2.2
    change 0 ≤ (-1 : ℝ) at hlast
    norm_num at hlast

/-- Necessity of `CR_k`-minimiser existence in `lin_term_exists_terminating_run` and
`elem_monot_hyperrect_exists_terminating_run`: on `[0, 1]`, the feasible constant repair problem
`net θ x = fun _ => 1`, `fSat y = y 0`, `J θ = -θ` satisfies feasibility and all linearity and
element-wise monotonicity hypotheses, yet admits no `CR_0` local minimiser and hence no terminating
CGR execution. -/
theorem lin_term_no_cr_min_no_terminating_run :
    let φ : Property 1 1 := ⟨hyperRectangle ![0] ![1], {y | 0 ≤ y 0}⟩
    let R : RepairProblem ℝ 1 1 :=
      ⟨fun _ _ _ => 1, φ, fun y => y 0, fun θ => -θ⟩
    IsSatisfactionFunction R.property R.fSat ∧
      R.property.inputSet.Nonempty ∧
      IsCompact R.property.inputSet ∧
      TauCeti.IsConvexPolyhedron R.property.inputSet ∧
      (∀ θ', IsAffineReal (fun x => R.fSat (R.net θ' x))) ∧
      (∀ θ', ContinuousOn (fun x => R.fSat (R.net θ' x)) (hyperRectangle ![0] ![1])) ∧
      (∀ θ', IsElementwiseMonotoneOn (hyperRectangle ![0] ![1])
        (fun x => R.fSat (R.net θ' x))) ∧
      (repairFeasibleSet R).Nonempty ∧
      ¬ ∃ θ x nBar, IsCgrTerminatingRun R θ x nBar := by
  intro φ R
  refine ⟨by exact fun _ => Iff.rfl, ⟨0, fun i _ => by fin_cases i; norm_num⟩,
    isCompact_hyperRectangle _ _, isConvexPolyhedron_hyperRectangle _ _,
    fun _ => IsAffineReal.const 1, fun _ => continuousOn_const,
    fun _ => isElementwiseMonotoneOn_iff.2 fun i _ _ => Or.inl (fun _ _ _ _ _ => le_rfl),
    ?_, ?_⟩
  · refine ⟨0, mem_repairFeasibleSet_iff.2 fun x _ => ?_⟩
    change 0 ≤ (1 : ℝ)
    norm_num
  · rintro ⟨θ, x, nBar, hterm⟩
    have hloc := (hterm.2.1 0 hterm.1).1
    obtain ⟨_, hmin⟩ := isLocalMinCR_iff.1 hloc
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
    obtain ⟨ε, hε, hball⟩ := hmin
    have hdist : dist (θ 0 + ε / 2) (θ 0) < ε := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith
    have hle := hball hdist (by simp [crFeasibleSet_zero])
    change -(θ 0) ≤ -(θ 0 + ε / 2) at hle
    linarith

end Papers.arxiv_2301_11342
