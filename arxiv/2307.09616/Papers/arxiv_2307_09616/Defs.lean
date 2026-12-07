module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengminjie Chen, Donglei Du, Wenguo Yang,
   Dachuan Xu, Suixiang Gao, "Continuous Non-monotone DR-submodular Maximization with
   Down-closed Convex Constraint", arXiv:2307.09616 (v3), https://arxiv.org/abs/2307.09616.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.DRSubmodular
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Domain, Quadratic Objectives, and Preliminary DR-Submodular Theory

Core problem carriers, coordinate operations, smoothness and stationarity predicates, non-monotone
quadratic programming instances, and preliminary lemmas for `arXiv:2307.09616v3` (*Continuous
Non-monotone DR-submodular Maximization with Down-closed Convex Constraint*), proved under
standard Lean axioms.

## Main declarations

- **Feasible domains and coordinate operations**: `unitCube`, `reducedBox`, `coordRestrict`,
  `charVec`, `IsDownClosed`, `IsDownClosedConvexDomain`, `isDownClosedConvexDomain_unitCube`,
  `isDownClosedConvexDomain_linearPacking`.
- **Euclidean geometry and smoothness**: `gradVec`, `dotProduct_gradVec_eq_fderiv`,
  `toLp_gradVec_eq_gradient`, `euclidNormSq`, `domainDiamSq`, `IsLSmoothOn`,
  `isLSmoothOn_of_hasLipschitzGrad`.
- **Non-monotone quadratic programming**: `nqpObjective`, `differentiable_nqpObjective`,
  `gradVec_nqpObjective`, `isDRSubmodularOn_nqpObjective`.
- **Preliminary DR-submodular characterizations and inequalities**:
  `submodular_rn_iff`, `submodularOn_box_iff_offDiag_secondPartial_nonpos`,
  `drSubmodularOn_iff_gradVec_antitone`, `drSubmodularOn_iff_secondPartial_nonpos`,
  `drSubmodular_concaveOn_nonneg_dir`, `drSubmodular_sub_le_dotProduct_gradVec_of_le`,
  `drSubmodular_sub_le_dotProduct_gradVec_of_ge`, `drSubmodular_sup_ge_one_sub_mul`,
  `drSubmodular_inf_ge_mul`, `drSubmodular_bernoulli_vertex_le`,
  `drSubmodular_multilinear_box_le`, `drSubmodular_multilinear_box_le_of_nonneg`,
  `drSubmodular_sum_bernoulli_inf_charVec_le`, `drSubmodular_sum_bernoulli_sup_charVec_le`.
- **Stationary points and Hadamard inequalities**: `IsStationaryPoint`,
  `IsMaxOn.isStationaryPoint`, `stationary_two_mul_ge_sup_add_inf`,
  `stationary_two_mul_ge_hadamard`, `stationary_ge_weighted_sup_inf`,
  `stationary_ge_weighted_hadamard`.
- **Counterexamples for statement discrepancies**:
  `exists_counterexample_lemma5_neg_lower_bound`,
  `exists_counterexample_lemma7_outside_domain`,
  `exists_counterexample_lemma8_outside_domain`.

## Source correspondence

- `sample.tex`, Problem `\label{eq:main_prob}` (lines 111--115): `unitCube`, `IsDownClosed`,
  `IsDownClosedConvexDomain`, `reducedBox`, `coordRestrict`, `charVec`, `gradVec`,
  `euclidNormSq`, `domainDiamSq`, `IsLSmoothOn`.
- `sample.tex`, Section 1 & Table `\label{NQP}` (lines 164, 944--946): `nqpObjective`,
  `gradVec_nqpObjective`, `isDRSubmodularOn_nqpObjective`,
  `isDownClosedConvexDomain_linearPacking`.
- `sample.tex`, Section `\label{section 2}`:
  - Definition 1 & $C^2$ characterization (lines 182--192): `submodular_rn_iff`,
    `submodularOn_box_iff_offDiag_secondPartial_nonpos`.
  - Definition 2 & $C^1$/$C^2$ characterizations (lines 196--207):
    `drSubmodularOn_iff_gradVec_antitone`, `drSubmodularOn_iff_secondPartial_nonpos`.
  - Lemma `\label{lemma 3}` (lines 209--211): `drSubmodular_concaveOn_nonneg_dir`,
    `drSubmodular_sub_le_dotProduct_gradVec_of_le`,
    `drSubmodular_sub_le_dotProduct_gradVec_of_ge`.
  - Lemma `\label{lemma 4}` (lines 214--223): `drSubmodular_sup_ge_one_sub_mul`,
    `drSubmodular_inf_ge_mul`, `drSubmodular_sup_ge_one_sub_mul_unitCube`,
    `drSubmodular_inf_ge_mul_unitCube`.
  - Lemma `\label{lemma 5}`, Eq. (9) (`\label{concave}`, lines 224--241):
    `drSubmodular_bernoulli_vertex_le`, `drSubmodular_multilinear_box_le`,
    `drSubmodular_multilinear_box_le_of_nonneg`, `drSubmodular_sum_bernoulli_inf_charVec_le`,
    `drSubmodular_sum_bernoulli_sup_charVec_le`.
  - Definition `\label{definition 6}`, Eq. (10) (lines 244--249): `IsStationaryPoint`,
    `IsMaxOn.isStationaryPoint`.
  - Lemma `\label{lemma 7}`, Eq. (11) (`\label{eq:stat_ineq}`, lines 252--257):
    `stationary_two_mul_ge_sup_add_inf`, `stationary_two_mul_ge_hadamard`.
  - Lemma `\label{lemma 8}`, Eq. (12) (lines 259--264): `stationary_ge_weighted_sup_inf`,
    `stationary_ge_weighted_hadamard`.

## Formalization notes

Two edge-case refinements in Section 2 of `arXiv:2307.09616v3` (`sample.tex`) are documented
with counterexamples and paired with sharp formalized statements:
1. In Lemma 5 (`sample.tex`, Eq. (9), line 227), writing the box vertex via zero-padded
   coordinate restrictions `l_{Sᶜ} ⊔ u_S` agrees with `(fun i ↦ if i ∈ S then u i else l i)`
   when `0 ≤ l` (`drSubmodular_multilinear_box_le_of_nonneg`), whereas for negative lower bounds
   `l < 0` the join `l_{Sᶜ} ⊔ u_S` replaces negative `l i` by `0` outside `[l, u]` and can reverse
   the inequality (`exists_counterexample_lemma5_neg_lower_bound`); the coordinate-selection form
   `drSubmodular_multilinear_box_le` holds on every box `[l, u]` with `∀ i, l i < u i`.
2. In Lemmas 7 and 8 (`sample.tex`, Eqs. (11)--(12), lines 252--264), quantifying `y` over the
   ambient box `X` rather than the feasible set `P` can fail when `P` is a strict subset of `X`,
   since first-order stationarity `⟨∇F(x), y - x⟩ ≤ 0` holds only for `y ∈ P`
   (`exists_counterexample_lemma7_outside_domain`, `exists_counterexample_lemma8_outside_domain`);
   restricting to `y ∈ P` yields `stationary_two_mul_ge_sup_add_inf` and
   `stationary_ge_weighted_sup_inf`.
-/

public section

namespace Papers.arxiv_2307_09616

open scoped BigOperators RealInnerProductSpace

/-! ### Unit cube, reduced boxes, coordinate restrictions, and down-closed convex domains -/

/-- The `n`-dimensional unit hypercube `[0, 1]^n ⊆ ℝ^n`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) := Set.Icc 0 1

/-- Unfolding equation for `unitCube`. -/
theorem unitCube_def (n : ℕ) : unitCube n = Set.Icc 0 1 := by rfl

/-- Membership in `unitCube n` means `0 ≤ x` and `x ≤ 1`. -/
@[simp]
theorem mem_unitCube_iff {n : ℕ} {x : Fin n → ℝ} : x ∈ unitCube n ↔ 0 ≤ x ∧ x ≤ 1 := by rfl

/-- The origin belongs to `unitCube n`. -/
theorem zero_mem_unitCube {n : ℕ} : (0 : Fin n → ℝ) ∈ unitCube n := by
  exact ⟨le_rfl, zero_le_one⟩

/-- The all-ones vector belongs to `unitCube n`. -/
theorem one_mem_unitCube {n : ℕ} : (1 : Fin n → ℝ) ∈ unitCube n := by
  exact ⟨zero_le_one, le_rfl⟩

/-- `unitCube n` is nonempty. -/
theorem nonempty_unitCube {n : ℕ} : (unitCube n).Nonempty := ⟨0, zero_mem_unitCube⟩

private lemma convex_Icc_pi {n : ℕ} (a b : Fin n → ℝ) : Convex ℝ (Set.Icc a b) := by
  intro x hx y hy u v hu hv huv
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · calc
      a i = (u + v) * a i := by rw [huv, one_mul]
      _ ≤ u * x i + v * y i := by nlinarith [hx.1 i, hy.1 i]
  · calc
      u * x i + v * y i ≤ (u + v) * b i := by nlinarith [hx.2 i, hy.2 i]
      _ = b i := by rw [huv, one_mul]

private lemma isCompact_Icc_pi {n : ℕ} (a b : Fin n → ℝ) : IsCompact (Set.Icc a b) := by
  have heq : Set.Icc a b = Set.univ.pi fun i ↦ Set.Icc (a i) (b i) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_univ_pi, Pi.le_def]
    exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `unitCube n` is convex over `ℝ`. -/
theorem convex_unitCube {n : ℕ} : Convex ℝ (unitCube n) := by exact convex_Icc_pi 0 1

/-- `unitCube n` is compact in `Fin n → ℝ`. -/
theorem isCompact_unitCube {n : ℕ} : IsCompact (unitCube n) := by exact isCompact_Icc_pi 0 1

/-- The reduced coordinate box `[0, m]^n ⊆ ℝ^n`. -/
def reducedBox (n : ℕ) (m : ℝ) : Set (Fin n → ℝ) := Set.Icc 0 (fun _ ↦ m)

/-- Unfolding equation for `reducedBox`. -/
theorem reducedBox_def (n : ℕ) (m : ℝ) : reducedBox n m = Set.Icc 0 (fun _ ↦ m) := by rfl

/-- Membership in `reducedBox n m` means `0 ≤ x` and `∀ i, x i ≤ m`. -/
@[simp]
theorem mem_reducedBox_iff {n : ℕ} {m : ℝ} {x : Fin n → ℝ} :
    x ∈ reducedBox n m ↔ 0 ≤ x ∧ ∀ i, x i ≤ m := by rfl

/-- For `0 ≤ m`, the origin belongs to `reducedBox n m`. -/
theorem zero_mem_reducedBox {n : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    (0 : Fin n → ℝ) ∈ reducedBox n m := by
  exact ⟨le_rfl, fun _ ↦ hm⟩

/-- `reducedBox n m` is convex over `ℝ`. -/
theorem convex_reducedBox {n : ℕ} {m : ℝ} : Convex ℝ (reducedBox n m) := by
  exact convex_Icc_pi 0 (fun _ ↦ m)

/-- `reducedBox n m` is compact in `Fin n → ℝ`. -/
theorem isCompact_reducedBox {n : ℕ} {m : ℝ} : IsCompact (reducedBox n m) := by
  exact isCompact_Icc_pi 0 (fun _ ↦ m)

/-- For `m ≤ 1`, `reducedBox n m` is contained in `unitCube n`. -/
theorem reducedBox_subset_unitCube {n : ℕ} {m : ℝ} (hm : m ≤ 1) :
    reducedBox n m ⊆ unitCube n := by
  exact fun _ hx ↦ ⟨hx.1, fun i ↦ (hx.2 i).trans hm⟩

/-- Coordinate restriction `x_A` keeping entries on `A` and zeroing entries outside `A`. -/
def coordRestrict {n : ℕ} (A : Finset (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ A then x i else 0

/-- Unfolding equation for `coordRestrict`. -/
theorem coordRestrict_def {n : ℕ} (A : Finset (Fin n)) (x : Fin n → ℝ) :
    coordRestrict A x = fun i ↦ if i ∈ A then x i else 0 := by rfl

/-- Coordinate evaluation of `coordRestrict`. -/
@[simp]
theorem coordRestrict_apply {n : ℕ} (A : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    coordRestrict A x i = if i ∈ A then x i else 0 := by rfl

/-- Restricting the zero vector to any coordinate set `A` yields `0`. -/
@[simp]
theorem coordRestrict_zero {n : ℕ} (A : Finset (Fin n)) :
    coordRestrict A (0 : Fin n → ℝ) = 0 := by ext i; simp

/-- Restricting any vector to the empty coordinate set yields `0`. -/
@[simp]
theorem coordRestrict_empty {n : ℕ} (x : Fin n → ℝ) :
    coordRestrict (∅ : Finset (Fin n)) x = 0 := by ext i; simp

/-- Restricting a vector to `Finset.univ` leaves it unchanged. -/
@[simp]
theorem coordRestrict_univ {n : ℕ} (x : Fin n → ℝ) :
    coordRestrict Finset.univ x = x := by ext i; simp

/-- Coordinate restriction preserves nonnegativity. -/
theorem coordRestrict_nonneg {n : ℕ} (A : Finset (Fin n)) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    0 ≤ coordRestrict A x := fun i ↦ by
  simp only [coordRestrict_apply]
  split_ifs
  · exact hx i
  · exact le_rfl

/-- For `0 ≤ x`, `coordRestrict A x ≤ x` coordinatewise. -/
theorem coordRestrict_le_self {n : ℕ} (A : Finset (Fin n)) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    coordRestrict A x ≤ x := fun i ↦ by
  simp only [coordRestrict_apply]
  split_ifs
  · exact le_rfl
  · exact hx i

/-- Coordinate restriction maps `unitCube n` into `unitCube n`. -/
theorem coordRestrict_mem_unitCube {n : ℕ} (A : Finset (Fin n)) {x : Fin n → ℝ}
    (hx : x ∈ unitCube n) : coordRestrict A x ∈ unitCube n := by
  exact ⟨coordRestrict_nonneg A hx.1, (coordRestrict_le_self A hx.1).trans hx.2⟩

/-- Complementary coordinate restrictions sum to the original vector. -/
theorem coordRestrict_add_compl {n : ℕ} (A : Finset (Fin n)) (x : Fin n → ℝ) :
    coordRestrict A x + coordRestrict Aᶜ x = x := by
  ext i
  by_cases hi : i ∈ A <;> simp [hi]

/-- For `0 ≤ x`, complementary coordinate restrictions have meet `0`. -/
theorem coordRestrict_inf_compl_of_nonneg {n : ℕ} (A : Finset (Fin n)) {x : Fin n → ℝ}
    (hx : 0 ≤ x) : coordRestrict A x ⊓ coordRestrict Aᶜ x = 0 := by
  ext i
  by_cases hi : i ∈ A <;> simpa [hi] using hx i

/-- For `0 ≤ x`, complementary coordinate restrictions have join `x`. -/
theorem coordRestrict_sup_compl_of_nonneg {n : ℕ} (A : Finset (Fin n)) {x : Fin n → ℝ}
    (hx : 0 ≤ x) : coordRestrict A x ⊔ coordRestrict Aᶜ x = x := by
  ext i
  by_cases hi : i ∈ A <;> simpa [hi] using hx i

/-- Characteristic vector `1_A ∈ {0, 1}^n` of a subset `A ⊆ Fin n`. -/
def charVec {n : ℕ} (A : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ A then 1 else 0

/-- Unfolding equation for `charVec`. -/
theorem charVec_def {n : ℕ} (A : Finset (Fin n)) :
    charVec A = fun i ↦ if i ∈ A then 1 else 0 := by rfl

/-- Coordinate evaluation of `charVec`. -/
@[simp]
theorem charVec_apply {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    charVec A i = if i ∈ A then 1 else 0 := by rfl

/-- The characteristic vector of `∅` is `0`. -/
@[simp]
theorem charVec_empty {n : ℕ} : charVec (∅ : Finset (Fin n)) = 0 := by ext i; simp

/-- The characteristic vector of `Finset.univ` is `1`. -/
@[simp]
theorem charVec_univ {n : ℕ} : charVec (Finset.univ : Finset (Fin n)) = 1 := by ext i; simp

/-- Every characteristic vector lies in `unitCube n`. -/
theorem charVec_mem_unitCube {n : ℕ} (A : Finset (Fin n)) : charVec A ∈ unitCube n := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (simp only [charVec_apply]; split_ifs <;> norm_num)

/-- Join of `charVec A` and `charVec Aᶜ` is `1`. -/
theorem charVec_sup_compl {n : ℕ} (A : Finset (Fin n)) : charVec A ⊔ charVec Aᶜ = 1 := by
  ext i; by_cases hi : i ∈ A <;> simp [hi]

/-- Meet of `charVec A` and `charVec Aᶜ` is `0`. -/
theorem charVec_inf_compl {n : ℕ} (A : Finset (Fin n)) : charVec A ⊓ charVec Aᶜ = 0 := by
  ext i; by_cases hi : i ∈ A <;> simp [hi]

/-- Sum of `charVec A` and `charVec Aᶜ` is `1`. -/
theorem charVec_add_compl {n : ℕ} (A : Finset (Fin n)) : charVec A + charVec Aᶜ = 1 := by
  ext i; by_cases hi : i ∈ A <;> simp [hi]

/-- For `x ∈ unitCube n`, meeting `x` with `charVec A` coincides with `coordRestrict A x`. -/
theorem inf_charVec_eq_coordRestrict {n : ℕ} (A : Finset (Fin n)) {x : Fin n → ℝ}
    (hx : x ∈ unitCube n) : x ⊓ charVec A = coordRestrict A x := by
  ext i
  by_cases hi : i ∈ A
  · have h1 : x i ≤ 1 := hx.2 i
    simpa [hi] using h1
  · have h0 : 0 ≤ x i := hx.1 i
    simpa [hi] using h0

/-- A subset `P ⊆ [0, 1]^n` is down-closed if `0 ≤ x ≤ y` and `y ∈ P` imply `x ∈ P`. -/
def IsDownClosed {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  P ⊆ unitCube n ∧ ∀ ⦃x y : Fin n → ℝ⦄, 0 ≤ x → x ≤ y → y ∈ P → x ∈ P

/-- Unfolding equation for `IsDownClosed`. -/
theorem isDownClosed_def {n : ℕ} (P : Set (Fin n → ℝ)) :
    IsDownClosed P =
      (P ⊆ unitCube n ∧ ∀ ⦃x y : Fin n → ℝ⦄, 0 ≤ x → x ≤ y → y ∈ P → x ∈ P) := by rfl

/-- Characterization of `IsDownClosed`. -/
@[simp]
theorem isDownClosed_iff {n : ℕ} {P : Set (Fin n → ℝ)} :
    IsDownClosed P ↔
      P ⊆ unitCube n ∧ ∀ ⦃x y : Fin n → ℝ⦄, 0 ≤ x → x ≤ y → y ∈ P → x ∈ P := by rfl

/-- Every down-closed set is contained in `unitCube n`. -/
theorem IsDownClosed.subset_unitCube {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P) :
    P ⊆ unitCube n := by exact hP.1

/-- Every point of a down-closed set is coordinatewise nonnegative. -/
theorem IsDownClosed.nonneg_of_mem {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {x : Fin n → ℝ} (hx : x ∈ P) : 0 ≤ x := by exact (hP.1 hx).1

/-- Every point of a down-closed set is coordinatewise bounded above by `1`. -/
theorem IsDownClosed.le_one_of_mem {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {x : Fin n → ℝ} (hx : x ∈ P) : x ≤ 1 := by exact (hP.1 hx).2

/-- Downward closure under `0 ≤ x ≤ y` with `y ∈ P`. -/
theorem IsDownClosed.mem_of_le {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {x y : Fin n → ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ∈ P) : x ∈ P := by
  exact hP.2 hx0 hxy hy

/-- Every nonempty down-closed set contains `0`. -/
theorem IsDownClosed.zero_mem {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    (hne : P.Nonempty) : (0 : Fin n → ℝ) ∈ P := by
  obtain ⟨y, hy⟩ := hne
  exact hP.mem_of_le le_rfl (hP.nonneg_of_mem hy) hy

/-- Meeting `x ∈ P` on the right with any nonnegative vector `0 ≤ y` stays in `P`. -/
theorem IsDownClosed.inf_mem_left {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {x y : Fin n → ℝ} (hx : x ∈ P) (hy0 : 0 ≤ y) : x ⊓ y ∈ P :=
  hP.mem_of_le (le_inf (hP.nonneg_of_mem hx) hy0) inf_le_left hx

/-- Meeting any nonnegative vector `0 ≤ x` on the left with `y ∈ P` stays in `P`. -/
theorem IsDownClosed.inf_mem_right {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {x y : Fin n → ℝ} (hx0 : 0 ≤ x) (hy : y ∈ P) : x ⊓ y ∈ P :=
  hP.mem_of_le (le_inf hx0 (hP.nonneg_of_mem hy)) inf_le_right hy

/-- Down-closed sets are closed under coordinate restriction `coordRestrict A`. -/
theorem IsDownClosed.coordRestrict_mem {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    (A : Finset (Fin n)) {x : Fin n → ℝ} (hx : x ∈ P) : coordRestrict A x ∈ P :=
  hP.mem_of_le (coordRestrict_nonneg A (hP.nonneg_of_mem hx))
    (coordRestrict_le_self A (hP.nonneg_of_mem hx)) hx

/-- Down-closed sets are closed under Hadamard multiplication by vectors in `unitCube n`. -/
theorem IsDownClosed.mul_mem_of_mem_unitCube {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosed P) {y z : Fin n → ℝ} (hy : y ∈ P) (hz : z ∈ unitCube n) :
    y * z ∈ P := by
  have hy0 := hP.nonneg_of_mem hy
  refine hP.mem_of_le (fun i ↦ mul_nonneg (hy0 i) (hz.1 i)) (fun i ↦ ?_) hy
  have hz1 : z i ≤ 1 := hz.2 i
  simpa only [Pi.mul_apply, mul_one] using mul_le_mul_of_nonneg_left hz1 (hy0 i)

/-- For `m ≤ 1`, `reducedBox n m` is down-closed in `unitCube n`. -/
theorem isDownClosed_reducedBox {n : ℕ} {m : ℝ} (hm : m ≤ 1) :
    IsDownClosed (reducedBox n m) := by
  exact ⟨reducedBox_subset_unitCube hm,
    fun _ _ hx0 hxy hy ↦ ⟨hx0, fun i ↦ (hxy i).trans (hy.2 i)⟩⟩

/-- Intersecting a down-closed set `P` with `reducedBox n m` preserves down-closedness. -/
theorem IsDownClosed.inter_reducedBox {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    (m : ℝ) : IsDownClosed (P ∩ reducedBox n m) := by
  exact ⟨Set.inter_subset_left.trans hP.subset_unitCube, fun _ _ hx0 hxy hy ↦
    ⟨hP.mem_of_le hx0 hxy hy.1, hx0, fun i ↦ (hxy i).trans (hy.2.2 i)⟩⟩

/-- A down-closed convex constraint domain `P ⊆ [0, 1]^n`: nonempty, compact, convex, and
down-closed. -/
def IsDownClosedConvexDomain {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  P.Nonempty ∧ IsCompact P ∧ Convex ℝ P ∧ IsDownClosed P

/-- Unfolding equation for `IsDownClosedConvexDomain`. -/
theorem isDownClosedConvexDomain_def {n : ℕ} (P : Set (Fin n → ℝ)) :
    IsDownClosedConvexDomain P =
      (P.Nonempty ∧ IsCompact P ∧ Convex ℝ P ∧ IsDownClosed P) := by rfl

/-- Characterization of `IsDownClosedConvexDomain`. -/
@[simp]
theorem isDownClosedConvexDomain_iff {n : ℕ} {P : Set (Fin n → ℝ)} :
    IsDownClosedConvexDomain P ↔
      P.Nonempty ∧ IsCompact P ∧ Convex ℝ P ∧ IsDownClosed P := by rfl

/-- Extract nonemptiness from `IsDownClosedConvexDomain`. -/
theorem IsDownClosedConvexDomain.nonempty {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) : P.Nonempty := by exact hP.1

/-- Extract compactness from `IsDownClosedConvexDomain`. -/
theorem IsDownClosedConvexDomain.isCompact {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) : IsCompact P := by exact hP.2.1

/-- Extract convexity from `IsDownClosedConvexDomain`. -/
theorem IsDownClosedConvexDomain.convex {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) : Convex ℝ P := by exact hP.2.2.1

/-- Extract down-closedness from `IsDownClosedConvexDomain`. -/
theorem IsDownClosedConvexDomain.isDownClosed {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) : IsDownClosed P := by exact hP.2.2.2

/-- Every `IsDownClosedConvexDomain` contains the origin `0`. -/
theorem IsDownClosedConvexDomain.zero_mem {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) : (0 : Fin n → ℝ) ∈ P :=
  hP.isDownClosed.zero_mem hP.nonempty

/-- For `m ∈ [0, 1]`, `reducedBox n m` is a down-closed convex domain. -/
theorem isDownClosedConvexDomain_reducedBox {n : ℕ} {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    IsDownClosedConvexDomain (reducedBox n m) := by
  exact ⟨⟨0, zero_mem_reducedBox hm.1⟩, isCompact_reducedBox, convex_reducedBox,
    isDownClosed_reducedBox hm.2⟩

/-- Intersecting a down-closed convex domain `P` with `reducedBox n m` (`0 ≤ m`) yields a
down-closed convex domain. -/
theorem IsDownClosedConvexDomain.inter_reducedBox {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {m : ℝ} (hm : 0 ≤ m) :
    IsDownClosedConvexDomain (P ∩ reducedBox n m) := by
  exact ⟨⟨0, hP.zero_mem, zero_mem_reducedBox hm⟩,
    hP.isCompact.inter_right isCompact_reducedBox.isClosed,
    hP.convex.inter convex_reducedBox,
    hP.isDownClosed.inter_reducedBox m⟩

/-- The unit hypercube `unitCube n` is a down-closed convex domain. -/
theorem isDownClosedConvexDomain_unitCube (n : ℕ) :
    IsDownClosedConvexDomain (unitCube n) := by
  exact ⟨nonempty_unitCube, isCompact_unitCube, convex_unitCube,
    subset_rfl, fun _ _ hx0 hxy hy ↦ ⟨hx0, hxy.trans hy.2⟩⟩

/-- Every linear packing polytope `{x ∈ [0, 1]^n | A x ≤ b}` with `A ≥ 0` and `b ≥ 0` is a
down-closed convex domain. -/
theorem isDownClosedConvexDomain_linearPacking {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 ≤ b i) :
    IsDownClosedConvexDomain {x ∈ unitCube n | A.mulVec x ≤ b} := by
  have hzero : (0 : Fin n → ℝ) ∈ {x ∈ unitCube n | A.mulVec x ≤ b} :=
    ⟨zero_mem_unitCube, fun i ↦ by simpa [Matrix.mulVec] using hb i⟩
  have hclosed : IsClosed {x : Fin n → ℝ | A.mulVec x ≤ b} := by
    have hcont : Continuous fun x : Fin n → ℝ ↦ A.mulVec x :=
      continuous_pi fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact isClosed_Iic.preimage hcont
  have hconv : Convex ℝ {x ∈ unitCube n | A.mulVec x ≤ b} := by
    intro x hx y hy u v hu hv huv
    refine ⟨convex_unitCube hx.1 hy.1 hu hv huv, fun i ↦ ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      u * A.mulVec x i + v * A.mulVec y i ≤ u * b i + v * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) hu)
          (mul_le_mul_of_nonneg_left (hy.2 i) hv)
      _ = (u + v) * b i := by ring
      _ = b i := by rw [huv, one_mul]
  have hdown : IsDownClosed {x ∈ unitCube n | A.mulVec x ≤ b} := by
    refine ⟨fun _ hx ↦ hx.1, fun x y hx0 hxy hy ↦ ⟨⟨hx0, hxy.trans hy.1.2⟩, fun i ↦ ?_⟩⟩
    calc
      A.mulVec x i = ∑ j, A i j * x j := rfl
      _ ≤ ∑ j, A i j * y j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hA i j)
      _ ≤ b i := hy.2 i
  exact ⟨⟨0, hzero⟩, isCompact_unitCube.inter_right hclosed, hconv, hdown⟩

/-! ### Coordinate gradient, Euclidean norm squared, diameter squared, and `L`-smoothness -/

/-- Coordinate gradient vector `∇F(x) ∈ ℝ^n` whose `i`-th entry is the partial derivative
`fderiv ℝ F x (Pi.single i 1)`. -/
noncomputable def gradVec {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ fderiv ℝ F x (Pi.single i 1)

/-- Unfolding equation for `gradVec`. -/
theorem gradVec_def {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    gradVec F x = fun i ↦ fderiv ℝ F x (Pi.single i 1) := by rfl

/-- Coordinate evaluation of `gradVec`. -/
@[simp]
theorem gradVec_apply {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    gradVec F x i = fderiv ℝ F x (Pi.single i 1) := by rfl

/-- The Euclidean dot product with `gradVec F x` equals the Fréchet derivative `fderiv ℝ F x`. -/
theorem dotProduct_gradVec_eq_fderiv {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    dotProduct (gradVec F x) v = fderiv ℝ F x v := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp only [dotProduct, gradVec_apply, map_smul, smul_eq_mul, mul_comm]

/-- `WithLp.toLp 2 (gradVec F x)` coincides with the Hilbert-space `gradient` of
`F ∘ WithLp.ofLp` on `EuclideanSpace ℝ (Fin n)`. -/
theorem toLp_gradVec_eq_gradient {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    WithLp.toLp 2 (gradVec F x) = gradient (F ∘ WithLp.ofLp) (WithLp.toLp 2 x) := by
  let iso : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  refine ext_inner_left ℝ fun v ↦ ?_
  have hlhs : ⟪v, WithLp.toLp 2 (gradVec F x)⟫ = fderiv ℝ F x v.ofLp := by
    rw [← WithLp.toLp_ofLp 2 v, EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial]
    exact dotProduct_gradVec_eq_fderiv F x v.ofLp
  have hrhs : ⟪v, gradient (F ∘ WithLp.ofLp) (WithLp.toLp 2 x)⟫ = fderiv ℝ F x v.ofLp := by
    rw [real_inner_comm, inner_gradient_left]
    change fderiv ℝ (F ∘ iso) (WithLp.toLp 2 x) v = fderiv ℝ F x v.ofLp
    rw [iso.comp_right_fderiv]
    rfl
  exact hlhs.trans hrhs.symm

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, (x i)²` on `Fin n → ℝ`. -/
noncomputable def euclidNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖ ^ 2

/-- Unfolding equation for `euclidNormSq`. -/
theorem euclidNormSq_def {n : ℕ} (x : Fin n → ℝ) :
    euclidNormSq x = ‖WithLp.toLp 2 x‖ ^ 2 := by rfl

/-- `euclidNormSq x` equals the sum of squared coordinates `∑ i, (x i) ^ 2`. -/
@[simp]
theorem euclidNormSq_eq_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    euclidNormSq x = ∑ i, (x i) ^ 2 := by
  exact EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)

/-- `euclidNormSq` is nonnegative everywhere. -/
theorem euclidNormSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ euclidNormSq x := by
  exact sq_nonneg _

/-- `euclidNormSq` vanishes at `0`. -/
theorem euclidNormSq_zero {n : ℕ} : euclidNormSq (0 : Fin n → ℝ) = 0 := by simp

/-- Squared Euclidean diameter `sup_{x, y ∈ P} ‖x - y‖₂²` of a domain `P ⊆ ℝ^n`. -/
noncomputable def domainDiamSq {n : ℕ} (P : Set (Fin n → ℝ)) : ℝ :=
  sSup ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ euclidNormSq (p.1 - p.2)) '' (P ×ˢ P))

/-- Unfolding equation for `domainDiamSq`. -/
theorem domainDiamSq_def {n : ℕ} (P : Set (Fin n → ℝ)) :
    domainDiamSq P =
      sSup ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ euclidNormSq (p.1 - p.2)) '' (P ×ˢ P)) := by
  rfl

/-- For any nonempty set `P`, `domainDiamSq P` is nonnegative. -/
theorem domainDiamSq_nonneg {n : ℕ} {P : Set (Fin n → ℝ)} (hne : P.Nonempty) :
    0 ≤ domainDiamSq P := by
  rw [domainDiamSq_def]
  set S : Set ℝ := (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ euclidNormSq (p.1 - p.2)) '' (P ×ˢ P)
  by_cases hbdd : BddAbove S
  · obtain ⟨x, hx⟩ := hne
    exact le_csSup hbdd ⟨(x, x), ⟨hx, hx⟩, by simp⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- On a compact set `P`, every pairwise squared Euclidean distance `euclidNormSq (x - y)` for
`x, y ∈ P` is bounded above by `domainDiamSq P`. -/
theorem euclidNormSq_sub_le_domainDiamSq {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsCompact P)
    {x y : Fin n → ℝ} (hx : x ∈ P) (hy : y ∈ P) :
    euclidNormSq (x - y) ≤ domainDiamSq P := by
  rw [domainDiamSq_def]
  have hcont : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ euclidNormSq (p.1 - p.2) := by
    simp only [euclidNormSq_eq_sum_sq]
    fun_prop
  exact le_csSup (((hP.prod hP).image hcont).bddAbove) ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- On a down-closed convex domain `P`, every `v ∈ P` satisfies `euclidNormSq v ≤ domainDiamSq P`
because `0 ∈ P`. -/
theorem euclidNormSq_le_domainDiamSq {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {v : Fin n → ℝ} (hv : v ∈ P) :
    euclidNormSq v ≤ domainDiamSq P := by
  simpa only [sub_zero] using euclidNormSq_sub_le_domainDiamSq hP.isCompact hv hP.zero_mem

/-- Lower quadratic `L`-smoothness on `X ⊆ ℝ^n` for maximization: `0 ≤ L`, `F` is differentiable at
every `x ∈ X`, and `F x + ⟨∇F(x), y - x⟩ - (L / 2) ‖y - x‖₂² ≤ F y` for all `x, y ∈ X`. -/
def IsLSmoothOn {n : ℕ} (L : ℝ) (X : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) : Prop :=
  0 ≤ L ∧ (∀ x ∈ X, DifferentiableAt ℝ F x) ∧
    ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X →
      F x + dotProduct (gradVec F x) (y - x) - L / 2 * euclidNormSq (y - x) ≤ F y

/-- Unfolding equation for `IsLSmoothOn`. -/
theorem isLSmoothOn_def {n : ℕ} (L : ℝ) (X : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) :
    IsLSmoothOn L X F =
      (0 ≤ L ∧ (∀ x ∈ X, DifferentiableAt ℝ F x) ∧
        ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X →
          F x + dotProduct (gradVec F x) (y - x) - L / 2 * euclidNormSq (y - x) ≤ F y) := by
  rfl

/-- Characterization of `IsLSmoothOn`. -/
@[simp]
theorem isLSmoothOn_iff {n : ℕ} {L : ℝ} {X : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ} :
    IsLSmoothOn L X F ↔
      0 ≤ L ∧ (∀ x ∈ X, DifferentiableAt ℝ F x) ∧
        ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X →
          F x + dotProduct (gradVec F x) (y - x) - L / 2 * euclidNormSq (y - x) ≤ F y := by
  rfl

/-- Smoothness parameter `L` is nonnegative. -/
theorem IsLSmoothOn.nonneg {n : ℕ} {L : ℝ} {X : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (h : IsLSmoothOn L X F) : 0 ≤ L := by exact h.1

/-- Pointwise differentiability of `F` on `X` from `IsLSmoothOn`. -/
theorem IsLSmoothOn.differentiableAt {n : ℕ} {L : ℝ} {X : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (h : IsLSmoothOn L X F) {x : Fin n → ℝ} (hx : x ∈ X) : DifferentiableAt ℝ F x := by
  exact h.2.1 x hx

/-- Continuity of `F` on `X` from `IsLSmoothOn`. -/
theorem IsLSmoothOn.continuousOn {n : ℕ} {L : ℝ} {X : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (h : IsLSmoothOn L X F) : ContinuousOn F X :=
  fun _ hx ↦ (h.differentiableAt hx).continuousAt.continuousWithinAt

/-- Quadratic ascent lower bound for `IsLSmoothOn`. -/
theorem IsLSmoothOn.quad_lower_bound {n : ℕ} {L : ℝ} {X : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} (h : IsLSmoothOn L X F) {x y : Fin n → ℝ} (hx : x ∈ X)
    (hy : y ∈ X) :
    F x + dotProduct (gradVec F x) (y - x) - L / 2 * euclidNormSq (y - x) ≤ F y := by
  exact h.2.2 hx hy

/-- Bridge from coordinate-free `TauCeti.HasLipschitzGrad` on `EuclideanSpace ℝ (Fin n)` to
`IsLSmoothOn` on any subset `X ⊆ (Fin n → ℝ)`. -/
theorem isLSmoothOn_of_hasLipschitzGrad {n : ℕ} {L : ℝ} {F : (Fin n → ℝ) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : TauCeti.HasLipschitzGrad L (F ∘ WithLp.ofLp) g) (X : Set (Fin n → ℝ)) :
    IsLSmoothOn L X F := by
  let iso : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  refine ⟨h.nonneg, fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
  · have hd : DifferentiableAt ℝ (F ∘ iso) (WithLp.toLp 2 x) :=
      (h.hasFDerivAt (WithLp.toLp 2 x)).differentiableAt
    exact iso.comp_right_differentiableAt_iff.mp hd
  · have hfd := (h.hasFDerivAt (WithLp.toLp 2 x)).fderiv
    have hinner : ⟪g (WithLp.toLp 2 x), WithLp.toLp 2 (y - x)⟫ =
        dotProduct (gradVec F x) (y - x) := by
      have h1 : (innerSL ℝ (g (WithLp.toLp 2 x))) (WithLp.toLp 2 (y - x)) =
          fderiv ℝ (F ∘ iso) (WithLp.toLp 2 x) (WithLp.toLp 2 (y - x)) := by
        rw [← hfd]; rfl
      rw [innerSL_apply_apply] at h1
      rw [h1, iso.comp_right_fderiv]
      exact (dotProduct_gradVec_eq_fderiv F x (y - x)).symm
    have hsand := (abs_le.mp (h.abs_sub_sub_inner_le (WithLp.toLp 2 x) (WithLp.toLp 2 y))).1
    simp only [Function.comp_apply, ← WithLp.toLp_sub, hinner, ← euclidNormSq_def] at hsand
    linarith

/-! ### Non-monotone quadratic programming objective -/

/-- Non-monotone quadratic programming objective `F(x) = (1 / 2) xᵀ H x + hᵀ x + c`. -/
noncomputable def nqpObjective {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (c : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct x (H.mulVec x) + dotProduct h x + c

/-- Unfolding equation for `nqpObjective`. -/
theorem nqpObjective_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (c : ℝ) :
    nqpObjective H h c =
      fun x ↦ (1 / 2 : ℝ) * dotProduct x (H.mulVec x) + dotProduct h x + c := by rfl

/-- Evaluation formula for `nqpObjective`. -/
@[simp]
theorem nqpObjective_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (c : ℝ)
    (x : Fin n → ℝ) :
    nqpObjective H h c x = (1 / 2 : ℝ) * dotProduct x (H.mulVec x) + dotProduct h x + c := by
  rfl

/-- `nqpObjective H h c` is globally differentiable over `ℝ`. -/
theorem differentiable_nqpObjective {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (c : ℝ) : Differentiable ℝ (nqpObjective H h c) := by
  have heq : nqpObjective H h c = fun x : Fin n → ℝ ↦
      (1 / 2 : ℝ) * (∑ i, x i * ∑ j, H i j * x j) + (∑ i, h i * x i) + c := by
    ext x
    simp [nqpObjective_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  fun_prop

private lemma hasDerivAt_comp_line {n : ℕ} {F : (Fin n → ℝ) → ℝ} {x v : Fin n → ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ F (x + t • v)) :
    HasDerivAt (fun s : ℝ ↦ F (x + s • v)) (fderiv ℝ F (x + t • v) v) t := by
  have hlin : HasFDerivAt (fun s : ℝ ↦ x + s • v)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) t :=
    ((hasFDerivAt_id t).smul_const v).const_add x
  have hcomp := (hd.hasFDerivAt.comp t hlin).hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using hcomp

/-- When `H` is symmetric, the gradient of `nqpObjective H h c` at `x` is `H.mulVec x + h`. -/
theorem gradVec_nqpObjective {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (h : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    gradVec (nqpObjective H h c) x = H.mulVec x + h := by
  ext i
  let v : Fin n → ℝ := Pi.single i 1
  have hd0 : HasDerivAt (fun s : ℝ ↦ nqpObjective H h c (x + s • v))
      (fderiv ℝ (nqpObjective H h c) x v) 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_comp_line (x := x) (v := v) (t := 0)
        (by simpa using (differentiable_nqpObjective H h c).differentiableAt)
  have hsymm : dotProduct x (H.mulVec v) = dotProduct v (H.mulVec x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]
  have hpoly : (fun s : ℝ ↦ nqpObjective H h c (x + s • v)) =
      fun s : ℝ ↦ (nqpObjective H h c x + s * (H.mulVec x i + h i)) +
        (s * s) * ((1 / 2 : ℝ) * dotProduct v (H.mulVec v)) := by
    ext s
    have hv_hx : dotProduct v (H.mulVec x) = H.mulVec x i := by simp [v]
    have hh_v : dotProduct h v = h i := by simp [v]
    simp only [nqpObjective_apply, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm, hv_hx, hh_v]
    ring
  have hd1 : HasDerivAt (fun s : ℝ ↦ nqpObjective H h c (x + s • v))
      (H.mulVec x i + h i) 0 := by
    rw [hpoly]
    have hp1 : HasDerivAt (fun s : ℝ ↦ nqpObjective H h c x + s * (H.mulVec x i + h i))
        (H.mulVec x i + h i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H.mulVec x i + h i)).const_add
        (nqpObjective H h c x)
    have hp2 : HasDerivAt
        (fun s : ℝ ↦ (s * s) * ((1 / 2 : ℝ) * dotProduct v (H.mulVec v))) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))).mul_const
        ((1 / 2 : ℝ) * dotProduct v (H.mulVec v)))
    simpa using hp1.fun_add hp2
  exact hd0.unique hd1

/-- Whenever all entries of `H` are nonpositive (`∀ i j, H i j ≤ 0`), `nqpObjective H h c` is
continuous DR-submodular on every subset `X ⊆ (Fin n → ℝ)`. -/
theorem isDRSubmodularOn_nqpObjective {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : ∀ i j, H i j ≤ 0) (h : Fin n → ℝ) (c : ℝ) (X : Set (Fin n → ℝ)) :
    Optimization.IsDRSubmodularOn X (nqpObjective H h c) := by
  rw [Optimization.isDRSubmodularOn_iff]
  intro x _ y _ hxy i k hk _ _
  let v : Fin n → ℝ := Pi.single i k
  have hstep : ∀ z : Fin n → ℝ,
      nqpObjective H h c (z + v) - nqpObjective H h c z =
        (1 / 2 : ℝ) * (dotProduct v (H.mulVec z) + dotProduct z (H.mulVec v) +
          dotProduct v (H.mulVec v)) + dotProduct h v := fun z ↦ by
    simp only [nqpObjective_apply, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    ring
  rw [hstep y, hstep x]
  have hdiff : (dotProduct v (H.mulVec y) + dotProduct y (H.mulVec v)) -
      (dotProduct v (H.mulVec x) + dotProduct x (H.mulVec v)) =
      k * ∑ j : Fin n, (H i j + H j i) * (y j - x j) := by
    have hv1 : ∀ z : Fin n → ℝ, dotProduct v (H.mulVec z) = k * ∑ j, H i j * z j := fun z ↦ by
      dsimp only [v]
      rw [single_dotProduct, Matrix.mulVec, dotProduct]
    have hv2 : ∀ z : Fin n → ℝ, dotProduct z (H.mulVec v) = k * ∑ j, z j * H j i := fun z ↦ by
      have hmv : H.mulVec v = fun j ↦ H j i * k := by
        ext j
        dsimp only [v, Matrix.mulVec]
        rw [dotProduct_single]
      rw [hmv, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hv1 y, hv2 y, hv1 x, hv2 x, ← mul_add, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact congrArg (k * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hsum_nonpos : ∑ j : Fin n, (H i j + H j i) * (y j - x j) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg
      (add_nonpos (hH i j) (hH j i)) (sub_nonneg.mpr (hxy j))
  have hk_nonpos : k * ∑ j : Fin n, (H i j + H j i) * (y j - x j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hk hsum_nonpos
  linarith

/-! ### Preliminary characterizations, concavity, multilinear box bounds, and stationarity -/

/-- Coordinatewise lattice characterization of submodularity on `ℝ^n`. -/
theorem submodular_rn_iff {n : ℕ} {F : (Fin n → ℝ) → ℝ} :
    TauCeti.IsSubmodular F ↔
      ∀ x y : Fin n → ℝ,
        F (fun i ↦ max (x i) (y i)) + F (fun i ↦ min (x i) (y i)) ≤ F x + F y := by
  exact TauCeti.isSubmodular_def F

/-- Second-order characterization of lattice submodularity on a strict box `[l, u] ⊆ ℝ^n` via
nonpositive off-diagonal second partial derivatives. -/
theorem submodularOn_box_iff_offDiag_secondPartial_nonpos {n : ℕ} {l u : Fin n → ℝ}
    (hlu : ∀ i, l i < u i) {F : (Fin n → ℝ) → ℝ}
    (hdiff : ∀ x ∈ Set.Icc l u, DifferentiableAt ℝ F x)
    (hdiff2 : ∀ i, ∀ x ∈ Set.Icc l u, DifferentiableAt ℝ (fun z ↦ gradVec F z i) x) :
    Optimization.IsSubmodularOn (Set.Icc l u) F ↔
      ∀ x ∈ Set.Icc l u, ∀ i j : Fin n, i ≠ j →
        gradVec (fun z ↦ gradVec F z i) x j ≤ 0 := by
  exact Optimization.isSubmodularOn_Icc_iff_offDiag_secondPartial_nonpos hlu hdiff hdiff2

/-- First-order characterization of continuous DR-submodularity on a strict box `[l, u] ⊆ ℝ^n` via
antitone coordinate gradient `gradVec F`. -/
theorem drSubmodularOn_iff_gradVec_antitone {n : ℕ} {l u : Fin n → ℝ}
    (hlu : ∀ i, l i < u i) {F : (Fin n → ℝ) → ℝ}
    (hdiff : ∀ x ∈ Set.Icc l u, DifferentiableAt ℝ F x) :
    Optimization.IsDRSubmodularOn (Set.Icc l u) F ↔
      ∀ ⦃x⦄, x ∈ Set.Icc l u → ∀ ⦃y⦄, y ∈ Set.Icc l u → x ≤ y →
        gradVec F y ≤ gradVec F x := by
  exact Optimization.isDRSubmodularOn_Icc_iff_antitoneOn_fderiv hlu hdiff

/-- Second-order characterization of continuous DR-submodularity on a strict box `[l, u] ⊆ ℝ^n` via
nonpositive second partial derivatives across all coordinate pairs. -/
theorem drSubmodularOn_iff_secondPartial_nonpos {n : ℕ} {l u : Fin n → ℝ}
    (hlu : ∀ i, l i < u i) {F : (Fin n → ℝ) → ℝ}
    (hdiff : ∀ x ∈ Set.Icc l u, DifferentiableAt ℝ F x)
    (hdiff2 : ∀ i, ∀ x ∈ Set.Icc l u, DifferentiableAt ℝ (fun z ↦ gradVec F z i) x) :
    Optimization.IsDRSubmodularOn (Set.Icc l u) F ↔
      ∀ x ∈ Set.Icc l u, ∀ i j : Fin n,
        gradVec (fun z ↦ gradVec F z i) x j ≤ 0 := by
  exact Optimization.isDRSubmodularOn_Icc_iff_secondPartial_nonpos hlu hdiff hdiff2

/-- Every continuous DR-submodular function on `[l, u] ⊆ ℝ^n` is concave along any nonnegative
direction `0 ≤ d` remaining in `[l, u]`. -/
theorem drSubmodular_concaveOn_nonneg_dir {n : ℕ} {l u : Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (Set.Icc l u) F)
    (hcont : ContinuousOn F (Set.Icc l u)) {x d : Fin n → ℝ}
    (hx : x ∈ Set.Icc l u) (hd : 0 ≤ d) (hxd : x + d ∈ Set.Icc l u) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ F (x + t • d)) :=
  hf.concaveOn_line_nonneg hcont hx hd hxd

/-- First-order tangent upper bound `F z - F x ≤ ⟨∇F(x), z - x⟩` along upward steps `x ≤ z` for a
continuous DR-submodular function on `[l, u]`. -/
theorem drSubmodular_sub_le_dotProduct_gradVec_of_le {n : ℕ} {l u : Fin n → ℝ}
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (Set.Icc l u) F)
    (hcont : ContinuousOn F (Set.Icc l u)) {x z : Fin n → ℝ}
    (hx : x ∈ Set.Icc l u) (hz : z ∈ Set.Icc l u) (hxz : x ≤ z)
    (hdiff : DifferentiableAt ℝ F x) :
    F z - F x ≤ dotProduct (gradVec F x) (z - x) := by
  rw [dotProduct_gradVec_eq_fderiv]
  exact hf.sub_le_fderiv_of_le hcont hx hz hxz hdiff

/-- First-order tangent upper bound `F z - F x ≤ ⟨∇F(x), z - x⟩` along downward steps `z ≤ x` for a
continuous DR-submodular function on `[l, u]`. -/
theorem drSubmodular_sub_le_dotProduct_gradVec_of_ge {n : ℕ} {l u : Fin n → ℝ}
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (Set.Icc l u) F)
    (hcont : ContinuousOn F (Set.Icc l u)) {x z : Fin n → ℝ}
    (hx : x ∈ Set.Icc l u) (hz : z ∈ Set.Icc l u) (hzx : z ≤ x)
    (hdiff : DifferentiableAt ℝ F x) :
    F z - F x ≤ dotProduct (gradVec F x) (z - x) := by
  rw [dotProduct_gradVec_eq_fderiv]
  exact hf.sub_le_fderiv_of_ge hcont hx hz hzx hdiff

/-- Join lower bound `(1 - α) * F y ≤ F (x ⊔ y)` on a strict nonempty box `[l, u]` (`0 < n`,
`∀ i, l i < u i`) whenever `(x i - l i) / (u i - l i) ≤ α` for all `i`. -/
theorem drSubmodular_sup_ge_one_sub_mul {n : ℕ} (hn : 0 < n) {l u : Fin n → ℝ}
    (hlu : ∀ i, l i < u i) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (Set.Icc l u) F)
    (hcont : ContinuousOn F (Set.Icc l u)) (hnonneg : ∀ z ∈ Set.Icc l u, 0 ≤ F z)
    {x y : Fin n → ℝ} (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u) {α : ℝ}
    (hα : ∀ i, (x i - l i) / (u i - l i) ≤ α) :
    (1 - α) * F y ≤ F (x ⊔ y) := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact hf.one_sub_mul_le_sup_of_lt hlu hcont hnonneg hx hy fun i ↦
    (div_le_iff₀ (sub_pos.mpr (hlu i))).mp (hα i)

/-- Meet lower bound `β * F y ≤ F (x ⊓ y)` on a strict nonempty box `[l, u]` (`0 < n`,
`∀ i, l i < u i`) whenever `β ≤ (x i - l i) / (u i - l i)` for all `i`. -/
theorem drSubmodular_inf_ge_mul {n : ℕ} (hn : 0 < n) {l u : Fin n → ℝ}
    (hlu : ∀ i, l i < u i) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (Set.Icc l u) F)
    (hcont : ContinuousOn F (Set.Icc l u)) (hnonneg : ∀ z ∈ Set.Icc l u, 0 ≤ F z)
    {x y : Fin n → ℝ} (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u) {β : ℝ}
    (hβ : ∀ i, β ≤ (x i - l i) / (u i - l i)) :
    β * F y ≤ F (x ⊓ y) := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact hf.mul_le_inf_of_lt hlu hcont hnonneg hx hy fun i ↦
    (le_div_iff₀ (sub_pos.mpr (hlu i))).mp (hβ i)

/-- Unit-cube join lower bound `(1 - α) * F y ≤ F (x ⊔ y)` when `0 ≤ α` and `∀ i, x i ≤ α`. -/
theorem drSubmodular_sup_ge_one_sub_mul_unitCube {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) (hnonneg : ∀ z ∈ unitCube n, 0 ≤ F z)
    {x y : Fin n → ℝ} (hx : x ∈ unitCube n) (hy : y ∈ unitCube n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα : ∀ i, x i ≤ α) :
    (1 - α) * F y ≤ F (x ⊔ y) := by
  exact hf.one_sub_mul_le_sup hcont hnonneg hx hy hα0 fun i ↦ by
    simpa only [Pi.zero_apply, Pi.one_apply, sub_zero, mul_one] using hα i

/-- Unit-cube meet lower bound `β * F y ≤ F (x ⊓ y)` when `β ≤ 1` and `∀ i, β ≤ x i`. -/
theorem drSubmodular_inf_ge_mul_unitCube {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) (hnonneg : ∀ z ∈ unitCube n, 0 ≤ F z)
    {x y : Fin n → ℝ} (hx : x ∈ unitCube n) (hy : y ∈ unitCube n) {β : ℝ}
    (hβ1 : β ≤ 1) (hβ : ∀ i, β ≤ x i) :
    β * F y ≤ F (x ⊓ y) := by
  exact hf.mul_le_inf hcont hnonneg hx hy hβ1 fun i ↦ by
    simpa only [Pi.zero_apply, Pi.one_apply, sub_zero, mul_one] using hβ i

/-- Weight-parameterized multilinear vertex lower bound on any coordinate box `[l, u]` (`l ≤ u`):
for `α ∈ [0, 1]^n` and a continuous DR-submodular `F` on `[l, u]`, the product-Bernoulli average of
`F` over the vertices `fun i ↦ if i ∈ S then u i else l i` is bounded above by
`F (fun i ↦ (1 - α i) * l i + α i * u i)`. -/
theorem drSubmodular_bernoulli_vertex_le {n : ℕ} {l u : Fin n → ℝ} (hlu : l ≤ u)
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (Set.Icc l u) F)
    (hcont : ContinuousOn F (Set.Icc l u)) {α : Fin n → ℝ} (hα : α ∈ unitCube n) :
    ∑ S : Finset (Fin n),
        F (fun i ↦ if i ∈ S then u i else l i) *
          (∏ i ∈ S, α i) * (∏ j ∈ Sᶜ, (1 - α j)) ≤
      F (fun i ↦ (1 - α i) * l i + α i * u i) := by
  let x : Fin n → ℝ := fun i ↦ (1 - α i) * l i + α i * u i
  have hx : x ∈ Set.Icc l u := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h0 : 0 ≤ α i := hα.1 i
      have h1 : α i ≤ 1 := hα.2 i
      nlinarith [hlu i]
    · have h0 : 0 ≤ α i := hα.1 i
      have h1 : α i ≤ 1 := hα.2 i
      nlinarith [hlu i]
  suffices ∀ (T : Finset (Fin n)) (y : Fin n → ℝ),
      y ∈ Set.Icc l u → (∀ i ∈ T, y i = x i) →
        ∑ S ∈ T.powerset,
          F (fun i ↦ if i ∈ T then (if i ∈ S then u i else l i) else y i) *
            (∏ i ∈ S, α i) * (∏ j ∈ T \ S, (1 - α j)) ≤ F y by
    have huniv := this Finset.univ x hx (fun _ _ ↦ rfl)
    have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext S; simp
    rw [hpow] at huniv
    refine (le_of_eq ?_).trans huniv
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hsdiff : (Finset.univ : Finset (Fin n)) \ S = Sᶜ := by ext j; simp
    simp [hsdiff]
  intro T
  induction T using Finset.induction with
  | empty =>
    intro y _ _
    simp
  | insert a T ha ih =>
    intro y hy hyT
    let y₀ : Fin n → ℝ := Function.update y a (l a)
    let y₁ : Fin n → ℝ := Function.update y a (u a)
    let d : Fin n → ℝ := Pi.single a (u a - l a)
    have hy₀ : y₀ ∈ Set.Icc l u := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        (by_cases hia : i = a
         · subst hia; simp [y₀, hlu i]
         · simp [y₀, hia, hy.1 i, hy.2 i])
    have hy₁ : y₁ ∈ Set.Icc l u := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        (by_cases hia : i = a
         · subst hia; simp [y₁, hlu i]
         · simp [y₁, hia, hy.1 i, hy.2 i])
    have hd : 0 ≤ d := fun i ↦ by
      simp only [d, Pi.single_apply]
      split_ifs
      · exact sub_nonneg.mpr (hlu a)
      · exact le_rfl
    have hy₀d : y₀ + d = y₁ := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [y₀, y₁, d]
      · simp [y₀, y₁, d, hia]
    have hy_comb : y₀ + α a • d = y := by
      ext i
      by_cases hia : i = a
      · subst hia
        have hya : y i = x i := hyT i (Finset.mem_insert_self i T)
        simp only [y₀, d, x, hya, Pi.add_apply, Pi.smul_apply, Function.update_self,
          Pi.single_eq_same, smul_eq_mul]
        ring
      · simp [y₀, d, hia]
    have hα0 : 0 ≤ α a := hα.1 a
    have hα1 : α a ≤ 1 := hα.2 a
    have hstep : (1 - α a) * F y₀ + α a * F y₁ ≤ F y := by
      have h := hf.le_add_mul_of_mem_Icc hcont hy₀ hd (hy₀d.symm ▸ hy₁) ⟨hα0, hα1⟩
      rwa [hy₀d, hy_comb] at h
    have hy₀T : ∀ i ∈ T, y₀ i = x i := fun i hi ↦ by
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      simp [y₀, hne, hyT i (Finset.mem_insert_of_mem hi)]
    have hy₁T : ∀ i ∈ T, y₁ i = x i := fun i hi ↦ by
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      simp [y₁, hne, hyT i (Finset.mem_insert_of_mem hi)]
    have ih₀ := mul_le_mul_of_nonneg_left (ih y₀ hy₀ hy₀T) (sub_nonneg.mpr hα1)
    have ih₁ := mul_le_mul_of_nonneg_left (ih y₁ hy₁ hy₁T) hα0
    rw [Finset.powerset_insert, Finset.sum_union
      (Finset.disjoint_iff_ne.mpr fun S₁ hS₁ S₂ hS₂ h ↦ by
        rcases Finset.mem_image.mp hS₂ with ⟨S, _, rfl⟩
        exact Finset.notMem_of_mem_powerset_of_notMem hS₁ ha (h ▸ Finset.mem_insert_self a S))]
    rw [Finset.sum_image fun S₁ hS₁ S₂ hS₂ h ↦ by
      have ha₁ : a ∉ S₁ := Finset.notMem_of_mem_powerset_of_notMem hS₁ ha
      have ha₂ : a ∉ S₂ := Finset.notMem_of_mem_powerset_of_notMem hS₂ ha
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using congrArg (Finset.erase · a) h]
    have hsum₀ : ∑ S ∈ T.powerset,
        F (fun i ↦ if i ∈ insert a T then (if i ∈ S then u i else l i) else y i) *
          (∏ i ∈ S, α i) * (∏ j ∈ insert a T \ S, (1 - α j)) =
        (1 - α a) * ∑ S ∈ T.powerset,
          F (fun i ↦ if i ∈ T then (if i ∈ S then u i else l i) else y₀ i) *
            (∏ i ∈ S, α i) * (∏ j ∈ T \ S, (1 - α j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have haS : a ∉ S := Finset.notMem_of_mem_powerset_of_notMem hS ha
      have hv : (fun i ↦ if i ∈ insert a T then (if i ∈ S then u i else l i) else y i) =
          fun i ↦ if i ∈ T then (if i ∈ S then u i else l i) else y₀ i := by
        ext i
        by_cases hia : i = a
        · subst hia; simp [y₀, ha, haS]
        · simp [y₀, hia]
      have hsdiff : insert a T \ S = insert a (T \ S) := Finset.insert_sdiff_of_notMem T haS
      have haTS : a ∉ T \ S := fun h ↦ ha (Finset.sdiff_subset h)
      rw [hv, hsdiff, Finset.prod_insert haTS]
      ring
    have hsum₁ : ∑ S ∈ T.powerset,
        F (fun i ↦ if i ∈ insert a T then (if i ∈ insert a S then u i else l i) else y i) *
          (∏ i ∈ insert a S, α i) * (∏ j ∈ insert a T \ insert a S, (1 - α j)) =
        α a * ∑ S ∈ T.powerset,
          F (fun i ↦ if i ∈ T then (if i ∈ S then u i else l i) else y₁ i) *
            (∏ i ∈ S, α i) * (∏ j ∈ T \ S, (1 - α j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have haS : a ∉ S := Finset.notMem_of_mem_powerset_of_notMem hS ha
      have hv : (fun i ↦ if i ∈ insert a T then (if i ∈ insert a S then u i else l i) else y i) =
          fun i ↦ if i ∈ T then (if i ∈ S then u i else l i) else y₁ i := by
        ext i
        by_cases hia : i = a
        · subst hia; simp [y₁, ha]
        · simp [y₁, hia]
      have hsdiff : insert a T \ insert a S = T \ S := by
        ext j
        by_cases hja : j = a <;> simp [hja, ha, haS]
      rw [hv, hsdiff, Finset.prod_insert haS]
      ring
    rw [hsum₀, hsum₁]
    linarith

/-- Multilinear vertex lower bound on a strict box `[l, u]` (`∀ i, l i < u i`): for every
`x ∈ [l, u]` with normalized coordinates `α i = (x i - l i) / (u i - l i)`, `F x` dominates the
product-Bernoulli average of `F` over `fun i ↦ if i ∈ S then u i else l i`. -/
theorem drSubmodular_multilinear_box_le {n : ℕ} {l u : Fin n → ℝ} (hlu : ∀ i, l i < u i)
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (Set.Icc l u) F)
    (hcont : ContinuousOn F (Set.Icc l u)) {x : Fin n → ℝ} (hx : x ∈ Set.Icc l u) :
    ∑ S : Finset (Fin n),
        F (fun i ↦ if i ∈ S then u i else l i) *
          (∏ i ∈ S, (x i - l i) / (u i - l i)) *
          (∏ j ∈ Sᶜ, (1 - (x j - l j) / (u j - l j))) ≤ F x := by
  let α : Fin n → ℝ := fun i ↦ (x i - l i) / (u i - l i)
  have hα : α ∈ unitCube n := by
    refine ⟨fun i ↦ div_nonneg (sub_nonneg.mpr (hx.1 i)) (sub_pos.mpr (hlu i)).le,
      fun i ↦ (div_le_one (sub_pos.mpr (hlu i))).mpr (sub_le_sub_right (hx.2 i) (l i))⟩
  have hx_eq : (fun i ↦ (1 - α i) * l i + α i * u i) = x := by
    ext i
    have hne : u i - l i ≠ 0 := (sub_pos.mpr (hlu i)).ne'
    simp only [α]
    field_simp [hne]
    ring
  simpa only [α, hx_eq] using
    drSubmodular_bernoulli_vertex_le (fun i ↦ (hlu i).le) hf hcont hα

/-- Multilinear box lower bound in coordinate-restriction join form `coordRestrict Sᶜ l ⊔
coordRestrict S u` when `0 ≤ l` and `∀ i, l i < u i`. -/
theorem drSubmodular_multilinear_box_le_of_nonneg {n : ℕ} {l u : Fin n → ℝ} (hl0 : 0 ≤ l)
    (hlu : ∀ i, l i < u i) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (Set.Icc l u) F)
    (hcont : ContinuousOn F (Set.Icc l u)) {x : Fin n → ℝ} (hx : x ∈ Set.Icc l u) :
    ∑ S : Finset (Fin n),
        F (coordRestrict Sᶜ l ⊔ coordRestrict S u) *
          (∏ i ∈ S, (x i - l i) / (u i - l i)) *
          (∏ j ∈ Sᶜ, (1 - (x j - l j) / (u j - l j))) ≤ F x := by
  have hv : ∀ S : Finset (Fin n),
      coordRestrict Sᶜ l ⊔ coordRestrict S u = fun i ↦ if i ∈ S then u i else l i := fun S ↦ by
    ext i
    by_cases hi : i ∈ S
    · have hu0 : 0 ≤ u i := (hl0 i).trans (hlu i).le
      simpa [hi] using hu0
    · have hli : 0 ≤ l i := hl0 i
      simpa [hi] using hli
  simpa only [hv] using drSubmodular_multilinear_box_le hlu hf hcont hx

/-- For `y, z ∈ unitCube n` and continuous DR-submodular `F` on `unitCube n`, the product-Bernoulli
expectation of `F (z ⊓ charVec S)` with probabilities `y` is at most `F (y * z)`. -/
theorem drSubmodular_sum_bernoulli_inf_charVec_le {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) {y z : Fin n → ℝ}
    (hy : y ∈ unitCube n) (hz : z ∈ unitCube n) :
    ∑ S : Finset (Fin n),
        F (z ⊓ charVec S) * (∏ i ∈ S, y i) * (∏ j ∈ Sᶜ, (1 - y j)) ≤ F (y * z) := by
  have hsub : Set.Icc (0 : Fin n → ℝ) z ⊆ unitCube n :=
    fun _ hw ↦ ⟨hw.1, hw.2.trans hz.2⟩
  have h := drSubmodular_bernoulli_vertex_le hz.1 (hf.mono hsub) (hcont.mono hsub) hy
  have hv : ∀ S : Finset (Fin n),
      (fun i ↦ if i ∈ S then z i else (0 : Fin n → ℝ) i) = z ⊓ charVec S := fun S ↦ by
    ext i
    by_cases hi : i ∈ S
    · have hz1 : z i ≤ 1 := hz.2 i
      simpa [hi] using hz1
    · have hz0 : 0 ≤ z i := hz.1 i
      simpa [hi] using hz0
  have hrhs : (fun i ↦ (1 - y i) * (0 : Fin n → ℝ) i + y i * z i) = y * z := by
    ext i; simp
  simpa only [hv, hrhs] using h

/-- For `y, z ∈ unitCube n` and continuous DR-submodular `F` on `unitCube n`, the product-Bernoulli
expectation of `F (z ⊔ charVec S)` with probabilities `y` is at most `F (z + y * (1 - z))`. -/
theorem drSubmodular_sum_bernoulli_sup_charVec_le {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) {y z : Fin n → ℝ}
    (hy : y ∈ unitCube n) (hz : z ∈ unitCube n) :
    ∑ S : Finset (Fin n),
        F (z ⊔ charVec S) * (∏ i ∈ S, y i) * (∏ j ∈ Sᶜ, (1 - y j)) ≤
      F (z + y * (1 - z)) := by
  have hsub : Set.Icc z 1 ⊆ unitCube n :=
    fun _ hw ↦ ⟨hz.1.trans hw.1, hw.2⟩
  have h := drSubmodular_bernoulli_vertex_le hz.2 (hf.mono hsub) (hcont.mono hsub) hy
  have hv : ∀ S : Finset (Fin n),
      (fun i ↦ if i ∈ S then (1 : Fin n → ℝ) i else z i) = z ⊔ charVec S := fun S ↦ by
    ext i
    by_cases hi : i ∈ S
    · have hz1 : z i ≤ 1 := hz.2 i
      simpa [hi] using hz1
    · have hz0 : 0 ≤ z i := hz.1 i
      simpa [hi] using hz0
  have hrhs : (fun i ↦ (1 - y i) * z i + y i * (1 : Fin n → ℝ) i) = z + y * (1 - z) := by
    ext i
    simp only [Pi.one_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  simpa only [hv, hrhs] using h

/-- Counterexample showing that the zero-padded join vertex `coordRestrict Sᶜ l ⊔ coordRestrict S u`
can violate the multilinear box lower bound when `l` has negative entries (`l = ![-2]`, `u = ![-1]`,
`x = ![-2]`, `F z = 10 - (z 0)^2`). -/
theorem exists_counterexample_lemma5_neg_lower_bound :
    ∃ (l u x : Fin 1 → ℝ) (F : (Fin 1 → ℝ) → ℝ),
      (∀ i, l i < u i) ∧ x ∈ Set.Icc l u ∧ Continuous F ∧
      Optimization.IsDRSubmodularOn (Set.Icc l u) F ∧
      (∀ z ∈ Set.Icc l u, 0 ≤ F z) ∧
      F x < ∑ S : Finset (Fin 1),
        F (coordRestrict Sᶜ l ⊔ coordRestrict S u) *
          (∏ i ∈ S, (x i - l i) / (u i - l i)) *
          (∏ j ∈ Sᶜ, (1 - (x j - l j) / (u j - l j))) := by
  let l : Fin 1 → ℝ := ![-2]
  let u : Fin 1 → ℝ := ![-1]
  let x : Fin 1 → ℝ := ![-2]
  let F : (Fin 1 → ℝ) → ℝ := fun z ↦ 10 - (z 0) ^ 2
  refine ⟨l, u, x, F, ?_, ?_, by fun_prop, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    simp [l, u]
  · refine ⟨le_rfl, fun i ↦ ?_⟩
    fin_cases i
    simp [x, u]
  · rw [Optimization.isDRSubmodularOn_iff]
    intro a _ b _ hab i k hk _ _
    fin_cases i
    simp only [F, Pi.add_apply, Fin.zero_eta, Fin.isValue, Pi.single_eq_same]
    nlinarith [hab 0, hk]
  · intro z hz
    have h1 := hz.1 0
    have h2 := hz.2 0
    simp only [l, u, Matrix.cons_val_zero] at h1 h2
    simp only [F]
    nlinarith
  · have hpow : (Finset.univ : Finset (Finset (Fin 1))) =
        ({∅, {0}} : Finset (Finset (Fin 1))) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ S
      · right; ext i; fin_cases i; simpa using h0
      · left; ext i; fin_cases i; simpa using h0
    rw [hpow, Finset.sum_pair (by simp)]
    have hcompl_empty : (∅ : Finset (Fin 1))ᶜ = {0} := by ext i; fin_cases i; simp
    simp only [hcompl_empty, Finset.prod_empty, Finset.prod_singleton]
    simp only [F, l, u, x, coordRestrict_apply, Pi.sup_apply, Finset.mem_singleton,
      Finset.notMem_empty, Matrix.cons_val_zero]
    norm_num

/-! ### Stationary points and stationary submodular / Hadamard inequalities -/

/-- First-order stationary point `x ∈ P` for maximizing `F` over `P`:
`⟨∇F(x), y - x⟩ ≤ 0` for every `y ∈ P`. -/
def IsStationaryPoint {n : ℕ} (P : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : Prop :=
  x ∈ P ∧ ∀ y ∈ P, dotProduct (gradVec F x) (y - x) ≤ 0

/-- Unfolding equation for `IsStationaryPoint`. -/
theorem isStationaryPoint_def {n : ℕ} (P : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    IsStationaryPoint P F x = (x ∈ P ∧ ∀ y ∈ P, dotProduct (gradVec F x) (y - x) ≤ 0) := by
  rfl

/-- Characterization of `IsStationaryPoint`. -/
@[simp]
theorem isStationaryPoint_iff {n : ℕ} {P : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} :
    IsStationaryPoint P F x ↔ x ∈ P ∧ ∀ y ∈ P, dotProduct (gradVec F x) (y - x) ≤ 0 := by
  rfl

/-- Feasibility `x ∈ P` of a stationary point. -/
theorem IsStationaryPoint.mem {n : ℕ} {P : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (h : IsStationaryPoint P F x) : x ∈ P := by exact h.1

/-- First-order variational inequality `⟨∇F(x), y - x⟩ ≤ 0` at a stationary point `x` on `P`. -/
theorem IsStationaryPoint.dotProduct_le_zero {n : ℕ} {P : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : IsStationaryPoint P F x) {y : Fin n → ℝ}
    (hy : y ∈ P) : dotProduct (gradVec F x) (y - x) ≤ 0 := by exact h.2 y hy

/-- Every global maximizer `x ∈ P` (`IsMaxOn F P x`) of a differentiable function on a convex set
`P` is a first-order stationary point. -/
theorem IsMaxOn.isStationaryPoint {n : ℕ} {P : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hmax : IsMaxOn F P x) (hconv : Convex ℝ P) (hx : x ∈ P)
    (hdiff : DifferentiableAt ℝ F x) : IsStationaryPoint P F x := by
  refine ⟨hx, fun y hy ↦ ?_⟩
  rw [dotProduct_gradVec_eq_fderiv]
  let φ : ℝ → ℝ := fun t ↦ F (x + t • (y - x))
  have hd0 : HasDerivAt φ (fderiv ℝ F x (y - x)) 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_comp_line (x := x) (v := y - x) (t := 0) (by simpa using hdiff)
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).mono_left
    (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
      Set.mem_compl_singleton_iff.mpr (ne_of_gt ht))
  have hφ0 : φ 0 = F x := by simp [φ]
  simp only [zero_add, smul_eq_mul, hφ0] at hslope
  refine le_of_tendsto hslope
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
  have hseg : x + t • (y - x) = (1 - t) • x + t • y := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hmem : x + t • (y - x) ∈ P := by
    rw [hseg]
    exact hconv hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr (hmax hmem))

/-- Stationary lattice inequality: if `x` is a stationary point of a continuous DR-submodular
function `F` over `P ⊆ [l, u]` and `F` is differentiable at `x`, then
`F (x ⊔ y) + F (x ⊓ y) ≤ 2 * F x` for every `y ∈ P`. -/
theorem stationary_two_mul_ge_sup_add_inf {n : ℕ} {l u : Fin n → ℝ} {P : Set (Fin n → ℝ)}
    (hP : P ⊆ Set.Icc l u) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (Set.Icc l u) F)
    (hcont : ContinuousOn F (Set.Icc l u)) {x y : Fin n → ℝ}
    (hstat : IsStationaryPoint P F x) (hdiff : DifferentiableAt ℝ F x) (hy : y ∈ P) :
    F (x ⊔ y) + F (x ⊓ y) ≤ 2 * F x := by
  have hx_box : x ∈ Set.Icc l u := hP hstat.mem
  have hy_box : y ∈ Set.Icc l u := hP hy
  have hsup_box : x ⊔ y ∈ Set.Icc l u := ⟨hx_box.1.trans le_sup_left, sup_le hx_box.2 hy_box.2⟩
  have hinf_box : x ⊓ y ∈ Set.Icc l u := ⟨le_inf hx_box.1 hy_box.1, inf_le_of_left_le hx_box.2⟩
  have hup :=
    drSubmodular_sub_le_dotProduct_gradVec_of_le hf hcont hx_box hsup_box le_sup_left hdiff
  have hdn :=
    drSubmodular_sub_le_dotProduct_gradVec_of_ge hf hcont hx_box hinf_box inf_le_left hdiff
  have hsum : (x ⊔ y - x) + (x ⊓ y - x) = y - x := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.sup_apply, Pi.inf_apply]
    linarith [max_add_min (x i) (y i)]
  have hdot : dotProduct (gradVec F x) (x ⊔ y - x) + dotProduct (gradVec F x) (x ⊓ y - x) ≤ 0 := by
    rw [← dotProduct_add, hsum]
    exact hstat.dotProduct_le_zero hy
  linarith

/-- Hadamard stationary inequality on `[0, 1]^n`: if `x` is a stationary point of a continuous
DR-submodular function `F` over `P ⊆ unitCube n` and `F` is differentiable at `x`, then
`F (z + x * (1 - z)) + F (x * z) ≤ 2 * F x` for every `z ∈ P`. -/
theorem stationary_two_mul_ge_hadamard {n : ℕ} {P : Set (Fin n → ℝ)} (hP : P ⊆ unitCube n)
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) {x z : Fin n → ℝ}
    (hstat : IsStationaryPoint P F x) (hdiff : DifferentiableAt ℝ F x) (hz : z ∈ P) :
    F (z + x * (1 - z)) + F (x * z) ≤ 2 * F x := by
  have hx : x ∈ unitCube n := hP hstat.mem
  have hz_cube : z ∈ unitCube n := hP hz
  let u : Fin n → ℝ := z + x * (1 - z)
  let w : Fin n → ℝ := x * z
  have hxu : x ≤ u := fun i ↦ by
    have hz0 : 0 ≤ z i := hz_cube.1 i
    have hx1 : x i ≤ 1 := hx.2 i
    simp only [u, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    nlinarith
  have hu_cube : u ∈ unitCube n := ⟨hx.1.trans hxu, fun i ↦ by
    have hx1 : x i ≤ 1 := hx.2 i
    have hz1 : z i ≤ 1 := hz_cube.2 i
    simp only [u, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    nlinarith⟩
  have hwx : w ≤ x := fun i ↦ by
    have hx0 : 0 ≤ x i := hx.1 i
    have hz1 : z i ≤ 1 := hz_cube.2 i
    simp only [w, Pi.mul_apply]
    nlinarith
  have hw_cube : w ∈ unitCube n :=
    ⟨fun i ↦ mul_nonneg (hx.1 i) (hz_cube.1 i), hwx.trans hx.2⟩
  have hup := drSubmodular_sub_le_dotProduct_gradVec_of_le hf hcont hx hu_cube hxu hdiff
  have hdn := drSubmodular_sub_le_dotProduct_gradVec_of_ge hf hcont hx hw_cube hwx hdiff
  have hsum : (u - x) + (w - x) = z - x := by
    ext i
    simp only [u, w, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply]
    ring
  have hdot : dotProduct (gradVec F x) (u - x) + dotProduct (gradVec F x) (w - x) ≤ 0 := by
    rw [← dotProduct_add, hsum]
    exact hstat.dotProduct_le_zero hz
  linarith

/-- On a down-closed set `P`, a stationary point `x` of a continuous DR-submodular function `F`
satisfies `F (x ⊓ y) ≤ F x` for every `y` with `0 ≤ y`. -/
theorem stationary_inf_le {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) {x y : Fin n → ℝ}
    (hstat : IsStationaryPoint P F x) (hdiff : DifferentiableAt ℝ F x) (hy0 : 0 ≤ y) :
    F (x ⊓ y) ≤ F x := by
  have hx_cube : x ∈ unitCube n := hP.subset_unitCube hstat.mem
  have hinf_mem : x ⊓ y ∈ P := hP.inf_mem_left hstat.mem hy0
  have hdn := drSubmodular_sub_le_dotProduct_gradVec_of_ge hf hcont hx_cube
    (hP.subset_unitCube hinf_mem) inf_le_left hdiff
  linarith [hstat.dotProduct_le_zero hinf_mem]

/-- On a down-closed set `P`, a stationary point `x` of a continuous DR-submodular function `F`
satisfies `F (x * z) ≤ F x` for every `z ∈ unitCube n`. -/
theorem stationary_hadamard_mul_le {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) {x z : Fin n → ℝ}
    (hstat : IsStationaryPoint P F x) (hdiff : DifferentiableAt ℝ F x) (hz : z ∈ unitCube n) :
    F (x * z) ≤ F x := by
  have hx_cube : x ∈ unitCube n := hP.subset_unitCube hstat.mem
  have hmul_mem : x * z ∈ P := hP.mul_mem_of_mem_unitCube hstat.mem hz
  have hwx : x * z ≤ x := fun i ↦ by
    have hx0 : 0 ≤ x i := hx_cube.1 i
    have hz1 : z i ≤ 1 := hz.2 i
    simp only [Pi.mul_apply]
    nlinarith
  have hdn := drSubmodular_sub_le_dotProduct_gradVec_of_ge hf hcont hx_cube
    (hP.subset_unitCube hmul_mem) hwx hdiff
  linarith [hstat.dotProduct_le_zero hmul_mem]

/-- Weighted stationary lattice inequality: on a down-closed set `P ⊆ unitCube n`, if `x` is a
stationary point of a continuous DR-submodular `F` differentiable at `x`, then
`γ * F (x ⊔ y) + (1 - γ) * F (x ⊓ y) ≤ F x` for all `y ∈ P` and `γ ∈ [0, 1 / 2]`. -/
theorem stationary_ge_weighted_sup_inf {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) {x y : Fin n → ℝ}
    (hstat : IsStationaryPoint P F x) (hdiff : DifferentiableAt ℝ F x) (hy : y ∈ P)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    γ * F (x ⊔ y) + (1 - γ) * F (x ⊓ y) ≤ F x := by
  have h2 := stationary_two_mul_ge_sup_add_inf hP.subset_unitCube hf hcont hstat hdiff hy
  have hinf := stationary_inf_le hP hf hcont hstat hdiff (hP.nonneg_of_mem hy)
  nlinarith [hγ.1, hγ.2]

/-- Weighted Hadamard stationary inequality: on a down-closed set `P ⊆ unitCube n`, if `x` is a
stationary point of a continuous DR-submodular `F` differentiable at `x`, then
`γ * F (z + x * (1 - z)) + (1 - γ) * F (x * z) ≤ F x` for all `z ∈ P` and `γ ∈ [0, 1 / 2]`. -/
theorem stationary_ge_weighted_hadamard {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) {x z : Fin n → ℝ}
    (hstat : IsStationaryPoint P F x) (hdiff : DifferentiableAt ℝ F x) (hz : z ∈ P)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    γ * F (z + x * (1 - z)) + (1 - γ) * F (x * z) ≤ F x := by
  have h2 := stationary_two_mul_ge_hadamard hP.subset_unitCube hf hcont hstat hdiff hz
  have hmul := stationary_hadamard_mul_le hP hf hcont hstat hdiff (hP.subset_unitCube hz)
  nlinarith [hγ.1, hγ.2]

private noncomputable def statCounterexampleObj (z : Fin 2 → ℝ) : ℝ :=
  z 0 * (1 - z 1) + (1 / 2 : ℝ) * z 1

private lemma statCounterexample_props :
    let P := reducedBox 2 (1 / 4)
    let F := statCounterexampleObj
    let x : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    let y : Fin 2 → ℝ := ![1, 0]
    IsDownClosedConvexDomain P ∧ Continuous F ∧ Differentiable ℝ F ∧
      Optimization.IsDRSubmodularOn (unitCube 2) F ∧
      (∀ z ∈ unitCube 2, 0 ≤ F z) ∧ ¬ MonotoneOn F (unitCube 2) ∧
      IsStationaryPoint P F x ∧ y ∈ unitCube 2 ∧
      F x = 5 / 16 ∧ F (x ⊔ y) = 7 / 8 ∧ F (x ⊓ y) = 1 / 4 := by
  intro P F x y
  have hdiff : Differentiable ℝ F := by
    unfold F statCounterexampleObj
    fun_prop
  have hdr : Optimization.IsDRSubmodularOn (unitCube 2) F := by
    rw [Optimization.isDRSubmodularOn_iff]
    intro a _ b _ hab i k hk _ _
    fin_cases i
    · simp only [F, statCounterexampleObj, Pi.add_apply, Fin.zero_eta, Fin.isValue,
        Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
      nlinarith [hab 1, hk]
    · simp only [F, statCounterexampleObj, Pi.add_apply, Fin.mk_one, Fin.isValue,
        Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
      nlinarith [hab 0, hk]
  have hnonneg : ∀ z ∈ unitCube 2, 0 ≤ F z := fun z hz ↦ by
    have h0 : 0 ≤ z 0 := hz.1 0
    have h1 : 0 ≤ z 1 := hz.1 1
    have h1u : z 1 ≤ 1 := hz.2 1
    simp only [F, statCounterexampleObj]
    nlinarith
  have hnot_mono : ¬ MonotoneOn F (unitCube 2) := by
    intro hmono
    let a : Fin 2 → ℝ := ![1, 0]
    let b : Fin 2 → ℝ := ![1, 1]
    have ha : a ∈ unitCube 2 := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i <;> simp [a])
    have hb : b ∈ unitCube 2 := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i <;> simp [b])
    have hab : a ≤ b := fun i ↦ by fin_cases i <;> simp [a, b]
    have hle := hmono ha hb hab
    simp only [F, statCounterexampleObj, a, b, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle
  have hgrad0 : gradVec F x 0 = 3 / 4 := by
    have hd0 : HasDerivAt (fun s : ℝ ↦ F (x + s • Pi.single 0 1)) (gradVec F x 0) 0 := by
      simpa only [zero_smul, add_zero, gradVec_apply] using
        hasDerivAt_comp_line (x := x) (v := Pi.single 0 1) (t := 0)
          (by simpa using hdiff.differentiableAt)
    have hlin : (fun s : ℝ ↦ F (x + s • Pi.single 0 1)) = fun s : ℝ ↦ 5 / 16 + s * (3 / 4) := by
      ext s
      simp only [F, statCounterexampleObj, x, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hd1 : HasDerivAt (fun s : ℝ ↦ F (x + s • Pi.single 0 1)) (3 / 4) 0 := by
      rw [hlin]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (3 / 4 : ℝ)).const_add (5 / 16 : ℝ)
    exact hd0.unique hd1
  have hgrad1 : gradVec F x 1 = 1 / 4 := by
    have hd0 : HasDerivAt (fun s : ℝ ↦ F (x + s • Pi.single 1 1)) (gradVec F x 1) 0 := by
      simpa only [zero_smul, add_zero, gradVec_apply] using
        hasDerivAt_comp_line (x := x) (v := Pi.single 1 1) (t := 0)
          (by simpa using hdiff.differentiableAt)
    have hlin : (fun s : ℝ ↦ F (x + s • Pi.single 1 1)) = fun s : ℝ ↦ 5 / 16 + s * (1 / 4) := by
      ext s
      simp only [F, statCounterexampleObj, x, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.isValue, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hd1 : HasDerivAt (fun s : ℝ ↦ F (x + s • Pi.single 1 1)) (1 / 4) 0 := by
      rw [hlin]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (1 / 4 : ℝ)).const_add (5 / 16 : ℝ)
    exact hd0.unique hd1
  have hstat : IsStationaryPoint P F x := by
    refine ⟨⟨fun i ↦ by fin_cases i <;> simp [x],
      fun i ↦ by fin_cases i <;> simp [x]⟩, fun w hw ↦ ?_⟩
    have hw0 : w 0 ≤ 1 / 4 := hw.2 0
    have hw1 : w 1 ≤ 1 / 4 := hw.2 1
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Fin.isValue, hgrad0, hgrad1, Pi.sub_apply, x, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  have hy_cube : y ∈ unitCube 2 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i <;> simp [y])
  have hsup : x ⊔ y = ![1, 1 / 4] := by
    ext i
    fin_cases i
    · simp [x, y]; norm_num
    · simp [x, y]
  have hinf : x ⊓ y = ![1 / 4, 0] := by
    ext i
    fin_cases i
    · simp [x, y]; norm_num
    · simp [x, y]
  refine ⟨isDownClosedConvexDomain_reducedBox ⟨by norm_num, by norm_num⟩,
    hdiff.continuous, hdiff, hdr, hnonneg, hnot_mono, hstat, hy_cube, ?_, ?_, ?_⟩
  · simp only [F, statCounterexampleObj, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [hsup]
    simp only [F, statCounterexampleObj, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [hinf]
    simp only [F, statCounterexampleObj, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- Counterexample showing that `2 * F x ≥ F (x ⊔ y) + F (x ⊓ y)` can fail for `y ∈ unitCube 2 \ P`
when `x` is a stationary point over a strict down-closed convex subset `P ⊂ unitCube 2`. -/
theorem exists_counterexample_lemma7_outside_domain :
    ∃ (P : Set (Fin 2 → ℝ)) (F : (Fin 2 → ℝ) → ℝ) (x y : Fin 2 → ℝ),
      IsDownClosedConvexDomain P ∧ Continuous F ∧ Differentiable ℝ F ∧
      Optimization.IsDRSubmodularOn (unitCube 2) F ∧
      (∀ z ∈ unitCube 2, 0 ≤ F z) ∧ ¬ MonotoneOn F (unitCube 2) ∧
      IsStationaryPoint P F x ∧ y ∈ unitCube 2 ∧
      2 * F x < F (x ⊔ y) + F (x ⊓ y) := by
  obtain ⟨hP, hcont, hdiff, hdr, hnonneg, hnot_mono, hstat, hy, hFx, hFsup, hFinf⟩ :=
    statCounterexample_props
  refine ⟨reducedBox 2 (1 / 4), statCounterexampleObj, ![1 / 4, 1 / 4], ![1, 0],
    hP, hcont, hdiff, hdr, hnonneg, hnot_mono, hstat, hy, ?_⟩
  linarith

/-- Counterexample showing that the weighted stationary inequality
`γ * F (x ⊔ y) + (1 - γ) * F (x ⊓ y) ≤ F x` (`γ ∈ [0, 1 / 2]`) can fail for `y ∈ unitCube 2 \ P`
at `γ = 1 / 2`. -/
theorem exists_counterexample_lemma8_outside_domain :
    ∃ (P : Set (Fin 2 → ℝ)) (F : (Fin 2 → ℝ) → ℝ) (x y : Fin 2 → ℝ) (γ : ℝ),
      IsDownClosedConvexDomain P ∧ Continuous F ∧ Differentiable ℝ F ∧
      Optimization.IsDRSubmodularOn (unitCube 2) F ∧
      (∀ z ∈ unitCube 2, 0 ≤ F z) ∧ ¬ MonotoneOn F (unitCube 2) ∧
      IsStationaryPoint P F x ∧ y ∈ unitCube 2 ∧ γ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      F x < γ * F (x ⊔ y) + (1 - γ) * F (x ⊓ y) := by
  obtain ⟨hP, hcont, hdiff, hdr, hnonneg, hnot_mono, hstat, hy, hFx, hFsup, hFinf⟩ :=
    statCounterexample_props
  refine ⟨reducedBox 2 (1 / 4), statCounterexampleObj, ![1 / 4, 1 / 4], ![1, 0], 1 / 2,
    hP, hcont, hdiff, hdr, hnonneg, hnot_mono, hstat, hy, ⟨by norm_num, le_rfl⟩, ?_⟩
  linarith

end Papers.arxiv_2307_09616

end
