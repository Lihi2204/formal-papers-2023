module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, Jing Yuan, Twumasi
   Mensah-Boateng, "Achieving Long-term Fairness in Submodular Maximization through
   Randomization", arXiv:2304.04700v1, https://arxiv.org/abs/2304.04700. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.Compact

/-!
# Core Definitions for Long-Term Fair Submodular Maximization (`arXiv:2304.04700v1`)

This module defines the optimization problems, feasible regions, objectives, and multilinear
extension studied in Shaojie Tang, Jing Yuan, and Twumasi Mensah-Boateng,
*"Achieving Long-term Fairness in Submodular Maximization through Randomization"*
(`arXiv:2304.04700v1`), using `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and
`Cslib.Algorithms.Lean.Submodular.marginalGain` from `CslibFrontier`.

## Main definitions

- `feasibleSets`: the family `\mathcal{F} = {S ⊆ V | |S| ≤ b}` of cardinality-feasible subsets
  (Section 2, `main.tex:114`).
- `p0Objective`, `IsFeasibleP0`, `IsOptimalP0`: the randomized fair submodular maximization
  problem **P.0** (Section 2, `main.tex:121-129`).
- `IsOptimalCCMSM`: cardinality-constrained monotone submodular maximization
  (**Definition 1**, `main.tex:141-142`).
- `multilinearExt`, `multilinearMarginal`, `polytopeB`, `IsOptimalP1`: the multilinear extension
  `F(y)`, marginal utility `F(i | y) = F(e_i ∨ y) - F(y)`, polytope `B`, and relaxation **P.1**
  (Section 3, `main.tex:149-184`).
- `IsFeasibleP2`, `IsOptimalP2`, `IsFeasibleP3`, `IsOptimalP3`: the near-feasible deterministic
  problem **P.2** and its matroid relaxation **P.3** (Section 3.3, `main.tex:295-325`).
- `dualP0Objective`, `IsFeasibleDualP0`, `subMaxObjective`, `IsFeasiblePolyDualP0`,
  `IsFeasiblePolyP0`: the dual LP **Dual of P.0**, the separation problem `SubMax`
  (**Definition 2**, `main.tex:395-401`), and the polynomial-sized dual and primal LPs
  (Section 4, `main.tex:378-489`).

## Main results

- `exists_optimal_p0`: every feasible instance of **P.0** attains its maximum.
- `isCompact_polytopeB`: the relaxation polytope `B` is compact in `V → ℝ`.
-/

public section

namespace Papers.arxiv_2304_04700

open scoped BigOperators

/-- The family `\mathcal{F} = \{S \subseteq V \mid |S| \le b\}` of subsets meeting the hard
cardinality bound `b` (`main.tex:114`). -/
def feasibleSets (V : Type*) [Fintype V] (b : ℕ) : Finset (Finset V) :=
  Finset.univ.filter fun S : Finset V ↦ S.card ≤ b

section FeasibleP0

variable {V : Type*} [Fintype V]

@[simp]
theorem mem_feasibleSets {b : ℕ} {S : Finset V} :
    S ∈ feasibleSets V b ↔ S.card ≤ b := by
  simp [feasibleSets]

theorem empty_mem_feasibleSets (b : ℕ) : (∅ : Finset V) ∈ feasibleSets V b := by
  simp

theorem feasibleSets_nonempty (b : ℕ) : (feasibleSets V b).Nonempty :=
  ⟨∅, empty_mem_feasibleSets b⟩

/-- The expected utility objective `\sum_{S \in \mathcal{F}} x_S f(S)` of problem **P.0**
(`main.tex:122`). -/
def p0Objective (f : Finset V → ℝ) (b : ℕ) (x : Finset V → ℝ) : ℝ :=
  ∑ S ∈ feasibleSets V b, x S * f S

theorem p0Objective_eq_sum (f : Finset V → ℝ) (b : ℕ) (x : Finset V → ℝ) :
    p0Objective f b x = ∑ S ∈ feasibleSets V b, x S * f S := by
  rfl

/-- Continuity of the linear objective `p0Objective f b`. -/
@[fun_prop]
theorem continuous_p0Objective (f : Finset V → ℝ) (b : ℕ) :
    Continuous (p0Objective f b) := by
  unfold p0Objective
  fun_prop

variable {ι : Type*} [DecidableEq V]

/-- The expected number of selected items from group `V_t` under distribution `x`, namely
`\sum_{S \in \mathcal{F}} x_S |S \cap V_t|` (`main.tex:126`). -/
def expectedGroupCount (grp : Finset V) (b : ℕ) (x : Finset V → ℝ) : ℝ :=
  ∑ S ∈ feasibleSets V b, x S * ((S ∩ grp).card : ℝ)

theorem expectedGroupCount_eq_sum (grp : Finset V) (b : ℕ) (x : Finset V → ℝ) :
    expectedGroupCount grp b x = ∑ S ∈ feasibleSets V b, x S * ((S ∩ grp).card : ℝ) := by
  rfl

/-- Feasibility of a distribution `x` for problem **P.0** (`main.tex:121-129`): `x` assigns
probabilities in `[0, 1]` to sets in `\mathcal{F}` (and `0` outside `\mathcal{F}`), has total
mass at most `1`, and keeps the expected selection count in each group `groups t` within
`[α t, β t]`. -/
structure IsFeasibleP0 (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ)
    (x : Finset V → ℝ) : Prop where
  /-- Selection probabilities on feasible sets are non-negative. -/
  nonneg : ∀ S ∈ feasibleSets V b, 0 ≤ x S
  /-- Selection probabilities on feasible sets are at most `1`. -/
  le_one : ∀ S ∈ feasibleSets V b, x S ≤ 1
  /-- Entries outside `\mathcal{F}` vanish. -/
  support_subset : ∀ S, S ∉ feasibleSets V b → x S = 0
  /-- Total probability mass is at most `1`. -/
  sum_le_one : ∑ S ∈ feasibleSets V b, x S ≤ 1
  /-- Expected number of items from each group meets the lower fairness threshold `α t`. -/
  group_lower : ∀ t, α t ≤ expectedGroupCount (groups t) b x
  /-- Expected number of items from each group meets the upper fairness threshold `β t`. -/
  group_upper : ∀ t, expectedGroupCount (groups t) b x ≤ β t

/-- Optimality of a feasible distribution `x` for problem **P.0** (`main.tex:121-129`). -/
structure IsOptimalP0 (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ)
    (x : Finset V → ℝ) : Prop where
  /-- The solution is feasible for **P.0**. -/
  feasible : IsFeasibleP0 groups α β b x
  /-- Every feasible solution has objective value at most `p0Objective f b x`. -/
  ge_of_feasible : ∀ x', IsFeasibleP0 groups α β b x' →
    p0Objective f b x' ≤ p0Objective f b x

omit [Fintype V] in
/-- The deterministic distribution putting probability `1` on a single set `S` and `0` elsewhere. -/
def diracDist (S : Finset V) : Finset V → ℝ :=
  fun T ↦ if T = S then 1 else 0

omit [Fintype V] in
@[simp]
theorem diracDist_self (S : Finset V) : diracDist S S = 1 := by
  simp [diracDist]

omit [Fintype V] in
theorem diracDist_of_ne {S T : Finset V} (h : T ≠ S) : diracDist S T = 0 := by
  simp [diracDist, h]

omit [Fintype V] in
theorem diracDist_nonneg (S T : Finset V) : 0 ≤ diracDist S T := by
  unfold diracDist; split_ifs <;> norm_num

omit [Fintype V] in
theorem diracDist_le_one (S T : Finset V) : diracDist S T ≤ 1 := by
  unfold diracDist; split_ifs <;> norm_num

theorem sum_diracDist_feasibleSets {b : ℕ} {S : Finset V} (hS : S.card ≤ b) :
    ∑ T ∈ feasibleSets V b, diracDist S T = 1 := by
  have hmem : S ∈ feasibleSets V b := mem_feasibleSets.mpr hS
  simp [diracDist, hmem]

theorem p0Objective_diracDist {f : Finset V → ℝ} {b : ℕ} {S : Finset V} (hS : S.card ≤ b) :
    p0Objective f b (diracDist S) = f S := by
  have hmem : S ∈ feasibleSets V b := mem_feasibleSets.mpr hS
  simp [p0Objective, diracDist, hmem]

theorem expectedGroupCount_diracDist {grp : Finset V} {b : ℕ} {S : Finset V} (hS : S.card ≤ b) :
    expectedGroupCount grp b (diracDist S) = ((S ∩ grp).card : ℝ) := by
  have hmem : S ∈ feasibleSets V b := mem_feasibleSets.mpr hS
  simp [expectedGroupCount, diracDist, hmem]

/-- Continuity of `expectedGroupCount grp b`. -/
@[fun_prop]
theorem continuous_expectedGroupCount (grp : Finset V) (b : ℕ) :
    Continuous (expectedGroupCount grp b) := by
  unfold expectedGroupCount
  fun_prop

/-- The feasible region of **P.0** is compact in `Finset V → ℝ`. -/
theorem isCompact_feasibleP0 (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ) :
    IsCompact {x : Finset V → ℝ | IsFeasibleP0 groups α β b x} := by
  let box : Set (Finset V → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {x : Finset V → ℝ | IsFeasibleP0 groups α β b x} ⊆ box := by
    intro x hx S _
    by_cases hS : S ∈ feasibleSets V b
    · exact ⟨hx.nonneg S hS, hx.le_one S hS⟩
    · rw [hx.support_subset S hS]
      exact ⟨le_rfl, zero_le_one⟩
  refine hbox.of_isClosed_subset ?_ hsub
  have h1 : IsClosed {x : Finset V → ℝ | ∀ S ∈ feasibleSets V b, 0 ≤ x S} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_apply S)
  have h2 : IsClosed {x : Finset V → ℝ | ∀ S ∈ feasibleSets V b, x S ≤ 1} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply S) continuous_const
  have h3 : IsClosed {x : Finset V → ℝ | ∀ S, S ∉ feasibleSets V b → x S = 0} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply S) continuous_const
  have h4 : IsClosed {x : Finset V → ℝ | ∑ S ∈ feasibleSets V b, x S ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have h5 : IsClosed {x : Finset V → ℝ | ∀ t, α t ≤ expectedGroupCount (groups t) b x} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun t ↦
        isClosed_le continuous_const (continuous_expectedGroupCount (groups t) b)
  have h6 : IsClosed {x : Finset V → ℝ | ∀ t, expectedGroupCount (groups t) b x ≤ β t} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun t ↦
        isClosed_le (continuous_expectedGroupCount (groups t) b) continuous_const
  have heq : {x : Finset V → ℝ | IsFeasibleP0 groups α β b x} =
      {x | ∀ S ∈ feasibleSets V b, 0 ≤ x S} ∩
      {x | ∀ S ∈ feasibleSets V b, x S ≤ 1} ∩
      {x | ∀ S, S ∉ feasibleSets V b → x S = 0} ∩
      {x | ∑ S ∈ feasibleSets V b, x S ≤ 1} ∩
      {x | ∀ t, α t ≤ expectedGroupCount (groups t) b x} ∩
      {x | ∀ t, expectedGroupCount (groups t) b x ≤ β t} := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨⟨⟨⟨hx.nonneg, hx.le_one⟩, hx.support_subset⟩, hx.sum_le_one⟩, hx.group_lower⟩,
        hx.group_upper⟩
    · rintro ⟨⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩, h5'⟩, h6'⟩
      exact ⟨h1', h2', h3', h4', h5', h6'⟩
  rw [heq]
  exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6

/-- Whenever problem **P.0** is feasible, it admits an optimal solution `x*`. -/
theorem exists_optimal_p0 (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ)
    (hfeas : ∃ x, IsFeasibleP0 groups α β b x) :
    ∃ x, IsOptimalP0 f groups α β b x := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_feasibleP0 groups α β b).exists_isMaxOn hfeas
    (continuous_p0Objective f b).continuousOn
  exact ⟨x, hx, fun x' hx' ↦ hmax hx'⟩

end FeasibleP0

section CCMSM

/-- Optimality of a set `S` for the cardinality-constrained monotone submodular maximization
problem (`main.tex:141-142`). -/
structure IsOptimalCCMSM {V : Type*} (f : Finset V → ℝ) (b : ℕ) (S : Finset V) : Prop where
  /-- Cardinality feasibility `|S| ≤ b`. -/
  card_le : S.card ≤ b
  /-- Maximality over all subsets of cardinality at most `b`. -/
  ge_of_card_le : ∀ T : Finset V, T.card ≤ b → f T ≤ f S

/-- Every finite cardinality-constrained submodular maximization problem has an optimal set. -/
theorem exists_optimal_ccmsm {V : Type*} [Finite V] (f : Finset V → ℝ) (b : ℕ) :
    ∃ S : Finset V, IsOptimalCCMSM f b S := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (feasibleSets V b) f (feasibleSets_nonempty b)
  exact ⟨S, mem_feasibleSets.mp hS, fun T hT ↦ hmax T (mem_feasibleSets.mpr hT)⟩

end CCMSM

section MultilinearAndPolytope

/-- The multilinear extension `F(y) = \sum_{S \subseteq V} f(S) \prod_{i \in S} y_i
\prod_{i \notin S} (1 - y_i)` of a set function `f` (`main.tex:150`). -/
def multilinearExt {V : Type*} [Fintype V] [DecidableEq V]
    (f : Finset V → ℝ) (y : V → ℝ) : ℝ :=
  ∑ S : Finset V, f S * (∏ i ∈ S, y i) * (∏ i ∈ Sᶜ, (1 - y i))

theorem multilinearExt_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (f : Finset V → ℝ) (y : V → ℝ) :
    multilinearExt f y = ∑ S : Finset V, f S * (∏ i ∈ S, y i) * (∏ i ∈ Sᶜ, (1 - y i)) := by
  rfl

/-- Continuity of the multilinear extension `F(y)`. -/
@[fun_prop]
theorem continuous_multilinearExt {V : Type*} [Fintype V] [DecidableEq V] (f : Finset V → ℝ) :
    Continuous (multilinearExt f) := by
  unfold multilinearExt
  fun_prop

/-- The marginal utility `F(i | y) = F(e_i ∨ y) - F(y)` of item `i` at fractional vector `y`
in the continuous greedy algorithm (`main.tex:235`). For `y ∈ [0, 1]^V`, `e_i ∨ y` equals
`Function.update y i 1`. -/
def multilinearMarginal {V : Type*} [Fintype V] [DecidableEq V]
    (f : Finset V → ℝ) (y : V → ℝ) (i : V) : ℝ :=
  multilinearExt f (Function.update y i 1) - multilinearExt f y

theorem multilinearMarginal_eq_sub {V : Type*} [Fintype V] [DecidableEq V]
    (f : Finset V → ℝ) (y : V → ℝ) (i : V) :
    multilinearMarginal f y i = multilinearExt f (Function.update y i 1) - multilinearExt f y := by
  rfl

/-- The continuous relaxation polytope `B` of problem **P.1** (`main.tex:183`):
`y ∈ [0, 1]^V` satisfying `\alpha_t ≤ \sum_{i ∈ V_t} y_i ≤ \beta_t` for all `t` and
`\sum_t \sum_{i ∈ V_t} y_i ≤ b`. -/
def polytopeB {V ι : Type*} [Fintype ι] (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ) :
    Set (V → ℝ) :=
  {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
    (∀ t, α t ≤ ∑ i ∈ groups t, y i ∧ ∑ i ∈ groups t, y i ≤ β t) ∧
    ∑ t : ι, ∑ i ∈ groups t, y i ≤ (b : ℝ)}

theorem mem_polytopeB_iff {V ι : Type*} [Fintype ι] {groups : ι → Finset V} {α β : ι → ℝ}
    {b : ℕ} {y : V → ℝ} :
    y ∈ polytopeB groups α β b ↔
      (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      (∀ t, α t ≤ ∑ i ∈ groups t, y i ∧ ∑ i ∈ groups t, y i ≤ β t) ∧
      ∑ t : ι, ∑ i ∈ groups t, y i ≤ (b : ℝ) := by
  rfl

/-- The polytope `B` is convex. -/
theorem convex_polytopeB {V ι : Type*} [Fintype ι] (groups : ι → Finset V) (α β : ι → ℝ)
    (b : ℕ) : Convex ℝ (polytopeB groups α β b) := by
  intro y₁ hy₁ y₂ hy₂ a c ha hc hac
  refine ⟨fun i ↦ ?_, fun t ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · exact add_nonneg (mul_nonneg ha (hy₁.1 i).1) (mul_nonneg hc (hy₂.1 i).1)
    · calc a * y₁ i + c * y₂ i ≤ a * 1 + c * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hy₁.1 i).2 ha)
              (mul_le_mul_of_nonneg_left (hy₂.1 i).2 hc)
        _ = 1 := by simp [hac]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    constructor
    · calc α t = (a + c) * α t := by rw [hac, one_mul]
        _ = a * α t + c * α t := add_mul a c (α t)
        _ ≤ a * (∑ i ∈ groups t, y₁ i) + c * (∑ i ∈ groups t, y₂ i) :=
          add_le_add (mul_le_mul_of_nonneg_left (hy₁.2.1 t).1 ha)
            (mul_le_mul_of_nonneg_left (hy₂.2.1 t).1 hc)
    · calc a * (∑ i ∈ groups t, y₁ i) + c * (∑ i ∈ groups t, y₂ i)
          ≤ a * β t + c * β t :=
          add_le_add (mul_le_mul_of_nonneg_left (hy₁.2.1 t).2 ha)
            (mul_le_mul_of_nonneg_left (hy₂.2.1 t).2 hc)
        _ = (a + c) * β t := (add_mul a c (β t)).symm
        _ = β t := by rw [hac, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * (∑ t : ι, ∑ i ∈ groups t, y₁ i) + c * (∑ t : ι, ∑ i ∈ groups t, y₂ i)
        ≤ a * (b : ℝ) + c * (b : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁.2.2 ha) (mul_le_mul_of_nonneg_left hy₂.2.2 hc)
      _ = (a + c) * (b : ℝ) := (add_mul a c (b : ℝ)).symm
      _ = (b : ℝ) := by rw [hac, one_mul]

/-- The polytope `B` is compact in `V → ℝ`. -/
theorem isCompact_polytopeB {V ι : Type*} [Fintype ι] (groups : ι → Finset V) (α β : ι → ℝ)
    (b : ℕ) : IsCompact (polytopeB groups α β b) := by
  let box : Set (V → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : polytopeB groups α β b ⊆ box := fun y hy i _ ↦ hy.1 i
  refine hbox.of_isClosed_subset ?_ hsub
  have h1 : IsClosed {y : V → ℝ | ∀ i, 0 ≤ y i ∧ y i ≤ 1} := by
    simpa only [Set.ofPred_forall, Set.ofPred_and] using
      isClosed_iInter fun i ↦
        (isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_le (continuous_apply i) continuous_const)
  have h2 : IsClosed {y : V → ℝ | ∀ t, α t ≤ ∑ i ∈ groups t, y i ∧
      ∑ i ∈ groups t, y i ≤ β t} := by
    simpa only [Set.ofPred_forall, Set.ofPred_and] using
      isClosed_iInter fun t ↦
        (isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_le (by fun_prop) continuous_const)
  have h3 : IsClosed {y : V → ℝ | ∑ t : ι, ∑ i ∈ groups t, y i ≤ (b : ℝ)} :=
    isClosed_le (by fun_prop) continuous_const
  simpa only [polytopeB, Set.ofPred_and] using h1.inter (h2.inter h3)

/-- Optimality of a fractional vector `y` for problem **P.1** (`main.tex:158-166`). -/
structure IsOptimalP1 {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ) (y : V → ℝ) : Prop where
  /-- Membership in the polytope `B`. -/
  mem_B : y ∈ polytopeB groups α β b
  /-- Maximality of `F(y)` over all `y' ∈ B`. -/
  ge_of_mem_B : ∀ y' ∈ polytopeB groups α β b, multilinearExt f y' ≤ multilinearExt f y

/-- Whenever `polytopeB` is nonempty, problem **P.1** admits an optimal solution `y*`. -/
theorem exists_optimal_p1 {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ)
    (hne : (polytopeB groups α β b).Nonempty) :
    ∃ y, IsOptimalP1 f groups α β b y := by
  obtain ⟨y, hy, hmax⟩ := (isCompact_polytopeB groups α β b).exists_isMaxOn hne
    (continuous_multilinearExt f).continuousOn
  exact ⟨y, hy, fun y' hy' ↦ hmax hy'⟩

end MultilinearAndPolytope

section DeterministicAndDual

variable {V ι : Type*} [DecidableEq V]

/-- Feasibility of a deterministic set `S` for problem **P.2** (`main.tex:295-298`):
`|S| ≤ b` and `⌊α_t⌋ ≤ |S ∩ V_t| ≤ ⌈β_t⌉` for all `t`. -/
structure IsFeasibleP2 (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ) (S : Finset V) : Prop where
  /-- Hard cardinality constraint `|S| ≤ b`. -/
  card_le : S.card ≤ b
  /-- Near-feasible lower group bound `⌊α_t⌋ ≤ |S ∩ V_t|`. -/
  group_lower : ∀ t, ⌊α t⌋₊ ≤ (S ∩ groups t).card
  /-- Near-feasible upper group bound `|S ∩ V_t| ≤ ⌈β_t⌉`. -/
  group_upper : ∀ t, ((S ∩ groups t).card : ℤ) ≤ ⌈β t⌉

/-- Optimality of a deterministic set `S` for problem **P.2** (`main.tex:295-298`). -/
structure IsOptimalP2 (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ)
    (S : Finset V) : Prop where
  /-- Feasibility for **P.2**. -/
  feasible : IsFeasibleP2 groups α β b S
  /-- Maximality over all **P.2**-feasible sets. -/
  ge_of_feasible : ∀ T, IsFeasibleP2 groups α β b T → f T ≤ f S

/-- Feasibility of a set `S` for the matroid relaxation **P.3** (`main.tex:317-325`):
`|S ∩ V_t| ≤ ⌈β_t⌉` for all `t`, and `\sum_t max(⌊α_t⌋, |S ∩ V_t|) ≤ b`. -/
structure IsFeasibleP3 [Fintype ι] (groups : ι → Finset V) (α β : ι → ℝ) (b : ℕ)
    (S : Finset V) : Prop where
  /-- Upper group bound `|S ∩ V_t| ≤ ⌈β_t⌉`. -/
  group_upper : ∀ t, ((S ∩ groups t).card : ℤ) ≤ ⌈β t⌉
  /-- Combined lower-quota and cardinality budget `\sum_t max(⌊α_t⌋, |S ∩ V_t|) ≤ b`. -/
  sum_max_le : ∑ t : ι, max ⌊α t⌋₊ (S ∩ groups t).card ≤ b

/-- Optimality of a set `S` for problem **P.3** (`main.tex:317-325`). -/
structure IsOptimalP3 [Fintype ι] (f : Finset V → ℝ) (groups : ι → Finset V) (α β : ι → ℝ)
    (b : ℕ) (S : Finset V) : Prop where
  /-- Feasibility for **P.3**. -/
  feasible : IsFeasibleP3 groups α β b S
  /-- Maximality over all **P.3**-feasible sets. -/
  ge_of_feasible : ∀ T, IsFeasibleP3 groups α β b T → f T ≤ f S

/-- The dual LP objective `\sum_t (\beta_t u_t - \alpha_t z_t) + w` of **Dual of P.0**
(`main.tex:379`). -/
def dualP0Objective [Fintype ι] (α β : ι → ℝ) (z u : ι → ℝ) (w : ℝ) : ℝ :=
  (∑ t : ι, (β t * u t - α t * z t)) + w

theorem dualP0Objective_eq [Fintype ι] (α β : ι → ℝ) (z u : ι → ℝ) (w : ℝ) :
    dualP0Objective α β z u w = (∑ t : ι, (β t * u t - α t * z t)) + w := by
  rfl

/-- The `SubMax(z, u, b)` objective `f(S) + \sum_t |S \cap V_t| (z_t - u_t)`
(**Definition 2**, `main.tex:395-401`). -/
def subMaxObjective [Fintype ι] (f : Finset V → ℝ) (groups : ι → Finset V)
    (z u : ι → ℝ) (S : Finset V) : ℝ :=
  f S + ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t)

theorem subMaxObjective_eq [Fintype ι] (f : Finset V → ℝ) (groups : ι → Finset V)
    (z u : ι → ℝ) (S : Finset V) :
    subMaxObjective f groups z u S = f S + ∑ t : ι, ((S ∩ groups t).card : ℝ) * (z t - u t) := by
  rfl

/-- Feasibility of `(z, u, w)` for **Dual of P.0** (`main.tex:378-381`). -/
structure IsFeasibleDualP0 [Fintype V] [Fintype ι] (f : Finset V → ℝ) (groups : ι → Finset V)
    (b : ℕ) (z u : ι → ℝ) (w : ℝ) : Prop where
  /-- Non-negativity of lower-bound multipliers `z`. -/
  z_nonneg : ∀ t, 0 ≤ z t
  /-- Non-negativity of upper-bound multipliers `u`. -/
  u_nonneg : ∀ t, 0 ≤ u t
  /-- Non-negativity of the probability-constraint multiplier `w`. -/
  w_nonneg : 0 ≤ w
  /-- Dual inequality for every cardinality-feasible set `S ∈ \mathcal{F}`. -/
  dual_ineq : ∀ S ∈ feasibleSets V b, subMaxObjective f groups z u S ≤ w

/-- Feasibility of `(z, u, w)` for **Poly-sized Dual of P.0** restricted to a subfamily `F'`
(`main.tex:460-463`). -/
structure IsFeasiblePolyDualP0 [Fintype ι] (f : Finset V → ℝ) (groups : ι → Finset V)
    (F' : Finset (Finset V)) (z u : ι → ℝ) (w : ℝ) : Prop where
  /-- Non-negativity of `z`. -/
  z_nonneg : ∀ t, 0 ≤ z t
  /-- Non-negativity of `u`. -/
  u_nonneg : ∀ t, 0 ≤ u t
  /-- Non-negativity of `w`. -/
  w_nonneg : 0 ≤ w
  /-- Dual inequality restricted to sets `S ∈ F'`. -/
  dual_ineq : ∀ S ∈ F', subMaxObjective f groups z u S ≤ w

/-- Feasibility of a distribution `x` supported on a subfamily `F' ⊆ \mathcal{F}` for
**Poly-sized P.0** (`main.tex:480-488`). -/
structure IsFeasiblePolyP0 (groups : ι → Finset V) (α β : ι → ℝ)
    (F' : Finset (Finset V)) (x : Finset V → ℝ) : Prop where
  /-- Non-negativity on `F'`. -/
  nonneg : ∀ S ∈ F', 0 ≤ x S
  /-- Upper bound `x_S ≤ 1` on `F'`. -/
  le_one : ∀ S ∈ F', x S ≤ 1
  /-- Support contained in `F'`. -/
  support_subset : ∀ S, S ∉ F' → x S = 0
  /-- Total probability mass at most `1`. -/
  sum_le_one : ∑ S ∈ F', x S ≤ 1
  /-- Group lower bounds. -/
  group_lower : ∀ t, α t ≤ ∑ S ∈ F', x S * ((S ∩ groups t).card : ℝ)
  /-- Group upper bounds. -/
  group_upper : ∀ t, ∑ S ∈ F', x S * ((S ∩ groups t).card : ℝ) ≤ β t

/-- Any feasible solution of **Poly-sized P.0** on `F' ⊆ \mathcal{F}` is feasible for **P.0**
with the exact same objective value. -/
theorem IsFeasiblePolyP0.toFeasibleP0 [Fintype V] {groups : ι → Finset V} {α β : ι → ℝ} {b : ℕ}
    {F' : Finset (Finset V)} {x : Finset V → ℝ}
    (hsub : F' ⊆ feasibleSets V b) (hx : IsFeasiblePolyP0 groups α β F' x) :
    IsFeasibleP0 groups α β b x := by
  have hsum_eq : ∀ g : Finset V → ℝ, ∑ S ∈ feasibleSets V b, x S * g S = ∑ S ∈ F', x S * g S :=
    fun g ↦ (Finset.sum_subset hsub fun S _ hS ↦ by simp [hx.support_subset S hS]).symm
  refine ⟨fun S _ ↦ ?_, fun S _ ↦ ?_, fun S hS ↦ hx.support_subset S fun h ↦ hS (hsub h), ?_,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases hS : S ∈ F'
    · exact hx.nonneg S hS
    · simp [hx.support_subset S hS]
  · by_cases hS : S ∈ F'
    · exact hx.le_one S hS
    · simp [hx.support_subset S hS]
  · calc ∑ S ∈ feasibleSets V b, x S = ∑ S ∈ F', x S :=
          (Finset.sum_subset hsub fun S _ hS ↦ hx.support_subset S hS).symm
      _ ≤ 1 := hx.sum_le_one
  · simpa [expectedGroupCount, hsum_eq] using hx.group_lower t
  · simpa [expectedGroupCount, hsum_eq] using hx.group_upper t

/-- Objective equality when embedding a **Poly-sized P.0** solution into **P.0**. -/
theorem p0Objective_eq_sum_of_polyP0 [Fintype V] {f : Finset V → ℝ} {groups : ι → Finset V}
    {α β : ι → ℝ} {b : ℕ} {F' : Finset (Finset V)} {x : Finset V → ℝ}
    (hsub : F' ⊆ feasibleSets V b) (hx : IsFeasiblePolyP0 groups α β F' x) :
    p0Objective f b x = ∑ S ∈ F', x S * f S :=
  (Finset.sum_subset hsub fun S _ hS ↦ by simp [hx.support_subset S hS]).symm

end DeterministicAndDual

end Papers.arxiv_2304_04700
