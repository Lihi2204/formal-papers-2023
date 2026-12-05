module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael J. Neely, "A
   Two-Player Resource-Sharing Game with Asymmetric Information", arXiv:2306.08791 (v3),
   https://arxiv.org/abs/2306.08791. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Two-Player Asymmetric Resource-Sharing Games

This module defines the mathematical model of the two-player singleton stochastic resource-sharing
game with asymmetric information (`arXiv:2306.08791v3`, Sections 1–2 and 4):

- `ResourcePartition n`: four-way partition `(A, B, C, AB)` of `{0, ..., n - 1}` into resources
  observed only by player A, only by player B, by neither player, and by both players.
- `argMaxFin f`: canonical lowest-index maximizer of `f : Fin n → ℝ`.
- `StrategyA P`, `StrategyB P`: Borel-measurable randomized (and pure) strategies mapping uniform
  randomization and observed reward realizations to a chosen resource.
- `utilityA`, `utilityB`: realized per-player rewards (`W_k / 2` on collision, `W_k` otherwise).
- `condMeanReward`, `probA`, `rewardMassA`, `probB`, `rewardMassB`, `condUtilityA`,
  `condUtilityB`: conditional expectations given the commonly observed rewards `Z`.
- `worstCaseOmega`, `worstCaseObj`, `probSimplexSet`, `positiveSimplexSet`, `achievableSet`:
  worst-case expected utility objective `f`, probability simplex `I`, interior simplex `I^0`,
  and achievable moment set `G^A`.

## Main declarations

- `Papers.«arxiv-2306.08791».ResourcePartition`
- `Papers.«arxiv-2306.08791».argMaxFin`
- `Papers.«arxiv-2306.08791».StrategyA`, `Papers.«arxiv-2306.08791».StrategyB`
- `Papers.«arxiv-2306.08791».utilityA`, `Papers.«arxiv-2306.08791».utilityB`
- `Papers.«arxiv-2306.08791».condMeanReward`, `Papers.«arxiv-2306.08791».condUtilityA`,
  `Papers.«arxiv-2306.08791».condUtilityB`
- `Papers.«arxiv-2306.08791».worstCaseObj`, `Papers.«arxiv-2306.08791».probSimplexSet`,
  `Papers.«arxiv-2306.08791».achievableSet`

## Source correspondence

- `main_v3.tex` Section 2 (`Formulation`, Eqs. 1–11) and Section 4 (`Worst-Case Expected Utility`,
  Eqs. 16–27).
-/

public section

namespace Papers.arxiv_2306_08791

open MeasureTheory ProbabilityTheory Finset

/-! ### 1. Information Partition of Resources -/

/-- Four-way information partition `(A, B, C, AB)` of `n` resources:
`A` is observed only by player A, `B` only by player B, `C` by neither, and `AB` by both. -/
@[ext]
structure ResourcePartition (n : ℕ) where
  /-- Resources whose rewards are observed only by player A. -/
  A : Finset (Fin n)
  /-- Resources whose rewards are observed only by player B. -/
  B : Finset (Fin n)
  /-- Resources whose rewards are observed by neither player. -/
  C : Finset (Fin n)
  /-- Resources whose rewards are observed by both players. -/
  AB : Finset (Fin n)
  /-- `A` and `B` are disjoint. -/
  disjoint_AB : Disjoint A B
  /-- `A` and `C` are disjoint. -/
  disjoint_AC : Disjoint A C
  /-- `A` and `AB` are disjoint. -/
  disjoint_AAB : Disjoint A AB
  /-- `B` and `C` are disjoint. -/
  disjoint_BC : Disjoint B C
  /-- `B` and `AB` are disjoint. -/
  disjoint_BAB : Disjoint B AB
  /-- `C` and `AB` are disjoint. -/
  disjoint_CAB : Disjoint C AB
  /-- The four subsets partition all `n` resources. -/
  union_eq_univ : A ∪ B ∪ C ∪ AB = Finset.univ

namespace ResourcePartition

variable {n : ℕ} (P : ResourcePartition n)

/-- Complement `A^c = B ∪ C ∪ AB` of player A's privately observed resources. -/
def Ac : Finset (Fin n) := P.B ∪ P.C ∪ P.AB

/-- Complement `B^c = A ∪ C ∪ AB` of player B's privately observed resources. -/
def Bc : Finset (Fin n) := P.A ∪ P.C ∪ P.AB

theorem Ac_def : P.Ac = P.B ∪ P.C ∪ P.AB := (rfl)

theorem Bc_def : P.Bc = P.A ∪ P.C ∪ P.AB := (rfl)

theorem disjoint_A_Ac : Disjoint P.A P.Ac := by
  simp only [Ac_def, Finset.disjoint_union_right]
  exact ⟨⟨P.disjoint_AB, P.disjoint_AC⟩, P.disjoint_AAB⟩

theorem disjoint_B_Bc : Disjoint P.B P.Bc := by
  simp only [Bc_def, Finset.disjoint_union_right]
  exact ⟨⟨P.disjoint_AB.symm, P.disjoint_BC⟩, P.disjoint_BAB⟩

theorem disjoint_B_CAB : Disjoint P.B (P.C ∪ P.AB) := by
  simp only [Finset.disjoint_union_right]
  exact ⟨P.disjoint_BC, P.disjoint_BAB⟩

theorem disjoint_A_CAB : Disjoint P.A (P.C ∪ P.AB) := by
  simp only [Finset.disjoint_union_right]
  exact ⟨P.disjoint_AC, P.disjoint_AAB⟩

theorem union_A_Ac : P.A ∪ P.Ac = Finset.univ := by
  rw [Ac_def, ← P.union_eq_univ]
  ext x
  simp only [mem_union, or_assoc]

theorem union_B_Bc : P.B ∪ P.Bc = Finset.univ := by
  rw [Bc_def, ← P.union_eq_univ]
  ext x
  simp only [mem_union]
  tauto

@[simp]
theorem mem_Ac_iff {k : Fin n} : k ∈ P.Ac ↔ k ∉ P.A := by
  constructor
  · intro hk hA
    exact Finset.disjoint_left.mp P.disjoint_A_Ac hA hk
  · intro hA
    have hk : k ∈ P.A ∪ P.Ac := by rw [P.union_A_Ac]; exact Finset.mem_univ k
    exact (Finset.mem_union.mp hk).resolve_left hA

@[simp]
theorem mem_Bc_iff {k : Fin n} : k ∈ P.Bc ↔ k ∉ P.B := by
  constructor
  · intro hk hB
    exact Finset.disjoint_left.mp P.disjoint_B_Bc hB hk
  · intro hB
    have hk : k ∈ P.B ∪ P.Bc := by rw [P.union_B_Bc]; exact Finset.mem_univ k
    exact (Finset.mem_union.mp hk).resolve_left hB

/-- Splits a sum over `Fin n` into `A` and `A^c`. -/
theorem sum_eq_sum_A_add_sum_Ac {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ k : Fin n, f k = (∑ k ∈ P.A, f k) + ∑ k ∈ P.Ac, f k := by
  rw [← Finset.sum_union P.disjoint_A_Ac, P.union_A_Ac]

/-- Splits a sum over `Fin n` into `B` and `B^c`. -/
theorem sum_eq_sum_B_add_sum_Bc {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ k : Fin n, f k = (∑ k ∈ P.B, f k) + ∑ k ∈ P.Bc, f k := by
  rw [← Finset.sum_union P.disjoint_B_Bc, P.union_B_Bc]

/-- Splits a sum over `A^c` into `B` and `C ∪ AB`. -/
theorem sum_Ac_eq {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ k ∈ P.Ac, f k = (∑ k ∈ P.B, f k) + ∑ k ∈ P.C ∪ P.AB, f k := by
  rw [Ac_def, Finset.union_assoc, Finset.sum_union P.disjoint_B_CAB]

/-- Splits a sum over `B^c` into `A` and `C ∪ AB`. -/
theorem sum_Bc_eq {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ k ∈ P.Bc, f k = (∑ k ∈ P.A, f k) + ∑ k ∈ P.C ∪ P.AB, f k := by
  rw [Bc_def, Finset.union_assoc, Finset.sum_union P.disjoint_A_CAB]

/-- Splits a sum over `Fin n` across the four partition blocks `A`, `B`, `C`, `AB`. -/
theorem sum_four_blocks {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ k : Fin n, f k =
      (∑ k ∈ P.A, f k) + (∑ k ∈ P.B, f k) + (∑ k ∈ P.C, f k) + ∑ k ∈ P.AB, f k := by
  rw [P.sum_eq_sum_A_add_sum_Ac, P.sum_Ac_eq, Finset.sum_union P.disjoint_CAB]
  abel

/-- Cardinality decomposition `|A| + |A^c| = n`. -/
theorem card_A_add_card_Ac : P.A.card + P.Ac.card = n := by
  have h := P.sum_eq_sum_A_add_sum_Ac (fun _ ↦ (1 : ℕ))
  simpa using h.symm

end ResourcePartition

/-- Canonical contiguous partition of `a + b + c + d` resources into blocks of sizes
`a`, `b`, `c`, `d`, matching the paper's convention `[1:a]`, `[a+1:a+b]`, `[a+b+1:a+b+c]`,
and `[a+b+c+1:n]`. -/
def canonicalPartition (a b c d : ℕ) : ResourcePartition (a + b + c + d) where
  A := Finset.univ.filter fun k : Fin (a + b + c + d) ↦ k.val < a
  B := Finset.univ.filter fun k : Fin (a + b + c + d) ↦ a ≤ k.val ∧ k.val < a + b
  C := Finset.univ.filter fun k : Fin (a + b + c + d) ↦ a + b ≤ k.val ∧ k.val < a + b + c
  AB := Finset.univ.filter fun k : Fin (a + b + c + d) ↦ a + b + c ≤ k.val
  disjoint_AB := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  disjoint_AC := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  disjoint_AAB := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  disjoint_BC := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  disjoint_BAB := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  disjoint_CAB := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  union_eq_univ := by
    ext k
    have hk := k.isLt
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega

@[simp]
theorem canonicalPartition_A (a b c d : ℕ) :
    (canonicalPartition a b c d).A =
      Finset.univ.filter fun k : Fin (a + b + c + d) ↦ k.val < a := (rfl)

@[simp]
theorem canonicalPartition_B (a b c d : ℕ) :
    (canonicalPartition a b c d).B =
      Finset.univ.filter fun k : Fin (a + b + c + d) ↦ a ≤ k.val ∧ k.val < a + b := (rfl)

@[simp]
theorem canonicalPartition_C (a b c d : ℕ) :
    (canonicalPartition a b c d).C =
      Finset.univ.filter fun k : Fin (a + b + c + d) ↦ a + b ≤ k.val ∧ k.val < a + b + c := (rfl)

@[simp]
theorem canonicalPartition_AB (a b c d : ℕ) :
    (canonicalPartition a b c d).AB =
      Finset.univ.filter fun k : Fin (a + b + c + d) ↦ a + b + c ≤ k.val := (rfl)

/-! ### 2. Canonical Lowest-Index Maximizer on `Fin n` -/

/-- Set of indices achieving the maximum of `f : Fin n → ℝ`. -/
noncomputable def maximizerFinset {n : ℕ} (f : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ ∀ k : Fin n, f k ≤ f j

theorem maximizerFinset_nonempty {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (maximizerFinset f).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun k ↦ hj k (Finset.mem_univ k)⟩⟩

/-- Canonical lowest-index `arg max` over `Fin n` (`n ≠ 0`), returning the smallest index `j`
maximizing `f j`. -/
noncomputable def argMaxFin {n : ℕ} [NeZero n] (f : Fin n → ℝ) : Fin n :=
  Finset.min' (maximizerFinset f) (maximizerFinset_nonempty f)

theorem argMaxFin_def {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    argMaxFin f = Finset.min' (maximizerFinset f) (maximizerFinset_nonempty f) := (rfl)

/-- Every value `f k` is bounded above by `f (argMaxFin f)`. -/
theorem le_apply_argMaxFin {n : ℕ} [NeZero n] (f : Fin n → ℝ) (k : Fin n) :
    f k ≤ f (argMaxFin f) :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (maximizerFinset f) (maximizerFinset_nonempty f))).2 k

/-- If `k` maximizes `f`, then `argMaxFin f ≤ k` (tie-breaking by lowest index). -/
theorem argMaxFin_le_of_le {n : ℕ} [NeZero n] (f : Fin n → ℝ) {k : Fin n}
    (hk : ∀ j : Fin n, f j ≤ f k) : argMaxFin f ≤ k :=
  Finset.min'_le (maximizerFinset f) k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

/-- Characterization of `argMaxFin f = k`: `k` achieves the maximum and every strictly smaller
index achieves a strictly smaller value. -/
theorem argMaxFin_eq_iff {n : ℕ} [NeZero n] (f : Fin n → ℝ) (k : Fin n) :
    argMaxFin f = k ↔ (∀ j : Fin n, f j ≤ f k) ∧ ∀ j : Fin n, j < k → f j < f k := by
  constructor
  · rintro rfl
    refine ⟨le_apply_argMaxFin f, fun j hj ↦ ?_⟩
    by_contra! hle
    have hjmax : ∀ i : Fin n, f i ≤ f j := fun i ↦ (le_apply_argMaxFin f i).trans hle
    exact absurd (argMaxFin_le_of_le f hjmax) (not_le_of_gt hj)
  · rintro ⟨hmax, hlt⟩
    apply le_antisymm (argMaxFin_le_of_le f hmax)
    by_contra! hlt_arg
    exact absurd (le_apply_argMaxFin f k) (not_le_of_gt (hlt (argMaxFin f) hlt_arg))

/-- Measurability of `x ↦ argMaxFin (fun k ↦ f k x)` when each `f k` is measurable. -/
theorem measurable_argMaxFin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (f : Fin n → Ω → ℝ) (hf : ∀ k, Measurable (f k)) :
    Measurable fun ω ↦ argMaxFin (fun k ↦ f k ω) := by
  intro s _
  have hs : (fun ω ↦ argMaxFin (fun k ↦ f k ω)) ⁻¹' s =
      ⋃ k ∈ s, (fun ω ↦ argMaxFin (fun j ↦ f j ω)) ⁻¹' {k} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      exists_eq_right']
  rw [hs]
  refine MeasurableSet.biUnion (Set.toFinite s).countable fun k _ ↦ ?_
  have hfiber : (fun ω ↦ argMaxFin (fun j ↦ f j ω)) ⁻¹' {k} =
      (⋂ j : Fin n, {ω | f j ω ≤ f k ω}) ∩
        ⋂ j : Fin n, ⋂ (_ : j < k), {ω | f j ω < f k ω} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, argMaxFin_eq_iff]
  rw [hfiber]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun j ↦ measurableSet_le (hf j) (hf k))
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hf j) (hf k))

/-! ### 3. Strategies, Actions, and Realized Payoffs -/

/-- Borel-measurable strategy for player A, mapping `(u^A, X_A, Z)` to a resource in `Fin n`. -/
@[ext]
structure StrategyA {n : ℕ} (P : ResourcePartition n) where
  /-- Underlying measurable decision map. -/
  toFun : ℝ → (P.A → ℝ) → (P.AB → ℝ) → Fin n
  /-- Joint Borel measurability in `(u^A, X_A, Z)`. -/
  measurable_toFun :
    Measurable (fun p : ℝ × (P.A → ℝ) × (P.AB → ℝ) ↦ toFun p.1 p.2.1 p.2.2)

instance {n : ℕ} (P : ResourcePartition n) :
    CoeFun (StrategyA P) (fun _ ↦ ℝ → (P.A → ℝ) → (P.AB → ℝ) → Fin n) where
  coe := StrategyA.toFun

/-- Borel-measurable strategy for player B, mapping `(u^B, Y_B, Z)` to a resource in `Fin n`. -/
@[ext]
structure StrategyB {n : ℕ} (P : ResourcePartition n) where
  /-- Underlying measurable decision map. -/
  toFun : ℝ → (P.B → ℝ) → (P.AB → ℝ) → Fin n
  /-- Joint Borel measurability in `(u^B, Y_B, Z)`. -/
  measurable_toFun :
    Measurable (fun p : ℝ × (P.B → ℝ) × (P.AB → ℝ) ↦ toFun p.1 p.2.1 p.2.2)

instance {n : ℕ} (P : ResourcePartition n) :
    CoeFun (StrategyB P) (fun _ ↦ ℝ → (P.B → ℝ) → (P.AB → ℝ) → Fin n) where
  coe := StrategyB.toFun

/-- A strategy for player A is pure if it does not depend on the randomization variable `u^A`. -/
def IsPureStrategyA {n : ℕ} {P : ResourcePartition n} (g : StrategyA P) : Prop :=
  ∀ u₁ u₂ x z, g u₁ x z = g u₂ x z

/-- Logical characterization of `IsPureStrategyA`. -/
@[simp]
theorem isPureStrategyA_iff {n : ℕ} {P : ResourcePartition n} {g : StrategyA P} :
    IsPureStrategyA g ↔ ∀ u₁ u₂ x z, g u₁ x z = g u₂ x z := Iff.rfl

/-- A strategy for player B is pure if it does not depend on the randomization variable `u^B`. -/
def IsPureStrategyB {n : ℕ} {P : ResourcePartition n} (g : StrategyB P) : Prop :=
  ∀ u₁ u₂ y z, g u₁ y z = g u₂ y z

/-- Logical characterization of `IsPureStrategyB`. -/
@[simp]
theorem isPureStrategyB_iff {n : ℕ} {P : ResourcePartition n} {g : StrategyB P} :
    IsPureStrategyB g ↔ ∀ u₁ u₂ y z, g u₁ y z = g u₂ y z := Iff.rfl

/-- Constructs a pure strategy for player A from a measurable function of `(X_A, Z)`. -/
def StrategyA.ofPure {n : ℕ} (P : ResourcePartition n)
    (f : (P.A → ℝ) → (P.AB → ℝ) → Fin n)
    (hf : Measurable (fun p : (P.A → ℝ) × (P.AB → ℝ) ↦ f p.1 p.2)) : StrategyA P where
  toFun := fun _ x z ↦ f x z
  measurable_toFun := hf.comp measurable_snd

/-- Constructs a pure strategy for player B from a measurable function of `(Y_B, Z)`. -/
def StrategyB.ofPure {n : ℕ} (P : ResourcePartition n)
    (f : (P.B → ℝ) → (P.AB → ℝ) → Fin n)
    (hf : Measurable (fun p : (P.B → ℝ) × (P.AB → ℝ) ↦ f p.1 p.2)) : StrategyB P where
  toFun := fun _ y z ↦ f y z
  measurable_toFun := hf.comp measurable_snd

@[simp]
theorem StrategyA.ofPure_apply {n : ℕ} (P : ResourcePartition n)
    (f : (P.A → ℝ) → (P.AB → ℝ) → Fin n)
    (hf : Measurable (fun p : (P.A → ℝ) × (P.AB → ℝ) ↦ f p.1 p.2))
    (u : ℝ) (x : P.A → ℝ) (z : P.AB → ℝ) :
    StrategyA.ofPure P f hf u x z = f x z := (rfl)

@[simp]
theorem StrategyB.ofPure_apply {n : ℕ} (P : ResourcePartition n)
    (f : (P.B → ℝ) → (P.AB → ℝ) → Fin n)
    (hf : Measurable (fun p : (P.B → ℝ) × (P.AB → ℝ) ↦ f p.1 p.2))
    (u : ℝ) (y : P.B → ℝ) (z : P.AB → ℝ) :
    StrategyB.ofPure P f hf u y z = f y z := (rfl)

theorem isPureStrategyA_ofPure {n : ℕ} (P : ResourcePartition n)
    (f : (P.A → ℝ) → (P.AB → ℝ) → Fin n)
    (hf : Measurable (fun p : (P.A → ℝ) × (P.AB → ℝ) ↦ f p.1 p.2)) :
    IsPureStrategyA (StrategyA.ofPure P f hf) :=
  fun _ _ _ _ ↦ rfl

theorem isPureStrategyB_ofPure {n : ℕ} (P : ResourcePartition n)
    (f : (P.B → ℝ) → (P.AB → ℝ) → Fin n)
    (hf : Measurable (fun p : (P.B → ℝ) × (P.AB → ℝ) ↦ f p.1 p.2)) :
    IsPureStrategyB (StrategyB.ofPure P f hf) :=
  fun _ _ _ _ ↦ rfl

/-- Resource selection `α^A(ω) = g^A(U^A(ω), X(ω), Z(ω))` for player A. -/
def actionA {n : ℕ} {Ω : Type*} {P : ResourcePartition n}
    (gA : StrategyA P) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ) (ω : Ω) : Fin n :=
  gA (UA ω) (fun k : P.A ↦ W k.1 ω) (fun k : P.AB ↦ W k.1 ω)

/-- Resource selection `α^B(ω) = g^B(U^B(ω), Y(ω), Z(ω))` for player B. -/
def actionB {n : ℕ} {Ω : Type*} {P : ResourcePartition n}
    (gB : StrategyB P) (W : Fin n → Ω → ℝ) (UB : Ω → ℝ) (ω : Ω) : Fin n :=
  gB (UB ω) (fun k : P.B ↦ W k.1 ω) (fun k : P.AB ↦ W k.1 ω)

@[simp]
theorem actionA_apply {n : ℕ} {Ω : Type*} {P : ResourcePartition n}
    (gA : StrategyA P) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ) (ω : Ω) :
    actionA gA W UA ω = gA (UA ω) (fun k : P.A ↦ W k.1 ω) (fun k : P.AB ↦ W k.1 ω) := (rfl)

@[simp]
theorem actionB_apply {n : ℕ} {Ω : Type*} {P : ResourcePartition n}
    (gB : StrategyB P) (W : Fin n → Ω → ℝ) (UB : Ω → ℝ) (ω : Ω) :
    actionB gB W UB ω = gB (UB ω) (fun k : P.B ↦ W k.1 ω) (fun k : P.AB ↦ W k.1 ω) := (rfl)

/-- Realized utility `R^A` of player A: `W_k / 2` if both choose `k`, `W_{α^A}` otherwise. -/
noncomputable def utilityA {n : ℕ} {Ω : Type*} (W : Fin n → Ω → ℝ)
    (αA αB : Ω → Fin n) (ω : Ω) : ℝ :=
  ∑ k : Fin n, W k ω *
    ((if αA ω = k then (1 : ℝ) else 0) -
      (1 / 2 : ℝ) * (if αA ω = k then 1 else 0) * (if αB ω = k then 1 else 0))

/-- Realized utility `R^B` of player B: `W_k / 2` if both choose `k`, `W_{α^B}` otherwise. -/
noncomputable def utilityB {n : ℕ} {Ω : Type*} (W : Fin n → Ω → ℝ)
    (αA αB : Ω → Fin n) (ω : Ω) : ℝ :=
  ∑ k : Fin n, W k ω *
    ((if αB ω = k then (1 : ℝ) else 0) -
      (1 / 2 : ℝ) * (if αA ω = k then 1 else 0) * (if αB ω = k then 1 else 0))

theorem utilityA_def {n : ℕ} {Ω : Type*} (W : Fin n → Ω → ℝ) (αA αB : Ω → Fin n) (ω : Ω) :
    utilityA W αA αB ω = ∑ k : Fin n, W k ω *
      ((if αA ω = k then (1 : ℝ) else 0) -
        (1 / 2 : ℝ) * (if αA ω = k then 1 else 0) * (if αB ω = k then 1 else 0)) := (rfl)

theorem utilityB_def {n : ℕ} {Ω : Type*} (W : Fin n → Ω → ℝ) (αA αB : Ω → Fin n) (ω : Ω) :
    utilityB W αA αB ω = ∑ k : Fin n, W k ω *
      ((if αB ω = k then (1 : ℝ) else 0) -
        (1 / 2 : ℝ) * (if αA ω = k then 1 else 0) * (if αB ω = k then 1 else 0)) := (rfl)

/-- Equivalent pointwise form of `utilityA`: `W (αA ω) ω / 2` on collision, `W (αA ω) ω`
otherwise. -/
theorem utilityA_eq_ite {n : ℕ} {Ω : Type*} (W : Fin n → Ω → ℝ) (αA αB : Ω → Fin n) (ω : Ω) :
    utilityA W αA αB ω =
      if αA ω = αB ω then W (αA ω) ω / 2 else W (αA ω) ω := by
  rw [utilityA_def]
  have hterm : ∀ k : Fin n, W k ω *
      ((if αA ω = k then (1 : ℝ) else 0) -
        (1 / 2 : ℝ) * (if αA ω = k then 1 else 0) * (if αB ω = k then 1 else 0)) =
      if k = αA ω then (if αA ω = αB ω then W (αA ω) ω / 2 else W (αA ω) ω) else 0 := by
    intro k
    by_cases hA : αA ω = k
    · rw [← hA]
      by_cases hAB : αA ω = αB ω
      · have hBA : αB ω = αA ω := hAB.symm
        split_ifs <;> ring
      · have hBA : αB ω ≠ αA ω := fun h ↦ hAB h.symm
        split_ifs <;> ring
    · have hkA : k ≠ αA ω := fun h ↦ hA h.symm
      split_ifs <;> ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']
  simp

/-- Equivalent pointwise form of `utilityB`: `W (αB ω) ω / 2` on collision, `W (αB ω) ω`
otherwise. -/
theorem utilityB_eq_ite {n : ℕ} {Ω : Type*} (W : Fin n → Ω → ℝ) (αA αB : Ω → Fin n) (ω : Ω) :
    utilityB W αA αB ω =
      if αA ω = αB ω then W (αB ω) ω / 2 else W (αB ω) ω := by
  rw [utilityB_def]
  have hterm : ∀ k : Fin n, W k ω *
      ((if αB ω = k then (1 : ℝ) else 0) -
        (1 / 2 : ℝ) * (if αA ω = k then 1 else 0) * (if αB ω = k then 1 else 0)) =
      if k = αB ω then (if αA ω = αB ω then W (αB ω) ω / 2 else W (αB ω) ω) else 0 := by
    intro k
    by_cases hB : αB ω = k
    · rw [← hB]
      by_cases hAB : αA ω = αB ω
      · split_ifs <;> ring
      · split_ifs <;> ring
    · have hkB : k ≠ αB ω := fun h ↦ hB h.symm
      split_ifs <;> ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']
  simp

/-! ### 4. Conditional Quantities Given Commonly Observed Rewards `Z` -/

/-- Joint family `(W_0, ..., W_{n-1}, U^A, U^B)` indexed by `Fin (n + 2)` for mutual
independence hypotheses. -/
def jointRV {n : ℕ} {Ω : Type*} (W : Fin n → Ω → ℝ) (UA UB : Ω → ℝ) :
    Fin (n + 2) → Ω → ℝ
  | ⟨i, _⟩ =>
    if h : i < n then W ⟨i, h⟩
    else if i = n then UA
    else UB

@[simp]
theorem jointRV_of_lt {n : ℕ} {Ω : Type*} (W : Fin n → Ω → ℝ) (UA UB : Ω → ℝ)
    (k : Fin n) :
    jointRV W UA UB ⟨k.1, by omega⟩ = W k := by
  rw [jointRV]
  split_ifs with h
  · rfl
  · exact absurd k.isLt h
  · exact absurd k.isLt h

@[simp]
theorem jointRV_left {n : ℕ} {Ω : Type*} (W : Fin n → Ω → ℝ) (UA UB : Ω → ℝ) :
    jointRV W UA UB ⟨n, by omega⟩ = UA := by
  rw [jointRV]
  split_ifs <;> try omega
  rfl

@[simp]
theorem jointRV_right {n : ℕ} {Ω : Type*} (W : Fin n → Ω → ℝ) (UA UB : Ω → ℝ) :
    jointRV W UA UB ⟨n + 1, by omega⟩ = UB := by
  rw [jointRV]
  split_ifs <;> try omega
  rfl

/-- Predicate expressing that `U` is uniformly distributed on `[0, 1)`. -/
def IsUniformUnit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (U : Ω → ℝ) : Prop :=
  μ.map U = volume.restrict (Set.Ico (0 : ℝ) 1)

theorem isUniformUnit_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → ℝ} :
    IsUniformUnit μ U ↔ μ.map U = volume.restrict (Set.Ico (0 : ℝ) 1) := Iff.rfl

/-- Conditional mean reward `E_k = E[W_k | Z]` for a fixed realization `z : P.AB → ℝ` of `Z`:
`E_k = z_k` for `k ∈ AB`, and `E_k = E[W_k]` for `k ∉ AB`. -/
noncomputable def condMeanReward {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)
    (z : P.AB → ℝ) (k : Fin n) : ℝ :=
  if hk : k ∈ P.AB then z ⟨k, hk⟩ else ∫ ω, W k ω ∂μ

theorem condMeanReward_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)
    (z : P.AB → ℝ) (k : Fin n) :
    condMeanReward P μ W z k =
      if hk : k ∈ P.AB then z ⟨k, hk⟩ else ∫ ω, W k ω ∂μ := (rfl)

@[simp]
theorem condMeanReward_of_mem_AB {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)
    (z : P.AB → ℝ) {k : Fin n} (hk : k ∈ P.AB) :
    condMeanReward P μ W z k = z ⟨k, hk⟩ := by
  rw [condMeanReward_def]
  split_ifs
  rfl

@[simp]
theorem condMeanReward_of_notMem_AB {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)
    (z : P.AB → ℝ) {k : Fin n} (hk : k ∉ P.AB) :
    condMeanReward P μ W z k = ∫ ω, W k ω ∂μ := by
  rw [condMeanReward_def]
  split_ifs
  rfl

theorem condMeanReward_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ}
    (hW : ∀ k ω, 0 ≤ W k ω) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (k : Fin n) :
    0 ≤ condMeanReward P μ W z k := by
  by_cases hk : k ∈ P.AB
  · rw [condMeanReward_of_mem_AB _ _ _ _ hk]; exact hz ⟨k, hk⟩
  · rw [condMeanReward_of_notMem_AB _ _ _ _ hk]
    exact integral_nonneg (hW k)

/-- Conditional choice probability `p^A_k = P(α^A = k | Z = z)` for player A. -/
noncomputable def probA {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) : ℝ :=
  ∫ ω, (if gA (UA ω) (fun j : P.A ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ

/-- Conditional reward-weighted choice mass `q^A_k = E[W_k 1_{α^A = k} | Z = z]` for player A. -/
noncomputable def rewardMassA {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) : ℝ :=
  ∫ ω, W k ω * (if gA (UA ω) (fun j : P.A ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ

/-- Conditional choice probability `p^B_k = P(α^B = k | Z = z)` for player B. -/
noncomputable def probB {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UB : Ω → ℝ)
    (gB : StrategyB P) (z : P.AB → ℝ) (k : Fin n) : ℝ :=
  ∫ ω, (if gB (UB ω) (fun j : P.B ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ

/-- Conditional reward-weighted choice mass `q^B_k = E[W_k 1_{α^B = k} | Z = z]` for player B. -/
noncomputable def rewardMassB {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UB : Ω → ℝ)
    (gB : StrategyB P) (z : P.AB → ℝ) (k : Fin n) : ℝ :=
  ∫ ω, W k ω * (if gB (UB ω) (fun j : P.B ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ

theorem probA_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) :
    probA P μ W UA gA z k =
      ∫ ω, (if gA (UA ω) (fun j : P.A ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ := (rfl)

theorem rewardMassA_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (z : P.AB → ℝ) (k : Fin n) :
    rewardMassA P μ W UA gA z k =
      ∫ ω, W k ω * (if gA (UA ω) (fun j : P.A ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ := (rfl)

theorem probB_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UB : Ω → ℝ)
    (gB : StrategyB P) (z : P.AB → ℝ) (k : Fin n) :
    probB P μ W UB gB z k =
      ∫ ω, (if gB (UB ω) (fun j : P.B ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ := (rfl)

theorem rewardMassB_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UB : Ω → ℝ)
    (gB : StrategyB P) (z : P.AB → ℝ) (k : Fin n) :
    rewardMassB P μ W UB gB z k =
      ∫ ω, W k ω * (if gB (UB ω) (fun j : P.B ↦ W j.1 ω) z = k then (1 : ℝ) else 0) ∂μ := (rfl)

/-- Conditional expected utility `E[R^A(g^A, g^B) | Z = z]` for player A. -/
noncomputable def condUtilityA {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA UB : Ω → ℝ)
    (gA : StrategyA P) (gB : StrategyB P) (z : P.AB → ℝ) : ℝ :=
  let pA := probA P μ W UA gA z
  let qA := rewardMassA P μ W UA gA z
  let pB := probB P μ W UB gB z
  let qB := rewardMassB P μ W UB gB z
  let E := condMeanReward P μ W z
  (∑ k ∈ P.A, qA k) + (∑ k ∈ P.Ac, E k * pA k) -
    (1 / 2 : ℝ) * ((∑ k ∈ P.A, qA k * pB k) + (∑ k ∈ P.B, pA k * qB k) +
      ∑ k ∈ P.C ∪ P.AB, E k * pA k * pB k)

/-- Conditional expected utility `E[R^B(g^A, g^B) | Z = z]` for player B. -/
noncomputable def condUtilityB {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA UB : Ω → ℝ)
    (gA : StrategyA P) (gB : StrategyB P) (z : P.AB → ℝ) : ℝ :=
  let pA := probA P μ W UA gA z
  let qA := rewardMassA P μ W UA gA z
  let pB := probB P μ W UB gB z
  let qB := rewardMassB P μ W UB gB z
  let E := condMeanReward P μ W z
  (∑ k ∈ P.B, qB k) + (∑ k ∈ P.Bc, E k * pB k) -
    (1 / 2 : ℝ) * ((∑ k ∈ P.A, qA k * pB k) + (∑ k ∈ P.B, pA k * qB k) +
      ∑ k ∈ P.C ∪ P.AB, E k * pA k * pB k)

theorem condUtilityA_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA UB : Ω → ℝ)
    (gA : StrategyA P) (gB : StrategyB P) (z : P.AB → ℝ) :
    condUtilityA P μ W UA UB gA gB z =
      (∑ k ∈ P.A, rewardMassA P μ W UA gA z k) +
        (∑ k ∈ P.Ac, condMeanReward P μ W z k * probA P μ W UA gA z k) -
        (1 / 2 : ℝ) * ((∑ k ∈ P.A, rewardMassA P μ W UA gA z k * probB P μ W UB gB z k) +
          (∑ k ∈ P.B, probA P μ W UA gA z k * rewardMassB P μ W UB gB z k) +
          ∑ k ∈ P.C ∪ P.AB,
            condMeanReward P μ W z k * probA P μ W UA gA z k * probB P μ W UB gB z k) := (rfl)

theorem condUtilityB_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA UB : Ω → ℝ)
    (gA : StrategyA P) (gB : StrategyB P) (z : P.AB → ℝ) :
    condUtilityB P μ W UA UB gA gB z =
      (∑ k ∈ P.B, rewardMassB P μ W UB gB z k) +
        (∑ k ∈ P.Bc, condMeanReward P μ W z k * probB P μ W UB gB z k) -
        (1 / 2 : ℝ) * ((∑ k ∈ P.A, rewardMassA P μ W UA gA z k * probB P μ W UB gB z k) +
          (∑ k ∈ P.B, probA P μ W UA gA z k * rewardMassB P μ W UB gB z k) +
          ∑ k ∈ P.C ∪ P.AB,
            condMeanReward P μ W z k * probA P μ W UA gA z k * probB P μ W UB gB z k) := (rfl)

/-! ### 5. Worst-Case Objective, Probability Simplex, and Achievable Moment Set -/

/-- Random weight `Ω_k` appearing in the worst-case expected utility objective:
`1` for `k ∈ A`, `W_k` for `k ∈ B`, and `E_k` for `k ∈ C ∪ AB`. -/
noncomputable def worstCaseOmega {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)
    (z : P.AB → ℝ) (k : Fin n) (ω : Ω) : ℝ :=
  if k ∈ P.A then 1 else if k ∈ P.B then W k ω else condMeanReward P μ W z k

theorem worstCaseOmega_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)
    (z : P.AB → ℝ) (k : Fin n) (ω : Ω) :
    worstCaseOmega P μ W z k ω =
      if k ∈ P.A then 1 else if k ∈ P.B then W k ω else condMeanReward P μ W z k := (rfl)

@[simp]
theorem worstCaseOmega_of_mem_A {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)
    (z : P.AB → ℝ) {k : Fin n} (hk : k ∈ P.A) (ω : Ω) :
    worstCaseOmega P μ W z k ω = 1 := by
  rw [worstCaseOmega_def]
  split_ifs
  rfl

@[simp]
theorem worstCaseOmega_of_mem_B {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)
    (z : P.AB → ℝ) {k : Fin n} (hk : k ∈ P.B) (ω : Ω) :
    worstCaseOmega P μ W z k ω = W k ω := by
  have hnotA : k ∉ P.A := Finset.disjoint_right.mp P.disjoint_AB hk
  rw [worstCaseOmega_def]
  split_ifs
  rfl

@[simp]
theorem worstCaseOmega_of_mem_CAB {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)
    (z : P.AB → ℝ) {k : Fin n} (hk : k ∈ P.C ∪ P.AB) (ω : Ω) :
    worstCaseOmega P μ W z k ω = condMeanReward P μ W z k := by
  have hnotA : k ∉ P.A := Finset.disjoint_right.mp P.disjoint_A_CAB hk
  have hnotB : k ∉ P.B := Finset.disjoint_right.mp P.disjoint_B_CAB hk
  rw [worstCaseOmega_def]
  split_ifs
  rfl

/-- Worst-case expected utility objective `f(x)` for player A:
`f(x) = ∑_{j ∈ A} x_j + ∑_{j ∈ A^c} E_j x_j - (1/2) E[max_{1 ≤ j ≤ n} Ω_j x_j | Z = z]`. -/
noncomputable def worstCaseObj {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)
    (z : P.AB → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ j ∈ P.A, x j) + (∑ j ∈ P.Ac, condMeanReward P μ W z j * x j) -
    (1 / 2 : ℝ) * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * x j) ∂μ

theorem worstCaseObj_def {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ)
    (z : P.AB → ℝ) (x : Fin n → ℝ) :
    worstCaseObj P μ W z x =
      (∑ j ∈ P.A, x j) + (∑ j ∈ P.Ac, condMeanReward P μ W z j * x j) -
        (1 / 2 : ℝ) * ∫ ω, Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * x j) ∂μ := (rfl)

/-- The `n`-dimensional probability simplex `{p ∈ ℝ^n | IsProbDist p}`. -/
def probSimplexSet (n : ℕ) : Set (Fin n → ℝ) :=
  {p | IsProbDist p}

/-- The strictly positive probability simplex `{p ∈ probSimplexSet n | ∀ k, 0 < p_k}`. -/
def positiveSimplexSet (n : ℕ) : Set (Fin n → ℝ) :=
  {p | p ∈ probSimplexSet n ∧ ∀ k : Fin n, 0 < p k}

@[simp]
theorem mem_probSimplexSet_iff {n : ℕ} {p : Fin n → ℝ} :
    p ∈ probSimplexSet n ↔ IsProbDist p := Iff.rfl

@[simp]
theorem mem_positiveSimplexSet_iff {n : ℕ} {p : Fin n → ℝ} :
    p ∈ positiveSimplexSet n ↔ IsProbDist p ∧ ∀ k : Fin n, 0 < p k := Iff.rfl

/-- Achievable moment set for player A conditioned on `Z = z`:
pairs `(q, p)` realized by some Borel-measurable strategy `g^A : StrategyA P`. -/
def achievableSet {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (z : P.AB → ℝ) : Set ((P.A → ℝ) × (Fin n → ℝ)) :=
  {qp | ∃ gA : StrategyA P,
    (∀ k : Fin n, qp.2 k = probA P μ W UA gA z k) ∧
    (∀ k : P.A, qp.1 k = rewardMassA P μ W UA gA z k.1)}

theorem mem_achievableSet_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (z : P.AB → ℝ) (qp : (P.A → ℝ) × (Fin n → ℝ)) :
    qp ∈ achievableSet P μ W UA z ↔ ∃ gA : StrategyA P,
      (∀ k : Fin n, qp.2 k = probA P μ W UA gA z k) ∧
      (∀ k : P.A, qp.1 k = rewardMassA P μ W UA gA z k.1) := Iff.rfl

end Papers.arxiv_2306_08791
