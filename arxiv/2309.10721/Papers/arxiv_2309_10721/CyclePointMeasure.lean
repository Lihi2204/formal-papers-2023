module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Galganov, Andrii Ilienko, "Short
   cycles of random permutations with cycle weights: point processes approach",
   arXiv:2309.10721, https://arxiv.org/abs/2309.10721, DOI:
   https://doi.org/10.1016/j.spl.2024.110169. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2309_10721.CycleSpace
public import Papers.arxiv_2309_10721.CycleWeightModels

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Positivity

/-!
# Cycle Point Measures, Rectangular Level Boxes, and Lattice-Point Limits

Construction of the finite-$n$ cycle point measure $\Psi_n$ (`\eqref{eq:Psin}`) on `CycleSpace`,
its single-level restriction $\Psi_n^{(k)}$ on `CycleLevel k`, and the Jordan-measure / dyadic grid
approximation lemmas needed for falling-factorial moment convergence in Theorem `\ref{th:main}`.

## Main declarations

- `cycleWeightedProbMeasure`: bundled `ProbabilityMeasure` for
  `\eqref{eq:dist}` when `0 < cycleWeightNorm θ n`.
- `normCyclePoint`, `normCycleSpace`: normalized coordinates
  $(i_1 / n, \dots, i_k / n) \in \mathbb{X}_k \subseteq \mathbb{X}$.
- `cycleLevelPointMeasure`, `cyclePointMeasure`: finite-$n$
  point measures $\Psi_n^{(k)}$ and $\Psi_n$ (`\eqref{eq:Psin}`), mass evaluations,
  and measurability.
- `IsCubeInterval`, `IsLevelBox`,
  `exists_disjoint_isLevelBox_partition`,
  `tendsto_card_levelBox_div_pow`,
  `cycleLevelMeasure_real_of_isLevelBox`: single-level rectangular box partitions
  of compactly supported test functions and $L^1$ dominated-convergence asymptotics of normalized
  grid counts.

## Source correspondence

Source file: `Cycles.tex` (`arXiv:2309.10721`):

- Eq. `\eqref{eq:Psin}`: `cyclePointMeasure`,
  `cyclePointMeasure_def`, `cyclePointMeasure_apply`,
  `cyclePointMeasure_levelSet`.
- Grid partitions and Riemann-sum limits inside Section `\ref{sec:main}` (proof of Theorem
  `\ref{th:main}`): `IsLevelBox`,
  `exists_disjoint_isLevelBox_partition`,
  `tendsto_card_levelBox_div_pow`.

-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Nat NNReal Topology

namespace Papers.arxiv_2309_10721

open scoped CycleDiscrete

section WeightedProbMeasure

/-- Cycle-weighted probability distribution on `Equiv.Perm (Fin n)` packaged as a
`ProbabilityMeasure` whenever `0 < cycleWeightNorm θ n`. -/
def cycleWeightedProbMeasure (θ : ℕ → ℝ≥0) (n : ℕ)
    (hn : 0 < cycleWeightNorm θ n) : ProbabilityMeasure (Equiv.Perm (Fin n)) :=
  ⟨cycleWeightedMeasure θ n, isProbabilityMeasure_cycleWeightedMeasure hn⟩

/-- Definitional unfolding of `cycleWeightedProbMeasure`. -/
theorem cycleWeightedProbMeasure_def (θ : ℕ → ℝ≥0) (n : ℕ)
    (hn : 0 < cycleWeightNorm θ n) :
    cycleWeightedProbMeasure θ n hn =
      ⟨cycleWeightedMeasure θ n,
        isProbabilityMeasure_cycleWeightedMeasure hn⟩ := rfl

/-- Definitional coercion from `cycleWeightedProbMeasure` to `Measure (Equiv.Perm (Fin n))`. -/
@[simp, norm_cast]
theorem toMeasure_cycleWeightedProbMeasure (θ : ℕ → ℝ≥0) (n : ℕ)
    (hn : 0 < cycleWeightNorm θ n) :
    ((cycleWeightedProbMeasure θ n hn : ProbabilityMeasure (Equiv.Perm (Fin n))) :
      Measure (Equiv.Perm (Fin n))) = cycleWeightedMeasure θ n := rfl

end WeightedProbMeasure

section CyclePointMeasures

/-- Normalized point `((tup a).val + 1) / n` in `CycleLevel k` associated to a cycle tuple
`tup : Fin k → Fin n` (`0 < n`, `0 < k`) with minimum at index `0`. -/
def normCyclePoint (n : ℕ) (hn : 0 < n) {k : ℕ} (hk : 0 < k) (tup : Fin k → Fin n)
    (hmin : ∀ a : Fin k, tup ⟨0, hk⟩ ≤ tup a) : CycleLevel k :=
  ⟨WithLp.toLp 2 fun a : Fin k ↦ (((tup a).val + 1 : ℕ) : ℝ) / (n : ℝ), by
    rw [mem_cycleLevelSet_iff hk]
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · have ha : (tup a).val + 1 ≤ n := (tup a).isLt
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact ⟨by positivity, (div_le_one hn0).mpr (mod_cast ha)⟩
    · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      exact_mod_cast Nat.succ_le_succ (Fin.le_def.mp (hmin a))⟩

/-- Coordinate evaluation of `normCyclePoint`. -/
@[simp, grind =]
theorem normCyclePoint_apply (n : ℕ) (hn : 0 < n) {k : ℕ} (hk : 0 < k) (tup : Fin k → Fin n)
    (hmin : ∀ a : Fin k, tup ⟨0, hk⟩ ≤ tup a) (a : Fin k) :
    (normCyclePoint n hn hk tup hmin : EuclideanSpace ℝ (Fin k)) a =
      (((tup a).val + 1 : ℕ) : ℝ) / (n : ℝ) := rfl

/-- `normCyclePoint` is injective in `tup`. -/
theorem normCyclePoint_injective (n : ℕ) (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    {tup₁ tup₂ : Fin k → Fin n} (h₁ : ∀ a, tup₁ ⟨0, hk⟩ ≤ tup₁ a)
    (h₂ : ∀ a, tup₂ ⟨0, hk⟩ ≤ tup₂ a)
    (heq : normCyclePoint n hn hk tup₁ h₁ = normCyclePoint n hn hk tup₂ h₂) :
    tup₁ = tup₂ := by
  funext a
  have hval := congrArg (fun u : CycleLevel k ↦ (u : EuclideanSpace ℝ (Fin k)) a) heq
  simp only [normCyclePoint_apply] at hval
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc : (((tup₁ a).val + 1 : ℕ) : ℝ) = (((tup₂ a).val + 1 : ℕ) : ℝ) :=
    (div_left_inj₀ hn0).mp hval
  exact Fin.ext (Nat.succ.inj (Nat.cast_injective hc))

/-- Normalized cycle point in `CycleSpace` associated to a minimal-first cycle tuple. -/
def normCycleSpace (n : ℕ) (hn : 0 < n) {k : ℕ} (hk : 0 < k) (tup : Fin k → Fin n)
    (hmin : ∀ a : Fin k, tup ⟨0, hk⟩ ≤ tup a) : CycleSpace :=
  CycleSpace.levelEmbed k hk (normCyclePoint n hn hk tup hmin)

/-- Unfolding of `normCycleSpace`. -/
theorem normCycleSpace_def (n : ℕ) (hn : 0 < n) {k : ℕ} (hk : 0 < k) (tup : Fin k → Fin n)
    (hmin : ∀ a : Fin k, tup ⟨0, hk⟩ ≤ tup a) :
    normCycleSpace n hn hk tup hmin =
      CycleSpace.levelEmbed k hk (normCyclePoint n hn hk tup hmin) := rfl

@[simp]
theorem level_normCycleSpace (n : ℕ) (hn : 0 < n) {k : ℕ} (hk : 0 < k) (tup : Fin k → Fin n)
    (hmin : ∀ a : Fin k, tup ⟨0, hk⟩ ≤ tup a) :
    (normCycleSpace n hn hk tup hmin).level = k := rfl

/-- Distinct `(k, tup)` yield distinct points in `CycleSpace`. -/
theorem normCycleSpace_injective (n : ℕ) (hn : 0 < n) {k₁ k₂ : ℕ} {hk₁ : 0 < k₁}
    {hk₂ : 0 < k₂} {tup₁ : Fin k₁ → Fin n} {tup₂ : Fin k₂ → Fin n}
    (h₁ : ∀ a, tup₁ ⟨0, hk₁⟩ ≤ tup₁ a) (h₂ : ∀ a, tup₂ ⟨0, hk₂⟩ ≤ tup₂ a)
    (heq : normCycleSpace n hn hk₁ tup₁ h₁ = normCycleSpace n hn hk₂ tup₂ h₂) :
    (⟨k₁, tup₁⟩ : Σ l, Fin l → Fin n) = ⟨k₂, tup₂⟩ := by
  have hlev : k₁ = k₂ := congrArg CycleSpace.level heq
  subst hlev; congr 1
  exact normCyclePoint_injective n hn hk₁ h₁ h₂ (CycleSpace.levelEmbed_injective k₁ hk₁ heq)

/-- Level-$k$ cycle point measure $\Psi_n^{(k)}$ on `CycleLevel k`. -/
def cycleLevelPointMeasure (n k : ℕ) (hk : 0 < k) (σ : Equiv.Perm (Fin n)) :
    LocallyFiniteMeasure (CycleLevel k) :=
  if hn : 0 < n then
    ∑ tup ∈ (canonCycleTuples σ hk).attach,
      LocallyFiniteMeasure.dirac
        (normCyclePoint n hn hk tup.1 ((mem_canonCycleTuples_iff σ hk tup.1).mp tup.2).2)
  else 0

/-- Definitional unfolding of `cycleLevelPointMeasure`. -/
theorem cycleLevelPointMeasure_def (n k : ℕ) (hk : 0 < k) (σ : Equiv.Perm (Fin n)) :
    cycleLevelPointMeasure n k hk σ =
      if hn : 0 < n then
        ∑ tup ∈ (canonCycleTuples σ hk).attach,
          LocallyFiniteMeasure.dirac
            (normCyclePoint n hn hk tup.1 ((mem_canonCycleTuples_iff σ hk tup.1).mp tup.2).2)
      else 0 := rfl

/-- On `Fin 0`, `cycleLevelPointMeasure` is zero. -/
@[simp]
theorem cycleLevelPointMeasure_zero (k : ℕ) (hk : 0 < k) (σ : Equiv.Perm (Fin 0)) :
    cycleLevelPointMeasure 0 k hk σ = 0 := by simp [cycleLevelPointMeasure_def]

/-- Measurable-set evaluation of `cycleLevelPointMeasure` counts canonical $k$-cycles mapping
into `B`. -/
theorem cycleLevelPointMeasure_apply (n k : ℕ) (hk : 0 < k) (σ : Equiv.Perm (Fin n))
    {B : Set (CycleLevel k)} (hB : MeasurableSet B) :
    (cycleLevelPointMeasure n k hk σ : Measure (CycleLevel k)) B =
      if hn : 0 < n then
        by
          classical
          exact (#((canonCycleTuples σ hk).attach.filter fun tup ↦
            normCyclePoint n hn hk tup.1 ((mem_canonCycleTuples_iff σ hk tup.1).mp tup.2).2 ∈
              B) : ℝ≥0∞)
      else 0 := by
  classical
  rw [cycleLevelPointMeasure_def]
  split_ifs with hn
  · simp only [LocallyFiniteMeasure.toMeasure_sum, sum_apply, LocallyFiniteMeasure.toMeasure_dirac,
      Measure.dirac_apply' _ hB, Set.indicator_apply, Pi.one_apply, Finset.card_filter,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun tup _ ↦ ?_
    split_ifs <;> simp
  · simp

/-- `cycleLevelPointMeasure n k hk σ` takes natural-number values on every measurable set `B`. -/
theorem cycleLevelPointMeasure_exists_natCast (n k : ℕ) (hk : 0 < k) (σ : Equiv.Perm (Fin n))
    {B : Set (CycleLevel k)} (hB : MeasurableSet B) :
    ∃ m : ℕ, (cycleLevelPointMeasure n k hk σ : Measure (CycleLevel k)) B = m := by
  rw [cycleLevelPointMeasure_apply n k hk σ hB]
  split_ifs with hn
  · exact ⟨_, rfl⟩
  · exact ⟨0, by simp⟩

/-- Total mass of `cycleLevelPointMeasure n k hk σ` equals `cycleCount σ k`. -/
@[simp]
theorem cycleLevelPointMeasure_univ (n k : ℕ) (hk : 0 < k) (σ : Equiv.Perm (Fin n)) :
    (cycleLevelPointMeasure n k hk σ : Measure (CycleLevel k)) Set.univ =
      (cycleCount σ k : ℝ≥0∞) := by
  rw [cycleLevelPointMeasure_apply n k hk σ MeasurableSet.univ]
  split_ifs with hn
  · have hfilt : (canonCycleTuples σ hk).attach.filter (fun _ ↦ True) =
        (canonCycleTuples σ hk).attach := Finset.filter_true_of_mem fun _ _ ↦ trivial
    simp [card_canonCycleTuples σ hk]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [cycleCount_eq_zero_of_lt σ (by simpa using hk), Nat.cast_zero]

/-- Multi-level cycle point process $\Psi_n$ on `CycleSpace`. -/
def cyclePointMeasure (n : ℕ) (σ : Equiv.Perm (Fin n)) : LocallyFiniteMeasure CycleSpace :=
  if hn : 0 < n then
    ∑ k ∈ (Finset.Icc 1 n).attach,
      ∑ tup ∈ (canonCycleTuples σ (Finset.mem_Icc.mp k.2).1).attach,
        LocallyFiniteMeasure.dirac
          (normCycleSpace n hn (Finset.mem_Icc.mp k.2).1 tup.1
            ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp k.2).1 tup.1).mp tup.2).2)
  else 0

/-- Definitional unfolding of `cyclePointMeasure`. -/
theorem cyclePointMeasure_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    cyclePointMeasure n σ =
      if hn : 0 < n then
        ∑ k ∈ (Finset.Icc 1 n).attach,
          ∑ tup ∈ (canonCycleTuples σ (Finset.mem_Icc.mp k.2).1).attach,
            LocallyFiniteMeasure.dirac
              (normCycleSpace n hn (Finset.mem_Icc.mp k.2).1 tup.1
                ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp k.2).1 tup.1).mp tup.2).2)
      else 0 := rfl

/-- On `Fin 0`, `cyclePointMeasure` is zero. -/
@[simp]
theorem cyclePointMeasure_zero (σ : Equiv.Perm (Fin 0)) : cyclePointMeasure 0 σ = 0 := by
  simp [cyclePointMeasure_def]

/-- Measurable-set evaluation of `cyclePointMeasure` counts canonical cycle tuples mapping into `B`.
-/
theorem cyclePointMeasure_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) {B : Set CycleSpace}
    (hB : MeasurableSet B) :
    (cyclePointMeasure n σ : Measure CycleSpace) B =
      if hn : 0 < n then
        by
          classical
          exact ∑ k ∈ (Finset.Icc 1 n).attach,
            (#((canonCycleTuples σ (Finset.mem_Icc.mp k.2).1).attach.filter fun tup ↦
              normCycleSpace n hn (Finset.mem_Icc.mp k.2).1 tup.1
                ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp k.2).1 tup.1).mp tup.2).2 ∈
                  B) : ℝ≥0∞)
      else 0 := by
  classical
  rw [cyclePointMeasure_def]
  split_ifs with hn
  · simp only [LocallyFiniteMeasure.toMeasure_sum, sum_apply, LocallyFiniteMeasure.toMeasure_dirac,
      Measure.dirac_apply' _ hB, Set.indicator_apply, Pi.one_apply, Finset.card_filter,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun tup _ ↦ ?_
    split_ifs <;> simp
  · simp

/-- `cyclePointMeasure n σ` takes natural-number values on every measurable set `B`. -/
theorem cyclePointMeasure_exists_natCast (n : ℕ) (σ : Equiv.Perm (Fin n)) {B : Set CycleSpace}
    (hB : MeasurableSet B) :
    ∃ m : ℕ, (cyclePointMeasure n σ : Measure CycleSpace) B = m := by
  classical
  rw [cyclePointMeasure_apply n σ hB]
  split_ifs with hn
  · refine ⟨∑ k ∈ (Finset.Icc 1 n).attach,
        #((canonCycleTuples σ (Finset.mem_Icc.mp k.2).1).attach.filter fun tup ↦
          normCycleSpace n hn (Finset.mem_Icc.mp k.2).1 tup.1
            ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp k.2).1 tup.1).mp tup.2).2 ∈ B), ?_⟩
    push_cast; rfl
  · exact ⟨0, by simp⟩

/-- Counting $k$-cycles on `CycleSpace.levelSet k` recovers `cycleCount σ k` for all $n \ge 0$
and $k \ge 1$. -/
@[simp]
theorem cyclePointMeasure_levelSet (n : ℕ) (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : 0 < k) :
    (cyclePointMeasure n σ : Measure CycleSpace) (CycleSpace.levelSet k) =
      (cycleCount σ k : ℝ≥0∞) := by
  classical
  rw [cyclePointMeasure_apply n σ (CycleSpace.isClopen_levelSet k).isOpen.measurableSet]
  split_ifs with hn
  · by_cases hkn : k ≤ n
    · have hk_mem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk, hkn⟩
      rw [Finset.sum_eq_single ⟨k, hk_mem⟩]
      · have hfilt : ((canonCycleTuples σ (Finset.mem_Icc.mp hk_mem).1).attach.filter fun tup ↦
            normCycleSpace n hn (Finset.mem_Icc.mp hk_mem).1 tup.1
              ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp hk_mem).1 tup.1).mp tup.2).2 ∈
                CycleSpace.levelSet k) =
            (canonCycleTuples σ (Finset.mem_Icc.mp hk_mem).1).attach := by
          ext tup; simp [CycleSpace.mem_levelSet_iff]
        rw [hfilt, Finset.card_attach, card_canonCycleTuples σ]
      · intro m _ hm
        have hkm : m.1 ≠ k := fun h ↦ hm (Subtype.ext h)
        have hfilt : ((canonCycleTuples σ (Finset.mem_Icc.mp m.2).1).attach.filter fun tup ↦
            normCycleSpace n hn (Finset.mem_Icc.mp m.2).1 tup.1
              ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp m.2).1 tup.1).mp tup.2).2 ∈
                CycleSpace.levelSet k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro tup _; simp [CycleSpace.mem_levelSet_iff, hkm]
        rw [hfilt, Finset.card_empty, Nat.cast_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_attach _ _))
    · have hgt : Fintype.card (Fin n) < k := by rw [Fintype.card_fin]; omega
      rw [cycleCount_eq_zero_of_lt σ hgt, Nat.cast_zero]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hkm : m.1 ≠ k := by have hm := (Finset.mem_Icc.mp m.2).2; omega
      have hfilt : ((canonCycleTuples σ (Finset.mem_Icc.mp m.2).1).attach.filter fun tup ↦
          normCycleSpace n hn (Finset.mem_Icc.mp m.2).1 tup.1
            ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp m.2).1 tup.1).mp tup.2).2 ∈
              CycleSpace.levelSet k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro tup _; simp [CycleSpace.mem_levelSet_iff, hkm]
      rw [hfilt, Finset.card_empty, Nat.cast_zero]
  · have hn0 : n = 0 := by omega
    subst hn0; rw [cycleCount_eq_zero_of_lt σ (by simpa using hk), Nat.cast_zero]

/-- Real-valued $k$-cycle count under `cyclePointMeasure`. -/
@[simp]
theorem cyclePointMeasure_real_levelSet (n : ℕ) (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : 0 < k) :
    (cyclePointMeasure n σ : Measure CycleSpace).real (CycleSpace.levelSet k) =
      (cycleCount σ k : ℝ) := by
  simp [Measure.real, cyclePointMeasure_levelSet n σ hk]

/-- On `Equiv.Perm (Fin n)`, `cyclePointMeasure n` is measurable. -/
@[fun_prop]
theorem measurable_cyclePointMeasure (n : ℕ) : Measurable (cyclePointMeasure n) :=
  Measurable.of_discrete

/-- On `Equiv.Perm (Fin n)`, `cycleLevelPointMeasure n k hk` is measurable. -/
@[fun_prop]
theorem measurable_cycleLevelPointMeasure (n k : ℕ) (hk : 0 < k) :
    Measurable (cycleLevelPointMeasure n k hk) := Measurable.of_discrete

end CyclePointMeasures

section BoxesAndJordanLimits

/-- A closed or left-open right-closed subinterval inside `[0, 1]`. -/
def IsCubeInterval (I : Set ℝ) : Prop :=
  ∃ p q : ℝ, 0 ≤ p ∧ q ≤ 1 ∧ (I = Set.Icc p q ∨ I = Set.Ioc p q)

/-- Definitional unfolding of `IsCubeInterval`. -/
theorem isCubeInterval_iff (I : Set ℝ) :
    IsCubeInterval I ↔ ∃ p q : ℝ, 0 ≤ p ∧ q ≤ 1 ∧ (I = Set.Icc p q ∨ I = Set.Ioc p q) := Iff.rfl

/-- Every cube interval is contained in `[0, 1]`. -/
theorem isCubeInterval_subset_Icc {I : Set ℝ} (hI : IsCubeInterval I) :
    I ⊆ Set.Icc (0 : ℝ) 1 := by
  rcases hI with ⟨p, q, hp, hq, rfl | rfl⟩
  · exact Set.Icc_subset_Icc hp hq
  · exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hp hq)

/-- Every cube interval is Borel measurable. -/
theorem measurableSet_of_isCubeInterval {I : Set ℝ} (hI : IsCubeInterval I) :
    MeasurableSet I := by
  rcases hI with ⟨p, q, _, _, rfl | rfl⟩
  exacts [measurableSet_Icc, measurableSet_Ioc]

/-- Rectangular coordinate box within a single level `CycleSpace.levelSet k`. -/
def IsLevelBox (B : Set CycleSpace) : Prop :=
  ∃ (k : ℕ) (hk : 0 < k) (c : Fin k → Set ℝ),
    (∀ a : Fin k, IsCubeInterval (c a)) ∧
    B = CycleSpace.levelEmbed k hk '' {u : CycleLevel k | ∀ a : Fin k, u.1 a ∈ c a}

/-- Definitional unfolding of `IsLevelBox`. -/
theorem isLevelBox_iff (B : Set CycleSpace) :
    IsLevelBox B ↔
      ∃ (k : ℕ) (hk : 0 < k) (c : Fin k → Set ℝ),
        (∀ a : Fin k, IsCubeInterval (c a)) ∧
        B = CycleSpace.levelEmbed k hk '' {u : CycleLevel k | ∀ a : Fin k, u.1 a ∈ c a} :=
  Iff.rfl

/-- Every rectangular box in a single level is Borel measurable in `CycleSpace`. -/
theorem measurableSet_of_isLevelBox {B : Set CycleSpace} (hB : IsLevelBox B) :
    MeasurableSet B := by
  rcases hB with ⟨k, hk, c, hc, rfl⟩
  refine (CycleSpace.measurableEmbedding_levelEmbed k hk).measurableSet_image.mpr ?_
  rw [show {u : CycleLevel k | ∀ a : Fin k, u.1 a ∈ c a} =
      ⋂ a : Fin k, (fun u : CycleLevel k ↦ (u.1 : EuclideanSpace ℝ (Fin k)) a) ⁻¹' c a by
    ext u; simp]
  exact MeasurableSet.iInter fun a ↦ (measurableSet_of_isCubeInterval (hc a)).preimage
    ((PiLp.continuous_apply 2 _ a).measurable.comp continuous_subtype_val.measurable)

/-- A box on level `k` is contained in `CycleSpace.levelSet k`. -/
theorem subset_levelSet_of_isLevelBox {k : ℕ} {hk : 0 < k} {c : Fin k → Set ℝ} :
    CycleSpace.levelEmbed k hk '' {u : CycleLevel k | ∀ a : Fin k, u.1 a ∈ c a} ⊆
      CycleSpace.levelSet k := by
  rintro _ ⟨u, _, rfl⟩
  rfl

/-- Every single-level rectangular box has finite `cycleSpaceIntensity`. -/
theorem cycleSpaceIntensity_lt_top_of_isLevelBox (θ : ℕ → ℝ≥0) {B : Set CycleSpace}
    (hB : IsLevelBox B) : cycleSpaceIntensity θ B < ∞ := by
  rcases hB with ⟨k, hk, c, _, rfl⟩
  refine (measure_mono subset_levelSet_of_isLevelBox).trans_lt ?_
  rw [cycleSpaceIntensity_levelSet θ hk]
  exact ENNReal.div_lt_top ENNReal.coe_ne_top (Nat.cast_ne_zero.mpr hk.ne')

private def unitGridInterval (N : ℕ) (i : Fin N) : Set ℝ :=
  if i.1 = 0 then Set.Icc 0 (1 / (N : ℝ))
  else Set.Ioc ((i.1 : ℝ) / (N : ℝ)) (((i.1 : ℝ) + 1) / (N : ℝ))

private lemma isCubeInterval_unitGridInterval {N : ℕ} (hN : 0 < N) (i : Fin N) :
    IsCubeInterval (unitGridInterval N i) := by
  dsimp only [unitGridInterval]
  split_ifs with h0
  · exact ⟨0, 1 / (N : ℝ), le_rfl, div_le_one_of_le₀ (by exact_mod_cast hN) (Nat.cast_nonneg N),
      Or.inl rfl⟩
  · refine ⟨(i.1 : ℝ) / N, ((i.1 : ℝ) + 1) / N, by positivity, ?_, Or.inr rfl⟩
    have hi : i.1 + 1 ≤ N := i.isLt
    exact (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast hi)

private lemma pairwise_disjoint_unitGridInterval (N : ℕ) :
    Pairwise (Disjoint on unitGridInterval N) := by
  have aux {i j : Fin N} (hij : i.1 < j.1) :
      Disjoint (unitGridInterval N i) (unitGridInterval N j) := by
    rw [Set.disjoint_left]
    intro x hxi hxj
    dsimp only [unitGridInterval] at hxi hxj
    have hj0 : j.1 ≠ 0 := by omega
    rw [ite_eq_right hj0] at hxj
    have hxi_le : x ≤ ((i.1 : ℝ) + 1) / (N : ℝ) := by
      split_ifs at hxi with hi0
      · simpa [hi0] using hxi.2
      · exact hxi.2
    have hle : ((i.1 : ℝ) + 1) / (N : ℝ) ≤ (j.1 : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg N)
    linarith [hxj.1]
  intro i j hne
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact aux h
  · exact False.elim (hne (Fin.ext h))
  · exact (aux h).symm

private lemma Icc_zero_one_subset_iUnion_unitGridInterval {N : ℕ} (hN : 0 < N) :
    Set.Icc (0 : ℝ) 1 ⊆ ⋃ i : Fin N, unitGridInterval N i := by
  intro x hx
  have hS : ({m : Fin N | x ≤ ((m.1 : ℝ) + 1) / (N : ℝ)} : Finset (Fin N)).Nonempty := by
    refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
    rw [hN1, div_self (Nat.cast_ne_zero.mpr hN.ne')]
    exact hx.2
  let m₀ := ({m : Fin N | x ≤ ((m.1 : ℝ) + 1) / (N : ℝ)} : Finset (Fin N)).min' hS
  have hm₀_mem : x ≤ ((m₀.1 : ℝ) + 1) / (N : ℝ) :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  refine Set.mem_iUnion.mpr ⟨m₀, ?_⟩
  dsimp only [unitGridInterval]
  split_ifs with h0
  · refine ⟨hx.1, ?_⟩
    simpa [h0, one_div] using hm₀_mem
  · have hm₀_pos : 0 < m₀.1 := Nat.pos_of_ne_zero h0
    refine ⟨?_, hm₀_mem⟩
    let prev : Fin N := ⟨m₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m₀.isLt⟩
    have hprev_lt : prev < m₀ := Fin.mk_lt_mk.mpr (Nat.sub_lt hm₀_pos zero_lt_one)
    by_contra hle
    push Not at hle
    have hprev_in : prev ∈ ({m : Fin N | x ≤ ((m.1 : ℝ) + 1) / (N : ℝ)} : Finset (Fin N)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hcast : ((prev.1 : ℝ) + 1) = (m₀.1 : ℝ) := by
        dsimp [prev]; exact_mod_cast Nat.sub_add_cancel hm₀_pos
      rwa [hcast]
    exact (Finset.min'_le _ prev hprev_in).not_gt hprev_lt

private lemma abs_sub_le_of_mem_unitGridInterval {N : ℕ} (_hN : 0 < N) (i : Fin N)
    {x y : ℝ} (hx : x ∈ unitGridInterval N i) (hy : y ∈ unitGridInterval N i) :
    |x - y| ≤ 1 / (N : ℝ) := by
  have hb (z : ℝ) (hz : z ∈ unitGridInterval N i) :
      (i.1 : ℝ) / (N : ℝ) ≤ z ∧ z ≤ ((i.1 : ℝ) + 1) / (N : ℝ) := by
    dsimp only [unitGridInterval] at hz
    split_ifs at hz with h0
    · simpa [h0] using hz
    · exact ⟨hz.1.le, hz.2⟩
  have h1 := hb x hx
  have h2 := hb y hy
  have hdiff : ((i.1 : ℝ) + 1) / (N : ℝ) - (i.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Disjoint finite partition of the compact support of any `f : C_c(CycleSpace, ℝ)` into
rectangular boxes `IsLevelBox` on which `f` oscillates by at most `ε`. -/
theorem exists_disjoint_isLevelBox_partition (θ : ℕ → ℝ≥0) (f : C_c(CycleSpace, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (B : Fin m → Set CycleSpace),
      Pairwise (Disjoint on B) ∧ (∀ j, IsLevelBox (B j) ∧ cycleSpaceIntensity θ (B j) < ∞) ∧
      tsupport f ⊆ ⋃ j, B j ∧ ∀ j, ∀ x ∈ B j, ∀ y ∈ B j, |f x - f y| ≤ ε := by
  classical
  obtain ⟨hfin, -⟩ := CycleSpace.isCompact_iff_finite_levels.mp f.hasCompactSupport
  let s : Finset ℕ := hfin.toFinset
  have hs_pos : ∀ k ∈ s, 0 < k := fun k hk ↦ by
    obtain ⟨x, _, hxk⟩ := hfin.mem_toFinset.mp hk
    rw [← CycleSpace.mem_levelSet_iff.mp hxk]
    exact x.level_pos
  let K_union : Set CycleSpace := ⋃ k ∈ s, CycleSpace.levelSet k
  have hK_compact : IsCompact K_union :=
    s.isCompact_biUnion fun k _ ↦ CycleSpace.isCompact_levelSet k
  have hts_sub : tsupport f ⊆ K_union := fun x hx ↦
    Set.mem_biUnion (hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩) rfl
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_compact.uniformContinuousOn_of_continuous f.continuous.continuousOn) ε hε
  let gridN (k : ℕ) : ℕ := Nat.ceil (Real.sqrt k / δ) + 1
  have hgridN_pos (k : ℕ) : 0 < gridN k := Nat.succ_pos _
  have hgrid_lt {k : ℕ} (_hk : 0 < k) : Real.sqrt k / (gridN k : ℝ) < δ := by
    have hce : Real.sqrt k / δ ≤ (Nat.ceil (Real.sqrt k / δ) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil (Real.sqrt k / δ) : ℝ) < (gridN k : ℝ) := by
      dsimp only [gridN]; push_cast; linarith
    have h1 : Real.sqrt k / δ < (gridN k : ℝ) := hce.trans_lt hlt
    have hgn : (0 : ℝ) < (gridN k : ℝ) := Nat.cast_pos.mpr (hgridN_pos k)
    calc Real.sqrt k / (gridN k : ℝ)
        = Real.sqrt k * ((gridN k : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ < (δ * (gridN k : ℝ)) * ((gridN k : ℝ))⁻¹ := by
          gcongr
          rw [mul_comm]
          exact (div_lt_iff₀ hδ).mp h1
      _ = δ := by field_simp [hgn.ne']
  let Idx := Σ k : s, (Fin k.1 → Fin (gridN k.1))
  let e := Fintype.equivFin Idx
  let boxOf (p : Idx) : Set CycleSpace :=
    let k := p.1.1
    let hk := hs_pos k p.1.2
    CycleSpace.levelEmbed k hk ''
      {u : CycleLevel k | ∀ a : Fin k, u.1 a ∈ unitGridInterval (gridN k) (p.2 a)}
  let B : Fin (Fintype.card Idx) → Set CycleSpace := fun j ↦ boxOf (e.symm j)
  refine ⟨Fintype.card Idx, B, ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ hj
    have hne : e.symm j₁ ≠ e.symm j₂ := e.symm.injective.ne hj
    rcases hq₁ : e.symm j₁ with ⟨p₁, f₁⟩
    rcases hq₂ : e.symm j₂ with ⟨p₂, f₂⟩
    rw [hq₁, hq₂] at hne
    dsimp only [B, Function.onFun]
    rw [hq₁, hq₂]
    rcases eq_or_ne p₁ p₂ with rfl | hk_ne
    · dsimp only [boxOf]
      rw [Set.disjoint_left]
      rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, h_eq⟩
      have hne_f : f₁ ≠ f₂ := fun h ↦ hne (by subst h; rfl)
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hne_f
      have hu_eq : u₁ = u₂ := CycleSpace.levelEmbed_injective p₁.1 (hs_pos p₁.1 p₁.2) h_eq.symm
      subst hu_eq
      exact Set.disjoint_left.mp (pairwise_disjoint_unitGridInterval (gridN p₁.1) ha)
        (hu₁ a) (hu₂ a)
    · have hlev_ne : p₁.1 ≠ p₂.1 := fun h ↦ hk_ne (Subtype.ext h)
      dsimp only [boxOf]
      exact (CycleSpace.pairwise_disjoint_levelSet hlev_ne).mono
        subset_levelSet_of_isLevelBox subset_levelSet_of_isLevelBox
  · intro j
    have hbox : IsLevelBox (B j) := by
      refine ⟨(e.symm j).1.1, hs_pos _ (e.symm j).1.2,
        fun a ↦ unitGridInterval (gridN _) ((e.symm j).2 a),
        fun a ↦ isCubeInterval_unitGridInterval (hgridN_pos _) _, rfl⟩
    exact ⟨hbox, cycleSpaceIntensity_lt_top_of_isLevelBox θ hbox⟩
  · intro x hx
    have hxs : x.level ∈ s := hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩
    let p₁ : s := ⟨x.level, hxs⟩
    have hcoords (a : Fin x.level) :
        ∃ i : Fin (gridN x.level), x.coords a ∈ unitGridInterval (gridN x.level) i := by
      have hm := (mem_cycleLevelSet_iff x.level_pos x.coords).mp x.mem_level
      exact Set.mem_iUnion.mp
        (Icc_zero_one_subset_iUnion_unitGridInterval (hgridN_pos x.level) (hm.1 a))
    choose f_i hf_i using hcoords
    refine Set.mem_iUnion.mpr ⟨e ⟨p₁, f_i⟩, ?_⟩
    dsimp only [B]
    rw [Equiv.symm_apply_apply]
    dsimp only [boxOf]
    refine ⟨⟨x.coords, x.mem_level⟩, fun a ↦ hf_i a, ?_⟩
    rcases x with ⟨kx, hkx, cx, hcx⟩
    rfl
  · intro j x hx y hy
    have hK_x : x ∈ K_union := Set.mem_biUnion (e.symm j).1.2 (subset_levelSet_of_isLevelBox hx)
    have hK_y : y ∈ K_union := Set.mem_biUnion (e.symm j).1.2 (subset_levelSet_of_isLevelBox hy)
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    let k := (e.symm j).1.1
    let hk := hs_pos k (e.symm j).1.2
    have hdist : dist (CycleSpace.levelEmbed k hk u) (CycleSpace.levelEmbed k hk v) < δ := by
      rw [(CycleSpace.isometry_levelEmbed k hk).dist_eq, Subtype.dist_eq, PiLp.dist_eq_of_L2]
      have hsq : ∑ a : Fin k, ‖(u.1 a - v.1 a)‖ ^ (2 : ℕ) ≤
          (k : ℝ) * (1 / (gridN k : ℝ)) ^ 2 := by
        calc ∑ a : Fin k, ‖u.1 a - v.1 a‖ ^ (2 : ℕ)
            = ∑ a : Fin k, |u.1 a - v.1 a| ^ (2 : ℕ) := Finset.sum_congr rfl fun a _ ↦ by simp
          _ ≤ ∑ _a : Fin k, (1 / (gridN k : ℝ)) ^ (2 : ℕ) := Finset.sum_le_sum fun a _ ↦ by
              have hle := abs_sub_le_of_mem_unitGridInterval (hgridN_pos k) ((e.symm j).2 a)
                (hu a) (hv a)
              nlinarith [abs_nonneg (u.1 a - v.1 a)]
          _ = (k : ℝ) * (1 / (gridN k : ℝ)) ^ 2 := by simp
      have hle_sqrt : Real.sqrt (∑ a : Fin k, dist (u.1 a) (v.1 a) ^ (2 : ℕ)) ≤
          Real.sqrt k / (gridN k : ℝ) := by
        have hsqrt_le := Real.sqrt_le_sqrt (by simpa only [Real.dist_eq] using hsq)
        have hg_nn : (0 : ℝ) ≤ 1 / (gridN k : ℝ) := by positivity
        rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hg_nn, mul_one_div] at hsqrt_le
        exact hsqrt_le
      exact hle_sqrt.trans_lt (hgrid_lt hk)
    exact (huc _ hK_x _ hK_y hdist).le

private lemma volume_pi_coord_eq_const_zero {k : ℕ} (a : Fin k) (r : ℝ) :
    (volume : Measure (Fin k → ℝ)) {x : Fin k → ℝ | x a = r} = 0 := by
  let v₀ : Fin k → ℝ := Pi.single a r
  let S : Submodule ℝ (Fin k → ℝ) := LinearMap.ker (LinearMap.proj a : (Fin k → ℝ) →ₗ[ℝ] ℝ)
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have : Pi.single a (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
    simp [S] at this
  have hS_vol : (volume : Measure (Fin k → ℝ)) (S : Set (Fin k → ℝ)) = 0 :=
    MeasureTheory.Measure.addHaar_submodule volume S hS_ne
  have hpre : (fun x : Fin k → ℝ ↦ x + v₀) ⁻¹' {x : Fin k → ℝ | x a = r} =
      (S : Set (Fin k → ℝ)) := by
    ext x
    simp [S, v₀]
  have hmeas : MeasurableSet {x : Fin k → ℝ | x a = r} :=
    (measurableSet_singleton r).preimage (measurable_pi_apply a)
  have hmp := measurePreserving_add_right (volume : Measure (Fin k → ℝ)) v₀
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet, hpre, hS_vol]

private lemma volume_pi_hyperplane_coord_eq_zero {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    (volume : Measure (Fin k → ℝ)) {x : Fin k → ℝ | x i = x j} = 0 := by
  let S : Submodule ℝ (Fin k → ℝ) :=
    LinearMap.ker ((LinearMap.proj i : (Fin k → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j)
  have hS_eq : (S : Set (Fin k → ℝ)) = {x : Fin k → ℝ | x i = x j} := by
    ext x; simp [S, sub_eq_zero]
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have : Pi.single i (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
    simp [S, hij] at this
  rw [← hS_eq]
  exact MeasureTheory.Measure.addHaar_submodule volume S hS_ne

private def levelBoxSubCube {k : ℕ} (n : ℕ) (tup : Fin k → Fin n) : Set (Fin k → ℝ) :=
  Set.univ.pi fun a : Fin k ↦
    Set.Ioc (((tup a).val : ℝ) / (n : ℝ)) (((tup a).val + 1 : ℝ) / (n : ℝ))

private lemma measurableSet_levelBoxSubCube {k : ℕ} (n : ℕ) (tup : Fin k → Fin n) :
    MeasurableSet (levelBoxSubCube n tup) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

private lemma pairwise_disjoint_levelBoxSubCube {k : ℕ} (n : ℕ) :
    Pairwise (Disjoint on levelBoxSubCube (k := k) n) := by
  intro tup₁ tup₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  have ha₁ := hx₁ a (Set.mem_univ a)
  have ha₂ := hx₂ a (Set.mem_univ a)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha) with hlt | hgt
  · have hle : ((tup₁ a).val + 1 : ℝ) / n ≤ ((tup₂ a).val : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) (Nat.cast_nonneg n)
    linarith [ha₁.2, ha₂.1]
  · have hle : ((tup₂ a).val + 1 : ℝ) / n ≤ ((tup₁ a).val : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgt) (Nat.cast_nonneg n)
    linarith [ha₂.2, ha₁.1]

private lemma volume_levelBoxSubCube {k : ℕ} {n : ℕ} (hn : 0 < n) (tup : Fin k → Fin n) :
    (volume : Measure (Fin k → ℝ)) (levelBoxSubCube n tup) = (n : ℝ≥0∞)⁻¹ ^ k := by
  rw [levelBoxSubCube, MeasureTheory.volume_pi_pi]
  have h1 (a : Fin k) : (volume : Measure ℝ)
      (Set.Ioc (((tup a).val : ℝ) / (n : ℝ)) (((tup a).val + 1 : ℝ) / (n : ℝ))) =
      (n : ℝ≥0∞)⁻¹ := by
    rw [Real.volume_Ioc]
    have hdiff : ((tup a).val + 1 : ℝ) / (n : ℝ) - ((tup a).val : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ := by
      ring
    rw [hdiff, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast]
  simp [h1]

private lemma measurableSet_levelBoxCoords {k : ℕ} (hk : 0 < k) (c : Fin k → Set ℝ)
    (hc : ∀ a : Fin k, IsCubeInterval (c a)) :
    MeasurableSet {x : Fin k → ℝ | (∀ a, x a ∈ c a) ∧ ∀ a, x ⟨0, hk⟩ ≤ x a} := by
  have h1 : MeasurableSet {x : Fin k → ℝ | ∀ a, x a ∈ c a} := by
    rw [show {x : Fin k → ℝ | ∀ a, x a ∈ c a} = Set.univ.pi c by ext x; simp]
    exact MeasurableSet.univ_pi fun a ↦ measurableSet_of_isCubeInterval (hc a)
  have h2 : MeasurableSet {x : Fin k → ℝ | ∀ a, x ⟨0, hk⟩ ≤ x a} := by
    rw [show {x : Fin k → ℝ | ∀ a, x ⟨0, hk⟩ ≤ x a} =
        ⋂ a : Fin k, {x : Fin k → ℝ | x ⟨0, hk⟩ ≤ x a} by ext x; simp]
    exact MeasurableSet.iInter fun a ↦ measurableSet_le (measurable_pi_apply _)
      (measurable_pi_apply _)
  exact h1.inter h2

private def levelBoxValidTuples {k : ℕ} (hk : 0 < k) (c : Fin k → Set ℝ) (n : ℕ) :
    Finset (Fin k → Fin n) :=
  @Finset.filter (Fin k → Fin n)
    (fun tup ↦ (∀ a, tup ⟨0, hk⟩ ≤ tup a) ∧ ∀ a, (((tup a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c a)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

private lemma mem_levelBoxValidTuples_iff {k : ℕ} {hk : 0 < k} {c : Fin k → Set ℝ} {n : ℕ}
    {tup : Fin k → Fin n} :
    tup ∈ levelBoxValidTuples hk c n ↔
      (∀ a, tup ⟨0, hk⟩ ≤ tup a) ∧ ∀ a, (((tup a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c a := by
  simp [levelBoxValidTuples]

private def levelBoxGridSum {k : ℕ} (hk : 0 < k) (c : Fin k → Set ℝ) (n : ℕ)
    (x : Fin k → ℝ) : ℝ :=
  if 0 < n then
    ∑ tup ∈ levelBoxValidTuples hk c n, (levelBoxSubCube n tup).indicator (fun _ ↦ (1 : ℝ)) x
  else 0

private lemma tendsto_levelBoxGridSum_of_mem_Ioo {k : ℕ} (hk : 0 < k) (c : Fin k → Set ℝ)
    (p q : Fin k → ℝ) (hpq : ∀ a, c a = Set.Icc (p a) (q a) ∨ c a = Set.Ioc (p a) (q a))
    {x : Fin k → ℝ} (hcube : ∀ a : Fin k, 0 < x a ∧ x a < 1)
    (hnot_bad : ∀ a : Fin k, x a ≠ p a ∧ x a ≠ q a ∧ (a ≠ ⟨0, hk⟩ → x ⟨0, hk⟩ ≠ x a)) :
    Tendsto (fun n : ℕ ↦ levelBoxGridSum hk c n x)
      atTop
      (𝓝 ({x : Fin k → ℝ | (∀ a, x a ∈ c a) ∧ ∀ a, x ⟨0, hk⟩ ≤ x a}.indicator
        (fun _ ↦ (1 : ℝ)) x)) := by
  classical
  let target : Set (Fin k → ℝ) := {x | (∀ a, x a ∈ c a) ∧ ∀ a, x ⟨0, hk⟩ ≤ x a}
  let valid (n : ℕ) : Finset (Fin k → Fin n) := levelBoxValidTuples hk c n
  let g (n : ℕ) : ℝ := levelBoxGridSum hk c n x
  let tup_n (n : ℕ) (hn : 0 < n) (a : Fin k) : Fin n :=
    ⟨Nat.ceil (x a * (n : ℝ)) - 1, by
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hlt : x a * (n : ℝ) < (n : ℝ) := by nlinarith [(hcube a).2]
      have hle : Nat.ceil (x a * (n : ℝ)) ≤ n := Nat.ceil_le.mpr hlt.le
      have hpos : 0 < Nat.ceil (x a * (n : ℝ)) := Nat.ceil_pos.mpr (mul_pos (hcube a).1 hn0)
      omega⟩
  have hx_sub {n : ℕ} (hn : 0 < n) : x ∈ levelBoxSubCube n (tup_n n hn) := fun a _ ↦ by
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpos : 0 < Nat.ceil (x a * (n : ℝ)) := Nat.ceil_pos.mpr (mul_pos (hcube a).1 hn0)
    have hm1 : ((Nat.ceil (x a * (n : ℝ)) - 1 : ℕ) : ℝ) < x a * (n : ℝ) := by
      by_contra hle; push Not at hle
      have hce : Nat.ceil (x a * (n : ℝ)) ≤ Nat.ceil (x a * (n : ℝ)) - 1 := Nat.ceil_le.mpr hle
      omega
    have hval_succ : ((tup_n n hn a).val : ℝ) + 1 = (Nat.ceil (x a * (n : ℝ)) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hpos
    exact ⟨(div_lt_iff₀ hn0).mpr hm1, (le_div_iff₀ hn0).mpr (hval_succ ▸ Nat.le_ceil _)⟩
  have hyn_lim (a : Fin k) : Tendsto
      (fun n : ℕ ↦ if hn : 0 < n then (((tup_n n hn a).val + 1 : ℕ) : ℝ) / (n : ℝ) else 0)
      atTop (𝓝 (x a)) := by
    refine tendsto_const_nhds.congr_dist ?_
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_ge_atTop 1, (Metric.tendsto_nhds.mp hinv) ε hε] with n hn hni
    have hn0 : 0 < n := hn
    have hx_a := (hx_sub hn0) a (Set.mem_univ a)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq, dite_eq_left hn0,
      abs_sub_comm]
    simp only [Nat.cast_add, Nat.cast_one] at hx_a ⊢
    have hdist_le : |(((tup_n n hn0 a).val : ℝ) + 1) / (n : ℝ) - x a| ≤ (n : ℝ)⁻¹ := by
      have hsub : (((tup_n n hn0 a).val : ℝ) + 1) / (n : ℝ) -
          ((tup_n n hn0 a).val : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ := by
        field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
      rw [abs_of_nonneg (sub_nonneg.mpr hx_a.2)]; linarith [hx_a.1]
    exact hdist_le.trans_lt
      (by simpa only [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ)⁻¹)]
        using hni)
  have hcond_c (a : Fin k) : ∀ᶠ n in atTop,
      (∀ hn : 0 < n, ((((tup_n n hn a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c a)) ↔ x a ∈ c a := by
    have hc_eq (y : ℝ) (hne_p : y ≠ p a) (hne_q : y ≠ q a) :
        y ∈ c a ↔ p a < y ∧ y < q a := by
      rcases hpq a with h | h <;> rw [h]
      · exact ⟨fun hy ↦ ⟨lt_of_le_of_ne hy.1 hne_p.symm, lt_of_le_of_ne hy.2 hne_q⟩,
          fun hy ↦ ⟨hy.1.le, hy.2.le⟩⟩
      · exact ⟨fun hy ↦ ⟨hy.1, lt_of_le_of_ne hy.2 hne_q⟩, fun hy ↦ ⟨hy.1, hy.2.le⟩⟩
    have hc_x := hc_eq (x a) (hnot_bad a).1 (hnot_bad a).2.1
    by_cases hxa : x a ∈ c a
    · obtain ⟨hpx, hxq⟩ := hc_x.mp hxa
      filter_upwards [eventually_ge_atTop 1, (hyn_lim a).eventually (Ioi_mem_nhds hpx),
        (hyn_lim a).eventually (Iio_mem_nhds hxq)] with n hn h1 h2
      have hn0 : 0 < n := hn
      rw [dite_eq_left hn0] at h1 h2
      refine iff_of_true (fun _ ↦ ?_) hxa
      rcases hpq a with h | h <;> rw [h]; exacts [⟨h1.le, h2.le⟩, ⟨h1, h2.le⟩]
    · rcases not_and_or.mp (mt hc_x.mpr hxa) with hle | hge
      · filter_upwards [eventually_ge_atTop 1, (hyn_lim a).eventually
          (Iio_mem_nhds (lt_of_le_of_ne (not_lt.mp hle) (hnot_bad a).1))] with n hn h1
        have hn0 : 0 < n := hn
        rw [dite_eq_left hn0] at h1
        refine iff_of_false (fun hmem ↦ ?_) hxa
        have hm := hmem hn0; rcases hpq a with h | h <;> rw [h] at hm <;> linarith [hm.1]
      · filter_upwards [eventually_ge_atTop 1, (hyn_lim a).eventually
          (Ioi_mem_nhds (lt_of_le_of_ne (not_lt.mp hge) (hnot_bad a).2.1.symm))] with n hn h1
        have hn0 : 0 < n := hn
        rw [dite_eq_left hn0] at h1
        refine iff_of_false (fun hmem ↦ ?_) hxa
        have hm := hmem hn0; rcases hpq a with h | h <;> rw [h] at hm <;> linarith [hm.2]
  have hcond_min (a : Fin k) : ∀ᶠ n in atTop,
      (∀ hn : 0 < n, tup_n n hn ⟨0, hk⟩ ≤ tup_n n hn a) ↔ x ⟨0, hk⟩ ≤ x a := by
    by_cases ha0 : a = ⟨0, hk⟩
    · subst ha0; exact Eventually.of_forall fun _ ↦ iff_of_true (fun _ ↦ le_rfl) le_rfl
    · rcases lt_or_gt_of_ne ((hnot_bad a).2.2 ha0) with hlt | hgt
      · filter_upwards [eventually_ge_atTop 1,
          (hyn_lim ⟨0, hk⟩).eventually_lt (hyn_lim a) hlt] with n hn hlt_n
        have hn0 : 0 < n := hn
        rw [dite_eq_left hn0, dite_eq_left hn0] at hlt_n
        refine iff_of_true (fun hn' ↦ ?_) hlt.le
        have hval : (tup_n n hn' ⟨0, hk⟩).val + 1 < (tup_n n hn' a).val + 1 := by
          exact_mod_cast (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn')).mp hlt_n
        exact Fin.le_def.mpr (by omega)
      · filter_upwards [eventually_ge_atTop 1,
          (hyn_lim a).eventually_lt (hyn_lim ⟨0, hk⟩) hgt] with n hn hlt_n
        have hn0 : 0 < n := hn
        rw [dite_eq_left hn0, dite_eq_left hn0] at hlt_n
        refine iff_of_false (fun hle ↦ ?_) (not_le_of_gt hgt)
        have hle' := Fin.le_def.mp (hle hn0)
        have hval' := Nat.cast_lt.mp
          ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn0)).mp hlt_n)
        omega
  have hev_eq : ∀ᶠ n in atTop, g n = target.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [eventually_ge_atTop 1, eventually_all.mpr hcond_c,
      eventually_all.mpr hcond_min] with n hn hc_n hmin_n
    have hn0 : 0 < n := hn
    have hg_val : g n = if tup_n n hn0 ∈ valid n then 1 else 0 := by
      dsimp only [g, levelBoxGridSum, valid]
      rw [ite_eq_left hn0]
      split_ifs with hmem
      · rw [Finset.sum_eq_single (tup_n n hn0) (fun t _ ht ↦ by
          simp [show x ∉ levelBoxSubCube n t from fun hxt ↦
            Set.disjoint_left.mp (pairwise_disjoint_levelBoxSubCube n ht) hxt (hx_sub hn0)])
          (fun hnot ↦ absurd hmem hnot)]
        simp [hx_sub hn0]
      · exact Finset.sum_eq_zero fun t ht ↦ by
          simp [show x ∉ levelBoxSubCube n t from fun hxt ↦ by
            have heq : t = tup_n n hn0 := by
              by_contra hne
              exact Set.disjoint_left.mp (pairwise_disjoint_levelBoxSubCube n hne)
                hxt (hx_sub hn0)
            exact hmem (heq ▸ ht)]
    have hvalid_iff : tup_n n hn0 ∈ valid n ↔ x ∈ target := by
      simp only [valid, mem_levelBoxValidTuples_iff, target, Set.mem_ofPred_eq]
      rw [and_comm]
      exact and_congr
        (forall_congr' fun a ↦ ⟨fun h ↦ (hc_n a).mp (fun _ ↦ h), fun h ↦ (hc_n a).mpr h hn0⟩)
        (forall_congr' fun a ↦
          ⟨fun h ↦ (hmin_n a).mp (fun _ ↦ h), fun h ↦ (hmin_n a).mpr h hn0⟩)
    rw [hg_val, Set.indicator_apply]
    by_cases hxt : x ∈ target
    · rw [ite_eq_left (hvalid_iff.mpr hxt), ite_eq_left hxt]
    · rw [ite_eq_right (mt hvalid_iff.mp hxt), ite_eq_right hxt]
  exact tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.symm)

private lemma ae_tendsto_levelBoxGridSum {k : ℕ} (hk : 0 < k) (c : Fin k → Set ℝ)
    (hc : ∀ a : Fin k, IsCubeInterval (c a)) :
    ∀ᵐ x ∂(volume : Measure (Fin k → ℝ)),
      Tendsto (fun n : ℕ ↦ levelBoxGridSum hk c n x)
      atTop
      (𝓝 ({x : Fin k → ℝ | (∀ a, x a ∈ c a) ∧ ∀ a, x ⟨0, hk⟩ ≤ x a}.indicator
        (fun _ ↦ (1 : ℝ)) x)) := by
  classical
  let target : Set (Fin k → ℝ) := {x | (∀ a, x a ∈ c a) ∧ ∀ a, x ⟨0, hk⟩ ≤ x a}
  let cubeSet : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1
  have htarget_sub : target ⊆ cubeSet := fun x hx a _ ↦ isCubeInterval_subset_Icc (hc a) (hx.1 a)
  let valid (n : ℕ) : Finset (Fin k → Fin n) := levelBoxValidTuples hk c n
  let g (n : ℕ) (x : Fin k → ℝ) : ℝ := levelBoxGridSum hk c n x
  have hsub_cube {n : ℕ} (hn : 0 < n) (tup : Fin k → Fin n) : levelBoxSubCube n tup ⊆ cubeSet := by
    intro x hx a _
    have hxa := hx a (Set.mem_univ a)
    have ht1 : (0 : ℝ) ≤ ((tup a).val : ℝ) / (n : ℝ) := by positivity
    have ht2 : ((tup a).val + 1 : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast (tup a).isLt)
    exact ⟨ht1.trans hxa.1.le, hxa.2.trans ht2⟩
  choose p q hp hq hpq using hc
  let bad : Set (Fin k → ℝ) :=
    (⋃ a : Fin k, {x | x a = 0} ∪ {x | x a = 1} ∪ {x | x a = p a} ∪ {x | x a = q a}) ∪
    (⋃ (a : Fin k) (_ : a ≠ ⟨0, hk⟩), {x | x ⟨0, hk⟩ = x a})
  have hbad_null : (volume : Measure (Fin k → ℝ)) bad = 0 := by
    refine measure_union_null (measure_iUnion_null fun a ↦ ?_)
      (measure_iUnion_null fun a ↦ measure_iUnion_null fun ha ↦
        volume_pi_hyperplane_coord_eq_zero ha.symm)
    exact measure_union_null (measure_union_null (measure_union_null
      (volume_pi_coord_eq_const_zero a 0) (volume_pi_coord_eq_const_zero a 1))
      (volume_pi_coord_eq_const_zero a (p a))) (volume_pi_coord_eq_const_zero a (q a))
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hbad_null
  by_contra hx_not
  have hnot_bad (a : Fin k) :
      x a ≠ 0 ∧ x a ≠ 1 ∧ x a ≠ p a ∧ x a ≠ q a ∧
      (a ≠ ⟨0, hk⟩ → x ⟨0, hk⟩ ≠ x a) :=
    ⟨fun h ↦ hx_not (Or.inl (Set.mem_iUnion.mpr ⟨a, Or.inl (Or.inl (Or.inl h))⟩)),
      fun h ↦ hx_not (Or.inl (Set.mem_iUnion.mpr ⟨a, Or.inl (Or.inl (Or.inr h))⟩)),
      fun h ↦ hx_not (Or.inl (Set.mem_iUnion.mpr ⟨a, Or.inl (Or.inr h)⟩)),
      fun h ↦ hx_not (Or.inl (Set.mem_iUnion.mpr ⟨a, Or.inr h⟩)),
      fun ha h ↦ hx_not (Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, h⟩⟩))⟩
  apply hx
  by_cases hcube : ∀ a : Fin k, 0 < x a ∧ x a < 1
  · exact tendsto_levelBoxGridSum_of_mem_Ioo hk c p q hpq hcube
      fun a ↦ ⟨(hnot_bad a).2.2.1, (hnot_bad a).2.2.2.1, (hnot_bad a).2.2.2.2⟩
  · have hx_not_cube : x ∉ cubeSet := fun hmem ↦ hcube fun a ↦
      ⟨lt_of_le_of_ne (hmem a (Set.mem_univ a)).1 (hnot_bad a).1.symm,
       lt_of_le_of_ne (hmem a (Set.mem_univ a)).2 (hnot_bad a).2.1⟩
    have hx_not_target : x ∉ target := fun h ↦ hx_not_cube (htarget_sub h)
    have hg_zero : ∀ᶠ n in atTop, g n x = 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : 0 < n := hn
      dsimp only [g, levelBoxGridSum]
      rw [ite_eq_left hn0]
      exact Finset.sum_eq_zero fun t _ ↦ by
        simp [show x ∉ levelBoxSubCube n t from fun hxt ↦ hx_not_cube (hsub_cube hn0 t hxt)]
    rw [Set.indicator_of_notMem hx_not_target]
    exact tendsto_const_nhds.congr' (hg_zero.mono fun _ h ↦ h.symm)

/-- Normalized lattice-point count inside a minimal-first cube box converges to its Lebesgue
volume. -/
theorem tendsto_card_levelBox_div_pow {k : ℕ} (hk : 0 < k) (c : Fin k → Set ℝ)
    (hc : ∀ a : Fin k, IsCubeInterval (c a)) :
    Tendsto
      (fun n : ℕ ↦ if 0 < n then
        ((Nat.card {tup : Fin k → Fin n //
          (∀ a, tup ⟨0, hk⟩ ≤ tup a) ∧ ∀ a, (((tup a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c a} : ℝ) /
          (n : ℝ) ^ k)
        else 0)
      atTop
      (𝓝 ((volume : Measure (Fin k → ℝ)).real
        {x : Fin k → ℝ | (∀ a, x a ∈ c a) ∧ ∀ a, x ⟨0, hk⟩ ≤ x a})) := by
  classical
  let target : Set (Fin k → ℝ) := {x | (∀ a, x a ∈ c a) ∧ ∀ a, x ⟨0, hk⟩ ≤ x a}
  have htarget_meas : MeasurableSet target := measurableSet_levelBoxCoords hk c hc
  let cubeSet : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1
  have hcube_meas : MeasurableSet cubeSet := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcube_vol : (volume : Measure (Fin k → ℝ)) cubeSet < ∞ := by
    rw [MeasureTheory.volume_pi_pi]; simp
  let valid (n : ℕ) : Finset (Fin k → Fin n) := levelBoxValidTuples hk c n
  let g (n : ℕ) (x : Fin k → ℝ) : ℝ := levelBoxGridSum hk c n x
  have hg_meas (n : ℕ) : AEStronglyMeasurable (g n) (volume : Measure (Fin k → ℝ)) := by
    dsimp only [g, levelBoxGridSum]
    split_ifs
    · refine (Finset.aemeasurable_fun_sum _ fun tup _ ↦ ?_).aestronglyMeasurable
      exact (measurable_const.indicator (measurableSet_levelBoxSubCube n tup)).aemeasurable
    · exact aemeasurable_const.aestronglyMeasurable
  let bound (x : Fin k → ℝ) : ℝ := cubeSet.indicator (fun _ ↦ (1 : ℝ)) x
  have hbound_int : Integrable bound (volume : Measure (Fin k → ℝ)) :=
    (integrableOn_const (hs := hcube_vol.ne)).integrable_indicator hcube_meas
  have hsub_cube {n : ℕ} (hn : 0 < n) (tup : Fin k → Fin n) : levelBoxSubCube n tup ⊆ cubeSet := by
    intro x hx a _
    have hxa := hx a (Set.mem_univ a)
    have ht1 : (0 : ℝ) ≤ ((tup a).val : ℝ) / (n : ℝ) := by positivity
    have ht2 : ((tup a).val + 1 : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast (tup a).isLt)
    exact ⟨ht1.trans hxa.1.le, hxa.2.trans ht2⟩
  have hg_bound (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Fin k → ℝ)), ‖g n x‖ ≤ bound x := by
    refine ae_of_all _ fun x ↦ ?_
    dsimp only [g, levelBoxGridSum, bound]
    change ‖if 0 < n then ∑ tup ∈ valid n, (levelBoxSubCube n tup).indicator (fun _ ↦ (1 : ℝ)) x
      else 0‖ ≤ _
    split_ifs with hn
    · by_cases hx : x ∈ cubeSet
      · rw [Set.indicator_of_mem hx]
        have h01 : 0 ≤ ∑ tup ∈ valid n, (levelBoxSubCube n tup).indicator (fun _ ↦ (1 : ℝ)) x ∧
            ∑ tup ∈ valid n, (levelBoxSubCube n tup).indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 := by
          refine ⟨Finset.sum_nonneg fun tup _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, ?_⟩
          by_cases hex : ∃ tup ∈ valid n, x ∈ levelBoxSubCube n tup
          · obtain ⟨tup₀, ht₀, hx₀⟩ := hex
            rw [Finset.sum_eq_single tup₀ (fun t _ ht ↦ by
              simp [show x ∉ levelBoxSubCube n t from fun hxt ↦
                Set.disjoint_left.mp (pairwise_disjoint_levelBoxSubCube n ht) hxt hx₀])
              (fun hnot ↦ absurd ht₀ hnot)]
            simp [hx₀]
          · push Not at hex
            rw [Finset.sum_eq_zero fun t ht ↦ by simp [hex t ht]]
            exact zero_le_one
        rw [Real.norm_eq_abs, abs_of_nonneg h01.1]
        exact h01.2
      · rw [Set.indicator_of_notMem hx]
        have h0 : ∑ tup ∈ valid n, (levelBoxSubCube n tup).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by
            simp [show x ∉ levelBoxSubCube n t from fun hxt ↦ hx (hsub_cube hn t hxt)]
        simp [h0]
    · simp [Set.indicator_nonneg]
  have htend_int := MeasureTheory.tendsto_integral_of_dominated_convergence bound hg_meas
    hbound_int hg_bound (ae_tendsto_levelBoxGridSum hk c hc)
  have hrhs : ∫ x, target.indicator (fun _ ↦ (1 : ℝ)) x ∂(volume : Measure (Fin k → ℝ)) =
      (volume : Measure (Fin k → ℝ)).real target := by
    rw [integral_indicator htarget_meas, setIntegral_const, smul_eq_mul, mul_one]
  rw [hrhs] at htend_int
  refine htend_int.congr fun n ↦ ?_
  dsimp only [g, levelBoxGridSum]
  change ∫ x, (if 0 < n then ∑ tup ∈ valid n, (levelBoxSubCube n tup).indicator (fun _ ↦ (1 : ℝ)) x
    else 0) ∂(volume : Measure (Fin k → ℝ)) = _
  split_ifs with hn
  · rw [integral_finsetSum _ fun t _ ↦
        (integrableOn_const (hs := by
          rw [volume_levelBoxSubCube hn t]
          exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hn.ne')))
          ).integrable_indicator (measurableSet_levelBoxSubCube n t)]
    have hterm (t : Fin k → Fin n) :
        ∫ x, (levelBoxSubCube n t).indicator (fun _ ↦ (1 : ℝ)) x ∂(volume : Measure (Fin k → ℝ)) =
          ((n : ℝ) ^ k)⁻¹ := by
      rw [integral_indicator (measurableSet_levelBoxSubCube n t), setIntegral_const, smul_eq_mul,
        mul_one, Measure.real, volume_levelBoxSubCube hn t, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow]
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    ext tup
    simp [valid, mem_levelBoxValidTuples_iff]
  · simp

/-- Single-level Lebesgue volume of a rectangular box `IsLevelBox` inside `CycleSpace` equals the
Lebesgue volume of the corresponding minimal-first coordinate box in `Fin k → ℝ`. -/
theorem cycleLevelMeasure_real_of_isLevelBox {k : ℕ} (hk : 0 < k) (c : Fin k → Set ℝ)
    (hc : ∀ a : Fin k, IsCubeInterval (c a)) :
    (cycleLevelMeasure k hk).real
        (CycleSpace.levelEmbed k hk '' {u : CycleLevel k | ∀ a : Fin k, u.1 a ∈ c a}) =
      (volume : Measure (Fin k → ℝ)).real
        {x : Fin k → ℝ | (∀ a, x a ∈ c a) ∧ ∀ a, x ⟨0, hk⟩ ≤ x a} := by
  let B := CycleSpace.levelEmbed k hk '' {u : CycleLevel k | ∀ a : Fin k, u.1 a ∈ c a}
  have hB : MeasurableSet B := measurableSet_of_isLevelBox ⟨k, hk, c, hc, rfl⟩
  rw [Measure.real, cycleLevelMeasure_apply hk hB]
  let eLp : (Fin k → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin k) := MeasurableEquiv.toLp 2 (Fin k → ℝ)
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  have hpre : eLp.symm ⁻¹' {x : Fin k → ℝ | (∀ a, x a ∈ c a) ∧ ∀ a, x ⟨0, hk⟩ ≤ x a} =
      Subtype.val '' (CycleSpace.levelEmbed k hk ⁻¹' B) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image, B]
    constructor
    · rintro ⟨hxc, hxmin⟩
      have hx_mem : x ∈ cycleLevelSet k :=
        (mem_cycleLevelSet_iff hk x).mpr ⟨fun a ↦ isCubeInterval_subset_Icc (hc a) (hxc a), hxmin⟩
      refine ⟨⟨x, hx_mem⟩, ⟨⟨x, hx_mem⟩, hxc, rfl⟩, rfl⟩
    · rintro ⟨⟨u, hu_mem⟩, ⟨v, hv, heq⟩, rfl⟩
      have huv : v = ⟨u, hu_mem⟩ := CycleSpace.levelEmbed_injective k hk heq
      subst huv
      exact ⟨hv, ((mem_cycleLevelSet_iff hk u).mp hu_mem).2⟩
  have hmeas_t : MeasurableSet {x : Fin k → ℝ | (∀ a, x a ∈ c a) ∧ ∀ a, x ⟨0, hk⟩ ≤ x a} :=
    measurableSet_levelBoxCoords hk c hc
  rw [← hpre, hmp.measure_preimage hmeas_t.nullMeasurableSet]
  rfl

end BoxesAndJordanLimits

end Papers.arxiv_2309_10721
