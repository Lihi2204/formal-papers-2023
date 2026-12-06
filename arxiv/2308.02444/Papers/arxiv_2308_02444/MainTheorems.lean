module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Stewart, "On sequences of integers
   with small prime factors", arXiv:2308.02444, https://arxiv.org/abs/2308.02444. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02444.Witnesses
public import TauCeti.NumberTheory.AbcConjecture

import Papers.arxiv_2308_02444.AbcGap
import Papers.arxiv_2308_02444.LowerBound
import Papers.arxiv_2308_02444.UpperBound

/-!
# Unified Main Gap Bounds, Abstract Sequence Transports, and Concrete Specializations

This module integrates the consecutive-gap lower bounds (`LowerBound`), infinite-family upper bounds
(`UpperBound`), conditional $abc$ gap divergence (`AbcGap`), and non-constant smoothness-threshold
witnesses (`Witnesses`) for C. L. Stewart, *On sequences of integers with small prime factors*
(`main.tex`):

* unified two-sided Theorem 1 gap bounds combining the lower bound
  $n_{i+1} - n_i > n_i / (\log n_i)^{\delta(c y(n_{i+1}))}$ for all $i \ge 3$ with the existence of
  infinitely many $i \ge 1$ satisfying
  $n_{i+1} - n_i < n_i \exp(c_1 y(n_i)) / (\log n_i)^{\pi(\lfloor y(\sqrt{n_i}) \rfloor_+) - 1}$,
  both per-threshold (`Nat.smoothSeq_gap_bounds`), with universal constants across all thresholds
  (`Nat.uniform_smoothSeq_gap_bounds`), and for arbitrary $1$-indexed enumerations satisfying
  `Nat.IsSmoothSeq` (`Nat.isSmoothSeq_gap_bounds`);
* abstract `Nat.IsSmoothSeq` transports of the unconditional consecutive-gap lower bound and
  gap-divergence theorems (`Nat.exists_isSmoothSeq_gap_lower_bound`,
  `Nat.tendsto_isSmoothSeq_gap_atTop_of_isLittleO`, and
  `Nat.tendsto_isSmoothSeq_sub_atTop_of_isLittleO`);
* concrete end-to-end instantiations on the unbounded iterated-logarithm witness
  `Real.slowSmoothBound` ($y(x) = \max(3, \sqrt{\log_2 x})$) establishing two-sided gap bounds and
  unconditional gap divergence (`Nat.smoothSeq_slowSmoothBound_gap_bounds`,
  `Nat.tendsto_smoothSeq_slowSmoothBound_gap_atTop`), and on the faster-growing witness
  `Real.sqrtLogSmoothBound` ($y(x) = \max(3, \sqrt{\max(0, \log x)})$) outside the unconditional
  regime establishing conditional gap divergence under `TauCeti.AbcConjecture`
  (`Nat.tendsto_smoothSeq_sqrtLogSmoothBound_gap_atTop_of_abcConjecture`).

The conditional specialization `Nat.tendsto_smoothSeq_sqrtLogSmoothBound_gap_atTop_of_abcConjecture`
is proved under standard Lean axioms; the unconditional theorems incorporate Matveev's linear-form
lower bound (`PaperLib.Real.matveev_linearForm_log`) via `LowerBound`.

## Main declarations

- `Nat.smoothSeq_gap_bounds`, `Nat.uniform_smoothSeq_gap_bounds`, `Nat.isSmoothSeq_gap_bounds`:
  unified two-sided consecutive-gap bounds of Theorem 1 (per-$y$, uniform in $y$, and abstract
  `Nat.IsSmoothSeq` forms).
- `Nat.exists_isSmoothSeq_gap_lower_bound`, `Nat.tendsto_isSmoothSeq_gap_atTop_of_isLittleO`,
  `Nat.tendsto_isSmoothSeq_sub_atTop_of_isLittleO`: `Nat.IsSmoothSeq` transports of the
  unconditional consecutive-gap lower bound and gap divergence.
- `Nat.smoothSeq_slowSmoothBound_gap_bounds`,
  `Nat.tendsto_smoothSeq_slowSmoothBound_gap_atTop`: unconditional two-sided gap bounds and gap
  divergence for the concrete unbounded threshold `Real.slowSmoothBound`.
- `Nat.tendsto_smoothSeq_sqrtLogSmoothBound_gap_atTop_of_abcConjecture`: conditional gap divergence
  under `TauCeti.AbcConjecture` for the concrete threshold `Real.sqrtLogSmoothBound` outside the
  unconditional iterated-logarithm regime.

## Source correspondence

- Section 1, Theorem 1 (`\label{Theorem 1}`, Eqs. `\label{6}` & `\label{7}`, lines 152–163):
  `Nat.smoothSeq_gap_bounds`, `Nat.uniform_smoothSeq_gap_bounds`, `Nat.isSmoothSeq_gap_bounds`,
  `Nat.exists_isSmoothSeq_gap_lower_bound`, `Nat.smoothSeq_slowSmoothBound_gap_bounds`.
- Section 1, unconditional gap divergence under Eq. `\label{4}` (`\label{eq1}`, lines 135–138 &
  166–169): `Nat.tendsto_isSmoothSeq_gap_atTop_of_isLittleO`,
  `Nat.tendsto_isSmoothSeq_sub_atTop_of_isLittleO`,
  `Nat.tendsto_smoothSeq_slowSmoothBound_gap_atTop`.
- Section 1, conditional gap divergence under Eq. `\label{5}` (`\label{Theorem 2}`, `\label{eq1}`,
  lines 139–142 & 176–188):
  `Nat.tendsto_smoothSeq_sqrtLogSmoothBound_gap_atTop_of_abcConjecture`.

## Formalization notes

None.
-/

public section

namespace Nat

/-- Unified two-sided consecutive-gap bounds for $n_i = \mathrm{smoothSeq}\ y\ i$: for every
function $y : \mathbb{R} \to \mathbb{R}$ that is nondecreasing on $(0, \infty)$ with $y(x) \ge 3$
for all $x > 0$, there exist $c > 0$ such that
$n_i / (\log n_i)^{\delta(c y(n_{i+1}))} < n_{i+1} - n_i$ for all $i \ge 3$ and $c_1 > 0$ such that
$n_{i+1} - n_i < n_i \exp(c_1 y(n_i)) / (\log n_i)^{\pi(\lfloor y(\sqrt{n_i}) \rfloor_+) - 1}$ for
infinitely many $i \ge 1$. -/
theorem smoothSeq_gap_bounds
    (y : ℝ → ℝ) (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x) :
    (∃ c > 0, ∀ i ≥ 3,
      (Nat.smoothSeq y i : ℝ) /
          (Real.log (Nat.smoothSeq y i)) ^
            Real.stewartDelta (c * y (Nat.smoothSeq y (i + 1))) <
        (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i) ∧
    (∃ c₁ > 0,
      {i : ℕ | 1 ≤ i ∧
        (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i <
          (Nat.smoothSeq y i : ℝ) * Real.exp (c₁ * y (Nat.smoothSeq y i)) /
            (Real.log (Nat.smoothSeq y i)) ^
              (Nat.primeCounting ⌊y (Real.sqrt (Nat.smoothSeq y i))⌋₊ - 1)}.Infinite) :=
  ⟨exists_smoothSeq_gap_lower_bound y hy_mono hy_ge,
    exists_infinite_smoothSeq_gap_upper_bound y hy_mono hy_ge⟩

/-- Uniform two-sided consecutive-gap bounds across all smoothness thresholds: there exist absolute
constants $c > 0$ and $c_1 > 0$ such that every nondecreasing function
$y : (0, \infty) \to [3, \infty)$ satisfies both the lower bound for all $i \ge 3$ and the upper
bound for infinitely many $i \ge 1$. -/
theorem uniform_smoothSeq_gap_bounds :
    ∃ c > 0, ∃ c₁ > 0, ∀ (y : ℝ → ℝ),
      MonotoneOn y (Set.Ioi 0) →
      (∀ x > 0, 3 ≤ y x) →
      (∀ i ≥ 3,
        (Nat.smoothSeq y i : ℝ) /
            (Real.log (Nat.smoothSeq y i)) ^
              Real.stewartDelta (c * y (Nat.smoothSeq y (i + 1))) <
          (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i) ∧
      {i : ℕ | 1 ≤ i ∧
        (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i <
          (Nat.smoothSeq y i : ℝ) * Real.exp (c₁ * y (Nat.smoothSeq y i)) /
            (Real.log (Nat.smoothSeq y i)) ^
              (Nat.primeCounting ⌊y (Real.sqrt (Nat.smoothSeq y i))⌋₊ - 1)}.Infinite := by
  obtain ⟨c, hc, hlow⟩ := exists_uniform_smoothSeq_gap_lower_bound
  obtain ⟨c₁, hc₁, hup⟩ := exists_uniform_infinite_smoothSeq_gap_upper_bound
  exact ⟨c, hc, c₁, hc₁, fun y hy_mono hy_ge ↦ ⟨hlow y hy_mono hy_ge, hup y hy_mono hy_ge⟩⟩

/-- Consecutive-gap lower bound for any $1$-indexed strictly increasing enumeration $n$ satisfying
`Nat.IsSmoothSeq y n`, where $y$ is nondecreasing on $(0, \infty)$ with $y(x) \ge 3$ for all
$x > 0$. -/
theorem exists_isSmoothSeq_gap_lower_bound
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    {n : ℕ → ℕ} (hn : Nat.IsSmoothSeq y n) :
    ∃ c > 0, ∀ i ≥ 3,
      (n i : ℝ) / (Real.log (n i)) ^ Real.stewartDelta (c * y (n (i + 1))) <
        (n (i + 1) : ℝ) - n i := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  obtain ⟨c, hc, hlow⟩ := exists_smoothSeq_gap_lower_bound y hy_mono hy_ge
  refine ⟨c, hc, fun i hi3 ↦ ?_⟩
  rw [hn.eq_smoothSeq hy2 (by omega : 1 ≤ i), hn.eq_smoothSeq hy2 (by omega : 1 ≤ i + 1)]
  exact hlow i hi3

/-- Unified two-sided consecutive-gap bounds transported to any $1$-indexed strictly increasing
enumeration $n$ satisfying `Nat.IsSmoothSeq y n`. -/
theorem isSmoothSeq_gap_bounds
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    {n : ℕ → ℕ} (hn : Nat.IsSmoothSeq y n) :
    (∃ c > 0, ∀ i ≥ 3,
      (n i : ℝ) / (Real.log (n i)) ^ Real.stewartDelta (c * y (n (i + 1))) <
        (n (i + 1) : ℝ) - n i) ∧
    (∃ c₁ > 0,
      {i : ℕ | 1 ≤ i ∧
        (n (i + 1) : ℝ) - n i <
          (n i : ℝ) * Real.exp (c₁ * y (n i)) /
            (Real.log (n i)) ^
              (Nat.primeCounting ⌊y (Real.sqrt (n i))⌋₊ - 1)}.Infinite) :=
  ⟨exists_isSmoothSeq_gap_lower_bound hy_mono hy_ge hn,
    exists_infinite_isSmoothSeq_gap_upper_bound hy_mono hy_ge hn⟩

/-- Unconditional real consecutive-gap divergence $(n_{i+1} : \mathbb{R}) - n_i \to +\infty$ for any
sequence $n$ satisfying `Nat.IsSmoothSeq y n` when $y(m) = o(\log_2 m \log_3 m / \log_4 m)$. -/
theorem tendsto_isSmoothSeq_gap_atTop_of_isLittleO
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    {n : ℕ → ℕ} (hn : Nat.IsSmoothSeq y n)
    (hy_o : (fun m : ℕ ↦ y m) =o[Filter.atTop]
      fun m : ℕ ↦ Real.iterClipLog 2 m * Real.iterClipLog 3 m / Real.iterClipLog 4 m) :
    Filter.Tendsto (fun i : ℕ ↦ (n (i + 1) : ℝ) - n i) Filter.atTop Filter.atTop := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  refine (tendsto_smoothSeq_gap_atTop_of_isLittleO hy_mono hy_ge hy_o).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with i hi
  rw [hn.eq_smoothSeq hy2 hi, hn.eq_smoothSeq hy2 (by omega : 1 ≤ i + 1)]

/-- Unconditional natural-number consecutive-gap divergence $n_{i+1} - n_i \to \infty$ for any
sequence $n$ satisfying `Nat.IsSmoothSeq y n` when $y(m) = o(\log_2 m \log_3 m / \log_4 m)$. -/
theorem tendsto_isSmoothSeq_sub_atTop_of_isLittleO
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    {n : ℕ → ℕ} (hn : Nat.IsSmoothSeq y n)
    (hy_o : (fun m : ℕ ↦ y m) =o[Filter.atTop]
      fun m : ℕ ↦ Real.iterClipLog 2 m * Real.iterClipLog 3 m / Real.iterClipLog 4 m) :
    Filter.Tendsto (fun i : ℕ ↦ n (i + 1) - n i) Filter.atTop Filter.atTop := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  refine (tendsto_smoothSeq_sub_atTop_of_isLittleO hy_mono hy_ge hy_o).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with i hi
  rw [hn.eq_smoothSeq hy2 hi, hn.eq_smoothSeq hy2 (by omega : 1 ≤ i + 1)]

/-- Concrete unconditional two-sided consecutive-gap bounds instantiated on the unbounded smoothness
threshold `Real.slowSmoothBound` ($y(x) = \max(3, \sqrt{\log_2 x})$). -/
theorem smoothSeq_slowSmoothBound_gap_bounds :
    (∃ c > 0, ∀ i ≥ 3,
      (Nat.smoothSeq Real.slowSmoothBound i : ℝ) /
          (Real.log (Nat.smoothSeq Real.slowSmoothBound i)) ^
            Real.stewartDelta
              (c * Real.slowSmoothBound (Nat.smoothSeq Real.slowSmoothBound (i + 1))) <
        (Nat.smoothSeq Real.slowSmoothBound (i + 1) : ℝ) -
          Nat.smoothSeq Real.slowSmoothBound i) ∧
    (∃ c₁ > 0,
      {i : ℕ | 1 ≤ i ∧
        (Nat.smoothSeq Real.slowSmoothBound (i + 1) : ℝ) -
            Nat.smoothSeq Real.slowSmoothBound i <
          (Nat.smoothSeq Real.slowSmoothBound i : ℝ) *
            Real.exp
              (c₁ * Real.slowSmoothBound (Nat.smoothSeq Real.slowSmoothBound i)) /
            (Real.log (Nat.smoothSeq Real.slowSmoothBound i)) ^
              (Nat.primeCounting
                ⌊Real.slowSmoothBound
                  (Real.sqrt (Nat.smoothSeq Real.slowSmoothBound i))⌋₊ - 1)}.Infinite) :=
  smoothSeq_gap_bounds Real.slowSmoothBound Real.monotoneOn_slowSmoothBound
    (fun x _ ↦ Real.three_le_slowSmoothBound x)

/-- Concrete unconditional consecutive-gap divergence $(n_{i+1} : \mathbb{R}) - n_i \to +\infty$
for the unbounded smoothness threshold `Real.slowSmoothBound`
($y(x) = \max(3, \sqrt{\log_2 x})$). -/
theorem tendsto_smoothSeq_slowSmoothBound_gap_atTop :
    Filter.Tendsto
      (fun i : ℕ ↦
        (Nat.smoothSeq Real.slowSmoothBound (i + 1) : ℝ) -
          Nat.smoothSeq Real.slowSmoothBound i)
      Filter.atTop Filter.atTop :=
  tendsto_smoothSeq_gap_atTop_of_isLittleO Real.monotoneOn_slowSmoothBound
    (fun x _ ↦ Real.three_le_slowSmoothBound x)
    Real.isLittleO_slowSmoothBound_iterClipLog

/-- Concrete conditional consecutive-gap divergence $(n_{i+1} : \mathbb{R}) - n_i \to +\infty$ under
`TauCeti.AbcConjecture` for the intermediate smoothness threshold `Real.sqrtLogSmoothBound`
($y(x) = \max(3, \sqrt{\max(0, \log x)})$) outside the unconditional iterated-logarithm regime. -/
theorem tendsto_smoothSeq_sqrtLogSmoothBound_gap_atTop_of_abcConjecture
    (hAbc : TauCeti.AbcConjecture) :
    Filter.Tendsto
      (fun i : ℕ ↦
        (Nat.smoothSeq Real.sqrtLogSmoothBound (i + 1) : ℝ) -
          Nat.smoothSeq Real.sqrtLogSmoothBound i)
      Filter.atTop Filter.atTop :=
  tendsto_smoothSeq_gap_atTop_of_abcConjecture hAbc Real.monotoneOn_sqrtLogSmoothBound
    (fun x _ ↦ Real.three_le_sqrtLogSmoothBound x)
    Real.isLittleO_sqrtLogSmoothBound_log

end Nat

end
