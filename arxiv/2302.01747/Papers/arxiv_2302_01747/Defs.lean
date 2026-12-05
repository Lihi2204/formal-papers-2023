module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "Approximation by Egyptian
   Fractions and the Weak Greedy Algorithm", arXiv:2302.01747, https://arxiv.org/abs/2302.01747.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.EgyptianGreedy.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Basic Properties for the Weak Greedy Approximation Algorithm

This module formalizes the foundational definitions and basic properties from Section 1 of
Hùng Việt Chu, *Approximation by Egyptian fractions and the weak greedy algorithm*
(`arXiv:2302.01747`).

## Main declarations

- `greedyDenom`: abbreviation for the canonical greedy denominator map
  `Real.egyptianGreedyStep` ($G(\theta) = \lfloor 1/\theta \rfloor + 1$ for $\theta \in (0, 1]$),
  together with its characterizing bracket $1 / G(\theta) < \theta \le 1 / (G(\theta) - 1)$.
- `partialInvSum`: partial sum $\sum_{i < n} 1 / b_i$ of Egyptian fractions.
- `IsGreedyUnderapprox`: the greedy underapproximation algorithm (GUA), its equivalence with
  `Real.egyptianGreedy`, its quadratic growth bound $a_{n+1} \ge a_n^2 - a_n + 1$, strict
  monotonicity, and convergence to $\theta$.
- `IsWgaa` and `IsProducedByWgaa`: the $(t, \Lambda)$-weak greedy approximation algorithm (WGAA)
  for $t \ge 1$ and an infinite index set $\Lambda \subseteq \mathbb{N}$.
- `IsWeakGreedyApprox` and `isWeakGreedyApprox_iff_hasSum`: weak greedy approximations of
  $\theta$ and the proof that the greedy lower bound $G(\theta - \sum_{i < n} 1/b_i) \le b_n$ is
  automatically satisfied whenever $\sum_{n=0}^\infty 1/b_n = \theta$ with $b_n \ge 1$.

## Source correspondence

- Section 1 (`arXiv:2302.01747`, lines 122–158): definitions of $G(\theta)$, GUA (`\eqref{e1}`),
  $(t, \Lambda)$-WGAA (`\eqref{e4}`), and weak greedy approximation (`\eqref{e6}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01747

open Filter Finset Set

/-- The greedy denominator function $G(\theta) = \lfloor 1 / \theta \rfloor + 1$ on $(0, 1]$,
defined directly via the canonical `Real.egyptianGreedyStep` carrier from `PaperLib`. -/
noncomputable def greedyDenom (θ : ℝ) : ℕ :=
  Real.egyptianGreedyStep θ

@[simp]
theorem greedyDenom_eq_egyptianGreedyStep (θ : ℝ) : greedyDenom θ = Real.egyptianGreedyStep θ :=
  rfl

lemma greedyDenom_def (θ : ℝ) : greedyDenom θ = ⌊1 / θ⌋₊ + 1 :=
  Real.egyptianGreedyStep_def θ

/-- For every $\theta \in \mathbb{R}$, $1 \le G(\theta)$. -/
theorem one_le_greedyDenom (θ : ℝ) : 1 ≤ greedyDenom θ :=
  Real.egyptianGreedyStep_pos θ

/-- For $\theta \in (0, 1]$, we have $2 \le G(\theta)$. -/
theorem two_le_greedyDenom {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) : 2 ≤ greedyDenom θ :=
  Real.two_le_egyptianGreedyStep h0 h1

/-- For $\theta > 0$, we have $1 / G(\theta) < \theta$. -/
theorem inv_greedyDenom_lt {θ : ℝ} (h0 : 0 < θ) : (1 : ℝ) / greedyDenom θ < θ := by
  have hpos : (0 : ℝ) < greedyDenom θ := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_greedyDenom θ)
  rw [div_lt_iff₀ hpos, greedyDenom_def, Nat.cast_add, Nat.cast_one]
  have hlt : 1 / θ < (⌊1 / θ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / θ)
  calc
    (1 : ℝ) = θ * (1 / θ) := by field_simp
    _ < θ * ((⌊1 / θ⌋₊ : ℝ) + 1) := mul_lt_mul_of_pos_left hlt h0

/-- For $\theta \in (0, 1]$, we have $\theta \le 1 / (G(\theta) - 1)$. -/
theorem le_inv_greedyDenom_sub_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    θ ≤ (1 : ℝ) / (greedyDenom θ - 1 : ℕ) := by
  have h2 : 2 ≤ greedyDenom θ := two_le_greedyDenom h0 h1
  have hsub : ((greedyDenom θ - 1 : ℕ) : ℝ) = (⌊1 / θ⌋₊ : ℝ) := by
    rw [greedyDenom_def]
    simp
  have hpos : (0 : ℝ) < (greedyDenom θ - 1 : ℕ) := by
    exact_mod_cast (show 0 < greedyDenom θ - 1 by omega)
  rw [le_div_iff₀ hpos, hsub]
  have hfl : (⌊1 / θ⌋₊ : ℝ) ≤ 1 / θ := Nat.floor_le (div_nonneg zero_le_one h0.le)
  calc
    θ * (⌊1 / θ⌋₊ : ℝ) ≤ θ * (1 / θ) := mul_le_mul_of_nonneg_left hfl h0.le
    _ = 1 := by field_simp

/-- Characterization of $G(\theta)$: for $\theta \in (0, 1]$ and $a \in \mathbb{N}$,
$G(\theta) = a$ if and only if $a \ge 2$ and $1 / a < \theta \le 1 / (a - 1)$. -/
theorem greedyDenom_eq_iff {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (a : ℕ) :
    greedyDenom θ = a ↔ 2 ≤ a ∧ (1 : ℝ) / a < θ ∧ θ ≤ (1 : ℝ) / (a - 1 : ℕ) := by
  constructor
  · rintro rfl
    exact ⟨two_le_greedyDenom h0 h1, inv_greedyDenom_lt h0, le_inv_greedyDenom_sub_one h0 h1⟩
  · rintro ⟨ha2, hlt, hle⟩
    have ha1 : 1 ≤ a := by omega
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have ha1_pos : (0 : ℝ) < (a - 1 : ℕ) := by exact_mod_cast (show 0 < a - 1 by omega)
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) ha1
    have hlow : ((a - 1 : ℕ) : ℝ) ≤ 1 / θ := by
      rw [le_div_iff₀ h0, mul_comm]
      exact (le_div_iff₀ ha1_pos).mp hle
    have hhigh : 1 / θ < (a : ℝ) := by
      rw [div_lt_iff₀ h0, mul_comm]
      exact (div_lt_iff₀ ha_pos).mp hlt
    have hfl : ⌊1 / θ⌋₊ = a - 1 := by
      rw [Nat.floor_eq_iff (div_nonneg zero_le_one h0.le)]
      refine ⟨hlow, ?_⟩
      rw [hcast]
      linarith
    rw [greedyDenom_def, hfl]
    omega

/-- Antitonicity of $G$ on $(0, 1]$: if $0 < \theta_1 \le \theta_2$, then
$G(\theta_2) \le G(\theta_1)$. -/
theorem greedyDenom_anti {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : θ₁ ≤ θ₂) :
    greedyDenom θ₂ ≤ greedyDenom θ₁ := by
  rw [greedyDenom_def, greedyDenom_def]
  have hdiv : 1 / θ₂ ≤ 1 / θ₁ := one_div_le_one_div_of_le h0 h12
  exact Nat.add_le_add_right (Nat.floor_mono hdiv) 1

/-- If $0 < \theta$, $1 \le a$, and $1 / a < \theta$, then $G(\theta) \le a$. -/
theorem greedyDenom_le_of_inv_lt {θ : ℝ} {a : ℕ} (h0 : 0 < θ) (ha : 1 ≤ a)
    (hlt : (1 : ℝ) / a < θ) : greedyDenom θ ≤ a := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hhigh : 1 / θ < (a : ℝ) := by
    rw [div_lt_iff₀ h0, mul_comm]
    exact (div_lt_iff₀ ha_pos).mp hlt
  have hfl : ⌊1 / θ⌋₊ < a := (Nat.floor_lt (div_nonneg zero_le_one h0.le)).mpr hhigh
  rw [greedyDenom_def]
  omega

/-- If $0 < \theta$, $2 \le a$, and $\theta \le 1 / (a - 1)$, then $a \le G(\theta)$. -/
theorem le_greedyDenom_of_le_inv {θ : ℝ} {a : ℕ} (h0 : 0 < θ) (ha : 2 ≤ a)
    (hle : θ ≤ (1 : ℝ) / (a - 1 : ℕ)) : a ≤ greedyDenom θ := by
  have ha1_pos : (0 : ℝ) < (a - 1 : ℕ) := by exact_mod_cast (show 0 < a - 1 by omega)
  have hlow : ((a - 1 : ℕ) : ℝ) ≤ 1 / θ := by
    rw [le_div_iff₀ h0, mul_comm]
    exact (le_div_iff₀ ha1_pos).mp hle
  have hfl : a - 1 ≤ ⌊1 / θ⌋₊ := Nat.le_floor hlow
  rw [greedyDenom_def]
  omega

/-- Partial sum $\sum_{i < n} 1 / b_i$ of the first $n$ Egyptian fractions of a sequence $b$. -/
noncomputable def partialInvSum (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 : ℝ) / b i

lemma partialInvSum_def (b : ℕ → ℕ) (n : ℕ) :
    partialInvSum b n = ∑ i ∈ Finset.range n, (1 : ℝ) / b i :=
  rfl

@[simp]
lemma partialInvSum_zero (b : ℕ → ℕ) : partialInvSum b 0 = 0 := by
  simp [partialInvSum_def]

@[simp]
lemma partialInvSum_succ (b : ℕ → ℕ) (n : ℕ) :
    partialInvSum b (n + 1) = partialInvSum b n + (1 : ℝ) / b n := by
  simp [partialInvSum_def, Finset.sum_range_succ]

/-- Partial sums of Egyptian fractions are non-negative. -/
theorem partialInvSum_nonneg (b : ℕ → ℕ) (n : ℕ) : 0 ≤ partialInvSum b n := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  positivity

/-- Partial sums of Egyptian fractions are monotone non-decreasing in $n$. -/
theorem partialInvSum_mono (b : ℕ → ℕ) : Monotone (partialInvSum b) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [partialInvSum_succ]
  have h : (0 : ℝ) ≤ (1 : ℝ) / b n := by positivity
  linarith

/-- If every denominator is positive ($1 \le b_n$), the partial sums are strictly increasing. -/
theorem partialInvSum_strictMono {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    StrictMono (partialInvSum b) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [partialInvSum_succ]
  have hpos : (0 : ℝ) < (1 : ℝ) / b n := by
    have : (0 : ℝ) < b n := by exact_mod_cast hb n
    positivity
  linarith

/-- If $1 \le b_n$ for all $n$ and $\sum_{n=0}^\infty 1 / b_n = \theta$, then every finite
partial sum is strictly less than $\theta$. -/
theorem partialInvSum_lt_of_hasSum {b : ℕ → ℕ} {θ : ℝ} (hb : ∀ n, 1 ≤ b n)
    (hsum : HasSum (fun n ↦ (1 : ℝ) / b n) θ) (n : ℕ) : partialInvSum b n < θ := by
  have hnonneg : ∀ i, 0 ≤ (1 : ℝ) / b i := fun i ↦ by positivity
  have hle1 : partialInvSum b (n + 1) ≤ θ :=
    sum_le_hasSum (Finset.range (n + 1)) (fun i _ ↦ hnonneg i) hsum
  have hlt : partialInvSum b n < partialInvSum b (n + 1) :=
    partialInvSum_strictMono hb (Nat.lt_succ_self n)
  linarith

/-- Predicate stating that $(a_n)_{n=0}^\infty$ is produced by the greedy underapproximation
algorithm (GUA) applied to $\theta$: $a_n = G(\theta - \sum_{i < n} 1 / a_i)$ for all $n$. -/
def IsGreedyUnderapprox (θ : ℝ) (a : ℕ → ℕ) : Prop :=
  ∀ n, a n = greedyDenom (θ - partialInvSum a n)

lemma isGreedyUnderapprox_iff (θ : ℝ) (a : ℕ → ℕ) :
    IsGreedyUnderapprox θ a ↔ ∀ n, a n = greedyDenom (θ - partialInvSum a n) :=
  Iff.rfl

/-- Any sequence produced by the GUA equals the canonical `Real.egyptianGreedy θ` sequence from
`PaperLib`. -/
theorem IsGreedyUnderapprox.eq_egyptianGreedy {θ : ℝ} {a : ℕ → ℕ}
    (ha : IsGreedyUnderapprox θ a) : a = Real.egyptianGreedy θ := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hsum : partialInvSum a n =
        ∑ i ∈ Finset.range n, 1 / (Real.egyptianGreedy θ i : ℝ) := by
      rw [partialInvSum_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ih i (Finset.mem_range.mp hi)]
    rw [ha n, hsum, ← Real.egyptianGreedyRem_eq_sub_sum, Real.egyptianGreedy_def]
    rfl

/-- Characterization of the GUA in terms of the canonical `Real.egyptianGreedy` sequence. -/
theorem isGreedyUnderapprox_iff_eq_egyptianGreedy (θ : ℝ) (a : ℕ → ℕ) :
    IsGreedyUnderapprox θ a ↔ a = Real.egyptianGreedy θ := by
  refine ⟨IsGreedyUnderapprox.eq_egyptianGreedy, ?_⟩
  rintro rfl n
  rw [Real.egyptianGreedy_def, Real.egyptianGreedyRem_eq_sub_sum]
  rfl

/-- Every term produced by the GUA on $\theta \in (0, 1]$ satisfies $a_n \ge 2$ and
$0 < \theta - \sum_{i < n} 1 / a_i \le 1$. -/
theorem IsGreedyUnderapprox.two_le_and_rem_mem {θ : ℝ} {a : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (ha : IsGreedyUnderapprox θ a) (n : ℕ) :
    2 ≤ a n ∧ 0 < θ - partialInvSum a n ∧ θ - partialInvSum a n ≤ 1 := by
  induction n with
  | zero =>
    have hrem : θ - partialInvSum a 0 = θ := by simp
    have ha0 : a 0 = greedyDenom θ := by simpa [hrem] using ha 0
    refine ⟨?_, ?_, ?_⟩
    · rw [ha0]
      exact two_le_greedyDenom h0 h1
    · linarith
    · linarith
  | succ n ih =>
    rcases ih with ⟨han, hrem0, hrem1⟩
    have han_eq : a n = greedyDenom (θ - partialInvSum a n) := ha n
    have hinv_lt : (1 : ℝ) / a n < θ - partialInvSum a n := by
      rw [han_eq]
      exact inv_greedyDenom_lt hrem0
    have hrem_succ : θ - partialInvSum a (n + 1) = (θ - partialInvSum a n) - (1 : ℝ) / a n := by
      rw [partialInvSum_succ]
      ring
    have hrem0' : 0 < θ - partialInvSum a (n + 1) := by linarith
    have hinv_nonneg : (0 : ℝ) ≤ (1 : ℝ) / a n := by positivity
    have hrem1' : θ - partialInvSum a (n + 1) ≤ 1 := by linarith
    have ha_succ : a (n + 1) = greedyDenom (θ - partialInvSum a (n + 1)) := ha (n + 1)
    refine ⟨?_, hrem0', hrem1'⟩
    rw [ha_succ]
    exact two_le_greedyDenom hrem0' hrem1'

/-- Quadratic growth step (`\eqref{e1}`) for the greedy underapproximation algorithm:
$a_{n+1} \ge a_n^2 - a_n + 1$. -/
theorem IsGreedyUnderapprox.step_sq_sub_add_one {θ : ℝ} {a : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (ha : IsGreedyUnderapprox θ a) (n : ℕ) : a n ^ 2 - a n + 1 ≤ a (n + 1) := by
  rcases ha.two_le_and_rem_mem h0 h1 n with ⟨han, hrem0, hrem1⟩
  rcases ha.two_le_and_rem_mem h0 h1 (n + 1) with ⟨_, hrem0', _⟩
  have han1 : 1 ≤ a n := by omega
  have han_eq : a n = greedyDenom (θ - partialInvSum a n) := ha n
  have hasucc_eq : a (n + 1) = greedyDenom (θ - partialInvSum a (n + 1)) := ha (n + 1)
  have hle_sub : θ - partialInvSum a n ≤ (1 : ℝ) / (a n - 1 : ℕ) := by
    rw [han_eq]
    exact le_inv_greedyDenom_sub_one hrem0 hrem1
  have hlt_succ : (1 : ℝ) / a (n + 1) < θ - partialInvSum a (n + 1) := by
    rw [hasucc_eq]
    exact inv_greedyDenom_lt hrem0'
  have han_real : (2 : ℝ) ≤ a n := by exact_mod_cast han
  have hsub_cast : ((a n - 1 : ℕ) : ℝ) = (a n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) han1
  have hrem_succ : θ - partialInvSum a (n + 1) = (θ - partialInvSum a n) - (1 : ℝ) / a n := by
    rw [partialInvSum_succ]
    ring
  have hbound : (1 : ℝ) / a (n + 1) < (1 : ℝ) / ((a n : ℝ) * ((a n : ℝ) - 1)) := by
    calc
      (1 : ℝ) / a (n + 1) < (θ - partialInvSum a n) - (1 : ℝ) / a n := by linarith
      _ ≤ (1 : ℝ) / ((a n : ℝ) - 1) - (1 : ℝ) / a n := by
        rw [← hsub_cast]
        linarith
      _ = (1 : ℝ) / ((a n : ℝ) * ((a n : ℝ) - 1)) := by
        have h1' : (a n : ℝ) - 1 ≠ 0 := by linarith
        have h2' : (a n : ℝ) ≠ 0 := by linarith
        field_simp
        ring
  have hpos1 : (0 : ℝ) < a (n + 1) := by
    have := (ha.two_le_and_rem_mem h0 h1 (n + 1)).1
    exact_mod_cast (show 0 < a (n + 1) by omega)
  have hpos2 : (0 : ℝ) < (a n : ℝ) * ((a n : ℝ) - 1) := by nlinarith
  have hlt_real : (a n : ℝ) * ((a n : ℝ) - 1) < a (n + 1) :=
    (one_div_lt_one_div hpos1 hpos2).mp hbound
  have hnat_cast : ((a n ^ 2 - a n : ℕ) : ℝ) = (a n : ℝ) * ((a n : ℝ) - 1) := by
    have hle_sq : a n ≤ a n ^ 2 := by nlinarith
    rw [Nat.cast_sub hle_sq, Nat.cast_pow]
    ring
  have hnat_lt : a n ^ 2 - a n < a (n + 1) := by
    exact_mod_cast (hnat_cast ▸ hlt_real)
  omega

/-- The sequence produced by the GUA on $\theta \in (0, 1]$ is strictly increasing. -/
theorem IsGreedyUnderapprox.strictMono {θ : ℝ} {a : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (ha : IsGreedyUnderapprox θ a) : StrictMono a := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have han : 2 ≤ a n := (ha.two_le_and_rem_mem h0 h1 n).1
  have hstep := ha.step_sq_sub_add_one h0 h1 n
  have hsq : 2 * a n ≤ a n ^ 2 := by nlinarith
  omega

/-- The sequence produced by the GUA on $\theta \in (0, 1]$ diverges to $+\infty$. -/
theorem IsGreedyUnderapprox.tendsto_atTop {θ : ℝ} {a : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (ha : IsGreedyUnderapprox θ a) : Tendsto a atTop atTop :=
  (ha.strictMono h0 h1).tendsto_atTop

/-- The Egyptian fraction series of the GUA on $\theta \in (0, 1]$ converges to $\theta$. -/
theorem IsGreedyUnderapprox.hasSum {θ : ℝ} {a : ℕ → ℕ} (h0 : 0 < θ) (h1 : θ ≤ 1)
    (ha : IsGreedyUnderapprox θ a) : HasSum (fun n ↦ (1 : ℝ) / a n) θ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity)]
  change Tendsto (partialInvSum a) atTop (nhds θ)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ (1 : ℝ) / (a n - 1 : ℕ))
    (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
  · rcases ha.two_le_and_rem_mem h0 h1 n with ⟨han, hrem0, hrem1⟩
    have han_eq : a n = greedyDenom (θ - partialInvSum a n) := ha n
    have hle : θ - partialInvSum a n ≤ (1 : ℝ) / (a n - 1 : ℕ) := by
      rw [han_eq]
      exact le_inv_greedyDenom_sub_one hrem0 hrem1
    rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
    exact hle
  · have hsub : Tendsto (fun n ↦ ((a n - 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      refine tendsto_atTop_atTop.mpr fun b ↦ ?_
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (ha.tendsto_atTop h0 h1) (b + 1)
      exact ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
    exact tendsto_const_nhds.div_atTop hsub

/-- Predicate stating that $(a_n)$ and $(b_n)$ are produced by the $(t, \Lambda)$-weak greedy
approximation algorithm (`(t, Λ)`-WGAA) applied to $\theta$:
1. $a_n = G(\theta - \sum_{i < n} 1 / b_i)$ for all $n$;
2. $a_n \le b_n$ for all $n$;
3. $b_n \le t a_n$ for all $n \in \Lambda$. -/
def IsWgaa (t : ℝ) (Λ : Set ℕ) (θ : ℝ) (a b : ℕ → ℕ) : Prop :=
  (∀ n, a n = greedyDenom (θ - partialInvSum b n)) ∧
    (∀ n, a n ≤ b n) ∧
    ∀ n ∈ Λ, (b n : ℝ) ≤ t * a n

lemma isWgaa_iff (t : ℝ) (Λ : Set ℕ) (θ : ℝ) (a b : ℕ → ℕ) :
    IsWgaa t Λ θ a b ↔
      (∀ n, a n = greedyDenom (θ - partialInvSum b n)) ∧
        (∀ n, a n ≤ b n) ∧
        ∀ n ∈ Λ, (b n : ℝ) ≤ t * a n :=
  Iff.rfl

/-- Every step of a $(t, \Lambda)$-WGAA on $\theta \in (0, 1]$ satisfies $2 \le a_n \le b_n$ and
$0 < \theta - \sum_{i < n} 1 / b_i \le 1$. -/
theorem IsWgaa.two_le_and_rem_mem {t : ℝ} {Λ : Set ℕ} {θ : ℝ} {a b : ℕ → ℕ}
    (h0 : 0 < θ) (h1 : θ ≤ 1) (hw : IsWgaa t Λ θ a b) (n : ℕ) :
    2 ≤ a n ∧ 2 ≤ b n ∧ 0 < θ - partialInvSum b n ∧ θ - partialInvSum b n ≤ 1 := by
  rcases hw with ⟨ha_eq, hab, _⟩
  induction n with
  | zero =>
    have hrem : θ - partialInvSum b 0 = θ := by simp
    have ha0 : a 0 = greedyDenom θ := by simpa [hrem] using ha_eq 0
    have h2 : 2 ≤ a 0 := ha0 ▸ two_le_greedyDenom h0 h1
    exact ⟨h2, le_trans h2 (hab 0), by linarith, by linarith⟩
  | succ n ih =>
    rcases ih with ⟨han, hbn, hrem0, hrem1⟩
    have hinv_lt : (1 : ℝ) / a n < θ - partialInvSum b n := by
      rw [ha_eq n]
      exact inv_greedyDenom_lt hrem0
    have han_pos : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by omega)
    have hle_inv : (1 : ℝ) / b n ≤ (1 : ℝ) / a n :=
      one_div_le_one_div_of_le han_pos (by exact_mod_cast hab n)
    have hrem_succ : θ - partialInvSum b (n + 1) = (θ - partialInvSum b n) - (1 : ℝ) / b n := by
      rw [partialInvSum_succ]
      ring
    have hrem0' : 0 < θ - partialInvSum b (n + 1) := by linarith
    have hinv_nonneg : (0 : ℝ) ≤ (1 : ℝ) / b n := by positivity
    have hrem1' : θ - partialInvSum b (n + 1) ≤ 1 := by linarith
    have h2' : 2 ≤ a (n + 1) := (ha_eq (n + 1)) ▸ two_le_greedyDenom hrem0' hrem1'
    exact ⟨h2', le_trans h2' (hab (n + 1)), hrem0', hrem1'⟩

/-- In any $(t, \Lambda)$-WGAA on $\theta \in (0, 1]$, the greedy sequence $(a_n)$ is monotone
non-decreasing. -/
theorem IsWgaa.monotone_a {t : ℝ} {Λ : Set ℕ} {θ : ℝ} {a b : ℕ → ℕ}
    (h0 : 0 < θ) (h1 : θ ≤ 1) (hw : IsWgaa t Λ θ a b) : Monotone a := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases hw.two_le_and_rem_mem h0 h1 n with ⟨_, hbn, _, _⟩
  rcases hw.two_le_and_rem_mem h0 h1 (n + 1) with ⟨_, _, hrem0', _⟩
  rw [hw.1 n, hw.1 (n + 1)]
  refine greedyDenom_anti hrem0' ?_
  rw [partialInvSum_succ]
  have hpos : (0 : ℝ) < (1 : ℝ) / b n := by
    have : (0 : ℝ) < b n := by exact_mod_cast (show 0 < b n by omega)
    positivity
  linarith

/-- Predicate stating that $(a_n)$ and $(b_n)$ are obtained from the WGAA applied to $\theta$
for some parameter $t \ge 1$ and some infinite set $\Lambda \subseteq \mathbb{N}$. -/
def IsProducedByWgaa (θ : ℝ) (a b : ℕ → ℕ) : Prop :=
  ∃ t ≥ 1, ∃ Λ : Set ℕ, Λ.Infinite ∧ IsWgaa t Λ θ a b

lemma isProducedByWgaa_iff (θ : ℝ) (a b : ℕ → ℕ) :
    IsProducedByWgaa θ a b ↔ ∃ t ≥ 1, ∃ Λ : Set ℕ, Λ.Infinite ∧ IsWgaa t Λ θ a b :=
  Iff.rfl

/-- Any sequence produced by the GUA is obtained from the $(1, \mathbb{N})$-WGAA. -/
theorem IsGreedyUnderapprox.isProducedByWgaa {θ : ℝ} {a : ℕ → ℕ} (ha : IsGreedyUnderapprox θ a) :
    IsProducedByWgaa θ a a := by
  refine ⟨1, le_rfl, Set.univ, Set.infinite_univ, ha, fun _ ↦ le_rfl, fun n _ ↦ ?_⟩
  simp

/-- Definition 1.1: a sequence of positive integers $(b_n)_{n=0}^\infty$ is a *weak greedy
approximation* of $\theta$ if $\sum_{n=0}^\infty 1 / b_n = \theta$ and
$G(\theta - \sum_{i < n} 1 / b_i) \le b_n$ for every $n$. -/
def IsWeakGreedyApprox (θ : ℝ) (b : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ b n) ∧
    HasSum (fun n ↦ (1 : ℝ) / b n) θ ∧
    ∀ n, greedyDenom (θ - partialInvSum b n) ≤ b n

lemma isWeakGreedyApprox_iff (θ : ℝ) (b : ℕ → ℕ) :
    IsWeakGreedyApprox θ b ↔
      (∀ n, 1 ≤ b n) ∧
        HasSum (fun n ↦ (1 : ℝ) / b n) θ ∧
        ∀ n, greedyDenom (θ - partialInvSum b n) ≤ b n :=
  Iff.rfl

/-- Observation in Section 1 (`\eqref{e6}` is superfluous): for $\theta \le 1$ and any
sequence of positive integers $(b_n)$, $(b_n)$ is a weak greedy approximation of $\theta$ if and
only if $\sum_{n=0}^\infty 1 / b_n = \theta$. -/
theorem isWeakGreedyApprox_iff_hasSum {θ : ℝ} {b : ℕ → ℕ}
    (hb : ∀ n, 1 ≤ b n) :
    IsWeakGreedyApprox θ b ↔ HasSum (fun n ↦ (1 : ℝ) / b n) θ := by
  refine ⟨fun h ↦ h.2.1, fun hsum ↦ ⟨hb, hsum, fun n ↦ ?_⟩⟩
  have hrem_pos : 0 < θ - partialInvSum b n := by
    linarith [partialInvSum_lt_of_hasSum hb hsum n]
  have hrem_gt_inv : (1 : ℝ) / b n < θ - partialInvSum b n := by
    have hlt := partialInvSum_lt_of_hasSum hb hsum (n + 1)
    rw [partialInvSum_succ] at hlt
    linarith
  exact greedyDenom_le_of_inv_lt hrem_pos (hb n) hrem_gt_inv

end Papers.arxiv_2302_01747
