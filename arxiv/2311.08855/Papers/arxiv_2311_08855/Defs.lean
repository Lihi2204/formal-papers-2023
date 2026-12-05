module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max von Hippel, Panagiotis Manolios,
   Kenneth L. McMillan, Cristina Nita-Rotaru, Lenore Zuck, "A Case Study in Analytic Protocol
   Analysis in ACL2", arXiv:2311.08855, https://arxiv.org/abs/2311.08855, DOI:
   https://doi.org/10.4204/EPTCS.393.6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Core Definitions for Analytic Protocol Analysis (`arXiv:2311.08855`)

Core definitions for the formalization of *A Case Study in Analytic Protocol Analysis in ACL2*
(`arXiv:2311.08855`), covering:

1. Standard $\varepsilon/\delta$ limits at infinity over `ℝ` (`SeqLimit`) and their equivalence
   with Mathlib's `Filter.Tendsto` (`seqLimit_iff_tendsto`), together with the rational sequence
   limit predicate (`RatSeqLimit`) and its embedding into `ℝ` (`seqLimit_of_ratSeqLimit`).
2. The RFC 6298 / Karn Retransmission TimeOut (`rto`) recurrence, smoothed round-trip time
   (`srtt`), and round-trip time variation (`rttvar`).
3. The $c/r$ steady-state predicate (`IsSteadyState`) and closed-form steady-state bound functions
   (`srttLowerBound`, `srttUpperBound`, `rttvarStepDelta`).

## Main declarations

* `Papers.arxiv_2311_08855.SeqLimit`, `Papers.arxiv_2311_08855.seqLimit_iff_tendsto`
* `Papers.arxiv_2311_08855.RatSeqLimit`, `Papers.arxiv_2311_08855.seqLimit_of_ratSeqLimit`
* `Papers.arxiv_2311_08855.srtt`, `Papers.arxiv_2311_08855.rttvar`,
  `Papers.arxiv_2311_08855.rto`
* `Papers.arxiv_2311_08855.IsSteadyState`, `Papers.arxiv_2311_08855.srttLowerBound`,
  `Papers.arxiv_2311_08855.srttUpperBound`, `Papers.arxiv_2311_08855.rttvarStepDelta`

## Source correspondence

* `sections/intro.tex`: Equation (1), Equation (2), and Definition 1.
* `sections/rational.tex`: Rational limit predicate `lim-0`.
* `sections/rto-srtt-rttvar.tex`: Definition 2.
-/

@[expose] public section

namespace Papers.arxiv_2311_08855

open Filter Topology

/-- Standard $\varepsilon/\delta$ limit of a real sequence `a : ℕ → ℝ` at infinity: for every
`ε > 0`, there exists `δ > 0` such that `|a n - ℓ| < ε` for all `n : ℕ` with `(n : ℝ) > δ`. -/
def SeqLimit (a : ℕ → ℝ) (ℓ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ, δ < (n : ℝ) → |a n - ℓ| < ε

/-- Definitional unfolding lemma for `SeqLimit`. -/
theorem seqLimit_def {a : ℕ → ℝ} {ℓ : ℝ} :
    SeqLimit a ℓ ↔ ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ, δ < (n : ℝ) → |a n - ℓ| < ε :=
  Iff.rfl

/-- `SeqLimit a ℓ` is equivalent to `Filter.Tendsto a Filter.atTop (nhds ℓ)`. -/
theorem seqLimit_iff_tendsto {a : ℕ → ℝ} {ℓ : ℝ} :
    SeqLimit a ℓ ↔ Tendsto a atTop (nhds ℓ) := by
  rw [seqLimit_def, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨δ, _, hδ⟩ := h ε hε
    refine ⟨Nat.floor δ + 1, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    apply hδ
    have hlt : δ < (Nat.floor δ : ℝ) + 1 := Nat.lt_floor_add_one δ
    have hle : ((Nat.floor δ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast at hle
    linarith
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨(N : ℝ) + 1, by positivity, fun n hn ↦ ?_⟩
    rw [← Real.dist_eq]
    apply hN
    have hle : (N : ℝ) ≤ (n : ℝ) := by linarith
    exact Nat.cast_le.mp hle

/-- Rational $\varepsilon/\delta$ limit of a sequence `a : ℕ → ℚ` at infinity with a natural
cutoff `δ : ℕ`: for every rational `ε > 0`, there exists `δ : ℕ` such that `|a n - ℓ| < ε`
for all `n > δ`. -/
def RatSeqLimit (a : ℕ → ℚ) (ℓ : ℚ) : Prop :=
  ∀ ε > 0, ∃ δ : ℕ, ∀ n : ℕ, δ < n → |a n - ℓ| < ε

/-- Definitional unfolding lemma for `RatSeqLimit`. -/
theorem ratSeqLimit_def {a : ℕ → ℚ} {ℓ : ℚ} :
    RatSeqLimit a ℓ ↔ ∀ ε > 0, ∃ δ : ℕ, ∀ n : ℕ, δ < n → |a n - ℓ| < ε :=
  Iff.rfl

/-- Characterization of rational convergence to `0`. -/
@[simp]
theorem ratSeqLimit_zero_iff {a : ℕ → ℚ} :
    RatSeqLimit a 0 ↔ ∀ ε > 0, ∃ δ : ℕ, ∀ n : ℕ, δ < n → |a n| < ε := by
  simp [ratSeqLimit_def]

/-- Rational convergence `RatSeqLimit a ℓ` implies real convergence of the coerced sequence
`fun n ↦ (a n : ℝ)` to `(ℓ : ℝ)`. -/
theorem seqLimit_of_ratSeqLimit {a : ℕ → ℚ} {ℓ : ℚ} (h : RatSeqLimit a ℓ) :
    SeqLimit (fun n ↦ (a n : ℝ)) (ℓ : ℝ) := by
  rw [seqLimit_def]
  intro ε hε
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hε
  have hq : (0 : ℚ) < q := Rat.cast_pos.mp hq_pos
  obtain ⟨δ, hδ⟩ := h q hq
  refine ⟨(δ : ℝ) + 1, by positivity, fun n hn ↦ ?_⟩
  have hlt_cast : (δ : ℝ) < (n : ℝ) := by linarith
  have hn' : δ < n := Nat.cast_lt.mp hlt_cast
  have hlt : |a n - ℓ| < q := hδ n hn'
  have hcast : |(a n : ℝ) - (ℓ : ℝ)| = ((|a n - ℓ| : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  exact lt_trans (Rat.cast_lt.mpr hlt) hq_lt

/-- Filter convergence of a rational sequence coerced to `ℝ` from `RatSeqLimit`. -/
theorem tendsto_of_ratSeqLimit {a : ℕ → ℚ} {ℓ : ℚ} (h : RatSeqLimit a ℓ) :
    Tendsto (fun n ↦ (a n : ℝ)) atTop (nhds (ℓ : ℝ)) :=
  seqLimit_iff_tendsto.mp (seqLimit_of_ratSeqLimit h)

/-- Smoothed round-trip time `srtt` defined recursively over 1-indexed RTT samples `S : ℕ → ℚ`
with smoothing factor `α : ℚ`: `srtt₁ = S₁` and `srtt_{n+2} = (1 - α) * srtt_{n+1} + α * S_{n+2}`
(with `srtt₀ = 0`). -/
def srtt (α : ℚ) (S : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => S 1
  | n + 2 => (1 - α) * srtt α S (n + 1) + α * S (n + 2)

@[simp]
theorem srtt_zero (α : ℚ) (S : ℕ → ℚ) : srtt α S 0 = 0 := rfl

@[simp]
theorem srtt_one (α : ℚ) (S : ℕ → ℚ) : srtt α S 1 = S 1 := rfl

@[simp]
theorem srtt_add_two (α : ℚ) (S : ℕ → ℚ) (n : ℕ) :
    srtt α S (n + 2) = (1 - α) * srtt α S (n + 1) + α * S (n + 2) := rfl

/-- Recurrence identity for `srtt` at any index `i > 1`. -/
theorem srtt_eq_of_one_lt (α : ℚ) (S : ℕ → ℚ) {i : ℕ} (hi : 1 < i) :
    srtt α S i = (1 - α) * srtt α S (i - 1) + α * S i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  simp

/-- Round-trip time variation `rttvar` defined recursively over 1-indexed RTT samples `S : ℕ → ℚ`
with parameters `α β : ℚ`: `rttvar₁ = S₁ / 2` and
`rttvar_{n+2} = (1 - β) * rttvar_{n+1} + β * |srtt_{n+1} - S_{n+2}|` (with `rttvar₀ = 0`). -/
def rttvar (α β : ℚ) (S : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => S 1 / 2
  | n + 2 => (1 - β) * rttvar α β S (n + 1) + β * |srtt α S (n + 1) - S (n + 2)|

@[simp]
theorem rttvar_zero (α β : ℚ) (S : ℕ → ℚ) : rttvar α β S 0 = 0 := rfl

@[simp]
theorem rttvar_one (α β : ℚ) (S : ℕ → ℚ) : rttvar α β S 1 = S 1 / 2 := rfl

@[simp]
theorem rttvar_add_two (α β : ℚ) (S : ℕ → ℚ) (n : ℕ) :
    rttvar α β S (n + 2) =
      (1 - β) * rttvar α β S (n + 1) + β * |srtt α S (n + 1) - S (n + 2)| := rfl

/-- Recurrence identity for `rttvar` at any index `i > 1`. -/
theorem rttvar_eq_of_one_lt (α β : ℚ) (S : ℕ → ℚ) {i : ℕ} (hi : 1 < i) :
    rttvar α β S i =
      (1 - β) * rttvar α β S (i - 1) + β * |srtt α S (i - 1) - S i| := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  simp

/-- Retransmission timeout `rto` at index `i`: `rto_i = srtt_i + max G (4 * rttvar_i)`. -/
def rto (α β G : ℚ) (S : ℕ → ℚ) (i : ℕ) : ℚ :=
  srtt α S i + max G (4 * rttvar α β S i)

/-- Definitional unfolding lemma for `rto`. -/
theorem rto_def (α β G : ℚ) (S : ℕ → ℚ) (i : ℕ) :
    rto α β G S i = srtt α S i + max G (4 * rttvar α β S i) :=
  rfl

/-- A sample sequence `S` is in a `c / r` steady state on `[i, i + n]` when every sample
`S j` for `i ≤ j ≤ i + n` lies in `[c - r, c + r]`. -/
def IsSteadyState (S : ℕ → ℚ) (c r : ℚ) (i n : ℕ) : Prop :=
  ∀ j, i ≤ j → j ≤ i + n → S j ∈ Set.Icc (c - r) (c + r)

/-- Characterization of `IsSteadyState` in terms of inequalities. -/
@[simp]
theorem isSteadyState_iff {S : ℕ → ℚ} {c r : ℚ} {i n : ℕ} :
    IsSteadyState S c r i n ↔ ∀ j, i ≤ j → j ≤ i + n → c - r ≤ S j ∧ S j ≤ c + r := by
  simp [IsSteadyState, Set.mem_Icc]

/-- Steady-state lower bound `L` on `srtt_{i+n}`:
`L(n) = (1 - α)^(n + 1) * srtt_{i-1} + (1 - (1 - α)^(n + 1)) * (c - r)`. -/
def srttLowerBound (α srttPrev c r : ℚ) (n : ℕ) : ℚ :=
  (1 - α) ^ (n + 1) * srttPrev + (1 - (1 - α) ^ (n + 1)) * (c - r)

/-- Definitional unfolding lemma for `srttLowerBound`. -/
theorem srttLowerBound_def (α srttPrev c r : ℚ) (n : ℕ) :
    srttLowerBound α srttPrev c r n =
      (1 - α) ^ (n + 1) * srttPrev + (1 - (1 - α) ^ (n + 1)) * (c - r) :=
  rfl

/-- Steady-state upper bound `H` on `srtt_{i+n}`:
`H(n) = (1 - α)^(n + 1) * srtt_{i-1} + (1 - (1 - α)^(n + 1)) * (c + r)`. -/
def srttUpperBound (α srttPrev c r : ℚ) (n : ℕ) : ℚ :=
  (1 - α) ^ (n + 1) * srttPrev + (1 - (1 - α) ^ (n + 1)) * (c + r)

/-- Definitional unfolding lemma for `srttUpperBound`. -/
theorem srttUpperBound_def (α srttPrev c r : ℚ) (n : ℕ) :
    srttUpperBound α srttPrev c r n =
      (1 - α) ^ (n + 1) * srttPrev + (1 - (1 - α) ^ (n + 1)) * (c + r) :=
  rfl

/-- Corrected two-branch steady-state bound on `|srtt_{j-1} - S_j|` for `j ≥ i + m`:
`max |(1 - α)^m * srtt_{i-1} + 2*r - (1 - α)^m * (c + r)|`
`    |(1 - α)^m * srtt_{i-1} - 2*r - (1 - α)^m * (c - r)|`. -/
def rttvarStepDelta (α srttPrev c r : ℚ) (m : ℕ) : ℚ :=
  max |(1 - α) ^ m * srttPrev + 2 * r - (1 - α) ^ m * (c + r)|
    |(1 - α) ^ m * srttPrev - 2 * r - (1 - α) ^ m * (c - r)|

/-- Definitional unfolding lemma for `rttvarStepDelta`. -/
theorem rttvarStepDelta_def (α srttPrev c r : ℚ) (m : ℕ) :
    rttvarStepDelta α srttPrev c r m =
      max |(1 - α) ^ m * srttPrev + 2 * r - (1 - α) ^ m * (c + r)|
        |(1 - α) ^ m * srttPrev - 2 * r - (1 - α) ^ m * (c - r)| :=
  rfl

end Papers.arxiv_2311_08855
