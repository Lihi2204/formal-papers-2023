module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Ludovic Perret, Siamak F. Shahandashti, "SPDH-Sign: towards Efficient, Post-quantum
   Group-based Signatures", arXiv:2304.12900, https://arxiv.org/abs/2304.12900. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12900.CandidateGroup
public import Papers.arxiv_2304_12900.QuantumSieveAnalysis
public import Papers.arxiv_2304_12900.SemidirectAction
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kuperberg's Quantum Algorithm and Theorem `thm:sdlp-comp` (Section 4.1)

This module completes the full unconditional Lean 4 proof of Kuperberg's `2^{O(√(log n))}` quantum
algorithm for the Abelian Hidden Shift Problem on `ZMod n` (`n ≥ 2`) and applies it to prove
Theorem `thm:sdlp-comp` (`main.tex:921-935`): given `(g, φ) ∈ G × Aut(G)` and `s_{g, φ}(x)` in
any finite group `G`, there is a quantum algorithm recovering `x (mod n)` (and hence `x` itself
when `0 ≤ x < n`) with success probability at least `2 / 3` using at most
`2 ^ (22 * √(log n) + 34)` oracle queries and total quantum/classical steps, where `n = period g φ`.

The solver combines:
1. **Odd-modulus Kitaev iterative phase estimation** (`kuperbergOdd`): uses `sieveTarget` on
   classically rescaled oracles `a ↦ f((2^j)⁻¹ a)` to prepare `O(log n)` copies of
   `|ψ_{2^j}⟩` for `j = 0, ..., ⌊log₂ n⌋ + 2`, measures them in the `X` and `Y` bases, and
   recovers `s : ZMod n` via zero-`atan2` antipodal dot-product halving (`reconstructAngle`).
2. **Even-modulus recursive halving** (`kuperbergEven`): extracts the parity bit `s % 2` with
   exact certainty via `sieveTarget` at `d = 2` (`k = m`) and `measureXPMF_half_of_isPhaseQubit`,
   then halves the modulus recursively `a = n.factorization 2` times down to the odd part `m`.
3. **Theorem `thm:sdlp-comp`** (`sdlp_hides_shift`, `sdlp_quantum_subexponential`): reduces SDLP
   to the Abelian Hidden Shift Problem on `ZMod (period g φ)` via `f(z) = z ⊛ s_{g, φ}(x)` and
   `g(z) = z ⊛ s_{g, φ}(1)`, which hide `(x - 1 : ZMod (period g φ))`.

## Main definitions

* `Papers.arxiv_2304_12900.reconstructAngle`: deterministic zero-`atan2` backward Kitaev angle
  reconstruction from empirical `(cos(2^j θ), sin(2^j θ))` estimates.
* `Papers.arxiv_2304_12900.kuperbergSolver`: full quantum hidden-shift solver on `ZMod n`.
* `Papers.arxiv_2304_12900.kuperbergQueries`, `Papers.arxiv_2304_12900.kuperbergSteps`:
  explicit oracle query and total quantum/classical step counts.
* `Papers.arxiv_2304_12900.sdlpHiddenShiftF`, `Papers.arxiv_2304_12900.sdlpHiddenShiftG`,
  `Papers.arxiv_2304_12900.sdlpQuantumSolver`: SDLP-to-Hidden-Shift reduction and quantum solver.

## Main results

* `Papers.arxiv_2304_12900.kuperberg_hiddenShift`: for all `n ≥ 2` and `HidesShift f₀ f₁ s`,
  `kuperbergSolver n f₀ f₁` outputs `s` with probability `≥ 2 / 3` using
  `≤ 2 ^ (22 * √(Real.log n) + 34)` queries and steps.
* `Papers.arxiv_2304_12900.sdlp_hides_shift`: `f, g` hide `(x - 1 : ZMod (period g φ))`.
* `Papers.arxiv_2304_12900.sdlp_quantum_subexponential`: **Theorem `thm:sdlp-comp`**
  (`main.tex:921-935`) proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_12900

open Finset Cslib.Probability
open scoped ENNReal

/-! ### Zero-`atan2` Backward Kitaev Angle Reconstruction -/

/-- Pick the cardinal angle in `{0, π/2, π, 3π/2}` maximizing `c * cos β + s * sin β`. -/
noncomputable def bestCardinal (c s : ℝ) : ℝ :=
  if |s| ≤ |c| then (if 0 ≤ c then 0 else Real.pi)
  else (if 0 ≤ s then Real.pi / 2 else 3 * Real.pi / 2)

/-- Single backward halving step using the antipodal dot-product test at `α_next / 2`. -/
noncomputable def refineAngle (c s α_next : ℝ) : ℝ :=
  if 0 ≤ c * Real.cos (α_next / 2) + s * Real.sin (α_next / 2) then α_next / 2
  else α_next / 2 + Real.pi

/-- Iterated backward angle reconstruction from level `L + 2` down to level `0`. -/
noncomputable def reconstructAngleAux {L : ℕ} (ĉ ŝ : Fin (L + 3) → ℝ) :
    (k : ℕ) → k ≤ L + 2 → ℝ
  | 0, _ => bestCardinal (ĉ ⟨L + 2, by omega⟩) (ŝ ⟨L + 2, by omega⟩)
  | k + 1, hk =>
    let α_next := reconstructAngleAux ĉ ŝ k (by omega)
    refineAngle (ĉ ⟨L + 2 - (k + 1), by omega⟩) (ŝ ⟨L + 2 - (k + 1), by omega⟩) α_next

/-- Full backward Kitaev angle estimate `α₀` for `θ = 2π s / n`. -/
noncomputable def reconstructAngle (L : ℕ) (ĉ ŝ : Fin (L + 3) → ℝ) : ℝ :=
  reconstructAngleAux ĉ ŝ (L + 2) le_rfl

private theorem cos_sub_int_mul_two_pi (x : ℝ) (m : ℤ) :
    Real.cos (x - 2 * Real.pi * m) = Real.cos x := by
  have h : x - 2 * Real.pi * m = x + (-m : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [h, Real.cos_add_int_mul_two_pi]

private theorem cos_two_pi_div_three_eq : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private theorem bestCardinal_score_ge (c s : ℝ) :
    let α := bestCardinal c s
    c * Real.cos α + s * Real.sin α = max |c| |s| ∧ |Real.cos α| + |Real.sin α| = 1 := by
  dsimp only [bestCardinal]
  split_ifs with h1 h2 h3
  · simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, abs_one, abs_zero]
    rw [max_eq_left h1, abs_of_nonneg h2]
    exact ⟨rfl, trivial⟩
  · simp only [Real.cos_pi, Real.sin_pi, mul_neg, mul_one, mul_zero, add_zero, abs_neg, abs_one,
      abs_zero, add_zero]
    rw [max_eq_left h1, abs_of_neg (lt_of_not_ge h2)]
    exact ⟨rfl, trivial⟩
  · simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_add, abs_zero,
      abs_one]
    rw [max_eq_right (le_of_lt (lt_of_not_ge h1)), abs_of_nonneg h3]
    exact ⟨rfl, trivial⟩
  · have h3pi : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h3pi, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [neg_zero, mul_zero, mul_neg, mul_one, zero_add, abs_zero, abs_neg, abs_one]
    rw [max_eq_right (le_of_lt (lt_of_not_ge h1)), abs_of_neg (lt_of_not_ge h3)]
    exact ⟨rfl, trivial⟩

private theorem cardinal_approx {φ c s : ℝ} (hc : |c - Real.cos φ| < 1 / 5)
    (hs : |s - Real.sin φ| < 1 / 5) :
    ∃ m : ℤ, |bestCardinal c s - φ - 2 * Real.pi * m| < 2 * Real.pi / 3 := by
  set α := bestCardinal c s
  have ⟨hscore, habs⟩ := bestCardinal_score_ge c s
  -- `max |cos φ| |sin φ| ≥ 1 / √2 > 7 / 10` (in fact `cos² + sin² = 1 ⇒ max(|cos|, |sin|) ≥ 1/2`).
  -- Even simpler: `(max |cos φ| |sin φ|)^2 ≥ (cos² φ + sin² φ) / 2 = 1 / 2 > (7 / 10)^2`!
  have hmax_trig : (7 / 10 : ℝ) < max |Real.cos φ| |Real.sin φ| := by
    have h1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hc2 : Real.cos φ ^ 2 ≤ (max |Real.cos φ| |Real.sin φ|) ^ 2 := by
      rw [← sq_abs (Real.cos φ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have hs2 : Real.sin φ ^ 2 ≤ (max |Real.cos φ| |Real.sin φ|) ^ 2 := by
      rw [← sq_abs (Real.sin φ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    have hnn : 0 ≤ max |Real.cos φ| |Real.sin φ| := le_trans (abs_nonneg _) (le_max_left _ _)
    nlinarith
  have hmax_cs : (1 / 2 : ℝ) < max |c| |s| := by
    have htri_c : |Real.cos φ| - |c - Real.cos φ| ≤ |c| := by
      have := abs_sub_abs_le_abs_sub (Real.cos φ) c
      rw [abs_sub_comm] at this; linarith
    have htri_s : |Real.sin φ| - |s - Real.sin φ| ≤ |s| := by
      have := abs_sub_abs_le_abs_sub (Real.sin φ) s
      rw [abs_sub_comm] at this; linarith
    have hle : max |Real.cos φ| |Real.sin φ| - 1 / 5 < max |c| |s| := by
      rcases le_total |Real.cos φ| |Real.sin φ| with h | h
      · rw [max_eq_right h]
        exact lt_of_lt_of_le (by linarith) (le_max_right |c| |s|)
      · rw [max_eq_left h]
        exact lt_of_lt_of_le (by linarith) (le_max_left |c| |s|)
    linarith
  -- Bound `|score - cos(α - φ)| < 1 / 5` using `|cos α| + |sin α| = 1`.
  have herr : |(c * Real.cos α + s * Real.sin α) - Real.cos (α - φ)| < 1 / 5 := by
    have hdiff : (c * Real.cos α + s * Real.sin α) - Real.cos (α - φ) =
        (c - Real.cos φ) * Real.cos α + (s - Real.sin φ) * Real.sin α := by
      rw [Real.cos_sub]; ring
    rw [hdiff]
    calc |(c - Real.cos φ) * Real.cos α + (s - Real.sin φ) * Real.sin α|
        ≤ |(c - Real.cos φ) * Real.cos α| + |(s - Real.sin φ) * Real.sin α| := abs_add_le _ _
      _ = |c - Real.cos φ| * |Real.cos α| + |s - Real.sin φ| * |Real.sin α| := by
            rw [abs_mul, abs_mul]
      _ < (1 / 5) * |Real.cos α| + (1 / 5) * |Real.sin α| := by
            have hnn1 := abs_nonneg (Real.cos α)
            have hnn2 := abs_nonneg (Real.sin α)
            rcases eq_or_lt_of_le hnn1 with h0 | hpos1
            · have hpos2 : 0 < |Real.sin α| := by linarith
              rw [← h0, mul_zero, mul_zero, zero_add, zero_add]
              exact mul_lt_mul_of_pos_right hs hpos2
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hc hpos1)
                (mul_le_mul_of_nonneg_right (le_of_lt hs) hnn2)
      _ = 1 / 5 := by rw [← mul_add, habs, mul_one]
  have hcos_gt : -(1 / 2 : ℝ) < Real.cos (α - φ) := by
    have := (abs_lt.mp herr).2
    linarith
  -- Reduce `α - φ` modulo `2π` to `r ∈ [-π, π]`.
  set m : ℤ := round ((α - φ) / (2 * Real.pi))
  set r : ℝ := α - φ - 2 * Real.pi * m
  have hr_le : |r| ≤ Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hround : |(α - φ) / (2 * Real.pi) - m| ≤ 1 / 2 := abs_sub_round _
    have hr_eq : r = (2 * Real.pi) * ((α - φ) / (2 * Real.pi) - m) := by
      dsimp only [r]; field_simp [hpi.ne']
    rw [hr_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  refine ⟨m, ?_⟩
  have hcos_r : Real.cos (2 * Real.pi / 3) < Real.cos |r| := by
    rw [cos_two_pi_div_three_eq, Real.cos_abs]
    have : Real.cos r = Real.cos (α - φ) := cos_sub_int_mul_two_pi (α - φ) m
    rw [this]; exact hcos_gt
  by_contra hge
  push Not at hge
  have hanti : Real.cos |r| ≤ Real.cos (2 * Real.pi / 3) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg r, hr_le⟩ hge
  linarith

private theorem refineAngle_step {φ c s α_next Δ : ℝ} (hc : |c - Real.cos φ| < 1 / 5)
    (hs : |s - Real.sin φ| < 1 / 5) (hΔ : Δ ≤ 2 * Real.pi / 3)
    (hnext : ∃ m : ℤ, |α_next - 2 * φ - 2 * Real.pi * m| < Δ) :
    ∃ m' : ℤ, |refineAngle c s α_next - φ - 2 * Real.pi * m'| < Δ / 2 := by
  rcases hnext with ⟨m, hm⟩
  have hcos_bound : ∀ β : ℝ, (∃ k : ℤ, |β - φ - 2 * Real.pi * k| < Real.pi / 3) →
      1 / 2 ≤ Real.cos (β - φ) := by
    rintro β ⟨k, hk⟩
    have h1 : Real.cos (β - φ) = Real.cos |β - φ - 2 * Real.pi * k| := by
      rw [Real.cos_abs, cos_sub_int_mul_two_pi]
    rw [h1, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (le_of_lt hk)
  have herr : ∀ β : ℝ, |(c * Real.cos β + s * Real.sin β) - Real.cos (β - φ)| < 2 / 5 := by
    intro β
    have hdiff : (c * Real.cos β + s * Real.sin β) - Real.cos (β - φ) =
        (c - Real.cos φ) * Real.cos β + (s - Real.sin φ) * Real.sin β := by
      rw [Real.cos_sub]; ring
    rw [hdiff]
    calc |(c - Real.cos φ) * Real.cos β + (s - Real.sin φ) * Real.sin β|
        ≤ |(c - Real.cos φ) * Real.cos β| + |(s - Real.sin φ) * Real.sin β| := abs_add_le _ _
      _ = |c - Real.cos φ| * |Real.cos β| + |s - Real.sin φ| * |Real.sin β| := by
            rw [abs_mul, abs_mul]
      _ ≤ |c - Real.cos φ| * 1 + |s - Real.sin φ| * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one β) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one β) (abs_nonneg _))
      _ < 2 / 5 := by linarith
  have hdiv : m = 2 * (m / 2) + m % 2 := (Int.mul_ediv_add_emod m 2).symm
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := Int.emod_two_eq_zero_or_one m
  rcases hmod with heven | hodd
  · set q : ℤ := m / 2
    have hm_eq : (m : ℝ) = 2 * (q : ℝ) := by
      have : m = 2 * q := by omega
      exact_mod_cast this
    have hclose : |α_next / 2 - φ - 2 * Real.pi * q| < Δ / 2 := by
      have heq : α_next / 2 - φ - 2 * Real.pi * q =
          (α_next - 2 * φ - 2 * Real.pi * m) / 2 := by rw [hm_eq]; ring
      rw [heq, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos (by norm_num)]
      linarith
    have hcos_ge : 1 / 2 ≤ Real.cos (α_next / 2 - φ) :=
      hcos_bound (α_next / 2) ⟨q, lt_of_lt_of_le hclose (by linarith)⟩
    have hdot_pos : 0 ≤ c * Real.cos (α_next / 2) + s * Real.sin (α_next / 2) := by
      have := (abs_lt.mp (herr (α_next / 2))).1; linarith
    refine ⟨q, ?_⟩
    simpa [refineAngle, hdot_pos] using hclose
  · set q : ℤ := m / 2
    have hm_eq : (m : ℝ) = 2 * (q : ℝ) + 1 := by
      have : m = 2 * q + 1 := by omega
      exact_mod_cast this
    have hclose : |(α_next / 2 + Real.pi) - φ - 2 * Real.pi * (q + 1 : ℤ)| < Δ / 2 := by
      have heq : (α_next / 2 + Real.pi) - φ - 2 * Real.pi * ((q + 1 : ℤ) : ℝ) =
          (α_next - 2 * φ - 2 * Real.pi * m) / 2 := by push_cast; rw [hm_eq]; ring
      rw [heq, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos (by norm_num)]
      linarith
    have hcos_ge : 1 / 2 ≤ Real.cos ((α_next / 2 + Real.pi) - φ) :=
      hcos_bound (α_next / 2 + Real.pi) ⟨q + 1, lt_of_lt_of_le hclose (by linarith)⟩
    have hcos_neg : Real.cos (α_next / 2 - φ) ≤ -(1 / 2) := by
      have harg : (α_next / 2 + Real.pi) - φ = (α_next / 2 - φ) + Real.pi := by ring
      rw [harg, Real.cos_add_pi] at hcos_ge
      linarith
    have hdot_neg : ¬ (0 ≤ c * Real.cos (α_next / 2) + s * Real.sin (α_next / 2)) := by
      have := (abs_lt.mp (herr (α_next / 2))).2; linarith
    refine ⟨q + 1, ?_⟩
    simpa [refineAngle, hdot_neg] using hclose

/-- **Exactness of backward Kitaev reconstruction**: whenever all `L + 3` empirical `(X, Y)`
estimates have error `< 1 / 5` and `n < 2^(L + 1)`, rounding `n * reconstructAngle L ĉ ŝ / (2π)`
recovers `s : ZMod n` exactly. -/
theorem reconstructAngle_exact {n L : ℕ} [NeZero n] (hn : n < 2 ^ (L + 1)) (s : ZMod n)
    {ĉ ŝ : Fin (L + 3) → ℝ}
    (hest : ∀ j : Fin (L + 3),
      let θ_j := 2 * Real.pi * (((2 : ZMod n) ^ j.val * s).val : ℝ) / n
      |ĉ j - Real.cos θ_j| < 1 / 5 ∧ |ŝ j - Real.sin θ_j| < 1 / 5) :
    ((round ((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi)) : ℤ) : ZMod n) = s := by
  set θ : ℝ := 2 * Real.pi * (s.val : ℝ) / n
  have htrig_eq : ∀ j : Fin (L + 3),
      Real.cos (2 * Real.pi * (((2 : ZMod n) ^ j.val * s).val : ℝ) / n) =
        Real.cos (2 ^ j.val * θ) ∧
      Real.sin (2 * Real.pi * (((2 : ZMod n) ^ j.val * s).val : ℝ) / n) =
        Real.sin (2 ^ j.val * θ) := by
    intro j
    have hcongr : (((2 : ZMod n) ^ j.val * s).val : ℕ) +
        n * ((2 ^ j.val * s.val) / n) = 2 ^ j.val * s.val := by
      have hval : ((2 : ZMod n) ^ j.val * s).val = (2 ^ j.val * s.val) % n := by
        rw [← ZMod.val_natCast (n := n) (2 ^ j.val * s.val)]
        congr 1
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [hval]; exact Nat.mod_add_div _ n
    have hC := congrArg (Nat.cast : ℕ → ℝ) hcongr
    push_cast at hC
    set q : ℕ := (2 ^ j.val * s.val) / n
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hdiff : 2 ^ j.val * θ =
        2 * Real.pi * (((2 : ZMod n) ^ j.val * s).val : ℝ) / n + (q : ℤ) * (2 * Real.pi) := by
      dsimp only [θ]
      push_cast
      have h1 : (2 : ℝ) ^ j.val * (s.val : ℝ) =
          (((2 : ZMod n) ^ j.val * s).val : ℝ) + (n : ℝ) * (q : ℝ) := hC.symm
      calc (2 : ℝ) ^ j.val * (2 * Real.pi * (s.val : ℝ) / n)
          = 2 * Real.pi * ((2 : ℝ) ^ j.val * (s.val : ℝ)) / n := by ring
        _ = 2 * Real.pi * ((((2 : ZMod n) ^ j.val * s).val : ℝ) + (n : ℝ) * (q : ℝ)) / n := by
            rw [h1]
        _ = _ := by field_simp [hnR]
    rw [hdiff, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  have hind : ∀ (k : ℕ) (hk : k ≤ L + 2),
      ∃ m : ℤ, |reconstructAngleAux ĉ ŝ k hk - 2 ^ (L + 2 - k) * θ - 2 * Real.pi * m| <
        (2 * Real.pi / 3) / (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := hest ⟨L + 2, by omega⟩
      dsimp only at h0
      have ht := htrig_eq ⟨L + 2, by omega⟩
      rw [ht.1, ht.2] at h0
      simpa [reconstructAngleAux] using cardinal_approx h0.1 h0.2
    | succ r ih =>
      intro hk
      have hr : r ≤ L + 2 := by omega
      have hprev := ih hr
      have hj := hest ⟨L + 2 - (r + 1), by omega⟩
      dsimp only at hj
      have ht := htrig_eq ⟨L + 2 - (r + 1), by omega⟩
      rw [ht.1, ht.2] at hj
      have hpow2 : (2 : ℝ) ^ (L + 2 - r) * θ = 2 * ((2 : ℝ) ^ (L + 2 - (r + 1)) * θ) := by
        have hidx : L + 2 - r = (L + 2 - (r + 1)) + 1 := by omega
        rw [hidx, pow_succ']; ring
      rw [hpow2] at hprev
      have hΔ : (2 * Real.pi / 3) / (2 : ℝ) ^ r ≤ 2 * Real.pi / 3 := by
        refine div_le_self (by positivity) ?_
        exact_mod_cast Nat.one_le_pow r 2 two_pos
      have hstep := refineAngle_step hj.1 hj.2 hΔ hprev
      rcases hstep with ⟨m', hm'⟩
      refine ⟨m', ?_⟩
      simpa only [reconstructAngleAux, div_div, mul_assoc, ← pow_succ] using hm'
  obtain ⟨m, hm⟩ := hind (L + 2) le_rfl
  simp only [Nat.sub_self, pow_zero, one_mul] at hm
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hscaled : |(n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi) - ((s.val : ℤ) + m * n : ℤ)| <
      1 / 2 := by
    have heq : (n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi) - ((s.val : ℤ) + m * n : ℤ) =
        ((n : ℝ) / (2 * Real.pi)) * (reconstructAngle L ĉ ŝ - θ - 2 * Real.pi * m) := by
      dsimp only [θ, reconstructAngle]
      have hnR : (n : ℝ) ≠ 0 := hn_pos.ne'
      push_cast
      field_simp [hpi.ne', hnR]
      ring
    rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / (2 * Real.pi))]
    have hlt1 : ((n : ℝ) / (2 * Real.pi)) * |reconstructAngle L ĉ ŝ - θ - 2 * Real.pi * m| <
        ((n : ℝ) / (2 * Real.pi)) * ((2 * Real.pi / 3) / (2 : ℝ) ^ (L + 2)) :=
      mul_lt_mul_of_pos_left hm (by positivity)
    have hlt2 : ((n : ℝ) / (2 * Real.pi)) * ((2 * Real.pi / 3) / (2 : ℝ) ^ (L + 2)) < 1 / 2 := by
      have hn2 : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast hn
      have hsimp : ((n : ℝ) / (2 * Real.pi)) * ((2 * Real.pi / 3) / (2 : ℝ) ^ (L + 2)) =
          (n : ℝ) / (6 * (2 : ℝ) ^ (L + 1)) := by
        rw [pow_succ]; field_simp [hpi.ne']; ring
      rw [hsimp, div_lt_iff₀ (by positivity)]
      linarith
    exact lt_trans hlt1 hlt2
  have hround_eq : round ((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi)) =
      (s.val : ℤ) + m * n := by
    have h1 := abs_sub_round ((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi))
    have hdiff : |(((round ((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi)) -
        ((s.val : ℤ) + m * n) : ℤ) : ℝ))| < 1 := by
      rw [Int.cast_sub]
      have htri : |((round ((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi)) : ℤ) : ℝ) -
            (((s.val : ℤ) + m * n : ℤ) : ℝ)| ≤
          |((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi)) -
            round ((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi))| +
          |((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi)) -
            (((s.val : ℤ) + m * n : ℤ) : ℝ)| := by
        have hsub : ((round ((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi)) : ℤ) : ℝ) -
              (((s.val : ℤ) + m * n : ℤ) : ℝ) =
            -(((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi)) -
              round ((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi))) +
            (((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi)) -
              (((s.val : ℤ) + m * n : ℤ) : ℝ)) := by
          ring
        rw [hsub]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      linarith
    have hlt_int : |round ((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi)) -
        ((s.val : ℤ) + m * n)| < 1 := by exact_mod_cast hdiff
    have habs := abs_lt.mp hlt_int
    omega
  rw [hround_eq]
  push_cast
  simp

/-! ### Odd-Modulus Quantum Hidden-Shift Solver -/

/-- Rescale hidden-shift oracles `(f₀, f₁)` by an invertible factor `u ∈ (ZMod n)ˣ`:
`g_b(a) = f_b(u⁻¹ * a)` hides `u * s`. -/
def rescaleOracle {n : ℕ} (u : (ZMod n)ˣ) {S : Type*} (f : ZMod n → S) : ZMod n → S :=
  fun a => f ((u⁻¹ : (ZMod n)ˣ) * a)

private theorem hidesShift_rescale {n : ℕ} (u : (ZMod n)ˣ) {S : Type*}
    {f₀ f₁ : ZMod n → S} {s : ZMod n} (H : HidesShift f₀ f₁ s) :
    HidesShift (rescaleOracle u f₀) (rescaleOracle u f₁) ((u : ZMod n) * s) := by
  refine HidesShift.mk ?_ ?_ ?_
  · intro a b hab
    have h := H.injective_fst hab
    have h' := congrArg ((u : ZMod n) * ·) h
    simpa [← mul_assoc] using h'
  · intro a b hab
    have h := H.injective_snd hab
    have h' := congrArg ((u : ZMod n) * ·) h
    simpa [← mul_assoc] using h'
  · intro a
    dsimp only [rescaleOracle]
    rw [H.shift_eq]
    congr 1
    rw [mul_add, ← mul_assoc, Units.inv_mul, one_mul]

/-- Empirical mean of `±1`-valued measurement outcomes (`false ↦ +1`, `true ↦ -1`). -/
noncomputable def empiricalMean {K : ℕ} (bits : Fin K → Bool) : ℝ :=
  (∑ i : Fin K, if bits i then (-1 : ℝ) else 1) / K

/-- Single Kitaev level `j` for odd modulus `n`: prepares `2 * K` phase qubits at frequency `1`
for the `2^j`-rescaled oracles and measures `K` in the `X` basis and `K` in the `Y` basis. -/
noncomputable def kitaevLevelPMF (n B fuel conf : ℕ) [NeZero n] (u : (ZMod n)ˣ)
    {S : Type*} [Fintype S] [DecidableEq S] (f₀ f₁ : ZMod n → S) : PMF (Option (ℝ × ℝ)) :=
  let K := 50 * conf
  let g₀ : ZMod (1 * n) → S := fun a => rescaleOracle u f₀ ((ZMod.ringEquivCongr (one_mul n)) a)
  let g₁ : ZMod (1 * n) → S := fun a => rescaleOracle u f₁ ((ZMod.ringEquivCongr (one_mul n)) a)
  (sieveTarget 1 n B fuel conf (2 * K) (1 : ZMod (1 * n)) g₀ g₁).bind fun opt =>
    match opt with
    | none => PMF.pure none
    | some out =>
      (PMF.piFin fun i : Fin K => measureXPMF (out ⟨i.val, by omega⟩).2).bind fun xb =>
        (PMF.piFin fun i : Fin K => measureYPMF (out ⟨K + i.val, by omega⟩).2).map fun yb =>
          some (empiricalMean xb, empiricalMean yb)

/-- Full quantum hidden-shift solver for odd modulus `n ≥ 3`. -/
noncomputable def kuperbergOdd (n B fuel conf : ℕ) [NeZero n] (hn_odd : Odd n)
    {S : Type*} [Fintype S] [DecidableEq S] (f₀ f₁ : ZMod n → S) : PMF (ZMod n) :=
  let L := Nat.log 2 n
  have h2u : IsUnit (2 : ZMod n) := by
    rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) by rfl, ZMod.isUnit_iff_coprime]
    exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by
      intro ⟨k, hk⟩; rcases hn_odd with ⟨m, hm⟩; omega)
  let u2 : (ZMod n)ˣ := h2u.unit
  (PMF.piFin fun j : Fin (L + 3) => kitaevLevelPMF n B fuel conf (u2 ^ j.val) f₀ f₁).map fun res =>
    if h : ∀ j : Fin (L + 3), (res j).isSome then
      let ĉ : Fin (L + 3) → ℝ := fun j => ((res j).get (h j)).1
      let ŝ : Fin (L + 3) → ℝ := fun j => ((res j).get (h j)).2
      ((round ((n : ℝ) * reconstructAngle L ĉ ŝ / (2 * Real.pi)) : ℤ) : ZMod n)
    else 0

private theorem kitaevLevelPMF_spec {n B fuel conf : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    (hB : 0 < B) (hBeven : 2 ∣ B) (hnB : n < B ^ fuel)
    (u : (ZMod n)ˣ) {S : Type*} [Fintype S] [DecidableEq S]
    {f₀ f₁ : ZMod n → S} {s : ZMod n} (H : HidesShift f₀ f₁ s) :
    let θ := 2 * Real.pi * (((u : ZMod n) * s).val : ℝ) / n
    ((kitaevLevelPMF n B fuel conf u f₀ f₁).toOuterMeasure
      {opt | ¬ ∃ p : ℝ × ℝ, opt = some p ∧ |p.1 - Real.cos θ| < 1 / 5 ∧
        |p.2 - Real.sin θ| < 1 / 5}).toReal ≤
      (2 * (fuel : ℝ) + 5) * Real.exp (-(conf : ℝ)) := by
  classical
  intro θ
  set K := 50 * conf
  set e1 : ZMod (1 * n) ≃+* ZMod n := ZMod.ringEquivCongr (one_mul n)
  set g₀ : ZMod (1 * n) → S := fun a => rescaleOracle u f₀ (e1 a)
  set g₁ : ZMod (1 * n) → S := fun a => rescaleOracle u f₁ (e1 a)
  set s' : ZMod (1 * n) := e1.symm ((u : ZMod n) * s)
  have Hg : HidesShift g₀ g₁ s' := by
    have Hr := hidesShift_rescale u H
    refine HidesShift.mk (Hr.injective_fst.comp e1.injective) (Hr.injective_snd.comp e1.injective)
      fun a => ?_
    dsimp only [g₀, g₁, s']
    rw [map_add, RingEquiv.apply_symm_apply]
    exact Hr.shift_eq (e1 a)
  have : NeZero (1 * n) := ⟨by have := NeZero.pos n; positivity⟩
  have hWr2 : 2 ≤ sieveWidth B n (sieveDepth B n fuel) := sieveWidth_ge_two hn2 hB
  let tgt : ZMod 1 × Fin (sieveWidth B n (sieveDepth B n fuel)) := (0, ⟨1, by omega⟩)
  have htgt_eq :
      encodeLabel 1 n (sieveWidth B n (sieveDepth B n fuel)) tgt = (1 : ZMod (1 * n)) := by
    rw [encodeLabel_apply]; simp [tgt]
  have ⟨hsupp, hfail_sieve⟩ := sieveTarget_spec (d := 1) (m := n) (B := B) (fuel := fuel)
    (conf := conf) (K := 2 * K) (by norm_num) hB hBeven hnB Hg tgt
  rw [htgt_eq] at hsupp hfail_sieve
  set μ_sieve := sieveTarget 1 n B fuel conf (2 * K) (1 : ZMod (1 * n)) g₀ g₁
  set bad : Set (Option (ℝ × ℝ)) :=
    {opt | ¬ ∃ p : ℝ × ℝ, opt = some p ∧ |p.1 - Real.cos θ| < 1 / 5 ∧ |p.2 - Real.sin θ| < 1 / 5}
  -- Compute Hoeffding bounds for `X` and `Y` measurements on `xMeasLaw` and `yMeasLaw`.
  set sgn : Bool → ℝ := fun b => if b then -1 else 1
  have hsgn_le : ∀ b : Bool, |sgn b| ≤ 1 := fun b => by cases b <;> norm_num [sgn]
  have hs'_val : ((1 : ZMod (1 * n)) * s').val = ((u : ZMod n) * s).val := by
    rw [one_mul s']
    have he1 : ∀ z : ZMod (1 * n), (e1 z).val = z.val := fun z => by
      have hz : z = ((z.val : ℕ) : ZMod (1 * n)) := (ZMod.natCast_zmod_val z).symm
      conv_lhs => rw [hz]
      rw [map_natCast, ZMod.val_natCast_of_lt (by simpa [one_mul] using ZMod.val_lt z)]
    rw [← he1 s', RingEquiv.apply_symm_apply]
  have hmean_x : ∑ b : Bool, (xMeasLaw (1 * n) s' 1 b).toReal * sgn b = Real.cos θ := by
    rw [Fintype.sum_bool]
    have htrue := PMF.toReal_true_eq_one_sub (xMeasLaw (1 * n) s' 1)
    have hfalse := xMeasLaw_false_toReal s' (1 : ZMod (1 * n))
    rw [htrue, hfalse, hs'_val]
    simp only [sgn, ↓reduceIte, Bool.false_eq_true, mul_neg, mul_one, one_mul]
    dsimp only [θ]; ring
  have hmean_y : ∑ b : Bool, (yMeasLaw (1 * n) s' 1 b).toReal * sgn b = Real.sin θ := by
    rw [Fintype.sum_bool]
    have htrue := PMF.toReal_true_eq_one_sub (yMeasLaw (1 * n) s' 1)
    have hfalse := yMeasLaw_false_toReal s' (1 : ZMod (1 * n))
    rw [htrue, hfalse, hs'_val]
    simp only [sgn, ↓reduceIte, Bool.false_eq_true, mul_neg, mul_one, one_mul]
    dsimp only [θ]; ring
  have hhoeff_x :
      (PMF.iid (xMeasLaw (1 * n) s' 1) K).toOuterMeasure
        {xb | 1 / 5 ≤ |empiricalMean xb - Real.cos θ|} ≤
      ENNReal.ofReal (2 * Real.exp (-(conf : ℝ))) := by
    rw [PMF.iid_eq_pi]
    have h := PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := K) (xMeasLaw (1 * n) s' 1) sgn hsgn_le
      (γ := 1 / 5) (by norm_num)
    rw [hmean_x] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by norm_num)))
    dsimp only [K]; push_cast; linarith
  have hhoeff_y :
      (PMF.iid (yMeasLaw (1 * n) s' 1) K).toOuterMeasure
        {yb | 1 / 5 ≤ |empiricalMean yb - Real.sin θ|} ≤
      ENNReal.ofReal (2 * Real.exp (-(conf : ℝ))) := by
    rw [PMF.iid_eq_pi]
    have h := PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := K) (yMeasLaw (1 * n) s' 1) sgn hsgn_le
      (γ := 1 / 5) (by norm_num)
    rw [hmean_y] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by norm_num)))
    dsimp only [K]; push_cast; linarith
  -- Bound `(kitaevLevelPMF).toOuterMeasure bad` by `μ_sieve none + hhoeff_x + hhoeff_y`.
  have hbad_le :
      (kitaevLevelPMF n B fuel conf u f₀ f₁).toOuterMeasure bad ≤
        μ_sieve none + ENNReal.ofReal (2 * Real.exp (-(conf : ℝ))) +
          ENNReal.ofReal (2 * Real.exp (-(conf : ℝ))) := by
    rw [kitaevLevelPMF, PMF.toOuterMeasure_bind_apply]
    have htsum :
        (∑' opt, μ_sieve opt *
          (match opt with
          | none => PMF.pure none
          | some out =>
            (PMF.piFin fun i : Fin K => measureXPMF (out ⟨i.val, by omega⟩).2).bind fun xb =>
              (PMF.piFin fun i : Fin K => measureYPMF (out ⟨K + i.val, by omega⟩).2).map fun yb =>
                some (empiricalMean xb, empiricalMean yb)).toOuterMeasure bad) ≤
        ∑' opt, μ_sieve opt *
          (if opt = none then (1 : ℝ≥0∞)
           else ENNReal.ofReal (2 * Real.exp (-(conf : ℝ))) +
             ENNReal.ofReal (2 * Real.exp (-(conf : ℝ)))) := by
      refine tsum_le_tsum fun opt => ?_
      by_cases hopt : opt ∈ μ_sieve.support
      · refine mul_le_mul' le_rfl ?_
        cases opt with
        | none =>
          simp only [↓reduceIte]
          exact PMF.toOuterMeasure_le_one _ _
        | some out =>
          simp only [reduceCtorEq, ↓reduceIte]
          have hx_eq : (PMF.piFin fun i : Fin K => measureXPMF (out ⟨i.val, by omega⟩).2) =
              PMF.iid (xMeasLaw (1 * n) s' 1) K := by
            rw [← PMF.piFin_const]
            exact congrArg PMF.piFin (funext fun i =>
              measureXPMF_of_isPhaseQubit (hsupp out hopt ⟨i.val, by omega⟩).2)
          have hy_eq : (PMF.piFin fun i : Fin K => measureYPMF (out ⟨K + i.val, by omega⟩).2) =
              PMF.iid (yMeasLaw (1 * n) s' 1) K := by
            rw [← PMF.piFin_const]
            exact congrArg PMF.piFin (funext fun i =>
              measureYPMF_of_isPhaseQubit (hsupp out hopt ⟨K + i.val, by omega⟩).2)
          rw [hx_eq, hy_eq, PMF.toOuterMeasure_bind_apply]
          calc ∑' xb, PMF.iid (xMeasLaw (1 * n) s' 1) K xb *
                ((PMF.iid (yMeasLaw (1 * n) s' 1) K).map fun yb =>
                  some (empiricalMean xb, empiricalMean yb)).toOuterMeasure bad
              ≤ ∑' xb, PMF.iid (xMeasLaw (1 * n) s' 1) K xb *
                  ((if 1 / 5 ≤ |empiricalMean xb - Real.cos θ| then (1 : ℝ≥0∞) else 0) +
                    ENNReal.ofReal (2 * Real.exp (-(conf : ℝ)))) := by
                refine tsum_le_tsum fun xb => mul_le_mul' le_rfl ?_
                by_cases hxb : 1 / 5 ≤ |empiricalMean xb - Real.cos θ|
                · simp only [hxb, ↓reduceIte]
                  exact (PMF.toOuterMeasure_le_one _ _).trans le_self_add
                · simp only [hxb, ↓reduceIte, zero_add]
                  rw [PMF.toOuterMeasure_map_apply]
                  refine (PMF.toOuterMeasure _ |>.mono ?_).trans hhoeff_y
                  intro yb hyb
                  simp only [Set.mem_preimage, bad, Set.mem_ofPred_eq, Option.some.injEq,
                    exists_eq_left'] at hyb
                  push Not at hxb hyb
                  exact hyb hxb
            _ = (PMF.iid (xMeasLaw (1 * n) s' 1) K).toOuterMeasure
                  {xb | 1 / 5 ≤ |empiricalMean xb - Real.cos θ|} +
                ENNReal.ofReal (2 * Real.exp (-(conf : ℝ))) := by
                simp_rw [mul_add]
                rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul (ENNReal.ofReal _),
                  PMF.toOuterMeasure_apply]
                congr 1
                refine tsum_congr fun xb => ?_
                by_cases h : (1 / 5 : ℝ) ≤ |empiricalMean xb - Real.cos θ| <;>
                  simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, mul_one, mul_zero]
            _ ≤ ENNReal.ofReal (2 * Real.exp (-(conf : ℝ))) +
                ENNReal.ofReal (2 * Real.exp (-(conf : ℝ))) :=
                add_le_add hhoeff_x le_rfl
      · rw [PMF.mem_support_iff, not_not] at hopt; simp [hopt]
    refine htsum.trans ?_
    rw [tsum_eq_add_tsum_ite (b := none)]
    simp only [↓reduceIte, mul_one]
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    calc _ ≤ ∑' opt, μ_sieve opt *
            (ENNReal.ofReal (2 * Real.exp (-(conf : ℝ))) +
              ENNReal.ofReal (2 * Real.exp (-(conf : ℝ)))) := by
          refine tsum_le_tsum fun opt => ?_; split_ifs <;> simp
      _ = ENNReal.ofReal (2 * Real.exp (-(conf : ℝ))) +
            ENNReal.ofReal (2 * Real.exp (-(conf : ℝ))) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hdepth : (sieveDepth B n fuel : ℝ) ≤ fuel := by exact_mod_cast sieveDepth_le B n fuel
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩,
      ENNReal.ofReal_ne_top⟩) hbad_le
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩)
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h1
  have hexp_nn : 0 ≤ Real.exp (-(conf : ℝ)) := by positivity
  nlinarith

private theorem kuperbergOdd_spec {n B fuel conf : ℕ} [NeZero n] (hn_odd : Odd n) (hn2 : 2 ≤ n)
    (hB : 0 < B) (hBeven : 2 ∣ B) (hnB : n < B ^ fuel)
    {S : Type*} [Fintype S] [DecidableEq S] {f₀ f₁ : ZMod n → S} {s : ZMod n}
    (H : HidesShift f₀ f₁ s) :
    1 - ((kuperbergOdd n B fuel conf hn_odd f₀ f₁) s).toReal ≤
      ((Nat.log 2 n + 3 : ℕ) : ℝ) * (2 * (fuel : ℝ) + 5) * Real.exp (-(conf : ℝ)) := by
  classical
  set L := Nat.log 2 n
  have h2u : IsUnit (2 : ZMod n) := by
    rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) by rfl, ZMod.isUnit_iff_coprime]
    exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by
      intro ⟨k, hk⟩; rcases hn_odd with ⟨m, hm⟩; omega)
  set u2 : (ZMod n)ˣ := h2u.unit
  have hu2_val : (u2 : ZMod n) = 2 := IsUnit.unit_spec h2u
  set μ_all := PMF.piFin fun j : Fin (L + 3) => kitaevLevelPMF n B fuel conf (u2 ^ j.val) f₀ f₁
  set good : Set (Fin (L + 3) → Option (ℝ × ℝ)) :=
    {res | ∀ j : Fin (L + 3),
      ∃ p : ℝ × ℝ, res j = some p ∧
        |p.1 - Real.cos (2 * Real.pi * (((u2 ^ j.val : (ZMod n)ˣ) * s).val : ℝ) / n)| < 1 / 5 ∧
        |p.2 - Real.sin (2 * Real.pi * (((u2 ^ j.val : (ZMod n)ˣ) * s).val : ℝ) / n)| < 1 / 5}
  have hgood_win : ∀ res ∈ good,
      (if h : ∀ j : Fin (L + 3), (res j).isSome then
        ((round ((n : ℝ) * reconstructAngle L
          (fun j => ((res j).get (h j)).1) (fun j => ((res j).get (h j)).2) / (2 * Real.pi)) : ℤ) :
          ZMod n)
      else 0) = s := by
    intro res hres
    have hsome : ∀ j : Fin (L + 3), (res j).isSome := fun j => by
      obtain ⟨p, hp, _⟩ := hres j; simp [hp]
    split_ifs
    refine reconstructAngle_exact (Nat.lt_pow_succ_log_self one_lt_two n) s fun j => ?_
    obtain ⟨p, hp, h1, h2⟩ := hres j
    have hget : (res j).get (hsome j) = p :=
      Option.some.inj ((Option.some_get (hsome j)).trans hp)
    have hpow : ((u2 ^ j.val : (ZMod n)ˣ) : ZMod n) = (2 : ZMod n) ^ j.val := by
      rw [Units.val_pow_eq_pow_val, hu2_val]
    rw [hget, ← hpow]
    exact ⟨h1, h2⟩
  have hfail_le :
      (kuperbergOdd n B fuel conf hn_odd f₀ f₁).toOuterMeasure {x | x ≠ s} ≤
        μ_all.toOuterMeasure goodᶜ := by
    rw [kuperbergOdd, PMF.toOuterMeasure_map_apply]
    refine μ_all.toOuterMeasure.mono fun res hres => ?_
    intro hg
    exact hres (hgood_win res hg)
  have hunion :
      μ_all.toOuterMeasure goodᶜ ≤
        ∑ j : Fin (L + 3),
          (kitaevLevelPMF n B fuel conf (u2 ^ j.val) f₀ f₁).toOuterMeasure
            {opt | ¬ ∃ p : ℝ × ℝ, opt = some p ∧
              |p.1 - Real.cos (2 * Real.pi *
                (((u2 ^ j.val : (ZMod n)ˣ) * s).val : ℝ) / n)| < 1 / 5 ∧
              |p.2 - Real.sin (2 * Real.pi *
                (((u2 ^ j.val : (ZMod n)ˣ) * s).val : ℝ) / n)| < 1 / 5} := by
    have hsub : goodᶜ ⊆ ⋃ j : Fin (L + 3), {res : Fin (L + 3) → Option (ℝ × ℝ) |
        ¬ ∃ p : ℝ × ℝ, res j = some p ∧
          |p.1 - Real.cos (2 * Real.pi *
            (((u2 ^ j.val : (ZMod n)ˣ) * s).val : ℝ) / n)| < 1 / 5 ∧
          |p.2 - Real.sin (2 * Real.pi *
            (((u2 ^ j.val : (ZMod n)ˣ) * s).val : ℝ) / n)| < 1 / 5} := by
      intro res hres
      simp only [Set.mem_compl_iff, good, Set.mem_ofPred_eq, not_forall] at hres
      rcases hres with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    refine (μ_all.toOuterMeasure.mono hsub).trans ?_
    refine (MeasureTheory.measure_iUnion_le (μ := μ_all.toOuterMeasure)
      (ι := Fin (L + 3)) _).trans ?_
    rw [tsum_fintype]
    refine le_of_eq (sum_congr rfl fun j _ => ?_)
    have hproj := PMF.piFin_map_eval
      (fun j : Fin (L + 3) => kitaevLevelPMF n B fuel conf (u2 ^ j.val) f₀ f₁) j
    rw [← hproj, PMF.toOuterMeasure_map_apply]
    rfl
  have h1sub : 1 - ((kuperbergOdd n B fuel conf hn_odd f₀ f₁) s).toReal =
      ((kuperbergOdd n B fuel conf hn_odd f₀ f₁).toOuterMeasure {x | x ≠ s}).toReal := by
    have hadd := PMF.toOuterMeasure_toReal_add_compl (kuperbergOdd n B fuel conf hn_odd f₀ f₁)
      ({s} : Set (ZMod n))
    have hs_eq : (kuperbergOdd n B fuel conf hn_odd f₀ f₁).toOuterMeasure {s} =
        (kuperbergOdd n B fuel conf hn_odd f₀ f₁) s := by
      rw [PMF.toOuterMeasure_apply_singleton]
    rw [hs_eq] at hadd
    have hcompl : ({s} : Set (ZMod n))ᶜ = {x | x ≠ s} := rfl
    rw [← hcompl]; linarith
  rw [h1sub]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => PMF.toOuterMeasure_ne_top _ _)
    (hfail_le.trans hunion)).trans ?_
  rw [ENNReal.toReal_sum (fun _ _ => PMF.toOuterMeasure_ne_top _ _)]
  calc ∑ j : Fin (L + 3),
        ((kitaevLevelPMF n B fuel conf (u2 ^ j.val) f₀ f₁).toOuterMeasure _).toReal
      ≤ ∑ _j : Fin (L + 3), (2 * (fuel : ℝ) + 5) * Real.exp (-(conf : ℝ)) :=
          sum_le_sum fun j _ => kitaevLevelPMF_spec hn2 hB hBeven hnB (u2 ^ j.val) H
    _ = ((L + 3 : ℕ) : ℝ) * (2 * (fuel : ℝ) + 5) * Real.exp (-(conf : ℝ)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ### Even-Modulus Recursive Halving and Unified Kuperberg Solver -/

/-- Recursive quantum solver for modulus `2 ^ a * m` (`m` odd, positive): peels off `a` least
significant bits via `sieveTarget` at `d = 2` and `measureXPMF_half_of_isPhaseQubit`, then runs
`kuperbergOdd` on the odd modulus `m` (or returns `0` immediately when `m = 1`). -/
noncomputable def kuperbergEven (m B fuel conf : ℕ) [NeZero m] (hm_odd : Odd m) :
    (a : ℕ) → {S : Type*} → [Fintype S] → [DecidableEq S] →
    (ZMod (2 ^ a * m) → S) → (ZMod (2 ^ a * m) → S) → PMF (ZMod (2 ^ a * m))
  | 0, _, _, _, f₀, f₁ =>
    if hm2 : 2 ≤ m then
      let e := ZMod.ringEquivCongr (one_mul m)
      (kuperbergOdd m B fuel conf hm_odd (fun x => f₀ (e.symm x)) (fun x => f₁ (e.symm x))).map
        e.symm
    else PMF.pure 0
  | a + 1, _, _, _, f₀, f₁ =>
    have : NeZero (2 ^ a * m) := ⟨by have := NeZero.pos m; positivity⟩
    let e := ZMod.ringEquivCongr (show 2 * (2 ^ a * m) = 2 ^ (a + 1) * m by ring)
    let g₀ := fun x => f₀ (e x)
    let g₁ := fun x => f₁ (e x)
    (sieveTarget 2 (2 ^ a * m) B fuel conf 1 ((2 ^ a * m : ℕ) : ZMod (2 * (2 ^ a * m))) g₀ g₁).bind
      fun opt =>
        match opt with
        | none => PMF.pure 0
        | some out =>
          (measureXPMF (out 0).2).bind fun b₀ =>
            let h₀ : ZMod (2 ^ a * m) → _ := fun x => g₀ ((2 * x.val : ℕ) : ZMod (2 * (2 ^ a * m)))
            let h₁ : ZMod (2 ^ a * m) → _ := fun x =>
              g₁ ((2 * x.val + if b₀ then 1 else 0 : ℕ) : ZMod (2 * (2 ^ a * m)))
            (kuperbergEven m B fuel conf hm_odd a h₀ h₁).map fun s' =>
              e ((2 * s'.val + if b₀ then 1 else 0 : ℕ) : ZMod (2 * (2 ^ a * m)))

private theorem kuperbergEven_spec {m B fuel conf : ℕ} [NeZero m] (hm_odd : Odd m)
    (hB : 0 < B) (hBeven : 2 ∣ B) :
    ∀ (a : ℕ), 2 ^ a * m < B ^ fuel → ∀ {S : Type*} [Fintype S] [DecidableEq S]
      {f₀ f₁ : ZMod (2 ^ a * m) → S} {s : ZMod (2 ^ a * m)},
      HidesShift f₀ f₁ s →
      1 - ((kuperbergEven m B fuel conf hm_odd a f₀ f₁) s).toReal ≤
        ((a : ℝ) * (2 * (fuel : ℝ) + 1) +
          ((Nat.log 2 m + 3 : ℕ) : ℝ) * (2 * (fuel : ℝ) + 5)) * Real.exp (-(conf : ℝ)) := by
  intro a
  induction a with
  | zero =>
    intro haB S _ _ f₀ f₁ s H
    dsimp only [kuperbergEven]
    split_ifs with hm2
    · set e := ZMod.ringEquivCongr (one_mul m)
      have hH : HidesShift (fun x => f₀ (e.symm x)) (fun x => f₁ (e.symm x)) (e s) :=
        HidesShift.mk (H.injective_fst.comp e.symm.injective)
          (H.injective_snd.comp e.symm.injective)
          fun x => by rw [H.shift_eq, map_add, RingEquiv.symm_apply_apply]
      have hmB : m < B ^ fuel := by simpa using haB
      have hodd := kuperbergOdd_spec (conf := conf) hm_odd hm2 hB hBeven hmB hH
      have hmap : ((kuperbergOdd m B fuel conf hm_odd
          (fun x => f₀ (e.symm x)) (fun x => f₁ (e.symm x))).map e.symm) s =
          kuperbergOdd m B fuel conf hm_odd
            (fun x => f₀ (e.symm x)) (fun x => f₁ (e.symm x)) (e s) := by
        rw [PMF.map_apply, tsum_eq_single (e s)]
        · simp
        · intro x hx
          have hne : s ≠ e.symm x := fun h => hx (by rw [h, RingEquiv.apply_symm_apply])
          simp [hne]
      rw [hmap]
      simpa using hodd
    · have hm1 : m = 1 := by have := NeZero.pos m; omega
      have hsub : Subsingleton (ZMod (2 ^ 0 * m)) := by
        rw [pow_zero, one_mul, hm1]; infer_instance
      have hs0 : s = 0 := Subsingleton.elim s 0
      rw [hs0, PMF.pure_apply_self, ENNReal.toReal_one, sub_self]
      positivity
  | succ k ih =>
    intro haB S _ _ f₀ f₁ s H
    have : NeZero (2 ^ k * m) := ⟨by have := NeZero.pos m; positivity⟩
    have : NeZero (2 * (2 ^ k * m)) := ⟨by have := NeZero.pos m; positivity⟩
    let M := 2 ^ k * m
    let e := ZMod.ringEquivCongr (show 2 * (2 ^ k * m) = 2 ^ (k + 1) * m by ring)
    let g₀ := fun x => f₀ (e x)
    let g₁ := fun x => f₁ (e x)
    set s₂ : ZMod (2 * M) := e.symm s
    have Hg : HidesShift g₀ g₁ s₂ :=
      HidesShift.mk (H.injective_fst.comp e.injective)
        (H.injective_snd.comp e.injective) fun x => by
        dsimp only [g₀, g₁, s₂]; rw [H.shift_eq, map_add, RingEquiv.apply_symm_apply]
    have hMB : M < B ^ fuel := by
      have : M < 2 ^ (k + 1) * m := by
        dsimp only [M]; rw [pow_succ']; have := NeZero.pos m; nlinarith [Nat.one_le_pow k 2 two_pos]
      omega
    have hWr_pos : 0 < sieveWidth B M (sieveDepth B M fuel) :=
      sieveWidth_pos (NeZero.pos M) hB
    let tgt : ZMod 2 × Fin (sieveWidth B M (sieveDepth B M fuel)) := (1, ⟨0, hWr_pos⟩)
    have htgt_eq : encodeLabel 2 M (sieveWidth B M (sieveDepth B M fuel)) tgt =
        (M : ZMod (2 * M)) := by
      rw [encodeLabel_apply]
      simp [tgt, show (1 : ZMod 2).val = 1 by decide]
    have ⟨hsupp, hfail_sieve⟩ := sieveTarget_spec (d := 2) (m := M) (B := B) (fuel := fuel)
      (conf := conf) (K := 1) le_rfl hB hBeven hMB Hg tgt
    rw [htgt_eq] at hsupp hfail_sieve
    set b₀ : Bool := decide (s₂.val % 2 = 1)
    set h₀ : ZMod M → S := fun x => g₀ ((2 * x.val : ℕ) : ZMod (2 * M))
    set h₁ : ZMod M → S := fun x => g₁ ((2 * x.val + if b₀ then 1 else 0 : ℕ) : ZMod (2 * M))
    set s' : ZMod M := ((s₂.val / 2 : ℕ) : ZMod M)
    have hM_pos : 0 < M := NeZero.pos M
    have hH' : HidesShift h₀ h₁ s' := by
      refine HidesShift.mk ?_ ?_ ?_
      · intro x y hxy
        have hEq := Hg.injective_fst hxy
        have hval : (2 * x.val) = (2 * y.val) := by
          have hx := ZMod.val_natCast_of_lt (n := 2 * M) (a := 2 * x.val) (by
            have := ZMod.val_lt x; omega)
          have hy := ZMod.val_natCast_of_lt (n := 2 * M) (a := 2 * y.val) (by
            have := ZMod.val_lt y; omega)
          rw [← hx, ← hy, hEq]
        rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, show x.val = y.val by omega]
      · intro x y hxy
        have hEq := Hg.injective_snd hxy
        have hval : 2 * x.val + (if b₀ then 1 else 0) = 2 * y.val + (if b₀ then 1 else 0) := by
          have hx := ZMod.val_natCast_of_lt (n := 2 * M) (a := 2 * x.val + if b₀ then 1 else 0) (by
            have := ZMod.val_lt x; cases b₀ <;> simp <;> omega)
          have hy := ZMod.val_natCast_of_lt (n := 2 * M) (a := 2 * y.val + if b₀ then 1 else 0) (by
            have := ZMod.val_lt y; cases b₀ <;> simp <;> omega)
          rw [← hx, ← hy, hEq]
        rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, show x.val = y.val by omega]
      · intro x
        dsimp only [h₀, h₁]
        rw [Hg.shift_eq]
        congr 1
        have hs'_val : s'.val = s₂.val / 2 :=
          ZMod.val_natCast_of_lt (by have := ZMod.val_lt s₂; omega)
        have hmod2 : (if b₀ then 1 else 0) = s₂.val % 2 := by
          dsimp only [b₀]
          rcases Nat.mod_two_eq_zero_or_one s₂.val with h | h <;> simp [h]
        have hadd_val : (x + s').val + M * ((x.val + s'.val) / M) = x.val + s'.val := by
          rw [ZMod.val_add]; exact Nat.mod_add_div _ M
        have h2M : ((2 * M : ℕ) : ZMod (2 * M)) = 0 := ZMod.natCast_self _
        have hdiv_mod : 2 * (s₂.val / 2) + s₂.val % 2 = s₂.val := Nat.div_add_mod s₂.val 2
        have hC := congrArg (Nat.cast : ℕ → ZMod (2 * M)) hadd_val
        push_cast at hC
        have hsum : ((2 * (x + s').val + if b₀ then 1 else 0 : ℕ) : ZMod (2 * M)) =
            ((2 * x.val + s₂.val : ℕ) : ZMod (2 * M)) := by
          rw [hmod2]
          conv_rhs => rw [← hdiv_mod, ← hs'_val]
          push_cast
          have hmul2 : (2 : ZMod (2 * M)) * ((x + s').val : ZMod (2 * M)) =
              (2 : ZMod (2 * M)) * (x.val : ZMod (2 * M)) +
                (2 : ZMod (2 * M)) * (s'.val : ZMod (2 * M)) := by
            have h2 := congrArg ((2 : ZMod (2 * M)) * ·) hC
            have h2M' : (2 : ZMod (2 * M)) * (M : ZMod (2 * M)) = 0 := by
              rw [show (2 : ZMod (2 * M)) * (M : ZMod (2 * M)) = ((2 * M : ℕ) : ZMod (2 * M)) by
                push_cast; rfl, ZMod.natCast_self]
            calc (2 : ZMod (2 * M)) * (x + s').val
                = (2 : ZMod (2 * M)) * ((x + s').val + M * ((x.val + s'.val) / M : ℕ)) -
                    ((2 : ZMod (2 * M)) * M) * ((x.val + s'.val) / M : ℕ) := by ring
              _ = (2 : ZMod (2 * M)) * (x.val + s'.val) := by rw [h2, h2M', zero_mul, sub_zero]
              _ = _ := by ring
          linear_combination hmul2
        rw [hsum]
        push_cast
        rw [ZMod.natCast_zmod_val]
    have hrec_s : e ((2 * s'.val + if b₀ then 1 else 0 : ℕ) : ZMod (2 * M)) = s := by
      have hs'_val : s'.val = s₂.val / 2 :=
        ZMod.val_natCast_of_lt (by have := ZMod.val_lt s₂; omega)
      have hmod2 : (if b₀ then 1 else 0) = s₂.val % 2 := by
        dsimp only [b₀]
        rcases Nat.mod_two_eq_zero_or_one s₂.val with h | h <;> simp [h]
      rw [hs'_val, hmod2, Nat.div_add_mod, ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]
    set μ_sieve := sieveTarget 2 M B fuel conf 1 (M : ZMod (2 * M)) g₀ g₁
    have hwin_ge :
        (1 - μ_sieve none) * (kuperbergEven m B fuel conf hm_odd k h₀ h₁ s') ≤
          kuperbergEven m B fuel conf hm_odd (k + 1) f₀ f₁ s := by
      rw [kuperbergEven, PMF.bind_apply]
      have hsum_some : (∑' opt, if opt = none then 0 else μ_sieve opt) = 1 - μ_sieve none := by
        have htot := μ_sieve.tsum_coe
        rw [tsum_eq_add_tsum_ite (b := none)] at htot
        exact ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top μ_sieve none)
          (by rw [add_comm]; convert htot)
      calc (1 - μ_sieve none) * kuperbergEven m B fuel conf hm_odd k h₀ h₁ s'
          = ∑' opt, (if opt = none then 0 else μ_sieve opt) *
              kuperbergEven m B fuel conf hm_odd k h₀ h₁ s' := by
            rw [ENNReal.tsum_mul_right, hsum_some]
        _ ≤ _ := by
            refine tsum_le_tsum fun opt => ?_
            by_cases hopt : opt ∈ μ_sieve.support
            · cases opt with
              | none => simp
              | some out =>
                simp only [reduceCtorEq, ↓reduceIte]
                refine mul_le_mul' le_rfl ?_
                have hmeas : measureXPMF (out 0).2 = PMF.pure b₀ :=
                  measureXPMF_half_of_isPhaseQubit hM_pos s₂ (hsupp out hopt 0).2
                rw [hmeas, PMF.pure_bind, PMF.map_apply]
                refine le_trans ?_ (le_tsum _ s')
                rw [ite_eq_left_of_eq_true _ _ (eq_true hrec_s.symm)]
            · rw [PMF.mem_support_iff, not_not] at hopt
              simp only [hopt, ite_self, zero_mul, zero_le]
    have hwin_toReal : (1 - (μ_sieve none).toReal) *
        (kuperbergEven m B fuel conf hm_odd k h₀ h₁ s').toReal ≤
        (kuperbergEven m B fuel conf hm_odd (k + 1) f₀ f₁ s).toReal := by
      have h1 := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hwin_ge
      rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
        ENNReal.toReal_one] at h1
      exact h1
    have hih := ih hMB hH'
    have hdepth : (sieveDepth B M fuel : ℝ) ≤ fuel := by exact_mod_cast sieveDepth_le B M fuel
    have hμ_le1 : (μ_sieve none).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one μ_sieve none)
    have hμ_nn : 0 ≤ (μ_sieve none).toReal := ENNReal.toReal_nonneg
    have hke_le1 : (kuperbergEven m B fuel conf hm_odd k h₀ h₁ s').toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
    have hke_nn : 0 ≤ (kuperbergEven m B fuel conf hm_odd k h₀ h₁ s').toReal :=
      ENNReal.toReal_nonneg
    have hexp_nn : 0 ≤ Real.exp (-(conf : ℝ)) := by positivity
    have h1sub_prod :
        1 - (kuperbergEven m B fuel conf hm_odd (k + 1) f₀ f₁ s).toReal ≤
          (μ_sieve none).toReal +
            (1 - (kuperbergEven m B fuel conf hm_odd k h₀ h₁ s').toReal) := by
      nlinarith
    push_cast at hih ⊢
    nlinarith

/-! ### Unified `2^{O(√(log n))}` Kuperberg Solver and Explicit Complexity Bounds -/

/-- Bucket factor `B(n) = 2 ^ (⌊√(⌊log₂ n⌋)⌋ + 1)` for Kuperberg's algorithm on `ZMod n`. -/
def kuperbergBucket (n : ℕ) : ℕ :=
  2 ^ (Nat.sqrt (Nat.log 2 n) + 1)

/-- Stage fuel `t(n) = ⌊√(⌊log₂ n⌋)⌋ + 1`. -/
def kuperbergFuel (n : ℕ) : ℕ :=
  Nat.sqrt (Nat.log 2 n) + 1

/-- Confidence parameter `conf(n) = ⌊log₂ n⌋ + 10`. -/
def kuperbergConf (n : ℕ) : ℕ :=
  Nat.log 2 n + 10

/-- Explicit total coherent oracle query count of `kuperbergSolver n`. -/
def kuperbergQueries (n : ℕ) : ℕ :=
  if n < 2 then 0
  else
    let a := n.factorization 2
    let m := n / 2 ^ a
    let B := kuperbergBucket n
    let fuel := kuperbergFuel n
    let conf := kuperbergConf n
    let halvingQueries :=
      ∑ k ∈ range a, sieveBatchSize B (sieveBottomSize B conf 1) (sieveDepth B (2 ^ k * m) fuel)
    let oddQueries :=
      if 2 ≤ m then
        (Nat.log 2 m + 3) *
          sieveBatchSize B (sieveBottomSize B conf (2 * (50 * conf))) (sieveDepth B m fuel)
      else 0
    halvingQueries + oddQueries

/-- Explicit upper bound on total elementary quantum gates and classical operations performed by
`kuperbergSolver n`. -/
def kuperbergSteps (n : ℕ) : ℕ :=
  if n < 2 then 1
  else 4 * kuperbergQueries n + 100 * (Nat.log 2 n + 10) ^ 2

/-- Unified Kuperberg quantum algorithm for the Abelian Hidden Shift Problem on `ZMod n`
(`n ≥ 2`, `main.tex:914-925`). Depends only on `(f₀, f₁)`. -/
noncomputable def kuperbergSolver (n : ℕ) {S : Type*} [Fintype S] [DecidableEq S]
    (f₀ f₁ : ZMod n → S) : PMF (ZMod n) :=
  if hn2 : 2 ≤ n then
    let a := n.factorization 2
    let m := n / 2 ^ a
    have hm_pos : 0 < m := by
      have hmul := Nat.ordProj_mul_ordCompl_eq_self n 2
      have hn0 : n ≠ 0 := by omega
      by_contra h0; push Not at h0
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
      rw [show n / 2 ^ a = m from rfl, hm0, mul_zero] at hmul
      exact hn0 hmul.symm
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hm_odd : Odd m := by
      have hndvd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | hodd
      · exfalso; exact hndvd ⟨r, by omega⟩
      · exact hodd
    let e := ZMod.ringEquivCongr (Nat.ordProj_mul_ordCompl_eq_self n 2)
    (kuperbergEven m (kuperbergBucket n) (kuperbergFuel n) (kuperbergConf n) hm_odd a
      (fun x => f₀ (e x)) (fun x => f₁ (e x))).map e
  else PMF.pure 0

private theorem sq_add_ten_le_sixteen_mul_pow_two (t : ℕ) :
    t ^ 2 + 10 ≤ 16 * 2 ^ t := by
  have h4 : ∀ k : ℕ, 4 ≤ k → k ^ 2 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      calc (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (r + 1) := (pow_succ' 2 r).symm
  by_cases ht : 4 ≤ t
  · have := h4 t ht
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 two_pos
    nlinarith
  · interval_cases t <;> norm_num

private theorem kuperberg_complexity_bound {n : ℕ} (hn2 : 2 ≤ n) :
    (kuperbergQueries n : ℝ) ≤ (2 : ℝ) ^ (22 * Real.sqrt (Real.log n) + 34) ∧
    (kuperbergSteps n : ℝ) ≤ (2 : ℝ) ^ (22 * Real.sqrt (Real.log n) + 34) := by
  set L := Nat.log 2 n
  set t := Nat.sqrt L + 1
  set B := 2 ^ t
  set conf := L + 10
  set a := n.factorization 2
  set m := n / 2 ^ a
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le one_lt_two (by simpa using hn2)
  have hsq1 : 1 ≤ Nat.sqrt L := Nat.le_sqrt.mpr (by omega)
  have ht2 : 2 ≤ t := by dsimp only [t]; omega
  have hB4 : 4 ≤ B := by
    have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right two_pos ht2
    simpa [B] using this
  have hB_le_bot : B ≤ sieveBottomSize B conf 1 := by
    rw [sieveBottomSize_eq]; dsimp only [conf]; nlinarith
  have hB_le_bot2 : B ≤ sieveBottomSize B conf (2 * (50 * conf)) := by
    rw [sieveBottomSize_eq]; dsimp only [conf]; nlinarith
  have ha_le : a ≤ L := by
    have hdvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
    have hle : 2 ^ a ≤ n := Nat.le_of_dvd (by omega) hdvd
    exact Nat.le_log_of_pow_le one_lt_two hle
  have hm_le : m ≤ n := Nat.div_le_self n _
  have hLm_le : Nat.log 2 m ≤ L := Nat.log_mono_right hm_le
  have hhalv_le :
      (∑ k ∈ range a, sieveBatchSize B (sieveBottomSize B conf 1)
        (sieveDepth B (2 ^ k * m) t)) ≤
      a * (68 ^ t * sieveBottomSize B conf 1) := by
    calc ∑ k ∈ range a, sieveBatchSize B (sieveBottomSize B conf 1)
            (sieveDepth B (2 ^ k * m) t)
        ≤ ∑ _k ∈ range a, 68 ^ t * sieveBottomSize B conf 1 := by
          refine sum_le_sum fun k _ => ?_
          refine (sieveBatchSize_le hB_le_bot _).trans ?_
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (sieveDepth_le _ _ _))
      _ = a * (68 ^ t * sieveBottomSize B conf 1) := by simp
  have hodd_le :
      (if 2 ≤ m then
        (Nat.log 2 m + 3) *
          sieveBatchSize B (sieveBottomSize B conf (2 * (50 * conf))) (sieveDepth B m t)
       else 0) ≤
      (L + 3) * (68 ^ t * sieveBottomSize B conf (2 * (50 * conf))) := by
    split_ifs
    · refine Nat.mul_le_mul (by omega) ?_
      refine (sieveBatchSize_le hB_le_bot2 _).trans ?_
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (sieveDepth_le _ _ _))
    · exact Nat.zero_le _
  have hbot_le : sieveBottomSize B conf 1 ≤ sieveBottomSize B conf (2 * (50 * conf)) := by
    rw [sieveBottomSize_eq, sieveBottomSize_eq]; dsimp only [conf]; nlinarith
  have hbot_ub : sieveBottomSize B conf (2 * (50 * conf)) ≤ 2048 * B ^ 2 * conf := by
    rw [sieveBottomSize_eq]
    have : 16 * B * (2 * (50 * conf)) = 1600 * B * conf := by ring
    rw [this]
    have h4B : 1600 * B ≤ 1920 * B ^ 2 := by nlinarith
    nlinarith
  have hconf_ub : conf ≤ 16 * 2 ^ t := by
    have hLt : L < t ^ 2 := by
      have := Nat.lt_succ_sqrt L
      dsimp only [t]; nlinarith
    have := sq_add_ten_le_sixteen_mul_pow_two t
    dsimp only [conf]; omega
  have h68 : 68 ^ t ≤ 128 ^ t := Nat.pow_le_pow_left (by norm_num) t
  have h128 : 128 ^ t = 2 ^ (7 * t) := by
    rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul]
  have hB2 : B ^ 2 = 2 ^ (2 * t) := by
    dsimp only [B]; rw [← pow_mul, mul_comm]
  have hQ_nat : kuperbergQueries n ≤ 2 ^ (11 * t + 20) := by
    rw [kuperbergQueries]
    split_ifs
    · omega
    have h1 : (∑ k ∈ range a, sieveBatchSize B (sieveBottomSize B conf 1)
          (sieveDepth B (2 ^ k * m) t)) +
        (if 2 ≤ m then
          (Nat.log 2 m + 3) *
            sieveBatchSize B (sieveBottomSize B conf (2 * (50 * conf))) (sieveDepth B m t)
         else 0) ≤
        (2 * conf) * (68 ^ t * (2048 * B ^ 2 * conf)) := by
      have hsum := add_le_add hhalv_le hodd_le
      have hfactor : a * (68 ^ t * sieveBottomSize B conf 1) +
          (L + 3) * (68 ^ t * sieveBottomSize B conf (2 * (50 * conf))) ≤
          (a + (L + 3)) * (68 ^ t * (2048 * B ^ 2 * conf)) := by
        have ha1 : a * (68 ^ t * sieveBottomSize B conf 1) ≤
            a * (68 ^ t * (2048 * B ^ 2 * conf)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_trans hbot_le hbot_ub))
        have hb1 : (L + 3) * (68 ^ t * sieveBottomSize B conf (2 * (50 * conf))) ≤
            (L + 3) * (68 ^ t * (2048 * B ^ 2 * conf)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbot_ub)
        rw [add_mul a (L + 3)]; exact add_le_add ha1 hb1
      have hcoef : a + (L + 3) ≤ 2 * conf := by dsimp only [conf]; omega
      exact (hsum.trans hfactor).trans (Nat.mul_le_mul_right _ hcoef)
    refine h1.trans ?_
    calc (2 * conf) * (68 ^ t * (2048 * B ^ 2 * conf))
        ≤ (2 * (16 * 2 ^ t)) * (128 ^ t * (2048 * B ^ 2 * (16 * 2 ^ t))) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul_left 2 hconf_ub) ?_
          exact Nat.mul_le_mul h68 (Nat.mul_le_mul_left _ hconf_ub)
      _ = 2 ^ (11 * t + 20) := by
          rw [h128, hB2]
          have hpow : (2 * (16 * 2 ^ t)) * (2 ^ (7 * t) * (2048 * 2 ^ (2 * t) * (16 * 2 ^ t))) =
              2 ^ (1 + 4 + 11 + 4) * (2 ^ t * 2 ^ (7 * t) * 2 ^ (2 * t) * 2 ^ t) := by ring
          rw [hpow, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
  have hS_nat : kuperbergSteps n ≤ 2 ^ (11 * t + 23) := by
    rw [kuperbergSteps]
    split_ifs
    · omega
    have hc2 : 100 * conf ^ 2 ≤ 2 ^ (11 * t + 22) := by
      calc 100 * conf ^ 2 ≤ 128 * (16 * 2 ^ t) ^ 2 := by
            refine Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hconf_ub 2)
        _ = 2 ^ (2 * t + 15) := by
            have : 128 * (16 * 2 ^ t) ^ 2 = 2 ^ 15 * (2 ^ t) ^ 2 := by ring
            rw [this, ← pow_mul, mul_comm t 2, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (11 * t + 22) := Nat.pow_le_pow_right two_pos (by omega)
    have h4Q : 4 * kuperbergQueries n ≤ 2 ^ (11 * t + 22) := by
      calc 4 * kuperbergQueries n ≤ 4 * 2 ^ (11 * t + 20) := Nat.mul_le_mul_left 4 hQ_nat
        _ = 2 ^ (11 * t + 22) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    calc 4 * kuperbergQueries n + 100 * conf ^ 2
        ≤ 2 ^ (11 * t + 22) + 2 ^ (11 * t + 22) := add_le_add h4Q hc2
      _ = 2 ^ (11 * t + 23) := by rw [← two_mul, ← pow_succ']
  -- Convert `11 * t + 23` to `22 * √(Real.log n) + 34`.
  have hexp_le : ((11 * t + 23 : ℕ) : ℝ) ≤ 22 * Real.sqrt (Real.log n) + 34 := by
    clear hhalv_le hodd_le hbot_le hbot_ub hconf_ub h68 h128 hB2 hQ_nat hS_nat
      hB_le_bot hB_le_bot2 ha_le hm_le hLm_le hB4 ht2 hsq1 hL1
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2L : ((2 ^ L : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hL_log : (L : ℝ) * Real.log 2 ≤ Real.log n := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ)) h2L
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
      exact h
    have hL_le : (L : ℝ) ≤ 2 * Real.log n := by
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      nlinarith
    have hsqrt_le : (Nat.sqrt L : ℝ) ≤ 2 * Real.sqrt (Real.log n) := by
      have hsq : ((Nat.sqrt L : ℕ) : ℝ) ^ 2 ≤ L := by
        rw [sq]; exact_mod_cast Nat.sqrt_le L
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hsq2 : (Nat.sqrt L : ℝ) ^ 2 ≤ (2 * Real.sqrt (Real.log n)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlog_nn]; linarith
      nlinarith [Real.sqrt_nonneg (Real.log n), Nat.cast_nonneg (α := ℝ) (Nat.sqrt L)]
    have ht_le : (t : ℝ) ≤ 2 * Real.sqrt (Real.log n) + 1 := by
      dsimp only [t]; push_cast; linarith
    push_cast
    linarith
  have hQ_le_S : kuperbergQueries n ≤ kuperbergSteps n := by
    rw [kuperbergSteps]; split_ifs <;> omega
  have hS_real : (kuperbergSteps n : ℝ) ≤ (2 : ℝ) ^ (22 * Real.sqrt (Real.log n) + 34) := by
    calc (kuperbergSteps n : ℝ)
        ≤ ((2 ^ (11 * t + 23) : ℕ) : ℝ) := by exact_mod_cast hS_nat
      _ = (2 : ℝ) ^ ((11 * t + 23 : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (22 * Real.sqrt (Real.log n) + 34) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  exact ⟨le_trans (by exact_mod_cast hQ_le_S) hS_real, hS_real⟩

/-- **Kuperberg's Subexponential Quantum Hidden-Shift Theorem** (`main.tex:914-925`, proved
unconditionally under standard Lean axioms): for every `n ≥ 2` and injective functions
`f₀, f₁ : ZMod n → S` hiding `s`, `kuperbergSolver n f₀ f₁` recovers `s` with probability at least
`2 / 3`, using at most `2 ^ (22 * √(log n) + 34)` coherent oracle queries and total steps. -/
theorem kuperberg_hiddenShift {n : ℕ} (hn2 : 2 ≤ n)
    {S : Type*} [Fintype S] [DecidableEq S] {f₀ f₁ : ZMod n → S} {s : ZMod n}
    (H : HidesShift f₀ f₁ s) :
    (2 / 3 : ℝ) ≤ ((kuperbergSolver n f₀ f₁) s).toReal ∧
    (kuperbergQueries n : ℝ) ≤ (2 : ℝ) ^ (22 * Real.sqrt (Real.log n) + 34) ∧
    (kuperbergSteps n : ℝ) ≤ (2 : ℝ) ^ (22 * Real.sqrt (Real.log n) + 34) := by
  obtain ⟨hQ, hS⟩ := kuperberg_complexity_bound hn2
  refine ⟨?_, hQ, hS⟩
  set L := Nat.log 2 n
  set t := kuperbergFuel n
  set B := kuperbergBucket n
  set conf := kuperbergConf n
  set a := n.factorization 2
  set m := n / 2 ^ a
  have hm_pos : 0 < m := by
    have hmul := Nat.ordProj_mul_ordCompl_eq_self n 2
    by_contra h0; push Not at h0
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
    rw [show n / 2 ^ a = m from rfl, hm0, mul_zero] at hmul
    omega
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hm_odd : Odd m := by
    have hndvd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | hodd
    · exfalso; exact hndvd ⟨r, by omega⟩
    · exact hodd
  have hB_pos : 0 < B := by dsimp only [B, kuperbergBucket]; positivity
  have hB_even : 2 ∣ B := by
    dsimp only [B, kuperbergBucket]
    rw [pow_succ']
    exact dvd_mul_right 2 _
  have hnB : 2 ^ a * m < B ^ t := by
    rw [Nat.ordProj_mul_ordCompl_eq_self n 2]
    dsimp only [B, t, kuperbergBucket, kuperbergFuel]
    rw [← pow_mul]
    have hlt1 : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have hlt2 : L + 1 ≤ (Nat.sqrt L + 1) * (Nat.sqrt L + 1) := by
      have := Nat.lt_succ_sqrt L
      simp only [Nat.succ_eq_add_one] at this
      omega
    exact lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right two_pos hlt2)
  set e := ZMod.ringEquivCongr (Nat.ordProj_mul_ordCompl_eq_self n 2)
  have hH' : HidesShift (fun x => f₀ (e x)) (fun x => f₁ (e x)) (e.symm s) :=
    HidesShift.mk (H.injective_fst.comp e.injective) (H.injective_snd.comp e.injective) fun x => by
      rw [H.shift_eq, map_add, RingEquiv.apply_symm_apply]
  have heven := kuperbergEven_spec (conf := conf) hm_odd hB_pos hB_even a hnB hH'
  have hmap : kuperbergSolver n f₀ f₁ s =
      kuperbergEven m B t conf hm_odd a (fun x => f₀ (e x)) (fun x => f₁ (e x)) (e.symm s) := by
    rw [kuperbergSolver]
    split_ifs
    rw [PMF.map_apply, tsum_eq_single (e.symm s)]
    · dsimp only [e]; simp only [RingEquiv.apply_symm_apply, ↓reduceIte]; rfl
    · intro x hx
      split_ifs with h
      · exact absurd (by rw [h, RingEquiv.symm_apply_apply]) hx
      · rfl
  rw [hmap]
  -- Bound the failure probability `< 1 / 3` using `(L + 3)^2 ≤ 4 * exp(L + 1)`.
  have ha_le : (a : ℝ) ≤ L := by
    have hdvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
    exact_mod_cast Nat.le_log_of_pow_le one_lt_two (Nat.le_of_dvd (by omega) hdvd)
  have hLm_le : (Nat.log 2 m : ℝ) ≤ L := by
    exact_mod_cast Nat.log_mono_right (Nat.div_le_self n (2 ^ a))
  have ht_le : (t : ℝ) ≤ L + 1 := by
    have : Nat.sqrt L ≤ L := Nat.sqrt_le_self L
    dsimp only [t, kuperbergFuel]; exact_mod_cast (by omega : Nat.sqrt L + 1 ≤ L + 1)
  have hL_nn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hpoly : (a : ℝ) * (2 * (t : ℝ) + 1) + ((Nat.log 2 m + 3 : ℕ) : ℝ) * (2 * (t : ℝ) + 5) ≤
      4 * ((L : ℝ) + 4) ^ 2 := by
    push_cast; nlinarith
  have hexp_poly : ((L : ℝ) + 4) ^ 2 ≤ 16 * Real.exp ((L : ℝ) + 2) := by
    have h1 : (L : ℝ) / 2 + 2 ≤ 2 * Real.exp ((L : ℝ) / 2 + 1) := by
      have := Real.add_one_le_exp ((L : ℝ) / 2 + 1); linarith
    have hsq : ((L : ℝ) + 4) ^ 2 = 4 * ((L : ℝ) / 2 + 2) ^ 2 := by ring
    have hexp2 : (Real.exp ((L : ℝ) / 2 + 1)) ^ 2 = Real.exp ((L : ℝ) + 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]
    have hnn : 0 ≤ (L : ℝ) / 2 + 2 := by linarith
    nlinarith
  have hexp8 : (256 : ℝ) ≤ Real.exp 8 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
  have hfail_le :
      ((a : ℝ) * (2 * (t : ℝ) + 1) + ((Nat.log 2 m + 3 : ℕ) : ℝ) * (2 * (t : ℝ) + 5)) *
        Real.exp (-(conf : ℝ)) ≤ 1 / 3 := by
    have hconf_eq : -(conf : ℝ) = -((L : ℝ) + 2) - 8 := by
      dsimp only [conf, kuperbergConf]; push_cast; ring
    have hexp_split : Real.exp ((L : ℝ) + 2) * Real.exp (-(conf : ℝ)) = (Real.exp 8)⁻¹ := by
      rw [hconf_eq, ← Real.exp_add, show ((L : ℝ) + 2) + (-((L : ℝ) + 2) - 8) = -8 by ring,
        Real.exp_neg]
    calc ((a : ℝ) * (2 * (t : ℝ) + 1) + ((Nat.log 2 m + 3 : ℕ) : ℝ) * (2 * (t : ℝ) + 5)) *
          Real.exp (-(conf : ℝ))
        ≤ (4 * ((L : ℝ) + 4) ^ 2) * Real.exp (-(conf : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ ≤ (4 * (16 * Real.exp ((L : ℝ) + 2))) * Real.exp (-(conf : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 64 * (Real.exp ((L : ℝ) + 2) * Real.exp (-(conf : ℝ))) := by ring
      _ = 64 * (Real.exp 8)⁻¹ := by rw [hexp_split]
      _ ≤ 64 * (256 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left
            (inv_anti₀ (by norm_num) hexp8) (by norm_num)
      _ ≤ 1 / 3 := by norm_num
  linarith

/-! ### Theorem `thm:sdlp-comp` (`main.tex:921-935`): Reduction from SDLP to Hidden Shift -/

section SdlpQuantum

variable {G : Type*} [Group G] [Finite G]

/-- First hidden-shift oracle `f(z) = z ⊛ y` for SDLP instance `y ∈ 𝒳_{g, φ}` (`main.tex:926`).
-/
noncomputable def sdlpHiddenShiftF (g : G) (φ : MulAut G) (y : CycleElem g φ)
    (z : ZMod (period g φ)) : CycleElem g φ :=
  z +ᵥ y

/-- Second hidden-shift oracle `g(z) = z ⊛ s_{g, φ}(1)` (`main.tex:926`). -/
noncomputable def sdlpHiddenShiftG (g : G) (φ : MulAut G)
    (z : ZMod (period g φ)) : CycleElem g φ :=
  z +ᵥ cycleOf g φ 1

/-- **SDLP-to-Abelian-Hidden-Shift reduction** (`main.tex:925-934`, correcting the L932 typo):
for every `x ∈ ℤ`, `sdlpHiddenShiftF g φ (cycleOf g φ x)` and `sdlpHiddenShiftG g φ` are injective
and hide the shift `((x - 1 : ℤ) : ZMod (period g φ))`. -/
theorem sdlp_hides_shift (g : G) (φ : MulAut G) (x : ℤ) :
    HidesShift (sdlpHiddenShiftF g φ (cycleOf g φ x)) (sdlpHiddenShiftG g φ)
      ((x - 1 : ℤ) : ZMod (period g φ)) := by
  refine HidesShift.mk ?_ ?_ ?_
  · intro z₁ z₂ h
    exact zmodAction_free g φ h
  · intro z₁ z₂ h
    exact zmodAction_free g φ h
  · intro z
    dsimp only [sdlpHiddenShiftF, sdlpHiddenShiftG]
    have hx : cycleOf g φ x = ((x - 1 : ℤ) : ZMod (period g φ)) +ᵥ cycleOf g φ 1 := by
      rw [vadd_eq_zmodAction, zmodAction_intCast_cycleOf, sub_add_cancel]
    rw [hx, ← add_vadd]

/-- Quantum SDLP solver obtained by running `kuperbergSolver` on `(sdlpHiddenShiftF,
sdlpHiddenShiftG)` and adding `1 (mod period g φ)`. -/
noncomputable def sdlpQuantumSolver [DecidableEq G] (g : G) (φ : MulAut G) (y : CycleElem g φ) :
    PMF (ZMod (period g φ)) :=
  (kuperbergSolver (period g φ) (sdlpHiddenShiftF g φ y) (sdlpHiddenShiftG g φ)).map (· + 1)

/-- **Theorem `thm:sdlp-comp`** (`main.tex:921-935`, proved unconditionally under standard Lean
axioms): for ANY finite group `G`, any `(g, φ) ∈ G × Aut(G)` with period `n = period g φ`, and any
`x : ℤ`, `sdlpQuantumSolver g φ (cycleOf g φ x)` recovers `(x : ZMod n)` with probability at least
`2 / 3`, using at most `2 ^ (22 * √(log n) + 34)` coherent oracle queries and total steps (and
hence recovers `x` itself whenever `0 ≤ x < n`). -/
theorem sdlp_quantum_subexponential [DecidableEq G] (g : G) (φ : MulAut G) (x : ℤ) :
    (2 / 3 : ℝ) ≤ ((sdlpQuantumSolver g φ (cycleOf g φ x)) (x : ZMod (period g φ))).toReal ∧
    (kuperbergQueries (period g φ) : ℝ) ≤
      (2 : ℝ) ^ (22 * Real.sqrt (Real.log (period g φ)) + 34) ∧
    (kuperbergSteps (period g φ) : ℝ) ≤
      (2 : ℝ) ^ (22 * Real.sqrt (Real.log (period g φ)) + 34) := by
  let n := period g φ
  have hn_pos : 0 < n := period_pos g φ
  by_cases hn2 : 2 ≤ n
  · have hH := sdlp_hides_shift g φ x
    obtain ⟨hprob, hQ, hS⟩ := kuperberg_hiddenShift hn2 hH
    have hmap : sdlpQuantumSolver g φ (cycleOf g φ x) (x : ZMod n) =
        kuperbergSolver n (sdlpHiddenShiftF g φ (cycleOf g φ x)) (sdlpHiddenShiftG g φ)
          ((x - 1 : ℤ) : ZMod n) := by
      dsimp only [sdlpQuantumSolver]
      rw [PMF.map_apply, tsum_eq_single ((x - 1 : ℤ) : ZMod n)]
      · push_cast; simp only [sub_add_cancel, ↓reduceIte]; rfl
      · intro h hh
        have hne : (x : ZMod n) ≠ h + 1 := fun heq => hh (by
          push_cast; linear_combination -heq)
        simp [hne]
    rw [hmap]
    exact ⟨hprob, hQ, hS⟩
  · have hn1 : period g φ = 1 := by omega
    have hsub : Subsingleton (ZMod (period g φ)) := by rw [hn1]; infer_instance
    have heq : sdlpQuantumSolver g φ (cycleOf g φ x) (x : ZMod (period g φ)) = 1 := by
      dsimp only [sdlpQuantumSolver]
      rw [kuperbergSolver]
      split_ifs
      · omega
      · have hmap_pure : ((PMF.pure (0 : ZMod (period g φ))).map (· + 1))
            (x : ZMod (period g φ)) = 1 := by
          rw [PMF.map_apply, tsum_eq_single (0 : ZMod (period g φ))]
          · simp [Subsingleton.elim (x : ZMod (period g φ)) (0 + 1)]
          · intro a ha; exact absurd (Subsingleton.elim a 0) ha
        exact hmap_pure
    rw [heq, ENNReal.toReal_one]
    have hQ0 : kuperbergQueries (period g φ) = 0 := by simp [kuperbergQueries, hn1]
    have hS1 : kuperbergSteps (period g φ) = 1 := by simp [kuperbergSteps, hn1]
    rw [hQ0, hS1, hn1]
    have hlog1 : Real.log (1 : ℕ) = 0 := by simp
    rw [hlog1, Real.sqrt_zero, mul_zero, zero_add]
    have h234 : (1 : ℝ) ≤ (2 : ℝ) ^ (34 : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (34 : ℕ) := by norm_num
      simpa [Real.rpow_natCast] using this
    push_cast
    exact ⟨by norm_num, by linarith, h234⟩

end SdlpQuantum

/-! ### Non-Vacuity Witness on `CandidateGroup 3` -/

/-- Concrete intended-domain non-vacuity witness for Theorem `thm:sdlp-comp` on the order-27
non-abelian candidate group `G_3`. -/
theorem nonVacuity_sdlp_quantum_candidateGroup_three :
    ∃ (g : CandidateGroup 3) (φ : MulAut (CandidateGroup 3)),
      g ≠ 1 ∧ φ ≠ 1 ∧ period g φ = 2 ∧
      ∀ x : ℤ,
        (2 / 3 : ℝ) ≤ ((sdlpQuantumSolver g φ (cycleOf g φ x)) (x : ZMod (period g φ))).toReal := by
  obtain ⟨g, φ, hg, hφ, hper⟩ :=
    CandidateGroup.exists_pair_period_eq_of_dvd_sub_one Nat.prime_three (by decide)
      (by decide : 2 ∣ 3 - 1) le_rfl
  exact ⟨g, φ, hg, hφ, hper, fun x => (sdlp_quantum_subexponential g φ x).1⟩

end Papers.arxiv_2304_12900
