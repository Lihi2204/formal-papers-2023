module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mindaugas Bloznelis, Dominykas Marma, and Rimantas Vaicekauskas, "Connectivity threshold for
superpositions of Bernoulli random graphs. II", arXiv:2311.09317,
https://arxiv.org/abs/2311.09317. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Cast

/-!
# Hypergeometric Cut Inequalities and Combinatorial Bounds

Hypergeometric cut-probability formulas, unconditional upper bounds on Bernoulli random-graph cut
probabilities across a bipartition, elementary binomial, falling-factorial, and logarithm
inequalities, and finite-forest vertex-incidence bounds used in the connectivity-threshold analysis
of superpositions of Bernoulli random graphs (`arXiv:2311.09317`).

## Main declarations

- **Hypergeometric cut probability formula**:
  - `Papers.arxiv_2311_09317.cutProbFormula` and
    `Papers.arxiv_2311_09317.cutProbFormula_def`
  - `Papers.arxiv_2311_09317.cutProbFormula_zero`,
    `Papers.arxiv_2311_09317.cutProbFormula_one`
  - `Papers.arxiv_2311_09317.cutProbFormula_nonneg`,
    `Papers.arxiv_2311_09317.cutProbFormula_le_one`
  - `Papers.arxiv_2311_09317.cutProbFormula_eq_integral_hypergeometricMeasure`
- **Cut probability upper bounds**:
  - `Papers.arxiv_2311_09317.cutProbFormula_le_one_sub_two_mul`
  - `Papers.arxiv_2311_09317.cutProbFormula_le_one_sub_mul_div`
  - `Papers.arxiv_2311_09317.cutProbFormula_le_one_sub_mul_degreeProb`
- **Binomial, falling-factorial, and logarithm inequalities**:
  - `Papers.arxiv_2311_09317.choose_le_pow_div_factorial`
  - `Papers.arxiv_2311_09317.choose_le_mul_exp_div_pow`
  - `Papers.arxiv_2311_09317.choose_le_exp_two_mul_add`
  - `Papers.arxiv_2311_09317.descFactorial_div_descFactorial_antitone`
  - `Papers.arxiv_2311_09317.descFactorial_div_descFactorial_le_pow_div_pow`
  - `Papers.arxiv_2311_09317.tendsto_descFactorial_div_pow`
  - `Papers.arxiv_2311_09317.sub_sq_le_log_one_add`
  - `Papers.arxiv_2311_09317.log_one_add_le`
- **Forest vertex-incidence and surjection-count bounds**:
  - `Papers.arxiv_2311_09317.incidentVerts`, `Papers.arxiv_2311_09317.incidentVerts_def`
  - `Papers.arxiv_2311_09317.mem_incidentVerts`, `Papers.arxiv_2311_09317.incidentVerts_empty`,
    `Papers.arxiv_2311_09317.incidentVerts_mono`
  - `Papers.arxiv_2311_09317.card_add_one_le_card_incidentVerts_of_isAcyclic`
  - `Papers.arxiv_2311_09317.card_surjective_fun_le_pow`

## Source correspondence

- `cutProbFormula` corresponds to the cut non-crossing probability `q_k(x, q)` for a Bernoulli
  random graph on a uniform `x`-subset of an `n`-element vertex set (`arXiv:2311.09317`).
- `cutProbFormula_le_one_sub_two_mul` and `cutProbFormula_le_one_sub_mul_degreeProb` formalize both
  inequalities of Lemma `\ref{Daumilo-lema}` (equations `\ref{2023-05-03}` and
  `\ref{2023-05-01+1}`), proved directly from hypergeometric identities.
- `cutProbFormula_le_one_sub_mul_div`, the binomial, falling-factorial, and logarithm bounds, and
  the forest vertex-incidence and surjection-count bounds formalize the auxiliary inequalities used
  in the intermediate-component and isolated-vertex estimates.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09317

open Filter MeasureTheory ProbabilityTheory
open scoped Nat Topology

/-! ## Falling-factorial, binomial, and logarithm inequalities -/

private lemma descFactorial_mul_le_mul_descFactorial {n x v₁ v₂ : ℕ}
    (hxn : x ≤ n) (hv : v₁ ≤ v₂) :
    x.descFactorial v₂ * n.descFactorial v₁ ≤ x.descFactorial v₁ * n.descFactorial v₂ := by
  induction v₂, hv using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc (x - k) * x.descFactorial k * n.descFactorial v₁
        = (x - k) * (x.descFactorial k * n.descFactorial v₁) := Nat.mul_assoc _ _ _
      _ ≤ (n - k) * (x.descFactorial v₁ * n.descFactorial k) :=
          Nat.mul_le_mul (Nat.sub_le_sub_right hxn k) ih
      _ = x.descFactorial v₁ * ((n - k) * n.descFactorial k) := by ring

/-- The falling-factorial ratio `x.descFactorial v / n.descFactorial v` is antitone in `v` for
`x ≤ n` and `v₁ ≤ n`. -/
theorem descFactorial_div_descFactorial_antitone {n x v₁ v₂ : ℕ}
    (hxn : x ≤ n) (hv : v₁ ≤ v₂) (hv₁ : v₁ ≤ n) :
    (x.descFactorial v₂ : ℝ) / (n.descFactorial v₂ : ℝ) ≤
      (x.descFactorial v₁ : ℝ) / (n.descFactorial v₁ : ℝ) := by
  by_cases hv₂ : v₂ ≤ n
  · have hpos₁ : (0 : ℝ) < (n.descFactorial v₁ : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hv₁
    have hpos₂ : (0 : ℝ) < (n.descFactorial v₂ : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hv₂
    rw [div_le_div_iff₀ hpos₂ hpos₁]
    exact_mod_cast descFactorial_mul_le_mul_descFactorial hxn hv
  · have hzero : n.descFactorial v₂ = 0 := Nat.descFactorial_of_lt (not_le.mp hv₂)
    rw [hzero, Nat.cast_zero, div_zero]
    have hpos₁ : (0 : ℝ) < (n.descFactorial v₁ : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hv₁
    exact div_nonneg (Nat.cast_nonneg _) hpos₁.le

private lemma descFactorial_mul_pow_le {n x r : ℕ} (hxn : x ≤ n) :
    x.descFactorial r * n ^ r ≤ x ^ r * n.descFactorial r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.pow_succ', Nat.pow_succ']
    have hstep : (x - k) * n ≤ x * (n - k) := by
      by_cases hkx : k ≤ x
      · have hkn : k ≤ n := le_trans hkx hxn
        zify [hkx, hkn]
        nlinarith
      · rw [Nat.sub_eq_zero_of_le (by omega), zero_mul]
        exact Nat.zero_le _
    calc (x - k) * x.descFactorial k * (n * n ^ k)
        = (x - k) * n * (x.descFactorial k * n ^ k) := by ring
      _ ≤ x * (n - k) * (x ^ k * n.descFactorial k) := Nat.mul_le_mul hstep ih
      _ = x * x ^ k * ((n - k) * n.descFactorial k) := by ring

/-- The falling-factorial ratio `x.descFactorial r / n.descFactorial r` is bounded above by
`(x / n) ^ r` for `x ≤ n`. -/
theorem descFactorial_div_descFactorial_le_pow_div_pow {n x r : ℕ} (hxn : x ≤ n) :
    (x.descFactorial r : ℝ) / (n.descFactorial r : ℝ) ≤ ((x : ℝ) / (n : ℝ)) ^ r := by
  cases r with
  | zero => simp
  | succ k =>
    by_cases hrn : k + 1 ≤ n
    · have hpos₁ : (0 : ℝ) < (n.descFactorial (k + 1) : ℝ) := by
        exact_mod_cast Nat.descFactorial_pos.mpr hrn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hpos₂ : (0 : ℝ) < (n : ℝ) ^ (k + 1) := pow_pos hnpos (k + 1)
      rw [div_pow, div_le_div_iff₀ hpos₁ hpos₂]
      exact_mod_cast descFactorial_mul_pow_le (r := k + 1) hxn
    · have hzero : n.descFactorial (k + 1) = 0 := Nat.descFactorial_of_lt (not_le.mp hrn)
      rw [hzero, Nat.cast_zero, div_zero]
      positivity

/-- For fixed `r`, the normalized falling factorial `n.descFactorial r / n ^ r` tends to `1` as
`n → ∞`. -/
theorem tendsto_descFactorial_div_pow (r : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial r : ℝ) / (n : ℝ) ^ r) atTop (𝓝 1) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hfactor : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
    have hprod : Tendsto
        (fun n : ℕ ↦ (1 - (k : ℝ) / (n : ℝ)) * ((n.descFactorial k : ℝ) / (n : ℝ) ^ k))
        atTop (𝓝 1) := by
      simpa using hfactor.mul ih
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hkn : k ≤ n := by omega
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkn, pow_succ']
    field_simp [hn0]

/-- Standard upper bound `n.choose k ≤ n ^ k / k!`. -/
theorem choose_le_pow_div_factorial (n k : ℕ) :
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) :=
  Nat.choose_le_pow_div k n

/-- Upper bound `m.choose r ≤ (m * e / r) ^ r` for `1 ≤ r`. -/
theorem choose_le_mul_exp_div_pow (m r : ℕ) (hr : 1 ≤ r) :
    (m.choose r : ℝ) ≤ ((m : ℝ) * Real.exp 1 / (r : ℝ)) ^ r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrne : (r : ℝ) ≠ 0 := hrpos.ne'
  have htaylor : (r : ℝ) ^ r / (r ! : ℝ) ≤ (Real.exp 1) ^ r := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (x := (r : ℝ)) (Nat.cast_nonneg r) r
  calc (m.choose r : ℝ)
      ≤ (m : ℝ) ^ r / (r ! : ℝ) := choose_le_pow_div_factorial m r
    _ = ((m : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) ^ r / (r ! : ℝ)) := by
        rw [div_pow]
        field_simp [hrne]
    _ ≤ ((m : ℝ) / (r : ℝ)) ^ r * (Real.exp 1) ^ r := by
        gcongr
    _ = ((m : ℝ) * Real.exp 1 / (r : ℝ)) ^ r := by
        rw [← mul_pow, div_mul_eq_mul_div]

/-- Exponential binomial upper bound `n.choose k ≤ exp (2 * k + (1 - β) * k * log n)` whenever
`1 ≤ n`, `1 ≤ k`, and `n ^ β ≤ k`. -/
theorem choose_le_exp_two_mul_add {n k : ℕ} {β : ℝ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hβk : (n : ℝ) ^ β ≤ (k : ℝ)) :
    (n.choose k : ℝ) ≤ Real.exp (2 * (k : ℝ) + (1 - β) * (k : ℝ) * Real.log (n : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ β := Real.rpow_pos_of_pos hnpos β
  have hdiv : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) ^ (1 - β) := by
    calc (n : ℝ) / (k : ℝ)
        ≤ (n : ℝ) / (n : ℝ) ^ β := div_le_div_of_nonneg_left hnpos.le hrpow_pos hβk
      _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ β := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 - β) := (Real.rpow_sub hnpos 1 β).symm
  have hmul : (n : ℝ) * Real.exp 1 / (k : ℝ) ≤ Real.exp (1 + (1 - β) * Real.log (n : ℝ)) := by
    calc (n : ℝ) * Real.exp 1 / (k : ℝ)
        = (n : ℝ) / (k : ℝ) * Real.exp 1 := by ring
      _ ≤ (n : ℝ) ^ (1 - β) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right hdiv (Real.exp_pos 1).le
      _ = Real.exp ((1 - β) * Real.log (n : ℝ)) * Real.exp 1 := by
          rw [Real.rpow_def_of_pos hnpos, mul_comm (Real.log (n : ℝ)) (1 - β)]
      _ = Real.exp (1 + (1 - β) * Real.log (n : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
  calc (n.choose k : ℝ)
      ≤ ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := choose_le_mul_exp_div_pow n k hk1
    _ ≤ (Real.exp (1 + (1 - β) * Real.log (n : ℝ))) ^ k :=
        pow_le_pow_left₀ (by positivity) hmul k
    _ = Real.exp ((k : ℝ) + (1 - β) * (k : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ Real.exp (2 * (k : ℝ) + (1 - β) * (k : ℝ) * Real.log (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith

/-- Quadratic lower bound `t - t ^ 2 ≤ log (1 + t)` for `-(1 / 2) ≤ t`. -/
theorem sub_sq_le_log_one_add {t : ℝ} (ht : -(1 / 2 : ℝ) ≤ t) :
    t - t ^ 2 ≤ Real.log (1 + t) := by
  rcases le_total 0 t with ht0 | ht0
  · have h1t : (0 : ℝ) < 1 + t := by linarith
    have hlog := Real.one_sub_inv_le_log_of_pos h1t
    have hrat : t - t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
      have hpow : (0 : ℝ) ≤ t ^ 3 := pow_nonneg ht0 3
      have hmul : (t - t ^ 2) * (1 + t) ≤ t := by nlinarith
      have hdiv : t - t ^ 2 ≤ t / (1 + t) := (le_div_iff₀ h1t).mpr hmul
      have heq : t / (1 + t) = 1 - (1 + t)⁻¹ := by
        field_simp [h1t.ne']
        ring
      linarith
    exact hrat.trans hlog
  · let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2)
    have hderiv : ∀ x : ℝ, -(1 / 2 : ℝ) ≤ x →
        HasDerivAt f (x * (1 + 2 * x) / (1 + x)) x := by
      intro x hx
      have h1x : 1 + x ≠ 0 := by linarith
      have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
        simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).log h1x
      have hpoly : HasDerivAt (fun y : ℝ ↦ y - y ^ 2) (1 - 2 * x) x := by
        have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        exact (hasDerivAt_id x).sub hsq
      have hsub := hlog.sub hpoly
      have heq : 1 / (1 + x) - (1 - 2 * x) = x * (1 + 2 * x) / (1 + x) := by
        field_simp [h1x]
        ring
      rwa [heq] at hsub
    have hcont : ContinuousOn f (Set.Icc (-(1 / 2 : ℝ)) 0) :=
      fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (-(1 / 2 : ℝ)) 0)) := by
      intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x hx.1.le).differentiableAt.differentiableWithinAt
    have hnonpos : ∀ x ∈ interior (Set.Icc (-(1 / 2 : ℝ)) 0), deriv f x ≤ 0 := by
      intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x hx.1.le).deriv]
      have h1x : (0 : ℝ) < 1 + x := by linarith [hx.1]
      have hnum : x * (1 + 2 * x) ≤ 0 := by nlinarith [hx.1, hx.2]
      exact div_nonpos_of_nonpos_of_nonneg hnum h1x.le
    have hanti : AntitoneOn f (Set.Icc (-(1 / 2 : ℝ)) 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont hdiff hnonpos
    have hft : f 0 ≤ f t := hanti ⟨ht, ht0⟩ ⟨by norm_num, le_rfl⟩ ht0
    have hf0 : f 0 = 0 := by simp [f]
    have : 0 ≤ Real.log (1 + t) - (t - t ^ 2) := by simpa [f, hf0] using hft
    linarith

/-- Standard tangent upper bound `log (1 + t) ≤ t` for `-1 < t`. -/
theorem log_one_add_le {t : ℝ} (ht : -1 < t) : Real.log (1 + t) ≤ t := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + t by linarith)
  linarith

/-! ## Hypergeometric cut probability formula and upper bounds -/

/-- Exact probability that a Bernoulli random graph with edge probability `q` on a uniformly random
`x`-element subset of an `n`-element vertex set has no edges crossing a fixed cut of size `k`. -/
noncomputable def cutProbFormula (n k x : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (x + 1),
    ((k.choose j * (n - k).choose (x - j) : ℕ) : ℝ) / (n.choose x : ℝ) *
      (1 - q) ^ (j * (x - j))

/-- Unfolding identity for `cutProbFormula`. -/
theorem cutProbFormula_def (n k x : ℕ) (q : ℝ) :
    cutProbFormula n k x q =
      ∑ j ∈ Finset.range (x + 1),
        ((k.choose j * (n - k).choose (x - j) : ℕ) : ℝ) / (n.choose x : ℝ) *
          (1 - q) ^ (j * (x - j)) := by
  rfl

/-- An empty community (`x = 0`) never has a crossing edge, so `cutProbFormula n k 0 q = 1`. -/
@[simp]
theorem cutProbFormula_zero (n k : ℕ) (q : ℝ) :
    cutProbFormula n k 0 q = 1 := by
  simp [cutProbFormula_def]

/-- A singleton community (`x = 1`) never has a crossing edge when `1 ≤ n` and `k ≤ n`. -/
@[simp]
theorem cutProbFormula_one {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (q : ℝ) :
    cutProbFormula n k 1 q = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [cutProbFormula_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.sub_self,
    Nat.one_mul, mul_zero, pow_zero, mul_one]
  rw [Nat.cast_sub hk]
  field_simp [hn0]
  ring

private lemma sum_choose_mul_choose_eq {n k : ℕ} (hk : k ≤ n) (x : ℕ) :
    ∑ j ∈ Finset.range (x + 1), k.choose j * (n - k).choose (x - j) = n.choose x := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ k.choose i * (n - k).choose j) x,
    ← Nat.add_choose_eq, Nat.add_sub_of_le hk]

private lemma sum_hypergeom_weights_eq_one {n k x : ℕ} (hk : k ≤ n) (hx : x ≤ n) :
    ∑ j ∈ Finset.range (x + 1),
      ((k.choose j * (n - k).choose (x - j) : ℕ) : ℝ) / (n.choose x : ℝ) = 1 := by
  rw [← Finset.sum_div]
  have hsum :
      (∑ j ∈ Finset.range (x + 1), ((k.choose j * (n - k).choose (x - j) : ℕ) : ℝ)) =
        (n.choose x : ℝ) := by
    exact_mod_cast sum_choose_mul_choose_eq hk x
  rw [hsum]
  exact div_self (by exact_mod_cast Nat.choose_ne_zero hx)

/-- `cutProbFormula n k x q` is nonnegative whenever `q ≤ 1`. -/
theorem cutProbFormula_nonneg (n k x : ℕ) {q : ℝ} (hq : q ≤ 1) :
    0 ≤ cutProbFormula n k x q := by
  rw [cutProbFormula_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq
  positivity

/-- `cutProbFormula n k x q` is at most `1` for valid hypergeometric parameters `k ≤ n`, `x ≤ n`
and `q ∈ [0, 1]`. -/
theorem cutProbFormula_le_one {n k x : ℕ} (hk : k ≤ n) (hx : x ≤ n) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    cutProbFormula n k x q ≤ 1 := by
  calc cutProbFormula n k x q
      = ∑ j ∈ Finset.range (x + 1),
          ((k.choose j * (n - k).choose (x - j) : ℕ) : ℝ) / (n.choose x : ℝ) *
            (1 - q) ^ (j * (x - j)) := cutProbFormula_def n k x q
    _ ≤ ∑ j ∈ Finset.range (x + 1),
          ((k.choose j * (n - k).choose (x - j) : ℕ) : ℝ) / (n.choose x : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpow : (1 - q) ^ (j * (x - j)) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hw : (0 : ℝ) ≤ ((k.choose j * (n - k).choose (x - j) : ℕ) : ℝ) / (n.choose x : ℝ) := by
          positivity
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hw
    _ = 1 := sum_hypergeom_weights_eq_one hk hx

/-- `cutProbFormula n k x q` equals the expectation of `(1 - q) ^ (j * (x - j))` under the
hypergeometric law `TauCeti.Probability.hypergeometricMeasure n k x` whenever `k ≤ n`. -/
theorem cutProbFormula_eq_integral_hypergeometricMeasure {n k x : ℕ} (hk : k ≤ n) (q : ℝ) :
    cutProbFormula n k x q =
      ∫ j, (1 - q) ^ (j * (x - j)) ∂(TauCeti.Probability.hypergeometricMeasure n k x) := by
  rw [TauCeti.Probability.integral_hypergeometricMeasure _ hk, cutProbFormula_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjx : j ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [TauCeti.Probability.hypergeometricWeight_of_le hjx, smul_eq_mul,
    ENNReal.toReal_div, ENNReal.toReal_mul]
  norm_cast

private lemma choose_div_choose_eq_descFactorial_div (a n r : ℕ) :
    (a.choose r : ℝ) / (n.choose r : ℝ) = (a.descFactorial r : ℝ) / (n.descFactorial r : ℝ) := by
  have hfac : (r ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [Nat.descFactorial_eq_factorial_mul_choose a r,
    Nat.descFactorial_eq_factorial_mul_choose n r, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ hfac]

private lemma choose_div_choose_le_two {a n x : ℕ} (han : a ≤ n) (hx2 : 2 ≤ x) (hxn : x ≤ n) :
    (a.choose x : ℝ) / (n.choose x : ℝ) ≤
      (a : ℝ) * ((a : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [choose_div_choose_eq_descFactorial_div a n x]
  calc (a.descFactorial x : ℝ) / (n.descFactorial x : ℝ)
      ≤ (a.descFactorial 2 : ℝ) / (n.descFactorial 2 : ℝ) :=
        descFactorial_div_descFactorial_antitone han hx2 (by omega)
    _ = (a : ℝ) * ((a : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
        rw [Nat.cast_descFactorial_two, Nat.cast_descFactorial_two]

private lemma cutProbFormula_le_one_sub_mul_of_exponent_bound {n k x m : ℕ}
    (hk : k ≤ n) (hx2 : 2 ≤ x) (hxn : x ≤ n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hm : ∀ j, 1 ≤ j → j < x → m ≤ j * (x - j)) :
    cutProbFormula n k x q ≤
      1 - (1 - ((n - k).choose x : ℝ) / (n.choose x : ℝ) - (k.choose x : ℝ) / (n.choose x : ℝ)) *
        (1 - (1 - q) ^ m) := by
  let w : ℕ → ℝ := fun j ↦
    ((k.choose j * (n - k).choose (x - j) : ℕ) : ℝ) / (n.choose x : ℝ)
  have hsum_w : ∑ j ∈ Finset.range (x + 1), w j = 1 := sum_hypergeom_weights_eq_one hk hxn
  have h1q0 : 0 ≤ 1 - q := by linarith
  have h1q1 : 1 - q ≤ 1 := by linarith
  let p : ℝ := 1 - (1 - q) ^ m
  have hpt : ∀ j ∈ Finset.range (x + 1),
      w j * (1 - q) ^ (j * (x - j)) ≤
        w j * (1 - q) ^ m + if j = 0 ∨ j = x then w j * p else 0 := by
    intro j hj
    have hjx : j ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hw0 : 0 ≤ w j := by positivity
    by_cases hbd : j = 0 ∨ j = x
    · rw [ite_eq_left hbd]
      rcases hbd with rfl | rfl
      · simp [p]; ring_nf; exact le_rfl
      · simp [p]; ring_nf; exact le_rfl
    · rw [ite_eq_right hbd, add_zero]
      have hj1 : 1 ≤ j := by omega
      have hjlt : j < x := by omega
      have hpow : (1 - q) ^ (j * (x - j)) ≤ (1 - q) ^ m :=
        pow_le_pow_of_le_one h1q0 h1q1 (hm j hj1 hjlt)
      exact mul_le_mul_of_nonneg_left hpow hw0
  have hsum_le : cutProbFormula n k x q ≤
      (∑ j ∈ Finset.range (x + 1), w j * (1 - q) ^ m) +
        ∑ j ∈ Finset.range (x + 1), if j = 0 ∨ j = x then w j * p else 0 := by
    rw [cutProbFormula_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  have hfirst : ∑ j ∈ Finset.range (x + 1), w j * (1 - q) ^ m = (1 - q) ^ m := by
    rw [← Finset.sum_mul, hsum_w, one_mul]
  have hsecond : (∑ j ∈ Finset.range (x + 1), if j = 0 ∨ j = x then w j * p else 0) =
      (w 0 + w x) * p := by
    have hfilter : (Finset.range (x + 1)).filter (fun j ↦ j = 0 ∨ j = x) = {0, x} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [← Finset.sum_filter, hfilter, Finset.sum_pair (by omega), add_mul]
  have hw0 : w 0 = ((n - k).choose x : ℝ) / (n.choose x : ℝ) := by
    simp [w]
  have hwx : w x = (k.choose x : ℝ) / (n.choose x : ℝ) := by
    simp [w]
  calc cutProbFormula n k x q
      ≤ (1 - q) ^ m + (w 0 + w x) * p := by linarith [hsum_le, hfirst, hsecond]
    _ = 1 - (1 - ((n - k).choose x : ℝ) / (n.choose x : ℝ) - (k.choose x : ℝ) / (n.choose x : ℝ)) *
          (1 - (1 - q) ^ m) := by
        rw [hw0, hwx]
        dsimp [p]
        ring

/-- Linear cut-probability upper bound: for `k ≤ n`, `2 ≤ x ≤ n`, and `q ∈ [0, 1]`,
`cutProbFormula n k x q ≤ 1 - 2 * (k * (n - k) / (n * (n - 1))) * q`. -/
theorem cutProbFormula_le_one_sub_two_mul {n k x : ℕ} (hk : k ≤ n) (hx2 : 2 ≤ x) (hxn : x ≤ n)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    cutProbFormula n k x q ≤ 1 - 2 * ((k * (n - k) : ℝ) / (n * (n - 1) : ℝ)) * q := by
  have hbase := cutProbFormula_le_one_sub_mul_of_exponent_bound (m := 1) hk hx2 hxn hq0 hq1
    (fun j hj1 hjx ↦ by
      have : 1 ≤ x - j := by omega
      exact Nat.mul_pos hj1 this)
  have h1q : 1 - (1 - q) ^ 1 = q := by ring
  rw [h1q] at hbase
  have hw0 : ((n - k).choose x : ℝ) / (n.choose x : ℝ) ≤
      ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    simpa [Nat.cast_sub hk] using choose_div_choose_le_two (Nat.sub_le n k) hx2 hxn
  have hwx : (k.choose x : ℝ) / (n.choose x : ℝ) ≤
      (k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) :=
    choose_div_choose_le_two hk hx2 hxn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have halg : 2 * (((k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) * ((n : ℝ) - 1))) =
      1 - ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) -
        (k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    field_simp [hn0, hnm1]
    ring
  have hcoeff : 2 * (((k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) * ((n : ℝ) - 1))) ≤
      1 - ((n - k).choose x : ℝ) / (n.choose x : ℝ) - (k.choose x : ℝ) / (n.choose x : ℝ) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff hq0
  linarith

/-- Simplified linear cut-probability bound `cutProbFormula n k x q ≤ 1 - (k / n) * q` for
`2 * k ≤ n`, `2 ≤ x ≤ n`, and `q ∈ [0, 1]`. -/
theorem cutProbFormula_le_one_sub_mul_div {n k x : ℕ} (hk2 : 2 * k ≤ n) (hx2 : 2 ≤ x)
    (hxn : x ≤ n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    cutProbFormula n k x q ≤ 1 - ((k : ℝ) / (n : ℝ)) * q := by
  have hk : k ≤ n := by omega
  have htwo := cutProbFormula_le_one_sub_two_mul hk hx2 hxn hq0 hq1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hk2R : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hden : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hnpos hnm1
  have hfrac : (k : ℝ) / (n : ℝ) ≤
      2 * (((k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [mul_div_assoc', div_le_div_iff₀ hnpos hden]
    have hkn : (0 : ℝ) ≤ (k : ℝ) * (n : ℝ) := mul_nonneg (Nat.cast_nonneg k) hnpos.le
    have hdiff : (n : ℝ) - 1 ≤ 2 * ((n : ℝ) - (k : ℝ)) := by linarith
    have hmul' := mul_le_mul_of_nonneg_left hdiff hkn
    linarith
  have hmul := mul_le_mul_of_nonneg_right hfrac hq0
  linarith

/-- Degree-probability cut upper bound: for `1 ≤ k`, `2 * k ≤ n`, `2 ≤ x ≤ n`, and `q ∈ [0, 1]`,
`cutProbFormula n k x q ≤ 1 - ((k / n) * x - R₁ - R₂) * (1 - (1 - q) ^ (x - 1))`, where
`R₁ = (k / (n - k)) ^ 2` and `R₂ = exp (-(k / n) * x) - 1 + (k / n) * x`. -/
theorem cutProbFormula_le_one_sub_mul_degreeProb {n k x : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n)
    (hx2 : 2 ≤ x) (hxn : x ≤ n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    cutProbFormula n k x q ≤
      1 - ((k : ℝ) / (n : ℝ) * (x : ℝ) - ((k : ℝ) / ((n : ℝ) - (k : ℝ))) ^ 2 -
        (Real.exp (-((k : ℝ) / (n : ℝ)) * (x : ℝ)) - 1 + ((k : ℝ) / (n : ℝ)) * (x : ℝ))) *
        (1 - (1 - q) ^ (x - 1)) := by
  have hk : k ≤ n := by omega
  have hbase := cutProbFormula_le_one_sub_mul_of_exponent_bound (m := x - 1) hk hx2 hxn hq0 hq1
    (fun j hj1 hjx ↦ by
      have ha : 1 ≤ j := hj1
      have hb : 1 ≤ x - j := by omega
      have hprod : (j - 1) * (x - j - 1) + (x - 1) = j * (x - j) := by
        zify [ha, hb, show 1 ≤ x by omega, hjx.le]
        ring
      omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hw0 : ((n - k).choose x : ℝ) / (n.choose x : ℝ) ≤
      Real.exp (-((k : ℝ) / (n : ℝ)) * (x : ℝ)) := by
    have h1 : ((n - k).choose x : ℝ) / (n.choose x : ℝ) ≤
        (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ x := by
      rw [choose_div_choose_eq_descFactorial_div]
      exact descFactorial_div_descFactorial_le_pow_div_pow (Nat.sub_le n k)
    have h2 : (((n - k : ℕ) : ℝ) / (n : ℝ)) = 1 - (k : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hk]
      field_simp [hnpos.ne']
    have h3 : (1 - (k : ℝ) / (n : ℝ)) ^ x ≤ Real.exp (-((k : ℝ) / (n : ℝ)) * (x : ℝ)) := by
      have hle : 1 - (k : ℝ) / (n : ℝ) ≤ Real.exp (-((k : ℝ) / (n : ℝ))) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-((k : ℝ) / (n : ℝ)))
      have hnonneg : (0 : ℝ) ≤ 1 - (k : ℝ) / (n : ℝ) := by
        rw [← h2]
        positivity
      calc (1 - (k : ℝ) / (n : ℝ)) ^ x
          ≤ (Real.exp (-((k : ℝ) / (n : ℝ)))) ^ x := pow_le_pow_left₀ hnonneg hle x
        _ = Real.exp (-((k : ℝ) / (n : ℝ)) * (x : ℝ)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
    rw [h2] at h1
    exact h1.trans h3
  have hwx : (k.choose x : ℝ) / (n.choose x : ℝ) ≤ ((k : ℝ) / ((n : ℝ) - (k : ℝ))) ^ 2 := by
    have h2 := choose_div_choose_le_two hk hx2 hxn
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk2R : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by linarith
    have hden1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hnpos hnm1
    have hden2 : (0 : ℝ) < ((n : ℝ) - (k : ℝ)) ^ 2 := sq_pos_of_pos hnk
    have hstep : (k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) ≤
        ((k : ℝ) / ((n : ℝ) - (k : ℝ))) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hden1 hden2]
      have hsq : ((n : ℝ) - (k : ℝ)) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hksub : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hknonneg : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      calc (k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ)) ^ 2
          ≤ (k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hsq hknonneg
        _ ≤ (k : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hksub hden1.le
    exact h2.trans hstep
  have hh_nonneg : (0 : ℝ) ≤ 1 - (1 - q) ^ (x - 1) :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have hcoeff :
      (k : ℝ) / (n : ℝ) * (x : ℝ) - ((k : ℝ) / ((n : ℝ) - (k : ℝ))) ^ 2 -
        (Real.exp (-((k : ℝ) / (n : ℝ)) * (x : ℝ)) - 1 + ((k : ℝ) / (n : ℝ)) * (x : ℝ)) ≤
      1 - ((n - k).choose x : ℝ) / (n.choose x : ℝ) - (k.choose x : ℝ) / (n.choose x : ℝ) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff hh_nonneg
  linarith

/-! ## Combinatorial tree and edge-coloring helpers -/

/-- The finite set of vertices incident to at least one edge in `E`. -/
def incidentVerts {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun v ↦ ∃ e ∈ E, v ∈ e)

/-- Unfolding identity for `incidentVerts`. -/
theorem incidentVerts_def {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) :
    incidentVerts E = Finset.univ.filter (fun v ↦ ∃ e ∈ E, v ∈ e) := by
  rfl

/-- Membership characterization for `incidentVerts`. -/
@[simp]
theorem mem_incidentVerts {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {v : V} :
    v ∈ incidentVerts E ↔ ∃ e ∈ E, v ∈ e := by
  simp [incidentVerts_def]

/-- The empty edge set has no incident vertices. -/
@[simp]
theorem incidentVerts_empty {V : Type*} [Fintype V] [DecidableEq V] :
    incidentVerts (∅ : Finset (Sym2 V)) = ∅ := by
  ext v
  simp

/-- Monotonicity of `incidentVerts` under inclusion of edge sets. -/
theorem incidentVerts_mono {V : Type*} [Fintype V] [DecidableEq V]
    {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) :
    incidentVerts E₁ ⊆ incidentVerts E₂ := by
  intro v hv
  rw [mem_incidentVerts] at hv ⊢
  obtain ⟨e, he, hve⟩ := hv
  exact ⟨e, h he, hve⟩

/-- Any nonempty edge subset `E` of a finite acyclic graph `T` spans at least `E.card + 1`
incident vertices. -/
theorem card_add_one_le_card_incidentVerts_of_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {E : Finset (Sym2 V)}
    (hE : E ⊆ T.edgeFinset) (hne : E.Nonempty) :
    E.card + 1 ≤ (incidentVerts E).card := by
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hHT : H ≤ T := by
    rw [SimpleGraph.fromEdgeSet_le]
    intro e he
    exact T.mem_edgeFinset.mp (hE he.1)
  let S : Set V := (incidentVerts E : Set V)
  let HS : SimpleGraph S := H.induce S
  have hHS_acyc : HS.IsAcyclic := (hT.anti hHT).induce S
  have hS_ne : Nonempty S := by
    obtain ⟨e, he⟩ := hne
    refine Sym2.ind (fun u w he' ↦ ?_) e he
    exact ⟨⟨u, mem_incidentVerts.mpr ⟨s(u, w), he', Sym2.mem_mk_left u w⟩⟩⟩
  have hbound : HS.edgeSet.ncard + 1 ≤ Nat.card S :=
    hHS_acyc.ncard_edgeSet_add_one_le_card
  have hcardS : Nat.card S = (incidentVerts E).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have himg : Sym2.map Subtype.val '' HS.edgeSet = (E : Set (Sym2 V)) := by
    ext e
    constructor
    · rintro ⟨e', he', heq⟩
      rw [← heq]
      induction e' using Sym2.ind with
      | _ u' w' =>
        rw [Sym2.map_mk]
        simp only [HS, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
          H, SimpleGraph.fromEdgeSet_adj] at he'
        exact he'.1
    · induction e using Sym2.ind with
      | _ u w =>
        intro he
        have heT : s(u, w) ∈ T.edgeSet := T.mem_edgeFinset.mp (hE he)
        have huw : u ≠ w := T.ne_of_adj heT
        have hu : u ∈ S := mem_incidentVerts.mpr ⟨s(u, w), he, Sym2.mem_mk_left u w⟩
        have hw : w ∈ S := mem_incidentVerts.mpr ⟨s(u, w), he, Sym2.mem_mk_right u w⟩
        refine ⟨s(⟨u, hu⟩, ⟨w, hw⟩), ?_, Sym2.map_mk _ _ _⟩
        simp only [HS, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
          H, SimpleGraph.fromEdgeSet_adj]
        exact ⟨he, huw⟩
  have hcardE : E.card = HS.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset E, ← himg,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  omega

/-- The number of surjective maps from a finite type `α` onto `Fin r` is at most
`r ^ Fintype.card α`. -/
theorem card_surjective_fun_le_pow {α : Type*} [Fintype α] [DecidableEq α] (r : ℕ) :
    (Finset.univ.filter (fun f : α → Fin r ↦ Function.Surjective f)).card ≤
      r ^ Fintype.card α := by
  calc (Finset.univ.filter (fun f : α → Fin r ↦ Function.Surjective f)).card
      ≤ (Finset.univ : Finset (α → Fin r)).card := Finset.card_filter_le _ _
    _ = r ^ Fintype.card α := by simp

end Papers.arxiv_2311_09317

end
