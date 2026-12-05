module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slawomir Klimek, Matt McBride, Kaoru Sakai,
   "Implementations of Derivations on the Quantum Annulus", arXiv:2301.08655v1,
   https://arxiv.org/abs/2301.08655v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08655.CompactInverse

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Non-Vacuity

Formalizes the constructive counterexamples for all source discrepancies and the
standing-hypothesis joint non-vacuity witness for *Implementations of Derivations on the Quantum
Annulus* (`arXiv:2301.08655`):

* `Papers.«arxiv-2301.08655».erratum_lem1_item2_counterexample`: `q_n(0) = 1 > 2 * 0 * choose 2n 0`
  at `n = 1, l = 0`.
* `Papers.«arxiv-2301.08655».erratum_lem1_item3_counterexample`: `q_2(1) / q_2(2) = 9` exceeds
  both `choose 4 4 = 1` and `choose 4 2 = 6`.
* `Papers.«arxiv-2301.08655».erratum_parametrices_L413_counterexample` and
  `Papers.«arxiv-2301.08655».erratum_parametrices_L413_modeQOp_not_mem`: `Q_0(Pi.single 0 1)`
  decays exponentially as `l → -∞`, so it is neither eventually constant nor in `dom(D_0)`.
* `Papers.«arxiv-2301.08655».erratum_compact_inverse_pos_counterexample` and
  `Papers.«arxiv-2301.08655».erratum_compact_inverse_pos_hsNorm_counterexample`: divergence of
  `‖Q_n‖_HS` for `(b, a, γ) = (1/100, 101/100, 102/100)` where the factor-1 condition holds.
* `Papers.«arxiv-2301.08655».erratum_compact_inverse_neg_counterexample` and
  `Papers.«arxiv-2301.08655».erratum_compact_inverse_neg_hsNorm_counterexample`: divergence of
  `‖Q_{-m-1}‖_HS` for `(b, a, γ) = (10, 11, 111/10)` where the `n ≥ 0` factor-2 condition holds.
* `Papers.«arxiv-2301.08655».repaired_compact_inverse_nonvacuous`: joint non-vacuity witness
  `(b, a, γ) = (1, 3, 5)` for the repaired Theorem `\label{compact_inverse}`.
* `Papers.«arxiv-2301.08655».erratum_remark_L678_counterexample`: unboundedness of a compactly
  supported bounded perturbation of `β` when `a > b` (`(b, a, γ) = (1, 3, 5)`).

## Source correspondence

* `Implem_Der_Annulus.tex`:
  * Section 3.5 (line 413): `erratum_parametrices_L413_counterexample`,
    `erratum_parametrices_L413_modeQOp_not_mem`.
  * Section 4.1 (`\label{lem1}`, lines 470–492): `erratum_lem1_item2_counterexample`,
    `erratum_lem1_item3_counterexample`.
  * Section 4.1 (`\label{compact_inverse}`, lines 507–537):
    `erratum_compact_inverse_pos_counterexample`,
    `erratum_compact_inverse_pos_hsNorm_counterexample`,
    `erratum_compact_inverse_neg_counterexample`,
    `erratum_compact_inverse_neg_hsNorm_counterexample`, `repaired_compact_inverse_nonvacuous`.
  * Section 4.1 (Remark, lines 678–680): `erratum_remark_L678_counterexample`.
-/

public section

open Filter Finset Real Topology
open scoped BigOperators

namespace Papers.arxiv_2301_08655

section CombinatorialAndModeCounterexamples

/-- Counterexample showing the missing constant at `l = 0` in the `qProd` binomial upper bound. -/
theorem erratum_lem1_item2_counterexample :
    ∃ n l : ℕ, l ≤ n ∧ ¬ (qProd n l ≤ (2 * (l : ℝ)) * (Nat.choose (2 * n) (2 * l) : ℝ)) :=
  ⟨1, 0, by omega, by simp⟩

/-- Counterexample showing that `qProd n j / qProd n l` exceeds both `choose (2 * n) (2 * l)`
and `choose (2 * l) (2 * j)` at `(n, l, j) = (2, 2, 1)`. -/
theorem erratum_lem1_item3_counterexample :
    ∃ n l j : ℕ, j ≤ l ∧ l ≤ n ∧
      ¬ (qProd n j / qProd n l ≤ (Nat.choose (2 * n) (2 * l) : ℝ)) ∧
      ¬ (qProd n j / qProd n l ≤ (Nat.choose (2 * l) (2 * j) : ℝ)) := by
  refine ⟨2, 2, 1, by omega, by omega, ?_, ?_⟩
  · have hq : qProd 2 1 / qProd 2 2 = 9 := by
      rw [qProd_self, div_one, qProd_eq_odd_prod (by omega), prod_range_one, prod_range_one]
      norm_num
    rw [hq]; norm_num [Nat.choose]
  · have hq : qProd 2 1 / qProd 2 2 = 9 := by
      rw [qProd_self, div_one, qProd_eq_odd_prod (by omega), prod_range_one, prod_range_one]
      norm_num
    rw [hq]; norm_num [Nat.choose]

private theorem not_isEventuallyConst_modeQSeq_delta :
    ¬ IsEventuallyConst
      (modeQSeq betaStdC (expMu 5) 0 fun j : ℤ ↦ if j = 0 then (1 : ℂ) else 0) := by
  intro hconst
  have hval : ∀ l : ℤ, l ≤ 0 →
      modeQSeq betaStdC (expMu 5) 0 (fun j : ℤ ↦ if j = 0 then (1 : ℂ) else 0) l =
        2 * (Real.exp ((5 / 2) * (l : ℝ)) : ℂ) := by
    intro l hl
    rw [modeQSeq_apply, tsum_eq_single 0 fun j hj ↦ by simp [hj]]
    simp only [ite_true, mul_one, modeQKernel_of_nonneg betaStdC (expMu 5) le_rfl hl,
      add_zero, Ico_self, prod_empty, zero_add]
    rw [show Ico (0 : ℤ) 1 = {0} from by ext k; simp only [mem_Ico, mem_singleton]; omega,
      prod_singleton, betaStdC_apply, betaStd_apply, expMu_div]
    push_cast; norm_num
  obtain ⟨l₀, _, cneg, _, hneg⟩ := (isEventuallyConst_def _).mp hconst
  have h1 := hneg (-(l₀ : ℤ)) (by omega)
  have h2 := hneg (-(l₀ : ℤ) - 1) (by omega)
  have heq := h1.trans h2.symm
  rw [hval (-(l₀ : ℤ)) (by omega), hval (-(l₀ : ℤ) - 1) (by omega)] at heq
  have hre : Real.exp ((5 / 2) * ((-(l₀ : ℤ) : ℤ) : ℝ)) =
      Real.exp ((5 / 2) * ((-(l₀ : ℤ) - 1 : ℤ) : ℝ)) :=
    Complex.ofReal_injective (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) heq)
  have hinj := Real.exp_strictMono.injective hre
  push_cast at hinj; linarith

/-- Counterexample showing that `modeQSeq betaStdC (expMu 5) 0` does not map `c₀₀(ℤ)` into
`c₀₀⁺⁺(ℤ)`: for `g = Pi.single 0 1`, `(Q_0 g)(l) = 2 * exp((5/2) * l)` for `l ≤ 0`. -/
theorem erratum_parametrices_L413_counterexample :
    ∃ g : ℤ → ℂ, IsEventuallyZero g ∧ ¬ IsEventuallyConst (modeQSeq betaStdC (expMu 5) 0 g) := by
  let g : ℤ → ℂ := fun j ↦ if j = 0 then 1 else 0
  refine ⟨g, (isEventuallyZero_def g).mpr ⟨1, fun l hl ↦ ?_⟩, not_isEventuallyConst_modeQSeq_delta⟩
  dsimp [g]
  exact ite_eq_right_iff.mpr fun h ↦ by subst h; norm_num at hl

/-- Operator-domain form of `erratum_parametrices_L413_counterexample`: for `(b, a, γ) = (1, 3, 5)`,
`modeQOp 3 1 5 ... 0 (single 0 1)` does not lie in `(modeD ... 0).domain`. -/
theorem erratum_parametrices_L413_modeQOp_not_mem :
    modeQOp 3 1 5 (by norm_num) (by norm_num) (by norm_num) 0
        (WeightedSeqSpace.single (expWeight 1) (expWeight_pos 1) 0 1) ∉
      (modeD (expWeight 3) (expWeight 1) (isSummablePosWeight_expWeight (by norm_num))
        (isSummablePosWeight_expWeight (by norm_num)) betaStdC (alphaExp 5)
        isConvergentSeq_betaStdC_diff (alphaCondition_exp (by norm_num) 5) 0).domain := by
  intro hmem
  rw [mem_modeD_domain_iff] at hmem
  apply not_isEventuallyConst_modeQSeq_delta
  simpa only [modeQOp_apply, WeightedSeqSpace.single_apply] using hmem

end CombinatorialAndModeCounterexamples

section CompactInverseCounterexamples

private noncomputable def oddProd (K : ℕ) : ℝ :=
  ∏ k ∈ range K, (2 * (k : ℝ) + 1)

private theorem oddProd_pos (K : ℕ) : 0 < oddProd K :=
  prod_pos fun _ _ ↦ by positivity

private theorem oddProd_mul_fac (K : ℕ) :
    oddProd K * 2 ^ K * (K.factorial : ℝ) = ((2 * K).factorial : ℝ) := by
  induction K with
  | zero => simp [oddProd]
  | succ k ih =>
    rw [oddProd, prod_range_succ, show ∏ r ∈ range k, (2 * (r : ℝ) + 1) = oddProd k from rfl,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ (2 * k + 1),
      Nat.factorial_succ (2 * k), Nat.factorial_succ k, pow_succ]
    push_cast
    calc (oddProd k * (2 * (k : ℝ) + 1)) * (2 ^ k * 2) * (((k : ℝ) + 1) * (k.factorial : ℝ))
        = (oddProd k * 2 ^ k * (k.factorial : ℝ)) *
            ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) := by ring
      _ = ((2 * k).factorial : ℝ) * ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) := by rw [ih]
      _ = _ := by ring

private theorem oddProd_four_div (m : ℕ) :
    oddProd (4 * m) / (oddProd (2 * m) * oddProd m ^ 2) =
      ((8 * m).choose (4 * m) : ℝ) / ((2 * m).choose m : ℝ) := by
  have h4 := oddProd_mul_fac (4 * m)
  have h2 := oddProd_mul_fac (2 * m)
  have h1 := oddProd_mul_fac m
  rw [show 2 * (4 * m) = 8 * m by omega] at h4
  rw [show 2 * (2 * m) = 4 * m by omega] at h2
  have hc8 : ((8 * m).choose (4 * m) : ℝ) * ((4 * m).factorial : ℝ) * ((4 * m).factorial : ℝ) =
      ((8 * m).factorial : ℝ) := by
    exact_mod_cast (by simpa [show 8 * m - 4 * m = 4 * m by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : 4 * m ≤ 8 * m))
  have hc2 : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) * (m.factorial : ℝ) =
      ((2 * m).factorial : ℝ) := by
    exact_mod_cast (by simpa [show 2 * m - m = m by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m))
  have h4' : oddProd (4 * m) * 2 ^ (4 * m) =
      ((8 * m).choose (4 * m) : ℝ) * ((4 * m).factorial : ℝ) :=
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (h4.trans hc8.symm)
  have h1' : oddProd m * 2 ^ m = ((2 * m).choose m : ℝ) * (m.factorial : ℝ) :=
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (h1.trans hc2.symm)
  have hpow : (2 : ℝ) ^ (4 * m) = 2 ^ (2 * m) * 2 ^ m * 2 ^ m := by
    rw [← pow_add, ← pow_add, show 2 * m + m + m = 4 * m by omega]
  have hmul : oddProd (4 * m) * ((2 * m).choose m : ℝ) * 2 ^ (4 * m) =
      ((8 * m).choose (4 * m) : ℝ) * (oddProd (2 * m) * oddProd m ^ 2) * 2 ^ (4 * m) := by
    calc oddProd (4 * m) * ((2 * m).choose m : ℝ) * 2 ^ (4 * m)
        = (oddProd (4 * m) * 2 ^ (4 * m)) * ((2 * m).choose m : ℝ) := by ring
      _ = ((8 * m).choose (4 * m) : ℝ) * ((4 * m).factorial : ℝ) * ((2 * m).choose m : ℝ) := by
          rw [h4']
      _ = ((8 * m).choose (4 * m) : ℝ) *
            (oddProd (2 * m) * 2 ^ (2 * m) * (oddProd m * 2 ^ m * (m.factorial : ℝ))) *
            ((2 * m).choose m : ℝ) := by rw [← h2, ← h1]
      _ = ((8 * m).choose (4 * m) : ℝ) * oddProd (2 * m) * oddProd m *
            (((2 * m).choose m : ℝ) * (m.factorial : ℝ)) * (2 ^ (2 * m) * 2 ^ m) := by ring
      _ = ((8 * m).choose (4 * m) : ℝ) * oddProd (2 * m) * oddProd m *
            (oddProd m * 2 ^ m) * (2 ^ (2 * m) * 2 ^ m) := by rw [h1']
      _ = ((8 * m).choose (4 * m) : ℝ) * (oddProd (2 * m) * oddProd m ^ 2) * 2 ^ (4 * m) := by
          rw [hpow]; ring
  rw [div_eq_div_iff (mul_pos (oddProd_pos _) (sq_pos_of_pos (oddProd_pos _))).ne'
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')]
  exact mul_right_cancel₀ (pow_ne_zero (4 * m) two_ne_zero) hmul

private theorem prod_neg_four_div_neg_one (m : ℕ) :
    (∏ r ∈ range (2 * m), (-(4 * (m : ℝ)) + (r : ℝ) + 1 / 2) ^ 2 /
        (-(m : ℝ) + (r : ℝ) + 1 / 2) ^ 2) =
      (((8 * m).choose (4 * m) : ℝ) / ((2 * m).choose m : ℝ)) ^ 2 := by
  rw [prod_div_distrib]
  have hnum_half : ∏ r ∈ range (2 * m), (-(4 * (m : ℝ)) + (r : ℝ) + 1 / 2) ^ 2 =
      (1 / 4 : ℝ) ^ (2 * m) * (oddProd (4 * m) / oddProd (2 * m)) ^ 2 := by
    have hrefl : ∏ r ∈ range (2 * m), (-(4 * (m : ℝ)) + (r : ℝ) + 1 / 2) ^ 2 =
        ∏ r ∈ range (2 * m), (1 / 4 : ℝ) * (2 * ((2 * m + r : ℕ) : ℝ) + 1) ^ 2 := by
      rw [show (∏ r ∈ range (2 * m), (-(4 * (m : ℝ)) + (r : ℝ) + 1 / 2) ^ 2) =
          ∏ r ∈ range (2 * m), (4 * (m : ℝ) - (r : ℝ) - 1 / 2) ^ 2 from
        prod_congr rfl fun _ _ ↦ by ring,
        ← prod_range_reflect (fun r : ℕ ↦ (4 * (m : ℝ) - (r : ℝ) - 1 / 2) ^ 2) (2 * m)]
      refine prod_congr rfl fun r hr ↦ ?_
      have hr' := mem_range.mp hr
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      push_cast; ring
    rw [hrefl, prod_mul_distrib, prod_const, card_range, prod_pow]
    congr 2
    have hsplit : oddProd (4 * m) =
        oddProd (2 * m) * ∏ r ∈ range (2 * m), (2 * ((2 * m + r : ℕ) : ℝ) + 1) := by
      simpa [oddProd, show 4 * m = 2 * m + 2 * m by omega] using
        prod_range_add (fun k : ℕ ↦ (2 * (k : ℝ) + 1)) (2 * m) (2 * m)
    rw [hsplit, mul_div_cancel_left₀ _ (oddProd_pos _).ne']
  have hden_half : ∏ r ∈ range (2 * m), (-(m : ℝ) + (r : ℝ) + 1 / 2) ^ 2 =
      (1 / 4 : ℝ) ^ (2 * m) * (oddProd m ^ 2) ^ 2 := by
    have hsplit : ∏ r ∈ range (2 * m), (-(m : ℝ) + (r : ℝ) + 1 / 2) ^ 2 =
        (∏ r ∈ range m, (-(m : ℝ) + (r : ℝ) + 1 / 2) ^ 2) *
          ∏ r ∈ range m, (-(m : ℝ) + ((m + r : ℕ) : ℝ) + 1 / 2) ^ 2 := by
      simpa [show 2 * m = m + m by omega] using
        prod_range_add (fun r : ℕ ↦ (-(m : ℝ) + (r : ℝ) + 1 / 2) ^ 2) m m
    have hleft : ∏ r ∈ range m, (-(m : ℝ) + (r : ℝ) + 1 / 2) ^ 2 =
        (1 / 4 : ℝ) ^ m * oddProd m ^ 2 := by
      rw [show (∏ r ∈ range m, (-(m : ℝ) + (r : ℝ) + 1 / 2) ^ 2) =
          ∏ r ∈ range m, ((m : ℝ) - (r : ℝ) - 1 / 2) ^ 2 from
        prod_congr rfl fun _ _ ↦ by ring,
        ← prod_range_reflect (fun r : ℕ ↦ ((m : ℝ) - (r : ℝ) - 1 / 2) ^ 2) m]
      rw [show (∏ r ∈ range m, ((m : ℝ) - ((m - 1 - r : ℕ) : ℝ) - 1 / 2) ^ 2) =
          ∏ r ∈ range m, (1 / 4 : ℝ) * (2 * (r : ℝ) + 1) ^ 2 from
        prod_congr rfl fun r hr ↦ by
          have hr' := mem_range.mp hr
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring]
      rw [prod_mul_distrib, prod_const, card_range, prod_pow]; rfl
    have hright : ∏ r ∈ range m, (-(m : ℝ) + ((m + r : ℕ) : ℝ) + 1 / 2) ^ 2 =
        (1 / 4 : ℝ) ^ m * oddProd m ^ 2 := by
      rw [show (∏ r ∈ range m, (-(m : ℝ) + ((m + r : ℕ) : ℝ) + 1 / 2) ^ 2) =
          ∏ r ∈ range m, (1 / 4 : ℝ) * (2 * (r : ℝ) + 1) ^ 2 from
        prod_congr rfl fun _ _ ↦ by push_cast; ring]
      rw [prod_mul_distrib, prod_const, card_range, prod_pow]; rfl
    rw [hsplit, hleft, hright]
    calc ((1 / 4 : ℝ) ^ m * oddProd m ^ 2) * ((1 / 4 : ℝ) ^ m * oddProd m ^ 2)
        = ((1 / 4 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) * (oddProd m ^ 2) ^ 2 := by ring
      _ = (1 / 4 : ℝ) ^ (2 * m) * (oddProd m ^ 2) ^ 2 := by
        rw [← pow_add, show m + m = 2 * m by omega]
  rw [hnum_half, hden_half, mul_div_mul_left _ _ (pow_ne_zero (2 * m) (by norm_num)),
    ← div_pow, div_div, oddProd_four_div]

private theorem tendsto_pow_div_poly_atTop {R : ℝ} (hR : 1 < R) :
    Tendsto (fun m : ℕ ↦ R ^ m / (81 * ((m + 1 : ℕ) : ℝ) ^ 4)) atTop atTop := by
  have hinv_norm : ‖R⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hR
  have hzero : Tendsto (fun m : ℕ ↦ 81 * ((m + 1 : ℕ) : ℝ) ^ 4 * R⁻¹ ^ m) atTop (𝓝 0) := by
    have h1 := ((summable_pow_mul_geometric_of_norm_lt_one 4 hinv_norm).tendsto_atTop_zero.comp
      (tendsto_add_atTop_nat 1)).const_mul (81 * R)
    rw [mul_zero] at h1
    refine h1.congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    calc 81 * R * (((m + 1 : ℕ) : ℝ) ^ 4 * R⁻¹ ^ (m + 1))
        = 81 * ((m + 1 : ℕ) : ℝ) ^ 4 * (R * (R⁻¹ * R⁻¹ ^ m)) := by rw [pow_succ']; ring
      _ = 81 * ((m + 1 : ℕ) : ℝ) ^ 4 * R⁻¹ ^ m := by
          rw [← mul_assoc R, mul_inv_cancel₀ (zero_lt_one.trans hR).ne', one_mul]
  rw [tendsto_atTop_atTop]
  intro B
  have hε : 0 < (max B 1)⁻¹ := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hzero.eventually (gt_mem_nhds hε))
  refine ⟨M, fun m hm ↦ ?_⟩
  have hlt := hM m hm
  have hpos : 0 < 81 * ((m + 1 : ℕ) : ℝ) ^ 4 := by positivity
  have hpow : 0 < R ^ m := pow_pos (zero_lt_one.trans hR) m
  have hB : B ≤ max B 1 := le_max_left B 1
  rw [inv_pow] at hlt
  have hdiv : (81 * ((m + 1 : ℕ) : ℝ) ^ 4) / R ^ m < (max B 1)⁻¹ := by
    simpa [div_eq_mul_inv] using hlt
  have hrec : max B 1 < R ^ m / (81 * ((m + 1 : ℕ) : ℝ) ^ 4) := by
    rw [lt_div_iff₀ hpos]
    rw [div_lt_iff₀ hpow] at hdiv
    calc max B 1 * (81 * ((m + 1 : ℕ) : ℝ) ^ 4)
        < max B 1 * ((max B 1)⁻¹ * R ^ m) := mul_lt_mul_of_pos_left hdiv (by positivity)
      _ = R ^ m := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact hB.trans hrec.le

private theorem tendsto_qKernelPosEntry_sq_atTop {a₀ b₀ γ : ℝ}
    (hγab : -8 ≤ -3 * γ - 4 * a₀ + b₀) :
    Tendsto (fun m : ℕ ↦
      qKernelPosEntry a₀ b₀ γ (2 * m) (-(4 * (m : ℤ))) (-(m : ℤ)) ^ 2) atTop atTop := by
  let R : ℝ := 4096 * (367 / 1000 : ℝ) ^ 8
  have hR1 : 1 < R := by dsimp [R]; norm_num
  refine tendsto_atTop_mono (fun m ↦ ?_) (tendsto_pow_div_poly_atTop hR1)
  rw [qKernelPosEntry_sq a₀ b₀ γ (2 * m) (by omega)]
  push_cast
  rw [prod_neg_four_div_neg_one]
  rw [abs_neg, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hbin_lb : (4 : ℝ) ^ (4 * m) / (8 * (m : ℝ) + 1) ≤ ((8 * m).choose (4 * m) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hnat : 4 ^ (4 * m) ≤ (8 * m).choose (4 * m) * (8 * m + 1) := by
      have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (4 * m)
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (4 * m) = 8 * m by omega] at h
      exact h.trans_eq (Nat.mul_comm _ _)
    exact_mod_cast hnat
  have hbin_ub : ((2 * m).choose m : ℝ) ≤ (4 : ℝ) ^ m := by
    exact_mod_cast Nat.centralBinom_le_four_pow m
  have hratio : (4 : ℝ) ^ (3 * m) / (8 * (m : ℝ) + 1) ≤
      ((8 * m).choose (4 * m) : ℝ) / ((2 * m).choose m : ℝ) := by
    calc (4 : ℝ) ^ (3 * m) / (8 * (m : ℝ) + 1)
        = ((4 : ℝ) ^ (4 * m) / (8 * (m : ℝ) + 1)) / (4 : ℝ) ^ m := by
          rw [div_div, mul_comm (8 * (m : ℝ) + 1), ← div_div,
            show (4 : ℝ) ^ (4 * m) = (4 : ℝ) ^ (3 * m) * (4 : ℝ) ^ m by
              rw [← pow_add, show 3 * m + m = 4 * m by omega],
            mul_div_cancel_right₀ _ (by positivity)]
      _ ≤ ((8 * m).choose (4 * m) : ℝ) / ((2 * m).choose m : ℝ) :=
          div_le_div₀ (by positivity) hbin_lb (by exact_mod_cast Nat.choose_pos (by omega))
            hbin_ub
  have hsq_lb : (4096 : ℝ) ^ m / (8 * (m : ℝ) + 1) ^ 2 ≤
      (((8 * m).choose (4 * m) : ℝ) / ((2 * m).choose m : ℝ)) ^ 2 := by
    have h4096 : ((4 : ℝ) ^ (3 * m)) ^ 2 = (4096 : ℝ) ^ m := by
      rw [← pow_mul, show 3 * m * 2 = 6 * m by omega, pow_mul]; norm_num
    rw [← h4096, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hratio 2
  have hexp_lb : ((367 / 1000 : ℝ) ^ 8) ^ m ≤
      Real.exp (-γ * (-(m : ℝ) - -(4 * (m : ℝ))) - a₀ * (4 * (m : ℝ)) + b₀ * (m : ℝ)) := by
    have hexp_gt : (367 / 1000 : ℝ) ≤ Real.exp (-1) :=
      (by norm_num : (367 / 1000 : ℝ) ≤ 0.36787944116).trans Real.exp_neg_one_gt_d9.le
    calc ((367 / 1000 : ℝ) ^ 8) ^ m = (367 / 1000 : ℝ) ^ (8 * m) := by rw [← pow_mul]
      _ ≤ Real.exp (-1) ^ (8 * m) := pow_le_pow_left₀ (by norm_num) hexp_gt _
      _ = Real.exp (-8 * (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (-γ * (-(m : ℝ) - -(4 * (m : ℝ))) - a₀ * (4 * (m : ℝ)) + b₀ * (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [show -γ * (-(m : ℝ) - -(4 * (m : ℝ))) - a₀ * (4 * (m : ℝ)) + b₀ * (m : ℝ) =
              (-3 * γ - 4 * a₀ + b₀) * (m : ℝ) by ring]
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hden_ub : (8 * (m : ℝ) + 1) ^ 2 * (-(m : ℝ) + 2 * (m : ℝ) + 1 / 2) ^ 2 ≤
      81 * ((m : ℝ) + 1) ^ 4 := by
    have h1 : 8 * (m : ℝ) + 1 ≤ 9 * ((m : ℝ) + 1) := by linarith
    have h2 : -(m : ℝ) + 2 * (m : ℝ) + 1 / 2 ≤ (m : ℝ) + 1 := by linarith
    have hsq1 : (8 * (m : ℝ) + 1) ^ 2 ≤ (9 * ((m : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hsq2 : (-(m : ℝ) + 2 * (m : ℝ) + 1 / 2) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) h2 2
    calc (8 * (m : ℝ) + 1) ^ 2 * (-(m : ℝ) + 2 * (m : ℝ) + 1 / 2) ^ 2
        ≤ (9 * ((m : ℝ) + 1)) ^ 2 * ((m : ℝ) + 1) ^ 2 :=
          mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
      _ = 81 * ((m : ℝ) + 1) ^ 4 := by ring
  have hsq_pos : 0 < (-(m : ℝ) + 2 * (m : ℝ) + 1 / 2) ^ 2 :=
    sq_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  calc R ^ m / (81 * ((m : ℝ) + 1) ^ 4)
      = ((4096 : ℝ) ^ m * ((367 / 1000 : ℝ) ^ 8) ^ m) / (81 * ((m : ℝ) + 1) ^ 4) := by
        dsimp [R]; rw [mul_pow]
    _ ≤ ((4096 : ℝ) ^ m * ((367 / 1000 : ℝ) ^ 8) ^ m) /
          ((8 * (m : ℝ) + 1) ^ 2 * (-(m : ℝ) + 2 * (m : ℝ) + 1 / 2) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (by positivity) hsq_pos) hden_ub
    _ = ((4096 : ℝ) ^ m / (8 * (m : ℝ) + 1) ^ 2) *
          (((367 / 1000 : ℝ) ^ 8) ^ m / (-(m : ℝ) + 2 * (m : ℝ) + 1 / 2) ^ 2) :=
        (div_mul_div_comm _ _ _ _).symm
    _ ≤ (((8 * m).choose (4 * m) : ℝ) / ((2 * m).choose m : ℝ)) ^ 2 *
          (Real.exp (-γ * (-(m : ℝ) - -(4 * (m : ℝ))) - a₀ * (4 * (m : ℝ)) + b₀ * (m : ℝ)) /
            (-(m : ℝ) + 2 * (m : ℝ) + 1 / 2) ^ 2) :=
        mul_le_mul hsq_lb (div_le_div_of_nonneg_right hexp_lb hsq_pos.le)
          (by positivity) (by positivity)

private theorem exp_neg_half_lt : Real.exp (-1 / 2) < 61 / 100 := by
  have hsq : Real.exp (-1 / 2) ^ 2 = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  nlinarith [Real.exp_pos (-1 / 2), Real.exp_neg_one_lt_d9]

private theorem not_tendsto_zero_of_atTop_le {u S : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (hle : ∀ m : ℕ, u m ≤ S m) :
    ¬ Tendsto S atTop (𝓝 0) := by
  intro h0
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hu.eventually_gt_atTop 1)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds zero_lt_one))
  let m := max M₁ M₂
  have h1 := hM₁ m (le_max_left M₁ M₂)
  have h2 := hM₂ m (le_max_right M₁ M₂)
  linarith [hle m]

private theorem exp_pos_counterexample_cond :
    Real.exp (-((101 / 100 : ℝ) - 1 / 100) / 2) +
      Real.exp (-((102 / 100 : ℝ) + 101 / 100) / 2) < 1 := by
  have h1 : Real.exp (-((101 / 100 : ℝ) - 1 / 100) / 2) < 61 / 100 := by
    rw [show -((101 / 100 : ℝ) - 1 / 100) / 2 = -1 / 2 by norm_num]
    exact exp_neg_half_lt
  have h2 : Real.exp (-((102 / 100 : ℝ) + 101 / 100) / 2) < 37 / 100 :=
    (Real.exp_lt_exp.mpr (by norm_num)).trans (Real.exp_neg_one_lt_d9.trans (by norm_num))
  linarith

private theorem not_tendsto_pos_counterexample :
    ¬ Tendsto (fun n : ℕ ↦
        ∑' p : ℤ × ℤ, qKernelPosEntry (101 / 100) (1 / 100) (102 / 100) n p.1 p.2 ^ 2)
      atTop (𝓝 0) := by
  intro hT
  have hT2 : Tendsto (fun m : ℕ ↦ ∑' p : ℤ × ℤ,
      qKernelPosEntry (101 / 100) (1 / 100) (102 / 100) (2 * m) p.1 p.2 ^ 2) atTop (𝓝 0) :=
    hT.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hm ↦ by omega⟩)
  exact not_tendsto_zero_of_atTop_le
    (tendsto_qKernelPosEntry_sq_atTop (a₀ := 101 / 100) (b₀ := 1 / 100) (γ := 102 / 100)
      (by norm_num))
    (fun m ↦ (summable_qKernelPosEntry_sq (a₀ := 101 / 100) (b₀ := 1 / 100) (γ := 102 / 100)
      (by norm_num) (by norm_num) (by norm_num) (2 * m)).le_tsum
        (-(4 * (m : ℤ)), -(m : ℤ)) fun _ _ ↦ sq_nonneg _) hT2

/-- Counterexample showing that `exp(-(a - b)/2) + exp(-(γ + a)/2) < 1` (without the factor `2`)
is insufficient for `‖Q_n‖_{HS} → 0` as `n → +∞`. -/
theorem erratum_compact_inverse_pos_counterexample :
    ∃ a b γ : ℝ, 0 < b ∧ b < a ∧ a < γ ∧
      Real.exp (-(a - b) / 2) + Real.exp (-(γ + a) / 2) < 1 ∧
      ¬ Tendsto (fun n : ℕ ↦ ∑' p : ℤ × ℤ, qKernelPosEntry a b γ n p.1 p.2 ^ 2)
        atTop (𝓝 0) :=
  ⟨101 / 100, 1 / 100, 102 / 100, by norm_num, by norm_num, by norm_num,
    exp_pos_counterexample_cond, not_tendsto_pos_counterexample⟩

/-- Hilbert–Schmidt norm form of `erratum_compact_inverse_pos_counterexample`. -/
theorem erratum_compact_inverse_pos_hsNorm_counterexample :
    ∃ (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b),
      Real.exp (-(a - b) / 2) + Real.exp (-(γ + a) / 2) < 1 ∧
      ¬ Tendsto (fun n : ℕ ↦ (qKernelOp a b γ hγ hab hb (n : ℤ)).hilbertSchmidtNorm)
        atTop (𝓝 0) := by
  refine ⟨101 / 100, 1 / 100, 102 / 100, by norm_num, by norm_num, by norm_num,
    exp_pos_counterexample_cond, fun hT ↦ ?_⟩
  apply not_tendsto_pos_counterexample
  have hsq : Tendsto
      (fun n : ℕ ↦ (qKernelOp (101 / 100) (1 / 100) (102 / 100) (by norm_num) (by norm_num)
        (by norm_num) (n : ℤ)).hilbertSchmidtNorm ^ 2) atTop (𝓝 0) := by
    simpa using hT.pow 2
  refine hsq.congr fun n ↦ ?_
  have hs := summable_qKernelPosEntry_sq (a₀ := 101 / 100) (b₀ := 1 / 100) (γ := 102 / 100)
    (by norm_num) (by norm_num) (by norm_num) n
  simpa [hilbertSchmidtNorm_qKernelOp_sq, qKernelEntry_natCast] using
    (Summable.tsum_comm hs).trans hs.tsum_prod.symm

private theorem exp_neg_counterexample_cond :
    Real.exp (-((11 : ℝ) - 10) / 2) + 2 * Real.exp (-((111 / 10 : ℝ) + 11) / 2) < 1 := by
  have h1 : Real.exp (-((11 : ℝ) - 10) / 2) < 61 / 100 := by
    rw [show -((11 : ℝ) - 10) / 2 = -1 / 2 by norm_num]
    exact exp_neg_half_lt
  have h2 : Real.exp (-((111 / 10 : ℝ) + 11) / 2) < 14 / 100 := by
    have hlt : Real.exp (-((111 / 10 : ℝ) + 11) / 2) < Real.exp (-2) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hpow : Real.exp (-2 : ℝ) = Real.exp (-1) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    nlinarith [Real.exp_pos (-1 : ℝ), Real.exp_neg_one_lt_d9]
  linarith

private theorem not_tendsto_neg_counterexample :
    ¬ Tendsto (fun m : ℕ ↦
        ∑' p : ℤ × ℤ, qKernelEntry 11 10 (111 / 10) (-(m : ℤ) - 1) p.1 p.2 ^ 2)
      atTop (𝓝 0) := by
  intro hT
  have hT2 : Tendsto (fun m : ℕ ↦ ∑' p : ℤ × ℤ,
      qKernelEntry 11 10 (111 / 10) (-((2 * m : ℕ) : ℤ) - 1) p.1 p.2 ^ 2) atTop (𝓝 0) :=
    hT.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun _ hm ↦ by omega⟩)
  refine not_tendsto_zero_of_atTop_le
    (tendsto_qKernelPosEntry_sq_atTop (a₀ := -10) (b₀ := -11) (γ := 111 / 10)
      (by norm_num)) (fun m ↦ ?_) hT2
  rw [← qKernelEntry_neg_sq 11 10 (111 / 10) (2 * m) (m : ℤ) (4 * (m : ℤ))]
  exact (summable_qKernelEntry_sq (a := 11) (b := 10) (γ := 111 / 10)
    (by norm_num) (by norm_num) (by norm_num) (-((2 * m : ℕ) : ℤ) - 1)).le_tsum
      ((m : ℤ), 4 * (m : ℤ)) fun _ _ ↦ sq_nonneg _

/-- Counterexample showing that the `n ≥ 0` convergence condition
`exp(-(a - b)/2) + 2 * exp(-(γ + a)/2) < 1` is insufficient for `‖Q_{-m-1}‖_{HS} → 0`
as `m → +∞` (which requires `exp(-(a - b)/2) + 2 * exp(-(γ - b)/2) < 1`). -/
theorem erratum_compact_inverse_neg_counterexample :
    ∃ a b γ : ℝ, 0 < b ∧ b < a ∧ a < γ ∧
      Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1 ∧
      ¬ Tendsto (fun m : ℕ ↦ ∑' p : ℤ × ℤ, qKernelEntry a b γ (-(m : ℤ) - 1) p.1 p.2 ^ 2)
        atTop (𝓝 0) :=
  ⟨11, 10, 111 / 10, by norm_num, by norm_num, by norm_num,
    exp_neg_counterexample_cond, not_tendsto_neg_counterexample⟩

/-- Hilbert–Schmidt norm form of `erratum_compact_inverse_neg_counterexample`. -/
theorem erratum_compact_inverse_neg_hsNorm_counterexample :
    ∃ (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b),
      Real.exp (-(a - b) / 2) + 2 * Real.exp (-(γ + a) / 2) < 1 ∧
      ¬ Tendsto (fun m : ℕ ↦
        (qKernelOp a b γ hγ hab hb (-(m : ℤ) - 1)).hilbertSchmidtNorm) atTop (𝓝 0) := by
  refine ⟨11, 10, 111 / 10, by norm_num, by norm_num, by norm_num,
    exp_neg_counterexample_cond, fun hT ↦ ?_⟩
  apply not_tendsto_neg_counterexample
  have hsq : Tendsto
      (fun m : ℕ ↦ (qKernelOp 11 10 (111 / 10) (by norm_num) (by norm_num) (by norm_num)
        (-(m : ℤ) - 1)).hilbertSchmidtNorm ^ 2) atTop (𝓝 0) := by
    simpa using hT.pow 2
  refine hsq.congr fun m ↦ ?_
  have hs := summable_qKernelEntry_sq (a := 11) (b := 10) (γ := 111 / 10)
    (by norm_num) (by norm_num) (by norm_num) (-(m : ℤ) - 1)
  simpa [hilbertSchmidtNorm_qKernelOp_sq] using
    (Summable.tsum_comm hs).trans hs.tsum_prod.symm

end CompactInverseCounterexamples

section NonVacuityAndRemarkCounterexample

/-- Joint non-vacuity witness `(b, a, γ) = (1, 3, 5)` satisfying all hypotheses of the repaired
compact inverse theorem `\label{compact_inverse}`. -/
theorem repaired_compact_inverse_nonvacuous :
    0 < (1 : ℝ) ∧ (1 : ℝ) < 3 ∧ (3 : ℝ) < 5 ∧
      Real.exp (-((3 : ℝ) - 1) / 2) + 2 * Real.exp (-((5 : ℝ) + 3) / 2) < 1 ∧
      Real.exp (-((3 : ℝ) - 1) / 2) + 2 * Real.exp (-((5 : ℝ) - 1) / 2) < 1 ∧
      HasCompactParametrices (weightedDerivOp (expWeight 3) (expWeight 1)
        (isSummablePosWeight_expWeight (by norm_num))
        (isSummablePosWeight_expWeight (by norm_num))
        betaStdC (alphaExp 5) isConvergentSeq_betaStdC_diff
        (alphaCondition_exp (by norm_num) 5)).closure := by
  have hexp1 : Real.exp (-1 : ℝ) < 37 / 100 := Real.exp_neg_one_lt_d9.trans (by norm_num)
  have hexp2 : Real.exp (-2 : ℝ) < 14 / 100 := by
    have hpow : Real.exp (-2 : ℝ) = Real.exp (-1) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    nlinarith [Real.exp_pos (-1 : ℝ)]
  have hcond_pos : Real.exp (-((3 : ℝ) - 1) / 2) + 2 * Real.exp (-((5 : ℝ) + 3) / 2) < 1 := by
    have h1 : Real.exp (-((3 : ℝ) - 1) / 2) = Real.exp (-1) := by congr 1; norm_num
    have h2 : Real.exp (-((5 : ℝ) + 3) / 2) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hcond_neg : Real.exp (-((3 : ℝ) - 1) / 2) + 2 * Real.exp (-((5 : ℝ) - 1) / 2) < 1 := by
    have h1 : Real.exp (-((3 : ℝ) - 1) / 2) = Real.exp (-1) := by congr 1; norm_num
    have h2 : Real.exp (-((5 : ℝ) - 1) / 2) = Real.exp (-2) := by congr 1; norm_num
    linarith
  exact ⟨by norm_num, by norm_num, by norm_num, hcond_pos, hcond_neg,
    hasCompactParametrices_exp (by norm_num) (by norm_num) (by norm_num) hcond_pos hcond_neg⟩

/-- Counterexample for the Remark at lines 678–680 of `Implem_Der_Annulus.tex`: for
`(b, a, γ) = (1, 3, 5)` (`a > b`), perturbing `β` by a bounded compactly supported shift
`k ↦ if k = 0 then 1 else 0` preserves nonvanishing, `IsConvergentSeq`, and `AlphaCondition`, yet
the difference `D_{β, α} - D_{β_std, α_exp}` is unbounded from `H_{w_a}` to `H_{w_b}`. -/
theorem erratum_remark_L678_counterexample :
    ∃ (β α : ℤ → ℂ) (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l))
      (hα : AlphaCondition (expWeight 1) β α),
      (∀ k : ℤ, β k ≠ 0) ∧ (∀ k : ℤ, α k ≠ 0) ∧
      (∀ k : ℤ, ‖β k - betaStdC k‖ ≤ 1) ∧ (∀ k : ℤ, ‖α k - alphaExp 5 k‖ ≤ 1) ∧
      ¬ ∃ C : ℝ, ∀ f : weightedLaurentSubmodule (expWeight 3) (expWeight_pos 3),
        ‖weightedDerivOp (expWeight 3) (expWeight 1)
            (isSummablePosWeight_expWeight (by norm_num))
            (isSummablePosWeight_expWeight (by norm_num)) β α hβ hα
            ⟨(f : WeightedFourierSpace (expWeight 3) (expWeight_pos 3)),
              (weightedDerivOp_domain _ _ _ _ _ _ _ _).ge f.2⟩ -
          weightedDerivOp (expWeight 3) (expWeight 1)
            (isSummablePosWeight_expWeight (by norm_num))
            (isSummablePosWeight_expWeight (by norm_num)) betaStdC (alphaExp 5)
            isConvergentSeq_betaStdC_diff (alphaCondition_exp (by norm_num) 5)
            ⟨(f : WeightedFourierSpace (expWeight 3) (expWeight_pos 3)),
              (weightedDerivOp_domain _ _ _ _ _ _ _ _).ge f.2⟩‖ ≤
          C * ‖(f : WeightedFourierSpace (expWeight 3) (expWeight_pos 3))‖ := by
  let β : ℤ → ℂ := fun k ↦ betaStdC k + if k = 0 then (1 : ℂ) else 0
  let α : ℤ → ℂ := alphaExp 5
  have hβ_diff : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → β (l + 1) - β l = 1 := by
    intro l hl1 hl0
    dsimp [β]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h hl0]
    simp only [betaStdC_apply, betaStd_apply]; push_cast; ring
  have hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l) :=
    ((isEventuallyConst_def _).mpr
      ⟨2, 1, 1, fun l hl ↦ hβ_diff l (by omega) (by omega),
        fun l hl ↦ hβ_diff l (by omega) (by omega)⟩).isConvergentSeq
  have hα : AlphaCondition (expWeight 1) β α := by
    rw [alphaCondition_def]
    have h0 := (alphaCondition_def (expWeight 1) betaStdC (alphaExp 5)).mp
      (alphaCondition_exp (by norm_num) 5)
    let δ : ℤ → ℝ := fun l ↦
      if l = 0 then ‖β 0 - α 0‖ ^ 2 * expWeight 1 0 -
        ‖betaStdC 0 - alphaExp 5 0‖ ^ 2 * expWeight 1 0 else 0
    have hδ : Summable δ := summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun l hl ↦ by
      dsimp [δ]; exact ite_eq_right_iff.mpr fun h ↦ absurd (mem_singleton.mpr h) hl
    refine (h0.add hδ).congr fun l ↦ ?_
    dsimp [δ, β, α]
    by_cases hl : l = 0
    · subst hl; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl,
        ite_eq_right_iff.mpr fun h ↦ absurd h hl]
      ring
  refine ⟨β, α, hβ, hα, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; dsimp [β]
    by_cases hk : k = 0
    · subst hk; simp only [ite_true, betaStdC_apply, betaStd_apply, Int.cast_zero, zero_add]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, add_zero]
      exact betaStdC_ne_zero k
  · intro k; dsimp [α]; rw [alphaExp_apply]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (betaStdC_ne_zero k)
  · intro k; dsimp [β]; rw [add_sub_cancel_left]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, norm_zero]; norm_num
  · intro k; dsimp [α]; rw [sub_self, norm_zero]; norm_num
  · rintro ⟨C, hC⟩
    let n : ℕ := Nat.ceil (max C 0)
    have hCn : C < Real.exp (n : ℝ) := by
      have h1 : C ≤ (n : ℝ) := (le_max_left C 0).trans (Nat.le_ceil _)
      have h2 : (n : ℝ) + 1 ≤ Real.exp (n : ℝ) := Real.add_one_le_exp (n : ℝ)
      linarith
    let u : WeightedSeqSpace (expWeight 3) (expWeight_pos 3) :=
      basisEW (expWeight 3) (expWeight_pos 3) (-(n : ℤ))
    let fn : WeightedFourierSpace (expWeight 3) (expWeight_pos 3) :=
      weightedModeSingle (expWeight 3) (expWeight_pos 3) (n : ℤ) u
    have hfn_mem : fn ∈ weightedLaurentSubmodule (expWeight 3) (expWeight_pos 3) := by
      refine (mem_weightedLaurentSubmodule_iff (expWeight 3) (expWeight_pos 3) fn).mpr
        ⟨⟨{(n : ℤ)}, fun m hm ↦ ?_⟩, fun m ↦ ?_⟩
      · dsimp [fn]; rw [weightedModeSingle_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (mem_singleton.mpr h) hm
      · dsimp [fn]; rw [weightedModeSingle_apply]
        by_cases hm : m = (n : ℤ)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
          exact ((mem_c00WeightedSubmodule_iff _ _ _).mp
            (basisEW_mem_c00WeightedSubmodule (expWeight 3) (expWeight_pos 3)
              (-(n : ℤ)))).isEventuallyConst
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
          exact isEventuallyConst_const 0
    have hfn_norm : ‖fn‖ = 1 := by
      dsimp [fn, u]; rw [norm_weightedModeSingle, norm_basisEW]
    let diff :=
      weightedDerivOp (expWeight 3) (expWeight 1)
        (isSummablePosWeight_expWeight (by norm_num))
        (isSummablePosWeight_expWeight (by norm_num)) β α hβ hα
        ⟨fn, (weightedDerivOp_domain _ _ _ _ _ _ _ _).ge hfn_mem⟩ -
      weightedDerivOp (expWeight 3) (expWeight 1)
        (isSummablePosWeight_expWeight (by norm_num))
        (isSummablePosWeight_expWeight (by norm_num)) betaStdC (alphaExp 5)
        isConvergentSeq_betaStdC_diff (alphaCondition_exp (by norm_num) 5)
        ⟨fn, (weightedDerivOp_domain _ _ _ _ _ _ _ _).ge hfn_mem⟩
    have hdiff_eq : diff = weightedModeSingle (expWeight 1) (expWeight_pos 1) ((n : ℤ) + 1)
        (((√(expWeight 3 (-(n : ℤ))) : ℝ)⁻¹ : ℂ) •
          WeightedSeqSpace.single (expWeight 1) (expWeight_pos 1) (-(n : ℤ)) 1) := by
      refine lp.ext (funext fun m ↦ WeightedSeqSpace.ext fun l ↦ ?_)
      change (weightedDerivOp (expWeight 3) (expWeight 1)
          (isSummablePosWeight_expWeight (by norm_num))
          (isSummablePosWeight_expWeight (by norm_num)) β α hβ hα
          ⟨fn, (weightedDerivOp_domain _ _ _ _ _ _ _ _).ge hfn_mem⟩ -
        weightedDerivOp (expWeight 3) (expWeight 1)
          (isSummablePosWeight_expWeight (by norm_num))
          (isSummablePosWeight_expWeight (by norm_num)) betaStdC (alphaExp 5)
          isConvergentSeq_betaStdC_diff (alphaCondition_exp (by norm_num) 5)
          ⟨fn, (weightedDerivOp_domain _ _ _ _ _ _ _ _).ge hfn_mem⟩) m l =
        weightedModeSingle (expWeight 1) (expWeight_pos 1) ((n : ℤ) + 1)
          (((√(expWeight 3 (-(n : ℤ))) : ℝ)⁻¹ : ℂ) •
            WeightedSeqSpace.single (expWeight 1) (expWeight_pos 1) (-(n : ℤ)) 1) m l
      rw [lp.coeFn_sub, Pi.sub_apply, WeightedSeqSpace.sub_apply,
        show m = (m - 1) + 1 by ring, weightedDerivOp_apply_succ, weightedDerivOp_apply_succ,
        weightedModeSingle_apply]
      dsimp only [fn, u, β, α]
      rw [weightedModeSingle_apply]
      by_cases hm : m - 1 = (n : ℤ)
      · have hm' : (m - 1) + 1 = (n : ℤ) + 1 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, ite_eq_left_iff.mpr fun h ↦ absurd hm' h,
          WeightedSeqSpace.smul_apply, WeightedSeqSpace.single_apply, basisEW_apply]
        by_cases hl : l = -(n : ℤ)
        · have hsum0 : l + (m - 1) = 0 := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h, ite_eq_left_iff.mpr fun h ↦ absurd hl h,
            ite_eq_left_iff.mpr fun h ↦ absurd hsum0 h]
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl, ite_eq_right_iff.mpr fun h ↦ absurd h hl]
          ring
      · have hm' : (m - 1) + 1 ≠ (n : ℤ) + 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, ite_eq_right_iff.mpr fun h ↦ absurd h hm']
        simp
    have hdiff_norm : ‖diff‖ = Real.exp (n : ℝ) := by
      rw [hdiff_eq, norm_weightedModeSingle, norm_smul, WeightedSeqSpace.norm_single, norm_one,
        mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h3 : √(expWeight 3 (-(n : ℤ))) = Real.exp (-(3 / 2) * (n : ℝ)) := by
        rw [expWeight_apply, Int.cast_neg, Int.cast_natCast, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _)).mpr
          (by rw [← Real.exp_add]; congr 1; ring)
      have h1 : √(expWeight 1 (-(n : ℤ))) = Real.exp (-(1 / 2) * (n : ℝ)) := by
        rw [expWeight_apply, Int.cast_neg, Int.cast_natCast, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _)).mpr
          (by rw [← Real.exp_add]; congr 1; ring)
      rw [h3, h1, ← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    have hle := hC ⟨fn, hfn_mem⟩
    change ‖diff‖ ≤ C * ‖fn‖ at hle
    rw [hdiff_norm, hfn_norm, mul_one] at hle
    linarith

end NonVacuityAndRemarkCounterexample

end Papers.arxiv_2301_08655
