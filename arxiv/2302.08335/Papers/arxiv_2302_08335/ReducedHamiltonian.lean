module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. W. Collins, C. L. Hall, S. J. Hogan,
   "The rocking can: a reduced equation of motion and a matched asymptotic solution",
   arXiv:2302.08335v1, https://arxiv.org/abs/2302.08335v1, DOI: https://doi.org/10.1137/23m1551031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2302_08335.FrobeniusSeries
public import Papers.arxiv_2302_08335.OuterIntegrals

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4.3 Reduced Equation of Motion, Appendix D Coefficients, and Appendix E Hamiltonian

Formalizes the small-$\phi$ reduced nutation ODE of Section 4.3,
the Appendix D coefficient formulas and discrepancies on
`RockingCan.benchmarkCan`, and the Appendix E planar Hamiltonian system, energy conservation,
reflection symmetry, printed-Hamiltonian discrepancies, and $\epsilon = 0$ oscillation period
(`app01:hamiltonian`, ) for `arXiv:2302.08335v1`
(Collins, Hall, and Hogan).

## Main declarations

* `Papers.arxiv_2302_08335.RockingCan.reducedA3`–`reducedA0`,
  `nondimPhiRHS_seriesTrunc_isBigO`, `nondimPhiRHS_seriesTrunc_not_isBigO_log_benchmark`,
  `reducedPerturbRHS_epsilon_zeta`, `time_rescaled_phi_ode_iff`, `reducedPerturbRHS_zero_zero`.
* `Papers.arxiv_2302_08335.RockingCan.printedAppDA3`–`printedAppDA0`, `fullFrobA1`,
  `fullFrobAl0`, `fullFrobA0`, matching equalities, and `benchmarkCan` discrepancy theorems.
* `Papers.arxiv_2302_08335.reducedHamiltonian`, `hasDerivAt_reducedHamiltonian_Phi`,
  `hasDerivAt_reducedHamiltonian_phi`, `hasDerivAt_reducedHamiltonian_traj`,
  `reducedHamiltonian_const_on_Icc`, `reducedHamiltonian_neg_Phi`, `printedHamiltonian`,
  `printedHamiltonian_neg_deriv_ne`, `epsilon_zero_period_integral`,
  `epsilon_zero_dim_period`, and `printed_epsilon_zero_period_ne_benchmark`.

## Source correspondence

* Section 4.3 (`main.tex`, lines 677–706), Appendix D
   (`appendix.tex`, lines 86–118), and Appendix E
   (`appendix.tex`, lines 120–173).

## Formalization Notes

* `main.tex:681` prints remainder `O(\phi \log \phi)` instead of `O(\phi (\log \phi)^2)`
  (`nondimPhiRHS_seriesTrunc_not_isBigO_log_benchmark` witnesses failure of `O(\phi \log \phi)`
  on `RockingCan.benchmarkCan` at `B_0 = 0, B_{-2} = 1`). `appendix.tex:94-116` omits
  `\Theta_2 \phi^2` in `printedAppDA0` and prints `B` instead of `B_{-2}` at line 101.
  `appendix.tex:123-124` omits `a_1 \log \phi`, uses `a_{ll}` for `a_{l1}`, flips
  `+a_{l2}/\phi`, and drops `\phi` on `(-2 a_{ll} + a_{l0})\log \phi`. `appendix.tex:157` retains
  `\sqrt{h - \phi}` from an uncompiled `\iffalse` energy parameterization (`h = E = \phi_1` vs
  dimensionless `h = H/R`), falsified on `benchmarkCan` by
  `printed_epsilon_zero_period_ne_benchmark`.
-/

public section
noncomputable section

open scoped Asymptotics Topology

namespace Papers.arxiv_2302_08335

section LocalAsymptoticAndDerivHelpers

private lemma abs_cos_two_mul_sub_taylor4_le (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |Real.cos (2 * x) - (1 - 2 * x ^ 2 + 2 * x ^ 4 / 3)| ≤ (1 / 10 : ℝ) * x ^ 5 := by
  have hs := abs_sin_sub_id_add_cube_div_six_le x; rw [abs_of_pos hx.1] at hs
  have hsin_le : |Real.sin x| ≤ x := Real.abs_sin_le_abs.trans (by rw [abs_of_pos hx.1])
  have hsum : |Real.sin x + (x - x ^ 3 / 6)| ≤ 2 := by
    have h2 : |x - x ^ 3 / 6| ≤ 1 := by
      have hx1 := hx.1; have hx2 := hx.2; rw [abs_le]
      have hx3_lo : -(1 / 6 : ℝ) ≤ -(x ^ 3 / 6) := by
        have : x ^ 3 ≤ 1 := by nlinarith [hx1.le, hx2.le, sq_nonneg x]
        linarith
      have hx3_hi : -(x ^ 3 / 6) ≤ 0 := by nlinarith [pow_nonneg hx1.le 3]
      constructor <;> linarith
    have hx_le : x ≤ 1 := hx.2.le
    linarith [abs_add_le (Real.sin x) (x - x ^ 3 / 6)]
  have heq : Real.cos (2 * x) - (1 - 2 * x ^ 2 + 2 * x ^ 4 / 3) =
      -2 * ((Real.sin x - (x - x ^ 3 / 6)) * (Real.sin x + (x - x ^ 3 / 6)) + x ^ 6 / 36) := by
    rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq x]
  have h6 : x ^ 6 ≤ x ^ 5 := by nlinarith [pow_pos hx.1 5, hx.2]
  have hx6p : 0 < x ^ 6 / 36 := div_pos (pow_pos hx.1 6) (by norm_num)
  have hx5p : 0 < x ^ 5 := pow_pos hx.1 5
  rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |(Real.sin x - (x - x ^ 3 / 6)) * (Real.sin x + (x - x ^ 3 / 6)) + x ^ 6 / 36| ≤
      (x ^ 5 / 120) * 2 + x ^ 5 / 36 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul hs hsum (abs_nonneg _) (by positivity)
    · rw [abs_of_pos hx6p]; linarith
  linarith

private lemma abs_cos_sub_taylor4_le (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ (1 / 320 : ℝ) * x ^ 5 := by
  have h2 := abs_cos_two_mul_sub_taylor4_le (x / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [show 2 * (x / 2) = x by ring,
    show 1 - 2 * (x / 2) ^ 2 + 2 * (x / 2) ^ 4 / 3 = 1 - x ^ 2 / 2 + x ^ 4 / 24 by ring,
    show (1 / 10 : ℝ) * (x / 2) ^ 5 = (1 / 320 : ℝ) * x ^ 5 by ring] at h2; exact h2

private lemma abs_sin_mul_cos_sub_taylor3_le (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |Real.sin x * Real.cos x - (x - 2 * x ^ 3 / 3)| ≤ (2 / 15 : ℝ) * x ^ 5 := by
  have hs := abs_sin_sub_id_add_cube_div_six_le (2 * x)
  rw [abs_of_pos (by linarith [hx.1] : 0 < 2 * x)] at hs
  have heq : Real.sin x * Real.cos x - (x - 2 * x ^ 3 / 3) =
      (Real.sin (2 * x) - (2 * x - (2 * x) ^ 3 / 6)) / 2 := by rw [Real.sin_two_mul]; ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hdiv := div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 2)
  linarith [show (2 * x) ^ 5 / 120 / 2 = (2 / 15 : ℝ) * x ^ 5 by ring]

private lemma isBigO_pow_mul_log_pow_nhdsGT {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 2) :
    (fun φ : ℝ ↦ φ ^ n * Real.log φ ^ k) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ * Real.log φ ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 1
    (Filter.mem_of_superset (Ioo_mem_nhdsGT (Real.exp_pos (-1))) fun φ hφ ↦ ?_)
  have h1 : φ < 1 := hφ.2.trans ((Real.exp_lt_one_iff).mpr (by norm_num))
  have hlog : Real.log φ ≤ -1 := (Real.log_le_log hφ.1 hφ.2.le).trans_eq (Real.log_exp (-1))
  have hl1 : 1 ≤ |Real.log φ| := by rw [abs_of_neg (by linarith)]; linarith
  have hpn : φ ^ n ≤ φ := by simpa only [pow_one] using pow_le_pow_of_le_one hφ.1.le h1.le hn
  change |φ ^ n * Real.log φ ^ k| ≤ 1 * |φ * Real.log φ ^ 2|
  rw [one_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hφ.1 n), abs_of_pos hφ.1, abs_pow, abs_pow]
  exact mul_le_mul hpn (pow_le_pow_right₀ hl1 hk) (by positivity) hφ.1.le

private lemma isBigO_pow_one_to_phi_log_sq :
    (fun φ : ℝ ↦ φ ^ 1) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ * Real.log φ ^ 2) := by
  simpa only [pow_zero, mul_one] using
    isBigO_pow_mul_log_pow_nhdsGT (n := 1) (k := 0) le_rfl (by norm_num)

private lemma isBigO_pow_one_to_phi_log :
    (fun φ : ℝ ↦ φ ^ 1) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ * Real.log φ) := by
  refine Asymptotics.IsBigO.of_bound 1
    (Filter.mem_of_superset (Ioo_mem_nhdsGT (Real.exp_pos (-1))) fun φ hφ ↦ ?_)
  have hlog : Real.log φ ≤ -1 := (Real.log_le_log hφ.1 hφ.2.le).trans_eq (Real.log_exp (-1))
  have hl1 : 1 ≤ |Real.log φ| := by rw [abs_of_neg (by linarith)]; linarith
  change |φ ^ 1| ≤ 1 * |φ * Real.log φ|
  rw [one_mul, pow_one, abs_mul, abs_of_pos hφ.1]
  exact le_mul_of_one_le_right hφ.1.le hl1

private lemma isBigO_pow_mul_log_pow_to_phi_log {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 2)
    (hgt : 2 ≤ n ∨ k ≤ 1) :
    (fun φ : ℝ ↦ φ ^ n * Real.log φ ^ k) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ * Real.log φ) := by
  rcases hgt with hn2 | hk1
  · rcases eq_or_lt_of_le hk with rfl | hk1'
    · have hm := (isBigO_pow_mul_log_one_nhdsGT (n := n - 1) (by omega)).mul
        (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ * Real.log φ) (𝓝[>] (0 : ℝ)))
      refine hm.congr' ?_ (Filter.EventuallyEq.of_eq (by ext x; exact one_mul _))
      refine Filter.mem_of_superset self_mem_nhdsWithin fun φ _ ↦ ?_
      change (φ ^ (n - 1) * Real.log φ) * (φ * Real.log φ) = φ ^ n * Real.log φ ^ 2
      have hpow : φ ^ (n - 1) * φ = φ ^ n := by
        calc φ ^ (n - 1) * φ = φ ^ ((n - 1) + 1) := (pow_succ φ (n - 1)).symm
          _ = φ ^ n := by rw [Nat.sub_add_cancel hn]
      calc (φ ^ (n - 1) * Real.log φ) * (φ * Real.log φ)
          = (φ ^ (n - 1) * φ) * Real.log φ ^ 2 := by ring
        _ = φ ^ n * Real.log φ ^ 2 := by rw [hpow]
    · have hk1 : k ≤ 1 := Nat.lt_succ_iff.mp hk1'
      refine Asymptotics.IsBigO.of_bound 1
        (Filter.mem_of_superset (Ioo_mem_nhdsGT (Real.exp_pos (-1))) fun φ hφ ↦ ?_)
      have h1 : φ < 1 := hφ.2.trans ((Real.exp_lt_one_iff).mpr (by norm_num))
      have hlog : Real.log φ ≤ -1 := (Real.log_le_log hφ.1 hφ.2.le).trans_eq (Real.log_exp (-1))
      have hl1 : 1 ≤ |Real.log φ| := by rw [abs_of_neg (by linarith)]; linarith
      have hpn : φ ^ n ≤ φ := by simpa only [pow_one] using pow_le_pow_of_le_one hφ.1.le h1.le hn
      change |φ ^ n * Real.log φ ^ k| ≤ 1 * |φ * Real.log φ|
      rw [one_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hφ.1 n), abs_of_pos hφ.1, abs_pow]
      exact mul_le_mul hpn (by simpa using pow_le_pow_right₀ hl1 hk1) (by positivity) hφ.1.le
  · refine Asymptotics.IsBigO.of_bound 1
      (Filter.mem_of_superset (Ioo_mem_nhdsGT (Real.exp_pos (-1))) fun φ hφ ↦ ?_)
    have h1 : φ < 1 := hφ.2.trans ((Real.exp_lt_one_iff).mpr (by norm_num))
    have hlog : Real.log φ ≤ -1 := (Real.log_le_log hφ.1 hφ.2.le).trans_eq (Real.log_exp (-1))
    have hl1 : 1 ≤ |Real.log φ| := by rw [abs_of_neg (by linarith)]; linarith
    have hpn : φ ^ n ≤ φ := by simpa only [pow_one] using pow_le_pow_of_le_one hφ.1.le h1.le hn
    change |φ ^ n * Real.log φ ^ k| ≤ 1 * |φ * Real.log φ|
    rw [one_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hφ.1 n), abs_of_pos hφ.1, abs_pow]
    exact mul_le_mul hpn (by simpa using pow_le_pow_right₀ hl1 hk1) (by positivity) hφ.1.le

private lemma isBigO_poly6_mul_log_pow_nhdsGT (k : ℕ) (hk : k ≤ 2) (c1 c2 c3 c4 c5 c6 : ℝ) :
    (fun φ : ℝ ↦ (c1 * φ + c2 * φ ^ 2 + c3 * φ ^ 3 + c4 * φ ^ 4 + c5 * φ ^ 5 + c6 * φ ^ 6) *
      Real.log φ ^ k) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ * Real.log φ ^ 2) := by
  have hp (n : ℕ) (hn : 1 ≤ n) (c : ℝ) := (isBigO_pow_mul_log_pow_nhdsGT hn hk).const_mul_left c
  have heq : (fun φ : ℝ ↦ (c1 * φ + c2 * φ ^ 2 + c3 * φ ^ 3 + c4 * φ ^ 4 + c5 * φ ^ 5 +
      c6 * φ ^ 6) * Real.log φ ^ k) =
      (fun φ ↦ c1 * (φ ^ 1 * Real.log φ ^ k) + c2 * (φ ^ 2 * Real.log φ ^ k) +
        c3 * (φ ^ 3 * Real.log φ ^ k) + c4 * (φ ^ 4 * Real.log φ ^ k) +
        c5 * (φ ^ 5 * Real.log φ ^ k) + c6 * (φ ^ 6 * Real.log φ ^ k)) := by ext φ; ring
  rw [heq]
  exact (((((hp 1 le_rfl c1).add (hp 2 (by norm_num) c2)).add (hp 3 (by norm_num) c3)).add
    (hp 4 (by norm_num) c4)).add (hp 5 (by norm_num) c5)).add (hp 6 (by norm_num) c6)

private lemma isBigO_poly6_mul_log_pow_to_phi_log (k : ℕ) (hk : k ≤ 2)
    (c1 c2 c3 c4 c5 c6 : ℝ) (hc1 : k = 2 → c1 = 0) :
    (fun φ : ℝ ↦ (c1 * φ + c2 * φ ^ 2 + c3 * φ ^ 3 + c4 * φ ^ 4 + c5 * φ ^ 5 + c6 * φ ^ 6) *
      Real.log φ ^ k) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ * Real.log φ) := by
  have h1 : (fun φ : ℝ ↦ c1 * (φ ^ 1 * Real.log φ ^ k)) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ φ * Real.log φ) := by
    rcases eq_or_lt_of_le hk with rfl | hk1'
    · simp only [hc1 rfl, zero_mul, Asymptotics.isBigO_zero]
    · exact (isBigO_pow_mul_log_pow_to_phi_log le_rfl hk
        (Or.inr (Nat.lt_succ_iff.mp hk1'))).const_mul_left c1
  have hp (n : ℕ) (hn : 2 ≤ n) (c : ℝ) :
      (fun φ : ℝ ↦ c * (φ ^ n * Real.log φ ^ k)) =O[𝓝[>] (0 : ℝ)]
        (fun φ ↦ φ * Real.log φ) :=
    (isBigO_pow_mul_log_pow_to_phi_log (by omega) hk (Or.inl hn)).const_mul_left c
  have heq : (fun φ : ℝ ↦ (c1 * φ + c2 * φ ^ 2 + c3 * φ ^ 3 + c4 * φ ^ 4 + c5 * φ ^ 5 +
      c6 * φ ^ 6) * Real.log φ ^ k) =
      (fun φ ↦ c1 * (φ ^ 1 * Real.log φ ^ k) + c2 * (φ ^ 2 * Real.log φ ^ k) +
        c3 * (φ ^ 3 * Real.log φ ^ k) + c4 * (φ ^ 4 * Real.log φ ^ k) +
        c5 * (φ ^ 5 * Real.log φ ^ k) + c6 * (φ ^ 6 * Real.log φ ^ k)) := by ext φ; ring
  rw [heq]
  exact ((((h1.add (hp 2 le_rfl c2)).add (hp 3 (by norm_num) c3)).add
    (hp 4 (by norm_num) c4)).add (hp 5 (by norm_num) c5)).add (hp 6 (by norm_num) c6)

private lemma isBigO_series_sq_one_nhdsGT (c₀ c₁ c₂ l₀ l₁ : ℝ) :
    (fun φ : ℝ ↦ c₀ + c₁ * φ + c₂ * φ ^ 2 + (l₀ + l₁ * φ) * (φ ^ 2 * Real.log φ)) =O[𝓝[>]
      (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  have heq : (fun φ : ℝ ↦ c₀ + c₁ * φ + c₂ * φ ^ 2 + (l₀ + l₁ * φ) * (φ ^ 2 * Real.log φ)) =
      (fun φ ↦ (c₀ + c₁ * φ + c₂ * φ ^ 2 + 0 * φ ^ 3 + 0 * φ ^ 4) +
        l₀ * (φ ^ 2 * Real.log φ) + l₁ * (φ ^ 3 * Real.log φ)) := by ext φ; ring
  rw [heq]
  exact ((isBigO_poly4_one_nhdsGT c₀ c₁ c₂ 0 0).add
    ((isBigO_pow_mul_log_one_nhdsGT (n := 2) (by norm_num)).const_mul_left l₀)).add
    ((isBigO_pow_mul_log_one_nhdsGT (n := 3) (by norm_num)).const_mul_left l₁)

private lemma deriv_const_mul_affine (c a b : ℝ) (ha : a ≠ 0) (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ c * f (a * s + b)) t = c * a * deriv f (a * t + b) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have haff : HasDerivAt (fun s ↦ a * s + b) a t := by
      simpa using ((hasDerivAt_id' t).const_mul a).add_const b
    have hiff : DifferentiableAt ℝ (fun s ↦ c * f (a * s + b)) t ↔
        DifferentiableAt ℝ f (a * t + b) := by
      refine ⟨fun h ↦ ?_, fun h ↦ ((h.hasDerivAt.comp t haff).const_mul c).differentiableAt⟩
      have hpt : a⁻¹ * (a * t + b) - b / a = t := by field_simp [ha]; ring
      have h1 := h.const_mul c⁻¹; rw [← hpt] at h1
      refine (h1.comp (a * t + b)
        ((differentiableAt_id.const_mul a⁻¹).sub_const (b / a))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [Function.comp_apply, id_eq]
      rw [show a * (a⁻¹ * u - b / a) + b = u by field_simp [ha]; ring, inv_mul_cancel_left₀ hc]
    by_cases hf : DifferentiableAt ℝ f (a * t + b)
    · have hd := ((hf.hasDerivAt.comp t haff).const_mul c).deriv
      dsimp only [Function.comp_apply] at hd; rw [hd]; ring
    · rw [deriv_zero_of_not_differentiableAt hf,
        deriv_zero_of_not_differentiableAt (mt hiff.mp hf), mul_zero]

private lemma hasDerivAt_inv_pow_loc {n : ℕ} {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (u ^ n)⁻¹) (-(n : ℝ) * (t ^ (n + 1))⁻¹) t := by
  convert (hasDerivAt_pow n t).inv (pow_ne_zero n ht) using 1
  cases n with | zero => simp | succ m =>
    have hm1 : t ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) ht
    rw [Nat.add_sub_cancel]; field_simp [hm1, ht]; ring

end LocalAsymptoticAndDerivHelpers

/-! ### Section 4.3: Reduced Equation of Motion and $(\epsilon, \zeta)$ Scaling -/

namespace RockingCan

section ReducedEquation

variable (can : RockingCan)

/-- Leading-order $\phi^{-3}$ coefficient $a_3 = B_{-2}^2 a_p$. -/
def reducedA3 (Bm₂ : ℝ) : ℝ := Bm₂ ^ 2 * can.aP
theorem reducedA3_def (Bm₂ : ℝ) : can.reducedA3 Bm₂ = Bm₂ ^ 2 * can.aP := by rfl

/-- Logarithmic $\phi^{-2}\log\phi$ coefficient $a_{l2} = h B_{-2}^2 (h^2 k - 1) / c_p$. -/
def reducedAl2 (Bm₂ : ℝ) : ℝ := can.h * Bm₂ ^ 2 * (can.h ^ 2 * can.k - 1) / can.cP
theorem reducedAl2_def (Bm₂ : ℝ) :
    can.reducedAl2 Bm₂ = can.h * Bm₂ ^ 2 * (can.h ^ 2 * can.k - 1) / can.cP := by rfl

/-- $\phi^{-2}$ coefficient $a_2$ from substituting `(psiSeriesTrunc, thetaSeriesTrunc)`. -/
def reducedA2 (B₀ Bm₂ : ℝ) : ℝ := Bm₂ * can.h * (-12 * B₀ - 12 * Bm₂ * can.aP * can.cP *
  can.k ^ 2 + 6 * Bm₂ * can.cP * can.k + 9 * Bm₂ * can.h ^ 2 * can.k ^ 2 - 3 * Bm₂ * can.k +
  4 * Bm₂) / (6 * can.cP * can.k)
theorem reducedA2_def (B₀ Bm₂ : ℝ) : can.reducedA2 B₀ Bm₂ = Bm₂ * can.h * (-12 * B₀ -
    12 * Bm₂ * can.aP * can.cP * can.k ^ 2 + 6 * Bm₂ * can.cP * can.k + 9 * Bm₂ * can.h ^ 2 *
    can.k ^ 2 - 3 * Bm₂ * can.k + 4 * Bm₂) / (6 * can.cP * can.k) := by rfl

/-- Logarithmic $\phi^{-1}\log\phi$ coefficient $a_{l1} = -(h^2 k - 1) B_{-2}^2 (a_p k - 1)$. -/
def reducedAl1 (Bm₂ : ℝ) : ℝ := -(can.h ^ 2 * can.k - 1) * Bm₂ ^ 2 * (can.aP * can.k - 1)
theorem reducedAl1_def (Bm₂ : ℝ) :
    can.reducedAl1 Bm₂ = -(can.h ^ 2 * can.k - 1) * Bm₂ ^ 2 * (can.aP * can.k - 1) := by rfl

/-- $\phi^{-1}$ coefficient $a_1$ from substituting `(psiSeriesTrunc, thetaSeriesTrunc)`. -/
def reducedA1 (B₀ Bm₂ : ℝ) : ℝ := -Bm₂ * (-12 * B₀ * can.aP * can.cP * can.k +
  12 * B₀ * can.cP - 12 * B₀ * can.h ^ 2 * can.k -
  6 * Bm₂ * can.aP * can.cP * can.h ^ 2 * can.k ^ 3 + 4 * Bm₂ * can.aP * can.cP * can.k +
  6 * Bm₂ * can.cP * can.h ^ 2 * can.k ^ 2 + 3 * Bm₂ * can.cP * can.k - 4 * Bm₂ * can.cP +
  9 * Bm₂ * can.h ^ 4 * can.k ^ 3 - 3 * Bm₂ * can.h ^ 2 * can.k ^ 2 +
  4 * Bm₂ * can.h ^ 2 * can.k) / (6 * can.cP * can.k)
theorem reducedA1_def (B₀ Bm₂ : ℝ) : can.reducedA1 B₀ Bm₂ = -Bm₂ * (-12 * B₀ * can.aP * can.cP *
    can.k + 12 * B₀ * can.cP - 12 * B₀ * can.h ^ 2 * can.k - 6 * Bm₂ * can.aP * can.cP *
    can.h ^ 2 * can.k ^ 3 + 4 * Bm₂ * can.aP * can.cP * can.k + 6 * Bm₂ * can.cP * can.h ^ 2 *
    can.k ^ 2 + 3 * Bm₂ * can.cP * can.k - 4 * Bm₂ * can.cP + 9 * Bm₂ * can.h ^ 4 * can.k ^ 3 -
    3 * Bm₂ * can.h ^ 2 * can.k ^ 2 + 4 * Bm₂ * can.h ^ 2 * can.k) / (6 * can.cP * can.k) := by
  rfl

/-- $(\log\phi)^2$ coefficient $a_{ll} = -h k (h^2 k - 1)^2 B_{-2}^2 / (2 c_p)$. -/
def reducedAll (Bm₂ : ℝ) : ℝ :=
    -can.h * can.k * (can.h ^ 2 * can.k - 1) ^ 2 * Bm₂ ^ 2 / (2 * can.cP)
theorem reducedAll_def (Bm₂ : ℝ) : can.reducedAll Bm₂ =
    -can.h * can.k * (can.h ^ 2 * can.k - 1) ^ 2 * Bm₂ ^ 2 / (2 * can.cP) := by rfl

/-- $\log\phi$ coefficient $a_{l0}$ from substituting `(psiSeriesTrunc, thetaSeriesTrunc)`. -/
def reducedAl0 (B₀ Bm₂ : ℝ) : ℝ := -Bm₂ * can.h * (can.h ^ 2 * can.k - 1) * (-24 * B₀ -
  8 * Bm₂ * can.aP * can.cP * can.k ^ 2 + 15 * Bm₂ * can.cP * can.k +
  21 * Bm₂ * can.h ^ 2 * can.k ^ 2 - 3 * Bm₂ * can.k + 10 * Bm₂) / (12 * can.cP)
theorem reducedAl0_def (B₀ Bm₂ : ℝ) : can.reducedAl0 B₀ Bm₂ = -Bm₂ * can.h * (can.h ^ 2 * can.k -
    1) * (-24 * B₀ - 8 * Bm₂ * can.aP * can.cP * can.k ^ 2 + 15 * Bm₂ * can.cP * can.k +
    21 * Bm₂ * can.h ^ 2 * can.k ^ 2 - 3 * Bm₂ * can.k + 10 * Bm₂) / (12 * can.cP) := by rfl

/-- Constant coefficient $a_0$ from substituting `(psiSeriesTrunc, thetaSeriesTrunc)`. -/
def reducedA0 (B₀ Bm₂ : ℝ) : ℝ := can.h * (-48 * B₀ ^ 2 - 48 * B₀ * Bm₂ * can.aP * can.cP *
  can.k ^ 2 + 108 * B₀ * Bm₂ * can.cP * can.k + 36 * B₀ * Bm₂ * can.h ^ 2 * can.k ^ 2 -
  12 * B₀ * Bm₂ * can.k + 40 * B₀ * Bm₂ + 32 * Bm₂ ^ 2 * can.aP * can.cP * can.k ^ 2 -
  12 * Bm₂ ^ 2 * can.cP ^ 2 * can.k ^ 2 + 12 * Bm₂ ^ 2 * can.cP * can.k ^ 2 -
  25 * Bm₂ ^ 2 * can.cP * can.k - 18 * Bm₂ ^ 2 * can.h ^ 2 * can.k ^ 2 + 6 * Bm₂ ^ 2 * can.k -
  8 * Bm₂ ^ 2) / (24 * can.cP * can.k)
theorem reducedA0_def (B₀ Bm₂ : ℝ) : can.reducedA0 B₀ Bm₂ = can.h * (-48 * B₀ ^ 2 - 48 * B₀ *
    Bm₂ * can.aP * can.cP * can.k ^ 2 + 108 * B₀ * Bm₂ * can.cP * can.k + 36 * B₀ * Bm₂ *
    can.h ^ 2 * can.k ^ 2 - 12 * B₀ * Bm₂ * can.k + 40 * B₀ * Bm₂ + 32 * Bm₂ ^ 2 * can.aP *
    can.cP * can.k ^ 2 - 12 * Bm₂ ^ 2 * can.cP ^ 2 * can.k ^ 2 + 12 * Bm₂ ^ 2 * can.cP *
    can.k ^ 2 - 25 * Bm₂ ^ 2 * can.cP * can.k - 18 * Bm₂ ^ 2 * can.h ^ 2 * can.k ^ 2 +
    6 * Bm₂ ^ 2 * can.k - 8 * Bm₂ ^ 2) / (24 * can.cP * can.k) := by rfl

private def reducedSeriesLeadLogCoeff (can : RockingCan) (Bm₂ : ℝ) : ℝ :=
  let pL := can.PsiL0 Bm₂; let pL1 := can.PsiL1 Bm₂
  let qL := can.ThetaL0 Bm₂; let qL1 := can.ThetaL1 Bm₂
  can.aP * pL ^ 2 - can.cP * pL ^ 2 - can.cP * pL * qL - 2 * can.h * pL * pL1 -
    can.h * pL * qL1 - can.h * pL1 * qL

private lemma nondimPhiRHS_seriesTrunc_sub_lead_isBigO (can : RockingCan) (B₀ Bm₂ : ℝ) :
    (fun φ ↦ (can.aP + 1) *
        can.nondimPhiRHS (can.psiSeriesTrunc B₀ Bm₂ φ) (can.thetaSeriesTrunc B₀ Bm₂ φ) φ -
      (reducedPerturbRHS (can.reducedA3 Bm₂) (can.reducedA2 B₀ Bm₂) (can.reducedA1 B₀ Bm₂)
        (can.reducedA0 B₀ Bm₂) (can.reducedAl2 Bm₂) (can.reducedAl1 Bm₂)
        (can.reducedAl0 B₀ Bm₂) (can.reducedAll Bm₂) φ - 1) -
      reducedSeriesLeadLogCoeff can Bm₂ * (φ * Real.log φ ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ * Real.log φ) := by
  let P (φ : ℝ) := can.psiSeriesTrunc B₀ Bm₂ φ * φ ^ 2
  let Q (φ : ℝ) := can.thetaSeriesTrunc B₀ Bm₂ φ * φ ^ 2
  let S₁ := Bm₂; let S₂ := -Bm₂ * can.k * can.h
  let p₂ := Psi00 B₀; let q₂ := can.Theta00 B₀ Bm₂
  let pL := can.PsiL0 Bm₂; let pL1 := can.PsiL1 Bm₂
  let qL := can.ThetaL0 Bm₂; let qL1 := can.ThetaL1 Bm₂
  let F_sc (φ : ℝ) := (can.aP - can.cP) * (φ - 2 * φ ^ 3 / 3) -
    can.h * (1 - 2 * φ ^ 2 + 2 * φ ^ 4 / 3)
  let F_c (φ : ℝ) := -(can.cP * (φ - φ ^ 3 / 6) + can.h * (1 - φ ^ 2 / 2 + φ ^ 4 / 24))
  let u₀ (φ : ℝ) := S₁ / φ ^ 2 + S₂ / φ + p₂; let v₀ (φ : ℝ) := -S₁ / φ ^ 2 - S₂ / φ + q₂
  let A (φ : ℝ) := F_sc φ * (pL + pL1 * φ) ^ 2 + F_c φ * (qL + qL1 * φ) * (pL + pL1 * φ)
  let B (φ : ℝ) := 2 * F_sc φ * u₀ φ * (pL + pL1 * φ) +
    F_c φ * (u₀ φ * (qL + qL1 * φ) + v₀ φ * (pL + pL1 * φ))
  let C (φ : ℝ) := F_sc φ * u₀ φ ^ 2 + F_c φ * u₀ φ * v₀ φ + (can.h * φ - (1 - φ ^ 2 / 2))
  let aA1 := reducedSeriesLeadLogCoeff can Bm₂
  let remAlg (φ : ℝ) :=
    F_sc φ * can.psiSeriesTrunc B₀ Bm₂ φ ^ 2 +
      F_c φ * can.thetaSeriesTrunc B₀ Bm₂ φ * can.psiSeriesTrunc B₀ Bm₂ φ +
      (can.h * φ - (1 - φ ^ 2 / 2)) -
      (reducedPerturbRHS (can.reducedA3 Bm₂) (can.reducedA2 B₀ Bm₂) (can.reducedA1 B₀ Bm₂)
        (can.reducedA0 B₀ Bm₂) (can.reducedAl2 Bm₂) (can.reducedAl1 Bm₂)
        (can.reducedAl0 B₀ Bm₂) (can.reducedAll Bm₂) φ - 1) -
      aA1 * (φ * Real.log φ ^ 2)
  have haP1 : can.aP + 1 ≠ 0 := by linarith [can.aP_pos]
  have h_ev : (fun φ ↦ (can.aP + 1) *
        can.nondimPhiRHS (can.psiSeriesTrunc B₀ Bm₂ φ) (can.thetaSeriesTrunc B₀ Bm₂ φ) φ -
      (reducedPerturbRHS (can.reducedA3 Bm₂) (can.reducedA2 B₀ Bm₂) (can.reducedA1 B₀ Bm₂)
        (can.reducedA0 B₀ Bm₂) (can.reducedAl2 Bm₂) (can.reducedAl1 Bm₂)
        (can.reducedAl0 B₀ Bm₂) (can.reducedAll Bm₂) φ - 1) -
      aA1 * (φ * Real.log φ ^ 2)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun φ ↦ (can.aP - can.cP) * P φ ^ 2 * ((Real.sin φ * Real.cos φ - (φ - 2 * φ ^ 3 / 3)) /
          φ ^ 4) -
        can.h * P φ ^ 2 * ((Real.cos (2 * φ) - (1 - 2 * φ ^ 2 + 2 * φ ^ 4 / 3)) / φ ^ 4) -
        can.cP * (Q φ * P φ) * ((Real.sin φ - (φ - φ ^ 3 / 6)) / φ ^ 4) -
        can.h * (Q φ * P φ) * ((Real.cos φ - (1 - φ ^ 2 / 2 + φ ^ 4 / 24)) / φ ^ 4) +
        can.h * (Real.sin φ - φ) - (Real.cos φ - (1 - φ ^ 2 / 2)) + remAlg φ) := by
    refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
    have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ)
    change (can.aP + 1) *
        can.nondimPhiRHS (can.psiSeriesTrunc B₀ Bm₂ φ) (can.thetaSeriesTrunc B₀ Bm₂ φ) φ - _ -
        _ = _
    rw [nondimPhiRHS_def]; dsimp only [P, Q, remAlg, F_sc, F_c]; field_simp [haP1, hφ0]; ring
  refine Asymptotics.IsBigO.congr' ?_ h_ev.symm (Filter.EventuallyEq.refl _ _)
  have hP : P =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.congr'
      (isBigO_series_sq_one_nhdsGT Bm₂ S₂ p₂ pL pL1) ?_ (Filter.EventuallyEq.refl _ _)
    refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
    have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ); change _ = P φ
    dsimp only [P, S₂, p₂, pL, pL1]; rw [psiSeriesTrunc_def]; field_simp [hφ0]; ring
  have hQ : Q =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.congr'
      (isBigO_series_sq_one_nhdsGT (-Bm₂) (-S₂) q₂ qL qL1) ?_ (Filter.EventuallyEq.refl _ _)
    refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
    have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ); change _ = Q φ
    dsimp only [Q, S₂, q₂, qL, qL1]; rw [thetaSeriesTrunc_def]; field_simp [hφ0]
  have hP2 : (fun φ ↦ P φ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    simpa only [pow_two, one_mul] using hP.mul hP
  have hQP : (fun φ ↦ Q φ * P φ) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    simpa only [one_mul] using hQ.mul hP
  have hsc := (trig_div_pow_isBigO (2 / 15) 5 4 1 (by norm_num) fun φ hφ ↦ by
    rw [mul_comm (φ ^ 5)]; exact abs_sin_mul_cos_sub_taylor3_le φ hφ).trans
    isBigO_pow_one_to_phi_log
  have hc2 := (trig_div_pow_isBigO (1 / 10) 5 4 1 (by norm_num) fun φ hφ ↦ by
    rw [mul_comm (φ ^ 5)]; exact abs_cos_two_mul_sub_taylor4_le φ hφ).trans
    isBigO_pow_one_to_phi_log
  have hs1 := (trig_div_pow_isBigO (1 / 120) 5 4 1 (by norm_num) fun φ hφ ↦ by
    have h := abs_sin_sub_id_add_cube_div_six_le φ; rw [abs_of_pos hφ.1] at h
    rw [mul_comm (φ ^ 5)]; exact h.trans_eq (by ring)).trans
    isBigO_pow_one_to_phi_log
  have hc1 := (trig_div_pow_isBigO (1 / 320) 5 4 1 (by norm_num) fun φ hφ ↦ by
    rw [mul_comm (φ ^ 5)]; exact abs_cos_sub_taylor4_le φ hφ).trans
    isBigO_pow_one_to_phi_log
  have hs_lin : (fun φ : ℝ ↦ Real.sin φ - φ) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ * Real.log φ) := by
    refine (Asymptotics.IsBigO.of_bound 1 (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
        fun φ hφ ↦ ?_)).trans isBigO_pow_one_to_phi_log
    have hs5 := abs_sin_sub_id_add_cube_div_six_le φ; rw [abs_of_pos hφ.1] at hs5
    have h5 : φ ^ 5 ≤ φ ^ 3 := pow_le_pow_of_le_one hφ.1.le hφ.2.le (by norm_num)
    have h3 : φ ^ 3 ≤ φ ^ 1 := pow_le_pow_of_le_one hφ.1.le hφ.2.le (by norm_num)
    have h3p : 0 < φ ^ 3 / 6 := div_pos (pow_pos hφ.1 3) (by norm_num)
    change |Real.sin φ - φ| ≤ 1 * |φ ^ 1|; rw [one_mul, pow_one, abs_of_pos hφ.1]
    rw [show Real.sin φ - φ = (Real.sin φ - (φ - φ ^ 3 / 6)) - φ ^ 3 / 6 by ring]
    exact ((abs_sub _ _).trans (add_le_add hs5 (abs_of_pos h3p).le)).trans (by linarith)
  have hc_lin : (fun φ : ℝ ↦ Real.cos φ - (1 - φ ^ 2 / 2)) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ φ * Real.log φ) := by
    refine (Asymptotics.IsBigO.of_bound (1 / 24)
        (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun φ hφ ↦ ?_)).trans
        isBigO_pow_one_to_phi_log
    have h4 : φ ^ 4 ≤ φ ^ 1 := pow_le_pow_of_le_one hφ.1.le hφ.2.le (by norm_num)
    change |Real.cos φ - (1 - φ ^ 2 / 2)| ≤ (1 / 24) * |φ ^ 1|
    rw [pow_one, abs_of_pos hφ.1]; exact (abs_cos_sub_one_add_sq_div_two_le φ).trans (by linarith)
  have hremAlg : remAlg =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ * Real.log φ) := by
    have hcP0 := can.cP_pos.ne'; have hk0 := can.k_pos.ne'
    have hA0 : -can.h * pL ^ 2 - can.h * pL * qL = can.reducedAll Bm₂ := by
      dsimp only [pL, qL]; rw [PsiL0_def, ThetaL0_def, reducedAll_def]; field_simp [hcP0]; ring
    have hB_m2 : -S₁ * can.h * (pL + qL) = can.reducedAl2 Bm₂ := by
      dsimp only [S₁, pL, qL]; rw [PsiL0_def, ThetaL0_def, reducedAl2_def]; field_simp [hcP0]; ring
    have hB_m1 : 2 * S₁ * can.aP * pL - S₁ * can.cP * pL - S₁ * can.cP * qL - S₁ * can.h * pL1 -
        S₁ * can.h * qL1 - S₂ * can.h * pL - S₂ * can.h * qL = can.reducedAl1 Bm₂ := by
      dsimp only [S₁, S₂, pL, pL1, qL, qL1]
      rw [PsiL0_def, PsiL1_def, ThetaL0_def, ThetaL1_def, reducedAl1_def]; field_simp [hcP0]; ring
    have hB_0 : -(-4 * S₁ * can.aP * pL1 + 2 * S₁ * can.cP * pL1 + 2 * S₁ * can.cP * qL1 -
        7 * S₁ * can.h * pL - S₁ * can.h * qL - 4 * S₂ * can.aP * pL + 2 * S₂ * can.cP * pL +
        2 * S₂ * can.cP * qL + 2 * S₂ * can.h * pL1 + 2 * S₂ * can.h * qL1 +
        4 * can.h * p₂ * pL + 2 * can.h * p₂ * qL + 2 * can.h * pL * q₂) / 2 =
        can.reducedAl0 B₀ Bm₂ := by
      dsimp only [S₁, S₂, p₂, q₂, pL, pL1, qL, qL1]
      rw [Psi00_def, Theta00_def, PsiL0_def, PsiL1_def, ThetaL0_def, ThetaL1_def, reducedAl0_def]
      field_simp [hcP0, hk0]; ring
    have hC_m3 : S₁ ^ 2 * can.aP = can.reducedA3 Bm₂ := by dsimp only [S₁]; rw [reducedA3_def]
    have hC_m2 : -S₁ * (-3 * S₁ * can.h - 4 * S₂ * can.aP + 2 * can.h * p₂ + 2 * can.h * q₂) / 2 =
        can.reducedA2 B₀ Bm₂ := by
      dsimp only [S₁, S₂, p₂, q₂]; rw [Psi00_def, Theta00_def, reducedA2_def]
      field_simp [hcP0, hk0]; ring
    have hC_m1 : -(4 * S₁ ^ 2 * can.aP - 3 * S₁ ^ 2 * can.cP - 18 * S₁ * S₂ * can.h -
        12 * S₁ * can.aP * p₂ + 6 * S₁ * can.cP * p₂ + 6 * S₁ * can.cP * q₂ -
        6 * S₂ ^ 2 * can.aP + 6 * S₂ * can.h * p₂ + 6 * S₂ * can.h * q₂) / 6 =
        can.reducedA1 B₀ Bm₂ := by
      dsimp only [S₁, S₂, p₂, q₂]; rw [Psi00_def, Theta00_def, reducedA1_def]
      field_simp [hcP0, hk0]; ring
    have hC_0 : -(15 * S₁ ^ 2 * can.h + 32 * S₁ * S₂ * can.aP - 24 * S₁ * S₂ * can.cP -
        84 * S₁ * can.h * p₂ - 12 * S₁ * can.h * q₂ - 36 * S₂ ^ 2 * can.h -
        48 * S₂ * can.aP * p₂ + 24 * S₂ * can.cP * p₂ + 24 * S₂ * can.cP * q₂ +
        24 * can.h * p₂ ^ 2 + 24 * can.h * p₂ * q₂ + 24) / 24 = can.reducedA0 B₀ Bm₂ - 1 := by
      dsimp only [S₁, S₂, p₂, q₂]; rw [Psi00_def, Theta00_def, reducedA0_def]
      field_simp [hcP0, hk0]; ring
    let aA2 := (4 * can.aP * pL * pL1 - 4 * can.cP * pL * pL1 - 2 * can.cP * pL * qL1 - 2 * can.cP *
      pL1 * qL + 4 * can.h * pL ^ 2 + can.h * pL * qL - 2 * can.h * pL1 ^ 2 -
      2 * can.h * pL1 * qL1) / 2
    let aA3 := (-4 * can.aP * pL ^ 2 + 6 * can.aP * pL1 ^ 2 + 4 * can.cP * pL ^ 2 + can.cP * pL *
      qL - 6 * can.cP * pL1 ^ 2 - 6 * can.cP * pL1 * qL1 + 24 * can.h * pL * pL1 +
      3 * can.h * pL * qL1 + 3 * can.h * pL1 * qL) / 6
    let aA4 := -(32 * can.aP * pL * pL1 - 32 * can.cP * pL * pL1 - 4 * can.cP * pL * qL1 -
      4 * can.cP * pL1 * qL + 16 * can.h * pL ^ 2 + can.h * pL * qL - 48 * can.h * pL1 ^ 2 -
      12 * can.h * pL1 * qL1) / 24
    let aA5 := -(16 * can.aP * pL1 ^ 2 - 16 * can.cP * pL1 ^ 2 - 4 * can.cP * pL1 * qL1 +
      32 * can.h * pL * pL1 + can.h * pL * qL1 + can.h * pL1 * qL) / 24
    let aA6 := -can.h * pL1 * (16 * pL1 + qL1) / 24
    let bB1 := -(8 * S₁ * can.aP * pL - 7 * S₁ * can.cP * pL - S₁ * can.cP * qL -
      21 * S₁ * can.h * pL1 - 3 * S₁ * can.h * qL1 - 12 * S₂ * can.aP * pL1 + 6 * S₂ * can.cP *
      pL1 + 6 * S₂ * can.cP * qL1 - 21 * S₂ * can.h * pL - 3 * S₂ * can.h * qL - 12 * can.aP *
      p₂ * pL + 12 * can.cP * p₂ * pL + 6 * can.cP * p₂ * qL + 6 * can.cP * pL * q₂ +
      12 * can.h * p₂ * pL1 + 6 * can.h * p₂ * qL1 + 6 * can.h * pL1 * q₂) / 6
    let bB2 := (-32 * S₁ * can.aP * pL1 + 28 * S₁ * can.cP * pL1 + 4 * S₁ * can.cP * qL1 -
      31 * S₁ * can.h * pL - S₁ * can.h * qL - 32 * S₂ * can.aP * pL + 28 * S₂ * can.cP * pL +
      4 * S₂ * can.cP * qL + 84 * S₂ * can.h * pL1 + 12 * S₂ * can.h * qL1 + 48 * can.aP * p₂ *
      pL1 - 48 * can.cP * p₂ * pL1 - 24 * can.cP * p₂ * qL1 - 24 * can.cP * pL1 * q₂ +
      96 * can.h * p₂ * pL + 12 * can.h * p₂ * qL + 12 * can.h * pL * q₂) / 24
    let bB3 := (-31 * S₁ * can.h * pL1 - S₁ * can.h * qL1 - 32 * S₂ * can.aP * pL1 + 28 * S₂ *
      can.cP * pL1 + 4 * S₂ * can.cP * qL1 - 31 * S₂ * can.h * pL - S₂ * can.h * qL - 32 * can.aP *
      p₂ * pL + 32 * can.cP * p₂ * pL + 4 * can.cP * p₂ * qL + 4 * can.cP * pL * q₂ + 96 * can.h *
      p₂ * pL1 + 12 * can.h * p₂ * qL1 + 12 * can.h * pL1 * q₂) / 24
    let bB4 := -(31 * S₂ * can.h * pL1 + S₂ * can.h * qL1 + 32 * can.aP * p₂ * pL1 - 32 * can.cP *
      p₂ * pL1 - 4 * can.cP * p₂ * qL1 - 4 * can.cP * pL1 * q₂ + 32 * can.h * p₂ * pL +
      can.h * p₂ * qL + can.h * pL * q₂) / 24
    let bB5 := -can.h * (32 * p₂ * pL1 + p₂ * qL1 + pL1 * q₂) / 24
    let cC1 := (-15 * S₁ * S₂ * can.h - 16 * S₁ * can.aP * p₂ + 14 * S₁ * can.cP * p₂ +
      2 * S₁ * can.cP * q₂ - 8 * S₂ ^ 2 * can.aP + 6 * S₂ ^ 2 * can.cP + 42 * S₂ * can.h * p₂ +
      6 * S₂ * can.h * q₂ + 12 * can.aP * p₂ ^ 2 - 12 * can.cP * p₂ ^ 2 - 12 * can.cP * p₂ * q₂ +
      12 * can.h) / 12
    let cC2 := (-31 * S₁ * can.h * p₂ - S₁ * can.h * q₂ - 15 * S₂ ^ 2 * can.h - 32 * S₂ * can.aP *
      p₂ + 28 * S₂ * can.cP * p₂ + 4 * S₂ * can.cP * q₂ + 48 * can.h * p₂ ^ 2 +
      12 * can.h * p₂ * q₂ + 12) / 24
    let cC3 := -(31 * S₂ * can.h * p₂ + S₂ * can.h * q₂ + 16 * can.aP * p₂ ^ 2 -
      16 * can.cP * p₂ ^ 2 - 4 * can.cP * p₂ * q₂) / 24
    let cC4 := -can.h * p₂ * (16 * p₂ + q₂) / 24
    have hrem_ev : remAlg =ᶠ[𝓝[>] (0 : ℝ)] (fun φ ↦
        (0 * φ + aA2 * φ ^ 2 + aA3 * φ ^ 3 + aA4 * φ ^ 4 + aA5 * φ ^ 5 + aA6 * φ ^ 6) *
          Real.log φ ^ 2 +
        (bB1 * φ + bB2 * φ ^ 2 + bB3 * φ ^ 3 + bB4 * φ ^ 4 + bB5 * φ ^ 5 + 0 * φ ^ 6) *
          Real.log φ ^ 1 +
        (cC1 * φ + cC2 * φ ^ 2 + cC3 * φ ^ 3 + cC4 * φ ^ 4 + 0 * φ ^ 5 + 0 * φ ^ 6) *
          Real.log φ ^ 0) := by
      refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
      have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ); change remAlg φ = _
      have hsplit : remAlg φ = (A φ - can.reducedAll Bm₂) * Real.log φ ^ 2 +
          (B φ - (can.reducedAl2 Bm₂ / φ ^ 2 + can.reducedAl1 Bm₂ / φ + can.reducedAl0 B₀ Bm₂)) *
            Real.log φ +
          (C φ - (can.reducedA3 Bm₂ / φ ^ 3 + can.reducedA2 B₀ Bm₂ / φ ^ 2 +
            can.reducedA1 B₀ Bm₂ / φ + (can.reducedA0 B₀ Bm₂ - 1))) -
          aA1 * (φ * Real.log φ ^ 2) := by
        dsimp only [remAlg, A, B, C, u₀, v₀, S₁, S₂, p₂, q₂, pL, pL1, qL, qL1]
        rw [psiSeriesTrunc_def, thetaSeriesTrunc_def, reducedPerturbRHS_def]
        field_simp [hφ0]; ring
      rw [hsplit, ← hA0, ← hB_m2, ← hB_m1, ← hB_0, ← hC_m3, ← hC_m2, ← hC_m1, ← hC_0]
      dsimp only [A, B, C, F_sc, F_c, u₀, v₀, aA1, reducedSeriesLeadLogCoeff,
        aA2, aA3, aA4, aA5, aA6, bB1, bB2, bB3, bB4, bB5, cC1, cC2, cC3, cC4]
      field_simp [hφ0]; ring
    refine Asymptotics.IsBigO.congr' ?_ hrem_ev.symm (Filter.EventuallyEq.refl _ _)
    exact ((isBigO_poly6_mul_log_pow_to_phi_log 2 le_rfl 0 aA2 aA3 aA4 aA5 aA6
        (fun _ ↦ rfl)).add
      (isBigO_poly6_mul_log_pow_to_phi_log 1 (by norm_num) bB1 bB2 bB3 bB4 bB5 0
        (fun h ↦ by cases h))).add
      (isBigO_poly6_mul_log_pow_to_phi_log 0 (by norm_num) cC1 cC2 cC3 cC4 0 0
        (fun h ↦ by cases h))
  have ht1 : (fun φ ↦ (can.aP - can.cP) * P φ ^ 2 *
      ((Real.sin φ * Real.cos φ - (φ - 2 * φ ^ 3 / 3)) / φ ^ 4)) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ φ * Real.log φ) := by
    simpa only [one_mul] using (hP2.const_mul_left (can.aP - can.cP)).mul hsc
  have ht2 : (fun φ ↦ can.h * P φ ^ 2 *
      ((Real.cos (2 * φ) - (1 - 2 * φ ^ 2 + 2 * φ ^ 4 / 3)) / φ ^ 4)) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ φ * Real.log φ) := by
    simpa only [one_mul] using (hP2.const_mul_left can.h).mul hc2
  have ht3 : (fun φ ↦ can.cP * (Q φ * P φ) *
      ((Real.sin φ - (φ - φ ^ 3 / 6)) / φ ^ 4)) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ φ * Real.log φ) := by
    simpa only [one_mul] using (hQP.const_mul_left can.cP).mul hs1
  have ht4 : (fun φ ↦ can.h * (Q φ * P φ) *
      ((Real.cos φ - (1 - φ ^ 2 / 2 + φ ^ 4 / 24)) / φ ^ 4)) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ φ * Real.log φ) := by
    simpa only [one_mul] using (hQP.const_mul_left can.h).mul hc1
  exact (((((ht1.sub ht2).sub ht3).sub ht4).add (hs_lin.const_mul_left can.h)).sub hc_lin).add
    hremAlg

/-- Exact small-$\phi$ asymptotic expansion (`eq01:Phi_reduced_intermediate`) after time
rescaling by $\sqrt{a_p + 1}$: substituting `psiSeriesTrunc` and `thetaSeriesTrunc` into
`(can.aP + 1) * can.nondimPhiRHS` matches `reducedPerturbRHS - 1` up to $O(\phi (\log \phi)^2)$. -/
theorem nondimPhiRHS_seriesTrunc_isBigO (B₀ Bm₂ : ℝ) :
    (fun φ ↦ (can.aP + 1) *
        can.nondimPhiRHS (can.psiSeriesTrunc B₀ Bm₂ φ) (can.thetaSeriesTrunc B₀ Bm₂ φ) φ -
      (reducedPerturbRHS (can.reducedA3 Bm₂) (can.reducedA2 B₀ Bm₂) (can.reducedA1 B₀ Bm₂)
        (can.reducedA0 B₀ Bm₂) (can.reducedAl2 Bm₂) (can.reducedAl1 Bm₂)
        (can.reducedAl0 B₀ Bm₂) (can.reducedAll Bm₂) φ - 1))
      =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ * Real.log φ ^ 2) := by
  have hstep : (fun φ : ℝ ↦ φ * Real.log φ) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ * Real.log φ ^ 2) := by
    simpa only [pow_one] using isBigO_pow_mul_log_pow_nhdsGT (n := 1) (k := 1) le_rfl (by norm_num)
  have hsub := (nondimPhiRHS_seriesTrunc_sub_lead_isBigO can B₀ Bm₂).trans hstep
  have hlead : (fun φ : ℝ ↦ reducedSeriesLeadLogCoeff can Bm₂ * (φ * Real.log φ ^ 2)) =O[𝓝[>]
      (0 : ℝ)] (fun φ ↦ φ * Real.log φ ^ 2) :=
    (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ * Real.log φ ^ 2) (𝓝[>] (0 : ℝ))).const_mul_left _
  convert hsub.add hlead using 1
  ext φ; ring

/-- Exact $(\epsilon, \zeta)$ homogeneity (`eq01:epsilon_zeta`, `eq01:Phi_reduced`): when
$0 \le \epsilon$, $s^2 = 1$, $B_{-2} = s\sqrt{\epsilon}$, and $B_0 = \zeta\sqrt{\epsilon}$,
every coefficient in `reducedPerturbRHS` factors out $\epsilon$, with leading coefficient
`can.reducedA3 Bm₂ = ε * can.aP`. -/
theorem reducedPerturbRHS_epsilon_zeta {ε s ζ φ : ℝ} (hε : 0 ≤ ε) (hs : s ^ 2 = 1) :
    let Bm₂ := s * Real.sqrt ε; let B₀ := ζ * Real.sqrt ε
    reducedPerturbRHS (can.reducedA3 Bm₂) (can.reducedA2 B₀ Bm₂) (can.reducedA1 B₀ Bm₂)
        (can.reducedA0 B₀ Bm₂) (can.reducedAl2 Bm₂) (can.reducedAl1 Bm₂)
        (can.reducedAl0 B₀ Bm₂) (can.reducedAll Bm₂) φ =
      ε * reducedPerturbRHS can.aP (can.reducedA2 ζ s) (can.reducedA1 ζ s) (can.reducedA0 ζ s)
        (can.reducedAl2 1) (can.reducedAl1 1) (can.reducedAl0 ζ s) (can.reducedAll 1) φ ∧
      can.reducedA3 Bm₂ = ε * can.aP := by
  intro Bm₂ B₀
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε
  have hBm2_sq : Bm₂ ^ 2 = ε := by dsimp only [Bm₂]; rw [mul_pow, hs, hsq, one_mul]
  have hB0_sq : B₀ ^ 2 = ε * ζ ^ 2 := by dsimp only [B₀]; rw [mul_pow, hsq]; ring
  have hB0_Bm2 : B₀ * Bm₂ = ε * (ζ * s) := by
    dsimp only [B₀, Bm₂]
    calc (ζ * Real.sqrt ε) * (s * Real.sqrt ε) = Real.sqrt ε ^ 2 * (ζ * s) := by ring
      _ = ε * (ζ * s) := by rw [hsq]
  have ha3 : can.reducedA3 Bm₂ = ε * can.aP := by rw [reducedA3_def, hBm2_sq]
  have hal2 : can.reducedAl2 Bm₂ = ε * can.reducedAl2 1 := by
    rw [reducedAl2_def, reducedAl2_def, hBm2_sq, one_pow, mul_one]; ring
  have h1 : Bm₂ * B₀ = ε * (s * ζ) := by rw [mul_comm, hB0_Bm2, mul_comm ζ s]
  have h2 : Bm₂ ^ 2 = ε * s ^ 2 := by rw [hBm2_sq, hs, mul_one]
  have ha2 : can.reducedA2 B₀ Bm₂ = ε * can.reducedA2 ζ s := by
    rw [reducedA2_def, reducedA2_def]
    linear_combination h1 * (-12 * can.h / (6 * can.cP * can.k)) +
      h2 * (can.h * (-12 * can.aP * can.cP * can.k ^ 2 + 6 * can.cP * can.k +
        9 * can.h ^ 2 * can.k ^ 2 - 3 * can.k + 4) / (6 * can.cP * can.k))
  have hal1 : can.reducedAl1 Bm₂ = ε * can.reducedAl1 1 := by
    rw [reducedAl1_def, reducedAl1_def, hBm2_sq, one_pow, mul_one]; ring
  have ha1 : can.reducedA1 B₀ Bm₂ = ε * can.reducedA1 ζ s := by
    rw [reducedA1_def, reducedA1_def]
    linear_combination h1 * (-(-12 * can.aP * can.cP * can.k + 12 * can.cP -
        12 * can.h ^ 2 * can.k) / (6 * can.cP * can.k)) +
      h2 * (-(-6 * can.aP * can.cP * can.h ^ 2 * can.k ^ 3 + 4 * can.aP * can.cP * can.k +
        6 * can.cP * can.h ^ 2 * can.k ^ 2 + 3 * can.cP * can.k - 4 * can.cP +
        9 * can.h ^ 4 * can.k ^ 3 - 3 * can.h ^ 2 * can.k ^ 2 + 4 * can.h ^ 2 * can.k) /
        (6 * can.cP * can.k))
  have hall : can.reducedAll Bm₂ = ε * can.reducedAll 1 := by
    rw [reducedAll_def, reducedAll_def, hBm2_sq, one_pow, mul_one]; ring
  have hal0 : can.reducedAl0 B₀ Bm₂ = ε * can.reducedAl0 ζ s := by
    rw [reducedAl0_def, reducedAl0_def]
    linear_combination h1 * (-can.h * (can.h ^ 2 * can.k - 1) * (-24) / (12 * can.cP)) +
      h2 * (-can.h * (can.h ^ 2 * can.k - 1) * (-8 * can.aP * can.cP * can.k ^ 2 +
        15 * can.cP * can.k + 21 * can.h ^ 2 * can.k ^ 2 - 3 * can.k + 10) / (12 * can.cP))
  have ha0 : can.reducedA0 B₀ Bm₂ = ε * can.reducedA0 ζ s := by
    rw [reducedA0_def, reducedA0_def]
    linear_combination hB0_sq * (can.h * (-48) / (24 * can.cP * can.k)) +
      hB0_Bm2 * (can.h * (-48 * can.aP * can.cP * can.k ^ 2 + 108 * can.cP * can.k +
        36 * can.h ^ 2 * can.k ^ 2 - 12 * can.k + 40) / (24 * can.cP * can.k)) +
      h2 * (can.h * (32 * can.aP * can.cP * can.k ^ 2 - 12 * can.cP ^ 2 * can.k ^ 2 +
        12 * can.cP * can.k ^ 2 - 25 * can.cP * can.k - 18 * can.h ^ 2 * can.k ^ 2 +
        6 * can.k - 8) / (24 * can.cP * can.k))
  refine ⟨?_, ha3⟩
  rw [reducedPerturbRHS_def, reducedPerturbRHS_def, ha3, hal2, ha2, hal1, ha1, hall, hal0, ha0]
  ring

/-- Time-rescaling equivalence (`main.tex` line 683): for
$\phi_{\mathrm{red}}(\tau) = \phi(\sqrt{a_p + 1}\,\tau)$,
$\phi_{\mathrm{red}}''(\tau) = (a_p + 1)\,\mathrm{nondimPhiRHS}(\Psi, \Theta,
\phi_{\mathrm{red}}(\tau))$
iff $\phi''(\sqrt{a_p + 1}\,\tau) = \mathrm{nondimPhiRHS}(\Psi, \Theta, \phi(\sqrt{a_p +
1}\,\tau))$.
-/
theorem time_rescaled_phi_ode_iff (φ : ℝ → ℝ) (Ψ Θ τ : ℝ) :
    let σ := Real.sqrt (can.aP + 1); let φRed := fun u ↦ φ (σ * u)
    deriv (deriv φRed) τ = (can.aP + 1) * can.nondimPhiRHS Ψ Θ (φRed τ) ↔
      deriv (deriv φ) (σ * τ) = can.nondimPhiRHS Ψ Θ (φ (σ * τ)) := by
  intro σ φRed
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith [can.aP_pos])
  have hσ2 : σ ^ 2 = can.aP + 1 := Real.sq_sqrt (by linarith [can.aP_pos])
  have hd1 : deriv φRed = fun u ↦ σ * deriv φ (σ * u) := by
    ext u; simpa only [one_mul, add_zero] using deriv_const_mul_affine 1 σ 0 hσ_pos.ne' φ u
  have hd2 : deriv (deriv φRed) τ = (can.aP + 1) * deriv (deriv φ) (σ * τ) := by
    rw [hd1]; have h := deriv_const_mul_affine σ σ 0 hσ_pos.ne' (deriv φ) τ
    simp only [add_zero] at h; rw [h, show σ * σ = σ ^ 2 by ring, hσ2]
  rw [hd2]; exact mul_right_inj' (by linarith [can.aP_pos])

/-- The $\epsilon = 0$ ($B_0 = B_{-2} = 0$) limit of `reducedPerturbRHS - 1` reduces to $-1$
(`main.tex` line 687). -/
@[simp, grind =]
theorem reducedPerturbRHS_zero_zero (φ : ℝ) :
    reducedPerturbRHS (can.reducedA3 0) (can.reducedA2 0 0) (can.reducedA1 0 0)
        (can.reducedA0 0 0) (can.reducedAl2 0) (can.reducedAl1 0) (can.reducedAl0 0 0)
        (can.reducedAll 0) φ - 1 = -1 := by
  simp [reducedPerturbRHS_def, reducedA3_def, reducedAl2_def, reducedA2_def, reducedAl1_def,
    reducedA1_def, reducedAll_def, reducedAl0_def, reducedA0_def]

end ReducedEquation

/-! ### Appendix D Coefficients and `benchmarkCan` Discrepancies -/

section AppendixDCoefficients

variable (can : RockingCan)

/-- Printed Appendix D coefficient $a_3$ (`appendix.tex` line 90). -/
def printedAppDA3 (Bm₂ : ℝ) : ℝ := Bm₂ ^ 2 * can.aP
theorem printedAppDA3_def (Bm₂ : ℝ) : can.printedAppDA3 Bm₂ = Bm₂ ^ 2 * can.aP := by rfl

/-- Printed Appendix D coefficient $a_{l2}$ (`appendix.tex` line 112). -/
def printedAppDAl2 (Bm₂ : ℝ) : ℝ := can.h * Bm₂ ^ 2 * (can.h ^ 2 * can.k - 1) / can.cP
theorem printedAppDAl2_def (Bm₂ : ℝ) :
    can.printedAppDAl2 Bm₂ = can.h * Bm₂ ^ 2 * (can.h ^ 2 * can.k - 1) / can.cP := by rfl

/-- Printed Appendix D coefficient $a_2$ (`appendix.tex` lines 91–93). -/
def printedAppDA2 (B₀ Bm₂ : ℝ) : ℝ := -2 * (can.h * ((-1 / 3 + (-(3 / 4) * can.h ^ 2 +
  can.aP * can.cP) * can.k ^ 2 + (-can.cP / 2 + 1 / 4) * can.k) * Bm₂ + B₀) * Bm₂) /
  (can.k * can.cP)
theorem printedAppDA2_def (B₀ Bm₂ : ℝ) : can.printedAppDA2 B₀ Bm₂ = -2 * (can.h * ((-1 / 3 +
    (-(3 / 4) * can.h ^ 2 + can.aP * can.cP) * can.k ^ 2 + (-can.cP / 2 + 1 / 4) * can.k) *
    Bm₂ + B₀) * Bm₂) / (can.k * can.cP) := by rfl

/-- Printed Appendix D coefficient $a_{l1}$ (`appendix.tex` line 113). -/
def printedAppDAl1 (Bm₂ : ℝ) : ℝ := -(can.h ^ 2 * can.k - 1) * Bm₂ ^ 2 * (can.aP * can.k - 1)
theorem printedAppDAl1_def (Bm₂ : ℝ) :
    can.printedAppDAl1 Bm₂ = -(can.h ^ 2 * can.k - 1) * Bm₂ ^ 2 * (can.aP * can.k - 1) := by rfl

/-- Printed Appendix D coefficient $a_1$ (`appendix.tex` lines 94–98). -/
def printedAppDA1 (B₀ Bm₂ : ℝ) : ℝ := 2 / (can.k * can.cP) * ((((1 / 3 + 1 / 2 * can.h ^ 2 *
  can.k ^ 3 * can.aP - 1 / 4 * can.k ^ 2 * can.h ^ 2 + (-can.aP / 3 - 1 / 4) * can.k) * Bm₂ +
  B₀ * (can.aP * can.k - 1)) * can.cP - Bm₂ * can.h ^ 2 * can.k ^ 2 * (can.h ^ 2 * can.k - 1)) *
  Bm₂)
theorem printedAppDA1_def (B₀ Bm₂ : ℝ) : can.printedAppDA1 B₀ Bm₂ = 2 / (can.k * can.cP) *
    ((((1 / 3 + 1 / 2 * can.h ^ 2 * can.k ^ 3 * can.aP - 1 / 4 * can.k ^ 2 * can.h ^ 2 +
      (-can.aP / 3 - 1 / 4) * can.k) * Bm₂ + B₀ * (can.aP * can.k - 1)) * can.cP -
      Bm₂ * can.h ^ 2 * can.k ^ 2 * (can.h ^ 2 * can.k - 1)) * Bm₂) := by rfl

/-- Printed Appendix D coefficient $a_{ll}$ (`appendix.tex` line 117). -/
def printedAppDAll (Bm₂ : ℝ) : ℝ :=
  -can.h * can.k * (can.h ^ 2 * can.k - 1) ^ 2 * Bm₂ ^ 2 / (2 * can.cP)
theorem printedAppDAll_def (Bm₂ : ℝ) : can.printedAppDAll Bm₂ =
    -can.h * can.k * (can.h ^ 2 * can.k - 1) ^ 2 * Bm₂ ^ 2 / (2 * can.cP) := by rfl

/-- Printed Appendix D coefficient $a_{l0}$ (`appendix.tex` lines 114–116). -/
def printedAppDAl0 (B₀ Bm₂ : ℝ) : ℝ := 2 * (can.h * (can.h ^ 2 * can.k - 1) * Bm₂ / can.cP *
  ((-5 / 12 + (-(3 / 4) * can.h ^ 2 + 1 / 3 * can.aP * can.cP) * can.k ^ 2 +
    (-can.cP / 2 + 1 / 4) * can.k) * Bm₂ + B₀))
theorem printedAppDAl0_def (B₀ Bm₂ : ℝ) : can.printedAppDAl0 B₀ Bm₂ = 2 * (can.h *
    (can.h ^ 2 * can.k - 1) * Bm₂ / can.cP * ((-5 / 12 + (-(3 / 4) * can.h ^ 2 +
    1 / 3 * can.aP * can.cP) * can.k ^ 2 + (-can.cP / 2 + 1 / 4) * can.k) * Bm₂ + B₀)) := by rfl

/-- Printed Appendix D coefficient $a_0$ (`appendix.tex` lines 99–111, interpreting `B` at
line 101 as $B_{-2}$). -/
def printedAppDA0 (B₀ Bm₂ : ℝ) : ℝ := 1 / (2880 * can.k * can.cP) * ((-125 * can.cP * can.k ^ 5 +
  1440 * can.k ^ 4) * Bm₂ ^ 2 * can.h ^ 5 - 120 * can.k ^ 2 * Bm₂ * ((34 - 32 * can.cP *
  can.k ^ 2 / 3 * (can.aP + 11 / 128) + (293 * can.cP / 12 + 36) * can.k) * Bm₂ +
  B₀ * (can.k * can.cP - 84)) * can.h ^ 3 + ((-960 + (135 - 3200 * can.aP) * can.cP * can.k ^ 3 +
  (5850 + 1280 * can.aP) * can.cP * can.k ^ 2 + (720 - 1032 * can.cP) * can.k) * Bm₂ ^ 2 -
  3840 * (-5 / 4 + can.cP * (can.aP + 3 / 32) * can.k ^ 2 + (-27 * can.cP / 16 + 3 / 8) * can.k) *
  B₀ * Bm₂ - 5760 * B₀ ^ 2) * can.h)
theorem printedAppDA0_def (B₀ Bm₂ : ℝ) : can.printedAppDA0 B₀ Bm₂ = 1 / (2880 * can.k * can.cP) *
    ((-125 * can.cP * can.k ^ 5 + 1440 * can.k ^ 4) * Bm₂ ^ 2 * can.h ^ 5 - 120 * can.k ^ 2 *
      Bm₂ * ((34 - 32 * can.cP * can.k ^ 2 / 3 * (can.aP + 11 / 128) +
      (293 * can.cP / 12 + 36) * can.k) * Bm₂ + B₀ * (can.k * can.cP - 84)) * can.h ^ 3 +
      ((-960 + (135 - 3200 * can.aP) * can.cP * can.k ^ 3 + (5850 + 1280 * can.aP) * can.cP *
      can.k ^ 2 + (720 - 1032 * can.cP) * can.k) * Bm₂ ^ 2 - 3840 * (-5 / 4 + can.cP *
      (can.aP + 3 / 32) * can.k ^ 2 + (-27 * can.cP / 16 + 3 / 8) * can.k) * B₀ * Bm₂ -
      5760 * B₀ ^ 2) * can.h) := by rfl

/-- Exact match `reducedA3 = printedAppDA3`. -/
theorem reducedA3_eq_printedAppDA3 (Bm₂ : ℝ) : can.reducedA3 Bm₂ = can.printedAppDA3 Bm₂ := by rfl
/-- Exact match `reducedAl2 = printedAppDAl2`. -/
theorem reducedAl2_eq_printedAppDAl2 (Bm₂ : ℝ) : can.reducedAl2 Bm₂ = can.printedAppDAl2 Bm₂ := by
  rfl
/-- Exact match `reducedA2 = printedAppDA2`. -/
theorem reducedA2_eq_printedAppDA2 (B₀ Bm₂ : ℝ) :
    can.reducedA2 B₀ Bm₂ = can.printedAppDA2 B₀ Bm₂ := by
      rw [reducedA2_def, printedAppDA2_def]; ring
/-- Exact match `reducedAl1 = printedAppDAl1`. -/
theorem reducedAl1_eq_printedAppDAl1 (Bm₂ : ℝ) : can.reducedAl1 Bm₂ = can.printedAppDAl1 Bm₂ := by
  rfl
/-- Exact match `reducedAll = printedAppDAll`. -/
theorem reducedAll_eq_printedAppDAll (Bm₂ : ℝ) : can.reducedAll Bm₂ = can.printedAppDAll Bm₂ := by
  rfl

/-- First-order $O(\phi)$ coefficient of $\Psi$ in the full Frobenius series. -/
def fullFrobPsi1 (B₀ Bm₂ : ℝ) : ℝ := B₀ * can.h * can.k / 3 +
  Bm₂ * (2 * can.h ^ 3 * can.k ^ 3 - 5 * can.h * can.k ^ 2 - 4 * can.h * can.k) / 9
theorem fullFrobPsi1_def (B₀ Bm₂ : ℝ) : can.fullFrobPsi1 B₀ Bm₂ = B₀ * can.h * can.k / 3 +
    Bm₂ * (2 * can.h ^ 3 * can.k ^ 3 - 5 * can.h * can.k ^ 2 - 4 * can.h * can.k) / 9 := by rfl
/-- First-order $O(\phi)$ coefficient of $\Theta$ in the full Frobenius series. -/
def fullFrobTheta1 (B₀ Bm₂ : ℝ) : ℝ := (-6 * B₀ * can.cP * can.h * can.k + 36 * B₀ * can.h -
  4 * Bm₂ * can.cP * can.h ^ 3 * can.k ^ 3 + 10 * Bm₂ * can.cP * can.h * can.k ^ 2 -
  Bm₂ * can.cP * can.h * can.k + 9 * Bm₂ * can.h ^ 3 * can.k ^ 2 - 27 * Bm₂ * can.h * can.k -
  12 * Bm₂ * can.h) / (18 * can.cP)
theorem fullFrobTheta1_def (B₀ Bm₂ : ℝ) : can.fullFrobTheta1 B₀ Bm₂ =
    (-6 * B₀ * can.cP * can.h * can.k + 36 * B₀ * can.h -
      4 * Bm₂ * can.cP * can.h ^ 3 * can.k ^ 3 + 10 * Bm₂ * can.cP * can.h * can.k ^ 2 -
      Bm₂ * can.cP * can.h * can.k + 9 * Bm₂ * can.h ^ 3 * can.k ^ 2 - 27 * Bm₂ * can.h * can.k -
      12 * Bm₂ * can.h) / (18 * can.cP) := by rfl
/-- Coefficient of $\phi^2 \log \phi$ in $\Psi$ in the full Frobenius series. -/
def fullFrobPsiL2 (Bm₂ : ℝ) : ℝ := Bm₂ * (-can.h ^ 4 * can.k ^ 4 / 48 -
  can.h ^ 2 * can.k ^ 3 / 24 - can.h ^ 2 * can.k ^ 2 / 8 + can.k ^ 2 / 16 + can.k / 8)
theorem fullFrobPsiL2_def (Bm₂ : ℝ) : can.fullFrobPsiL2 Bm₂ = Bm₂ * (-can.h ^ 4 * can.k ^ 4 / 48 -
    can.h ^ 2 * can.k ^ 3 / 24 - can.h ^ 2 * can.k ^ 2 / 8 + can.k ^ 2 / 16 + can.k / 8) := by
  rfl
/-- Coefficient of $\phi^2 \log \phi$ in $\Theta$ in the full Frobenius series. -/
def fullFrobThetaL2 (Bm₂ : ℝ) : ℝ := Bm₂ * (can.cP * can.h ^ 4 * can.k ^ 4 +
  2 * can.cP * can.h ^ 2 * can.k ^ 3 - 6 * can.cP * can.h ^ 2 * can.k ^ 2 - 3 * can.cP * can.k ^ 2 +
  6 * can.cP * can.k - 12 * can.h ^ 4 * can.k ^ 3 + 12 * can.k) / (48 * can.cP)
theorem fullFrobThetaL2_def (Bm₂ : ℝ) : can.fullFrobThetaL2 Bm₂ =
    Bm₂ * (can.cP * can.h ^ 4 * can.k ^ 4 + 2 * can.cP * can.h ^ 2 * can.k ^ 3 -
      6 * can.cP * can.h ^ 2 * can.k ^ 2 - 3 * can.cP * can.k ^ 2 + 6 * can.cP * can.k -
      12 * can.h ^ 4 * can.k ^ 3 + 12 * can.k) / (48 * can.cP) := by rfl
/-- Second-order $O(\phi^2)$ coefficient of $\Psi$ in the full Frobenius series ($q_2 = 0$). -/
def fullFrobPsi2 (B₀ Bm₂ : ℝ) : ℝ := (120 * B₀ * can.h ^ 2 * can.k ^ 2 + 360 * B₀ * can.k +
  720 * B₀ + 125 * Bm₂ * can.h ^ 4 * can.k ^ 4 - 110 * Bm₂ * can.h ^ 2 * can.k ^ 3 +
  50 * Bm₂ * can.h ^ 2 * can.k ^ 2 - 135 * Bm₂ * can.k ^ 2 - 90 * Bm₂ * can.k - 48 * Bm₂) / 2880
theorem fullFrobPsi2_def (B₀ Bm₂ : ℝ) : can.fullFrobPsi2 B₀ Bm₂ =
    (120 * B₀ * can.h ^ 2 * can.k ^ 2 + 360 * B₀ * can.k + 720 * B₀ +
      125 * Bm₂ * can.h ^ 4 * can.k ^ 4 - 110 * Bm₂ * can.h ^ 2 * can.k ^ 3 +
      50 * Bm₂ * can.h ^ 2 * can.k ^ 2 - 135 * Bm₂ * can.k ^ 2 - 90 * Bm₂ * can.k -
      48 * Bm₂) / 2880 := by rfl
/-- Second-order $O(\phi^2)$ coefficient of $\Theta$ in the full Frobenius series ($q_2 = 0$). -/
def fullFrobTheta2 (B₀ Bm₂ : ℝ) : ℝ := (-120 * B₀ * can.cP * can.h ^ 2 * can.k ^ 2 -
  360 * B₀ * can.cP * can.k + 720 * B₀ * can.cP + 1440 * B₀ * can.h ^ 2 * can.k + 1440 * B₀ -
  125 * Bm₂ * can.cP * can.h ^ 4 * can.k ^ 4 + 110 * Bm₂ * can.cP * can.h ^ 2 * can.k ^ 3 -
  50 * Bm₂ * can.cP * can.h ^ 2 * can.k ^ 2 + 135 * Bm₂ * can.cP * can.k ^ 2 +
  90 * Bm₂ * can.cP * can.k - 72 * Bm₂ * can.cP + 1080 * Bm₂ * can.h ^ 4 * can.k ^ 3 -
  2160 * Bm₂ * can.h ^ 2 * can.k ^ 2 - 720 * Bm₂ * can.h ^ 2 * can.k - 360 * Bm₂ * can.k -
  240 * Bm₂) / (2880 * can.cP)
theorem fullFrobTheta2_def (B₀ Bm₂ : ℝ) : can.fullFrobTheta2 B₀ Bm₂ =
    (-120 * B₀ * can.cP * can.h ^ 2 * can.k ^ 2 - 360 * B₀ * can.cP * can.k + 720 * B₀ * can.cP +
      1440 * B₀ * can.h ^ 2 * can.k + 1440 * B₀ - 125 * Bm₂ * can.cP * can.h ^ 4 * can.k ^ 4 +
      110 * Bm₂ * can.cP * can.h ^ 2 * can.k ^ 3 - 50 * Bm₂ * can.cP * can.h ^ 2 * can.k ^ 2 +
      135 * Bm₂ * can.cP * can.k ^ 2 + 90 * Bm₂ * can.cP * can.k - 72 * Bm₂ * can.cP +
      1080 * Bm₂ * can.h ^ 4 * can.k ^ 3 - 2160 * Bm₂ * can.h ^ 2 * can.k ^ 2 -
      720 * Bm₂ * can.h ^ 2 * can.k - 360 * Bm₂ * can.k - 240 * Bm₂) / (2880 * can.cP) := by rfl

/-- Coefficient $a_1$ obtained from the full $O(\phi^2)$ Frobenius expansion. -/
def fullFrobA1 (B₀ Bm₂ : ℝ) : ℝ :=
  can.reducedA1 B₀ Bm₂ - Bm₂ * can.h * (can.fullFrobPsi1 B₀ Bm₂ + can.fullFrobTheta1 B₀ Bm₂)
theorem fullFrobA1_def (B₀ Bm₂ : ℝ) : can.fullFrobA1 B₀ Bm₂ = can.reducedA1 B₀ Bm₂ -
    Bm₂ * can.h * (can.fullFrobPsi1 B₀ Bm₂ + can.fullFrobTheta1 B₀ Bm₂) := by rfl

/-- Coefficient $a_{l0}$ obtained from the full $O(\phi^2)$ Frobenius expansion. -/
def fullFrobAl0 (B₀ Bm₂ : ℝ) : ℝ :=
  can.reducedAl0 B₀ Bm₂ - Bm₂ * can.h * (can.fullFrobPsiL2 Bm₂ + can.fullFrobThetaL2 Bm₂)
theorem fullFrobAl0_def (B₀ Bm₂ : ℝ) : can.fullFrobAl0 B₀ Bm₂ = can.reducedAl0 B₀ Bm₂ -
    Bm₂ * can.h * (can.fullFrobPsiL2 Bm₂ + can.fullFrobThetaL2 Bm₂) := by rfl

/-- Coefficient $a_0$ obtained from the full $O(\phi^2)$ Frobenius expansion ($q_2 = 0$). -/
def fullFrobA0 (B₀ Bm₂ : ℝ) : ℝ := can.reducedA0 B₀ Bm₂ - Bm₂ * can.h * (can.fullFrobPsi2 B₀ Bm₂ +
  can.fullFrobTheta2 B₀ Bm₂) + Bm₂ * can.h ^ 2 * can.k * (can.fullFrobPsi1 B₀ Bm₂ +
  can.fullFrobTheta1 B₀ Bm₂) + Bm₂ * (2 * (can.aP - can.cP) * can.fullFrobPsi1 B₀ Bm₂ -
  can.cP * (can.fullFrobTheta1 B₀ Bm₂ - can.fullFrobPsi1 B₀ Bm₂))
theorem fullFrobA0_def (B₀ Bm₂ : ℝ) : can.fullFrobA0 B₀ Bm₂ = can.reducedA0 B₀ Bm₂ -
    Bm₂ * can.h * (can.fullFrobPsi2 B₀ Bm₂ + can.fullFrobTheta2 B₀ Bm₂) + Bm₂ * can.h ^ 2 *
    can.k * (can.fullFrobPsi1 B₀ Bm₂ + can.fullFrobTheta1 B₀ Bm₂) + Bm₂ *
    (2 * (can.aP - can.cP) * can.fullFrobPsi1 B₀ Bm₂ -
    can.cP * (can.fullFrobTheta1 B₀ Bm₂ - can.fullFrobPsi1 B₀ Bm₂)) := by rfl

/-- The full $O(\phi^2)$ Frobenius coefficient `fullFrobA1` equals `printedAppDA1` identically. -/
theorem fullFrobA1_eq_printedAppDA1 (B₀ Bm₂ : ℝ) :
    can.fullFrobA1 B₀ Bm₂ = can.printedAppDA1 B₀ Bm₂ := by
  have hcP0 := can.cP_pos.ne'; have hk0 := can.k_pos.ne'
  rw [fullFrobA1_def, reducedA1_def, fullFrobPsi1_def, fullFrobTheta1_def, printedAppDA1_def]
  field_simp [hcP0, hk0]; ring

/-- The full $O(\phi^2)$ Frobenius coefficient `fullFrobAl0` equals `printedAppDAl0` identically. -/
theorem fullFrobAl0_eq_printedAppDAl0 (B₀ Bm₂ : ℝ) :
    can.fullFrobAl0 B₀ Bm₂ = can.printedAppDAl0 B₀ Bm₂ := by
  have hcP0 := can.cP_pos.ne'
  rw [fullFrobAl0_def, reducedAl0_def, fullFrobPsiL2_def, fullFrobThetaL2_def, printedAppDAl0_def]
  field_simp [hcP0]; ring

end AppendixDCoefficients

end RockingCan

/-- Counterexample to `main.tex` line 681 (`eq01:Phi_reduced_intermediate`): on
`RockingCan.benchmarkCan` with $B_0 = 0$ and $B_{-2} = 1$, the remainder has a nonzero
$\phi (\log \phi)^2$ term and is not $O(\phi \log \phi)$ as $\phi \to 0^+$. -/
theorem nondimPhiRHS_seriesTrunc_not_isBigO_log_benchmark :
    let can := RockingCan.benchmarkCan
    ¬ ((fun φ ↦ (can.aP + 1) *
          can.nondimPhiRHS (can.psiSeriesTrunc 0 1 φ) (can.thetaSeriesTrunc 0 1 φ) φ -
        (reducedPerturbRHS (can.reducedA3 1) (can.reducedA2 0 1) (can.reducedA1 0 1)
          (can.reducedA0 0 1) (can.reducedAl2 1) (can.reducedAl1 1)
          (can.reducedAl0 0 1) (can.reducedAll 1) φ - 1))
      =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ * Real.log φ)) := by
  intro can hf
  have hsub := RockingCan.nondimPhiRHS_seriesTrunc_sub_lead_isBigO can 0 1
  let c := RockingCan.reducedSeriesLeadLogCoeff can 1
  have hlead_mul : (fun φ ↦ c * (φ * Real.log φ ^ 2)) =O[𝓝[>]
      (0 : ℝ)] (fun φ ↦ φ * Real.log φ) := by
    convert hf.sub hsub using 1; ext φ; ring
  have hne : c ≠ 0 := by
    dsimp only [c, RockingCan.reducedSeriesLeadLogCoeff, can]
    rw [RockingCan.PsiL0_def, RockingCan.PsiL1_def, RockingCan.ThetaL0_def, RockingCan.ThetaL1_def,
      RockingCan.k_def, RockingCan.aP_def, RockingCan.cP_def, RockingCan.a_def, RockingCan.c_def,
      RockingCan.h_def]
    simp; norm_num
  have hbig : (fun φ : ℝ ↦ φ * Real.log φ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ * Real.log φ) := by
    simpa [hne] using hlead_mul.const_mul_left c⁻¹
  rcases hbig.bound with ⟨C, hC⟩
  rcases Metric.mem_nhdsWithin_iff.mp hC with ⟨δ, hδ, hsub_ball⟩
  let φ : ℝ := min (δ / 2) (Real.exp (-(max C 0 + 1)))
  have hφ_pos : 0 < φ := lt_min (by linarith) (Real.exp_pos _)
  have hφ_lt : φ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hφ_mem : φ ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
    ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos hφ_pos]; exact hφ_lt),
      hφ_pos⟩
  have hbound := hsub_ball hφ_mem
  have hφ_exp : φ ≤ Real.exp (-(max C 0 + 1)) := min_le_right _ _
  have hlog_le : Real.log φ ≤ -(max C 0 + 1) :=
    (Real.log_le_log hφ_pos hφ_exp).trans_eq (Real.log_exp _)
  have hneg_log : max C 0 + 1 ≤ -Real.log φ := by linarith
  have hpos_nl : 0 < -Real.log φ := by linarith [le_max_right C 0]
  have hC_lt : C < -Real.log φ := by linarith [le_max_left C 0]
  have h1 : |φ * Real.log φ ^ 2| = (φ * (-Real.log φ)) * (-Real.log φ) := by
    rw [abs_mul, abs_of_pos hφ_pos, abs_pow, abs_of_neg (by linarith)]; ring
  have h2 : |φ * Real.log φ| = φ * (-Real.log φ) := by
    rw [abs_mul, abs_of_pos hφ_pos, abs_of_neg (by linarith)]
  change |φ * Real.log φ ^ 2| ≤ C * |φ * Real.log φ| at hbound
  rw [h1, h2] at hbound
  have hmul_pos : 0 < φ * (-Real.log φ) := mul_pos hφ_pos hpos_nl
  nlinarith

/-- Discrepancy on `benchmarkCan` ($B_0 = 0, B_{-2} = 1$): `printedAppDA1` disagrees with
`reducedA1`. -/
theorem printedAppDA1_ne_reducedA1_benchmark :
    RockingCan.benchmarkCan.printedAppDA1 0 1 ≠ RockingCan.benchmarkCan.reducedA1 0 1 := by
  rw [RockingCan.printedAppDA1_def, RockingCan.reducedA1_def, RockingCan.k_def, RockingCan.aP_def,
    RockingCan.cP_def, RockingCan.a_def, RockingCan.c_def, RockingCan.h_def]; simp; norm_num

/-- Discrepancy on `benchmarkCan` ($B_0 = 0, B_{-2} = 1$): `printedAppDAl0` disagrees with
`reducedAl0`. -/
theorem printedAppDAl0_ne_reducedAl0_benchmark :
    RockingCan.benchmarkCan.printedAppDAl0 0 1 ≠ RockingCan.benchmarkCan.reducedAl0 0 1 := by
  rw [RockingCan.printedAppDAl0_def, RockingCan.reducedAl0_def, RockingCan.k_def, RockingCan.aP_def,
    RockingCan.cP_def, RockingCan.a_def, RockingCan.c_def, RockingCan.h_def]; simp; norm_num

/-- Discrepancy on `benchmarkCan` ($B_0 = 0, B_{-2} = 1$): `printedAppDA0` disagrees with
`reducedA0`. -/
theorem printedAppDA0_ne_reducedA0_benchmark :
    RockingCan.benchmarkCan.printedAppDA0 0 1 ≠ RockingCan.benchmarkCan.reducedA0 0 1 := by
  rw [RockingCan.printedAppDA0_def, RockingCan.reducedA0_def, RockingCan.k_def, RockingCan.aP_def,
    RockingCan.cP_def, RockingCan.a_def, RockingCan.c_def, RockingCan.h_def]; simp; norm_num

/-- Discrepancy on `benchmarkCan` ($B_0 = 0, B_{-2} = 1$): `printedAppDA0` also disagrees with
`fullFrobA0` (because `printedAppDA0` drops $\Theta_2$ while retaining $\Psi_2$). -/
theorem printedAppDA0_ne_fullFrobA0_benchmark :
    RockingCan.benchmarkCan.printedAppDA0 0 1 ≠ RockingCan.benchmarkCan.fullFrobA0 0 1 := by
  rw [RockingCan.printedAppDA0_def, RockingCan.fullFrobA0_def, RockingCan.reducedA0_def,
    RockingCan.fullFrobPsi2_def, RockingCan.fullFrobTheta2_def, RockingCan.fullFrobPsi1_def,
    RockingCan.fullFrobTheta1_def, RockingCan.k_def, RockingCan.aP_def, RockingCan.cP_def,
    RockingCan.a_def, RockingCan.c_def, RockingCan.h_def]; simp; norm_num

/-! ### Appendix E: Hamiltonian System, Conservation, Discrepancies, and $\epsilon = 0$ Period -/

section AppendixEHamiltonian

/-- Exact planar Hamiltonian $\mathcal{H}(\Phi, \phi)$ for `eq01:Phi_reduced`. -/
def reducedHamiltonian (ε a3 a2 a1 a0 al2 al1 al0 all Φ φ : ℝ) : ℝ :=
  Φ ^ 2 / 2 + φ - ε * (-a3 / (2 * φ ^ 2) - al2 * (Real.log φ + 1) / φ - a2 / φ +
    al1 * Real.log φ ^ 2 / 2 + a1 * Real.log φ + all * φ * (Real.log φ ^ 2 - 2 * Real.log φ + 2) +
    al0 * φ * (Real.log φ - 1) + a0 * φ)
theorem reducedHamiltonian_def (ε a3 a2 a1 a0 al2 al1 al0 all Φ φ : ℝ) :
    reducedHamiltonian ε a3 a2 a1 a0 al2 al1 al0 all Φ φ = Φ ^ 2 / 2 + φ - ε * (-a3 / (2 * φ ^ 2) -
      al2 * (Real.log φ + 1) / φ - a2 / φ + al1 * Real.log φ ^ 2 / 2 + a1 * Real.log φ +
      all * φ * (Real.log φ ^ 2 - 2 * Real.log φ + 2) + al0 * φ * (Real.log φ - 1) + a0 * φ) := by
  rfl

private lemma hasDerivAt_reducedHamiltonian_potential (a3 a2 a1 a0 al2 al1 al0 all : ℝ)
    {φ : ℝ} (hφ : 0 < φ) :
    HasDerivAt (fun x : ℝ ↦ -a3 / (2 * x ^ 2) - al2 * (Real.log x + 1) / x - a2 / x +
        al1 * Real.log x ^ 2 / 2 + a1 * Real.log x +
        all * x * (Real.log x ^ 2 - 2 * Real.log x + 2) + al0 * x * (Real.log x - 1) + a0 * x)
      (reducedPerturbRHS a3 a2 a1 a0 al2 al1 al0 all φ) φ := by
  have hφ0 := hφ.ne'; have hlog := Real.hasDerivAt_log hφ0; have hinv := hasDerivAt_inv hφ0
  have ht1 : HasDerivAt (fun x : ℝ ↦ -a3 / (2 * x ^ 2)) (a3 / φ ^ 3) φ := by
    have h := (hasDerivAt_inv_pow_loc (n := 2) hφ0).const_mul (-a3 / 2)
    rw [show (fun x : ℝ ↦ -a3 / (2 * x ^ 2)) = fun x : ℝ ↦ (-a3 / 2) * (x ^ 2)⁻¹ by ext x; ring]
    refine h.congr_deriv ?_; field_simp [hφ0]; ring
  have ht2 : HasDerivAt (fun x : ℝ ↦ -al2 * (Real.log x + 1) / x) (al2 * Real.log φ / φ ^ 2) φ := by
    have h := ((hlog.add_const 1).mul hinv).const_mul (-al2)
    rw [show (fun x : ℝ ↦ -al2 * (Real.log x + 1) / x) =
        fun x : ℝ ↦ (-al2) * ((Real.log x + 1) * x⁻¹) by ext x; ring]
    refine h.congr_deriv ?_; field_simp [hφ0]; ring
  have ht3 : HasDerivAt (fun x : ℝ ↦ -a2 / x) (a2 / φ ^ 2) φ := by
    have h := hinv.const_mul (-a2)
    rw [show (fun x : ℝ ↦ -a2 / x) = fun x : ℝ ↦ (-a2) * x⁻¹ by ext x; ring]
    refine h.congr_deriv ?_; field_simp [hφ0]
  have ht4 : HasDerivAt (fun x : ℝ ↦ al1 * Real.log x ^ 2 / 2) (al1 * Real.log φ / φ) φ := by
    have h := ((hlog.pow 2).div_const 2).const_mul al1
    rw [show (fun x : ℝ ↦ al1 * Real.log x ^ 2 / 2) = fun x : ℝ ↦ al1 * (Real.log x ^ 2 / 2) by
      ext x; ring]
    refine h.congr_deriv ?_; field_simp [hφ0]; ring
  have ht5 : HasDerivAt (fun x : ℝ ↦ a1 * Real.log x) (a1 / φ) φ := hlog.const_mul a1
  have ht6 : HasDerivAt (fun x : ℝ ↦ all * x * (Real.log x ^ 2 - 2 * Real.log x + 2))
      (all * Real.log φ ^ 2) φ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log x ^ 2 - 2 * Real.log x + 2)
        ((2 * Real.log φ - 2) * φ⁻¹) φ := by
      convert (((hlog.pow 2).sub (hlog.const_mul 2)).add_const 2) using 1; ring
    have h := ((hasDerivAt_id' φ).mul h1).const_mul all
    rw [show (fun x : ℝ ↦ all * x * (Real.log x ^ 2 - 2 * Real.log x + 2)) =
        fun x : ℝ ↦ all * (x * (Real.log x ^ 2 - 2 * Real.log x + 2)) by ext x; ring]
    refine h.congr_deriv ?_; field_simp [hφ0]; ring
  have ht7 : HasDerivAt (fun x : ℝ ↦ al0 * x * (Real.log x - 1)) (al0 * Real.log φ) φ := by
    have h := ((hasDerivAt_id' φ).mul (hlog.sub_const 1)).const_mul al0
    rw [show (fun x : ℝ ↦ al0 * x * (Real.log x - 1)) =
        fun x : ℝ ↦ al0 * (x * (Real.log x - 1)) by ext x; ring]
    refine h.congr_deriv ?_; field_simp [hφ0]; ring
  have ht8 : HasDerivAt (fun x : ℝ ↦ a0 * x) a0 φ := by
    simpa using (hasDerivAt_id' φ).const_mul a0
  have hsum := (((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7).add ht8)
  have hEq : (fun x : ℝ ↦ -a3 / (2 * x ^ 2) - al2 * (Real.log x + 1) / x - a2 / x +
        al1 * Real.log x ^ 2 / 2 + a1 * Real.log x +
        all * x * (Real.log x ^ 2 - 2 * Real.log x + 2) + al0 * x * (Real.log x - 1) + a0 * x) =
      fun x : ℝ ↦ (-a3 / (2 * x ^ 2) + -al2 * (Real.log x + 1) / x + -a2 / x +
        al1 * Real.log x ^ 2 / 2 + a1 * Real.log x +
        all * x * (Real.log x ^ 2 - 2 * Real.log x + 2) + al0 * x * (Real.log x - 1)) +
        a0 * x := by ext x; ring
  rw [hEq]; refine hsum.congr_deriv ?_; rw [reducedPerturbRHS_def]

/-- Momentum partial derivative $\partial \mathcal{H} / \partial \Phi = \Phi$. -/
theorem hasDerivAt_reducedHamiltonian_Phi (ε a3 a2 a1 a0 al2 al1 al0 all Φ φ : ℝ) :
    HasDerivAt (fun x ↦ reducedHamiltonian ε a3 a2 a1 a0 al2 al1 al0 all x φ) Φ Φ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + φ) Φ Φ := by
    convert (((hasDerivAt_pow 2 Φ).div_const 2).add_const φ) using 1; ring
  exact h1.sub_const _

/-- Coordinate partial derivative
$\partial \mathcal{H} / \partial \phi = -(\epsilon\,\mathrm{reducedPerturbRHS}(\phi) - 1)$
for $0 < \phi$. -/
theorem hasDerivAt_reducedHamiltonian_phi (ε a3 a2 a1 a0 al2 al1 al0 all Φ : ℝ) {φ : ℝ}
    (hφ : 0 < φ) :
    HasDerivAt (fun x ↦ reducedHamiltonian ε a3 a2 a1 a0 al2 al1 al0 all Φ x)
      (-(ε * reducedPerturbRHS a3 a2 a1 a0 al2 al1 al0 all φ - 1)) φ := by
  have hpot := (hasDerivAt_reducedHamiltonian_potential a3 a2 a1 a0 al2 al1 al0 all hφ).const_mul ε
  refine (((hasDerivAt_id' φ).const_add (Φ ^ 2 / 2)).sub hpot).congr_deriv ?_; ring

/-- Trajectory derivative $d\mathcal{H}(\Phi(t), \phi(t))/dt = 0$ along any solution of the
Hamiltonian equations (`eqA:ham1`, `eqA:ham2`) with $0 < \phi(t)$. -/
theorem hasDerivAt_reducedHamiltonian_traj {ε a3 a2 a1 a0 al2 al1 al0 all : ℝ}
    {φ Φ : ℝ → ℝ} {t : ℝ} (hφ_pos : 0 < φ t) (hφ : HasDerivAt φ (Φ t) t)
    (hΦ : HasDerivAt Φ (ε * reducedPerturbRHS a3 a2 a1 a0 al2 al1 al0 all (φ t) - 1) t) :
    HasDerivAt (fun s ↦ reducedHamiltonian ε a3 a2 a1 a0 al2 al1 al0 all (Φ s) (φ s)) 0 t := by
  have hpot := ((hasDerivAt_reducedHamiltonian_potential
    a3 a2 a1 a0 al2 al1 al0 all hφ_pos).comp t hφ).const_mul ε
  have hkin := ((hΦ.pow 2).div_const 2).add hφ
  refine (hkin.sub hpot).congr_deriv ?_; ring

/-- Conservation of `reducedHamiltonian` on `[a, b]` along any solution trajectory with
`0 < φ t` on `[a, b]`. -/
theorem reducedHamiltonian_const_on_Icc {ε a3 a2 a1 a0 al2 al1 al0 all a b : ℝ}
    {φ Φ : ℝ → ℝ} (hpos : ∀ t ∈ Set.Icc a b, 0 < φ t)
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (Φ t) t)
    (hΦ : ∀ t ∈ Set.Icc a b,
      HasDerivAt Φ (ε * reducedPerturbRHS a3 a2 a1 a0 al2 al1 al0 all (φ t) - 1) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    reducedHamiltonian ε a3 a2 a1 a0 al2 al1 al0 all (Φ t) (φ t) =
      reducedHamiltonian ε a3 a2 a1 a0 al2 al1 al0 all (Φ a) (φ a) := by
  have hsub : Set.uIcc a t ⊆ Set.Icc a b := Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht
  have hder : ∀ s ∈ Set.uIcc a t,
      HasDerivAt (fun u ↦ reducedHamiltonian ε a3 a2 a1 a0 al2 al1 al0 all (Φ u) (φ u)) 0 s :=
    fun s hs ↦ hasDerivAt_reducedHamiltonian_traj
      (hpos s (hsub hs)) (hφ s (hsub hs)) (hΦ s (hsub hs))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc; linarith

/-- Reflection symmetry $\mathcal{H}(-\Phi, \phi) = \mathcal{H}(\Phi, \phi)$
(`appendix.tex` line 136). -/
@[simp, grind =]
theorem reducedHamiltonian_neg_Phi (ε a3 a2 a1 a0 al2 al1 al0 all Φ φ : ℝ) :
    reducedHamiltonian ε a3 a2 a1 a0 al2 al1 al0 all (-Φ) φ =
      reducedHamiltonian ε a3 a2 a1 a0 al2 al1 al0 all Φ φ := by simp [reducedHamiltonian_def]

/-- Printed Hamiltonian (`eq01:hamiltonian1`, `appendix.tex` lines 123–124). -/
def printedHamiltonian (ε a3 a2 _a1 a0 al2 _al1 al0 all Φ φ : ℝ) : ℝ :=
  Φ ^ 2 / 2 + φ - ε * (Real.log φ ^ 2 * (all / 2 + all * φ) +
    (al0 - 2 * all - al2 / φ) * Real.log φ + (a0 - 2 * all - al0) * φ -
    (a2 - al2) / φ - a3 / (2 * φ ^ 2))
theorem printedHamiltonian_def (ε a3 a2 a1 a0 al2 al1 al0 all Φ φ : ℝ) :
    printedHamiltonian ε a3 a2 a1 a0 al2 al1 al0 all Φ φ = Φ ^ 2 / 2 + φ - ε * (Real.log φ ^ 2 *
      (all / 2 + all * φ) + (al0 - 2 * all - al2 / φ) * Real.log φ + (a0 - 2 * all - al0) * φ -
      (a2 - al2) / φ - a3 / (2 * φ ^ 2)) := by rfl

/-- Discrepancy in `eq01:hamiltonian1` (`appendix.tex` lines 123–124): `-∂H_printed/∂φ` differs
from `ε * reducedPerturbRHS ... - 1` (witnessed at `(ε, a1, φ) = (1, 1, 1)` with remaining
coefficients `0`, where `a1 / φ = 1` is missing). -/
theorem printedHamiltonian_neg_deriv_ne :
    -(deriv (fun x ↦ printedHamiltonian 1 0 0 1 0 0 0 0 0 0 x) 1) ≠
      1 * reducedPerturbRHS 0 0 1 0 0 0 0 0 1 - 1 := by
  have hd : HasDerivAt (fun x : ℝ ↦ printedHamiltonian 1 0 0 1 0 0 0 0 0 0 x) 1 1 := by
    have hEq : (fun x : ℝ ↦ printedHamiltonian 1 0 0 1 0 0 0 0 0 0 x) = fun x : ℝ ↦ x := by
      ext x; simp [printedHamiltonian_def]
    rw [hEq]; exact hasDerivAt_id' 1
  rw [hd.deriv, reducedPerturbRHS_def]; norm_num

/-- At $\epsilon = 0$, the reduced Hamiltonian collapses to $\Phi^2 / 2 + \phi$. -/
@[simp, grind =]
theorem reducedHamiltonian_zero_eps (a3 a2 a1 a0 al2 al1 al0 all Φ φ : ℝ) :
    reducedHamiltonian 0 a3 a2 a1 a0 al2 al1 al0 all Φ φ = Φ ^ 2 / 2 + φ := by
  simp [reducedHamiltonian_def]

/-- Turning-point energy $\mathcal{H}|_{\epsilon = 0}(0, \phi_1) = \phi_1$ (`appendix.tex`
line 159). -/
theorem reducedHamiltonian_zero_eps_turning_point (a3 a2 a1 a0 al2 al1 al0 all φ₁ : ℝ) :
    reducedHamiltonian 0 a3 a2 a1 a0 al2 al1 al0 all 0 φ₁ = φ₁ := by
  simp [reducedHamiltonian_def]

/-- Solving $\mathcal{H}|_{\epsilon = 0}(\Phi, \phi) = \phi_1$ for $\Phi \ge 0$ yields
$\Phi = \sqrt{2(\phi_1 - \phi)}$. -/
theorem reducedHamiltonian_zero_eps_solve_Phi {a3 a2 a1 a0 al2 al1 al0 all Φ φ φ₁ : ℝ}
    (hΦ : 0 ≤ Φ) (hφ : φ ≤ φ₁) :
    reducedHamiltonian 0 a3 a2 a1 a0 al2 al1 al0 all Φ φ = φ₁ ↔
      Φ = Real.sqrt (2 * (φ₁ - φ)) := by
  rw [reducedHamiltonian_zero_eps]
  exact ⟨fun h ↦ by rw [← show Φ ^ 2 = 2 * (φ₁ - φ) by linarith, Real.sqrt_sq hΦ],
    fun h ↦ by rw [h, Real.sq_sqrt (by linarith)]; ring⟩

/-- Exact $\epsilon = 0$ oscillation period integral (`appendix.tex` lines 157–161, fixing
`\sqrt{h - \phi}` at line 157 to `\sqrt{\phi_1 - \phi}`):
$2 \int_0^{\phi_1} \frac{1}{\sqrt{2(\phi_1 - \phi)}}\,\mathrm{d}\phi = 2\sqrt{2\phi_1}$ for
$0 < \phi_1$. -/
theorem epsilon_zero_period_integral {φ₁ : ℝ} (hφ₁ : 0 < φ₁) :
    2 * ∫ φ in (0 : ℝ)..φ₁, 1 / Real.sqrt (2 * (φ₁ - φ)) = 2 * Real.sqrt (2 * φ₁) := by
  have hint_eq : Set.EqOn (fun φ : ℝ ↦ 1 / Real.sqrt (2 * (φ₁ - φ)))
      (fun φ : ℝ ↦ (1 / Real.sqrt 2) * (φ₁ - φ) ^ (-1 / 2 : ℝ)) (Set.uIcc 0 φ₁) := by
    intro φ hφ; dsimp only
    have hle : φ ≤ φ₁ := (Set.mem_uIcc.mp hφ).elim (fun h ↦ h.2) (fun h ↦ h.2.trans hφ₁.le)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp [sub_self]
    · have hpos : 0 < φ₁ - φ := by linarith
      rw [Real.sqrt_mul (by norm_num), one_div, mul_inv,
        ← Real.rpow_neg_one (Real.sqrt (φ₁ - φ)), Real.sqrt_eq_rpow (φ₁ - φ),
        ← Real.rpow_mul hpos.le]
      norm_num
  rw [intervalIntegral.integral_congr hint_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) φ₁, sub_self,
    sub_zero, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
    Real.sqrt_mul (by norm_num)]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  norm_num; rw [Real.sqrt_eq_rpow φ₁, Real.sqrt_eq_rpow 2]; field_simp [hs2]
  rw [← Real.sqrt_eq_rpow 2, Real.sq_sqrt (by norm_num)]

/-- Truncated improper period integral limit as $\delta \to 0^+$ (`appendix.tex` lines 157–161). -/
theorem epsilon_zero_period_integral_tendsto {φ₁ : ℝ} (hφ₁ : 0 < φ₁) :
    Filter.Tendsto (fun δ : ℝ ↦ 2 * ∫ φ in (0 : ℝ)..(φ₁ - δ), 1 / Real.sqrt (2 * (φ₁ - φ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.sqrt (2 * φ₁))) := by
  have hev : (fun δ : ℝ ↦ 2 * ∫ φ in (0 : ℝ)..(φ₁ - δ), 1 / Real.sqrt (2 * (φ₁ - φ))) =ᶠ[𝓝[>]
      (0 : ℝ)] (fun δ : ℝ ↦ 2 * (Real.sqrt (2 * φ₁) - Real.sqrt (2 * δ))) := by
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hφ₁) fun δ hδ ↦ ?_
    change 2 * ∫ φ in (0 : ℝ)..(φ₁ - δ), 1 / Real.sqrt (2 * (φ₁ - φ)) = _
    have hsub : ∀ φ ∈ Set.uIcc (0 : ℝ) (φ₁ - δ),
        HasDerivAt (fun x : ℝ ↦ -Real.sqrt (2 * (φ₁ - x))) (1 / Real.sqrt (2 * (φ₁ - φ))) φ := by
      intro φ hφ
      have hle : φ ≤ φ₁ - δ :=
        (Set.mem_uIcc.mp hφ).elim (fun h ↦ h.2) (fun h ↦ h.2.trans (by linarith [hδ.2]))
      have hpos : 0 < 2 * (φ₁ - φ) := by linarith [hδ.1]
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (φ₁ - x)) (-2) φ := by
        convert (((hasDerivAt_const φ φ₁).sub (hasDerivAt_id' φ)).const_mul 2) using 1
        ring
      have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * (φ₁ - x)))
          ((-2) / (2 * Real.sqrt (2 * (φ₁ - φ)))) φ := by
        exact HasDerivAt.sqrt hlin hpos.ne'
      refine hsq.neg.congr_deriv ?_
      have hs : Real.sqrt (2 * (φ₁ - φ)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'; field_simp [hs]
    have hcont : ContinuousOn (fun φ : ℝ ↦ 1 / Real.sqrt (2 * (φ₁ - φ)))
        (Set.uIcc (0 : ℝ) (φ₁ - δ)) := by
      intro φ hφ
      have hle : φ ≤ φ₁ - δ :=
        (Set.mem_uIcc.mp hφ).elim (fun h ↦ h.2) (fun h ↦ h.2.trans (by linarith [hδ.2]))
      have hpos : 0 < 2 * (φ₁ - φ) := by linarith [hδ.1]
      exact (continuousAt_const.div (((continuousAt_const.sub continuousAt_id).const_mul 2).sqrt)
        (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hsub hcont.intervalIntegrable]
    simp only [sub_sub_cancel, sub_zero]; ring
  refine Filter.Tendsto.congr' hev.symm ?_
  have hcont : Continuous (fun δ : ℝ ↦ 2 * (Real.sqrt (2 * φ₁) - Real.sqrt (2 * δ))) := by fun_prop
  have ht := hcont.tendsto 0; simp only [mul_zero, Real.sqrt_zero, sub_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- Dimensional unscaled $\epsilon = 0$ oscillation period (`appendix.tex` line 170):
$\sqrt{R / g}\,\sqrt{a_p + 1}\cdot 2\sqrt{2\phi_1} =
2\sqrt{\frac{2\phi_1 (A + m H^2 + m R^2)}{m g R}}$ for $0 \le \phi_1$. -/
theorem epsilon_zero_dim_period (can : RockingCan) {φ₁ : ℝ} (_hφ₁ : 0 ≤ φ₁) :
    can.timeScale * Real.sqrt (can.aP + 1) * (2 * Real.sqrt (2 * φ₁)) =
      2 * Real.sqrt (2 * φ₁ * (can.transverseInertia + can.mass * can.halfHeight ^ 2 +
        can.mass * can.radius ^ 2) / (can.mass * can.gravity * can.radius)) := by
  have hm0 := can.mass_pos; have hR0 := can.radius_pos; have hg0 := can.gravity_pos
  have _hI0 := can.transverseInertia_pos; have _hH0 := can.halfHeight_pos
  have hm := hm0.ne'; have hR := hR0.ne'; have hg := hg0.ne'
  rw [RockingCan.timeScale_def, RockingCan.aP_eq_dim]
  have h1 : 0 ≤ can.radius / can.gravity := by positivity
  have h2 : 0 ≤ (can.transverseInertia + can.mass * can.halfHeight ^ 2) /
      (can.mass * can.radius ^ 2) + 1 := by positivity
  calc Real.sqrt (can.radius / can.gravity) * Real.sqrt ((can.transverseInertia +
        can.mass * can.halfHeight ^ 2) / (can.mass * can.radius ^ 2) + 1) *
        (2 * Real.sqrt (2 * φ₁))
      = 2 * (Real.sqrt (can.radius / can.gravity) * Real.sqrt ((can.transverseInertia +
          can.mass * can.halfHeight ^ 2) / (can.mass * can.radius ^ 2) + 1) *
          Real.sqrt (2 * φ₁)) := by ring
    _ = 2 * Real.sqrt (2 * φ₁ * (can.transverseInertia + can.mass * can.halfHeight ^ 2 +
          can.mass * can.radius ^ 2) / (can.mass * can.gravity * can.radius)) := by
        rw [← Real.sqrt_mul h1, ← Real.sqrt_mul (mul_nonneg h1 h2)]; congr 2; field_simp

/-- Discrepancy in `appendix.tex` line 157: replacing the energy parameter `E` (`eq01:hamiltonian`)
with the lingering symbol `h` from an uncompiled `\iffalse` block collides with the cylinder
aspect ratio `h = H / R`. On `RockingCan.benchmarkCan` (`h = 109 / 74`) with `\phi_0 = 0` and
`\phi_1 = 1`, `\sqrt{2} \int_0^1 (h - \phi)^{-1/2}\,\mathrm{d}\phi \ne 2\sqrt{2}`. -/
theorem printed_epsilon_zero_period_ne_benchmark :
    Real.sqrt 2 * ∫ φ in (0 : ℝ)..1, 1 / Real.sqrt (RockingCan.benchmarkCan.h - φ) ≠
      2 * Real.sqrt (2 * 1) := by
  have hh : RockingCan.benchmarkCan.h = 109 / 74 := by
    rw [RockingCan.h_def]; simp; norm_num
  have hsub : ∀ φ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -2 * Real.sqrt (109 / 74 - x))
        (1 / Real.sqrt (109 / 74 - φ)) φ := by
    intro φ hφ
    have hle : φ ≤ 1 := (Set.mem_uIcc.mp hφ).elim (fun h ↦ h.2) (fun h ↦ by linarith [h.2])
    have hpos : 0 < 109 / 74 - φ := by linarith
    have hlin : HasDerivAt (fun x : ℝ ↦ 109 / 74 - x) (-1) φ := by
      convert ((hasDerivAt_const φ (109 / 74 : ℝ)).sub (hasDerivAt_id' φ)) using 1
      norm_num
    have hsq := (hlin.sqrt hpos.ne').const_mul (-2 : ℝ)
    refine hsq.congr_deriv ?_
    have hs : Real.sqrt (109 / 74 - φ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hs]
  have hcont : ContinuousOn (fun φ : ℝ ↦ 1 / Real.sqrt (109 / 74 - φ)) (Set.uIcc 0 1) := by
    intro φ hφ
    have hle : φ ≤ 1 := (Set.mem_uIcc.mp hφ).elim (fun h ↦ h.2) (fun h ↦ by linarith [h.2])
    have hpos : 0 < 109 / 74 - φ := by linarith
    exact (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).sqrt)
      (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hsub hcont.intervalIntegrable
  rw [hh, hint]
  have hdiff : Real.sqrt (109 / 74) - Real.sqrt (35 / 74) < 1 := by
    have hs1 : 0 < Real.sqrt (35 / 74) := by positivity
    have hs2 : 0 < Real.sqrt (109 / 74) := by positivity
    by_contra hle; push Not at hle
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 109 / 74),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 35 / 74)]
  have hs2 : 0 < Real.sqrt 2 := by positivity
  rw [show (109 / 74 : ℝ) - 1 = 35 / 74 by norm_num, sub_zero]
  intro heq
  nlinarith [show Real.sqrt 2 * (-2 * Real.sqrt (35 / 74) - -(2 * Real.sqrt (109 / 74))) =
    2 * Real.sqrt 2 * (Real.sqrt (109 / 74) - Real.sqrt (35 / 74)) by ring,
    show 2 * Real.sqrt (2 * 1) = 2 * Real.sqrt 2 by norm_num]

end AppendixEHamiltonian

end Papers.arxiv_2302_08335
