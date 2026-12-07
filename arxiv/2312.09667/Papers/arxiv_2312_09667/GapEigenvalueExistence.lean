module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Thea Kosche, Ping Liu, "Exponentially localised interface eigenmodes
   in finite chains of resonators", arXiv:2312.09667 (v2), https://arxiv.org/abs/2312.09667.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09667.BlockCutCharpoly

import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Existence and Uniqueness of the Band-Gap Eigenvalue

This module formalizes Section 5.1 (Proposition 5.1) and Section 5.2 (Proposition 5.3 and its
uniqueness remark) of arXiv:2312.09667v2 under standard Lean axioms, together with counterexamples
for the Section 5 errata recorded in `README.md#formalization-notes`:

- Exact gap eigenvalue limit `λ₀`, corrected ratio limit `(y + √(y² - 1)) / (β₁ β₂)` (plus a
  counterexample refuting the minus-sign formula in `(5.5)` and bulk convergence at `y = 0`),
  and sign-change existence of an eigenvalue in `(λ₀ - ζ, λ₀ + ζ) ⊂ Γ` for large `m` (Prop. 5.1).
- Cauchy-interlacing uniqueness (`≤ 1` eigenvalue in `Γ` for all `m`, `∃!` for large `m`, and
  general-`m` conditional uniqueness, Prop. 5.3 & Remark), plus a counterexample refuting the
  reversed `R(z) < L(z)` inequality claimed in the proof of Prop. 5.3 for `β₁ ≤ 2 β₂`.
-/

public section

namespace Papers.arxiv_2312_09667

open Filter Matrix Polynomial Topology
open scoped BigOperators

private lemma yMap_lt_neg_one_of_mem_gap {s₁ s₂ lam : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂)
    (hlam : lam ∈ asymptoticSpectralGap s₁ s₂) :
    yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂) < -1 := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have hlam' : lam ∈ Set.Ioo (2 / s₂) (2 / s₁) := by
    rwa [← asymptoticSpectralGap_eq hs₁ hs₁₂]
  have hlam_Icc : lam ∈ Set.Icc 0 (2 / s₁ + 2 / s₂) :=
    ⟨(by positivity : (0 : ℝ) ≤ 2 / s₂).trans hlam'.1.le,
      hlam'.2.le.trans (by linarith [show 0 < 2 / s₂ by positivity])⟩
  exact (yMap_defect_gap_iff hs₁ hs₁₂ hlam_Icc).2.mpr hlam

/-! ## Gap Limit, Chebyshev Ratio Asymptotics, and Existence (Proposition 5.1) -/

/-- Exact asymptotic band-gap eigenvalue limit
`λ₀ = (1/2) (-√(9/s₁² - 14/(s₁ s₂) + 9/s₂²) + 3/s₁ + 3/s₂)`. -/
noncomputable def defectGapLimit (s₁ s₂ : ℝ) : ℝ :=
  (1 / 2) * (-Real.sqrt (9 / s₁ ^ 2 - 14 / (s₁ * s₂) + 9 / s₂ ^ 2) + 3 / s₁ + 3 / s₂)

theorem defectGapLimit_def (s₁ s₂ : ℝ) :
    defectGapLimit s₁ s₂ =
      (1 / 2) * (-Real.sqrt (9 / s₁ ^ 2 - 14 / (s₁ * s₂) + 9 / s₂ ^ 2) + 3 / s₁ + 3 / s₂) := by
  rfl

@[simp]
theorem defectGapLimit_apply (s₁ s₂ : ℝ) :
    defectGapLimit s₁ s₂ =
      (1 / 2) * (-Real.sqrt (9 / s₁ ^ 2 - 14 / (s₁ * s₂) + 9 / s₂ ^ 2) + 3 / s₁ + 3 / s₂) := by
  rfl

private theorem radicand_defectGapLimit_pos {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    0 < 9 / s₁ ^ 2 - 14 / (s₁ * s₂) + 9 / s₂ ^ 2 := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  have hid : 9 / s₁ ^ 2 - 14 / (s₁ * s₂) + 9 / s₂ ^ 2 =
      (1 / s₁ + 1 / s₂) ^ 2 + 8 * (1 / s₁ - 1 / s₂) ^ 2 := by
    have := hs₁.ne'; have := hs₂.ne'; field_simp; ring
  rw [hid]
  have h1 : 0 < (1 / s₁ + 1 / s₂) ^ 2 := by positivity
  have h2 : 0 ≤ 8 * (1 / s₁ - 1 / s₂) ^ 2 := by positivity
  linarith

/-- Spectral shift `z(λ₀)` matching `(5.6)`. -/
theorem zShift_defectGapLimit {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    zShift (alphaParam s₁ s₂) (defectGapLimit s₁ s₂) =
      (1 / 2) * (-Real.sqrt (9 * beta1 s₁ ^ 2 - 14 * beta1 s₁ * beta2 s₂ + 9 * beta2 s₂ ^ 2) -
        beta1 s₁ - beta2 s₂) := by
  simp only [zShift_apply, defectGapLimit_apply, alphaParam_apply, beta1_apply, beta2_apply]
  have hrad : 9 / s₁ ^ 2 - 14 / (s₁ * s₂) + 9 / s₂ ^ 2 =
      9 * (-s₁⁻¹) ^ 2 - 14 * (-s₁⁻¹) * (-s₂⁻¹) + 9 * (-s₂⁻¹) ^ 2 := by
    have := hs₁.ne'; have := hs₂.ne'; field_simp
  rw [hrad]; ring

/-- For `0 < s₁ < s₂`, `defectGapLimit s₁ s₂` lies strictly inside the lower half
`(2 / s₂, alphaParam s₁ s₂)` of the asymptotic spectral gap `Γ`. -/
theorem defectGapLimit_mem_gap {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    defectGapLimit s₁ s₂ ∈ Set.Ioo (2 / s₂) (alphaParam s₁ s₂) ∧
      defectGapLimit s₁ s₂ ∈ asymptoticSpectralGap s₁ s₂ := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  set R := Real.sqrt (9 / s₁ ^ 2 - 14 / (s₁ * s₂) + 9 / s₂ ^ 2)
  have hR_sq : R ^ 2 = 9 / s₁ ^ 2 - 14 / (s₁ * s₂) + 9 / s₂ ^ 2 :=
    Real.sq_sqrt (radicand_defectGapLimit_pos hs₁ hs₁₂).le
  have hdiff1 : (3 / s₁ - 1 / s₂) ^ 2 - R ^ 2 = 8 * (1 / s₁ - 1 / s₂) / s₂ := by
    rw [hR_sq]; have := hs₁.ne'; have := hs₂.ne'; field_simp; ring
  have hdiff2 : R ^ 2 - (1 / s₁ + 1 / s₂) ^ 2 = 8 * (1 / s₁ - 1 / s₂) ^ 2 := by
    rw [hR_sq]; have := hs₁.ne'; have := hs₂.ne'; field_simp; ring
  have hinv_diff : 0 < 1 / s₁ - 1 / s₂ := by
    simpa only [one_div] using sub_pos.mpr (inv_strictAnti₀ hs₁ hs₁₂)
  have h3s1 : 3 / s₁ = 3 * (1 / s₁) := by ring
  have h3s2 : 3 / s₂ = 3 * (1 / s₂) := by ring
  have h2s2 : 2 / s₂ = 2 * (1 / s₂) := by ring
  have hpos_3 : 0 < 3 / s₁ - 1 / s₂ := by
    have : 0 < 1 / s₂ := by positivity
    linarith [h3s1]
  have hlt_top : R < 3 / s₁ - 1 / s₂ := by
    have hsq : R ^ 2 < (3 / s₁ - 1 / s₂) ^ 2 := by
      have : 0 < 8 * (1 / s₁ - 1 / s₂) / s₂ := div_pos (by positivity) hs₂
      linarith
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) hpos_3.le).mp hsq
  have hgt_bot : 1 / s₁ + 1 / s₂ < R := by
    have hsq : (1 / s₁ + 1 / s₂) ^ 2 < R ^ 2 := by
      have : 0 < 8 * (1 / s₁ - 1 / s₂) ^ 2 := by positivity
      linarith
    exact (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq
  have hmem1 : defectGapLimit s₁ s₂ ∈ Set.Ioo (2 / s₂) (alphaParam s₁ s₂) := by
    rw [Set.mem_Ioo, defectGapLimit_apply, alphaParam_apply,
      show Real.sqrt (9 / s₁ ^ 2 - 14 / (s₁ * s₂) + 9 / s₂ ^ 2) = R from rfl]
    have hdiv : 1 / s₁ = s₁⁻¹ ∧ 1 / s₂ = s₂⁻¹ := by simp [one_div]
    constructor <;> linarith [hlt_top, hgt_bot, h3s1, h3s2, h2s2, hdiv.1, hdiv.2]
  refine ⟨hmem1, ?_⟩
  rw [asymptoticSpectralGap_eq hs₁ hs₁₂]
  have hα_lt : alphaParam s₁ s₂ < 2 / s₁ := by
    simp only [alphaParam_apply, div_eq_mul_inv]
    linarith [inv_strictAnti₀ hs₁ hs₁₂]
  exact ⟨hmem1.1, hmem1.2.trans hα_lt⟩

/-- Asymptotic limit `L_∞(λ) = (y + √(y² - 1)) / (β₁ β₂)` of `P_{m-1}^*(λ) / P_m^*(λ)` on `Γ`. -/
noncomputable def gapLimitRatio (s₁ s₂ lam : ℝ) : ℝ :=
  let μ := yMap (beta1 s₁) (beta2 s₂) (lam - alphaParam s₁ s₂)
  (μ + Real.sqrt (μ ^ 2 - 1)) / (beta1 s₁ * beta2 s₂)

/-- Limiting gap equation function `f_∞(λ) = [A + B L(λ)] - β₂² L(λ) [E + F L(λ)]`. -/
noncomputable def gapLimitFun (s₁ s₂ lam : ℝ) : ℝ :=
  let α := alphaParam s₁ s₂
  let β₁ := beta1 s₁
  let β₂ := beta2 s₂
  let A := lam - α - β₁
  let B := β₂ * (β₁ - β₂) * (lam - α) - β₂ * β₁ ^ 2 - (β₁ - β₂) * β₂ ^ 2
  let E := lam - α - β₂
  let F := -β₂ * β₁ ^ 2
  let L := gapLimitRatio s₁ s₂ lam
  (A + B * L) - β₂ ^ 2 * L * (E + F * L)

/-- Finite-size gap equation ratio `f_m(λ)` for `2 ≤ m`. -/
noncomputable def gapRatioFun (m : ℕ) (s₁ s₂ lam : ℝ) : ℝ :=
  let α := alphaParam s₁ s₂
  let β₁ := beta1 s₁
  let β₂ := beta2 s₂
  let A := lam - α - β₁
  let B := β₂ * (β₁ - β₂) * (lam - α) - β₂ * β₁ ^ 2 - (β₁ - β₂) * β₂ ^ 2
  let E := lam - α - β₂
  let F := -β₂ * β₁ ^ 2
  let R₁ := (scaledChebyshevPoly ((m : ℤ) - 1) α β₁ β₂).eval lam /
    (scaledChebyshevPoly (m : ℤ) α β₁ β₂).eval lam
  let R₂ := (scaledChebyshevPoly ((m : ℤ) - 2) α β₁ β₂).eval lam /
    (scaledChebyshevPoly ((m : ℤ) - 1) α β₁ β₂).eval lam
  (A + B * R₁) - β₂ ^ 2 * R₁ * (E + F * R₂)

private theorem binet_chebyshevU_eq {y : ℝ} (hy : 1 < y ^ 2) :
    ∀ k : ℕ, (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y * (2 * Real.sqrt (y ^ 2 - 1)) =
      (y + Real.sqrt (y ^ 2 - 1)) ^ (k + 1) - (y - Real.sqrt (y ^ 2 - 1)) ^ (k + 1) := by
  set W := Real.sqrt (y ^ 2 - 1)
  have hW2 : W ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by linarith)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | n
    · simp [Polynomial.Chebyshev.U_zero]; ring
    · simp [Polynomial.Chebyshev.U_one]; ring
    · have ih0 := ih n (by omega)
      have ih1 := ih (n + 1) (by omega)
      have hrec := congrArg (Polynomial.eval y) (Polynomial.Chebyshev.U_add_two ℝ (n : ℤ))
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hrec
      have hc1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      have hc2 : ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
      have hplus : (y + W) ^ (n + 1 + 1 + 1) =
          2 * y * (y + W) ^ (n + 1 + 1) - (y + W) ^ (n + 1) := by
        have h2 : (y + W) ^ 2 = 2 * y * (y + W) - 1 := by linear_combination hW2
        calc (y + W) ^ (n + 1 + 1 + 1)
            = (y + W) ^ (n + 1) * (y + W) ^ 2 := by ring
          _ = (y + W) ^ (n + 1) * (2 * y * (y + W) - 1) := by rw [h2]
          _ = 2 * y * (y + W) ^ (n + 1 + 1) - (y + W) ^ (n + 1) := by ring
      have hminus : (y - W) ^ (n + 1 + 1 + 1) =
          2 * y * (y - W) ^ (n + 1 + 1) - (y - W) ^ (n + 1) := by
        have h2 : (y - W) ^ 2 = 2 * y * (y - W) - 1 := by linear_combination hW2
        calc (y - W) ^ (n + 1 + 1 + 1)
            = (y - W) ^ (n + 1) * (y - W) ^ 2 := by ring
          _ = (y - W) ^ (n + 1) * (2 * y * (y - W) - 1) := by rw [h2]
          _ = 2 * y * (y - W) ^ (n + 1 + 1) - (y - W) ^ (n + 1) := by ring
      rw [hc2, hrec, ← hc1]
      linear_combination 2 * y * ih1 - ih0 - hplus + hminus

private theorem chebyshevU_sub_plusRoot_mul_eq {y : ℝ} (hy : y < -1) (k : ℕ) (hk : 1 ≤ k) :
    let r₂ := y + Real.sqrt (y ^ 2 - 1)
    (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval y -
        r₂ * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y =
      -r₂ ^ (k + 1) := by
  dsimp only
  set W := Real.sqrt (y ^ 2 - 1)
  set r₁ := y - W
  set r₂ := y + W
  have hy2 : 1 < y ^ 2 := by nlinarith
  have hW_pos : 0 < W := Real.sqrt_pos.mpr (by linarith)
  have hW2 : W ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hr12 : r₁ * r₂ = 1 := by dsimp [r₁, r₂]; linear_combination -hW2
  have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hb0 := binet_chebyshevU_eq hy2 (k - 1)
  have hb1 := binet_chebyshevU_eq hy2 k
  rw [Nat.sub_add_cancel hk, hk_cast] at hb0
  have hdiff : ((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval y -
      r₂ * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y) * (2 * W) =
      (-r₂ ^ (k + 1)) * (2 * W) := by
    have hprod_step : r₂ * r₁ ^ (k + 1) = r₁ ^ k := by
      rw [pow_succ', ← mul_assoc, mul_comm r₂ r₁, hr12, one_mul]
    have hW_diff : r₂ ^ 2 - 1 = r₂ * (2 * W) := by
      dsimp [r₂]; linear_combination -hW2
    linear_combination hb0 - r₂ * hb1 + hprod_step - r₂ ^ k * hW_diff
  exact mul_right_cancel₀ (mul_ne_zero two_ne_zero hW_pos.ne') hdiff

/-- On `Γ`, `P_{m - 1}^*(λ) / P_m^*(λ) → (y + √(y² - 1)) / (β₁ β₂)` as `m → ∞`. -/
theorem scaledChebyshevRatio_tendsto_gapLimitRatio {s₁ s₂ lam : ℝ} (hs₁ : 0 < s₁)
    (hs₁₂ : s₁ < s₂) (hlam : lam ∈ asymptoticSpectralGap s₁ s₂) :
    Tendsto (fun m : ℕ ↦
      (scaledChebyshevPoly ((m : ℤ) - 1) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂)).eval lam /
        (scaledChebyshevPoly (m : ℤ) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂)).eval lam)
      atTop (nhds (gapLimitRatio s₁ s₂ lam)) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  set α := alphaParam s₁ s₂
  set β₁ := beta1 s₁
  set β₂ := beta2 s₂
  have hβ₁ : β₁ ≠ 0 := by simp [β₁, beta1_apply, hs₁.ne']
  have hβ₂ : β₂ ≠ 0 := by simp [β₂, beta2_apply, hs₂.ne']
  have hβ12_pos : 0 < β₁ * β₂ := by
    simp only [β₁, β₂, beta1_apply, beta2_apply, neg_mul_neg]; positivity
  set μ := yMap β₁ β₂ (lam - α)
  have hμ : μ < -1 := yMap_lt_neg_one_of_mem_gap hs₁ hs₁₂ hlam
  set r₂ := μ + Real.sqrt (μ ^ 2 - 1)
  have hW_pos : 0 < Real.sqrt (μ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hW2 : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hr2_neg : r₂ < 0 := by
    have hsq : Real.sqrt (μ ^ 2 - 1) < -μ :=
      (sq_lt_sq₀ hW_pos.le (by linarith)).mp (by nlinarith [hW2])
    dsimp [r₂]; linarith
  have hr2_gt : -1 < r₂ := by
    have h1 : (-μ - 1) ^ 2 < μ ^ 2 - 1 := by nlinarith
    have hsq_lt : (-μ - 1) ^ 2 < Real.sqrt (μ ^ 2 - 1) ^ 2 := by rw [hW2]; exact h1
    have hsq : -μ - 1 < Real.sqrt (μ ^ 2 - 1) := (sq_lt_sq₀ (by linarith) hW_pos.le).mp hsq_lt
    dsimp [r₂]; linarith
  have hr2_abs : |r₂| < 1 := abs_lt.mpr ⟨hr2_gt, by linarith⟩
  have hpow0 : Tendsto (fun m : ℕ ↦ |r₂| ^ m / (β₁ * β₂)) atTop (nhds 0) := by
    rw [← zero_div (β₁ * β₂)]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r₂) hr2_abs).div_const (β₁ * β₂)
  rw [Metric.tendsto_nhds] at hpow0 ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hpow0 ε hε)
  refine Filter.eventually_atTop.mpr ⟨max M 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  rw [scaledChebyshevPoly_eval_eq_chebyshev_U (by omega) hβ₁ hβ₂ α lam,
    scaledChebyshevPoly_eval_eq_chebyshev_U (by omega) hβ₁ hβ₂ α lam]
  have hUm_ne : (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval μ ≠ 0 :=
    chebyshevU_ne_zero_of_one_le_abs m (by rw [abs_of_neg (by linarith)]; linarith)
  have hpow_m : (β₁ * β₂) ^ (m : ℤ) = (β₁ * β₂) ^ ((m : ℤ) - 1) * (β₁ * β₂) := by
    rw [← zpow_add_one₀ hβ12_pos.ne']; congr 1; omega
  have hratio_eq : ((β₁ * β₂) ^ ((m : ℤ) - 1) *
        (Polynomial.Chebyshev.U ℝ ((m : ℤ) - 1)).eval μ) /
      ((β₁ * β₂) ^ (m : ℤ) * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval μ) -
      gapLimitRatio s₁ s₂ lam =
      (-r₂ ^ (m + 1) / (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval μ) / (β₁ * β₂) := by
    have hsub := chebyshevU_sub_plusRoot_mul_eq hμ m hm1
    dsimp only [gapLimitRatio]
    rw [show alphaParam s₁ s₂ = α from rfl, show beta1 s₁ = β₁ from rfl,
      show beta2 s₂ = β₂ from rfl, show lam - α = lam - α from rfl,
      show yMap β₁ β₂ (lam - α) = μ from rfl, hpow_m]
    have hpow_nz : (β₁ * β₂) ^ ((m : ℤ) - 1) ≠ 0 := zpow_ne_zero _ hβ12_pos.ne'
    field_simp [hpow_nz, hβ12_pos.ne', hUm_ne]
    linear_combination hsub
  have hUm_abs : (1 : ℝ) ≤ |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval μ| := by
    have hge := (chebyshevU_neg_sign_ge_add_one_of_le_neg_one m hμ.le).1
    have hab : |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval μ| =
        (-1 : ℝ) ^ m * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval μ := by
      have : |(-1 : ℝ) ^ m| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
      have hpos : 0 ≤ (-1 : ℝ) ^ m * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval μ := by linarith
      rw [← abs_of_nonneg hpos, abs_mul, this, one_mul]
    linarith [show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith [show (0 : ℝ) ≤ m by positivity]]
  rw [Real.dist_eq, hratio_eq, abs_div, abs_div, abs_neg, abs_pow, abs_of_pos hβ12_pos]
  have hbd1 : |r₂| ^ (m + 1) / |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval μ| ≤ |r₂| ^ m := by
    refine (div_le_self (by positivity) hUm_abs).trans ?_
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hr2_abs.le
  have hbd2 : |r₂| ^ (m + 1) / |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval μ| / (β₁ * β₂) ≤
      |r₂| ^ m / (β₁ * β₂) := div_le_div_of_nonneg_right hbd1 hβ12_pos.le
  have hM' := hM m (le_trans (le_max_left _ _) hm)
  rw [Real.dist_eq, sub_zero, abs_div, abs_pow, abs_abs, abs_of_pos hβ12_pos] at hM'
  exact hbd2.trans_lt hM'

/-- Counterexamples for Section 5.1 ratio claims: at `s₁ = 1, s₂ = 2`, at `λ = 3/2 ∈ Γ` the
limit `L(3/2)` equals `(y + √(y²-1))/(β₁ β₂) = -1` and not `(y - √(y²-1))/(β₁ β₂) = -4`
(`(5.5)` sign error), while at `λ = 3/2 + √5/2 ∈ Σ` (`y = 0`), `P_{2k+1}^*(λ) = 0` vanishes for
all `k` (refuting pointwise existence/convergence of `P_{m-1}^*/P_m^*` for all `λ ∈ ℝ`). -/
theorem chebyshevRatio_errata_counterexample :
    (let α := alphaParam 1 2
      let β₁ := beta1 1
      let β₂ := beta2 2
      let lam := (3 / 2 : ℝ)
      let μ := yMap β₁ β₂ (lam - α)
      lam ∈ asymptoticSpectralGap 1 2 ∧
        gapLimitRatio 1 2 lam ≠ (μ - Real.sqrt (μ ^ 2 - 1)) / (β₁ * β₂)) ∧
      (∃ lam ∈ asymptoticSpectralBulk 1 2, ∀ k : ℕ,
        (scaledChebyshevPoly ((2 * k + 1 : ℕ) : ℤ) (alphaParam 1 2) (beta1 1) (beta2 2)).eval
          lam = 0) := by
  constructor
  · dsimp only
    refine ⟨?_, ?_⟩
    · rw [asymptoticSpectralGap_eq (by norm_num) (by norm_num)]; constructor <;> norm_num
    · have hμ : yMap (beta1 1) (beta2 2) (3 / 2 - alphaParam 1 2) = -(5 / 4) := by
        simp only [yMap_apply, beta1_apply, beta2_apply, alphaParam_apply]; norm_num
      rw [gapLimitRatio, hμ]
      have hsq : Real.sqrt ((-(5 / 4 : ℝ)) ^ 2 - 1) = 3 / 4 := by
        rw [show (-(5 / 4 : ℝ)) ^ 2 - 1 = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [beta1_apply, beta2_apply, hsq]; norm_num
  · let lam := (3 / 2 : ℝ) + Real.sqrt 5 / 2
    refine ⟨lam, ?_, fun k ↦ ?_⟩
    · rw [asymptoticSpectralBulk_eq (by norm_num) (by norm_num)]
      refine Or.inr ⟨?_, ?_⟩
      · have : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        dsimp [lam]; norm_num; linarith
      · have : Real.sqrt 5 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
        dsimp [lam]; norm_num; linarith
    · rw [scaledChebyshevPoly_eval_eq_chebyshev_U (by omega) (by simp [beta1_apply])
        (by simp [beta2_apply])]
      have hy0 : yMap (beta1 1) (beta2 2) (lam - alphaParam 1 2) = 0 := by
        dsimp [lam]
        simp only [yMap_apply, beta1_apply, beta2_apply, alphaParam_apply]
        linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      rw [hy0, Polynomial.Chebyshev.U_eval_zero_of_odd (R := ℝ) (by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        exact ⟨k, by ring⟩)]
      simp

private theorem gapLimitFun_factor_alg {z β₁ β₂ μ r₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (hr2_eq : r₂ ^ 2 - 2 * μ * r₂ + 1 = 0) (h2μ : 2 * β₁ * β₂ * μ = z ^ 2 - β₁ ^ 2 - β₂ ^ 2) :
    (z - β₁ + (β₂ * (β₁ - β₂) * z - β₂ * β₁ ^ 2 - (β₁ - β₂) * β₂ ^ 2) * (r₂ / (β₁ * β₂))) -
      β₂ ^ 2 * (r₂ / (β₁ * β₂)) * (z - β₂ + -β₂ * β₁ ^ 2 * (r₂ / (β₁ * β₂))) =
      (z - β₁ - β₂) * (1 + (r₂ / β₁) * (z + 2 * β₁ - β₂)) := by
  field_simp [hβ₁, hβ₂]
  linear_combination (β₁ * β₂) * hr2_eq + r₂ * h2μ

private theorem gapLimitFun_factor {s₁ s₂ lam : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂)
    (hlam : lam ∈ asymptoticSpectralGap s₁ s₂) :
    let β₁ := beta1 s₁
    let β₂ := beta2 s₂
    let z := lam - alphaParam s₁ s₂
    let r₂ := yMap β₁ β₂ z + Real.sqrt (yMap β₁ β₂ z ^ 2 - 1)
    gapLimitFun s₁ s₂ lam = lam * (1 + (r₂ / β₁) * (z + 2 * β₁ - β₂)) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  set α := alphaParam s₁ s₂
  set β₁ := beta1 s₁
  set β₂ := beta2 s₂
  set z := lam - α
  set μ := yMap β₁ β₂ z
  have hβ₁ : β₁ ≠ 0 := by simp [β₁, beta1_apply, hs₁.ne']
  have hβ₂ : β₂ ≠ 0 := by simp [β₂, beta2_apply, hs₂.ne']
  have hμ : μ < -1 := yMap_lt_neg_one_of_mem_gap hs₁ hs₁₂ hlam
  set r₂ := μ + Real.sqrt (μ ^ 2 - 1)
  have hW2 : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hr2_eq : r₂ ^ 2 - 2 * μ * r₂ + 1 = 0 := by
    dsimp [r₂]; linear_combination hW2
  have h2μ : 2 * β₁ * β₂ * μ = z ^ 2 - β₁ ^ 2 - β₂ ^ 2 := by
    simp only [μ, yMap_apply]; field_simp [hβ₁, hβ₂]
  have hlam_z : lam = z - β₁ - β₂ := by
    simp only [z, α, β₁, β₂, alphaParam_apply, beta1_apply, beta2_apply]; ring
  dsimp only [gapLimitFun, gapLimitRatio]
  rw [show alphaParam s₁ s₂ = α from rfl, show beta1 s₁ = β₁ from rfl,
    show beta2 s₂ = β₂ from rfl, show lam - α = z from rfl, show yMap β₁ β₂ z = μ from rfl]
  change (z - β₁ + (β₂ * (β₁ - β₂) * z - β₂ * β₁ ^ 2 - (β₁ - β₂) * β₂ ^ 2) *
      ((μ + Real.sqrt (μ ^ 2 - 1)) / (β₁ * β₂))) -
    β₂ ^ 2 * ((μ + Real.sqrt (μ ^ 2 - 1)) / (β₁ * β₂)) *
      (z - β₂ + -β₂ * β₁ ^ 2 * ((μ + Real.sqrt (μ ^ 2 - 1)) / (β₁ * β₂))) = _
  rw [show μ + Real.sqrt (μ ^ 2 - 1) = r₂ from rfl, hlam_z]
  exact gapLimitFun_factor_alg hβ₁ hβ₂ hr2_eq h2μ

/-- Exact sign behavior of `f_∞(λ)` on `Γ = (2 / s₂, 2 / s₁)`: `f_∞(λ₀) = 0`, `f_∞(λ) < 0` on
`(2 / s₂, λ₀)`, and `f_∞(λ) > 0` on `(λ₀, 2 / s₁)`. -/
theorem gapLimitFun_sign {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    gapLimitFun s₁ s₂ (defectGapLimit s₁ s₂) = 0 ∧
      (∀ lam ∈ Set.Ioo (2 / s₂) (defectGapLimit s₁ s₂), gapLimitFun s₁ s₂ lam < 0) ∧
      (∀ lam ∈ Set.Ioo (defectGapLimit s₁ s₂) (2 / s₁), 0 < gapLimitFun s₁ s₂ lam) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  set α := alphaParam s₁ s₂
  set β₁ := beta1 s₁
  set β₂ := beta2 s₂
  set lam0 := defectGapLimit s₁ s₂
  have hβ₁ : β₁ < 0 := by simp [β₁, beta1_apply, hs₁]
  have hβ₂ : β₂ < 0 := by simp [β₂, beta2_apply, hs₂]
  have hβ₁₂ : β₁ < β₂ := by
    simp only [β₁, β₂, beta1_apply, beta2_apply, neg_lt_neg_iff]; exact inv_strictAnti₀ hs₁ hs₁₂
  have hz0_eq : zShift α lam0 =
      (1 / 2) * (-Real.sqrt (9 * β₁ ^ 2 - 14 * β₁ * β₂ + 9 * β₂ ^ 2) - β₁ - β₂) :=
    zShift_defectGapLimit hs₁ hs₂
  set z₀ := lam0 - α
  have hz0_quad : z₀ ^ 2 + (β₁ + β₂) * z₀ - 2 * (β₁ - β₂) ^ 2 = 0 := by
    have hz' : 2 * z₀ + β₁ + β₂ = -Real.sqrt (9 * β₁ ^ 2 - 14 * β₁ * β₂ + 9 * β₂ ^ 2) := by
      change 2 * (lam0 - α) + β₁ + β₂ = _; rw [← zShift_apply α lam0, hz0_eq]; ring
    have hrad : 0 ≤ 9 * β₁ ^ 2 - 14 * β₁ * β₂ + 9 * β₂ ^ 2 := by
      nlinarith [sq_nonneg (β₁ - β₂), mul_pos (by linarith : 0 < -β₁) (by linarith : 0 < -β₂)]
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hz'
    rw [neg_sq, Real.sq_sqrt hrad] at hsq
    linear_combination hsq / 4
  have hlim_mem := (defectGapLimit_mem_gap hs₁ hs₁₂).2
  have hD_neg : ∀ lam ∈ asymptoticSpectralGap s₁ s₂,
      (lam - α) + 2 * β₁ - β₂ < β₁ := fun lam hlam ↦ by
    have hlam' : lam ∈ Set.Ioo (2 / s₂) (2 / s₁) := by
      rwa [← asymptoticSpectralGap_eq hs₁ hs₁₂]
    have : lam < 2 * s₁⁻¹ := by simpa [div_eq_mul_inv] using hlam'.2
    simp only [α, β₁, β₂, alphaParam_apply, beta1_apply, beta2_apply] at *; linarith
  have hquad_of_zero : ∀ lam ∈ asymptoticSpectralGap s₁ s₂,
      gapLimitFun s₁ s₂ lam = 0 →
        (lam - α) ^ 2 + (β₁ + β₂) * (lam - α) - 2 * (β₁ - β₂) ^ 2 = 0 := fun lam hlam hf0 ↦ by
    rw [gapLimitFun_factor hs₁ hs₁₂ hlam] at hf0
    have hlam_ioo : lam ∈ Set.Ioo (2 / s₂) (2 / s₁) := by
      rwa [← asymptoticSpectralGap_eq hs₁ hs₁₂]
    have hlam_pos : lam ≠ 0 := by linarith [show 0 < 2 / s₂ by positivity, hlam_ioo.1]
    have h1 := (mul_eq_zero.mp hf0).resolve_left hlam_pos
    set z := lam - α
    set μ := yMap β₁ β₂ z
    set r₂ := μ + Real.sqrt (μ ^ 2 - 1)
    set D := z + 2 * β₁ - β₂
    have hD_ne : D ≠ 0 := by linarith [hD_neg lam hlam]
    have hr2D : r₂ = -β₁ / D := by
      have h1' : β₁ + r₂ * D = 0 := by
        have hm := congrArg (fun t : ℝ ↦ β₁ * t) h1
        have halg : β₁ * (1 + r₂ / β₁ * D) = β₁ + r₂ * D := by field_simp [hβ₁.ne]
        linarith
      rw [eq_div_iff hD_ne]; linarith
    have hμ : μ < -1 := yMap_lt_neg_one_of_mem_gap hs₁ hs₁₂ hlam
    have hW2 : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hr2_eq : r₂ ^ 2 - 2 * μ * r₂ + 1 = 0 := by dsimp [r₂]; linear_combination hW2
    rw [hr2D] at hr2_eq
    have h2μ : 2 * β₁ * β₂ * μ = z ^ 2 - β₁ ^ 2 - β₂ ^ 2 := by
      simp only [μ, yMap_apply]; field_simp [hβ₁.ne, hβ₂.ne]
    have hcub : (z - (β₂ - β₁)) * (z ^ 2 + (β₁ + β₂) * z - 2 * (β₁ - β₂) ^ 2) = 0 := by
      have hm := congrArg (fun t : ℝ ↦ β₁ * β₂ * D ^ 2 * t) hr2_eq
      rw [mul_zero] at hm
      have h1' : β₁ * β₂ * D ^ 2 * ((-β₁ / D) ^ 2 - 2 * μ * (-β₁ / D) + 1) =
          β₁ * (β₂ * (β₁ ^ 2 + D ^ 2) + D * (z ^ 2 - β₁ ^ 2 - β₂ ^ 2)) := by
        field_simp [hD_ne]; linear_combination β₁ * D * h2μ
      have h2' : β₂ * (β₁ ^ 2 + D ^ 2) + D * (z ^ 2 - β₁ ^ 2 - β₂ ^ 2) =
          (z - (β₂ - β₁)) * (z ^ 2 + (β₁ + β₂) * z - 2 * (β₁ - β₂) ^ 2) := by
        dsimp [D]; ring
      rw [h1', h2'] at hm
      exact (mul_eq_zero.mp hm).resolve_left hβ₁.ne
    have hne_end : z - (β₂ - β₁) ≠ 0 := by
      simp only [z, α, β₁, β₂, alphaParam_apply, beta1_apply, beta2_apply]
      linarith [show lam < 2 * s₁⁻¹ by simpa [div_eq_mul_inv] using hlam_ioo.2]
    exact (mul_eq_zero.mp hcub).resolve_left hne_end
  have hroots_eq : ∀ lam ∈ asymptoticSpectralGap s₁ s₂,
      gapLimitFun s₁ s₂ lam = 0 → lam = lam0 := fun lam hlam hf0 ↦ by
    have hq := hquad_of_zero lam hlam hf0
    have hfac : (lam - α - z₀) * ((lam - α) + z₀ + β₁ + β₂) = 0 := by
      linear_combination hq - hz0_quad
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · exfalso
      have hlam_ioo : lam ∈ Set.Ioo (2 / s₂) (2 / s₁) := by
        rwa [← asymptoticSpectralGap_eq hs₁ hs₁₂]
      have hlam_hi : lam - α < β₂ - β₁ := by
        simp only [α, β₁, β₂, alphaParam_apply, beta1_apply, beta2_apply]
        linarith [show lam < 2 * s₁⁻¹ by simpa [div_eq_mul_inv] using hlam_ioo.2]
      have h0_eq : z₀ = (1 / 2) *
          (-Real.sqrt (9 * β₁ ^ 2 - 14 * β₁ * β₂ + 9 * β₂ ^ 2) - β₁ - β₂) := by
        dsimp only [z₀]; rw [← zShift_apply α lam0, hz0_eq]
      have hsq : (3 * β₂ - β₁) ^ 2 <
          (Real.sqrt (9 * β₁ ^ 2 - 14 * β₁ * β₂ + 9 * β₂ ^ 2)) ^ 2 := by
        have hrad : 0 ≤ 9 * β₁ ^ 2 - 14 * β₁ * β₂ + 9 * β₂ ^ 2 := by
          nlinarith [sq_nonneg (β₁ - β₂), mul_pos (by linarith : 0 < -β₁) (by linarith : 0 < -β₂)]
        rw [Real.sq_sqrt hrad]
        nlinarith [mul_pos (by linarith : 0 < -β₁) (by linarith : 0 < β₂ - β₁)]
      have hlt_R : 3 * β₂ - β₁ < Real.sqrt (9 * β₁ ^ 2 - 14 * β₁ * β₂ + 9 * β₂ ^ 2) := by
        by_cases h0 : 0 ≤ 3 * β₂ - β₁
        · exact (sq_lt_sq₀ h0 (Real.sqrt_nonneg _)).mp hsq
        · exact lt_of_lt_of_le (not_le.mp h0) (Real.sqrt_nonneg _)
      have hdiff_neg : (β₂ - β₁) + z₀ + β₁ + β₂ < 0 := by linarith
      linarith
  have hf0 : gapLimitFun s₁ s₂ lam0 = 0 := by
    rw [gapLimitFun_factor hs₁ hs₁₂ hlim_mem]
    set D₀ := z₀ + 2 * β₁ - β₂
    set μ₀ := yMap β₁ β₂ z₀
    set r₂₀ := μ₀ + Real.sqrt (μ₀ ^ 2 - 1)
    have hD0_lt : D₀ < β₁ := hD_neg lam0 hlim_mem
    have hr_val : (-β₁ / D₀) ^ 2 - 2 * μ₀ * (-β₁ / D₀) + 1 = 0 := by
      have h2μ : 2 * β₁ * β₂ * μ₀ = z₀ ^ 2 - β₁ ^ 2 - β₂ ^ 2 := by
        simp only [μ₀, yMap_apply]; field_simp [hβ₁.ne, hβ₂.ne]
      have hcub : (z₀ - (β₂ - β₁)) * (z₀ ^ 2 + (β₁ + β₂) * z₀ - 2 * (β₁ - β₂) ^ 2) = 0 := by
        rw [hz0_quad, mul_zero]
      have hid : β₂ * (β₁ ^ 2 + D₀ ^ 2) + D₀ * (z₀ ^ 2 - β₁ ^ 2 - β₂ ^ 2) =
          (z₀ - (β₂ - β₁)) * (z₀ ^ 2 + (β₁ + β₂) * z₀ - 2 * (β₁ - β₂) ^ 2) := by
        dsimp [D₀]; ring
      rw [hcub] at hid
      have hprod : β₂ * (β₁ ^ 2 + 2 * μ₀ * β₁ * D₀ + D₀ ^ 2) = β₂ * 0 := by
        linear_combination hid + D₀ * h2μ
      have hpoly := mul_left_cancel₀ hβ₂.ne hprod
      have hD0_ne : D₀ ≠ 0 := by linarith
      field_simp [hD0_ne]
      linear_combination hpoly
    have hr_in : -1 < -β₁ / D₀ ∧ -β₁ / D₀ < 0 := by
      constructor
      · rw [lt_div_iff_of_neg (by linarith)]; linarith
      · exact div_neg_of_pos_of_neg (by linarith) (by linarith)
    have hμ₀_lt : μ₀ < -1 := yMap_lt_neg_one_of_mem_gap hs₁ hs₁₂ hlim_mem
    have hW2 : Real.sqrt (μ₀ ^ 2 - 1) ^ 2 = μ₀ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hr₁_lt : μ₀ - Real.sqrt (μ₀ ^ 2 - 1) < -1 := by
      have : 0 < Real.sqrt (μ₀ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
      linarith
    have hfac_r : (-β₁ / D₀ - r₂₀) * (-β₁ / D₀ - (μ₀ - Real.sqrt (μ₀ ^ 2 - 1))) = 0 := by
      have hid : (-β₁ / D₀ - r₂₀) * (-β₁ / D₀ - (μ₀ - Real.sqrt (μ₀ ^ 2 - 1))) =
          ((-β₁ / D₀) ^ 2 - 2 * μ₀ * (-β₁ / D₀) + 1) -
            (Real.sqrt (μ₀ ^ 2 - 1) ^ 2 - (μ₀ ^ 2 - 1)) := by
        dsimp [r₂₀]; ring
      rw [hid, hr_val, hW2, sub_self, sub_zero]
    have hr₂_match : r₂₀ = -β₁ / D₀ := by
      rcases mul_eq_zero.mp hfac_r with h | h
      · exact (sub_eq_zero.mp h).symm
      · exfalso; linarith
    rw [hr₂_match, show beta1 s₁ = β₁ from rfl]
    have hD0_ne : D₀ ≠ 0 := by linarith
    have : 1 + (-β₁ / D₀) / β₁ * D₀ = 0 := by field_simp [hβ₁.ne, hD0_ne]; ring
    rw [this, mul_zero]
  have hcont : ContinuousOn (gapLimitFun s₁ s₂) (Set.Ioo (2 / s₂) (2 / s₁)) := by
    have hsq_nz : ∀ x ∈ Set.Ioo (2 / s₂) (2 / s₁),
        yMap β₁ β₂ (x - α) ^ 2 - 1 ≠ 0 := fun x hx ↦ by
      have hx' : x ∈ asymptoticSpectralGap s₁ s₂ := by rwa [asymptoticSpectralGap_eq hs₁ hs₁₂]
      have hμx := yMap_lt_neg_one_of_mem_gap hs₁ hs₁₂ hx'
      nlinarith
    have hcont_r : ContinuousOn (gapLimitRatio s₁ s₂) (Set.Ioo (2 / s₂) (2 / s₁)) := by
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      have hmu : ContinuousAt (fun t : ℝ ↦ yMap β₁ β₂ (t - α)) x := by
        simp only [yMap_apply]
        fun_prop (disch := exact mul_ne_zero (mul_ne_zero two_ne_zero hβ₁.ne) hβ₂.ne)
      unfold gapLimitRatio
      exact (hmu.add ((hmu.pow 2).sub continuousAt_const).sqrt).div_const (beta1 s₁ * beta2 s₂)
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    have hr := (hcont_r x hx).continuousAt (Ioo_mem_nhds hx.1 hx.2)
    unfold gapLimitFun
    fun_prop
  have h_mid : 0 < gapLimitFun s₁ s₂ α := by
    have hα_mem : α ∈ asymptoticSpectralGap s₁ s₂ := by
      rw [asymptoticSpectralGap_eq hs₁ hs₁₂, Set.mem_Ioo]
      dsimp only [α]; rw [alphaParam_apply]
      have hinv := inv_strictAnti₀ hs₁ hs₁₂
      simp only [div_eq_mul_inv]; constructor <;> linarith
    rw [gapLimitFun_factor hs₁ hs₁₂ hα_mem, sub_self]
    have hμ0 : yMap β₁ β₂ 0 = -(β₁ ^ 2 + β₂ ^ 2) / (2 * β₁ * β₂) := by
      simp only [yMap_apply]; ring
    have hsq : yMap β₁ β₂ 0 ^ 2 - 1 = ((β₁ ^ 2 - β₂ ^ 2) / (2 * β₁ * β₂)) ^ 2 := by
      rw [hμ0]; field_simp [hβ₁.ne, hβ₂.ne]; ring
    have hr_val : yMap β₁ β₂ 0 + Real.sqrt (yMap β₁ β₂ 0 ^ 2 - 1) = -β₂ / β₁ := by
      have hpos : 0 < (β₁ ^ 2 - β₂ ^ 2) / (2 * β₁ * β₂) := by
        have : β₂ ^ 2 < β₁ ^ 2 := by nlinarith
        exact div_pos (by linarith) (by nlinarith)
      rw [hsq, Real.sqrt_sq hpos.le, hμ0]
      field_simp [hβ₁.ne, hβ₂.ne]; ring
    rw [show beta1 s₁ = β₁ from rfl, show beta2 s₂ = β₂ from rfl, hr_val]
    have hid : 1 + (-β₂ / β₁) / β₁ * (0 + 2 * β₁ - β₂) = (β₁ - β₂) ^ 2 / β₁ ^ 2 := by
      field_simp [hβ₁.ne]; ring
    rw [hid]
    have hα_pos : 0 < α := by simp only [α, alphaParam_apply]; positivity
    exact mul_pos hα_pos (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hβ₁₂.ne))
      (sq_pos_of_ne_zero hβ₁.ne))
  have h_left_pt : ∃ x₀ ∈ Set.Ioo (2 / s₂) lam0, gapLimitFun s₁ s₂ x₀ < 0 := by
    have hgap0 := (defectGapLimit_mem_gap hs₁ hs₁₂).1
    have hlim_val : Tendsto (gapLimitFun s₁ s₂) (nhdsWithin (2 / s₂) (Set.Ioi (2 / s₂)))
        (nhds ((2 / s₂) * (2 * (β₂ / β₁ - 1)))) := by
      have hα_sub : 2 / s₂ - α = β₁ - β₂ := by
        simp only [α, β₁, β₂, alphaParam_apply, beta1_apply, beta2_apply, div_eq_mul_inv]; ring
      have hy_at : yMap β₁ β₂ (2 / s₂ - α) = -1 := by
        rw [hα_sub]; simp only [yMap_apply]; field_simp [hβ₁.ne, hβ₂.ne]; ring
      have hcont_at : ContinuousAt (gapLimitFun s₁ s₂) (2 / s₂) := by
        have hmu : ContinuousAt (fun t : ℝ ↦ yMap β₁ β₂ (t - α)) (2 / s₂) := by
          simp only [yMap_apply]
          fun_prop (disch := exact mul_ne_zero (mul_ne_zero two_ne_zero hβ₁.ne) hβ₂.ne)
        have hsq_c : ContinuousAt (fun t : ℝ ↦ Real.sqrt (yMap β₁ β₂ (t - α) ^ 2 - 1))
            (2 / s₂) :=
          ((hmu.pow 2).sub continuousAt_const).sqrt
        have hr_c : ContinuousAt (gapLimitRatio s₁ s₂) (2 / s₂) := by
          unfold gapLimitRatio
          exact (hmu.add hsq_c).div_const (beta1 s₁ * beta2 s₂)
        unfold gapLimitFun
        fun_prop
      have hval_at : gapLimitFun s₁ s₂ (2 / s₂) = (2 / s₂) * (2 * (β₂ / β₁ - 1)) := by
        dsimp only [gapLimitFun, gapLimitRatio]
        rw [show beta1 s₁ = β₁ from rfl, show beta2 s₂ = β₂ from rfl,
          show alphaParam s₁ s₂ = α from rfl, hy_at]
        norm_num
        dsimp only [α, β₁, β₂]
        simp only [alphaParam_apply, beta1_apply, beta2_apply, div_eq_mul_inv]
        field_simp [hs₁.ne', hs₂.ne']; ring
      rw [← hval_at]; exact hcont_at.continuousWithinAt
    have hneg_lim : (2 / s₂) * (2 * (β₂ / β₁ - 1)) < 0 := by
      have hrat : β₂ / β₁ < 1 := by rw [div_lt_one_of_neg hβ₁]; exact hβ₁₂
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hlim_val.eventually (Iio_mem_nhds hneg_lim)))
    let ξ := 2 / s₂ + min (δ / 2) ((lam0 - 2 / s₂) / 2)
    have hξ_gt : 2 / s₂ < ξ := by
      dsimp [ξ]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hgap0.1))]
    have hξ_lt : ξ < lam0 := by
      dsimp [ξ]; linarith [min_le_right (δ / 2) ((lam0 - 2 / s₂) / 2), hgap0.1]
    have hξ_dist : dist ξ (2 / s₂) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ_gt)]
      dsimp [ξ]; linarith [min_le_left (δ / 2) ((lam0 - 2 / s₂) / 2)]
    exact ⟨ξ, ⟨hξ_gt, hξ_lt⟩, hball hξ_dist hξ_gt⟩
  refine ⟨hf0, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hx₀_neg⟩ := h_left_pt
    by_contra! hge
    have hne : gapLimitFun s₁ s₂ lam ≠ 0 := fun h0 ↦ by
      have := hroots_eq lam (by
        rw [asymptoticSpectralGap_eq hs₁ hs₁₂]
        exact ⟨hlam.1, hlam.2.trans ((asymptoticSpectralGap_eq hs₁ hs₁₂ ▸ hlim_mem).2)⟩) h0
      linarith [hlam.2]
    have hpos_lam : 0 < gapLimitFun s₁ s₂ lam := lt_of_le_of_ne hge hne.symm
    rcases le_or_gt x₀ lam with hxle | hxlt
    · have hsub : Set.Icc x₀ lam ⊆ Set.Ioo (2 / s₂) (2 / s₁) := fun t ht ↦
        ⟨hx₀.1.trans_le ht.1, ht.2.trans_lt (hlam.2.trans ((asymptoticSpectralGap_eq hs₁ hs₁₂ ▸
          hlim_mem).2))⟩
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hxle (hcont.mono hsub)
        ⟨hx₀_neg.le, hpos_lam.le⟩
      have hr_eq := hroots_eq r (by rw [asymptoticSpectralGap_eq hs₁ hs₁₂]; exact hsub hr_mem) hr0
      linarith [hr_mem.2, hlam.2]
    · have hsub : Set.Icc lam x₀ ⊆ Set.Ioo (2 / s₂) (2 / s₁) := fun t ht ↦
        ⟨hlam.1.trans_le ht.1, ht.2.trans_lt (hx₀.2.trans ((asymptoticSpectralGap_eq hs₁ hs₁₂ ▸
          hlim_mem).2))⟩
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc' hxlt.le (hcont.mono hsub)
        ⟨hx₀_neg.le, hpos_lam.le⟩
      have hr_eq := hroots_eq r (by rw [asymptoticSpectralGap_eq hs₁ hs₁₂]; exact hsub hr_mem) hr0
      linarith [hr_mem.2, hx₀.2]
  · by_contra! hle
    have hne : gapLimitFun s₁ s₂ lam ≠ 0 := fun h0 ↦ by
      have := hroots_eq lam (by
        rw [asymptoticSpectralGap_eq hs₁ hs₁₂]
        exact ⟨((asymptoticSpectralGap_eq hs₁ hs₁₂ ▸ hlim_mem).1).trans hlam.1, hlam.2⟩) h0
      linarith [hlam.1]
    have hneg_lam : gapLimitFun s₁ s₂ lam < 0 := lt_of_le_of_ne hle hne
    have hα_Ioo : α ∈ Set.Ioo lam0 (2 / s₁) :=
      ⟨(defectGapLimit_mem_gap hs₁ hs₁₂).1.2, by
        simp only [α, alphaParam_apply, div_eq_mul_inv]
        linarith [inv_strictAnti₀ hs₁ hs₁₂]⟩
    rcases le_or_gt lam α with hleα | hltα
    · have hsub : Set.Icc lam α ⊆ Set.Ioo (2 / s₂) (2 / s₁) := fun t ht ↦
        ⟨((asymptoticSpectralGap_eq hs₁ hs₁₂ ▸ hlim_mem).1).trans (hlam.1.trans_le ht.1),
          ht.2.trans_lt hα_Ioo.2⟩
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hleα (hcont.mono hsub)
        ⟨hneg_lam.le, h_mid.le⟩
      have hr_eq := hroots_eq r (by rw [asymptoticSpectralGap_eq hs₁ hs₁₂]; exact hsub hr_mem) hr0
      linarith [hr_mem.1, hlam.1]
    · have hsub : Set.Icc α lam ⊆ Set.Ioo (2 / s₂) (2 / s₁) := fun t ht ↦
        ⟨((asymptoticSpectralGap_eq hs₁ hs₁₂ ▸ hlim_mem).1).trans (hα_Ioo.1.trans_le ht.1),
          ht.2.trans_lt hlam.2⟩
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc' hltα.le (hcont.mono hsub)
        ⟨hneg_lam.le, h_mid.le⟩
      have hr_eq := hroots_eq r (by rw [asymptoticSpectralGap_eq hs₁ hs₁₂]; exact hsub hr_mem) hr0
      linarith [hr_mem.1, hα_Ioo.1]

/-- **Proposition 5.1**: for any `0 < s₁ < s₂` and any compact neighborhood
`[λ₀ - ζ, λ₀ + ζ] ⊂ Γ` around `λ₀ = defectGapLimit s₁ s₂` (`ζ > 0`), for all sufficiently large
`m` there exists an eigenvalue `λ ∈ (λ₀ - ζ, λ₀ + ζ) ⊂ Γ` of `defectCapacitanceMatrix m s₁ s₂`. -/
theorem exists_eigenvalue_defectCapacitanceMatrix_near_limit {s₁ s₂ ζ : ℝ} (hs₁ : 0 < s₁)
    (hs₁₂ : s₁ < s₂) (hζ : 0 < ζ)
    (hsub : Set.Icc (defectGapLimit s₁ s₂ - ζ) (defectGapLimit s₁ s₂ + ζ) ⊆
      asymptoticSpectralGap s₁ s₂) :
    ∀ᶠ m : ℕ in atTop, ∃ lam ∈ Set.Ioo (defectGapLimit s₁ s₂ - ζ) (defectGapLimit s₁ s₂ + ζ),
      lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  set α := alphaParam s₁ s₂
  set β₁ := beta1 s₁
  set β₂ := beta2 s₂
  set lam0 := defectGapLimit s₁ s₂
  have hβ₁ : β₁ ≠ 0 := by simp [β₁, beta1_apply, hs₁.ne']
  have hβ₂ : β₂ ≠ 0 := by simp [β₂, beta2_apply, hs₂.ne']
  have hL_gap : lam0 - ζ ∈ asymptoticSpectralGap s₁ s₂ := hsub ⟨le_rfl, by linarith⟩
  have hR_gap : lam0 + ζ ∈ asymptoticSpectralGap s₁ s₂ := hsub ⟨by linarith, le_rfl⟩
  have hL_Ioo : lam0 - ζ ∈ Set.Ioo (2 / s₂) lam0 := by
    have h := hL_gap
    rw [asymptoticSpectralGap_eq hs₁ hs₁₂] at h
    exact ⟨h.1, by linarith⟩
  have hR_Ioo : lam0 + ζ ∈ Set.Ioo lam0 (2 / s₁) := by
    have h := hR_gap
    rw [asymptoticSpectralGap_eq hs₁ hs₁₂] at h
    exact ⟨by linarith, h.2⟩
  have hfL_neg := (gapLimitFun_sign hs₁ hs₁₂).2.1 (lam0 - ζ) hL_Ioo
  have hfR_pos := (gapLimitFun_sign hs₁ hs₁₂).2.2 (lam0 + ζ) hR_Ioo
  have htend : ∀ lam ∈ asymptoticSpectralGap s₁ s₂,
      Tendsto (fun m : ℕ ↦ gapRatioFun m s₁ s₂ lam) atTop (nhds (gapLimitFun s₁ s₂ lam)) := by
    intro lam hlam
    have hR₁ := scaledChebyshevRatio_tendsto_gapLimitRatio hs₁ hs₁₂ hlam
    have hR₂ : Tendsto (fun m : ℕ ↦
        (scaledChebyshevPoly ((m : ℤ) - 2) α β₁ β₂).eval lam /
          (scaledChebyshevPoly ((m : ℤ) - 1) α β₁ β₂).eval lam)
        atTop (nhds (gapLimitRatio s₁ s₂ lam)) := by
      have hshift : Tendsto (fun m : ℕ ↦
            (scaledChebyshevPoly (((m - 1 : ℕ) : ℤ) - 1) α β₁ β₂).eval lam /
              (scaledChebyshevPoly ((m - 1 : ℕ) : ℤ) α β₁ β₂).eval lam)
          atTop (nhds (gapLimitRatio s₁ s₂ lam)) :=
        hR₁.comp (tendsto_sub_atTop_nat 1)
      refine hshift.congr' (Eventually.mono (eventually_ge_atTop 1) fun m hm ↦ ?_)
      rw [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega, show (m : ℤ) - 1 - 1 = (m : ℤ) - 2 by ring]
    dsimp only [gapRatioFun, gapLimitFun]
    exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul hR₁)).sub
      ((tendsto_const_nhds.mul hR₁).mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hR₂))))
  have hevL := (htend (lam0 - ζ) hL_gap).eventually (Iio_mem_nhds hfL_neg)
  have hevR := (htend (lam0 + ζ) hR_gap).eventually (Ioi_mem_nhds hfR_pos)
  filter_upwards [eventually_ge_atTop 2, hevL, hevR] with m hm hfL hfR
  have hP_cont : ∀ k : ℤ, Continuous (fun lam : ℝ ↦
      (scaledChebyshevPoly k α β₁ β₂).eval lam) := fun k ↦ by
    induction scaledChebyshevPoly k α β₁ β₂ using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval_add]; fun_prop
    | monomial n a => simp only [eval_monomial]; fun_prop
  have hcont_m : ContinuousOn (fun lam ↦
      ((lam - α - β₁) * (scaledChebyshevPoly (m : ℤ) α β₁ β₂).eval lam +
        (β₂ * (β₁ - β₂) * (lam - α) - β₂ * β₁ ^ 2 - (β₁ - β₂) * β₂ ^ 2) *
          (scaledChebyshevPoly ((m : ℤ) - 1) α β₁ β₂).eval lam) -
      β₂ ^ 2 * ((lam - α - β₂) * (scaledChebyshevPoly ((m : ℤ) - 1) α β₁ β₂).eval lam +
        (-β₂ * β₁ ^ 2) * (scaledChebyshevPoly ((m : ℤ) - 2) α β₁ β₂).eval lam))
      (Set.Icc (lam0 - ζ) (lam0 + ζ)) := by
    refine Continuous.continuousOn ?_
    exact ((((continuous_id.sub continuous_const).sub continuous_const).mul (hP_cont (m : ℤ))).add
      ((((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const).sub
        continuous_const).mul (hP_cont ((m : ℤ) - 1)))).sub
      (continuous_const.mul
        ((((continuous_id.sub continuous_const).sub continuous_const).mul
          (hP_cont ((m : ℤ) - 1))).add (continuous_const.mul (hP_cont ((m : ℤ) - 2)))))
  have hP_pos_or_neg : ∀ lam ∈ asymptoticSpectralGap s₁ s₂, ∀ k : ℕ,
      (scaledChebyshevPoly (k : ℤ) α β₁ β₂).eval lam ≠ 0 ∧
      0 < (scaledChebyshevPoly (k : ℤ) α β₁ β₂).eval lam *
        (-1 : ℝ) ^ k := fun lam hlam k ↦ by
    have hμ : yMap β₁ β₂ (lam - α) < -1 := yMap_lt_neg_one_of_mem_gap hs₁ hs₁₂ hlam
    rw [scaledChebyshevPoly_eval_eq_chebyshev_U (by omega) hβ₁ hβ₂ α lam, zpow_natCast]
    have hU := (chebyshevU_neg_sign_ge_add_one_of_le_neg_one k hμ.le).1
    have hβ12_pos : 0 < β₁ * β₂ := by
      simp only [β₁, β₂, beta1_apply, beta2_apply, neg_mul_neg]; positivity
    have hU_ne : (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (yMap β₁ β₂ (lam - α)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hU; linarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity]
    refine ⟨mul_ne_zero (pow_ne_zero k hβ12_pos.ne') hU_ne, ?_⟩
    rw [mul_assoc, mul_comm ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval _), mul_pos_iff_of_pos_left
      (pow_pos hβ12_pos k)]
    linarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity]
  let G : ℝ → ℝ := fun lam ↦
    ((lam - α - β₁) * (scaledChebyshevPoly (m : ℤ) α β₁ β₂).eval lam +
      (β₂ * (β₁ - β₂) * (lam - α) - β₂ * β₁ ^ 2 - (β₁ - β₂) * β₂ ^ 2) *
        (scaledChebyshevPoly ((m : ℤ) - 1) α β₁ β₂).eval lam) -
    β₂ ^ 2 * ((lam - α - β₂) * (scaledChebyshevPoly ((m : ℤ) - 1) α β₁ β₂).eval lam +
      (-β₂ * β₁ ^ 2) * (scaledChebyshevPoly ((m : ℤ) - 2) α β₁ β₂).eval lam)
  have hG_rel : ∀ lam ∈ asymptoticSpectralGap s₁ s₂,
      G lam = (scaledChebyshevPoly (m : ℤ) α β₁ β₂).eval lam * gapRatioFun m s₁ s₂ lam := by
    intro lam hlam
    have hPm := (hP_pos_or_neg lam hlam m).1
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have hPm1 := hm1 ▸ (hP_pos_or_neg lam hlam (m - 1)).1
    dsimp only [G, gapRatioFun]
    rw [show alphaParam s₁ s₂ = α from rfl, show beta1 s₁ = β₁ from rfl,
      show beta2 s₂ = β₂ from rfl]
    field_simp [hPm, hPm1]
  have hGL : G (lam0 - ζ) * (-1 : ℝ) ^ m < 0 := by
    rw [hG_rel (lam0 - ζ) hL_gap]
    have hPm := (hP_pos_or_neg (lam0 - ζ) hL_gap m).2
    nlinarith [hfL]
  have hGR : 0 < G (lam0 + ζ) * (-1 : ℝ) ^ m := by
    rw [hG_rel (lam0 + ζ) hR_gap]
    have hPm := (hP_pos_or_neg (lam0 + ζ) hR_gap m).2
    nlinarith [hfR]
  have hcont_s : ContinuousOn (fun lam ↦ G lam * (-1 : ℝ) ^ m)
      (Set.Icc (lam0 - ζ) (lam0 + ζ)) := hcont_m.mul continuousOn_const
  obtain ⟨lam, hlam_Icc, hlam_root⟩ :=
    intermediate_value_Icc (by linarith : lam0 - ζ ≤ lam0 + ζ) hcont_s ⟨hGL.le, hGR.le⟩
  have hlam_G0 : G lam = 0 :=
    (mul_eq_zero.mp hlam_root).resolve_right (pow_ne_zero m (by norm_num))
  have hlam_lt_lo : lam0 - ζ < lam := lt_of_le_of_ne hlam_Icc.1 fun h ↦ by
    rw [h, hlam_G0, zero_mul] at hGL; exact lt_irrefl 0 hGL
  have hlam_lt_hi : lam < lam0 + ζ := lt_of_le_of_ne hlam_Icc.2 fun h ↦ by
    rw [← h, hlam_G0, zero_mul] at hGR; exact lt_irrefl 0 hGR
  refine ⟨lam, ⟨hlam_lt_lo, hlam_lt_hi⟩, ?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_defectCapacitanceMatrix (by omega), eval_mul]
  have hG_poly : eval lam (((X - C (alphaParam s₁ s₂ + beta1 s₁)) *
        scaledChebyshevPoly (m : ℤ) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) +
      (C (beta2 s₂ * (beta1 s₁ - beta2 s₂)) * (X - C (alphaParam s₁ s₂)) -
        C (beta2 s₂ * beta1 s₁ ^ 2 + (beta1 s₁ - beta2 s₂) * beta2 s₂ ^ 2)) *
        scaledChebyshevPoly ((m : ℤ) - 1) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂)) -
      C (beta2 s₂ ^ 2) * ((X - C (alphaParam s₁ s₂ + beta2 s₂)) *
        scaledChebyshevPoly ((m : ℤ) - 1) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂) +
        C (-beta2 s₂ * beta1 s₁ ^ 2) *
          scaledChebyshevPoly ((m : ℤ) - 2) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂))) =
      G lam := by
    simp only [G, α, β₁, β₂, eval_sub, eval_add, eval_mul, eval_X, eval_C]; ring
  rw [hG_poly, hlam_G0, mul_zero]

/-! ## Uniqueness in the Spectral Gap via Cauchy Interlacing (Proposition 5.3) -/

/-- **Proposition 5.3 (at-most-one part)**: for every `m : ℕ` and `0 < s₁ < s₂`, the defect
capacitance matrix has at most one eigenvalue in the asymptotic spectral gap `Γ = (2 / s₂, 2 / s₁)`.
-/
theorem subsingleton_spectrum_defectCapacitanceMatrix_inter_gap (m : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    (spectrum ℝ (defectCapacitanceMatrix m s₁ s₂) ∩ asymptoticSpectralGap s₁ s₂).Subsingleton := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs₁₂
  intro lam₁ ⟨hspec₁, hgap₁⟩ lam₂ ⟨hspec₂, hgap₂⟩
  rcases eq_or_ne lam₁ lam₂ with rfl | hne
  · rfl
  · wlog hlt : lam₁ < lam₂ generalizing lam₁ lam₂
    · exact (this hspec₂ hgap₂ hspec₁ hgap₁ hne.symm
        (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [asymptoticSpectralGap_eq hs₁ hs₁₂, Set.mem_Ioo] at hgap₁
      have hchar : (defectCapacitanceMatrix 0 s₁ s₂).charpoly = X := by
        have hzero : defectCapacitanceMatrix 0 s₁ s₂ = 0 := by
          ext i j; fin_cases i; fin_cases j
          simp [defectCapacitanceMatrix_def, capacitanceMatrix_apply]
        rw [hzero]; simp [Matrix.charpoly]
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def, eval_X] at hspec₁
      linarith [show (0 : ℝ) < 2 / s₂ by positivity]
    · set C := defectCapacitanceMatrix m s₁ s₂
      have hC : C.IsHermitian := by
        change (defectCapacitanceMatrix m s₁ s₂).IsHermitian
        rw [defectCapacitanceMatrix_def]
        exact isHermitian_capacitanceMatrix (N := 4 * m + 1) _
      let iMid : Fin (4 * m + 1) := ⟨2 * m, by omega⟩
      let f : Fin (4 * m) ↪ Fin (4 * m + 1) := iMid.succAboveEmb
      have hinter := Matrix.Interlaces.submatrix hC f
      have hspec1_inc : ∃ i : Fin (Fintype.card (Fin (4 * m + 1))), hC.eigenvaluesInc i = lam₁ := by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
          ← Polynomial.mem_roots (Matrix.charpoly_monic C).ne_zero,
          hC.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map] at hspec₁
        obtain ⟨k, _, hk⟩ := hspec₁
        exact ⟨k.rev, by simpa [Matrix.IsHermitian.eigenvaluesInc_def] using hk⟩
      have hspec2_inc : ∃ j : Fin (Fintype.card (Fin (4 * m + 1))), hC.eigenvaluesInc j = lam₂ := by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
          ← Polynomial.mem_roots (Matrix.charpoly_monic C).ne_zero,
          hC.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map] at hspec₂
        obtain ⟨k, _, hk⟩ := hspec₂
        exact ⟨k.rev, by simpa [Matrix.IsHermitian.eigenvaluesInc_def] using hk⟩
      obtain ⟨i, rfl⟩ := hspec1_inc
      obtain ⟨j, rfl⟩ := hspec2_inc
      have hij : i < j := by
        by_contra hji
        have hle := hC.eigenvaluesInc_mono (not_lt.mp hji)
        linarith
      let k : Fin (Fintype.card (Fin (4 * m))) :=
        ⟨i.1, by have := j.2; have := hij; simp at *; omega⟩
      have hlo : hC.eigenvaluesInc i ≤ (hC.submatrix f).eigenvaluesInc k := by
        simpa [k] using hinter.le_eigenvaluesInc k
      have hhi : (hC.submatrix f).eigenvaluesInc k ≤ hC.eigenvaluesInc j := by
        refine (hinter.eigenvaluesInc_le k).trans (hC.eigenvaluesInc_mono ?_)
        change k.1 + (Fintype.card (Fin (4 * m + 1)) - Fintype.card (Fin (4 * m))) ≤ j.1
        simp only [Fintype.card_fin, k]; omega
      set μ := (hC.submatrix f).eigenvaluesInc k
      have hμ_gap : μ ∈ asymptoticSpectralGap s₁ s₂ := by
        rw [asymptoticSpectralGap_eq hs₁ hs₁₂, Set.mem_Ioo] at hgap₁ hgap₂ ⊢
        exact ⟨hgap₁.1.trans_le hlo, hhi.trans_lt hgap₂.2⟩
      have hμ_spec : μ ∈ spectrum ℝ (C.submatrix f f) := by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
          ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
          (hC.submatrix f).roots_charpoly_eq_eigenvalues₀, Multiset.mem_map]
        refine ⟨k.rev, Finset.mem_val.mpr (Finset.mem_univ _), ?_⟩
        simp [μ, Matrix.IsHermitian.eigenvaluesInc_def]
      let e : Fin (2 * m) ⊕ Fin (2 * m) ≃ Fin (4 * m) :=
        finSumFinEquiv.trans (finCongr (by omega : 2 * m + 2 * m = 4 * m))
      let B := evenTwoToeplitz m (beta2 s₂) 0 (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂)
      let B' := evenTwoToeplitz m 0 (beta2 s₂) (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂)
      have hfrom : Matrix.fromBlocks B 0 0 B' =
          Matrix.reindex e.symm e.symm (C.submatrix f f) := by
        have he_inl : ∀ t : Fin (2 * m), iMid.succAbove (e (Sum.inl t)) = ⟨t.1, by omega⟩ := by
          intro t; apply Fin.ext
          simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
            Fin.succAbove, Fin.lt_def, iMid]
          split_ifs with h
          · simp
          · exfalso; simp only [Fin.val_castSucc, Fin.val_cast, Fin.val_castAdd] at h; omega
        have he_inr : ∀ t : Fin (2 * m),
            iMid.succAbove (e (Sum.inr t)) = ⟨2 * m + 1 + t.1, by omega⟩ := by
          intro t; apply Fin.ext
          simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
            Fin.succAbove, Fin.lt_def, iMid]
          split_ifs with h
          · exfalso; simp only [Fin.val_castSucc, Fin.val_cast, Fin.val_natAdd] at h; omega
          · simp only [Fin.val_succ, Fin.val_cast, Fin.val_natAdd]; omega
        ext x y
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          f, iMid, Fin.succAboveEmb_apply]
        rcases x with x | x <;> rcases y with y | y
        · rw [he_inl x, he_inl y]
          simp only [Matrix.fromBlocks_apply₁₁, C, defectCapacitanceMatrix_def,
            capacitanceMatrix_apply, B, evenTwoToeplitz_apply, Fin.ext_iff]
          by_cases hxy : x = y
          · subst hxy
            have hxlt : x.1 < 4 * m + 1 - 1 := by omega
            simp only [↓reduceIte, hxlt, ↓reduceDIte]
            by_cases hx0 : x.1 = 0
            · have hx_pos2m : 0 < 2 * m := by omega
              simp only [hx0, Nat.not_lt_zero, ↓reduceDIte, zero_add, ↓reduceIte,
                defectDimerSpacings_apply, hx_pos2m, Even.zero, alphaParam_apply, beta2_apply]
              split_ifs <;> ring
            · have hx_pos : 0 < x.1 := by omega
              have hx_lt : x.1 < 2 * m := x.2
              have hx1_lt : x.1 - 1 < 2 * m := by omega
              have hpar : Even (x.1 - 1) ↔ ¬ Even x.1 := by
                rw [Nat.even_iff, Nat.even_iff]; omega
              simp only [hx_pos, ↓reduceDIte, defectDimerSpacings_apply, hx1_lt, hx_lt, hpar,
                hx0, ↓reduceIte, add_zero, alphaParam_apply]
              by_cases he : Even x.1 <;> simp [he, add_comm]
          · have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
            simp only [hxy', ↓reduceIte]
            by_cases h12 : x.1 + 1 = y.1
            · have hx_lt : x.1 < 2 * m := x.2
              simp only [h12, ↓reduceIte, ↓reduceDIte, defectDimerSpacings_apply, hx_lt,
                beta1_apply, beta2_apply]
              by_cases he : Even x.1 <;> simp [he]
            · by_cases h21 : y.1 + 1 = x.1
              · have hy_lt : y.1 < 2 * m := y.2
                simp only [h12, h21, ↓reduceIte, ↓reduceDIte, defectDimerSpacings_apply, hy_lt,
                  beta1_apply, beta2_apply]
                by_cases he : Even y.1 <;> simp [he]
              · simp [h12, h21]
        · rw [he_inl x, he_inr y]
          have hne : (⟨x.1, by omega⟩ : Fin (4 * m + 1)) ≠ ⟨2 * m + 1 + y.1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have h12 : ¬ (x.1 + 1 = 2 * m + 1 + y.1) := by omega
          have h21 : ¬ (2 * m + 1 + y.1 + 1 = x.1) := by omega
          simp [Matrix.fromBlocks_apply₁₂, C, defectCapacitanceMatrix_def,
            capacitanceMatrix_apply, hne, h12, h21]
        · rw [he_inr x, he_inl y]
          have hne : (⟨2 * m + 1 + x.1, by omega⟩ : Fin (4 * m + 1)) ≠ ⟨y.1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have h12 : ¬ (2 * m + 1 + x.1 + 1 = y.1) := by omega
          have h21 : ¬ (y.1 + 1 = 2 * m + 1 + x.1) := by omega
          simp [Matrix.fromBlocks_apply₂₁, C, defectCapacitanceMatrix_def,
            capacitanceMatrix_apply, hne, h12, h21]
        · rw [he_inr x, he_inr y]
          simp only [Matrix.fromBlocks_apply₂₂, C, defectCapacitanceMatrix_def,
            capacitanceMatrix_apply, B', evenTwoToeplitz_apply, Fin.ext_iff]
          have hev_x : Even (2 * m + 1 + x.1) ↔ ¬ Even x.1 := by
            rw [Nat.even_iff, Nat.even_iff]; omega
          have hev_y : Even (2 * m + 1 + y.1) ↔ ¬ Even y.1 := by
            rw [Nat.even_iff, Nat.even_iff]; omega
          by_cases hxy : x = y
          · subst hxy
            have hpos : 0 < 2 * m + 1 + x.1 := by omega
            have hnlt1 : ¬ (2 * m + 1 + x.1 - 1 < 2 * m) := by omega
            have hnlt2 : ¬ (2 * m + 1 + x.1 < 2 * m) := by omega
            have hev_prev : Even (2 * m + 1 + x.1 - 1) ↔ Even x.1 := by
              rw [Nat.even_iff, Nat.even_iff]; omega
            simp only [↓reduceIte, hpos, ↓reduceDIte, defectDimerSpacings_apply, hnlt1, hev_prev]
            by_cases htop : x.1 + 1 = 2 * m
            · have hnlt_top : ¬ (2 * m + 1 + x.1 < 4 * m + 1 - 1) := by omega
              have hodd_x : ¬ Even x.1 := by rw [Nat.even_iff]; omega
              simp only [hnlt_top, ↓reduceDIte, add_zero, hodd_x, ↓reduceIte, htop,
                alphaParam_apply, beta2_apply]
              split_ifs <;> ring
            · have hlt_top : 2 * m + 1 + x.1 < 4 * m + 1 - 1 := by omega
              simp only [hlt_top, ↓reduceDIte, hnlt2, hev_x, htop, ↓reduceIte, add_zero,
                alphaParam_apply]
              by_cases he : Even x.1 <;> simp [he, add_comm]
          · have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
            have hne_c : 2 * m + 1 + x.1 ≠ 2 * m + 1 + y.1 := by omega
            have h12_eq : (2 * m + 1 + x.1 + 1 = 2 * m + 1 + y.1) ↔ x.1 + 1 = y.1 := by omega
            have h21_eq : (2 * m + 1 + y.1 + 1 = 2 * m + 1 + x.1) ↔ y.1 + 1 = x.1 := by omega
            simp only [hxy', hne_c, ↓reduceIte, h12_eq, h21_eq]
            by_cases h12 : x.1 + 1 = y.1
            · have hnlt : ¬ (2 * m + 1 + x.1 < 2 * m) := by omega
              simp only [h12, ↓reduceIte, ↓reduceDIte, defectDimerSpacings_apply, hnlt, hev_x,
                beta1_apply, beta2_apply]
              by_cases he : Even x.1 <;> simp [he]
            · by_cases h21 : y.1 + 1 = x.1
              · have hnlt : ¬ (2 * m + 1 + y.1 < 2 * m) := by omega
                simp only [h12, h21, ↓reduceIte, ↓reduceDIte, defectDimerSpacings_apply, hnlt,
                  hev_y, beta1_apply, beta2_apply]
                by_cases he : Even y.1 <;> simp [he]
              · simp [h12, h21]
      have hsub_block : C.submatrix f f = Matrix.reindex e e (Matrix.fromBlocks B 0 0 B') := by
        rw [hfrom]; ext a b; simp [Matrix.reindex_apply]
      have hB_root : B.charpoly.eval μ = 0 := by
        have hspec' := hμ_spec
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hsub_block, Matrix.charpoly_reindex,
          Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.IsRoot.def, eval_mul,
          show B'.charpoly = B.charpoly from evenTwoToeplitz_zero_right_charpoly m (beta2 s₂)
            (alphaParam s₁ s₂) (beta1 s₁) (beta2 s₂)] at hspec'
        rcases mul_eq_zero.mp hspec' with h | h <;> exact h
      exact (evenTwoToeplitz_a_zero_not_root_on_gap hm hs₁ hs₁₂ hμ_gap hB_root).elim

/-- **Proposition 5.3 (existence and uniqueness for large `m`)**: for `0 < s₁ < s₂`, for all
sufficiently large `m : ℕ` there exists a unique eigenvalue of `defectCapacitanceMatrix m s₁ s₂`
in `asymptoticSpectralGap s₁ s₂`. -/
theorem existsUnique_eigenvalue_defectCapacitanceMatrix_mem_gap {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs₁₂ : s₁ < s₂) :
    ∀ᶠ m : ℕ in atTop, ∃! lam : ℝ,
      lam ∈ asymptoticSpectralGap s₁ s₂ ∧
        lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂) := by
  set lam0 := defectGapLimit s₁ s₂
  have hmem : lam0 ∈ Set.Ioo (2 / s₂) (2 / s₁) := by
    rw [← asymptoticSpectralGap_eq hs₁ hs₁₂]
    exact (defectGapLimit_mem_gap hs₁ hs₁₂).2
  set ζ := min (lam0 - 2 / s₂) (2 / s₁ - lam0) / 2
  have hζ : 0 < ζ := half_pos (lt_min (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2))
  have hsub : Set.Icc (lam0 - ζ) (lam0 + ζ) ⊆ asymptoticSpectralGap s₁ s₂ := fun t ht ↦ by
    rw [asymptoticSpectralGap_eq hs₁ hs₁₂, Set.mem_Ioo]
    have hlo : 2 * ζ ≤ lam0 - 2 / s₂ := by
      dsimp [ζ]; linarith [min_le_left (lam0 - 2 / s₂) (2 / s₁ - lam0)]
    have hhi : 2 * ζ ≤ 2 / s₁ - lam0 := by
      dsimp [ζ]; linarith [min_le_right (lam0 - 2 / s₂) (2 / s₁ - lam0)]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  filter_upwards [exists_eigenvalue_defectCapacitanceMatrix_near_limit hs₁ hs₁₂ hζ hsub]
    with m ⟨lam, hlam_Ioo, hlam_spec⟩
  refine ⟨lam, ⟨hsub ⟨hlam_Ioo.1.le, hlam_Ioo.2.le⟩, hlam_spec⟩, fun lam' ⟨hgap', hspec'⟩ ↦ ?_⟩
  exact subsingleton_spectrum_defectCapacitanceMatrix_inter_gap m hs₁ hs₁₂
    ⟨hspec', hgap'⟩ ⟨hlam_spec, hsub ⟨hlam_Ioo.1.le, hlam_Ioo.2.le⟩⟩

/-- **Section 5.2 Remark**: for any general `m : ℕ`, if an eigenvector of
`defectCapacitanceMatrix m s₁ s₂` has eigenvalue in `Γ`, that eigenvalue is unique in `Γ`. -/
theorem unique_in_gap_of_exists (m : ℕ) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂)
    {lam₁ lam₂ : ℝ} (hgap₁ : lam₁ ∈ asymptoticSpectralGap s₁ s₂)
    (hgap₂ : lam₂ ∈ asymptoticSpectralGap s₁ s₂)
    {v₁ v₂ : Fin (4 * m + 1) → ℝ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (heig₁ : defectCapacitanceMatrix m s₁ s₂ *ᵥ v₁ = lam₁ • v₁)
    (heig₂ : defectCapacitanceMatrix m s₁ s₂ *ᵥ v₂ = lam₂ • v₂) : lam₁ = lam₂ := by
  have hspec : ∀ {lam : ℝ} {v : Fin (4 * m + 1) → ℝ}, v ≠ 0 →
      defectCapacitanceMatrix m s₁ s₂ *ᵥ v = lam • v →
        lam ∈ spectrum ℝ (defectCapacitanceMatrix m s₁ s₂) := fun {lam v} hv heig ↦ by
    have hker : (lam • (1 : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℝ) -
        defectCapacitanceMatrix m s₁ s₂) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
    have hdet : (lam • (1 : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℝ) -
        defectCapacitanceMatrix m s₁ s₂).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hker⟩
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly]
    change Polynomial.evalRingHom lam (defectCapacitanceMatrix m s₁ s₂).charmatrix.det = 0
    rw [RingHom.map_det]
    convert hdet using 2
    ext i j
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_boole]
    by_cases hij : i = j <;> simp [hij]
  exact subsingleton_spectrum_defectCapacitanceMatrix_inter_gap m hs₁ hs₁₂
    ⟨hspec hv₁ heig₁, hgap₁⟩ ⟨hspec hv₂ heig₂, hgap₂⟩

/-- Counterexample for the Proposition 5.3 proof inequality erratum: for `s₁ = 1`, `s₂ = 3`,
`m = 1` (so `β₁ = -1 ≤ -2/3 = 2 β₂`) and `z = 0 ∈ (β₂, β₂ - β₁)`, the paper's proof claims
`R(z) < L(z)`, whereas `L(0) = -3 < -3/10 = R(0)` (so `L(z) < R(z)` is what actually holds). -/
theorem prop53_proof_RL_erratum_counterexample :
    let β₁ := beta1 1
    let β₂ := beta2 3
    let z : ℝ := 0
    let μ := yMap β₁ β₂ z
    let L := -β₁ * β₂ / (-β₂ * z + β₂ ^ 2)
    let R := (Polynomial.Chebyshev.U ℝ ((1 : ℤ) - 1)).eval μ /
      (Polynomial.Chebyshev.U ℝ (1 : ℤ)).eval μ
    β₁ ≤ 2 * β₂ ∧ z ∈ Set.Ioo β₂ (β₂ - β₁) ∧ ¬ (R < L) ∧ L < R := by
  simp only [beta1_apply, beta2_apply, yMap_apply, inv_one]
  have h1 : (-1 : ℝ) ≤ 2 * (-3⁻¹) := by norm_num
  have h2 : (0 : ℝ) ∈ Set.Ioo (-3⁻¹ : ℝ) (-3⁻¹ - -1) := ⟨by norm_num, by norm_num⟩
  have hU0 : (Polynomial.Chebyshev.U ℝ ((1 : ℤ) - 1)).eval
      ((0 ^ 2 - (-1 : ℝ) ^ 2 - (-3⁻¹ : ℝ) ^ 2) / (2 * -1 * -3⁻¹)) = 1 := by
    simp [Polynomial.Chebyshev.U_zero]
  have hU1 : (Polynomial.Chebyshev.U ℝ (1 : ℤ)).eval
      ((0 ^ 2 - (-1 : ℝ) ^ 2 - (-3⁻¹ : ℝ) ^ 2) / (2 * -1 * -3⁻¹)) = -(10 / 3) := by
    simp only [Polynomial.Chebyshev.U_one, eval_mul, eval_ofNat, eval_X]
    norm_num
  rw [hU0, hU1]
  refine ⟨h1, h2, by norm_num, by norm_num⟩

end Papers.arxiv_2312_09667
