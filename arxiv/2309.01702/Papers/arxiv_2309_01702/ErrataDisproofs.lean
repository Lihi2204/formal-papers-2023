module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2309_01702.GevreySeries
public import Papers.arxiv_2309_01702.MomentFunctions
public import Papers.arxiv_2309_01702.NagumoNorms
public import Papers.arxiv_2309_01702.Polydisc
public import Papers.arxiv_2309_01702.RegularMoments

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Counterexamples for Source Discrepancies (Sections 2–4, `arXiv:2309.01702`)

Counterexamples falsifying four minor typographical or boundary discrepancies in Sections 2–4 of
Remy–Suwińska (`arXiv:2309.01702v1`, `nonlinear_moment_PDE_V11.tex`), alongside pointers to the
sharp repaired theorems in `MomentFunctions`, `RegularMoments`, and `NagumoDeriv`.

## Main declarations

* `not_integrable_inv_mul_classicalKernel_E_near_zero`: falsifies the `L175` claim
  (Definition 2.1, item 2(b)) that $t^{-1} E(t)$ is integrable at zero in
  $S_\pi(\pi(2 - s))$; the sharp repair is integrability at infinity
  (`KernelPairLtTwo.E_integrable_infty` in `MomentFunctions`).
* `not_exists_gamma_shift_one_bounds`: falsifies the `L223` `\G{j}` macro typo
  (Proposition 2.6, Eq. (4)) giving $\Gamma(1 + (s + 1)j)$ instead of
  $\Gamma(1 + s j)$; the sharp repair is `IsMomentFunction.exists_gamma_bounds` in
  `MomentFunctions`.
* `not_stirling_ratio_upper_forall_nat`, `not_stirling_ratio_lower_forall_nat`: falsify the
  `L244`, `L246`, `L250` (Example 2.8) Stirling ratio inequalities claimed for all
  $j \in \mathbb{N}$ with $j^s$ (failing at $j = 0$); the sharp repair with $(j + 1)^s$ is
  `isRegularMomentFunction_gamma` in `RegularMoments`.
* `not_same_radius_gevrey_nagumo_alpha_zero` and
  `not_same_radius_isGevreyOrder_zero_nagumo_alpha_zero`: falsify the `L545`
  (Proposition 4.12) claim that a $0$-Gevrey series on $D_r$ satisfies
  the $\alpha = 0$ modified Nagumo norm bound at the same radius $r$, via normalized Rudin–Shapiro
  polynomials; the sharp shrunk-radius repair on $0 < r' < r$ is
  `exists_modifiedNagumoNorm_natCast_smul_le_of_lt` in `NagumoDeriv`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2309_01702

/-! ### Section 2.1, `L175` (Definition 2.1): Near-Zero Integrability Failure -/

section KernelNearZero

/-- Falsification of `L175` (Definition 2.1, item 2(b)): for every `0 < s < 2`,
the classical Mittag-Leffler kernel `classicalKernel_E s` satisfies `E(0) = 1`, so
`r ↦ ‖(-r)⁻¹ * E(-r)‖` blows up like `r⁻¹` near `0` along the ray `θ = π` (which lies in
`S_π(π(2 - s))`) and is not integrable on `(0, 1)`. The sharp repaired condition is integrability at
infinity (`KernelPairLtTwo.E_integrable_infty` in `MomentFunctions`). -/
theorem not_integrable_inv_mul_classicalKernel_E_near_zero {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ¬ MeasureTheory.IntegrableOn
      (fun r : ℝ ↦
        ‖((r : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I))⁻¹ *
          classicalKernel_E s ((r : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I))‖)
      (Set.Ioo 0 1) := by
  have hk := kernelPairLtTwo_classical hs0 hs2
  have hE0 : classicalKernel_E s 0 = 1 := by
    have hite : HasSum (fun j : ℕ ↦ (0 : ℂ) ^ j / gammaMomentFunction s j) 1 := by
      refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun j ↦ ?_
      cases j with
      | zero => simp [hk.m_zero]
      | succ j => simp
    exact (hk.E_hasSum 0).unique hite
  let φ : ℝ → ℂ := fun r ↦ classicalKernel_E s ((r : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I))
  have hcont : Continuous fun r : ℝ ↦ ‖φ r‖ :=
    Continuous.norm (hk.E_entire.continuous.comp (Complex.continuous_ofReal.mul continuous_const))
  have hφ0 : ‖φ 0‖ = 1 := by simp [φ, hE0]
  obtain ⟨δ₀, hδ₀, hδ₀_bd⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (1 / 2) (by norm_num)
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀ zero_lt_one
  have hδ_le : δ ≤ 1 := min_le_right δ₀ 1
  have hφ_ge : ∀ r ∈ Set.Ioo (0 : ℝ) δ, (1 / 2 : ℝ) ≤ ‖φ r‖ := fun r hr ↦ by
    have hdist : dist r 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2.trans_le (min_le_left δ₀ 1)
    have hball := hδ₀_bd hdist
    rw [Real.dist_eq, hφ0] at hball
    linarith [(abs_lt.mp hball).1]
  intro hInt
  have hInt_δ := hInt.mono_set (Set.Ioo_subset_Ioo_right hδ_le)
  have hInt_2 := hInt_δ.const_mul (2 : ℝ)
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ r⁻¹) (volume.restrict (Set.Ioo 0 δ)) :=
    (continuousOn_inv₀.mono fun r hr ↦ (mem_Ioo.mp hr).1.ne').aestronglyMeasurable
      measurableSet_Ioo
  have hInt_inv : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ioo 0 δ) := by
    refine hInt_2.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 < r := hr.1
    have hnorm_ray : ‖((r : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I))⁻¹‖ = r⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
    have hnorm_ge : (1 / 2 : ℝ) * r⁻¹ ≤
        ‖((r : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I))⁻¹ * φ r‖ := by
      rw [norm_mul, hnorm_ray, mul_comm (1 / 2 : ℝ) r⁻¹]
      exact mul_le_mul_of_nonneg_left (hφ_ge r hr) (inv_nonneg.mpr hr0.le)
    linarith
  have hInterval : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ_pos.le).mpr hInt_inv
  rcases intervalIntegrable_inv_iff.mp hInterval with hzero | hnotmem
  · exact hδ_pos.ne hzero
  · exact hnotmem Set.left_mem_uIcc

end KernelNearZero

/-! ### Section 2.1, `L223` (Proposition 2.6, Eq. (4)): Shifted-Order Gamma Macro Typo -/

section GammaShiftTypo

private lemma factorial_mul_pow_le_factorial_add (j k : ℕ) :
    j.factorial * (j + 1) ^ k ≤ (j + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, pow_succ]
    calc j.factorial * ((j + 1) ^ k * (j + 1))
        = (j + 1) * (j.factorial * (j + 1) ^ k) := by ring
      _ ≤ (j + k + 1) * (j + k).factorial := Nat.mul_le_mul (by omega) ih

/-- Falsification of `L223` (Proposition 2.6, Eq. (4)): the source macro
`\G{j}` expands to `Γ(1 + (s + 1) * j)` rather than `Γ(1 + s * j)`. For `gammaMomentFunction 1`,
`momentSeq (gammaMomentFunction 1) j = j!` cannot satisfy `c * a^j * (2j)! ≤ j!` for all `j : ℕ`.
The sharp bound with `Γ(1 + s * j)` is `IsMomentFunction.exists_gamma_bounds` in
`MomentFunctions`. -/
theorem not_exists_gamma_shift_one_bounds :
    ¬ ∃ c > 0, ∃ C > 0, ∃ a > 0, ∃ A > 0, ∀ j : ℕ,
      c * a ^ j * Real.Gamma (1 + ((1 : ℝ) + 1) * (j : ℝ)) ≤
        momentSeq (gammaMomentFunction 1) j ∧
      momentSeq (gammaMomentFunction 1) j ≤
        C * A ^ j * Real.Gamma (1 + ((1 : ℝ) + 1) * (j : ℝ)) := by
  rintro ⟨c, hc, _, _, a, ha, _, _, hbd⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (2 / a)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 / c)
  let j : ℕ := max N₁ N₂
  have hj1 : 2 / a ≤ (j : ℝ) + 1 := by
    have h1 : (N₁ : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_max_left N₁ N₂
    linarith
  have hj2 : 1 / c < (2 : ℝ) ^ j := by
    have h1 : (N₂ : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_max_right N₁ N₂
    have h2 : (j : ℝ) < ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    push_cast at h2
    linarith
  have hlo := (hbd j).1
  rw [momentSeq_gammaMomentFunction zero_lt_one j, one_mul, add_comm 1 (j : ℝ),
    Real.Gamma_nat_eq_factorial] at hlo
  have hG2 : Real.Gamma (1 + ((1 : ℝ) + 1) * (j : ℝ)) = ((2 * j).factorial : ℝ) := by
    rw [show 1 + ((1 : ℝ) + 1) * (j : ℝ) = ((2 * j : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  rw [hG2] at hlo
  have hfac_le : (j.factorial : ℝ) * ((j : ℝ) + 1) ^ j ≤ ((2 * j).factorial : ℝ) := by
    have hnat := factorial_mul_pow_le_factorial_add j j
    rw [← two_mul] at hnat
    exact_mod_cast hnat
  have ha_ge : 2 ≤ a * ((j : ℝ) + 1) := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp hj1
  have hpow_ge : (2 : ℝ) ^ j ≤ a ^ j * ((j : ℝ) + 1) ^ j := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ zero_le_two ha_ge j
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr j.factorial_pos
  have hc_gt : 1 < c * (2 : ℝ) ^ j := (div_lt_iff₀' hc).mp (by simpa [one_div] using hj2)
  have hcontra : (j.factorial : ℝ) < c * a ^ j * ((2 * j).factorial : ℝ) := by
    calc (j.factorial : ℝ) = 1 * (j.factorial : ℝ) := (one_mul _).symm
      _ < (c * (2 : ℝ) ^ j) * (j.factorial : ℝ) := mul_lt_mul_of_pos_right hc_gt hfac_pos
      _ ≤ (c * (a ^ j * ((j : ℝ) + 1) ^ j)) * (j.factorial : ℝ) := by gcongr
      _ = c * a ^ j * ((j.factorial : ℝ) * ((j : ℝ) + 1) ^ j) := by ring
      _ ≤ c * a ^ j * ((2 * j).factorial : ℝ) := by gcongr
  linarith

end GammaShiftTypo

/-! ### Section 2.1, `L244`, `L246`, `L250` (`Example 2.8`): Failure at `j = 0` -/

section StirlingZero

/-- Falsification of `L244`–`L246` (`Example 2.8`): the upper ratio inequality with `j^s` fails
at `j = 0` (illustrated for `s = 1 / 2`, where the LHS is `1 / Γ(1 / 2) > 0` while the RHS is `0`).
The sharp repaired regularity proof using `(j + 1)^s` is `isRegularMomentFunction_gamma` in
`RegularMoments`. -/
theorem not_stirling_ratio_upper_forall_nat :
    ¬ (∀ j : ℕ,
      Real.Gamma (1 + (j : ℝ) * (1 / 2 : ℝ)) /
          Real.Gamma (1 + (j : ℝ) * (1 / 2 : ℝ) - (1 / 2 : ℝ)) ≤
        (1 + 1 / (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) * Real.exp 1 *
          (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (j : ℝ) ^ (1 / 2 : ℝ)) := by
  intro h
  have h0 := h 0
  norm_num [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h0
  have hpos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  linarith [inv_pos.mpr hpos]

/-- Falsification of `L244` and `L250` (`Example 2.8`): the lower ratio inequality with `j^s`
fails at `j = 0` (illustrated for `s = 3 / 2`, where `Γ(-1 / 2) < 0` makes the RHS strictly
negative while the LHS is `0`). The sharp repaired regularity proof using `(j + 1)^s` is
`isRegularMomentFunction_gamma` in `RegularMoments`. -/
theorem not_stirling_ratio_lower_forall_nat :
    ¬ (∀ j : ℕ,
      Real.exp (-(3 / 2 : ℝ) - 1) * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * (j : ℝ) ^ (3 / 2 : ℝ) ≤
        Real.Gamma (1 + (j : ℝ) * (3 / 2 : ℝ)) /
          Real.Gamma (1 + (j : ℝ) * (3 / 2 : ℝ) - (3 / 2 : ℝ))) := by
  intro h
  have h0 := h 0
  norm_num [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] at h0
  have hrec : Real.Gamma (-(1 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) * Real.Gamma (-(1 / 2 : ℝ)) :=
    Real.Gamma_add_one (by norm_num)
  rw [show (-(1 / 2 : ℝ) + 1 : ℝ) = 1 / 2 by norm_num] at hrec
  have hpos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hneg : Real.Gamma (-(1 / 2 : ℝ)) < 0 := by linarith
  have hinv_neg : (Real.Gamma (-(1 / 2 : ℝ)))⁻¹ < 0 := inv_lt_zero.mpr hneg
  linarith

end StirlingZero

/-! ### Section 4, `L545` (Proposition 4.12): Same-Radius Failure for `α = 0` -/

section RudinShapiro

private noncomputable def rudinShapiroPair : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (1, 1)
  | n + 1 =>
      let (p, q) := rudinShapiroPair n
      (p + Polynomial.X ^ (2 ^ n) * q, p - Polynomial.X ^ (2 ^ n) * q)

private noncomputable def rudinShapiroP (n : ℕ) : Polynomial ℂ :=
  (rudinShapiroPair n).1

private noncomputable def rudinShapiroQ (n : ℕ) : Polynomial ℂ :=
  (rudinShapiroPair n).2

private lemma rudinShapiroP_zero : rudinShapiroP 0 = 1 := rfl

private lemma rudinShapiroQ_zero : rudinShapiroQ 0 = 1 := rfl

private lemma rudinShapiroP_succ (n : ℕ) :
    rudinShapiroP (n + 1) = rudinShapiroP n + Polynomial.X ^ (2 ^ n) * rudinShapiroQ n :=
  rfl

private lemma rudinShapiroQ_succ (n : ℕ) :
    rudinShapiroQ (n + 1) = rudinShapiroP n - Polynomial.X ^ (2 ^ n) * rudinShapiroQ n :=
  rfl

private lemma rudinShapiro_coeff_spec (n : ℕ) :
    (∀ k < 2 ^ n,
      ‖(rudinShapiroP n).coeff k‖ = 1 ∧ ‖(rudinShapiroQ n).coeff k‖ = 1) ∧
    (∀ k ≥ 2 ^ n,
      (rudinShapiroP n).coeff k = 0 ∧ (rudinShapiroQ n).coeff k = 0) := by
  induction n with
  | zero =>
    constructor
    · intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      simp [rudinShapiroP_zero, rudinShapiroQ_zero]
    · intro k hk
      have hk0 : k ≠ 0 := by simp at hk; omega
      simp [rudinShapiroP_zero, rudinShapiroQ_zero, Polynomial.coeff_one, hk0]
  | succ n ih =>
    have hpow_succ : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    constructor
    · intro k hk
      rw [rudinShapiroP_succ, rudinShapiroQ_succ, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow_mul']
      by_cases hkn : k < 2 ^ n
      · have hnot : ¬ 2 ^ n ≤ k := not_le.mpr hkn
        simp only [hnot, ↓reduceIte, add_zero, sub_zero]
        exact ⟨(ih.1 k hkn).1, (ih.1 k hkn).1⟩
      · have hge : 2 ^ n ≤ k := le_of_not_gt hkn
        have hlt : k - 2 ^ n < 2 ^ n := by omega
        have hp0 : (rudinShapiroP n).coeff k = 0 := (ih.2 k hge).1
        simp only [hge, ↓reduceIte, hp0, zero_add, zero_sub, norm_neg]
        exact ⟨(ih.1 (k - 2 ^ n) hlt).2, (ih.1 (k - 2 ^ n) hlt).2⟩
    · intro k hk
      have hge : 2 ^ n ≤ k := by omega
      have hsub : 2 ^ n ≤ k - 2 ^ n := by omega
      rw [rudinShapiroP_succ, rudinShapiroQ_succ, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow_mul']
      simp only [hge, ↓reduceIte, (ih.2 k hge).1, (ih.2 (k - 2 ^ n) hsub).2, add_zero, sub_zero,
        and_self]

private lemma rudinShapiro_natDegree_lt (n : ℕ) :
    (rudinShapiroP n).natDegree < 2 ^ n ∧ (rudinShapiroQ n).natDegree < 2 ^ n := by
  induction n with
  | zero => simp [rudinShapiroP_zero, rudinShapiroQ_zero]
  | succ n ih =>
    have hmulP : (Polynomial.X ^ (2 ^ n) * rudinShapiroQ n).natDegree < 2 ^ (n + 1) := by
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X ^ (2 ^ n)) (q := rudinShapiroQ n)
      have h2 : (Polynomial.X ^ (2 ^ n) : Polynomial ℂ).natDegree = 2 ^ n :=
        Polynomial.natDegree_X_pow (2 ^ n)
      omega
    have hp_lt : (rudinShapiroP n).natDegree < 2 ^ (n + 1) := by omega
    rw [rudinShapiroP_succ, rudinShapiroQ_succ]
    refine ⟨?_, ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hp_lt hmulP)
    · exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hp_lt hmulP)

private lemma rudinShapiro_norm_sq_add (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rudinShapiroP n).eval z‖ ^ 2 + ‖(rudinShapiroQ n).eval z‖ ^ 2 = (2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero =>
    simp [rudinShapiroP_zero, rudinShapiroQ_zero]
    norm_num
  | succ n ih =>
    simp only [rudinShapiroP_succ, rudinShapiroQ_succ, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rw [parallelogram_law_with_norm ℂ ((rudinShapiroP n).eval z)
      (z ^ 2 ^ n * (rudinShapiroQ n).eval z), norm_mul, norm_pow, hz, one_pow, one_mul, ih,
      pow_succ']
    ring

private lemma rudinShapiro_norm_le (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(rudinShapiroP n).eval z‖ ≤ Real.sqrt ((2 : ℝ) ^ (n + 1)) := by
  let f : ℂ → ℂ := fun w ↦ (rudinShapiroP n).eval w
  have hd : Differentiable ℂ f := by
    have hsum : f = fun w ↦
        ∑ k ∈ Finset.range (2 ^ n), (rudinShapiroP n).coeff k * w ^ k := by
      ext w
      exact Polynomial.eval_eq_sum_range' (rudinShapiro_natDegree_lt n).1 w
    rw [hsum]
    exact Differentiable.fun_sum fun k _ ↦ (differentiable_const _).mul (differentiable_id.pow k)
  have hfront : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖f w‖ ≤ Real.sqrt ((2 : ℝ) ^ (n + 1)) := by
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
    have hsq := rudinShapiro_norm_sq_add n hw
    have hle : ‖f w‖ ^ 2 ≤ (2 : ℝ) ^ (n + 1) := by
      nlinarith [sq_nonneg ‖(rudinShapiroQ n).eval w‖]
    exact Real.le_sqrt_of_sq_le hle
  have hz_cl : z ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]
    exact hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl hfront hz_cl

private noncomputable def rudinShapiroTerm (j : ℕ) :
    HolomorphicPolydisc (fun _ : Fin 1 ↦ (2 : ℝ)) :=
  HolomorphicOn.of (polydisc (fun _ : Fin 1 ↦ (2 : ℝ)))
    (fun x ↦
      ((((2 : ℝ) ^ (j ^ 2) * Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (rudinShapiroP (2 * j ^ 2)).eval (x 0))
    (by
      have heval : Differentiable ℂ (fun w : ℂ ↦ (rudinShapiroP (2 * j ^ 2)).eval w) := by
        have hsum : (fun w : ℂ ↦ (rudinShapiroP (2 * j ^ 2)).eval w) =
            fun w ↦ ∑ k ∈ Finset.range (2 ^ (2 * j ^ 2)),
              (rudinShapiroP (2 * j ^ 2)).coeff k * w ^ k := by
          ext w
          exact Polynomial.eval_eq_sum_range' (rudinShapiro_natDegree_lt (2 * j ^ 2)).1 w
        rw [hsum]
        exact Differentiable.fun_sum fun k _ ↦
          (differentiable_const _).mul (differentiable_id.pow k)
      exact ((differentiable_const _).mul
        (heval.comp (differentiable_apply 0))).differentiableOn)

private noncomputable def rudinShapiroSeries :
    PowerSeries (HolomorphicPolydisc (fun _ : Fin 1 ↦ (2 : ℝ))) :=
  PowerSeries.mk rudinShapiroTerm

private lemma sqrt_two_pow_two_mul_add_one (m : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (2 * m + 1)) = (2 : ℝ) ^ m * Real.sqrt 2 := by
  rw [pow_succ, mul_comm 2 m, pow_mul, Real.sqrt_mul (sq_nonneg ((2 : ℝ) ^ m)),
    Real.sqrt_sq (pow_nonneg zero_le_two m)]

private lemma norm_extend_rudinShapiroTerm_le (j : ℕ) {x : Fin 1 → ℂ}
    (hx : x ∈ uniformPolydisc 1 1) :
    ‖HolomorphicOn.extend (rudinShapiroTerm j) x‖ ≤ 1 := by
  let ρ : Fin 1 → ℝ := fun _ ↦ 2
  have hx_poly : x ∈ polydisc ρ := by
    refine mem_polydisc_iff.mpr fun d ↦ ?_
    have hlt := mem_uniformPolydisc_iff.mp hx d
    linarith
  rw [rudinShapiroTerm, HolomorphicOn.extend_of_mem _ _ hx_poly]
  have hx0_le : ‖x 0‖ ≤ 1 := (mem_uniformPolydisc_iff.mp hx 0).le
  have hnorm_p := rudinShapiro_norm_le (2 * j ^ 2) hx0_le
  rw [sqrt_two_pow_two_mul_add_one (j ^ 2)] at hnorm_p
  have hc_pos : 0 < ((2 : ℝ) ^ (j ^ 2) * Real.sqrt 2)⁻¹ := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  calc ((2 : ℝ) ^ (j ^ 2) * Real.sqrt 2)⁻¹ * ‖(rudinShapiroP (2 * j ^ 2)).eval (x 0)‖
      ≤ ((2 : ℝ) ^ (j ^ 2) * Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ (j ^ 2) * Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left hnorm_p hc_pos.le
    _ = 1 := inv_mul_cancel₀ (by positivity)

private lemma taylorCoeff_rudinShapiroTerm (j : ℕ) (α : Fin 1 → ℕ) :
    taylorCoeff (rudinShapiroTerm j) α =
      ((((2 : ℝ) ^ (j ^ 2) * Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (rudinShapiroP (2 * j ^ 2)).coeff (α 0) := by
  let ρ : Fin 1 → ℝ := fun _ ↦ 2
  have hρ : ∀ d : Fin 1, 0 < ρ d := fun _ ↦ by norm_num
  let c : (Fin 1 → ℕ) → ℂ := fun β ↦
    ((((2 : ℝ) ^ (j ^ 2) * Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (rudinShapiroP (2 * j ^ 2)).coeff (β 0)
  let S : Finset (Fin 1 → ℕ) := (Finset.range (2 ^ (2 * j ^ 2))).image (fun k _ ↦ k)
  have hEq : c = taylorCoeff (rudinShapiroTerm j) := by
    refine eq_taylorCoeff_of_hasSum hρ (rudinShapiroTerm j) fun z hz ↦ ?_
    rw [rudinShapiroTerm, HolomorphicOn.extend_of_mem _ _ hz]
    have hzero : ∀ β ∉ S, (∏ d, z d ^ β d) * c β = 0 := by
      intro β hβ
      have hge : 2 ^ (2 * j ^ 2) ≤ β 0 := by
        by_contra hlt
        push Not at hlt
        apply hβ
        refine Finset.mem_image.mpr ⟨β 0, Finset.mem_range.mpr hlt, ?_⟩
        ext d
        fin_cases d
        rfl
      have hc0 : (rudinShapiroP (2 * j ^ 2)).coeff (β 0) = 0 :=
        ((rudinShapiro_coeff_spec (2 * j ^ 2)).2 (β 0) hge).1
      simp [c, hc0]
    have hsum : HasSum (fun β ↦ (∏ d, z d ^ β d) * c β) (∑ β ∈ S, (∏ d, z d ^ β d) * c β) :=
      hasSum_sum_of_ne_finset_zero hzero
    have hsum_eq :
        (∑ β ∈ S, (∏ d, z d ^ β d) * c β) =
          ((((2 : ℝ) ^ (j ^ 2) * Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (rudinShapiroP (2 * j ^ 2)).eval (z 0) := by
      dsimp only [S]
      rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ congrFun h 0)]
      rw [Polynomial.eval_eq_sum_range' (rudinShapiro_natDegree_lt (2 * j ^ 2)).1 (z 0),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [c]
      ring
    rwa [hsum_eq] at hsum
  exact (congrFun hEq α).symm

private lemma modifiedNagumoNorm_rudinShapiroTerm (j : ℕ) :
    modifiedNagumoNorm (0 : Fin 1 → ℝ) 1 (fun _ : Fin 1 ↦ (1 : ℝ)) (rudinShapiroTerm j) =
      (2 : ℝ) ^ (j ^ 2) / Real.sqrt 2 := by
  rw [modifiedNagumoNorm_zero_alpha]
  let S : Finset (Fin 1 → ℕ) := (Finset.range (2 ^ (2 * j ^ 2))).image (fun k _ ↦ k)
  have hzero : ∀ β ∉ S, ‖taylorCoeff (rudinShapiroTerm j) β‖ * (1 : ℝ) ^ (∑ d, β d) = 0 := by
    intro β hβ
    have hge : 2 ^ (2 * j ^ 2) ≤ β 0 := by
      by_contra hlt
      push Not at hlt
      apply hβ
      refine Finset.mem_image.mpr ⟨β 0, Finset.mem_range.mpr hlt, ?_⟩
      ext d
      fin_cases d
      rfl
    have hc0 : (rudinShapiroP (2 * j ^ 2)).coeff (β 0) = 0 :=
      ((rudinShapiro_coeff_spec (2 * j ^ 2)).2 (β 0) hge).1
    rw [taylorCoeff_rudinShapiroTerm, hc0]
    simp
  rw [tsum_eq_sum hzero]
  have hc_pos : 0 < ((2 : ℝ) ^ (j ^ 2) * Real.sqrt 2)⁻¹ := by positivity
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have h2_ne : (2 : ℝ) ^ (j ^ 2) ≠ 0 := by positivity
  dsimp only [S]
  rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ congrFun h 0)]
  have hterm : ∀ k ∈ Finset.range (2 ^ (2 * j ^ 2)),
      ‖taylorCoeff (rudinShapiroTerm j) (fun _ ↦ k)‖ * (1 : ℝ) ^ (∑ _d : Fin 1, k) =
        ((2 : ℝ) ^ (j ^ 2) * Real.sqrt 2)⁻¹ := fun k hk ↦ by
    rw [one_pow, mul_one, taylorCoeff_rudinShapiroTerm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le,
      ((rudinShapiro_coeff_spec (2 * j ^ 2)).1 k (Finset.mem_range.mp hk)).1, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rw [show 2 * j ^ 2 = j ^ 2 + j ^ 2 by ring, pow_add]
  field_simp [h2_ne, hsqrt_ne]

/-- Falsification of `L545` (Proposition 4.12) for `α = 0` at the
same radius `r`: there exists a `0`-Gevrey formal power series `u` on `D_2 ⊂ ℂ¹` bounded by `1` on
`D_1` (formed from normalized Rudin–Shapiro polynomials of degree `< 2^(2 j^2)`) whose `α = 0`
modified Nagumo norm at radius `r = 1` equals `2^(j^2) / √2`, growing superexponentially in `j`.
The sharp shrunk-radius repair on `0 < r' < r` is `exists_modifiedNagumoNorm_natCast_smul_le_of_lt`
in `NagumoDeriv`. -/
theorem not_same_radius_gevrey_nagumo_alpha_zero :
    let ρ : Fin 1 → ℝ := fun _ ↦ 2
    let s : Fin 1 → ℝ := fun _ ↦ 1
    ∃ (u : PowerSeries (HolomorphicPolydisc ρ)),
      (∀ j : ℕ, ∀ x ∈ uniformPolydisc 1 1,
        ‖HolomorphicOn.extend (PowerSeries.coeff j u) x‖ ≤
          1 * 1 ^ j * Real.Gamma (1 + 0 * (j : ℝ))) ∧
        ¬ ∃ A > 0, ∃ B > 0, ∀ j : ℕ,
          modifiedNagumoNorm 0 1 s (PowerSeries.coeff j u) ≤
            A * B ^ j * Real.Gamma (1 + 0 * (j : ℝ)) := by
  dsimp only
  refine ⟨rudinShapiroSeries, ?_, ?_⟩
  · intro j x hx
    simp only [rudinShapiroSeries, PowerSeries.coeff_mk, one_pow, mul_one, zero_mul, add_zero,
      Real.Gamma_one]
    exact norm_extend_rudinShapiroTerm_le j hx
  · rintro ⟨A, hA, B, hB, hbd⟩
    obtain ⟨K, hK⟩ := exists_nat_ge B
    obtain ⟨M, hM⟩ := exists_nat_ge (A * Real.sqrt 2)
    let j : ℕ := K + M + 1
    have hB_le : B ≤ (2 : ℝ) ^ K :=
      hK.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    have hM_lt : A * Real.sqrt 2 < (2 : ℝ) ^ M :=
      hM.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
    have hj_exp : M + K * j ≤ j ^ 2 := by
      have h1 : M < j := by dsimp [j]; omega
      have h2 : K + 1 ≤ j := by dsimp [j]; omega
      nlinarith
    have h2_pow : (2 : ℝ) ^ (M + K * j) ≤ (2 : ℝ) ^ (j ^ 2) :=
      pow_le_pow_right₀ (by norm_num) hj_exp
    have hj_bd := hbd j
    simp only [rudinShapiroSeries, PowerSeries.coeff_mk, zero_mul, add_zero, Real.Gamma_one,
      mul_one] at hj_bd
    rw [modifiedNagumoNorm_rudinShapiroTerm j] at hj_bd
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hmul_le : (2 : ℝ) ^ (j ^ 2) ≤ A * Real.sqrt 2 * B ^ j := by
      have h1 := (div_le_iff₀ hsqrt_pos).mp hj_bd
      linarith
    have hpow_B : B ^ j ≤ ((2 : ℝ) ^ K) ^ j := pow_le_pow_left₀ hB.le hB_le j
    have hstrict : A * Real.sqrt 2 * B ^ j < (2 : ℝ) ^ (j ^ 2) := by
      calc A * Real.sqrt 2 * B ^ j
          ≤ A * Real.sqrt 2 * ((2 : ℝ) ^ K) ^ j := by gcongr
        _ < (2 : ℝ) ^ M * ((2 : ℝ) ^ K) ^ j := by
            exact mul_lt_mul_of_pos_right hM_lt (by positivity)
        _ = (2 : ℝ) ^ (M + K * j) := by rw [← pow_mul, ← pow_add]
        _ ≤ (2 : ℝ) ^ (j ^ 2) := h2_pow
    linarith

/-- Formulation of `not_same_radius_gevrey_nagumo_alpha_zero` explicitly phrased in terms of
`IsGevreyOrder 0 u` on `HolomorphicPolydisc (fun _ : Fin 1 ↦ 2)`. -/
theorem not_same_radius_isGevreyOrder_zero_nagumo_alpha_zero :
    let ρ : Fin 1 → ℝ := fun _ ↦ 2
    let s : Fin 1 → ℝ := fun _ ↦ 1
    ∃ (u : PowerSeries (HolomorphicPolydisc ρ)),
      IsGevreyOrder 0 u ∧
        ¬ ∃ A > 0, ∃ B > 0, ∀ j : ℕ,
          modifiedNagumoNorm 0 1 s (PowerSeries.coeff j u) ≤
            A * B ^ j * Real.Gamma (1 + 0 * (j : ℝ)) := by
  dsimp only
  obtain ⟨u, hu_bd, hu_not⟩ := not_same_radius_gevrey_nagumo_alpha_zero
  refine ⟨u, ?_, hu_not⟩
  rw [isGevreyOrder_def]
  refine ⟨le_rfl, 1, zero_lt_one, ?_, 1, zero_lt_one, 1, zero_lt_one, hu_bd⟩
  rw [lt_minRadius_iff]
  intro _
  norm_num

end RudinShapiro

end Papers.arxiv_2309_01702
