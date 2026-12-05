/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On Orlicz classes defined
   in terms of associated weight functions", arXiv:2301.11594, https://arxiv.org/abs/2301.11594,
   DOI: https://doi.org/10.1007/s00605-024-01991-x. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11594.WeightSequences

import PaperLib.Analysis.Ultradifferentiable.LogWeight
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Canonical Weight Sequence Examples and Asymptotics

Concrete weight sequences from Section 2 and Section 7 of Gerhard
Schindl, *On Orlicz classes defined in terms of associated weight functions* (`arXiv:2301.11594`,
`Orlicz.tex`): Gevrey sequences $G^s$, $q$-Gevrey power sequences
$M^{q,n}$, power-logarithm weights $\omega_s$, and the asymptotic equivalence
$\omega_{M^{q,n}} \sim \omega_{n/(n-1)}$.

## Main declarations

* `gevreySeq`, `weightQuot_gevreySeq_succ`, `weightQuot_gevreySeq`, `isLCWeight_gevreySeq`,
  `hasModerateGrowth_gevreySeq`: Gevrey sequences $G^s = (j!^s)_j$.
* `qPowSeq`, `qPowSeq_zero`, `weightQuot_qPowSeq`, `strictMonoOn_weightQuot_qPowSeq`,
  `strictMono_weightQuot_qPowSeq`, `isLCWeight_qPowSeq`: $q$-Gevrey power sequences
  $M^{q,n} = (q^{j^n})_j$.
* `powerLogWeight`, `assocWeight_qPowSeq_asymp`: power-logarithm weight
  $\omega_s(t) = \max\{0, \log(t)^s\}$ and the asymptotic equivalence
  $\omega_{M^{q,n}} \sim \omega_{n/(n-1)}$ for $q, n > 1$.

## Source correspondence

* Section 2.1 (`Example`, lines 186–193) and Section 7 (`Examples \ref{Delta2rem}`,
  `\ref{mgstrongerrem}`, `\ref{Deltasquareexample}`, `Corollary \ref{nabla2notDelta3cor}`,
  and Section 7.5): `gevreySeq`, `qPowSeq`, `powerLogWeight`, `assocWeight_qPowSeq_asymp`.

## Formalization Notes

None.
-/

open Filter Set Topology
open scoped Ultradifferentiable

namespace Papers.arxiv_2301_11594

@[expose] public section

/-! ### Canonical weight sequence examples and asymptotics -/

/-- The Gevrey sequence `G^s` defined by `G^s_j = (j!) ^ s`. -/
noncomputable def gevreySeq (s : ℝ) (j : ℕ) : ℝ := (j.factorial : ℝ) ^ s
theorem gevreySeq_def (s : ℝ) (j : ℕ) : gevreySeq s j = (j.factorial : ℝ) ^ s := rfl
@[simp, grind =]
theorem gevreySeq_apply (s : ℝ) (j : ℕ) : gevreySeq s j = (j.factorial : ℝ) ^ s := rfl
/-- Successive quotients of `gevreySeq s`: `weightQuot (gevreySeq s) (j + 1) = (j + 1) ^ s`. -/
theorem weightQuot_gevreySeq_succ (s : ℝ) (j : ℕ) :
    Ultradifferentiable.weightQuot (gevreySeq s) (j + 1) = ((j + 1 : ℕ) : ℝ) ^ s := by
  rw [Ultradifferentiable.weightQuot_succ, gevreySeq_apply, gevreySeq_apply,
    Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)) s).ne']
/-- Successive quotients of `gevreySeq s` for `j ≥ 1`: `weightQuot (gevreySeq s) j = j ^ s`. -/
theorem weightQuot_gevreySeq (s : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    Ultradifferentiable.weightQuot (gevreySeq s) j = (j : ℝ) ^ s := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩; exact weightQuot_gevreySeq_succ s k
/-- For `s > 0`, `gevreySeq s` belongs to `IsLCWeight`. -/
theorem isLCWeight_gevreySeq {s : ℝ} (hs : 0 < s) : IsLCWeight (gevreySeq s) := by
  rw [show gevreySeq s = weightPow (fun j : ℕ ↦ (j.factorial : ℝ)) s from
    funext fun j ↦ by simp [gevreySeq_apply, weightPow_apply]]
  exact isLCWeight_weightPow
    ⟨Ultradifferentiable.isWeightSeq_factorial, Ultradifferentiable.isProperWeight_factorial⟩ hs
/-- For `s ≥ 0`, `gevreySeq s` has moderate growth. -/
theorem hasModerateGrowth_gevreySeq {s : ℝ} (hs : 0 ≤ s) :
    Ultradifferentiable.HasModerateGrowth (gevreySeq s) := by
  rw [show gevreySeq s = weightPow (fun j : ℕ ↦ (j.factorial : ℝ)) s from
    funext fun j ↦ by simp [gevreySeq_apply, weightPow_apply]]
  exact hasModerateGrowth_weightPow Ultradifferentiable.isWeightSeq_factorial
    Ultradifferentiable.hasModerateGrowth_factorial hs
/-- The `q`-Gevrey power sequence `M^{q, n}` defined by `M^{q, n}_j = q ^ (j ^ n)`. -/
noncomputable def qPowSeq (q n : ℝ) (j : ℕ) : ℝ := q ^ ((j : ℝ) ^ n)
theorem qPowSeq_def (q n : ℝ) (j : ℕ) : qPowSeq q n j = q ^ ((j : ℝ) ^ n) := rfl
@[simp, grind =]
theorem qPowSeq_apply (q n : ℝ) (j : ℕ) : qPowSeq q n j = q ^ ((j : ℝ) ^ n) := rfl
theorem qPowSeq_zero (q : ℝ) {n : ℝ} (hn : n ≠ 0) : qPowSeq q n 0 = 1 := by simp [qPowSeq_apply, hn]
/-- Successive quotients of `qPowSeq q n` for `q > 0` and `j ≥ 1`. -/
theorem weightQuot_qPowSeq {q : ℝ} (hq : 0 < q) (n : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    Ultradifferentiable.weightQuot (qPowSeq q n) j =
      q ^ ((j : ℝ) ^ n - ((j - 1 : ℕ) : ℝ) ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Ultradifferentiable.weightQuot_succ, Nat.add_sub_cancel, qPowSeq_apply, qPowSeq_apply,
    Real.rpow_sub hq]
private lemma rpow_diff_strictMono {n : ℝ} (hn : 1 < n) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ n - ((k - 1 : ℕ) : ℝ) ^ n < ((k + 1 : ℕ) : ℝ) ^ n - (k : ℝ) ^ n := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  rw [Nat.cast_sub hk, Nat.cast_one, show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
  have hdiff : ∀ a b : ℝ, ContinuousOn (fun x : ℝ ↦ x ^ n) (Set.Icc a b) := fun _ _ ↦
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hn0.le
  obtain ⟨c₁, hc₁, hs1⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ n)
    (fun x ↦ n * x ^ (n - 1)) (by linarith : (k : ℝ) - 1 < (k : ℝ)) (hdiff _ _) fun x hx ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt
        (by have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith) hx.1).ne')
  obtain ⟨c₂, hc₂, hs2⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ n)
    (fun x ↦ n * x ^ (n - 1)) (by linarith : (k : ℝ) < (k : ℝ) + 1) (hdiff _ _) fun x hx ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt (Nat.cast_nonneg k) hx.1).ne')
  have hc1_nn : 0 ≤ c₁ := by have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith [hc₁.1]
  rw [show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring, div_one] at hs1
  rw [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, div_one] at hs2
  rw [← hs1, ← hs2]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hc1_nn (hc₁.2.trans hc₂.1) hn1) hn0
private lemma strictMonoOn_Ici_one_of_lt_succ {f : ℕ → ℝ} (h : ∀ k ≥ 1, f k < f (k + 1)) :
    StrictMonoOn f (Set.Ici 1) := fun i hi j _ hij ↦ by
  have hi1 : 1 ≤ i := hi
  induction j, hij using Nat.le_induction with
  | base => exact h i hi1
  | succ k hk ih =>
    have hk1 : 1 ≤ k := Nat.le_trans hi1 (Nat.le_of_succ_le hk)
    exact (ih (Set.mem_Ici.mpr hk1)).trans (h k hk1)
/-- For `1 < q` and `1 < n`, the quotients of `qPowSeq q n` are strictly increasing on
`Set.Ici 1`. -/
theorem strictMonoOn_weightQuot_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) :
    StrictMonoOn (Ultradifferentiable.weightQuot (qPowSeq q n)) (Set.Ici 1) := by
  have hq0 : 0 < q := by linarith
  refine strictMonoOn_Ici_one_of_lt_succ fun k hk ↦ ?_
  rw [weightQuot_qPowSeq hq0 n hk, weightQuot_qPowSeq hq0 n (by omega), Nat.add_sub_cancel]
  exact Real.rpow_lt_rpow_of_exponent_lt hq (rpow_diff_strictMono hn hk)
/-- Strict monotonicity of `weightQuot (qPowSeq q n)` for `1 ≤ i < j`. -/
theorem strictMono_weightQuot_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) :
    Ultradifferentiable.weightQuot (qPowSeq q n) i <
      Ultradifferentiable.weightQuot (qPowSeq q n) j :=
  strictMonoOn_weightQuot_qPowSeq hq hn hi (hi.trans hij.le) hij
/-- For `1 < q` and `1 < n`, `qPowSeq q n` belongs to `IsLCWeight`. -/
theorem isLCWeight_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) : IsLCWeight (qPowSeq q n) := by
  have hq0 : 0 < q := by linarith
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  have hws : Ultradifferentiable.IsWeightSeq (qPowSeq q n) := by
    rw [isWeightSeq_iff_pos_logConvex]
    refine ⟨fun j ↦ Real.rpow_pos_of_pos hq0 _, qPowSeq_zero q hn0.ne', ?_, fun k hk ↦ ?_⟩
    · rw [qPowSeq_zero q hn0.ne', qPowSeq_apply]; simpa using Real.one_le_rpow hq.le zero_le_one
    · have hle_exp : 2 * (k : ℝ) ^ n ≤ ((k - 1 : ℕ) : ℝ) ^ n + ((k + 1 : ℕ) : ℝ) ^ n := by
        linarith [rpow_diff_strictMono hn hk]
      rw [qPowSeq_apply, qPowSeq_apply, qPowSeq_apply, ← Real.rpow_natCast (q ^ _),
        ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0, mul_comm ((k : ℝ) ^ n)]
      exact Real.rpow_le_rpow_of_exponent_le hq.le
        (by simpa [show ((2 : ℕ) : ℝ) = 2 by norm_num] using hle_exp)
  refine ⟨hws, (Ultradifferentiable.isProperWeight_iff _).mpr ?_⟩
  refine ((tendsto_rpow_atTop_of_base_gt_one q hq).comp
    ((tendsto_rpow_atTop hn1).comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  simp only [Function.comp_apply, qPowSeq_apply, ← Real.rpow_mul hq0.le,
    ← Real.rpow_neg_one (j : ℝ), ← Real.rpow_add (Nat.cast_pos.mpr hj), sub_eq_add_neg]
/-- The logarithmic power weight function `ω_s(t) = max 0 (log t)^s`. -/
noncomputable def powerLogWeight (s t : ℝ) : ℝ := if t ≤ 1 then 0 else (Real.log t) ^ s
theorem powerLogWeight_def (s t : ℝ) :
    powerLogWeight s t = if t ≤ 1 then 0 else (Real.log t) ^ s := rfl
@[simp, grind =]
theorem powerLogWeight_apply (s t : ℝ) :
    powerLogWeight s t = if t ≤ 1 then 0 else (Real.log t) ^ s := rfl

private lemma qPowSeq_log_term_le {q n x : ℝ} (hq : 1 < q) (hn : 1 < n) (hx : 0 < x) (j : ℕ) :
    (j : ℝ) * x - Real.log q * (j : ℝ) ^ n ≤
      (Real.log q) ^ (-(n - 1)⁻¹) * x ^ (n / (n - 1)) := by
  have hα : 0 < Real.log q := Real.log_pos hq
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  have hs : n / (n - 1) = 1 + (n - 1)⁻¹ := by field_simp [hn1.ne']; ring
  have hxs : x * x ^ (n - 1)⁻¹ = x ^ (n / (n - 1)) := by rw [hs, Real.rpow_add hx, Real.rpow_one]
  by_cases hj : (j : ℝ) ≤ (x / Real.log q) ^ (n - 1)⁻¹
  · have h2 : (j : ℝ) * x ≤ (Real.log q) ^ (-(n - 1)⁻¹) * x ^ (n / (n - 1)) := calc
      (j : ℝ) * x ≤ (x / Real.log q) ^ (n - 1)⁻¹ * x := mul_le_mul_of_nonneg_right hj hx.le
      _ = (Real.log q) ^ (-(n - 1)⁻¹) * (x ^ (n - 1)⁻¹ * x) := by
          rw [div_eq_mul_inv, Real.mul_rpow hx.le (inv_pos.mpr hα).le,
            Real.inv_rpow hα.le, ← Real.rpow_neg hα.le]; ring
      _ = (Real.log q) ^ (-(n - 1)⁻¹) * x ^ (n / (n - 1)) := by
          rw [mul_comm (x ^ (n - 1)⁻¹) x, hxs]
    exact (sub_le_self _ (mul_nonneg hα.le (Real.rpow_nonneg (Nat.cast_nonneg j) n))).trans h2
  · push Not at hj
    have hpow_ge : x / Real.log q ≤ (j : ℝ) ^ (n - 1) := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hx.le hα.le) _) hj.le hn1.le
      rwa [← Real.rpow_mul (div_nonneg hx.le hα.le), inv_mul_cancel₀ hn1.ne', Real.rpow_one] at hr
    have hj_pos : 0 < (j : ℝ) := lt_of_le_of_lt (Real.rpow_nonneg (div_nonneg hx.le hα.le) _) hj
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg j)) hα.le
    rw [show Real.log q * ((j : ℝ) * (x / Real.log q)) = (j : ℝ) * x by field_simp [hα.ne'],
      show Real.log q * ((j : ℝ) * (j : ℝ) ^ (n - 1)) = Real.log q * (j : ℝ) ^ n by
        congr 1; nth_rw 1 [← Real.rpow_one (j : ℝ)]
        rw [← Real.rpow_add hj_pos]; congr 1; ring] at h2
    exact (sub_nonpos.mpr h2).trans
      (mul_nonneg (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hx.le _))

private lemma qPowSeq_exists_log_term_ge {q n x : ℝ} (hq : 1 < q) (hn : 1 < n) (hx : 0 < x) :
    let c₀ : ℝ := (2 * Real.log q) ^ (-(n - 1)⁻¹)
    ∃ j : ℕ, (c₀ / 4) * x ^ (n / (n - 1)) - (4 / c₀) ^ (n - 1) ≤
      (j : ℝ) * x - Real.log q * (j : ℝ) ^ n := by
  intro c₀; have hα : 0 < Real.log q := Real.log_pos hq
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  have hxs_split : x * x ^ (n - 1)⁻¹ = x ^ (n / (n - 1)) := by
    rw [show n / (n - 1) = 1 + (n - 1)⁻¹ by field_simp [hn1.ne']; ring,
      Real.rpow_add hx, Real.rpow_one]
  let C₂ : ℝ := c₀ / 4; let C₃ : ℝ := (4 / c₀) ^ (n - 1)
  let u : ℝ := c₀ * x ^ (n - 1)⁻¹; have hu_pos : 0 < u := mul_pos hc₀ (Real.rpow_pos_of_pos hx _)
  refine ⟨Nat.floor u, ?_⟩
  by_cases hu1 : u < 1
  · rw [Nat.floor_eq_zero.mpr hu1]
    simp only [Nat.cast_zero, zero_mul, Real.zero_rpow hn0.ne', mul_zero, sub_self]
    have h1_inv : x ^ (n - 1)⁻¹ < 1 / c₀ := by
      rw [show x ^ (n - 1)⁻¹ = u / c₀ by dsimp only [u]; field_simp [hc₀.ne']]
      exact div_lt_div_of_pos_right hu1 hc₀
    have hx_small : x < (1 / c₀) ^ (n - 1) := by
      have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hx.le _) h1_inv hn1
      rwa [← Real.rpow_mul hx.le, inv_mul_cancel₀ hn1.ne', Real.rpow_one] at hr
    have hC₂_le : C₂ * x ^ (n / (n - 1)) ≤ x := by
      rw [show C₂ * x ^ (n / (n - 1)) = (u / 4) * x by dsimp only [C₂, u]; rw [← hxs_split]; ring]
      nlinarith
    have h1c₀_le : (1 / c₀) ^ (n - 1) ≤ C₃ :=
      Real.rpow_le_rpow (by positivity) (by gcongr; norm_num) hn1.le
    dsimp only [C₂, C₃] at hC₂_le h1c₀_le; linarith
  · push Not at hu1
    have hc₀_pow : c₀ ^ (n - 1) = (2 * Real.log q)⁻¹ := by
      dsimp only [c₀]; rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.log q),
        neg_mul, inv_mul_cancel₀ hn1.ne', Real.rpow_neg_one]
    have hu_pow : Real.log q * u ^ (n - 1) = x / 2 := by
      dsimp only [u]; rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
        inv_mul_cancel₀ hn1.ne', Real.rpow_one, hc₀_pow]; field_simp [hα.ne']
    have hx_bound : x ≤ C₂ * x ^ (n / (n - 1)) + C₃ := by
      by_cases hx_big : C₃ ≤ x
      · have hr := Real.rpow_le_rpow (by positivity) hx_big (inv_pos.mpr hn1).le
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 / c₀), mul_inv_cancel₀ hn1.ne',
          Real.rpow_one] at hr
        have hmul : 1 ≤ C₂ * x ^ (n - 1)⁻¹ := by
          have := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ c₀ / 4)
          rwa [show (c₀ / 4) * (4 / c₀) = 1 by field_simp [hc₀.ne']] at this
        have hmulx := mul_le_mul_of_nonneg_right hmul hx.le
        rw [one_mul, mul_assoc, mul_comm (x ^ (n - 1)⁻¹) x, hxs_split] at hmulx
        linarith [Real.rpow_nonneg (by positivity : 0 ≤ 4 / c₀) (n - 1)]
      · push Not at hx_big; exact hx_big.le.trans (le_add_of_nonneg_left
          (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hx _).le))
    have hαu_n : Real.log q * u ^ n = (1 / 2 : ℝ) * c₀ * x ^ (n / (n - 1)) := by
      have hun : u ^ n = u ^ (n - 1) * u := by
        symm; nth_rw 2 [← Real.rpow_one u]; rw [← Real.rpow_add hu_pos]; congr 1; ring
      rw [hun, ← mul_assoc, hu_pow]; dsimp only [u]
      rw [show (x / 2) * (c₀ * x ^ (n - 1)⁻¹) = (1 / 2 : ℝ) * c₀ * (x * x ^ (n - 1)⁻¹) by ring,
        hxs_split]
    have hux : u * x = c₀ * x ^ (n / (n - 1)) := by
      dsimp only [u]; rw [mul_assoc, mul_comm (x ^ (n - 1)⁻¹) x, hxs_split]
    have hjx := mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor u).le hx.le
    have hαjn := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hu_pos.le) hn0.le) hα.le
    dsimp only [C₂, C₃] at hx_bound ⊢; linarith
/-- Asymptotic equivalence `ω_{M^{q, n}} ∼ ω_s` for `1 < q`, `1 < n`, and `s = n / (n - 1)`:
`∃ C ≥ 1, ∀ t ≥ 1, C⁻¹ * ω_s(t) - C ≤ ω_{M^{q,n}}(t) ≤ C * ω_s(t)`. -/
theorem assocWeight_qPowSeq_asymp {q n : ℝ} (hq : 1 < q) (hn : 1 < n) :
    ∃ C ≥ (1 : ℝ), ∀ t ≥ (1 : ℝ),
      C⁻¹ * powerLogWeight (n / (n - 1)) t - C ≤ Ultradifferentiable.assocWeight (qPowSeq q n) t ∧
      Ultradifferentiable.assocWeight (qPowSeq q n) t ≤ C * powerLogWeight (n / (n - 1)) t := by
  have hLC := isLCWeight_qPowSeq hq hn; have hq0 : 0 < q := by linarith
  let c₀ : ℝ := (2 * Real.log q) ^ (-(n - 1)⁻¹)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (mul_pos zero_lt_two (Real.log_pos hq)) _
  let C₁ : ℝ := (Real.log q) ^ (-(n - 1)⁻¹); let C₂ : ℝ := c₀ / 4
  let C₃ : ℝ := (4 / c₀) ^ (n - 1); let C : ℝ := max 1 (max C₁ (max C₂⁻¹ C₃))
  have hC1 : 1 ≤ C := le_max_left _ _; have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hC₁C : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂C : C⁻¹ ≤ C₂ := inv_le_of_inv_le₀ (div_pos hc₀ (by norm_num))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hterm : ∀ {t : ℝ} (ht : 0 < t) (j : ℕ),
      Real.log (t ^ j / qPowSeq q n j) = (j : ℝ) * Real.log t - Real.log q * (j : ℝ) ^ n :=
    fun ht j ↦ by rw [Real.log_div (pow_pos ht j).ne' (hLC.ne_zero j), Real.log_pow,
      qPowSeq_apply, Real.rpow_def_of_pos hq0, Real.log_exp]
  refine ⟨C, hC1, fun t ht ↦ ?_⟩; rcases eq_or_lt_of_le ht with rfl | ht1
  · simp only [assocWeight_eq_zero_of_le_one hLC.1 zero_le_one le_rfl, powerLogWeight_apply,
      le_refl, ↓reduceIte, mul_zero, zero_sub]
    exact ⟨neg_nonpos.mpr hC0.le, trivial⟩
  · have ht0 : 0 < t := by linarith
    have hx : 0 < Real.log t := Real.log_pos ht1
    simp only [powerLogWeight_apply, ht1.not_ge, ↓reduceIte]
    have hxs_pos : 0 < (Real.log t) ^ (n / (n - 1)) := Real.rpow_pos_of_pos hx _
    obtain ⟨j, hj⟩ := qPowSeq_exists_log_term_ge hq hn hx
    have hmem_le := hLC.1.le_assocWeight hLC.2 ht0 j; rw [hterm ht0 j] at hmem_le
    refine ⟨(by linarith [mul_le_mul_of_nonneg_right hC₂C hxs_pos.le,
        (le_max_right C₂⁻¹ C₃ |>.trans ((le_max_right C₁ _).trans (le_max_right 1 _)) :
          C₃ ≤ C)] : C⁻¹ * (Real.log t) ^ (n / (n - 1)) - C ≤
        C₂ * (Real.log t) ^ (n / (n - 1)) - C₃).trans (hj.trans hmem_le), ?_⟩
    rw [Ultradifferentiable.assocWeight_def]; refine ciSup_le fun k ↦ ?_; rw [hterm ht0 k]
    exact (qPowSeq_log_term_le hq hn hx k).trans (mul_le_mul_of_nonneg_right hC₁C hxs_pos.le)
end
end Papers.arxiv_2301_11594
