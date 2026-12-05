module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioia Carinci, Chiara Franceschini, Davide
   Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis, "Solvable stationary non equilibrium
   states", arXiv:2307.02793 (v2), https://arxiv.org/abs/2307.02793. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02793.ContinuousHeat

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Structural Bounds, Equilibrium Stationarity, and Tilted Density API

This module proves uniform exponential-density bounds, boundary and bulk integrand bounds on the
positive orthant, the equilibrium `TA = TB` specialization of Theorem 4.1 (`\label{ilth2-levy}`,
`\eqref{formulacont}`) for `arXiv:2307.02793v2`, and the tilted truncated exponential density API
used in the Laplace-Frullani proof.

## Main declarations

* `restrict_posDomain_eq_pi`: factorization of Lebesgue measure on `(0, ∞)^N` as a product measure.
* `prodExponentialDensity_le_pow`, `prodExponentialDensity_le_pow_mul_exp`,
  `prodExponentialDensity_sub_site`, `prodExponentialDensity_add_site`,
  `prodExponentialDensity_add_sub_site`: pointwise bounds and shift identities.
* `integrableOn_bdry_and_bulk_fixed`: integrability of boundary and bulk stationarity kernels at a
  fixed parameter vector `m`.
* `prodExponentialDensity_isHeatStationary`: equilibrium product exponential stationarity
  (`TA = TB`).
* `expWeight`, `phiBase`, `phiGt`, `phiLt`: Laplace weight and truncated tilted densities with
  measurability and `L¹((0, ∞))` integral evaluations.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

/-- Factorization of Lebesgue measure restricted to the positive orthant `(0, ∞)^N`. -/
lemma restrict_posDomain_eq_pi (N : ℕ) :
    (volume : Measure (Fin N → ℝ)).restrict (posDomain N) =
      Measure.pi (fun _ : Fin N ↦ (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  rw [posDomain_def]
  exact Measure.restrict_pi_pi (μ := fun _ : Fin N ↦ (volume : Measure ℝ)) (fun _ ↦ Set.Ioi 0)

/-- Difference of log ratios `log (c / a) - log (c / b) = log (b / a)` for positive reals. -/
lemma log_div_sub_log_div {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (c / a) - Real.log (c / b) = Real.log (b / a) := by
  rw [Real.log_div hc.ne' ha.ne', Real.log_div hc.ne' hb.ne', Real.log_div hb.ne' ha.ne']
  ring

/-- Quantitative bound `|exp x - 1| ≤ |x| * exp |x|` for all real `x`. -/
lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_or_gt 0 x with hx | hx
  · have h1 := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg x) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)), abs_of_nonneg hx]
    linarith
  · have h1 := Real.one_sub_le_exp_neg (-x)
    rw [neg_neg] at h1
    rw [abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hx)), neg_sub, abs_of_neg hx]
    have hle : -x ≤ -x * Real.exp (-x) :=
      le_mul_of_one_le_right (neg_nonneg.mpr hx.le) (Real.one_le_exp (neg_nonneg.mpr hx.le))
    linarith

/-- Uniform difference bound `|exp (α / m2 - α / m1) - 1| ≤ (α / a) * exp (M / a)` for
parameters `m1, m2 ≥ a > 0` and `0 ≤ α ≤ M`. -/
lemma abs_exp_sub_div_sub_one_le {a m1 m2 α M : ℝ} (ha : 0 < a) (hm1 : a ≤ m1)
    (hm2 : a ≤ m2) (hα0 : 0 ≤ α) (hαM : α ≤ M) :
    |Real.exp (α / m2 - α / m1) - 1| ≤ (α / a) * Real.exp (M / a) := by
  have hm1_pos : 0 < m1 := ha.trans_le hm1
  have hm2_pos : 0 < m2 := ha.trans_le hm2
  have h1 := abs_exp_sub_one_le (α / m2 - α / m1)
  have habs_le : |α / m2 - α / m1| ≤ α / a := by
    rw [show α / m2 - α / m1 = α * (m2⁻¹ - m1⁻¹) by ring, abs_mul,
      abs_of_nonneg hα0, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hα0
    rw [abs_sub_le_iff]
    have h2_le : m2⁻¹ ≤ a⁻¹ := inv_anti₀ ha hm2
    have h1_le : m1⁻¹ ≤ a⁻¹ := inv_anti₀ ha hm1
    have h2_nn : 0 ≤ m2⁻¹ := inv_nonneg.mpr hm2_pos.le
    have h1_nn : 0 ≤ m1⁻¹ := inv_nonneg.mpr hm1_pos.le
    constructor <;> linarith
  have hexp_le : Real.exp |α / m2 - α / m1| ≤ Real.exp (M / a) :=
    Real.exp_le_exp.mpr (habs_le.trans (div_le_div_of_nonneg_right hαM ha.le))
  exact h1.trans (mul_le_mul habs_le hexp_le (Real.exp_pos _).le (div_nonneg hα0 ha.le))

/-- Monotonicity of finite products for nonnegative functions bounded termwise. -/
lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Uniform upper bound `prodExponentialDensity m w ≤ a⁻¹ ^ N` when `0 < a ≤ m k`. -/
lemma prodExponentialDensity_le_pow {N : ℕ} {a : ℝ} (ha : 0 < a)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k) (w : Fin N → ℝ) :
    prodExponentialDensity m w ≤ a⁻¹ ^ N := by
  have hpow : a⁻¹ ^ N = ∏ _k : Fin N, a⁻¹ := by simp
  rw [prodExponentialDensity_def, hpow]
  refine finset_prod_le_prod_nonneg Finset.univ _ _
    (fun k _ ↦ exponentialDensity_nonneg (ha.trans_le (hm k)) (w k)) (fun k _ ↦ ?_)
  rw [exponentialDensity_eq_ite]
  split_ifs with hw
  · exact (mul_le_of_le_one_right (inv_nonneg.mpr (ha.trans_le (hm k)).le)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (inv_nonneg.mpr (ha.trans_le (hm k)).le) hw)))).trans
      (inv_anti₀ ha (hm k))
  · exact inv_nonneg.mpr ha.le

/-- Exponential decay bound at coordinate `x` for `prodExponentialDensity m w` when
`a ≤ m k ≤ b` and `0 < a`. -/
lemma prodExponentialDensity_le_pow_mul_exp {N : ℕ} {a b : ℝ} (ha : 0 < a)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b) (x : Fin N) (w : Fin N → ℝ) :
    prodExponentialDensity m w ≤ a⁻¹ ^ N * Real.exp (-w x / b) := by
  by_cases hwx : 0 ≤ w x
  · rw [prodExponentialDensity_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    have hxm : exponentialDensity (m x) (w x) ≤ a⁻¹ * Real.exp (-w x / b) := by
      rw [exponentialDensity_of_nonneg (m x) hwx]
      have hmx_pos : 0 < m x := ha.trans_le (hm x).1
      have hdiv : -((m x)⁻¹ * w x) ≤ -w x / b := by
        rw [neg_div, neg_le_neg_iff, mul_comm, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hwx hmx_pos (hm x).2
      exact mul_le_mul (inv_anti₀ ha (hm x).1) (Real.exp_le_exp.mpr hdiv)
        (Real.exp_pos _).le (inv_nonneg.mpr ha.le)
    have hrest : (∏ k ∈ Finset.univ.erase x, exponentialDensity (m k) (w k)) ≤ a⁻¹ ^ (N - 1) := by
      have hcard : (Finset.univ.erase x : Finset (Fin N)).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      rw [← hcard, ← Finset.prod_const (b := a⁻¹)]
      refine finset_prod_le_prod_nonneg (Finset.univ.erase x) _ _
        (fun k _ ↦ exponentialDensity_nonneg (ha.trans_le (hm k).1) (w k)) (fun k _ ↦ ?_)
      rw [exponentialDensity_eq_ite]
      split_ifs with hwk
      · exact (mul_le_of_le_one_right (inv_nonneg.mpr (ha.trans_le (hm k).1).le)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (mul_nonneg (inv_nonneg.mpr (ha.trans_le (hm k).1).le) hwk)))).trans
          (inv_anti₀ ha (hm k).1)
      · exact inv_nonneg.mpr ha.le
    calc
      exponentialDensity (m x) (w x) *
          ∏ k ∈ Finset.univ.erase x, exponentialDensity (m k) (w k)
          ≤ (a⁻¹ * Real.exp (-w x / b)) * a⁻¹ ^ (N - 1) :=
        mul_le_mul hxm hrest (Finset.prod_nonneg fun k _ ↦
          exponentialDensity_nonneg (ha.trans_le (hm k).1) (w k))
          (mul_nonneg (inv_nonneg.mpr ha.le) (Real.exp_pos _).le)
      _ = (a⁻¹ * a⁻¹ ^ (N - 1)) * Real.exp (-w x / b) := by ring
      _ = a⁻¹ ^ N * Real.exp (-w x / b) := by
        congr 1
        have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel (Fin.pos x)).symm
        conv_rhs => rw [hN1, pow_succ']
  · rw [prodExponentialDensity_eq_zero_of_not_nonneg ⟨x, not_le.mp hwx⟩]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) N) (Real.exp_pos _).le

/-- Single-site downward shift identity for `prodExponentialDensity`. -/
lemma prodExponentialDensity_sub_site {N : ℕ} (m z : Fin N → ℝ) (x : Fin N) (α : ℝ)
    (hz : 0 ≤ z x) (hza : 0 ≤ z x - α) :
    prodExponentialDensity m (z - α • energyDelta x) =
      prodExponentialDensity m z * Real.exp (α / m x) := by
  rw [prodExponentialDensity_def, prodExponentialDensity_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  have hx : exponentialDensity (m x) ((z - α • energyDelta x) x) =
      exponentialDensity (m x) (z x) * Real.exp (α / m x) := by
    simpa using exponentialDensity_sub hz hza
  have hrest : (∏ k ∈ Finset.univ.erase x, exponentialDensity (m k) ((z - α • energyDelta x) k)) =
      ∏ k ∈ Finset.univ.erase x, exponentialDensity (m k) (z k) :=
    Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  rw [hx, hrest]; ring

/-- Single-site upward shift identity for `prodExponentialDensity`. -/
lemma prodExponentialDensity_add_site {N : ℕ} (m z : Fin N → ℝ) (x : Fin N) (α : ℝ)
    (hz : 0 ≤ z x) (hα : 0 ≤ α) :
    prodExponentialDensity m (z + α • energyDelta x) =
      prodExponentialDensity m z * Real.exp (-α / m x) := by
  rw [prodExponentialDensity_def, prodExponentialDensity_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  have hx : exponentialDensity (m x) ((z + α • energyDelta x) x) =
      exponentialDensity (m x) (z x) * Real.exp (-α / m x) := by
    simpa using exponentialDensity_add hz hα
  have hrest : (∏ k ∈ Finset.univ.erase x, exponentialDensity (m k) ((z + α • energyDelta x) k)) =
      ∏ k ∈ Finset.univ.erase x, exponentialDensity (m k) (z k) :=
    Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  rw [hx, hrest]; ring

/-- Two-site energy-transfer shift identity for `prodExponentialDensity` (`x ≠ y`). -/
lemma prodExponentialDensity_add_sub_site {N : ℕ} (m z : Fin N → ℝ) {x y : Fin N}
    (hxy : x ≠ y) (α : ℝ) (hzx : 0 ≤ z x) (hzy : 0 ≤ z y) (hα : 0 ≤ α) :
    prodExponentialDensity m (z + α • energyDelta x - α • energyDelta y) =
      if α ≤ z y then prodExponentialDensity m z * Real.exp (α / m y - α / m x) else 0 := by
  split_ifs with hαy
  · rw [prodExponentialDensity_def, prodExponentialDensity_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase (Finset.univ.erase x) _
        (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase (Finset.univ.erase x) _
        (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)]
    have hx : exponentialDensity (m x) ((z + α • energyDelta x - α • energyDelta y) x) =
        exponentialDensity (m x) (z x) * Real.exp (-α / m x) := by
      have h1 : (z + α • energyDelta x - α • energyDelta y) x = z x + α := by simp [hxy]
      rw [h1]; exact exponentialDensity_add hzx hα
    have hy : exponentialDensity (m y) ((z + α • energyDelta x - α • energyDelta y) y) =
        exponentialDensity (m y) (z y) * Real.exp (α / m y) := by
      have h1 : (z + α • energyDelta x - α • energyDelta y) y = z y - α := by simp [hxy.symm]
      rw [h1]; exact exponentialDensity_sub hzy (sub_nonneg.mpr hαy)
    have hrest : (∏ k ∈ (Finset.univ.erase x).erase y,
        exponentialDensity (m k) ((z + α • energyDelta x - α • energyDelta y) k)) =
        ∏ k ∈ (Finset.univ.erase x).erase y, exponentialDensity (m k) (z k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hky : k ≠ y := Finset.ne_of_mem_erase hk
      have hkx : k ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      simp [hkx, hky]
    rw [hx, hy, hrest]
    have hprod :
        exponentialDensity (m x) (z x) * Real.exp (-α / m x) *
          (exponentialDensity (m y) (z y) * Real.exp (α / m y) *
            ∏ k ∈ (Finset.univ.erase x).erase y, exponentialDensity (m k) (z k)) =
        exponentialDensity (m x) (z x) * exponentialDensity (m y) (z y) *
          (∏ k ∈ (Finset.univ.erase x).erase y, exponentialDensity (m k) (z k)) *
          (Real.exp (-α / m x) * Real.exp (α / m y)) := by ring
    rw [hprod, ← Real.exp_add]
    have hexp : α / m y - α / m x = -α / m x + α / m y := by ring
    rw [hexp]; ring
  · refine prodExponentialDensity_eq_zero_of_not_nonneg ⟨y, ?_⟩
    have h1 : (z + α • energyDelta x - α • energyDelta y) y = z y - α := by simp [hxy.symm]
    rw [h1]
    linarith [not_le.mp hαy]

/-- Laplace exponential weight `∏ k, exp (t k * z k)` on `Fin N → ℝ`. -/
def expWeight {N : ℕ} (t z : Fin N → ℝ) : ℝ :=
  ∏ k : Fin N, Real.exp (t k * z k)

/-- Definitional formula for `expWeight`. -/
theorem expWeight_def {N : ℕ} (t : Fin N → ℝ) :
    expWeight t = fun z ↦ ∏ k : Fin N, Real.exp (t k * z k) := by
  ext z; rw [expWeight]

/-- Pointwise evaluation of `expWeight`. -/
@[simp]
theorem expWeight_apply {N : ℕ} (t z : Fin N → ℝ) :
    expWeight t z = ∏ k : Fin N, Real.exp (t k * z k) := by
  rw [expWeight]

/-- Single-coordinate tilted exponential density `E_{m_k}(u) * exp (t_k * u)`. -/
def phiBase {N : ℕ} (m t : Fin N → ℝ) (k : Fin N) (u : ℝ) : ℝ :=
  exponentialDensity (m k) u * Real.exp (t k * u)

/-- Definitional formula for `phiBase`. -/
theorem phiBase_def {N : ℕ} (m t : Fin N → ℝ) (k : Fin N) :
    phiBase m t k = fun u ↦ exponentialDensity (m k) u * Real.exp (t k * u) := by
  ext u; rw [phiBase]

/-- Pointwise evaluation of `phiBase`. -/
@[simp]
theorem phiBase_apply {N : ℕ} (m t : Fin N → ℝ) (k : Fin N) (u : ℝ) :
    phiBase m t k u = exponentialDensity (m k) u * Real.exp (t k * u) := by
  rw [phiBase]

/-- Upper-truncated tilted exponential density `if α < u then phiBase m t k u else 0`. -/
def phiGt {N : ℕ} (m t : Fin N → ℝ) (k : Fin N) (α u : ℝ) : ℝ :=
  if α < u then phiBase m t k u else 0

/-- Definitional formula for `phiGt`. -/
theorem phiGt_def {N : ℕ} (m t : Fin N → ℝ) (k : Fin N) (α : ℝ) :
    phiGt m t k α = fun u ↦ if α < u then phiBase m t k u else 0 := by
  ext u; rw [phiGt]

/-- Pointwise evaluation of `phiGt`. -/
@[simp]
theorem phiGt_apply {N : ℕ} (m t : Fin N → ℝ) (k : Fin N) (α u : ℝ) :
    phiGt m t k α u = if α < u then phiBase m t k u else 0 := by
  rw [phiGt]

/-- Lower-truncated tilted exponential density `if u < α then phiBase m t k u else 0`. -/
def phiLt {N : ℕ} (m t : Fin N → ℝ) (k : Fin N) (α u : ℝ) : ℝ :=
  if u < α then phiBase m t k u else 0

/-- Definitional formula for `phiLt`. -/
theorem phiLt_def {N : ℕ} (m t : Fin N → ℝ) (k : Fin N) (α : ℝ) :
    phiLt m t k α = fun u ↦ if u < α then phiBase m t k u else 0 := by
  ext u; rw [phiLt]

/-- Pointwise evaluation of `phiLt`. -/
@[simp]
theorem phiLt_apply {N : ℕ} (m t : Fin N → ℝ) (k : Fin N) (α u : ℝ) :
    phiLt m t k α u = if u < α then phiBase m t k u else 0 := by
  rw [phiLt]

/-- Coordinate factorization of `prodExponentialDensity m z * expWeight t z`. -/
lemma prodExponentialDensity_mul_expWeight {N : ℕ} (m t z : Fin N → ℝ) :
    prodExponentialDensity m z * expWeight t z = ∏ k : Fin N, phiBase m t k (z k) := by
  rw [prodExponentialDensity_def, expWeight_apply, ← Finset.prod_mul_distrib]
  simp only [phiBase_apply]

/-- Nonnegativity of `phiBase`. -/
lemma phiBase_nonneg {N : ℕ} {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (t : Fin N → ℝ) (k : Fin N) (u : ℝ) : 0 ≤ phiBase m t k u := by
  rw [phiBase_apply]
  exact mul_nonneg (exponentialDensity_nonneg (hm k) u) (Real.exp_nonneg _)

/-- Nonnegativity of `phiGt`. -/
lemma phiGt_nonneg {N : ℕ} {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (t : Fin N → ℝ) (k : Fin N) (α u : ℝ) : 0 ≤ phiGt m t k α u := by
  rw [phiGt_apply]
  split_ifs <;> [exact phiBase_nonneg hm t k u; exact le_rfl]

/-- Nonnegativity of `phiLt`. -/
lemma phiLt_nonneg {N : ℕ} {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (t : Fin N → ℝ) (k : Fin N) (α u : ℝ) : 0 ≤ phiLt m t k α u := by
  rw [phiLt_apply]
  split_ifs <;> [exact phiBase_nonneg hm t k u; exact le_rfl]

/-- Measurability of `phiBase m t k`. -/
lemma measurable_phiBase {N : ℕ} (m t : Fin N → ℝ) (k : Fin N) :
    Measurable (phiBase m t k) := by
  rw [phiBase_def]
  exact (measurable_exponentialDensity (m k)).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))

/-- Joint measurability of `phiGt m t k` in `(α, u)`. -/
lemma measurable_phiGt_uncurry {N : ℕ} (m t : Fin N → ℝ) (k : Fin N) :
    Measurable (fun p : ℝ × ℝ ↦ phiGt m t k p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ phiGt m t k p.1 p.2) =
      fun p : ℝ × ℝ ↦ if p.1 < p.2 then phiBase m t k p.2 else 0 := by
    ext p; rw [phiGt_apply]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    ((measurable_phiBase m t k).comp measurable_snd) measurable_const

/-- Joint measurability of `phiLt m t k` in `(α, u)`. -/
lemma measurable_phiLt_uncurry {N : ℕ} (m t : Fin N → ℝ) (k : Fin N) :
    Measurable (fun p : ℝ × ℝ ↦ phiLt m t k p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ phiLt m t k p.1 p.2) =
      fun p : ℝ × ℝ ↦ if p.2 < p.1 then phiBase m t k p.2 else 0 := by
    ext p; rw [phiLt_apply]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    ((measurable_phiBase m t k).comp measurable_snd) measurable_const

/-- Joint measurability on `(Fin N → ℝ) × ℝ` with one coordinate replaced by `ψ`. -/
lemma measurable_prod_replace_single {N : ℕ} (m t : Fin N → ℝ) (x : Fin N)
    (ψ : ℝ → ℝ → ℝ) (hψ : Measurable (fun q : ℝ × ℝ ↦ ψ q.1 q.2)) :
    Measurable (fun p : (Fin N → ℝ) × ℝ ↦
      ∏ k : Fin N, if k = x then ψ p.2 (p.1 k) else phiBase m t k (p.1 k)) := by
  refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
  by_cases hkx : k = x
  · subst hkx
    simp only [↓reduceIte]
    exact hψ.comp (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))
  · simp only [hkx, ↓reduceIte]
    exact (measurable_phiBase m t k).comp ((measurable_pi_apply k).comp measurable_fst)

/-- Joint measurability on `(Fin N → ℝ) × ℝ` with two distinct coordinates replaced. -/
lemma measurable_prod_replace_pair {N : ℕ} (m t : Fin N → ℝ) {x y : Fin N} (_ : x ≠ y)
    (ψx ψy : ℝ → ℝ → ℝ) (hψx : Measurable (fun q : ℝ × ℝ ↦ ψx q.1 q.2))
    (hψy : Measurable (fun q : ℝ × ℝ ↦ ψy q.1 q.2)) :
    Measurable (fun p : (Fin N → ℝ) × ℝ ↦
      ∏ k : Fin N,
        if k = x then ψx p.2 (p.1 k)
        else if k = y then ψy p.2 (p.1 k)
        else phiBase m t k (p.1 k)) := by
  refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
  by_cases hkx : k = x
  · subst hkx
    simp only [↓reduceIte]
    exact hψx.comp (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))
  · by_cases hky : k = y
    · subst hky
      simp only [hkx, ↓reduceIte]
      exact hψy.comp (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))
    · simp only [hkx, hky, ↓reduceIte]
      exact (measurable_phiBase m t k).comp ((measurable_pi_apply k).comp measurable_fst)

/-- Integrability and full-line evaluation of `phiBase m t k` and its norm on `(0, ∞)`. -/
lemma phiBase_int_norm {N : ℕ} {m t : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (ht : ∀ k, t k < (m k)⁻¹) (k : Fin N) :
    IntegrableOn (phiBase m t k) (Set.Ioi 0) volume ∧
    (∫ u in Set.Ioi 0, phiBase m t k u) = exponentialMGF (m k) (t k) ∧
    (∫ u in Set.Ioi 0, ‖phiBase m t k u‖) = exponentialMGF (m k) (t k) := by
  have h := integral_Ioi_exponentialDensity_mul_exp (hm k) (ht k)
  rw [phiBase_def]
  refine ⟨h.1, h.2, ?_⟩
  rw [← h.2]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simpa only [phiBase_apply] using Real.norm_of_nonneg (phiBase_nonneg hm t k u)

/-- Integrability and evaluation of `phiGt m t k α` and its norm on `(0, ∞)` for `0 ≤ α`. -/
lemma phiGt_int_norm {N : ℕ} {m t : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (ht : ∀ k, t k < (m k)⁻¹) (k : Fin N) {α : ℝ} (hα : 0 ≤ α) :
    IntegrableOn (phiGt m t k α) (Set.Ioi 0) volume ∧
    (∫ u in Set.Ioi 0, phiGt m t k α u) =
      Real.exp ((t k - (m k)⁻¹) * α) * exponentialMGF (m k) (t k) ∧
    (∫ u in Set.Ioi 0, ‖phiGt m t k α u‖) =
      Real.exp ((t k - (m k)⁻¹) * α) * exponentialMGF (m k) (t k) := by
  have h := integral_Ioi_tail_exponentialDensity_mul_exp (hm k) (ht k) hα
  have hind_eq : phiGt m t k α = (Set.Ioi α).indicator (phiBase m t k) := by
    ext u; simp [Set.indicator]
  have hind : IntegrableOn (phiGt m t k α) (Set.Ioi 0) volume := by
    rw [hind_eq, MeasureTheory.integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
      Set.Ioi_inter_Ioi, sup_eq_left.mpr hα, phiBase_def]
    exact h.1
  have hint_eq : (∫ u in Set.Ioi 0, phiGt m t k α u) =
      Real.exp ((t k - (m k)⁻¹) * α) * exponentialMGF (m k) (t k) := by
    rw [hind_eq, setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hα,
      phiBase_def]
    exact h.2
  refine ⟨hind, hint_eq, ?_⟩
  rw [← hint_eq]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
    Real.norm_of_nonneg (phiGt_nonneg hm t k α u)

/-- Integrability and evaluation of `phiLt m t k α` and its norm on `(0, ∞)` for `0 ≤ α`. -/
lemma phiLt_int_norm {N : ℕ} {m t : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (ht : ∀ k, t k < (m k)⁻¹) (k : Fin N) {α : ℝ} (hα : 0 ≤ α) :
    IntegrableOn (phiLt m t k α) (Set.Ioi 0) volume ∧
    (∫ u in Set.Ioi 0, phiLt m t k α u) =
      (1 - Real.exp ((t k - (m k)⁻¹) * α)) * exponentialMGF (m k) (t k) ∧
    (∫ u in Set.Ioi 0, ‖phiLt m t k α u‖) =
      (1 - Real.exp ((t k - (m k)⁻¹) * α)) * exponentialMGF (m k) (t k) := by
  have h := integral_Ioo_exponentialDensity_mul_exp (hm k) (ht k) hα
  have hind_eq : phiLt m t k α = (Set.Iio α).indicator (phiBase m t k) := by
    ext u; simp [Set.indicator]
  have hinter : Set.Iio α ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 α := by
    ext u; simp [and_comm]
  have hind : IntegrableOn (phiLt m t k α) (Set.Ioi 0) volume := by
    rw [hind_eq, MeasureTheory.integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet,
      hinter, phiBase_def]
    exact h.1
  have hint_eq : (∫ u in Set.Ioi 0, phiLt m t k α u) =
      (1 - Real.exp ((t k - (m k)⁻¹) * α)) * exponentialMGF (m k) (t k) := by
    rw [hind_eq, setIntegral_indicator measurableSet_Iio,
      show Set.Ioi (0 : ℝ) ∩ Set.Iio α = Set.Ioo 0 α by ext u; simp, phiBase_def]
    exact h.2
  refine ⟨hind, hint_eq, ?_⟩
  rw [← hint_eq]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
    Real.norm_of_nonneg (phiLt_nonneg hm t k α u)

/-- Product factorization with one coordinate `x` replaced by `v`. -/
lemma prod_single_replace {N : ℕ} (f : Fin N → ℝ) (x : Fin N) (v : ℝ) :
    (∏ k : Fin N, if k = x then v else f k) = v * ∏ k ∈ Finset.univ.erase x, f k := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), ite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun k hk ↦ ite_eq_right (Finset.ne_of_mem_erase hk)

/-- Product factorization with two distinct coordinates `x ≠ y` replaced by `vx, vy`. -/
lemma prod_pair_replace {N : ℕ} (f : Fin N → ℝ) {x y : Fin N} (hxy : x ≠ y)
    (vx vy : ℝ) :
    (∏ k : Fin N, if k = x then vx else if k = y then vy else f k) =
      vx * vy * ∏ k ∈ (Finset.univ.erase x).erase y, f k := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), ite_eq_left rfl,
    ← Finset.mul_prod_erase (Finset.univ.erase x) _
      (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
    ite_eq_right hxy.symm, ite_eq_left rfl, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hky : k ≠ y := Finset.ne_of_mem_erase hk
  have hkx : k ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
  rw [ite_eq_right hkx, ite_eq_right hky]

/-- Integrability of `α⁻¹ * (C * exp (-α / T))` on `(c, ∞)` for `0 < c` and `0 < T`. -/
lemma integrableOn_inv_mul_exp_neg_Ioi {c T C : ℝ} (hc : 0 < c) (hT : 0 < T) :
    IntegrableOn (fun α : ℝ ↦ α⁻¹ * (C * Real.exp (-α / T))) (Set.Ioi c) volume := by
  have hexp : IntegrableOn (fun α ↦ c⁻¹ * (|C| * Real.exp (-α / T))) (Set.Ioi c) volume :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hT)) 0).mono_set
      (Set.Ioi_subset_Ioi hc.le)).const_mul (c⁻¹ * |C|) |>.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun α _ ↦ by ring_nf)
  have hsm : AEStronglyMeasurable (fun α : ℝ ↦ α⁻¹ * (C * Real.exp (-α / T)))
      (volume.restrict (Set.Ioi c)) :=
    (measurable_id.inv.mul (measurable_const.mul
      (Real.continuous_exp.measurable.comp (measurable_id.neg.div_const T)))).aestronglyMeasurable
  refine hexp.mono' hsm (ae_restrict_of_forall_mem measurableSet_Ioi fun α hα ↦ ?_)
  have hα0 : 0 < α := hc.trans hα
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos hα0,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hα0 hc).mpr hα.le)
    (mul_nonneg (abs_nonneg C) (Real.exp_pos _).le)

/-- Uniform bound on the downward boundary-gain integrand difference for
`prodExponentialDensity m`. -/
lemma norm_prodExponentialDensity_sub_site_sub_le {N : ℕ} {a : ℝ} (ha : 0 < a)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k) {z : Fin N → ℝ} (hz : z ∈ posDomain N) (x : Fin N)
    {α : ℝ} (hα0 : 0 < α) (hαx : α ≤ z x) :
    α⁻¹ * ‖prodExponentialDensity m (z - α • energyDelta x) - prodExponentialDensity m z‖ ≤
      a⁻¹ ^ N * a⁻¹ * Real.exp (z x / a) := by
  have hzx : 0 < z x := mem_posDomain.mp hz x
  have hm_pos : ∀ k, 0 < m k := fun k ↦ ha.trans_le (hm k)
  have hEm_bdd : prodExponentialDensity m z ≤ a⁻¹ ^ N := prodExponentialDensity_le_pow ha hm z
  have hEm_nn : 0 ≤ prodExponentialDensity m z := prodExponentialDensity_nonneg hm_pos z
  rw [prodExponentialDensity_sub_site m z x α hzx.le (sub_nonneg.mpr hαx),
    show prodExponentialDensity m z * Real.exp (α / m x) - prodExponentialDensity m z =
      prodExponentialDensity m z * (Real.exp (α / m x) - 1) by ring,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hEm_nn]
  have h1 := abs_exp_sub_one_le (α / m x)
  have hαm_nn : 0 ≤ α / m x := div_nonneg hα0.le (hm_pos x).le
  rw [abs_of_nonneg hαm_nn] at h1
  have hstep1 : |Real.exp (α / m x) - 1| ≤ (α / m x) * Real.exp (z x / a) :=
    h1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div₀ hzx.le hαx ha (hm x))) hαm_nn)
  have hstep2 : α / m x ≤ α / a := div_le_div_of_nonneg_left hα0.le ha (hm x)
  calc
    α⁻¹ * (prodExponentialDensity m z * |Real.exp (α / m x) - 1|)
        ≤ α⁻¹ * (a⁻¹ ^ N * ((α / a) * Real.exp (z x / a))) := by
      gcongr
      exact hstep1.trans (mul_le_mul_of_nonneg_right hstep2 (Real.exp_pos _).le)
    _ = a⁻¹ ^ N * a⁻¹ * Real.exp (z x / a) := by field_simp [hα0.ne']

/-- Uniform bound on the upward boundary-loss integrand difference for
`prodExponentialDensity m`. -/
lemma norm_prodExponentialDensity_add_site_sub_le {N : ℕ} {a : ℝ} (ha : 0 < a)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k) {z : Fin N → ℝ} (hz : z ∈ posDomain N) (x : Fin N)
    {α : ℝ} (hα0 : 0 < α) :
    α⁻¹ * ‖prodExponentialDensity m (z + α • energyDelta x) - prodExponentialDensity m z‖ ≤
      a⁻¹ ^ N * a⁻¹ := by
  have hzx : 0 < z x := mem_posDomain.mp hz x
  have hm_pos : ∀ k, 0 < m k := fun k ↦ ha.trans_le (hm k)
  have hEm_bdd : prodExponentialDensity m z ≤ a⁻¹ ^ N := prodExponentialDensity_le_pow ha hm z
  have hEm_nn : 0 ≤ prodExponentialDensity m z := prodExponentialDensity_nonneg hm_pos z
  rw [prodExponentialDensity_add_site m z x α hzx.le hα0.le,
    show prodExponentialDensity m z * Real.exp (-α / m x) - prodExponentialDensity m z =
      prodExponentialDensity m z * (Real.exp (-α / m x) - 1) by ring,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hEm_nn]
  have hneg_nn : 0 ≤ 1 - Real.exp (-α / m x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα0.le) (hm_pos x).le))
  have h1 : |Real.exp (-α / m x) - 1| ≤ α / a := by
    rw [abs_sub_comm, abs_of_nonneg hneg_nn, neg_div]
    have h2 := Real.one_sub_le_exp_neg (α / m x)
    exact (by linarith : 1 - Real.exp (-(α / m x)) ≤ α / m x).trans
      (div_le_div_of_nonneg_left hα0.le ha (hm x))
  calc
    α⁻¹ * (prodExponentialDensity m z * |Real.exp (-α / m x) - 1|)
        ≤ α⁻¹ * (a⁻¹ ^ N * (α / a)) := by gcongr
    _ = a⁻¹ ^ N * a⁻¹ := by field_simp [hα0.ne']

/-- Uniform bound on the bulk jump integrand difference for `prodExponentialDensity m` (`x ≠ y`). -/
lemma norm_prodExponentialDensity_add_sub_site_sub_le {N : ℕ} {a : ℝ} (ha : 0 < a)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k) {z : Fin N → ℝ} (hz : z ∈ posDomain N)
    {x y : Fin N} (hxy : x ≠ y) {α : ℝ} (hα0 : 0 < α) :
    α⁻¹ * ‖prodExponentialDensity m (z + α • energyDelta x - α • energyDelta y) -
        prodExponentialDensity m z‖ ≤
      max (a⁻¹ ^ N * (a⁻¹ * Real.exp (z y / a))) ((z y)⁻¹ * a⁻¹ ^ N) := by
  have hzx : 0 < z x := mem_posDomain.mp hz x
  have hzy : 0 < z y := mem_posDomain.mp hz y
  have hm_pos : ∀ k, 0 < m k := fun k ↦ ha.trans_le (hm k)
  have hEm_bdd : prodExponentialDensity m z ≤ a⁻¹ ^ N := prodExponentialDensity_le_pow ha hm z
  have hEm_nn : 0 ≤ prodExponentialDensity m z := prodExponentialDensity_nonneg hm_pos z
  rw [prodExponentialDensity_add_sub_site m z hxy α hzx.le hzy.le hα0.le, Real.norm_eq_abs]
  split_ifs with hαy
  · rw [show prodExponentialDensity m z * Real.exp (α / m y - α / m x) -
        prodExponentialDensity m z =
        prodExponentialDensity m z * (Real.exp (α / m y - α / m x) - 1) by ring,
      abs_mul, abs_of_nonneg hEm_nn]
    have hstep := abs_exp_sub_div_sub_one_le ha (hm x) (hm y) hα0.le hαy
    calc
      α⁻¹ * (prodExponentialDensity m z * |Real.exp (α / m y - α / m x) - 1|)
          ≤ α⁻¹ * (a⁻¹ ^ N * ((α / a) * Real.exp (z y / a))) := by gcongr
      _ = a⁻¹ ^ N * (a⁻¹ * Real.exp (z y / a)) := by field_simp [hα0.ne']
      _ ≤ max (a⁻¹ ^ N * (a⁻¹ * Real.exp (z y / a))) ((z y)⁻¹ * a⁻¹ ^ N) := le_max_left _ _
  · have hzy_lt : z y < α := not_le.mp hαy
    rw [zero_sub, abs_neg, abs_of_nonneg hEm_nn]
    calc
      α⁻¹ * prodExponentialDensity m z ≤ (z y)⁻¹ * a⁻¹ ^ N :=
        mul_le_mul ((inv_le_inv₀ hα0 hzy).mpr hzy_lt.le) hEm_bdd hEm_nn (inv_nonneg.mpr hzy.le)
      _ ≤ max (a⁻¹ ^ N * (a⁻¹ * Real.exp (z y / a))) ((z y)⁻¹ * a⁻¹ ^ N) := le_max_right _ _

/-- Exponential tail bound `α⁻¹ * E_m(z + α v) ≤ (z x)⁻¹ * (a⁻¹ ^ N * exp (-α / b))`
whenever `v x = 1` and `z x < α`. -/
lemma norm_inv_mul_prodExponentialDensity_tail_le {N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b) {z : Fin N → ℝ} (hz : z ∈ posDomain N)
    (x : Fin N) (v : Fin N → ℝ) (hv : v x = 1) {α : ℝ} (hα : z x < α) :
    α⁻¹ * ‖prodExponentialDensity m (z + α • v)‖ ≤
      (z x)⁻¹ * (a⁻¹ ^ N * Real.exp (-α / b)) := by
  have hzx : 0 < z x := mem_posDomain.mp hz x
  have hα0 : 0 < α := hzx.trans hα
  have hm_pos : ∀ k, 0 < m k := fun k ↦ ha.trans_le (hm k).1
  rw [Real.norm_of_nonneg (prodExponentialDensity_nonneg hm_pos _)]
  have hle := prodExponentialDensity_le_pow_mul_exp ha hm x (z + α • v)
  have hcoord : (z + α • v) x = z x + α := by simp [hv]
  rw [hcoord] at hle
  have hexp_le : Real.exp (-(z x + α) / b) ≤ Real.exp (-α / b) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (ha.trans_le hab).le)
  exact mul_le_mul ((inv_le_inv₀ hα0 hzx).mpr hα.le)
    (hle.trans (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (inv_nonneg.mpr ha.le) N)))
    (prodExponentialDensity_nonneg hm_pos _) (inv_nonneg.mpr hzx.le)

private lemma measurable_prodExponentialDensity_line {N : ℕ} (m z v : Fin N → ℝ) :
    Measurable (fun α : ℝ ↦ prodExponentialDensity m (z + α • v)) :=
  (measurable_prodExponentialDensity_uncurry N).comp
    (measurable_const.prodMk (measurable_const.add (measurable_id.smul_const v)))

private lemma integrableOn_bdryGainIn_fixed {N : ℕ} {a b : ℝ} (ha : 0 < a)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b) {T : ℝ} (hT : 0 < T) (x : Fin N)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / T) *
      (prodExponentialDensity m (z - α • energyDelta x) - prodExponentialDensity m z))
      (Set.Ioo 0 (z x)) volume := by
  have heq : (fun α : ℝ ↦ prodExponentialDensity m (z - α • energyDelta x)) =
      fun α ↦ prodExponentialDensity m (z + α • (-energyDelta x)) := by
    ext α; congr 1; ext k; simp [sub_eq_add_neg]
  have hsm : AEStronglyMeasurable (fun α ↦ α⁻¹ * Real.exp (-α / T) *
      (prodExponentialDensity m (z - α • energyDelta x) - prodExponentialDensity m z))
      (volume.restrict (Set.Ioo 0 (z x))) :=
    ((measurable_id.inv.mul (Real.continuous_exp.measurable.comp
      (measurable_id.neg.div_const T))).mul
      ((heq ▸ measurable_prodExponentialDensity_line m z (-energyDelta x)).sub
        measurable_const)).aestronglyMeasurable
  refine MeasureTheory.Integrable.mono'
    (integrableOn_const (C := a⁻¹ ^ N * a⁻¹ * Real.exp (z x / a)) measure_Ioo_lt_top.ne) hsm
    (ae_restrict_of_forall_mem measurableSet_Ioo fun α hα ↦ ?_)
  have hexp_le : Real.exp (-α / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.1.le) hT.le)
  have hbd := norm_prodExponentialDensity_sub_site_sub_le ha (fun k ↦ (hm k).1) hz x hα.1 hα.2.le
  rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hα.1,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc,
    show α⁻¹ * (Real.exp (-α / T) * ‖prodExponentialDensity m (z - α • energyDelta x) -
      prodExponentialDensity m z‖) = Real.exp (-α / T) * (α⁻¹ *
      ‖prodExponentialDensity m (z - α • energyDelta x) - prodExponentialDensity m z‖) by ring]
  calc
    Real.exp (-α / T) *
        (α⁻¹ * ‖prodExponentialDensity m (z - α • energyDelta x) - prodExponentialDensity m z‖)
        ≤ 1 * (a⁻¹ ^ N * a⁻¹ * Real.exp (z x / a)) :=
      mul_le_mul hexp_le hbd (mul_nonneg (inv_nonneg.mpr hα.1.le) (norm_nonneg _)) zero_le_one
    _ = a⁻¹ ^ N * a⁻¹ * Real.exp (z x / a) := one_mul _

private lemma integrableOn_bdryLossIn_fixed {N : ℕ} {a b : ℝ} (ha : 0 < a)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b) (x : Fin N)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    IntegrableOn (fun α ↦ α⁻¹ * (prodExponentialDensity m (z + α • energyDelta x) -
      prodExponentialDensity m z)) (Set.Ioo 0 (z x)) volume := by
  have hsm : AEStronglyMeasurable (fun α ↦ α⁻¹ *
      (prodExponentialDensity m (z + α • energyDelta x) - prodExponentialDensity m z))
      (volume.restrict (Set.Ioo 0 (z x))) :=
    (measurable_id.inv.mul
      ((measurable_prodExponentialDensity_line m z (energyDelta x)).sub
        measurable_const)).aestronglyMeasurable
  refine MeasureTheory.Integrable.mono'
    (integrableOn_const (C := a⁻¹ ^ N * a⁻¹) measure_Ioo_lt_top.ne) hsm
    (ae_restrict_of_forall_mem measurableSet_Ioo fun α hα ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hα.1]
  exact norm_prodExponentialDensity_add_site_sub_le ha (fun k ↦ (hm k).1) hz x hα.1

private lemma integrableOn_tail_fixed {N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b) (x : Fin N) (v : Fin N → ℝ) (hv : v x = 1)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    IntegrableOn (fun α ↦ α⁻¹ * prodExponentialDensity m (z + α • v)) (Set.Ioi (z x)) volume := by
  have hzx : 0 < z x := mem_posDomain.mp hz x
  have hexp : IntegrableOn (fun α ↦ (z x)⁻¹ * (a⁻¹ ^ N * Real.exp (-α / b)))
      (Set.Ioi (z x)) volume :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr (ha.trans_le hab))) 0).mono_set
      (Set.Ioi_subset_Ioi hzx.le)).const_mul ((z x)⁻¹ * a⁻¹ ^ N) |>.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun α _ ↦ by ring_nf)
  have hsm : AEStronglyMeasurable (fun α ↦ α⁻¹ * prodExponentialDensity m (z + α • v))
      (volume.restrict (Set.Ioi (z x))) :=
    (measurable_id.inv.mul
      (measurable_prodExponentialDensity_line m z v)).aestronglyMeasurable
  refine hexp.mono' hsm (ae_restrict_of_forall_mem measurableSet_Ioi fun α hα ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos (hzx.trans hα)]
  exact norm_inv_mul_prodExponentialDensity_tail_le ha hab hm hz x v hv hα

private lemma integrableOn_bulkJumpIn_fixed {N : ℕ} {a b : ℝ} (ha : 0 < a)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b) {x y : Fin N} (hxy : x ≠ y)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    IntegrableOn (fun α ↦ α⁻¹ *
      (prodExponentialDensity m (z + α • energyDelta x - α • energyDelta y) -
        prodExponentialDensity m z)) (Set.Ioo 0 (z x)) volume := by
  have heq : (fun α : ℝ ↦ prodExponentialDensity m (z + α • energyDelta x - α • energyDelta y)) =
      fun α ↦ prodExponentialDensity m (z + α • (energyDelta x - energyDelta y)) := by
    ext α; congr 1; ext k; simp [smul_sub]; ring
  have hsm : AEStronglyMeasurable (fun α ↦ α⁻¹ *
      (prodExponentialDensity m (z + α • energyDelta x - α • energyDelta y) -
        prodExponentialDensity m z)) (volume.restrict (Set.Ioo 0 (z x))) :=
    (measurable_id.inv.mul
      ((heq ▸ measurable_prodExponentialDensity_line m z (energyDelta x - energyDelta y)).sub
        measurable_const)).aestronglyMeasurable
  let C := max (a⁻¹ ^ N * (a⁻¹ * Real.exp (z y / a))) ((z y)⁻¹ * a⁻¹ ^ N)
  refine MeasureTheory.Integrable.mono' (integrableOn_const (C := C) measure_Ioo_lt_top.ne) hsm
    (ae_restrict_of_forall_mem measurableSet_Ioo fun α hα ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hα.1]
  exact norm_prodExponentialDensity_add_sub_site_sub_le ha (fun k ↦ (hm k).1) hz hxy hα.1

/-- Integrability of all boundary and bulk stationarity integrands for `prodExponentialDensity m`
at `z ∈ posDomain N` when `0 < a ≤ m k ≤ b` and `0 < T`. -/
lemma integrableOn_bdry_and_bulk_fixed {N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b) {T : ℝ} (hT : 0 < T) (x : Fin N)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / T) *
      (prodExponentialDensity m (z - α • energyDelta x) - prodExponentialDensity m z))
      (Set.Ioo 0 (z x)) volume ∧
    IntegrableOn (fun α ↦ α⁻¹ * Real.exp (-α / T)) (Set.Ioi (z x)) volume ∧
    IntegrableOn (fun α ↦ α⁻¹ * (prodExponentialDensity m (z + α • energyDelta x) -
      prodExponentialDensity m z)) (Set.Ioo 0 (z x)) volume ∧
    IntegrableOn (fun α ↦ α⁻¹ * prodExponentialDensity m (z + α • energyDelta x))
      (Set.Ioi (z x)) volume ∧
    ∀ y : Fin N, x ≠ y →
      IntegrableOn (fun α ↦ α⁻¹ *
        (prodExponentialDensity m (z + α • energyDelta x - α • energyDelta y) -
          prodExponentialDensity m z)) (Set.Ioo 0 (z x)) volume ∧
      IntegrableOn (fun α ↦ α⁻¹ *
        prodExponentialDensity m (z + α • energyDelta x - α • energyDelta y))
        (Set.Ioi (z x)) volume := by
  have hzx : 0 < z x := mem_posDomain.mp hz x
  refine ⟨integrableOn_bdryGainIn_fixed ha hm hT x hz, ?_,
    integrableOn_bdryLossIn_fixed ha hm x hz, ?_, fun y hxy ↦ ⟨?_, ?_⟩⟩
  · have h := integrableOn_inv_mul_exp_neg_Ioi (C := (1 : ℝ)) hzx hT
    simpa only [one_mul] using h
  · exact integrableOn_tail_fixed ha hab hm x (energyDelta x) (by simp) hz
  · exact integrableOn_bulkJumpIn_fixed ha hm hxy hz
  · have heq : (fun α ↦ α⁻¹ *
        prodExponentialDensity m (z + α • energyDelta x - α • energyDelta y)) =
        fun α ↦ α⁻¹ * prodExponentialDensity m (z + α • (energyDelta x - energyDelta y)) := by
      ext α; congr 2; ext k; simp [smul_sub]; ring
    rw [heq]
    exact integrableOn_tail_fixed ha hab hm x (energyDelta x - energyDelta y) (by simp [hxy]) hz

/-- Factorization of `bdryGainIn` for a product exponential density `prodExponentialDensity m`. -/
lemma bdryGainIn_prodExponentialDensity {N : ℕ} (T : ℝ) (m : Fin N → ℝ) (x : Fin N)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    bdryGainIn T x (prodExponentialDensity m) z =
      prodExponentialDensity m z *
        ∫ α in Set.Ioo 0 (z x), α⁻¹ * Real.exp (-α / T) * (Real.exp (α / m x) - 1) := by
  have hzx : 0 < z x := mem_posDomain.mp hz x
  rw [bdryGainIn_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
  rw [prodExponentialDensity_sub_site m z x α hzx.le (sub_nonneg.mpr hα.2.le)]
  ring

/-- Factorization of `bdryLossIn` for a product exponential density `prodExponentialDensity m`. -/
lemma bdryLossIn_prodExponentialDensity {N : ℕ} (m : Fin N → ℝ) (x : Fin N)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    bdryLossIn x (prodExponentialDensity m) z =
      prodExponentialDensity m z *
        ∫ α in Set.Ioo 0 (z x), α⁻¹ * (Real.exp (-α / m x) - 1) := by
  have hzx : 0 < z x := mem_posDomain.mp hz x
  rw [bdryLossIn_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
  rw [prodExponentialDensity_add_site m z x α hzx.le hα.1.le]
  ring

/-- Factorization of `bdryLossOut` for a product exponential density `prodExponentialDensity m`. -/
lemma bdryLossOut_prodExponentialDensity {N : ℕ} (m : Fin N → ℝ) (x : Fin N)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    bdryLossOut x (prodExponentialDensity m) z =
      prodExponentialDensity m z *
        ∫ α in Set.Ioi (z x), α⁻¹ * Real.exp (-α / m x) := by
  have hzx : 0 < z x := mem_posDomain.mp hz x
  rw [bdryLossOut_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun α hα ↦ ?_
  rw [prodExponentialDensity_add_site m z x α hzx.le (hzx.trans hα).le]
  ring

/-- Factorization of `bulkJumpIn` for a product exponential density `prodExponentialDensity m`. -/
lemma bulkJumpIn_prodExponentialDensity {N : ℕ} (m : Fin N → ℝ) {x y : Fin N}
    (hxy : x ≠ y) {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    bulkJumpIn x y (prodExponentialDensity m) z =
      prodExponentialDensity m z *
        ∫ α in Set.Ioo 0 (z x),
          α⁻¹ * ((if α ≤ z y then Real.exp (α / m y - α / m x) else 0) - 1) := by
  have hzx : 0 < z x := mem_posDomain.mp hz x
  have hzy : 0 < z y := mem_posDomain.mp hz y
  rw [bulkJumpIn_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
  rw [prodExponentialDensity_add_sub_site m z hxy α hzx.le hzy.le hα.1.le]
  split_ifs <;> ring

/-- Factorization of `bulkJumpOut` for a product exponential density `prodExponentialDensity m`. -/
lemma bulkJumpOut_prodExponentialDensity {N : ℕ} (m : Fin N → ℝ) {x y : Fin N}
    (hxy : x ≠ y) {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    bulkJumpOut x y (prodExponentialDensity m) z =
      prodExponentialDensity m z *
        ∫ α in Set.Ioi (z x),
          α⁻¹ * (if α ≤ z y then Real.exp (α / m y - α / m x) else 0) := by
  have hzx : 0 < z x := mem_posDomain.mp hz x
  have hzy : 0 < z y := mem_posDomain.mp hz y
  rw [bulkJumpOut_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun α hα ↦ ?_
  rw [prodExponentialDensity_add_sub_site m z hxy α hzx.le hzy.le (hzx.trans hα).le]
  split_ifs <;> ring

private lemma bulkJump_eq_prod_cancel {N : ℕ} {T : ℝ} {x y : Fin N} (hxy : x ≠ y)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    (bulkJumpIn x y (prodExponentialDensity (fun _ ↦ T)) z +
      bulkJumpOut x y (prodExponentialDensity (fun _ ↦ T)) z) +
    (bulkJumpIn y x (prodExponentialDensity (fun _ ↦ T)) z +
      bulkJumpOut y x (prodExponentialDensity (fun _ ↦ T)) z) = 0 := by
  have hzx : 0 < z x := mem_posDomain.mp hz x
  have hzy : 0 < z y := mem_posDomain.mp hz y
  have step (u v : Fin N) (huv : u ≠ v) (hzv : 0 < z v) :
      bulkJumpIn u v (prodExponentialDensity (fun _ ↦ T)) z +
        bulkJumpOut u v (prodExponentialDensity (fun _ ↦ T)) z =
      prodExponentialDensity (fun _ ↦ T) z *
        if z u ≤ z v then ∫ α in Set.Ioc (z u) (z v), α⁻¹
        else -(∫ α in Set.Ioc (z v) (z u), α⁻¹) := by
    rw [bulkJumpIn_prodExponentialDensity _ huv hz, bulkJumpOut_prodExponentialDensity _ huv hz,
      ← mul_add]
    congr 1
    simp only [sub_self, Real.exp_zero]
    split_ifs with huv_le
    · have hIoo_zero :
          ∫ α in Set.Ioo 0 (z u), α⁻¹ * ((if α ≤ z v then (1 : ℝ) else 0) - 1) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦ ?_
        rw [ite_eq_left (hα.2.le.trans huv_le)]; ring
      have hIoi_eq :
          (∫ α in Set.Ioi (z u), α⁻¹ * if α ≤ z v then (1 : ℝ) else 0) =
            ∫ α in Set.Ioc (z u) (z v), α⁻¹ := by
        have hind :
            (fun α : ℝ ↦ α⁻¹ * if α ≤ z v then (1 : ℝ) else 0) =
              (Set.Iic (z v)).indicator (fun α : ℝ ↦ α⁻¹) := by
          ext α; simp [Set.indicator]
        rw [hind, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]
      rw [hIoo_zero, zero_add, hIoi_eq]
    · have hvu_lt : z v < z u := not_le.mp huv_le
      have hIoi_zero :
          (∫ α in Set.Ioi (z u), α⁻¹ * if α ≤ z v then (1 : ℝ) else 0) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦ ?_
        rw [ite_eq_right (not_le.mpr (hvu_lt.trans hα)), mul_zero]
      have hIoo_eq :
          (∫ α in Set.Ioo 0 (z u), α⁻¹ * ((if α ≤ z v then (1 : ℝ) else 0) - 1)) =
            -(∫ α in Set.Ioc (z v) (z u), α⁻¹) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hind :
            (fun α : ℝ ↦ α⁻¹ * ((if α ≤ z v then (1 : ℝ) else 0) - 1)) =
              (Set.Ioi (z v)).indicator (fun α : ℝ ↦ -α⁻¹) := by
          ext α
          by_cases hαv : α ≤ z v
          · simp [hαv]
          · simp [hαv, not_le.mp hαv]
        have hinter : Set.Ioc 0 (z u) ∩ Set.Ioi (z v) = Set.Ioc (z v) (z u) := by
          ext α; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hzv.trans h1, h2⟩, h1⟩⟩
        rw [hind, setIntegral_indicator measurableSet_Ioi, hinter, integral_neg]
      rw [hIoo_eq, hIoi_zero, add_zero]
  rw [step x y hxy hzy, step y x hxy.symm hzx, ← mul_add]
  rcases le_or_gt (z x) (z y) with hle | hgt
  · rcases eq_or_lt_of_le hle with heq | hlt
    · simp [heq]
    · rw [ite_eq_left hle, ite_eq_right (not_le.mpr hlt), add_neg_cancel, mul_zero]
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hgt.le, neg_add_cancel, mul_zero]

private lemma bdry_eq_prod_cancel {N : ℕ} {T : ℝ} (hT : 0 < T) (x : Fin N)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    let μ := prodExponentialDensity (fun _ : Fin N ↦ T)
    (bdryGainIn T x μ z - bdryGainOut T x μ z) + (bdryLossIn x μ z + bdryLossOut x μ z) = 0 := by
  intro μ
  rw [bdryGainIn_prodExponentialDensity T _ x hz, bdryGainOut_def,
    bdryLossIn_prodExponentialDensity _ x hz, bdryLossOut_prodExponentialDensity _ x hz]
  have hm : ∀ _ : Fin N, T ≤ T ∧ T ≤ T := fun _ ↦ ⟨le_rfl, le_rfl⟩
  have hfixed := integrableOn_bdry_and_bulk_fixed hT le_rfl hm hT x hz
  have hEm_pos : 0 < μ z := by
    dsimp only [μ]
    rw [prodExponentialDensity_def]
    exact Finset.prod_pos fun k _ ↦ exponentialDensity_pos hT (mem_posDomain.mp hz k)
  have hzx : 0 < z x := mem_posDomain.mp hz x
  have hint₁ : IntegrableOn
      (fun α ↦ α⁻¹ * Real.exp (-α / T) * (Real.exp (α / T) - 1)) (Set.Ioo 0 (z x)) volume := by
    have heq : Set.EqOn
        (fun α ↦ (μ z)⁻¹ * (α⁻¹ * Real.exp (-α / T) *
          (μ (z - α • energyDelta x) - μ z)))
        (fun α ↦ α⁻¹ * Real.exp (-α / T) * (Real.exp (α / T) - 1)) (Set.Ioo 0 (z x)) := by
      intro α hα; dsimp only [μ]
      rw [prodExponentialDensity_sub_site _ z x α hzx.le (sub_nonneg.mpr hα.2.le)]
      have h1 : prodExponentialDensity (fun _ ↦ T) z * Real.exp (α / T) -
          prodExponentialDensity (fun _ ↦ T) z =
          prodExponentialDensity (fun _ ↦ T) z * (Real.exp (α / T) - 1) := by ring
      rw [h1]
      change (prodExponentialDensity (fun _ ↦ T) z)⁻¹ * _ = _
      have hne : prodExponentialDensity (fun _ ↦ T) z ≠ 0 := hEm_pos.ne'
      field_simp [hne]
    have hcm : IntegrableOn
        (fun α ↦ (μ z)⁻¹ * (α⁻¹ * Real.exp (-α / T) * (μ (z - α • energyDelta x) - μ z)))
        (Set.Ioo 0 (z x)) volume :=
      hfixed.1.const_mul (μ z)⁻¹
    exact hcm.congr_fun heq measurableSet_Ioo
  have hint₂ : IntegrableOn
      (fun α ↦ α⁻¹ * (Real.exp (-α / T) - 1)) (Set.Ioo 0 (z x)) volume := by
    have heq : Set.EqOn
        (fun α ↦ (μ z)⁻¹ * (α⁻¹ * (μ (z + α • energyDelta x) - μ z)))
        (fun α ↦ α⁻¹ * (Real.exp (-α / T) - 1)) (Set.Ioo 0 (z x)) := by
      intro α hα; dsimp only [μ]
      rw [prodExponentialDensity_add_site _ z x α hzx.le hα.1.le]
      have h1 : prodExponentialDensity (fun _ ↦ T) z * Real.exp (-α / T) -
          prodExponentialDensity (fun _ ↦ T) z =
          prodExponentialDensity (fun _ ↦ T) z * (Real.exp (-α / T) - 1) := by ring
      rw [h1]
      change (prodExponentialDensity (fun _ ↦ T) z)⁻¹ * _ = _
      have hne : prodExponentialDensity (fun _ ↦ T) z ≠ 0 := hEm_pos.ne'
      field_simp [hne]
    have hcm : IntegrableOn
        (fun α ↦ (μ z)⁻¹ * (α⁻¹ * (μ (z + α • energyDelta x) - μ z)))
        (Set.Ioo 0 (z x)) volume :=
      hfixed.2.2.1.const_mul (μ z)⁻¹
    exact hcm.congr_fun heq measurableSet_Ioo
  have h1 :
      (∫ α in Set.Ioo 0 (z x), α⁻¹ * Real.exp (-α / T) * (Real.exp (α / T) - 1)) +
      (∫ α in Set.Ioo 0 (z x), α⁻¹ * (Real.exp (-α / T) - 1)) = 0 := by
    rw [← integral_add hint₁ hint₂]
    refine setIntegral_eq_zero_of_forall_eq_zero fun α _ ↦ ?_
    have hexp : Real.exp (-α / T) * Real.exp (α / T) = 1 := by
      rw [← Real.exp_add, show -α / T + α / T = 0 by ring, Real.exp_zero]
    calc
      α⁻¹ * Real.exp (-α / T) * (Real.exp (α / T) - 1) + α⁻¹ * (Real.exp (-α / T) - 1)
          = α⁻¹ * (Real.exp (-α / T) * Real.exp (α / T) - 1) := by ring
      _ = 0 := by rw [hexp]; ring
  calc
    μ z * (∫ α in Set.Ioo 0 (z x), α⁻¹ * Real.exp (-α / T) * (Real.exp (α / T) - 1)) -
      μ z * (∫ α in Set.Ioi (z x), α⁻¹ * Real.exp (-α / T)) +
      (μ z * (∫ α in Set.Ioo 0 (z x), α⁻¹ * (Real.exp (-α / T) - 1)) +
       μ z * (∫ α in Set.Ioi (z x), α⁻¹ * Real.exp (-α / T)))
        = μ z * ((∫ α in Set.Ioo 0 (z x), α⁻¹ * Real.exp (-α / T) * (Real.exp (α / T) - 1)) +
            (∫ α in Set.Ioo 0 (z x), α⁻¹ * (Real.exp (-α / T) - 1))) := by ring
    _ = 0 := by rw [h1, mul_zero]

/-- Equilibrium specialization (`TA = TB = T > 0`): the homogeneous product exponential density
`prodExponentialDensity (fun _ ↦ T)` is pointwise stationary on `(0, ∞)^N`. -/
theorem prodExponentialDensity_isHeatStationary {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    IsHeatStationary N hN T T (prodExponentialDensity (fun _ ↦ T)) := by
  rw [isHeatStationary_def]
  intro z hz_pos
  have hz : z ∈ posDomain N := mem_posDomain.mpr hz_pos
  let μ := prodExponentialDensity (fun _ : Fin N ↦ T)
  let B (x y : Fin N) : ℝ :=
    if adjacentSites x y then bulkJumpIn x y μ z + bulkJumpOut x y μ z else 0
  have hbulk : ∑ x : Fin N, ∑ y : Fin N, B x y = 0 := by
    have hsymm : ∀ x y : Fin N, B x y + B y x = 0 := by
      intro x y
      by_cases hadj : adjacentSites x y
      · have hadj' : adjacentSites y x := adjacentSites_symm.mp hadj
        simp only [B, ite_eq_left hadj, ite_eq_left hadj']
        exact bulkJump_eq_prod_cancel (adjacentSites_ne hadj) hz
      · have hadj' : ¬ adjacentSites y x := fun h ↦ hadj (adjacentSites_symm.mpr h)
        simp [B, ite_eq_right hadj, ite_eq_right hadj']
    have h2 : (∑ x : Fin N, ∑ y : Fin N, B x y) + (∑ x : Fin N, ∑ y : Fin N, B x y) = 0 := by
      conv_lhs =>
        arg 2
        rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun y _ ↦ hsymm x y
    linarith
  have hl := bdry_eq_prod_cancel hT (leftSite hN) hz
  have hr := bdry_eq_prod_cancel hT (rightSite hN) hz
  dsimp only [μ, B] at hl hr hbulk
  rw [heatStationaryResidual_def, hl, zero_add, hr, zero_add, hbulk]

/-- Nonnegativity of `prodExponentialMGF m t` for `m > 0` and `t ≤ 0`. -/
lemma prodExponentialMGF_nonneg {N : ℕ} {m t : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) (ht : ∀ k, t k ≤ 0) :
    0 ≤ prodExponentialMGF m t := by
  rw [prodExponentialMGF_def]
  refine Finset.prod_nonneg fun k _ ↦ ?_
  rw [exponentialMGF_def]
  exact inv_nonneg.mpr (by nlinarith [mul_nonpos_of_nonpos_of_nonneg (ht k) (hm k).le])

/-- Upper bound `prodExponentialMGF m t ≤ 1` for `m > 0` and `t ≤ 0`. -/
lemma prodExponentialMGF_le_one {N : ℕ} {m t : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) (ht : ∀ k, t k ≤ 0) :
    prodExponentialMGF m t ≤ 1 := by
  have hone : (1 : ℝ) = ∏ _k : Fin N, 1 := by simp
  rw [prodExponentialMGF_def, hone]
  refine finset_prod_le_prod_nonneg Finset.univ _ _
    (fun k _ ↦ by
      rw [exponentialMGF_def]
      exact inv_nonneg.mpr (by nlinarith [mul_nonpos_of_nonpos_of_nonneg (ht k) (hm k).le]))
    (fun k _ ↦ ?_)
  rw [exponentialMGF_def]
  exact inv_le_one_of_one_le₀ (by nlinarith [mul_nonpos_of_nonpos_of_nonneg (ht k) (hm k).le])

/-- Logarithmic ratio identity `log (exponentialMGF m t) = log (m⁻¹ / (m⁻¹ - t))`. -/
lemma log_exponentialMGF_eq_log_div {m t : ℝ} (hm : 0 < m) (ht : t ≤ 0) :
    Real.log (exponentialMGF m t) = Real.log (m⁻¹ / (m⁻¹ - t)) := by
  have hsub : m⁻¹ - t ≠ 0 := by linarith [inv_pos.mpr hm]
  have h1mt : 1 - t * m ≠ 0 := by nlinarith [mul_inv_cancel₀ hm.ne']
  rw [exponentialMGF_def]
  congr 1
  field_simp [hm.ne', hsub, h1mt]

/-- Bound `|log (v / u)| ≤ log (U / L)` when `0 < L ≤ u, v ≤ U`. -/
lemma abs_log_div_le_of_bounds {u v L U : ℝ} (hL : 0 < L) (huL : L ≤ u) (huU : u ≤ U)
    (hvL : L ≤ v) (hvU : v ≤ U) :
    |Real.log (v / u)| ≤ Real.log (U / L) := by
  have hu : 0 < u := hL.trans_le huL
  have hv : 0 < v := hL.trans_le hvL
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : L / U ≤ v / u := div_le_div₀ hv.le hvL hu huU
    have h2 : Real.log (L / U) ≤ Real.log (v / u) :=
      Real.log_le_log (div_pos hL (hu.trans_le huU)) h1
    have h3 : Real.log (L / U) = -Real.log (U / L) := by
      rw [← Real.log_inv, inv_div]
    linarith
  · have h1 : v / u ≤ U / L := div_le_div₀ (hv.trans_le hvU).le hvU hL huL
    exact Real.log_le_log (div_pos hv hu) h1

end Papers.arxiv_2307_02793
