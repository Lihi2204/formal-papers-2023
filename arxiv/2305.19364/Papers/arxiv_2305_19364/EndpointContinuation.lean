module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justino Sánchez, "Existence of solutions
   for a $k$-Hessian equation and its connection with self-similar solutions", arXiv:2305.19364,
   https://arxiv.org/abs/2305.19364v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19364.RadialContinuation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Endpoint Continuation and Maximal-Interval Gluing

Picard–Lindelöf endpoint continuation past $R_1 > 0$ and maximal-interval gluing on $[0, \infty)$
for the radial $k$-Hessian profile ODE in Section 2 of `arXiv:2305.19364`.

## Main declarations

* `Papers.arxiv_2305_19364.extend_radialProfileODESolution_at_endpoint`: local $C^2$ continuation
  of a radial profile ODE solution past $R_1 > 0$ under uniform bounds away from $v = 0$ and
  $v' = 0$ on $[R_1 / 2, R_1)$.
* `Papers.arxiv_2305_19364.exists_global_radialProfile_of_apriori_bounds`: maximal-interval
  continuation producing a global radial profile solution on $[0, \infty)$ whenever finite-time
  solutions admit uniform positive lower and upper bounds on $v$ and $|v'|$.

## Source correspondence

* Section 2 (`k-Hessian_similarity_solutions.tex`, lines 274–393): maximal interval $(0, R_0)$
  and blow-up / continuation dichotomy in Theorem 1.1, Lemma 2.2, and Lemma 2.3.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2305_19364

private lemma integral_abs_le_const_Icc' {g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hpt : ∀ s ∈ Set.Icc a b, |g s| ≤ C) :
    |∫ s in a..b, g s| ≤ C * (b - a) :=
  (intervalIntegral.abs_integral_le_integral_abs hab).trans
    ((intervalIntegral.integral_mono_on hab hg.abs (continuous_const.intervalIntegrable a b)
      hpt).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]))

private def extendIccProd {a b : ℝ} (hab : a ≤ b) (φ : C(Set.Icc a b, ℝ × ℝ)) (t : ℝ) :
    ℝ × ℝ :=
  φ ⟨max a (min t b), ⟨le_max_left a _, max_le hab (min_le_right t b)⟩⟩

private lemma continuous_extendIccProd {a b : ℝ} (hab : a ≤ b) (φ : C(Set.Icc a b, ℝ × ℝ)) :
    Continuous (extendIccProd hab φ) :=
  φ.continuous.comp
    (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)

private lemma extendIccProd_eq_of_mem {a b : ℝ} (hab : a ≤ b) (φ : C(Set.Icc a b, ℝ × ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc a b) : extendIccProd hab φ t = φ ⟨t, ht⟩ := by
  simp [extendIccProd, min_eq_left ht.2, max_eq_right ht.1]

/-! ### 1. Second-Order ODE Vector Field and Lipschitz Bounds -/

/-- Second-derivative vector field
$\Phi_{n,k,\alpha,\beta}(r, y, p) = -\frac{n-k}{k r} p - \frac{r^{k-1}(\alpha y + \beta r p)}
{k c_{n,k} p^{k-1}}$ for $r > 0$ and $p \ne 0$. -/
private def radialSecondDerivRHS (n k : ℕ) (α β r y p : ℝ) : ℝ :=
  -(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * p -
    r ^ (k - 1) * (α * y + β * r * p) /
      ((k : ℝ) * hessianRadialConst n k * p ^ (k - 1))

private lemma second_deriv_eq_rhs {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β : ℝ} {v : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hv_cd : ContDiffAt ℝ 2 v r)
    (hdv_ne : deriv v r ≠ 0)
    (hode : hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
        deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r +
      α * v r + β * r * deriv v r = 0) :
    deriv (deriv v) r = radialSecondDerivRHS n k α β r (v r) (deriv v r) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  have hq_ne : (deriv v r / r) ^ (k - 1) ≠ 0 := pow_ne_zero _ (div_ne_zero hdv_ne hr.ne')
  rw [radial_kHessian_expanded hk1 hkn hr hv_cd] at hode
  have h1 : hessianRadialConst n k *
      ((k : ℝ) * (deriv v r / r) ^ (k - 1) * deriv (deriv v) r +
        ((n - k : ℕ) : ℝ) * (deriv v r / r) ^ k) =
      -(α * v r + β * r * deriv v r) := by linarith
  have h2 : (k : ℝ) * (deriv v r / r) ^ (k - 1) * deriv (deriv v) r +
      ((n - k : ℕ) : ℝ) * (deriv v r / r) ^ k =
      -(α * v r + β * r * deriv v r) / hessianRadialConst n k := by
    rw [eq_div_iff hc_pos.ne', mul_comm]; exact h1
  have hpow_split : (deriv v r / r) ^ k = (deriv v r / r) ^ (k - 1) * (deriv v r / r) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
  rw [hpow_split] at h2
  have h3 : deriv (deriv v) r =
      (-(α * v r + β * r * deriv v r) / hessianRadialConst n k -
        ((n - k : ℕ) : ℝ) * ((deriv v r / r) ^ (k - 1) * (deriv v r / r))) /
        ((k : ℝ) * (deriv v r / r) ^ (k - 1)) := by
    rw [eq_div_iff (mul_ne_zero hk_pos.ne' hq_ne), mul_comm]; linarith
  dsimp only [radialSecondDerivRHS]
  rw [h3, div_pow]
  field_simp [hk_pos.ne', hc_pos.ne', hr.ne', hdv_ne]
  ring

private lemma radialSecondDerivRHS_abs_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β R_lo R_hi r y p : ℝ} (hR_lo : 0 < R_lo) (hr1 : R_lo ≤ r) (hr2 : r ≤ R_hi)
    {M_y m_p M_p : ℝ} (hmp : 0 < m_p) (hy : |y| ≤ M_y) (hp_lo : m_p ≤ |p|) (hp_hi : |p| ≤ M_p) :
    |radialSecondDerivRHS n k α β r y p| ≤
      (((n - k : ℕ) : ℝ) / ((k : ℝ) * R_lo)) * M_p +
        R_hi ^ (k - 1) * (|α| * M_y + |β| * R_hi * M_p) /
          ((k : ℝ) * hessianRadialConst n k * m_p ^ (k - 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  have hr_pos : 0 < r := hR_lo.trans_le hr1
  have hR_hi_pos : 0 < R_hi := hr_pos.trans_le hr2
  dsimp only [radialSecondDerivRHS]
  have h1 : |-(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * p| ≤
      (((n - k : ℕ) : ℝ) / ((k : ℝ) * R_lo)) * M_p := by
    rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))]
    exact mul_le_mul (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hr1 hk_pos.le)) hp_hi (abs_nonneg p) (by positivity)
  have h2 : |r ^ (k - 1) * (α * y + β * r * p) /
      ((k : ℝ) * hessianRadialConst n k * p ^ (k - 1))| ≤
      R_hi ^ (k - 1) * (|α| * M_y + |β| * R_hi * M_p) /
        ((k : ℝ) * hessianRadialConst n k * m_p ^ (k - 1)) := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_pos hr_pos, abs_of_pos hk_pos, abs_of_pos hc_pos]
    have hnum : r ^ (k - 1) * |α * y + β * r * p| ≤
        R_hi ^ (k - 1) * (|α| * M_y + |β| * R_hi * M_p) := by
      refine mul_le_mul (pow_le_pow_left₀ hr_pos.le hr2 _) ?_ (abs_nonneg _) (by positivity)
      calc |α * y + β * r * p| ≤ |α| * |y| + |β| * r * |p| := by
            have := abs_add_le (α * y) (β * r * p)
            rwa [abs_mul, abs_mul, abs_mul, abs_of_pos hr_pos] at this
        _ ≤ |α| * M_y + |β| * R_hi * M_p := by gcongr
    have hden : (k : ℝ) * hessianRadialConst n k * m_p ^ (k - 1) ≤
        (k : ℝ) * hessianRadialConst n k * |p| ^ (k - 1) := by gcongr
    have hMy_nn : 0 ≤ M_y := (abs_nonneg y).trans hy
    have hMp_nn : 0 ≤ M_p := (abs_nonneg p).trans hp_hi
    have hnum_nn : 0 ≤ R_hi ^ (k - 1) * (|α| * M_y + |β| * R_hi * M_p) :=
      mul_nonneg (pow_nonneg hR_hi_pos.le _)
        (add_nonneg (mul_nonneg (abs_nonneg _) hMy_nn)
          (mul_nonneg (mul_nonneg (abs_nonneg _) hR_hi_pos.le) hMp_nn))
    exact div_le_div₀ hnum_nn hnum
      (mul_pos (mul_pos hk_pos hc_pos) (pow_pos hmp _)) hden
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Lipschitz bound in $(y, p)$ for `radialSecondDerivRHS` when $|p_i - p_0| \le |p_0| / 2$
($p_0 \ne 0$). -/
private lemma radialSecondDerivRHS_sub_abs_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β R_lo R_hi r p₀ y₁ y₂ p₁ p₂ : ℝ} (hR_lo : 0 < R_lo) (hr1 : R_lo ≤ r) (hr2 : r ≤ R_hi)
    (hp₀ : p₀ ≠ 0) {M_y : ℝ} (hy₁M : |y₁| ≤ M_y) (hy₂M : |y₂| ≤ M_y)
    (hp₁ : |p₁ - p₀| ≤ |p₀| / 2) (hp₂ : |p₂ - p₀| ≤ |p₀| / 2) :
    |radialSecondDerivRHS n k α β r y₁ p₁ - radialSecondDerivRHS n k α β r y₂ p₂| ≤
      ((((n - k : ℕ) : ℝ) / ((k : ℝ) * R_lo)) +
        R_hi ^ (k - 1) * ((|α| + |β| * R_hi) +
          (|α| * M_y + |β| * R_hi * (3 * (|p₀| / 2))) *
            ((k : ℝ) * 3 ^ (k - 1) * (|p₀| / 2)⁻¹)) /
          ((k : ℝ) * hessianRadialConst n k * (|p₀| / 2) ^ (k - 1))) *
        max |y₁ - y₂| |p₁ - p₂| := by
  have _ := hy₁M
  have hMy_nn : 0 ≤ M_y := (abs_nonneg y₂).trans hy₂M
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  have hr_pos : 0 < r := hR_lo.trans_le hr1
  have hR_hi_pos : 0 < R_hi := hr_pos.trans_le hr2
  have hp₀_pos : 0 < |p₀| := abs_pos.mpr hp₀
  set mp : ℝ := |p₀| / 2
  have hmp_pos : 0 < mp := half_pos hp₀_pos
  have hp_bounds : ∀ p : ℝ, |p - p₀| ≤ mp → mp ≤ |p| ∧ |p| ≤ 3 * mp ∧ p ≠ 0 := fun p hp ↦ by
    have h1 := abs_sub_abs_le_abs_sub p₀ p
    have h2 := abs_sub_abs_le_abs_sub p p₀
    rw [abs_sub_comm] at h1
    have hlo : mp ≤ |p| := by dsimp only [mp] at *; linarith
    have hhi : |p| ≤ 3 * mp := by dsimp only [mp] at *; linarith
    exact ⟨hlo, hhi, fun h0 ↦ by rw [h0, abs_zero] at hlo; linarith⟩
  obtain ⟨hp₁_lo, hp₁_hi, hp₁_ne⟩ := hp_bounds p₁ hp₁
  obtain ⟨hp₂_lo, hp₂_hi, hp₂_ne⟩ := hp_bounds p₂ hp₂
  set D : ℝ := max |y₁ - y₂| |p₁ - p₂|
  have hD_nn : 0 ≤ D := le_max_of_le_left (abs_nonneg _)
  have hy_diff : |y₁ - y₂| ≤ D := le_max_left _ _
  have hp_diff : |p₁ - p₂| ≤ D := le_max_right _ _
  have hpow_diff : |p₁ ^ (k - 1) - p₂ ^ (k - 1)| ≤
      (k : ℝ) * (3 * mp) ^ (k - 1) * mp⁻¹ * |p₁ - p₂| := by
    have hgeom := geom_sum₂_mul p₁ p₂ (k - 1)
    have hsum_bd : |∑ i ∈ Finset.range (k - 1), p₁ ^ i * p₂ ^ (k - 1 - 1 - i)| ≤
        (k : ℝ) * (3 * mp) ^ (k - 1) * mp⁻¹ := by
      calc |∑ i ∈ Finset.range (k - 1), p₁ ^ i * p₂ ^ (k - 1 - 1 - i)|
          ≤ ∑ i ∈ Finset.range (k - 1), |p₁ ^ i * p₂ ^ (k - 1 - 1 - i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (k - 1), (3 * mp) ^ (k - 1) * mp⁻¹ := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            rw [abs_mul, abs_pow, abs_pow]
            have hpow_tot : i + (k - 1 - 1 - i) + 1 = k - 1 := by omega
            have h1 : |p₁| ^ i * |p₂| ^ (k - 1 - 1 - i) ≤
                (3 * mp) ^ i * (3 * mp) ^ (k - 1 - 1 - i) :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp₁_hi _)
                (pow_le_pow_left₀ (abs_nonneg _) hp₂_hi _) (by positivity) (by positivity)
            rw [← pow_add] at h1
            have h2 : (3 * mp) ^ (i + (k - 1 - 1 - i)) * mp ≤ (3 * mp) ^ (k - 1) := by
              calc (3 * mp) ^ (i + (k - 1 - 1 - i)) * mp
                  ≤ (3 * mp) ^ (i + (k - 1 - 1 - i)) * (3 * mp) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ = (3 * mp) ^ (i + (k - 1 - 1 - i) + 1) := by rw [pow_succ]
                _ = (3 * mp) ^ (k - 1) := by rw [hpow_tot]
            exact h1.trans ((le_mul_inv_iff₀ hmp_pos).mpr h2)
        _ = ((k - 1 : ℕ) : ℝ) * ((3 * mp) ^ (k - 1) * mp⁻¹) := by simp [nsmul_eq_mul]
        _ ≤ (k : ℝ) * (3 * mp) ^ (k - 1) * mp⁻¹ := by
            have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
            nlinarith [show 0 ≤ (3 * mp) ^ (k - 1) * mp⁻¹ by positivity]
    calc |p₁ ^ (k - 1) - p₂ ^ (k - 1)|
        = |(p₁ - p₂) * ∑ i ∈ Finset.range (k - 1), p₁ ^ i * p₂ ^ (k - 1 - 1 - i)| := by
          rw [← hgeom, mul_comm]
      _ = |p₁ - p₂| * |∑ i ∈ Finset.range (k - 1), p₁ ^ i * p₂ ^ (k - 1 - 1 - i)| := abs_mul _ _
      _ ≤ |p₁ - p₂| * ((k : ℝ) * (3 * mp) ^ (k - 1) * mp⁻¹) :=
          mul_le_mul_of_nonneg_left hsum_bd (abs_nonneg _)
      _ = (k : ℝ) * (3 * mp) ^ (k - 1) * mp⁻¹ * |p₁ - p₂| := by ring
  set A₁ : ℝ := α * y₁ + β * r * p₁
  set A₂ : ℝ := α * y₂ + β * r * p₂
  have hA_diff : |A₁ - A₂| ≤ (|α| + |β| * R_hi) * D := by
    have heq : A₁ - A₂ = α * (y₁ - y₂) + β * r * (p₁ - p₂) := by dsimp only [A₁, A₂]; ring
    rw [heq]
    calc |α * (y₁ - y₂) + β * r * (p₁ - p₂)|
        ≤ |α| * |y₁ - y₂| + |β| * r * |p₁ - p₂| := by
          have := abs_add_le (α * (y₁ - y₂)) (β * r * (p₁ - p₂))
          rwa [abs_mul, abs_mul, abs_mul, abs_of_pos hr_pos] at this
      _ ≤ |α| * D + |β| * R_hi * D := by gcongr
      _ = (|α| + |β| * R_hi) * D := by ring
  have hA₂_bd : |A₂| ≤ |α| * M_y + |β| * R_hi * (3 * mp) := by
    dsimp only [A₂]
    calc |α * y₂ + β * r * p₂| ≤ |α| * |y₂| + |β| * r * |p₂| := by
          have := abs_add_le (α * y₂) (β * r * p₂)
          rwa [abs_mul, abs_mul, abs_mul, abs_of_pos hr_pos] at this
      _ ≤ |α| * M_y + |β| * R_hi * (3 * mp) := by gcongr
  set C_den : ℝ := (k : ℝ) * hessianRadialConst n k
  have hC_den_pos : 0 < C_den := mul_pos hk_pos hc_pos
  have hquot_id : A₁ / (C_den * p₁ ^ (k - 1)) - A₂ / (C_den * p₂ ^ (k - 1)) =
      (A₁ - A₂) / (C_den * p₁ ^ (k - 1)) +
        A₂ * (p₂ ^ (k - 1) - p₁ ^ (k - 1)) /
          (C_den * p₁ ^ (k - 1) * p₂ ^ (k - 1)) := by
    field_simp [hC_den_pos.ne', pow_ne_zero (k - 1) hp₁_ne, pow_ne_zero (k - 1) hp₂_ne]
    ring
  have hterm1 : |A₁ - A₂| / (C_den * |p₁| ^ (k - 1)) ≤
      (|α| + |β| * R_hi) * D / (C_den * mp ^ (k - 1)) :=
    div_le_div₀ (mul_nonneg (by positivity) hD_nn) hA_diff
      (mul_pos hC_den_pos (pow_pos hmp_pos _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmp_pos.le hp₁_lo _) hC_den_pos.le)
  have hterm2 : |A₂| * |p₂ ^ (k - 1) - p₁ ^ (k - 1)| /
      (C_den * |p₁| ^ (k - 1) * |p₂| ^ (k - 1)) ≤
      (|α| * M_y + |β| * R_hi * (3 * mp)) *
        ((k : ℝ) * 3 ^ (k - 1) * mp⁻¹) * D / (C_den * mp ^ (k - 1)) := by
    have hcoeff_nn : 0 ≤ (k : ℝ) * (3 * mp) ^ (k - 1) * mp⁻¹ :=
      mul_nonneg (mul_nonneg hk_pos.le (pow_nonneg (by linarith) _)) (inv_nonneg.mpr hmp_pos.le)
    have hnum : |A₂| * |p₂ ^ (k - 1) - p₁ ^ (k - 1)| ≤
        ((|α| * M_y + |β| * R_hi * (3 * mp)) *
          ((k : ℝ) * 3 ^ (k - 1) * mp⁻¹) * D) * mp ^ (k - 1) := by
      rw [abs_sub_comm]
      have hmul_pow : (3 * mp) ^ (k - 1) = 3 ^ (k - 1) * mp ^ (k - 1) := by rw [mul_pow]
      calc |A₂| * |p₁ ^ (k - 1) - p₂ ^ (k - 1)|
          ≤ (|α| * M_y + |β| * R_hi * (3 * mp)) *
              ((k : ℝ) * (3 * mp) ^ (k - 1) * mp⁻¹ * D) :=
            mul_le_mul hA₂_bd (hpow_diff.trans (mul_le_mul_of_nonneg_left hp_diff hcoeff_nn))
              (abs_nonneg _) (by positivity)
        _ = ((|α| * M_y + |β| * R_hi * (3 * mp)) *
              ((k : ℝ) * 3 ^ (k - 1) * mp⁻¹) * D) * mp ^ (k - 1) := by
            rw [hmul_pow]; ring
    have hden_ge : (C_den * mp ^ (k - 1)) * mp ^ (k - 1) ≤
        C_den * |p₁| ^ (k - 1) * |p₂| ^ (k - 1) := by
      calc (C_den * mp ^ (k - 1)) * mp ^ (k - 1)
          = C_den * mp ^ (k - 1) * mp ^ (k - 1) := by ring
        _ ≤ C_den * |p₁| ^ (k - 1) * |p₂| ^ (k - 1) := by gcongr
    have hnum_nn : 0 ≤ ((|α| * M_y + |β| * R_hi * (3 * mp)) *
        ((k : ℝ) * 3 ^ (k - 1) * mp⁻¹) * D) * mp ^ (k - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hD_nn)
        (pow_nonneg hmp_pos.le _)
    have hdiv1 := div_le_div₀ hnum_nn hnum
      (mul_pos (mul_pos hC_den_pos (pow_pos hmp_pos _)) (pow_pos hmp_pos _)) hden_ge
    rwa [mul_div_mul_right _ _ (pow_ne_zero (k - 1) hmp_pos.ne')] at hdiv1
  have hlin_term : |-(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * p₁ -
      (-(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * p₂)| ≤
      (((n - k : ℕ) : ℝ) / ((k : ℝ) * R_lo)) * D := by
    have heq : -(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * p₁ -
        (-(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * p₂) =
        -(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * (p₁ - p₂) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))]
    exact mul_le_mul (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hr1 hk_pos.le)) hp_diff (abs_nonneg _) (by positivity)
  have hnonlin : |r ^ (k - 1) * A₁ / (C_den * p₁ ^ (k - 1)) -
      r ^ (k - 1) * A₂ / (C_den * p₂ ^ (k - 1))| ≤
      R_hi ^ (k - 1) * ((|α| + |β| * R_hi) +
        (|α| * M_y + |β| * R_hi * (3 * mp)) * ((k : ℝ) * 3 ^ (k - 1) * mp⁻¹)) /
        (C_den * mp ^ (k - 1)) * D := by
    have heq : r ^ (k - 1) * A₁ / (C_den * p₁ ^ (k - 1)) -
        r ^ (k - 1) * A₂ / (C_den * p₂ ^ (k - 1)) =
        r ^ (k - 1) * (A₁ / (C_den * p₁ ^ (k - 1)) - A₂ / (C_den * p₂ ^ (k - 1))) := by ring
    rw [heq, abs_mul, abs_pow, abs_of_pos hr_pos, hquot_id]
    have htri := abs_add_le ((A₁ - A₂) / (C_den * p₁ ^ (k - 1)))
      (A₂ * (p₂ ^ (k - 1) - p₁ ^ (k - 1)) / (C_den * p₁ ^ (k - 1) * p₂ ^ (k - 1)))
    rw [abs_div, abs_mul, abs_of_pos hC_den_pos, abs_pow,
      abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hC_den_pos, abs_pow, abs_pow] at htri
    have hsum_le : |A₁ - A₂| / (C_den * |p₁| ^ (k - 1)) +
        |A₂| * |p₂ ^ (k - 1) - p₁ ^ (k - 1)| / (C_den * |p₁| ^ (k - 1) * |p₂| ^ (k - 1)) ≤
        ((|α| + |β| * R_hi) +
          (|α| * M_y + |β| * R_hi * (3 * mp)) * ((k : ℝ) * 3 ^ (k - 1) * mp⁻¹)) * D /
          (C_den * mp ^ (k - 1)) := by
      linarith [show ((|α| + |β| * R_hi) * D / (C_den * mp ^ (k - 1))) +
        ((|α| * M_y + |β| * R_hi * (3 * mp)) * ((k : ℝ) * 3 ^ (k - 1) * mp⁻¹) * D /
          (C_den * mp ^ (k - 1))) =
        ((|α| + |β| * R_hi) +
          (|α| * M_y + |β| * R_hi * (3 * mp)) * ((k : ℝ) * 3 ^ (k - 1) * mp⁻¹)) * D /
          (C_den * mp ^ (k - 1)) by ring]
    calc r ^ (k - 1) * |(A₁ - A₂) / (C_den * p₁ ^ (k - 1)) +
          A₂ * (p₂ ^ (k - 1) - p₁ ^ (k - 1)) / (C_den * p₁ ^ (k - 1) * p₂ ^ (k - 1))|
        ≤ R_hi ^ (k - 1) * (((|α| + |β| * R_hi) +
            (|α| * M_y + |β| * R_hi * (3 * mp)) * ((k : ℝ) * 3 ^ (k - 1) * mp⁻¹)) * D /
            (C_den * mp ^ (k - 1))) :=
          mul_le_mul (pow_le_pow_left₀ hr_pos.le hr2 _) (htri.trans hsum_le)
            (abs_nonneg _) (by positivity)
      _ = R_hi ^ (k - 1) * ((|α| + |β| * R_hi) +
            (|α| * M_y + |β| * R_hi * (3 * mp)) * ((k : ℝ) * 3 ^ (k - 1) * mp⁻¹)) /
            (C_den * mp ^ (k - 1)) * D := by ring
  dsimp only [radialSecondDerivRHS]
  have hsplit : (-(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * p₁ -
      r ^ (k - 1) * A₁ / (C_den * p₁ ^ (k - 1))) -
      (-(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * p₂ -
      r ^ (k - 1) * A₂ / (C_den * p₂ ^ (k - 1))) =
      (-(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * p₁ -
        (-(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * p₂)) -
      (r ^ (k - 1) * A₁ / (C_den * p₁ ^ (k - 1)) -
        r ^ (k - 1) * A₂ / (C_den * p₂ ^ (k - 1))) := by ring
  change |(-(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * p₁ -
      r ^ (k - 1) * A₁ / (C_den * p₁ ^ (k - 1))) -
      (-(((n - k : ℕ) : ℝ) / ((k : ℝ) * r)) * p₂ -
      r ^ (k - 1) * A₂ / (C_den * p₂ ^ (k - 1)))| ≤ _
  rw [hsplit]
  exact (abs_sub _ _).trans
    ((add_le_add hlin_term hnonlin).trans_eq (by dsimp only [C_den, mp]; ring))

/-! ### 2. Left-Endpoint Limits and One-Sided Derivatives -/

/-- Any continuous function on $[a, b)$ whose derivative is bounded by $B \ge 0$ on $(a, b)$
is $B$-Lipschitz on $[a, b)$ and admits a finite limit as $r \to b^-$. -/
private lemma exists_tendsto_nhdsLT_of_deriv_bounded {f : ℝ → ℝ} {a b B : ℝ} (hab : a < b)
    (hB : 0 ≤ B) (hf_cont : ContinuousOn f (Set.Ico a b))
    (hf_deriv : ∀ r ∈ Set.Ioo a b, HasDerivAt f (deriv f r) r ∧ |deriv f r| ≤ B) :
    ∃ L : ℝ, Tendsto f (𝓝[<] b) (𝓝 L) := by
  have hlip : ∀ x ∈ Set.Ico a b, ∀ y ∈ Set.Ico a b, |f x - f y| ≤ B * |x - y| := by
    suffices hle : ∀ x ∈ Set.Ico a b, ∀ y ∈ Set.Ico a b, x ≤ y → |f y - f x| ≤ B * (y - x) by
      intro x hx y hy
      rcases le_total x y with hxy | hyx
      · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact hle x hx y hy hxy
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hle y hy x hx hyx
    intro x hx y hy hxy
    have hax : a ≤ x := hx.1
    have hyb : y < b := hy.2
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
        (hf_cont.mono fun z hz ↦ ⟨le_trans hax hz.1, lt_of_le_of_lt hz.2 hyb⟩)
        (fun z hz ↦ (hf_deriv z ⟨lt_of_le_of_lt hax hz.1, lt_trans hz.2 hyb⟩).1)
      have hderiv_c := (hf_deriv c ⟨lt_of_le_of_lt hax hc.1, lt_trans hc.2 hyb⟩).2
      have hsub_eq : f y - f x = deriv f c * (y - x) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [hsub_eq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right hderiv_c (sub_nonneg.mpr hlt.le)
  let u : ℕ → ℝ := fun m ↦ b - (b - a) / ((m : ℝ) + 2)
  have hu_mem : ∀ m : ℕ, u m ∈ Set.Ioo a b := fun m ↦ by
    dsimp only [u]
    have hden : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv_pos : 0 < (b - a) / ((m : ℝ) + 2) := div_pos (sub_pos.mpr hab) (by linarith)
    have hdiv_lt : (b - a) / ((m : ℝ) + 2) < b - a :=
      div_lt_self (sub_pos.mpr hab) hden
    exact ⟨by linarith, by linarith⟩
  have hu_cauchy : CauchySeq (fun m ↦ f (u m)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((B + 1) * (b - a) / ε)
    refine ⟨N, fun m hm n' hn' ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiff_u : |u m - u n'| ≤ (b - a) / ((N : ℝ) + 2) := by
      dsimp only [u]
      have h1 : 0 < (b - a) / ((m : ℝ) + 2) := div_pos (sub_pos.mpr hab) (by positivity)
      have h2 : 0 < (b - a) / ((n' : ℝ) + 2) := div_pos (sub_pos.mpr hab) (by positivity)
      have h1_le : (b - a) / ((m : ℝ) + 2) ≤ (b - a) / ((N : ℝ) + 2) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hm 2)
      have h2_le : (b - a) / ((n' : ℝ) + 2) ≤ (b - a) / ((N : ℝ) + 2) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn' 2)
      rw [show (b - (b - a) / ((m : ℝ) + 2)) - (b - (b - a) / ((n' : ℝ) + 2)) =
        (b - a) / ((n' : ℝ) + 2) - (b - a) / ((m : ℝ) + 2) by ring, abs_le]
      exact ⟨by linarith, by linarith⟩
    calc |f (u m) - f (u n')| ≤ B * |u m - u n'| :=
          hlip (u m) ⟨(hu_mem m).1.le, (hu_mem m).2⟩ (u n') ⟨(hu_mem n').1.le, (hu_mem n').2⟩
      _ ≤ (B + 1) * ((b - a) / ((N : ℝ) + 2)) :=
          mul_le_mul (by linarith) hdiff_u (abs_nonneg _) (by positivity)
      _ < ε := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          have hε_lt := (div_lt_iff₀ hε).mp hN
          have hN_pos : (0 : ℝ) < (N : ℝ) := by
            exact_mod_cast (by
              by_contra hN0; push Not at hN0; interval_cases N
              simp only [Nat.cast_zero] at hN
              linarith [div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ B + 1)
                (sub_nonneg.mpr hab.le)) hε.le] : 0 < N)
          nlinarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
  set δ_r : ℝ := min (b - a) (ε / (2 * (B + 1)))
  have hδ_r_pos : 0 < δ_r := lt_min (sub_pos.mpr hab) (div_pos hε (by positivity))
  refine ⟨δ_r, hδ_r_pos, fun {r} hr_lt_b hr_dist ↦ ?_⟩
  rw [Set.mem_Iio] at hr_lt_b
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt_b), neg_sub] at hr_dist
  have hr_gt_a : a < r := by linarith [min_le_left (b - a) (ε / (2 * (B + 1)))]
  have hr_close : b - r < ε / (2 * (B + 1)) := hr_dist.trans_le (min_le_right _ _)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b - a) / (ε / (2 * (B + 1))))
  set m : ℕ := max M N₁
  have hm_close : b - u m < ε / (2 * (B + 1)) := by
    dsimp only [u]; rw [sub_sub_cancel]
    have hle_N₁ : (b - a) / ((m : ℝ) + 2) ≤ (b - a) / ((N₁ : ℝ) + 2) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right M N₁) 2)
    have hlt_N₁ : (b - a) / ((N₁ : ℝ) + 2) < ε / (2 * (B + 1)) := by
      rw [div_lt_iff₀ (by positivity)]
      have hε2_pos : 0 < ε / (2 * (B + 1)) := div_pos hε (by linarith)
      have h1 := (div_lt_iff₀ hε2_pos).mp hN₁
      nlinarith
    exact hle_N₁.trans_lt hlt_N₁
  have hdiff_ru : |r - u m| ≤ ε / (2 * (B + 1)) := by
    rw [abs_le]
    have hr_nn : 0 < b - r := sub_pos.mpr hr_lt_b
    have hu_nn : 0 < b - u m := sub_pos.mpr (hu_mem m).2
    exact ⟨by linarith, by linarith⟩
  have hstep1 : |f r - f (u m)| ≤ ε / 2 := by
    calc |f r - f (u m)| ≤ B * |r - u m| :=
          hlip r ⟨hr_gt_a.le, hr_lt_b⟩ (u m) ⟨(hu_mem m).1.le, (hu_mem m).2⟩
      _ ≤ (B + 1) * (ε / (2 * (B + 1))) :=
          mul_le_mul (by linarith) hdiff_ru (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [show B + 1 ≠ 0 by linarith]
  have hstep2 : |f (u m) - L| < ε / 2 := by
    simpa [Real.dist_eq] using hM m (le_max_left M N₁)
  rw [Real.dist_eq]
  have htri := abs_add_le (f r - f (u m)) (f (u m) - L)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- Left-hand derivative at $b$ for a function continuous on $[a, b)$ with left limit $L$
whose derivative on $(a, b)$ tends to $M$ as $r \to b^-$. -/
private lemma hasDerivWithinAt_Iic_of_tendsto_deriv {f : ℝ → ℝ} {a b L M : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Set.Ico a b))
    (hf_lim : Tendsto f (𝓝[<] b) (𝓝 L))
    (hf_deriv : ∀ r ∈ Set.Ioo a b, HasDerivAt f (deriv f r) r)
    (hf'_lim : Tendsto (deriv f) (𝓝[<] b) (𝓝 M)) :
    HasDerivWithinAt (fun t ↦ if t < b then f t else L) M (Set.Iic b) b := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf'_lim (ε / 2) (half_pos hε)
  set δ : ℝ := min (b - a) δ₀
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hab) hδ₀_pos
  refine ⟨δ, hδ_pos, fun {x} hx_mem hx_dist ↦ ?_⟩
  have hx_lt_b : x < b := lt_of_le_of_ne hx_mem.1 hx_mem.2
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt_b), neg_sub] at hx_dist
  have hx_gt_a : a < x := by linarith [min_le_left (b - a) δ₀]
  have hx_close : b - x < δ₀ := hx_dist.trans_le (min_le_right _ _)
  have hfx_eq : (if x < b then f x else L) = f x := ite_eq_left_iff.mpr fun h ↦ absurd hx_lt_b h
  have hfb_eq : (if b < b then f b else L) = L :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl b)
  rw [slope_def_field, hfx_eq, hfb_eq]
  have ht_lim : Tendsto (fun y ↦ (f y - f x) / (y - x)) (𝓝[<] b) (𝓝 ((L - f x) / (b - x))) :=
    (hf_lim.sub tendsto_const_nhds).div
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds)
      (sub_ne_zero.mpr hx_lt_b.ne')
  have h_ev_bound : ∀ᶠ y in 𝓝[<] b, |(f y - f x) / (y - x) - M| ≤ ε / 2 := by
    filter_upwards [Ioo_mem_nhdsLT hx_lt_b] with y hy
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hy.1
      (hf_cont.mono fun z hz ↦ ⟨le_trans hx_gt_a.le hz.1, lt_of_le_of_lt hz.2 hy.2⟩)
      (fun z hz ↦ hf_deriv z ⟨lt_trans hx_gt_a hz.1, lt_trans hz.2 hy.2⟩)
    rw [← hslope]
    have hc_lt_b : c < b := lt_trans hc.2 hy.2
    have hc_dist : dist c b < δ₀ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc_lt_b), neg_sub]
      linarith [hc.1]
    exact (le_of_lt (by simpa [Real.dist_eq] using hδ₀ hc_lt_b hc_dist))
  have h_lim_le : |(L - f x) / (b - x) - M| ≤ ε / 2 :=
    le_of_tendsto (ht_lim.sub tendsto_const_nhds).abs h_ev_bound
  rw [Real.dist_eq, ← neg_div_neg_eq, neg_sub, neg_sub]
  linarith

/-! ### 3. Local Picard Continuation Past an Endpoint -/

/-- Local Picard–Lindelöf existence on $[R_1, R_1 + \eta]$ ($\eta > 0$) starting from
$(v_1, p_1)$ with $v_1 > 0$ and $p_1 \ne 0$. -/
private lemma picard_extend_after_endpoint {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β R₁ v₁ p₁ : ℝ} (hR₁ : 0 < R₁) (hv₁ : 0 < v₁) (hp₁ : p₁ ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∃ w q : ℝ → ℝ,
      w R₁ = v₁ ∧ q R₁ = p₁ ∧
      ContinuousOn w (Set.Icc R₁ (R₁ + η)) ∧
      ContinuousOn q (Set.Icc R₁ (R₁ + η)) ∧
      (∀ t ∈ Set.Icc R₁ (R₁ + η), 0 < w t ∧ q t ≠ 0) ∧
      (∀ t ∈ Set.Icc R₁ (R₁ + η), HasDerivAt w (q t) t) ∧
      (∀ t ∈ Set.Icc R₁ (R₁ + η),
        HasDerivAt q (radialSecondDerivRHS n k α β t (w t) (q t)) t) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  have hp₁_pos : 0 < |p₁| := abs_pos.mpr hp₁
  set δ₀ : ℝ := min (v₁ / 2) (|p₁| / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hv₁) (half_pos hp₁_pos)
  set M_y : ℝ := |v₁| + δ₀
  set m_p : ℝ := |p₁| / 2
  set M_p : ℝ := 3 * m_p
  have hmp_pos : 0 < m_p := half_pos hp₁_pos
  have hMy_nn : 0 ≤ M_y := by positivity
  have hMp_nn : 0 ≤ M_p := by positivity
  set B₂ : ℝ := (((n - k : ℕ) : ℝ) / ((k : ℝ) * R₁)) * M_p +
    (R₁ + 1) ^ (k - 1) * (|α| * M_y + |β| * (R₁ + 1) * M_p) /
      ((k : ℝ) * hessianRadialConst n k * m_p ^ (k - 1))
  have hB₂_nn : 0 ≤ B₂ := by positivity
  set B_rhs : ℝ := max M_p B₂
  have hBrhs_nn : 0 ≤ B_rhs := le_max_of_le_left hMp_nn
  set L₂ : ℝ := (((n - k : ℕ) : ℝ) / ((k : ℝ) * R₁)) +
    (R₁ + 1) ^ (k - 1) * ((|α| + |β| * (R₁ + 1)) +
      (|α| * M_y + |β| * (R₁ + 1) * (3 * m_p)) *
        ((k : ℝ) * 3 ^ (k - 1) * m_p⁻¹)) /
      ((k : ℝ) * hessianRadialConst n k * m_p ^ (k - 1))
  have hL₂_nn : 0 ≤ L₂ := by positivity
  set L_rhs : ℝ := max 1 L₂
  have hLrhs_nn : 0 ≤ L_rhs := zero_le_one.trans (le_max_left 1 L₂)
  set η : ℝ := min 1 (min (δ₀ / (B_rhs + 1)) (1 / (2 * (L_rhs + 1))))
  have hη_pos : 0 < η := lt_min zero_lt_one (lt_min (div_pos hδ₀_pos (by linarith))
    (div_pos zero_lt_one (by linarith)))
  have hη_le_one : η ≤ 1 := min_le_left _ _
  have hR_le : R₁ ≤ R₁ + η := le_add_of_nonneg_right hη_pos.le
  let X := C(Set.Icc R₁ (R₁ + η), ℝ × ℝ)
  let φ₀ : X := ContinuousMap.const _ (v₁, p₁)
  let S : Set X := Metric.closedBall φ₀ δ₀
  have hS_ne : S.Nonempty := ⟨φ₀, Metric.mem_closedBall_self hδ₀_pos.le⟩
  have hS_closed : IsClosed S := Metric.isClosed_closedBall
  have hS_bounds : ∀ φ ∈ S, ∀ s : ℝ,
      v₁ / 2 ≤ (extendIccProd hR_le φ s).1 ∧
      |(extendIccProd hR_le φ s).1| ≤ M_y ∧
      m_p ≤ |(extendIccProd hR_le φ s).2| ∧
      |(extendIccProd hR_le φ s).2| ≤ M_p ∧
      |(extendIccProd hR_le φ s).2 - p₁| ≤ |p₁| / 2 ∧
      (extendIccProd hR_le φ s).2 ≠ 0 := by
    intro φ hφ s
    rw [Metric.mem_closedBall] at hφ
    set x_cl : Set.Icc R₁ (R₁ + η) :=
      ⟨max R₁ (min s (R₁ + η)), ⟨le_max_left R₁ _, max_le hR_le (min_le_right s (R₁ + η))⟩⟩
    have hdist_x : dist (φ x_cl) (v₁, p₁) ≤ δ₀ :=
      (ContinuousMap.dist_apply_le_dist x_cl).trans hφ
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hdist_x
    have hy_close : |(extendIccProd hR_le φ s).1 - v₁| ≤ δ₀ := hdist_x.1
    have hp_close : |(extendIccProd hR_le φ s).2 - p₁| ≤ δ₀ := hdist_x.2
    have hy_sub := abs_sub_abs_le_abs_sub (extendIccProd hR_le φ s).1 v₁
    have hp_sub1 := abs_sub_abs_le_abs_sub p₁ (extendIccProd hR_le φ s).2
    have hp_sub2 := abs_sub_abs_le_abs_sub (extendIccProd hR_le φ s).2 p₁
    rw [abs_sub_comm] at hp_sub1
    have hp_mp : |(extendIccProd hR_le φ s).2 - p₁| ≤ m_p :=
      hp_close.trans (min_le_right _ _)
    have hp_lo : m_p ≤ |(extendIccProd hR_le φ s).2| := by dsimp only [m_p] at *; linarith
    have hp_hi : |(extendIccProd hR_le φ s).2| ≤ M_p := by dsimp only [M_p, m_p] at *; linarith
    refine ⟨?_, ?_, hp_lo, hp_hi, hp_mp, fun h0 ↦ by rw [h0, abs_zero] at hp_lo; linarith⟩
    · have hy_v1 : |(extendIccProd hR_le φ s).1 - v₁| ≤ v₁ / 2 :=
        hy_close.trans (min_le_left _ _)
      linarith [(abs_le.mp hy_v1).1]
    · dsimp only [M_y]; linarith
  let rhsFn (φ : X) (s : ℝ) : ℝ :=
    radialSecondDerivRHS n k α β (max R₁ (min s (R₁ + η)))
      (extendIccProd hR_le φ s).1 (extendIccProd hR_le φ s).2
  have hrhsFn_cont : ∀ φ ∈ S, Continuous (rhsFn φ) := by
    intro φ hφ
    have hcl_cont : Continuous (fun s : ℝ ↦ max R₁ (min s (R₁ + η))) :=
      continuous_const.max (continuous_id.min continuous_const)
    have h1_cont : Continuous (fun s : ℝ ↦ (extendIccProd hR_le φ s).1) :=
      continuous_fst.comp (continuous_extendIccProd hR_le φ)
    have h2_cont : Continuous (fun s : ℝ ↦ (extendIccProd hR_le φ s).2) :=
      continuous_snd.comp (continuous_extendIccProd hR_le φ)
    dsimp only [rhsFn, radialSecondDerivRHS]
    refine (((continuous_const.div (continuous_const.mul hcl_cont) fun s ↦
        mul_ne_zero hk_pos.ne' (lt_of_lt_of_le hR₁ (le_max_left R₁ _)).ne').neg.mul h2_cont).sub
      (((hcl_cont.pow (k - 1)).mul
        ((continuous_const.mul h1_cont).add
          ((continuous_const.mul hcl_cont).mul h2_cont))).div
        (continuous_const.mul (h2_cont.pow (k - 1))) fun s ↦
          mul_ne_zero (mul_ne_zero hk_pos.ne' hc_pos.ne')
            (pow_ne_zero (k - 1) (hS_bounds φ hφ s).2.2.2.2.2)))
  have hrhsFn_bound : ∀ φ ∈ S, ∀ s : ℝ, |rhsFn φ s| ≤ B_rhs := by
    intro φ hφ s
    obtain ⟨_, hyM, hp_lo, hp_hi, _, _⟩ := hS_bounds φ hφ s
    have hcl_lo : R₁ ≤ max R₁ (min s (R₁ + η)) := le_max_left _ _
    have hcl_hi : max R₁ (min s (R₁ + η)) ≤ R₁ + 1 :=
      max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    exact (radialSecondDerivRHS_abs_le hk1 hkn hR₁ hcl_lo hcl_hi hmp_pos hyM hp_lo hp_hi).trans
      (le_max_right M_p B₂)
  have hrhsFn_lip : ∀ φ ∈ S, ∀ ψ ∈ S, ∀ s : ℝ, |rhsFn φ s - rhsFn ψ s| ≤ L_rhs * dist φ ψ := by
    intro φ hφ ψ hψ s
    obtain ⟨_, hy₁M, _, _, hp₁_close, _⟩ := hS_bounds φ hφ s
    obtain ⟨_, hy₂M, _, _, hp₂_close, _⟩ := hS_bounds ψ hψ s
    have hcl_lo : R₁ ≤ max R₁ (min s (R₁ + η)) := le_max_left _ _
    have hcl_hi : max R₁ (min s (R₁ + η)) ≤ R₁ + 1 :=
      max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    set x_cl : Set.Icc R₁ (R₁ + η) :=
      ⟨max R₁ (min s (R₁ + η)), ⟨le_max_left R₁ _, max_le hR_le (min_le_right s (R₁ + η))⟩⟩
    have hdist_x : max |(extendIccProd hR_le φ s).1 - (extendIccProd hR_le ψ s).1|
        |(extendIccProd hR_le φ s).2 - (extendIccProd hR_le ψ s).2| ≤ dist φ ψ := by
      have h := ContinuousMap.dist_apply_le_dist (f := φ) (g := ψ) x_cl
      rwa [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h
    exact (radialSecondDerivRHS_sub_abs_le hk1 hkn hR₁ hcl_lo hcl_hi hp₁ hy₁M hy₂M
      hp₁_close hp₂_close).trans
      ((mul_le_mul (le_max_right 1 L₂) hdist_x (le_max_of_le_left (abs_nonneg _)) hLrhs_nn).trans_eq
        rfl)
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have : Nonempty S := hS_ne.to_subtype
  let T_op : S → S := fun φ ↦
    ⟨⟨fun x ↦ (v₁ + ∫ s in R₁..x.1, (extendIccProd hR_le φ.1 s).2,
        p₁ + ∫ s in R₁..x.1, rhsFn φ.1 s), by
        have h1 : Continuous (fun t : ℝ ↦ v₁ + ∫ s in R₁..t, (extendIccProd hR_le φ.1 s).2) :=
          continuous_const.add (intervalIntegral.continuous_primitive
            (fun u v ↦ (continuous_snd.comp
              (continuous_extendIccProd hR_le φ.1)).intervalIntegrable u v) R₁)
        have h2 : Continuous (fun t : ℝ ↦ p₁ + ∫ s in R₁..t, rhsFn φ.1 s) :=
          continuous_const.add (intervalIntegral.continuous_primitive
            (fun u v ↦ (hrhsFn_cont φ.1 φ.2).intervalIntegrable u v) R₁)
        exact (h1.comp continuous_subtype_val).prodMk (h2.comp continuous_subtype_val)⟩, by
      rw [Metric.mem_closedBall, ContinuousMap.dist_le hδ₀_pos.le]
      intro x
      have hx_ge : R₁ ≤ x.1 := x.2.1
      have hx_le : x.1 ≤ R₁ + η := x.2.2
      simp only [ContinuousMap.coe_mk, φ₀, ContinuousMap.const_apply, Prod.dist_eq,
        Real.dist_eq, add_sub_cancel_left, max_le_iff]
      have hint1_bd : |∫ s in R₁..x.1, (extendIccProd hR_le φ.1 s).2| ≤ δ₀ := by
        have hcont2 := continuous_snd.comp (continuous_extendIccProd hR_le φ.1)
        calc |∫ s in R₁..x.1, (extendIccProd hR_le φ.1 s).2|
            ≤ M_p * (x.1 - R₁) :=
              integral_abs_le_const_Icc' hx_ge (hcont2.intervalIntegrable R₁ x.1)
                fun s _ ↦ (hS_bounds φ.1 φ.2 s).2.2.2.1
          _ ≤ B_rhs * η :=
              mul_le_mul (le_max_left M_p B₂) (by linarith) (sub_nonneg.mpr hx_ge) hBrhs_nn
          _ ≤ (B_rhs + 1) * (δ₀ / (B_rhs + 1)) :=
              mul_le_mul (by linarith) ((min_le_right _ _).trans (min_le_left _ _))
                hη_pos.le (by linarith)
          _ = δ₀ := mul_div_cancel₀ _ (by linarith)
      have hint2_bd : |∫ s in R₁..x.1, rhsFn φ.1 s| ≤ δ₀ := by
        calc |∫ s in R₁..x.1, rhsFn φ.1 s|
            ≤ B_rhs * (x.1 - R₁) :=
              integral_abs_le_const_Icc' hx_ge ((hrhsFn_cont φ.1 φ.2).intervalIntegrable R₁ x.1)
                fun s _ ↦ hrhsFn_bound φ.1 φ.2 s
          _ ≤ B_rhs * η := mul_le_mul_of_nonneg_left (by linarith) hBrhs_nn
          _ ≤ (B_rhs + 1) * (δ₀ / (B_rhs + 1)) :=
              mul_le_mul (by linarith) ((min_le_right _ _).trans (min_le_left _ _))
                hη_pos.le (by linarith)
          _ = δ₀ := mul_div_cancel₀ _ (by linarith)
      exact ⟨hint1_bd, hint2_bd⟩⟩
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T_op := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun φ ψ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq,
      ContinuousMap.dist_le (mul_nonneg (by positivity) dist_nonneg)]
    intro x
    have hx_ge : R₁ ≤ x.1 := x.2.1
    have hx_le : x.1 ≤ R₁ + η := x.2.2
    simp only [T_op, ContinuousMap.coe_mk, Prod.dist_eq, Real.dist_eq,
      add_sub_add_left_eq_sub, max_le_iff]
    have hD_nn : 0 ≤ dist φ.1 ψ.1 := dist_nonneg
    have hη_bound : L_rhs * η ≤ 1 / 2 := by
      calc L_rhs * η ≤ (L_rhs + 1) * (1 / (2 * (L_rhs + 1))) :=
            mul_le_mul (by linarith) ((min_le_right _ _).trans (min_le_right _ _))
              hη_pos.le (by linarith)
        _ = 1 / 2 := by field_simp [show L_rhs + 1 ≠ 0 by linarith]
    have hcomp1 : |∫ s in R₁..x.1, ((extendIccProd hR_le φ.1 s).2 -
        (extendIccProd hR_le ψ.1 s).2)| ≤ (1 / 2 : ℝ) * dist φ.1 ψ.1 := by
      have hcont_sub := (continuous_snd.comp (continuous_extendIccProd hR_le φ.1)).sub
        (continuous_snd.comp (continuous_extendIccProd hR_le ψ.1))
      calc |∫ s in R₁..x.1, ((extendIccProd hR_le φ.1 s).2 -
            (extendIccProd hR_le ψ.1 s).2)|
          ≤ dist φ.1 ψ.1 * (x.1 - R₁) :=
            integral_abs_le_const_Icc' hx_ge (hcont_sub.intervalIntegrable R₁ x.1) fun s _ ↦ by
              set x_cl : Set.Icc R₁ (R₁ + η) :=
                ⟨max R₁ (min s (R₁ + η)),
                  ⟨le_max_left R₁ _, max_le hR_le (min_le_right s (R₁ + η))⟩⟩
              have h := ContinuousMap.dist_apply_le_dist (f := φ.1) (g := ψ.1) x_cl
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at h
              exact h.2
        _ ≤ L_rhs * η * dist φ.1 ψ.1 := by
            have h1 : x.1 - R₁ ≤ L_rhs * η :=
              (by linarith : x.1 - R₁ ≤ η).trans
                (le_mul_of_one_le_left hη_pos.le (le_max_left 1 L₂))
            calc dist φ.1 ψ.1 * (x.1 - R₁)
                ≤ dist φ.1 ψ.1 * (L_rhs * η) := mul_le_mul_of_nonneg_left h1 hD_nn
              _ = L_rhs * η * dist φ.1 ψ.1 := by ring
        _ ≤ (1 / 2 : ℝ) * dist φ.1 ψ.1 :=
            mul_le_mul_of_nonneg_right hη_bound hD_nn
    have hcomp2 : |∫ s in R₁..x.1, (rhsFn φ.1 s - rhsFn ψ.1 s)| ≤
        (1 / 2 : ℝ) * dist φ.1 ψ.1 := by
      have hcont_sub := (hrhsFn_cont φ.1 φ.2).sub (hrhsFn_cont ψ.1 ψ.2)
      calc |∫ s in R₁..x.1, (rhsFn φ.1 s - rhsFn ψ.1 s)|
          ≤ (L_rhs * dist φ.1 ψ.1) * (x.1 - R₁) :=
            integral_abs_le_const_Icc' hx_ge (hcont_sub.intervalIntegrable R₁ x.1)
              fun s _ ↦ hrhsFn_lip φ.1 φ.2 ψ.1 ψ.2 s
        _ ≤ L_rhs * η * dist φ.1 ψ.1 := by
            have h1 : x.1 - R₁ ≤ η := by linarith
            calc (L_rhs * dist φ.1 ψ.1) * (x.1 - R₁)
                ≤ (L_rhs * dist φ.1 ψ.1) * η :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg hLrhs_nn hD_nn)
              _ = L_rhs * η * dist φ.1 ψ.1 := by ring
        _ ≤ (1 / 2 : ℝ) * dist φ.1 ψ.1 :=
            mul_le_mul_of_nonneg_right hη_bound hD_nn
    have hint1_sub : (∫ s in R₁..x.1, (extendIccProd hR_le φ.1 s).2) -
        (∫ s in R₁..x.1, (extendIccProd hR_le ψ.1 s).2) =
        ∫ s in R₁..x.1, ((extendIccProd hR_le φ.1 s).2 - (extendIccProd hR_le ψ.1 s).2) :=
      (intervalIntegral.integral_sub
        ((continuous_snd.comp (continuous_extendIccProd hR_le φ.1)).intervalIntegrable R₁ x.1)
        ((continuous_snd.comp (continuous_extendIccProd hR_le ψ.1)).intervalIntegrable R₁ x.1)).symm
    have hint2_sub : (∫ s in R₁..x.1, rhsFn φ.1 s) - (∫ s in R₁..x.1, rhsFn ψ.1 s) =
        ∫ s in R₁..x.1, (rhsFn φ.1 s - rhsFn ψ.1 s) :=
      (intervalIntegral.integral_sub
        ((hrhsFn_cont φ.1 φ.2).intervalIntegrable R₁ x.1)
        ((hrhsFn_cont ψ.1 ψ.2).intervalIntegrable R₁ x.1)).symm
    rw [hint1_sub, hint2_sub]
    exact ⟨hcomp1, hcomp2⟩
  let x₀ : S := ⟨φ₀, Metric.mem_closedBall_self hδ₀_pos.le⟩
  obtain ⟨φ_star, hφ_fix, _⟩ := hT_contr.exists_fixedPoint x₀ (edist_ne_top x₀ (T_op x₀))
  let w : ℝ → ℝ := fun t ↦ v₁ + ∫ s in R₁..t, (extendIccProd hR_le φ_star.1 s).2
  let q : ℝ → ℝ := fun t ↦ p₁ + ∫ s in R₁..t, rhsFn φ_star.1 s
  have hw_eq_φ : ∀ t ∈ Set.Icc R₁ (R₁ + η), w t = (extendIccProd hR_le φ_star.1 t).1 := by
    intro t ht
    have hfix := congrArg (fun ψ : S ↦ (ψ.1 ⟨t, ht⟩).1) hφ_fix
    dsimp only [T_op, ContinuousMap.coe_mk] at hfix
    rw [extendIccProd_eq_of_mem hR_le φ_star.1 ht]
    exact hfix
  have hq_eq_φ : ∀ t ∈ Set.Icc R₁ (R₁ + η), q t = (extendIccProd hR_le φ_star.1 t).2 := by
    intro t ht
    have hfix := congrArg (fun ψ : S ↦ (ψ.1 ⟨t, ht⟩).2) hφ_fix
    dsimp only [T_op, ContinuousMap.coe_mk] at hfix
    rw [extendIccProd_eq_of_mem hR_le φ_star.1 ht]
    exact hfix
  refine ⟨η, hη_pos, w, q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [w]
  · simp [q]
  · exact (continuous_const.add (intervalIntegral.continuous_primitive
      (fun u v ↦ (continuous_snd.comp (continuous_extendIccProd hR_le φ_star.1)).intervalIntegrable
        u v) R₁)).continuousOn
  · exact (continuous_const.add (intervalIntegral.continuous_primitive
      (fun u v ↦ (hrhsFn_cont φ_star.1 φ_star.2).intervalIntegrable u v) R₁)).continuousOn
  · intro t ht
    rw [hw_eq_φ t ht, hq_eq_φ t ht]
    obtain ⟨hv_lo, _, _, _, _, hq_ne⟩ := hS_bounds φ_star.1 φ_star.2 t
    exact ⟨lt_of_lt_of_le (half_pos hv₁) hv_lo, hq_ne⟩
  · intro t ht
    have hcont2 := continuous_snd.comp (continuous_extendIccProd hR_le φ_star.1)
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hcont2.intervalIntegrable R₁ t)
      (hcont2.stronglyMeasurableAtFilter _ _) hcont2.continuousAt
    exact ((hasDerivAt_const t v₁).add hd).congr_deriv (by simp [q, hq_eq_φ t ht])
  · intro t ht
    have hcont_rhs := hrhsFn_cont φ_star.1 φ_star.2
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hcont_rhs.intervalIntegrable R₁ t)
      (hcont_rhs.stronglyMeasurableAtFilter _ _) hcont_rhs.continuousAt
    have hd' := (hasDerivAt_const t p₁).add hd
    refine hd'.congr_deriv ?_
    dsimp only [rhsFn]
    rw [min_eq_left ht.2, max_eq_right ht.1, ← hw_eq_φ t ht, ← hq_eq_φ t ht]
    ring

/-- Local $C^2$ continuation of a radial profile ODE solution past $R_1 > 0$ whenever $v$ and
$v'$ remain uniformly bounded away from $0$ and $\infty$ on $[R_1 / 2, R_1)$. -/
theorem extend_radialProfileODESolution_at_endpoint {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β a R₁ : ℝ} (hR₁ : 0 < R₁) {v : ℝ → ℝ}
    (hv : IsRadialProfileODESolution n k α β a R₁ v)
    {m_v M_v m_p M_p : ℝ} (hmv : 0 < m_v) (hmp : 0 < m_p)
    (hbounds : ∀ r ∈ Set.Ico (R₁ / 2) R₁,
      m_v ≤ v r ∧ v r ≤ M_v ∧ m_p ≤ |deriv v r| ∧ |deriv v r| ≤ M_p) :
    ∃ η : ℝ, 0 < η ∧ ∃ v_ext : ℝ → ℝ,
      IsRadialProfileODESolution n k α β a (R₁ + η) v_ext ∧
      ∀ r ∈ Set.Ico 0 R₁, v_ext r = v r := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk1 hkn
  have hhalf_pos : 0 < R₁ / 2 := half_pos hR₁
  have hhalf_lt : R₁ / 2 < R₁ := half_lt_self hR₁
  obtain ⟨_, hv_cont, hv_cd2, hv0, hdv0, hv_pos, hv_ode⟩ :=
    (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv
  have hMp_nn : 0 ≤ M_p := (abs_nonneg _).trans (hbounds (R₁ / 2) ⟨le_rfl, hhalf_lt⟩).2.2.2
  have hMv_nn : 0 ≤ M_v := (le_of_lt hmv).trans
    ((hbounds (R₁ / 2) ⟨le_rfl, hhalf_lt⟩).1.trans (hbounds (R₁ / 2) ⟨le_rfl, hhalf_lt⟩).2.1)
  have hdv_cd1 : ContDiffOn ℝ 1 (deriv v) (Set.Ioo 0 R₁) := fun r hr ↦ by
    have hv_at : ContDiffAt ℝ 2 v r := hv_cd2.contDiffAt (Ioo_mem_nhds hr.1 hr.2)
    have hf1 : ContDiffAt ℝ 1 (fderiv ℝ v) r := hv_at.fderiv_right (m := 1) (by norm_num)
    exact (hf1.clm_apply contDiffAt_const).contDiffWithinAt
  have hdv_deriv_and_bd : ∀ r ∈ Set.Ioo (R₁ / 2) R₁,
      HasDerivAt (deriv v) (deriv (deriv v) r) r ∧
      |deriv (deriv v) r| ≤
        (((n - k : ℕ) : ℝ) / ((k : ℝ) * (R₁ / 2))) * M_p +
          R₁ ^ (k - 1) * (|α| * M_v + |β| * R₁ * M_p) /
            ((k : ℝ) * hessianRadialConst n k * m_p ^ (k - 1)) := by
    intro r hr
    have hr_0R₁ : r ∈ Set.Ioo 0 R₁ := ⟨lt_trans hhalf_pos hr.1, hr.2⟩
    have hv_at : ContDiffAt ℝ 2 v r := hv_cd2.contDiffAt (Ioo_mem_nhds hr_0R₁.1 hr_0R₁.2)
    have hdv_at : ContDiffAt ℝ 1 (deriv v) r :=
      (hdv_cd1.contDiffAt (Ioo_mem_nhds hr_0R₁.1 hr_0R₁.2))
    have hd2 : HasDerivAt (deriv v) (deriv (deriv v) r) r :=
      (hdv_at.differentiableAt (by norm_num)).hasDerivAt
    obtain ⟨hv_lo, hv_hi, hp_lo, hp_hi⟩ := hbounds r ⟨hr.1.le, hr.2⟩
    have hdv_ne : deriv v r ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hp_lo; linarith
    have heq_rhs := second_deriv_eq_rhs hk1 hkn hr_0R₁.1 hv_at hdv_ne (hv_ode r hr_0R₁)
    have hv_abs : |v r| ≤ M_v := by
      rw [abs_of_pos (lt_of_lt_of_le hmv hv_lo)]; exact hv_hi
    refine ⟨hd2, ?_⟩
    rw [heq_rhs]
    exact radialSecondDerivRHS_abs_le hk1 hkn hhalf_pos hr.1.le hr.2.le hmp hv_abs hp_lo hp_hi
  set B₂ : ℝ := (((n - k : ℕ) : ℝ) / ((k : ℝ) * (R₁ / 2))) * M_p +
    R₁ ^ (k - 1) * (|α| * M_v + |β| * R₁ * M_p) /
      ((k : ℝ) * hessianRadialConst n k * m_p ^ (k - 1))
  have hB₂_nn : 0 ≤ B₂ := by positivity
  obtain ⟨v₁, hv₁_lim⟩ := exists_tendsto_nhdsLT_of_deriv_bounded hhalf_lt hMp_nn
    (hv_cont.mono fun r hr ↦ ⟨le_trans hhalf_pos.le hr.1, hr.2⟩)
    fun r hr ↦ by
      have hr_0R₁ : r ∈ Set.Ioo 0 R₁ := ⟨lt_trans hhalf_pos hr.1, hr.2⟩
      have hv_at : ContDiffAt ℝ 2 v r := hv_cd2.contDiffAt (Ioo_mem_nhds hr_0R₁.1 hr_0R₁.2)
      exact ⟨(hv_at.differentiableAt (by norm_num)).hasDerivAt,
        (hbounds r ⟨hr.1.le, hr.2⟩).2.2.2⟩
  obtain ⟨p₁, hp₁_lim⟩ := exists_tendsto_nhdsLT_of_deriv_bounded hhalf_lt hB₂_nn
    (hdv_cd1.continuousOn.mono fun r hr ↦ ⟨lt_of_lt_of_le hhalf_pos hr.1, hr.2⟩)
    hdv_deriv_and_bd
  have hv₁_pos : 0 < v₁ := by
    have h_ev : ∀ᶠ r in 𝓝[<] R₁, m_v ≤ v r := by
      filter_upwards [Ioo_mem_nhdsLT hhalf_lt] with r hr
      exact (hbounds r ⟨hr.1.le, hr.2⟩).1
    exact lt_of_lt_of_le hmv (ge_of_tendsto hv₁_lim h_ev)
  have hp₁_ne : p₁ ≠ 0 := by
    have h_ev : ∀ᶠ r in 𝓝[<] R₁, m_p ≤ |deriv v r| := by
      filter_upwards [Ioo_mem_nhdsLT hhalf_lt] with r hr
      exact (hbounds r ⟨hr.1.le, hr.2⟩).2.2.1
    have hmp_le : m_p ≤ |p₁| := ge_of_tendsto hp₁_lim.abs h_ev
    intro h0; rw [h0, abs_zero] at hmp_le; linarith
  obtain ⟨η, hη_pos, w, q, hwR₁, hqR₁, hw_cont, hq_cont, hwq_good, hw_deriv, hq_deriv⟩ :=
    picard_extend_after_endpoint hk1 hkn hR₁ hv₁_pos hp₁_ne
  let v_ext : ℝ → ℝ := fun t ↦ if t < R₁ then v t else w t
  let p_ext : ℝ → ℝ := fun t ↦ if t < R₁ then deriv v t else q t
  let pp_ext : ℝ → ℝ := fun t ↦
    if t < R₁ then deriv (deriv v) t else radialSecondDerivRHS n k α β t (w t) (q t)
  have hv_ext_lt : ∀ t < R₁, v_ext t = v t := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hv_ext_ge : ∀ t ≥ R₁, v_ext t = w t :=
    fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge ht)
  have hp_ext_lt : ∀ t < R₁, p_ext t = deriv v t :=
    fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hp_ext_ge : ∀ t ≥ R₁, p_ext t = q t :=
    fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge ht)
  have hv_ext_deriv : ∀ r ∈ Set.Ioo 0 (R₁ + η), HasDerivAt v_ext (p_ext r) r := by
    intro r hr
    rcases lt_trichotomy r R₁ with hr_lt | rfl | hr_gt
    · rw [hp_ext_lt r hr_lt]
      have hv_at : ContDiffAt ℝ 2 v r := hv_cd2.contDiffAt (Ioo_mem_nhds hr.1 hr_lt)
      exact ((hv_at.differentiableAt (by norm_num)).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hr_lt] with t ht
            exact ite_eq_left_iff.mpr fun h ↦ absurd ht h)
    · rw [hp_ext_ge r le_rfl, hqR₁]
      have h_left : HasDerivWithinAt v_ext p₁ (Set.Iic r) r := by
        refine (hasDerivWithinAt_Iic_of_tendsto_deriv hhalf_lt
          (hv_cont.mono fun z hz ↦ ⟨le_trans hhalf_pos.le hz.1, hz.2⟩) hv₁_lim
          (fun z hz ↦ ((hv_cd2.contDiffAt
            (Ioo_mem_nhds (lt_trans hhalf_pos hz.1) hz.2)).differentiableAt
            (by norm_num)).hasDerivAt) hp₁_lim).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t ht
          rcases lt_or_eq_of_le (show t ≤ r from ht) with hlt | rfl
          · simp [v_ext, hlt]
          · simp [v_ext, hwR₁]
        · simp [v_ext, hwR₁]
      have h_right : HasDerivWithinAt v_ext p₁ (Set.Ici r) r := by
        have hw_at := hw_deriv r ⟨le_rfl, le_add_of_nonneg_right hη_pos.le⟩
        rw [hqR₁] at hw_at
        refine hw_at.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (show r ≤ t from ht))
        · simp [v_ext]
      have h_both := h_left.union h_right
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h_both
    · rw [hp_ext_ge r hr_gt.le]
      exact (hw_deriv r ⟨hr_gt.le, hr.2.le⟩).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hr_gt] with t ht
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (show R₁ < t from ht).le))
  have hpp_lim_left : Tendsto (deriv (deriv v)) (𝓝[<] R₁)
      (𝓝 (radialSecondDerivRHS n k α β R₁ v₁ p₁)) := by
    have h_ev : deriv (deriv v) =ᶠ[𝓝[<] R₁]
        fun t ↦ radialSecondDerivRHS n k α β t (v t) (deriv v t) := by
      filter_upwards [Ioo_mem_nhdsLT hhalf_lt] with t ht
      have ht_0R₁ : t ∈ Set.Ioo 0 R₁ := ⟨lt_trans hhalf_pos ht.1, ht.2⟩
      have hv_at : ContDiffAt ℝ 2 v t := hv_cd2.contDiffAt (Ioo_mem_nhds ht_0R₁.1 ht_0R₁.2)
      have hp_lo := (hbounds t ⟨ht.1.le, ht.2⟩).2.2.1
      have hdv_ne : deriv v t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hp_lo; linarith
      exact second_deriv_eq_rhs hk1 hkn ht_0R₁.1 hv_at hdv_ne (hv_ode t ht_0R₁)
    refine Tendsto.congr' h_ev.symm ?_
    have ht_id : Tendsto (fun t : ℝ ↦ t) (𝓝[<] R₁) (𝓝 R₁) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    dsimp only [radialSecondDerivRHS]
    exact (((tendsto_const_nhds.div (tendsto_const_nhds.mul ht_id)
        (mul_ne_zero hk_pos.ne' hR₁.ne')).neg.mul hp₁_lim).sub
      (((ht_id.pow (k - 1)).mul
        ((tendsto_const_nhds.mul hv₁_lim).add
          ((tendsto_const_nhds.mul ht_id).mul hp₁_lim))).div
        (tendsto_const_nhds.mul (hp₁_lim.pow (k - 1)))
        (mul_ne_zero (mul_ne_zero hk_pos.ne' hc_pos.ne') (pow_ne_zero (k - 1) hp₁_ne))))
  have hp_ext_deriv : ∀ r ∈ Set.Ioo 0 (R₁ + η), HasDerivAt p_ext (pp_ext r) r := by
    intro r hr
    rcases lt_trichotomy r R₁ with hr_lt | rfl | hr_gt
    · have hpp_eq : pp_ext r = deriv (deriv v) r := ite_eq_left_iff.mpr fun h ↦ absurd hr_lt h
      rw [hpp_eq]
      have hdv_at : ContDiffAt ℝ 1 (deriv v) r :=
        hdv_cd1.contDiffAt (Ioo_mem_nhds hr.1 hr_lt)
      exact ((hdv_at.differentiableAt (by norm_num)).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hr_lt] with t ht
            exact ite_eq_left_iff.mpr fun h ↦ absurd ht h)
    · have hpp_eq : pp_ext r = radialSecondDerivRHS n k α β r v₁ p₁ := by
        simp [pp_ext, hwR₁, hqR₁]
      rw [hpp_eq]
      have h_left :
          HasDerivWithinAt p_ext (radialSecondDerivRHS n k α β r v₁ p₁) (Set.Iic r) r := by
        refine (hasDerivWithinAt_Iic_of_tendsto_deriv hhalf_lt
          (hdv_cd1.continuousOn.mono fun z hz ↦ ⟨lt_of_lt_of_le hhalf_pos hz.1, hz.2⟩) hp₁_lim
          (fun z hz ↦ (hdv_deriv_and_bd z hz).1) hpp_lim_left).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t ht
          rcases lt_or_eq_of_le (show t ≤ r from ht) with hlt | rfl
          · simp [p_ext, hlt]
          · simp [p_ext, hqR₁]
        · simp [p_ext, hqR₁]
      have h_right :
          HasDerivWithinAt p_ext (radialSecondDerivRHS n k α β r v₁ p₁) (Set.Ici r) r := by
        have hq_at := hq_deriv r ⟨le_rfl, le_add_of_nonneg_right hη_pos.le⟩
        rw [hwR₁, hqR₁] at hq_at
        refine hq_at.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (show r ≤ t from ht))
        · simp [p_ext]
      have h_both := h_left.union h_right
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h_both
    · have hpp_eq : pp_ext r = radialSecondDerivRHS n k α β r (w r) (q r) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hr_gt.le)
      rw [hpp_eq]
      exact (hq_deriv r ⟨hr_gt.le, hr.2.le⟩).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hr_gt] with t ht
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (show R₁ < t from ht).le))
  have hpp_cont_right : ContinuousOn (fun t ↦ radialSecondDerivRHS n k α β t (w t) (q t))
      (Set.Icc R₁ (R₁ + η)) := by
    dsimp only [radialSecondDerivRHS]
    refine (((continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun (t : ℝ) (ht : t ∈ Set.Icc R₁ (R₁ + η)) ↦
          mul_ne_zero hk_pos.ne' (lt_of_lt_of_le hR₁ ht.1).ne').neg.mul hq_cont).sub
      (((continuousOn_id.pow (k - 1)).mul
        ((continuousOn_const.mul hw_cont).add
          ((continuousOn_const.mul continuousOn_id).mul hq_cont))).div
        (continuousOn_const.mul (hq_cont.pow (k - 1)))
        fun (t : ℝ) (ht : t ∈ Set.Icc R₁ (R₁ + η)) ↦
          mul_ne_zero (mul_ne_zero hk_pos.ne' hc_pos.ne')
            (pow_ne_zero (k - 1) (hwq_good t ht).2)))
  have hpp_cont : ContinuousOn pp_ext (Set.Ioo 0 (R₁ + η)) := by
    intro r hr
    rcases lt_trichotomy r R₁ with hr_lt | rfl | hr_gt
    · have h_on : ContinuousOn (deriv (deriv v)) (Set.Ioo 0 R₁) :=
        contDiffOn_zero.mp (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hdv_cd1).2.2)
      exact (((h_on r ⟨hr.1, hr_lt⟩).continuousAt (Ioo_mem_nhds hr.1 hr_lt)).congr
        (by filter_upwards [Iio_mem_nhds hr_lt] with t ht
            exact (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm)).continuousWithinAt
    · rw [continuousWithinAt_iff_continuousAt (Ioo_mem_nhds hr.1 hr.2)]
      have h_left : Tendsto pp_ext (𝓝[Set.Iio r] r) (𝓝 (pp_ext r)) := by
        have h_eq : pp_ext r = radialSecondDerivRHS n k α β r v₁ p₁ := by
          simp [pp_ext, hwR₁, hqR₁]
        rw [h_eq]
        exact hpp_lim_left.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (ite_eq_left_iff.mpr fun h ↦ absurd (show t < r from ht) h).symm)
      have h_right : Tendsto pp_ext (𝓝[Set.Ici r] r) (𝓝 (pp_ext r)) := by
        have h_right_lim : Tendsto (fun t ↦ radialSecondDerivRHS n k α β t (w t) (q t))
            (𝓝[Set.Ici r] r) (𝓝 (radialSecondDerivRHS n k α β r (w r) (q r))) :=
          (hpp_cont_right r ⟨le_rfl, le_add_of_nonneg_right hη_pos.le⟩).mono_left
            (nhdsWithin_le_of_mem (Icc_mem_nhdsGE (lt_add_of_pos_right r hη_pos)))
        have h_eq : pp_ext r = radialSecondDerivRHS n k α β r (w r) (q r) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl r)
        rw [h_eq]
        exact h_right_lim.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (show r ≤ t from ht))).symm)
      have h_sup : Tendsto pp_ext (𝓝[Set.Iio r] r ⊔ 𝓝[Set.Ici r] r) (𝓝 (pp_ext r)) :=
        h_left.sup h_right
      rwa [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ] at h_sup
    · exact (((hpp_cont_right r ⟨hr_gt.le, hr.2.le⟩).continuousAt
        (Icc_mem_nhds hr_gt hr.2)).congr
        (by filter_upwards [Ioi_mem_nhds hr_gt] with t ht
            have ht_gt : R₁ < t := ht
            exact (ite_eq_right_iff.mpr
              fun h ↦ absurd h (not_lt_of_ge ht_gt.le)).symm)).continuousWithinAt
  have hp_cd1 : ContDiffOn ℝ 1 p_ext (Set.Ioo 0 (R₁ + η)) :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
      ⟨fun r hr ↦ (hp_ext_deriv r hr).differentiableAt.differentiableWithinAt,
        by simp, contDiffOn_zero.mpr (hpp_cont.congr fun r hr ↦ (hp_ext_deriv r hr).deriv)⟩
  have hv_cd2_ext : ContDiffOn ℝ 2 v_ext (Set.Ioo 0 (R₁ + η)) :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
      ⟨fun r hr ↦ (hv_ext_deriv r hr).differentiableAt.differentiableWithinAt,
        by simp, hp_cd1.congr fun r hr ↦ (hv_ext_deriv r hr).deriv⟩
  refine ⟨η, hη_pos, v_ext, (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mpr ?_,
    fun r hr ↦ hv_ext_lt r hr.2⟩
  refine ⟨by linarith, ?_, hv_cd2_ext, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases lt_or_eq_of_le (show 0 ≤ r from hr.1) with hr_pos | rfl
    · exact ((hv_cd2_ext.continuousOn r ⟨hr_pos, hr.2⟩).continuousAt
        (Ioo_mem_nhds hr_pos hr.2)).continuousWithinAt
    · rw [continuousWithinAt_Ico_iff_Ici (by linarith : (0 : ℝ) < R₁ + η)]
      have hv0_ici : ContinuousWithinAt v (Set.Ici 0) 0 :=
        (continuousWithinAt_Ico_iff_Ici hR₁).mp (hv_cont 0 ⟨le_rfl, hR₁⟩)
      refine hv0_ici.congr_of_eventuallyEq ?_ (ite_eq_left_iff.mpr fun h ↦ absurd hR₁ h)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hR₁)] with t ht
      exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
  · simp [v_ext, hR₁, hv0]
  · have h_eq : v_ext =ᶠ[𝓝 0] v := by
      filter_upwards [Iio_mem_nhds hR₁] with t ht
      exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
    exact hdv0.congr_of_eventuallyEq (h_eq.filter_mono nhdsWithin_le_nhds) (h_eq.eq_of_nhds)
  · intro r hr
    rcases lt_or_ge r R₁ with hr_lt | hr_ge
    · rw [hv_ext_lt r hr_lt]; exact hv_pos r ⟨hr.1, hr_lt⟩
    · rw [hv_ext_ge r hr_ge]; exact (hwq_good r ⟨hr_ge, hr.2.le⟩).1
  · let G_ode : ℝ → ℝ := fun s ↦
      hessianRadialConst n k * (s ^ (n - 1))⁻¹ *
          deriv (fun t ↦ t ^ (n - k) * (deriv v_ext t) ^ k) s +
        α * v_ext s + β * s * deriv v_ext s
    have hG_left : ∀ s ∈ Set.Ioo 0 R₁, G_ode s = 0 := by
      intro s hs
      have h_ev : v_ext =ᶠ[𝓝 s] v := by
        filter_upwards [Iio_mem_nhds hs.2] with t ht
        exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
      have hd_ev : deriv v_ext =ᶠ[𝓝 s] deriv v := h_ev.deriv
      have hd_pow_ev : (fun t ↦ t ^ (n - k) * (deriv v_ext t) ^ k) =ᶠ[𝓝 s]
          (fun t ↦ t ^ (n - k) * (deriv v t) ^ k) := by
        filter_upwards [hd_ev] with t ht; simp [ht]
      dsimp only [G_ode]
      rw [h_ev.eq_of_nhds, hd_ev.eq_of_nhds, hd_pow_ev.deriv_eq]
      exact hv_ode s hs
    have hG_right : ∀ s ∈ Set.Ioo R₁ (R₁ + η), G_ode s = 0 := by
      intro s hs
      have hs_pos : 0 < s := lt_trans hR₁ hs.1
      have hv_at : ContDiffAt ℝ 2 v_ext s := hv_cd2_ext.contDiffAt (Ioo_mem_nhds hs_pos hs.2)
      dsimp only [G_ode]
      rw [radial_kHessian_expanded hk1 hkn hs_pos hv_at]
      have hvs : v_ext s = w s := hv_ext_ge s hs.1.le
      have hdvs : deriv v_ext s = q s := by
        rw [(hv_ext_deriv s ⟨hs_pos, hs.2⟩).deriv]; exact hp_ext_ge s hs.1.le
      have hddvs : deriv (deriv v_ext) s = radialSecondDerivRHS n k α β s (w s) (q s) := by
        have h_eq_p : deriv v_ext =ᶠ[𝓝 s] p_ext := by
          filter_upwards [Ioo_mem_nhds hs_pos hs.2] with t ht
          exact (hv_ext_deriv t ht).deriv
        rw [h_eq_p.deriv_eq, (hp_ext_deriv s ⟨hs_pos, hs.2⟩).deriv]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hs.1.le)
      have hqs_ne : q s ≠ 0 := (hwq_good s ⟨hs.1.le, hs.2.le⟩).2
      have hpow_split : (q s / s) ^ k = (q s / s) ^ (k - 1) * (q s / s) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
      rw [hvs, hdvs, hddvs]
      dsimp only [radialSecondDerivRHS]
      rw [hpow_split, div_pow]
      field_simp [hk_pos.ne', hc_pos.ne', hs_pos.ne', hqs_ne]
      ring
    intro r hr
    rcases lt_trichotomy r R₁ with hr_lt | hr_eq | hr_gt
    · exact hG_left r ⟨hr.1, hr_lt⟩
    · subst hr_eq
      have hdv_ext_cd1 : ContDiffOn ℝ 1 (deriv v_ext) (Set.Ioo 0 (r + η)) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hv_cd2_ext).2.2
      have hpow_cd1 : ContDiffOn ℝ 1 (fun t ↦ t ^ (n - k) * (deriv v_ext t) ^ k)
          (Set.Ioo 0 (r + η)) :=
        (contDiffOn_id.pow (n - k)).mul (hdv_ext_cd1.pow k)
      have hd_pow_cont : ContinuousOn
          (deriv (fun t ↦ t ^ (n - k) * (deriv v_ext t) ^ k)) (Set.Ioo 0 (r + η)) :=
        contDiffOn_zero.mp (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hpow_cd1).2.2)
      have hG_cont : ContinuousOn G_ode (Set.Ioo 0 (r + η)) := by
        dsimp only [G_ode]
        exact (((continuousOn_const.mul ((continuousOn_id.pow (n - 1)).inv₀
          fun (s : ℝ) (hs : s ∈ Set.Ioo 0 (r + η)) ↦
            pow_ne_zero _ hs.1.ne')).mul hd_pow_cont).add
          (continuousOn_const.mul hv_cd2_ext.continuousOn)).add
          ((continuousOn_const.mul continuousOn_id).mul hdv_ext_cd1.continuousOn)
      have hG_lim : Tendsto G_ode (𝓝[<] r) (𝓝 (G_ode r)) :=
        ((hG_cont r hr).continuousAt (Ioo_mem_nhds hr.1 hr.2)).tendsto.mono_left
          nhdsWithin_le_nhds
      have hG_ev0 : G_ode =ᶠ[𝓝[<] r] 0 := by
        filter_upwards [Ioo_mem_nhdsLT hr.1] with s hs
        exact hG_left s hs
      exact tendsto_nhds_unique hG_lim (tendsto_const_nhds.congr' hG_ev0.symm)
    · exact hG_right r ⟨hr_gt, hr.2⟩

/-! ### 4. Maximal-Interval Gluing on `[0, \infty)` -/

private lemma restrictRadialProfile {n k : ℕ} {α β a R R' : ℝ} {v : ℝ → ℝ}
    (hv : IsRadialProfileODESolution n k α β a R v) (hR' : 0 < R') (hR'_le : R' ≤ R) :
    IsRadialProfileODESolution n k α β a R' v := by
  obtain ⟨_, hv_cont, hv_cd2, hv0, hdv0, hv_pos, hv_ode⟩ :=
    (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv
  exact (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mpr
    ⟨hR', hv_cont.mono (Set.Ico_subset_Ico_right hR'_le),
      hv_cd2.mono (Set.Ioo_subset_Ioo_right hR'_le), hv0, hdv0,
      fun r hr ↦ hv_pos r ⟨hr.1, hr.2.trans_le hR'_le⟩,
      fun r hr ↦ hv_ode r ⟨hr.1, hr.2.trans_le hR'_le⟩⟩

/-- Maximal-interval continuation on $[0, \infty)$: if a local radial profile ODE solution
exists on $[0, R_{\mathrm{init}})$ ($R_{\mathrm{init}} > 0$), solutions on any finite interval
$[0, R)$ are unique, and every solution on $[0, R)$ ($R > 0$) admits uniform positive lower
and upper bounds on $v$ and $|v'|$ on $[R / 2, R)$, then there exists a global radial
profile solution on $[0, \infty)$. -/
theorem exists_global_radialProfile_of_apriori_bounds {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β a : ℝ}
    (hlocal : ∃ R_init : ℝ, 0 < R_init ∧ ∃ v_init : ℝ → ℝ,
      IsRadialProfileODESolution n k α β a R_init v_init)
    (hunique : ∀ {R : ℝ}, 0 < R → ∀ {v₁ v₂ : ℝ → ℝ},
      IsRadialProfileODESolution n k α β a R v₁ →
      IsRadialProfileODESolution n k α β a R v₂ →
      ∀ r ∈ Set.Ico 0 R, v₁ r = v₂ r)
    (hapriori : ∀ {R : ℝ}, 0 < R → ∀ {v : ℝ → ℝ},
      IsRadialProfileODESolution n k α β a R v →
      ∃ m_v M_v m_p M_p : ℝ, 0 < m_v ∧ 0 < m_p ∧
        ∀ r ∈ Set.Ico (R / 2) R,
          m_v ≤ v r ∧ v r ≤ M_v ∧ m_p ≤ |deriv v r| ∧ |deriv v r| ≤ M_p) :
    ∃ v : ℝ → ℝ, IsGlobalRadialProfileSolution n k α β a v := by
  let Good (R : ℝ) : Prop :=
    0 < R ∧ ∃ v : ℝ → ℝ, IsRadialProfileODESolution n k α β a R v
  have hGood_down : ∀ {R R' : ℝ}, Good R → 0 < R' → R' ≤ R → Good R' := by
    intro R R' hR hR' hR'_le
    obtain ⟨_, v, hv⟩ := hR
    exact ⟨hR', v, restrictRadialProfile hv hR' hR'_le⟩
  obtain ⟨R_init, hR_init, v_init, hv_init⟩ := hlocal
  have hGood_all : ∀ R : ℝ, 0 < R → Good R := by
    by_contra hnot
    push Not at hnot
    obtain ⟨R_bad, hR_bad_pos, hR_bad_not⟩ := hnot
    let S_good : Set ℝ := {R : ℝ | Good R}
    have hS_ne : S_good.Nonempty := ⟨R_init, hR_init, v_init, hv_init⟩
    have hS_bdd : BddAbove S_good := by
      refine ⟨R_bad, fun R hR ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      exact hR_bad_not (hGood_down hR hR_bad_pos hgt.le)
    set R₀ : ℝ := sSup S_good
    have hR₀_pos : 0 < R₀ :=
      lt_of_lt_of_le hR_init (le_csSup hS_bdd (⟨hR_init, v_init, hv_init⟩ : R_init ∈ S_good))
    have hex_above : ∀ r ∈ Set.Ico 0 R₀, ∃ R_r : ℝ, R_r ∈ S_good ∧ r < R_r := fun r hr ↦
      exists_lt_of_lt_csSup hS_ne hr.2
    let v_star : ℝ → ℝ := fun r ↦
      if hr : r ∈ Set.Ico 0 R₀ then
        Classical.choose (Classical.choose_spec (hex_above r hr)).1.2 r
      else v_init r
    have hv_star_agree : ∀ {R₁ : ℝ} {v₁ : ℝ → ℝ},
        IsRadialProfileODESolution n k α β a R₁ v₁ →
        ∀ r ∈ Set.Ico 0 (min R₀ R₁), v_star r = v₁ r := by
      intro R₁ v₁ hv₁ r hr
      have hr0 : r ∈ Set.Ico 0 R₀ := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
      have hr1 : r < R₁ := lt_of_lt_of_le hr.2 (min_le_right _ _)
      dsimp only [v_star]
      split_ifs
      set R_r : ℝ := Classical.choose (hex_above r hr0)
      have hRr_spec := Classical.choose_spec (hex_above r hr0)
      set v_r : ℝ → ℝ := Classical.choose hRr_spec.1.2
      have hvr_sol : IsRadialProfileODESolution n k α β a R_r v_r :=
        Classical.choose_spec hRr_spec.1.2
      set R_min : ℝ := min R_r R₁
      have hRmin_pos : 0 < R_min := lt_of_le_of_lt hr.1 (lt_min hRr_spec.2 hr1)
      exact hunique hRmin_pos (restrictRadialProfile hvr_sol hRmin_pos (min_le_left _ _))
        (restrictRadialProfile hv₁ hRmin_pos (min_le_right _ _)) r ⟨hr.1, lt_min hRr_spec.2 hr1⟩
    have hv_star_sol : IsRadialProfileODESolution n k α β a R₀ v_star := by
      refine (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mpr
        ⟨hR₀_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr
        obtain ⟨R₁, hR₁_mem, hr_lt1⟩ := hex_above r hr
        obtain ⟨hR₁_pos, v₁, hv₁⟩ := hR₁_mem
        obtain ⟨_, hv₁_cont, _, _, _, _, _⟩ :=
          (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv₁
        set R' : ℝ := min R₀ R₁
        have hr_lt' : r < R' := lt_min hr.2 hr_lt1
        have h_cont1 : ContinuousWithinAt v₁ (Set.Ico 0 R') r :=
          (hv₁_cont r ⟨hr.1, lt_of_lt_of_le hr_lt' (min_le_right _ _)⟩).mono
            (Set.Ico_subset_Ico_right (min_le_right _ _))
        have h_cont_star : ContinuousWithinAt v_star (Set.Ico 0 R') r :=
          h_cont1.congr_of_eventuallyEq
            (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hv_star_agree hv₁ t ht)
            (hv_star_agree hv₁ r ⟨hr.1, hr_lt'⟩)
        have h_nhds : 𝓝[Set.Ico 0 R₀] r ≤ 𝓝[Set.Ico 0 R'] r := by
          have hsub : Set.Ico 0 R₀ ∩ Set.Iio R' ⊆ Set.Ico 0 R' :=
            fun t ht ↦ ⟨ht.1.1, ht.2⟩
          have h_eq_nhds : 𝓝[Set.Ico 0 R₀ ∩ Set.Iio R'] r = 𝓝[Set.Ico 0 R₀] r :=
            nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iio_mem_nhds hr_lt'))
          rw [← h_eq_nhds]
          exact nhdsWithin_mono r hsub
        exact h_cont_star.mono_left h_nhds
      · intro r hr
        obtain ⟨R₁, hR₁_mem, hr_lt1⟩ := hex_above r ⟨hr.1.le, hr.2⟩
        obtain ⟨hR₁_pos, v₁, hv₁⟩ := hR₁_mem
        obtain ⟨_, _, hv₁_cd2, _, _, _, _⟩ :=
          (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv₁
        set R' : ℝ := min R₀ R₁
        have hr_lt' : r < R' := lt_min hr.2 hr_lt1
        have h_ev : v_star =ᶠ[𝓝 r] v₁ := by
          filter_upwards [Ioo_mem_nhds hr.1 hr_lt'] with t ht
          exact hv_star_agree hv₁ t ⟨ht.1.le, ht.2⟩
        exact ((hv₁_cd2.contDiffAt (Ioo_mem_nhds hr.1
          (lt_of_lt_of_le hr_lt' (min_le_right _ _)))).congr_of_eventuallyEq h_ev).contDiffWithinAt
      · exact hv_star_agree hv_init 0 ⟨le_rfl, lt_min hR₀_pos hR_init⟩ |>.trans
          ((isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv_init).2.2.2.1
      · have h_ev : v_star =ᶠ[𝓝 0] v_init := by
          filter_upwards [Iio_mem_nhds (lt_min hR₀_pos hR_init)] with t ht
          by_cases ht0 : 0 ≤ t
          · exact hv_star_agree hv_init t ⟨ht0, ht⟩
          · dsimp only [v_star]; exact dite_eq_right_iff.mpr fun h ↦ absurd h.1 ht0
        have hdv_init := ((isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv_init).2.2.2.2.1
        exact hdv_init.congr_of_eventuallyEq
          (h_ev.filter_mono nhdsWithin_le_nhds) (h_ev.eq_of_nhds)
      · intro r hr
        obtain ⟨R₁, hR₁_mem, hr_lt1⟩ := hex_above r hr
        obtain ⟨hR₁_pos, v₁, hv₁⟩ := hR₁_mem
        set R' : ℝ := min R₀ R₁
        have hr_lt' : r < R' := lt_min hr.2 hr_lt1
        rw [hv_star_agree hv₁ r ⟨hr.1, hr_lt'⟩]
        exact ((isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv₁).2.2.2.2.2.1 r
          ⟨hr.1, lt_of_lt_of_le hr_lt' (min_le_right _ _)⟩
      · intro r hr
        obtain ⟨R₁, hR₁_mem, hr_lt1⟩ := hex_above r ⟨hr.1.le, hr.2⟩
        obtain ⟨hR₁_pos, v₁, hv₁⟩ := hR₁_mem
        set R' : ℝ := min R₀ R₁
        have hr_lt' : r < R' := lt_min hr.2 hr_lt1
        have h_ev : v_star =ᶠ[𝓝 r] v₁ := by
          filter_upwards [Ioo_mem_nhds hr.1 hr_lt'] with t ht
          exact hv_star_agree hv₁ t ⟨ht.1.le, ht.2⟩
        have hd_ev : deriv v_star =ᶠ[𝓝 r] deriv v₁ := h_ev.deriv
        have hd_pow_ev : (fun s ↦ s ^ (n - k) * (deriv v_star s) ^ k) =ᶠ[𝓝 r]
            (fun s ↦ s ^ (n - k) * (deriv v₁ s) ^ k) := by
          filter_upwards [hd_ev] with s hs; simp [hs]
        rw [h_ev.eq_of_nhds, hd_ev.eq_of_nhds, hd_pow_ev.deriv_eq]
        exact ((isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp hv₁).2.2.2.2.2.2 r
          ⟨hr.1, lt_of_lt_of_le hr_lt' (min_le_right _ _)⟩
    obtain ⟨m_v, M_v, m_p, M_p, hmv, hmp, hbounds⟩ := hapriori hR₀_pos hv_star_sol
    obtain ⟨η, hη_pos, v_ext, hv_ext_sol, _⟩ :=
      extend_radialProfileODESolution_at_endpoint hk1 hkn hR₀_pos hv_star_sol hmv hmp hbounds
    have h_ext_mem : R₀ + η ∈ S_good := ⟨by linarith, v_ext, hv_ext_sol⟩
    linarith [le_csSup hS_bdd h_ext_mem]
  let v_seq (m : ℕ) : ℝ → ℝ := Classical.choose (hGood_all ((m : ℝ) + 1) (by positivity)).2
  have hv_seq_sol : ∀ m : ℕ, IsRadialProfileODESolution n k α β a ((m : ℝ) + 1) (v_seq m) :=
    fun m ↦ Classical.choose_spec (hGood_all ((m : ℝ) + 1) (by positivity)).2
  let v_glob : ℝ → ℝ := fun r ↦ if 0 ≤ r then v_seq ⌊r⌋₊ r else v_seq 0 r
  have hv_glob_agree : ∀ (M : ℕ) (r : ℝ), r ∈ Set.Ico 0 ((M : ℝ) + 1) →
      v_glob r = v_seq M r := by
    intro M r hr
    dsimp only [v_glob]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hr.1 h]
    have hr_lt_fl : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
    set R_min : ℝ := min ((⌊r⌋₊ : ℝ) + 1) ((M : ℝ) + 1)
    have hRmin_pos : 0 < R_min := lt_of_le_of_lt hr.1 (lt_min hr_lt_fl hr.2)
    exact hunique hRmin_pos (restrictRadialProfile (hv_seq_sol ⌊r⌋₊) hRmin_pos (min_le_left _ _))
      (restrictRadialProfile (hv_seq_sol M) hRmin_pos (min_le_right _ _)) r
      ⟨hr.1, lt_min hr_lt_fl hr.2⟩
  refine ⟨v_glob, (isGlobalRadialProfileSolution_iff _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    set M : ℕ := ⌊r⌋₊ + 1
    have hr_lt_M : r < (M : ℝ) + 1 := by
      have : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
      push_cast [M]; linarith
    obtain ⟨_, hM_cont, _, _, _, _, _⟩ :=
      (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp (hv_seq_sol M)
    have h_cont_M : ContinuousWithinAt (v_seq M) (Set.Ico 0 ((M : ℝ) + 1)) r :=
      hM_cont r ⟨hr, hr_lt_M⟩
    have h_cont_g : ContinuousWithinAt v_glob (Set.Ico 0 ((M : ℝ) + 1)) r :=
      h_cont_M.congr_of_eventuallyEq
        (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hv_glob_agree M t ht)
        (hv_glob_agree M r ⟨hr, hr_lt_M⟩)
    have h_nhds : 𝓝[Set.Ici 0] r ≤ 𝓝[Set.Ico 0 ((M : ℝ) + 1)] r := by
      have hsub : Set.Ici 0 ∩ Set.Iio ((M : ℝ) + 1) ⊆ Set.Ico 0 ((M : ℝ) + 1) :=
        fun t ht ↦ ⟨ht.1, ht.2⟩
      have h_eq_nhds : 𝓝[Set.Ici 0 ∩ Set.Iio ((M : ℝ) + 1)] r = 𝓝[Set.Ici 0] r :=
        nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iio_mem_nhds hr_lt_M))
      rw [← h_eq_nhds]
      exact nhdsWithin_mono r hsub
    exact h_cont_g.mono_left h_nhds
  · intro r hr
    set M : ℕ := ⌊r⌋₊ + 1
    have hr_lt_M : r < (M : ℝ) + 1 := by
      have : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
      push_cast [M]; linarith
    obtain ⟨_, _, hM_cd2, _, _, _, _⟩ :=
      (isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp (hv_seq_sol M)
    have h_ev : v_glob =ᶠ[𝓝 r] v_seq M := by
      filter_upwards [Ioo_mem_nhds hr hr_lt_M] with t ht
      exact hv_glob_agree M t ⟨ht.1.le, ht.2⟩
    exact ((hM_cd2.contDiffAt (Ioo_mem_nhds hr hr_lt_M)).congr_of_eventuallyEq
      h_ev).contDiffWithinAt
  · exact (hv_glob_agree 0 0 ⟨le_rfl, by norm_num⟩).trans
      ((isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp (hv_seq_sol 0)).2.2.2.1
  · have h_ev : v_glob =ᶠ[𝓝 0] v_seq 0 := by
      filter_upwards [Iio_mem_nhds zero_lt_one] with t ht
      by_cases ht0 : 0 ≤ t
      · exact hv_glob_agree 0 t ⟨ht0, by linarith [show t < 1 from ht]⟩
      · dsimp only [v_glob]; exact ite_eq_right_iff.mpr fun h ↦ absurd h ht0
    have hdv_seq0 := ((isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp (hv_seq_sol 0)).2.2.2.2.1
    exact hdv_seq0.congr_of_eventuallyEq
      (h_ev.filter_mono nhdsWithin_le_nhds) (h_ev.eq_of_nhds)
  · intro r hr
    set M : ℕ := ⌊r⌋₊ + 1
    have hr_lt_M : r < (M : ℝ) + 1 := by
      have : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
      push_cast [M]; linarith
    rw [hv_glob_agree M r ⟨hr, hr_lt_M⟩]
    exact ((isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp (hv_seq_sol M)).2.2.2.2.2.1 r
      ⟨hr, hr_lt_M⟩
  · intro r hr
    set M : ℕ := ⌊r⌋₊ + 1
    have hr_lt_M : r < (M : ℝ) + 1 := by
      have : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
      push_cast [M]; linarith
    have h_ev : v_glob =ᶠ[𝓝 r] v_seq M := by
      filter_upwards [Ioo_mem_nhds hr hr_lt_M] with t ht
      exact hv_glob_agree M t ⟨ht.1.le, ht.2⟩
    have hd_ev : deriv v_glob =ᶠ[𝓝 r] deriv (v_seq M) := h_ev.deriv
    have hd_pow_ev : (fun s ↦ s ^ (n - k) * (deriv v_glob s) ^ k) =ᶠ[𝓝 r]
        (fun s ↦ s ^ (n - k) * (deriv (v_seq M) s) ^ k) := by
      filter_upwards [hd_ev] with s hs; simp [hs]
    rw [h_ev.eq_of_nhds, hd_ev.eq_of_nhds, hd_pow_ev.deriv_eq]
    exact ((isRadialProfileODESolution_iff _ _ _ _ _ _ _).mp (hv_seq_sol M)).2.2.2.2.2.2 r
      ⟨hr, hr_lt_M⟩

end Papers.arxiv_2305_19364
end
