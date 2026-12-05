module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188, https://arxiv.org/abs/2303.16188v7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Deterministic Nonnegative Sequence Convergence Lemmas

This module formalizes the deterministic nonnegative sequence convergence lemmas from Appendix B
and Appendix D of Chengchang Liu, Cheng Chen, and Luo Luo, *Symmetric Rank-$k$ Methods*,
`arXiv:2303.16188`.

## Main declarations

- **Deterministic coupled linear convergence**:
  - `Papers.arxiv_2303_16188.coupled_linear_convergence`: simultaneous upper bounds on a
    condition-ratio sequence $\tilde{\eta}_t \ge 1$ and a nonnegative residual sequence
    $\lambda_t \ge 0$ satisfying a linear-cubic step recurrence and multiplicative drift bound.
  - `Papers.arxiv_2303_16188.eta_le_exp_sum_of_coupled_linear`,
    `Papers.arxiv_2303_16188.exp_sum_le_three_halves_of_coupled_linear`,
    `Papers.arxiv_2303_16188.eta_le_three_halves_of_coupled_linear`,
    `Papers.arxiv_2303_16188.lam_le_geometric_of_coupled_linear`: individual projections of the
    coupled linear convergence conclusions.
- **Two-stage superlinear telescoping and transition threshold**:
  - `Papers.arxiv_2303_16188.le_pow_choose_two_of_ratio_bound`: telescoping bound
    $\lambda_{t_0 + t} \le q^{t(t-1)/2} (1/2)^t r_{\mathrm{lin}}^{t_0} \lambda_0$ from a linear
    rate $\lambda_t \le r_{\mathrm{lin}}^t \lambda_0$ and ratio decay
    $\lambda_{t+1} \le C q^t \lambda_t$ once $C q^{t_0} \le 1 / 2$.
  - `Papers.arxiv_2303_16188.exists_threshold_mul_pow_le_half`: explicit transition index
    $t_0 \in \mathbb{N}$ with $C q^{t_0} \le 1 / 2$ and
    $t_0 \le \max(0, \ln(2 C) / (1 - q)) + 1$ for $0 < q < 1$ and $0 < C$.

## Source correspondence

- Appendix B (`main.tex`, lines 1505–1555):
  - Lemma B.2 (`\label{lm:linear}`, lines 1505–1555):
    `Papers.arxiv_2303_16188.coupled_linear_convergence`,
    `Papers.arxiv_2303_16188.eta_le_exp_sum_of_coupled_linear`,
    `Papers.arxiv_2303_16188.exp_sum_le_three_halves_of_coupled_linear`,
    `Papers.arxiv_2303_16188.eta_le_three_halves_of_coupled_linear`,
    `Papers.arxiv_2303_16188.lam_le_geometric_of_coupled_linear`.
- Appendix D (`proof.tex`, lines 175–206):
  - Two-stage telescoping steps in the proof of Theorem 4.3:
    `Papers.arxiv_2303_16188.le_pow_choose_two_of_ratio_bound`,
    `Papers.arxiv_2303_16188.exists_threshold_mul_pow_le_half`.
-/

public section

namespace Papers.arxiv_2303_16188

/-! ### Geometric series and logarithmic helpers -/

private lemma sum_one_sub_inv_pow_le {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 - 1 / β) ^ i ≤ β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hq_nonneg : 0 ≤ 1 - 1 / β := by
    have hdiv : 1 / β ≤ 1 := div_le_one_of_le₀ hβ.le hβ0.le
    linarith
  have hq_lt_one : 1 - 1 / β < 1 := by
    have hpos : 0 < 1 / β := one_div_pos.mpr hβ0
    linarith
  have hsum := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq_nonneg hq_lt_one
  rw [Nat.Ico_zero_eq_range, pow_zero] at hsum
  have hrhs : (1 : ℝ) / (1 - (1 - 1 / β)) = β := by
    field_simp [hβ0.ne']
    ring
  linarith

private lemma log_three_halves_le_half : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hexp := Real.add_one_le_exp (1 / 2 : ℝ)
  linarith

private lemma sq_one_add_mul_le_exp {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (1 + a * x) ^ 2 ≤ Real.exp (2 * a * x) := by
  have hbase : 1 + a * x ≤ Real.exp (a * x) := by
    linarith [Real.add_one_le_exp (a * x)]
  calc
    (1 + a * x) ^ 2 ≤ (Real.exp (a * x)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbase 2
    _ = Real.exp (2 * a * x) := by
      rw [← Real.exp_nat_mul]
      ring_nf

/-! ### Coupled deterministic linear convergence -/

section CoupledLinear

/-- Deterministic linear convergence and bounded condition ratio for coupled nonnegative scalar
sequences `lam` and `η_tilde` with `1 ≤ η_tilde t`. If `lam` satisfies a linear-cubic recurrence
whenever `m₁ * lam t ≤ 2`, `η_tilde (t + 1) ≤ (1 + m₂ * lam t) ^ 2 * η_tilde t`, and
`max m₁ m₂ * lam 0 ≤ Real.log (3 / 2) / (4 * η_tilde 0)`, then for every `t : ℕ`:
1. `η_tilde t ≤ η_tilde 0 * Real.exp (2 * max m₁ m₂ * ∑ i ∈ Finset.range t, lam i)`,
2. `η_tilde 0 * Real.exp (2 * max m₁ m₂ * ∑ i ∈ Finset.range t, lam i) ≤ 3 * η_tilde 0 / 2`, and
3. `lam t ≤ (1 - 1 / (2 * η_tilde 0)) ^ t * lam 0`. -/
theorem coupled_linear_convergence {lam η_tilde : ℕ → ℝ} {m₁ m₂ : ℝ}
    (hlam_nonneg : ∀ t, 0 ≤ lam t)
    (hη_ge_one : ∀ t, 1 ≤ η_tilde t)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hlam_rec : ∀ t, m₁ * lam t ≤ 2 →
      lam (t + 1) ≤ (1 - 1 / η_tilde t) * lam t + m₁ * lam t ^ 2 / 2 +
        m₁ ^ 2 * lam t ^ 3 / (4 * η_tilde t))
    (hη_rec : ∀ t, η_tilde (t + 1) ≤ (1 + m₂ * lam t) ^ 2 * η_tilde t)
    (hinit : max m₁ m₂ * lam 0 ≤ Real.log (3 / 2) / (4 * η_tilde 0)) :
    ∀ t : ℕ,
      η_tilde t ≤ η_tilde 0 * Real.exp (2 * max m₁ m₂ * ∑ i ∈ Finset.range t, lam i) ∧
      η_tilde 0 * Real.exp (2 * max m₁ m₂ * ∑ i ∈ Finset.range t, lam i) ≤ 3 * η_tilde 0 / 2 ∧
      lam t ≤ (1 - 1 / (2 * η_tilde 0)) ^ t * lam 0 := by
  let m := max m₁ m₂
  have hm_nonneg : 0 ≤ m := le_trans hm₁ (le_max_left m₁ m₂)
  have hη₀_ge : 1 ≤ η_tilde 0 := hη_ge_one 0
  have hη₀_pos : 0 < η_tilde 0 := zero_lt_one.trans_le hη₀_ge
  have h2η₀_gt_one : 1 < 2 * η_tilde 0 := by linarith
  have hq_nonneg : 0 ≤ 1 - 1 / (2 * η_tilde 0) := by
    have hdiv : 1 / (2 * η_tilde 0) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hq_le_one : 1 - 1 / (2 * η_tilde 0) ≤ 1 := by
    have hpos : 0 ≤ 1 / (2 * η_tilde 0) := by positivity
    linarith
  suffices hstrong : ∀ t : ℕ, ∀ k ≤ t,
      η_tilde k ≤ η_tilde 0 * Real.exp (2 * m * ∑ i ∈ Finset.range k, lam i) ∧
      η_tilde 0 * Real.exp (2 * m * ∑ i ∈ Finset.range k, lam i) ≤ 3 * η_tilde 0 / 2 ∧
      lam k ≤ (1 - 1 / (2 * η_tilde 0)) ^ k * lam 0 by
    exact fun t ↦ hstrong t t le_rfl
  intro t
  induction t with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one, pow_zero,
      one_mul, le_refl, true_and, and_true]
    linarith
  | succ t ih =>
    intro k hk
    rcases Nat.of_le_succ hk with hkt | rfl
    · exact ih k hkt
    · obtain ⟨hη_t, hexp_t, hlam_t⟩ := ih t le_rfl
      have hη_t_le : η_tilde t ≤ 3 * η_tilde 0 / 2 := hη_t.trans hexp_t
      have hsum_geom : ∑ i ∈ Finset.range (t + 1), lam i ≤
          lam 0 * ∑ i ∈ Finset.range (t + 1), (1 - 1 / (2 * η_tilde 0)) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hli := (ih i hit).2.2
        linarith [mul_comm ((1 - 1 / (2 * η_tilde 0)) ^ i) (lam 0)]
      have hgeom_le : ∑ i ∈ Finset.range (t + 1), (1 - 1 / (2 * η_tilde 0)) ^ i ≤
          2 * η_tilde 0 := sum_one_sub_inv_pow_le h2η₀_gt_one (t + 1)
      have h2m_sum : 2 * m * ∑ i ∈ Finset.range (t + 1), lam i ≤ Real.log (3 / 2) := by
        have hsum_le : ∑ i ∈ Finset.range (t + 1), lam i ≤ lam 0 * (2 * η_tilde 0) :=
          hsum_geom.trans (mul_le_mul_of_nonneg_left hgeom_le (hlam_nonneg 0))
        have h1 : 2 * m * ∑ i ∈ Finset.range (t + 1), lam i ≤
            2 * m * (lam 0 * (2 * η_tilde 0)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        have h2 : 2 * m * (lam 0 * (2 * η_tilde 0)) = 4 * η_tilde 0 * (m * lam 0) := by ring
        have h3 : 4 * η_tilde 0 * (m * lam 0) ≤ Real.log (3 / 2) := by
          have hinit' : m * lam 0 ≤ Real.log (3 / 2) / (4 * η_tilde 0) := hinit
          exact (le_div_iff₀' (by positivity)).mp hinit'
        linarith
      have hexp_sum_le : Real.exp (2 * m * ∑ i ∈ Finset.range (t + 1), lam i) ≤ 3 / 2 :=
        (Real.le_log_iff_exp_le (by norm_num)).mp h2m_sum
      have hcond2 : η_tilde 0 * Real.exp (2 * m * ∑ i ∈ Finset.range (t + 1), lam i) ≤
          3 * η_tilde 0 / 2 := by
        nlinarith
      have hcond1 : η_tilde (t + 1) ≤
          η_tilde 0 * Real.exp (2 * m * ∑ i ∈ Finset.range (t + 1), lam i) := by
        have hsq_le : (1 + m₂ * lam t) ^ 2 ≤ Real.exp (2 * m * lam t) := by
          calc
            (1 + m₂ * lam t) ^ 2 ≤ Real.exp (2 * m₂ * lam t) :=
              sq_one_add_mul_le_exp hm₂ (hlam_nonneg t)
            _ ≤ Real.exp (2 * m * lam t) := by
              refine Real.exp_le_exp.mpr ?_
              have hm₂_le : m₂ ≤ m := le_max_right m₁ m₂
              exact mul_le_mul_of_nonneg_right (by linarith) (hlam_nonneg t)
        have hη_t_nonneg : 0 ≤ η_tilde t := by linarith [hη_ge_one t]
        calc
          η_tilde (t + 1) ≤ (1 + m₂ * lam t) ^ 2 * η_tilde t := hη_rec t
          _ ≤ Real.exp (2 * m * lam t) * η_tilde t :=
            mul_le_mul_of_nonneg_right hsq_le hη_t_nonneg
          _ ≤ Real.exp (2 * m * lam t) *
              (η_tilde 0 * Real.exp (2 * m * ∑ i ∈ Finset.range t, lam i)) :=
            mul_le_mul_of_nonneg_left hη_t (Real.exp_nonneg _)
          _ = η_tilde 0 * Real.exp (2 * m * ∑ i ∈ Finset.range (t + 1), lam i) := by
            rw [Finset.sum_range_succ, mul_add, Real.exp_add]
            ring
      have hcond3 : lam (t + 1) ≤ (1 - 1 / (2 * η_tilde 0)) ^ (t + 1) * lam 0 := by
        have hpow_le_one : (1 - 1 / (2 * η_tilde 0)) ^ t ≤ 1 := pow_le_one₀ hq_nonneg hq_le_one
        have hlam_t_le_0 : lam t ≤ lam 0 := by
          calc
            lam t ≤ (1 - 1 / (2 * η_tilde 0)) ^ t * lam 0 := hlam_t
            _ ≤ 1 * lam 0 := mul_le_mul_of_nonneg_right hpow_le_one (hlam_nonneg 0)
            _ = lam 0 := one_mul _
        have hm_lam_t : m * lam t ≤ 1 / (8 * η_tilde 0) := by
          calc
            m * lam t ≤ m * lam 0 := mul_le_mul_of_nonneg_left hlam_t_le_0 hm_nonneg
            _ ≤ Real.log (3 / 2) / (4 * η_tilde 0) := hinit
            _ ≤ (1 / 2) / (4 * η_tilde 0) :=
              div_le_div_of_nonneg_right log_three_halves_le_half (by positivity)
            _ = 1 / (8 * η_tilde 0) := by ring
        have hm₁_lam_t : m₁ * lam t ≤ 1 / (8 * η_tilde 0) := by
          calc
            m₁ * lam t ≤ m * lam t :=
              mul_le_mul_of_nonneg_right (le_max_left m₁ m₂) (hlam_nonneg t)
            _ ≤ 1 / (8 * η_tilde 0) := hm_lam_t
        have hm₁_half_le : m₁ * lam t / 2 ≤ 1 / (16 * η_tilde 0) := by
          calc
            m₁ * lam t / 2 ≤ (1 / (8 * η_tilde 0)) / 2 :=
              div_le_div_of_nonneg_right hm₁_lam_t (by positivity)
            _ = 1 / (16 * η_tilde 0) := by ring
        have hm₁_le_two : m₁ * lam t ≤ 2 := by
          have h8 : 1 / (8 * η_tilde 0) ≤ 2 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          linarith
        have hrec := hlam_rec t hm₁_le_two
        have hη_t_pos : 0 < η_tilde t := zero_lt_one.trans_le (hη_ge_one t)
        have hfactor : (1 - 1 / η_tilde t) * lam t + m₁ * lam t ^ 2 / 2 +
            m₁ ^ 2 * lam t ^ 3 / (4 * η_tilde t) =
            (1 + m₁ * lam t / 2) * (1 - (1 - m₁ * lam t / 2) / η_tilde t) * lam t := by
          field_simp [hη_t_pos.ne']
          ring
        have hdiv_ge : (1 - 1 / (16 * η_tilde 0)) / (3 * η_tilde 0 / 2) ≤
            (1 - m₁ * lam t / 2) / η_tilde t := by
          have hnum_nonneg : 0 ≤ 1 - 1 / (16 * η_tilde 0) := by
            have h16 : 1 / (16 * η_tilde 0) ≤ 1 :=
              div_le_one_of_le₀ (by linarith) (by positivity)
            linarith
          have hnum_le : 1 - 1 / (16 * η_tilde 0) ≤ 1 - m₁ * lam t / 2 := by linarith
          calc
            (1 - 1 / (16 * η_tilde 0)) / (3 * η_tilde 0 / 2)
              ≤ (1 - 1 / (16 * η_tilde 0)) / η_tilde t :=
                div_le_div_of_nonneg_left hnum_nonneg hη_t_pos hη_t_le
            _ ≤ (1 - m₁ * lam t / 2) / η_tilde t :=
                div_le_div_of_nonneg_right hnum_le hη_t_pos.le
        have hstep_factor :
            (1 + m₁ * lam t / 2) * (1 - (1 - m₁ * lam t / 2) / η_tilde t) ≤
              1 - 1 / (2 * η_tilde 0) := by
          have h2_nonneg : 0 ≤ 1 - (1 - m₁ * lam t / 2) / η_tilde t := by
            have hle1 : (1 - m₁ * lam t / 2) / η_tilde t ≤ 1 := by
              rw [div_le_one hη_t_pos]
              have hm₁_prod_nonneg : 0 ≤ m₁ * lam t := mul_nonneg hm₁ (hlam_nonneg t)
              linarith [hη_ge_one t]
            linarith
          have hprod : (1 + m₁ * lam t / 2) * (1 - (1 - m₁ * lam t / 2) / η_tilde t) ≤
              (1 + 1 / (16 * η_tilde 0)) *
                (1 - (1 - 1 / (16 * η_tilde 0)) / (3 * η_tilde 0 / 2)) :=
            mul_le_mul (by linarith) (by linarith) h2_nonneg (by positivity)
          have halg : 1 - 1 / (2 * η_tilde 0) -
              (1 + 1 / (16 * η_tilde 0)) *
                (1 - (1 - 1 / (16 * η_tilde 0)) / (3 * η_tilde 0 / 2)) =
              (40 * η_tilde 0 ^ 2 - 1) / (384 * η_tilde 0 ^ 3) := by
            field_simp [hη₀_pos.ne']
            ring
          have hpos_diff : 0 ≤ (40 * η_tilde 0 ^ 2 - 1) / (384 * η_tilde 0 ^ 3) :=
            div_nonneg (by nlinarith) (by positivity)
          linarith
        calc
          lam (t + 1)
            ≤ (1 + m₁ * lam t / 2) * (1 - (1 - m₁ * lam t / 2) / η_tilde t) * lam t := by
              linarith
          _ ≤ (1 - 1 / (2 * η_tilde 0)) * lam t :=
              mul_le_mul_of_nonneg_right hstep_factor (hlam_nonneg t)
          _ ≤ (1 - 1 / (2 * η_tilde 0)) * ((1 - 1 / (2 * η_tilde 0)) ^ t * lam 0) :=
              mul_le_mul_of_nonneg_left hlam_t hq_nonneg
          _ = (1 - 1 / (2 * η_tilde 0)) ^ (t + 1) * lam 0 := by rw [pow_succ', mul_assoc]
      exact ⟨hcond1, hcond2, hcond3⟩

/-- Exponential cumulative-sum upper bound on `η_tilde t` from coupled linear convergence. -/
theorem eta_le_exp_sum_of_coupled_linear {lam η_tilde : ℕ → ℝ} {m₁ m₂ : ℝ}
    (hlam_nonneg : ∀ t, 0 ≤ lam t) (hη_ge_one : ∀ t, 1 ≤ η_tilde t)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hlam_rec : ∀ t, m₁ * lam t ≤ 2 →
      lam (t + 1) ≤ (1 - 1 / η_tilde t) * lam t + m₁ * lam t ^ 2 / 2 +
        m₁ ^ 2 * lam t ^ 3 / (4 * η_tilde t))
    (hη_rec : ∀ t, η_tilde (t + 1) ≤ (1 + m₂ * lam t) ^ 2 * η_tilde t)
    (hinit : max m₁ m₂ * lam 0 ≤ Real.log (3 / 2) / (4 * η_tilde 0)) (t : ℕ) :
    η_tilde t ≤ η_tilde 0 * Real.exp (2 * max m₁ m₂ * ∑ i ∈ Finset.range t, lam i) :=
  (coupled_linear_convergence hlam_nonneg hη_ge_one hm₁ hm₂ hlam_rec hη_rec hinit t).1

/-- Uniform `3 * η_tilde 0 / 2` bound on the exponential cumulative-sum expression in coupled
linear convergence. -/
theorem exp_sum_le_three_halves_of_coupled_linear {lam η_tilde : ℕ → ℝ} {m₁ m₂ : ℝ}
    (hlam_nonneg : ∀ t, 0 ≤ lam t) (hη_ge_one : ∀ t, 1 ≤ η_tilde t)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hlam_rec : ∀ t, m₁ * lam t ≤ 2 →
      lam (t + 1) ≤ (1 - 1 / η_tilde t) * lam t + m₁ * lam t ^ 2 / 2 +
        m₁ ^ 2 * lam t ^ 3 / (4 * η_tilde t))
    (hη_rec : ∀ t, η_tilde (t + 1) ≤ (1 + m₂ * lam t) ^ 2 * η_tilde t)
    (hinit : max m₁ m₂ * lam 0 ≤ Real.log (3 / 2) / (4 * η_tilde 0)) (t : ℕ) :
    η_tilde 0 * Real.exp (2 * max m₁ m₂ * ∑ i ∈ Finset.range t, lam i) ≤ 3 * η_tilde 0 / 2 :=
  (coupled_linear_convergence hlam_nonneg hη_ge_one hm₁ hm₂ hlam_rec hη_rec hinit t).2.1

/-- Uniform `3 * η_tilde 0 / 2` upper bound on `η_tilde t` from coupled linear convergence. -/
theorem eta_le_three_halves_of_coupled_linear {lam η_tilde : ℕ → ℝ} {m₁ m₂ : ℝ}
    (hlam_nonneg : ∀ t, 0 ≤ lam t) (hη_ge_one : ∀ t, 1 ≤ η_tilde t)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hlam_rec : ∀ t, m₁ * lam t ≤ 2 →
      lam (t + 1) ≤ (1 - 1 / η_tilde t) * lam t + m₁ * lam t ^ 2 / 2 +
        m₁ ^ 2 * lam t ^ 3 / (4 * η_tilde t))
    (hη_rec : ∀ t, η_tilde (t + 1) ≤ (1 + m₂ * lam t) ^ 2 * η_tilde t)
    (hinit : max m₁ m₂ * lam 0 ≤ Real.log (3 / 2) / (4 * η_tilde 0)) (t : ℕ) :
    η_tilde t ≤ 3 * η_tilde 0 / 2 := by
  obtain ⟨h1, h2, _⟩ :=
    coupled_linear_convergence hlam_nonneg hη_ge_one hm₁ hm₂ hlam_rec hη_rec hinit t
  exact h1.trans h2

/-- Geometric decay `lam t ≤ (1 - 1 / (2 * η_tilde 0)) ^ t * lam 0` from coupled linear
convergence. -/
theorem lam_le_geometric_of_coupled_linear {lam η_tilde : ℕ → ℝ} {m₁ m₂ : ℝ}
    (hlam_nonneg : ∀ t, 0 ≤ lam t) (hη_ge_one : ∀ t, 1 ≤ η_tilde t)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hlam_rec : ∀ t, m₁ * lam t ≤ 2 →
      lam (t + 1) ≤ (1 - 1 / η_tilde t) * lam t + m₁ * lam t ^ 2 / 2 +
        m₁ ^ 2 * lam t ^ 3 / (4 * η_tilde t))
    (hη_rec : ∀ t, η_tilde (t + 1) ≤ (1 + m₂ * lam t) ^ 2 * η_tilde t)
    (hinit : max m₁ m₂ * lam 0 ≤ Real.log (3 / 2) / (4 * η_tilde 0)) (t : ℕ) :
    lam t ≤ (1 - 1 / (2 * η_tilde 0)) ^ t * lam 0 :=
  (coupled_linear_convergence hlam_nonneg hη_ge_one hm₁ hm₂ hlam_rec hη_rec hinit t).2.2

end CoupledLinear

/-! ### Two-stage superlinear telescoping and transition threshold -/

section TwoStage

/-- Two-stage superlinear telescoping bound: if a nonnegative sequence `lam : ℕ → ℝ` satisfies a
global linear rate `lam t ≤ r_lin ^ t * lam 0` and a superlinear step ratio bound
`lam (t + 1) ≤ C * q ^ t * lam t` with `0 ≤ q` and `C * q ^ t₀ ≤ 1 / 2`, then
`lam (t₀ + t) ≤ q ^ (t * (t - 1) / 2) * (1 / 2) ^ t * r_lin ^ t₀ * lam 0` for all `t : ℕ`. -/
theorem le_pow_choose_two_of_ratio_bound {lam : ℕ → ℝ} {r_lin C q : ℝ} {t₀ : ℕ}
    (hlam_nonneg : ∀ t, 0 ≤ lam t)
    (hq : 0 ≤ q)
    (hlin : ∀ t, lam t ≤ r_lin ^ t * lam 0)
    (hratio : ∀ t, lam (t + 1) ≤ C * q ^ t * lam t)
    (ht₀ : C * q ^ t₀ ≤ 1 / 2) (t : ℕ) :
    lam (t₀ + t) ≤ q ^ (t * (t - 1) / 2) * (1 / 2) ^ t * r_lin ^ t₀ * lam 0 := by
  have hrec_t₀ : ∀ s : ℕ, lam (t₀ + s) ≤ q ^ (s * (s - 1) / 2) * (1 / 2) ^ s * lam t₀ := by
    intro s
    induction s with
    | zero =>
      simp
    | succ s ih =>
      have hstep_idx : t₀ + (s + 1) = (t₀ + s) + 1 := by omega
      rw [hstep_idx]
      have htri : (s + 1) * (s + 1 - 1) / 2 = s * (s - 1) / 2 + s := by
        rcases s with _ | m
        · simp
        · simp only [Nat.add_sub_cancel]
          have hmul2 : (m + 2) * (m + 1) = (m + 1) * m + (m + 1) * 2 := by ring
          rw [hmul2, Nat.add_mul_div_right _ _ (by omega)]
      have hc_step : C * q ^ (t₀ + s) ≤ (1 / 2) * q ^ s := by
        rw [pow_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ht₀ (pow_nonneg hq s)
      calc
        lam ((t₀ + s) + 1)
          ≤ C * q ^ (t₀ + s) * lam (t₀ + s) := hratio (t₀ + s)
        _ ≤ ((1 / 2) * q ^ s) * lam (t₀ + s) :=
            mul_le_mul_of_nonneg_right hc_step (hlam_nonneg (t₀ + s))
        _ ≤ ((1 / 2) * q ^ s) * (q ^ (s * (s - 1) / 2) * (1 / 2) ^ s * lam t₀) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (q ^ (s * (s - 1) / 2) * q ^ s) * ((1 / 2) ^ s * (1 / 2)) * lam t₀ := by ring
        _ = q ^ ((s + 1) * (s + 1 - 1) / 2) * (1 / 2) ^ (s + 1) * lam t₀ := by
            rw [htri, pow_add, pow_succ]
  calc
    lam (t₀ + t)
      ≤ q ^ (t * (t - 1) / 2) * (1 / 2) ^ t * lam t₀ := hrec_t₀ t
    _ ≤ q ^ (t * (t - 1) / 2) * (1 / 2) ^ t * (r_lin ^ t₀ * lam 0) :=
        mul_le_mul_of_nonneg_left (hlin t₀) (by positivity)
    _ = q ^ (t * (t - 1) / 2) * (1 / 2) ^ t * r_lin ^ t₀ * lam 0 := by ring

/-- Existence of an explicit superlinear transition index `t₀ : ℕ` satisfying `C * q ^ t₀ ≤ 1 / 2`
and `(t₀ : ℝ) ≤ max 0 (Real.log (2 * C) / (1 - q)) + 1` for any `q ∈ Set.Ioo (0 : ℝ) 1` and
`0 < C`. -/
theorem exists_threshold_mul_pow_le_half {q C : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C) :
    ∃ t₀ : ℕ, C * q ^ t₀ ≤ 1 / 2 ∧ (t₀ : ℝ) ≤ max 0 (Real.log (2 * C) / (1 - q)) + 1 := by
  obtain ⟨hq0, hq1⟩ := hq
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  let B := max (0 : ℝ) (Real.log (2 * C) / (1 - q))
  let t₀ : ℕ := ⌈B⌉₊
  refine ⟨t₀, ?_, ?_⟩
  · have ht₀_ge : Real.log (2 * C) / (1 - q) ≤ (t₀ : ℝ) :=
      (le_max_right 0 _).trans (Nat.le_ceil B)
    have hmul_ge : Real.log (2 * C) ≤ (t₀ : ℝ) * (1 - q) :=
      (div_le_iff₀ h1q_pos).mp ht₀_ge
    have hlog_q : Real.log q ≤ -(1 - q) := by
      have hexp := Real.add_one_le_exp (Real.log q)
      rw [Real.exp_log hq0] at hexp
      linarith
    have hpow_le : q ^ t₀ ≤ (2 * C)⁻¹ := by
      rw [← Real.exp_log (pow_pos hq0 t₀), Real.log_pow]
      have hexp_bound : (t₀ : ℝ) * Real.log q ≤ -Real.log (2 * C) := by
        calc
          (t₀ : ℝ) * Real.log q ≤ (t₀ : ℝ) * (-(1 - q)) :=
            mul_le_mul_of_nonneg_left hlog_q (Nat.cast_nonneg t₀)
          _ = -((t₀ : ℝ) * (1 - q)) := by ring
          _ ≤ -Real.log (2 * C) := neg_le_neg hmul_ge
      calc
        Real.exp ((t₀ : ℝ) * Real.log q)
          ≤ Real.exp (-Real.log (2 * C)) := Real.exp_le_exp.mpr hexp_bound
        _ = (Real.exp (Real.log (2 * C)))⁻¹ := Real.exp_neg _
        _ = (2 * C)⁻¹ := by rw [Real.exp_log (by positivity)]
    calc
      C * q ^ t₀ ≤ C * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left hpow_le hC.le
      _ = 1 / 2 := by field_simp [hC.ne']
  · have hB_nonneg : 0 ≤ B := le_max_left 0 _
    by_cases hB0 : B = 0
    · have ht₀0 : t₀ = 0 := by simp [t₀, hB0]
      simp [ht₀0, B, hB0]
    · have hceil_lt : (t₀ : ℝ) < B + 1 := Nat.ceil_lt_add_one hB_nonneg
      exact hceil_lt.le

end TwoStage

end Papers.arxiv_2303_16188
