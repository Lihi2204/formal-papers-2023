module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Doheon Kim, Seok-Bae Yun,
   "On the convergence result of the gradient-push algorithm on directed graphs with constant
   stepsize", arXiv:2302.08779, https://arxiv.org/abs/2302.08779. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08779.ConsensusAndDescent

/-!
# Uniform Boundedness and Exponential Convergence of Gradient-Push

This module formalizes Section 4 (main statements), Section 7 (uniform boundedness via coupled
invariant boxes), and Section 8 (recurrence lemmas and exponential convergence to an
$O(\alpha / (1 - \rho))$-neighborhood of $n\pi \otimes w_*$) of Choi–Kim–Yun (`arXiv:2302.08779`).

## Main declarations

- `Papers.arxiv_2302_08779.avgErrorSeq`, `Papers.arxiv_2302_08779.consensusErrorSeq`:
  coupled error sequences $A_t = \|\bar w(t) - w_*\|$ and
  $B_t = \|w(t) - (W^\infty \otimes I_d) w(t)\|_{\pi \otimes 1_d}$.
- `Papers.arxiv_2302_08779.rhoRate`, `Papers.arxiv_2302_08779.constD1`,
  `Papers.arxiv_2302_08779.constD2`, `Papers.arxiv_2302_08779.invariantRadius`.
- `Papers.arxiv_2302_08779.uniform_bounded_avg` and
  `Papers.arxiv_2302_08779.uniform_bounded_total` (`\label{thm-2-10}` / `\eqref{eq-4-20}`).
- `Papers.arxiv_2302_08779.lemma_5_2_const_forced` (`\label{lem-5-2}` / `\eqref{eq-5-10}`) and
  `Papers.arxiv_2302_08779.lemma_5_3_exp_forced` (`\label{lem-5-3}` / `\eqref{eq-6-1}`).
- `Papers.arxiv_2302_08779.convergence_estimates_avg` and
  `Papers.arxiv_2302_08779.convergence_estimates_total` (`\label{thm-2-5}` / `\eqref{eq-2-16}`).
- `Papers.arxiv_2302_08779.full_gradient_push_convergence_avg` and
  `Papers.arxiv_2302_08779.full_gradient_push_convergence_total`: end-to-end exponential
  convergence combining `\label{thm-2-10}`, and `\eqref{eq-2-15}`.

## Source correspondence

- `Near_DGD-Direct_gp-version11.tex`:
  - Section 4, lines 460–505 (`A_t`, `B_t`, `\rho`, `\mathbf{D}_1`, `\mathbf{D}_2`):
    `avgErrorSeq`, `consensusErrorSeq`, `rhoRate`, `constD1`, `constD2`.
  - Section 4 & Section 7, `\label{thm-2-10}` (`\eqref{eq-4-20}`, lines 507–525, 815–861):
    `exists_tail_threshold`, `uniform_bounded_avg`, `uniform_bounded_total`.
  - Section 8, `\label{lem-5-2}` (`\eqref{eq-5-10}`, line 865): `lemma_5_2_const_forced`.
  - Section 8, `\label{lem-5-3}` (`\eqref{eq-6-1}`, line 886): `lemma_5_3_exp_forced`.
  - Section 4 & Section 8, `\label{thm-2-5}` (`\eqref{eq-2-16}`, lines 529–552, 918–971):
    `convergence_estimates_avg`, `convergence_estimates_total`,
    `full_gradient_push_convergence_avg`, `full_gradient_push_convergence_total`.

## Formalization Notes

- In `\label{thm-2-5}` (lines 529–552 and 919–970):
  1. Line 529 states `(F1)`, `(F2)`, $\alpha \in (0, \frac{2}{L + \beta}]$, and boundedness
     $A_t \le R$ without explicitly writing $\rho < 1$, whereas `\eqref{eq-2-16}` and line 932
     divide by $1 - \rho$ using geometric-series convergence for
     $\rho = \sigma_W (1 + \alpha L \delta)$ (note also the minor typo on lines 922 and 927 omitting
     $\delta$ inside $\sigma_W (1 + \alpha L)$, while `\eqref{eq-2-43}` and `\eqref{eq-4-20}` use
     $\rho = \sigma_W (1 + \alpha L \delta) < 1$). Moreover, Lemma `\label{lem-5-2}` applied to
     $A_t^1$ on line 944 requires $1 - \gamma \alpha \ge 0$ (which holds automatically when
     $\alpha \le \frac{2}{L + \beta}$ since $2 \gamma \le L + \beta$). We include the explicit
     subcriticality condition $\rho < 1$ on standalone `\label{thm-2-5}` and discharge it
     automatically from `\eqref{eq-4-20}` in `full_gradient_push_convergence_*`.
  2. Lines 549 and 959 write $e^{-c}$ (a remnant of commented-out notation $Q e^{-c t}$ on lines
     589–592) for the push-sum decay base $\sigma_W$ from `\eqref{eq-2-40}` and line 948; we use
     the exact base $\sigma_W$ from line 948.
  3. As in `ConsensusAndDescent.lean`, we provide both the normalized-objective form
     ($f_{\mathrm{avg}} = \frac{1}{n}\sum_i f_i$, $\gamma = \frac{\beta L}{L + \beta}$) and the
     repaired unnormalized-sum form ($f = \sum_i f_i$, $\gamma_n = \frac{\beta L}{n L + \beta}$).
-/

@[expose] public section

namespace Papers.arxiv_2302_08779

open Filter Finset Matrix Set TauCeti
open scoped BigOperators

section RecurrenceLemmas

private theorem affine_recurrence_le_div {Y : ℕ → ℝ} {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hC : 0 ≤ C) (hrec : ∀ t : ℕ, Y (t + 1) ≤ r * Y t + C) (t : ℕ) :
    Y t ≤ r ^ t * Y 0 + C / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  induction t with
  | zero =>
    simp only [pow_zero, one_mul]
    have : 0 ≤ C / (1 - r) := div_nonneg hC h1r.le
    linarith
  | succ k ih =>
    have hstep := hrec k
    have hmul := mul_le_mul_of_nonneg_left ih hr0
    have hid : r * (C / (1 - r)) + C = C / (1 - r) := by
      have hne : 1 - r ≠ 0 := h1r.ne'
      field_simp
      ring
    calc Y (k + 1) ≤ r * Y k + C := hstep
      _ ≤ r * (r ^ k * Y 0 + C / (1 - r)) + C := by linarith
      _ = r ^ (k + 1) * Y 0 + (r * (C / (1 - r)) + C) := by ring
      _ = r ^ (k + 1) * Y 0 + C / (1 - r) := by rw [hid]

private theorem exp_forced_recurrence_le {Y : ℕ → ℝ} {r ρ C : ℝ} (hr0 : 0 ≤ r) (hρ0 : 0 ≤ ρ)
    (hC : 0 ≤ C) (hrec : ∀ t : ℕ, Y (t + 1) ≤ r * Y t + C * ρ ^ t) (t : ℕ) :
    Y t ≤ r ^ t * Y 0 + C * (t : ℝ) * (max r ρ) ^ (t - 1) := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hstep := hrec k
    cases k with
    | zero =>
      simpa using hstep
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hm_r : r ≤ max r ρ := le_max_left r ρ
      have hm_ρ : ρ ≤ max r ρ := le_max_right r ρ
      have hm0 : 0 ≤ max r ρ := hr0.trans hm_r
      have hmul := mul_le_mul_of_nonneg_left ih hr0
      have hpow_ρ : ρ ^ (m + 1) ≤ (max r ρ) ^ (m + 1) := pow_le_pow_left₀ hρ0 hm_ρ (m + 1)
      have hr_pow : r * (max r ρ) ^ m ≤ (max r ρ) ^ (m + 1) := by
        calc r * (max r ρ) ^ m ≤ max r ρ * (max r ρ) ^ m :=
              mul_le_mul_of_nonneg_right hm_r (pow_nonneg hm0 m)
          _ = (max r ρ) ^ (m + 1) := by rw [pow_succ']
      have hterm1 : r * (C * ((m + 1 : ℕ) : ℝ) * (max r ρ) ^ m) ≤
          C * ((m + 1 : ℕ) : ℝ) * (max r ρ) ^ (m + 1) := by
        have hnn : 0 ≤ C * ((m + 1 : ℕ) : ℝ) := by positivity
        calc r * (C * ((m + 1 : ℕ) : ℝ) * (max r ρ) ^ m)
            = C * ((m + 1 : ℕ) : ℝ) * (r * (max r ρ) ^ m) := by ring
          _ ≤ C * ((m + 1 : ℕ) : ℝ) * (max r ρ) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left hr_pow hnn
      have hterm2 : C * ρ ^ (m + 1) ≤ C * (max r ρ) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hpow_ρ hC
      calc Y (m + 1 + 1) ≤ r * Y (m + 1) + C * ρ ^ (m + 1) := hstep
        _ ≤ r * (r ^ (m + 1) * Y 0 + C * ((m + 1 : ℕ) : ℝ) * (max r ρ) ^ m) +
              C * ρ ^ (m + 1) := by linarith
        _ = r ^ (m + 2) * Y 0 + r * (C * ((m + 1 : ℕ) : ℝ) * (max r ρ) ^ m) +
              C * ρ ^ (m + 1) := by ring
        _ ≤ r ^ (m + 2) * Y 0 + C * ((m + 1 : ℕ) : ℝ) * (max r ρ) ^ (m + 1) +
              C * (max r ρ) ^ (m + 1) := by linarith
        _ = r ^ (m + 2) * Y 0 + C * ((m + 1 + 1 : ℕ) : ℝ) * (max r ρ) ^ (m + 1) := by
              push_cast; ring

private theorem multi_exp_forced_recurrence_le {Y : ℕ → ℝ} {r₀ ρ σ c₀ c₁ c₂ : ℝ}
    (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1) (hρ0 : 0 ≤ ρ) (hσ0 : 0 ≤ σ)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hrec : ∀ t : ℕ, Y (t + 1) ≤ r₀ * Y t + c₀ + c₁ * ρ ^ t + c₂ * σ ^ t) (t : ℕ) :
    Y t ≤ r₀ ^ t * Y 0 + c₁ * (t : ℝ) * (max r₀ ρ) ^ (t - 1) +
      c₂ * (t : ℝ) * (max r₀ σ) ^ (t - 1) + c₀ / (1 - r₀) := by
  have h1r : 0 < 1 - r₀ := sub_pos.mpr hr₀1
  have hc₀_id : r₀ * (c₀ / (1 - r₀)) + c₀ = c₀ / (1 - r₀) := by
    have hne : 1 - r₀ ≠ 0 := h1r.ne'
    field_simp
    ring
  induction t with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have : 0 ≤ c₀ / (1 - r₀) := div_nonneg hc₀ h1r.le
    linarith
  | succ k ih =>
    have hstep := hrec k
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, Nat.sub_self]
      have hge : c₀ ≤ c₀ / (1 - r₀) := by
        rw [le_div_iff₀ h1r]
        nlinarith
      linarith
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hmρ_r : r₀ ≤ max r₀ ρ := le_max_left r₀ ρ
      have hmρ_ρ : ρ ≤ max r₀ ρ := le_max_right r₀ ρ
      have hmρ0 : 0 ≤ max r₀ ρ := hr₀0.trans hmρ_r
      have hmσ_r : r₀ ≤ max r₀ σ := le_max_left r₀ σ
      have hmσ_σ : σ ≤ max r₀ σ := le_max_right r₀ σ
      have hmσ0 : 0 ≤ max r₀ σ := hr₀0.trans hmσ_r
      have hmul := mul_le_mul_of_nonneg_left ih hr₀0
      have hpow_ρ : ρ ^ (m + 1) ≤ (max r₀ ρ) ^ (m + 1) := pow_le_pow_left₀ hρ0 hmρ_ρ (m + 1)
      have hpow_σ : σ ^ (m + 1) ≤ (max r₀ σ) ^ (m + 1) := pow_le_pow_left₀ hσ0 hmσ_σ (m + 1)
      have hr_ρ : r₀ * (max r₀ ρ) ^ m ≤ (max r₀ ρ) ^ (m + 1) := by
        calc r₀ * (max r₀ ρ) ^ m ≤ max r₀ ρ * (max r₀ ρ) ^ m :=
              mul_le_mul_of_nonneg_right hmρ_r (pow_nonneg hmρ0 m)
          _ = (max r₀ ρ) ^ (m + 1) := by rw [pow_succ']
      have hr_σ : r₀ * (max r₀ σ) ^ m ≤ (max r₀ σ) ^ (m + 1) := by
        calc r₀ * (max r₀ σ) ^ m ≤ max r₀ σ * (max r₀ σ) ^ m :=
              mul_le_mul_of_nonneg_right hmσ_r (pow_nonneg hmσ0 m)
          _ = (max r₀ σ) ^ (m + 1) := by rw [pow_succ']
      have ht1 : r₀ * (c₁ * ((m + 1 : ℕ) : ℝ) * (max r₀ ρ) ^ m) ≤
          c₁ * ((m + 1 : ℕ) : ℝ) * (max r₀ ρ) ^ (m + 1) := by
        have hnn : 0 ≤ c₁ * ((m + 1 : ℕ) : ℝ) := by positivity
        calc r₀ * (c₁ * ((m + 1 : ℕ) : ℝ) * (max r₀ ρ) ^ m)
            = c₁ * ((m + 1 : ℕ) : ℝ) * (r₀ * (max r₀ ρ) ^ m) := by ring
          _ ≤ c₁ * ((m + 1 : ℕ) : ℝ) * (max r₀ ρ) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left hr_ρ hnn
      have ht2 : r₀ * (c₂ * ((m + 1 : ℕ) : ℝ) * (max r₀ σ) ^ m) ≤
          c₂ * ((m + 1 : ℕ) : ℝ) * (max r₀ σ) ^ (m + 1) := by
        have hnn : 0 ≤ c₂ * ((m + 1 : ℕ) : ℝ) := by positivity
        calc r₀ * (c₂ * ((m + 1 : ℕ) : ℝ) * (max r₀ σ) ^ m)
            = c₂ * ((m + 1 : ℕ) : ℝ) * (r₀ * (max r₀ σ) ^ m) := by ring
          _ ≤ c₂ * ((m + 1 : ℕ) : ℝ) * (max r₀ σ) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left hr_σ hnn
      have hc1_le : c₁ * ρ ^ (m + 1) ≤ c₁ * (max r₀ ρ) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hpow_ρ hc₁
      have hc2_le : c₂ * σ ^ (m + 1) ≤ c₂ * (max r₀ σ) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left hpow_σ hc₂
      calc Y (m + 1 + 1) ≤ r₀ * Y (m + 1) + c₀ + c₁ * ρ ^ (m + 1) + c₂ * σ ^ (m + 1) := hstep
        _ ≤ r₀ * (r₀ ^ (m + 1) * Y 0 + c₁ * ((m + 1 : ℕ) : ℝ) * (max r₀ ρ) ^ m +
              c₂ * ((m + 1 : ℕ) : ℝ) * (max r₀ σ) ^ m + c₀ / (1 - r₀)) +
              c₀ + c₁ * ρ ^ (m + 1) + c₂ * σ ^ (m + 1) := by linarith
        _ = r₀ ^ (m + 2) * Y 0 + r₀ * (c₁ * ((m + 1 : ℕ) : ℝ) * (max r₀ ρ) ^ m) +
              c₁ * ρ ^ (m + 1) + r₀ * (c₂ * ((m + 1 : ℕ) : ℝ) * (max r₀ σ) ^ m) +
              c₂ * σ ^ (m + 1) + (r₀ * (c₀ / (1 - r₀)) + c₀) := by ring
        _ ≤ r₀ ^ (m + 2) * Y 0 + c₁ * ((m + 1 : ℕ) : ℝ) * (max r₀ ρ) ^ (m + 1) +
              c₁ * (max r₀ ρ) ^ (m + 1) + c₂ * ((m + 1 : ℕ) : ℝ) * (max r₀ σ) ^ (m + 1) +
              c₂ * (max r₀ σ) ^ (m + 1) + c₀ / (1 - r₀) := by rw [hc₀_id]; linarith
        _ = r₀ ^ (m + 2) * Y 0 + c₁ * ((m + 1 + 1 : ℕ) : ℝ) * (max r₀ ρ) ^ (m + 1) +
              c₂ * ((m + 1 + 1 : ℕ) : ℝ) * (max r₀ σ) ^ (m + 1) + c₀ / (1 - r₀) := by
              push_cast; ring

private theorem coupled_linear_invariant_box {A B a_seq q_seq : ℕ → ℝ}
    {t₀ : ℕ} {a_cap p_cap qStar r_cap s_cap u_cap R B_cap : ℝ}
    (ha_nn : ∀ t ≥ t₀, 0 ≤ a_seq t) (ha_le : ∀ t ≥ t₀, a_seq t ≤ a_cap)
    (hp_nn : 0 ≤ p_cap) (hq_le : ∀ t ≥ t₀, q_seq t ≤ qStar)
    (hr_nn : 0 ≤ r_cap) (hs_nn : 0 ≤ s_cap) (hR_nn : 0 ≤ R)
    (hA_step : ∀ t ≥ t₀, A (t + 1) ≤ a_seq t * A t + p_cap * B t + q_seq t)
    (hB_step : ∀ t ≥ t₀, B (t + 1) ≤ r_cap * B t + s_cap * A t + u_cap)
    (hA_box : a_cap * R + p_cap * B_cap + qStar ≤ R)
    (hB_box : r_cap * B_cap + s_cap * R + u_cap ≤ B_cap)
    (hA0 : A t₀ ≤ R) (hB0 : B t₀ ≤ B_cap) :
    ∀ t ≥ t₀, A t ≤ R ∧ B t ≤ B_cap := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨hA0, hB0⟩
  | succ k hk ih =>
    constructor
    · have h1 := hA_step k hk
      have h2 := mul_le_mul_of_nonneg_left ih.1 (ha_nn k hk)
      have h3 := mul_le_mul_of_nonneg_right (ha_le k hk) hR_nn
      have h4 := mul_le_mul_of_nonneg_left ih.2 hp_nn
      have h5 := hq_le k hk
      linarith
    · have h1 := hB_step k hk
      have h2 := mul_le_mul_of_nonneg_left ih.2 hr_nn
      have h3 := mul_le_mul_of_nonneg_left ih.1 hs_nn
      linarith

private theorem bddAbove_of_eventually_le {f : ℕ → ℝ} {t₀ : ℕ} {M : ℝ}
    (hf : ∀ t ≥ t₀, f t ≤ M) : BddAbove (Set.range f) ∧ ∃ M' : ℝ, ∀ t : ℕ, f t ≤ M' := by
  have hfin : (f '' {t : ℕ | t < t₀}).Finite := (Set.finite_lt_nat t₀).image f
  obtain ⟨M₀, hM₀⟩ := hfin.bddAbove
  refine ⟨⟨max M M₀, ?_⟩, ⟨max M M₀, ?_⟩⟩
  · rintro _ ⟨t, rfl⟩
    by_cases ht : t < t₀
    · exact (hM₀ ⟨t, ht, rfl⟩).trans (le_max_right M M₀)
    · exact (hf t (not_lt.mp ht)).trans (le_max_left M M₀)
  · intro t
    by_cases ht : t < t₀
    · exact (hM₀ ⟨t, ht, rfl⟩).trans (le_max_right M M₀)
    · exact (hf t (not_lt.mp ht)).trans (le_max_left M M₀)

private theorem coupled_linear_invariant_box_bddAbove {A B a_seq q_seq : ℕ → ℝ}
    {t₀ : ℕ} {a_cap p_cap qStar r_cap s_cap u_cap R B_cap : ℝ}
    (ha_nn : ∀ t ≥ t₀, 0 ≤ a_seq t) (ha_le : ∀ t ≥ t₀, a_seq t ≤ a_cap)
    (hp_nn : 0 ≤ p_cap) (hq_le : ∀ t ≥ t₀, q_seq t ≤ qStar)
    (hr_nn : 0 ≤ r_cap) (hs_nn : 0 ≤ s_cap) (hR_nn : 0 ≤ R)
    (hA_step : ∀ t ≥ t₀, A (t + 1) ≤ a_seq t * A t + p_cap * B t + q_seq t)
    (hB_step : ∀ t ≥ t₀, B (t + 1) ≤ r_cap * B t + s_cap * A t + u_cap)
    (hA_box : a_cap * R + p_cap * B_cap + qStar ≤ R)
    (hB_box : r_cap * B_cap + s_cap * R + u_cap ≤ B_cap)
    (hA0 : A t₀ ≤ R) (hB0 : B t₀ ≤ B_cap) :
    (BddAbove (Set.range A) ∧ ∃ M_A : ℝ, ∀ t : ℕ, A t ≤ M_A) ∧
      (BddAbove (Set.range B) ∧ ∃ M_B : ℝ, ∀ t : ℕ, B t ≤ M_B) := by
  have hinv := coupled_linear_invariant_box ha_nn ha_le hp_nn hq_le hr_nn hs_nn hR_nn
    hA_step hB_step hA_box hB_box hA0 hB0
  exact ⟨bddAbove_of_eventually_le fun t ht ↦ (hinv t ht).1,
    bddAbove_of_eventually_le fun t ht ↦ (hinv t ht).2⟩

/-- Constant-forcing linear recurrence bound (`\label{lem-5-2}` / `\eqref{eq-5-10}`, lines
865–885): if $Y_{t + 1} \le (1 - \alpha) Y_t + C$ for all $t \ge 0$ with $C \ge 0$ and
$\alpha \in (0, 1]$, then $Y_t \le (1 - \alpha)^t Y_0 + \frac{C}{\alpha}$ for all
$t \in \mathbb{N}$. -/
theorem lemma_5_2_const_forced {Y : ℕ → ℝ} {α C : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hC : 0 ≤ C) (hrec : ∀ t : ℕ, Y (t + 1) ≤ (1 - α) * Y t + C) (t : ℕ) :
    Y t ≤ (1 - α) ^ t * Y 0 + C / α := by
  have h := affine_recurrence_le_div (sub_nonneg.mpr hα1) (sub_lt_self 1 hα0) hC hrec t
  simpa [sub_sub_cancel] using h

/-- Exponentially-forced linear recurrence bound (`\label{lem-5-3}` / `\eqref{eq-6-1}`, lines
886–916): if $Y_{t + 1} \le (1 - \alpha) Y_t + C \rho^t$ for all $t \ge 0$ with $C \ge 0$,
$\alpha \le 1$, and $\rho \ge 0$, then
$Y_t \le (1 - \alpha)^t Y_0 + C t (\max\{1 - \alpha, \rho\})^{t - 1}$ for all $t \in \mathbb{N}$. -/
theorem lemma_5_3_exp_forced {Y : ℕ → ℝ} {α ρ C : ℝ} (hα1 : α ≤ 1) (hρ0 : 0 ≤ ρ)
    (hC : 0 ≤ C) (hrec : ∀ t : ℕ, Y (t + 1) ≤ (1 - α) * Y t + C * ρ ^ t) (t : ℕ) :
    Y t ≤ (1 - α) ^ t * Y 0 + C * (t : ℝ) * (max (1 - α) ρ) ^ (t - 1) :=
  exp_forced_recurrence_le (sub_nonneg.mpr hα1) hρ0 hC hrec t

end RecurrenceLemmas

section MainConvergence

variable {V : Type*} [Fintype V] {d : ℕ}

/-- Average optimizer-distance sequence $A_t = \|\bar w(t) - w_*\|$ (line 460). -/
noncomputable def avgErrorSeq (W : Matrix V V ℝ) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ‖avgVec (wSeq W α g w₀ t) - wStar‖

/-- Consensus discrepancy sequence
$B_t = \|w(t) - n\pi \otimes \bar w(t)\|_{\pi \otimes 1_d}
= \|w(t) - (W^\infty \otimes I_d) w(t)\|_{\pi \otimes 1_d}$ (lines 460 and 464). -/
noncomputable def consensusErrorSeq (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  let W := pushWeightMatrix G
  let π := stationaryDist G hG1 hG2
  piKronNorm π (wSeq W α g w₀ t -
    kronTensor ((Fintype.card V : ℝ) • π) (avgVec (wSeq W α g w₀ t)))

/-- Consensus contraction parameter $\rho = \sigma_W (1 + \alpha L \delta)$ (`\eqref{eq-2-43}`). -/
noncomputable def rhoRate [DecidableEq V] (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (α L : ℝ) : ℝ :=
  sigmaW G hG1 hG2 * (1 + α * L * invYSup G)

/-- Constant $\mathbf{D}_1 = D_1[0] = \delta \|1_n - n\pi\|_\pi + \sqrt{\sum_j \pi_j^{-1}}$
(lines 501 and 826). -/
noncomputable def constD1 [DecidableEq V] (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) : ℝ :=
  consensusCoeffD1 G hG1 hG2 0

/-- Constant
$\mathbf{D}_2 = D_2[0] = L \delta \|1_n - n\pi\|_\pi \|w_*\|
+ \|\nabla F(1_n \otimes w_*)\|_{\pi \otimes 1_d}$ (lines 503 and 826). -/
noncomputable def constD2 [DecidableEq V] (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (L : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  consensusCoeffD2 G hG1 hG2 L g wStar 0

theorem avgErrorSeq_def (W : Matrix V V ℝ) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    avgErrorSeq W α g w₀ wStar t = ‖avgVec (wSeq W α g w₀ t) - wStar‖ := rfl

theorem consensusErrorSeq_def (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    consensusErrorSeq G hG1 hG2 α g w₀ t =
      piKronNorm (stationaryDist G hG1 hG2)
        (wSeq (pushWeightMatrix G) α g w₀ t -
          kronTensor ((Fintype.card V : ℝ) • stationaryDist G hG1 hG2)
            (avgVec (wSeq (pushWeightMatrix G) α g w₀ t))) := rfl

theorem rhoRate_def [DecidableEq V] (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (α L : ℝ) :
    rhoRate G hG1 hG2 α L = sigmaW G hG1 hG2 * (1 + α * L * invYSup G) := rfl

theorem constD1_def [DecidableEq V] (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) :
    constD1 G hG1 hG2 = consensusCoeffD1 G hG1 hG2 0 := rfl

theorem constD2_def [DecidableEq V] (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (L : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) :
    constD2 G hG1 hG2 L g wStar = consensusCoeffD2 G hG1 hG2 L g wStar 0 := rfl

theorem consensusCoeffD1_le_constD1 [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (t : ℕ) :
    consensusCoeffD1 G hG1 hG2 t ≤ constD1 G hG1 hG2 := by
  rw [constD1, consensusCoeffD1_def, consensusCoeffD1_def, pow_zero, mul_one]
  have hpow : (sigmaW G hG1 hG2) ^ t ≤ 1 :=
    pow_le_one₀ (sigmaW_nonneg hG1 hG2) (sigmaW_lt_one hG1 hG2).le
  have hpref : 0 ≤ invYSup G *
      piNorm (stationaryDist G hG1 hG2)
        ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) :=
    mul_nonneg (invYSup_pos hG1 hG2).le (piNorm_nonneg _ _)
  linarith [mul_le_of_le_one_right hpref hpow]

theorem consensusCoeffD2_le_constD2 [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) {L : ℝ} (hL : 0 ≤ L)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    consensusCoeffD2 G hG1 hG2 L g wStar t ≤ constD2 G hG1 hG2 L g wStar := by
  rw [constD2, consensusCoeffD2_def, consensusCoeffD2_def, pow_zero, mul_one]
  have hpow : (sigmaW G hG1 hG2) ^ t ≤ 1 :=
    pow_le_one₀ (sigmaW_nonneg hG1 hG2) (sigmaW_lt_one hG1 hG2).le
  have hpref : 0 ≤ L * invYSup G *
      piNorm (stationaryDist G hG1 hG2)
        ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) :=
    mul_nonneg (mul_nonneg hL (invYSup_pos hG1 hG2).le) (piNorm_nonneg _ _)
  have hmul1 := mul_le_of_le_one_right hpref hpow
  exact add_le_add (mul_le_mul_of_nonneg_right hmul1 (norm_nonneg wStar)) (le_refl _)

theorem constD1_pos [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) :
    0 < constD1 G hG1 hG2 := by
  rw [constD1, consensusCoeffD1_def]
  obtain ⟨hπ, -, -⟩ := stationaryDist_spec hG1 hG2
  have h1 : 0 ≤ invYSup G *
      piNorm (stationaryDist G hG1 hG2)
        ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
      (sigmaW G hG1 hG2) ^ 0 :=
    mul_nonneg (mul_nonneg (invYSup_pos hG1 hG2).le (piNorm_nonneg _ _)) (by positivity)
  have hsum_pos : 0 < ∑ j : V, (stationaryDist G hG1 hG2 j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hπ j)) Finset.univ_nonempty
  linarith [Real.sqrt_pos.mpr hsum_pos]

theorem constD2_nonneg [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) {L : ℝ} (hL : 0 ≤ L)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) :
    0 ≤ constD2 G hG1 hG2 L g wStar := by
  rw [constD2, consensusCoeffD2_def]
  have h1 : 0 ≤ L * invYSup G *
      piNorm (stationaryDist G hG1 hG2)
        ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
      (sigmaW G hG1 hG2) ^ 0 * ‖wStar‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL (invYSup_pos hG1 hG2).le)
      (piNorm_nonneg _ _)) (by positivity)) (norm_nonneg _)
  exact add_nonneg h1 (piKronNorm_nonneg _ _)

/-- Equation `\eqref{eq-5-2}` (line 821): time-uniform consensus recurrence
$B_{t + 1} \le \sigma_W (1 + \alpha L \delta) B_t + \sigma_W (\alpha L) \mathbf{D}_1 A_t
+ \alpha \sigma_W \mathbf{D}_2$. -/
theorem consensusErrorSeq_succ_le [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) {L α : ℝ} (hL : 0 ≤ L) (hα : 0 ≤ α)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_smooth : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    consensusErrorSeq G hG1 hG2 α g w₀ (t + 1) ≤
      rhoRate G hG1 hG2 α L * consensusErrorSeq G hG1 hG2 α g w₀ t +
        sigmaW G hG1 hG2 * (α * L) * constD1 G hG1 hG2 *
          avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t +
        α * sigmaW G hG1 hG2 * constD2 G hG1 hG2 L g wStar := by
  have hstep := piKronNorm_wSeq_succ_sub_le hG1 hG2 hL hα hf_smooth w₀ wStar t
  have hσ_nn : 0 ≤ sigmaW G hG1 hG2 := sigmaW_nonneg hG1 hG2
  have hd1 := consensusCoeffD1_le_constD1 hG1 hG2 t
  have hd2 := consensusCoeffD2_le_constD2 hG1 hG2 hL g wStar t
  have hm1 : α * L * sigmaW G hG1 hG2 * consensusCoeffD1 G hG1 hG2 t *
      avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t ≤
      sigmaW G hG1 hG2 * (α * L) * constD1 G hG1 hG2 *
        avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t := by
    have hcoeff : α * L * sigmaW G hG1 hG2 * consensusCoeffD1 G hG1 hG2 t ≤
        sigmaW G hG1 hG2 * (α * L) * constD1 G hG1 hG2 := by
      have := mul_le_mul_of_nonneg_left hd1 (mul_nonneg (mul_nonneg hα hL) hσ_nn)
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  have hm2 : α * sigmaW G hG1 hG2 * consensusCoeffD2 G hG1 hG2 L g wStar t ≤
      α * sigmaW G hG1 hG2 * constD2 G hG1 hG2 L g wStar :=
    mul_le_mul_of_nonneg_left hd2 (mul_nonneg hα hσ_nn)
  dsimp only [consensusErrorSeq, avgErrorSeq, rhoRate] at hstep hm1 ⊢
  linarith

/-- Existence of a tail threshold $t_0 \in \mathbb{N}$ such that
$(L \delta / n) \|1_n - n\pi\|_\pi \sigma_W^{t_0} \le \gamma / 2$ (`\label{thm-2-10}`, line 516). -/
theorem exists_tail_threshold [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) {L γ : ℝ} (hγ : 0 < γ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      (L * invYSup G / (Fintype.card V : ℝ)) *
        piNorm (stationaryDist G hG1 hG2)
          ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
        (sigmaW G hG1 hG2) ^ t ≤ γ / 2 := by
  let C : ℝ := (L * invYSup G / (Fintype.card V : ℝ)) *
    piNorm (stationaryDist G hG1 hG2)
      ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2)
  have hlim : Tendsto (fun t : ℕ ↦ C * (sigmaW G hG1 hG2) ^ t) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sigmaW_nonneg hG1 hG2)
        (sigmaW_lt_one hG1 hG2)).const_mul C
  obtain ⟨t₀, ht₀⟩ := Metric.tendsto_atTop.mp hlim (γ / 2) (half_pos hγ)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hdist := ht₀ t ht
  rw [Real.dist_eq, sub_zero] at hdist
  exact (le_abs_self _).trans hdist.le

/-- Invariant-box radius $R$ from `\label{thm-2-10}` (lines 518 and 833). -/
noncomputable def invariantRadius [DecidableEq V] (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (L γ α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) (t₀ : ℕ) : ℝ :=
  let n : ℝ := (Fintype.card V : ℝ)
  let δ := invYSup G
  let b := n * γ / (4 * L * δ)
  let σ := sigmaW G hG1 hG2
  let D1 := constD1 G hG1 hG2
  let D2 := constD2 G hG1 hG2 L g wStar
  let A0 := avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t₀
  let B0 := consensusErrorSeq G hG1 hG2 α g w₀ t₀
  max (max A0 (B0 / b))
    (max (2 * ‖wStar‖) ((σ * α * D2) / (b * (1 - σ) - α * L * σ * (δ * b + D1))))

private theorem coupled_boundedness_of_one_step [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G)
    {L γ α : ℝ} (hL : 0 < L) (hγ : 0 < γ) (hα0 : 0 < α) (hγα_le : γ * α ≤ 2)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_smooth : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d))
    (hA_one_step : ∀ t : ℕ,
      avgErrorSeq (pushWeightMatrix G) α g w₀ wStar (t + 1) ≤
        (1 - γ * α + (α * L * invYSup G / (Fintype.card V : ℝ)) *
            piNorm (stationaryDist G hG1 hG2)
              ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
            (sigmaW G hG1 hG2) ^ t) *
          avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t +
        (α * L * invYSup G / (Fintype.card V : ℝ)) *
          consensusErrorSeq G hG1 hG2 α g w₀ t +
        (α * L * invYSup G / (Fintype.card V : ℝ)) *
          piNorm (stationaryDist G hG1 hG2)
            ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
          (sigmaW G hG1 hG2) ^ t * ‖wStar‖)
    (hα_small :
      let n : ℝ := (Fintype.card V : ℝ)
      let δ := invYSup G
      let b := n * γ / (4 * L * δ)
      let σ := sigmaW G hG1 hG2
      α * L * σ * (δ * b + constD1 G hG1 hG2) < b * (1 - σ))
    {t₀ : ℕ}
    (ht₀ : (L * invYSup G / (Fintype.card V : ℝ)) *
      piNorm (stationaryDist G hG1 hG2)
        ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
      (sigmaW G hG1 hG2) ^ t₀ ≤ γ / 2) :
    let n : ℝ := (Fintype.card V : ℝ)
    let δ := invYSup G
    let b := n * γ / (4 * L * δ)
    let R := invariantRadius G hG1 hG2 L γ α g w₀ wStar t₀
    (∀ t ≥ t₀, avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t ≤ R ∧
      consensusErrorSeq G hG1 hG2 α g w₀ t ≤ b * R) ∧
    (∃ M_A : ℝ, ∀ t : ℕ, avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t ≤ M_A) ∧
    BddAbove (Set.range (avgErrorSeq (pushWeightMatrix G) α g w₀ wStar)) ∧
    BddAbove (Set.range (consensusErrorSeq G hG1 hG2 α g w₀)) ∧
    rhoRate G hG1 hG2 α L < 1 := by
  intro n δ b R
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hδ_pos : 0 < δ := invYSup_pos hG1 hG2
  have hb_pos : 0 < b := by dsimp [b]; positivity
  let σ := sigmaW G hG1 hG2
  have hσ_nn : 0 ≤ σ := sigmaW_nonneg hG1 hG2
  have hσ_lt : σ < 1 := sigmaW_lt_one hG1 hG2
  let D1 := constD1 G hG1 hG2
  let D2 := constD2 G hG1 hG2 L g wStar
  have hD1_pos : 0 < D1 := constD1_pos hG1 hG2
  have hden_pos : 0 < b * (1 - σ) - α * L * σ * (δ * b + D1) := sub_pos.mpr hα_small
  have hρ_lt : rhoRate G hG1 hG2 α L < 1 := by
    dsimp only [rhoRate]
    change σ * (1 + α * L * δ) < 1
    by_cases hσ0 : σ = 0
    · rw [hσ0, zero_mul]
      exact zero_lt_one
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nn (Ne.symm hσ0)
      have hstrict : α * L * σ * (δ * b) < b * (1 - σ) :=
        (mul_lt_mul_of_pos_left (by linarith : δ * b < δ * b + D1) (by positivity)).trans hα_small
      have h2 : b * (σ * (1 + α * L * δ)) < b * 1 := by linarith
      exact lt_of_mul_lt_mul_left h2 hb_pos.le
  let π := stationaryDist G hG1 hG2
  let C_pi : ℝ := (L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π)
  have hC_pi_nn : 0 ≤ C_pi := by
    dsimp [C_pi]
    exact mul_nonneg (div_nonneg (mul_nonneg hL.le hδ_pos.le) hn_pos.le) (piNorm_nonneg _ _)
  have htail_le : ∀ t ≥ t₀, C_pi * σ ^ t ≤ γ / 2 := by
    intro t ht
    have hpow : σ ^ t ≤ σ ^ t₀ := pow_le_pow_of_le_one hσ_nn hσ_lt.le ht
    exact (mul_le_mul_of_nonneg_left hpow hC_pi_nn).trans ht₀
  let A := avgErrorSeq (pushWeightMatrix G) α g w₀ wStar
  let B := consensusErrorSeq G hG1 hG2 α g w₀
  let a_seq : ℕ → ℝ := fun t ↦ max 0 (1 - γ * α + α * C_pi * σ ^ t)
  let q_seq : ℕ → ℝ := fun t ↦ α * C_pi * σ ^ t * ‖wStar‖
  let a_cap : ℝ := 1 - γ * α / 2
  let p_cap : ℝ := α * L * δ / n
  let qStar : ℝ := (γ * α / 2) * ‖wStar‖
  let r_cap : ℝ := rhoRate G hG1 hG2 α L
  let s_cap : ℝ := σ * (α * L) * D1
  let u_cap : ℝ := α * σ * D2
  have ha_nn : ∀ t ≥ t₀, 0 ≤ a_seq t := fun t _ ↦ le_max_left 0 _
  have ha_le : ∀ t ≥ t₀, a_seq t ≤ a_cap := by
    intro t ht
    refine max_le (by dsimp [a_cap]; linarith) ?_
    have hct := mul_le_mul_of_nonneg_left (htail_le t ht) hα0.le
    dsimp [a_cap]
    linarith
  have hq_le : ∀ t ≥ t₀, q_seq t ≤ qStar := by
    intro t ht
    have hct := mul_le_mul_of_nonneg_left (htail_le t ht) hα0.le
    have hm := mul_le_mul_of_nonneg_right hct (norm_nonneg wStar)
    dsimp [q_seq, qStar]
    linarith
  have hA_step : ∀ t ≥ t₀, A (t + 1) ≤ a_seq t * A t + p_cap * B t + q_seq t := by
    intro t _
    have hbase := hA_one_step t
    have hle_max : 1 - γ * α + α * C_pi * σ ^ t ≤ a_seq t := le_max_right 0 _
    have hmA : (1 - γ * α + α * C_pi * σ ^ t) * A t ≤ a_seq t * A t :=
      mul_le_mul_of_nonneg_right hle_max (norm_nonneg _)
    have hrw1 : (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * σ ^ t =
        α * C_pi * σ ^ t := by dsimp [C_pi]; ring
    dsimp only [A, B, p_cap, q_seq] at hbase hmA ⊢
    rw [hrw1] at hbase
    linarith
  have hB_step : ∀ t ≥ t₀, B (t + 1) ≤ r_cap * B t + s_cap * A t + u_cap := fun t _ ↦
    consensusErrorSeq_succ_le hG1 hG2 hL.le hα0.le hf_smooth w₀ wStar t
  have hR_ge_2w : 2 * ‖wStar‖ ≤ R :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hR_ge_A0 : A t₀ ≤ R :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hR_ge_B0 : B t₀ ≤ b * R := by
    have hdiv : B t₀ / b ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    have hm := mul_le_mul_of_nonneg_left hdiv hb_pos.le
    rwa [mul_div_cancel₀ _ hb_pos.ne'] at hm
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans hR_ge_A0
  have hR_ge_frac : (σ * α * D2) / (b * (1 - σ) - α * L * σ * (δ * b + D1)) ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hA_box : a_cap * R + p_cap * (b * R) + qStar ≤ R := by
    have hpb : p_cap * b = γ * α / 4 := by
      dsimp only [p_cap, b]
      have hn0 : n ≠ 0 := hn_pos.ne'
      have hL0 : L ≠ 0 := hL.ne'
      have hδ0 : δ ≠ 0 := hδ_pos.ne'
      field_simp
    have hq_bound : qStar ≤ (γ * α / 4) * R := by
      dsimp only [qStar]
      have h2 := mul_le_mul_of_nonneg_left hR_ge_2w (by positivity : 0 ≤ γ * α / 4)
      linarith
    calc a_cap * R + p_cap * (b * R) + qStar
        = (1 - γ * α / 2) * R + (p_cap * b) * R + qStar := by dsimp [a_cap]; ring
      _ = (1 - γ * α / 2) * R + (γ * α / 4) * R + qStar := by rw [hpb]
      _ ≤ (1 - γ * α / 2) * R + (γ * α / 4) * R + (γ * α / 4) * R := by linarith
      _ = R := by ring
  have hB_box : r_cap * (b * R) + s_cap * R + u_cap ≤ b * R := by
    have hmul_frac := (div_le_iff₀ hden_pos).mp hR_ge_frac
    dsimp only [r_cap, rhoRate, s_cap, u_cap]
    change (σ * (1 + α * L * δ)) * (b * R) + (σ * (α * L) * D1) * R + α * σ * D2 ≤ b * R
    linarith
  have hinv := coupled_linear_invariant_box
    ha_nn ha_le (by dsimp [p_cap]; positivity) hq_le
    (by dsimp [r_cap, rhoRate]; positivity)
    (by dsimp [s_cap]; positivity) hR_nn
    hA_step hB_step hA_box hB_box hR_ge_A0 hR_ge_B0
  have hbdd := coupled_linear_invariant_box_bddAbove
    ha_nn ha_le (by dsimp [p_cap]; positivity) hq_le
    (by dsimp [r_cap, rhoRate]; positivity)
    (by dsimp [s_cap]; positivity) hR_nn
    hA_step hB_step hA_box hB_box hR_ge_A0 hR_ge_B0
  exact ⟨hinv, hbdd.1.2, hbdd.1.1, hbdd.2.1, hρ_lt⟩

/-- Uniform boundedness and tail invariant box (`\label{thm-2-10}` / `\eqref{eq-4-20}`,
normalized-objective convention $f_{\mathrm{avg}} = \frac{1}{n} \sum_{i = 1}^n f_i$,
$\gamma = \frac{\beta L}{L + \beta}$): under `(G1)`, `(G2)`, `(F1)`, `(F2)` on `avgObjective f`,
and stepsize conditions $\alpha \le \frac{2}{L + \beta}$ and
$\alpha L \sigma_W (\delta b + \mathbf{D}_1) < b (1 - \sigma_W)$ (the division-free form of
`\eqref{eq-4-20}`, strictly equivalent whenever $\sigma_W > 0$), for any $t_0 \in \mathbb{N}$
with $(L \delta / n) \|1_n - n\pi\|_\pi \sigma_W^{t_0} \le \gamma / 2$, $A_t \le R$ and
$B_t \le b R$ for all $t \ge t_0$, and both $\{A_t\}$ and $\{B_t\}$ are uniformly bounded. -/
theorem uniform_bounded_avg [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G)
    {β L α : ℝ} (hβ : 0 < β) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 2 / (L + β))
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_smooth : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    (hf_sc : StrongConvexOn univ β (avgObjective f))
    (hα2 :
      let n : ℝ := (Fintype.card V : ℝ)
      let δ := invYSup G
      let γ := β * L / (L + β)
      let b := n * γ / (4 * L * δ)
      let σ := sigmaW G hG1 hG2
      α * L * σ * (δ * b + constD1 G hG1 hG2) < b * (1 - σ))
    (w₀ : V → EuclideanSpace ℝ (Fin d))
    {t₀ : ℕ}
    (ht₀ : (L * invYSup G / (Fintype.card V : ℝ)) *
      piNorm (stationaryDist G hG1 hG2)
        ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
      (sigmaW G hG1 hG2) ^ t₀ ≤ (β * L / (L + β)) / 2) :
    let n : ℝ := (Fintype.card V : ℝ)
    let δ := invYSup G
    let γ := β * L / (L + β)
    let b := n * γ / (4 * L * δ)
    let wStar := minimizer hβ hf_sc
    let R := invariantRadius G hG1 hG2 L γ α g w₀ wStar t₀
    (∀ t ≥ t₀, avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t ≤ R ∧
      consensusErrorSeq G hG1 hG2 α g w₀ t ≤ b * R) ∧
    (∃ M_A : ℝ, ∀ t : ℕ, avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t ≤ M_A) ∧
    BddAbove (Set.range (avgErrorSeq (pushWeightMatrix G) α g w₀ wStar)) ∧
    BddAbove (Set.range (consensusErrorSeq G hG1 hG2 α g w₀)) ∧
    rhoRate G hG1 hG2 α L < 1 := by
  let n : ℝ := (Fintype.card V : ℝ)
  let δ := invYSup G
  let γ := β * L / (L + β)
  let σ := sigmaW G hG1 hG2
  have hsum_pos : 0 < L + β := add_pos hL hβ
  have hγ_pos : 0 < γ := div_pos (mul_pos hβ hL) hsum_pos
  have h2γ_le : 2 * γ ≤ L + β := by
    dsimp [γ]
    rw [show 2 * (β * L / (L + β)) = (2 * β * L) / (L + β) by ring, div_le_iff₀ hsum_pos]
    nlinarith [sq_nonneg (L - β)]
  have hγα_le : γ * α ≤ 2 := by
    have hα_mul : α * (L + β) ≤ 2 := (le_div_iff₀ hsum_pos).mp hα1
    nlinarith
  have hstep : ∀ t : ℕ,
      avgErrorSeq (pushWeightMatrix G) α g w₀ (minimizer hβ hf_sc) (t + 1) ≤
        (1 - γ * α + (α * L * δ / n) *
            piNorm (stationaryDist G hG1 hG2)
              ((fun _ : V ↦ (1 : ℝ)) - n • stationaryDist G hG1 hG2) * σ ^ t) *
          avgErrorSeq (pushWeightMatrix G) α g w₀ (minimizer hβ hf_sc) t +
        (α * L * δ / n) * consensusErrorSeq G hG1 hG2 α g w₀ t +
        (α * L * δ / n) *
          piNorm (stationaryDist G hG1 hG2)
            ((fun _ : V ↦ (1 : ℝ)) - n • stationaryDist G hG1 hG2) *
          σ ^ t * ‖minimizer hβ hf_sc‖ := by
    intro t
    have h := norm_avgVec_wSeq_succ_sub_le_avg hG1 hG2 hβ hL hα0 hα1 hf_smooth hf_sc w₀ t
    have hkron : piKronNorm (stationaryDist G hG1 hG2)
        (kronAct (limitMatrix (stationaryDist G hG1 hG2))
          (wSeq (pushWeightMatrix G) α g w₀ t) -
          wSeq (pushWeightMatrix G) α g w₀ t) =
        consensusErrorSeq G hG1 hG2 α g w₀ t := by
      rw [kronAct_limitMatrix, piKronNorm_comm_sub]
      rfl
    dsimp only [avgErrorSeq, n, δ, γ, σ] at h ⊢
    rwa [hkron] at h
  exact coupled_boundedness_of_one_step hG1 hG2 hL hγ_pos hα0 hγα_le hf_smooth w₀
    (minimizer hβ hf_sc) hstep hα2 ht₀

/-- Aggregate radius parameter $\bar R = L \mathbf{D}_1 R + \mathbf{D}_2$ (`\label{thm-2-5}`,
line 529). -/
noncomputable def barRadius [DecidableEq V] (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (L R : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  L * constD1 G hG1 hG2 * R + constD2 G hG1 hG2 L g wStar

theorem barRadius_def [DecidableEq V] (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (L R : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) :
    barRadius G hG1 hG2 L R g wStar =
      L * constD1 G hG1 hG2 * R + constD2 G hG1 hG2 L g wStar := rfl

private lemma stepsize_div_avg_eq {n L β : ℝ} (hn : 0 < n) (hL : 0 < L) (hβ : 0 < β) :
    2 / (L + β / n) = 2 * n / (n * L + β) := by
  have hne : n ≠ 0 := hn.ne'
  have hden1 : L + β / n ≠ 0 := (add_pos hL (div_pos hβ hn)).ne'
  have hden2 : n * L + β ≠ 0 := (add_pos (mul_pos hn hL) hβ).ne'
  field_simp

private lemma harmonic_rate_avg_eq {n L β : ℝ} (hn : 0 < n) (hL : 0 < L) (hβ : 0 < β) :
    (β / n) * L / (L + β / n) = β * L / (n * L + β) := by
  have hne : n ≠ 0 := hn.ne'
  have hden1 : L + β / n ≠ 0 := (add_pos hL (div_pos hβ hn)).ne'
  have hden2 : n * L + β ≠ 0 := (add_pos (mul_pos hn hL) hβ).ne'
  field_simp

private lemma harmonic_mul_le_one {L β α : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hα1 : α ≤ 2 / (L + β)) : (β * L / (L + β)) * α ≤ 1 := by
  have hsum : 0 < L + β := add_pos hL hβ
  have hγ_pos : 0 < β * L / (L + β) := div_pos (mul_pos hβ hL) hsum
  have h2 : 2 * (β * L / (L + β)) ≤ L + β := by
    rw [show 2 * (β * L / (L + β)) = (2 * β * L) / (L + β) by ring, div_le_iff₀ hsum]
    nlinarith [sq_nonneg (L - β)]
  calc (β * L / (L + β)) * α
      ≤ (β * L / (L + β)) * (2 / (L + β)) := mul_le_mul_of_nonneg_left hα1 hγ_pos.le
    _ = (2 * (β * L / (L + β))) / (L + β) := by ring
    _ ≤ 1 := (div_le_one hsum).mpr h2

private lemma total_to_avg_bridge [Nonempty V] {β L α : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hα1 : α ≤ 2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) * L + β))
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_sc : StrongConvexOn univ β (totalObjective f)) :
    let n : ℝ := (Fintype.card V : ℝ)
    ∃ hβn : 0 < β / n, ∃ hsc_avg : StrongConvexOn univ (β / n) (avgObjective f),
      α ≤ 2 / (L + β / n) ∧
      ((β / n) * L / (L + β / n) = β * L / (n * L + β)) ∧
      minimizer hβn hsc_avg = minimizer hβ hf_sc := by
  intro n
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hβn : 0 < β / n := div_pos hβ hn_pos
  have hsc_avg : StrongConvexOn univ (β / n) (avgObjective f) :=
    strongConvexOn_avgObjective_of_totalObjective hf_sc
  have hα1_avg : α ≤ 2 / (L + β / n) := by rwa [stepsize_div_avg_eq hn_pos hL hβ]
  have hγ_eq := harmonic_rate_avg_eq hn_pos hL hβ
  have hmin_eq : minimizer hβn hsc_avg = minimizer hβ hf_sc :=
    eq_minimizer_of_isMinOn hβ hf_sc
      ((isMinOn_avgObjective_iff_totalObjective _).mp (minimizer_isMinOn hβn hsc_avg))
  exact ⟨hβn, hsc_avg, hα1_avg, hγ_eq, hmin_eq⟩

/-- Uniform boundedness and tail invariant box (`\label{thm-2-10}` / `\eqref{eq-4-20}`, repaired
unnormalized-sum convention $f = \sum_{i \in V} f_i$ from `\eqref{goal}`,
$\gamma_n = \frac{\beta L}{n L + \beta}$): under `(G1)`, `(G2)`, `(F1)`, `(F2)` on
`totalObjective f`, and stepsize conditions $\alpha \le \frac{2 n}{n L + \beta}$ and
`\eqref{eq-4-20}` with $b_n = \frac{n \gamma_n}{4 L \delta}$, both $\{A_t\}$ and $\{B_t\}$ satisfy
$A_t \le R$, $B_t \le b_n R$ for $t \ge t_0$ and are globally bounded above. -/
theorem uniform_bounded_total [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G)
    {β L α : ℝ} (hβ : 0 < β) (hL : 0 < L) (hα0 : 0 < α)
    (hα1 : α ≤ 2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) * L + β))
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_smooth : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    (hf_sc : StrongConvexOn univ β (totalObjective f))
    (hα2 :
      let n : ℝ := (Fintype.card V : ℝ)
      let δ := invYSup G
      let γ_n := β * L / (n * L + β)
      let b_n := n * γ_n / (4 * L * δ)
      let σ := sigmaW G hG1 hG2
      α * L * σ * (δ * b_n + constD1 G hG1 hG2) < b_n * (1 - σ))
    (w₀ : V → EuclideanSpace ℝ (Fin d))
    {t₀ : ℕ}
    (ht₀ : (L * invYSup G / (Fintype.card V : ℝ)) *
      piNorm (stationaryDist G hG1 hG2)
        ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
      (sigmaW G hG1 hG2) ^ t₀ ≤ (β * L / ((Fintype.card V : ℝ) * L + β)) / 2) :
    let n : ℝ := (Fintype.card V : ℝ)
    let δ := invYSup G
    let γ_n := β * L / (n * L + β)
    let b_n := n * γ_n / (4 * L * δ)
    let wStar := minimizer hβ hf_sc
    let R := invariantRadius G hG1 hG2 L γ_n α g w₀ wStar t₀
    (∀ t ≥ t₀, avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t ≤ R ∧
      consensusErrorSeq G hG1 hG2 α g w₀ t ≤ b_n * R) ∧
    (∃ M_A : ℝ, ∀ t : ℕ, avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t ≤ M_A) ∧
    BddAbove (Set.range (avgErrorSeq (pushWeightMatrix G) α g w₀ wStar)) ∧
    BddAbove (Set.range (consensusErrorSeq G hG1 hG2 α g w₀)) ∧
    rhoRate G hG1 hG2 α L < 1 := by
  obtain ⟨hβn, hsc_avg, hα1_avg, hγ_eq, hmin_eq⟩ := total_to_avg_bridge hβ hL hα1 hf_sc
  have ht₀_avg : (L * invYSup G / (Fintype.card V : ℝ)) *
      piNorm (stationaryDist G hG1 hG2)
        ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
      (sigmaW G hG1 hG2) ^ t₀ ≤
      ((β / (Fintype.card V : ℝ)) * L / (L + β / (Fintype.card V : ℝ))) / 2 := by
    rwa [hγ_eq]
  have hα2_avg :
      let n : ℝ := (Fintype.card V : ℝ)
      let δ := invYSup G
      let γ := (β / n) * L / (L + β / n)
      let b := n * γ / (4 * L * δ)
      let σ := sigmaW G hG1 hG2
      α * L * σ * (δ * b + constD1 G hG1 hG2) < b * (1 - σ) := by
    simpa only [hγ_eq] using hα2
  have hres := uniform_bounded_avg hG1 hG2 hβn hL hα0 hα1_avg hf_smooth hsc_avg hα2_avg w₀ ht₀_avg
  simpa only [hγ_eq, hmin_eq] using hres

/-- Exact equivalence between the division-free stepsize bound and the literal fraction
`\eqref{eq-4-20}` whenever `0 < sigmaW G hG1 hG2`. -/
theorem stepsize_bound_iff_lt_div [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G)
    {L b α : ℝ} (hL : 0 < L) (hb : 0 < b)
    (hσ : 0 < sigmaW G hG1 hG2) :
    let σ := sigmaW G hG1 hG2
    let δ := invYSup G
    α * L * σ * (δ * b + constD1 G hG1 hG2) < b * (1 - σ) ↔
      α < b * (1 - σ) / (L * σ * (δ * b + constD1 G hG1 hG2)) := by
  intro σ δ
  have hδ_pos : 0 < δ := invYSup_pos hG1 hG2
  have hD1_pos : 0 < constD1 G hG1 hG2 := constD1_pos hG1 hG2
  have hden : 0 < L * σ * (δ * b + constD1 G hG1 hG2) := by positivity
  rw [lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-! ### Section 8: Exponential convergence estimates -/

private theorem convergence_estimates_of_one_step [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G)
    {L γ α R : ℝ} (hL : 0 < L) (hγ : 0 < γ) (hα0 : 0 < α) (hγα_le_one : γ * α ≤ 1)
    (hR : 0 ≤ R) (hρ_lt : rhoRate G hG1 hG2 α L < 1)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_smooth : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d))
    (hA_bdd : ∀ t : ℕ, avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t ≤ R)
    (hA_one_step : ∀ t : ℕ,
      avgErrorSeq (pushWeightMatrix G) α g w₀ wStar (t + 1) ≤
        (1 - γ * α + (α * L * invYSup G / (Fintype.card V : ℝ)) *
            piNorm (stationaryDist G hG1 hG2)
              ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
            (sigmaW G hG1 hG2) ^ t) *
          avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t +
        (α * L * invYSup G / (Fintype.card V : ℝ)) *
          consensusErrorSeq G hG1 hG2 α g w₀ t +
        (α * L * invYSup G / (Fintype.card V : ℝ)) *
          piNorm (stationaryDist G hG1 hG2)
            ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
          (sigmaW G hG1 hG2) ^ t * ‖wStar‖) (t : ℕ) :
    let barR := barRadius G hG1 hG2 L R g wStar
    consensusErrorSeq G hG1 hG2 α g w₀ t ≤
      (rhoRate G hG1 hG2 α L) ^ t * consensusErrorSeq G hG1 hG2 α g w₀ 0 +
        α * sigmaW G hG1 hG2 * barR / (1 - rhoRate G hG1 hG2 α L) ∧
    avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t ≤
      (1 - γ * α) ^ t * avgErrorSeq (pushWeightMatrix G) α g w₀ wStar 0 +
        (α * L * invYSup G / (Fintype.card V : ℝ)) *
          consensusErrorSeq G hG1 hG2 α g w₀ 0 * (t : ℝ) *
          (max (1 - γ * α) (rhoRate G hG1 hG2 α L)) ^ (t - 1) +
        (α * L * invYSup G / (Fintype.card V : ℝ)) *
          piNorm (stationaryDist G hG1 hG2)
            ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
          (‖wStar‖ + R) * (t : ℝ) *
          (max (1 - γ * α) (sigmaW G hG1 hG2)) ^ (t - 1) +
        (α * L * invYSup G / ((Fintype.card V : ℝ) * γ)) *
          (sigmaW G hG1 hG2 * barR / (1 - rhoRate G hG1 hG2 α L)) := by
  intro barR
  let n : ℝ := (Fintype.card V : ℝ)
  let π := stationaryDist G hG1 hG2
  let δ := invYSup G
  let σ := sigmaW G hG1 hG2
  let ρ := rhoRate G hG1 hG2 α L
  let A := avgErrorSeq (pushWeightMatrix G) α g w₀ wStar
  let B := consensusErrorSeq G hG1 hG2 α g w₀
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hδ_pos : 0 < δ := invYSup_pos hG1 hG2
  have hσ_nn : 0 ≤ σ := sigmaW_nonneg hG1 hG2
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ, rhoRate]; positivity
  have h1_sub_ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hD1_pos : 0 < constD1 G hG1 hG2 := constD1_pos hG1 hG2
  have hD2_nn : 0 ≤ constD2 G hG1 hG2 L g wStar := constD2_nonneg hG1 hG2 hL.le g wStar
  have hbarR_nn : 0 ≤ barR := by dsimp [barR, barRadius]; positivity
  have hB_rec : ∀ k : ℕ, B (k + 1) ≤ ρ * B k + α * σ * barR := by
    intro k
    have hstep := consensusErrorSeq_succ_le hG1 hG2 hL.le hα0.le hf_smooth w₀ wStar k
    have hAk : A k ≤ R := hA_bdd k
    have hm := mul_le_mul_of_nonneg_left hAk
      (show 0 ≤ σ * (α * L) * constD1 G hG1 hG2 by positivity)
    dsimp only [A, B, ρ, σ, barR, barRadius] at hstep hm ⊢
    linarith
  have hB_bound : ∀ k : ℕ, B k ≤ ρ ^ k * B 0 + α * σ * barR / (1 - ρ) := fun k ↦
    affine_recurrence_le_div hρ_nn hρ_lt (by positivity) hB_rec k
  have hB_t := hB_bound t
  let c₀ : ℝ := α ^ 2 * (L * δ / n) * (σ * barR / (1 - ρ))
  let c₁ : ℝ := (α * L * δ / n) * B 0
  let c₂ : ℝ := (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (‖wStar‖ + R)
  have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hc₁_nn : 0 ≤ c₁ := by
    dsimp [c₁, B, consensusErrorSeq]
    exact mul_nonneg (by positivity) (piKronNorm_nonneg _ _)
  have hc₂_nn : 0 ≤ c₂ := by
    dsimp [c₂]
    exact mul_nonneg (mul_nonneg (by positivity) (piNorm_nonneg _ _))
      (add_nonneg (norm_nonneg _) hR)
  have hA_rec : ∀ k : ℕ, A (k + 1) ≤ (1 - γ * α) * A k + c₀ + c₁ * ρ ^ k + c₂ * σ ^ k := by
    intro k
    have hstep : A (k + 1) ≤
        (1 - γ * α + (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * σ ^ k) * A k +
          (α * L * δ / n) * B k +
          (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * σ ^ k * ‖wStar‖ :=
      hA_one_step k
    have hBk := hB_bound k
    have hAk : A k ≤ R := hA_bdd k
    have hmB := mul_le_mul_of_nonneg_left hBk (show 0 ≤ α * L * δ / n by positivity)
    have hmA := mul_le_mul_of_nonneg_left hAk
      (show 0 ≤ (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * σ ^ k from
        mul_nonneg (mul_nonneg (by positivity) (piNorm_nonneg _ _)) (pow_nonneg hσ_nn k))
    have hcalc : (1 - γ * α + (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * σ ^ k) *
          A k +
        (α * L * δ / n) * (ρ ^ k * B 0 + α * σ * barR / (1 - ρ)) +
        (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * σ ^ k * ‖wStar‖ ≤
        (1 - γ * α) * A k + c₀ + c₁ * ρ ^ k + c₂ * σ ^ k := by
      have hid : (α * L * δ / n) * (ρ ^ k * B 0 + α * σ * barR / (1 - ρ)) =
          c₁ * ρ ^ k + c₀ := by
        dsimp only [c₀, c₁]
        ring
      have hid2 : (1 - γ * α + (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * σ ^ k) *
            A k +
          (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * σ ^ k * ‖wStar‖ ≤
          (1 - γ * α) * A k + c₂ * σ ^ k := by
        dsimp only [c₂]
        linarith
      linarith
    linarith
  have hγα_pos : 0 < γ * α := mul_pos hγ hα0
  have hr₀0 : 0 ≤ 1 - γ * α := sub_nonneg.mpr hγα_le_one
  have hr₀1 : 1 - γ * α < 1 := sub_lt_self 1 hγα_pos
  have hA_multi := multi_exp_forced_recurrence_le
    hr₀0 hr₀1 hρ_nn hσ_nn hc₀_nn hc₁_nn hc₂_nn hA_rec t
  have hc₀_div : c₀ / (1 - (1 - γ * α)) = (α * L * δ / (n * γ)) * (σ * barR / (1 - ρ)) := by
    dsimp only [c₀]
    have hα_ne : α ≠ 0 := hα0.ne'
    have hγ_ne : γ ≠ 0 := hγ.ne'
    have hn_ne : n ≠ 0 := hn_pos.ne'
    have h1 : 1 - (1 - γ * α) = γ * α := by ring
    rw [h1]
    field_simp
  refine ⟨hB_t, ?_⟩
  rw [hc₀_div] at hA_multi
  dsimp only [c₁, c₂] at hA_multi
  linarith

/-- Exponential convergence estimates (`\label{thm-2-5}` / `\eqref{eq-2-16}`, normalized-objective
convention $f_{\mathrm{avg}} = \frac{1}{n} \sum_{i = 1}^n f_i$,
$\gamma = \frac{\beta L}{L + \beta}$):
under `(G1)`, `(G2)`, `(F1)`, `(F2)` on `avgObjective f`, $\alpha \in (0, \frac{2}{L + \beta}]$,
$\rho = \sigma_W (1 + \alpha L \delta) < 1$, and uniform bound $A_t \le R$ (`R ≥ 0`), both
`\eqref{eq-2-16}` for $B_t$ and the exponential-decay + $O(\alpha / (1 - \rho))$ bound for $A_t$
hold for every $t \in \mathbb{N}$. -/
theorem convergence_estimates_avg [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G)
    {β L α R : ℝ} (hβ : 0 < β) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 2 / (L + β))
    (hR : 0 ≤ R) (hρ_lt : rhoRate G hG1 hG2 α L < 1)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_smooth : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    (hf_sc : StrongConvexOn univ β (avgObjective f))
    (w₀ : V → EuclideanSpace ℝ (Fin d))
    (hA_bdd : ∀ t : ℕ, avgErrorSeq (pushWeightMatrix G) α g w₀ (minimizer hβ hf_sc) t ≤ R)
    (t : ℕ) :
    let γ := β * L / (L + β)
    let wStar := minimizer hβ hf_sc
    let barR := barRadius G hG1 hG2 L R g wStar
    let A := avgErrorSeq (pushWeightMatrix G) α g w₀ wStar
    let B := consensusErrorSeq G hG1 hG2 α g w₀
    B t ≤ (rhoRate G hG1 hG2 α L) ^ t * B 0 +
        α * sigmaW G hG1 hG2 * barR / (1 - rhoRate G hG1 hG2 α L) ∧
    A t ≤ (1 - γ * α) ^ t * A 0 +
      (α * L * invYSup G / (Fintype.card V : ℝ)) * B 0 * (t : ℝ) *
        (max (1 - γ * α) (rhoRate G hG1 hG2 α L)) ^ (t - 1) +
      (α * L * invYSup G / (Fintype.card V : ℝ)) *
        piNorm (stationaryDist G hG1 hG2)
          ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
        (‖wStar‖ + R) * (t : ℝ) * (max (1 - γ * α) (sigmaW G hG1 hG2)) ^ (t - 1) +
      (α * L * invYSup G / ((Fintype.card V : ℝ) * γ)) *
        (sigmaW G hG1 hG2 * barR / (1 - rhoRate G hG1 hG2 α L)) := by
  let γ := β * L / (L + β)
  have hγ_pos : 0 < γ := div_pos (mul_pos hβ hL) (add_pos hL hβ)
  have hγα_le_one : γ * α ≤ 1 := harmonic_mul_le_one hβ hL hα1
  have hstep : ∀ k : ℕ,
      avgErrorSeq (pushWeightMatrix G) α g w₀ (minimizer hβ hf_sc) (k + 1) ≤
        (1 - γ * α + (α * L * invYSup G / (Fintype.card V : ℝ)) *
            piNorm (stationaryDist G hG1 hG2)
              ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
            (sigmaW G hG1 hG2) ^ k) *
          avgErrorSeq (pushWeightMatrix G) α g w₀ (minimizer hβ hf_sc) k +
        (α * L * invYSup G / (Fintype.card V : ℝ)) *
          consensusErrorSeq G hG1 hG2 α g w₀ k +
        (α * L * invYSup G / (Fintype.card V : ℝ)) *
          piNorm (stationaryDist G hG1 hG2)
            ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
          (sigmaW G hG1 hG2) ^ k * ‖minimizer hβ hf_sc‖ := by
    intro k
    have h := norm_avgVec_wSeq_succ_sub_le_avg hG1 hG2 hβ hL hα0 hα1 hf_smooth hf_sc w₀ k
    have hkron : piKronNorm (stationaryDist G hG1 hG2)
        (kronAct (limitMatrix (stationaryDist G hG1 hG2))
          (wSeq (pushWeightMatrix G) α g w₀ k) -
          wSeq (pushWeightMatrix G) α g w₀ k) =
        consensusErrorSeq G hG1 hG2 α g w₀ k := by
      rw [kronAct_limitMatrix, piKronNorm_comm_sub]
      rfl
    dsimp only [avgErrorSeq, γ] at h ⊢
    rwa [hkron] at h
  exact convergence_estimates_of_one_step hG1 hG2 hL hγ_pos hα0 hγα_le_one hR hρ_lt
    hf_smooth w₀ (minimizer hβ hf_sc) hA_bdd hstep t

/-- Exponential convergence estimates (`\label{thm-2-5}` / `\eqref{eq-2-16}`, repaired
unnormalized-sum convention $f = \sum_{i \in V} f_i$ from `\eqref{goal}`,
$\gamma_n = \frac{\beta L}{n L + \beta}$): under `(G1)`, `(G2)`, `(F1)`, `(F2)` on
`totalObjective f`, $\alpha \in (0, \frac{2 n}{n L + \beta}]$, $\rho < 1$, and uniform bound
$A_t \le R$ (`R ≥ 0`), both `\eqref{eq-2-16}` and the $A_t$ convergence bound hold for all
$t \in \mathbb{N}$. -/
theorem convergence_estimates_total [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G)
    {β L α R : ℝ} (hβ : 0 < β) (hL : 0 < L) (hα0 : 0 < α)
    (hα1 : α ≤ 2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) * L + β))
    (hR : 0 ≤ R) (hρ_lt : rhoRate G hG1 hG2 α L < 1)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_smooth : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    (hf_sc : StrongConvexOn univ β (totalObjective f))
    (w₀ : V → EuclideanSpace ℝ (Fin d))
    (hA_bdd : ∀ t : ℕ, avgErrorSeq (pushWeightMatrix G) α g w₀ (minimizer hβ hf_sc) t ≤ R)
    (t : ℕ) :
    let γ_n := β * L / ((Fintype.card V : ℝ) * L + β)
    let wStar := minimizer hβ hf_sc
    let barR := barRadius G hG1 hG2 L R g wStar
    let A := avgErrorSeq (pushWeightMatrix G) α g w₀ wStar
    let B := consensusErrorSeq G hG1 hG2 α g w₀
    B t ≤ (rhoRate G hG1 hG2 α L) ^ t * B 0 +
        α * sigmaW G hG1 hG2 * barR / (1 - rhoRate G hG1 hG2 α L) ∧
    A t ≤ (1 - γ_n * α) ^ t * A 0 +
      (α * L * invYSup G / (Fintype.card V : ℝ)) * B 0 * (t : ℝ) *
        (max (1 - γ_n * α) (rhoRate G hG1 hG2 α L)) ^ (t - 1) +
      (α * L * invYSup G / (Fintype.card V : ℝ)) *
        piNorm (stationaryDist G hG1 hG2)
          ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
        (‖wStar‖ + R) * (t : ℝ) * (max (1 - γ_n * α) (sigmaW G hG1 hG2)) ^ (t - 1) +
      (α * L * invYSup G / ((Fintype.card V : ℝ) * γ_n)) *
        (sigmaW G hG1 hG2 * barR / (1 - rhoRate G hG1 hG2 α L)) := by
  obtain ⟨hβn, hsc_avg, hα1_avg, hγ_eq, hmin_eq⟩ := total_to_avg_bridge hβ hL hα1 hf_sc
  have hA_bdd_avg : ∀ k : ℕ,
      avgErrorSeq (pushWeightMatrix G) α g w₀ (minimizer hβn hsc_avg) k ≤ R := by
    simpa only [hmin_eq] using hA_bdd
  have hres := convergence_estimates_avg hG1 hG2 hβn hL hα0 hα1_avg hR hρ_lt hf_smooth hsc_avg
    w₀ hA_bdd_avg t
  simpa only [hγ_eq, hmin_eq] using hres

/-! ### End-to-end convergence to an $O(\alpha / (1 - \rho))$-ball around $n\pi \otimes w_*$ -/

/-- End-to-end exponential convergence of the gradient-push algorithm (combining
`exists_tail_threshold`, and `\eqref{eq-2-15}`, normalized
objective $f_{\mathrm{avg}}$): under `(G1)`, `(G2)`, `(F1)`, `(F2)` on `avgObjective f`, and
stepsize conditions `\eqref{eq-4-20}`, there exists a global radius $R \ge 0$ such that
$\rho < 1$ and $\|w(t) - n\pi \otimes w_*\|_{\pi \otimes 1_d}$ converges exponentially fast to an
explicit $O(\alpha / (1 - \rho))$ neighborhood of $0$ (`limsup` bounded by
$C \alpha / (1 - \rho)$). -/
theorem full_gradient_push_convergence_avg [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G)
    {β L α : ℝ} (hβ : 0 < β) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 2 / (L + β))
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_smooth : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    (hf_sc : StrongConvexOn univ β (avgObjective f))
    (hα2 :
      let n : ℝ := (Fintype.card V : ℝ)
      let δ := invYSup G
      let γ := β * L / (L + β)
      let b := n * γ / (4 * L * δ)
      let σ := sigmaW G hG1 hG2
      α * L * σ * (δ * b + constD1 G hG1 hG2) < b * (1 - σ))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) :
    let γ := β * L / (L + β)
    let wStar := minimizer hβ hf_sc
    let w := wSeq (pushWeightMatrix G) α g w₀
    rhoRate G hG1 hG2 α L < 1 ∧ ∃ R ≥ 0,
      let barR := barRadius G hG1 hG2 L R g wStar
      ∃ E_tr : ℕ → ℝ, Tendsto E_tr atTop (nhds 0) ∧
        ∀ t : ℕ,
          piKronNorm (stationaryDist G hG1 hG2)
              (w t - kronTensor ((Fintype.card V : ℝ) • stationaryDist G hG1 hG2) wStar) ≤
            E_tr t +
              α * (sigmaW G hG1 hG2 * barR * (1 + L * invYSup G / γ)) /
                (1 - rhoRate G hG1 hG2 α L) := by
  intro γ wStar w
  let n : ℝ := (Fintype.card V : ℝ)
  let π := stationaryDist G hG1 hG2
  let δ := invYSup G
  let σ := sigmaW G hG1 hG2
  let ρ := rhoRate G hG1 hG2 α L
  have hγ_pos : 0 < γ := div_pos (mul_pos hβ hL) (add_pos hL hβ)
  obtain ⟨t₀, ht₀⟩ := exists_tail_threshold hG1 hG2 (L := L) hγ_pos
  have hub := uniform_bounded_avg hG1 hG2 hβ hL hα0 hα1 hf_smooth hf_sc
    hα2 w₀ (ht₀ t₀ (le_refl t₀))
  obtain ⟨-, ⟨M_A, hM_A⟩, -, -, hρ_lt⟩ := hub
  let R : ℝ := max 0 M_A
  have hR_nn : 0 ≤ R := le_max_left 0 M_A
  have hA_bdd : ∀ t : ℕ, avgErrorSeq (pushWeightMatrix G) α g w₀ wStar t ≤ R :=
    fun t ↦ (hM_A t).trans (le_max_right 0 M_A)
  refine ⟨hρ_lt, R, hR_nn, ?_⟩
  intro barR
  let A := avgErrorSeq (pushWeightMatrix G) α g w₀ wStar
  let B := consensusErrorSeq G hG1 hG2 α g w₀
  let E_tr : ℕ → ℝ := fun t ↦
    ρ ^ t * B 0 +
      n * ((1 - γ * α) ^ t * A 0 +
        (α * L * δ / n) * B 0 * (t : ℝ) * (max (1 - γ * α) ρ) ^ (t - 1) +
        (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (‖wStar‖ + R) *
          (t : ℝ) * (max (1 - γ * α) σ) ^ (t - 1))
  have hpow_lim : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      Tendsto (fun t : ℕ ↦ (t : ℝ) * r ^ (t - 1)) atTop (nhds 0) := by
    intro r hr0 hr1
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have h2 := tendsto_self_mul_const_pow_of_lt_one hr0 hr1
    have hshift : Tendsto (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) * r ^ t) atTop (nhds 0) := by
      have hs : Tendsto (fun t : ℕ ↦ (t : ℝ) * r ^ t + r ^ t) atTop (nhds 0) := by
        simpa only [add_zero] using h2.add h1
      exact hs.congr fun t ↦ by push_cast; ring
    exact (tendsto_add_atTop_iff_nat 1).mp (by simpa only [Nat.add_sub_cancel] using hshift)
  have hγα_le_one : γ * α ≤ 1 := harmonic_mul_le_one hβ hL hα1
  have hr₀_nn : 0 ≤ 1 - γ * α := sub_nonneg.mpr hγα_le_one
  have hr₀_lt : 1 - γ * α < 1 := sub_lt_self 1 (mul_pos hγ_pos hα0)
  have hσ_nn : 0 ≤ σ := sigmaW_nonneg hG1 hG2
  have hσ_lt : σ < 1 := sigmaW_lt_one hG1 hG2
  have hδ_pos : 0 < δ := invYSup_pos hG1 hG2
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ, rhoRate]; positivity
  have hlim_B0 : Tendsto (fun t : ℕ ↦ ρ ^ t * B 0) atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const (B 0)
  have hlim_A0 : Tendsto (fun t : ℕ ↦ (1 - γ * α) ^ t * A 0) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀_nn hr₀_lt).mul_const (A 0)
  have hlim_m1 : Tendsto (fun t : ℕ ↦
      (α * L * δ / n) * B 0 * (t : ℝ) * (max (1 - γ * α) ρ) ^ (t - 1)) atTop (nhds 0) := by
    have hm := hpow_lim (hr₀_nn.trans (le_max_left _ _)) (max_lt hr₀_lt hρ_lt)
    have hc : Tendsto (fun t : ℕ ↦ ((α * L * δ / n) * B 0) *
        ((t : ℝ) * (max (1 - γ * α) ρ) ^ (t - 1))) atTop (nhds 0) := by
      simpa only [mul_zero] using hm.const_mul _
    exact hc.congr fun t ↦ by ring
  have hlim_m2 : Tendsto (fun t : ℕ ↦
      (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (‖wStar‖ + R) *
        (t : ℝ) * (max (1 - γ * α) σ) ^ (t - 1)) atTop (nhds 0) := by
    have hm := hpow_lim (hr₀_nn.trans (le_max_left _ _)) (max_lt hr₀_lt hσ_lt)
    have hc : Tendsto (fun t : ℕ ↦
        ((α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (‖wStar‖ + R)) *
          ((t : ℝ) * (max (1 - γ * α) σ) ^ (t - 1))) atTop (nhds 0) := by
      simpa only [mul_zero] using hm.const_mul _
    exact hc.congr fun t ↦ by ring
  have hE_lim : Tendsto E_tr atTop (nhds 0) := by
    have hinner : Tendsto (fun t : ℕ ↦
        (1 - γ * α) ^ t * A 0 +
          (α * L * δ / n) * B 0 * (t : ℝ) * (max (1 - γ * α) ρ) ^ (t - 1) +
          (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (‖wStar‖ + R) *
            (t : ℝ) * (max (1 - γ * α) σ) ^ (t - 1)) atTop (nhds 0) := by
      simpa only [add_zero] using (hlim_A0.add hlim_m1).add hlim_m2
    have hmul_n : Tendsto (fun t : ℕ ↦ n * (
        (1 - γ * α) ^ t * A 0 +
          (α * L * δ / n) * B 0 * (t : ℝ) * (max (1 - γ * α) ρ) ^ (t - 1) +
          (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (‖wStar‖ + R) *
            (t : ℝ) * (max (1 - γ * α) σ) ^ (t - 1))) atTop (nhds 0) := by
      simpa only [mul_zero] using hinner.const_mul n
    simpa only [E_tr, add_zero] using hlim_B0.add hmul_n
  refine ⟨E_tr, hE_lim, fun t ↦ ?_⟩
  obtain ⟨hπ, hπ_sum, -⟩ := stationaryDist_spec hG1 hG2
  have hdec : piKronNorm π (w t - kronTensor (n • π) wStar) ≤ B t + n * A t :=
    piKronNorm_sub_kronTensor_le hπ hπ_sum (w t) wStar
  obtain ⟨hBt_raw, hAt_raw⟩ := convergence_estimates_avg hG1 hG2 hβ hL hα0 hα1 hR_nn hρ_lt
    hf_smooth hf_sc w₀ hA_bdd t
  have hBt : B t ≤ ρ ^ t * B 0 + α * σ * barR / (1 - ρ) := hBt_raw
  have hAt : A t ≤ (1 - γ * α) ^ t * A 0 +
      (α * L * δ / n) * B 0 * (t : ℝ) * (max (1 - γ * α) ρ) ^ (t - 1) +
      (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (‖wStar‖ + R) *
        (t : ℝ) * (max (1 - γ * α) σ) ^ (t - 1) +
      (α * L * δ / (n * γ)) * (σ * barR / (1 - ρ)) := hAt_raw
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_At := mul_le_mul_of_nonneg_left hAt hn_pos.le
  have hconst_id : α * σ * barR / (1 - ρ) +
      n * ((α * L * δ / (n * γ)) * (σ * barR / (1 - ρ))) =
      α * (σ * barR * (1 + L * δ / γ)) / (1 - ρ) := by
    have hn_ne : n ≠ 0 := hn_pos.ne'
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    have hρ_ne : 1 - ρ ≠ 0 := (sub_pos.mpr hρ_lt).ne'
    field_simp
  dsimp only [E_tr]
  linarith

/-- End-to-end exponential convergence of the gradient-push algorithm for the unnormalized total
objective $f = \sum_{i \in V} f_i$ (`\eqref{goal}`, with repaired rate
$\gamma_n = \frac{\beta L}{n L + \beta}$). -/
theorem full_gradient_push_convergence_total [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G)
    {β L α : ℝ} (hβ : 0 < β) (hL : 0 < L) (hα0 : 0 < α)
    (hα1 : α ≤ 2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) * L + β))
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_smooth : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    (hf_sc : StrongConvexOn univ β (totalObjective f))
    (hα2 :
      let n : ℝ := (Fintype.card V : ℝ)
      let δ := invYSup G
      let γ_n := β * L / (n * L + β)
      let b_n := n * γ_n / (4 * L * δ)
      let σ := sigmaW G hG1 hG2
      α * L * σ * (δ * b_n + constD1 G hG1 hG2) < b_n * (1 - σ))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) :
    let γ_n := β * L / ((Fintype.card V : ℝ) * L + β)
    let wStar := minimizer hβ hf_sc
    let w := wSeq (pushWeightMatrix G) α g w₀
    rhoRate G hG1 hG2 α L < 1 ∧ ∃ R ≥ 0,
      let barR := barRadius G hG1 hG2 L R g wStar
      ∃ E_tr : ℕ → ℝ, Tendsto E_tr atTop (nhds 0) ∧
        ∀ t : ℕ,
          piKronNorm (stationaryDist G hG1 hG2)
              (w t - kronTensor ((Fintype.card V : ℝ) • stationaryDist G hG1 hG2) wStar) ≤
            E_tr t +
              α * (sigmaW G hG1 hG2 * barR * (1 + L * invYSup G / γ_n)) /
                (1 - rhoRate G hG1 hG2 α L) := by
  obtain ⟨hβn, hsc_avg, hα1_avg, hγ_eq, hmin_eq⟩ := total_to_avg_bridge hβ hL hα1 hf_sc
  have hα2_avg :
      let n : ℝ := (Fintype.card V : ℝ)
      let δ := invYSup G
      let γ := (β / n) * L / (L + β / n)
      let b := n * γ / (4 * L * δ)
      let σ := sigmaW G hG1 hG2
      α * L * σ * (δ * b + constD1 G hG1 hG2) < b * (1 - σ) := by
    simpa only [hγ_eq] using hα2
  have hres := full_gradient_push_convergence_avg hG1 hG2 hβn hL hα0 hα1_avg hf_smooth hsc_avg
    hα2_avg w₀
  simpa only [hγ_eq, hmin_eq] using hres

end MainConvergence

end Papers.arxiv_2302_08779
