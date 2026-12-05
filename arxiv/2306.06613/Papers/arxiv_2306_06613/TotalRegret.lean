/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Deepak Gouda, Hassan Naveed, Salil Kamath, "Parameter-free version of Adaptive Gradient Methods
for Strongly-Convex Functions", arXiv:2306.06613 (v1), https://arxiv.org/abs/2306.06613. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_06613.MetaRegret
public import Papers.arxiv_2306_06613.ExpertRegret

/-!
# Parameter-Free Total Regret Bound and Non-Vacuity / Errata Witnesses

Formalizes Section 5.4 of Gouda, Naveed, and Kamath (`arXiv:2306.06613v1`) in
`namespace Papers.«arxiv-2306.06613»`, proving the `O(d log T)` parameter-free total regret bound
for the coupled meta-expert algorithm on `lam`-strongly convex loss functions without requiring
knowledge of `lam` or `T` in the expert step size `α = 1` (valid for any `α ≥ 49 / 50`), together
with data-dependent bounds, algebraic counterexamples for Section 5.4 errata, and a concrete
non-degenerate quadratic witness on `EuclideanSpace ℝ (Fin 2)`:

1. **Grid-independent and data-dependent surrogate envelopes**:
   `Papers.«arxiv-2306.06613».totalSurrogateUpperBound`,
   `Papers.«arxiv-2306.06613».one_lt_totalSurrogateUpperBound`, and
   `Papers.«arxiv-2306.06613».regret_tradeoff_over_grid`.
2. **Main Total Regret Theorems (Section 5.4)**:
   `Papers.«arxiv-2306.06613».total_regret_data_dependent_bound` and
   `Papers.«arxiv-2306.06613».total_regret_bound`.
3. **Section 5.4 Errata Witnesses**:
   `Papers.«arxiv-2306.06613».total_regret_sec54_gamma_identity`,
   `Papers.«arxiv-2306.06613».not_total_regret_gamma_coeff_one`,
   `Papers.«arxiv-2306.06613».not_total_regret_missing_inv_eta`, and
   `Papers.«arxiv-2306.06613».not_literal_sec54_missing_inv_eta_rollout`.
4. **Non-degenerate intended-domain witness**:
   `Papers.«arxiv-2306.06613».nonvacuity_finTwo_quadratic_witness` on
   `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `total_regret.tex` (Section 5.4, Eqs. (5.4.1)–(5.4.9)):
  `Papers.«arxiv-2306.06613».totalSurrogateUpperBound`,
  `Papers.«arxiv-2306.06613».regret_tradeoff_over_grid`,
  `Papers.«arxiv-2306.06613».total_regret_data_dependent_bound`,
  `Papers.«arxiv-2306.06613».total_regret_bound`.
- `total_regret.tex` (Section 5.4 errata):
  `Papers.«arxiv-2306.06613».total_regret_sec54_gamma_identity`,
  `Papers.«arxiv-2306.06613».not_total_regret_gamma_coeff_one`,
  `Papers.«arxiv-2306.06613».not_total_regret_missing_inv_eta`,
  `Papers.«arxiv-2306.06613».not_literal_sec54_missing_inv_eta_rollout`.
-/

public section

namespace Papers.arxiv_2306_06613

open Filter Matrix Set
open scoped InnerProductSpace MatrixOrder Topology

/-! ### Grid-independent surrogate envelope and grid-selection tradeoff -/

section Tradeoff

/-- Grid-independent surrogate regret envelope
`A_T = 2 * log(√3 * ((1/2) * log_2 T + 3)) + (D^2 * d * δ)/(2 * α) +
  (α / 2) * d * log((T * (49 / (625 * D^2)) + δ) / δ)`. -/
noncomputable def totalSurrogateUpperBound (d T : ℕ) (D δ α : ℝ) : ℝ :=
  2 * Real.log (Real.sqrt 3 * ((1 / 2 : ℝ) * Real.logb 2 T + 3)) +
    (D ^ 2 * (d : ℝ) * δ) / (2 * α) +
    (α / 2) * (d : ℝ) * Real.log (((T : ℝ) * (49 / (625 * D ^ 2)) + δ) / δ)

/-- Definitional unfolding of `totalSurrogateUpperBound`. -/
theorem totalSurrogateUpperBound_def (d T : ℕ) (D δ α : ℝ) :
    totalSurrogateUpperBound d T D δ α =
      2 * Real.log (Real.sqrt 3 * ((1 / 2 : ℝ) * Real.logb 2 T + 3)) +
        (D ^ 2 * (d : ℝ) * δ) / (2 * α) +
        (α / 2) * (d : ℝ) * Real.log (((T : ℝ) * (49 / (625 * D ^ 2)) + δ) / δ) := by
  rfl

/-- Strict positivity `1 < totalSurrogateUpperBound d T D δ α` for `1 ≤ T` and `D, δ, α > 0`. -/
theorem one_lt_totalSurrogateUpperBound (d : ℕ) {T : ℕ} (hT : 1 ≤ T)
    {D δ α : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hα : 0 < α) :
    1 < totalSurrogateUpperBound d T D δ α := by
  rw [totalSurrogateUpperBound_def]
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.logb 2 T := by
    have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hT1
    positivity
  have hsqrt_ge : 1 ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hadd := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at hadd
    have hinv : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
    simpa using inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2) hinv
  have harg_gt : Real.exp (1 / 2 : ℝ) < Real.sqrt 3 * ((1 / 2 : ℝ) * Real.logb 2 T + 3) := by
    have hmul : 3 ≤ Real.sqrt 3 * ((1 / 2 : ℝ) * Real.logb 2 T + 3) := by
      nlinarith
    linarith
  have hlog_gt : 1 / 2 < Real.log (Real.sqrt 3 * ((1 / 2 : ℝ) * Real.logb 2 T + 3)) := by
    have hlt := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) harg_gt
    rwa [Real.log_exp] at hlt
  have hterm1 : 1 < 2 * Real.log (Real.sqrt 3 * ((1 / 2 : ℝ) * Real.logb 2 T + 3)) := by
    linarith
  have hterm2 : 0 ≤ (D ^ 2 * (d : ℝ) * δ) / (2 * α) := by positivity
  have hlog_arg : 1 ≤ ((T : ℝ) * (49 / (625 * D ^ 2)) + δ) / δ := by
    rw [le_div_iff₀ hδ]
    have h1 : 0 ≤ (T : ℝ) * (49 / (625 * D ^ 2)) := by positivity
    linarith
  have hterm3 : 0 ≤ (α / 2) * (d : ℝ) * Real.log (((T : ℝ) * (49 / (625 * D ^ 2)) + δ) / δ) :=
    mul_nonneg (by positivity) (Real.log_nonneg hlog_arg)
  linarith

/-- Grid-point tradeoff lemma: for `1 ≤ T`, `G, D, lam > 0`, `1 < A_T`, and
`0 ≤ V_T^S ≤ T * G^2 * D^2`, there exists a grid index `e : Fin (numExpertsGap T + 1)` such that
`A_T / expertEta G D e + expertEta G D e * V_T^S - (lam / (2 * G^2)) * V_T^S ≤
  (9 * G^2 / (2 * lam) + 10 * G * D) * A_T`. -/
theorem regret_tradeoff_over_grid {T : ℕ} (hT : 1 ≤ T) {G D lam A_T V_T_S : ℝ}
    (hG : 0 < G) (hD : 0 < D) (hlam : 0 < lam) (hAT : 1 < A_T)
    (hV_nn : 0 ≤ V_T_S) (hV_le : V_T_S ≤ (T : ℝ) * G ^ 2 * D ^ 2) :
    ∃ e : Fin (numExpertsGap T + 1),
      A_T / expertEta G D e + expertEta G D e * V_T_S - (lam / (2 * G ^ 2)) * V_T_S ≤
        (9 * G ^ 2 / (2 * lam) + 10 * G * D) * A_T := by
  by_cases hV_small : V_T_S ≤ 25 * G ^ 2 * D ^ 2 * A_T
  · let e₀ : Fin (numExpertsGap T + 1) := ⟨0, Nat.succ_pos _⟩
    refine ⟨e₀, ?_⟩
    have hη₀ : expertEta G D e₀ = 1 / (5 * G * D) := by
      simp [e₀, expertEta_def]
    rw [hη₀]
    have hdiv1 : A_T / (1 / (5 * G * D)) = 5 * G * D * A_T := by
      field_simp [hG.ne', hD.ne']
    have hdiv2 : (1 / (5 * G * D)) * V_T_S ≤ 5 * G * D * A_T := by
      calc
        (1 / (5 * G * D)) * V_T_S
            ≤ (1 / (5 * G * D)) * (25 * G ^ 2 * D ^ 2 * A_T) :=
          mul_le_mul_of_nonneg_left hV_small (by positivity)
        _ = 5 * G * D * A_T := by
          field_simp [hG.ne', hD.ne']
          ring
    have hneg_term : 0 ≤ (lam / (2 * G ^ 2)) * V_T_S := by positivity
    have hquad_term : 0 ≤ (9 * G ^ 2 / (2 * lam)) * A_T := by positivity
    linarith
  · push Not at hV_small
    have hV_pos : 0 < V_T_S := lt_of_le_of_lt (by positivity) hV_small
    have hAT_pos : 0 < A_T := lt_trans zero_lt_one hAT
    let ηhat : ℝ := Real.sqrt (A_T / V_T_S)
    have hηhat_pos : 0 < ηhat := Real.sqrt_pos.mpr (div_pos hAT_pos hV_pos)
    have hhigh : ηhat ≤ expertEta G D 0 := by
      have hsq : A_T / V_T_S ≤ (1 / (5 * G * D)) ^ 2 := by
        rw [div_le_iff₀ hV_pos]
        have h1 : A_T ≤ V_T_S / (25 * G ^ 2 * D ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have h2 : (1 / (5 * G * D)) ^ 2 * V_T_S = V_T_S / (25 * G ^ 2 * D ^ 2) := by
          field_simp [hG.ne', hD.ne']
          ring
        linarith
      have hη0 : expertEta G D 0 = 1 / (5 * G * D) := by
        simp [expertEta_def]
      rw [hη0]
      calc
        Real.sqrt (A_T / V_T_S) ≤ Real.sqrt ((1 / (5 * G * D)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 / (5 * G * D) := Real.sqrt_sq (by positivity)
    have hlow : expertEta G D (numExpertsGap T) ≤ ηhat := by
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hsq_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
      have hlow_sq : (1 / (5 * Real.sqrt T * G * D)) ^ 2 ≤ A_T / V_T_S := by
        have hden_pos : 0 < (T : ℝ) * G ^ 2 * D ^ 2 := by positivity
        have h1 : 1 / ((T : ℝ) * G ^ 2 * D ^ 2) ≤ A_T / V_T_S := by
          rw [div_le_div_iff₀ hden_pos hV_pos]
          nlinarith
        have h2 : (1 / (5 * Real.sqrt T * G * D)) ^ 2 ≤ 1 / ((T : ℝ) * G ^ 2 * D ^ 2) := by
          have heq : (1 / (5 * Real.sqrt T * G * D)) ^ 2 = 1 / (25 * (T : ℝ) * G ^ 2 * D ^ 2) := by
            rw [div_pow, one_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hT_pos.le]
            ring
          rw [heq]
          exact one_div_le_one_div_of_le hden_pos (by nlinarith)
        linarith
      have hsqrt_le : 1 / (5 * Real.sqrt T * G * D) ≤ ηhat := by
        calc
          1 / (5 * Real.sqrt T * G * D)
              = Real.sqrt ((1 / (5 * Real.sqrt T * G * D)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (A_T / V_T_S) := Real.sqrt_le_sqrt hlow_sq
      exact (expertEta_numExpertsGap_le hT hG hD).trans hsqrt_le
    obtain ⟨e, he_low, he_high⟩ :=
      exists_grid_expertEta_between hG hD (numExpertsGap T) hlow hhigh
    refine ⟨e, ?_⟩
    have hdiv_le : A_T / expertEta G D e ≤ 2 * Real.sqrt (A_T * V_T_S) := by
      have hdiv1 : A_T / expertEta G D e ≤ A_T / (ηhat / 2) :=
        div_le_div_of_nonneg_left hAT_pos.le (by positivity) he_low
      have hsqrt_eq : A_T / (ηhat / 2) = 2 * Real.sqrt (A_T * V_T_S) := by
        dsimp only [ηhat]
        rw [Real.sqrt_div hAT_pos.le]
        have hsqA : Real.sqrt A_T * Real.sqrt A_T = A_T := Real.mul_self_sqrt hAT_pos.le
        have hsqV : 0 < Real.sqrt V_T_S := Real.sqrt_pos.mpr hV_pos
        rw [Real.sqrt_mul hAT_pos.le]
        calc
          A_T / (Real.sqrt A_T / Real.sqrt V_T_S / 2)
              = (Real.sqrt A_T * Real.sqrt A_T) / (Real.sqrt A_T / Real.sqrt V_T_S / 2) := by
            rw [hsqA]
          _ = 2 * (Real.sqrt A_T * Real.sqrt V_T_S) := by
            field_simp [(Real.sqrt_pos.mpr hAT_pos).ne', hsqV.ne']
      exact hdiv1.trans_eq hsqrt_eq
    have hmul_le : expertEta G D e * V_T_S ≤ Real.sqrt (A_T * V_T_S) := by
      have hmul1 : expertEta G D e * V_T_S ≤ ηhat * V_T_S :=
        mul_le_mul_of_nonneg_right he_high hV_nn
      have hsqrt_eq : ηhat * V_T_S = Real.sqrt (A_T * V_T_S) := by
        dsimp only [ηhat]
        rw [Real.sqrt_div hAT_pos.le, Real.sqrt_mul hAT_pos.le]
        have hsqV : Real.sqrt V_T_S * Real.sqrt V_T_S = V_T_S := Real.mul_self_sqrt hV_nn
        have hsqV_pos : 0 < Real.sqrt V_T_S := Real.sqrt_pos.mpr hV_pos
        calc
          (Real.sqrt A_T / Real.sqrt V_T_S) * V_T_S
              = (Real.sqrt A_T / Real.sqrt V_T_S) * (Real.sqrt V_T_S * Real.sqrt V_T_S) := by
            rw [hsqV]
          _ = Real.sqrt A_T * Real.sqrt V_T_S := by
            field_simp [hsqV_pos.ne']
      exact hmul1.trans_eq hsqrt_eq
    have hamgm :
        3 * Real.sqrt (A_T * V_T_S) ≤
          (lam / (2 * G ^ 2)) * V_T_S + (9 * G ^ 2 / (2 * lam)) * A_T := by
      let a : ℝ := Real.sqrt ((lam / (2 * G ^ 2)) * V_T_S)
      let b : ℝ := Real.sqrt ((9 * G ^ 2 / (2 * lam)) * A_T)
      have ha_nn : 0 ≤ (lam / (2 * G ^ 2)) * V_T_S := by positivity
      have hb_nn : 0 ≤ (9 * G ^ 2 / (2 * lam)) * A_T := by positivity
      have h2ab := two_mul_le_add_sq a b
      have ha_sq : a ^ 2 = (lam / (2 * G ^ 2)) * V_T_S := Real.sq_sqrt ha_nn
      have hb_sq : b ^ 2 = (9 * G ^ 2 / (2 * lam)) * A_T := Real.sq_sqrt hb_nn
      have hab_eq : 2 * a * b = 3 * Real.sqrt (A_T * V_T_S) := by
        dsimp only [a, b]
        rw [mul_assoc, ← Real.sqrt_mul ha_nn]
        have hprod :
            ((lam / (2 * G ^ 2)) * V_T_S) * ((9 * G ^ 2 / (2 * lam)) * A_T) =
              (3 / 2 : ℝ) ^ 2 * (A_T * V_T_S) := by
          field_simp [hG.ne', hlam.ne']
          ring
        rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        ring
      linarith
    have hnonneg_gd : 0 ≤ 10 * G * D * A_T := by positivity
    linarith

end Tradeoff

/-! ### Total Regret Theorems (Section 5.4) -/

section TotalRegret

/-- **Data-dependent Total Regret Theorem (Section 5.4, Eq. (5.4.9))**: replacing the worst-case
logarithmic bound by the maximum over grid experts `e : Fin (numExpertsGap T + 1)` of the
actual SC-AdaGrad coordinatewise log sum `∑ j, Real.log (((∑ t < T, ∇s_{t,j}^e ^ 2) + δ) / δ)`. -/
theorem total_regret_data_dependent_bound {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {G D δ lam α : ℝ} (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ) (hlam : 0 < lam)
    (hα : 49 / 50 ≤ α)
    (hC_diam : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T)
    (hf_grad : ∀ t < T, ∀ x ∈ C, HasGradientWithinAt (f t) (g t x) C x)
    (hf_sc : ∀ t < T, StrongConvexOn C lam (f t))
    (hg_bdd : ∀ t < T, ∀ x ∈ C, ‖g t x‖ ≤ G)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ C) :
    let k := numExpertsGap T
    let η : Fin (k + 1) → ℝ := fun i ↦ expertEta G D i
    let π₀ : Fin (k + 1) → ℝ := fun i ↦ priorWeight k i.1
    let st := metaExpertRollout C G δ α η π₀ g
    let maxLogSum : ℝ :=
      Finset.univ.sup' Finset.univ_nonempty fun e : Fin (k + 1) ↦
        ∑ j : Fin d,
          Real.log (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) / δ)
    let A_T_data : ℝ :=
      2 * Real.log (Real.sqrt 3 * ((1 / 2 : ℝ) * Real.logb 2 T + 3)) +
        (D ^ 2 * (d : ℝ) * δ) / (2 * α) + (α / 2) * maxLogSum
    ∑ t ∈ Finset.range T, (f t (metaAction η (st t)) - f t xStar) ≤
      (9 * G ^ 2 / (2 * lam) + 10 * G * D) * A_T_data := by
  intro k η π₀ st maxLogSum A_T_data
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα
  have hη_pos : ∀ i, 0 < η i := fun i ↦ expertEta_pos hG hD i
  have hπ₀_pos : ∀ i, 0 < π₀ i := fun i ↦ priorWeight_pos k i.1
  have hmem : ∀ t,
      (∀ i, (st t).expertX i ∈ C) ∧
        (∀ i, 0 < (st t).metaWeight i) ∧
        metaAction η (st t) ∈ C :=
    fun t ↦ metaExpertRollout_mem h0 hC_closed hC_conv G hδ α hη_pos hπ₀_pos g t
  have hx_diam : ∀ t < T, ∀ e : Fin (k + 1),
      ‖metaAction η (st t) - (st t).expertX e‖ ≤ D :=
    fun t _ e ↦ hC_diam (metaAction η (st t)) (hmem t).2.2 ((st t).expertX e) ((hmem t).1 e)
  have hg_meta : ∀ t < T, ‖g t (metaAction η (st t))‖ ≤ G :=
    fun t ht ↦ hg_bdd t ht (metaAction η (st t)) (hmem t).2.2
  let V_T_S : ℝ := ∑ t ∈ Finset.range T, G ^ 2 * ‖metaAction η (st t) - xStar‖ ^ 2
  have hV_nn : 0 ≤ V_T_S :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (sq_nonneg G) (sq_nonneg _)
  have hV_le : V_T_S ≤ (T : ℝ) * G ^ 2 * D ^ 2 := by
    have hterm :
        ∀ t ∈ Finset.range T, G ^ 2 * ‖metaAction η (st t) - xStar‖ ^ 2 ≤ G ^ 2 * D ^ 2 := by
      intro t _
      have hnorm : ‖metaAction η (st t) - xStar‖ ≤ D :=
        hC_diam (metaAction η (st t)) (hmem t).2.2 xStar hxStar
      have hsq : ‖metaAction η (st t) - xStar‖ ^ 2 ≤ D ^ 2 := by gcongr
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg G)
    have hsum := Finset.sum_le_sum hterm
    simpa [V_T_S, Finset.sum_const, nsmul_eq_mul, mul_assoc] using hsum
  have hmax_nn : 0 ≤ maxLogSum := by
    have h0_le := Finset.le_sup' (fun e : Fin (k + 1) ↦
      ∑ j : Fin d,
        Real.log (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) / δ))
      (Finset.mem_univ (0 : Fin (k + 1)))
    have hsum_nn : 0 ≤ ∑ j : Fin d,
        Real.log
          (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t (0 : Fin (k + 1)) j ^ 2) +
            δ) / δ) := by
      refine Finset.sum_nonneg fun j _ ↦ Real.log_nonneg ?_
      rw [le_div_iff₀ hδ]
      have hsq : 0 ≤ ∑ t ∈ Finset.range T,
          roundSurrogateGrad C G δ α η π₀ g t (0 : Fin (k + 1)) j ^ 2 :=
        Finset.sum_nonneg fun t _ ↦ sq_nonneg _
      linarith
    exact hsum_nn.trans h0_le
  have hAT_gt : 1 < A_T_data := by
    have h1 : 1 < totalSurrogateUpperBound 0 T D δ α :=
      one_lt_totalSurrogateUpperBound 0 hT hD hδ hα_pos
    rw [totalSurrogateUpperBound_def] at h1
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, add_zero] at h1
    have hterm2 : 0 ≤ (D ^ 2 * (d : ℝ) * δ) / (2 * α) := by positivity
    have hterm3 : 0 ≤ (α / 2) * maxLogSum := mul_nonneg (by positivity) hmax_nn
    dsimp only [A_T_data]
    linarith
  obtain ⟨e, he_bound⟩ :=
    regret_tradeoff_over_grid hT hG hD hlam hAT_gt hV_nn hV_le
  have hηe_pos : 0 < η e := hη_pos e
  have hsc_step : ∀ t < T,
      f t (metaAction η (st t)) - f t xStar ≤
        (surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t)))
            (metaAction η (st t)) -
          surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar) / η e +
          η e * (G ^ 2 * ‖metaAction η (st t) - xStar‖ ^ 2) -
          (lam / 2) * ‖metaAction η (st t) - xStar‖ ^ 2 := by
    intro t ht
    have hfo := (isFirstOrderStrongConvex_def C lam (f t) (g t)).mp
      ((isFirstOrderStrongConvex_iff_strongConvexOn hC_conv (hf_grad t ht) lam).mpr (hf_sc t ht))
      xStar hxStar (metaAction η (st t)) (hmem t).2.2
    have hinner_eq :
        ⟪g t (metaAction η (st t)), xStar - metaAction η (st t)⟫_ℝ =
          -⟪metaAction η (st t) - xStar, g t (metaAction η (st t))⟫_ℝ := by
      have hneg : xStar - metaAction η (st t) = -(metaAction η (st t) - xStar) := by abel
      rw [hneg, inner_neg_right, real_inner_comm]
    have hnorm_symm : ‖xStar - metaAction η (st t)‖ ^ 2 = ‖metaAction η (st t) - xStar‖ ^ 2 := by
      rw [← neg_sub (metaAction η (st t)) xStar, norm_neg]
    rw [hinner_eq, hnorm_symm] at hfo
    have hf_le :
        f t (metaAction η (st t)) - f t xStar ≤
          ⟪metaAction η (st t) - xStar, g t (metaAction η (st t))⟫_ℝ -
            (lam / 2) * ‖metaAction η (st t) - xStar‖ ^ 2 := by
      linarith
    have hsurr_eq :
        (surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t)))
            (metaAction η (st t)) -
          surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar) / η e +
          η e * (G ^ 2 * ‖metaAction η (st t) - xStar‖ ^ 2) =
        ⟪metaAction η (st t) - xStar, g t (metaAction η (st t))⟫_ℝ := by
      rw [surrogateLoss_self, surrogateLoss_def, zero_sub]
      field_simp [hηe_pos.ne']
      ring
    linarith
  have hsum_regret :
      ∑ t ∈ Finset.range T, (f t (metaAction η (st t)) - f t xStar) ≤
        (∑ t ∈ Finset.range T,
            (surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t)))
                (metaAction η (st t)) -
              surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar)) /
            η e +
          η e * V_T_S - (lam / (2 * G ^ 2)) * V_T_S := by
    have hV_quad :
        (lam / (2 * G ^ 2)) * V_T_S =
          ∑ t ∈ Finset.range T, (lam / 2) * ‖metaAction η (st t) - xStar‖ ^ 2 := by
      dsimp only [V_T_S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      field_simp [hG.ne']
    calc
      ∑ t ∈ Finset.range T, (f t (metaAction η (st t)) - f t xStar)
          ≤ ∑ t ∈ Finset.range T,
              ((surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t)))
                    (metaAction η (st t)) -
                  surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar) /
                  η e +
                η e * (G ^ 2 * ‖metaAction η (st t) - xStar‖ ^ 2) -
                (lam / 2) * ‖metaAction η (st t) - xStar‖ ^ 2) :=
        Finset.sum_le_sum fun t ht ↦ hsc_step t (Finset.mem_range.mp ht)
      _ = (∑ t ∈ Finset.range T,
              (surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t)))
                  (metaAction η (st t)) -
                surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar)) /
              η e +
            η e * V_T_S - (lam / (2 * G ^ 2)) * V_T_S := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
          ← hV_quad]
  have hmeta := meta_regret_bound C hG hD δ α g hT hx_diam hg_meta e
  have hexp := expert_regret_bound h0 hC_closed hC_conv hG hD hδ hα hC_diam g hT
    hg_meta e hxStar
  have hsup_le :
      ∑ j : Fin d,
          Real.log (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) / δ) ≤
        maxLogSum :=
    Finset.le_sup' (fun i : Fin (k + 1) ↦
      ∑ j : Fin d,
        Real.log (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t i j ^ 2) + δ) / δ))
      (Finset.mem_univ e)
  have hsurr_split :
      ∑ t ∈ Finset.range T,
          (surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t)))
              (metaAction η (st t)) -
            surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar) ≤
        A_T_data := by
    have hsplit :
        ∑ t ∈ Finset.range T,
            (surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t)))
                (metaAction η (st t)) -
              surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar) =
          (∑ t ∈ Finset.range T,
              (surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t)))
                  (metaAction η (st t)) -
                roundSurrogateLoss C G δ α η π₀ g t e)) +
            (∑ t ∈ Finset.range T,
              (roundSurrogateLoss C G δ α η π₀ g t e -
                surrogateLoss (η e) G (metaAction η (st t))
                  (g t (metaAction η (st t))) xStar)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    have hmul_sup :
        (α / 2) *
            ∑ j : Fin d,
              Real.log
                (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) / δ) ≤
          (α / 2) * maxLogSum :=
      mul_le_mul_of_nonneg_left hsup_le (by positivity)
    rw [hsplit]
    dsimp only [A_T_data]
    linarith
  have hdiv_surr :
      (∑ t ∈ Finset.range T,
          (surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t)))
              (metaAction η (st t)) -
            surrogateLoss (η e) G (metaAction η (st t)) (g t (metaAction η (st t))) xStar)) / η e ≤
        A_T_data / η e :=
    div_le_div_of_nonneg_right hsurr_split hηe_pos.le
  linarith

/-- **Total Regret Theorem (Section 5.4, repaired for `α ≥ 49 / 50`, in particular `α = 1`)**:
for a nonempty closed convex domain `C ⊆ ℝ^d` with `0 ∈ C` and diameter bound `D`, `T ≥ 1`, and
`lam`-strongly convex loss functions `f_0, ..., f_{T-1}` whose gradients on `C` have Euclidean norm
at most `G`, running the coupled meta-expert algorithm with `α ≥ 49 / 50` (independent of `lam`
and `T`) achieves regret at most `(9 * G^2 / (2 * lam) + 10 * G * D) * A_T` where
`A_T = totalSurrogateUpperBound d T D δ α = O(d log T)`. -/
theorem total_regret_bound {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {G D δ lam α : ℝ} (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ) (hlam : 0 < lam)
    (hα : 49 / 50 ≤ α)
    (hC_diam : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T)
    (hf_grad : ∀ t < T, ∀ x ∈ C, HasGradientWithinAt (f t) (g t x) C x)
    (hf_sc : ∀ t < T, StrongConvexOn C lam (f t))
    (hg_bdd : ∀ t < T, ∀ x ∈ C, ‖g t x‖ ≤ G)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ C) :
    let k := numExpertsGap T
    let η : Fin (k + 1) → ℝ := fun i ↦ expertEta G D i
    let π₀ : Fin (k + 1) → ℝ := fun i ↦ priorWeight k i.1
    let st := metaExpertRollout C G δ α η π₀ g
    ∑ t ∈ Finset.range T, (f t (metaAction η (st t)) - f t xStar) ≤
      (9 * G ^ 2 / (2 * lam) + 10 * G * D) * totalSurrogateUpperBound d T D δ α := by
  intro k η π₀ st
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα
  have hmem : ∀ t,
      (∀ i, (st t).expertX i ∈ C) ∧
        (∀ i, 0 < (st t).metaWeight i) ∧
        metaAction η (st t) ∈ C :=
    fun t ↦ metaExpertRollout_mem h0 hC_closed hC_conv G hδ α
      (fun i ↦ expertEta_pos hG hD i) (fun i ↦ priorWeight_pos k i.1) g t
  have hg_meta : ∀ t < T, ‖g t (metaAction η (st t))‖ ≤ G :=
    fun t ht ↦ hg_bdd t ht (metaAction η (st t)) (hmem t).2.2
  have hdata := total_regret_data_dependent_bound h0 hC_closed hC_conv hG hD hδ hlam hα hC_diam
    f g hT hf_grad hf_sc hg_bdd hxStar
  have hsup_le :
      Finset.univ.sup' Finset.univ_nonempty (fun e : Fin (k + 1) ↦
          ∑ j : Fin d,
            Real.log
              (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) / δ)) ≤
        (d : ℝ) * Real.log (((T : ℝ) * (49 / (625 * D ^ 2)) + δ) / δ) :=
    Finset.sup'_le _ _ fun e _ ↦
      sum_log_roundSurrogateGrad_le h0 hC_closed hC_conv hG hD hδ hC_diam g hg_meta e
  have hAT_le :
      2 * Real.log (Real.sqrt 3 * ((1 / 2 : ℝ) * Real.logb 2 T + 3)) +
          (D ^ 2 * (d : ℝ) * δ) / (2 * α) +
          (α / 2) *
            Finset.univ.sup' Finset.univ_nonempty (fun e : Fin (k + 1) ↦
              ∑ j : Fin d,
                Real.log
                  (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) /
                    δ)) ≤
        totalSurrogateUpperBound d T D δ α := by
    rw [totalSurrogateUpperBound_def]
    have hmul := mul_le_mul_of_nonneg_left hsup_le (by positivity : 0 ≤ α / 2)
    linarith
  exact hdata.trans (mul_le_mul_of_nonneg_left hAT_le (by positivity))

end TotalRegret

/-! ### Section 5.4 errata counterexamples and concrete non-degenerate witness -/

section ErrataAndWitness

/-- Exact Section 5.4 Young-inequality substitution identity (`total_regret.tex` lines 64–66):
for `G ≠ 0` and `lam ≠ 0`, setting `γ = lam / (3 * G ^ 2)` yields
`(3 * γ / 2 - lam / (2 * G ^ 2)) * V + (3 / (2 * γ) + 10 * G * D) * A_T =
  (9 * G ^ 2 / (2 * lam) + 10 * G * D) * A_T`. -/
theorem total_regret_sec54_gamma_identity {G lam : ℝ} (hG : G ≠ 0) (hlam : lam ≠ 0)
    (D V A_T : ℝ) :
    let γ : ℝ := lam / (3 * G ^ 2)
    (3 * γ / 2 - lam / (2 * G ^ 2)) * V + (3 / (2 * γ) + 10 * G * D) * A_T =
      (9 * G ^ 2 / (2 * lam) + 10 * G * D) * A_T := by
  intro γ
  dsimp only [γ]
  field_simp [hG, hlam]
  ring

/-- **Counterexample to Section 5.4's algebraic coefficient `(G^2 / lam + 10 * G * D) * A_T`**:
setting `γ = lam / (3 * G^2)` in
`(3 * γ / 2 - lam / (2 * G^2)) * V + (3 / (2 * γ) + 10 * G * D) * A_T` yields
`(9 * G^2 / (2 * lam) + 10 * G * D) * A_T`, which strictly exceeds `(G^2 / lam + 10 * G * D) * A_T`
(e.g. `29 / 2 > 11` at `G = 1, lam = 1, D = 1, A_T = 1`). -/
theorem not_total_regret_gamma_coeff_one :
    let G : ℝ := 1
    let lam : ℝ := 1
    let D : ℝ := 1
    let A_T : ℝ := 1
    let γ : ℝ := lam / (3 * G ^ 2)
    ¬ ((3 * γ / 2 - lam / (2 * G ^ 2)) * (0 : ℝ) + (3 / (2 * γ) + 10 * G * D) * A_T ≤
        (G ^ 2 / lam + 10 * G * D) * A_T) := by
  norm_num

/-- **Counterexample to omitting `1 / η` on the logarithmic sum in Section 5.4**:
at `η = 1 / 10` and `L = 1`, `L / η = 10 > 1 = L`. -/
theorem not_total_regret_missing_inv_eta :
    let η : ℝ := 1 / 10
    let logTerm : ℝ := 1
    ¬ (logTerm / η ≤ logTerm) := by
  norm_num

/-- **Full-rollout counterexample to omitting `1 / η` in Section 5.4 (`total_regret.tex` line 8)**:
on `C = Metric.closedBall (EuclideanSpace.single 0 (1 / 2)) (1 / 2) ⊆ EuclideanSpace ℝ (Fin 1)`
(`0 ∈ C`, `xStar = (1) ∈ C`, diameter `D = 1`) with `G = 1`, `δ = 9 / 400`, `lam = 1 / 2`,
`α = 1`, `T = 1`, and `f _ x = -(3 / 4) * x 0 + (1 / 4) * ‖x‖ ^ 2`, all standing hypotheses
hold along `metaExpertRollout`, yet the divided expert-regret upper bound omitting `1 / η` on
the logarithmic sum is strictly violated (`11 / 20 > 9 / 160 + (1 / 2) * log 2`). -/
theorem not_literal_sec54_missing_inv_eta_rollout :
    let c : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
    let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall c (1 / 2)
    let xStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ x ↦ -(3 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * ‖x‖ ^ 2
    let g : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ EuclideanSpace.single (0 : Fin 1) (-(3 / 4 : ℝ)) + (1 / 2 : ℝ) • x
    let T : ℕ := 1
    let G : ℝ := 1
    let D : ℝ := 1
    let δ : ℝ := 9 / 400
    let lam : ℝ := 1 / 2
    let α : ℝ := 1
    let k := numExpertsGap T
    let η : Fin (k + 1) → ℝ := fun i ↦ expertEta G D i
    let π₀ : Fin (k + 1) → ℝ := fun i ↦ priorWeight k i.1
    let st := metaExpertRollout C G δ α η π₀ g
    let e₀ : Fin (k + 1) := ⟨0, Nat.succ_pos _⟩
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ C ∧
      IsClosed C ∧
      Convex ℝ C ∧
      xStar ∈ C ∧
      (∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D) ∧
      (∀ t < T, ∀ x ∈ C, HasGradientWithinAt (f t) (g t x) C x) ∧
      (∀ t < T, StrongConvexOn C lam (f t)) ∧
      (∀ t < T, ∀ x ∈ C, ‖g t x‖ ≤ G) ∧
      ¬ ((∑ t ∈ Finset.range T,
            (roundSurrogateLoss C G δ α η π₀ g t e₀ -
              surrogateLoss (η e₀) G (metaAction η (st t))
                (g t (metaAction η (st t))) xStar)) / η e₀ ≤
          (D ^ 2 * (1 : ℝ) * δ) / (2 * α * η e₀) +
            (α / 2) *
              ∑ j : Fin 1,
                Real.log
                  (((∑ t ∈ Finset.range T,
                      roundSurrogateGrad C G δ α η π₀ g t e₀ j ^ 2) + δ) / δ)) := by
  intro c C xStar f g T G D δ lam α k η π₀ st e₀
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_left]
    simp [c]
  have hclosed : IsClosed C := Metric.isClosed_closedBall
  have hconv : Convex ℝ C := convex_closedBall c (1 / 2)
  have hxStar : xStar ∈ C := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : xStar - c = EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) := by
      ext j
      fin_cases j
      simp [xStar, c]
      norm_num
    rw [hsub]
    simp
  have hdiam : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D := by
    intro x hx y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hy
    have htri : ‖x - y‖ ≤ ‖x - c‖ + ‖y - c‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (x - c) (y - c)
    dsimp only [D]
    linarith
  have htaylor : ∀ y x : EuclideanSpace ℝ (Fin 1),
      -(3 / 4 : ℝ) * y 0 + (1 / 4 : ℝ) * ‖y‖ ^ 2 =
        (-(3 / 4 : ℝ) * x 0 + (1 / 4 : ℝ) * ‖x‖ ^ 2) +
          ⟪EuclideanSpace.single (0 : Fin 1) (-(3 / 4 : ℝ)) + (1 / 2 : ℝ) • x, y - x⟫_ℝ +
          (1 / 4 : ℝ) * ‖y - x‖ ^ 2 := by
    intro y x
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
      sq_abs, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      EuclideanSpace.single]
    norm_num
    ring
  have hgrad : ∀ t < T, ∀ x ∈ C, HasGradientWithinAt (f t) (g t x) C x := by
    intro _ _ x _
    rw [hasGradientWithinAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ eventually_nhdsWithin_of_eventually_nhds
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < 4 * ε))
        fun y hy ↦ ?_)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hrem : ‖f 0 y - f 0 x - ⟪g 0 x, y - x⟫_ℝ‖ = (1 / 4 : ℝ) * ‖y - x‖ ^ 2 := by
      have hsub : f 0 y - f 0 x - ⟪g 0 x, y - x⟫_ℝ = (1 / 4 : ℝ) * ‖y - x‖ ^ 2 := by
        dsimp only [f, g]
        linarith [htaylor y x]
      rw [hsub, Real.norm_of_nonneg (by positivity)]
    have hstep : ((1 / 4 : ℝ) * ‖y - x‖) * ‖y - x‖ ≤ ε * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have hsc : ∀ t < T, StrongConvexOn C lam (f t) := by
    intro t ht
    rw [← isFirstOrderStrongConvex_iff_strongConvexOn hconv (hgrad t ht) lam,
      isFirstOrderStrongConvex_def]
    intro x₁ _ x₂ _
    dsimp only [f, g, lam]
    linarith [htaylor x₁ x₂]
  have hgbdd : ∀ t < T, ∀ x ∈ C, ‖g t x‖ ≤ G := by
    intro _ _ x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hcoord : |x 0 - 1 / 2| ≤ 1 / 2 := by
      simpa [c] using (PiLp.norm_apply_le (x - c) 0).trans hx
    have hx0_lo : 0 ≤ x 0 := by linarith [(abs_le.mp hcoord).1]
    have hx0_hi : x 0 ≤ 1 := by linarith [(abs_le.mp hcoord).2]
    have hnorm_eq : ‖g 0 x‖ = |-(3 / 4 : ℝ) + (1 / 2 : ℝ) * x 0| := by
      simp [g, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]
    rw [hnorm_eq, abs_le]
    dsimp only [G]
    constructor <;> linarith
  have hnot :
      ¬ ((∑ t ∈ Finset.range T,
            (roundSurrogateLoss C G δ α η π₀ g t e₀ -
              surrogateLoss (η e₀) G (metaAction η (st t))
                (g t (metaAction η (st t))) xStar)) / η e₀ ≤
          (D ^ 2 * (1 : ℝ) * δ) / (2 * α * η e₀) +
            (α / 2) *
              ∑ j : Fin 1,
                Real.log
                  (((∑ t ∈ Finset.range T,
                      roundSurrogateGrad C G δ α η π₀ g t e₀ j ^ 2) + δ) / δ)) := by
    intro hle
    have hη0 : η e₀ = 1 / 5 := by
      simp [η, e₀, expertEta_def, G, D]
    have hmeta0 : metaAction η (st 0) = 0 := by
      rw [metaAction_def]
      simp [st]
    have hlhs :
        (∑ t ∈ Finset.range T,
            (roundSurrogateLoss C G δ α η π₀ g t e₀ -
              surrogateLoss (η e₀) G (metaAction η (st t))
                (g t (metaAction η (st t))) xStar)) / η e₀ = 11 / 20 := by
      dsimp only [T]
      rw [Finset.sum_range_one, roundSurrogateLoss_def]
      change (surrogateLoss (η e₀) G (metaAction η (st 0)) (g 0 (metaAction η (st 0)))
          ((st 0).expertX e₀) -
        surrogateLoss (η e₀) G (metaAction η (st 0)) (g 0 (metaAction η (st 0))) xStar) /
          η e₀ = 11 / 20
      rw [hmeta0, metaExpertRollout_zero_expertX, surrogateLoss_self, zero_sub,
        surrogateLoss_def, hη0]
      simp [g, xStar, G, EuclideanSpace.inner_single_left]
      norm_num
    have hgrad0 : roundSurrogateGrad C G δ α η π₀ g 0 e₀ 0 = -(3 / 20 : ℝ) := by
      rw [roundSurrogateGrad_def]
      change surrogateGrad (η e₀) G (metaAction η (st 0)) (g 0 (metaAction η (st 0)))
        ((st 0).expertX e₀) 0 = -(3 / 20 : ℝ)
      rw [hmeta0, metaExpertRollout_zero_expertX, surrogateGrad_def, hη0]
      simp [g]
      norm_num
    have hrhs :
        (D ^ 2 * (1 : ℝ) * δ) / (2 * α * η e₀) +
            (α / 2) *
              ∑ j : Fin 1,
                Real.log
                  (((∑ t ∈ Finset.range T,
                      roundSurrogateGrad C G δ α η π₀ g t e₀ j ^ 2) + δ) / δ) =
          9 / 160 + (1 / 2) * Real.log 2 := by
      dsimp only [T]
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_range_one,
        hgrad0, hη0]
      dsimp only [D, δ, α]
      norm_num
    have hexp : (2 : ℝ) < Real.exp (4 / 5 : ℝ) := by
      have h1 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
      have hpow : (6 / 5 : ℝ) ^ 4 ≤ Real.exp (1 / 5 : ℝ) ^ 4 := by gcongr
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have hlog2 : Real.log 2 < 4 / 5 := by
      have hlt := Real.log_lt_log (by norm_num) hexp
      rwa [Real.log_exp] at hlt
    rw [hlhs, hrhs] at hle
    linarith
  exact ⟨h0, hclosed, hconv, hxStar, hdiam, hgrad, hsc, hgbdd, hnot⟩

/-- **Non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin 2)`**:
on the closed unit ball `C = Metric.closedBall 0 1` (`0 ∈ C`, diameter `D = 2`), the anisotropic
strongly convex quadratic family `f_t(x) = (1 / 2) * ‖x - (1/2, 0)‖^2 + (1 / 2) * (x_0 - x_1)^2`
has strong convexity modulus `lam = 1`, gradient bound `G = 6`, and non-zero minimizer
`xStar = (1/2, 0) ∈ C`, jointly satisfying every hypothesis of `total_regret_data_dependent_bound`
and `total_regret_bound` and yielding both explicit regret bounds for `α = 1`, `δ = 1`, `T = 4`. -/
theorem nonvacuity_finTwo_quadratic_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2 + (1 / 2 : ℝ) * (x 0 - x 1) ^ 2
    let g : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦
        (x - c) +
          EuclideanSpace.single (0 : Fin 2) (x 0 - x 1) -
          EuclideanSpace.single (1 : Fin 2) (x 0 - x 1)
    let T : ℕ := 4
    let G : ℝ := 6
    let D : ℝ := 2
    let δ : ℝ := 1
    let lam : ℝ := 1
    let α : ℝ := 1
    let k := numExpertsGap T
    let η : Fin (k + 1) → ℝ := fun i ↦ expertEta G D i
    let π₀ : Fin (k + 1) → ℝ := fun i ↦ priorWeight k i.1
    let st := metaExpertRollout C G δ α η π₀ g
    let maxLogSum : ℝ :=
      Finset.univ.sup' Finset.univ_nonempty fun e : Fin (k + 1) ↦
        ∑ j : Fin 2,
          Real.log (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) / δ)
    let A_T_data : ℝ :=
      2 * Real.log (Real.sqrt 3 * ((1 / 2 : ℝ) * Real.logb 2 T + 3)) +
        (D ^ 2 * (2 : ℝ) * δ) / (2 * α) + (α / 2) * maxLogSum
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ C ∧
      IsClosed C ∧
      Convex ℝ C ∧
      c ∈ C ∧
      (∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D) ∧
      (∀ t < T, ∀ x ∈ C, HasGradientWithinAt (f t) (g t x) C x) ∧
      (∀ t < T, StrongConvexOn C lam (f t)) ∧
      (∀ t < T, ∀ x ∈ C, ‖g t x‖ ≤ G) ∧
      ∑ t ∈ Finset.range T, (f t (metaAction η (st t)) - f t c) ≤
        (9 * G ^ 2 / (2 * lam) + 10 * G * D) * totalSurrogateUpperBound 2 T D δ α ∧
      ∑ t ∈ Finset.range T, (f t (metaAction η (st t)) - f t c) ≤
        (9 * G ^ 2 / (2 * lam) + 10 * G * D) * A_T_data := by
  intro C c f g T G D δ lam α k η π₀ st maxLogSum A_T_data
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C := Metric.mem_closedBall_self zero_le_one
  have hC_closed : IsClosed C := Metric.isClosed_closedBall
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have hc_mem : c ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simp [c]
    norm_num
  have hC_diam : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D := by
    intro x hx y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    have htri := norm_sub_le x y
    dsimp only [D]
    linarith
  have htaylor : ∀ t : ℕ, ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      f t x₁ =
        f t x₂ + ⟪g t x₂, x₁ - x₂⟫_ℝ + (1 / 2 : ℝ) * ‖x₁ - x₂‖ ^ 2 +
          (1 / 2 : ℝ) * ((x₁ 0 - x₂ 0) - (x₁ 1 - x₂ 1)) ^ 2 := by
    intro t x₁ x₂
    simp only [f, g, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.sub_apply,
      EuclideanSpace.single]
    norm_num
    ring
  have hf_grad : ∀ t < T, ∀ x ∈ C, HasGradientWithinAt (f t) (g t x) C x := by
    intro t _ x _
    rw [hasGradientWithinAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ eventually_nhdsWithin_of_eventually_nhds
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < ε / 5))
        fun y hy ↦ ?_)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hrem :
        ‖f t y - f t x - ⟪g t x, y - x⟫_ℝ‖ =
          (1 / 2 : ℝ) * ‖y - x‖ ^ 2 + (1 / 2 : ℝ) * ((y 0 - x 0) - (y 1 - x 1)) ^ 2 := by
      have hsub :
          f t y - f t x - ⟪g t x, y - x⟫_ℝ =
            (1 / 2 : ℝ) * ‖y - x‖ ^ 2 + (1 / 2 : ℝ) * ((y 0 - x 0) - (y 1 - x 1)) ^ 2 := by
        rw [htaylor t y x]; ring
      rw [hsub, Real.norm_of_nonneg (by positivity)]
    have hdiff_sq : ((y 0 - x 0) - (y 1 - x 1)) ^ 2 ≤ 4 * ‖y - x‖ ^ 2 := by
      have h0_le : |y 0 - x 0| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) 0
      have h1_le : |y 1 - x 1| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) 1
      have habs : |(y 0 - x 0) - (y 1 - x 1)| ≤ 2 * ‖y - x‖ := by
        linarith [abs_sub (y 0 - x 0) (y 1 - x 1)]
      have hsq : |(y 0 - x 0) - (y 1 - x 1)| ^ 2 ≤ (2 * ‖y - x‖) ^ 2 := by gcongr
      rw [sq_abs] at hsq
      linarith
    have hbound : ‖f t y - f t x - ⟪g t x, y - x⟫_ℝ‖ ≤ (5 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
      rw [hrem]; linarith
    have hstep : ((5 / 2 : ℝ) * ‖y - x‖) * ‖y - x‖ ≤ ε * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have hf_sc : ∀ t < T, StrongConvexOn C lam (f t) := by
    intro t ht
    rw [← isFirstOrderStrongConvex_iff_strongConvexOn hC_conv (hf_grad t ht) lam,
      isFirstOrderStrongConvex_def]
    intro x₁ _ x₂ _
    have hpos : 0 ≤ (1 / 2 : ℝ) * ((x₁ 0 - x₂ 0) - (x₁ 1 - x₂ 1)) ^ 2 := by positivity
    have hid := htaylor t x₁ x₂
    dsimp only [lam]
    linarith
  have hg_bdd : ∀ t < T, ∀ x ∈ C, ‖g t x‖ ≤ G := by
    intro t _ x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hc_norm : ‖c‖ = (1 / 2 : ℝ) := by simp [c]
    have hx0 : |x 0| ≤ 1 := (PiLp.norm_apply_le x 0).trans hx
    have hx1 : |x 1| ≤ 1 := (PiLp.norm_apply_le x 1).trans hx
    have hdiff : |x 0 - x 1| ≤ 2 := by linarith [abs_sub (x 0) (x 1)]
    have he0 : ‖EuclideanSpace.single (0 : Fin 2) (x 0 - x 1)‖ = |x 0 - x 1| := by simp
    have he1 : ‖EuclideanSpace.single (1 : Fin 2) (x 0 - x 1)‖ = |x 0 - x 1| := by simp
    have h1 := norm_sub_le
      ((x - c) + EuclideanSpace.single (0 : Fin 2) (x 0 - x 1))
      (EuclideanSpace.single (1 : Fin 2) (x 0 - x 1))
    have h2 := norm_add_le (x - c) (EuclideanSpace.single (0 : Fin 2) (x 0 - x 1))
    have hxc : ‖x - c‖ ≤ 3 / 2 := by linarith [norm_sub_le x c]
    dsimp only [g, G]
    linarith
  have hreg := total_regret_bound h0 hC_closed hC_conv
    (by norm_num : (0 : ℝ) < G) (by norm_num : (0 : ℝ) < D) (by norm_num : (0 : ℝ) < δ)
    (by norm_num : (0 : ℝ) < lam) (by norm_num : (49 / 50 : ℝ) ≤ α) hC_diam
    f g (by norm_num : 1 ≤ T) hf_grad hf_sc hg_bdd hc_mem
  have hreg_data := total_regret_data_dependent_bound h0 hC_closed hC_conv
    (by norm_num : (0 : ℝ) < G) (by norm_num : (0 : ℝ) < D) (by norm_num : (0 : ℝ) < δ)
    (by norm_num : (0 : ℝ) < lam) (by norm_num : (49 / 50 : ℝ) ≤ α) hC_diam
    f g (by norm_num : 1 ≤ T) hf_grad hf_sc hg_bdd hc_mem
  exact ⟨h0, hC_closed, hC_conv, hc_mem, hC_diam, hf_grad, hf_sc, hg_bdd, hreg, hreg_data⟩

end ErrataAndWitness

end Papers.arxiv_2306_06613
