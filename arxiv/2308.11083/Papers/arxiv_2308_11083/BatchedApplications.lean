module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11083.DriftTheorem
public import Papers.arxiv_2308_11083.Processes

import Mathlib.MeasureTheory.Integral.Prod

/-!
# $\mathrm{ResetMemory}$, $b$-Batched Processes, and Non-Vacuity Witnesses

Sections 6.6–6.7 of `arXiv:2308.11083` and $n = 8$ intended-domain non-vacuity checks:
* `resetMemoryTwoStep`, `resetMemoryLoads_two_step`, `resetMemory_maxAbsNormLoad_le`,
  `resetMemory_maxAbsNormLoad_le_of_zeta`.
* `batchedStep_mgf_le`, `batched_maxAbsNormLoad_le`, `batched_maxAbsNormLoad_le_of_dvd`.
* `onePlusBeta_n8_exp_event_nonempty`, `graphical_top_n8_exp_event_nonempty`,
  `quantile_n8_exp_event_nonempty`, `resetMemory_n8_exp_event_nonempty`,
  `batched_n8_b16_event_nonempty`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2308_11083

open Finset MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

private lemma measureReal_maxAbsNormLoad_le_of_coshPot_mul {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hn : 2 ≤ n)
    {γ A c : ℝ} (hγ : 0 < γ) (hA : 1 ≤ A) (hc : 1 ≤ c) {X : Ω → Fin n → ℝ}
    (hint : Integrable (fun ω ↦ coshPot γ (X ω)) P) (hM : ∫ ω, coshPot γ (X ω) ∂P ≤ A * n) :
    1 - 1 / (c * (n : ℝ) ^ 2) ≤ P.real {ω | maxAbsNormLoad (X ω) ≤
      ((Real.log (c * A) / Real.log 2 + 3) / γ) * Real.log (n : ℝ)} := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; have hn_pos : (0 : ℝ) < n := by linarith
  have hcA1 : 1 ≤ c * A := one_le_mul_of_one_le_of_one_le hc hA
  have hB1 : 1 ≤ c * A * (n : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith); nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogB : Real.log (c * A * (n : ℝ) ^ 3) / γ ≤
      ((Real.log (c * A) / Real.log 2 + 3) / γ) * Real.log (n : ℝ) := by
    have hcA_le : Real.log (c * A) ≤ (Real.log (c * A) / Real.log 2) * Real.log (n : ℝ) :=
      (div_mul_cancel₀ _ hlog2.ne').symm.trans_le (mul_le_mul_of_nonneg_left
        (Real.log_le_log zero_lt_two hn2) (div_nonneg (Real.log_nonneg hcA1) hlog2.le))
    rw [Real.log_mul (zero_lt_one.trans_le hcA1).ne' (pow_ne_zero 3 hn_pos.ne'), Real.log_pow]
    have : Real.log (c * A) + ((3 : ℕ) : ℝ) * Real.log (n : ℝ) ≤
        (Real.log (c * A) / Real.log 2 + 3) * Real.log (n : ℝ) := by push_cast; linarith
    exact (div_le_div_of_nonneg_right this hγ.le).trans_eq (by ring)
  have hmark := measureReal_maxAbsNormLoad_le_of_integral_coshPot_le hγ hB1 hint hM
  rw [show A * (n : ℝ) / (c * A * (n : ℝ) ^ 3) = 1 / (c * (n : ℝ) ^ 2) by
    field_simp [(by linarith : (0 : ℝ) < A).ne', (by linarith : (0 : ℝ) < c).ne', hn_pos.ne']]
    at hmark
  exact hmark.trans (measureReal_mono fun _ hω ↦ hω.trans hlogB)

private lemma underload_condExp_of_overload {n : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} {X X' : Ω → Fin n → ℝ} {L₁ L₂ : Ω → Fin n → ℝ}
    (h : P[fun ω ↦ overloadPot (-γ) (X' ω) - overloadPot (-γ) (X ω) | m] ≤ᵐ[P]
      fun ω ↦ ∑ r, overloadPotBin (-γ) (X ω) r * (L₁ ω r * (-γ) + L₂ ω r * (-γ) ^ 2)) :
    P[fun ω ↦ underloadPot γ (X' ω) - underloadPot γ (X ω) | m] ≤ᵐ[P]
      fun ω ↦ ∑ r, underloadPotBin γ (X ω) r * (-L₁ ω r * γ + L₂ ω r * γ ^ 2) := by
  simp_rw [underloadPot_eq_overloadPot_neg_param]
  refine h.mono fun ω hω ↦ hω.trans_eq (sum_congr rfl fun _ _ ↦ ?_)
  rw [underloadPotBin_eq_overloadPotBin_neg_param]; ring

/-! ### 1. $\mathrm{ResetMemory}$ with Weights -/

section ResetMemory

/-- Two consecutive balls of $\mathrm{ResetMemory}$ from load vector $x$. -/
noncomputable def resetMemoryTwoStep {n : ℕ} (x : Fin n → ℝ)
    (p : (Fin n × ℝ) × (Fin n × ℝ)) : Fin n → ℝ :=
  let x1 := Function.update x p.1.1 (x p.1.1 + p.1.2)
  let target := chooseLighterHigherIndex x p.1.1 p.2.1
  Function.update x1 target (x1 target + p.2.2)

lemma resetMemoryTwoStep_def {n : ℕ} (x : Fin n → ℝ) (p : (Fin n × ℝ) × (Fin n × ℝ)) :
    resetMemoryTwoStep x p =
      let x1 := Function.update x p.1.1 (x p.1.1 + p.1.2)
      let target := chooseLighterHigherIndex x p.1.1 p.2.1
      Function.update x1 target (x1 target + p.2.2) := by rfl

/-- Even-step recurrence for `resetMemoryLoads` via `resetMemoryTwoStep`. -/
theorem resetMemoryLoads_two_step {n : ℕ} (hn : 0 < n) (t : ℕ) (ω : ℕ → Fin n × ℝ) :
    resetMemoryLoads hn (2 * (t + 1)) ω =
      resetMemoryTwoStep (resetMemoryLoads hn (2 * t) ω) (ω (2 * t), ω (2 * t + 1)) := by
  rw [show 2 * (t + 1) = 2 * t + 2 by ring, resetMemoryLoads_odd_succ,
    resetMemoryLoads_even_succ, resetMemoryTwoStep_def]

private lemma measurable_resetMemoryTwoStep {n : ℕ} :
    Measurable (Function.uncurry (resetMemoryTwoStep :
      (Fin n → ℝ) → (Fin n × ℝ) × (Fin n × ℝ) → Fin n → ℝ)) :=
  measurable_function_update_add.comp ((measurable_function_update_add.comp
    (measurable_fst.prodMk ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_snd))))).prodMk
    ((measurable_chooseLighterHigherIndex.comp (measurable_fst.prodMk
      ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))

private lemma stepNormLoadChange_resetMemoryTwoStep {n : ℕ} (x : Fin n → ℝ)
    (p : (Fin n × ℝ) × (Fin n × ℝ)) (r : Fin n) :
    stepNormLoadChange x (resetMemoryTwoStep x p) r =
      ((if binRank x p.1.1 = r then (1 : ℝ) else 0) - 1 / (n : ℝ)) * p.1.2 +
        ((if binRank x (chooseLighterHigherIndex x p.1.1 p.2.1) = r then (1 : ℝ) else 0) -
          1 / (n : ℝ)) * p.2.2 := by
  let i2 := chooseLighterHigherIndex x p.1.1 p.2.1
  have hiff : ∀ a, (binRank x).symm r = a ↔ binRank x a = r :=
    fun _ ↦ (binRank x).symm_apply_eq.trans eq_comm
  rw [stepNormLoadChange_apply, resetMemoryTwoStep_def]
  change normLoad (Function.update (Function.update x p.1.1 (x p.1.1 + p.1.2)) i2
    (Function.update x p.1.1 (x p.1.1 + p.1.2) i2 + p.2.2)) ((binRank x).symm r) -
    sortedNormLoad x r = _
  rw [normLoad_update_add, normLoad_update_add, normLoad_binRank_symm]; simp only [hiff]
  by_cases ha : binRank x p.1.1 = r <;> by_cases hb : binRank x i2 = r <;>
    simp only [i2, ha, hb, ↓reduceIte] <;> ring

private lemma two_factor_quad_bound {S M a b s : ℝ} (hS : 1 ≤ S) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hs : |s| ≤ 1 / (2 * S)) :
    (1 + a * s + S * a ^ 2 * s ^ 2) * (1 + b * s + S * b ^ 2 * s ^ 2) ≤
      1 + (a + b) * s + 5 * S * M ^ 2 * s ^ 2 := by
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have ha2 : a ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp ha]
  have hb2 : b ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hb]
  have hab : a * b ≤ M ^ 2 := by nlinarith [abs_le.mp ha, abs_le.mp hb]
  have hM2 : M ^ 2 ≤ 1 := by nlinarith
  have hs_mul : S * |s| ≤ 1 / 2 := by linarith [(le_div_iff₀' (by positivity : 0 < 2 * S)).mp hs]
  have hcross : ∀ u v : ℝ, |u| ≤ M → v ^ 2 ≤ M ^ 2 → S * u * v ^ 2 * s ≤ M ^ 2 / 2 := by
    intro u v hu hv2
    have heq : |S * u * v ^ 2 * s| = (S * |s|) * (|u| * v ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hS0, abs_of_nonneg (sq_nonneg v)]; ring
    exact (le_abs_self _).trans (heq ▸ (mul_le_mul hs_mul (mul_le_mul hu hv2 (sq_nonneg v) hM0)
      (by positivity) (by norm_num)).trans (by nlinarith [sq_nonneg M, hM1]))
  have hquart : S ^ 2 * a ^ 2 * b ^ 2 * s ^ 2 ≤ M ^ 2 / 4 := by
    have heq : S ^ 2 * a ^ 2 * b ^ 2 * s ^ 2 = (S * |s|) ^ 2 * (a ^ 2 * b ^ 2) := by
      rw [mul_pow, sq_abs]; ring
    exact heq ▸ (mul_le_mul (pow_le_pow_left₀ (by positivity) hs_mul 2)
      (mul_le_mul ha2 hb2 (sq_nonneg b) (sq_nonneg M)) (by positivity) (by norm_num)).trans
      (by nlinarith [sq_nonneg M, hM2])
  have hcoef : S * (a ^ 2 + b ^ 2) + a * b + (S * a * b ^ 2 * s + S * a ^ 2 * b * s) +
      S ^ 2 * a ^ 2 * b ^ 2 * s ^ 2 ≤ 5 * S * M ^ 2 := by
    have hc1 := hcross a b ha hb2
    have hc2 : S * a ^ 2 * b * s ≤ M ^ 2 / 2 := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hcross b a hb ha2
    have hsq : S * (a ^ 2 + b ^ 2) ≤ 2 * S * M ^ 2 := by nlinarith
    have hrem : (9 / 4 : ℝ) * M ^ 2 ≤ 3 * S * M ^ 2 := by nlinarith [sq_nonneg M]
    linarith
  rw [show (1 + a * s + S * a ^ 2 * s ^ 2) * (1 + b * s + S * b ^ 2 * s ^ 2) = 1 + (a + b) * s +
    (S * (a ^ 2 + b ^ 2) + a * b + (S * a * b ^ 2 * s + S * a ^ 2 * b * s) +
      S ^ 2 * a ^ 2 * b ^ 2 * s ^ 2) * s ^ 2 by ring]
  linarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg s)]

private lemma abs_centered_ind_le_one {n : ℕ} (hn : 0 < n) (p : Prop) [Decidable p] :
    |(if p then (1 : ℝ) else 0) - 1 / (n : ℝ)| ≤ 1 := by
  have : 0 ≤ 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (by positivity)⟩
  split_ifs <;> (rw [abs_le]; constructor <;> linarith)

private lemma exp_mul_le_exp_abs {s a w : ℝ} (ha : |a| ≤ 1) :
    Real.exp (s * a * w) ≤ Real.exp (|s| * |w|) := by
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_); rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg s) ha) (abs_nonneg w)

private lemma integrable_exp_abs_mul {S : ℝ} {μ : Measure ℝ} (hμ : IsFiniteMgfWeight S μ)
    {s : ℝ} (hs : |s| ≤ 1 / S) : Integrable (fun w : ℝ ↦ Real.exp (|s| * |w|)) μ := by
  refine ((hμ.integrable_exp_mul_of_abs_le (z := |s|) (by simpa using hs)).add
    (hμ.integrable_exp_mul_of_abs_le (z := -|s|) (by simpa using hs))).mono'
    (by fun_prop) (Eventually.of_forall fun w ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw]; linarith [Real.exp_nonneg (-|s| * w)]
  · rw [abs_of_nonpos hw, mul_neg, ← neg_mul]; linarith [Real.exp_nonneg (|s| * w)]

private lemma resetMemory_twoStep_mgf_le {n : ℕ} (hn : 0 < n) {S : ℝ} {μ : Measure ℝ}
    (hμ : IsFiniteMgfWeight S μ) (x : Fin n → ℝ) (r : Fin n) {s : ℝ}
    (hs : |s| ≤ 1 / (2 * S)) :
    let ν := (unifFinMeasure n hn).prod μ
    Integrable (fun p ↦ Real.exp (s * stepNormLoadChange x (resetMemoryTwoStep x p) r))
        (ν.prod ν) ∧
      ∫ p, Real.exp (s * stepNormLoadChange x (resetMemoryTwoStep x p) r) ∂(ν.prod ν) ≤
        1 + (twoChoiceProbVec n r - 1 / (n : ℝ)) * s + (16 * S / (n : ℝ)) * s ^ 2 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let ν := (unifFinMeasure n hn).prod μ; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_inv : |s| ≤ 1 / S :=
    hs.trans (div_le_div_of_nonneg_left zero_le_one hμ.pos (by linarith [hμ.pos]))
  let l1 : Fin n → ℝ := fun i₁ ↦ (if binRank x i₁ = r then (1 : ℝ) else 0) - 1 / n
  let l2 : Fin n × Fin n → ℝ := fun ij ↦
    (if binRank x (chooseLighterHigherIndex x ij.1 ij.2) = r then (1 : ℝ) else 0) - 1 / n
  have hl1 : ∀ i₁, |l1 i₁| ≤ 1 := fun _ ↦ abs_centered_ind_le_one hn _
  have hl2 : ∀ ij, |l2 ij| ≤ 1 := fun _ ↦ abs_centered_ind_le_one hn _
  have hl1_m : Measurable l1 := .of_discrete; have hl2_m : Measurable l2 := .of_discrete
  have hnu_dom : Integrable (fun ew : Fin n × ℝ ↦ Real.exp (|s| * |ew.2|)) ν := by
    simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := unifFinMeasure n hn)).mul_prod
      (integrable_exp_abs_mul hμ hs_inv)
  have hfactor : ∀ p : (Fin n × ℝ) × (Fin n × ℝ),
      Real.exp (s * stepNormLoadChange x (resetMemoryTwoStep x p) r) =
        Real.exp (s * l1 p.1.1 * p.1.2) * Real.exp (s * l2 (p.1.1, p.2.1) * p.2.2) :=
    fun p ↦ by
      rw [stepNormLoadChange_resetMemoryTwoStep, mul_add, Real.exp_add]; congr 2 <;> ring
  have hg_int : Integrable (fun p : (Fin n × ℝ) × (Fin n × ℝ) ↦
      Real.exp (s * stepNormLoadChange x (resetMemoryTwoStep x p) r)) (ν.prod ν) := by
    simp_rw [hfactor]
    refine (hnu_dom.mul_prod hnu_dom).mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
    exact mul_le_mul (exp_mul_le_exp_abs (hl1 _)) (exp_mul_le_exp_abs (hl2 _))
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  refine ⟨hg_int, ?_⟩; simp_rw [hfactor] at hg_int ⊢
  let H : Fin n → ℝ := fun i₁ ↦ (∑ i₂ : Fin n, ∫ w₂, Real.exp (s * l2 (i₁, i₂) * w₂) ∂μ) / n
  have hH_m : Measurable H := .of_discrete
  have hinner2 : ∀ i₁, ∫ p₂ : Fin n × ℝ, Real.exp (s * l2 (i₁, p₂.1) * p₂.2) ∂ν = H i₁ :=
    fun i₁ ↦ (integral_prod _ (hnu_dom.mono' (by fun_prop) (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact exp_mul_le_exp_abs (hl2 _)))).trans
      (integral_unifFinMeasure hn fun j ↦ ∫ w₂, Real.exp (s * l2 (i₁, j) * w₂) ∂μ)
  have hp1_int : Integrable (fun p₁ : Fin n × ℝ ↦ Real.exp (s * l1 p₁.1 * p₁.2) * H p₁.1) ν :=
    (hnu_dom.mul_const (∑ j, ‖H j‖)).mono' (by fun_prop) (Eventually.of_forall fun p₁ ↦ by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul (exp_mul_le_exp_abs (hl1 _))
        (single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_univ _)) (norm_nonneg _)
        (Real.exp_nonneg _))
  rw [integral_prod _ hg_int]; simp_rw [integral_const_mul, hinner2]; rw [integral_prod _ hp1_int]
  simp_rw [integral_mul_const, integral_unifFinMeasure hn, H, mul_div_assoc', ← sum_div,
    div_div, ← sq, mul_sum]
  have hmgf1 : ∀ a : ℝ, |a| ≤ 1 → ∫ w, Real.exp (s * a * w) ∂μ ≤ 1 + a * s + S * a ^ 2 * s ^ 2 :=
    fun a ha ↦ (hμ.integral_exp_mul_le_of_abs_le (z := s * a) (by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg s) ha).trans hs_inv)).trans_eq
      (by ring)
  have hsum_pair : ∀ i₁ i₂ : Fin n,
      (∫ w₁, Real.exp (s * l1 i₁ * w₁) ∂μ) * (∫ w₂, Real.exp (s * l2 (i₁, i₂) * w₂) ∂μ) ≤
        1 + (l1 i₁ + l2 (i₁, i₂)) * s + (5 * S * s ^ 2 / (n : ℝ) ^ 2 +
          if binRank x i₁ = r ∨ binRank x i₂ = r then 5 * S * s ^ 2 else 0) := fun i₁ i₂ ↦ by
    have hmul := mul_le_mul (hmgf1 _ (hl1 i₁)) (hmgf1 _ (hl2 (i₁, i₂)))
      (integral_nonneg fun _ ↦ Real.exp_nonneg _)
      ((integral_nonneg fun _ ↦ Real.exp_nonneg _).trans (hmgf1 _ (hl1 i₁)))
    by_cases hhit : binRank x i₁ = r ∨ binRank x i₂ = r
    · rw [ite_eq_left hhit]
      have : 0 ≤ 5 * S * s ^ 2 / (n : ℝ) ^ 2 := by have := hμ.pos; positivity
      linarith [two_factor_quad_bound hμ.one_le zero_le_one le_rfl (hl1 i₁) (hl2 (i₁, i₂)) hs,
        show 5 * S * (1 : ℝ) ^ 2 * s ^ 2 = 5 * S * s ^ 2 by ring]
    · rw [ite_eq_right hhit]; push Not at hhit
      have hne : binRank x (chooseLighterHigherIndex x i₁ i₂) ≠ r := by
        rw [binRank_chooseLighterHigherIndex]
        rcases max_choice (binRank x i₁) (binRank x i₂) with hm | hm <;> simp [hm, hhit]
      linarith [two_factor_quad_bound hμ.one_le (by positivity)
        (div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) hn_pos.le)
        (show |l1 i₁| ≤ 1 / n by simp [l1, hhit.1, abs_of_pos, hn_pos])
        (show |l2 (i₁, i₂)| ≤ 1 / n by simp [l2, hne, abs_of_pos, hn_pos]) hs,
        show 5 * S * (1 / (n : ℝ)) ^ 2 * s ^ 2 = 5 * S * s ^ 2 / (n : ℝ) ^ 2 by ring]
  have hlin1 : ∑ i₁ : Fin n, l1 i₁ = 0 := by
    have h1 : (∑ i₁ : Fin n, if binRank x i₁ = r then (1 : ℝ) else 0) = 1 := by
      rw [← Equiv.sum_comp (binRank x).symm]; simp
    simp [l1, sum_sub_distrib, h1]; field_simp [hn_pos.ne']; ring
  have hlin2 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, l2 (i₁, i₂)) / (n : ℝ) ^ 2 =
      twoChoiceProbVec n r - 1 / n := by
    have : Nonempty (Fin n × Fin n) := ⟨⟨0, hn⟩, ⟨0, hn⟩⟩
    have hprob := rankProb_twoChoice hn x r
    rw [unifFinMeasure_prod_eq hn, measureReal_unifFintypeMeasure, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul] at hprob; simp only [Set.mem_ofPred_eq] at hprob
    have hsum_ind : (∑ i₁ : Fin n, ∑ i₂ : Fin n,
        if binRank x (chooseLighterHigherIndex x i₁ i₂) = r then (1 : ℝ) else 0) =
        ((univ.filter fun p : Fin n × Fin n ↦
          binRank x (chooseLighterHigherIndex x p.1 p.2) = r).card : ℝ) := by
      rw [← Fintype.sum_prod_type']; simp [sum_boole]
    simp_rw [l2, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_ind, sub_div, show (n : ℝ) * ((n : ℝ) * (1 / n)) / (n : ℝ) ^ 2 = 1 / n by
      field_simp [hn_pos.ne'], show (n : ℝ) ^ 2 = n * n by ring, hprob]
  let bad := univ.filter fun p : Fin n × Fin n ↦ binRank x p.1 = r ∨ binRank x p.2 = r
  have hbad_sub : bad ⊆ ({(binRank x).symm r} ×ˢ (univ : Finset (Fin n))) ∪
      ((univ : Finset (Fin n)) ×ˢ {(binRank x).symm r}) := by
    intro ⟨a, b⟩ hp
    simp only [bad, mem_filter, mem_univ, true_and] at hp
    rcases hp with h | h <;> simp [(binRank x).eq_symm_apply.mpr h]
  have hbad_card : (bad.card : ℝ) ≤ 2 * n := by
    exact_mod_cast (card_le_card hbad_sub).trans
      ((card_union_le _ _).trans_eq (by simp; ring))
  have hbad_sum : (∑ i₁ : Fin n, ∑ i₂ : Fin n,
      if binRank x i₁ = r ∨ binRank x i₂ = r then 5 * S * s ^ 2 else 0) =
      (bad.card : ℝ) * (5 * S * s ^ 2) := by rw [← Fintype.sum_prod_type']; simp [bad, sum_ite]
  have hsum_top : (∑ i₁ : Fin n, ∑ i₂ : Fin n, (1 + (l1 i₁ + l2 (i₁, i₂)) * s +
      (5 * S * s ^ 2 / (n : ℝ) ^ 2 +
        if binRank x i₁ = r ∨ binRank x i₂ = r then 5 * S * s ^ 2 else 0))) =
      (n : ℝ) ^ 2 + (∑ i₁ : Fin n, ∑ i₂ : Fin n, l2 (i₁, i₂)) * s +
        ((n : ℝ) ^ 2 * (5 * S * s ^ 2 / (n : ℝ) ^ 2) + (bad.card : ℝ) * (5 * S * s ^ 2)) := by
    simp_rw [add_mul, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [← mul_sum, ← sum_mul]
    rw [hlin1, zero_mul, mul_zero, zero_add, hbad_sum]
    ring
  refine (div_le_div_of_nonneg_right
    (sum_le_sum fun i₁ _ ↦ sum_le_sum fun i₂ _ ↦ hsum_pair i₁ i₂) (sq_nonneg _)).trans ?_
  rw [hsum_top, add_div, add_div, div_self (sq_pos_of_pos hn_pos).ne',
    mul_div_right_comm, hlin2, add_div, mul_div_cancel_left₀ _ (sq_pos_of_pos hn_pos).ne']
  have hnn : 0 ≤ 5 * S * s ^ 2 := by have := hμ.pos; positivity
  have hq1 : 5 * S * s ^ 2 / (n : ℝ) ^ 2 ≤ 5 * S * s ^ 2 / n :=
    div_le_div_of_nonneg_left hnn hn_pos (le_self_pow₀ (Nat.one_le_cast.mpr hn) (by decide))
  have hq2 : (bad.card : ℝ) * (5 * S * s ^ 2) / n ^ 2 ≤ 10 * S * s ^ 2 / n :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbad_card hnn)
      (sq_nonneg _)).trans_eq (by field_simp [hn_pos.ne']; ring)
  have h15 : 5 * S * s ^ 2 / (n : ℝ) + 10 * S * s ^ 2 / n = 15 * S * s ^ 2 / n := by ring
  have h16 : 15 * S * s ^ 2 / (n : ℝ) ≤ (16 * S / n) * s ^ 2 := by
    have hSs : 0 ≤ S * s ^ 2 := mul_nonneg hμ.pos.le (sq_nonneg s)
    rw [show (16 * S / (n : ℝ)) * s ^ 2 = (16 * S * s ^ 2) / n by ring]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  linarith [hq1, hq2, h15, h16]

private def resetTwoStepFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin n × ℝ)) where
  seq t := iidFiltration (Fin n × ℝ) (2 * t)
  mono' _ _ h := (iidFiltration (Fin n × ℝ)).mono (Nat.mul_le_mul_left 2 h)
  le' t := (iidFiltration (Fin n × ℝ)).le (2 * t)

private noncomputable def resetMainBoundConst : ℝ :=
  max (max (16 * driftMainConst (1 / 2)) (24 * driftMainConst (1 / 3)))
    (64 * driftMainRealConst (1 / 4))

private lemma resetMainBoundConst_ge : 256 ≤ resetMainBoundConst :=
  (by linarith [four_le_driftMainRealConst (1 / 4)] :
    256 ≤ 64 * driftMainRealConst (1 / 4)).trans (le_max_right _ _)

private lemma resetMemory_twoStep_coshPot_integral_le {n : ℕ} (hn2 : 2 ≤ n) {S : ℝ}
    {μ : Measure ℝ} (hμ : IsFiniteMgfWeight S μ) (t : ℕ) :
    let hn : 0 < n := by omega
    let P := iidMeasure ((unifFinMeasure n hn).prod μ)
    ∫ ω, coshPot (1 / (2048 * S)) (resetMemoryLoads hn (2 * t) ω) ∂P ≤
      resetMainBoundConst * (n : ℝ) := by
  intro hn P; have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let ν := (unifFinMeasure n hn).prod μ; let γ : ℝ := 1 / (2048 * S)
  let X2 : ℕ → (ℕ → Fin n × ℝ) → Fin n → ℝ := fun k ω ↦ resetMemoryLoads hn (2 * k) ω
  have hS0 : 0 < S := hμ.pos; have hγ_pos : 0 < γ := by positivity
  have hγ_mgf : |γ| ≤ 1 / (2 * S) := (abs_of_pos hγ_pos).symm ▸
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hγ_abs : |γ| ≤ 1 / S :=
    hγ_mgf.trans (div_le_div_of_nonneg_left zero_le_one hS0 (by linarith))
  have h_over : ∀ β : ℝ, |β| ≤ 1 / (2 * S) → ∀ k,
      P[fun ω ↦ overloadPot β (X2 (k + 1) ω) - overloadPot β (X2 k ω) |
        resetTwoStepFiltration n k] ≤ᵐ[P] fun ω ↦ ∑ r, overloadPotBin β (X2 k ω) r *
          ((twoChoiceProbVec n r - 1 / n) * β + (16 * S / n) * β ^ 2) := fun β hβ k ↦ by
    let φ : (Fin n → ℝ) × ((Fin n × ℝ) × (Fin n × ℝ)) → ℝ := fun q ↦
      overloadPot β (resetMemoryTwoStep q.1 q.2) - overloadPot β q.1
    have hφ_m : StronglyMeasurable φ :=
      (((continuous_overloadPot β).measurable.comp measurable_resetMemoryTwoStep).sub
        ((continuous_overloadPot β).measurable.comp measurable_fst)).stronglyMeasurable
    have hβ_int : ∀ j, Integrable (fun ω ↦ overloadPot β (X2 j ω)) P := fun j ↦
      (integrable_potentials_resetMemoryLoads hn hμ (hβ.trans (div_le_div_of_nonneg_left
        zero_le_one hS0 (by linarith))) (2 * j)).1
    have hdiff : (fun ω ↦ overloadPot β (X2 (k + 1) ω) - overloadPot β (X2 k ω)) =
        fun ω ↦ φ (X2 k ω, (ω (2 * k), ω (2 * k + 1))) :=
      funext fun ω ↦ by dsimp only [φ, X2]; rw [resetMemoryLoads_two_step]
    rw [hdiff]
    filter_upwards [condExp_iidFiltration_pair_ae_eq ν (adapted_resetMemoryLoads hn (2 * k))
      hφ_m (hdiff ▸ (hβ_int (k + 1)).sub (hβ_int k))] with ω hω
    rw [show resetTwoStepFiltration n k = iidFiltration (Fin n × ℝ) (2 * k) from rfl, hω]
    have hmgf := fun r ↦ resetMemory_twoStep_mgf_le hn hμ (X2 k ω) r hβ
    exact (integral_overloadPot_sub_le_of_mgf (X2 k ω) (fun r ↦ (hmgf r).1)
      (fun r ↦ (hmgf r).2)).2
  have hΦ_drift : ∀ k, P[fun ω ↦ overloadPot γ (X2 (k + 1) ω) - overloadPot γ (X2 k ω) |
      resetTwoStepFiltration n k] ≤ᵐ[P] fun ω ↦ ∑ r, overloadPotBin γ (X2 k ω) r *
        ((twoChoiceProbVec n r - 1 / n) * 1 * γ + 16 * S * 1 * (γ ^ 2 / n)) :=
    fun k ↦ (h_over γ hγ_mgf k).mono fun _ hω ↦ hω.trans_eq (sum_congr rfl fun _ _ ↦ by ring)
  have hΨ_drift : ∀ k, P[fun ω ↦ underloadPot γ (X2 (k + 1) ω) - underloadPot γ (X2 k ω) |
      resetTwoStepFiltration n k] ≤ᵐ[P] fun ω ↦ ∑ r, underloadPotBin γ (X2 k ω) r *
        ((1 / n - twoChoiceProbVec n r) * 1 * γ + 16 * S * 1 * (γ ^ 2 / n)) :=
    fun k ↦ (underload_condExp_of_overload (h_over (-γ) (by simpa using hγ_mgf) k)).mono
      fun _ hω ↦ hω.trans_eq (sum_congr rfl fun _ _ ↦ by ring)
  have hd0 : IsCondD0 (twoChoiceProbVec n) :=
    onePlusBetaProbVec_one n ▸ isCondD0_onePlusBetaProbVec hn ⟨zero_le_one, le_rfl⟩
  have hΦ_int : ∀ k, Integrable (fun ω ↦ overloadPot γ (X2 k ω)) P :=
    fun k ↦ (integrable_potentials_resetMemoryLoads hn hμ hγ_abs (2 * k)).1
  have hΨ_int : ∀ k, Integrable (fun ω ↦ underloadPot γ (X2 k ω)) P :=
    fun k ↦ (integrable_potentials_resetMemoryLoads hn hμ hγ_abs (2 * k)).2.1
  have hX0 : X2 0 = fun _ ↦ 0 := funext (resetMemoryLoads_zero hn)
  by_cases hn4 : n ≤ 3
  · have go_zero : ∀ δ ε : ℝ, IsGridQuantile n δ → ε ∈ Set.Ioo 0 1 → 1 / 8 ≤ ε * δ →
        IsCondC1 δ ε (twoChoiceProbVec n) → 8 * driftMainConst δ / δ ≤ resetMainBoundConst →
        ∫ ω, coshPot γ (X2 t ω) ∂P ≤ resetMainBoundConst * (n : ℝ) :=
      fun δ ε hgrid hε h8 hc1 hC ↦
        ((coshPot_drift_and_integral_le_of_zero (resetTwoStepFiltration n) hgrid hε
          (by positivity : 0 < 16 * S) zero_lt_one ⟨hγ_pos, by
            dsimp only [γ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩
          (p := fun _ _ ↦ twoChoiceProbVec n) hX0 hΦ_int hΨ_int
          (fun _ ↦ Eventually.of_forall fun _ ↦ ⟨hd0.isProbVec, hc1⟩) hΦ_drift hΨ_drift
        ).2 t).trans (mul_le_mul_of_nonneg_right hC (by positivity))
    rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
    · exact go_zero (1 / 2) (1 / 2) (isGridQuantile_iff.mpr ⟨1, le_rfl, by decide, by norm_num⟩)
        (by norm_num) (by norm_num) (isCondC1_of_isCondD0_of_isCondD1
          (isGridQuantile_iff.mpr ⟨1, le_rfl, by decide, by norm_num⟩) hd0 (by
            simpa only [Nat.cast_one, Nat.cast_ofNat] using (isCondD1_iff_of_monotone_of_eq_div
              (k₀ := 1) (ε := 1 / 2) hd0.monotone le_rfl (by decide)).mpr
              ⟨by norm_num, by norm_num [twoChoiceProbVec_apply]⟩))
        ((by ring : 8 * driftMainConst (1 / 2) / (1 / 2) = 16 * driftMainConst (1 / 2)).symm ▸
          (le_max_left _ _).trans (le_max_left _ _))
    · exact go_zero (1 / 3) (2 / 3) (isGridQuantile_iff.mpr ⟨1, le_rfl, by decide, by norm_num⟩)
        (by norm_num) (by norm_num) (isCondC1_of_isCondD0_of_isCondD1
          (isGridQuantile_iff.mpr ⟨1, le_rfl, by decide, by norm_num⟩) hd0 (by
            simpa only [Nat.cast_one, Nat.cast_ofNat] using (isCondD1_iff_of_monotone_of_eq_div
              (k₀ := 1) (ε := 2 / 3) hd0.monotone le_rfl (by decide)).mpr
              ⟨by norm_num, by norm_num [twoChoiceProbVec_apply]⟩))
        ((by ring : 8 * driftMainConst (1 / 3) / (1 / 3) = 24 * driftMainConst (1 / 3)).symm ▸
          (le_max_right _ _).trans (le_max_left _ _))
  · have hnδ : 1 ≤ (n : ℝ) * (1 / 4) := by
      linarith [show (4 : ℝ) ≤ (n : ℝ) from Nat.ofNat_le_cast.mpr (by omega : 4 ≤ n)]
    have hc1 : IsCondC1 (1 / 4) (1 / 2) (twoChoiceProbVec n) :=
      dChoiceProbVec_two n ▸ isCondC1_dChoiceProbVec hn (by decide)
    have hC : 16 * driftMainRealConst (1 / 4) / (1 / 4) ≤ resetMainBoundConst :=
      (by ring : 16 * driftMainRealConst (1 / 4) / (1 / 4) =
        64 * driftMainRealConst (1 / 4)).symm ▸ le_max_right _ _
    exact ((coshPot_drift_and_integral_le_of_isCondC1 (resetTwoStepFiltration n) (by norm_num)
      hnδ (by norm_num) (by positivity : 0 < 16 * S) zero_lt_one ⟨hγ_pos, by
        dsimp only [γ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith⟩
      (p := fun _ _ ↦ twoChoiceProbVec n) hX0 hΦ_int hΨ_int
      (fun _ ↦ Eventually.of_forall fun _ ↦ ⟨hd0.isProbVec, hc1⟩) hΦ_drift hΨ_drift).2 t).trans
      (mul_le_mul_of_nonneg_right hC (by positivity))

/-- Theorem 6.7 (`arXiv:2308.11083`): for every
`IsFiniteMgfWeight S μ`, there exists $\kappa > 0$ such that for all $n \ge 1$ and $m \ge 0$,
$\mathbb{P}(\max_{i \in [n]} |y_i^m| \le \kappa S \log n) \ge 1 - n^{-2}$. -/
theorem resetMemory_maxAbsNormLoad_le :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n : ℕ} (hn : 0 < n) {S : ℝ} {μ : Measure ℝ},
      IsFiniteMgfWeight S μ → ∀ m : ℕ,
      1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure ((unifFinMeasure n hn).prod μ)).real
        {ω | maxAbsNormLoad (resetMemoryLoads hn m ω) ≤ κ * S * Real.log (n : ℝ)} := by
  let M := resetMainBoundConst
  let κ : ℝ := 6147 + (2048 * Real.log (2 * M) + Real.log 6) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM1 : 1 ≤ M := by linarith [resetMainBoundConst_ge]
  have hκ0 : 0 < κ := by
    have := Real.log_nonneg (by linarith : 1 ≤ 2 * M)
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6); dsimp only [κ]; positivity
  refine ⟨κ, hκ0, fun {n} hn {S} {μ} hμ m ↦ ?_⟩
  rcases lt_or_ge n 2 with hn1 | hn2
  · have : n = 1 := by omega
    subst this; simp only [Nat.cast_one, inv_one, one_pow, sub_self]; exact measureReal_nonneg
  · have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    let ν := (unifFinMeasure n hn).prod μ; let P := iidMeasure ν; let t : ℕ := m / 2
    have hS0 : 0 < S := hμ.pos; have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2
    have hn_pos : (0 : ℝ) < n := by linarith
    let γ : ℝ := 1 / (2048 * S)
    let L : ℝ := ((Real.log (2 * M) / Real.log 2 + 3) / γ) * Real.log (n : ℝ)
    have hγ_pos : 0 < γ := by positivity
    have hγ_abs : |γ| ≤ 1 / S := (abs_of_pos hγ_pos).symm ▸
      div_le_div_of_nonneg_left zero_le_one hS0 (by linarith)
    have heven_tail : 1 - 1 / (2 * (n : ℝ) ^ 2) ≤
        P.real {ω | maxAbsNormLoad (resetMemoryLoads hn (2 * t) ω) ≤ L} :=
      measureReal_maxAbsNormLoad_le_of_coshPot_mul hn2 hγ_pos hM1 (by norm_num : (1 : ℝ) ≤ 2)
        (integrable_potentials_resetMemoryLoads hn hμ hγ_abs (2 * t)).2.2
        (resetMemory_twoStep_coshPot_integral_le hn2 hμ t)
    let T : ℝ := S * (3 * Real.log (n : ℝ) + Real.log 6)
    have hsum_le : L + T ≤ κ * S * Real.log (n : ℝ) := by
      have h6 : Real.log (6 : ℝ) ≤ (Real.log 6 / Real.log 2) * Real.log (n : ℝ) :=
        (div_mul_cancel₀ _ hlog2.ne').symm.trans_le (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by norm_num) hn_r) (div_nonneg (Real.log_nonneg (by norm_num))
            hlog2.le))
      have hL : L = S * ((2048 * Real.log (2 * M) / Real.log 2 + 6144) * Real.log (n : ℝ)) := by
        dsimp only [L, γ]; field_simp [hS0.ne']; ring
      rw [hL, show κ * S * Real.log (n : ℝ) =
        S * ((2048 * Real.log (2 * M) / Real.log 2 + 6144) * Real.log (n : ℝ)) +
          S * (3 * Real.log (n : ℝ) + (Real.log 6 / Real.log 2) * Real.log (n : ℝ)) by
        dsimp only [κ]; ring]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hS0.le)
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · rw [show m = 2 * t by omega]
      have h2n : 1 / (2 * (n : ℝ) ^ 2) ≤ (n : ℝ)⁻¹ ^ 2 := inv_pow (n : ℝ) 2 ▸
        (one_div ((n : ℝ) ^ 2)).symm ▸ div_le_div_of_nonneg_left zero_le_one
          (sq_pos_of_pos hn_pos) (by linarith [sq_nonneg (n : ℝ)])
      have hT0 : 0 ≤ T := by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ n)
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6); dsimp only [T]; positivity
      exact (by linarith : 1 - (n : ℝ)⁻¹ ^ 2 ≤ 1 - 1 / (2 * (n : ℝ) ^ 2)).trans
        (heven_tail.trans (measureReal_mono fun ω hω ↦ by
          rw [Set.mem_ofPred_eq] at hω ⊢; linarith))
    · rw [show m = 2 * t + 1 by omega]
      let E1 := {ω | maxAbsNormLoad (resetMemoryLoads hn (2 * t) ω) ≤ L}
      let E2 : Set (ℕ → Fin n × ℝ) := {ω | |(ω (2 * t)).2| ≤ T}
      have hE1_m : MeasurableSet E1 := (measurable_maxAbsNormLoad.comp
        ((adapted_resetMemoryLoads hn (2 * t)).mono ((iidFiltration _).le _) le_rfl))
        measurableSet_Iic
      have hW_m : Measurable (fun ω : ℕ → Fin n × ℝ ↦ (ω (2 * t)).2) :=
        measurable_snd.comp (measurable_pi_apply (2 * t))
      have hE2_m : MeasurableSet E2 := (continuous_abs.measurable.comp hW_m) measurableSet_Iic
      have hW_map : P.map (fun ω : ℕ → Fin n × ℝ ↦ (ω (2 * t)).2) = μ := by
        rw [show (fun ω : ℕ → Fin n × ℝ ↦ (ω (2 * t)).2) = Prod.snd ∘ fun ω ↦ ω (2 * t) from rfl,
          ← Measure.map_map measurable_snd (measurable_pi_apply (2 * t)),
          (hasLaw_iidMeasure_eval ν (2 * t)).map_eq, ← Measure.snd, Measure.snd_prod]
      have hE2c_le : P.real E2ᶜ ≤ 1 / (2 * (n : ℝ) ^ 2) := by
        have hae : ∀ᵐ ω ∂P, 0 ≤ (ω (2 * t)).2 :=
          (ae_map_iff hW_m.aemeasurable measurableSet_Ici).mp (hW_map ▸ hμ.ae_nonneg)
        have hae_le : P.real E2ᶜ ≤ μ.real (Set.Ioi T) := by
          rw [show E2ᶜ = {ω | T < |(ω (2 * t)).2|} by ext; simp [E2],
            ← hW_map, map_measureReal_apply hW_m measurableSet_Ioi,
            measureReal_def, measureReal_def]
          refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
          filter_upwards [hae] with ω hω hT
          rw [Set.mem_preimage, Set.mem_Ioi]; rwa [abs_of_nonneg hω] at hT
        have hexpT : 3 * Real.exp (-T / S) = 1 / (2 * (n : ℝ) ^ 3) := by
          rw [show -T / S = -(3 * Real.log (n : ℝ) + Real.log 6) by
              dsimp only [T]; field_simp [hS0.ne'], Real.exp_neg, Real.exp_add,
            show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hn_pos, Real.exp_log (by norm_num)]; ring
        exact hae_le.trans ((hμ.measureReal_gt_le T).trans (hexpT ▸
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)))
      have hE1c := measureReal_add_measureReal_compl₀ hE1_m.nullMeasurableSet (μ := P)
      have hE12c := measureReal_add_measureReal_compl₀
        (hE1_m.inter hE2_m).nullMeasurableSet (μ := P)
      rw [probReal_univ] at hE1c hE12c
      have hu := (Set.compl_inter E1 E2).symm ▸ measureReal_union_le E1ᶜ E2ᶜ (μ := P)
      have hinv : (n : ℝ)⁻¹ ^ 2 = 1 / (2 * (n : ℝ) ^ 2) + 1 / (2 * (n : ℝ) ^ 2) := by
        rw [inv_pow]; ring
      exact (by linarith : 1 - (n : ℝ)⁻¹ ^ 2 ≤ P.real (E1 ∩ E2)).trans (measureReal_mono
        fun ω ⟨h1, h2⟩ ↦ by
          rw [Set.mem_ofPred_eq] at h1 h2 ⊢; rw [resetMemoryLoads_even_succ]
          exact (maxAbsNormLoad_update_add_le _ _ _).trans ((add_le_add h1 h2).trans hsum_le))

/-- Variant of Theorem 6.7 for `IsFiniteMgfZeta`. -/
theorem resetMemory_maxAbsNormLoad_le_of_zeta :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n : ℕ} (hn : 0 < n) {ζ M : ℝ} {μ : Measure ℝ},
      IsFiniteMgfZeta ζ M μ → ∀ m : ℕ,
      1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure ((unifFinMeasure n hn).prod μ)).real
        {ω | maxAbsNormLoad (resetMemoryLoads hn m ω) ≤
          κ * finiteMgfParam ζ M * Real.log (n : ℝ)} := by
  obtain ⟨κ, hκ, hmain⟩ := resetMemory_maxAbsNormLoad_le
  exact ⟨κ, hκ, fun {n} hn {ζ M} {μ} hμ m ↦ hmain hn hμ.isFiniteMgfWeight_finiteMgfParam m⟩

end ResetMemory

/-! ### 2. The $b$-Batched Setting -/

section BatchedSetting

private lemma batchedTraj_zero {n : ℕ} (hn : 0 < n) (b : ℕ)
    (pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ) (ω : ℕ → Fin b → ℝ) :
    batchedTraj hn b pStep 0 ω = 0 := by rw [batchedTraj_def, iidTraj_zero]
private lemma batchedTraj_succ {n : ℕ} (hn : 0 < n) (b : ℕ)
    (pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ) (t : ℕ) (ω : ℕ → Fin b → ℝ) :
    batchedTraj hn b pStep (t + 1) ω = batchedStep hn
      (pStep t (batchedTraj hn b pStep t ω)) (batchedTraj hn b pStep t ω) (ω t) := by
  rw [batchedTraj_def, iidTraj_succ]

private lemma measurable_batchedStep {n b : ℕ} (hn : 0 < n)
    {p : (Fin n → ℝ) → Fin n → ℝ} (hp : Measurable p) :
    Measurable (Function.uncurry fun x (u : Fin b → ℝ) ↦ batchedStep hn (p x) x u) := by
  simp_rw [batchedStep_def]
  exact measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_fst).add
    (Finset.measurable_sum univ fun j _ ↦ Measurable.ite (measurableSet_eq_fun
      ((measurable_invCdfRank hn).comp ((hp.comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)))
      ((measurable_binRank_apply i).comp measurable_fst)) measurable_const measurable_const)

private lemma batchedStep_diff_abs_le {n b : ℕ} (hn : 0 < n) (p : Fin n → ℝ) (u : Fin b → ℝ)
    (r : Fin n) :
    |(∑ j : Fin b, if invCdfRank hn p (u j) = r then (1 : ℝ) else 0) - (b : ℝ) / (n : ℝ)| ≤
      (b : ℝ) := by
  have h0 : 0 ≤ ∑ j : Fin b, if invCdfRank hn p (u j) = r then (1 : ℝ) else 0 :=
    sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hb : (∑ j : Fin b, if invCdfRank hn p (u j) = r then (1 : ℝ) else 0) ≤ (b : ℝ) :=
    (sum_le_sum (g := fun _ : Fin b ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> norm_num).trans_eq
      (by simp)
  have hbn : (b : ℝ) / n ≤ b := div_le_self (Nat.cast_nonneg b) (Nat.one_le_cast.mpr hn)
  rw [abs_le]; constructor <;> linarith [show 0 ≤ (b : ℝ) / (n : ℝ) by positivity]

/-- One-round MGF estimate in the $b$-batched setting. -/
theorem batchedStep_mgf_le {n b : ℕ} (hn : 0 < n) (hb : n ≤ b) {C : ℝ} (hC : 1 ≤ C)
    {p : Fin n → ℝ} (hp : IsProbVec p) (hc2 : IsCondC2 C p) (x : Fin n → ℝ) (r : Fin n)
    {s : ℝ} (hs : |s| ≤ (n : ℝ) / (2 * C * (b : ℝ))) :
    Integrable (fun u ↦ Real.exp (s * stepNormLoadChange x (batchedStep hn p x u) r))
        (Measure.pi fun _ : Fin b ↦ unif01Measure) ∧
      ∫ u, Real.exp (s * stepNormLoadChange x (batchedStep hn p x u) r)
          ∂(Measure.pi fun _ : Fin b ↦ unif01Measure) ≤
        1 + (p r - 1 / (n : ℝ)) * (b : ℝ) * s +
          (5 * C ^ 2 * (b : ℝ) / (n : ℝ)) * (b : ℝ) * (s ^ 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hC0 : 0 < C := by linarith
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (lt_of_lt_of_le hn hb)
  have hnb : (n : ℝ) ≤ b := Nat.cast_le.mpr hb
  have hs1 : |s| ≤ 1 := hs.trans ((div_le_one (by positivity : 0 < 2 * C * b)).mpr (by nlinarith))
  have hstep := batchedStep_normLoad_and_mgf (b := b) hn hp x r s
  have hint : Integrable (fun u ↦ Real.exp (s * stepNormLoadChange x (batchedStep hn p x u) r))
      (Measure.pi fun _ : Fin b ↦ unif01Measure) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by
      simp_rw [stepNormLoadChange_apply, hstep.1]
      exact Real.continuous_exp.measurable.comp (measurable_const.mul ((Finset.measurable_sum
        univ fun j _ ↦ Measurable.ite (measurableSet_eq_fun ((measurable_invCdfRank hn).comp
          (measurable_const.prodMk (measurable_pi_apply j))) measurable_const)
          measurable_const measurable_const).sub measurable_const))))
      (Real.exp (|s| * b)) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), stepNormLoadChange_apply, hstep.1 u]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (batchedStep_diff_abs_le hn p u r)
        (abs_nonneg s)))
  refine ⟨hint, ?_⟩; simp_rw [stepNormLoadChange_apply]; rw [hstep.2.2]
  have hpr0 := hp.nonneg r; have hpr1 := hp.le_one r
  have hbase : 0 ≤ 1 + p r * (Real.exp s - 1) := by have := Real.exp_pos s; nlinarith
  have hlin1 : 1 + p r * (Real.exp s - 1) ≤ 1 + p r * (s + s ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left
      (by linarith [exp_le_one_add_add_sq hs1] : Real.exp s - 1 ≤ s + s ^ 2) hpr0]
  have hpow_le : (1 + p r * (Real.exp s - 1)) ^ b ≤ Real.exp ((b : ℝ) * (p r * (s + s ^ 2))) :=
    (pow_le_pow_left₀ hbase (hlin1.trans
      (by linarith [Real.add_one_le_exp (p r * (s + s ^ 2))])) b).trans_eq
      (Real.exp_nat_mul _ b).symm
  let v : ℝ := (p r - 1 / n) * b * s + p r * b * s ^ 2
  have hexp_v : (1 + p r * (Real.exp s - 1)) ^ b * Real.exp (-s * b / n) ≤ Real.exp v :=
    (mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add]; congr 1; dsimp only [v]; ring)
  have hp_diff : |p r - 1 / (n : ℝ)| ≤ C / n := by
    have := hc2.le r; have : 1 / (n : ℝ) ≤ C / n := div_le_div_of_nonneg_right hC hn_pos.le
    rw [abs_le]; constructor <;> linarith [show 0 ≤ 1 / (n : ℝ) by positivity]
  have hv_abs : |v| ≤ 2 * (C / n) * b * |s| := by
    have ht1 : |(p r - 1 / (n : ℝ)) * b * s| ≤ (C / n) * b * |s| := by
      rw [abs_mul, abs_mul, abs_of_pos hb_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_diff hb_pos.le)
        (abs_nonneg s)
    have ht2 : |p r * b * s ^ 2| ≤ (C / n) * b * |s| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hpr0, abs_of_pos hb_pos, abs_pow]
      exact (mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg s] : |s| ^ 2 ≤ |s|)
        (by positivity)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hc2.le r) hb_pos.le) (abs_nonneg s))
    exact (abs_add_le _ _).trans (by linarith)
  have hexp_taylor := hexp_v.trans (exp_le_one_add_add_sq (hv_abs.trans
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
      (by field_simp [hn_pos.ne', hC0.ne', hb_pos.ne']))))
  have hv_sq : v ^ 2 ≤ 4 * C ^ 2 * b ^ 2 / n ^ 2 * s ^ 2 := by
    rw [← sq_abs v]; refine (pow_le_pow_left₀ (abs_nonneg v) hv_abs 2).trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, div_pow, sq_abs]; ring
  have hpr_le : p r * (b : ℝ) ≤ C ^ 2 * (b : ℝ) ^ 2 / (n : ℝ) ^ 2 :=
    ((mul_le_mul_of_nonneg_right (hc2.le r) hb_pos.le).trans_eq (by ring)).trans
      ((mul_le_mul (by nlinarith)
        (le_self_pow₀ (n := 2) ((one_le_div hn_pos).mpr hnb) (by decide))
        (by positivity) (sq_nonneg C)).trans_eq (by ring))
  have := mul_le_mul_of_nonneg_right hpr_le (sq_nonneg s)
  have h5 : 4 * C ^ 2 * (b : ℝ) ^ 2 / (n : ℝ) ^ 2 * s ^ 2 +
      C ^ 2 * (b : ℝ) ^ 2 / (n : ℝ) ^ 2 * s ^ 2 =
      (5 * C ^ 2 * (b : ℝ) / (n : ℝ)) * (b : ℝ) * (s ^ 2 / (n : ℝ)) := by ring
  dsimp only [v] at hexp_taylor hv_sq; linarith

private lemma maxAbsNormLoad_batchedTraj_le {n b : ℕ} (hn : 0 < n)
    {pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ t x, IsProbVec (pStep t x))
    (t : ℕ) (ω : ℕ → Fin b → ℝ) :
    maxAbsNormLoad (batchedTraj hn b pStep t ω) ≤ (t : ℝ) * (b : ℝ) := by
  induction t with
  | zero => simp [batchedTraj_zero]
  | succ t ih =>
    rw [batchedTraj_succ, maxAbsNormLoad_eq_sup'_normLoad hn]; refine sup'_le _ _ fun i _ ↦ ?_
    let x := batchedTraj hn b pStep t ω
    have hstep := (batchedStep_normLoad_and_mgf (b := b) hn (hp t x) x (binRank x i) 0).1 (ω t)
    rw [Equiv.symm_apply_apply, sortedNormLoad_binRank] at hstep
    have hdiff : |normLoad (batchedStep hn (pStep t x) x (ω t)) i - normLoad x i| ≤ (b : ℝ) :=
      hstep ▸ batchedStep_diff_abs_le hn (pStep t x) (ω t) (binRank x i)
    rw [show normLoad (batchedStep hn (pStep t x) x (ω t)) i = normLoad x i +
      (normLoad (batchedStep hn (pStep t x) x (ω t)) i - normLoad x i) by ring]
    push_cast; exact (abs_add_le _ _).trans (by linarith [abs_normLoad_le_maxAbsNormLoad x i])

/-- Section 6.7 $b$-batched upper bound (`arXiv:2308.11083`):
$\mathbb{P}(\max_{i \in [n]} |y_i^t| \le \kappa \varepsilon^{-1} (b / n) \log n) \ge 1 - n^{-2}$
at every round $t \ge 0$, where $\kappa > 0$ depends only on $\delta$ and $C$. -/
theorem batched_maxAbsNormLoad_le {δ C : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hC : 1 ≤ C) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n b : ℕ} (hn : 0 < n), 1 ≤ (n : ℝ) * δ → n ≤ b →
      ∀ {ε : ℝ}, ε ∈ Set.Ioo 0 1 → ∀ {pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ},
      (∀ t, Measurable (pStep t)) → (∀ t x, IsProbVec (pStep t x)) →
      (∀ t x, IsCondC1 δ ε (pStep t x)) → (∀ t x, IsCondC2 C (pStep t x)) → ∀ t : ℕ,
      1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure (Measure.pi fun _ : Fin b ↦ unif01Measure)).real
        {ω | maxAbsNormLoad (batchedTraj hn b pStep t ω) ≤
          κ * (1 / ε) * ((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)} := by
  let M : ℝ := 16 * driftMainRealConst δ / δ
  have hM_ge : 64 ≤ M := (le_div_iff₀ hδ.1).mpr
    (by nlinarith [four_le_driftMainRealConst δ, hδ.1, hδ.2])
  let κ : ℝ := (80 * C ^ 2 / δ) * (3 + Real.log M / Real.log 2)
  have hκ0 : 0 < κ := by
    have := Real.log_nonneg (by linarith : 1 ≤ M); have := Real.log_pos one_lt_two
    have := hδ.1; dsimp only [κ]; positivity
  refine ⟨κ, hκ0, fun {n b} hn hnδ hb {ε} hε {pStep} hp_m hp_p hp_c1 hp_c2 t ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hC0 : 0 < C := by linarith
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (lt_of_lt_of_le hn hb)
  have hn2 : 2 ≤ n := by
    by_contra hlt; have : n = 1 := by omega
    subst this; simp only [Nat.cast_one, one_mul] at hnδ; linarith [hδ.2]
  let ν := Measure.pi (fun _ : Fin b ↦ unif01Measure); let P := iidMeasure ν
  let X := batchedTraj hn b pStep; let R : ℝ := b
  let K : ℝ := 5 * C ^ 2 * b / n; let γ : ℝ := ε * δ * n / (80 * C ^ 2 * b)
  have hK_pos : 0 < K := by positivity
  have hγ_pos : 0 < γ := by have := hε.1; have := hδ.1; positivity
  have hγ_mgf : γ ≤ (n : ℝ) / (2 * C * b) := by
    have hεδ1 : ε * δ ≤ 1 := by nlinarith [hε.1, hε.2, hδ.1, hδ.2]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hn_pos.le hb_pos.le, show ε * δ * (2 * C) ≤ 80 * C ^ 2 by nlinarith]
  have hX_m : ∀ k, Measurable[iidFiltration (Fin b → ℝ) k] (X k) :=
    fun k ↦ adapted_batchedTraj hn b hp_m k
  have hX_int : ∀ k, Integrable (fun ω ↦ overloadPot γ (X k ω)) P ∧
      Integrable (fun ω ↦ underloadPot γ (X k ω)) P ∧ Integrable (fun ω ↦ coshPot γ (X k ω)) P :=
    fun k ↦ integrable_potentials_of_bounded P ((hX_m k).mono ((iidFiltration _).le k) le_rfl)
      (maxAbsNormLoad_batchedTraj_le hn hp_p k) γ
  have h_over : ∀ β : ℝ, |β| ≤ (n : ℝ) / (2 * C * b) → ∀ k,
      P[fun ω ↦ overloadPot β (X (k + 1) ω) - overloadPot β (X k ω) |
        iidFiltration (Fin b → ℝ) k] ≤ᵐ[P] fun ω ↦ ∑ r, overloadPotBin β (X k ω) r *
          ((pStep k (X k ω) r - 1 / n) * R * β + K * R / n * β ^ 2) := fun β hβ k ↦ by
    let φ : (Fin n → ℝ) × (Fin b → ℝ) → ℝ := fun q ↦
      overloadPot β (batchedStep hn (pStep k q.1) q.1 q.2) - overloadPot β q.1
    have hφ_m : StronglyMeasurable φ :=
      (((continuous_overloadPot β).measurable.comp (measurable_batchedStep hn (hp_m k))).sub
        ((continuous_overloadPot β).measurable.comp measurable_fst)).stronglyMeasurable
    have hdiff : (fun ω ↦ overloadPot β (X (k + 1) ω) - overloadPot β (X k ω)) =
        fun ω ↦ φ (X k ω, ω k) := funext fun ω ↦ by dsimp only [φ, X]; rw [batchedTraj_succ]
    have hβ_int : ∀ j, Integrable (fun ω ↦ overloadPot β (X j ω)) P := fun j ↦
      (integrable_potentials_of_bounded P ((hX_m j).mono ((iidFiltration _).le j) le_rfl)
        (maxAbsNormLoad_batchedTraj_le hn hp_p j) β).1
    rw [hdiff]
    filter_upwards [condExp_iidFiltration_eval_ae_eq ν (hX_m k) hφ_m
      (hdiff ▸ (hβ_int (k + 1)).sub (hβ_int k))] with ω hω
    rw [hω]
    have hm := fun r ↦
      batchedStep_mgf_le hn hb hC (hp_p k (X k ω)) (hp_c2 k (X k ω)) (X k ω) r hβ
    exact (integral_overloadPot_sub_le_of_mgf (X k ω)
      (ℓ₁ := fun r ↦ (pStep k (X k ω) r - 1 / n) * R) (ℓ₂ := fun _ ↦ K * R / n)
      (fun r ↦ (hm r).1) (fun r ↦ (hm r).2.trans_eq (by dsimp only [R, K]; ring))).2
  have hΦ_drift : ∀ k, P[fun ω ↦ overloadPot γ (X (k + 1) ω) - overloadPot γ (X k ω) |
      iidFiltration (Fin b → ℝ) k] ≤ᵐ[P] fun ω ↦ ∑ r, overloadPotBin γ (X k ω) r *
        ((pStep k (X k ω) r - 1 / n) * R * γ + K * R * (γ ^ 2 / n)) := fun k ↦
    (h_over γ (by rwa [abs_of_pos hγ_pos]) k).mono fun _ hω ↦
      hω.trans_eq (sum_congr rfl fun _ _ ↦ by ring)
  have hΨ_drift : ∀ k, P[fun ω ↦ underloadPot γ (X (k + 1) ω) - underloadPot γ (X k ω) |
      iidFiltration (Fin b → ℝ) k] ≤ᵐ[P] fun ω ↦ ∑ r, underloadPotBin γ (X k ω) r *
        ((1 / n - pStep k (X k ω) r) * R * γ + K * R * (γ ^ 2 / n)) := fun k ↦
    (underload_condExp_of_overload (h_over (-γ) (by rwa [abs_neg, abs_of_pos hγ_pos]) k)).mono
      fun _ hω ↦ hω.trans_eq (sum_congr rfl fun _ _ ↦ by ring)
  have hcosh_le := (coshPot_drift_and_integral_le_of_isCondC1 (iidFiltration (Fin b → ℝ)) hδ hnδ
    hε hK_pos hb_pos ⟨hγ_pos, le_of_eq (by
      dsimp only [γ, K]; field_simp [hn_pos.ne', hb_pos.ne', hC0.ne']; ring)⟩
    (p := fun k ω ↦ pStep k (X k ω)) (funext (batchedTraj_zero hn b pStep))
    (fun k ↦ (hX_int k).1) (fun k ↦ (hX_int k).2.1)
    (fun k ↦ Eventually.of_forall fun ω ↦ ⟨hp_p k (X k ω), hp_c1 k (X k ω)⟩)
    hΦ_drift hΨ_drift).2 t
  have hm := measureReal_maxAbsNormLoad_le_of_coshPot_mul hn2 hγ_pos (by linarith [hM_ge]) le_rfl
    (hX_int t).2.2 hcosh_le
  rw [show 1 - 1 / (1 * (n : ℝ) ^ 2) = 1 - (n : ℝ)⁻¹ ^ 2 by rw [one_mul, inv_pow, one_div],
    show Real.log (1 * M) = Real.log M by rw [one_mul],
    show ((Real.log M / Real.log 2 + 3) / γ) * Real.log (n : ℝ) =
      κ * (1 / ε) * ((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ) by
      dsimp only [κ, γ]; field_simp [hε.1.ne', hδ.1.ne', hn_pos.ne', hb_pos.ne', hC0.ne']; ring]
    at hm
  exact hm

/-- Multiple-of-$b$ ball-count formulation of `batched_maxAbsNormLoad_le`. -/
theorem batched_maxAbsNormLoad_le_of_dvd {δ C : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hC : 1 ≤ C) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n b : ℕ} (hn : 0 < n), 1 ≤ (n : ℝ) * δ → n ≤ b →
      ∀ {ε : ℝ}, ε ∈ Set.Ioo 0 1 → ∀ {pStep : ℕ → (Fin n → ℝ) → Fin n → ℝ},
      (∀ t, Measurable (pStep t)) → (∀ t x, IsProbVec (pStep t x)) →
      (∀ t x, IsCondC1 δ ε (pStep t x)) → (∀ t x, IsCondC2 C (pStep t x)) →
      ∀ {m : ℕ}, b ∣ m → (m / b) * b = m ∧
        1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure (Measure.pi fun _ : Fin b ↦ unif01Measure)).real
          {ω | maxAbsNormLoad (batchedTraj hn b pStep (m / b) ω) ≤
            κ * (1 / ε) * ((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)} := by
  obtain ⟨κ, hκ, hmain⟩ := batched_maxAbsNormLoad_le hδ hC
  exact ⟨κ, hκ, fun {n b} hn hnδ hb {ε} hε {pStep} hp_m hp_p hp_c1 hp_c2 {m} hm ↦
    ⟨Nat.div_mul_cancel hm, hmain hn hnδ hb hε hp_m hp_p hp_c1 hp_c2 (m / b)⟩⟩

end BatchedSetting

/-! ### 3. Joint Intended-Domain Non-Vacuity Theorems -/

section NonVacuity

private lemma indepFun_comp_fst_snd {E₀ α : Type*} [MeasurableSpace E₀] [MeasurableSpace α]
    (κ₀ : Measure E₀) [IsProbabilityMeasure κ₀] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sel : E₀ → α) : IndepFun (fun ew : E₀ × ℝ ↦ sel ew.1) Prod.snd (κ₀.prod μ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  rw [show (fun ew : E₀ × ℝ ↦ sel ew.1) ⁻¹' s = (sel ⁻¹' s) ×ˢ Set.univ by ext ⟨_, _⟩; simp,
    show (Prod.snd : E₀ × ℝ → ℝ) ⁻¹' t = Set.univ ×ˢ t by ext ⟨_, _⟩; simp,
    Set.prod_inter_prod]; simp

private lemma singleBallWeighted_maxAbsNormLoad_le {n : ℕ} {E₀ : Type*} [MeasurableSpace E₀]
    (κ₀ : Measure E₀) [IsProbabilityMeasure κ₀] {δ ε C S : ℝ} {μ : Measure ℝ}
    (hgrid : IsGridQuantile n δ) (hε : ε ∈ Set.Ioo 0 1) (hC : 1 ≤ C) (hμ : IsFiniteMgfWeight S μ)
    {selectBin : ℕ → (Fin n → ℝ) → E₀ → Fin n}
    (hsel : ∀ t, Measurable (Function.uncurry (selectBin t)))
    {p : ℕ → (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ t x, IsProbVec (p t x))
    (hc1 : ∀ t x, IsCondC1 δ ε (p t x)) (hc2 : ∀ t x, IsCondC2 C (p t x))
    (hp_law : ∀ t x r, κ₀.real {e | binRank x (selectBin t x e) = r} = p t x r) (t : ℕ) :
    let γ := ε * δ / (16 * C * S); let B := (8 * driftMainConst δ / δ) * (n : ℝ) ^ 3
    1 - (n : ℝ)⁻¹ ^ 2 ≤ (iidMeasure (κ₀.prod μ)).real
      {ω | maxAbsNormLoad (singleBallWeightedTraj selectBin t ω) ≤ Real.log B / γ} := by
  intro γ B; have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_two hgrid.two_le_n)
  have hS0 : 0 < S := hμ.pos
  have hγ_pos : 0 < γ := div_pos (mul_pos hε.1 hgrid.pos) (by positivity)
  have hγ_abs : |γ| ≤ 1 / S := by
    have : ε * δ ≤ 1 := by nlinarith [hε.1, hε.2, hgrid.pos, hgrid.lt_one]
    rw [abs_of_pos hγ_pos, div_le_div_iff₀ (by positivity) hS0]; nlinarith
  have h_law : ∀ k x r, (κ₀.prod μ).real {ew : E₀ × ℝ | binRank x (selectBin k x ew.1) = r} =
      p k x r := fun k x r ↦ by
    rw [show {ew : E₀ × ℝ | binRank x (selectBin k x ew.1) = r} =
        {e : E₀ | binRank x (selectBin k x e) = r} ×ˢ Set.univ by ext ⟨_, _⟩; simp,
      measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def, hp_law]
  have hmain := (coshPot_drift_and_integral_le_of_weighted_step (κ₀.prod μ) hgrid hε hC hμ
    ⟨hγ_pos, le_rfl⟩ (B := fun k x (ew : E₀ × ℝ) ↦ selectBin k x ew.1)
    (fun k ↦ (hsel k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    measurable_snd ⟨measurable_snd.aemeasurable, by rw [← Measure.snd, Measure.snd_prod]⟩
    (fun k x ↦ indepFun_comp_fst_snd κ₀ μ (selectBin k x)) hp hc1 hc2 h_law).2.2 t
  have hB1 : 1 ≤ B := by
    have h8 : 2 ≤ 8 * driftMainConst δ / δ :=
      (le_div_iff₀ hgrid.pos).mpr (by linarith [four_le_driftMainConst δ, hgrid.lt_one])
    have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := (by norm_num : (8 : ℝ) = 2 ^ 3) ▸
      pow_le_pow_left₀ (by norm_num) (Nat.ofNat_le_cast.mpr hgrid.two_le_n) 3
    dsimp only [B]; nlinarith
  have hm := measureReal_maxAbsNormLoad_le_of_integral_coshPot_le hγ_pos hB1
    (integrable_potentials_singleBallWeightedTraj κ₀ hμ hsel hγ_abs t).2.2
    (by simpa only [singleBallWeightedTraj_def] using hmain)
  have hprob : (8 * driftMainConst δ / δ) * (n : ℝ) / B = (n : ℝ)⁻¹ ^ 2 := by
    dsimp only [B]; rw [inv_pow, ← one_div]
    field_simp [(driftMainConst_pos δ).ne', hgrid.pos.ne', hn_pos.ne']
  simpa only [singleBallWeightedTraj_def, hprob] using hm

private lemma event_nonempty_n8 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    (h : 1 - (8 : ℝ)⁻¹ ^ 2 ≤ P.real E) :
    (63 / 64 : ℝ) ≤ P.real E ∧ 0 < P.real E ∧ E.Nonempty := by
  have h1 : (63 / 64 : ℝ) ≤ P.real E := by linarith
  have hpos : 0 < P.real E := lt_of_lt_of_le (by norm_num) h1
  refine ⟨h1, hpos, ?_⟩; by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn, measureReal_empty] at hpos; exact lt_irrefl 0 hpos

/-- Joint intended-domain non-vacuity witness for $(1 + \beta)$ at $n = 8$, $\beta = 1 / 2$. -/
theorem onePlusBeta_n8_exp_event_nonempty (t : ℕ) :
    let κ₀ := ((unifFinMeasure 8 (by decide)).prod (unifFinMeasure 8 (by decide))).prod
      (bernoulliRealMeasure (1 / 2) (by norm_num))
    let P := iidMeasure (κ₀.prod (expMeasure 1))
    let S := finiteMgfParam (1 / 2) 2; let γ := (1 / 4 : ℝ) * (1 / 4) / (16 * 2 * S)
    let B := (8 * driftMainConst (1 / 4) / (1 / 4)) * (8 : ℝ) ^ 3
    let E := {ω | maxAbsNormLoad (onePlusBetaTraj 8 t ω) ≤ Real.log B / γ}
    (63 / 64 : ℝ) ≤ P.real E ∧ 0 < P.real E ∧ E.Nonempty := by
  intro κ₀ P S γ B E
  have hsel : Measurable (Function.uncurry fun (x : Fin 8 → ℝ) (pb : (Fin 8 × Fin 8) × Bool) ↦
      if pb.2 then chooseLighterHigherIndex x pb.1.1 pb.1.2 else pb.1.1) :=
    Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
      (measurable_chooseLighterHigherIndex.comp (measurable_fst.prodMk ((measurable_fst.comp
        (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp
          (measurable_fst.comp measurable_snd)))))
      (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have hne : 1 - (8 : ℝ)⁻¹ ^ 2 ≤ P.real E := by
    dsimp only [E]; simp_rw [onePlusBetaTraj_def]
    exact singleBallWeighted_maxAbsNormLoad_le κ₀ (δ := 1 / 4)
      (isGridQuantile_iff.mpr ⟨2, by decide, by decide, by norm_num⟩) (ε := 1 / 4) (by norm_num)
      (by norm_num) isFiniteMgfZeta_expMeasure_one.isFiniteMgfWeight_finiteMgfParam (fun _ ↦ hsel)
      (fun _ _ ↦ (isCondD0_onePlusBetaProbVec (n := 8) (β := 1 / 2) (by decide)
        ⟨by norm_num, by norm_num⟩).isProbVec) (fun _ _ ↦ by
          convert isCondC1_onePlusBetaProbVec (n := 8) (β := 1 / 2) (by decide)
            ⟨by norm_num, by norm_num⟩ using 1; norm_num)
      (fun _ _ ↦ isCondC2_onePlusBetaProbVec ⟨by norm_num, by norm_num⟩)
      (fun _ x r ↦ rankProb_onePlusBeta (by decide) ⟨by norm_num, by norm_num⟩ x r) t
  exact event_nonempty_n8 hne

/-- Joint intended-domain non-vacuity witness for $\mathrm{Graphical}(\top)$ on $n = 8$. -/
theorem graphical_top_n8_exp_event_nonempty (t : ℕ) :
    let G := (⊤ : SimpleGraph (Fin 8))
    let hne := interedges_univ_nonempty_of_isRegularOfDegree (by decide) (by decide)
      (isRegularOfDegree_top 8)
    let P := iidMeasure ((unifEdgeMeasure G hne).prod (expMeasure 1))
    let S := finiteMgfParam (1 / 2) 2; let γ := graphConductance G 7 * (1 / 2) / (16 * 2 * S)
    let B := (8 * driftMainConst (1 / 2) / (1 / 2)) * (8 : ℝ) ^ 3
    let E := {ω | maxAbsNormLoad (graphicalTraj G t ω) ≤ Real.log B / γ}
    (63 / 64 : ℝ) ≤ P.real E ∧ 0 < P.real E ∧ E.Nonempty := by
  intro G hne P S γ B E; have hreg := isRegularOfDegree_top 8
  have hφ : 0 < graphConductance G 7 := graphConductance_top_pos (n := 8) (by decide)
  have hsel : Measurable (Function.uncurry fun (x : Fin 8 → ℝ)
      (e : {p : Fin 8 × Fin 8 // G.Adj p.1 p.2}) ↦ chooseLighterHigherIndex x e.1.1 e.1.2) :=
    measurable_chooseLighterHigherIndex.comp (measurable_fst.prodMk
      ((measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_subtype_coe.comp measurable_snd))))
  have hnw : 1 - (8 : ℝ)⁻¹ ^ 2 ≤ P.real E := by
    dsimp only [E]; simp_rw [graphicalTraj_def]
    exact singleBallWeighted_maxAbsNormLoad_le (unifEdgeMeasure G hne) (δ := 1 / 2)
      (isGridQuantile_iff.mpr ⟨4, by decide, by decide, by norm_num⟩) ⟨hφ,
        graphConductance_lt_one_of_four_le (n := 8) (d := 7) (by decide) (by decide) hreg⟩
      (by norm_num) isFiniteMgfZeta_expMeasure_one.isFiniteMgfWeight_finiteMgfParam (fun _ ↦ hsel)
      (fun _ x ↦ isProbVec_graphicalProbVec (by decide) (by decide) hreg x)
      (fun _ x ↦ isCondC1_graphicalProbVec_of_four_le (by decide) (by decide) hreg hφ x)
      (fun _ x ↦ isCondC2_graphicalProbVec hreg x) (fun _ x r ↦ rankProb_graphical G hne x r) t
  exact event_nonempty_n8 hnw

/-- Joint intended-domain non-vacuity witness for $\mathrm{Quantile}(1 / 4)$ on $n = 8$. -/
theorem quantile_n8_exp_event_nonempty (t : ℕ) :
    let κ₀ := (unifFinMeasure 8 (by decide)).prod (unifFinMeasure 8 (by decide))
    let P := iidMeasure (κ₀.prod (expMeasure 1))
    let S := finiteMgfParam (1 / 2) 2; let γ := (3 / 4 : ℝ) * (1 / 4) / (16 * 2 * S)
    let B := (8 * driftMainConst (1 / 4) / (1 / 4)) * (8 : ℝ) ^ 3
    let E := {ω | maxAbsNormLoad (quantileTraj 8 (1 / 4) t ω) ≤ Real.log B / γ}
    (63 / 64 : ℝ) ≤ P.real E ∧ 0 < P.real E ∧ E.Nonempty := by
  intro κ₀ P S γ B E
  have hsel : Measurable (Function.uncurry fun (x : Fin 8 → ℝ) (p : Fin 8 × Fin 8) ↦
      if (8 : ℝ) * (1 / 4 : ℝ) < ((binRank x p.1).1 + 1 : ℝ) then p.1 else p.2) :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_of_binRank_cases measurable_fst
      (g := fun σ (q : (Fin 8 → ℝ) × (Fin 8 × Fin 8)) ↦ ((σ q.2.1).1 + 1 : ℝ)) fun σ ↦
        (Measurable.of_discrete (f := fun i : Fin 8 ↦ ((σ i).1 + 1 : ℝ))).comp
          (measurable_fst.comp measurable_snd)))
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have hgrid : IsGridQuantile 8 (1 / 4) :=
    isGridQuantile_iff.mpr ⟨2, by decide, by decide, by norm_num⟩
  have hnw : 1 - (8 : ℝ)⁻¹ ^ 2 ≤ P.real E := by
    dsimp only [E]; simp_rw [quantileTraj_def]
    exact singleBallWeighted_maxAbsNormLoad_le κ₀ hgrid (ε := 3 / 4)
      (by norm_num) (by norm_num) isFiniteMgfZeta_expMeasure_one.isFiniteMgfWeight_finiteMgfParam
      (fun _ ↦ hsel) (fun _ _ ↦ (isCondD0_quantileProbVec (n := 8) (δ := 1 / 4) (by decide)
        ⟨by norm_num, by norm_num⟩).isProbVec)
      (fun _ _ ↦ by convert isCondC1_quantileProbVec hgrid using 1; norm_num)
      (fun _ _ ↦ isCondC2_quantileProbVec ⟨by norm_num, by norm_num⟩)
      (fun _ x r ↦ rankProb_quantile (by decide) ⟨by norm_num, by norm_num⟩ x r) t
  exact event_nonempty_n8 hnw

/-- Joint intended-domain witness for $\mathrm{ResetMemory}$ on $n = 8$ ($m = 16, 17$). -/
theorem resetMemory_n8_exp_event_nonempty :
    ∃ κ : ℝ, 0 < κ ∧
      let P := iidMeasure ((unifFinMeasure 8 (by decide)).prod (expMeasure 1))
      let S := finiteMgfParam (1 / 2) 2
      let E16 := {ω | maxAbsNormLoad (resetMemoryLoads (by decide : 0 < 8) 16 ω) ≤
        κ * S * Real.log 8}
      let E17 := {ω | maxAbsNormLoad (resetMemoryLoads (by decide : 0 < 8) 17 ω) ≤
        κ * S * Real.log 8}
      ((63 / 64 : ℝ) ≤ P.real E16 ∧ 0 < P.real E16 ∧ E16.Nonempty) ∧
      ((63 / 64 : ℝ) ≤ P.real E17 ∧ 0 < P.real E17 ∧ E17.Nonempty) := by
  obtain ⟨κ, hκ, hm⟩ := resetMemory_maxAbsNormLoad_le_of_zeta
  have h16 := hm (by decide : 0 < 8) isFiniteMgfZeta_expMeasure_one 16
  have h17 := hm (by decide : 0 < 8) isFiniteMgfZeta_expMeasure_one 17
  simp only [Nat.cast_ofNat] at h16 h17
  exact ⟨κ, hκ, event_nonempty_n8 h16, event_nonempty_n8 h17⟩

/-- Joint intended-domain witness for $b$-batched $\mathrm{TwoChoice}$ ($n=8, b=16$). -/
theorem batched_n8_b16_event_nonempty :
    ∃ κ : ℝ, 0 < κ ∧
      let P := iidMeasure (Measure.pi fun _ : Fin 16 ↦ unif01Measure)
      let E := {ω | maxAbsNormLoad (batchedTraj (by decide : 0 < 8) 16
        (fun _ _ ↦ twoChoiceProbVec 8) (32 / 16) ω) ≤
        κ * (1 / (1 / 2)) * (16 / 8) * Real.log 8}
      (63 / 64 : ℝ) ≤ P.real E ∧ 0 < P.real E ∧ E.Nonempty := by
  obtain ⟨κ, hκ, hm⟩ := batched_maxAbsNormLoad_le_of_dvd (δ := 1 / 4) (C := 2)
    (by norm_num) (by norm_num)
  have h := (hm (n := 8) (b := 16) (by decide) (by norm_num) (by decide) (ε := 1 / 2)
    (by norm_num) (fun _ ↦ measurable_const)
    (fun _ _ ↦ dChoiceProbVec_two 8 ▸ isProbVec_dChoiceProbVec (by decide) (by decide))
    (fun _ _ ↦ dChoiceProbVec_two 8 ▸ isCondC1_dChoiceProbVec (by decide) (by decide))
    (fun _ _ ↦ dChoiceProbVec_two 8 ▸ isCondC2_dChoiceProbVec (by decide))
    (m := 32) (by decide)).2
  simp only [Nat.cast_ofNat] at h; exact ⟨κ, hκ, event_nonempty_n8 h⟩

end NonVacuity

end Papers.arxiv_2308_11083
