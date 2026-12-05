module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaëlle Candel, "The theoretical limits of
   biometry", arXiv:2312.00019 (v1), https://arxiv.org/abs/2312.00019. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00019.Defs
public import Mathlib.InformationTheory.Hamming
import PaperLib.NumberTheory.BracketingCover.LogBounds
import PaperLib.Probability.Combinatorics.Birthday.Approx
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Section 3: Birthday Paradox, Integral Bounds, and Anti-Collision Sizing

This module formalizes Section 3 (`\label{sec:nonoise}`, lines 322–677) of Gaëlle Candel,
"The theoretical limits of biometry" (`arXiv:2312.00019v1`), proving every mathematical claim,
integral bound, partial derivative, approximation gap bound, collision-prevention inequality, and
numerical milestone under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_00019.birthdayNoCollisionProb_nonneg`,
  `Papers.arxiv_2312_00019.birthdayNoCollisionProb_le_one`,
  `Papers.arxiv_2312_00019.birthdayCollisionProb_nonneg`,
  `Papers.arxiv_2312_00019.birthdayCollisionProb_le_one`,
  `Papers.arxiv_2312_00019.birthdayNoCollisionProb_eq_zero_of_lt`,
  `Papers.arxiv_2312_00019.uniformOn_injective_fin_eq`,
  `Papers.arxiv_2312_00019.uniformOn_not_injective_fin_eq`,
  `Papers.arxiv_2312_00019.template_noCollision_prob_eq`,
  `Papers.arxiv_2312_00019.template_collision_prob_eq`,
  `Papers.arxiv_2312_00019.birthdayCollisionProb_365_30_gt`:
  exact birthday collision formulas (`\label{eq:birthday}`), uniform sampling equivalence on
  `Fin N → Fin D` and `Fin N → Template k`, and the 30-person milestone (`> 70%`).
* `Papers.arxiv_2312_00019.log_descFactorial_eq_sum_Icc`,
  `Papers.arxiv_2312_00019.integral_log_eq`,
  `Papers.arxiv_2312_00019.fLow_le_sum_log`,
  `Papers.arxiv_2312_00019.sum_log_le_fUp`,
  `Papers.arxiv_2312_00019.logProbLow_le_log_birthdayNoCollisionProb`,
  `Papers.arxiv_2312_00019.log_birthdayNoCollisionProb_le_logProbUp`,
  `Papers.arxiv_2312_00019.exp_logProbLow_le_birthdayNoCollisionProb`,
  `Papers.arxiv_2312_00019.birthdayNoCollisionProb_le_exp_logProbUp`:
  logarithmic descending factorial sum, integral bounds (`\label{eq:bounds}`,
  `\label{eq:integral}`), and two-sided probability bounds.
* `Papers.arxiv_2312_00019.logProbLow_eq`,
  `Papers.arxiv_2312_00019.hasDerivAt_logProbLow_N`,
  `Papers.arxiv_2312_00019.strictAntiOn_logProbLow_N`,
  `Papers.arxiv_2312_00019.hasDerivAt_logProbLow_T`,
  `Papers.arxiv_2312_00019.strictMonoOn_logProbLow_T`,
  `Papers.arxiv_2312_00019.logProbUp_eq`,
  `Papers.arxiv_2312_00019.hasDerivAt_logProbUp_N`,
  `Papers.arxiv_2312_00019.hasDerivAt_logProbUp_T`:
  closed forms, partial derivatives, and monotonicity of the lower and upper bounds.
* `Papers.arxiv_2312_00019.logBoundGap_eq`,
  `Papers.arxiv_2312_00019.logBoundGap_pos`,
  `Papers.arxiv_2312_00019.logBoundGap_le_div_succ`,
  `Papers.arxiv_2312_00019.logBoundGap_le_div`,
  `Papers.arxiv_2312_00019.exp_logBoundGap_at_hundred`:
  approximation gap expansion, positivity, upper bounds, and `< 1.02` verification at `x = 100`.
* `Papers.arxiv_2312_00019.logProbLow_mul_eq_scaledLogProbLow`,
  `Papers.arxiv_2312_00019.scaledLogProbLow_gt`,
  `Papers.arxiv_2312_00019.birthdayCollisionProb_lt_of_gt_ratio`,
  `Papers.arxiv_2312_00019.analysis_small_alpha_ratio`,
  `Papers.arxiv_2312_00019.anti_collision_bits_bound`,
  `Papers.arxiv_2312_00019.extra_bits_alpha_1e_neg4`,
  `Papers.arxiv_2312_00019.bits_and_storage_earth_pop`:
  collision prevention threshold (`\label{eq:error_alpha_1}`), `N^2` regime analysis, bit-length
  bound (`\label{eq:bits_alpha}`), and numerical milestones (`13` extra bits, `66`/`79` bits and
  `76.8`/`92.0` GB for `N = 10^10`).

## Source correspondence

* `template.tex`, Section 3 (`\label{sec:nonoise}`, lines 322–677),
  including Eqs. `\label{eq:birthday}`, `\label{eq:bounds}`, `\label{eq:integral}`,
  `\label{eq:error_alpha_1}`, and `\label{eq:bits_alpha}`.
-/

public section

namespace Papers.arxiv_2312_00019

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### Subsection 3.1: Exact Birthday Collision Probability (`\label{eq:birthday}`) -/

private lemma descFactorial_le_pow_nat (D N : ℕ) : D.descFactorial N ≤ D ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le D n) ih

/-- The exact no-collision probability is nonnegative. -/
theorem birthdayNoCollisionProb_nonneg (D N : ℕ) : 0 ≤ birthdayNoCollisionProb D N := by
  rw [birthdayNoCollisionProb_def]
  positivity

/-- The exact no-collision probability is at most `1`. -/
theorem birthdayNoCollisionProb_le_one (D N : ℕ) : birthdayNoCollisionProb D N ≤ 1 := by
  rw [birthdayNoCollisionProb_def]
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · cases N <;> simp
  · rw [div_le_one (pow_pos (Nat.cast_pos.mpr hD) N)]
    exact_mod_cast descFactorial_le_pow_nat D N

/-- The exact collision probability (`\label{eq:birthday}`) is nonnegative. -/
theorem birthdayCollisionProb_nonneg (D N : ℕ) : 0 ≤ birthdayCollisionProb D N := by
  rw [birthdayCollisionProb_def, ← birthdayNoCollisionProb_def, sub_nonneg]
  exact birthdayNoCollisionProb_le_one D N

/-- The exact collision probability (`\label{eq:birthday}`) is at most `1`. -/
theorem birthdayCollisionProb_le_one (D N : ℕ) : birthdayCollisionProb D N ≤ 1 := by
  rw [birthdayCollisionProb_def, ← birthdayNoCollisionProb_def]
  linarith [birthdayNoCollisionProb_nonneg D N]

/-- When `D < N`, by the pigeonhole principle no assignment is injective, so the no-collision
probability vanishes. -/
theorem birthdayNoCollisionProb_eq_zero_of_lt {D N : ℕ} (h : D < N) :
    birthdayNoCollisionProb D N = 0 := by
  rw [birthdayNoCollisionProb_def, Nat.descFactorial_of_lt h, Nat.cast_zero, zero_div]

/-- Uniform sampling on `Fin N → Fin D` yields no-collision probability
`birthdayNoCollisionProb D N`. -/
theorem uniformOn_injective_fin_eq (D N : ℕ) :
    (uniformOn (Set.univ : Set (Fin N → Fin D)) {f | Function.Injective f}).toReal =
      birthdayNoCollisionProb D N := by
  rw [TauCeti.Probability.uniformOn_injective_apply_eq, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    Fintype.card_fin, Fintype.card_fin, birthdayNoCollisionProb_def]

/-- Uniform sampling on `Fin N → Fin D` yields collision probability
`birthdayCollisionProb D N` (`\label{eq:birthday}`). -/
theorem uniformOn_not_injective_fin_eq (D N : ℕ) [NeZero D] :
    (uniformOn (Set.univ : Set (Fin N → Fin D)) {f | ¬ Function.Injective f}).toReal =
      birthdayCollisionProb D N := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N → Fin D))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hle :
      ((Fintype.card (Fin D)).descFactorial (Fintype.card (Fin N)) : ℝ≥0∞) /
          (Fintype.card (Fin D) : ℝ≥0∞) ^ Fintype.card (Fin N) ≤ 1 := by
    rw [← TauCeti.Probability.uniformOn_injective_apply_eq (ι := Fin N) (κ := Fin D)]
    exact prob_le_one
  rw [TauCeti.Probability.uniformOn_not_injective_apply_eq,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    Fintype.card_fin, Fintype.card_fin, birthdayCollisionProb_def]

private lemma templateMeasure_singleton (k : ℕ) (t : Template k) :
    templateMeasure k {t} = ((Fintype.card (Template k) : ℝ≥0∞))⁻¹ := by
  have hreal : (templateMeasure k).real {t} = ((2 : ℝ) ^ k)⁻¹ := by
    rw [templateMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
    have hprod :
        ∏ i : Fin k, (if t i then ((fun _ : Fin k ↦ halfProb) i : ℝ)
          else 1 - ((fun _ : Fin k ↦ halfProb) i : ℝ)) = (1 / 2 : ℝ) ^ k := by
      have hcongr :
          ∏ i : Fin k, (if t i then ((fun _ : Fin k ↦ halfProb) i : ℝ)
            else 1 - ((fun _ : Fin k ↦ halfProb) i : ℝ)) =
            ∏ _ : Fin k, (1 / 2 : ℝ) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        cases t i <;> simp [coe_halfProb]
        norm_num
      rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, one_div, inv_pow]
  have hne : templateMeasure k {t} ≠ ⊤ := measure_ne_top (templateMeasure k) {t}
  have hcard : (Fintype.card (Template k) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ k := by
    simp [Fintype.card_bool]
  rw [hcard]
  apply (ENNReal.toReal_eq_toReal_iff' hne (by simp)).mp
  rw [← Measure.real_def, hreal, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

private lemma measure_pi_templateMeasure_eq_uniformOn (k N : ℕ) :
    Measure.pi (fun _ : Fin N ↦ templateMeasure k) =
      uniformOn (Set.univ : Set (Fin N → Template k)) := by
  refine Measure.ext_of_singleton fun f ↦ ?_
  rw [Measure.pi_singleton, ProbabilityTheory.uniformOn_univ, Measure.count_singleton f]
  simp [templateMeasure_singleton, Finset.prod_const, Fintype.card_bool,
    ← pow_mul, ENNReal.inv_pow, one_div]

/-- Under `N` i.i.d. uniform `k`-bit templates, the no-collision probability is
`birthdayNoCollisionProb (2 ^ k) N`. -/
theorem template_noCollision_prob_eq (k N : ℕ) :
    (Measure.pi (fun _ : Fin N ↦ templateMeasure k)).real {f | Function.Injective f} =
      birthdayNoCollisionProb (2 ^ k) N := by
  rw [measure_pi_templateMeasure_eq_uniformOn, Measure.real_def,
    TauCeti.Probability.uniformOn_injective_apply_eq, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    birthdayNoCollisionProb_def]

/-- Under `N` i.i.d. uniform `k`-bit templates, the collision probability is
`birthdayCollisionProb (2 ^ k) N` (`\label{eq:birthday}`). -/
theorem template_collision_prob_eq (k N : ℕ) :
    (Measure.pi (fun _ : Fin N ↦ templateMeasure k)).real {f | ¬ Function.Injective f} =
      birthdayCollisionProb (2 ^ k) N := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin N → Template k))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hle :
      ((Fintype.card (Template k)).descFactorial (Fintype.card (Fin N)) : ℝ≥0∞) /
          (Fintype.card (Template k) : ℝ≥0∞) ^ Fintype.card (Fin N) ≤ 1 := by
    rw [← TauCeti.Probability.uniformOn_injective_apply_eq (ι := Fin N) (κ := Template k)]
    exact prob_le_one
  rw [measure_pi_templateMeasure_eq_uniformOn, Measure.real_def,
    TauCeti.Probability.uniformOn_not_injective_apply_eq,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    birthdayCollisionProb_def]

/-- In a room of `30` people (`D = 365, N = 30`), the collision probability exceeds `70%`
(`\label{a-short-reminder}`). -/
theorem birthdayCollisionProb_365_30_gt : (7 / 10 : ℝ) < birthdayCollisionProb 365 30 := by
  rw [birthdayCollisionProb_def]
  have hlt : Nat.descFactorial 365 30 * 10 < 3 * 365 ^ 30 := by decide
  have hreal : (Nat.descFactorial 365 30 : ℝ) * 10 < 3 * (365 : ℝ) ^ 30 := by
    exact_mod_cast hlt
  have hden : (0 : ℝ) < (365 : ℝ) ^ 30 := by positivity
  have hdiv : (Nat.descFactorial 365 30 : ℝ) / (365 : ℝ) ^ 30 < 3 / 10 := by
    rw [div_lt_iff₀ hden]
    linarith
  linarith

/-! ### Subsection 3.2: Log Descending Factorial & Integral Bounds (`\label{eq:bounds}`) -/

/-- Logarithmic expansion `log (T! / (T - N)!) = ∑_{i=T-N+1}^T log i` for `1 ≤ N ≤ T`. -/
theorem log_descFactorial_eq_sum_Icc {T N : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) :
    Real.log (T.descFactorial N : ℝ) = ∑ i ∈ Finset.Icc (T - N + 1) T, Real.log (i : ℝ) := by
  have _ := hN
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, Real.log_prod]
  · symm
    refine Finset.sum_nbij' (fun i ↦ T - i) (fun j ↦ T - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact congrArg (fun k : ℕ ↦ Real.log (k : ℝ)) (by omega)
  · intro j hj
    rw [Finset.mem_range] at hj
    exact Nat.cast_ne_zero.mpr (by omega)

/-- Exact antiderivative formula `\int_a^b \log(x) dx = [x (\log x - 1)]_a^b`
(`\label{eq:integral}`). -/
theorem integral_log_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, Real.log x = b * (Real.log b - 1) - a * (Real.log a - 1) := by
  have _ := ha
  have _ := hab
  rw [integral_log]
  ring

/-- Integral lower bound `f_low(T, N) ≤ ∑_{i=T-N+1}^T log i` from Eq. `\label{eq:bounds}`. -/
theorem fLow_le_sum_log {T N : ℕ} (hN : 1 ≤ N) (hNT : N < T) :
    fLow (T : ℝ) (N : ℝ) ≤ ∑ i ∈ Finset.Icc (T - N + 1) T, Real.log (i : ℝ) := by
  have ha : (0 : ℝ) < ((T - N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hab : ((T - N : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : T - N ≤ T)
  have hmono : MonotoneOn Real.log (Set.Icc ((T - N : ℕ) : ℝ) (T : ℝ)) := by
    intro x hx y hy hxy
    exact Real.log_le_log (lt_of_lt_of_le ha hx.1) hxy
  have hint := hmono.integral_le_sum_Ico (by omega : T - N ≤ T)
  have hcast : ((T - N : ℕ) : ℝ) = (T : ℝ) - (N : ℝ) := Nat.cast_sub hNT.le
  rw [integral_log_eq ha hab, hcast] at hint
  have hsum :
      ∑ i ∈ Finset.Ico (T - N) T, Real.log (((i + 1 : ℕ) : ℝ)) =
        ∑ i ∈ Finset.Icc (T - N + 1) T, Real.log (i : ℝ) := by
    refine Finset.sum_nbij' (fun i ↦ i + 1) (fun j ↦ j - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_Icc]
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_Ico]
      omega
    · intro i _
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
    · intro i _
      rfl
  rw [fLow_def]
  linarith [hint, hsum]

/-- Integral upper bound `∑_{i=T-N+1}^T log i ≤ f_up(T, N)` from Eq. `\label{eq:bounds}`. -/
theorem sum_log_le_fUp {T N : ℕ} (hN : 1 ≤ N) (hNT : N < T) :
    ∑ i ∈ Finset.Icc (T - N + 1) T, Real.log (i : ℝ) ≤ fUp (T : ℝ) (N : ℝ) := by
  have hstep : ∀ i : ℕ, 1 ≤ i →
      Real.log (i : ℝ) ≤
        ((i + 1 : ℕ) : ℝ) * (Real.log ((i + 1 : ℕ) : ℝ) - 1) -
          (i : ℝ) * (Real.log (i : ℝ) - 1) := by
    intro i hi
    have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
    rw [← integral_log_eq hipos (by exact_mod_cast Nat.le_succ i)]
    have hconst : ∫ _ in (i : ℝ)..((i + 1 : ℕ) : ℝ), Real.log (i : ℝ) = Real.log (i : ℝ) := by
      simp [Nat.cast_add]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ i)
      intervalIntegrable_const (ContinuousOn.intervalIntegrable ?_) ?_
    · exact Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ i)] at hx
        linarith [hx.1])
    · intro x hx
      exact Real.log_le_log hipos hx.1
  have hIco : Finset.Icc (T - N + 1) T = Finset.Ico (T - N + 1) (T + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  calc
    ∑ i ∈ Finset.Icc (T - N + 1) T, Real.log (i : ℝ)
        ≤ ∑ i ∈ Finset.Icc (T - N + 1) T,
            (((i + 1 : ℕ) : ℝ) * (Real.log ((i + 1 : ℕ) : ℝ) - 1) -
              (i : ℝ) * (Real.log (i : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun i hi ↦ hstep i ?_
          rw [Finset.mem_Icc] at hi
          omega
    _ = ∑ i ∈ Finset.Ico (T - N + 1) (T + 1),
          (((i + 1 : ℕ) : ℝ) * (Real.log ((i + 1 : ℕ) : ℝ) - 1) -
            (i : ℝ) * (Real.log (i : ℝ) - 1)) := by
          rw [hIco]
    _ = ((T + 1 : ℕ) : ℝ) * (Real.log ((T + 1 : ℕ) : ℝ) - 1) -
          ((T - N + 1 : ℕ) : ℝ) * (Real.log ((T - N + 1 : ℕ) : ℝ) - 1) := by
          exact Finset.sum_Ico_sub
            (fun k : ℕ ↦ (k : ℝ) * (Real.log (k : ℝ) - 1)) (by omega : T - N + 1 ≤ T + 1)
    _ = fUp (T : ℝ) (N : ℝ) := by
          have hsub : ((T - N + 1 : ℕ) : ℝ) = (T : ℝ) - (N : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hNT.le, Nat.cast_one]
          rw [fUp_def, hsub, Nat.cast_add, Nat.cast_one]
          ring

private lemma birthdayNoCollisionProb_pos {T N : ℕ} (hNT : N ≤ T) :
    0 < birthdayNoCollisionProb T N := by
  rw [birthdayNoCollisionProb_def]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · obtain rfl := Nat.le_zero.mp hNT
    norm_num
  · have hdesc : 0 < (T.descFactorial N : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hNT)
    have hpow : 0 < (T : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr hT) N
    exact div_pos hdesc hpow

private lemma log_birthdayNoCollisionProb_eq_sum {T N : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) :
    Real.log (birthdayNoCollisionProb T N) =
      (∑ i ∈ Finset.Icc (T - N + 1) T, Real.log (i : ℝ)) - (N : ℝ) * Real.log (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdesc : (T.descFactorial N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hNT).ne'
  rw [birthdayNoCollisionProb_def, Real.log_div hdesc (pow_ne_zero N hTpos.ne'), Real.log_pow,
    log_descFactorial_eq_sum_Icc hN hNT]

/-- Lower bound `logProbLow T N ≤ log (birthdayNoCollisionProb T N)`. -/
theorem logProbLow_le_log_birthdayNoCollisionProb {T N : ℕ} (hN : 1 ≤ N) (hNT : N < T) :
    logProbLow (T : ℝ) (N : ℝ) ≤ Real.log (birthdayNoCollisionProb T N) := by
  rw [logProbLow_def, log_birthdayNoCollisionProb_eq_sum hN hNT.le]
  linarith [fLow_le_sum_log hN hNT]

/-- Upper bound `log (birthdayNoCollisionProb T N) ≤ logProbUp T N`. -/
theorem log_birthdayNoCollisionProb_le_logProbUp {T N : ℕ} (hN : 1 ≤ N) (hNT : N < T) :
    Real.log (birthdayNoCollisionProb T N) ≤ logProbUp (T : ℝ) (N : ℝ) := by
  rw [logProbUp_def, log_birthdayNoCollisionProb_eq_sum hN hNT.le]
  linarith [sum_log_le_fUp hN hNT]

/-- Exponentiated lower bound `exp (logProbLow T N) ≤ birthdayNoCollisionProb T N`. -/
theorem exp_logProbLow_le_birthdayNoCollisionProb {T N : ℕ} (hN : 1 ≤ N) (hNT : N < T) :
    Real.exp (logProbLow (T : ℝ) (N : ℝ)) ≤ birthdayNoCollisionProb T N := by
  calc
    Real.exp (logProbLow (T : ℝ) (N : ℝ))
        ≤ Real.exp (Real.log (birthdayNoCollisionProb T N)) :=
          Real.exp_le_exp.mpr (logProbLow_le_log_birthdayNoCollisionProb hN hNT)
    _ = birthdayNoCollisionProb T N := Real.exp_log (birthdayNoCollisionProb_pos hNT.le)

/-- Exponentiated upper bound `birthdayNoCollisionProb T N ≤ exp (logProbUp T N)`. -/
theorem birthdayNoCollisionProb_le_exp_logProbUp {T N : ℕ} (hN : 1 ≤ N) (hNT : N < T) :
    birthdayNoCollisionProb T N ≤ Real.exp (logProbUp (T : ℝ) (N : ℝ)) := by
  calc
    birthdayNoCollisionProb T N
        = Real.exp (Real.log (birthdayNoCollisionProb T N)) :=
          (Real.exp_log (birthdayNoCollisionProb_pos hNT.le)).symm
    _ ≤ Real.exp (logProbUp (T : ℝ) (N : ℝ)) :=
          Real.exp_le_exp.mpr (log_birthdayNoCollisionProb_le_logProbUp hN hNT)

/-! ### Subsection 3.2.1–3.2.2: Closed Forms and Partial Derivatives -/

/-- Closed form `logProbLow T N = (T - N) * log (T / (T - N)) - N`
(`\label{lower-bound-f_lowt-n}`). -/
theorem logProbLow_eq {T N : ℝ} (hT : 0 < T) (hNT : N < T) :
    logProbLow T N = (T - N) * Real.log (T / (T - N)) - N := by
  have hTN : 0 < T - N := sub_pos.mpr hNT
  rw [logProbLow_def, fLow_def, Real.log_div hT.ne' hTN.ne']
  ring

/-- Partial derivative `\partial logProbLow / \partial N = log ((T - N) / T)`. -/
theorem hasDerivAt_logProbLow_N {T N : ℝ} (hT : 0 < T) (hNT : N < T) :
    HasDerivAt (fun n ↦ logProbLow T n) (Real.log ((T - N) / T)) N := by
  have hTN : 0 < T - N := sub_pos.mpr hNT
  have hsub : HasDerivAt (fun n : ℝ ↦ T - n) (-1) N := (hasDerivAt_id N).const_sub T
  have hlog : HasDerivAt (fun n : ℝ ↦ Real.log (T - n)) ((-1) * (T - N)⁻¹) N :=
    hsub.log hTN.ne'
  have hall :
      HasDerivAt (fun n : ℝ ↦ T * Real.log T - (T - n) * Real.log (T - n) - n - n * Real.log T)
        ((0 - ((-1) * Real.log (T - N) + (T - N) * ((-1) * (T - N)⁻¹)) - 1) - 1 * Real.log T) N :=
    (((hasDerivAt_const N (T * Real.log T)).sub (hsub.mul hlog)).sub (hasDerivAt_id N)).sub
      ((hasDerivAt_id N).mul_const (Real.log T))
  have hval :
      (0 - ((-1) * Real.log (T - N) + (T - N) * ((-1) * (T - N)⁻¹)) - 1) - 1 * Real.log T =
        Real.log ((T - N) / T) := by
    rw [Real.log_div hTN.ne' hT.ne']
    have hcancel : (T - N) * ((-1) * (T - N)⁻¹) = -1 := by
      field_simp [hTN.ne']
    linarith
  have hfun : (fun n ↦ logProbLow T n) =
      fun n : ℝ ↦ T * Real.log T - (T - n) * Real.log (T - n) - n - n * Real.log T := by
    ext n
    rw [logProbLow_def, fLow_def]
  rw [hfun]
  exact hval ▸ hall

/-- For `0 < N < T`, `\partial logProbLow / \partial N < 0`. -/
theorem deriv_logProbLow_N_neg {T N : ℝ} (hT : 0 < T) (hN : 0 < N) (hNT : N < T) :
    Real.log ((T - N) / T) < 0 := by
  have hTN : 0 < T - N := sub_pos.mpr hNT
  exact Real.log_neg (div_pos hTN hT) ((div_lt_one hT).mpr (by linarith))

/-- For fixed `T > 0`, `N ↦ logProbLow T N` is strictly decreasing on `(0, T)`. -/
theorem strictAntiOn_logProbLow_N {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (fun n ↦ logProbLow T n) (Set.Ioo 0 T) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 T) ?_ ?_
  · intro n hn
    exact (hasDerivAt_logProbLow_N hT hn.2).differentiableAt.continuousAt.continuousWithinAt
  · intro n hn
    rw [interior_Ioo] at hn
    rw [(hasDerivAt_logProbLow_N hT hn.2).deriv]
    exact deriv_logProbLow_N_neg hT hn.1 hn.2

/-- Partial derivative `\partial logProbLow / \partial T = log (T / (T - N)) - N / T`. -/
theorem hasDerivAt_logProbLow_T {T N : ℝ} (hN : 0 < N) (hNT : N < T) :
    HasDerivAt (fun t ↦ logProbLow t N) (Real.log (T / (T - N)) - N / T) T := by
  have _ := hN
  have hT : 0 < T := lt_trans hN hNT
  have hTN : 0 < T - N := sub_pos.mpr hNT
  have hsub : HasDerivAt (fun t : ℝ ↦ t - N) 1 T := (hasDerivAt_id T).sub_const N
  have hlogT : HasDerivAt (fun t : ℝ ↦ Real.log t) T⁻¹ T := Real.hasDerivAt_log hT.ne'
  have hlogTN : HasDerivAt (fun t : ℝ ↦ Real.log (t - N)) (1 * (T - N)⁻¹) T := hsub.log hTN.ne'
  have hall :
      HasDerivAt (fun t : ℝ ↦ t * Real.log t - (t - N) * Real.log (t - N) - N - N * Real.log t)
        (((1 * Real.log T + T * T⁻¹) - (1 * Real.log (T - N) + (T - N) * (1 * (T - N)⁻¹)) - 0) -
          N * T⁻¹) T :=
    ((((hasDerivAt_id T).mul hlogT).sub (hsub.mul hlogTN)).sub (hasDerivAt_const T N)).sub
      (hlogT.const_mul N)
  have hval :
      ((1 * Real.log T + T * T⁻¹) - (1 * Real.log (T - N) + (T - N) * (1 * (T - N)⁻¹)) - 0) -
          N * T⁻¹ = Real.log (T / (T - N)) - N / T := by
    rw [Real.log_div hT.ne' hTN.ne', div_eq_mul_inv]
    have h1 : T * T⁻¹ = 1 := mul_inv_cancel₀ hT.ne'
    have h2 : (T - N) * (1 * (T - N)⁻¹) = 1 := by field_simp [hTN.ne']
    linarith
  have hfun : (fun t ↦ logProbLow t N) =
      fun t : ℝ ↦ t * Real.log t - (t - N) * Real.log (t - N) - N - N * Real.log t := by
    ext t
    rw [logProbLow_def, fLow_def]
  rw [hfun]
  exact hval ▸ hall

/-- For `0 < N < T`, `\partial logProbLow / \partial T > 0`. -/
theorem deriv_logProbLow_T_pos {T N : ℝ} (hN : 0 < N) (hNT : N < T) :
    0 < Real.log (T / (T - N)) - N / T := by
  have hT : 0 < T := lt_trans hN hNT
  have hTN : 0 < T - N := sub_pos.mpr hNT
  have hpos : 0 < (T - N) / T := div_pos hTN hT
  have hne : (T - N) / T ≠ 1 := ne_of_lt ((div_lt_one hT).mpr (by linarith))
  have hlt := Real.log_lt_sub_one_of_pos hpos hne
  have hinv : Real.log (T / (T - N)) = -Real.log ((T - N) / T) := by
    rw [← Real.log_inv, inv_div]
  have hsub : (T - N) / T - 1 = -(N / T) := by
    field_simp [hT.ne']
    ring
  linarith

/-- For fixed `N > 0`, `T ↦ logProbLow T N` is strictly increasing on `(N, ∞)`. -/
theorem strictMonoOn_logProbLow_T {N : ℝ} (hN : 0 < N) :
    StrictMonoOn (fun t ↦ logProbLow t N) (Set.Ioi N) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi N) ?_ ?_
  · intro t ht
    exact (hasDerivAt_logProbLow_T hN ht).differentiableAt.continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hasDerivAt_logProbLow_T hN ht).deriv]
    exact deriv_logProbLow_T_pos hN ht

/-- Closed form
`logProbUp T N = (T + 1) * log ((T + 1) / (T - N + 1)) - N * log (T / (T - N + 1)) - N`
(`\label{upper-bound-f_upt-n}`). -/
theorem logProbUp_eq {T N : ℝ} (hT : 0 < T) (hNT : N < T + 1) :
    logProbUp T N =
      (T + 1) * Real.log ((T + 1) / (T - N + 1)) - N * Real.log (T / (T - N + 1)) - N := by
  have hT1 : 0 < T + 1 := by linarith
  have hTN1 : 0 < T - N + 1 := by linarith
  rw [logProbUp_def, fUp_def, Real.log_div hT1.ne' hTN1.ne', Real.log_div hT.ne' hTN1.ne']
  ring

/-- Partial derivative `\partial logProbUp / \partial N = log ((T - N + 1) / T)`. -/
theorem hasDerivAt_logProbUp_N {T N : ℝ} (hT : 0 < T) (hNT : N < T + 1) :
    HasDerivAt (fun n ↦ logProbUp T n) (Real.log ((T - N + 1) / T)) N := by
  have hTN1 : 0 < T - N + 1 := by linarith
  have hsub : HasDerivAt (fun n : ℝ ↦ T - n + 1) (-1) N := by
    simpa using ((hasDerivAt_id N).const_sub T).add_const 1
  have hlog : HasDerivAt (fun n : ℝ ↦ Real.log (T - n + 1)) ((-1) * (T - N + 1)⁻¹) N :=
    hsub.log hTN1.ne'
  have hall :
      HasDerivAt
        (fun n : ℝ ↦
          (T + 1) * Real.log (T + 1) - (T - n + 1) * Real.log (T - n + 1) - n - n * Real.log T)
        ((0 - ((-1) * Real.log (T - N + 1) + (T - N + 1) * ((-1) * (T - N + 1)⁻¹)) - 1) -
          1 * Real.log T) N :=
    (((hasDerivAt_const N ((T + 1) * Real.log (T + 1))).sub (hsub.mul hlog)).sub
      (hasDerivAt_id N)).sub ((hasDerivAt_id N).mul_const (Real.log T))
  have hval :
      (0 - ((-1) * Real.log (T - N + 1) + (T - N + 1) * ((-1) * (T - N + 1)⁻¹)) - 1) -
          1 * Real.log T = Real.log ((T - N + 1) / T) := by
    rw [Real.log_div hTN1.ne' hT.ne']
    have hcancel : (T - N + 1) * ((-1) * (T - N + 1)⁻¹) = -1 := by
      field_simp [hTN1.ne']
    linarith
  have hfun : (fun n ↦ logProbUp T n) =
      fun n : ℝ ↦
        (T + 1) * Real.log (T + 1) - (T - n + 1) * Real.log (T - n + 1) - n - n * Real.log T := by
    ext n
    rw [logProbUp_def, fUp_def]
  rw [hfun]
  exact hval ▸ hall

/-- For `1 < N < T + 1`, `\partial logProbUp / \partial N < 0`. -/
theorem deriv_logProbUp_N_neg {T N : ℝ} (hT : 0 < T) (hN : 1 < N) (hNT : N < T + 1) :
    Real.log ((T - N + 1) / T) < 0 := by
  have hTN1 : 0 < T - N + 1 := by linarith
  exact Real.log_neg (div_pos hTN1 hT) ((div_lt_one hT).mpr (by linarith))

/-- Partial derivative
`\partial logProbUp / \partial T = log ((T + 1) / (T - N + 1)) - N / T`. -/
theorem hasDerivAt_logProbUp_T {T N : ℝ} (hT : 0 < T) (hNT : N < T + 1) :
    HasDerivAt (fun t ↦ logProbUp t N) (Real.log ((T + 1) / (T - N + 1)) - N / T) T := by
  have hT1 : 0 < T + 1 := by linarith
  have hTN1 : 0 < T - N + 1 := by linarith
  have hadd1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 T := (hasDerivAt_id T).add_const 1
  have hsub1 : HasDerivAt (fun t : ℝ ↦ t - N + 1) 1 T :=
    ((hasDerivAt_id T).sub_const N).add_const 1
  have hlogT : HasDerivAt (fun t : ℝ ↦ Real.log t) T⁻¹ T := Real.hasDerivAt_log hT.ne'
  have hlogT1 : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (1 * (T + 1)⁻¹) T := hadd1.log hT1.ne'
  have hlogTN1 : HasDerivAt (fun t : ℝ ↦ Real.log (t - N + 1)) (1 * (T - N + 1)⁻¹) T :=
    hsub1.log hTN1.ne'
  have hall :
      HasDerivAt
        (fun t : ℝ ↦
          (t + 1) * Real.log (t + 1) - (t - N + 1) * Real.log (t - N + 1) - N - N * Real.log t)
        (((1 * Real.log (T + 1) + (T + 1) * (1 * (T + 1)⁻¹)) -
          (1 * Real.log (T - N + 1) + (T - N + 1) * (1 * (T - N + 1)⁻¹)) - 0) - N * T⁻¹) T :=
    ((((hadd1.mul hlogT1).sub (hsub1.mul hlogTN1)).sub (hasDerivAt_const T N)).sub
      (hlogT.const_mul N))
  have hval :
      ((1 * Real.log (T + 1) + (T + 1) * (1 * (T + 1)⁻¹)) -
          (1 * Real.log (T - N + 1) + (T - N + 1) * (1 * (T - N + 1)⁻¹)) - 0) - N * T⁻¹ =
        Real.log ((T + 1) / (T - N + 1)) - N / T := by
    rw [Real.log_div hT1.ne' hTN1.ne', div_eq_mul_inv]
    have h1 : (T + 1) * (1 * (T + 1)⁻¹) = 1 := by field_simp [hT1.ne']
    have h2 : (T - N + 1) * (1 * (T - N + 1)⁻¹) = 1 := by field_simp [hTN1.ne']
    linarith
  have hfun : (fun t ↦ logProbUp t N) =
      fun t : ℝ ↦
        (t + 1) * Real.log (t + 1) - (t - N + 1) * Real.log (t - N + 1) - N - N * Real.log t := by
    ext t
    rw [logProbUp_def, fUp_def]
  rw [hfun]
  exact hval ▸ hall

/-- In the regime `2 * (N - 1) ^ 2 < T * (N - 2)` with `0 < T` and `N < T + 1`,
`\partial logProbUp / \partial T > 0`. -/
theorem deriv_logProbUp_T_pos {T N : ℝ} (hT : 0 < T) (hNT : N < T + 1)
    (hreg : 2 * (N - 1) ^ 2 < T * (N - 2)) :
    0 < Real.log ((T + 1) / (T - N + 1)) - N / T := by
  have hN2 : 0 < N - 2 := by nlinarith [sq_nonneg (N - 1)]
  have hN : 0 < N := by linarith
  have hTN1 : 0 < T - N + 1 := by linarith
  set u : ℝ := N / (T - N + 1)
  have hu : 0 < u := div_pos hN hTN1
  have h1u : 1 + u = (T + 1) / (T - N + 1) := by
    simp only [u]
    field_simp [hTN1.ne']
    ring
  have hlog := NumberTheory.BracketingCover.sub_sq_div_two_le_log_one_add hu.le
  rw [h1u] at hlog
  have hdiff :
      u - u ^ 2 / 2 - N / T =
        N * (T * (N - 2) - 2 * (N - 1) ^ 2) / (2 * T * (T - N + 1) ^ 2) := by
    simp only [u]
    field_simp [hT.ne', hTN1.ne']
    ring
  have hpos : 0 < u - u ^ 2 / 2 - N / T := by
    rw [hdiff]
    exact div_pos (mul_pos hN (sub_pos.mpr hreg)) (by positivity)
  linarith

/-! ### Subsection 3.2.3: Error Analysis (`\label{error-analysis}`) -/

/-- Exact expansion of the approximation gap `\Delta(T, N) = f_up(T, N) - f_low(T, N)`
(`\label{error-analysis}`). -/
theorem logBoundGap_eq {T N : ℝ} (hT : 0 < T) (hNT : N < T) :
    logBoundGap T N =
      Real.log ((T + 1) / (T - N + 1)) + T * Real.log ((T + 1) / T) -
        (T - N) * Real.log ((T - N + 1) / (T - N)) := by
  have hT1 : 0 < T + 1 := by linarith
  have hTN : 0 < T - N := sub_pos.mpr hNT
  have hTN1 : 0 < T - N + 1 := by linarith
  rw [logBoundGap_def, fUp_def, fLow_def, Real.log_div hT1.ne' hTN1.ne',
    Real.log_div hT1.ne' hT.ne', Real.log_div hTN1.ne' hTN.ne']
  ring

private lemma hasDerivAt_stepLog (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (t + 1) * Real.log (t + 1) - t * Real.log t)
      (Real.log ((x + 1) / x)) x := by
  have hx1 : 0 < x + 1 := by linarith
  have hadd : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
  have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (1 * (x + 1)⁻¹) x := hadd.log hx1.ne'
  have hlog0 : HasDerivAt (fun t : ℝ ↦ Real.log t) x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hall :
      HasDerivAt (fun t : ℝ ↦ (t + 1) * Real.log (t + 1) - t * Real.log t)
        ((1 * Real.log (x + 1) + (x + 1) * (1 * (x + 1)⁻¹)) - (1 * Real.log x + x * x⁻¹)) x :=
    (hadd.mul hlog1).sub ((hasDerivAt_id x).mul hlog0)
  have hval :
      (1 * Real.log (x + 1) + (x + 1) * (1 * (x + 1)⁻¹)) - (1 * Real.log x + x * x⁻¹) =
        Real.log ((x + 1) / x) := by
    rw [Real.log_div hx1.ne' hx.ne']
    have h1 : (x + 1) * (1 * (x + 1)⁻¹) = 1 := by field_simp [hx1.ne']
    have h2 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
    linarith
  rwa [hval] at hall

/-- For `0 < N < T`, the approximation gap `logBoundGap T N` is strictly positive. -/
theorem logBoundGap_pos {T N : ℝ} (hN : 0 < N) (hNT : N < T) : 0 < logBoundGap T N := by
  have hTN : 0 < T - N := sub_pos.mpr hNT
  let g : ℝ → ℝ := fun t ↦ (t + 1) * Real.log (t + 1) - t * Real.log t
  have hmono : StrictMonoOn g (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · intro x hx
      exact (hasDerivAt_stepLog x hx).differentiableAt.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hasDerivAt_stepLog x hx).deriv]
      exact Real.log_pos ((one_lt_div hx).mpr (by linarith))
  have hgap : logBoundGap T N = g T - g (T - N) := by
    rw [logBoundGap_def, fUp_def, fLow_def]
    dsimp [g]
    ring
  rw [hgap, sub_pos]
  exact hmono hTN (lt_trans hTN (by linarith)) (by linarith)

/-- First-order approximation upper bound `logBoundGap T N ≤ (N + 1) / (T - N + 1)`
(`\label{error-analysis}`). -/
theorem logBoundGap_le_div_succ {T N : ℝ} (hN : 0 < N) (hNT : N < T) :
    logBoundGap T N ≤ (N + 1) / (T - N + 1) := by
  have hT : 0 < T := lt_trans hN hNT
  have hTN : 0 < T - N := sub_pos.mpr hNT
  have hTN1 : 0 < T - N + 1 := by linarith
  rw [logBoundGap_eq hT hNT]
  have hb1 : Real.log ((T + 1) / (T - N + 1)) ≤ N / (T - N + 1) := by
    calc
      Real.log ((T + 1) / (T - N + 1))
          ≤ (T + 1) / (T - N + 1) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (by linarith) hTN1)
      _ = N / (T - N + 1) := by
            field_simp [hTN1.ne']
            ring
  have hb2 : T * Real.log ((T + 1) / T) ≤ 1 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < T + 1) hT)
    calc
      T * Real.log ((T + 1) / T)
          ≤ T * ((T + 1) / T - 1) := mul_le_mul_of_nonneg_left hlog hT.le
      _ = 1 := by
            field_simp [hT.ne']
            ring
  have hb3 : (T - N) / (T - N + 1) ≤ (T - N) * Real.log ((T - N + 1) / (T - N)) := by
    have hpos : 0 < (T - N) / (T - N + 1) := div_pos hTN hTN1
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hinv : Real.log ((T - N + 1) / (T - N)) = -Real.log ((T - N) / (T - N + 1)) := by
      rw [← Real.log_inv, inv_div]
    have h1 : 1 / (T - N + 1) ≤ Real.log ((T - N + 1) / (T - N)) := by
      have hsub : 1 - (T - N) / (T - N + 1) = 1 / (T - N + 1) := by
        field_simp [hTN1.ne']
        ring
      linarith
    calc
      (T - N) / (T - N + 1)
          = (T - N) * (1 / (T - N + 1)) := by ring
      _ ≤ (T - N) * Real.log ((T - N + 1) / (T - N)) :=
          mul_le_mul_of_nonneg_left h1 hTN.le
  have hsum : N / (T - N + 1) + 1 - (T - N) / (T - N + 1) = (N + 1) / (T - N + 1) := by
    field_simp [hTN1.ne']
    ring
  linarith

/-- Mean-value upper bound `logBoundGap T N ≤ N / (T - N)` for `0 < N < T`. -/
theorem logBoundGap_le_div {T N : ℝ} (hN : 0 < N) (hNT : N < T) :
    logBoundGap T N ≤ N / (T - N) := by
  have hTN : 0 < T - N := sub_pos.mpr hNT
  let g : ℝ → ℝ := fun t ↦ (t + 1) * Real.log (t + 1) - t * Real.log t
  have hdiff : DifferentiableOn ℝ g (Set.Icc (T - N) T) := fun x hx ↦
    (hasDerivAt_stepLog x (lt_of_lt_of_le hTN hx.1)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ Real.log ((t + 1) / t))
    (by linarith : T - N < T) hdiff.continuousOn
    (fun x hx ↦ hasDerivAt_stepLog x (lt_trans hTN hx.1))
  have hgap : logBoundGap T N = g T - g (T - N) := by
    rw [logBoundGap_def, fUp_def, fLow_def]
    dsimp [g]
    ring
  have hcpos : 0 < c := lt_trans hTN hc.1
  have hderiv_le : Real.log ((c + 1) / c) ≤ 1 / (T - N) := by
    calc
      Real.log ((c + 1) / c)
          ≤ (c + 1) / c - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hcpos)
      _ = 1 / c := by
            field_simp [hcpos.ne']
            ring
      _ ≤ 1 / (T - N) := one_div_le_one_div_of_le hTN hc.1.le
  have hsub : T - (T - N) = N := by ring
  rw [hgap]
  have hmul : g T - g (T - N) = Real.log ((c + 1) / c) * N := by
    rw [hsub] at hslope
    exact (div_eq_iff hN.ne').mp hslope.symm
  rw [hmul]
  calc
    Real.log ((c + 1) / c) * N ≤ (1 / (T - N)) * N :=
      mul_le_mul_of_nonneg_right hderiv_le hN.le
    _ = N / (T - N) := by ring

/-- At `T = 100 * N - 1` (`x = 100`) for `1 ≤ N`, `exp (logBoundGap T N) < 102 / 100`
(confirming the `~1%` ratio bound in `\label{error-analysis}`). -/
theorem exp_logBoundGap_at_hundred {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (logBoundGap (100 * (N : ℝ) - 1) (N : ℝ)) < 102 / 100 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNT : (N : ℝ) < 100 * (N : ℝ) - 1 := by linarith
  have hgap : logBoundGap (100 * (N : ℝ) - 1) (N : ℝ) ≤ 1 / 98 := by
    calc
      logBoundGap (100 * (N : ℝ) - 1) (N : ℝ)
          ≤ (N : ℝ) / ((100 * (N : ℝ) - 1) - (N : ℝ)) := logBoundGap_le_div hNpos hNT
      _ ≤ 1 / 98 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 98)]
            linarith
  have hexp : Real.exp (1 / 98 : ℝ) < 102 / 100 := by
    have hb := Real.exp_bound (by norm_num : |(1 / 98 : ℝ)| ≤ 1) (by norm_num : 0 < 2)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr hgap) hexp

/-! ### Subsection 3.3: Preventing Collision & Anti-Collision Sizing (`\label{eq:bits_alpha}`) -/

/-- Scaling identity `logProbLow (x * N) N = scaledLogProbLow N x` for `0 < N` and `1 < x`
(`\label{preventing-collision}`). -/
theorem logProbLow_mul_eq_scaledLogProbLow {N x : ℝ} (hN : 0 < N) (hx : 1 < x) :
    logProbLow (x * N) N = scaledLogProbLow N x := by
  have hxpos : 0 < x := by linarith
  have hNT : N < x * N := by nlinarith
  rw [logProbLow_eq (mul_pos hxpos hN) hNT, scaledLogProbLow_def]
  have hratio : x * N / (x * N - N) = x / (x - 1) := by
    have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'
    field_simp [hN.ne', hx1]
  rw [hratio]
  ring

/-- Quadratic lower bound `-N / (2 * (x - 1)) < scaledLogProbLow N x` for `0 < N` and `1 < x`
(`\label{error-rate.}`). -/
theorem scaledLogProbLow_gt {N x : ℝ} (hN : 0 < N) (hx : 1 < x) :
    -N / (2 * (x - 1)) < scaledLogProbLow N x := by
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  set u : ℝ := 1 / (x - 1)
  have hu : 0 < u := one_div_pos.mpr hx1
  have hratio : x / (x - 1) = 1 + u := by
    simp only [u]
    field_simp [hx1.ne']
    ring
  let h : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt h (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t / 2) t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have hd : HasDerivAt h (1 * (1 + t)⁻¹ - (1 - 2 * t / 2)) t :=
      (((hasDerivAt_id t).const_add 1).log ht1.ne').sub ((hasDerivAt_id t).sub hsq)
    have hval : 1 * (1 + t)⁻¹ - (1 - 2 * t / 2) = t ^ 2 / (1 + t) := by
      field_simp [ht1.ne']
      ring
    rwa [hval] at hd
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro t ht
      have ht1 : 0 < 1 + t := by have : 0 ≤ t := ht; linarith
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t / 2) t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have hd : HasDerivAt h (1 * (1 + t)⁻¹ - (1 - 2 * t / 2)) t :=
        (((hasDerivAt_id t).const_add 1).log ht1.ne').sub ((hasDerivAt_id t).sub hsq)
      exact hd.differentiableAt.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t ht).deriv]
      have ht0 : 0 < t := ht
      exact div_pos (sq_pos_of_pos ht0) (by linarith)
  have h0 : h 0 < h u := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu.le hu
  dsimp [h] at h0
  simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h0
  have hlt_log : u - u ^ 2 / 2 < Real.log (1 + u) := sub_pos.mp h0
  have hinner : -1 / (2 * (x - 1)) < (x - 1) * Real.log (x / (x - 1)) - 1 := by
    rw [hratio]
    have hmul : (x - 1) * (u - u ^ 2 / 2) < (x - 1) * Real.log (1 + u) :=
      mul_lt_mul_of_pos_left hlt_log hx1
    have hsimp : (x - 1) * (u - u ^ 2 / 2) = 1 - 1 / (2 * (x - 1)) := by
      simp only [u]
      field_simp [hx1.ne']
    have hneg : -1 / (2 * (x - 1)) = -(1 / (2 * (x - 1))) := neg_div (2 * (x - 1)) 1
    linarith
  rw [scaledLogProbLow_def]
  have hmulN := mul_lt_mul_of_pos_left hinner hN
  have hleft : N * (-1 / (2 * (x - 1))) = -N / (2 * (x - 1)) := by ring
  linarith

/-- Collision-prevention sufficiency theorem (Eq. `\label{eq:error_alpha_1}`): if
`-(N : ℝ) / (2 * log (1 - α)) + 1 < T / N`, then `birthdayCollisionProb T N < α`. -/
theorem birthdayCollisionProb_lt_of_gt_ratio {T N : ℕ} {α : ℝ}
    (hN : 1 ≤ N) (hNT : N < T) (hα0 : 0 < α) (hα1 : α < 1)
    (hratio : -(N : ℝ) / (2 * Real.log (1 - α)) + 1 < (T : ℝ) / (N : ℝ)) :
    birthdayCollisionProb T N < α := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hlog_neg : Real.log (1 - α) < 0 := Real.log_neg h1α (by linarith)
  have hden_neg : 2 * Real.log (1 - α) < 0 := by linarith
  set x : ℝ := (T : ℝ) / (N : ℝ)
  have hpos_term : 0 < -(N : ℝ) / (2 * Real.log (1 - α)) :=
    div_pos_of_neg_of_neg (neg_lt_zero.mpr hNpos) hden_neg
  have hx1 : 1 < x := by linarith
  have hxsub : -(N : ℝ) / (2 * Real.log (1 - α)) < x - 1 := by linarith
  have hlog_lt : Real.log (1 - α) < -(N : ℝ) / (2 * (x - 1)) := by
    have h1 : (x - 1) * (2 * Real.log (1 - α)) < -(N : ℝ) :=
      (div_lt_iff_of_neg hden_neg).mp hxsub
    rw [lt_div_iff₀ (by linarith : 0 < 2 * (x - 1))]
    linarith
  have hT_eq : x * (N : ℝ) = (T : ℝ) := div_mul_cancel₀ (T : ℝ) hNpos.ne'
  have hchain : Real.log (1 - α) < Real.log (birthdayNoCollisionProb T N) := by
    calc
      Real.log (1 - α)
          < -(N : ℝ) / (2 * (x - 1)) := hlog_lt
      _ < scaledLogProbLow (N : ℝ) x := scaledLogProbLow_gt hNpos hx1
      _ = logProbLow (T : ℝ) (N : ℝ) := by
          rw [← logProbLow_mul_eq_scaledLogProbLow hNpos hx1, hT_eq]
      _ ≤ Real.log (birthdayNoCollisionProb T N) :=
          logProbLow_le_log_birthdayNoCollisionProb hN hNT
  have hexp : 1 - α < birthdayNoCollisionProb T N := by
    calc
      1 - α = Real.exp (Real.log (1 - α)) := (Real.exp_log h1α).symm
      _ < Real.exp (Real.log (birthdayNoCollisionProb T N)) := Real.exp_lt_exp.mpr hchain
      _ = birthdayNoCollisionProb T N := Real.exp_log (birthdayNoCollisionProb_pos hNT.le)
  rw [birthdayCollisionProb_def, ← birthdayNoCollisionProb_def]
  linarith

private lemma neg_two_log_three_fifths_bounds :
    (48 / 47 : ℝ) < -2 * Real.log (3 / 5) ∧ -2 * Real.log (3 / 5) < (47 / 46 : ℝ) := by
  have hlo_exp : Real.exp (24 / 47 : ℝ) < 5 / 3 := by
    have hb := Real.exp_bound (by norm_num : |(24 / 47 : ℝ)| ≤ 1) (by norm_num : 0 < 6)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have hhi_exp : (5 / 3 : ℝ) < Real.exp (47 / 92 : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 47 / 92) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have hlog_inv : -Real.log (3 / 5 : ℝ) = Real.log (5 / 3 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  have hlo_log : (24 / 47 : ℝ) < -Real.log (3 / 5 : ℝ) := by
    rw [hlog_inv]
    calc
      (24 / 47 : ℝ) = Real.log (Real.exp (24 / 47 : ℝ)) := (Real.log_exp _).symm
      _ < Real.log (5 / 3 : ℝ) := Real.log_lt_log (Real.exp_pos _) hlo_exp
  have hhi_log : -Real.log (3 / 5 : ℝ) < (47 / 92 : ℝ) := by
    rw [hlog_inv]
    calc
      Real.log (5 / 3 : ℝ) < Real.log (Real.exp (47 / 92 : ℝ)) :=
        Real.log_lt_log (by norm_num) hhi_exp
      _ = 47 / 92 := Real.log_exp _
  constructor <;> linarith

/-- Quadratic pattern-count analysis (`\label{analysis}`):
1. For `0 < α ≤ 1 - exp (-1/2)` (`≈ 0.3935`), `1 ≤ -1 / (2 * log (1 - α))`, so
   `-(N : ℝ) / (2 * log (1 - α)) + 1 < x` implies `N + 1 < x` and `N ^ 2 < x * N`.
2. At `α = 2 / 5` (`0.4`), `-1 / (2 * log (1 - 2/5)) ∈ (46 / 47, 47 / 48)`, so
   `N < -(N : ℝ) / (2 * log (1 - 2/5)) + 1` for `N ≤ 47` and
   `-(N : ℝ) / (2 * log (1 - 2/5)) + 1 < N` for `48 ≤ N`. -/
theorem analysis_small_alpha_ratio :
    (∀ {α : ℝ}, 0 < α → α ≤ 1 - Real.exp (-1 / 2) → 1 ≤ -(1 / (2 * Real.log (1 - α)))) ∧
    (∀ {N x α : ℝ}, 1 ≤ N → 0 < α → α ≤ 1 - Real.exp (-1 / 2) →
      -N / (2 * Real.log (1 - α)) + 1 < x → N + 1 < x ∧ N ^ 2 < x * N) ∧
    (∀ N : ℕ, N ≤ 47 → (N : ℝ) < -(N : ℝ) / (2 * Real.log (1 - 2 / 5)) + 1) ∧
    (∀ N : ℕ, 48 ≤ N → -(N : ℝ) / (2 * Real.log (1 - 2 / 5)) + 1 < (N : ℝ)) := by
  have h1 : ∀ {α : ℝ}, 0 < α → α ≤ 1 - Real.exp (-1 / 2) →
      1 ≤ -(1 / (2 * Real.log (1 - α))) := by
    intro α hα0 hα1
    have hexp_pos : (0 : ℝ) < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
    have h1α : 0 < 1 - α := by linarith
    have hlog_neg : Real.log (1 - α) < 0 := Real.log_neg h1α (by linarith)
    have hlog_ge : -1 / 2 ≤ Real.log (1 - α) := by
      calc
        (-1 / 2 : ℝ) = Real.log (Real.exp (-1 / 2 : ℝ)) := (Real.log_exp _).symm
        _ ≤ Real.log (1 - α) := Real.log_le_log hexp_pos (by linarith)
    have hrew : -(1 / (2 * Real.log (1 - α))) = (-2 * Real.log (1 - α))⁻¹ := by
      rw [one_div, ← inv_neg]
      congr 1
      ring
    rw [hrew, one_le_inv₀ (by linarith)]
    linarith
  refine ⟨@h1, ?_, ?_, ?_⟩
  · intro N x α hN1 hα0 hα1 hx
    have hcoeff : 1 ≤ -(1 / (2 * Real.log (1 - α))) := h1 hα0 hα1
    have hNpos : 0 < N := by linarith
    have hN_le : N ≤ -N / (2 * Real.log (1 - α)) := by
      calc
        N = N * 1 := (mul_one N).symm
        _ ≤ N * -(1 / (2 * Real.log (1 - α))) := mul_le_mul_of_nonneg_left hcoeff hNpos.le
        _ = -N / (2 * Real.log (1 - α)) := by ring
    have hNx : N + 1 < x := by linarith
    refine ⟨hNx, ?_⟩
    nlinarith
  · intro N hN47
    obtain ⟨_, hhi⟩ := neg_two_log_three_fifths_bounds
    have hrew : -(N : ℝ) / (2 * Real.log (1 - 2 / 5 : ℝ)) =
        (N : ℝ) / (-2 * Real.log (3 / 5 : ℝ)) := by
      have : (1 - 2 / 5 : ℝ) = 3 / 5 := by norm_num
      rw [this]
      ring
    rw [hrew]
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      have hNle : (N : ℝ) ≤ 47 := Nat.cast_le.mpr hN47
      have h46 : (46 / 47 : ℝ) * (N : ℝ) < (N : ℝ) / (-2 * Real.log (3 / 5 : ℝ)) := by
        rw [lt_div_iff₀ (by linarith)]
        nlinarith
      linarith
  · intro N hN48
    obtain ⟨hlo, _⟩ := neg_two_log_three_fifths_bounds
    have hNge : (48 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN48
    have hrew : -(N : ℝ) / (2 * Real.log (1 - 2 / 5 : ℝ)) =
        (N : ℝ) / (-2 * Real.log (3 / 5 : ℝ)) := by
      have : (1 - 2 / 5 : ℝ) = 3 / 5 := by norm_num
      rw [this]
      ring
    rw [hrew]
    have h47 : (N : ℝ) / (-2 * Real.log (3 / 5 : ℝ)) < (47 / 48 : ℝ) * (N : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

/-- Anti-collision bit-length lower bound (Eq. `\label{eq:bits_alpha}`): for `0 < α < 1`,
`0 < N`, and `N / (2 * α) + 1 < x`, we have `-(N : ℝ) / (2 * log (1 - α)) + 1 < x`,
`N ^ 2 / (2 * α) < x * N`, and `2 * log₂ N - 1 - log₂ α < log₂ (x * N)`. -/
theorem anti_collision_bits_bound {N x α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hN : 0 < N) (hx : N / (2 * α) + 1 < x) :
    -N / (2 * Real.log (1 - α)) + 1 < x ∧
      N ^ 2 / (2 * α) < x * N ∧
      2 * Real.logb 2 N - 1 - Real.logb 2 α < Real.logb 2 (x * N) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hlog_le : Real.log (1 - α) ≤ -α := by
    linarith [Real.log_le_sub_one_of_pos h1α]
  have h2α : 0 < 2 * α := by linarith
  have hratio_le : -N / (2 * Real.log (1 - α)) ≤ N / (2 * α) := by
    have hrew : -N / (2 * Real.log (1 - α)) = N / (-2 * Real.log (1 - α)) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_left hN.le h2α (by linarith)
  have h1 : -N / (2 * Real.log (1 - α)) + 1 < x := by linarith
  have hx_gt : N / (2 * α) < x := by linarith
  have h2 : N ^ 2 / (2 * α) < x * N := by
    calc
      N ^ 2 / (2 * α) = (N / (2 * α)) * N := by ring
      _ < x * N := mul_lt_mul_of_pos_right hx_gt hN
  have hlogb : Real.logb 2 (N ^ 2 / (2 * α)) < Real.logb 2 (x * N) :=
    Real.logb_lt_logb (by norm_num) (div_pos (sq_pos_of_pos hN) h2α) h2
  have hlogb_eq : Real.logb 2 (N ^ 2 / (2 * α)) = 2 * Real.logb 2 N - 1 - Real.logb 2 α := by
    rw [Real.logb_div (sq_pos_of_pos hN).ne' h2α.ne', Real.logb_pow,
      Real.logb_mul (by norm_num) hα0.ne', Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring
  rw [hlogb_eq] at hlogb
  exact ⟨h1, h2, hlogb⟩

/-- Numerical milestone (`\label{anti-collision}`, lines 645–647): at tolerance `α = 10⁻⁴`,
the extra bit margin `-1 - log₂(10⁻⁴)` lies strictly between `12` and `13` (`⌈-1 - log₂(10⁻⁴)⌉ = 13`
extra bits). -/
theorem extra_bits_alpha_1e_neg4 :
    (12 : ℝ) < -1 - Real.logb 2 ((10 : ℝ) ^ (-4 : ℝ)) ∧
      -1 - Real.logb 2 ((10 : ℝ) ^ (-4 : ℝ)) < (13 : ℝ) := by
  have hpow : (10 : ℝ) ^ (-4 : ℝ) = ((10 : ℝ) ^ (4 : ℕ))⁻¹ := by norm_num
  have hlogb : -Real.logb 2 ((10 : ℝ) ^ (-4 : ℝ)) = Real.logb 2 ((10 : ℝ) ^ (4 : ℕ)) := by
    rw [hpow, Real.logb_inv, neg_neg]
  have h13 : (13 : ℝ) < Real.logb 2 ((10 : ℝ) ^ (4 : ℕ)) := by
    calc
      (13 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (13 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        norm_num
      _ < Real.logb 2 ((10 : ℝ) ^ (4 : ℕ)) :=
        Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have h14 : Real.logb 2 ((10 : ℝ) ^ (4 : ℕ)) < (14 : ℝ) := by
    calc
      Real.logb 2 ((10 : ℝ) ^ (4 : ℕ))
          < Real.logb 2 ((2 : ℝ) ^ (14 : ℕ)) :=
            Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
      _ = (14 : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
            norm_num
  have hrew : -1 - Real.logb 2 ((10 : ℝ) ^ (-4 : ℝ)) = Real.logb 2 ((10 : ℝ) ^ (4 : ℕ)) - 1 := by
    linarith [hlogb]
  rw [hrew]
  exact ⟨by linarith, by linarith⟩

/-- Numerical milestone (`\label{anti-collision}`, lines 647–657): for Earth's population
`N = 10¹⁰`, `2 * log₂(10¹⁰) ∈ (66, 67)` (`k_{0.4} = 66` bits, `k_{10⁻⁴} = 79` bits), and the
database storage `k * 10¹⁰ / (8 * 2³⁰)` GB lies in `(76.8, 76.9)` GB for `k = 66` and `(91.9, 92.1)`
GB for `k = 79`. -/
theorem bits_and_storage_earth_pop :
    ((66 : ℝ) < 2 * Real.logb 2 ((10 : ℝ) ^ (10 : ℝ)) ∧
      2 * Real.logb 2 ((10 : ℝ) ^ (10 : ℝ)) < (67 : ℝ)) ∧
    ((76.8 : ℝ) < (66 : ℝ) * 10 ^ 10 / (8 * 2 ^ 30) ∧
      (66 : ℝ) * 10 ^ 10 / (8 * 2 ^ 30) < (76.9 : ℝ)) ∧
    ((91.9 : ℝ) < (79 : ℝ) * 10 ^ 10 / (8 * 2 ^ 30) ∧
      (79 : ℝ) * 10 ^ 10 / (8 * 2 ^ 30) < (92.1 : ℝ)) := by
  have h10 : (10 : ℝ) ^ (10 : ℝ) = (10 : ℝ) ^ (10 : ℕ) := Real.rpow_natCast 10 10
  have hlogb : 2 * Real.logb 2 ((10 : ℝ) ^ (10 : ℝ)) = Real.logb 2 ((10 : ℝ) ^ (20 : ℕ)) := by
    rw [h10, Real.logb_pow, Real.logb_pow]
    push_cast
    ring
  have h66 : (66 : ℝ) < Real.logb 2 ((10 : ℝ) ^ (20 : ℕ)) := by
    calc
      (66 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (66 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        norm_num
      _ < Real.logb 2 ((10 : ℝ) ^ (20 : ℕ)) :=
        Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have h67 : Real.logb 2 ((10 : ℝ) ^ (20 : ℕ)) < (67 : ℝ) := by
    calc
      Real.logb 2 ((10 : ℝ) ^ (20 : ℕ))
          < Real.logb 2 ((2 : ℝ) ^ (67 : ℕ)) :=
            Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
      _ = (67 : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
            norm_num
  rw [hlogb]
  refine ⟨⟨h66, h67⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

end Papers.arxiv_2312_00019
