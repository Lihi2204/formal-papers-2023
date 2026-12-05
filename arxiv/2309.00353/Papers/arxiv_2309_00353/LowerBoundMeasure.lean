module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Bixuan Li, Nikita Shulga,
   "Metrical properties of the product of partial quotients with geometric mean in continued
   fractions", arXiv:2309.00353, https://arxiv.org/abs/2309.00353. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00353.LowerBoundIntervals
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

/-!
# Product Probability Measure and Milestone Product Formulas (`§4.2`)

Formalization of `§4.2` of `arXiv:2309.00353` under standard Lean axioms:

1. **Step ordering and disjoint index blocks**: strict monotonicity of `stepMinIdx` and
   `stepMaxIdx` (`stepMaxIdx_lt_stepMinIdx`, `stepMinIdx_strictMono`, `stepMaxIdx_strictMono`).
2. **Product probability measure (`cantorMeasure`)**: `SpecOutcome`, `StepOutcome`, `stepPMF`,
   `Measure.infinitePi` product measure `cantorProdMeasure`, continuous injective symbolic
   embedding `cantorEmbed`, pushforward `cantorMeasure`, full support
   `cantorMeasure_lowerCantorSet_eq_one`, and atomlessness `cantorMeasure_singleton_eq_zero`.
3. **Product formulas on fundamental intervals**: general upper bound
   `cantorMeasure_fundInterval_le`, exact formula `cantorMeasure_fundInterval_eq` on step-aligned
   orders, and exact milestone formulas at `i * f(N)`, `j * f(n_k) - 1`, `j * f(n_k)`,
   `j * f(n_k) + i * f(N)`, `m_k`, and across `2`-padded stretches `m_k ≤ len < f(n_{k+1})`.
-/

public section

namespace Papers.arxiv_2309_00353

open Filter Function GenContFract MeasureTheory Set
open scoped ENNReal Topology

/-! ### Step Order, Outcome Types, Product Measure `cantorMeasure`, and Support -/

theorem IsValidSchedule.le_self {d t : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ}
    (h : IsValidSchedule d t n) : ∀ k, k ≤ n k
  | 0 => Nat.zero_le _
  | k + 1 => by
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · exact h.one_le le_rfl
    · have ih := h.le_self hd k; have hgap := h.linearGap_strictMono hd hk
      rw [linearGap_apply, linearGap_apply] at hgap
      have : n k < n (k + 1) := by nlinarith
      omega

private lemma stepSpec_eq_largeDigit_imp {d t N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {p k i : ℕ} (hp : stepSpec d t N n p = .largeDigit k i) : 1 ≤ k ∧ 1 ≤ i ∧ i ≤ n k := by
  obtain ⟨hk, -, -⟩ := stageOfStep_spec h p; rw [stepSpec_def] at hp; dsimp only at hp
  split_ifs at hp with hq1 hq2 hq3 hrem <;> cases hp
  · exact ⟨hk, le_rfl, h.one_le hk⟩
  · have hm : (p - cumSteps d t N n (stageOfStep d t N n p) -
        (firstUCount d t N n (stageOfStep d t N n p) + 1)) /
        (rBlock d t N n (stageOfStep d t N n p) + 1) < n (stageOfStep d t N n p) - 1 :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    generalize (p - cumSteps d t N n (stageOfStep d t N n p) -
      (firstUCount d t N n (stageOfStep d t N n p) + 1)) /
      (rBlock d t N n (stageOfStep d t N n p) + 1) = m at hm ⊢
    have := h.one_le hk; omega

theorem stepMinIdx_le_stepMaxIdx {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (n : ℕ → ℕ) (p : ℕ) : stepMinIdx d t N n p ≤ stepMaxIdx d t N n p := by
  rw [stepMinIdx_def, stepMaxIdx_def]; have hfN := one_le_linearGap hd t hN
  cases stepSpec d t N n p with
  | uBlock base => exact Nat.add_le_add_left hfN base
  | largeDigit k i => exact le_rfl

private lemma stepBounds_of_stage {d t N : ℕ} {n : ℕ → ℕ} {p k : ℕ}
    (hk_eq : stageOfStep d t N n p = k) :
    let q := p - cumSteps d t N n k; let fu := firstUCount d t N n k
    let rk := rBlock d t N n k; let fk := linearGap d t (n k); let fN := linearGap d t N
    (q < fu → stepMinIdx d t N n p = q * fN + 1 ∧ stepMaxIdx d t N n p = (q + 1) * fN) ∧
    (q = fu → stepMinIdx d t N n p = fk ∧ stepMaxIdx d t N n p = fk) ∧
    (fu + 1 ≤ q → q < fu + 1 + (n k - 1) * (rk + 1) → (q - (fu + 1)) % (rk + 1) < rk →
      stepMinIdx d t N n p = ((q - (fu + 1)) / (rk + 1) + 1) * fk +
        (q - (fu + 1)) % (rk + 1) * fN + 1 ∧
      stepMaxIdx d t N n p = ((q - (fu + 1)) / (rk + 1) + 1) * fk +
        ((q - (fu + 1)) % (rk + 1) + 1) * fN) ∧
    (fu + 1 ≤ q → q < fu + 1 + (n k - 1) * (rk + 1) → rk ≤ (q - (fu + 1)) % (rk + 1) →
      stepMinIdx d t N n p = ((q - (fu + 1)) / (rk + 1) + 2) * fk ∧
      stepMaxIdx d t N n p = ((q - (fu + 1)) / (rk + 1) + 2) * fk) ∧
    (fu + 1 + (n k - 1) * (rk + 1) ≤ q →
      stepMinIdx d t N n p = n k * fk + (q - (fu + 1 + (n k - 1) * (rk + 1))) * fN + 1 ∧
      stepMaxIdx d t N n p =
        n k * fk + (q - (fu + 1 + (n k - 1) * (rk + 1)) + 1) * fN) := by
  dsimp only; rw [stepMinIdx_def, stepMaxIdx_def, stepSpec_def, hk_eq]; dsimp only
  split_ifs with h1 h2 h3 h4 <;> dsimp only <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    constructor <;> first | omega | ring

private lemma stepMinIdx_stage_bounds {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) (p : ℕ) :
    let k := stageOfStep d t N n p
    stageStart d t n k ≤ stepMinIdx d t N n p ∧
      stepMaxIdx d t N n p < linearGap d t (n (k + 1)) := by
  obtain ⟨hk, hp_lo, hp_hi⟩ := stageOfStep_spec h p
  have hp_hi' : p < cumSteps d t N n (stageOfStep d t N n p) +
      stageSteps d t N n (stageOfStep d t N n p) := by simpa [cumSteps_succ] using hp_hi
  rw [stageSteps_eq_expanded d t N n hk h] at hp_hi'; dsimp only
  generalize hk_eq : stageOfStep d t N n p = k at hk hp_lo hp_hi hp_hi' ⊢
  obtain ⟨b1, b2, b3, b4, b5⟩ := stepBounds_of_stage hk_eq
  set q := p - cumSteps d t N n k; set fu := firstUCount d t N n k
  set rk := rBlock d t N n k; set fk := linearGap d t (n k); set fN := linearGap d t N
  have hfk : 1 ≤ fk := one_le_linearGap hd t (h.one_le hk)
  have hfN : 1 ≤ fN := one_le_linearGap hd t hN
  have hnk := h.one_le hk
  have hrk : rk * fN ≤ fk - 1 := by
    dsimp [rk, fN, fk]; rw [rBlock_def]; exact Nat.div_mul_le_self _ _
  have hmul_lt : n k * fk < linearGap d t (n (k + 1)) - 1 := h.mul_linearGap_lt hk
  have hfk_lt : fk < linearGap d t (n (k + 1)) := h.linearGap_strictMono hd hk
  have hmend : n k * fk + vBlock d t N n k * fN ≤ linearGap d t (n (k + 1)) - 1 := by
    simpa [mEnd_def, fk, fN] using h.mEnd_le (N := N) hk
  have hstage_le : stageStart d t n k ≤ fk := by
    rcases eq_or_lt_of_le hk with hk1 | hk2
    · subst hk1; rw [stageStart_one]; exact hfk
    · rw [stageStart_of_two_le d t n hk2]
  by_cases h1 : q < fu
  · obtain ⟨hmin, hmax⟩ := b1 h1
    have hk1 : k = 1 := by
      by_contra hne
      have : fu = 0 := by dsimp [fu]; rw [firstUCount_def]; exact ite_eq_right hne
      omega
    subst hk1
    have hfu_eq : fu = rk := by dsimp [fu, rk]; rw [firstUCount_def]; simp
    have hmul := Nat.mul_le_mul_right fN (by omega : q + 1 ≤ rk)
    rw [hmin, hmax, stageStart_one]; omega
  · by_cases h2 : q = fu
    · obtain ⟨hmin, hmax⟩ := b2 h2; have := Nat.mul_le_mul_right fk hnk
      rw [hmin, hmax]; omega
    · by_cases h3 : q < fu + 1 + (n k - 1) * (rk + 1)
      · have hm_lt : (q - (fu + 1)) / (rk + 1) < n k - 1 :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
        have hlo : fk ≤ ((q - (fu + 1)) / (rk + 1) + 1) * fk :=
          Nat.le_mul_of_pos_left fk (Nat.add_one_pos _)
        have hm2_le := Nat.mul_le_mul_right fk (by omega : (q - (fu + 1)) / (rk + 1) + 2 ≤ n k)
        have hsucc : ((q - (fu + 1)) / (rk + 1) + 1) * fk + fk =
            ((q - (fu + 1)) / (rk + 1) + 2) * fk := by ring
        by_cases h4 : (q - (fu + 1)) % (rk + 1) < rk
        · obtain ⟨hmin, hmax⟩ := b3 (by omega) h3 h4
          have hrem_mul :=
            Nat.mul_le_mul_right fN (by omega : (q - (fu + 1)) % (rk + 1) + 1 ≤ rk)
          have hring : ((q - (fu + 1)) / (rk + 1) + 1) * fk +
              ((q - (fu + 1)) % (rk + 1) + 1) * fN =
              ((q - (fu + 1)) / (rk + 1) + 1) * fk + (q - (fu + 1)) % (rk + 1) * fN + fN := by
            ring
          rw [hmin, hmax]; omega
        · obtain ⟨hmin, hmax⟩ := b4 (by omega) h3 (by omega)
          have hlo2 : fk ≤ ((q - (fu + 1)) / (rk + 1) + 2) * fk :=
            Nat.le_mul_of_pos_left fk (Nat.add_one_pos _)
          rw [hmin, hmax]; omega
      · obtain ⟨hmin, hmax⟩ := b5 (by omega)
        set tIdx := q - (fu + 1 + (n k - 1) * (rk + 1))
        have hlo := Nat.le_mul_of_pos_left fk hnk
        have htv := Nat.mul_le_mul_right fN (by omega : tIdx + 1 ≤ vBlock d t N n k)
        have hring : n k * fk + (tIdx + 1) * fN = n k * fk + tIdx * fN + fN := by ring
        rw [hmin, hmax]; omega

private lemma div_mod_succ_of_lt {u r : ℕ} (hrem : u % (r + 1) < r) :
    (u + 1) / (r + 1) = u / (r + 1) ∧ (u + 1) % (r + 1) = u % (r + 1) + 1 := by
  have h1 : u + 1 = (u % (r + 1) + 1) + (r + 1) * (u / (r + 1)) := by
    have := (Nat.div_add_mod u (r + 1)).symm; omega
  have hlt : u % (r + 1) + 1 < r + 1 := by omega
  rw [h1, Nat.add_mul_div_left _ _ (Nat.succ_pos r), Nat.div_eq_of_lt hlt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]; exact ⟨rfl, rfl⟩

private lemma div_mod_succ_of_ge {u r : ℕ} (hrem : r ≤ u % (r + 1)) :
    (u + 1) / (r + 1) = u / (r + 1) + 1 ∧ (u + 1) % (r + 1) = 0 := by
  have hdm := (Nat.div_add_mod u (r + 1)).symm
  have hlt : u % (r + 1) < r + 1 := Nat.mod_lt u (by omega)
  have hmeq : u % (r + 1) = r := by omega
  have h1 : u + 1 = (r + 1) * (u / (r + 1) + 1) := by
    rw [hmeq] at hdm
    linarith [show (r + 1) * (u / (r + 1) + 1) = (r + 1) * (u / (r + 1)) + (r + 1) by ring]
  rw [h1, Nat.mul_div_cancel_left _ (Nat.succ_pos r), Nat.mul_mod_right]; exact ⟨rfl, rfl⟩

private lemma stepMaxIdx_lt_stepMinIdx_succ {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) (p : ℕ) :
    stepMaxIdx d t N n p < stepMinIdx d t N n (p + 1) := by
  obtain ⟨hk, hp_lo, hp_hi⟩ := stageOfStep_spec h p
  generalize hk_eq : stageOfStep d t N n p = k at hk hp_lo hp_hi
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp_hi) with hcross | hsame
  · rw [Nat.succ_eq_add_one] at hcross
    have hst1 : stageOfStep d t N n (p + 1) = k + 1 := by
      refine (stageOfStep_eq_iff h (by omega : 1 ≤ k + 1)).mpr ⟨hcross.ge, ?_⟩
      rw [hcross, cumSteps_succ d t N n (k + 1), stageSteps_def,
        ite_eq_right_iff.mpr (by omega)]
      have := h.one_le (by omega : 1 ≤ k + 1); omega
    have hb2 := (stepMinIdx_stage_bounds hd hN h (p + 1)).1
    rw [hst1, stageStart_of_two_le d t n (by omega)] at hb2
    have hb1 := (stepMinIdx_stage_bounds hd hN h p).2; rw [hk_eq] at hb1
    exact lt_of_lt_of_le hb1 hb2
  · rw [Nat.succ_eq_add_one] at hsame
    have hst1 := (stageOfStep_eq_iff h hk).mpr ⟨hp_lo.trans (Nat.le_succ p), hsame⟩
    have hp_hi' : p + 1 < cumSteps d t N n k + stageSteps d t N n k := by
      simpa [cumSteps_succ] using hsame
    rw [stageSteps_eq_expanded d t N n hk h] at hp_hi'
    obtain ⟨b0_1, b0_2, b0_3, b0_4, b0_5⟩ := stepBounds_of_stage hk_eq
    obtain ⟨b1_1, b1_2, b1_3, b1_4, b1_5⟩ := stepBounds_of_stage hst1
    have hsub : p + 1 - cumSteps d t N n k = (p - cumSteps d t N n k) + 1 := by omega
    rw [hsub] at b1_1 b1_2 b1_3 b1_4 b1_5
    set q := p - cumSteps d t N n k
    have hnk := h.one_le hk; set fu := firstUCount d t N n k
    set rk := rBlock d t N n k; set fk := linearGap d t (n k); set fN := linearGap d t N
    have hfk : 1 ≤ fk := one_le_linearGap hd t hnk
    have hfN : 1 ≤ fN := one_le_linearGap hd t hN
    have hrk : rk * fN ≤ fk - 1 := by
      dsimp [rk, fN, fk]; rw [rBlock_def]; exact Nat.div_mul_le_self _ _
    have hfu_le : fu ≤ rk := by
      change firstUCount d t N n k ≤ rBlock d t N n k; rw [firstUCount_def]
      split_ifs with hk1; · subst hk1; exact le_rfl
      · omega
    clear_value q fu rk fk fN; by_cases h1 : q < fu
    · rw [(b0_1 h1).2]; by_cases h1' : q + 1 < fu
      · rw [(b1_1 h1').1]; omega
      · rw [(b1_2 (by omega)).1]
        have := Nat.mul_le_mul_right fN (by omega : q + 1 ≤ rk); omega
    · by_cases h2 : q = fu
      · rw [(b0_2 h2).2]; by_cases h3 : q + 1 < fu + 1 + (n k - 1) * (rk + 1)
        · have h0 : q + 1 - (fu + 1) = 0 := by omega
          by_cases h4 : (q + 1 - (fu + 1)) % (rk + 1) < rk
          · rw [(b1_3 (by omega) h3 h4).1, h0, Nat.zero_div, Nat.zero_mod]; omega
          · rw [(b1_4 (by omega) h3 (by omega)).1, h0, Nat.zero_div]
            have : fk + fk = 2 * fk := by ring
            omega
        · rw [(b1_5 (by omega)).1]; have := Nat.mul_le_mul_right fk hnk; omega
      · by_cases h3 : q < fu + 1 + (n k - 1) * (rk + 1)
        · have hrem_lt : q - (fu + 1) < (n k - 1) * (rk + 1) := by omega
          rw [show q + 1 - (fu + 1) = (q - (fu + 1)) + 1 by omega] at b1_3 b1_4
          generalize hu_def : q - (fu + 1) = u at b0_3 b0_4 b1_3 b1_4 hrem_lt
          have hm_lt : u / (rk + 1) < n k - 1 :=
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hrem_lt)
          by_cases h4 : u % (rk + 1) < rk
          · rw [(b0_3 (by omega) h3 h4).2]; obtain ⟨hdv, hmd⟩ := div_mod_succ_of_lt h4
            by_cases h3' : q + 1 < fu + 1 + (n k - 1) * (rk + 1)
            · by_cases h4' : (u + 1) % (rk + 1) < rk
              · rw [(b1_3 (by omega) h3' h4').1, hdv, hmd]
                have : (u % (rk + 1) + 1) * fN = u % (rk + 1) * fN + fN := by ring
                omega
              · rw [(b1_4 (by omega) h3' (by omega)).1, hdv]
                have := Nat.mul_le_mul_right fN (by omega : u % (rk + 1) + 1 ≤ rk)
                have hsucc : (u / (rk + 1) + 1) * fk + fk = (u / (rk + 1) + 2) * fk := by
                  ring
                omega
            · exfalso; have hdm := (Nat.div_add_mod u (rk + 1)).symm
              have := Nat.mul_le_mul_right (rk + 1) (by omega : u / (rk + 1) + 1 ≤ n k - 1)
              have hring : (u / (rk + 1) + 1) * (rk + 1) =
                (rk + 1) * (u / (rk + 1)) + (rk + 1) := by ring
              omega
          · rw [(b0_4 (by omega) h3 (by omega)).2]
            obtain ⟨hdv, hmd⟩ := div_mod_succ_of_ge (by omega : rk ≤ u % (rk + 1))
            simp only [hdv, hmd] at b1_3 b1_4
            by_cases h3' : q + 1 < fu + 1 + (n k - 1) * (rk + 1)
            · by_cases h4' : 0 < rk
              · rw [(b1_3 (by omega) h3' h4').1]
                have : (u / (rk + 1) + 1 + 1) * fk = (u / (rk + 1) + 2) * fk := by ring
                omega
              · rw [(b1_4 (by omega) h3' (by omega)).1]
                have hring : (u / (rk + 1) + 1 + 2) * fk =
                  (u / (rk + 1) + 2) * fk + fk := by ring
                omega
            · rw [(b1_5 (by omega)).1]
              have := Nat.mul_le_mul_right fk (by omega : u / (rk + 1) + 2 ≤ n k)
              omega
        · rw [(b0_5 (by omega)).2, (b1_5 (by omega)).1,
            show q + 1 - (fu + 1 + (n k - 1) * (rk + 1)) =
              (q - (fu + 1 + (n k - 1) * (rk + 1))) + 1 by omega, Nat.succ_mul]; omega

theorem stepMaxIdx_lt_stepMinIdx {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) {p q : ℕ} (hpq : p < q) :
    stepMaxIdx d t N n p < stepMinIdx d t N n q := by
  induction q, hpq using Nat.le_induction with
  | base => exact stepMaxIdx_lt_stepMinIdx_succ hd hN h p
  | succ m _ ih => exact ih.trans ((stepMinIdx_le_stepMaxIdx hd hN n m).trans_lt
      (stepMaxIdx_lt_stepMinIdx_succ hd hN h m))

theorem stepMaxIdx_strictMono {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) : StrictMono (stepMaxIdx d t N n) :=
  fun _ _ hpq ↦ (stepMaxIdx_lt_stepMinIdx hd hN h hpq).trans_le
    (stepMinIdx_le_stepMaxIdx hd hN n _)

theorem stepMinIdx_strictMono {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) : StrictMono (stepMinIdx d t N n) :=
  fun _ _ hpq ↦ (stepMinIdx_le_stepMaxIdx hd hN n _).trans_lt
    (stepMaxIdx_lt_stepMinIdx hd hN h hpq)

private lemma add_one_le_stepMinIdx {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) (p : ℕ) : p + 1 ≤ stepMinIdx d t N n p := by
  induction p with
  | zero =>
    have hb := (stepMinIdx_stage_bounds hd hN h 0).1
    have hst1 := (stageOfStep_spec (N := N) h 0).1
    have hst_le : 1 ≤ stageStart d t n (stageOfStep d t N n 0) := by
      rcases eq_or_lt_of_le hst1 with heq | hlt
      · rw [← heq, stageStart_one]
      · rw [stageStart_of_two_le d t n hlt]; exact one_le_linearGap hd t (h.one_le hst1)
    exact hst_le.trans hb
  | succ m ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (stepMinIdx_strictMono hd hN h (Nat.lt_succ_self m)))

private lemma largeStepIdx_of_stepSpec_eq_largeDigit {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) {p k i : ℕ}
    (hp : stepSpec d t N n p = .largeDigit k i) : largeStepIdx d t N n k i = p := by
  obtain ⟨hk, hi1, hin⟩ := stepSpec_eq_largeDigit_imp h hp
  refine (stepMinIdx_strictMono hd hN h).injective ?_
  rw [stepMinIdx_def, stepMinIdx_def, stepSpec_largeStepIdx h hk hi1 hin, hp]

/-- Outcome space indexed by `StepSpec` (`Fin (f(N)) → Fin M` on `𝒰`-blocks, uniform choice in
`[digitLo, digitHi]` on large digits). -/
def SpecOutcome (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) : StepSpec → Type
  | .uBlock _ => Fin (linearGap d t N) → Fin M
  | .largeDigit k i => Fin (digitHi B d s n k i + 1 - digitLo B d s n k i)

/-- Outcome space at random step `p`. -/
abbrev StepOutcome (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) (p : ℕ) : Type :=
  SpecOutcome d t B s M N n (stepSpec d t N n p)

instance instTopologicalSpaceSpecOutcome (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (sp : StepSpec) : TopologicalSpace (SpecOutcome d t B s M N n sp) := ⊥
instance instDiscreteTopologySpecOutcome (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (sp : StepSpec) : DiscreteTopology (SpecOutcome d t B s M N n sp) := ⟨rfl⟩
instance instMeasurableSpaceSpecOutcome (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (sp : StepSpec) : MeasurableSpace (SpecOutcome d t B s M N n sp) := ⊤
instance instDiscreteMeasurableSpaceSpecOutcome (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (sp : StepSpec) : DiscreteMeasurableSpace (SpecOutcome d t B s M N n sp) :=
  ⟨fun _ ↦ trivial⟩

noncomputable instance instFintypeSpecOutcome (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) :
    ∀ sp : StepSpec, Fintype (SpecOutcome d t B s M N n sp)
  | .uBlock _ => inferInstanceAs (Fintype (Fin (linearGap d t N) → Fin M))
  | .largeDigit k i =>
    inferInstanceAs (Fintype (Fin (digitHi B d s n k i + 1 - digitLo B d s n k i)))

noncomputable instance instDecidableEqSpecOutcome (d t : ℕ) (B s : ℝ) (M N : ℕ)
    (n : ℕ → ℕ) : ∀ sp : StepSpec, DecidableEq (SpecOutcome d t B s M N n sp)
  | .uBlock _ => inferInstanceAs (DecidableEq (Fin (linearGap d t N) → Fin M))
  | .largeDigit k i =>
    inferInstanceAs (DecidableEq (Fin (digitHi B d s n k i + 1 - digitLo B d s n k i)))

private def castOutcome {d t : ℕ} {B s : ℝ} {M N : ℕ} {n : ℕ → ℕ} {sp₁ sp₂ : StepSpec}
    (h : sp₁ = sp₂) (x : SpecOutcome d t B s M N n sp₁) :
    SpecOutcome d t B s M N n sp₂ := h ▸ x

private lemma castOutcome_symm_self {d t : ℕ} {B s : ℝ} {M N : ℕ} {n : ℕ → ℕ}
    {sp₁ sp₂ : StepSpec} (h : sp₁ = sp₂) (x : SpecOutcome d t B s M N n sp₁) :
    castOutcome h.symm (castOutcome h x) = x := by subst h; rfl

private lemma castOutcome_inj {d t : ℕ} {B s : ℝ} {M N : ℕ} {n : ℕ → ℕ}
    {sp₁ sp₂ : StepSpec} (h : sp₁ = sp₂) {x y : SpecOutcome d t B s M N n sp₁}
    (hxy : castOutcome h x = castOutcome h y) : x = y := by subst h; exact hxy

/-- Unnormalized Gibbs weight `q_{f(N)}(w)^{-2s} B^{-(2s-1) d N}` for `w ∈ 𝒰`. -/
noncomputable def uBlockWeight (d t : ℕ) (B s : ℝ) (M N : ℕ)
    (w : Fin (linearGap d t N) → Fin M) : ℝ≥0∞ :=
  ENNReal.ofReal ((cfDenSeq (wordSeq fun i ↦ (w i).1 + 1) (linearGap d t N) : ℝ) ^ (-2 * s) *
    B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ)))

theorem uBlockWeight_def (d t : ℕ) (B s : ℝ) (M N : ℕ)
    (w : Fin (linearGap d t N) → Fin M) :
    uBlockWeight d t B s M N w =
      ENNReal.ofReal
        ((cfDenSeq (wordSeq fun i ↦ (w i).1 + 1) (linearGap d t N) : ℝ) ^ (-2 * s) *
          B ^ (-(2 * s - 1) * (d : ℝ) * (N : ℝ))) := by rfl

private def finEquivIcc (M m : ℕ) : (Fin m → Fin M) ≃ (Fin m → Icc (1 : ℕ) M) where
  toFun w i := ⟨(w i).1 + 1, mem_Icc.mpr ⟨Nat.succ_pos _, (w i).2⟩⟩
  invFun v i := ⟨(v i).1 - 1, by have := mem_Icc.mp (v i).2; omega⟩
  left_inv w := funext fun _ ↦ Fin.ext (by simp)
  right_inv v :=
    funext fun i ↦ Subtype.ext (by have := (mem_Icc.mp (v i).2).1; dsimp only; omega)

theorem sum_uBlockWeight_eq_levelCritSum (d t : ℕ) (B s : ℝ) (M N : ℕ) :
    ∑ w : Fin (linearGap d t N) → Fin M, uBlockWeight d t B s M N w =
      levelCritSum d t (Icc 1 M) B s N := by
  rw [levelCritSum_def, ← (finEquivIcc M (linearGap d t N)).tsum_eq]
  exact (tsum_eq_sum fun _ h ↦ (h <| Finset.mem_univ _).elim).symm

theorem levelCritSum_pos (d t : ℕ) {B : ℝ} (hB : 0 < B) (s : ℝ) {M : ℕ} (hM : 1 ≤ M)
    (N : ℕ) : 0 < levelCritSum d t (Icc 1 M) B s N := by
  rw [← sum_uBlockWeight_eq_levelCritSum]
  let w₀ : Fin (linearGap d t N) → Fin M := fun _ ↦ ⟨0, hM⟩
  have hpos : 0 < uBlockWeight d t B s M N w₀ := by
    rw [uBlockWeight, ENNReal.ofReal_pos]
    exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr
      (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq (fun _ ↦ Nat.succ_pos _) j)) _)
      (Real.rpow_pos_of_pos hB _)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ w₀))

theorem levelCritSum_lt_top (d t : ℕ) (B s : ℝ) (M N : ℕ) :
    levelCritSum d t (Icc 1 M) B s N < ⊤ := by
  rw [← sum_uBlockWeight_eq_levelCritSum]
  exact lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top)

private noncomputable def uBlockPMF (d t : ℕ) (B s : ℝ) (M N : ℕ) (hB : 0 < B)
    (hM : 1 ≤ M) : PMF (Fin (linearGap d t N) → Fin M) :=
  PMF.ofFintype
    (fun w ↦ uBlockWeight d t B s M N w * (levelCritSum d t (Icc 1 M) B s N)⁻¹) (by
      rw [← Finset.sum_mul, sum_uBlockWeight_eq_levelCritSum]
      exact ENNReal.mul_inv_cancel (levelCritSum_pos d t hB s hM N).ne'
        (levelCritSum_lt_top d t B s M N).ne)

private noncomputable def largeDigitPMF (cnt : ℕ) (hcnt : 1 ≤ cnt) : PMF (Fin cnt) :=
  PMF.ofFintype (fun _ : Fin cnt ↦ (cnt : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top cnt))

private noncomputable def specPMF (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1) (hM : 1 ≤ M) (h : IsValidSchedule d t n)
    (sp : StepSpec) (hsp : ∀ k i, sp = .largeDigit k i → 1 ≤ k) :
    PMF (SpecOutcome d t B s M N n sp) :=
  match sp with
  | .uBlock _ => uBlockPMF d t B s M N (by linarith) hM
  | .largeDigit k i => largeDigitPMF (digitHi B d s n k i + 1 - digitLo B d s n k i)
      (by have := digitLo_le_digitHi hB d hs0 hs1 (h.one_le (hsp k i rfl)) i; omega)

/-- Per-step probability mass function on `StepOutcome d t B s M N n p`. -/
noncomputable def stepPMF (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1) (hM : 1 ≤ M) (h : IsValidSchedule d t n)
    (p : ℕ) : PMF (StepOutcome d t B s M N n p) :=
  specPMF d t B s M N n hB hs0 hs1 hM h (stepSpec d t N n p)
    fun _ _ hp ↦ (stepSpec_eq_largeDigit_imp h hp).1

private lemma stepPMF_apply_cast {d t : ℕ} {B s : ℝ} {M N : ℕ} {n : ℕ → ℕ}
    (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1) (hM : 1 ≤ M) (h : IsValidSchedule d t n)
    {p : ℕ} {sp : StepSpec} (hp : stepSpec d t N n p = sp)
    (hsp : ∀ k i, sp = .largeDigit k i → 1 ≤ k) (x : SpecOutcome d t B s M N n sp) :
    (stepPMF d t B s M N n hB hs0 hs1 hM h p) (castOutcome hp.symm x) =
      specPMF d t B s M N n hB hs0 hs1 hM h sp hsp x := by subst hp; rfl

/-- Product probability measure on `∀ p, StepOutcome d t B s M N n p` via `Measure.infinitePi`. -/
noncomputable def cantorProdMeasure (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1) (hM : 1 ≤ M) (h : IsValidSchedule d t n) :
    Measure (∀ p : ℕ, StepOutcome d t B s M N n p) :=
  Measure.infinitePi fun p ↦ (stepPMF d t B s M N n hB hs0 hs1 hM h p).toMeasure

instance instIsProbabilityMeasureCantorProdMeasure (d t : ℕ) (B s : ℝ) (M N : ℕ)
    (n : ℕ → ℕ) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1) (hM : 1 ≤ M)
    (h : IsValidSchedule d t n) :
    IsProbabilityMeasure (cantorProdMeasure d t B s M N n hB hs0 hs1 hM h) := by
  rw [cantorProdMeasure]; infer_instance

/-- Extract partial quotient digit from a `SpecOutcome`. -/
noncomputable def outcomeDigit {d t : ℕ} {B s : ℝ} {M N : ℕ} {n : ℕ → ℕ}
    (sp : StepSpec) (pos : ℕ) (x : SpecOutcome d t B s M N n sp) : ℕ :=
  match sp, x with
  | .uBlock _, w => if hpos : pos < linearGap d t N then (w ⟨pos, hpos⟩).1 + 1 else 1
  | .largeDigit k i, c => digitLo B d s n k i + c.1

/-- `1`-indexed continued fraction digit sequence decoded from `α : ∀ p, StepOutcome ... p`. -/
noncomputable def cantorDigitSeq (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (α : ∀ p : ℕ, StepOutcome d t B s M N n p) (idx : ℕ) : ℕ :=
  if idx = 0 then 0
  else match classifyIndex d t N n idx with
    | .uBlock p pos => outcomeDigit (stepSpec d t N n p) pos (α p)
    | .largeDigit k i => outcomeDigit (stepSpec d t N n (largeStepIdx d t N n k i)) 0
        (α (largeStepIdx d t N n k i))
    | .pad2 => 2

/-- Continuous symbolic embedding `α ↦ [0; cantorDigitSeq α 1, cantorDigitSeq α 2, …]`. -/
noncomputable def cantorEmbed (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (α : ∀ p : ℕ, StepOutcome d t B s M N n p) : ℝ :=
  infEvalInt 0 (cantorDigitSeq d t B s M N n α)

/-- Pushforward Cantor probability measure `μ` on `[0, 1)` supported on `lowerCantorSet`. -/
noncomputable def cantorMeasure (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1) (hM : 1 ≤ M) (h : IsValidSchedule d t n) :
    Measure ℝ :=
  (cantorProdMeasure d t B s M N n hB hs0 hs1 hM h).map (cantorEmbed d t B s M N n)

private lemma one_le_outcomeDigit {d t : ℕ} {B s : ℝ} (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) {M N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n) (sp : StepSpec)
    (hsp : ∀ k i, sp = .largeDigit k i → 1 ≤ k) (pos : ℕ)
    (x : SpecOutcome d t B s M N n sp) : 1 ≤ outcomeDigit sp pos x := by
  cases sp with
  | uBlock _ => dsimp only [outcomeDigit]; split_ifs <;> omega
  | largeDigit k i =>
    exact (one_le_digitLo hB d hs0 hs1 (h.one_le (hsp k i rfl)) i).trans
      (Nat.le_add_right _ _)

theorem cantorDigitSeq_one_le {d t : ℕ} {B s : ℝ} (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    {M N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    (α : ∀ p : ℕ, StepOutcome d t B s M N n p) (idx : ℕ) (hidx : 1 ≤ idx) :
    1 ≤ cantorDigitSeq d t B s M N n α idx := by
  rw [cantorDigitSeq, ite_eq_right_iff.mpr (by omega)]
  cases hcls : classifyIndex d t N n idx with
  | uBlock _ _ | largeDigit _ _ =>
    exact one_le_outcomeDigit hB hs0 hs1 h _
      (fun _ _ hp ↦ (stepSpec_eq_largeDigit_imp h hp).1) _ _
  | pad2 => norm_num

private lemma outcomeDigit_spec_uBlock {d t : ℕ} {B s : ℝ} {M N : ℕ} {n : ℕ → ℕ}
    {sp : StepSpec} {pos base : ℕ} (hp : sp = .uBlock base)
    (hpos : pos < linearGap d t N) (x : SpecOutcome d t B s M N n sp) :
    outcomeDigit sp pos x = ((castOutcome hp x) ⟨pos, hpos⟩).1 + 1 := by
  subst hp; dsimp only [outcomeDigit, castOutcome]
  rw [dite_eq_left_of_eq_true (eq_true hpos)]

private lemma outcomeDigit_uBlock {d t : ℕ} {B s : ℝ} {M N : ℕ} {n : ℕ → ℕ}
    {p pos base : ℕ} (hp : stepSpec d t N n p = .uBlock base)
    (hpos : pos < linearGap d t N) (x : StepOutcome d t B s M N n p) :
    outcomeDigit (stepSpec d t N n p) pos x = ((castOutcome hp x) ⟨pos, hpos⟩).1 + 1 :=
  outcomeDigit_spec_uBlock hp hpos x

private lemma outcomeDigit_spec_largeDigit {d t : ℕ} {B s : ℝ} {M N : ℕ} {n : ℕ → ℕ}
    {sp : StepSpec} {k i : ℕ} (hp : sp = .largeDigit k i)
    (x : SpecOutcome d t B s M N n sp) :
    outcomeDigit sp 0 x = digitLo B d s n k i + (castOutcome hp x).1 := by
  subst hp; rfl

private lemma outcomeDigit_largeDigit {d t : ℕ} {B s : ℝ} {M N : ℕ} {n : ℕ → ℕ}
    {p k i : ℕ} (hp : stepSpec d t N n p = .largeDigit k i)
    (x : StepOutcome d t B s M N n p) :
    outcomeDigit (stepSpec d t N n p) 0 x = digitLo B d s n k i + (castOutcome hp x).1 :=
  outcomeDigit_spec_largeDigit hp x

theorem cantorDigitSeq_stepConstraint {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) {M N : ℕ} (hN : 1 ≤ N) {n : ℕ → ℕ}
    (h : IsValidSchedule d t n) (α : ∀ p : ℕ, StepOutcome d t B s M N n p)
    (idx : ℕ) (hidx : 1 ≤ idx) :
    stepConstraint d t B s M N n idx (cantorDigitSeq d t B s M N n α idx) := by
  rw [cantorDigitSeq, ite_eq_right_iff.mpr (by omega), stepConstraint_def]
  cases hcls : classifyIndex d t N n idx with
  | uBlock p pos =>
    dsimp only; obtain ⟨hpos, base, hp, -⟩ := classifyIndex_eq_uBlock_imp hd hN h hidx hcls
    rw [outcomeDigit_uBlock hp hpos (α p)]
    have hlt := ((castOutcome hp (α p)) ⟨pos, hpos⟩).2; omega
  | largeDigit k i =>
    dsimp only; obtain ⟨hk, -, -, -, hp⟩ := classifyIndex_eq_largeDigit_imp hd h hidx hcls
    rw [outcomeDigit_largeDigit hp (α (largeStepIdx d t N n k i))]
    have hlt := (castOutcome hp (α (largeStepIdx d t N n k i))).2
    have hle := digitLo_le_digitHi hB d hs0 hs1 (h.one_le hk) i; omega
  | pad2 => rfl

theorem cfDigit_cantorEmbed {d t : ℕ} {B s : ℝ} (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    {M N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    (α : ∀ p : ℕ, StepOutcome d t B s M N n p) {idx : ℕ} (hidx : 1 ≤ idx) :
    cfDigit (cantorEmbed d t B s M N n α) idx = cantorDigitSeq d t B s M N n α idx :=
  cfDigit_infEvalInt_zero (cantorDigitSeq_one_le hB hs0 hs1 h α) hidx

theorem cantorEmbed_mem_lowerCantorSet {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) {M N : ℕ} (hN : 1 ≤ N) {n : ℕ → ℕ}
    (h : IsValidSchedule d t n) (α : ∀ p : ℕ, StepOutcome d t B s M N n p) :
    cantorEmbed d t B s M N n α ∈ lowerCantorSet d t B s M N n := by
  rw [mem_lowerCantorSet_iff]
  have hpos := cantorDigitSeq_one_le hB hs0 hs1 h α
  exact ⟨⟨(infEvalInt_zero_pos hpos).le, infEvalInt_zero_lt_one hpos⟩, fun idx hidx ↦ by
    rw [cfDigit_cantorEmbed hB hs0 hs1 h α hidx]
    exact cantorDigitSeq_stepConstraint hd hB hs0 hs1 hN h α idx hidx⟩

private lemma cantorDigitSeq_congr_of_pi_range {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} {M N : ℕ}
    (hN : 1 ≤ N) {n : ℕ → ℕ} (h : IsValidSchedule d t n) {len : ℕ}
    {α β : ∀ p : ℕ, StepOutcome d t B s M N n p}
    (hpi : β ∈ Set.pi (Finset.range len : Set ℕ) fun p ↦ ({α p} : Set _)) :
    ∀ idx, 1 ≤ idx → idx ≤ len →
      cantorDigitSeq d t B s M N n β idx = cantorDigitSeq d t B s M N n α idx := by
  intro idx hidx1 hidx_le
  rw [cantorDigitSeq, ite_eq_right_iff.mpr (by omega), cantorDigitSeq,
    ite_eq_right_iff.mpr (by omega)]
  cases hcls : classifyIndex d t N n idx with
  | uBlock p pos =>
    obtain ⟨_, base, hp, rfl⟩ := classifyIndex_eq_uBlock_imp hd hN h hidx1 hcls
    have hm := add_one_le_stepMinIdx hd hN h p; rw [stepMinIdx_def, hp] at hm; simp only at hm
    have hbp := Set.mem_singleton_iff.mp
      (hpi p (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))))
    dsimp only; rw [hbp]
  | largeDigit k i =>
    obtain ⟨_, _, _, hidx_eq, hp⟩ := classifyIndex_eq_largeDigit_imp hd h hidx1 hcls
    have hm := add_one_le_stepMinIdx hd hN h (largeStepIdx d t N n k i)
    rw [stepMinIdx_def, hp] at hm; simp only at hm; rw [hidx_eq] at hidx_le
    have hbp := Set.mem_singleton_iff.mp
      (hpi (largeStepIdx d t N n k i) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))))
    dsimp only; rw [hbp]
  | pad2 => rfl

theorem continuous_cantorEmbed {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (M : ℕ) {N : ℕ} (hN : 1 ≤ N) {n : ℕ → ℕ} (h : IsValidSchedule d t n) :
    Continuous (cantorEmbed d t B s M N n) := by
  rw [continuous_iff_continuousAt]; intro α; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨len, hlen⟩ := exists_nat_one_div_lt hε; let m := len + 1
  refine Filter.mem_of_superset (set_pi_mem_nhds (Finset.finite_toSet (Finset.range m))
    fun p _ ↦ mem_nhds_discrete.mpr (Set.mem_singleton (α p))) fun β hβ ↦ ?_
  have hmemα := infEvalInt_zero_mem_closedCylinder (cantorDigitSeq_one_le hB hs0 hs1 h α) m
  have hmemβ :
      cantorEmbed d t B s M N n β ∈ closedCylinder (cantorDigitSeq d t B s M N n α) m := by
    rw [← closedCylinder_congr (cantorDigitSeq_congr_of_pi_range hd hN h hβ)]
    exact infEvalInt_zero_mem_closedCylinder (cantorDigitSeq_one_le hB hs0 hs1 h β) m
  have hdiam := (Metric.dist_le_diam_of_mem (isCompact_closedCylinder _ m).isBounded
    hmemβ hmemα).trans (diam_closedCylinder_le_one_div_sq
      fun j hj _ ↦ cantorDigitSeq_one_le hB hs0 hs1 h α j hj)
  have hm_le : (m : ℝ) ≤ cfDenSeq (cantorDigitSeq d t B s M N n α) m := by
    exact_mod_cast le_cfDenSeq fun j hj _ ↦ cantorDigitSeq_one_le hB hs0 hs1 h α j hj
  have hq1 : (1 : ℝ) ≤ cfDenSeq (cantorDigitSeq d t B s M N n α) m := by
    exact_mod_cast one_le_cfDenSeq fun j hj _ ↦ cantorDigitSeq_one_le hB hs0 hs1 h α j hj
  exact lt_of_le_of_lt (hdiam.trans (one_div_le_one_div_of_le
    (Nat.cast_pos.mpr (Nat.succ_pos len)) (by nlinarith)))
    (by simpa [m, Nat.cast_add, Nat.cast_one] using hlen)

theorem isProbabilityMeasure_cantorMeasure (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ)
    (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (h : IsValidSchedule d t n) :
    IsProbabilityMeasure (cantorMeasure d t B s M N n hB hs0 hs1 hM h) :=
  ⟨by rw [cantorMeasure,
    Measure.map_apply (continuous_cantorEmbed hd hB hs0 hs1 M hN h).measurable .univ,
    Set.preimage_univ, measure_univ]⟩

theorem cantorMeasure_lowerCantorSet_eq_one {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {n : ℕ → ℕ}
    (h : IsValidSchedule d t n) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h (lowerCantorSet d t B s M N n) = 1 := by
  have hcont := continuous_cantorEmbed hd hB hs0 hs1 M hN h
  have h1 : cantorMeasure d t B s M N n hB hs0 hs1 hM h
      (Set.range (cantorEmbed d t B s M N n)) = 1 := by
    rw [cantorMeasure, Measure.map_apply hcont.measurable
      (isCompact_range hcont).isClosed.measurableSet, Set.preimage_range, measure_univ]
  have huniv : cantorMeasure d t B s M N n hB hs0 hs1 hM h Set.univ = 1 := by
    rw [cantorMeasure, Measure.map_apply hcont.measurable .univ, Set.preimage_univ,
      measure_univ]
  exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq huniv)
    (h1 ▸ measure_mono (Set.range_subset_iff.mpr
      (cantorEmbed_mem_lowerCantorSet hd hB hs0 hs1 hN h)))

theorem cantorMeasure_lowerCantorSet_ne_zero {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {n : ℕ → ℕ}
    (h : IsValidSchedule d t n) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h (lowerCantorSet d t B s M N n) ≠ 0 := by
  rw [cantorMeasure_lowerCantorSet_eq_one hd hB hs0 hs1 hM hN h]; exact one_ne_zero

theorem injective_cantorEmbed {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (M : ℕ) {N : ℕ} (hN : 1 ≤ N) {n : ℕ → ℕ} (h : IsValidSchedule d t n) :
    Injective (cantorEmbed d t B s M N n) := by
  intro α β heq; funext p
  have hdig : ∀ idx, 1 ≤ idx →
      cantorDigitSeq d t B s M N n α idx = cantorDigitSeq d t B s M N n β idx :=
    fun idx hidx ↦ by
      rw [← cfDigit_cantorEmbed hB hs0 hs1 h α hidx,
        ← cfDigit_cantorEmbed hB hs0 hs1 h β hidx, heq]
  cases hp : stepSpec d t N n p with
  | uBlock base =>
    refine castOutcome_inj hp (funext fun pos ↦ Fin.ext ?_)
    have hd1 := hdig (base + pos.1 + 1) (by omega)
    rw [cantorDigitSeq, ite_eq_right_iff.mpr (by omega), cantorDigitSeq,
      ite_eq_right_iff.mpr (by omega), classifyIndex_uBlock_of_stepSpec hd hN h hp pos] at hd1
    dsimp only at hd1
    rw [outcomeDigit_uBlock hp pos.2 (α p), outcomeDigit_uBlock hp pos.2 (β p)] at hd1
    simp only [Fin.eta] at hd1; omega
  | largeDigit k i =>
    refine castOutcome_inj hp (Fin.ext ?_)
    have hp_eq := largeStepIdx_of_stepSpec_eq_largeDigit hd hN h hp
    obtain ⟨hk, hi1, hin⟩ := stepSpec_eq_largeDigit_imp h hp
    have hidx_pos := Nat.mul_pos hi1 (one_le_linearGap hd t (h.one_le hk))
    have hd1 := hdig _ hidx_pos
    rw [cantorDigitSeq, ite_eq_right_iff.mpr (by omega), cantorDigitSeq,
      ite_eq_right_iff.mpr (by omega), classifyIndex_largeDigit hd h hk hi1 hin] at hd1
    dsimp only at hd1
    rw [hp_eq, outcomeDigit_largeDigit hp (α p), outcomeDigit_largeDigit hp (β p)] at hd1
    omega

section MeasureProduct

variable {d t : ℕ} {B s : ℝ} {M N : ℕ} {n : ℕ → ℕ}

private lemma mul_rBlock_succ_pred {j r : ℕ} (hj : 2 ≤ j) :
    (j - 1) * (r + 1) = (j - 2) * (r + 1) + (r + 1) := by
  rw [show j - 1 = (j - 2) + 1 by omega, Nat.succ_mul]

private lemma stepSpec_midUBlock (h : IsValidSchedule d t n) {k j tIdx : ℕ} (hk : 1 ≤ k)
    (hj1 : 1 ≤ j) (hjn : j < n k) (ht : tIdx < rBlock d t N n k) :
    stepSpec d t N n (largeStepIdx d t N n k j + 1 + tIdx) =
      .uBlock (j * linearGap d t (n k) + tIdx * linearGap d t N) := by
  let p := largeStepIdx d t N n k j + 1 + tIdx
  have hp_hi : p < cumSteps d t N n (k + 1) := by
    rw [cumSteps_succ, stageSteps_eq_expanded d t N n hk h]
    change largeStepIdx d t N n k j + 1 + tIdx < _; rw [largeStepIdx_def]
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · have := Nat.mul_le_mul_right (rBlock d t N n k + 1) (by omega : 1 ≤ n k - 1)
      simp only [le_rfl, ↓reduceIte]; omega
    · have hmul :=
        Nat.mul_le_mul_right (rBlock d t N n k + 1) (by omega : j - 2 + 1 + 1 ≤ n k - 1)
      rw [Nat.succ_mul, Nat.succ_mul] at hmul; rw [ite_eq_right_iff.mpr (by omega)]; omega
  have hst :=
    (stageOfStep_eq_iff (N := N) (p := p) h hk).mpr
      ⟨by change cumSteps d t N n k ≤ largeStepIdx d t N n k j + 1 + tIdx
          rw [largeStepIdx_def]; omega, hp_hi⟩
  change stepSpec d t N n p = _; rw [stepSpec_def, hst]; dsimp only
  have hq_eq : p - cumSteps d t N n k =
      firstUCount d t N n k + 1 + (j - 1) * (rBlock d t N n k + 1) + tIdx := by
    change largeStepIdx d t N n k j + 1 + tIdx - cumSteps d t N n k = _
    rw [largeStepIdx_def]; rcases eq_or_lt_of_le hj1 with rfl | hj2
    · simp only [le_rfl, ↓reduceIte, add_zero]; omega
    · rw [ite_eq_right_iff.mpr (by omega)]
      have := mul_rBlock_succ_pred (r := rBlock d t N n k) hj2; omega
  set q := p - cumSteps d t N n k; set fu := firstUCount d t N n k
  set rk := rBlock d t N n k
  have hq3 : q < fu + 1 + (n k - 1) * (rk + 1) := by
    have hmul := Nat.mul_le_mul_right (rk + 1) (by omega : j - 1 + 1 ≤ n k - 1)
    rw [Nat.succ_mul] at hmul; omega
  rw [ite_eq_right (by omega : ¬(q < fu)), ite_eq_right (by omega : q ≠ fu), ite_eq_left hq3,
    show q - (fu + 1) = tIdx + (j - 1) * (rk + 1) by omega,
    Nat.add_mul_div_right _ _ (Nat.succ_pos rk), Nat.div_eq_of_lt (by omega), zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), ite_eq_left ht,
    show j - 1 + 1 = j by omega]

theorem cantorProdMeasure_singleton_eq_zero (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM2 : 2 ≤ M) (hN : 1 ≤ N) (h : IsValidSchedule d t n)
    (α : ∀ p : ℕ, StepOutcome d t B s M N n p) :
    cantorProdMeasure d t B s M N n hB hs0 hs1 (by omega : 1 ≤ M) h {α} = 0 := by
  have hfN := one_le_linearGap hd t hN; have hM1 : 1 ≤ M := by omega
  let v₀ : Fin (linearGap d t N) → Fin M := fun _ ↦ ⟨0, by omega⟩
  let v₁ : Fin (linearGap d t N) → Fin M := fun _ ↦ ⟨1, by omega⟩
  have hv_ne : v₀ ≠ v₁ := fun heq ↦ by
    have h0 := congrArg Fin.val (congrFun heq ⟨0, hfN⟩); dsimp [v₀, v₁] at h0; omega
  set uN := levelCritSum d t (Icc 1 M) B s N
  have huN_pos := levelCritSum_pos d t (B := B) (by linarith) s hM1 N
  have huN_lt := levelCritSum_lt_top d t B s M N
  set δ := min (uBlockWeight d t B s M N v₀) (uBlockWeight d t B s M N v₁)
  have hw_pos : ∀ w : Fin (linearGap d t N) → Fin M, 0 < uBlockWeight d t B s M N w :=
    fun w ↦ by
      rw [uBlockWeight, ENNReal.ofReal_pos]
      exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr
        (cfDenSeq_pos fun j _ _ ↦ one_le_wordSeq (fun _ ↦ Nat.succ_pos _) j)) _)
        (Real.rpow_pos_of_pos (by linarith) _)
  have hδ_pos := lt_min (hw_pos v₀) (hw_pos v₁)
  have hδ_top : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  have hstep_le : ∀ w : Fin (linearGap d t N) → Fin M,
      uBlockWeight d t B s M N w * uN⁻¹ ≤ (uN - δ) * uN⁻¹ := fun w ↦ by
    refine mul_le_mul_of_nonneg_right (ENNReal.le_sub_of_add_le_right hδ_top ?_) zero_le
    obtain ⟨v, hv_ne_w, hv_δ⟩ : ∃ v, v ≠ w ∧ δ ≤ uBlockWeight d t B s M N v :=
      if hw0 : v₀ = w then ⟨v₁, hw0 ▸ hv_ne.symm, min_le_right _ _⟩
      else ⟨v₀, hw0, min_le_left _ _⟩
    calc uBlockWeight d t B s M N w + δ
        ≤ uBlockWeight d t B s M N w + uBlockWeight d t B s M N v := add_le_add_right hv_δ _
      _ = ∑ x ∈ ({w, v} : Finset _), uBlockWeight d t B s M N x := by
          rw [Finset.sum_pair hv_ne_w.symm]
      _ ≤ ∑ x, uBlockWeight d t B s M N x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le
      _ = uN := sum_uBlockWeight_eq_levelCritSum d t B s M N
  set r : ℝ≥0∞ := (uN - δ) * uN⁻¹
  have hr_lt : r < 1 := calc
    r = uN⁻¹ * (uN - δ) := mul_comm _ _
    _ < uN⁻¹ * uN := ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr huN_lt.ne)
        (ENNReal.inv_lt_top.mpr huN_pos).ne
        (ENNReal.sub_lt_self huN_lt.ne huN_pos.ne' hδ_pos.ne')
    _ = 1 := ENNReal.inv_mul_cancel huN_pos.ne' huN_lt.ne
  let K := linearGap d t N + 2
  let p_step : ℕ → ℕ := fun m ↦ largeStepIdx d t N n (K + m) 1 + 1
  have hp_spec : ∀ m, stepSpec d t N n (p_step m) = .uBlock (linearGap d t (n (K + m))) :=
    fun m ↦ by
      have hk : 1 ≤ K + m := by dsimp [K]; omega
      have hnk : 2 ≤ n (K + m) := le_trans (by dsimp [K]; omega) (h.le_self hd (K + m))
      have := h.le_linearGap hd hk
      have hmid := stepSpec_midUBlock h hk le_rfl (by omega)
        (by rw [rBlock_def]; exact Nat.div_pos (by dsimp [K] at *; omega) hfN)
      rwa [one_mul, zero_mul, add_zero, add_zero] at hmid
  have hp_inj : Injective p_step := fun a b hab ↦ by
    have hmono : StrictMono fun m ↦ linearGap d t (n (K + m)) :=
      strictMono_nat_of_lt_succ fun m ↦ h.linearGap_strictMono hd (by dsimp [K]; omega)
    exact hmono.injective (StepSpec.uBlock.inj ((hp_spec a).symm.trans (hab ▸ hp_spec b)))
  have hle_pow : ∀ m : ℕ,
      cantorProdMeasure d t B s M N n hB hs0 hs1 hM1 h {α} ≤ r ^ m := fun m ↦ by
    let S := (Finset.range m).image p_step
    refine (measure_mono (Set.singleton_subset_iff.mpr fun _ _ ↦ rfl :
      {α} ⊆ Set.pi (S : Set ℕ) fun p ↦ ({α p} : Set _))).trans ?_
    rw [cantorProdMeasure, Measure.infinitePi_pi _ fun p _ ↦ MeasurableSet.singleton (α p)]
    refine (Finset.prod_le_pow_card S _ r fun p hpS ↦ ?_).trans_eq
      (by rw [Finset.card_image_of_injective _ hp_inj, Finset.card_range])
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hpS; have hsp := hp_spec k
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      ← castOutcome_symm_self hsp (α (p_step k)),
      stepPMF_apply_cast hB hs0 hs1 hM1 h hsp (fun _ _ h' ↦ by cases h')]
    exact hstep_le _
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt)
    (Eventually.of_forall hle_pow))

theorem cantorMeasure_singleton_eq_zero (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM2 : 2 ≤ M) (hN : 1 ≤ N) (h : IsValidSchedule d t n) (x : ℝ) :
    cantorMeasure d t B s M N n hB hs0 hs1 (by omega : 1 ≤ M) h {x} = 0 := by
  rw [cantorMeasure, Measure.map_apply (continuous_cantorEmbed hd hB hs0 hs1 M hN h).measurable
    (MeasurableSet.singleton x)]
  by_cases hx : ∃ α, cantorEmbed d t B s M N n α = x
  · obtain ⟨α, rfl⟩ := hx
    have hpre : cantorEmbed d t B s M N n ⁻¹' {cantorEmbed d t B s M N n α} = {α} := by
      ext β; simp [(injective_cantorEmbed hd hB hs0 hs1 M hN h).eq_iff]
    rw [hpre, cantorProdMeasure_singleton_eq_zero hd hB hs0 hs1 hM2 hN h α]
  · rw [show cantorEmbed d t B s M N n ⁻¹' {x} = ∅ from Set.eq_empty_of_forall_notMem
      fun β hβ ↦ hx ⟨β, hβ⟩, measure_empty]

end MeasureProduct

/-! ### Measure Product Formulas on Fundamental Intervals (`§4.2`) -/

/-- Per-step probability weight `w_p(a)` in the product measure `μ` (`§4.2`). -/
noncomputable def cantorStepWeight (d t : ℕ) (B s : ℝ) (M N : ℕ) (hM : 1 ≤ M)
    (n : ℕ → ℕ) (p : ℕ) (a : ℕ → ℕ) : ℝ≥0∞ :=
  match stepSpec d t N n p with
  | .uBlock base =>
    uBlockWeight d t B s M N (fun i ↦ ⟨(a (base + i.1 + 1) - 1) % M, Nat.mod_lt _ hM⟩) *
      (levelCritSum d t (Icc 1 M) B s N)⁻¹
  | .largeDigit k i => ((digitHi B d s n k i + 1 - digitLo B d s n k i : ℕ) : ℝ≥0∞)⁻¹

/-- Number of completed random steps `p` whose index block finishes by order `len`. -/
noncomputable def completedSteps (d t N : ℕ) (n : ℕ → ℕ) (len : ℕ) : ℕ :=
  ((Finset.range len).filter fun p ↦ stepMaxIdx d t N n p ≤ len).card

/-- Order `len` does not split any active step (`stepMinIdx p ≤ len → stepMaxIdx p ≤ len`). -/
def IsStepAligned (d t N : ℕ) (n : ℕ → ℕ) (len : ℕ) : Prop :=
  ∀ p, stepMinIdx d t N n p ≤ len → stepMaxIdx d t N n p ≤ len

section ProductFormulas

variable {d t : ℕ} {B s : ℝ} {M N : ℕ} {n : ℕ → ℕ}

private lemma nat_eq_of_forall_lt_iff {a b : ℕ} (h : ∀ q, q < a ↔ q < b) : a = b :=
  le_antisymm
    (Nat.le_of_not_lt fun hlt ↦ Nat.lt_irrefl b ((h b).mp hlt))
    (Nat.le_of_not_lt fun hlt ↦ Nat.lt_irrefl a ((h a).mpr hlt))

theorem cantorStepWeight_uBlock (hM : 1 ≤ M) {p base : ℕ}
    (hp : stepSpec d t N n p = .uBlock base) (a : ℕ → ℕ) :
    cantorStepWeight d t B s M N hM n p a =
      uBlockWeight d t B s M N (fun i ↦ ⟨(a (base + i.1 + 1) - 1) % M, Nat.mod_lt _ hM⟩) *
        (levelCritSum d t (Icc 1 M) B s N)⁻¹ := by simp [cantorStepWeight, hp]

theorem cantorStepWeight_largeDigit (hM : 1 ≤ M) {p k i : ℕ}
    (hp : stepSpec d t N n p = .largeDigit k i) (a : ℕ → ℕ) :
    cantorStepWeight d t B s M N hM n p a =
      ((digitHi B d s n k i + 1 - digitLo B d s n k i : ℕ) : ℝ≥0∞)⁻¹ := by
  simp [cantorStepWeight, hp]

theorem cantorStepWeight_largeDigit_le (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) {p k i : ℕ} (hnk : 1 ≤ n k)
    (hp : stepSpec d t N n p = .largeDigit k i) (a : ℕ → ℕ) :
    cantorStepWeight d t B s M N hM n p a ≤
      ENNReal.ofReal (2 * optA B d (n k) s i ^ (-(n k : ℝ))) := by
  rw [cantorStepWeight_largeDigit hM hp]
  have hApos := lt_of_lt_of_le zero_lt_one (one_le_optA hB d hnk hs0 hs1 i)
  set X : ℝ := optA B d (n k) s i ^ (n k); have hXpos : 0 < X := pow_pos hApos _
  have hLU := digitLo_le_digitHi hB d hs0 hs1 hnk i
  have hge : X / 2 ≤ ((digitHi B d s n k i + 1 - digitLo B d s n k i : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    exact digitHi_add_one_sub_digitLo_ge hB d hs0 hs1 hnk i
  have hof :
      ENNReal.ofReal (X / 2) ≤
        ((digitHi B d s n k i + 1 - digitLo B d s n k i : ℕ) : ℝ≥0∞) :=
    by simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hge
  refine (ENNReal.inv_le_inv.mpr hof).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos (by positivity)]; refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [show X = optA B d (n k) s i ^ (n k : ℝ) by dsimp [X]; rw [Real.rpow_natCast],
    Real.rpow_neg hApos.le]; field_simp [ne_of_gt (Real.rpow_pos_of_pos hApos _)]

theorem mem_range_completedSteps_iff (hd : 1 ≤ d) (hN : 1 ≤ N) (h : IsValidSchedule d t n)
    (len p : ℕ) : p < completedSteps d t N n len ↔ stepMaxIdx d t N n p ≤ len := by
  rw [completedSteps]
  let S := (Finset.range len).filter fun q ↦ stepMaxIdx d t N n q ≤ len
  change p < S.card ↔ stepMaxIdx d t N n p ≤ len
  have hmemS : ∀ q, q ∈ S ↔ stepMaxIdx d t N n q ≤ len := fun q ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]; intro hmax
    have := (add_one_le_stepMinIdx hd hN h q).trans (stepMinIdx_le_stepMaxIdx hd hN n q)
    omega
  have hmono := (stepMaxIdx_strictMono hd hN h).monotone; constructor
  · intro hp; by_contra hnot
    have hsub : S ⊆ Finset.range p := fun q hq ↦ Finset.mem_range.mpr (by
      by_contra hqp; exact hnot ((hmono (Nat.not_lt.mp hqp)).trans ((hmemS q).mp hq)))
    have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
  · intro hmax
    have hsub : Finset.range (p + 1) ⊆ S := fun q hq ↦
      (hmemS q).mpr ((hmono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))).trans hmax)
    have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega

theorem cantorEmbed_mem_fundInterval_iff (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hN : 1 ≤ N) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len)
    {a : ℕ → ℕ} (ha : admissiblePrefix d t B s M N n len a)
    (α : ∀ p : ℕ, StepOutcome d t B s M N n p) :
    cantorEmbed d t B s M N n α ∈ fundInterval d t B s M N n len a ↔
      ∀ j, 1 ≤ j → j ≤ len → cantorDigitSeq d t B s M N n α j = a j := by
  have hpos := cantorDigitSeq_one_le hB hs0 hs1 h α
  have hx01 : cantorEmbed d t B s M N n α ∈ Ico (0 : ℝ) 1 :=
    ⟨(infEvalInt_zero_pos hpos).le, infEvalInt_zero_lt_one hpos⟩
  have hirr := irrational_infEvalInt 0 hpos; constructor
  · intro hmem j hj1 hjl
    rw [← cfDigit_cantorEmbed hB hs0 hs1 h α hj1]
    exact (mem_closedCylinder_iff_of_irrational hx01 hirr
      (admissiblePrefix_one_le hd hB hs0 hs1 h ha)).mp (fundInterval_subset_closedCylinder
      hd hB hs0 hs1 M N h hlen (admissiblePrefix_one_le hd hB hs0 hs1 h ha) hmem) j hj1 hjl
  · intro hdig; rw [fundInterval_of_pos hlen]
    refine mem_iUnion₂.mpr ⟨cantorDigitSeq d t B s M N n α (len + 1),
      cantorDigitSeq_stepConstraint hd hB hs0 hs1 hN h α (len + 1) (by omega), ?_⟩
    rw [mem_closedCylinder_iff_of_irrational hx01 hirr (fun j hj1 hjl ↦ by
      by_cases hj : j = len + 1
      · subst hj; simpa using hpos (len + 1) (by omega)
      · rw [Function.update_of_ne hj]
        exact admissiblePrefix_one_le hd hB hs0 hs1 h ha j hj1 (by omega))]
    intro j hj1 hjl; rw [cfDigit_cantorEmbed hB hs0 hs1 h α hj1]; by_cases hj : j = len + 1
    · subst hj; simp
    · rw [Function.update_of_ne (by omega : j ≠ len + 1)]; exact hdig j hj1 (by omega)

private noncomputable def specOutcomeOfSeq (hM : 1 ≤ M) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (h : IsValidSchedule d t n) (a : ℕ → ℕ) (sp : StepSpec)
    (hsp : ∀ k i, sp = .largeDigit k i → 1 ≤ k) :
    SpecOutcome d t B s M N n sp :=
  match sp with
  | .uBlock base => fun i ↦ ⟨(a (base + i.1 + 1) - 1) % M, Nat.mod_lt _ hM⟩
  | .largeDigit k i => ⟨(a (i * linearGap d t (n k)) - digitLo B d s n k i) %
      (digitHi B d s n k i + 1 - digitLo B d s n k i), Nat.mod_lt _ (by
        have := digitLo_le_digitHi hB d hs0 hs1 (h.one_le (hsp k i rfl)) i; omega)⟩

private noncomputable def stepOutcomeOfSeq (hM : 1 ≤ M) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (h : IsValidSchedule d t n) (a : ℕ → ℕ) (p : ℕ) :
    StepOutcome d t B s M N n p :=
  specOutcomeOfSeq hM hB hs0 hs1 h a (stepSpec d t N n p)
    fun _ _ hp ↦ (stepSpec_eq_largeDigit_imp h hp).1

private lemma castOutcome_specOutcomeOfSeq_uBlock (N : ℕ) (hM : 1 ≤ M) (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) (h : IsValidSchedule d t n) (a : ℕ → ℕ) {sp : StepSpec}
    {base : ℕ} (hsp : ∀ k i, sp = .largeDigit k i → 1 ≤ k) (hp : sp = .uBlock base) :
    castOutcome hp (specOutcomeOfSeq (N := N) hM hB hs0 hs1 h a sp hsp) =
      fun i ↦ ⟨(a (base + i.1 + 1) - 1) % M, Nat.mod_lt _ hM⟩ := by subst hp; rfl

private lemma castOutcome_stepOutcomeOfSeq_uBlock (hM : 1 ≤ M) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (h : IsValidSchedule d t n) (a : ℕ → ℕ) {p base : ℕ}
    (hp : stepSpec d t N n p = .uBlock base) :
    castOutcome hp (stepOutcomeOfSeq hM hB hs0 hs1 h a p) =
      fun i ↦ ⟨(a (base + i.1 + 1) - 1) % M, Nat.mod_lt _ hM⟩ :=
  castOutcome_specOutcomeOfSeq_uBlock N hM hB hs0 hs1 h a _ hp

private lemma castOutcome_specOutcomeOfSeq_largeDigit (N : ℕ) (hM : 1 ≤ M) (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) (h : IsValidSchedule d t n) (a : ℕ → ℕ) {sp : StepSpec}
    {k i : ℕ} (hsp : ∀ k' i', sp = .largeDigit k' i' → 1 ≤ k') (hp : sp = .largeDigit k i) :
    (castOutcome hp (specOutcomeOfSeq (N := N) hM hB hs0 hs1 h a sp hsp)).1 =
      (a (i * linearGap d t (n k)) - digitLo B d s n k i) %
        (digitHi B d s n k i + 1 - digitLo B d s n k i) := by subst hp; rfl

private lemma castOutcome_stepOutcomeOfSeq_largeDigit (hM : 1 ≤ M) (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) (h : IsValidSchedule d t n) (a : ℕ → ℕ) {p k i : ℕ}
    (hp : stepSpec d t N n p = .largeDigit k i) :
    (castOutcome hp (stepOutcomeOfSeq hM hB hs0 hs1 h a p)).1 =
      (a (i * linearGap d t (n k)) - digitLo B d s n k i) %
        (digitHi B d s n k i + 1 - digitLo B d s n k i) :=
  castOutcome_specOutcomeOfSeq_largeDigit N hM hB hs0 hs1 h a _ hp

private lemma stepPMF_stepOutcomeOfSeq (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) (h : IsValidSchedule d t n) (a : ℕ → ℕ) (p : ℕ) :
    (stepPMF d t B s M N n hB hs0 hs1 hM h p) (stepOutcomeOfSeq hM hB hs0 hs1 h a p) =
      cantorStepWeight d t B s M N hM n p a := by
  cases hp : stepSpec d t N n p with
  | uBlock base =>
    rw [← castOutcome_symm_self hp (stepOutcomeOfSeq hM hB hs0 hs1 h a p),
      stepPMF_apply_cast hB hs0 hs1 hM h hp (fun _ _ h' ↦ by cases h'),
      cantorStepWeight_uBlock hM hp, castOutcome_stepOutcomeOfSeq_uBlock hM hB hs0 hs1 h a hp]
    rfl
  | largeDigit k i =>
    rw [← castOutcome_symm_self hp (stepOutcomeOfSeq hM hB hs0 hs1 h a p),
      stepPMF_apply_cast hB hs0 hs1 hM h hp
        (fun _ _ h' ↦ by cases h'; exact (stepSpec_eq_largeDigit_imp h hp).1),
      cantorStepWeight_largeDigit hM hp]
    rfl

private lemma preimage_fundInterval_subset_pi (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM : 1 ≤ M) (hN : 1 ≤ N) (h : IsValidSchedule d t n) {len : ℕ}
    (hlen : 1 ≤ len) {a : ℕ → ℕ} (ha : admissiblePrefix d t B s M N n len a) :
    cantorEmbed d t B s M N n ⁻¹' fundInterval d t B s M N n len a ⊆
      Set.pi (Finset.range (completedSteps d t N n len) : Set ℕ)
        fun p ↦ ({stepOutcomeOfSeq hM hB hs0 hs1 h a p} : Set _) := by
  intro α hmem p hp
  have hp_max := (mem_range_completedSteps_iff hd hN h len p).mp
    (Finset.mem_range.mp (Finset.mem_coe.mp hp))
  have hdig := (cantorEmbed_mem_fundInterval_iff hd hB hs0 hs1 hN h hlen ha α).mp hmem
  have ha' := (admissiblePrefix_iff d t B s M N n len a).mp ha
  rw [Set.mem_singleton_iff]; cases hsp : stepSpec d t N n p with
  | uBlock base =>
    rw [stepMaxIdx_def, hsp] at hp_max; simp only at hp_max
    refine castOutcome_inj hsp (funext fun pos ↦ Fin.ext ?_)
    have hpos_lt := pos.2
    have hout_lt := (castOutcome hsp (α p) pos).2
    have hd1 := hdig (base + pos.1 + 1) (by omega) (by omega)
    have hcon := ha' (base + pos.1 + 1) (by omega) (by omega)
    rw [cantorDigitSeq, ite_eq_right_iff.mpr (by omega),
      classifyIndex_uBlock_of_stepSpec hd hN h hsp pos] at hd1
    dsimp only at hd1; rw [outcomeDigit_uBlock hsp pos.2 (α p)] at hd1
    simp only [Fin.eta] at hd1
    rw [stepConstraint_def, classifyIndex_uBlock_of_stepSpec hd hN h hsp pos] at hcon
    simp only at hcon
    have hcast := congrArg (fun f ↦ (f pos).1)
      (castOutcome_stepOutcomeOfSeq_uBlock hM hB hs0 hs1 h a hsp)
    dsimp only at hcast; rw [hcast, Nat.mod_eq_of_lt (by omega)]; omega
  | largeDigit k i =>
    rw [stepMaxIdx_def, hsp] at hp_max; simp only at hp_max
    obtain ⟨hk, hi1, hin⟩ := stepSpec_eq_largeDigit_imp h hsp
    have hidx1 := Nat.mul_pos hi1 (one_le_linearGap hd t (h.one_le hk))
    have hd1 := hdig (i * linearGap d t (n k)) hidx1 hp_max
    have hcon := ha' (i * linearGap d t (n k)) hidx1 hp_max
    rw [cantorDigitSeq, ite_eq_right_iff.mpr (by omega),
      classifyIndex_largeDigit hd h hk hi1 hin] at hd1
    dsimp only at hd1
    rw [largeStepIdx_of_stepSpec_eq_largeDigit hd hN h hsp, outcomeDigit_largeDigit hsp (α p)]
      at hd1
    rw [stepConstraint_def, classifyIndex_largeDigit hd h hk hi1 hin] at hcon
    simp only at hcon
    refine castOutcome_inj hsp (Fin.ext ?_)
    have hout_lt := (castOutcome hsp (α p)).2
    rw [castOutcome_stepOutcomeOfSeq_largeDigit hM hB hs0 hs1 h a hsp,
      Nat.mod_eq_of_lt (by omega)]; omega

theorem cantorMeasure_fundInterval_le (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len)
    {a : ℕ → ℕ} (ha : admissiblePrefix d t B s M N n len a) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h (fundInterval d t B s M N n len a) ≤
      ∏ p ∈ Finset.range (completedSteps d t N n len),
        cantorStepWeight d t B s M N hM n p a := by
  rw [cantorMeasure, Measure.map_apply (continuous_cantorEmbed hd hB hs0 hs1 M hN h).measurable
    (measurableSet_fundInterval d t B s M N n len a)]
  refine (measure_mono (preimage_fundInterval_subset_pi hd hB hs0 hs1 hM hN h hlen ha)).trans ?_
  rw [cantorProdMeasure, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.singleton _]
  exact Finset.prod_le_prod fun p _ ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      stepPMF_stepOutcomeOfSeq hB hs0 hs1 hM h a p]

theorem cantorMeasure_fundInterval_eq (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (h : IsValidSchedule d t n) {len : ℕ} (hlen : 1 ≤ len)
    (halign : IsStepAligned d t N n len) {a : ℕ → ℕ}
    (ha : admissiblePrefix d t B s M N n len a) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h (fundInterval d t B s M N n len a) =
      ∏ p ∈ Finset.range (completedSteps d t N n len),
        cantorStepWeight d t B s M N hM n p a := by
  rw [cantorMeasure, Measure.map_apply (continuous_cantorEmbed hd hB hs0 hs1 M hN h).measurable
    (measurableSet_fundInterval d t B s M N n len a)]
  have ha' := (admissiblePrefix_iff d t B s M N n len a).mp ha
  have heq : cantorEmbed d t B s M N n ⁻¹' fundInterval d t B s M N n len a =
      Set.pi (Finset.range (completedSteps d t N n len) : Set ℕ)
        fun p ↦ ({stepOutcomeOfSeq hM hB hs0 hs1 h a p} : Set _) := by
    refine Subset.antisymm (preimage_fundInterval_subset_pi hd hB hs0 hs1 hM hN h hlen ha) ?_
    intro α hpi; rw [Set.mem_preimage,
      cantorEmbed_mem_fundInterval_iff hd hB hs0 hs1 hN h hlen ha α]
    intro idx hidx1 hidx_le; rw [cantorDigitSeq, ite_eq_right_iff.mpr (by omega)]
    have hcon := ha' idx hidx1 hidx_le; rw [stepConstraint_def] at hcon
    cases hcls : classifyIndex d t N n idx with
    | uBlock p pos =>
      rw [hcls] at hcon
      obtain ⟨hpos, base, hsp, rfl⟩ := classifyIndex_eq_uBlock_imp hd hN h hidx1 hcls
      have hp_lt := (mem_range_completedSteps_iff hd hN h len p).mpr
        (halign p (by rw [stepMinIdx_def, hsp]; simp only; omega))
      have hαp := Set.mem_singleton_iff.mp
        (hpi p (Finset.mem_coe.mpr (Finset.mem_range.mpr hp_lt)))
      dsimp only; rw [hαp, outcomeDigit_uBlock hsp hpos]
      have hcast := congrArg (fun f ↦ (f ⟨pos, hpos⟩).1)
        (castOutcome_stepOutcomeOfSeq_uBlock hM hB hs0 hs1 h a hsp)
      dsimp only at hcast; rw [hcast, Nat.mod_eq_of_lt (by omega)]; omega
    | largeDigit k i =>
      rw [hcls] at hcon
      obtain ⟨hk, hi1, hin, hidx_eq, hsp⟩ := classifyIndex_eq_largeDigit_imp hd h hidx1 hcls
      let p := largeStepIdx d t N n k i
      have hp_lt := (mem_range_completedSteps_iff hd hN h len p).mpr
        (halign p (by rw [stepMinIdx_def, hsp]; simp only; rw [← hidx_eq]; exact hidx_le))
      have hαp := Set.mem_singleton_iff.mp
        (hpi p (Finset.mem_coe.mpr (Finset.mem_range.mpr hp_lt)))
      dsimp only; change outcomeDigit (stepSpec d t N n p) 0 (α p) = a idx
      rw [hαp, outcomeDigit_largeDigit hsp,
        castOutcome_stepOutcomeOfSeq_largeDigit hM hB hs0 hs1 h a hsp,
        ← hidx_eq, Nat.mod_eq_of_lt (by omega)]; omega
    | pad2 => rw [hcls] at hcon; exact hcon.symm
  rw [heq, cantorProdMeasure, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.singleton _]
  exact Finset.prod_congr rfl fun p _ ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      stepPMF_stepOutcomeOfSeq hB hs0 hs1 hM h a p]

/-- Exact product measure formula whenever `len = stepMaxIdx p*` is a completed step boundary. -/
theorem cantorMeasure_fundInterval_stepMaxIdx (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM : 1 ≤ M) (hN : 1 ≤ N) (h : IsValidSchedule d t n) (pStar : ℕ)
    {a : ℕ → ℕ} (ha : admissiblePrefix d t B s M N n (stepMaxIdx d t N n pStar) a) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h
        (fundInterval d t B s M N n (stepMaxIdx d t N n pStar) a) =
      ∏ p ∈ Finset.range (pStar + 1), cantorStepWeight d t B s M N hM n p a := by
  have hlen := (Nat.succ_le_succ (Nat.zero_le pStar)).trans
    ((add_one_le_stepMinIdx hd hN h pStar).trans (stepMinIdx_le_stepMaxIdx hd hN n pStar))
  have halign : IsStepAligned d t N n (stepMaxIdx d t N n pStar) := fun p hp_min ↦
    if hle : p ≤ pStar then (stepMaxIdx_strictMono hd hN h).monotone hle
    else (Nat.not_lt_of_ge hp_min (stepMaxIdx_lt_stepMinIdx hd hN h (by omega))).elim
  have hcomp : completedSteps d t N n (stepMaxIdx d t N n pStar) = pStar + 1 :=
    nat_eq_of_forall_lt_iff fun q ↦ by
      rw [mem_range_completedSteps_iff hd hN h, (stepMaxIdx_strictMono hd hN h).le_iff_le,
        Nat.lt_succ_iff]
  rw [cantorMeasure_fundInterval_eq hd hB hs0 hs1 hM hN h hlen halign ha, hcomp]

theorem largeStepIdx_end_succ_eq_cumSteps (h : IsValidSchedule d t n) {k : ℕ} (hk : 1 ≤ k) :
    largeStepIdx d t N n k (n k) + vBlock d t N n k + 1 = cumSteps d t N n (k + 1) := by
  rw [cumSteps_succ, stageSteps_eq_expanded d t N n hk h, largeStepIdx_def]
  rcases eq_or_lt_of_le (h.one_le hk) with hnk1 | hnk2
  · simp only [← hnk1, le_rfl, ↓reduceIte, add_zero]; omega
  · rw [ite_eq_right_iff.mpr (by omega)]
    have := mul_rBlock_succ_pred (r := rBlock d t N n k) hnk2; omega

/-- Exact mass at `len = i * f(N)` (`1 ≤ i ≤ r_1`) in stage `1` (`§4.2`). -/
theorem cantorMeasure_fundInterval_mul_linearGap_N (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM : 1 ≤ M) (hN : 1 ≤ N) (h : IsValidSchedule d t n) {i : ℕ} (hi1 : 1 ≤ i)
    (hir : i ≤ rBlock d t N n 1) {a : ℕ → ℕ}
    (ha : admissiblePrefix d t B s M N n (i * linearGap d t N) a) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h
        (fundInterval d t B s M N n (i * linearGap d t N) a) =
      ∏ p ∈ Finset.range i, cantorStepWeight d t B s M N hM n p a := by
  have hp_hi : i - 1 < cumSteps d t N n 2 := by
    rw [cumSteps_succ, cumSteps_one, zero_add, stageSteps_eq_expanded d t N n le_rfl h,
      firstUCount_def]
    simp only [↓reduceIte]; omega
  have hst := (stageOfStep_eq_iff h le_rfl).mpr
    ⟨by rw [cumSteps_one]; exact Nat.zero_le _, hp_hi⟩
  have hmax : stepMaxIdx d t N n (i - 1) = i * linearGap d t N := by
    rw [stepMaxIdx_def, stepSpec_def, hst]; dsimp only
    rw [cumSteps_one, Nat.sub_zero, firstUCount_def]
    simp only [↓reduceIte, ite_eq_left (by omega : i - 1 < rBlock d t N n 1)]
    calc (i - 1) * linearGap d t N + linearGap d t N
        = (i - 1 + 1) * linearGap d t N := by ring
      _ = i * linearGap d t N := by rw [Nat.sub_add_cancel hi1]
  have heq := cantorMeasure_fundInterval_stepMaxIdx hd hB hs0 hs1 hM hN h (i - 1) (hmax ▸ ha)
  rw [hmax, show i - 1 + 1 = i by omega] at heq; exact heq

/-- Exact mass at `len = j * f(n_k) - 1` (`1 ≤ k`, `1 ≤ j ≤ n_k`) (`§4.2`). -/
theorem cantorMeasure_fundInterval_mul_linearGap_sub_one (hd : 1 ≤ d) (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) (hM : 1 ≤ M) (hN : 1 ≤ N) (h : IsValidSchedule d t n)
    {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjn : j ≤ n k)
    (hlen : 1 ≤ j * linearGap d t (n k) - 1) {a : ℕ → ℕ}
    (ha : admissiblePrefix d t B s M N n (j * linearGap d t (n k) - 1) a) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h
        (fundInterval d t B s M N n (j * linearGap d t (n k) - 1) a) =
      ∏ p ∈ Finset.range (largeStepIdx d t N n k j), cantorStepWeight d t B s M N hM n p a := by
  let p₀ := largeStepIdx d t N n k j
  have hmin0 : stepMinIdx d t N n p₀ = j * linearGap d t (n k) := by
    rw [stepMinIdx_def, stepSpec_largeStepIdx h hk hj1 hjn]
  have halign : IsStepAligned d t N n (j * linearGap d t (n k) - 1) := fun p hp_min ↦ by
    by_cases hlt : p < p₀
    · have := stepMaxIdx_lt_stepMinIdx hd hN h hlt; omega
    · exfalso; have := (stepMinIdx_strictMono hd hN h).monotone (Nat.not_lt.mp hlt); omega
  have hcomp : completedSteps d t N n (j * linearGap d t (n k) - 1) = p₀ :=
    nat_eq_of_forall_lt_iff fun p ↦ by
      rw [mem_range_completedSteps_iff hd hN h]; constructor
      · intro hmax; by_contra hge
        have := ((stepMinIdx_strictMono hd hN h).monotone (Nat.not_lt.mp hge)).trans
          (stepMinIdx_le_stepMaxIdx hd hN n p); omega
      · intro hlt; have := stepMaxIdx_lt_stepMinIdx hd hN h hlt; omega
  rw [cantorMeasure_fundInterval_eq hd hB hs0 hs1 hM hN h hlen halign ha, hcomp]

/-- Exact mass at `len = j * f(n_k)` (`1 ≤ k`, `1 ≤ j ≤ n_k`) (`§4.2`). -/
theorem cantorMeasure_fundInterval_mul_linearGap (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM : 1 ≤ M) (hN : 1 ≤ N) (h : IsValidSchedule d t n) {k j : ℕ} (hk : 1 ≤ k)
    (hj1 : 1 ≤ j) (hjn : j ≤ n k) {a : ℕ → ℕ}
    (ha : admissiblePrefix d t B s M N n (j * linearGap d t (n k)) a) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h
        (fundInterval d t B s M N n (j * linearGap d t (n k)) a) =
      ∏ p ∈ Finset.range (largeStepIdx d t N n k j + 1),
        cantorStepWeight d t B s M N hM n p a := by
  have hmax : stepMaxIdx d t N n (largeStepIdx d t N n k j) = j * linearGap d t (n k) := by
    rw [stepMaxIdx_def, stepSpec_largeStepIdx h hk hj1 hjn]
  have heq := cantorMeasure_fundInterval_stepMaxIdx hd hB hs0 hs1 hM hN h
    (largeStepIdx d t N n k j) (hmax ▸ ha)
  rwa [hmax] at heq

private lemma stepMaxIdx_largeStepIdx_end_add (h : IsValidSchedule d t n) {k i : ℕ}
    (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hiv : i ≤ vBlock d t N n k) :
    stepMaxIdx d t N n (largeStepIdx d t N n k (n k) + i) =
      n k * linearGap d t (n k) + i * linearGap d t N := by
  have hcum := largeStepIdx_end_succ_eq_cumSteps (N := N) h hk
  let p := largeStepIdx d t N n k (n k) + i
  have hst := (stageOfStep_eq_iff (N := N) (p := p) h hk).mpr
    ⟨by change cumSteps d t N n k ≤ largeStepIdx d t N n k (n k) + i; rw [largeStepIdx_def]; omega,
      by omega⟩
  change stepMaxIdx d t N n p = _; rw [stepMaxIdx_def, stepSpec_def, hst]; dsimp only
  have hq_eq : p - cumSteps d t N n k =
      firstUCount d t N n k + 1 + (n k - 1) * (rBlock d t N n k + 1) + (i - 1) := by
    change largeStepIdx d t N n k (n k) + i - cumSteps d t N n k = _
    rw [largeStepIdx_def]; rcases eq_or_lt_of_le (h.one_le hk) with hnk1 | hnk2
    · simp only [← hnk1, le_rfl, ↓reduceIte, add_zero]; omega
    · rw [ite_eq_right_iff.mpr (by omega)]
      have := mul_rBlock_succ_pred (r := rBlock d t N n k) hnk2; omega
  set q := p - cumSteps d t N n k; set fu := firstUCount d t N n k
  set rk := rBlock d t N n k
  rw [ite_eq_right (by omega : ¬(q < fu)), ite_eq_right (by omega : q ≠ fu),
    ite_eq_right (by omega : ¬(q < fu + 1 + (n k - 1) * (rk + 1)))]
  dsimp only
  have hi_mul : (i - 1) * linearGap d t N + linearGap d t N = i * linearGap d t N := by
    calc (i - 1) * linearGap d t N + linearGap d t N
        = (i - 1 + 1) * linearGap d t N := by ring
      _ = i * linearGap d t N := by rw [Nat.sub_add_cancel hi1]
  rw [show q - (fu + 1 + (n k - 1) * (rk + 1)) = i - 1 by omega, add_assoc, hi_mul]

/-- Exact mass at `len = j * f(n_k) + i * f(N)` (`1 ≤ k`, `1 ≤ j ≤ n_k`, `1 ≤ i ≤ r_k / v_k`). -/
theorem cantorMeasure_fundInterval_mul_linearGap_add_uBlock (hd : 1 ≤ d) (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) (hM : 1 ≤ M) (hN : 1 ≤ N) (h : IsValidSchedule d t n)
    {k j i : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjn : j ≤ n k) (hi1 : 1 ≤ i)
    (hi_ub : i ≤ if j < n k then rBlock d t N n k else vBlock d t N n k) {a : ℕ → ℕ}
    (ha : admissiblePrefix d t B s M N n (j * linearGap d t (n k) + i * linearGap d t N) a) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h
        (fundInterval d t B s M N n (j * linearGap d t (n k) + i * linearGap d t N) a) =
      ∏ p ∈ Finset.range (largeStepIdx d t N n k j + i + 1),
        cantorStepWeight d t B s M N hM n p a := by
  have hmax : stepMaxIdx d t N n (largeStepIdx d t N n k j + i) =
      j * linearGap d t (n k) + i * linearGap d t N := by
    rcases lt_or_eq_of_le hjn with hj_lt | rfl
    · rw [ite_eq_left hj_lt] at hi_ub
      have hsp := stepSpec_midUBlock h hk hj1 hj_lt (by omega : i - 1 < rBlock d t N n k)
      rw [show largeStepIdx d t N n k j + 1 + (i - 1) = largeStepIdx d t N n k j + i by omega]
        at hsp
      rw [stepMaxIdx_def, hsp]; dsimp only
      have hi_mul : (i - 1) * linearGap d t N + linearGap d t N = i * linearGap d t N := by
        calc (i - 1) * linearGap d t N + linearGap d t N
            = (i - 1 + 1) * linearGap d t N := by ring
          _ = i * linearGap d t N := by rw [Nat.sub_add_cancel hi1]
      rw [add_assoc, hi_mul]
    · rw [ite_eq_right (lt_irrefl _)] at hi_ub
      exact stepMaxIdx_largeStepIdx_end_add h hk hi1 hi_ub
  have heq := cantorMeasure_fundInterval_stepMaxIdx hd hB hs0 hs1 hM hN h
    (largeStepIdx d t N n k j + i) (hmax ▸ ha)
  rwa [hmax] at heq

/-- Exact mass at `len = mEnd d t N n k` (`1 ≤ k`) (`§4.2`). -/
theorem cantorMeasure_fundInterval_mEnd (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM : 1 ≤ M) (hN : 1 ≤ N) (h : IsValidSchedule d t n) {k : ℕ} (hk : 1 ≤ k)
    {a : ℕ → ℕ} (ha : admissiblePrefix d t B s M N n (mEnd d t N n k) a) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h
        (fundInterval d t B s M N n (mEnd d t N n k) a) =
      ∏ p ∈ Finset.range (largeStepIdx d t N n k (n k) + vBlock d t N n k + 1),
        cantorStepWeight d t B s M N hM n p a := by
  rcases Nat.eq_zero_or_pos (vBlock d t N n k) with hv0 | hv1
  · have hm : mEnd d t N n k = n k * linearGap d t (n k) := by simp [mEnd_def, hv0]
    simpa [hm, hv0] using cantorMeasure_fundInterval_mul_linearGap hd hB hs0 hs1 hM hN h hk
      (h.one_le hk) le_rfl (hm ▸ ha)
  · have hm := mEnd_def d t N n k
    have heq := cantorMeasure_fundInterval_mul_linearGap_add_uBlock hd hB hs0 hs1 hM hN h hk
      (h.one_le hk) le_rfl hv1 (by simp) (hm ▸ ha)
    rwa [← hm] at heq

/-- Constancy `μ(J_len) = μ(J_{m_k})` across the `2`-padding region `m_k ≤ len < f(n_{k+1})`. -/
theorem cantorMeasure_fundInterval_eq_of_mEnd_le_lt (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM : 1 ≤ M) (hN : 1 ≤ N) (h : IsValidSchedule d t n) {k len : ℕ}
    (hk : 1 ≤ k) (hm1 : mEnd d t N n k ≤ len) (hm2 : len < linearGap d t (n (k + 1)))
    {a : ℕ → ℕ} (ha : admissiblePrefix d t B s M N n len a) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h (fundInterval d t B s M N n len a) =
      cantorMeasure d t B s M N n hB hs0 hs1 hM h
        (fundInterval d t B s M N n (mEnd d t N n k) a) := by
  have hm_pos : 1 ≤ mEnd d t N n k :=
    (Nat.mul_pos (h.one_le hk) (one_le_linearGap hd t (h.one_le hk))).trans_le
      (by rw [mEnd_def]; exact Nat.le_add_right _ _)
  let P := largeStepIdx d t N n k (n k) + vBlock d t N n k + 1
  have hP_eq := largeStepIdx_end_succ_eq_cumSteps (N := N) h hk
  have hmax_end : stepMaxIdx d t N n (P - 1) = mEnd d t N n k := by
    rw [show P - 1 = largeStepIdx d t N n k (n k) + vBlock d t N n k by omega, mEnd_def]
    rcases Nat.eq_zero_or_pos (vBlock d t N n k) with hv0 | hv1
    · rw [hv0, add_zero, zero_mul, add_zero, stepMaxIdx_def,
        stepSpec_largeStepIdx h hk (h.one_le hk) le_rfl]
    · exact stepMaxIdx_largeStepIdx_end_add h hk hv1 le_rfl
  have hlt_iff : ∀ p, p < P ↔ stepMaxIdx d t N n p ≤ len := fun p ↦ by
    obtain ⟨hst_p, hlo_p, hhi_p⟩ := stageOfStep_spec (N := N) h p; constructor
    · intro hpP
      have hst_le : stageOfStep d t N n p ≤ k := by
        by_contra hgt
        have := cumSteps_mono (d := d) (t := t) (N := N) (n := n)
          (by omega : k + 1 ≤ stageOfStep d t N n p)
        omega
      rcases lt_or_eq_of_le hst_le with hlt | heq
      · have hb := (stepMinIdx_stage_bounds hd hN h p).2
        have hfk := h.linearGap_mono hd (by omega) (by omega : stageOfStep d t N n p + 1 ≤ k)
        have hnk : linearGap d t (n k) ≤ mEnd d t N n k := by
          rw [mEnd_def]
          exact (Nat.le_mul_of_pos_left _ (h.one_le hk)).trans (Nat.le_add_right _ _)
        omega
      · exact ((stepMaxIdx_strictMono hd hN h).monotone (by omega : p ≤ P - 1)).trans
          (hmax_end.le.trans hm1)
    · intro hmax; by_contra hge
      have hst_ge : k + 1 ≤ stageOfStep d t N n p := by
        by_contra hlt
        have := cumSteps_mono (d := d) (t := t) (N := N) (n := n)
          (by omega : stageOfStep d t N n p + 1 ≤ k + 1)
        omega
      have hgap : linearGap d t (n (k + 1)) ≤ stageStart d t n (stageOfStep d t N n p) := by
        rw [stageStart_of_two_le d t n (by omega)]; exact h.linearGap_mono hd (by omega) hst_ge
      have hb := (stepMinIdx_stage_bounds hd hN h p).1
      have hmm := stepMinIdx_le_stepMaxIdx (t := t) hd hN n p; omega
  have halign : IsStepAligned d t N n len := fun p hp_min ↦ (hlt_iff p).mp <| by
    by_contra hge
    obtain ⟨_, _, hhi_p⟩ := stageOfStep_spec (N := N) h p
    have hst_ge : k + 1 ≤ stageOfStep d t N n p := by
      by_contra hlt
      have := cumSteps_mono (d := d) (t := t) (N := N) (n := n)
        (by omega : stageOfStep d t N n p + 1 ≤ k + 1)
      omega
    have hgap : linearGap d t (n (k + 1)) ≤ stageStart d t n (stageOfStep d t N n p) := by
      rw [stageStart_of_two_le d t n (by omega)]; exact h.linearGap_mono hd (by omega) hst_ge
    have hb := (stepMinIdx_stage_bounds hd hN h p).1; omega
  have hcomp : completedSteps d t N n len = P :=
    nat_eq_of_forall_lt_iff fun p ↦ by rw [mem_range_completedSteps_iff hd hN h, hlt_iff]
  rw [cantorMeasure_fundInterval_eq hd hB hs0 hs1 hM hN h (hm_pos.trans hm1) halign ha, hcomp,
    cantorMeasure_fundInterval_mEnd hd hB hs0 hs1 hM hN h hk (admissiblePrefix_mono hm1 ha)]

/-- Monotonicity `μ(J_len) ≤ μ(J_base)` for intermediate orders `base ≤ len` (`§4.2`). -/
theorem cantorMeasure_fundInterval_le_of_le (hd : 1 ≤ d) (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) (hM : 1 ≤ M) (h : IsValidSchedule d t n) {base len : ℕ} (hbl : base ≤ len)
    {a : ℕ → ℕ} (ha : admissiblePrefix d t B s M N n len a) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h (fundInterval d t B s M N n len a) ≤
      cantorMeasure d t B s M N n hB hs0 hs1 hM h (fundInterval d t B s M N n base a) :=
  measure_mono (fundInterval_mono_subset hd hB hs0 hs1 h hbl ha)

end ProductFormulas

end Papers.arxiv_2309_00353
