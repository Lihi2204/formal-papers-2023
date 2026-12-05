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

public import Papers.arxiv_2309_00353.LowerBoundMeasure

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rapid Cantor Schedules and Step-Counter Geometry (`§4`)

This module defines the rapid-growth schedule predicate `IsRapidSchedule` strengthening
`IsValidSchedule`, proves existence of rapid schedules inside arbitrary cofinal predicates on `ℕ`,
and develops the step-counter decomposition (`endIdx`, `uCount`, `kCount`, `padCount`) together
with step-gap and `2`-padding estimates under standard Lean axioms.

1. **Rapid schedules (`IsRapidSchedule`, `exists_isRapidSchedule_in_cofinal`)**: concrete growth
   conditions matching Section 4 of `arXiv:2309.00353`, together with existence inside arbitrary
   cofinal predicates `P : ℕ → Prop` (serving both `E_B` and `E_f(ψ)`).
2. **Step counters (`endIdx`, `uCount`, `kCount`, `padCount`)**: inductive bookkeeping of the
   rightmost covered index, `𝒰`-block steps, large-digit steps, and intervening `2`-padding digits.
3. **Step-gap and padding bounds (`stepGap_bounds`, `padCount_le_kCount_mul`)**: every gap between
   consecutive schedule steps has length `< f(N)` and vanishes before every `𝒰`-block step, yielding
   `padCount ≤ kCount * f(N)`.
-/

public section

namespace Papers.arxiv_2309_00353

open Filter GenContFract MeasureTheory Set
open scoped ENNReal Topology

/-! ### Rapid Cantor Schedules (`§4`) -/

/-- Rapid-growth schedule predicate strengthening `IsValidSchedule` with the asymptotic `A_1(n_k)`
upper bound, initial block lower bound `f(N)^2 ≤ r_1`, and inter-stage separation
`4 * n_k * f(n_k) * f(N) ≤ f(n_{k+1})`. -/
def IsRapidSchedule (d t N : ℕ) (B s : ℝ) (n : ℕ → ℕ) : Prop :=
  IsValidSchedule d t n ∧
    (∀ k, 1 ≤ k →
      optA B d (n k) s 1 ^ s ≤ B ^ ((2 * s - 1 + 1 / (linearGap d t N : ℝ)) * (d : ℝ))) ∧
    linearGap d t N ^ 2 ≤ rBlock d t N n 1 ∧
    ∀ k, 1 ≤ k → 4 * n k * linearGap d t (n k) * linearGap d t N ≤ linearGap d t (n (k + 1))

/-- Unfolding characterization of `IsRapidSchedule`. -/
theorem isRapidSchedule_iff (d t N : ℕ) (B s : ℝ) (n : ℕ → ℕ) :
    IsRapidSchedule d t N B s n ↔
      IsValidSchedule d t n ∧
        (∀ k, 1 ≤ k →
          optA B d (n k) s 1 ^ s ≤ B ^ ((2 * s - 1 + 1 / (linearGap d t N : ℝ)) * (d : ℝ))) ∧
        linearGap d t N ^ 2 ≤ rBlock d t N n 1 ∧
        ∀ k, 1 ≤ k →
          4 * n k * linearGap d t (n k) * linearGap d t N ≤ linearGap d t (n (k + 1)) := by
  rfl

/-- Every rapid schedule is a valid schedule. -/
theorem IsRapidSchedule.valid {d t N : ℕ} {B s : ℝ} {n : ℕ → ℕ}
    (h : IsRapidSchedule d t N B s n) : IsValidSchedule d t n := h.1

/-- Asymptotic upper bound on `A_1(n_k)^s` along a rapid schedule. -/
theorem IsRapidSchedule.optA_one_rpow_le {d t N : ℕ} {B s : ℝ} {n : ℕ → ℕ}
    (h : IsRapidSchedule d t N B s n) {k : ℕ} (hk : 1 ≤ k) :
    optA B d (n k) s 1 ^ s ≤ B ^ ((2 * s - 1 + 1 / (linearGap d t N : ℝ)) * (d : ℝ)) :=
  h.2.1 k hk

/-- Every stage `k ≥ 1` of a rapid schedule satisfies `f(N)^2 ≤ r_k`. -/
theorem IsRapidSchedule.sq_le_rBlock {d t N : ℕ} (hd : 1 ≤ d) {B s : ℝ} {n : ℕ → ℕ}
    (h : IsRapidSchedule d t N B s n) {k : ℕ} (hk : 1 ≤ k) :
    linearGap d t N ^ 2 ≤ rBlock d t N n k := by
  refine h.2.2.1.trans ?_
  rw [rBlock_def, rBlock_def]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (h.1.linearGap_mono hd le_rfl hk) 1)

/-- Every stage `k ≥ 1` of a rapid schedule satisfies `f(N)^3 < f(n_k)`. -/
theorem IsRapidSchedule.cube_lt_linearGap {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {B s : ℝ}
    {n : ℕ → ℕ} (h : IsRapidSchedule d t N B s n) {k : ℕ} (hk : 1 ≤ k) :
    linearGap d t N ^ 3 < linearGap d t (n k) := by
  have hfN : 2 ≤ linearGap d t N := by rw [linearGap_apply]; nlinarith
  have hr := h.sq_le_rBlock hd hk
  have hmul : rBlock d t N n k * linearGap d t N ≤ linearGap d t (n k) - 1 := by
    rw [rBlock_def]; exact Nat.div_mul_le_self _ _
  have hcube : linearGap d t N ^ 3 ≤ rBlock d t N n k * linearGap d t N := by
    calc linearGap d t N ^ 3 = linearGap d t N ^ 2 * linearGap d t N := by ring
      _ ≤ rBlock d t N n k * linearGap d t N := Nat.mul_le_mul_right _ hr
  have hpos := one_le_linearGap hd t (h.1.one_le hk)
  omega

/-- Every stage `k ≥ 1` of a rapid schedule satisfies `f(N)^2 ≤ v_k`. -/
theorem IsRapidSchedule.sq_le_vBlock {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {B s : ℝ}
    {n : ℕ → ℕ} (h : IsRapidSchedule d t N B s n) {k : ℕ} (hk : 1 ≤ k) :
    linearGap d t N ^ 2 ≤ vBlock d t N n k := by
  have hfN : 2 ≤ linearGap d t N := by rw [linearGap_apply]; nlinarith
  have hsep := h.2.2.2 k hk
  have hnk := h.1.one_le hk
  have hfk := h.cube_lt_linearGap hd hN hk
  rw [vBlock_def, Nat.le_div_iff_mul_le (by omega : 0 < linearGap d t N)]
  have h1 : linearGap d t N ^ 2 * linearGap d t N = linearGap d t N ^ 3 := by ring
  have h2 : linearGap d t (n k) ≤ n k * linearGap d t (n k) := Nat.le_mul_of_pos_left _ hnk
  have h3 : 2 * (n k * linearGap d t (n k)) ≤
      4 * n k * linearGap d t (n k) * linearGap d t N := by
    have : 2 * (n k * linearGap d t (n k)) ≤ 4 * (n k * linearGap d t (n k)) * linearGap d t N :=
      by nlinarith
    linarith
  have h4 : linearGap d t N ^ 3 + 1 + n k * linearGap d t (n k) ≤
      linearGap d t (n (k + 1)) := by
    nlinarith
  omega

/-- Geometric domination of prior stage sizes along a rapid schedule. -/
theorem IsRapidSchedule.two_mul_sum_le_linearGap {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    {B s : ℝ} {n : ℕ → ℕ} (h : IsRapidSchedule d t N B s n) {k : ℕ} (hk : 1 ≤ k) :
    2 * ∑ l ∈ Finset.Ico 1 k, n l * linearGap d t (n l) ≤ linearGap d t (n k) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, mul_add]
    have hsep := h.2.2.2 m hm
    have hfN : 1 ≤ linearGap d t N := by rw [linearGap_apply]; nlinarith
    have hnm := h.1.one_le hm
    have h1 : linearGap d t (n m) ≤ n m * linearGap d t (n m) := Nat.le_mul_of_pos_left _ hnm
    have h2 : 4 * (n m * linearGap d t (n m)) ≤ linearGap d t (n (m + 1)) := by nlinarith
    omega

/-- Strong geometric domination with factor `2 * f(N)` along a rapid schedule. -/
theorem two_mul_fN_sum_le_linearGap {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    {B s : ℝ} {n : ℕ → ℕ} (h : IsRapidSchedule d t N B s n) {k : ℕ} (hk : 1 ≤ k) :
    2 * linearGap d t N * ∑ l ∈ Finset.Ico 1 k, n l * linearGap d t (n l) ≤
      linearGap d t (n k) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, mul_add]
    have hsep := h.2.2.2 m hm
    have hfN : 1 ≤ linearGap d t N := by rw [linearGap_apply]; nlinarith
    have hnm := h.1.one_le hm
    have h1 : linearGap d t (n m) ≤ n m * linearGap d t (n m) := Nat.le_mul_of_pos_left _ hnm
    have h2 : n m * linearGap d t (n m) ≤ 2 * linearGap d t N * (n m * linearGap d t (n m)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    nlinarith

/-- Existence of a rapid schedule `n : ℕ → ℕ` taking values in any cofinal predicate
`P : ℕ → Prop` on `ℕ`. -/
theorem exists_isRapidSchedule_in_cofinal {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B s : ℝ} (hB : 1 < B)
    (hs0 : 1 / 2 < s) (hs1 : s < 1) {N : ℕ} (hN : 2 ≤ N) {P : ℕ → Prop}
    (hP : ∀ m₀, ∃ m ≥ m₀, P m) :
    ∃ n : ℕ → ℕ, IsRapidSchedule d t N B s n ∧ ∀ k, 1 ≤ k → P (n k) := by
  have hB0 : 0 < B := lt_trans zero_lt_one hB
  have hlogB : 0 < Real.log B := Real.log_pos hB
  have hfN : 2 ≤ linearGap d t N := by rw [linearGap_apply]; nlinarith
  have hfNr : (0 : ℝ) < linearGap d t N := Nat.cast_pos.mpr (by omega)
  have hlim : Tendsto (fun m : ℕ ↦ s * Real.log (optA B d m s 1)) atTop
      (𝓝 ((2 * s - 1) * (d : ℝ) * Real.log B)) := by
    have h1 := (tendsto_log_optA_one d hB.le hs0 hs1).const_mul s
    have hval : s * ((2 - s⁻¹) * (d : ℝ) * Real.log B) = (2 * s - 1) * (d : ℝ) * Real.log B := by
      have hsne : s ≠ 0 := by linarith
      field_simp [hsne]
    rwa [hval] at h1
  have hlt : (2 * s - 1) * (d : ℝ) * Real.log B <
      (2 * s - 1 + 1 / (linearGap d t N : ℝ)) * (d : ℝ) * Real.log B := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hterm : 0 < (1 / (linearGap d t N : ℝ)) * (d : ℝ) * Real.log B := by positivity
    linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hlt))
  have hopt : ∀ m, max M₀ 1 ≤ m →
      optA B d m s 1 ^ s ≤ B ^ ((2 * s - 1 + 1 / (linearGap d t N : ℝ)) * (d : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hApos : 0 < optA B d m s 1 :=
      lt_of_lt_of_le zero_lt_one (one_le_optA hB.le d hm1 (by linarith) hs1 1)
    have hlog := (hM₀ m (le_trans (le_max_left _ _) hm)).le
    calc optA B d m s 1 ^ s = Real.exp (s * Real.log (optA B d m s 1)) := by
            rw [Real.rpow_def_of_pos hApos, mul_comm]
      _ ≤ Real.exp (((2 * s - 1 + 1 / (linearGap d t N : ℝ)) * (d : ℝ)) * Real.log B) :=
            Real.exp_le_exp.mpr hlog
      _ = B ^ ((2 * s - 1 + 1 / (linearGap d t N : ℝ)) * (d : ℝ)) := by
            rw [Real.rpow_def_of_pos hB0, mul_comm]
  let pick : ℕ → ℕ := fun m₀ ↦ Classical.choose (hP m₀)
  have hpick_ge : ∀ m₀, m₀ ≤ pick m₀ := fun m₀ ↦ (Classical.choose_spec (hP m₀)).1
  have hpick_P : ∀ m₀, P (pick m₀) := fun m₀ ↦ (Classical.choose_spec (hP m₀)).2
  let n : ℕ → ℕ := Nat.rec 0 fun k prev ↦
    if k = 0 then pick (max (max M₀ 1) (linearGap d t N ^ 3 + 1))
    else pick (max (max M₀ 1) (4 * prev * linearGap d t prev * linearGap d t N + 2))
  have hn0 : n 0 = 0 := rfl
  have hn1 : n 1 = pick (max (max M₀ 1) (linearGap d t N ^ 3 + 1)) := rfl
  have hnsucc : ∀ k, 1 ≤ k →
      n (k + 1) = pick (max (max M₀ 1) (4 * n k * linearGap d t (n k) * linearGap d t N + 2)) :=
    fun k hk ↦ by
      change (if k = 0 then _ else _) = _
      rw [ite_eq_right_iff.mpr (by omega)]
  have hn_ge_M : ∀ k, 1 ≤ k → max M₀ 1 ≤ n k := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact le_trans (le_max_left _ _) (hn1 ▸ hpick_ge _)
    · rw [show k = (k - 1) + 1 by omega, hnsucc (k - 1) (by omega)]
      exact le_trans (le_max_left _ _) (hpick_ge _)
  have hn_P : ∀ k, 1 ≤ k → P (n k) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact hn1 ▸ hpick_P _
    · rw [show k = (k - 1) + 1 by omega, hnsucc (k - 1) (by omega)]
      exact hpick_P _
  have hsep : ∀ k, 1 ≤ k →
      4 * n k * linearGap d t (n k) * linearGap d t N + 2 ≤ linearGap d t (n (k + 1)) := by
    intro k hk
    have hle : 4 * n k * linearGap d t (n k) * linearGap d t N + 2 ≤ n (k + 1) := by
      rw [hnsucc k hk]; exact le_trans (le_max_right _ _) (hpick_ge _)
    have hf : n (k + 1) ≤ linearGap d t (n (k + 1)) := by rw [linearGap_apply]; nlinarith
    omega
  have hr1 : linearGap d t N ^ 2 ≤ rBlock d t N n 1 := by
    have hle : linearGap d t N ^ 3 + 1 ≤ n 1 := by
      rw [hn1]; exact le_trans (le_max_right _ _) (hpick_ge _)
    have hf : n 1 ≤ linearGap d t (n 1) := by rw [linearGap_apply]; nlinarith
    rw [rBlock_def, Nat.le_div_iff_mul_le (by omega : 0 < linearGap d t N)]
    have : linearGap d t N ^ 2 * linearGap d t N = linearGap d t N ^ 3 := by ring
    omega
  refine ⟨n, ⟨(isValidSchedule_iff d t n).mpr ⟨hn0, fun k hk ↦
      ⟨le_trans (le_max_right _ _) (hn_ge_M k hk), ?_⟩⟩,
    fun k hk ↦ hopt (n k) (hn_ge_M k hk), hr1, fun k hk ↦ by have := hsep k hk; omega⟩, hn_P⟩
  have h1 := hsep k hk
  have h2 : n k * linearGap d t (n k) ≤ 4 * n k * linearGap d t (n k) * linearGap d t N := by
    calc n k * linearGap d t (n k)
        ≤ 4 * (n k * linearGap d t (n k)) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 4 * (n k * linearGap d t (n k)) * linearGap d t N :=
          Nat.le_mul_of_pos_right _ (by omega)
      _ = 4 * n k * linearGap d t (n k) * linearGap d t N := by ring
  omega

/-! ### Step-Counter Definitions and Basic Structural Properties -/

/-- Rightmost partial-quotient index covered by the first `P` schedule steps (`0` when `P = 0`). -/
def endIdx (d t N : ℕ) (n : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => stepMaxIdx d t N n p

/-- `endIdx` at step count `0` is `0`. -/
@[simp] theorem endIdx_zero (d t N : ℕ) (n : ℕ → ℕ) : endIdx d t N n 0 = 0 := by rfl

/-- `endIdx` at step count `p + 1` is `stepMaxIdx d t N n p`. -/
@[simp] theorem endIdx_succ (d t N : ℕ) (n : ℕ → ℕ) (p : ℕ) :
    endIdx d t N n (p + 1) = stepMaxIdx d t N n p := by rfl

/-- Number of `𝒰`-block steps among the first `P` schedule steps. -/
def uCount (d t N : ℕ) (n : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => uCount d t N n p +
      match stepSpec d t N n p with
      | .uBlock _ => 1
      | .largeDigit _ _ => 0

/-- `uCount` at step count `0` is `0`. -/
@[simp] theorem uCount_zero (d t N : ℕ) (n : ℕ → ℕ) : uCount d t N n 0 = 0 := by rfl

/-- Inductive step equation for `uCount`. -/
@[simp] theorem uCount_succ (d t N : ℕ) (n : ℕ → ℕ) (p : ℕ) :
    uCount d t N n (p + 1) = uCount d t N n p +
      match stepSpec d t N n p with
      | .uBlock _ => 1
      | .largeDigit _ _ => 0 := by rfl

/-- Number of large-digit steps among the first `P` schedule steps. -/
def kCount (d t N : ℕ) (n : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => kCount d t N n p +
      match stepSpec d t N n p with
      | .uBlock _ => 0
      | .largeDigit _ _ => 1

/-- `kCount` at step count `0` is `0`. -/
@[simp] theorem kCount_zero (d t N : ℕ) (n : ℕ → ℕ) : kCount d t N n 0 = 0 := by rfl

/-- Inductive step equation for `kCount`. -/
@[simp] theorem kCount_succ (d t N : ℕ) (n : ℕ → ℕ) (p : ℕ) :
    kCount d t N n (p + 1) = kCount d t N n p +
      match stepSpec d t N n p with
      | .uBlock _ => 0
      | .largeDigit _ _ => 1 := by rfl

/-- Total number of `2`-padding digits preceding the first `P` schedule steps. -/
def padCount (d t N : ℕ) (n : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => padCount d t N n p + (stepMinIdx d t N n p - 1 - endIdx d t N n p)

/-- `padCount` at step count `0` is `0`. -/
@[simp] theorem padCount_zero (d t N : ℕ) (n : ℕ → ℕ) : padCount d t N n 0 = 0 := by rfl

/-- Inductive step equation for `padCount`. -/
@[simp] theorem padCount_succ (d t N : ℕ) (n : ℕ → ℕ) (p : ℕ) :
    padCount d t N n (p + 1) =
      padCount d t N n p + (stepMinIdx d t N n p - 1 - endIdx d t N n p) := by rfl

/-- The rightmost index of the first `p` steps precedes the start of step `p`. -/
theorem endIdx_le_stepMinIdx_sub_one {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) (p : ℕ) :
    endIdx d t N n p ≤ stepMinIdx d t N n p - 1 := by
  cases p with
  | zero => exact Nat.zero_le _
  | succ q =>
    have hlt := stepMaxIdx_lt_stepMinIdx hd hN h (Nat.lt_succ_self q)
    rw [Nat.succ_eq_add_one] at hlt
    rw [endIdx_succ]
    omega

/-- Bounds on `(k, i)` whenever `stepSpec d t N n p = .largeDigit k i`. -/
theorem stepSpec_eq_largeDigit_bounds {d t N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {p k i : ℕ} (hp : stepSpec d t N n p = .largeDigit k i) :
    1 ≤ k ∧ 1 ≤ i ∧ i ≤ n k := by
  have hst := stageOfStep_spec (N := N) h p
  rw [stepSpec_def] at hp; dsimp only at hp
  set ks := stageOfStep d t N n p; set q := p - cumSteps d t N n ks
  set fu := firstUCount d t N n ks; set rk := rBlock d t N n ks
  have hnk := h.one_le hst.1
  split_ifs at hp with h1 h2 h3 h4
  · simp only [StepSpec.largeDigit.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact ⟨hst.1, le_rfl, hnk⟩
  · simp only [StepSpec.largeDigit.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    have hlt_q : q - (fu + 1) < (n ks - 1) * (rk + 1) := by omega
    have hdiv : (q - (fu + 1)) / (rk + 1) < n ks - 1 :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    exact ⟨hst.1, Nat.le_add_left 1 _, by omega⟩

/-- Every schedule step starts at a positive partial-quotient index `1 ≤ stepMinIdx`. -/
theorem stepMinIdx_pos {d t N : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ}
    (h : IsValidSchedule d t n) (p : ℕ) : 1 ≤ stepMinIdx d t N n p := by
  cases hsp : stepSpec d t N n p with
  | uBlock base => rw [stepMinIdx_def, hsp]; exact Nat.succ_pos _
  | largeDigit k i =>
    rw [stepMinIdx_def, hsp]
    obtain ⟨hk, hi1, -⟩ := stepSpec_eq_largeDigit_bounds h hsp
    exact Nat.mul_pos hi1 (one_le_linearGap hd t (h.one_le hk))

/-- Every index strictly between `endIdx d t N n p` and `stepMinIdx d t N n p` is a `pad2` digit. -/
theorem classifyIndex_pad2_between {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) {p idx : ℕ}
    (hlo : endIdx d t N n p < idx) (hhi : idx < stepMinIdx d t N n p) :
    classifyIndex d t N n idx = .pad2 := by
  cases hcls : classifyIndex d t N n idx with
  | pad2 => rfl
  | uBlock q pos =>
    exfalso
    obtain ⟨hpos, base, hsp, rfl⟩ := classifyIndex_eq_uBlock_imp hd hN h (by omega) hcls
    have hmin_q : stepMinIdx d t N n q = base + 1 := by rw [stepMinIdx_def, hsp]
    have hmax_q : stepMaxIdx d t N n q = base + linearGap d t N := by rw [stepMaxIdx_def, hsp]
    rcases lt_or_ge q p with hqp | hpq
    · cases p with
      | zero => omega
      | succ r =>
        have hle : stepMaxIdx d t N n q ≤ stepMaxIdx d t N n r :=
          (stepMaxIdx_strictMono hd hN h).monotone (by omega)
        rw [endIdx_succ] at hlo
        omega
    · have hle : stepMinIdx d t N n p ≤ stepMinIdx d t N n q :=
        (stepMinIdx_strictMono hd hN h).monotone hpq
      omega
  | largeDigit k i =>
    exfalso
    obtain ⟨hk, hi1, hin, hidx_eq, hsp⟩ := classifyIndex_eq_largeDigit_imp hd h (by omega) hcls
    let q := largeStepIdx d t N n k i
    have hmin_q : stepMinIdx d t N n q = idx := by rw [stepMinIdx_def, hsp, hidx_eq]
    have hmax_q : stepMaxIdx d t N n q = idx := by rw [stepMaxIdx_def, hsp, hidx_eq]
    rcases lt_or_ge q p with hqp | hpq
    · cases p with
      | zero => omega
      | succ r =>
        have hle : stepMaxIdx d t N n q ≤ stepMaxIdx d t N n r :=
          (stepMaxIdx_strictMono hd hN h).monotone (by omega)
        rw [endIdx_succ] at hlo
        omega
    · have hle : stepMinIdx d t N n p ≤ stepMinIdx d t N n q :=
        (stepMinIdx_strictMono hd hN h).monotone hpq
      omega

/-- Exact decomposition of `endIdx` into `𝒰`-blocks, large digits, and `2`-padding digits. -/
theorem uCount_mul_add_kCount_add_padCount {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) (P : ℕ) :
    uCount d t N n P * linearGap d t N + kCount d t N n P + padCount d t N n P =
      endIdx d t N n P := by
  induction P with
  | zero => simp
  | succ p ih =>
    have hle := endIdx_le_stepMinIdx_sub_one hd hN h p
    have hpos := stepMinIdx_pos (N := N) hd h p
    rw [uCount_succ, kCount_succ, padCount_succ, endIdx_succ]
    cases hsp : stepSpec d t N n p with
    | uBlock base =>
      have hmin : stepMinIdx d t N n p = base + 1 := by rw [stepMinIdx_def, hsp]
      have hmax : stepMaxIdx d t N n p = base + linearGap d t N := by rw [stepMaxIdx_def, hsp]
      rw [hmin] at hle hpos ⊢; rw [hmax]
      dsimp only
      have : (uCount d t N n p + 1) * linearGap d t N =
          uCount d t N n p * linearGap d t N + linearGap d t N := by ring
      omega
    | largeDigit k i =>
      have hmin : stepMinIdx d t N n p = i * linearGap d t (n k) := by rw [stepMinIdx_def, hsp]
      have hmax : stepMaxIdx d t N n p = i * linearGap d t (n k) := by rw [stepMaxIdx_def, hsp]
      rw [hmin] at hle hpos ⊢; rw [hmax]
      dsimp only
      rw [add_zero]
      omega

/-! ### Step-Gap and Padding-Count Estimates -/

private lemma div_mod_succ_lt {u r : ℕ} (hrem : u % (r + 1) < r) :
    (u + 1) / (r + 1) = u / (r + 1) ∧ (u + 1) % (r + 1) = u % (r + 1) + 1 := by
  have h1 : u + 1 = (u % (r + 1) + 1) + (r + 1) * (u / (r + 1)) := by
    have := (Nat.div_add_mod u (r + 1)).symm; omega
  rw [h1, Nat.add_mul_div_left _ _ (Nat.succ_pos r), Nat.div_eq_of_lt (by omega), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, rfl⟩

private lemma div_mod_succ_ge {u r : ℕ} (hrem : r ≤ u % (r + 1)) :
    (u + 1) / (r + 1) = u / (r + 1) + 1 ∧ (u + 1) % (r + 1) = 0 := by
  have hdm := (Nat.div_add_mod u (r + 1)).symm
  have hlt : u % (r + 1) < r + 1 := Nat.mod_lt u (by omega)
  have h1 : u + 1 = (r + 1) * (u / (r + 1) + 1) := by
    rw [show u % (r + 1) = r by omega] at hdm
    linarith [show (r + 1) * (u / (r + 1) + 1) = (r + 1) * (u / (r + 1)) + (r + 1) by ring]
  rw [h1, Nat.mul_div_cancel_left _ (Nat.succ_pos r), Nat.mul_mod_right]; exact ⟨rfl, rfl⟩

private lemma stepSpec_of_stage {d t N : ℕ} {n : ℕ → ℕ} {p k : ℕ}
    (hk_eq : stageOfStep d t N n p = k) :
    let q := p - cumSteps d t N n k; let fu := firstUCount d t N n k
    let rk := rBlock d t N n k; let fk := linearGap d t (n k); let fN := linearGap d t N
    (q < fu → stepSpec d t N n p = .uBlock (q * fN)) ∧
    (q = fu → stepSpec d t N n p = .largeDigit k 1) ∧
    (fu + 1 ≤ q → q < fu + 1 + (n k - 1) * (rk + 1) → (q - (fu + 1)) % (rk + 1) < rk →
      stepSpec d t N n p = .uBlock (((q - (fu + 1)) / (rk + 1) + 1) * fk +
        (q - (fu + 1)) % (rk + 1) * fN)) ∧
    (fu + 1 ≤ q → q < fu + 1 + (n k - 1) * (rk + 1) → rk ≤ (q - (fu + 1)) % (rk + 1) →
      stepSpec d t N n p = .largeDigit k ((q - (fu + 1)) / (rk + 1) + 2)) ∧
    (fu + 1 + (n k - 1) * (rk + 1) ≤ q →
      stepSpec d t N n p = .uBlock (n k * fk + (q - (fu + 1 + (n k - 1) * (rk + 1))) * fN)) := by
  dsimp only; rw [stepSpec_def, hk_eq]; dsimp only
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> first | rfl | omega

/-- Every inter-step `2`-padding gap has length strictly less than `f(N)`, and vanishes immediately
before every `𝒰`-block step. -/
theorem stepGap_bounds {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {B s : ℝ} {n : ℕ → ℕ}
    (h : IsRapidSchedule d t N B s n) (p : ℕ) :
    stepMinIdx d t N n p - 1 - endIdx d t N n p < linearGap d t N ∧
      (∀ base, stepSpec d t N n p = .uBlock base → stepMinIdx d t N n p - 1 = endIdx d t N n p) :=
  by
  have hfN : 2 ≤ linearGap d t N := by rw [linearGap_apply]; nlinarith
  cases p with
  | zero =>
    have hr1 : 1 ≤ rBlock d t N n 1 := le_trans (by nlinarith) (h.sq_le_rBlock hd le_rfl)
    have h0_lt : 0 < cumSteps d t N n 2 := by
      rw [cumSteps_succ, cumSteps_one, zero_add, stageSteps_eq_expanded d t N n le_rfl h.1,
        firstUCount_def]; simp only [↓reduceIte]; omega
    have hst : stageOfStep d t N n 0 = 1 :=
      (stageOfStep_eq_iff (N := N) h.1 le_rfl).mpr ⟨by simp, h0_lt⟩
    have hsp0 : stepSpec d t N n 0 = .uBlock 0 := by
      have := (stepSpec_of_stage hst).1 (by
        rw [cumSteps_one, Nat.sub_zero, firstUCount_def]; simp; omega)
      simpa using this
    rw [stepMinIdx_def, hsp0, endIdx_zero]; dsimp only
    exact ⟨by simp; omega, fun _ _ ↦ rfl⟩
  | succ q =>
    rw [endIdx_succ]
    obtain ⟨hk, hq_lo, hq_hi⟩ := stageOfStep_spec (N := N) h.1 q
    generalize hk_eq : stageOfStep d t N n q = k at hk hq_lo hq_hi
    have hfk : 1 ≤ linearGap d t (n k) := one_le_linearGap hd t (h.1.one_le hk)
    have hrk1 : 1 ≤ rBlock d t N n k := le_trans (by nlinarith) (h.sq_le_rBlock hd hk)
    have hvk1 : 1 ≤ vBlock d t N n k := le_trans (by nlinarith) (h.sq_le_vBlock hd hN hk)
    have hrk_ub : linearGap d t (n k) - 1 - rBlock d t N n k * linearGap d t N <
        linearGap d t N := by
      rw [rBlock_def]
      have h1 := Nat.div_add_mod (linearGap d t (n k) - 1) (linearGap d t N)
      have h2 := Nat.mod_lt (linearGap d t (n k) - 1) (by omega : 0 < linearGap d t N)
      rw [mul_comm] at h1; omega
    have hst_exp := stageSteps_eq_expanded d t N n hk h.1
    obtain ⟨a1, a2, a3, a4, a5⟩ := stepSpec_of_stage hk_eq
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq_hi) with hcross | hsame
    · rw [Nat.succ_eq_add_one] at hcross
      have hst1 : stageOfStep d t N n (q + 1) = k + 1 := by
        refine (stageOfStep_eq_iff (N := N) h.1 (by omega)).mpr ⟨hcross.ge, ?_⟩
        rw [hcross, cumSteps_succ d t N n (k + 1),
          stageSteps_eq_expanded d t N n (k := k + 1) (by omega) h.1]
        omega
      have hsp1 : stepSpec d t N n (q + 1) = .largeDigit (k + 1) 1 :=
        (stepSpec_of_stage hst1).2.1 (by
          rw [hcross, Nat.sub_self, firstUCount_def, ite_eq_right_iff.mpr (by omega)])
      have hq_sub : q - cumSteps d t N n k =
          firstUCount d t N n k + 1 + (n k - 1) * (rBlock d t N n k + 1) +
            (vBlock d t N n k - 1) := by
        have := cumSteps_succ d t N n k; omega
      have hsp0 := a5 (by omega)
      have hmax0 : stepMaxIdx d t N n q = mEnd d t N n k := by
        rw [stepMaxIdx_def, hsp0, mEnd_def, show q - cumSteps d t N n k -
          (firstUCount d t N n k + 1 + (n k - 1) * (rBlock d t N n k + 1)) =
          vBlock d t N n k - 1 by omega]
        dsimp only
        have hv : (vBlock d t N n k - 1) * linearGap d t N + linearGap d t N =
            vBlock d t N n k * linearGap d t N := by
          cases hv : vBlock d t N n k with | zero => omega | succ v => simp [Nat.succ_mul]
        rw [add_assoc, hv]
      have hvk_ub : linearGap d t (n (k + 1)) - 1 - mEnd d t N n k < linearGap d t N := by
        rw [mEnd_def, vBlock_def]
        have h1 := Nat.div_add_mod (linearGap d t (n (k + 1)) - 1 - n k * linearGap d t (n k))
          (linearGap d t N)
        have h2 := Nat.mod_lt (linearGap d t (n (k + 1)) - 1 - n k * linearGap d t (n k))
          (by omega : 0 < linearGap d t N)
        have := h.1.mul_linearGap_lt hk; rw [mul_comm] at h1; omega
      exact ⟨by rw [stepMinIdx_def, hsp1]; dsimp only; rw [one_mul, hmax0]; exact hvk_ub,
        fun _ hu ↦ by rw [hsp1] at hu; cases hu⟩
    · rw [Nat.succ_eq_add_one] at hsame
      have hq1_lt : q + 1 - cumSteps d t N n k < stageSteps d t N n k := by
        have := cumSteps_succ d t N n k; omega
      have hsub : q + 1 - cumSteps d t N n k = (q - cumSteps d t N n k) + 1 := by omega
      have hst1 : stageOfStep d t N n (q + 1) = k :=
        (stageOfStep_eq_iff (N := N) h.1 hk).mpr ⟨hq_lo.trans (Nat.le_succ q), hsame⟩
      obtain ⟨b1, b2, b3, b4, b5⟩ := stepSpec_of_stage hst1
      rw [hsub] at b1 b2 b3 b4 b5 hq1_lt
      set r := q - cumSteps d t N n k
      set fu := firstUCount d t N n k
      set rk := rBlock d t N n k
      set fk := linearGap d t (n k)
      by_cases h1 : r < fu
      · have hsp0 := a1 h1
        have hfu_eq : fu = rk := by
          have hk1 : k = 1 := by
            by_contra hne; have : fu = 0 := by dsimp [fu]; rw [firstUCount_def]; simp [hne]
            omega
          dsimp [fu, rk]; rw [firstUCount_def, hk1]; simp
        by_cases h1' : r + 1 < fu
        · have hsp1 := b1 h1'
          rw [stepMinIdx_def, stepMaxIdx_def, hsp0, hsp1]; dsimp only
          have hmul : (r + 1) * linearGap d t N = r * linearGap d t N + linearGap d t N := by ring
          rw [hmul, Nat.add_sub_cancel, Nat.sub_self]
          exact ⟨by omega, fun _ _ ↦ rfl⟩
        · have hsp1 := b2 (by omega)
          rw [stepMinIdx_def, stepMaxIdx_def, hsp0, hsp1]; dsimp only
          have hmul : r * linearGap d t N + linearGap d t N = rk * linearGap d t N := by
            rw [← Nat.add_one_mul, show r + 1 = rk by omega]
          exact ⟨by rw [one_mul, hmul]; exact hrk_ub, fun _ hu ↦ by cases hu⟩
      · by_cases h2 : r = fu
        · have hsp0 := a2 h2
          by_cases h3' : r + 1 < fu + 1 + (n k - 1) * (rk + 1)
          · have hsp1 := b3 (by omega) h3' (by rw [show r + 1 - (fu + 1) = 0 by omega]; simpa)
            rw [stepMinIdx_def, stepMaxIdx_def, hsp0, hsp1]
            simp only [show r + 1 - (fu + 1) = 0 by omega, Nat.zero_div, Nat.zero_mod, zero_add,
              one_mul, zero_mul, add_zero]
            exact ⟨by omega, fun _ _ ↦ by omega⟩
          · have hnk1 : n k = 1 := by
              have hnk := h.1.one_le hk; by_contra hne
              have : 1 * (rk + 1) ≤ (n k - 1) * (rk + 1) := Nat.mul_le_mul_right _ (by omega)
              omega
            have hsp1 := b5 (by omega)
            have hzero : r + 1 - (fu + 1 + (n k - 1) * (rk + 1)) = 0 := by omega
            rw [stepMinIdx_def, stepMaxIdx_def, hsp0, hsp1]; dsimp only
            dsimp only [fk]
            rw [hzero, zero_mul, add_zero, hnk1, one_mul, Nat.add_sub_cancel, Nat.sub_self]
            exact ⟨by omega, fun _ _ ↦ rfl⟩
        · by_cases h3 : r < fu + 1 + (n k - 1) * (rk + 1)
          · set u := r - (fu + 1)
            have hu1 : r + 1 - (fu + 1) = u + 1 := by omega
            by_cases h4 : u % (rk + 1) < rk
            · have hsp0 := a3 (by omega) h3 h4
              obtain ⟨hdv, hmd⟩ := div_mod_succ_lt h4
              have h3' : r + 1 < fu + 1 + (n k - 1) * (rk + 1) := by
                have hdm := (Nat.div_add_mod u (rk + 1)).symm
                have hm_lt : u / (rk + 1) < n k - 1 :=
                  Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
                have hmul := Nat.mul_le_mul_right (rk + 1) (by omega : u / (rk + 1) + 1 ≤ n k - 1)
                rw [Nat.add_one_mul, mul_comm (u / (rk + 1)) (rk + 1)] at hmul
                omega
              by_cases h4' : (u + 1) % (rk + 1) < rk
              · have hsp1 := b3 (by omega) h3' (hu1 ▸ h4')
                rw [stepMinIdx_def, stepMaxIdx_def, hsp0, hsp1, hu1, hdv, hmd]; dsimp only
                have hmul : (u % (rk + 1) + 1) * linearGap d t N =
                    u % (rk + 1) * linearGap d t N + linearGap d t N := by ring
                rw [hmul, ← add_assoc, Nat.add_sub_cancel, Nat.sub_self]
                exact ⟨by omega, fun _ _ ↦ rfl⟩
              · have hsp1 := b4 (by omega) h3' (by rw [hu1]; omega)
                rw [stepMinIdx_def, stepMaxIdx_def, hsp0, hsp1, hu1, hdv]; dsimp only
                dsimp only [fk] at hrk_ub ⊢
                have heq1 : (u / (rk + 1) + 2) * linearGap d t (n k) =
                    (u / (rk + 1) + 1) * linearGap d t (n k) + linearGap d t (n k) := by ring
                have heq2 : u % (rk + 1) * linearGap d t N + linearGap d t N =
                    rk * linearGap d t N := by
                  rw [← Nat.add_one_mul, show u % (rk + 1) + 1 = rk by omega]
                refine ⟨?_, fun _ hu ↦ by cases hu⟩
                rw [heq1, add_assoc ((u / (rk + 1) + 1) * linearGap d t (n k)), heq2]
                omega
            · have hsp0 := a4 (by omega) h3 (by omega)
              obtain ⟨hdv, hmd⟩ := div_mod_succ_ge (by omega : rk ≤ u % (rk + 1))
              by_cases h3' : r + 1 < fu + 1 + (n k - 1) * (rk + 1)
              · have hsp1 := b3 (by omega) h3' (by rw [hu1, hmd]; exact hrk1)
                rw [stepMinIdx_def, stepMaxIdx_def, hsp0, hsp1, hu1, hdv, hmd]; dsimp only
                simp only [zero_mul, add_zero]
                dsimp only [fk]
                have hidx : u / (rk + 1) + 1 + 1 = u / (rk + 1) + 2 := by omega
                rw [hidx, Nat.add_sub_cancel, Nat.sub_self]
                exact ⟨by omega, fun _ _ ↦ rfl⟩
              · have hdiv_eq : u / (rk + 1) + 2 = n k := by
                  have hdm := (Nat.div_add_mod u (rk + 1)).symm
                  have hlt : u % (rk + 1) < rk + 1 := Nat.mod_lt u (by omega)
                  have h1u : u + 1 = (rk + 1) * (u / (rk + 1) + 1) := by
                    rw [show u % (rk + 1) = rk by omega] at hdm
                    linarith [show (rk + 1) * (u / (rk + 1) + 1) =
                      (rk + 1) * (u / (rk + 1)) + (rk + 1) by ring]
                  have h2u : (rk + 1) * (u / (rk + 1) + 1) = (rk + 1) * (n k - 1) := by
                    rw [mul_comm (rk + 1) (n k - 1)]; omega
                  have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos rk) h2u
                  have := h.1.one_le hk; omega
                have hsp1 := b5 (by omega)
                rw [stepMinIdx_def, stepMaxIdx_def, hsp0, hsp1, hdiv_eq]; dsimp only
                simp only [show r + 1 - (fu + 1 + (n k - 1) * (rk + 1)) = 0 by omega,
                  zero_mul, add_zero]
                dsimp only [fk]
                rw [Nat.add_sub_cancel, Nat.sub_self]
                exact ⟨by omega, fun _ _ ↦ rfl⟩
          · have hsp0 := a5 (by omega)
            have hsp1 := b5 (by omega)
            rw [stepMinIdx_def, stepMaxIdx_def, hsp0, hsp1]; dsimp only
            rw [show r + 1 - (fu + 1 + (n k - 1) * (rk + 1)) =
              r - (fu + 1 + (n k - 1) * (rk + 1)) + 1 by omega]
            have hmul : (r - (fu + 1 + (n k - 1) * (rk + 1)) + 1) * linearGap d t N =
                (r - (fu + 1 + (n k - 1) * (rk + 1))) * linearGap d t N + linearGap d t N := by
              ring
            rw [hmul, ← add_assoc, Nat.add_sub_cancel, Nat.sub_self]
            exact ⟨by omega, fun _ _ ↦ rfl⟩

/-- Total `2`-padding digits preceding the first `P` steps are bounded by `kCount * f(N)`. -/
theorem padCount_le_kCount_mul {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {B s : ℝ}
    {n : ℕ → ℕ} (h : IsRapidSchedule d t N B s n) (P : ℕ) :
    padCount d t N n P ≤ kCount d t N n P * linearGap d t N := by
  induction P with
  | zero => simp
  | succ p ih =>
    obtain ⟨hgap_lt, hgap_u⟩ := stepGap_bounds hd hN h p
    rw [padCount_succ, kCount_succ]
    cases hsp : stepSpec d t N n p with
    | uBlock base =>
      have h0 := hgap_u base hsp
      dsimp only; rw [add_zero]; omega
    | largeDigit k i => dsimp only; rw [Nat.succ_mul]; omega

end Papers.arxiv_2309_00353
