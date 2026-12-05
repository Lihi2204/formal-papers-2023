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

public import Papers.arxiv_2309_00353.Defs
public import Papers.arxiv_2309_00353.CantorOptimization
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Lower-Bound Cantor Subset, Fundamental Intervals, and Product Measure

Unified Euclidean-division Cantor subset `F`, fundamental intervals `J_n`, exact length (`J1`,
`J3`, `J4`) and sibling-gap (`gap`) estimates, and pushforward probability measure `μ` via
`Measure.infinitePi` for `E_B` and `E_f(ψ)` (`arXiv:2309.00353`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_00353

open Filter Function GenContFract MeasureTheory Set
open scoped ENNReal Topology

/-! ### Schedule, Block Decomposition, and Large-Digit Bounds -/

/-- Number of full `f(N)`-blocks before each `(i + 1) * f(n_k)` in stage `k` (Euclidean
quotient `(f(n_k) - 1) / f(N)`). -/
def rBlock (d t N : ℕ) (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  (linearGap d t (n k) - 1) / linearGap d t N

theorem rBlock_def (d t N : ℕ) (n : ℕ → ℕ) (k : ℕ) :
    rBlock d t N n k = (linearGap d t (n k) - 1) / linearGap d t N := by rfl

/-- Number of full `f(N)`-blocks between `n_k * f(n_k)` and `f(n_{k+1}) - 1`. -/
def vBlock (d t N : ℕ) (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  (linearGap d t (n (k + 1)) - 1 - n k * linearGap d t (n k)) / linearGap d t N

theorem vBlock_def (d t N : ℕ) (n : ℕ → ℕ) (k : ℕ) :
    vBlock d t N n k =
      (linearGap d t (n (k + 1)) - 1 - n k * linearGap d t (n k)) / linearGap d t N := by rfl

/-- End index `m_k = n_k * f(n_k) + v_k * f(N)` of the trailing `𝒰`-blocks in stage `k`. -/
def mEnd (d t N : ℕ) (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  n k * linearGap d t (n k) + vBlock d t N n k * linearGap d t N

theorem mEnd_def (d t N : ℕ) (n : ℕ → ℕ) (k : ℕ) :
    mEnd d t N n k = n k * linearGap d t (n k) + vBlock d t N n k * linearGap d t N := by rfl

/-- Lower integer threshold `⌈A_i(n_k)^{n_k}⌉` for the `i`-th large partial quotient in
stage `k`. -/
noncomputable def digitLo (B : ℝ) (d : ℕ) (s : ℝ) (n : ℕ → ℕ) (k i : ℕ) : ℕ :=
  Nat.ceil (optA B d (n k) s i ^ (n k))

theorem digitLo_def (B : ℝ) (d : ℕ) (s : ℝ) (n : ℕ → ℕ) (k i : ℕ) :
    digitLo B d s n k i = Nat.ceil (optA B d (n k) s i ^ (n k)) := by rfl

/-- Upper integer threshold `⌊2 * A_i(n_k)^{n_k}⌋` for the `i`-th large partial quotient in stage
`k`. -/
noncomputable def digitHi (B : ℝ) (d : ℕ) (s : ℝ) (n : ℕ → ℕ) (k i : ℕ) : ℕ :=
  Nat.floor (2 * optA B d (n k) s i ^ (n k))

theorem digitHi_def (B : ℝ) (d : ℕ) (s : ℝ) (n : ℕ → ℕ) (k i : ℕ) :
    digitHi B d s n k i = Nat.floor (2 * optA B d (n k) s i ^ (n k)) := by rfl

theorem one_le_digitLo {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {n : ℕ → ℕ} {k : ℕ} (hn : 1 ≤ n k) (i : ℕ) :
    1 ≤ digitLo B d s n k i := by
  rw [digitLo_def, Nat.one_le_ceil_iff]
  exact pow_pos (lt_of_lt_of_le zero_lt_one (one_le_optA hB d hn hs0 hs1 i)) _

theorem two_le_digitLo {B : ℝ} (hB : 1 < B) {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {n : ℕ → ℕ} {k : ℕ} (hn : 1 ≤ n k) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n k) :
    2 ≤ digitLo B d s n k i := by
  have hdn : 1 ≤ d * n k := Nat.mul_pos hd hn
  have hpow : 1 < B ^ (d * n k) := one_lt_pow₀ hB (by omega)
  have hexp : 0 < hRec s (n k) / s := div_pos (hRec_pos hs0 hs1 hn) hs0
  have hA1 : 1 < optA B d (n k) s 1 := by
    rw [optA_apply, Nat.sub_self, optAlpha_zero, div_one, optAlpha_of_one_le B d (n k) s le_rfl,
      hRec_one]
    exact Real.one_lt_rpow hpow hexp
  have hAi : 1 < optA B d (n k) s i :=
    hA1.trans_le (optA_mono hB.le d hn hs0 hs1 le_rfl hi1 hin)
  have hpow_gt : 1 < optA B d (n k) s i ^ (n k) := one_lt_pow₀ hAi (by omega)
  rw [digitLo_def]
  exact Nat.lt_ceil.mpr (by simpa using hpow_gt)

theorem digitLo_le_digitHi {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {n : ℕ → ℕ} {k : ℕ} (hn : 1 ≤ n k) (i : ℕ) :
    digitLo B d s n k i ≤ digitHi B d s n k i := by
  set x : ℝ := optA B d (n k) s i ^ (n k)
  have hx1 : 1 ≤ x := one_le_pow₀ (one_le_optA hB d hn hs0 hs1 i)
  have hlt : (digitLo B d s n k i : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hle : (digitLo B d s n k i : ℝ) ≤ 2 * x := by linarith
  exact Nat.le_floor hle

theorem digitHi_add_one_sub_digitLo_ge {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {n : ℕ → ℕ} {k : ℕ} (hn : 1 ≤ n k) (i : ℕ) :
    optA B d (n k) s i ^ (n k) / 2 ≤
      (digitHi B d s n k i + 1 - digitLo B d s n k i : ℝ) := by
  set x : ℝ := optA B d (n k) s i ^ (n k)
  have hx1 : 1 ≤ x := one_le_pow₀ (one_le_optA hB d hn hs0 hs1 i)
  have hlo_le_hi : digitLo B d s n k i ≤ digitHi B d s n k i :=
    digitLo_le_digitHi hB d hs0 hs1 hn i
  by_cases hx2 : x < 2
  · have hnat : 1 ≤ digitHi B d s n k i + 1 - digitLo B d s n k i := by omega
    have hreal : (1 : ℝ) ≤ ((digitHi B d s n k i + 1 - digitLo B d s n k i : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hreal
    linarith
  · push Not at hx2
    have hlo_lt : (digitLo B d s n k i : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    have hhi_gt : 2 * x < (digitHi B d s n k i : ℝ) + 1 := Nat.lt_floor_add_one (2 * x)
    linarith

theorem digitHi_add_one_sub_digitLo_le {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {n : ℕ → ℕ} {k : ℕ} (hn : 1 ≤ n k) (i : ℕ) :
    (digitHi B d s n k i + 1 - digitLo B d s n k i : ℝ) ≤
      2 * optA B d (n k) s i ^ (n k) := by
  set x : ℝ := optA B d (n k) s i ^ (n k)
  have hx1 : 1 ≤ x := one_le_pow₀ (one_le_optA hB d hn hs0 hs1 i)
  have hlo : x ≤ digitLo B d s n k i := Nat.le_ceil x
  have hhi : (digitHi B d s n k i : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  linarith

/-- Admissibility of a Cantor schedule `n : ℕ → ℕ` for linear gap `f(m) = d * m + t`. -/
def IsValidSchedule (d t : ℕ) (n : ℕ → ℕ) : Prop :=
  n 0 = 0 ∧ ∀ k, 1 ≤ k → 1 ≤ n k ∧ n k * linearGap d t (n k) < linearGap d t (n (k + 1)) - 1

theorem isValidSchedule_iff (d t : ℕ) (n : ℕ → ℕ) :
    IsValidSchedule d t n ↔
      n 0 = 0 ∧ ∀ k, 1 ≤ k → 1 ≤ n k ∧
        n k * linearGap d t (n k) < linearGap d t (n (k + 1)) - 1 := by rfl

theorem IsValidSchedule.zero_eq {d t : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n) : n 0 = 0 :=
  h.1

theorem IsValidSchedule.one_le {d t : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n) {k : ℕ}
    (hk : 1 ≤ k) : 1 ≤ n k :=
  (h.2 k hk).1

theorem IsValidSchedule.mul_linearGap_lt {d t : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {k : ℕ} (hk : 1 ≤ k) :
    n k * linearGap d t (n k) < linearGap d t (n (k + 1)) - 1 :=
  (h.2 k hk).2

theorem IsValidSchedule.linearGap_strictMono {d t : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ}
    (h : IsValidSchedule d t n) {k : ℕ} (hk : 1 ≤ k) :
    linearGap d t (n k) < linearGap d t (n (k + 1)) := by
  have h1 : 1 ≤ linearGap d t (n k) := one_le_linearGap hd t (h.one_le hk)
  have h2 : linearGap d t (n k) ≤ n k * linearGap d t (n k) :=
    Nat.le_mul_of_pos_left _ (h.one_le hk)
  have h3 := h.mul_linearGap_lt hk
  omega

theorem IsValidSchedule.mEnd_le {d t N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {k : ℕ} (hk : 1 ≤ k) :
    mEnd d t N n k ≤ linearGap d t (n (k + 1)) - 1 := by
  rw [mEnd_def, vBlock_def]
  have hmul : n k * linearGap d t (n k) ≤ linearGap d t (n (k + 1)) - 1 :=
    (h.mul_linearGap_lt hk).le
  have hdiv := Nat.div_mul_le_self (linearGap d t (n (k + 1)) - 1 - n k * linearGap d t (n k))
    (linearGap d t N)
  omega

theorem IsValidSchedule.le_linearGap {d t : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ}
    (h : IsValidSchedule d t n) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ linearGap d t (n k) := by
  induction k, hk using Nat.le_induction with
  | base => exact one_le_linearGap hd t (h.one_le le_rfl)
  | succ m hm ih =>
    have hlt := h.linearGap_strictMono hd hm
    omega

/-- Starting CF index of stage `k ≥ 1`: `1` for `k = 1`, `f(n_k)` for `k ≥ 2`. -/
def stageStart (d t : ℕ) (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k ≤ 1 then 1 else linearGap d t (n k)

theorem stageStart_one (d t : ℕ) (n : ℕ → ℕ) : stageStart d t n 1 = 1 := by
  simp [stageStart]

theorem stageStart_of_two_le (d t : ℕ) (n : ℕ → ℕ) {k : ℕ} (hk : 2 ≤ k) :
    stageStart d t n k = linearGap d t (n k) := by
  rw [stageStart, ite_eq_right_iff.mpr (by omega)]

theorem IsValidSchedule.stageStart_lt_linearGap_succ {d t : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ}
    (h : IsValidSchedule d t n) {k : ℕ} (hk : 1 ≤ k) :
    stageStart d t n k < linearGap d t (n (k + 1)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [stageStart_one]
    have h1 := one_le_linearGap hd t (h.one_le le_rfl)
    exact lt_of_le_of_lt h1 (h.linearGap_strictMono hd le_rfl)
  · rw [stageStart_of_two_le d t n hk2]
    exact h.linearGap_strictMono hd hk

private def findStageAux (d t : ℕ) (n : ℕ → ℕ) (idx : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k =>
    if idx < linearGap d t (n (k + 1)) then k else findStageAux d t n idx fuel (k + 1)

/-- Stage index `k ≥ 1` containing CF coordinate `idx ≥ 1`. -/
def stageOfIndex (d t : ℕ) (n : ℕ → ℕ) (idx : ℕ) : ℕ :=
  findStageAux d t n idx (idx + 1) 1

private lemma findStageAux_spec {d t : ℕ} {n : ℕ → ℕ} (idx fuel k : ℕ)
    (hk : 1 ≤ k) (hlow : ∀ m, 1 ≤ m → m < k → linearGap d t (n (m + 1)) ≤ idx)
    (hex : ∃ m, k ≤ m ∧ m ≤ k + fuel ∧ idx < linearGap d t (n (m + 1))) :
    1 ≤ findStageAux d t n idx fuel k ∧
      (∀ m, 1 ≤ m → m < findStageAux d t n idx fuel k → linearGap d t (n (m + 1)) ≤ idx) ∧
      idx < linearGap d t (n (findStageAux d t n idx fuel k + 1)) := by
  induction fuel generalizing k with
  | zero =>
    obtain ⟨m, hkm, hmk, hm⟩ := hex
    have : m = k := by omega
    subst this
    exact ⟨hk, hlow, hm⟩
  | succ fuel ih =>
    rw [findStageAux]
    split_ifs with hlt
    · exact ⟨hk, hlow, hlt⟩
    · refine ih (k + 1) (by omega) (fun m hm1 hmk1 ↦ ?_) ?_
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hmk1) with hlt' | rfl
        · exact hlow m hm1 hlt'
        · exact Nat.le_of_not_lt hlt
      · obtain ⟨m, hkm, hmkf, hm⟩ := hex
        have hne : m ≠ k := fun heq ↦ hlt (heq ▸ hm)
        exact ⟨m, by omega, by omega, hm⟩

theorem IsValidSchedule.linearGap_mono {d t : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ}
    (h : IsValidSchedule d t n) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    linearGap d t (n a) ≤ linearGap d t (n b) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ c hc ih => exact ih.trans (h.linearGap_strictMono hd (ha.trans hc)).le

theorem stageOfIndex_spec {d t : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {idx : ℕ} (hidx : 1 ≤ idx) :
    1 ≤ stageOfIndex d t n idx ∧
      stageStart d t n (stageOfIndex d t n idx) ≤ idx ∧
      idx < linearGap d t (n (stageOfIndex d t n idx + 1)) := by
  have hex : ∃ m, 1 ≤ m ∧ m ≤ 1 + (idx + 1) ∧ idx < linearGap d t (n (m + 1)) :=
    ⟨idx + 1, by omega, by omega, lt_of_lt_of_le (by omega) (h.le_linearGap hd (by omega))⟩
  obtain ⟨hk1, hlow, hlt⟩ := findStageAux_spec idx (idx + 1) 1 le_rfl (fun _ _ _ ↦ by omega) hex
  change 1 ≤ stageOfIndex d t n idx at hk1
  change ∀ m, 1 ≤ m → m < stageOfIndex d t n idx → linearGap d t (n (m + 1)) ≤ idx at hlow
  change idx < linearGap d t (n (stageOfIndex d t n idx + 1)) at hlt
  refine ⟨hk1, ?_, hlt⟩
  rcases eq_or_lt_of_le hk1 with hk1' | hk2
  · rw [← hk1', stageStart_one]; exact hidx
  · rw [stageStart_of_two_le d t n hk2]
    simpa [show stageOfIndex d t n idx - 1 + 1 = stageOfIndex d t n idx by omega] using
      hlow (stageOfIndex d t n idx - 1) (by omega) (by omega)

theorem stageOfIndex_eq_iff {d t : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {idx k : ℕ} (hidx : 1 ≤ idx) (hk : 1 ≤ k) :
    stageOfIndex d t n idx = k ↔
      stageStart d t n k ≤ idx ∧ idx < linearGap d t (n (k + 1)) := by
  constructor
  · rintro rfl
    have hsp := stageOfIndex_spec hd h hidx
    exact ⟨hsp.2.1, hsp.2.2⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨hs1, hs_lo, hs_hi⟩ := stageOfIndex_spec hd h hidx
    set s := stageOfIndex d t n idx
    rcases lt_trichotomy s k with hlt | heq | hgt
    · have hle : linearGap d t (n (s + 1)) ≤ stageStart d t n k := by
        have hk2 : 2 ≤ k := by omega
        rw [stageStart_of_two_le d t n hk2]
        exact h.linearGap_mono hd (by omega) (by omega)
      omega
    · exact heq
    · have hle : linearGap d t (n (k + 1)) ≤ stageStart d t n s := by
        have hs2 : 2 ≤ s := by omega
        rw [stageStart_of_two_le d t n hs2]
        exact h.linearGap_mono hd (by omega) (by omega)
      omega

/-- Classification of a `1`-indexed partial quotient position `idx ≥ 1`. -/
inductive IndexKind where
  | largeDigit (k i : ℕ)
  | uBlock (step pos : ℕ)
  | pad2
  deriving DecidableEq

/-- Number of `𝒰`-blocks in stage `k ≥ 1`. -/
def stageUBlocks (d t N : ℕ) (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  (if k = 1 then n 1 else n k - 1) * rBlock d t N n k + vBlock d t N n k

/-- Total number of random steps (`𝒰`-blocks plus large-digit singletons) in stage `k ≥ 1`. -/
def stageSteps (d t N : ℕ) (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else stageUBlocks d t N n k + n k

theorem stageSteps_def (d t N : ℕ) (n : ℕ → ℕ) (k : ℕ) :
    stageSteps d t N n k = if k = 0 then 0 else stageUBlocks d t N n k + n k := by rfl

/-- Cumulative count of random steps in stages `1, …, k - 1`. -/
def cumSteps (d t N : ℕ) (n : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cumSteps d t N n k + stageSteps d t N n k

@[simp]
theorem cumSteps_zero (d t N : ℕ) (n : ℕ → ℕ) : cumSteps d t N n 0 = 0 := by rfl

@[simp]
theorem cumSteps_one (d t N : ℕ) (n : ℕ → ℕ) : cumSteps d t N n 1 = 0 := by
  simp [cumSteps, stageSteps]

theorem cumSteps_succ (d t N : ℕ) (n : ℕ → ℕ) (k : ℕ) :
    cumSteps d t N n (k + 1) = cumSteps d t N n k + stageSteps d t N n k := by rfl

theorem cumSteps_le_self {d t N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n) (k : ℕ) :
    k ≤ cumSteps d t N n (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [cumSteps_succ]
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hst : 1 ≤ stageSteps d t N n (m + 1) := by
      rw [stageSteps, ite_eq_right_iff.mpr (by omega)]
      have := h.one_le hm1
      omega
    omega

theorem cumSteps_mono {d t N : ℕ} {n : ℕ → ℕ} : Monotone (cumSteps d t N n) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [cumSteps_succ]; omega

/-- Number of initial `𝒰`-blocks in stage `k` before `1 * f(n_k)` (`r_1` if `k = 1`, `0` else). -/
def firstUCount (d t N : ℕ) (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 1 then rBlock d t N n 1 else 0

theorem firstUCount_def (d t N : ℕ) (n : ℕ → ℕ) (k : ℕ) :
    firstUCount d t N n k = if k = 1 then rBlock d t N n 1 else 0 := by rfl

theorem stageSteps_eq_expanded (d t N : ℕ) (n : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (h : IsValidSchedule d t n) :
    stageSteps d t N n k =
      firstUCount d t N n k + 1 + (n k - 1) * (rBlock d t N n k + 1) + vBlock d t N n k := by
  have hnk := h.one_le hk
  rw [stageSteps, ite_eq_right_iff.mpr (by omega), stageUBlocks, firstUCount]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [↓reduceIte]
    have hmul : n 1 * rBlock d t N n 1 = rBlock d t N n 1 + (n 1 - 1) * rBlock d t N n 1 := by
      calc n 1 * rBlock d t N n 1 = (1 + (n 1 - 1)) * rBlock d t N n 1 := by congr 1; omega
      _ = rBlock d t N n 1 + (n 1 - 1) * rBlock d t N n 1 := by ring
    have hmul2 : (n 1 - 1) * (rBlock d t N n 1 + 1) =
        (n 1 - 1) * rBlock d t N n 1 + (n 1 - 1) := by ring
    omega
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    have hmul2 : (n k - 1) * (rBlock d t N n k + 1) =
        (n k - 1) * rBlock d t N n k + (n k - 1) := by ring
    omega

/-- Classify CF coordinate `idx ≥ 1` into large digit, `(step, pos)` in a `𝒰`-block, or
`2`-pad. -/
def classifyIndex (d t N : ℕ) (n : ℕ → ℕ) (idx : ℕ) : IndexKind :=
  if idx = 0 then .pad2
  else
    let k := stageOfIndex d t n idx
    let fk := linearGap d t (n k)
    let fN := linearGap d t N
    let base := cumSteps d t N n k
    let fu := firstUCount d t N n k
    let rk := rBlock d t N n k
    if idx ≤ n k * fk then
      let i := idx / fk
      let rem := idx % fk
      if rem = 0 then
        .largeDigit k i
      else if rem ≤ rk * fN then
        let blk := (rem - 1) / fN
        let pos := (rem - 1) % fN
        if i = 0 then .uBlock (base + blk) pos
        else .uBlock (base + fu + 1 + (i - 1) * (rk + 1) + blk) pos
      else .pad2
    else if idx ≤ mEnd d t N n k then
      let rem := idx - n k * fk
      let blk := (rem - 1) / fN
      let pos := (rem - 1) % fN
      .uBlock (base + fu + 1 + (n k - 1) * (rk + 1) + blk) pos
    else .pad2

/-- Classification of random step `p : ℕ` (`uBlock` at `startIdx`, or `largeDigit k i`). -/
inductive StepSpec where
  | uBlock (startIdx : ℕ)
  | largeDigit (k i : ℕ)
  deriving DecidableEq

private def findStepStageAux (d t N : ℕ) (n : ℕ → ℕ) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k =>
    if p < cumSteps d t N n (k + 1) then k else findStepStageAux d t N n p fuel (k + 1)

/-- Stage index `k ≥ 1` containing random step `p : ℕ`. -/
def stageOfStep (d t N : ℕ) (n : ℕ → ℕ) (p : ℕ) : ℕ :=
  findStepStageAux d t N n p (p + 1) 1

private lemma findStepStageAux_spec {d t N : ℕ} {n : ℕ → ℕ} (p fuel k : ℕ)
    (hk : 1 ≤ k) (hlow : ∀ m, 1 ≤ m → m < k → cumSteps d t N n (m + 1) ≤ p)
    (hex : ∃ m, k ≤ m ∧ m ≤ k + fuel ∧ p < cumSteps d t N n (m + 1)) :
    1 ≤ findStepStageAux d t N n p fuel k ∧
      (∀ m, 1 ≤ m → m < findStepStageAux d t N n p fuel k → cumSteps d t N n (m + 1) ≤ p) ∧
      p < cumSteps d t N n (findStepStageAux d t N n p fuel k + 1) := by
  induction fuel generalizing k with
  | zero =>
    obtain ⟨m, hkm, hmk, hm⟩ := hex
    have : m = k := by omega
    subst this
    exact ⟨hk, hlow, hm⟩
  | succ fuel ih =>
    rw [findStepStageAux]
    split_ifs with hlt
    · exact ⟨hk, hlow, hlt⟩
    · refine ih (k + 1) (by omega) (fun m hm1 hmk1 ↦ ?_) ?_
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hmk1) with hlt' | rfl
        · exact hlow m hm1 hlt'
        · exact Nat.le_of_not_lt hlt
      · obtain ⟨m, hkm, hmkf, hm⟩ := hex
        have hne : m ≠ k := fun heq ↦ hlt (heq ▸ hm)
        exact ⟨m, by omega, by omega, hm⟩

theorem stageOfStep_spec {d t N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n) (p : ℕ) :
    1 ≤ stageOfStep d t N n p ∧
      cumSteps d t N n (stageOfStep d t N n p) ≤ p ∧
      p < cumSteps d t N n (stageOfStep d t N n p + 1) := by
  have hex : ∃ m, 1 ≤ m ∧ m ≤ 1 + (p + 1) ∧ p < cumSteps d t N n (m + 1) :=
    ⟨p + 1, by omega, by omega, lt_of_lt_of_le (by omega) (cumSteps_le_self h (p + 1))⟩
  obtain ⟨hk1, hlow, hlt⟩ :=
    findStepStageAux_spec p (p + 1) 1 le_rfl (fun _ _ _ ↦ by omega) hex
  change 1 ≤ stageOfStep d t N n p at hk1
  change ∀ m, 1 ≤ m → m < stageOfStep d t N n p → cumSteps d t N n (m + 1) ≤ p at hlow
  change p < cumSteps d t N n (stageOfStep d t N n p + 1) at hlt
  refine ⟨hk1, ?_, hlt⟩
  rcases eq_or_lt_of_le hk1 with hk1' | hk2
  · rw [← hk1', cumSteps_one]; exact Nat.zero_le p
  · simpa [show stageOfStep d t N n p - 1 + 1 = stageOfStep d t N n p by omega] using
      hlow (stageOfStep d t N n p - 1) (by omega) (by omega)

theorem stageOfStep_eq_iff {d t N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n) {p k : ℕ}
    (hk : 1 ≤ k) :
    stageOfStep d t N n p = k ↔
      cumSteps d t N n k ≤ p ∧ p < cumSteps d t N n (k + 1) := by
  constructor
  · rintro rfl
    exact ⟨(stageOfStep_spec h p).2.1, (stageOfStep_spec h p).2.2⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨hs1, hs_lo, hs_hi⟩ := stageOfStep_spec h p
    set s := stageOfStep d t N n p
    rcases lt_trichotomy s k with hlt | heq | hgt
    · have := cumSteps_mono (d := d) (t := t) (N := N) (n := n) (by omega : s + 1 ≤ k)
      omega
    · exact heq
    · have := cumSteps_mono (d := d) (t := t) (N := N) (n := n) (by omega : k + 1 ≤ s)
      omega

/-- Decode random step `p : ℕ` into its CF block start index or large-digit coordinates
`(k, i)`. -/
def stepSpec (d t N : ℕ) (n : ℕ → ℕ) (p : ℕ) : StepSpec :=
  let k := stageOfStep d t N n p
  let q := p - cumSteps d t N n k
  let fu := firstUCount d t N n k
  let rk := rBlock d t N n k
  let fk := linearGap d t (n k)
  let fN := linearGap d t N
  if q < fu then .uBlock (q * fN)
  else if q = fu then .largeDigit k 1
  else if q < fu + 1 + (n k - 1) * (rk + 1) then
    let u := q - (fu + 1)
    let m := u / (rk + 1)
    let rem := u % (rk + 1)
    if rem < rk then .uBlock ((m + 1) * fk + rem * fN)
    else .largeDigit k (m + 2)
  else
    let tIdx := q - (fu + 1 + (n k - 1) * (rk + 1))
    .uBlock (n k * fk + tIdx * fN)

theorem stepSpec_def (d t N : ℕ) (n : ℕ → ℕ) (p : ℕ) :
    stepSpec d t N n p =
      let k := stageOfStep d t N n p
      let q := p - cumSteps d t N n k
      let fu := firstUCount d t N n k
      let rk := rBlock d t N n k
      let fk := linearGap d t (n k)
      let fN := linearGap d t N
      if q < fu then .uBlock (q * fN)
      else if q = fu then .largeDigit k 1
      else if q < fu + 1 + (n k - 1) * (rk + 1) then
        let u := q - (fu + 1)
        let m := u / (rk + 1)
        let rem := u % (rk + 1)
        if rem < rk then .uBlock ((m + 1) * fk + rem * fN)
        else .largeDigit k (m + 2)
      else
        let tIdx := q - (fu + 1 + (n k - 1) * (rk + 1))
        .uBlock (n k * fk + tIdx * fN) := by rfl

/-- Step index of the `i`-th large digit (`1 ≤ i ≤ n_k`) in stage `k ≥ 1`. -/
def largeStepIdx (d t N : ℕ) (n : ℕ → ℕ) (k i : ℕ) : ℕ :=
  cumSteps d t N n k + firstUCount d t N n k +
    if i ≤ 1 then 0 else 1 + (i - 2) * (rBlock d t N n k + 1) + rBlock d t N n k

theorem largeStepIdx_def (d t N : ℕ) (n : ℕ → ℕ) (k i : ℕ) :
    largeStepIdx d t N n k i =
      cumSteps d t N n k + firstUCount d t N n k +
        if i ≤ 1 then 0 else 1 + (i - 2) * (rBlock d t N n k + 1) + rBlock d t N n k := by rfl

/-- Smallest CF coordinate governed by random step `p`. -/
def stepMinIdx (d t N : ℕ) (n : ℕ → ℕ) (p : ℕ) : ℕ :=
  match stepSpec d t N n p with
  | .uBlock base => base + 1
  | .largeDigit k i => i * linearGap d t (n k)

theorem stepMinIdx_def (d t N : ℕ) (n : ℕ → ℕ) (p : ℕ) :
    stepMinIdx d t N n p =
      match stepSpec d t N n p with
      | .uBlock base => base + 1
      | .largeDigit k i => i * linearGap d t (n k) := by rfl

/-- Largest CF coordinate governed by random step `p`. -/
def stepMaxIdx (d t N : ℕ) (n : ℕ → ℕ) (p : ℕ) : ℕ :=
  match stepSpec d t N n p with
  | .uBlock base => base + linearGap d t N
  | .largeDigit k i => i * linearGap d t (n k)

theorem stepMaxIdx_def (d t N : ℕ) (n : ℕ → ℕ) (p : ℕ) :
    stepMaxIdx d t N n p =
      match stepSpec d t N n p with
      | .uBlock base => base + linearGap d t N
      | .largeDigit k i => i * linearGap d t (n k) := by rfl

theorem stepSpec_largeStepIdx {d t N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hin : i ≤ n k) :
    stepSpec d t N n (largeStepIdx d t N n k i) = .largeDigit k i := by
  let p := largeStepIdx d t N n k i
  have hnk := h.one_le hk
  have hp_lo : cumSteps d t N n k ≤ p := by dsimp [p, largeStepIdx]; omega
  have hp_hi : p < cumSteps d t N n (k + 1) := by
    rw [cumSteps_succ, stageSteps_eq_expanded d t N n hk h]
    dsimp [p, largeStepIdx]
    split_ifs with hi
    · omega
    · have hmul : (i - 2) * (rBlock d t N n k + 1) + (rBlock d t N n k + 1) ≤
          (n k - 1) * (rBlock d t N n k + 1) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
  have hst : stageOfStep d t N n p = k := (stageOfStep_eq_iff h hk).mpr ⟨hp_lo, hp_hi⟩
  change stepSpec d t N n p = .largeDigit k i
  rw [stepSpec, hst]
  dsimp only
  let q := p - cumSteps d t N n k
  let fu := firstUCount d t N n k
  let rk := rBlock d t N n k
  have hq : q = fu + if i ≤ 1 then 0 else 1 + (i - 2) * (rk + 1) + rk := by
    dsimp [q, p, largeStepIdx, fu, rk]; omega
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · have hq1 : q = fu := by rw [hq]; simp
    dsimp only [q, fu] at hq1
    rw [hq1, ite_eq_right_iff.mpr (by omega)]
    simp only [↓reduceIte]
  · have hqgt : fu < q := by
      rw [hq, ite_eq_right_iff.mpr (by omega)]; omega
    have hqlt : q < fu + 1 + (n k - 1) * (rk + 1) := by
      rw [hq, ite_eq_right_iff.mpr (by omega)]
      have hmul : (i - 2) * (rk + 1) + (rk + 1) ≤ (n k - 1) * (rk + 1) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    dsimp only [q, fu, rk] at hqgt hqlt
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (fun hno ↦ absurd hqlt hno)]
    have hu : q - (fu + 1) = rk + (i - 2) * (rk + 1) := by
      rw [hq, ite_eq_right_iff.mpr (by omega)]; omega
    have hrk : rk < rk + 1 := Nat.lt_succ_self rk
    dsimp only [q, fu, rk] at hu hrk ⊢
    rw [hu, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hrk, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrk, ite_eq_right_iff.mpr (by omega)]
    congr 1; omega

theorem classifyIndex_largeDigit {d t N : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hin : i ≤ n k) :
    classifyIndex d t N n (i * linearGap d t (n k)) = .largeDigit k i := by
  let fk := linearGap d t (n k)
  let idx := i * fk
  have hfk : 1 ≤ fk := one_le_linearGap hd t (h.one_le hk)
  have hidx_pos : 1 ≤ idx := Nat.mul_pos hi1 hfk
  have hlo : stageStart d t n k ≤ idx := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [stageStart_one]; exact hidx_pos
    · rw [stageStart_of_two_le d t n hk2]; exact Nat.le_mul_of_pos_left fk hi1
  have hle : idx ≤ n k * fk := Nat.mul_le_mul_right fk hin
  have hhi : idx < linearGap d t (n (k + 1)) :=
    lt_of_le_of_lt hle (lt_of_lt_of_le (h.mul_linearGap_lt hk) (Nat.sub_le _ _))
  have hst : stageOfIndex d t n idx = k := (stageOfIndex_eq_iff hd h hidx_pos hk).mpr ⟨hlo, hhi⟩
  have hdiv : idx / fk = i := Nat.mul_div_cancel i hfk
  have hmod : idx % fk = 0 := Nat.mul_mod_left i fk
  dsimp only [fk] at hle hdiv hmod
  change classifyIndex d t N n idx = .largeDigit k i
  rw [classifyIndex]
  dsimp only
  rw [hst]
  simp only [show idx ≠ 0 by omega, ↓reduceIte, hle, hmod, hdiv]

theorem classifyIndex_uBlock_of_stepSpec {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) {p base : ℕ}
    (hp : stepSpec d t N n p = .uBlock base) (pos : Fin (linearGap d t N)) :
    classifyIndex d t N n (base + pos.1 + 1) = .uBlock p pos.1 := by
  obtain ⟨hk, hp_lo, hp_hi⟩ := stageOfStep_spec h p
  rw [stepSpec] at hp
  dsimp only at hp
  let k := stageOfStep d t N n p
  let q := p - cumSteps d t N n k
  let fu := firstUCount d t N n k
  let rk := rBlock d t N n k
  let fk := linearGap d t (n k)
  let fN := linearGap d t N
  have hfk : 1 ≤ fk := one_le_linearGap hd t (h.one_le hk)
  have hfN : 1 ≤ fN := one_le_linearGap hd t hN
  have hnk : 1 ≤ n k := h.one_le hk
  have hrk_mul : rk * fN ≤ fk - 1 := Nat.div_mul_le_self (fk - 1) fN
  have hst_exp : q < fu + 1 + (n k - 1) * (rk + 1) + vBlock d t N n k := by
    have hp_hi' : p < cumSteps d t N n k + stageSteps d t N n k := by
      simpa [cumSteps_succ] using hp_hi
    rw [stageSteps_eq_expanded d t N n hk h] at hp_hi'
    change p < cumSteps d t N n k + (fu + 1 + (n k - 1) * (rk + 1) + vBlock d t N n k) at hp_hi'
    have hp_lo' : cumSteps d t N n k ≤ p := hp_lo
    dsimp only [q]
    omega
  by_cases hq1 : q < fu
  · rw [ite_eq_left hq1] at hp
    cases hp
    have hk1 : k = 1 := by
      by_contra hne
      have hfu0 : fu = 0 := by simp [fu, firstUCount, hne]
      omega
    have hrk1 : 1 ≤ rk := by
      have hfu_eq : fu = rk := by simp [fu, firstUCount, hk1, rk]
      omega
    let idx := q * fN + pos.1 + 1
    have hidx_pos : 1 ≤ idx := by dsimp [idx]; omega
    have hidx_le : idx ≤ rk * fN := by
      have hqle : q ≤ rk - 1 := by
        have hfu_eq : fu = rk := by simp [fu, firstUCount, hk1, rk]
        omega
      calc idx = q * fN + pos.1 + 1 := rfl
        _ ≤ (rk - 1) * fN + fN := by
          have := Nat.mul_le_mul_right fN hqle; have := pos.2; dsimp [fN] at *; omega
        _ = (rk - 1 + 1) * fN := by ring
        _ = rk * fN := by congr 1; omega
    have hidx_lt_fk : idx < fk := by omega
    have hidx_lt_succ : idx < linearGap d t (n (k + 1)) :=
      lt_of_lt_of_le hidx_lt_fk
        ((Nat.le_mul_of_pos_left fk hnk).trans (lt_of_lt_of_le (h.mul_linearGap_lt hk)
          (Nat.sub_le _ _)).le)
    have hlo : stageStart d t n k ≤ idx := by rw [hk1, stageStart_one]; exact hidx_pos
    have hst : stageOfIndex d t n idx = k :=
      (stageOfIndex_eq_iff hd h hidx_pos hk).mpr ⟨hlo, hidx_lt_succ⟩
    have hle_nk : idx ≤ n k * fk := (le_of_lt hidx_lt_fk).trans (Nat.le_mul_of_pos_left fk hnk)
    have hblk : (idx - 1) / fN = q := by
      rw [show idx - 1 = pos.1 + fN * q by dsimp [idx]; rw [mul_comm q fN]; omega,
        Nat.add_mul_div_left _ _ hfN, Nat.div_eq_of_lt pos.2, zero_add]
    have hpos_mod : (idx - 1) % fN = pos.1 := by
      rw [show idx - 1 = pos.1 + fN * q by dsimp [idx]; rw [mul_comm q fN]; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt pos.2]
    change classifyIndex d t N n idx = .uBlock p pos.1
    rw [classifyIndex]; dsimp only; rw [hst]
    simp only [show idx ≠ 0 by omega, ↓reduceIte]
    rw [ite_eq_left hle_nk, Nat.mod_eq_of_lt hidx_lt_fk, ite_eq_right (by omega : idx ≠ 0),
      ite_eq_left hidx_le, Nat.div_eq_of_lt hidx_lt_fk, ite_eq_left rfl]
    dsimp only [fN] at hblk hpos_mod
    rw [hblk, hpos_mod]
    congr 1
    have hp_lo' : cumSteps d t N n k ≤ p := hp_lo
    dsimp only [q]
    omega
  · rw [ite_eq_right hq1] at hp
    by_cases hq2 : q = fu
    · rw [ite_eq_left hq2] at hp; cases hp
    · rw [ite_eq_right hq2] at hp
      by_cases hq3 : q < fu + 1 + (n k - 1) * (rk + 1)
      · rw [ite_eq_left hq3] at hp
        let u := q - (fu + 1)
        let m := u / (rk + 1)
        let rem := u % (rk + 1)
        by_cases hrem : rem < rk
        · rw [ite_eq_left hrem] at hp
          cases hp
          have hm_lt : m < n k - 1 :=
            Nat.div_lt_of_lt_mul (by dsimp [m, u]; rw [mul_comm]; omega)
          let remIdx := rem * fN + pos.1 + 1
          have hremIdx_le : remIdx ≤ rk * fN := by
            have hrm : rem ≤ rk - 1 := by omega
            calc remIdx = rem * fN + pos.1 + 1 := rfl
              _ ≤ (rk - 1) * fN + fN := by
                have := Nat.mul_le_mul_right fN hrm; have := pos.2; dsimp [fN] at *; omega
              _ = (rk - 1 + 1) * fN := by ring
              _ = rk * fN := by congr 1; omega
          have hremIdx_lt : remIdx < fk := by omega
          let idx := (m + 1) * fk + remIdx
          have hidx_pos : 1 ≤ idx := by dsimp [idx, remIdx]; omega
          have hlo : stageStart d t n k ≤ idx := by
            rcases eq_or_lt_of_le hk with hk1 | hk2
            · have hk1' : k = 1 := hk1.symm
              rw [hk1', stageStart_one]; exact hidx_pos
            · rw [stageStart_of_two_le d t n hk2]
              exact (Nat.le_mul_of_pos_left fk (Nat.succ_pos m)).trans (Nat.le_add_right _ _)
          have hidx_le_nk : idx ≤ n k * fk := by
            have h1 : (m + 1 + 1) * fk ≤ n k * fk := Nat.mul_le_mul_right fk (by omega)
            rw [Nat.succ_mul] at h1
            dsimp [idx]; omega
          have hidx_lt_succ : idx < linearGap d t (n (k + 1)) :=
            lt_of_le_of_lt hidx_le_nk (lt_of_lt_of_le (h.mul_linearGap_lt hk) (Nat.sub_le _ _))
          have hst : stageOfIndex d t n idx = k :=
            (stageOfIndex_eq_iff hd h hidx_pos hk).mpr ⟨hlo, hidx_lt_succ⟩
          have hdiv : idx / fk = m + 1 := by
            rw [show idx = remIdx + fk * (m + 1) by dsimp [idx]; rw [add_comm, mul_comm],
              Nat.add_mul_div_left _ _ hfk, Nat.div_eq_of_lt hremIdx_lt, zero_add]
          have hmod : idx % fk = remIdx := by
            rw [show idx = remIdx + fk * (m + 1) by dsimp [idx]; rw [add_comm, mul_comm],
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hremIdx_lt]
          have hblk : (remIdx - 1) / fN = rem := by
            rw [show remIdx - 1 = pos.1 + fN * rem by
              dsimp [remIdx]; rw [mul_comm rem fN]; omega,
              Nat.add_mul_div_left _ _ hfN, Nat.div_eq_of_lt pos.2, zero_add]
          have hpos_mod : (remIdx - 1) % fN = pos.1 := by
            rw [show remIdx - 1 = pos.1 + fN * rem by
              dsimp [remIdx]; rw [mul_comm rem fN]; omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt pos.2]
          change classifyIndex d t N n (((m + 1) * fk + rem * fN) + pos.1 + 1) = .uBlock p pos.1
          rw [show ((m + 1) * fk + rem * fN) + pos.1 + 1 = idx by dsimp [idx, remIdx]; omega]
          rw [classifyIndex]; dsimp only; rw [hst]
          simp only [show idx ≠ 0 by omega, ↓reduceIte]
          rw [ite_eq_left hidx_le_nk, hmod, ite_eq_right (by dsimp [remIdx]; omega),
            ite_eq_left hremIdx_le, hdiv, ite_eq_right (Nat.succ_ne_zero m)]
          dsimp only [fN] at hblk hpos_mod
          rw [hblk, hpos_mod, Nat.add_sub_cancel]
          have hu_eq : m * (rk + 1) + rem = u := by
            dsimp [m, rem]; rw [mul_comm]; exact Nat.div_add_mod u (rk + 1)
          congr 1
          dsimp only [rk] at hu_eq
          rw [add_assoc (cumSteps d t N n k + firstUCount d t N n k + 1), hu_eq]
          have hp_lo' : cumSteps d t N n k ≤ p := hp_lo
          dsimp only [u, q, fu] at hq1 hq2 ⊢
          omega
        · rw [ite_eq_right hrem] at hp; cases hp
      · rw [ite_eq_right hq3] at hp
        cases hp
        let tIdx := q - (fu + 1 + (n k - 1) * (rk + 1))
        have ht_lt : tIdx < vBlock d t N n k := by dsimp [tIdx]; omega
        let rem := tIdx * fN + pos.1 + 1
        let idx := n k * fk + rem
        have hidx_pos : 1 ≤ idx := by dsimp [idx, rem]; omega
        have hlo : stageStart d t n k ≤ idx := by
          rcases eq_or_lt_of_le hk with hk1 | hk2
          · have hk1' : k = 1 := hk1.symm
            rw [hk1', stageStart_one]; exact hidx_pos
          · rw [stageStart_of_two_le d t n hk2]
            exact (Nat.le_mul_of_pos_left fk hnk).trans (Nat.le_add_right _ _)
        have hm_le : idx ≤ mEnd d t N n k := by
          rw [mEnd_def]
          have h1 : (tIdx + 1) * fN ≤ vBlock d t N n k * fN := Nat.mul_le_mul_right fN ht_lt
          rw [Nat.succ_mul] at h1
          have := pos.2
          dsimp [idx, rem, fN, fk] at *; omega
        have hidx_lt_succ : idx < linearGap d t (n (k + 1)) :=
          lt_of_le_of_lt (hm_le.trans (h.mEnd_le hk))
            (by have := one_le_linearGap hd t (h.one_le (by omega : 1 ≤ k + 1)); omega)
        have hst : stageOfIndex d t n idx = k :=
          (stageOfIndex_eq_iff hd h hidx_pos hk).mpr ⟨hlo, hidx_lt_succ⟩
        have hrem_sub : idx - n k * fk = rem := by dsimp [idx]; omega
        have hblk : (rem - 1) / fN = tIdx := by
          rw [show rem - 1 = pos.1 + fN * tIdx by
            dsimp [rem]; rw [mul_comm tIdx fN]; omega,
            Nat.add_mul_div_left _ _ hfN, Nat.div_eq_of_lt pos.2, zero_add]
        have hpos_mod : (rem - 1) % fN = pos.1 := by
          rw [show rem - 1 = pos.1 + fN * tIdx by
            dsimp [rem]; rw [mul_comm tIdx fN]; omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt pos.2]
        have hnot_le : ¬(idx ≤ n k * fk) := by dsimp [idx, rem]; omega
        change classifyIndex d t N n ((n k * fk + tIdx * fN) + pos.1 + 1) = .uBlock p pos.1
        rw [show (n k * fk + tIdx * fN) + pos.1 + 1 = idx by dsimp [idx, rem]; omega]
        rw [classifyIndex]; dsimp only; rw [hst]
        simp only [show idx ≠ 0 by omega, ↓reduceIte]
        rw [ite_eq_right hnot_le, ite_eq_left hm_le, hrem_sub]
        dsimp only [fN] at hblk hpos_mod
        rw [hblk, hpos_mod]
        congr 1
        have hq_ge : fu + 1 + (n k - 1) * (rk + 1) ≤ q := by omega
        have hp_lo' : cumSteps d t N n k ≤ p := hp_lo
        have hsub : cumSteps d t N n k + firstUCount d t N n k + 1 +
            (n k - 1) * (rBlock d t N n k + 1) +
            (q - (fu + 1 + (n k - 1) * (rk + 1))) =
            cumSteps d t N n k + q := by
          change cumSteps d t N n k + fu + 1 + (n k - 1) * (rk + 1) +
            (q - (fu + 1 + (n k - 1) * (rk + 1))) = cumSteps d t N n k + q
          omega
        rw [hsub]
        dsimp only [q]
        omega

theorem classifyIndex_eq_uBlock_imp {d t N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) {idx p pos : ℕ} (hidx : 1 ≤ idx)
    (hcls : classifyIndex d t N n idx = .uBlock p pos) :
    pos < linearGap d t N ∧ ∃ base, stepSpec d t N n p = .uBlock base ∧ idx = base + pos + 1 := by
  obtain ⟨hk, hlo, hhi⟩ := stageOfIndex_spec hd h hidx
  rw [classifyIndex] at hcls
  dsimp only at hcls
  let k := stageOfIndex d t n idx
  let fk := linearGap d t (n k)
  let fN := linearGap d t N
  let base := cumSteps d t N n k
  let fu := firstUCount d t N n k
  let rk := rBlock d t N n k
  have hfk : 1 ≤ fk := one_le_linearGap hd t (h.one_le hk)
  have hfN : 1 ≤ fN := one_le_linearGap hd t hN
  have hnk : 1 ≤ n k := h.one_le hk
  rw [ite_eq_right (by omega : idx ≠ 0)] at hcls
  by_cases hle1 : idx ≤ n k * fk
  · rw [ite_eq_left hle1] at hcls
    let i := idx / fk
    let rem := idx % fk
    by_cases hrem0 : rem = 0
    · rw [ite_eq_left hrem0] at hcls; cases hcls
    · rw [ite_eq_right hrem0] at hcls
      by_cases hrem_rk : rem ≤ rk * fN
      · rw [ite_eq_left hrem_rk] at hcls
        let blk := (rem - 1) / fN
        have hblk_lt : blk < rk :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
        by_cases hi0 : i = 0
        · rw [ite_eq_left hi0] at hcls
          cases hcls
          have hk1 : k = 1 := by
            by_contra hne
            have hlo' : stageStart d t n k ≤ idx := hlo
            rw [stageStart_of_two_le d t n (by omega)] at hlo'
            have : 1 ≤ idx / fk := Nat.div_pos hlo' hfk
            change 1 ≤ i at this
            omega
          have hp_lo : cumSteps d t N n k ≤ base + blk := by
            dsimp [base]; exact Nat.le_add_right _ _
          have hp_hi : base + blk < cumSteps d t N n (k + 1) := by
            rw [cumSteps_succ, stageSteps_eq_expanded d t N n hk h]
            have hfu1 : fu = rk := by simp [fu, firstUCount, hk1, rk]
            change base + blk < base + (fu + 1 + (n k - 1) * (rk + 1) + vBlock d t N n k)
            omega
          have hst : stageOfStep d t N n (base + blk) = k :=
            (stageOfStep_eq_iff h hk).mpr ⟨hp_lo, hp_hi⟩
          refine ⟨Nat.mod_lt _ hfN, blk * fN, ?_, ?_⟩
          · change stepSpec d t N n (base + blk) = StepSpec.uBlock (blk * fN)
            rw [stepSpec, hst]
            dsimp only
            have hq : base + blk - cumSteps d t N n k = blk := by dsimp [base]; omega
            have hfu1 : firstUCount d t N n k = rk := by simp [firstUCount, hk1, rk]
            dsimp only [base, fu] at hq hfu1
            rw [hq, ite_eq_left (by omega)]
          · have hid_mod : idx = rem := by
              have hdiv := (Nat.div_add_mod idx fk).symm
              change idx = fk * i + rem at hdiv
              rw [hi0, mul_zero, zero_add] at hdiv
              exact hdiv
            have hrem_dec : rem - 1 = fN * blk + (rem - 1) % fN :=
              (Nat.div_add_mod (rem - 1) fN).symm
            have hrem_pos : 1 ≤ rem := Nat.pos_of_ne_zero hrem0
            rw [mul_comm blk fN]
            dsimp only [rem, fk, k, fN] at hid_mod hrem_dec hrem_pos ⊢
            omega
        · rw [ite_eq_right hi0] at hcls
          cases hcls
          have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
          have hi_le : i ≤ n k - 1 := by
            have h1 : fk * i + rem = idx := Nat.div_add_mod idx fk
            have hrem_pos : 1 ≤ rem := Nat.pos_of_ne_zero hrem0
            rw [mul_comm fk i] at h1
            have h2 : i * fk < n k * fk := by omega
            have h3 : i < n k := Nat.lt_of_mul_lt_mul_right h2
            omega
          have hp_lo : cumSteps d t N n k ≤ base + fu + 1 + (i - 1) * (rk + 1) + blk := by
            dsimp only [base]
            rw [add_assoc (cumSteps d t N n k) fu 1,
              add_assoc (cumSteps d t N n k) (fu + 1),
              add_assoc (cumSteps d t N n k)]
            exact Nat.le_add_right _ _
          have hmul : (i - 1) * (rk + 1) + (rk + 1) ≤ (n k - 1) * (rk + 1) := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _
              (by rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hi1]; exact hi_le)
          have hp_hi :
              base + fu + 1 + (i - 1) * (rk + 1) + blk < cumSteps d t N n (k + 1) := by
            rw [cumSteps_succ, stageSteps_eq_expanded d t N n hk h]
            change base + fu + 1 + (i - 1) * (rk + 1) + blk <
              base + (fu + 1 + (n k - 1) * (rk + 1) + vBlock d t N n k)
            calc base + fu + 1 + (i - 1) * (rk + 1) + blk
                < base + fu + 1 + (i - 1) * (rk + 1) + (rk + 1) :=
                  Nat.add_lt_add_left (by omega : blk < rk + 1) _
              _ = base + (fu + 1 + ((i - 1) * (rk + 1) + (rk + 1))) := by ac_rfl
              _ ≤ base + (fu + 1 + (n k - 1) * (rk + 1)) :=
                  Nat.add_le_add_left (Nat.add_le_add_left hmul _) _
              _ ≤ base + (fu + 1 + (n k - 1) * (rk + 1) + vBlock d t N n k) :=
                  Nat.add_le_add_left (Nat.le_add_right _ _) _
          have hst : stageOfStep d t N n (base + fu + 1 + (i - 1) * (rk + 1) + blk) = k :=
            (stageOfStep_eq_iff h hk).mpr ⟨hp_lo, hp_hi⟩
          refine ⟨Nat.mod_lt _ hfN, i * fk + blk * fN, ?_, ?_⟩
          · rw [stepSpec, hst]
            dsimp only
            let q := base + fu + 1 + (i - 1) * (rk + 1) + blk - cumSteps d t N n k
            have hq : q = fu + 1 + (i - 1) * (rk + 1) + blk := by
              dsimp only [q, base]
              rw [add_assoc (cumSteps d t N n k) fu 1,
                add_assoc (cumSteps d t N n k) (fu + 1),
                add_assoc (cumSteps d t N n k), Nat.add_sub_cancel_left]
            have hq_lt : q < fu + 1 + (n k - 1) * (rk + 1) := by
              rw [hq]
              calc fu + 1 + (i - 1) * (rk + 1) + blk
                  < fu + 1 + (i - 1) * (rk + 1) + (rk + 1) :=
                    Nat.add_lt_add_left (by omega : blk < rk + 1) _
                _ = fu + 1 + ((i - 1) * (rk + 1) + (rk + 1)) := by ac_rfl
                _ ≤ fu + 1 + (n k - 1) * (rk + 1) := Nat.add_le_add_left hmul _
            have hu : q - (fu + 1) = blk + (i - 1) * (rk + 1) := by
              rw [hq, add_assoc (fu + 1), Nat.add_sub_cancel_left, add_comm]
            have hq_not_lt : ¬(q < fu) := Nat.not_lt.mpr (by
              rw [hq, add_assoc fu 1, add_assoc fu]; exact Nat.le_add_right _ _)
            have hq_ne : q ≠ fu := Nat.ne_of_gt (by
              rw [hq, add_assoc fu 1, add_assoc fu]
              exact Nat.lt_add_of_pos_right (Nat.zero_lt_one.trans_le
                (by rw [add_assoc]; exact Nat.le_add_right 1 _)))
            change (let k' := k; let q' := q; let fu' := firstUCount d t N n k';
              let rk' := rBlock d t N n k'; let fk' := linearGap d t (n k');
              let fN' := linearGap d t N;
              if q' < fu' then StepSpec.uBlock (q' * fN')
              else if q' = fu' then StepSpec.largeDigit k' 1
              else if q' < fu' + 1 + (n k' - 1) * (rk' + 1) then
                let u := q' - (fu' + 1); let m := u / (rk' + 1); let rem' := u % (rk' + 1);
                if rem' < rk' then StepSpec.uBlock ((m + 1) * fk' + rem' * fN')
                else StepSpec.largeDigit k' (m + 2)
              else
                StepSpec.uBlock
                  (n k' * fk' + (q' - (fu' + 1 + (n k' - 1) * (rk' + 1))) * fN')) =
              StepSpec.uBlock (i * fk + blk * fN)
            dsimp only
            rw [ite_eq_right hq_not_lt, ite_eq_right hq_ne, ite_eq_left hq_lt]
            rw [hu, Nat.add_mul_div_right _ _ (Nat.succ_pos _),
              Nat.div_eq_of_lt (Nat.lt_trans hblk_lt (Nat.lt_succ_self _)), zero_add,
              Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (Nat.lt_trans hblk_lt (Nat.lt_succ_self _)),
              ite_eq_left hblk_lt]
            congr 1; congr 2; rw [Nat.sub_add_cancel hi1]
          · have hid : i * fk + rem = idx := by rw [mul_comm]; exact Nat.div_add_mod idx fk
            have hrem_dec : rem - 1 = fN * blk + (rem - 1) % fN :=
              (Nat.div_add_mod (rem - 1) fN).symm
            have hrem_pos : 1 ≤ rem := Nat.pos_of_ne_zero hrem0
            rw [mul_comm blk fN]
            dsimp only [rem, fk, k, fN] at hid hrem_dec hrem_pos ⊢
            omega
      · rw [ite_eq_right hrem_rk] at hcls; cases hcls
  · rw [ite_eq_right hle1] at hcls
    by_cases hle2 : idx ≤ mEnd d t N n k
    · rw [ite_eq_left hle2] at hcls
      cases hcls
      let rem := idx - n k * fk
      let blk := (rem - 1) / fN
      have hrem_le : rem ≤ vBlock d t N n k * fN := by
        have hm2 := hle2
        rw [mEnd_def] at hm2
        change idx ≤ n k * fk + vBlock d t N n k * fN at hm2
        dsimp [rem]; omega
      have hrem_pos : 1 ≤ rem := by dsimp [rem]; omega
      have hblk_lt : blk < vBlock d t N n k :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have hp_lo : cumSteps d t N n k ≤ base + fu + 1 + (n k - 1) * (rk + 1) + blk := by
        dsimp only [base]
        rw [add_assoc (cumSteps d t N n k) fu 1,
          add_assoc (cumSteps d t N n k) (fu + 1),
          add_assoc (cumSteps d t N n k)]
        exact Nat.le_add_right _ _
      have hp_hi : base + fu + 1 + (n k - 1) * (rk + 1) + blk < cumSteps d t N n (k + 1) := by
        rw [cumSteps_succ, stageSteps_eq_expanded d t N n hk h]
        change base + fu + 1 + (n k - 1) * (rk + 1) + blk <
          base + (fu + 1 + (n k - 1) * (rk + 1) + vBlock d t N n k)
        calc base + fu + 1 + (n k - 1) * (rk + 1) + blk
            = base + (fu + 1 + (n k - 1) * (rk + 1) + blk) := by ac_rfl
          _ < base + (fu + 1 + (n k - 1) * (rk + 1) + vBlock d t N n k) :=
              Nat.add_lt_add_left (Nat.add_lt_add_left hblk_lt _) _
      have hst : stageOfStep d t N n (base + fu + 1 + (n k - 1) * (rk + 1) + blk) = k :=
        (stageOfStep_eq_iff h hk).mpr ⟨hp_lo, hp_hi⟩
      refine ⟨Nat.mod_lt _ hfN, n k * fk + blk * fN, ?_, ?_⟩
      · rw [stepSpec, hst]
        dsimp only
        let q := base + fu + 1 + (n k - 1) * (rk + 1) + blk - cumSteps d t N n k
        have hq : q = fu + 1 + (n k - 1) * (rk + 1) + blk := by
          dsimp only [q, base]
          rw [add_assoc (cumSteps d t N n k) fu 1,
            add_assoc (cumSteps d t N n k) (fu + 1),
            add_assoc (cumSteps d t N n k), Nat.add_sub_cancel_left]
        have hq_not_lt1 : ¬(q < fu) := Nat.not_lt.mpr (by
          rw [hq, add_assoc fu 1, add_assoc fu]; exact Nat.le_add_right _ _)
        have hq_ne : q ≠ fu := Nat.ne_of_gt (by
          rw [hq, add_assoc fu 1, add_assoc fu]
          exact Nat.lt_add_of_pos_right (Nat.zero_lt_one.trans_le
            (by rw [add_assoc]; exact Nat.le_add_right 1 _)))
        have hq_not_lt2 : ¬(q < fu + 1 + (n k - 1) * (rk + 1)) := by
          rw [hq]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
        change (let k' := k; let q' := q; let fu' := firstUCount d t N n k';
          let rk' := rBlock d t N n k'; let fk' := linearGap d t (n k');
          let fN' := linearGap d t N;
          if q' < fu' then StepSpec.uBlock (q' * fN')
          else if q' = fu' then StepSpec.largeDigit k' 1
          else if q' < fu' + 1 + (n k' - 1) * (rk' + 1) then
            let u := q' - (fu' + 1); let m := u / (rk' + 1); let rem' := u % (rk' + 1);
            if rem' < rk' then StepSpec.uBlock ((m + 1) * fk' + rem' * fN')
            else StepSpec.largeDigit k' (m + 2)
          else
            StepSpec.uBlock
              (n k' * fk' + (q' - (fu' + 1 + (n k' - 1) * (rk' + 1))) * fN')) =
          StepSpec.uBlock (n k * fk + blk * fN)
        dsimp only
        rw [ite_eq_right hq_not_lt1, ite_eq_right hq_ne, ite_eq_right hq_not_lt2,
          hq, Nat.add_sub_cancel_left]
      · have hrem_dec : rem - 1 = fN * blk + (rem - 1) % fN :=
          (Nat.div_add_mod (rem - 1) fN).symm
        have h1 : 1 ≤ rem := by dsimp [rem]; omega
        rw [mul_comm blk fN]
        dsimp only [rem, fN, fk, k] at hrem_dec h1 ⊢
        omega
    · rw [ite_eq_right hle2] at hcls; cases hcls

theorem classifyIndex_eq_largeDigit_imp {d t N : ℕ} (hd : 1 ≤ d)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) {idx k i : ℕ} (hidx : 1 ≤ idx)
    (hcls : classifyIndex d t N n idx = .largeDigit k i) :
    1 ≤ k ∧ 1 ≤ i ∧ i ≤ n k ∧ idx = i * linearGap d t (n k) ∧
      stepSpec d t N n (largeStepIdx d t N n k i) = .largeDigit k i := by
  obtain ⟨hk, hlo, hhi⟩ := stageOfIndex_spec hd h hidx
  rw [classifyIndex] at hcls
  dsimp only at hcls
  let k' := stageOfIndex d t n idx
  let fk := linearGap d t (n k')
  have hfk : 1 ≤ fk := one_le_linearGap hd t (h.one_le hk)
  rw [ite_eq_right (by omega : idx ≠ 0)] at hcls
  by_cases hle1 : idx ≤ n k' * fk
  · rw [ite_eq_left hle1] at hcls
    by_cases hrem0 : idx % fk = 0
    · rw [ite_eq_left hrem0] at hcls
      obtain ⟨hk_eq, hi_eq⟩ := IndexKind.largeDigit.inj hcls
      subst hk_eq hi_eq
      have hid : idx = (idx / fk) * fk := by
        have := Nat.div_add_mod idx fk
        rw [hrem0, add_zero, mul_comm] at this
        exact this.symm
      have hi1 : 1 ≤ idx / fk := by
        by_contra hi0
        have hi0' : idx / fk = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hi0)
        rw [hi0', zero_mul] at hid; omega
      have hin : idx / fk ≤ n k' := by
        rw [hid] at hle1; exact Nat.le_of_mul_le_mul_right hle1 hfk
      exact ⟨hk, hi1, hin, hid, stepSpec_largeStepIdx h hk hi1 hin⟩
    · rw [ite_eq_right hrem0] at hcls
      split_ifs at hcls
  · rw [ite_eq_right hle1] at hcls
    split_ifs at hcls

theorem classifyIndex_pad2_mid {d t N : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {k j idx : ℕ} (hk : 1 ≤ k) (hjn : j < n k) (hj0 : j = 0 → k = 1)
    (hlo_idx : j * linearGap d t (n k) + rBlock d t N n k * linearGap d t N < idx)
    (hhi_idx : idx < (j + 1) * linearGap d t (n k)) :
    classifyIndex d t N n idx = .pad2 := by
  set fk := linearGap d t (n k)
  have hfk : 1 ≤ fk := one_le_linearGap hd t (h.one_le hk)
  have hidx1 : 1 ≤ idx := by omega
  have hlo : stageStart d t n k ≤ idx := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [stageStart_one]; exact hidx1
    · rw [stageStart_of_two_le d t n hk2]
      have hj1 : 1 ≤ j := by by_contra hj; have := hj0 (by omega); omega
      exact (Nat.le_mul_of_pos_left fk hj1).trans (by omega)
  have hle_nk : idx ≤ n k * fk :=
    hhi_idx.le.trans (Nat.mul_le_mul_right fk (Nat.succ_le_of_lt hjn))
  have hhi : idx < linearGap d t (n (k + 1)) :=
    lt_of_le_of_lt hle_nk (lt_of_lt_of_le (h.mul_linearGap_lt hk) (Nat.sub_le _ _))
  have hst : stageOfIndex d t n idx = k := (stageOfIndex_eq_iff hd h hidx1 hk).mpr ⟨hlo, hhi⟩
  have hhi_sub : idx - j * fk < fk := by
    have : idx < j * fk + fk := by simpa [Nat.succ_mul] using hhi_idx
    omega
  have hrem_eq : idx % fk = idx - j * fk := by
    have hid_eq : idx = (idx - j * fk) + fk * j := by
      rw [mul_comm fk j, Nat.sub_add_cancel (by omega : j * fk ≤ idx)]
    conv_lhs => rw [hid_eq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhi_sub]
  have hrem0 : idx % fk ≠ 0 := by rw [hrem_eq]; omega
  have hrem_gt : ¬(idx % fk ≤ rBlock d t N n k * linearGap d t N) := by rw [hrem_eq]; omega
  rw [classifyIndex, ite_eq_right (by omega : idx ≠ 0)]; dsimp only
  rw [hst, ite_eq_left hle_nk, ite_eq_right hrem0, ite_eq_right hrem_gt]

theorem classifyIndex_pad2_tail {d t N : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {k idx : ℕ} (hk : 1 ≤ k) (hlo_idx : mEnd d t N n k < idx)
    (hhi_idx : idx < linearGap d t (n (k + 1))) :
    classifyIndex d t N n idx = .pad2 := by
  set fk := linearGap d t (n k)
  have hfk : 1 ≤ fk := one_le_linearGap hd t (h.one_le hk)
  have hnk_le : n k * fk ≤ mEnd d t N n k := by rw [mEnd_def]; exact Nat.le_add_right _ _
  have hidx1 : 1 ≤ idx := (Nat.mul_pos (h.one_le hk) hfk).trans_le (hnk_le.trans hlo_idx.le)
  have hlo : stageStart d t n k ≤ idx := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [stageStart_one]; exact hidx1
    · rw [stageStart_of_two_le d t n hk2]
      exact (Nat.le_mul_of_pos_left fk (h.one_le hk)).trans (hnk_le.trans hlo_idx.le)
  have hst : stageOfIndex d t n idx = k := (stageOfIndex_eq_iff hd h hidx1 hk).mpr ⟨hlo, hhi_idx⟩
  have hnot_le : ¬(idx ≤ n k * linearGap d t (n k)) := by
    change ¬(idx ≤ n k * fk); omega
  rw [classifyIndex, ite_eq_right (by omega : idx ≠ 0)]; dsimp only
  rw [hst, ite_eq_right hnot_le, ite_eq_right (by omega)]

/-- Local constraint on the `idx`-th partial quotient of the lower-bound Cantor set `F`. -/
def stepConstraint (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) (idx b : ℕ) : Prop :=
  match classifyIndex d t N n idx with
  | .largeDigit k i => digitLo B d s n k i ≤ b ∧ b ≤ digitHi B d s n k i
  | .uBlock _ _ => 1 ≤ b ∧ b ≤ M
  | .pad2 => b = 2

theorem stepConstraint_def (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) (idx b : ℕ) :
    stepConstraint d t B s M N n idx b =
      match classifyIndex d t N n idx with
      | .largeDigit k i => digitLo B d s n k i ≤ b ∧ b ≤ digitHi B d s n k i
      | .uBlock _ _ => 1 ≤ b ∧ b ≤ M
      | .pad2 => b = 2 := by rfl

/-- Lower endpoint of admissible digits at coordinate `idx ≥ 1`. -/
noncomputable def stepLo (d t : ℕ) (B s : ℝ) (N : ℕ) (n : ℕ → ℕ) (idx : ℕ) : ℕ :=
  match classifyIndex d t N n idx with
  | .largeDigit k i => digitLo B d s n k i
  | .uBlock _ _ => 1
  | .pad2 => 2

theorem stepLo_def (d t : ℕ) (B s : ℝ) (N : ℕ) (n : ℕ → ℕ) (idx : ℕ) :
    stepLo d t B s N n idx =
      match classifyIndex d t N n idx with
      | .largeDigit k i => digitLo B d s n k i
      | .uBlock _ _ => 1
      | .pad2 => 2 := by rfl

/-- Upper endpoint of admissible digits at coordinate `idx ≥ 1`. -/
noncomputable def stepHi (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) (idx : ℕ) : ℕ :=
  match classifyIndex d t N n idx with
  | .largeDigit k i => digitHi B d s n k i
  | .uBlock _ _ => M
  | .pad2 => 2

theorem stepHi_def (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) (idx : ℕ) :
    stepHi d t B s M N n idx =
      match classifyIndex d t N n idx with
      | .largeDigit k i => digitHi B d s n k i
      | .uBlock _ _ => M
      | .pad2 => 2 := by rfl

theorem stepConstraint_iff_mem_Icc (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) (idx b : ℕ) :
    stepConstraint d t B s M N n idx b ↔
      stepLo d t B s N n idx ≤ b ∧ b ≤ stepHi d t B s M N n idx := by
  rw [stepConstraint, stepLo, stepHi]
  cases classifyIndex d t N n idx with
  | largeDigit k i => rfl
  | uBlock _ _ => rfl
  | pad2 => simp [le_antisymm_iff, and_comm]

theorem one_le_stepLo {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) {N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {idx : ℕ} (hidx : 1 ≤ idx) :
    1 ≤ stepLo d t B s N n idx := by
  rw [stepLo]
  cases hcls : classifyIndex d t N n idx with
  | largeDigit k i =>
    obtain ⟨hk, -, -, -, -⟩ := classifyIndex_eq_largeDigit_imp hd h hidx hcls
    exact one_le_digitLo hB d hs0 hs1 (h.one_le hk) i
  | uBlock _ _ => exact le_rfl
  | pad2 => simp

theorem stepLo_le_stepHi {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) {M N : ℕ} (hM : 1 ≤ M) {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {idx : ℕ} (hidx : 1 ≤ idx) :
    stepLo d t B s N n idx ≤ stepHi d t B s M N n idx := by
  rw [stepLo, stepHi]
  cases hcls : classifyIndex d t N n idx with
  | largeDigit k i =>
    obtain ⟨hk, -, -, -, -⟩ := classifyIndex_eq_largeDigit_imp hd h hidx hcls
    exact digitLo_le_digitHi hB d hs0 hs1 (h.one_le hk) i
  | uBlock _ _ => exact hM
  | pad2 => exact le_rfl

theorem one_le_of_stepConstraint {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B) (hs0 : 0 < s)
    (hs1 : s < 1) {M N : ℕ} {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {idx b : ℕ} (hidx : 1 ≤ idx) (hb : stepConstraint d t B s M N n idx b) :
    1 ≤ b :=
  (one_le_stepLo hd hB hs0 hs1 h hidx).trans
    ((stepConstraint_iff_mem_Icc d t B s M N n idx b).mp hb).1

/-- Admissibility of a prefix `a 1, …, a len` (`D_len`). -/
def admissiblePrefix (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) (len : ℕ)
    (a : ℕ → ℕ) : Prop :=
  ∀ idx, 1 ≤ idx → idx ≤ len → stepConstraint d t B s M N n idx (a idx)

theorem admissiblePrefix_iff (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) (len : ℕ)
    (a : ℕ → ℕ) :
    admissiblePrefix d t B s M N n len a ↔
      ∀ idx, 1 ≤ idx → idx ≤ len → stepConstraint d t B s M N n idx (a idx) := by rfl

/-- Admissible single-digit extension `a_{len+1} = b` of prefix `a` (`(a, b) ∈ D_{len+1}`). -/
def admissibleExtend (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) (len : ℕ)
    (a : ℕ → ℕ) (b : ℕ) : Prop :=
  admissiblePrefix d t B s M N n (len + 1) (Function.update a (len + 1) b)

theorem admissibleExtend_iff (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) (len : ℕ)
    (a : ℕ → ℕ) (b : ℕ) :
    admissibleExtend d t B s M N n len a b ↔
      admissiblePrefix d t B s M N n len a ∧ stepConstraint d t B s M N n (len + 1) b := by
  constructor
  · intro h
    refine ⟨fun idx h1 h2 ↦ ?_, ?_⟩
    · simpa [Function.update, show idx ≠ len + 1 by omega] using h idx h1 (by omega)
    · simpa [Function.update] using h (len + 1) (by omega) le_rfl
  · rintro ⟨ha, hb⟩ idx h1 h2
    by_cases hidx : idx = len + 1
    · subst hidx; simpa [Function.update] using hb
    · simpa [Function.update, hidx] using ha idx h1 (by omega)

/-- Unified Euclidean-division Cantor subset `F` (`main.tex` L1079–1083 / L1849–1854). -/
def lowerCantorSet (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 | ∀ idx, 1 ≤ idx → stepConstraint d t B s M N n idx (cfDigit x idx)}

theorem mem_lowerCantorSet_iff {d t : ℕ} {B s : ℝ} {M N : ℕ} {n : ℕ → ℕ} {x : ℝ} :
    x ∈ lowerCantorSet d t B s M N n ↔
      x ∈ Ico (0 : ℝ) 1 ∧ ∀ idx, 1 ≤ idx → stepConstraint d t B s M N n idx (cfDigit x idx) := by
  rfl

theorem mem_Icc_digitLo_digitHi_iff {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {n : ℕ → ℕ} {k : ℕ} (hn : 1 ≤ n k) (i b : ℕ) :
    (digitLo B d s n k i ≤ b ∧ b ≤ digitHi B d s n k i) ↔
      optA B d (n k) s i ^ (n k) ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * optA B d (n k) s i ^ (n k) := by
  have hnonneg : 0 ≤ 2 * optA B d (n k) s i ^ (n k) := by
    have := one_le_optA hB d hn hs0 hs1 i
    positivity
  rw [digitLo_def, digitHi_def, Nat.ceil_le, Nat.le_floor_iff hnonneg]

theorem lowerCantorSet_subset_optCantorApproxSet {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) (M N : ℕ) {n : ℕ → ℕ} (h : IsValidSchedule d t n) :
    lowerCantorSet d t B s M N n ⊆ optCantorApproxSet d t B s := by
  intro x hx
  rw [mem_lowerCantorSet_iff] at hx
  rw [mem_optCantorApproxSet_iff]
  refine ⟨hx.1, ?_⟩
  have hstrict : ∀ k, 1 ≤ k → n k < n (k + 1) := fun k hk ↦ by
    have hfk := one_le_linearGap hd t (h.one_le hk)
    have hlt := h.mul_linearGap_lt hk
    have hle : linearGap d t (n k) ≤ n k * linearGap d t (n k) :=
      Nat.le_mul_of_pos_left _ (h.one_le hk)
    have hgap : linearGap d t (n k) < linearGap d t (n (k + 1)) := by omega
    rw [linearGap_apply, linearGap_apply] at hgap
    nlinarith
  have hle_n : ∀ k, 1 ≤ k → k ≤ n k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact h.one_le le_rfl
    | succ m hm ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstrict m hm))
  rw [Filter.frequently_atTop]
  intro K
  refine ⟨n (K + 1), hle_n (K + 1) (by omega) |>.trans' (by omega), fun i hi ↦ ?_⟩
  obtain ⟨hi1, hink⟩ := Finset.mem_Icc.mp hi
  have hcon := hx.2 (i * linearGap d t (n (K + 1)))
    (Nat.mul_pos hi1 (one_le_linearGap hd t (h.one_le (by omega))))
  rw [stepConstraint, classifyIndex_largeDigit hd h (by omega) hi1 hink] at hcon
  exact (mem_Icc_digitLo_digitHi_iff hB d hs0 hs1 (h.one_le (by omega)) i _).mp hcon

theorem lowerCantorSet_subset_constBaseSet {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) (M N : ℕ) {n : ℕ → ℕ} (h : IsValidSchedule d t n) :
    lowerCantorSet d t B s M N n ⊆ constBaseSet d t B :=
  (lowerCantorSet_subset_optCantorApproxSet hd hB hs0 hs1 M N h).trans
    (optCantorApproxSet_subset_constBaseSet d t hB hs0 hs1)

end Papers.arxiv_2309_00353
