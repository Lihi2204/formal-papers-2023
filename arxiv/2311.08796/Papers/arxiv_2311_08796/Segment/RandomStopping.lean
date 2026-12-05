module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2311_08796.Segment.RandomModel
public import Papers.arxiv_2311_08796.Segment.RandomRecursion

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ENat.Lattice
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Meeting Stopping Times and Return-Time Law for Random-Selection LERRW on $P_3$

Guarded `ℕ∞`-valued simultaneous center-return stopping times `randMeetingENat` ($\tau_n$),
`ℕ`-valued realizations `randMeetingTime`, excursion-path decomposition of $\{\tau_{n+1} - \tau_n
= 2l\}$, and exact geometric return-time distribution $\mathbb{P}(\tau_{n+1} - \tau_n = 2l) =
2^{-l}$ with $\mathbb{E}[\tau_{n+1} - \tau_n] = 4$ (Lemma `lem:two_pl_urn_rand_meeting_time` and
Theorem `thm:randwalkersmain` (ii)), formalized from Gantert--Michel--Reis
(`arXiv:2311.08796v1`, §3.2 & §3.4).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2311_08796

/-! ### Guarded `ℕ∞` Meeting Stopping Times and Deterministic Infimum Structure -/

/-- Guarded `ℕ∞`-valued sequence of simultaneous returns to `(0, 0)` for two walkers on `P_3`:
`τ_0 = 0` and `τ_{n+1} = inf {m > τ_n : X^{(1)}_m = X^{(2)}_m = 0}` (`main.tex`, lines 785--788). -/
noncomputable def randMeetingENat {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) : ℕ → Ω → ℕ∞
  | 0, _ => 0
  | n + 1, ω =>
    ⨅ m ∈ {m : ℕ | randMeetingENat X n ω < (m : ℕ∞) ∧ X 0 m ω = 0 ∧ X 1 m ω = 0}, (m : ℕ∞)

/-- Initial meeting stopping time `τ_0 = 0`. -/
@[simp] theorem randMeetingENat_zero {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    randMeetingENat X 0 ω = 0 := by rfl
/-- Recursive characterization of `randMeetingENat X (n + 1)`. -/
theorem randMeetingENat_succ {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    randMeetingENat X (n + 1) ω =
      ⨅ m ∈ {m : ℕ | randMeetingENat X n ω < (m : ℕ∞) ∧ X 0 m ω = 0 ∧ X 1 m ω = 0}, (m : ℕ∞) := by
  rfl
/-- Natural-number realization `(randMeetingENat X n ω).toNat` of the `n`-th meeting time `τ_n`. -/
noncomputable def randMeetingTime {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℕ :=
  (randMeetingENat X n ω).toNat
/-- Unfolding identity for `randMeetingTime`. -/
theorem randMeetingTime_def {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    randMeetingTime X n ω = (randMeetingENat X n ω).toNat := by rfl
/-- Initial `ℕ`-valued meeting time `τ_0 = 0`. -/
@[simp] theorem randMeetingTime_zero {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    randMeetingTime X 0 ω = 0 := by simp [randMeetingTime_def]
/-- Pointwise monotonicity `τ_n(ω) ≤ τ_{n+1}(ω)` in `ℕ∞` for all `ω`. -/
theorem randMeetingENat_le_succ {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    randMeetingENat X n ω ≤ randMeetingENat X (n + 1) ω := by
  rw [randMeetingENat_succ]; exact le_iInf₂ fun m hm ↦ hm.1.le
/-- Monotonicity of `n ↦ randMeetingENat X n ω` for every `ω`. -/
theorem randMeetingENat_mono {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) :
    Monotone (randMeetingENat X) :=
  monotone_nat_of_le_succ fun n ω ↦ randMeetingENat_le_succ X n ω

private theorem biInf_natCast_eq_natCast_iff (S : Set ℕ) (m : ℕ) :
    (⨅ k ∈ S, (k : ℕ∞)) = (m : ℕ∞) ↔ m ∈ S ∧ ∀ j < m, j ∉ S := by
  constructor
  · intro h
    have hmin : ∀ j < m, j ∉ S := fun j hj hjS ↦ by
      have hmj : m ≤ j := by exact_mod_cast (h ▸ iInf₂_le j hjS : (m : ℕ∞) ≤ (j : ℕ∞))
      omega
    refine ⟨?_, hmin⟩; by_contra hmS
    have hge : ((m + 1 : ℕ) : ℕ∞) ≤ ⨅ k ∈ S, (k : ℕ∞) := le_iInf₂ fun k hkS ↦ by
      have hkm : m + 1 ≤ k := by
        by_contra hlt
        rcases Nat.lt_or_eq_of_le (by omega : k ≤ m) with hklt | rfl
        · exact hmin k hklt hkS
        · exact hmS hkS
      exact_mod_cast hkm
    have hmm : m + 1 ≤ m := by exact_mod_cast (h ▸ hge : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞))
    omega
  · rintro ⟨hmS, hmin⟩
    refine le_antisymm (iInf₂_le m hmS) (le_iInf₂ fun k hkS ↦ ?_)
    by_cases hkm : k < m
    · exact (hmin k hkm hkS).elim
    · exact_mod_cast (by omega : m ≤ k)

/-- Characterization of the finite hitting event `{randMeetingENat X (n + 1) ω = m}`. -/
theorem randMeetingENat_succ_eq_natCast_iff {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n m : ℕ)
    (ω : Ω) :
    randMeetingENat X (n + 1) ω = (m : ℕ∞) ↔
      ∃ k < m, randMeetingENat X n ω = (k : ℕ∞) ∧ X 0 m ω = 0 ∧ X 1 m ω = 0 ∧
        ∀ j, k < j → j < m → ¬(X 0 j ω = 0 ∧ X 1 j ω = 0) := by
  rw [randMeetingENat_succ, biInf_natCast_eq_natCast_iff]; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hlt, hm0, hm1⟩, hmin⟩
    lift randMeetingENat X n ω to ℕ using ne_top_of_lt hlt with k
    refine ⟨k, ENat.natCast_lt_natCast.mp hlt, rfl, hm0, hm1, fun j hkj hjm hj0 ↦ ?_⟩
    exact hmin j hjm ⟨ENat.natCast_lt_natCast.mpr hkj, hj0.1, hj0.2⟩
  · rintro ⟨k, hkm, hk, hm0, hm1, hmid⟩; rw [hk]
    refine ⟨⟨ENat.natCast_lt_natCast.mpr hkm, hm0, hm1⟩, fun j hjm ⟨hkj, hj0, hj1⟩ ↦ ?_⟩
    exact hmid j (ENat.natCast_lt_natCast.mp hkj) hjm ⟨hj0, hj1⟩

/-- Whenever `X · 0 ω = (0, 0)`, every finite meeting time `randMeetingENat X n ω = m` places both
walkers at `0` at time `m`. -/
theorem origin_of_randMeetingENat_eq_natCast {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {n m : ℕ}
    {ω : Ω} (h0 : ∀ i : Fin 2, X i 0 ω = 0) (hm : randMeetingENat X n ω = (m : ℕ∞)) :
    X 0 m ω = 0 ∧ X 1 m ω = 0 := by
  cases n with
  | zero =>
    rw [randMeetingENat_zero] at hm; have hm0 : m = 0 := ENat.natCast_inj.mp hm.symm; subst hm0
    exact ⟨h0 0, h0 1⟩
  | succ n =>
    rcases (randMeetingENat_succ_eq_natCast_iff X n m ω).mp hm with ⟨_, _, _, hm0, hm1, _⟩
    exact ⟨hm0, hm1⟩

/-! ### Stopping Time and Measurability Properties -/

private theorem measurableSet_coord_eq_zero_history {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) {j m : ℕ} (hjm : j ≤ m)
    (i : Fin 2) :
    MeasurableSet[segmentHistory X hX m] {ω | X i j ω = 0} := by
  rw [segmentHistory_def]; exact (measurable_coord_multiHistory hX i hjm) (.singleton (0 : ℤ))

/-- For each `n` and `m`, `{ω | randMeetingENat X n ω = m}` belongs to `segmentHistory X hX m`. -/
theorem measurableSet_randMeetingENat_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) (n m : ℕ) :
    MeasurableSet[segmentHistory X hX m] {ω | randMeetingENat X n ω = (m : ℕ∞)} := by
  induction n generalizing m with
  | zero =>
    by_cases hm : m = 0
    · subst hm
      rw [show {ω : Ω | randMeetingENat X 0 ω = ((0 : ℕ) : ℕ∞)} = Set.univ from by ext ω; simp]
      exact MeasurableSet.univ
    · rw [show {ω : Ω | randMeetingENat X 0 ω = (m : ℕ∞)} = ∅ from by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          randMeetingENat_zero]; exact fun h ↦ hm (ENat.natCast_inj.mp h.symm)]
      exact @MeasurableSet.empty _ (segmentHistory X hX m)
  | succ n ih =>
    have heq : {ω | randMeetingENat X (n + 1) ω = (m : ℕ∞)} =
        ⋃ k ∈ Finset.range m, ({ω | randMeetingENat X n ω = (k : ℕ∞)} ∩
          ({ω | X 0 m ω = 0} ∩ {ω | X 1 m ω = 0}) ∩
          ⋂ j ∈ Finset.Ioo k m, ({ω | X 0 j ω = 0} ∩ {ω | X 1 j ω = 0})ᶜ) := by
      ext ω; simp only [Set.mem_ofPred_eq, randMeetingENat_succ_eq_natCast_iff, Set.mem_iUnion,
        Finset.mem_range, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ioo, Set.mem_compl_iff]
      refine ⟨fun ⟨k, hkm, hk, hm0, hm1, hmid⟩ ↦
        ⟨k, hkm, ⟨⟨hk, hm0, hm1⟩, fun j ⟨hkj, hjm⟩ ↦ hmid j hkj hjm⟩⟩,
        fun ⟨k, hkm, ⟨⟨hk, hm0, hm1⟩, hmid⟩⟩ ↦
        ⟨k, hkm, hk, hm0, hm1, fun j hkj hjm ↦ hmid j ⟨hkj, hjm⟩⟩⟩
    rw [heq]; refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
    refine ((((segmentHistory X hX).mono (Finset.mem_range.mp hk).le) _ (ih k)).inter
      ((measurableSet_coord_eq_zero_history hX le_rfl 0).inter
        (measurableSet_coord_eq_zero_history hX le_rfl 1))).inter ?_
    refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
    have hjm : j < m := (Finset.mem_Ioo.mp hj).2
    exact ((measurableSet_coord_eq_zero_history hX hjm.le 0).inter
      (measurableSet_coord_eq_zero_history hX hjm.le 1)).compl

/-- Each `randMeetingENat X n` is a stopping time with respect to `segmentHistory X hX`. -/
theorem isStoppingTime_randMeetingENat {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    IsStoppingTime (segmentHistory X hX) (randMeetingENat X n) :=
  isStoppingTime_of_measurableSet_eq (measurableSet_randMeetingENat_eq X hX n)

/-- Ambient measurability of `{ω | randMeetingENat X n ω < ⊤}`. -/
theorem measurableSet_randMeetingENat_lt_top {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    MeasurableSet {ω | randMeetingENat X n ω < (⊤ : ℕ∞)} := by
  have heq : {ω | randMeetingENat X n ω < (⊤ : ℕ∞)} =
      ⋃ m : ℕ, {ω | randMeetingENat X n ω = (m : ℕ∞)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    cases randMeetingENat X n ω using ENat.recTopCoe with
    | top => simp
    | coe m => exact ⟨fun _ ↦ ⟨m, rfl⟩, fun _ ↦ ENat.natCast_lt_top m⟩
  rw [heq]; exact MeasurableSet.iUnion fun m ↦
    ((segmentHistory X hX).le m) _ (measurableSet_randMeetingENat_eq X hX n m)

/-- Ambient measurability of `randMeetingENat X n`. -/
theorem measurable_randMeetingENat {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    Measurable (randMeetingENat X n) := by
  refine measurable_to_countable' fun x ↦ ?_
  cases x using ENat.recTopCoe with
  | top =>
    rw [show randMeetingENat X n ⁻¹' {(⊤ : ℕ∞)} = {ω | randMeetingENat X n ω < (⊤ : ℕ∞)}ᶜ from by
      ext ω; simp [lt_top_iff_ne_top]]
    exact (measurableSet_randMeetingENat_lt_top hX n).compl
  | coe m => exact ((segmentHistory X hX).le m) _ (measurableSet_randMeetingENat_eq X hX n m)

/-- Ambient measurability of `randMeetingTime X n`. -/
theorem measurable_randMeetingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    Measurable (randMeetingTime X n) :=
  (measurable_of_countable ENat.toNat).comp (measurable_randMeetingENat hX n)

/-! ### Excursion Decomposition and Return Parity -/

private theorem walkPosFrom_sum_mod_two_rs (pos : Fin 2 → ℤ) (ρ : List SegmentStep) :
    (walkPosFrom pos ρ 0 + walkPosFrom pos ρ 1) % 2 = (pos 0 + pos 1 + (ρ.length : ℤ)) % 2 := by
  induction ρ generalizing pos with
  | nil => simp
  | cons s ρ ih =>
    rw [walkPosFrom_cons, ih, List.length_cons]
    have hstep : applyStep pos s 0 + applyStep pos s 1 = pos 0 + pos 1 + s.stepDelta := by
      cases s <;> simp [applyStep_def] <;> ring
    have hΔ : s.stepDelta = -1 ∨ s.stepDelta = 1 := by cases s <;> simp
    rw [hstep]; push_cast; omega

/-- Any `SegmentStep` trajectory returning from `(0, 0)` to `(0, 0)` has even length. -/
theorem even_length_of_walkPos_eq_origin {ρ : List SegmentStep} (h : walkPos ρ = fun _ ↦ 0) :
    Even ρ.length := by
  have hmod := walkPosFrom_sum_mod_two_rs (fun _ ↦ 0) ρ
  rw [← walkPos_def, h] at hmod; simp only [zero_add] at hmod; exact ⟨ρ.length / 2, by omega⟩

/-- Following an excursion path `ρ ∈ excursionPaths l` from `(0, 0)` at `τ_n = m` forces
`τ_{n+1} = m + 2 * l`. -/
theorem randMeetingENat_succ_eq_of_followsStepsFrom_excursionPaths {Ω : Type*}
    {X : Fin 2 → ℕ → Ω → ℤ} {n m l : ℕ} {ρ : List SegmentStep} {ω : Ω}
    (h0 : (fun j ↦ X j m ω) = fun _ ↦ 0) (hτ : randMeetingENat X n ω = (m : ℕ∞))
    (hρ : ρ ∈ excursionPaths l) (hf : followsStepsFrom X m ρ ω) :
    randMeetingENat X (n + 1) ω = ((m + 2 * l : ℕ) : ℕ∞) := by
  rcases (isExcursionPath_eq_true_iff l ρ).mp (mem_excursionPaths.mp hρ) with
    ⟨hl, hlen, _, hend, hmid⟩
  rw [randMeetingENat_succ_eq_natCast_iff]
  have hw := walkPosFrom_of_followsStepsFrom hf; rw [h0, hlen, ← walkPos_def, hend] at hw
  refine ⟨m, by omega, hτ, congrFun hw 0, congrFun hw 1, fun r hmr hrm ⟨hr0, hr1⟩ ↦ ?_⟩
  let j := r - m
  have htake : followsStepsFrom X m (ρ.take j) ω := by
    have hf' := hf; rw [← List.take_append_drop j ρ, followsStepsFrom_append] at hf'; exact hf'.1
  have hwt := walkPosFrom_of_followsStepsFrom htake
  rw [h0, List.length_take_of_le (by omega), show m + j = r by omega, ← walkPos_def] at hwt
  exact hmid j (by omega) (by omega) (hwt.symm.trans (fin2_fun_ext hr0 hr1))

/-- Along a valid `SegmentStep` trajectory from `(0, 0)` at `τ_n = m`, `τ_{n+1} = m + 2 * l`
(`l ≥ 1`) holds if and only if some excursion path `ρ ∈ excursionPaths l` is followed from `m`. -/
theorem randMeetingENat_succ_eq_add_iff_followsStepsFrom {Ω : Type*}
    {X : Fin 2 → ℕ → Ω → ℤ} {n m l : ℕ} {ω : Ω}
    (h0 : (fun j ↦ X j m ω) = fun _ ↦ 0) (hτ : randMeetingENat X n ω = (m : ℕ∞))
    (hex : ∃ ρ : List SegmentStep,
      ρ.length = 2 * l ∧ allStepsValidFrom (fun j ↦ X j m ω) ρ = true ∧ followsStepsFrom X m ρ ω)
    (hl : 1 ≤ l) :
    randMeetingENat X (n + 1) ω = ((m + 2 * l : ℕ) : ℕ∞) ↔
      ∃ ρ ∈ excursionPaths l, followsStepsFrom X m ρ ω := by
  refine ⟨fun hsucc ↦ ?_, fun ⟨ρ, hρ, hf⟩ ↦
    randMeetingENat_succ_eq_of_followsStepsFrom_excursionPaths h0 hτ hρ hf⟩
  rcases hex with ⟨ρ, hlen, hval, hf⟩
  rcases (randMeetingENat_succ_eq_natCast_iff X n (m + 2 * l) ω).mp hsucc with
    ⟨k, _, hk, hm0, hm1, hmid⟩
  have hkm : k = m := ENat.natCast_inj.mp (hk.symm.trans hτ); subst k
  refine ⟨ρ, ?_, hf⟩; rw [mem_excursionPaths, isExcursionPath_eq_true_iff]
  have hw := walkPosFrom_of_followsStepsFrom hf; rw [h0, hlen, ← walkPos_def] at hw
  rw [h0, ← allStepsValid_def] at hval
  refine ⟨hl, hlen, hval, hw.symm.trans (fin2_fun_ext hm0 hm1), fun j hj1 hj2 hj0 ↦ ?_⟩
  have htake : followsStepsFrom X m (ρ.take j) ω := by
    have hf' := hf; rw [← List.take_append_drop j ρ, followsStepsFrom_append] at hf'; exact hf'.1
  have hwt := walkPosFrom_of_followsStepsFrom htake
  rw [h0, List.length_take_of_le (by omega), ← walkPos_def, hj0] at hwt
  exact hmid (m + j) (by omega) (by omega) ⟨congrFun hwt 0, congrFun hwt 1⟩

/-! ### Return-Time Distribution and Expectation (`lem:two_pl_urn_rand_meeting_time`) -/

private theorem stepProb_mem_Icc_rs (pos : Fin 2 → ℤ) (wL wR : ℕ) (s : SegmentStep) :
    0 ≤ stepProb pos wL wR s ∧ stepProb pos wL wR s ≤ 1 := by
  rw [stepProb_def]; split_ifs with h1 h2 h3 h4
  · norm_num
  · refine ⟨by positivity, ?_⟩
    linarith [div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) wR] :
      (wL : ℝ) ≤ (wL : ℝ) + wR) (by positivity)]
  · refine ⟨by positivity, ?_⟩
    linarith [div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) wL] :
      (wR : ℝ) ≤ (wL : ℝ) + wR) (by positivity)]
  · norm_num
  · norm_num

private theorem pathProbFrom_mem_Icc_rs (pos : Fin 2 → ℤ) (wL wR : ℕ) (ρ : List SegmentStep) :
    0 ≤ pathProbFrom pos wL wR ρ ∧ pathProbFrom pos wL wR ρ ≤ 1 := by
  induction ρ generalizing pos wL wR with
  | nil => simp [pathProbFrom_nil]
  | cons s ρ ih =>
    rw [pathProbFrom_cons]
    rcases stepProb_mem_Icc_rs pos wL wR s with ⟨hs0, hs1⟩
    rcases ih (applyStep pos s) (if isLeftEdgeStep pos s then wL + 1 else wL)
      (if stepValid pos s && !isLeftEdgeStep pos s then wR + 1 else wR) with ⟨hρ0, hρ1⟩
    exact ⟨mul_nonneg hs0 hρ0, by nlinarith⟩

private theorem hasSum_half_pow_succ : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 := by
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
    (1 / 2 : ℝ)
  norm_num at hgeom; simpa [pow_succ'] using hgeom

private theorem hasSum_two_mul_succ_half_pow :
    HasSum (fun k : ℕ ↦ (2 * ((k : ℝ) + 1)) * (1 / 2 : ℝ) ^ (k + 1)) 4 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (2 * ((k : ℝ) + 1)) * (1 / 2 : ℝ) ^ (k + 1) =
      4 - (2 * (N : ℝ) + 4) * (1 / 2 : ℝ) ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  simp_rw [hsum]
  have hlin_pow : ∀ N : ℕ, (N : ℝ) + 2 ≤ 2 * (3 / 2 : ℝ) ^ N := fun N ↦ by
    induction N with
    | zero => norm_num
    | succ N ih =>
      push_cast
      calc (N : ℝ) + 1 + 2 ≤ (N : ℝ) + 2 + ((N : ℝ) / 2 + 1) := by
              linarith [Nat.cast_nonneg (α := ℝ) N]
        _ = (3 / 2 : ℝ) * ((N : ℝ) + 2) := by ring
        _ ≤ (3 / 2 : ℝ) * (2 * (3 / 2 : ℝ) ^ N) := by linarith
        _ = 2 * (3 / 2 : ℝ) ^ (N + 1) := by rw [pow_succ]; ring
  have hrem : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 4) * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    refine squeeze_zero (fun N ↦ mul_nonneg (by positivity) (by positivity)) (fun N ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (3 / 4 : ℝ) < 1)).const_mul 4)
    calc (2 * (N : ℝ) + 4) * (1 / 2 : ℝ) ^ N = 2 * ((N : ℝ) + 2) * (1 / 2 : ℝ) ^ N := by ring
      _ ≤ 2 * (2 * (3 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ N := by gcongr; exact hlin_pow N
      _ = 4 * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ N := by rw [mul_pow]; ring
      _ = 4 * (3 / 4 : ℝ) ^ N := by norm_num
  simpa using tendsto_const_nhds.sub hrem

namespace IsRandomSegmentERRW

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℕ → Ω → ℤ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Joint probability of `{τ_n = m}` and `{τ_{n+1} = m + 2l}` equals `(1 / 2)^l * P.real {τ_n = m}`
for all `n, m : ℕ` and `l ≥ 1`. -/
theorem prob_randMeetingENat_eq_and_succ_eq (h : IsRandomSegmentERRW X P) (n m : ℕ) {l : ℕ}
    (hl : 1 ≤ l) :
    P.real ({ω | randMeetingENat X n ω = (m : ℕ∞)} ∩
        {ω | randMeetingENat X (n + 1) ω = ((m + 2 * l : ℕ) : ℕ∞)}) =
      (1 / 2 : ℝ) ^ l * P.real {ω | randMeetingENat X n ω = (m : ℕ∞)} := by
  let Em : Set Ω := {ω | randMeetingENat X n ω = (m : ℕ∞)}
  let F : Set Ω := {ω | randMeetingENat X (n + 1) ω = ((m + 2 * l : ℕ) : ℕ∞)}
  let Cyl (ρ : List SegmentStep) : Set Ω := {ω | followsStepsFrom X m ρ ω}
  have hEm_hm : MeasurableSet[segmentHistory X h.measurable_X m] Em :=
    measurableSet_randMeetingENat_eq X h.measurable_X n m
  have hEm_meas : MeasurableSet Em := ((segmentHistory X h.measurable_X).le m) _ hEm_hm
  have hF_meas : MeasurableSet F :=
    ((segmentHistory X h.measurable_X).le (m + 2 * l)) _
      (measurableSet_randMeetingENat_eq X h.measurable_X (n + 1) (m + 2 * l))
  have hCyl_meas : ∀ ρ, MeasurableSet (Cyl ρ) := fun ρ ↦
    ((segmentHistory X h.measurable_X).le (m + ρ.length)) _ (h.measurableSet_followsStepsFrom m ρ)
  have hind_ae : (Em ∩ F).indicator (1 : Ω → ℝ) =ᵐ[P]
      ∑ ρ ∈ excursionPaths l, (Em ∩ Cyl ρ).indicator (1 : Ω → ℝ) := by
    filter_upwards [h.init_pos, h.exists_followsStepsFrom_ae] with ω hinit hex
    simp only [Finset.sum_apply]
    by_cases hωEm : ω ∈ Em
    · have horig := origin_of_randMeetingENat_eq_natCast hinit hωEm
      have h0 : (fun j ↦ X j m ω) = fun _ ↦ 0 := fin2_fun_ext horig.1 horig.2
      have hiff := randMeetingENat_succ_eq_add_iff_followsStepsFrom h0 hωEm (hex m (2 * l)) hl
      by_cases hωF : ω ∈ F
      · rcases hiff.mp hωF with ⟨ρ₀, hρ₀, hf₀⟩
        have hmem : ω ∈ Em ∩ F := ⟨hωEm, hωF⟩; have hmem₀ : ω ∈ Em ∩ Cyl ρ₀ := ⟨hωEm, hf₀⟩
        rw [Set.indicator_of_mem hmem, Pi.one_apply, Finset.sum_eq_single ρ₀]
        · exact (Set.indicator_of_mem hmem₀ (1 : Ω → ℝ)).symm
        · intro ρ hρ hne
          have hlen₀ := ((isExcursionPath_eq_true_iff l ρ₀).mp (mem_excursionPaths.mp hρ₀)).2.1
          have hlen := ((isExcursionPath_eq_true_iff l ρ).mp (mem_excursionPaths.mp hρ)).2.1
          have hnmem : ω ∉ Em ∩ Cyl ρ := fun ⟨_, hf⟩ ↦
            hne (eq_of_followsStepsFrom (hlen.trans hlen₀.symm) hf hf₀)
          simp [hnmem]
        · intro habs; exact (habs hρ₀).elim
      · have hnmem : ω ∉ Em ∩ F := fun ⟨_, hf⟩ ↦ hωF hf
        rw [Set.indicator_of_notMem hnmem, eq_comm]; refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
        have hnρ : ω ∉ Em ∩ Cyl ρ := fun ⟨_, hf⟩ ↦ hωF (hiff.mpr ⟨ρ, hρ, hf⟩); simp [hnρ]
    · have hnmem : ω ∉ Em ∩ F := fun ⟨he, _⟩ ↦ hωEm he
      rw [Set.indicator_of_notMem hnmem, eq_comm]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
      have hnρ : ω ∉ Em ∩ Cyl ρ := fun ⟨he, _⟩ ↦ hωEm he; simp [hnρ]
  have hprob_sum : P.real (Em ∩ F) = ∑ ρ ∈ excursionPaths l, P.real (Em ∩ Cyl ρ) := by
    have hint1 : ∫ ω, (Em ∩ F).indicator (1 : Ω → ℝ) ω ∂P = P.real (Em ∩ F) :=
      integral_indicator_one (hEm_meas.inter hF_meas)
    have hsum_fn : (∑ ρ ∈ excursionPaths l, (Em ∩ Cyl ρ).indicator (1 : Ω → ℝ)) =
        fun ω ↦ ∑ ρ ∈ excursionPaths l, (Em ∩ Cyl ρ).indicator (1 : Ω → ℝ) ω := by ext ω; simp
    have hEC_int : ∀ ρ ∈ excursionPaths l, Integrable ((Em ∩ Cyl ρ).indicator (1 : Ω → ℝ)) P :=
      fun ρ _ ↦ (integrable_const (1 : ℝ)).indicator (hEm_meas.inter (hCyl_meas ρ))
    rw [← hint1, integral_congr_ae hind_ae, hsum_fn, integral_finsetSum _ hEC_int]
    exact Finset.sum_congr rfl fun ρ _ ↦ integral_indicator_one (hEm_meas.inter (hCyl_meas ρ))
  have hterm : ∀ ρ ∈ excursionPaths l, P.real (Em ∩ Cyl ρ) =
      ∫ ω in Em, pathProb (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) ρ ∂P := by
    intro ρ _
    have hCyl_int : Integrable ((Cyl ρ).indicator (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (hCyl_meas ρ)
    have h1 : P.real (Em ∩ Cyl ρ) = ∫ ω in Em, (Cyl ρ).indicator (1 : Ω → ℝ) ω ∂P := by
      rw [← integral_indicator hEm_meas, Set.indicator_indicator,
        integral_indicator_one (hEm_meas.inter (hCyl_meas ρ))]
    rw [h1, ← setIntegral_condExp ((segmentHistory X h.measurable_X).le m) hCyl_int hEm_hm]
    refine setIntegral_congr_ae hEm_meas ?_
    filter_upwards [h.condProb_followsStepsFrom m ρ, h.init_pos] with ω hcond hinit hωEm
    have horig := origin_of_randMeetingENat_eq_natCast hinit hωEm
    have h0 : (fun j ↦ X j m ω) = fun _ ↦ 0 := fin2_fun_ext horig.1 horig.2
    rw [hcond, h0, ← pathProb_def]
  have hpathProb_int : ∀ ρ ∈ excursionPaths l,
      IntegrableOn (fun ω ↦ pathProb (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) ρ)
        Em P := by
    intro ρ _
    have hmeas : Measurable (fun ω ↦
        pathProb (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) ρ) :=
      (measurable_of_countable (f := fun p : ℕ × ℕ ↦ pathProb p.1 p.2 ρ)).comp
        (((measurable_segmentNatWeight_history h.measurable_X m (-1)).mono
            ((segmentHistory X h.measurable_X).le m) le_rfl).prodMk
          ((measurable_segmentNatWeight_history h.measurable_X m 0).mono
            ((segmentHistory X h.measurable_X).le m) le_rfl))
    refine (Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)).integrableOn
    rcases pathProbFrom_mem_Icc_rs (fun _ ↦ 0) (segmentNatWeight X m (-1) ω)
      (segmentNatWeight X m 0 ω) ρ with ⟨h0, h1⟩
    rw [pathProb_def, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  rw [hprob_sum, Finset.sum_congr rfl hterm, ← integral_finsetSum _ hpathProb_int]
  have hret : ∀ ω : Ω,
      (∑ ρ ∈ excursionPaths l,
        pathProb (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) ρ) =
      (1 / 2 : ℝ) ^ l := fun ω ↦ by
    rw [← pathReturnProb_def]
    exact pathReturnProb_eq (Nat.add_pos_left (segmentNatWeight_pos X m (-1) ω) _) hl
  simp_rw [hret]; rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- `ℝ≥0∞` measure version of `prob_randMeetingENat_eq_and_succ_eq`. -/
theorem measure_randMeetingENat_eq_and_succ_eq (h : IsRandomSegmentERRW X P) (n m : ℕ) {l : ℕ}
    (hl : 1 ≤ l) :
    P ({ω | randMeetingENat X n ω = (m : ℕ∞)} ∩
        {ω | randMeetingENat X (n + 1) ω = ((m + 2 * l : ℕ) : ℕ∞)}) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ l) * P {ω | randMeetingENat X n ω = (m : ℕ∞)} := by
  have h1 := congrArg ENNReal.ofReal (h.prob_randMeetingENat_eq_and_succ_eq n m hl)
  simpa [Measure.real, ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 2 : ℝ) ^ l),
    ENNReal.ofReal_toReal (measure_ne_top P _)] using h1

private def finiteReturnEvent (X : Fin 2 → ℕ → Ω → ℤ) (n l : ℕ) : Set Ω :=
  ⋃ m : ℕ, ({ω | randMeetingENat X n ω = (m : ℕ∞)} ∩
    {ω | randMeetingENat X (n + 1) ω = ((m + 2 * l : ℕ) : ℕ∞)})

private theorem measurableSet_finiteReturnEvent (h : IsRandomSegmentERRW X P) (n l : ℕ) :
    MeasurableSet (finiteReturnEvent X n l) :=
  MeasurableSet.iUnion fun m ↦
    (((segmentHistory X h.measurable_X).le m) _
      (measurableSet_randMeetingENat_eq X h.measurable_X n m)).inter
    (((segmentHistory X h.measurable_X).le (m + 2 * l)) _
      (measurableSet_randMeetingENat_eq X h.measurable_X (n + 1) (m + 2 * l)))

private theorem measure_finiteReturnEvent (h : IsRandomSegmentERRW X P) (n : ℕ) {l : ℕ}
    (hl : 1 ≤ l) :
    P (finiteReturnEvent X n l) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ l) * P {ω | randMeetingENat X n ω < (⊤ : ℕ∞)} := by
  have hdisj : Pairwise fun m₁ m₂ : ℕ ↦ Disjoint
      ({ω | randMeetingENat X n ω = (m₁ : ℕ∞)} ∩
        {ω | randMeetingENat X (n + 1) ω = ((m₁ + 2 * l : ℕ) : ℕ∞)})
      ({ω | randMeetingENat X n ω = (m₂ : ℕ∞)} ∩
        {ω | randMeetingENat X (n + 1) ω = ((m₂ + 2 * l : ℕ) : ℕ∞)}) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦
      hne (ENat.natCast_inj.mp (h1.symm.trans h2))
  have hmeas : ∀ m : ℕ, MeasurableSet ({ω | randMeetingENat X n ω = (m : ℕ∞)} ∩
      {ω | randMeetingENat X (n + 1) ω = ((m + 2 * l : ℕ) : ℕ∞)}) := fun m ↦
    (((segmentHistory X h.measurable_X).le m) _
      (measurableSet_randMeetingENat_eq X h.measurable_X n m)).inter
    (((segmentHistory X h.measurable_X).le (m + 2 * l)) _
      (measurableSet_randMeetingENat_eq X h.measurable_X (n + 1) (m + 2 * l)))
  have hlt_eq : {ω | randMeetingENat X n ω < (⊤ : ℕ∞)} =
      ⋃ m : ℕ, {ω | randMeetingENat X n ω = (m : ℕ∞)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    cases randMeetingENat X n ω using ENat.recTopCoe with
    | top => simp
    | coe m => exact ⟨fun _ ↦ ⟨m, rfl⟩, fun _ ↦ ENat.natCast_lt_top m⟩
  have hdisj0 : Pairwise fun m₁ m₂ : ℕ ↦ Disjoint
      {ω | randMeetingENat X n ω = (m₁ : ℕ∞)} {ω | randMeetingENat X n ω = (m₂ : ℕ∞)} :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (ENat.natCast_inj.mp (h1.symm.trans h2))
  rw [finiteReturnEvent, measure_iUnion hdisj hmeas]
  simp_rw [h.measure_randMeetingENat_eq_and_succ_eq n _ hl]
  rw [ENNReal.tsum_mul_left, hlt_eq,
    measure_iUnion hdisj0 fun m ↦
      ((segmentHistory X h.measurable_X).le m) _
        (measurableSet_randMeetingENat_eq X h.measurable_X n m)]

private theorem measure_randMeetingENat_lt_top_and_iUnion (h : IsRandomSegmentERRW X P) (n : ℕ) :
    P {ω | randMeetingENat X n ω < (⊤ : ℕ∞)} = 1 ∧
      P (⋃ k : ℕ, finiteReturnEvent X n (k + 1)) = 1 := by
  have hiUnion : ∀ m : ℕ, P {ω | randMeetingENat X m ω < (⊤ : ℕ∞)} = 1 →
      P (⋃ k : ℕ, finiteReturnEvent X m (k + 1)) = 1 := fun m hm ↦ by
    have hdisj : Pairwise fun k₁ k₂ : ℕ ↦
        Disjoint (finiteReturnEvent X m (k₁ + 1)) (finiteReturnEvent X m (k₂ + 1)) :=
      fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        rcases Set.mem_iUnion.mp h1 with ⟨j₁, hj₁, hs₁⟩
        rcases Set.mem_iUnion.mp h2 with ⟨j₂, hj₂, hs₂⟩
        have hj : j₁ = j₂ := ENat.natCast_inj.mp (hj₁.symm.trans hj₂); subst hj
        have hs : j₁ + 2 * (k₁ + 1) = j₁ + 2 * (k₂ + 1) :=
          ENat.natCast_inj.mp (hs₁.symm.trans hs₂)
        exact hne (by omega)
    rw [measure_iUnion hdisj fun k ↦ h.measurableSet_finiteReturnEvent m (k + 1)]
    simp_rw [h.measure_finiteReturnEvent m (Nat.succ_pos _), hm, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hasSum_half_pow_succ.summable,
      hasSum_half_pow_succ.tsum_eq, ENNReal.ofReal_one]
  induction n with
  | zero =>
    have h0 : P {ω | randMeetingENat X 0 ω < (⊤ : ℕ∞)} = 1 := by
      rw [show {ω : Ω | randMeetingENat X 0 ω < (⊤ : ℕ∞)} = Set.univ from by ext ω; simp,
        measure_univ]
    exact ⟨h0, hiUnion 0 h0⟩
  | succ n ih =>
    have hsub : (⋃ k : ℕ, finiteReturnEvent X n (k + 1)) ⊆
        {ω | randMeetingENat X (n + 1) ω < (⊤ : ℕ∞)} := fun ω hω ↦ by
      rcases Set.mem_iUnion.mp hω with ⟨k, hk⟩; rcases Set.mem_iUnion.mp hk with ⟨m, _, hsucc⟩
      change randMeetingENat X (n + 1) ω < (⊤ : ℕ∞); rw [hsucc]; exact ENat.natCast_lt_top _
    have hn1 : P {ω | randMeetingENat X (n + 1) ω < (⊤ : ℕ∞)} = 1 :=
      le_antisymm prob_le_one (ih.2 ▸ measure_mono hsub)
    exact ⟨hn1, hiUnion (n + 1) hn1⟩

/-- Every meeting stopping time `randMeetingENat X n` is finite with probability `1`. -/
theorem measure_randMeetingENat_lt_top (h : IsRandomSegmentERRW X P) (n : ℕ) :
    P {ω | randMeetingENat X n ω < (⊤ : ℕ∞)} = 1 :=
  (h.measure_randMeetingENat_lt_top_and_iUnion n).1

private theorem ae_mem_iUnion_finiteReturnEvent (h : IsRandomSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∈ ⋃ k : ℕ, finiteReturnEvent X n (k + 1) := by
  rw [ae_all_iff]; intro n
  have hmeas : MeasurableSet (⋃ k : ℕ, finiteReturnEvent X n (k + 1)) :=
    MeasurableSet.iUnion fun k ↦ h.measurableSet_finiteReturnEvent n (k + 1)
  rw [ae_iff]
  change P (⋃ k : ℕ, finiteReturnEvent X n (k + 1))ᶜ = 0
  rw [measure_compl hmeas (measure_ne_top P _),
    (h.measure_randMeetingENat_lt_top_and_iUnion n).2, measure_univ, tsub_self]

/-- Almost surely, every meeting stopping time `τ_n` is finite (`< ⊤`). -/
theorem randMeetingENat_lt_top_ae (h : IsRandomSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, randMeetingENat X n ω < (⊤ : ℕ∞) := by
  filter_upwards [h.ae_mem_iUnion_finiteReturnEvent] with ω hω n
  rcases Set.mem_iUnion.mp (hω n) with ⟨k, hk⟩
  rcases Set.mem_iUnion.mp hk with ⟨m, hm, _⟩
  rw [hm]; exact ENat.natCast_lt_top m

/-- Almost surely, for all `n : ℕ`, `2 * n ≤ τ_n`, `τ_n < τ_{n+1}`, `τ_{n+1} - τ_n` is positive and
even, and both walkers occupy `0` at time `τ_n`. -/
theorem randMeetingTime_props_ae (h : IsRandomSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      2 * n ≤ randMeetingTime X n ω ∧
      randMeetingTime X n ω < randMeetingTime X (n + 1) ω ∧
      Even (randMeetingTime X (n + 1) ω - randMeetingTime X n ω) ∧
      X 0 (randMeetingTime X n ω) ω = 0 ∧
      X 1 (randMeetingTime X n ω) ω = 0 := by
  filter_upwards [h.init_pos, h.ae_mem_iUnion_finiteReturnEvent] with ω hinit hω
  have hstep : ∀ n : ℕ, ∃ k : ℕ,
      randMeetingTime X (n + 1) ω = randMeetingTime X n ω + 2 * (k + 1) ∧
      X 0 (randMeetingTime X n ω) ω = 0 ∧ X 1 (randMeetingTime X n ω) ω = 0 := fun n ↦ by
    rcases Set.mem_iUnion.mp (hω n) with ⟨k, hk⟩
    rcases Set.mem_iUnion.mp hk with ⟨m, hm, hsucc⟩
    change randMeetingENat X n ω = (m : ℕ∞) at hm
    change randMeetingENat X (n + 1) ω = ((m + 2 * (k + 1) : ℕ) : ℕ∞) at hsucc
    have horig := origin_of_randMeetingENat_eq_natCast hinit hm
    have htn : randMeetingTime X n ω = m := by simp [randMeetingTime_def, hm]
    have htn1 : randMeetingTime X (n + 1) ω = m + 2 * (k + 1) := by
      simp [randMeetingTime_def, hsucc]
    exact ⟨k, by omega, htn ▸ horig.1, htn ▸ horig.2⟩
  have hge : ∀ n : ℕ, 2 * n ≤ randMeetingTime X n ω := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rcases hstep n with ⟨k, _, _, _⟩; omega
  intro n; rcases hstep n with ⟨k, _, hx0, hx1⟩
  exact ⟨hge n, by omega, ⟨k + 1, by omega⟩, hx0, hx1⟩

private theorem half_pow_eq_two_zpow_neg (l : ℕ) :
    (1 / 2 : ℝ) ^ l = (2 : ℝ) ^ (-(l : ℤ)) := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

/-- Return-time law in `ℕ∞`: for all `n : ℕ` and `l ≥ 1`,
`P.real {ω | randMeetingENat X (n + 1) ω = randMeetingENat X n ω + 2 * l} = 2 ^ (-l)`. -/
theorem prob_randMeetingENat_succ_eq_add (h : IsRandomSegmentERRW X P) (n : ℕ) {l : ℕ}
    (hl : 1 ≤ l) :
    P.real {ω | randMeetingENat X (n + 1) ω = randMeetingENat X n ω + ((2 * l : ℕ) : ℕ∞)} =
      (2 : ℝ) ^ (-(l : ℤ)) := by
  have hae : ({ω | randMeetingENat X (n + 1) ω =
      randMeetingENat X n ω + ((2 * l : ℕ) : ℕ∞)} : Set Ω) =ᵐ[P] finiteReturnEvent X n l := by
    filter_upwards [h.ae_mem_iUnion_finiteReturnEvent] with ω hω
    rcases Set.mem_iUnion.mp (hω n) with ⟨k, hk⟩; rcases Set.mem_iUnion.mp hk with ⟨m, hm, hsucc⟩
    change randMeetingENat X n ω = (m : ℕ∞) at hm
    change randMeetingENat X (n + 1) ω = ((m + 2 * (k + 1) : ℕ) : ℕ∞) at hsucc
    simp only [Set.mem_ofPred_eq, finiteReturnEvent, Set.mem_iUnion, Set.mem_inter_iff]
    rw [hm, hsucc, ← ENat.natCast_add, ENat.natCast_inj]
    refine ⟨fun heq ↦ ⟨m, rfl, by rw [heq]⟩, fun ⟨m', hm', hs'⟩ ↦ ?_⟩
    have hmm : m = m' := ENat.natCast_inj.mp hm'; subst hmm; exact ENat.natCast_inj.mp hs'
  rw [measureReal_congr hae, Measure.real, h.measure_finiteReturnEvent n hl,
    h.measure_randMeetingENat_lt_top n, mul_one, ENNReal.toReal_ofReal (by positivity),
    half_pow_eq_two_zpow_neg]
/-- `ℝ≥0∞` measure version of Lemma `lem:two_pl_urn_rand_meeting_time` / Theorem
`thm:randwalkersmain` (ii): `P {τ_{n+1} - τ_n = 2l} = ENNReal.ofReal (2 ^ (-l))` for `l ≥ 1`. -/
theorem measure_randMeetingTime_sub_eq (h : IsRandomSegmentERRW X P) (n : ℕ) {l : ℕ}
    (hl : 1 ≤ l) :
    P {ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * l} =
      ENNReal.ofReal ((2 : ℝ) ^ (-(l : ℤ))) := by
  have hae : ({ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * l} : Set Ω) =ᵐ[P]
      finiteReturnEvent X n l := by
    filter_upwards [h.ae_mem_iUnion_finiteReturnEvent] with ω hω
    rcases Set.mem_iUnion.mp (hω n) with ⟨k, hk⟩; rcases Set.mem_iUnion.mp hk with ⟨m, hm, hsucc⟩
    change randMeetingENat X n ω = (m : ℕ∞) at hm
    change randMeetingENat X (n + 1) ω = ((m + 2 * (k + 1) : ℕ) : ℕ∞) at hsucc
    have htn : randMeetingTime X n ω = m := by simp [randMeetingTime_def, hm]
    have htn1 : randMeetingTime X (n + 1) ω = m + 2 * (k + 1) := by
      simp [randMeetingTime_def, hsucc]
    simp only [Set.mem_ofPred_eq, finiteReturnEvent, Set.mem_iUnion, Set.mem_inter_iff]
    rw [htn, htn1, hm, hsucc]
    refine ⟨fun hsub ↦ ⟨m, rfl, by congr 1; omega⟩, fun ⟨m', hm', hs'⟩ ↦ ?_⟩
    have hmm : m = m' := ENat.natCast_inj.mp hm'; subst hmm
    have hs : m + 2 * (k + 1) = m + 2 * l := ENat.natCast_inj.mp hs'; omega
  rw [measure_congr hae, h.measure_finiteReturnEvent n hl, h.measure_randMeetingENat_lt_top n,
    mul_one, half_pow_eq_two_zpow_neg]
/-- **Lemma `lem:two_pl_urn_rand_meeting_time` / Theorem `thm:randwalkersmain` (ii)**
(`main.tex`, lines 802, 1098): for all `n : ℕ` and `l ≥ 1`,
`P.real {ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * l} = 2 ^ (-l)`. -/
theorem prob_randMeetingTime_sub_eq (h : IsRandomSegmentERRW X P) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    P.real {ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * l} =
      (2 : ℝ) ^ (-(l : ℤ)) := by
  rw [Measure.real, h.measure_randMeetingTime_sub_eq n hl, ENNReal.toReal_ofReal (by positivity)]
/-- `(1 / 2) ^ l` form of `prob_randMeetingTime_sub_eq`. -/
theorem prob_randMeetingTime_sub_eq_half_pow (h : IsRandomSegmentERRW X P) (n : ℕ) {l : ℕ}
    (hl : 1 ≤ l) :
    P.real {ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * l} =
      (1 / 2 : ℝ) ^ l := by
  rw [h.prob_randMeetingTime_sub_eq n hl, ← half_pow_eq_two_zpow_neg]
/-- Exponential upper tail bound in `ℝ≥0∞` (`main.tex`, lines 1138--1141):
`P {τ_{n+1} - τ_n ≥ c} ≤ ENNReal.ofReal (2 ^ (1 - c / 2))` for every `c : ℝ`. -/
theorem measure_randMeetingTime_sub_ge_le (h : IsRandomSegmentERRW X P) (n : ℕ) (c : ℝ) :
    P {ω | c ≤ ((randMeetingTime X (n + 1) ω - randMeetingTime X n ω : ℕ) : ℝ)} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 - c / 2)) := by
  by_cases hc : c ≤ 0
  · have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 - c / 2) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hge1)
  · have hc' : 0 < c := lt_of_not_ge hc
    let L : ℕ := Nat.ceil (c / 2)
    have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (by linarith)
    have hL_ge : c / 2 ≤ (L : ℝ) := Nat.le_ceil (c / 2)
    have hae_sub : ({ω | c ≤ ((randMeetingTime X (n + 1) ω - randMeetingTime X n ω : ℕ) : ℝ)} :
        Set Ω) ≤ᵐ[P]
        ⋃ j : ℕ, {ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * (L + j)} := by
      filter_upwards [h.randMeetingTime_props_ae] with ω hprops hωc
      rcases hprops n with ⟨_, hlt, ⟨l, hl_eq⟩, _, _⟩
      have hcl : c / 2 ≤ (l : ℝ) := by
        have hcast : ((randMeetingTime X (n + 1) ω - randMeetingTime X n ω : ℕ) : ℝ) =
            2 * (l : ℝ) := by rw [hl_eq]; push_cast; ring
        linarith [hcast ▸ hωc]
      have hLl : L ≤ l := Nat.ceil_le.mpr hcl
      refine Set.mem_iUnion.mpr ⟨l - L, ?_⟩
      change randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * (L + (l - L)); omega
    have htsum_geom : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (L + j)) ((1 / 2 : ℝ) ^ L * 2) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ) ^ L)
      norm_num at hg; simpa [pow_add] using hg
    have hrpow : (1 / 2 : ℝ) ^ L * 2 ≤ (2 : ℝ) ^ (1 - c / 2) := by
      have h1 : (1 / 2 : ℝ) ^ L * 2 = (2 : ℝ) ^ (1 - (L : ℝ)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_neg (by norm_num),
          show (1 - (L : ℝ)) = -(L : ℝ) + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
      rw [h1]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc P {ω | c ≤ ((randMeetingTime X (n + 1) ω - randMeetingTime X n ω : ℕ) : ℝ)}
        ≤ P (⋃ j : ℕ,
            {ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * (L + j)}) :=
          measure_mono_ae hae_sub
      _ ≤ ∑' j : ℕ, P {ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * (L + j)} :=
          measure_iUnion_le _
      _ = ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (L + j)) := tsum_congr fun j ↦ by
          rw [h.measure_randMeetingTime_sub_eq n (by omega : 1 ≤ L + j), ← half_pow_eq_two_zpow_neg]
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ L * 2) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) htsum_geom.summable,
            htsum_geom.tsum_eq]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 - c / 2)) := ENNReal.ofReal_le_ofReal hrpow

/-- Real-valued probability form of `measure_randMeetingTime_sub_ge_le`. -/
theorem prob_randMeetingTime_sub_ge_le (h : IsRandomSegmentERRW X P) (n : ℕ) (c : ℝ) :
    P.real {ω | c ≤ ((randMeetingTime X (n + 1) ω - randMeetingTime X n ω : ℕ) : ℝ)} ≤
      (2 : ℝ) ^ (1 - c / 2) := by
  rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 : ℝ) ^ (1 - c / 2))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.measure_randMeetingTime_sub_ge_le n c)

private theorem lintegral_randMeetingTime_natSub_eq_four (h : IsRandomSegmentERRW X P) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((randMeetingTime X (n + 1) ω - randMeetingTime X n ω : ℕ) : ℝ) ∂P =
      ENNReal.ofReal 4 := by
  let G (k : ℕ) : Set Ω :=
    {ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * (k + 1)}
  have hG_meas : ∀ k, MeasurableSet (G k) := fun k ↦
    ((measurable_randMeetingTime h.measurable_X (n + 1)).sub
      (measurable_randMeetingTime h.measurable_X n)) (MeasurableSet.singleton _)
  have hae : (fun ω ↦
      ENNReal.ofReal ((randMeetingTime X (n + 1) ω - randMeetingTime X n ω : ℕ) : ℝ)) =ᵐ[P]
      fun ω ↦ ∑' k : ℕ, (G k).indicator (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1))) ω := by
    filter_upwards [h.randMeetingTime_props_ae] with ω hprops
    rcases hprops n with ⟨_, _, ⟨l, hl_eq⟩, _, _⟩
    let k₀ : ℕ := l - 1; have hk₀ : l = k₀ + 1 := by omega
    have hmem₀ : ω ∈ G k₀ := by
      change randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * (k₀ + 1); omega
    rw [tsum_eq_single k₀]
    · rw [Set.indicator_of_mem hmem₀, hl_eq, hk₀]; push_cast; ring_nf
    · intro k hne
      have hnmem : ω ∉ G k := fun hk ↦ by
        change randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * (k + 1) at hk
        exact hne (by omega)
      simp [hnmem]
  rw [lintegral_congr_ae hae,
    lintegral_tsum fun k ↦ (measurable_const.indicator (hG_meas k)).aemeasurable]
  have hterm : ∀ k : ℕ,
      ∫⁻ ω, (G k).indicator (fun _ ↦ ENNReal.ofReal (2 * ((k : ℝ) + 1))) ω ∂P =
        ENNReal.ofReal ((2 * ((k : ℝ) + 1)) * (1 / 2 : ℝ) ^ (k + 1)) := fun k ↦ by
    rw [lintegral_indicator_const (hG_meas k), h.measure_randMeetingTime_sub_eq n (Nat.succ_pos k),
      ← half_pow_eq_two_zpow_neg, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
    hasSum_two_mul_succ_half_pow.summable, hasSum_two_mul_succ_half_pow.tsum_eq]
/-- Integrability of the `ℕ`-difference `((τ_{n+1} - τ_n : ℕ) : ℝ)`. -/
theorem integrable_randMeetingTime_natSub (h : IsRandomSegmentERRW X P) (n : ℕ) :
    Integrable (fun ω ↦ ((randMeetingTime X (n + 1) ω - randMeetingTime X n ω : ℕ) : ℝ)) P := by
  have hmeas : Measurable
      (fun ω ↦ ((randMeetingTime X (n + 1) ω - randMeetingTime X n ω : ℕ) : ℝ)) :=
    (measurable_of_countable (Nat.cast (R := ℝ))).comp
      ((measurable_randMeetingTime h.measurable_X (n + 1)).sub
        (measurable_randMeetingTime h.measurable_X n))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Nat.cast_nonneg _),
    h.lintegral_randMeetingTime_natSub_eq_four n]; exact ENNReal.ofReal_lt_top
/-- Integrability of `(τ_{n+1} : ℝ) - (τ_n : ℝ)` (`lem:two_pl_urn_rand_meeting_time`). -/
theorem integrable_randMeetingTime_sub (h : IsRandomSegmentERRW X P) (n : ℕ) :
    Integrable (fun ω ↦ (randMeetingTime X (n + 1) ω : ℝ) - (randMeetingTime X n ω : ℝ)) P := by
  refine (h.integrable_randMeetingTime_natSub n).congr ?_
  filter_upwards [h.randMeetingTime_props_ae] with ω hprops; exact Nat.cast_sub (hprops n).2.1.le
/-- Expectation `∫ ((τ_{n+1} - τ_n : ℕ) : ℝ) ∂P = 4` (`lem:two_pl_urn_rand_meeting_time`). -/
theorem integral_randMeetingTime_natSub_eq_four (h : IsRandomSegmentERRW X P) (n : ℕ) :
    ∫ ω, ((randMeetingTime X (n + 1) ω - randMeetingTime X n ω : ℕ) : ℝ) ∂P = 4 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    (h.integrable_randMeetingTime_natSub n).1, h.lintegral_randMeetingTime_natSub_eq_four n]
  norm_num
/-- **Lemma `lem:two_pl_urn_rand_meeting_time` / Theorem `thm:randwalkersmain` (ii)**
(`main.tex`, lines 803, 1099): `∫ ((randMeetingTime X (n + 1) ω : ℝ) - randMeetingTime X n ω) ∂P
= 4`. -/
theorem integral_randMeetingTime_sub_eq_four (h : IsRandomSegmentERRW X P) (n : ℕ) :
    ∫ ω, ((randMeetingTime X (n + 1) ω : ℝ) - (randMeetingTime X n ω : ℝ)) ∂P = 4 := by
  rw [← h.integral_randMeetingTime_natSub_eq_four n]; refine integral_congr_ae ?_
  filter_upwards [h.randMeetingTime_props_ae] with ω hprops
  exact (Nat.cast_sub (hprops n).2.1.le).symm

end IsRandomSegmentERRW
end Papers.arxiv_2311_08796
end
