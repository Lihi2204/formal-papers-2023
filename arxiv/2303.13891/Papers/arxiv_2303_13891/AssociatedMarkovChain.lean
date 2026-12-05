module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Berger, Diana Conache, Anders
   Johannson, Anders Öberg, "Doeblin measures: uniqueness and mixing properties",
   arXiv:2303.13891, https://arxiv.org/abs/2303.13891. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import PaperLib.Probability.RandomWalk.KestenRatio
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Process.Excursion.MarkovChain

/-!
# Associated Markov Chain on `ℤ` and Renewal Limit Theorem

Formalization of the associated Markov chain `(Y^(n))_{n ≥ 0}` on `ℤ` and its renewal asymptotic
behavior from `arXiv:2303.13891` (*Doeblin measures: uniqueness and mixing properties*,
Berger–Conache–Johansson–Öberg):

* Breaking states `B_0 = 0`, `B_ℓ = N · K^(ℓ - 1)` (`ℓ ≥ 1`), and block step lengths
  `b_ℓ = B_{ℓ + 1} - B_ℓ` (`breakingState`, `stepLen`, `isBreakingState`).
* Transition measure `yStepMeasure`, Markov transition kernel `yKernel`, and canonical
  Ionescu–Tulcea trajectory law `yChainLaw` started at `Y^(0) = 0`.
* Sample-path structure (`IsValidYPath`), return times `T_k` (`returnTime`), and excursion
  durations `M_k = T_{k + 1} - T_k` (`excursionLen`).
* Recurrence of state `0`, i.i.d. property of `(M_k)_{k ≥ 0}`, exact geometric-type lower bound on
  `ℙ(M_0 = N · K^ℓ)`, and infinite expectation `¬ Integrable (fun ω ↦ (excursionLen 0 ω : ℝ))`
  when `1 / K < p ℓ ≤ 1 / 2`.
* Application of Kesten's (1971) ratio theorem (`ProbabilityTheory.kesten_frequently_mul_sum_lt`)
  to deduce `limsup_{n → ∞} Y^(n) / n = 1` almost surely (`prop_limsupY`).

## Main declarations

* `breakingState`, `stepLen`, `isBreakingState`, `strictMono_breakingState`.
* `yStepMeasure`, `yKernel`, `yChainLaw`, `yChainLaw_eq_markovChainLaw`.
* `returnTime`, `excursionLen`, `returnTime_eq_sum_excursionLen`.
* `ae_infinite_zero_yChainLaw`, `iIndepFun_excursionLen`, `identDistrib_excursionLen`,
  `measureReal_excursionLen_zero_ge`, `not_integrable_excursionLen`.
* `prop_limsupY_frequently`, `prop_limsupY`.

## Source correspondence

* `main.tex` (Subsections "The associated Markov chain" and
  `\label{sec:analmark}`):
  * Breaking states `B_ℓ` and step lengths `b_ℓ` (`\eqref{B_elldef}`): `breakingState`,
    `stepLen`, `isBreakingState`.
  * Markov chain `Y^(n)` (`\eqref{Ydef}`): `yStepMeasure`, `yKernel`, `yChainLaw`.
  * Renewal times `T_k` and excursion lengths `M_k`: `returnTime`, `excursionLen`.
  * Infinite expectation `𝔼[M_k] = ∞` (`\eqref{eq:infE}`): `not_integrable_excursionLen`.
  * Proposition 1 (`\label{prop:limsupY}`, `\eqref{eq:limsupY}`): `prop_limsupY_frequently`,
    `prop_limsupY`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_13891

/-! ### Breaking States and Step Lengths -/

section BreakingStates

/-- Breaking states `B_0 = 0` and `B_{ℓ + 1} = N · K^ℓ` for `ℓ ≥ 0`. -/
@[expose] def breakingState (N K : ℕ) : ℕ → ℤ
  | 0 => 0
  | ℓ + 1 => (N : ℤ) * (K : ℤ) ^ ℓ

@[simp]
theorem breakingState_zero (N K : ℕ) : breakingState N K 0 = 0 := rfl

@[simp]
theorem breakingState_succ (N K ℓ : ℕ) :
    breakingState N K (ℓ + 1) = (N : ℤ) * (K : ℤ) ^ ℓ := rfl

theorem breakingState_nonneg (N K ℓ : ℕ) : 0 ≤ breakingState N K ℓ := by
  cases ℓ with
  | zero => simp
  | succ m => rw [breakingState_succ]; positivity

theorem breakingState_pos {N K ℓ : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hℓ : 1 ≤ ℓ) :
    0 < breakingState N K ℓ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  have h0N : 0 < N := by omega
  have h0K : 0 < K := by omega
  have hN' : (0 : ℤ) < N := by exact_mod_cast h0N
  have hK' : (0 : ℤ) < K := by exact_mod_cast h0K
  rw [breakingState_succ]; positivity

/-- For `N ≥ 1` and `K ≥ 2`, the sequence `ℓ ↦ B_ℓ` is strictly increasing. -/
theorem strictMono_breakingState {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) :
    StrictMono (breakingState N K) := by
  refine strictMono_nat_of_lt_succ fun ℓ ↦ ?_
  cases ℓ with
  | zero =>
    have h0N : 0 < N := by omega
    rw [breakingState_zero, breakingState_succ, pow_zero, mul_one]; exact_mod_cast h0N
  | succ m =>
    have h0N : 0 < N := by omega
    have h0K : 0 < K := by omega
    have h1K : 1 < K := by omega
    have hN' : (0 : ℤ) < N := by exact_mod_cast h0N
    have hK' : (0 : ℤ) < K := by exact_mod_cast h0K
    have hpos : (0 : ℤ) < (N : ℤ) * (K : ℤ) ^ m := by positivity
    have hK1 : (1 : ℤ) < K := by exact_mod_cast h1K
    rw [breakingState_succ, breakingState_succ, pow_succ]; nlinarith

theorem breakingState_injective {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) :
    Function.Injective (breakingState N K) :=
  (strictMono_breakingState hN hK).injective

theorem breakingState_ge_self {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) (ℓ : ℕ) :
    (ℓ : ℤ) ≤ breakingState N K ℓ := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    have hlt := strictMono_breakingState hN hK (Nat.lt_succ_self m)
    push_cast; linarith

theorem breakingState_succ_eq_mul {N K ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    breakingState N K (ℓ + 1) = (K : ℤ) * breakingState N K ℓ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  rw [breakingState_succ, breakingState_succ, pow_succ]; ring

/-- Distance `b_ℓ = B_{ℓ + 1} - B_ℓ` between consecutive breaking states. -/
@[expose] def stepLen (N K ℓ : ℕ) : ℕ :=
  (breakingState N K (ℓ + 1) - breakingState N K ℓ).toNat

theorem stepLen_def (N K ℓ : ℕ) :
    stepLen N K ℓ = (breakingState N K (ℓ + 1) - breakingState N K ℓ).toNat := rfl

@[simp]
theorem stepLen_zero (N K : ℕ) : stepLen N K 0 = N := by
  rw [stepLen_def, breakingState_zero, breakingState_succ]; simp

@[simp]
theorem stepLen_succ (N K ℓ : ℕ) : stepLen N K (ℓ + 1) = (K - 1) * N * K ^ ℓ := by
  cases K with
  | zero =>
    cases ℓ with
    | zero => simp [stepLen_def, breakingState_succ]
    | succ m => simp [stepLen_def, breakingState_succ]
  | succ K' =>
    have h1 : breakingState N (K' + 1) (ℓ + 2) - breakingState N (K' + 1) (ℓ + 1) =
        ((K' * N * (K' + 1) ^ ℓ : ℕ) : ℤ) := by
      rw [breakingState_succ, breakingState_succ, pow_succ]; push_cast; ring
    rw [stepLen_def, h1, Int.toNat_natCast]; simp

theorem natCast_stepLen {N K ℓ : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) :
    (stepLen N K ℓ : ℤ) = breakingState N K (ℓ + 1) - breakingState N K ℓ :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (strictMono_breakingState hN hK (Nat.lt_succ_self ℓ)).le)

theorem breakingState_add_stepLen {N K ℓ : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) :
    breakingState N K ℓ + (stepLen N K ℓ : ℤ) = breakingState N K (ℓ + 1) := by
  rw [natCast_stepLen hN hK]; ring

theorem stepLen_pos {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) (ℓ : ℕ) : 0 < stepLen N K ℓ := by
  cases ℓ with
  | zero => rw [stepLen_zero]; omega
  | succ m =>
    rw [stepLen_succ]
    have hK1 : 1 ≤ K - 1 := by omega
    positivity

/-- Predicate asserting that `z : ℤ` belongs to the set `ℬ = {B_ℓ : ℓ ≥ 0}` of breaking states. -/
def isBreakingState (N K : ℕ) (z : ℤ) : Prop :=
  ∃ ℓ : ℕ, breakingState N K ℓ = z

theorem isBreakingState_iff (N K : ℕ) (z : ℤ) :
    isBreakingState N K z ↔ ∃ ℓ : ℕ, breakingState N K ℓ = z :=
  Iff.rfl

@[simp]
theorem isBreakingState_breakingState (N K ℓ : ℕ) :
    isBreakingState N K (breakingState N K ℓ) :=
  ⟨ℓ, rfl⟩

theorem not_isBreakingState_of_neg {N K : ℕ} {z : ℤ} (hz : z < 0) :
    ¬ isBreakingState N K z := by
  rintro ⟨ℓ, rfl⟩
  exact not_le_of_gt hz (breakingState_nonneg N K ℓ)

end BreakingStates

/-! ### Associated Markov Chain `Y^(n)` on `ℤ` -/

section MarkovChain

/-- One-step transition measure of the associated Markov chain `Y^(n)` at state `z : ℤ`. -/
noncomputable def yStepMeasure (N K : ℕ) (p : ℕ → ℝ) (z : ℤ) : Measure ℤ := by
  classical
  exact if h : isBreakingState N K z then
    let ℓ := Classical.choose h
    ENNReal.ofReal (p ℓ) • Measure.dirac (z + 1) +
      ENNReal.ofReal (1 - p ℓ) • Measure.dirac (-(stepLen N K ℓ : ℤ) + 1)
  else
    Measure.dirac (z + 1)

theorem yStepMeasure_of_not_isBreakingState {N K : ℕ} (p : ℕ → ℝ) {z : ℤ}
    (hz : ¬ isBreakingState N K z) :
    yStepMeasure N K p z = Measure.dirac (z + 1) := by
  classical
  unfold yStepMeasure
  exact dite_eq_right hz

theorem yStepMeasure_breakingState {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) (p : ℕ → ℝ) (ℓ : ℕ) :
    yStepMeasure N K p (breakingState N K ℓ) =
      ENNReal.ofReal (p ℓ) • Measure.dirac (breakingState N K ℓ + 1) +
        ENNReal.ofReal (1 - p ℓ) • Measure.dirac (-(stepLen N K ℓ : ℤ) + 1) := by
  classical
  have h : isBreakingState N K (breakingState N K ℓ) := isBreakingState_breakingState N K ℓ
  have hchoose : Classical.choose h = ℓ :=
    breakingState_injective hN hK (Classical.choose_spec h)
  unfold yStepMeasure
  rw [dite_eq_left h]
  dsimp only
  rw [hchoose]

theorem isProbabilityMeasure_yStepMeasure {N K : ℕ} {p : ℕ → ℝ}
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) (z : ℤ) :
    IsProbabilityMeasure (yStepMeasure N K p z) := by
  classical
  constructor
  unfold yStepMeasure
  by_cases h : isBreakingState N K z
  · rw [dite_eq_left h]
    dsimp only
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    set ℓ := Classical.choose h
    rw [← ENNReal.ofReal_add (hp0 ℓ) (sub_nonneg.mpr (hp1 ℓ))]
    simp
  · rw [dite_eq_right h]
    simp

/-- One-step Markov transition kernel of `Y^(n)` on `ℤ`. -/
@[expose] noncomputable def yKernel (N K : ℕ) (p : ℕ → ℝ)
    (_hp0 : ∀ ℓ, 0 ≤ p ℓ) (_hp1 : ∀ ℓ, p ℓ ≤ 1) : Kernel ℤ ℤ where
  toFun := yStepMeasure N K p
  measurable' := Measurable.of_discrete

@[simp]
theorem yKernel_apply (N K : ℕ) (p : ℕ → ℝ)
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) (z : ℤ) :
    yKernel N K p hp0 hp1 z = yStepMeasure N K p z := rfl

instance isMarkovKernel_yKernel (N K : ℕ) (p : ℕ → ℝ)
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) :
    IsMarkovKernel (yKernel N K p hp0 hp1) :=
  ⟨fun z ↦ isProbabilityMeasure_yStepMeasure hp0 hp1 z⟩

/-- Canonical trajectory law of the associated Markov chain `(Y^(n))_{n ≥ 0}` started at `0`. -/
@[expose] noncomputable def yChainLaw (N K : ℕ) (p : ℕ → ℝ)
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) : Measure (ℕ → ℤ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ)) (yKernel N K p hp0 hp1)

theorem yChainLaw_eq_markovChainLaw (N K : ℕ) (p : ℕ → ℝ)
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) :
    yChainLaw N K p hp0 hp1 =
      TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ)) (yKernel N K p hp0 hp1) :=
  rfl

instance isProbabilityMeasure_yChainLaw (N K : ℕ) (p : ℕ → ℝ)
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) :
    IsProbabilityMeasure (yChainLaw N K p hp0 hp1) := by
  unfold yChainLaw
  infer_instance

end MarkovChain

/-! ### Path Properties, Return Times, and Excursion Durations -/

section PathAndRenewal

/-- Recursive return times `T_0 = 0`, `T_{k + 1} = inf {n > T_k : Y^(n) = 0}` to state `0`. -/
@[expose] noncomputable def returnTime : ℕ → (ℕ → ℤ) → ℕ
  | 0, _ => 0
  | k + 1, ω => sInf {n : ℕ | returnTime k ω < n ∧ ω n = 0}

@[simp]
theorem returnTime_zero (ω : ℕ → ℤ) : returnTime 0 ω = 0 := rfl

theorem returnTime_succ (k : ℕ) (ω : ℕ → ℤ) :
    returnTime (k + 1) ω = sInf {n : ℕ | returnTime k ω < n ∧ ω n = 0} := rfl

/-- Excursion duration `M_k = T_{k + 1} - T_k` between consecutive visits to `0`. -/
@[expose] noncomputable def excursionLen (k : ℕ) (ω : ℕ → ℤ) : ℕ :=
  returnTime (k + 1) ω - returnTime k ω

theorem excursionLen_def (k : ℕ) (ω : ℕ → ℤ) :
    excursionLen k ω = returnTime (k + 1) ω - returnTime k ω := rfl

theorem returnTime_eq_sum_excursionLen {k : ℕ} {ω : ℕ → ℤ}
    (hmono : ∀ i < k, returnTime i ω ≤ returnTime (i + 1) ω) :
    returnTime k ω = ∑ i ∈ Finset.range k, excursionLen i ω := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih (fun i hi ↦ hmono i (Nat.lt_succ_of_lt hi)), excursionLen_def]
    have hm : returnTime m ω ≤ returnTime (m + 1) ω := hmono m (Nat.lt_succ_self m)
    omega

private theorem measurable_of_preimage_singleton_nat {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ}
    (hf : ∀ r : ℕ, MeasurableSet (f ⁻¹' {r})) : Measurable f := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦ hf r

private theorem dirac_singleton_eq_zero {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a b : α} (hab : b ≠ a) : (Measure.dirac a) {b} = 0 := by
  rw [Measure.dirac_apply' a (measurableSet_singleton b),
    Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hab.symm) 1]

private theorem dirac_singleton_eq_one {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) : (Measure.dirac a) {a} = 1 := by
  rw [Measure.dirac_apply' a (measurableSet_singleton a),
    Set.indicator_of_mem (Set.mem_singleton a), Pi.one_apply]

theorem measurable_returnTime (k : ℕ) : Measurable (returnTime k) := by
  induction k with
  | zero => exact measurable_const
  | succ m ih =>
    refine measurable_of_preimage_singleton_nat fun r ↦ ?_
    have hset : returnTime (m + 1) ⁻¹' {r} =
        {ω : ℕ → ℤ | sInf {n : ℕ | returnTime m ω < n ∧ ω n = 0} = r} := rfl
    rw [hset]
    by_cases hr : r = 0
    · subst hr
      have heq : {ω : ℕ → ℤ | sInf {n : ℕ | returnTime m ω < n ∧ ω n = 0} = 0} =
          ⋂ n : ℕ, {ω : ℕ → ℤ | returnTime m ω < n ∧ ω n = 0}ᶜ := by
        ext ω
        simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
        constructor
        · intro h n hn
          have hmem : 0 ∈ {n : ℕ | returnTime m ω < n ∧ ω n = 0} := h ▸ Nat.sInf_mem ⟨n, hn⟩
          exact Nat.not_lt_zero _ hmem.1
        · intro hall
          have hemp : {n : ℕ | returnTime m ω < n ∧ ω n = 0} = ∅ := by
            ext n; simp [hall n]
          simp [hemp]
      rw [heq]
      refine MeasurableSet.iInter fun n ↦ MeasurableSet.compl ?_
      exact (measurableSet_lt ih measurable_const).inter
        ((measurable_pi_apply n) (measurableSet_singleton 0))
    · have heq : {ω : ℕ → ℤ | sInf {n : ℕ | returnTime m ω < n ∧ ω n = 0} = r} =
          ({ω : ℕ → ℤ | returnTime m ω < r ∧ ω r = 0} ∩
            ⋂ j ∈ Finset.range r, {ω : ℕ → ℤ | returnTime m ω < j ∧ ω j = 0}ᶜ) := by
        ext ω
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
        constructor
        · intro h
          have hne : {n : ℕ | returnTime m ω < n ∧ ω n = 0}.Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            simp [hemp] at h
            exact hr h.symm
          have hmem : r ∈ {n : ℕ | returnTime m ω < n ∧ ω n = 0} := h ▸ Nat.sInf_mem hne
          refine ⟨hmem, fun j hj hjm ↦ ?_⟩
          have hle : r ≤ j := h ▸ Nat.sInf_le hjm
          omega
        · rintro ⟨hr_mem, hall⟩
          refine le_antisymm (Nat.sInf_le hr_mem) ?_
          by_contra hlt
          push Not at hlt
          exact hall _ hlt (Nat.sInf_mem (s := {n : ℕ | returnTime m ω < n ∧ ω n = 0}) ⟨r, hr_mem⟩)
      rw [heq]
      refine ((measurableSet_lt ih measurable_const).inter
        ((measurable_pi_apply r) (measurableSet_singleton 0))).inter ?_
      refine Finset.measurableSet_biInter _ fun j _ ↦ MeasurableSet.compl ?_
      exact (measurableSet_lt ih measurable_const).inter
        ((measurable_pi_apply j) (measurableSet_singleton 0))

theorem measurable_excursionLen (k : ℕ) : Measurable (excursionLen k) :=
  (measurable_returnTime (k + 1)).sub (measurable_returnTime k)

private theorem measure_inter_eq_of_ae_full {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s t : Set Ω} (ht : ∀ᵐ ω ∂μ, ω ∈ t) : μ (s ∩ t) = μ s := by
  have hdiff : μ (s \ t) = 0 := measure_mono_null (fun _ h ↦ h.2) (ae_iff.mp ht)
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  calc μ s = μ (s ∩ t ∪ s \ t) := by rw [Set.inter_union_sdiff]
    _ ≤ μ (s ∩ t) + μ (s \ t) := measure_union_le _ _
    _ = μ (s ∩ t) := by rw [hdiff, add_zero]

/-- Valid sample-path transition support for `(Y^(n))`. -/
def IsValidYPath (N K : ℕ) (ω : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨
    ∃ ℓ : ℕ, ω n = breakingState N K ℓ ∧ ω (n + 1) = -(stepLen N K ℓ : ℤ) + 1

private theorem step_mem_support_of_yStepMeasure_ne_zero {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {p : ℕ → ℝ} {z w : ℤ} (hne : yStepMeasure N K p z {w} ≠ 0) :
    w = z + 1 ∨ ∃ ℓ : ℕ, z = breakingState N K ℓ ∧ w = -(stepLen N K ℓ : ℤ) + 1 := by
  by_cases h : isBreakingState N K z
  · obtain ⟨ℓ, rfl⟩ := h
    rw [yStepMeasure_breakingState hN hK p ℓ] at hne
    by_cases hw1 : w = breakingState N K ℓ + 1
    · exact Or.inl hw1
    · by_cases hw2 : w = -(stepLen N K ℓ : ℤ) + 1
      · exact Or.inr ⟨ℓ, rfl, hw2⟩
      · exfalso
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          dirac_singleton_eq_zero hw1, dirac_singleton_eq_zero hw2, mul_zero, add_zero] at hne
        exact hne rfl
  · rw [yStepMeasure_of_not_isBreakingState p h] at hne
    left
    by_contra hw
    exact hne (dirac_singleton_eq_zero hw)

theorem ae_validYPath {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) (p : ℕ → ℝ)
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) :
    ∀ᵐ ω ∂yChainLaw N K p hp0 hp1, ω 0 = 0 ∧ IsValidYPath N K ω := by
  rw [yChainLaw_eq_markovChainLaw]
  have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (yKernel N K p hp0 hp1) (0 : ℤ)
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
      (yKernel N K p hp0 hp1), yStepMeasure N K p (ω n) {ω (n + 1)} ≠ 0 := by
    intro n
    set P := TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ)) (yKernel N K p hp0 hp1)
    set κ := yKernel N K p hp0 hp1
    set S : Set (ℤ × ℤ) := {q | yStepMeasure N K p q.1 {q.2} = 0}
    have hmeasS : MeasurableSet S := MeasurableSet.of_discrete
    have hpair : P.map (fun ω : ℕ → ℤ ↦ (ω n, ω (n + 1))) = (P.map (fun ω ↦ ω n)) ⊗ₘ κ :=
      TauCeti.Probability.markovChainLaw_map_pair_succ (Measure.dirac (0 : ℤ)) κ n
    have hnull : P ((fun ω : ℕ → ℤ ↦ (ω n, ω (n + 1))) ⁻¹' S) = 0 := by
      rw [← Measure.map_apply (by fun_prop) hmeasS, hpair, Measure.compProd_apply hmeasS]
      refine (lintegral_eq_zero_iff (Measurable.of_discrete)).mpr (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [yKernel_apply, Pi.zero_apply]
      by_cases hb : isBreakingState N K z
      · obtain ⟨ℓ, rfl⟩ := hb
        rw [yStepMeasure_breakingState hN hK p ℓ]
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hd1 : ENNReal.ofReal (p ℓ) *
            (Measure.dirac (breakingState N K ℓ + 1))
              (Prod.mk (breakingState N K ℓ) ⁻¹' S) = 0 := by
          by_cases hpz : p ℓ = 0
          · simp [hpz]
          · have hnot : breakingState N K ℓ + 1 ∉ Prod.mk (breakingState N K ℓ) ⁻¹' S := by
              simp only [S, mem_preimage, mem_ofPred_eq, yStepMeasure_breakingState hN hK p ℓ,
                FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
                add_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero]
              rintro ⟨h1 | h2, _⟩
              · exact hpz (le_antisymm h1 (hp0 ℓ))
              · simp at h2
            rw [Measure.dirac_apply' (breakingState N K ℓ + 1) MeasurableSet.of_discrete,
              Set.indicator_of_notMem hnot, mul_zero]
        have hd2 : ENNReal.ofReal (1 - p ℓ) *
            (Measure.dirac (-(stepLen N K ℓ : ℤ) + 1))
              (Prod.mk (breakingState N K ℓ) ⁻¹' S) = 0 := by
          by_cases hpz : 1 - p ℓ = 0
          · simp [hpz]
          · have hnot : -(stepLen N K ℓ : ℤ) + 1 ∉ Prod.mk (breakingState N K ℓ) ⁻¹' S := by
              simp only [S, mem_preimage, mem_ofPred_eq, yStepMeasure_breakingState hN hK p ℓ,
                FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
                add_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero]
              rintro ⟨_, h1 | h2⟩
              · exact hpz (le_antisymm h1 (sub_nonneg.mpr (hp1 ℓ)))
              · simp at h2
            rw [Measure.dirac_apply' (-(stepLen N K ℓ : ℤ) + 1) MeasurableSet.of_discrete,
              Set.indicator_of_notMem hnot, mul_zero]
        rw [hd1, hd2, add_zero]
      · rw [yStepMeasure_of_not_isBreakingState p hb]
        have hnot : z + 1 ∉ Prod.mk z ⁻¹' S := by
          simp only [S, mem_preimage, mem_ofPred_eq, yStepMeasure_of_not_isBreakingState p hb]
          simp
        rw [Measure.dirac_apply' (z + 1) MeasurableSet.of_discrete, Set.indicator_of_notMem hnot]
    exact measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [h0, ae_all_iff.mpr hstep] with ω hω0 hω
  exact ⟨hω0, fun n ↦ step_mem_support_of_yStepMeasure_ne_zero hN hK (hω n)⟩

theorem IsValidYPath.step_le_succ {N K : ℕ} {ω : ℕ → ℤ} (hω : IsValidYPath N K ω) (n : ℕ) :
    ω (n + 1) ≤ ω n + 1 := by
  rcases hω n with h1 | ⟨ℓ, hℓ1, hℓ2⟩
  · exact h1.le
  · rw [hℓ1, hℓ2]
    have hb : 0 ≤ breakingState N K ℓ := breakingState_nonneg N K ℓ
    have hs : (0 : ℤ) ≤ stepLen N K ℓ := Nat.cast_nonneg _
    linarith

theorem IsValidYPath.apply_le_nat {N K : ℕ} {ω : ℕ → ℤ} (hω0 : ω 0 = 0)
    (hω : IsValidYPath N K ω) (n : ℕ) :
    ω n ≤ (n : ℤ) := by
  induction n with
  | zero => simp [hω0]
  | succ m ih => have := hω.step_le_succ m; push_cast; linarith

theorem IsValidYPath.succ_of_neg {N K : ℕ} {ω : ℕ → ℤ} (hω : IsValidYPath N K ω)
    {n : ℕ} (hn : ω n < 0) :
    ω (n + 1) = ω n + 1 := by
  rcases hω n with h1 | ⟨ℓ, hℓ, _⟩
  · exact h1
  · exact absurd ⟨ℓ, hℓ.symm⟩ (not_isBreakingState_of_neg hn)

theorem IsValidYPath.add_of_neg_nat {N K : ℕ} {ω : ℕ → ℤ} (hω : IsValidYPath N K ω)
    {m d : ℕ} (hm : ω m = -(d : ℤ)) :
    ∀ j ≤ d, ω (m + j) = -(d : ℤ) + (j : ℤ) := by
  intro j hj
  induction j with
  | zero => simp [hm]
  | succ i ih =>
    have hi : i < d := Nat.lt_of_succ_le hj
    have hneg : ω (m + i) < 0 := by
      rw [ih hi.le]; have : (i : ℤ) < d := Nat.cast_lt.mpr hi; linarith
    rw [← Nat.add_assoc, hω.succ_of_neg hneg, ih hi.le]; push_cast; ring

theorem IsValidYPath.hits_zero_after_jump {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {ω : ℕ → ℤ} (hω : IsValidYPath N K ω) {m ℓ : ℕ}
    (hjump : ω (m + 1) = -(stepLen N K ℓ : ℤ) + 1) :
    ω (m + stepLen N K ℓ) = 0 ∧ ∀ j, 0 < j → j < stepLen N K ℓ → ω (m + j) < 0 := by
  have hs : 1 ≤ stepLen N K ℓ := stepLen_pos hN hK ℓ
  set d := stepLen N K ℓ - 1
  have hd : (stepLen N K ℓ : ℤ) = (d : ℤ) + 1 := by
    have : stepLen N K ℓ = d + 1 := by omega
    exact_mod_cast this
  have hwalk := hω.add_of_neg_nat (by linarith : ω (m + 1) = -(d : ℤ))
  refine ⟨?_, ?_⟩
  · have h1 := hwalk d le_rfl
    have heq : m + 1 + d = m + stepLen N K ℓ := by omega
    rw [heq] at h1; linarith
  · intro j hj0 hjlt
    have h1 := hwalk (j - 1) (by omega)
    have heq : m + 1 + (j - 1) = m + j := by omega
    rw [heq] at h1
    have hj' : (j : ℤ) < (d : ℤ) + 1 := by
      have : j < d + 1 := by omega
      exact_mod_cast this
    have hjm1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by
      have : j = (j - 1) + 1 := by omega
      have hcast : (j : ℤ) = ((j - 1 : ℕ) : ℤ) + 1 := by exact_mod_cast this
      linarith
    linarith

/-- If a valid path never visits `0` strictly after time `t`, it moves deterministically by `+1`
at every step from `t + 1` onward. -/
theorem IsValidYPath.succ_eq_add_one_of_forall_ne_zero {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {ω : ℕ → ℤ} (hω : IsValidYPath N K ω) {t : ℕ} (hne : ∀ n, t < n → ω n ≠ 0) :
    ∀ m, t + 1 ≤ m → ω (m + 1) = ω m + 1 := by
  intro m hm
  rcases hω m with h1 | ⟨ℓ, _, hjump⟩
  · exact h1
  · have hzero := (hω.hits_zero_after_jump hN hK hjump).1
    have hs := stepLen_pos hN hK ℓ
    exact absurd hzero (hne (m + stepLen N K ℓ) (by omega))

private def linearUpWord (z₀ : ℤ) (M : ℕ) : Fin (M + 1) → ℤ :=
  fun i ↦ z₀ + (i.val : ℤ)

private theorem prod_le_prod_subset_of_le_one {ι : Type*} {s t : Finset ι}
    (hst : s ⊆ t) {f : ι → ℝ≥0∞} (hf : ∀ i ∈ t, f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  have h1 : ∏ i ∈ t \ s, f i ≤ 1 :=
    Finset.prod_le_one fun i hi ↦ hf i (Finset.mem_sdiff.mp hi).1
  calc (∏ i ∈ t \ s, f i) * (∏ i ∈ s, f i) ≤ 1 * (∏ i ∈ s, f i) :=
        mul_le_mul_of_nonneg_right h1 zero_le
    _ = ∏ i ∈ s, f i := one_mul _

private theorem weight_linearUpWord_le {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) {p : ℕ → ℝ}
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) (hp_half : ∀ ℓ, p ℓ ≤ 1 / 2)
    {t L : ℕ} (hL : t + 2 ≤ L) {z₀ : ℤ} (hz1 : 1 ≤ z₀) (hzt : z₀ ≤ (t + 1 : ℤ)) :
    let M := (breakingState N K (L + 1)).toNat
    (∏ i : Fin M, yStepMeasure N K p (linearUpWord z₀ M i.castSucc)
      {linearUpWord z₀ M i.succ}) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (L - (t + 1))) := by
  intro M
  have hM_ge : breakingState N K (L + 1) ≤ (M : ℤ) :=
    Int.self_le_toNat (breakingState N K (L + 1))
  have hstep_le : ∀ i : Fin M,
      yStepMeasure N K p (linearUpWord z₀ M i.castSucc) {linearUpWord z₀ M i.succ} ≤ 1 := by
    intro i
    have : IsProbabilityMeasure (yStepMeasure N K p (linearUpWord z₀ M i.castSucc)) :=
      isProbabilityMeasure_yStepMeasure hp0 hp1 (linearUpWord z₀ M i.castSucc)
    exact prob_le_one
  have hinj : ∀ ℓ ∈ Finset.Ico (t + 2) (L + 1),
      ∃ i : Fin M, linearUpWord z₀ M i.castSucc = breakingState N K ℓ := by
    intro ℓ hℓ
    rw [Finset.mem_Ico] at hℓ
    have hb_ge_t : (t + 1 : ℤ) ≤ breakingState N K ℓ := by
      have hge := breakingState_ge_self hN hK ℓ
      have htl : t + 1 ≤ ℓ := by omega
      have : (t + 1 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast htl
      linarith
    have hb_lt_L : breakingState N K ℓ < breakingState N K (L + 1) :=
      strictMono_breakingState hN hK (by omega)
    set idx := (breakingState N K ℓ - z₀).toNat
    have hidx_cast : (idx : ℤ) = breakingState N K ℓ - z₀ := Int.toNat_of_nonneg (by linarith)
    have hidx_lt : idx < M := by
      have : (idx : ℤ) < (M : ℤ) := by linarith
      exact Nat.cast_lt.mp this
    refine ⟨⟨idx, hidx_lt⟩, ?_⟩
    simp only [linearUpWord, Fin.val_castSucc, hidx_cast]; ring
  let f : ℕ → Fin M := fun ℓ ↦
    if h : ℓ ∈ Finset.Ico (t + 2) (L + 1) then Classical.choose (hinj ℓ h)
    else ⟨0, by
      have hpos : 0 < breakingState N K (L + 1) :=
        breakingState_pos hN (by omega) (by omega)
      have : (0 : ℤ) < (M : ℤ) := by linarith
      exact Nat.cast_lt.mp this⟩
  have hf_inj : Set.InjOn f (Finset.Ico (t + 2) (L + 1)) := by
    intro ℓ₁ h1 ℓ₂ h2 heq
    rw [Finset.mem_coe] at h1 h2
    have hf1 : f ℓ₁ = Classical.choose (hinj ℓ₁ h1) := dite_eq_left h1
    have hf2 : f ℓ₂ = Classical.choose (hinj ℓ₂ h2) := dite_eq_left h2
    have heq' : Classical.choose (hinj ℓ₁ h1) = Classical.choose (hinj ℓ₂ h2) := by
      rw [← hf1, ← hf2]; exact heq
    have hs1 := Classical.choose_spec (hinj ℓ₁ h1)
    have hs2 := Classical.choose_spec (hinj ℓ₂ h2)
    have hcast : linearUpWord z₀ M (Classical.choose (hinj ℓ₁ h1)).castSucc =
        linearUpWord z₀ M (Classical.choose (hinj ℓ₂ h2)).castSucc := by rw [heq']
    exact breakingState_injective hN hK (hs1.symm.trans (hcast.trans hs2))
  have hprod_le :
      (∏ i : Fin M, yStepMeasure N K p (linearUpWord z₀ M i.castSucc)
        {linearUpWord z₀ M i.succ}) ≤
      ∏ ℓ ∈ Finset.Ico (t + 2) (L + 1),
        yStepMeasure N K p (linearUpWord z₀ M (f ℓ).castSucc)
          {linearUpWord z₀ M (f ℓ).succ} := by
    rw [← Finset.prod_image
      (f := fun i : Fin M ↦ yStepMeasure N K p (linearUpWord z₀ M i.castSucc)
        {linearUpWord z₀ M i.succ}) (g := f) hf_inj]
    exact prod_le_prod_subset_of_le_one (Finset.subset_univ _) fun i _ ↦ hstep_le i
  refine hprod_le.trans ?_
  have hterm : ∀ ℓ ∈ Finset.Ico (t + 2) (L + 1),
      yStepMeasure N K p (linearUpWord z₀ M (f ℓ).castSucc)
        {linearUpWord z₀ M (f ℓ).succ} ≤ ENNReal.ofReal (1 / 2) := by
    intro ℓ hℓ
    have hf_eq : f ℓ = Classical.choose (hinj ℓ hℓ) := dite_eq_left hℓ
    have hspec : linearUpWord z₀ M (f ℓ).castSucc = breakingState N K ℓ := by
      rw [hf_eq]; exact Classical.choose_spec (hinj ℓ hℓ)
    have hsucc : linearUpWord z₀ M (f ℓ).succ = breakingState N K ℓ + 1 := by
      have : linearUpWord z₀ M (f ℓ).succ = linearUpWord z₀ M (f ℓ).castSucc + 1 := by
        simp only [linearUpWord, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
      rw [this, hspec]
    rw [hspec, hsucc, yStepMeasure_breakingState hN hK p ℓ]
    have hne_jump : breakingState N K ℓ + 1 ≠ -(stepLen N K ℓ : ℤ) + 1 := by
      have hb : 0 ≤ breakingState N K ℓ := breakingState_nonneg N K ℓ
      have hs : (0 : ℤ) < stepLen N K ℓ := Nat.cast_pos.mpr (stepLen_pos hN hK ℓ)
      linarith
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      dirac_singleton_eq_one, dirac_singleton_eq_zero hne_jump, mul_one, mul_zero, add_zero]
    exact ENNReal.ofReal_le_ofReal (hp_half ℓ)
  calc (∏ ℓ ∈ Finset.Ico (t + 2) (L + 1),
        yStepMeasure N K p (linearUpWord z₀ M (f ℓ).castSucc)
          {linearUpWord z₀ M (f ℓ).succ})
      ≤ ∏ _ ∈ Finset.Ico (t + 2) (L + 1), ENNReal.ofReal (1 / 2) := by
        gcongr with ℓ hℓ
        exact hterm ℓ hℓ
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (L - (t + 1))) := by
        simp only [Finset.prod_const, Nat.card_Ico]
        have hsub : L + 1 - (t + 2) = L - (t + 1) := by omega
        rw [hsub, ← ENNReal.ofReal_pow (by positivity)]

/-- Under `p ℓ ≤ 1 / 2`, the chain almost surely visits `0` infinitely often. -/
theorem ae_infinite_zero_yChainLaw {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) {p : ℕ → ℝ}
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) (hp_half : ∀ ℓ, p ℓ ≤ 1 / 2) :
    ∀ᵐ ω ∂yChainLaw N K p hp0 hp1, {n : ℕ | ω n = 0}.Infinite := by
  have hno_escape : ∀ t : ℕ, yChainLaw N K p hp0 hp1 {ω : ℕ → ℤ | ∀ n, t < n → ω n ≠ 0} = 0 := by
    intro t
    have hvalid : ∀ᵐ ω ∂yChainLaw N K p hp0 hp1, ω ∈ {ω | ω 0 = 0 ∧ IsValidYPath N K ω} :=
      ae_validYPath hN hK p hp0 hp1
    suffices h : ∀ L : ℕ, t + 2 ≤ L →
        yChainLaw N K p hp0 hp1 {ω : ℕ → ℤ | ∀ n, t < n → ω n ≠ 0} ≤
          ENNReal.ofReal (((t + 1 : ℝ)) * (1 / 2 : ℝ) ^ (L - (t + 1))) by
      have htend :
          Tendsto (fun m : ℕ ↦ ENNReal.ofReal (((t + 1 : ℝ)) * (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have hpow_tend : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        simpa using hpow_tend.const_mul (t + 1 : ℝ)
      refine le_antisymm (ge_of_tendsto' htend fun m ↦ ?_) zero_le
      have := h (m + (t + 2)) (by omega)
      have hsub : m + (t + 2) - (t + 1) = m + 1 := by omega
      rw [hsub] at this
      refine this.trans (ENNReal.ofReal_le_ofReal ?_)
      have hpow : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ m)
      nlinarith [show (0 : ℝ) ≤ (t + 1 : ℝ) by positivity]
    intro L hL
    let M := (breakingState N K (L + 1)).toNat
    let W := Finset.Icc (1 : ℤ) (t + 1)
    have hsub : {ω : ℕ → ℤ | ∀ n, t < n → ω n ≠ 0} ∩ {ω | ω 0 = 0 ∧ IsValidYPath N K ω} ⊆
        ⋃ z₀ ∈ W, {ω : ℕ → ℤ | ∀ i : Fin (M + 1), ω (t + 1 + i.val) = linearUpWord z₀ M i} := by
      rintro ω ⟨hne, hω0, hωv⟩
      have hpos1 : 0 < ω (t + 1) := by
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · set d := (-ω (t + 1)).toNat
          have hd : ω (t + 1) = -(d : ℤ) := by
            have : ((-ω (t + 1)).toNat : ℤ) = -ω (t + 1) := Int.toNat_of_nonneg (by linarith)
            linarith
          have h0 := hωv.add_of_neg_nat hd d le_rfl
          simp only [neg_add_cancel] at h0
          exact hne (t + 1 + d) (by omega) h0
        · exact hne (t + 1) (by omega) heq
      have hle1 : ω (t + 1) ≤ (t + 1 : ℤ) := by
        have h1 := hωv.apply_le_nat hω0 (t + 1); push_cast at h1; exact h1
      refine mem_biUnion (Finset.mem_Icc.mpr ⟨by linarith, hle1⟩) ?_
      intro i
      induction i using Fin.induction with
      | zero => simp [linearUpWord]
      | succ j ih =>
        have hstep := hωv.succ_eq_add_one_of_forall_ne_zero hN hK hne (t + 1 + j.val) (by omega)
        have heq : t + 1 + j.succ.val = (t + 1 + j.val) + 1 := by simp [Nat.add_assoc]
        rw [heq, hstep]
        dsimp only [linearUpWord] at ih ⊢
        rw [Fin.val_castSucc] at ih
        rw [ih, Fin.val_succ]
        push_cast
        ring
    rw [← measure_inter_eq_of_ae_full hvalid]
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hshift : ∀ z₀ ∈ W,
        yChainLaw N K p hp0 hp1
            {ω : ℕ → ℤ | ∀ i : Fin (M + 1), ω (t + 1 + i.val) = linearUpWord z₀ M i} ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (L - (t + 1))) := by
      intro z₀ hzW
      rw [Finset.mem_Icc] at hzW
      rw [yChainLaw_eq_markovChainLaw]
      set P := TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ)) (yKernel N K p hp0 hp1)
      set κ := yKernel N K p hp0 hp1
      have : IsMarkovKernel κ := isMarkovKernel_yKernel N K p hp0 hp1
      have hpow_markov : ∀ n : ℕ, IsMarkovKernel (κ ^ n) := by
        intro n
        induction n with
        | zero => exact inferInstanceAs (IsMarkovKernel Kernel.id)
        | succ k ih => exact inferInstanceAs (IsMarkovKernel ((κ ^ k) ∘ₖ κ))
      have := hpow_markov (t + 1)
      have hmap_shift : P.map (TauCeti.Probability.shift ℤ)^[t + 1] =
          TauCeti.Probability.markovChainLaw ((κ ^ (t + 1) : Kernel ℤ ℤ) ∘ₘ Measure.dirac (0 : ℤ))
            κ :=
        Measure.markovChainLaw_map_shift_iterate (Measure.dirac (0 : ℤ)) κ (t + 1)
      have hset_eq :
          {ω : ℕ → ℤ | ∀ i : Fin (M + 1), ω (t + 1 + i.val) = linearUpWord z₀ M i} =
          (TauCeti.Probability.shift ℤ)^[t + 1] ⁻¹'
            ((fun x (i : Fin (M + 1)) ↦ x i.1) ⁻¹' {linearUpWord z₀ M}) := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff,
          TauCeti.Probability.shift_iterate_apply]
        exact forall_congr' fun i ↦ by rw [Nat.add_comm i.val (t + 1)]
      rw [hset_eq, ← Measure.map_apply (TauCeti.Probability.measurable_shift_iterate (t + 1))
            ((measurableSet_singleton _).preimage (by fun_prop)),
          hmap_shift, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
          TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
      have hinit_le : (((κ ^ (t + 1) : Kernel ℤ ℤ) ∘ₘ Measure.dirac (0 : ℤ))
          {linearUpWord z₀ M 0}) ≤ 1 := prob_le_one
      calc (((κ ^ (t + 1) : Kernel ℤ ℤ) ∘ₘ Measure.dirac (0 : ℤ)) {linearUpWord z₀ M 0}) *
              ∏ i : Fin M, κ (linearUpWord z₀ M i.castSucc) {linearUpWord z₀ M i.succ}
          ≤ 1 * ENNReal.ofReal ((1 / 2 : ℝ) ^ (L - (t + 1))) :=
            mul_le_mul' hinit_le (weight_linearUpWord_le hN hK hp0 hp1 hp_half hL hzW.1 hzW.2)
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (L - (t + 1))) := one_mul _
    refine (Finset.sum_le_sum hshift).trans ?_
    have hcardW : W.card = t + 1 := by simp only [W, Int.card_Icc]; omega
    rw [Finset.sum_const, hcardW, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast (t + 1)]
    push_cast; rfl
  have hall_t : ∀ᵐ ω ∂yChainLaw N K p hp0 hp1, ∀ t : ℕ, ∃ n, t < n ∧ ω n = 0 := by
    rw [ae_all_iff]
    intro t
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hno_escape t)] with ω hω
    by_contra hnot
    push Not at hnot
    exact hω hnot
  filter_upwards [hall_t] with ω hω
  exact Set.infinite_iff_exists_gt.mpr fun a ↦ let ⟨n, hgt, hn0⟩ := hω a; ⟨n, hn0, hgt⟩

theorem returnTime_eq_visitTime {ω : ℕ → ℤ} (h0 : ω 0 = 0)
    (hinf : {n : ℕ | ω n = 0}.Infinite) (k : ℕ) :
    returnTime k ω = TauCeti.visitTime ω 0 k := by
  induction k with
  | zero => rw [returnTime_zero, TauCeti.visitTime_zero_of_eq h0]
  | succ m ih =>
    rw [returnTime_succ, ih]
    refine le_antisymm ?_ ?_
    · refine Nat.sInf_le ⟨?_, TauCeti.apply_visitTime_of_infinite hinf (m + 1)⟩
      exact TauCeti.visitTime_strictMono_of_infinite hinf (Nat.lt_succ_self m)
    · refine le_csInf ⟨TauCeti.visitTime ω 0 (m + 1),
          TauCeti.visitTime_strictMono_of_infinite hinf (Nat.lt_succ_self m),
          TauCeti.apply_visitTime_of_infinite hinf (m + 1)⟩ ?_
      rintro n ⟨hgt, hn0⟩
      have hvc_lt : m < TauCeti.visitCount ω 0 n := by
        have hvc_eq : TauCeti.visitCount ω 0 (TauCeti.visitTime ω 0 m) = m := by
          obtain ⟨r, hr0, hrc⟩ := TauCeti.exists_visitCount_of_infinite hinf m
          rw [← hrc, TauCeti.visitTime_visitCount hr0]
        have h1 : TauCeti.visitCount ω 0 (TauCeti.visitTime ω 0 m + 1) = m + 1 := by
          rw [TauCeti.visitCount_succ_of_eq (TauCeti.apply_visitTime_of_infinite hinf m), hvc_eq]
        have h2 : TauCeti.visitCount ω 0 (TauCeti.visitTime ω 0 m + 1) ≤ TauCeti.visitCount ω 0 n :=
          TauCeti.visitCount_monotone ω 0 (by omega)
        omega
      have hle : TauCeti.visitTime ω 0 (m + 1) ≤ TauCeti.visitTime ω 0 (TauCeti.visitCount ω 0 n) :=
        (TauCeti.visitTime_strictMono_of_infinite hinf).monotone (by omega)
      rwa [TauCeti.visitTime_visitCount hn0] at hle

theorem excursionLen_eq_length_excursion_add_one {ω : ℕ → ℤ} (h0 : ω 0 = 0)
    (hinf : {n : ℕ | ω n = 0}.Infinite) (k : ℕ) :
    excursionLen k ω = (TauCeti.excursion ω 0 k).length + 1 := by
  rw [excursionLen_def, TauCeti.length_excursion,
    returnTime_eq_visitTime h0 hinf (k + 1), returnTime_eq_visitTime h0 hinf k]
  have hlt : TauCeti.visitTime ω 0 k < TauCeti.visitTime ω 0 (k + 1) :=
    TauCeti.visitTime_strictMono_of_infinite hinf (Nat.lt_succ_self k)
  omega

/-- Under `p ℓ ≤ 1 / 2`, the excursion durations `(M_k)_{k ≥ 0}` are mutually independent. -/
theorem iIndepFun_excursionLen {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) {p : ℕ → ℝ}
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) (hp_half : ∀ ℓ, p ℓ ≤ 1 / 2) :
    iIndepFun (fun k ω ↦ (excursionLen k ω : ℝ)) (yChainLaw N K p hp0 hp1) := by
  have hinf := ae_infinite_zero_yChainLaw hN hK hp0 hp1 hp_half
  have h0 := (ae_validYPath hN hK p hp0 hp1).mono fun _ h ↦ h.1
  rw [yChainLaw_eq_markovChainLaw] at hinf h0 ⊢
  have hindep_exc := TauCeti.Probability.iIndepFun_excursionProcess
    (κ := yKernel N K p hp0 hp1) (a₀ := (0 : ℤ)) hinf
  have hcomp := hindep_exc.comp (fun _ (e : List ℤ) ↦ ((e.length + 1 : ℕ) : ℝ))
    (fun _ ↦ Measurable.of_discrete)
  refine hcomp.congr fun k ↦ ?_
  filter_upwards [h0, hinf] with ω hω0 hωinf
  simp [TauCeti.Probability.excursionProcess_apply,
    excursionLen_eq_length_excursion_add_one hω0 hωinf k]

/-- Under `p ℓ ≤ 1 / 2`, the excursion durations `(M_k)_{k ≥ 0}` are identically distributed. -/
theorem identDistrib_excursionLen {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) {p : ℕ → ℝ}
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) (hp_half : ∀ ℓ, p ℓ ≤ 1 / 2) (k : ℕ) :
    IdentDistrib (fun ω ↦ (excursionLen k ω : ℝ)) (fun ω ↦ (excursionLen 0 ω : ℝ))
      (yChainLaw N K p hp0 hp1) (yChainLaw N K p hp0 hp1) := by
  have hinf := ae_infinite_zero_yChainLaw hN hK hp0 hp1 hp_half
  have h0 := (ae_validYPath hN hK p hp0 hp1).mono fun _ h ↦ h.1
  rw [yChainLaw_eq_markovChainLaw] at hinf h0 ⊢
  set P := TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ)) (yKernel N K p hp0 hp1)
  have hlaw_k := TauCeti.Probability.map_excursionProcess_eq_excursionLaw
    (κ := yKernel N K p hp0 hp1) (a₀ := (0 : ℤ)) k
    (hinf.mono fun _ hx ↦ TauCeti.exists_visitCount_of_infinite hx (k + 1))
  have hlaw_0 := TauCeti.Probability.map_excursionProcess_eq_excursionLaw
    (κ := yKernel N K p hp0 hp1) (a₀ := (0 : ℤ)) 0
    (hinf.mono fun _ hx ↦ TauCeti.exists_visitCount_of_infinite hx 1)
  have hae_k : (fun ω : ℕ → ℤ ↦ (excursionLen k ω : ℝ)) =ᵐ[P]
      (fun e : List ℤ ↦ ((e.length + 1 : ℕ) : ℝ)) ∘
        (TauCeti.Probability.excursionProcess (fun n (x : ℕ → ℤ) ↦ x n) 0 k) := by
    filter_upwards [h0, hinf] with ω hω0 hωinf
    simp [TauCeti.Probability.excursionProcess_apply,
      excursionLen_eq_length_excursion_add_one hω0 hωinf k]
  have hae_0 : (fun ω : ℕ → ℤ ↦ (excursionLen 0 ω : ℝ)) =ᵐ[P]
      (fun e : List ℤ ↦ ((e.length + 1 : ℕ) : ℝ)) ∘
        (TauCeti.Probability.excursionProcess (fun n (x : ℕ → ℤ) ↦ x n) 0 0) := by
    filter_upwards [h0, hinf] with ω hω0 hωinf
    simp [TauCeti.Probability.excursionProcess_apply,
      excursionLen_eq_length_excursion_add_one hω0 hωinf 0]
  have hm_len : Measurable (fun e : List ℤ ↦ ((e.length + 1 : ℕ) : ℝ)) := Measurable.of_discrete
  have hm_exc : ∀ j : ℕ, Measurable
      (TauCeti.Probability.excursionProcess (fun n (x : ℕ → ℤ) ↦ x n) 0 j) := fun j ↦ by
    have heq : TauCeti.Probability.excursionProcess (fun n (x : ℕ → ℤ) ↦ x n) 0 j =
        fun x : ℕ → ℤ ↦ TauCeti.excursion x 0 j :=
      funext fun x ↦ TauCeti.Probability.excursionProcess_apply _ 0 j x
    rw [heq]
    exact TauCeti.Probability.measurable_excursion 0 j (measurableSet_singleton 0)
  have hm_cast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  refine ⟨(hm_cast.comp (measurable_excursionLen k)).aemeasurable,
    (hm_cast.comp (measurable_excursionLen 0)).aemeasurable, ?_⟩
  rw [Measure.map_congr hae_k, Measure.map_congr hae_0,
    ← Measure.map_map hm_len (hm_exc k), ← Measure.map_map hm_len (hm_exc 0),
    hlaw_k, hlaw_0]

/-! ### Exact Excursion Structure, Distribution of `M_0`, and Infinite Expectation -/

/-- Canonical finite excursion path of duration `N · K^ℓ` jumping down at breaking state `B_ℓ`. -/
def canonicalExcursionWord (N K ℓ : ℕ) (i : Fin (N * K ^ ℓ + 1)) : ℤ :=
  if (i.val : ℤ) ≤ breakingState N K ℓ then (i.val : ℤ)
  else (i.val : ℤ) - (N * K ^ ℓ : ℤ)

private theorem canonicalExcursionWord_zero (N K ℓ : ℕ) :
    canonicalExcursionWord N K ℓ 0 = 0 := by
  simp [canonicalExcursionWord, breakingState_nonneg]

private theorem canonicalExcursionWord_last {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) (ℓ : ℕ) :
    canonicalExcursionWord N K ℓ ⟨N * K ^ ℓ, Nat.lt_succ_self _⟩ = 0 := by
  have hlt : breakingState N K ℓ < breakingState N K (ℓ + 1) :=
    strictMono_breakingState hN hK (Nat.lt_succ_self ℓ)
  have hB : breakingState N K (ℓ + 1) = (N : ℤ) * (K : ℤ) ^ ℓ := breakingState_succ N K ℓ
  simp only [canonicalExcursionWord]
  split_ifs with h
  · push_cast at h; linarith
  · push_cast; ring

private theorem canonicalExcursionWord_peak {N K ℓ : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) :
    canonicalExcursionWord N K ℓ ⟨(breakingState N K ℓ).toNat, by
      have hlt : breakingState N K ℓ < breakingState N K (ℓ + 1) :=
        strictMono_breakingState hN hK (Nat.lt_succ_self ℓ)
      have hcast : (((breakingState N K ℓ).toNat : ℕ) : ℤ) = breakingState N K ℓ :=
        Int.toNat_of_nonneg (breakingState_nonneg N K ℓ)
      have hB : breakingState N K (ℓ + 1) = (N * K ^ ℓ : ℤ) := breakingState_succ N K ℓ
      have : ((breakingState N K ℓ).toNat : ℤ) < (N * K ^ ℓ : ℤ) := by linarith
      have : (breakingState N K ℓ).toNat < N * K ^ ℓ := by exact_mod_cast this
      omega⟩ = breakingState N K ℓ := by
  have hcast : (((breakingState N K ℓ).toNat : ℕ) : ℤ) = breakingState N K ℓ :=
    Int.toNat_of_nonneg (breakingState_nonneg N K ℓ)
  simp [canonicalExcursionWord, hcast]

private theorem weight_canonicalExcursionWord {N K ℓ : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) (p : ℕ → ℝ) :
    (∏ i : Fin (N * K ^ ℓ),
      yStepMeasure N K p (canonicalExcursionWord N K ℓ i.castSucc)
        {canonicalExcursionWord N K ℓ i.succ}) =
    (∏ j ∈ Finset.range ℓ, ENNReal.ofReal (p j)) * ENNReal.ofReal (1 - p ℓ) := by
  have hB_succ : breakingState N K (ℓ + 1) = (N * K ^ ℓ : ℤ) := breakingState_succ N K ℓ
  have hB_lt : breakingState N K ℓ < breakingState N K (ℓ + 1) :=
    strictMono_breakingState hN hK (Nat.lt_succ_self ℓ)
  set m := (breakingState N K ℓ).toNat
  have hm_cast : (m : ℤ) = breakingState N K ℓ := Int.toNat_of_nonneg (breakingState_nonneg N K ℓ)
  have hm_lt : m < N * K ^ ℓ := by
    have : (m : ℤ) < (N * K ^ ℓ : ℤ) := by linarith
    exact_mod_cast this
  let idxBreak : ℕ → Fin (N * K ^ ℓ) := fun j ↦
    if hj : j < ℓ then
      ⟨(breakingState N K j).toNat, by
        have hlt : breakingState N K j < breakingState N K (ℓ + 1) :=
          strictMono_breakingState hN hK (by omega)
        have hc : (((breakingState N K j).toNat : ℕ) : ℤ) = breakingState N K j :=
          Int.toNat_of_nonneg (breakingState_nonneg N K j)
        have : ((breakingState N K j).toNat : ℤ) < (N * K ^ ℓ : ℤ) := by linarith
        exact_mod_cast this⟩
    else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hm_lt⟩
  have hidx_val : ∀ j (hj : j < ℓ), (idxBreak j).val = (breakingState N K j).toNat := fun j hj ↦ by
    have h1 : idxBreak j = ⟨(breakingState N K j).toNat, _⟩ := dite_eq_left hj
    rw [h1]
  let mFin : Fin (N * K ^ ℓ) := ⟨m, hm_lt⟩
  have hidx_inj : Set.InjOn idxBreak (Finset.range ℓ) := by
    intro j₁ hj1 j₂ hj2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
    have heq' : (breakingState N K j₁).toNat = (breakingState N K j₂).toNat := by
      rw [← hidx_val j₁ hj1, ← hidx_val j₂ hj2, heq]
    have hc1 : (((breakingState N K j₁).toNat : ℕ) : ℤ) = breakingState N K j₁ :=
      Int.toNat_of_nonneg (breakingState_nonneg N K j₁)
    have hc2 : (((breakingState N K j₂).toNat : ℕ) : ℤ) = breakingState N K j₂ :=
      Int.toNat_of_nonneg (breakingState_nonneg N K j₂)
    have hval : breakingState N K j₁ = breakingState N K j₂ := by
      have : (((breakingState N K j₁).toNat : ℕ) : ℤ) = (((breakingState N K j₂).toNat : ℕ) : ℤ) :=
        by exact_mod_cast heq'
      linarith
    exact breakingState_injective hN hK hval
  have hm_not_mem : mFin ∉ (Finset.range ℓ).image idxBreak := by
    rw [Finset.mem_image]
    rintro ⟨j, hj, heq⟩
    rw [Finset.mem_range] at hj
    have heq' : (breakingState N K j).toNat = m := by
      rw [← hidx_val j hj]
      exact congrArg Fin.val heq
    have hc : (((breakingState N K j).toNat : ℕ) : ℤ) = breakingState N K j :=
      Int.toNat_of_nonneg (breakingState_nonneg N K j)
    have hval : breakingState N K j = breakingState N K ℓ := by
      have : (((breakingState N K j).toNat : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast heq'
      linarith
    have := breakingState_injective hN hK hval
    omega
  have hother : ∀ i : Fin (N * K ^ ℓ),
      i ∉ insert mFin ((Finset.range ℓ).image idxBreak) →
      yStepMeasure N K p (canonicalExcursionWord N K ℓ i.castSucc)
        {canonicalExcursionWord N K ℓ i.succ} = 1 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists,
      not_and] at hi
    obtain ⟨hne_m, hne_j⟩ := hi
    have hi_ne_m : i.val ≠ m := fun h ↦ hne_m (Fin.ext h)
    by_cases hle : (i.val : ℤ) ≤ breakingState N K ℓ
    · have hlt_m : (i.val : ℤ) < breakingState N K ℓ := by
        refine lt_of_le_of_ne hle fun h ↦ hi_ne_m ?_
        have : (i.val : ℤ) = (m : ℤ) := by linarith
        exact Nat.cast_injective this
      have hsucc_le : ((i.val + 1 : ℕ) : ℤ) ≤ breakingState N K ℓ := by push_cast; linarith
      have hw0 : canonicalExcursionWord N K ℓ i.castSucc = (i.val : ℤ) := by
        simp [canonicalExcursionWord, hle]
      have hw1 : canonicalExcursionWord N K ℓ i.succ = (i.val : ℤ) + 1 := by
        simp only [canonicalExcursionWord, Fin.val_succ, hsucc_le, ↓reduceIte]; push_cast; ring
      have hnotb : ¬ isBreakingState N K (i.val : ℤ) := by
        rintro ⟨j, hj⟩
        have hj_lt : j < ℓ := (strictMono_breakingState hN hK).lt_iff_lt.mp (hj ▸ hlt_m)
        refine hne_j j hj_lt (Fin.ext ?_)
        rw [hidx_val j hj_lt]
        have hc : (((breakingState N K j).toNat : ℕ) : ℤ) = breakingState N K j :=
          Int.toNat_of_nonneg (breakingState_nonneg N K j)
        have : (((breakingState N K j).toNat : ℕ) : ℤ) = (i.val : ℤ) := by linarith
        exact Nat.cast_injective this
      rw [hw0, hw1, yStepMeasure_of_not_isBreakingState p hnotb]
      simp
    · have hw0 : canonicalExcursionWord N K ℓ i.castSucc = (i.val : ℤ) - (N * K ^ ℓ : ℤ) := by
        simp [canonicalExcursionWord, hle]
      have hnot_succ : ¬ (((i.val + 1 : ℕ) : ℤ) ≤ breakingState N K ℓ) := by
        push_cast; linarith
      have hw1 : canonicalExcursionWord N K ℓ i.succ = (i.val : ℤ) + 1 - (N * K ^ ℓ : ℤ) := by
        simp only [canonicalExcursionWord, Fin.val_succ, hnot_succ, ↓reduceIte]; push_cast; ring
      have hneg : (i.val : ℤ) - (N * K ^ ℓ : ℤ) < 0 := by
        have : (i.val : ℤ) < (N * K ^ ℓ : ℤ) := Nat.cast_lt.mpr i.isLt
        linarith
      rw [hw0, hw1, yStepMeasure_of_not_isBreakingState p (not_isBreakingState_of_neg hneg)]
      have heq : (i.val : ℤ) + 1 - (N * K ^ ℓ : ℤ) = ((i.val : ℤ) - (N * K ^ ℓ : ℤ)) + 1 := by ring
      rw [heq]; simp
  rw [← Finset.prod_subset (Finset.subset_univ (insert mFin ((Finset.range ℓ).image idxBreak)))
        (fun i _ hi ↦ hother i hi),
      Finset.prod_insert hm_not_mem, mul_comm, Finset.prod_image hidx_inj]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hc : (((breakingState N K j).toNat : ℕ) : ℤ) = breakingState N K j :=
      Int.toNat_of_nonneg (breakingState_nonneg N K j)
    have hlt_B : breakingState N K j < breakingState N K ℓ :=
      strictMono_breakingState hN hK hj
    have hw0 : canonicalExcursionWord N K ℓ (idxBreak j).castSucc = breakingState N K j := by
      simp only [canonicalExcursionWord, Fin.val_castSucc, hidx_val j hj, hc, hlt_B.le, ↓reduceIte]
    have hw1 : canonicalExcursionWord N K ℓ (idxBreak j).succ = breakingState N K j + 1 := by
      simp only [canonicalExcursionWord, Fin.val_succ, hidx_val j hj]
      rw [Nat.cast_add, Nat.cast_one, hc]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by linarith : breakingState N K j + 1 ≤
        breakingState N K ℓ) hnot
    rw [hw0, hw1, yStepMeasure_breakingState hN hK p j]
    have hne_jump : breakingState N K j + 1 ≠ -(stepLen N K j : ℤ) + 1 := by
      have hb : 0 ≤ breakingState N K j := breakingState_nonneg N K j
      have hs : (0 : ℤ) < stepLen N K j := Nat.cast_pos.mpr (stepLen_pos hN hK j)
      linarith
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      dirac_singleton_eq_one, dirac_singleton_eq_zero hne_jump, mul_one, mul_zero, add_zero]
  · have hw0 : canonicalExcursionWord N K ℓ mFin.castSucc = breakingState N K ℓ := by
      simp [mFin, canonicalExcursionWord, hm_cast]
    have hnot_succ : ¬ ((m + 1 : ℕ) : ℤ) ≤ breakingState N K ℓ := by push_cast; linarith
    have hw1 : canonicalExcursionWord N K ℓ mFin.succ = -(stepLen N K ℓ : ℤ) + 1 := by
      simp only [mFin, canonicalExcursionWord, Fin.val_succ, hnot_succ, ↓reduceIte]
      have hstep_eq : (stepLen N K ℓ : ℤ) = (N * K ^ ℓ : ℤ) - breakingState N K ℓ := by
        rw [natCast_stepLen hN hK, hB_succ]
      push_cast; linarith
    rw [hw0, hw1, yStepMeasure_breakingState hN hK p ℓ]
    have hne_up : -(stepLen N K ℓ : ℤ) + 1 ≠ breakingState N K ℓ + 1 := by
      have hb : 0 ≤ breakingState N K ℓ := breakingState_nonneg N K ℓ
      have hs : (0 : ℤ) < stepLen N K ℓ := Nat.cast_pos.mpr (stepLen_pos hN hK ℓ)
      linarith
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      dirac_singleton_eq_one, dirac_singleton_eq_zero hne_up, mul_one, mul_zero, zero_add]

/-- Classification of any single excursion starting at `0` on a valid path: it has duration
`N · K^ℓ` for a unique `ℓ : ℕ`, climbs deterministically to `B_ℓ`, and jumps down to `-b_ℓ + 1`. -/
theorem IsValidYPath.excursion_classification {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {ω : ℕ → ℤ} (hω : IsValidYPath N K ω) {t M : ℕ}
    (ht0 : ω t = 0) (htM : ω (t + M) = 0) (hposM : 0 < M)
    (hne : ∀ j, 0 < j → j < M → ω (t + j) ≠ 0) :
    ∃ ℓ : ℕ, M = N * K ^ ℓ ∧
      ∀ i : Fin (N * K ^ ℓ + 1), ω (t + i.val) = canonicalExcursionWord N K ℓ i := by
  have hnot_all_up : ¬ ∀ j < M, ω (t + j + 1) = ω (t + j) + 1 := by
    intro hall
    have hlin : ∀ j ≤ M, ω (t + j) = (j : ℤ) := by
      intro j hj
      induction j with
      | zero => simp [ht0]
      | succ i ih =>
        have h1 := hall i (Nat.lt_of_succ_le hj)
        have heq : t + (i + 1) = t + i + 1 := by omega
        rw [heq, h1, ih (Nat.le_of_succ_le hj)]; push_cast; ring
    have := hlin M le_rfl
    rw [htM] at this
    have hM_ne : (M : ℤ) ≠ 0 := by exact_mod_cast hposM.ne'
    exact hM_ne this.symm
  push Not at hnot_all_up
  let P : ℕ → Prop := fun j ↦ j < M ∧ ω (t + j + 1) ≠ ω (t + j) + 1
  classical
  have hexP : ∃ j, P j := hnot_all_up
  set m := Nat.find hexP
  have hm_spec : P m := Nat.find_spec hexP
  have hm_min : ∀ j < m, ω (t + j + 1) = ω (t + j) + 1 := by
    intro j hj
    have hnot := Nat.find_min hexP hj
    simp only [P, not_and, not_not] at hnot
    exact hnot (hj.trans hm_spec.1)
  have hup_before : ∀ j ≤ m, ω (t + j) = (j : ℤ) := by
    intro j hj
    induction j with
    | zero => simp [ht0]
    | succ i ih =>
      have h1 := hm_min i (Nat.lt_of_succ_le hj)
      have heq : t + (i + 1) = t + i + 1 := by omega
      rw [heq, h1, ih (Nat.le_of_succ_le hj)]; push_cast; ring
  rcases hω (t + m) with h1 | ⟨ℓ, hB, hjump⟩
  · exact absurd h1 hm_spec.2
  have hm_eq_B : (m : ℤ) = breakingState N K ℓ := by rw [← hup_before m le_rfl, hB]
  have hhit := hω.hits_zero_after_jump hN hK hjump
  have hM_eq : M = m + stepLen N K ℓ := by
    have hs := stepLen_pos hN hK ℓ
    rcases lt_trichotomy M (m + stepLen N K ℓ) with hlt | heq | hgt
    · exfalso
      have hneg := hhit.2 (M - m) (by omega) (by omega)
      have hidx : t + m + (M - m) = t + M := by omega
      rw [hidx, htM] at hneg; exact lt_irrefl 0 hneg
    · exact heq
    · exfalso
      have h0 : ω (t + (m + stepLen N K ℓ)) = 0 := by
        have hidx : t + (m + stepLen N K ℓ) = t + m + stepLen N K ℓ := by omega
        rw [hidx]; exact hhit.1
      exact hne (m + stepLen N K ℓ) (by omega) hgt h0
  have hM_prod : M = N * K ^ ℓ := by
    have hM_cast : (M : ℤ) = breakingState N K (ℓ + 1) := by
      have : (M : ℤ) = (m : ℤ) + (stepLen N K ℓ : ℤ) := by exact_mod_cast hM_eq
      rw [this, hm_eq_B, breakingState_add_stepLen hN hK]
    have hB_succ : breakingState N K (ℓ + 1) = ((N * K ^ ℓ : ℕ) : ℤ) := by
      rw [breakingState_succ]; push_cast; ring
    exact Nat.cast_injective (hM_cast.trans hB_succ)
  refine ⟨ℓ, hM_prod, fun i ↦ ?_⟩
  by_cases hi : (i.val : ℤ) ≤ breakingState N K ℓ
  · have hi_le_m : i.val ≤ m := by
      have : (i.val : ℤ) ≤ (m : ℤ) := by linarith
      exact Nat.cast_le.mp this
    simp only [canonicalExcursionWord, hi, ↓reduceIte]
    exact hup_before i.val hi_le_m
  · have hi_gt_m : m < i.val := by
      have : (m : ℤ) < (i.val : ℤ) := by linarith
      exact Nat.cast_lt.mp this
    simp only [canonicalExcursionWord, hi, ↓reduceIte]
    have hs := stepLen_pos hN hK ℓ
    set d := stepLen N K ℓ - 1
    have hd : (stepLen N K ℓ : ℤ) = (d : ℤ) + 1 := by
      have : stepLen N K ℓ = d + 1 := by omega
      exact_mod_cast this
    have hm1 : ω (t + m + 1) = -(d : ℤ) := by linarith
    have hwalk := hω.add_of_neg_nat hm1 (i.val - (m + 1)) (by omega)
    have hidx : t + m + 1 + (i.val - (m + 1)) = t + i.val := by omega
    rw [hidx] at hwalk
    have hsub_cast : ((i.val - (m + 1) : ℕ) : ℤ) = (i.val : ℤ) - (m : ℤ) - 1 := by
      have : i.val = (i.val - (m + 1)) + (m + 1) := by omega
      have hcast : (i.val : ℤ) = ((i.val - (m + 1) : ℕ) : ℤ) + (m : ℤ) + 1 := by
        exact_mod_cast this
      linarith
    have hM_cast : ((N * K ^ ℓ : ℕ) : ℤ) = (m : ℤ) + (d : ℤ) + 1 := by
      have : (M : ℤ) = (m : ℤ) + (stepLen N K ℓ : ℤ) := by exact_mod_cast hM_eq
      rw [hM_prod] at this; linarith
    linarith

/-- Exact probability of the first excursion having duration `N · K^ℓ`. -/
theorem measure_excursionLen_zero_eq {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) {p : ℕ → ℝ}
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) (ℓ : ℕ) :
    yChainLaw N K p hp0 hp1 {ω : ℕ → ℤ | excursionLen 0 ω = N * K ^ ℓ} =
      (∏ j ∈ Finset.range ℓ, ENNReal.ofReal (p j)) * ENNReal.ofReal (1 - p ℓ) := by
  have hvalid : ∀ᵐ ω ∂yChainLaw N K p hp0 hp1, ω ∈ {ω | ω 0 = 0 ∧ IsValidYPath N K ω} :=
    ae_validYPath hN hK p hp0 hp1
  have hposM : 0 < N * K ^ ℓ := by positivity
  have hset_eq :
      {ω : ℕ → ℤ | excursionLen 0 ω = N * K ^ ℓ} ∩ {ω | ω 0 = 0 ∧ IsValidYPath N K ω} =
      {ω : ℕ → ℤ | ∀ i : Fin (N * K ^ ℓ + 1), ω i.1 = canonicalExcursionWord N K ℓ i} ∩
        {ω | ω 0 = 0 ∧ IsValidYPath N K ω} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hex, h0, hv⟩ ↦ ⟨?_, h0, hv⟩, fun ⟨hw, h0, hv⟩ ↦ ⟨?_, h0, hv⟩⟩
    · have hrt : returnTime 1 ω = N * K ^ ℓ := by
        rw [excursionLen_def, returnTime_zero, Nat.sub_zero] at hex; exact hex
      have hne_empty : {n : ℕ | 0 < n ∧ ω n = 0}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [returnTime_succ, returnTime_zero, hemp, Nat.sInf_empty] at hrt
        exact hposM.ne' hrt.symm
      have hmem : N * K ^ ℓ ∈ {n : ℕ | 0 < n ∧ ω n = 0} := hrt ▸ Nat.sInf_mem hne_empty
      have hno0 : ∀ j, 0 < j → j < N * K ^ ℓ → ω (0 + j) ≠ 0 := by
        intro j hj0 hjlt hjzero
        have hle : returnTime 1 ω ≤ j := Nat.sInf_le ⟨hj0, by simpa using hjzero⟩
        omega
      obtain ⟨ℓ', hprod, hword⟩ := hv.excursion_classification hN hK (by simpa using h0)
        (by simpa using hmem.2) hposM hno0
      have hℓ_eq : ℓ' = ℓ := by
        have h1 : breakingState N K (ℓ' + 1) = breakingState N K (ℓ + 1) := by
          rw [breakingState_succ, breakingState_succ]
          have : ((N * K ^ ℓ' : ℕ) : ℤ) = ((N * K ^ ℓ : ℕ) : ℤ) := by exact_mod_cast hprod.symm
          push_cast at this; linarith
        exact Nat.succ.inj (breakingState_injective hN hK h1)
      subst hℓ_eq
      intro i; simpa using hword i
    · have hrt : returnTime 1 ω = N * K ^ ℓ := by
        rw [returnTime_succ, returnTime_zero]
        refine le_antisymm ?_ ?_
        · refine Nat.sInf_le ⟨hposM, ?_⟩
          have := hw ⟨N * K ^ ℓ, Nat.lt_succ_self _⟩
          simpa [canonicalExcursionWord_last hN hK ℓ] using this
        · refine le_csInf ⟨N * K ^ ℓ, hposM, by
            simpa [canonicalExcursionWord_last hN hK ℓ] using
              hw ⟨N * K ^ ℓ, Nat.lt_succ_self _⟩⟩ ?_
          rintro n ⟨hn0, hn_zero⟩
          by_contra hlt
          push Not at hlt
          have hwi := hw ⟨n, by omega⟩
          simp only [canonicalExcursionWord] at hwi
          split_ifs at hwi with hle
          · have : (n : ℤ) = 0 := hwi ▸ hn_zero
            exact hn0.ne' (by exact_mod_cast this)
          · have hlt_cast : (n : ℤ) < (N * K ^ ℓ : ℤ) := Nat.cast_lt.mpr hlt
            linarith
      rw [excursionLen_def, returnTime_zero, Nat.sub_zero, hrt]
  rw [← measure_inter_eq_of_ae_full hvalid, hset_eq, measure_inter_eq_of_ae_full hvalid,
    yChainLaw_eq_markovChainLaw]
  have hpre :
      {ω : ℕ → ℤ | ∀ i : Fin (N * K ^ ℓ + 1), ω i.1 = canonicalExcursionWord N K ℓ i} =
      (fun (ω : ℕ → ℤ) (i : Fin (N * K ^ ℓ + 1)) ↦ ω i.1) ⁻¹'
        {canonicalExcursionWord N K ℓ} := by
    ext ω; simp [funext_iff]
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  have hinit : (Measure.dirac (0 : ℤ)) {canonicalExcursionWord N K ℓ 0} = 1 := by
    simp [canonicalExcursionWord_zero]
  rw [hinit, one_mul]
  simp only [yKernel_apply]
  exact weight_canonicalExcursionWord hN hK p

/-- Lower bound `ℙ(M_0 = N · K^ℓ) ≥ p_0 · (1 / K)^(ℓ - 1) · (1 / 2)` for `ℓ ≥ 1`. -/
theorem measureReal_excursionLen_zero_ge {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) {p : ℕ → ℝ}
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (hp0_pos : 0 < p 0) (hp_low : ∀ ℓ, 1 ≤ ℓ → 1 / (K : ℝ) < p ℓ) (hp_half : ∀ ℓ, p ℓ ≤ 1 / 2)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    p 0 * (1 / (K : ℝ)) ^ (ℓ - 1) * (1 / 2) ≤
      (yChainLaw N K p hp0 hp1).real {ω : ℕ → ℤ | excursionLen 0 ω = N * K ^ ℓ} := by
  rw [Measure.real, measure_excursionLen_zero_eq hN hK hp0 hp1 ℓ,
    ENNReal.toReal_mul, ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hp0 j),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ hp0 j),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hp1 ℓ))]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  simp only [Nat.succ_sub_one]
  rw [Finset.prod_range_succ', Nat.succ_eq_add_one]
  have hprod_ge : (1 / (K : ℝ)) ^ m ≤ ∏ j ∈ Finset.range m, p (j + 1) := by
    calc (1 / (K : ℝ)) ^ m = ∏ _ ∈ Finset.range m, (1 / (K : ℝ)) := by simp
      _ ≤ ∏ j ∈ Finset.range m, p (j + 1) := by
        gcongr with j _
        exact (hp_low (j + 1) (by omega)).le
  have hhalf : (1 / 2 : ℝ) ≤ 1 - p (m + 1) := by linarith [hp_half (m + 1)]
  have hp0_nn : 0 ≤ p 0 := hp0_pos.le
  calc p 0 * (1 / (K : ℝ)) ^ m * (1 / 2)
      ≤ p 0 * (∏ j ∈ Finset.range m, p (j + 1)) * (1 - p (m + 1)) := by
        gcongr
        exact mul_nonneg hp0_nn (Finset.prod_nonneg fun j _ ↦ hp0 (j + 1))
    _ = (∏ j ∈ Finset.range m, p (j + 1)) * p 0 * (1 - p (m + 1)) := by ring

/-- Under `0 < p 0` and `1 / K < p ℓ ≤ 1 / 2` (`ℓ ≥ 1`), the excursion duration `M_0` has infinite
expectation (`¬ Integrable`). -/
theorem not_integrable_excursionLen {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) {p : ℕ → ℝ}
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (hp0_pos : 0 < p 0) (hp_low : ∀ ℓ, 1 ≤ ℓ → 1 / (K : ℝ) < p ℓ) (hp_half : ∀ ℓ, p ℓ ≤ 1 / 2) :
    ¬ Integrable (fun ω ↦ (excursionLen 0 ω : ℝ)) (yChainLaw N K p hp0 hp1) := by
  intro hint
  set μ := yChainLaw N K p hp0 hp1
  set c : ℝ := (N : ℝ) * (K : ℝ) * p 0 * (1 / 2)
  have h0N : 0 < N := by omega
  have h0K : 0 < K := by omega
  have hc_pos : 0 < c := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast h0N
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast h0K
    positivity
  have hbound : ∀ L : ℕ, (L : ℝ) * c ≤ ∫ ω, (excursionLen 0 ω : ℝ) ∂μ := by
    intro L
    let E : ℕ → Set (ℕ → ℤ) := fun m ↦ {ω | excursionLen 0 ω = N * K ^ (m + 1)}
    have hmeasE : ∀ m, MeasurableSet (E m) := fun m ↦
      (measurable_excursionLen 0) (measurableSet_singleton _)
    have hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (E m₁) (E m₂) := by
      intro m₁ m₂ hne
      rw [Set.disjoint_left]
      intro ω h1 h2
      have heq : N * K ^ (m₁ + 1) = N * K ^ (m₂ + 1) := h1.symm.trans h2
      have hB : breakingState N K (m₁ + 2) = breakingState N K (m₂ + 2) := by
        rw [breakingState_succ, breakingState_succ]
        have : ((N * K ^ (m₁ + 1) : ℕ) : ℤ) = ((N * K ^ (m₂ + 1) : ℕ) : ℤ) := by
          exact_mod_cast heq
        push_cast at this; linarith
      have := breakingState_injective hN hK hB
      omega
    have hsum_le :
        (∑ m ∈ Finset.range L, ∫ ω in E m, (excursionLen 0 ω : ℝ) ∂μ) ≤
          ∫ ω, (excursionLen 0 ω : ℝ) ∂μ := by
      have hind : ∀ K₀ : ℕ,
          (∑ m ∈ Finset.range K₀, ∫ ω in E m, (excursionLen 0 ω : ℝ) ∂μ) =
            ∫ ω in ⋃ m ∈ Finset.range K₀, E m, (excursionLen 0 ω : ℝ) ∂μ := by
        intro K₀
        induction K₀ with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, add_comm]
          have hdisj_k : Disjoint (E k) (⋃ m ∈ Finset.range k, E m) := by
            rw [Set.disjoint_iUnion₂_right]
            intro m hm; rw [Finset.mem_range] at hm; exact hdisj (by omega)
          have hmeas_u : MeasurableSet (⋃ m ∈ Finset.range k, E m) :=
            Finset.measurableSet_biUnion _ fun m _ ↦ hmeasE m
          rw [← setIntegral_union hdisj_k hmeas_u hint.integrableOn hint.integrableOn]
          congr 1
          ext ω
          simp [Finset.mem_range, le_iff_lt_or_eq, or_comm]
      rw [hind L]
      exact setIntegral_le_integral hint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    have hterm_ge : ∀ m ∈ Finset.range L,
        c ≤ ∫ ω in E m, (excursionLen 0 ω : ℝ) ∂μ := by
      intro m _
      have hcongr : ∫ ω in E m, (excursionLen 0 ω : ℝ) ∂μ =
          ∫ _ in E m, ((N * K ^ (m + 1) : ℕ) : ℝ) ∂μ := by
        refine setIntegral_congr_fun (hmeasE m) fun ω hω ↦ ?_
        simp only [E, mem_ofPred_eq] at hω; rw [hω]
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
      have hmeas_ge := measureReal_excursionLen_zero_ge hN hK hp0 hp1 hp0_pos hp_low hp_half
        (by omega : 1 ≤ m + 1)
      simp only [Nat.add_sub_cancel] at hmeas_ge
      have hK_ne : (K : ℝ) ≠ 0 := by
        have : (0 : ℝ) < K := by exact_mod_cast h0K
        exact this.ne'
      have hcalc : c = ((N * K ^ (m + 1) : ℕ) : ℝ) * (p 0 * (1 / (K : ℝ)) ^ m * (1 / 2)) := by
        push_cast; rw [pow_succ, one_div, inv_pow]; field_simp [hK_ne]; ring
      rw [hcalc]
      exact mul_le_mul_of_nonneg_left hmeas_ge (by positivity)
    calc (L : ℝ) * c = ∑ _ ∈ Finset.range L, c := by simp
      _ ≤ ∑ m ∈ Finset.range L, ∫ ω in E m, (excursionLen 0 ω : ℝ) ∂μ :=
        Finset.sum_le_sum hterm_ge
      _ ≤ ∫ ω, (excursionLen 0 ω : ℝ) ∂μ := hsum_le
  obtain ⟨L, hL⟩ := exists_nat_gt ((∫ ω, (excursionLen 0 ω : ℝ) ∂μ) / c)
  have hlt : ∫ ω, (excursionLen 0 ω : ℝ) ∂μ < (L : ℝ) * c := (div_lt_iff₀ hc_pos).mp hL
  linarith [hbound L]

end PathAndRenewal

/-! ### Proposition 1 (`\label{prop:limsupY}`, `\eqref{eq:limsupY}`) -/

section LimsupY

/-- Frequent exceedance form of Proposition 1: under `0 < p 0` and
`1 / K < p ℓ ≤ 1 / 2` (`ℓ ≥ 1`), almost surely for every `ε > 0`, `Y^(n) ≥ (1 - ε) n` holds for
infinitely many `n`. -/
theorem prop_limsupY_frequently {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) {p : ℕ → ℝ}
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (hp0_pos : 0 < p 0) (hp_low : ∀ ℓ, 1 ≤ ℓ → 1 / (K : ℝ) < p ℓ) (hp_half : ∀ ℓ, p ℓ ≤ 1 / 2) :
    ∀ᵐ ω ∂yChainLaw N K p hp0 hp1,
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, (1 - ε) * (n : ℝ) ≤ (ω n : ℝ) := by
  have hm_cast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hkesten := ProbabilityTheory.kesten_frequently_mul_sum_lt
    (fun k ↦ hm_cast.comp (measurable_excursionLen k))
    (fun k ω ↦ Nat.cast_nonneg _)
    (iIndepFun_excursionLen hN hK hp0 hp1 hp_half)
    (identDistrib_excursionLen hN hK hp0 hp1 hp_half)
    (not_integrable_excursionLen hN hK hp0 hp1 hp0_pos hp_low hp_half)
  have hvalid := ae_validYPath hN hK p hp0 hp1
  have hinf := ae_infinite_zero_yChainLaw hN hK hp0 hp1 hp_half
  filter_upwards [hkesten, hvalid, hinf] with ω hk_ω ⟨hω0, hωv⟩ hωinf ε hε
  rw [Filter.frequently_atTop]
  intro N₀
  have h0N : 0 < N := by omega
  have h0K : 0 < K := by omega
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast h0K
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast h0N
  set c : ℝ := max ((K : ℝ) * (1 - ε) / ε) ((N : ℝ) + 1)
  obtain ⟨k, hk_ge, hlt⟩ := Filter.frequently_atTop.mp (hk_ω c) (max N₀ 1)
  have hk_pos : 1 ≤ k := le_trans (le_max_right _ _) hk_ge
  have hmono : ∀ i, returnTime i ω < returnTime (i + 1) ω := by
    intro i
    rw [returnTime_eq_visitTime hω0 hωinf i, returnTime_eq_visitTime hω0 hωinf (i + 1)]
    exact TauCeti.visitTime_strictMono_of_infinite hωinf (Nat.lt_succ_self i)
  have hk_le_Tk : ∀ i : ℕ, i ≤ returnTime i ω := by
    intro i
    induction i with
    | zero => simp
    | succ j ih => have := hmono j; omega
  have hTk_sum : returnTime k ω = ∑ i ∈ Finset.range k, excursionLen i ω :=
    returnTime_eq_sum_excursionLen fun i _ ↦ (hmono i).le
  have hTk_pos : 1 ≤ returnTime k ω := le_trans hk_pos (hk_le_Tk k)
  have hTk_real_ge : (1 : ℝ) ≤ (returnTime k ω : ℝ) := by exact_mod_cast hTk_pos
  have hsum_cast : ((returnTime k ω : ℕ) : ℝ) = ∑ i ∈ Finset.range k, (excursionLen i ω : ℝ) := by
    rw [hTk_sum]; push_cast; rfl
  have hlt' : c * (returnTime k ω : ℝ) < (excursionLen k ω : ℝ) := by
    simpa only [Function.comp_apply, ← hsum_cast] using hlt
  have hMk_gt : (N : ℝ) + 1 < (excursionLen k ω : ℝ) := by
    have h1 : (N : ℝ) + 1 ≤ c * (returnTime k ω : ℝ) :=
      le_trans (le_max_right _ _) (le_mul_of_one_le_right (by positivity) hTk_real_ge)
    linarith
  have hTk_zero : ω (returnTime k ω) = 0 := by
    rw [returnTime_eq_visitTime hω0 hωinf k]
    exact TauCeti.apply_visitTime_of_infinite hωinf k
  have hTk1_zero : ω (returnTime k ω + excursionLen k ω) = 0 := by
    have heq : returnTime k ω + excursionLen k ω = returnTime (k + 1) ω := by
      rw [excursionLen_def]; have := (hmono k).le; omega
    rw [heq, returnTime_eq_visitTime hω0 hωinf (k + 1)]
    exact TauCeti.apply_visitTime_of_infinite hωinf (k + 1)
  have hMk_pos : 0 < excursionLen k ω := by
    rw [excursionLen_def]; have := hmono k; omega
  have hno_zero : ∀ j, 0 < j → j < excursionLen k ω → ω (returnTime k ω + j) ≠ 0 := by
    intro j hj0 hjlt hjzero
    have hle : returnTime (k + 1) ω ≤ returnTime k ω + j := Nat.sInf_le ⟨by omega, hjzero⟩
    rw [excursionLen_def] at hjlt; omega
  obtain ⟨L, hMk_eq, hword⟩ :=
    hωv.excursion_classification hN hK hTk_zero hTk1_zero hMk_pos hno_zero
  have hL_pos : 1 ≤ L := by
    by_contra hL0
    have : L = 0 := by omega
    subst this; rw [hMk_eq] at hMk_gt; simp at hMk_gt; linarith
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  set m := (breakingState N K (L' + 1)).toNat
  have hm_cast : (m : ℤ) = breakingState N K (L' + 1) :=
    Int.toNat_of_nonneg (breakingState_nonneg N K (L' + 1))
  have hm_pos : 1 ≤ m := by
    have hb : (1 : ℤ) ≤ breakingState N K (L' + 1) :=
      breakingState_pos hN (by omega) (by omega)
    have : (1 : ℤ) ≤ (m : ℤ) := by linarith
    exact Nat.cast_le.mp this
  have hm_lt : m < N * K ^ (L' + 1) := by
    have hltB : breakingState N K (L' + 1) < breakingState N K (L' + 2) :=
      strictMono_breakingState hN hK (Nat.lt_succ_self _)
    have hB2 : breakingState N K (L' + 2) = (N * K ^ (L' + 1) : ℤ) :=
      breakingState_succ N K (L' + 1)
    have : (m : ℤ) < (N * K ^ (L' + 1) : ℤ) := by linarith
    exact Nat.cast_lt.mp this
  set tPeak := returnTime k ω + m
  have htPeak_ge : N₀ ≤ tPeak := by
    have : N₀ ≤ k := le_trans (le_max_left _ _) hk_ge
    have := hk_le_Tk k; omega
  have hpeak_val : ω tPeak = breakingState N K (L' + 1) := by
    have hw : ω tPeak = canonicalExcursionWord N K (L' + 1) ⟨m, Nat.lt_succ_of_lt hm_lt⟩ :=
      hword ⟨m, Nat.lt_succ_of_lt hm_lt⟩
    exact hw.trans (canonicalExcursionWord_peak hN hK)
  have hK_mul_peak : (K : ℝ) * (ω tPeak : ℝ) = (excursionLen k ω : ℝ) := by
    rw [hpeak_val, hMk_eq, breakingState_succ, pow_succ]; push_cast; ring
  have htPeak_real : (tPeak : ℝ) = (returnTime k ω : ℝ) + (ω tPeak : ℝ) := by
    have hm_int : (m : ℤ) = ω tPeak := hm_cast.trans hpeak_val.symm
    have hm_real : (m : ℝ) = (ω tPeak : ℝ) := by exact_mod_cast hm_int
    simp only [tPeak]
    rw [Nat.cast_add, hm_real]
  have hratio : (K : ℝ) * (1 - ε) / ε * (returnTime k ω : ℝ) ≤ (excursionLen k ω : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hlt'.le
  rw [← hK_mul_peak] at hratio
  have h1 : (1 - ε) * (returnTime k ω : ℝ) ≤ ε * (ω tPeak : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hratio
    have h2 : (K : ℝ) * ((1 - ε) * (returnTime k ω : ℝ)) ≤ (K : ℝ) * (ε * (ω tPeak : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_left h2 hK_pos
  refine ⟨tPeak, htPeak_ge, ?_⟩
  rw [htPeak_real]; linarith

/-- **Proposition 1** (`\label{prop:limsupY}`, `\eqref{eq:limsupY}`): under `0 < p 0` and
`1 / K < p ℓ ≤ 1 / 2` (`ℓ ≥ 1`), almost surely `limsup_{n → ∞} Y^(n) / n = 1`. -/
theorem prop_limsupY {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) {p : ℕ → ℝ}
    (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (hp0_pos : 0 < p 0) (hp_low : ∀ ℓ, 1 ≤ ℓ → 1 / (K : ℝ) < p ℓ) (hp_half : ∀ ℓ, p ℓ ≤ 1 / 2) :
    ∀ᵐ ω ∂yChainLaw N K p hp0 hp1,
      Filter.limsup (fun n : ℕ ↦ ((ω n : ℝ) / (n : ℝ) : EReal)) atTop = 1 := by
  have hvalid := ae_validYPath hN hK p hp0 hp1
  have hfreq := prop_limsupY_frequently hN hK hp0 hp1 hp0_pos hp_low hp_half
  filter_upwards [hvalid, hfreq] with ω ⟨hω0, hωv⟩ hωf
  refine le_antisymm ?_ ?_
  · refine limsup_le_of_le (by isBoundedDefault) ?_
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiv : ((ω n : ℤ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast hωv.apply_le_nat hω0 n
    rw [← EReal.coe_one]
    exact EReal.coe_le_coe_iff.mpr hdiv
  · have h_bound : ∀ x : ℝ, x < 1 →
        (x : EReal) ≤ Filter.limsup (fun n : ℕ ↦ ((ω n : ℝ) / (n : ℝ) : EReal)) atTop := by
      intro x hx
      refine le_limsup_of_frequently_le ?_
      have hpos_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
      refine ((hωf (1 - x) (sub_pos.mpr hx)).and_eventually hpos_ev).mono fun n ⟨hle, hn1⟩ ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hdiv : x ≤ ((ω n : ℤ) : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]; linarith
      exact EReal.coe_le_coe_iff.mpr hdiv
    set L := Filter.limsup (fun n : ℕ ↦ ((ω n : ℝ) / (n : ℝ) : EReal)) atTop
    cases hL : L using EReal.rec with
    | bot =>
      have := h_bound 0 zero_lt_one
      rw [hL] at this
      exact absurd this (by simp)
    | top => exact le_top
    | coe r =>
      by_contra hlt
      push Not at hlt
      rw [← EReal.coe_one, EReal.coe_lt_coe_iff] at hlt
      have hm1 : (r + 1) / 2 < 1 := by linarith
      have hle := h_bound ((r + 1) / 2) hm1
      rw [hL, EReal.coe_le_coe_iff] at hle
      linarith

end LimsupY

end Papers.arxiv_2303_13891
