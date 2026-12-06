module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srinivasan Arunachalam, Joao F. Doriguello,
   Rahul Jain, "A note on the partition bound for one-way classical communication complexity",
   arXiv:2302.10431v1, https://arxiv.org/abs/2302.10431v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10431.Defs
public import Papers.arxiv_2302_10431.Efficiency
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simulation Between One-Way Randomized and Zero-Communication Protocols

This module proves Lemma 4 (`main.tex:270-310`) and Lemma 5 (`main.tex:312-331`) of
`arXiv:2302.10431v1` both for general relations `R : X → Y → Z → Prop` and specialized to
partial functions `f : X → Y → Option Z`:

* `lemma_comm_ge_log_inv_efficiency_rel` / `lemma_comm_ge_log_inv_efficiency` (Lemma 4):
  `R^1_ε ≥ log₂(1 / eff^1_ε)` for all `ε ∈ (0, 1/2)`.
* `lemma_comm_le_log_inv_efficiency_rel` / `lemma_comm_le_log_inv_efficiency` (Lemma 5):
  `R^1_{ε + δ} ≤ log₂(1 / eff^1_ε) + log₂(log₂(1 / δ))` for all `ε, δ ∈ (0, 1/2)`.
* Corresponding fixed-length bitstring versions (`lemma_bit_comm_*`).
-/

public section

namespace Papers.arxiv_2302_10431

open Cslib.Probability

/-! ### Elementary analytic bound for integer trial count -/

section Analytic

/-- Second-order exponential bound `1 - u ≤ exp (-u - u ^ 2 / 2)` for `u ≥ 0`. -/
private theorem one_sub_le_exp_neg_sub_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    1 - u ≤ Real.exp (-u - u ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t => (1 - t) * Real.exp (t + t ^ 2 / 2)
  have hderiv (t : ℝ) : HasDerivAt g (-t ^ 2 * Real.exp (t + t ^ 2 / 2)) t := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (1 + t) t := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        simpa [mul_div_cancel_left₀] using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      exact (hasDerivAt_id t).add hsq
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (x + x ^ 2 / 2))
        (Real.exp (t + t ^ 2 / 2) * (1 + t)) t := h2.exp
    convert h1.mul hexp using 1
    ring
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
    intro t _
    rw [(hderiv t).deriv]
    have hexp_pos : 0 < Real.exp (t + t ^ 2 / 2) := Real.exp_pos _
    nlinarith [sq_nonneg t]
  have hgle : g u ≤ g 0 := hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hgle
  have hmul : (1 - u) * Real.exp (u + u ^ 2 / 2) ≤ 1 := hgle
  calc 1 - u = (1 - u) * Real.exp (u + u ^ 2 / 2) * Real.exp (-(u + u ^ 2 / 2)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (-(u + u ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = Real.exp (-u - u ^ 2 / 2) := by
        rw [one_mul]; congr 1; ring

/-- For any positive integer `T ≥ 1` and real `L` with `1 < L ≤ T + 1`,
`(1 - L / (T + 1)) ^ T ≤ 2 ^ (-L)`. -/
private theorem one_sub_div_succ_pow_le_two_rpow_neg {T : ℕ} (hT : 1 ≤ T) {L : ℝ}
    (hL1 : 1 < L) (hLT : L ≤ (T : ℝ) + 1) :
    (1 - L / ((T : ℝ) + 1)) ^ T ≤ Real.exp (-L * Real.log 2) := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hu_nonneg : 0 ≤ L / ((T : ℝ) + 1) := by positivity
  have hu_le_one : L / ((T : ℝ) + 1) ≤ 1 := (div_le_one hTpos).mpr hLT
  by_cases hT1 : T = 1
  · subst hT1
    simp only [Nat.cast_one, pow_one]
    have hexp_ge : 1 - (L - 1) * Real.log 2 ≤ Real.exp (-(L - 1) * Real.log 2) := by
      have := Real.add_one_le_exp (-(L - 1) * Real.log 2)
      linarith
    have hlin : 1 - L / (1 + 1) ≤ (1 / 2) * (1 - (L - 1) * Real.log 2) := by
      nlinarith
    have hhalf : (1 / 2 : ℝ) * Real.exp (-(L - 1) * Real.log 2) =
        Real.exp (-L * Real.log 2) := by
      have h2 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      rw [h2, ← Real.exp_add]
      congr 1
      ring
    calc 1 - L / (1 + 1) ≤ (1 / 2) * (1 - (L - 1) * Real.log 2) := hlin
      _ ≤ (1 / 2) * Real.exp (-(L - 1) * Real.log 2) := by gcongr
      _ = Real.exp (-L * Real.log 2) := hhalf
  · by_cases hT2 : T = 2
    · subst hT2
      simp only [Nat.cast_ofNat]
      have h1 : 1 - L / (2 + 1) ≤ Real.exp (-(L / 3) - (L / 3) ^ 2 / 2) := by
        have h := one_sub_le_exp_neg_sub_sq_div_two (u := L / 3) (by positivity)
        norm_num at h ⊢
        exact h
      have hbase_nonneg : 0 ≤ 1 - L / (2 + 1) := by linarith
      calc (1 - L / (2 + 1)) ^ 2
          ≤ (Real.exp (-(L / 3) - (L / 3) ^ 2 / 2)) ^ 2 :=
            pow_le_pow_left₀ hbase_nonneg h1 2
        _ = Real.exp (2 * (-(L / 3) - (L / 3) ^ 2 / 2)) := by
            rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (-L * Real.log 2) := by
            apply Real.exp_le_exp.mpr
            nlinarith
    · have hT3 : 3 ≤ T := by omega
      have hT3r : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT3
      have h1 : 1 - L / ((T : ℝ) + 1) ≤ Real.exp (-(L / ((T : ℝ) + 1))) := by
        have := Real.add_one_le_exp (-(L / ((T : ℝ) + 1)))
        linarith
      have hbase_nonneg : 0 ≤ 1 - L / ((T : ℝ) + 1) := sub_nonneg.mpr hu_le_one
      have hfrac : (3 : ℝ) / 4 ≤ (T : ℝ) / ((T : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hTpos]
        linarith
      calc (1 - L / ((T : ℝ) + 1)) ^ T
          ≤ (Real.exp (-(L / ((T : ℝ) + 1)))) ^ T :=
            pow_le_pow_left₀ hbase_nonneg h1 T
        _ = Real.exp (-((T : ℝ) / ((T : ℝ) + 1)) * L) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ Real.exp (-L * Real.log 2) := by
            apply Real.exp_le_exp.mpr
            nlinarith

/-- Key integer trial-count inequality for Lemma 5: for any `p ∈ (0, 1]` and `δ ∈ (0, 1/2)`,
taking `T = ⌊log₂(1 / δ) / p⌋₊` satisfies `1 ≤ T`, `(1 - p) ^ T ≤ δ`, and
`(T : ℝ) ≤ log₂(1 / δ) / p`. -/
theorem floor_logb_div_trial_bound {p δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let T := ⌊Real.logb 2 (1 / δ) / p⌋₊
    1 ≤ T ∧ (1 - p) ^ T ≤ δ ∧ (T : ℝ) ≤ Real.logb 2 (1 / δ) / p := by
  set L : ℝ := Real.logb 2 (1 / δ)
  have h2lt : (2 : ℝ) < 1 / δ := by
    rw [lt_div_iff₀ hδ0]
    linarith
  have hL1 : 1 < L := by
    rw [show L = Real.logb 2 (1 / δ) from rfl,
      Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr hδ0)]
    simpa using h2lt
  have hLp1 : 1 < L / p := by
    rw [lt_div_iff₀ hp0]
    linarith
  set T : ℕ := ⌊L / p⌋₊
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt0 : L / p < (T : ℝ) + 1 := Nat.lt_floor_add_one (L / p)
    rw [h0] at hlt0
    norm_num at hlt0
    linarith)
  have hTle : (T : ℝ) ≤ L / p := Nat.floor_le (by positivity)
  have hpow : (1 - p) ^ T ≤ δ := by
    by_cases hp_eq : p = 1
    · rw [hp_eq, sub_self, zero_pow (Nat.one_le_iff_ne_zero.mp hT1)]
      exact hδ0.le
    · have hlt : L / p < (T : ℝ) + 1 := Nat.lt_floor_add_one (L / p)
      have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
      have hdiv_lt : L / ((T : ℝ) + 1) < p := by
        rw [div_lt_iff₀ hTpos]
        linarith [(div_lt_iff₀ hp0).mp hlt]
      have hLT : L ≤ (T : ℝ) + 1 := by
        have := hdiv_lt.le.trans hp1
        exact (div_le_one hTpos).mp this
      have hδ_eq : Real.exp (-L * Real.log 2) = δ := by
        have hL_eq : L * Real.log 2 = Real.log (1 / δ) := by
          rw [show L = Real.logb 2 (1 / δ) from rfl, Real.logb,
            div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
        rw [neg_mul, hL_eq, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
      calc (1 - p) ^ T
          ≤ (1 - L / ((T : ℝ) + 1)) ^ T :=
            pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith) T
        _ ≤ Real.exp (-L * Real.log 2) :=
            one_sub_div_succ_pow_le_two_rpow_neg hT1 hL1 hLT
        _ = δ := hδ_eq
  exact ⟨hT1, hpow, hTle⟩

end Analytic

/-! ### Lemma 4 (`main.tex:270-310`) -/

section Lemma4Rel

variable {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]

/-- **Simulation in Lemma 4 (`main.tex:274-279`) for general relations**: any public-coin one-way
protocol with `M > 0` messages and worst-case error at most `ε` for `R` induces a public-coin
zero-communication protocol with uniform non-abort efficiency `1 / M` and conditional error `≤ ε`.
-/
theorem exists_zeroCommRel_of_oneWayRel {M : ℕ} (hM : 0 < M) {ε : ℝ}
    {R : X → Y → Z → Prop} {μ : PublicCoinOneWay X Y Z M} (hμ : OneWaySolvesRel μ ε R) :
    ∃ ν : PublicCoinZeroComm X Y Z,
      HasUniformEfficiency ν (1 / (M : ℝ)) ∧ ZeroCommSolvesRel ν ε R := by
  classical
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let := Fintype.ofFinite (DetOneWayProtocol X Y Z M)
  let hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let step : Fin M → DetOneWayProtocol X Y Z M → DetZeroCommProtocol X Y Z := fun m p =>
    ⟨fun x => decide (p.send x = m), fun y => p.output m y⟩
  let ν : PublicCoinZeroComm X Y Z :=
    (PMF.uniformOfFintype (Fin M)).bind fun m => μ.map (step m)
  have hunif (m : Fin M) : ((PMF.uniformOfFintype (Fin M)) m).toReal = 1 / (M : ℝ) := by
    simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, one_div]
  have hnonAbort (x : X) : nonAbortProb ν x = 1 / (M : ℝ) := by
    rw [nonAbortProb_eq, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    simp_rw [hunif, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (p : DetOneWayProtocol X Y Z M) :
        (∑ m : Fin M, if p ∈ step m ⁻¹' {q | q.accept x = true} then (μ p).toReal else 0) =
          (μ p).toReal := by
      rw [Finset.sum_eq_single (p.send x)]
      · simp [step]
      · intro m _ hmne
        have : p.send x ≠ m := hmne.symm
        simp [step, this]
      · intro hnot; exact absurd (Finset.mem_univ (p.send x)) hnot
    simp_rw [hinner]
    have htot : (∑ p : DetOneWayProtocol X Y Z M, (μ p).toReal) = 1 := by
      have h1 : (μ.toOuterMeasure Set.univ).toReal = 1 := by
        rw [(μ.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _),
          ENNReal.toReal_one]
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at h1
      simpa using h1
    rw [htot, mul_one]
  refine ⟨ν, ⟨one_div_pos.mpr hMreal, hnonAbort⟩, zeroCommSolvesRel_iff.mpr fun x y hxy => ?_⟩
  have hjerr :
      (ν.toOuterMeasure {q | q.accept x = true ∧ ¬ R x y (q.output y)}).toReal =
        (1 / (M : ℝ)) * oneWayRelErrorProb μ R x y := by
    rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    simp_rw [hunif, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.mul_sum]
    rw [Finset.sum_comm, oneWayRelErrorProb_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (p.send x)]
    · have hout : p.output (p.send x) y = p.run x y := rfl
      by_cases herr : R x y (p.run x y) <;> simp [step, hout, herr]
    · intro m _ hmne
      have : p.send x ≠ m := hmne.symm
      simp [step, this]
    · intro hnot; exact absurd (Finset.mem_univ (p.send x)) hnot
  rw [condErrorProbRel_eq, hnonAbort x, hjerr, mul_div_cancel_left₀ _ (one_div_pos.mpr hMreal).ne']
  exact oneWaySolvesRel_iff.mp hμ x y hxy

/-- **Lemma 4 (`main.tex:270-273`) for general relations**:
for all `ε ∈ (0, 1/2)`, `R^1_ε(R) ≥ log₂(1 / eff^1_ε(R))`. -/
theorem lemma_comm_ge_log_inv_efficiency_rel [Nonempty X] [Nonempty Z]
    (R : X → Y → Z → Prop) {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1 / 2) :
    Real.logb 2 (1 / oneWayEfficiencyRel ε R) ≤ oneWayCommComplexityRel ε R := by
  obtain ⟨hMpos, μ, hμ⟩ := oneWayMinMessagesRel_spec hε0.le R
  obtain ⟨ν, hνeff, hνsol⟩ := exists_zeroCommRel_of_oneWayRel hMpos hμ
  have heff_ge : 1 / (oneWayMinMessagesRel ε R : ℝ) ≤ oneWayEfficiencyRel ε R :=
    (oneWayEfficiencyRel_isGreatest hε0.le R).2 ⟨ν, hνeff, hνsol⟩
  have heff_pos : 0 < oneWayEfficiencyRel ε R := oneWayEfficiencyRel_pos hε0.le R
  have hMreal : (0 : ℝ) < (oneWayMinMessagesRel ε R : ℝ) := Nat.cast_pos.mpr hMpos
  have hinv_le : 1 / oneWayEfficiencyRel ε R ≤ (oneWayMinMessagesRel ε R : ℝ) := by
    rw [div_le_iff₀ heff_pos]
    have hmul := (div_le_iff₀ hMreal).mp heff_ge
    linarith
  rw [oneWayCommComplexityRel_eq_logb]
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr heff_pos) hinv_le

/-- Fixed-length bitstring version of Lemma 4 for general relations:
`log₂(1 / eff^1_ε(R)) ≤ R^{1,bit}_ε(R)`. -/
theorem lemma_bit_comm_ge_log_inv_efficiency_rel [Nonempty X] [Nonempty Z]
    (R : X → Y → Z → Prop) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Real.logb 2 (1 / oneWayEfficiencyRel ε R) ≤ (oneWayBitComplexityRel ε R : ℝ) := by
  have h1 := lemma_comm_ge_log_inv_efficiency_rel R hε0 hε1
  have hceil : (oneWayBitComplexityRel ε R : ℤ) = ⌈oneWayCommComplexityRel ε R⌉ :=
    oneWayBitComplexityRel_eq_ceil_comm hε0.le R
  have h2 : oneWayCommComplexityRel ε R ≤ (oneWayBitComplexityRel ε R : ℝ) := by
    have : oneWayCommComplexityRel ε R ≤ ((⌈oneWayCommComplexityRel ε R⌉ : ℤ) : ℝ) :=
      Int.le_ceil _
    rw [← hceil] at this
    exact_mod_cast this
  exact h1.trans h2

end Lemma4Rel

/-! ### Lemma 5 (`main.tex:312-331`) -/

section Lemma5Rel

variable {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]

/-- Event on `k` independent runs of a zero-communication protocol where either the first
non-aborting run outputs an invalid value or every run aborts. -/
private def firstGoodBadEventRel (x : X) (y : Y) (R : X → Y → Z → Prop) (k : ℕ) :
    Set (Fin k → DetZeroCommProtocol X Y Z) :=
  {v | (∃ j : Fin k, (v j).accept x = true ∧
          (∀ i : Fin k, i < j → (v i).accept x = false) ∧ ¬ R x y ((v j).output y)) ∨
        (∀ j : Fin k, (v j).accept x = false)}

omit [Finite X] [Finite Y] [Finite Z] in
/-- Recursive characterization of `firstGoodBadEventRel` on `k + 1` runs. -/
private theorem mem_firstGoodBadEventRel_cons {x : X} {y : Y} {R : X → Y → Z → Prop} {k : ℕ}
    (p₀ : DetZeroCommProtocol X Y Z) (v : Fin k → DetZeroCommProtocol X Y Z) :
    Fin.cons p₀ v ∈ firstGoodBadEventRel x y R (k + 1) ↔
      (p₀.accept x = true ∧ ¬ R x y (p₀.output y)) ∨
      (p₀.accept x = false ∧ v ∈ firstGoodBadEventRel x y R k) := by
  by_cases hp : p₀.accept x = true
  · constructor
    · rintro (⟨j, hjacc, hjmin, hjerr⟩ | hall)
      · refine Or.inl ⟨hp, ?_⟩
        cases j using Fin.cases with
        | zero => simpa using hjerr
        | succ j' =>
          have h0 := hjmin 0 (Fin.succ_pos j')
          simp [hp] at h0
      · have h0 := hall 0
        simp [hp] at h0
    · rintro (⟨_, herr⟩ | ⟨hf, _⟩)
      · exact Or.inl ⟨0, by simpa using hp, fun i hi => absurd hi (Fin.not_lt_zero i),
          by simpa using herr⟩
      · simp [hp] at hf
  · have hpf : p₀.accept x = false := Bool.eq_false_iff.mpr hp
    constructor
    · rintro (⟨j, hjacc, hjmin, hjerr⟩ | hall)
      · refine Or.inr ⟨hpf, Or.inl ?_⟩
        cases j using Fin.cases with
        | zero => simp [hpf] at hjacc
        | succ j' =>
          refine ⟨j', by simpa using hjacc, fun i hi => ?_, by simpa using hjerr⟩
          simpa using hjmin i.succ (Fin.succ_lt_succ_iff.mpr hi)
      · refine Or.inr ⟨hpf, Or.inr fun j => by simpa using hall j.succ⟩
    · rintro (⟨ht, _⟩ | ⟨_, (⟨j', hjacc, hjmin, hjerr⟩ | hall)⟩)
      · exact absurd ht hp
      · refine Or.inl ⟨j'.succ, by simpa using hjacc, fun i hi => ?_, by simpa using hjerr⟩
        cases i using Fin.cases with
        | zero => simpa using hpf
        | succ i' => simpa using hjmin i' (Fin.succ_lt_succ_iff.mp hi)
      · refine Or.inr fun j => ?_
        cases j using Fin.cases with
        | zero => simpa using hpf
        | succ j' => simpa using hall j'

/-- Inductive bound on `firstGoodBadEventRel` over `k` independent runs of a zero-communication
protocol with uniform efficiency `η` and conditional error at most `ε`. -/
private theorem iid_firstGoodBadEventRel_le {μ : PublicCoinZeroComm X Y Z} {η ε : ℝ}
    {x : X} {y : Y} {R : X → Y → Z → Prop} (hηpos : 0 < η) (hηx : nonAbortProb μ x = η)
    (herr : condErrorProbRel μ R x y ≤ ε) :
    ∀ k : ℕ,
      ((Cslib.Probability.PMF.iid μ k).toOuterMeasure
        (firstGoodBadEventRel x y R k)).toReal ≤ (1 - (1 - η) ^ k) * ε + (1 - η) ^ k
  | 0 => by
    simp only [pow_zero, sub_self, zero_mul, zero_add]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
  | k + 1 => by
    classical
    let := Fintype.ofFinite (DetZeroCommProtocol X Y Z)
    have ih := iid_firstGoodBadEventRel_le hηpos hηx herr k
    set q : ℝ := ((Cslib.Probability.PMF.iid μ k).toOuterMeasure
      (firstGoodBadEventRel x y R k)).toReal
    change (((μ.bind fun p₀ => (Cslib.Probability.PMF.iid μ k).map (Fin.cons p₀)).toOuterMeasure
      (firstGoodBadEventRel x y R (k + 1))).toReal) ≤ _
    rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    have hterm (p₀ : DetZeroCommProtocol X Y Z) :
        (((Cslib.Probability.PMF.iid μ k).map (Fin.cons p₀)).toOuterMeasure
          (firstGoodBadEventRel x y R (k + 1))).toReal =
        if p₀.accept x = true then
          if ¬ R x y (p₀.output y) then 1 else 0
        else q := by
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hp : p₀.accept x = true
      · rw [ite_eq_left hp]
        by_cases hne : ¬ R x y (p₀.output y)
        · rw [ite_eq_left hne]
          have hpre : Fin.cons p₀ ⁻¹' firstGoodBadEventRel x y R (k + 1) = Set.univ := by
            ext v
            simp [mem_firstGoodBadEventRel_cons, hp, hne]
          rw [hpre, ((Cslib.Probability.PMF.iid μ k).toOuterMeasure_apply_eq_one_iff Set.univ).mpr
            (Set.subset_univ _), ENNReal.toReal_one]
        · rw [ite_eq_right hne]
          have hpre : Fin.cons p₀ ⁻¹' firstGoodBadEventRel x y R (k + 1) = ∅ := by
            ext v
            simp [mem_firstGoodBadEventRel_cons, hp, hne]
          rw [hpre, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      · rw [ite_eq_right hp]
        have hpre : Fin.cons p₀ ⁻¹' firstGoodBadEventRel x y R (k + 1) =
            firstGoodBadEventRel x y R k := by
          ext v
          simp [mem_firstGoodBadEventRel_cons, hp]
        rw [hpre]
    simp_rw [hterm]
    have hsplit :
        (∑ p₀ : DetZeroCommProtocol X Y Z,
          (μ p₀).toReal *
            (if p₀.accept x = true then (if ¬ R x y (p₀.output y) then (1 : ℝ) else 0) else q)) =
        (μ.toOuterMeasure {p | p.accept x = true ∧ ¬ R x y (p.output y)}).toReal +
        (μ.toOuterMeasure {p | p.accept x = false}).toReal * q := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₀ _ => ?_
      by_cases hp : p₀.accept x = true
      · by_cases hne : R x y (p₀.output y) <;> simp [hp, hne]
      · simp [hp]
    rw [hsplit]
    have hjerr :
        (μ.toOuterMeasure {p | p.accept x = true ∧ ¬ R x y (p.output y)}).toReal ≤ η * ε := by
      rw [condErrorProbRel_eq, hηx, div_le_iff₀ hηpos] at herr
      linarith
    have habort : (μ.toOuterMeasure {p | p.accept x = false}).toReal = 1 - η := by
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
        {p : DetZeroCommProtocol X Y Z | p.accept x = true}
      have hset : ({p : DetZeroCommProtocol X Y Z | p.accept x = true})ᶜ =
          {p | p.accept x = false} := by
        ext p; cases h : p.accept x <;> simp [h]
      rw [hset, ← nonAbortProb_eq] at hcompl
      linarith
    have h1sub_nonneg : 0 ≤ 1 - η := by
      have : η ≤ 1 := hηx ▸ nonAbortProb_le_one μ x
      linarith
    rw [habort]
    calc (μ.toOuterMeasure {p | p.accept x = true ∧ ¬ R x y (p.output y)}).toReal + (1 - η) * q
        ≤ η * ε + (1 - η) * ((1 - (1 - η) ^ k) * ε + (1 - η) ^ k) :=
          add_le_add hjerr (mul_le_mul_of_nonneg_left ih h1sub_nonneg)
      _ = (1 - (1 - η) ^ (k + 1)) * ε + (1 - η) ^ (k + 1) := by
          rw [pow_succ]
          ring

/-- **Simulation in Lemma 5 (`main.tex:316-331`) for general relations**: running `T ≥ 1`
independent copies of a public-coin zero-communication protocol with uniform efficiency `η` and
error `≤ ε` for `R` yields a `T`-message public-coin one-way protocol with worst-case error at
most `ε + (1 - η) ^ T`. -/
theorem exists_oneWayRel_of_zeroCommRel {T : ℕ} (hT : 0 < T) {ε η : ℝ} (hε : 0 ≤ ε)
    {R : X → Y → Z → Prop} {μ : PublicCoinZeroComm X Y Z}
    (hη : HasUniformEfficiency μ η) (hsol : ZeroCommSolvesRel μ ε R) :
    ∃ ν : PublicCoinOneWay X Y Z T, OneWaySolvesRel ν (ε + (1 - η) ^ T) R := by
  classical
  let toOneWay : (Fin T → DetZeroCommProtocol X Y Z) → DetOneWayProtocol X Y Z T := fun v =>
    { send := fun x =>
        if hex : ∃ j : Fin T, (v j).accept x = true then
          Fin.find (fun j : Fin T => (v j).accept x = true) hex
        else ⟨0, hT⟩
      output := fun j y => (v j).output y }
  refine ⟨(Cslib.Probability.PMF.iid μ T).map toOneWay,
    oneWaySolvesRel_iff.mpr fun x y hxy => ?_⟩
  rw [oneWayRelErrorProb_eq, PMF.toOuterMeasure_map_apply]
  have hsub : toOneWay ⁻¹' {p | ¬ R x y (p.run x y)} ⊆ firstGoodBadEventRel x y R T := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, toOneWay, DetOneWayProtocol.run_mk] at hv
    by_cases hex : ∃ j : Fin T, (v j).accept x = true
    · rw [dite_eq_left hex] at hv
      set j := Fin.find (fun j : Fin T => (v j).accept x = true) hex
      have hspec : (v j).accept x = true := Fin.find_spec hex
      have hmin : ∀ i : Fin T, i < j → (v i).accept x = false := fun i hi =>
        Bool.eq_false_iff.mpr (Fin.find_min hex hi)
      exact Or.inl ⟨j, hspec, hmin, hv⟩
    · refine Or.inr fun j => Bool.eq_false_iff.mpr fun h => hex ⟨j, h⟩
  have hmono :
      ((Cslib.Probability.PMF.iid μ T).toOuterMeasure
          (toOneWay ⁻¹' {p | ¬ R x y (p.run x y)})).toReal ≤
        ((Cslib.Probability.PMF.iid μ T).toOuterMeasure
          (firstGoodBadEventRel x y R T)).toReal :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub
  have hbound := iid_firstGoodBadEventRel_le hη.pos (hη.eq x)
    (zeroCommSolvesRel_iff.mp hsol x y hxy) T
  have h1sub_nonneg : 0 ≤ 1 - η := by
    have : η ≤ 1 := hη.eq x ▸ nonAbortProb_le_one μ x
    linarith
  have hpow_nonneg : 0 ≤ (1 - η) ^ T := pow_nonneg h1sub_nonneg T
  calc ((Cslib.Probability.PMF.iid μ T).toOuterMeasure
          (toOneWay ⁻¹' {p | ¬ R x y (p.run x y)})).toReal
      ≤ (1 - (1 - η) ^ T) * ε + (1 - η) ^ T := hmono.trans hbound
    _ ≤ ε + (1 - η) ^ T := by nlinarith

/-- **Lemma 5 (`main.tex:312-315`) for general relations**:
for all `δ, ε ∈ (0, 1/2)`, `R^1_{ε + δ}(R) ≤ log₂(1 / eff^1_ε(R)) + log₂(log₂(1 / δ))`. -/
theorem lemma_comm_le_log_inv_efficiency_rel [Nonempty X] [Nonempty Z]
    (R : X → Y → Z → Prop) {ε δ : ℝ}
    (hε0 : 0 < ε) (_hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    oneWayCommComplexityRel (ε + δ) R ≤
      Real.logb 2 (1 / oneWayEfficiencyRel ε R) + Real.logb 2 (Real.logb 2 (1 / δ)) := by
  set η : ℝ := oneWayEfficiencyRel ε R
  have hηpos : 0 < η := oneWayEfficiencyRel_pos hε0.le R
  have hηle1 : η ≤ 1 := oneWayEfficiencyRel_le_one hε0.le R
  obtain ⟨μ, hμeff, hμsol⟩ := (oneWayEfficiencyRel_isGreatest hε0.le R).1
  obtain ⟨hT1, hpow, hTle⟩ := floor_logb_div_trial_bound hηpos hηle1 hδ0 hδ1
  set T : ℕ := ⌊Real.logb 2 (1 / δ) / η⌋₊
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  obtain ⟨ν, hν⟩ := exists_oneWayRel_of_zeroCommRel hTpos hε0.le hμeff hμsol
  have hν' : OneWaySolvesRel ν (ε + δ) R := oneWaySolvesRel_iff.mpr fun x y hxy =>
    (oneWaySolvesRel_iff.mp hν x y hxy).trans (by linarith)
  have hMle : oneWayMinMessagesRel (ε + δ) R ≤ T := oneWayMinMessagesRel_le hTpos ν hν'
  have hMpos : 0 < oneWayMinMessagesRel (ε + δ) R :=
    (oneWayMinMessagesRel_spec (by linarith) R).1
  have hlog2pos : 0 < Real.logb 2 (1 / δ) := by
    have h2lt : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    have h1lt : (1 : ℝ) < Real.logb 2 (1 / δ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (one_div_pos.mpr hδ0)]
      simpa using h2lt
    linarith
  have hMleR : (oneWayMinMessagesRel (ε + δ) R : ℝ) ≤ (1 / η) * Real.logb 2 (1 / δ) := by
    calc (oneWayMinMessagesRel (ε + δ) R : ℝ) ≤ (T : ℝ) := by exact_mod_cast hMle
      _ ≤ Real.logb 2 (1 / δ) / η := hTle
      _ = (1 / η) * Real.logb 2 (1 / δ) := by ring
  rw [oneWayCommComplexityRel_eq_logb]
  calc Real.logb 2 (oneWayMinMessagesRel (ε + δ) R : ℝ)
      ≤ Real.logb 2 ((1 / η) * Real.logb 2 (1 / δ)) :=
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hMpos) hMleR
    _ = Real.logb 2 (1 / η) + Real.logb 2 (Real.logb 2 (1 / δ)) :=
        Real.logb_mul (one_div_pos.mpr hηpos).ne' hlog2pos.ne'

/-- Fixed-length bitstring ceiling version of Lemma 5 for general relations:
`R^{1,bit}_{ε + δ}(R) ≤ ⌈log₂(1 / eff^1_ε(R)) + log₂(log₂(1 / δ))⌉`. -/
theorem lemma_bit_comm_le_ceil_log_inv_efficiency_rel [Nonempty X] [Nonempty Z]
    (R : X → Y → Z → Prop) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (oneWayBitComplexityRel (ε + δ) R : ℝ) ≤
      ((⌈Real.logb 2 (1 / oneWayEfficiencyRel ε R) +
        Real.logb 2 (Real.logb 2 (1 / δ))⌉ : ℤ) : ℝ) := by
  have hle := lemma_comm_le_log_inv_efficiency_rel R hε0 hε1 hδ0 hδ1
  have hceil : (oneWayBitComplexityRel (ε + δ) R : ℤ) = ⌈oneWayCommComplexityRel (ε + δ) R⌉ :=
    oneWayBitComplexityRel_eq_ceil_comm (by linarith) R
  have hmono : (⌈oneWayCommComplexityRel (ε + δ) R⌉ : ℤ) ≤
      ⌈Real.logb 2 (1 / oneWayEfficiencyRel ε R) + Real.logb 2 (Real.logb 2 (1 / δ))⌉ :=
    Int.ceil_mono hle
  rw [← hceil] at hmono
  exact_mod_cast hmono

/-- Fixed-length bitstring additive-`+1` version of Lemma 5 for general relations:
`R^{1,bit}_{ε + δ}(R) ≤ log₂(1 / eff^1_ε(R)) + log₂(log₂(1 / δ)) + 1`. -/
theorem lemma_bit_comm_le_log_inv_efficiency_add_one_rel [Nonempty X] [Nonempty Z]
    (R : X → Y → Z → Prop) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (oneWayBitComplexityRel (ε + δ) R : ℝ) ≤
      Real.logb 2 (1 / oneWayEfficiencyRel ε R) + Real.logb 2 (Real.logb 2 (1 / δ)) + 1 := by
  have h1 := lemma_bit_comm_le_ceil_log_inv_efficiency_rel R hε0 hε1 hδ0 hδ1
  have h2 := Int.ceil_lt_add_one
    (Real.logb 2 (1 / oneWayEfficiencyRel ε R) + Real.logb 2 (Real.logb 2 (1 / δ)))
  linarith

end Lemma5Rel

/-! ### Partial-function specializations (`arXiv:2302.10431v1`) -/

section Lemma4

variable {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]

/-- **Simulation in Lemma 4 (`main.tex:274-279`)**: any public-coin one-way protocol with `M > 0`
messages and worst-case error at most `ε` induces a public-coin zero-communication protocol with
uniform non-abort efficiency `1 / M` and conditional error at most `ε`. -/
theorem exists_zeroComm_of_oneWay {M : ℕ} (hM : 0 < M) {ε : ℝ} {f : X → Y → Option Z}
    {μ : PublicCoinOneWay X Y Z M} (hμ : OneWaySolves μ ε f) :
    ∃ ν : PublicCoinZeroComm X Y Z,
      HasUniformEfficiency ν (1 / (M : ℝ)) ∧ ZeroCommSolves ν ε f := by
  simpa only [zeroCommSolves_iff_rel] using
    exists_zeroCommRel_of_oneWayRel hM (oneWaySolves_iff_rel.mp hμ)

/-- **Lemma 4 (`main.tex:270-273`)**:
for all `ε ∈ (0, 1/2)`, `R^1_ε(f) ≥ log₂(1 / eff^1_ε(f))`. -/
theorem lemma_comm_ge_log_inv_efficiency [Nonempty X] [Nonempty Z]
    (f : X → Y → Option Z) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Real.logb 2 (1 / oneWayEfficiency ε f) ≤ oneWayCommComplexity ε f := by
  rw [oneWayEfficiency_eq_rel, oneWayCommComplexity_eq_rel]
  exact lemma_comm_ge_log_inv_efficiency_rel _ hε0 hε1

/-- Fixed-length bitstring version of Lemma 4:
`log₂(1 / eff^1_ε(f)) ≤ R^{1,bit}_ε(f)`. -/
theorem lemma_bit_comm_ge_log_inv_efficiency [Nonempty X] [Nonempty Z]
    (f : X → Y → Option Z) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Real.logb 2 (1 / oneWayEfficiency ε f) ≤ (oneWayBitComplexity ε f : ℝ) := by
  rw [oneWayEfficiency_eq_rel, oneWayBitComplexity_eq_rel]
  exact lemma_bit_comm_ge_log_inv_efficiency_rel _ hε0 hε1

end Lemma4

section Lemma5

variable {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]

/-- **Simulation in Lemma 5 (`main.tex:316-331`)**: running `T ≥ 1` independent copies of a
public-coin zero-communication protocol with uniform efficiency `η` and error `≤ ε`, and having
Alice send the first non-aborting index `j ∈ Fin T` (defaulting to `0` if all abort), yields a
`T`-message public-coin one-way protocol with worst-case error at most `ε + (1 - η) ^ T`. -/
theorem exists_oneWay_of_zeroComm {T : ℕ} (hT : 0 < T) {ε η : ℝ} (hε : 0 ≤ ε)
    {f : X → Y → Option Z} {μ : PublicCoinZeroComm X Y Z}
    (hη : HasUniformEfficiency μ η) (hsol : ZeroCommSolves μ ε f) :
    ∃ ν : PublicCoinOneWay X Y Z T, OneWaySolves ν (ε + (1 - η) ^ T) f := by
  simpa only [oneWaySolves_iff_rel] using
    exists_oneWayRel_of_zeroCommRel hT hε hη (zeroCommSolves_iff_rel.mp hsol)

/-- **Lemma 5 (`main.tex:312-315`)**:
for all `δ, ε ∈ (0, 1/2)`, `R^1_{ε + δ}(f) ≤ log₂(1 / eff^1_ε(f)) + log₂(log₂(1 / δ))`. -/
theorem lemma_comm_le_log_inv_efficiency [Nonempty X] [Nonempty Z]
    (f : X → Y → Option Z) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    oneWayCommComplexity (ε + δ) f ≤
      Real.logb 2 (1 / oneWayEfficiency ε f) + Real.logb 2 (Real.logb 2 (1 / δ)) := by
  rw [oneWayCommComplexity_eq_rel, oneWayEfficiency_eq_rel]
  exact lemma_comm_le_log_inv_efficiency_rel _ hε0 hε1 hδ0 hδ1

/-- Fixed-length bitstring ceiling version of Lemma 5:
`R^{1,bit}_{ε + δ}(f) ≤ ⌈log₂(1 / eff^1_ε(f)) + log₂(log₂(1 / δ))⌉`. -/
theorem lemma_bit_comm_le_ceil_log_inv_efficiency [Nonempty X] [Nonempty Z]
    (f : X → Y → Option Z) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (oneWayBitComplexity (ε + δ) f : ℝ) ≤
      ((⌈Real.logb 2 (1 / oneWayEfficiency ε f) + Real.logb 2 (Real.logb 2 (1 / δ))⌉ : ℤ) : ℝ) := by
  rw [oneWayBitComplexity_eq_rel, oneWayEfficiency_eq_rel]
  exact lemma_bit_comm_le_ceil_log_inv_efficiency_rel _ hε0 hε1 hδ0 hδ1

/-- Fixed-length bitstring additive-`+1` version of Lemma 5:
`R^{1,bit}_{ε + δ}(f) ≤ log₂(1 / eff^1_ε(f)) + log₂(log₂(1 / δ)) + 1`. -/
theorem lemma_bit_comm_le_log_inv_efficiency_add_one [Nonempty X] [Nonempty Z]
    (f : X → Y → Option Z) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (oneWayBitComplexity (ε + δ) f : ℝ) ≤
      Real.logb 2 (1 / oneWayEfficiency ε f) + Real.logb 2 (Real.logb 2 (1 / δ)) + 1 := by
  rw [oneWayBitComplexity_eq_rel, oneWayEfficiency_eq_rel]
  exact lemma_bit_comm_le_log_inv_efficiency_add_one_rel _ hε0 hε1 hδ0 hδ1

end Lemma5

end Papers.arxiv_2302_10431
