module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import PaperLib.Probability.Coupling.MaximalCoupling
public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2301_08180.Defs

import PaperLib.Probability.Distributions.ChenStein.Approximation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Multinomial.Poisson
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Poisson Coupling and Exponential Equivalence for Local ALOHA Protocols

Total-variation Poisson approximation for the local slot attempt law `Bin(⌊b N⌋₊, p / N)` and
Dobrushin maximal couplings establishing exponential equivalence between the finite-`N` local-rule
protocols `(L, IB)` and `(L, MC)` and their i.i.d. Poisson / reference-measure counterparts from
Wolfgang König and Charles Kwofie, *The throughput in multi-channel (slotted) ALOHA: large
deviations and analysis of bad events* (`arXiv:2301.08180v1`,
`main.tex`). All results are proved under standard Lean axioms.

## Main declarations

- **Binomial-to-Poisson total variation convergence (§2.1)**: `tvDist_poissonMeasure_le`,
  `tvDist_binomial_poissonMeasure_le`, `tendsto_tvDist_binomial_alohaLocalSlotProb_poissonMeasure`.
- **Dobrushin couplings & exponential equivalence (§2.1 `\eqref{expequiv}` & §2.4)**:
  `alohaLocalIBPoissonCoupling`, `alohaLocalIBCoupledLeft`, `alohaLocalIBCoupledRight`,
  `measurable_alohaLocalIBCoupledLeft`, `measurable_alohaLocalIBCoupledRight`,
  `map_alohaLocalIBCoupledLeft_eq`, `map_alohaLocalIBCoupledRight_eq`,
  `areExponentiallyEquivalent_alohaLocalIB_poisson`, `alohaLocalMCCoupling`,
  `alohaLocalMCCoupledLeft`, `alohaLocalMCCoupledRight`, `measurable_alohaLocalMCCoupledLeft`,
  `measurable_alohaLocalMCCoupledRight`, `map_alohaLocalMCCoupledLeft_eq`,
  `map_alohaLocalMCCoupledRight_eq`, `areExponentiallyEquivalent_alohaLocalMC_refMeasure`.

## Source correspondence

- `main.tex`, §2.1 (`\label{sec-ProofLDPmicroslot}`,
  `\eqref{expequiv}`, lines 566–584): Poisson limit theorem and exponential equivalence for
  `(L, IB)`.
- `main.tex`, §2.4 (`\label{sec-ProofLDPmicroslot-LMC}`,
  line 696): Poisson convergence and exponential equivalence for `(L, MC)`.

## Formalization Notes

None. -/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory unitInterval
namespace Papers.arxiv_2301_08180

/-! ### 1. Total-variation Poisson approximation for `Bin(⌊b N⌋₊, p / N)` -/

section TotalVariation

private lemma tvDist_le_two_mul_of_forall_abs_sub_le {μ ν : Measure ℕ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ A : Set ℕ, |μ.real A - ν.real A| ≤ c) :
    tvDist μ ν ≤ 2 * c := by
  have hsup : (⨆ (A : Set ℕ) (_ : MeasurableSet A), μ A - ν A) ≤ ENNReal.ofReal c := by
    refine iSup₂_le fun A _ ↦ ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_toReal (measure_ne_top ν A),
      ← ENNReal.ofReal_sub _ (by positivity), ← measureReal_def, ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (h A))
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_tvDist,
    etvDist_eq_two_mul_iSup_sub (by simp : μ univ = ν univ),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  exact mul_le_mul_of_nonneg_left hsup (by positivity)

private lemma tvDist_poissonMeasure_le_of_le {r s : ℝ≥0} (hrs : r ≤ s) :
    tvDist (poissonMeasure r) (poissonMeasure s) ≤ 2 * ((s : ℝ) - (r : ℝ)) := by
  obtain ⟨d, rfl⟩ := exists_add_of_le hrs
  let P := (poissonMeasure r).prod (poissonMeasure d)
  have hfst : HasLaw Prod.fst (poissonMeasure r) P :=
    (measurePreserving_fst (μ := poissonMeasure r) (ν := poissonMeasure d)).hasLaw
  have hsnd : HasLaw Prod.snd (poissonMeasure d) P :=
    (measurePreserving_snd (μ := poissonMeasure r) (ν := poissonMeasure d)).hasLaw
  have hsum : HasLaw (fun xy : ℕ × ℕ ↦ xy.1 + xy.2) (poissonMeasure (r + d)) P :=
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).hasLaw_add_poissonMeasure
      hfst hsnd
  have htv := tvDist_le_two_mul_measureReal_ne_of_hasLaw hfst hsum
  have hset : {xy : ℕ × ℕ | xy.1 ≠ xy.1 + xy.2} = Set.univ ×ˢ ({0} : Set ℕ)ᶜ := by
    ext ⟨a, b⟩; simp
  have hcompl : (poissonMeasure d).real ({0} : Set ℕ)ᶜ = 1 - (poissonMeasure d).real {0} := by
    rw [measureReal_def, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one, measureReal_def]
  rw [hset, show P.real (Set.univ ×ˢ ({0} : Set ℕ)ᶜ) = (poissonMeasure d).real ({0} : Set ℕ)ᶜ by
      simp [P, measureReal_def],
    hcompl, poissonMeasure_real_singleton_zero] at htv
  push_cast at htv ⊢
  linarith [Real.add_one_le_exp (-(d : ℝ))]

/-- Total variation distance between two Poisson measures is at most twice the parameter gap. -/
theorem tvDist_poissonMeasure_le (r₁ r₂ : ℝ≥0) :
    tvDist (poissonMeasure r₁) (poissonMeasure r₂) ≤ 2 * |(r₁ : ℝ) - (r₂ : ℝ)| := by
  rcases le_total r₁ r₂ with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    exact tvDist_poissonMeasure_le_of_le h
  · rw [tvDist_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    exact tvDist_poissonMeasure_le_of_le h

/-- Chen–Stein total variation bound `tvDist (Bin(m, q)) (Poi(m q)) ≤ 2 m q²`. -/
theorem tvDist_binomial_poissonMeasure_le (m : ℕ) (q : unitInterval) :
    tvDist (binomial m q) (poissonMeasure (Real.toNNReal ((m : ℝ) * (q : ℝ)))) ≤
      2 * ((m : ℝ) * (q : ℝ) ^ 2) := by
  have hconst : poissonBinomialMeasure (fun _ : Fin m ↦ q) = binomial m q := by
    rw [poissonBinomialMeasure_const, Fintype.card_fin]
  have hnn : 0 ≤ (m : ℝ) * (q : ℝ) ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  refine tvDist_le_two_mul_of_forall_abs_sub_le hnn fun A ↦ ?_
  have hcs :=
    PaperLib.ProbabilityTheory.abs_poissonBinomialMeasure_real_sub_poissonMeasure_le_barbourEagleson
      (fun _ : Fin m ↦ q) A
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcs
  exact hcs.trans (mul_le_of_le_one_left hnn
    (barbourEaglesonFactor_le_one_of_nonneg (mul_nonneg (Nat.cast_nonneg _) q.2.1)))

private lemma coe_alohaLocalSlotProb_le_div {p : ℝ} (hp : 0 ≤ p) (N : ℕ) :
    (alohaLocalSlotProb p N : ℝ) ≤ p / (N : ℝ) := by
  rw [coe_alohaLocalSlotProb, max_eq_left (div_nonneg hp (Nat.cast_nonneg N))]
  exact min_le_left _ _

private lemma tendsto_alohaParticipants_mul_localSlotProb {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) :
    Tendsto (fun N : ℕ ↦ (alohaParticipants b N : ℝ) * (alohaLocalSlotProb p N : ℝ))
      atTop (𝓝 (b * p)) := by
  have hev : (fun N : ℕ ↦ (alohaParticipants b N : ℝ) * (alohaLocalSlotProb p N : ℝ)) =ᶠ[atTop]
      fun N : ℕ ↦ ((alohaParticipants b N : ℝ) / (N : ℝ)) * p := by
    filter_upwards [eventually_ge_atTop (max 1 (⌈p⌉₊ + 1))] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hpN : p ≤ (N : ℝ) := (Nat.le_ceil p).trans (Nat.cast_le.mpr (by omega))
    rw [coe_alohaLocalSlotProb_of_mem hp hpN]
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN1).ne'
    field_simp
  rw [tendsto_congr' hev]
  simpa using (tendsto_alohaParticipants_div hb).mul tendsto_const_nhds

/-- Poisson limit theorem: `tvDist (Bin(⌊b N⌋₊, p / N)) (Poi(b p)) → 0` as `N → ∞`. -/
theorem tendsto_tvDist_binomial_alohaLocalSlotProb_poissonMeasure {b p : ℝ} (hb : 0 ≤ b)
    (hp : 0 ≤ p) :
    Tendsto (fun N : ℕ ↦
        tvDist (binomial (alohaParticipants b N) (alohaLocalSlotProb p N))
          (poissonMeasure (Real.toNNReal (b * p))))
      atTop (𝓝 0) := by
  let lam : ℕ → ℝ := fun N ↦ (alohaParticipants b N : ℝ) * (alohaLocalSlotProb p N : ℝ)
  let bound : ℕ → ℝ := fun N ↦
    2 * ((alohaParticipants b N : ℝ) * (alohaLocalSlotProb p N : ℝ) ^ 2) + 2 * |lam N - b * p|
  have h1 : Tendsto (fun N : ℕ ↦
      2 * ((alohaParticipants b N : ℝ) * (alohaLocalSlotProb p N : ℝ) ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun N : ℕ ↦ 2 * (b * p ^ 2) * (1 / (N : ℝ)))
      (by simpa using tendsto_const_nhds.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hq := coe_alohaLocalSlotProb_le_div hp N
    have hm := alohaParticipants_le_mul hb N
    calc
      2 * ((alohaParticipants b N : ℝ) * (alohaLocalSlotProb p N : ℝ) ^ 2)
        ≤ 2 * ((b * (N : ℝ)) * (p / (N : ℝ)) ^ 2) := by
          gcongr; exact (alohaLocalSlotProb p N).2.1
      _ = 2 * (b * p ^ 2) * (1 / (N : ℝ)) := by
          have hNne : (N : ℝ) ≠ 0 := hNpos.ne'; field_simp
  have h2 : Tendsto (fun N : ℕ ↦ 2 * |lam N - b * p|) atTop (𝓝 0) := by
    have hsub := (tendsto_alohaParticipants_mul_localSlotProb hb hp).sub
      (tendsto_const_nhds (x := b * p))
    simpa [lam] using tendsto_const_nhds.mul hsub.abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [bound] using h1.add h2)
    (Eventually.of_forall fun _ ↦ tvDist_nonneg) (Eventually.of_forall fun N ↦ ?_)
  calc
    tvDist (binomial (alohaParticipants b N) (alohaLocalSlotProb p N))
        (poissonMeasure (Real.toNNReal (b * p)))
      ≤ tvDist (binomial (alohaParticipants b N) (alohaLocalSlotProb p N))
          (poissonMeasure (Real.toNNReal (lam N))) +
        tvDist (poissonMeasure (Real.toNNReal (lam N)))
          (poissonMeasure (Real.toNNReal (b * p))) := tvDist_triangle _ _ _
    _ ≤ 2 * ((alohaParticipants b N : ℝ) * (alohaLocalSlotProb p N : ℝ) ^ 2) +
        2 * |(Real.toNNReal (lam N) : ℝ) - (Real.toNNReal (b * p) : ℝ)| :=
        add_le_add (tvDist_binomial_poissonMeasure_le _ _) (tvDist_poissonMeasure_le _ _)
    _ = bound N := by
        rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) (alohaLocalSlotProb p N).2.1),
          Real.coe_toNNReal _ (mul_nonneg hb hp)]

end TotalVariation

/-! ### 2. Dobrushin coupling & exponential equivalence for `(L, IB)` and `(L, MC)` -/

section ExponentialEquivalence

private lemma exp_mul_le_half_add_exp_sq (x y : ℝ) :
    Real.exp (x + y) ≤ (1 / 2) * (Real.exp (2 * x) + Real.exp (2 * y)) := by
  rw [Real.exp_add, show 2 * x = x + x by ring, show 2 * y = y + y by ring,
    Real.exp_add, Real.exp_add]
  nlinarith [sq_nonneg (Real.exp x - Real.exp y)]

private lemma exp_chebyshev_pointwise {C K D U V : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (_hD0 : 0 ≤ D)
    (hDUV : D ≤ U + V) (hU0 : 0 ≤ U) (hV0 : 0 ≤ V) (hne : Prop) [Decidable hne]
    (hzero : ¬ hne → D = 0) :
    Real.exp (C * D) ≤
      1 + Real.exp (2 * C * K) * (if hne then (1 : ℝ) else 0) +
        Real.exp (-K) * (Real.exp (2 * (C + 1) * U) + Real.exp (2 * (C + 1) * V)) := by
  have hterm : ∀ x : ℝ, 0 ≤ x →
      Real.exp (2 * C * x) ≤ Real.exp (2 * C * K) + Real.exp (-K) * Real.exp (2 * (C + 1) * x) := by
    intro x hx
    by_cases hxK : x ≤ K
    · linarith [Real.exp_le_exp.mpr (show 2 * C * x ≤ 2 * C * K by nlinarith),
        show 0 ≤ Real.exp (-K) * Real.exp (2 * (C + 1) * x) by positivity]
    · have h1 : Real.exp (2 * C * x) ≤ Real.exp (-K) * Real.exp (2 * (C + 1) * x) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      linarith [Real.exp_pos (2 * C * K)]
  by_cases hh : hne
  · simp only [hh, ↓reduceIte, mul_one]
    have h0 := (Real.exp_le_exp.mpr (show C * D ≤ C * U + C * V by nlinarith)).trans
      (exp_mul_le_half_add_exp_sq (C * U) (C * V))
    rw [show 2 * (C * U) = 2 * C * U by ring, show 2 * (C * V) = 2 * C * V by ring] at h0
    have hU := hterm U hU0
    have hV := hterm V hV0
    linarith [Real.exp_pos (2 * C * K),
      show 0 ≤ Real.exp (-K) * (Real.exp (2 * (C + 1) * U) + Real.exp (2 * (C + 1) * V)) by
        positivity]
  · simp only [hh, ↓reduceIte, mul_zero, add_zero, hzero hh, Real.exp_zero]
    linarith [show 0 ≤ Real.exp (-K) * (Real.exp (2 * (C + 1) * U) + Real.exp (2 * (C + 1) * V)) by
      positivity]

private lemma limsup_mul_log_prob_sum_gt_eq_bot {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (π : ℕ → Measure Ω₀) [∀ n, IsProbabilityMeasure (π n)]
    (D U V : ℕ → Ω₀ → ℝ) (hDm : ∀ n, Measurable (D n))
    (hD0 : ∀ n ω, 0 ≤ D n ω) (hU0 : ∀ n ω, 0 ≤ U n ω)
    (hV0 : ∀ n ω, 0 ≤ V n ω) (hDUV : ∀ n ω, D n ω ≤ U n ω + V n ω)
    (hne_tendsto : Tendsto (fun n ↦ (π n).real {ω | D n ω ≠ 0}) atTop (𝓝 0))
    (hmom : ∀ t : ℝ, 0 ≤ t → ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      Integrable (fun ω ↦ Real.exp (t * U n ω)) (π n) ∧
      Integrable (fun ω ↦ Real.exp (t * V n ω)) (π n) ∧
      ∫ ω, Real.exp (t * U n ω) ∂(π n) ≤ M ∧
      ∫ ω, Real.exp (t * V n ω) ∂(π n) ≤ M)
    {η : ℝ} (hη : 0 < η) :
    limsup (fun n : ℕ ↦
      ((((n + 1 : ℝ≥0))⁻¹ : ℝ) : EReal) *
        ENNReal.log ((Measure.pi fun _ : Fin (n + 1) ↦ π n)
          {w : Fin (n + 1) → Ω₀ | η * (n + 1 : ℝ) < ∑ j : Fin (n + 1), D n (w j)}))
      atTop = ⊥ := by
  classical
  rw [EReal.eq_bot_iff_forall_lt]
  intro R
  let C : ℝ := (max (-R) 0 + 2) / η
  have hC : 0 < C := by positivity
  obtain ⟨M, hM0, hM⟩ := hmom (2 * (C + 1)) (by positivity)
  obtain ⟨M₂, _, hM₂⟩ := hmom (2 * C) (by positivity)
  let K : ℝ := Real.log (2 * M + 1) + 2
  have hK0 : 0 ≤ K := add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have htail : 2 * M * Real.exp (-K) ≤ 1 / 2 := by
    have hK : Real.exp K = (2 * M + 1) * Real.exp 2 := by
      dsimp [K]; rw [Real.exp_add, Real.exp_log (by positivity)]
    rw [Real.exp_neg, hK, mul_inv]
    have h1 : 2 * M * (2 * M + 1)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity)]; linarith
    have h2 : (Real.exp 2)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]; linarith [Real.add_one_le_exp (2 : ℝ)]
    calc
      2 * M * ((2 * M + 1)⁻¹ * (Real.exp 2)⁻¹) = (2 * M * (2 * M + 1)⁻¹) * (Real.exp 2)⁻¹ := by
        ring
      _ ≤ 1 * (1 / 2) := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 / 2 := one_mul _
  have hInt_exp : ∀ n : ℕ, Integrable (fun ω ↦ Real.exp (C * D n ω)) (π n) := fun n ↦ by
    refine Integrable.mono' (((hM₂ n).1.add (hM₂ n).2.1).const_mul (1 / 2))
      ((Real.measurable_exp.comp (measurable_const.mul (hDm n))).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      Real.exp (C * D n ω) ≤ Real.exp (C * U n ω + C * V n ω) :=
        Real.exp_le_exp.mpr (by nlinarith [hDUV n ω])
      _ ≤ (1 / 2) * (Real.exp (2 * (C * U n ω)) + Real.exp (2 * (C * V n ω))) :=
        exp_mul_le_half_add_exp_sq _ _
      _ = (1 / 2) * (Real.exp (2 * C * U n ω) + Real.exp (2 * C * V n ω)) := by ring_nf
  have hev_mgf : ∀ᶠ n : ℕ in atTop, ∫ ω, Real.exp (C * D n ω) ∂(π n) ≤ Real.exp 1 := by
    have hne_ev : ∀ᶠ n : ℕ in atTop,
        Real.exp (2 * C * K) * (π n).real {ω | D n ω ≠ 0} ≤ 1 / 2 := by
      have ht := (tendsto_const_nhds (x := Real.exp (2 * C * K))).mul hne_tendsto
      rw [mul_zero] at ht
      exact ((tendsto_order.mp ht).2 (1 / 2) (by positivity)).mono fun _ h ↦ h.le
    filter_upwards [hne_ev] with n hn
    have hne_meas : MeasurableSet {ω | D n ω ≠ 0} := (hDm n) (measurableSet_singleton 0).compl
    let g₁ : Ω₀ → ℝ := fun ω ↦
      1 + Real.exp (2 * C * K) * ({ω | D n ω ≠ 0}.indicator (1 : Ω₀ → ℝ) ω)
    let g₂ : Ω₀ → ℝ := fun ω ↦
      Real.exp (-K) * (Real.exp (2 * (C + 1) * U n ω) + Real.exp (2 * (C + 1) * V n ω))
    have hg₁ : Integrable g₁ (π n) :=
      (integrable_const (1 : ℝ)).add (((integrable_const (1 : ℝ)).indicator hne_meas).const_mul _)
    have hg₂ : Integrable g₂ (π n) := ((hM n).1.add (hM n).2.1).const_mul _
    have hIg₁ : ∫ ω, g₁ ω ∂(π n) = 1 + Real.exp (2 * C * K) * (π n).real {ω | D n ω ≠ 0} := by
      have hadd := integral_add (μ := π n) (integrable_const (1 : ℝ))
        (((integrable_const (1 : ℝ)).indicator hne_meas).const_mul (Real.exp (2 * C * K)))
      change ∫ ω, (1 + Real.exp (2 * C * K) *
        {ω | D n ω ≠ 0}.indicator (fun _ : Ω₀ ↦ (1 : ℝ)) ω) ∂(π n) = _
      rw [hadd, integral_const_mul, integral_indicator_const (1 : ℝ) hne_meas, integral_const]
      simp
    have hIg₂ : ∫ ω, g₂ ω ∂(π n) = Real.exp (-K) *
        ((∫ ω, Real.exp (2 * (C + 1) * U n ω) ∂(π n)) +
         ∫ ω, Real.exp (2 * (C + 1) * V n ω) ∂(π n)) := by
      have ha1 := integral_add (μ := π n) (hM n).1 (hM n).2.1
      dsimp only [g₂]; rw [integral_const_mul]; congr 1
    calc
      ∫ ω, Real.exp (C * D n ω) ∂(π n)
        ≤ ∫ ω, (g₁ ω + g₂ ω) ∂(π n) := by
          refine integral_mono (hInt_exp n) (hg₁.add hg₂) fun ω ↦ ?_
          simpa [g₁, g₂, Set.indicator_apply] using
            exp_chebyshev_pointwise hC.le hK0 (hD0 n ω) (hDUV n ω) (hU0 n ω) (hV0 n ω)
              (D n ω ≠ 0) (fun h ↦ by push Not at h; exact h)
      _ = (∫ ω, g₁ ω ∂(π n)) + ∫ ω, g₂ ω ∂(π n) := integral_add hg₁ hg₂
      _ ≤ 1 + 1 / 2 + Real.exp (-K) * (M + M) := by
          rw [hIg₁, hIg₂]
          have hexpK : 0 ≤ Real.exp (-K) := (Real.exp_pos _).le
          nlinarith [(hM n).2.2.1, (hM n).2.2.2]
      _ ≤ Real.exp 1 := by
          linarith [show 1 + 1 / 2 + Real.exp (-K) * (M + M) =
            1 + 1 / 2 + 2 * M * Real.exp (-K) by ring, Real.add_one_le_exp (1 : ℝ)]
  refine (limsup_le_of_le (by isBoundedDefault) ?_).trans_lt (EReal.coe_lt_coe_iff.mpr
    (show -C * η + 1 < R by
      have : C * η = max (-R) 0 + 2 := div_mul_cancel₀ _ hη.ne'
      linarith [le_max_left (-R) 0]))
  filter_upwards [hev_mgf] with n hEn
  let Pn := Measure.pi fun _ : Fin (n + 1) ↦ π n
  let gn : Ω₀ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (C * D n ω))
  have hgm : Measurable gn :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hDm n)))
  let Gn : (Fin (n + 1) → Ω₀) → ℝ≥0∞ := fun w ↦ ∏ j : Fin (n + 1), gn (w j)
  have hGn_lint : ∫⁻ w, Gn w ∂Pn =
      (ENNReal.ofReal (∫ ω, Real.exp (C * D n ω) ∂(π n))) ^ (n + 1) := by
    have hind : ProbabilityTheory.iIndepFun
        (fun (j : Fin (n + 1)) (w : Fin (n + 1) → Ω₀) ↦ gn (w j)) Pn :=
      (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ gn) (fun _ ↦ hgm)
    have hcoord : ∀ j : Fin (n + 1), ∫⁻ w, gn (w j) ∂Pn = ∫⁻ x, gn x ∂π n := fun j ↦
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ π n) j).lintegral_comp hgm
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
      (fun j ↦ hgm.comp (measurable_pi_apply j))]
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact (ofReal_integral_eq_lintegral_ofReal (hInt_exp n)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
  let thresh : ℝ≥0∞ := ENNReal.ofReal (Real.exp (C * η * (n + 1 : ℝ)))
  have hsub : {w : Fin (n + 1) → Ω₀ | η * (n + 1 : ℝ) < ∑ j : Fin (n + 1), D n (w j)} ⊆
      {w : Fin (n + 1) → Ω₀ | thresh ≤ Gn w} := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw ⊢
    have hprod_eq : Gn w = ENNReal.ofReal (Real.exp (C * ∑ j : Fin (n + 1), D n (w j))) := by
      simp only [Gn, gn, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
        ← Real.exp_sum, Finset.mul_sum]
    rw [hprod_eq]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hmarkov : thresh * Pn {w | η * (n + 1 : ℝ) < ∑ j, D n (w j)} ≤
      (ENNReal.ofReal (Real.exp 1)) ^ (n + 1) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) (by simp)).trans
      ((mul_meas_ge_le_lintegral (Finset.measurable_prod Finset.univ fun j _ ↦
        hgm.comp (measurable_pi_apply j)) thresh).trans
        (hGn_lint.le.trans (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hEn) _)))
  have hlog := ENNReal.log_monotone hmarkov
  rw [ENNReal.log_mul_add, ENNReal.log_pow, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
    Real.log_exp, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
  change ((C * η * (n + 1 : ℝ) : ℝ) : EReal) +
    ENNReal.log (Pn {w | η * (n + 1 : ℝ) < ∑ j, D n (w j)}) ≤
    ((n + 1 : ℕ) : EReal) * (1 : EReal) at hlog
  rw [mul_one] at hlog
  let invN : ℝ := (((n + 1 : ℝ≥0))⁻¹ : ℝ)
  have hinvN_pos : 0 < invN := by positivity
  have hinvN_eq : invN = ((n + 1 : ℝ))⁻¹ := by dsimp [invN]; push_cast; rfl
  have hNne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr hinvN_pos.le)
  have h1 : (invN : EReal) * (((C * η * (n + 1 : ℝ) : ℝ) : EReal) +
      ENNReal.log (Pn {w | η * (n + 1 : ℝ) < ∑ j, D n (w j)})) =
      ((C * η : ℝ) : EReal) +
        (invN : EReal) * ENNReal.log (Pn {w | η * (n + 1 : ℝ) < ∑ j, D n (w j)}) := by
    rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hinvN_pos.le)
      (EReal.coe_ne_top _), ← EReal.coe_mul]
    congr 2; rw [hinvN_eq]; field_simp
  have h2 : (invN : EReal) * ((n + 1 : ℕ) : EReal) = (1 : EReal) := by
    rw [show ((n + 1 : ℕ) : EReal) = (((n + 1 : ℝ) : ℝ) : EReal) by norm_cast, ← EReal.coe_mul,
      hinvN_eq, inv_mul_cancel₀ hNne]
    rfl
  rw [h1, h2] at hmul
  change (invN : EReal) * ENNReal.log (Pn {w | η * (n + 1 : ℝ) < ∑ j, D n (w j)}) ≤
    ((-C * η + 1 : ℝ) : EReal)
  rcases eq_or_ne (ENNReal.log (Pn {w | η * (n + 1 : ℝ) < ∑ j, D n (w j)})) ⊥ with hbot | hnbot
  · rw [hbot, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hinvN_pos)]; exact bot_le
  · have htop : ENNReal.log (Pn {w | η * (n + 1 : ℝ) < ∑ j, D n (w j)}) ≠ ⊤ := by
      rw [ne_eq, ENNReal.log_eq_top_iff]; exact measure_ne_top Pn _
    lift ENNReal.log (Pn {w | η * (n + 1 : ℝ) < ∑ j, D n (w j)}) to ℝ using ⟨htop, hnbot⟩ with L
    rw [← EReal.coe_mul, ← EReal.coe_add] at hmul
    change ((C * η + invN * L : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) at hmul
    rw [EReal.coe_le_coe_iff, ← EReal.coe_mul, EReal.coe_le_coe_iff] at *
    linarith

private lemma integral_exp_mul_binomial_le {m : ℕ} {q : unitInterval} {lam t : ℝ} (ht : 0 ≤ t)
    (hmq : (m : ℝ) * (q : ℝ) ≤ lam) :
    ∫ k : ℕ, Real.exp (t * (k : ℝ)) ∂binomial m q ≤ Real.exp (lam * (Real.exp t - 1)) := by
  rw [integral_binomial]; simp only [smul_eq_mul]
  have hsum : (∑ k ∈ Finset.Iic m,
      (m.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (m - k) * Real.exp (t * (k : ℝ))) =
      ((q : ℝ) * Real.exp t + (1 - (q : ℝ))) ^ m := by
    rw [← Nat.range_succ_eq_Iic, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) t]; ring
  rw [hsum]
  have hbase_nn : 0 ≤ (q : ℝ) * Real.exp t + (1 - (q : ℝ)) := by
    have : 0 ≤ (q : ℝ) := q.2.1; have : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2; positivity
  calc
    ((q : ℝ) * Real.exp t + (1 - (q : ℝ))) ^ m
      ≤ (Real.exp ((q : ℝ) * (Real.exp t - 1))) ^ m := pow_le_pow_left₀ hbase_nn
          (by linarith [Real.add_one_le_exp ((q : ℝ) * (Real.exp t - 1))]) m
    _ = Real.exp ((m : ℝ) * (q : ℝ) * (Real.exp t - 1)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (lam * (Real.exp t - 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmq (by linarith [Real.add_one_le_exp t]))

private lemma alohaLocalSlotExpMoment_le {b p t : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (N : ℕ) :
    ∫ k : ℕ, Real.exp (t * (k : ℝ))
      ∂binomial (alohaParticipants b (N + 1)) (alohaLocalSlotProb p (N + 1)) ≤
      Real.exp (b * p * (Real.exp t - 1)) := by
  refine integral_exp_mul_binomial_le ht ?_
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  calc
    (alohaParticipants b (N + 1) : ℝ) * (alohaLocalSlotProb p (N + 1) : ℝ)
      ≤ (b * ((N + 1 : ℕ) : ℝ)) * (p / ((N + 1 : ℕ) : ℝ)) := by
        gcongr
        · exact (alohaLocalSlotProb p (N + 1)).2.1
        · exact alohaParticipants_le_mul hb (N + 1)
        · exact coe_alohaLocalSlotProb_le_div hp (N + 1)
    _ = b * p := by have hNne : ((N + 1 : ℕ) : ℝ) ≠ 0 := hNpos.ne'; field_simp

private lemma integrable_exp_mul_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine (TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp t)).summable.congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm (k : ℝ) t]

private lemma integral_exp_mul_poissonMeasure_eq (r : ℝ≥0) (t : ℝ) :
    ∫ k : ℕ, Real.exp (t * (k : ℝ)) ∂poissonMeasure r = Real.exp ((r : ℝ) * (Real.exp t - 1)) := by
  rw [integral_poissonMeasure]; simp only [smul_eq_mul]
  have hfun : (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
      Real.exp (t * (k : ℝ))) =
      fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) * Real.exp t ^ k := by
    funext k; rw [← Real.exp_nat_mul, mul_comm (k : ℝ) t]
  rw [hfun, (TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp t)).tsum_eq,
    mul_comm (Real.exp t - 1) (r : ℝ)]

private lemma map_pi_coord {ι Ω γ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace γ]
    {π : Measure Ω} [IsProbabilityMeasure π] {ρ : Measure γ} {f : Ω → γ}
    (hmp : MeasurePreserving f π ρ) :
    (Measure.pi fun _ : ι ↦ π).map (fun (w : ι → Ω) (j : ι) ↦ f (w j)) =
      Measure.pi fun _ : ι ↦ ρ := by
  have hind : ProbabilityTheory.iIndepFun (fun (j : ι) (w : ι → Ω) ↦ f (w j))
      (Measure.pi fun _ : ι ↦ π) :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ f) (fun _ ↦ hmp.measurable)
  exact (hind.hasLaw_pi fun j ↦ (hmp.comp (measurePreserving_eval (fun _ ↦ π) j)).hasLaw).map_eq

/-! #### 2a. Coupling and exponential equivalence for `(L, IB)` -/

/-- Dobrushin maximal coupling across `n + 1` slots for `(L, IB)` vs `Poi(b p)`. -/
def alohaLocalIBPoissonCoupling (b p : ℝ) (n : ℕ) : Measure (Fin (n + 1) → ℕ × ℕ) :=
  Measure.pi fun _ : Fin (n + 1) ↦
    ((dobrushinProbabilityCoupling
      (binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1))).toProbabilityMeasure
      (poissonMeasure (Real.toNNReal (b * p))).toProbabilityMeasure).1 : Measure (ℕ × ℕ))

theorem alohaLocalIBPoissonCoupling_def {b p : ℝ} {n : ℕ} :
    alohaLocalIBPoissonCoupling b p n = Measure.pi fun _ : Fin (n + 1) ↦
      ((dobrushinProbabilityCoupling
        (binomial (alohaParticipants b (n + 1))
          (alohaLocalSlotProb p (n + 1))).toProbabilityMeasure
        (poissonMeasure (Real.toNNReal (b * p))).toProbabilityMeasure).1 : Measure (ℕ × ℕ)) := (rfl)

/-- `alohaLocalIBPoissonCoupling b p n` is a probability measure. -/
instance instIsProbabilityMeasureAlohaLocalIBPoissonCoupling (b p : ℝ) (n : ℕ) :
    IsProbabilityMeasure (alohaLocalIBPoissonCoupling b p n) := by
  rw [alohaLocalIBPoissonCoupling_def]; infer_instance

/-- Left empirical feature average on the `(L, IB)`–Poisson coupling space. -/
def alohaLocalIBCoupledLeft (κ n : ℕ) (w : Fin (n + 1) → ℕ × ℕ) : ℝ × ℝ × ℝ :=
  (((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).1).1) / (n + 1 : ℝ)),
   ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).1).2.1) / (n + 1 : ℝ)),
   ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).1).2.2) / (n + 1 : ℝ)))

theorem alohaLocalIBCoupledLeft_def {κ n : ℕ} {w : Fin (n + 1) → ℕ × ℕ} :
    alohaLocalIBCoupledLeft κ n w =
      (((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).1).1) / (n + 1 : ℝ)),
       ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).1).2.1) / (n + 1 : ℝ)),
       ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).1).2.2) / (n + 1 : ℝ))) := (rfl)

/-- Right empirical feature average on the `(L, IB)`–Poisson coupling space. -/
def alohaLocalIBCoupledRight (κ n : ℕ) (w : Fin (n + 1) → ℕ × ℕ) : ℝ × ℝ × ℝ :=
  (((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).2).1) / (n + 1 : ℝ)),
   ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).2).2.1) / (n + 1 : ℝ)),
   ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).2).2.2) / (n + 1 : ℝ)))

theorem alohaLocalIBCoupledRight_def {κ n : ℕ} {w : Fin (n + 1) → ℕ × ℕ} :
    alohaLocalIBCoupledRight κ n w =
      (((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).2).1) / (n + 1 : ℝ)),
       ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).2).2.1) / (n + 1 : ℝ)),
       ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).2).2.2) / (n + 1 : ℝ))) := (rfl)

/-- Measurability of `alohaLocalIBCoupledLeft κ n`. -/
theorem measurable_alohaLocalIBCoupledLeft (κ n : ℕ) :
    Measurable (alohaLocalIBCoupledLeft κ n) := by
  have hfn : alohaLocalIBCoupledLeft κ n = fun w ↦
      (((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).1).1) / (n + 1 : ℝ)),
       ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).1).2.1) / (n + 1 : ℝ)),
       ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).1).2.2) / (n + 1 : ℝ))) :=
    funext fun _ ↦ alohaLocalIBCoupledLeft_def
  rw [hfn]; fun_prop

/-- Measurability of `alohaLocalIBCoupledRight κ n`. -/
theorem measurable_alohaLocalIBCoupledRight (κ n : ℕ) :
    Measurable (alohaLocalIBCoupledRight κ n) := by
  have hfn : alohaLocalIBCoupledRight κ n = fun w ↦
      (((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).2).1) / (n + 1 : ℝ)),
       ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).2).2.1) / (n + 1 : ℝ)),
       ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (w j).2).2.2) / (n + 1 : ℝ))) :=
    funext fun _ ↦ alohaLocalIBCoupledRight_def
  rw [hfn]; fun_prop

/-- Left marginal of `alohaLocalIBPoissonCoupling b p n` under `alohaLocalIBCoupledLeft κ n` is
`alohaLocalIBLaw b p κ (n + 1)`. -/
theorem map_alohaLocalIBCoupledLeft_eq (b p : ℝ) (κ n : ℕ) :
    (alohaLocalIBPoissonCoupling b p n).map (alohaLocalIBCoupledLeft κ n) =
      alohaLocalIBLaw b p κ (n + 1) := by
  let φ : (Fin (n + 1) → ℕ) → ℝ × ℝ × ℝ := fun z ↦
    (((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (z j)).1) / (n + 1 : ℝ)),
     ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (z j)).2.1) / (n + 1 : ℝ)),
     ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (z j)).2.2) / (n + 1 : ℝ)))
  have hφ : Measurable φ := by fun_prop
  have h2 : alohaLocalIBScaled (b := b) (N := n + 1) κ =
      φ ∘ fun (ω : AlohaLocalIBConfig b (n + 1)) (j : Fin (n + 1)) ↦
        alohaLocalIBSlotAttempts ω j := by
    funext ω; ext <;> simp [φ, alohaLocalIBAttempts_def, alohaLocalIBDelivered_def,
      alohaLocalIBSuccessSlots_def, alohaLocalIBSlotDelivered_def, alohaLocalIBSlotSuccess_def]
  have hslot_law : (alohaLocalIBMeasure b p (n + 1)).map
      (fun (ω : AlohaLocalIBConfig b (n + 1)) (j : Fin (n + 1)) ↦ alohaLocalIBSlotAttempts ω j) =
      Measure.pi fun _ : Fin (n + 1) ↦
        binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1)) :=
    ((iIndepFun_alohaLocalIBSlotAttempts b p (n + 1)).hasLaw_pi
      (hasLaw_alohaLocalIBSlotAttempts b p (n + 1))).map_eq
  rw [show alohaLocalIBCoupledLeft κ n = φ ∘ fun w j ↦ (w j).1 from rfl,
    ← Measure.map_map hφ (by fun_prop), alohaLocalIBPoissonCoupling_def,
    map_pi_coord (dobrushinProbabilityCoupling _ _).2.measurePreserving_fst,
    Measure.coe_toProbabilityMeasure, alohaLocalIBLaw_def, h2,
    ← Measure.map_map hφ (measurable_of_finite _), hslot_law]

/-- Right marginal of `alohaLocalIBPoissonCoupling b p n` under `alohaLocalIBCoupledRight κ n` is
the pushforward of `Poi(b p)^{⊗ (n + 1)}`. -/
theorem map_alohaLocalIBCoupledRight_eq (b p : ℝ) (κ n : ℕ) :
    (alohaLocalIBPoissonCoupling b p n).map (alohaLocalIBCoupledRight κ n) =
      (Measure.pi fun _ : Fin (n + 1) ↦ poissonMeasure (Real.toNNReal (b * p))).map
        (fun z : Fin (n + 1) → ℕ ↦
          (((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (z j)).1) / (n + 1 : ℝ)),
           ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (z j)).2.1) / (n + 1 : ℝ)),
           ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (z j)).2.2) / (n + 1 : ℝ)))) := by
  let φ : (Fin (n + 1) → ℕ) → ℝ × ℝ × ℝ := fun z ↦
    (((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (z j)).1) / (n + 1 : ℝ)),
     ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (z j)).2.1) / (n + 1 : ℝ)),
     ((∑ j : Fin (n + 1), (alohaIBSlotFeature κ (z j)).2.2) / (n + 1 : ℝ)))
  have hφ : Measurable φ := by fun_prop
  rw [show alohaLocalIBCoupledRight κ n = φ ∘ fun w j ↦ (w j).2 from rfl,
    ← Measure.map_map hφ (by fun_prop), alohaLocalIBPoissonCoupling_def,
    map_pi_coord (dobrushinProbabilityCoupling _ _).2.measurePreserving_snd,
    Measure.coe_toProbabilityMeasure]

private lemma dist_alohaIBSlotFeature_le (κ a a' : ℕ) :
    dist (alohaIBSlotFeature κ a) (alohaIBSlotFeature κ a') ≤
      ((max κ 1 : ℕ) : ℝ) * |(a : ℝ) - (a' : ℝ)| := by
  by_cases haa' : a = a'
  · subst haa'; simp
  have hne : (a : ℤ) - (a' : ℤ) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_injective.ne haa')
  have hge1 : (1 : ℝ) ≤ |(a : ℝ) - (a' : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hmax_ge1 : (1 : ℝ) ≤ ((max κ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right κ 1
  have hmax_geκ : (κ : ℝ) ≤ ((max κ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left κ 1
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [alohaIBSlotFeature_fst, alohaIBSlotFeature_snd_fst, alohaIBSlotFeature_snd_snd]
  refine max_le (le_mul_of_one_le_left (abs_nonneg _) hmax_ge1) (max_le ?_ ?_)
  · have h1 : 0 ≤ if a ≤ κ then (a : ℝ) else 0 := by split_ifs <;> positivity
    have h2 : (if a ≤ κ then (a : ℝ) else 0) ≤ (κ : ℝ) := by
      split_ifs with h <;> [exact_mod_cast h; positivity]
    have h3 : 0 ≤ if a' ≤ κ then (a' : ℝ) else 0 := by split_ifs <;> positivity
    have h4 : (if a' ≤ κ then (a' : ℝ) else 0) ≤ (κ : ℝ) := by
      split_ifs with h <;> [exact_mod_cast h; positivity]
    have habs : |(if a ≤ κ then (a : ℝ) else 0) - (if a' ≤ κ then (a' : ℝ) else 0)| ≤ (κ : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [show (0 : ℝ) ≤ ((max κ 1 : ℕ) : ℝ) by positivity]
  · have habs : |(if a ≤ κ then (1 : ℝ) else 0) - (if a' ≤ κ then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    nlinarith [show (0 : ℝ) ≤ ((max κ 1 : ℕ) : ℝ) by positivity]

/-- Exponential equivalence of `alohaLocalIBLaw b p κ` and the empirical feature averages of
i.i.d. `Poi(b p)` variables at speed `(n + 1)⁻¹`. -/
theorem areExponentiallyEquivalent_alohaLocalIB_poisson {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    (κ : ℕ) :
    AreExponentiallyEquivalent atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (alohaLocalIBPoissonCoupling b p) (alohaLocalIBCoupledLeft κ)
      (alohaLocalIBCoupledRight κ) := by
  rw [areExponentiallyEquivalent_def]
  intro δ hδ
  let π : ℕ → Measure (ℕ × ℕ) := fun n ↦
    ((dobrushinProbabilityCoupling
      (binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1))).toProbabilityMeasure
      (poissonMeasure (Real.toNNReal (b * p))).toProbabilityMeasure).1 : Measure (ℕ × ℕ))
  let D : ℕ → ℕ × ℕ → ℝ := fun _ ab ↦ |(ab.1 : ℝ) - (ab.2 : ℝ)|
  let U : ℕ → ℕ × ℕ → ℝ := fun _ ab ↦ (ab.1 : ℝ)
  let V : ℕ → ℕ × ℕ → ℝ := fun _ ab ↦ (ab.2 : ℝ)
  have hne_tendsto : Tendsto (fun n ↦ (π n).real {ab : ℕ × ℕ | D n ab ≠ 0}) atTop (𝓝 0) := by
    have heq : (fun n ↦ (π n).real {ab : ℕ × ℕ | D n ab ≠ 0}) =
        fun n ↦ (1 / 2 : ℝ) *
          tvDist (binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1)))
            (poissonMeasure (Real.toNNReal (b * p))) := by
      funext n
      rw [show {ab : ℕ × ℕ | D n ab ≠ 0} = (diagonal ℕ)ᶜ by ext ⟨a, a'⟩; simp [D, sub_eq_zero]]
      have h2 := two_mul_dobrushinCoupling_real_compl_diagonal
        (μ := binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1)))
        (ν := poissonMeasure (Real.toNNReal (b * p))) (by simp)
      dsimp [π]
      rw [coe_dobrushinProbabilityCoupling, Measure.coe_toProbabilityMeasure,
        Measure.coe_toProbabilityMeasure]
      linarith
    rw [heq]
    simpa using tendsto_const_nhds.mul
      ((tendsto_tvDist_binomial_alohaLocalSlotProb_poissonMeasure hb hp).comp
        (tendsto_add_atTop_nat 1))
  have hmom : ∀ t : ℝ, 0 ≤ t → ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      Integrable (fun ab : ℕ × ℕ ↦ Real.exp (t * U n ab)) (π n) ∧
      Integrable (fun ab : ℕ × ℕ ↦ Real.exp (t * V n ab)) (π n) ∧
      ∫ ab : ℕ × ℕ, Real.exp (t * U n ab) ∂(π n) ≤ M ∧
      ∫ ab : ℕ × ℕ, Real.exp (t * V n ab) ∂(π n) ≤ M := by
    intro t ht
    refine ⟨Real.exp (b * p * (Real.exp t - 1)), (Real.exp_pos _).le, fun n ↦ ?_⟩
    have hc : TauCeti.IsCoupling (π n)
        (binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1)))
        (poissonMeasure (Real.toNNReal (b * p))) := (dobrushinProbabilityCoupling _ _).2
    have hint1 : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ)))
        (binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1))) :=
      integrable_binomial _
    have hint2 := integrable_exp_mul_poissonMeasure (Real.toNNReal (b * p)) t
    refine ⟨hc.integrable_comp_fst hint1, hc.integrable_comp_snd hint2, ?_, ?_⟩
    · rw [hc.integral_comp_fst hint1.aestronglyMeasurable]
      exact alohaLocalSlotExpMoment_le hb hp ht n
    · rw [hc.integral_comp_snd hint2.aestronglyMeasurable, integral_exp_mul_poissonMeasure_eq,
        Real.coe_toNNReal _ (mul_nonneg hb hp)]
  let η : ℝ := δ / ((max κ 1 : ℕ) : ℝ)
  have hη : 0 < η := by positivity
  rw [eq_bot_iff, ← limsup_mul_log_prob_sum_gt_eq_bot π D U V (fun _ ↦ measurable_of_countable _)
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _)
    (fun _ ab ↦ (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]))
    hne_tendsto hmom hη]
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (measure_mono fun w hw ↦ ?_)) (EReal.coe_nonneg.mpr (by positivity)))
  simp only [Set.mem_ofPred_eq] at hw ⊢
  have hNpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hcomp : ∀ (f : ℕ → ℝ), (∀ a a', |f a - f a'| ≤ ((max κ 1 : ℕ) : ℝ) * D n (a, a')) →
      |(∑ j : Fin (n + 1), f (w j).1) / (n + 1 : ℝ) -
        (∑ j : Fin (n + 1), f (w j).2) / (n + 1 : ℝ)| ≤
        ((max κ 1 : ℕ) : ℝ) * ((∑ j : Fin (n + 1), D n (w j)) / (n + 1 : ℝ)) := fun f hf ↦ by
    rw [← sub_div, abs_div, abs_of_pos hNpos, ← Finset.sum_sub_distrib,
      mul_div_assoc', div_le_div_iff_of_pos_right hNpos, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hf _ _)
  have hdist : dist (alohaLocalIBCoupledLeft κ n w) (alohaLocalIBCoupledRight κ n w) ≤
      ((max κ 1 : ℕ) : ℝ) * ((∑ j : Fin (n + 1), D n (w j)) / (n + 1 : ℝ)) := by
    have h1 : ∀ a a' : ℕ, |(alohaIBSlotFeature κ a).1 - (alohaIBSlotFeature κ a').1| ≤
        ((max κ 1 : ℕ) : ℝ) * D n (a, a') := by
      intro a a'
      rw [alohaIBSlotFeature_fst, alohaIBSlotFeature_fst]
      exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast le_max_right κ 1)
    have h2 : ∀ a a' : ℕ, |(alohaIBSlotFeature κ a).2.1 - (alohaIBSlotFeature κ a').2.1| ≤
        ((max κ 1 : ℕ) : ℝ) * D n (a, a') := by
      intro a a'
      have hd := dist_alohaIBSlotFeature_le κ a a'
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hd
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans hd
    have h3 : ∀ a a' : ℕ, |(alohaIBSlotFeature κ a).2.2 - (alohaIBSlotFeature κ a').2.2| ≤
        ((max κ 1 : ℕ) : ℝ) * D n (a, a') := by
      intro a a'
      have hd := dist_alohaIBSlotFeature_le κ a a'
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hd
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans hd
    have hc1 := hcomp (fun a ↦ (alohaIBSlotFeature κ a).1) h1
    have hc2 := hcomp (fun a ↦ (alohaIBSlotFeature κ a).2.1) h2
    have hc3 := hcomp (fun a ↦ (alohaIBSlotFeature κ a).2.2) h3
    rw [alohaLocalIBCoupledLeft_def, alohaLocalIBCoupledRight_def, Prod.dist_eq, Prod.dist_eq,
      Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le hc1 (max_le hc2 hc3)
  have hlt : δ < ((max κ 1 : ℕ) : ℝ) * ((∑ j, D n (w j)) / (n + 1 : ℝ)) := hw.trans_le hdist
  have hmax_pos : (0 : ℝ) < ((max κ 1 : ℕ) : ℝ) := by positivity
  dsimp [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ hmax_pos]
  rw [mul_div_assoc', lt_div_iff₀ hNpos] at hlt; linarith

/-! #### 2b. Coupling and exponential equivalence for `(L, MC)` -/

local instance instIsProbabilityMeasureMultinomialUniform (κ a : ℕ) :
    IsProbabilityMeasure (multinomialMeasure a (alohaUniformSimplex κ)) :=
  isProbabilityMeasure_multinomialMeasure a (alohaUniformSimplex κ)

local instance instIsProbabilityMeasureMapCountable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → β) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply (measurable_of_countable f) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

local instance instIsProbabilityMeasureBindCountable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable α] [MeasurableSingletonClass α] (μ : Measure α)
    [IsProbabilityMeasure μ] (K : α → Measure β) [∀ a, IsProbabilityMeasure (K a)] :
    IsProbabilityMeasure (μ.bind K) :=
  MeasureTheory.isProbabilityMeasure_bind (measurable_of_countable K).aemeasurable
    (Eventually.of_forall fun _ ↦ inferInstance)

private def alohaMCSlotKernel (κ a : ℕ) : Measure (AlohaMCSupport κ) :=
  (multinomialMeasure a (alohaUniformSimplex κ)).map
    (fun z : Fin (max κ 1) → ℕ ↦
      alohaMCChannelSummary (fun c : Fin κ ↦ z (Fin.castLE (Nat.le_max_left κ 1) c)))

private theorem alohaMCSlotKernel_def (κ : ℕ) :
    alohaMCSlotKernel κ = fun a ↦ (multinomialMeasure a (alohaUniformSimplex κ)).map
      (fun z : Fin (max κ 1) → ℕ ↦
        alohaMCChannelSummary (fun c : Fin κ ↦ z (Fin.castLE (Nat.le_max_left κ 1) c))) := (rfl)

private instance instIsProbabilityMeasureAlohaMCSlotKernel (κ a : ℕ) :
    IsProbabilityMeasure (alohaMCSlotKernel κ a) := by
  rw [alohaMCSlotKernel_def]; infer_instance

/-- Dobrushin maximal coupling across `n + 1` slots for `(L, MC)` vs `alohaMCRefMeasure b p κ`. -/
def alohaLocalMCCoupling (b p : ℝ) (κ n : ℕ) :
    Measure (Fin (n + 1) → AlohaMCSupport κ × AlohaMCSupport κ) :=
  Measure.pi fun _ : Fin (n + 1) ↦
    ((dobrushinProbabilityCoupling
      ((binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1))).bind
          (alohaMCSlotKernel κ)).toProbabilityMeasure
      (alohaMCRefMeasure b p κ).toProbabilityMeasure).1 :
      Measure (AlohaMCSupport κ × AlohaMCSupport κ))

private theorem alohaLocalMCCoupling_eq_kernel {b p : ℝ} {κ n : ℕ} :
    alohaLocalMCCoupling b p κ n = Measure.pi fun _ : Fin (n + 1) ↦
      ((dobrushinProbabilityCoupling
        ((binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1))).bind
            (alohaMCSlotKernel κ)).toProbabilityMeasure
        (alohaMCRefMeasure b p κ).toProbabilityMeasure).1 :
        Measure (AlohaMCSupport κ × AlohaMCSupport κ)) := (rfl)

theorem alohaLocalMCCoupling_def {b p : ℝ} {κ n : ℕ} :
    alohaLocalMCCoupling b p κ n = Measure.pi fun _ : Fin (n + 1) ↦
      ((dobrushinProbabilityCoupling
        ((binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1))).bind
            fun a ↦ (multinomialMeasure a (alohaUniformSimplex κ)).map
              (fun z : Fin (max κ 1) → ℕ ↦
                alohaMCChannelSummary
                  (fun c : Fin κ ↦ z (Fin.castLE (Nat.le_max_left κ 1) c)))).toProbabilityMeasure
        (alohaMCRefMeasure b p κ).toProbabilityMeasure).1 :
        Measure (AlohaMCSupport κ × AlohaMCSupport κ)) := (rfl)

/-- `alohaLocalMCCoupling b p κ n` is a probability measure. -/
instance instIsProbabilityMeasureAlohaLocalMCCoupling (b p : ℝ) (κ n : ℕ) :
    IsProbabilityMeasure (alohaLocalMCCoupling b p κ n) := by
  rw [alohaLocalMCCoupling_eq_kernel]; infer_instance

/-- Left empirical `(attempts, successes)` average on the `(L, MC)` coupling space. -/
def alohaLocalMCCoupledLeft (κ n : ℕ)
    (w : Fin (n + 1) → AlohaMCSupport κ × AlohaMCSupport κ) : ℝ × ℝ :=
  ((∑ j : Fin (n + 1), ((w j).1.1.1 : ℝ)) / (n + 1 : ℝ),
   (∑ j : Fin (n + 1), ((w j).1.1.2 : ℝ)) / (n + 1 : ℝ))

theorem alohaLocalMCCoupledLeft_def {κ n : ℕ}
    {w : Fin (n + 1) → AlohaMCSupport κ × AlohaMCSupport κ} :
    alohaLocalMCCoupledLeft κ n w =
      ((∑ j : Fin (n + 1), ((w j).1.1.1 : ℝ)) / (n + 1 : ℝ),
       (∑ j : Fin (n + 1), ((w j).1.1.2 : ℝ)) / (n + 1 : ℝ)) := (rfl)

/-- Right empirical `(attempts, successes)` average on the `(L, MC)` coupling space. -/
def alohaLocalMCCoupledRight (κ n : ℕ)
    (w : Fin (n + 1) → AlohaMCSupport κ × AlohaMCSupport κ) : ℝ × ℝ :=
  ((∑ j : Fin (n + 1), ((w j).2.1.1 : ℝ)) / (n + 1 : ℝ),
   (∑ j : Fin (n + 1), ((w j).2.1.2 : ℝ)) / (n + 1 : ℝ))

theorem alohaLocalMCCoupledRight_def {κ n : ℕ}
    {w : Fin (n + 1) → AlohaMCSupport κ × AlohaMCSupport κ} :
    alohaLocalMCCoupledRight κ n w =
      ((∑ j : Fin (n + 1), ((w j).2.1.1 : ℝ)) / (n + 1 : ℝ),
       (∑ j : Fin (n + 1), ((w j).2.1.2 : ℝ)) / (n + 1 : ℝ)) := (rfl)

/-- Measurability of `alohaLocalMCCoupledLeft κ n`. -/
theorem measurable_alohaLocalMCCoupledLeft (κ n : ℕ) :
    Measurable (alohaLocalMCCoupledLeft κ n) := by
  have hfn : alohaLocalMCCoupledLeft κ n = fun w ↦
      ((∑ j : Fin (n + 1), ((w j).1.1.1 : ℝ)) / (n + 1 : ℝ),
       (∑ j : Fin (n + 1), ((w j).1.1.2 : ℝ)) / (n + 1 : ℝ)) :=
    funext fun _ ↦ alohaLocalMCCoupledLeft_def
  rw [hfn]; fun_prop

/-- Measurability of `alohaLocalMCCoupledRight κ n`. -/
theorem measurable_alohaLocalMCCoupledRight (κ n : ℕ) :
    Measurable (alohaLocalMCCoupledRight κ n) := by
  have hfn : alohaLocalMCCoupledRight κ n = fun w ↦
      ((∑ j : Fin (n + 1), ((w j).2.1.1 : ℝ)) / (n + 1 : ℝ),
       (∑ j : Fin (n + 1), ((w j).2.1.2 : ℝ)) / (n + 1 : ℝ)) :=
    funext fun _ ↦ alohaLocalMCCoupledRight_def
  rw [hfn]; fun_prop

/-- Left marginal of `alohaLocalMCCoupling b p κ n` under `alohaLocalMCCoupledLeft κ n` is
`alohaLocalMCLaw b p κ (n + 1)` whenever `1 ≤ κ`. -/
theorem map_alohaLocalMCCoupledLeft_eq (b p : ℝ) {κ : ℕ} (hκ : 1 ≤ κ) (n : ℕ) :
    (alohaLocalMCCoupling b p κ n).map (alohaLocalMCCoupledLeft κ n) =
      alohaLocalMCLaw b p κ (n + 1) := by
  let ψ : (Fin (n + 1) → AlohaMCSupport κ) → ℝ × ℝ := fun u ↦
    ((∑ j : Fin (n + 1), ((u j).1.1 : ℝ)) / (n + 1 : ℝ),
     (∑ j : Fin (n + 1), ((u j).1.2 : ℝ)) / (n + 1 : ℝ))
  have hψ : Measurable ψ := by fun_prop
  let summ : (Fin (max κ 1) → ℕ) → AlohaMCSupport κ := fun z ↦
    alohaMCChannelSummary (fun c : Fin κ ↦ z (Fin.castLE (Nat.le_max_left κ 1) c))
  let slotVec : AlohaLocalMCConfig b κ (n + 1) → Fin (n + 1) → AlohaMCSupport κ :=
    fun ω j ↦ summ (fun c ↦ alohaLocalMCChannelLoad ω j c)
  have hslot_law : ∀ j : Fin (n + 1),
      HasLaw (fun ω ↦ slotVec ω j)
        ((binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1))).bind
          (alohaMCSlotKernel κ))
        (alohaLocalMCMeasure b p κ (n + 1)) := fun j ↦ by
    rw [alohaMCSlotKernel_def, ← Measure.map_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable]
    exact (HasLaw.mk (measurable_of_countable summ).aemeasurable rfl).comp
      (hasLaw_alohaLocalMCChannelLoad b p κ (n + 1) j)
  let e : Fin κ ≃ Fin (max κ 1) := (Fin.castOrderIso (Nat.max_eq_left hκ)).symm.toEquiv
  have he : ∀ c : Fin κ, Fin.castLE (Nat.le_max_left κ 1) c = e c := fun _ ↦ by ext; rfl
  have h2 : alohaLocalMCScaled (b := b) (κ := κ) (N := n + 1) = ψ ∘ slotVec := by
    funext ω; ext
    · simp only [Function.comp_apply, ψ, alohaLocalMCScaled_fst, alohaLocalMCAttempts_def,
        alohaLocalMCSlotAttempts_eq_sum_channelLoad, slotVec, summ, alohaMCChannelSummary_coe_fst,
        Nat.cast_sum, Nat.cast_add, Nat.cast_one, he, Equiv.sum_comp e]
    · simp only [Function.comp_apply, ψ, alohaLocalMCScaled_snd, alohaLocalMCDelivered_def,
        alohaLocalMCSlotDelivered_eq_card_unique_channel, slotVec, summ,
        alohaMCChannelSummary_coe_snd, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
      congr 1; congr 1; funext j; congr 1
      rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp e]; simp_rw [he]
  rw [show alohaLocalMCCoupledLeft κ n = ψ ∘ fun w j ↦ (w j).1 from rfl,
    ← Measure.map_map hψ (by fun_prop), alohaLocalMCCoupling_eq_kernel,
    map_pi_coord (dobrushinProbabilityCoupling _ _).2.measurePreserving_fst,
    Measure.coe_toProbabilityMeasure, alohaLocalMCLaw_def, h2,
    ← Measure.map_map hψ (measurable_of_finite _),
    (((iIndepFun_alohaLocalMCChannelLoad b p κ (n + 1)).comp
      (fun _ ↦ summ) (fun _ ↦ measurable_of_countable _)).hasLaw_pi hslot_law).map_eq]

/-- Right marginal of `alohaLocalMCCoupling b p κ n` under `alohaLocalMCCoupledRight κ n` is
the pushforward of `alohaMCRefMeasure b p κ^{⊗ (n + 1)}`. -/
theorem map_alohaLocalMCCoupledRight_eq (b p : ℝ) (κ n : ℕ) :
    (alohaLocalMCCoupling b p κ n).map (alohaLocalMCCoupledRight κ n) =
      (Measure.pi fun _ : Fin (n + 1) ↦ alohaMCRefMeasure b p κ).map
        (fun u : Fin (n + 1) → AlohaMCSupport κ ↦
          ((∑ j : Fin (n + 1), ((u j).1.1 : ℝ)) / (n + 1 : ℝ),
           (∑ j : Fin (n + 1), ((u j).1.2 : ℝ)) / (n + 1 : ℝ))) := by
  let ψ : (Fin (n + 1) → AlohaMCSupport κ) → ℝ × ℝ := fun u ↦
    ((∑ j : Fin (n + 1), ((u j).1.1 : ℝ)) / (n + 1 : ℝ),
     (∑ j : Fin (n + 1), ((u j).1.2 : ℝ)) / (n + 1 : ℝ))
  have hψ : Measurable ψ := by fun_prop
  rw [show alohaLocalMCCoupledRight κ n = ψ ∘ fun w j ↦ (w j).2 from rfl,
    ← Measure.map_map hψ (by fun_prop), alohaLocalMCCoupling_eq_kernel,
    map_pi_coord (dobrushinProbabilityCoupling _ _).2.measurePreserving_snd,
    Measure.coe_toProbabilityMeasure]

private lemma tvDist_bind_le_tvDist {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (K : α → Measure β) [∀ a, IsProbabilityMeasure (K a)]
    (hKm : Measurable K) :
    tvDist (μ.bind K) (ν.bind K) ≤ tvDist μ ν := by
  rw [← ENNReal.ofReal_le_ofReal_iff tvDist_nonneg, ofReal_tvDist, ofReal_tvDist,
    etvDist_eq_two_mul_iSup_sub (by simp : μ univ = ν univ),
    etvDist_le_two_mul_iff (by simp : (μ.bind K) univ = (ν.bind K) univ)]
  intro A hA
  rw [Measure.bind_apply hA hKm.aemeasurable, Measure.bind_apply hA hKm.aemeasurable,
    lintegral_countable', lintegral_countable']
  calc
    ∑' a : α, K a A * μ {a}
      ≤ ∑' a : α, (K a A * ν {a} + (μ {a} - ν {a})) := by
        refine tsum_le_tsum fun a ↦ ?_
        calc
          K a A * μ {a} ≤ K a A * (ν {a} + (μ {a} - ν {a})) :=
            mul_le_mul_of_nonneg_left le_add_tsub (by simp)
          _ = K a A * ν {a} + K a A * (μ {a} - ν {a}) := mul_add _ _ _
          _ ≤ K a A * ν {a} + 1 * (μ {a} - ν {a}) := by
            gcongr; exact prob_le_one
          _ = K a A * ν {a} + (μ {a} - ν {a}) := by rw [one_mul]
    _ = (∑' a : α, K a A * ν {a}) + ∑' a : α, (μ {a} - ν {a}) := tsum_add
    _ ≤ (∑' a : α, K a A * ν {a}) + ⨆ (S : Set α) (_ : MeasurableSet S), μ S - ν S := by
        refine add_le_add_right ?_ _; rw [tsum_eq_iSup_sum]
        refine iSup_le fun s ↦ ?_; classical
        let s₁ := s.filter fun a ↦ ν {a} ≤ μ {a}
        have hsum_s : (∑ a ∈ s, (μ {a} - ν {a})) = ∑ a ∈ s₁, (μ {a} - ν {a}) := by
          rw [← Finset.sum_filter_add_sum_filter_not s (fun a ↦ ν {a} ≤ μ {a}),
            Finset.sum_eq_zero fun a ha ↦
              tsub_eq_zero_of_le (not_le.mp (Finset.mem_filter.mp ha).2).le, add_zero]
        have hsum_s₁ : (∑ a ∈ s₁, (μ {a} - ν {a})) = μ (s₁ : Set α) - ν (s₁ : Set α) := by
          rw [← sum_measure_singleton (μ := μ) (s := s₁),
            ← sum_measure_singleton (μ := ν) (s := s₁)]
          refine ENNReal.eq_sub_of_add_eq
            (by rw [sum_measure_singleton]; exact measure_ne_top ν _) ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a ha ↦ tsub_add_cancel_of_le (Finset.mem_filter.mp ha).2
        rw [hsum_s, hsum_s₁]
        exact le_iSup₂ (f := fun (S : Set α) (_ : MeasurableSet S) ↦ μ S - ν S)
          (s₁ : Set α) (Finset.measurableSet s₁)

private lemma alohaMCRefMeasure_eq_bind_slotKernel {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    alohaMCRefMeasure b p κ =
      (poissonMeasure (Real.toNNReal (b * p))).bind (alohaMCSlotKernel κ) := by
  let summ : (Fin (max κ 1) → ℕ) → AlohaMCSupport κ := fun z ↦
    alohaMCChannelSummary (fun c : Fin κ ↦ z (Fin.castLE (Nat.le_max_left κ 1) c))
  have hbind : (poissonMeasure (Real.toNNReal (b * p))).bind (alohaMCSlotKernel κ) =
      ((poissonMeasure (Real.toNNReal (b * p))).bind
        (fun a ↦ multinomialMeasure a (alohaUniformSimplex κ))).map summ := by
    rw [Measure.map_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable]
    rfl
  rw [hbind, alohaMCRefMeasure_def, TauCeti.Probability.bind_poissonMeasure_multinomialMeasure]
  let e : Fin κ ≃ Fin (max κ 1) := (Fin.castOrderIso (Nat.max_eq_left hκ)).symm.toEquiv
  have he : ∀ c : Fin κ, Fin.castLE (Nat.le_max_left κ 1) c = e c := fun _ ↦ by ext; rfl
  have hweights : ∀ c : Fin κ,
      Real.toNNReal (b * p) * (alohaUniformSimplex κ).weights (e c) =
        Real.toNNReal (b * p / (κ : ℝ)) := fun c ↦ by
    ext
    rw [NNReal.coe_mul, alohaUniformSimplex_weights_apply, NNReal.coe_inv, NNReal.coe_natCast,
      Nat.max_eq_left hκ, Real.coe_toNNReal _ (mul_nonneg hb hp),
      Real.coe_toNNReal _ (div_nonneg (mul_nonneg hb hp) (Nat.cast_nonneg κ)), div_eq_mul_inv]
  let μ_big := Measure.pi fun c' : Fin (max κ 1) ↦
    poissonMeasure (Real.toNNReal (b * p) * (alohaUniformSimplex κ).weights c')
  have hmp : ∀ c : Fin κ,
      MeasurePreserving (fun z : Fin (max κ 1) → ℕ ↦ z (e c)) μ_big
        (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) := fun c ↦ by
    rw [← hweights c]; exact measurePreserving_eval _ (e c)
  have hpi_eq : μ_big.map (fun (z : Fin (max κ 1) → ℕ) (c : Fin κ) ↦ z (e c)) =
      Measure.pi fun _ : Fin κ ↦ poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))) :=
    (((iIndepFun_pi fun _ ↦ aemeasurable_id).precomp e.injective).hasLaw_pi
      fun c ↦ (hmp c).hasLaw).map_eq
  rw [← hpi_eq, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1

private lemma map_alohaMCSlotKernel_fst {κ : ℕ} (hκ : 1 ≤ κ) (a : ℕ) :
    (alohaMCSlotKernel κ a).map (fun x : AlohaMCSupport κ ↦ x.1.1) = Measure.dirac a := by
  have _ : IsProbabilityMeasure (multinomialMeasure a (alohaUniformSimplex κ)) :=
    isProbabilityMeasure_multinomialMeasure a (alohaUniformSimplex κ)
  rw [alohaMCSlotKernel_def,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  let e : Fin κ ≃ Fin (max κ 1) := (Fin.castOrderIso (Nat.max_eq_left hκ)).symm.toEquiv
  have he : ∀ c : Fin κ, Fin.castLE (Nat.le_max_left κ 1) c = e c := fun _ ↦ by ext; rfl
  have hfn : ((fun x : AlohaMCSupport κ ↦ x.1.1) ∘ fun z : Fin (max κ 1) → ℕ ↦
      alohaMCChannelSummary (fun c : Fin κ ↦ z (Fin.castLE (Nat.le_max_left κ 1) c))) =
      fun z : Fin (max κ 1) → ℕ ↦ ∑ c' : Fin (max κ 1), z c' := by
    funext z; simp only [Function.comp_apply, alohaMCChannelSummary_coe_fst, he, Equiv.sum_comp e]
  rw [hfn]
  refine Measure.ext_of_singleton fun m ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton m),
    Measure.dirac_apply' _ (measurableSet_singleton m)]
  by_cases hma : m = a
  · subst hma; simp only [Set.indicator_of_mem (mem_singleton m)]
    exact multinomialMeasure_sum_eq m (alohaUniformSimplex κ)
  · rw [Set.indicator_of_notMem (by simp [Ne.symm hma])]
    have hdisj : Disjoint ((fun z : Fin (max κ 1) → ℕ ↦ ∑ c', z c') ⁻¹' {m})
        {z : Fin (max κ 1) → ℕ | ∑ c', z c' = a} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hma (h1.symm.trans h2)
    have hle1 : multinomialMeasure a (alohaUniformSimplex κ)
        ((fun z ↦ ∑ c', z c') ⁻¹' {m}) +
        multinomialMeasure a (alohaUniformSimplex κ) {z | ∑ c', z c' = a} ≤ 1 := by
      rw [← measure_union hdisj .of_discrete]; exact prob_le_one
    rw [multinomialMeasure_sum_eq] at hle1
    exact nonpos_iff_eq_zero.mp
      ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp (by simpa using hle1))

/-- Exponential equivalence of `alohaLocalMCLaw b p κ` and the empirical averages of i.i.d.
`alohaMCRefMeasure b p κ` pairs at speed `(n + 1)⁻¹` for `1 ≤ κ`. -/
theorem areExponentiallyEquivalent_alohaLocalMC_refMeasure {b p : ℝ} (hb : 0 ≤ b)
    (hp : 0 ≤ p) {κ : ℕ} (hκ : 1 ≤ κ) :
    AreExponentiallyEquivalent atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (alohaLocalMCCoupling b p κ) (alohaLocalMCCoupledLeft κ)
      (alohaLocalMCCoupledRight κ) := by
  rw [areExponentiallyEquivalent_def]
  intro δ hδ
  let μ_slot : ℕ → Measure (AlohaMCSupport κ) := fun n ↦
    (binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1))).bind
      (alohaMCSlotKernel κ)
  let π : ℕ → Measure (AlohaMCSupport κ × AlohaMCSupport κ) := fun n ↦
    ((dobrushinProbabilityCoupling (μ_slot n).toProbabilityMeasure
      (alohaMCRefMeasure b p κ).toProbabilityMeasure).1 :
      Measure (AlohaMCSupport κ × AlohaMCSupport κ))
  let D : ℕ → AlohaMCSupport κ × AlohaMCSupport κ → ℝ := fun _ xy ↦
    |(xy.1.1.1 : ℝ) - (xy.2.1.1 : ℝ)| + |(xy.1.1.2 : ℝ) - (xy.2.1.2 : ℝ)|
  let U : ℕ → AlohaMCSupport κ × AlohaMCSupport κ → ℝ := fun _ xy ↦ 2 * (xy.1.1.1 : ℝ)
  let V : ℕ → AlohaMCSupport κ × AlohaMCSupport κ → ℝ := fun _ xy ↦ 2 * (xy.2.1.1 : ℝ)
  have hne_tendsto : Tendsto (fun n ↦ (π n).real {xy | D n xy ≠ 0}) atTop (𝓝 0) := by
    have hle : ∀ n : ℕ, (π n).real {xy | D n xy ≠ 0} ≤
        (1 / 2 : ℝ) *
          tvDist (binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1)))
            (poissonMeasure (Real.toNNReal (b * p))) := fun n ↦ by
      have hsub : {xy : AlohaMCSupport κ × AlohaMCSupport κ | D n xy ≠ 0} ⊆
          (diagonal (AlohaMCSupport κ))ᶜ := by
        intro ⟨x, y⟩ hmem
        simp only [Set.mem_ofPred_eq, mem_compl_iff, mem_diagonal_iff, D] at hmem ⊢
        rintro rfl; simp at hmem
      have h1 : (π n).real {xy | D n xy ≠ 0} ≤
          (dobrushinCoupling (μ_slot n) (alohaMCRefMeasure b p κ)).real
            (diagonal (AlohaMCSupport κ))ᶜ := by
        dsimp [π]
        rw [coe_dobrushinProbabilityCoupling, Measure.coe_toProbabilityMeasure,
          Measure.coe_toProbabilityMeasure]
        exact measureReal_mono hsub
      have h2 := two_mul_dobrushinCoupling_real_compl_diagonal
        (μ := μ_slot n) (ν := alohaMCRefMeasure b p κ) (by simp)
      have h3 : tvDist (μ_slot n) (alohaMCRefMeasure b p κ) ≤
          tvDist (binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1)))
            (poissonMeasure (Real.toNNReal (b * p))) := by
        rw [alohaMCRefMeasure_eq_bind_slotKernel hb hp hκ]
        exact tvDist_bind_le_tvDist _ _ (alohaMCSlotKernel κ) (measurable_of_countable _)
      linarith
    have hlim0 : Tendsto (fun n ↦ (1 / 2 : ℝ) *
        tvDist (binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1)))
          (poissonMeasure (Real.toNNReal (b * p)))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        ((tendsto_tvDist_binomial_alohaLocalSlotProb_poissonMeasure hb hp).comp
          (tendsto_add_atTop_nat 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall hle)
  have hbind_fst : ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν],
      (ν.bind (alohaMCSlotKernel κ)).map (fun x : AlohaMCSupport κ ↦ x.1.1) = ν := fun ν _ ↦ by
    rw [Measure.map_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable]
    simp_rw [map_alohaMCSlotKernel_fst hκ]
    exact (Measure.bind_dirac_eq_map _ (measurable_of_countable _)).trans Measure.map_id
  have hmom : ∀ t : ℝ, 0 ≤ t → ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      Integrable (fun xy : AlohaMCSupport κ × AlohaMCSupport κ ↦ Real.exp (t * U n xy)) (π n) ∧
      Integrable (fun xy : AlohaMCSupport κ × AlohaMCSupport κ ↦ Real.exp (t * V n xy)) (π n) ∧
      ∫ xy : AlohaMCSupport κ × AlohaMCSupport κ, Real.exp (t * U n xy) ∂(π n) ≤ M ∧
      ∫ xy : AlohaMCSupport κ × AlohaMCSupport κ, Real.exp (t * V n xy) ∂(π n) ≤ M := by
    intro t ht
    refine ⟨Real.exp (b * p * (Real.exp (2 * t) - 1)), (Real.exp_pos _).le, fun n ↦ ?_⟩
    have hc : TauCeti.IsCoupling (π n) (μ_slot n) (alohaMCRefMeasure b p κ) :=
      (dobrushinProbabilityCoupling _ _).2
    have hint1 : Integrable (fun k : ℕ ↦ Real.exp (2 * t * (k : ℝ)))
        (binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1))) :=
      integrable_binomial _
    have hint2 := integrable_exp_mul_poissonMeasure (Real.toNNReal (b * p)) (2 * t)
    have hmap1 : (π n).map (fun xy : AlohaMCSupport κ × AlohaMCSupport κ ↦ xy.1.1.1) =
        binomial (alohaParticipants b (n + 1)) (alohaLocalSlotProb p (n + 1)) := by
      rw [show (fun xy : AlohaMCSupport κ × AlohaMCSupport κ ↦ xy.1.1.1) =
          (fun x : AlohaMCSupport κ ↦ x.1.1) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_of_countable _) measurable_fst,
        hc.measurePreserving_fst.map_eq, hbind_fst]
    have hmap2 : (π n).map (fun xy : AlohaMCSupport κ × AlohaMCSupport κ ↦ xy.2.1.1) =
        poissonMeasure (Real.toNNReal (b * p)) := by
      rw [show (fun xy : AlohaMCSupport κ × AlohaMCSupport κ ↦ xy.2.1.1) =
          (fun x : AlohaMCSupport κ ↦ x.1.1) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_of_countable _) measurable_snd,
        hc.measurePreserving_snd.map_eq, alohaMCRefMeasure_eq_bind_slotKernel hb hp hκ, hbind_fst]
    have hint1' : Integrable (fun k : ℕ ↦ Real.exp (2 * t * (k : ℝ)))
        ((π n).map (fun xy : AlohaMCSupport κ × AlohaMCSupport κ ↦ xy.1.1.1)) := hmap1.symm ▸ hint1
    have hint2' : Integrable (fun k : ℕ ↦ Real.exp (2 * t * (k : ℝ)))
        ((π n).map (fun xy : AlohaMCSupport κ × AlohaMCSupport κ ↦ xy.2.1.1)) := hmap2.symm ▸ hint2
    have hUeq : (fun xy : AlohaMCSupport κ × AlohaMCSupport κ ↦ Real.exp (t * U n xy)) =
        (fun k : ℕ ↦ Real.exp (2 * t * (k : ℝ))) ∘
          fun xy : AlohaMCSupport κ × AlohaMCSupport κ ↦ xy.1.1.1 := by
      funext xy; dsimp [U]; ring_nf
    have hVeq : (fun xy : AlohaMCSupport κ × AlohaMCSupport κ ↦ Real.exp (t * V n xy)) =
        (fun k : ℕ ↦ Real.exp (2 * t * (k : ℝ))) ∘
          fun xy : AlohaMCSupport κ × AlohaMCSupport κ ↦ xy.2.1.1 := by
      funext xy; dsimp [V]; ring_nf
    refine ⟨hUeq ▸ (integrable_map_measure hint1'.aestronglyMeasurable
        (measurable_of_countable _).aemeasurable).mp hint1',
      hVeq ▸ (integrable_map_measure hint2'.aestronglyMeasurable
        (measurable_of_countable _).aemeasurable).mp hint2', ?_, ?_⟩
    · rw [hUeq]; dsimp only [Function.comp_def]
      rw [← integral_map (measurable_of_countable _).aemeasurable hint1'.aestronglyMeasurable,
        hmap1]
      exact alohaLocalSlotExpMoment_le hb hp (by positivity) n
    · rw [hVeq]; dsimp only [Function.comp_def]
      rw [← integral_map (measurable_of_countable _).aemeasurable hint2'.aestronglyMeasurable,
        hmap2, integral_exp_mul_poissonMeasure_eq, Real.coe_toNNReal _ (mul_nonneg hb hp)]
  have hDUV : ∀ n xy, D n xy ≤ U n xy + V n xy := fun _ xy ↦ by
    dsimp [D, U, V]
    have h1 : |(xy.1.1.1 : ℝ) - (xy.2.1.1 : ℝ)| ≤ (xy.1.1.1 : ℝ) + (xy.2.1.1 : ℝ) :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)])
    have h2 : |(xy.1.1.2 : ℝ) - (xy.2.1.2 : ℝ)| ≤ (xy.1.1.1 : ℝ) + (xy.2.1.1 : ℝ) := by
      have hs1 : (xy.1.1.2 : ℝ) ≤ (xy.1.1.1 : ℝ) :=
        Nat.cast_le.mpr (mem_alohaMCSupport_iff.mp xy.1.2).1
      have hs2 : (xy.2.1.2 : ℝ) ≤ (xy.2.1.1 : ℝ) :=
        Nat.cast_le.mpr (mem_alohaMCSupport_iff.mp xy.2.2).1
      rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (xy.1.1.2 : ℝ) by positivity,
        show (0 : ℝ) ≤ (xy.2.1.2 : ℝ) by positivity]
    linarith
  rw [eq_bot_iff, ← limsup_mul_log_prob_sum_gt_eq_bot π D U V (fun _ ↦ measurable_of_countable _)
    (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun _ _ ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _))
    (fun _ _ ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _))
    hDUV hne_tendsto hmom hδ]
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
    (ENNReal.log_monotone (measure_mono fun w hw ↦ ?_)) (EReal.coe_nonneg.mpr (by positivity)))
  simp only [Set.mem_ofPred_eq] at hw ⊢
  have hNpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hdist : dist (alohaLocalMCCoupledLeft κ n w) (alohaLocalMCCoupledRight κ n w) ≤
      (∑ j : Fin (n + 1), D n (w j)) / (n + 1 : ℝ) := by
    rw [alohaLocalMCCoupledLeft_def, alohaLocalMCCoupledRight_def, Prod.dist_eq,
      Real.dist_eq, Real.dist_eq]
    refine max_le ?_ ?_
    · rw [← sub_div, abs_div, abs_of_pos hNpos, ← Finset.sum_sub_distrib,
        div_le_div_iff_of_pos_right hNpos]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
        le_add_of_nonneg_right (abs_nonneg _))
    · rw [← sub_div, abs_div, abs_of_pos hNpos, ← Finset.sum_sub_distrib,
        div_le_div_iff_of_pos_right hNpos]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
        le_add_of_nonneg_left (abs_nonneg _))
  have hlt : δ < (∑ j : Fin (n + 1), D n (w j)) / (n + 1 : ℝ) := hw.trans_le hdist
  rwa [lt_div_iff₀ hNpos] at hlt

end ExponentialEquivalence

end Papers.arxiv_2301_08180
