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

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Categorical.Basic

import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Slotted Multi-Channel ALOHA Models, Rate Functions, and Throughput Quantities

Microscopic probability spaces, empirical observables, finite-`N` marginal and joint count laws,
variational relative-entropy rate functions, and limiting throughput quantities for the four
slotted ALOHA protocols `(D, E)` with `D ∈ {L, G}` and `E ∈ {IB, MC}` from Wolfgang König and
Charles Kwofie, *The throughput in multi-channel (slotted) ALOHA: large deviations and analysis
of bad events* (`arXiv:2301.08180v1`, `main.tex`).

## Main declarations

- **Parameters & sampling**: `alohaParticipants`, `tendsto_alohaParticipants_div`,
  `alohaLocalSlotProb`, `alohaGlobalProb`, `alohaUniformSimplex`, `alohaUniformProdSimplex`,
  `alohaUniformFinMeasure`, `alohaBoolBernoulli`,
  `hasLaw_card_filter_true_of_iIndepFun_alohaBoolBernoulli`,
  `hasLaw_card_filter_true_pi_alohaBoolBernoulli`.
- **Protocols `(L, IB)`, `(G, IB)`, `(L, MC)`, `(G, MC)`**: configuration spaces
  `AlohaLocalIBConfig`, `AlohaGlobalIBConfig`, `AlohaLocalMCConfig`, `AlohaGlobalMCConfig`;
  measures `alohaLocalIBMeasure`, `alohaGlobalIBMeasure`, `alohaLocalMCMeasure`,
  `alohaGlobalMCMeasure`; scaled laws `alohaLocalIBLaw`, `alohaGlobalIBLaw`, `alohaLocalMCLaw`,
  `alohaGlobalMCLaw`; unique-channel bridges `alohaLocalMCSlotDelivered_eq_card_unique_channel`,
  `alohaGlobalMCDelivered_eq_card_unique_channel`; and finite-`N` binomial / multinomial laws.
- **Rate functions & throughput**: `alohaIBSlotFeature`, `HasAlohaIBMoments`, `alohaRateLIB`,
  `alohaGlobalExcess`, `alohaAttemptRateLocal`, `alohaAttemptRateGlobal`, `alohaRateGIB`,
  `AlohaMCSupport`, `alohaMCChannelSummary`, `alohaMCRefMeasure`, `HasAlohaMCMoments`,
  `alohaRateLMC`, `HasAlohaSingleChannelMoments`, `alohaRateGMC`, `alohaAttemptRate`,
  `alohaThroughputIB`, `alohaSlotSuccessRateIB`, `alohaThroughputMC`,
  `alohaThroughputIB_eq_mul_sum_range`, `alohaThroughputIB_eq_integral_poisson`,
  `alohaSlotSuccessRateIB_eq_poisson_Iic`.

## Source correspondence

- `main.tex`, §1.2–1.3 & §2.1–2.2, §2.4–2.5: microscopic configurations, laws `ℙ^{(N)}_{D,E}`,
  observables `(A_N, S_N, R_N)`, and finite-`N` count distributions.
- `main.tex`, §1.4.1:
  rate functions and multi-channel reference measure.
- `main.tex`, §1.4.2: asymptotic attempt, throughput, and slot-success rates.

## Formalization Notes

None. -/

public section
noncomputable section
open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory unitInterval
namespace Papers.arxiv_2301_08180

/-! ### 1. System parameters, clamped probabilities, and discrete sampling primitives -/

/-- Number of active network participants `⌊b N⌋₊` at slot count `N` and arrival rate `b`. -/
def alohaParticipants (b : ℝ) (N : ℕ) : ℕ := ⌊b * (N : ℝ)⌋₊
@[grind =] theorem alohaParticipants_def {b : ℝ} {N : ℕ} :
    alohaParticipants b N = ⌊b * (N : ℝ)⌋₊ := (rfl)
@[simp, grind =] theorem alohaParticipants_zero {b : ℝ} : alohaParticipants b 0 = 0 := by
  simp [alohaParticipants_def]
@[simp, grind =] theorem alohaParticipants_zero_left {N : ℕ} : alohaParticipants 0 N = 0 := by
  simp [alohaParticipants_def]
@[simp, grind =] theorem alohaParticipants_natCast (m N : ℕ) :
    alohaParticipants (m : ℝ) N = m * N := by
  rw [alohaParticipants_def, ← Nat.cast_mul, Nat.floor_natCast]
/-- For `0 ≤ b`, `alohaParticipants b N` does not exceed `b * N`. -/
theorem alohaParticipants_le_mul {b : ℝ} (hb : 0 ≤ b) (N : ℕ) :
    (alohaParticipants b N : ℝ) ≤ b * (N : ℝ) := Nat.floor_le (mul_nonneg hb (Nat.cast_nonneg N))
/-- Strict lower bound `b * N - 1 < alohaParticipants b N` from floor rounding. -/
theorem sub_one_lt_alohaParticipants (b : ℝ) (N : ℕ) :
    b * (N : ℝ) - 1 < (alohaParticipants b N : ℝ) := by
  rw [alohaParticipants_def]; linarith [Nat.lt_floor_add_one (b * (N : ℝ))]
/-- For `0 ≤ b`, the scaled participant count `alohaParticipants b N / N` converges to `b`. -/
theorem tendsto_alohaParticipants_div {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun N : ℕ ↦ (alohaParticipants b N : ℝ) / (N : ℝ)) atTop (𝓝 b) := by
  have hlow : Tendsto (fun N : ℕ ↦ b - 1 / (N : ℝ)) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [show b - 1 / (N : ℝ) = (b * (N : ℝ) - 1) / (N : ℝ) by
      have : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'; field_simp]
    exact div_le_div_of_nonneg_right (sub_one_lt_alohaParticipants b N).le (Nat.cast_nonneg N)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (alohaParticipants_le_mul hb N)

/-- Per-slot transmission probability `min (max (p / N) 0) 1 ∈ [0, 1]` under rule `(L)`. -/
def alohaLocalSlotProb (p : ℝ) (N : ℕ) : unitInterval :=
  ⟨min (max (p / (N : ℝ)) 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
theorem alohaLocalSlotProb_def {p : ℝ} {N : ℕ} : alohaLocalSlotProb p N =
    ⟨min (max (p / (N : ℝ)) 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ :=
  (rfl)
theorem coe_alohaLocalSlotProb {p : ℝ} {N : ℕ} :
    (alohaLocalSlotProb p N : ℝ) = min (max (p / (N : ℝ)) 0) 1 := (rfl)
@[simp, grind =] theorem coe_alohaLocalSlotProb_of_mem {p : ℝ} {N : ℕ}
    (hp₀ : 0 ≤ p) (hpN : p ≤ (N : ℝ)) : (alohaLocalSlotProb p N : ℝ) = p / (N : ℝ) := by
  rw [coe_alohaLocalSlotProb, max_eq_left (div_nonneg hp₀ (Nat.cast_nonneg N)), min_eq_left]
  rcases Nat.eq_zero_or_pos N with rfl | hN <;> [simp; exact (div_le_one (by positivity)).mpr hpN]
@[simp, grind =] theorem alohaLocalSlotProb_zero_left {N : ℕ} : alohaLocalSlotProb 0 N = 0 := by
  ext; change min (max ((0 : ℝ) / (N : ℝ)) 0) 1 = 0; simp
@[simp, grind =] theorem alohaLocalSlotProb_zero_right {p : ℝ} : alohaLocalSlotProb p 0 = 0 := by
  ext; change min (max (p / ((0 : ℕ) : ℝ)) 0) 1 = 0; simp

/-- Global emission probability `min (max p 0) 1 ∈ [0, 1]` under rule `(G)`. -/
def alohaGlobalProb (p : ℝ) : unitInterval :=
  ⟨min (max p 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
theorem alohaGlobalProb_def {p : ℝ} : alohaGlobalProb p =
    ⟨min (max p 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ := (rfl)
theorem coe_alohaGlobalProb {p : ℝ} : (alohaGlobalProb p : ℝ) = min (max p 0) 1 := (rfl)
@[simp, grind =] theorem coe_alohaGlobalProb_of_mem {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (alohaGlobalProb p : ℝ) = p := by rw [coe_alohaGlobalProb, max_eq_left hp₀, min_eq_left hp₁]
@[simp, grind =] theorem alohaGlobalProb_zero : alohaGlobalProb 0 = 0 := by
  ext; change min (max (0 : ℝ) 0) 1 = 0; simp
@[simp, grind =] theorem alohaGlobalProb_one : alohaGlobalProb 1 = 1 := by
  ext; change min (max (1 : ℝ) 0) 1 = 1; simp

/-- Uniform probability vector on `Fin (max m 1)` with equal weights `(max m 1)⁻¹`. -/
def alohaUniformSimplex (m : ℕ) : Convexity.StdSimplex ℝ≥0 (Fin (max m 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ ((max m 1 : ℕ) : ℝ≥0)⁻¹
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; simp only [Finsupp.coe_equivFunOnFinite_symm,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_max,
      Nat.cast_one]; exact mul_inv_cancel₀ (by positivity)
theorem alohaUniformSimplex_def {m : ℕ} : (alohaUniformSimplex m).weights =
    Finsupp.equivFunOnFinite.symm fun _ ↦ ((max m 1 : ℕ) : ℝ≥0)⁻¹ := (rfl)
@[simp, grind =] theorem alohaUniformSimplex_weights_apply {m : ℕ} (i : Fin (max m 1)) :
    (alohaUniformSimplex m).weights i = ((max m 1 : ℕ) : ℝ≥0)⁻¹ := (rfl)

/-- Uniform probability vector on `Fin (max N 1) × Fin (max κ 1)`. -/
def alohaUniformProdSimplex (N κ : ℕ) :
    Convexity.StdSimplex ℝ≥0 (Fin (max N 1) × Fin (max κ 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (((max N 1 * max κ 1 : ℕ) : ℝ≥0))⁻¹
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; simp only [Finsupp.coe_equivFunOnFinite_symm,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_max, Nat.cast_one]
    exact mul_inv_cancel₀ (mul_ne_zero (by positivity) (by positivity))
theorem alohaUniformProdSimplex_def {N κ : ℕ} : (alohaUniformProdSimplex N κ).weights =
    Finsupp.equivFunOnFinite.symm fun _ ↦ (((max N 1 * max κ 1 : ℕ) : ℝ≥0))⁻¹ := (rfl)
@[simp, grind =] theorem alohaUniformProdSimplex_weights_apply {N κ : ℕ}
    (jc : Fin (max N 1) × Fin (max κ 1)) :
    (alohaUniformProdSimplex N κ).weights jc = (((max N 1 * max κ 1 : ℕ) : ℝ≥0))⁻¹ := (rfl)

/-- Uniform categorical probability measure on `Fin (max m 1)`. -/
def alohaUniformFinMeasure (m : ℕ) : Measure (Fin (max m 1)) :=
  categoricalMeasure (alohaUniformSimplex m)
theorem alohaUniformFinMeasure_def {m : ℕ} :
    alohaUniformFinMeasure m = categoricalMeasure (alohaUniformSimplex m) := (rfl)
/-- `alohaUniformFinMeasure m` is a probability measure. -/
instance instIsProbabilityMeasureAlohaUniformFinMeasure (m : ℕ) :
    IsProbabilityMeasure (alohaUniformFinMeasure m) := by
  rw [alohaUniformFinMeasure_def]; infer_instance
@[simp, grind =] theorem alohaUniformFinMeasure_singleton (m : ℕ) (i : Fin (max m 1)) :
    alohaUniformFinMeasure m {i} = ((max m 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hm : ((max m 1 : ℕ) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right m 1)).ne'
  rw [alohaUniformFinMeasure_def, categoricalMeasure_singleton, alohaUniformSimplex_weights_apply,
    ENNReal.coe_inv hm, ENNReal.coe_natCast]
@[simp, grind =] theorem alohaUniformFinMeasure_real_singleton (m : ℕ) (i : Fin (max m 1)) :
    (alohaUniformFinMeasure m).real {i} = ((max m 1 : ℕ) : ℝ)⁻¹ := by
  rw [alohaUniformFinMeasure_def, categoricalMeasure_real_singleton,
    alohaUniformSimplex_weights_apply]; norm_cast
/-- Product of uniform categorical measures equals the product-simplex categorical measure. -/
theorem alohaUniformFinMeasure_prod_eq (N κ : ℕ) :
    (alohaUniformFinMeasure N).prod (alohaUniformFinMeasure κ) =
      categoricalMeasure (alohaUniformProdSimplex N κ) := by
  refine Measure.ext_of_singleton fun ⟨j, c⟩ ↦ ?_
  rw [categoricalMeasure_singleton, alohaUniformProdSimplex_weights_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod, alohaUniformFinMeasure_singleton,
    alohaUniformFinMeasure_singleton]
  have hN0 : ((max N 1 : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right N 1)).ne'
  have hm : ((max N 1 * max κ 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right N 1))
      (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right κ 1))).ne'
  rw [ENNReal.coe_inv hm, ENNReal.coe_natCast, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hN0) (Or.inl (ENNReal.natCast_ne_top _))]

/-- Boolean Bernoulli probability measure assigning mass `q` to `true` and `1 - q` to `false`. -/
def alohaBoolBernoulli (q : unitInterval) : Measure Bool := bernoulliMeasure true false q
theorem alohaBoolBernoulli_def {q : unitInterval} :
    alohaBoolBernoulli q = bernoulliMeasure true false q := (rfl)
/-- `alohaBoolBernoulli q` is a probability measure. -/
instance instIsProbabilityMeasureAlohaBoolBernoulli (q : unitInterval) :
    IsProbabilityMeasure (alohaBoolBernoulli q) := by rw [alohaBoolBernoulli_def]; infer_instance
@[simp, grind =] theorem alohaBoolBernoulli_singleton_true (q : unitInterval) :
    alohaBoolBernoulli q {true} = unitInterval.toNNReal q := by simp [alohaBoolBernoulli_def]
@[simp, grind =] theorem alohaBoolBernoulli_singleton_false (q : unitInterval) :
    alohaBoolBernoulli q {false} = unitInterval.toNNReal (σ q) := by simp [alohaBoolBernoulli_def]
@[simp, grind =] theorem alohaBoolBernoulli_real_singleton_true (q : unitInterval) :
    (alohaBoolBernoulli q).real {true} = (q : ℝ) := by simp [alohaBoolBernoulli_def]
@[simp, grind =] theorem alohaBoolBernoulli_real_singleton_false (q : unitInterval) :
    (alohaBoolBernoulli q).real {false} = 1 - (q : ℝ) := by simp [alohaBoolBernoulli_def]
/-- Count of `true` outcomes across `M` independent `alohaBoolBernoulli q` variables is binomial. -/
theorem hasLaw_card_filter_true_of_iIndepFun_alohaBoolBernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {q : unitInterval} {B : Fin M → Ω → Bool}
    (hind : iIndepFun B P) (hB : ∀ i, HasLaw (B i) (alohaBoolBernoulli q) P) :
    HasLaw (fun ω ↦ (Finset.univ.filter fun i : Fin M ↦ B i ω = true).card) (binomial M q) P := by
  let f : Bool → ℕ := fun b ↦ if b then 1 else 0
  have hmap : (alohaBoolBernoulli q).map f = bernoulliMeasure (1 : ℕ) 0 q := by
    simp [alohaBoolBernoulli_def, f]
  have hf : ∀ i, HasLaw (f ∘ B i) (bernoulliMeasure (1 : ℕ) 0 q) P := fun i ↦ by
    rw [← hmap]; exact (HasLaw.mk (measurable_of_countable f).aemeasurable rfl).comp (hB i)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (hind.comp (fun _ ↦ f) (fun _ ↦ measurable_of_countable f)) hf
  rw [Fintype.card_fin] at hsum; convert hsum using 1; funext ω; simp [f]
/-- Under `(alohaBoolBernoulli q)^{⊗ M}`, the count of `true` coordinates has law `binomial M q`. -/
theorem hasLaw_card_filter_true_pi_alohaBoolBernoulli (M : ℕ) (q : unitInterval) :
    HasLaw (fun ω : Fin M → Bool ↦ (Finset.univ.filter fun i : Fin M ↦ ω i = true).card)
      (binomial M q) (Measure.pi fun _ : Fin M ↦ alohaBoolBernoulli q) :=
  hasLaw_card_filter_true_of_iIndepFun_alohaBoolBernoulli
    (iIndepFun_pi fun _ : Fin M ↦ aemeasurable_id)
    fun i ↦ (measurePreserving_eval (fun _ : Fin M ↦ alohaBoolBernoulli q) i).hasLaw

/-! ### 2. Combinatorial and thinned-categorical sampling helpers -/

section Helpers
private lemma sum_card_fiber_eq_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (active : α → Prop) [DecidablePred active] (slot : α → β) :
    (∑ b : β, (Finset.univ.filter fun i : α ↦ active i ∧ slot i = b).card) =
      (Finset.univ.filter active).card := by
  classical rw [← Finset.card_biUnion]
  · congr 1; ext i; simp
  · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)

private lemma sum_card_castLE_fiber {α : Type*} [Fintype α] {N : ℕ} (hN : 1 ≤ N)
    (active : α → Prop) [DecidablePred active] (slot : α → Fin (max N 1)) :
    (∑ j : Fin N, (Finset.univ.filter fun i : α ↦
      active i ∧ slot i = Fin.castLE (Nat.le_max_left N 1) j).card) =
      (Finset.univ.filter active).card := by
  let e : Fin N ≃ Fin (max N 1) := (Fin.castOrderIso (Nat.max_eq_left hN)).symm.toEquiv
  have he : ∀ j : Fin N, Fin.castLE (Nat.le_max_left N 1) j = e j := fun _ ↦ by ext; rfl
  simp_rw [he]
  rw [Equiv.sum_comp e fun j' ↦ (Finset.univ.filter fun i ↦ active i ∧ slot i = j').card]
  exact sum_card_fiber_eq_card active slot

private lemma card_unique_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (active : α → Prop) [DecidablePred active] (chan : α → β) :
    (Finset.univ.filter fun i : α ↦ active i ∧ ∀ i' ≠ i, active i' → chan i' ≠ chan i).card =
      (Finset.univ.filter fun c : β ↦
        (Finset.univ.filter fun i : α ↦ active i ∧ chan i = c).card = 1).card := by
  refine Finset.card_bij (fun i _ ↦ chan i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ hc ↦ ?_)
    fun c hc ↦ ?_
  · obtain ⟨ha, huniq⟩ := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one]
    refine ⟨i, ?_⟩; ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨ha', hc'⟩ ↦ by by_contra hne; exact huniq i' hne ha' hc',
      by rintro rfl; exact ⟨ha, rfl⟩⟩
  · by_contra hne
    exact (Finset.mem_filter.mp hi₁).2.2 i₂ (Ne.symm hne) (Finset.mem_filter.mp hi₂).2.1 hc.symm
  · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hc).2
    obtain ⟨ha, hchan⟩ := (Finset.mem_filter.mp (hi_eq ▸ Finset.mem_singleton_self i)).2
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha, fun i' hne ha' hc' ↦ hne ?_⟩, hchan⟩
    exact Finset.mem_singleton.mp <| hi_eq ▸
      Finset.mem_filter.mpr ⟨Finset.mem_univ i', ha', hc'.trans hchan⟩

private theorem map_oneTrial_thinned_categorical {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (q : unitInterval)
    (s : Convexity.StdSimplex ℝ≥0 ι) : ((alohaBoolBernoulli q).prod (categoricalMeasure s)).map
      (fun bc : Bool × ι ↦ if bc.1 = true then Pi.single bc.2 (1 : ℕ) else 0) =
        (binomial 1 q).bind (fun a ↦ multinomialMeasure a s) := by
  let g : Bool × ι → (ι → ℕ) := fun bc ↦ if bc.1 = true then Pi.single bc.2 1 else 0
  have hg : Measurable g := measurable_of_countable g
  let K : ℕ → Measure (ι → ℕ) := fun a ↦ multinomialMeasure a s
  have hK : Measurable K := measurable_of_countable K
  have h1 : (alohaBoolBernoulli q).prod (categoricalMeasure s) =
      (unitInterval.toNNReal q : ℝ≥0∞) • (Measure.dirac true).prod (categoricalMeasure s) +
      (unitInterval.toNNReal (σ q) : ℝ≥0∞) • (Measure.dirac false).prod (categoricalMeasure s) := by
    rw [alohaBoolBernoulli_def, bernoulliMeasure_def, Measure.add_prod,
      ← Measure.prod_smul_left, ← Measure.prod_smul_left]; rfl
  have h2 : (binomial 1 q).bind K =
      (unitInterval.toNNReal q : ℝ≥0∞) • K 1 + (unitInterval.toNNReal (σ q) : ℝ≥0∞) • K 0 := by
    ext S hS; rw [show binomial 1 q = (unitInterval.toNNReal q : ℝ≥0∞) • Measure.dirac 1 +
      (unitInterval.toNNReal (σ q) : ℝ≥0∞) • Measure.dirac 0 by
        rw [binomial_one_eq_bernoulliMeasure, bernoulliMeasure_def]; rfl,
      Measure.bind_apply hS hK.aemeasurable, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac]; simp
  rw [h1, h2, Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable,
    Measure.map_smul _ hg.aemeasurable]; congr 2
  · rw [Measure.dirac_prod, Measure.map_map hg (measurable_of_countable _),
      show g ∘ Prod.mk true = fun c : ι ↦ Pi.single c (1 : ℕ) by ext c j; simp [g],
      map_piSingle_categoricalMeasure]
  · rw [Measure.dirac_prod, Measure.map_map hg (measurable_of_countable _),
      show g ∘ Prod.mk false = fun _ : ι ↦ (0 : ι → ℕ) by ext c j; simp [g],
      Measure.map_const, measure_univ, one_smul]; simp [K]

private theorem convolutionPower_bind_binomial_multinomial {ι : Type*} [Fintype ι]
    (q : unitInterval) (s : Convexity.StdSimplex ℝ≥0 ι) (M : ℕ) :
    ((binomial 1 q).bind (fun a ↦ multinomialMeasure a s)).convolutionPower M =
      (binomial M q).bind (fun a ↦ multinomialMeasure a s) := by
  let K : ℕ → Measure (ι → ℕ) := fun a ↦ multinomialMeasure a s
  have _ : ∀ n, IsProbabilityMeasure (K n) := fun n ↦ isProbabilityMeasure_multinomialMeasure n s
  have hK_add : ∀ m n, K (m + n) = K m ∗ K n := fun m n ↦ by
    dsimp only [K]; rw [← convolutionPower_multinomialMeasure_one (m + n) s,
      ← convolutionPower_multinomialMeasure_one m s, ← convolutionPower_multinomialMeasure_one n s,
      Measure.convolutionPower_add]
  induction M with
  | zero => rw [Measure.convolutionPower_zero, binomial_zero,
      Measure.dirac_bind (measurable_of_countable K)]; simp [K]
  | succ M ih => rw [Measure.convolutionPower_succ, ih, Measure.bind_conv_bind hK_add,
      binomial_conv_binomial]

private theorem hasLaw_thinned_categorical_counts {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (M : ℕ) (q : unitInterval)
    (s : Convexity.StdSimplex ℝ≥0 ι) : HasLaw (fun (ω : Fin M → Bool × ι) (c : ι) ↦
        (Finset.univ.filter fun i : Fin M ↦ (ω i).1 = true ∧ (ω i).2 = c).card)
      ((binomial M q).bind fun a ↦ multinomialMeasure a s)
      (Measure.pi fun _ : Fin M ↦ (alohaBoolBernoulli q).prod (categoricalMeasure s)) := by
  let ν := (alohaBoolBernoulli q).prod (categoricalMeasure s)
  let g : Bool × ι → (ι → ℕ) := fun bc ↦ if bc.1 = true then Pi.single bc.2 1 else 0
  have hg_law : HasLaw g ((binomial 1 q).bind fun a ↦ multinomialMeasure a s) ν :=
    ⟨(measurable_of_countable g).aemeasurable, map_oneTrial_thinned_categorical q s⟩
  have hind : iIndepFun (fun i (ω : Fin M → Bool × ι) ↦ g (ω i)) (Measure.pi fun _ ↦ ν) :=
    (iIndepFun_pi fun _ : Fin M ↦ aemeasurable_id).comp
      (fun _ ↦ g) (fun _ ↦ measurable_of_countable g)
  have hsum := hind.hasLaw_sum_convolutionPower
    (fun i ↦ hg_law.comp (measurePreserving_eval (fun _ : Fin M ↦ ν) i).hasLaw)
  rw [Fintype.card_fin, convolutionPower_bind_binomial_multinomial] at hsum
  convert hsum using 1; funext ω c; rw [Finset.sum_apply, Finset.sum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hb : (ω i).1 = true <;> [by_cases hc : (ω i).2 = c <;> simp [g, hb, hc]; simp [g, hb]]
end Helpers

/-! ### 3. Microscopic probability spaces, observables, and exact laws for all four protocols -/

section LocalIB
/-- Microscopic sample configuration for protocol `(L, IB)` at arrival rate `b` and `N` slots. -/
abbrev AlohaLocalIBConfig (b : ℝ) (N : ℕ) : Type := Fin N → Fin (alohaParticipants b N) → Bool
/-- Probability measure `ℙ^{(N)}_{L,IB}` on `AlohaLocalIBConfig b N`. -/
def alohaLocalIBMeasure (b p : ℝ) (N : ℕ) : Measure (AlohaLocalIBConfig b N) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ alohaBoolBernoulli (alohaLocalSlotProb p N)
theorem alohaLocalIBMeasure_def {b p : ℝ} {N : ℕ} : alohaLocalIBMeasure b p N =
    Measure.pi fun _ ↦ Measure.pi fun _ ↦ alohaBoolBernoulli (alohaLocalSlotProb p N) := (rfl)
/-- `alohaLocalIBMeasure b p N` is a probability measure. -/
instance instIsProbabilityMeasureAlohaLocalIBMeasure (b p : ℝ) (N : ℕ) :
    IsProbabilityMeasure (alohaLocalIBMeasure b p N) := by
  rw [alohaLocalIBMeasure_def]; infer_instance

variable {b : ℝ} {N : ℕ} {κ : ℕ} {ω : AlohaLocalIBConfig b N} {j : Fin N}
/-- Number of transmission attempts `A^{(j)}_N` in slot `j` under `(L, IB)`. -/
def alohaLocalIBSlotAttempts (ω : AlohaLocalIBConfig b N) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i ↦ ω j i = true).card
/-- Number of successfully delivered messages `S^{(j)}_N` in slot `j` under `(L, IB)`. -/
def alohaLocalIBSlotDelivered (κ : ℕ) (ω : AlohaLocalIBConfig b N) (j : Fin N) : ℕ :=
  if alohaLocalIBSlotAttempts ω j ≤ κ then alohaLocalIBSlotAttempts ω j else 0
/-- Indicator `R^{(j)}_N ∈ {0, 1}` that slot `j` is successful (`A^{(j)}_N ≤ κ`) under `(L, IB)`. -/
def alohaLocalIBSlotSuccess (κ : ℕ) (ω : AlohaLocalIBConfig b N) (j : Fin N) : ℕ :=
  if alohaLocalIBSlotAttempts ω j ≤ κ then 1 else 0
/-- Total number of transmission attempts `A_N` across all `N` slots under `(L, IB)`. -/
def alohaLocalIBAttempts (ω : AlohaLocalIBConfig b N) : ℕ :=
  ∑ j : Fin N, alohaLocalIBSlotAttempts ω j
/-- Total number of successfully delivered messages `S_N` across all `N` slots under `(L, IB)`. -/
def alohaLocalIBDelivered (κ : ℕ) (ω : AlohaLocalIBConfig b N) : ℕ :=
  ∑ j : Fin N, alohaLocalIBSlotDelivered κ ω j
/-- Total number of successful slots `R_N` across all `N` slots under `(L, IB)`. -/
def alohaLocalIBSuccessSlots (κ : ℕ) (ω : AlohaLocalIBConfig b N) : ℕ :=
  ∑ j : Fin N, alohaLocalIBSlotSuccess κ ω j
/-- Scaled observable triple `(A_N / N, S_N / N, R_N / N)` under `(L, IB)`. -/
def alohaLocalIBScaled (κ : ℕ) (ω : AlohaLocalIBConfig b N) : ℝ × ℝ × ℝ :=
  ((alohaLocalIBAttempts ω : ℝ) / (N : ℝ), (alohaLocalIBDelivered κ ω : ℝ) / (N : ℝ),
   (alohaLocalIBSuccessSlots κ ω : ℝ) / (N : ℝ))
@[grind =] theorem alohaLocalIBSlotAttempts_def :
    alohaLocalIBSlotAttempts ω j = (Finset.univ.filter fun i ↦ ω j i = true).card := (rfl)
@[grind =] theorem alohaLocalIBSlotDelivered_def : alohaLocalIBSlotDelivered κ ω j =
    if alohaLocalIBSlotAttempts ω j ≤ κ then alohaLocalIBSlotAttempts ω j else 0 := (rfl)
@[grind =] theorem alohaLocalIBSlotSuccess_def :
    alohaLocalIBSlotSuccess κ ω j = if alohaLocalIBSlotAttempts ω j ≤ κ then 1 else 0 := (rfl)
@[simp, grind =] theorem alohaLocalIBSlotDelivered_of_le (h : alohaLocalIBSlotAttempts ω j ≤ κ) :
    alohaLocalIBSlotDelivered κ ω j = alohaLocalIBSlotAttempts ω j := by
  rw [alohaLocalIBSlotDelivered_def, ite_eq_left h]
@[simp, grind =] theorem alohaLocalIBSlotDelivered_of_gt (h : κ < alohaLocalIBSlotAttempts ω j) :
    alohaLocalIBSlotDelivered κ ω j = 0 := by
  rw [alohaLocalIBSlotDelivered_def, ite_eq_right (not_le.mpr h)]
@[simp, grind =] theorem alohaLocalIBSlotSuccess_of_le (h : alohaLocalIBSlotAttempts ω j ≤ κ) :
    alohaLocalIBSlotSuccess κ ω j = 1 := by rw [alohaLocalIBSlotSuccess_def, ite_eq_left h]
@[simp, grind =] theorem alohaLocalIBSlotSuccess_of_gt (h : κ < alohaLocalIBSlotAttempts ω j) :
    alohaLocalIBSlotSuccess κ ω j = 0 := by
  rw [alohaLocalIBSlotSuccess_def, ite_eq_right (not_le.mpr h)]
@[grind =] theorem alohaLocalIBAttempts_def :
    alohaLocalIBAttempts ω = ∑ j : Fin N, alohaLocalIBSlotAttempts ω j := (rfl)
@[grind =] theorem alohaLocalIBDelivered_def :
    alohaLocalIBDelivered κ ω = ∑ j : Fin N, alohaLocalIBSlotDelivered κ ω j := (rfl)
@[grind =] theorem alohaLocalIBSuccessSlots_def :
    alohaLocalIBSuccessSlots κ ω = ∑ j : Fin N, alohaLocalIBSlotSuccess κ ω j := (rfl)
theorem alohaLocalIBScaled_def : alohaLocalIBScaled κ ω =
    ((alohaLocalIBAttempts ω : ℝ) / (N : ℝ), (alohaLocalIBDelivered κ ω : ℝ) / (N : ℝ),
     (alohaLocalIBSuccessSlots κ ω : ℝ) / (N : ℝ)) := (rfl)
@[simp, grind =] theorem alohaLocalIBScaled_fst :
    (alohaLocalIBScaled κ ω).1 = (alohaLocalIBAttempts ω : ℝ) / (N : ℝ) := (rfl)
@[simp, grind =] theorem alohaLocalIBScaled_snd_fst :
    (alohaLocalIBScaled κ ω).2.1 = (alohaLocalIBDelivered κ ω : ℝ) / (N : ℝ) := (rfl)
@[simp, grind =] theorem alohaLocalIBScaled_snd_snd :
    (alohaLocalIBScaled κ ω).2.2 = (alohaLocalIBSuccessSlots κ ω : ℝ) / (N : ℝ) := (rfl)
/-- Distribution of `(A_N / N, S_N / N, R_N / N)` under `ℙ^{(N)}_{L,IB}`. -/
def alohaLocalIBLaw (b p : ℝ) (κ N : ℕ) : Measure (ℝ × ℝ × ℝ) :=
  (alohaLocalIBMeasure b p N).map (alohaLocalIBScaled κ)
theorem alohaLocalIBLaw_def {b p : ℝ} {κ N : ℕ} :
    alohaLocalIBLaw b p κ N = (alohaLocalIBMeasure b p N).map (alohaLocalIBScaled κ) := (rfl)
/-- `alohaLocalIBLaw b p κ N` is a probability measure. -/
instance instIsProbabilityMeasureAlohaLocalIBLaw (b p : ℝ) (κ N : ℕ) :
    IsProbabilityMeasure (alohaLocalIBLaw b p κ N) := by rw [alohaLocalIBLaw_def]; infer_instance
/-- Under `alohaLocalIBMeasure b p N`, the slot attempt counts are jointly independent. -/
theorem iIndepFun_alohaLocalIBSlotAttempts (b p : ℝ) (N : ℕ) :
    iIndepFun (fun j (ω : AlohaLocalIBConfig b N) ↦ alohaLocalIBSlotAttempts ω j)
      (alohaLocalIBMeasure b p N) := by
  rw [alohaLocalIBMeasure_def]
  exact (iIndepFun_pi fun _ : Fin N ↦ aemeasurable_id).comp
    (fun _ (ωj : Fin (alohaParticipants b N) → Bool) ↦
      (Finset.univ.filter fun i ↦ ωj i = true).card) (fun _ ↦ measurable_of_finite _)
/-- Under `alohaLocalIBMeasure b p N`, each `A^{(j)}_N` is binomial. -/
theorem hasLaw_alohaLocalIBSlotAttempts (b p : ℝ) (N : ℕ) (j : Fin N) :
    HasLaw (fun ω : AlohaLocalIBConfig b N ↦ alohaLocalIBSlotAttempts ω j)
      (binomial (alohaParticipants b N) (alohaLocalSlotProb p N)) (alohaLocalIBMeasure b p N) := by
  rw [alohaLocalIBMeasure_def]; let ν := Measure.pi fun _ : Fin (alohaParticipants b N) ↦
    alohaBoolBernoulli (alohaLocalSlotProb p N)
  simpa only [Function.comp_def, alohaLocalIBSlotAttempts_def] using
    (hasLaw_card_filter_true_pi_alohaBoolBernoulli
      (alohaParticipants b N) (alohaLocalSlotProb p N)).comp
      (measurePreserving_eval (fun _ : Fin N ↦ ν) j).hasLaw
end LocalIB

section GlobalIB
/-- Microscopic sample configuration for protocol `(G, IB)` at arrival rate `b` and `N` slots. -/
abbrev AlohaGlobalIBConfig (b : ℝ) (N : ℕ) : Type :=
  Fin (alohaParticipants b N) → Bool × Fin (max N 1)
/-- Probability measure `ℙ^{(N)}_{G,IB}` on `AlohaGlobalIBConfig b N`. -/
def alohaGlobalIBMeasure (b p : ℝ) (N : ℕ) : Measure (AlohaGlobalIBConfig b N) :=
  Measure.pi fun _ ↦ (alohaBoolBernoulli (alohaGlobalProb p)).prod (alohaUniformFinMeasure N)
theorem alohaGlobalIBMeasure_def {b p : ℝ} {N : ℕ} : alohaGlobalIBMeasure b p N =
    Measure.pi fun _ ↦ (alohaBoolBernoulli (alohaGlobalProb p)).prod (alohaUniformFinMeasure N) :=
  (rfl)
/-- `alohaGlobalIBMeasure b p N` is a probability measure. -/
instance instIsProbabilityMeasureAlohaGlobalIBMeasure (b p : ℝ) (N : ℕ) :
    IsProbabilityMeasure (alohaGlobalIBMeasure b p N) := by
  rw [alohaGlobalIBMeasure_def]; infer_instance

variable {b : ℝ} {N : ℕ} {κ : ℕ} {ω : AlohaGlobalIBConfig b N} {j : Fin N}
/-- Number of transmission attempts `A^{(j)}_N` in slot `j` under `(G, IB)`. -/
def alohaGlobalIBSlotAttempts (ω : AlohaGlobalIBConfig b N) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = Fin.castLE (Nat.le_max_left N 1) j).card
/-- Number of successfully delivered messages `S^{(j)}_N` in slot `j` under `(G, IB)`. -/
def alohaGlobalIBSlotDelivered (κ : ℕ) (ω : AlohaGlobalIBConfig b N) (j : Fin N) : ℕ :=
  if alohaGlobalIBSlotAttempts ω j ≤ κ then alohaGlobalIBSlotAttempts ω j else 0
/-- Indicator `R^{(j)}_N ∈ {0, 1}` that slot `j` is successful under `(G, IB)`. -/
def alohaGlobalIBSlotSuccess (κ : ℕ) (ω : AlohaGlobalIBConfig b N) (j : Fin N) : ℕ :=
  if alohaGlobalIBSlotAttempts ω j ≤ κ then 1 else 0
/-- Total number of transmission attempts `A_N` across all `N` slots under `(G, IB)`. -/
def alohaGlobalIBAttempts (ω : AlohaGlobalIBConfig b N) : ℕ :=
  ∑ j : Fin N, alohaGlobalIBSlotAttempts ω j
/-- Total number of successfully delivered messages `S_N` across all `N` slots under `(G, IB)`. -/
def alohaGlobalIBDelivered (κ : ℕ) (ω : AlohaGlobalIBConfig b N) : ℕ :=
  ∑ j : Fin N, alohaGlobalIBSlotDelivered κ ω j
/-- Total number of successful slots `R_N` across all `N` slots under `(G, IB)`. -/
def alohaGlobalIBSuccessSlots (κ : ℕ) (ω : AlohaGlobalIBConfig b N) : ℕ :=
  ∑ j : Fin N, alohaGlobalIBSlotSuccess κ ω j
/-- Scaled observable triple `(A_N / N, S_N / N, R_N / N)` under `(G, IB)`. -/
def alohaGlobalIBScaled (κ : ℕ) (ω : AlohaGlobalIBConfig b N) : ℝ × ℝ × ℝ :=
  ((alohaGlobalIBAttempts ω : ℝ) / (N : ℝ), (alohaGlobalIBDelivered κ ω : ℝ) / (N : ℝ),
   (alohaGlobalIBSuccessSlots κ ω : ℝ) / (N : ℝ))
@[grind =] theorem alohaGlobalIBSlotAttempts_def : alohaGlobalIBSlotAttempts ω j =
    (Finset.univ.filter fun i ↦ (ω i).1 = true ∧
      (ω i).2 = Fin.castLE (Nat.le_max_left N 1) j).card := (rfl)
@[grind =] theorem alohaGlobalIBSlotDelivered_def : alohaGlobalIBSlotDelivered κ ω j =
    if alohaGlobalIBSlotAttempts ω j ≤ κ then alohaGlobalIBSlotAttempts ω j else 0 := (rfl)
@[grind =] theorem alohaGlobalIBSlotSuccess_def :
    alohaGlobalIBSlotSuccess κ ω j = if alohaGlobalIBSlotAttempts ω j ≤ κ then 1 else 0 := (rfl)
@[simp, grind =] theorem alohaGlobalIBSlotDelivered_of_le (h : alohaGlobalIBSlotAttempts ω j ≤ κ) :
    alohaGlobalIBSlotDelivered κ ω j = alohaGlobalIBSlotAttempts ω j := by
  rw [alohaGlobalIBSlotDelivered_def, ite_eq_left h]
@[simp, grind =] theorem alohaGlobalIBSlotDelivered_of_gt (h : κ < alohaGlobalIBSlotAttempts ω j) :
    alohaGlobalIBSlotDelivered κ ω j = 0 := by
  rw [alohaGlobalIBSlotDelivered_def, ite_eq_right (not_le.mpr h)]
@[simp, grind =] theorem alohaGlobalIBSlotSuccess_of_le (h : alohaGlobalIBSlotAttempts ω j ≤ κ) :
    alohaGlobalIBSlotSuccess κ ω j = 1 := by rw [alohaGlobalIBSlotSuccess_def, ite_eq_left h]
@[simp, grind =] theorem alohaGlobalIBSlotSuccess_of_gt (h : κ < alohaGlobalIBSlotAttempts ω j) :
    alohaGlobalIBSlotSuccess κ ω j = 0 := by
  rw [alohaGlobalIBSlotSuccess_def, ite_eq_right (not_le.mpr h)]
@[grind =] theorem alohaGlobalIBAttempts_def :
    alohaGlobalIBAttempts ω = ∑ j : Fin N, alohaGlobalIBSlotAttempts ω j := (rfl)
@[grind =] theorem alohaGlobalIBDelivered_def :
    alohaGlobalIBDelivered κ ω = ∑ j : Fin N, alohaGlobalIBSlotDelivered κ ω j := (rfl)
@[grind =] theorem alohaGlobalIBSuccessSlots_def :
    alohaGlobalIBSuccessSlots κ ω = ∑ j : Fin N, alohaGlobalIBSlotSuccess κ ω j := (rfl)
theorem alohaGlobalIBScaled_def : alohaGlobalIBScaled κ ω =
    ((alohaGlobalIBAttempts ω : ℝ) / (N : ℝ), (alohaGlobalIBDelivered κ ω : ℝ) / (N : ℝ),
     (alohaGlobalIBSuccessSlots κ ω : ℝ) / (N : ℝ)) := (rfl)
@[simp, grind =] theorem alohaGlobalIBScaled_fst :
    (alohaGlobalIBScaled κ ω).1 = (alohaGlobalIBAttempts ω : ℝ) / (N : ℝ) := (rfl)
@[simp, grind =] theorem alohaGlobalIBScaled_snd_fst :
    (alohaGlobalIBScaled κ ω).2.1 = (alohaGlobalIBDelivered κ ω : ℝ) / (N : ℝ) := (rfl)
@[simp, grind =] theorem alohaGlobalIBScaled_snd_snd :
    (alohaGlobalIBScaled κ ω).2.2 = (alohaGlobalIBSuccessSlots κ ω : ℝ) / (N : ℝ) := (rfl)
/-- Distribution of `(A_N / N, S_N / N, R_N / N)` under `ℙ^{(N)}_{G,IB}`. -/
def alohaGlobalIBLaw (b p : ℝ) (κ N : ℕ) : Measure (ℝ × ℝ × ℝ) :=
  (alohaGlobalIBMeasure b p N).map (alohaGlobalIBScaled κ)
theorem alohaGlobalIBLaw_def {b p : ℝ} {κ N : ℕ} :
    alohaGlobalIBLaw b p κ N = (alohaGlobalIBMeasure b p N).map (alohaGlobalIBScaled κ) := (rfl)
/-- `alohaGlobalIBLaw b p κ N` is a probability measure. -/
instance instIsProbabilityMeasureAlohaGlobalIBLaw (b p : ℝ) (κ N : ℕ) :
    IsProbabilityMeasure (alohaGlobalIBLaw b p κ N) := by rw [alohaGlobalIBLaw_def]; infer_instance
/-- For `1 ≤ N`, `alohaGlobalIBAttempts ω` equals the count of active participants. -/
theorem alohaGlobalIBAttempts_eq_card_true (hN : 1 ≤ N) (ω : AlohaGlobalIBConfig b N) :
    alohaGlobalIBAttempts ω = (Finset.univ.filter fun i ↦ (ω i).1 = true).card := by
  rw [alohaGlobalIBAttempts_def]; simp_rw [alohaGlobalIBSlotAttempts_def]
  exact sum_card_castLE_fiber hN (fun i ↦ (ω i).1 = true) (fun i ↦ (ω i).2)
/-- For `1 ≤ N`, `alohaGlobalIBAttempts` under `alohaGlobalIBMeasure b p N` is binomial. -/
theorem hasLaw_alohaGlobalIBAttempts (b p : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    HasLaw (alohaGlobalIBAttempts (b := b) (N := N))
      (binomial (alohaParticipants b N) (alohaGlobalProb p)) (alohaGlobalIBMeasure b p N) := by
  rw [show (alohaGlobalIBAttempts (b := b) (N := N)) =
      fun ω : AlohaGlobalIBConfig b N ↦ (Finset.univ.filter fun i ↦ (ω i).1 = true).card
    from funext (alohaGlobalIBAttempts_eq_card_true hN), alohaGlobalIBMeasure_def]
  let ν := (alohaBoolBernoulli (alohaGlobalProb p)).prod (alohaUniformFinMeasure N)
  have hind : iIndepFun (fun i (ω : AlohaGlobalIBConfig b N) ↦ (ω i).1) (Measure.pi fun _ ↦ ν) :=
    (iIndepFun_pi fun _ : Fin (alohaParticipants b N) ↦ aemeasurable_id).comp
      (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  exact hasLaw_card_filter_true_of_iIndepFun_alohaBoolBernoulli hind fun i ↦
    (measurePreserving_fst (μ := alohaBoolBernoulli (alohaGlobalProb p))
      (ν := alohaUniformFinMeasure N)).hasLaw.comp
      (measurePreserving_eval (fun _ : Fin (alohaParticipants b N) ↦ ν) i).hasLaw
/-- Under `alohaGlobalIBMeasure b p N`, the slot-count vector has binomial-multinomial law. -/
theorem hasLaw_alohaGlobalIBSlotCounts (b p : ℝ) (N : ℕ) :
    HasLaw (fun (ω : AlohaGlobalIBConfig b N) (j : Fin (max N 1)) ↦
        (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = j).card)
      ((binomial (alohaParticipants b N) (alohaGlobalProb p)).bind fun a ↦
        multinomialMeasure a (alohaUniformSimplex N)) (alohaGlobalIBMeasure b p N) := by
  rw [alohaGlobalIBMeasure_def, alohaUniformFinMeasure_def]; exact
    hasLaw_thinned_categorical_counts _ _ _
end GlobalIB

section LocalMC
/-- Microscopic sample configuration for protocol `(L, MC)` at rate `b`, `κ` channels, `N` slots. -/
abbrev AlohaLocalMCConfig (b : ℝ) (κ N : ℕ) : Type :=
  Fin N → Fin (alohaParticipants b N) → Bool × Fin (max κ 1)
/-- Probability measure `ℙ^{(N)}_{L,MC}` on `AlohaLocalMCConfig b κ N`. -/
def alohaLocalMCMeasure (b p : ℝ) (κ N : ℕ) : Measure (AlohaLocalMCConfig b κ N) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦
    (alohaBoolBernoulli (alohaLocalSlotProb p N)).prod (alohaUniformFinMeasure κ)
theorem alohaLocalMCMeasure_def {b p : ℝ} {κ N : ℕ} : alohaLocalMCMeasure b p κ N =
    Measure.pi fun _ ↦ Measure.pi fun _ ↦
      (alohaBoolBernoulli (alohaLocalSlotProb p N)).prod (alohaUniformFinMeasure κ) := (rfl)
/-- `alohaLocalMCMeasure b p κ N` is a probability measure. -/
instance instIsProbabilityMeasureAlohaLocalMCMeasure (b p : ℝ) (κ N : ℕ) :
    IsProbabilityMeasure (alohaLocalMCMeasure b p κ N) := by
  rw [alohaLocalMCMeasure_def]; infer_instance

variable {b : ℝ} {κ N : ℕ} {ω : AlohaLocalMCConfig b κ N} {j : Fin N}
  {i : Fin (alohaParticipants b N)}
/-- Collision-free transmission success of participant `i` in slot `j` under `(L, MC)`. -/
def alohaLocalMCParticipantSuccess (ω : AlohaLocalMCConfig b κ N) (j : Fin N)
    (i : Fin (alohaParticipants b N)) : Prop :=
  (ω j i).1 = true ∧ ∀ i', i' ≠ i → (ω j i').1 = true → (ω j i').2 ≠ (ω j i).2
theorem alohaLocalMCParticipantSuccess_def : alohaLocalMCParticipantSuccess ω j i =
    ((ω j i).1 = true ∧ ∀ i', i' ≠ i → (ω j i').1 = true → (ω j i').2 ≠ (ω j i).2) := (rfl)
/-- Decidability of `alohaLocalMCParticipantSuccess`. -/
instance instDecidableAlohaLocalMCParticipantSuccess (ω : AlohaLocalMCConfig b κ N)
    (j : Fin N) (i : Fin (alohaParticipants b N)) :
    Decidable (alohaLocalMCParticipantSuccess ω j i) := by
  rw [alohaLocalMCParticipantSuccess_def]; infer_instance
/-- Number of transmission attempts `A^{(j)}_N` in slot `j` under `(L, MC)`. -/
def alohaLocalMCSlotAttempts (ω : AlohaLocalMCConfig b κ N) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i ↦ (ω j i).1 = true).card
/-- Number of successfully delivered messages `S^{(j)}_N` in slot `j` under `(L, MC)`. -/
def alohaLocalMCSlotDelivered (ω : AlohaLocalMCConfig b κ N) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i ↦ alohaLocalMCParticipantSuccess ω j i).card
/-- Number of active participants choosing channel `c` in slot `j` under `(L, MC)`. -/
def alohaLocalMCChannelLoad (ω : AlohaLocalMCConfig b κ N) (j : Fin N) (c : Fin (max κ 1)) : ℕ :=
  (Finset.univ.filter fun i ↦ (ω j i).1 = true ∧ (ω j i).2 = c).card
/-- Total number of transmission attempts `A_N` across all `N` slots under `(L, MC)`. -/
def alohaLocalMCAttempts (ω : AlohaLocalMCConfig b κ N) : ℕ :=
  ∑ j : Fin N, alohaLocalMCSlotAttempts ω j
/-- Total number of successfully delivered messages `S_N` across all `N` slots under `(L, MC)`. -/
def alohaLocalMCDelivered (ω : AlohaLocalMCConfig b κ N) : ℕ :=
  ∑ j : Fin N, alohaLocalMCSlotDelivered ω j
/-- Scaled observable pair `(A_N / N, S_N / N)` under `(L, MC)`. -/
def alohaLocalMCScaled (ω : AlohaLocalMCConfig b κ N) : ℝ × ℝ :=
  ((alohaLocalMCAttempts ω : ℝ) / (N : ℝ), (alohaLocalMCDelivered ω : ℝ) / (N : ℝ))
@[simp, grind =] theorem alohaLocalMCParticipantSuccess_iff : alohaLocalMCParticipantSuccess ω j i ↔
    (ω j i).1 = true ∧ ∀ i', i' ≠ i → (ω j i').1 = true → (ω j i').2 ≠ (ω j i).2 := Iff.rfl
@[grind =] theorem alohaLocalMCSlotAttempts_def :
    alohaLocalMCSlotAttempts ω j = (Finset.univ.filter fun i ↦ (ω j i).1 = true).card := (rfl)
@[grind =] theorem alohaLocalMCSlotDelivered_def : alohaLocalMCSlotDelivered ω j =
    (Finset.univ.filter fun i ↦ alohaLocalMCParticipantSuccess ω j i).card := (rfl)
@[grind =] theorem alohaLocalMCChannelLoad_def {c : Fin (max κ 1)} : alohaLocalMCChannelLoad ω j c =
    (Finset.univ.filter fun i ↦ (ω j i).1 = true ∧ (ω j i).2 = c).card := (rfl)
@[grind =] theorem alohaLocalMCAttempts_def :
    alohaLocalMCAttempts ω = ∑ j : Fin N, alohaLocalMCSlotAttempts ω j := (rfl)
@[grind =] theorem alohaLocalMCDelivered_def :
    alohaLocalMCDelivered ω = ∑ j : Fin N, alohaLocalMCSlotDelivered ω j := (rfl)
theorem alohaLocalMCScaled_def : alohaLocalMCScaled ω =
    ((alohaLocalMCAttempts ω : ℝ) / (N : ℝ), (alohaLocalMCDelivered ω : ℝ) / (N : ℝ)) := (rfl)
@[simp, grind =] theorem alohaLocalMCScaled_fst :
    (alohaLocalMCScaled ω).1 = (alohaLocalMCAttempts ω : ℝ) / (N : ℝ) := (rfl)
@[simp, grind =] theorem alohaLocalMCScaled_snd :
    (alohaLocalMCScaled ω).2 = (alohaLocalMCDelivered ω : ℝ) / (N : ℝ) := (rfl)
/-- Total attempts in slot `j` under `(L, MC)` equal the sum of channel loads across channels. -/
theorem alohaLocalMCSlotAttempts_eq_sum_channelLoad (ω : AlohaLocalMCConfig b κ N) (j : Fin N) :
    alohaLocalMCSlotAttempts ω j = ∑ c : Fin (max κ 1), alohaLocalMCChannelLoad ω j c := by
  rw [alohaLocalMCSlotAttempts_def]; simp_rw [alohaLocalMCChannelLoad_def]
  exact (sum_card_fiber_eq_card (fun i ↦ (ω j i).1 = true) (fun i ↦ (ω j i).2)).symm
/-- Delivered messages in slot `j` under `(L, MC)` equal the number of channels with load `1`. -/
theorem alohaLocalMCSlotDelivered_eq_card_unique_channel (ω : AlohaLocalMCConfig b κ N)
    (j : Fin N) : alohaLocalMCSlotDelivered ω j =
      (Finset.univ.filter fun c : Fin (max κ 1) ↦ alohaLocalMCChannelLoad ω j c = 1).card := by
  rw [alohaLocalMCSlotDelivered_def]; simp_rw [alohaLocalMCChannelLoad_def]
  convert card_unique_fiber (fun i ↦ (ω j i).1 = true) (fun i ↦ (ω j i).2) using 2
  ext i; simp [alohaLocalMCParticipantSuccess_iff]
/-- Distribution of `(A_N / N, S_N / N)` under `ℙ^{(N)}_{L,MC}`. -/
def alohaLocalMCLaw (b p : ℝ) (κ N : ℕ) : Measure (ℝ × ℝ) :=
  (alohaLocalMCMeasure b p κ N).map alohaLocalMCScaled
theorem alohaLocalMCLaw_def {b p : ℝ} {κ N : ℕ} :
    alohaLocalMCLaw b p κ N = (alohaLocalMCMeasure b p κ N).map alohaLocalMCScaled := (rfl)
/-- `alohaLocalMCLaw b p κ N` is a probability measure. -/
instance instIsProbabilityMeasureAlohaLocalMCLaw (b p : ℝ) (κ N : ℕ) :
    IsProbabilityMeasure (alohaLocalMCLaw b p κ N) := by rw [alohaLocalMCLaw_def]; infer_instance
/-- Under `alohaLocalMCMeasure b p κ N`, the slot channel-load vectors are jointly independent. -/
theorem iIndepFun_alohaLocalMCChannelLoad (b p : ℝ) (κ N : ℕ) :
    iIndepFun (fun j (ω : AlohaLocalMCConfig b κ N) c ↦ alohaLocalMCChannelLoad ω j c)
      (alohaLocalMCMeasure b p κ N) := by
  rw [alohaLocalMCMeasure_def]
  exact (iIndepFun_pi fun _ : Fin N ↦ aemeasurable_id).comp
    (fun _ (ωj : Fin (alohaParticipants b N) → Bool × Fin (max κ 1)) c ↦
      (Finset.univ.filter fun i ↦ (ωj i).1 = true ∧ (ωj i).2 = c).card)
    (fun _ ↦ measurable_of_finite _)
/-- Under `alohaLocalMCMeasure b p κ N`, slot `j` channel loads have binomial-multinomial law. -/
theorem hasLaw_alohaLocalMCChannelLoad (b p : ℝ) (κ N : ℕ) (j : Fin N) :
    HasLaw (fun (ω : AlohaLocalMCConfig b κ N) c ↦ alohaLocalMCChannelLoad ω j c)
      ((binomial (alohaParticipants b N) (alohaLocalSlotProb p N)).bind fun a ↦
        multinomialMeasure a (alohaUniformSimplex κ)) (alohaLocalMCMeasure b p κ N) := by
  rw [alohaLocalMCMeasure_def, alohaUniformFinMeasure_def]
  let ν := Measure.pi fun _ : Fin (alohaParticipants b N) ↦
    (alohaBoolBernoulli (alohaLocalSlotProb p N)).prod (categoricalMeasure (alohaUniformSimplex κ))
  simpa only [Function.comp_def, alohaLocalMCChannelLoad_def] using
    (hasLaw_thinned_categorical_counts
      (alohaParticipants b N) (alohaLocalSlotProb p N) (alohaUniformSimplex κ)).comp
      (measurePreserving_eval (fun _ : Fin N ↦ ν) j).hasLaw
end LocalMC

section GlobalMC
/-- Microscopic sample configuration for protocol `(G, MC)` at rate `b`, `κ` channels, `N` slots. -/
abbrev AlohaGlobalMCConfig (b : ℝ) (κ N : ℕ) : Type :=
  Fin (alohaParticipants b N) → Bool × Fin (max N 1) × Fin (max κ 1)
/-- Probability measure `ℙ^{(N)}_{G,MC}` on `AlohaGlobalMCConfig b κ N`. -/
def alohaGlobalMCMeasure (b p : ℝ) (κ N : ℕ) : Measure (AlohaGlobalMCConfig b κ N) :=
  Measure.pi fun _ ↦ (alohaBoolBernoulli (alohaGlobalProb p)).prod
    ((alohaUniformFinMeasure N).prod (alohaUniformFinMeasure κ))
theorem alohaGlobalMCMeasure_def {b p : ℝ} {κ N : ℕ} : alohaGlobalMCMeasure b p κ N =
    Measure.pi fun _ ↦ (alohaBoolBernoulli (alohaGlobalProb p)).prod
      ((alohaUniformFinMeasure N).prod (alohaUniformFinMeasure κ)) := (rfl)
/-- `alohaGlobalMCMeasure b p κ N` is a probability measure. -/
instance instIsProbabilityMeasureAlohaGlobalMCMeasure (b p : ℝ) (κ N : ℕ) :
    IsProbabilityMeasure (alohaGlobalMCMeasure b p κ N) := by
  rw [alohaGlobalMCMeasure_def]; infer_instance

variable {b : ℝ} {κ N : ℕ} {ω : AlohaGlobalMCConfig b κ N} {j : Fin N}
  {i : Fin (alohaParticipants b N)}
/-- Collision-free transmission success of participant `i` in slot `j` under `(G, MC)`. -/
def alohaGlobalMCParticipantSuccess (ω : AlohaGlobalMCConfig b κ N) (j : Fin N)
    (i : Fin (alohaParticipants b N)) : Prop :=
  (ω i).1 = true ∧ (ω i).2.1 = Fin.castLE (Nat.le_max_left N 1) j ∧
    ∀ i', i' ≠ i → (ω i').1 = true → (ω i').2.1 = Fin.castLE (Nat.le_max_left N 1) j →
      (ω i').2.2 ≠ (ω i).2.2
theorem alohaGlobalMCParticipantSuccess_def : alohaGlobalMCParticipantSuccess ω j i =
    ((ω i).1 = true ∧ (ω i).2.1 = Fin.castLE (Nat.le_max_left N 1) j ∧
      ∀ i', i' ≠ i → (ω i').1 = true → (ω i').2.1 = Fin.castLE (Nat.le_max_left N 1) j →
        (ω i').2.2 ≠ (ω i).2.2) := (rfl)
/-- Decidability of `alohaGlobalMCParticipantSuccess`. -/
instance instDecidableAlohaGlobalMCParticipantSuccess (ω : AlohaGlobalMCConfig b κ N)
    (j : Fin N) (i : Fin (alohaParticipants b N)) :
    Decidable (alohaGlobalMCParticipantSuccess ω j i) := by
  rw [alohaGlobalMCParticipantSuccess_def]; infer_instance
/-- Number of transmission attempts `A^{(j)}_N` in slot `j` under `(G, MC)`. -/
def alohaGlobalMCSlotAttempts (ω : AlohaGlobalMCConfig b κ N) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2.1 = Fin.castLE (Nat.le_max_left N 1) j).card
/-- Number of successfully delivered messages `S^{(j)}_N` in slot `j` under `(G, MC)`. -/
def alohaGlobalMCSlotDelivered (ω : AlohaGlobalMCConfig b κ N) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i ↦ alohaGlobalMCParticipantSuccess ω j i).card
/-- Number of active participants choosing slot `j` and channel `c` under `(G, MC)`. -/
def alohaGlobalMCChannelLoad (ω : AlohaGlobalMCConfig b κ N)
    (j : Fin (max N 1)) (c : Fin (max κ 1)) : ℕ :=
  (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2.1 = j ∧ (ω i).2.2 = c).card
/-- Total number of transmission attempts `A_N` across all `N` slots under `(G, MC)`. -/
def alohaGlobalMCAttempts (ω : AlohaGlobalMCConfig b κ N) : ℕ :=
  ∑ j : Fin N, alohaGlobalMCSlotAttempts ω j
/-- Total number of successfully delivered messages `S_N` across all `N` slots under `(G, MC)`. -/
def alohaGlobalMCDelivered (ω : AlohaGlobalMCConfig b κ N) : ℕ :=
  ∑ j : Fin N, alohaGlobalMCSlotDelivered ω j
/-- Scaled observable pair `(A_N / N, S_N / N)` under `(G, MC)`. -/
def alohaGlobalMCScaled (ω : AlohaGlobalMCConfig b κ N) : ℝ × ℝ :=
  ((alohaGlobalMCAttempts ω : ℝ) / (N : ℝ), (alohaGlobalMCDelivered ω : ℝ) / (N : ℝ))
@[simp, grind =] theorem alohaGlobalMCParticipantSuccess_iff :
    alohaGlobalMCParticipantSuccess ω j i ↔
      (ω i).1 = true ∧ (ω i).2.1 = Fin.castLE (Nat.le_max_left N 1) j ∧
        ∀ i', i' ≠ i → (ω i').1 = true → (ω i').2.1 = Fin.castLE (Nat.le_max_left N 1) j →
          (ω i').2.2 ≠ (ω i).2.2 := Iff.rfl
@[grind =] theorem alohaGlobalMCSlotAttempts_def : alohaGlobalMCSlotAttempts ω j =
    (Finset.univ.filter fun i ↦ (ω i).1 = true ∧
      (ω i).2.1 = Fin.castLE (Nat.le_max_left N 1) j).card := (rfl)
@[grind =] theorem alohaGlobalMCSlotDelivered_def : alohaGlobalMCSlotDelivered ω j =
    (Finset.univ.filter fun i ↦ alohaGlobalMCParticipantSuccess ω j i).card := (rfl)
@[grind =] theorem alohaGlobalMCChannelLoad_def {j' : Fin (max N 1)} {c : Fin (max κ 1)} :
    alohaGlobalMCChannelLoad ω j' c =
      (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2.1 = j' ∧ (ω i).2.2 = c).card := (rfl)
@[grind =] theorem alohaGlobalMCAttempts_def :
    alohaGlobalMCAttempts ω = ∑ j : Fin N, alohaGlobalMCSlotAttempts ω j := (rfl)
@[grind =] theorem alohaGlobalMCDelivered_def :
    alohaGlobalMCDelivered ω = ∑ j : Fin N, alohaGlobalMCSlotDelivered ω j := (rfl)
theorem alohaGlobalMCScaled_def : alohaGlobalMCScaled ω =
    ((alohaGlobalMCAttempts ω : ℝ) / (N : ℝ), (alohaGlobalMCDelivered ω : ℝ) / (N : ℝ)) := (rfl)
@[simp, grind =] theorem alohaGlobalMCScaled_fst :
    (alohaGlobalMCScaled ω).1 = (alohaGlobalMCAttempts ω : ℝ) / (N : ℝ) := (rfl)
@[simp, grind =] theorem alohaGlobalMCScaled_snd :
    (alohaGlobalMCScaled ω).2 = (alohaGlobalMCDelivered ω : ℝ) / (N : ℝ) := (rfl)
/-- Delivered messages in slot `j` under `(G, MC)` equal channels in slot `j` with load `1`. -/
theorem alohaGlobalMCSlotDelivered_eq_card_unique_channel (ω : AlohaGlobalMCConfig b κ N)
    (j : Fin N) : alohaGlobalMCSlotDelivered ω j = (Finset.univ.filter fun c ↦
      alohaGlobalMCChannelLoad ω (Fin.castLE (Nat.le_max_left N 1) j) c = 1).card := by
  rw [alohaGlobalMCSlotDelivered_def]
  convert card_unique_fiber (fun i : Fin (alohaParticipants b N) ↦
      (ω i).1 = true ∧ (ω i).2.1 = Fin.castLE (Nat.le_max_left N 1) j) (fun i ↦ (ω i).2.2) using 2
  · ext i; simp [alohaGlobalMCParticipantSuccess_iff, and_assoc]
  · ext c; simp [alohaGlobalMCChannelLoad_def, and_assoc]
/-- For `1 ≤ N`, `alohaGlobalMCDelivered ω` equals `(slot, channel)` pairs with load `1`. -/
theorem alohaGlobalMCDelivered_eq_card_unique_channel (hN : 1 ≤ N)
    (ω : AlohaGlobalMCConfig b κ N) : alohaGlobalMCDelivered ω =
      (Finset.univ.filter fun jc : Fin (max N 1) × Fin (max κ 1) ↦
        alohaGlobalMCChannelLoad ω jc.1 jc.2 = 1).card := by
  let e : Fin N ≃ Fin (max N 1) := (Fin.castOrderIso (Nat.max_eq_left hN)).symm.toEquiv
  have he : ∀ j : Fin N, Fin.castLE (Nat.le_max_left N 1) j = e j := fun _ ↦ by ext; rfl
  rw [alohaGlobalMCDelivered_def]; simp_rw [alohaGlobalMCSlotDelivered_eq_card_unique_channel, he]
  rw [Equiv.sum_comp e fun j' ↦
    (Finset.univ.filter fun c ↦ alohaGlobalMCChannelLoad ω j' c = 1).card, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_) fun jc hjc ↦ ?_
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢; exact hp
  · exact Sigma.ext (Prod.ext_iff.mp h).1 (heq_of_eq (Prod.ext_iff.mp h).2)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjc
    exact ⟨⟨jc.1, jc.2⟩, by simp [hjc], rfl⟩
/-- For `1 ≤ N`, `alohaGlobalMCAttempts ω` equals the count of active participants. -/
theorem alohaGlobalMCAttempts_eq_card_true (hN : 1 ≤ N) (ω : AlohaGlobalMCConfig b κ N) :
    alohaGlobalMCAttempts ω = (Finset.univ.filter fun i ↦ (ω i).1 = true).card := by
  rw [alohaGlobalMCAttempts_def]; simp_rw [alohaGlobalMCSlotAttempts_def]
  exact sum_card_castLE_fiber hN (fun i ↦ (ω i).1 = true) (fun i ↦ (ω i).2.1)
/-- For `1 ≤ N`, `alohaGlobalMCAttempts ω` equals the sum of `(slot, channel)` loads. -/
theorem alohaGlobalMCAttempts_eq_sum_channelLoad (hN : 1 ≤ N) (ω : AlohaGlobalMCConfig b κ N) :
    alohaGlobalMCAttempts ω =
      ∑ jc : Fin (max N 1) × Fin (max κ 1), alohaGlobalMCChannelLoad ω jc.1 jc.2 := by
  rw [alohaGlobalMCAttempts_eq_card_true hN,
    ← sum_card_fiber_eq_card (fun i ↦ (ω i).1 = true) (fun i ↦ (ω i).2)]
  exact Finset.sum_congr rfl fun jc _ ↦ by simp [alohaGlobalMCChannelLoad_def, Prod.ext_iff]
/-- Distribution of `(A_N / N, S_N / N)` under `ℙ^{(N)}_{G,MC}`. -/
def alohaGlobalMCLaw (b p : ℝ) (κ N : ℕ) : Measure (ℝ × ℝ) :=
  (alohaGlobalMCMeasure b p κ N).map alohaGlobalMCScaled
theorem alohaGlobalMCLaw_def {b p : ℝ} {κ N : ℕ} :
    alohaGlobalMCLaw b p κ N = (alohaGlobalMCMeasure b p κ N).map alohaGlobalMCScaled := (rfl)
/-- `alohaGlobalMCLaw b p κ N` is a probability measure. -/
instance instIsProbabilityMeasureAlohaGlobalMCLaw (b p : ℝ) (κ N : ℕ) :
    IsProbabilityMeasure (alohaGlobalMCLaw b p κ N) := by rw [alohaGlobalMCLaw_def]; infer_instance
/-- Under `alohaGlobalMCMeasure b p κ N`, `(slot, channel)` loads are binomial-multinomial. -/
theorem hasLaw_alohaGlobalMCChannelLoad (b p : ℝ) (κ N : ℕ) :
    HasLaw (fun (ω : AlohaGlobalMCConfig b κ N) (jc : Fin (max N 1) × Fin (max κ 1)) ↦
        alohaGlobalMCChannelLoad ω jc.1 jc.2)
      ((binomial (alohaParticipants b N) (alohaGlobalProb p)).bind fun a ↦
        multinomialMeasure a (alohaUniformProdSimplex N κ)) (alohaGlobalMCMeasure b p κ N) := by
  rw [alohaGlobalMCMeasure_def, alohaUniformFinMeasure_prod_eq]
  convert hasLaw_thinned_categorical_counts
    (alohaParticipants b N) (alohaGlobalProb p) (alohaUniformProdSimplex N κ) using 1
  funext ω jc; simp [alohaGlobalMCChannelLoad_def, Prod.ext_iff]
end GlobalMC

/-! ### 4. Rate functions, reference measures, and throughput quantities -/

/-- Per-slot feature map `f(k) = (k, k 1_{k ≤ κ}, 1_{k ≤ κ})` for scenario `(IB)`. -/
def alohaIBSlotFeature (κ : ℕ) (k : ℕ) : ℝ × ℝ × ℝ :=
  ((k : ℝ), if k ≤ κ then (k : ℝ) else 0, if k ≤ κ then 1 else 0)
theorem alohaIBSlotFeature_def {κ k : ℕ} : alohaIBSlotFeature κ k =
    ((k : ℝ), if k ≤ κ then (k : ℝ) else 0, if k ≤ κ then 1 else 0) := (rfl)
@[simp, grind =] theorem alohaIBSlotFeature_fst (κ k : ℕ) : (alohaIBSlotFeature κ k).1 = k := (rfl)
@[simp, grind =] theorem alohaIBSlotFeature_snd_fst (κ k : ℕ) :
    (alohaIBSlotFeature κ k).2.1 = if k ≤ κ then (k : ℝ) else 0 := (rfl)
@[simp, grind =] theorem alohaIBSlotFeature_snd_snd (κ k : ℕ) :
    (alohaIBSlotFeature κ k).2.2 = if k ≤ κ then 1 else 0 := (rfl)

/-- Moment constraint `∑_{k ∈ ℕ} f(k) μ_k = x` on `μ ∈ M₁(ℕ)` for `(IB)` rate functions. -/
def HasAlohaIBMoments (κ : ℕ) (μ : ProbabilityMeasure ℕ) (x : ℝ × ℝ × ℝ) : Prop :=
  Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧ ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
    (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = x.2.1 ∧
    (∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k}) = x.2.2
theorem hasAlohaIBMoments_def {κ : ℕ} {μ : ProbabilityMeasure ℕ} {x : ℝ × ℝ × ℝ} :
    HasAlohaIBMoments κ μ x =
      (Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧ ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
        (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = x.2.1 ∧
        (∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k}) = x.2.2) := (rfl)
@[simp, grind =] theorem hasAlohaIBMoments_iff {κ : ℕ} {μ : ProbabilityMeasure ℕ}
    {x : ℝ × ℝ × ℝ} : HasAlohaIBMoments κ μ x ↔
      Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧ ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
        (∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k}) = x.2.1 ∧
        (∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k}) = x.2.2 := Iff.rfl

private theorem sum_Iic_mul_measureReal_singleton_eq_integral (κ : ℕ) (μ : Measure ℕ)
    [IsFiniteMeasure μ] : (∑ k ∈ Finset.Iic κ, (k : ℝ) * μ.real {k}) =
      ∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0) ∂μ := by
  have hfn : (fun k : ℕ ↦ if k ≤ κ then (k : ℝ) else 0) =
      fun k : ℕ ↦ ∑ j ∈ Finset.Iic κ, ({j} : Set ℕ).indicator (fun _ ↦ (j : ℝ)) k := by
    ext k; by_cases hk : k ≤ κ
    · rw [ite_eq_left hk, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
        (fun hk' ↦ absurd (Finset.mem_Iic.mpr hk) hk')]; simp
    · rw [ite_eq_right hk, Finset.sum_eq_zero]
      intro j hj; simp [show k ≠ j from fun h ↦ hk (h ▸ Finset.mem_Iic.mp hj)]
  rw [hfn, integral_finsetSum (Finset.Iic κ)
    (f := fun (j : ℕ) (k : ℕ) ↦ ({j} : Set ℕ).indicator (fun _ ↦ (j : ℝ)) k)
    (fun j _ ↦ (integrable_const (α := ℕ) (μ := μ) (j : ℝ)).indicator (measurableSet_singleton j))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_indicator_const _ (measurableSet_singleton j), smul_eq_mul, mul_comm]

private theorem sum_Iic_measureReal_singleton_eq_Iic (κ : ℕ) (μ : Measure ℕ) [IsFiniteMeasure μ] :
    (∑ k ∈ Finset.Iic κ, μ.real {k}) = μ.real (Set.Iic κ) := by
  rw [sum_measureReal_singleton, Finset.coe_Iic]

/-- Integral and tail-mass formulation of `HasAlohaIBMoments`. -/
theorem hasAlohaIBMoments_iff_integral {κ : ℕ} {μ : ProbabilityMeasure ℕ} {x : ℝ × ℝ × ℝ} :
    HasAlohaIBMoments κ μ x ↔ Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
      ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 ∧
      (∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0) ∂(μ : Measure ℕ)) = x.2.1 ∧
      (μ : Measure ℕ).real (Set.Iic κ) = x.2.2 := by
  rw [hasAlohaIBMoments_iff, sum_Iic_mul_measureReal_singleton_eq_integral,
    sum_Iic_measureReal_singleton_eq_Iic]

/-- Large-deviation rate function `I_{L,IB}(a, s, r)` for protocol `(L, IB)`. -/
def alohaRateLIB (b p : ℝ) (κ : ℕ) (x : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  ⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaIBMoments κ μ x),
    klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p)))
theorem alohaRateLIB_def {b p : ℝ} {κ : ℕ} {x : ℝ × ℝ × ℝ} : alohaRateLIB b p κ x =
    ⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaIBMoments κ μ x),
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p))) := (rfl)

/-- Excess large-deviation rate `(b - a) log((1 - a / b) / (1 - p)) + a - b p` in `ℝ≥0∞`. -/
def alohaGlobalExcess (b p a : ℝ) : ℝ≥0∞ :=
  if a < 0 ∨ b < a then ∞ else if p = 1 then (if a = b then 0 else ∞)
  else ENNReal.ofReal ((b - a) * Real.log ((1 - a / b) / (1 - p)) + a - b * p)
theorem alohaGlobalExcess_def {b p a : ℝ} : alohaGlobalExcess b p a =
    if a < 0 ∨ b < a then ∞ else if p = 1 then (if a = b then 0 else ∞)
    else ENNReal.ofReal ((b - a) * Real.log ((1 - a / b) / (1 - p)) + a - b * p) := (rfl)
@[simp, grind =] theorem alohaGlobalExcess_of_lt_zero {b p a : ℝ} (ha : a < 0) :
    alohaGlobalExcess b p a = ∞ := by rw [alohaGlobalExcess_def, ite_eq_left (Or.inl ha)]
@[simp, grind =] theorem alohaGlobalExcess_of_gt {b p a : ℝ} (ha : b < a) :
    alohaGlobalExcess b p a = ∞ := by rw [alohaGlobalExcess_def, ite_eq_left (Or.inr ha)]
@[simp, grind =] theorem alohaGlobalExcess_of_mem {b p a : ℝ}
    (ha₀ : 0 ≤ a) (hab : a ≤ b) (hp₁ : p ≠ 1) : alohaGlobalExcess b p a =
      ENNReal.ofReal ((b - a) * Real.log ((1 - a / b) / (1 - p)) + a - b * p) := by
  rw [alohaGlobalExcess_def, ite_eq_right (by push Not; exact ⟨ha₀, hab⟩), ite_eq_right hp₁]
@[simp, grind =] theorem alohaGlobalExcess_one_self {b : ℝ} (hb : 0 ≤ b) :
    alohaGlobalExcess b 1 b = 0 := by
  rw [alohaGlobalExcess_def, ite_eq_right (by push Not; exact ⟨hb, le_rfl⟩),
    ite_eq_left rfl, ite_eq_left rfl]
/-- At `p = 1` and `a ≠ b`, `alohaGlobalExcess b 1 a = ∞`. -/
theorem alohaGlobalExcess_one_of_ne {b a : ℝ} (hab : a ≠ b) :
    alohaGlobalExcess b 1 a = ∞ := by rw [alohaGlobalExcess_def]; split_ifs <;> simp_all
/-- Attempt-count large-deviation rate `J_L(a) = p b - a + a log(a / (p b))` under rule `(L)`. -/
def alohaAttemptRateLocal (b p a : ℝ) : ℝ := p * b - a + a * Real.log (a / (p * b))
theorem alohaAttemptRateLocal_def {b p a : ℝ} :
    alohaAttemptRateLocal b p a = p * b - a + a * Real.log (a / (p * b)) := (rfl)
/-- Attempt-count rate `J_G(a) = a log(a / p) + (b - a) log((b - a) / (1 - p)) - b log b`. -/
def alohaAttemptRateGlobal (b p a : ℝ) : ℝ :=
  a * Real.log (a / p) + (b - a) * Real.log ((b - a) / (1 - p)) - b * Real.log b
theorem alohaAttemptRateGlobal_def {b p a : ℝ} : alohaAttemptRateGlobal b p a =
    a * Real.log (a / p) + (b - a) * Real.log ((b - a) / (1 - p)) - b * Real.log b := (rfl)
/-- Large-deviation rate function `I_{G,IB}(a, s, r)` for protocol `(G, IB)`. -/
def alohaRateGIB (b p : ℝ) (κ : ℕ) (x : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  alohaRateLIB b p κ x + alohaGlobalExcess b p x.1
theorem alohaRateGIB_def {b p : ℝ} {κ : ℕ} {x : ℝ × ℝ × ℝ} :
    alohaRateGIB b p κ x = alohaRateLIB b p κ x + alohaGlobalExcess b p x.1 := (rfl)

/-- Support set `Ξ = {(i, j) ∈ ℕ² : j ≤ i ∧ j ≤ κ}` of `(attempts, successes)` pairs in `(MC)`. -/
def AlohaMCSupport (κ : ℕ) : Set (ℕ × ℕ) := {ij : ℕ × ℕ | ij.2 ≤ ij.1 ∧ ij.2 ≤ κ}
theorem alohaMCSupport_def {κ : ℕ} :
    AlohaMCSupport κ = {ij : ℕ × ℕ | ij.2 ≤ ij.1 ∧ ij.2 ≤ κ} := (rfl)
@[simp, grind =] theorem mem_alohaMCSupport_iff {κ : ℕ} {ij : ℕ × ℕ} :
    ij ∈ AlohaMCSupport κ ↔ ij.2 ≤ ij.1 ∧ ij.2 ≤ κ := Iff.rfl
/-- Summary map sending `z : Fin κ → ℕ` to `(∑ c, z c, #{c : z c = 1}) ∈ AlohaMCSupport κ`. -/
def alohaMCChannelSummary {κ : ℕ} (z : Fin κ → ℕ) : AlohaMCSupport κ :=
  ⟨(∑ c : Fin κ, z c, (Finset.univ.filter fun c : Fin κ ↦ z c = 1).card), by
    refine ⟨?_, (Finset.card_filter_le _ _).trans_eq (Finset.card_fin κ)⟩
    rw [Finset.card_filter]; change (∑ c : Fin κ, if z c = 1 then (1 : ℕ) else 0) ≤ ∑ c : Fin κ, z c
    exact Finset.sum_le_sum fun c _ ↦ by by_cases h : z c = 1 <;> simp [h]⟩
theorem alohaMCChannelSummary_def {κ : ℕ} {z : Fin κ → ℕ} : (alohaMCChannelSummary z : ℕ × ℕ) =
    (∑ c : Fin κ, z c, (Finset.univ.filter fun c : Fin κ ↦ z c = 1).card) := (rfl)
@[simp, grind =] theorem alohaMCChannelSummary_coe_fst {κ : ℕ} (z : Fin κ → ℕ) :
    (alohaMCChannelSummary z).1.1 = ∑ c : Fin κ, z c := (rfl)
@[simp, grind =] theorem alohaMCChannelSummary_coe_snd {κ : ℕ} (z : Fin κ → ℕ) :
    (alohaMCChannelSummary z).1.2 = (Finset.univ.filter fun c : Fin κ ↦ z c = 1).card := (rfl)
/-- Reference probability measure `M` on `AlohaMCSupport κ` induced by `Poi(b p / κ)^{⊗ κ}`. -/
def alohaMCRefMeasure (b p : ℝ) (κ : ℕ) : Measure (AlohaMCSupport κ) :=
  (Measure.pi fun _ : Fin κ ↦ poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))).map
    alohaMCChannelSummary
theorem alohaMCRefMeasure_def {b p : ℝ} {κ : ℕ} : alohaMCRefMeasure b p κ =
    (Measure.pi fun _ : Fin κ ↦ poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))).map
      alohaMCChannelSummary := (rfl)
/-- `alohaMCRefMeasure b p κ` is a probability measure. -/
instance instIsProbabilityMeasureAlohaMCRefMeasure (b p : ℝ) (κ : ℕ) :
    IsProbabilityMeasure (alohaMCRefMeasure b p κ) := by rw [alohaMCRefMeasure_def]; infer_instance
@[simp, grind =] theorem alohaMCRefMeasure_singleton (b p : ℝ) (κ : ℕ) (ij : AlohaMCSupport κ) :
    alohaMCRefMeasure b p κ {ij} =
      (Measure.pi fun _ : Fin κ ↦ poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))
        {z : Fin κ → ℕ | ∑ c : Fin κ, z c = ij.1.1 ∧
          (Finset.univ.filter fun c : Fin κ ↦ z c = 1).card = ij.1.2} := by
  rw [alohaMCRefMeasure_def,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton ij)]
  congr 1; ext z; simp [Subtype.ext_iff, Prod.ext_iff]

/-- Moment constraint `∑_{(i,j) ∈ Ξ} ν(i,j) (i, j) = x` on `ν ∈ M₁(Ξ)` for `(L, MC)`. -/
def HasAlohaMCMoments {κ : ℕ} (ν : ProbabilityMeasure (AlohaMCSupport κ)) (x : ℝ × ℝ) : Prop :=
  Integrable (fun ij : AlohaMCSupport κ ↦ (ij.1.1 : ℝ)) (ν : Measure _) ∧
    ∫ ij : AlohaMCSupport κ, (ij.1.1 : ℝ) ∂(ν : Measure _) = x.1 ∧
    ∫ ij : AlohaMCSupport κ, (ij.1.2 : ℝ) ∂(ν : Measure _) = x.2
theorem hasAlohaMCMoments_def {κ : ℕ} {ν : ProbabilityMeasure (AlohaMCSupport κ)} {x : ℝ × ℝ} :
    HasAlohaMCMoments ν x = (Integrable (fun ij : AlohaMCSupport κ ↦ (ij.1.1 : ℝ)) (ν : Measure _) ∧
      ∫ ij : AlohaMCSupport κ, (ij.1.1 : ℝ) ∂(ν : Measure _) = x.1 ∧
      ∫ ij : AlohaMCSupport κ, (ij.1.2 : ℝ) ∂(ν : Measure _) = x.2) := (rfl)
@[simp, grind =] theorem hasAlohaMCMoments_iff {κ : ℕ} {ν : ProbabilityMeasure (AlohaMCSupport κ)}
    {x : ℝ × ℝ} : HasAlohaMCMoments ν x ↔
      Integrable (fun ij : AlohaMCSupport κ ↦ (ij.1.1 : ℝ)) (ν : Measure _) ∧
        ∫ ij : AlohaMCSupport κ, (ij.1.1 : ℝ) ∂(ν : Measure _) = x.1 ∧
        ∫ ij : AlohaMCSupport κ, (ij.1.2 : ℝ) ∂(ν : Measure _) = x.2 := Iff.rfl
/-- Large-deviation rate function `I_{L,MC}(a, s)` for protocol `(L, MC)`. -/
def alohaRateLMC (b p : ℝ) (κ : ℕ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ⨅ (ν : ProbabilityMeasure (AlohaMCSupport κ)) (_ : HasAlohaMCMoments ν x),
    klDiv (ν : Measure _) (alohaMCRefMeasure b p κ)
theorem alohaRateLMC_def {b p : ℝ} {κ : ℕ} {x : ℝ × ℝ} : alohaRateLMC b p κ x =
    ⨅ (ν : ProbabilityMeasure (AlohaMCSupport κ)) (_ : HasAlohaMCMoments ν x),
      klDiv (ν : Measure _) (alohaMCRefMeasure b p κ) := (rfl)

/-- Single-channel moment constraint `∫ g dμ = a / κ ∧ μ({1}) = s / κ` on `μ ∈ M₁(ℕ)`. -/
def HasAlohaSingleChannelMoments (κ : ℕ) (μ : ProbabilityMeasure ℕ) (x : ℝ × ℝ) : Prop :=
  Integrable (fun g : ℕ ↦ (g : ℝ)) (μ : Measure ℕ) ∧
    ∫ g : ℕ, (g : ℝ) ∂(μ : Measure ℕ) = x.1 / (κ : ℝ) ∧ (μ : Measure ℕ).real {1} = x.2 / (κ : ℝ)
theorem hasAlohaSingleChannelMoments_def {κ : ℕ} {μ : ProbabilityMeasure ℕ} {x : ℝ × ℝ} :
    HasAlohaSingleChannelMoments κ μ x = (Integrable (fun g : ℕ ↦ (g : ℝ)) (μ : Measure ℕ) ∧
      ∫ g : ℕ, (g : ℝ) ∂(μ : Measure ℕ) = x.1 / (κ : ℝ) ∧
      (μ : Measure ℕ).real {1} = x.2 / (κ : ℝ)) := (rfl)
@[simp, grind =] theorem hasAlohaSingleChannelMoments_iff {κ : ℕ} {μ : ProbabilityMeasure ℕ}
    {x : ℝ × ℝ} : HasAlohaSingleChannelMoments κ μ x ↔
      Integrable (fun g : ℕ ↦ (g : ℝ)) (μ : Measure ℕ) ∧
        ∫ g : ℕ, (g : ℝ) ∂(μ : Measure ℕ) = x.1 / (κ : ℝ) ∧
        (μ : Measure ℕ).real {1} = x.2 / (κ : ℝ) := Iff.rfl
/-- Large-deviation rate function `I_{G,MC}(a, s)` for protocol `(G, MC)`. -/
def alohaRateGMC (b p : ℝ) (κ : ℕ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  (κ : ℝ≥0∞) * (⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
    klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))) +
    alohaGlobalExcess b p x.1
theorem alohaRateGMC_def {b p : ℝ} {κ : ℕ} {x : ℝ × ℝ} : alohaRateGMC b p κ x =
    (κ : ℝ≥0∞) * (⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))) +
      alohaGlobalExcess b p x.1 := (rfl)

/-- Asymptotic per-slot attempt rate `a(p) = p b` across all four protocols. -/
def alohaAttemptRate (b p : ℝ) : ℝ := p * b
@[grind =] theorem alohaAttemptRate_def {b p : ℝ} : alohaAttemptRate b p = p * b := (rfl)
/-- Asymptotic per-slot throughput `s_{IB}(p, κ) = e^{-b p} ∑_{i=0}^κ i (b p)^i / i!` in `(IB)`. -/
def alohaThroughputIB (b p : ℝ) (κ : ℕ) : ℝ :=
  Real.exp (-(b * p)) * ∑ i ∈ Finset.Iic κ, (i : ℝ) * (b * p) ^ i / (i.factorial : ℝ)
theorem alohaThroughputIB_def {b p : ℝ} {κ : ℕ} : alohaThroughputIB b p κ =
    Real.exp (-(b * p)) * ∑ i ∈ Finset.Iic κ, (i : ℝ) * (b * p) ^ i / (i.factorial : ℝ) := (rfl)
/-- Asymptotic successful-slot rate `r_{IB}(p, κ) = e^{-b p} ∑_{i=0}^κ (b p)^i / i!` in `(IB)`. -/
def alohaSlotSuccessRateIB (b p : ℝ) (κ : ℕ) : ℝ :=
  Real.exp (-(b * p)) * ∑ i ∈ Finset.Iic κ, (b * p) ^ i / (i.factorial : ℝ)
theorem alohaSlotSuccessRateIB_def {b p : ℝ} {κ : ℕ} : alohaSlotSuccessRateIB b p κ =
    Real.exp (-(b * p)) * ∑ i ∈ Finset.Iic κ, (b * p) ^ i / (i.factorial : ℝ) := (rfl)
/-- Asymptotic per-slot throughput `s_{MC}(p, κ) = p b e^{-b p / κ}` in `(MC)`. -/
def alohaThroughputMC (b p : ℝ) (κ : ℕ) : ℝ := p * b * Real.exp (-(b * p / (κ : ℝ)))
theorem alohaThroughputMC_def {b p : ℝ} {κ : ℕ} :
    alohaThroughputMC b p κ = p * b * Real.exp (-(b * p / (κ : ℝ))) := (rfl)

/-- Shifted-index identity `s_{IB}(p, κ) = b p e^{-b p} ∑_{i=0}^{κ-1} (b p)^i / i!` for `1 ≤ κ`. -/
theorem alohaThroughputIB_eq_mul_sum_range (b p : ℝ) {κ : ℕ} (hκ : 1 ≤ κ) :
    alohaThroughputIB b p κ =
      b * p * Real.exp (-(b * p)) * ∑ i ∈ Finset.range κ, (b * p) ^ i / (i.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hκ)
  rw [alohaThroughputIB_def, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
  have hsum : (∑ k ∈ Finset.range (m + 1),
      ((k + 1 : ℕ) : ℝ) * (b * p) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
      (b * p) * ∑ k ∈ Finset.range (m + 1), (b * p) ^ k / (k.factorial : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.factorial_succ, pow_succ', Nat.cast_mul]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k); field_simp
  rw [hsum]; ring

/-- For `0 ≤ b, p`, `alohaThroughputIB b p κ` equals `𝔼_{Poi(b p)}[X 1_{X ≤ κ}]`. -/
theorem alohaThroughputIB_eq_integral_poisson {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) :
    alohaThroughputIB b p κ =
      ∫ k : ℕ, (if k ≤ κ then (k : ℝ) else 0) ∂poissonMeasure (Real.toNNReal (b * p)) := by
  rw [← sum_Iic_mul_measureReal_singleton_eq_integral, alohaThroughputIB_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (mul_nonneg hb hp)]; ring

/-- For `0 ≤ b, p`, `alohaSlotSuccessRateIB b p κ` equals `Poi(b p)([0, κ])`. -/
theorem alohaSlotSuccessRateIB_eq_poisson_Iic {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (κ : ℕ) :
    alohaSlotSuccessRateIB b p κ = (poissonMeasure (Real.toNNReal (b * p))).real (Set.Iic κ) := by
  rw [← sum_Iic_measureReal_singleton_eq_Iic, alohaSlotSuccessRateIB_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (mul_nonneg hb hp), mul_div_assoc]

end Papers.arxiv_2301_08180
