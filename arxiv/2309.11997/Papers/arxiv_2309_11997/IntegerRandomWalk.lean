module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Drissi, "A New cryptanalysis model
   based on random and quantum walks", arXiv:2309.11997, https://arxiv.org/abs/2309.11997.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_11997/README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Classical Random Walk on `ℤ` (Section II.1)

Formalization of Section II.1 (Lemmas 1–4 and Lemma 6) of Ahmed Drissi,
*A New cryptanalysis model based on random and quantum walks* (`arXiv:2309.11997`).

## Main definitions

- `Papers.arxiv_2309_11997.fairProb`: the fair step probability `p = 1 / 2` in `[0, 1]`.
- `Papers.arxiv_2309_11997.symmWalkKernel`: the symmetric nearest-neighbor transition kernel
  `TauCeti.Probability.integerWalk fairProb` on `ℤ`.
- `Papers.arxiv_2309_11997.symmWalkLaw`: the canonical path law on `ℕ → ℤ` with transition kernel
  `symmWalkKernel`.
- `Papers.arxiv_2309_11997.walkTransitionMatrix`: the explicit entrywise transition probability
  `P i j = 1 / 2` for `j = i ± 1` and `0` otherwise.
- `Papers.arxiv_2309_11997.partialSumWalk`: the partial sum process `S_n = ∑_{i < n} X_i`.

## Main results

- `Papers.arxiv_2309_11997.lemma1_symmWalk_prob` and `lemma1_partialSumWalk_prob`:
  Lemma 1, the exact parity-binomial distribution of `S_n` (and its general-`p` form via
  `B_i = (X_i + 1) / 2`).
- `Papers.arxiv_2309_11997.lemma2_symmWalk_hasLaw_binomial`, `lemma2_symmWalk_expectation`,
  `lemma2_symmWalk_variance`, and `lemma2_symmWalk_stdDev`:
  Lemma 2, affine binomial law, mean `0`, variance `n`, and standard deviation `√n`.
- `Papers.arxiv_2309_11997.lemma3_partialSumWalk_hasLaw_markovChain`,
  `lemma3_symmWalk_isMarkovChain`, and `lemma3_symmWalk_transition_condProb`:
  Lemma 3, homogeneous Markov chain property and explicit conditional transition probabilities.
- `Papers.arxiv_2309_11997.lemma4_dirac_zero_not_invariant`, `lemma4_no_prob_invariant`,
  `lemma4_one_step_evolution`, and `lemma4_n_step_evolution`:
  Lemma 4, refuting the literal invariant-distribution typo `μ₀ P = μ₀` (no probability measure on
  `ℤ` is invariant for the symmetric walk) and proving the sharp one-step (`μ₀ P = μ₁`) and
  `n`-step (`μ₀ P^n = μₙ`) Chapman–Kolmogorov equations.
- `Papers.arxiv_2309_11997.lemma6_symmWalk_irreducible`:
  Lemma 6, irreducibility of the symmetric random walk on `ℤ` (proved for all `0 < p < 1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2309_11997

/-- The fair step probability `p = 1 / 2` in the unit interval `[0, 1]`. -/
def fairProb : unitInterval :=
  ⟨1 / 2, by constructor <;> norm_num⟩

/-- The real value of `fairProb` is `1 / 2`. -/
@[simp]
theorem fairProb_coe : (fairProb : ℝ) = 1 / 2 := by rfl

/-- The symmetric nearest-neighbor random walk transition kernel on `ℤ`,
reusing `TauCeti.Probability.integerWalk`. -/
abbrev symmWalkKernel : Kernel ℤ ℤ :=
  TauCeti.Probability.integerWalk fairProb

/-- The canonical Markov chain path measure on `ℕ → ℤ` for the symmetric random walk on `ℤ`
starting from initial distribution `ν`. -/
abbrev symmWalkLaw (ν : Measure ℤ) : Measure (ℕ → ℤ) :=
  TauCeti.Probability.markovChainLaw ν symmWalkKernel

/-- Entrywise transition probability `P_{ij}` of the symmetric random walk on `ℤ`:
`1 / 2` when `j = i ± 1`, and `0` otherwise. -/
def walkTransitionMatrix (i j : ℤ) : ℝ :=
  if j = i + 1 ∨ j = i - 1 then 1 / 2 else 0

/-- The partial sum random walk `S_n(ω) = ∑_{i < n} X_i(ω)` on `ℤ`. -/
def partialSumWalk {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  ∑ i ∈ Finset.range n, X i ω

@[simp]
theorem partialSumWalk_zero {Ω : Type*} (X : ℕ → Ω → ℤ) (ω : Ω) :
    partialSumWalk X 0 ω = 0 := by
  simp [partialSumWalk]

@[simp]
theorem partialSumWalk_succ {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    partialSumWalk X (n + 1) ω = partialSumWalk X n ω + X n ω := by
  simp [partialSumWalk, Finset.sum_range_succ]

/-- The transition kernel `symmWalkKernel` agrees entrywise with `walkTransitionMatrix`. -/
theorem symmWalkKernel_apply_singleton (i j : ℤ) :
    symmWalkKernel i {j} = ENNReal.ofReal (walkTransitionMatrix i j) := by
  unfold walkTransitionMatrix symmWalkKernel
  by_cases h1 : j = i + 1
  · subst h1
    simp [TauCeti.Probability.integerWalk_apply_add_one]
  · by_cases h2 : j = i - 1
    · subst h2
      have hne : i - 1 ≠ i + 1 := by omega
      simp only [hne, or_true, ↓reduceIte, TauCeti.Probability.integerWalk_apply_sub_one,
        fairProb_coe]
      congr 1
      norm_num
    · simp only [h1, h2, or_self, ↓reduceIte, ENNReal.ofReal_zero]
      rw [TauCeti.Probability.integerWalk_apply,
        bernoulliMeasure_apply_of_notMem_of_notMem fairProb (measurableSet_singleton j)
          (by simpa [eq_comm] using h1) (by simpa [eq_comm] using h2)]

/-- Real-valued single-step transition probability of `symmWalkKernel`. -/
theorem symmWalkKernel_real_apply_singleton (i j : ℤ) :
    (symmWalkKernel i).real {j} = walkTransitionMatrix i j := by
  rw [Measure.real, symmWalkKernel_apply_singleton, ENNReal.toReal_ofReal]
  unfold walkTransitionMatrix
  split_ifs <;> norm_num

/-! ### Lemma 1: Distribution of the random walk on `ℤ` -/

/-- General-`p` distribution of `S_n` started at `0` for `TauCeti.Probability.integerWalk p`,
matching the proof of Lemma 1 (lines 38–42 of `paper.md`). -/
theorem integerWalk_prob_general (p : unitInterval) (n : ℕ) (i : ℤ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
      (TauCeti.Probability.integerWalk p)).real {ω | ω n = i} =
      if Even ((n : ℤ) + i) ∧ -(n : ℤ) ≤ i ∧ i ≤ n then
        (n.choose (((n : ℤ) + i) / 2).toNat : ℝ) *
          (p : ℝ) ^ (((n : ℤ) + i) / 2).toNat *
          (1 - (p : ℝ)) ^ (((n : ℤ) - i) / 2).toNat
      else 0 := by
  have hmeas : (TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
      (TauCeti.Probability.integerWalk p)) {ω | ω n = i} =
      (TauCeti.Probability.integerWalk p ^ n) 0 {i} := by
    rw [Measure.markovChainLaw_setOf_apply_eq_comp,
      Measure.dirac_bind (Kernel.measurable _)]
  rw [Measure.real, hmeas]
  split_ifs with h
  · rcases h with ⟨⟨m, hm⟩, hlo, hhi⟩
    set k : ℕ := (((n : ℤ) + i) / 2).toNat
    have hk_eq : (k : ℤ) = ((n : ℤ) + i) / 2 := Int.toNat_of_nonneg (by omega)
    have hi_eq : i = 0 + 2 * (k : ℤ) - (n : ℤ) := by omega
    have hnk : n - k = (((n : ℤ) - i) / 2).toNat := by omega
    conv_lhs => rw [hi_eq]
    rw [TauCeti.Probability.integerWalk_pow_apply_singleton, hnk]
    rw [ENNReal.toReal_ofReal]
    have hp0 : (0 : ℝ) ≤ p := p.2.1
    have hp1 : (0 : ℝ) ≤ 1 - p := sub_nonneg.mpr p.2.2
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg hp1 _)
  · have hno : ¬ ∃ k : ℕ, k ≤ n ∧ i = 0 + 2 * (k : ℤ) - (n : ℤ) := by
      rintro ⟨k, hkn, rfl⟩
      apply h
      refine ⟨⟨k, by omega⟩, by omega, by omega⟩
    rw [TauCeti.Probability.integerWalk_pow_apply_singleton_eq_zero p n 0 i hno]
    simp

/-- **Lemma 1** (`paper.md`, lines 29–43): Exact distribution of the symmetric random walk `S_n`
on `ℤ` started at `0`. When `n` and `i` have the same parity and `|i| ≤ n`,
`P(S_n = i) = C(n, (n + i) / 2) * (1 / 2)^n`; otherwise `P(S_n = i) = 0`. -/
theorem lemma1_symmWalk_prob (n : ℕ) (i : ℤ) :
    (symmWalkLaw (Measure.dirac 0)).real {ω | ω n = i} =
      if Even ((n : ℤ) + i) ∧ -(n : ℤ) ≤ i ∧ i ≤ n then
        (n.choose (((n : ℤ) + i) / 2).toNat : ℝ) * (1 / 2 : ℝ) ^ n
      else 0 := by
  rw [integerWalk_prob_general]
  split_ifs with h
  · rcases h with ⟨⟨m, hm⟩, hlo, hhi⟩
    have hsum : (((n : ℤ) + i) / 2).toNat + (((n : ℤ) - i) / 2).toNat = n := by omega
    simp only [fairProb_coe]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, mul_assoc, ← pow_add, hsum]
  · rfl

/-- Transformation `B_i = (X_i + 1) / 2` from the proof of Lemma 1: for i.i.d. `±1`-valued
increments `X_i` with `P(X_i = 1) = p`, `Y_n = ∑_{i < n} B_i` has binomial law `Bin(n, p)` and
`S_n = 2 Y_n - n` a.s., hence `S_n` has the affine binomial law `(Bin(n, p)).map (2 · - n)`. -/
theorem partialSumWalk_hasLaw_binomial_affine {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {X : ℕ → Ω → ℤ}
    (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℤ) (-1) p) P) (n : ℕ) :
    HasLaw (partialSumWalk X n)
      ((binomial n p).map (fun k : ℕ ↦ 2 * (k : ℤ) - n)) P := by
  let f : ℤ → ℕ := fun x ↦ ((x + 1) / 2).toNat
  let B : Fin n → Ω → ℕ := fun i ω ↦ f (X i.1 ω)
  have hf_meas : Measurable f := Measurable.of_discrete
  have hB_indep : iIndepFun B P := by
    have hsub : iIndepFun (fun i : Fin n ↦ X i.1) P :=
      hindep.precomp Fin.val_injective
    exact hsub.comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hB_law : ∀ i : Fin n, HasLaw (B i) (bernoulliMeasure (1 : ℕ) 0 p) P := by
    intro i
    have hmap : HasLaw (f ∘ X i.1) ((bernoulliMeasure (1 : ℤ) (-1) p).map f) P :=
      (hasLaw_map (P := bernoulliMeasure (1 : ℤ) (-1) p) hf_meas.aemeasurable).comp (hX i.1)
    have hber : (bernoulliMeasure (1 : ℤ) (-1) p).map f = bernoulliMeasure (1 : ℕ) 0 p := by
      rw [map_bernoulliMeasure]
      rfl
    simpa [B, Function.comp_def, hber] using hmap
  have hY : HasLaw (fun ω ↦ ∑ i : Fin n, B i ω) (binomial n p) P := by
    simpa [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hB_indep hB_law
  have hS_ae : (fun ω ↦ 2 * ((∑ i : Fin n, B i ω : ℕ) : ℤ) - n) =ᵐ[P] partialSumWalk X n := by
    have hae_each : ∀ i : Fin n, ∀ᵐ ω ∂P, X i.1 ω = 1 ∨ X i.1 ω = -1 := by
      intro i
      have hnull : P {ω | ¬ (X i.1 ω = 1 ∨ X i.1 ω = -1)} = 0 := by
        have hpre : {ω | ¬ (X i.1 ω = 1 ∨ X i.1 ω = -1)} =
            X i.1 ⁻¹' ({1, -1} : Set ℤ)ᶜ := by
          ext ω; simp [not_or]
        rw [hpre, ← Measure.map_apply_of_aemeasurable (hX i.1).aemeasurable
          MeasurableSpace.measurableSet_top, (hX i.1).map_eq]
        exact bernoulliMeasure_apply_of_notMem_of_notMem p
          MeasurableSpace.measurableSet_top (by simp) (by simp)
      exact ae_iff.mpr hnull
    have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, X i.1 ω = 1 ∨ X i.1 ω = -1 :=
      ae_all_iff.mpr hae_each
    filter_upwards [hae_all] with ω hω
    have hstep : ∀ i : Fin n, 2 * (B i ω : ℤ) - 1 = X i.1 ω := by
      intro i
      rcases hω i with h1 | h2
      · simp [B, f, h1]
      · simp [B, f, h2]
    calc
      2 * ((∑ i : Fin n, B i ω : ℕ) : ℤ) - (n : ℤ)
          = ∑ i : Fin n, (2 * (B i ω : ℤ) - 1) := by
            simp [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const]
      _ = ∑ i : Fin n, X i.1 ω := Finset.sum_congr rfl fun i _ ↦ hstep i
      _ = partialSumWalk X n ω := by
            rw [partialSumWalk, Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) n]
  have hcomp : HasLaw (fun ω ↦ 2 * ((∑ i : Fin n, B i ω : ℕ) : ℤ) - n)
      ((binomial n p).map (fun k : ℕ ↦ 2 * (k : ℤ) - n)) P :=
    (hasLaw_map (P := binomial n p)
      (Measurable.of_discrete (f := fun k : ℕ ↦ 2 * (k : ℤ) - n)).aemeasurable).comp hY
  exact hcomp.congr hS_ae.symm

/-- **Lemma 1** (i.i.d. partial-sum formulation): for any i.i.d. fair `±1` increments `X_i`,
the distribution of `S_n = ∑_{i < n} X_i` satisfies the exact parity-binomial formula. -/
theorem lemma1_partialSumWalk_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℤ) (-1) fairProb) P) (n : ℕ) (i : ℤ) :
    P.real {ω | partialSumWalk X n ω = i} =
      if Even ((n : ℤ) + i) ∧ -(n : ℤ) ≤ i ∧ i ≤ n then
        (n.choose (((n : ℤ) + i) / 2).toNat : ℝ) * (1 / 2 : ℝ) ^ n
      else 0 := by
  have hlaw := partialSumWalk_hasLaw_binomial_affine hindep hX n
  have hmap_symm : (symmWalkLaw (Measure.dirac 0)).map (fun ω ↦ ω n) =
      (binomial n fairProb).map (fun k : ℕ ↦ 2 * (k : ℤ) - n) := by
    simpa using TauCeti.Probability.integerWalk_markovChainLaw_map_eval fairProb n 0
  have heq : P {ω | partialSumWalk X n ω = i} =
      (symmWalkLaw (Measure.dirac 0)) {ω | ω n = i} := by
    have h1 : P {ω | partialSumWalk X n ω = i} =
        (P.map (partialSumWalk X n)) {i} := by
      rw [Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton i)]
      rfl
    have h2 : (symmWalkLaw (Measure.dirac 0)) {ω | ω n = i} =
        ((symmWalkLaw (Measure.dirac 0)).map (fun ω ↦ ω n)) {i} := by
      rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton i)]
      rfl
    rw [h1, h2, hlaw.map_eq, hmap_symm]
  rw [Measure.real, heq, ← Measure.real]
  exact lemma1_symmWalk_prob n i

/-! ### Lemma 2: Binomial law, expected value `0`, variance `n`, standard deviation `√n` -/

/-- **Lemma 2 (law)** (`paper.md`, lines 44–45): `S_n` is distributed as the affine image
`k ↦ 2 k - n` of `Bin(n, 1 / 2)`. -/
theorem lemma2_symmWalk_hasLaw_binomial (n : ℕ) :
    HasLaw (fun ω : ℕ → ℤ ↦ ω n)
      ((binomial n fairProb).map (fun k : ℕ ↦ 2 * (k : ℤ) - n))
      (symmWalkLaw (Measure.dirac 0)) := by
  refine ⟨(measurable_pi_apply n).aemeasurable, ?_⟩
  simpa using TauCeti.Probability.integerWalk_markovChainLaw_map_eval fairProb n 0

/-- Helper: expectation of any random variable with affine symmetric binomial law is `0`. -/
theorem lemma2_expectation_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℤ} {n : ℕ}
    (hS : HasLaw S ((binomial n fairProb).map (fun k : ℕ ↦ 2 * (k : ℤ) - n)) P) :
    ∫ ω, (S ω : ℝ) ∂P = 0 := by
  have hcast_meas : Measurable (fun x : ℤ ↦ (x : ℝ)) := Measurable.of_discrete
  rw [← integral_map hS.aemeasurable hcast_meas.aestronglyMeasurable, hS.map_eq,
    integral_map Measurable.of_discrete.aemeasurable hcast_meas.aestronglyMeasurable]
  have hcast_bin : HasLaw (fun k : ℕ ↦ (k : ℝ)) Bin(ℝ, n, fairProb) (binomial n fairProb) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hint_k : ∫ k : ℕ, (k : ℝ) ∂binomial n fairProb = (1 / 2 : ℝ) * n := by
    simpa [fairProb_coe] using integral_of_hasLaw_binomial hcast_bin
  have hintegrable : Integrable (fun k : ℕ ↦ (k : ℝ)) (binomial n fairProb) :=
    integrable_binomial (fun k : ℕ ↦ (k : ℝ))
  have hsub : ∫ k : ℕ, ((2 * (k : ℤ) - n : ℤ) : ℝ) ∂binomial n fairProb =
      2 * (∫ k : ℕ, (k : ℝ) ∂binomial n fairProb) - (n : ℝ) := by
    have hfun : (fun k : ℕ ↦ ((2 * (k : ℤ) - n : ℤ) : ℝ)) =
        fun k : ℕ ↦ 2 * (k : ℝ) - (n : ℝ) := by
      ext k; push_cast; ring
    rw [hfun, integral_sub (hintegrable.const_mul 2) (integrable_const (n : ℝ)),
      integral_const_mul, integral_const]
    simp
  rw [hsub, hint_k]
  ring

/-- Helper: variance of any random variable with affine symmetric binomial law is `n`. -/
theorem lemma2_variance_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℤ} {n : ℕ}
    (hS : HasLaw S ((binomial n fairProb).map (fun k : ℕ ↦ 2 * (k : ℤ) - n)) P) :
    variance (fun ω ↦ (S ω : ℝ)) P = n := by
  have hcast_meas : Measurable (fun x : ℤ ↦ (x : ℝ)) := Measurable.of_discrete
  have hS_real : AEMeasurable (fun ω ↦ (S ω : ℝ)) P :=
    hcast_meas.comp_aemeasurable hS.aemeasurable
  have hmean : ∫ ω, (S ω : ℝ) ∂P = 0 := lemma2_expectation_of_hasLaw hS
  rw [variance_of_integral_eq_zero hS_real hmean]
  have hsq_meas : Measurable (fun x : ℤ ↦ ((x : ℝ)) ^ 2) := Measurable.of_discrete
  rw [← integral_map hS.aemeasurable hsq_meas.aestronglyMeasurable, hS.map_eq,
    integral_map Measurable.of_discrete.aemeasurable hsq_meas.aestronglyMeasurable]
  have hcast_bin : HasLaw (fun k : ℕ ↦ (k : ℝ)) Bin(ℝ, n, fairProb) (binomial n fairProb) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hint_k : ∫ k : ℕ, (k : ℝ) ∂binomial n fairProb = (1 / 2 : ℝ) * n := by
    simpa [fairProb_coe] using integral_of_hasLaw_binomial hcast_bin
  have hint_sq : ∫ k : ℕ, (k : ℝ) ^ 2 ∂binomial n fairProb =
      (1 / 2 : ℝ) * (1 - 1 / 2) * n + ((1 / 2 : ℝ) * n) ^ 2 := by
    have h := TauCeti.Probability.integral_sq_id_map_cast_binomial n fairProb
    rw [integral_map Measurable.of_discrete.aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable] at h
    simpa [fairProb_coe] using h
  have hfun : (fun k : ℕ ↦ (((2 * (k : ℤ) - n : ℤ) : ℝ)) ^ 2) =
      fun k : ℕ ↦ (4 * (k : ℝ) ^ 2 - 4 * (n : ℝ) * (k : ℝ)) + (n : ℝ) ^ 2 := by
    ext k; push_cast; ring
  rw [hfun]
  have h1 : Integrable (fun k : ℕ ↦ 4 * (k : ℝ) ^ 2) (binomial n fairProb) :=
    (integrable_binomial (fun k : ℕ ↦ (k : ℝ) ^ 2)).const_mul 4
  have h2 : Integrable (fun k : ℕ ↦ 4 * (n : ℝ) * (k : ℝ)) (binomial n fairProb) := by
    simpa [mul_assoc] using
      (integrable_binomial (fun k : ℕ ↦ (k : ℝ))).const_mul (4 * (n : ℝ))
  have h12 : Integrable (fun k : ℕ ↦ 4 * (k : ℝ) ^ 2 - 4 * (n : ℝ) * (k : ℝ))
      (binomial n fairProb) := h1.sub h2
  rw [integral_add h12 (integrable_const _), integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const, hint_sq, hint_k]
  simp only [probReal_univ, one_smul]
  ring

/-- **Lemma 2 (expectation)** (`paper.md`, lines 44–45): `E(S_n) = 0`. -/
theorem lemma2_symmWalk_expectation (n : ℕ) :
    ∫ ω, (ω n : ℝ) ∂(symmWalkLaw (Measure.dirac 0)) = 0 :=
  lemma2_expectation_of_hasLaw (lemma2_symmWalk_hasLaw_binomial n)

/-- **Lemma 2 (variance)** (`paper.md`, lines 44–45): `Var(S_n) = n`. -/
theorem lemma2_symmWalk_variance (n : ℕ) :
    variance (fun ω ↦ (ω n : ℝ)) (symmWalkLaw (Measure.dirac 0)) = n :=
  lemma2_variance_of_hasLaw (lemma2_symmWalk_hasLaw_binomial n)

/-- **Lemma 2 (standard deviation)** (`paper.md`, lines 44–45): `√Var(S_n) = √n`. -/
theorem lemma2_symmWalk_stdDev (n : ℕ) :
    Real.sqrt (variance (fun ω ↦ (ω n : ℝ)) (symmWalkLaw (Measure.dirac 0))) = Real.sqrt n := by
  rw [lemma2_symmWalk_variance]

/-! ### Lemma 3: Homogeneous Markov chain property and transition probabilities -/

/-- **Lemma 3 (path law from i.i.d. increments)** (`paper.md`, lines 46–65):
For any i.i.d. `±1` step sequence `(X_i)` with parameter `p`, the partial sum walk
`S_n = ∑_{i < n} X_i` has the canonical homogeneous Markov chain path law
`markovChainLaw (Measure.dirac 0) (integerWalk p)`. -/
theorem lemma3_partialSumWalk_hasLaw_markovChain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {X : ℕ → Ω → ℤ}
    (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℤ) (-1) p) P) :
    HasLaw (fun ω n ↦ partialSumWalk X n ω)
      (TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
        (TauCeti.Probability.integerWalk p)) P := by
  have hS_aem : ∀ n, AEMeasurable (partialSumWalk X n) P := by
    intro n
    induction n with
    | zero =>
      have : partialSumWalk X 0 = fun _ ↦ (0 : ℤ) := by ext ω; simp
      rw [this]; exact aemeasurable_const
    | succ n ih =>
      have : partialSumWalk X (n + 1) = fun ω ↦ partialSumWalk X n ω + X n ω := by
        ext ω; simp
      rw [this]
      exact (Measurable.of_discrete (f := fun q : ℤ × ℤ ↦ q.1 + q.2)).comp_aemeasurable
        (ih.prodMk (hX n).aemeasurable)
  rw [TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
    (Measure.dirac (0 : ℤ)) (TauCeti.Probability.integerWalk p) hS_aem]
  intro n w
  rw [TauCeti.Probability.prefixLaw_singleton_eq_measure hS_aem w]
  by_cases hw0 : w 0 = 0
  · rw [hw0, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℤ))]
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, one_mul]
    have hset : {ω | ∀ i : Fin (n + 1), partialSumWalk X i.1 ω = w i} =
        ⋂ i ∈ (Finset.univ : Finset (Fin n)),
          (X i.1) ⁻¹' ({w i.succ - w i.castSucc} : Set ℤ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, forall_const,
        Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h i
        have h1 := h i.castSucc
        have h2 := h i.succ
        simp only [Fin.val_succ, partialSumWalk_succ] at h2
        simp only [Fin.val_castSucc] at h1
        omega
      · intro h i
        rcases i with ⟨k, hk⟩
        induction k with
        | zero => simpa using hw0.symm
        | succ k ih =>
          have hprev := ih (Nat.lt_of_succ_lt hk)
          have hstep := h ⟨k, Nat.lt_of_succ_lt_succ hk⟩
          simp only [Fin.succ_mk, Fin.castSucc_mk] at hstep
          rw [partialSumWalk_succ, hprev, hstep]
          ring
    rw [hset]
    have hsub_indep : iIndepFun (fun i : Fin n ↦ X i.1) P :=
      hindep.precomp Fin.val_injective
    have hmeas_sets : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        MeasurableSet[MeasurableSpace.comap (X i.1) inferInstance]
          ((X i.1) ⁻¹' ({w i.succ - w i.castSucc} : Set ℤ)) :=
      fun i _ ↦ ⟨{w i.succ - w i.castSucc}, measurableSet_singleton _, rfl⟩
    rw [hsub_indep.meas_biInter hmeas_sets]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply_of_aemeasurable (hX i.1).aemeasurable (measurableSet_singleton _),
      (hX i.1).map_eq, TauCeti.Probability.integerWalk_apply]
    have hshift : bernoulliMeasure (w i.castSucc + 1) (w i.castSucc - 1) p =
        (bernoulliMeasure (1 : ℤ) (-1) p).map (fun z : ℤ ↦ w i.castSucc + z) := by
      rw [map_bernoulliMeasure, sub_eq_add_neg]
    rw [hshift, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  · have hempty : {ω | ∀ i : Fin (n + 1), partialSumWalk X i.1 ω = w i} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have h0 := h 0
      simp only [Fin.val_zero, partialSumWalk_zero] at h0
      exact hw0 h0.symm
    have hdirac : (Measure.dirac (0 : ℤ)) {w 0} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simpa [eq_comm] using hw0)]
    rw [hempty, measure_empty, hdirac, zero_mul]

/-- **Lemma 3 (filtered Markov property)**: the canonical symmetric walk path law satisfies
`TauCeti.Probability.IsMarkovChain` with homogeneous transition kernel `symmWalkKernel`. -/
theorem lemma3_symmWalk_isMarkovChain (ν : Measure ℤ) [IsFiniteMeasure ν] :
    TauCeti.Probability.IsMarkovChain Filtration.piLE (fun n (ω : ℕ → ℤ) ↦ ω n)
      symmWalkKernel (symmWalkLaw ν) :=
  TauCeti.Probability.isMarkovChain_markovChainLaw ν symmWalkKernel

/-- **Lemma 3 (conditional transition probabilities)** (`paper.md`, lines 51–65):
Whenever `P(S_n = i) > 0`, the conditional probability `P(S_{n+1} = j | S_n = i)` equals
`1 / 2` if `j = i ± 1` and `0` otherwise. -/
theorem lemma3_symmWalk_transition_condProb (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n : ℕ) (i j : ℤ) (hpos : symmWalkLaw ν {ω | ω n = i} ≠ 0) :
    ((symmWalkLaw ν)[{ω | ω (n + 1) = j} | {ω | ω n = i}]).toReal =
      walkTransitionMatrix i j := by
  have hB : MeasurableSet[Filtration.piLE n] {ω : ℕ → ℤ | ω n = i} := by
    have hm : Measurable[Filtration.piLE n] (fun ω : ℕ → ℤ ↦ ω n) :=
      Filtration.adapted_piLE n
    exact hm (measurableSet_singleton i)
  have hBm : MeasurableSet {ω : ℕ → ℤ | ω n = i} :=
    Filtration.le Filtration.piLE n _ hB
  rw [ProbabilityTheory.cond_apply hBm]
  have hinter : symmWalkLaw ν ({ω | ω n = i} ∩ {ω | ω (n + 1) = j}) =
      symmWalkLaw ν {ω | ω n = i} * symmWalkKernel i {j} := by
    have hstep := Measure.markovChainLaw_inter_preimage_eval_succ (ν := ν) (κ := symmWalkKernel)
      n hB (measurableSet_singleton j)
    have hpre : ({ω : ℕ → ℤ | ω n = i} ∩ (fun ω : ℕ → ℤ ↦ ω (n + 1)) ⁻¹' {j}) =
        ({ω | ω n = i} ∩ {ω | ω (n + 1) = j}) := rfl
    rw [← hpre, hstep]
    have hcongr : ∫⁻ ω in {ω : ℕ → ℤ | ω n = i}, symmWalkKernel (ω n) {j} ∂symmWalkLaw ν =
        ∫⁻ _ in {ω : ℕ → ℤ | ω n = i}, symmWalkKernel i {j} ∂symmWalkLaw ν := by
      refine setLIntegral_congr_fun hBm (fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq] at hω
      rw [hω]
    rw [hcongr, setLIntegral_const, mul_comm]
  rw [hinter, ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul,
    symmWalkKernel_apply_singleton, ENNReal.toReal_ofReal]
  unfold walkTransitionMatrix
  split_ifs <;> norm_num

/-! ### Lemma 4: Counterexample to literal `μ₀ P = μ₀` and repaired Chapman–Kolmogorov equations -/

/-- **Lemma 4 (counterexample to literal first equation)** (`paper.md`, lines 80–83):
For the symmetric walk started at `0`, `(μ₀ P) ≠ μ₀` because `(μ₀ P) {0} = 0 ≠ 1 = μ₀ {0}`. -/
theorem lemma4_dirac_zero_not_invariant :
    symmWalkKernel ∘ₘ Measure.dirac (0 : ℤ) ≠ Measure.dirac (0 : ℤ) := by
  intro h
  have h0 := congrArg (fun μ : Measure ℤ ↦ μ {0}) h
  rw [Measure.dirac_bind symmWalkKernel.measurable, symmWalkKernel_apply_singleton] at h0
  simp [walkTransitionMatrix] at h0

/-- **Lemma 4 (stronger impossibility)**: no probability distribution `ν` on `ℤ` is invariant
under the symmetric random walk kernel (`ν P = ν` has no probability solution on `ℤ`). -/
theorem lemma4_no_prob_invariant (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    ¬ symmWalkKernel.Invariant ν := by
  intro hinv
  have hrecur : ∀ k : ℤ, ν.real {k} = (ν.real {k - 1} + ν.real {k + 1}) / 2 := by
    intro k
    have h1 : (symmWalkKernel ∘ₘ ν) {k} = ν {k} := by rw [hinv]
    have h2 : (symmWalkKernel ∘ₘ ν) {k} = ∫⁻ x, symmWalkKernel x {k} ∂ν :=
      Measure.bind_apply (measurableSet_singleton k) symmWalkKernel.aemeasurable
    have hsplit : ∫⁻ x, symmWalkKernel x {k} ∂ν =
        (ENNReal.ofReal (1 / 2)) * ν {k - 1} + (ENNReal.ofReal (1 / 2)) * ν {k + 1} := by
      have hfun : ∀ x : ℤ, symmWalkKernel x {k} =
          ({k - 1} : Set ℤ).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) x +
          ({k + 1} : Set ℤ).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) x := by
        intro x
        rw [symmWalkKernel_apply_singleton]
        unfold walkTransitionMatrix
        simp only [Set.indicator_apply, Set.mem_singleton_iff]
        by_cases hx1 : x = k - 1
        · subst hx1
          have hne : k - 1 ≠ k + 1 := by omega
          simp [hne]
        · by_cases hx2 : x = k + 1
          · subst hx2
            have hne : k + 1 ≠ k - 1 := by omega
            simp [hne]
          · have hnot : ¬ (k = x + 1 ∨ k = x - 1) := by omega
            simp [hnot, hx1, hx2]
      simp_rw [hfun]
      rw [lintegral_add_left (measurable_const.indicator (measurableSet_singleton _)),
        lintegral_indicator_const (measurableSet_singleton _),
        lintegral_indicator_const (measurableSet_singleton _)]
    rw [hsplit] at h2
    have h3 : ν {k} = ENNReal.ofReal (1 / 2) * ν {k - 1} + ENNReal.ofReal (1 / 2) * ν {k + 1} :=
      h1.symm.trans h2
    have hreal := congrArg ENNReal.toReal h3
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hreal
    change ν.real {k} = 1 / 2 * ν.real {k - 1} + 1 / 2 * ν.real {k + 1} at hreal
    linarith
  -- The weights `a k = ν.real {k}` are summable with sum `1`, hence attain a positive maximum.
  have hsum : HasSum (fun k : ℤ ↦ ν.real {k}) 1 := by
    have htsum : ∑' k : ℤ, ν {k} = 1 := by
      have hu : (⋃ k : ℤ, ({k} : Set ℤ)) = Set.univ := by ext x; simp
      rw [← measure_iUnion (fun i j hij ↦ by simp [hij]) (fun _ ↦ measurableSet_singleton _),
        hu, measure_univ]
    have hne : ∀ k : ℤ, ν {k} ≠ ⊤ := fun k ↦ measure_ne_top ν {k}
    have h1 := ENNReal.hasSum_toReal (f := fun k : ℤ ↦ ν {k})
      (by rw [htsum]; exact ENNReal.one_ne_top)
    rw [← ENNReal.tsum_toReal_eq hne, htsum, ENNReal.toReal_one] at h1
    simpa [Measure.real] using h1
  have hex : ∃ k₀ : ℤ, 0 < ν.real {k₀} := by
    by_contra hall
    push Not at hall
    have hzero : ∀ k : ℤ, ν.real {k} = 0 := fun k ↦
      le_antisymm (hall k) measureReal_nonneg
    have hsum0 : HasSum (fun _ : ℤ ↦ (0 : ℝ)) 1 := hsum.congr_fun fun k ↦ (hzero k).symm
    have heq01 : (1 : ℝ) = 0 := hsum0.unique hasSum_zero
    norm_num at heq01
  rcases hex with ⟨k₁, hk₁⟩
  -- Only finitely many `k` have `ν.real {k} ≥ ν.real {k₁}`, so a global maximum exists.
  have htend : Tendsto (fun k : ℤ ↦ ν.real {k}) cofinite (𝓝 0) :=
    hsum.summable.tendsto_cofinite_zero
  have hfin : {k : ℤ | ν.real {k₁} ≤ ν.real {k}}.Finite := by
    have hev : {k : ℤ | ν.real {k} < ν.real {k₁}}ᶜ.Finite :=
      Filter.mem_cofinite.mp (htend.eventually (gt_mem_nhds hk₁))
    have heq : {k : ℤ | ν.real {k₁} ≤ ν.real {k}} = {k : ℤ | ν.real {k} < ν.real {k₁}}ᶜ := by
      ext k; simp [not_lt]
    rwa [heq]
  have hne_set : hfin.toFinset.Nonempty :=
    ⟨k₁, hfin.mem_toFinset.mpr (show ν.real {k₁} ≤ ν.real {k₁} from le_rfl)⟩
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := hfin.toFinset.exists_max_image (fun k ↦ ν.real {k}) hne_set
  have hmax : ∀ k : ℤ, ν.real {k} ≤ ν.real {k₀} := by
    intro k
    by_cases hk : ν.real {k₁} ≤ ν.real {k}
    · exact hk₀_max k (hfin.mem_toFinset.mpr hk)
    · exact le_trans (le_of_not_ge hk) (hfin.mem_toFinset.mp hk₀_mem)
  have hk₀_pos : 0 < ν.real {k₀} := lt_of_lt_of_le hk₁ (hfin.mem_toFinset.mp hk₀_mem)
  -- By the discrete maximum principle, `ν.real {k₀ + m} = ν.real {k₀}` for all `m : ℕ`.
  have hconst : ∀ m : ℕ, ν.real {k₀ + (m : ℤ)} = ν.real {k₀} := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hrec := hrecur (k₀ + (m : ℤ))
      have hle1 := hmax (k₀ + (m : ℤ) - 1)
      have hle2 := hmax (k₀ + (m : ℤ) + 1)
      have hstep : k₀ + ((m + 1 : ℕ) : ℤ) = k₀ + (m : ℤ) + 1 := by push_cast; ring
      rw [hstep]
      linarith
  -- Summing over `M` translates contradicts `∑' k, ν.real {k} = 1`.
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ν.real {k₀})
  have hsum_le : ∑ m ∈ Finset.range M, ν.real {k₀ + (m : ℤ)} ≤ 1 := by
    have hinj : Function.Injective (fun m : ℕ ↦ k₀ + (m : ℤ)) := fun a b hab ↦ by
      dsimp only at hab; omega
    calc
      ∑ m ∈ Finset.range M, ν.real {k₀ + (m : ℤ)}
          = ∑ k ∈ (Finset.range M).image (fun m : ℕ ↦ k₀ + (m : ℤ)), ν.real {k} := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      _ ≤ ∑' k : ℤ, ν.real {k} :=
            hsum.summable.sum_le_tsum _ (fun k _ ↦ measureReal_nonneg)
      _ = 1 := hsum.tsum_eq
  have hsum_eq : ∑ m ∈ Finset.range M, ν.real {k₀ + (m : ℤ)} = (M : ℝ) * ν.real {k₀} := by
    simp [hconst]
  rw [hsum_eq] at hsum_le
  have hgt : 1 < (M : ℝ) * ν.real {k₀} := (div_lt_iff₀ hk₀_pos).mp hM
  linarith

/-- **Lemma 4 (repaired 1-step evolution)** (`paper.md`, lines 80–83):
The time-1 marginal equals `μ₀ P = symmWalkKernel ∘ₘ ν`, and entrywise
`P(S_1 = j) = ∑_i P(S_0 = i) P_{ij}`. -/
theorem lemma4_one_step_evolution (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    (symmWalkLaw ν).map (fun ω ↦ ω 1) = symmWalkKernel ∘ₘ ν ∧
      ∀ j : ℤ, (symmWalkLaw ν).real {ω | ω 1 = j} =
        ∑' i : ℤ, ν.real {i} * walkTransitionMatrix i j := by
  have hmap : (symmWalkLaw ν).map (fun ω ↦ ω 1) = symmWalkKernel ∘ₘ ν := by
    rw [Measure.markovChainLaw_map_eval, pow_one]
  refine ⟨hmap, fun j ↦ ?_⟩
  have h1 : (symmWalkLaw ν) {ω | ω 1 = j} = (symmWalkKernel ∘ₘ ν) {j} := by
    rw [← hmap, Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton j)]
    rfl
  rw [Measure.real, h1, Measure.bind_apply (measurableSet_singleton j) symmWalkKernel.aemeasurable]
  have hfun : ∀ x : ℤ, symmWalkKernel x {j} =
      ({j - 1} : Set ℤ).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) x +
      ({j + 1} : Set ℤ).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) x := by
    intro x
    rw [symmWalkKernel_apply_singleton]
    unfold walkTransitionMatrix
    simp only [Set.indicator_apply, Set.mem_singleton_iff]
    by_cases hx1 : x = j - 1
    · subst hx1
      have hne : j - 1 ≠ j + 1 := by omega
      simp [hne]
    · by_cases hx2 : x = j + 1
      · subst hx2
        have hne : j + 1 ≠ j - 1 := by omega
        simp [hne]
      · have hnot : ¬ (j = x + 1 ∨ j = x - 1) := by omega
        simp [hnot, hx1, hx2]
  simp_rw [hfun]
  rw [lintegral_add_left (measurable_const.indicator (measurableSet_singleton _)),
    lintegral_indicator_const (measurableSet_singleton _),
    lintegral_indicator_const (measurableSet_singleton _),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  have htsum : ∑' i : ℤ, ν.real {i} * walkTransitionMatrix i j =
      ∑ i ∈ ({j - 1, j + 1} : Finset ℤ), ν.real {i} * walkTransitionMatrix i j := by
    apply tsum_eq_sum
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    unfold walkTransitionMatrix
    have hnot : ¬ (j = i + 1 ∨ j = i - 1) := by omega
    simp [hnot]
  rw [htsum, Finset.sum_pair (by omega : j - 1 ≠ j + 1)]
  have hw1 : walkTransitionMatrix (j - 1) j = 1 / 2 := by
    unfold walkTransitionMatrix; simp
  have hw2 : walkTransitionMatrix (j + 1) j = 1 / 2 := by
    unfold walkTransitionMatrix; simp
  rw [hw1, hw2, Measure.real, Measure.real]
  ring

/-- **Lemma 4 (`n`-step evolution)** (`paper.md`, lines 86–91):
The time-`n` marginal equals `μ₀ P^n = (symmWalkKernel ^ n) ∘ₘ ν`, and entrywise
`P(S_n = j) = ∑_i P(S_0 = i) (P^n)_{ij}`. -/
theorem lemma4_n_step_evolution (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (symmWalkLaw ν).map (fun ω ↦ ω n) = (symmWalkKernel ^ n) ∘ₘ ν ∧
      ∀ j : ℤ, (symmWalkLaw ν).real {ω | ω n = j} =
        ∑' i : ℤ, ν.real {i} * ((symmWalkKernel ^ n) i).real {j} := by
  have hmap : (symmWalkLaw ν).map (fun ω ↦ ω n) = (symmWalkKernel ^ n) ∘ₘ ν :=
    Measure.markovChainLaw_map_eval (ν := ν) (κ := symmWalkKernel) n
  refine ⟨hmap, fun j ↦ ?_⟩
  have h1 : (symmWalkLaw ν) {ω | ω n = j} = ((symmWalkKernel ^ n) ∘ₘ ν) {j} := by
    rw [← hmap, Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton j)]
    rfl
  rw [Measure.real, h1, Measure.bind_apply (measurableSet_singleton j)
    (symmWalkKernel ^ n).aemeasurable]
  -- Expand the Lebesgue integral over countable discrete `ℤ` as a `tsum`.
  have htsum_enn : ∫⁻ i, (symmWalkKernel ^ n) i {j} ∂ν =
      ∑' i : ℤ, ν {i} * (symmWalkKernel ^ n) i {j} := by
    have hu : (⋃ i : ℤ, ({i} : Set ℤ)) = Set.univ := by ext x; simp
    calc
      ∫⁻ i, (symmWalkKernel ^ n) i {j} ∂ν
          = ∫⁻ i in ⋃ k : ℤ, ({k} : Set ℤ), (symmWalkKernel ^ n) i {j} ∂ν := by
            rw [hu, Measure.restrict_univ]
      _ = ∑' k : ℤ, ∫⁻ i in ({k} : Set ℤ), (symmWalkKernel ^ n) i {j} ∂ν :=
            lintegral_iUnion (fun _ ↦ measurableSet_singleton _)
              (fun a b hab ↦ by simp [hab]) _
      _ = ∑' k : ℤ, ν {k} * (symmWalkKernel ^ n) k {j} := by
            refine tsum_congr fun k ↦ ?_
            rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [htsum_enn]
  have hne : ∀ i : ℤ, ν {i} * (symmWalkKernel ^ n) i {j} ≠ ⊤ := fun i ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [ENNReal.tsum_toReal_eq hne]
  refine tsum_congr fun i ↦ ?_
  rw [ENNReal.toReal_mul]
  rfl

/-! ### Lemma 6: Irreducibility of the random walk on `ℤ` -/

/-- Any non-degenerate nearest-neighbor walk on `ℤ` (`0 < p < 1`) is irreducible with respect to
counting measure. -/
theorem integerWalk_isIrreducible (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Kernel.IsIrreducible Measure.count (TauCeti.Probability.integerWalk p) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hstep_pos : ∀ x : ℤ, (TauCeti.Probability.integerWalk p).Reaches x (x + 1) := by
    intro x
    apply Kernel.reaches_of_pos
    rw [TauCeti.Probability.integerWalk_apply_add_one]
    exact ENNReal.ofReal_pos.mpr hp0
  have hstep_neg : ∀ x : ℤ, (TauCeti.Probability.integerWalk p).Reaches x (x - 1) := by
    intro x
    apply Kernel.reaches_of_pos
    rw [TauCeti.Probability.integerWalk_apply_sub_one]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)
  have hadd : ∀ (x : ℤ) (k : ℕ), (TauCeti.Probability.integerWalk p).Reaches x (x + k) := by
    intro x k
    induction k with
    | zero => simp [Kernel.Reaches.refl]
    | succ k ih =>
      have h1 : x + ((k + 1 : ℕ) : ℤ) = (x + k) + 1 := by push_cast; ring
      rw [h1]
      exact ih.trans (hstep_pos (x + k))
  have hsub : ∀ (x : ℤ) (k : ℕ), (TauCeti.Probability.integerWalk p).Reaches x (x - k) := by
    intro x k
    induction k with
    | zero => simp [Kernel.Reaches.refl]
    | succ k ih =>
      have h1 : x - ((k + 1 : ℕ) : ℤ) = (x - k) - 1 := by push_cast; ring
      rw [h1]
      exact ih.trans (hstep_neg (x - k))
  intro x y
  rcases le_or_gt x y with hxy | hyx
  · have hy : y = x + (y - x).toNat := by omega
    rw [hy]
    exact hadd x (y - x).toNat
  · have hy : y = x - (x - y).toNat := by omega
    rw [hy]
    exact hsub x (x - y).toNat

/-- **Lemma 6** (`paper.md`, lines 132–133): The symmetric random walk on `ℤ` is an irreducible
homogeneous Markov chain. -/
theorem lemma6_symmWalk_irreducible :
    Kernel.IsIrreducible Measure.count symmWalkKernel :=
  integerWalk_isIrreducible fairProb (by norm_num) (by norm_num)

end Papers.arxiv_2309_11997

end
