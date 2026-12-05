module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import PaperLib.Probability.MarkovChain.TimeReversal
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2306_16553.LinearSetup
public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Stationary

import Mathlib.Probability.Independence.Integration

/-!
# Stationary Markov Influencer Dynamics and Limiting Public Opinion Law

This module formalizes Subsection 4.1 (`\label{subs:X0Markov}`) and Appendix A.5
(`\label{proof:thmconvergence}`) of `arXiv:2306.16553v1` under standard Lean axioms:
strict positivity of the invariant measure of an irreducible finite-state Markov chain,
time-reversed transition probabilities `\widehat{q}_{i,j} = (\pi(j)/\pi(i)) q_{j,i}`,
convergence in distribution of the linear McKean--Vlasov public opinion process `\mathbf{P}(t)`
to `\mathbf{P}_\infty = \sum_{t=1}^\infty \mathbf{C}^{t-1} \mathbf{C}^0 \mathbf{Y}(t)`
(`Theorem 4.1`, `\label{thmconvergence}`, `\eqref{eq-Pinfty}`), the stationary expectation
formula `\mathbb{E}[\mathbf{P}_\infty] = (I_K - \mathbf{C})^{-1} \mathbb{E}[\mathbf{P}^0(0)]`,
and the single-class variance formula involving an independent geometric time `\Gamma`.
The single-class cumulant scaling (Assertion (2) of Theorem 4.1) and Bernoulli-convolution
distributions (Remark 4.1) are formalized in `BernoulliConvolutions.lean`.

## Main declarations

* `Papers.«arxiv-2306.16553».stationary_singleton_pos_of_isIrreducible`,
  `Papers.«arxiv-2306.16553».timeReversed_toMatrix_real_of_isIrreducible`: strict singleton
  positivity of stationary distributions under `Kernel.IsIrreducible Measure.count` and the
  well-posed real matrix formula `\widehat{q}_{i,j} = (\pi(j)/\pi(i)) q_{j,i}`.
* `Papers.«arxiv-2306.16553».mkvLimitOpinion`,
  `Papers.«arxiv-2306.16553».mkvLimitOpinion_mem_communitySimplex`: limiting random opinion
  vector `\mathbf{P}_\infty` (`\eqref{eq-Pinfty}`) and simplex invariance.
* `Papers.«arxiv-2306.16553».map_linearMkvProcess_zero_eq_map_partialSum`,
  `Papers.«arxiv-2306.16553».tendsto_law_linearMkvProcess_zero_mkvLimitOpinion`,
  `Papers.«arxiv-2306.16553».tendsto_law_mkvPublicOpinion_mkvLimitOpinion`: finite-horizon
  time-reversal law identity and convergence in distribution in `ProbabilityMeasure`.
* `Papers.«arxiv-2306.16553».integral_mkvLimitOpinion_eq`,
  `Papers.«arxiv-2306.16553».variance_mkvLimitOpinion_singleClass_eq`: Assertion (1) mean and
  single-class variance formulas of Theorem 4.1.

## Source correspondence

* Subsection 4.1 (`\label{subs:X0Markov}`, lines 1014--1040): Assumption 4.1 and Theorem 4.1(1)
  (`\label{thmconvergence}`, `\eqref{eq-Pinfty}`).
* Appendix A.5 (`\label{proof:thmconvergence}`, lines 2300--2426): proof of Theorem 4.1(1).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Finset Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius ProbabilityTheory

/-! ### Stationary irreducible Markov chains and time-reversed transition matrices -/

section IrreducibleTimeReversal

/-- Any invariant probability measure of a `Measure.count`-irreducible Markov kernel on a finite
measurable singleton space assigns strictly positive mass to every state. -/
theorem stationary_singleton_pos_of_isIrreducible {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [Kernel.IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (i : S) :
    0 < π {i} := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  have hex : ∃ i₀ : S, 0 < π {i₀} := by
    by_contra! hall
    have hzero : ∀ s : S, π {s} = 0 := fun s ↦ le_antisymm (hall s) zero_le
    have huniv : π Set.univ = ∑ s : S, π {s} := by
      have hu := Measure.tsum_indicator_apply_singleton π Set.univ MeasurableSet.univ
      rw [← hu, tsum_fintype]
      simp
    have h1 : (1 : ℝ≥0∞) = 0 := by
      rw [← measure_univ (μ := π), huniv]
      simp [hzero]
    exact one_ne_zero h1
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨n, hn⟩ := Kernel.exists_pos_pow_apply_singleton (κ := κ) i₀ i
  have hinv_n : (κ ^ n).Invariant π := hπ.pow n
  have hsum : ∑ x : S, π {x} * (κ ^ n) x {i} = π {i} := by
    have hinv_eq : (π.bind (κ ^ n)) {i} = π {i} := by rw [hinv_n.def]
    rw [← hinv_eq, Measure.bind_apply (measurableSet_singleton i) (κ ^ n).aemeasurable,
      lintegral_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hle : π {i₀} * (κ ^ n) i₀ {i} ≤ ∑ x : S, π {x} * (κ ^ n) x {i} :=
    Finset.single_le_sum (f := fun x : S ↦ π {x} * (κ ^ n) x {i})
      (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
  exact (ENNReal.mul_pos hi₀.ne' hn.ne').trans_le (hle.trans_eq hsum)

/-- Real singleton mass positivity `0 < π.real {i}` for an invariant probability measure of an
irreducible finite-state Markov kernel. -/
theorem stationary_measureReal_singleton_pos_of_isIrreducible {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [Kernel.IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (i : S) :
    0 < π.real {i} :=
  ENNReal.toReal_pos (stationary_singleton_pos_of_isIrreducible hπ i).ne' (measure_ne_top π {i})

/-- Unconditional singleton evaluation `(κ.timeReversed π) i {j} = (π {i})⁻¹ * (π {j} * κ j {i})`
for an invariant probability measure of an irreducible finite-state kernel. -/
theorem timeReversed_apply_singleton_of_isIrreducible {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [Kernel.IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (i j : S) :
    (κ.timeReversed π) i {j} = (π {i})⁻¹ * (π {j} * κ j {i}) :=
  Kernel.timeReversed_apply_singleton_of_pos_of_lt_top κ π
    (stationary_singleton_pos_of_isIrreducible hπ i) (measure_lt_top π {i}) j

/-- Real transition-matrix entries `((κ.timeReversed π).toMatrix i j : ℝ) =
(π.real {j} / π.real {i}) * (κ.toMatrix j i : ℝ)` of the time-reversed kernel. -/
theorem timeReversed_toMatrix_real_of_isIrreducible {S : Type*} [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [Kernel.IsIrreducible Measure.count κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (i j : S) :
    ((κ.timeReversed π).toMatrix i j : ℝ) =
      (π.real {j} / π.real {i}) * (κ.toMatrix j i : ℝ) := by
  rw [Kernel.toMatrix_apply, Kernel.toMatrix_apply, ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.coe_toNNReal_eq_toReal, timeReversed_apply_singleton_of_isIrreducible hπ i j,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
    measureReal_def, measureReal_def]
  ring

/-- Real transition-matrix formula for the time reversal of a row-stochastic influencer matrix
`Q` with invariant probability distribution `π`. -/
theorem rowStochastic_timeReversed_toMatrix_real {M₀ : ℕ}
    (Q : Matrix.rowStochastic ℝ≥0 (Fin M₀ → Fin 2))
    [Kernel.IsIrreducible Measure.count (Matrix.rowStochastic.toKernel Q)]
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π]
    (hπ : (Matrix.rowStochastic.toKernel Q).Invariant π)
    (i j : Fin M₀ → Fin 2) :
    (((Matrix.rowStochastic.toKernel Q).timeReversed π).toMatrix i j : ℝ) =
      (π.real {j} / π.real {i}) * (Q.1 j i : ℝ) := by
  rw [timeReversed_toMatrix_real_of_isIrreducible hπ i j, Matrix.rowStochastic.toMatrix_toKernel]

end IrreducibleTimeReversal

/-! ### Limiting random vector, uniform series convergence, and Theorem 4.1 -/

section LimitingVector

/-- Limiting random public-opinion vector
$\sum_{t=0}^\infty C^t C^0 Y(t + 1)$ driven by a major-influencer process `Y`. -/
def mkvLimitOpinion {Ω' : Type*} {K M₀ : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    (C0 : Matrix (Fin K) (Fin M₀) ℝ) (Y : ℕ → Ω' → Fin M₀ → Fin 2)
    (ω' : Ω') : Fin K → ℝ :=
  ∑' t : ℕ, (C ^ t).mulVec (C0.mulVec (fun m ↦ opinionVal (Y (t + 1) ω' m)))

lemma mkvLimitOpinion_def {Ω' : Type*} {K M₀ : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    (C0 : Matrix (Fin K) (Fin M₀) ℝ) (Y : ℕ → Ω' → Fin M₀ → Fin 2) (ω' : Ω') :
    mkvLimitOpinion C C0 Y ω' =
      ∑' t : ℕ, (C ^ t).mulVec (C0.mulVec (fun m ↦ opinionVal (Y (t + 1) ω' m))) := rfl

private lemma abs_entry_le_frobenius_norm {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (k l : Fin K) :
    |A k l| ≤ ‖A‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsq : A k l ^ 2 ≤ ∑ i : Fin K, ∑ j : Fin K, ‖A i j‖ ^ (2 : ℝ) := by
    have h1 : A k l ^ 2 ≤ ∑ j : Fin K, ‖A k j‖ ^ (2 : ℝ) := by
      have heq : A k l ^ 2 = ‖A k l‖ ^ (2 : ℝ) := by
        rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
      rw [heq]
      exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ l)
    exact h1.trans (Finset.single_le_sum
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.mem_univ k))
  exact (Real.sqrt_sq_eq_abs (A k l)).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma norm_mulVec_le_card_mul_frobenius {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (v : Fin K → ℝ) :
    ‖A.mulVec v‖ ≤ (K : ℝ) * ‖A‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc
    |∑ l : Fin K, A k l * v l| ≤ ∑ l : Fin K, |A k l * v l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin K, ‖A‖ * ‖v‖ := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul (abs_entry_le_frobenius_norm A k l)
        ((Real.norm_eq_abs (v l)).symm.trans_le (norm_le_pi_norm v l))
        (abs_nonneg _) (norm_nonneg A)
    _ = (K : ℝ) * ‖A‖ * ‖v‖ := by simp [mul_assoc]

private lemma norm_influencer_mulVec_le {K M₀ : ℕ} (C0 : Matrix (Fin K) (Fin M₀) ℝ)
    (y : Fin M₀ → Fin 2) :
    ‖C0.mulVec (fun m ↦ opinionVal (y m))‖ ≤ ∑ k : Fin K, ∑ m : Fin M₀, |C0 k m| := by
  have hnonneg : 0 ≤ ∑ k : Fin K, ∑ m : Fin M₀, |C0 k m| :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun m _ ↦ abs_nonneg (C0 k m)
  rw [pi_norm_le_iff_of_nonneg hnonneg]
  intro k
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc
    |∑ m : Fin M₀, C0 k m * opinionVal (y m)| ≤
        ∑ m : Fin M₀, |C0 k m * opinionVal (y m)| :=
      Finset.abs_sum_le_sum_abs (fun m ↦ C0 k m * opinionVal (y m)) Finset.univ
    _ ≤ ∑ m : Fin M₀, |C0 k m| := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (opinionVal_nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (opinionVal_le_one _)
    _ ≤ ∑ l : Fin K, ∑ m : Fin M₀, |C0 l m| :=
      Finset.single_le_sum (f := fun l : Fin K ↦ ∑ m : Fin M₀, |C0 l m|)
        (fun l _ ↦ Finset.sum_nonneg fun m _ ↦ abs_nonneg (C0 l m))
        (Finset.mem_univ k)

private lemma norm_mkvLimitOpinion_term_le {K M₀ : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    (C0 : Matrix (Fin K) (Fin M₀) ℝ) (y : Fin M₀ → Fin 2) (t : ℕ) :
    ‖(C ^ t).mulVec (C0.mulVec (fun m ↦ opinionVal (y m)))‖ ≤
      ((K : ℝ) * ∑ k : Fin K, ∑ m : Fin M₀, |C0 k m|) * ‖C‖ ^ t := by
  have hB : 0 ≤ ∑ k : Fin K, ∑ m : Fin M₀, |C0 k m| :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun m _ ↦ abs_nonneg (C0 k m)
  cases K with
  | zero => simp [Subsingleton.elim ((C ^ t).mulVec _) 0]
  | succ K' =>
      rcases t with _ | t
      · simp only [pow_zero, Matrix.one_mulVec, mul_one]
        calc
          ‖C0.mulVec (fun m ↦ opinionVal (y m))‖ ≤
              1 * ∑ k : Fin (K' + 1), ∑ m : Fin M₀, |C0 k m| := by
            simpa using norm_influencer_mulVec_le C0 y
          _ ≤ ((K' + 1 : ℕ) : ℝ) * ∑ k : Fin (K' + 1), ∑ m : Fin M₀, |C0 k m| :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos K') hB
      · calc
          ‖(C ^ (t + 1)).mulVec (C0.mulVec (fun m ↦ opinionVal (y m)))‖ ≤
              ((K' + 1 : ℕ) : ℝ) * ‖C ^ (t + 1)‖ *
                ‖C0.mulVec (fun m ↦ opinionVal (y m))‖ :=
            norm_mulVec_le_card_mul_frobenius (C ^ (t + 1)) _
          _ ≤ ((K' + 1 : ℕ) : ℝ) * ‖C‖ ^ (t + 1) *
                (∑ k : Fin (K' + 1), ∑ m : Fin M₀, |C0 k m|) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (norm_pow_le' C (Nat.succ_pos t)) (by positivity))
              (norm_influencer_mulVec_le C0 y) (norm_nonneg _) (by positivity)
          _ = (((K' + 1 : ℕ) : ℝ) * ∑ k : Fin (K' + 1), ∑ m : Fin M₀, |C0 k m|) *
                ‖C‖ ^ (t + 1) := by ring

/-- Summability of the series defining `mkvLimitOpinion` whenever `‖C‖ < 1`. -/
theorem summable_mkvLimitOpinion {Ω' : Type*} {K M₀ : ℕ}
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : ‖C‖ < 1)
    (C0 : Matrix (Fin K) (Fin M₀) ℝ) (Y : ℕ → Ω' → Fin M₀ → Fin 2) (ω' : Ω') :
    Summable (fun t : ℕ ↦ (C ^ t).mulVec (C0.mulVec (fun m ↦ opinionVal (Y (t + 1) ω' m)))) := by
  let B : ℝ := (K : ℝ) * ∑ k : Fin K, ∑ m : Fin M₀, |C0 k m|
  have hsum : Summable (fun t : ℕ ↦ B * ‖C‖ ^ t) :=
    (summable_geometric_of_lt_one (norm_nonneg C) hC).mul_left B
  exact Summable.of_norm_bounded hsum (fun t ↦ norm_mkvLimitOpinion_term_le C C0 (Y (t + 1) ω') t)

/-- Finite-horizon partial sum $\sum_{s=0}^{t-1} C^s C^0 Y(s + 1)$ approaching `mkvLimitOpinion`. -/
def mkvLimitPartialSum {Ω' : Type*} {K M₀ : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    (C0 : Matrix (Fin K) (Fin M₀) ℝ) (Y : ℕ → Ω' → Fin M₀ → Fin 2)
    (t : ℕ) (ω' : Ω') : Fin K → ℝ :=
  ∑ s ∈ Finset.range t, (C ^ s).mulVec (C0.mulVec (fun m ↦ opinionVal (Y (s + 1) ω' m)))

lemma mkvLimitPartialSum_def {Ω' : Type*} {K M₀ : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    (C0 : Matrix (Fin K) (Fin M₀) ℝ) (Y : ℕ → Ω' → Fin M₀ → Fin 2) (t : ℕ) (ω' : Ω') :
    mkvLimitPartialSum C C0 Y t ω' =
      ∑ s ∈ Finset.range t, (C ^ s).mulVec (C0.mulVec (fun m ↦ opinionVal (Y (s + 1) ω' m))) :=
  rfl

/-- Uniform geometric tail bound between `mkvLimitPartialSum` and `mkvLimitOpinion` when
`‖C‖ < 1`. -/
theorem norm_mkvLimitPartialSum_sub_mkvLimitOpinion_le {Ω' : Type*} {K M₀ : ℕ}
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : ‖C‖ < 1)
    (C0 : Matrix (Fin K) (Fin M₀) ℝ) (Y : ℕ → Ω' → Fin M₀ → Fin 2)
    (t : ℕ) (ω' : Ω') :
    ‖mkvLimitPartialSum C C0 Y t ω' - mkvLimitOpinion C C0 Y ω'‖ ≤
      ((K : ℝ) * ∑ k : Fin K, ∑ m : Fin M₀, |C0 k m|) * (‖C‖ ^ t / (1 - ‖C‖)) := by
  let B : ℝ := (K : ℝ) * ∑ k : Fin K, ∑ m : Fin M₀, |C0 k m|
  let f : ℕ → Fin K → ℝ := fun s ↦ (C ^ s).mulVec (C0.mulVec (fun m ↦ opinionVal (Y (s + 1) ω' m)))
  have hf_sum : Summable f := summable_mkvLimitOpinion hC C0 Y ω'
  have hshift_sum : Summable (fun s : ℕ ↦ f (s + t)) :=
    (summable_nat_add_iff t).mpr hf_sum
  have hdiff : mkvLimitPartialSum C C0 Y t ω' - mkvLimitOpinion C C0 Y ω' =
      -(∑' s : ℕ, f (s + t)) := by
    rw [mkvLimitPartialSum_def, mkvLimitOpinion_def]
    have hsplit : ∑ i ∈ Finset.range t, f i + ∑' i : ℕ, f (i + t) = ∑' i : ℕ, f i :=
      hf_sum.sum_add_tsum_nat_add t
    change ∑ s ∈ Finset.range t, f s - ∑' s : ℕ, f s = -∑' s : ℕ, f (s + t)
    rw [← hsplit, sub_add_cancel_left]
  rw [hdiff, norm_neg]
  have hgeo : HasSum (fun s : ℕ ↦ B * ‖C‖ ^ (s + t)) (B * (‖C‖ ^ t / (1 - ‖C‖))) := by
    have h0 := (hasSum_geometric_of_lt_one (norm_nonneg C) hC).mul_left (B * ‖C‖ ^ t)
    convert h0 using 1
    · ext s; rw [pow_add]; ring
    · ring
  have hbound : ‖∑' s : ℕ, f (s + t)‖ ≤ ∑' s : ℕ, ‖f (s + t)‖ :=
    norm_tsum_le_tsum_norm hshift_sum.norm
  have hle : ∑' s : ℕ, ‖f (s + t)‖ ≤ ∑' s : ℕ, B * ‖C‖ ^ (s + t) :=
    hshift_sum.norm.tsum_le_tsum
      (fun s ↦ norm_mkvLimitOpinion_term_le C C0 (Y (s + t + 1) ω') (s + t))
      hgeo.summable
  exact hbound.trans (hle.trans_eq hgeo.tsum_eq)

/-- Pointwise convergence of `mkvLimitPartialSum C C0 Y t ω'` to `mkvLimitOpinion C C0 Y ω'`. -/
theorem tendsto_mkvLimitPartialSum {Ω' : Type*} {K M₀ : ℕ}
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : ‖C‖ < 1)
    (C0 : Matrix (Fin K) (Fin M₀) ℝ) (Y : ℕ → Ω' → Fin M₀ → Fin 2) (ω' : Ω') :
    Tendsto (fun t ↦ mkvLimitPartialSum C C0 Y t ω') atTop (𝓝 (mkvLimitOpinion C C0 Y ω')) :=
  (summable_mkvLimitOpinion hC C0 Y ω').hasSum.tendsto_sum_nat

@[fun_prop] lemma measurable_mkvLimitPartialSum {Ω' : Type*} [MeasurableSpace Ω'] {K M₀ : ℕ}
    (C : Matrix (Fin K) (Fin K) ℝ) (C0 : Matrix (Fin K) (Fin M₀) ℝ)
    {Y : ℕ → Ω' → Fin M₀ → Fin 2} (hY : ∀ t, Measurable (Y t)) (t : ℕ) :
    Measurable (mkvLimitPartialSum C C0 Y t) := by
  have heq : mkvLimitPartialSum C C0 Y t = fun ω' k ↦
      ∑ s ∈ Finset.range t,
        ((C ^ s).mulVec (C0.mulVec (fun m ↦ opinionVal (Y (s + 1) ω' m)))) k := by
    funext ω' k; simp [mkvLimitPartialSum_def]
  rw [heq]
  refine measurable_pi_iff.mpr fun k ↦ Finset.measurable_sum _ fun s _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun l _ ↦ measurable_const.mul ?_
  refine Finset.measurable_sum _ fun m _ ↦ measurable_const.mul ?_
  exact measurable_opinionVal.comp ((measurable_pi_apply m).comp (hY (s + 1)))

@[fun_prop] theorem measurable_mkvLimitOpinion {Ω' : Type*} [MeasurableSpace Ω'] {K M₀ : ℕ}
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : ‖C‖ < 1)
    (C0 : Matrix (Fin K) (Fin M₀) ℝ) {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hY : ∀ t, Measurable (Y t)) :
    Measurable (mkvLimitOpinion C C0 Y) :=
  measurable_of_tendsto_metrizable (measurable_mkvLimitPartialSum C C0 hY)
    (tendsto_pi_nhds.mpr (tendsto_mkvLimitPartialSum hC C0 Y))

/-- Under `IsLinearMeanFieldSetup`, the partial sums of `mkvLimitOpinion` stay inside
`communitySimplex K` for every `t`. -/
theorem mkvLimitPartialSum_mem_communitySimplex {Ω Ω' : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀)
    (Y : ℕ → Ω' → Fin M₀ → Fin 2) (t : ℕ) (ω' : Ω') :
    mkvLimitPartialSum (linearPeerMatrix P c f₀) (linearInfluencerMatrix P c0 f₀) Y t ω' ∈
      communitySimplex K := by
  let C := linearPeerMatrix P c f₀
  let C0 := linearInfluencerMatrix P c0 f₀
  have hstep : ∀ (p : Fin K → ℝ), p ∈ communitySimplex K → ∀ y : Fin M₀ → Fin 2,
      C.mulVec p + C0.mulVec (fun m ↦ opinionVal (y m)) ∈ communitySimplex K := by
    intro p hp y
    rw [← meanInfluence_eq_linear hlin hp y]
    exact meanInfluence_mem_communitySimplex P c hlin.measurable_features p y
  have hrec : ∀ s : ℕ, mkvLimitPartialSum C C0 Y s ω' =
      linearMkvProcess C 0 (fun r ↦ C0.mulVec (fun m ↦ opinionVal (Y (s - r) ω' m))) s := by
    intro s
    rw [linearMkvProcess_eq_add_sum]
    simp only [Matrix.mulVec_zero, zero_add, mkvLimitPartialSum_def]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrs : r < s := Finset.mem_range.mp hr
    congr 2; ext m
    rw [show s - (s - 1 - r) = r + 1 by omega]
  have hlin_mem : ∀ (Xseq : ℕ → Fin M₀ → Fin 2) (s : ℕ),
      linearMkvProcess C 0 (fun r ↦ C0.mulVec (fun m ↦ opinionVal (Xseq r m))) s ∈
        communitySimplex K := by
    intro Xseq s
    induction s with
    | zero => simp
    | succ s ih => exact hstep _ ih (Xseq s)
  rw [hrec t]
  exact hlin_mem (fun r ↦ Y (t - r) ω') t

/-- Under `IsLinearMeanFieldSetup`, the limiting random vector `mkvLimitOpinion` takes values
in `communitySimplex K`. -/
theorem mkvLimitOpinion_mem_communitySimplex {Ω Ω' : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀)
    (Y : ℕ → Ω' → Fin M₀ → Fin 2) (ω' : Ω') :
    mkvLimitOpinion (linearPeerMatrix P c f₀) (linearInfluencerMatrix P c0 f₀) Y ω' ∈
      communitySimplex K :=
  (isCompact_communitySimplex K).isClosed.mem_of_tendsto
    (tendsto_mkvLimitPartialSum (frobenius_norm_linearPeerMatrix_lt_one hlin) _ Y ω')
    (Eventually.of_forall fun t ↦ mkvLimitPartialSum_mem_communitySimplex hlin Y t ω')

/-- In any coordinate `k`, `0 ≤ mkvLimitOpinion ... ω' k ≤ 1` under `IsLinearMeanFieldSetup`. -/
theorem mkvLimitOpinion_coord_mem_Icc {Ω Ω' : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀)
    (Y : ℕ → Ω' → Fin M₀ → Fin 2) (ω' : Ω') (k : Fin K) :
    mkvLimitOpinion (linearPeerMatrix P c f₀) (linearInfluencerMatrix P c0 f₀) Y ω' k ∈
      Set.Icc 0 1 :=
  (mem_communitySimplex_iff_mem_Icc.mp
    (mkvLimitOpinion_mem_communitySimplex hlin Y ω')).1 k

end LimitingVector

/-! ### Finite-horizon time-reversal law identity and convergence in distribution -/

section ConvergenceInDistribution

/-- Exact finite-horizon equality in law: when `X0` is stationary `Markov(π, κ)` and `Y` is
stationary `Markov(π, κ.timeReversed π)`, the time-`t` linear McKean--Vlasov opinion starting
from `0` has the same distribution as the `t`-term partial sum of `mkvLimitOpinion`. -/
theorem map_linearMkvProcess_zero_eq_map_partialSum {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (C : Matrix (Fin K) (Fin K) ℝ) (C0 : Matrix (Fin K) (Fin M₀) ℝ)
    {κ : Kernel (Fin M₀ → Fin 2) (Fin M₀ → Fin 2)} [IsMarkovKernel κ]
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω) (markovChainLaw π κ) P)
    (hY : HasLaw (fun ω' n ↦ Y n ω')
      (@markovChainLaw _ _ π (κ.timeReversed π) hπ.isMarkovKernel_timeReversed) P')
    (t : ℕ) :
    P.map (fun ω ↦ linearMkvProcess C 0
        (fun s ↦ C0.mulVec (fun m ↦ opinionVal (X0 s ω m))) t) =
      P'.map (mkvLimitPartialSum C C0 Y t) := by
  let _ : IsMarkovKernel (κ.timeReversed π) := hπ.isMarkovKernel_timeReversed
  cases t with
  | zero =>
      have h0 : mkvLimitPartialSum C C0 Y 0 = fun _ ↦ 0 := by
        funext _; simp [mkvLimitPartialSum_def]
      rw [h0]
      simp [Measure.map_const]
  | succ t =>
      let Φ : (Fin (t + 1) → Fin M₀ → Fin 2) → (Fin K → ℝ) :=
        fun w ↦ ∑ s : Fin (t + 1), (C ^ s.1).mulVec (C0.mulVec (fun m ↦ opinionVal (w s m)))
      have hΦ_m : Measurable Φ := by
        refine measurable_pi_iff.mpr fun k ↦ ?_
        have hcomp : (fun w ↦ Φ w k) = fun w ↦ ∑ s : Fin (t + 1),
            ((C ^ s.1).mulVec (C0.mulVec (fun m ↦ opinionVal (w s m)))) k := by
          funext w; simp [Φ]
        rw [hcomp]
        refine Finset.measurable_sum _ fun s _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.measurable_sum _ fun l _ ↦ measurable_const.mul ?_
        refine Finset.measurable_sum _ fun m _ ↦ measurable_const.mul ?_
        exact measurable_opinionVal.comp ((measurable_pi_apply m).comp (measurable_pi_apply s))
      let proj : (ℕ → Fin M₀ → Fin 2) → (Fin (t + 1) → Fin M₀ → Fin 2) :=
        fun x (i : Fin (t + 1)) ↦ x i.1
      have hproj_m : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
      have hX_eq : (fun ω ↦ linearMkvProcess C 0
            (fun s ↦ C0.mulVec (fun m ↦ opinionVal (X0 s ω m))) (t + 1)) =
          ((Φ ∘ Kernel.revPrefix t) ∘ proj) ∘ (fun ω n ↦ X0 n ω) := by
        funext ω
        rw [linearMkvProcess_eq_add_sum]
        simp only [Matrix.mulVec_zero, zero_add, Function.comp_apply, Φ, Kernel.revPrefix_apply,
          proj]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 2; ext m
        have hval : (s.rev : ℕ) = t - s.1 := by simp [Fin.rev]
        rw [hval, Nat.add_sub_cancel]
      have hY_eq : mkvLimitPartialSum C C0 Y (t + 1) =
          ((Φ ∘ proj) ∘ (shift (Fin M₀ → Fin 2))) ∘ (fun ω' n ↦ Y n ω') := by
        funext ω'
        simp only [mkvLimitPartialSum_def, Function.comp_apply, Φ, shift_apply, proj]
        rw [← Fin.sum_univ_eq_sum_range]
      have hX_map : P.map (fun ω ↦ linearMkvProcess C 0
            (fun s ↦ C0.mulVec (fun m ↦ opinionVal (X0 s ω m))) (t + 1)) =
          (((markovChainLaw π κ).map proj).map (Kernel.revPrefix t)).map Φ := by
        rw [hX_eq, ← AEMeasurable.map_map_of_aemeasurable
          ((hΦ_m.comp (Kernel.measurable_revPrefix t)).comp hproj_m).aemeasurable hX0.aemeasurable,
          hX0.map_eq, ← Measure.map_map (hΦ_m.comp (Kernel.measurable_revPrefix t)) hproj_m,
          ← Measure.map_map hΦ_m (Kernel.measurable_revPrefix t)]
      have hY_shift :
          (markovChainLaw π (κ.timeReversed π)).map (shift (Fin M₀ → Fin 2)) =
            markovChainLaw π (κ.timeReversed π) :=
        hπ.timeReversed.measurePreserving_shift_markovChainLaw.map_eq
      have hY_map : P'.map (mkvLimitPartialSum C C0 Y (t + 1)) =
          ((markovChainLaw π (κ.timeReversed π)).map proj).map Φ := by
        rw [hY_eq, ← AEMeasurable.map_map_of_aemeasurable
          ((hΦ_m.comp hproj_m).comp measurable_shift).aemeasurable hY.aemeasurable,
          hY.map_eq, ← Measure.map_map (hΦ_m.comp hproj_m) measurable_shift,
          hY_shift, ← Measure.map_map hΦ_m hproj_m]
      rw [hX_map, hY_map, hπ.markovChainLaw_map_prefix_map_revPrefix_eq t]

/-- Convergence in distribution in `MeasureTheory.ProbabilityMeasure E` for any sequence of
random variables that converge almost surely to a limit random variable. -/
private lemma tendsto_probabilityMeasure_map_of_tendsto_ae {Ω' E : Type*} [MeasurableSpace Ω']
    [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω' → E} {Zlim : Ω' → E}
    (hZ : ∀ t, AEMeasurable (Z t) P') (hZlim : AEMeasurable Zlim P')
    (htend : ∀ᵐ ω' ∂P', Tendsto (fun t ↦ Z t ω') atTop (𝓝 (Zlim ω'))) :
    Tendsto (fun t ↦ P'.toProbabilityMeasure.map (Z t)) atTop
      (𝓝 (P'.toProbabilityMeasure.map Zlim)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hmap (t : ℕ) :
      ∫ x, f x ∂(P'.toProbabilityMeasure.map (Z t) : Measure E) =
        ∫ ω', f (Z t ω') ∂P' := by
    change ∫ x, f x ∂(P'.map (Z t)) = ∫ ω', f (Z t ω') ∂P'
    exact integral_map (hZ t) f.continuous.aestronglyMeasurable
  have hlim :
      ∫ x, f x ∂(P'.toProbabilityMeasure.map Zlim : Measure E) =
        ∫ ω', f (Zlim ω') ∂P' := by
    change ∫ x, f x ∂(P'.map Zlim) = ∫ ω', f (Zlim ω') ∂P'
    exact integral_map hZlim f.continuous.aestronglyMeasurable
  simp_rw [hmap, hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun t ↦ (f.continuous.measurable.comp_aemeasurable (hZ t)).aestronglyMeasurable)
    (integrable_const ‖f‖)
    (fun t ↦ Eventually.of_forall fun ω' ↦ f.norm_coe_le_norm (Z t ω'))
    ?_
  filter_upwards [htend] with ω' hω'
  exact (f.continuous.tendsto (Zlim ω')).comp hω'

private lemma measurable_linearMkvProcess_influencer {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (C : Matrix (Fin K) (Fin K) ℝ) (C0 : Matrix (Fin K) (Fin M₀) ℝ) (p0 : Fin K → ℝ)
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} (hX0_m : ∀ t, Measurable (X0 t)) (t : ℕ) :
    Measurable (fun ω ↦ linearMkvProcess C p0
      (fun s ↦ C0.mulVec (fun m ↦ opinionVal (X0 s ω m))) t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
      have hP0_m : Measurable (fun ω ↦ C0.mulVec (fun m ↦ opinionVal (X0 t ω m))) := by
        refine measurable_pi_iff.mpr fun k ↦ ?_
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun m _ ↦ measurable_const.mul
          (measurable_opinionVal.comp ((measurable_pi_apply m).comp (hX0_m t)))
      have hC_m : Measurable (fun v : Fin K → ℝ ↦ C.mulVec v) := by
        refine measurable_pi_iff.mpr fun k ↦ ?_
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum _ fun l _ ↦ measurable_const.mul (measurable_pi_apply l)
      exact (hC_m.comp ih).add hP0_m

/-- Under `‖C‖ < 1`, stationary Markov influencers `X0 ~ Markov(π, κ)`, and time-reversed
`Y ~ Markov(π, κ.timeReversed π)`, the distribution of `linearMkvProcess C 0 P0 t` converges
weakly in `ProbabilityMeasure (Fin K → ℝ)` to the law of `mkvLimitOpinion C C0 Y`. -/
theorem tendsto_law_linearMkvProcess_zero_mkvLimitOpinion {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : ‖C‖ < 1) (C0 : Matrix (Fin K) (Fin M₀) ℝ)
    {κ : Kernel (Fin M₀ → Fin 2) (Fin M₀ → Fin 2)} [IsMarkovKernel κ]
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω) (markovChainLaw π κ) P)
    (hY : HasLaw (fun ω' n ↦ Y n ω')
      (@markovChainLaw _ _ π (κ.timeReversed π) hπ.isMarkovKernel_timeReversed) P')
    (hY_m : ∀ t, Measurable (Y t)) :
    Tendsto
      (fun t ↦ P.toProbabilityMeasure.map (fun ω ↦ linearMkvProcess C 0
        (fun s ↦ C0.mulVec (fun m ↦ opinionVal (X0 s ω m))) t))
      atTop
      (𝓝 (P'.toProbabilityMeasure.map (mkvLimitOpinion C C0 Y))) := by
  have hpart_m : ∀ t, AEMeasurable (mkvLimitPartialSum C C0 Y t) P' :=
    fun t ↦ (measurable_mkvLimitPartialSum C C0 hY_m t).aemeasurable
  have hconv := tendsto_probabilityMeasure_map_of_tendsto_ae hpart_m
    (measurable_mkvLimitOpinion hC C0 hY_m).aemeasurable
    (Eventually.of_forall fun ω' ↦ tendsto_mkvLimitPartialSum hC C0 Y ω')
  refine hconv.congr fun t ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  exact (map_linearMkvProcess_zero_eq_map_partialSum C C0 hπ hX0 hY t).symm

/-- Convergence in distribution from an arbitrary initial state `p0`: because `C ^ t *ᵥ p0 → 0`
under `‖C‖ < 1`, the law of `linearMkvProcess C p0 P0 t` converges weakly to the same limit
`mkvLimitOpinion C C0 Y` regardless of `p0`. -/
theorem tendsto_law_linearMkvProcess_mkvLimitOpinion {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : ‖C‖ < 1) (C0 : Matrix (Fin K) (Fin M₀) ℝ)
    (p0 : Fin K → ℝ)
    {κ : Kernel (Fin M₀ → Fin 2) (Fin M₀ → Fin 2)} [IsMarkovKernel κ]
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω) (markovChainLaw π κ) P)
    (hY : HasLaw (fun ω' n ↦ Y n ω')
      (@markovChainLaw _ _ π (κ.timeReversed π) hπ.isMarkovKernel_timeReversed) P')
    (hX0_m : ∀ t, Measurable (X0 t)) (hY_m : ∀ t, Measurable (Y t)) :
    Tendsto
      (fun t ↦ P.toProbabilityMeasure.map (fun ω ↦ linearMkvProcess C p0
        (fun s ↦ C0.mulVec (fun m ↦ opinionVal (X0 s ω m))) t))
      atTop
      (𝓝 (P'.toProbabilityMeasure.map (mkvLimitOpinion C C0 Y))) := by
  let Z : ℕ → Ω' → Fin K → ℝ := fun t ω' ↦ (C ^ t).mulVec p0 + mkvLimitPartialSum C C0 Y t ω'
  have hZ_m : ∀ t, AEMeasurable (Z t) P' := fun t ↦
    (measurable_const.add (measurable_mkvLimitPartialSum C C0 hY_m t)).aemeasurable
  have hpow_zero : Tendsto (fun t : ℕ ↦ (C ^ t).mulVec p0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun t : ℕ ↦ C ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hC
    have hnorm_pow : Tendsto (fun t : ℕ ↦ (K : ℝ) * ‖C ^ t‖ * ‖p0‖) atTop (𝓝 0) := by
      simpa using ((tendsto_norm_zero.comp hpow).const_mul (K : ℝ)).mul_const ‖p0‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_mulVec_le_card_mul_frobenius (C ^ t) p0) hnorm_pow
  have hconv := tendsto_probabilityMeasure_map_of_tendsto_ae hZ_m
    (measurable_mkvLimitOpinion hC C0 hY_m).aemeasurable
    (Eventually.of_forall fun ω' ↦ by
      simpa using hpow_zero.add (tendsto_mkvLimitPartialSum hC C0 Y ω'))
  refine hconv.congr fun t ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  have hshift_Pt : (fun ω ↦ linearMkvProcess C p0
        (fun s ↦ C0.mulVec (fun m ↦ opinionVal (X0 s ω m))) t) =
      (fun v ↦ (C ^ t).mulVec p0 + v) ∘
        (fun ω ↦ linearMkvProcess C 0
          (fun s ↦ C0.mulVec (fun m ↦ opinionVal (X0 s ω m))) t) := by
    funext ω
    simp only [Function.comp_apply, linearMkvProcess_eq_add_sum, Matrix.mulVec_zero, zero_add]
  have hshift_Z : Z t = (fun v ↦ (C ^ t).mulVec p0 + v) ∘ mkvLimitPartialSum C C0 Y t := rfl
  have hadd_m : Measurable (fun v : Fin K → ℝ ↦ (C ^ t).mulVec p0 + v) :=
    measurable_const.add measurable_id
  change P'.map (Z t) = P.map _
  rw [hshift_Pt, hshift_Z, ← Measure.map_map hadd_m
    (measurable_linearMkvProcess_influencer C C0 0 hX0_m t),
    ← Measure.map_map hadd_m (measurable_mkvLimitPartialSum C C0 hY_m t),
    map_linearMkvProcess_zero_eq_map_partialSum C C0 hπ hX0 hY t]

/-- Convergence in distribution of `mkvPublicOpinion`: under `IsLinearMeanFieldSetup`,
synchronized updates `h = 1`, and stationary Markov major influencers `X0 ~ Markov(π, κ)`, the
law of `mkvPublicOpinion P c χ X0 B t` converges weakly in `ProbabilityMeasure (Fin K → ℝ)` to
the law of `mkvLimitOpinion`. -/
theorem tendsto_law_mkvPublicOpinion_mkvLimitOpinion {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {N K M₀ : ℕ} [NeZero N]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P c c0 (χ 0))
    {κ : Kernel (Fin M₀ → Fin 2) (Fin M₀ → Fin 2)} [IsMarkovKernel κ]
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω) (markovChainLaw π κ) P)
    (hY : HasLaw (fun ω' n ↦ Y n ω')
      (@markovChainLaw _ _ π (κ.timeReversed π) hπ.isMarkovKernel_timeReversed) P')
    (hY_m : ∀ t, Measurable (Y t)) :
    Tendsto
      (fun t ↦ P.toProbabilityMeasure.map (mkvPublicOpinion P c χ X0 B t))
      atTop
      (𝓝 (P'.toProbabilityMeasure.map (mkvLimitOpinion (linearPeerMatrix P c (χ 0))
        (linearInfluencerMatrix P c0 (χ 0)) Y))) := by
  let p0 : Fin K → ℝ := fun k ↦
    P.real {ω' | (χ 0 ω').initOpinion = 1 ∧ (χ 0 ω').community = k}
  have hlin_conv := tendsto_law_linearMkvProcess_mkvLimitOpinion
    (frobenius_norm_linearPeerMatrix_lt_one hlin) (linearInfluencerMatrix P c0 (χ 0))
    p0 hπ hX0 hY hiid.2.1 hY_m
  refine hlin_conv.congr fun t ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  have hae : (fun ω ↦ linearMkvProcess (linearPeerMatrix P c (χ 0)) p0
        (fun s ↦ (linearInfluencerMatrix P c0 (χ 0)).mulVec (fun m ↦ opinionVal (X0 s ω m))) t)
      =ᵐ[P] mkvPublicOpinion P c χ X0 B t :=
    (mkvPublicOpinion_ae_eq_linearMkvProcess hiid hclocks hlin t).mono fun _ h ↦ h.symm
  exact Measure.map_congr hae

end ConvergenceInDistribution

/-! ### Limiting expectation and single-class variance formula -/

section MomentsAndVariance

/-- Each time marginal of a stationary Markov chain has law equal to the invariant measure `π`. -/
lemma hasLaw_eval_of_invariant {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    (hπ : κ.Invariant π) {X : ℕ → Ω → S}
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw π κ) P) (t : ℕ) :
    HasLaw (X t) π P := by
  have h1 : HasLaw (X t) ((markovChainLaw π κ).map fun w ↦ w t) P :=
    (hasLaw_map (measurable_pi_apply t).aemeasurable).comp hX
  rwa [Measure.markovChainLaw_map_eval, hπ.pow_comp t] at h1

private lemma hasLaw_pair_timeReversed_swap {Ω Ω' S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {P : Measure Ω} {P' : Measure Ω'}
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {X0 : ℕ → Ω → S} {Y : ℕ → Ω' → S}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω) (markovChainLaw π κ) P)
    (hY : HasLaw (fun ω' n ↦ Y n ω')
      (@markovChainLaw _ _ π (κ.timeReversed π) hπ.isMarkovKernel_timeReversed) P')
    (s k : ℕ) :
    P'.map (fun ω' ↦ (Y (s + 1) ω', Y (s + k + 1) ω')) =
      P.map (fun ω ↦ (X0 k ω, X0 0 ω)) := by
  let _ : IsMarkovKernel (κ.timeReversed π) := hπ.isMarkovKernel_timeReversed
  let proj : (ℕ → S) → (Fin (k + 1) → S) := fun x (i : Fin (k + 1)) ↦ x i.1
  let endpoints : (Fin (k + 1) → S) → S × S := fun w ↦ (w 0, w (Fin.last k))
  have hproj_m : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hend_m : Measurable endpoints :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply (Fin.last k))
  have hY_shift := hY.processShift_markovChainLaw hπ.timeReversed (s + 1)
  have hY_eq : (fun ω' ↦ (Y (s + 1) ω', Y (s + k + 1) ω')) =
      (endpoints ∘ proj) ∘ processShift Y (s + 1) := by
    funext ω'
    simp only [Function.comp_apply, endpoints, proj, processShift_apply, Fin.val_zero,
      Fin.val_last, add_zero]
    congr 1; congr 1; omega
  have hX_eq : (fun ω ↦ (X0 k ω, X0 0 ω)) =
      ((endpoints ∘ Kernel.revPrefix k) ∘ proj) ∘ (fun ω n ↦ X0 n ω) := by
    funext ω
    simp [Function.comp_apply, endpoints, Kernel.revPrefix_apply, proj]
  rw [hY_eq, ← AEMeasurable.map_map_of_aemeasurable (hend_m.comp hproj_m).aemeasurable
    hY_shift.aemeasurable, hY_shift.map_eq, ← Measure.map_map hend_m hproj_m,
    hX_eq, ← AEMeasurable.map_map_of_aemeasurable
      ((hend_m.comp (Kernel.measurable_revPrefix k)).comp hproj_m).aemeasurable hX0.aemeasurable,
    hX0.map_eq, ← Measure.map_map (hend_m.comp (Kernel.measurable_revPrefix k)) hproj_m,
    ← Measure.map_map hend_m (Kernel.measurable_revPrefix k),
    hπ.markovChainLaw_map_prefix_map_revPrefix_eq k]

/-- Boundedness and integrability of a linear functional of major-influencer opinions. -/
lemma integrable_mulVec_opinion {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] (A : Matrix (Fin K) (Fin M₀) ℝ)
    {X : Ω → Fin M₀ → Fin 2} (hX : Measurable X) :
    Integrable (fun ω ↦ A.mulVec (fun m ↦ opinionVal (X ω m))) P := by
  have hm : Measurable (fun ω ↦ A.mulVec (fun m ↦ opinionVal (X ω m))) := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun m _ ↦ measurable_const.mul
      (measurable_opinionVal.comp ((measurable_pi_apply m).comp hX))
  exact Integrable.of_bound hm.aestronglyMeasurable
    (∑ k : Fin K, ∑ m : Fin M₀, |A k m|)
    (Eventually.of_forall fun ω ↦ norm_influencer_mulVec_le A (X ω))

/-- Stationary expectation formula: under `‖C‖ < 1` and stationary Markov influencers
`X0 ~ Markov(π, κ)` with time reversal `Y ~ Markov(π, κ.timeReversed π)`,
$\mathbb{E}[\mathbf{P}_\infty] = (I_K - C)^{-1} \mathbb{E}[\mathbf{P}^0(0)]$. -/
theorem integral_mkvLimitOpinion_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {K M₀ : ℕ} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : ‖C‖ < 1) (C0 : Matrix (Fin K) (Fin M₀) ℝ)
    {κ : Kernel (Fin M₀ → Fin 2) (Fin M₀ → Fin 2)} [IsMarkovKernel κ]
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω) (markovChainLaw π κ) P)
    (hY : HasLaw (fun ω' n ↦ Y n ω')
      (@markovChainLaw _ _ π (κ.timeReversed π) hπ.isMarkovKernel_timeReversed) P')
    (hY_m : ∀ t, Measurable (Y t)) :
    ∫ ω', mkvLimitOpinion C C0 Y ω' ∂P' =
      (1 - C)⁻¹.mulVec (∫ ω, C0.mulVec (fun m ↦ opinionVal (X0 0 ω m)) ∂P) := by
  let _ : IsMarkovKernel (κ.timeReversed π) := hπ.isMarkovKernel_timeReversed
  let μ0 : Fin K → ℝ := ∫ ω, C0.mulVec (fun m ↦ opinionVal (X0 0 ω m)) ∂P
  let f : ℕ → Ω' → Fin K → ℝ := fun t ω' ↦
    (C ^ t).mulVec (C0.mulVec (fun m ↦ opinionVal (Y (t + 1) ω' m)))
  have hY_law (t : ℕ) : IdentDistrib (Y (t + 1)) (X0 0) P' P :=
    (hasLaw_eval_of_invariant hπ.timeReversed hY (t + 1)).identDistrib
      (hasLaw_eval_of_invariant hπ hX0 0)
  have hf_int (t : ℕ) : Integrable (f t) P' := by
    have heq : f t = fun ω' ↦ ((C ^ t) * C0).mulVec (fun m ↦ opinionVal (Y (t + 1) ω' m)) :=
      funext fun ω' ↦ Matrix.mulVec_mulVec (fun m ↦ opinionVal (Y (t + 1) ω' m)) (C ^ t) C0
    rw [heq]
    exact integrable_mulVec_opinion ((C ^ t) * C0) (hY_m (t + 1))
  have hf_norm_sum : Summable (fun t : ℕ ↦ ∫ ω', ‖f t ω'‖ ∂P') := by
    let B : ℝ := (K : ℝ) * ∑ k : Fin K, ∑ m : Fin M₀, |C0 k m|
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ ?_) ((summable_geometric_of_lt_one (norm_nonneg C) hC).mul_left B)
    calc
      ∫ ω', ‖f t ω'‖ ∂P' ≤ ∫ _ω', B * ‖C‖ ^ t ∂P' :=
        integral_mono (hf_int t).norm (integrable_const _)
          (fun ω' ↦ norm_mkvLimitOpinion_term_le C C0 (Y (t + 1) ω') t)
      _ = B * ‖C‖ ^ t := by simp
  have htsum_eq : ∫ ω', mkvLimitOpinion C C0 Y ω' ∂P' = ∑' t : ℕ, ∫ ω', f t ω' ∂P' :=
    integral_tsum (fun t ↦ (hf_int t).aestronglyMeasurable)
      (by
        have h_enn : ∑' t : ℕ, ∫⁻ ω', ‖f t ω'‖ₑ ∂P' =
            ENNReal.ofReal (∑' t : ℕ, ∫ ω', ‖f t ω'‖ ∂P') := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            hf_norm_sum]
          congr 1; ext t
          exact (ofReal_integral_norm_eq_lintegral_eNorm (hf_int t)).symm
        rw [h_enn]
        exact ENNReal.ofReal_ne_top)
  have hterm (t : ℕ) : ∫ ω', f t ω' ∂P' = (C ^ t).mulVec μ0 := by
    let L : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) := (Matrix.mulVecLin (C ^ t)).toContinuousLinearMap
    have hg_int : Integrable (fun ω' ↦ C0.mulVec (fun m ↦ opinionVal (Y (t + 1) ω' m))) P' :=
      integrable_mulVec_opinion C0 (hY_m (t + 1))
    have hL : ∫ ω', L (C0.mulVec (fun m ↦ opinionVal (Y (t + 1) ω' m))) ∂P' =
        L (∫ ω', C0.mulVec (fun m ↦ opinionVal (Y (t + 1) ω' m)) ∂P') :=
      L.integral_comp_comm hg_int
    have hφ_m : Measurable (fun y : Fin M₀ → Fin 2 ↦ C0.mulVec (fun m ↦ opinionVal (y m))) :=
      .of_discrete
    have hid_int : ∫ ω', C0.mulVec (fun m ↦ opinionVal (Y (t + 1) ω' m)) ∂P' = μ0 :=
      ((hY_law t).comp hφ_m).integral_eq
    simpa [L, f, hid_int] using hL
  rw [htsum_eq]
  simp_rw [hterm]
  have hinv_tsum : (1 - C)⁻¹ = ∑' t : ℕ, C ^ t := by
    rw [Matrix.nonsing_inv_eq_ringInverse, NormedRing.inverse_one_sub C hC]
    rfl
  rw [hinv_tsum]
  let E : Matrix (Fin K) (Fin K) ℝ →L[ℝ] (Fin K → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A.mulVec μ0
        map_add' := fun A B ↦ Matrix.add_mulVec A B μ0
        map_smul' := fun r A ↦ Matrix.smul_mulVec r A μ0 }
  exact (E.map_tsum (summable_geometric_of_norm_lt_one hC)).symm

/-- Frobenius norm of a `1 × 1` nonnegative real matrix equals its sole entry. -/
lemma frobenius_norm_fin1_eq {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) :
    ‖C‖ = C 0 0 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [Real.sqrt_sq hc0]

/-- Scalar series expansion of `mkvLimitOpinion` in the single-class case `K = 1`. -/
lemma singleClass_mkvLimitOpinion_eq {Ω' : Type*} {M₀ : ℕ}
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ) (Y : ℕ → Ω' → Fin M₀ → Fin 2) (ω' : Ω') :
    mkvLimitOpinion C C0 Y ω' 0 =
      ∑' t : ℕ, (C 0 0) ^ t * (C0.mulVec (fun m ↦ opinionVal (Y (t + 1) ω' m))) 0 := by
  have hC_lt : ‖C‖ < 1 := by rwa [frobenius_norm_fin1_eq hc0]
  have hpow (t : ℕ) : (C ^ t) 0 0 = (C 0 0) ^ t := by
    induction t with
    | zero => simp
    | succ t ih => simp [pow_succ, Matrix.mul_apply, ih]
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).map_tsum
    (summable_mkvLimitOpinion hC_lt C0 Y ω')
  rw [mkvLimitOpinion_def]
  change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) _ = _
  rw [hproj]
  congr 1; ext t
  simp only [ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, hpow]

/-- Summability of a geometric series weighted by a uniformly bounded real sequence. -/
lemma summable_geom_mul_bounded {c M : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {f : ℕ → ℝ} (hf : ∀ t, |f t| ≤ M) : Summable (fun t : ℕ ↦ c ^ t * f t) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hc0 hc1).mul_right M) fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hc0 t)]
    exact mul_le_mul_of_nonneg_left (hf t) (pow_nonneg hc0 t)

/-- Absolute-value bound `|∑' t, c ^ t * f t| ≤ M / (1 - c)` for uniformly bounded `f`. -/
lemma abs_tsum_geom_mul_le {c M : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {f : ℕ → ℝ} (hf : ∀ t, |f t| ≤ M) :
    |∑' t : ℕ, c ^ t * f t| ≤ M / (1 - c) := by
  have hsum := summable_geom_mul_bounded hc0 hc1 hf
  have hgeo : HasSum (fun t : ℕ ↦ c ^ t * M) (M / (1 - c)) := by
    simpa [div_eq_inv_mul, mul_comm] using (hasSum_geometric_of_lt_one hc0 hc1).mul_right M
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  exact (hsum.norm.tsum_le_tsum (fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hc0 t)]
    exact mul_le_mul_of_nonneg_left (hf t) (pow_nonneg hc0 t)) hgeo.summable).trans_eq hgeo.tsum_eq

/-- Uniform `ℓ¹` bound on the single-class influencer driving term `(C0 *ᵥ y) 0`. -/
lemma abs_singleClass_mulVec_le {M₀ : ℕ} (C0 : Matrix (Fin 1) (Fin M₀) ℝ)
    (y : Fin M₀ → Fin 2) :
    |(C0.mulVec (fun m ↦ opinionVal (y m))) 0| ≤ ∑ m : Fin M₀, |C0 0 m| := by
  have h2 : |(C0.mulVec (fun m ↦ opinionVal (y m))) 0| ≤
      ‖C0.mulVec (fun m ↦ opinionVal (y m))‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (C0.mulVec (fun m ↦ opinionVal (y m))) 0
  simpa using h2.trans (norm_influencer_mulVec_le C0 y)

/-- Single-class expectation formula `∫ ω', P_∞ ω' ∂P' = (1 - c)⁻¹ * ∫ ω, P^0(0) ω ∂P`. -/
lemma singleClass_integral_mkvLimitOpinion {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ)
    {κ : Kernel (Fin M₀ → Fin 2) (Fin M₀ → Fin 2)} [IsMarkovKernel κ]
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω) (markovChainLaw π κ) P)
    (hY : HasLaw (fun ω' n ↦ Y n ω')
      (@markovChainLaw _ _ π (κ.timeReversed π) hπ.isMarkovKernel_timeReversed) P')
    (hX0_m : ∀ t, Measurable (X0 t)) (hY_m : ∀ t, Measurable (Y t)) :
    ∫ ω', mkvLimitOpinion C C0 Y ω' 0 ∂P' =
      (1 - C 0 0)⁻¹ * ∫ ω, (C0.mulVec (fun m ↦ opinionVal (X0 0 ω m))) 0 ∂P := by
  have hC_lt : ‖C‖ < 1 := by rwa [frobenius_norm_fin1_eq hc0]
  have hvec := congrFun (integral_mkvLimitOpinion_eq hC_lt C0 hπ hX0 hY hY_m) 0
  have hinv00 : (1 - C)⁻¹ 0 0 = (1 - C 0 0)⁻¹ := by
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv (1 - C)
      ((Matrix.isUnit_iff_isUnit_det _).mp (Units.oneSub C hC_lt).isUnit)) 0) 0
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.sub_apply, Matrix.one_apply_eq] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  let M : ℝ := ∑ m : Fin M₀, |C0 0 m|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun m _ ↦ abs_nonneg _
  have hint_inf : Integrable (mkvLimitOpinion C C0 Y) P' := by
    refine Integrable.of_bound (measurable_mkvLimitOpinion hC_lt C0 hY_m).aestronglyMeasurable
      (M / (1 - C 0 0)) (Eventually.of_forall fun ω' ↦ ?_)
    rw [pi_norm_le_iff_of_nonneg (div_nonneg hM_nn (by linarith))]
    intro k
    have hk : k = 0 := Subsingleton.elim k 0
    rw [hk, Real.norm_eq_abs, singleClass_mkvLimitOpinion_eq hc0 hc1 C0 Y ω']
    exact abs_tsum_geom_mul_le hc0 hc1 fun t ↦ abs_singleClass_mulVec_le C0 _
  have hcoord_l : ∫ ω', mkvLimitOpinion C C0 Y ω' 0 ∂P' =
      (∫ ω', mkvLimitOpinion C C0 Y ω' ∂P') 0 := by
    simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).integral_comp_comm
      hint_inf
  have hcoord_r : (∫ ω, C0.mulVec (fun m ↦ opinionVal (X0 0 ω m)) ∂P) 0 =
      ∫ ω, (C0.mulVec (fun m ↦ opinionVal (X0 0 ω m))) 0 ∂P := by
    simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).integral_comp_comm
      (integrable_mulVec_opinion C0 (hX0_m 0))).symm
  rw [hcoord_l, hvec]
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hinv00, hcoord_r]

private lemma cross_double_sum_tendsto {c M : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {ρ : ℕ → ℝ} (hρ : ∀ k, |ρ k| ≤ M) :
    Tendsto (fun n ↦ ∑ s ∈ Finset.range n, ∑ k ∈ Finset.range (n - 1 - s),
        c ^ (2 * s + k + 1) * ρ (k + 1))
      atTop (𝓝 ((1 - c ^ 2)⁻¹ * ∑' k : ℕ, c ^ (k + 1) * ρ (k + 1))) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (ρ 0)).trans (hρ 0)
  have hc2_lt : c ^ 2 < 1 := by nlinarith
  have hsum_k : Summable (fun k : ℕ ↦ c ^ (k + 1) * ρ (k + 1)) := by
    have h := (summable_geom_mul_bounded hc0 hc1 fun k ↦ hρ (k + 1)).mul_left c
    simpa only [pow_succ', mul_assoc] using h
  let L : ℝ := ∑' k : ℕ, c ^ (k + 1) * ρ (k + 1)
  let tail : ℕ → ℝ := fun m ↦ ∑' k : ℕ, c ^ (k + m + 1) * ρ (k + m + 1)
  have hsplit_s (n s : ℕ) :
      ∑ k ∈ Finset.range (n - 1 - s), c ^ (2 * s + k + 1) * ρ (k + 1) =
        (c ^ 2) ^ s * (L - tail (n - 1 - s)) := by
    have hfactor : ∑ k ∈ Finset.range (n - 1 - s), c ^ (2 * s + k + 1) * ρ (k + 1) =
        (c ^ 2) ^ s * ∑ k ∈ Finset.range (n - 1 - s), c ^ (k + 1) * ρ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, ← mul_assoc, ← pow_add, show 2 * s + k + 1 = 2 * s + (k + 1) by omega]
    have htsum_split := hsum_k.sum_add_tsum_nat_add (n - 1 - s)
    rw [hfactor]; congr 1; linarith [htsum_split]
  have hmain : Tendsto (fun n ↦ (∑ s ∈ Finset.range n, (c ^ 2) ^ s) * L) atTop
      (𝓝 ((1 - c ^ 2)⁻¹ * L)) :=
    (hasSum_geometric_of_lt_one (sq_nonneg c) hc2_lt).tendsto_sum_nat.mul_const L
  have herr : Tendsto (fun n ↦ ∑ s ∈ Finset.range n, (c ^ 2) ^ s * tail (n - 1 - s)) atTop
      (𝓝 0) := by
    let C_tail : ℝ := M / (1 - c)
    have htail_bound (m : ℕ) : |tail m| ≤ C_tail * c ^ (m + 1) := by
      have heq : tail m = c ^ (m + 1) * ∑' k : ℕ, c ^ k * ρ (k + m + 1) := by
        rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
        rw [show k + m + 1 = (m + 1) + k by omega, pow_add, mul_assoc]
      rw [heq, abs_mul, abs_of_nonneg (pow_nonneg hc0 _), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_tsum_geom_mul_le hc0 hc1 fun k ↦ hρ _)
        (pow_nonneg hc0 _)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ C_tail * ((n : ℝ) * c ^ n))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (tendsto_self_mul_const_pow_of_lt_one hc0 hc1).const_mul C_tail)
    rw [Real.norm_eq_abs]
    calc
      |∑ s ∈ Finset.range n, (c ^ 2) ^ s * tail (n - 1 - s)| ≤
          ∑ s ∈ Finset.range n, |(c ^ 2) ^ s * tail (n - 1 - s)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ Finset.range n, C_tail * c ^ n := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hsn : s < n := Finset.mem_range.mp hs
        rw [abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg c) s)]
        calc
          (c ^ 2) ^ s * |tail (n - 1 - s)| ≤ (c ^ 2) ^ s * (C_tail * c ^ (n - 1 - s + 1)) :=
            mul_le_mul_of_nonneg_left (htail_bound _) (pow_nonneg (sq_nonneg c) s)
          _ = C_tail * (c ^ s * c ^ n) := by
            rw [← pow_mul, mul_left_comm, ← pow_add,
              show 2 * s + (n - 1 - s + 1) = s + n by omega, pow_add]
          _ ≤ C_tail * (1 * c ^ n) := by
            have h1 : c ^ s ≤ 1 := pow_le_one₀ hc0 hc1.le
            have h2 : 0 ≤ C_tail := div_nonneg hM_nn (by linarith)
            gcongr
          _ = C_tail * c ^ n := by ring
      _ = C_tail * ((n : ℝ) * c ^ n) := by simp; ring
  have hdiff := hmain.sub herr
  rw [sub_zero] at hdiff
  refine hdiff.congr fun n ↦ ?_
  simp_rw [hsplit_s n, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]

private lemma covariance_geometric_time {Ω : Type*} [MeasurableSpace Ω] {M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {κ : Kernel (Fin M₀ → Fin 2) (Fin M₀ → Fin 2)} [IsMarkovKernel κ]
    {π : Measure (Fin M₀ → Fin 2)} (hπ : κ.Invariant π)
    {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω) (markovChainLaw π κ) P) (hX0_m : ∀ t, Measurable (X0 t))
    (g : (Fin M₀ → Fin 2) → ℝ) (M : ℝ) (hg_bound : ∀ y, |g y| ≤ M)
    {Γ : Ω → ℕ} (hΓ_m : Measurable Γ) (hΓ_indep : IndepFun Γ (fun ω t ↦ X0 t ω) P)
    (hΓ_zero : P.real {ω | Γ ω = 0} = 0)
    (hΓ_succ : ∀ k : ℕ, P.real {ω | Γ ω = k + 1} = (1 - c) * c ^ k) :
    let P0 : ℕ → Ω → ℝ := fun t ω ↦ g (X0 t ω)
    covariance (P0 0) (fun ω ↦ P0 (Γ ω) ω) P =
      (1 - c) * ∑' k : ℕ, c ^ k * covariance (P0 0) (P0 (k + 1)) P := by
  intro P0
  have hg_m : Measurable g := .of_discrete
  have hM_nn : 0 ≤ M := (abs_nonneg (g fun _ ↦ 0)).trans (hg_bound _)
  let μ0 : ℝ := ∫ ω, P0 0 ω ∂P
  have hmean_k (t : ℕ) : ∫ ω, P0 t ω ∂P = μ0 :=
    (((hasLaw_eval_of_invariant hπ hX0 t).identDistrib
      (hasLaw_eval_of_invariant hπ hX0 0)).comp hg_m).integral_eq
  have hP0_memLp (t : ℕ) : MemLp (P0 t) 2 P :=
    MemLp.of_bound (hg_m.comp (hX0_m t)).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs, P0] using hg_bound _)
  have hP0Γ_m : Measurable (fun ω ↦ P0 (Γ ω) ω) := by
    have hev : Measurable (fun p : ℕ × (ℕ → Fin M₀ → Fin 2) ↦ g (p.2 p.1)) :=
      hg_m.comp (measurable_from_prod_countable_right fun k ↦ measurable_pi_apply k)
    exact hev.comp (hΓ_m.prodMk (measurable_pi_iff.mpr hX0_m))
  have hP0Γ_memLp : MemLp (fun ω ↦ P0 (Γ ω) ω) 2 P :=
    MemLp.of_bound hP0Γ_m.aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs, P0] using hg_bound _)
  have hpart (n : ℕ) : MeasurableSet {ω | Γ ω = n} := measurableSet_eq_fun hΓ_m measurable_const
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦ {ω | Γ ω = n}) := fun _ _ hmn ↦
    Set.disjoint_left.mpr fun _ hm hn ↦ hmn (hm.symm.trans hn)
  have hunion : (⋃ n : ℕ, {ω | Γ ω = n}) = Set.univ := by ext ω; simp
  have hmeas0 : P {ω | Γ ω = 0} = 0 :=
    (measureReal_eq_zero_iff (μ := P) (s := {ω | Γ ω = 0})).mp hΓ_zero
  have hindep_setInt (k : ℕ) (φ : (ℕ → Fin M₀ → Fin 2) → ℝ) (hφ_m : Measurable φ) :
      ∫ ω in {ω | Γ ω = k + 1}, φ (fun t ↦ X0 t ω) ∂P =
        ((1 - c) * c ^ k) * ∫ ω, φ (fun t ↦ X0 t ω) ∂P := by
    let ind : Ω → ℝ := fun ω ↦ if Γ ω = k + 1 then 1 else 0
    have hind_eq : ∫ ω in {ω | Γ ω = k + 1}, φ (fun t ↦ X0 t ω) ∂P =
        ∫ ω, ind ω * φ (fun t ↦ X0 t ω) ∂P := by
      rw [← integral_indicator (hpart (k + 1))]; congr 1; ext ω; simp [ind, Set.indicator]
    rw [hind_eq]
    have hψ_m : Measurable (fun n : ℕ ↦ if n = k + 1 then (1 : ℝ) else 0) := .of_discrete
    have hmul := (hΓ_indep.comp hψ_m hφ_m).integral_mul_eq_mul_integral
      (hψ_m.comp hΓ_m).aestronglyMeasurable
      (hφ_m.comp (measurable_pi_iff.mpr hX0_m)).aestronglyMeasurable
    have hind_int : ∫ ω, ind ω ∂P = (1 - c) * c ^ k := by
      have h1 : ind = {ω | Γ ω = k + 1}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [ind, Set.indicator]
      rw [h1, integral_indicator_const (1 : ℝ) (hpart (k + 1)), smul_eq_mul, mul_one, hΓ_succ k]
    simpa only [Function.comp_def, Pi.mul_apply, ind, hind_int] using hmul
  have hmean_Γ : ∫ ω, P0 (Γ ω) ω ∂P = μ0 := by
    have hsucc (k : ℕ) : ∫ ω in {ω | Γ ω = k + 1}, P0 (Γ ω) ω ∂P = ((1 - c) * c ^ k) * μ0 := by
      have hcongr : ∫ ω in {ω | Γ ω = k + 1}, P0 (Γ ω) ω ∂P =
          ∫ ω in {ω | Γ ω = k + 1}, P0 (k + 1) ω ∂P :=
        setIntegral_congr_fun (hpart (k + 1)) fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq] at hω; rw [hω]
      rw [hcongr]
      simpa [P0, hmean_k (k + 1)] using hindep_setInt k (fun x ↦ g (x (k + 1)))
        (hg_m.comp (measurable_pi_apply (k + 1)))
    have hsum_int := integral_iUnion hpart hdisj (hP0Γ_memLp.integrable one_le_two).integrableOn
    rw [hunion, setIntegral_univ] at hsum_int
    have hsumm : Summable (fun n : ℕ ↦ ∫ ω in {ω | Γ ω = n}, P0 (Γ ω) ω ∂P) :=
      (summable_nat_add_iff 1).mp <| by
        simp_rw [hsucc]
        exact ((summable_geometric_of_lt_one hc0 hc1).mul_left (1 - c)).mul_right μ0
    have h0 : ∫ ω in {ω | Γ ω = 0}, P0 (Γ ω) ω ∂P = 0 := by
      rw [Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure]
    rw [hsum_int, hsumm.tsum_eq_zero_add, h0, zero_add]
    simp_rw [hsucc, mul_assoc]
    rw [tsum_mul_left, tsum_mul_right, (hasSum_geometric_of_lt_one hc0 hc1).tsum_eq]
    have h1c : 1 - c ≠ 0 := by linarith
    field_simp [h1c]
  have hρ_bound (k : ℕ) : |covariance (P0 0) (P0 k) P| ≤ (M + |μ0|) ^ 2 := by
    have heq : covariance (P0 0) (P0 k) P = ∫ ω, (P0 0 ω - μ0) * (P0 k ω - μ0) ∂P := by
      simp only [covariance, hmean_k k, μ0]
    rw [heq]
    calc
      |∫ ω, (P0 0 ω - μ0) * (P0 k ω - μ0) ∂P| ≤
          ∫ ω, |(P0 0 ω - μ0) * (P0 k ω - μ0)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, (M + |μ0|) ^ 2 ∂P :=
        integral_mono ((((hP0_memLp 0).sub (memLp_const μ0)).integrable_mul
          ((hP0_memLp k).sub (memLp_const μ0))).abs) (integrable_const _) fun ω ↦ by
            rw [abs_mul, pow_two]
            exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hg_bound _) le_rfl))
              ((abs_sub _ _).trans (add_le_add (hg_bound _) le_rfl)) (abs_nonneg _) (by positivity)
      _ = (M + |μ0|) ^ 2 := by simp
  have hprod_eq (k : ℕ) :
      ∫ ω in {ω | Γ ω = k + 1}, (P0 0 ω - μ0) * (P0 (Γ ω) ω - μ0) ∂P =
        ((1 - c) * c ^ k) * covariance (P0 0) (P0 (k + 1)) P := by
    have hcongr : ∫ ω in {ω | Γ ω = k + 1}, (P0 0 ω - μ0) * (P0 (Γ ω) ω - μ0) ∂P =
        ∫ ω in {ω | Γ ω = k + 1}, (P0 0 ω - μ0) * (P0 (k + 1) ω - μ0) ∂P :=
      setIntegral_congr_fun (hpart (k + 1)) fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω; rw [hω]
    rw [hcongr]
    have hφ_m : Measurable (fun x : ℕ → Fin M₀ → Fin 2 ↦ (g (x 0) - μ0) * (g (x (k + 1)) - μ0)) :=
      ((hg_m.comp (measurable_pi_apply 0)).sub measurable_const).mul
        ((hg_m.comp (measurable_pi_apply (k + 1))).sub measurable_const)
    have hstep := hindep_setInt k _ hφ_m
    simpa only [P0, covariance, hmean_k (k + 1), μ0] using hstep
  have hcov_int : covariance (P0 0) (fun ω ↦ P0 (Γ ω) ω) P =
      ∫ ω, (P0 0 ω - μ0) * (P0 (Γ ω) ω - μ0) ∂P := by
    simp only [covariance, hmean_Γ, μ0]
  rw [hcov_int]
  have hf_int : Integrable (fun ω ↦ (P0 0 ω - μ0) * (P0 (Γ ω) ω - μ0)) P :=
    ((hP0_memLp 0).sub (memLp_const μ0)).integrable_mul (hP0Γ_memLp.sub (memLp_const μ0))
  have hsum_cov := integral_iUnion hpart hdisj hf_int.integrableOn
  rw [hunion, setIntegral_univ] at hsum_cov
  have hsumm_cov : Summable (fun n : ℕ ↦
      ∫ ω in {ω | Γ ω = n}, (P0 0 ω - μ0) * (P0 (Γ ω) ω - μ0) ∂P) :=
    (summable_nat_add_iff 1).mp <| by
      simp_rw [hprod_eq, mul_assoc]
      exact (summable_geom_mul_bounded hc0 hc1 fun k ↦ hρ_bound (k + 1)).mul_left (1 - c)
  have h0_cov : ∫ ω in {ω | Γ ω = 0}, (P0 0 ω - μ0) * (P0 (Γ ω) ω - μ0) ∂P = 0 := by
    rw [Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure]
  rw [hsum_cov, hsumm_cov.tsum_eq_zero_add, h0_cov, zero_add]
  simp_rw [hprod_eq, mul_assoc]
  rw [tsum_mul_left]

/-- Single-class variance formula: for a single class `K = 1` with `c = C 0 0 ∈ [0, 1)`,
stationary Markov influencers `X0 ~ Markov(π, κ)`, time reversal `Y ~ Markov(π, κ.timeReversed π)`,
and any positive geometric random variable `Γ : Ω → ℕ` with parameter `1 - c` independent of the
trajectory `X0`, $\mathrm{Var}(P_\infty) = (1 - c^2)^{-1} [\mathrm{Var}(P^0(0)) +
\frac{2c}{1 - c} \mathrm{Cov}(P^0(0), P^0(\Gamma))]$. -/
theorem variance_mkvLimitOpinion_singleClass_eq {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {C : Matrix (Fin 1) (Fin 1) ℝ} (hc0 : 0 ≤ C 0 0) (hc1 : C 0 0 < 1)
    (C0 : Matrix (Fin 1) (Fin M₀) ℝ)
    {κ : Kernel (Fin M₀ → Fin 2) (Fin M₀ → Fin 2)} [IsMarkovKernel κ]
    {π : Measure (Fin M₀ → Fin 2)} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {Y : ℕ → Ω' → Fin M₀ → Fin 2}
    (hX0 : HasLaw (fun ω n ↦ X0 n ω) (markovChainLaw π κ) P)
    (hY : HasLaw (fun ω' n ↦ Y n ω')
      (@markovChainLaw _ _ π (κ.timeReversed π) hπ.isMarkovKernel_timeReversed) P')
    (hX0_m : ∀ t, Measurable (X0 t)) (hY_m : ∀ t, Measurable (Y t))
    {Γ : Ω → ℕ} (hΓ_m : Measurable Γ)
    (hΓ_indep : IndepFun Γ (fun ω t ↦ X0 t ω) P)
    (hΓ_zero : P.real {ω | Γ ω = 0} = 0)
    (hΓ_succ : ∀ k : ℕ, P.real {ω | Γ ω = k + 1} = (1 - C 0 0) * (C 0 0) ^ k) :
    let c : ℝ := C 0 0
    let P_inf : Ω' → ℝ := fun ω' ↦ mkvLimitOpinion C C0 Y ω' 0
    let P0 : ℕ → Ω → ℝ := fun t ω ↦ (C0.mulVec (fun m ↦ opinionVal (X0 t ω m))) 0
    variance P_inf P' =
      (1 - c ^ 2)⁻¹ *
        (variance (P0 0) P + (2 * c / (1 - c)) * covariance (P0 0) (fun ω ↦ P0 (Γ ω) ω) P) := by
  let _ : IsMarkovKernel (κ.timeReversed π) := hπ.isMarkovKernel_timeReversed
  intro c P_inf P0
  have hC_lt : ‖C‖ < 1 := by rwa [frobenius_norm_fin1_eq hc0]
  let g : (Fin M₀ → Fin 2) → ℝ := fun y ↦ (C0.mulVec (fun m ↦ opinionVal (y m))) 0
  have hg_m : Measurable g := .of_discrete
  let M : ℝ := ∑ m : Fin M₀, |C0 0 m|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun m _ ↦ abs_nonneg _
  have hg_bound (y : Fin M₀ → Fin 2) : |g y| ≤ M := abs_singleClass_mulVec_le C0 y
  let μ0 : ℝ := ∫ ω, P0 0 ω ∂P
  let Z : ℕ → Ω' → ℝ := fun t ω' ↦ g (Y (t + 1) ω') - μ0
  have hZ_m (t : ℕ) : Measurable (Z t) := (hg_m.comp (hY_m (t + 1))).sub measurable_const
  have hZ_bound (t : ℕ) (ω' : Ω') : |Z t ω'| ≤ M + |μ0| :=
    (abs_sub _ _).trans (add_le_add (hg_bound _) le_rfl)
  have hZ_memLp (t : ℕ) : MemLp (Z t) 2 P' :=
    MemLp.of_bound (hZ_m t).aestronglyMeasurable (M + |μ0|)
      (Eventually.of_forall fun ω' ↦ by simpa [Real.norm_eq_abs] using hZ_bound t ω')
  have hP_inf_eq (ω' : Ω') : P_inf ω' = ∑' t : ℕ, c ^ t * g (Y (t + 1) ω') :=
    singleClass_mkvLimitOpinion_eq hc0 hc1 C0 Y ω'
  have hmean_inf : ∫ ω', P_inf ω' ∂P' = (1 - c)⁻¹ * μ0 :=
    singleClass_integral_mkvLimitOpinion hc0 hc1 C0 hπ hX0 hY hX0_m hY_m
  have hP_inf_sub (ω' : Ω') : P_inf ω' - ∫ x, P_inf x ∂P' = ∑' t : ℕ, c ^ t * Z t ω' := by
    rw [hP_inf_eq ω', hmean_inf]
    have hsum1 := summable_geom_mul_bounded hc0 hc1 fun t ↦ hg_bound (Y (t + 1) ω')
    have hsum2 : HasSum (fun t : ℕ ↦ c ^ t * μ0) ((1 - c)⁻¹ * μ0) :=
      (hasSum_geometric_of_lt_one hc0 hc1).mul_right μ0
    rw [← hsum2.tsum_eq, ← hsum1.tsum_sub hsum2.summable]
    congr 1; ext t; simp only [Z]; ring
  let S : ℕ → Ω' → ℝ := fun n ω' ↦ ∑ t ∈ Finset.range n, c ^ t * Z t ω'
  have hvar_lim : Tendsto (fun n ↦ ∫ ω', (S n ω') ^ 2 ∂P') atTop (𝓝 (variance P_inf P')) := by
    have hP_inf_m : Measurable P_inf :=
      (measurable_pi_apply 0).comp (measurable_mkvLimitOpinion hC_lt C0 hY_m)
    rw [variance_eq_integral hP_inf_m.aemeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ((M + |μ0|) / (1 - c)) ^ 2)
      (fun n ↦ ((Finset.measurable_sum _ fun t _ ↦
        measurable_const.mul (hZ_m t)).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun ω' ↦ ?_)
      (Eventually.of_forall fun ω' ↦ by
        rw [hP_inf_sub ω']
        exact ((summable_geom_mul_bounded hc0 hc1 fun t ↦ hZ_bound t ω').hasSum.tendsto_sum_nat).pow
          2)
    rw [Real.norm_eq_abs, abs_sq]
    have hSn : |S n ω'| ≤ (M + |μ0|) / (1 - c) := by
      calc
        |S n ω'| ≤ ∑ t ∈ Finset.range n, |c ^ t * Z t ω'| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.range n, c ^ t * (M + |μ0|) := Finset.sum_le_sum fun t _ ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hc0 t)]
          exact mul_le_mul_of_nonneg_left (hZ_bound t ω') (pow_nonneg hc0 t)
        _ ≤ ∑' t : ℕ, c ^ t * (M + |μ0|) :=
          Summable.sum_le_tsum (Finset.range n) (fun t _ ↦ by positivity)
            ((summable_geometric_of_lt_one hc0 hc1).mul_right (M + |μ0|))
        _ = (M + |μ0|) / (1 - c) := by
          rw [((hasSum_geometric_of_lt_one hc0 hc1).mul_right (M + |μ0|)).tsum_eq]; ring
    have hB_nn : 0 ≤ (M + |μ0|) / (1 - c) :=
      div_nonneg (add_nonneg hM_nn (abs_nonneg μ0)) (by linarith)
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hB_nn]; exact hSn)
  have hZ_zero_mean (t : ℕ) : ∫ ω', Z t ω' ∂P' = 0 := by
    have hid : IdentDistrib (Y (t + 1)) (X0 0) P' P :=
      (hasLaw_eval_of_invariant hπ.timeReversed hY (t + 1)).identDistrib
        (hasLaw_eval_of_invariant hπ hX0 0)
    have hmean_g : ∫ ω', g (Y (t + 1) ω') ∂P' = μ0 := (hid.comp hg_m).integral_eq
    have hg_int : Integrable (fun ω' ↦ g (Y (t + 1) ω')) P' :=
      Integrable.of_bound (hg_m.comp (hY_m (t + 1))).aestronglyMeasurable M
        (Eventually.of_forall fun ω' ↦ by simpa [Real.norm_eq_abs] using hg_bound _)
    rw [integral_sub hg_int (integrable_const μ0), hmean_g, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  let ρ : ℕ → ℝ := fun k ↦ covariance (P0 0) (P0 k) P
  have hcov_Z (s k : ℕ) : ∫ ω', Z s ω' * Z (s + k) ω' ∂P' = ρ k := by
    have hpair := hasLaw_pair_timeReversed_swap hπ hX0 hY s k
    let φ : (Fin M₀ → Fin 2) × (Fin M₀ → Fin 2) → ℝ := fun q ↦ (g q.1 - μ0) * (g q.2 - μ0)
    have hφ_m : Measurable φ := .of_discrete
    have hmap_int : ∫ ω', Z s ω' * Z (s + k) ω' ∂P' =
        ∫ ω, (P0 k ω - μ0) * (P0 0 ω - μ0) ∂P := by
      have hl : ∫ ω', Z s ω' * Z (s + k) ω' ∂P' =
          ∫ q, φ q ∂(P'.map (fun ω' ↦ (Y (s + 1) ω', Y (s + k + 1) ω'))) :=
        (integral_map ((hY_m (s + 1)).prodMk (hY_m (s + k + 1))).aemeasurable
          hφ_m.aestronglyMeasurable).symm
      have hr : ∫ ω, (P0 k ω - μ0) * (P0 0 ω - μ0) ∂P =
          ∫ q, φ q ∂(P.map (fun ω ↦ (X0 k ω, X0 0 ω))) :=
        (integral_map ((hX0_m k).prodMk (hX0_m 0)).aemeasurable hφ_m.aestronglyMeasurable).symm
      rw [hl, hpair, ← hr]
    have hmean_k : ∫ ω, P0 k ω ∂P = μ0 :=
      (((hasLaw_eval_of_invariant hπ hX0 k).identDistrib
        (hasLaw_eval_of_invariant hπ hX0 0)).comp hg_m).integral_eq
    rw [hmap_int]; change _ = covariance (P0 0) (P0 k) P
    rw [covariance_comm]; simp only [covariance, hmean_k, μ0]
  have hSn_sq (n : ℕ) : ∫ ω', (S n ω') ^ 2 ∂P' =
      (∑ s ∈ Finset.range n, (c ^ 2) ^ s) * ρ 0 +
        2 * ∑ s ∈ Finset.range n, ∑ k ∈ Finset.range (n - 1 - s),
          c ^ (2 * s + k + 1) * ρ (k + 1) := by
    have hSn_zero : ∫ ω', S n ω' ∂P' = 0 := by
      rw [integral_finsetSum _ fun t _ ↦ ((hZ_memLp t).integrable one_le_two).const_mul _]
      simp [integral_const_mul, hZ_zero_mean]
    have hSn_m : Measurable (S n) := Finset.measurable_sum _ fun t _ ↦ measurable_const.mul (hZ_m t)
    have hvar_S : ∫ ω', (S n ω') ^ 2 ∂P' =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c ^ i * c ^ j * ∫ ω', Z i ω' * Z j ω' ∂P' := by
      rw [← variance_of_integral_eq_zero hSn_m.aemeasurable hSn_zero,
        variance_fun_sum' (fun t _ ↦ (hZ_memLp t).const_mul (c ^ t))]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
      congr 1; simp [covariance, hZ_zero_mean]
    rw [hvar_S]
    let T : ℕ → ℕ → ℝ := fun i j ↦ c ^ i * c ^ j * ∫ ω', Z i ω' * Z j ω' ∂P'
    have hsym (i j : ℕ) : T i j = T j i := by
      simp only [T]
      have hcomm : (fun ω' ↦ Z i ω' * Z j ω') = fun ω' ↦ Z j ω' * Z i ω' :=
        funext fun _ ↦ mul_comm _ _
      rw [hcomm]; ring
    have hsplit_inner (i : ℕ) (hi : i ∈ Finset.range n) :
        ∑ j ∈ Finset.range n, T i j = (c ^ 2) ^ i * ρ 0 +
          (∑ j ∈ (Finset.range n).filter (· < i), T i j) +
          (∑ j ∈ (Finset.range n).filter (i < ·), T i j) := by
      have herase : (Finset.range n).erase i =
          (Finset.range n).filter (· < i) ∪ (Finset.range n).filter (i < ·) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_filter]
        omega
      have hdisj : Disjoint ((Finset.range n).filter (· < i)) ((Finset.range n).filter (i < ·)) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      conv_lhs => rw [← Finset.insert_erase hi, Finset.sum_insert (Finset.notMem_erase i _),
        herase, Finset.sum_union hdisj]
      have hdiag : T i i = (c ^ 2) ^ i * ρ 0 := by
        have h0 := hcov_Z i 0; simp only [add_zero] at h0
        simp only [T, h0, ← mul_pow, pow_two]
      rw [hdiag]; ring
    change ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, T i j = _
    rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    have hlow_eq : ∑ i ∈ Finset.range n, ∑ j ∈ (Finset.range n).filter (· < i), T i j =
        ∑ s ∈ Finset.range n, ∑ j ∈ (Finset.range n).filter (s < ·), T s j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hlt <;> [exact hsym j s; rfl]
    rw [hlow_eq]
    have hupper (s : ℕ) (hs : s ∈ Finset.range n) :
        ∑ j ∈ (Finset.range n).filter (s < ·), T s j =
          ∑ k ∈ Finset.range (n - 1 - s), c ^ (2 * s + k + 1) * ρ (k + 1) := by
      have hs_lt : s < n := Finset.mem_range.mp hs
      refine Finset.sum_bij (fun j _ ↦ j - s - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; omega
      · intro k hk
        refine ⟨s + k + 1, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        let d : ℕ := j - s - 1
        have hjeq : j = s + (d + 1) := by omega
        have hpow : c ^ s * c ^ j = c ^ (2 * s + d + 1) := by rw [← pow_add]; congr 1; omega
        simp only [T, hpow]
        have hcov' : ∫ ω', Z s ω' * Z j ω' ∂P' = ρ (d + 1) := by rw [hjeq, hcov_Z s (d + 1)]
        rw [hcov']
    rw [Finset.sum_congr rfl hupper]; ring
  have hP0_memLp (t : ℕ) : MemLp (P0 t) 2 P :=
    MemLp.of_bound (hg_m.comp (hX0_m t)).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs, P0, g] using hg_bound _)
  have hρ_bound (k : ℕ) : |ρ k| ≤ (M + |μ0|) ^ 2 := by
    have hmean_k : ∫ ω, P0 k ω ∂P = μ0 :=
      (((hasLaw_eval_of_invariant hπ hX0 k).identDistrib
        (hasLaw_eval_of_invariant hπ hX0 0)).comp hg_m).integral_eq
    have heq : ρ k = ∫ ω, (P0 0 ω - μ0) * (P0 k ω - μ0) ∂P := by
      simp only [ρ, covariance, hmean_k, μ0]
    rw [heq]
    calc
      |∫ ω, (P0 0 ω - μ0) * (P0 k ω - μ0) ∂P| ≤
          ∫ ω, |(P0 0 ω - μ0) * (P0 k ω - μ0)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, (M + |μ0|) ^ 2 ∂P :=
        integral_mono ((((hP0_memLp 0).sub (memLp_const μ0)).integrable_mul
          ((hP0_memLp k).sub (memLp_const μ0))).abs) (integrable_const _) fun ω ↦ by
            rw [abs_mul, pow_two]
            exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hg_bound _) le_rfl))
              ((abs_sub _ _).trans (add_le_add (hg_bound _) le_rfl)) (abs_nonneg _) (by positivity)
      _ = (M + |μ0|) ^ 2 := by simp
  have hc2_lt : c ^ 2 < 1 := by nlinarith
  have hdiag_lim :=
    (hasSum_geometric_of_lt_one (sq_nonneg c) hc2_lt).tendsto_sum_nat.mul_const (ρ 0)
  have hcross_lim := cross_double_sum_tendsto hc0 hc1 hρ_bound
  have hvar_eq_tsum : variance P_inf P' =
      (1 - c ^ 2)⁻¹ * (ρ 0 + 2 * ∑' k : ℕ, c ^ (k + 1) * ρ (k + 1)) := by
    have hlim2 := (hdiag_lim.add (hcross_lim.const_mul 2)).congr fun n ↦ (hSn_sq n).symm
    linarith [tendsto_nhds_unique hvar_lim hlim2]
  have hcov_Γ := covariance_geometric_time hc0 hc1 hπ hX0 hX0_m g M hg_bound hΓ_m hΓ_indep hΓ_zero
    hΓ_succ
  have hL_cross : (∑' k : ℕ, c ^ (k + 1) * ρ (k + 1)) =
      (c / (1 - c)) * covariance (P0 0) (fun ω ↦ P0 (Γ ω) ω) P := by
    have h1c : 1 - c ≠ 0 := by linarith
    have hL : (∑' k : ℕ, c ^ (k + 1) * ρ (k + 1)) = c * ∑' k : ℕ, c ^ k * ρ (k + 1) := by
      simp only [pow_succ', mul_assoc, tsum_mul_left]
    rw [hL]
    change _ = (c / (1 - c)) * covariance (fun ω ↦ g (X0 0 ω)) (fun ω ↦ g (X0 (Γ ω) ω)) P
    rw [hcov_Γ]
    change c * ∑' k : ℕ, c ^ k * ρ (k + 1) =
      (c / (1 - c)) * ((1 - c) * ∑' k : ℕ, c ^ k * ρ (k + 1))
    field_simp [h1c]
  have hρ0 : ρ 0 = variance (P0 0) P := covariance_self (hg_m.comp (hX0_m 0)).aemeasurable
  rw [hvar_eq_tsum, hρ0, hL_cross]; ring

end MomentsAndVariance

end Papers.arxiv_2306_16553
