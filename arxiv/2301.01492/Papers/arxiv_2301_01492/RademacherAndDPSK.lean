module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Loskot, "A Pulse-Shape Binary
   Multiplex Modulation", arXiv:2301.01492 (v1), https://arxiv.org/abs/2301.01492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2301_01492.SequenceDesigns
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Random Rademacher Spreading and Differential PSK for PSBM Modulation

Formalization of Section 4.3 (random Rademacher spreading orthogonality probabilities and
asymptotic vanishing of exact orthogonality) and Section 2 Eq. (13) / Section 4.4 (differential
PSK encoding, PSBM matched-filter recurrence bridge, and unit-modulus decoding) of Pavel Loskot,
"A Pulse-Shape Binary Multiplex Modulation" (`arXiv:2301.01492v1`).

## Main declarations

- `Papers.«arxiv-2301.01492».rademacherVal`, `Papers.«arxiv-2301.01492».rademacherInner`,
  `Papers.«arxiv-2301.01492».rademacherPairPMF`,
  `Papers.«arxiv-2301.01492».rademacherPairPMF_toMeasure_eq_uniformOfFinset`,
  `Papers.«arxiv-2301.01492».rademacherInner_prob_eq`,
  `Papers.«arxiv-2301.01492».rademacher_exact_orthogonality_prob`,
  `Papers.«arxiv-2301.01492».rademacher_exact_orthogonality_prob_tendsto_zero`,
  `Papers.«arxiv-2301.01492».rademacher_near_orthogonality_prob`,
  `Papers.«arxiv-2301.01492».uniformOfFinset_rademacherInner_prob_eq`,
  `Papers.«arxiv-2301.01492».uniformOfFinset_rademacher_exact_orthogonality_prob`,
  `Papers.«arxiv-2301.01492».uniformOfFinset_rademacher_exact_orthogonality_prob_tendsto_zero`,
  `Papers.«arxiv-2301.01492».uniformOfFinset_rademacher_near_orthogonality_prob`,
  `Papers.«arxiv-2301.01492».rademacherVecMeasure`,
  `Papers.«arxiv-2301.01492».rademacherPairPMF_toMeasure_map_eq_rademacherVecMeasure_prod`,
  `Papers.«arxiv-2301.01492».rademacherMeasure_inner_prob_eq`,
  `Papers.«arxiv-2301.01492».rademacherMeasure_exact_orthogonality_prob`,
  `Papers.«arxiv-2301.01492».rademacherMeasure_near_orthogonality_prob`: exact,
  asymptotic vanishing, and central-band near-orthogonality probabilities for uniform i.i.d.
  Rademacher spreading sequences, including direct statements on the product of canonical
  `TauCeti.Probability.rademacherMeasure`.
- `Papers.«arxiv-2301.01492».dpskSymbol`, `Papers.«arxiv-2301.01492».dpskSymbol_zero`,
  `Papers.«arxiv-2301.01492».dpskSymbol_succ`, `Papers.«arxiv-2301.01492».dpskSymbol_eq_prod`,
  `Papers.«arxiv-2301.01492».psbmNoiselessSample_dpskSymbol`,
  `Papers.«arxiv-2301.01492».psbmNoiselessSample_dpskSymbol_with_ref`,
  `Papers.«arxiv-2301.01492».norm_mpskSymbol_eq_one`,
  `Papers.«arxiv-2301.01492».norm_mpskSymbol_scaled_eq_sqrt`,
  `Papers.«arxiv-2301.01492».diffEncodedSymbol`,
  `Papers.«arxiv-2301.01492».diffEncodedSymbol_eq`,
  `Papers.«arxiv-2301.01492».diffDecodedSymbol_eq`: differential PSK phase-state recurrence,
  PSBM noiseless matched-filter bridge, $M$-ary PSK symbol modulus identities, and
  differential decoder identities for all $n \ge 1$.

## Source correspondence

From `main3.tex` (`arXiv:2301.01492v1`):

- Section 4.3 (`\label{eq:43a}`, `\label{eq:43b}`, lines 579–603): Rademacher orthogonality and
  near-orthogonality probabilities and asymptotic vanishing as $N \to \infty$.
- Section 2 (`\label{eq:13}`, line 216–218) and Section 4.4 (lines 612–633, Fig. 6): differential
  PSK recurrence `dpskSymbol`, PSBM matched-filter sample bridge `psbmNoiselessSample_dpskSymbol`
  and `psbmNoiselessSample_dpskSymbol_with_ref`, $M$-ary PSK symbols `norm_mpskSymbol_eq_one` and
  `norm_mpskSymbol_scaled_eq_sqrt`, `diffEncodedSymbol`, and `diffDecodedSymbol_eq`.

## Source statement notes

1. **Section 4.3 (Near-orthogonality probability `\eqref{eq:43b}`, lines 591–598)**: The binomial
   sum for $\mathbb{P}(-M \le \sum_{n=0}^{N-1} c_n^{(1)} c_n^{\ast(2)} \le M)$ is miswritten in
   `\eqref{eq:43b}` with $\binom{N}{n}$ summed over $-M \le n \le M$ (which is zero for $n < 0$
   and sums the lower tail rather than the central mass). Since the number of matching chips is
   $k = (N + n)/2 \in \{0, \ldots, N\}$, the exact probability sums $\binom{N}{(N + n)/2} 2^{-N}$
   over $n \in [-M, M] \cap [-N, N]$ with $N + n$ even (`rademacher_near_orthogonality_prob`,
   `rademacherMeasure_near_orthogonality_prob`).
-/

public section

namespace Papers.arxiv_2301_01492

/-! ### Random Rademacher Spreading Orthogonality Probabilities -/

/-- Maps `Bool` to `±1 : ℤ`. -/
def rademacherVal (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Unfolding equation for `rademacherVal`. -/
@[simp]
theorem rademacherVal_apply (b : Bool) :
    rademacherVal b = if b then 1 else -1 := by
  rfl

/-- Unnormalized inner product `∑ i : Fin N, rademacherVal (ω.1 i) * rademacherVal (ω.2 i)` of
two binary Rademacher vectors of length `N`. -/
def rademacherInner (N : ℕ) (ω : (Fin N → Bool) × (Fin N → Bool)) : ℤ :=
  ∑ i : Fin N, rademacherVal (ω.1 i) * rademacherVal (ω.2 i)

/-- Unfolding equation for `rademacherInner`. -/
@[simp]
theorem rademacherInner_apply (N : ℕ) (ω : (Fin N → Bool) × (Fin N → Bool)) :
    rademacherInner N ω = ∑ i : Fin N, rademacherVal (ω.1 i) * rademacherVal (ω.2 i) := by
  rfl

/-- Uniform probability mass function on pairs of binary Rademacher vectors of length `N`. -/
noncomputable def rademacherPairPMF (N : ℕ) : PMF ((Fin N → Bool) × (Fin N → Bool)) :=
  PMF.ofFintype
    (fun _ ↦ (Fintype.card ((Fin N → Bool) × (Fin N → Bool)) : ENNReal)⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])

/-- Pointwise evaluation of `rademacherPairPMF N`. -/
@[simp]
theorem rademacherPairPMF_apply (N : ℕ) (ω : (Fin N → Bool) × (Fin N → Bool)) :
    rademacherPairPMF N ω = (Fintype.card ((Fin N → Bool) × (Fin N → Bool)) : ENNReal)⁻¹ := by
  rfl

private lemma rademacherVal_mul_eq (u v : Bool) :
    rademacherVal u * rademacherVal v = rademacherVal (decide (u = v)) := by
  cases u <;> cases v <;> rfl

private lemma bool_decide_eq_invol (u v : Bool) :
    decide (u = decide (u = v)) = v := by
  cases u <;> cases v <;> rfl

private def rademacherPairEquiv (N : ℕ) :
    (Fin N → Bool) × (Fin N → Bool) ≃ (Fin N → Bool) × (Fin N → Bool) where
  toFun ω := (ω.1, fun i ↦ decide (ω.1 i = ω.2 i))
  invFun ω := (ω.1, fun i ↦ decide (ω.1 i = ω.2 i))
  left_inv ω := by
    ext i
    · rfl
    · exact bool_decide_eq_invol (ω.1 i) (ω.2 i)
  right_inv ω := by
    ext i
    · rfl
    · exact bool_decide_eq_invol (ω.1 i) (ω.2 i)

private def boolVecEquivFinset (N : ℕ) : (Fin N → Bool) ≃ Finset (Fin N) where
  toFun w := Finset.univ.filter (fun i ↦ w i = true)
  invFun A i := decide (i ∈ A)
  left_inv w := by
    ext i
    simp
  right_inv A := by
    ext i
    simp

private lemma sum_rademacherVal_eq (N : ℕ) (w : Fin N → Bool) :
    ∑ i : Fin N, rademacherVal (w i) =
      2 * ((boolVecEquivFinset N w).card : ℤ) - (N : ℤ) := by
  let A := boolVecEquivFinset N w
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
    (fun i ↦ w i = true) (fun i ↦ rademacherVal (w i))
  have hpos :
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ w i = true), rademacherVal (w i) =
        (A.card : ℤ) := by
    have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ w i = true),
        rademacherVal (w i) = 1 := by
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
      rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hneg :
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ (w i = true)), rademacherVal (w i) =
        -((N - A.card : ℕ) : ℤ) := by
    have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ (w i = true)),
        rademacherVal (w i) = -1 := by
      intro i hi
      have hfalse : w i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
      rw [hfalse]
      rfl
    have hcard : (Finset.univ.filter (fun i : Fin N ↦ ¬ (w i = true))).card = N - A.card := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin N))) (p := fun i ↦ w i = true)
      rw [Finset.card_univ, Fintype.card_fin] at hc
      change A.card + (Finset.univ.filter (fun i : Fin N ↦ ¬ (w i = true))).card = N at hc
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard, nsmul_eq_mul, mul_neg_one]
  have hle : A.card ≤ N := by
    have hc := Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun i ↦ w i = true)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  rw [← hsplit, hpos, hneg, Nat.cast_sub hle]
  ring

private lemma card_boolVec_sum_eq (N : ℕ) (n : ℤ) :
    (Finset.univ.filter (fun w : Fin N → Bool ↦ ∑ i : Fin N, rademacherVal (w i) = n)).card =
      if -(N : ℤ) ≤ n ∧ n ≤ N ∧ Even ((N : ℤ) + n) then
        Nat.choose N (((N : ℤ) + n) / 2).toNat
      else 0 := by
  have heq :
      (Finset.univ.filter (fun w : Fin N → Bool ↦ ∑ i : Fin N, rademacherVal (w i) = n)).card =
        (Finset.univ.filter (fun A : Finset (Fin N) ↦
          2 * (A.card : ℤ) - (N : ℤ) = n)).card := by
    refine Finset.card_bij (fun w _ ↦ boolVecEquivFinset N w) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ _, (sum_rademacherVal_eq N w).symm.trans hw.2⟩
    · intro w₁ _ w₂ _ h
      exact (boolVecEquivFinset N).injective h
    · intro A hA
      rw [Finset.mem_filter] at hA
      refine ⟨(boolVecEquivFinset N).symm A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (boolVecEquivFinset N).apply_symm_apply A⟩
      rw [sum_rademacherVal_eq, (boolVecEquivFinset N).apply_symm_apply A]
      exact hA.2
  rw [heq]
  split_ifs with hcond
  · rcases hcond with ⟨hlow, hhigh, heven⟩
    let k : ℕ := (((N : ℤ) + n) / 2).toNat
    have hk_eq : (k : ℤ) = ((N : ℤ) + n) / 2 := Int.toNat_of_nonneg (by omega)
    have hk_two : 2 * (k : ℤ) = (N : ℤ) + n := by
      rcases heven with ⟨m, hm⟩
      omega
    have hk_le : k ≤ N := by omega
    have hfilter :
        Finset.univ.filter (fun A : Finset (Fin N) ↦ 2 * (A.card : ℤ) - (N : ℤ) = n) =
          Finset.univ.powersetCard k := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      omega
    rw [hfilter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A _ hA
    have hle : A.card ≤ N := by simpa using Finset.card_le_univ A
    apply hcond
    refine ⟨by omega, by omega, ⟨A.card, by omega⟩⟩

private lemma card_rademacherInner_eq (N : ℕ) (n : ℤ) :
    (Finset.univ.filter (fun ω : (Fin N → Bool) × (Fin N → Bool) ↦
        rademacherInner N ω = n)).card =
      2 ^ N * (if -(N : ℤ) ≤ n ∧ n ≤ N ∧ Even ((N : ℤ) + n) then
        Nat.choose N (((N : ℤ) + n) / 2).toNat
      else 0) := by
  have heq :
      (Finset.univ.filter (fun ω : (Fin N → Bool) × (Fin N → Bool) ↦
          rademacherInner N ω = n)).card =
        ((Finset.univ : Finset (Fin N → Bool)) ×ˢ
          (Finset.univ.filter (fun w : Fin N → Bool ↦
            ∑ i : Fin N, rademacherVal (w i) = n))).card := by
    refine Finset.card_bij (fun ω _ ↦ rademacherPairEquiv N ω) ?_ ?_ ?_
    · intro ω hω
      rw [Finset.mem_filter] at hω
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      change ∑ i : Fin N, rademacherVal (decide (ω.1 i = ω.2 i)) = n
      have h1 : ∀ i : Fin N,
          rademacherVal (decide (ω.1 i = ω.2 i)) =
            rademacherVal (ω.1 i) * rademacherVal (ω.2 i) :=
        fun i ↦ (rademacherVal_mul_eq (ω.1 i) (ω.2 i)).symm
      rw [Finset.sum_congr rfl (fun i _ ↦ h1 i)]
      exact hω.2
    · intro ω₁ _ ω₂ _ h
      exact (rademacherPairEquiv N).injective h
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      refine ⟨(rademacherPairEquiv N).symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (rademacherPairEquiv N).apply_symm_apply p⟩
      have h1 : ∀ i : Fin N,
          rademacherVal (((rademacherPairEquiv N).symm p).1 i) *
            rademacherVal (((rademacherPairEquiv N).symm p).2 i) =
          rademacherVal (p.2 i) := by
        intro i
        change rademacherVal (p.1 i) * rademacherVal (decide (p.1 i = p.2 i)) =
          rademacherVal (p.2 i)
        rw [rademacherVal_mul_eq, bool_decide_eq_invol]
      rw [rademacherInner_apply, Finset.sum_congr rfl (fun i _ ↦ h1 i)]
      exact hp.2.2
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, card_boolVec_sum_eq]

private lemma uniformPair_measureReal_filter (N : ℕ)
    (P : (Fin N → Bool) × (Fin N → Bool) → Prop) [DecidablePred P] :
    (rademacherPairPMF N).toMeasure.real {ω | P ω} =
      ((Finset.univ.filter P).card : ℝ) * ((2 ^ N * 2 ^ N : ℕ) : ℝ)⁻¹ := by
  let α := (Fin N → Bool) × (Fin N → Bool)
  have hset : {ω : α | P ω} = ((Finset.univ.filter P : Finset α) : Set α) := by
    ext ω
    simp
  rw [MeasureTheory.measureReal_def, hset, PMF.toMeasure_apply_finset]
  have hconst : ∀ a ∈ Finset.univ.filter P,
      rademacherPairPMF N a = (Fintype.card α : ENNReal)⁻¹ :=
    fun a _ ↦ rademacherPairPMF_apply N a
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hcard : Fintype.card α = 2 ^ N * 2 ^ N := by
    simp [α]
  rw [hcard]

/-- The measure associated to `rademacherPairPMF N` coincides with Mathlib's uniform measure
`MeasureTheory.Measure.uniformOfFinset Finset.univ`. -/
theorem rademacherPairPMF_toMeasure_eq_uniformOfFinset (N : ℕ) :
    (rademacherPairPMF N).toMeasure =
      MeasureTheory.Measure.uniformOfFinset
        (Finset.univ : Finset ((Fin N → Bool) × (Fin N → Bool))) := by
  ext s _
  rw [PMF.toMeasure_apply_fintype, MeasureTheory.Measure.uniformOfFinset_apply]
  classical
  have hfilter :
      ∑ x : (Fin N → Bool) × (Fin N → Bool), s.indicator (rademacherPairPMF N) x =
        ((Finset.univ : Finset ((Fin N → Bool) × (Fin N → Bool))).filter
            (fun x ↦ x ∈ s)).card *
          (Fintype.card ((Fin N → Bool) × (Fin N → Bool)) : ENNReal)⁻¹ := by
    rw [Finset.sum_indicator_eq_sum_filter]
    have hconst :
        ∀ x ∈ (Finset.univ : Finset ((Fin N → Bool) × (Fin N → Bool))).filter
            (fun x ↦ x ∈ s),
          rademacherPairPMF N x =
            (Fintype.card ((Fin N → Bool) × (Fin N → Bool)) : ENNReal)⁻¹ :=
      fun x _ ↦ rademacherPairPMF_apply N x
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hfilter, div_eq_mul_inv, Finset.card_univ]

/-- Exact probability mass function of the Rademacher inner product `rademacherInner N ω` under
independent uniform binary spreading sequences of length `N`. -/
theorem rademacherInner_prob_eq (N : ℕ) (n : ℤ) :
    (rademacherPairPMF N).toMeasure.real {ω | rademacherInner N ω = n} =
      if -(N : ℤ) ≤ n ∧ n ≤ N ∧ Even ((N : ℤ) + n) then
        (Nat.choose N (((N : ℤ) + n) / 2).toNat : ℝ) * (2 : ℝ) ^ (-(N : ℤ))
      else 0 := by
  rw [uniformPair_measureReal_filter, card_rademacherInner_eq]
  have hpow : (2 : ℝ) ^ (-(N : ℤ)) = ((2 ^ N : ℕ) : ℝ)⁻¹ := by
    rw [zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  split_ifs
  · rw [hpow]
    push_cast
    have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
    field_simp
  · simp

/-- Exact orthogonality probability for two independent uniform Rademacher spreading sequences of
length `N`. -/
theorem rademacher_exact_orthogonality_prob (N : ℕ) :
    (rademacherPairPMF N).toMeasure.real {ω | rademacherInner N ω = 0} =
      if Even N then (Nat.choose N (N / 2) : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) else 0 := by
  rw [rademacherInner_prob_eq]
  have hcond : (-(N : ℤ) ≤ 0 ∧ 0 ≤ (N : ℤ) ∧ Even ((N : ℤ) + 0)) ↔ Even N := by
    have h1 : -(N : ℤ) ≤ 0 := by omega
    have h2 : (0 : ℤ) ≤ (N : ℤ) := by omega
    rw [add_zero, Int.even_natCast]
    tauto
  simp only [hcond]
  split_ifs
  · have hdiv : (((N : ℤ) + 0) / 2).toNat = N / 2 := by omega
    rw [hdiv]
  · rfl

private lemma centralBinom_scaled_sq_le (k : ℕ) :
    ((Nat.choose (2 * k) k : ℝ) * (2 : ℝ) ^ (-(2 * k : ℤ))) ^ 2 ≤
      1 / (2 * (k : ℝ) + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hchoose1 : (2 * k + 1) * Nat.choose (2 * k) k =
        Nat.choose (2 * k + 1) (k + 1) * (k + 1) :=
      Nat.add_one_mul_choose_eq (2 * k) k
    have hchoose2 : (2 * k + 2) * Nat.choose (2 * k + 1) k =
        Nat.choose (2 * k + 2) (k + 1) * (k + 1) :=
      Nat.add_one_mul_choose_eq (2 * k + 1) k
    have hsymm : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) ?_
      rw [Nat.choose_succ_right_eq (2 * k + 1) k]
      congr 1
      omega
    have hnat : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h2k2 : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [h2k2]
      calc
        Nat.choose (2 * k + 2) (k + 1) * (k + 1)
          = (2 * k + 2) * Nat.choose (2 * k + 1) k := hchoose2.symm
        _ = 2 * (Nat.choose (2 * k + 1) (k + 1) * (k + 1)) := by rw [hsymm]; ring
        _ = 2 * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [hchoose1]
        _ = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by ring
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcast : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
        (2 * (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) * (Nat.choose (2 * k) k : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at h
      field_simp
      linarith
    have hpow : (2 : ℝ) ^ (-(2 * ((k + 1 : ℕ) : ℤ))) =
        (2 : ℝ) ^ (-(2 * (k : ℤ))) * (1 / 4 : ℝ) := by
      have hexp : -(2 * ((k + 1 : ℕ) : ℤ)) = -(2 * (k : ℤ)) + (-2 : ℤ) := by
        push_cast
        ring
      rw [hexp, zpow_add₀ (by norm_num)]
      norm_num
    have hden2 : 0 < 2 * (k : ℝ) + 2 := by positivity
    have hstep :
        (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * (2 : ℝ) ^ (-(2 * ((k + 1 : ℕ) : ℤ))) =
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) *
            ((Nat.choose (2 * k) k : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℤ)))) := by
      rw [hcast, hpow]
      field_simp
      ring
    rw [hstep, mul_pow]
    have hsq_nonneg : 0 ≤ ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left ih hsq_nonneg
    have hden1 : 0 < 2 * (k : ℝ) + 1 := by positivity
    have hden3 : 0 < 2 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hdiv_eq :
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * (1 / (2 * (k : ℝ) + 1)) =
          (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ^ 2 := by
      field_simp
    have hrhs :
        (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ^ 2 ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hden2) hden3]
      push_cast
      nlinarith
    exact hmul.trans (hdiv_eq.le.trans hrhs)

/-- The exact orthogonality probability for two independent uniform Rademacher spreading sequences
of length `N` vanishes as `N → ∞`. -/
theorem rademacher_exact_orthogonality_prob_tendsto_zero :
    Filter.Tendsto
      (fun N : ℕ ↦ (rademacherPairPMF N).toMeasure.real {ω | rademacherInner N ω = 0})
      Filter.atTop (nhds 0) := by
  have hnonneg :
      ∀ N : ℕ, 0 ≤ (rademacherPairPMF N).toMeasure.real {ω | rademacherInner N ω = 0} := by
    intro N
    rw [rademacher_exact_orthogonality_prob]
    split_ifs <;> positivity
  have hle :
      ∀ N : ℕ, (rademacherPairPMF N).toMeasure.real {ω | rademacherInner N ω = 0} ≤
        Real.sqrt (1 / ((N : ℝ) + 1)) := by
    intro N
    rw [rademacher_exact_orthogonality_prob]
    split_ifs with hN
    · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hN
      have hdiv : (2 * k) / 2 = k := Nat.mul_div_cancel_left k zero_lt_two
      rw [hdiv]
      have hsq := centralBinom_scaled_sq_le k
      have hcast : (2 * (k : ℝ) + 1) = ((2 * k : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      rw [hcast] at hsq
      exact Real.le_sqrt_of_sq_le hsq
    · positivity
  have hlim :
      Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (1 / ((N : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (1 / ((N : ℝ) + 1)))
        Filter.atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h0
  exact squeeze_zero hnonneg hle hlim

/-- Near-orthogonality probability that `|rademacherInner N ω| ≤ M` for two independent uniform
Rademacher spreading sequences of length `N`. -/
theorem rademacher_near_orthogonality_prob (N M : ℕ) :
    (rademacherPairPMF N).toMeasure.real
        {ω | -(M : ℤ) ≤ rademacherInner N ω ∧ rademacherInner N ω ≤ M} =
      ∑ n ∈ (Finset.Icc (-(M : ℤ)) M).filter
          (fun n ↦ -(N : ℤ) ≤ n ∧ n ≤ N ∧ Even ((N : ℤ) + n)),
        (Nat.choose N (((N : ℤ) + n) / 2).toNat : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) := by
  rw [uniformPair_measureReal_filter]
  have hbi :
      Finset.univ.filter (fun ω : (Fin N → Bool) × (Fin N → Bool) ↦
          -(M : ℤ) ≤ rademacherInner N ω ∧ rademacherInner N ω ≤ M) =
        (Finset.Icc (-(M : ℤ)) M).biUnion
          (fun n ↦ Finset.univ.filter (fun ω ↦ rademacherInner N ω = n)) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · intro h
      exact ⟨rademacherInner N ω, h, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact hn
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (-(M : ℤ)) M : Set ℤ)
      (fun n ↦ Finset.univ.filter (fun ω : (Fin N → Bool) × (Fin N → Bool) ↦
        rademacherInner N ω = n)) := by
    intro n₁ _ n₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ω h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hbi, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_mul]
  have hsummand : ∀ n ∈ Finset.Icc (-(M : ℤ)) M,
      ((Finset.univ.filter (fun ω : (Fin N → Bool) × (Fin N → Bool) ↦
          rademacherInner N ω = n)).card : ℝ) * ((2 ^ N * 2 ^ N : ℕ) : ℝ)⁻¹ =
        if -(N : ℤ) ≤ n ∧ n ≤ N ∧ Even ((N : ℤ) + n) then
          (Nat.choose N (((N : ℤ) + n) / 2).toNat : ℝ) * (2 : ℝ) ^ (-(N : ℤ))
        else 0 := by
    intro n _
    have hprob := rademacherInner_prob_eq N n
    rw [uniformPair_measureReal_filter] at hprob
    exact hprob
  rw [Finset.sum_congr rfl hsummand, ← Finset.sum_filter]

/-- Exact probability mass function of `rademacherInner N` under Mathlib's uniform measure
`MeasureTheory.Measure.uniformOfFinset Finset.univ`. -/
theorem uniformOfFinset_rademacherInner_prob_eq (N : ℕ) (n : ℤ) :
    (MeasureTheory.Measure.uniformOfFinset
        (Finset.univ : Finset ((Fin N → Bool) × (Fin N → Bool)))).real
        {ω | rademacherInner N ω = n} =
      if -(N : ℤ) ≤ n ∧ n ≤ N ∧ Even ((N : ℤ) + n) then
        (Nat.choose N (((N : ℤ) + n) / 2).toNat : ℝ) * (2 : ℝ) ^ (-(N : ℤ))
      else 0 := by
  rw [← rademacherPairPMF_toMeasure_eq_uniformOfFinset]
  exact rademacherInner_prob_eq N n

/-- Exact orthogonality probability of `rademacherInner N` under Mathlib's uniform measure
`MeasureTheory.Measure.uniformOfFinset Finset.univ`. -/
theorem uniformOfFinset_rademacher_exact_orthogonality_prob (N : ℕ) :
    (MeasureTheory.Measure.uniformOfFinset
        (Finset.univ : Finset ((Fin N → Bool) × (Fin N → Bool)))).real
        {ω | rademacherInner N ω = 0} =
      if Even N then (Nat.choose N (N / 2) : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) else 0 := by
  rw [← rademacherPairPMF_toMeasure_eq_uniformOfFinset]
  exact rademacher_exact_orthogonality_prob N

/-- Under Mathlib's uniform measure `MeasureTheory.Measure.uniformOfFinset Finset.univ`, the
exact orthogonality probability of `rademacherInner N` vanishes as `N → ∞`. -/
theorem uniformOfFinset_rademacher_exact_orthogonality_prob_tendsto_zero :
    Filter.Tendsto
      (fun N : ℕ ↦
        (MeasureTheory.Measure.uniformOfFinset
          (Finset.univ : Finset ((Fin N → Bool) × (Fin N → Bool)))).real
          {ω | rademacherInner N ω = 0})
      Filter.atTop (nhds 0) := by
  refine rademacher_exact_orthogonality_prob_tendsto_zero.congr fun N ↦ ?_
  rw [← rademacherPairPMF_toMeasure_eq_uniformOfFinset]

/-- Near-orthogonality probability of `rademacherInner N` under Mathlib's uniform measure
`MeasureTheory.Measure.uniformOfFinset Finset.univ`. -/
theorem uniformOfFinset_rademacher_near_orthogonality_prob (N M : ℕ) :
    (MeasureTheory.Measure.uniformOfFinset
        (Finset.univ : Finset ((Fin N → Bool) × (Fin N → Bool)))).real
        {ω | -(M : ℤ) ≤ rademacherInner N ω ∧ rademacherInner N ω ≤ M} =
      ∑ n ∈ (Finset.Icc (-(M : ℤ)) M).filter
          (fun n ↦ -(N : ℤ) ≤ n ∧ n ≤ N ∧ Even ((N : ℤ) + n)),
        (Nat.choose N (((N : ℤ) + n) / 2).toNat : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) := by
  rw [← rademacherPairPMF_toMeasure_eq_uniformOfFinset]
  exact rademacher_near_orthogonality_prob N M

/-- Product Rademacher probability measure on `Fin N → ℝ` with independent
`TauCeti.Probability.rademacherMeasure` coordinates. -/
noncomputable def rademacherVecMeasure (N : ℕ) : MeasureTheory.Measure (Fin N → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure)

/-- Definitional equation for `rademacherVecMeasure`. -/
theorem rademacherVecMeasure_def (N : ℕ) :
    rademacherVecMeasure N =
      MeasureTheory.Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) := by
  rfl

/-- Unfolding equation for `rademacherVecMeasure` evaluated on a set. -/
@[simp]
theorem rademacherVecMeasure_apply (N : ℕ) (s : Set (Fin N → ℝ)) :
    rademacherVecMeasure N s =
      MeasureTheory.Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) s := by
  rfl

private noncomputable def rademacherBoolMeasure : MeasureTheory.Measure Bool :=
  (1 / 2 : NNReal) • MeasureTheory.Measure.dirac false +
    (1 / 2 : NNReal) • MeasureTheory.Measure.dirac true

private lemma rademacherBoolMeasure_isProbabilityMeasure :
    MeasureTheory.IsProbabilityMeasure rademacherBoolMeasure := by
  refine ⟨?_⟩
  simp only [rademacherBoolMeasure, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, ENNReal.smul_def, smul_eq_mul, mul_one,
    ENNReal.coe_div (by norm_num : (2 : NNReal) ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat]
  exact ENNReal.add_halves 1

private lemma rademacherBoolMeasure_singleton (b : Bool) :
    rademacherBoolMeasure {b} = (2 : ENNReal)⁻¹ := by
  cases b <;> simp [rademacherBoolMeasure, one_div]

private lemma rademacherBoolMeasure_map_eq :
    rademacherBoolMeasure.map (fun b : Bool ↦ (rademacherVal b : ℝ)) =
      TauCeti.Probability.rademacherMeasure := by
  have hm : Measurable (fun b : Bool ↦ (rademacherVal b : ℝ)) := measurable_of_countable _
  rw [TauCeti.Probability.rademacherMeasure_eq, rademacherBoolMeasure,
    MeasureTheory.Measure.map_add _ _ hm, MeasureTheory.Measure.map_smul,
    MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_dirac' hm,
    MeasureTheory.Measure.map_dirac' hm]
  · simp [rademacherVal]
  · exact hm.aemeasurable
  · exact hm.aemeasurable

/-- Pushing forward `(rademacherPairPMF N).toMeasure` along the coordinatewise `±1` embedding into
`(Fin N → ℝ) × (Fin N → ℝ)` produces the product measure
`(rademacherVecMeasure N).prod (rademacherVecMeasure N)` built from
`TauCeti.Probability.rademacherMeasure`. -/
theorem rademacherPairPMF_toMeasure_map_eq_rademacherVecMeasure_prod (N : ℕ) :
    (rademacherPairPMF N).toMeasure.map
        (fun ω : (Fin N → Bool) × (Fin N → Bool) ↦
          (fun i ↦ (rademacherVal (ω.1 i) : ℝ), fun i ↦ (rademacherVal (ω.2 i) : ℝ))) =
      (rademacherVecMeasure N).prod (rademacherVecMeasure N) := by
  have _ : MeasureTheory.IsProbabilityMeasure rademacherBoolMeasure :=
    rademacherBoolMeasure_isProbabilityMeasure
  let μVecBool : MeasureTheory.Measure (Fin N → Bool) :=
    MeasureTheory.Measure.pi (fun _ : Fin N ↦ rademacherBoolMeasure)
  have hpair : μVecBool.prod μVecBool = (rademacherPairPMF N).toMeasure := by
    rw [MeasureTheory.Measure.ext_iff_singleton]
    rintro ⟨u, v⟩
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), rademacherPairPMF_apply,
      ← Set.singleton_prod_singleton, MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.pi_singleton, MeasureTheory.Measure.pi_singleton]
    simp only [rademacherBoolMeasure_singleton, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hcard : Fintype.card ((Fin N → Bool) × (Fin N → Bool)) = 2 ^ N * 2 ^ N := by
      simp
    rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl (pow_ne_zero N (by norm_num)))
        (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
      ENNReal.inv_pow]
  have hpi :
      μVecBool.map (fun w : Fin N → Bool ↦ fun i ↦ (rademacherVal (w i) : ℝ)) =
        rademacherVecMeasure N := by
    have h1 := MeasureTheory.Measure.pi_map_pi
      (μ := fun _ : Fin N ↦ rademacherBoolMeasure)
      (f := fun (_ : Fin N) (b : Bool) ↦ (rademacherVal b : ℝ))
      (fun _ ↦ (measurable_of_countable _).aemeasurable)
    rw [rademacherVecMeasure_def]
    simpa only [rademacherBoolMeasure_map_eq] using h1
  rw [← hpair]
  have hf : Measurable (fun w : Fin N → Bool ↦ fun i ↦ (rademacherVal (w i) : ℝ)) :=
    measurable_of_countable _
  have hprod := MeasureTheory.Measure.map_prod_map μVecBool μVecBool hf hf
  rw [hpi] at hprod
  exact hprod.symm

private lemma measurable_prod_inner (N : ℕ) :
    Measurable (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ ∑ i : Fin N, x.1 i * x.2 i) := by
  fun_prop

/-- Exact probability mass function of the real inner product `∑ i : Fin N, x.1 i * x.2 i` under
the product of canonical `TauCeti.Probability.rademacherMeasure` vectors. -/
theorem rademacherMeasure_inner_prob_eq (N : ℕ) (n : ℤ) :
    ((rademacherVecMeasure N).prod (rademacherVecMeasure N)).real
        {x | ∑ i : Fin N, x.1 i * x.2 i = (n : ℝ)} =
      if -(N : ℤ) ≤ n ∧ n ≤ N ∧ Even ((N : ℤ) + n) then
        (Nat.choose N (((N : ℤ) + n) / 2).toNat : ℝ) * (2 : ℝ) ^ (-(N : ℤ))
      else 0 := by
  let f : (Fin N → Bool) × (Fin N → Bool) → (Fin N → ℝ) × (Fin N → ℝ) :=
    fun ω ↦ (fun i ↦ (rademacherVal (ω.1 i) : ℝ), fun i ↦ (rademacherVal (ω.2 i) : ℝ))
  have hf : Measurable f := measurable_of_countable f
  have hs : MeasurableSet {x : (Fin N → ℝ) × (Fin N → ℝ) |
      ∑ i : Fin N, x.1 i * x.2 i = (n : ℝ)} :=
    measurableSet_eq_fun (measurable_prod_inner N) measurable_const
  rw [← rademacherPairPMF_toMeasure_map_eq_rademacherVecMeasure_prod,
    MeasureTheory.measureReal_def, MeasureTheory.Measure.map_apply hf hs]
  have hpre : f ⁻¹' {x | ∑ i : Fin N, x.1 i * x.2 i = (n : ℝ)} =
      {ω | rademacherInner N ω = n} := by
    ext ω
    change (∑ i : Fin N, (rademacherVal (ω.1 i) : ℝ) * (rademacherVal (ω.2 i) : ℝ) = (n : ℝ)) ↔
      rademacherInner N ω = n
    rw [rademacherInner_apply]
    have hcast :
        (∑ i : Fin N, (rademacherVal (ω.1 i) : ℝ) * (rademacherVal (ω.2 i) : ℝ)) =
          ((∑ i : Fin N, rademacherVal (ω.1 i) * rademacherVal (ω.2 i) : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [hcast, Int.cast_inj]
  rw [hpre, ← MeasureTheory.measureReal_def]
  exact rademacherInner_prob_eq N n

/-- Exact orthogonality probability for two independent canonical Rademacher vectors in `Fin N → ℝ`
under `(rademacherVecMeasure N).prod (rademacherVecMeasure N)`. -/
theorem rademacherMeasure_exact_orthogonality_prob (N : ℕ) :
    ((rademacherVecMeasure N).prod (rademacherVecMeasure N)).real
        {x | ∑ i : Fin N, x.1 i * x.2 i = 0} =
      if Even N then (Nat.choose N (N / 2) : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) else 0 := by
  have h0 := rademacherMeasure_inner_prob_eq N 0
  rw [Int.cast_zero] at h0
  rw [h0]
  have hcond : (-(N : ℤ) ≤ 0 ∧ 0 ≤ (N : ℤ) ∧ Even ((N : ℤ) + 0)) ↔ Even N := by
    have h1 : -(N : ℤ) ≤ 0 := by omega
    have h2 : (0 : ℤ) ≤ (N : ℤ) := by omega
    rw [add_zero, Int.even_natCast]
    tauto
  simp only [hcond]
  split_ifs
  · have hdiv : (((N : ℤ) + 0) / 2).toNat = N / 2 := by omega
    rw [hdiv]
  · rfl

/-- Near-orthogonality probability that `|∑ i : Fin N, x.1 i * x.2 i| ≤ M` under the product of
canonical `TauCeti.Probability.rademacherMeasure` vectors. -/
theorem rademacherMeasure_near_orthogonality_prob (N M : ℕ) :
    ((rademacherVecMeasure N).prod (rademacherVecMeasure N)).real
        {x | -(M : ℝ) ≤ ∑ i : Fin N, x.1 i * x.2 i ∧ ∑ i : Fin N, x.1 i * x.2 i ≤ M} =
      ∑ n ∈ (Finset.Icc (-(M : ℤ)) M).filter
          (fun n ↦ -(N : ℤ) ≤ n ∧ n ≤ N ∧ Even ((N : ℤ) + n)),
        (Nat.choose N (((N : ℤ) + n) / 2).toNat : ℝ) * (2 : ℝ) ^ (-(N : ℤ)) := by
  let f : (Fin N → Bool) × (Fin N → Bool) → (Fin N → ℝ) × (Fin N → ℝ) :=
    fun ω ↦ (fun i ↦ (rademacherVal (ω.1 i) : ℝ), fun i ↦ (rademacherVal (ω.2 i) : ℝ))
  have hf : Measurable f := measurable_of_countable f
  have hs : MeasurableSet {x : (Fin N → ℝ) × (Fin N → ℝ) |
      -(M : ℝ) ≤ ∑ i : Fin N, x.1 i * x.2 i ∧ ∑ i : Fin N, x.1 i * x.2 i ≤ M} :=
    (measurableSet_le measurable_const (measurable_prod_inner N)).inter
      (measurableSet_le (measurable_prod_inner N) measurable_const)
  rw [← rademacherPairPMF_toMeasure_map_eq_rademacherVecMeasure_prod,
    MeasureTheory.measureReal_def, MeasureTheory.Measure.map_apply hf hs]
  have hpre :
      f ⁻¹' {x | -(M : ℝ) ≤ ∑ i : Fin N, x.1 i * x.2 i ∧ ∑ i : Fin N, x.1 i * x.2 i ≤ M} =
        {ω | -(M : ℤ) ≤ rademacherInner N ω ∧ rademacherInner N ω ≤ M} := by
    ext ω
    change (-(M : ℝ) ≤ ∑ i : Fin N, (rademacherVal (ω.1 i) : ℝ) * (rademacherVal (ω.2 i) : ℝ) ∧
        ∑ i : Fin N, (rademacherVal (ω.1 i) : ℝ) * (rademacherVal (ω.2 i) : ℝ) ≤ M) ↔
      (-(M : ℤ) ≤ rademacherInner N ω ∧ rademacherInner N ω ≤ M)
    rw [rademacherInner_apply]
    have hcast :
        (∑ i : Fin N, (rademacherVal (ω.1 i) : ℝ) * (rademacherVal (ω.2 i) : ℝ)) =
          ((∑ i : Fin N, rademacherVal (ω.1 i) * rademacherVal (ω.2 i) : ℤ) : ℝ) := by
      push_cast
      rfl
    have hneg : (-(M : ℝ)) = ((-(M : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    have hpos : (M : ℝ) = ((M : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, hneg, hpos, Int.cast_le, Int.cast_le]
  rw [hpre, ← MeasureTheory.measureReal_def]
  exact rademacher_near_orthogonality_prob N M

/-! ### Differential PSK Encoding and Decoding -/

/-- Differentially encoded $M$-ary PSK phase-state sequence `s_k` defined recursively by
`s_0 = c_0` and `s_{k+1} = c_{k+1} * s_k` for phase-increment sequence `c : ℕ → ℂ`. -/
def dpskSymbol (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => c 0
  | k + 1 => c (k + 1) * dpskSymbol c k

/-- Base case of the differential PSK recurrence: `dpskSymbol c 0 = c 0`. -/
@[simp]
theorem dpskSymbol_zero (c : ℕ → ℂ) : dpskSymbol c 0 = c 0 := by
  rfl

/-- Recursive step of the differential PSK recurrence:
`dpskSymbol c (k + 1) = c (k + 1) * dpskSymbol c k`. -/
@[simp]
theorem dpskSymbol_succ (c : ℕ → ℂ) (k : ℕ) :
    dpskSymbol c (k + 1) = c (k + 1) * dpskSymbol c k := by
  rfl

/-- Closed-form product representation `dpskSymbol c k = ∏ j ∈ Finset.range (k + 1), c j`. -/
theorem dpskSymbol_eq_prod (c : ℕ → ℂ) (k : ℕ) :
    dpskSymbol c k = ∏ j ∈ Finset.range (k + 1), c j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dpskSymbol_succ, ih, mul_comm, ← Finset.prod_range_succ]

/-- Differentially encoded $M$-ary PSK transmitted symbol `s_n` at step `n` for phase-increment
sequence `c : ℕ → ℂ`. -/
noncomputable def diffEncodedSymbol (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  (∏ k ∈ Finset.range (n - 1), c k) * (1 + c (n - 1) * c n + 2 * c (n - 1)) / 2

/-- Definitional equation for `diffEncodedSymbol`. -/
theorem diffEncodedSymbol_def (c : ℕ → ℂ) :
    diffEncodedSymbol c = fun n ↦
      (∏ k ∈ Finset.range (n - 1), c k) * (1 + c (n - 1) * c n + 2 * c (n - 1)) / 2 := by
  rfl

/-- Unfolding equation for `diffEncodedSymbol`. -/
@[simp]
theorem diffEncodedSymbol_apply (c : ℕ → ℂ) (n : ℕ) :
    diffEncodedSymbol c n =
      (∏ k ∈ Finset.range (n - 1), c k) * (1 + c (n - 1) * c n + 2 * c (n - 1)) / 2 := by
  rfl

/-- Expanded form of `diffEncodedSymbol c n` for `1 ≤ n`. -/
theorem diffEncodedSymbol_eq (c : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    diffEncodedSymbol c n =
      (1 / 2 : ℂ) * (∏ k ∈ Finset.range (n - 1), c k) +
        (1 / 2 : ℂ) * (∏ k ∈ Finset.range n, c k) * c n +
        ∏ k ∈ Finset.range n, c k := by
  have hn_eq : n = (n - 1) + 1 := by omega
  have hprod : ∏ k ∈ Finset.range n, c k =
      (∏ k ∈ Finset.range (n - 1), c k) * c (n - 1) := by
    conv_lhs => rw [hn_eq, Finset.prod_range_succ]
  rw [diffEncodedSymbol_apply, hprod]
  ring

/-- Applying the PSBM noiseless matched-filter operator at index `n - 1` (`2 ≤ n`) to the
causal differentially encoded sequence `k ↦ if 0 ≤ k then dpskSymbol c k.toNat else 0` recovers
`diffEncodedSymbol c n`. -/
theorem psbmNoiselessSample_dpskSymbol (c : ℕ → ℂ) {n : ℕ} (hn : 2 ≤ n) :
    psbmNoiselessSample (fun k : ℤ ↦ if 0 ≤ k then dpskSymbol c k.toNat else 0)
      ((n : ℤ) - 1) = diffEncodedSymbol c n := by
  rw [psbmNoiselessSample_apply, diffEncodedSymbol_eq c (by omega)]
  have hs : ∀ m : ℕ,
      (if (0 : ℤ) ≤ (m : ℤ) then dpskSymbol c (m : ℤ).toNat else 0) = dpskSymbol c m := by
    intro m
    split_ifs
    · simp
    · omega
  have hleft : ((n : ℤ) - 1) - 1 = ((n - 2 : ℕ) : ℤ) := by omega
  have hmid : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  have hright : ((n : ℤ) - 1) + 1 = (n : ℤ) := by omega
  rw [hright, hleft, hmid, hs, hs, hs,
    dpskSymbol_eq_prod, dpskSymbol_eq_prod, dpskSymbol_eq_prod]
  have hr1 : n - 2 + 1 = n - 1 := by omega
  have hr2 : n - 1 + 1 = n := by omega
  have hprod_n : ∏ j ∈ Finset.range (n + 1), c j = (∏ j ∈ Finset.range n, c j) * c n :=
    Finset.prod_range_succ c n
  rw [hr1, hr2, hprod_n]
  ring

/-- Applying the PSBM noiseless matched-filter operator at index `n - 1` (`1 ≤ n`) to the
differentially encoded sequence with initial unit reference symbol `s_{-1} = 1` recovers
`diffEncodedSymbol c n` for every `1 ≤ n`, including `n = 1`. -/
theorem psbmNoiselessSample_dpskSymbol_with_ref (c : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    psbmNoiselessSample
        (fun k : ℤ ↦ if k = -1 then 1 else if 0 ≤ k then dpskSymbol c k.toNat else 0)
        ((n : ℤ) - 1) = diffEncodedSymbol c n := by
  rw [psbmNoiselessSample_apply, diffEncodedSymbol_eq c hn]
  have hs : ∀ m : ℕ,
      (if (m : ℤ) = -1 then (1 : ℂ) else if (0 : ℤ) ≤ (m : ℤ) then
        dpskSymbol c (m : ℤ).toNat else 0) = dpskSymbol c m := by
    intro m
    have hne : (m : ℤ) ≠ -1 := by omega
    have hnn : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
    simp only [hne, ↓reduceIte, hnn, Int.toNat_natCast]
  have hmid : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  have hright : ((n : ℤ) - 1) + 1 = (n : ℤ) := by omega
  rcases eq_or_lt_of_le hn with rfl | h2
  · simp [dpskSymbol_eq_prod]
    ring
  · have hleft : ((n : ℤ) - 1) - 1 = ((n - 2 : ℕ) : ℤ) := by omega
    rw [hright, hleft, hmid, hs, hs, hs,
      dpskSymbol_eq_prod, dpskSymbol_eq_prod, dpskSymbol_eq_prod]
    have hr1 : n - 2 + 1 = n - 1 := by omega
    have hr2 : n - 1 + 1 = n := by omega
    have hprod_n : ∏ j ∈ Finset.range (n + 1), c j = (∏ j ∈ Finset.range n, c j) * c n :=
      Finset.prod_range_succ c n
    rw [hr1, hr2, hprod_n]
    ring

open Real in
/-- Every $M$-ary PSK phase-increment symbol `exp (2 * π * m / M * I)` has unit modulus. -/
theorem norm_mpskSymbol_eq_one (M : ℕ) (m : ℤ) :
    ‖Complex.exp (↑(2 * π * (m : ℝ) / (M : ℝ)) * Complex.I)‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every energy-scaled $M$-ary PSK symbol `√Es * exp (2 * π * m / M * I)` with `0 ≤ Es` has
modulus `√Es`. -/
theorem norm_mpskSymbol_scaled_eq_sqrt {Es : ℝ} (hEs : 0 ≤ Es) (M : ℕ) (m : ℤ) :
    ‖(Real.sqrt Es : ℂ) * Complex.exp (↑(2 * Real.pi * (m : ℝ) / (M : ℝ)) * Complex.I)‖ =
      Real.sqrt Es := by
  have hsq :
      ‖(Real.sqrt Es : ℂ) * Complex.exp (↑(2 * Real.pi * (m : ℝ) / (M : ℝ)) * Complex.I)‖ ^ 2 =
        Es := by
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hEs]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma complex_mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  change z * starRingEnd ℂ z = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

/-- Differential PSK decoding identities recovering `c n` (`1 ≤ n`) when all preceding symbols
have unit modulus `‖c k‖ = 1`. -/
theorem diffDecodedSymbol_eq (c : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n)
    (hunit : ∀ k < n, ‖c k‖ = 1) :
    (2 * diffEncodedSymbol c n - ∏ k ∈ Finset.range (n - 1), c k -
      2 * ∏ k ∈ Finset.range n, c k) * (∏ k ∈ Finset.range n, star (c k)) = c n ∧
    2 * diffEncodedSymbol c n * (∏ k ∈ Finset.range n, star (c k)) -
      star (c (n - 1)) - 2 = c n := by
  have hprod_inv :
      (∏ k ∈ Finset.range n, c k) * (∏ k ∈ Finset.range n, star (c k)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k hk ↦ ?_
    exact complex_mul_star_eq_one_of_norm_eq_one (hunit k (Finset.mem_range.mp hk))
  have hprev_inv :
      (∏ k ∈ Finset.range (n - 1), c k) * (∏ k ∈ Finset.range n, star (c k)) =
        star (c (n - 1)) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    have hsplit : ∏ k ∈ Finset.range n, star (c k) =
        (∏ k ∈ Finset.range (n - 1), star (c k)) * star (c (n - 1)) := by
      conv_lhs => rw [hn_eq, Finset.prod_range_succ]
    have hsub : (∏ k ∈ Finset.range (n - 1), c k) * (∏ k ∈ Finset.range (n - 1), star (c k)) =
        1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hklt : k < n := by
        have := Finset.mem_range.mp hk
        omega
      exact complex_mul_star_eq_one_of_norm_eq_one (hunit k hklt)
    calc
      (∏ k ∈ Finset.range (n - 1), c k) * (∏ k ∈ Finset.range n, star (c k))
        = ((∏ k ∈ Finset.range (n - 1), c k) * (∏ k ∈ Finset.range (n - 1), star (c k))) *
            star (c (n - 1)) := by rw [hsplit]; ring
      _ = star (c (n - 1)) := by rw [hsub, one_mul]
  have henc : 2 * diffEncodedSymbol c n =
      (∏ k ∈ Finset.range (n - 1), c k) + (∏ k ∈ Finset.range n, c k) * c n +
        2 * (∏ k ∈ Finset.range n, c k) := by
    rw [diffEncodedSymbol_eq c hn]
    ring
  constructor
  · rw [henc]
    calc
      ((∏ k ∈ Finset.range (n - 1), c k) + (∏ k ∈ Finset.range n, c k) * c n +
          2 * (∏ k ∈ Finset.range n, c k) - ∏ k ∈ Finset.range (n - 1), c k -
          2 * ∏ k ∈ Finset.range n, c k) * (∏ k ∈ Finset.range n, star (c k))
        = ((∏ k ∈ Finset.range n, c k) * (∏ k ∈ Finset.range n, star (c k))) * c n := by ring
      _ = c n := by rw [hprod_inv, one_mul]
  · rw [henc]
    calc
      ((∏ k ∈ Finset.range (n - 1), c k) + (∏ k ∈ Finset.range n, c k) * c n +
          2 * (∏ k ∈ Finset.range n, c k)) * (∏ k ∈ Finset.range n, star (c k)) -
          star (c (n - 1)) - 2
        = (∏ k ∈ Finset.range (n - 1), c k) * (∏ k ∈ Finset.range n, star (c k)) +
            ((∏ k ∈ Finset.range n, c k) * (∏ k ∈ Finset.range n, star (c k))) * c n +
            2 * ((∏ k ∈ Finset.range n, c k) * (∏ k ∈ Finset.range n, star (c k))) -
            star (c (n - 1)) - 2 := by ring
      _ = c n := by rw [hprev_inv, hprod_inv]; ring

end Papers.arxiv_2301_01492
