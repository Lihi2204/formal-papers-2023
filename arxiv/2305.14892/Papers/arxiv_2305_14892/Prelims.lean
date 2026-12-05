module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Jinhong Yuan, "Segmented
   GRAND: Complexity Reduction through Sub-Pattern Combination", arXiv:2305.14892 (v2),
   https://arxiv.org/abs/2305.14892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Preliminaries: ML Decoding, BPSK/AWGN Channel, and ORBGRAND Integer Partitions

Formalizes Section II of *Segmented GRAND: Complexity Reduction through Sub-Pattern Combination*
(`arXiv:2305.14892v2`, `main_final_arxiv.tex`): BPSK modulation, AWGN conditional likelihood and
its equivalence with squared Euclidean distance minimization, syndrome-based codeword membership
checking, reliability-ordered permutations, logistic weight, distinct-part integer partitions,
and the worked reliability-permutation example.

## Main declarations
- `supportFinset`, `bpskMod`, `bpskVec`, `hardDemod`, `hardDemodVec`, `bipolarSgn`
- `awgnCondLikelihood`, `awgnCondLikelihood_eq`, `mlDecode_iff_min_sqDist`
- `codeword_mem_iff_syndrome`
- `reliabilitySort`, `applyReliabilityPerm`, `logisticWeight`
- `distinctPartitions`, `distinctPartitionsBounded`, `partToErrorVec`, `errorVecToPart`
- `distinctPartitionsEquiv`, `partToErrorVecEquiv`, `exPermut_sort_eq`, `exPermut_errorPatterns`

## Source correspondence
- Section II (`main_final_arxiv.tex`): Eqs. (2)–(6), Definition 1, and Example 1.
-/

public section

namespace Papers.arxiv_2305_14892

open Matrix NNReal TauCeti

/-- Support of a finite vector over `ZMod 2` as a `Finset (Fin n)`. -/
def supportFinset {n : ℕ} (e : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ e i ≠ 0

theorem supportFinset_def {n : ℕ} (e : Fin n → ZMod 2) :
    supportFinset e = Finset.univ.filter fun i ↦ e i ≠ 0 := by
  rw [supportFinset]

@[simp]
theorem mem_supportFinset {n : ℕ} {e : Fin n → ZMod 2} {i : Fin n} :
    i ∈ supportFinset e ↔ e i ≠ 0 := by
  simp [supportFinset]

@[simp]
theorem card_supportFinset {n : ℕ} (e : Fin n → ZMod 2) :
    (supportFinset e).card = hammingNorm e := by
  simp [supportFinset, hammingNorm]

/-- BPSK modulation mapping `0 ↦ 1` and `1 ↦ -1` in `ℝ`. -/
def bpskMod (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

theorem bpskMod_def (b : ZMod 2) : bpskMod b = if b = 0 then 1 else -1 := by
  rw [bpskMod]

@[simp]
theorem bpskMod_zero : bpskMod 0 = 1 := by
  simp [bpskMod]

@[simp]
theorem bpskMod_one : bpskMod 1 = -1 := by
  simp [bpskMod]

theorem bpskMod_sq (b : ZMod 2) : bpskMod b ^ 2 = 1 := by
  fin_cases b <;> simp [bpskMod]

theorem bpskMod_add_one (b : ZMod 2) : bpskMod (b + 1) = -bpskMod b := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hb1 : b = 1 := by
      have hlt : b.val < 2 := ZMod.val_lt b
      have hne : b.val ≠ 0 := by simpa [ZMod.val_eq_zero] using hb
      have hv : b.val = 1 := by omega
      simpa [hv] using (ZMod.natCast_zmod_val b).symm
    subst hb1
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, bpskMod_zero, bpskMod_one, neg_neg]

/-- Vector BPSK modulation into `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def bpskVec {n : ℕ} (c : Fin n → ZMod 2) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ bpskMod (c i)

@[simp]
theorem bpskVec_apply {n : ℕ} (c : Fin n → ZMod 2) (i : Fin n) :
    bpskVec c i = bpskMod (c i) := by
  rfl

/-- Hard-decision BPSK demodulator `θ : ℝ → ZMod 2` (`0` for `r ≥ 0`, `1` for `r < 0`). -/
noncomputable def hardDemod (r : ℝ) : ZMod 2 :=
  if 0 ≤ r then 0 else 1

theorem hardDemod_def (r : ℝ) : hardDemod r = if 0 ≤ r then 0 else 1 := by
  rw [hardDemod]

@[simp]
theorem hardDemod_of_nonneg {r : ℝ} (hr : 0 ≤ r) : hardDemod r = 0 := by
  simp [hardDemod, hr]

@[simp]
theorem hardDemod_of_neg {r : ℝ} (hr : r < 0) : hardDemod r = 1 := by
  simp [hardDemod, not_le.mpr hr]

/-- Componentwise hard-decision demodulator `θ(r) : Fin n → ZMod 2`. -/
noncomputable def hardDemodVec {n : ℕ} (r : Fin n → ℝ) : Fin n → ZMod 2 :=
  fun i ↦ hardDemod (r i)

@[simp]
theorem hardDemodVec_apply {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    hardDemodVec r i = hardDemod (r i) := by
  rw [hardDemodVec]

/-- Bipolar sign `±1` matching hard-decision BPSK modulation (`1` if `r ≥ 0`, `-1` if `r < 0`). -/
noncomputable def bipolarSgn (r : ℝ) : ℝ :=
  if 0 ≤ r then 1 else -1

theorem bipolarSgn_def (r : ℝ) : bipolarSgn r = if 0 ≤ r then 1 else -1 := by
  rw [bipolarSgn]

@[simp]
theorem bpskMod_hardDemod (r : ℝ) : bpskMod (hardDemod r) = bipolarSgn r := by
  by_cases hr : 0 ≤ r <;> simp [hardDemod, bipolarSgn, bpskMod, hr]

theorem mul_bipolarSgn (r : ℝ) : r * bipolarSgn r = |r| := by
  by_cases hr : 0 ≤ r
  · simp [bipolarSgn, hr, abs_of_nonneg hr]
  · have hlt : r < 0 := not_le.mp hr
    simp [bipolarSgn, hr, abs_of_neg hlt]

theorem bipolarSgn_sq (r : ℝ) : bipolarSgn r ^ 2 = 1 := by
  by_cases hr : 0 ≤ r <;> simp [bipolarSgn, hr]

/-- AWGN conditional probability density `p(r | x(c))` with noise spectral density `N₀ > 0`
(noise variance `σ² = N₀ / 2`), built from `ProbabilityTheory.gaussianPDFReal`. -/
noncomputable def awgnCondLikelihood {n : ℕ} (N₀ : ℝ≥0) (r : EuclideanSpace ℝ (Fin n))
    (c : Fin n → ZMod 2) : ℝ :=
  ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal (bpskMod (c i)) (N₀ / 2) (r i)

theorem awgnCondLikelihood_def {n : ℕ} (N₀ : ℝ≥0) (r : EuclideanSpace ℝ (Fin n))
    (c : Fin n → ZMod 2) :
    awgnCondLikelihood N₀ r c =
      ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal (bpskMod (c i)) (N₀ / 2) (r i) := by
  rw [awgnCondLikelihood]

/-- Closed-form expression for the AWGN conditional likelihood in terms of squared Euclidean
distance (`main.tex:337`, `\label{eq:cond_prob}`). -/
theorem awgnCondLikelihood_eq {n : ℕ} (N₀ : ℝ≥0)
    (r : EuclideanSpace ℝ (Fin n)) (c : Fin n → ZMod 2) :
    awgnCondLikelihood N₀ r c =
      (√(Real.pi * (N₀ : ℝ)))⁻¹ ^ n *
        Real.exp (-(dist r (bpskVec c) ^ 2) / (N₀ : ℝ)) := by
  have h2v : (2 : ℝ) * ((N₀ / 2 : ℝ≥0) : ℝ) = (N₀ : ℝ) := by
    push_cast
    ring
  have h2πv : (2 : ℝ) * Real.pi * ((N₀ / 2 : ℝ≥0) : ℝ) = Real.pi * (N₀ : ℝ) := by
    push_cast
    ring
  rw [awgnCondLikelihood_def]
  simp_rw [ProbabilityTheory.gaussianPDFReal_def, h2v, h2πv]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Real.exp_sum, EuclideanSpace.dist_sq_eq]
  congr 1
  simp_rw [Real.dist_eq, sq_abs, bpskVec_apply]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- Maximizing the AWGN conditional likelihood over codewords `c ∈ C` is equivalent to minimizing
the squared Euclidean distance `d_E² = dist r (bpskVec c) ^ 2` (`main.tex:345`,
`\label{eq:euclid_dist}`). -/
theorem mlDecode_iff_min_sqDist {n : ℕ} {N₀ : ℝ≥0} (hN₀ : 0 < (N₀ : ℝ))
    (C : LinearCode (ZMod 2) (Fin n)) (r : EuclideanSpace ℝ (Fin n)) (cHat : Fin n → ZMod 2) :
    (∀ c ∈ C, awgnCondLikelihood N₀ r c ≤ awgnCondLikelihood N₀ r cHat) ↔
      (∀ c ∈ C, dist r (bpskVec cHat) ^ 2 ≤ dist r (bpskVec c) ^ 2) := by
  have hπN₀ : 0 < (√(Real.pi * (N₀ : ℝ)))⁻¹ := by positivity
  have hpow : 0 < (√(Real.pi * (N₀ : ℝ)))⁻¹ ^ n := pow_pos hπN₀ n
  constructor
  · intro hmax c hc
    have hle := hmax c hc
    rw [awgnCondLikelihood_eq, awgnCondLikelihood_eq] at hle
    have hexp :
        Real.exp (-(dist r (bpskVec c) ^ 2) / (N₀ : ℝ)) ≤
          Real.exp (-(dist r (bpskVec cHat) ^ 2) / (N₀ : ℝ)) :=
      le_of_mul_le_mul_left hle hpow
    rw [Real.exp_le_exp] at hexp
    have hdiv : -(dist r (bpskVec c) ^ 2) ≤ -(dist r (bpskVec cHat) ^ 2) := by
      have := mul_le_mul_of_nonneg_right hexp hN₀.le
      simpa [div_mul_cancel₀ _ hN₀.ne'] using this
    linarith
  · intro hmin c hc
    rw [awgnCondLikelihood_eq, awgnCondLikelihood_eq]
    refine mul_le_mul_of_nonneg_left ?_ hpow.le
    rw [Real.exp_le_exp]
    have hneg : -(dist r (bpskVec c) ^ 2) ≤ -(dist r (bpskVec cHat) ^ 2) :=
      neg_le_neg (hmin c hc)
    exact div_le_div_of_nonneg_right hneg hN₀.le

/-- Codeword membership via parity-check syndrome (`main.tex:352`, `\label{eq:check}`):
`θ(r) + eHat ∈ C` iff `H *ᵥ eHat = H *ᵥ θ(r)`. -/
theorem codeword_mem_iff_syndrome {n m : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (hH : C.IsParityCheckMatrix H)
    (r eHat : Fin n → ZMod 2) :
    r + eHat ∈ C ↔ H *ᵥ eHat = H *ᵥ r := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH, Matrix.mulVec_add]
  constructor
  · intro h
    have h1 := congrArg (· + H *ᵥ r) h
    simp only [zero_add] at h1
    have h2 : H *ᵥ r + H *ᵥ eHat + H *ᵥ r = H *ᵥ eHat := by
      ext i
      have h20 : (2 : ZMod 2) = 0 := by decide
      calc (H *ᵥ r) i + (H *ᵥ eHat) i + (H *ᵥ r) i
          = (H *ᵥ eHat) i + 2 * (H *ᵥ r) i := by ring
        _ = (H *ᵥ eHat) i := by simp [h20]
    simpa [h2] using h1
  · intro h
    rw [← h]
    ext i
    have h20 : (2 : ZMod 2) = 0 := by decide
    calc (H *ᵥ eHat) i + (H *ᵥ eHat) i = 2 * (H *ᵥ eHat) i := by ring
      _ = 0 := by simp [h20]

/-- Reliability ordering permutation `π̇ : Fin n → Fin n` sorting `|r_i|` in ascending order. -/
noncomputable def reliabilitySort {n : ℕ} (r : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort fun i ↦ |r i|

theorem reliabilitySort_def {n : ℕ} (r : Fin n → ℝ) :
    reliabilitySort r = Tuple.sort fun i ↦ |r i| := by
  rw [reliabilitySort]

theorem reliabilitySort_monotone {n : ℕ} (r : Fin n → ℝ) :
    Monotone fun i ↦ |r (reliabilitySort r i)| := by
  rw [reliabilitySort_def]
  exact Tuple.monotone_sort fun i ↦ |r i|

/-- Vector permutation `π` mapping a reliability-ordered pattern `z` to the channel error pattern
`eHat` (`eHat (π̇ i) = z i`, equivalently `eHat j = z (π̇⁻¹ j)`). -/
noncomputable def applyReliabilityPerm {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) :
    Fin n → ZMod 2 :=
  fun j ↦ z ((reliabilitySort r).symm j)

theorem applyReliabilityPerm_def {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) :
    applyReliabilityPerm r z = fun j ↦ z ((reliabilitySort r).symm j) := by
  ext j
  rw [applyReliabilityPerm]

@[simp]
theorem applyReliabilityPerm_apply {n : ℕ} (r : Fin n → ℝ) (z : Fin n → ZMod 2) (i : Fin n) :
    applyReliabilityPerm r z (reliabilitySort r i) = z i := by
  simp [applyReliabilityPerm]

/-- Logistic weight `w_L(z) = ∑_{i=1}^n z_i · i` (`main.tex:371`, `\label{eq:w_L}`), using
1-based index `(i : ℕ) + 1`. -/
def logisticWeight {n : ℕ} (z : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, (z i).val * ((i : ℕ) + 1)

theorem logisticWeight_def {n : ℕ} (z : Fin n → ZMod 2) :
    logisticWeight z = ∑ i : Fin n, (z i).val * ((i : ℕ) + 1) := by
  rw [logisticWeight]

theorem logisticWeight_eq_sum_support {n : ℕ} (z : Fin n → ZMod 2) :
    logisticWeight z = ∑ i ∈ supportFinset z, ((i : ℕ) + 1) := by
  rw [logisticWeight_def, ← Finset.sum_filter_ne_zero]
  refine Finset.sum_congr ?_ ?_
  · ext i
    simp [supportFinset, ZMod.val_eq_zero]
  · intro i hi
    simp only [mem_supportFinset] at hi
    have hlt : (z i).val < 2 := ZMod.val_lt (z i)
    have hpos : 0 < (z i).val := Nat.pos_of_ne_zero (by simpa [ZMod.val_eq_zero] using hi)
    have hval : (z i).val = 1 := by omega
    simp [hval]

@[simp]
theorem logisticWeight_zero {n : ℕ} : logisticWeight (0 : Fin n → ZMod 2) = 0 := by
  simp [logisticWeight]

/-- Unbounded distinct-part integer partitions of `w` (`main.tex:378`, `\label{def:int_part}`):
all subsets `I ⊆ [1, w]` summing to `w`. -/
def distinctPartitions (w : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 w).powerset.filter fun I ↦ ∑ j ∈ I, j = w

theorem distinctPartitions_def (w : ℕ) :
    distinctPartitions w = (Finset.Icc 1 w).powerset.filter fun I ↦ ∑ j ∈ I, j = w := by
  rw [distinctPartitions]

@[simp]
theorem mem_distinctPartitions {w : ℕ} {I : Finset ℕ} :
    I ∈ distinctPartitions w ↔ I ⊆ Finset.Icc 1 w ∧ ∑ j ∈ I, j = w := by
  simp [distinctPartitions]

/-- Length-bounded distinct-part integer partitions of `w` with all parts `≤ n`. -/
def distinctPartitionsBounded (w n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 (min w n)).powerset.filter fun I ↦ ∑ j ∈ I, j = w

theorem distinctPartitionsBounded_def (w n : ℕ) :
    distinctPartitionsBounded w n =
      (Finset.Icc 1 (min w n)).powerset.filter fun I ↦ ∑ j ∈ I, j = w := by
  rw [distinctPartitionsBounded]

@[simp]
theorem mem_distinctPartitionsBounded {w n : ℕ} {I : Finset ℕ} :
    I ∈ distinctPartitionsBounded w n ↔
      I ⊆ Finset.Icc 1 (min w n) ∧ ∑ j ∈ I, j = w := by
  simp [distinctPartitionsBounded]

/-- Every positive integer `w ≥ 1` has at least the singleton partition `{w}` in
`distinctPartitions w` (`main.tex:385`). -/
theorem singleton_mem_distinctPartitions {w : ℕ} (hw : 1 ≤ w) :
    ({w} : Finset ℕ) ∈ distinctPartitions w := by
  simp [mem_distinctPartitions, Finset.singleton_subset_iff, hw]

/-- Bijection between `distinctPartitions w` and Mathlib's `Nat.Partition.distincts w`. -/
noncomputable def distinctPartitionsEquiv (w : ℕ) :
    {I : Finset ℕ // I ∈ distinctPartitions w} ≃
      {p : Nat.Partition w // p ∈ Nat.Partition.distincts w} where
  toFun I :=
    have hsum : I.1.val.sum = w := by
      simpa [Finset.sum_val] using (mem_distinctPartitions.mp I.2).2
    ⟨Nat.Partition.ofSums w I.1.val hsum, by
      rw [Nat.Partition.distincts, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Multiset.nodup_iff_count_le_one]
      intro a
      by_cases ha : a = 0
      · subst ha
        rw [Nat.Partition.count_ofSums_zero]
        omega
      · rw [Nat.Partition.count_ofSums_of_ne_zero hsum ha]
        exact Multiset.nodup_iff_count_le_one.mp I.1.nodup a⟩
  invFun p :=
    have hnd : p.1.parts.Nodup := by
      simpa [Nat.Partition.distincts] using p.2
    ⟨⟨p.1.parts, hnd⟩, by
      rw [mem_distinctPartitions]
      refine ⟨?_, ?_⟩
      · intro a ha
        rw [Finset.mem_Icc]
        exact ⟨p.1.parts_pos ha, p.1.le_of_mem_parts ha⟩
      · simpa [Finset.sum_val] using p.1.parts_sum⟩
  left_inv I := by
    apply Subtype.ext
    apply Finset.ext
    intro a
    by_cases ha : a = 0
    · subst ha
      have hnot : (0 : ℕ) ∉ I.1 := fun h0 ↦ by
        have := Finset.mem_Icc.mp ((mem_distinctPartitions.mp I.2).1 h0)
        omega
      have hnot2 : (0 : ℕ) ∉ (Nat.Partition.ofSums w I.1.val
          (by simpa [Finset.sum_val] using (mem_distinctPartitions.mp I.2).2)).parts := by
        intro h0
        exact Nat.ne_of_gt (Nat.Partition.parts_pos _ h0) rfl
      simp [hnot]
    · have hsum : I.1.val.sum = w := by
        simpa [Finset.sum_val] using (mem_distinctPartitions.mp I.2).2
      have hcnt :
          (Nat.Partition.ofSums w I.1.val hsum).parts.count a = I.1.val.count a :=
        Nat.Partition.count_ofSums_of_ne_zero hsum ha
      change a ∈ (Nat.Partition.ofSums w I.1.val hsum).parts ↔ a ∈ I.1.val
      rw [← Multiset.count_pos, ← Multiset.count_pos, hcnt]
  right_inv p := by
    apply Subtype.ext
    ext a
    have hnd : p.1.parts.Nodup := by
      simpa [Nat.Partition.distincts] using p.2
    by_cases ha : a = 0
    · subst ha
      have hnot : (0 : ℕ) ∉ p.1.parts := fun h0 ↦ Nat.ne_of_gt (p.1.parts_pos h0) rfl
      rw [Nat.Partition.count_ofSums_zero]
      exact (Multiset.count_eq_zero.mpr hnot).symm
    · have hsum : (⟨p.1.parts, hnd⟩ : Finset ℕ).val.sum = w := by
        simpa using p.1.parts_sum
      exact Nat.Partition.count_ofSums_of_ne_zero hsum ha

/-- Binary error vector `z ∈ 𝔽₂^n` corresponding to a distinct-part subset `I`
(`z_j = 1` iff `j ∈ I`, `main.tex:383`, `\label{def:int_part}`). -/
def partToErrorVec (n : ℕ) (I : Finset ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if (i : ℕ) + 1 ∈ I then 1 else 0

theorem partToErrorVec_def (n : ℕ) (I : Finset ℕ) :
    partToErrorVec n I = fun i : Fin n ↦ if (i : ℕ) + 1 ∈ I then 1 else 0 := by
  ext i
  simp [partToErrorVec]

@[simp]
theorem partToErrorVec_apply (n : ℕ) (I : Finset ℕ) (i : Fin n) :
    partToErrorVec n I i = if (i : ℕ) + 1 ∈ I then 1 else 0 := by
  rw [partToErrorVec]

/-- Recover the 1-based support subset `I ⊆ [1, n]` from a binary error vector `z`. -/
def errorVecToPart {n : ℕ} (z : Fin n → ZMod 2) : Finset ℕ :=
  (supportFinset z).image fun i : Fin n ↦ (i : ℕ) + 1

theorem errorVecToPart_def {n : ℕ} (z : Fin n → ZMod 2) :
    errorVecToPart z = (supportFinset z).image fun i : Fin n ↦ (i : ℕ) + 1 := by
  rw [errorVecToPart]

@[simp]
theorem mem_errorVecToPart {n : ℕ} {z : Fin n → ZMod 2} {j : ℕ} :
    j ∈ errorVecToPart z ↔ ∃ i : Fin n, z i ≠ 0 ∧ (i : ℕ) + 1 = j := by
  simp [errorVecToPart]

theorem errorVecToPart_partToErrorVec {n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n) :
    errorVecToPart (partToErrorVec n I) = I := by
  ext j
  rw [mem_errorVecToPart]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [partToErrorVec_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hi
    exact hi
  · intro hj
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp (hI hj)
    refine ⟨⟨j - 1, by omega⟩, ?_, by simp; omega⟩
    simp [partToErrorVec_apply, Nat.sub_add_cancel hj1, hj]

theorem partToErrorVec_errorVecToPart {n : ℕ} (z : Fin n → ZMod 2) :
    partToErrorVec n (errorVecToPart z) = z := by
  ext i
  have hiff : (i : ℕ) + 1 ∈ errorVecToPart z ↔ z i ≠ 0 := by
    rw [mem_errorVecToPart]
    constructor
    · rintro ⟨i', hi', heq⟩
      have : i' = i := Fin.ext (by omega)
      subst this
      exact hi'
    · intro hi
      exact ⟨i, hi, rfl⟩
  by_cases hzi : z i = 0
  · have hn : ¬ ((i : ℕ) + 1 ∈ errorVecToPart z) := by simpa [hzi] using hiff
    simp [partToErrorVec_apply, hn, hzi]
  · have hy : (i : ℕ) + 1 ∈ errorVecToPart z := hiff.mpr hzi
    have hlt : (z i).val < 2 := ZMod.val_lt (z i)
    have hne : (z i).val ≠ 0 := by simpa [ZMod.val_eq_zero] using hzi
    have hv1 : (z i).val = 1 := by omega
    have hcast : ((z i).val : ZMod 2) = z i := ZMod.natCast_zmod_val (z i)
    have hval : z i = 1 := by simpa [hv1] using hcast.symm
    simp [partToErrorVec_apply, hy, hval]

theorem sum_errorVecToPart {n : ℕ} (z : Fin n → ZMod 2) :
    ∑ j ∈ errorVecToPart z, j = logisticWeight z := by
  rw [errorVecToPart_def, Finset.sum_image, logisticWeight_eq_sum_support]
  intro a _ b _ hab
  dsimp only at hab
  exact Fin.ext (by omega)

theorem errorVecToPart_mem_distinctPartitionsBounded {n : ℕ} (z : Fin n → ZMod 2) :
    errorVecToPart z ∈ distinctPartitionsBounded (logisticWeight z) n := by
  rw [mem_distinctPartitionsBounded]
  refine ⟨?_, sum_errorVecToPart z⟩
  intro j hj
  rw [mem_errorVecToPart] at hj
  rcases hj with ⟨i, hi, rfl⟩
  rw [Finset.mem_Icc]
  refine ⟨by omega, le_min ?_ i.isLt⟩
  rw [logisticWeight_eq_sum_support]
  exact Finset.single_le_sum (f := fun i : Fin n ↦ (i : ℕ) + 1)
    (fun _ _ ↦ Nat.zero_le _) (mem_supportFinset.mpr hi)

theorem logisticWeight_partToErrorVec {n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n) :
    logisticWeight (partToErrorVec n I) = ∑ j ∈ I, j := by
  rw [← sum_errorVecToPart, errorVecToPart_partToErrorVec hI]

theorem hammingNorm_partToErrorVec {n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n) :
    hammingNorm (partToErrorVec n I) = I.card := by
  rw [← card_supportFinset]
  have hcard : (supportFinset (partToErrorVec n I)).card =
      ((supportFinset (partToErrorVec n I)).image fun i : Fin n ↦ (i : ℕ) + 1).card :=
    (Finset.card_image_of_injective _ fun a b hab ↦ Fin.ext (by omega)).symm
  rw [hcard, ← errorVecToPart_def, errorVecToPart_partToErrorVec hI]

/-- Equivalence between length-bounded distinct partitions of `w` (`I ⊆ [1, min w n]`) and
binary error patterns `z : Fin n → ZMod 2` of logistic weight `w` (`main.tex:376-384`). -/
def partToErrorVecEquiv (w n : ℕ) :
    {I : Finset ℕ // I ∈ distinctPartitionsBounded w n} ≃
      {z : Fin n → ZMod 2 // logisticWeight z = w} where
  toFun I :=
    have hIsub : I.1 ⊆ Finset.Icc 1 n := fun j hj ↦
      Finset.Icc_subset_Icc_right (min_le_right w n) ((mem_distinctPartitionsBounded.mp I.2).1 hj)
    ⟨partToErrorVec n I.1, by
      rw [logisticWeight_partToErrorVec hIsub]
      exact (mem_distinctPartitionsBounded.mp I.2).2⟩
  invFun z := ⟨errorVecToPart z.1, by
    simpa [z.2] using errorVecToPart_mem_distinctPartitionsBounded z.1⟩
  left_inv I := by
    apply Subtype.ext
    have hIsub : I.1 ⊆ Finset.Icc 1 n := fun j hj ↦
      Finset.Icc_subset_Icc_right (min_le_right w n) ((mem_distinctPartitionsBounded.mp I.2).1 hj)
    exact errorVecToPart_partToErrorVec hIsub
  right_inv z := by
    apply Subtype.ext
    exact partToErrorVec_errorVecToPart z.1

/-- Received sequence in Example `ex:permut` (`main.tex:387-400`). -/
noncomputable def exPermutReceived : Fin 8 → ℝ :=
  ![0.5, -1.2, 0.8, 1.8, -1, -0.2, 0.7, -0.9]

/-- Expected 0-indexed reliability permutation `[5, 0, 6, 2, 7, 4, 1, 3]` (1-indexed
`[6, 1, 7, 3, 8, 5, 2, 4]`) for `exPermutReceived`. -/
def exPermutExpected : Equiv.Perm (Fin 8) where
  toFun := ![5, 0, 6, 2, 7, 4, 1, 3]
  invFun := ![1, 6, 3, 7, 5, 0, 2, 4]
  left_inv := by decide
  right_inv := by decide

/-- Verification of the reliability permutation in `ex:permut` (`main.tex:392`). -/
theorem exPermut_sort_eq : reliabilitySort exPermutReceived = exPermutExpected := by
  symm
  rw [reliabilitySort_def, Tuple.eq_sort_iff]
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [exPermutExpected, exPermutReceived] at hij ⊢ <;> norm_num
  · intro i j hle hval
    fin_cases i <;> fin_cases j <;> simp [exPermutExpected, exPermutReceived] at hle hval ⊢ <;>
      norm_num at hval

/-- All four distinct-part integer partitions `{6}, {1, 5}, {2, 4}, {1, 2, 3}` of `w_L = 6`
map via `partToErrorVec` and `applyReliabilityPerm` to the exact error patterns in `ex:permut`
(`main.tex:395-398`). -/
theorem exPermut_errorPatterns :
    applyReliabilityPerm exPermutReceived (partToErrorVec 8 {6}) = ![0, 0, 0, 0, 1, 0, 0, 0] ∧
      applyReliabilityPerm exPermutReceived (partToErrorVec 8 {1, 5}) =
        ![0, 0, 0, 0, 0, 1, 0, 1] ∧
      applyReliabilityPerm exPermutReceived (partToErrorVec 8 {2, 4}) =
        ![1, 0, 1, 0, 0, 0, 0, 0] ∧
      applyReliabilityPerm exPermutReceived (partToErrorVec 8 {1, 2, 3}) =
        ![1, 0, 0, 0, 0, 1, 1, 0] := by
  have hsort : reliabilitySort exPermutReceived = exPermutExpected := exPermut_sort_eq
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext j
      rw [applyReliabilityPerm_def, hsort]
      fin_cases j <;> simp [exPermutExpected, partToErrorVec_apply]

end Papers.arxiv_2305_14892

end
