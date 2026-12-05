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

public import CslibFrontier.Probability.MarkovChain.Basic
public import CslibFrontier.Probability.MarkovChain.HittingTime
public import Mathlib.Data.Matrix.Block
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Absorbing Random Walk on a Finite Set `N` (Section II.2)

Formalization of Section II.2 (Lemma 5, Lemma 7, and Theorems 1–3) of Ahmed Drissi,
*A New cryptanalysis model based on random and quantum walks* (`arXiv:2309.11997`).

## Main definitions

- `Papers.arxiv_2309_11997.setWalkMatrix`: the `n × n` row-stochastic transition matrix `P` on a
  finite set `N` with marked absorbing subset `M ⊆ N`.
- `Papers.arxiv_2309_11997.transientMatrix` and `absorbingBlockMatrix`: the blocks `Q` and `P₁`
  in the canonical block decomposition `P = [[I, 0], [P₁, Q]]`.
- `Papers.arxiv_2309_11997.setWalkPMF`, `setWalkChain`, and `setWalkKernel`: the corresponding
  `PMF`, `Cslib.Probability.MarkovChain`, and `ProbabilityTheory.Kernel` representations.
- `Papers.arxiv_2309_11997.absorptionProb`: hitting probability `f_{ij}` from `i` to `j` defined
  on the canonical Markov path measure `TauCeti.Probability.markovChainLaw`.
- `Papers.arxiv_2309_11997.expectedAbsorptionTime`: expected hitting time `n_i = E[N_i]` to `M`.

## Main results

- `Papers.arxiv_2309_11997.setWalkMatrix_block_decomposition`: exact block form
  `[[I, 0], [P₁, Q]]`.
- `Papers.arxiv_2309_11997.lemma5_counterexample_single_unmarked`,
  `lemma5_transientMatrix_isUnit_iff`, and `fundamentalMatrix_isUnit`:
  Lemma 5, refuting unconditional invertibility of `Q` at `|N \ M| = 1` (e.g. `n = 2, m = 1`, where
  `Q = 0`), proving the sharp characterization `IsUnit Q ↔ |N \ M| ≠ 1`, and proving invertibility
  of the fundamental matrix `I - Q` for all `M.Nonempty`.
- `Papers.arxiv_2309_11997.lemma7_transient_set_eq` and `lemma7_marked_recurrent_class`:
  Lemma 7, classifying `N \ M` as the transient states and each `{x}` (`x ∈ M`) as a singleton
  recurrent communicating class.
- `Papers.arxiv_2309_11997.theorem1_absorption_prob_linear_system` and
  `absorptionProb_eq_inv_card`: Theorem 1, `f = Q f + p` for every `j ∈ M` (with unique solution
  `f_{ij} = 1 / |M|`).
- `Papers.arxiv_2309_11997.theorem2_expected_absorption_time_system` and
  `expectedAbsorptionTime_eq`: Theorem 2, `(I - Q) n = 1` (with unique solution
  `n_i = (|N| - 1) / |M|`).
- `Papers.arxiv_2309_11997.theorem3_right_eigenvector_counterexample` and
  `theorem3_unique_stationary_and_convergence`: Theorem 3, refuting the right-eigenvector typo
  `P π = π` (whose unique normalized solution is uniform `1 / n ≠ lim p_{ij}^{(t)}`) and proving
  existence, uniqueness, and pointwise convergence for the stationary distribution system
  `πᵀ P = πᵀ`, `∑ π_j = 1` when `|M| = 1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2309_11997

section Definitions

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Transition matrix `P` of the uniform absorbing random walk on a finite set `N` with marked
absorbing subset `M ⊆ N` (`paper.md`, lines 98–103). -/
def setWalkMatrix (M : Finset N) : Matrix N N ℝ :=
  Matrix.of fun i j ↦
    if i ∈ M then (if i = j then 1 else 0)
    else (if i = j then 0 else ((Fintype.card N : ℝ) - 1)⁻¹)

/-- Transition submatrix `Q` between unmarked (transient) states `N \ M` (`paper.md`, lines
107–114). -/
def transientMatrix (M : Finset N) :
    Matrix {x : N // x ∉ M} {x : N // x ∉ M} ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else ((Fintype.card N : ℝ) - 1)⁻¹

/-- Transition submatrix `P₁` from unmarked states `N \ M` to marked states `M` (`paper.md`,
lines 116–122). -/
def absorbingBlockMatrix (M : Finset N) :
    Matrix {x : N // x ∉ M} {x : N // x ∈ M} ℝ :=
  Matrix.of fun _ _ ↦ ((Fintype.card N : ℝ) - 1)⁻¹

/-- Canonical partition equivalence `{x // x ∈ M} ⊕ {x // x ∉ M} ≃ N` rearranging `N` so that marked
elements precede unmarked elements (`paper.md`, line 105). -/
def markedPartitionEquiv (M : Finset N) : {x : N // x ∈ M} ⊕ {x : N // x ∉ M} ≃ N :=
  Equiv.sumCompl (· ∈ M)

/-- Entrywise evaluation of `setWalkMatrix`. -/
theorem setWalkMatrix_apply (M : Finset N) (i j : N) :
    setWalkMatrix M i j =
      if i ∈ M then (if i = j then 1 else 0)
      else (if i = j then 0 else ((Fintype.card N : ℝ) - 1)⁻¹) := by rfl

/-- Entrywise evaluation of `transientMatrix`. -/
theorem transientMatrix_apply (M : Finset N) (i j : {x : N // x ∉ M}) :
    transientMatrix M i j = if i = j then 0 else ((Fintype.card N : ℝ) - 1)⁻¹ := by rfl

omit [DecidableEq N] in
/-- Entrywise evaluation of `absorbingBlockMatrix`. -/
theorem absorbingBlockMatrix_apply (M : Finset N) (i : {x : N // x ∉ M}) (j : {x : N // x ∈ M}) :
    absorbingBlockMatrix M i j = ((Fintype.card N : ℝ) - 1)⁻¹ := by rfl

/-- Block decomposition `P = [[I_m, 0], [P₁, Q]]` (`paper.md`, lines 105–123). -/
theorem setWalkMatrix_block_decomposition (M : Finset N) :
    (setWalkMatrix M).submatrix (markedPartitionEquiv M) (markedPartitionEquiv M) =
      Matrix.fromBlocks (1 : Matrix {x : N // x ∈ M} {x : N // x ∈ M} ℝ) 0
        (absorbingBlockMatrix M) (transientMatrix M) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [Matrix.submatrix_apply, markedPartitionEquiv, Equiv.sumCompl_apply_inl,
        setWalkMatrix_apply, i.2, ↓reduceIte, Matrix.fromBlocks_apply₁₁, Matrix.one_apply,
        Subtype.ext_iff]
    | inr j =>
      have hne : i.1 ≠ j.1 := fun h ↦ j.2 (h ▸ i.2)
      simp [markedPartitionEquiv, setWalkMatrix_apply, i.2, hne]
  | inr i =>
    cases j with
    | inl j =>
      have hne : i.1 ≠ j.1 := fun h ↦ i.2 (h ▸ j.2)
      simp [markedPartitionEquiv, setWalkMatrix_apply, absorbingBlockMatrix_apply, i.2, hne]
    | inr j =>
      simp only [Matrix.submatrix_apply, markedPartitionEquiv, Equiv.sumCompl_apply_inr,
        setWalkMatrix_apply, i.2, ↓reduceIte, Matrix.fromBlocks_apply₂₂, transientMatrix_apply,
        Subtype.ext_iff]

/-- All entries of `setWalkMatrix M` are nonnegative when `2 ≤ |N|`. -/
theorem setWalkMatrix_nonneg (M : Finset N) (hN : 2 ≤ Fintype.card N) (i j : N) :
    0 ≤ setWalkMatrix M i j := by
  have hden : (0 : ℝ) < (Fintype.card N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
    linarith
  rw [setWalkMatrix_apply]
  split_ifs <;> positivity

/-- Every row of `setWalkMatrix M` sums to `1` when `2 ≤ |N|`. -/
theorem setWalkMatrix_row_sum (M : Finset N) (hN : 2 ≤ Fintype.card N) (i : N) :
    ∑ j : N, setWalkMatrix M i j = 1 := by
  have hden : (Fintype.card N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
    linarith
  by_cases hi : i ∈ M
  · simp [setWalkMatrix_apply, hi]
  · simp only [setWalkMatrix_apply, hi, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    have hcongr : ∑ j ∈ Finset.univ.erase i,
        (if i = j then (0 : ℝ) else ((Fintype.card N : ℝ) - 1)⁻¹) =
        ∑ _j ∈ Finset.univ.erase i, ((Fintype.card N : ℝ) - 1)⁻¹ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hne]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card N),
      Nat.cast_one, mul_inv_cancel₀ hden]

/-- One-step transition `PMF` for the absorbing random walk on `N`. -/
def setWalkPMF (M : Finset N) (hN : 2 ≤ Fintype.card N) (i : N) : PMF N :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (setWalkMatrix M i j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ setWalkMatrix_nonneg M hN i j),
      setWalkMatrix_row_sum M hN i, ENNReal.ofReal_one])

@[simp]
theorem setWalkPMF_apply (M : Finset N) (hN : 2 ≤ Fintype.card N) (i j : N) :
    setWalkPMF M hN i j = ENNReal.ofReal (setWalkMatrix M i j) := by rfl

/-- The absorbing walk on `N` as a `Cslib.Probability.MarkovChain`. -/
def setWalkChain (M : Finset N) (hN : 2 ≤ Fintype.card N) :
    Cslib.Probability.MarkovChain N :=
  ⟨setWalkPMF M hN⟩

@[simp]
theorem setWalkChain_apply (M : Finset N) (hN : 2 ≤ Fintype.card N) (i j : N) :
    setWalkChain M hN i j = ENNReal.ofReal (setWalkMatrix M i j) := by rfl

/-- The absorbing walk on `N` as a `ProbabilityTheory.Kernel` (via `Kernel.ofPMF`). -/
def setWalkKernel [MeasurableSpace N] [DiscreteMeasurableSpace N]
    (M : Finset N) (hN : 2 ≤ Fintype.card N) : Kernel N N :=
  Kernel.ofPMF (setWalkPMF M hN)

instance setWalkKernel_isMarkovKernel [MeasurableSpace N] [DiscreteMeasurableSpace N]
    (M : Finset N) (hN : 2 ≤ Fintype.card N) : IsMarkovKernel (setWalkKernel M hN) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF (setWalkPMF M hN)))

/-- Single-step singleton probabilities of `setWalkKernel` agree with `setWalkMatrix`. -/
theorem setWalkKernel_apply_singleton [MeasurableSpace N] [DiscreteMeasurableSpace N]
    (M : Finset N) (hN : 2 ≤ Fintype.card N) (i j : N) :
    setWalkKernel M hN i {j} = ENNReal.ofReal (setWalkMatrix M i j) := by
  rw [setWalkKernel, Kernel.ofPMF_apply_singleton, setWalkPMF_apply]

/-- Matrix powers of `setWalkMatrix M` have nonnegative entries. -/
theorem setWalkMatrix_pow_nonneg (M : Finset N) (hN : 2 ≤ Fintype.card N) (t : ℕ) (i j : N) :
    0 ≤ (setWalkMatrix M ^ t) i j := by
  induction t generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (setWalkMatrix_nonneg M hN k j)

/-- The `t`-step transition probabilities of `setWalkKernel` match the `t`-th power of
`setWalkMatrix`. -/
theorem setWalkKernel_pow_apply_singleton [MeasurableSpace N] [DiscreteMeasurableSpace N]
    (M : Finset N) (hN : 2 ≤ Fintype.card N) (t : ℕ) (i j : N) :
    (setWalkKernel M hN ^ t) i {j} = ENNReal.ofReal ((setWalkMatrix M ^ t) i j) := by
  induction t generalizing i j with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, pow_zero, Matrix.one_apply,
      Measure.dirac_apply' _ (measurableSet_singleton j)]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Set.indicator_of_notMem]
  | succ t ih =>
    rw [Kernel.pow_add_apply_singleton (setWalkKernel M hN) t 1 i j, pow_one,
      pow_succ, Matrix.mul_apply, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (setWalkMatrix_pow_nonneg M hN t i k) (setWalkMatrix_nonneg M hN k j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ih i k, setWalkKernel_apply_singleton M hN k j,
      ENNReal.ofReal_mul (setWalkMatrix_pow_nonneg M hN t i k)]

/-- Real-valued `t`-step transition probabilities of `setWalkKernel` equal `(P^t)_{ij}`. -/
theorem setWalkKernel_pow_real_apply_singleton [MeasurableSpace N] [DiscreteMeasurableSpace N]
    (M : Finset N) (hN : 2 ≤ Fintype.card N) (t : ℕ) (i j : N) :
    ((setWalkKernel M hN ^ t) i).real {j} = (setWalkMatrix M ^ t) i j := by
  rw [Measure.real, setWalkKernel_pow_apply_singleton,
    ENNReal.toReal_ofReal (setWalkMatrix_pow_nonneg M hN t i j)]

/-! ### Lemma 5: Invertibility of `Q` (counterexample at `n - m = 1`, sharp repair) and `I - Q` -/

/-- **Lemma 5 (counterexample)** (`paper.md`, lines 124–125):
When `n = 2` and `m = 1` (so `n - m = 1` unmarked state), `Q` is the `1 × 1` zero matrix and is
not invertible. -/
theorem lemma5_counterexample_single_unmarked :
    let M : Finset (Fin 2) := {0}
    transientMatrix M = 0 ∧ ¬ IsUnit (transientMatrix M) := by
  intro M
  have hzero : transientMatrix M = 0 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha1 : a = 1 := by fin_cases a <;> simp [M] at ha ⊢
    have hb1 : b = 1 := by fin_cases b <;> simp [M] at hb ⊢
    have hab : (⟨a, ha⟩ : {x : Fin 2 // x ∉ M}) = ⟨b, hb⟩ := Subtype.ext (ha1.trans hb1.symm)
    simp [transientMatrix_apply, hab]
  refine ⟨hzero, ?_⟩
  rw [hzero]
  intro hunit
  have h10 : (1 : Matrix {x : Fin 2 // x ∉ M} {x : Fin 2 // x ∉ M} ℝ) = 0 := by
    rcases hunit with ⟨u, hu⟩
    have := u.mul_inv
    rw [hu, zero_mul] at this
    exact this.symm
  have hne : (1 : Matrix {x : Fin 2 // x ∉ M} {x : Fin 2 // x ∉ M} ℝ)
      ⟨1, by simp [M]⟩ ⟨1, by simp [M]⟩ ≠ 0 := by simp
  exact hne (congrFun (congrFun h10 _) _)

/-- **Lemma 5 (sharp characterization)** (`paper.md`, lines 124–125):
For `2 ≤ |N|`, the transient block `Q` is invertible if and only if `|N \ M| ≠ 1` (in particular
for every `|N \ M| ≥ 2`). -/
theorem lemma5_transientMatrix_isUnit_iff (M : Finset N) (hN : 2 ≤ Fintype.card N) :
    IsUnit (transientMatrix M) ↔ Fintype.card {x : N // x ∉ M} ≠ 1 := by
  set r := Fintype.card {x : N // x ∉ M}
  set n := Fintype.card N
  have hn_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hN
    linarith
  constructor
  · intro hunit hr1
    have hsub : Subsingleton {x : N // x ∉ M} :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨x₀⟩ : Nonempty {x : N // x ∉ M} := Fintype.card_pos_iff.mp (by omega)
    have hzero : transientMatrix M = 0 := by
      ext i j
      rw [Subsingleton.elim i j]
      simp [transientMatrix_apply]
    rw [hzero] at hunit
    rcases hunit with ⟨u, hu⟩
    have h10 : (1 : Matrix {x : N // x ∉ M} {x : N // x ∉ M} ℝ) = 0 := by
      have := u.mul_inv
      rw [hu, zero_mul] at this
      exact this.symm
    have hne : (1 : Matrix {x : N // x ∉ M} {x : N // x ∉ M} ℝ) x₀ x₀ ≠ 0 := by simp
    exact hne (congrFun (congrFun h10 _) _)
  · intro hr_ne
    by_cases hr0 : r = 0
    · have : IsEmpty {x : N // x ∉ M} := Fintype.card_eq_zero_iff.mp hr0
      have h1 : transientMatrix M = 1 := by ext i; exact isEmptyElim i
      rw [h1]
      exact isUnit_one
    · have hr2 : 2 ≤ r := by omega
      have hr_sub_ne : (r : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        linarith
      let Qinv : Matrix {x : N // x ∉ M} {x : N // x ∉ M} ℝ :=
        Matrix.of fun i j ↦
          ((n : ℝ) - 1) * (if i = j then ((r : ℝ) - 1)⁻¹ - 1 else ((r : ℝ) - 1)⁻¹)
      have hmul_left : transientMatrix M * Qinv = 1 := by
        ext i k
        rw [Matrix.mul_apply, Matrix.one_apply]
        by_cases hik : i = k
        · subst hik
          simp only [↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [transientMatrix_apply, ↓reduceIte, zero_mul, zero_add]
          have hterm : ∑ x ∈ Finset.univ.erase i,
              (if i = x then (0 : ℝ) else ((n : ℝ) - 1)⁻¹) * Qinv x i =
              ∑ _x ∈ Finset.univ.erase i, ((r : ℝ) - 1)⁻¹ := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hne : i ≠ x := (Finset.ne_of_mem_erase hx).symm
            have hne' : x ≠ i := Finset.ne_of_mem_erase hx
            simp only [hne, hne', ↓reduceIte, Qinv, Matrix.of_apply]
            rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
          rw [hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one,
            mul_inv_cancel₀ hr_sub_ne]
        · simp only [hik, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [transientMatrix_apply, ↓reduceIte, zero_mul, zero_add]
          have hk_mem : k ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
          rw [← Finset.add_sum_erase _ _ hk_mem]
          have hfirst : (if i = k then (0 : ℝ) else ((n : ℝ) - 1)⁻¹) * Qinv k k =
              ((r : ℝ) - 1)⁻¹ - 1 := by
            simp only [hik, ↓reduceIte, Qinv, Matrix.of_apply]
            rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
          have hrest : ∑ x ∈ (Finset.univ.erase i).erase k,
              (if i = x then (0 : ℝ) else ((n : ℝ) - 1)⁻¹) * Qinv x k =
              (((r : ℝ) - 2) * ((r : ℝ) - 1)⁻¹) := by
            have hcongr : ∑ x ∈ (Finset.univ.erase i).erase k,
                (if i = x then (0 : ℝ) else ((n : ℝ) - 1)⁻¹) * Qinv x k =
                ∑ _x ∈ (Finset.univ.erase i).erase k, ((r : ℝ) - 1)⁻¹ := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              have hxk : x ≠ k := Finset.ne_of_mem_erase hx
              have hxi : x ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
              simp only [Ne.symm hxi, hxk, ↓reduceIte, Qinv, Matrix.of_apply]
              rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
            rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hk_mem,
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul]
            have hcast : ((r - 1 - 1 : ℕ) : ℝ) = (r : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega : 1 ≤ r - 1), Nat.cast_sub (by omega : 1 ≤ r)]
              norm_num
              ring
            rw [hcast]
          rw [hfirst, hrest]
          field_simp [hr_sub_ne]
          ring
      have hQ_symm : (transientMatrix M)ᵀ = transientMatrix M := by
        ext i j; simp [Matrix.transpose_apply, transientMatrix_apply, eq_comm]
      have hQinv_symm : Qinvᵀ = Qinv := by
        ext i j; simp [Matrix.transpose_apply, Qinv, eq_comm]
      have hmul_right : Qinv * transientMatrix M = 1 := by
        calc
          Qinv * transientMatrix M = Qinvᵀ * (transientMatrix M)ᵀ := by rw [hQ_symm, hQinv_symm]
          _ = (transientMatrix M * Qinv)ᵀ := (Matrix.transpose_mul _ _).symm
          _ = 1 := by rw [hmul_left, Matrix.transpose_one]
      exact ⟨⟨transientMatrix M, Qinv, hmul_left, hmul_right⟩, rfl⟩

/-- Invertibility of the fundamental matrix `I - Q` for all `2 ≤ |N|` and nonempty `M`
(including the case `|N \ M| = 1` where `Q = 0` is singular). -/
theorem fundamentalMatrix_isUnit (M : Finset N) (hN : 2 ≤ Fintype.card N) (hM : M.Nonempty) :
    IsUnit ((1 : Matrix {x : N // x ∉ M} {x : N // x ∉ M} ℝ) - transientMatrix M) := by
  set n := Fintype.card N
  set m := M.card
  set r := Fintype.card {x : N // x ∉ M}
  have hr_add : r + m = n := by
    have hcard : Fintype.card ({x : N // x ∈ M} ⊕ {x : N // x ∉ M}) = n :=
      Fintype.card_congr (markedPartitionEquiv M)
    rw [Fintype.card_sum, Fintype.card_coe] at hcard
    omega
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hN
    linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hN
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hM).ne'
  let c : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  let d : ℝ := (m : ℝ)⁻¹
  let F : Matrix {x : N // x ∉ M} {x : N // x ∉ M} ℝ :=
    Matrix.of fun i j ↦ c * ((if i = j then 1 else 0) + d)
  have hmul : ((1 : Matrix {x : N // x ∉ M} {x : N // x ∉ M} ℝ) - transientMatrix M) * F = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hIQ : ∀ a b : {x : N // x ∉ M},
        ((1 : Matrix {x : N // x ∉ M} {x : N // x ∉ M} ℝ) - transientMatrix M) a b =
          if a = b then 1 else -((n : ℝ) - 1)⁻¹ := by
      intro a b
      simp [Matrix.sub_apply, Matrix.one_apply, transientMatrix_apply]
      split_ifs <;> ring
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hfirst : ((1 - transientMatrix M) i i) * F i i = c * (1 + d) := by
        simp [hIQ, F]
      have hrest : ∑ x ∈ Finset.univ.erase i, (1 - transientMatrix M) i x * F x i =
          ((r : ℝ) - 1) * (-((n : ℝ) - 1)⁻¹ * (c * d)) := by
        have hcongr : ∑ x ∈ Finset.univ.erase i, (1 - transientMatrix M) i x * F x i =
            ∑ _x ∈ Finset.univ.erase i, (-((n : ℝ) - 1)⁻¹ * (c * d)) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxi : x ≠ i := Finset.ne_of_mem_erase hx
          simp [hIQ, F, hxi, Ne.symm hxi]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, nsmul_eq_mul]
        have hr1 : 1 ≤ r := Fintype.card_pos_iff.mpr ⟨i⟩
        rw [Nat.cast_sub hr1, Nat.cast_one]
      rw [hfirst, hrest]
      have hr_real : (r : ℝ) = (n : ℝ) - (m : ℝ) := by
        have : (r : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hr_add
        linarith
      rw [hr_real]
      dsimp only [c, d]
      field_simp [hn_ne, hn1_ne, hm_ne]
      ring
    · simp only [hik, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hk_mem : k ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
      rw [← Finset.add_sum_erase _ _ hk_mem]
      have hfirst : (1 - transientMatrix M) i i * F i k = c * d := by
        simp [hIQ, F, hik]
      have hsecond : (1 - transientMatrix M) i k * F k k =
          -((n : ℝ) - 1)⁻¹ * (c * (1 + d)) := by
        simp [hIQ, F, hik]
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase k, (1 - transientMatrix M) i x * F x k =
          ((r : ℝ) - 2) * (-((n : ℝ) - 1)⁻¹ * (c * d)) := by
        have hcongr : ∑ x ∈ (Finset.univ.erase i).erase k, (1 - transientMatrix M) i x * F x k =
            ∑ _x ∈ (Finset.univ.erase i).erase k, (-((n : ℝ) - 1)⁻¹ * (c * d)) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxk : x ≠ k := Finset.ne_of_mem_erase hx
          have hxi : x ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
          simp [hIQ, F, hxk, Ne.symm hxi]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hk_mem,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul]
        have hr2 : 2 ≤ r := by
          have : ({i, k} : Finset {x : N // x ∉ M}).card ≤ r := Finset.card_le_univ _
          rw [Finset.card_pair hik] at this
          exact this
        have hcast : ((r - 1 - 1 : ℕ) : ℝ) = (r : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r - 1), Nat.cast_sub (by omega : 1 ≤ r)]
          norm_num
          ring
        rw [hcast]
      rw [hfirst, hsecond, hrest]
      have hr_real : (r : ℝ) = (n : ℝ) - (m : ℝ) := by
        have : (r : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hr_add
        linarith
      rw [hr_real]
      dsimp only [c, d]
      field_simp [hn_ne, hn1_ne, hm_ne]
      ring
  have hIQ_symm : ((1 : Matrix {x : N // x ∉ M} {x : N // x ∉ M} ℝ) - transientMatrix M)ᵀ =
      1 - transientMatrix M := by
    ext i j; simp [Matrix.transpose_apply, Matrix.one_apply, transientMatrix_apply, eq_comm]
  have hF_symm : Fᵀ = F := by
    ext i j; simp [Matrix.transpose_apply, F, eq_comm]
  have hmul_right : F * (1 - transientMatrix M) = 1 := by
    calc
      F * (1 - transientMatrix M) = Fᵀ * (1 - transientMatrix M)ᵀ := by rw [hF_symm, hIQ_symm]
      _ = ((1 - transientMatrix M) * F)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [hmul, Matrix.transpose_one]
  exact ⟨⟨1 - transientMatrix M, F, hmul, hmul_right⟩, rfl⟩

/-! ### Lemma 7: Transient states `N \ M` and singleton recurrent classes `{x}` (`x ∈ M`) -/

section MarkovClassification

variable [MeasurableSpace N] [DiscreteMeasurableSpace N]

/-- Marked states are absorbing: from `x ∈ M`, the `t`-step transition law is `Measure.dirac x`. -/
theorem setWalkKernel_pow_marked (M : Finset N) (hN : 2 ≤ Fintype.card N)
    {x : N} (hx : x ∈ M) (t : ℕ) :
    (setWalkKernel M hN ^ t) x = Measure.dirac x := by
  have hrow : ∀ j : N, (setWalkMatrix M ^ t) x j = if x = j then 1 else 0 := by
    induction t with
    | zero => intro j; simp [Matrix.one_apply]
    | succ t ih =>
      intro j
      rw [pow_succ, Matrix.mul_apply]
      have : ∑ k : N, (setWalkMatrix M ^ t) x k * setWalkMatrix M k j =
          setWalkMatrix M x j := by
        simp [ih]
      rw [this, setWalkMatrix_apply]
      simp [hx]
  apply Measure.ext_iff_singleton.mpr
  intro j
  rw [setWalkKernel_pow_apply_singleton, hrow j,
    Measure.dirac_apply' _ (measurableSet_singleton j)]
  by_cases h : x = j
  · subst h; simp
  · simp [h, Set.indicator_of_notMem]

/-- **Lemma 7 (marked states)** (`paper.md`, line 134):
Every marked state `x ∈ M` is recurrent and forms a singleton communicating class `{x}`. -/
theorem lemma7_marked_recurrent_class (M : Finset N) (hN : 2 ≤ Fintype.card N)
    {x : N} (hx : x ∈ M) :
    (setWalkKernel M hN).IsRecurrent x ∧ (setWalkKernel M hN).communicatingClass x = {x} := by
  have hreach_only : ∀ y : N, (setWalkKernel M hN).Reaches x y → y = x := by
    intro y hy
    rw [Kernel.reaches_def] at hy
    rcases hy with ⟨t, ht⟩
    rw [setWalkKernel_pow_marked M hN hx t,
      Measure.dirac_apply' _ (measurableSet_singleton y)] at ht
    by_contra hne
    have : x ∉ ({y} : Set N) := by simpa [eq_comm] using hne
    simp [Set.indicator_of_notMem this] at ht
  refine ⟨?_, ?_⟩
  · rw [Kernel.isRecurrent_iff_tsum_eq_top]
    have hterm : ∀ t : ℕ, (setWalkKernel M hN ^ t) x {x} = 1 := fun t ↦ by
      rw [setWalkKernel_pow_marked M hN hx t, Measure.dirac_apply' _ (measurableSet_singleton x)]
      simp
    simp [hterm]
  · ext y
    rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def, Set.mem_singleton_iff]
    constructor
    · intro h
      exact hreach_only y h.1
    · rintro rfl
      exact ⟨Kernel.Reaches.refl _, Kernel.Reaches.refl _⟩

/-- **Lemma 7 (unmarked states)** (`paper.md`, line 134):
When `M` is nonempty and `2 ≤ |N|`, every unmarked state `x ∉ M` is transient. -/
theorem lemma7_unmarked_transient (M : Finset N) (hN : 2 ≤ Fintype.card N) (hM : M.Nonempty)
    {x : N} (hx : x ∉ M) :
    (setWalkKernel M hN).IsTransient x := by
  rcases hM with ⟨y, hy⟩
  have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
  have hreaches : (setWalkKernel M hN).Reaches x y := by
    apply Kernel.reaches_of_pos
    rw [setWalkKernel_apply_singleton, setWalkMatrix_apply]
    simp only [hx, hxy, ↓reduceIte]
    have hden : (0 : ℝ) < (Fintype.card N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
      linarith
    exact ENNReal.ofReal_pos.mpr (inv_pos.mpr hden)
  have hnot_back : ¬ (setWalkKernel M hN).Reaches y x := by
    intro hback
    rw [Kernel.reaches_def] at hback
    rcases hback with ⟨t, ht⟩
    rw [setWalkKernel_pow_marked M hN hy t,
      Measure.dirac_apply' _ (measurableSet_singleton x)] at ht
    have : y ∉ ({x} : Set N) := by simpa using hxy.symm
    simp [Set.indicator_of_notMem this] at ht
  rw [Kernel.isTransient_iff]
  intro hrec
  exact hnot_back (hrec.reaches_of_reaches hreaches)

/-- **Lemma 7 (transient set characterization)** (`paper.md`, line 134):
When `M` is nonempty and `2 ≤ |N|`, the set of transient states is precisely `N \ M`. -/
theorem lemma7_transient_set_eq (M : Finset N) (hN : 2 ≤ Fintype.card N) (hM : M.Nonempty) :
    {x : N | (setWalkKernel M hN).IsTransient x} = (M : Set N)ᶜ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe]
  constructor
  · intro htr hx
    have hrec := (lemma7_marked_recurrent_class M hN hx).1
    exact (Kernel.isTransient_iff.mp htr) hrec
  · exact lemma7_unmarked_transient M hN hM

/-! ### Theorem 1: Absorption probabilities `f_{ij}` and the linear system `f = Q f + p` -/

/-- Absorption probability `f_{ij}`: the probability, starting from `i`, to hit `j` in finitely many
transitions under the canonical Markov path law. -/
def absorptionProb (M : Finset N) (hN : 2 ≤ Fintype.card N) (i j : N) : ℝ :=
  (TauCeti.Probability.markovChainLaw (Measure.dirac i) (setWalkKernel M hN)).real
    {ω : ℕ → N | hittingAfter (fun k ω ↦ ω k) {j} 0 ω ≠ ⊤}

/-- Helper: evaluation of a finite sum of measures on a set. -/
private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ k ∈ s, μ k) A = ∑ k ∈ s, μ k A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Helper: first-step decomposition of the canonical path law started from `i`. -/
private lemma markovChainLaw_dirac_map_shift (M : Finset N) (hN : 2 ≤ Fintype.card N) (i : N) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac i) (setWalkKernel M hN)).map
      (TauCeti.Probability.shift N) =
      ∑ k : N, (setWalkKernel M hN i {k}) •
        TauCeti.Probability.markovChainLaw (Measure.dirac k) (setWalkKernel M hN) := by
  have hshift := Measure.markovChainLaw_map_shift_iterate
    (ν := Measure.dirac i) (κ := setWalkKernel M hN) 1
  simp only [Function.iterate_one, pow_one, Measure.dirac_bind (setWalkKernel M hN).measurable]
    at hshift
  rw [hshift, Measure.markovChainLaw_eq_comp]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.markovChainKernel _).aemeasurable,
    measure_finset_sum_apply]
  have hu : (⋃ k : N, ({k} : Set N)) = Set.univ := by ext x; simp
  calc
    ∫⁻ x, (setWalkKernel M hN).markovChainKernel x s ∂setWalkKernel M hN i
        = ∫⁻ x in ⋃ k : N, ({k} : Set N),
            (setWalkKernel M hN).markovChainKernel x s ∂setWalkKernel M hN i := by
          rw [hu, Measure.restrict_univ]
    _ = ∑' k : N, ∫⁻ x in ({k} : Set N),
            (setWalkKernel M hN).markovChainKernel x s ∂setWalkKernel M hN i :=
          lintegral_iUnion (fun _ ↦ measurableSet_singleton _)
            (fun a b hab ↦ by simp [hab]) _
    _ = ∑ k : N, setWalkKernel M hN i {k} *
            TauCeti.Probability.markovChainLaw (Measure.dirac k) (setWalkKernel M hN) s := by
          rw [tsum_fintype]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
            Kernel.markovChainKernel_apply, smul_eq_mul]
    _ = ∑ k : N, ((setWalkKernel M hN i {k}) •
            TauCeti.Probability.markovChainLaw (Measure.dirac k) (setWalkKernel M hN)) s := by
          simp

omit [Fintype N] [DecidableEq N] in
/-- Helper: measurability of the finite-hitting event
`{ω | hittingAfter (fun k ω ↦ ω k) s 0 ω ≠ ⊤}`. -/
private lemma measurableSet_hittingAfter_ne_top (s : Set N) :
    MeasurableSet {ω : ℕ → N | hittingAfter (fun k ω ↦ ω k) s 0 ω ≠ ⊤} := by
  have hm : Measurable (hittingAfter (fun k (ω : ℕ → N) ↦ ω k) s 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter
      (f := Filtration.piLE (X := fun _ : ℕ ↦ N)) (MeasurableSet.of_discrete)).measurable'
  exact (measurableSet_singleton ⊤).compl.preimage hm

/-- Helper: starting from an absorbing state `k ∈ M`, a.e. path remains at `k` forever. -/
private lemma ae_forall_eq_of_marked (M : Finset N) (hN : 2 ≤ Fintype.card N)
    {k : N} (hk : k ∈ M) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (Measure.dirac k) (setWalkKernel M hN),
      ∀ t : ℕ, ω t = k := by
  rw [ae_all_iff]
  intro t
  have heval : Measurable (fun ω : ℕ → N ↦ ω t) := measurable_pi_apply t
  apply (ae_map_iff heval.aemeasurable (p := fun y : N ↦ y = k)
    (measurableSet_singleton k)).mp
  rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _),
    setWalkKernel_pow_marked M hN hk t]
  simp

/-- From a marked state `k ∈ M`, `f_{kj} = 1` if `k = j` and `0` otherwise. -/
theorem absorptionProb_marked (M : Finset N) (hN : 2 ≤ Fintype.card N)
    {k : N} (hk : k ∈ M) (j : N) :
    absorptionProb M hN k j = if k = j then 1 else 0 := by
  unfold absorptionProb
  have hae := ae_forall_eq_of_marked M hN hk
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte]
    have hmeas : TauCeti.Probability.markovChainLaw (Measure.dirac k) (setWalkKernel M hN)
        {ω | hittingAfter (fun t ω ↦ ω t) {k} 0 ω ≠ ⊤} = 1 := by
      have hsub : ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (Measure.dirac k) (setWalkKernel M hN),
          ω ∈ {ω | hittingAfter (fun t ω ↦ ω t) {k} 0 ω ≠ ⊤} := by
        filter_upwards [hae] with ω hω
        have hle : hittingAfter (fun t ω ↦ ω t) {k} 0 ω ≤ (0 : ℕ) :=
          hittingAfter_le_of_mem le_rfl (hω 0)
        exact ne_top_of_le_ne_top (by simp) hle
      rw [← measure_univ (μ := TauCeti.Probability.markovChainLaw (Measure.dirac k)
        (setWalkKernel M hN))]
      exact measure_congr (by filter_upwards [hsub] with ω hω; simp [hω])
    rw [Measure.real, hmeas]; simp
  · simp only [hkj, ↓reduceIte]
    have hzero : TauCeti.Probability.markovChainLaw (Measure.dirac k) (setWalkKernel M hN)
        {ω | hittingAfter (fun t ω ↦ ω t) {j} 0 ω ≠ ⊤} = 0 := by
      rw [← measure_empty (μ := TauCeti.Probability.markovChainLaw (Measure.dirac k)
        (setWalkKernel M hN))]
      apply measure_congr
      filter_upwards [hae] with ω hω
      have htop : hittingAfter (fun t ω ↦ ω t) {j} 0 ω = ⊤ := by
        rw [hittingAfter_eq_top_iff]
        intro t _
        simp [hω t, hkj]
      simp [htop]
    rw [Measure.real, hzero]; simp

/-- First-step equation for `absorptionProb` from any unmarked state `i ∉ M` to `j ∈ M`. -/
theorem absorptionProb_first_step (M : Finset N) (hN : 2 ≤ Fintype.card N)
    {i j : N} (hi : i ∉ M) (hj : j ∈ M) :
    absorptionProb M hN i j =
      ∑ k : {x : N // x ∉ M},
        transientMatrix M ⟨i, hi⟩ k * absorptionProb M hN k.1 j + setWalkMatrix M i j := by
  have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
  have hshift_eq : TauCeti.Probability.markovChainLaw (Measure.dirac i) (setWalkKernel M hN)
      {ω : ℕ → N | hittingAfter (fun t ω ↦ ω t) {j} 0 ω ≠ ⊤} =
      ((TauCeti.Probability.markovChainLaw (Measure.dirac i) (setWalkKernel M hN)).map
        (TauCeti.Probability.shift N))
      {ω : ℕ → N | hittingAfter (fun t ω ↦ ω t) {j} 0 ω ≠ ⊤} := by
    rw [Measure.map_apply TauCeti.Probability.measurable_shift
      (measurableSet_hittingAfter_ne_top {j})]
    apply measure_congr
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (κ := setWalkKernel M hN) i] with ω hω0
    change (hittingAfter (fun t ω ↦ ω t) {j} 0 ω ≠ ⊤) ↔
      (hittingAfter (fun t ω ↦ ω t) {j} 0 (TauCeti.Probability.shift N ω) ≠ ⊤)
    simp only [ne_eq, hittingAfter_eq_top_iff, not_forall, not_not, Set.mem_singleton_iff,
      exists_prop, zero_le, true_and]
    constructor
    · rintro ⟨t, ht⟩
      cases t with
      | zero => exact absurd (hω0.symm.trans ht) hij
      | succ t => exact ⟨t, by simpa [TauCeti.Probability.shift] using ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t + 1, by simpa [TauCeti.Probability.shift] using ht⟩
  rw [absorptionProb, Measure.real, hshift_eq, markovChainLaw_dirac_map_shift M hN i,
    measure_finset_sum_apply,
    ENNReal.toReal_sum (fun k _ ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  have hsum : ∑ k : N, (((setWalkKernel M hN i {k}) •
      TauCeti.Probability.markovChainLaw (Measure.dirac k) (setWalkKernel M hN))
      {ω | hittingAfter (fun t ω ↦ ω t) {j} 0 ω ≠ ⊤}).toReal =
      ∑ k : N, setWalkMatrix M i k * absorptionProb M hN k j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, setWalkKernel_apply_singleton,
      ENNReal.toReal_ofReal (setWalkMatrix_nonneg M hN i k)]
    rfl
  rw [hsum]
  -- Split the sum over `k : N` into `k ∈ M` and `k ∉ M`.
  have hpart : ∑ k : N, setWalkMatrix M i k * absorptionProb M hN k j =
      (∑ k : {x : N // x ∈ M}, setWalkMatrix M i k.1 * absorptionProb M hN k.1 j) +
      (∑ k : {x : N // x ∉ M}, setWalkMatrix M i k.1 * absorptionProb M hN k.1 j) := by
    rw [← Equiv.sum_comp (markedPartitionEquiv M), Fintype.sum_sum_type]
    rfl
  rw [hpart, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hq : setWalkMatrix M i k.1 = transientMatrix M ⟨i, hi⟩ k := by
      simp [setWalkMatrix_apply, transientMatrix_apply, hi, Subtype.ext_iff]
    rw [hq]
  · have hM_sum : ∑ k : {x : N // x ∈ M}, setWalkMatrix M i k.1 * absorptionProb M hN k.1 j =
        ∑ k : {x : N // x ∈ M}, if k = ⟨j, hj⟩ then setWalkMatrix M i j else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [absorptionProb_marked M hN k.2 j]
      by_cases hkj : k = ⟨j, hj⟩
      · subst hkj; simp
      · have hne : k.1 ≠ j := fun h ↦ hkj (Subtype.ext h)
        simp [hkj, hne]
    rw [hM_sum]
    simp

/-- **Theorem 1** (`paper.md`, lines 135–159):
For every marked state `j ∈ M`, the vector `f_j = (f_{ij})_{i ∉ M}` of absorption probabilities
satisfies `f_j = Q f_j + p_j`, where `(p_j)_i = P_{ij}`. -/
theorem theorem1_absorption_prob_linear_system (M : Finset N) (hN : 2 ≤ Fintype.card N)
    {j : N} (hj : j ∈ M) :
    (fun i : {x : N // x ∉ M} ↦ absorptionProb M hN i.1 j) =
      transientMatrix M *ᵥ (fun i : {x : N // x ∉ M} ↦ absorptionProb M hN i.1 j) +
        (fun i : {x : N // x ∉ M} ↦ setWalkMatrix M i.1 j) := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  exact absorptionProb_first_step M hN i.2 hj

/-- Closed-form consequence of Theorem 1: for every unmarked state `i ∉ M` and marked state
`j ∈ M`, `f_{ij} = 1 / |M|`. -/
theorem absorptionProb_eq_inv_card (M : Finset N) (hN : 2 ≤ Fintype.card N)
    {i j : N} (hi : i ∉ M) (hj : j ∈ M) :
    absorptionProb M hN i j = (M.card : ℝ)⁻¹ := by
  have hM : M.Nonempty := ⟨j, hj⟩
  set f : {x : N // x ∉ M} → ℝ := fun x ↦ absorptionProb M hN x.1 j
  set c : {x : N // x ∉ M} → ℝ := fun _ ↦ (M.card : ℝ)⁻¹
  set p : {x : N // x ∉ M} → ℝ := fun x ↦ setWalkMatrix M x.1 j
  have hf_eq : (1 - transientMatrix M) *ᵥ f = p := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have hsys := theorem1_absorption_prob_linear_system M hN hj
    ext x
    have hx := congrFun hsys x
    simp only [Pi.sub_apply, Pi.add_apply] at hx ⊢
    linarith
  have hc_eq : (1 - transientMatrix M) *ᵥ c = p := by
    set n := Fintype.card N with hn_def
    set r := Fintype.card {x : N // x ∉ M}
    have hr_add : r + M.card = n := by
      have hcard : Fintype.card ({x : N // x ∈ M} ⊕ {x : N // x ∉ M}) = n :=
        Fintype.card_congr (markedPartitionEquiv M)
      rw [Fintype.card_sum, Fintype.card_coe] at hcard
      omega
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hN
      linarith
    have hm_ne : (M.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hM).ne'
    ext x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
    have hxne : x.1 ≠ j := fun h ↦ x.2 (h ▸ hj)
    have hpx : p x = ((n : ℝ) - 1)⁻¹ := by
      simp [p, setWalkMatrix_apply, x.2, hxne, hn_def]
    rw [hpx, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    simp only [transientMatrix_apply, ↓reduceIte, zero_mul, zero_add]
    have hrest : ∑ y ∈ Finset.univ.erase x,
        (if x = y then (0 : ℝ) else ((n : ℝ) - 1)⁻¹) * c y =
        ((r : ℝ) - 1) * (((n : ℝ) - 1)⁻¹ * (M.card : ℝ)⁻¹) := by
      have hcongr : ∑ y ∈ Finset.univ.erase x,
          (if x = y then (0 : ℝ) else ((n : ℝ) - 1)⁻¹) * c y =
          ∑ _y ∈ Finset.univ.erase x, ((n : ℝ) - 1)⁻¹ * (M.card : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        simp [hne, c]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, nsmul_eq_mul]
      have hr1 : 1 ≤ r := Fintype.card_pos_iff.mpr ⟨x⟩
      rw [Nat.cast_sub hr1, Nat.cast_one]
    rw [hrest]
    have hr_real : (r : ℝ) = (n : ℝ) - (M.card : ℝ) := by
      have : (r : ℝ) + (M.card : ℝ) = (n : ℝ) := by exact_mod_cast hr_add
      linarith
    rw [hr_real]
    dsimp only [c]
    field_simp [hn1_ne, hm_ne]
    ring
  have hunit := fundamentalMatrix_isUnit M hN hM
  rcases hunit with ⟨u, hu⟩
  have hfc : f = c := by
    have h1 : (1 - transientMatrix M) *ᵥ f = (1 - transientMatrix M) *ᵥ c := hf_eq.trans hc_eq.symm
    have h2 := congrArg (u⁻¹.val *ᵥ ·) h1
    simp only [Matrix.mulVec_mulVec] at h2
    have hinv : u⁻¹.val * (1 - transientMatrix M) = 1 := by
      rw [← hu]; exact u.inv_mul
    rw [hinv, Matrix.one_mulVec, Matrix.one_mulVec] at h2
    exact h2
  exact congrFun hfc ⟨i, hi⟩

/-! ### Theorem 2: Expected absorption time `n_i = E[N_i]` and `(I - Q) n = 1` -/

/-- Stopping time `N_i` of absorption into the marked set `M` (`paper.md`, line 161). -/
def absorptionTime (M : Finset N) (ω : ℕ → N) : WithTop ℕ :=
  hittingAfter (fun k (ω : ℕ → N) ↦ ω k) (M : Set N) 0 ω

/-- Expected number of transitions `n_i = E[N_i]` until absorption into `M`, starting from `i`. -/
def expectedAbsorptionTime (M : Finset N) (hN : 2 ≤ Fintype.card N) (i : N) : ℝ :=
  (∫⁻ ω, ENat.toENNReal (absorptionTime M ω)
    ∂TauCeti.Probability.markovChainLaw (Measure.dirac i) (setWalkKernel M hN)).toReal

/-- Helper: tail probability `P_i(N_i > t) = ((n - 1 - m) / (n - 1))^t` for `i ∉ M`. -/
private lemma absorptionTime_tail_prob (M : Finset N) (hN : 2 ≤ Fintype.card N) :
    ∀ (t : ℕ) (i : N), i ∉ M →
      TauCeti.Probability.markovChainLaw (Measure.dirac i) (setWalkKernel M hN)
        {ω : ℕ → N | (t : WithTop ℕ) < absorptionTime M ω} =
        ENNReal.ofReal ((((Fintype.card N : ℝ) - 1 - M.card) /
          ((Fintype.card N : ℝ) - 1)) ^ t) := by
  intro t
  induction t with
  | zero =>
    intro i hi
    simp only [Nat.cast_zero, pow_zero, ENNReal.ofReal_one]
    have hsub : ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (Measure.dirac i) (setWalkKernel M hN),
        (0 : WithTop ℕ) < absorptionTime M ω := by
      filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
        (κ := setWalkKernel M hN) i] with ω hω0
      by_contra hle
      push Not at hle
      have h0 : hittingAfter (fun k (ω : ℕ → N) ↦ ω k) (M : Set N) 0 ω ≤ WithTop.some 0 := hle
      rw [hittingAfter_le_iff] at h0
      rcases h0 with ⟨j, ⟨_, hj1⟩, hmem⟩
      have hj : j = 0 := Nat.le_zero.mp hj1
      rw [hj, hω0] at hmem
      exact hi hmem
    rw [← measure_univ (μ := TauCeti.Probability.markovChainLaw (Measure.dirac i)
      (setWalkKernel M hN))]
    exact measure_congr (by filter_upwards [hsub] with ω hω; simp [hω])
  | succ t ih =>
    intro i hi
    have hms : MeasurableSet {ω : ℕ → N | (t : WithTop ℕ) < absorptionTime M ω} := by
      have hm : Measurable (absorptionTime M) :=
        (Filtration.adapted_piLE.isStoppingTime_hittingAfter
          (f := Filtration.piLE (X := fun _ : ℕ ↦ N))
          (MeasurableSet.of_discrete)).measurable'
      exact measurableSet_Ioi.preimage hm
    have hshift_eq : TauCeti.Probability.markovChainLaw (Measure.dirac i) (setWalkKernel M hN)
        {ω : ℕ → N | ((t + 1 : ℕ) : WithTop ℕ) < absorptionTime M ω} =
        ((TauCeti.Probability.markovChainLaw (Measure.dirac i) (setWalkKernel M hN)).map
          (TauCeti.Probability.shift N))
        {ω : ℕ → N | (t : WithTop ℕ) < absorptionTime M ω} := by
      rw [Measure.map_apply TauCeti.Probability.measurable_shift hms]
      apply measure_congr
      filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
        (κ := setWalkKernel M hN) i] with ω hω0
      change (((t + 1 : ℕ) : WithTop ℕ) < absorptionTime M ω) ↔
        ((t : WithTop ℕ) < absorptionTime M (TauCeti.Probability.shift N ω))
      have hchar : ∀ (m : ℕ) (η : ℕ → N),
          ((m : ℕ) : WithTop ℕ) < absorptionTime M η ↔ ∀ j ≤ m, η j ∉ M := by
        intro m η
        change (WithTop.some m < hittingAfter (fun k (ω : ℕ → N) ↦ ω k) (M : Set N) 0 η) ↔ _
        rw [← not_le, hittingAfter_le_iff]
        simp only [Set.mem_Icc, zero_le, true_and, Finset.mem_coe, not_exists, not_and]
      rw [hchar (t + 1) ω, hchar t (TauCeti.Probability.shift N ω)]
      constructor
      · intro h j hj
        simpa [TauCeti.Probability.shift] using h (j + 1) (Nat.succ_le_succ hj)
      · intro h j hj
        cases j with
        | zero => rwa [hω0]
        | succ j => simpa [TauCeti.Probability.shift] using h j (Nat.le_of_succ_le_succ hj)
    rw [hshift_eq, markovChainLaw_dirac_map_shift M hN i, measure_finset_sum_apply]
    have hzero_marked : ∀ k : N, k ∈ M →
        TauCeti.Probability.markovChainLaw (Measure.dirac k) (setWalkKernel M hN)
          {ω : ℕ → N | (t : WithTop ℕ) < absorptionTime M ω} = 0 := by
      intro k hk
      rw [← measure_empty (μ := TauCeti.Probability.markovChainLaw (Measure.dirac k)
        (setWalkKernel M hN))]
      apply measure_congr
      filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
        (κ := setWalkKernel M hN) k] with ω hω0
      have h0 : absorptionTime M ω ≤ (0 : WithTop ℕ) :=
        hittingAfter_le_of_mem le_rfl (hω0.symm ▸ hk)
      have hnot : ¬ ((t : WithTop ℕ) < absorptionTime M ω) :=
        not_lt_of_ge (h0.trans bot_le)
      simp [hnot]
    set q : ℝ := ((Fintype.card N : ℝ) - 1 - M.card) / ((Fintype.card N : ℝ) - 1)
    have hq_nonneg : 0 ≤ q := by
      have hden : (0 : ℝ) < (Fintype.card N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
        linarith
      have hcard_lt : M.card < Fintype.card N := by
        have : M.card ≤ (Finset.univ.erase i).card :=
          Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ M, hi⟩)
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at this
        omega
      have hnum : (0 : ℝ) ≤ (Fintype.card N : ℝ) - 1 - M.card := by
        have : (M.card : ℝ) + 1 ≤ Fintype.card N := by exact_mod_cast hcard_lt
        linarith
      exact div_nonneg hnum hden.le
    have hterm : ∀ k : N,
        ((setWalkKernel M hN i {k}) •
          TauCeti.Probability.markovChainLaw (Measure.dirac k) (setWalkKernel M hN))
          {ω : ℕ → N | (t : WithTop ℕ) < absorptionTime M ω} =
          if k ∈ M ∨ k = i then 0
          else ENNReal.ofReal (((Fintype.card N : ℝ) - 1)⁻¹ * q ^ t) := by
      intro k
      rw [smul_apply, smul_eq_mul, setWalkKernel_apply_singleton, setWalkMatrix_apply]
      simp only [hi, ↓reduceIte]
      by_cases hkM : k ∈ M
      · simp [hkM, hzero_marked k hkM]
      · by_cases hki : k = i
        · subst hki; simp [hkM]
        · have hik : i ≠ k := Ne.symm hki
          simp only [hkM, hki, or_self, ↓reduceIte, hik]
          rw [ih k hkM, ← ENNReal.ofReal_mul (inv_nonneg.mpr (by
            have : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
            linarith))]
    simp_rw [hterm]
    have hsum_ite : ∑ k : N, (if k ∈ M ∨ k = i then (0 : ℝ≥0∞)
        else ENNReal.ofReal (((Fintype.card N : ℝ) - 1)⁻¹ * q ^ t)) =
        ∑ _k ∈ (Finset.univ \ M).erase i,
          ENNReal.ofReal (((Fintype.card N : ℝ) - 1)⁻¹ * q ^ t) := by
      have hflip : ∑ k : N, (if k ∈ M ∨ k = i then (0 : ℝ≥0∞)
          else ENNReal.ofReal (((Fintype.card N : ℝ) - 1)⁻¹ * q ^ t)) =
          ∑ k : N, (if ¬(k ∈ M ∨ k = i) then
            ENNReal.ofReal (((Fintype.card N : ℝ) - 1)⁻¹ * q ^ t) else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases h : k ∈ M ∨ k = i <;> simp [h]
      rw [hflip, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext k
      simp [not_or, and_comm]
    rw [hsum_ite, Finset.sum_const, nsmul_eq_mul]
    have hcard_unmarked : ((Finset.univ \ M).erase i).card = Fintype.card N - 1 - M.card := by
      have hi_mem : i ∈ Finset.univ \ M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      rw [Finset.card_erase_of_mem hi_mem, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    have hle_nm : M.card ≤ Fintype.card N - 1 := by
      have : M.card ≤ (Finset.univ.erase i).card :=
        Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ M, hi⟩)
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at this
      exact this
    rw [hcard_unmarked, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_sub hle_nm,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card N), Nat.cast_one]
    congr 1
    rw [pow_succ']
    dsimp only [q]
    ring

/-- Closed-form expected absorption time: for `i ∉ M` and nonempty `M`,
`E[N_i] = (|N| - 1) / |M|`. -/
theorem expectedAbsorptionTime_eq (M : Finset N) (hN : 2 ≤ Fintype.card N) (hM : M.Nonempty)
    {i : N} (hi : i ∉ M) :
    expectedAbsorptionTime M hN i = ((Fintype.card N : ℝ) - 1) / (M.card : ℝ) := by
  unfold expectedAbsorptionTime
  set μ := TauCeti.Probability.markovChainLaw (Measure.dirac i) (setWalkKernel M hN)
  -- Express `ENat.toENNReal (absorptionTime M ω)` as a tail sum of indicators.
  have hpoint : ∀ ω : ℕ → N, ENat.toENNReal (absorptionTime M ω) =
      ∑' t : ℕ, ({ω : ℕ → N | (t : WithTop ℕ) < absorptionTime M ω}).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    intro ω
    cases h : absorptionTime M ω with
    | top =>
      have hall : ∀ t : ℕ, ({ω : ℕ → N | (t : WithTop ℕ) < absorptionTime M ω}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 := fun t ↦ by
        rw [Set.indicator_of_mem]; simp [h]
      simp_rw [hall]
      rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
      rfl
    | coe k =>
      have hfin : ∑' t : ℕ, ({ω : ℕ → N | (t : WithTop ℕ) < absorptionTime M ω}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω =
          ∑ t ∈ Finset.range k, (1 : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := Finset.range k)]
        · refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Set.indicator_of_mem]
          simp [h, Finset.mem_range.mp ht]
        · intro t ht
          rw [Set.indicator_of_notMem]
          simp only [Set.mem_ofPred_eq, h, not_lt]
          exact Nat.cast_le.mpr (Nat.le_of_not_lt (by simpa [Finset.mem_range] using ht))
      rw [hfin]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rfl
  have hmeas_ind : ∀ t : ℕ, Measurable (({ω : ℕ → N |
      (t : WithTop ℕ) < absorptionTime M ω}).indicator (fun _ ↦ (1 : ℝ≥0∞))) := by
    intro t
    have hm : Measurable (absorptionTime M) :=
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter
        (f := Filtration.piLE (X := fun _ : ℕ ↦ N))
        (MeasurableSet.of_discrete)).measurable'
    exact measurable_const.indicator (measurableSet_Ioi.preimage hm)
  have hlint : ∫⁻ ω, ENat.toENNReal (absorptionTime M ω) ∂μ =
      ∑' t : ℕ, μ {ω : ℕ → N | (t : WithTop ℕ) < absorptionTime M ω} := by
    simp_rw [hpoint]
    rw [lintegral_tsum (fun t ↦ (hmeas_ind t).aemeasurable)]
    refine tsum_congr fun t ↦ ?_
    have hms : MeasurableSet {ω : ℕ → N | (t : WithTop ℕ) < absorptionTime M ω} := by
      have hm : Measurable (absorptionTime M) :=
        (Filtration.adapted_piLE.isStoppingTime_hittingAfter
          (f := Filtration.piLE (X := fun _ : ℕ ↦ N))
          (MeasurableSet.of_discrete)).measurable'
      exact measurableSet_Ioi.preimage hm
    rw [lintegral_indicator_const hms, one_mul]
  rw [hlint]
  set q : ℝ := ((Fintype.card N : ℝ) - 1 - M.card) / ((Fintype.card N : ℝ) - 1)
  have hden : (0 : ℝ) < (Fintype.card N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
    linarith
  have hm_pos : (0 : ℝ) < M.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hM)
  have hcard_lt : M.card < Fintype.card N := by
    have : M.card ≤ (Finset.univ.erase i).card :=
      Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ M, hi⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at this
    omega
  have hq_nonneg : 0 ≤ q := by
    have hnum : (0 : ℝ) ≤ (Fintype.card N : ℝ) - 1 - M.card := by
      have : (M.card : ℝ) + 1 ≤ Fintype.card N := by exact_mod_cast hcard_lt
      linarith
    exact div_nonneg hnum hden.le
  have hq_lt_one : q < 1 := by
    rw [div_lt_one hden]
    linarith
  have hsum_enn : ∑' t : ℕ, μ {ω : ℕ → N | (t : WithTop ℕ) < absorptionTime M ω} =
      ENNReal.ofReal ((1 - q)⁻¹) := by
    have hterm : ∀ t : ℕ, μ {ω : ℕ → N | (t : WithTop ℕ) < absorptionTime M ω} =
        ENNReal.ofReal (q ^ t) := fun t ↦ absorptionTime_tail_prob M hN t i hi
    simp_rw [hterm]
    have hgeom : HasSum (fun t : ℕ ↦ q ^ t) (1 - q)⁻¹ :=
      hasSum_geometric_of_lt_one hq_nonneg hq_lt_one
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ pow_nonneg hq_nonneg t) hgeom.summable,
      hgeom.tsum_eq]
  rw [hsum_enn, ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr hq_lt_one.le))]
  dsimp only [q]
  field_simp [hden.ne', hm_pos.ne']
  ring

/-- **Theorem 2** (`paper.md`, lines 160–162):
When `M` is nonempty and `2 ≤ |N|`, the vector `n = (E[N_i])_{i ∉ M}` of expected absorption times
satisfies `(I - Q) n = 1`. -/
theorem theorem2_expected_absorption_time_system (M : Finset N) (hN : 2 ≤ Fintype.card N)
    (hM : M.Nonempty) :
    ((1 : Matrix {x : N // x ∉ M} {x : N // x ∉ M} ℝ) - transientMatrix M) *ᵥ
      (fun i : {x : N // x ∉ M} ↦ expectedAbsorptionTime M hN i.1) = fun _ ↦ 1 := by
  set n := Fintype.card N
  set r := Fintype.card {x : N // x ∉ M}
  have hr_add : r + M.card = n := by
    have hcard : Fintype.card ({x : N // x ∈ M} ⊕ {x : N // x ∉ M}) = n :=
      Fintype.card_congr (markedPartitionEquiv M)
    rw [Fintype.card_sum, Fintype.card_coe] at hcard
    omega
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hN
    linarith
  have hm_ne : (M.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hM).ne'
  ext x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
  have hval : ∀ y : {x : N // x ∉ M},
      expectedAbsorptionTime M hN y.1 = ((n : ℝ) - 1) / (M.card : ℝ) := fun y ↦
    expectedAbsorptionTime_eq M hN hM y.2
  simp_rw [hval]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  simp only [transientMatrix_apply, ↓reduceIte, zero_mul, zero_add]
  have hrest : ∑ y ∈ Finset.univ.erase x,
      (if x = y then (0 : ℝ) else ((n : ℝ) - 1)⁻¹) * (((n : ℝ) - 1) / (M.card : ℝ)) =
      ((r : ℝ) - 1) / (M.card : ℝ) := by
    have hcongr : ∑ y ∈ Finset.univ.erase x,
        (if x = y then (0 : ℝ) else ((n : ℝ) - 1)⁻¹) * (((n : ℝ) - 1) / (M.card : ℝ)) =
        ∑ _y ∈ Finset.univ.erase x, (M.card : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      simp only [hne, ↓reduceIte]
      field_simp [hn1_ne, hm_ne]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
    have hr1 : 1 ≤ r := Fintype.card_pos_iff.mpr ⟨x⟩
    rw [Nat.cast_sub hr1, Nat.cast_one]
  rw [hrest]
  have hr_real : (r : ℝ) = (n : ℝ) - (M.card : ℝ) := by
    have : (r : ℝ) + (M.card : ℝ) = (n : ℝ) := by exact_mod_cast hr_add
    linarith
  rw [hr_real]
  field_simp [hm_ne]
  ring

end MarkovClassification

/-! ### Theorem 3: Stationary distribution & convergence when `|M| = 1` -/

/-- Exact `t`-step absorption probability into a unique marked state `x₀` from any unmarked state
`i ≠ x₀`: `(P^t)_{i, x₀} = 1 - ((n - 2) / (n - 1))^t`. -/
theorem setWalkMatrix_pow_singleton_marked (x₀ : N) (hN : 2 ≤ Fintype.card N) (t : ℕ) :
    (∀ j : N, (setWalkMatrix ({x₀} : Finset N) ^ t) x₀ j = if j = x₀ then 1 else 0) ∧
    (∀ i : N, i ≠ x₀ →
      (setWalkMatrix ({x₀} : Finset N) ^ t) i x₀ =
        1 - (((Fintype.card N : ℝ) - 2) / ((Fintype.card N : ℝ) - 1)) ^ t) ∧
    (∀ i j : N, i ≠ x₀ → j ≠ x₀ →
      0 ≤ (setWalkMatrix ({x₀} : Finset N) ^ t) i j ∧
      ∑ k ∈ Finset.univ.erase x₀, (setWalkMatrix ({x₀} : Finset N) ^ t) i k =
        (((Fintype.card N : ℝ) - 2) / ((Fintype.card N : ℝ) - 1)) ^ t) := by
  set M : Finset N := {x₀}
  set n := Fintype.card N with hn_def
  set q : ℝ := ((n : ℝ) - 2) / ((n : ℝ) - 1)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hN
    linarith
  have hrow1 : ∀ (k : ℕ) (i : N), ∑ j : N, (setWalkMatrix M ^ k) i j = 1 := by
    intro k
    induction k with
    | zero => intro i; simp [Matrix.one_apply]
    | succ k ih =>
      intro i
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hinner : ∀ x : N, ∑ y : N, (setWalkMatrix M ^ k) i x * setWalkMatrix M x y =
          (setWalkMatrix M ^ k) i x := fun x ↦ by
        rw [← Finset.mul_sum, setWalkMatrix_row_sum M hN x, mul_one]
      simp_rw [hinner]
      exact ih i
  have hmarked : ∀ (k : ℕ) (j : N), (setWalkMatrix M ^ k) x₀ j = if j = x₀ then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro j
      simp [Matrix.one_apply, eq_comm]
    | succ k ih =>
      intro j
      rw [pow_succ, Matrix.mul_apply]
      have : ∑ y : N, (setWalkMatrix M ^ k) x₀ y * setWalkMatrix M y j =
          setWalkMatrix M x₀ j := by
        simp [ih]
      rw [this, setWalkMatrix_apply]
      simp [M, eq_comm]
  have hunmarked_sum : ∀ (k : ℕ) (i : N), i ≠ x₀ →
      ∑ j ∈ Finset.univ.erase x₀, (setWalkMatrix M ^ k) i j = q ^ k := by
    intro k
    induction k with
    | zero =>
      intro i hi
      simp only [pow_zero, Matrix.one_apply]
      rw [Finset.sum_ite_eq (Finset.univ.erase x₀) i]
      simp [hi]
    | succ k ih =>
      intro i hi
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hterm : ∀ y : N,
          ∑ j ∈ Finset.univ.erase x₀, (setWalkMatrix M ^ k) i y * setWalkMatrix M y j =
            if y = x₀ then 0 else (setWalkMatrix M ^ k) i y * q := by
        intro y
        rw [← Finset.mul_sum]
        by_cases hy : y = x₀
        · subst hy
          have h0 : ∑ j ∈ Finset.univ.erase y, setWalkMatrix M y j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hne : j ≠ y := Finset.ne_of_mem_erase hj
            simp [setWalkMatrix_apply, M, hne.symm]
          simp [h0]
        · simp only [hy, ↓reduceIte]
          congr 1
          have hy_mem : y ∈ Finset.univ.erase x₀ :=
            Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
          rw [← Finset.add_sum_erase _ _ hy_mem]
          have hdiag : setWalkMatrix M y y = 0 := by simp [setWalkMatrix_apply, M, hy]
          rw [hdiag, zero_add]
          have hrest : ∑ j ∈ (Finset.univ.erase x₀).erase y, setWalkMatrix M y j =
              ∑ _j ∈ (Finset.univ.erase x₀).erase y, ((n : ℝ) - 1)⁻¹ := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjy : j ≠ y := Finset.ne_of_mem_erase hj
            simp [setWalkMatrix_apply, M, hy, hjy.symm, hn_def]
          rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hy_mem,
            Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, nsmul_eq_mul]
          have hcast : ((n - 1 - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
            norm_num
            ring
          rw [hcast, ← div_eq_mul_inv]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
      simp only [↓reduceIte, zero_add]
      have hcongr : ∑ y ∈ Finset.univ.erase x₀,
          (if y = x₀ then (0 : ℝ) else (setWalkMatrix M ^ k) i y * q) =
          (∑ y ∈ Finset.univ.erase x₀, (setWalkMatrix M ^ k) i y) * q := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        simp [Finset.ne_of_mem_erase hy]
      rw [hcongr, ih i hi, ← pow_succ]
  refine ⟨hmarked t, ?_, ?_⟩
  · intro i hi
    have htot := hrow1 t i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hunmarked_sum t i hi] at htot
    linarith
  · intro i j hi _
    exact ⟨setWalkMatrix_pow_nonneg M hN t i j, hunmarked_sum t i hi⟩

/-- **Theorem 3 (counterexample to literal right-eigenvector system)** (`paper.md`, line 164):
When `M = {x₀}` and `2 ≤ |N|`, the right-eigenvector system `P π = π`, `∑ π_j = 1` admits a unique
solution (namely uniform `π_j = 1 / |N|`), which does **not** equal
`lim_{t → ∞} (P^t)_{i, x₀} = 1`. -/
theorem theorem3_right_eigenvector_counterexample (x₀ : N) (hN : 2 ≤ Fintype.card N) :
    (∃! π : N → ℝ, setWalkMatrix ({x₀} : Finset N) *ᵥ π = π ∧ ∑ j : N, π j = 1) ∧
    ∀ π : N → ℝ, setWalkMatrix ({x₀} : Finset N) *ᵥ π = π → ∑ j : N, π j = 1 →
      ∀ i : N, ¬ Tendsto (fun t : ℕ ↦ (setWalkMatrix ({x₀} : Finset N) ^ t) i x₀)
        atTop (𝓝 (π x₀)) := by
  set M : Finset N := {x₀}
  set n := Fintype.card N with hn_def
  have hn_pos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hN
    linarith
  have hM : M.Nonempty := ⟨x₀, Finset.mem_singleton_self x₀⟩
  have hunif : setWalkMatrix M *ᵥ (fun _ : N ↦ (n : ℝ)⁻¹) = (fun _ : N ↦ (n : ℝ)⁻¹) ∧
      ∑ _j : N, (n : ℝ)⁻¹ = 1 := by
    refine ⟨?_, ?_⟩
    · ext i
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_mul, setWalkMatrix_row_sum M hN i, one_mul]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn_def, mul_inv_cancel₀ hn_pos.ne']
  have huniq : ∀ π : N → ℝ, setWalkMatrix M *ᵥ π = π → ∑ j : N, π j = 1 →
      π = fun _ ↦ (n : ℝ)⁻¹ := by
    intro π hP hsum
    -- On `N \ M`, `(I - Q) (π|_{N\M} - π(x₀) · 1) = 0`, so `π` is constant.
    set diff : {x : N // x ∉ M} → ℝ := fun x ↦ π x.1 - π x₀
    have hdiff_zero : (1 - transientMatrix M) *ᵥ diff = 0 := by
      ext x
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct,
        Pi.zero_apply]
      have hPx := congrFun hP x.1
      rw [Matrix.mulVec, dotProduct] at hPx
      have hpart : ∑ j : N, setWalkMatrix M x.1 j * π j =
          setWalkMatrix M x.1 x₀ * π x₀ +
            ∑ y : {z : N // z ∉ M}, transientMatrix M x y * π y.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
        congr 1
        refine Finset.sum_bij (fun y hy ↦ (⟨y, by
            simpa [M] using Finset.ne_of_mem_erase hy⟩ : {z : N // z ∉ M}))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro a _ b _ hab
          exact congrArg Subtype.val hab
        · intro y _
          refine ⟨y.1, Finset.mem_erase.mpr ⟨by simpa [M] using y.2, Finset.mem_univ _⟩, rfl⟩
        · intro y hy
          have hne : y ≠ x₀ := Finset.ne_of_mem_erase hy
          simp [setWalkMatrix_apply, transientMatrix_apply, x.2, Subtype.ext_iff]
      have hrow_x : setWalkMatrix M x.1 x₀ + ∑ y : {z : N // z ∉ M}, transientMatrix M x y = 1 := by
        have hr := setWalkMatrix_row_sum M hN x.1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)] at hr
        rw [← hr]
        congr 1
        symm
        refine Finset.sum_bij (fun y hy ↦ (⟨y, by
            simpa [M] using Finset.ne_of_mem_erase hy⟩ : {z : N // z ∉ M}))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro y _
          refine ⟨y.1, Finset.mem_erase.mpr ⟨by simpa [M] using y.2, Finset.mem_univ _⟩, rfl⟩
        · intro y _
          simp [setWalkMatrix_apply, transientMatrix_apply, x.2, Subtype.ext_iff]
      have hsub : ∑ y : {z : N // z ∉ M}, transientMatrix M x y * (π y.1 - π x₀) =
          (∑ y : {z : N // z ∉ M}, transientMatrix M x y * π y.1) -
            (∑ y : {z : N // z ∉ M}, transientMatrix M x y) * π x₀ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      dsimp only [diff]
      rw [hsub]
      rw [hpart] at hPx
      linear_combination -hPx + π x₀ * hrow_x
    rcases fundamentalMatrix_isUnit M hN hM with ⟨u, hu⟩
    have hdiff0 : diff = 0 := by
      have h1 := congrArg (u⁻¹.val *ᵥ ·) hdiff_zero
      rw [Matrix.mulVec_mulVec, ← hu, u.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    have hconst : ∀ j : N, π j = π x₀ := by
      intro j
      by_cases hj : j = x₀
      · subst hj; rfl
      · have hjM : j ∉ M := by simpa [M] using hj
        have h0 := congrFun hdiff0 ⟨j, hjM⟩
        dsimp only [diff, Pi.zero_apply] at h0
        linarith
    have hval : π x₀ = (n : ℝ)⁻¹ := by
      have hs : ∑ _j : N, π x₀ = 1 := by
        simpa [hconst] using hsum
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      exact eq_inv_of_mul_eq_one_right hs
    ext j
    rw [hconst j, hval]
  refine ⟨⟨fun _ ↦ (n : ℝ)⁻¹, hunif, fun π h ↦ huniq π h.1 h.2⟩, ?_⟩
  intro π hP hsum i htend
  have hpi : π = fun _ ↦ (n : ℝ)⁻¹ := huniq π hP hsum
  rw [hpi] at htend
  have hlim1 : Tendsto (fun t : ℕ ↦ (setWalkMatrix M ^ t) i x₀) atTop (𝓝 1) := by
    by_cases hi : i = x₀
    · subst hi
      have h1 : ∀ t : ℕ, (setWalkMatrix M ^ t) i i = 1 := fun t ↦ by
        simpa using (setWalkMatrix_pow_singleton_marked i hN t).1 i
      simp_rw [h1]
      exact tendsto_const_nhds
    · have hform : ∀ t : ℕ, (setWalkMatrix M ^ t) i x₀ =
          1 - (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ t := fun t ↦
        (setWalkMatrix_pow_singleton_marked x₀ hN t).2.1 i hi
      simp_rw [hform]
      have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hN
      have hq0 : (0 : ℝ) ≤ ((n : ℝ) - 2) / ((n : ℝ) - 1) :=
        div_nonneg (by linarith) (by linarith)
      have hq1 : ((n : ℝ) - 2) / ((n : ℝ) - 1) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  have heq : (1 : ℝ) = (n : ℝ)⁻¹ := tendsto_nhds_unique hlim1 htend
  have hgt : (1 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hN
    linarith
  have hinv_lt : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  linarith

/-- **Theorem 3 (repaired stationary distribution & convergence)** (`paper.md`, lines 163–164):
When `|M| = 1` and `2 ≤ |N|`, the stationary-distribution system `πᵀ P = πᵀ`, `∑ π_j = 1` admits a
unique solution `π` (concentrated on the unique marked element), and for all `i, j ∈ N`,
`lim_{t → ∞} (P^t)_{ij} = π_j`. -/
theorem theorem3_unique_stationary_and_convergence (M : Finset N) (hN : 2 ≤ Fintype.card N)
    (hM1 : M.card = 1) :
    (∃! π : N → ℝ, π ᵥ* setWalkMatrix M = π ∧ ∑ j : N, π j = 1) ∧
    ∀ π : N → ℝ, π ᵥ* setWalkMatrix M = π → ∑ j : N, π j = 1 →
      ∀ i j : N, Tendsto (fun t : ℕ ↦ (setWalkMatrix M ^ t) i j) atTop (𝓝 (π j)) := by
  rcases Finset.card_eq_one.mp hM1 with ⟨x₀, rfl⟩
  set M : Finset N := {x₀}
  set n := Fintype.card N
  have hM : M.Nonempty := ⟨x₀, Finset.mem_singleton_self x₀⟩
  let π₀ : N → ℝ := Pi.single x₀ 1
  have hπ₀_stat : π₀ ᵥ* setWalkMatrix M = π₀ := by
    ext j
    rw [Matrix.vecMul, dotProduct]
    have hsingle : ∑ k : N, π₀ k * setWalkMatrix M k j = setWalkMatrix M x₀ j := by
      simp [π₀, Pi.single_apply]
    rw [hsingle, setWalkMatrix_apply]
    by_cases h : x₀ = j
    · subst h; simp [M, π₀]
    · simp [M, π₀, h, Ne.symm h]
  have hπ₀_sum : ∑ j : N, π₀ j = 1 := by simp [π₀]
  have huniq : ∀ π : N → ℝ, π ᵥ* setWalkMatrix M = π → ∑ j : N, π j = 1 → π = π₀ := by
    intro π hstat hsum
    -- On `N \ M`, `π|_{N \ M} ᵥ* (I - Q) = 0`, so `π|_{N \ M} = 0`.
    set πT : {x : N // x ∉ M} → ℝ := fun x ↦ π x.1
    have hT_zero : πT ᵥ* (1 - transientMatrix M) = 0 := by
      ext y
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply, Matrix.vecMul, dotProduct,
        Pi.zero_apply]
      have hy := congrFun hstat y.1
      rw [Matrix.vecMul, dotProduct] at hy
      have hyne : y.1 ≠ x₀ := by simpa [M] using y.2
      have hpart : ∑ k : N, π k * setWalkMatrix M k y.1 =
          ∑ x : {z : N // z ∉ M}, π x.1 * transientMatrix M x y := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
        have hfirst : π x₀ * setWalkMatrix M x₀ y.1 = 0 := by
          simp [setWalkMatrix_apply, M, hyne.symm]
        rw [hfirst, zero_add]
        refine Finset.sum_bij (fun k hk ↦ (⟨k, by
            simpa [M] using Finset.ne_of_mem_erase hk⟩ : {z : N // z ∉ M}))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro x _
          refine ⟨x.1, Finset.mem_erase.mpr ⟨by simpa [M] using x.2, Finset.mem_univ _⟩, rfl⟩
        · intro k hk
          have hkM : k ∉ M := by simpa [M] using Finset.ne_of_mem_erase hk
          simp [setWalkMatrix_apply, transientMatrix_apply, hkM, Subtype.ext_iff]
      rw [hpart] at hy
      dsimp only [πT]
      linarith
    rcases fundamentalMatrix_isUnit M hN hM with ⟨u, hu⟩
    have hπT0 : πT = 0 := by
      have h1 := congrArg (· ᵥ* u⁻¹.val) hT_zero
      rw [Matrix.vecMul_vecMul, ← hu, u.mul_inv, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
      exact h1
    have hzero_off : ∀ j : N, j ≠ x₀ → π j = 0 := by
      intro j hj
      have hjM : j ∉ M := by simpa [M] using hj
      exact congrFun hπT0 ⟨j, hjM⟩
    have hx₀ : π x₀ = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)] at hsum
      have hrest : ∑ j ∈ Finset.univ.erase x₀, π j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hzero_off j (Finset.ne_of_mem_erase hj)
      linarith
    ext j
    by_cases hj : j = x₀
    · subst hj; simp [π₀, hx₀]
    · simp [π₀, hj, hzero_off j hj]
  refine ⟨⟨π₀, ⟨hπ₀_stat, hπ₀_sum⟩, fun π h ↦ huniq π h.1 h.2⟩, ?_⟩
  intro π hstat hsum i j
  rw [huniq π hstat hsum]
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hN
  have hq0 : (0 : ℝ) ≤ ((n : ℝ) - 2) / ((n : ℝ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  have hq1 : ((n : ℝ) - 2) / ((n : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hpow0 : Tendsto (fun t : ℕ ↦ (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  by_cases hi : i = x₀
  · subst hi
    have hconst : ∀ t : ℕ, (setWalkMatrix M ^ t) i j = π₀ j := fun t ↦ by
      rw [(setWalkMatrix_pow_singleton_marked i hN t).1 j]
      by_cases hj : j = i
      · subst hj; simp [π₀]
      · simp [π₀, hj]
    simp_rw [hconst]
    exact tendsto_const_nhds
  · by_cases hj : j = x₀
    · subst hj
      simp only [π₀, Pi.single_eq_same]
      have hform : ∀ t : ℕ, (setWalkMatrix M ^ t) i j =
          1 - (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ t := fun t ↦
        (setWalkMatrix_pow_singleton_marked j hN t).2.1 i hi
      simp_rw [hform]
      simpa using tendsto_const_nhds.sub hpow0
    · simp only [π₀, Pi.single_apply, hj, ↓reduceIte]
      refine squeeze_zero (fun t ↦ setWalkMatrix_pow_nonneg M hN t i j) (fun t ↦ ?_) hpow0
      have hsum_eq := (setWalkMatrix_pow_singleton_marked x₀ hN t).2.2 i j hi hj
      have hj_mem : j ∈ Finset.univ.erase x₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      calc
        (setWalkMatrix M ^ t) i j
            ≤ ∑ k ∈ Finset.univ.erase x₀, (setWalkMatrix M ^ t) i k :=
              Finset.single_le_sum (fun k _ ↦ setWalkMatrix_pow_nonneg M hN t i k) hj_mem
        _ = (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ t := hsum_eq.2

/-- Kernel-level statement of Theorem 3: `lim_{t → ∞} P^t(i, {j}) = π_j` for all `i, j ∈ N`. -/
theorem theorem3_kernel_convergence [MeasurableSpace N] [DiscreteMeasurableSpace N]
    (M : Finset N) (hN : 2 ≤ Fintype.card N) (hM1 : M.card = 1)
    {π : N → ℝ} (hstat : π ᵥ* setWalkMatrix M = π) (hsum : ∑ j : N, π j = 1) (i j : N) :
    Tendsto (fun t : ℕ ↦ ((setWalkKernel M hN ^ t) i).real {j}) atTop (𝓝 (π j)) := by
  simp_rw [setWalkKernel_pow_real_apply_singleton]
  exact (theorem3_unique_stationary_and_convergence M hN hM1).2 π hstat hsum i j

end Definitions

end Papers.arxiv_2309_11997

end
