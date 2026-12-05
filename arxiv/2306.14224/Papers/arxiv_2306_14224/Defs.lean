module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Core Definitions for Long-Run Stochastic Control with General Discounting

Foundational structures, standing assumptions, controlled Markov trajectory measures, and
reward functionals for Łukasz Stettner, *Long run stochastic control problems with general
discounting* (`arXiv:2306.14224`, Section 1).

## Main declarations

- `Papers.«arxiv-2306.14224».IsGeneralDiscount`, `Papers.«arxiv-2306.14224».discountPartialSum`,
  `Papers.«arxiv-2306.14224».hyperbolicDiscount`: generalized discount factors
  $\phi : \mathbb{N} \to [0, 1]$, partial sums $\sum_{i=k}^{n+k-1} \phi(i)$, and generalized
  hyperbolic discounting.
- `Papers.«arxiv-2306.14224».SatisfiesA1`, `Papers.«arxiv-2306.14224».SatisfiesA2`,
  `Papers.«arxiv-2306.14224».SatisfiesA3`, `Papers.«arxiv-2306.14224».SatisfiesB1`,
  `Papers.«arxiv-2306.14224».SatisfiesB2`: uniform ergodicity, Feller weak continuity, uniform
  density minorization, moment-generating ratio bound, and small-risk contraction hypotheses.
- `Papers.«arxiv-2306.14224».AdmissibleStrategy`, `Papers.«arxiv-2306.14224».trajMeasure`:
  non-anticipative controlled strategies and Ionescu–Tulcea trajectory probability measures.
- `Papers.«arxiv-2306.14224».avgDiscountedReward`, `Papers.«arxiv-2306.14224».riskDiscountedReward`,
  `Papers.«arxiv-2306.14224».avgReward`, `Papers.«arxiv-2306.14224».riskReward`,
  `Papers.«arxiv-2306.14224».avgDiscountedValue`, `Papers.«arxiv-2306.14224».avgValue`,
  `Papers.«arxiv-2306.14224».riskDiscountedValue`: long-run reward functionals and value
  functions.

## Source correspondence

Corresponds to `Ge.tex` (`arXiv:2306.14224`, Section 1
`\label{intro}`, Equations `\eqref{fun1}`–`\eqref{fun4}`, `\eqref{A.1}`–`\eqref{A.3}`, Section 2
`\eqref{v1}`, `\eqref{v3}`, Remark `\ref{rem4}`, and Section 3 `\eqref{v2}`, `\eqref{B.1}`,
`\eqref{B.2}`).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

/-! ### 1. Generalized Discount Factors -/

section Discount

/-- A generalized discount factor $\phi : \mathbb{N} \to [0, 1]$ satisfying $\phi(0) = 1$,
monotonicity $\phi(n + 1) \le \phi(n)$, supermultiplicativity $\phi(n + k) \ge \phi(n)\phi(k)$,
and divergence $\sum_{k=0}^\infty \phi(k) = \infty$. -/
structure IsGeneralDiscount (φ : ℕ → ℝ) : Prop where
  zero_eq : φ 0 = 1
  antitone : Antitone φ
  nonneg : ∀ n, 0 ≤ φ n
  le_one : ∀ n, φ n ≤ 1
  supermul : ∀ n k, φ n * φ k ≤ φ (n + k)
  not_summable : ¬ Summable φ

/-- Partial sum $\sum_{i=k}^{n+k-1} \phi(i)$ of a discount sequence starting at index $k$. -/
def discountPartialSum (φ : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico k (n + k), φ i

lemma discountPartialSum_def (φ : ℕ → ℝ) (k n : ℕ) :
    discountPartialSum φ k n = ∑ i ∈ Finset.Ico k (n + k), φ i := rfl

@[simp]
lemma discountPartialSum_zero (φ : ℕ → ℝ) (k : ℕ) :
    discountPartialSum φ k 0 = 0 := by
  simp [discountPartialSum]

lemma discountPartialSum_succ (φ : ℕ → ℝ) (k n : ℕ) :
    discountPartialSum φ k (n + 1) = discountPartialSum φ k n + φ (n + k) := by
  have hle : k ≤ n + k := Nat.le_add_left k n
  simp only [discountPartialSum, Nat.add_assoc, Nat.add_comm 1 k]
  rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hle]

lemma discountPartialSum_one (φ : ℕ → ℝ) (k : ℕ) :
    discountPartialSum φ k 1 = φ k := by
  rw [discountPartialSum_succ, discountPartialSum_zero, zero_add, zero_add]

lemma discountPartialSum_const_one (k n : ℕ) :
    discountPartialSum (fun _ ↦ (1 : ℝ)) k n = n := by
  simp [discountPartialSum]

namespace IsGeneralDiscount

variable {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ)

include hφ

/-- Every term of a non-summable antitone nonnegative discount factor is strictly positive. -/
lemma pos (n : ℕ) : 0 < φ n := by
  by_contra! hle
  have hzero : φ n = 0 := le_antisymm hle (hφ.nonneg n)
  have hev : ∀ m ≥ n, φ m = 0 := fun m hm ↦
    le_antisymm ((hφ.antitone hm).trans_eq hzero) (hφ.nonneg m)
  apply hφ.not_summable
  rw [← summable_nat_add_iff n]
  exact summable_zero.congr fun m ↦ (hev (m + n) (Nat.le_add_left n m)).symm

lemma partialSum_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 < discountPartialSum φ k n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  induction m with
  | zero =>
    rw [discountPartialSum_one]
    exact hφ.pos k
  | succ m ih =>
    rw [discountPartialSum_succ]
    exact add_pos (ih (Nat.succ_pos m)) (hφ.pos (m + 1 + k))

lemma partialSum_nonneg (k n : ℕ) : 0 ≤ discountPartialSum φ k n :=
  Finset.sum_nonneg fun i _ ↦ hφ.nonneg i

lemma partialSum_mono (k : ℕ) : Monotone (discountPartialSum φ k) := by
  intro m n hmn
  unfold discountPartialSum
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_right (Nat.add_le_add_right hmn k))
    (fun i _ _ ↦ hφ.nonneg i)

/-- Divergence $\sum_{i=k}^{n+k-1} \phi(i) \to \infty$ as $n \to \infty$. -/
lemma tendsto_partialSum_atTop (k : ℕ) :
    Tendsto (discountPartialSum φ k) atTop atTop := by
  have hnot_sum : ¬ Summable (fun m ↦ φ (m + k)) := by
    rw [summable_nat_add_iff k]
    exact hφ.not_summable
  have hnot_bdd : ¬ BddAbove (Set.range (fun n ↦ ∑ m ∈ Finset.range n, φ (m + k))) := by
    intro hbdd
    exact hnot_sum (summable_of_sum_range_le (fun m ↦ hφ.nonneg (m + k))
      (fun n ↦ le_ciSup hbdd n))
  have heq : (fun n ↦ ∑ m ∈ Finset.range n, φ (m + k)) = discountPartialSum φ k := by
    ext n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, discountPartialSum_succ]
  rw [heq] at hnot_bdd
  refine tendsto_atTop_atTop_of_monotone (hφ.partialSum_mono k) fun b ↦ ?_
  by_contra! hlt
  exact hnot_bdd ⟨b, by rintro _ ⟨n, rfl⟩; exact (hlt n).le⟩

end IsGeneralDiscount

/-- Constant unit discount $\phi(i) = 1$ (undiscounted case). -/
lemma isGeneralDiscount_const_one : IsGeneralDiscount (fun _ ↦ (1 : ℝ)) where
  zero_eq := rfl
  antitone _ _ _ := le_rfl
  nonneg _ := zero_le_one
  le_one _ := le_rfl
  supermul _ _ := by norm_num
  not_summable hsum := by
    have h0 : (1 : ℝ) = 0 := (summable_const_iff (1 : ℝ)).mp hsum
    norm_num at h0

/-- Generalized hyperbolic discount factor $\phi(i) = (1 + h i)^{-r / h}$ ($h > 0, r > 0$). -/
def hyperbolicDiscount (h r : ℝ) (i : ℕ) : ℝ :=
  (1 + h * (i : ℝ)) ^ (-r / h)

lemma hyperbolicDiscount_def (h r : ℝ) (i : ℕ) :
    hyperbolicDiscount h r i = (1 + h * (i : ℝ)) ^ (-r / h) := rfl

/-- Generalized hyperbolic discounting with $h > 0$ and $0 < r \le h$ satisfies
`IsGeneralDiscount`. -/
lemma hyperbolicDiscount_isGeneralDiscount {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (hrh : r ≤ h) :
    IsGeneralDiscount (hyperbolicDiscount h r) where
  zero_eq := by simp [hyperbolicDiscount]
  antitone := by
    intro m n hmn
    unfold hyperbolicDiscount
    have hexp : -r / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    have hm1 : 0 < 1 + h * (m : ℝ) := by positivity
    have hle : 1 + h * (m : ℝ) ≤ 1 + h * (n : ℝ) := by gcongr
    exact Real.rpow_le_rpow_of_nonpos hm1 hle hexp
  nonneg n := by
    unfold hyperbolicDiscount
    positivity
  le_one n := by
    unfold hyperbolicDiscount
    have hexp : -r / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    have hn1 : 1 ≤ 1 + h * (n : ℝ) := by
      have : 0 ≤ h * (n : ℝ) := by positivity
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 hexp
  supermul n k := by
    unfold hyperbolicDiscount
    have hexp : -r / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
    have hn1 : 0 < 1 + h * (n : ℝ) := by positivity
    have hk1 : 0 < 1 + h * (k : ℝ) := by positivity
    have hnk1 : 0 < 1 + h * ((n + k : ℕ) : ℝ) := by positivity
    rw [← Real.mul_rpow hn1.le hk1.le]
    refine Real.rpow_le_rpow_of_nonpos hnk1 ?_ hexp
    push_cast
    have hsq : 0 ≤ h * h * (n : ℝ) * (k : ℝ) := by positivity
    linarith
  not_summable := by
    intro hsum
    have hcomp : ∀ n : ℕ, ((1 + h) * (n + 1 : ℝ))⁻¹ ≤ hyperbolicDiscount h r n := by
      intro n
      unfold hyperbolicDiscount
      have hn1 : 1 ≤ (n + 1 : ℝ) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hbase1 : 1 ≤ 1 + h * (n : ℝ) := by
        have : 0 ≤ h * (n : ℝ) := by positivity
        linarith
      have hbase_le : 1 + h * (n : ℝ) ≤ (1 + h) * (n + 1 : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hexp1 : -1 ≤ -r / h := by
        rw [le_div_iff₀ hh]
        linarith
      have h1 : (1 + h * (n : ℝ)) ^ (-1 : ℝ) ≤ (1 + h * (n : ℝ)) ^ (-r / h) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 hexp1
      have h2 : ((1 + h) * (n + 1 : ℝ))⁻¹ ≤ (1 + h * (n : ℝ)) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]
        exact inv_anti₀ (by positivity) hbase_le
      exact h2.trans h1
    have hsum' : Summable (fun n : ℕ ↦ ((1 + h) * (n + 1 : ℝ))⁻¹) :=
      Summable.of_nonneg_of_le (fun n ↦ by positivity) hcomp hsum
    have hharm : Summable (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) := by
      have hmul := hsum'.mul_left (1 + h)
      refine hmul.congr fun n ↦ ?_
      have h1h : 1 + h ≠ 0 := by linarith
      field_simp [h1h]
    have hharm' : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      refine hharm.congr fun n ↦ ?_
      push_cast
      rw [one_div]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hharm')

end Discount

/-! ### 2. Standing Assumptions `(A.1)`–`(A.3)` and `(B.1)`–`(B.2)` -/

section Assumptions

/-- Span seminorm $\sup_{z} f(z) - \inf_{z} f(z)$ of a real-valued function. -/
def rawSpan {α : Type*} (f : α → ℝ) : ℝ :=
  (⨆ z, f z) - (⨅ z, f z)

lemma rawSpan_def {α : Type*} (f : α → ℝ) :
    rawSpan f = (⨆ z, f z) - (⨅ z, f z) := rfl

section MeasurableAssumptions

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

/-- Standing uniform ergodicity hypothesis `\eqref{A.1}`: Dobrushin's ergodic coefficient
$\Delta = \sup_{x, x', a, a', D} (\mathbb{P}^a(x, D) - \mathbb{P}^{a'}(x', D)) < 1$. -/
structure SatisfiesA1 (P : Kernel (E × U) E) (Δ : ℝ) : Prop where
  nonneg : 0 ≤ Δ
  lt_one : Δ < 1
  dobrushin_eq : ProbabilityTheory.dobrushinCoeff P = Δ

lemma SatisfiesA1.measure_sub_le {P : Kernel (E × U) E} [IsMarkovKernel P] {Δ : ℝ}
    (hA1 : SatisfiesA1 P Δ) (x x' : E) (a a' : U) {D : Set E} (hD : MeasurableSet D) :
    (P (x, a) D).toReal - (P (x', a') D).toReal ≤ Δ := by
  have h1 : P (x, a) D - P (x', a') D ≤ ProbabilityTheory.ennrealDobrushinCoeff P := by
    rw [ProbabilityTheory.ennrealDobrushinCoeff_def]
    exact le_iSup_of_le (x, a) (le_iSup_of_le (x', a') (le_iSup_of_le D (le_iSup_of_le hD le_rfl)))
  have h2 := ENNReal.toReal_mono (ProbabilityTheory.ennrealDobrushinCoeff_ne_top P) h1
  by_cases hle : P (x', a') D ≤ P (x, a) D
  · rw [ENNReal.toReal_sub_of_le hle (measure_ne_top _ _),
      ← ProbabilityTheory.dobrushinCoeff_def, hA1.dobrushin_eq] at h2
    exact h2
  · have hlt : (P (x, a) D).toReal ≤ (P (x', a') D).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (le_of_not_ge hle)
    linarith [hA1.nonneg]

end MeasurableAssumptions

section TopologicalAssumptions

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E]
  [TopologicalSpace U] [MeasurableSpace U]

/-- Weak continuity (Feller property `\eqref{A.2}`) of the controlled transition kernel `P`:
$(x, a) \mapsto \int_E f(y)\,\mathbb{P}^a(x, dy)$ is continuous for every $f \in C_b(E)$. -/
def SatisfiesA2 (P : Kernel (E × U) E) : Prop :=
  ∀ f : E →ᵇ ℝ, Continuous fun q : E × U ↦ ∫ y, f y ∂P q

/-- Uniform density minorization hypothesis `\eqref{A.3}`:
$\mathbb{P}^a(x, B) = \int_B p(x, a, y)\,\eta(dy)$ with $(x, a) \mapsto p(x, a, y)$ continuous
and $1/M \le p(x, a, y) \le M$ for a probability measure $\eta$. -/
structure SatisfiesA3 (P : Kernel (E × U) E) (η : Measure E)
    (p : (E × U) → E → ℝ) (M : ℝ) : Prop where
  isProb : IsProbabilityMeasure η
  M_pos : 0 < M
  measurable_density : Measurable (Function.uncurry p)
  continuous_density : ∀ y, Continuous fun q : E × U ↦ p q y
  density_lower : ∀ q y, 1 / M ≤ p q y
  density_upper : ∀ q y, p q y ≤ M
  kernel_eq : ∀ q B, MeasurableSet B → P q B = ∫⁻ y in B, ENNReal.ofReal (p q y) ∂η

/-- Moment-generating-function ratio bound `\eqref{B.1}` with constant $K \ge 1$. -/
structure SatisfiesB1 (P : Kernel (E × U) E) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  ratio_le : ∀ (w : E →ᵇ ℝ) (x x' : E) (a : U),
    (∫ y, Real.exp (w y) ∂P (x, a)) / (∫ y, Real.exp (w y) ∂P (x', a)) ≤ K

/-- Small-risk contraction condition `\eqref{B.2}`: $e^{\|\gamma c\|_{sp}} \Delta < 1$. -/
def SatisfiesB2 (c : (E × U) →ᵇ ℝ) (Δ γ : ℝ) : Prop :=
  Real.exp (rawSpan (fun q ↦ γ * c q)) * Δ < 1

omit [MeasurableSpace E] [MeasurableSpace U] in
lemma SatisfiesB2_def (c : (E × U) →ᵇ ℝ) (Δ γ : ℝ) :
    SatisfiesB2 c Δ γ ↔ Real.exp (rawSpan (fun q ↦ γ * c q)) * Δ < 1 := Iff.rfl

lemma SatisfiesA3.one_le_M [Nonempty E] [Nonempty U] {P : Kernel (E × U) E} [IsMarkovKernel P]
    {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ} (hA3 : SatisfiesA3 P η p M) :
    1 ≤ M := by
  have := hA3.isProb
  inhabit E
  inhabit U
  have h1 : (P (default, default) Set.univ).toReal = 1 := by simp [measure_univ]
  have h2 : P (default, default) Set.univ = ∫⁻ y, ENNReal.ofReal (p (default, default) y) ∂η := by
    simpa using hA3.kernel_eq (default, default) Set.univ MeasurableSet.univ
  have h3 : ∫⁻ y, ENNReal.ofReal (1 / M) ∂η ≤ ∫⁻ y, ENNReal.ofReal (p (default, default) y) ∂η :=
    lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hA3.density_lower _ y)
  rw [lintegral_const, measure_univ, mul_one, ← h2] at h3
  have h4 := ENNReal.toReal_mono (measure_ne_top _ _) h3
  have hM0 : 0 ≤ 1 / M := div_nonneg zero_le_one hA3.M_pos.le
  rw [h1, ENNReal.toReal_ofReal hM0] at h4
  exact (div_le_one hA3.M_pos).mp h4

lemma SatisfiesA3.isDoeblinMinorized {P : Kernel (E × U) E}
    {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ}
    (hA3 : SatisfiesA3 P η p M) :
    ProbabilityTheory.IsDoeblinMinorized P (1 / M) η := by
  refine ProbabilityTheory.isDoeblinMinorized_iff.mpr ⟨div_nonneg zero_le_one hA3.M_pos.le,
    hA3.isProb, fun q B hB ↦ ?_⟩
  rw [hA3.kernel_eq q B hB]
  calc
    ENNReal.ofReal (1 / M) * η B = ∫⁻ _ in B, ENNReal.ofReal (1 / M) ∂η := by
      rw [setLIntegral_const]
    _ ≤ ∫⁻ y in B, ENNReal.ofReal (p q y) ∂η :=
      setLIntegral_mono' hB fun y _ ↦ ENNReal.ofReal_le_ofReal (hA3.density_lower q y)

/-- Remark `\ref{rem4}` (part 1): `(A.3)` implies `(A.1)` with $\Delta \le 1 - 1/M < 1$. -/
lemma SatisfiesA3.satisfiesA1 [Nonempty E] [Nonempty U] {P : Kernel (E × U) E} [IsMarkovKernel P]
    {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ} (hA3 : SatisfiesA3 P η p M) :
    SatisfiesA1 P (ProbabilityTheory.dobrushinCoeff P) where
  nonneg := ProbabilityTheory.dobrushinCoeff_nonneg P
  lt_one := by
    have hd := hA3.isDoeblinMinorized.dobrushinCoeff_le
    have hpos : 0 < 1 / M := div_pos zero_lt_one hA3.M_pos
    linarith
  dobrushin_eq := rfl

lemma SatisfiesA3.dobrushinCoeff_le [Nonempty E] [Nonempty U] {P : Kernel (E × U) E}
    [IsMarkovKernel P] {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ}
    (hA3 : SatisfiesA3 P η p M) :
    ProbabilityTheory.dobrushinCoeff P ≤ 1 - 1 / M :=
  hA3.isDoeblinMinorized.dobrushinCoeff_le

/-- Remark `\ref{rem4}` (part 2): `(A.3)` implies `(A.2)` via dominated convergence. -/
lemma SatisfiesA3.satisfiesA2
    [FirstCountableTopology E] [FirstCountableTopology U] [OpensMeasurableSpace E]
    {P : Kernel (E × U) E}
    {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ} (hA3 : SatisfiesA3 P η p M) :
    SatisfiesA2 P := by
  have := hA3.isProb
  intro f
  have h_eq : ∀ q : E × U, ∫ y, f y ∂P q = ∫ y, p q y * f y ∂η := by
    intro q
    have hwith : P q = η.withDensity (fun y ↦ ENNReal.ofReal (p q y)) := by
      ext B hB
      rw [hA3.kernel_eq q B hB, withDensity_apply _ hB]
    rw [hwith, integral_withDensity_eq_integral_toReal_smul
      (hA3.measurable_density.of_uncurry_left.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hp0 : 0 ≤ p q y := (div_nonneg zero_le_one hA3.M_pos.le).trans (hA3.density_lower q y)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal hp0]
  simp_rw [h_eq]
  refine continuous_of_dominated
    (fun q ↦ (hA3.measurable_density.of_uncurry_left.mul
      f.continuous.measurable).aestronglyMeasurable)
    (fun q ↦ ae_of_all _ fun y ↦ ?_)
    (integrable_const (M * ‖f‖))
    (ae_of_all _ fun y ↦ (hA3.continuous_density y).mul continuous_const)
  rw [Real.norm_eq_abs, abs_mul]
  have hp0 : 0 ≤ p q y := (div_nonneg zero_le_one hA3.M_pos.le).trans (hA3.density_lower q y)
  exact mul_le_mul ((abs_of_nonneg hp0).trans_le (hA3.density_upper q y))
    (f.norm_coe_le_norm y) (abs_nonneg _) hA3.M_pos.le

end TopologicalAssumptions

end Assumptions

/-! ### 3. Controlled Trajectories, Strategies & Reward Functionals -/

/-- A non-anticipative control strategy $V = (a_0, a_1, \dots)$ specifying the initial action kernel
$\pi_0(x)$ given $X_0 = x$ and history-dependent action kernels $\pi_{n+1}(h_{\le n}, X_{n+1})$
for $n \in \mathbb{N}$. -/
structure AdmissibleStrategy (E U : Type*) [MeasurableSpace E] [MeasurableSpace U] where
  /-- Initial randomized action kernel $\pi_0(x)$ given the initial state $X_0 = x$. -/
  init : Kernel E U
  [isMarkovKernel_init : IsMarkovKernel init]
  /-- History-dependent randomized action kernel $\pi_{n+1}(h_{\le n}, X_{n+1})$ at stage
  $n + 1$. -/
  step : (n : ℕ) → Kernel ((Π _ : Finset.Iic n, E × U) × E) U
  [isMarkovKernel_step : ∀ n, IsMarkovKernel (step n)]

attribute [scoped instance] AdmissibleStrategy.isMarkovKernel_init
  AdmissibleStrategy.isMarkovKernel_step

section Trajectories

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

/-- Embed a time-dependent Markov policy $(u_i)_{i \ge k}$ (`∀ i, Measurable (u i)`) as an
admissible strategy starting at time index $k$. -/
def AdmissibleStrategy.ofMarkov (k : ℕ) (u : ℕ → E → U) (hu : ∀ i, Measurable (u i)) :
    AdmissibleStrategy E U where
  init := Kernel.deterministic (u k) (hu k)
  step n := Kernel.deterministic (fun p ↦ u (k + n + 1) p.2)
    ((hu (k + n + 1)).comp measurable_snd)

/-- Embed a stationary Markov policy $u : E \to U$ (`Measurable u`) as an admissible strategy. -/
def AdmissibleStrategy.ofStationary (u : E → U) (hu : Measurable u) :
    AdmissibleStrategy E U :=
  AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u) (fun _ ↦ hu)

lemma AdmissibleStrategy.ofStationary_def (u : E → U) (hu : Measurable u) :
    AdmissibleStrategy.ofStationary u hu =
      AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u) (fun _ ↦ hu) := rfl

/-- One-step transition kernel on $E \times U$ induced by controlled transition kernel `P` and
strategy `V` at step `n`. -/
def strategyStepKernel (P : Kernel (E × U) E) (V : AdmissibleStrategy E U) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, E × U) (E × U) :=
  let stateStep : Kernel (Π _ : Finset.Iic n, E × U) E :=
    P.comp (Kernel.deterministic
      (fun h : Π _ : Finset.Iic n, E × U ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _))
  stateStep ⊗ₖ V.step n

instance instIsMarkovKernelStrategyStepKernel (P : Kernel (E × U) E) [IsMarkovKernel P]
    (V : AdmissibleStrategy E U) (n : ℕ) :
    IsMarkovKernel (strategyStepKernel P V n) := by
  unfold strategyStepKernel
  infer_instance

lemma fst_strategyStepKernel (P : Kernel (E × U) E) [IsMarkovKernel P]
    (V : AdmissibleStrategy E U) (n : ℕ) (h : Π _ : Finset.Iic n, E × U) :
    (strategyStepKernel P V n h).map Prod.fst =
      P (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) := by
  have hfst : Kernel.fst (strategyStepKernel P V n) =
      P.comp (Kernel.deterministic
        (fun h' : Π _ : Finset.Iic n, E × U ↦ h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply _)) := by
    unfold strategyStepKernel
    exact Kernel.fst_compProd _ _
  calc
    (strategyStepKernel P V n h).map Prod.fst = Kernel.fst (strategyStepKernel P V n) h := by
      rw [Kernel.fst_apply]
    _ = P (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) := by
      rw [hfst, Kernel.comp_apply, Kernel.deterministic_apply,
        Measure.dirac_bind (Kernel.measurable _)]

private lemma map_comp_deterministic {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) {f : α → β} (hf : Measurable f)
    {g : β → γ} (hg : Measurable g) :
    (⇑(Kernel.deterministic f hf) ∘ₘ μ).map g = μ.map (g ∘ f) := by
  ext s hs
  rw [Measure.map_apply hg hs, Measure.bind_apply (hg hs) (Kernel.aemeasurable _),
    Measure.map_apply (hg.comp hf) hs]
  have hcongr : (fun a ↦ (Kernel.deterministic f hf a) (g ⁻¹' s)) =
      ((g ∘ f) ⁻¹' s).indicator 1 := by
    ext a
    rw [Kernel.deterministic_apply hf, Measure.dirac_apply' _ (hg hs)]
    by_cases ha : g (f a) ∈ s <;> simp [ha]
  rw [hcongr, lintegral_indicator_one ((hg.comp hf) hs)]

/-- Canonical Ionescu–Tulcea trajectory probability measure $\mathbb{P}_x^V$ on
$\mathbb{N} \to E \times U$ starting from initial state $X_0 = x$ under strategy $V$. -/
def trajMeasure (P : Kernel (E × U) E) [IsMarkovKernel P]
    (x : E) (V : AdmissibleStrategy E U) : Measure (ℕ → E × U) :=
  let initDist : Measure (Π _ : Finset.Iic 0, E × U) :=
    ((Measure.dirac x).prod (V.init x)).map (MeasurableEquiv.piUnique fun _ ↦ E × U).symm
  (Kernel.traj (X := fun _ ↦ E × U) (strategyStepKernel P V) 0) ∘ₘ initDist

instance instIsProbabilityMeasureTrajMeasure (P : Kernel (E × U) E) [IsMarkovKernel P]
    (x : E) (V : AdmissibleStrategy E U) :
    IsProbabilityMeasure (trajMeasure P x V) := by
  unfold trajMeasure
  let e : (E × U) ≃ᵐ (Π _ : Finset.Iic 0, E × U) :=
    (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ E × U).symm
  have : IsProbabilityMeasure (((Measure.dirac x).prod (V.init x)).map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  infer_instance

/-- At time $0$, the state coordinate $X_0$ under `trajMeasure P x V` has law `Measure.dirac x`. -/
lemma trajMeasure_map_state_zero (P : Kernel (E × U) E) [IsMarkovKernel P]
    (x : E) (V : AdmissibleStrategy E U) :
    (trajMeasure P x V).map (fun ω ↦ (ω 0).1) = Measure.dirac x := by
  unfold trajMeasure
  let e : (E × U) ≃ᵐ (Π _ : Finset.Iic 0, E × U) :=
    (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ E × U).symm
  have : IsProbabilityMeasure (((Measure.dirac x).prod (V.init x)).map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h0 : (fun ω : ℕ → E × U ↦ (ω 0).1) =
      (fun h : Π _ : Finset.Iic 0, E × U ↦ (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1) ∘
        (Preorder.frestrictLe (π := fun _ ↦ E × U) 0) := rfl
  have hm0 : Measurable
      (fun h : Π _ : Finset.Iic 0, E × U ↦ (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1) :=
    measurable_fst.comp (measurable_pi_apply _)
  have hf2 : Measurable (Preorder.frestrictLe₂ (π := fun _ ↦ E × U) (le_refl 0)) :=
    Preorder.measurable_frestrictLe₂ _
  rw [h0, ← Measure.map_map hm0 (Preorder.measurable_frestrictLe 0),
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe_of_le (le_refl 0),
    map_comp_deterministic _ hf2 hm0,
    Measure.map_map (hm0.comp hf2) e.measurable]
  have hcomp : (((fun h : Π _ : Finset.Iic 0, E × U ↦ (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1) ∘
      (Preorder.frestrictLe₂ (π := fun _ ↦ E × U) (le_refl 0))) ∘ e) = Prod.fst := by
    ext ⟨y, a⟩
    rfl
  rw [hcomp]
  exact Measure.fst_prod

/-- **One-step Markov tower property**: for any bounded measurable history functional
$G : (\prod_{i \le n} E \times U) \to \mathbb{R}$ and bounded measurable state function
$g : E \to \mathbb{R}$,
$\mathbb{E}_x^V[G(\omega_{\le n}) g(X_{n+1})] =
\mathbb{E}_x^V[G(\omega_{\le n}) \int g(y)\,P(X_n, a_n, dy)]$. -/
theorem integral_trajMeasure_mul_state (P : Kernel (E × U) E) [IsMarkovKernel P]
    (x : E) (V : AdmissibleStrategy E U) (n : ℕ)
    {G : (Π _ : Finset.Iic n, E × U) → ℝ} (hGm : Measurable G)
    {CG : ℝ} (hGb : ∀ h, |G h| ≤ CG)
    {g : E → ℝ} (hgm : Measurable g) {Cg : ℝ} (hgb : ∀ y, |g y| ≤ Cg) :
    ∫ ω, G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) * g (ω (n + 1)).1 ∂trajMeasure P x V =
      ∫ ω, G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) *
        (∫ y, g y ∂P (ω n)) ∂trajMeasure P x V := by
  let κ := strategyStepKernel P V
  let e : (E × U) ≃ᵐ (Π _ : Finset.Iic 0, E × U) :=
    (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ E × U).symm
  let initDist : Measure (Π _ : Finset.Iic 0, E × U) :=
    ((Measure.dirac x).prod (V.init x)).map e
  have : IsProbabilityMeasure initDist :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hint_g_ker : ∀ q : E × U, Integrable g (P q) := fun q ↦
    Integrable.of_bound hgm.aestronglyMeasurable Cg (ae_of_all _ hgb)
  have hmeas_int_g : Measurable (fun q : E × U ↦ ∫ y, g y ∂P q) :=
    ((hgm.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right').measurable
  have hbd_int_g : ∀ q : E × U, |∫ y, g y ∂P q| ≤ Cg := fun q ↦
    (abs_integral_le_integral_abs).trans
      ((integral_mono (hint_g_ker q).abs (integrable_const Cg) hgb).trans (by simp))
  have hlhs_x₀ : ∀ x₀ : Π _ : Finset.Iic 0, E × U,
      ∫ ω, G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) * g (ω (n + 1)).1
        ∂Kernel.traj (X := fun _ ↦ E × U) κ 0 x₀ =
        ∫ h, G h * (∫ y, g y ∂P (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩))
          ∂Kernel.partialTraj (X := fun _ ↦ E × U) κ 0 n x₀ := by
    intro x₀
    have hmap := Kernel.partialTraj_compProd_eq_map_traj (X := fun _ ↦ E × U)
      (κ := κ) (Nat.zero_le n) (x₀ := x₀)
    have hphi : Measurable (fun p : (Π _ : Finset.Iic n, E × U) × (E × U) ↦ G p.1 * g p.2.1) :=
      (hGm.comp measurable_fst).mul (hgm.comp (measurable_fst.comp measurable_snd))
    have hphi_int : Integrable (fun p : (Π _ : Finset.Iic n, E × U) × (E × U) ↦ G p.1 * g p.2.1)
        ((Kernel.partialTraj (X := fun _ ↦ E × U) κ 0 n x₀) ⊗ₘ κ n) := by
      refine Integrable.of_bound hphi.aestronglyMeasurable (max 0 CG * max 0 Cg)
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hGb p.1).trans (le_max_right _ _)) ((hgb p.2.1).trans (le_max_right _ _))
        (abs_nonneg _) (le_max_left _ _)
    have h1 : ∫ ω, G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) * g (ω (n + 1)).1
        ∂Kernel.traj (X := fun _ ↦ E × U) κ 0 x₀ =
        ∫ p, G p.1 * g p.2.1 ∂((Kernel.traj (X := fun _ ↦ E × U) κ 0 x₀).map
          (fun ω : ℕ → E × U ↦
            (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω, ω (n + 1)))) := by
      rw [integral_map (by fun_prop) hphi.aestronglyMeasurable]
    rw [h1, ← hmap, Measure.integral_compProd hphi_int]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
    dsimp only
    rw [integral_const_mul]
    congr 1
    rw [← fst_strategyStepKernel P V n h,
      integral_map measurable_fst.aemeasurable hgm.aestronglyMeasurable]
  have hrhs_x₀ : ∀ x₀ : Π _ : Finset.Iic 0, E × U,
      ∫ ω, G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) * (∫ y, g y ∂P (ω n))
        ∂Kernel.traj (X := fun _ ↦ E × U) κ 0 x₀ =
        ∫ h, G h * (∫ y, g y ∂P (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩))
          ∂Kernel.partialTraj (X := fun _ ↦ E × U) κ 0 n x₀ := by
    intro x₀
    let psi : (Π _ : Finset.Iic n, E × U) → ℝ :=
      fun h ↦ G h * (∫ y, g y ∂P (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩))
    have hpsi : Measurable psi := hGm.mul (hmeas_int_g.comp (measurable_pi_apply _))
    have hcomp_eq : (fun ω : ℕ → E × U ↦
        G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) * (∫ y, g y ∂P (ω n))) =
        fun ω ↦ psi (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) := rfl
    rw [hcomp_eq, ← integral_map (Preorder.measurable_frestrictLe n).aemeasurable
      hpsi.aestronglyMeasurable, Kernel.traj_map_frestrictLe_apply]
  unfold trajMeasure
  have hint_lhs : Integrable (fun ω : ℕ → E × U ↦
      G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) * g (ω (n + 1)).1)
      ((Kernel.traj (X := fun _ ↦ E × U) κ 0) ∘ₘ initDist) := by
    refine Integrable.of_bound
      ((hGm.comp (Preorder.measurable_frestrictLe n)).mul
        (hgm.comp (measurable_fst.comp (measurable_pi_apply _)))).aestronglyMeasurable
      (max 0 CG * max 0 Cg) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hGb _).trans (le_max_right _ _)) ((hgb _).trans (le_max_right _ _))
      (abs_nonneg _) (le_max_left _ _)
  have hint_rhs : Integrable (fun ω : ℕ → E × U ↦
      G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) * (∫ y, g y ∂P (ω n)))
      ((Kernel.traj (X := fun _ ↦ E × U) κ 0) ∘ₘ initDist) := by
    refine Integrable.of_bound
      ((hGm.comp (Preorder.measurable_frestrictLe n)).mul
        (hmeas_int_g.comp (measurable_pi_apply _))).aestronglyMeasurable
      (max 0 CG * max 0 Cg) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hGb _).trans (le_max_right _ _)) ((hbd_int_g _).trans (le_max_right _ _))
      (abs_nonneg _) (le_max_left _ _)
  rw [Measure.comp_eq_comp_const_apply] at hint_lhs hint_rhs
  change ∫ ω, G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) * g (ω (n + 1)).1
      ∂((Kernel.traj (X := fun _ ↦ E × U) κ 0) ∘ₘ initDist) =
    ∫ ω, G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) *
      (∫ y, g y ∂P (ω n)) ∂((Kernel.traj (X := fun _ ↦ E × U) κ 0) ∘ₘ initDist)
  rw [Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp hint_lhs, Kernel.integral_comp hint_rhs]
  simp only [Kernel.const_apply]
  exact integral_congr_ae (ae_of_all _ fun x₀ ↦ (hlhs_x₀ x₀).trans (hrhs_x₀ x₀).symm)

/-- Under a Markov strategy `AdmissibleStrategy.ofMarkov k u hu`, action $a_n$ equals $u_{k+n}(X_n)$
almost surely under `trajMeasure P x (AdmissibleStrategy.ofMarkov k u hu)`. -/
lemma trajMeasure_ae_ofMarkov (P : Kernel (E × U) E) [IsMarkovKernel P] [MeasurableEq U]
    (x : E) (k : ℕ) (u : ℕ → E → U) (hu : ∀ i, Measurable (u i)) (n : ℕ) :
    ∀ᵐ ω ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u hu),
      (ω n).2 = u (k + n) (ω n).1 := by
  have hmeas_eq : ∀ i : ℕ, MeasurableSet {q : E × U | q.2 = u i q.1} := fun i ↦
    measurableSet_eq_fun measurable_snd ((hu i).comp measurable_fst)
  cases n with
  | zero =>
    let e : (E × U) ≃ᵐ (Π _ : Finset.Iic 0, E × U) :=
      (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ E × U).symm
    have : IsProbabilityMeasure (((Measure.dirac x).prod
        ((AdmissibleStrategy.ofMarkov k u hu).init x)).map e) :=
      ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have h0 : (fun ω : ℕ → E × U ↦ ω 0) =
        (fun h : Π _ : Finset.Iic 0, E × U ↦ h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
          (Preorder.frestrictLe (π := fun _ ↦ E × U) 0) := rfl
    have hm0 : Measurable
        (fun h : Π _ : Finset.Iic 0, E × U ↦ h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) :=
      measurable_pi_apply _
    have hf2 : Measurable (Preorder.frestrictLe₂ (π := fun _ ↦ E × U) (le_refl 0)) :=
      Preorder.measurable_frestrictLe₂ _
    have hmap : (trajMeasure P x (AdmissibleStrategy.ofMarkov k u hu)).map (fun ω ↦ ω 0) =
        (Measure.dirac x).prod (Kernel.deterministic (u k) (hu k) x) := by
      unfold trajMeasure
      rw [h0, ← Measure.map_map hm0 (Preorder.measurable_frestrictLe 0),
        Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe_of_le (le_refl 0),
        map_comp_deterministic _ hf2 hm0,
        Measure.map_map (hm0.comp hf2) e.measurable]
      have hcomp : (((fun h : Π _ : Finset.Iic 0, E × U ↦ h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
          (Preorder.frestrictLe₂ (π := fun _ ↦ E × U) (le_refl 0))) ∘ e) = id := by
        ext ⟨y, a⟩ <;> rfl
      rw [hcomp, Measure.map_id]
      rfl
    rw [ae_iff]
    have hset : {ω : ℕ → E × U | ¬ (ω 0).2 = u (k + 0) (ω 0).1} =
        (fun ω : ℕ → E × U ↦ ω 0) ⁻¹' {q : E × U | q.2 ≠ u k q.1} := by
      ext ω
      simp
    rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (hmeas_eq k).compl, hmap]
    rw [Kernel.deterministic_apply (hu k), Measure.dirac_prod_dirac, Measure.dirac_apply']
    · simp
    · exact (hmeas_eq k).compl
  | succ m =>
    let V := AdmissibleStrategy.ofMarkov k u hu
    let κ := strategyStepKernel P V
    have hset : {ω : ℕ → E × U | ¬ (ω (m + 1)).2 = u (k + (m + 1)) (ω (m + 1)).1} =
        (fun ω : ℕ → E × U ↦
          (Preorder.frestrictLe (π := fun _ ↦ E × U) m ω, ω (m + 1))) ⁻¹'
          {p : (Π _ : Finset.Iic m, E × U) × (E × U) | p.2.2 ≠ u (k + m + 1) p.2.1} := by
      ext ω
      simp [Nat.add_assoc]
    have hmset : MeasurableSet
        {p : (Π _ : Finset.Iic m, E × U) × (E × U) | p.2.2 ≠ u (k + m + 1) p.2.1} :=
      ((hmeas_eq (k + m + 1)).compl).preimage measurable_snd
    have hprod_meas : Measurable (fun ω : ℕ → E × U ↦
        (Preorder.frestrictLe (π := fun _ ↦ E × U) m ω, ω (m + 1))) :=
      (Preorder.measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1))
    rw [ae_iff, hset, ← Measure.map_apply hprod_meas hmset]
    unfold trajMeasure
    rw [Measure.map_comp _ _ hprod_meas, Measure.bind_apply hmset (by fun_prop)]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x₀ ↦ ?_)
    change ((Kernel.traj (X := fun _ ↦ E × U) κ 0).map
      (fun ω : ℕ → E × U ↦ (Preorder.frestrictLe (π := fun _ ↦ E × U) m ω, ω (m + 1)))) x₀
      {p | p.2.2 ≠ u (k + m + 1) p.2.1} = 0
    rw [Kernel.map_apply _ hprod_meas,
      ← Kernel.partialTraj_compProd_eq_map_traj (X := fun _ ↦ E × U) (Nat.zero_le m),
      Measure.compProd_apply hmset]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun h ↦ ?_)
    change κ m h {q : E × U | q.2 ≠ u (k + m + 1) q.1} = 0
    dsimp only [κ, strategyStepKernel, V, AdmissibleStrategy.ofMarkov]
    have hcompl_eq : {q : E × U | q.2 ≠ u (k + m + 1) q.1} =
        {q : E × U | q.2 = u (k + m + 1) q.1}ᶜ := rfl
    rw [hcompl_eq, Kernel.compProd_apply ((hmeas_eq (k + m + 1)).compl)]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ (((hmeas_eq (k + m + 1)).compl).preimage measurable_prodMk_left)]
    simp

end Trajectories

/-! ### 4. Reward Functionals and Value Functions -/

section Functionals

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E]
  [TopologicalSpace U] [MeasurableSpace U]

/-- Long-run average generally discounted reward functional `\eqref{fun1}`:
$J_{k,x}^g(V) = \liminf_{n\to\infty} (\sum_{i=k}^{n+k-1}\phi(i))^{-1}
\mathbb{E}_{k,x}^V[\sum_{i=k}^{n+k-1}\phi(i)c(X_{i-k}, a_{i-k})]$. -/
def avgDiscountedReward (P : Kernel (E × U) E) [IsMarkovKernel P]
    (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (k : ℕ) (x : E) (V : AdmissibleStrategy E U) : ℝ :=
  liminf (fun n : ℕ ↦ (discountPartialSum φ k n)⁻¹ *
    ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V) atTop

lemma avgDiscountedReward_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (k : ℕ) (x : E) (V : AdmissibleStrategy E U) :
    avgDiscountedReward P φ c k x V =
      liminf (fun n : ℕ ↦ (discountPartialSum φ k n)⁻¹ *
        ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V) atTop := rfl

/-- Long-run risk-sensitive generally discounted reward functional `\eqref{fun2}`:
$I_{k,x}^{\gamma,g}(V) = \liminf_{n\to\infty} (\gamma\sum_{i=k}^{n+k-1}\phi(i))^{-1}
\ln \mathbb{E}_{k,x}^V[\exp(\gamma\sum_{i=k}^{n+k-1}\phi(i)c(X_{i-k}, a_{i-k}))]$. -/
def riskDiscountedReward (P : Kernel (E × U) E) [IsMarkovKernel P]
    (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (γ : ℝ) (k : ℕ) (x : E) (V : AdmissibleStrategy E U) : ℝ :=
  liminf (fun n : ℕ ↦ (γ * discountPartialSum φ k n)⁻¹ *
    Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)) ∂trajMeasure P x V))
    atTop

lemma riskDiscountedReward_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (γ : ℝ) (k : ℕ) (x : E) (V : AdmissibleStrategy E U) :
    riskDiscountedReward P φ c γ k x V =
      liminf (fun n : ℕ ↦ (γ * discountPartialSum φ k n)⁻¹ *
        Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
          ∂trajMeasure P x V)) atTop := rfl

/-- Undiscounted long-run average reward per unit time `\eqref{fun3}` ($\phi \equiv 1, k = 0$). -/
def avgReward (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (x : E) (V : AdmissibleStrategy E U) : ℝ :=
  avgDiscountedReward P (fun _ ↦ 1) c 0 x V

lemma avgReward_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (x : E) (V : AdmissibleStrategy E U) :
    avgReward P c x V = avgDiscountedReward P (fun _ ↦ 1) c 0 x V := rfl

/-- Undiscounted long-run risk-sensitive reward `\eqref{fun4}` ($\phi \equiv 1, k = 0$). -/
def riskReward (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (γ : ℝ) (x : E) (V : AdmissibleStrategy E U) : ℝ :=
  riskDiscountedReward P (fun _ ↦ 1) c γ 0 x V

lemma riskReward_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (γ : ℝ) (x : E) (V : AdmissibleStrategy E U) :
    riskReward P c γ x V = riskDiscountedReward P (fun _ ↦ 1) c γ 0 x V := rfl

/-- Optimal value function $v^g(k, x) = \sup_V J_{k,x}^g(V)$ (`\eqref{v1}`). -/
def avgDiscountedValue (P : Kernel (E × U) E) [IsMarkovKernel P]
    (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (k : ℕ) (x : E) : ℝ :=
  ⨆ V : AdmissibleStrategy E U, avgDiscountedReward P φ c k x V

lemma avgDiscountedValue_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (k : ℕ) (x : E) :
    avgDiscountedValue P φ c k x =
      ⨆ V : AdmissibleStrategy E U, avgDiscountedReward P φ c k x V := rfl

/-- Optimal undiscounted average value function $v(x) = \sup_V J_x(V)$ (`\eqref{v3}`). -/
def avgValue (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (x : E) : ℝ :=
  ⨆ V : AdmissibleStrategy E U, avgReward P c x V

lemma avgValue_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (x : E) :
    avgValue P c x = ⨆ V : AdmissibleStrategy E U, avgReward P c x V := rfl

/-- Optimal risk-sensitive generally discounted value function
$v^{\gamma,g}(k, x) = \sup_V I_{k,x}^{\gamma,g}(V)$ (`\eqref{v2}`). -/
def riskDiscountedValue (P : Kernel (E × U) E) [IsMarkovKernel P]
    (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (γ : ℝ) (k : ℕ) (x : E) : ℝ :=
  ⨆ V : AdmissibleStrategy E U, riskDiscountedReward P φ c γ k x V

lemma riskDiscountedValue_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (φ : ℕ → ℝ) (c : (E × U) →ᵇ ℝ) (γ : ℝ) (k : ℕ) (x : E) :
    riskDiscountedValue P φ c γ k x =
      ⨆ V : AdmissibleStrategy E U, riskDiscountedReward P φ c γ k x V := rfl

/-- Optimal undiscounted risk-sensitive value function $v^\gamma(x) = \sup_V I_x^\gamma(V)$. -/
def riskValue (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (γ : ℝ) (x : E) : ℝ :=
  ⨆ V : AdmissibleStrategy E U, riskReward P c γ x V

lemma riskValue_def (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (γ : ℝ) (x : E) :
    riskValue P c γ x = ⨆ V : AdmissibleStrategy E U, riskReward P c γ x V := rfl

end Functionals

end Papers.arxiv_2306_14224
