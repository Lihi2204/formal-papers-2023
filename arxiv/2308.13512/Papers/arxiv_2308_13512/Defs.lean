module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kanas, Krzysztof Rzadca, "A
   Poisson-Based Approximation Algorithm for Stochastic Bin Packing of Bernoulli Items",
   arXiv:2308.13512, https://arxiv.org/abs/2308.13512. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Quantile

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.HasLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Core Definitions for Stochastic Bin Packing of Bernoulli Items and RPAP

This module formalizes the problem setup, probability laws, Any-Fit online packers, and the
Refined Poisson Approximation Packing (RPAP) algorithm from Sections 3–4 of
Tomasz Kanas and Krzysztof Rzadca,
*A Poisson-Based Approximation Algorithm for Stochastic Bin Packing of Bernoulli Items*
(`arXiv:2308.13512`).

## Main definitions

* `BernoulliItem`: a scaled Bernoulli item `X ~ Ber(p, s)` with `p ∈ (0, 1]` and `s ∈ (0, 1]`.
* `scaledBernoulliLaw`, `scaledPoissonLaw`: canonical `Measure ℝ` laws for scaled Bernoulli and
  scaled Poisson random variables.
* `poissonCDF`, `poissonCDFInv`: the regularized upper incomplete gamma function
  `Q(a, x) = Γ(a, x) / Γ(a) = 1 - regularizedGamma a x` and its inverse `Q⁻¹(a, γ)` in the
  second argument.
* `binLaw`, `overflowProb`, `IsViableBin`, `IsViablePacking`, `optBins`: exact bin-load
  distribution, overflow probability, viability predicates, and optimal bin count.
* `RealAnyFitPacker`, `firstFitReal`, `StochasticAnyFitPacker`, `firstFitStochastic`: online
  Any-Fit bin packing interfaces for deterministic real weights and stochastic Bernoulli items.
* `RPAPParams`, `ItemGroup`, `rpapPack`: the RPAP parameter configuration and Algorithm 1.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal unitInterval

public section

namespace Papers.arxiv_2308_13512

/-! ### Scaled Bernoulli and scaled Poisson distributions -/

/-- A scaled Bernoulli item `X ~ Ber(p, s)` with activation probability `p ∈ (0, 1]` and
size `s ∈ (0, 1]` (Section 3 of `arXiv:2308.13512`). -/
@[ext]
structure BernoulliItem where
  /-- Probability `p ∈ (0, 1]` that the item is active. -/
  p : ℝ
  /-- Size `s ∈ (0, 1]` requested when the item is active. -/
  s : ℝ
  /-- Positivity of the activation probability. -/
  hp_pos : 0 < p
  /-- Upper bound `p ≤ 1`. -/
  hp_le : p ≤ 1
  /-- Positivity of the item size. -/
  hs_pos : 0 < s
  /-- Upper bound `s ≤ 1` (each item fits in a single unit-capacity bin). -/
  hs_le : s ≤ 1

/-- The activation probability of a `BernoulliItem` as an element of the unit interval `[0, 1]`. -/
def BernoulliItem.prob (x : BernoulliItem) : I :=
  ⟨x.p, le_of_lt x.hp_pos, x.hp_le⟩

/-- The expected load `p * s` of a scaled Bernoulli item. -/
def BernoulliItem.expected (x : BernoulliItem) : ℝ :=
  x.p * x.s

/-- The scaled Bernoulli distribution `Ber(p, s)` taking value `s` with probability `p` and `0`
with probability `1 - p`. -/
noncomputable def scaledBernoulliLaw (p : I) (s : ℝ) : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure s (0 : ℝ) p

/-- The distribution `Ber(x.p, x.s)` of a `BernoulliItem`. -/
noncomputable def BernoulliItem.law (x : BernoulliItem) : Measure ℝ :=
  scaledBernoulliLaw x.prob x.s

/-- The scaled Poisson distribution `Poi(r, s)`: law of `s * N` where `N ~ Poi(r)`. -/
noncomputable def scaledPoissonLaw (r : ℝ≥0) (s : ℝ) : Measure ℝ :=
  (ProbabilityTheory.poissonMeasure r).map (fun n : ℕ ↦ s * (n : ℝ))

instance instIsProbabilityMeasure_scaledBernoulliLaw (p : I) (s : ℝ) :
    IsProbabilityMeasure (scaledBernoulliLaw p s) := by
  unfold scaledBernoulliLaw
  infer_instance

instance instIsProbabilityMeasure_bernoulliItem_law (x : BernoulliItem) :
    IsProbabilityMeasure x.law := by
  unfold BernoulliItem.law
  infer_instance

instance instIsProbabilityMeasure_scaledPoissonLaw (r : ℝ≥0) (s : ℝ) :
    IsProbabilityMeasure (scaledPoissonLaw r s) := by
  unfold scaledPoissonLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

@[simp]
theorem BernoulliItem.prob_coe (x : BernoulliItem) : (x.prob : ℝ) = x.p := by rfl

/-- The expected load `x.expected` equals `x.p * x.s`. -/
theorem BernoulliItem.expected_eq (x : BernoulliItem) : x.expected = x.p * x.s := by rfl

/-- The law of a `BernoulliItem` is `scaledBernoulliLaw x.prob x.s`. -/
theorem BernoulliItem.law_eq (x : BernoulliItem) :
    x.law = scaledBernoulliLaw x.prob x.s := by rfl

/-- Evaluation of `scaledBernoulliLaw` on measurable sets via `bernoulliMeasure`. -/
theorem scaledBernoulliLaw_eq_bernoulliMeasure (p : I) (s : ℝ) :
    scaledBernoulliLaw p s = ProbabilityTheory.bernoulliMeasure s (0 : ℝ) p := by rfl

/-- Representation of `scaledPoissonLaw` as a pushforward of `poissonMeasure`. -/
theorem scaledPoissonLaw_eq_map (r : ℝ≥0) (s : ℝ) :
    scaledPoissonLaw r s =
      (ProbabilityTheory.poissonMeasure r).map (fun n : ℕ ↦ s * (n : ℝ)) := by rfl

theorem BernoulliItem.expected_pos (x : BernoulliItem) : 0 < x.expected :=
  mul_pos x.hp_pos x.hs_pos

theorem BernoulliItem.expected_nonneg (x : BernoulliItem) : 0 ≤ x.expected :=
  le_of_lt x.expected_pos

/-! ### Regularized upper incomplete gamma function `Q` and its inverse `Q⁻¹` -/

/-- The regularized upper incomplete gamma function `Q(a, x) = Γ(a, x) / Γ(a)`, satisfying
`P(Poi(λ) ≤ n) = Q(n + 1, λ)` for `n : ℕ` and `λ ≥ 0` (Section 3, Section 5.2, Appendix). -/
noncomputable def poissonCDF (a x : ℝ) : ℝ :=
  1 - TauCeti.regularizedGamma a x

/-- The inverse `Q⁻¹(a, γ)` of `Q(a, ·)` in its second argument, so that `Q(a, Q⁻¹(a, γ)) = γ`
for `a > 0` and `γ ∈ (0, 1)`. -/
noncomputable def poissonCDFInv (a γ : ℝ) : ℝ :=
  TauCeti.inverseRegularizedGamma a (1 - γ)

/-- Formula for `poissonCDF` in terms of `TauCeti.regularizedGamma`. -/
theorem poissonCDF_eq (a x : ℝ) :
    poissonCDF a x = 1 - TauCeti.regularizedGamma a x := by rfl

/-- Formula for `poissonCDFInv` in terms of `TauCeti.inverseRegularizedGamma`. -/
theorem poissonCDFInv_eq (a γ : ℝ) :
    poissonCDFInv a γ = TauCeti.inverseRegularizedGamma a (1 - γ) := by rfl

/-- For `n : ℕ` and `r : ℝ≥0`, `Q(n + 1, r) = P(Poi(r) ≤ n)`. -/
theorem poissonCDF_nat_add_one (n : ℕ) (r : ℝ≥0) :
    poissonCDF ((n : ℝ) + 1) (r : ℝ) = (ProbabilityTheory.poissonMeasure r).real (Iic n) := by
  rw [poissonCDF, TauCeti.Probability.poissonMeasure_real_Iic]

/-- Right inverse identity `Q(a, Q⁻¹(a, γ)) = γ` for `a > 0` and `γ ∈ (0, 1)`. -/
theorem poissonCDF_poissonCDFInv {a γ : ℝ} (ha : 0 < a) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    poissonCDF a (poissonCDFInv a γ) = γ := by
  have h1 : 1 - γ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [poissonCDF, poissonCDFInv, TauCeti.regularizedGamma_inverseRegularizedGamma ha h1]
  ring

/-- Positivity of `Q⁻¹(a, γ)` for `a > 0` and `γ ∈ (0, 1)`. -/
theorem poissonCDFInv_pos {a γ : ℝ} (ha : 0 < a) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < poissonCDFInv a γ :=
  TauCeti.inverseRegularizedGamma_pos ha ⟨by linarith, by linarith⟩

/-- Nonnegativity of `Q⁻¹(a, γ)`. -/
theorem poissonCDFInv_nonneg (a γ : ℝ) : 0 ≤ poissonCDFInv a γ :=
  TauCeti.inverseRegularizedGamma_nonneg a (1 - γ)

/-- Equivalence `x ≤ Q⁻¹(a, γ) ↔ γ ≤ Q(a, x)` for `a > 0`, `γ ∈ (0, 1)`, and `x ≥ 0`. -/
theorem le_poissonCDFInv_iff {a γ x : ℝ} (ha : 0 < a) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hx : 0 ≤ x) :
    x ≤ poissonCDFInv a γ ↔ γ ≤ poissonCDF a x := by
  have h1 : 1 - γ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmono : StrictMonoOn (TauCeti.regularizedGamma a) (Ici 0) :=
    TauCeti.strictMonoOn_regularizedGamma ha
  have hpos : 0 ≤ poissonCDFInv a γ := poissonCDFInv_nonneg a γ
  rw [poissonCDF]
  constructor
  · intro hle
    have hreg : TauCeti.regularizedGamma a x ≤ TauCeti.regularizedGamma a (poissonCDFInv a γ) :=
      hmono.monotoneOn hx hpos hle
    rw [poissonCDFInv, TauCeti.regularizedGamma_inverseRegularizedGamma ha h1] at hreg
    linarith
  · intro hge
    have hreg : TauCeti.regularizedGamma a x ≤ 1 - γ := by linarith
    by_contra hlt
    push Not at hlt
    have hstr : TauCeti.regularizedGamma a (poissonCDFInv a γ) < TauCeti.regularizedGamma a x :=
      hmono hpos hx hlt
    rw [poissonCDFInv, TauCeti.regularizedGamma_inverseRegularizedGamma ha h1] at hstr
    linarith

/-- Equivalence `Q⁻¹(a, γ) ≤ x ↔ Q(a, x) ≤ γ` for `a > 0` and `γ ∈ (0, 1)`. -/
theorem poissonCDFInv_le_iff {a γ x : ℝ} (ha : 0 < a) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    poissonCDFInv a γ ≤ x ↔ poissonCDF a x ≤ γ := by
  have h1 : 1 - γ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [poissonCDF, poissonCDFInv, TauCeti.inverseRegularizedGamma_le_iff ha h1]
  constructor <;> intro h <;> linarith

/-- Strict antitone property of `Q(a, ·)` on `[0, ∞)` for `a > 0`. -/
theorem strictAntiOn_poissonCDF {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (poissonCDF a) (Ici 0) := by
  intro x hx y hy hxy
  rw [poissonCDF, poissonCDF]
  linarith [TauCeti.strictMonoOn_regularizedGamma ha hx hy hxy]

/-! ### Bin load distributions, viability, and optimal bin count -/

/-- The exact distribution of the total load `∑_{i ∈ bin} X_i` of independent scaled Bernoulli
items in `bin`, defined by iterated measure convolution. -/
noncomputable def binLaw : List BernoulliItem → Measure ℝ
  | [] => Measure.dirac 0
  | x :: xs => x.law ∗ binLaw xs

@[simp]
theorem binLaw_nil : binLaw [] = Measure.dirac 0 := by rfl

@[simp]
theorem binLaw_cons (x : BernoulliItem) (xs : List BernoulliItem) :
    binLaw (x :: xs) = x.law ∗ binLaw xs := by rfl

instance instIsProbabilityMeasure_binLaw : (bin : List BernoulliItem) →
    IsProbabilityMeasure (binLaw bin)
  | [] => by rw [binLaw_nil]; infer_instance
  | x :: xs => by
    have : IsProbabilityMeasure (binLaw xs) := instIsProbabilityMeasure_binLaw xs
    rw [binLaw_cons]
    infer_instance

/-- Convolution of two bins corresponds to concatenation. -/
theorem binLaw_append (b₁ b₂ : List BernoulliItem) :
    binLaw (b₁ ++ b₂) = binLaw b₁ ∗ binLaw b₂ := by
  induction b₁ with
  | nil => simp [binLaw, Measure.dirac_zero_conv]
  | cons x xs ih =>
    simp only [List.cons_append, binLaw_cons, ih, Measure.conv_assoc]

/-- The bin load distribution is invariant under permuting the items in the bin. -/
theorem binLaw_perm {b₁ b₂ : List BernoulliItem} (h : b₁.Perm b₂) :
    binLaw b₁ = binLaw b₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [binLaw_cons, ih]
  | swap x y l =>
    simp only [binLaw_cons, ← Measure.conv_assoc]
    rw [Measure.conv_comm y.law x.law]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The law of a singleton bin is the law of its item. -/
theorem binLaw_singleton (x : BernoulliItem) : binLaw [x] = x.law := by
  simp [binLaw, Measure.conv_dirac_zero]

/-- The overflow probability `P(∑_{i ∈ bin} X_i > 1)` of a bin of independent Bernoulli items. -/
noncomputable def overflowProb (bin : List BernoulliItem) : ℝ :=
  (binLaw bin).real (Ioi 1)

/-- A bin is viable for maximal overflow probability `α` if `P(∑_{i ∈ bin} X_i > 1) ≤ α`. -/
def IsViableBin (α : ℝ) (bin : List BernoulliItem) : Prop :=
  overflowProb bin ≤ α

/-- Overflow probability equals `(binLaw bin).real (Ioi 1)`. -/
theorem overflowProb_eq (bin : List BernoulliItem) :
    overflowProb bin = (binLaw bin).real (Ioi 1) := by rfl

/-- Characterization of bin viability. -/
theorem isViableBin_iff (α : ℝ) (bin : List BernoulliItem) :
    IsViableBin α bin ↔ overflowProb bin ≤ α := by rfl

/-- A packing of `items` into `bins` is viable for `α` if the bins partition `items` (up to
permutation) and every bin has overflow probability at most `α`. -/
structure IsViablePacking (α : ℝ) (items : List BernoulliItem)
    (bins : List (List BernoulliItem)) : Prop where
  /-- The flattened bins form a permutation of the input items. -/
  perm : bins.flatten.Perm items
  /-- Every bin has overflow probability at most `α`. -/
  viable : ∀ b ∈ bins, IsViableBin α b

/-- The empty bin has zero overflow probability. -/
@[simp]
theorem overflowProb_nil : overflowProb [] = 0 := by
  simp [overflowProb, binLaw_nil, Measure.real, Measure.dirac_apply' _ measurableSet_Ioi]

/-- A singleton bin of any `BernoulliItem` has zero overflow probability since `x.s ≤ 1`. -/
@[simp]
theorem overflowProb_singleton (x : BernoulliItem) : overflowProb [x] = 0 := by
  rw [overflowProb, binLaw_singleton, BernoulliItem.law, scaledBernoulliLaw]
  have hs : x.s ∉ Ioi (1 : ℝ) := not_lt.mpr x.hs_le
  have h0 : (0 : ℝ) ∉ Ioi (1 : ℝ) := by norm_num
  rw [ProbabilityTheory.bernoulliMeasure_real_apply x.prob measurableSet_Ioi]
  simp [hs, h0]

/-- Overflow probability is invariant under permuting the items in a bin. -/
theorem overflowProb_perm {b₁ b₂ : List BernoulliItem} (h : b₁.Perm b₂) :
    overflowProb b₁ = overflowProb b₂ := by
  rw [overflowProb, overflowProb, binLaw_perm h]

/-- Every singleton bin is viable whenever `0 ≤ α`. -/
theorem isViableBin_singleton {α : ℝ} (hα : 0 ≤ α) (x : BernoulliItem) :
    IsViableBin α [x] := by
  rw [IsViableBin, overflowProb_singleton]
  exact hα

/-- Packing each item into its own singleton bin is always viable for `0 ≤ α`. -/
theorem isViablePacking_singletons {α : ℝ} (hα : 0 ≤ α) (items : List BernoulliItem) :
    IsViablePacking α items (items.map fun x ↦ [x]) where
  perm := by
    have : (items.map fun x ↦ [x]).flatten = items := by
      induction items with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rw [this]
  viable := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨x, _, rfl⟩
    exact isViableBin_singleton hα x

/-- The optimal (minimal) number of bins in a viable packing of `items` for overflow bound `α`. -/
noncomputable def optBins (α : ℝ) (items : List BernoulliItem) : ℕ :=
  sInf {m : ℕ | ∃ bins, IsViablePacking α items bins ∧ bins.length = m}

/-- Every viable packing uses at least `optBins α items` bins. -/
theorem optBins_le_length {α : ℝ} {items : List BernoulliItem} {bins : List (List BernoulliItem)}
    (h : IsViablePacking α items bins) :
    optBins α items ≤ bins.length :=
  Nat.sInf_le ⟨bins, h, rfl⟩

/-- There exists a viable packing achieving `optBins α items` bins whenever `0 ≤ α`. -/
theorem exists_opt_viablePacking {α : ℝ} (hα : 0 ≤ α) (items : List BernoulliItem) :
    ∃ bins, IsViablePacking α items bins ∧ bins.length = optBins α items := by
  have hne : {m : ℕ | ∃ bins, IsViablePacking α items bins ∧ bins.length = m}.Nonempty :=
    ⟨items.length, items.map fun x ↦ [x], isViablePacking_singletons hα items, by simp⟩
  exact Nat.sInf_mem hne

/-- Bridge to an arbitrary probability space: if `X_0, …, X_{m-1}` are independent random
variables with `X_i ~ Ber(p_i, s_i)`, then their sum has law `binLaw bin`. -/
theorem hasLaw_sum_binLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (bin : List BernoulliItem) (X : Fin bin.length → Ω → ℝ)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin bin.length, HasLaw (X i) (bin[i]).law P) :
    HasLaw (fun ω ↦ ∑ i : Fin bin.length, X i ω) (binLaw bin) P := by
  induction bin with
  | nil =>
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, binLaw_nil]
    exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  | cons x xs ih =>
    have hX0 : HasLaw (X 0) x.law P := by simpa using hlaw 0
    have htail_indep : iIndepFun (fun i : Fin xs.length ↦ X i.succ) P :=
      hindep.precomp (Fin.succ_injective _)
    have htail_law : ∀ i : Fin xs.length, HasLaw (X i.succ) (xs[i]).law P :=
      fun i ↦ by simpa using hlaw i.succ
    have hsum_tail : HasLaw (fun ω ↦ ∑ i : Fin xs.length, X i.succ ω) (binLaw xs) P :=
      ih (fun i ↦ X i.succ) htail_indep htail_law
    have hindep_head_tail : IndepFun (X 0) (fun ω ↦ ∑ i : Fin xs.length, X i.succ ω) P := by
      have hnotmem : (0 : Fin (xs.length + 1)) ∉ (Finset.univ.erase 0) :=
        Finset.notMem_erase 0 Finset.univ
      have hsum_eq : (fun ω ↦ ∑ i : Fin xs.length, X i.succ ω) =
          (∑ i ∈ Finset.univ.erase (0 : Fin (xs.length + 1)), X i) := by
        funext ω
        rw [Finset.sum_apply]
        have h1 : ∑ i : Fin (xs.length + 1), X i ω =
            X 0 ω + ∑ i ∈ Finset.univ.erase (0 : Fin (xs.length + 1)), X i ω :=
          (Finset.add_sum_erase Finset.univ (fun i ↦ X i ω) (Finset.mem_univ 0)).symm
        rw [Fin.sum_univ_succ] at h1
        linarith
      rw [hsum_eq]
      exact (ProbabilityTheory.iIndepFun.indepFun_finsetSum_of_notMem₀ hindep
        (fun i ↦ (hlaw i).aemeasurable) hnotmem).symm
    have hconv := hindep_head_tail.hasLaw_add hX0 hsum_tail
    have hfun : (fun ω ↦ ∑ i : Fin (x :: xs).length, X i ω) =
        X 0 + (fun ω ↦ ∑ i : Fin xs.length, X i.succ ω) := by
      funext ω
      exact Fin.sum_univ_succ (fun i ↦ X i ω)
    rw [hfun, binLaw_cons]
    exact hconv

/-! ### Online Any-Fit bin packing interfaces -/

/-- A deterministic online Any-Fit algorithm packing weighted items `(a, w) : ι × ℝ` into
unit-capacity bins. It opens a new bin only when no already-open bin can accommodate `w`. -/
structure RealAnyFitPacker (ι : Type*) where
  /-- Online step function taking history, current bins, and arriving weighted item. -/
  step : List (ι × ℝ) → List (List (ι × ℝ)) → ι × ℝ → List (List (ι × ℝ))
  /-- Any-Fit specification: either inserts into an open bin with weight sum `+ w ≤ 1`,
  or (when every open bin would exceed `1`) opens a new singleton bin. -/
  step_spec : ∀ (hist : List (ι × ℝ)) (bins : List (List (ι × ℝ))) (item : ι × ℝ),
    (∃ (k : ℕ) (hk : k < bins.length),
      (bins[k].map Prod.snd).sum + item.2 ≤ 1 ∧
      step hist bins item = bins.set k (bins[k] ++ [item])) ∨
    ((∀ b ∈ bins, 1 < (b.map Prod.snd).sum + item.2) ∧
      step hist bins item = bins ++ [[item]])

/-- Run a `RealAnyFitPacker` starting from an initial history and bin list. -/
def RealAnyFitPacker.runFrom {ι : Type*} (A : RealAnyFitPacker ι) :
    List (ι × ℝ) → List (List (ι × ℝ)) → List (ι × ℝ) → List (List (ι × ℝ))
  | _, bins, [] => bins
  | hist, bins, x :: xs => A.runFrom (hist ++ [x]) (A.step hist bins x) xs

/-- Run a `RealAnyFitPacker` on a sequence of weighted items starting from no bins. -/
def RealAnyFitPacker.run {ι : Type*} (A : RealAnyFitPacker ι) (l : List (ι × ℝ)) :
    List (List (ι × ℝ)) :=
  A.runFrom [] [] l

/-- First-Fit insertion into a list of weighted bins of capacity `1`. -/
noncomputable def firstFitRealInsert {ι : Type*} (item : ι × ℝ) :
    List (List (ι × ℝ)) → List (List (ι × ℝ))
  | [] => [[item]]
  | b :: bs =>
    let _ := Classical.dec ((b.map Prod.snd).sum + item.2 ≤ 1)
    if (b.map Prod.snd).sum + item.2 ≤ 1 then
      (b ++ [item]) :: bs
    else
      b :: firstFitRealInsert item bs

private theorem firstFitRealInsert_spec {ι : Type*} (bins : List (List (ι × ℝ))) (item : ι × ℝ) :
    (∃ (k : ℕ) (hk : k < bins.length),
      (bins[k].map Prod.snd).sum + item.2 ≤ 1 ∧
      firstFitRealInsert item bins = bins.set k (bins[k] ++ [item])) ∨
    ((∀ b ∈ bins, 1 < (b.map Prod.snd).sum + item.2) ∧
      firstFitRealInsert item bins = bins ++ [[item]]) := by
  classical
  induction bins with
  | nil =>
    right
    exact ⟨by simp, by simp [firstFitRealInsert]⟩
  | cons b bs ih =>
    unfold firstFitRealInsert
    by_cases h : (b.map Prod.snd).sum + item.2 ≤ 1
    · left
      refine ⟨0, Nat.zero_lt_succ _, h, ?_⟩
      simp [h]
    · simp only [h, ↓reduceIte]
      rcases ih with ⟨k, hk, hle, heq⟩ | ⟨hall, heq⟩
      · left
        refine ⟨k + 1, Nat.succ_lt_succ hk, hle, ?_⟩
        simp [heq]
      · right
        refine ⟨?_, by simp [heq]⟩
        intro b' hb'
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact lt_of_not_ge h
        · exact hall b' hb'

/-- Concrete First-Fit instance of `RealAnyFitPacker`. -/
noncomputable def firstFitReal (ι : Type*) : RealAnyFitPacker ι where
  step := fun _ bins item ↦ firstFitRealInsert item bins
  step_spec := fun _ bins item ↦ firstFitRealInsert_spec bins item

private theorem perm_flatten_set_append {α : Type*} (bins : List (List α)) (k : ℕ)
    (hk : k < bins.length) (x : α) :
    (bins.set k (bins[k] ++ [x])).flatten.Perm (bins.flatten ++ [x]) := by
  induction bins generalizing k with
  | nil => cases hk
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, List.flatten_cons, List.append_assoc]
      exact List.Perm.append_left b List.perm_append_comm
    | succ k =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, List.flatten_cons, List.append_assoc]
      exact List.Perm.append_left b (ih k (Nat.lt_of_succ_lt_succ hk))

private theorem perm_flatten_step {ι : Type*} (A : RealAnyFitPacker ι)
    (hist : List (ι × ℝ)) (bins : List (List (ι × ℝ))) (item : ι × ℝ) :
    (A.step hist bins item).flatten.Perm (bins.flatten ++ [item]) := by
  rcases A.step_spec hist bins item with ⟨k, hk, _, heq⟩ | ⟨_, heq⟩
  · rw [heq]
    exact perm_flatten_set_append bins k hk item
  · rw [heq]
    simp

/-- `RealAnyFitPacker.run` produces a permutation of the input list. -/
theorem RealAnyFitPacker.perm_flatten_run {ι : Type*} (A : RealAnyFitPacker ι)
    (l : List (ι × ℝ)) :
    (A.run l).flatten.Perm l := by
  have aux : ∀ hist bins l, (A.runFrom hist bins l).flatten.Perm (bins.flatten ++ l) := by
    intro hist bins l
    induction l generalizing hist bins with
    | nil => simp [RealAnyFitPacker.runFrom]
    | cons x xs ih =>
      simp only [RealAnyFitPacker.runFrom]
      refine (ih _ _).trans ?_
      have hstep := perm_flatten_step A hist bins x
      simpa [List.append_assoc] using hstep.append_right xs
  simpa [RealAnyFitPacker.run] using aux [] [] l

private theorem pairwise_step {ι : Type*} (A : RealAnyFitPacker ι)
    {hist : List (ι × ℝ)} {bins : List (List (ι × ℝ))} {item : ι × ℝ}
    (hitem : 0 ≤ item.2)
    (hpw : bins.Pairwise (fun b₁ b₂ ↦ 1 < (b₁.map Prod.snd).sum + (b₂.map Prod.snd).sum)) :
    (A.step hist bins item).Pairwise
      (fun b₁ b₂ ↦ 1 < (b₁.map Prod.snd).sum + (b₂.map Prod.snd).sum) := by
  rcases A.step_spec hist bins item with ⟨k, hk, _, heq⟩ | ⟨hall, heq⟩
  · rw [heq, List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_set] at hi hj
    have horig := (List.pairwise_iff_getElem.mp hpw) i j hi hj hij
    have hge : ∀ r (hr : r < bins.length)
        (hr' : r < (bins.set k (bins[k] ++ [item])).length),
        (bins[r].map Prod.snd).sum ≤
          ((bins.set k (bins[k] ++ [item]))[r].map Prod.snd).sum := by
      intro r hr hr'
      by_cases hrk : r = k
      · subst hrk
        simp [hitem]
      · simp [List.getElem_set_ne (Ne.symm hrk)]
    have hi' : i < (bins.set k (bins[k] ++ [item])).length := by simpa using hi
    have hj' : j < (bins.set k (bins[k] ++ [item])).length := by simpa using hj
    linarith [hge i hi hi', hge j hj hj']
  · rw [heq, List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro b₁ hb₁ b₂ hb₂
    rcases List.mem_singleton.mp hb₂ with rfl
    simpa using hall b₁ hb₁

/-- For nonnegative weights, any two distinct bins produced by a `RealAnyFitPacker` have
combined weight strictly greater than `1`. -/
theorem RealAnyFitPacker.pairwise_sum_gt_one {ι : Type*} (A : RealAnyFitPacker ι)
    {l : List (ι × ℝ)} (hl : ∀ x ∈ l, 0 ≤ x.2) :
    (A.run l).Pairwise (fun b₁ b₂ ↦ 1 < (b₁.map Prod.snd).sum + (b₂.map Prod.snd).sum) := by
  have aux : ∀ hist bins l, (∀ x ∈ l, 0 ≤ x.2) →
      bins.Pairwise (fun b₁ b₂ ↦ 1 < (b₁.map Prod.snd).sum + (b₂.map Prod.snd).sum) →
      (A.runFrom hist bins l).Pairwise
        (fun b₁ b₂ ↦ 1 < (b₁.map Prod.snd).sum + (b₂.map Prod.snd).sum) := by
    intro hist bins l hl hpw
    induction l generalizing hist bins with
    | nil => exact hpw
    | cons x xs ih =>
      exact ih _ _ (fun y hy ↦ hl y (List.mem_cons_of_mem x hy))
        (pairwise_step A (hl x List.mem_cons_self) hpw)
  exact aux [] [] l hl List.Pairwise.nil

/-- Every bin produced by `RealAnyFitPacker.run` is either a singleton or has weight sum `≤ 1`. -/
theorem RealAnyFitPacker.bin_singleton_or_sum_le_one {ι : Type*} (A : RealAnyFitPacker ι)
    (l : List (ι × ℝ)) :
    ∀ b ∈ A.run l, b.length = 1 ∨ (b.map Prod.snd).sum ≤ 1 := by
  have aux : ∀ hist bins l,
      (∀ b ∈ bins, b.length = 1 ∨ (b.map Prod.snd).sum ≤ 1) →
      ∀ b ∈ A.runFrom hist bins l, b.length = 1 ∨ (b.map Prod.snd).sum ≤ 1 := by
    intro hist bins l hbins
    induction l generalizing hist bins with
    | nil => exact hbins
    | cons x xs ih =>
      refine ih _ _ (fun b hb ↦ ?_)
      rcases A.step_spec hist bins x with ⟨k, hk, hle, heq⟩ | ⟨_, heq⟩
      · rw [heq] at hb
        rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
        rw [List.length_set] at hi
        by_cases hik : i = k
        · subst hik
          right
          simpa using hle
        · rw [List.getElem_set_ne (Ne.symm hik)]
          exact hbins _ (List.getElem_mem hi)
      · rw [heq] at hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hbins b hb
        · rcases List.mem_singleton.mp hb with rfl
          left
          rfl
  exact aux [] [] l (by simp)

/-- If every item weight is at most `1`, then every bin produced by `RealAnyFitPacker.run` has
weight sum at most `1`. -/
theorem RealAnyFitPacker.bin_sum_le_one {ι : Type*} (A : RealAnyFitPacker ι)
    {l : List (ι × ℝ)} (hl : ∀ x ∈ l, x.2 ≤ 1) :
    ∀ b ∈ A.run l, (b.map Prod.snd).sum ≤ 1 := by
  intro b hb
  rcases A.bin_singleton_or_sum_le_one l b hb with hlen | hle
  · rcases List.length_eq_one_iff.mp hlen with ⟨x, rfl⟩
    have hxmem : x ∈ l := (A.perm_flatten_run l).subset (List.mem_flatten.mpr ⟨[x], hb, by simp⟩)
    simpa using hl x hxmem
  · exact hle

/-- Every bin produced by `RealAnyFitPacker.run` is nonempty. -/
theorem RealAnyFitPacker.bin_ne_nil {ι : Type*} (A : RealAnyFitPacker ι) (l : List (ι × ℝ)) :
    ∀ b ∈ A.run l, b ≠ [] := by
  have aux : ∀ hist bins l, (∀ b ∈ bins, b ≠ []) →
      ∀ b ∈ A.runFrom hist bins l, b ≠ [] := by
    intro hist bins l hbins
    induction l generalizing hist bins with
    | nil => exact hbins
    | cons x xs ih =>
      refine ih _ _ (fun b hb ↦ ?_)
      rcases A.step_spec hist bins x with ⟨k, hk, _, heq⟩ | ⟨_, heq⟩
      · rw [heq] at hb
        rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
        rw [List.length_set] at hi
        by_cases hik : i = k
        · subst hik
          simp
        · rw [List.getElem_set_ne (Ne.symm hik)]
          exact hbins _ (List.getElem_mem hi)
      · rw [heq] at hb
        rcases List.mem_append.mp hb with hb | hb
        · exact hbins b hb
        · rcases List.mem_singleton.mp hb with rfl
          simp
  exact aux [] [] l (by simp)

/-- An online Any-Fit algorithm for Stochastic Bin Packing of scaled Bernoulli items
(Sections 3 and 7): opens a new bin only when the arriving item cannot be added viably
to any already-open bin. -/
structure StochasticAnyFitPacker (α : ℝ) where
  /-- Online step function taking history, current bins, and arriving item. -/
  step : List BernoulliItem → List (List BernoulliItem) → BernoulliItem → List (List BernoulliItem)
  /-- Any-Fit specification for stochastic viability. -/
  step_spec : ∀ (hist : List BernoulliItem) (bins : List (List BernoulliItem))
      (item : BernoulliItem),
    (∃ (k : ℕ) (hk : k < bins.length),
      IsViableBin α (bins[k] ++ [item]) ∧
      step hist bins item = bins.set k (bins[k] ++ [item])) ∨
    ((∀ b ∈ bins, ¬ IsViableBin α (b ++ [item])) ∧
      step hist bins item = bins ++ [[item]])

/-- Run a `StochasticAnyFitPacker` starting from an initial history and bin list. -/
def StochasticAnyFitPacker.runFrom {α : ℝ} (A : StochasticAnyFitPacker α) :
    List BernoulliItem → List (List BernoulliItem) → List BernoulliItem →
    List (List BernoulliItem)
  | _, bins, [] => bins
  | hist, bins, x :: xs => A.runFrom (hist ++ [x]) (A.step hist bins x) xs

/-- Run a `StochasticAnyFitPacker` on a sequence of items starting from no bins. -/
def StochasticAnyFitPacker.run {α : ℝ} (A : StochasticAnyFitPacker α)
    (items : List BernoulliItem) : List (List BernoulliItem) :=
  A.runFrom [] [] items

@[simp]
theorem StochasticAnyFitPacker.runFrom_nil {α : ℝ} (A : StochasticAnyFitPacker α)
    (hist : List BernoulliItem) (bins : List (List BernoulliItem)) :
    A.runFrom hist bins [] = bins := by rfl

@[simp]
theorem StochasticAnyFitPacker.runFrom_cons {α : ℝ} (A : StochasticAnyFitPacker α)
    (hist : List BernoulliItem) (bins : List (List BernoulliItem))
    (x : BernoulliItem) (xs : List BernoulliItem) :
    A.runFrom hist bins (x :: xs) = A.runFrom (hist ++ [x]) (A.step hist bins x) xs := by rfl

theorem StochasticAnyFitPacker.run_eq {α : ℝ} (A : StochasticAnyFitPacker α)
    (items : List BernoulliItem) :
    A.run items = A.runFrom [] [] items := by rfl

/-- First-Fit insertion for stochastic bin packing with overflow threshold `α`. -/
noncomputable def firstFitStochasticInsert (α : ℝ) (item : BernoulliItem) :
    List (List BernoulliItem) → List (List BernoulliItem)
  | [] => [[item]]
  | b :: bs =>
    let _ := Classical.dec (IsViableBin α (b ++ [item]))
    if IsViableBin α (b ++ [item]) then
      (b ++ [item]) :: bs
    else
      b :: firstFitStochasticInsert α item bs

private theorem firstFitStochasticInsert_spec (α : ℝ) (bins : List (List BernoulliItem))
    (item : BernoulliItem) :
    (∃ (k : ℕ) (hk : k < bins.length),
      IsViableBin α (bins[k] ++ [item]) ∧
      firstFitStochasticInsert α item bins = bins.set k (bins[k] ++ [item])) ∨
    ((∀ b ∈ bins, ¬ IsViableBin α (b ++ [item])) ∧
      firstFitStochasticInsert α item bins = bins ++ [[item]]) := by
  classical
  induction bins with
  | nil =>
    right
    exact ⟨by simp, by simp [firstFitStochasticInsert]⟩
  | cons b bs ih =>
    unfold firstFitStochasticInsert
    by_cases h : IsViableBin α (b ++ [item])
    · left
      refine ⟨0, Nat.zero_lt_succ _, h, ?_⟩
      simp [h]
    · simp only [h, ↓reduceIte]
      rcases ih with ⟨k, hk, hv, heq⟩ | ⟨hall, heq⟩
      · left
        refine ⟨k + 1, Nat.succ_lt_succ hk, hv, ?_⟩
        simp [heq]
      · right
        refine ⟨?_, by simp [heq]⟩
        intro b' hb'
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact h
        · exact hall b' hb'

/-- Concrete First-Fit instance of `StochasticAnyFitPacker`. -/
noncomputable def firstFitStochastic (α : ℝ) : StochasticAnyFitPacker α where
  step := fun _ bins item ↦ firstFitStochasticInsert α item bins
  step_spec := fun _ bins item ↦ firstFitStochasticInsert_spec α bins item

/-- Every `StochasticAnyFitPacker` produces a viable packing whenever `0 ≤ α`. -/
theorem StochasticAnyFitPacker.isViablePacking_run {α : ℝ} (hα : 0 ≤ α)
    (A : StochasticAnyFitPacker α) (items : List BernoulliItem) :
    IsViablePacking α items (A.run items) := by
  have aux : ∀ hist bins l, (∀ b ∈ bins, IsViableBin α b) →
      (A.runFrom hist bins l).flatten.Perm (bins.flatten ++ l) ∧
      ∀ b ∈ A.runFrom hist bins l, IsViableBin α b := by
    intro hist bins l hbins
    induction l generalizing hist bins with
    | nil => exact ⟨by simp [StochasticAnyFitPacker.runFrom], hbins⟩
    | cons x xs ih =>
      simp only [StochasticAnyFitPacker.runFrom]
      have hstep_perm : (A.step hist bins x).flatten.Perm (bins.flatten ++ [x]) := by
        rcases A.step_spec hist bins x with ⟨k, hk, _, heq⟩ | ⟨_, heq⟩
        · rw [heq]; exact perm_flatten_set_append bins k hk x
        · rw [heq]; simp
      have hstep_viable : ∀ b ∈ A.step hist bins x, IsViableBin α b := by
        intro b hb
        rcases A.step_spec hist bins x with ⟨k, hk, hv, heq⟩ | ⟨_, heq⟩
        · rw [heq] at hb
          rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
          rw [List.length_set] at hi
          by_cases hik : i = k
          · subst hik; simpa using hv
          · rw [List.getElem_set_ne (Ne.symm hik)]
            exact hbins _ (List.getElem_mem hi)
        · rw [heq] at hb
          rcases List.mem_append.mp hb with hb | hb
          · exact hbins b hb
          · rcases List.mem_singleton.mp hb with rfl
            exact isViableBin_singleton hα x
      obtain ⟨hperm, hviab⟩ := ih _ _ hstep_viable
      refine ⟨hperm.trans ?_, hviab⟩
      simpa [List.append_assoc] using hstep_perm.append_right xs
  obtain ⟨hperm, hviab⟩ := aux [] [] items (by simp)
  exact ⟨by simpa [StochasticAnyFitPacker.run] using hperm, hviab⟩

/-! ### RPAP parameters and Algorithm 1 -/

/-- Parameter bundle `(α, s_max, p_max, s_min)` for RPAP (Sections 3–4 of `arXiv:2308.13512`). -/
@[ext]
structure RPAPParams where
  /-- Maximal allowed bin overflow probability `α ∈ (0, 1/2]`. -/
  α : ℝ
  /-- Maximal item size `s_max ∈ (0, 1]`. -/
  sMax : ℝ
  /-- Probability threshold `p_max ∈ (0, 1)` separating confident items from minor/standard. -/
  pMax : ℝ
  /-- Size threshold `s_min ∈ (0, s_max)` separating minor items from standard items. -/
  sMin : ℝ
  /-- Positivity of `α`. -/
  hα_pos : 0 < α
  /-- Standing assumption `α ≤ 1/2`. -/
  hα_le : α ≤ 1 / 2
  /-- Positivity of `s_max`. -/
  hsMax_pos : 0 < sMax
  /-- Upper bound `s_max ≤ 1`. -/
  hsMax_le : sMax ≤ 1
  /-- Positivity of `p_max`. -/
  hpMax_pos : 0 < pMax
  /-- Strict upper bound `p_max < 1`. -/
  hpMax_lt : pMax < 1
  /-- Positivity of `s_min`. -/
  hsMin_pos : 0 < sMin
  /-- Strict upper bound `s_min < s_max`. -/
  hsMin_lt : sMin < sMax

namespace RPAPParams

/-- Minimum standard subgroup index `k_min = ⌊1 / s_max⌋` (Algorithm 1, line 3). -/
noncomputable def kMin (P : RPAPParams) : ℕ :=
  ⌊1 / P.sMax⌋₊

/-- Maximum standard subgroup index `k_max = ⌈1 / s_min⌉ - 1` (Algorithm 1, line 4). -/
noncomputable def kMax (P : RPAPParams) : ℕ :=
  ⌈1 / P.sMin⌉₊ - 1

/-- Poisson bin capacity `λ_k = Q⁻¹(k + 1, 1 - α)` for standard subgroup `k`
(Algorithm 1, line 6). -/
noncomputable def lambdaK (P : RPAPParams) (k : ℕ) : ℝ :=
  poissonCDFInv ((k : ℝ) + 1) (1 - P.α)

/-- Expected-load threshold `μ_0 = (2α + s_min - √(s_min² + 4α s_min)) / (2α)` for minor items
(Algorithm 1, line 8). -/
noncomputable def mu0 (P : RPAPParams) : ℝ :=
  (2 * P.α + P.sMin - Real.sqrt (P.sMin ^ 2 + 4 * P.α * P.sMin)) / (2 * P.α)

/-- Normalized minimum Poisson capacity
`λ_min = (1 / (⌊1 / s_max⌋ + 1)) * Q⁻¹(⌊1 / s_max⌋ + 1, 1 - α)` (Corollary 1, Eq. 2). -/
noncomputable def lambdaMin (P : RPAPParams) : ℝ :=
  P.lambdaK P.kMin / ((P.kMin : ℝ) + 1)

/-- Lower bound `μ_min = (1/2) * min(p_max, μ_0, (1 - p_max) * λ_min)` on multi-bin subgroup
average expected load (Corollary 1, Eq. 1). -/
noncomputable def muMin (P : RPAPParams) : ℝ :=
  (1 / 2 : ℝ) * min P.pMax (min P.mu0 ((1 - P.pMax) * P.lambdaMin))

/-- The asymptotic approximation constant `C = (1 + α) / ((1 - α) * μ_min)` (Theorem 1). -/
noncomputable def approxConst (P : RPAPParams) : ℝ :=
  (1 + P.α) / ((1 - P.α) * P.muMin)

/-- Formula for `kMin`. -/
theorem kMin_eq (P : RPAPParams) : P.kMin = ⌊1 / P.sMax⌋₊ := by rfl

/-- Formula for `kMax`. -/
theorem kMax_eq (P : RPAPParams) : P.kMax = ⌈1 / P.sMin⌉₊ - 1 := by rfl

/-- Formula for `lambdaK`. -/
theorem lambdaK_eq (P : RPAPParams) (k : ℕ) :
    P.lambdaK k = poissonCDFInv ((k : ℝ) + 1) (1 - P.α) := by rfl

/-- Formula for `mu0`. -/
theorem mu0_eq (P : RPAPParams) :
    P.mu0 = (2 * P.α + P.sMin - Real.sqrt (P.sMin ^ 2 + 4 * P.α * P.sMin)) / (2 * P.α) := by rfl

/-- Formula for `lambdaMin`. -/
theorem lambdaMin_eq (P : RPAPParams) :
    P.lambdaMin = P.lambdaK P.kMin / ((P.kMin : ℝ) + 1) := by rfl

/-- Formula for `muMin`. -/
theorem muMin_eq (P : RPAPParams) :
    P.muMin = (1 / 2 : ℝ) * min P.pMax (min P.mu0 ((1 - P.pMax) * P.lambdaMin)) := by rfl

/-- Formula for `approxConst`. -/
theorem approxConst_eq (P : RPAPParams) :
    P.approxConst = (1 + P.α) / ((1 - P.α) * P.muMin) := by rfl

/-- `k_min ≥ 1` because `0 < s_max ≤ 1`. -/
theorem kMin_pos (P : RPAPParams) : 1 ≤ P.kMin := by
  rw [kMin, Nat.one_le_floor_iff]
  exact (one_le_div P.hsMax_pos).mpr P.hsMax_le

/-- `k_min ≤ k_max` because `0 < s_min < s_max ≤ 1`. -/
theorem kMin_le_kMax (P : RPAPParams) : P.kMin ≤ P.kMax := by
  rw [kMin, kMax]
  have hlt : 1 / P.sMax < 1 / P.sMin := one_div_lt_one_div_of_lt P.hsMin_pos P.hsMin_lt
  have hfloor : (⌊1 / P.sMax⌋₊ : ℝ) ≤ 1 / P.sMax :=
    Nat.floor_le (div_nonneg zero_le_one P.hsMax_pos.le)
  have hceil : 1 / P.sMin ≤ (⌈1 / P.sMin⌉₊ : ℝ) := Nat.le_ceil _
  have hnat : ⌊1 / P.sMax⌋₊ < ⌈1 / P.sMin⌉₊ := by
    exact_mod_cast (hfloor.trans_lt (hlt.trans_le hceil))
  omega

/-- Positivity of `λ_k = Q⁻¹(k + 1, 1 - α)`. -/
theorem lambdaK_pos (P : RPAPParams) (k : ℕ) : 0 < P.lambdaK k :=
  poissonCDFInv_pos (by positivity) (by linarith [P.hα_le]) (by linarith [P.hα_pos])

/-- Positivity of `λ_min`. -/
theorem lambdaMin_pos (P : RPAPParams) : 0 < P.lambdaMin :=
  div_pos (P.lambdaK_pos P.kMin) (by positivity)

/-- Positivity of `μ_0`. -/
theorem mu0_pos (P : RPAPParams) : 0 < P.mu0 := by
  rw [mu0]
  have hα : 0 < 2 * P.α := by linarith [P.hα_pos]
  apply div_pos _ hα
  have hsq : P.sMin ^ 2 + 4 * P.α * P.sMin < (2 * P.α + P.sMin) ^ 2 := by
    nlinarith [P.hα_pos, P.hsMin_pos]
  have hrt : Real.sqrt (P.sMin ^ 2 + 4 * P.α * P.sMin) < 2 * P.α + P.sMin := by
    rw [Real.sqrt_lt' (by linarith [P.hα_pos, P.hsMin_pos])]
    exact hsq
  linarith

/-- Strict upper bound `μ_0 < 1`. -/
theorem mu0_lt_one (P : RPAPParams) : P.mu0 < 1 := by
  rw [mu0, div_lt_one (by linarith [P.hα_pos])]
  have hlt : P.sMin < Real.sqrt (P.sMin ^ 2 + 4 * P.α * P.sMin) := by
    rw [Real.lt_sqrt (le_of_lt P.hsMin_pos)]
    nlinarith [P.hα_pos, P.hsMin_pos]
  linarith

/-- Characteristic quadratic identity `(1 - μ_0)^2 / μ_0 = s_min / α` (Section 5.1). -/
theorem mu0_characteristic_eq (P : RPAPParams) :
    (1 - P.mu0) ^ 2 / P.mu0 = P.sMin / P.α := by
  have hα : P.α ≠ 0 := ne_of_gt P.hα_pos
  have hμ : P.mu0 ≠ 0 := ne_of_gt P.mu0_pos
  have hrad_nonneg : 0 ≤ P.sMin ^ 2 + 4 * P.α * P.sMin := by
    nlinarith [P.hα_pos, P.hsMin_pos]
  set R := Real.sqrt (P.sMin ^ 2 + 4 * P.α * P.sMin)
  have hsq : R ^ 2 = P.sMin ^ 2 + 4 * P.α * P.sMin := Real.sq_sqrt hrad_nonneg
  have hmu : P.mu0 = (2 * P.α + P.sMin - R) / (2 * P.α) := rfl
  rw [div_eq_div_iff hμ hα, hmu]
  field_simp [hα]
  nlinarith [hsq]

/-- Positivity of `μ_min`. -/
theorem muMin_pos (P : RPAPParams) : 0 < P.muMin := by
  rw [muMin]
  refine mul_pos (by norm_num) (lt_min P.hpMax_pos (lt_min P.mu0_pos ?_))
  exact mul_pos (by linarith [P.hpMax_lt]) P.lambdaMin_pos

/-- Positivity of the approximation constant `C`. -/
theorem approxConst_pos (P : RPAPParams) : 0 < P.approxConst :=
  div_pos (by linarith [P.hα_pos]) (mul_pos (by linarith [P.hα_le]) P.muMin_pos)

/-- Predicate stating that all items in a list satisfy the standing size bound `s_i ≤ s_max`. -/
def ValidItems (P : RPAPParams) (items : List BernoulliItem) : Prop :=
  ∀ x ∈ items, x.s ≤ P.sMax

/-- Characterization of `ValidItems`. -/
theorem validItems_iff (P : RPAPParams) (items : List BernoulliItem) :
    P.ValidItems items ↔ ∀ x ∈ items, x.s ≤ P.sMax := by rfl

/-- Group classification for RPAP (Section 4): confident, minor, or standard subgroup `k`. -/
def isConfident (P : RPAPParams) (x : BernoulliItem) : Prop :=
  P.pMax < x.p

/-- Minor items satisfy `p ≤ p_max` and `s ≤ s_min`. -/
def isMinor (P : RPAPParams) (x : BernoulliItem) : Prop :=
  x.p ≤ P.pMax ∧ x.s ≤ P.sMin

/-- Standard items in subgroup `k` satisfy `p ≤ p_max`, `s_min < s`, and `⌊1 / s⌋ = k`. -/
def isStandardIn (P : RPAPParams) (k : ℕ) (x : BernoulliItem) : Prop :=
  x.p ≤ P.pMax ∧ P.sMin < x.s ∧ ⌊1 / x.s⌋₊ = k

/-- For a standard item with `s_min < x.s ≤ s_max`, its subgroup index `k = ⌊1 / x.s⌋` lies in
`[k_min, k_max]` and satisfies `1 / (k + 1) < x.s ≤ 1 / k`. -/
theorem standard_index_bounds (P : RPAPParams) {x : BernoulliItem}
    (hs_gt : P.sMin < x.s) (hs_le : x.s ≤ P.sMax) :
    P.kMin ≤ ⌊1 / x.s⌋₊ ∧ ⌊1 / x.s⌋₊ ≤ P.kMax ∧
      1 / ((⌊1 / x.s⌋₊ : ℝ) + 1) < x.s ∧ x.s ≤ 1 / (⌊1 / x.s⌋₊ : ℝ) := by
  have hkmin : P.kMin ≤ ⌊1 / x.s⌋₊ :=
    Nat.floor_mono (one_div_le_one_div_of_le x.hs_pos hs_le)
  have hkmax : ⌊1 / x.s⌋₊ ≤ P.kMax := by
    rw [kMax]
    have hlt : 1 / x.s < 1 / P.sMin := one_div_lt_one_div_of_lt P.hsMin_pos hs_gt
    have hfl : (⌊1 / x.s⌋₊ : ℝ) ≤ 1 / x.s := Nat.floor_le (div_nonneg zero_le_one x.hs_pos.le)
    have hce : 1 / P.sMin ≤ (⌈1 / P.sMin⌉₊ : ℝ) := Nat.le_ceil _
    have hnat : ⌊1 / x.s⌋₊ < ⌈1 / P.sMin⌉₊ := by
      exact_mod_cast (hfl.trans_lt (hlt.trans_le hce))
    omega
  have hk_pos : (0 : ℝ) < (⌊1 / x.s⌋₊ : ℝ) := by
    have : (1 : ℕ) ≤ ⌊1 / x.s⌋₊ := P.kMin_pos.trans hkmin
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  have hlt_inv : 1 / x.s < (⌊1 / x.s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / x.s)
  have hle_inv : (⌊1 / x.s⌋₊ : ℝ) ≤ 1 / x.s := Nat.floor_le (div_nonneg zero_le_one x.hs_pos.le)
  have hlower : 1 / ((⌊1 / x.s⌋₊ : ℝ) + 1) < x.s := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ x.hs_pos).mp hlt_inv
    linarith
  have hupper : x.s ≤ 1 / (⌊1 / x.s⌋₊ : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have h1 := (le_div_iff₀ x.hs_pos).mp hle_inv
    linarith
  exact ⟨hkmin, hkmax, hlower, hupper⟩

/-- The deterministic weight assigned by RPAP (Algorithm 1, lines 11, 13, 16) to an item:
`s` for confident items, `p * s / μ_0` for minor items, and `log(1 / (1 - p)) / λ_k` for
standard items with `k = ⌊1 / s⌋`. -/
noncomputable def itemWeight (P : RPAPParams) (x : BernoulliItem) : ℝ :=
  let _ := Classical.dec (P.pMax < x.p)
  let _ := Classical.dec (x.s ≤ P.sMin)
  if P.pMax < x.p then
    x.s
  else if x.s ≤ P.sMin then
    x.p * x.s / P.mu0
  else
    Real.log (1 / (1 - x.p)) / P.lambdaK ⌊1 / x.s⌋₊

/-- Every RPAP item weight is strictly positive. -/
theorem itemWeight_pos (P : RPAPParams) (x : BernoulliItem) : 0 < P.itemWeight x := by
  classical
  unfold itemWeight
  split_ifs with h1 h2
  · exact x.hs_pos
  · exact div_pos (mul_pos x.hp_pos x.hs_pos) P.mu0_pos
  · have hp_lt : x.p < 1 := lt_of_le_of_lt (not_lt.mp h1) P.hpMax_lt
    have hlog : 0 < Real.log (1 / (1 - x.p)) := by
      apply Real.log_pos
      rw [one_lt_div (by linarith)]
      linarith [x.hp_pos]
    exact div_pos hlog (P.lambdaK_pos _)

/-- The list of standard subgroup indices `[k_min, …, k_max]`. -/
noncomputable def standardIndices (P : RPAPParams) : List ℕ :=
  List.range' P.kMin (P.kMax - P.kMin + 1)

theorem mem_standardIndices_iff (P : RPAPParams) (k : ℕ) :
    k ∈ P.standardIndices ↔ P.kMin ≤ k ∧ k ≤ P.kMax := by
  simp only [standardIndices, List.mem_range']
  have hle := P.kMin_le_kMax
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨k - P.kMin, by omega, by omega⟩

theorem length_standardIndices (P : RPAPParams) :
    P.standardIndices.length = P.kMax - P.kMin + 1 := by
  simp [standardIndices]

/-- Filter the confident items from an input sequence (preserving order). -/
noncomputable def confidentItems (P : RPAPParams) (items : List BernoulliItem) :
    List BernoulliItem :=
  let _ := Classical.decPred P.isConfident
  items.filter (fun x ↦ decide (P.isConfident x))

/-- Filter the minor items from an input sequence (preserving order). -/
noncomputable def minorItems (P : RPAPParams) (items : List BernoulliItem) :
    List BernoulliItem :=
  let _ := Classical.decPred P.isMinor
  items.filter (fun x ↦ decide (P.isMinor x))

/-- Filter the standard items belonging to subgroup `k` from an input sequence. -/
noncomputable def standardItems (P : RPAPParams) (k : ℕ) (items : List BernoulliItem) :
    List BernoulliItem :=
  let _ := Classical.decPred (P.isStandardIn k)
  items.filter (fun x ↦ decide (P.isStandardIn k x))

/-- The structured output of RPAP (Algorithm 1): separate bin lists for confident items, minor
items, and each standard subgroup `k ∈ [k_min, k_max]`. -/
structure RPAPResult where
  /-- Bins holding confident items. -/
  confidentBins : List (List BernoulliItem)
  /-- Bins holding minor items. -/
  minorBins : List (List BernoulliItem)
  /-- Bins holding standard items for each subgroup index `k`. -/
  standardBins : ℕ → List (List BernoulliItem)

/-- Run a `RealAnyFitPacker` on a subgroup of items using a weight function, returning the
resulting bins of `BernoulliItem`s. -/
noncomputable def packSubgroup (A : RealAnyFitPacker BernoulliItem) (w : BernoulliItem → ℝ)
    (items : List BernoulliItem) : List (List BernoulliItem) :=
  (A.run (items.map fun x ↦ (x, w x))).map (List.map Prod.fst)

/-- Refined Poisson Approximation Packing (RPAP, Algorithm 1 of `arXiv:2308.13512`). -/
noncomputable def rpapPack (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    (items : List BernoulliItem) : RPAPResult where
  confidentBins := packSubgroup A (fun x ↦ x.s) (P.confidentItems items)
  minorBins := packSubgroup A (fun x ↦ x.p * x.s / P.mu0) (P.minorItems items)
  standardBins := fun k ↦
    packSubgroup A (fun x ↦ Real.log (1 / (1 - x.p)) / P.lambdaK k) (P.standardItems k items)

/-- The list of all subgroup bin lists returned by RPAP: confident, minor, and standard
subgroups `k_min, …, k_max`. -/
noncomputable def allSubgroups (P : RPAPParams) (res : RPAPResult) :
    List (List (List BernoulliItem)) :=
  res.confidentBins :: res.minorBins :: P.standardIndices.map res.standardBins

/-- All bins produced by RPAP concatenated into a single packing. -/
noncomputable def allBins (P : RPAPParams) (res : RPAPResult) : List (List BernoulliItem) :=
  (P.allSubgroups res).flatten

/-- RPAP produces exactly `k_max - k_min + 3` subgroups. -/
theorem length_allSubgroups (P : RPAPParams) (res : RPAPResult) :
    (P.allSubgroups res).length = P.kMax - P.kMin + 3 := by
  simp only [allSubgroups, List.length_cons, List.length_map, length_standardIndices]

/-- Every item in `ValidItems P items` belongs to a unique RPAP subgroup, so concatenating all
filtered subgroup lists is a permutation of `items`. -/
theorem perm_subgroups_items (P : RPAPParams) {items : List BernoulliItem}
    (hvalid : P.ValidItems items) :
    (P.confidentItems items ++ P.minorItems items ++
      (P.standardIndices.map fun k ↦ P.standardItems k items).flatten).Perm items := by
  classical
  induction items with
  | nil =>
    have hempty : (P.standardIndices.map fun k ↦ P.standardItems k []).flatten = [] := by
      simp [standardItems]
    simp [confidentItems, minorItems, hempty]
  | cons x xs ih =>
    have hxs : P.ValidItems xs := fun y hy ↦ hvalid y (List.mem_cons_of_mem x hy)
    have hx_le : x.s ≤ P.sMax := hvalid x List.mem_cons_self
    have ih' := ih hxs
    by_cases hconf : P.isConfident x
    · have hnotmin : ¬ P.isMinor x := fun h ↦ not_lt.mpr h.1 hconf
      have hnotstd : ∀ k, ¬ P.isStandardIn k x := fun k h ↦ not_lt.mpr h.1 hconf
      have hc : P.confidentItems (x :: xs) = x :: P.confidentItems xs := by
        simp [confidentItems, hconf]
      have hm : P.minorItems (x :: xs) = P.minorItems xs := by
        simp [minorItems, hnotmin]
      have hs : (P.standardIndices.map fun k ↦ P.standardItems k (x :: xs)) =
          (P.standardIndices.map fun k ↦ P.standardItems k xs) := by
        refine List.map_congr_left fun k _ ↦ ?_
        simp [standardItems, hnotstd k]
      rw [hc, hm, hs]
      simpa [List.cons_append] using ih'.cons x
    · by_cases hmin : P.isMinor x
      · have hnotstd : ∀ k, ¬ P.isStandardIn k x := fun k h ↦ not_lt.mpr hmin.2 h.2.1
        have hc : P.confidentItems (x :: xs) = P.confidentItems xs := by
          simp [confidentItems, hconf]
        have hm : P.minorItems (x :: xs) = x :: P.minorItems xs := by
          simp [minorItems, hmin]
        have hs : (P.standardIndices.map fun k ↦ P.standardItems k (x :: xs)) =
            (P.standardIndices.map fun k ↦ P.standardItems k xs) := by
          refine List.map_congr_left fun k _ ↦ ?_
          simp [standardItems, hnotstd k]
        rw [hc, hm, hs]
        have hstep : (P.confidentItems xs ++ x :: P.minorItems xs).Perm
            (x :: (P.confidentItems xs ++ P.minorItems xs)) := List.perm_middle
        exact (hstep.append_right _).trans (by simpa [List.cons_append] using ih'.cons x)
      · have hp_le : x.p ≤ P.pMax := not_lt.mp hconf
        have hs_gt : P.sMin < x.s := by
          by_contra h
          exact hmin ⟨hp_le, not_lt.mp h⟩
        let k₀ := ⌊1 / x.s⌋₊
        have hk₀_mem : k₀ ∈ P.standardIndices := by
          rw [P.mem_standardIndices_iff]
          have hb := P.standard_index_bounds hs_gt hx_le
          exact ⟨hb.1, hb.2.1⟩
        have hnodup : P.standardIndices.Nodup := List.nodup_range'
        have hc : P.confidentItems (x :: xs) = P.confidentItems xs := by
          simp [confidentItems, hconf]
        have hm : P.minorItems (x :: xs) = P.minorItems xs := by
          simp [minorItems, hmin]
        have hperm_idx : ∃ rest : List ℕ, k₀ ∉ rest ∧ P.standardIndices.Perm (k₀ :: rest) := by
          obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hk₀_mem
          refine ⟨l₁ ++ l₂, ?_, ?_⟩
          · rw [heq, List.nodup_append] at hnodup
            intro hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact hnodup.2.2 k₀ h1 k₀ List.mem_cons_self rfl
            · exact (List.nodup_cons.mp hnodup.2.1).1 h2
          · rw [heq]
            exact List.perm_middle
        obtain ⟨rest, hk₀_notmem, hperm_idx⟩ := hperm_idx
        have hstd_perm :
            (P.standardIndices.map fun k ↦ P.standardItems k (x :: xs)).flatten.Perm
              (x :: (P.standardIndices.map fun k ↦ P.standardItems k xs).flatten) := by
          have h1 : (P.standardIndices.map fun k ↦ P.standardItems k (x :: xs)).flatten.Perm
              ((k₀ :: rest).map fun k ↦ P.standardItems k (x :: xs)).flatten :=
            List.Perm.flatten (hperm_idx.map _)
          have h2 : ((k₀ :: rest).map fun k ↦ P.standardItems k xs).flatten.Perm
              (P.standardIndices.map fun k ↦ P.standardItems k xs).flatten :=
            List.Perm.flatten (hperm_idx.symm.map _)
          refine h1.trans ?_
          simp only [List.map_cons, List.flatten_cons]
          have hk₀_eq : P.standardItems k₀ (x :: xs) = x :: P.standardItems k₀ xs := by
            have hst : P.isStandardIn k₀ x := ⟨hp_le, hs_gt, rfl⟩
            simp [standardItems, hst]
          have hrest_eq : (rest.map fun k ↦ P.standardItems k (x :: xs)) =
              rest.map fun k ↦ P.standardItems k xs := by
            refine List.map_congr_left fun k hk ↦ ?_
            have hne : k₀ ≠ k := fun heq ↦ hk₀_notmem (heq ▸ hk)
            have hnot : ¬ P.isStandardIn k x := fun h ↦ hne h.2.2
            simp [standardItems, hnot]
          rw [hk₀_eq, hrest_eq, List.cons_append]
          exact h2.cons x
        rw [hc, hm]
        have hmid : (P.confidentItems xs ++ P.minorItems xs ++
            (P.standardIndices.map fun k ↦ P.standardItems k (x :: xs)).flatten).Perm
            (P.confidentItems xs ++ P.minorItems xs ++
              (x :: (P.standardIndices.map fun k ↦ P.standardItems k xs).flatten)) :=
          List.Perm.append_left _ hstd_perm
        exact hmid.trans (List.perm_middle.trans (ih'.cons x))

/-- `packSubgroup` preserves all items up to permutation. -/
theorem perm_flatten_packSubgroup (A : RealAnyFitPacker BernoulliItem) (w : BernoulliItem → ℝ)
    (items : List BernoulliItem) :
    (packSubgroup A w items).flatten.Perm items := by
  unfold packSubgroup
  rw [← List.map_flatten]
  have h1 := (A.perm_flatten_run (items.map fun x ↦ (x, w x))).map Prod.fst
  simpa [Function.comp_def] using h1

/-- Membership in `packSubgroup` lifts to a weighted bin produced by `A.run`. -/
theorem mem_packSubgroup_iff (A : RealAnyFitPacker BernoulliItem) (w : BernoulliItem → ℝ)
    (items : List BernoulliItem) (b : List BernoulliItem) :
    b ∈ packSubgroup A w items ↔
      ∃ bw ∈ A.run (items.map fun x ↦ (x, w x)), bw.map Prod.fst = b := by
  unfold packSubgroup
  exact List.mem_map

/-- Representation of `packSubgroup` as the projection of `A.run`. -/
theorem packSubgroup_eq (A : RealAnyFitPacker BernoulliItem) (w : BernoulliItem → ℝ)
    (items : List BernoulliItem) :
    packSubgroup A w items = (A.run (items.map fun x ↦ (x, w x))).map (List.map Prod.fst) := by rfl

/-- Semantic projection of `rpapPack` onto confident bins. -/
theorem rpapPack_confidentBins (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    (items : List BernoulliItem) :
    (P.rpapPack A items).confidentBins =
      packSubgroup A (fun x ↦ x.s) (P.confidentItems items) := by rfl

/-- Semantic projection of `rpapPack` onto minor bins. -/
theorem rpapPack_minorBins (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    (items : List BernoulliItem) :
    (P.rpapPack A items).minorBins =
      packSubgroup A (fun x ↦ x.p * x.s / P.mu0) (P.minorItems items) := by rfl

/-- Semantic projection of `rpapPack` onto standard subgroup `k` bins. -/
theorem rpapPack_standardBins (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    (items : List BernoulliItem) (k : ℕ) :
    (P.rpapPack A items).standardBins k =
      packSubgroup A (fun x ↦ Real.log (1 / (1 - x.p)) / P.lambdaK k)
        (P.standardItems k items) := by rfl

/-- Membership characterization for `confidentItems`. -/
theorem mem_confidentItems_iff (P : RPAPParams) (items : List BernoulliItem) (x : BernoulliItem) :
    x ∈ P.confidentItems items ↔ x ∈ items ∧ P.isConfident x := by
  classical
  simp [confidentItems]

@[simp]
theorem confidentItems_nil (P : RPAPParams) : P.confidentItems [] = [] := by
  simp [confidentItems]

theorem confidentItems_cons_of_pos (P : RPAPParams) {x : BernoulliItem} (hx : P.isConfident x)
    (xs : List BernoulliItem) :
    P.confidentItems (x :: xs) = x :: P.confidentItems xs := by
  classical
  simp [confidentItems, hx]

theorem confidentItems_cons_of_neg (P : RPAPParams) {x : BernoulliItem} (hx : ¬ P.isConfident x)
    (xs : List BernoulliItem) :
    P.confidentItems (x :: xs) = P.confidentItems xs := by
  classical
  simp [confidentItems, hx]

/-- Membership characterization for `minorItems`. -/
theorem mem_minorItems_iff (P : RPAPParams) (items : List BernoulliItem) (x : BernoulliItem) :
    x ∈ P.minorItems items ↔ x ∈ items ∧ P.isMinor x := by
  classical
  simp [minorItems]

@[simp]
theorem minorItems_nil (P : RPAPParams) : P.minorItems [] = [] := by
  simp [minorItems]

theorem minorItems_cons_of_pos (P : RPAPParams) {x : BernoulliItem} (hx : P.isMinor x)
    (xs : List BernoulliItem) :
    P.minorItems (x :: xs) = x :: P.minorItems xs := by
  classical
  simp [minorItems, hx]

theorem minorItems_cons_of_neg (P : RPAPParams) {x : BernoulliItem} (hx : ¬ P.isMinor x)
    (xs : List BernoulliItem) :
    P.minorItems (x :: xs) = P.minorItems xs := by
  classical
  simp [minorItems, hx]

/-- Membership characterization for `standardItems`. -/
theorem mem_standardItems_iff (P : RPAPParams) (k : ℕ) (items : List BernoulliItem)
    (x : BernoulliItem) :
    x ∈ P.standardItems k items ↔ x ∈ items ∧ P.isStandardIn k x := by
  classical
  simp [standardItems]

/-- Semantic characterization of `isConfident`. -/
theorem isConfident_iff (P : RPAPParams) (x : BernoulliItem) :
    P.isConfident x ↔ P.pMax < x.p := by rfl

/-- Semantic characterization of `isMinor`. -/
theorem isMinor_iff (P : RPAPParams) (x : BernoulliItem) :
    P.isMinor x ↔ x.p ≤ P.pMax ∧ x.s ≤ P.sMin := by rfl

/-- Semantic characterization of `isStandardIn`. -/
theorem isStandardIn_iff (P : RPAPParams) (k : ℕ) (x : BernoulliItem) :
    P.isStandardIn k x ↔ x.p ≤ P.pMax ∧ P.sMin < x.s ∧ ⌊1 / x.s⌋₊ = k := by rfl

/-- Membership characterization for `allBins`. -/
theorem mem_allBins_iff (P : RPAPParams) (res : RPAPResult) (b : List BernoulliItem) :
    b ∈ P.allBins res ↔
      b ∈ res.confidentBins ∨ b ∈ res.minorBins ∨
        ∃ k ∈ P.standardIndices, b ∈ res.standardBins k := by
  unfold allBins allSubgroups
  simp only [List.flatten_cons, List.mem_append, List.mem_flatten, List.mem_map]
  constructor
  · rintro (h | h | ⟨bs, ⟨k, hk, rfl⟩, hbb⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨k, hk, hbb⟩)
  · rintro (h | h | ⟨k, hk, hbb⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨res.standardBins k, ⟨k, hk, rfl⟩, hbb⟩)

/-- Characterization of `allSubgroups`. -/
theorem allSubgroups_eq (P : RPAPParams) (res : RPAPResult) :
    P.allSubgroups res =
      res.confidentBins :: res.minorBins :: P.standardIndices.map res.standardBins := by rfl

/-- Characterization of `allBins`. -/
theorem allBins_eq_flatten (P : RPAPParams) (res : RPAPResult) :
    P.allBins res = (P.allSubgroups res).flatten := by rfl

/-- All bins produced by RPAP partition the valid input items (up to permutation). -/
theorem perm_flatten_rpapPack (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem)
    {items : List BernoulliItem} (hvalid : P.ValidItems items) :
    (P.allBins (P.rpapPack A items)).flatten.Perm items := by
  unfold allBins allSubgroups rpapPack
  simp only [List.flatten_cons, List.flatten_append]
  have hc := perm_flatten_packSubgroup A (fun x ↦ x.s) (P.confidentItems items)
  have hm := perm_flatten_packSubgroup A (fun x ↦ x.p * x.s / P.mu0) (P.minorItems items)
  have hs : ((P.standardIndices.map (fun k ↦
      packSubgroup A (fun x ↦ Real.log (1 / (1 - x.p)) / P.lambdaK k)
        (P.standardItems k items))).flatten).flatten.Perm
      (P.standardIndices.map fun k ↦ P.standardItems k items).flatten := by
    induction P.standardIndices with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatten_append]
      exact (perm_flatten_packSubgroup A _ _).append ih
  have hall := (hc.append hm).append hs
  simpa [List.append_assoc] using hall.trans (P.perm_subgroups_items hvalid)

end RPAPParams

end Papers.arxiv_2308_13512
