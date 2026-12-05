module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gecia Bravo-Hermsdorff, Róbert Busa-Fekete,
   Mohammad Ghavamzadeh, Andres Muñoz Medina, Umar Syed, "Private and Communication-Efficient
   Algorithms for Entropy Estimation", arXiv:2305.07751 (v1), https://arxiv.org/abs/2305.07751.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07751.EntropyContinuity
public import Papers.arxiv_2305_07751.SampleComplexityLowerBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.SubGaussian

/-!
# Public-Coin Pair Protocols and Constant-$d$ Independent-Bernoulli Upper Bound

Formalization of public-coin randomized pair-observation protocols and the Appendix F constant-$d$
upper bound for independent Bernoulli product distributions in Bravo-Hermsdorff, Busa-Fekete,
Ghavamzadeh, Muñoz Medina, and Syed (*Private and Communication-Efficient Algorithms for Entropy
Estimation*, `arXiv:2305.07751v1`).

## Main declarations

- `indepBernoulliDist`, `isProbDist_indepBernoulliDist`, `finiteShannonEntropy_indepBernoulliDist`,
  `nodeMarginal_indepBernoulliDist`: $d$-dimensional independent Bernoulli hypercube family
  parameterized by $b \in \{0, 1\}^d$ and bias $\eta \in [0, 1/2]$.
- `RandomizedPairProtocol`, `NonInteractivePairProtocol.toRandomized`,
  `RandomizedPairProtocol.transcriptPMF`, `RandomizedPairProtocol.measure`: public-coin
  pair-observation protocols and induced transcript measures.
- `indepBernoulli_constant_d_upper_bound`: dimension-independent sample complexity upper bound
  achieving $|\hat{H}(s, o) - H(P_b)| \le \varepsilon d$ with probability at least $1 - \delta$
  simultaneously for every hypercube vertex $b \in \{0, 1\}^d$.

## Source correspondence

- Appendix F: `indepBernoulliDist`, `RandomizedPairProtocol`,
  `indepBernoulli_constant_d_upper_bound`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2305_07751

/-! ### 1. Independent Bernoulli Hypercube Family -/

section IndepBernoulliHypercube

/-- Independent product-of-Bernoullis distribution on `Fin d → Bool` parameterized by vertex
`b : Fin d → Bool` and bias $\eta \in [0, 1/2]$: coordinate $i$ has marginal
`biasedBernoulli (if b i then η else 0)`. -/
def indepBernoulliDist (d : ℕ) (η : ℝ) (b : Fin d → Bool) (x : Fin d → Bool) : ℝ :=
  ∏ i : Fin d, biasedBernoulli (if b i then η else 0) (x i)

/-- Pointwise evaluation of `indepBernoulliDist`. -/
@[simp, grind =]
lemma indepBernoulliDist_apply (d : ℕ) (η : ℝ) (b x : Fin d → Bool) :
    indepBernoulliDist d η b x = ∏ i : Fin d, biasedBernoulli (if b i then η else 0) (x i) := rfl

private lemma isProbDist_coordBernoulli {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (1 / 2)) (c : Bool) :
    IsProbDist (biasedBernoulli (if c then η else 0)) := by
  apply isProbDist_biasedBernoulli_Icc
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true, Set.mem_Icc] <;>
    constructor <;> linarith [hη.1, hη.2]

/-- `indepBernoulliDist d η b` is a valid probability distribution on `Fin d → Bool` for all
$\eta \in [0, 1/2]$. -/
lemma isProbDist_indepBernoulliDist (d : ℕ) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (1 / 2))
    (b : Fin d → Bool) : IsProbDist (indepBernoulliDist d η b) := by
  refine isProbDist_iff.mpr
    ⟨fun x ↦ Finset.prod_nonneg fun i _ ↦ (isProbDist_coordBernoulli hη (b i)).nonneg (x i), ?_⟩
  simp_rw [indepBernoulliDist_apply]
  rw [(Fintype.prod_sum fun (i : Fin d) (c : Bool) ↦
    biasedBernoulli (if b i then η else 0) c).symm]
  exact Finset.prod_eq_one fun i _ ↦ (isProbDist_coordBernoulli hη (b i)).sum_eq_one

/-- Shannon entropy of `indepBernoulliDist d η b` equals the sum of its coordinate Bernoulli
entropies. -/
lemma finiteShannonEntropy_indepBernoulliDist (d : ℕ) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (1 / 2))
    (b : Fin d → Bool) :
    finiteShannonEntropy (indepBernoulliDist d η b) =
      ∑ i : Fin d, finiteShannonEntropy (biasedBernoulli (if b i then η else 0)) := by
  induction d with
  | zero =>
    rw [finiteShannonEntropy_eq_sum_negMulLog]
    simp
  | succ d ih =>
    let e : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
      { toFun := fun x ↦ (x 0, fun i ↦ x i.succ)
        invFun := fun z ↦ Fin.cons z.1 z.2
        left_inv := fun x ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hcomp : finiteShannonEntropy (indepBernoulliDist (d + 1) η b) =
        finiteShannonEntropy (fun z : Bool × (Fin d → Bool) ↦
          biasedBernoulli (if b 0 then η else 0) z.1 *
            indepBernoulliDist d η (fun i ↦ b i.succ) z.2) := by
      rw [finiteShannonEntropy_eq_sum_negMulLog, finiteShannonEntropy_eq_sum_negMulLog,
        ← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun ⟨c, x'⟩ _ ↦ ?_
      simp [e, Fin.prod_univ_succ]
    have hp0 := isProbDist_coordBernoulli hη (b 0)
    have hptail := isProbDist_indepBernoulliDist d hη (fun i ↦ b i.succ)
    rw [hcomp, finiteShannonEntropy_prod hp0 hptail, ih (fun i ↦ b i.succ),
      Fin.sum_univ_succ]

/-- Every coordinate marginal of `indepBernoulliDist d η b` is
`biasedBernoulli (if b i₀ then η else 0)`. -/
lemma nodeMarginal_indepBernoulliDist (d : ℕ) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (1 / 2))
    (b : Fin d → Bool) (i₀ : Fin d) (c : Bool) :
    nodeMarginal (indepBernoulliDist d η b) i₀ c = biasedBernoulli (if b i₀ then η else 0) c := by
  classical
  have hcoord : ∀ i : Fin d, (∑ x : Bool, biasedBernoulli (if b i then η else 0) x) = 1 :=
    fun i ↦ (isProbDist_coordBernoulli hη (b i)).sum_eq_one
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i₀).ne'
  let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
    { toFun := fun x ↦ (x i₀, Fin.removeNth i₀ x)
      invFun := fun z ↦ Fin.insertNth i₀ z.1 z.2
      left_inv := fun x ↦ @Fin.insertNth_self_removeNth m (fun _ ↦ Bool) i₀ x
      right_inv := fun z ↦ Prod.ext (@Fin.insertNth_apply_same m (fun _ ↦ Bool) i₀ z.1 z.2)
        (funext fun j ↦ @Fin.insertNth_apply_succAbove m (fun _ ↦ Bool) i₀ z.1 z.2 j) }
  rw [nodeMarginal_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : Bool) (x' : Fin m → Bool),
      (if (e.symm (a, x')) i₀ = c then indepBernoulliDist (m + 1) η b (e.symm (a, x')) else 0) =
        (if a = c then biasedBernoulli (if b i₀ then η else 0) a else 0) *
          (∏ j : Fin m, biasedBernoulli (if b (i₀.succAbove j) then η else 0) (x' j)) :=
    fun a x' ↦ by
      simp only [indepBernoulliDist, e, Equiv.coe_fn_symm_mk, Fin.insertNth_apply_same]
      rw [Fin.prod_univ_succAbove _ i₀]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x' _ ↦ hterm a x',
    ← Fintype.sum_mul_sum,
    (Fintype.prod_sum fun (j : Fin m) (a : Bool) ↦
      biasedBernoulli (if b (i₀.succAbove j) then η else 0) a).symm,
    Finset.prod_eq_one fun j _ ↦ hcoord (i₀.succAbove j), mul_one]
  simp

end IndepBernoulliHypercube

/-! ### 2. Public-Coin Pair Protocols and Constant-$d$ Upper Bound -/

section PublicCoinUpperBound

/-- A public-coin non-interactive pair-observation protocol over `d` coordinates and `n` pair
queries: given a public random seed $s \sim \mathrm{seedMeasure}$, user $i \in \mathrm{Fin}\,n$
queries pair `pair s i` of an independent sample $x \sim p$ and transmits message $o_i \in O$
via local channel `channel s i : Bool × Bool → PMF O`. -/
structure RandomizedPairProtocol (ΩSeed : Type*) [MeasurableSpace ΩSeed]
    (d n : ℕ) (O : Type*) where
  /-- Public random seed probability measure. -/
  seedMeasure : Measure ΩSeed
  /-- Public seed measure is a probability measure. -/
  isProbSeed : IsProbabilityMeasure seedMeasure
  /-- Randomized coordinate pair queried by user `i` under seed `s`. -/
  pair : ΩSeed → Fin n → Fin d × Fin d
  /-- Randomized local channel applied by user `i` under seed `s`. -/
  channel : ΩSeed → Fin n → (Bool × Bool) → PMF O
  /-- Server estimator mapping `(s, transcript)` to a real estimate. -/
  estimator : ΩSeed → (Fin n → O) → ℝ

attribute [instance] RandomizedPairProtocol.isProbSeed

/-- Canonical embedding of a deterministic `NonInteractivePairProtocol` into
`RandomizedPairProtocol` with trivial seed space `Unit`. -/
def NonInteractivePairProtocol.toRandomized {d n : ℕ} {O : Type*}
    (P : NonInteractivePairProtocol d n (fun _ ↦ O)) :
    RandomizedPairProtocol Unit d n O where
  seedMeasure := Measure.dirac ()
  isProbSeed := Measure.dirac.isProbabilityMeasure
  pair _ := P.pair
  channel _ := P.protocol.channel
  estimator _ := P.protocol.estimator

/-- Conditional transcript PMF given public seed `s : ΩSeed` on distribution `p`. -/
def RandomizedPairProtocol.transcriptPMF {ΩSeed : Type*} [MeasurableSpace ΩSeed]
    {d n : ℕ} {O : Type*} [Fintype O] (P : RandomizedPairProtocol ΩSeed d n O)
    {p : (Fin d → Bool) → ℝ} (hp : IsProbDist p) (s : ΩSeed) : PMF (Fin n → O) :=
  prodPMF fun i : Fin n ↦
    (pairMarginalPMF hp (P.pair s i).1 (P.pair s i).2).bind (P.channel s i)

/-- Joint output probability measure over `(seed, transcript)` induced by `P` on `p`. -/
def RandomizedPairProtocol.measure {ΩSeed : Type*} [MeasurableSpace ΩSeed]
    [Countable ΩSeed] [MeasurableSingletonClass ΩSeed]
    {d n : ℕ} {O : Type*} [Fintype O] [MeasurableSpace O]
    (P : RandomizedPairProtocol ΩSeed d n O) {p : (Fin d → Bool) → ℝ} (hp : IsProbDist p) :
    Measure (ΩSeed × (Fin n → O)) :=
  P.seedMeasure ⊗ₘ Kernel.ofFunOfCountable fun s ↦ (P.transcriptPMF hp s).toMeasure

instance RandomizedPairProtocol.isProbabilityMeasure {ΩSeed : Type*} [MeasurableSpace ΩSeed]
    [Countable ΩSeed] [MeasurableSingletonClass ΩSeed]
    {d n : ℕ} {O : Type*} [Fintype O] [MeasurableSpace O]
    (P : RandomizedPairProtocol ΩSeed d n O) {p : (Fin d → Bool) → ℝ} (hp : IsProbDist p) :
    IsProbabilityMeasure (P.measure hp) := by
  dsimp [RandomizedPairProtocol.measure]
  let _hmk : IsMarkovKernel (Kernel.ofFunOfCountable fun s ↦ (P.transcriptPMF hp s).toMeasure) :=
    ⟨fun s ↦ PMF.toMeasure.isProbabilityMeasure (P.transcriptPMF hp s)⟩
  infer_instance

private lemma uniformFinPMF_sum (d : ℕ) (hd : 1 ≤ d) :
    (∑ _ : Fin d, ENNReal.ofReal ((d : ℝ)⁻¹)) = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
    mul_inv_cancel₀ hd_pos.ne', ENNReal.ofReal_one]

private noncomputable def uniformFinPMF (d : ℕ) (hd : 1 ≤ d) : PMF (Fin d) :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal ((d : ℝ)⁻¹)) (uniformFinPMF_sum d hd)

private lemma toReal_uniformFinPMF_apply (d : ℕ) (hd : 1 ≤ d) (i : Fin d) :
    (uniformFinPMF d hd i).toReal = (d : ℝ)⁻¹ :=
  ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg d))

private lemma hoeffding_empirical_mean_tail {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : PMF α) {m : ℕ} (hm : 0 < m)
    (f : α → ℝ) {a₀ b₀ : ℝ} (hbound : ∀ x, f x ∈ Set.Icc a₀ b₀)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m ↦ ν.toMeasure).real
        {ω : Fin m → α | t < |(∑ i : Fin m, f (ω i)) / (m : ℝ) - ∑ x : α, (ν x).toReal * f x|} ≤
      2 * Real.exp (-2 * (m : ℝ) * t ^ 2 / (b₀ - a₀) ^ 2) := by
  let μ : ℝ := ∑ x : α, (ν x).toReal * f x
  have hint : ∫ x, f x ∂ν.toMeasure = μ := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), smul_eq_mul]
  let P : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ ν.toMeasure
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [sq, mul_zero, zero_div, Real.exp_zero, mul_one]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (by norm_num)
  · rcases le_or_gt b₀ a₀ with hba | hab_lt
    · have hconst : ∀ x, f x = a₀ := fun x ↦ by
        have hx' := hbound x
        linarith [hx'.1, hx'.2]
      have hsum1 : (∑ x : α, (ν x).toReal) = 1 := by
        rw [← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top ν x), ← ENNReal.toReal_one]
        congr 1
        exact (tsum_fintype _).symm.trans ν.tsum_coe
      have hzero_set : {ω : Fin m → α | t < |(∑ i : Fin m, f (ω i)) / (m : ℝ) - μ|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have h1 : (∑ i : Fin m, f (ω i)) / (m : ℝ) = a₀ := by
          simp [hconst, Finset.sum_const, hm_pos.ne']
        have h2 : μ = a₀ := by
          simp only [μ, hconst, ← Finset.sum_mul, hsum1, one_mul]
        rw [h1, h2, sub_self, abs_zero]
        exact ht_pos.le
      rw [hzero_set, measureReal_empty]
      positivity
    · have hab : 0 < b₀ - a₀ := sub_pos.mpr hab_lt
      let c₀ : ℝ≥0 := ⟨(b₀ - a₀) ^ 2 / 4, by positivity⟩
      have hSubG_base : HasSubgaussianMGF (fun x ↦ f x - μ) c₀ ν.toMeasure := by
        have hsub : HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂ν.toMeasure)
            ((‖b₀ - a₀‖₊ / 2) ^ 2) ν.toMeasure :=
          hasSubgaussianMGF_of_mem_Icc (measurable_of_countable _).aemeasurable
            (ae_of_all ν.toMeasure hbound)
        have hc₀_eq : ((‖b₀ - a₀‖₊ / 2) ^ 2 : ℝ≥0) = c₀ := by
          apply NNReal.coe_injective
          push_cast
          rw [Real.norm_of_nonneg hab.le]
          change ((b₀ - a₀) / 2) ^ 2 = (b₀ - a₀) ^ 2 / 4
          ring
        simpa only [hint, hc₀_eq] using hsub
      have hSubG_i : ∀ i : Fin m,
          HasSubgaussianMGF (fun ω : Fin m → α ↦ f (ω i) - μ) c₀ P := fun i ↦ by
        have hmap_eval : Measure.map (fun g : Fin m → α ↦ g i) P = ν.toMeasure :=
          (measurePreserving_eval (fun _ : Fin m ↦ ν.toMeasure) i).map_eq
        rw [← hmap_eval] at hSubG_base
        exact hSubG_base.of_map (Y := fun g : Fin m → α ↦ g i)
          (measurable_pi_apply i).aemeasurable
      have hIndep : iIndepFun (fun i (ω : Fin m → α) ↦ f (ω i) - μ) P :=
        iIndepFun_pi (X := fun (_ : Fin m) x ↦ f x - μ)
          fun _ ↦ (measurable_of_countable _).aemeasurable
      have hIndep_neg : iIndepFun (fun i (ω : Fin m → α) ↦ -(f (ω i) - μ)) P :=
        iIndepFun_pi (X := fun (_ : Fin m) x ↦ -(f x - μ))
          fun _ ↦ (measurable_of_countable _).aemeasurable
      have hmt : 0 ≤ (m : ℝ) * t := mul_nonneg hm_pos.le ht
      have htail_pos := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep
        (s := Finset.univ) (fun i _ ↦ hSubG_i i) hmt
      have htail_neg := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep_neg
        (s := Finset.univ) (fun i _ ↦ (hSubG_i i).neg) hmt
      push_cast at htail_pos htail_neg
      have hdiff_eq : ∀ ω : Fin m → α,
          (m : ℝ) * ((∑ i : Fin m, f (ω i)) / (m : ℝ) - μ) = ∑ i : Fin m, (f (ω i) - μ) :=
        fun ω ↦ by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hm_pos.ne']
      have hset_sub : {ω : Fin m → α | t < |(∑ i : Fin m, f (ω i)) / (m : ℝ) - μ|} ⊆
          {ω | (m : ℝ) * t ≤ ∑ i : Fin m, (f (ω i) - μ)} ∪
          {ω | (m : ℝ) * t ≤ ∑ i : Fin m, -(f (ω i) - μ)} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib, ← hdiff_eq ω]
        have hid_abs : (m : ℝ) * t < |(m : ℝ) * ((∑ i : Fin m, f (ω i)) / (m : ℝ) - μ)| := by
          rw [abs_mul, abs_of_pos hm_pos]
          exact mul_lt_mul_of_pos_left hω hm_pos
        rcases le_or_gt 0 ((m : ℝ) * ((∑ i : Fin m, f (ω i)) / (m : ℝ) - μ)) with hnn | hneg
        · left; exact (lt_of_lt_of_eq hid_abs (abs_of_nonneg hnn)).le
        · right; exact (lt_of_lt_of_eq hid_abs (abs_of_neg hneg)).le
      have hexp_eq : -((m : ℝ) * t) ^ 2 / (2 * ∑ _ : Fin m, (c₀ : ℝ)) =
          -2 * (m : ℝ) * t ^ 2 / (b₀ - a₀) ^ 2 := by
        have hc₀_val : (c₀ : ℝ) = (b₀ - a₀) ^ 2 / 4 := rfl
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc₀_val]
        field_simp [hm_pos.ne', hab.ne']
        ring
      rw [hexp_eq] at htail_pos htail_neg
      calc P.real {ω : Fin m → α | t < |(∑ i : Fin m, f (ω i)) / (m : ℝ) - μ|}
          ≤ P.real ({ω | (m : ℝ) * t ≤ ∑ i : Fin m, (f (ω i) - μ)} ∪
              {ω | (m : ℝ) * t ≤ ∑ i : Fin m, -(f (ω i) - μ)}) :=
            measureReal_mono hset_sub
        _ ≤ P.real {ω | (m : ℝ) * t ≤ ∑ i : Fin m, (f (ω i) - μ)} +
              P.real {ω | (m : ℝ) * t ≤ ∑ i : Fin m, -(f (ω i) - μ)} :=
            measureReal_union_le _ _
        _ ≤ 2 * Real.exp (-2 * (m : ℝ) * t ^ 2 / (b₀ - a₀) ^ 2) := by linarith

/-- **Appendix F constant-`d` independent-Bernoulli upper bound**:
for any bias $\eta \in [0, 1/2]$, any accuracy $\varepsilon \in (0, 1)$, and any failure
probability $\delta \in (0, 1)$, there exists a sample complexity bound $n \in \mathbb{N}$
**depending only on $(\varepsilon, \delta)$** (and completely independent of the ambient dimension
$d$) such that for **every** dimension $d \ge 1$, there exists a public-coin randomized
pair-observation protocol `P` making at most $n$ pair queries whose estimator satisfies
$$1 - \delta \le \Pr\left[\left|\hat{H}(s, o) - H(P_b)\right| \le \varepsilon \cdot d\right]$$
simultaneously for **every** vertex $b \in \{0, 1\}^d$ of the Appendix F hypercube. -/
theorem indepBernoulli_constant_d_upper_bound {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (1 / 2))
    {ε : ℝ} (hε₀ : 0 < ε) (_hε₁ : ε < 1) {δ : ℝ} (hδ₀ : 0 < δ) (_hδ₁ : δ < 1) :
    ∃ n : ℕ, ∀ (d : ℕ) (_hd : 1 ≤ d),
      ∃ (ΩSeed : Type) (_ : MeasurableSpace ΩSeed) (_ : Countable ΩSeed)
        (_ : MeasurableSingletonClass ΩSeed)
        (P : RandomizedPairProtocol ΩSeed d n Bool),
        ∀ (b : Fin d → Bool) (hp : IsProbDist (indepBernoulliDist d η b) :=
          isProbDist_indepBernoulliDist d hη b),
          1 - δ ≤ (P.measure hp).real
            {z | |P.estimator z.1 z.2 - finiteShannonEntropy (indepBernoulliDist d η b)| ≤
              ε * (d : ℝ)} := by
  classical
  let τ : ℝ := min (1 / 4) ((ε / 16) ^ 2)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_le4 : τ ≤ 1 / 4 := min_le_left _ _
  have hτ_le_sq : τ ≤ (ε / 16) ^ 2 := min_le_right _ _
  have hnegMulLog_τ : Real.negMulLog τ ≤ ε / 8 := by
    rw [Real.negMulLog, neg_mul, ← mul_neg, ← Real.log_inv]
    have hinv_pos : 0 < τ⁻¹ := inv_pos.mpr hτ_pos
    have hsqrt_pos : 0 < Real.sqrt (τ⁻¹) := Real.sqrt_pos.mpr hinv_pos
    have hlog_eq : Real.log (τ⁻¹) = 2 * Real.log (Real.sqrt (τ⁻¹)) := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hinv_pos]
      ring
    have hlog_le : Real.log (Real.sqrt (τ⁻¹)) ≤ Real.sqrt (τ⁻¹) :=
      (Real.log_le_sub_one_of_pos hsqrt_pos).trans (sub_le_self _ zero_le_one)
    have htau_sqrt : τ * Real.sqrt (τ⁻¹) = Real.sqrt τ := by
      calc τ * Real.sqrt (τ⁻¹) = Real.sqrt (τ ^ 2) * Real.sqrt (τ⁻¹) := by
            rw [Real.sqrt_sq hτ_pos.le]
        _ = Real.sqrt (τ ^ 2 * τ⁻¹) := (Real.sqrt_mul (sq_nonneg τ) _).symm
        _ = Real.sqrt τ := by congr 1; field_simp [hτ_pos.ne']
    have hsqrt_le : Real.sqrt τ ≤ ε / 16 := by
      calc Real.sqrt τ ≤ Real.sqrt ((ε / 16) ^ 2) := Real.sqrt_le_sqrt hτ_le_sq
        _ = ε / 16 := Real.sqrt_sq (by positivity)
    calc τ * Real.log (τ⁻¹) = 2 * (τ * Real.log (Real.sqrt (τ⁻¹))) := by rw [hlog_eq]; ring
      _ ≤ 2 * (τ * Real.sqrt (τ⁻¹)) := by gcongr
      _ = 2 * Real.sqrt τ := by rw [htau_sqrt]
      _ ≤ 2 * (ε / 16) := by gcongr
      _ = ε / 8 := by ring
  let M : ℕ := Nat.ceil (8 * Real.log (4 / δ) / ε ^ 2) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM_pos
  let K : ℕ := Nat.ceil (Real.log (4 * (M : ℝ) / δ) / (2 * τ ^ 2)) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK_pos
  refine ⟨M * K, fun d hd ↦ ?_⟩
  let eIdx : Fin M × Fin K ≃ Fin (M * K) := finProdFinEquiv
  let blockFreq : (Fin (M * K) → Bool) → Fin M → ℝ := fun o r ↦
    (∑ q : Fin K, if o (eIdx (r, q)) then (1 : ℝ) else 0) / (K : ℝ)
  let hbin : ℝ → ℝ := fun p₀ ↦ Real.negMulLog p₀ + Real.negMulLog (1 - p₀)
  let seedPMF : PMF (Fin M → Fin d) := prodPMF fun _ : Fin M ↦ uniformFinPMF d hd
  let P : RandomizedPairProtocol (Fin M → Fin d) d (M * K) Bool :=
    { seedMeasure := seedPMF.toMeasure
      isProbSeed := PMF.toMeasure.isProbabilityMeasure seedPMF
      pair := fun s i ↦ (s (eIdx.symm i).1, s (eIdx.symm i).1)
      channel := fun _ _ z ↦ PMF.pure z.1
      estimator := fun _ o ↦
        ((d : ℝ) / (M : ℝ)) * ∑ r : Fin M, hbin (blockFreq o r) }
  refine ⟨Fin M → Fin d, MeasurableSpace.pi, inferInstance, inferInstance, P, fun b hp ↦ ?_⟩
  have hlog2_lt : Real.log 2 < 1 := by
    have hlt : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) hlt
      _ = 1 := Real.log_exp 1
  have hb_mem : ∀ i : Fin d,
      biasedBernoulli (if b i then η else 0) true ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    cases b i <;> simp only [biasedBernoulli_apply, ↓reduceIte, Bool.false_eq_true, Set.mem_Icc] <;>
      constructor <;> linarith [hη.1, hη.2]
  have hH_single_mem : ∀ i : Fin d,
      finiteShannonEntropy (biasedBernoulli (if b i then η else 0)) ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ by
      have hp_i := isProbDist_coordBernoulli hη (b i)
      refine ⟨finiteShannonEntropy_nonneg hp_i, ?_⟩
      exact (finiteShannonEntropy_le_log_card hp_i).trans
        (by simp [Fintype.card_bool, hlog2_lt.le])
  let gCoord : Fin d → ℝ := fun i ↦
    finiteShannonEntropy (biasedBernoulli (if b i then η else 0))
  have hseed_tail : P.seedMeasure.real
      {s : Fin M → Fin d |
        ε / 4 < |(∑ r : Fin M, gCoord (s r)) / (M : ℝ) -
          ∑ i : Fin d, (uniformFinPMF d hd i).toReal * gCoord i|} ≤ δ / 2 := by
    have hmeas_eq : P.seedMeasure = Measure.pi fun _ : Fin M ↦ (uniformFinPMF d hd).toMeasure := by
      refine Measure.ext_of_singleton fun s ↦ ?_
      change seedPMF.toMeasure {s} = (Measure.pi fun _ : Fin M ↦ (uniformFinPMF d hd).toMeasure) {s}
      rw [PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s), Measure.pi_singleton]
      simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
        (ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _)]
      dsimp [seedPMF]
      rw [toReal_prodPMF_apply, ENNReal.toReal_prod]
    rw [hmeas_eq]
    have hhoeff := hoeffding_empirical_mean_tail (uniformFinPMF d hd) hM_pos gCoord
      hH_single_mem (by positivity : (0 : ℝ) ≤ ε / 4)
    have hexp_le : 2 * Real.exp (-2 * (M : ℝ) * (ε / 4) ^ 2 / (1 - 0) ^ 2) ≤ δ / 2 := by
      have hceil : 8 * Real.log (4 / δ) / ε ^ 2 ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have harg : -2 * (M : ℝ) * (ε / 4) ^ 2 / (1 - 0) ^ 2 ≤ Real.log (δ / 4) := by
        have h1 : Real.log (4 / δ) ≤ (M : ℝ) * (ε ^ 2 / 8) := by
          rw [← div_le_iff₀ (by positivity)]
          convert hceil using 1
          ring
        have hlog_neg : Real.log (δ / 4) = -Real.log (4 / δ) := by
          rw [Real.log_div hδ₀.ne' (by norm_num), Real.log_div (by norm_num) hδ₀.ne']
          ring
        nlinarith
      calc 2 * Real.exp (-2 * (M : ℝ) * (ε / 4) ^ 2 / (1 - 0) ^ 2)
          ≤ 2 * Real.exp (Real.log (δ / 4)) := by gcongr
        _ = δ / 2 := by rw [Real.exp_log (by positivity)]; ring
    exact hhoeff.trans hexp_le
  have hseed_expect : (∑ i : Fin d, (uniformFinPMF d hd i).toReal * gCoord i) =
      finiteShannonEntropy (indepBernoulliDist d η b) / (d : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
    rw [finiteShannonEntropy_indepBernoulliDist d hη b]
    simp_rw [toReal_uniformFinPMF_apply]
    rw [← Finset.mul_sum]
    ring
  have hbit_tail_block : ∀ (s : Fin M → Fin d) (r : Fin M),
      (P.transcriptPMF hp s).toMeasure.real
        {o : Fin (M * K) → Bool |
          τ < |blockFreq o r - biasedBernoulli (if b (s r) then η else 0) true|} ≤
        δ / (2 * (M : ℝ)) := fun s r ↦ by
    let p_r := biasedBernoulli (if b (s r) then η else 0)
    have hp_r := isProbDist_coordBernoulli hη (b (s r))
    let eMat : (Fin (M * K) → Bool) ≃ (Fin M → Fin K → Bool) :=
      { toFun := fun o r' q' ↦ o (eIdx (r', q'))
        invFun := fun g i ↦ g (eIdx.symm i).1 (eIdx.symm i).2
        left_inv := fun o ↦ funext fun i ↦ by simp [eIdx.apply_symm_apply]
        right_inv := fun g ↦ funext fun r' ↦ funext fun q' ↦ by simp [eIdx.symm_apply_apply] }
    have hcoord_eq : ∀ i : Fin (M * K),
        ((pairMarginalPMF hp (P.pair s i).1 (P.pair s i).2).bind (P.channel s i)).toMeasure =
          (isProbDist_coordBernoulli hη (b (s (eIdx.symm i).1))).toPMF.toMeasure := fun i ↦ by
      refine Measure.ext_of_singleton fun c ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ c (measurableSet_singleton c),
        PMF.toMeasure_apply_singleton _ c (measurableSet_singleton c),
        ← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        IsProbDist.toPMF_apply,
        ENNReal.toReal_ofReal ((isProbDist_coordBernoulli hη (b (s (eIdx.symm i).1))).nonneg c)]
      dsimp [RandomizedPairProtocol.pair, RandomizedPairProtocol.channel]
      have hbind : (((pairMarginalPMF hp (s (eIdx.symm i).1) (s (eIdx.symm i).1)).bind
          fun z ↦ PMF.pure z.1) c).toReal =
          nodeMarginal (indepBernoulliDist d η b) (s (eIdx.symm i).1) c := by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
        simp_rw [ENNReal.toReal_mul, pairMarginalPMF_apply]
        rw [Fintype.sum_prod_type]
        have hsum_b : ∀ a : Bool,
            (∑ b₀ : Bool, pairMarginal (indepBernoulliDist d η b)
              (s (eIdx.symm i).1) (s (eIdx.symm i).1) a b₀ *
              (PMF.pure a c).toReal) =
              if c = a then nodeMarginal (indepBernoulliDist d η b) (s (eIdx.symm i).1) a
              else 0 := fun a ↦ by
          rw [PMF.pure_apply]
          split_ifs with hca
          · simp only [ENNReal.toReal_one, mul_one, Fintype.sum_bool,
              pairMarginal_apply, nodeMarginal_apply, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : x (s (eIdx.symm i).1) = true <;> simp [hx]
          · simp
        simp_rw [hsum_b]
        rw [Fintype.sum_bool]
        cases c <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          add_zero, zero_add]
      change (((pairMarginalPMF hp (s (eIdx.symm i).1) (s (eIdx.symm i).1)).bind
        fun z ↦ PMF.pure z.1) c).toReal = _
      rw [hbind, nodeMarginal_indepBernoulliDist d hη b]
      rfl
    have hmap_mat : (P.transcriptPMF hp s).toMeasure.map eMat =
        Measure.pi fun r' : Fin M ↦
          Measure.pi fun _ : Fin K ↦ (isProbDist_coordBernoulli hη (b (s r'))).toPMF.toMeasure := by
      refine Measure.ext_of_singleton fun g ↦ ?_
      rw [Measure.map_apply (measurable_of_countable eMat) (measurableSet_singleton g),
        Measure.pi_singleton]
      have hpre : eMat ⁻¹' {g} = {eMat.symm g} := by
        ext o
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact eMat.eq_symm_apply.symm
      rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      have hcard : ∀ r' : Fin M,
          ((Measure.pi fun _ : Fin K ↦
            (isProbDist_coordBernoulli hη (b (s r'))).toPMF.toMeasure) {g r'}) =
            ∏ q' : Fin K, (isProbDist_coordBernoulli hη (b (s r'))).toPMF (g r' q') :=
        fun r' ↦ by
          rw [Measure.pi_singleton]
          refine Finset.prod_congr rfl fun q' _ ↦ ?_
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp_rw [hcard]
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
        (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _)]
      rw [RandomizedPairProtocol.transcriptPMF, toReal_prodPMF_apply]
      have hfactor_i : ∀ i : Fin (M * K),
          (((pairMarginalPMF hp (P.pair s i).1 (P.pair s i).2).bind (P.channel s i))
            (g (eIdx.symm i).1 (eIdx.symm i).2)).toReal =
            ((isProbDist_coordBernoulli hη (b (s (eIdx.symm i).1))).toPMF
              (g (eIdx.symm i).1 (eIdx.symm i).2)).toReal := fun i ↦ by
        rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          ← PMF.toMeasure_apply_singleton ((isProbDist_coordBernoulli hη _).toPMF) _
            (measurableSet_singleton _), hcoord_eq i]
      have hprod_eq : (∏ i : Fin (M * K),
          (((pairMarginalPMF hp (P.pair s i).1 (P.pair s i).2).bind (P.channel s i))
            (eMat.symm g i)).toReal) =
          ∏ i : Fin (M * K),
            ((isProbDist_coordBernoulli hη (b (s (eIdx.symm i).1))).toPMF
              (g (eIdx.symm i).1 (eIdx.symm i).2)).toReal :=
        Finset.prod_congr rfl fun i _ ↦ hfactor_i i
      rw [hprod_eq]
      simp_rw [ENNReal.toReal_prod]
      exact (eIdx.symm.prod_comp fun p : Fin M × Fin K ↦
        ((isProbDist_coordBernoulli hη (b (s p.1))).toPMF (g p.1 p.2)).toReal).trans
        (Fintype.prod_prod_type _)
    let evalR : (Fin M → Fin K → Bool) → (Fin K → Bool) := fun g ↦ g r
    have hmap_proj : (P.transcriptPMF hp s).toMeasure.map (evalR ∘ eMat) =
        Measure.pi fun _ : Fin K ↦ hp_r.toPMF.toMeasure := by
      rw [← Measure.map_map (measurable_of_countable evalR) (measurable_of_countable eMat),
        hmap_mat]
      exact (measurePreserving_eval (fun r' : Fin M ↦
        Measure.pi fun _ : Fin K ↦
          (isProbDist_coordBernoulli hη (b (s r'))).toPMF.toMeasure) r).map_eq
    have hset_map : (P.transcriptPMF hp s).toMeasure.real
        {o : Fin (M * K) → Bool | τ < |blockFreq o r - p_r true|} =
        (Measure.pi fun _ : Fin K ↦ hp_r.toPMF.toMeasure).real
          {y : Fin K → Bool |
            τ < |(∑ q : Fin K, if y q then (1 : ℝ) else 0) / (K : ℝ) - p_r true|} := by
      let S₀ : Set (Fin K → Bool) :=
        {y | τ < |(∑ q : Fin K, if y q then (1 : ℝ) else 0) / (K : ℝ) - p_r true|}
      have hpre₀ : {o : Fin (M * K) → Bool | τ < |blockFreq o r - p_r true|} =
          (evalR ∘ eMat) ⁻¹' S₀ := by
        ext o; rfl
      rw [hpre₀]
      simp only [Measure.real]
      rw [← Measure.map_apply (measurable_of_countable (evalR ∘ eMat))
        (Set.toFinite S₀).measurableSet, hmap_proj]
    rw [hset_map]
    have hhoeff := hoeffding_empirical_mean_tail hp_r.toPMF hK_pos
      (fun c : Bool ↦ if c then (1 : ℝ) else 0) (a₀ := 0) (b₀ := 1)
      (fun c ↦ by cases c <;> simp) hτ_pos.le
    have hmean_eq : (∑ c : Bool, (hp_r.toPMF c).toReal * if c then (1 : ℝ) else 0) = p_r true := by
      rw [Fintype.sum_bool, IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hp_r.nonneg true),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hp_r.nonneg false)]
      simp [p_r, one_div]
    rw [hmean_eq] at hhoeff
    have hexp_le : 2 * Real.exp (-2 * (K : ℝ) * τ ^ 2 / (1 - 0) ^ 2) ≤ δ / (2 * (M : ℝ)) := by
      have hceil : Real.log (4 * (M : ℝ) / δ) / (2 * τ ^ 2) ≤ (K : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
      have harg : -2 * (K : ℝ) * τ ^ 2 / (1 - 0) ^ 2 ≤ Real.log (δ / (4 * (M : ℝ))) := by
        have h1 : Real.log (4 * (M : ℝ) / δ) ≤ 2 * (K : ℝ) * τ ^ 2 := by
          rw [div_le_iff₀ (by positivity)] at hceil
          linarith
        have hlog_neg : Real.log (δ / (4 * (M : ℝ))) = -Real.log (4 * (M : ℝ) / δ) := by
          rw [Real.log_div hδ₀.ne' (by positivity), Real.log_div (by positivity) hδ₀.ne']
          ring
        nlinarith
      calc 2 * Real.exp (-2 * (K : ℝ) * τ ^ 2 / (1 - 0) ^ 2)
          ≤ 2 * Real.exp (Real.log (δ / (4 * (M : ℝ)))) := by gcongr
        _ = δ / (2 * (M : ℝ)) := by rw [Real.exp_log (by positivity)]; ring
    exact hhoeff.trans hexp_le
  have hbit_tail_all : ∀ s : Fin M → Fin d,
      (P.transcriptPMF hp s).toMeasure.real
        {o : Fin (M * K) → Bool |
          ∃ r : Fin M, τ < |blockFreq o r - biasedBernoulli (if b (s r) then η else 0) true|} ≤
        δ / 2 := fun s ↦ by
    have hunion : {o : Fin (M * K) → Bool |
        ∃ r : Fin M, τ < |blockFreq o r - biasedBernoulli (if b (s r) then η else 0) true|} =
        ⋃ r : Fin M, {o : Fin (M * K) → Bool |
          τ < |blockFreq o r - biasedBernoulli (if b (s r) then η else 0) true|} := by
      ext o; simp
    rw [hunion]
    calc ((P.transcriptPMF hp s).toMeasure.real
          (⋃ r : Fin M, {o : Fin (M * K) → Bool |
            τ < |blockFreq o r - biasedBernoulli (if b (s r) then η else 0) true|}))
        ≤ ∑ r : Fin M, (P.transcriptPMF hp s).toMeasure.real
            {o : Fin (M * K) → Bool |
              τ < |blockFreq o r - biasedBernoulli (if b (s r) then η else 0) true|} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin M, (δ / (2 * (M : ℝ))) :=
          Finset.sum_le_sum fun r _ ↦ hbit_tail_block s r
      _ = δ / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hM_real.ne']
  have hle_exp1 : (1 : ℝ) / 4 ≤ Real.exp (-1 : ℝ) := by
    have h1 : Real.exp (1 : ℝ) < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.exp_neg, one_div]
    exact (inv_strictAnti₀ (by positivity) h1).le
  have hneg_mono : ∀ {u : ℝ}, 0 ≤ u → u ≤ τ → Real.negMulLog u ≤ Real.negMulLog τ := by
    intro u hu0 huτ
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · rw [Real.negMulLog_zero, Real.negMulLog, neg_mul, ← mul_neg, ← Real.log_inv]
      have hinv1 : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ_pos).mpr (hτ_le4.trans (by norm_num))
      exact mul_nonneg hτ_pos.le (Real.log_nonneg hinv1)
    · have hlog_div := Real.log_le_sub_one_of_pos (div_pos hτ_pos hu_pos)
      have hmul1 : u * Real.log (τ / u) ≤ τ - u := by
        calc u * Real.log (τ / u) ≤ u * (τ / u - 1) :=
              mul_le_mul_of_nonneg_left hlog_div hu_pos.le
          _ = τ - u := by field_simp [hu_pos.ne']
      have hlog_tau : Real.log τ ≤ -1 := by
        have h1 := Real.log_le_log hτ_pos (hτ_le4.trans hle_exp1)
        rwa [Real.log_exp] at h1
      have hmul2 : (τ - u) * Real.log τ ≤ -(τ - u) := by nlinarith
      rw [Real.log_div hτ_pos.ne' hu_pos.ne'] at hmul1
      rw [Real.negMulLog, Real.negMulLog]
      linarith
  have hbin_err : ∀ (x p₀ : ℝ),
      x ∈ Set.Icc (0 : ℝ) 1 → p₀ ∈ Set.Icc (0 : ℝ) 1 → |x - p₀| ≤ τ →
      |hbin x - hbin p₀| ≤ ε / 4 := fun x p₀ hx hp₀ hxp ↦ by
    have hx1 : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hp1 : 1 - p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp₀.2], by linarith [hp₀.1]⟩
    have hxp1 : |(1 - x) - (1 - p₀)| ≤ τ := by
      have heq : (1 - x) - (1 - p₀) = -(x - p₀) := by ring
      rw [heq, abs_neg]
      exact hxp
    have htau_half : τ ≤ 1 / 2 := hτ_le4.trans (by norm_num)
    have ha1 := (abs_negMulLog_sub_le hx hp₀ (hxp.trans htau_half)).trans
      (hneg_mono (abs_nonneg _) hxp)
    have ha2 := (abs_negMulLog_sub_le hx1 hp1 (hxp1.trans htau_half)).trans
      (hneg_mono (abs_nonneg _) hxp1)
    calc |hbin x - hbin p₀|
        = |(Real.negMulLog x - Real.negMulLog p₀) +
            (Real.negMulLog (1 - x) - Real.negMulLog (1 - p₀))| := by
          dsimp [hbin]; ring_nf
      _ ≤ |Real.negMulLog x - Real.negMulLog p₀| +
            |Real.negMulLog (1 - x) - Real.negMulLog (1 - p₀)| := abs_add_le _ _
      _ ≤ ε / 8 + ε / 8 := add_le_add (ha1.trans hnegMulLog_τ) (ha2.trans hnegMulLog_τ)
      _ = ε / 4 := by ring
  have hgood_point : ∀ (s : Fin M → Fin d) (o : Fin (M * K) → Bool),
      |(∑ r : Fin M, gCoord (s r)) / (M : ℝ) -
        ∑ i : Fin d, (uniformFinPMF d hd i).toReal * gCoord i| ≤ ε / 4 →
      (∀ r : Fin M, |blockFreq o r - biasedBernoulli (if b (s r) then η else 0) true| ≤ τ) →
      |P.estimator s o - finiteShannonEntropy (indepBernoulliDist d η b)| ≤ ε * (d : ℝ) :=
    fun s o hs ho ↦ by
      rw [hseed_expect] at hs
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
      have hterm1 : |((d : ℝ) / (M : ℝ)) * ∑ r : Fin M, (hbin (blockFreq o r) - gCoord (s r))| ≤
          (ε / 2) * (d : ℝ) := by
        have hblock_err : ∀ r : Fin M, |hbin (blockFreq o r) - gCoord (s r)| ≤ ε / 4 := fun r ↦ by
          have hg_eq : gCoord (s r) =
              hbin (biasedBernoulli (if b (s r) then η else 0) true) := by
            dsimp [gCoord, hbin]
            rw [finiteShannonEntropy_eq_sum_negMulLog, Fintype.sum_bool]
            have hfalse : biasedBernoulli (if b (s r) then η else 0) false =
                1 - biasedBernoulli (if b (s r) then η else 0) true := by
              by_cases hbsr : b (s r) <;>
                simp only [biasedBernoulli_apply, hbsr, ↓reduceIte, Bool.false_eq_true] <;> ring
            rw [hfalse]
            simp [biasedBernoulli_apply]
          have hbf_mem : blockFreq o r ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨div_nonneg (Finset.sum_nonneg fun q _ ↦ by split_ifs <;> norm_num) hK_real.le,
              (div_le_one hK_real).2 ?_⟩
            calc (∑ q : Fin K, if o (eIdx (r, q)) then (1 : ℝ) else 0)
                ≤ ∑ _ : Fin K, (1 : ℝ) := Finset.sum_le_sum fun q _ ↦ by split_ifs <;> norm_num
              _ = (K : ℝ) := by simp
          rw [hg_eq]
          exact hbin_err (blockFreq o r) (biasedBernoulli (if b (s r) then η else 0) true)
            hbf_mem (hb_mem (s r)) (ho r)
        calc |((d : ℝ) / (M : ℝ)) * ∑ r : Fin M, (hbin (blockFreq o r) - gCoord (s r))|
            = ((d : ℝ) / (M : ℝ)) * |∑ r : Fin M, (hbin (blockFreq o r) - gCoord (s r))| := by
              rw [abs_mul, abs_of_pos (by positivity)]
          _ ≤ ((d : ℝ) / (M : ℝ)) * ∑ r : Fin M, |hbin (blockFreq o r) - gCoord (s r)| := by
              gcongr
              exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ((d : ℝ) / (M : ℝ)) * ∑ _ : Fin M, (ε / 4) := by
              gcongr with r _
              exact hblock_err r
          _ = (ε / 4) * (d : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hM_real.ne']
          _ ≤ (ε / 2) * (d : ℝ) := by gcongr; linarith
      have hterm2 : |(d : ℝ) * ((∑ r : Fin M, gCoord (s r)) / (M : ℝ) -
          finiteShannonEntropy (indepBernoulliDist d η b) / (d : ℝ))| ≤ (ε / 2) * (d : ℝ) := by
        rw [abs_mul, abs_of_pos hd_pos]
        nlinarith
      have hdecom : P.estimator s o - finiteShannonEntropy (indepBernoulliDist d η b) =
          ((d : ℝ) / (M : ℝ)) * ∑ r : Fin M, (hbin (blockFreq o r) - gCoord (s r)) +
          (d : ℝ) * ((∑ r : Fin M, gCoord (s r)) / (M : ℝ) -
            finiteShannonEntropy (indepBernoulliDist d η b) / (d : ℝ)) := by
        dsimp [P]
        rw [Finset.sum_sub_distrib]
        field_simp [hM_real.ne', hd_pos.ne']
        ring
      calc |P.estimator s o - finiteShannonEntropy (indepBernoulliDist d η b)|
          = |((d : ℝ) / (M : ℝ)) * ∑ r : Fin M, (hbin (blockFreq o r) - gCoord (s r)) +
              (d : ℝ) * ((∑ r : Fin M, gCoord (s r)) / (M : ℝ) -
                finiteShannonEntropy (indepBernoulliDist d η b) / (d : ℝ))| := by rw [hdecom]
        _ ≤ |((d : ℝ) / (M : ℝ)) * ∑ r : Fin M, (hbin (blockFreq o r) - gCoord (s r))| +
              |(d : ℝ) * ((∑ r : Fin M, gCoord (s r)) / (M : ℝ) -
                finiteShannonEntropy (indepBernoulliDist d η b) / (d : ℝ))| := abs_add_le _ _
        _ ≤ (ε / 2) * (d : ℝ) + (ε / 2) * (d : ℝ) := add_le_add hterm1 hterm2
        _ = ε * (d : ℝ) := by ring
  let κ : Kernel (Fin M → Fin d) (Fin (M * K) → Bool) :=
    Kernel.ofFunOfCountable fun s ↦ (P.transcriptPMF hp s).toMeasure
  let _hmk : IsMarkovKernel κ := ⟨fun s ↦ PMF.toMeasure.isProbabilityMeasure (P.transcriptPMF hp s)⟩
  let E : Set ((Fin M → Fin d) × (Fin (M * K) → Bool)) :=
    {z | ε * (d : ℝ) < |P.estimator z.1 z.2 - finiteShannonEntropy (indepBernoulliDist d η b)|}
  have hE_le : (P.measure hp).real E ≤ δ := by
    have hE_sub : E ⊆
        {z | ε / 4 < |(∑ r : Fin M, gCoord (z.1 r)) / (M : ℝ) -
          ∑ i : Fin d, (uniformFinPMF d hd i).toReal * gCoord i|} ∪
        {z | ∃ r : Fin M,
          τ < |blockFreq z.2 r - biasedBernoulli (if b (z.1 r) then η else 0) true|} :=
      fun ⟨s, o⟩ hz ↦ by
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists] at hnot
        exact absurd (hgood_point s o hnot.1 hnot.2) (not_le.mpr hz)
    let E₁ : Set ((Fin M → Fin d) × (Fin (M * K) → Bool)) :=
      {z | ε / 4 < |(∑ r : Fin M, gCoord (z.1 r)) / (M : ℝ) -
        ∑ i : Fin d, (uniformFinPMF d hd i).toReal * gCoord i|}
    let E₂ : Set ((Fin M → Fin d) × (Fin (M * K) → Bool)) :=
      {z | ∃ r : Fin M,
        τ < |blockFreq z.2 r - biasedBernoulli (if b (z.1 r) then η else 0) true|}
    have hE₁_real : (P.measure hp).real E₁ ≤ δ / 2 := by
      have hmap_fst : (P.measure hp).map Prod.fst = P.seedMeasure := by
        refine Measure.ext_of_singleton fun s ↦ ?_
        rw [Measure.map_apply measurable_fst (measurableSet_singleton s)]
        dsimp [RandomizedPairProtocol.measure]
        rw [Measure.compProd_apply (measurable_fst (measurableSet_singleton s))]
        have hfib : (fun s' : Fin M → Fin d ↦
            κ s' (Prod.mk s' ⁻¹' (Prod.fst ⁻¹' {s}))) = Set.indicator {s} (fun _ ↦ 1) := by
          funext s'
          by_cases hs' : s' = s
          · subst hs'
            have hset : Prod.mk s' ⁻¹' (Prod.fst ⁻¹' {s'}) =
                (Set.univ : Set (Fin (M * K) → Bool)) := by
              ext o; simp
            rw [Set.indicator_of_mem (Set.mem_singleton s'), hset]
            exact measure_univ
          · have hset : Prod.mk s' ⁻¹' (Prod.fst ⁻¹' {s}) = (∅ : Set (Fin (M * K) → Bool)) := by
              ext o; simp [hs']
            rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hs'), hset, measure_empty]
        rw [hfib, lintegral_indicator_const (measurableSet_singleton s), one_mul]
      let S₁ : Set (Fin M → Fin d) :=
        {s | ε / 4 < |(∑ r : Fin M, gCoord (s r)) / (M : ℝ) -
          ∑ i : Fin d, (uniformFinPMF d hd i).toReal * gCoord i|}
      have hE₁_pre : E₁ = Prod.fst ⁻¹' S₁ := rfl
      have hS₁_meas : MeasurableSet S₁ := (Set.toFinite S₁).measurableSet
      have hmap_eq : (P.measure hp).real (Prod.fst ⁻¹' S₁) = P.seedMeasure.real S₁ := by
        simp only [Measure.real, ← hmap_fst, Measure.map_apply measurable_fst hS₁_meas]
      rw [hE₁_pre, hmap_eq]
      exact hseed_tail
    have hE₂_real : (P.measure hp).real E₂ ≤ δ / 2 := by
      have hE₂_enn : (P.measure hp) E₂ ≤ ENNReal.ofReal (δ / 2) := by
        dsimp [RandomizedPairProtocol.measure]
        rw [Measure.compProd_apply (Set.toFinite E₂).measurableSet]
        calc (∫⁻ s : Fin M → Fin d, κ s {o | (s, o) ∈ E₂} ∂P.seedMeasure)
            ≤ ∫⁻ _ : Fin M → Fin d, ENNReal.ofReal (δ / 2) ∂P.seedMeasure := by
              refine lintegral_mono fun s ↦ ?_
              have hs_enn : (P.transcriptPMF hp s).toMeasure
                  {o | ∃ r : Fin M, τ < |blockFreq o r -
                    biasedBernoulli (if b (s r) then η else 0) true|} ≤
                  ENNReal.ofReal (δ / 2) := by
                rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
                exact ENNReal.ofReal_le_ofReal (hbit_tail_all s)
              exact hs_enn
          _ = ENNReal.ofReal (δ / 2) := by simp
      calc (P.measure hp).real E₂
          = ((P.measure hp) E₂).toReal := rfl
        _ ≤ (ENNReal.ofReal (δ / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE₂_enn
        _ = δ / 2 := ENNReal.toReal_ofReal (by positivity)
    calc (P.measure hp).real E
        ≤ (P.measure hp).real (E₁ ∪ E₂) := measureReal_mono hE_sub
      _ ≤ (P.measure hp).real E₁ + (P.measure hp).real E₂ := measureReal_union_le E₁ E₂
      _ ≤ δ / 2 + δ / 2 := add_le_add hE₁_real hE₂_real
      _ = δ := by ring
  have hcomp_eq : {z : (Fin M → Fin d) × (Fin (M * K) → Bool) |
      |P.estimator z.1 z.2 - finiteShannonEntropy (indepBernoulliDist d η b)| ≤
        ε * (d : ℝ)} = Eᶜ := by
    ext z
    simp [E, not_lt]
  rw [hcomp_eq, probReal_compl_eq_one_sub (Set.toFinite E).measurableSet]
  linarith

end PublicCoinUpperBound

end Papers.arxiv_2305_07751
end
