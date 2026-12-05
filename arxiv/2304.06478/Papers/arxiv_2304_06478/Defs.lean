module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iddo Ben-Ari, Rinaldo B. Schinazi, "Can a
   single migrant per generation rescue a dying population?", arXiv:2304.06478,
   https://arxiv.org/abs/2304.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Instances.PNat
public import TauCeti.Probability.MarkovChain.Filtered.Basic

import Mathlib.Data.PNat.Interval
import TauCeti.Probability.MarkovChain.Transient.Occupation

/-!
# Population Rescue Markov Chain with a Single Migrant per Generation

This module constructs the discrete-time population Markov chain on the positive integers `ℕ+`
introduced by Ben-Ari and Schinazi (`arXiv:2304.06478v1`). Given a size-dependent mortality
sequence `c : ℕ+ → unitInterval`, conditioned on current population size `X_n = k`, each of the
`k` individuals dies independently with probability `c k` and survives with probability `1 - c k`,
after which a single migrant joins the population:
$$X_{n + 1} = X_n - Y_{n + 1} + 1, \qquad Y_{n + 1} \mid (X_n = k) \sim \mathrm{Bin}(k, c(k)).$$

Because `Y_{n + 1} ≤ X_n` almost surely, `X_{n + 1}` takes values in `{1, …, k + 1} ⊆ ℕ+`. When
`0 < c k < 1` for every `k : ℕ+`, the chain can collapse from `k` to `1` in one step with
probability `c(k)^k > 0` and grow from `k` to `k + 1` in one step with probability
`(1 - c(k))^k > 0`, making `migrantKernel c` irreducible on `ℕ+`.

## Main declarations

* `Papers.«arxiv-2304.06478».instMeasurableSpacePNat`,
  `Papers.«arxiv-2304.06478».instDiscreteMeasurableSpacePNat`,
  `Papers.«arxiv-2304.06478».instMeasurableSingletonClassPNat`,
  `Papers.«arxiv-2304.06478».instBorelSpacePNat`: discrete measurable-space and Borel
  compatibility instances on `ℕ+`.
* `Papers.«arxiv-2304.06478».migrantNextState`: one-step population update `k - min y k + 1`
  on `ℕ+`.
* `Papers.«arxiv-2304.06478».migrantKernel`: homogeneous Markov transition kernel on `ℕ+` pushing
  forward `Bin((k : ℕ), c k)` along `migrantNextState k`, together with its `IsMarkovKernel`
  instance, singleton transition formulas, upward skip-freeness, and first/second moment
  identities `integral_coe_migrantKernel` and `integral_sq_sub_mean_migrantKernel`.
* `Papers.«arxiv-2304.06478».isIrreducible_migrantKernel`: irreducibility of `migrantKernel c`
  with respect to counting measure whenever `0 < c k < 1` for all `k : ℕ+`.
* `Papers.«arxiv-2304.06478».pathDrop`: canonical generation-drop functional on path space `ℕ → ℕ+`.
* `Papers.«arxiv-2304.06478».isMarkovChain_migrantKernel_iff_condExp_binomial`: equivalence between
  the filtered Markov property for `migrantKernel c` and binomial conditional laws of the
  generation drops `Y_{n + 1}` under `X_{n + 1} = X_n - Y_{n + 1} + 1`.
* `Papers.«arxiv-2304.06478».hasLaw_markovChainLaw_of_isMarkovChain`: path-law identification for
  any filtered Markov chain on `ℕ+`.
* `Papers.«arxiv-2304.06478».ae_step_le_add_one_markovChainLaw`: almost-sure upward skip-freeness
  `ω (n + 1) ≤ ω n + 1` under `markovChainLaw ν (migrantKernel c)`.
* `Papers.«arxiv-2304.06478».ae_tendsto_atTop_of_forall_isTransient`,
  `Papers.«arxiv-2304.06478».IsMarkovChain.ae_tendsto_atTop_of_forall_isTransient`: any transient
  Markov chain on `ℕ+` diverges almost surely to `+∞`.
* `Papers.«arxiv-2304.06478».tendsto_ofReal_mul_nhds_ofReal_iff`,
  `Papers.«arxiv-2304.06478».tendsto_ofReal_mul_nhds_zero_iff`,
  `Papers.«arxiv-2304.06478».tendsto_ofReal_mul_nhds_top_iff`: characterizations of the extended
  mortality scaling limit `lim_{k → ∞} k c(k) = ρ ∈ [0, ∞]`.

## Source correspondence

* `main.tex`:
  * Section 1 (`\label{eq:increments}`): `migrantNextState`, `migrantKernel`,
    `instIsMarkovKernelMigrantKernel`, `pathDrop`,
    `isMarkovChain_migrantKernel_iff_condExp_binomial`.
  * Section 1, line 69 (irreducibility under `0 < c(k) < 1`): `isIrreducible_migrantKernel`.
  * Section 1 (`\label{eq:rho}`): `tendsto_ofReal_mul_nhds_ofReal_iff`,
    `tendsto_ofReal_mul_nhds_zero_iff`, `tendsto_ofReal_mul_nhds_top_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_06478

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology unitInterval

/-! ### Discrete measurable and Borel structure on `ℕ+` -/

/-- Discrete measurable-space structure on the positive integers `ℕ+`. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-- Every subset of `ℕ+` is measurable in its discrete measurable-space structure. -/
scoped instance instDiscreteMeasurableSpacePNat : DiscreteMeasurableSpace ℕ+ := ⟨fun _ ↦ trivial⟩

/-- Singletons in `ℕ+` are measurable. -/
scoped instance instMeasurableSingletonClassPNat : MeasurableSingletonClass ℕ+ := inferInstance

/-- The discrete measurable-space structure on `ℕ+` coincides with the Borel σ-algebra of its
discrete metric topology. -/
scoped instance instBorelSpacePNat : BorelSpace ℕ+ := ⟨borel_eq_top_of_discrete.symm⟩

open scoped Papers.arxiv_2304_06478

/-! ### One-step population update and transition kernel -/

/-- Next-generation population size in `ℕ+` from current size `k : ℕ+` when `y : ℕ` individuals
die (clamped at `k` outside the binomial support `{0, …, k}`) and a single migrant arrives. -/
@[expose] def migrantNextState (k : ℕ+) (y : ℕ) : ℕ+ :=
  ⟨(k : ℕ) + 1 - min y (k : ℕ), by omega⟩

theorem migrantNextState_def (k : ℕ+) (y : ℕ) :
    migrantNextState k y = ⟨(k : ℕ) + 1 - min y (k : ℕ), by omega⟩ := rfl

@[simp, grind =]
theorem coe_migrantNextState (k : ℕ+) (y : ℕ) :
    (migrantNextState k y : ℕ) = (k : ℕ) + 1 - min y (k : ℕ) := rfl

/-- Within the binomial support `y ≤ k`, `(migrantNextState k y : ℕ) = k + 1 - y`. -/
theorem coe_migrantNextState_of_le {k : ℕ+} {y : ℕ} (hy : y ≤ (k : ℕ)) :
    (migrantNextState k y : ℕ) = (k : ℕ) + 1 - y := by
  simp [Nat.min_eq_left hy]

/-- Integer form of the one-step population update `X_{n + 1} = X_n - Y_{n + 1} + 1` for `y ≤ k`. -/
theorem intCast_migrantNextState_of_le {k : ℕ+} {y : ℕ} (hy : y ≤ (k : ℕ)) :
    ((migrantNextState k y : ℕ) : ℤ) = (k : ℤ) - (y : ℤ) + 1 := by
  rw [coe_migrantNextState_of_le hy]
  omega

@[simp, grind =]
theorem migrantNextState_zero (k : ℕ+) : migrantNextState k 0 = k + 1 := by
  apply PNat.eq
  simp [PNat.add_coe]

@[simp, grind =]
theorem migrantNextState_self (k : ℕ+) : migrantNextState k (k : ℕ) = 1 := by
  apply PNat.eq
  simp

/-- The population can grow by at most `1` per generation (upward skip-freeness). -/
theorem migrantNextState_le_add_one (k : ℕ+) (y : ℕ) : migrantNextState k y ≤ k + 1 := by
  change (migrantNextState k y : ℕ) ≤ (k + 1 : ℕ+)
  rw [coe_migrantNextState, PNat.add_coe, PNat.one_coe]
  omega

/-- On `{0, …, k}`, `migrantNextState k` is injective with inverse `j ↦ k + 1 - j`. -/
theorem injOn_migrantNextState (k : ℕ+) : Set.InjOn (migrantNextState k) (Set.Iic (k : ℕ)) := by
  intro y₁ hy₁ y₂ hy₂ h
  have hc := congrArg PNat.val h
  simp only [Set.mem_Iic] at hy₁ hy₂
  rw [coe_migrantNextState_of_le hy₁, coe_migrantNextState_of_le hy₂] at hc
  omega

/-- The homogeneous Markov transition kernel on `ℕ+` of the single-migrant demographic model with
mortality probabilities `c : ℕ+ → unitInterval`: from state `k`, the next state has the law of
`k - Y + 1` where `Y ∼ Bin(k, c k)`. -/
noncomputable def migrantKernel (c : ℕ+ → unitInterval) : Kernel ℕ+ ℕ+ :=
  Kernel.ofFunOfCountable fun k : ℕ+ ↦ Bin((k : ℕ), c k).map (migrantNextState k)

theorem migrantKernel_def (c : ℕ+ → unitInterval) :
    migrantKernel c =
      Kernel.ofFunOfCountable fun k : ℕ+ ↦ Bin((k : ℕ), c k).map (migrantNextState k) := by
  rfl

@[simp, grind =]
theorem migrantKernel_apply (c : ℕ+ → unitInterval) (k : ℕ+) :
    migrantKernel c k = Bin((k : ℕ), c k).map (migrantNextState k) := by
  rfl

/-- `migrantKernel c` is a Markov kernel for every mortality sequence `c : ℕ+ → unitInterval`. -/
instance instIsMarkovKernelMigrantKernel (c : ℕ+ → unitInterval) :
    IsMarkovKernel (migrantKernel c) :=
  ⟨fun k ↦ by rw [migrantKernel_apply]; infer_instance⟩

private lemma preimage_migrantNextState_singleton_of_le {k j : ℕ+} (hj : j ≤ k + 1) :
    migrantNextState k ⁻¹' {j} ∩ Set.Iic (k : ℕ) = {(k : ℕ) + 1 - (j : ℕ)} := by
  have hjk : (j : ℕ) ≤ (k : ℕ) + 1 := by
    simpa [PNat.add_coe] using (show (j : ℕ) ≤ (k + 1 : ℕ+) from hj)
  have hjpos : 1 ≤ (j : ℕ) := j.pos
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iic,
    ← PNat.coe_inj, coe_migrantNextState]
  omega

private lemma binomial_compl_Iic_eq_zero (n : ℕ) (p : unitInterval) :
    Bin(n, p) (Set.Iic n)ᶜ = 0 := by
  have h := ae_iff.mp (ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p))))
  convert h using 2
  ext y
  simp

/-- Exact transition probability `migrantKernel c k {j}` for `j ≤ k + 1` in terms of the binomial
mass at drop `k + 1 - j`. -/
theorem migrantKernel_apply_singleton_of_le (c : ℕ+ → unitInterval) {k j : ℕ+}
    (hj : j ≤ k + 1) :
    migrantKernel c k {j} = Bin((k : ℕ), c k) {(k : ℕ) + 1 - (j : ℕ)} := by
  rw [migrantKernel_apply, Measure.map_apply .of_discrete (measurableSet_singleton j)]
  have hnull : Bin((k : ℕ), c k) (migrantNextState k ⁻¹' {j} \ Set.Iic (k : ℕ)) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (binomial_compl_Iic_eq_zero (k : ℕ) (c k))
  calc
    Bin((k : ℕ), c k) (migrantNextState k ⁻¹' {j})
      = Bin((k : ℕ), c k) (migrantNextState k ⁻¹' {j} ∩ Set.Iic (k : ℕ)) +
          Bin((k : ℕ), c k) (migrantNextState k ⁻¹' {j} \ Set.Iic (k : ℕ)) := by
          rw [← measure_union (Disjoint.inter_left' _ disjoint_sdiff_self_right) .of_discrete,
            Set.inter_union_sdiff]
    _ = Bin((k : ℕ), c k) {(k : ℕ) + 1 - (j : ℕ)} := by
          rw [hnull, add_zero, preimage_migrantNextState_singleton_of_le hj]

/-- Real-valued transition probability `(migrantKernel c k).real {j}` for `j ≤ k + 1`. -/
theorem migrantKernel_real_singleton_of_le (c : ℕ+ → unitInterval) {k j : ℕ+}
    (hj : j ≤ k + 1) :
    (migrantKernel c k).real {j} = Bin((k : ℕ), c k).real {(k : ℕ) + 1 - (j : ℕ)} := by
  simp only [Measure.real, migrantKernel_apply_singleton_of_le c hj]

/-- Real-valued transition probability indexed directly by the drop `y ≤ k`. -/
theorem migrantKernel_real_migrantNextState (c : ℕ+ → unitInterval) {k : ℕ+} {y : ℕ}
    (hy : y ≤ (k : ℕ)) :
    (migrantKernel c k).real {migrantNextState k y} =
      ((k : ℕ).choose y : ℝ) * (c k : ℝ) ^ y * (1 - (c k : ℝ)) ^ ((k : ℕ) - y) := by
  rw [migrantKernel_real_singleton_of_le c (migrantNextState_le_add_one k y),
    coe_migrantNextState_of_le hy]
  have hsub : (k : ℕ) + 1 - ((k : ℕ) + 1 - y) = y := by omega
  rw [hsub, binomial_real_singleton]

/-- Upward skip-freeness: `migrantKernel c k` assigns zero mass to every state `j > k + 1`. -/
theorem migrantKernel_apply_singleton_eq_zero_of_gt (c : ℕ+ → unitInterval) {k j : ℕ+}
    (hj : k + 1 < j) : migrantKernel c k {j} = 0 := by
  rw [migrantKernel_apply, Measure.map_apply .of_discrete (measurableSet_singleton j)]
  have hemp : migrantNextState k ⁻¹' {j} = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦
      (migrantNextState_le_add_one k y).not_gt (Set.mem_singleton_iff.mp hy ▸ hj)
  rw [hemp, measure_empty]

/-- Real-valued upward skip-freeness: `(migrantKernel c k).real {j} = 0` for `j > k + 1`. -/
theorem migrantKernel_real_singleton_eq_zero_of_gt (c : ℕ+ → unitInterval) {k j : ℕ+}
    (hj : k + 1 < j) : (migrantKernel c k).real {j} = 0 := by
  rw [Measure.real, migrantKernel_apply_singleton_eq_zero_of_gt c hj, ENNReal.toReal_zero]

/-- Probability of stepping from `k` to `k + 1` (zero deaths in generation `n + 1`). -/
theorem migrantKernel_apply_add_one (c : ℕ+ → unitInterval) (k : ℕ+) :
    migrantKernel c k {k + 1} = ENNReal.ofReal ((1 - (c k : ℝ)) ^ (k : ℕ)) := by
  rw [migrantKernel_apply_singleton_of_le c le_rfl]
  have hsub : (k : ℕ) + 1 - ((k + 1 : ℕ+) : ℕ) = 0 := by simp [PNat.add_coe]
  rw [hsub, binomial_singleton]
  simp

/-- Probability of collapsing from `k` to `1` in one step (all `k` individuals die). -/
theorem migrantKernel_apply_one (c : ℕ+ → unitInterval) (k : ℕ+) :
    migrantKernel c k {1} = ENNReal.ofReal ((c k : ℝ) ^ (k : ℕ)) := by
  have hle : (1 : ℕ+) ≤ k + 1 := bot_le
  rw [migrantKernel_apply_singleton_of_le c hle, PNat.one_coe, Nat.add_sub_cancel,
    binomial_singleton]
  simp

/-- Outside `{1, …, k + 1}`, `migrantKernel c k` puts zero mass. -/
theorem migrantKernel_compl_Iic_add_one (c : ℕ+ → unitInterval) (k : ℕ+) :
    migrantKernel c k (Set.Iic (k + 1))ᶜ = 0 := by
  rw [migrantKernel_apply, Measure.map_apply .of_discrete .of_discrete]
  have hemp : migrantNextState k ⁻¹' (Set.Iic (k + 1))ᶜ = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ hy (migrantNextState_le_add_one k y)
  rw [hemp, measure_empty]

/-! ### Integration and moments of `migrantKernel` -/

section Moments

variable {E : Type*} [NormedAddCommGroup E]

/-- Every function `f : ℕ+ → E` is integrable under `migrantKernel c k` because each row is
finitely supported. -/
theorem integrable_migrantKernel (c : ℕ+ → unitInterval) (k : ℕ+) (f : ℕ+ → E) :
    Integrable f (migrantKernel c k) := by
  rw [migrantKernel_apply, integrable_map_measure .of_discrete .of_discrete]
  exact integrable_binomial (f ∘ migrantNextState k)

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Bochner integral against `migrantKernel c k` expanded over drops `y ∈ {0, …, k}`. -/
theorem integral_migrantKernel (c : ℕ+ → unitInterval) (k : ℕ+) (f : ℕ+ → E) :
    ∫ x, f x ∂migrantKernel c k =
      ∑ y ∈ Finset.Iic (k : ℕ),
        (Bin((k : ℕ), c k).real {y}) • f (migrantNextState k y) := by
  rw [migrantKernel_apply, integral_map .of_discrete .of_discrete, integral_binomial]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [binomial_real_singleton]

end Moments

/-- Lebesgue integral against `migrantKernel c k` expanded over drops `y ∈ {0, …, k}`. -/
theorem lintegral_migrantKernel (c : ℕ+ → unitInterval) (k : ℕ+) (f : ℕ+ → ℝ≥0∞) :
    ∫⁻ x, f x ∂migrantKernel c k =
      ∑ y ∈ Finset.Iic (k : ℕ), Bin((k : ℕ), c k) {y} * f (migrantNextState k y) := by
  conv_lhs =>
    rw [migrantKernel_apply, lintegral_map .of_discrete .of_discrete, binomial_eq_sum_dirac,
      lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ .of_discrete, smul_eq_mul, ← binomial_singleton]

private lemma sum_binomial_mul_coe (n : ℕ) (p : unitInterval) :
    ∑ y ∈ Finset.Iic n, Bin(n, p).real {y} * (y : ℝ) = (n : ℝ) * (p : ℝ) := by
  have h := integral_of_hasLaw_binomial (n := n) (p := p)
    (X := fun y : ℕ ↦ (y : ℝ)) (P := Bin(n, p)) ⟨.of_discrete, rfl⟩
  rw [integral_binomial] at h
  simpa only [binomial_real_singleton, smul_eq_mul, mul_comm (p : ℝ) (n : ℝ)] using h

private lemma sum_binomial_eq_one (n : ℕ) (p : unitInterval) :
    ∑ y ∈ Finset.Iic n, Bin(n, p).real {y} = 1 := by
  have h : ∫ _x : ℕ, (1 : ℝ) ∂Bin(n, p) = 1 := by simp
  rw [integral_binomial] at h
  simpa only [binomial_real_singleton, smul_eq_mul, mul_one] using h

private lemma sum_binomial_mul_choose_two (n : ℕ) (p : unitInterval) :
    ∑ y ∈ Finset.Iic n, Bin(n, p).real {y} * ((y : ℝ) * ((y : ℝ) - 1)) =
      (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 := by
  rw [← Nat.range_succ_eq_Iic]
  rcases n with _ | m
  · simp
  rcases m with _ | n
  · simp [Finset.sum_range_succ]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, Nat.cast_zero, Nat.cast_one, sub_self, zero_mul, mul_zero, add_zero]
  have hterm (x : ℕ) (_hx : x ∈ Finset.range (n + 1)) :
      Bin(n + 2, p).real {x + 2} * (((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1)) =
        ((n + 2 : ℝ) * ((n + 2 : ℝ) - 1) * (p : ℝ) ^ 2) *
          ((n.choose x : ℝ) * (p : ℝ) ^ x * (1 - (p : ℝ)) ^ (n - x)) := by
    rw [binomial_real_singleton]
    have h1 := Nat.add_one_mul_choose_eq (n + 1) (x + 1)
    have h2 := Nat.add_one_mul_choose_eq n x
    have hch : ((n + 2).choose (x + 2) : ℝ) * ((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1) =
        (n + 2 : ℝ) * ((n + 2 : ℝ) - 1) * (n.choose x : ℝ) := by
      have hnat : (n + 2) * (n + 1) * n.choose x = (n + 2).choose (x + 2) * (x + 2) * (x + 1) := by
        calc
          (n + 2) * (n + 1) * n.choose x
            = (n + 2) * ((n + 1) * n.choose x) := by ring
          _ = (n + 2) * ((n + 1).choose (x + 1) * (x + 1)) := by rw [h2]
          _ = ((n + 2) * (n + 1).choose (x + 1)) * (x + 1) := by ring
          _ = (n + 2).choose (x + 2) * (x + 2) * (x + 1) := by rw [h1]
      have hreal : ((n + 2 : ℝ) * (n + 1 : ℝ) * (n.choose x : ℝ)) =
          ((n + 2).choose (x + 2) : ℝ) * (x + 2 : ℝ) * (x + 1 : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal ⊢
      linarith
    have hsub : n + 2 - (x + 2) = n - x := by omega
    rw [hsub]
    calc
      ((n + 2).choose (x + 2) : ℝ) * (p : ℝ) ^ (x + 2) * (1 - (p : ℝ)) ^ (n - x) *
          (((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1))
        = (((n + 2).choose (x + 2) : ℝ) * ((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1)) *
            ((p : ℝ) ^ 2 * (p : ℝ) ^ x * (1 - (p : ℝ)) ^ (n - x)) := by ring
      _ = ((n + 2 : ℝ) * ((n + 2 : ℝ) - 1) * (n.choose x : ℝ)) *
            ((p : ℝ) ^ 2 * (p : ℝ) ^ x * (1 - (p : ℝ)) ^ (n - x)) := by rw [hch]
      _ = ((n + 2 : ℝ) * ((n + 2 : ℝ) - 1) * (p : ℝ) ^ 2) *
            ((n.choose x : ℝ) * (p : ℝ) ^ x * (1 - (p : ℝ)) ^ (n - x)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.range_succ_eq_Iic]
  have hone := sum_binomial_eq_one n p
  simp only [binomial_real_singleton] at hone
  rw [hone, mul_one]
  push_cast
  ring

/-- One-step mean of the population size under `migrantKernel c k`:
`𝔼_k[X_1] = 1 + k (1 - c(k))`. -/
theorem integral_coe_migrantKernel (c : ℕ+ → unitInterval) (k : ℕ+) :
    ∫ x : ℕ+, (x : ℝ) ∂migrantKernel c k = 1 + (k : ℝ) * (1 - (c k : ℝ)) := by
  rw [integral_migrantKernel]
  have hcongr :
      ∑ y ∈ Finset.Iic (k : ℕ), Bin((k : ℕ), c k).real {y} • ((migrantNextState k y : ℕ) : ℝ) =
        ∑ y ∈ Finset.Iic (k : ℕ),
          (((k : ℝ) + 1) * Bin((k : ℕ), c k).real {y} -
            Bin((k : ℕ), c k).real {y} * (y : ℝ)) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hle : y ≤ (k : ℕ) := Finset.mem_Iic.mp hy
    rw [coe_migrantNextState_of_le hle, smul_eq_mul, Nat.cast_sub (by omega), Nat.cast_add,
      Nat.cast_one]
    ring
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_binomial_eq_one,
    sum_binomial_mul_coe]
  ring

/-- One-step centered second moment (variance) under `migrantKernel c k`:
`𝔼_k[(X_1 - (1 + k (1 - c(k))))^2] = k c(k) (1 - c(k))`. -/
theorem integral_sq_sub_mean_migrantKernel (c : ℕ+ → unitInterval) (k : ℕ+) :
    ∫ x : ℕ+, ((x : ℝ) - (1 + (k : ℝ) * (1 - (c k : ℝ)))) ^ 2 ∂migrantKernel c k =
      (k : ℝ) * (c k : ℝ) * (1 - (c k : ℝ)) := by
  rw [integral_migrantKernel]
  set p : ℝ := (c k : ℝ)
  set n : ℕ := (k : ℕ)
  have hcongr :
      ∑ y ∈ Finset.Iic n,
          Bin(n, c k).real {y} •
            (((migrantNextState k y : ℕ) : ℝ) - (1 + (n : ℝ) * (1 - p))) ^ 2 =
        ∑ y ∈ Finset.Iic n,
          (Bin(n, c k).real {y} * ((y : ℝ) * ((y : ℝ) - 1)) +
            (1 - 2 * (n : ℝ) * p) * (Bin(n, c k).real {y} * (y : ℝ)) +
            ((n : ℝ) * p) ^ 2 * Bin(n, c k).real {y}) := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hle : y ≤ n := Finset.mem_Iic.mp hy
    rw [coe_migrantNextState_of_le hle, smul_eq_mul, Nat.cast_sub (by omega), Nat.cast_add,
      Nat.cast_one]
    ring
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_binomial_mul_choose_two, sum_binomial_mul_coe, sum_binomial_eq_one]
  ring

/-! ### Irreducibility on `ℕ+` -/

/-- When `0 < c k < 1` for every `k : ℕ+`, `migrantKernel c` is irreducible with respect to
counting measure on `ℕ+`. -/
theorem isIrreducible_migrantKernel {c : ℕ+ → unitInterval}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1) :
    (migrantKernel c).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hreach_one (x : ℕ+) : (migrantKernel c).Reaches x 1 := by
    refine Kernel.reaches_of_pos ?_
    rw [migrantKernel_apply_one, ENNReal.ofReal_pos]
    exact pow_pos (hc x).1 (x : ℕ)
  have hstep_up (z : ℕ+) : (migrantKernel c).Reaches z (z + 1) := by
    refine Kernel.reaches_of_pos ?_
    rw [migrantKernel_apply_add_one, ENNReal.ofReal_pos]
    exact pow_pos (sub_pos.mpr (hc z).2) (z : ℕ)
  have hreach_from_one : ∀ y : ℕ+, (migrantKernel c).Reaches 1 y := by
    intro y
    induction y using PNat.recOn with
    | one => exact Kernel.Reaches.refl 1
    | succ z ih => exact ih.trans (hstep_up z)
  exact fun x y ↦ (hreach_one x).trans (hreach_from_one y)

/-! ### Coupled drop process, path law, upward skip-freeness, and transience escape -/

/-- Generation drop `Y_n` extracted from a population path `ω : ℕ → ℕ+`: `pathDrop ω 0 = 0` and
`pathDrop ω (n + 1) = ω n + 1 - ω (n + 1)`. -/
@[expose] def pathDrop (ω : ℕ → ℕ+) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (ω n : ℕ) + 1 - (ω (n + 1) : ℕ)

@[simp, grind =]
theorem pathDrop_zero (ω : ℕ → ℕ+) : pathDrop ω 0 = 0 := rfl

@[simp, grind =]
theorem pathDrop_succ (ω : ℕ → ℕ+) (n : ℕ) :
    pathDrop ω (n + 1) = (ω n : ℕ) + 1 - (ω (n + 1) : ℕ) := rfl

/-- Measurability of `pathDrop · n` on path space `ℕ → ℕ+`. -/
@[fun_prop]
theorem measurable_pathDrop (n : ℕ) : Measurable fun ω : ℕ → ℕ+ ↦ pathDrop ω n := by
  cases n with
  | zero => exact measurable_const
  | succ m =>
    have hm1 : Measurable fun ω : ℕ → ℕ+ ↦ (ω m : ℕ) :=
      Measurable.of_discrete.comp (measurable_pi_apply m)
    have hm2 : Measurable fun ω : ℕ → ℕ+ ↦ (ω (m + 1) : ℕ) :=
      Measurable.of_discrete.comp (measurable_pi_apply (m + 1))
    exact (hm1.add_const 1).sub hm2

/-- Under the increment relation `X_{n + 1} = X_n - Y_{n + 1} + 1` in `ℤ`, `Y_{n + 1} ≤ X_n` and
`X_{n + 1} = migrantNextState (X_n) (Y_{n + 1})` pointwise. -/
theorem eq_migrantNextState_of_intCast_step {x₁ x₂ : ℕ+} {y : ℕ}
    (h : ((x₂ : ℕ) : ℤ) = ((x₁ : ℕ) : ℤ) - (y : ℤ) + 1) :
    y ≤ (x₁ : ℕ) ∧ y = (x₁ : ℕ) + 1 - (x₂ : ℕ) ∧ x₂ = migrantNextState x₁ y := by
  have hx₂ : 1 ≤ (x₂ : ℕ) := x₂.pos
  have hle : y ≤ (x₁ : ℕ) := by omega
  refine ⟨hle, by omega, ?_⟩
  apply PNat.eq
  rw [coe_migrantNextState_of_le hle]
  omega

/-- Equivalence between `IsMarkovChain ℱ X (migrantKernel c) P` and the binomial conditional
distribution of `Y_{n + 1}` given `ℱ n` whenever `X_{n + 1} = X_n - Y_{n + 1} + 1` holds. -/
theorem isMarkovChain_migrantKernel_iff_condExp_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {Y : ℕ → Ω → ℕ} {c : ℕ+ → unitInterval} {P : Measure Ω}
    [IsFiniteMeasure P] (hadapt : Adapted ℱ X)
    (hstep : ∀ (n : ℕ) (ω : Ω),
      ((X (n + 1) ω : ℕ) : ℤ) = ((X n ω : ℕ) : ℤ) - (Y (n + 1) ω : ℤ) + 1) :
    IsMarkovChain ℱ X (migrantKernel c) P ↔
      ∀ (n : ℕ) (g : ℕ → ℝ), (∃ C : ℝ, ∀ y, ‖g y‖ ≤ C) →
        P[fun ω ↦ g (Y (n + 1) ω) | ℱ n] =ᵐ[P]
          fun ω ↦ ∫ y, g y ∂Bin((X n ω : ℕ), c (X n ω)) := by
  constructor
  · intro hMC n g ⟨C, hC⟩
    -- Express `g (Y (n + 1) ω)` via `(X n ω, X (n + 1) ω)` by conditioning on each value of `X n`.
    have hY_eq (ω : Ω) : Y (n + 1) ω = (X n ω : ℕ) + 1 - (X (n + 1) ω : ℕ) :=
      (eq_migrantNextState_of_intCast_step (hstep n ω)).2.1
    have hY_meas : Measurable (Y (n + 1)) := by
      have h1 : Measurable fun ω ↦ (X n ω : ℕ) :=
        Measurable.of_discrete.comp (hadapt n |>.mono (ℱ.le n) le_rfl)
      have h2 : Measurable fun ω ↦ (X (n + 1) ω : ℕ) :=
        Measurable.of_discrete.comp (hadapt (n + 1) |>.mono (ℱ.le (n + 1)) le_rfl)
      have hsub : Y (n + 1) = fun ω ↦ (X n ω : ℕ) + 1 - (X (n + 1) ω : ℕ) := funext hY_eq
      rw [hsub]
      exact (h1.add_const 1).sub h2
    have hLHS_int : Integrable (fun ω ↦ g (Y (n + 1) ω)) P :=
      ⟨((Measurable.of_discrete : Measurable g).comp hY_meas).aestronglyMeasurable,
        .of_bounded (Eventually.of_forall fun ω ↦ hC (Y (n + 1) ω))⟩
    have hRHS_sm : StronglyMeasurable[ℱ n]
        (fun ω ↦ ∫ y, g y ∂Bin((X n ω : ℕ), c (X n ω))) :=
      (StronglyMeasurable.of_discrete :
        StronglyMeasurable fun x : ℕ+ ↦ ∫ y, g y ∂Bin((x : ℕ), c x)).comp_measurable (hadapt n)
    have hRHS_int : Integrable (fun ω ↦ ∫ y, g y ∂Bin((X n ω : ℕ), c (X n ω))) P := by
      refine ⟨hRHS_sm.mono (ℱ.le n) |>.aestronglyMeasurable, .of_bounded (C := C) ?_⟩
      exact Eventually.of_forall fun ω ↦ by
        simpa using norm_integral_le_of_norm_le_const
          (μ := Bin((X n ω : ℕ), c (X n ω))) (Eventually.of_forall hC)
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) hLHS_int
      (fun s _ _ ↦ hRHS_int.integrableOn) (fun s hs _ ↦ ?_) hRHS_sm.aestronglyMeasurable).symm
    -- Decompose `s` over countable fibers `s ∩ {ω | X n ω = k}`.
    have hfib (k : ℕ+) : MeasurableSet[ℱ n] (s ∩ {ω | X n ω = k}) :=
      hs.inter ((measurableSet_singleton k).preimage (hadapt n))
    have hfib_eq (k : ℕ+) :
        ∫ ω in s ∩ {ω | X n ω = k}, (∫ y, g y ∂Bin((X n ω : ℕ), c (X n ω))) ∂P =
          ∫ ω in s ∩ {ω | X n ω = k}, g (Y (n + 1) ω) ∂P := by
      let fk : ℕ+ → ℝ := fun x' ↦ g ((k : ℕ) + 1 - (x' : ℕ))
      have hfk_bdd : ∃ B : ℝ, ∀ x', ‖fk x'‖ ≤ B := ⟨C, fun x' ↦ hC _⟩
      have hce := hMC.condExp_eq n fk .of_discrete hfk_bdd
      have hXn1 : Measurable (X (n + 1)) := hadapt (n + 1) |>.mono (ℱ.le (n + 1)) le_rfl
      have hfk_int : Integrable (fun ω ↦ fk (X (n + 1) ω)) P :=
        ⟨((Measurable.of_discrete : Measurable fk).comp hXn1).aestronglyMeasurable,
          .of_bounded (Eventually.of_forall fun ω ↦ hC _)⟩
      have hset := setIntegral_condExp (ℱ.le n) hfk_int (hfib k)
      have hfg_on : EqOn (fun ω ↦ g (Y (n + 1) ω)) (fun ω ↦ fk (X (n + 1) ω))
          (s ∩ {ω | X n ω = k}) := fun ω hω ↦ by
        have hx : X n ω = k := hω.2
        dsimp only [fk]
        rw [hY_eq ω, hx]
      have hint_eq (x' : ℕ+) (hx' : x' = k) :
          ∫ z, fk z ∂migrantKernel c x' = ∫ y, g y ∂Bin((x' : ℕ), c x') := by
        subst hx'
        rw [integral_migrantKernel, integral_binomial]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hle : y ≤ (x' : ℕ) := Finset.mem_Iic.mp hy
        have hsub : (x' : ℕ) + 1 - (migrantNextState x' y : ℕ) = y := by
          rw [coe_migrantNextState_of_le hle]; omega
        simp only [fk, hsub, binomial_real_singleton, smul_eq_mul]
      have hSm : MeasurableSet (s ∩ {ω | X n ω = k}) := ℱ.le n _ (hfib k)
      rw [← (setIntegral_congr_fun hSm fun ω hω ↦ hint_eq (X n ω) hω.2),
        ← (setIntegral_congr_ae hSm (hce.mono fun ω hω _ ↦ hω)),
        hset, setIntegral_congr_fun hSm hfg_on.symm]
    have hdisj : Pairwise (Disjoint on fun k : ℕ+ ↦ s ∩ {ω | X n ω = k}) :=
      fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
    have hunion : (⋃ k : ℕ+, s ∩ {ω | X n ω = k}) = s := by
      ext ω; simp
    have hm_fib : ∀ k : ℕ+, MeasurableSet (s ∩ {ω | X n ω = k}) :=
      fun k ↦ ℱ.le n _ (hfib k)
    rw [← hunion, integral_iUnion hm_fib hdisj hRHS_int.integrableOn,
      integral_iUnion hm_fib hdisj hLHS_int.integrableOn]
    exact tsum_congr hfib_eq
  · intro hbin
    refine ⟨hadapt, fun n f _ ⟨C, hC⟩ ↦ ?_⟩
    have hRHS_sm : StronglyMeasurable[ℱ n] (fun ω ↦ ∫ z, f z ∂migrantKernel c (X n ω)) :=
      (StronglyMeasurable.of_discrete :
        StronglyMeasurable fun x : ℕ+ ↦ ∫ z, f z ∂migrantKernel c x).comp_measurable (hadapt n)
    have hRHS_int : Integrable (fun ω ↦ ∫ z, f z ∂migrantKernel c (X n ω)) P := by
      refine ⟨hRHS_sm.mono (ℱ.le n) |>.aestronglyMeasurable, .of_bounded (C := C) ?_⟩
      exact Eventually.of_forall fun ω ↦ by
        simpa using norm_integral_le_of_norm_le_const
          (μ := migrantKernel c (X n ω)) (Eventually.of_forall hC)
    have hXn1 : Measurable (X (n + 1)) := hadapt (n + 1) |>.mono (ℱ.le (n + 1)) le_rfl
    have hLHS_int : Integrable (fun ω ↦ f (X (n + 1) ω)) P :=
      ⟨((Measurable.of_discrete : Measurable f).comp hXn1).aestronglyMeasurable,
        .of_bounded (Eventually.of_forall fun ω ↦ hC (X (n + 1) ω))⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) hLHS_int
      (fun s _ _ ↦ hRHS_int.integrableOn) (fun s hs _ ↦ ?_) hRHS_sm.aestronglyMeasurable).symm
    have hfib (k : ℕ+) : MeasurableSet[ℱ n] (s ∩ {ω | X n ω = k}) :=
      hs.inter ((measurableSet_singleton k).preimage (hadapt n))
    have hfib_eq (k : ℕ+) :
        ∫ ω in s ∩ {ω | X n ω = k}, (∫ z, f z ∂migrantKernel c (X n ω)) ∂P =
          ∫ ω in s ∩ {ω | X n ω = k}, f (X (n + 1) ω) ∂P := by
      let gk : ℕ → ℝ := fun y ↦ f (migrantNextState k y)
      have hce := hbin n gk ⟨C, fun y ↦ hC _⟩
      have hY_eq (ω : Ω) : Y (n + 1) ω = (X n ω : ℕ) + 1 - (X (n + 1) ω : ℕ) :=
        (eq_migrantNextState_of_intCast_step (hstep n ω)).2.1
      have hY_meas : Measurable (Y (n + 1)) := by
        have h1 : Measurable fun ω ↦ (X n ω : ℕ) :=
          Measurable.of_discrete.comp (hadapt n |>.mono (ℱ.le n) le_rfl)
        have h2 : Measurable fun ω ↦ (X (n + 1) ω : ℕ) :=
          Measurable.of_discrete.comp hXn1
        have hsub : Y (n + 1) = fun ω ↦ (X n ω : ℕ) + 1 - (X (n + 1) ω : ℕ) := funext hY_eq
        rw [hsub]
        exact (h1.add_const 1).sub h2
      have hgk_int : Integrable (fun ω ↦ gk (Y (n + 1) ω)) P :=
        ⟨((Measurable.of_discrete : Measurable gk).comp hY_meas).aestronglyMeasurable,
          .of_bounded (Eventually.of_forall fun ω ↦ hC _)⟩
      have hset := setIntegral_condExp (ℱ.le n) hgk_int (hfib k)
      have hSm : MeasurableSet (s ∩ {ω | X n ω = k}) := ℱ.le n _ (hfib k)
      have hfg_on : EqOn (fun ω ↦ gk (Y (n + 1) ω)) (fun ω ↦ f (X (n + 1) ω))
          (s ∩ {ω | X n ω = k}) := fun ω hω ↦ by
        have hnx := (eq_migrantNextState_of_intCast_step (hstep n ω)).2.2
        have hx : X n ω = k := hω.2
        dsimp only [gk]
        rw [← hx, ← hnx]
      have hint_on : EqOn (fun ω ↦ ∫ z, f z ∂migrantKernel c (X n ω))
          (fun ω ↦ ∫ y, gk y ∂Bin((X n ω : ℕ), c (X n ω))) (s ∩ {ω | X n ω = k}) :=
        fun ω hω ↦ by
          have hx : X n ω = k := hω.2
          dsimp only [gk]
          rw [hx, migrantKernel_apply, integral_map .of_discrete .of_discrete]
      rw [setIntegral_congr_fun hSm hint_on,
        ← (setIntegral_congr_ae hSm (hce.mono fun ω hω _ ↦ hω)),
        hset, setIntegral_congr_fun hSm hfg_on]
    have hdisj : Pairwise (Disjoint on fun k : ℕ+ ↦ s ∩ {ω | X n ω = k}) :=
      fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
    have hunion : (⋃ k : ℕ+, s ∩ {ω | X n ω = k}) = s := by ext ω; simp
    have hm_fib : ∀ k : ℕ+, MeasurableSet (s ∩ {ω | X n ω = k}) :=
      fun k ↦ ℱ.le n _ (hfib k)
    rw [← hunion, integral_iUnion hm_fib hdisj hRHS_int.integrableOn,
      integral_iUnion hm_fib hdisj hLHS_int.integrableOn]
    exact tsum_congr hfib_eq

/-- Any filtered Markov chain `X : ℕ → Ω → ℕ+` on a finite measure space has path law
`markovChainLaw (P.map (X 0)) κ`. -/
theorem hasLaw_markovChainLaw_of_isMarkovChain
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {κ : Kernel ℕ+ ℕ+} [IsMarkovKernel κ] {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X κ P) :
    HasLaw (fun ω n ↦ X n ω) (markovChainLaw (P.map (X 0)) κ) P := by
  have hX_sm : ∀ n, StronglyMeasurable (X n) :=
    fun n ↦ (hMC.adapted n).stronglyMeasurable.mono (ℱ.le n)
  rw [hasLaw_markovChainLaw_iff_isMarkovChain_natural (P.map (X 0)) hX_sm]
  refine ⟨rfl, hMC.mono ?_
    (Filtration.adapted_of_eq_comap_prefix (Filtration.natural_eq_comap_prefix X hX_sm))⟩
  intro n
  dsimp only [Filtration.natural]
  exact iSup₂_le fun j hj ↦ ((hMC.adapted j).mono (ℱ.mono hj) le_rfl).comap_le

/-- Under `markovChainLaw ν (migrantKernel c)`, almost every trajectory satisfies the upward
skip-free bound `ω (n + 1) ≤ ω n + 1` for all `n : ℕ`. -/
theorem ae_step_le_add_one_markovChainLaw (ν : Measure ℕ+) (c : ℕ+ → unitInterval) :
    ∀ᵐ ω ∂markovChainLaw ν (migrantKernel c), ∀ n : ℕ, ω (n + 1) ≤ ω n + 1 := by
  rw [ae_all_iff]
  intro n
  have hshift :
      {ω : ℕ → ℕ+ | ¬ ω (n + 1) ≤ ω n + 1} =
        (shift ℕ+)^[n] ⁻¹' {ω : ℕ → ℕ+ | ¬ ω 1 ≤ ω 0 + 1} := by
    ext ω
    simp [shift_iterate_apply, Nat.add_comm 1 n]
  have hm0 : MeasurableSet {ω : ℕ → ℕ+ | ¬ ω 1 ≤ ω 0 + 1} :=
    (measurableSet_le (measurable_pi_apply 1)
      ((measurable_pi_apply 0).add_const 1)).compl
  have hmn : MeasurableSet {ω : ℕ → ℕ+ | ¬ ω (n + 1) ≤ ω n + 1} := by
    rw [hshift]
    exact hm0.preimage (measurable_shift_iterate n)
  rw [ae_iff, Measure.markovChainLaw_eq_comp, Measure.bind_apply hmn (Kernel.aemeasurable _)]
  refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hmn)).mpr
    (Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [Kernel.markovChainKernel_apply, hshift,
    ← Measure.map_apply (measurable_shift_iterate n) hm0,
    Measure.markovChainLaw_map_shift_iterate, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hm0 (Kernel.aemeasurable _)]
  refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hm0)).mpr
    (Eventually.of_forall fun k ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [Kernel.markovChainKernel_apply]
  have h0 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac k) (migrantKernel c), ω 0 = k := by
    rw [ae_iff]
    change markovChainLaw (Measure.dirac k) (migrantKernel c)
      ((fun ω : ℕ → ℕ+ ↦ ω 0) ⁻¹' ({k} : Set ℕ+)ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton k).compl,
      Measure.markovChainLaw_map_eval, pow_zero, Measure.dirac_bind (Kernel.measurable _),
      Kernel.one_def, Kernel.id_apply]
    simp
  have h1 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac k) (migrantKernel c), ω 1 ≤ k + 1 := by
    have hm1 : MeasurableSet (Set.Iic (k + 1)) := .of_discrete
    rw [ae_iff]
    change markovChainLaw (Measure.dirac k) (migrantKernel c)
      ((fun ω : ℕ → ℕ+ ↦ ω 1) ⁻¹' (Set.Iic (k + 1))ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply 1) hm1.compl,
      Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (migrantKernel c).measurable]
    exact migrantKernel_compl_Iic_add_one c k
  rw [← ae_iff]
  filter_upwards [h0, h1] with ω hω0 hω1
  simpa [hω0] using hω1

/-- Under `markovChainLaw ν (migrantKernel c)`, almost surely at every generation `n`,
`pathDrop ω (n + 1) ≤ ω n` and `(ω (n + 1) : ℤ) = (ω n : ℤ) - (pathDrop ω (n + 1) : ℤ) + 1`. -/
theorem ae_intCast_step_pathDrop_markovChainLaw (ν : Measure ℕ+) (c : ℕ+ → unitInterval) :
    ∀ᵐ ω ∂markovChainLaw ν (migrantKernel c),
      ∀ n : ℕ, pathDrop ω (n + 1) ≤ (ω n : ℕ) ∧
        ((ω (n + 1) : ℕ) : ℤ) = ((ω n : ℕ) : ℤ) - (pathDrop ω (n + 1) : ℤ) + 1 := by
  filter_upwards [ae_step_le_add_one_markovChainLaw ν c] with ω hω n
  have hle : (ω (n + 1) : ℕ) ≤ (ω n : ℕ) + 1 := by
    simpa [PNat.add_coe] using (show (ω (n + 1) : ℕ) ≤ (ω n + 1 : ℕ+) from hω n)
  have hpos : 1 ≤ (ω (n + 1) : ℕ) := (ω (n + 1)).pos
  simp only [pathDrop_succ]
  omega

/-- If every state of a Markov kernel `κ` on `ℕ+` is transient, then from any initial measure `ν`
almost every trajectory diverges to `+∞`. -/
theorem ae_tendsto_atTop_of_forall_isTransient {κ : Kernel ℕ+ ℕ+} [IsMarkovKernel κ]
    (htrans : ∀ y : ℕ+, κ.IsTransient y) (ν : Measure ℕ+) :
    ∀ᵐ ω ∂markovChainLaw ν κ, Tendsto (fun n : ℕ ↦ ω n) atTop atTop := by
  have hfin_each (y : ℕ+) : ∀ᵐ ω ∂markovChainLaw ν κ, {n : ℕ | ω n = y}.Finite := by
    have hlt := (Kernel.isTransient_iff_return_probability_lt_one (κ := κ) (x := y)).mp (htrans y)
    simpa only [ae_iff, Set.Infinite, not_not] using
      Measure.markovChainLaw_setOf_infinite_setOf_eq_eq_zero ν κ hlt
  filter_upwards [ae_all_iff.mpr hfin_each] with ω hω
  rw [tendsto_atTop_atTop]
  intro L
  have hsub_fin : {n : ℕ | ω n < L}.Finite := by
    refine ((Set.finite_Iio L).biUnion fun y _ ↦ hω y).subset fun n hn ↦ ?_
    exact Set.mem_biUnion hn rfl
  obtain ⟨N, hN⟩ := hsub_fin.bddAbove
  refine ⟨N + 1, fun n hn ↦ le_of_not_gt fun hlt ↦ ?_⟩
  have hle : n ≤ N := hN hlt
  omega

/-- Filtered-process version of `ae_tendsto_atTop_of_forall_isTransient`: if every state of `κ` on
`ℕ+` is transient, any filtered Markov chain `X` with kernel `κ` on a finite measure space diverges
almost surely to `+∞`. -/
theorem IsMarkovChain.ae_tendsto_atTop_of_forall_isTransient
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {κ : Kernel ℕ+ ℕ+} [IsMarkovKernel κ] {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X κ P)
    (htrans : ∀ y : ℕ+, κ.IsTransient y) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X n ω) atTop atTop := by
  have hlaw := hasLaw_markovChainLaw_of_isMarkovChain hMC
  have hae :=
    Papers.arxiv_2304_06478.ae_tendsto_atTop_of_forall_isTransient htrans (P.map (X 0))
  rw [← hlaw.map_eq] at hae
  exact ae_of_ae_map hlaw.aemeasurable hae

/-! ### Mortality scaling limit characterizations (`\eqref{eq:rho}`) -/

/-- For finite `r ≥ 0`, `ENNReal.ofReal (k * c k) → ENNReal.ofReal r` iff `k * c k → r` in `ℝ`. -/
theorem tendsto_ofReal_mul_nhds_ofReal_iff {c : ℕ+ → unitInterval} {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 (ENNReal.ofReal r)) ↔
      Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 r) := by
  constructor
  · intro h
    have hcont := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp h
    simpa only [Function.comp_def, ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (c _).2.1)] using hcont
  · exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp

/-- `ENNReal.ofReal (k * c k) → 0` iff `k * c k → 0` in `ℝ`. -/
theorem tendsto_ofReal_mul_nhds_zero_iff {c : ℕ+ → unitInterval} :
    Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 0) ↔
      Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 0) := by
  simpa using tendsto_ofReal_mul_nhds_ofReal_iff (c := c) le_rfl

/-- `ENNReal.ofReal (k * c k) → ∞` iff `k * c k → +∞` (`atTop`) in `ℝ`. -/
theorem tendsto_ofReal_mul_nhds_top_iff {c : ℕ+ → unitInterval} :
    Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 ∞) ↔
      Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop atTop := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  constructor
  · intro h
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h (Real.toNNReal (max b 0)))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt := hN k hk
    have hlt' : max b 0 < (k : ℝ) * (c k : ℝ) := by
      contrapose! hlt
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (le_max_right b 0)]
      exact ENNReal.ofReal_le_ofReal hlt
    exact (le_max_left b 0).trans hlt'.le
  · intro h y
    filter_upwards [h.eventually_gt_atTop (y : ℝ)] with k hk
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt y.coe_nonneg hk)).mpr hk

end Papers.arxiv_2304_06478
