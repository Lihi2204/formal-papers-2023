module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Does genetic diversity help survival?", arXiv:2307.09940,
   https://arxiv.org/abs/2307.09940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FosterDrift
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Data.PNat.Interval

/-!
# Binomial Catastrophe Comparison Models and Positive Recurrence

This module formalizes the binomial catastrophe comparison Markov chains with unit immigration
($Z \equiv 1$) from Fontes, Machado, and Schinazi (`arXiv:2307.09940`,
`main.tex`). Starting from $X_0 = 1$, at each step from population
size $x \in \mathbb{N}_+$ with death probability $c \in (0, 1)$, the next population size is
$X_n = B_{n-1} + 1$ where $B_{n-1} \sim \mathrm{Binomial}(x, 1 - c)$. Using Foster–Lyapunov drift
with $V(x) = x$, we prove irreducibility, positive recurrence of every state, and existence and
uniqueness of the invariant probability measure in both the constant-$c$ regime and the i.i.d.
random-environment regime ($c_n \sim \mu$ supported on $(0, 1)$).

## Main declarations

* `Papers.arxiv_2307_09940.catastropheStepMeasure`: one-step transition measure on `ℕ+`,
  together with `isProbabilityMeasure_catastropheStepMeasure`, `measurable_catastropheStepMeasure`,
  `catastropheStepMeasure_apply_one`, `catastropheStepMeasure_apply_succ`,
  `catastropheStepMeasure_apply_eq_zero_of_gt`, and `tsum_catastropheStepMeasure_real_mul_coe`.
* `Papers.arxiv_2307_09940.constCatastropheKernel`: constant-$c$ catastrophe Markov kernel on
  `ℕ+`, with `isMarkovKernel_constCatastropheKernel`, `isIrreducible_constCatastropheKernel`,
  `isPositiveRecurrent_constCatastropheKernel`, and `existsUnique_invariant_constCatastropheKernel`.
* `Papers.arxiv_2307_09940.randomEnvCatastropheKernel`: random-environment catastrophe Markov
  kernel on `ℕ+`, with `isMarkovKernel_randomEnvCatastropheKernel`,
  `isIrreducible_randomEnvCatastropheKernel`, `isPositiveRecurrent_randomEnvCatastropheKernel`, and
  `existsUnique_invariant_randomEnvCatastropheKernel`.
* `Papers.arxiv_2307_09940.exists_positiveRecurrent_catastropheChains`: joint non-vacuity witness
  instantiating both `constCatastropheKernel (1 / 2)` and
  `randomEnvCatastropheKernel (TauCeti.Probability.uniformMeasure 0 (1 / 2))`.

## Source correspondence

* `main.tex` (Section 3, lines 141–152):
  * One-step transition law $X_n = B_{n-1} + 1$: `catastropheStepMeasure`.
  * Constant death probability $c \in (0, 1)$ (`main.tex` line 149): `constCatastropheKernel`,
    `isPositiveRecurrent_constCatastropheKernel`, `existsUnique_invariant_constCatastropheKernel`.
  * Random environment $(c_n)$ on $(0, 1)$ (`main.tex` line 151): `randomEnvCatastropheKernel`,
    `isPositiveRecurrent_randomEnvCatastropheKernel`,
    `existsUnique_invariant_randomEnvCatastropheKernel`.

## Formalization Notes

* In `main.tex` line 145, the conditional distribution of $B_{n-1}$
  in the recursion $X_n = B_{n-1} + Z_n$ is written as $\mathrm{Binomial}(X_n, 1 - c_n)$ rather than
  $\mathrm{Binomial}(X_{n-1}, 1 - c_n)$. In `catastropheStepMeasure`, the binomial trial count is
  the previous population size $x = X_{n-1} \in \mathbb{N}_+$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2307_09940

/-- Discrete measurable space structure on `ℕ+`. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-- Singletons in `ℕ+` are measurable under the discrete measurable space structure. -/
scoped instance instMeasurableSingletonClassPNat : MeasurableSingletonClass ℕ+ := ⟨fun _ ↦ trivial⟩

/-! ### 1. One-step binomial catastrophe transition measure -/

/-- One-step transition distribution on `ℕ+` for the binomial catastrophe chain with unit
immigration (`Z ≡ 1`): from population size `x : ℕ+` and death probability `c ∈ [0, 1]`, the
next population size is `B + 1` where `B ~ \mathrm{Binomial}(x, 1 - c)`. Outside `[0, 1]`,
`1 - c` is clamped to `[0, 1]` via `Set.projIcc`. -/
noncomputable def catastropheStepMeasure (x : ℕ+) (c : ℝ) : Measure ℕ+ :=
  (binomial (x : ℕ) (Set.projIcc 0 1 zero_le_one (1 - c))).map Nat.succPNat

/-- Definitional expansion of `catastropheStepMeasure`. -/
theorem catastropheStepMeasure_def (x : ℕ+) (c : ℝ) :
    catastropheStepMeasure x c =
      (binomial (x : ℕ) (Set.projIcc 0 1 zero_le_one (1 - c))).map Nat.succPNat := rfl

/-- Evaluates `catastropheStepMeasure x c` on a singleton `{y}` via `ProbabilityTheory.binomial`. -/
@[simp, grind =]
theorem catastropheStepMeasure_apply_singleton (x y : ℕ+) (c : ℝ) :
    catastropheStepMeasure x c {y} =
      binomial (x : ℕ) (Set.projIcc 0 1 zero_le_one (1 - c)) {y.natPred} := by
  rw [catastropheStepMeasure_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
  congr 1
  ext k
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by rw [← h, Nat.natPred_succPNat], fun h ↦ by rw [h, PNat.succPNat_natPred]⟩

/-- `catastropheStepMeasure x c` is a probability measure on `ℕ+` for all `x : ℕ+` and `c : ℝ`. -/
instance isProbabilityMeasure_catastropheStepMeasure (x : ℕ+) (c : ℝ) :
    IsProbabilityMeasure (catastropheStepMeasure x c) :=
  ⟨by rw [catastropheStepMeasure_def, Measure.map_apply Measurable.of_discrete MeasurableSet.univ]
      simp⟩

/-- For each `x : ℕ+`, `c ↦ catastropheStepMeasure x c` is measurable into `Measure ℕ+`. -/
theorem measurable_catastropheStepMeasure (x : ℕ+) : Measurable (catastropheStepMeasure x) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hp : Measurable fun c : ℝ ↦ (Set.projIcc 0 1 zero_le_one (1 - c) : ℝ) :=
    (continuous_subtype_val.comp
      (continuous_projIcc.comp (continuous_const.sub continuous_id))).measurable
  simp_rw [catastropheStepMeasure_def,
    Measure.map_apply (f := Nat.succPNat) Measurable.of_discrete hs,
    binomial_eq_sum_dirac, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  refine Finset.measurable_sum _ fun k _ ↦ (Measurable.ennreal_ofReal ?_).mul_const _
  exact ((hp.pow_const k).const_mul _).mul ((measurable_const.sub hp).pow_const _)

/-- From population size `x : ℕ+` with death probability `c ∈ (0, 1)`, the probability of
jumping down to population size `1` (all `x` individuals dying) is `c ^ (x : ℕ)`. -/
theorem catastropheStepMeasure_apply_one {x : ℕ+} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    catastropheStepMeasure x c {1} = ENNReal.ofReal (c ^ (x : ℕ)) := by
  have hmem : 1 - c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [catastropheStepMeasure_apply_singleton, Set.projIcc_of_mem zero_le_one hmem,
    binomial_singleton]
  have hpred : (1 : ℕ+).natPred = 0 := rfl
  rw [hpred]
  simp

/-- From population size `x : ℕ+` with death probability `c ∈ (0, 1)`, the probability of
growing to `x + 1` (all `x` individuals surviving) is `(1 - c) ^ (x : ℕ)`. -/
theorem catastropheStepMeasure_apply_succ {x : ℕ+} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    catastropheStepMeasure x c {⟨(x : ℕ) + 1, Nat.succ_pos _⟩} =
      ENNReal.ofReal ((1 - c) ^ (x : ℕ)) := by
  have hmem : 1 - c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  change catastropheStepMeasure x c {Nat.succPNat (x : ℕ)} = _
  rw [catastropheStepMeasure_apply_singleton, Set.projIcc_of_mem zero_le_one hmem,
    Nat.natPred_succPNat, binomial_singleton]
  simp

/-- From population size `x : ℕ+`, no transition can reach a state `y > x + 1` in one step. -/
theorem catastropheStepMeasure_apply_eq_zero_of_gt {x y : ℕ+} (c : ℝ)
    (hy : (x : ℕ) + 1 < (y : ℕ)) :
    catastropheStepMeasure x c {y} = 0 := by
  rw [catastropheStepMeasure_apply_singleton, binomial_singleton]
  have hlt : (x : ℕ) < y.natPred := by rw [PNat.natPred]; omega
  simp [Nat.choose_eq_zero_of_lt hlt]

private lemma tsum_pnat_mul_coe_eq_sum_Iic {x : ℕ+} {ν : Measure ℕ+}
    (hsupp : ∀ y : ℕ+, (x : ℕ) + 1 < (y : ℕ) → ν {y} = 0) :
    Summable (fun y : ℕ+ ↦ ν.real {y} * (y : ℝ)) ∧
      ∑' y : ℕ+, ν.real {y} * (y : ℝ) =
        ∑ k ∈ Finset.Iic (x : ℕ), ν.real {Nat.succPNat k} * ((k : ℝ) + 1) := by
  let s : Finset ℕ+ := Finset.Iic (Nat.succPNat (x : ℕ))
  have hzero : ∀ y ∉ s, ν.real {y} * (y : ℝ) = 0 := fun y hy ↦ by
    have hlt : (x : ℕ) + 1 < (y : ℕ) := by
      rw [Finset.mem_Iic, not_le, ← PNat.coe_lt_coe, Nat.succPNat_coe] at hy
      exact hy
    simp [Measure.real_def, hsupp y hlt]
  refine ⟨summable_of_ne_finset_zero hzero, (tsum_eq_sum hzero).trans ?_⟩
  have hs_eq : s = (Finset.Iic (x : ℕ)).map ⟨Nat.succPNat, Nat.succPNat_injective⟩ := by
    ext y
    simp only [s, Finset.mem_Iic, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hy ↦ ⟨y.natPred, by rw [← Nat.succPNat_le_succPNat, PNat.succPNat_natPred]; exact hy,
      PNat.succPNat_natPred y⟩, fun ⟨k, hk, hky⟩ ↦ hky ▸ Nat.succPNat_le_succPNat.mpr hk⟩
  rw [hs_eq, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.succPNat_coe]

/-- For `c ∈ [0, 1]` and `x : ℕ+`, the expected next state under `catastropheStepMeasure x c` is
summable and equals `(1 - c) * (x : ℝ) + 1`. -/
theorem tsum_catastropheStepMeasure_real_mul_coe {x : ℕ+} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Summable (fun y : ℕ+ ↦ (catastropheStepMeasure x c).real {y} * (y : ℝ)) ∧
      ∑' y : ℕ+, (catastropheStepMeasure x c).real {y} * (y : ℝ) = (1 - c) * (x : ℝ) + 1 := by
  obtain ⟨hsumm, hsum⟩ :=
    tsum_pnat_mul_coe_eq_sum_Iic (fun y hy ↦ catastropheStepMeasure_apply_eq_zero_of_gt c hy)
  refine ⟨hsumm, hsum.trans ?_⟩
  have hmem : 1 - c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let p : unitInterval := ⟨1 - c, hmem⟩
  have hterm (k : ℕ) :
      (catastropheStepMeasure x c).real {Nat.succPNat k} * ((k : ℝ) + 1) =
        ((x : ℕ).choose k * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ ((x : ℕ) - k)) * ((k : ℝ) + 1) := by
    rw [Measure.real_def, catastropheStepMeasure_apply_singleton,
      Set.projIcc_of_mem zero_le_one hmem, Nat.natPred_succPNat, ← Measure.real_def,
      binomial_real_singleton]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  have hint_eq := (integral_map_cast_binomial (R := ℝ) (E := ℝ) (n := (x : ℕ)) (p := p)
    (fun z : ℝ ↦ z + 1)).symm
  simp only [smul_eq_mul] at hint_eq
  rw [hint_eq]
  have hprob : IsProbabilityMeasure Bin(ℝ, (x : ℕ), p) :=
    ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩
  have hint_id : Integrable (fun z : ℝ ↦ z) Bin(ℝ, (x : ℕ), p) :=
    integrable_map_cast_binomial id
  have hlaw_id : HasLaw (fun z : ℝ ↦ z) Bin(ℝ, (x : ℕ), p) Bin(ℝ, (x : ℕ), p) := HasLaw.id
  rw [integral_add hint_id (integrable_const 1), integral_of_hasLaw_binomial hlaw_id,
    integral_const]
  simp [Measure.real_def]
  rfl

/-! ### 2. Shared irreducibility and Foster–Lyapunov drift helpers on `ℕ+` -/

private lemma isIrreducible_of_pos_one_and_succ (κ : Kernel ℕ+ ℕ+)
    (h1 : ∀ x : ℕ+, 0 < κ x {1})
    (hsucc : ∀ x : ℕ+, 0 < κ x {⟨(x : ℕ) + 1, Nat.succ_pos _⟩}) :
    κ.IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hreach_succPNat : ∀ n : ℕ, κ.Reaches 1 (Nat.succPNat n) := by
    intro n
    induction n with
    | zero => exact Kernel.Reaches.refl 1
    | succ k ih =>
      exact ih.trans (Kernel.reaches_of_pos (hsucc (Nat.succPNat k)))
  intro x y
  have hy : κ.Reaches 1 y := by
    simpa [PNat.succPNat_natPred] using hreach_succPNat y.natPred
  exact (Kernel.reaches_of_pos (h1 x)).trans hy

private lemma isPositiveRecurrent_and_unique_invariant_of_linear_drift (κ : Kernel ℕ+ ℕ+)
    [IsMarkovKernel κ] [κ.IsIrreducible Measure.count] {c : ℝ} (hc : 0 < c)
    (hdrift_eq : ∀ x : ℕ+,
      Summable (fun y : ℕ+ ↦ (κ x).real {y} * (y : ℝ)) ∧
        ∑' y : ℕ+, (κ x).real {y} * (y : ℝ) = (1 - c) * (x : ℝ) + 1) :
    (∀ x₀ : ℕ+, κ.IsPositiveRecurrent x₀) ∧
      (∃! π : Measure ℕ+, IsProbabilityMeasure π ∧ κ.Invariant π) := by
  let A : Set ℕ+ := {x : ℕ+ | (x : ℕ) ≤ Nat.ceil (2 / c) + 1}
  have hA : A.Finite := (Set.finite_Iic (Nat.ceil (2 / c) + 1)).preimage PNat.coe_injective.injOn
  have hAne : A.Nonempty := ⟨1, Nat.le_add_left 1 _⟩
  have hdrift : ∀ x ∉ A,
      Summable (fun y : ℕ+ ↦ (κ x).real {y} * (y : ℝ)) ∧
        1 + ∑' y : ℕ+, (κ x).real {y} * (y : ℝ) ≤ (x : ℝ) := by
    intro x hx
    have hgt : Nat.ceil (2 / c) + 1 < (x : ℕ) := by simpa [A] using hx
    have hdiv_lt : 2 / c < (x : ℝ) := by
      have h1 : (2 / c : ℝ) ≤ Nat.ceil (2 / c) := Nat.le_ceil (2 / c)
      have h2 : ((Nat.ceil (2 / c) + 1 : ℕ) : ℝ) < (x : ℝ) := Nat.cast_lt.mpr hgt
      push_cast at h2
      linarith
    have hcx : 2 < c * (x : ℝ) := by
      have hxc : 2 < (x : ℝ) * c := (div_lt_iff₀ hc).mp hdiv_lt
      linarith
    refine ⟨(hdrift_eq x).1, ?_⟩
    rw [(hdrift_eq x).2]
    linarith
  have hbound : ∀ a ∈ A, Summable (fun y : ℕ+ ↦ (κ a).real {y} * (y : ℝ)) :=
    fun a _ ↦ (hdrift_eq a).1
  exact ⟨fun x₀ ↦ κ.isPositiveRecurrent_of_foster_real A hA hAne 1 zero_lt_one
      (fun x ↦ (x : ℝ)) (fun x ↦ Nat.cast_nonneg _) hdrift hbound x₀,
    κ.existsUnique_invariant_probabilityMeasure_of_foster_real A hA hAne 1 zero_lt_one
      (fun x ↦ (x : ℝ)) (fun x ↦ Nat.cast_nonneg _) hdrift hbound⟩

/-! ### 3. Constant-`c` binomial catastrophe Markov chain -/

/-- Transition kernel on `ℕ+` for the binomial catastrophe Markov chain with constant death
probability `c : ℝ` and unit immigration. -/
noncomputable def constCatastropheKernel (c : ℝ) : Kernel ℕ+ ℕ+ :=
  Kernel.ofFunOfCountable (fun x ↦ catastropheStepMeasure x c)

/-- Definitional expansion of `constCatastropheKernel`. -/
theorem constCatastropheKernel_def (c : ℝ) :
    constCatastropheKernel c = Kernel.ofFunOfCountable (fun x ↦ catastropheStepMeasure x c) := rfl

/-- Evaluation of `constCatastropheKernel c` at a state `x : ℕ+`. -/
@[simp, grind =]
theorem constCatastropheKernel_apply (c : ℝ) (x : ℕ+) :
    constCatastropheKernel c x = catastropheStepMeasure x c := rfl

/-- `constCatastropheKernel c` is a Markov kernel on `ℕ+` for every `c : ℝ`. -/
instance isMarkovKernel_constCatastropheKernel (c : ℝ) :
    IsMarkovKernel (constCatastropheKernel c) :=
  ⟨fun x ↦ isProbabilityMeasure_catastropheStepMeasure x c⟩

/-- For `c ∈ (0, 1)`, `constCatastropheKernel c` is irreducible with respect to `Measure.count`. -/
theorem isIrreducible_constCatastropheKernel {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (constCatastropheKernel c).IsIrreducible Measure.count := by
  refine isIrreducible_of_pos_one_and_succ (constCatastropheKernel c) (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [constCatastropheKernel_apply, catastropheStepMeasure_apply_one hc0 hc1, ENNReal.ofReal_pos]
    exact pow_pos hc0 _
  · rw [constCatastropheKernel_apply, catastropheStepMeasure_apply_succ hc0 hc1, ENNReal.ofReal_pos]
    exact pow_pos (sub_pos.mpr hc1) _

/-- For `c ∈ (0, 1)`, every state `x₀ : ℕ+` of `constCatastropheKernel c` is positive recurrent. -/
theorem isPositiveRecurrent_constCatastropheKernel {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x₀ : ℕ+) :
    (constCatastropheKernel c).IsPositiveRecurrent x₀ := by
  have hirr := isIrreducible_constCatastropheKernel hc0 hc1
  exact (isPositiveRecurrent_and_unique_invariant_of_linear_drift (constCatastropheKernel c) hc0
    (fun _ ↦ tsum_catastropheStepMeasure_real_mul_coe hc0.le hc1.le)).1 x₀

/-- For `c ∈ (0, 1)`, `constCatastropheKernel c` admits a unique invariant probability measure. -/
theorem existsUnique_invariant_constCatastropheKernel {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃! π : Measure ℕ+, IsProbabilityMeasure π ∧ (constCatastropheKernel c).Invariant π := by
  have hirr := isIrreducible_constCatastropheKernel hc0 hc1
  exact (isPositiveRecurrent_and_unique_invariant_of_linear_drift (constCatastropheKernel c) hc0
    (fun _ ↦ tsum_catastropheStepMeasure_real_mul_coe hc0.le hc1.le)).2

/-! ### 4. Random-environment binomial catastrophe Markov chain -/

/-- Transition kernel on `ℕ+` for the binomial catastrophe Markov chain in an i.i.d. random
environment with death-probability law `μ : Measure ℝ`. -/
noncomputable def randomEnvCatastropheKernel (μ : Measure ℝ) : Kernel ℕ+ ℕ+ :=
  Kernel.ofFunOfCountable (fun x ↦ μ.bind (catastropheStepMeasure x))

/-- Definitional expansion of `randomEnvCatastropheKernel`. -/
theorem randomEnvCatastropheKernel_def (μ : Measure ℝ) :
    randomEnvCatastropheKernel μ =
      Kernel.ofFunOfCountable (fun x ↦ μ.bind (catastropheStepMeasure x)) := rfl

/-- Evaluation of `randomEnvCatastropheKernel μ` at a state `x : ℕ+`. -/
@[simp, grind =]
theorem randomEnvCatastropheKernel_apply (μ : Measure ℝ) (x : ℕ+) :
    randomEnvCatastropheKernel μ x = μ.bind (catastropheStepMeasure x) := rfl

/-- When `μ` is a probability measure on `ℝ`, `randomEnvCatastropheKernel μ` is a Markov kernel. -/
instance isMarkovKernel_randomEnvCatastropheKernel (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsMarkovKernel (randomEnvCatastropheKernel μ) :=
  ⟨fun x ↦ ⟨by
    rw [randomEnvCatastropheKernel_apply,
      Measure.bind_apply MeasurableSet.univ (measurable_catastropheStepMeasure x).aemeasurable]
    simp⟩⟩

private lemma lintegral_pos_of_Ioo_eq_one {μ : Measure ℝ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hpos : ∀ c ∈ Set.Ioo (0 : ℝ) 1, 0 < f c) :
    0 < ∫⁻ c, f c ∂μ := by
  rw [lintegral_pos_iff_support hf]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support f := fun c hc ↦ (hpos c hc).ne'
  exact lt_of_lt_of_le zero_lt_one (hμ ▸ measure_mono hsub)

/-- When `μ` is a probability measure supported on `(0, 1)`, `randomEnvCatastropheKernel μ` is
irreducible with respect to `Measure.count`. -/
theorem isIrreducible_randomEnvCatastropheKernel {μ : Measure ℝ}
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1) :
    (randomEnvCatastropheKernel μ).IsIrreducible Measure.count := by
  refine isIrreducible_of_pos_one_and_succ (randomEnvCatastropheKernel μ)
    (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [randomEnvCatastropheKernel_apply,
      Measure.bind_apply (measurableSet_singleton 1)
        (measurable_catastropheStepMeasure x).aemeasurable]
    refine lintegral_pos_of_Ioo_eq_one hμ
      ((Measure.measurable_coe (measurableSet_singleton 1)).comp
        (measurable_catastropheStepMeasure x))
      fun c hc ↦ ?_
    rw [catastropheStepMeasure_apply_one hc.1 hc.2, ENNReal.ofReal_pos]
    exact pow_pos hc.1 _
  · let y : ℕ+ := ⟨(x : ℕ) + 1, Nat.succ_pos _⟩
    rw [randomEnvCatastropheKernel_apply,
      Measure.bind_apply (measurableSet_singleton y)
        (measurable_catastropheStepMeasure x).aemeasurable]
    refine lintegral_pos_of_Ioo_eq_one hμ
      ((Measure.measurable_coe (measurableSet_singleton y)).comp
        (measurable_catastropheStepMeasure x))
      fun c hc ↦ ?_
    rw [catastropheStepMeasure_apply_succ hc.1 hc.2, ENNReal.ofReal_pos]
    exact pow_pos (sub_pos.mpr hc.2) _

private lemma randomEnvCatastropheKernel_real_singleton (μ : Measure ℝ)
    (x y : ℕ+) :
    (randomEnvCatastropheKernel μ x).real {y} =
      ∫ c, (catastropheStepMeasure x c).real {y} ∂μ := by
  rw [randomEnvCatastropheKernel_apply, Measure.real_def,
    Measure.bind_apply (measurableSet_singleton y)
      (measurable_catastropheStepMeasure x).aemeasurable]
  have hm : Measurable fun c : ℝ ↦ catastropheStepMeasure x c {y} :=
    (Measure.measurable_coe (measurableSet_singleton y)).comp (measurable_catastropheStepMeasure x)
  have hlt : ∀ᵐ c ∂μ, catastropheStepMeasure x c {y} < ∞ :=
    ae_of_all _ fun c ↦ measure_lt_top _ _
  exact (integral_toReal hm.aemeasurable hlt).symm

private lemma integrable_catastropheStepMeasure_real_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x y : ℕ+) :
    Integrable (fun c : ℝ ↦ (catastropheStepMeasure x c).real {y} * (y : ℝ)) μ := by
  have hm : Measurable fun c : ℝ ↦ (catastropheStepMeasure x c).real {y} * (y : ℝ) :=
    ((Measure.measurable_coe (measurableSet_singleton y)).comp
      (measurable_catastropheStepMeasure x)).ennreal_toReal.mul_const _
  refine Integrable.of_bound hm.aestronglyMeasurable (y : ℝ) (ae_of_all _ fun c ↦ ?_)
  have hnn : 0 ≤ (catastropheStepMeasure x c).real {y} := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) measureReal_le_one

private lemma ae_mem_Ioo_of_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1) :
    ∀ᵐ c ∂μ, c ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change μ (Set.Ioo (0 : ℝ) 1)ᶜ = 0
  rw [prob_compl_eq_one_sub measurableSet_Ioo, hμ, tsub_self]

private lemma integrable_id_of_Ioo_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1) :
    Integrable (fun c : ℝ ↦ c) μ :=
  Integrable.of_bound aestronglyMeasurable_id 1
    ((ae_mem_Ioo_of_eq_one hμ).mono fun c hc ↦ by
      rw [Real.norm_eq_abs, abs_of_pos hc.1]; exact hc.2.le)

private lemma tsum_randomEnvCatastropheKernel_real_mul_coe {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1) (x : ℕ+) :
    Summable (fun y : ℕ+ ↦ (randomEnvCatastropheKernel μ x).real {y} * (y : ℝ)) ∧
      ∑' y : ℕ+, (randomEnvCatastropheKernel μ x).real {y} * (y : ℝ) =
        (1 - ∫ c : ℝ, c ∂μ) * (x : ℝ) + 1 := by
  have hsupp : ∀ y : ℕ+, (x : ℕ) + 1 < (y : ℕ) → randomEnvCatastropheKernel μ x {y} = 0 :=
    fun y hy ↦ by
      rw [randomEnvCatastropheKernel_apply,
        Measure.bind_apply (measurableSet_singleton y)
          (measurable_catastropheStepMeasure x).aemeasurable]
      simp [catastropheStepMeasure_apply_eq_zero_of_gt _ hy]
  obtain ⟨hsumm, hsum⟩ := tsum_pnat_mul_coe_eq_sum_Iic hsupp
  refine ⟨hsumm, hsum.trans ?_⟩
  have hterm (k : ℕ) :
      (randomEnvCatastropheKernel μ x).real {Nat.succPNat k} * ((k : ℝ) + 1) =
        ∫ c, (catastropheStepMeasure x c).real {Nat.succPNat k} * ((k : ℝ) + 1) ∂μ := by
    rw [randomEnvCatastropheKernel_real_singleton, integral_mul_const]
  have hint_sum :
      (∑ k ∈ Finset.Iic (x : ℕ),
        ∫ c, (catastropheStepMeasure x c).real {Nat.succPNat k} * ((k : ℝ) + 1) ∂μ) =
      ∫ c, ∑ k ∈ Finset.Iic (x : ℕ),
        (catastropheStepMeasure x c).real {Nat.succPNat k} * ((k : ℝ) + 1) ∂μ := by
    refine (integral_finsetSum _ fun k _ ↦ ?_).symm
    simpa [Nat.succPNat_coe] using
      integrable_catastropheStepMeasure_real_mul μ x (Nat.succPNat k)
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, hint_sum]
  have hae := ae_mem_Ioo_of_eq_one hμ
  have hcongr : (fun c : ℝ ↦ ∑ k ∈ Finset.Iic (x : ℕ),
      (catastropheStepMeasure x c).real {Nat.succPNat k} * ((k : ℝ) + 1))
      =ᵐ[μ] fun c : ℝ ↦ (1 - c) * (x : ℝ) + 1 := by
    filter_upwards [hae] with c hc
    have hc_step := tsum_catastropheStepMeasure_real_mul_coe (x := x) hc.1.le hc.2.le
    have hc_sum := (tsum_pnat_mul_coe_eq_sum_Iic
      (fun y hy ↦ catastropheStepMeasure_apply_eq_zero_of_gt (x := x) c hy)).2
    exact hc_sum.symm.trans hc_step.2
  rw [integral_congr_ae hcongr]
  have hid := integrable_id_of_Ioo_eq_one hμ
  have hsub_int : Integrable (fun c : ℝ ↦ 1 - c) μ := (integrable_const 1).sub hid
  rw [integral_add (hsub_int.mul_const (x : ℝ)) (integrable_const 1),
    integral_mul_const, integral_sub (integrable_const 1) hid, integral_const]
  simp [Measure.real_def]

private lemma integral_pos_of_Ioo_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1) :
    0 < ∫ c : ℝ, c ∂μ := by
  have hnn : 0 ≤ᵐ[μ] (fun c : ℝ ↦ c) := (ae_mem_Ioo_of_eq_one hμ).mono fun _ hc ↦ hc.1.le
  rw [integral_pos_iff_support_of_nonneg_ae hnn (integrable_id_of_Ioo_eq_one hμ)]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support (fun c : ℝ ↦ c) := fun c hc ↦ hc.1.ne'
  exact lt_of_lt_of_le zero_lt_one (hμ ▸ measure_mono hsub)

/-- When `μ` is a probability measure supported on `(0, 1)`, every state `x₀ : ℕ+` of
`randomEnvCatastropheKernel μ` is positive recurrent. -/
theorem isPositiveRecurrent_randomEnvCatastropheKernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1) (x₀ : ℕ+) :
    (randomEnvCatastropheKernel μ).IsPositiveRecurrent x₀ := by
  have hirr := isIrreducible_randomEnvCatastropheKernel hμ
  exact (isPositiveRecurrent_and_unique_invariant_of_linear_drift (randomEnvCatastropheKernel μ)
    (integral_pos_of_Ioo_eq_one hμ) (tsum_randomEnvCatastropheKernel_real_mul_coe hμ)).1 x₀

/-- When `μ` is a probability measure supported on `(0, 1)`, `randomEnvCatastropheKernel μ` admits
a unique invariant probability measure. -/
theorem existsUnique_invariant_randomEnvCatastropheKernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ioo (0 : ℝ) 1) = 1) :
    ∃! π : Measure ℕ+, IsProbabilityMeasure π ∧ (randomEnvCatastropheKernel μ).Invariant π := by
  have hirr := isIrreducible_randomEnvCatastropheKernel hμ
  exact (isPositiveRecurrent_and_unique_invariant_of_linear_drift (randomEnvCatastropheKernel μ)
    (integral_pos_of_Ioo_eq_one hμ) (tsum_randomEnvCatastropheKernel_real_mul_coe hμ)).2

/-! ### 5. Non-vacuity witness -/

/-- Non-vacuity witness instantiating both the constant-$c$ catastrophe chain (`c = 1 / 2`) and the
random-environment catastrophe chain (`μ = uniformMeasure 0 (1 / 2)`), showing that both chains are
positive recurrent at every state and admit unique invariant probability measures. -/
theorem exists_positiveRecurrent_catastropheChains :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      μ = TauCeti.Probability.uniformMeasure 0 (1 / 2) ∧
      (∀ x₀ : ℕ+, (constCatastropheKernel (1 / 2)).IsPositiveRecurrent x₀) ∧
      (∃! π : Measure ℕ+,
        IsProbabilityMeasure π ∧ (constCatastropheKernel (1 / 2)).Invariant π) ∧
      (∀ x₀ : ℕ+, (randomEnvCatastropheKernel μ).IsPositiveRecurrent x₀) ∧
      (∃! π : Measure ℕ+,
        IsProbabilityMeasure π ∧ (randomEnvCatastropheKernel μ).Invariant π) := by
  let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (1 / 2)
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hμ : μ (Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioc (0 : ℝ) (1 / 2) = Set.Ioc (0 : ℝ) (1 / 2) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, lt_of_le_of_lt h.2 (by norm_num)⟩, h⟩⟩
    rw [hinter, Real.volume_Ioc]
    exact ENNReal.inv_mul_cancel (by simp) ENNReal.ofReal_ne_top
  exact ⟨μ, hprob, rfl,
    isPositiveRecurrent_constCatastropheKernel (by norm_num) (by norm_num),
    existsUnique_invariant_constCatastropheKernel (by norm_num) (by norm_num),
    isPositiveRecurrent_randomEnvCatastropheKernel hμ,
    existsUnique_invariant_randomEnvCatastropheKernel hμ⟩

end Papers.arxiv_2307_09940
