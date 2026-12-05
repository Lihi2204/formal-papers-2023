module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v1),
   https://arxiv.org/abs/2310.02899v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02899.Defs
public import Papers.arxiv_2310_02899.FreeEnergyBasic
public import Papers.arxiv_2310_02899.FreeEnergyLegendre
public import Papers.arxiv_2310_02899.LorentzianEntropy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2310_02899.MicrocanonicalKernel
import Papers.arxiv_2310_02899.SimplexBasic

/-!
# Microcanonical `c`-Cut Decomposition and Literal Counterexamples

Case-1 errata counterexamples refuting the literal entropy upper bound (`main.tex:1174`) and
literal Fundamental Inequality (`main.tex:298`), together with the sharp `c`-cut Radon–Nikodym
decomposition of `microMeasureRaw` into an absolutely continuous part `microCutACRaw` and a
monochromatic-tail singular part `microCutSingRaw`, and the pointwise `L^∞` density bound
`microPartitionFn_mul_exp_le` under standard Lean axioms (`arXiv:2310.02899v1`). The normalized
relative entropy bound, singular tail weight decay, repaired Fundamental Inequality, and locally
uniform convergence corollary live in `Papers.arxiv_2310_02899.FundamentalInequality`.

## Main declarations

- Literal counterexamples: `literal_entropy_upper_bound_1174_false`,
  `literal_fundamental_inequality_298_false`.
- `c`-cut decomposition: `projFirst`, `mixedOnTail`, `microCutACRaw`, `microCutSingRaw`,
  `microCutSingWeight`, `microMeasureRaw_map_projFirst_eq_add`, `microCutACRaw_eq_withDensity`,
  `microCutACRaw_map_perm`.
- Pointwise tilted partition-function bound: `microPartitionFn_mul_exp_le`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v1`):

- `thm:fundamental inequality` (`main.tex:296-300`, `859-908`):
  `literal_fundamental_inequality_298_false`, `microCutACRaw_eq_withDensity`,
  `microPartitionFn_mul_exp_le`.
- `main.tex:1174`: `literal_entropy_upper_bound_1174_false`.
-/

public section

open Filter InformationTheory MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2310_02899

/-! ### Section 1: Literal Counterexamples (`main.tex:1174` and `main.tex:298`) -/

section LiteralCounterexamples

private lemma ite_of_true {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_of_false {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma sqrt_add_sqrt_sq {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    (Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2 = ρ + Real.sqrt (ρ ^ 2 - m ^ 2) := by
  have h1 := pos_add_div_two_of_mem_domainA h; have h2 := pos_sub_div_two_of_mem_domainA h
  have hρm : 0 < ρ ^ 2 - m ^ 2 := by have := abs_lt.mp (mem_domainA_iff.mp h).2; nlinarith
  have hmul : Real.sqrt ((ρ + m) / 2) * Real.sqrt ((ρ - m) / 2) =
      Real.sqrt (ρ ^ 2 - m ^ 2) / 2 := by
    rw [← Real.sqrt_mul h1.le, show (ρ + m) / 2 * ((ρ - m) / 2) = (ρ ^ 2 - m ^ 2) / 4 by ring,
      Real.sqrt_div hρm.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  nlinarith [Real.sq_sqrt h1.le, Real.sq_sqrt h2.le, hmul]

private lemma optimal_freeEnergy_eq_limitEntropy {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    betaOpt m ρ * m + muOpt m ρ * ρ + grandCanonicalFreeEnergyPair (betaOpt m ρ) (muOpt m ρ) =
      limitEntropy m ρ := by
  have hρm : 0 < ρ ^ 2 - m ^ 2 := by have := abs_lt.mp (mem_domainA_iff.mp h).2; nlinarith
  have hs := Real.sqrt_pos.mpr hρm; have hsq := Real.sq_sqrt hρm.le
  have hsum : 0 < ρ + Real.sqrt (ρ ^ 2 - m ^ 2) := add_pos (pos_snd_of_mem_domainA h) hs
  rw [grandCanonicalFreeEnergyPair_apply, limitEntropy_apply,
    show betaOpt m ρ * m + muOpt m ρ * ρ = 1 by
      rw [betaOpt_apply, muOpt_apply]; field_simp [hs.ne', hsum.ne']; nlinarith [hsq],
    show grandCanonicalZ (betaOpt m ρ) (muOpt m ρ) =
        (Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2 by
      rw [grandCanonicalZ_eq_two_mul_div (mem_domainA_betaOpt_muOpt h), sqrt_add_sqrt_sq h,
        betaOpt_apply, muOpt_apply, show (Real.sqrt (ρ ^ 2 - m ^ 2))⁻¹ ^ 2 -
          (-m / (Real.sqrt (ρ ^ 2 - m ^ 2) * (ρ + Real.sqrt (ρ ^ 2 - m ^ 2)))) ^ 2 =
          2 / (Real.sqrt (ρ ^ 2 - m ^ 2) * (ρ + Real.sqrt (ρ ^ 2 - m ^ 2))) by
            field_simp [hs.ne', hsum.ne']; nlinarith [hsq]]
      field_simp [hs.ne', hsum.ne']]

/-- Case-1 counterexample refuting the literal entropy upper bound `main.tex:1174`: at `n = 4`,
`(m, ρ) = (99/100, 1) ∈ domainA`, and `(β, μ) = (betaOpt m ρ, muOpt m ρ) ∈ domainA`,
`β * m + μ * ρ + f(β, μ) < (4 / (4 - 2)) * s_4(m, ρ)`. -/
theorem literal_entropy_upper_bound_1174_false :
    let m : ℝ := 99 / 100; let ρ : ℝ := 1
    let β : ℝ := betaOpt m ρ; let μ : ℝ := muOpt m ρ
    (m, ρ) ∈ domainA ∧ (β, μ) ∈ domainA ∧
      β * m + μ * ρ + grandCanonicalFreeEnergyPair β μ <
        ((4 : ℝ) / ((4 : ℝ) - 2)) * microEntropy 4 m ρ := by
  dsimp only
  have hA : ((99 / 100 : ℝ), (1 : ℝ)) ∈ domainA := by rw [mem_domainA_iff]; norm_num
  refine ⟨hA, mem_domainA_betaOpt_muOpt hA, ?_⟩
  rw [optimal_freeEnergy_eq_limitEntropy hA, limitEntropy_eq_add_sqrt_sub_sq
    (mem_domainAClosureNZ_iff.mpr ⟨(mem_domainA_iff.mp hA).1, (mem_domainA_iff.mp hA).2.le⟩),
    microEntropy_apply]
  have hZ_lb : (199 / 50 : ℝ) ^ 2 <
      microPartitionFn 4 ((99 / 100 : ℝ) * (4 : ℕ)) ((1 : ℝ) * (4 : ℕ)) := by
    rw [microPartitionFn_eq_sum_of_mem_domainA (n := 4) (by omega) hA,
      show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    norm_num [Nat.choose, Nat.factorial]
  have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 - (99 / 100 : ℝ) ^ 2) < 15 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have harg : 0 < (1 : ℝ) + Real.sqrt ((1 : ℝ) ^ 2 - (99 / 100 : ℝ) ^ 2) := by positivity
  have hlog1 : 1 + Real.log ((1 : ℝ) + Real.sqrt ((1 : ℝ) ^ 2 - (99 / 100 : ℝ) ^ 2)) <
      Real.log (199 / 50) := by
    rw [show 1 + Real.log ((1 : ℝ) + Real.sqrt ((1 : ℝ) ^ 2 - (99 / 100 : ℝ) ^ 2)) =
      Real.log (Real.exp 1 * ((1 : ℝ) + Real.sqrt ((1 : ℝ) ^ 2 - (99 / 100 : ℝ) ^ 2))) by
      rw [Real.log_mul (Real.exp_pos 1).ne' harg.ne', Real.log_exp]]
    have hexp_lt : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
    exact Real.log_lt_log (mul_pos (Real.exp_pos 1) harg) (by nlinarith [hexp_lt, Real.exp_pos 1])
  have hlog2 := Real.log_lt_log (by positivity) hZ_lb
  rw [Real.log_pow] at hlog2; push_cast at hlog2 ⊢; linarith

/-- Case-1 counterexample refuting the literal Fundamental Inequality `main.tex:298`: at `n = 4`,
`(m, ρ) = (99/100, 1) ∈ domainA`, `(β, μ) = (betaOpt m ρ, muOpt m ρ) ∈ domainA`, and `I = {0}`,
the bounded continuous observable `f(x) = max 0 (min 1 (|x 0| - 4))` has `‖f‖ ≤ 1`, zero
microcanonical expectation, and strictly positive grand-canonical expectation, whereas the literal
right-hand side of `main.tex:298` is `0`. -/
theorem literal_fundamental_inequality_298_false :
    let n : ℕ := 4; let m : ℝ := 99 / 100; let ρ : ℝ := 1
    let β : ℝ := betaOpt m ρ; let μ : ℝ := muOpt m ρ; let I : Finset ℕ := {0}
    ∃ (hI : ∀ i ∈ I, i < n) (f : (I → ℝ) →ᵇ ℝ),
      (m, ρ) ∈ domainA ∧ (β, μ) ∈ domainA ∧ I.card < n - 2 ∧ ‖f‖ ≤ 1 ∧
      Real.sqrt (((I.card : ℝ) * ((n : ℝ) - 2)) / (2 * ((n : ℝ) - 2 - (I.card : ℝ))) *
        (β * m + μ * ρ + grandCanonicalFreeEnergyPair β μ -
          ((n : ℝ) / ((n : ℝ) - 2)) * microEntropy n m ρ)) <
      |∫ ϕ, f (projFin n I hI ϕ) ∂(microProb n m ρ) -
        ∫ x, f (projNat I x) ∂(grandCanonicalInf β μ)| := by
  dsimp only; obtain ⟨hA, hβμ, hlt⟩ := literal_entropy_upper_bound_1174_false
  have hI : ∀ i ∈ ({0} : Finset ℕ), i < 4 := fun i hi ↦ by simp at hi; omega
  let g : ℝ → ℝ := fun t ↦ max 0 (min 1 (|t| - 4))
  have hg_c : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_abs.sub continuous_const))
  have hg01 : ∀ t, 0 ≤ g t ∧ g t ≤ 1 := fun _ ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let i0 : ({0} : Finset ℕ) := ⟨0, Finset.mem_singleton_self 0⟩
  let f : (({0} : Finset ℕ) → ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ g (x i0), hg_c.comp (continuous_apply i0)⟩ 1 fun x y ↦ by
      rw [Real.dist_eq]; change |g (x i0) - g (y i0)| ≤ 1; rw [abs_le]
      exact ⟨by linarith [(hg01 (x i0)).1, (hg01 (y i0)).2],
        by linarith [(hg01 (x i0)).2, (hg01 (y i0)).1]⟩
  have hint_micro : ∫ ϕ, f (projFin 4 {0} hI ϕ) ∂(microProb 4 (99 / 100) 1) = 0 := by
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (by
      filter_upwards [ae_microProb_macrostates (n := 4) (m := 99 / 100) (ρ := 1)
        (by norm_num) (by norm_num) (Or.inl (by omega))] with ϕ hϕ
      have h1 : |ϕ 0| ≤ particleNumber 4 ϕ := by
        rw [particleNumber_def]
        exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (ϕ j)) (Finset.mem_univ (0 : Fin 4))
      have hle4 : |ϕ 0| ≤ 4 := by linarith [show particleNumber 4 ϕ = 4 by simpa using hϕ.2]
      change g (projFin 4 {0} hI ϕ i0) = 0; rw [projFin_apply]; change max 0 (min 1 (|ϕ 0| - 4)) = 0
      rw [min_eq_right (by linarith : |ϕ 0| - 4 ≤ 1), max_eq_left (by linarith)]), integral_zero]
  have hint_gc : 0 < ∫ x, f (projNat {0} x) ∂(grandCanonicalInf (betaOpt (99 / 100) 1)
      (muOpt (99 / 100) 1)) := by
    let β := betaOpt (99 / 100) 1; let μ := muOpt (99 / 100) 1
    have _ := isProbabilityMeasure_grandCanonicalSingle hβμ; have hZ := grandCanonicalZ_pos hβμ
    rw [show (fun x : ℕ → ℝ ↦ f (projNat {0} x)) = fun x ↦ g (Function.eval 0 x) from
        funext fun x ↦ by change g (projNat {0} x i0) = g (x 0); rw [projNat_apply],
      grandCanonicalInf_apply, ← integral_map (measurable_pi_apply 0).aemeasurable
        hg_c.aestronglyMeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ grandCanonicalSingle β μ) 0).map_eq,
      grandCanonicalSingle_apply, integral_withDensity_eq_integral_toReal_smul
        (measurable_grandCanonicalDensity β μ) (Eventually.of_forall fun _ ↦ by
          rw [grandCanonicalDensity_of_mem hβμ]; exact ENNReal.ofReal_lt_top)]
    simp_rw [show ∀ φ : ℝ, (grandCanonicalDensity β μ φ).toReal • g φ =
        (Real.exp (-β * φ - μ * |φ|) / grandCanonicalZ β μ) * g φ from fun φ ↦ by
      rw [grandCanonicalDensity_of_mem hβμ, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]]
    have hint_g : Integrable (fun φ : ℝ ↦
        (Real.exp (-β * φ - μ * |φ|) / grandCanonicalZ β μ) * g φ) volume :=
      ((integrable_exp_neg_abs hβμ).div_const _).mono'
        (((Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
          (continuous_const.mul continuous_abs))).div_const _).mul hg_c).aestronglyMeasurable
        (Eventually.of_forall fun φ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hg01 φ).1]
          exact mul_le_of_le_one_right (by positivity) (hg01 φ).2)
    let c₀ : ℝ := Real.exp (-(|β| + μ) * 6) / grandCanonicalZ β μ
    refine lt_of_lt_of_le ?_ ((setIntegral_mono_on (f := fun _ ↦ c₀)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hint_g.integrableOn measurableSet_Ioo
      fun φ hφ ↦ ?_).trans (setIntegral_le_integral hint_g (Eventually.of_forall fun φ ↦
        mul_nonneg (by positivity) (hg01 φ).1) (s := Ioo (5 : ℝ) 6)))
    · rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6 - 5), smul_eq_mul]
      linarith [show 0 < c₀ by positivity]
    · rw [show g φ = 1 by dsimp only [g]; rw [abs_of_pos (by linarith [hφ.1] : 0 < φ),
        min_eq_left (by linarith [hφ.1]), max_eq_right (by norm_num)], mul_one]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ.le
      rw [abs_of_pos (by linarith [hφ.1] : 0 < φ)]
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self β) (by linarith [hφ.1] : 0 ≤ φ),
        pos_snd_of_mem_domainA hβμ, abs_nonneg β, hφ.2]
  refine ⟨hI, f, hA, hβμ, by decide, (BoundedContinuousFunction.norm_le (by norm_num)).mpr fun _ ↦
    by change |g _| ≤ 1; rw [abs_of_nonneg (hg01 _).1]; exact (hg01 _).2, ?_⟩
  rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)),
    hint_micro, zero_sub, abs_neg, abs_of_pos hint_gc]; exact hint_gc

end LiteralCounterexamples

/-! ### Section 2: Sharp `c`-Cut Decomposition -/

section CutDecomposition

private lemma measurable_precomp {α β γ : Type*} [MeasurableSpace γ] (f : α → β) :
    Measurable (fun (x : β → γ) a ↦ x (f a)) := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private lemma microPartitionFn_add_pos {r c : ℕ} (hc : 2 ≤ c) {m ρ : ℝ} (hA : (m, ρ) ∈ domainA) :
    0 < microPartitionFn (r + c) (m * (r + c)) (ρ * (r + c)) := by
  simpa [Nat.cast_add] using microPartitionFn_pos_of_mem_domainA (n := r + c) (by omega) hA

/-- Projection onto the first `r` coordinates of `Fin (r + c) → ℝ`. -/
def projFirst (r c : ℕ) (ϕ : Fin (r + c) → ℝ) (i : Fin r) : ℝ := ϕ (Fin.castAdd c i)
/-- Definitional expansion of `projFirst`. -/
theorem projFirst_def (r c : ℕ) : projFirst r c = fun ϕ i ↦ ϕ (Fin.castAdd c i) := by rfl
/-- Evaluation of `projFirst`. -/
@[simp] theorem projFirst_apply (r c : ℕ) (ϕ : Fin (r + c) → ℝ) (i : Fin r) :
    projFirst r c ϕ i = ϕ (Fin.castAdd c i) := by rfl
/-- Continuity of `projFirst r c`. -/
theorem continuous_projFirst (r c : ℕ) : Continuous (projFirst r c) :=
  continuous_pi fun i ↦ by simpa only [projFirst_apply] using continuous_apply (Fin.castAdd c i)
/-- Measurability of `projFirst r c`. -/
theorem measurable_projFirst (r c : ℕ) : Measurable (projFirst r c) :=
  (continuous_projFirst r c).measurable

/-- Sign vector `σ : Fin (r + c) → Bool` has both positive and negative spins in its last `c`
coordinates. -/
def mixedOnTail (r c : ℕ) (σ : Fin (r + c) → Bool) : Prop :=
  (∃ j : Fin c, σ (Fin.natAdd r j) = true) ∧ (∃ j : Fin c, σ (Fin.natAdd r j) = false)
/-- Definitional equivalence for `mixedOnTail`. -/
theorem mixedOnTail_iff (r c : ℕ) (σ : Fin (r + c) → Bool) :
    mixedOnTail r c σ ↔ (∃ j : Fin c, σ (Fin.natAdd r j) = true) ∧
      (∃ j : Fin c, σ (Fin.natAdd r j) = false) := by rfl

/-- Absolutely continuous part of the `r`-coordinate marginal of `microMeasureRaw (r + c) M N`,
coming from sign vectors mixed on the last `c` coordinates. -/
noncomputable def microCutACRaw (r c : ℕ) (M N : ℝ) : Measure (Fin r → ℝ) := by
  classical exact ((1 / 2 : ℝ≥0∞) • ∑ σ ∈ Finset.univ.filter (mixedOnTail r c),
    microSignTerm (r + c) σ M N).map (projFirst r c)
/-- Definitional expansion of `microCutACRaw`. -/
theorem microCutACRaw_def (r c : ℕ) (M N : ℝ) :
    microCutACRaw r c M N = by
      classical exact ((1 / 2 : ℝ≥0∞) • ∑ σ ∈ Finset.univ.filter (mixedOnTail r c),
        microSignTerm (r + c) σ M N).map (projFirst r c) := by rfl

/-- Singular part of the `r`-coordinate marginal of `microMeasureRaw (r + c) M N`, coming from
sign vectors monochromatic on the last `c` coordinates. -/
noncomputable def microCutSingRaw (r c : ℕ) (M N : ℝ) : Measure (Fin r → ℝ) := by
  classical exact ((1 / 2 : ℝ≥0∞) • ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ mixedOnTail r c σ),
    microSignTerm (r + c) σ M N).map (projFirst r c)
/-- Definitional expansion of `microCutSingRaw`. -/
theorem microCutSingRaw_def (r c : ℕ) (M N : ℝ) :
    microCutSingRaw r c M N = by
      classical exact ((1 / 2 : ℝ≥0∞) • ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ mixedOnTail r c σ),
        microSignTerm (r + c) σ M N).map (projFirst r c) := by rfl

/-- Singular mass fraction of the `c`-cut marginal of `microProb (r + c) m ρ`. -/
noncomputable def microCutSingWeight (r c : ℕ) (m ρ : ℝ) : ℝ :=
  (microCutSingRaw r c (m * (r + c)) (ρ * (r + c)) Set.univ).toReal /
    microPartitionFn (r + c) (m * (r + c)) (ρ * (r + c))
/-- Definitional expansion of `microCutSingWeight`. -/
theorem microCutSingWeight_def (r c : ℕ) (m ρ : ℝ) :
    microCutSingWeight r c m ρ = (microCutSingRaw r c (m * (r + c)) (ρ * (r + c)) Set.univ).toReal /
      microPartitionFn (r + c) (m * (r + c)) (ρ * (r + c)) := by rfl
/-- Nonnegativity of `microCutSingWeight`. -/
theorem microCutSingWeight_nonneg (r c : ℕ) (m ρ : ℝ) : 0 ≤ microCutSingWeight r c m ρ :=
  div_nonneg ENNReal.toReal_nonneg (microPartitionFn_nonneg _ _ _)

private lemma isFiniteMeasure_microCutFilter (r c : ℕ) (M N : ℝ)
    (P : (Fin (r + c) → Bool) → Prop) [DecidablePred P] :
    IsFiniteMeasure (((1 / 2 : ℝ≥0∞) • ∑ σ ∈ Finset.univ.filter P,
      microSignTerm (r + c) σ M N).map (projFirst r c)) := by
  have hsum : IsFiniteMeasure (∑ σ ∈ Finset.univ.filter P, microSignTerm (r + c) σ M N) :=
    Finset.sum_induction _ (fun μ ↦ IsFiniteMeasure μ) (fun _ _ _ _ ↦ inferInstance)
      inferInstance fun _ _ ↦ inferInstance
  have _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • ∑ σ ∈ Finset.univ.filter P,
      microSignTerm (r + c) σ M N) := ⟨by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by norm_num) hsum.measure_univ_lt_top⟩
  exact Measure.isFiniteMeasure_map _ _
/-- Finiteness of `microCutACRaw r c M N`. -/
theorem isFiniteMeasure_microCutACRaw (r c : ℕ) (M N : ℝ) :
    IsFiniteMeasure (microCutACRaw r c M N) := by
  classical rw [microCutACRaw_def]; exact isFiniteMeasure_microCutFilter r c M N _

/-- Finiteness of `microCutSingRaw r c M N`. -/
theorem isFiniteMeasure_microCutSingRaw (r c : ℕ) (M N : ℝ) :
    IsFiniteMeasure (microCutSingRaw r c M N) := by
  classical rw [microCutSingRaw_def]; exact isFiniteMeasure_microCutFilter r c M N _

/-- Exact decomposition of the `r`-coordinate marginal of `microMeasureRaw (r + c) M N` into its
absolutely continuous part `microCutACRaw` and singular part `microCutSingRaw`. -/
theorem microMeasureRaw_map_projFirst_eq_add {r c : ℕ} {M N : ℝ} (h : (M, N) ∈ domainA) :
    (microMeasureRaw (r + c) M N).map (projFirst r c) =
      microCutACRaw r c M N + microCutSingRaw r c M N := by
  classical rw [microMeasureRaw_of_mem_domainA h, microCutACRaw_def, microCutSingRaw_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (mixedOnTail r c)
      (fun σ ↦ microSignTerm (r + c) σ M N), smul_add,
    Measure.map_add _ _ (measurable_projFirst r c)]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
private lemma lintegral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Label permutation invariance of `microCutACRaw r c M N` under `Equiv.Perm (Fin r)`. -/
theorem microCutACRaw_map_perm {r c : ℕ} (e : Equiv.Perm (Fin r)) (M N : ℝ) :
    (microCutACRaw r c M N).map (fun ϕ i ↦ ϕ (e i)) = microCutACRaw r c M N := by
  classical
  let eExt : Equiv.Perm (Fin (r + c)) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr e (Equiv.refl (Fin c)))).trans finSumFinEquiv
  have hmix : ∀ σ, mixedOnTail r c (σ ∘ eExt) ↔ mixedOnTail r c σ := fun _ ↦ by
    simp [mixedOnTail_iff, eExt, finSumFinEquiv]
  rw [microCutACRaw_def, Measure.map_map (measurable_precomp e) (measurable_projFirst r c),
    show (fun (ϕ : Fin r → ℝ) i ↦ ϕ (e i)) ∘ projFirst r c =
      projFirst r c ∘ (fun (ϕ : Fin (r + c) → ℝ) i ↦ ϕ (eExt i)) from
      funext fun _ ↦ funext fun _ ↦ by simp [projFirst_apply, eExt, finSumFinEquiv],
    ← Measure.map_map (measurable_projFirst r c) (measurable_precomp eExt),
    Measure.map_smul (hf := (measurable_precomp eExt).aemeasurable),
    Measure.map_finset_sum (measurable_precomp eExt).aemeasurable]
  congr 2; simp_rw [microSignTerm_map_perm eExt]
  let φ : (Fin (r + c) → Bool) ≃ (Fin (r + c) → Bool) :=
    (Equiv.arrowCongr eExt (Equiv.refl Bool)).symm
  refine Finset.sum_bij (fun σ _ ↦ φ σ)
    (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmix σ).mpr (Finset.mem_filter.mp hσ).2⟩)
    (fun _ _ _ _ h ↦ φ.injective h)
    (fun τ hτ ↦ ⟨φ.symm τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hEq := hmix (φ.symm τ); rw [show φ.symm τ ∘ eExt = τ from φ.apply_symm_apply τ] at hEq
      exact hEq.mp (Finset.mem_filter.mp hτ).2⟩, φ.apply_symm_apply τ⟩) (fun _ _ ↦ rfl)

private lemma volume_linear_eq_const {p : ℕ} (L : (Fin p → ℝ) →ₗ[ℝ] ℝ)
    {v : Fin p → ℝ} (hv : L v ≠ 0) (r : ℝ) : volume {x : Fin p → ℝ | L x = r} = 0 := by
  let x₀ : Fin p → ℝ := (r / L v) • v
  rw [show {x : Fin p → ℝ | L x = r} = (fun x ↦ x - x₀) ⁻¹' (LinearMap.ker L : Set _) by
      ext x; simp [x₀, sub_eq_zero, div_mul_cancel₀ _ hv],
    (measurePreserving_sub_right volume x₀).measure_preimage
      (LinearMap.ker L).isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_submodule volume (LinearMap.ker L) fun h ↦
    hv (LinearMap.mem_ker.mp (h.symm ▸ Submodule.mem_top))
private lemma volume_hyperplane_coord_zero {p : ℕ} (i : Fin p) :
    volume {x : Fin p → ℝ | x i = 0} = 0 :=
  volume_linear_eq_const (LinearMap.proj i) (v := Pi.single i 1) (by simp) 0
private lemma volume_sum_eq_const {p : ℕ} (hp : 0 < p) (r : ℝ) :
    volume {x : Fin p → ℝ | ∑ i : Fin p, x i = r} = 0 := by
  simpa [LinearMap.sum_apply] using volume_linear_eq_const
    (∑ i : Fin p, LinearMap.proj (R := ℝ) i) (v := Pi.single ⟨0, hp⟩ 1) (by simp) r

private def splitFlagTail (m q : ℕ) :
    (Fin (m + 1 + q) → ℝ) ≃ᵐ ((Fin m → ℝ) × ℝ) × (Fin q → ℝ) where
  toFun y := ((fun i ↦ y ⟨i.1, by omega⟩, y ⟨m, by omega⟩), fun j ↦ y ⟨m + 1 + j.1, by omega⟩)
  invFun z k := if h1 : k.1 < m then z.1.1 ⟨k.1, h1⟩
    else if h2 : k.1 = m then z.1.2 else z.2 ⟨k.1 - (m + 1), by omega⟩
  left_inv y := funext fun k ↦ by
    dsimp only; split_ifs with h1 h2
    exacts [rfl, congrArg y (Fin.ext h2.symm), congrArg y (Fin.ext (by dsimp only; omega))]
  right_inv _ := Prod.ext (Prod.ext (by funext i; simp [i.2]) (by simp))
    (by funext j; simp [show ¬ m + 1 + j.1 < m by omega, show m + 1 + j.1 ≠ m by omega])
  measurable_toFun :=
    ((measurable_precomp _).prodMk (measurable_pi_apply _)).prodMk (measurable_precomp _)
  measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
    change Measurable fun z : ((Fin m → ℝ) × ℝ) × (Fin q → ℝ) ↦
      if h1 : k.1 < m then z.1.1 ⟨k.1, h1⟩ else if h2 : k.1 = m then z.1.2
      else z.2 ⟨k.1 - (m + 1), by omega⟩
    split_ifs
    exacts [(measurable_pi_apply _).comp (measurable_fst.comp measurable_fst),
      measurable_snd.comp measurable_fst, (measurable_pi_apply _).comp measurable_snd]

private lemma measurePreserving_splitFlagTail (m q : ℕ) :
    MeasurePreserving (splitFlagTail m q) volume volume := by
  refine MeasurePreserving.symm (e := (splitFlagTail m q).symm)
    ⟨(splitFlagTail m q).symm.measurable, ?_⟩
  rw [MeasureTheory.volume_pi]; refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (splitFlagTail m q).symm.measurable (MeasurableSet.univ_pi hs),
    show (splitFlagTail m q).symm ⁻¹' Set.univ.pi s =
        ((Set.univ.pi fun i : Fin m ↦ s ⟨i.1, by omega⟩) ×ˢ s ⟨m, by omega⟩) ×ˢ
          (Set.univ.pi fun j : Fin q ↦ s ⟨m + 1 + j.1, by omega⟩) by
      ext ⟨⟨a, t⟩, b⟩; simp only [mem_preimage, mem_univ_pi, mem_prod]
      refine ⟨fun h ↦ ⟨⟨fun i ↦ by simpa [splitFlagTail, i.2] using h ⟨i.1, by omega⟩,
          by simpa [splitFlagTail] using h ⟨m, by omega⟩⟩,
        fun j ↦ by simpa [splitFlagTail, show ¬ m + 1 + j.1 < m by omega,
          show m + 1 + j.1 ≠ m by omega] using h ⟨m + 1 + j.1, by omega⟩⟩,
        fun ⟨⟨ha, ht⟩, hb⟩ k ↦ ?_⟩
      change (if h1 : k.1 < m then a ⟨k.1, h1⟩ else if h2 : k.1 = m then t
        else b ⟨k.1 - (m + 1), by omega⟩) ∈ s k
      split_ifs with h1 h2
      · exact ha ⟨k.1, h1⟩
      · convert ht using 2; exact Fin.ext h2
      · convert hb ⟨k.1 - (m + 1), by omega⟩ using 2; exact Fin.ext (by dsimp only; omega),
    Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    MeasureTheory.volume_pi, MeasureTheory.volume_pi, Measure.pi_pi, Measure.pi_pi,
    Fin.prod_univ_add (a := m + 1) (b := q) (f := fun k ↦ volume (s k)),
    Fin.prod_univ_castSucc (n := m)]; rfl

private lemma splitFlagTail_mem_flagSimplexSet_iff {m q : ℕ} (r : ℝ)
    (a : Fin m → ℝ) (t : ℝ) (b : Fin q → ℝ) :
    (splitFlagTail m q).symm ((a, t), b) ∈ flagSimplexSet (m + 1 + q) r ↔
      (a ∈ flagSimplexSet m t ∧ 0 ≤ t ∧ t ≤ r) ∧
        (fun j ↦ b j - t) ∈ flagSimplexSet q (r - t) := by
  simp only [mem_flagSimplexSet_iff]
  have ha : ∀ i : Fin m, (splitFlagTail m q).symm ((a, t), b) ⟨i.1, by omega⟩ = a i :=
    fun i ↦ by simp [splitFlagTail, i.2]
  have ht : (splitFlagTail m q).symm ((a, t), b) ⟨m, by omega⟩ = t := by simp [splitFlagTail]
  have hb : ∀ j : Fin q, (splitFlagTail m q).symm ((a, t), b) ⟨m + 1 + j.1, by omega⟩ = b j :=
    fun j ↦ by simp [splitFlagTail, show ¬ m + 1 + j.1 < m by omega, show m + 1 + j.1 ≠ m by omega]
  have hle : ∀ {x y : ℕ} (hx : x < m + 1 + q) (hy : y < m + 1 + q), x ≤ y →
      (⟨x, hx⟩ : Fin (m + 1 + q)) ≤ ⟨y, hy⟩ := fun _ _ h ↦ h
  refine ⟨fun ⟨hbd, hmono⟩ ↦ ⟨⟨⟨fun i ↦ ⟨by simpa [ha] using (hbd ⟨i.1, by omega⟩).1,
        by simpa [ha, ht] using hmono (hle (by omega) (by omega) (by omega : i.1 ≤ m))⟩,
      fun _ _ hi ↦ by simpa [ha] using hmono (hle (by omega) (by omega) hi)⟩,
      by simpa [ht] using (hbd ⟨m, by omega⟩).1, by simpa [ht] using (hbd ⟨m, by omega⟩).2⟩,
      ⟨fun j ↦ ⟨by have := hmono (hle (by omega) (by omega) (by omega : m ≤ m + 1 + j.1))
                   rw [ht, hb] at this; linarith,
                by have := (hbd ⟨m + 1 + j.1, by omega⟩).2; rw [hb] at this; linarith⟩,
      fun j₁ j₂ hj ↦ by
        have := hmono (hle (by omega) (by omega) (by omega : m + 1 + j₁.1 ≤ m + 1 + j₂.1))
        rw [hb, hb] at this; linarith⟩⟩,
    fun ⟨⟨⟨ha_bd, ha_mo⟩, ht0, htr⟩, ⟨hb_bd, hb_mo⟩⟩ ↦ ⟨fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩⟩
  · change (if h1 : k.1 < m then a ⟨k.1, h1⟩ else if h2 : k.1 = m then t
      else b ⟨k.1 - (m + 1), by omega⟩) ∈ Icc 0 r
    split_ifs with h1 h2
    · exact ⟨(ha_bd ⟨k.1, h1⟩).1, (ha_bd ⟨k.1, h1⟩).2.trans htr⟩
    · exact ⟨ht0, htr⟩
    · have h := hb_bd ⟨k.1 - (m + 1), by omega⟩; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · change (if h1 : k₁.1 < m then a ⟨k₁.1, h1⟩ else if h2 : k₁.1 = m then t
        else b ⟨k₁.1 - (m + 1), by omega⟩) ≤
      if h1 : k₂.1 < m then a ⟨k₂.1, h1⟩ else if h2 : k₂.1 = m then t
        else b ⟨k₂.1 - (m + 1), by omega⟩
    have hk' : k₁.1 ≤ k₂.1 := hk
    split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
    · exact ha_mo (show (⟨k₁.1, h1⟩ : Fin m) ≤ ⟨k₂.1, h2⟩ from hk')
    · exact (ha_bd ⟨k₁.1, h1⟩).2
    · linarith [(ha_bd ⟨k₁.1, h1⟩).2, (hb_bd ⟨k₂.1 - (m + 1), by omega⟩).1]
    · exact le_rfl
    · linarith [(hb_bd ⟨k₂.1 - (m + 1), by omega⟩).1]
    · linarith [hb_mo (show (⟨k₁.1 - (m + 1), by omega⟩ : Fin q) ≤
        ⟨k₂.1 - (m + 1), by omega⟩ from by change k₁.1 - (m + 1) ≤ k₂.1 - (m + 1); omega)]

private lemma simplexMeasureFin_map_castAdd {p q : ℕ} {r : ℝ} (hr : 0 < r) :
    (simplexMeasureFin (p + (q + 1)) r).map (fun x (i : Fin p) ↦ x (Fin.castAdd (q + 1) i)) =
      volume.withDensity (fun x : Fin p → ℝ ↦
        if (∀ i, 0 < x i) ∧ ∑ i, x i < r then
          ENNReal.ofReal ((r - ∑ i, x i) ^ q / (q.factorial : ℝ)) else 0) := by
  classical
  cases p with
  | zero =>
    ext s hs; rw [Measure.map_apply (measurable_precomp _) hs, withDensity_apply _ hs]
    rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp
    · have : s = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        rwa [show x = y from funext fun i ↦ Fin.elim0 i]
      subst this; rw [preimage_univ, Measure.restrict_univ, show 0 + (q + 1) = q + 1 by omega,
        simplexMeasureFin_univ q hr, show (fun x : Fin 0 → ℝ ↦ if (∀ i, 0 < x i) ∧ ∑ i, x i < r
          then ENNReal.ofReal ((r - ∑ i, x i) ^ q / (q.factorial : ℝ)) else 0) =
          fun _ ↦ ENNReal.ofReal (r ^ q / (q.factorial : ℝ)) by funext x; simp [hr],
        lintegral_const]; simp [MeasureTheory.volume_pi]
  | succ m =>
    have hsm : simplexMeasureFin ((m + 1) + (q + 1)) r =
        (volume.restrict (flagSimplexSet (m + 1 + q) r)).map (flagSimplexMap (m + 1 + q) r) := by
      have h := simplexMeasureFin_succ (m + 1 + q) r; rwa [ite_of_true hr] at h
    let φ : (Fin (m + 1 + q) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) × (Fin q → ℝ) := (splitFlagTail m q).trans
      ((flagLinearEquiv m).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.prodCongr
        (MeasurableEquiv.refl _))
    have hmp_φ : MeasurePreserving φ volume volume :=
      ((measurePreserving_flagLinearEquiv m).prod (MeasurePreserving.id volume)).comp
        (measurePreserving_splitFlagTail m q)
    let proj : (Fin (m + 1 + q + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun x i ↦ x ⟨i.1, by omega⟩
    have hproj_m : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    rw [show (simplexMeasureFin ((m + 1) + (q + 1)) r).map
          (fun x (i : Fin (m + 1)) ↦ x (Fin.castAdd (q + 1) i)) =
        ((volume.restrict (flagSimplexSet (m + 1 + q) r)).map
          (flagSimplexMap (m + 1 + q) r)).map proj from by rw [← hsm]; rfl,
      Measure.map_map hproj_m (measurable_flagSimplexMap _ _)]
    trans Measure.map (Prod.fst ∘ φ) (volume.restrict (flagSimplexSet (m + 1 + q) r))
    · refine congrArg (fun f ↦ Measure.map f _) (funext fun y ↦ funext fun i ↦ ?_)
      change flagSimplexMap (m + 1 + q) r y ⟨i.1, by omega⟩ =
        flagLinearEquiv m (fun k ↦ y ⟨k.1, by omega⟩, y ⟨m, by omega⟩) i
      rw [flagLinearEquiv_apply, flagSimplexMap_def, flagSimplexMap_def]
      simp only [show i.1 < m + 1 + q by omega, ↓reduceDIte]
      by_cases h1 : i.1 < m <;> by_cases h0 : 0 < i.1 <;>
        simp [h1, h0, show ¬ i.1 < m → i.1 = m by have := i.2; omega]
    rw [← Measure.map_map measurable_fst φ.measurable]; ext s hs
    have hA_m : MeasurableSet (Prod.fst ⁻¹' s ∩ φ.symm ⁻¹' flagSimplexSet (m + 1 + q) r) :=
      (hs.preimage measurable_fst).inter
        ((measurableSet_flagSimplexSet (m + 1 + q) r).preimage φ.symm.measurable)
    rw [Measure.map_apply measurable_fst hs,
      Measure.map_apply φ.measurable (hs.preimage measurable_fst),
      Measure.restrict_apply ((hs.preimage measurable_fst).preimage φ.measurable),
      show φ ⁻¹' (Prod.fst ⁻¹' s) ∩ flagSimplexSet (m + 1 + q) r =
        φ ⁻¹' (Prod.fst ⁻¹' s ∩ φ.symm ⁻¹' flagSimplexSet (m + 1 + q) r) by ext; simp,
      hmp_φ.measure_preimage hA_m.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply hA_m, withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_union_null (measure_union_null
      (measure_iUnion_null fun i : Fin (m + 1) ↦ volume_hyperplane_coord_zero i)
      (volume_sum_eq_const (Nat.succ_pos m) 0)) (volume_sum_eq_const (Nat.succ_pos m) r))] with x hx
    simp only [mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hx
    rcases hx with ⟨⟨hx_ne0, hsum_ne0⟩, hsum_ner⟩
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs]; have hp_snd := flagLinearEquiv_symm_snd m x
      have hpos_iff : ((∀ i, 0 < x i) ∧ ∑ i, x i < r) ↔
          (((flagLinearEquiv m).symm x).1 ∈ flagSimplexSet m (((flagLinearEquiv m).symm x).2) ∧
            0 ≤ ((flagLinearEquiv m).symm x).2 ∧ ((flagLinearEquiv m).symm x).2 ≤ r) := by
        have hfl := flagLinearEquiv_mem_posOrthant_iff m ((flagLinearEquiv m).symm x)
        rw [LinearEquiv.apply_symm_apply] at hfl
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hmem, h0, hle⟩ ↦ ?_⟩
        · obtain ⟨h0, hmem⟩ := hfl.mp
            ⟨fun i ↦ (h1 i).le, Finset.sum_pos (fun i _ ↦ h1 i) Finset.univ_nonempty⟩
          exact ⟨hmem, h0.le, hp_snd.symm ▸ h2.le⟩
        · obtain ⟨hnn, _⟩ := hfl.mpr ⟨lt_of_le_of_ne h0 (hp_snd.symm ▸ Ne.symm hsum_ne0), hmem⟩
          exact ⟨fun i ↦ lt_of_le_of_ne (hnn i) (Ne.symm (hx_ne0 i)),
            lt_of_le_of_ne (hp_snd ▸ hle) hsum_ner⟩
      by_cases hc : (∀ i, 0 < x i) ∧ ∑ i, x i < r
      · rw [ite_of_true hc, show Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ φ.symm ⁻¹'
              flagSimplexSet (m + 1 + q) r) =
            (fun y₂ : Fin q → ℝ ↦ y₂ - fun _ ↦ ∑ i, x i) ⁻¹' flagSimplexSet q (r - ∑ i, x i) by
            ext y₂; have hpos := hpos_iff.mp hc; rw [hp_snd] at hpos
            change (x ∈ s ∧ (splitFlagTail m q).symm ((flagLinearEquiv m).symm x, y₂) ∈
              flagSimplexSet (m + 1 + q) r) ↔ _
            rw [splitFlagTail_mem_flagSimplexSet_iff r, hp_snd]; simp [hxs, hpos, Pi.sub_def],
          (measurePreserving_sub_right (volume : Measure (Fin q → ℝ))
            (fun _ : Fin q ↦ ∑ i, x i)).measure_preimage
            (measurableSet_flagSimplexSet q (r - ∑ i, x i)).nullMeasurableSet,
          volume_flagSimplexSet q (sub_nonneg.mpr hc.2.le)]
      · rw [ite_of_false hc, show Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ φ.symm ⁻¹'
              flagSimplexSet (m + 1 + q) r) = ∅ by
            ext y₂; change (x ∈ s ∧ (splitFlagTail m q).symm ((flagLinearEquiv m).symm x, y₂) ∈
              flagSimplexSet (m + 1 + q) r) ↔ False
            rw [splitFlagTail_mem_flagSimplexSet_iff r]; simp [mt hpos_iff.mpr hc], measure_empty]
    · rw [Set.indicator_of_notMem hxs, show Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ φ.symm ⁻¹'
          flagSimplexSet (m + 1 + q) r) = ∅ by ext; simp [hxs], measure_empty]

private lemma simplexMeasure_sum_map_inl {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {r : ℝ} (hr : 0 < r) :
    (simplexMeasure (I ⊕ J) r).map (fun x (i : I) ↦ x (Sum.inl i)) =
      volume.withDensity (fun x : I → ℝ ↦ by
        classical
        exact if (∀ i, 0 < x i) ∧ ∑ i, x i < r then
          ENNReal.ofReal ((r - ∑ i, x i) ^ (Fintype.card J - 1) /
            ((Fintype.card J - 1).factorial : ℝ)) else 0) := by
  classical
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := J)).ne'
  let p := Fintype.card I; let eI : I ≃ Fin p := Fintype.equivFin I
  let eSum : Fin (p + (q + 1)) ≃ (I ⊕ J) := finSumFinEquiv.symm.trans
    (Equiv.sumCongr eI.symm ((Fintype.equivFin J).trans (finCongr hq)).symm)
  rw [show Fintype.card J - 1 = q by omega]
  have hsm_fin : simplexMeasure (Fin (p + (q + 1))) r = simplexMeasureFin (p + (q + 1)) r := by
    let σ : Equiv.Perm (Fin (p + (q + 1))) :=
      (Fintype.equivFin _).trans (finCongr (Fintype.card_fin _))
    have hdef : simplexMeasure (Fin (p + (q + 1))) r =
        (simplexMeasureFin (p + (q + 1)) r).map (fun x i ↦ x (σ i)) := by
      rw [simplexMeasure_def]
      exact (fun (k₁ k₂ : ℕ) (h : k₁ = k₂) (e : Fin (p + (q + 1)) ≃ Fin k₁) ↦ by
        subst h; rfl : ∀ (k₁ k₂ : ℕ) (h : k₁ = k₂) (e : Fin (p + (q + 1)) ≃ Fin k₁),
          (simplexMeasureFin k₁ r).map (fun x i ↦ x (e i)) =
            (simplexMeasureFin k₂ r).map (fun x i ↦ x (finCongr h (e i))))
        _ _ (Fintype.card_fin _) _
    rw [← simplexMeasure_map_perm σ r, hdef,
      Measure.map_map (measurable_precomp σ.symm) (measurable_precomp σ),
      show ((fun (x : Fin _ → ℝ) i ↦ x (σ.symm i)) ∘ fun x i ↦ x (σ i)) = id from
        funext fun _ ↦ funext fun _ ↦ by simp, Measure.map_id]
  let ψI : (Fin p → ℝ) ≃ᵐ (I → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eI.symm
  have hψI : ∀ (x : Fin p → ℝ) (i : I), ψI x i = x (eI i) := fun x i ↦ by
    conv_lhs => rw [show i = eI.symm (eI i) from (eI.symm_apply_apply i).symm]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) eI.symm x (eI i)
  rw [← simplexMeasure_map_equiv eSum r, hsm_fin,
    Measure.map_map (measurable_precomp Sum.inl) (measurable_precomp eSum.symm),
    show (fun (x : (I ⊕ J) → ℝ) (i : I) ↦ x (Sum.inl i)) ∘
        (fun (x : Fin (p + (q + 1)) → ℝ) (u : I ⊕ J) ↦ x (eSum.symm u)) =
        ⇑ψI ∘ (fun (x : Fin (p + (q + 1)) → ℝ) (j : Fin p) ↦ x (Fin.castAdd (q + 1) j)) from
      funext fun x ↦ funext fun i ↦ by simp [hψI, eSum],
    ← Measure.map_map ψI.measurable (measurable_precomp _), simplexMeasureFin_map_castAdd hr]
  ext s hs
  rw [Measure.map_apply ψI.measurable hs, withDensity_apply _ (ψI.measurable hs),
    withDensity_apply _ hs, ← (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ)
      eI.symm).setLIntegral_comp_preimage_emb ψI.measurableEmbedding _ s]
  refine setLIntegral_congr_fun (ψI.measurable hs) fun x _ ↦ ?_
  have hsum : ∑ i : I, ψI x i = ∑ j : Fin p, x j := by simp_rw [hψI]; exact Equiv.sum_comp eI x
  have hiff : ((∀ j : Fin p, 0 < x j) ∧ ∑ j : Fin p, x j < r) ↔
      ((∀ i : I, 0 < ψI x i) ∧ ∑ i : I, ψI x i < r) := by
    rw [hsum]; exact and_congr_left' ⟨fun h i ↦ by rw [hψI]; exact h (eI i),
      fun h j ↦ by simpa [hψI] using h (eI.symm j)⟩
  by_cases hc : (∀ j : Fin p, 0 < x j) ∧ ∑ j : Fin p, x j < r
  · rw [ite_of_true hc, ite_of_true (hiff.mp hc), hsum]
  · rw [ite_of_false hc, ite_of_false (mt hiff.mpr hc)]

private def splitBoolEquiv (r c : ℕ) :
    (Fin (r + c) → Bool) ≃ (Fin r → Bool) × (Fin c → Bool) where
  toFun σ := (fun i ↦ σ (Fin.castAdd c i), fun j ↦ σ (Fin.natAdd r j))
  invFun p k := if hk : k.1 < r then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - r, by omega⟩
  left_inv σ := funext fun k ↦ by
    dsimp only; split_ifs with hk
    exacts [rfl, congrArg σ (Fin.ext (by dsimp only [Fin.val_natAdd]; omega))]
  right_inv _ := Prod.ext (funext fun i ↦ by simp [i.2])
    (funext fun j ↦ by simp [Fin.val_natAdd, show ¬ r + j.1 < r by omega])

private def splitSignIdxEquiv (r c : ℕ) (σ : Fin (r + c) → Bool) (b : Bool) :
    {i : Fin (r + c) // σ i = b} ≃
      {i : Fin r // σ (Fin.castAdd c i) = b} ⊕ {j : Fin c // σ (Fin.natAdd r j) = b} where
  toFun i := if hi : i.1.1 < r then Sum.inl ⟨⟨i.1.1, hi⟩, by
        simpa [show Fin.castAdd c ⟨i.1.1, hi⟩ = i.1 from Fin.ext rfl] using i.2⟩
    else Sum.inr ⟨⟨i.1.1 - r, by omega⟩, by
      simpa [show Fin.natAdd r ⟨i.1.1 - r, by omega⟩ = i.1 from Fin.ext (by simp; omega)] using i.2⟩
  invFun := Sum.elim (fun i ↦ ⟨Fin.castAdd c i.1, i.2⟩) (fun j ↦ ⟨Fin.natAdd r j.1, j.2⟩)
  left_inv i := by
    dsimp only; split_ifs with hi
    exacts [Subtype.ext (Fin.ext rfl), Subtype.ext (Fin.ext (by simp; omega))]
  right_inv u := by cases u with
    | inl i => simp [i.1.2] | inr j => simp [show ¬ r + j.1.1 < r by omega]

private def splitFinBySign {r : ℕ} (σ : Fin r → Bool) :
    Fin r ≃ posSignIdx σ ⊕ negSignIdx σ where
  toFun i := if hi : σ i = true then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, Bool.eq_false_iff.mpr hi⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv i := by dsimp only; split_ifs <;> rfl
  right_inv u := by cases u with | inl i => simp [i.2] | inr j => simp [Bool.eq_false_iff.mp j.2]

private lemma measurable_simplexMarginalDensity (I : Type*) [Fintype I] (R : ℝ) (k : ℕ) :
    Measurable (fun x : I → ℝ ↦ by
      classical
      exact if (∀ i, 0 < x i) ∧ ∑ i, x i < R then
        ENNReal.ofReal ((R - ∑ i, x i) ^ k / (k.factorial : ℝ)) else 0) := by
  classical
  have hsum_m : Measurable (fun x : I → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  exact (ENNReal.measurable_ofReal.comp (((measurable_const.sub hsum_m).pow_const _).div_const _))
    |>.ite ((show MeasurableSet {x : I → ℝ | ∀ i, 0 < x i} by
        rw [show {x : I → ℝ | ∀ i, 0 < x i} = ⋂ i, {x | 0 < x i} by ext; simp]
        exact MeasurableSet.iInter fun i ↦ measurableSet_Ioi.preimage (measurable_pi_apply i)).inter
      (measurableSet_Iio.preimage hsum_m)) measurable_const

private lemma prod_withDensity_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [SigmaFinite (μ.withDensity f)] [SigmaFinite (ν.withDensity g)] :
    (μ.withDensity f).prod (ν.withDensity g) = (μ.prod ν).withDensity (fun xy ↦ f xy.1 * g xy.2) :=
  Measure.prod_eq fun s t hs ht ↦ by
    rw [withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict,
      lintegral_prod_mul hf.aemeasurable hg.aemeasurable,
      withDensity_apply _ hs, withDensity_apply _ ht]

private lemma simplexMeasure_split_map {r c : ℕ} (σ : Fin (r + c) → Bool) (b : Bool)
    [Nonempty {j : Fin c // σ (Fin.natAdd r j) = b}] {R : ℝ} (hR : 0 < R) :
    (simplexMeasure {i : Fin (r + c) // σ i = b} R).map
        (fun x (i : {i : Fin r // σ (Fin.castAdd c i) = b}) ↦ x ⟨Fin.castAdd c i.1, i.2⟩) =
      volume.withDensity (fun x : {i : Fin r // σ (Fin.castAdd c i) = b} → ℝ ↦ by
        classical
        exact if (∀ i, 0 < x i) ∧ ∑ i, x i < R then
          ENNReal.ofReal
            ((R - ∑ i, x i) ^ (Fintype.card {j : Fin c // σ (Fin.natAdd r j) = b} - 1) /
              ((Fintype.card {j : Fin c // σ (Fin.natAdd r j) = b} - 1).factorial : ℝ))
          else 0) := by
  let e := splitSignIdxEquiv r c σ b
  rw [← simplexMeasure_sum_map_inl (I := {i : Fin r // σ (Fin.castAdd c i) = b})
      (J := {j : Fin c // σ (Fin.natAdd r j) = b}) hR, ← simplexMeasure_map_equiv e R,
    Measure.map_map (measurable_precomp Sum.inl) (measurable_precomp e.symm)]; rfl

private noncomputable def signTailDensity (r c : ℕ) (M N : ℝ)
    (σ : Fin (r + c) → Bool) (ϕ : Fin r → ℝ) : ℝ≥0∞ := by
  classical
  let σC : Fin c → Bool := fun j ↦ σ (Fin.natAdd r j)
  let M' := M - magnetization r ϕ; let N' := N - particleNumber r ϕ
  exact if (∀ i : Fin r, if σ (Fin.castAdd c i) = true then 0 < ϕ i else ϕ i < 0) ∧
      (M', N') ∈ domainA then ENNReal.ofReal
    ((((N' + M') / 2) ^ (Fintype.card (posSignIdx σC) - 1) /
        ((Fintype.card (posSignIdx σC) - 1).factorial : ℝ)) *
      (((N' - M') / 2) ^ (Fintype.card (negSignIdx σC) - 1) /
        ((Fintype.card (negSignIdx σC) - 1).factorial : ℝ))) else 0

private lemma measurable_signTailDensity (r c : ℕ) (M N : ℝ) (σ : Fin (r + c) → Bool) :
    Measurable (signTailDensity r c M N σ) := by
  classical
  have hM := (measurable_const (a := M)).sub (measurable_magnetization r)
  have hN := (measurable_const (a := N)).sub (measurable_particleNumber r)
  exact (ENNReal.measurable_ofReal.comp (((((hN.add hM).div_const 2).pow_const _).div_const _).mul
      ((((hN.sub hM).div_const 2).pow_const _).div_const _))).ite
    ((show MeasurableSet {ϕ : Fin r → ℝ | ∀ i : Fin r,
          if σ (Fin.castAdd c i) = true then 0 < ϕ i else ϕ i < 0} by
        rw [show {ϕ : Fin r → ℝ | ∀ i : Fin r,
            if σ (Fin.castAdd c i) = true then 0 < ϕ i else ϕ i < 0} =
            ⋂ i : Fin r, {ϕ | if σ (Fin.castAdd c i) = true then 0 < ϕ i else ϕ i < 0} by ext; simp]
        exact MeasurableSet.iInter fun i ↦ by
          split_ifs; exacts [measurableSet_Ioi.preimage (measurable_pi_apply i),
            measurableSet_Iio.preimage (measurable_pi_apply i)]).inter
      (isOpen_domainA.measurableSet.preimage (hM.prodMk hN))) measurable_const

private lemma microSignTerm_map_projFirst_eq_withDensity {r c : ℕ} {σ : Fin (r + c) → Bool}
    (hmix : mixedOnTail r c σ) {M N : ℝ} (hA : (M, N) ∈ domainA) :
    (microSignTerm (r + c) σ M N).map (projFirst r c) =
      volume.withDensity (signTailDensity r c M N σ) := by
  classical
  let σR : Fin r → Bool := fun i ↦ σ (Fin.castAdd c i)
  let σC : Fin c → Bool := fun j ↦ σ (Fin.natAdd r j)
  have hmix_full : (∃ i, σ i = true) ∧ (∃ i, σ i = false) :=
    ⟨let ⟨j, hj⟩ := hmix.1; ⟨Fin.natAdd r j, hj⟩, let ⟨j, hj⟩ := hmix.2; ⟨Fin.natAdd r j, hj⟩⟩
  have _ : Nonempty (posSignIdx σC) := let ⟨j, hj⟩ := hmix.1; ⟨⟨j, hj⟩⟩
  have _ : Nonempty (negSignIdx σC) := let ⟨j, hj⟩ := hmix.2; ⟨⟨j, hj⟩⟩
  have _ : Nonempty (posSignIdx σ) := let ⟨i, hi⟩ := hmix_full.1; ⟨⟨i, hi⟩⟩
  have _ : Nonempty (negSignIdx σ) := let ⟨i, hi⟩ := hmix_full.2; ⟨⟨i, hi⟩⟩
  let πPos : (posSignIdx σ → ℝ) → (posSignIdx σR → ℝ) := fun x i ↦ x ⟨Fin.castAdd c i.1, i.2⟩
  let πNeg : (negSignIdx σ → ℝ) → (negSignIdx σR → ℝ) := fun y i ↦ y ⟨Fin.castAdd c i.1, i.2⟩
  have hmapPos := simplexMeasure_split_map σ true (pos_add_div_two_of_mem_domainA hA)
  have hmapNeg := simplexMeasure_split_map σ false (pos_sub_div_two_of_mem_domainA hA)
  have hfPos : IsFiniteMeasure ((simplexMeasure (posSignIdx σ) ((N + M) / 2)).map πPos) := ⟨by
    rw [Measure.map_apply (measurable_precomp _) MeasurableSet.univ, preimage_univ,
      simplexMeasure_univ _ (pos_add_div_two_of_mem_domainA hA)]; exact ENNReal.ofReal_lt_top⟩
  have hfNeg : IsFiniteMeasure ((simplexMeasure (negSignIdx σ) ((N - M) / 2)).map πNeg) := ⟨by
    rw [Measure.map_apply (measurable_precomp _) MeasurableSet.univ, preimage_univ,
      simplexMeasure_univ _ (pos_sub_div_two_of_mem_domainA hA)]; exact ENNReal.ofReal_lt_top⟩
  rw [hmapPos] at hfPos; rw [hmapNeg] at hfNeg
  let eComb : ((posSignIdx σR → ℝ) × (negSignIdx σR → ℝ)) ≃ᵐ (Fin r → ℝ) :=
    { toFun := combineSign σR, invFun := fun ϕ ↦ (fun i ↦ ϕ i.1, fun j ↦ -ϕ j.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by simp [combineSign_apply, i.2])
        (funext fun j ↦ by simp [combineSign_apply, Bool.eq_false_iff.mp j.2])
      right_inv := fun _ ↦ funext fun _ ↦ by rw [combineSign_apply]; split_ifs <;> simp
      measurable_toFun := measurable_combineSign σR
      measurable_invFun := (measurable_precomp Subtype.val).prodMk
        (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.1).neg) }
  have hmp_comb : MeasurePreserving eComb volume volume := by
    refine ⟨eComb.measurable, ?_⟩; rw [MeasureTheory.volume_pi]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply eComb.measurable (MeasurableSet.univ_pi hs),
      show eComb ⁻¹' Set.univ.pi s = (Set.univ.pi fun i : posSignIdx σR ↦ s i.1) ×ˢ
          (Set.univ.pi fun j : negSignIdx σR ↦ Neg.neg ⁻¹' s j.1) by
        ext ⟨x, y⟩; simp only [mem_preimage, mem_univ_pi, mem_prod, eComb, MeasurableEquiv.coe_mk,
          Equiv.coe_fn_mk, combineSign_apply]
        refine ⟨fun h ↦ ⟨fun i ↦ by simpa [i.2] using h i.1,
          fun j ↦ by simpa [Bool.eq_false_iff.mp j.2] using h j.1⟩, fun ⟨hx, hy⟩ i ↦ ?_⟩
        split_ifs with hi; exacts [hx ⟨i, hi⟩, hy ⟨i, Bool.eq_false_iff.mpr hi⟩],
      Measure.volume_eq_prod, Measure.prod_prod, MeasureTheory.volume_pi,
      MeasureTheory.volume_pi, Measure.pi_pi, Measure.pi_pi]
    simp_rw [show ∀ j : negSignIdx σR, volume (Neg.neg ⁻¹' s j.1) = volume (s j.1) from fun j ↦ by
      simpa [show (fun t : ℝ ↦ (-1 : ℝ) * t) = Neg.neg from funext fun t ↦ by ring] using
        Real.volume_preimage_mul_left (show (-1 : ℝ) ≠ 0 by norm_num) (s j.1)]
    exact (Fintype.prod_sum_type
        (fun u ↦ volume (s ((splitFinBySign σR).symm u)))).symm.trans
      (Fintype.prod_equiv (splitFinBySign σR).symm _ _ fun _ ↦ rfl)
  rw [microSignTerm_def, ite_of_true hmix_full,
    Measure.map_map (measurable_projFirst r c) (measurable_combineSign σ),
    show projFirst r c ∘ combineSign σ = combineSign σR ∘ Prod.map πPos πNeg from
      funext fun ⟨_, _⟩ ↦ funext fun i ↦ by
        simp only [Function.comp_apply, Prod.map_apply, projFirst_apply, combineSign_apply, πPos,
          πNeg]; by_cases hi : σ (Fin.castAdd c i) = true <;> simp [hi, σR],
    ← Measure.map_map (measurable_combineSign σR) ((measurable_precomp _).prodMap
      (measurable_precomp _)), ← Measure.map_prod_map _ _ (measurable_precomp _)
      (measurable_precomp _), hmapPos, hmapNeg,
    prod_withDensity_eq volume volume (measurable_simplexMarginalDensity _ _ _)
      (measurable_simplexMarginalDensity _ _ _), ← Measure.volume_eq_prod]
  ext s hs
  rw [show combineSign σR = ⇑eComb from rfl, Measure.map_apply eComb.measurable hs,
    withDensity_apply _ (eComb.measurable hs), withDensity_apply _ hs,
    ← hmp_comb.setLIntegral_comp_preimage_emb eComb.measurableEmbedding _ s]
  refine setLIntegral_congr_fun (eComb.measurable hs) fun ⟨x, y⟩ _ ↦ ?_
  have hsum_split : ∀ F : Fin r → ℝ,
      (∑ i : Fin r, F i) = (∑ i : posSignIdx σR, F i.1) + ∑ j : negSignIdx σR, F j.1 :=
    fun F ↦ (Fintype.sum_equiv (splitFinBySign σR).symm _ F fun _ ↦ rfl).symm.trans
      (Fintype.sum_sum_type _)
  have hM_eq : magnetization r (eComb (x, y)) = (∑ i, x i) - (∑ j, y j) := by
    rw [magnetization_def, hsum_split,
      Finset.sum_congr rfl (g := x) fun i _ ↦ by simp [eComb, combineSign_apply, i.2],
      Finset.sum_congr rfl (g := fun j ↦ -y j) fun j _ ↦ by
        simp [eComb, combineSign_apply, Bool.eq_false_iff.mp j.2], Finset.sum_neg_distrib]; ring
  have hsign_iff : ((∀ i, 0 < x i) ∧ (∀ j, 0 < y j)) ↔
      (∀ i : Fin r, if σR i = true then 0 < eComb (x, y) i else eComb (x, y) i < 0) :=
    ⟨fun ⟨hx, hy⟩ i ↦ by
        change if σR i = true then 0 < combineSign σR (x, y) i else combineSign σR (x, y) i < 0
        rw [combineSign_apply]; split_ifs with hi
        exacts [hx ⟨i, hi⟩, neg_lt_zero.mpr (hy ⟨i, Bool.eq_false_iff.mpr hi⟩)],
      fun h ↦ ⟨fun i ↦ by simpa [eComb, combineSign_apply, i.2] using h i.1, fun j ↦ by
        have hj := h j.1; dsimp only [eComb, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] at hj
        rw [combineSign_apply, ite_of_false (Bool.eq_false_iff.mp j.2),
          dite_eq_right (Bool.eq_false_iff.mp j.2)] at hj; exact neg_lt_zero.mp hj⟩⟩
  have hN_eq : ((∀ i, 0 < x i) ∧ (∀ j, 0 < y j)) →
      particleNumber r (eComb (x, y)) = (∑ i, x i) + (∑ j, y j) := fun ⟨hx, hy⟩ ↦ by
    rw [particleNumber_def, hsum_split,
      Finset.sum_congr rfl (g := x) fun i _ ↦ by
        simp [eComb, combineSign_apply, i.2, abs_of_pos (hx i)],
      Finset.sum_congr rfl (g := y) fun j _ ↦ by
        simp [eComb, combineSign_apply, Bool.eq_false_iff.mp j.2, abs_of_pos (hy j)]]
  dsimp only [signTailDensity]
  by_cases hcond : ((∀ i, 0 < x i) ∧ ∑ i, x i < (N + M) / 2) ∧
      ((∀ j, 0 < y j) ∧ ∑ j, y j < (N - M) / 2)
  · have hN := hN_eq ⟨hcond.1.1, hcond.2.1⟩
    have hA' : (M - magnetization r (eComb (x, y)), N - particleNumber r (eComb (x, y))) ∈
        domainA := by
      rw [mem_domainA_iff, hM_eq, hN, abs_lt]
      exact ⟨by linarith [hcond.1.2, hcond.2.2], by linarith [hcond.1.2, hcond.2.2],
        by linarith [hcond.1.2, hcond.2.2]⟩
    rw [ite_of_true hcond.1, ite_of_true hcond.2,
      ite_of_true ⟨hsign_iff.mp ⟨hcond.1.1, hcond.2.1⟩, hA'⟩,
      show ((N - particleNumber r (eComb (x, y))) + (M - magnetization r (eComb (x, y)))) / 2 =
        (N + M) / 2 - ∑ i, x i by rw [hM_eq, hN]; ring,
      show ((N - particleNumber r (eComb (x, y))) - (M - magnetization r (eComb (x, y)))) / 2 =
        (N - M) / 2 - ∑ j, y j by rw [hM_eq, hN]; ring,
      ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (sub_nonneg.mpr hcond.1.2.le) _)
        (Nat.cast_nonneg _))]
  · have hnotR : ¬ ((∀ i : Fin r,
          if σR i = true then 0 < eComb (x, y) i else eComb (x, y) i < 0) ∧
        (M - magnetization r (eComb (x, y)), N - particleNumber r (eComb (x, y))) ∈ domainA) := by
      rintro ⟨hsgn, hA'⟩; obtain ⟨hx, hy⟩ := hsign_iff.mpr hsgn; have hN := hN_eq ⟨hx, hy⟩
      have habs := abs_lt.mp (mem_domainA_iff.mp hA').2; rw [hM_eq, hN] at habs
      exact hcond ⟨⟨hx, by linarith [habs.1, habs.2]⟩, ⟨hy, by linarith [habs.1, habs.2]⟩⟩
    rw [ite_of_false hnotR]
    by_cases h1 : (∀ i, 0 < x i) ∧ ∑ i, x i < (N + M) / 2
    · rw [ite_of_false (fun h2 ↦ hcond ⟨h1, h2⟩), mul_zero]
    · rw [ite_of_false h1, zero_mul]

/-- Exact Lebesgue density of `microCutACRaw r c M N` on `Fin r → ℝ` for `(M, N) ∈ domainA`. -/
theorem microCutACRaw_eq_withDensity {r c : ℕ} {M N : ℝ} (hA : (M, N) ∈ domainA) :
    microCutACRaw r c M N = volume.withDensity (fun ϕ : Fin r → ℝ ↦ by
      classical exact ENNReal.ofReal (if (M - magnetization r ϕ, N - particleNumber r ϕ) ∈ domainA
        then microPartitionFn c (M - magnetization r ϕ) (N - particleNumber r ϕ) else 0)) := by
  classical
  let eSplit := splitBoolEquiv r c
  rw [microCutACRaw_def, Measure.map_smul (hf := (measurable_projFirst r c).aemeasurable),
    Measure.map_finset_sum (measurable_projFirst r c).aemeasurable,
    Finset.sum_congr rfl fun σ hσ ↦
      microSignTerm_map_projFirst_eq_withDensity (Finset.mem_filter.mp hσ).2 hA,
    show ∑ σ ∈ Finset.univ.filter (mixedOnTail r c), volume.withDensity (signTailDensity r c M N σ)
        = volume.withDensity (fun ϕ ↦ ∑ σ ∈ Finset.univ.filter (mixedOnTail r c),
          signTailDensity r c M N σ ϕ) by
      ext s hs; rw [finset_sum_measure_apply, withDensity_apply _ hs,
        lintegral_finset_sum_eq _ _ fun σ _ ↦ measurable_signTailDensity r c M N σ]
      exact Finset.sum_congr rfl fun σ _ ↦ withDensity_apply _ hs,
    ← withDensity_smul (1 / 2 : ℝ≥0∞)
      (Finset.measurable_sum _ fun σ _ ↦ measurable_signTailDensity r c M N σ)]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr
    (measure_iUnion_null fun i : Fin r ↦ volume_hyperplane_coord_zero i)] with ϕ hϕ
  simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists] at hϕ
  let σ₀ : Fin r → Bool := fun i ↦ decide (0 < ϕ i)
  have hσ₀ : ∀ i : Fin r, if σ₀ i = true then 0 < ϕ i else ϕ i < 0 := fun i ↦ by
    dsimp only [σ₀]; by_cases hp : 0 < ϕ i
    exacts [by simp [hp], by simp [hp, lt_of_le_of_ne (not_lt.mp hp) (hϕ i)]]
  have huniq : ∀ σR : Fin r → Bool,
      (∀ i : Fin r, if σR i = true then 0 < ϕ i else ϕ i < 0) ↔ σR = σ₀ := fun σR ↦
    ⟨fun h ↦ funext fun i ↦ by
      dsimp only [σ₀]; have hi := h i; cases hσi : σR i
      · simp only [hσi, Bool.false_eq_true, ↓reduceIte] at hi; simp [not_lt.mpr hi.le]
      · simp only [hσi, ↓reduceIte] at hi; simp [hi], fun h ↦ h ▸ hσ₀⟩
  let M' := M - magnetization r ϕ; let N' := N - particleNumber r ϕ
  change (1 / 2 : ℝ≥0∞) * ∑ σ ∈ Finset.univ.filter (mixedOnTail r c),
    signTailDensity r c M N σ ϕ =
      ENNReal.ofReal (if (M', N') ∈ domainA then microPartitionFn c M' N' else 0)
  by_cases hA' : (M', N') ∈ domainA
  · rw [ite_of_true hA']
    let S_mix : Finset (Fin c → Bool) :=
      Finset.univ.filter fun τ ↦ (∃ j : Fin c, τ j = true) ∧ (∃ j : Fin c, τ j = false)
    have hsum_eq : ∑ σ ∈ Finset.univ.filter (mixedOnTail r c), signTailDensity r c M N σ ϕ =
        ∑ τ : Fin c → Bool, microSignTerm c τ M' N' Set.univ := by
      have h1 : ∑ σ ∈ Finset.univ.filter (mixedOnTail r c), signTailDensity r c M N σ ϕ =
          ∑ τ ∈ S_mix, signTailDensity r c M N (eSplit.symm (σ₀, τ)) ϕ := by
        rw [← Finset.sum_subset (show S_mix.image (fun τ ↦ eSplit.symm (σ₀, τ)) ⊆
            Finset.univ.filter (mixedOnTail r c) from fun σ hσ ↦ by
          rcases Finset.mem_image.mp hσ with ⟨τ, hτ, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [mixedOnTail_iff, eSplit, splitBoolEquiv] using (Finset.mem_filter.mp hτ).2⟩)]
        · rw [Finset.sum_image fun _ _ _ _ h ↦ by simpa using congrArg (fun σ ↦ (eSplit σ).2) h]
        · intro σ hσ hnot; dsimp only [signTailDensity]; rw [ite_eq_right_iff]; rintro ⟨hsgn, _⟩
          exact absurd (Finset.mem_image.mpr ⟨(eSplit σ).2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩,
            by rw [← (huniq (eSplit σ).1).mp hsgn, eSplit.symm_apply_apply]⟩) hnot
      rw [h1, ← Finset.sum_subset (Finset.subset_univ S_mix) (fun τ _ hτ ↦ by
        rw [Finset.mem_filter] at hτ; simp only [Finset.mem_univ, true_and] at hτ
        rw [microSignTerm_def, ite_of_false hτ]; simp)]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hτ_mix := (Finset.mem_filter.mp hτ).2
      have _ : Nonempty (posSignIdx τ) := let ⟨j, hj⟩ := hτ_mix.1; ⟨⟨j, hj⟩⟩
      have _ : Nonempty (negSignIdx τ) := let ⟨j, hj⟩ := hτ_mix.2; ⟨⟨j, hj⟩⟩
      dsimp only [signTailDensity]
      rw [ite_of_true ⟨fun i ↦ by simpa [eSplit, splitBoolEquiv, i.2] using hσ₀ i, hA'⟩]
      simp only [show (fun j : Fin c ↦ eSplit.symm (σ₀, τ) (Fin.natAdd r j)) = τ from
        funext fun j ↦ by simp [eSplit, splitBoolEquiv, show ¬ r + j.1 < r by omega]]
      rw [microSignTerm_def, ite_of_true hτ_mix,
        Measure.map_apply (measurable_combineSign τ) MeasurableSet.univ, preimage_univ,
        ← univ_prod_univ, Measure.prod_prod,
        simplexMeasure_univ _ (pos_add_div_two_of_mem_domainA hA'),
        simplexMeasure_univ _ (pos_sub_div_two_of_mem_domainA hA'),
        ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (pos_add_div_two_of_mem_domainA hA').le _)
          (Nat.cast_nonneg _))]
    rw [hsum_eq, microPartitionFn_def, microMeasureRaw_of_mem_domainA hA', smul_apply, smul_eq_mul,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)),
      finset_sum_measure_apply]
  · rw [ite_of_false hA', ENNReal.ofReal_zero]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ by
      dsimp only [signTailDensity]; exact ite_of_false fun h ↦ hA' h.2)

private lemma pow_div_factorial_mul_exp_le {x X : ℝ} (hx : 0 < x) (hX : 0 < X) (k : ℕ) :
    X ^ k / (k.factorial : ℝ) * Real.exp (-(x * X)) ≤ (x⁻¹) ^ k := by
  have h1 := mul_le_mul_of_nonneg_right
    (Real.pow_div_factorial_le_exp (x * X) (mul_nonneg hx.le hX.le) k) (Real.exp_pos (-(x * X))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  rw [show X ^ k / (k.factorial : ℝ) * Real.exp (-(x * X)) =
    (x⁻¹) ^ k * ((x * X) ^ k / (k.factorial : ℝ) * Real.exp (-(x * X))) by
      rw [mul_pow, inv_pow]; field_simp [hx.ne']]
  exact mul_le_of_le_one_right (by positivity) h1

private lemma pow_pred_div_factorial_le {A x : ℝ} {k : ℕ} (hA : 0 < A) (hx : 0 < x) (hk : 1 ≤ k) :
    A ^ (k - 1) / ((k - 1).factorial : ℝ) ≤ ((k : ℝ) / A) * (x⁻¹) ^ k * Real.exp (x * A) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (show k.factorial = k * (k - 1).factorial by
      conv_lhs => rw [hk_eq, Nat.factorial_succ, ← hk_eq])
  rw [show A ^ (k - 1) / ((k - 1).factorial : ℝ) =
      ((k : ℝ) / A) * (x⁻¹) ^ k * ((x * A) ^ k / (k.factorial : ℝ)) by
    rw [mul_pow, inv_pow, hfac, show A ^ k = A ^ (k - 1) * A by conv_lhs => rw [hk_eq, pow_succ]]
    field_simp [hx.ne', hA.ne', (by positivity : ((k - 1).factorial : ℝ) ≠ 0),
      (by positivity : (k : ℝ) ≠ 0)]]
  exact mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp (x * A) (mul_nonneg hx.le hA.le) k) (by positivity)

/-- Pointwise `L^∞` upper bound on the microcanonical partition function tilted by
`exp (-β M' - μ N')` for all `c ≥ 2` and `(M', N'), (β, μ) ∈ domainA`. -/
theorem microPartitionFn_mul_exp_le {c : ℕ} (hc : 2 ≤ c) {M' N' β μ : ℝ}
    (hMN : (M', N') ∈ domainA) (hβμ : (β, μ) ∈ domainA) :
    microPartitionFn c M' N' * Real.exp (-β * M' - μ * N') ≤
      ((μ ^ 2 - β ^ 2) / 2) * grandCanonicalZ β μ ^ c := by
  let x := μ + β; let y := μ - β; let X := (N' + M') / 2; let Y := (N' - M') / 2
  have hx : 0 < x := by linarith [(abs_lt.mp (mem_domainA_iff.mp hβμ).2).1]
  have hy : 0 < y := by linarith [(abs_lt.mp (mem_domainA_iff.mp hβμ).2).2]
  have hX := pos_add_div_two_of_mem_domainA hMN; have hY := pos_sub_div_two_of_mem_domainA hMN
  rw [microPartitionFn_eq_sum_of_mem_domainA_raw hc hMN,
    show Real.exp (-β * M' - μ * N') = Real.exp (-(x * X)) * Real.exp (-(y * Y)) by
      rw [← Real.exp_add]; congr 1; dsimp only [x, y, X, Y]; ring, mul_assoc, Finset.sum_mul]
  have hsum_le : ∑ k ∈ Finset.Icc 1 (c - 1),
      (Nat.choose c k : ℝ) * (X ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        (Y ^ (c - k - 1) / ((c - k - 1).factorial : ℝ)) *
        (Real.exp (-(x * X)) * Real.exp (-(y * Y))) ≤ (x * y) * grandCanonicalZ β μ ^ c := by
    refine (Finset.sum_le_sum (g := fun k ↦ (x * y) * ((x⁻¹) ^ k * (y⁻¹) ^ (c - k) *
        (Nat.choose c k : ℝ))) fun k hk ↦ ?_).trans ?_
    · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkc⟩
      have hprod := mul_le_mul (pow_div_factorial_mul_exp_le hx hX (k - 1))
        (pow_div_factorial_mul_exp_le hy hY (c - k - 1)) (by positivity) (by positivity)
      calc _ = (Nat.choose c k : ℝ) *
              ((X ^ (k - 1) / ((k - 1).factorial : ℝ) * Real.exp (-(x * X))) *
               (Y ^ (c - k - 1) / ((c - k - 1).factorial : ℝ) * Real.exp (-(y * Y)))) := by ring
        _ ≤ (Nat.choose c k : ℝ) * ((x⁻¹) ^ (k - 1) * (y⁻¹) ^ (c - k - 1)) :=
            mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
        _ = (x * y) * ((x⁻¹) ^ k * (y⁻¹) ^ (c - k) * (Nat.choose c k : ℝ)) := by
            rw [show (x⁻¹) ^ k = (x⁻¹) ^ (k - 1) * x⁻¹ by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ],
              show (y⁻¹) ^ (c - k) = (y⁻¹) ^ (c - k - 1) * y⁻¹ by
                conv_lhs => rw [show c - k = (c - k - 1) + 1 by omega, pow_succ]]
            field_simp [hx.ne', hy.ne']
    · rw [← Finset.mul_sum, grandCanonicalZ_apply, add_pow]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
        (fun _ _ _ ↦ by positivity)) (by positivity)
  exact (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans_eq (by dsimp only [x, y]; ring)

end CutDecomposition

end Papers.arxiv_2310_02899
