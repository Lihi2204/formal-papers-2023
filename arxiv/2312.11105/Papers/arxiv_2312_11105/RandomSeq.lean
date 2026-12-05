module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Christian Weiß, "Weak
   Poissonian box correlations of higher order", arXiv:2312.11105 (v1),
   https://arxiv.org/abs/2312.11105. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11105.EquivCorr
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Papers.arxiv_2312_11105.IntegralChar
import PaperLib.NumberTheory.Equidistribution.Discrepancy
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Almost-Sure Higher-Order Poissonian Correlations of Uniform Random Sequences

Almost-sure $(k, 1)$-Poissonian correlations (and $(k, 1)$-Poissonian box correlations) of
independent uniformly distributed random variables in $[0, 1)$ for all orders $k \ge 2$, together
with canonical product-space instantiations and unconditional sequence existence, from Fiedler and
Weiß, *"Weak Poissonian box correlations of higher order"* (`arXiv:2312.11105v1`), formalized
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.11105».ae_hasPoissonianCorr_of_iIndepFun_map_eq`: independent random
  variables whose marginal laws equal Lebesgue measure restricted to `[0, 1)` almost surely have
  `(k, 1)`-Poissonian correlations for all `k ≥ 2`.
* `Papers.«arxiv-2312.11105».ae_hasPoissonianCorr_of_iIndepFun_isUniform`: independent random
  variables uniformly distributed on `[0, 1)` almost surely have `(k, 1)`-Poissonian correlations
  for all `k ≥ 2`.
* `Papers.«arxiv-2312.11105».ae_hasPoissonianBoxCorr_of_iIndepFun_map_eq`,
  `Papers.«arxiv-2312.11105».ae_hasPoissonianBoxCorr_of_iIndepFun_isUniform`: corresponding
  almost-sure `(k, 1)`-Poissonian box correlation theorems for all `k ≥ 2`.
* `Papers.«arxiv-2312.11105».ae_infinitePi_hasPoissonianCorr`: on the canonical infinite product
  space `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ volume.restrict [0, 1)))`, almost every sequence lies
  in `[0, 1)` at every index and has `(k, 1)`-Poissonian correlations for all `k ≥ 2`.
* `Papers.«arxiv-2312.11105».exists_seq_hasPoissonianCorr_all_orders`,
  `Papers.«arxiv-2312.11105».exists_seq_hasPoissonianBoxCorr_all_orders`: existence of a concrete
  sequence in `[0, 1)` having `(k, 1)`-Poissonian (and box) correlations simultaneously for all
  `k ≥ 2`.
* `Papers.«arxiv-2312.11105».errata_thm_poiss_corr_eq_def_fun_G_H_counterexample`: existence of a
  sequence in `[0, 1)` having `(3, 1)`-Poissonian box correlations (with integral limit
  `phiTrue 2 s`) whose `G_1 · H_1` integral does not converge to `phiRec 2 s`.

## Source correspondence

* `main.tex` (`arXiv:2312.11105v1`, Section 1):
  - Lines 107–109 (citing Hauke–Zafeiropoulos Appendix B):
    `ae_hasPoissonianCorr_of_iIndepFun_isUniform`, `ae_hasPoissonianCorr_of_iIndepFun_map_eq`,
    `exists_seq_hasPoissonianCorr_all_orders`.
  - Lines 111–115 (implication for box correlations):
    `ae_hasPoissonianBoxCorr_of_iIndepFun_isUniform`,
    `exists_seq_hasPoissonianBoxCorr_all_orders`.
  - `\label{thm:poiss_corr_eq_def_fun_G_H}` (`β = 1, k = 3` counterexample):
    `errata_thm_poiss_corr_eq_def_fun_G_H_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for `errata_thm_poiss_corr_eq_def_fun_G_H_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2312_11105

/-! ### 1. Nearest-Integer Distance and One-Dimensional Circular Integrals -/

private noncomputable def unitMeasure : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

private lemma isProbabilityMeasure_unitMeasure : IsProbabilityMeasure unitMeasure := by
  refine ⟨?_⟩
  rw [unitMeasure, Measure.restrict_apply_univ, Real.volume_Ico]
  norm_num

private lemma measurable_signedDistInt : Measurable signedDistInt := by
  have h : signedDistInt =
      fun x ↦ if Int.fract x ≤ 1 / 2 then Int.fract x else Int.fract x - 1 :=
    funext signedDistInt_def
  rw [h]
  exact Measurable.ite (measurableSet_le measurable_fract measurable_const)
    measurable_fract (measurable_fract.sub measurable_const)

private lemma signedDistInt_eq_self_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    signedDistInt u = u := by
  rcases hu with ⟨hu1, hu2⟩
  rw [signedDistInt_def]
  by_cases h0 : 0 ≤ u
  · rw [Int.fract_eq_self.mpr ⟨h0, by linarith⟩,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : u ≤ 1 / 2) h)]
  · push Not at h0
    have hfl : ⌊u⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; exact h0⟩
    rw [Int.fract, hfl, Int.cast_neg, Int.cast_one, sub_neg_eq_add,
      ite_eq_right_iff.mpr (fun h ↦ by linarith)]
    ring

private lemma distInt_neg_eq (θ : ℝ) : Real.distInt (-θ) = Real.distInt θ := by
  have hle : ∀ x : ℝ, Real.distInt (-x) ≤ Real.distInt x := fun x ↦ by
    obtain ⟨t, ht⟩ := (Real.isLeast_abs_sub_int_distInt x).1
    have hmem : |-x - (-t : ℤ)| ∈ {y : ℝ | ∃ k : ℤ, y = |-x - k|} := ⟨-t, rfl⟩
    calc Real.distInt (-x) ≤ |-x - (-t : ℤ)| :=
          (Real.isLeast_abs_sub_int_distInt (-x)).2 hmem
      _ = |-(x - t)| := by push_cast; ring_nf
      _ = Real.distInt x := by rw [abs_neg, ← ht]
  exact le_antisymm (hle θ) (by have h := hle (-θ); rwa [neg_neg] at h)

private lemma distInt_add_le (α β : ℝ) :
    Real.distInt (α + β) ≤ Real.distInt α + Real.distInt β := by
  obtain ⟨t₁, ht₁⟩ := (Real.isLeast_abs_sub_int_distInt α).1
  obtain ⟨t₂, ht₂⟩ := (Real.isLeast_abs_sub_int_distInt β).1
  have hmem : |(α + β) - ((t₁ + t₂ : ℤ) : ℝ)| ∈ {y : ℝ | ∃ k : ℤ, y = |(α + β) - k|} :=
    ⟨t₁ + t₂, rfl⟩
  calc Real.distInt (α + β)
      ≤ |(α + β) - ((t₁ + t₂ : ℤ) : ℝ)| := (Real.isLeast_abs_sub_int_distInt (α + β)).2 hmem
    _ = |(α - t₁) + (β - t₂)| := by push_cast; ring_nf
    _ ≤ |α - t₁| + |β - t₂| := abs_add_le _ _
    _ = Real.distInt α + Real.distInt β := by rw [← ht₁, ← ht₂]

private lemma distInt_sub_le (a b c : ℝ) :
    Real.distInt (a - c) ≤ Real.distInt (a - b) + Real.distInt (b - c) := by
  simpa [sub_add_sub_cancel] using distInt_add_le (a - b) (b - c)

private lemma distInt_zero_eq : Real.distInt 0 = 0 := by
  rw [← abs_signedDistInt, signedDistInt_zero, abs_zero]

private lemma integral_unitMeasure_of_periodic {g : ℝ → ℝ} (hper : Function.Periodic g 1)
    (z₀ : ℝ) :
    ∫ t, g t ∂unitMeasure = ∫ u in Set.Ioo (-1 / 2 : ℝ) (1 / 2), g (u + z₀) := by
  calc ∫ t, g t ∂unitMeasure
      = ∫ t in Set.Ico (0 : ℝ) 1, g t := rfl
    _ = ∫ t in Set.Ioc (0 : ℝ) 1, g t := setIntegral_congr_set Ico_ae_eq_Ioc
    _ = ∫ t in (0 : ℝ)..(0 + 1), g t := by
        rw [zero_add, intervalIntegral.integral_of_le zero_le_one]
    _ = ∫ t in (z₀ - 1 / 2)..(z₀ - 1 / 2 + 1), g t := hper.intervalIntegral_add_eq 0 (z₀ - 1 / 2)
    _ = ∫ t in (-1 / 2 + z₀)..(1 / 2 + z₀), g t := by ring_nf
    _ = ∫ u in (-1 / 2 : ℝ)..(1 / 2), g (u + z₀) :=
        (intervalIntegral.integral_comp_add_right g z₀).symm
    _ = ∫ u in Set.Ioc (-1 / 2 : ℝ) (1 / 2), g (u + z₀) :=
        intervalIntegral.integral_of_le (by norm_num)
    _ = ∫ u in Set.Ioo (-1 / 2 : ℝ) (1 / 2), g (u + z₀) :=
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm

private lemma integral_unitMeasure_indicator_signedDistInt {α β : ℝ}
    (hα : -1 / 2 < α) (hαβ : α ≤ β) (hβ : β < 1 / 2) (z₀ : ℝ) :
    ∫ t, (Set.Icc α β).indicator (1 : ℝ → ℝ) (signedDistInt (t - z₀)) ∂unitMeasure = β - α := by
  have hper : Function.Periodic
      (fun t : ℝ ↦ (Set.Icc α β).indicator (1 : ℝ → ℝ) (signedDistInt (t - z₀))) 1 := fun t ↦ by
    dsimp only
    rw [show t + 1 - z₀ = (t - z₀) + (1 : ℤ) by push_cast; ring, signedDistInt_add_intCast]
  rw [integral_unitMeasure_of_periodic hper z₀]
  have hcongr : EqOn
      (fun u : ℝ ↦ (Set.Icc α β).indicator (1 : ℝ → ℝ) (signedDistInt (u + z₀ - z₀)))
      ((Set.Icc α β).indicator (1 : ℝ → ℝ)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := fun u hu ↦ by
    dsimp only; rw [add_sub_cancel_right, signedDistInt_eq_self_of_mem_Ioo hu]
  have hsub : Set.Icc α β ⊆ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
    fun u hu ↦ ⟨lt_of_lt_of_le hα hu.1, lt_of_le_of_lt hu.2 hβ⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_self_of_subset_left hsub]
  simp [Real.volume_real_Icc_of_le hαβ]

private lemma integral_unitMeasure_indicator_mul_signedDistInt {a b : ℝ} {N : ℕ}
    (hN : 0 < (N : ℝ)) (ha : -(N : ℝ) / 2 < a) (hab : a ≤ b) (hb : b < (N : ℝ) / 2) (z₀ : ℝ) :
    ∫ t, (Set.Icc a b).indicator (1 : ℝ → ℝ)
        ((N : ℝ) * signedDistInt (t - z₀)) ∂unitMeasure = (b - a) / (N : ℝ) := by
  have heq : (fun t : ℝ ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ)
        ((N : ℝ) * signedDistInt (t - z₀))) =
      fun t : ℝ ↦ (Set.Icc (a / (N : ℝ)) (b / (N : ℝ))).indicator (1 : ℝ → ℝ)
        (signedDistInt (t - z₀)) := by
    ext t
    have hmem : (N : ℝ) * signedDistInt (t - z₀) ∈ Set.Icc a b ↔
        signedDistInt (t - z₀) ∈ Set.Icc (a / (N : ℝ)) (b / (N : ℝ)) := by
      simp only [Set.mem_Icc, div_le_iff₀ hN, le_div_iff₀ hN, mul_comm (N : ℝ)]
    by_cases ht : signedDistInt (t - z₀) ∈ Set.Icc (a / (N : ℝ)) (b / (N : ℝ))
    · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht]
  rw [heq, integral_unitMeasure_indicator_signedDistInt
    (by rw [lt_div_iff₀ hN]; linarith) (div_le_div_of_nonneg_right hab hN.le)
    (by rw [div_lt_iff₀ hN]; linarith) z₀, sub_div]

private lemma integral_unitMeasure_indicator_distInt_le {r : ℝ} (hr : 0 ≤ r) (z₀ : ℝ) :
    ∫ t, {w : ℝ | Real.distInt (w - z₀) ≤ r}.indicator (1 : ℝ → ℝ) t ∂unitMeasure ≤ 2 * r := by
  have hper : Function.Periodic
      (fun t : ℝ ↦ {w : ℝ | Real.distInt (w - z₀) ≤ r}.indicator (1 : ℝ → ℝ) t) 1 := fun t ↦ by
    have hdist : Real.distInt (t + 1 - z₀) = Real.distInt (t - z₀) := by
      rw [← abs_signedDistInt, show t + 1 - z₀ = (t - z₀) + (1 : ℤ) by push_cast; ring,
        signedDistInt_add_intCast, abs_signedDistInt]
    have hmem : (t + 1 ∈ {w : ℝ | Real.distInt (w - z₀) ≤ r}) ↔
        (t ∈ {w : ℝ | Real.distInt (w - z₀) ≤ r}) := by
      change (Real.distInt (t + 1 - z₀) ≤ r) ↔ (Real.distInt (t - z₀) ≤ r); rw [hdist]
    simp only [Set.indicator_apply, Pi.one_apply, hmem]
  rw [integral_unitMeasure_of_periodic hper z₀]
  have hcongr : EqOn
      (fun u : ℝ ↦ {w : ℝ | Real.distInt (w - z₀) ≤ r}.indicator (1 : ℝ → ℝ) (u + z₀))
      ((Set.Icc (-r) r).indicator (1 : ℝ → ℝ)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := fun u hu ↦ by
    have hdist : Real.distInt (u + z₀ - z₀) = |u| := by
      rw [add_sub_cancel_right, ← abs_signedDistInt, signedDistInt_eq_self_of_mem_Ioo hu]
    have hmem : (u + z₀ ∈ {w : ℝ | Real.distInt (w - z₀) ≤ r}) ↔ u ∈ Set.Icc (-r) r := by
      change Real.distInt (u + z₀ - z₀) ≤ r ↔ u ∈ Set.Icc (-r) r
      rw [hdist, Set.mem_Icc, abs_le]
    simp only [Set.indicator_apply, Pi.one_apply, hmem]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hint : Integrable ((Set.Icc (-r) r).indicator (1 : ℝ → ℝ)) volume :=
    (integrableOn_const
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Icc
  calc ∫ u in Set.Ioo (-1 / 2 : ℝ) (1 / 2), (Set.Icc (-r) r).indicator (1 : ℝ → ℝ) u
      ≤ ∫ u, (Set.Icc (-r) r).indicator (1 : ℝ → ℝ) u :=
        setIntegral_le_integral hint (Eventually.of_forall fun u ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u)
    _ = 2 * r := by
        rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith)]
        ring

/-! ### 2. Tuple Indicators, Joint Laws, and Variance Bound -/

private def boxSet {m : ℕ} (a b : Fin m → ℝ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)

private noncomputable def tupleBoxFn {m : ℕ} (a b : Fin m → ℝ) (N : ℕ)
    (z : Fin (m + 1) → ℝ) : ℝ :=
  (boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)
    (fun l ↦ (N : ℝ) * signedDistInt (z (Fin.castSucc l) - z (Fin.last m)))

private lemma measurable_tupleBoxFn {m : ℕ} (a b : Fin m → ℝ) (N : ℕ) :
    Measurable (tupleBoxFn a b N) := by
  refine (measurable_const.indicator
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).comp ?_
  refine Measurable.of_eval fun l ↦ measurable_const.mul ?_
  exact measurable_signedDistInt.comp
    ((measurable_pi_apply (Fin.castSucc l)).sub (measurable_pi_apply (Fin.last m)))

private lemma tupleBoxFn_nonneg {m : ℕ} (a b : Fin m → ℝ) (N : ℕ) (z : Fin (m + 1) → ℝ) :
    0 ≤ tupleBoxFn a b N z :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

private lemma tupleBoxFn_le_one {m : ℕ} (a b : Fin m → ℝ) (N : ℕ) (z : Fin (m + 1) → ℝ) :
    tupleBoxFn a b N z ≤ 1 := by
  unfold tupleBoxFn
  by_cases h : (fun l ↦ (N : ℝ) * signedDistInt (z (Fin.castSucc l) - z (Fin.last m))) ∈
      boxSet a b
  · rw [Set.indicator_of_mem h, Pi.one_apply]
  · rw [Set.indicator_of_notMem h]; exact zero_le_one

private lemma tupleBoxFn_mul_le_one {m : ℕ} (a b : Fin m → ℝ) (N : ℕ)
    (z₁ z₂ : Fin (m + 1) → ℝ) :
    tupleBoxFn a b N z₁ * tupleBoxFn a b N z₂ ≤ 1 :=
  (mul_le_of_le_one_right (tupleBoxFn_nonneg a b N z₁) (tupleBoxFn_le_one a b N z₂)).trans
    (tupleBoxFn_le_one a b N z₁)

private lemma tupleBoxFn_eq_prod {m : ℕ} (a b : Fin m → ℝ) (N : ℕ) (z : Fin (m + 1) → ℝ) :
    tupleBoxFn a b N z =
      ∏ l : Fin m, (Set.Icc (a l) (b l)).indicator (1 : ℝ → ℝ)
        ((N : ℝ) * signedDistInt (z (Fin.castSucc l) - z (Fin.last m))) := by
  unfold tupleBoxFn boxSet
  by_cases hz : (fun l ↦ (N : ℝ) * signedDistInt (z (Fin.castSucc l) - z (Fin.last m))) ∈
      Set.pi Set.univ fun l ↦ Set.Icc (a l) (b l)
  · rw [Set.indicator_of_mem hz, Pi.one_apply]
    exact (Finset.prod_eq_one fun l _ ↦
      Set.indicator_of_mem (hz l (Set.mem_univ l)) _).symm
  · rw [Set.indicator_of_notMem hz]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
    obtain ⟨l₀, hl₀⟩ := hz
    exact (Finset.prod_eq_zero (Finset.mem_univ l₀)
      (Set.indicator_of_notMem hl₀ _)).symm

private lemma corrAvg_eq_sum_tupleBoxFn (x : ℕ → ℝ) (m : ℕ) (a b : Fin m → ℝ) (N : ℕ) :
    corrAvg x (m + 1) 1 ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N =
      (∑ i ∈ distinctTupleFinset (m + 1) N, tupleBoxFn a b N (fun r ↦ x (i r))) /
        (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [corrAvg_zero x (by omega : 1 ≤ m + 1), distinctTupleFinset_zero_of_pos (by omega)]
    simp
  · rw [corrAvg_def]
    have hm0 : m + 1 ≠ 0 := by omega
    simp only [hm0, ↓reduceDIte]
    have hexp : ((m + 1 : ℕ) : ℝ) - ((m + 1 - 1 : ℕ) : ℝ) * (1 : ℝ) = 1 := by
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]; push_cast; ring
    rw [hexp, Real.rpow_one]
    rfl

private lemma integrable_comp_tupleBoxFn {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {m : ℕ} (a b : Fin m → ℝ) (N : ℕ)
    {φ : α → Fin (m + 1) → ℝ} (hφ : Measurable φ) :
    Integrable (fun ω ↦ tupleBoxFn a b N (φ ω)) ν := by
  refine Integrable.of_bound ((measurable_tupleBoxFn a b N).comp hφ).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (tupleBoxFn_nonneg a b N _)]
  exact tupleBoxFn_le_one a b N _

private lemma map_injective_tuple_eq_pi {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ n, Measurable (X n))
    (hmap : ∀ n, P.map (X n) = unitMeasure) {u : ι → ℕ} (hu : Function.Injective u) :
    P.map (fun ω s ↦ X (u s) ω) = Measure.pi (fun _ : ι ↦ unitMeasure) := by
  have hindep_u : iIndepFun (fun s ω ↦ X (u s) ω) P := hindep.precomp hu
  rw [hindep_u.map_fun_eq_pi_map (fun s ↦ (hmeas (u s)).aemeasurable)]
  congr 1; ext s : 1; exact hmap (u s)

private lemma integral_pi_tupleBoxFn {m : ℕ} (a b : Fin m → ℝ) (hab : ∀ l, a l ≤ b l)
    {N : ℕ} (hN_pos : 0 < (N : ℝ))
    (ha : ∀ l, -(N : ℝ) / 2 < a l) (hb : ∀ l, b l < (N : ℝ) / 2) :
    ∫ z : Fin (m + 1) → ℝ, tupleBoxFn a b N z ∂Measure.pi (fun _ ↦ unitMeasure) =
      (∏ l : Fin m, (b l - a l)) / (N : ℝ) ^ m := by
  have : IsProbabilityMeasure unitMeasure := isProbabilityMeasure_unitMeasure
  let μ : Fin (m + 1) → Measure ℝ := fun _ ↦ unitMeasure
  have hmp := (measurePreserving_piFinSuccAbove μ (Fin.last m)).symm
  rw [← hmp.integral_comp']
  have hint_prod : Integrable
      (fun p : ℝ × (Fin m → ℝ) ↦ tupleBoxFn a b N
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm p))
      (unitMeasure.prod (Measure.pi fun _ : Fin m ↦ unitMeasure)) :=
    integrable_comp_tupleBoxFn _ a b N (MeasurableEquiv.measurable _)
  rw [integral_prod _ hint_prod]
  have hinner : ∀ z₀ : ℝ,
      ∫ w : Fin m → ℝ, tupleBoxFn a b N
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ)
            (Fin.last m)).symm (z₀, w))
        ∂Measure.pi (fun _ : Fin m ↦ unitMeasure) =
      (∏ l : Fin m, (b l - a l)) / (N : ℝ) ^ m := fun z₀ ↦ by
    have hfun : (fun w : Fin m → ℝ ↦ tupleBoxFn a b N
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ)
            (Fin.last m)).symm (z₀, w))) =
        fun w : Fin m → ℝ ↦ ∏ l : Fin m, (Set.Icc (a l) (b l)).indicator (1 : ℝ → ℝ)
          ((N : ℝ) * signedDistInt (w l - z₀)) := by
      ext w; rw [tupleBoxFn_eq_prod]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [hfun]
    calc (∫ w : Fin m → ℝ, ∏ l : Fin m, (Set.Icc (a l) (b l)).indicator (1 : ℝ → ℝ)
            ((N : ℝ) * signedDistInt (w l - z₀)) ∂Measure.pi (fun _ : Fin m ↦ unitMeasure))
        = ∏ l : Fin m, ∫ t, (Set.Icc (a l) (b l)).indicator (1 : ℝ → ℝ)
            ((N : ℝ) * signedDistInt (t - z₀)) ∂unitMeasure :=
          integral_fintype_prod_eq_prod (f := fun l t ↦
            (Set.Icc (a l) (b l)).indicator (1 : ℝ → ℝ) ((N : ℝ) * signedDistInt (t - z₀)))
      _ = ∏ l : Fin m, ((b l - a l) / (N : ℝ)) :=
          Finset.prod_congr rfl fun l _ ↦
            integral_unitMeasure_indicator_mul_signedDistInt hN_pos (ha l) (hab l) (hb l) z₀
      _ = (∏ l : Fin m, (b l - a l)) / (N : ℝ) ^ m := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

private lemma integral_tupleBoxFn_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hmeas : ∀ n, Measurable (X n))
    (hmap : ∀ n, P.map (X n) = unitMeasure) {m N : ℕ} (a b : Fin m → ℝ)
    (hab : ∀ l, a l ≤ b l) (hN_pos : 0 < (N : ℝ))
    (ha : ∀ l, -(N : ℝ) / 2 < a l) (hb : ∀ l, b l < (N : ℝ) / 2)
    {i : Fin (m + 1) → ℕ} (hi : Function.Injective i) :
    ∫ ω, tupleBoxFn a b N (fun r ↦ X (i r) ω) ∂P =
      (∏ l : Fin m, (b l - a l)) / (N : ℝ) ^ m := by
  have hmeas_vec : Measurable (fun ω r ↦ X (i r) ω) := Measurable.of_eval fun r ↦ hmeas (i r)
  rw [← integral_map hmeas_vec.aemeasurable (measurable_tupleBoxFn a b N).aestronglyMeasurable,
    map_injective_tuple_eq_pi hindep hmeas hmap hi, integral_pi_tupleBoxFn a b hab hN_pos ha hb]

private lemma integral_mul_tupleBoxFn_of_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hmeas : ∀ n, Measurable (X n)) (hmap : ∀ n, P.map (X n) = unitMeasure)
    {m N : ℕ} (a b : Fin m → ℝ) {i j : Fin (m + 1) → ℕ}
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hdisj : Disjoint (Finset.univ.image i) (Finset.univ.image j)) :
    ∫ ω, tupleBoxFn a b N (fun r ↦ X (i r) ω) * tupleBoxFn a b N (fun r ↦ X (j r) ω) ∂P =
      (∫ ω, tupleBoxFn a b N (fun r ↦ X (i r) ω) ∂P) *
        (∫ ω, tupleBoxFn a b N (fun r ↦ X (j r) ω) ∂P) := by
  have : IsProbabilityMeasure unitMeasure := isProbabilityMeasure_unitMeasure
  let u : Fin (m + 1) ⊕ Fin (m + 1) → ℕ := Sum.elim i j
  have hu : Function.Injective u := by
    rintro (r₁ | r₁) (r₂ | r₂) h
    · exact congrArg Sum.inl (hi h)
    · exfalso
      change i r₁ = j r₂ at h
      exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem i (Finset.mem_univ r₁))
        (by rw [h]; exact Finset.mem_image_of_mem j (Finset.mem_univ r₂))
    · exfalso
      change j r₁ = i r₂ at h
      exact Finset.disjoint_left.mp hdisj
        (by rw [h]; exact Finset.mem_image_of_mem i (Finset.mem_univ r₂))
        (Finset.mem_image_of_mem j (Finset.mem_univ r₁))
    · exact congrArg Sum.inr (hj h)
  have hmeas_u : Measurable (fun ω s ↦ X (u s) ω) :=
    Measurable.of_eval fun s ↦ hmeas (u s)
  have hmeas_i : Measurable (fun ω r ↦ X (i r) ω) :=
    Measurable.of_eval fun r ↦ hmeas (i r)
  have hmeas_j : Measurable (fun ω r ↦ X (j r) ω) :=
    Measurable.of_eval fun r ↦ hmeas (j r)
  let G : (Fin (m + 1) ⊕ Fin (m + 1) → ℝ) → ℝ := fun z ↦
    tupleBoxFn a b N (fun r ↦ z (Sum.inl r)) * tupleBoxFn a b N (fun r ↦ z (Sum.inr r))
  have hG : Measurable G :=
    ((measurable_tupleBoxFn a b N).comp
      (Measurable.of_eval fun r ↦ measurable_pi_apply (Sum.inl r))).mul
    ((measurable_tupleBoxFn a b N).comp
      (Measurable.of_eval fun r ↦ measurable_pi_apply (Sum.inr r)))
  have h1 : ∫ z₁, tupleBoxFn a b N z₁ ∂Measure.pi (fun _ ↦ unitMeasure) =
      ∫ ω, tupleBoxFn a b N (fun r ↦ X (i r) ω) ∂P := by
    rw [← map_injective_tuple_eq_pi hindep hmeas hmap hi,
      integral_map hmeas_i.aemeasurable (measurable_tupleBoxFn a b N).aestronglyMeasurable]
  have h2 : ∫ z₂, tupleBoxFn a b N z₂ ∂Measure.pi (fun _ ↦ unitMeasure) =
      ∫ ω, tupleBoxFn a b N (fun r ↦ X (j r) ω) ∂P := by
    rw [← map_injective_tuple_eq_pi hindep hmeas hmap hj,
      integral_map hmeas_j.aemeasurable (measurable_tupleBoxFn a b N).aestronglyMeasurable]
  calc ∫ ω, tupleBoxFn a b N (fun r ↦ X (i r) ω) *
          tupleBoxFn a b N (fun r ↦ X (j r) ω) ∂P
      = ∫ z, G z ∂P.map (fun ω s ↦ X (u s) ω) :=
        (integral_map hmeas_u.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ z, G z ∂Measure.pi (fun _ : Fin (m + 1) ⊕ Fin (m + 1) ↦ unitMeasure) := by
        rw [map_injective_tuple_eq_pi hindep hmeas hmap hu]
    _ = ∫ p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
          tupleBoxFn a b N p.1 * tupleBoxFn a b N p.2
        ∂(Measure.pi (fun _ : Fin (m + 1) ↦ unitMeasure)).prod
          (Measure.pi (fun _ : Fin (m + 1) ↦ unitMeasure)) := by
        rw [← (measurePreserving_sumPiEquivProdPi
          (fun _ : Fin (m + 1) ⊕ Fin (m + 1) ↦ unitMeasure)).integral_comp']
        rfl
    _ = (∫ z₁, tupleBoxFn a b N z₁ ∂Measure.pi (fun _ ↦ unitMeasure)) *
          (∫ z₂, tupleBoxFn a b N z₂ ∂Measure.pi (fun _ ↦ unitMeasure)) :=
        integral_prod_mul (tupleBoxFn a b N) (tupleBoxFn a b N)
    _ = (∫ ω, tupleBoxFn a b N (fun r ↦ X (i r) ω) ∂P) *
          (∫ ω, tupleBoxFn a b N (fun r ↦ X (j r) ω) ∂P) :=
        congrArg₂ (· * ·) h1 h2

private lemma distInt_le_of_tupleBoxFn_ne_zero {m N : ℕ} {a b : Fin m → ℝ} {R : ℝ}
    (hN_pos : 0 < (N : ℝ)) (hR : ∀ l, |a l| ≤ R ∧ |b l| ≤ R) (hR0 : 0 ≤ R)
    {z : Fin (m + 1) → ℝ} (hz : tupleBoxFn a b N z ≠ 0) (r : Fin (m + 1)) :
    Real.distInt (z r - z (Fin.last m)) ≤ R / (N : ℝ) := by
  have hmem : (fun l ↦ (N : ℝ) * signedDistInt (z (Fin.castSucc l) - z (Fin.last m))) ∈
      boxSet a b := by
    by_contra hnot
    exact hz (Set.indicator_of_notMem hnot _)
  induction r using Fin.lastCases with
  | last =>
    rw [sub_self, distInt_zero_eq]
    exact div_nonneg hR0 hN_pos.le
  | cast l =>
    have hl := hmem l (Set.mem_univ l)
    have habs : |(N : ℝ) * signedDistInt (z (Fin.castSucc l) - z (Fin.last m))| ≤ R := by
      rw [abs_le]
      exact ⟨by linarith [(abs_le.mp (hR l).1).1, hl.1],
        by linarith [(abs_le.mp (hR l).2).2, hl.2]⟩
    rw [abs_mul, abs_of_pos hN_pos, abs_signedDistInt, mul_comm] at habs
    exact (le_div_iff₀ hN_pos).mpr habs

private lemma integral_mul_tupleBoxFn_le_of_inter_nonempty {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hmeas : ∀ n, Measurable (X n)) (hmap : ∀ n, P.map (X n) = unitMeasure)
    {m N : ℕ} (hN_pos : 0 < (N : ℝ)) (a b : Fin m → ℝ) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ l, |a l| ≤ R ∧ |b l| ≤ R) {i j : Fin (m + 1) → ℕ}
    (hne : ((Finset.univ.image i) ∩ (Finset.univ.image j)).Nonempty) :
    ∫ ω, tupleBoxFn a b N (fun r ↦ X (i r) ω) * tupleBoxFn a b N (fun r ↦ X (j r) ω) ∂P ≤
      (4 * R / (N : ℝ)) ^ ((Finset.univ.image i ∪ Finset.univ.image j).card - 1) := by
  have : IsProbabilityMeasure unitMeasure := isProbabilityMeasure_unitMeasure
  let c : ℕ := ((Finset.univ.image i) ∩ (Finset.univ.image j)).min' hne
  have hc_mem : c ∈ (Finset.univ.image i) ∩ (Finset.univ.image j) := Finset.min'_mem _ hne
  rw [Finset.mem_inter] at hc_mem
  let U : Finset ℕ := Finset.univ.image i ∪ Finset.univ.image j
  have hcU : c ∈ U := Finset.mem_union_left _ hc_mem.1
  let T : Finset ℕ := U.erase c
  have hT_card : T.card = U.card - 1 := Finset.card_erase_of_mem hcU
  rw [← hT_card]
  have hpt : ∀ ω : Ω,
      tupleBoxFn a b N (fun r ↦ X (i r) ω) * tupleBoxFn a b N (fun r ↦ X (j r) ω) ≤
        ∏ t : T, {w : ℝ | Real.distInt (w - X c ω) ≤ 2 * R / (N : ℝ)}.indicator
          (1 : ℝ → ℝ) (X t.val ω) := by
    intro ω
    by_cases h0 : tupleBoxFn a b N (fun r ↦ X (i r) ω) *
        tupleBoxFn a b N (fun r ↦ X (j r) ω) = 0
    · rw [h0]
      exact Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · have hi0 : tupleBoxFn a b N (fun r ↦ X (i r) ω) ≠ 0 := left_ne_zero_of_mul h0
      have hj0 : tupleBoxFn a b N (fun r ↦ X (j r) ω) ≠ 0 := right_ne_zero_of_mul h0
      obtain ⟨r_i, _, hri_eq⟩ := Finset.mem_image.mp hc_mem.1
      obtain ⟨r_j, _, hrj_eq⟩ := Finset.mem_image.mp hc_mem.2
      have hci : Real.distInt (X c ω - X (i (Fin.last m)) ω) ≤ R / (N : ℝ) :=
        hri_eq ▸ distInt_le_of_tupleBoxFn_ne_zero hN_pos hR hR0 hi0 r_i
      have hcj : Real.distInt (X c ω - X (j (Fin.last m)) ω) ≤ R / (N : ℝ) :=
        hrj_eq ▸ distInt_le_of_tupleBoxFn_ne_zero hN_pos hR hR0 hj0 r_j
      have hprod_one : (∏ t : T, {w : ℝ | Real.distInt (w - X c ω) ≤
          2 * R / (N : ℝ)}.indicator (1 : ℝ → ℝ) (X t.val ω)) = 1 := by
        refine Finset.prod_eq_one fun t _ ↦ Set.indicator_of_mem ?_ _
        change Real.distInt (X t.val ω - X c ω) ≤ 2 * R / (N : ℝ)
        have htU : t.val ∈ U := Finset.mem_of_mem_erase t.prop
        rcases Finset.mem_union.mp htU with hti | htj
        · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hti
          have htr := hr ▸ distInt_le_of_tupleBoxFn_ne_zero hN_pos hR hR0 hi0 r
          have h1 := distInt_sub_le (X t.val ω) (X (i (Fin.last m)) ω) (X c ω)
          have h2 : Real.distInt (X (i (Fin.last m)) ω - X c ω) =
              Real.distInt (X c ω - X (i (Fin.last m)) ω) := by
            simpa using distInt_neg_eq (X c ω - X (i (Fin.last m)) ω)
          linarith [show R / (N : ℝ) + R / (N : ℝ) = 2 * R / (N : ℝ) by ring]
        · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp htj
          have htr := hr ▸ distInt_le_of_tupleBoxFn_ne_zero hN_pos hR hR0 hj0 r
          have h1 := distInt_sub_le (X t.val ω) (X (j (Fin.last m)) ω) (X c ω)
          have h2 : Real.distInt (X (j (Fin.last m)) ω - X c ω) =
              Real.distInt (X c ω - X (j (Fin.last m)) ω) := by
            simpa using distInt_neg_eq (X c ω - X (j (Fin.last m)) ω)
          linarith [show R / (N : ℝ) + R / (N : ℝ) = 2 * R / (N : ℝ) by ring]
      rw [hprod_one]
      exact tupleBoxFn_mul_le_one a b N _ _
  let u : Unit ⊕ T → ℕ := Sum.elim (fun _ ↦ c) Subtype.val
  have hu : Function.Injective u := by
    rintro (_ | t₁) (_ | t₂) h
    · rfl
    · exfalso; exact (Finset.ne_of_mem_erase t₂.prop) h.symm
    · exfalso; exact (Finset.ne_of_mem_erase t₁.prop) h
    · exact congrArg Sum.inr (Subtype.ext h)
  have hmeas_lhs : Measurable (fun ω ↦ tupleBoxFn a b N (fun r ↦ X (i r) ω) *
      tupleBoxFn a b N (fun r ↦ X (j r) ω)) :=
    ((measurable_tupleBoxFn a b N).comp (Measurable.of_eval fun r ↦ hmeas (i r))).mul
    ((measurable_tupleBoxFn a b N).comp (Measurable.of_eval fun r ↦ hmeas (j r)))
  let H : (Unit ⊕ T → ℝ) → ℝ := fun z ↦
    ∏ t : T, {w : ℝ | Real.distInt (w - z (Sum.inl ())) ≤ 2 * R / (N : ℝ)}.indicator
      (1 : ℝ → ℝ) (z (Sum.inr t))
  have hH_meas : Measurable H := by
    refine Finset.measurable_prod Finset.univ fun t _ ↦ ?_
    have heq : (fun z : Unit ⊕ T → ℝ ↦
        {w : ℝ | Real.distInt (w - z (Sum.inl ())) ≤ 2 * R / (N : ℝ)}.indicator
          (1 : ℝ → ℝ) (z (Sum.inr t))) =
      {z : Unit ⊕ T → ℝ |
        Real.distInt (z (Sum.inr t) - z (Sum.inl ())) ≤ 2 * R / (N : ℝ)}.indicator 1 := by
      ext z; simp [Set.indicator_apply]
    rw [heq]
    refine measurable_const.indicator (measurableSet_le ?_ measurable_const)
    exact Real.continuous_distInt.measurable.comp
      ((measurable_pi_apply (Sum.inr t)).sub (measurable_pi_apply (Sum.inl ())))
  have hH_bounds : ∀ z : Unit ⊕ T → ℝ, 0 ≤ H z ∧ H z ≤ 1 := fun z ↦ by
    refine ⟨Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _, ?_⟩
    refine (Finset.prod_le_prod₀ (g := fun _ : T ↦ (1 : ℝ))
      (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) fun t _ ↦ ?_).trans_eq (by simp)
    by_cases hm : z (Sum.inr t) ∈
        {w : ℝ | Real.distInt (w - z (Sum.inl ())) ≤ 2 * R / (N : ℝ)}
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]; exact zero_le_one
  have hmeas_u : Measurable (fun ω s ↦ X (u s) ω) := Measurable.of_eval fun s ↦ hmeas (u s)
  have hint_lhs : Integrable (fun ω ↦ tupleBoxFn a b N (fun r ↦ X (i r) ω) *
      tupleBoxFn a b N (fun r ↦ X (j r) ω)) P := by
    refine Integrable.of_bound hmeas_lhs.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tupleBoxFn_nonneg a b N _)
      (tupleBoxFn_nonneg a b N _))]
    exact tupleBoxFn_mul_le_one a b N _ _
  have hint_rhs : Integrable (fun ω ↦ H (fun s ↦ X (u s) ω)) P := by
    refine Integrable.of_bound (hH_meas.comp hmeas_u).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hH_bounds (fun s ↦ X (u s) ω)).1]
    exact (hH_bounds (fun s ↦ X (u s) ω)).2
  calc ∫ ω, tupleBoxFn a b N (fun r ↦ X (i r) ω) *
          tupleBoxFn a b N (fun r ↦ X (j r) ω) ∂P
      ≤ ∫ ω, H (fun s ↦ X (u s) ω) ∂P := integral_mono hint_lhs hint_rhs hpt
    _ = ∫ z, H z ∂P.map (fun ω s ↦ X (u s) ω) :=
        (integral_map hmeas_u.aemeasurable hH_meas.aestronglyMeasurable).symm
    _ = ∫ z, H z ∂Measure.pi (fun _ : Unit ⊕ T ↦ unitMeasure) := by
        rw [map_injective_tuple_eq_pi hindep hmeas hmap hu]
    _ = ∫ p : (Unit → ℝ) × (T → ℝ),
          (∏ t : T, {w : ℝ | Real.distInt (w - p.1 ()) ≤ 2 * R / (N : ℝ)}.indicator
            (1 : ℝ → ℝ) (p.2 t))
        ∂(Measure.pi (fun _ : Unit ↦ unitMeasure)).prod
          (Measure.pi (fun _ : T ↦ unitMeasure)) := by
        rw [← (measurePreserving_sumPiEquivProdPi
          (fun _ : Unit ⊕ T ↦ unitMeasure)).integral_comp']
        rfl
    _ ≤ (4 * R / (N : ℝ)) ^ T.card := by
        have hint_p : Integrable
            (fun p : (Unit → ℝ) × (T → ℝ) ↦
              ∏ t : T, {w : ℝ | Real.distInt (w - p.1 ()) ≤ 2 * R / (N : ℝ)}.indicator
                (1 : ℝ → ℝ) (p.2 t))
            ((Measure.pi (fun _ : Unit ↦ unitMeasure)).prod
              (Measure.pi (fun _ : T ↦ unitMeasure))) := by
          have hmp := measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ T ↦ unitMeasure)
          rw [← hmp.map_eq]
          refine (integrable_map_measure ?_ hmp.measurable.aemeasurable).mpr ?_
          · exact (hH_meas.comp hmp.symm.measurable).aestronglyMeasurable
          · refine Integrable.of_bound hH_meas.aestronglyMeasurable 1
              (Eventually.of_forall fun z ↦ ?_)
            change ‖H z‖ ≤ 1
            rw [Real.norm_eq_abs, abs_of_nonneg (hH_bounds z).1]
            exact (hH_bounds z).2
        rw [integral_prod _ hint_p]
        have hinner_le : ∀ z₀ : Unit → ℝ,
            ∫ w : T → ℝ, (∏ t : T,
                {x : ℝ | Real.distInt (x - z₀ ()) ≤ 2 * R / (N : ℝ)}.indicator
                  (1 : ℝ → ℝ) (w t))
              ∂Measure.pi (fun _ : T ↦ unitMeasure) ≤ (4 * R / (N : ℝ)) ^ T.card := fun z₀ ↦ by
          rw [integral_fintype_prod_eq_prod]
          calc ∏ _t : T, ∫ x,
                  {x : ℝ | Real.distInt (x - z₀ ()) ≤ 2 * R / (N : ℝ)}.indicator
                    (1 : ℝ → ℝ) x ∂unitMeasure
              ≤ ∏ _t : T, (4 * R / (N : ℝ)) :=
                Finset.prod_le_prod₀
                  (fun _ _ ↦ integral_nonneg fun _ ↦
                    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
                  fun _ _ ↦ (integral_unitMeasure_indicator_distInt_le (by positivity)
                    (z₀ ())).trans_eq (by ring)
            _ = (4 * R / (N : ℝ)) ^ T.card := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        calc ∫ z₀ : Unit → ℝ,
                (∫ w : T → ℝ, (∏ t : T,
                  {x : ℝ | Real.distInt (x - z₀ ()) ≤ 2 * R / (N : ℝ)}.indicator
                    (1 : ℝ → ℝ) (w t)) ∂Measure.pi (fun _ : T ↦ unitMeasure))
              ∂Measure.pi (fun _ : Unit ↦ unitMeasure)
            ≤ ∫ _z₀ : Unit → ℝ, (4 * R / (N : ℝ)) ^ T.card
              ∂Measure.pi (fun _ : Unit ↦ unitMeasure) :=
              integral_mono (hint_p.integral_prod_left) (integrable_const _) hinner_le
          _ = (4 * R / (N : ℝ)) ^ T.card := by rw [integral_const, probReal_univ, one_smul]

/-! ### 3. Counting Overlapping Tuple Pairs and Variance Decay -/

private lemma choose_le_pow (N u : ℕ) : Nat.choose N u ≤ N ^ u := by
  calc Nat.choose N u
      ≤ Nat.choose N u * u.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos u)
    _ = N.descFactorial u :=
        (Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose N u).symm
    _ ≤ N ^ u := Nat.descFactorial_le_pow N u

private lemma card_overlapping_pairs_le (m N d : ℕ) :
    ((distinctTupleFinset (m + 1) N ×ˢ distinctTupleFinset (m + 1) N).filter
      fun p ↦ (Finset.univ.image p.1 ∪ Finset.univ.image p.2).card = d + 1).card ≤
      N ^ (d + 1) * (d + 1) ^ (2 * (m + 1)) := by
  classical
  let F := (distinctTupleFinset (m + 1) N ×ˢ distinctTupleFinset (m + 1) N).filter
    fun p ↦ (Finset.univ.image p.1 ∪ Finset.univ.image p.2).card = d + 1
  let P := (Finset.Icc 1 N).powersetCard (d + 1)
  let fiber : Finset ℕ → Finset ((Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ)) :=
    fun U ↦ Fintype.piFinset (fun _ : Fin (m + 1) ↦ U) ×ˢ
      Fintype.piFinset (fun _ : Fin (m + 1) ↦ U)
  have hsub : F ⊆ P.biUnion fiber := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product, mem_distinctTupleFinset,
      mem_distinctTupleFinset] at hp
    let U := Finset.univ.image p.1 ∪ Finset.univ.image p.2
    refine Finset.mem_biUnion.mpr ⟨U, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨fun n hn ↦ ?_, hp.2⟩
      rcases Finset.mem_union.mp hn with h1 | h2
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.mem_Icc.mpr (hp.1.1.1 r)
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.mem_Icc.mpr (hp.1.2.1 r)
    · rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      exact ⟨fun r ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)),
        fun r ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩
  calc F.card
      ≤ (P.biUnion fiber).card := Finset.card_le_card hsub
    _ ≤ ∑ U ∈ P, (fiber U).card := Finset.card_biUnion_le
    _ = ∑ U ∈ P, (d + 1) ^ (2 * (m + 1)) := by
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        have hcardU : U.card = d + 1 := (Finset.mem_powersetCard.mp hU).2
        simp [fiber, Finset.card_product, Fintype.card_piFinset, hcardU, ← pow_add, two_mul]
    _ = P.card * (d + 1) ^ (2 * (m + 1)) := by simp
    _ = Nat.choose N (d + 1) * (d + 1) ^ (2 * (m + 1)) := by
        rw [Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ N ^ (d + 1) * (d + 1) ^ (2 * (m + 1)) :=
        Nat.mul_le_mul_right _ (choose_le_pow N (d + 1))

private lemma variance_corrAvg_box_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ n, Measurable (X n))
    (hmap : ∀ n, P.map (X n) = unitMeasure) {m : ℕ} (a b : Fin m → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∫ ω, (corrAvg (fun n ↦ X n ω) (m + 1) 1
          ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N -
        ∫ ω', corrAvg (fun n ↦ X n ω') (m + 1) 1
          ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N ∂P) ^ 2 ∂P ≤
        C / (N : ℝ) := by
  classical
  let R : ℝ := 1 + ∑ l : Fin m, (|a l| + |b l|)
  have hR0 : 0 ≤ R := add_nonneg zero_le_one
    (Finset.sum_nonneg fun l _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hR : ∀ l : Fin m, |a l| ≤ R ∧ |b l| ≤ R := fun l ↦ by
    have hle : |a l| + |b l| ≤ ∑ j : Fin m, (|a j| + |b j|) :=
      Finset.single_le_sum (f := fun j : Fin m ↦ |a j| + |b j|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ l)
    exact ⟨by linarith [abs_nonneg (b l)], by linarith [abs_nonneg (a l)]⟩
  let C : ℝ := ∑ d ∈ Finset.Icc m (2 * m),
    (((d + 1 : ℕ) : ℝ) ^ (2 * (m + 1))) * (4 * R) ^ d
  refine ⟨C, Finset.sum_nonneg fun d _ ↦ by positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let D := distinctTupleFinset (m + 1) N
  let Y : (Fin (m + 1) → ℕ) → Ω → ℝ := fun i ω ↦ tupleBoxFn a b N (fun r ↦ X (i r) ω)
  have hY_int : ∀ i : Fin (m + 1) → ℕ, Integrable (Y i) P :=
    fun i ↦ integrable_comp_tupleBoxFn P a b N (Measurable.of_eval fun r ↦ hmeas (i r))
  let μY : (Fin (m + 1) → ℕ) → ℝ := fun i ↦ ∫ ω, Y i ω ∂P
  have hZ_eq : ∀ ω : Ω,
      corrAvg (fun n ↦ X n ω) (m + 1) 1
        ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N =
      (∑ i ∈ D, Y i ω) / (N : ℝ) :=
    fun ω ↦ corrAvg_eq_sum_tupleBoxFn (fun n ↦ X n ω) m a b N
  have hEZ_eq : (∫ ω', corrAvg (fun n ↦ X n ω') (m + 1) 1
        ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N ∂P) =
      (∑ i ∈ D, μY i) / (N : ℝ) := by
    simp_rw [hZ_eq, div_eq_mul_inv]
    rw [integral_mul_const, integral_finsetSum D fun i _ ↦ hY_int i]
  have hdiff_sq : ∀ ω : Ω,
      (corrAvg (fun n ↦ X n ω) (m + 1) 1
          ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N -
        ∫ ω', corrAvg (fun n ↦ X n ω') (m + 1) 1
          ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N ∂P) ^ 2 =
      (∑ p ∈ D ×ˢ D, (Y p.1 ω - μY p.1) * (Y p.2 ω - μY p.2)) / (N : ℝ) ^ 2 := by
    intro ω
    rw [hZ_eq ω, hEZ_eq, ← sub_div, div_pow, ← Finset.sum_sub_distrib, sq,
      Finset.sum_mul_sum, ← Finset.sum_product']
  simp_rw [hdiff_sq, div_eq_mul_inv]
  have hpair_int : ∀ p : (Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ),
      Integrable (fun ω ↦ (Y p.1 ω - μY p.1) * (Y p.2 ω - μY p.2)) P := by
    intro p
    have hmeas1 : Measurable (fun ω ↦ Y p.1 ω - μY p.1) :=
      ((measurable_tupleBoxFn a b N).comp
        (Measurable.of_eval fun r ↦ hmeas (p.1 r))).sub measurable_const
    have hmeas2 : Measurable (fun ω ↦ Y p.2 ω - μY p.2) :=
      ((measurable_tupleBoxFn a b N).comp
        (Measurable.of_eval fun r ↦ hmeas (p.2 r))).sub measurable_const
    refine Integrable.of_bound (hmeas1.mul hmeas2).aestronglyMeasurable 4
      (Eventually.of_forall fun ω ↦ ?_)
    have hμ0 : ∀ i, 0 ≤ μY i ∧ μY i ≤ 1 := fun i ↦
      ⟨integral_nonneg fun _ ↦ tupleBoxFn_nonneg a b N _,
       (integral_mono (hY_int i) (integrable_const 1)
         fun _ ↦ tupleBoxFn_le_one a b N _).trans_eq (by simp)⟩
    have hb1 : |Y p.1 ω - μY p.1| ≤ 2 := by
      linarith [abs_sub (Y p.1 ω) (μY p.1),
        abs_of_nonneg (tupleBoxFn_nonneg a b N (fun r ↦ X (p.1 r) ω)),
        tupleBoxFn_le_one a b N (fun r ↦ X (p.1 r) ω),
        abs_of_nonneg (hμ0 p.1).1, (hμ0 p.1).2]
    have hb2 : |Y p.2 ω - μY p.2| ≤ 2 := by
      linarith [abs_sub (Y p.2 ω) (μY p.2),
        abs_of_nonneg (tupleBoxFn_nonneg a b N (fun r ↦ X (p.2 r) ω)),
        tupleBoxFn_le_one a b N (fun r ↦ X (p.2 r) ω),
        abs_of_nonneg (hμ0 p.2).1, (hμ0 p.2).2]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (Y p.1 ω - μY p.1)]
  rw [integral_mul_const, integral_finsetSum (D ×ˢ D) fun p _ ↦ hpair_int p]
  have hcov_eq : ∀ p ∈ D ×ˢ D,
      ∫ ω, (Y p.1 ω - μY p.1) * (Y p.2 ω - μY p.2) ∂P =
        (∫ ω, Y p.1 ω * Y p.2 ω ∂P) - μY p.1 * μY p.2 := by
    intro p _
    have hYmul_int : Integrable (fun ω ↦ Y p.1 ω * Y p.2 ω) P := by
      refine Integrable.of_bound
        (((measurable_tupleBoxFn a b N).comp
            (Measurable.of_eval fun r ↦ hmeas (p.1 r))).mul
          ((measurable_tupleBoxFn a b N).comp
            (Measurable.of_eval fun r ↦ hmeas (p.2 r)))).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tupleBoxFn_nonneg a b N _)
        (tupleBoxFn_nonneg a b N _))]
      exact tupleBoxFn_mul_le_one a b N _ _
    have hexp : (fun ω ↦ (Y p.1 ω - μY p.1) * (Y p.2 ω - μY p.2)) =
        fun ω ↦ (Y p.1 ω * Y p.2 ω - μY p.1 * Y p.2 ω) -
          (Y p.1 ω * μY p.2 - μY p.1 * μY p.2) := by ext ω; ring
    have hi1 : Integrable (fun ω ↦ Y p.1 ω * Y p.2 ω - μY p.1 * Y p.2 ω) P :=
      hYmul_int.sub ((hY_int p.2).const_mul (μY p.1))
    have hi2 : Integrable (fun ω ↦ Y p.1 ω * μY p.2 - μY p.1 * μY p.2) P :=
      ((hY_int p.1).mul_const (μY p.2)).sub (integrable_const (μY p.1 * μY p.2))
    rw [hexp, integral_sub hi1 hi2,
      integral_sub hYmul_int ((hY_int p.2).const_mul (μY p.1)),
      integral_sub ((hY_int p.1).mul_const (μY p.2)) (integrable_const (μY p.1 * μY p.2)),
      integral_const_mul, integral_mul_const, integral_const,
      probReal_univ, one_smul]
    change (∫ ω, Y p.1 ω * Y p.2 ω ∂P) - μY p.1 * μY p.2 -
      (μY p.1 * μY p.2 - μY p.1 * μY p.2) = _
    ring
  rw [Finset.sum_congr rfl hcov_eq]
  let overlap := (D ×ˢ D).filter fun p ↦
    ¬ Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)
  have hsum_split : ∑ p ∈ D ×ˢ D, ((∫ ω, Y p.1 ω * Y p.2 ω ∂P) - μY p.1 * μY p.2) =
      ∑ p ∈ overlap, ((∫ ω, Y p.1 ω * Y p.2 ω ∂P) - μY p.1 * μY p.2) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_).symm
    rw [Finset.mem_filter, not_and, Classical.not_not] at hnot
    have hdisj := hnot hp
    rw [Finset.mem_product, mem_distinctTupleFinset, mem_distinctTupleFinset] at hp
    rw [integral_mul_tupleBoxFn_of_disjoint hindep hmeas hmap a b hp.1.2 hp.2.2 hdisj, sub_self]
  rw [hsum_split]
  have hoverlap_le : ∑ p ∈ overlap, ((∫ ω, Y p.1 ω * Y p.2 ω ∂P) - μY p.1 * μY p.2) ≤
      C * (N : ℝ) := by
    have hterm_le : ∀ p ∈ overlap,
        (∫ ω, Y p.1 ω * Y p.2 ω ∂P) - μY p.1 * μY p.2 ≤
          (4 * R / (N : ℝ)) ^ ((Finset.univ.image p.1 ∪ Finset.univ.image p.2).card - 1) := by
      intro p hp
      rw [Finset.mem_filter, Finset.not_disjoint_iff_nonempty_inter] at hp
      have hμ_nn : 0 ≤ μY p.1 * μY p.2 :=
        mul_nonneg (integral_nonneg fun _ ↦ tupleBoxFn_nonneg a b N _)
          (integral_nonneg fun _ ↦ tupleBoxFn_nonneg a b N _)
      exact (sub_le_self _ hμ_nn).trans
        (integral_mul_tupleBoxFn_le_of_inter_nonempty hindep hmeas hmap hN_pos a b hR0 hR hp.2)
    have hpart : ∀ p ∈ overlap,
        (Finset.univ.image p.1 ∪ Finset.univ.image p.2).card - 1 ∈ Finset.Icc m (2 * m) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product, mem_distinctTupleFinset,
        mem_distinctTupleFinset, Finset.not_disjoint_iff_nonempty_inter] at hp
      have hcard1 : (Finset.univ.image p.1).card = m + 1 := by
        rw [Finset.card_image_of_injective _ hp.1.1.2, Finset.card_univ, Fintype.card_fin]
      have hcard2 : (Finset.univ.image p.2).card = m + 1 := by
        rw [Finset.card_image_of_injective _ hp.1.2.2, Finset.card_univ, Fintype.card_fin]
      have hlo : m + 1 ≤ (Finset.univ.image p.1 ∪ Finset.univ.image p.2).card :=
        hcard1.symm.trans_le (Finset.card_le_card Finset.subset_union_left)
      have hinter_pos : 1 ≤ (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card :=
        Finset.card_pos.mpr hp.2
      have hhi := Finset.card_union_add_card_inter (Finset.univ.image p.1)
        (Finset.univ.image p.2)
      rw [Finset.mem_Icc]
      omega
    calc ∑ p ∈ overlap, ((∫ ω, Y p.1 ω * Y p.2 ω ∂P) - μY p.1 * μY p.2)
        ≤ ∑ p ∈ overlap,
            (4 * R / (N : ℝ)) ^
              ((Finset.univ.image p.1 ∪ Finset.univ.image p.2).card - 1) :=
          Finset.sum_le_sum hterm_le
      _ = ∑ d ∈ Finset.Icc m (2 * m),
            ∑ p ∈ overlap with
              (Finset.univ.image p.1 ∪ Finset.univ.image p.2).card - 1 = d,
              (4 * R / (N : ℝ)) ^ d := by
          rw [← Finset.sum_fiberwise_of_maps_to hpart]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
      _ ≤ ∑ d ∈ Finset.Icc m (2 * m),
            (((N ^ (d + 1) * (d + 1) ^ (2 * (m + 1)) : ℕ) : ℝ) *
              (4 * R / (N : ℝ)) ^ d) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
          refine (Finset.card_le_card fun p hp ↦ ?_).trans (card_overlapping_pairs_le m N d)
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
            mem_distinctTupleFinset] at hp
          have hlo : m + 1 ≤ (Finset.univ.image p.1 ∪ Finset.univ.image p.2).card := by
            have hc1 : (Finset.univ.image p.1).card = m + 1 := by
              rw [Finset.card_image_of_injective _ hp.1.1.1.2, Finset.card_univ,
                Fintype.card_fin]
            exact hc1.symm.trans_le (Finset.card_le_card Finset.subset_union_left)
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨mem_distinctTupleFinset.mpr hp.1.1.1, hp.1.1.2⟩, ?_⟩
          omega
      _ = C * (N : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
          have hpow : (N : ℝ) ^ (d + 1) = (N : ℝ) ^ d * (N : ℝ) := pow_succ (N : ℝ) d
          have hNpow_ne : (N : ℝ) ^ d ≠ 0 := pow_ne_zero d hN_pos.ne'
          have hcancel : (N : ℝ) ^ d * ((4 * R) ^ d / (N : ℝ) ^ d) = (4 * R) ^ d :=
            mul_div_cancel₀ _ hNpow_ne
          calc ((N : ℝ) ^ (d + 1) * ((d + 1 : ℕ) : ℝ) ^ (2 * (m + 1))) *
                  ((4 * R) ^ d / (N : ℝ) ^ d)
              = (((d + 1 : ℕ) : ℝ) ^ (2 * (m + 1)) *
                  ((N : ℝ) ^ d * ((4 * R) ^ d / (N : ℝ) ^ d))) * (N : ℝ) := by
                rw [hpow]; ring
            _ = (((d + 1 : ℕ) : ℝ) ^ (2 * (m + 1)) * (4 * R) ^ d) * (N : ℝ) := by
                rw [hcancel]
  calc (∑ p ∈ overlap, ((∫ ω, Y p.1 ω * Y p.2 ω ∂P) - μY p.1 * μY p.2)) * ((N : ℝ) ^ 2)⁻¹
      ≤ (C * (N : ℝ)) * ((N : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hoverlap_le (by positivity)
    _ = C / (N : ℝ) := by
        rw [sq, mul_inv, div_eq_mul_inv,
          show (C * (N : ℝ)) * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) =
            C * ((N : ℝ) * (N : ℝ)⁻¹) * (N : ℝ)⁻¹ by ring,
          mul_inv_cancel₀ hN_pos.ne', mul_one]

/-! ### 4. Mean Convergence and Almost-Sure Convergence Along Squares -/

private lemma tendsto_descFactorial_div_pow (r : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ (N.descFactorial r : ℝ) / (N : ℝ) ^ r)
      Filter.atTop (nhds 1) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hlim1 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) - (r : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hprod := hlim1.mul ih
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (r + 1)] with N hN
    have hN_pos : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : r ≤ N), pow_succ']
    field_simp [hN_pos]

private lemma tendsto_expectation_corrAvg_box {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ n, Measurable (X n))
    (hmap : ∀ n, P.map (X n) = unitMeasure) {m : ℕ} (a b : Fin m → ℝ)
    (hab : ∀ l, a l ≤ b l) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∫ ω, corrAvg (fun n ↦ X n ω) (m + 1) 1
        ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N ∂P)
      Filter.atTop (nhds (∏ l : Fin m, (b l - a l))) := by
  let R : ℝ := 1 + ∑ l : Fin m, (|a l| + |b l|)
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ ((N.descFactorial (m + 1) : ℝ) / (N : ℝ) ^ (m + 1)) *
        ∏ l : Fin m, (b l - a l))
      Filter.atTop (nhds (∏ l : Fin m, (b l - a l))) := by
    simpa using (tendsto_descFactorial_div_pow (m + 1)).mul_const (∏ l : Fin m, (b l - a l))
  refine hlim.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Filter.eventually_gt_atTop (2 * R))] with N hN
  have hR_ge : 1 ≤ R := le_add_of_nonneg_right
    (Finset.sum_nonneg fun l _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have ha : ∀ l : Fin m, -(N : ℝ) / 2 < a l := fun l ↦ by
    have hle : |a l| + |b l| ≤ ∑ j : Fin m, (|a j| + |b j|) :=
      Finset.single_le_sum (f := fun j : Fin m ↦ |a j| + |b j|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ l)
    linarith [(abs_le.mp (le_rfl : |a l| ≤ |a l|)).1, abs_nonneg (b l)]
  have hb : ∀ l : Fin m, b l < (N : ℝ) / 2 := fun l ↦ by
    have hle : |a l| + |b l| ≤ ∑ j : Fin m, (|a j| + |b j|) :=
      Finset.single_le_sum (f := fun j : Fin m ↦ |a j| + |b j|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ l)
    linarith [(abs_le.mp (le_rfl : |b l| ≤ |b l|)).2, abs_nonneg (a l)]
  simp_rw [corrAvg_eq_sum_tupleBoxFn _ m a b N, div_eq_mul_inv]
  rw [integral_mul_const,
    integral_finsetSum (distinctTupleFinset (m + 1) N) fun i _ ↦
      integrable_comp_tupleBoxFn P a b N (Measurable.of_eval fun r ↦ hmeas (i r))]
  have hterm : ∀ i ∈ distinctTupleFinset (m + 1) N,
      ∫ ω, tupleBoxFn a b N (fun r ↦ X (i r) ω) ∂P =
        (∏ l : Fin m, (b l - a l)) / (N : ℝ) ^ m :=
    fun i hi ↦ integral_tupleBoxFn_eq hindep hmeas hmap a b hab hN_pos ha hb
      (mem_distinctTupleFinset.mp hi).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_distinctTupleFinset, nsmul_eq_mul,
    pow_succ, div_eq_mul_inv, mul_inv]
  ring

private lemma summable_inv_add_one_sq :
    Summable (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  have htel : HasSum (fun M : ℕ ↦ 1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 2)) 1 := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun M ↦ ?_) 1).mpr ?_
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
    · have hsum : (fun K : ℕ ↦ ∑ M ∈ Finset.range K,
          (1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 2))) =
          fun K : ℕ ↦ (1 : ℝ) - 1 / ((K : ℝ) + 1) := by
        ext K
        have hstep := Finset.sum_range_sub' (fun M : ℕ ↦ 1 / ((M : ℝ) + 1)) K
        simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one] at hstep
        simpa [add_assoc, one_add_one_eq_two] using hstep
      rw [hsum]
      have h0 : Filter.Tendsto (fun K : ℕ ↦ 1 / ((K : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun M ↦ ?_)
    (htel.summable.mul_left 2)
  have h1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (M : ℝ) + 2 := by positivity
  rw [Nat.cast_add, Nat.cast_one, inv_eq_one_div,
    div_sub_div 1 1 h1.ne' h2.ne', mul_one, one_mul,
    show (M : ℝ) + 2 - ((M : ℝ) + 1) = 1 by ring, mul_div_assoc', mul_one,
    div_le_div_iff₀ (sq_pos_of_pos h1) (mul_pos h1 h2)]
  nlinarith

private lemma ae_tendsto_corrAvg_box_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ n, Measurable (X n))
    (hmap : ∀ n, P.map (X n) = unitMeasure) {m : ℕ} (a b : Fin m → ℝ)
    (hab : ∀ l, a l ≤ b l) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun M : ℕ ↦ corrAvg (fun n ↦ X n ω) (m + 1) 1
        ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) (M ^ 2))
      Filter.atTop (nhds (∏ l : Fin m, (b l - a l))) := by
  let Z : ℕ → Ω → ℝ := fun N ω ↦
    corrAvg (fun n ↦ X n ω) (m + 1) 1 ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N
  let EZ : ℕ → ℝ := fun N ↦ ∫ ω, Z N ω ∂P
  obtain ⟨C, _, hvar⟩ := variance_corrAvg_box_le hindep hmeas hmap a b
  have hEZ_tend : Filter.Tendsto (fun M : ℕ ↦ EZ (M ^ 2)) Filter.atTop
      (nhds (∏ l : Fin m, (b l - a l))) :=
    (tendsto_expectation_corrAvg_box hindep hmeas hmap a b hab).comp
      (Filter.tendsto_atTop_mono (fun M : ℕ ↦ Nat.le_self_pow two_ne_zero M) tendsto_id)
  have hae_eps : ∀ r : ℕ, ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in Filter.atTop,
      |Z (M ^ 2) ω - EZ (M ^ 2)| < 1 / ((r : ℝ) + 1) := by
    intro r
    let ε : ℝ := 1 / ((r : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let E : ℕ → Set Ω := fun M ↦ {ω : Ω | ε ≤ |Z (M ^ 2) ω - EZ (M ^ 2)|}
    have hsum_shift : Summable (fun M : ℕ ↦ P.real (E (M + 1))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun M ↦ ?_)
        (summable_inv_add_one_sq.mul_left (C / ε ^ 2))
      have hM1 : 1 ≤ (M + 1) ^ 2 := Nat.one_le_pow 2 (M + 1) (Nat.succ_pos M)
      have hZ_meas : Measurable (Z ((M + 1) ^ 2)) := by
        have heq : Z ((M + 1) ^ 2) = fun ω ↦
            (∑ i ∈ distinctTupleFinset (m + 1) ((M + 1) ^ 2),
              tupleBoxFn a b ((M + 1) ^ 2) (fun r ↦ X (i r) ω)) /
              (((M + 1) ^ 2 : ℕ) : ℝ) :=
          funext fun ω ↦ corrAvg_eq_sum_tupleBoxFn (fun n ↦ X n ω) m a b ((M + 1) ^ 2)
        rw [heq]
        refine (Finset.measurable_sum _ fun i _ ↦ ?_).div_const _
        exact (measurable_tupleBoxFn a b ((M + 1) ^ 2)).comp
          (Measurable.of_eval fun r ↦ hmeas (i r))
      have hsq_int : Integrable (fun ω ↦ (Z ((M + 1) ^ 2) ω - EZ ((M + 1) ^ 2)) ^ 2) P := by
        let B : ℝ := ((distinctTupleFinset (m + 1) ((M + 1) ^ 2)).card : ℝ) +
          |EZ ((M + 1) ^ 2)|
        refine Integrable.of_bound
          ((hZ_meas.sub measurable_const).pow_const 2).aestronglyMeasurable (B ^ 2)
          (Eventually.of_forall fun ω ↦ ?_)
        have hZ0 : 0 ≤ Z ((M + 1) ^ 2) ω := by
          dsimp only [Z]
          rw [corrAvg_eq_sum_tupleBoxFn]
          exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ tupleBoxFn_nonneg a b _ _)
            (Nat.cast_nonneg _)
        have hZle : Z ((M + 1) ^ 2) ω ≤
            ((distinctTupleFinset (m + 1) ((M + 1) ^ 2)).card : ℝ) := by
          dsimp only [Z]
          rw [corrAvg_eq_sum_tupleBoxFn]
          have h1 : (1 : ℝ) ≤ (((M + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hM1
          calc (∑ i ∈ distinctTupleFinset (m + 1) ((M + 1) ^ 2),
                  tupleBoxFn a b ((M + 1) ^ 2) (fun r ↦ X (i r) ω)) /
                (((M + 1) ^ 2 : ℕ) : ℝ)
              ≤ ∑ i ∈ distinctTupleFinset (m + 1) ((M + 1) ^ 2),
                  tupleBoxFn a b ((M + 1) ^ 2) (fun r ↦ X (i r) ω) :=
                div_le_self (Finset.sum_nonneg fun _ _ ↦ tupleBoxFn_nonneg a b _ _) h1
            _ ≤ ∑ _i ∈ distinctTupleFinset (m + 1) ((M + 1) ^ 2), (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ ↦ tupleBoxFn_le_one a b _ _
            _ = ((distinctTupleFinset (m + 1) ((M + 1) ^ 2)).card : ℝ) := by simp
        have habs_le : |Z ((M + 1) ^ 2) ω - EZ ((M + 1) ^ 2)| ≤ B := by
          calc |Z ((M + 1) ^ 2) ω - EZ ((M + 1) ^ 2)|
              ≤ |Z ((M + 1) ^ 2) ω| + |EZ ((M + 1) ^ 2)| := abs_sub _ _
            _ = Z ((M + 1) ^ 2) ω + |EZ ((M + 1) ^ 2)| := by rw [abs_of_nonneg hZ0]
            _ ≤ B := add_le_add hZle le_rfl
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      have hset_eq : E (M + 1) =
          {ω : Ω | ε ^ 2 ≤ (Z ((M + 1) ^ 2) ω - EZ ((M + 1) ^ 2)) ^ 2} := by
        ext ω
        change ε ≤ |Z ((M + 1) ^ 2) ω - EZ ((M + 1) ^ 2)| ↔
          ε ^ 2 ≤ (Z ((M + 1) ^ 2) ω - EZ ((M + 1) ^ 2)) ^ 2
        rw [← sq_abs (Z ((M + 1) ^ 2) ω - EZ ((M + 1) ^ 2))]
        exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2,
          fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) h⟩
      have hcheb := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω ↦ sq_nonneg _) hsq_int (ε ^ 2)
      rw [← hset_eq] at hcheb
      have hbd := hcheb.trans (hvar ((M + 1) ^ 2) hM1)
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      rw [← le_div_iff₀' hε2] at hbd
      refine hbd.trans_eq ?_
      rw [Nat.cast_pow]
      ring
    have hsum : Summable (fun M : ℕ ↦ P.real (E M)) :=
      (summable_nat_add_iff 1).mp hsum_shift
    have hbc : P (limsup E Filter.atTop) = 0 :=
      measure_limsup_eq_zero_of_summable_measureReal hsum
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hbc
    change ¬ ∀ᶠ M : ℕ in Filter.atTop, |Z (M ^ 2) ω - EZ (M ^ 2)| < ε at hω
    rw [limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
    intro N₀
    rw [Filter.eventually_atTop, not_exists] at hω
    obtain ⟨M, hM⟩ := not_forall.mp (hω N₀)
    rw [not_imp] at hM
    exact ⟨M, hM.1, not_lt.mp hM.2⟩
  filter_upwards [ae_all_iff.mpr hae_eps] with ω hω
  have hdiff_zero : Filter.Tendsto (fun M : ℕ ↦ Z (M ^ 2) ω - EZ (M ^ 2))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hω r)
    refine ⟨M₀, fun M hM ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (hM₀ M hM).trans hr
  simpa using hdiff_zero.add hEZ_tend

/-! ### 5. Deterministic Rational-Box and Square-Subsequence Sandwich -/

private lemma corrAvg_box_nonneg (x : ℕ → ℝ) (m : ℕ) (a b : Fin m → ℝ) (N : ℕ) :
    0 ≤ corrAvg x (m + 1) 1 ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N := by
  rw [corrAvg_eq_sum_tupleBoxFn]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ tupleBoxFn_nonneg a b N _) (Nat.cast_nonneg N)

private lemma corrAvg_box_scale_le (x : ℕ → ℝ) (m : ℕ) {a b a' b' : Fin m → ℝ}
    {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN_le : N₁ ≤ N₂)
    (hinc : ∀ l : Fin m, ∀ z ∈ Set.Icc (a l) (b l),
      ((N₂ : ℝ) / (N₁ : ℝ)) * z ∈ Set.Icc (a' l) (b' l)) :
    corrAvg x (m + 1) 1 ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N₁ ≤
      ((N₂ : ℝ) / (N₁ : ℝ)) *
        corrAvg x (m + 1) 1 ((boxSet a' b').indicator (1 : (Fin m → ℝ) → ℝ)) N₂ := by
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast (by omega : 0 < N₂)
  rw [corrAvg_eq_sum_tupleBoxFn, corrAvg_eq_sum_tupleBoxFn]
  have hsub : distinctTupleFinset (m + 1) N₁ ⊆ distinctTupleFinset (m + 1) N₂ := by
    intro i hi
    rw [mem_distinctTupleFinset] at hi ⊢
    exact ⟨fun r ↦ ⟨(hi.1 r).1, (hi.1 r).2.trans hN_le⟩, hi.2⟩
  have hsum_le : ∑ i ∈ distinctTupleFinset (m + 1) N₁, tupleBoxFn a b N₁ (fun r ↦ x (i r)) ≤
      ∑ i ∈ distinctTupleFinset (m + 1) N₂, tupleBoxFn a' b' N₂ (fun r ↦ x (i r)) := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ tupleBoxFn_nonneg a' b' N₂ _)
    unfold tupleBoxFn
    by_cases hm : (fun l ↦ (N₁ : ℝ) *
        signedDistInt (x (i (Fin.castSucc l)) - x (i (Fin.last m)))) ∈ boxSet a b
    · have hm' : (fun l ↦ (N₂ : ℝ) *
          signedDistInt (x (i (Fin.castSucc l)) - x (i (Fin.last m)))) ∈ boxSet a' b' := by
        intro l _
        have hml := hm l (Set.mem_univ l)
        dsimp only at hml ⊢
        have hscale : (N₂ : ℝ) * signedDistInt (x (i (Fin.castSucc l)) - x (i (Fin.last m))) =
            ((N₂ : ℝ) / (N₁ : ℝ)) *
              ((N₁ : ℝ) * signedDistInt (x (i (Fin.castSucc l)) - x (i (Fin.last m)))) := by
          field_simp [hN₁_pos.ne']
        rw [hscale]
        exact hinc l _ hml
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm']
      exact le_rfl
    · rw [Set.indicator_of_notMem hm]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  calc (∑ i ∈ distinctTupleFinset (m + 1) N₁, tupleBoxFn a b N₁ (fun r ↦ x (i r))) / (N₁ : ℝ)
      ≤ (∑ i ∈ distinctTupleFinset (m + 1) N₂,
          tupleBoxFn a' b' N₂ (fun r ↦ x (i r))) / (N₁ : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hN₁_pos.le
    _ = ((N₂ : ℝ) / (N₁ : ℝ)) *
        ((∑ i ∈ distinctTupleFinset (m + 1) N₂,
          tupleBoxFn a' b' N₂ (fun r ↦ x (i r))) / (N₂ : ℝ)) := by
        field_simp [hN₁_pos.ne', hN₂_pos.ne']

private lemma tendsto_nat_sqrt_atTop : Filter.Tendsto Nat.sqrt Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun M₀ ↦ ⟨M₀ * M₀, fun _ hN ↦ Nat.le_sqrt.mpr hN⟩

private lemma sq_succ_div_sq_le {M : ℕ} {δ : ℝ} (hM1 : 1 ≤ M) (hδ : 0 < δ)
    (hMδ : 3 / δ < (M : ℝ)) :
    (((M + 1 : ℕ) : ℝ) ^ 2) / (M : ℝ) ^ 2 ≤ 1 + δ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  calc (((M + 1 : ℕ) : ℝ) ^ 2) / (M : ℝ) ^ 2
      = 1 + (2 * (M : ℝ) + 1) / (M : ℝ) ^ 2 := by
        push_cast; field_simp [hM_pos.ne']; ring
    _ ≤ 1 + (3 * (M : ℝ)) / (M : ℝ) ^ 2 := by gcongr; linarith
    _ = 1 + 3 / (M : ℝ) := by rw [sq]; field_simp [hM_pos.ne']
    _ ≤ 1 + δ := by
        have h3 : 3 / (M : ℝ) < δ := (div_lt_iff₀ hM_pos).mpr
          (by rw [div_lt_iff₀ hδ] at hMδ; linarith)
        linarith

private lemma hasPoissonianCorr_of_rat_box_sq (x : ℕ → ℝ) (m : ℕ)
    (hrat : ∀ q₁ q₂ : Fin m → ℚ, (∀ l, q₁ l ≤ q₂ l) →
      Filter.Tendsto
        (fun M : ℕ ↦ corrAvg x (m + 1) 1
          ((boxSet (fun l ↦ (q₁ l : ℝ)) (fun l ↦ (q₂ l : ℝ))).indicator
            (1 : (Fin m → ℝ) → ℝ)) (M ^ 2))
        Filter.atTop (nhds (∏ l : Fin m, ((q₂ l : ℝ) - (q₁ l : ℝ))))) :
    HasPoissonianCorr x (m + 1) 1 := by
  rw [hasPoissonianCorr_iff_box x (m + 1) 1]
  intro a b hab
  rw [Metric.tendsto_atTop]
  intro ε hε
  let V : ℝ := ∏ l : Fin m, (b l - a l)
  let R : ℝ := 1 + ∑ l : Fin m, (|a l| + |b l|)
  have hR1 : 1 ≤ R := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hR_pos : 0 < R := by linarith
  have hR_bd : ∀ l : Fin m, -R ≤ a l ∧ b l ≤ R := fun l ↦ by
    have hle : |a l| + |b l| ≤ ∑ j : Fin m, (|a j| + |b j|) :=
      Finset.single_le_sum (f := fun j : Fin m ↦ |a j| + |b j|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ l)
    exact ⟨by linarith [(abs_le.mp (le_rfl : |a l| ≤ |a l|)).1, abs_nonneg (b l)],
      by linarith [(abs_le.mp (le_rfl : |b l| ≤ |b l|)).2, abs_nonneg (a l)]⟩
  have hmem0 : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < η := self_mem_nhdsWithin
  -- Upper bound via outer rational box along `(Nat.sqrt N + 1) ^ 2`
  have hup : ∀ᶠ N : ℕ in Filter.atTop,
      corrAvg x (m + 1) 1 ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N < V + ε := by
    have hcont_up : Filter.Tendsto
        (fun η : ℝ ↦ (1 + η) * ∏ l : Fin m, (b l - a l + 4 * η))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds V) := by
      have h0 : (1 + (0 : ℝ)) * (∏ l : Fin m, (b l - a l + 4 * (0 : ℝ))) = V := by simp [V]
      exact h0 ▸ Continuous.continuousWithinAt (by fun_prop)
    obtain ⟨η, hη, hη_up⟩ := (hmem0.and
      (hcont_up.eventually (Iio_mem_nhds (by linarith : V < V + ε / 2)))).exists
    choose q₁ hq₁ using fun l : Fin m ↦ exists_rat_btwn (by linarith : a l - 2 * η < a l - η)
    choose q₂ hq₂ using fun l : Fin m ↦ exists_rat_btwn (by linarith : b l + η < b l + 2 * η)
    have hq_le : ∀ l : Fin m, q₁ l ≤ q₂ l := fun l ↦ by
      exact_mod_cast (by linarith [hab l, (hq₁ l).2, (hq₂ l).1] : (q₁ l : ℝ) ≤ (q₂ l : ℝ))
    let V_up : ℝ := ∏ l : Fin m, ((q₂ l : ℝ) - (q₁ l : ℝ))
    have hV_up_le : (1 + η) * V_up < V + ε / 2 := by
      have hprod_le : V_up ≤ ∏ l : Fin m, (b l - a l + 4 * η) :=
        Finset.prod_le_prod₀ (fun l _ ↦ sub_nonneg.mpr (by exact_mod_cast hq_le l))
          fun l _ ↦ by linarith [(hq₁ l).1, (hq₂ l).2]
      exact (mul_le_mul_of_nonneg_left hprod_le (by linarith)).trans_lt hη_up
    have htend_sq : Filter.Tendsto
        (fun N : ℕ ↦ (1 + η) * corrAvg x (m + 1) 1
          ((boxSet (fun l ↦ (q₁ l : ℝ)) (fun l ↦ (q₂ l : ℝ))).indicator
            (1 : (Fin m → ℝ) → ℝ)) ((Nat.sqrt N + 1) ^ 2))
        Filter.atTop (nhds ((1 + η) * V_up)) :=
      ((hrat q₁ q₂ hq_le).comp
        ((Filter.tendsto_add_atTop_nat 1).comp tendsto_nat_sqrt_atTop)).const_mul (1 + η)
    let δ : ℝ := min η (η / R)
    have hδ : 0 < δ := lt_min hη (div_pos hη hR_pos)
    have hM_ev : ∀ᶠ N : ℕ in Filter.atTop, 3 / δ < (Nat.sqrt N : ℝ) ∧ 1 ≤ Nat.sqrt N :=
      (((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_nat_sqrt_atTop).eventually
        (Filter.eventually_gt_atTop (3 / δ))).and
        (tendsto_nat_sqrt_atTop.eventually (Filter.eventually_ge_atTop 1))
    filter_upwards [hM_ev, htend_sq.eventually
      (Iio_mem_nhds (by linarith : (1 + η) * V_up < V + ε))] with N ⟨hMδ, hM1⟩ hN_lim
    let M := Nat.sqrt N
    have hN1 : 1 ≤ N := (by nlinarith : 1 ≤ M * M).trans (Nat.sqrt_le N)
    have hN_le : N ≤ (M + 1) ^ 2 := by rw [sq]; exact (Nat.lt_succ_sqrt N).le
    have hratio_le : (((M + 1) ^ 2 : ℕ) : ℝ) / (N : ℝ) ≤ 1 + δ := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hMN : (M : ℝ) ^ 2 ≤ (N : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le N
      rw [Nat.cast_pow]
      exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM_pos) hMN).trans
        (sq_succ_div_sq_le hM1 hδ hMδ)
    have hscale := corrAvg_box_scale_le x m hN1 hN_le
      (a' := fun l ↦ (q₁ l : ℝ)) (b' := fun l ↦ (q₂ l : ℝ)) fun l z hz ↦ by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hrat_ge1 : 1 ≤ (((M + 1) ^ 2 : ℕ) : ℝ) / (N : ℝ) :=
          (one_le_div hN_pos).mpr (by exact_mod_cast hN_le)
        have hzR : |z| ≤ R := abs_le.mpr ⟨(hR_bd l).1.trans hz.1, hz.2.trans (hR_bd l).2⟩
        have hdiff : |((((M + 1) ^ 2 : ℕ) : ℝ) / (N : ℝ)) * z - z| ≤ η := by
          calc |((((M + 1) ^ 2 : ℕ) : ℝ) / (N : ℝ)) * z - z|
              = |((((M + 1) ^ 2 : ℕ) : ℝ) / (N : ℝ) - 1) * z| := by rw [sub_mul, one_mul]
            _ = ((((M + 1) ^ 2 : ℕ) : ℝ) / (N : ℝ) - 1) * |z| := by
                rw [abs_mul, abs_of_nonneg (by linarith)]
            _ ≤ δ * R := mul_le_mul (by linarith) hzR (abs_nonneg z) hδ.le
            _ ≤ (η / R) * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR_pos.le
            _ = η := div_mul_cancel₀ η hR_pos.ne'
        exact ⟨by linarith [(abs_le.mp hdiff).1, hz.1, (hq₁ l).2],
          by linarith [(abs_le.mp hdiff).2, hz.2, (hq₂ l).1]⟩
    have hδ_le_η : 1 + δ ≤ 1 + η := add_le_add_right (min_le_left _ _) 1
    exact (hscale.trans (mul_le_mul_of_nonneg_right (hratio_le.trans hδ_le_η)
      (corrAvg_box_nonneg x m _ _ _))).trans_lt hN_lim
  -- Lower bound via inner rational box along `(Nat.sqrt N) ^ 2` (or nonnegativity if `V = 0`)
  have hlo : ∀ᶠ N : ℕ in Filter.atTop,
      V - ε < corrAvg x (m + 1) 1 ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N := by
    by_cases hstrict : ∀ l : Fin m, a l < b l
    · have hcont_lo : Filter.Tendsto
          (fun η : ℝ ↦ (1 / (1 + η)) * ∏ l : Fin m, (b l - a l - 4 * η))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds V) := by
        have h0 : (1 / (1 + (0 : ℝ))) * (∏ l : Fin m, (b l - a l - 4 * (0 : ℝ))) = V := by
          simp [V]
        refine h0 ▸ ContinuousAt.continuousWithinAt ?_
        exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (by norm_num)).mul (Continuous.continuousAt (by fun_prop))
      have hev_gap : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
          ∀ l : Fin m, 4 * η < b l - a l := by
        refine Filter.eventually_all.mpr fun l ↦ ?_
        have hc0 : Filter.Tendsto (fun η : ℝ ↦ 4 * η) (nhds 0) (nhds 0) := by
          have h := (continuous_id.tendsto (0 : ℝ)).const_mul (4 : ℝ)
          dsimp only [id] at h
          rwa [mul_zero] at h
        exact (tendsto_nhdsWithin_of_tendsto_nhds hc0).eventually
          (Iio_mem_nhds (sub_pos.mpr (hstrict l)))
      obtain ⟨η, hη, hη_gap, hη_lo⟩ := (hmem0.and
        (hev_gap.and (hcont_lo.eventually (Ioi_mem_nhds (by linarith : V - ε / 2 < V))))).exists
      choose q₁' hq₁' using fun l : Fin m ↦ exists_rat_btwn (by linarith : a l + η < a l + 2 * η)
      choose q₂' hq₂' using fun l : Fin m ↦ exists_rat_btwn (by linarith : b l - 2 * η < b l - η)
      have hq'_le : ∀ l : Fin m, q₁' l ≤ q₂' l := fun l ↦ by
        exact_mod_cast (by linarith [hη_gap l, (hq₁' l).2, (hq₂' l).1] :
          (q₁' l : ℝ) ≤ (q₂' l : ℝ))
      let V_lo : ℝ := ∏ l : Fin m, ((q₂' l : ℝ) - (q₁' l : ℝ))
      have hV_lo_gt : V - ε / 2 < (1 / (1 + η)) * V_lo := by
        have hprod_ge : (∏ l : Fin m, (b l - a l - 4 * η)) ≤ V_lo :=
          Finset.prod_le_prod₀ (fun l _ ↦ by linarith [hη_gap l])
            fun l _ ↦ by linarith [(hq₁' l).2, (hq₂' l).1]
        exact hη_lo.trans_le (mul_le_mul_of_nonneg_left hprod_ge (by positivity))
      have htend_sq : Filter.Tendsto
          (fun N : ℕ ↦ (1 / (1 + η)) * corrAvg x (m + 1) 1
            ((boxSet (fun l ↦ (q₁' l : ℝ)) (fun l ↦ (q₂' l : ℝ))).indicator
              (1 : (Fin m → ℝ) → ℝ)) ((Nat.sqrt N) ^ 2))
          Filter.atTop (nhds ((1 / (1 + η)) * V_lo)) :=
        ((hrat q₁' q₂' hq'_le).comp tendsto_nat_sqrt_atTop).const_mul (1 / (1 + η))
      let δ : ℝ := min η (η / R)
      have hδ : 0 < δ := lt_min hη (div_pos hη hR_pos)
      have hM_ev : ∀ᶠ N : ℕ in Filter.atTop, 3 / δ < (Nat.sqrt N : ℝ) ∧ 1 ≤ Nat.sqrt N :=
        (((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_nat_sqrt_atTop).eventually
          (Filter.eventually_gt_atTop (3 / δ))).and
          (tendsto_nat_sqrt_atTop.eventually (Filter.eventually_ge_atTop 1))
      filter_upwards [hM_ev, htend_sq.eventually
        (Ioi_mem_nhds (by linarith : V - ε < (1 / (1 + η)) * V_lo))] with N ⟨hMδ, hM1⟩ hN_lim
      let M := Nat.sqrt N
      have hM2_ge1 : 1 ≤ M ^ 2 := by rw [sq]; nlinarith
      have hM2_le : M ^ 2 ≤ N := by rw [sq]; exact Nat.sqrt_le N
      have hratio_le : (N : ℝ) / ((M ^ 2 : ℕ) : ℝ) ≤ 1 + δ := by
        have hNM1 : (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact_mod_cast (Nat.lt_succ_sqrt N).le
        rw [Nat.cast_pow]
        exact (div_le_div_of_nonneg_right hNM1 (sq_nonneg _)).trans
          (sq_succ_div_sq_le hM1 hδ hMδ)
      have hscale := corrAvg_box_scale_le x m hM2_ge1 hM2_le
        (a := fun l ↦ (q₁' l : ℝ)) (b := fun l ↦ (q₂' l : ℝ)) (a' := a) (b' := b)
        fun l w hw ↦ by
          have hM2_pos : (0 : ℝ) < ((M ^ 2 : ℕ) : ℝ) := by exact_mod_cast hM2_ge1
          have hrat_ge1 : 1 ≤ (N : ℝ) / ((M ^ 2 : ℕ) : ℝ) :=
            (one_le_div hM2_pos).mpr (by exact_mod_cast hM2_le)
          have hwR : |w| ≤ R := abs_le.mpr
            ⟨by linarith [(hR_bd l).1, (hq₁' l).1, hw.1],
             by linarith [(hR_bd l).2, (hq₂' l).2, hw.2]⟩
          have hdiff : |((N : ℝ) / ((M ^ 2 : ℕ) : ℝ)) * w - w| ≤ η := by
            calc |((N : ℝ) / ((M ^ 2 : ℕ) : ℝ)) * w - w|
                = |((N : ℝ) / ((M ^ 2 : ℕ) : ℝ) - 1) * w| := by rw [sub_mul, one_mul]
              _ = ((N : ℝ) / ((M ^ 2 : ℕ) : ℝ) - 1) * |w| := by
                  rw [abs_mul, abs_of_nonneg (by linarith)]
              _ ≤ δ * R := mul_le_mul (by linarith) hwR (abs_nonneg w) hδ.le
              _ ≤ (η / R) * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR_pos.le
              _ = η := div_mul_cancel₀ η hR_pos.ne'
          exact ⟨by linarith [(abs_le.mp hdiff).1, hw.1, (hq₁' l).1],
            by linarith [(abs_le.mp hdiff).2, hw.2, (hq₂' l).2]⟩
      have hM2_pos : (0 : ℝ) < ((M ^ 2 : ℕ) : ℝ) := by exact_mod_cast hM2_ge1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hM2_ge1.trans hM2_le)
      have hinv_le : 1 / (1 + η) ≤ ((M ^ 2 : ℕ) : ℝ) / (N : ℝ) := by
        have h1 : (N : ℝ) / ((M ^ 2 : ℕ) : ℝ) ≤ 1 + η :=
          hratio_le.trans (add_le_add_right (min_le_left _ _) 1)
        rw [div_le_div_iff₀ (by linarith) hN_pos]
        rw [div_le_iff₀ hM2_pos] at h1
        linarith
      have hlo_step : (1 / (1 + η)) * corrAvg x (m + 1) 1
          ((boxSet (fun l ↦ (q₁' l : ℝ)) (fun l ↦ (q₂' l : ℝ))).indicator
            (1 : (Fin m → ℝ) → ℝ)) (M ^ 2) ≤
          corrAvg x (m + 1) 1 ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N := by
        calc (1 / (1 + η)) * corrAvg x (m + 1) 1 _ (M ^ 2)
            ≤ (((M ^ 2 : ℕ) : ℝ) / (N : ℝ)) * corrAvg x (m + 1) 1 _ (M ^ 2) :=
              mul_le_mul_of_nonneg_right hinv_le (corrAvg_box_nonneg x m _ _ _)
          _ ≤ (((M ^ 2 : ℕ) : ℝ) / (N : ℝ)) *
              (((N : ℝ) / ((M ^ 2 : ℕ) : ℝ)) *
                corrAvg x (m + 1) 1 ((boxSet a b).indicator 1) N) :=
              mul_le_mul_of_nonneg_left hscale (by positivity)
          _ = corrAvg x (m + 1) 1 ((boxSet a b).indicator 1) N := by
              field_simp [hM2_pos.ne', hN_pos.ne']
      exact hN_lim.trans_le hlo_step
    · push Not at hstrict
      obtain ⟨l₀, hl₀⟩ := hstrict
      have hV0 : V = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l₀) (sub_eq_zero.mpr (le_antisymm hl₀ (hab l₀)))
      refine Eventually.of_forall fun N ↦ ?_
      linarith [corrAvg_box_nonneg x m a b N]
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hup
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  change dist (corrAvg x (m + 1) 1
    ((boxSet a b).indicator (1 : (Fin m → ℝ) → ℝ)) N) V < ε
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hN₂ N ((le_max_right N₁ N₂).trans hN)],
    by linarith [hN₁ N ((le_max_left N₁ N₂).trans hN)]⟩

/-! ### 6. Main Almost-Sure Theorems and Concrete Sequence Instantiation -/

/-- Independent random variables whose marginal laws equal Lebesgue measure restricted to `[0, 1)`
almost surely have `(k, 1)`-Poissonian correlations simultaneously for all orders `k ≥ 2`. -/
theorem ae_hasPoissonianCorr_of_iIndepFun_map_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hmeas : ∀ n : ℕ, AEMeasurable (X n) P)
    (hmap : ∀ n : ℕ, Measure.map (X n) P = volume.restrict (Set.Ico (0 : ℝ) 1)) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, 2 ≤ k → HasPoissonianCorr (fun n ↦ X n ω) k 1 := by
  let X' : ℕ → Ω → ℝ := fun n ↦ (hmeas n).mk (X n)
  have hX'_meas : ∀ n : ℕ, Measurable (X' n) := fun n ↦ (hmeas n).measurable_mk
  have hX'_ae : ∀ n : ℕ, X n =ᵐ[P] X' n := fun n ↦ (hmeas n).ae_eq_mk
  have hindep' : ProbabilityTheory.iIndepFun X' P :=
    (ProbabilityTheory.iIndepFun_congr hX'_ae).mp hindep
  have hmap' : ∀ n : ℕ, P.map (X' n) = unitMeasure := fun n ↦ by
    rw [← Measure.map_congr (hX'_ae n), hmap n]; rfl
  have hae_m : ∀ m : ℕ, 1 ≤ m →
      ∀ᵐ ω ∂P, HasPoissonianCorr (fun n ↦ X' n ω) (m + 1) 1 := by
    intro m _
    have hae_rat : ∀ p : (Fin m → ℚ) × (Fin m → ℚ),
        ∀ᵐ ω ∂P, (∀ l, p.1 l ≤ p.2 l) →
          Filter.Tendsto
            (fun M : ℕ ↦ corrAvg (fun n ↦ X' n ω) (m + 1) 1
              ((boxSet (fun l ↦ (p.1 l : ℝ)) (fun l ↦ (p.2 l : ℝ))).indicator
                (1 : (Fin m → ℝ) → ℝ)) (M ^ 2))
            Filter.atTop (nhds (∏ l : Fin m, ((p.2 l : ℝ) - (p.1 l : ℝ)))) := by
      intro p
      by_cases hp : ∀ l, p.1 l ≤ p.2 l
      · filter_upwards [ae_tendsto_corrAvg_box_sq hindep' hX'_meas hmap'
          (fun l ↦ (p.1 l : ℝ)) (fun l ↦ (p.2 l : ℝ))
          (fun l ↦ by exact_mod_cast hp l)] with ω hω _
        exact hω
      · exact Eventually.of_forall fun _ h ↦ absurd h hp
    filter_upwards [ae_all_iff.mpr hae_rat] with ω hω
    exact hasPoissonianCorr_of_rat_box_sq (fun n ↦ X' n ω) m
      fun q₁ q₂ hq ↦ hω (q₁, q₂) hq
  have hae_all_k : ∀ k : ℕ, ∀ᵐ ω ∂P, 2 ≤ k → HasPoissonianCorr (fun n ↦ X' n ω) k 1 := by
    intro k
    by_cases hk : 2 ≤ k
    · obtain ⟨m, hm1, rfl⟩ : ∃ m : ℕ, 1 ≤ m ∧ k = m + 1 := ⟨k - 1, by omega, by omega⟩
      filter_upwards [hae_m m hm1] with ω hω _
      exact hω
    · exact Eventually.of_forall fun _ h ↦ absurd h hk
  filter_upwards [ae_all_iff.mpr hX'_ae, ae_all_iff.mpr hae_all_k] with ω heq hcorr k hk
  have hfun : (fun n ↦ X n ω) = fun n ↦ X' n ω := funext heq
  rw [hfun]
  exact hcorr k hk

/-- Independent random variables uniformly distributed on `[0, 1)` almost surely have
`(k, 1)`-Poissonian correlations simultaneously for all orders `k ≥ 2`. -/
theorem ae_hasPoissonianCorr_of_iIndepFun_isUniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hunif : ∀ n : ℕ, MeasureTheory.pdf.IsUniform (X n) (Set.Ico (0 : ℝ) 1) P volume) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, 2 ≤ k → HasPoissonianCorr (fun n ↦ X n ω) k 1 := by
  refine ae_hasPoissonianCorr_of_iIndepFun_map_eq P hindep
    (fun n ↦ (hunif n).aemeasurable) fun n ↦ ?_
  rw [(hunif n).map_eq, ProbabilityTheory.cond, Real.volume_Ico]
  norm_num

/-- Independent random variables whose marginal laws equal Lebesgue measure restricted to `[0, 1)`
almost surely have `(k, 1)`-Poissonian box correlations simultaneously for all orders `k ≥ 2`. -/
theorem ae_hasPoissonianBoxCorr_of_iIndepFun_map_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hmeas : ∀ n : ℕ, AEMeasurable (X n) P)
    (hmap : ∀ n : ℕ, Measure.map (X n) P = volume.restrict (Set.Ico (0 : ℝ) 1)) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, 2 ≤ k → HasPoissonianBoxCorr (fun n ↦ X n ω) k 1 := by
  filter_upwards [ae_hasPoissonianCorr_of_iIndepFun_map_eq P hindep hmeas hmap] with ω hω k hk
  exact hasPoissonianBoxCorr_of_hasPoissonianCorr (fun n ↦ X n ω) hk 1 (hω k hk)

/-- Independent random variables uniformly distributed on `[0, 1)` almost surely have
`(k, 1)`-Poissonian box correlations simultaneously for all orders `k ≥ 2`. -/
theorem ae_hasPoissonianBoxCorr_of_iIndepFun_isUniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hunif : ∀ n : ℕ, MeasureTheory.pdf.IsUniform (X n) (Set.Ico (0 : ℝ) 1) P volume) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, 2 ≤ k → HasPoissonianBoxCorr (fun n ↦ X n ω) k 1 := by
  filter_upwards [ae_hasPoissonianCorr_of_iIndepFun_isUniform P hindep hunif] with ω hω k hk
  exact hasPoissonianBoxCorr_of_hasPoissonianCorr (fun n ↦ X n ω) hk 1 (hω k hk)

/-- On the canonical infinite product space `ℕ → ℝ` equipped with
`Measure.infinitePi (fun _ ↦ volume.restrict [0, 1))`, almost every sequence takes values in
`[0, 1)` and has `(k, 1)`-Poissonian correlations for all `k ≥ 2`. -/
theorem ae_infinitePi_hasPoissonianCorr :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ volume.restrict (Set.Ico (0 : ℝ) 1)),
      (∀ n : ℕ, x n ∈ Set.Ico (0 : ℝ) 1) ∧
        ∀ k : ℕ, 2 ≤ k → HasPoissonianCorr x k 1 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitMeasure
  let μ : ℕ → Measure ℝ := fun _ ↦ volume.restrict (Set.Ico (0 : ℝ) 1)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi μ
  have hindep : ProbabilityTheory.iIndepFun (fun n (x : ℕ → ℝ) ↦ x n) P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := μ) (X := fun _ (t : ℝ) ↦ t)
      (fun _ ↦ measurable_id)
  have hmap : ∀ n : ℕ, P.map (fun x : ℕ → ℝ ↦ x n) = volume.restrict (Set.Ico (0 : ℝ) 1) :=
    fun n ↦ Measure.infinitePi_map_eval μ n
  have hae_mem_n : ∀ n : ℕ, ∀ᵐ x ∂P, x n ∈ Set.Ico (0 : ℝ) 1 := by
    intro n
    rw [ae_iff]
    have hpre : {x : ℕ → ℝ | x n ∉ Set.Ico (0 : ℝ) 1} =
        (fun x : ℕ → ℝ ↦ x n) ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply n) measurableSet_Ico.compl, hmap n,
      Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self, measure_empty]
  filter_upwards [ae_all_iff.mpr hae_mem_n,
    ae_hasPoissonianCorr_of_iIndepFun_map_eq P hindep
      (fun n ↦ (measurable_pi_apply n).aemeasurable) hmap] with x hx_mem hx_corr
  exact ⟨hx_mem, hx_corr⟩

/-- Existence of a sequence in `[0, 1)` that simultaneously has `(k, 1)`-Poissonian correlations
for all orders `k ≥ 2`. -/
theorem exists_seq_hasPoissonianCorr_all_orders :
    ∃ x : ℕ → ℝ, (∀ n : ℕ, x n ∈ Set.Ico (0 : ℝ) 1) ∧
      ∀ k : ℕ, 2 ≤ k → HasPoissonianCorr x k 1 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    isProbabilityMeasure_unitMeasure
  have : Filter.NeBot
      (ae (Measure.infinitePi (fun _ : ℕ ↦ volume.restrict (Set.Ico (0 : ℝ) 1)))) :=
    ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  exact ae_infinitePi_hasPoissonianCorr.exists

/-- Existence of a sequence in `[0, 1)` that simultaneously has `(k, 1)`-Poissonian box
correlations for all orders `k ≥ 2`. -/
theorem exists_seq_hasPoissonianBoxCorr_all_orders :
    ∃ x : ℕ → ℝ, (∀ n : ℕ, x n ∈ Set.Ico (0 : ℝ) 1) ∧
      ∀ k : ℕ, 2 ≤ k → HasPoissonianBoxCorr x k 1 := by
  obtain ⟨x, hx_mem, hx_corr⟩ := exists_seq_hasPoissonianCorr_all_orders
  exact ⟨x, hx_mem, fun k hk ↦ hasPoissonianBoxCorr_of_hasPoissonianCorr x hk 1 (hx_corr k hk)⟩

/-- Concrete counterexample to the `β = 1` equivalence in `\label{thm:poiss_corr_eq_def_fun_G_H}`
at `k = 3`: there exists a sequence `x : ℕ → ℝ` in `[0, 1)` satisfying `(k, 1)`-Poissonian box
correlations for all `k ≥ 2` (so `∫_{[0,1]^2} G_1 · H_1 → phiTrue 2 s`), yet failing the stated
`phiRec 2 s` integral limit. -/
theorem errata_thm_poiss_corr_eq_def_fun_G_H_counterexample :
    ∃ x : ℕ → ℝ, (∀ n : ℕ, x n ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ k : ℕ, 2 ≤ k → HasPoissonianBoxCorr x k 1) ∧
      ¬ (∀ s : Fin 2 → ℝ, (∀ l, 0 < s l) →
          Filter.Tendsto
            (fun N : ℕ ↦
              ∫ t in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
                boxDensityG x 3 1 s t N * boxDensityH x 3 1 s t N)
            Filter.atTop (nhds (phiRec 2 s))) := by
  obtain ⟨x, hx_mem, hx_corr⟩ := exists_seq_hasPoissonianBoxCorr_all_orders
  exact ⟨x, hx_mem, hx_corr, fun hphi ↦
    not_hasPoissonianBoxCorr_and_integral_boxDensity_phiRec_three x
      ⟨hx_corr 3 (by omega), hphi⟩⟩

end Papers.arxiv_2312_11105
