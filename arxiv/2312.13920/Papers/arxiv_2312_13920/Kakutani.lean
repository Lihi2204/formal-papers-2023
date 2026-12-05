module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.ProductMeasure

import PaperLib.InformationTheory.Renyi.Hellinger
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Independence.InfinitePi

/-!
# Kakutani's Dichotomy and Non-Orthogonality of Product Probability Measures

This module formalizes the Hellinger integral characterizations and Kakutani's theorem for infinite
products of probability measures `Measure.infinitePi` on `∀ n : ℕ, Ω n`, including the general
non-orthogonality criterion without factorwise equivalence and the absolute-continuity / dichotomy
consequences.

## Main declarations

* `hellingerAffinity_eq_integral_sqrt_rnDeriv`, `hellingerAffinity_eq_one_iff`,
  `hellingerAffinity_eq_zero_iff`: Radon–Nikodym integral formula and rigidity characterizations
  for probability measures.
* `hellingerProd`, `tendsto_finset_prod_hellingerAffinity`, `hellingerProd_pos_iff_summable`,
  `hellingerProd_pos_iff_summable_succ`: infinite Hellinger product, partial product convergence,
  and summability criteria.
* `mutuallySingular_infinitePi_iff_hellingerProd_eq_zero`,
  `not_mutuallySingular_infinitePi_iff_hellingerProd_pos`,
  `absolutelyContinuous_infinitePi_of_hellingerProd_pos`: general Kakutani orthogonality criterion
  and one-sided absolute-continuity transfer.
* `equivalent_infinitePi_iff_hellingerProd_pos`, `kakutani_dichotomy`: Kakutani's dichotomy under
  factorwise equivalence.

## Source correspondence

* Section 5.2 (lines 742–754) of `Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
  (`arXiv:2312.13920v1`): `hellingerAffinity_eq_integral_sqrt_rnDeriv`,
  `hellingerAffinity_eq_one_iff`, `hellingerAffinity_eq_zero_iff`,
  `equivalent_infinitePi_iff_hellingerProd_pos`, `kakutani_dichotomy`.
* Section 6.5, `\label{kakutbis}` (lines 1480–1543) of
  `Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`:
  `mutuallySingular_infinitePi_iff_hellingerProd_eq_zero`,
  `not_mutuallySingular_infinitePi_iff_hellingerProd_pos`,
  `absolutelyContinuous_infinitePi_of_hellingerProd_pos`.

## Formalization notes

None.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped symmDiff ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2312_13920

/-! ### Hellinger affinity Radon–Nikodym formula and rigidity bridges -/

section HellingerAffinity

variable {T : Type*} [MeasurableSpace T]

private lemma ofReal_sqrt_toReal_eq_rpow_half {z : ℝ≥0∞} (hz : z ≠ ∞) :
    ENNReal.ofReal (Real.sqrt z.toReal) = z ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal hz]

private lemma integrable_sqrt_toReal_rnDeriv (α β : Measure T)
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    Integrable (fun x ↦ Real.sqrt (α.rnDeriv β x).toReal) β := by
  refine ((Measure.integrable_toReal_rnDeriv (μ := α) (ν := β)).add
    (integrable_const (1 : ℝ))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  simp only [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [sq_nonneg (Real.sqrt (α.rnDeriv β x).toReal - 1),
    Real.sq_sqrt (ENNReal.toReal_nonneg (a := α.rnDeriv β x))]

/-- For probability measures $\alpha$ and $\beta$, the Hellinger affinity equals the integral of
the square root of the Radon–Nikodym derivative $\sqrt{d\alpha/d\beta}$ against $\beta$. -/
theorem hellingerAffinity_eq_integral_sqrt_rnDeriv (α β : Measure T)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    hellingerAffinity α β = ∫ x, Real.sqrt (α.rnDeriv β x).toReal ∂β := by
  have h_eq : ENNReal.ofReal (hellingerAffinity α β) =
      ENNReal.ofReal (∫ x, Real.sqrt (α.rnDeriv β x).toReal ∂β) := by
    rw [← ehellingerAffinity_eq_ofReal_hellingerAffinity, ehellingerAffinity_def,
      hellingerIntegral_of_pos_of_le_one (by norm_num) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal (integrable_sqrt_toReal_rnDeriv α β)
        (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
    exact lintegral_congr_ae ((Measure.rnDeriv_ne_top α β).mono fun _ hx ↦
      (ofReal_sqrt_toReal_eq_rpow_half hx).symm)
  have htr := congrArg ENNReal.toReal h_eq
  rwa [ENNReal.toReal_ofReal (hellingerAffinity_nonneg α β),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)] at htr

/-- For probability measures $\alpha$ and $\beta$, the Hellinger affinity equals $1$ if and only if
$\alpha = \beta$. -/
theorem hellingerAffinity_eq_one_iff {α β : Measure T}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    hellingerAffinity α β = 1 ↔ α = β := by
  rw [← hellingerSq_eq_zero_iff (μ := α) (ν := β),
    hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For probability measures $\alpha$ and $\beta$, the Hellinger affinity vanishes if and only if
$\alpha$ and $\beta$ are mutually singular. -/
theorem hellingerAffinity_eq_zero_iff {α β : Measure T}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    hellingerAffinity α β = 0 ↔ α ⟂ₘ β := by
  rw [← hellingerIntegral_eq_zero_iff (μ := α) (ν := β) (α := 1 / 2) (by norm_num) (by norm_num),
    ← ehellingerAffinity_def, ehellingerAffinity_eq_ofReal_hellingerAffinity,
    ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (hellingerAffinity_nonneg α β)⟩

end HellingerAffinity

/-! ### Infinite product of coordinate Hellinger affinities -/

section HellingerProd

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- The infinite product $\prod_{n=0}^\infty H(\nu_n, \nu'_n)$ of coordinate Hellinger affinities,
defined as the infimum of all finite prefix products $\prod_{n < N} H(\nu_n, \nu'_n)$. -/
noncomputable def hellingerProd (ν ν' : (n : ℕ) → Measure (Ω n)) : ℝ :=
  ⨅ N : ℕ, ∏ n ∈ Finset.range N, hellingerAffinity (ν n) (ν' n)

/-- Definitional unfolding of `hellingerProd` as the infimum over `N : ℕ` of finite range
products of `hellingerAffinity`. -/
theorem hellingerProd_def (ν ν' : (n : ℕ) → Measure (Ω n)) :
    hellingerProd ν ν' = ⨅ N : ℕ, ∏ n ∈ Finset.range N, hellingerAffinity (ν n) (ν' n) := by rfl

private lemma bddBelow_range_finset_prod_hellingerAffinity (ν ν' : (n : ℕ) → Measure (Ω n)) :
    BddBelow (range fun N : ℕ ↦ ∏ n ∈ Finset.range N, hellingerAffinity (ν n) (ν' n)) :=
  ⟨0, by rintro _ ⟨N, rfl⟩; exact Finset.prod_nonneg fun n _ ↦ hellingerAffinity_nonneg _ _⟩

/-- Symmetry of the infinite Hellinger product `hellingerProd`. -/
theorem hellingerProd_comm (ν ν' : (n : ℕ) → Measure (Ω n)) :
    hellingerProd ν ν' = hellingerProd ν' ν := by
  simp_rw [hellingerProd_def, hellingerAffinity_comm]

/-- `hellingerProd ν ν'` is bounded above by every finite prefix product. -/
theorem hellingerProd_le_finset_prod (ν ν' : (n : ℕ) → Measure (Ω n)) (N : ℕ) :
    hellingerProd ν ν' ≤ ∏ n ∈ Finset.range N, hellingerAffinity (ν n) (ν' n) :=
  ciInf_le (bddBelow_range_finset_prod_hellingerAffinity ν ν') N

/-- The infinite Hellinger product `hellingerProd ν ν'` is always nonnegative. -/
theorem hellingerProd_nonneg (ν ν' : (n : ℕ) → Measure (Ω n)) : 0 ≤ hellingerProd ν ν' :=
  Real.iInf_nonneg fun _ ↦ Finset.prod_nonneg fun n _ ↦ hellingerAffinity_nonneg (ν n) (ν' n)

/-- The infinite Hellinger product `hellingerProd ν ν'` is at most $1$. -/
theorem hellingerProd_le_one (ν ν' : (n : ℕ) → Measure (Ω n)) : hellingerProd ν ν' ≤ 1 :=
  (hellingerProd_le_finset_prod ν ν' 0).trans_eq (Finset.prod_range_zero _)

private lemma antitone_finset_prod_hellingerAffinity (ν ν' : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν n)] [∀ n, IsProbabilityMeasure (ν' n)] :
    Antitone (fun N : ℕ ↦ ∏ n ∈ Finset.range N, hellingerAffinity (ν n) (ν' n)) :=
  antitone_nat_of_succ_le fun N ↦ by
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun n _ ↦ hellingerAffinity_nonneg _ _)
      (hellingerAffinity_le_one (ν N) (ν' N))

/-- For families of probability measures, the finite prefix products
$\prod_{n < N} H(\nu_n, \nu'_n)$ converge monotonically to `hellingerProd ν ν'` as
$N \to \infty$. -/
theorem tendsto_finset_prod_hellingerAffinity (ν ν' : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν n)] [∀ n, IsProbabilityMeasure (ν' n)] :
    Tendsto (fun N ↦ ∏ n ∈ Finset.range N, hellingerAffinity (ν n) (ν' n))
      atTop (𝓝 (hellingerProd ν ν')) :=
  tendsto_atTop_ciInf (antitone_finset_prod_hellingerAffinity ν ν')
    (bddBelow_range_finset_prod_hellingerAffinity ν ν')

private lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha₀ : ∀ i ∈ s, 0 ≤ a i) (ha₁ : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, (1 - a i) ≤ ∏ i ∈ s, a i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j t hj ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have ht₀ : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha₀ i (Finset.mem_cons_of_mem hi)
    have ht₁ : ∀ i ∈ t, a i ≤ 1 := fun i hi ↦ ha₁ i (Finset.mem_cons_of_mem hi)
    have hS : 0 ≤ ∑ i ∈ t, (1 - a i) := Finset.sum_nonneg fun i hi ↦ sub_nonneg.2 (ht₁ i hi)
    nlinarith [ha₁ j (Finset.mem_cons_self j t),
      mul_le_mul_of_nonneg_left (ih ht₀ ht₁) (ha₀ j (Finset.mem_cons_self j t))]

/-- For families of probability measures, $\prod_{n=0}^\infty H(\nu_n, \nu'_n) > 0$ if and only if
every factor $H(\nu_n, \nu'_n)$ is strictly positive and $\sum_{n=0}^\infty (1 - H(\nu_n, \nu'_n))$
is summable. -/
theorem hellingerProd_pos_iff_summable {ν ν' : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ν n)] [∀ n, IsProbabilityMeasure (ν' n)] :
    0 < hellingerProd ν ν' ↔
      (∀ n, 0 < hellingerAffinity (ν n) (ν' n)) ∧
        Summable (fun n ↦ 1 - hellingerAffinity (ν n) (ν' n)) := by
  let a : ℕ → ℝ := fun n ↦ hellingerAffinity (ν n) (ν' n)
  have ha₀ : ∀ n, 0 ≤ a n := fun n ↦ hellingerAffinity_nonneg (ν n) (ν' n)
  have ha₁ : ∀ n, a n ≤ 1 := fun n ↦ hellingerAffinity_le_one (ν n) (ν' n)
  refine ⟨fun hpos ↦ ⟨fun n ↦ lt_of_le_of_ne (ha₀ n) fun hn ↦ ?_, ?_⟩, fun ⟨hapos, hsum⟩ ↦ ?_⟩
  · have hle := hellingerProd_le_finset_prod ν ν' (n + 1)
    have hzero : ∏ k ∈ Finset.range (n + 1), a k = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_self n)) hn.symm
    linarith
  · refine summable_of_sum_range_le (fun n ↦ sub_nonneg.2 (ha₁ n))
      (c := -Real.log (hellingerProd ν ν')) fun N ↦ ?_
    have hexp : hellingerProd ν ν' ≤ Real.exp (-∑ n ∈ Finset.range N, (1 - a n)) := by
      calc hellingerProd ν ν' ≤ ∏ n ∈ Finset.range N, a n := hellingerProd_le_finset_prod ν ν' N
        _ ≤ ∏ n ∈ Finset.range N, Real.exp (-(1 - a n)) :=
            Finset.prod_le_prod₀ (fun n _ ↦ ha₀ n) fun n _ ↦ by
              linarith [Real.add_one_le_exp (-(1 - a n))]
        _ = Real.exp (-∑ n ∈ Finset.range N, (1 - a n)) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have hlog := Real.log_le_log hpos hexp
    rwa [Real.log_exp, le_neg] at hlog
  · obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hsum.hasSum.tendsto_sum_nat.cauchySeq (1 / 2)
      (by norm_num)
    let c : ℝ := ∏ n ∈ Finset.range M, a n
    have hc : 0 < c := Finset.prod_pos fun n _ ↦ hapos n
    refine (half_pos hc).trans_le (le_ciInf fun N ↦ ?_)
    rcases le_total N M with hNM | hMN
    · exact (half_le_self hc.le).trans (antitone_finset_prod_hellingerAffinity ν ν' hNM)
    · rw [← Finset.prod_range_mul_prod_Ico _ hMN]
      have hd := hM N hMN M le_rfl
      rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico (fun n ↦ 1 - a n) hMN, add_sub_cancel_left,
        abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ sub_nonneg.2 (ha₁ n))] at hd
      have hIco : 1 / 2 ≤ ∏ n ∈ Finset.Ico M N, a n := by
        linarith [one_sub_sum_le_prod (Finset.Ico M N) (fun n _ ↦ ha₀ n) (fun n _ ↦ ha₁ n)]
      nlinarith

/-- Shifted ($n \ge 1$) summability characterization of `0 < hellingerProd ν ν'`: positivity of the
infinite Hellinger product holds if and only if every factor $H(\nu_n, \nu'_n)$ is strictly
positive and $\sum_{n=0}^\infty (1 - H(\nu_{n+1}, \nu'_{n+1}))$ is summable. -/
theorem hellingerProd_pos_iff_summable_succ {ν ν' : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ν n)] [∀ n, IsProbabilityMeasure (ν' n)] :
    0 < hellingerProd ν ν' ↔
      (∀ n, 0 < hellingerAffinity (ν n) (ν' n)) ∧
        Summable (fun n ↦ 1 - hellingerAffinity (ν (n + 1)) (ν' (n + 1))) := by
  rw [hellingerProd_pos_iff_summable,
    summable_nat_add_iff (f := fun n ↦ 1 - hellingerAffinity (ν n) (ν' n)) 1]

end HellingerProd

/-! ### Auxiliary product-measure and $L^2$ partial-product lemmas -/

section KakutaniHelpers

private lemma pi_mono_fin {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    {μ₁ μ₂ : (i : Fin n) → Measure (α i)} [∀ i, SigmaFinite (μ₁ i)] [∀ i, SigmaFinite (μ₂ i)]
    (h : ∀ i, μ₁ i ≤ μ₂ i) : Measure.pi μ₁ ≤ Measure.pi μ₂ := by
  induction n with
  | zero =>
    refine Measure.le_iff.2 fun s _ ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · have huniv : (univ : Set (∀ i : Fin 0, α i)) = univ.pi (fun _ ↦ univ) := by ext; simp
      rw [Subsingleton.eq_univ_of_nonempty hs, huniv, Measure.pi_pi, Measure.pi_pi]; simp
  | succ n ih =>
    rw [← (measurePreserving_piFinSuccAbove μ₁ 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove μ₂ 0).symm.map_eq]
    exact Measure.map_mono (Measure.prod_mono (h 0) (ih fun i ↦ h _)) (by fun_prop)

private lemma pi_mono {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ₁ μ₂ : (i : ι) → Measure (α i)} [∀ i, SigmaFinite (μ₁ i)] [∀ i, SigmaFinite (μ₂ i)]
    (h : ∀ i, μ₁ i ≤ μ₂ i) : Measure.pi μ₁ ≤ Measure.pi μ₂ := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ₁ e).map_eq, ← (measurePreserving_piCongrLeft μ₂ e).map_eq]
  exact Measure.map_mono (pi_mono_fin fun j ↦ h (e j)) (by fun_prop)

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

private noncomputable abbrev rnReal (ν ν' : (n : ℕ) → Measure (Ω n)) (n : ℕ) (x : Ω n) : ℝ :=
  ((ν n).rnDeriv (ν' n) x).toReal
private noncomputable abbrev sqrtRn (ν ν' : (n : ℕ) → Measure (Ω n)) (n : ℕ) (x : Ω n) : ℝ :=
  Real.sqrt (rnReal ν ν' n x)
private noncomputable abbrev partialSqrtProd (ν ν' : (n : ℕ) → Measure (Ω n))
    (N : ℕ) (ω : ∀ n, Ω n) : ℝ := ∏ n ∈ Finset.range N, sqrtRn ν ν' n (ω n)

private lemma measurable_rnReal (ν ν' : (n : ℕ) → Measure (Ω n)) (n : ℕ) :
    Measurable (rnReal ν ν' n) := ((ν n).measurable_rnDeriv (ν' n)).ennreal_toReal
private lemma measurable_sqrtRn (ν ν' : (n : ℕ) → Measure (Ω n)) (n : ℕ) :
    Measurable (sqrtRn ν ν' n) := Real.continuous_sqrt.measurable.comp (measurable_rnReal ν ν' n)
private lemma measurable_partialSqrtProd (ν ν' : (n : ℕ) → Measure (Ω n)) (N : ℕ) :
    Measurable (partialSqrtProd ν ν' N) :=
  Finset.measurable_prod _ fun n _ ↦ (measurable_sqrtRn ν ν' n).comp (measurable_pi_apply n)
private lemma sq_sqrtRn (ν ν' : (n : ℕ) → Measure (Ω n)) (n : ℕ) (x : Ω n) :
    sqrtRn ν ν' n x ^ 2 = rnReal ν ν' n x := Real.sq_sqrt ENNReal.toReal_nonneg
private lemma sq_partialSqrtProd (ν ν' : (n : ℕ) → Measure (Ω n)) (N : ℕ) (ω : ∀ n, Ω n) :
    partialSqrtProd ν ν' N ω ^ 2 = ∏ n ∈ Finset.range N, rnReal ν ν' n (ω n) := by
  simp_rw [partialSqrtProd, ← Finset.prod_pow, sq_sqrtRn]

private lemma isFiniteMeasure_withDensity_rnDeriv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] : IsFiniteMeasure (ν.withDensity (μ.rnDeriv ν)) :=
  isFiniteMeasure_withDensity
    ((Measure.lintegral_rnDeriv_le (μ := μ) (ν := ν)).trans_lt (measure_lt_top μ univ)).ne

private lemma integral_rnReal_le_one (ν ν' : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν n)] (n : ℕ) :
    ∫ x, rnReal ν ν' n x ∂ν' n ≤ 1 := by
  rw [integral_toReal ((ν n).measurable_rnDeriv (ν' n)).aemeasurable
    (Measure.rnDeriv_lt_top (ν n) (ν' n))]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using (Measure.lintegral_rnDeriv_le (μ := ν n) (ν := ν' n)))

private lemma sq_hellingerAffinity_le_integral_rnReal (ν ν' : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν n)] [∀ n, IsProbabilityMeasure (ν' n)] (n : ℕ) :
    hellingerAffinity (ν n) (ν' n) ^ 2 ≤ ∫ x, rnReal ν ν' n x ∂ν' n := by
  set c := hellingerAffinity (ν n) (ν' n)
  have hf_int : Integrable (sqrtRn ν ν' n) (ν' n) := integrable_sqrt_toReal_rnDeriv (ν n) (ν' n)
  have hf2_int : Integrable (rnReal ν ν' n) (ν' n) := Measure.integrable_toReal_rnDeriv
  have hsub_int : Integrable (fun x ↦ rnReal ν ν' n x - 2 * c * sqrtRn ν ν' n x) (ν' n) :=
    hf2_int.sub (hf_int.const_mul (2 * c))
  have hnonneg : 0 ≤ ∫ x, (sqrtRn ν ν' n x - c) ^ 2 ∂ν' n := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : (fun x ↦ (sqrtRn ν ν' n x - c) ^ 2) =
      fun x ↦ (rnReal ν ν' n x - 2 * c * sqrtRn ν ν' n x) + c ^ 2 := by
    ext x; rw [sub_sq, sq_sqrtRn]; ring
  rw [hexpand, integral_add hsub_int (integrable_const (c ^ 2)),
    integral_sub hf2_int (hf_int.const_mul (2 * c)), integral_const_mul,
    (hellingerAffinity_eq_integral_sqrt_rnDeriv (ν n) (ν' n)).symm,
    integral_const, probReal_univ, one_smul] at hnonneg
  linarith

private lemma integral_finset_prod_infinitePi {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] (s : Finset ℕ) {g : (n : ℕ) → Ω n → ℝ}
    (hg : ∀ n, Measurable (g n)) :
    ∫ ω, ∏ n ∈ s, g n (ω n) ∂Measure.infinitePi P = ∏ n ∈ s, ∫ x, g n x ∂P n := by
  have hind : iIndepFun (fun (i : s) (ω : ∀ n, Ω n) ↦ g i.1 (ω i.1)) (Measure.infinitePi P) :=
    (iIndepFun_infinitePi (P := P) hg).precomp Subtype.val_injective
  have hprod := hind.integral_fun_prod_eq_prod_integral fun i ↦
    ((hg i.1).comp (measurable_pi_apply i.1)).aestronglyMeasurable
  have hcoord : ∀ i : s, ∫ ω, g i.1 (ω i.1) ∂Measure.infinitePi P = ∫ x, g i.1 x ∂P i.1 :=
    fun i ↦ by
      rw [← integral_map (measurable_pi_apply i.1).aemeasurable (hg i.1).aestronglyMeasurable,
        Measure.infinitePi_map_eval]
  rw [← s.prod_coe_sort (fun n ↦ ∫ x, g n x ∂P n)]; simp_rw [← hcoord]; rw [← hprod]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (s.prod_coe_sort fun n ↦ g n (ω n)).symm)

private lemma integrable_finset_prod_infinitePi {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] (s : Finset ℕ) {g : (n : ℕ) → Ω n → ℝ}
    (hg : ∀ n, Measurable (g n)) (hg_int : ∀ n ∈ s, Integrable (g n) (P n)) :
    Integrable (fun ω ↦ ∏ n ∈ s, g n (ω n)) (Measure.infinitePi P) := by
  have hind := iIndepFun_infinitePi (P := P) hg
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j t hj ih =>
    simp only [Finset.prod_cons]
    have hj_int : Integrable (fun ω : ∀ n, Ω n ↦ g j (ω j)) (Measure.infinitePi P) :=
      (measurePreserving_eval_infinitePi P j).integrable_comp_of_integrable
        (hg_int j (Finset.mem_cons_self j t))
    have ht_int : Integrable (∏ n ∈ t, fun ω : ∀ k, Ω k ↦ g n (ω n)) (Measure.infinitePi P) :=
      (ih fun n hn ↦ hg_int n (Finset.mem_cons_of_mem hn)).congr
        (ae_of_all _ fun ω ↦ (Finset.prod_apply ω t fun n ω ↦ g n (ω n)).symm)
    exact ((hind.indepFun_finsetProd_of_notMem (fun n ↦ (hg n).comp (measurable_pi_apply n))
      hj).symm.integrable_mul hj_int ht_int).congr
        (ae_of_all _ fun ω ↦ by simp [Pi.mul_apply, Finset.prod_apply])

private lemma memLp_partialSqrtProd (ν ν' : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν n)] [∀ n, IsProbabilityMeasure (ν' n)] (N : ℕ) :
    MemLp (partialSqrtProd ν ν' N) 2 (Measure.infinitePi ν') := by
  rw [memLp_two_iff_integrable_sq (measurable_partialSqrtProd ν ν' N).aestronglyMeasurable]
  simp_rw [sq_partialSqrtProd]
  exact integrable_finset_prod_infinitePi (Finset.range N)
    (measurable_rnReal ν ν') fun n _ ↦ Measure.integrable_toReal_rnDeriv

private lemma norm_sq_Lp_two {X : Type*} [MeasurableSpace X] {μ : Measure X} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sq])

private lemma tendsto_setIntegral_sq_of_tendsto_Lp_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : ℕ → Lp ℝ 2 μ} {u_lim : Lp ℝ 2 μ}
    (hu : Tendsto u atTop (𝓝 u_lim)) {S : Set X} (hS : MeasurableSet S) :
    Tendsto (fun k ↦ ∫ x in S, (u k x) ^ 2 ∂μ) atTop (𝓝 (∫ x in S, (u_lim x) ^ 2 ∂μ)) := by
  have hSm : NullMeasurableSet S μ := hS.nullMeasurableSet
  let proj : Lp ℝ 2 μ → Lp ℝ 2 μ := fun v ↦ ((Lp.memLp v).indicator hSm).toLp (S.indicator v)
  have hproj_norm_sq : ∀ v : Lp ℝ 2 μ, ‖proj v‖ ^ 2 = ∫ x in S, (v x) ^ 2 ∂μ := fun v ↦ by
    rw [norm_sq_Lp_two, ← integral_indicator hS]
    refine integral_congr_ae ((MemLp.coeFn_toLp ((Lp.memLp v).indicator hSm)).mono fun x hx ↦ ?_)
    change (proj v x) ^ 2 = S.indicator (fun y ↦ (v y) ^ 2) x
    rw [show proj v x = S.indicator v x from hx]; by_cases hxS : x ∈ S <;> simp [hxS]
  have hproj_lip : ∀ v w : Lp ℝ 2 μ, ‖proj v - proj w‖ ≤ ‖v - w‖ := fun v w ↦ by
    have hsq : ‖proj v - proj w‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
      rw [norm_sq_Lp_two, norm_sq_Lp_two]
      refine integral_mono_ae (Lp.memLp (proj v - proj w)).integrable_sq
        (Lp.memLp (v - w)).integrable_sq ?_
      filter_upwards [Lp.coeFn_sub (proj v) (proj w), Lp.coeFn_sub v w,
        MemLp.coeFn_toLp ((Lp.memLp v).indicator hSm),
        MemLp.coeFn_toLp ((Lp.memLp w).indicator hSm)] with x h1 h2 hv hw
      rw [h1, h2, Pi.sub_apply, Pi.sub_apply,
        show proj v x = S.indicator v x from hv, show proj w x = S.indicator w x from hw]
      by_cases hxS : x ∈ S <;> simp [hxS, sq_nonneg]
    nlinarith [norm_nonneg (proj v - proj w), norm_nonneg (v - w)]
  have hproj_tendsto : Tendsto (fun k ↦ proj (u k)) atTop (𝓝 (proj u_lim)) := by
    rw [Metric.tendsto_nhds] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with k hk
    rw [dist_eq_norm] at hk ⊢; exact (hproj_lip (u k) u_lim).trans_lt hk
  simpa only [Function.comp_def, hproj_norm_sq] using
    (continuous_pow 2).continuousAt.tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hproj_tendsto)

private lemma l2_dist_sq_partialSqrtProd_le (ν ν' : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν n)] [∀ n, IsProbabilityMeasure (ν' n)]
    {p q : ℕ} (hpq : p ≤ q) :
    ∫ ω, (partialSqrtProd ν ν' q ω - partialSqrtProd ν ν' p ω) ^ 2 ∂Measure.infinitePi ν' ≤
      2 * (1 - ∏ n ∈ Finset.Ico p q, hellingerAffinity (ν n) (ν' n)) := by
  set P' := Measure.infinitePi ν'
  have hFp2 : Integrable (fun ω ↦ partialSqrtProd ν ν' p ω ^ 2) P' :=
    (memLp_partialSqrtProd ν ν' p).integrable_sq
  have hFq2 : Integrable (fun ω ↦ partialSqrtProd ν ν' q ω ^ 2) P' :=
    (memLp_partialSqrtProd ν ν' q).integrable_sq
  have hsum_int : Integrable
      (fun ω ↦ partialSqrtProd ν ν' q ω ^ 2 + partialSqrtProd ν ν' p ω ^ 2) P' := hFq2.add hFp2
  let g_mix : (n : ℕ) → Ω n → ℝ := fun n x ↦ if n < p then rnReal ν ν' n x else sqrtRn ν ν' n x
  have hg_meas : ∀ n, Measurable (g_mix n) := fun n ↦ by
    by_cases hn : n < p
    · simpa [g_mix, hn] using measurable_rnReal ν ν' n
    · simpa [g_mix, hn] using measurable_sqrtRn ν ν' n
  have hg_int : ∀ n ∈ Finset.range q, Integrable (g_mix n) (ν' n) := fun n _ ↦ by
    by_cases hn : n < p
    · simpa [g_mix, hn] using (Measure.integrable_toReal_rnDeriv (μ := ν n) (ν := ν' n))
    · simpa [g_mix, hn] using integrable_sqrt_toReal_rnDeriv (ν n) (ν' n)
  have hmix_eq : ∀ ω, partialSqrtProd ν ν' p ω * partialSqrtProd ν ν' q ω =
      ∏ n ∈ Finset.range q, g_mix n (ω n) := fun ω ↦ by
    rw [partialSqrtProd, partialSqrtProd,
      ← Finset.prod_range_mul_prod_Ico (fun n ↦ sqrtRn ν ν' n (ω n)) hpq,
      ← Finset.prod_range_mul_prod_Ico (fun n ↦ g_mix n (ω n)) hpq,
      ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    · exact Finset.prod_congr rfl fun n hn ↦ by simp [g_mix, Finset.mem_range.1 hn, ← sq]
    · exact Finset.prod_congr rfl fun n hn ↦ by simp [g_mix, not_lt.2 (Finset.mem_Ico.1 hn).1]
  have hmix_int : Integrable (fun ω ↦ partialSqrtProd ν ν' p ω * partialSqrtProd ν ν' q ω) P' := by
    simp_rw [hmix_eq]; exact integrable_finset_prod_infinitePi (Finset.range q) hg_meas hg_int
  have hexp : (fun ω ↦ (partialSqrtProd ν ν' q ω - partialSqrtProd ν ν' p ω) ^ 2) =
      fun ω ↦ (partialSqrtProd ν ν' q ω ^ 2 + partialSqrtProd ν ν' p ω ^ 2) -
        2 * (partialSqrtProd ν ν' p ω * partialSqrtProd ν ν' q ω) := by ext ω; ring
  rw [hexp, integral_sub hsum_int (hmix_int.const_mul 2), integral_add hFq2 hFp2,
    integral_const_mul]
  have hIp : ∫ ω, partialSqrtProd ν ν' p ω ^ 2 ∂P' =
      ∏ n ∈ Finset.range p, ∫ x, rnReal ν ν' n x ∂ν' n := by
    simp_rw [sq_partialSqrtProd]
    exact integral_finset_prod_infinitePi (Finset.range p) (measurable_rnReal ν ν')
  have hIq : ∫ ω, partialSqrtProd ν ν' q ω ^ 2 ∂P' =
      (∏ n ∈ Finset.range p, ∫ x, rnReal ν ν' n x ∂ν' n) *
        ∏ n ∈ Finset.Ico p q, ∫ x, rnReal ν ν' n x ∂ν' n := by
    simp_rw [sq_partialSqrtProd]
    rw [integral_finset_prod_infinitePi (Finset.range q) (measurable_rnReal ν ν'),
      ← Finset.prod_range_mul_prod_Ico _ hpq]
  have hImix : ∫ ω, partialSqrtProd ν ν' p ω * partialSqrtProd ν ν' q ω ∂P' =
      (∏ n ∈ Finset.range p, ∫ x, rnReal ν ν' n x ∂ν' n) *
        ∏ n ∈ Finset.Ico p q, hellingerAffinity (ν n) (ν' n) := by
    simp_rw [hmix_eq]
    rw [integral_finset_prod_infinitePi (Finset.range q) hg_meas,
      ← Finset.prod_range_mul_prod_Ico _ hpq]
    congr 1
    · exact Finset.prod_congr rfl fun n hn ↦ by simp [g_mix, Finset.mem_range.1 hn]
    · refine Finset.prod_congr rfl fun n hn ↦ ?_
      simp only [g_mix, not_lt.2 (Finset.mem_Ico.1 hn).1, ite_false]
      exact (hellingerAffinity_eq_integral_sqrt_rnDeriv (ν n) (ν' n)).symm
  rw [hIp, hIq, hImix]
  set Mp := ∏ n ∈ Finset.range p, ∫ x, rnReal ν ν' n x ∂ν' n
  set Mpq := ∏ n ∈ Finset.Ico p q, ∫ x, rnReal ν ν' n x ∂ν' n
  set Hpq := ∏ n ∈ Finset.Ico p q, hellingerAffinity (ν n) (ν' n)
  have hMp₁ : Mp ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      fun n _ ↦ integral_rnReal_le_one ν ν' n
  have hMpq₁ : Mpq ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      fun n _ ↦ integral_rnReal_le_one ν ν' n
  have hH_sq_le_M : Hpq ^ 2 ≤ Mpq := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
      fun n _ ↦ sq_hellingerAffinity_le_integral_rnReal ν ν' n
  nlinarith [mul_le_mul_of_nonneg_right hMp₁ (by nlinarith [sq_nonneg (1 - Hpq)] :
    0 ≤ Mpq + 1 - 2 * Hpq)]

private lemma cauchySeq_toLp_partialSqrtProd {ν ν' : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ν n)] [∀ n, IsProbabilityMeasure (ν' n)]
    (hpos : 0 < hellingerProd ν ν') :
    CauchySeq (fun N ↦ (memLp_partialSqrtProd ν ν' N).toLp (partialSqrtProd ν ν' N)) := by
  let u : ℕ → Lp ℝ 2 (Measure.infinitePi ν') :=
    fun N ↦ (memLp_partialSqrtProd ν ν' N).toLp (partialSqrtProd ν ν' N)
  let P_H : ℕ → ℝ := fun N ↦ ∏ n ∈ Finset.range N, hellingerAffinity (ν n) (ν' n)
  have hP_cauchy := Metric.cauchySeq_iff.1 (tendsto_finset_prod_hellingerAffinity ν ν').cauchySeq
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hP_cauchy (hellingerProd ν ν' * (ε ^ 2 / 2)) (by positivity)
  have hle_case : ∀ a b, N₀ ≤ a → a ≤ b → dist (u a) (u b) < ε := fun a b ha hab ↦ by
    rw [dist_eq_norm, norm_sub_rev]
    have hnorm_sq : ‖u b - u a‖ ^ 2 =
        ∫ ω, (partialSqrtProd ν ν' b ω - partialSqrtProd ν ν' a ω) ^ 2
          ∂Measure.infinitePi ν' := by
      rw [norm_sq_Lp_two]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u b) (u a),
        MemLp.coeFn_toLp (memLp_partialSqrtProd ν ν' b),
        MemLp.coeFn_toLp (memLp_partialSqrtProd ν ν' a)] with ω hsub hb ha'
      rw [hsub, Pi.sub_apply, show u b ω = partialSqrtProd ν ν' b ω from hb,
        show u a ω = partialSqrtProd ν ν' a ω from ha']
    have hprod_split : P_H b = P_H a * ∏ n ∈ Finset.Ico a b, hellingerAffinity (ν n) (ν' n) :=
      (Finset.prod_range_mul_prod_Ico _ hab).symm
    have hIco_le_one : ∏ n ∈ Finset.Ico a b, hellingerAffinity (ν n) (ν' n) ≤ 1 :=
      Finset.prod_le_one₀ (fun n _ ↦ hellingerAffinity_nonneg _ _)
        fun n _ ↦ hellingerAffinity_le_one (ν n) (ν' n)
    have hdiff_ge : hellingerProd ν ν' *
        (1 - ∏ n ∈ Finset.Ico a b, hellingerAffinity (ν n) (ν' n)) ≤ P_H a - P_H b := by
      calc hellingerProd ν ν' * (1 - ∏ n ∈ Finset.Ico a b, hellingerAffinity (ν n) (ν' n))
          ≤ P_H a * (1 - ∏ n ∈ Finset.Ico a b, hellingerAffinity (ν n) (ν' n)) :=
            mul_le_mul_of_nonneg_right (hellingerProd_le_finset_prod ν ν' a)
              (sub_nonneg.2 hIco_le_one)
        _ = P_H a - P_H b := by rw [hprod_split]; ring
    have hd := hN₀ a ha b (ha.trans hab)
    rw [Real.dist_eq] at hd
    have h1_sub_lt : 1 - ∏ n ∈ Finset.Ico a b, hellingerAffinity (ν n) (ν' n) < ε ^ 2 / 2 :=
      lt_of_mul_lt_mul_left (hdiff_ge.trans_lt ((le_abs_self _).trans_lt hd)) hpos.le
    nlinarith [norm_nonneg (u b - u a), hnorm_sq ▸ l2_dist_sq_partialSqrtProd_le ν ν' hab]
  refine ⟨N₀, fun p hp q hq ↦ ?_⟩
  rcases le_total p q with hpq | hqp
  · exact hle_case p q hp hpq
  · rw [dist_comm]; exact hle_case q p hq hqp

private lemma cylinder_setIntegral_partialSqrtProd_sq (ν ν' : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν' n)]
    {N k : ℕ} (hNk : N ≤ k) {T : Set (∀ i : Finset.range N, Ω i)} (hT : MeasurableSet T) :
    ∫ ω in cylinder (Finset.range N) T, partialSqrtProd ν ν' k ω ^ 2 ∂Measure.infinitePi ν' =
      (∫ y in T, (∏ i : Finset.range N, rnReal ν ν' i.1 (y i))
        ∂Measure.pi (fun i : Finset.range N ↦ ν' i.1)) *
      (∏ n ∈ Finset.Ico N k, ∫ x, rnReal ν ν' n x ∂ν' n) := by
  set P' := Measure.infinitePi ν'
  let J := Finset.range N; let J' := Finset.Ico N k
  have hdisj_set : Disjoint (J : Set ℕ) (J' : Set ℕ) :=
    Set.disjoint_left.2 fun x hx₁ hx₂ ↦ (Finset.mem_Ico.1 hx₂).1.not_gt (Finset.mem_range.1 hx₁)
  have hind : IndepFun J.restrict J'.restrict P' :=
    TauCeti.Probability.indepFun_domRestrict_infinitePi ν' hdisj_set
  let φ : (∀ i : J, Ω i.1) → ℝ := T.indicator fun y ↦ ∏ i : J, rnReal ν ν' i.1 (y i)
  let ψ : (∀ i : J', Ω i.1) → ℝ := fun z ↦ ∏ i : J', rnReal ν ν' i.1 (z i)
  have hφ_meas : Measurable φ := (Finset.measurable_prod _ fun i _ ↦
    (measurable_rnReal ν ν' i.1).comp (measurable_pi_apply i)).indicator hT
  have hψ_meas : Measurable ψ :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_rnReal ν ν' i.1).comp (measurable_pi_apply i)
  have hind_eq : ∀ ω : ∀ n, Ω n,
      (cylinder J T).indicator (fun ω ↦ partialSqrtProd ν ν' k ω ^ 2) ω =
        φ (J.restrict ω) * ψ (J'.restrict ω) := fun ω ↦ by
    have hprod_split : partialSqrtProd ν ν' k ω ^ 2 =
        (∏ i : J, rnReal ν ν' i.1 (ω i.1)) * (∏ i : J', rnReal ν ν' i.1 (ω i.1)) := by
      rw [sq_partialSqrtProd, ← Finset.prod_range_mul_prod_Ico _ hNk,
        J.prod_coe_sort (fun n ↦ rnReal ν ν' n (ω n)),
        J'.prod_coe_sort (fun n ↦ rnReal ν ν' n (ω n))]
    by_cases hω : ω ∈ cylinder J T
    · have hω' : J.restrict ω ∈ T := hω
      rw [indicator_of_mem hω, hprod_split]; dsimp only [φ, ψ]; rw [indicator_of_mem hω']; rfl
    · have hω' : J.restrict ω ∉ T := hω
      rw [indicator_of_notMem hω]; dsimp only [φ]; rw [indicator_of_notMem hω', zero_mul]
  rw [← integral_indicator hT.cylinder, integral_congr_ae (ae_of_all _ hind_eq),
    hind.integral_fun_comp_mul_comp (Finset.measurable_restrict J).aemeasurable
      (Finset.measurable_restrict J').aemeasurable
      hφ_meas.aestronglyMeasurable hψ_meas.aestronglyMeasurable]
  congr 1
  · rw [integral_restrict_infinitePi ν' hφ_meas.aestronglyMeasurable, integral_indicator hT]
  · have hψ_apply : ∀ ω : ∀ n, Ω n, ψ (J'.restrict ω) = ∏ n ∈ J', rnReal ν ν' n (ω n) :=
      fun ω ↦ J'.prod_coe_sort (fun n ↦ rnReal ν ν' n (ω n))
    simp_rw [hψ_apply]; exact integral_finset_prod_infinitePi J' (measurable_rnReal ν ν')

private lemma ae_prod_rnDeriv_eq_ofReal (ν ν' : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν n)] [∀ n, IsProbabilityMeasure (ν' n)] (I : Finset ℕ) :
    ∀ᵐ y ∂Measure.pi (fun i : I ↦ ν' i.1), ∏ i : I, (ν i.1).rnDeriv (ν' i.1) (y i) =
      ENNReal.ofReal (∏ i : I, rnReal ν ν' i.1 (y i)) := by
  filter_upwards [Filter.eventually_all.2 fun i : I ↦
    (Measure.quasiMeasurePreserving_eval (fun j : I ↦ ν' j.1) i).ae
      (Measure.rnDeriv_ne_top (ν i.1) (ν' i.1))] with y hy
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
  exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (hy i)).symm

private lemma ofReal_setIntegral_prod_rnReal_eq_withDensity (ν ν' : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ν n)] [∀ n, IsProbabilityMeasure (ν' n)]
    (N : ℕ) {T : Set (∀ i : Finset.range N, Ω i)} (hT : MeasurableSet T) :
    ENNReal.ofReal (∫ y in T, (∏ i : Finset.range N, rnReal ν ν' i.1 (y i))
        ∂Measure.pi (fun i : Finset.range N ↦ ν' i.1)) =
      (Measure.pi fun i : Finset.range N ↦
        (ν' i.1).withDensity ((ν i.1).rnDeriv (ν' i.1))) T := by
  let J := Finset.range N
  have hprod_int : Integrable (fun y : ∀ i : J, Ω i.1 ↦ ∏ i : J, rnReal ν ν' i.1 (y i))
      (Measure.pi fun i : J ↦ ν' i.1) :=
    Integrable.fintype_prod_dep fun _ ↦ Measure.integrable_toReal_rnDeriv
  have _ : ∀ i : J, IsFiniteMeasure ((ν' i.1).withDensity ((ν i.1).rnDeriv (ν' i.1))) :=
    fun i ↦ isFiniteMeasure_withDensity_rnDeriv (ν i.1) (ν' i.1)
  rw [TauCeti.pi_withDensity (fun i : J ↦ ν' i.1) (fun i ↦ (ν i.1).measurable_rnDeriv (ν' i.1)),
    withDensity_apply _ hT, ofReal_integral_eq_lintegral_ofReal hprod_int.integrableOn
      (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
  exact setLIntegral_congr_fun_ae hT
    ((ae_prod_rnDeriv_eq_ofReal ν ν' J).mono fun _ hy _ ↦ hy.symm)

private lemma exists_cylinder_range_eq {C : Set (∀ n, Ω n)} (hC : C ∈ measurableCylinders Ω) :
    ∃ (N : ℕ) (T : Set (∀ i : Finset.range N, Ω i.1)),
      MeasurableSet T ∧ C = cylinder (Finset.range N) T := by
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  have hIN : I ⊆ Finset.range (I.sup id + 1) := fun i hi ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  refine ⟨I.sup id + 1, Finset.restrict₂ hIN ⁻¹' S,
    hS.preimage (Finset.measurable_restrict₂ hIN), ?_⟩
  ext ω; simp [cylinder, Finset.restrict_def, Finset.restrict₂_def]

private lemma exists_limiting_density_infinitePi {ν ν' : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ν n)] [∀ n, IsProbabilityMeasure (ν' n)]
    (hpos : 0 < hellingerProd ν ν') :
    ∃ g : (∀ n, Ω n) → ℝ, Integrable (fun ω ↦ g ω ^ 2) (Measure.infinitePi ν') ∧
      hellingerProd ν ν' ^ 2 ≤ ∫ ω, g ω ^ 2 ∂Measure.infinitePi ν' ∧
      (∀ B, MeasurableSet B → (Measure.infinitePi ν').withDensity
        (fun ω ↦ ENNReal.ofReal (g ω ^ 2)) B ≤ Measure.infinitePi ν B) ∧
      ((∀ n, ν n ≪ ν' n) → Measure.infinitePi ν =
        (Measure.infinitePi ν').withDensity (fun ω ↦ ENNReal.ofReal (g ω ^ 2))) := by
  set P := Measure.infinitePi ν; set P' := Measure.infinitePi ν'
  let u : ℕ → Lp ℝ 2 P' :=
    fun N ↦ (memLp_partialSqrtProd ν ν' N).toLp (partialSqrtProd ν ν' N)
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_toLp_partialSqrtProd hpos)
  have hg2_int : Integrable (fun ω ↦ (u_lim ω) ^ 2) P' := (Lp.memLp u_lim).integrable_sq
  set μ_F : Measure (∀ n, Ω n) := P'.withDensity (fun ω ↦ ENNReal.ofReal ((u_lim ω) ^ 2))
  have _ : IsFiniteMeasure μ_F := isFiniteMeasure_withDensity_ofReal hg2_int.2
  have hu_sq_ae : ∀ k, (fun ω ↦ (u k ω) ^ 2) =ᵐ[P'] fun ω ↦ partialSqrtProd ν ν' k ω ^ 2 :=
    fun k ↦ (MemLp.coeFn_toLp (memLp_partialSqrtProd ν ν' k)).mono fun ω h ↦ by
      change (u k ω) ^ 2 = partialSqrtProd ν ν' k ω ^ 2
      rw [show u k ω = partialSqrtProd ν ν' k ω from h]
  have hlow_univ : hellingerProd ν ν' ^ 2 ≤ ∫ ω, (u_lim ω) ^ 2 ∂P' := by
    have htend := tendsto_setIntegral_sq_of_tendsto_Lp_two hu_lim MeasurableSet.univ
    simp only [Measure.restrict_univ] at htend
    refine ge_of_tendsto' htend fun k ↦ ?_
    rw [integral_congr_ae (hu_sq_ae k)]
    simp_rw [sq_partialSqrtProd]
    rw [integral_finset_prod_infinitePi (Finset.range k) (measurable_rnReal ν ν')]
    calc hellingerProd ν ν' ^ 2
        ≤ (∏ n ∈ Finset.range k, hellingerAffinity (ν n) (ν' n)) ^ 2 :=
          pow_le_pow_left₀ (hellingerProd_nonneg ν ν') (hellingerProd_le_finset_prod ν ν' k) 2
      _ = ∏ n ∈ Finset.range k, hellingerAffinity (ν n) (ν' n) ^ 2 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ n ∈ Finset.range k, ∫ x, rnReal ν ν' n x ∂ν' n :=
          Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
            fun n _ ↦ sq_hellingerAffinity_le_integral_rnReal ν ν' n
  have hcyl_lim : ∀ (N : ℕ) {T : Set (∀ i : Finset.range N, Ω i.1)}, MeasurableSet T →
      Tendsto (fun m : ℕ ↦
        (∫ y in T, (∏ i : Finset.range N, rnReal ν ν' i.1 (y i))
          ∂Measure.pi (fun i : Finset.range N ↦ ν' i.1)) *
        ∏ n ∈ Finset.Ico N (m + N), ∫ x, rnReal ν ν' n x ∂ν' n) atTop
        (𝓝 (∫ ω in cylinder (Finset.range N) T, (u_lim ω) ^ 2 ∂P')) := fun N T hT ↦ by
    refine ((tendsto_setIntegral_sq_of_tendsto_Lp_two hu_lim hT.cylinder).comp
      (tendsto_add_atTop_nat N)).congr' (Eventually.of_forall fun m ↦ ?_)
    simp only [Function.comp_def]
    rw [setIntegral_congr_ae hT.cylinder ((hu_sq_ae (m + N)).mono fun _ hx _ ↦ hx),
      cylinder_setIntegral_partialSqrtProd_sq ν ν' (Nat.le_add_left N m) hT]
  have hcyl_le : ∀ C ∈ measurableCylinders Ω, μ_F C ≤ P C := fun C hC ↦ by
    obtain ⟨N, T, hT, rfl⟩ := exists_cylinder_range_eq hC
    rw [withDensity_apply _ hT.cylinder,
      ← ofReal_integral_eq_lintegral_ofReal hg2_int.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hlim_le := le_of_tendsto (hcyl_lim N hT) (Eventually.of_forall fun m ↦
      mul_le_of_le_one_right
        (integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.prod_le_one₀ (fun _ _ ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
          fun n _ ↦ integral_rnReal_le_one ν ν' n))
    refine (ENNReal.ofReal_le_ofReal hlim_le).trans ?_
    rw [ofReal_setIntegral_prod_rnReal_eq_withDensity ν ν' N hT, Measure.infinitePi_cylinder ν hT]
    have _ : ∀ i : Finset.range N,
        IsFiniteMeasure ((ν' i.1).withDensity ((ν i.1).rnDeriv (ν' i.1))) :=
      fun i ↦ isFiniteMeasure_withDensity_rnDeriv (ν i.1) (ν' i.1)
    exact pi_mono (fun i : Finset.range N ↦ Measure.withDensity_rnDeriv_le (ν i.1) (ν' i.1)) T
  have hle_all : ∀ B, MeasurableSet B → μ_F B ≤ P B := fun B hB ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨C, hC_mem, hCB⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := μ_F + P) isSetRing_measurableCylinders
      ⟨{univ}, countable_singleton _, singleton_subset_iff.2 (univ_mem_measurableCylinders Ω),
        by simp⟩
      generateFrom_measurableCylinders.symm hB (ENNReal.coe_pos.2 hε)
    have hB_le : μ_F B ≤ μ_F C + μ_F (C ∆ B) :=
      (measure_mono (by grind : B ⊆ C ∪ (C ∆ B))).trans (measure_union_le _ _)
    have hC_le : P C ≤ P B + P (C ∆ B) :=
      (measure_mono (by grind : C ⊆ B ∪ (C ∆ B))).trans (measure_union_le _ _)
    calc μ_F B ≤ μ_F C + μ_F (C ∆ B) := hB_le
      _ ≤ P C + μ_F (C ∆ B) := add_le_add (hcyl_le C hC_mem) le_rfl
      _ ≤ (P B + P (C ∆ B)) + μ_F (C ∆ B) := add_le_add hC_le le_rfl
      _ = P B + (μ_F + P) (C ∆ B) := by rw [_root_.add_apply]; ring
      _ ≤ P B + ε := add_le_add le_rfl hCB.le
  have heq_ac : (∀ n, ν n ≪ ν' n) → P = μ_F := fun hac ↦ by
    have hm1 : ∀ n, ∫ x, rnReal ν ν' n x ∂ν' n = 1 := fun n ↦ by
      rw [Measure.integral_toReal_rnDeriv (hac n), probReal_univ]
    have hcyl_eq : ∀ C ∈ measurableCylinders Ω, P C = μ_F C := fun C hC ↦ by
      obtain ⟨N, T, hT, rfl⟩ := exists_cylinder_range_eq hC
      rw [withDensity_apply _ hT.cylinder, ← ofReal_integral_eq_lintegral_ofReal
        hg2_int.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)]
      have hlim_eq := tendsto_nhds_unique (hcyl_lim N hT) ((tendsto_const_nhds
        (x := ∫ y in T, (∏ i : Finset.range N, rnReal ν ν' i.1 (y i))
          ∂Measure.pi (fun i : Finset.range N ↦ ν' i.1))).congr'
        (Eventually.of_forall fun m ↦ by simp [hm1]))
      have hpi : (fun i : Finset.range N ↦ ν i.1) =
          fun (i : Finset.range N) ↦ (ν' i.1).withDensity ((ν i.1).rnDeriv (ν' i.1)) :=
        funext fun i ↦ (Measure.withDensity_rnDeriv_eq (ν i.1) (ν' i.1) (hac i.1)).symm
      rw [hlim_eq, ofReal_setIntegral_prod_rnReal_eq_withDensity ν ν' N hT,
        Measure.infinitePi_cylinder ν hT, hpi]
    have h_univ_eq : P univ = μ_F univ := hcyl_eq univ (univ_mem_measurableCylinders Ω)
    ext B hB
    refine MeasurableSpace.induction_on_inter generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders (by simp) hcyl_eq ?_ ?_ B hB
    · intro t ht h_eq
      rw [measure_compl ht (measure_ne_top P t), measure_compl ht (measure_ne_top μ_F t),
        h_univ_eq, h_eq]
    · intro f hdisj hf_meas hf_eq
      rw [measure_iUnion hdisj hf_meas, measure_iUnion hdisj hf_meas]; exact tsum_congr hf_eq
  exact ⟨u_lim, hg2_int, hlow_univ, hle_all, heq_ac⟩

private lemma mutuallySingular_infinitePi_of_hellingerProd_eq_zero
    {ν ν' : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ν n)] [∀ n, IsProbabilityMeasure (ν' n)]
    (hzero : hellingerProd ν ν' = 0) :
    Measure.infinitePi ν ⟂ₘ Measure.infinitePi ν' := by
  set P := Measure.infinitePi ν; set P' := Measure.infinitePi ν'
  suffices hinf : (P' ⊓ P) univ = 0 by
    rw [Measure.MutuallySingular.comm, Measure.mutuallySingular_iff_disjoint, disjoint_iff]
    exact Measure.measure_univ_eq_zero.1 hinf
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le; rw [zero_add]
  have hε_real : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.2 hε)
  have htend := hzero ▸ tendsto_finset_prod_hellingerAffinity ν ν'
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend ((ε : ℝ) / 2) hε_real
  have hN_lt : ∏ n ∈ Finset.range N, hellingerAffinity (ν n) (ν' n) < (ε : ℝ) / 2 := by
    have h1 := hN N le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.prod_nonneg fun n _ ↦ hellingerAffinity_nonneg _ _)] at h1
  let I := Finset.range N; let hs := fun n ↦ Measure.mutuallySingular_singularPart (ν n) (ν' n)
  let B : (n : ℕ) → Set (Ω n) := fun n ↦ (hs n).nullSet
  let E : Set (∀ n, Ω n) := {ω | 1 ≤ partialSqrtProd ν ν' N ω} ∪ ⋃ n ∈ I, {ω | ω n ∉ B n}
  have hIF_eq : ∫ ω, partialSqrtProd ν ν' N ω ∂P' = ∏ n ∈ I, hellingerAffinity (ν n) (ν' n) := by
    dsimp only [partialSqrtProd]; rw [integral_finset_prod_infinitePi I (measurable_sqrtRn ν ν')]
    exact Finset.prod_congr rfl fun n _ ↦
      (hellingerAffinity_eq_integral_sqrt_rnDeriv (ν n) (ν' n)).symm
  have hF_int : Integrable (partialSqrtProd ν ν' N) P' :=
    integrable_finset_prod_infinitePi I (measurable_sqrtRn ν ν')
      fun n _ ↦ integrable_sqrt_toReal_rnDeriv (ν n) (ν' n)
  have hP'_null : P' (⋃ n ∈ I, {ω : ∀ k, Ω k | ω n ∉ B n}) = 0 := by
    refine le_antisymm ((measure_biUnion_finset_le I _).trans_eq
      (Finset.sum_eq_zero fun n _ ↦ ?_)) zero_le
    rw [show {ω : ∀ k, Ω k | ω n ∉ B n} = (Function.eval n) ⁻¹' (B n)ᶜ from rfl,
      ← Measure.map_apply (measurable_pi_apply n) (hs n).measurableSet_nullSet.compl,
      Measure.infinitePi_map_eval]
    exact (hs n).measure_compl_nullSet
  have hF_ge_meas : MeasurableSet {ω | 1 ≤ partialSqrtProd ν ν' N ω} :=
    measurableSet_le measurable_const (measurable_partialSqrtProd ν ν' N)
  have hP'_E : P' E ≤ ENNReal.ofReal ((ε : ℝ) / 2) := by
    have hmarkov : P'.real {ω | 1 ≤ partialSqrtProd ν ν' N ω} ≤
        ∫ ω, partialSqrtProd ν ν' N ω ∂P' :=
      (by simp : P'.real {ω | 1 ≤ partialSqrtProd ν ν' N ω} =
          ∫ _ in {ω | 1 ≤ partialSqrtProd ν ν' N ω}, (1 : ℝ) ∂P').trans_le
        ((setIntegral_mono_on (integrableOn_const (hs := by finiteness)) hF_int.integrableOn
          hF_ge_meas fun _ hω ↦ hω).trans (setIntegral_le_integral hF_int
          (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)))
    refine ((measure_union_le _ _).trans_eq (by rw [hP'_null, add_zero])).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top P' _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (hmarkov.trans (hIF_eq.trans_lt hN_lt).le)
  let g_I : (∀ i : I, Ω i.1) → ℝ := fun y ↦ ∏ i : I, sqrtRn ν ν' i.1 (y i)
  have hg_I_meas : Measurable g_I :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_sqrtRn ν ν' i.1).comp (measurable_pi_apply i)
  let T_I : Set (∀ i : I, Ω i.1) := {y | g_I y < 1} ∩ univ.pi fun i : I ↦ B i.1
  have hT_I_meas : MeasurableSet T_I := (measurableSet_lt hg_I_meas measurable_const).inter
    (MeasurableSet.univ_pi fun i ↦ (hs i.1).measurableSet_nullSet)
  have hEc_eq : Eᶜ = cylinder I T_I := by
    ext ω
    simp only [E, compl_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_le, mem_iUnion,
      exists_prop, not_exists, not_and, not_not, mem_cylinder, T_I, mem_univ_pi,
      Finset.restrict_def, g_I, partialSqrtProd, Subtype.forall]
    rw [I.prod_coe_sort (fun n ↦ sqrtRn ν ν' n (ω n))]
  have hrestrict_le : ∀ i : I,
      (ν i.1).restrict (B i.1) ≤ (ν' i.1).withDensity ((ν i.1).rnDeriv (ν' i.1)) := fun i ↦
    Measure.le_iff.2 fun S hS ↦ by
      rw [Measure.restrict_apply hS]
      conv_lhs => rw [(ν i.1).haveLebesgueDecomposition_add (ν' i.1)]
      rw [_root_.add_apply, measure_mono_null inter_subset_right (hs i.1).measure_nullSet, zero_add]
      exact measure_mono inter_subset_left
  have _ : ∀ i : I, IsFiniteMeasure ((ν' i.1).withDensity ((ν i.1).rnDeriv (ν' i.1))) :=
    fun i ↦ isFiniteMeasure_withDensity_rnDeriv (ν i.1) (ν' i.1)
  have hP_Ec : P Eᶜ ≤ ENNReal.ofReal ((ε : ℝ) / 2) := by
    rw [hEc_eq, Measure.infinitePi_cylinder ν hT_I_meas]; dsimp only [T_I]
    rw [← Measure.restrict_apply (measurableSet_lt hg_I_meas measurable_const),
      Measure.restrict_pi_pi]
    refine ((pi_mono hrestrict_le) {y | g_I y < 1}).trans ?_
    rw [TauCeti.pi_withDensity (fun i : I ↦ ν' i.1) (fun i ↦ (ν i.1).measurable_rnDeriv (ν' i.1)),
      withDensity_apply _ (measurableSet_lt hg_I_meas measurable_const)]
    set π' := Measure.pi (fun i : I ↦ ν' i.1)
    have hae_le : ∀ᵐ y ∂π'.restrict {y | g_I y < 1},
        ∏ i : I, (ν i.1).rnDeriv (ν' i.1) (y i) ≤ ENNReal.ofReal (g_I y) := by
      refine (ae_restrict_iff' (measurableSet_lt hg_I_meas measurable_const)).2 ?_
      filter_upwards [ae_prod_rnDeriv_eq_ofReal ν ν' I] with y hy (hy_lt : g_I y < 1)
      have hg_nn : 0 ≤ g_I y := Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      have hsq : g_I y ^ 2 = ∏ i : I, rnReal ν ν' i.1 (y i) := by
        simp_rw [g_I, ← Finset.prod_pow, sq_sqrtRn]
      rw [hy, ← hsq]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have hg_I_int : Integrable g_I π' :=
      Integrable.fintype_prod_dep fun i ↦ integrable_sqrt_toReal_rnDeriv (ν i.1) (ν' i.1)
    have hg_I_int_eq : ∫ y, g_I y ∂π' = ∫ ω, partialSqrtProd ν ν' N ω ∂P' := by
      rw [← integral_restrict_infinitePi ν' hg_I_meas.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ I.prod_coe_sort (fun n ↦ sqrtRn ν ν' n (ω n)))
    calc ∫⁻ y in {y | g_I y < 1}, (∏ i : I, (ν i.1).rnDeriv (ν' i.1) (y i)) ∂π'
        ≤ ENNReal.ofReal (∫ y, g_I y ∂π') :=
          ((lintegral_mono_ae hae_le).trans (setLIntegral_le_lintegral _ _)).trans_eq
            (ofReal_integral_eq_lintegral_ofReal hg_I_int
              (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).symm
      _ ≤ ENNReal.ofReal ((ε : ℝ) / 2) :=
          ENNReal.ofReal_le_ofReal ((hg_I_int_eq.trans hIF_eq).trans_lt hN_lt).le
  rw [Measure.inf_apply MeasurableSet.univ]
  refine (sInf_le (s := {m | ∃ t, m = P' (t ∩ univ) + P (tᶜ ∩ univ)}) ⟨E, rfl⟩).trans ?_
  rw [inter_univ, inter_univ]
  refine (add_le_add hP'_E hP_Ec).trans_eq ?_
  rw [← ENNReal.ofReal_add hε_real.le hε_real.le, add_halves, ENNReal.ofReal_coe_nnreal]

end KakutaniHelpers

/-! ### Kakutani's theorem and dichotomy for infinite product probability measures -/

section KakutaniTheorem

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ν ν' : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (ν n)] [∀ n, IsProbabilityMeasure (ν' n)]

/-- **One-sided Kakutani absolute continuity**: if $\prod_{n=0}^\infty H(\nu_n, \nu'_n) > 0$ and
$\nu_n \ll \nu'_n$ for every $n \in \mathbb{N}$, then the infinite product probability measure
`Measure.infinitePi ν` is absolutely continuous with respect to `Measure.infinitePi ν'`. -/
theorem absolutelyContinuous_infinitePi_of_hellingerProd_pos
    (hpos : 0 < hellingerProd ν ν') (hac : ∀ n, ν n ≪ ν' n) :
    Measure.infinitePi ν ≪ Measure.infinitePi ν' := by
  obtain ⟨g, _, _, _, heq⟩ := exists_limiting_density_infinitePi hpos
  rw [heq hac]; exact withDensity_absolutelyContinuous _ _

/-- **General Kakutani orthogonality criterion**: two infinite product probability measures
`Measure.infinitePi ν` and `Measure.infinitePi ν'` are mutually singular if and only if
$\prod_{n=0}^\infty H(\nu_n, \nu'_n) = 0$. -/
theorem mutuallySingular_infinitePi_iff_hellingerProd_eq_zero :
    Measure.infinitePi ν ⟂ₘ Measure.infinitePi ν' ↔ hellingerProd ν ν' = 0 := by
  refine ⟨fun hms ↦ ?_, mutuallySingular_infinitePi_of_hellingerProd_eq_zero⟩
  by_contra hne
  have hpos : 0 < hellingerProd ν ν' := lt_of_le_of_ne (hellingerProd_nonneg ν ν') (Ne.symm hne)
  obtain ⟨g, hg2_int, hlow, hle_P, _⟩ := exists_limiting_density_infinitePi hpos
  set μ_F := (Measure.infinitePi ν').withDensity (fun ω ↦ ENNReal.ofReal (g ω ^ 2))
  have hμ_ac_P : μ_F ≪ Measure.infinitePi ν :=
    Measure.absolutelyContinuous_of_le (Measure.le_iff.2 hle_P)
  have hμ_zero : μ_F = 0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    (withDensity_absolutelyContinuous _ _) (hms.mono_ac hμ_ac_P .rfl)
  have hμ_pos : 0 < μ_F univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg2_int (ae_of_all _ fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_pos]
    exact (sq_pos_of_pos hpos).trans_le hlow
  simp [hμ_zero] at hμ_pos

/-- **General Kakutani non-orthogonality criterion**: two infinite product probability measures
`Measure.infinitePi ν` and `Measure.infinitePi ν'` are non-orthogonal if and only if
$\prod_{n=0}^\infty H(\nu_n, \nu'_n) > 0$. -/
theorem not_mutuallySingular_infinitePi_iff_hellingerProd_pos :
    ¬ (Measure.infinitePi ν ⟂ₘ Measure.infinitePi ν') ↔ 0 < hellingerProd ν ν' := by
  rw [mutuallySingular_infinitePi_iff_hellingerProd_eq_zero]
  exact ⟨fun hne ↦ lt_of_le_of_ne (hellingerProd_nonneg ν ν') (Ne.symm hne), fun hpos ↦ hpos.ne'⟩

/-- **Kakutani's equivalence criterion**: when $\nu_n$ and $\nu'_n$ are mutually absolutely
continuous for every $n \in \mathbb{N}$, the infinite product probability measures
`Measure.infinitePi ν` and `Measure.infinitePi ν'` are mutually absolutely continuous if and only
if $\prod_{n=0}^\infty H(\nu_n, \nu'_n) > 0$. -/
theorem equivalent_infinitePi_iff_hellingerProd_pos
    (heq : ∀ n, ν n ≪ ν' n ∧ ν' n ≪ ν n) :
    (Measure.infinitePi ν ≪ Measure.infinitePi ν' ∧
      Measure.infinitePi ν' ≪ Measure.infinitePi ν) ↔ 0 < hellingerProd ν ν' := by
  refine ⟨fun ⟨hac, _⟩ ↦ not_mutuallySingular_infinitePi_iff_hellingerProd_pos.1 fun hms ↦
    NeZero.ne (Measure.infinitePi ν)
      (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hms),
    fun hpos ↦ ⟨absolutelyContinuous_infinitePi_of_hellingerProd_pos hpos fun n ↦ (heq n).1,
      absolutelyContinuous_infinitePi_of_hellingerProd_pos
        (hellingerProd_comm ν ν' ▸ hpos) fun n ↦ (heq n).2⟩⟩

/-- **Kakutani's dichotomy for product probability measures**: if $\nu_n$ and $\nu'_n$ are
mutually absolutely continuous for each $n \in \mathbb{N}$, then `Measure.infinitePi ν` and
`Measure.infinitePi ν'` are either mutually singular or mutually absolutely continuous, and
equivalence holds if and only if $\prod_{n=0}^\infty H(\nu_n, \nu'_n) > 0$. -/
theorem kakutani_dichotomy (heq : ∀ n, ν n ≪ ν' n ∧ ν' n ≪ ν n) :
    ((Measure.infinitePi ν ⟂ₘ Measure.infinitePi ν') ∨
      (Measure.infinitePi ν ≪ Measure.infinitePi ν' ∧
        Measure.infinitePi ν' ≪ Measure.infinitePi ν)) ∧
      ((Measure.infinitePi ν ≪ Measure.infinitePi ν' ∧
        Measure.infinitePi ν' ≪ Measure.infinitePi ν) ↔ 0 < hellingerProd ν ν') := by
  have hiff := equivalent_infinitePi_iff_hellingerProd_pos (ν := ν) (ν' := ν') heq
  refine ⟨?_, hiff⟩
  rcases (hellingerProd_nonneg ν ν').eq_or_lt with hzero | hpos
  · exact Or.inl (mutuallySingular_infinitePi_iff_hellingerProd_eq_zero.2 hzero.symm)
  · exact Or.inr (hiff.2 hpos)

end KakutaniTheorem

end Papers.arxiv_2312_13920
