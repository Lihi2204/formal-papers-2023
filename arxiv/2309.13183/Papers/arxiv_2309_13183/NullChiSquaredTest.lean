module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helder Rojas, Cirilo Alvarez, Nilton Rojas,
   "Statistical Hypothesis Testing for Information Value (IV)", arXiv:2309.13183,
   https://arxiv.org/abs/2309.13183. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.MultivariateSalicru
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2309_13183.Defs
public import Papers.arxiv_2309_13183.PlugInVarianceAndSimplex

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.ChiSquared.Quantile
import TauCeti.Probability.Distributions.ChiSquared.Support
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Independence.InfinitePi

/-!
# Repaired Unconditional Chi-Squared J-Divergence Test

This module proves the single-sample reduced multinomial CLT, SLLN, and quadratic Taylor expansion
for `jeffreysSimplexContrast`, then establishes the repaired unconditional $\chi^2_{r-1}$ two-sample
J-divergence test (`null_chiSquared_jDivergence_tendstoInDistribution`), asymptotic level-$\alpha$
calibration (`null_chiSquared_jDivergence_accept_prob_tendsto`,
`null_chiSquared_jDivergence_reject_prob_tendsto`), and alternative power consistency
(`alt_chiSquared_jDivergence_power_tendsto_one`) for `arXiv:2309.13183`.

## Main declarations

* `Papers.arxiv_2309_13183.tendstoInDistribution_sqrt_mul_dropLastSimplex`,
  `streamFreq_tendsto_ae`, `streamFreq_tendsto_prob`, `streamJeffreysDiv_tendsto_prob`,
  `tendsto_jeffreysSimplexContrast_quad`: single-sample multinomial CLT, empirical SLLN/probability
  limits, and second-order contrast expansion.
* `Papers.arxiv_2309_13183.null_chiSquared_jDivergence_tendstoInDistribution`: unconditional
  $\chi^2_{r-1}$ convergence under $H_0 : \mathbf{p} = \mathbf{q}$ with no sample-ratio
  condition (`2 ≤ r`).
* `Papers.arxiv_2309_13183.null_chiSquared_jDivergence_accept_prob_tendsto`,
  `Papers.arxiv_2309_13183.null_chiSquared_jDivergence_reject_prob_tendsto`: asymptotic
  acceptance (`→ 1 - α`) and rejection (`→ α`) calibration.
* `Papers.arxiv_2309_13183.alt_chiSquared_jDivergence_tendsto_one_of_threshold`,
  `Papers.arxiv_2309_13183.alt_chiSquared_jDivergence_power_tendsto_one`: consistency (`→ 1`)
  under any alternative `p ≠ q`.

## Source correspondence

* `sample.tex` lines 202–217 (repaired unconditional null test
  and power consistency replacing Corollary 1 and `\eqref{RC}`).

## Formalization Notes

* See `Papers/arxiv_2309_13183/NullDegeneracy.lean` for the disproofs of Corollary 1 and
  `\eqref{RC}` under $H_0 : \mathbf{p} = \mathbf{q}$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_13183

/-! ### 3. Empirical SLLN, single-sample multinomial CLT, and quadratic expansions -/

section AsymptoticPreliminaries

private noncomputable def obsDropLast {r : ℕ} (a : Fin r) : EuclideanSpace ℝ (Fin (r - 1)) :=
  WithLp.toLp 2 (fun k : Fin (r - 1) ↦ if a = Fin.castLE (Nat.sub_le r 1) k then (1 : ℝ) else 0)

private lemma integral_obsDropLast_categorical {r : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    ∫ x : ℕ → Fin r, obsDropLast (x 0)
        ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p) =
      dropLastSimplex p := by
  let P := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  have hm0 : AEMeasurable (fun x : ℕ → Fin r ↦ x 0) P := (measurable_pi_apply 0).aemeasurable
  have hint : AEStronglyMeasurable (obsDropLast : Fin r → EuclideanSpace ℝ (Fin (r - 1)))
      (P.map (fun x : ℕ → Fin r ↦ x 0)) := (measurable_of_finite _).aestronglyMeasurable
  rw [← integral_map hm0 hint, Measure.infinitePi_map_eval,
    TauCeti.Probability.integral_categoricalMeasure]
  ext k
  have hof_sum : ∀ s : Finset (Fin r),
      (∑ a ∈ s, (p.weights a : ℝ) • obsDropLast a).ofLp k =
      ∑ a ∈ s, (p.weights a : ℝ) * (obsDropLast a).ofLp k := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  change (∑ a : Fin r, (p.weights a : ℝ) • obsDropLast a).ofLp k = (dropLastSimplex p).ofLp k
  rw [hof_sum]
  simp only [obsDropLast, dropLastSimplex_apply]
  rw [Finset.sum_eq_single (Fin.castLE (Nat.sub_le r 1) k)]
  · simp
  · intro a _ ha; simp [ha]
  · intro hk; exact absurd (Finset.mem_univ _) hk

private lemma covMatrix_obsDropLast {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    TauCeti.covMatrix ((Measure.infinitePi fun _ : ℕ ↦
        TauCeti.Probability.categoricalMeasure p).map (fun x : ℕ → Fin r ↦ obsDropLast (x 0))) =
      multinomialTruncCov p := by
  let P := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let μ := TauCeti.Probability.categoricalMeasure p
  ext a b
  rw [TauCeti.covMatrix_apply]
  have hmap_eq : P.map (fun x : ℕ → Fin r ↦ obsDropLast (x 0)) = μ.map obsDropLast := by
    have h := (Measure.map_map (measurable_of_finite obsDropLast)
      (measurable_pi_apply 0) (μ := P)).symm
    rw [Measure.infinitePi_map_eval] at h
    exact h
  rw [hmap_eq]
  let fa : Fin r → ℝ := fun i ↦ if i = Fin.castLE (Nat.sub_le r 1) a then 1 else 0
  let fb : Fin r → ℝ := fun i ↦ if i = Fin.castLE (Nat.sub_le r 1) b then 1 else 0
  have hcov : cov[fun z : EuclideanSpace ℝ (Fin (r - 1)) ↦ z a,
      fun z : EuclideanSpace ℝ (Fin (r - 1)) ↦ z b; μ.map obsDropLast] = cov[fa, fb; μ] := by
    simp only [covariance]
    have hm1 : AEMeasurable (obsDropLast : Fin r → EuclideanSpace ℝ (Fin (r - 1))) μ :=
      (measurable_of_finite _).aemeasurable
    have h_a : ∫ z : EuclideanSpace ℝ (Fin (r - 1)), z a ∂(μ.map obsDropLast) = ∫ i, fa i ∂μ :=
      integral_map hm1 (by fun_prop)
    have h_b : ∫ z : EuclideanSpace ℝ (Fin (r - 1)), z b ∂(μ.map obsDropLast) = ∫ i, fb i ∂μ :=
      integral_map hm1 (by fun_prop)
    rw [h_a, h_b]
    exact integral_map hm1 (by fun_prop)
  have hfa : ∫ i, fa i ∂μ = (p.weights (Fin.castLE (Nat.sub_le r 1) a) : ℝ) := by
    rw [TauCeti.Probability.integral_categoricalMeasure]; simp [fa, smul_eq_mul]
  have hfb : ∫ i, fb i ∂μ = (p.weights (Fin.castLE (Nat.sub_le r 1) b) : ℝ) := by
    rw [TauCeti.Probability.integral_categoricalMeasure]; simp [fb, smul_eq_mul]
  have hfab : ∫ i, fa i * fb i ∂μ =
      if a = b then (p.weights (Fin.castLE (Nat.sub_le r 1) a) : ℝ) else 0 := by
    rw [TauCeti.Probability.integral_categoricalMeasure]
    simp only [fa, fb, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, Finset.sum_eq_single (Fin.castLE (Nat.sub_le r 1) a)]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hab]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hia : i = Fin.castLE (Nat.sub_le r 1) a
      · have hib : i ≠ Fin.castLE (Nat.sub_le r 1) b := fun h ↦ hab (Fin.ext (by
          have := congrArg Fin.val (hia.symm.trans h); simpa using this))
        rw [ite_eq_left hia, ite_eq_right hib]; simp
      · simp [hia]
  have hcov_sub : cov[fa, fb; μ] = ∫ i, fa i * fb i ∂μ - (∫ i, fa i ∂μ) * (∫ i, fb i ∂μ) := by
    simp only [covariance]
    have hpt : ∀ i : Fin r, (fa i - ∫ j, fa j ∂μ) * (fb i - ∫ j, fb j ∂μ) =
        fa i * fb i - (∫ j, fb j ∂μ) * fa i - (∫ j, fa j ∂μ) * fb i +
          (∫ j, fa j ∂μ) * (∫ j, fb j ∂μ) := fun i ↦ by ring
    simp_rw [hpt]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  rw [hcov, hcov_sub, hfab, hfa, hfb, multinomialTruncCov_def]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

private lemma sum_obsDropLast_eq {r : ℕ} {n : ℕ} (hn : 0 < n) (x : ℕ → Fin r)
    (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    (√(n : ℝ))⁻¹ • (∑ i ∈ Finset.range n, obsDropLast (x i) -
        (n : ℝ) • dropLastSimplex p) =
      √(n : ℝ) • (dropLastSimplex (streamSimplex n hn x) - dropLastSimplex p) := by
  ext k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hof : ∀ s : Finset ℕ, (∑ i ∈ s, obsDropLast (x i)).ofLp k =
      ∑ i ∈ s, (obsDropLast (x i)).ofLp k := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  change (√(n : ℝ))⁻¹ * ((∑ i ∈ Finset.range n, obsDropLast (x i)).ofLp k -
      (n : ℝ) * (dropLastSimplex p).ofLp k) =
    √(n : ℝ) * ((dropLastSimplex (streamSimplex n hn x)).ofLp k - (dropLastSimplex p).ofLp k)
  rw [hof]
  simp only [obsDropLast, dropLastSimplex_apply, coe_weights_streamSimplex, streamFreq_def,
    streamCount_eq_sum_ite, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  field_simp [hsqrt_pos.ne', hn_pos.ne']
  rw [Real.sq_sqrt hn_pos.le]

/-- Single-sample multivariate central limit theorem for `dropLastSimplex (streamSimplex n x)`
under the i.i.d. product measure `Measure.infinitePi (fun _ ↦ categoricalMeasure p)`. -/
theorem tendstoInDistribution_sqrt_mul_dropLastSimplex {r : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → Fin r) ↦
        if hn : 0 < n then
          √(n : ℝ) • (dropLastSimplex (streamSimplex n hn x) - dropLastSimplex p)
        else 0)
      atTop (id : EuclideanSpace ℝ (Fin (r - 1)) → EuclideanSpace ℝ (Fin (r - 1)))
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)
      (multivariateGaussian 0 (multinomialTruncCov p)) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let X : ℕ → (ℕ → Fin r) → EuclideanSpace ℝ (Fin (r - 1)) := fun i x ↦ obsDropLast (x i)
  have hind : iIndepFun X P :=
    (iIndepFun_infinitePi (X := fun (_ : ℕ) (a : Fin r) ↦ obsDropLast a)
      (fun _ ↦ measurable_of_finite obsDropLast))
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    (Measure.identDistrib_eval_infinitePi (TauCeti.Probability.categoricalMeasure p) i 0).comp
      (measurable_of_finite obsDropLast)
  have hX0_meas : AEStronglyMeasurable (X 0) P :=
    Measurable.aestronglyMeasurable
      ((measurable_of_finite obsDropLast).comp (measurable_pi_apply 0))
  have hX0_memLp : MemLp (X 0) 2 P := by
    refine MemLp.of_bound hX0_meas (√((r - 1 : ℕ) : ℝ)) (.of_forall fun x ↦ ?_)
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ k : Fin (r - 1), ‖obsDropLast (x 0) k‖ ^ 2
        ≤ ∑ _k : Fin (r - 1), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          dsimp [obsDropLast]; split_ifs <;> norm_num
      _ = ((r - 1 : ℕ) : ℝ) := by simp
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin (r - 1)) → EuclideanSpace ℝ (Fin (r - 1)))
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0))))
      (multivariateGaussian 0 (multinomialTruncCov p)) := by
    rw [covMatrix_obsDropLast p]; exact HasLaw.id
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (Ω := ℕ → Fin r) (P := P) (X := X) hind hident hX0_memLp hZ
  have hmeas_ite : ∀ n : ℕ, AEMeasurable
      (fun x : ℕ → Fin r ↦ if hn : 0 < n then
        √(n : ℝ) • (dropLastSimplex (streamSimplex n hn x) - dropLastSimplex p) else 0) P := by
    intro n
    by_cases hn : 0 < n
    · simp only [dite_eq_left hn]
      have hfun : (fun x : ℕ → Fin r ↦ dropLastSimplex (streamSimplex n hn x)) =
          fun x ↦ WithLp.toLp 2 (fun k : Fin (r - 1) ↦
            streamFreq n x (Fin.castLE (Nat.sub_le r 1) k)) := by
        ext x k; rw [dropLastSimplex_apply, coe_weights_streamSimplex]
      have hm_drop : Measurable (fun x : ℕ → Fin r ↦ dropLastSimplex (streamSimplex n hn x)) := by
        rw [hfun]
        exact (PiLp.continuous_toLp 2 (fun _ : Fin (r - 1) ↦ ℝ)).measurable.comp
          (measurable_pi_iff.mpr fun k ↦ measurable_streamFreq n _)
      exact ((hm_drop.sub measurable_const).const_smul (√(n : ℝ))).aemeasurable
    · simp only [dite_eq_right hn]; exact aemeasurable_const
  refine hclt.congr' hmeas_ite ?_ (EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine EventuallyEq.of_eq (funext fun x ↦ ?_)
  simp only [dite_eq_left hn]
  have hint_eq : ∫ ω', X 0 ω' ∂P = dropLastSimplex p := integral_obsDropLast_categorical p
  rw [hint_eq]
  exact sum_obsDropLast_eq hn x p

/-- Strong law of large numbers for empirical bin frequencies `streamFreq n x j`. -/
theorem streamFreq_tendsto_ae {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (j : Fin r) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p),
      Tendsto (fun n ↦ streamFreq n x j) atTop (𝓝 (p.weights j : ℝ)) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let I : ℕ → (ℕ → Fin r) → ℝ := fun i x ↦ if x i = j then 1 else 0
  have hind : Pairwise (fun i k ↦ I i ⟂ᵢ[P] I k) :=
    fun _ _ hne ↦ ProbabilityTheory.iIndepFun.indepFun
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)
        (X := fun (_ : ℕ) (a : Fin r) ↦ if a = j then (1 : ℝ) else 0)
        (fun _ ↦ measurable_of_finite _)) hne
  have hident : ∀ i, IdentDistrib (I i) (I 0) P P := fun i ↦
    (Measure.identDistrib_eval_infinitePi (TauCeti.Probability.categoricalMeasure p) i 0).comp
      (measurable_of_finite (fun a : Fin r ↦ if a = j then (1 : ℝ) else 0))
  have hint : Integrable (I 0) P :=
    Integrable.of_bound
      ((measurable_of_finite (fun a : Fin r ↦ if a = j then (1 : ℝ) else 0)).comp
        (measurable_pi_apply 0)).aestronglyMeasurable
      1 (.of_forall fun x ↦ by dsimp [I]; split_ifs <;> norm_num)
  have hmean : P[I 0] = (p.weights j : ℝ) := by
    have hm0 : AEMeasurable (fun x : ℕ → Fin r ↦ x 0) P := (measurable_pi_apply 0).aemeasurable
    have hmap := integral_map hm0
      (measurable_of_finite (fun a : Fin r ↦ if a = j then (1 : ℝ) else 0)).aestronglyMeasurable
    rw [Measure.infinitePi_map_eval, TauCeti.Probability.integral_categoricalMeasure] at hmap
    change ∫ x : ℕ → Fin r, (fun a : Fin r ↦ if a = j then (1 : ℝ) else 0)
      ((fun x : ℕ → Fin r ↦ x 0) x) ∂P = (p.weights j : ℝ)
    rw [← hmap]; simp [smul_eq_mul]
  have hslln := ProbabilityTheory.strong_law_ae_real I hint hind hident
  rw [hmean] at hslln
  filter_upwards [hslln] with x hx
  refine hx.congr fun n ↦ ?_
  rw [streamFreq_def, streamCount_eq_sum_ite]
  simp [I]

/-- Convergence in probability of `streamFreq (n k) x j` along any filter `l` with `n → ∞`. -/
theorem streamFreq_tendsto_prob {r : ℕ} {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    (hn : Tendsto n l atTop) (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (j : Fin r) (ε : ℝ)
    (hε : 0 < ε) :
    Tendsto (fun k ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).real
      {x | ε ≤ |streamFreq (n k) x j - (p.weights j : ℝ)|}) l (𝓝 0) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  have htm : TendstoInMeasure P (fun n x ↦ streamFreq n x j) atTop (fun _ ↦ (p.weights j : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun k ↦ (measurable_streamFreq k j).aestronglyMeasurable)
      (streamFreq_tendsto_ae p j)
  have htm_l := (htm.comp hn) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  have hreal : Tendsto (fun k ↦ ENNReal.toReal (P {x | ENNReal.ofReal ε ≤
      edist (streamFreq (n k) x j) (p.weights j : ℝ)})) l (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htm_l
  refine hreal.congr fun k ↦ ?_
  have hset : {x : ℕ → Fin r | ENNReal.ofReal ε ≤
      edist (streamFreq (n k) x j) (p.weights j : ℝ)} =
      {x : ℕ → Fin r | ε ≤ |streamFreq (n k) x j - (p.weights j : ℝ)|} := by
    ext x
    simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  rw [hset]; rfl

/-- Sum of finitely many functions tending to `0` along `l` tends to `0`. -/
theorem tendsto_finset_sum_zero {ι α : Type*} {l : Filter ι} (s : Finset α)
    (f : α → ι → ℝ) (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have hf' : ∀ b ∈ s, Tendsto (f b) l (𝓝 0) := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).add (ih hf')

/-- Convergence in probability of `streamJeffreysDiv (n k) (m k) ω.1 ω.2` to `jeffreysDivReal p q`
along any filter `l` with `n → ∞` and `m → ∞`. -/
theorem streamJeffreysDiv_tendsto_prob {r : ℕ} {ι : Type*} {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ε ≤ |streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q|}) l (𝓝 0) := by
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let P₂ := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q
  let g : ((Fin r → ℝ) × (Fin r → ℝ)) → ℝ :=
    fun uv ↦ ∑ j : Fin r, jeffreysScalarPhi (uv.1 j) (uv.2 j)
  let x₀ : (Fin r → ℝ) × (Fin r → ℝ) := (fun j ↦ (p.weights j : ℝ), fun j ↦ (q.weights j : ℝ))
  have hg_cont : ContinuousAt g x₀ := by
    have hpt : ∀ j : Fin r, ContinuousAt (fun uv : (Fin r → ℝ) × (Fin r → ℝ) ↦
        (uv.1 j - uv.2 j) * Real.log (uv.1 j / uv.2 j)) x₀ := fun j ↦ by
      have hdiv_pos : 0 < (p.weights j : ℝ) / (q.weights j : ℝ) := div_pos (hp j) (hq j)
      have h1 : ContinuousAt (fun uv : (Fin r → ℝ) × (Fin r → ℝ) ↦ uv.1 j - uv.2 j) x₀ := by
        fun_prop
      have hdiv : ContinuousAt (fun uv : (Fin r → ℝ) × (Fin r → ℝ) ↦ uv.1 j / uv.2 j) x₀ :=
        ((continuous_apply j).comp continuous_fst).continuousAt.div
          ((continuous_apply j).comp continuous_snd).continuousAt (by simp [x₀, (hq j).ne'])
      have h2 : ContinuousAt (fun uv : (Fin r → ℝ) × (Fin r → ℝ) ↦
          Real.log (uv.1 j / uv.2 j)) x₀ :=
        (Real.continuousAt_log hdiv_pos.ne').comp_of_eq hdiv rfl
      exact h1.mul h2
    have hsum : ContinuousAt (fun uv : (Fin r → ℝ) × (Fin r → ℝ) ↦
        ∑ j : Fin r, (uv.1 j - uv.2 j) * Real.log (uv.1 j / uv.2 j)) x₀ := by
      have hs : ∀ s' : Finset (Fin r), ContinuousAt (fun uv : (Fin r → ℝ) × (Fin r → ℝ) ↦
          ∑ j ∈ s', (uv.1 j - uv.2 j) * Real.log (uv.1 j / uv.2 j)) x₀ := fun s' ↦ by
        induction s' using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | insert a s'' ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hpt a).add ih
      exact hs Finset.univ
    refine hsum.congr (.of_forall fun uv ↦ ?_)
    simp [g, jeffreysScalarPhi_def]
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp hg_cont ε hε
  have hfreq_p : ∀ j : Fin r, Tendsto (fun k ↦ (P₁.prod P₂).real
      {ω : (ℕ → Fin r) × (ℕ → Fin r) | δ ≤ |streamFreq (n k) ω.1 j - (p.weights j : ℝ)|})
      l (𝓝 0) := fun j ↦ by
    refine (streamFreq_tendsto_prob hn p j δ hδ).congr fun k ↦ ?_
    have hset : {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        δ ≤ |streamFreq (n k) ω.1 j - (p.weights j : ℝ)|} =
        {x | δ ≤ |streamFreq (n k) x j - (p.weights j : ℝ)|} ×ˢ Set.univ := by ext ω; simp
    rw [hset, measureReal_prod_prod, probReal_univ, mul_one]
  have hfreq_q : ∀ j : Fin r, Tendsto (fun k ↦ (P₁.prod P₂).real
      {ω : (ℕ → Fin r) × (ℕ → Fin r) | δ ≤ |streamFreq (m k) ω.2 j - (q.weights j : ℝ)|})
      l (𝓝 0) := fun j ↦ by
    refine (streamFreq_tendsto_prob hm q j δ hδ).congr fun k ↦ ?_
    have hset : {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        δ ≤ |streamFreq (m k) ω.2 j - (q.weights j : ℝ)|} =
        Set.univ ×ˢ {y | δ ≤ |streamFreq (m k) y j - (q.weights j : ℝ)|} := by ext ω; simp
    rw [hset, measureReal_prod_prod, probReal_univ, one_mul]
  have hsum_tend : Tendsto (fun k ↦
      (∑ j : Fin r, (P₁.prod P₂).real {ω | δ ≤ |streamFreq (n k) ω.1 j - (p.weights j : ℝ)|}) +
      (∑ j : Fin r, (P₁.prod P₂).real {ω | δ ≤ |streamFreq (m k) ω.2 j - (q.weights j : ℝ)|}))
      l (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_finset_sum_zero Finset.univ _ fun j _ ↦ hfreq_p j).add
        (tendsto_finset_sum_zero Finset.univ _ fun j _ ↦ hfreq_q j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with k hnk hmk
  have hsub : {ω : (ℕ → Fin r) × (ℕ → Fin r) |
      ε ≤ |streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q|} ⊆
      (⋃ j : Fin r, {ω | δ ≤ |streamFreq (n k) ω.1 j - (p.weights j : ℝ)|}) ∪
        (⋃ j : Fin r, {ω | δ ≤ |streamFreq (m k) ω.2 j - (q.weights j : ℝ)|}) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_le] at hnot
    have hdist : dist (streamFreq (n k) ω.1, streamFreq (m k) ω.2)
        (fun j ↦ (p.weights j : ℝ), fun j ↦ (q.weights j : ℝ)) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(dist_pi_lt_iff hδ).mpr fun j ↦ by simpa [Real.dist_eq] using hnot.1 j,
        (dist_pi_lt_iff hδ).mpr fun j ↦ by simpa [Real.dist_eq] using hnot.2 j⟩
    have hval : |streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q| < ε := by
      have heq1 : streamJeffreysDiv (n k) (m k) ω.1 ω.2 =
          g (streamFreq (n k) ω.1, streamFreq (m k) ω.2) := by
        rw [streamJeffreysDiv_eq_jeffreysDivReal hnk hmk, jeffreysDivReal_eq_sum_phi]
        simp [g, streamFreq_def]
      have heq2 : jeffreysDivReal p q =
          g (fun j ↦ (p.weights j : ℝ), fun j ↦ (q.weights j : ℝ)) := by
        rw [jeffreysDivReal_eq_sum_phi]
      rw [heq1, heq2, ← Real.dist_eq]
      exact hδg hdist
    exact not_lt_of_ge hω hval
  calc (P₁.prod P₂).real {ω | ε ≤ |streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q|}
      ≤ (P₁.prod P₂).real ((⋃ j : Fin r, {ω | δ ≤ |streamFreq (n k) ω.1 j - (p.weights j : ℝ)|}) ∪
          (⋃ j : Fin r, {ω | δ ≤ |streamFreq (m k) ω.2 j - (q.weights j : ℝ)|})) :=
        measureReal_mono hsub
    _ ≤ (P₁.prod P₂).real (⋃ j : Fin r, {ω | δ ≤ |streamFreq (n k) ω.1 j - (p.weights j : ℝ)|}) +
          (P₁.prod P₂).real (⋃ j : Fin r, {ω | δ ≤ |streamFreq (m k) ω.2 j - (q.weights j : ℝ)|}) :=
        measureReal_union_le _ _
    _ ≤ (∑ j : Fin r, (P₁.prod P₂).real {ω | δ ≤ |streamFreq (n k) ω.1 j - (p.weights j : ℝ)|}) +
          (∑ j : Fin r, (P₁.prod P₂).real {ω | δ ≤ |streamFreq (m k) ω.2 j - (q.weights j : ℝ)|}) :=
        add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)

/-- Elementary log-ratio sandwich `(u - v) / u ≤ log (u / v) ≤ (u - v) / v` for `u, v > 0`. -/
theorem log_div_between {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u - v) / u ≤ Real.log (u / v) ∧ Real.log (u / v) ≤ (u - v) / v := by
  have h1 : Real.log (u / v) ≤ (u - v) / v := by
    have := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rwa [div_sub_one hv.ne'] at this
  have h2 : (u - v) / u ≤ Real.log (u / v) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hu hv)
    rwa [inv_div, one_sub_div hu.ne'] at this
  exact ⟨h2, h1⟩

private lemma jeffreysScalarPhi_sub_div_le {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |jeffreysScalarPhi u v - (u - v) ^ 2 / w| ≤ (u - v) ^ 2 * max |u⁻¹ - w⁻¹| |v⁻¹ - w⁻¹| := by
  rw [jeffreysScalarPhi_def]
  obtain ⟨hlo, hhi⟩ := log_div_between hu hv
  have hband : (u - v) ^ 2 * min u⁻¹ v⁻¹ ≤ (u - v) * Real.log (u / v) ∧
      (u - v) * Real.log (u / v) ≤ (u - v) ^ 2 * max u⁻¹ v⁻¹ := by
    rcases le_total v u with hvu | huv
    · have hnn : 0 ≤ u - v := sub_nonneg.mpr hvu
      have hmin : min u⁻¹ v⁻¹ ≤ u⁻¹ := min_le_left _ _
      have hmax : v⁻¹ ≤ max u⁻¹ v⁻¹ := le_max_right _ _
      constructor
      · calc (u - v) ^ 2 * min u⁻¹ v⁻¹ ≤ (u - v) ^ 2 * u⁻¹ :=
            mul_le_mul_of_nonneg_left hmin (sq_nonneg _)
          _ = (u - v) * ((u - v) / u) := by ring
          _ ≤ (u - v) * Real.log (u / v) := mul_le_mul_of_nonneg_left hlo hnn
      · calc (u - v) * Real.log (u / v) ≤ (u - v) * ((u - v) / v) :=
            mul_le_mul_of_nonneg_left hhi hnn
          _ = (u - v) ^ 2 * v⁻¹ := by ring
          _ ≤ (u - v) ^ 2 * max u⁻¹ v⁻¹ := mul_le_mul_of_nonneg_left hmax (sq_nonneg _)
    · have hnp : u - v ≤ 0 := sub_nonpos.mpr huv
      have hmin : min u⁻¹ v⁻¹ ≤ v⁻¹ := min_le_right _ _
      have hmax : u⁻¹ ≤ max u⁻¹ v⁻¹ := le_max_left _ _
      constructor
      · calc (u - v) ^ 2 * min u⁻¹ v⁻¹ ≤ (u - v) ^ 2 * v⁻¹ :=
            mul_le_mul_of_nonneg_left hmin (sq_nonneg _)
          _ = (u - v) * ((u - v) / v) := by ring
          _ ≤ (u - v) * Real.log (u / v) := mul_le_mul_of_nonpos_left hhi hnp
      · calc (u - v) * Real.log (u / v) ≤ (u - v) * ((u - v) / u) :=
            mul_le_mul_of_nonpos_left hlo hnp
          _ = (u - v) ^ 2 * u⁻¹ := by ring
          _ ≤ (u - v) ^ 2 * max u⁻¹ v⁻¹ := mul_le_mul_of_nonneg_left hmax (sq_nonneg _)
  have hdiv : (u - v) ^ 2 / w = (u - v) ^ 2 * w⁻¹ := div_eq_mul_inv _ _
  let M : ℝ := max |u⁻¹ - w⁻¹| |v⁻¹ - w⁻¹|
  have hm1 : -M ≤ min u⁻¹ v⁻¹ - w⁻¹ := by
    have hmu : w⁻¹ - M ≤ u⁻¹ := by
      linarith [neg_le_abs (u⁻¹ - w⁻¹), le_max_left |u⁻¹ - w⁻¹| |v⁻¹ - w⁻¹|]
    have hmv : w⁻¹ - M ≤ v⁻¹ := by
      linarith [neg_le_abs (v⁻¹ - w⁻¹), le_max_right |u⁻¹ - w⁻¹| |v⁻¹ - w⁻¹|]
    linarith [le_min hmu hmv]
  have hm2 : max u⁻¹ v⁻¹ - w⁻¹ ≤ M := by
    have hmu : u⁻¹ ≤ w⁻¹ + M := by
      linarith [le_abs_self (u⁻¹ - w⁻¹), le_max_left |u⁻¹ - w⁻¹| |v⁻¹ - w⁻¹|]
    have hmv : v⁻¹ ≤ w⁻¹ + M := by
      linarith [le_abs_self (v⁻¹ - w⁻¹), le_max_right |u⁻¹ - w⁻¹| |v⁻¹ - w⁻¹|]
    linarith [max_le hmu hmv]
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc -((u - v) ^ 2 * M) = (u - v) ^ 2 * (-M) := by ring
      _ ≤ (u - v) ^ 2 * (min u⁻¹ v⁻¹ - w⁻¹) := mul_le_mul_of_nonneg_left hm1 (sq_nonneg _)
      _ = (u - v) ^ 2 * min u⁻¹ v⁻¹ - (u - v) ^ 2 / w := by rw [hdiv]; ring
      _ ≤ (u - v) * Real.log (u / v) - (u - v) ^ 2 / w := by linarith [hband.1]
  · calc (u - v) * Real.log (u / v) - (u - v) ^ 2 / w
        ≤ (u - v) ^ 2 * max u⁻¹ v⁻¹ - (u - v) ^ 2 / w := by linarith [hband.2]
      _ = (u - v) ^ 2 * (max u⁻¹ v⁻¹ - w⁻¹) := by rw [hdiv]; ring
      _ ≤ (u - v) ^ 2 * M := mul_le_mul_of_nonneg_left hm2 (sq_nonneg _)

/-- Coordinate difference squared along `embedSimplexVec` is bounded by
`((r : ℝ) + 1) ^ 2 * ‖θ₁ - θ₂‖ ^ 2`. -/
theorem embedSimplexVec_sub_sq_le {r : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin (r - 1)))
    (j : Fin r) :
    (embedSimplexVec θ₁ j - embedSimplexVec θ₂ j) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 * ‖θ₁ - θ₂‖ ^ 2 := by
  have hle : |embedSimplexVec θ₁ j - embedSimplexVec θ₂ j| ≤ ((r : ℝ) + 1) * ‖θ₁ - θ₂‖ := by
    rw [embedSimplexVec_def, embedSimplexVec_def]
    split_ifs with hj
    · have hk := PiLp.norm_apply_le (θ₁ - θ₂) ⟨j, hj⟩
      rw [Real.norm_eq_abs, PiLp.sub_apply] at hk
      exact hk.trans (le_mul_of_one_le_left (norm_nonneg _)
        (by linarith [Nat.cast_nonneg (α := ℝ) r]))
    · have hsum : (1 - ∑ k : Fin (r - 1), θ₁ k) - (1 - ∑ k : Fin (r - 1), θ₂ k) =
          - ∑ k : Fin (r - 1), (θ₁ k - θ₂ k) := by rw [Finset.sum_sub_distrib]; ring
      rw [hsum, abs_neg]
      calc |∑ k : Fin (r - 1), (θ₁ k - θ₂ k)|
          ≤ ∑ k : Fin (r - 1), |θ₁ k - θ₂ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin (r - 1), ‖θ₁ - θ₂‖ := Finset.sum_le_sum fun k _ ↦ by
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (θ₁ - θ₂) k
        _ = ((r - 1 : ℕ) : ℝ) * ‖θ₁ - θ₂‖ := by simp
        _ ≤ ((r : ℝ) + 1) * ‖θ₁ - θ₂‖ := by
            gcongr; exact (Nat.cast_le.mpr (Nat.sub_le r 1)).trans (by linarith)
  calc (embedSimplexVec θ₁ j - embedSimplexVec θ₂ j) ^ 2
      = |embedSimplexVec θ₁ j - embedSimplexVec θ₂ j| ^ 2 := (sq_abs _).symm
    _ ≤ (((r : ℝ) + 1) * ‖θ₁ - θ₂‖) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (embedSimplexVec θ₁ j - embedSimplexVec θ₂ j)]) hle
    _ = ((r : ℝ) + 1) ^ 2 * ‖θ₁ - θ₂‖ ^ 2 := by ring

/-- Every coordinate of `embedSimplexVec θ₁` and `embedSimplexVec θ₂` is eventually positive near
`(dropLastSimplex p, dropLastSimplex p)` when `p` is positive. -/
theorem eventually_embedSimplexVec_pos {r : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) :
    ∀ᶠ q : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin (r - 1)) in
      𝓝 (dropLastSimplex p, dropLastSimplex p),
      ∀ j : Fin r, 0 < embedSimplexVec q.1 j ∧ 0 < embedSimplexVec q.2 j := by
  rw [Filter.eventually_all]
  intro j
  have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin (r - 1)) ↦
      embedSimplexVec q.1 j) := (continuous_embedSimplexVec j).comp continuous_fst
  have h2 : Continuous (fun q : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin (r - 1)) ↦
      embedSimplexVec q.2 j) := (continuous_embedSimplexVec j).comp continuous_snd
  have hpj : 0 < (p.weights j : ℝ) := hp j
  exact (h1.continuousAt.eventually (lt_mem_nhds (by simpa using hpj))).and
    (h2.continuousAt.eventually (lt_mem_nhds (by simpa using hpj)))

/-- Off-diagonal quadratic Taylor remainder limit for `jeffreysSimplexContrast` around
`(dropLastSimplex p, dropLastSimplex p)` (`v = 1 / 2`). -/
theorem tendsto_jeffreysSimplexContrast_quad {r : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) :
    Tendsto (fun q : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin (r - 1)) ↦
      (jeffreysSimplexContrast q.1 q.2 -
        (2 * (1 / 2 : ℝ))⁻¹ * mahalanobisForm (multinomialTruncCov p) (q.1 - q.2)) /
        ‖q.1 - q.2‖ ^ 2)
      (𝓝 (dropLastSimplex p, dropLastSimplex p) ⊓ 𝓟 {q | q.1 ≠ q.2}) (𝓝 0) := by
  let θ₀ := dropLastSimplex p
  let b : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin (r - 1)) → ℝ := fun q ↦
    ((r : ℝ) + 1) ^ 2 * ∑ j : Fin r,
      max |(embedSimplexVec q.1 j)⁻¹ - (p.weights j : ℝ)⁻¹|
        |(embedSimplexVec q.2 j)⁻¹ - (p.weights j : ℝ)⁻¹|
  have hb_tend : Tendsto b (𝓝 (θ₀, θ₀) ⊓ 𝓟 {q | q.1 ≠ q.2}) (𝓝 0) := by
    refine Tendsto.mono_left ?_ inf_le_left
    have hsum : Tendsto (fun q : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin (r - 1)) ↦
        ∑ j : Fin r, max |(embedSimplexVec q.1 j)⁻¹ - (p.weights j : ℝ)⁻¹|
          |(embedSimplexVec q.2 j)⁻¹ - (p.weights j : ℝ)⁻¹|) (𝓝 (θ₀, θ₀)) (𝓝 0) := by
      refine tendsto_finset_sum_zero Finset.univ _ fun j _ ↦ ?_
      have h1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin (r - 1)) ×
          EuclideanSpace ℝ (Fin (r - 1)) ↦
          |(embedSimplexVec q.1 j)⁻¹ - (p.weights j : ℝ)⁻¹|) (θ₀, θ₀) :=
        (((continuous_embedSimplexVec j).comp continuous_fst).continuousAt.inv₀
          (by simpa [θ₀] using (hp j).ne')).sub continuousAt_const |>.abs
      have h2 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin (r - 1)) ×
          EuclideanSpace ℝ (Fin (r - 1)) ↦
          |(embedSimplexVec q.2 j)⁻¹ - (p.weights j : ℝ)⁻¹|) (θ₀, θ₀) :=
        (((continuous_embedSimplexVec j).comp continuous_snd).continuousAt.inv₀
          (by simpa [θ₀] using (hp j).ne')).sub continuousAt_const |>.abs
      simpa [θ₀] using h1.max h2
    simpa only [mul_zero] using tendsto_const_nhds.mul hsum
  have hbound : ∀ᶠ q in 𝓝 (θ₀, θ₀) ⊓ 𝓟 {q | q.1 ≠ q.2},
      |(jeffreysSimplexContrast q.1 q.2 -
        (2 * (1 / 2 : ℝ))⁻¹ * mahalanobisForm (multinomialTruncCov p) (q.1 - q.2)) /
        ‖q.1 - q.2‖ ^ 2| ≤ b q := by
    rw [eventually_inf_principal]
    filter_upwards [eventually_embedSimplexVec_pos hp] with q hq hne
    have hnorm : 0 < ‖q.1 - q.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [abs_div, abs_of_pos hnorm, div_le_iff₀ hnorm,
      show (2 * (1 / 2 : ℝ))⁻¹ = 1 by norm_num, one_mul, jeffreysSimplexContrast_def,
      mahalanobisForm_multinomialTruncCov hp, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin r, (jeffreysScalarPhi (embedSimplexVec q.1 j) (embedSimplexVec q.2 j) -
          (embedSimplexVec q.1 j - embedSimplexVec q.2 j) ^ 2 / (p.weights j : ℝ))|
        ≤ ∑ j : Fin r, |jeffreysScalarPhi (embedSimplexVec q.1 j) (embedSimplexVec q.2 j) -
            (embedSimplexVec q.1 j - embedSimplexVec q.2 j) ^ 2 / (p.weights j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin r, (embedSimplexVec q.1 j - embedSimplexVec q.2 j) ^ 2 *
            max |(embedSimplexVec q.1 j)⁻¹ - (p.weights j : ℝ)⁻¹|
              |(embedSimplexVec q.2 j)⁻¹ - (p.weights j : ℝ)⁻¹| :=
          Finset.sum_le_sum fun j _ ↦ jeffreysScalarPhi_sub_div_le (hq j).1 (hq j).2
      _ ≤ ∑ j : Fin r, ((r : ℝ) + 1) ^ 2 * ‖q.1 - q.2‖ ^ 2 *
            max |(embedSimplexVec q.1 j)⁻¹ - (p.weights j : ℝ)⁻¹|
              |(embedSimplexVec q.2 j)⁻¹ - (p.weights j : ℝ)⁻¹| :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (embedSimplexVec_sub_sq_le q.1 q.2 j) (le_max_of_le_left (abs_nonneg _))
      _ = b q * ‖q.1 - q.2‖ ^ 2 := by simp only [b, ← Finset.mul_sum]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using hb_tend.neg) hb_tend
    (hbound.mono fun _ h ↦ (abs_le.mp h).1) (hbound.mono fun _ h ↦ (abs_le.mp h).2)

end AsymptoticPreliminaries

/-! ### 4. Repaired unconditional `χ²_{r - 1}` two-sample J-divergence test -/

section RepairedChiSquaredTest

private lemma measurable_embedSimplexVec {r : ℕ} (j : Fin r) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin (r - 1)) ↦ embedSimplexVec θ j) :=
  (continuous_embedSimplexVec j).measurable

private lemma measurable_jeffreysSimplexContrast {r : ℕ} :
    Measurable (fun q : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin (r - 1)) ↦
      jeffreysSimplexContrast q.1 q.2) := by
  simp only [jeffreysSimplexContrast_def]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hfn : (fun q : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin (r - 1)) ↦
      jeffreysScalarPhi (embedSimplexVec q.1 j) (embedSimplexVec q.2 j)) =
      fun q ↦ (embedSimplexVec q.1 j - embedSimplexVec q.2 j) *
        Real.log (embedSimplexVec q.1 j / embedSimplexVec q.2 j) := by
    funext q; rw [jeffreysScalarPhi_def]
  rw [hfn]
  have hm1 : Measurable (fun q : EuclideanSpace ℝ (Fin (r - 1)) ×
      EuclideanSpace ℝ (Fin (r - 1)) ↦ embedSimplexVec q.1 j) :=
    (measurable_embedSimplexVec j).comp (measurable_fst :
      Measurable (Prod.fst : EuclideanSpace ℝ (Fin (r - 1)) ×
        EuclideanSpace ℝ (Fin (r - 1)) → _))
  have hm2 : Measurable (fun q : EuclideanSpace ℝ (Fin (r - 1)) ×
      EuclideanSpace ℝ (Fin (r - 1)) ↦ embedSimplexVec q.2 j) :=
    (measurable_embedSimplexVec j).comp (measurable_snd :
      Measurable (Prod.snd : EuclideanSpace ℝ (Fin (r - 1)) ×
        EuclideanSpace ℝ (Fin (r - 1)) → _))
  exact (hm1.sub hm2).mul (Real.measurable_log.comp (hm1.div hm2))

/-- Measurability of `dropLastSimplex (streamSimplexOrSingle n x)` in `x`. -/
theorem measurable_dropLastSimplex_streamSimplexOrSingle {r : ℕ} [NeZero r] (n : ℕ) :
    Measurable (fun x : ℕ → Fin r ↦ dropLastSimplex (streamSimplexOrSingle n x)) := by
  by_cases hn : 0 < n
  · have hfun : (fun x : ℕ → Fin r ↦ dropLastSimplex (streamSimplexOrSingle n x)) =
        fun x ↦ WithLp.toLp 2 (fun k : Fin (r - 1) ↦
          streamFreq n x (Fin.castLE (Nat.sub_le r 1) k)) := by
      ext x k
      rw [streamSimplexOrSingle_eq_of_pos hn, dropLastSimplex_apply, coe_weights_streamSimplex]
    rw [hfun]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (r - 1) ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ measurable_streamFreq n _)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have hconst : (fun x : ℕ → Fin r ↦ dropLastSimplex (streamSimplexOrSingle 0 x)) =
        fun _ ↦ dropLastSimplex (Convexity.StdSimplex.single (0 : Fin r)) := by
      ext x k; rw [streamSimplexOrSingle_zero]
    rw [hconst]
    exact measurable_const

/-- Single-sample CLT for `dropLastSimplex (streamSimplexOrSingle n x)`. -/
theorem tendstoInDistribution_sqrt_mul_dropLastSimplex_orSingle {r : ℕ} [NeZero r]
    (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → Fin r) ↦
        √(n : ℝ) • (dropLastSimplex (streamSimplexOrSingle n x) - dropLastSimplex p))
      atTop (id : EuclideanSpace ℝ (Fin (r - 1)) → EuclideanSpace ℝ (Fin (r - 1)))
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)
      (multivariateGaussian 0 (multinomialTruncCov p)) := by
  refine (tendstoInDistribution_sqrt_mul_dropLastSimplex p).congr' ?_ ?_ EventuallyEq.rfl
  · intro k
    exact (((measurable_dropLastSimplex_streamSimplexOrSingle k).sub measurable_const).const_smul
      (√(k : ℝ))).aemeasurable
  · filter_upwards [eventually_gt_atTop 0] with k hk
    refine EventuallyEq.of_eq (funext fun x ↦ ?_)
    simp only [dite_eq_left hk, streamSimplexOrSingle_eq_of_pos hk]

private lemma twoSampleDivergenceStat_jeffreys_eq {r : ℕ} [NeZero r] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (x y : ℕ → Fin r) :
    twoSampleDivergenceStat n m (1 / 2) jeffreysSimplexContrast
        (dropLastSimplex (streamSimplexOrSingle n x))
        (dropLastSimplex (streamSimplexOrSingle m y)) =
      ((n : ℝ) * (m : ℝ) / ((n : ℝ) + (m : ℝ))) * streamJeffreysDiv n m x y := by
  rw [twoSampleDivergenceStat_def, streamSimplexOrSingle_eq_of_pos hn,
    streamSimplexOrSingle_eq_of_pos hm, jeffreysSimplexContrast_streamSimplex hn hm]
  ring

private lemma tendsto_harmonic_atTop' {ι : Type*} {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) :
    Tendsto (fun k ↦ ((n k : ℝ) * (m k : ℝ)) / ((n k : ℝ) + (m k : ℝ))) l atTop := by
  rw [tendsto_atTop]
  intro M
  let M' : ℝ := max M 1
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M')
  filter_upwards [hn.eventually_ge_atTop K, hm.eventually_ge_atTop K] with k hnk hmk
  have ha : 2 * M' ≤ (n k : ℝ) := (by linarith : 2 * M' ≤ K).trans (Nat.cast_le.mpr hnk)
  have hb : 2 * M' ≤ (m k : ℝ) := (by linarith : 2 * M' ≤ K).trans (Nat.cast_le.mpr hmk)
  have ha_pos : (0 : ℝ) < (n k : ℝ) := by linarith [le_max_right M 1]
  have hb_pos : (0 : ℝ) < (m k : ℝ) := by linarith [le_max_right M 1]
  have hnum : M' * ((n k : ℝ) + (m k : ℝ)) ≤ (n k : ℝ) * (m k : ℝ) := by
    have h1 : M' * (n k : ℝ) ≤ ((m k : ℝ) / 2) * (n k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) ha_pos.le
    have h2 : M' * (m k : ℝ) ≤ ((n k : ℝ) / 2) * (m k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hb_pos.le
    linarith
  exact (le_max_left M 1).trans ((le_div_iff₀ (add_pos ha_pos hb_pos)).mpr hnum)

/-- **Unconditional null $\chi^2_{r-1}$ limit theorem for the two-sample J-divergence test**:
for `2 ≤ r`, any positive simplex `p`, and any countably generated filter `l` along which
`n k → ∞` and `m k → ∞` (with no sample-ratio assumption), `((n k * m k) / (n k + m k)) *
streamJeffreysDiv (n k) (m k) ω.1 ω.2` converges in distribution to `chiSquaredMeasure (r - 1)`. -/
theorem null_chiSquared_jDivergence_tendstoInDistribution
    {r : ℕ} (hr : 2 ≤ r) {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    {ι Ω' : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)) P') :
    TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
        ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2)
      l W
      (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)) P' := by
  let _ : NeZero r := ⟨by omega⟩
  let _ : Nonempty (Fin (r - 1)) := ⟨⟨0, by omega⟩⟩
  let P := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let θ : ℕ → (ℕ → Fin r) → EuclideanSpace ℝ (Fin (r - 1)) := fun k x ↦
    dropLastSimplex (streamSimplexOrSingle k x)
  have hclt := tendstoInDistribution_sqrt_mul_dropLastSimplex_orSingle p
  have h₁ := hclt.comp_tendsto hn
  have h₂ := hclt.comp_tendsto hm
  have hS := posDef_multinomialTruncCov hp
  have hZ₀ : HasLaw (id : EuclideanSpace ℝ (Fin (r - 1)) → EuclideanSpace ℝ (Fin (r - 1)))
      (multivariateGaussian 0 (multinomialTruncCov p))
      (multivariateGaussian 0 (multinomialTruncCov p)) := HasLaw.id
  have hW' : HasLaw W (TauCeti.Probability.chiSquaredMeasure (Fintype.card (Fin (r - 1)))) P' := by
    simpa only [Fintype.card_fin] using hW
  have hD_aem : ∀ k, AEMeasurable
      (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        jeffreysSimplexContrast (θ (n k) ω.1) (θ (m k) ω.2)) (P.prod P) := fun k ↦
    (measurable_jeffreysSimplexContrast.comp
      (((measurable_dropLastSimplex_streamSimplexOrSingle (n k)).comp measurable_fst).prodMk
        ((measurable_dropLastSimplex_streamSimplexOrSingle (m k)).comp
          measurable_snd))).aemeasurable
  have hD_diag : ∀ᶠ x in 𝓝 (dropLastSimplex p), jeffreysSimplexContrast x x = 0 :=
    .of_forall fun x ↦ by simp [jeffreysSimplexContrast_def, jeffreysScalarPhi_self]
  have htwo := ProbabilityTheory.tendstoInDistribution_twoSampleDivergenceStat_prod_chiSquared
    (P₁ := fun _ ↦ P) (P₂ := fun _ ↦ P)
    (θ₁ := fun k ↦ θ (n k)) (θ₂ := fun k ↦ θ (m k))
    (θ₀ := dropLastSimplex p) (Z₀ := id) (S := multinomialTruncCov p)
    (D := jeffreysSimplexContrast) (v := (1 / 2 : ℝ))
    hS (by norm_num) hn hm h₁ h₂ hZ₀ hD_aem hD_diag
    (tendsto_jeffreysSimplexContrast_quad hp) hW'
  have hmeas_stat : ∀ k, AEMeasurable
      (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2) (P.prod P) := fun k ↦
    ((measurable_streamJeffreysDiv (n k) (m k)).comp measurable_id).const_mul _ |>.aemeasurable
  refine htwo.congr' hmeas_stat ?_ EventuallyEq.rfl
  filter_upwards [hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with k hnk hmk
  exact EventuallyEq.of_eq (funext fun ω ↦ twoSampleDivergenceStat_jeffreys_eq hnk hmk ω.1 ω.2)

/-- **Asymptotic acceptance probability calibration (`→ 1 - α`)** for the repaired unconditional
$\chi^2_{r-1}$ two-sample J-divergence test (`2 ≤ r`, `0 < α < 1`). -/
theorem null_chiSquared_jDivergence_accept_prob_tendsto
    {r : ℕ} (hr : 2 ≤ r) {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)).real
        (ProbabilityTheory.chiSquaredAcceptSet ((r - 1 : ℕ) : ℝ) α
          (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
            ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
              streamJeffreysDiv (n k) (m k) ω.1 ω.2)))
      l (𝓝 (1 - α)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (r - 1))
  have hk_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ProbabilityTheory.tendsto_measureReal_le_chiSquaredQuantile hk_pos hα₀ hα₁
    (null_chiSquared_jDivergence_tendstoInDistribution hr hp hn hm (HasLaw.id)) HasLaw.id

/-- **Asymptotic rejection probability calibration (`→ α`)** for the repaired unconditional
$\chi^2_{r-1}$ two-sample J-divergence test (`2 ≤ r`, `0 < α < 1`). -/
theorem null_chiSquared_jDivergence_reject_prob_tendsto
    {r : ℕ} (hr : 2 ≤ r) {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)).real
        (ProbabilityTheory.chiSquaredRejectSet ((r - 1 : ℕ) : ℝ) α
          (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
            ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
              streamJeffreysDiv (n k) (m k) ω.1 ω.2)))
      l (𝓝 α) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (r - 1))
  have hk_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ProbabilityTheory.tendsto_measureReal_gt_chiSquaredQuantile hk_pos hα₀ hα₁
    (null_chiSquared_jDivergence_tendstoInDistribution hr hp hn hm (HasLaw.id)) HasLaw.id

/-- **Consistency (power `→ 1`) under any alternative `p ≠ q`** for the repaired two-sample
$\chi^2_{r-1}$ J-divergence test (`2 ≤ r`, any threshold `c : ℝ`). -/
theorem alt_chiSquared_jDivergence_tendsto_one_of_threshold
    {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) (hpq : p ≠ q)
    {ι : Type*} {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) (c : ℝ) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          c < ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2})
      l (𝓝 1) := by
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let P₂ := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q
  have hJ_pos : 0 < jeffreysDivReal p q :=
    lt_of_le_of_ne (jeffreysDivReal_nonneg hp hq)
      (Ne.symm (mt (jeffreysDivReal_eq_zero_iff hp hq).mp hpq))
  have hprob := streamJeffreysDiv_tendsto_prob hn hm hp hq (jeffreysDivReal p q / 2)
    (half_pos hJ_pos)
  have hharm := tendsto_harmonic_atTop' hn hm
  have hge : ∀ᶠ k in l, c < ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
      (jeffreysDivReal p q / 2) :=
    (hharm.atTop_mul_const (half_pos hJ_pos)).eventually_gt_atTop c
  have hcompl_zero : Tendsto (fun k ↦ (P₁.prod P₂).real
      {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2 ≤ c}) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
      (.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hge, hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with k hk hnk hmk
    refine measureReal_mono fun ω (hω : ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        streamJeffreysDiv (n k) (m k) ω.1 ω.2 ≤ c) ↦ ?_
    have hfactor : 0 < (n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) := by positivity
    have hj_lt : streamJeffreysDiv (n k) (m k) ω.1 ω.2 < jeffreysDivReal p q / 2 := by nlinarith
    change jeffreysDivReal p q / 2 ≤ |streamJeffreysDiv (n k) (m k) ω.1 ω.2 - jeffreysDivReal p q|
    rw [abs_of_neg (by linarith)]; linarith
  have hcomp_eq : ∀ k, (P₁.prod P₂).real
      {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        c < ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2} =
      1 - (P₁.prod P₂).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2 ≤ c} := by
    intro k
    have hm_le : MeasurableSet {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2 ≤ c} :=
      measurableSet_le ((measurable_streamJeffreysDiv (n k) (m k)).const_mul _) measurable_const
    have hcompl_set : {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        c < ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2} =
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2 ≤ c}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [hcompl_set, measureReal_compl hm_le, probReal_univ]
  refine Tendsto.congr (fun k ↦ (hcomp_eq k).symm) ?_
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_zero

/-- **Asymptotic power `→ 1` under any alternative `p ≠ q`** for the repaired $\chi^2_{r-1}$
two-sample J-divergence test (`p ≠ q` automatically forces `2 ≤ r` via `stdSimplex_two_le_of_ne`).
-/
theorem alt_chiSquared_jDivergence_power_tendsto_one
    {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) (hpq : p ≠ q)
    {ι : Type*} {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) (α : ℝ) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)).real
        (ProbabilityTheory.chiSquaredRejectSet ((r - 1 : ℕ) : ℝ) α
          (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
            ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
              streamJeffreysDiv (n k) (m k) ω.1 ω.2)))
      l (𝓝 1) :=
  alt_chiSquared_jDivergence_tendsto_one_of_threshold hp hq hpq hn hm
    ((TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)).quantile (1 - α))

end RepairedChiSquaredTest

end Papers.arxiv_2309_13183
