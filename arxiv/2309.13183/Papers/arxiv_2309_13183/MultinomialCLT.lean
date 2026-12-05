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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2309_13183.Defs
public import Papers.arxiv_2309_13183.VarianceIdentities

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Multinomial Strong Law, Central Limit Theorem, and Plug-In Variance Consistency

This module establishes the single-sample multinomial limit theorems for empirical frequency
vectors of `Measure.infinitePi` categorical streams (`arXiv:2309.13183`, Section 2 and Appendix A2),
together with consistency in probability of the plug-in empirical variance estimators (in Lean with
standard axioms).

1. **Frequency-vector embeddings**: defines `pVec` and `streamFreqVec` in
   `EuclideanSpace ℝ (Fin r)` along with `_def`, `_apply`, and measurability APIs.
2. **Strong law and multivariate CLT**: proves `streamFreqVec_tendsto_ae`,
   `streamFreqVec_tendstoInDistribution`, and `streamFreqVec_tendsto_measureReal_norm_sub_ge`.
3. **Consistency in probability of plug-in variances**: proves convergence in `P_prod`-probability
   for `trueV1`, `trueV2`, `paperV1`, and `paperV2` evaluated at `streamSimplexOrSingle`.

## Main declarations

- `Papers.arxiv_2309_13183.pVec`, `Papers.arxiv_2309_13183.streamFreqVec`,
  `Papers.arxiv_2309_13183.streamFreqVec_tendsto_ae`,
  `Papers.arxiv_2309_13183.streamFreqVec_tendstoInDistribution`,
  `Papers.arxiv_2309_13183.streamFreqVec_tendsto_measureReal_norm_sub_ge`.
- `Papers.arxiv_2309_13183.trueV1_streamSimplexOrSingle_tendsto_measureReal`,
  `Papers.arxiv_2309_13183.trueV2_streamSimplexOrSingle_tendsto_measureReal`,
  `Papers.arxiv_2309_13183.paperV1_streamSimplexOrSingle_tendsto_measureReal`,
  `Papers.arxiv_2309_13183.paperV2_streamSimplexOrSingle_tendsto_measureReal`.

## Source correspondence

Corresponds to `sample.tex`:
- Section 2 (`\label{test}`, empirical multinomial distributions, lines 173–199) and
  Appendix A2 (lines 404–427).

## Formalization Notes

None in the single-sample multinomial limits proved here; see
`Papers/arxiv_2309_13183/VarianceIdentities.lean` and
`Papers/arxiv_2309_13183/AsymptoticNormality.lean` for the two-sample theorem discrepancies.
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Real Set WithLp
open scoped NNReal Topology

namespace Papers.arxiv_2309_13183

section SingleSampleMultinomialCLT

/-- Probability vector of a simplex `p` embedded into `EuclideanSpace ℝ (Fin r)`. -/
def pVec {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun j ↦ (p.weights j : ℝ))

/-- Definitional unfolding of `pVec`. -/
theorem pVec_def {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    pVec p = WithLp.toLp 2 (fun j ↦ (p.weights j : ℝ)) := rfl

/-- Coordinate evaluation of `pVec`. -/
@[simp, grind =]
theorem pVec_apply {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) (j : Fin r) :
    pVec p j = (p.weights j : ℝ) := rfl

/-- Empirical frequency vector `(streamFreq n x j)_{j : Fin r}` in `EuclideanSpace ℝ (Fin r)`. -/
def streamFreqVec {r : ℕ} (n : ℕ) (x : ℕ → Fin r) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (streamFreq n x)

/-- Definitional unfolding of `streamFreqVec`. -/
theorem streamFreqVec_def {r : ℕ} (n : ℕ) (x : ℕ → Fin r) :
    streamFreqVec n x = WithLp.toLp 2 (streamFreq n x) := rfl

/-- Coordinate evaluation of `streamFreqVec`. -/
@[simp, grind =]
theorem streamFreqVec_apply {r : ℕ} (n : ℕ) (x : ℕ → Fin r) (j : Fin r) :
    streamFreqVec n x j = streamFreq n x j := rfl

/-- Measurability of `streamFreqVec n` on `ℕ → Fin r`. -/
@[fun_prop]
theorem measurable_streamFreqVec {r : ℕ} (n : ℕ) :
    Measurable (fun x : ℕ → Fin r ↦ streamFreqVec n x) :=
  (WithLp.measurable_toLp 2 (Fin r → ℝ)).comp
    (measurable_pi_iff.mpr fun j ↦ measurable_streamFreq n j)

private def oneHotVec {r : ℕ} (a : Fin r) : EuclideanSpace ℝ (Fin r) :=
  TauCeti.Probability.multinomialToEuclidean (Pi.single a 1)

private lemma oneHotVec_apply {r : ℕ} (a j : Fin r) :
    oneHotVec a j = if j = a then 1 else 0 := by
  simp only [oneHotVec, TauCeti.Probability.multinomialToEuclidean_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma sum_finset_euclideanSpace_apply {r : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin r)) (j : Fin r) :
    (∑ k ∈ s, f k) j = ∑ k ∈ s, f k j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => simp [has, ih]

private lemma inv_nat_smul_sum_oneHotVec_eq_streamFreqVec {r : ℕ} (n : ℕ) (x : ℕ → Fin r) :
    (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, oneHotVec (x k) = streamFreqVec n x := by
  ext j
  change ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, oneHotVec (x k)) j = streamFreqVec n x j
  rw [PiLp.smul_apply, smul_eq_mul,
    sum_finset_euclideanSpace_apply (Finset.range n) (fun k ↦ oneHotVec (x k)) j]
  simp only [oneHotVec_apply, streamFreqVec_apply, streamFreq_def, streamCount_eq_sum_ite,
    div_eq_inv_mul, Nat.cast_sum]
  have hsum : (∑ k ∈ Finset.range n, if j = x k then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.range n, ((if x k = j then (1 : ℕ) else 0 : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by
      by_cases h : x k = j
      · simp [h]
      · simp [h, Ne.symm h]
  rw [mul_comm (n : ℝ)⁻¹, hsum, mul_comm]

private lemma sqrt_smul_streamFreqVec_sub_eq {r : ℕ} (n : ℕ) (x : ℕ → Fin r)
    (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    √(n : ℝ) • (streamFreqVec n x - pVec p) =
      (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, oneHotVec (x k) - (n : ℝ) • pVec p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    rw [← inv_nat_smul_sum_oneHotVec_eq_streamFreqVec, smul_sub, smul_smul, smul_sub, smul_smul]
    have h1 : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
      calc √(n : ℝ) * (n : ℝ)⁻¹ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by
            rw [Real.mul_self_sqrt hn_pos.le]
        _ = (√(n : ℝ))⁻¹ := by field_simp [hsqrt_ne]
    have h2 : (√(n : ℝ))⁻¹ * (n : ℝ) = √(n : ℝ) := by
      calc (√(n : ℝ))⁻¹ * (n : ℝ) = (√(n : ℝ))⁻¹ * (√(n : ℝ) * √(n : ℝ)) := by
            rw [Real.mul_self_sqrt hn_pos.le]
        _ = √(n : ℝ) := by field_simp [hsqrt_ne]
    rw [h1, h2]

private lemma map_oneHotVec_categoricalMeasure {r : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    (TauCeti.Probability.categoricalMeasure p).map oneHotVec =
      (TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean := by
  have h1 : (oneHotVec (r := r)) = TauCeti.Probability.multinomialToEuclidean ∘
      (fun a : Fin r ↦ Pi.single a 1) := rfl
  rw [h1, ← Measure.map_map TauCeti.Probability.measurable_multinomialToEuclidean
    (measurable_of_countable _), TauCeti.Probability.map_piSingle_categoricalMeasure]

/-- Strong Law of Large Numbers for `streamFreqVec`: under `Measure.infinitePi` of
`categoricalMeasure p`, `streamFreqVec n x → pVec p` almost surely as `n → ∞`. -/
theorem streamFreqVec_tendsto_ae {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p),
      Tendsto (fun n : ℕ ↦ streamFreqVec n x) atTop (𝓝 (pVec p)) := by
  let Q := TauCeti.Probability.categoricalMeasure p
  have hmean : ∫ a : Fin r, oneHotVec a ∂Q = pVec p := by
    have hmeas : Measurable (oneHotVec (r := r)) := measurable_of_countable _
    change ∫ a : Fin r, id (oneHotVec a) ∂Q = pVec p
    rw [← integral_map hmeas.aemeasurable aestronglyMeasurable_id,
      map_oneHotVec_categoricalMeasure p]
    simp [pVec_def]
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi Q (f := oneHotVec) Integrable.of_finite
  rw [hmean] at hsl
  refine hsl.mono fun x hx ↦ hx.congr fun n ↦ ?_
  exact inv_nat_smul_sum_oneHotVec_eq_streamFreqVec n x

/-- Single-sample multivariate Central Limit Theorem for empirical frequency vectors: under
`Measure.infinitePi` of `categoricalMeasure p`, `√n • (streamFreqVec n x - pVec p)` converges in
distribution as `n → ∞` to `multivariateGaussian 0 (multinomialCovMatrix p)`. -/
theorem streamFreqVec_tendstoInDistribution {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    TendstoInDistribution
      (fun (n : ℕ) (x : ℕ → Fin r) ↦ √(n : ℝ) • (streamFreqVec n x - pVec p))
      atTop (id : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)
      (multivariateGaussian 0 (multinomialCovMatrix p)) := by
  let Q := TauCeti.Probability.categoricalMeasure p
  let P : Measure (ℕ → Fin r) := Measure.infinitePi fun _ : ℕ ↦ Q
  let X : ℕ → (ℕ → Fin r) → EuclideanSpace ℝ (Fin r) := fun k x ↦ oneHotVec (x k)
  have heval (k : ℕ) : MeasurePreserving (fun x : ℕ → Fin r ↦ x k) P Q :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) k
  have hX_meas (k : ℕ) : Measurable (X k) :=
    (measurable_of_countable (oneHotVec (r := r))).comp (measurable_pi_apply k)
  have hmap0 : P.map (X 0) =
      (TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean := by
    have hcomp : X 0 = oneHotVec ∘ (fun x : ℕ → Fin r ↦ x 0) := rfl
    rw [hcomp, ← Measure.map_map (measurable_of_countable (oneHotVec (r := r)))
      (measurable_pi_apply 0), (heval 0).map_eq, map_oneHotVec_categoricalMeasure p]
  have hindep : iIndepFun X P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi _).comp (fun _ ↦ oneHotVec)
      (fun _ ↦ measurable_of_countable _)
  have hident (k : ℕ) : IdentDistrib (X k) (X 0) P P :=
    (Measure.identDistrib_eval_infinitePi Q k 0).comp (measurable_of_countable (oneHotVec (r := r)))
  have hLp : MemLp (X 0) 2 P := by
    change MemLp (id ∘ X 0) 2 P
    rw [← memLp_map_measure_iff aestronglyMeasurable_id (hX_meas 0).aemeasurable, hmap0]
    exact TauCeti.Probability.memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 p
  have hmean : ∫ x, X 0 x ∂P = pVec p := by
    change ∫ x, id (X 0 x) ∂P = pVec p
    rw [← integral_map (hX_meas 0).aemeasurable aestronglyMeasurable_id, hmap0]
    simp [pVec_def]
  have hcov : TauCeti.covMatrix (P.map (X 0)) = multinomialCovMatrix p := by
    rw [hmap0, TauCeti.Probability.covMatrix_map_multinomialToEuclidean_multinomialMeasure,
      Nat.cast_one, one_smul]
    ext i j
    simp [multinomialCovMatrix_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0))))
      (multivariateGaussian 0 (multinomialCovMatrix p)) := by
    rw [hcov]; exact HasLaw.id
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hindep hident hLp hZ
  refine hclt.congr (fun n ↦ .of_forall fun x ↦ ?_) .rfl
  dsimp only
  rw [hmean, ← sqrt_smul_streamFreqVec_sub_eq n x p]

/-- Consistency in probability of `streamFreqVec` along any index sequence tending to `∞`. -/
theorem streamFreqVec_tendsto_measureReal_norm_sub_ge {r : ℕ} {ι : Type*}
    (p : Convexity.StdSimplex ℝ≥0 (Fin r)) {l : Filter ι} {n : ι → ℕ} (hn : Tendsto n l atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).real
      {x | ε ≤ ‖streamFreqVec (n k) x - pVec p‖}) l (𝓝 0) := by
  have hrate : Tendsto (fun k ↦ √(n k : ℝ)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hclt := (streamFreqVec_tendstoInDistribution p).comp_tendsto hn
  exact tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hrate hclt hε

private lemma continuousAt_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {x : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun z ↦ ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def trueV1Vec {r : ℕ} (z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∑ j : Fin r, z.1 j * ((1 + Real.log (z.1 j / z.2 j) - z.2 j / z.1 j) -
    ∑ i : Fin r, z.1 i * (1 + Real.log (z.1 i / z.2 i) - z.2 i / z.1 i)) ^ 2

private def paperV1Vec {r : ℕ} (z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) : ℝ :=
  ∑ j : Fin r, z.1 j * (1 - z.1 j) *
    ((1 + Real.log (z.1 j / z.2 j)) ^ 2 + (z.2 j / z.1 j) ^ 2) -
  2 * ∑ j : Fin r, ∑ i ∈ Finset.Iio j,
    (z.1 i * z.1 j * (1 + Real.log (z.1 i / z.2 i)) * (1 + Real.log (z.1 j / z.2 j)) +
      z.2 i * z.2 j)

private lemma trueV1Vec_eq_trueV1 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    trueV1Vec (pVec p, pVec q) = trueV1 p q := by
  rw [trueV1_eq_sum]; rfl

private lemma paperV1Vec_eq_paperV1 {r : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin r)) :
    paperV1Vec (pVec p, pVec q) = paperV1 p q := by
  rw [paperV1_def]; rfl

private lemma continuousAt_trueV1Vec {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) :
    ContinuousAt (trueV1Vec (r := r)) (pVec p, pVec q) := by
  have hpj (j : Fin r) : ContinuousAt (fun z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
      z.1 j) (pVec p, pVec q) :=
    ((EuclideanSpace.proj j).continuous.comp continuous_fst).continuousAt
  have hqj (j : Fin r) : ContinuousAt (fun z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
      z.2 j) (pVec p, pVec q) :=
    ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousAt
  have hdiv (j : Fin r) :
      ContinuousAt (fun z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
        z.1 j / z.2 j) (pVec p, pVec q) :=
    (hpj j).div (hqj j) (hq.ne_zero j)
  have hne (j : Fin r) : (pVec p).ofLp j / (pVec q).ofLp j ≠ 0 :=
    div_ne_zero (hp.ne_zero j) (hq.ne_zero j)
  have hlog (j : Fin r) :
      ContinuousAt (fun z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
        Real.log (z.1 j / z.2 j)) (pVec p, pVec q) :=
    ContinuousAt.comp (g := Real.log)
      (f := fun z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦ z.1 j / z.2 j)
      (Real.continuousAt_log (hne j)) (hdiv j)
  have hgrad (j : Fin r) :
      ContinuousAt (fun z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
        1 + Real.log (z.1 j / z.2 j) - z.2 j / z.1 j) (pVec p, pVec q) :=
    (continuousAt_const.add (hlog j)).sub ((hqj j).div (hpj j) (hp.ne_zero j))
  have hmean :
      ContinuousAt (fun z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
        ∑ i : Fin r, z.1 i * (1 + Real.log (z.1 i / z.2 i) - z.2 i / z.1 i))
        (pVec p, pVec q) :=
    continuousAt_finset_sum Finset.univ fun i _ ↦ (hpj i).mul (hgrad i)
  exact continuousAt_finset_sum Finset.univ fun j _ ↦ (hpj j).mul (((hgrad j).sub hmean).pow 2)

private lemma continuousAt_paperV1Vec {r : ℕ} {p q : Convexity.StdSimplex ℝ≥0 (Fin r)}
    (hp : IsPositiveSimplex p) (hq : IsPositiveSimplex q) :
    ContinuousAt (paperV1Vec (r := r)) (pVec p, pVec q) := by
  have hpj (j : Fin r) : ContinuousAt (fun z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
      z.1 j) (pVec p, pVec q) :=
    ((EuclideanSpace.proj j).continuous.comp continuous_fst).continuousAt
  have hqj (j : Fin r) : ContinuousAt (fun z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
      z.2 j) (pVec p, pVec q) :=
    ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousAt
  have hdiv (j : Fin r) :
      ContinuousAt (fun z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
        z.1 j / z.2 j) (pVec p, pVec q) :=
    (hpj j).div (hqj j) (hq.ne_zero j)
  have hne (j : Fin r) : (pVec p).ofLp j / (pVec q).ofLp j ≠ 0 :=
    div_ne_zero (hp.ne_zero j) (hq.ne_zero j)
  have hlog (j : Fin r) :
      ContinuousAt (fun z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦
        1 + Real.log (z.1 j / z.2 j)) (pVec p, pVec q) :=
    continuousAt_const.add
      (ContinuousAt.comp (g := Real.log)
        (f := fun z : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) ↦ z.1 j / z.2 j)
        (Real.continuousAt_log (hne j)) (hdiv j))
  refine (continuousAt_finset_sum Finset.univ fun j _ ↦ ?_).sub
    ((continuousAt_finset_sum Finset.univ fun j _ ↦
      continuousAt_finset_sum (Finset.Iio j) fun i _ ↦ ?_).const_mul 2)
  · exact ((hpj j).mul (continuousAt_const.sub (hpj j))).mul
      (((hlog j).pow 2).add (((hqj j).div (hpj j) (hp.ne_zero j)).pow 2))
  · exact ((((hpj i).mul (hpj j)).mul (hlog i)).mul (hlog j)).add ((hqj i).mul (hqj j))

private lemma measureReal_prod_fst {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure ν] (S : Set Ω₁) :
    (μ.prod ν).real {ω : Ω₁ × Ω₂ | ω.1 ∈ S} = μ.real S := by
  have heq : {ω : Ω₁ × Ω₂ | ω.1 ∈ S} = S ×ˢ Set.univ := by ext ⟨a, b⟩; simp
  rw [heq, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]

private lemma measureReal_prod_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : Set Ω₂) :
    (μ.prod ν).real {ω : Ω₁ × Ω₂ | ω.2 ∈ T} = ν.real T := by
  have heq : {ω : Ω₁ × Ω₂ | ω.2 ∈ T} = Set.univ ×ˢ T := by ext ⟨a, b⟩; simp
  rw [heq, measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]

private lemma tendsto_measureReal_abs_sub_ge_of_continuousAt_prod {r : ℕ} {ι : Type*}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    {F : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) → ℝ}
    (hF : ContinuousAt F (pVec p, pVec q)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ε ≤ |F (streamFreqVec (n k) ω.1, streamFreqVec (m k) ω.2) - F (pVec p, pVec q)|})
      l (𝓝 0) := by
  let Pp := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let Pq := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hF ε hε
  have hp_cons := streamFreqVec_tendsto_measureReal_norm_sub_ge p hn hδ_pos
  have hq_cons := streamFreqVec_tendsto_measureReal_norm_sub_ge q hm hδ_pos
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
    (by simpa only [add_zero] using hp_cons.add hq_cons)
  have hsub : {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ε ≤ |F (streamFreqVec (n k) ω.1, streamFreqVec (m k) ω.2) - F (pVec p, pVec q)|} ⊆
      {ω : (ℕ → Fin r) × (ℕ → Fin r) | δ ≤ ‖streamFreqVec (n k) ω.1 - pVec p‖} ∪
        {ω : (ℕ → Fin r) × (ℕ → Fin r) | δ ≤ ‖streamFreqVec (m k) ω.2 - pVec q‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hdist : dist (streamFreqVec (n k) ω.1, streamFreqVec (m k) ω.2) (pVec p, pVec q) < δ := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt hnot.1 hnot.2
    have hlt := hδ hdist
    rw [Real.dist_eq] at hlt
    exact not_le_of_gt hlt hω
  calc
    (Pp.prod Pq).real {ω |
        ε ≤ |F (streamFreqVec (n k) ω.1, streamFreqVec (m k) ω.2) - F (pVec p, pVec q)|}
        ≤ (Pp.prod Pq).real ({ω | δ ≤ ‖streamFreqVec (n k) ω.1 - pVec p‖} ∪
            {ω | δ ≤ ‖streamFreqVec (m k) ω.2 - pVec q‖}) := measureReal_mono hsub
    _ ≤ (Pp.prod Pq).real {ω | δ ≤ ‖streamFreqVec (n k) ω.1 - pVec p‖} +
          (Pp.prod Pq).real {ω | δ ≤ ‖streamFreqVec (m k) ω.2 - pVec q‖} :=
      measureReal_union_le _ _
    _ = Pp.real {x | δ ≤ ‖streamFreqVec (n k) x - pVec p‖} +
          Pq.real {y | δ ≤ ‖streamFreqVec (m k) y - pVec q‖} := by
      change (Pp.prod Pq).real {ω | ω.1 ∈ {x | δ ≤ ‖streamFreqVec (n k) x - pVec p‖}} +
          (Pp.prod Pq).real {ω | ω.2 ∈ {y | δ ≤ ‖streamFreqVec (m k) y - pVec q‖}} = _
      rw [measureReal_prod_fst Pp Pq, measureReal_prod_snd Pp Pq]

/-- Plug-in consistency in probability for `trueV1`. -/
theorem trueV1_streamSimplexOrSingle_tendsto_measureReal {r : ℕ} [NeZero r] {ι : Type*}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ε ≤ |trueV1 (streamSimplexOrSingle (n k) ω.1) (streamSimplexOrSingle (m k) ω.2) -
            trueV1 p q|})
      l (𝓝 0) := by
  have hvec := tendsto_measureReal_abs_sub_ge_of_continuousAt_prod hn hm
    (continuousAt_trueV1Vec hp hq) hε
  refine hvec.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hm.eventually (eventually_gt_atTop 0)] with k hnk hmk
  congr 1; ext ω
  have h1 : pVec (streamSimplexOrSingle (n k) ω.1) = streamFreqVec (n k) ω.1 := by
    ext j; simp [coe_weights_streamSimplexOrSingle_of_pos hnk]
  have h2 : pVec (streamSimplexOrSingle (m k) ω.2) = streamFreqVec (m k) ω.2 := by
    ext j; simp [coe_weights_streamSimplexOrSingle_of_pos hmk]
  simp only [Set.mem_ofPred_eq]
  rw [← h1, ← h2, trueV1Vec_eq_trueV1, trueV1Vec_eq_trueV1]

/-- Plug-in consistency in probability for `trueV2`. -/
theorem trueV2_streamSimplexOrSingle_tendsto_measureReal {r : ℕ} [NeZero r] {ι : Type*}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ε ≤ |trueV2 (streamSimplexOrSingle (n k) ω.1) (streamSimplexOrSingle (m k) ω.2) -
            trueV2 p q|})
      l (𝓝 0) := by
  let Pp := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let Pq := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q
  refine (trueV1_streamSimplexOrSingle_tendsto_measureReal hq hp hm hn hε).congr fun k ↦ ?_
  have hmp := Measure.measurePreserving_swap (μ := Pp) (ν := Pq)
  have hs : NullMeasurableSet
      {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ε ≤ |trueV1 (streamSimplexOrSingle (m k) ω.1) (streamSimplexOrSingle (n k) ω.2) -
          trueV1 q p|}
      (Pq.prod Pp) :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_trueV1 ((measurable_streamSimplexOrSingle (m k)).comp measurable_fst)
        ((measurable_streamSimplexOrSingle (n k)).comp measurable_snd)).sub_const
        _))).nullMeasurableSet
  have heq : Prod.swap ⁻¹' {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ε ≤ |trueV1 (streamSimplexOrSingle (m k) ω.1) (streamSimplexOrSingle (n k) ω.2) -
          trueV1 q p|} =
      {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ε ≤ |trueV2 (streamSimplexOrSingle (n k) ω.1) (streamSimplexOrSingle (m k) ω.2) -
          trueV2 p q|} := by
    ext ⟨x, y⟩; simp [trueV2_eq_trueV1]
  rw [measureReal_def, measureReal_def, ← hmp.measure_preimage hs, heq]

/-- Plug-in consistency in probability for `paperV1`. -/
theorem paperV1_streamSimplexOrSingle_tendsto_measureReal {r : ℕ} [NeZero r] {ι : Type*}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ε ≤ |paperV1 (streamSimplexOrSingle (n k) ω.1) (streamSimplexOrSingle (m k) ω.2) -
            paperV1 p q|})
      l (𝓝 0) := by
  have hvec := tendsto_measureReal_abs_sub_ge_of_continuousAt_prod hn hm
    (continuousAt_paperV1Vec hp hq) hε
  refine hvec.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hm.eventually (eventually_gt_atTop 0)] with k hnk hmk
  congr 1; ext ω
  have h1 : pVec (streamSimplexOrSingle (n k) ω.1) = streamFreqVec (n k) ω.1 := by
    ext j; simp [coe_weights_streamSimplexOrSingle_of_pos hnk]
  have h2 : pVec (streamSimplexOrSingle (m k) ω.2) = streamFreqVec (m k) ω.2 := by
    ext j; simp [coe_weights_streamSimplexOrSingle_of_pos hmk]
  simp only [Set.mem_ofPred_eq]
  rw [← h1, ← h2, paperV1Vec_eq_paperV1, paperV1Vec_eq_paperV1]

/-- Plug-in consistency in probability for `paperV2`. -/
theorem paperV2_streamSimplexOrSingle_tendsto_measureReal {r : ℕ} [NeZero r] {ι : Type*}
    {p q : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    (hq : IsPositiveSimplex q) {l : Filter ι} {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ε ≤ |paperV2 (streamSimplexOrSingle (n k) ω.1) (streamSimplexOrSingle (m k) ω.2) -
            paperV2 p q|})
      l (𝓝 0) := by
  let Pp := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let Pq := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q
  refine (paperV1_streamSimplexOrSingle_tendsto_measureReal hq hp hm hn hε).congr fun k ↦ ?_
  have hmp := Measure.measurePreserving_swap (μ := Pp) (ν := Pq)
  have hs : NullMeasurableSet
      {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ε ≤ |paperV1 (streamSimplexOrSingle (m k) ω.1) (streamSimplexOrSingle (n k) ω.2) -
          paperV1 q p|}
      (Pq.prod Pp) :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_paperV1 ((measurable_streamSimplexOrSingle (m k)).comp measurable_fst)
        ((measurable_streamSimplexOrSingle (n k)).comp measurable_snd)).sub_const
        _))).nullMeasurableSet
  have heq : Prod.swap ⁻¹' {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ε ≤ |paperV1 (streamSimplexOrSingle (m k) ω.1) (streamSimplexOrSingle (n k) ω.2) -
          paperV1 q p|} =
      {ω : (ℕ → Fin r) × (ℕ → Fin r) |
        ε ≤ |paperV2 (streamSimplexOrSingle (n k) ω.1) (streamSimplexOrSingle (m k) ω.2) -
          paperV2 p q|} := by
    ext ⟨x, y⟩; simp [paperV2_eq_paperV1]
  rw [measureReal_def, measureReal_def, ← hmp.measure_preimage hs, heq]

end SingleSampleMultinomialCLT

end Papers.arxiv_2309_13183

end
