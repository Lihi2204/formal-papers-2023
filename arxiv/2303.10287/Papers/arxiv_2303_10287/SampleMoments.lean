module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Levine, Donald Richards, Jianxi Su,
   "Non-Steepness and Maximum Likelihood Estimation Properties of the Truncated Multivariate
   Normal Distributions", arXiv:2303.10287 (v3), https://arxiv.org/abs/2303.10287. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ExponentialProjection
public import PaperLib.Statistics.Sufficiency.NeymanFisher
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2303_10287.MaximumLikelihood

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Sample Second Moment, Moment Cone $\mathcal{C}_d$, and Sufficiency

Formalization of the Section 4 and Section 7.3
sample-moment foundations and Theorem 4.1 (i)–(ii) in Levine,
Richards, and Su (`arXiv:2303.10287v3`) under standard Lean axioms: the sample second-moment
matrix $\mathbf{T}_2$, the moment parameter cone $\mathcal{C}_d$, the i.i.d. truncated normal
sample law, sufficiency of $(\mathbf{T}_1, \mathbf{T}_2)$, closedness, convexity, and interior
of $\mathcal{C}_d$, and convex-support containment.

## Main declarations

- Sample statistics, moment cone, and sample law:
  `Papers.arxiv_2303_10287.sampleSecondMoment`,
  `Papers.arxiv_2303_10287.sampleSecondMoment_def`,
  `Papers.arxiv_2303_10287.sampleSecondMoment_apply`,
  `Papers.arxiv_2303_10287.sampleSecondMoment_isSymm`,
  `Papers.arxiv_2303_10287.sampleSecondMoment_sub_outerProd_sampleMean`,
  `Papers.arxiv_2303_10287.sampleMomentSet`,
  `Papers.arxiv_2303_10287.mem_sampleMomentSet_iff`,
  `Papers.arxiv_2303_10287.truncNormSampleMeasure`,
  `Papers.arxiv_2303_10287.truncNormSampleMeasure_def`,
  `Papers.arxiv_2303_10287.isProbabilityMeasure_truncNormSampleMeasure`.
- Theorem 4.1 (i) (sufficiency of $(\mathbf{T}_1, \mathbf{T}_2)$):
  `Papers.arxiv_2303_10287.truncNormLogLik_eq_sufficient_trace`,
  `Papers.arxiv_2303_10287.isCondExpSufficientStatistic_sampleMoments`.
- Theorem 4.1 (ii) (geometry of $\mathcal{C}_d$ and convex support containment):
  `Papers.arxiv_2303_10287.isClosed_sampleMomentSet`,
  `Papers.arxiv_2303_10287.convex_sampleMomentSet`,
  `Papers.arxiv_2303_10287.interior_sampleMomentSet_eq`,
  `Papers.arxiv_2303_10287.sampleMoments_mem_sampleMomentSet`,
  `Papers.arxiv_2303_10287.convexSupport_sampleMoments_subset`,
  `Papers.arxiv_2303_10287.informationTheory_convexSupport_sampleMoments_subset`.

## Source correspondence

- `truncated_multivariate_normal_TEST_v6.tex` (`arXiv:2303.10287v3`,
  lines 467–491 and 906–938; `\label{thm_existence_mles}`):
  - Sample statistics, moment cone $\mathcal{C}_d$, and sample measure: `sampleSecondMoment`,
    `sampleSecondMoment_sub_outerProd_sampleMean`, `sampleMomentSet`, `truncNormSampleMeasure`,
    `isProbabilityMeasure_truncNormSampleMeasure`.
  - Theorem 4.1 (i): `truncNormLogLik_eq_sufficient_trace`,
    `isCondExpSufficientStatistic_sampleMoments`.
  - Theorem 4.1 (ii): `isClosed_sampleMomentSet`, `convex_sampleMomentSet`,
    `interior_sampleMomentSet_eq`, `sampleMoments_mem_sampleMomentSet`,
    `convexSupport_sampleMoments_subset`, `informationTheory_convexSupport_sampleMoments_subset`.
-/

public section

namespace Papers.arxiv_2303_10287

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix MatrixOrder

/-! ### Local Helper Lemmas -/

private lemma inner_toEuclideanLin_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i, ∑ j, A i j * u i * v j := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma finsupp_quadForm_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d →₀ ℝ) :
    (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * A i j * xj) =
      star (v : Fin d → ℝ) ⬝ᵥ A.mulVec (v : Fin d → ℝ) := by
  rw [Finsupp.sum_fintype v _ (fun _ ↦ by simp)]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype v _ (fun _ ↦ by simp)]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuous_finset_sum_local {X M ι : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_gaussKernel {d : ℕ} (PsiMat : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪w - μ, PsiMat.toEuclideanLin (w - μ)⟫)) :=
  Real.continuous_exp.comp (continuous_const.mul ((continuous_id.sub continuous_const).inner
    ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const))))

private lemma measurable_truncNormPDF_local {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    Measurable (truncNormPDF d μ S) := by
  rw [truncNormPDF_def]
  exact (continuous_const.mul (continuous_gaussKernel _ μ)).measurable.indicator
    (measurableSet_posOrthant d)

private lemma integrable_truncNormPDF_local {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    Integrable (truncNormPDF d μ S) volume := by
  rw [truncNormPDF_def, integrable_indicator_iff (measurableSet_posOrthant d)]
  change Integrable _ (volume.restrict (posOrthant d))
  rw [← orthantLebesgue_def]
  exact ((integrable_poly_mul_gaussKernel μ hS.inv (f := fun _ ↦ 1) continuous_const
    (a₂ := 0) (a₁ := 0) (a₀ := 1) fun _ ↦ by norm_num).congr
    (ae_of_all _ fun _ ↦ one_mul _)).const_mul _

private lemma posSemidef_outerProd {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (outerProd u u).PosSemidef := by
  refine ⟨outerProd_isSymm u, fun v ↦ ?_⟩
  rw [finsupp_quadForm_eq_dotProduct]
  have h : star (v : Fin d → ℝ) ⬝ᵥ (outerProd u u).mulVec (v : Fin d → ℝ) =
      (∑ i : Fin d, u i * v i) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, outerProd_apply, sq,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h]
  exact sq_nonneg _

private lemma posSemidef_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {A : ι → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k ∈ s, (A k).PosSemidef) :
    (∑ k ∈ s, A k).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hA k (Finset.mem_insert_of_mem hk))

private lemma continuous_outerProd_self (d : ℕ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ outerProd u u) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rw [show (fun u : EuclideanSpace ℝ (Fin d) ↦ outerProd u u i j) = fun u ↦ u i * u j from
    funext fun u ↦ outerProd_apply u u i j]
  exact (PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)

private lemma continuous_sampleMean (d n : ℕ) :
    Continuous (sampleMean (d := d) (n := n)) := by
  rw [show sampleMean (d := d) (n := n) = fun x ↦ ((n : ℝ)⁻¹) • ∑ j : Fin n, x j from
    funext sampleMean_def]
  have hsum : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin n, x j) :=
    continuous_finset_sum_local (Finset.univ : Finset (Fin n)) fun j _ ↦ continuous_apply j
  exact hsum.const_smul ((n : ℝ)⁻¹)

/-! ### Sample Second Moment, Moment Cone $\mathcal{C}_d$, and Sample Measure -/

/-- The sample second-moment matrix
$\mathbf{T}_2 = n^{-1} \sum_{j=1}^n \mathbf{x}_j \mathbf{x}_j'$. -/
noncomputable def sampleSecondMoment {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((n : ℝ)⁻¹) • ∑ j : Fin n, outerProd (x j) (x j)

theorem sampleSecondMoment_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleSecondMoment x = ((n : ℝ)⁻¹) • ∑ j : Fin n, outerProd (x j) (x j) := by
  rw [sampleSecondMoment]

@[simp]
theorem sampleSecondMoment_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    sampleSecondMoment x i j = ((n : ℝ)⁻¹) * ∑ k : Fin n, x k i * x k j := by
  rw [sampleSecondMoment_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ outerProd_apply (x k) (x k) i j

/-- `sampleSecondMoment x` is a symmetric matrix. -/
theorem sampleSecondMoment_isSymm {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (sampleSecondMoment x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sampleSecondMoment_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma continuous_sampleSecondMoment (d n : ℕ) :
    Continuous (sampleSecondMoment (d := d) (n := n)) := by
  rw [show sampleSecondMoment (d := d) (n := n) =
      fun x ↦ ((n : ℝ)⁻¹) • ∑ j : Fin n, outerProd (x j) (x j) from
    funext sampleSecondMoment_def]
  have hsum : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin n, outerProd (x j) (x j)) :=
    continuous_finset_sum_local (Finset.univ : Finset (Fin n))
      fun j _ ↦ (continuous_outerProd_self d).comp (continuous_apply j)
  exact hsum.const_smul ((n : ℝ)⁻¹)

/-- Classical variance decomposition $\mathbf{T}_2 - \mathbf{T}_1 \mathbf{T}_1' =
\mathbf{S}(\bar{\mathbf{x}})$. -/
theorem sampleSecondMoment_sub_outerProd_sampleMean {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleSecondMoment x - outerProd (sampleMean x) (sampleMean x) =
      sampleScatter x (sampleMean x) := by
  have h0 : sampleScatter x 0 = sampleSecondMoment x := by
    rw [sampleScatter_def, sampleSecondMoment_def]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hdecomp := sampleScatter_decomp hn x 0
  rw [h0, sub_zero] at hdecomp
  rw [hdecomp, add_sub_cancel_right]

/-- The moment parameter cone
$\mathcal{C}_d = \{(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathbb{R}_+^d \times
\mathcal{S}^{d \times d} : \boldsymbol{\Theta} \succeq \boldsymbol{\theta}\boldsymbol{\theta}'\}$
(closed nonnegative orthant in the first coordinate). -/
def sampleMomentSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) × SymMat d) :=
  {p | p.1 ∈ nonnegOrthant d ∧ outerProd p.1 p.1 ≤ (p.2 : Matrix (Fin d) (Fin d) ℝ)}

@[simp]
theorem mem_sampleMomentSet_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × SymMat d} :
    p ∈ sampleMomentSet d ↔
      p.1 ∈ nonnegOrthant d ∧ outerProd p.1 p.1 ≤ (p.2 : Matrix (Fin d) (Fin d) ℝ) := Iff.rfl

/-- Joint law of an i.i.d. sample $(\mathbf{X}_1, \ldots, \mathbf{X}_n)$ from the truncated
multivariate normal distribution $N_d(\boldsymbol{\mu}, \boldsymbol{\Sigma}; \mathbf{0})$. -/
noncomputable def truncNormSampleMeasure (d n : ℕ) (μ : EuclideanSpace ℝ (Fin d))
    (S : SymMat d) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (fun _ : Fin n ↦
    volume.withDensity (fun x ↦ ENNReal.ofReal (truncNormPDF d μ S x)))

theorem truncNormSampleMeasure_def (d n : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    truncNormSampleMeasure d n μ S =
      Measure.pi (fun _ : Fin n ↦
        volume.withDensity (fun x ↦ ENNReal.ofReal (truncNormPDF d μ S x))) := by
  rw [truncNormSampleMeasure]

private lemma isProbabilityMeasure_truncNormLaw {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : SymMat d} (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (truncNormPDF d μ S x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_truncNormPDF_local μ hS)
      (ae_of_all _ (truncNormPDF_nonneg μ hS)),
    integral_truncNormPDF μ hS, ENNReal.ofReal_one]

/-- For $\boldsymbol{\Sigma} > 0$, `truncNormSampleMeasure d n μ S` is a probability measure. -/
theorem isProbabilityMeasure_truncNormSampleMeasure {d n : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : SymMat d} (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    IsProbabilityMeasure (truncNormSampleMeasure d n μ S) := by
  rw [truncNormSampleMeasure_def]
  have : IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (truncNormPDF d μ S x))) :=
    isProbabilityMeasure_truncNormLaw μ hS
  infer_instance

/-! ### Theorem 4.1 (i): Log-Likelihood Factorization and Sufficiency -/

private lemma sampleScatter_eq_secondMoment_sub {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) :
    sampleScatter x μ =
      sampleSecondMoment x - outerProd (sampleMean x) μ - outerProd μ (sampleMean x) +
        outerProd μ μ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j
  simp only [sampleScatter_def, sampleSecondMoment_apply, sampleMean_def, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, outerProd_apply, smul_eq_mul,
    PiLp.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hexp : ∑ k : Fin n, (x k i - μ i) * (x k j - μ j) =
      (∑ k : Fin n, x k i * x k j) - (∑ k : Fin n, x k i) * μ j -
        μ i * (∑ k : Fin n, x k j) + (n : ℝ) * (μ i * μ j) := by
    have hsplit : ∀ k : Fin n, (x k i - μ i) * (x k j - μ j) =
        x k i * x k j - x k i * μ j - μ i * x k j + μ i * μ j := fun _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexp]
  field_simp [hn_ne]

private lemma sum_quadForm_eq_trace_sampleScatter {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (∑ j : Fin n, ⟪x j - μ, A.toEuclideanLin (x j - μ)⟫) =
      (n : ℝ) * Matrix.trace (A * sampleScatter x μ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htr : Matrix.trace (A * sampleScatter x μ) =
      ((n : ℝ)⁻¹) * ∑ k : Fin n, ⟪x k - μ, A.toEuclideanLin (x k - μ)⟫ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sampleScatter_def, Matrix.smul_apply,
      Matrix.sum_apply, outerProd_apply, smul_eq_mul, inner_toEuclideanLin_sum, Finset.mul_sum]
    simp_rw [Finset.sum_comm (f := fun (b : Fin d) (k : Fin n) ↦ _)]
    exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htr]
  field_simp [hn_ne]

/-- Log-likelihood representation in terms of the sufficient statistics
$(\mathbf{T}_1, \mathbf{T}_2)$ (Theorem `\label{thm_existence_mles}` (i)):
$\ell(\boldsymbol{\mu}, \boldsymbol{\Sigma}) = -n \log C(\boldsymbol{\mu}, \boldsymbol{\Sigma}) -
\frac{1}{2} n \mathrm{tr}\left(\boldsymbol{\Sigma}^{-1}(\mathbf{T}_2 -
\mathbf{T}_1 \boldsymbol{\mu}' - \boldsymbol{\mu}\mathbf{T}_1' +
\boldsymbol{\mu}\boldsymbol{\mu}')\right)$. -/
theorem truncNormLogLik_eq_sufficient_trace {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    truncNormLogLik x μ S =
      -(n : ℝ) * Real.log (truncNormNormConst d μ S) -
        (1 / 2 : ℝ) * (n : ℝ) *
          Matrix.trace ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹ *
            (sampleSecondMoment x - outerProd (sampleMean x) μ -
              outerProd μ (sampleMean x) + outerProd μ μ)) := by
  rw [truncNormLogLik_def,
    sum_quadForm_eq_trace_sampleScatter hn x μ (S : Matrix (Fin d) (Fin d) ℝ)⁻¹,
    sampleScatter_eq_secondMoment_sub hn x μ]
  ring

/-- Theorem `\label{thm_existence_mles}` (i): the pair $(\mathbf{T}_1, \mathbf{T}_2) =
(\bar{\mathbf{x}}, n^{-1}\sum_{j=1}^n \mathbf{x}_j \mathbf{x}_j')$ is a sufficient statistic for
$(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ across all $\boldsymbol{\mu} \in \mathbb{R}^d$ and
positive definite $\boldsymbol{\Sigma} \in \mathcal{S}_{++}^d$. -/
theorem isCondExpSufficientStatistic_sampleMoments (d n : ℕ) :
    ProbabilityTheory.IsCondExpSufficientStatistic
      (fun p : {p : EuclideanSpace ℝ (Fin d) × SymMat d //
          (p.2 : Matrix (Fin d) (Fin d) ℝ).PosDef} ↦
        truncNormSampleMeasure d n p.1.1 p.1.2)
      (fun x ↦ (sampleMean x, sampleSecondMoment x)) := by
  have : ∀ p : {p : EuclideanSpace ℝ (Fin d) × SymMat d //
      (p.2 : Matrix (Fin d) (Fin d) ℝ).PosDef},
      IsProbabilityMeasure (truncNormSampleMeasure d n p.1.1 p.1.2) :=
    fun p ↦ isProbabilityMeasure_truncNormSampleMeasure p.1.1 p.2
  let T : (Fin n → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
    fun x ↦ (sampleMean x, sampleSecondMoment x)
  have hT_meas : Measurable T :=
    ((continuous_sampleMean d n).prodMk (continuous_sampleSecondMoment d n)).measurable
  let posSet : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {x | ∀ j, x j ∈ posOrthant d}
  have hposSet_meas : MeasurableSet posSet := by
    have heq : posSet = ⋂ j : Fin n, (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ x j) ⁻¹'
        posOrthant d := by ext x; simp [posSet]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) (measurableSet_posOrthant d)
  let h : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := posSet.indicator (fun _ ↦ 1)
  have hh_meas : Measurable h := measurable_const.indicator hposSet_meas
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ProbabilityTheory.neyman_fisher_factorization
      (μ := Measure.pi (fun _ : Fin 0 ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))))
      hT_meas (g := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const) (fun _ _ ↦ zero_le_one)
      (h := fun _ ↦ (1 : ℝ)) measurable_const fun p ↦ ?_
    rw [truncNormSampleMeasure_def]
    have : ∀ _ : Fin 0, SigmaFinite
        (volume.withDensity (fun x ↦ ENNReal.ofReal (truncNormPDF d p.1.1 p.1.2 x))) :=
      fun i ↦ Fin.elim0 i
    rw [TauCeti.pi_withDensity (fun _ : Fin 0 ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun _ ↦ (measurable_truncNormPDF_local p.1.1 p.1.2).ennreal_ofReal)]
    simp
  · let g : {p : EuclideanSpace ℝ (Fin d) × SymMat d //
          (p.2 : Matrix (Fin d) (Fin d) ℝ).PosDef} →
        EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ → ℝ :=
      fun p t ↦ (truncNormNormConst d p.1.1 p.1.2)⁻¹ ^ n *
        Real.exp (-(1 / 2 : ℝ) * (n : ℝ) *
          Matrix.trace ((p.1.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹ *
            (t.2 - outerProd t.1 p.1.1 - outerProd p.1.1 t.1 + outerProd p.1.1 p.1.1)))
    have hg_meas : ∀ p, Measurable (g p) := fun p ↦ by
      have h1 : Continuous (fun t : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
          outerProd t.1 p.1.1) := continuous_matrix fun i j ↦ by
        rw [show (fun t : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
            outerProd t.1 p.1.1 i j) = fun t ↦ t.1 i * p.1.1 j from
          funext fun t ↦ outerProd_apply t.1 p.1.1 i j]
        exact ((PiLp.continuous_apply 2 _ i).comp continuous_fst).mul continuous_const
      have h2 : Continuous (fun t : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
          outerProd p.1.1 t.1) := continuous_matrix fun i j ↦ by
        rw [show (fun t : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
            outerProd p.1.1 t.1 i j) = fun t ↦ p.1.1 i * t.1 j from
          funext fun t ↦ outerProd_apply p.1.1 t.1 i j]
        exact continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp continuous_fst)
      have hcont_t : Continuous (fun t : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
          t.2 - outerProd t.1 p.1.1 - outerProd p.1.1 t.1 + outerProd p.1.1 p.1.1) :=
        ((continuous_snd.sub h1).sub h2).add continuous_const
      have hcont_tr : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦
          Matrix.trace ((p.1.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹ * A)) :=
        (continuous_const.matrix_mul continuous_id).matrix_trace
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (hcont_tr.comp hcont_t)))).measurable
    have hg_nn : ∀ p t, 0 ≤ g p t := fun p t ↦
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (truncNormNormConst_pos p.1.1 p.2).le) n)
        (Real.exp_nonneg _)
    refine ProbabilityTheory.neyman_fisher_factorization
      (μ := Measure.pi (fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))))
      hT_meas hg_meas hg_nn hh_meas fun p ↦ ?_
    rw [truncNormSampleMeasure_def]
    have : IsProbabilityMeasure
        (volume.withDensity (fun x ↦ ENNReal.ofReal (truncNormPDF d p.1.1 p.1.2 x))) :=
      isProbabilityMeasure_truncNormLaw p.1.1 p.2
    rw [TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun _ ↦ (measurable_truncNormPDF_local p.1.1 p.1.2).ennreal_ofReal)]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ truncNormPDF_nonneg p.1.1 p.2 (x j))]
    congr 1
    by_cases hx : x ∈ posSet
    · have hprod : ∏ j : Fin n, truncNormPDF d p.1.1 p.1.2 (x j) =
          (truncNormNormConst d p.1.1 p.1.2)⁻¹ ^ n *
            Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n,
              ⟪x j - p.1.1,
                (p.1.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (x j - p.1.1)⟫) := by
        have hterm : ∀ j : Fin n, truncNormPDF d p.1.1 p.1.2 (x j) =
            (truncNormNormConst d p.1.1 p.1.2)⁻¹ *
              Real.exp (-(1 / 2 : ℝ) *
                ⟪x j - p.1.1,
                  (p.1.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (x j - p.1.1)⟫) :=
          fun j ↦ truncNormPDF_of_mem p.1.1 p.1.2 (hx j)
        simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum]
      rw [hprod, sum_quadForm_eq_trace_sampleScatter hn x p.1.1
          (p.1.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹,
        sampleScatter_eq_secondMoment_sub hn x p.1.1]
      simp only [h, indicator_of_mem hx, mul_one, g, mul_assoc]
    · simp only [h, indicator_of_notMem hx, mul_zero]
      have hex : ∃ j : Fin n, x j ∉ posOrthant d := by
        by_contra hall; push Not at hall; exact hx hall
      obtain ⟨j₀, hj₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (truncNormPDF_of_notMem p.1.1 p.1.2 hj₀)

/-! ### Theorem 4.1 (ii): Closedness, Convexity, Interior, and Convex Support -/

/-- Theorem `\label{thm_existence_mles}` (ii): $\mathcal{C}_d$ is closed. -/
theorem isClosed_sampleMomentSet (d : ℕ) : IsClosed (sampleMomentSet d) := by
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin d) × SymMat d | p.1 ∈ nonnegOrthant d} := by
    rw [show {p : EuclideanSpace ℝ (Fin d) × SymMat d | p.1 ∈ nonnegOrthant d} =
        ⋂ i : Fin d, {p : EuclideanSpace ℝ (Fin d) × SymMat d | 0 ≤ p.1 i} by ext p; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const
      ((PiLp.continuous_apply 2 _ i).comp continuous_fst)
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin d) × SymMat d |
      outerProd p.1 p.1 ≤ (p.2 : Matrix (Fin d) (Fin d) ℝ)} := by
    have hdiff_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × SymMat d ↦
        (p.2 : Matrix (Fin d) (Fin d) ℝ) - outerProd p.1 p.1) :=
      (continuous_subtype_val.comp continuous_snd).sub
        ((continuous_outerProd_self d).comp continuous_fst)
    have hpsd_closed : IsClosed {A : Matrix (Fin d) (Fin d) ℝ | A.PosSemidef} := by
      have heq : {A : Matrix (Fin d) (Fin d) ℝ | A.PosSemidef} =
          {A : Matrix (Fin d) (Fin d) ℝ | Aᴴ = A} ∩
            ⋂ v : Fin d →₀ ℝ, {A : Matrix (Fin d) (Fin d) ℝ |
              0 ≤ star (v : Fin d → ℝ) ⬝ᵥ A.mulVec (v : Fin d → ℝ)} := by
        ext A
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Matrix.PosSemidef, Matrix.IsHermitian]
        exact and_congr_right fun _ ↦ forall_congr' fun v ↦ by
          rw [finsupp_quadForm_eq_dotProduct]
      rw [heq]
      refine IsClosed.inter ?_ (isClosed_iInter fun v ↦ ?_)
      · exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
      · have hq : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦
            star (v : Fin d → ℝ) ⬝ᵥ A.mulVec (v : Fin d → ℝ)) := by
          simp only [star_trivial, dotProduct, Matrix.mulVec]
          exact continuous_finset_sum_local (Finset.univ : Finset (Fin d)) fun i _ ↦
            continuous_const.mul (continuous_finset_sum_local (Finset.univ : Finset (Fin d))
              fun j _ ↦ (continuous_id.matrix_elem i j).mul continuous_const)
        exact isClosed_le continuous_const hq
    rw [show {p : EuclideanSpace ℝ (Fin d) × SymMat d |
          outerProd p.1 p.1 ≤ (p.2 : Matrix (Fin d) (Fin d) ℝ)} =
        (fun p : EuclideanSpace ℝ (Fin d) × SymMat d ↦
          (p.2 : Matrix (Fin d) (Fin d) ℝ) - outerProd p.1 p.1) ⁻¹'
          {A : Matrix (Fin d) (Fin d) ℝ | A.PosSemidef} by ext p; simp [Matrix.le_iff]]
    exact hpsd_closed.preimage hdiff_cont
  exact h1.inter h2

/-- Theorem `\label{thm_existence_mles}` (ii): $\mathcal{C}_d$ is convex. -/
theorem convex_sampleMomentSet (d : ℕ) : Convex ℝ (sampleMomentSet d) := by
  rintro ⟨θ₁, M₁⟩ h₁ ⟨θ₂, M₂⟩ h₂ a b ha hb hab
  rw [mem_sampleMomentSet_iff] at h₁ h₂ ⊢
  refine ⟨mem_nonnegOrthant_iff.mpr fun i ↦ ?_, ?_⟩
  · change 0 ≤ a * θ₁ i + b * θ₂ i
    exact add_nonneg (mul_nonneg ha (mem_nonnegOrthant_iff.mp h₁.1 i))
      (mul_nonneg hb (mem_nonnegOrthant_iff.mp h₂.1 i))
  · rw [Matrix.le_iff] at h₁ h₂ ⊢
    have hdecomp :
        ((a • M₁ + b • M₂ : SymMat d) : Matrix (Fin d) (Fin d) ℝ) -
            outerProd (a • θ₁ + b • θ₂) (a • θ₁ + b • θ₂) =
          a • ((M₁ : Matrix (Fin d) (Fin d) ℝ) - outerProd θ₁ θ₁) +
            b • ((M₂ : Matrix (Fin d) (Fin d) ℝ) - outerProd θ₂ θ₂) +
            (a * b) • outerProd (θ₁ - θ₂) (θ₁ - θ₂) := by
      ext i j
      simp only [AddSubgroup.coe_add, selfAdjoint.val_smul, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, outerProd_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      rw [show b = 1 - a by linarith]
      ring
    change ((a • M₁ + b • M₂ : SymMat d) : Matrix (Fin d) (Fin d) ℝ) -
        outerProd (a • θ₁ + b • θ₂) (a • θ₁ + b • θ₂) |>.PosSemidef
    rw [hdecomp]
    exact ((h₁.2.smul ha).add (h₂.2.smul hb)).add ((posSemidef_outerProd (θ₁ - θ₂)).smul
      (mul_nonneg ha hb))

/-- Exact characterization of the interior of $\mathcal{C}_d$:
$\mathrm{Int}(\mathcal{C}_d) = \{(\boldsymbol{\theta}, \boldsymbol{\Theta}) :
\boldsymbol{\theta} > \mathbf{0} \text{ and } \boldsymbol{\Theta} -
\boldsymbol{\theta}\boldsymbol{\theta}' > 0\}$. -/
theorem interior_sampleMomentSet_eq (d : ℕ) :
    interior (sampleMomentSet d) =
      {p | p.1 ∈ posOrthant d ∧
        ((p.2 : Matrix (Fin d) (Fin d) ℝ) - outerProd p.1 p.1).PosDef} := by
  ext p
  constructor
  · intro hp
    have hnhds : sampleMomentSet d ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hp
    refine ⟨mem_posOrthant_iff.mpr fun i ↦ ?_, ?_⟩
    · let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
      let q : ℝ → EuclideanSpace ℝ (Fin d) × SymMat d := fun t ↦
        (p.1 - t • e_i,
          p.2 + mkSymMat (outerProd (p.1 - t • e_i) (p.1 - t • e_i) - outerProd p.1 p.1)
            ((outerProd_isSymm _).sub (outerProd_isSymm _)))
      have hq_cont : Continuous q := by
        refine (continuous_const.sub (continuous_id.smul continuous_const)).prodMk
          (continuous_const.add (continuous_induced_rng.mpr ?_))
        rw [show ((fun A : SymMat d ↦ (A : Matrix (Fin d) (Fin d) ℝ)) ∘ fun t : ℝ ↦
              mkSymMat (outerProd (p.1 - t • e_i) (p.1 - t • e_i) - outerProd p.1 p.1)
                ((outerProd_isSymm _).sub (outerProd_isSymm _))) =
            fun t : ℝ ↦ outerProd (p.1 - t • e_i) (p.1 - t • e_i) - outerProd p.1 p.1 from
          funext fun t ↦ coe_mkSymMat _ _]
        exact ((continuous_outerProd_self d).comp
          (continuous_const.sub (continuous_id.smul continuous_const))).sub continuous_const
      have hq0 : q 0 = p := Prod.ext (by simp [q]) (Subtype.ext (by simp [q]))
      have htend : Tendsto q (𝓝 (0 : ℝ)) (𝓝 p) := by
        simpa [hq0] using (hq_cont.continuousAt (x := (0 : ℝ))).tendsto
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (htend.eventually hnhds)
      have hmem := hball (y := δ / 2) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      have hnn := mem_nonnegOrthant_iff.mp (mem_sampleMomentSet_iff.mp hmem).1 i
      change 0 ≤ p.1 i - (δ / 2) * e_i i at hnn
      have hei : e_i i = 1 := by simp [e_i]
      rw [hei, mul_one] at hnn; linarith
    · let r : ℝ → EuclideanSpace ℝ (Fin d) × SymMat d := fun t ↦
        (p.1, p.2 - t • mkSymMat 1 Matrix.isSymm_one)
      have hr_cont : Continuous r := by
        refine continuous_const.prodMk (continuous_const.sub (continuous_induced_rng.mpr ?_))
        rw [show ((fun A : SymMat d ↦ (A : Matrix (Fin d) (Fin d) ℝ)) ∘ fun t : ℝ ↦
              t • mkSymMat 1 Matrix.isSymm_one) =
            fun t : ℝ ↦ t • (1 : Matrix (Fin d) (Fin d) ℝ) from funext fun t ↦ by simp]
        exact continuous_id.smul continuous_const
      have hr0 : r 0 = p := Prod.ext rfl (Subtype.ext (by simp [r]))
      have htend : Tendsto r (𝓝 (0 : ℝ)) (𝓝 p) := by
        simpa [hr0] using (hr_cont.continuousAt (x := (0 : ℝ))).tendsto
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (htend.eventually hnhds)
      have hmem := hball (y := δ / 2) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      have hpsd : (((p.2 : Matrix (Fin d) (Fin d) ℝ) -
          (δ / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) - outerProd p.1 p.1).PosSemidef := by
        have hle := (mem_sampleMomentSet_iff.mp hmem).2
        rw [Matrix.le_iff] at hle; simpa [r] using hle
      have hpd : ((δ / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
        (Matrix.PosDef.one (n := Fin d) (R := ℝ)).smul (half_pos hδ)
      rw [show (p.2 : Matrix (Fin d) (Fin d) ℝ) - outerProd p.1 p.1 =
          (δ / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
            (((p.2 : Matrix (Fin d) (Fin d) ℝ) -
              (δ / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) - outerProd p.1 p.1) by abel]
      exact hpd.add_posSemidef hpsd
  · intro hp
    let U : Set (EuclideanSpace ℝ (Fin d) × SymMat d) :=
      {q | q.1 ∈ posOrthant d ∧
        ((q.2 : Matrix (Fin d) (Fin d) ℝ) - outerProd q.1 q.1).PosDef}
    have hU_sub : U ⊆ sampleMomentSet d := fun q hq ↦
      ⟨mem_nonnegOrthant_iff.mpr fun i ↦ (mem_posOrthant_iff.mp hq.1 i).le,
        Matrix.le_iff.mpr hq.2.posSemidef⟩
    have hU_open : IsOpen U := by
      let diffSym : EuclideanSpace ℝ (Fin d) × SymMat d → SymMat d := fun q ↦
        q.2 - mkSymMat (outerProd q.1 q.1) (outerProd_isSymm q.1)
      have hdiff_cont : Continuous diffSym := continuous_induced_rng.mpr (by
        rw [show ((fun A : SymMat d ↦ (A : Matrix (Fin d) (Fin d) ℝ)) ∘ diffSym) =
            fun q : EuclideanSpace ℝ (Fin d) × SymMat d ↦
              (q.2 : Matrix (Fin d) (Fin d) ℝ) - outerProd q.1 q.1 from funext fun q ↦ by
            simp [diffSym]]
        exact (continuous_subtype_val.comp continuous_snd).sub
          ((continuous_outerProd_self d).comp continuous_fst))
      have h2 : IsOpen {q : EuclideanSpace ℝ (Fin d) × SymMat d |
          ((q.2 : Matrix (Fin d) (Fin d) ℝ) - outerProd q.1 q.1).PosDef} := by
        rw [show {q : EuclideanSpace ℝ (Fin d) × SymMat d |
              ((q.2 : Matrix (Fin d) (Fin d) ℝ) - outerProd q.1 q.1).PosDef} =
            diffSym ⁻¹' {A : SymMat d | (A : Matrix (Fin d) (Fin d) ℝ).PosDef} by
          ext q; simp [diffSym]]
        exact (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin d) (𝕜 := ℝ)).preimage
          hdiff_cont
      exact ((isOpen_posOrthant d).preimage continuous_fst).inter h2
    exact interior_maximal hU_sub hU_open hp

/-- For any sample in the closed nonnegative orthant with $n \ge 1$, the pair
$(\mathbf{T}_1, \mathbf{T}_2)$ belongs to $\mathcal{C}_d$. -/
theorem sampleMoments_mem_sampleMomentSet {d n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ j, x j ∈ nonnegOrthant d) :
    (sampleMean x, mkSymMat (sampleSecondMoment x) (sampleSecondMoment_isSymm x)) ∈
      sampleMomentSet d := by
  rw [mem_sampleMomentSet_iff, coe_mkSymMat, Matrix.le_iff,
    sampleSecondMoment_sub_outerProd_sampleMean hn x]
  refine ⟨mem_nonnegOrthant_iff.mpr fun i ↦ ?_, ?_⟩
  · rw [sampleMean_def, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun j _ ↦ mem_nonnegOrthant_iff.mp (hx j) i)
  · rw [sampleScatter_def]
    exact (posSemidef_finset_sum Finset.univ fun j _ ↦
      posSemidef_outerProd (x j - sampleMean x)).smul (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma ae_mem_posOrthant_truncNormSampleMeasure {d n : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    ∀ᵐ x ∂(truncNormSampleMeasure d n μ S), ∀ j : Fin n, x j ∈ posOrthant d := by
  rw [truncNormSampleMeasure_def]
  have : IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (truncNormPDF d μ S x))) :=
    isProbabilityMeasure_truncNormLaw μ hS
  rw [TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (fun _ ↦ (measurable_truncNormPDF_local μ S).ennreal_ofReal)]
  have hprod_meas : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ∏ j : Fin n, ENNReal.ofReal (truncNormPDF d μ S (x j))) :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_truncNormPDF_local μ S).ennreal_ofReal.comp (measurable_pi_apply j)
  rw [MeasureTheory.ae_withDensity_iff hprod_meas]
  refine ae_of_all _ fun x hx j ↦ ?_
  by_contra hnot
  exact hx (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [truncNormPDF_of_notMem μ S hnot]))

/-- Theorem `\label{thm_existence_mles}` (ii): $\mathcal{C}_d$ contains the convex support
(closed convex hull of the support) of the distribution of $(\mathbf{T}_1, \mathbf{T}_2)$. -/
theorem convexSupport_sampleMoments_subset {d n : ℕ} (hn : 1 ≤ n)
    (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    closure (convexHull ℝ (Measure.support
      ((truncNormSampleMeasure d n μ S).map
        (fun x ↦ (sampleMean x, mkSymMat (sampleSecondMoment x)
          (sampleSecondMoment_isSymm x)))))) ⊆
      sampleMomentSet d := by
  let Φ : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) × SymMat d :=
    fun x ↦ (sampleMean x, mkSymMat (sampleSecondMoment x) (sampleSecondMoment_isSymm x))
  have hΦ_cont : Continuous Φ :=
    (continuous_sampleMean d n).prodMk (continuous_induced_rng.mpr (by
      rw [show ((fun A : SymMat d ↦ (A : Matrix (Fin d) (Fin d) ℝ)) ∘
            fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
              mkSymMat (sampleSecondMoment x) (sampleSecondMoment_isSymm x)) =
          sampleSecondMoment from funext fun x ↦ coe_mkSymMat _ _]
      exact continuous_sampleSecondMoment d n))
  have hae_map : sampleMomentSet d ∈ ae ((truncNormSampleMeasure d n μ S).map Φ) := by
    refine (ae_map_iff (p := fun q ↦ q ∈ sampleMomentSet d) hΦ_cont.measurable.aemeasurable
      (isClosed_sampleMomentSet d).measurableSet).mpr ?_
    filter_upwards [ae_mem_posOrthant_truncNormSampleMeasure (n := n) μ hS] with x hx
    exact sampleMoments_mem_sampleMomentSet hn fun j ↦
      mem_nonnegOrthant_iff.mpr fun i ↦ (mem_posOrthant_iff.mp (hx j) i).le
  exact closure_minimal
    (convexHull_min (Measure.support_subset_of_isClosed (isClosed_sampleMomentSet d) hae_map)
      (convex_sampleMomentSet d))
    (isClosed_sampleMomentSet d)

section ConvexSupportCanonical

open scoped Matrix.Norms.Frobenius

/-- Canonical `InformationTheory.convexSupport` form of Theorem `\label{thm_existence_mles}` (ii):
under the Frobenius norm on `SymMat d`, the closed convex support of
$(\mathbf{T}_1, \mathbf{T}_2)$ is contained in $\mathcal{C}_d$. -/
theorem informationTheory_convexSupport_sampleMoments_subset {d n : ℕ} (hn : 1 ≤ n)
    (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    InformationTheory.convexSupport (truncNormSampleMeasure d n μ S)
      (fun x ↦ (sampleMean x, mkSymMat (sampleSecondMoment x)
        (sampleSecondMoment_isSymm x))) ⊆
      sampleMomentSet d := by
  rw [InformationTheory.convexSupport_def]
  exact convexSupport_sampleMoments_subset hn μ hS

end ConvexSupportCanonical

end Papers.arxiv_2303_10287
