module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards, "Complete
   Asymptotic Expansions and the High-Dimensional Bingham Distributions", arXiv:2303.10290,
   https://arxiv.org/abs/2303.10290v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2303_10290.Defs
public import Papers.arxiv_2303_10290.GradientTailBounds
public import Papers.arxiv_2303_10290.MatrixGradient
public import Papers.arxiv_2303_10290.PochhammerBounds
public import Papers.arxiv_2303_10290.SphereMoments
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2303_10290.GeneratingFunctions

/-!
# Bingham Distribution Covariance Identity, Termwise Differentiation, and Remainder Criteria

Positivity and probability measure instance for the Bingham distribution with respect to
`TauCeti.Probability.uniformSphereMeasure`, antipodal symmetry and zero mean, differentiation
under the spherical integral, exact covariance matrix and bilinear-form identities via
`TauCeti.covMatrix`, termwise differentiation of the zonal polynomial series for $\Psi_d(\Sigma)$
and $R_m(\Sigma)$, remainder-bound comparison criteria, and counterexamples to two algebraic
discrepancies in `arXiv:2303.10290`.

## Main declarations

- `binghamNormalizingConst_pos` and `instIsProbabilityMeasureBinghamMeasure`: strict positivity of
  $\Psi_d(\Sigma)$ and probability measure instance for `binghamMeasure d S`.
- `bingham_neg_hasLaw` and `bingham_mean_eq_zero`: antipodal invariance of the Bingham law and
  vanishing Bochner expectation $\int_\Omega X\,\mathrm{d}P = 0$.
- `symMatrixGrad_binghamNormalizingConst`: differentiation under the integral on
  $\mathcal{S}^{d-1}$.
- `covMatrix_map_apply`, `covMatrix_bingham_eq`, `binghamNormalizingConst_smul_covMatrix`, and
  `covarianceBilin_bingham_eq`: coordinate covariance representation, exact covariance identity
  $\mathrm{Cov}(X) = [\Psi_d(\Sigma)]^{-1}\nabla \Psi_d(\Sigma)$, and bilinear-form
  counterpart.
- `symMatrixGrad_binghamNormalizingConst_eq_tsum`,
  `symMatrixGrad_binghamNormalizingConst_eq_partial_sum_add_remainder`, and
  `symMatrixGrad_binghamTailRemainder`: termwise differentiation of $\Psi_d(\Sigma)$ and
  $\nabla R_m(\Sigma)$.
- `bingham_cov_alpha_cases`: piecewise evaluation of the covariance expansion remainder exponent.
- `normalizingBound_le_gradBound_iff` and `gradBound_le_normalizingBound_iff`: sharp criteria
  comparing the remainder bounds for $|R_m(\Sigma)|$ and
  $\|\nabla R_m(\Sigma)\|$.
- `erratum_compare_tables_counterexample` and `erratum_l2_m3_algebra_counterexample`: explicit
  counterexamples documenting two algebraic discrepancies in `arXiv:2303.10290`.

## Source correspondence

- `main.tex` (`arXiv:2303.10290`), Sections 1, 3, and 4:
  `\label{eq_Bingham_pdf}`, and `\label{eq_compare_tables}`.
-/

public section

open Filter Asymptotics MeasureTheory TauCeti.Probability
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2303_10290

/-! ### Positivity, Antipodal Symmetry, and Mean of the Bingham Distribution -/

private lemma continuous_quadForm {d : ℕ} :
    Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      quadForm p.1 p.2) := by
  simp only [quadForm_apply]
  fun_prop

private lemma binghamPdf_nonneg (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (x : UnitSphere d) :
    0 ≤ binghamPdf d S x := by
  rw [binghamPdf_apply, binghamNormalizingConst_def]
  exact mul_nonneg (inv_nonneg.mpr (integral_nonneg fun _ ↦ Real.exp_nonneg _))
    (Real.exp_nonneg _)

private lemma measurable_binghamPdf (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (binghamPdf d S) := by
  have heq : binghamPdf d S =
      fun x ↦ (binghamNormalizingConst d S)⁻¹ * Real.exp (quadForm S x.1) :=
    funext fun x ↦ binghamPdf_apply d S x
  rw [heq]
  exact ((continuous_quadForm.comp
    (continuous_const.prodMk continuous_subtype_val)).rexp.const_mul _).measurable

private lemma integrable_binghamPdf (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (binghamPdf d S) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have : CompactSpace (UnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont : Continuous (binghamPdf d S) := by
    have heq : binghamPdf d S =
        fun x ↦ (binghamNormalizingConst d S)⁻¹ * Real.exp (quadForm S x.1) :=
      funext fun x ↦ binghamPdf_apply d S x
    rw [heq]
    have hq : Continuous (fun x : UnitSphere d ↦ quadForm S x.1) := by
      simp only [quadForm_apply]
      fun_prop
    exact continuous_const.mul hq.rexp
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Strict positivity of $\Psi_d(S)$ for every $d \ge 1$ and every real matrix $S$. -/
theorem binghamNormalizingConst_pos (d : ℕ) [NeZero d] (S : Matrix (Fin d) (Fin d) ℝ) :
    0 < binghamNormalizingConst d S := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0, fun h ↦ by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩) h⟩⟩
  have : CompactSpace (UnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont_q : Continuous (fun x : UnitSphere d ↦ quadForm S x.1) := by
    simp only [quadForm_apply]
    fun_prop
  have hint_exp :
      Integrable (fun x : UnitSphere d ↦ Real.exp (quadForm S x.1))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    hcont_q.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [binghamNormalizingConst_def]
  exact integral_exp_pos hint_exp

/-- The Bingham measure on $\mathcal{S}^{d-1}$ is a probability measure for every $d \ge 1$
and every $S \in \mathbb{R}^{d \times d}$. -/
instance instIsProbabilityMeasureBinghamMeasure (d : ℕ) [NeZero d]
    (S : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (binghamMeasure d S) where
  measure_univ := by
    have hpos := binghamNormalizingConst_pos d S
    rw [binghamMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_binghamPdf d S)
        (ae_of_all _ (binghamPdf_nonneg d S))]
    have hint_eq :
        (∫ x : UnitSphere d, binghamPdf d S x
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) = 1 := by
      have heq : binghamPdf d S =
          fun x ↦ (binghamNormalizingConst d S)⁻¹ * Real.exp (quadForm S x.1) :=
        funext fun x ↦ binghamPdf_apply d S x
      rw [heq, integral_const_mul, ← binghamNormalizingConst_def, inv_mul_cancel₀ hpos.ne']
    rw [hint_eq, ENNReal.ofReal_one]

private lemma isFiniteMeasure_binghamMeasure (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsFiniteMeasure (binghamMeasure d S) := by
  by_cases hd : d = 0
  · subst hd
    have : Subsingleton (UnitSphere 0) := ⟨fun x y ↦ Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    have hzero : binghamMeasure 0 S = 0 := Subsingleton.elim _ _
    rw [hzero]
    infer_instance
  · have : NeZero d := ⟨hd⟩
    infer_instance

private lemma quadForm_neg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : quadForm S (-x) = quadForm S x := by
  simp only [quadForm_apply, PiLp.neg_apply, neg_mul, mul_neg, neg_neg]

/-- Antipodal invariance of the Bingham distribution: if $X \sim \mathrm{Bingham}(S)$, then
$-X \sim \mathrm{Bingham}(S)$. -/
theorem bingham_neg_hasLaw {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ProbabilityTheory.HasLaw X ((binghamMeasure d S).map Subtype.val) P) :
    ProbabilityTheory.HasLaw (-X) ((binghamMeasure d S).map Subtype.val) P := by
  let f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometryEquiv.neg ℝ
  let g : UnitSphere d → UnitSphere d := Subtype.map f fun x hx ↦ by simpa using hx
  have hg_meas : Measurable g := f.continuous.measurable.subtype_map _
  have hg_coe : ∀ x : UnitSphere d, (g x).1 = -x.1 := fun _ ↦ rfl
  have hg_pdf : ∀ x : UnitSphere d, binghamPdf d S (g x) = binghamPdf d S x := fun x ↦ by
    simp only [binghamPdf_apply, hg_coe, quadForm_neg]
  have hmap_sphere :
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map g =
        uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
    f.map_uniformSphereMeasure
  have hmap_bingham : (binghamMeasure d S).map g = binghamMeasure d S := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hg_meas hs, binghamMeasure_def, withDensity_apply _ (hg_meas hs),
      withDensity_apply _ hs, ← lintegral_indicator (hg_meas hs), ← lintegral_indicator hs]
    have hind : ∀ x : UnitSphere d,
        (g ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal (binghamPdf d S x)) x =
          s.indicator (fun y ↦ ENNReal.ofReal (binghamPdf d S y)) (g x) := by
      intro x
      by_cases hx : g x ∈ s
      · have hx' : x ∈ g ⁻¹' s := hx
        simp only [Set.indicator_of_mem hx', Set.indicator_of_mem hx, hg_pdf x]
      · have hx' : x ∉ g ⁻¹' s := hx
        simp only [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    simp_rw [hind]
    rw [← lintegral_map ((measurable_binghamPdf d S).ennreal_ofReal.indicator hs) hg_meas,
      hmap_sphere]
  have hcomp_eq :
      ((fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ∘ (Subtype.val : UnitSphere d → _)) =
        Subtype.val ∘ g :=
    funext fun x ↦ (hg_coe x).symm
  have hmap_val :
      ((binghamMeasure d S).map Subtype.val).map (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) =
        (binghamMeasure d S).map Subtype.val := by
    rw [Measure.map_map continuous_neg.measurable measurable_subtype_coe, hcomp_eq,
      ← Measure.map_map measurable_subtype_coe hg_meas, hmap_bingham]
  exact (⟨continuous_neg.aemeasurable, hmap_val⟩ :
    ProbabilityTheory.HasLaw (fun y : EuclideanSpace ℝ (Fin d) ↦ -y)
      ((binghamMeasure d S).map Subtype.val) ((binghamMeasure d S).map Subtype.val)).comp hX

/-- Antipodal symmetry of the Bingham distribution implies $\mathbb{E}[X] = 0$. -/
theorem bingham_mean_eq_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ProbabilityTheory.HasLaw X ((binghamMeasure d S).map Subtype.val) P) :
    ∫ ω, X ω ∂P = 0 := by
  have h1 := hX.integral_eq
  have h2 := (bingham_neg_hasLaw hX).integral_eq
  have h3 : (∫ ω, (-X) ω ∂P) = -∫ ω, X ω ∂P := integral_neg X
  have hneg : (-∫ ω, X ω ∂P) = ∫ ω, X ω ∂P := by rw [← h3, h2, ← h1]
  have htwo : (2 : ℝ) • (∫ ω, X ω ∂P) = 0 := by
    rw [two_smul]
    nth_rw 2 [← hneg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

/-! ### Differentiation Under the Integral and Exact Covariance Identities -/

private lemma quadForm_symBasis {d : ℕ} (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * quadForm (symBasis i j) x = x.ofLp i * x.ofLp j := by
  simp only [quadForm_apply, symBasis_apply, mul_add, add_mul]
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ a : Fin d, ∑ b : Fin d,
      x.ofLp a * (if a = i ∧ b = j then (1 : ℝ) else 0) * x.ofLp b) = x.ofLp i * x.ofLp j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ a : Fin d, ∑ b : Fin d,
      x.ofLp a * (if a = j ∧ b = i then (1 : ℝ) else 0) * x.ofLp b) = x.ofLp j * x.ofLp i := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [h1, h2]
  ring

private lemma quadForm_add_smul {d : ℕ} (S H : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quadForm (S + t • H) x = quadForm S x + t * quadForm H x := by
  simp only [quadForm_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private noncomputable def entryCLM {d : ℕ} (i j : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ M i j
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ).mkContinuous 1 fun M ↦ by
    change ‖M i j‖ ≤ 1 * ‖M‖
    rw [one_mul]
    exact Matrix.norm_apply_le_frobenius_norm M i j

private lemma integrable_exp_vecMulVec {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    @MeasureTheory.Integrable (Matrix (Fin d) (Fin d) ℝ) _
      (@ESeminormedAddMonoid.toContinuousENorm _ instTopologicalSpaceMatrix
        (@SeminormedAddGroup.toESeminormedAddMonoid _
          Matrix.frobeniusNormedAddCommGroup.toNormedAddGroup.toSeminormedAddGroup))
      (UnitSphere d) _
      (fun x : UnitSphere d ↦
        Real.exp (quadForm S x.1) • Matrix.vecMulVec x.1.ofLp x.1.ofLp)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  let _ : ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
    @ESeminormedAddMonoid.toContinuousENorm _ instTopologicalSpaceMatrix
      (@SeminormedAddGroup.toESeminormedAddMonoid _
        Matrix.frobeniusNormedAddCommGroup.toNormedAddGroup.toSeminormedAddGroup)
  have : CompactSpace (UnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont : Continuous (fun x : UnitSphere d ↦
      Real.exp (quadForm S x.1) • Matrix.vecMulVec x.1.ofLp x.1.ofLp) := by
    refine Continuous.smul
      (f := fun x : UnitSphere d ↦ Real.exp (quadForm S x.1))
      (g := fun x : UnitSphere d ↦ Matrix.vecMulVec x.1.ofLp x.1.ofLp) ?_ ?_
    · simp only [quadForm_apply]
      fun_prop
    · refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
      simp only [Matrix.vecMulVec_apply]
      fun_prop
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Differentiation under the integral on $\mathcal{S}^{d-1}$ (`main.tex`, Section 3):
$\nabla \Psi_d(S) = \int_{\mathcal{S}^{d-1}} \exp(x'Sx) x x'\,\mathrm{d}x$. -/
theorem symMatrixGrad_binghamNormalizingConst {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    symMatrixGrad (binghamNormalizingConst d) S =
      ∫ x : UnitSphere d,
        Real.exp (quadForm S x.1) • Matrix.vecMulVec x.1.ofLp x.1.ofLp
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have : CompactSpace (UnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let _ : ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
    @ESeminormedAddMonoid.toContinuousENorm _ instTopologicalSpaceMatrix
      (@SeminormedAddGroup.toESeminormedAddMonoid _
        Matrix.frobeniusNormedAddCommGroup.toNormedAddGroup.toSeminormedAddGroup)
  have hint_mat := integrable_exp_vecMulVec S
  ext i j
  rw [symMatrixGrad_apply]
  change (1 / 2 : ℝ) * deriv (fun t : ℝ ↦ binghamNormalizingConst d (S + t • symBasis i j)) 0 =
    entryCLM i j (∫ x : UnitSphere d,
      Real.exp (quadForm S x.1) • Matrix.vecMulVec x.1.ofLp x.1.ofLp
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
  have hcomm :
      (∫ x : UnitSphere d,
        entryCLM i j (Real.exp (quadForm S x.1) • Matrix.vecMulVec x.1.ofLp x.1.ofLp)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      entryCLM i j (∫ x : UnitSphere d,
        Real.exp (quadForm S x.1) • Matrix.vecMulVec x.1.ofLp x.1.ofLp
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    (entryCLM i j).integral_comp_comm hint_mat
  rw [← hcomm]
  let F : ℝ → UnitSphere d → ℝ := fun t x ↦ Real.exp (quadForm (S + t • symBasis i j) x.1)
  let F' : ℝ → UnitSphere d → ℝ := fun t x ↦
    Real.exp (quadForm (S + t • symBasis i j) x.1) * quadForm (symBasis i j) x.1
  have hF_cont : Continuous (Function.uncurry F) :=
    (continuous_quadForm.comp ((continuous_const.add
      (continuous_fst.smul continuous_const)).prodMk
      (continuous_subtype_val.comp continuous_snd))).rexp
  have hF'_cont : Continuous (Function.uncurry F') :=
    hF_cont.mul (continuous_quadForm.comp
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨C, hC⟩ :=
    ((ProperSpace.isCompact_closedBall (0 : ℝ) 1).prod
      isCompact_univ).exists_bound_of_continuousOn
      (f := Function.uncurry F') hF'_cont.continuousOn
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (F := F) (F' := F') (x₀ := (0 : ℝ))
    (s := Metric.ball (0 : ℝ) 1) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun x t ht ↦
      hC (t, x) ⟨Metric.ball_subset_closedBall ht, Set.mem_univ x⟩)
    (integrable_const C)
    (ae_of_all _ fun x t _ ↦ by
      dsimp only [F, F']
      have hlin : HasDerivAt (fun s : ℝ ↦ quadForm (S + s • symBasis i j) x.1)
          (quadForm (symBasis i j) x.1) t := by
        have heq : (fun s : ℝ ↦ quadForm (S + s • symBasis i j) x.1) =
            fun s ↦ quadForm S x.1 + s * quadForm (symBasis i j) x.1 :=
          funext fun s ↦ quadForm_add_smul S (symBasis i j) s x.1
        rw [heq]
        simpa using ((hasDerivAt_id t).mul_const (quadForm (symBasis i j) x.1)).const_add
          (quadForm S x.1)
      simpa using hlin.exp)
  have hfun_eq : (fun t : ℝ ↦ binghamNormalizingConst d (S + t • symBasis i j)) =
      fun t : ℝ ↦ ∫ x : UnitSphere d, F t x
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
    funext fun t ↦ binghamNormalizingConst_def d (S + t • symBasis i j)
  rw [hfun_eq, hderiv.2.deriv, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (1 / 2 : ℝ) * (Real.exp (quadForm (S + (0 : ℝ) • symBasis i j) x.1) *
      quadForm (symBasis i j) x.1) =
    (Real.exp (quadForm S x.1) • Matrix.vecMulVec x.1.ofLp x.1.ofLp) i j
  simp only [zero_smul, add_zero, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, quadForm_symBasis]

/-- Coordinate entry formula for `TauCeti.covMatrix (Measure.map X P)`. -/
theorem covMatrix_map_apply {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P) (i j : Fin d) :
    TauCeti.covMatrix (Measure.map X P) i j =
      ProbabilityTheory.covariance (fun ω ↦ X ω i) (fun ω ↦ X ω j) P := by
  rw [TauCeti.covMatrix_apply]
  exact ProbabilityTheory.covariance_map (by fun_prop) (by fun_prop) hX

private lemma memLp_two_id_binghamMap (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      ((binghamMeasure d S).map Subtype.val) := by
  have : IsFiniteMeasure (binghamMeasure d S) := isFiniteMeasure_binghamMeasure d S
  rw [memLp_map_measure_iff aestronglyMeasurable_id measurable_subtype_coe.aemeasurable]
  refine MemLp.of_bound continuous_subtype_val.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  simp [mem_sphere_zero_iff_norm.mp x.2]

/-- Exact covariance matrix identity for a Bingham-distributed random vector $X$:
$\mathrm{Cov}(X) = [\Psi_d(\Sigma)]^{-1}\nabla \Psi_d(\Sigma)$. -/
theorem covMatrix_bingham_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ProbabilityTheory.HasLaw X ((binghamMeasure d S).map Subtype.val) P) :
    TauCeti.covMatrix (Measure.map X P) =
      (binghamNormalizingConst d S)⁻¹ • symMatrixGrad (binghamNormalizingConst d) S := by
  have : IsFiniteMeasure (binghamMeasure d S) := isFiniteMeasure_binghamMeasure d S
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := (binghamMeasure d S).map Subtype.val
  have hval : ProbabilityTheory.HasLaw (Subtype.val : UnitSphere d → EuclideanSpace ℝ (Fin d))
      μ (binghamMeasure d S) :=
    ⟨measurable_subtype_coe.aemeasurable, rfl⟩
  have hmean_val : ∫ x : UnitSphere d, x.1 ∂binghamMeasure d S = 0 :=
    bingham_mean_eq_zero hval
  have hmean_μ : ∫ z : EuclideanSpace ℝ (Fin d), z ∂μ = 0 := by
    rw [← hval.integral_eq, hmean_val]
  have hint_id : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ :=
    (memLp_two_id_binghamMap d S).integrable one_le_two
  have hcoord_mean : ∀ i : Fin d, ∫ z : EuclideanSpace ℝ (Fin d), z i ∂μ = 0 := fun i ↦ by
    have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
      hint_id
    simpa [hmean_μ] using hproj
  rw [hX.map_eq]
  ext i j
  rw [TauCeti.covMatrix_apply, ProbabilityTheory.covariance, hcoord_mean i, hcoord_mean j]
  simp only [sub_zero]
  have hcont_mul : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ z i * z j) := by fun_prop
  have hmap_sphere :
      (∫ z : EuclideanSpace ℝ (Fin d), z i * z j ∂μ) =
        ∫ x : UnitSphere d, x.1 i * x.1 j ∂binghamMeasure d S :=
    integral_map measurable_subtype_coe.aemeasurable
      (hcont_mul.aestronglyMeasurable (μ := μ))
  have hdens :
      (∫ x : UnitSphere d, x.1 i * x.1 j ∂binghamMeasure d S) =
        ∫ x : UnitSphere d, binghamPdf d S x * (x.1 i * x.1 j)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    have hof : (fun x : UnitSphere d ↦ ENNReal.ofReal (binghamPdf d S x)) =
        fun x ↦ ↑(binghamPdf d S x).toNNReal := rfl
    rw [binghamMeasure_def, hof,
      integral_withDensity_eq_integral_smul (measurable_binghamPdf d S).real_toNNReal]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (binghamPdf_nonneg d S x)]
  have hgrad_entry :
      (symMatrixGrad (binghamNormalizingConst d) S) i j =
        ∫ x : UnitSphere d, Real.exp (quadForm S x.1) * (x.1 i * x.1 j)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    let _ : ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
      @ESeminormedAddMonoid.toContinuousENorm _ instTopologicalSpaceMatrix
        (@SeminormedAddGroup.toESeminormedAddMonoid _
          Matrix.frobeniusNormedAddCommGroup.toNormedAddGroup.toSeminormedAddGroup)
    have hint_mat := integrable_exp_vecMulVec S
    have hcomm :
        (∫ x : UnitSphere d,
          entryCLM i j (Real.exp (quadForm S x.1) • Matrix.vecMulVec x.1.ofLp x.1.ofLp)
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
        entryCLM i j (∫ x : UnitSphere d,
          Real.exp (quadForm S x.1) • Matrix.vecMulVec x.1.ofLp x.1.ofLp
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      (entryCLM i j).integral_comp_comm hint_mat
    change entryCLM i j (symMatrixGrad (binghamNormalizingConst d) S) = _
    rw [symMatrixGrad_binghamNormalizingConst, ← hcomm]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change (Real.exp (quadForm S x.1) • Matrix.vecMulVec x.1.ofLp x.1.ofLp) i j = _
    simp [Matrix.vecMulVec_apply]
  change (∫ z : EuclideanSpace ℝ (Fin d), z i * z j ∂μ) =
    (binghamNormalizingConst d S)⁻¹ * (symMatrixGrad (binghamNormalizingConst d) S) i j
  rw [hmap_sphere, hdens, hgrad_entry, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [binghamPdf_apply, mul_assoc]

/-- Scaled covariance identity (`main.tex`, line 159):
$\Psi_d(\Sigma)\mathrm{Cov}(X) = \int_{\mathcal{S}^{d-1}} x x' \exp(x'\Sigma x)\,\mathrm{d}x$. -/
theorem binghamNormalizingConst_smul_covMatrix {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ProbabilityTheory.HasLaw X ((binghamMeasure d S).map Subtype.val) P) :
    binghamNormalizingConst d S • TauCeti.covMatrix (Measure.map X P) =
      ∫ x : UnitSphere d,
        Real.exp (quadForm S x.1) • Matrix.vecMulVec x.1.ofLp x.1.ofLp
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  by_cases hd : d = 0
  · subst hd
    exact Subsingleton.elim _ _
  · have : NeZero d := ⟨hd⟩
    rw [covMatrix_bingham_eq hX, smul_smul,
      mul_inv_cancel₀ (binghamNormalizingConst_pos d S).ne', one_smul,
      symMatrixGrad_binghamNormalizingConst]

/-- Basis-free covariance bilinear form identity for a Bingham-distributed random vector $X$. -/
theorem covarianceBilin_bingham_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ProbabilityTheory.HasLaw X ((binghamMeasure d S).map Subtype.val) P)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.covarianceBilin (Measure.map X P) x y =
      inner ℝ x (((binghamNormalizingConst d S)⁻¹ •
        symMatrixGrad (binghamNormalizingConst d) S).toEuclideanLin y) := by
  have : IsFiniteMeasure (binghamMeasure d S) := isFiniteMeasure_binghamMeasure d S
  have : IsFiniteMeasure (Measure.map X P) := by
    rw [hX.map_eq]
    infer_instance
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (Measure.map X P) := by
    rw [hX.map_eq]
    exact memLp_two_id_binghamMap d S
  rw [← covMatrix_bingham_eq hX]
  exact TauCeti.covarianceBilin_eq_covMatrix (Measure.map X P) hmem x y

/-! ### Termwise Differentiation of $\Psi_d(\Sigma)$ and $R_m(\Sigma)$ -/

private lemma differentiable_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [differentiable_const]
  | insert a s ha ih =>
    have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiable_finset_prod_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun t : ℝ ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [differentiable_const]
  | insert a s ha ih =>
    have heq : (fun t : ℝ ↦ ∏ i ∈ insert a s, f i t) = fun t ↦ f a t * ∏ i ∈ s, f i t := by
      ext t
      exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiable_zonalPolyOnePart_line {d : ℕ} (k : ℕ)
    (S B : Matrix (Fin d) (Fin d) ℝ) :
    Differentiable ℝ (fun t : ℝ ↦ zonalPolyOnePart k (S + t • B)) := by
  have hpow : ∀ (n : ℕ) (a b : Fin d),
      Differentiable ℝ (fun t : ℝ ↦ ((S + t • B) ^ n) a b) := by
    intro n
    induction n with
    | zero =>
      intro a b
      simp only [pow_zero]
      exact differentiable_const _
    | succ n ih =>
      intro a b
      simp only [pow_succ, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact differentiable_finset_sum_real Finset.univ fun c _ ↦
        (ih a c).mul ((differentiable_const _).add (differentiable_id.mul_const _))
  have htr : ∀ m : ℕ, Differentiable ℝ (fun t : ℝ ↦ ((S + t • B) ^ m).trace) := by
    intro m
    simp only [Matrix.trace, Matrix.diag_apply]
    exact differentiable_finset_sum_real Finset.univ fun a _ ↦ hpow m a a
  simp_rw [zonalPolyOnePart_def]
  exact (differentiable_finset_sum_real (partitionIndexSet k) fun idx _ ↦
    differentiable_finset_prod_real Finset.univ fun j _ ↦
      ((htr (j.val + 1)).pow _).div_const _).const_mul _

private lemma hasDerivAt_zonalPolyOnePart_line {d : ℕ} (k : ℕ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (i j : Fin d) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ zonalPolyOnePart k (S + u • symBasis i j))
      (2 * zonalPolyGradOnePart k (S + t • symBasis i j) i j) t := by
  let φ : ℝ → ℝ := fun u ↦ zonalPolyOnePart k (S + u • symBasis i j)
  have hφ : Differentiable ℝ φ := differentiable_zonalPolyOnePart_line k S (symBasis i j)
  have ht : HasDerivAt φ (deriv φ t) t := (hφ t).hasDerivAt
  have hinner : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have houter : HasDerivAt φ (deriv φ t) (t + 0) := by
    simpa only [add_zero] using ht
  have hshift : HasDerivAt (fun s : ℝ ↦ φ (t + s)) (deriv φ t * 1) 0 :=
    houter.comp 0 hinner
  rw [mul_one] at hshift
  have hline :
      (fun s : ℝ ↦ φ (t + s)) =
        fun s : ℝ ↦ zonalPolyOnePart k ((S + t • symBasis i j) + s • symBasis i j) := by
    ext s
    simp only [φ, add_assoc, add_smul]
  have hM : (S + t • symBasis i j).IsSymm := hS.add ((symBasis_isSymm i j).smul t)
  have hgrad := congr_fun (congr_fun (symMatrixGrad_zonalPolyOnePart k hM) i) j
  rw [symMatrixGrad_apply, ← hline, hshift.deriv] at hgrad
  have hderiv_eq : deriv φ t = 2 * zonalPolyGradOnePart k (S + t • symBasis i j) i j := by
    linarith
  rwa [hderiv_eq] at ht

private lemma matrix_tsum_apply {d : ℕ} {f : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hf : Summable f) (i j : Fin d) :
    (∑' k : ℕ, f k) i j = ∑' k : ℕ, (f k) i j :=
  (entryCLM i j).map_tsum hf

private lemma hasDerivAt_binghamNormalizingConst_line {d : ℕ} [NeZero d]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (i j : Fin d) :
    HasDerivAt (fun t : ℝ ↦ binghamNormalizingConst d (S + t • symBasis i j))
      (2 * (∑' k : ℕ,
        ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
          zonalPolyGradOnePart k S) i j) 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (NeZero.pos d)
  have hsumm :
      Summable (fun k : ℕ ↦
        ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
          zonalPolyGradOnePart k S) := by
    rw [← summable_nat_add_iff 2]
    exact binghamGradTailRemainder_summable (NeZero.pos d) le_rfl hS
  let B : Matrix (Fin d) (Fin d) ℝ := symBasis i j
  let M : ℝ := ‖S‖ + ‖B‖
  let g : ℕ → ℝ → ℝ := fun k t ↦
    (risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) *
      (zonalPolyOnePart k (S + t • B) / (k.factorial : ℝ))
  let g' : ℕ → ℝ → ℝ := fun k t ↦
    2 * (((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
      zonalPolyGradOnePart k (S + t • B)) i j
  let q : ℝ := gamma1 * M * (d : ℝ) ^ (-(1 : ℝ) / 2)
  let u : ℕ → ℝ := fun k ↦
    if k < 2 then 2 * (d : ℝ) ^ (-(1 : ℝ) / 2)
    else 2 * (d : ℝ) ^ (-(1 : ℝ) / 2) * (q ^ (k - 1) / Real.sqrt ((k - 1).factorial : ℝ))
  have hu_summ : Summable u := by
    rw [← summable_nat_add_iff 2]
    have hbase := (summable_pow_div_sqrt_factorial q 1).mul_left (2 * (d : ℝ) ^ (-(1 : ℝ) / 2))
    refine hbase.congr fun k ↦ ?_
    have hnot : ¬ k + 2 < 2 := by omega
    have hsub : k + 2 - 1 = k + 1 := by omega
    simp only [u, hnot, ↓reduceIte, hsub]
  have hderiv_g : ∀ k : ℕ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (g k) (g' k t) t := by
    intro k t _
    have hc := (hasDerivAt_zonalPolyOnePart_line k hS i j t).const_mul
      ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ))
    have hfun :
        (fun u : ℝ ↦
          ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) *
            zonalPolyOnePart k (S + u • B)) = g k := by
      ext u
      dsimp only [g]
      ring
    rw [hfun] at hc
    refine hc.congr_deriv ?_
    dsimp only [g', Matrix.smul_apply, smul_eq_mul]
    ring
  have hbound : ∀ k : ℕ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖g' k t‖ ≤ u k := by
    intro k t ht
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hnorm_St : ‖S + t • B‖ ≤ M := by
      calc
        ‖S + t • B‖ ≤ ‖S‖ + ‖t • B‖ := norm_add_le _ _
        _ = ‖S‖ + |t| * ‖B‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖S‖ + 1 * ‖B‖ := by gcongr
        _ = M := by simp [M]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [g', zonalPolyGradOnePart_zero, smul_zero, Matrix.zero_apply, mul_zero,
        norm_zero, u, show (0 : ℕ) < 2 by omega, ↓reduceIte]
      positivity
    by_cases hk1 : k = 1
    · subst hk1
      simp only [u, show (1 : ℕ) < 2 by omega, ↓reduceIte]
      dsimp only [g']
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
      have hentry := Matrix.norm_apply_le_frobenius_norm
        (((risingFactorial (1 / 2) 1 / risingFactorial ((d : ℝ) / 2) 1) / (Nat.factorial 1 : ℝ)) •
          zonalPolyGradOnePart 1 (S + t • B)) i j
      rw [Real.norm_eq_abs, zonalPolyGradOnePart_one_term_frobNorm (NeZero.pos d)] at hentry
      linarith
    have hk2 : 2 ≤ k := by omega
    have hnot : ¬ k < 2 := by omega
    simp only [u, hnot, ↓reduceIte]
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    have hSt_symm : (S + t • B).IsSymm := hS.add ((symBasis_isSymm i j).smul t)
    have hentry := Matrix.norm_apply_le_frobenius_norm
      (((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
        zonalPolyGradOnePart k (S + t • B)) i j
    rw [Real.norm_eq_abs] at hentry
    have hterm_le := zonalPolyGradOnePart_frobNorm_le (NeZero.pos d) hk2 hSt_symm
    have hrf_le := risingFactorial_half_sqrt_div_le (by omega : 1 ≤ k) hd1
    have hpow_le : ‖S + t • B‖ ^ (k - 1) ≤ M ^ (k - 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_St (k - 1)
    have hg1_pos : 0 < gamma1 := by rw [gamma1_def]; positivity
    have hsqrt_fac_ne : Real.sqrt ((k - 1).factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
    have hfac_eq : (((k - 1).factorial : ℕ) : ℝ) = Real.sqrt ((k - 1).factorial : ℝ) ^ 2 :=
      (Real.sq_sqrt (Nat.cast_nonneg _)).symm
    have hcancel :
        Real.sqrt ((k - 1).factorial : ℝ) / (((k - 1).factorial : ℕ) : ℝ) =
          (Real.sqrt ((k - 1).factorial : ℝ))⁻¹ := by
      conv_lhs => enter [2]; rw [hfac_eq]
      field_simp [hsqrt_fac_ne]
    have hd_split :
        (d : ℝ) ^ (-(k : ℝ) / 2) =
          (d : ℝ) ^ (-(1 : ℝ) / 2) * ((d : ℝ) ^ (-(1 : ℝ) / 2)) ^ (k - 1) := by
      rw [← Real.rpow_natCast ((d : ℝ) ^ (-(1 : ℝ) / 2)) (k - 1),
        ← Real.rpow_mul hd_pos.le, ← Real.rpow_add hd_pos]
      congr 1
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hkm1]
      ring
    have hbound_k :
        ‖((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
            zonalPolyGradOnePart k (S + t • B)‖ ≤
          (d : ℝ) ^ (-(1 : ℝ) / 2) * (q ^ (k - 1) / Real.sqrt ((k - 1).factorial : ℝ)) := by
      calc
        ‖((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
            zonalPolyGradOnePart k (S + t • B)‖
            ≤ (risingFactorial (Real.sqrt (d : ℝ) / 2) k / risingFactorial ((d : ℝ) / 2) k) *
                (‖S + t • B‖ ^ (k - 1) / ((k - 1).factorial : ℝ)) := hterm_le
        _ ≤ (gamma1 ^ (k - 1) * Real.sqrt ((k - 1).factorial : ℝ) * (d : ℝ) ^ (-(k : ℝ) / 2)) *
              (M ^ (k - 1) / ((k - 1).factorial : ℝ)) := by
            gcongr
        _ = (d : ℝ) ^ (-(1 : ℝ) / 2) * (q ^ (k - 1) / Real.sqrt ((k - 1).factorial : ℝ)) := by
            rw [hd_split]
            calc
              (gamma1 ^ (k - 1) * Real.sqrt ((k - 1).factorial : ℝ) *
                  ((d : ℝ) ^ (-(1 : ℝ) / 2) * ((d : ℝ) ^ (-(1 : ℝ) / 2)) ^ (k - 1))) *
                  (M ^ (k - 1) / ((k - 1).factorial : ℝ))
                  = (d : ℝ) ^ (-(1 : ℝ) / 2) *
                      ((gamma1 * M * (d : ℝ) ^ (-(1 : ℝ) / 2)) ^ (k - 1) *
                        (Real.sqrt ((k - 1).factorial : ℝ) / ((k - 1).factorial : ℝ))) := by
                      rw [mul_pow, mul_pow]
                      ring
              _ = (d : ℝ) ^ (-(1 : ℝ) / 2) *
                    (q ^ (k - 1) / Real.sqrt ((k - 1).factorial : ℝ)) := by
                    rw [hcancel]
                    dsimp only [q]
                    ring
    nlinarith [hentry, hbound_k]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hg0 : Summable fun k ↦ g k 0 := by
    simpa [g] using (binghamNormalizingConst_eq_tsum hS).1
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_summ isOpen_Ioo isPreconnected_Ioo
    hderiv_g hbound h0_mem hg0 h0_mem
  have heq_psi :
      (fun t : ℝ ↦ binghamNormalizingConst d (S + t • B)) = fun t : ℝ ↦ ∑' k, g k t := by
    ext t
    exact (binghamNormalizingConst_eq_tsum (hS.add ((symBasis_isSymm i j).smul t))).2
  rw [heq_psi, matrix_tsum_apply hsumm i j, ← tsum_mul_left]
  refine htsum_deriv.congr_deriv (tsum_congr fun k ↦ ?_)
  simp only [g', zero_smul, add_zero]

/-- Termwise differentiation of $\Psi_d(S)$: the gradient series
converges and equals $\nabla \Psi_d(S)$ for every $d \ge 1$ and symmetric $S$. -/
theorem symMatrixGrad_binghamNormalizingConst_eq_tsum {d : ℕ} [NeZero d]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    Summable (fun k : ℕ ↦
      ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
        zonalPolyGradOnePart k S) ∧
    symMatrixGrad (binghamNormalizingConst d) S =
      ∑' k : ℕ,
        ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
          zonalPolyGradOnePart k S := by
  have hsumm :
      Summable (fun k : ℕ ↦
        ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
          zonalPolyGradOnePart k S) := by
    rw [← summable_nat_add_iff 2]
    exact binghamGradTailRemainder_summable (NeZero.pos d) le_rfl hS
  refine ⟨hsumm, ?_⟩
  ext i j
  rw [symMatrixGrad_apply, (hasDerivAt_binghamNormalizingConst_line hS i j).deriv]
  ring

/-- Partial-sum decomposition of $\nabla \Psi_d(S)$ for $d \ge 1$, symmetric $S$, and $m \ge 1$. -/
theorem symMatrixGrad_binghamNormalizingConst_eq_partial_sum_add_remainder {d : ℕ} [NeZero d]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) {m : ℕ} (hm : 1 ≤ m) :
    symMatrixGrad (binghamNormalizingConst d) S =
      (∑ k ∈ Finset.Ico 1 m,
        ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
          zonalPolyGradOnePart k S) +
        binghamGradTailRemainder d m S := by
  obtain ⟨hsumm, htsum⟩ := symMatrixGrad_binghamNormalizingConst_eq_tsum hS
  rw [htsum, binghamGradTailRemainder_def, ← hsumm.sum_add_tsum_nat_add m]
  congr 1
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]
  simp

/-- Termwise differentiation of the remainder tail $R_m(S)$:
$\nabla R_m(S) = \sum_{k=m}^\infty \frac{(1/2)_k}{(d/2)_k} \frac{\nabla C_{(k)}(S)}{k!}$
for $d \ge 1$, symmetric $S$, and $m \ge 1$. -/
theorem symMatrixGrad_binghamTailRemainder {d : ℕ} [NeZero d]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) {m : ℕ} (hm : 1 ≤ m) :
    symMatrixGrad (binghamTailRemainder d m) S = binghamGradTailRemainder d m S := by
  have hsub :
      symMatrixGrad (binghamTailRemainder d m) S =
        symMatrixGrad (binghamNormalizingConst d) S -
          ∑ k ∈ Finset.range m,
            ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
              zonalPolyGradOnePart k S := by
    ext i j
    rw [symMatrixGrad_apply]
    have hline_eq :
        (fun t : ℝ ↦ binghamTailRemainder d m (S + t • symBasis i j)) =
          fun t : ℝ ↦ binghamNormalizingConst d (S + t • symBasis i j) -
            ∑ k ∈ Finset.range m,
              ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) *
                zonalPolyOnePart k (S + t • symBasis i j) := by
      ext t
      have hSt : (S + t • symBasis i j).IsSymm := hS.add ((symBasis_isSymm i j).smul t)
      have hpart := binghamNormalizingConst_eq_partial_sum_add_remainder hSt m
      have hsum_eq :
          (∑ k ∈ Finset.range m,
            (risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) *
              (zonalPolyOnePart k (S + t • symBasis i j) / (k.factorial : ℝ))) =
            ∑ k ∈ Finset.range m,
              ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) *
                zonalPolyOnePart k (S + t • symBasis i j) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    have hpsi_deriv :
        HasDerivAt (fun t : ℝ ↦ binghamNormalizingConst d (S + t • symBasis i j))
          (2 * symMatrixGrad (binghamNormalizingConst d) S i j) 0 := by
      simpa only [(symMatrixGrad_binghamNormalizingConst_eq_tsum hS).2] using
        hasDerivAt_binghamNormalizingConst_line hS i j
    have hpoly_deriv :
        HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range m,
          ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) *
            zonalPolyOnePart k (S + t • symBasis i j))
          (2 * ∑ k ∈ Finset.range m,
            (((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
              zonalPolyGradOnePart k S) i j) 0 := by
      have hterm : ∀ k ∈ Finset.range m,
          HasDerivAt (fun t : ℝ ↦
            ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) *
              zonalPolyOnePart k (S + t • symBasis i j))
            (2 * (((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) /
              (k.factorial : ℝ)) • zonalPolyGradOnePart k S) i j) 0 := by
        intro k _
        have hc := (hasDerivAt_zonalPolyOnePart_line k hS i j 0).const_mul
          ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ))
        refine hc.congr_deriv ?_
        simp only [zero_smul, add_zero, Matrix.smul_apply, smul_eq_mul]
        ring
      simpa [Finset.mul_sum] using HasDerivAt.fun_sum hterm
    have hrem_deriv := hpsi_deriv.fun_sub hpoly_deriv
    rw [hline_eq, hrem_deriv.deriv]
    simp only [Matrix.sub_apply, Matrix.sum_apply]
    ring
  have hsum_ico :
      (∑ k ∈ Finset.range m,
        ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
          zonalPolyGradOnePart k S) =
        ∑ k ∈ Finset.Ico 1 m,
          ((risingFactorial (1 / 2) k / risingFactorial ((d : ℝ) / 2) k) / (k.factorial : ℝ)) •
            zonalPolyGradOnePart k S := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]
    simp
  rw [hsub, symMatrixGrad_binghamNormalizingConst_eq_partial_sum_add_remainder hS hm, hsum_ico,
    add_sub_cancel_left]

/-! ### Exponent Dichotomy, Section 4 Criteria, and Discrepancy Counterexamples -/

/-- Exponent dichotomy in Theorem `th_cov_matrix`: for $m \ge 2$ and
$r < 1$, $\frac{1}{2}\min(3 - 2r,\, 1 + (m - 1)(1 - r))$ equals $\frac{2 - r}{2}$ when $m = 2$,
and equals $\frac{3 - 2r}{2}$ when $m \ge 3$. -/
theorem bingham_cov_alpha_cases {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr1 : r < 1) :
    (1 / 2 : ℝ) * min (3 - 2 * r) (1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) =
      if m = 2 then (2 - r) / 2 else (3 - 2 * r) / 2 := by
  by_cases hm2 : m = 2
  · subst hm2
    simp only [↓reduceIte]
    norm_num
    rw [min_eq_right (by linarith)]
    ring
  · simp only [hm2, ↓reduceIte]
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hsub]
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have hle : 3 - 2 * r ≤ 1 + ((m : ℝ) - 1) * (1 - r) := by nlinarith
    rw [min_eq_left hle]
    ring

private lemma normalizingBound_eq_ratio_mul_gradBound {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {γ0 r : ℝ} (hγ0 : 0 < γ0) :
    (gamma3 * gamma2 γ0 ^ m / Real.sqrt ((m + 1).factorial : ℝ)) *
        (d : ℝ) ^ (-(m : ℝ) * (1 - r) / 2) =
      ((2 * γ0 * (d : ℝ) ^ (r / 2)) / Real.sqrt ((m * (m + 1) : ℕ) : ℝ)) *
        ((Real.sqrt (2 * Real.exp 1) * gamma2 γ0 ^ (m - 1) / Real.sqrt ((m - 1).factorial : ℝ)) *
          (d : ℝ) ^ (-(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hg1_pos : 0 < gamma1 := by
    rw [gamma1_def]
    positivity
  have hfac_rel :
      ((m + 1).factorial : ℝ) = ((m * (m + 1) : ℕ) : ℝ) * ((m - 1).factorial : ℝ) := by
    have hnat : (m + 1).factorial = (m * (m + 1)) * (m - 1).factorial := by
      rw [Nat.factorial_succ, ← Nat.mul_factorial_pred (by omega : m ≠ 0)]
      ring
    exact_mod_cast hnat
  have hsqrt_fac :
      Real.sqrt ((m + 1).factorial : ℝ) =
        Real.sqrt ((m * (m + 1) : ℕ) : ℝ) * Real.sqrt ((m - 1).factorial : ℝ) := by
    rw [hfac_rel, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hnum_rel :
      gamma3 * gamma2 γ0 ^ m =
        (2 * γ0) * (Real.sqrt (2 * Real.exp 1) * gamma2 γ0 ^ (m - 1)) := by
    conv_lhs => rw [gamma3_def, show m = (m - 1) + 1 by omega, pow_succ, gamma2_def]
    field_simp [hg1_pos.ne']
    rw [gamma2_def, mul_pow]
    ring
  have hd_rel :
      (d : ℝ) ^ (-(m : ℝ) * (1 - r) / 2) =
        (d : ℝ) ^ (r / 2) * (d : ℝ) ^ (-(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2) := by
    rw [← Real.rpow_add hd_pos]
    congr 1
    have hkm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    rw [hkm1]
    ring
  rw [hnum_rel, hsqrt_fac, hd_rel]
  have h1 : Real.sqrt ((m * (m + 1) : ℕ) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hm (by omega)))).ne'
  have h2 : Real.sqrt ((m - 1).factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
  field_simp [h1, h2]

private lemma two_mul_gamma0_mul_rpow_sq {d : ℕ} (hd : 1 ≤ d) (γ0 r : ℝ) :
    (2 * γ0 * (d : ℝ) ^ (r / 2)) ^ 2 = (4 * γ0 ^ 2) * (d : ℝ) ^ r := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (r / 2)) 2, ← Real.rpow_mul hd_pos.le]
  congr 1
  · ring
  · congr 1
    ring

/-- Comparison criterion: for $d \ge 1$, $m \ge 1$, $\gamma_0 > 0$,
and $r \in \mathbb{R}$, the Proposition `prop_Ck_series_tail_bound` upper bound on $|R_m(\Sigma)|$
is less than or equal to the Proposition `prop_termwise_diff` upper bound on
$\|\nabla R_m(\Sigma)\|$ if and only if $d^r \le \frac{m(m+1)}{4\gamma_0^2}$. -/
theorem normalizingBound_le_gradBound_iff {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {γ0 r : ℝ} (hγ0 : 0 < γ0) :
    (gamma3 * gamma2 γ0 ^ m / Real.sqrt ((m + 1).factorial : ℝ)) *
        (d : ℝ) ^ (-(m : ℝ) * (1 - r) / 2) ≤
      (Real.sqrt (2 * Real.exp 1) * gamma2 γ0 ^ (m - 1) / Real.sqrt ((m - 1).factorial : ℝ)) *
        (d : ℝ) ^ (-(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2) ↔
      (d : ℝ) ^ r ≤ ((m * (m + 1) : ℕ) : ℝ) / (4 * γ0 ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hg1_pos : 0 < gamma1 := by rw [gamma1_def]; positivity
  have hg2_pos : 0 < gamma2 γ0 := by rw [gamma2_def]; exact mul_pos hγ0 hg1_pos
  let C : ℝ :=
    (Real.sqrt (2 * Real.exp 1) * gamma2 γ0 ^ (m - 1) / Real.sqrt ((m - 1).factorial : ℝ)) *
      (d : ℝ) ^ (-(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hsqrt_mm1_pos : 0 < Real.sqrt ((m * (m + 1) : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hm (by omega)))
  rw [normalizingBound_eq_ratio_mul_gradBound hd hm hγ0]
  change ((2 * γ0 * (d : ℝ) ^ (r / 2)) / Real.sqrt ((m * (m + 1) : ℕ) : ℝ)) * C ≤ C ↔ _
  calc
    ((2 * γ0 * (d : ℝ) ^ (r / 2)) / Real.sqrt ((m * (m + 1) : ℕ) : ℝ)) * C ≤ C
        ↔ (2 * γ0 * (d : ℝ) ^ (r / 2)) / Real.sqrt ((m * (m + 1) : ℕ) : ℝ) ≤ 1 := by
      have hiff :
          ((2 * γ0 * (d : ℝ) ^ (r / 2)) / Real.sqrt ((m * (m + 1) : ℕ) : ℝ)) * C ≤ 1 * C ↔
            (2 * γ0 * (d : ℝ) ^ (r / 2)) / Real.sqrt ((m * (m + 1) : ℕ) : ℝ) ≤ 1 :=
        mul_le_mul_iff_of_pos_right hC_pos
      simpa only [one_mul] using hiff
    _ ↔ 2 * γ0 * (d : ℝ) ^ (r / 2) ≤ Real.sqrt ((m * (m + 1) : ℕ) : ℝ) :=
      div_le_one hsqrt_mm1_pos
    _ ↔ (2 * γ0 * (d : ℝ) ^ (r / 2)) ^ 2 ≤ ((m * (m + 1) : ℕ) : ℝ) := by
      constructor
      · intro h
        calc
          (2 * γ0 * (d : ℝ) ^ (r / 2)) ^ 2 ≤ Real.sqrt ((m * (m + 1) : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
          _ = ((m * (m + 1) : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      · intro h
        calc
          2 * γ0 * (d : ℝ) ^ (r / 2) = Real.sqrt ((2 * γ0 * (d : ℝ) ^ (r / 2)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((m * (m + 1) : ℕ) : ℝ) := Real.sqrt_le_sqrt h
    _ ↔ (d : ℝ) ^ r ≤ ((m * (m + 1) : ℕ) : ℝ) / (4 * γ0 ^ 2) := by
      rw [two_mul_gamma0_mul_rpow_sq hd γ0 r, le_div_iff₀' (by positivity)]

/-- Reversed comparison criterion: for $d \ge 1$, $m \ge 1$,
$\gamma_0 > 0$, and $r \in \mathbb{R}$, the Proposition `prop_termwise_diff` upper bound on
$\|\nabla R_m(\Sigma)\|$ is less than or equal to the Proposition `prop_Ck_series_tail_bound` upper
bound on $|R_m(\Sigma)|$ if and only if $\frac{m(m+1)}{4\gamma_0^2} \le d^r$. -/
theorem gradBound_le_normalizingBound_iff {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {γ0 r : ℝ} (hγ0 : 0 < γ0) :
    (Real.sqrt (2 * Real.exp 1) * gamma2 γ0 ^ (m - 1) / Real.sqrt ((m - 1).factorial : ℝ)) *
        (d : ℝ) ^ (-(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2) ≤
      (gamma3 * gamma2 γ0 ^ m / Real.sqrt ((m + 1).factorial : ℝ)) *
        (d : ℝ) ^ (-(m : ℝ) * (1 - r) / 2) ↔
      ((m * (m + 1) : ℕ) : ℝ) / (4 * γ0 ^ 2) ≤ (d : ℝ) ^ r := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hg1_pos : 0 < gamma1 := by rw [gamma1_def]; positivity
  have hg2_pos : 0 < gamma2 γ0 := by rw [gamma2_def]; exact mul_pos hγ0 hg1_pos
  let C : ℝ :=
    (Real.sqrt (2 * Real.exp 1) * gamma2 γ0 ^ (m - 1) / Real.sqrt ((m - 1).factorial : ℝ)) *
      (d : ℝ) ^ (-(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hsqrt_mm1_pos : 0 < Real.sqrt ((m * (m + 1) : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hm (by omega)))
  rw [normalizingBound_eq_ratio_mul_gradBound hd hm hγ0]
  change C ≤ ((2 * γ0 * (d : ℝ) ^ (r / 2)) / Real.sqrt ((m * (m + 1) : ℕ) : ℝ)) * C ↔ _
  calc
    C ≤ ((2 * γ0 * (d : ℝ) ^ (r / 2)) / Real.sqrt ((m * (m + 1) : ℕ) : ℝ)) * C
        ↔ 1 ≤ (2 * γ0 * (d : ℝ) ^ (r / 2)) / Real.sqrt ((m * (m + 1) : ℕ) : ℝ) := by
      have hiff :
          1 * C ≤ ((2 * γ0 * (d : ℝ) ^ (r / 2)) / Real.sqrt ((m * (m + 1) : ℕ) : ℝ)) * C ↔
            1 ≤ (2 * γ0 * (d : ℝ) ^ (r / 2)) / Real.sqrt ((m * (m + 1) : ℕ) : ℝ) :=
        mul_le_mul_iff_of_pos_right hC_pos
      simpa only [one_mul] using hiff
    _ ↔ Real.sqrt ((m * (m + 1) : ℕ) : ℝ) ≤ 2 * γ0 * (d : ℝ) ^ (r / 2) :=
      one_le_div hsqrt_mm1_pos
    _ ↔ ((m * (m + 1) : ℕ) : ℝ) ≤ (2 * γ0 * (d : ℝ) ^ (r / 2)) ^ 2 := by
      constructor
      · intro h
        calc
          ((m * (m + 1) : ℕ) : ℝ) = Real.sqrt ((m * (m + 1) : ℕ) : ℝ) ^ 2 :=
            (Real.sq_sqrt (Nat.cast_nonneg _)).symm
          _ ≤ (2 * γ0 * (d : ℝ) ^ (r / 2)) ^ 2 :=
            pow_le_pow_left₀ hsqrt_mm1_pos.le h 2
      · intro h
        calc
          Real.sqrt ((m * (m + 1) : ℕ) : ℝ)
              ≤ Real.sqrt ((2 * γ0 * (d : ℝ) ^ (r / 2)) ^ 2) := Real.sqrt_le_sqrt h
          _ = 2 * γ0 * (d : ℝ) ^ (r / 2) := Real.sqrt_sq (by positivity)
    _ ↔ ((m * (m + 1) : ℕ) : ℝ) / (4 * γ0 ^ 2) ≤ (d : ℝ) ^ r := by
      rw [two_mul_gamma0_mul_rpow_sq hd γ0 r, div_le_iff₀' (by positivity)]

/-- Counterexample to `\label{eq_compare_tables}` (`main.tex`, line 502): for $\gamma_0 = 1$,
$r = 1/2$, $m = 3$, and $d = 25$, the paper's condition $d^r \ge m(m+1)/(4\gamma_0)$ holds
($5 \ge 3$), yet the $|R_m(\Sigma)|$ remainder bound is strictly larger than the
$\|\nabla R_m(\Sigma)\|$ remainder bound. -/
theorem erratum_compare_tables_counterexample :
    let d : ℕ := 25
    let m : ℕ := 3
    let γ0 : ℝ := 1
    let r : ℝ := 1 / 2
    (d : ℝ) ^ r ≥ ((m * (m + 1) : ℕ) : ℝ) / (4 * γ0) ∧
      ¬ ((gamma3 * gamma2 γ0 ^ m / Real.sqrt ((m + 1).factorial : ℝ)) *
          (d : ℝ) ^ (-(m : ℝ) * (1 - r) / 2) ≤
        (Real.sqrt (2 * Real.exp 1) * gamma2 γ0 ^ (m - 1) / Real.sqrt ((m - 1).factorial : ℝ)) *
          (d : ℝ) ^ (-(1 + ((m - 1 : ℕ) : ℝ) * (1 - r)) / 2)) := by
  dsimp only
  have h25 : ((25 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 5 := by
    rw [Nat.cast_ofNat, ← Real.sqrt_eq_rpow, show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [h25]
    norm_num
  · rw [normalizingBound_le_gradBound_iff (by norm_num) (by norm_num) zero_lt_one, h25]
    norm_num

/-- Counterexample to the unnumbered expansion display following `th_cov_matrix` (`main.tex`,
line 352), which writes $-\frac{2}{d+2}(\mathrm{tr}\,\Sigma) I_d$ instead of
$-\frac{2}{d^2(d+2)}(\mathrm{tr}\,\Sigma) I_d$: for $d = 2$ and $\Sigma = I_2$, the two matrix
expressions are unequal. -/
theorem erratum_l2_m3_algebra_counterexample :
    let d : ℕ := 2
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    (1 - (1 / (d : ℝ)) * S.trace) •
        ((1 / (d : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 / ((d : ℝ) * ((d : ℝ) + 2))) • (S.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (2 : ℝ) • S)) ≠
      (1 / (d : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ((2 / ((d : ℝ) + 2)) * S.trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 / ((d : ℝ) * ((d : ℝ) + 2))) • S -
        ((1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))) * S.trace ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ((2 / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))) * S.trace) • S := by
  dsimp only
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.trace] at h00
  norm_num at h00

end Papers.arxiv_2303_10290
