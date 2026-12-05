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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2303_10287.MeanDomainBounds
public import Papers.arxiv_2303_10287.SampleMoments

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2303_10287.ParameterSpace
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Existence and Uniqueness of MLEs for Truncated Multivariate Normal Distributions

Formalization of Section 4 and Section 7.3
Theorem 4.1 (iii), Remark 4.2, and
the combined Theorem 4.1 summary in Levine, Richards, and Su (`arXiv:2303.10287v3`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See
`Papers.arxiv_2303_10287.SampleMoments` for Theorem 4.1 (i)–(ii) and
`Papers.arxiv_2303_10287.MeanDomainBounds` for Proposition 4.7.

## Main declarations

- Theorem 4.1 (iii) and Remark 4.2 (polynomial zero sets, almost-sure interiority, and uniqueness
  of MLEs on $\mathcal{D}$ and on $\mathbb{R}^d \times \mathcal{S}_{++}^d$):
  `Papers.arxiv_2303_10287.mvPolynomial_eval_ne_zero_ae`,
  `Papers.arxiv_2303_10287.ae_sampleScatter_posDef`,
  `Papers.arxiv_2303_10287.ae_mem_interior_sampleMomentSet`,
  `Papers.arxiv_2303_10287.natLogLik`,
  `Papers.arxiv_2303_10287.natLogLik_def`,
  `Papers.arxiv_2303_10287.natLogLik_eq_sum_log_nefDensity`,
  `Papers.arxiv_2303_10287.natLogLik_eq_truncNormLogLik`,
  `Papers.arxiv_2303_10287.strictConcaveOn_natLogLik`,
  `Papers.arxiv_2303_10287.unique_isMaxOn_natLogLik`,
  `Papers.arxiv_2303_10287.unique_isMaxOn_sum_log_nefDensity`,
  `Papers.arxiv_2303_10287.unique_isMaxOn_truncNormLogLik`,
  `Papers.arxiv_2303_10287.thm_existence_mles`.
- Concrete non-vacuity witness: `Papers.arxiv_2303_10287.exists_mleExistence_witness_d1`.

## Source correspondence

- `truncated_multivariate_normal_TEST_v6.tex` (`arXiv:2303.10287v3`,
  lines 467–505 and 906–942; `\label{thm_existence_mles}`):
  - Theorem 4.1 (iii) and Remark 4.2: `mvPolynomial_eval_ne_zero_ae`, `ae_sampleScatter_posDef`,
    `ae_mem_interior_sampleMomentSet`, `natLogLik`, `natLogLik_eq_sum_log_nefDensity`,
    `natLogLik_eq_truncNormLogLik`, `strictConcaveOn_natLogLik`, `unique_isMaxOn_natLogLik`,
    `unique_isMaxOn_sum_log_nefDensity`, `unique_isMaxOn_truncNormLogLik`, `thm_existence_mles`.
  - Parts (i)–(ii) of Theorem 4.1 live in `Papers.arxiv_2303_10287.SampleMoments`, and
    Proposition 4.7 lives in
    `Papers.arxiv_2303_10287.MeanDomainBounds`.
-/

public section

namespace Papers.arxiv_2303_10287

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace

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

private lemma posDef_of_posSemidef_det_ne_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hdet : A.det ≠ 0) : A.PosDef := by
  classical
  rw [hA.isHermitian.posDef_iff_eigenvalues_pos]
  intro i
  refine lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm fun hi ↦ hdet ?_)
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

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

private lemma isProbabilityMeasure_truncNormLaw {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : SymMat d} (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (truncNormPDF d μ S x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_truncNormPDF_local μ hS)
      (ae_of_all _ (truncNormPDF_nonneg μ hS)),
    integral_truncNormPDF μ hS, ENNReal.ofReal_one]

private lemma ae_mem_posOrthant_truncNormSampleMeasure_local {d n : ℕ}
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

private lemma continuous_finCons (m : ℕ) :
    Continuous (fun z : ℝ × (Fin m → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) z.1 z.2) := by
  rw [continuous_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero]; exact continuous_fst
  · simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_snd

private lemma mvPolynomial_eval_ne_zero_ae_succ {m : ℕ}
    (ih : ∀ {p : MvPolynomial (Fin m) ℝ}, p ≠ 0 →
      ∀ᵐ v ∂(volume : Measure (Fin m → ℝ)), MvPolynomial.eval v p ≠ 0)
    {p : MvPolynomial (Fin (m + 1)) ℝ} (hp : p ≠ 0) :
    ∀ᵐ v ∂(volume : Measure (Fin (m + 1) → ℝ)), MvPolynomial.eval v p ≠ 0 := by
  let q : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.finSuccEquiv ℝ m p
  have hq_ne : q ≠ 0 := fun h0 ↦
    hp ((MvPolynomial.finSuccEquiv ℝ m).injective (by simpa [q] using h0))
  have hae_w : ∀ᵐ w ∂(volume : Measure (Fin m → ℝ)),
      MvPolynomial.eval w q.leadingCoeff ≠ 0 := ih (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
  have hcont_p : Continuous (fun v : Fin (m + 1) → ℝ ↦ MvPolynomial.eval v p) :=
    MvPolynomial.continuous_eval p
  have hmeas_prod : MeasurableSet {z : ℝ × (Fin m → ℝ) |
      MvPolynomial.eval (Fin.cons (α := fun _ ↦ ℝ) z.1 z.2) p ≠ 0} :=
    (isOpen_ne.preimage (hcont_p.comp (continuous_finCons m))).measurableSet
  have hmeas_swap : MeasurableSet {z : (Fin m → ℝ) × ℝ |
      MvPolynomial.eval (Fin.cons (α := fun _ ↦ ℝ) z.2 z.1) p ≠ 0} :=
    (isOpen_ne.preimage (hcont_p.comp ((continuous_finCons m).comp continuous_swap))).measurableSet
  have hae_swap : ∀ᵐ z ∂((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ)),
      MvPolynomial.eval (Fin.cons (α := fun _ ↦ ℝ) z.2 z.1) p ≠ 0 := by
    refine (Measure.ae_prod_iff_ae_ae hmeas_swap).mpr ?_
    filter_upwards [hae_w] with w hw
    let r : Polynomial ℝ := q.map (MvPolynomial.eval w)
    have hr_ne : r ≠ 0 := fun hr0 ↦ by
      have hcoeff0 : r.coeff q.natDegree = 0 := by rw [hr0]; simp
      rw [Polynomial.coeff_map] at hcoeff0; exact hw hcoeff0
    rw [ae_iff, show {t : ℝ | ¬ MvPolynomial.eval (Fin.cons (α := fun _ ↦ ℝ) t w) p ≠ 0} =
        {t : ℝ | r.IsRoot t} by
      ext t; simp only [mem_ofPred_eq, not_not, Polynomial.IsRoot, r, q,
        MvPolynomial.eval_eq_eval_mv_eval']]
    exact (Polynomial.finite_setOfPred_isRoot hr_ne).measure_zero volume
  have hae_prod : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))),
      MvPolynomial.eval (Fin.cons (α := fun _ ↦ ℝ) z.1 z.2) p ≠ 0 := by
    have hmp_swap : MeasurePreserving Prod.swap
        ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      Measure.measurePreserving_swap
    rw [← hmp_swap.map_eq]
    exact (ae_map_iff measurable_swap.aemeasurable hmeas_prod).mpr hae_swap
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  rw [← hmp.map_eq]
  refine (ae_map_iff hmp.measurable.aemeasurable
    (isOpen_ne.preimage hcont_p).measurableSet).mpr ?_
  filter_upwards [hae_prod] with z hz
  have hcons : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm z =
      Fin.cons (α := fun _ ↦ ℝ) z.1 z.2 := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [MeasurableEquiv.piFinSuccAbove]
  rw [hcons]; exact hz

/-! ### Theorem 4.1 (iii) and Remark 4.2: Polynomial Zero Sets, Interiority, and Uniqueness -/

/-- A nonzero real multivariate polynomial vanishes on a Lebesgue-null set (Malley's lemma). -/
theorem mvPolynomial_eval_ne_zero_ae {m : ℕ} {p : MvPolynomial (Fin m) ℝ} (hp : p ≠ 0) :
    ∀ᵐ v ∂(volume : Measure (Fin m → ℝ)), MvPolynomial.eval v p ≠ 0 := by
  induction m with
  | zero =>
    let e := MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)
    have hne : e p ≠ 0 := fun h0 ↦ hp (e.injective (by simpa using h0))
    have hp_eq : p = MvPolynomial.C (e p) := by
      have h := e.symm_apply_apply p
      rw [MvPolynomial.isEmptyRingEquiv_symm_apply] at h
      exact h.symm
    exact ae_of_all _ fun v ↦ by rw [hp_eq, MvPolynomial.eval_C]; exact hne
  | succ m ih => exact mvPolynomial_eval_ne_zero_ae_succ ih hp

private lemma volume_preserving_uncurry_sample (d n : ℕ) :
    MeasurePreserving
      (fun (v : Fin (n * d) → ℝ) (j : Fin n) ↦
        WithLp.toLp 2 (fun i : Fin d ↦ v (finProdFinEquiv (j, i))))
      (volume : Measure (Fin (n * d) → ℝ))
      (Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  let e1 : (Fin (n * d) → ℝ) ≃ᵐ (Fin n × Fin d → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin d ↦ ℝ) finProdFinEquiv.symm
  have hmp1 : MeasurePreserving e1 volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin n × Fin d ↦ ℝ)
      finProdFinEquiv.symm
  let e2 : (Fin n × Fin d → ℝ) ≃ᵐ (Fin n → Fin d → ℝ) :=
    { toFun := fun f j i ↦ f (j, i)
      invFun := fun g p ↦ g p.1 p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun :=
        (continuous_pi fun j ↦ continuous_pi fun i ↦ continuous_apply (j, i)).measurable
      measurable_invFun :=
        (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)).measurable }
  have hmp2_symm : MeasurePreserving e2.symm volume volume := by
    refine ⟨e2.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply e2.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e2.symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun j : Fin n ↦ Set.univ.pi fun i : Fin d ↦ s (j, i) := by
      ext g
      simp only [mem_preimage, mem_univ_pi, e2]
      exact ⟨fun h j i ↦ h (j, i), fun h ⟨j, i⟩ ↦ h j i⟩
    rw [hpre, MeasureTheory.volume_pi_pi]
    simp_rw [MeasureTheory.volume_pi_pi]
    exact (Fintype.prod_prod_type fun p : Fin n × Fin d ↦ volume (s p)).symm
  have hmp3 : MeasurePreserving
      (fun (g : Fin n → Fin d → ℝ) (j : Fin n) ↦ WithLp.toLp 2 (g j))
      (volume : Measure (Fin n → Fin d → ℝ))
      (Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    rw [← MeasureTheory.volume_pi]
    exact MeasureTheory.volume_preserving_pi fun _ : Fin n ↦
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)).symm
  have hcomp := (hmp3.comp hmp2_symm.symm).comp hmp1
  rwa [show (((fun (g : Fin n → Fin d → ℝ) (j : Fin n) ↦ WithLp.toLp 2 (g j)) ∘
      ⇑e2.symm.symm) ∘ ⇑e1) =
    fun (v : Fin (n * d) → ℝ) (j : Fin n) ↦
      WithLp.toLp 2 (fun i : Fin d ↦ v (finProdFinEquiv (j, i))) from by
    funext v j; apply WithLp.ofLp_injective 2; funext i
    simp [e1, e2, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]] at hcomp

private lemma exists_sampleScatter_posDef_of_lt {d n : ℕ} (hdn : d < n) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin d), (sampleScatter x (sampleMean x)).PosDef := by
  let x : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦
    if hj : (j : ℕ) < d then EuclideanSpace.single ⟨j, hj⟩ 1 else 0
  refine ⟨x, sampleScatter_isSymm x (sampleMean x), fun v hv ↦ ?_⟩
  rw [finsupp_quadForm_eq_dotProduct]
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (v : Fin d → ℝ)
  have hu : u ≠ 0 := by simpa [u] using hv
  have hquad : star (v : Fin d → ℝ) ⬝ᵥ (sampleScatter x (sampleMean x)).mulVec (v : Fin d → ℝ) =
      ((n : ℝ)⁻¹) * ∑ j : Fin n, ⟪u, x j - sampleMean x⟫ ^ 2 := by
    have hinner : star (v : Fin d → ℝ) ⬝ᵥ (sampleScatter x (sampleMean x)).mulVec (v : Fin d → ℝ) =
        ⟪u, (sampleScatter x (sampleMean x)).toEuclideanLin u⟫ := by
      rw [inner_toEuclideanLin_sum]
      simp only [star_trivial, dotProduct, Matrix.mulVec, u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner, sampleScatter_def]
    have hterm : ∀ k : Fin n,
        ⟪u, x k - sampleMean x⟫ ^ 2 =
          ∑ i : Fin d, ∑ j : Fin d,
            (x k - sampleMean x) i * (x k - sampleMean x) j * u i * u j := fun k ↦ by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [inner_toEuclideanLin_sum, Matrix.smul_apply, Matrix.sum_apply, outerProd_apply,
      smul_eq_mul, hterm, Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
    (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm fun hsum0 ↦ hu ?_))
  have hall0 : ∀ j : Fin n, ⟪u, x j - sampleMean x⟫ = 0 := fun j ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 j
      (Finset.mem_univ j))
  have hmean0 : ⟪u, sampleMean x⟫ = 0 := by
    have hjd := hall0 ⟨d, hdn⟩
    have hxd : x ⟨d, hdn⟩ = 0 := by simp [x]
    rwa [hxd, zero_sub, inner_neg_right, neg_eq_zero] at hjd
  ext i
  have hji := hall0 ⟨i.1, i.2.trans hdn⟩
  have hxi : x ⟨i.1, i.2.trans hdn⟩ = EuclideanSpace.single i 1 := by simp [x, i.2]
  rwa [hxi, inner_sub_right, hmean0, sub_zero, EuclideanSpace.inner_single_right, conj_trivial,
    one_mul] at hji

/-- Theorem `\label{thm_existence_mles}` (iii), first step: when $n > d$ and
$\boldsymbol{\Sigma} > 0$, the centered sample scatter matrix $\mathbf{S}(\bar{\mathbf{x}})$ is
positive definite almost surely under the i.i.d. truncated normal sample measure. -/
theorem ae_sampleScatter_posDef {d n : ℕ} (hdn : d < n) (μ : EuclideanSpace ℝ (Fin d))
    {S : SymMat d} (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    ∀ᵐ x ∂(truncNormSampleMeasure d n μ S), (sampleScatter x (sampleMean x)).PosDef := by
  have hn : 1 ≤ n := by omega
  let e : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
  let Mpoly : Matrix (Fin d) (Fin d) (MvPolynomial (Fin (n * d)) ℝ) :=
    Matrix.of fun a b ↦
      MvPolynomial.C ((n : ℝ)⁻¹) *
        ∑ j : Fin n,
          (MvPolynomial.X (e (j, a)) -
            MvPolynomial.C ((n : ℝ)⁻¹) * ∑ k : Fin n, MvPolynomial.X (e (k, a))) *
          (MvPolynomial.X (e (j, b)) -
            MvPolynomial.C ((n : ℝ)⁻¹) * ∑ k : Fin n, MvPolynomial.X (e (k, b)))
  let pdet : MvPolynomial (Fin (n * d)) ℝ := Mpoly.det
  let toSample : (Fin (n * d) → ℝ) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun v j ↦ WithLp.toLp 2 (fun i : Fin d ↦ v (e (j, i)))
  have heval_mat : ∀ v : Fin (n * d) → ℝ,
      Mpoly.map (MvPolynomial.eval v) =
        sampleScatter (toSample v) (sampleMean (toSample v)) := fun v ↦ by
    ext a b
    simp only [Matrix.map_apply, Mpoly, Matrix.of_apply, map_mul, MvPolynomial.eval_C, map_sum,
      map_sub, MvPolynomial.eval_X, sampleScatter_def, sampleMean_def, Matrix.smul_apply,
      Matrix.sum_apply, outerProd_apply, smul_eq_mul, PiLp.sub_apply, WithLp.ofLp_smul,
      Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, toSample]
  have heval_det : ∀ v : Fin (n * d) → ℝ,
      MvPolynomial.eval v pdet =
        (sampleScatter (toSample v) (sampleMean (toSample v))).det := fun v ↦ by
    dsimp only [pdet]
    rw [RingHom.map_det (MvPolynomial.eval v) Mpoly, RingHom.mapMatrix_apply, heval_mat v]
  have hpdet_ne : pdet ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := exists_sampleScatter_posDef_of_lt hdn
    intro h0
    let v₀ : Fin (n * d) → ℝ := fun k ↦ x₀ (e.symm k).1 (e.symm k).2
    have hto : toSample v₀ = x₀ := by
      funext j; apply WithLp.ofLp_injective 2; funext i; simp [toSample, v₀]
    have hdet0 := heval_det v₀
    rw [h0, map_zero, hto] at hdet0
    exact hx₀.det_pos.ne' hdet0.symm
  have hae_v : ∀ᵐ v ∂(volume : Measure (Fin (n * d) → ℝ)),
      (sampleScatter (toSample v) (sampleMean (toSample v))).det ≠ 0 := by
    filter_upwards [mvPolynomial_eval_ne_zero_ae hpdet_ne] with v hv
    rwa [← heval_det v]
  have hmp := volume_preserving_uncurry_sample d n
  have hcont_det : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (sampleScatter x (sampleMean x)).det) := by
    have hscat : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        sampleScatter x (sampleMean x)) := by
      rw [show (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ sampleScatter x (sampleMean x)) =
          fun x ↦ sampleSecondMoment x - outerProd (sampleMean x) (sampleMean x) from
        funext fun x ↦ (sampleSecondMoment_sub_outerProd_sampleMean hn x).symm]
      exact (continuous_sampleSecondMoment d n).sub
        ((continuous_outerProd_self d).comp (continuous_sampleMean d n))
    exact hscat.matrix_det
  have hae_pi : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      (sampleScatter x (sampleMean x)).det ≠ 0 := by
    rw [← hmp.map_eq]
    exact (ae_map_iff (p := fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (sampleScatter x (sampleMean x)).det ≠ 0)
      hmp.measurable.aemeasurable (isOpen_ne.preimage hcont_det).measurableSet).mpr hae_v
  have hac : truncNormSampleMeasure d n μ S ≪
      Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [truncNormSampleMeasure_def]
    have : IsProbabilityMeasure
        (volume.withDensity (fun x ↦ ENNReal.ofReal (truncNormPDF d μ S x))) :=
      isProbabilityMeasure_truncNormLaw μ hS
    rw [TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun _ ↦ (measurable_truncNormPDF_local μ S).ennreal_ofReal)]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hac hae_pi] with x hdet
  have hpsd : (sampleScatter x (sampleMean x)).PosSemidef := by
    rw [sampleScatter_def]
    exact (posSemidef_finset_sum Finset.univ fun j _ ↦
      posSemidef_outerProd (x j - sampleMean x)).smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact posDef_of_posSemidef_det_ne_zero hpsd hdet

/-- Theorem `\label{thm_existence_mles}` (iii): if $n > d$, then almost surely
$(\mathbf{T}_1, \mathbf{T}_2) \in \mathrm{Int}(\mathcal{C}_d)$. -/
theorem ae_mem_interior_sampleMomentSet {d n : ℕ} (hdn : d < n) (μ : EuclideanSpace ℝ (Fin d))
    {S : SymMat d} (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    ∀ᵐ x ∂(truncNormSampleMeasure d n μ S),
      (sampleMean x, mkSymMat (sampleSecondMoment x) (sampleSecondMoment_isSymm x)) ∈
        interior (sampleMomentSet d) := by
  have hn : 1 ≤ n := by omega
  filter_upwards [ae_mem_posOrthant_truncNormSampleMeasure_local (n := n) μ hS,
    ae_sampleScatter_posDef hdn μ hS] with x hx_pos hscat_pd
  rw [interior_sampleMomentSet_eq d]
  refine ⟨mem_posOrthant_iff.mpr fun i ↦ ?_, ?_⟩
  · rw [sampleMean_def, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      smul_eq_mul]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
      (Finset.sum_pos (fun j _ ↦ mem_posOrthant_iff.mp (hx_pos j) i)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  · rw [coe_mkSymMat, sampleSecondMoment_sub_outerProd_sampleMean hn x]
    exact hscat_pd

/-- Log-likelihood $\ell(\boldsymbol{\theta}, \boldsymbol{\Theta}) =
\sum_{j=1}^n (\boldsymbol{\theta}'\mathbf{x}_j - \mathbf{x}_j'\boldsymbol{\Theta}\mathbf{x}_j) -
n K_T(\boldsymbol{\theta}, \boldsymbol{\Theta})$ in natural exponential-family coordinates
(`arXiv:2303.10287v3`, lines 941–942). -/
noncomputable def natLogLik {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) : ℝ :=
  (∑ j : Fin n, natLinearForm d θ M (x j)) - (n : ℝ) * cgf d θ M

theorem natLogLik_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    natLogLik x θ M = (∑ j : Fin n, natLinearForm d θ M (x j)) - (n : ℝ) * cgf d θ M := by
  rw [natLogLik]

/-- For positive-orthant samples $\mathbf{x}_1, \ldots, \mathbf{x}_n \in \mathbb{R}_+^d$,
$\sum_{j=1}^n \log p(\mathbf{x}_j; \boldsymbol{\theta}, \boldsymbol{\Theta}) =
\ell(\boldsymbol{\theta}, \boldsymbol{\Theta})$. -/
theorem natLogLik_eq_sum_log_nefDensity {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j, x j ∈ posOrthant d) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    (∑ j : Fin n, Real.log (nefDensity d θ M (x j))) = natLogLik x θ M := by
  have hterm : ∀ j : Fin n,
      Real.log (nefDensity d θ M (x j)) = natLinearForm d θ M (x j) - cgf d θ M := fun j ↦ by
    rw [nefDensity_of_mem θ M (hx j), Real.log_exp]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, natLogLik_def]

/-- Equivalence of the natural-parameter log-likelihood and the $(\boldsymbol{\mu},
\boldsymbol{\Sigma})$ log-likelihood under $\boldsymbol{\theta} =
\boldsymbol{\Sigma}^{-1}\boldsymbol{\mu}$ and $\boldsymbol{\Theta} =
\frac{1}{2}\boldsymbol{\Sigma}^{-1}$. -/
theorem natLogLik_eq_truncNormLogLik {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    natLogLik x ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin μ)
        ((1 / 2 : ℝ) • mkSymMat (S : Matrix (Fin d) (Fin d) ℝ)⁻¹ hS.inv.1) =
      truncNormLogLik x μ S := by
  let SMat := (S : Matrix (Fin d) (Fin d) ℝ)
  let PsiMat := SMat⁻¹
  have hPsi : PsiMat.PosDef := hS.inv
  let θ := PsiMat.toEuclideanLin μ
  let M : SymMat d := (1 / 2 : ℝ) • mkSymMat PsiMat hPsi.1
  have hPsi_inv : PsiMat⁻¹ = SMat :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit)
  have hPsi_inv_θ : PsiMat⁻¹.toEuclideanLin θ = μ := by
    ext i
    simp only [θ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, hPsi_inv, PsiMat,
      Matrix.mul_nonsing_inv SMat ((Matrix.isUnit_iff_isUnit_det SMat).mp hS.isUnit),
      Matrix.one_mulVec]
  have hquad : ∀ w : EuclideanSpace ℝ (Fin d),
      natLinearForm d θ M w =
        (1 / 2 : ℝ) * ⟪μ, PsiMat.toEuclideanLin μ⟫ -
          (1 / 2 : ℝ) * ⟪w - μ, PsiMat.toEuclideanLin (w - μ)⟫ := fun w ↦ by
    have hsq := complete_square_posDef hPsi θ w
    rw [hPsi_inv_θ] at hsq
    rw [natLinearForm_def, show (M : Matrix (Fin d) (Fin d) ℝ) = (1 / 2 : ℝ) • PsiMat from
      congrArg ((1 / 2 : ℝ) • ·) (coe_mkSymMat PsiMat hPsi.1)]
    have hsmul : ⟪w, ((1 / 2 : ℝ) • PsiMat).toEuclideanLin w⟫ =
        (1 / 2 : ℝ) * ⟪w, PsiMat.toEuclideanLin w⟫ := by
      rw [inner_toEuclideanLin_sum, inner_toEuclideanLin_sum]
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsmul]; exact hsq
  have hL : laplaceTransform d θ M =
      Real.exp ((1 / 2 : ℝ) * ⟪μ, PsiMat.toEuclideanLin μ⟫) * truncNormNormConst d μ S := by
    rw [laplaceTransform_def, truncNormNormConst_def, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by
      dsimp only; rw [hquad w, sub_eq_add_neg, Real.exp_add, ← neg_mul])
  have hcgf : cgf d θ M =
      (1 / 2 : ℝ) * ⟪μ, PsiMat.toEuclideanLin μ⟫ + Real.log (truncNormNormConst d μ S) := by
    rw [cgf_def, hL, Real.log_mul (Real.exp_pos _).ne' (truncNormNormConst_pos μ hS).ne',
      Real.log_exp]
  rw [natLogLik_def, truncNormLogLik_def]
  change (∑ j : Fin n, natLinearForm d θ M (x j)) - (n : ℝ) * cgf d θ M = _
  simp_rw [hquad, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, hcgf]
  ring

private lemma natLinearForm_smul_add_local {d : ℕ} (a b : ℝ)
    (p q : EuclideanSpace ℝ (Fin d) × SymMat d) (w : EuclideanSpace ℝ (Fin d)) :
    natLinearForm d (a • p + b • q).1 (a • p + b • q).2 w =
      a * natLinearForm d p.1 p.2 w + b * natLinearForm d q.1 q.2 w := by
  rw [← dualParamOfNat_inner_eq_natLinearForm, ← dualParamOfNat_inner_eq_natLinearForm,
    ← dualParamOfNat_inner_eq_natLinearForm]
  rw [show ((a • p + b • q).1, (a • p + b • q).2) = a • p + b • q from Prod.mk.eta,
    dualParamOfNat_smul_add]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Remark `\label{rem_existence_mles}` (ii): for $n \ge 1$, the natural-parameter log-likelihood
$\ell(\boldsymbol{\theta}, \boldsymbol{\Theta})$ is strictly concave on the convex natural
parameter space $\mathcal{D}$. -/
theorem strictConcaveOn_natLogLik {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    StrictConcaveOn ℝ (naturalParamSpace d) (Function.uncurry (natLogLik x)) := by
  refine ⟨convex_naturalParamSpace d, fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcgf := (strictConvexOn_cgf d).2 hp hq hpq ha hb hab
  simp only [smul_eq_mul] at hcgf ⊢
  change a * natLogLik x p.1 p.2 + b * natLogLik x q.1 q.2 <
    natLogLik x (a • p + b • q).1 (a • p + b • q).2
  simp only [natLogLik_def]
  have hlin : (∑ j : Fin n, natLinearForm d (a • p + b • q).1 (a • p + b • q).2 (x j)) =
      a * (∑ j : Fin n, natLinearForm d p.1 p.2 (x j)) +
        b * (∑ j : Fin n, natLinearForm d q.1 q.2 (x j)) := by
    simp_rw [natLinearForm_smul_add_local, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin]; nlinarith

/-- Theorem `\label{thm_existence_mles}` (iii) (canonical coordinates): if $n \ge 1$ and the
log-likelihood has a maximizer on $\mathcal{D}$, then that maximizer is unique. -/
theorem unique_isMaxOn_natLogLik {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {p₁ p₂ : EuclideanSpace ℝ (Fin d) × SymMat d}
    (hp₁ : p₁ ∈ naturalParamSpace d) (hp₂ : p₂ ∈ naturalParamSpace d)
    (hmax₁ : IsMaxOn (Function.uncurry (natLogLik x)) (naturalParamSpace d) p₁)
    (hmax₂ : IsMaxOn (Function.uncurry (natLogLik x)) (naturalParamSpace d) p₂) :
    p₁ = p₂ := by
  by_contra hne
  have hm_mem : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) ∈ naturalParamSpace d :=
    convex_naturalParamSpace d hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  have hlt := (strictConcaveOn_natLogLik hn x).2 hp₁ hp₂ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  linarith [isMaxOn_iff.mp hmax₁ _ hm_mem, isMaxOn_iff.mp hmax₂ _ hp₁,
    isMaxOn_iff.mp hmax₁ _ hp₂]

/-- Theorem `\label{thm_existence_mles}` (iii) (exponential-family density sum form): if $n \ge 1$
and $\mathbf{x}_1, \ldots, \mathbf{x}_n \in \mathbb{R}_+^d$, then any maximizer of
$\sum_{j=1}^n \log p(\mathbf{x}_j; \boldsymbol{\theta}, \boldsymbol{\Theta})$ on $\mathcal{D}$
is unique. -/
theorem unique_isMaxOn_sum_log_nefDensity {d n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ j, x j ∈ posOrthant d)
    {p₁ p₂ : EuclideanSpace ℝ (Fin d) × SymMat d}
    (hp₁ : p₁ ∈ naturalParamSpace d) (hp₂ : p₂ ∈ naturalParamSpace d)
    (hmax₁ : IsMaxOn (fun p : EuclideanSpace ℝ (Fin d) × SymMat d ↦
        ∑ j : Fin n, Real.log (nefDensity d p.1 p.2 (x j))) (naturalParamSpace d) p₁)
    (hmax₂ : IsMaxOn (fun p : EuclideanSpace ℝ (Fin d) × SymMat d ↦
        ∑ j : Fin n, Real.log (nefDensity d p.1 p.2 (x j))) (naturalParamSpace d) p₂) :
    p₁ = p₂ := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × SymMat d ↦
      ∑ j : Fin n, Real.log (nefDensity d p.1 p.2 (x j))) =
      Function.uncurry (natLogLik x) :=
    funext fun p ↦ natLogLik_eq_sum_log_nefDensity hx p.1 p.2
  rw [heq] at hmax₁ hmax₂
  exact unique_isMaxOn_natLogLik hn x hp₁ hp₂ hmax₁ hmax₂

/-- Theorem `\label{thm_existence_mles}` (iii) (original $(\boldsymbol{\mu}, \boldsymbol{\Sigma})$
coordinates): if $n \ge 1$ and the log-likelihood $\ell(\boldsymbol{\mu}, \boldsymbol{\Sigma})$
has a maximizer on $\mathbb{R}^d \times \mathcal{S}_{++}^d$, then that maximizer is unique. -/
theorem unique_isMaxOn_truncNormLogLik {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {p₁ p₂ : EuclideanSpace ℝ (Fin d) × SymMat d}
    (hp₁ : p₁ ∈ Set.univ ×ˢ {S : SymMat d | (S : Matrix (Fin d) (Fin d) ℝ).PosDef})
    (hp₂ : p₂ ∈ Set.univ ×ˢ {S : SymMat d | (S : Matrix (Fin d) (Fin d) ℝ).PosDef})
    (hmax₁ : IsMaxOn (Function.uncurry (truncNormLogLik x))
      (Set.univ ×ˢ {S : SymMat d | (S : Matrix (Fin d) (Fin d) ℝ).PosDef}) p₁)
    (hmax₂ : IsMaxOn (Function.uncurry (truncNormLogLik x))
      (Set.univ ×ˢ {S : SymMat d | (S : Matrix (Fin d) (Fin d) ℝ).PosDef}) p₂) :
    p₁ = p₂ := by
  have hS₁ : (p₁.2 : Matrix (Fin d) (Fin d) ℝ).PosDef := hp₁.2
  have hS₂ : (p₂.2 : Matrix (Fin d) (Fin d) ℝ).PosDef := hp₂.2
  let q₁ : EuclideanSpace ℝ (Fin d) × SymMat d :=
    ((p₁.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin p₁.1,
      (1 / 2 : ℝ) • mkSymMat (p₁.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹ hS₁.inv.1)
  let q₂ : EuclideanSpace ℝ (Fin d) × SymMat d :=
    ((p₂.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin p₂.1,
      (1 / 2 : ℝ) • mkSymMat (p₂.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹ hS₂.inv.1)
  have hq₁_full : q₁ ∈ omegaFull d := by
    rw [mem_omegaFull_iff, show (q₁.2 : Matrix (Fin d) (Fin d) ℝ) =
      (1 / 2 : ℝ) • (p₁.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹ from
      congrArg ((1 / 2 : ℝ) • ·) (coe_mkSymMat _ _)]
    exact hS₁.inv.smul (by norm_num)
  have hq₂_full : q₂ ∈ omegaFull d := by
    rw [mem_omegaFull_iff, show (q₂.2 : Matrix (Fin d) (Fin d) ℝ) =
      (1 / 2 : ℝ) • (p₂.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹ from
      congrArg ((1 / 2 : ℝ) • ·) (coe_mkSymMat _ _)]
    exact hS₂.inv.smul (by norm_num)
  by_contra hne
  have hq_ne : q₁ ≠ q₂ := by
    intro hqeq; apply hne
    have hM_eq : (p₁.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = (p₂.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹ := by
      have h2 := congrArg (fun r : EuclideanSpace ℝ (Fin d) × SymMat d ↦
        (2 : ℝ) • (r.2 : Matrix (Fin d) (Fin d) ℝ)) hqeq
      have hq1_val : (q₁.2 : Matrix (Fin d) (Fin d) ℝ) =
          (1 / 2 : ℝ) • (p₁.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹ :=
        (selfAdjoint.val_smul _ _).trans (congrArg ((1 / 2 : ℝ) • ·) (coe_mkSymMat _ _))
      have hq2_val : (q₂.2 : Matrix (Fin d) (Fin d) ℝ) =
          (1 / 2 : ℝ) • (p₂.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹ :=
        (selfAdjoint.val_smul _ _).trans (congrArg ((1 / 2 : ℝ) • ·) (coe_mkSymMat _ _))
      rw [hq1_val, hq2_val, smul_smul, smul_smul] at h2
      norm_num at h2; exact h2
    have hS_eq : p₁.2 = p₂.2 := Subtype.ext (by
      rw [← Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₁.isUnit),
        hM_eq,
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₂.isUnit)])
    have hμ_eq : p₁.1 = p₂.1 := by
      have h1 := congrArg Prod.fst hqeq
      dsimp only [q₁, q₂] at h1; rw [hM_eq] at h1
      have hmul := congrArg (p₂.2 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin h1
      have hcancel : ∀ v : EuclideanSpace ℝ (Fin d),
          (p₂.2 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
            ((p₂.2 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin v) = v := fun v ↦ by
        ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS₂.isUnit)]
      rwa [hcancel p₁.1, hcancel p₂.1] at hmul
    exact Prod.ext hμ_eq hS_eq
  let m : EuclideanSpace ℝ (Fin d) × SymMat d := (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂
  have hm_pd : (m.2 : Matrix (Fin d) (Fin d) ℝ).PosDef :=
    ((mem_omegaFull_iff.mp hq₁_full).smul (by norm_num)).add
      ((mem_omegaFull_iff.mp hq₂_full).smul (by norm_num))
  let Psi_m : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • (m.2 : Matrix (Fin d) (Fin d) ℝ)
  have hPsi_m : Psi_m.PosDef := hm_pd.smul (by norm_num)
  let S_m : SymMat d := mkSymMat Psi_m⁻¹ hPsi_m.inv.1
  have hS_m_eq : (S_m : Matrix (Fin d) (Fin d) ℝ) = Psi_m⁻¹ := coe_mkSymMat _ _
  have hS_m : (S_m : Matrix (Fin d) (Fin d) ℝ).PosDef := by
    rw [hS_m_eq]; exact hPsi_m.inv
  let μ_m : EuclideanSpace ℝ (Fin d) := Psi_m⁻¹.toEuclideanLin m.1
  have hS_m_inv : (S_m : Matrix (Fin d) (Fin d) ℝ)⁻¹ = Psi_m := by
    rw [hS_m_eq]
    exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPsi_m.isUnit)
  have hm_eq : ((S_m : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin μ_m,
      (1 / 2 : ℝ) • mkSymMat (S_m : Matrix (Fin d) (Fin d) ℝ)⁻¹ hS_m.inv.1) = m := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i
      simp only [hS_m_inv, μ_m, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPsi_m.isUnit),
        Matrix.one_mulVec]
    · simp only [selfAdjoint.val_smul, coe_mkSymMat, hS_m_inv, Psi_m, smul_smul]; norm_num
  have hlt := (strictConcaveOn_natLogLik hn x).2
    (omegaFull_subset_naturalParamSpace d hq₁_full)
    (omegaFull_subset_naturalParamSpace d hq₂_full) hq_ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Function.uncurry] at hlt
  have hv1 : natLogLik x q₁.1 q₁.2 = truncNormLogLik x p₁.1 p₁.2 :=
    natLogLik_eq_truncNormLogLik x p₁.1 hS₁
  have hv2 : natLogLik x q₂.1 q₂.2 = truncNormLogLik x p₂.1 p₂.2 :=
    natLogLik_eq_truncNormLogLik x p₂.1 hS₂
  have hvm : natLogLik x ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂).1
      ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂).2 = truncNormLogLik x μ_m S_m := by
    have h := natLogLik_eq_truncNormLogLik x μ_m hS_m
    rwa [show ((S_m : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin μ_m) = m.1 from
        congrArg Prod.fst hm_eq,
      show ((1 / 2 : ℝ) • mkSymMat (S_m : Matrix (Fin d) (Fin d) ℝ)⁻¹ hS_m.inv.1) = m.2 from
        congrArg Prod.snd hm_eq] at h
  have hle_m : truncNormLogLik x μ_m S_m ≤ truncNormLogLik x p₁.1 p₁.2 :=
    isMaxOn_iff.mp hmax₁ (μ_m, S_m) ⟨mem_univ _, hS_m⟩
  have hle_12 : truncNormLogLik x p₁.1 p₁.2 ≤ truncNormLogLik x p₂.1 p₂.2 :=
    isMaxOn_iff.mp hmax₂ p₁ hp₁
  have hle_21 : truncNormLogLik x p₂.1 p₂.2 ≤ truncNormLogLik x p₁.1 p₁.2 :=
    isMaxOn_iff.mp hmax₁ p₂ hp₂
  linarith

/-- **Theorem 4.1**: for an i.i.d. sample
$\mathbf{X}_1, \ldots, \mathbf{X}_n$ from $N_d(\boldsymbol{\mu}, \boldsymbol{\Sigma}; \mathbf{0})$
with $\boldsymbol{\Sigma} > 0$ and $n > d$:
(i) $(\mathbf{T}_1, \mathbf{T}_2)$ is sufficient for $(\boldsymbol{\mu}, \boldsymbol{\Sigma})$;
(ii) $\mathcal{C}_d$ is closed, convex, and contains the convex support of
$(\mathbf{T}_1, \mathbf{T}_2)$;
(iii) almost surely $(\mathbf{T}_1, \mathbf{T}_2) \in \mathrm{Int}(\mathcal{C}_d)$, and any
maximizer of the log-likelihood on $\mathcal{D}$ (or on $\mathbb{R}^d \times \mathcal{S}_{++}^d$)
is unique. -/
theorem thm_existence_mles {d n : ℕ} (hdn : d < n) (μ : EuclideanSpace ℝ (Fin d))
    {S : SymMat d} (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    ProbabilityTheory.IsCondExpSufficientStatistic
      (fun p : {p : EuclideanSpace ℝ (Fin d) × SymMat d //
          (p.2 : Matrix (Fin d) (Fin d) ℝ).PosDef} ↦
        truncNormSampleMeasure d n p.1.1 p.1.2)
      (fun x ↦ (sampleMean x, sampleSecondMoment x)) ∧
    (IsClosed (sampleMomentSet d) ∧ Convex ℝ (sampleMomentSet d) ∧
      closure (convexHull ℝ (Measure.support
        ((truncNormSampleMeasure d n μ S).map
          (fun x ↦ (sampleMean x, mkSymMat (sampleSecondMoment x)
            (sampleSecondMoment_isSymm x)))))) ⊆
        sampleMomentSet d) ∧
    ((∀ᵐ x ∂(truncNormSampleMeasure d n μ S),
        (sampleMean x, mkSymMat (sampleSecondMoment x) (sampleSecondMoment_isSymm x)) ∈
          interior (sampleMomentSet d)) ∧
      (∀ (x : Fin n → EuclideanSpace ℝ (Fin d))
        {p₁ p₂ : EuclideanSpace ℝ (Fin d) × SymMat d},
        p₁ ∈ naturalParamSpace d → p₂ ∈ naturalParamSpace d →
        IsMaxOn (Function.uncurry (natLogLik x)) (naturalParamSpace d) p₁ →
        IsMaxOn (Function.uncurry (natLogLik x)) (naturalParamSpace d) p₂ → p₁ = p₂) ∧
      (∀ (x : Fin n → EuclideanSpace ℝ (Fin d))
        {p₁ p₂ : EuclideanSpace ℝ (Fin d) × SymMat d},
        p₁ ∈ Set.univ ×ˢ {S : SymMat d | (S : Matrix (Fin d) (Fin d) ℝ).PosDef} →
        p₂ ∈ Set.univ ×ˢ {S : SymMat d | (S : Matrix (Fin d) (Fin d) ℝ).PosDef} →
        IsMaxOn (Function.uncurry (truncNormLogLik x))
          (Set.univ ×ˢ {S : SymMat d | (S : Matrix (Fin d) (Fin d) ℝ).PosDef}) p₁ →
        IsMaxOn (Function.uncurry (truncNormLogLik x))
          (Set.univ ×ˢ {S : SymMat d | (S : Matrix (Fin d) (Fin d) ℝ).PosDef}) p₂ →
        p₁ = p₂)) :=
  ⟨isCondExpSufficientStatistic_sampleMoments d n,
    ⟨isClosed_sampleMomentSet d, convex_sampleMomentSet d,
      convexSupport_sampleMoments_subset (by omega) μ hS⟩,
    ⟨ae_mem_interior_sampleMomentSet hdn μ hS,
      fun x _ _ hp₁ hp₂ h₁ h₂ ↦ unique_isMaxOn_natLogLik (by omega) x hp₁ hp₂ h₁ h₂,
      fun x _ _ hp₁ hp₂ h₁ h₂ ↦ unique_isMaxOn_truncNormLogLik (by omega) x hp₁ hp₂ h₁ h₂⟩⟩

/-! ### Non-Vacuity Witness ($d = 1, n = 2$) -/

/-- Concrete joint non-vacuity witness for Theorem `\label{thm_existence_mles}` and
Proposition `\label{prop_domain_means_upper}` at $d = 1, n = 2$:
$\boldsymbol{\mu} = \mathbf{0}$, $\boldsymbol{\Sigma} = \mathbf{I}_1$ is positive definite,
$1 < 2$, $(\mathbf{T}_1, \mathbf{T}_2)$ is sufficient and lies in
$\mathrm{Int}(\mathcal{C}_1)$ almost surely,
$(\mathbb{E}(\mathbf{X}), \mathbb{E}(\mathbf{X}\mathbf{X}')) \in \text{meanDomainUpperSet } 1$,
and there exists a concrete positive sample $\mathbf{x} \in (\mathbb{R}_+^1)^2$ with a unique
global MLE $(\widehat{\boldsymbol{\mu}}, \widehat{\boldsymbol{\Sigma}})$ on
$\mathbb{R}^1 \times \mathcal{S}_{++}^1$. -/
theorem exists_mleExistence_witness_d1 :
    ∃ (μ : EuclideanSpace ℝ (Fin 1)) (S : SymMat 1)
      (x : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (μ_hat : EuclideanSpace ℝ (Fin 1)) (S_hat : SymMat 1),
      1 < 2 ∧
      (S : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      ProbabilityTheory.IsCondExpSufficientStatistic
        (fun p : {p : EuclideanSpace ℝ (Fin 1) × SymMat 1 //
            (p.2 : Matrix (Fin 1) (Fin 1) ℝ).PosDef} ↦
          truncNormSampleMeasure 1 2 p.1.1 p.1.2)
        (fun y ↦ (sampleMean y, sampleSecondMoment y)) ∧
      (∀ᵐ y ∂(truncNormSampleMeasure 1 2 μ S),
        (sampleMean y, mkSymMat (sampleSecondMoment y) (sampleSecondMoment_isSymm y)) ∈
          interior (sampleMomentSet 1)) ∧
      (truncNormMean 1 μ S, truncNormSecondMoment 1 μ S) ∈ meanDomainUpperSet 1 ∧
      (S_hat : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      IsMaxOn (Function.uncurry (truncNormLogLik x))
        (Set.univ ×ˢ {M : SymMat 1 | (M : Matrix (Fin 1) (Fin 1) ℝ).PosDef})
        (μ_hat, S_hat) ∧
      (∀ p ∈ Set.univ ×ˢ {M : SymMat 1 | (M : Matrix (Fin 1) (Fin 1) ℝ).PosDef},
        IsMaxOn (Function.uncurry (truncNormLogLik x))
          (Set.univ ×ˢ {M : SymMat 1 | (M : Matrix (Fin 1) (Fin 1) ℝ).PosDef}) p →
        p = (μ_hat, S_hat)) := by
  let S : SymMat 1 := mkSymMat 1 Matrix.isSymm_one
  have hS : (S : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    dsimp only [S]; rw [coe_mkSymMat]; exact Matrix.PosDef.one
  obtain ⟨x, μ_hat, S_hat, hS_hat, _, hmax, _, _, _, _⟩ := exists_interior_mle_d1
  refine ⟨0, S, x, μ_hat, S_hat, by norm_num, hS,
    isCondExpSufficientStatistic_sampleMoments 1 2,
    ae_mem_interior_sampleMomentSet (by norm_num) 0 hS,
    (prop_domain_means_upper 0 hS).2,
    hS_hat, hmax, fun p hp hmax_p ↦
      unique_isMaxOn_truncNormLogLik (by norm_num) x hp ⟨mem_univ _, hS_hat⟩ hmax_p hmax⟩

end Papers.arxiv_2303_10287
