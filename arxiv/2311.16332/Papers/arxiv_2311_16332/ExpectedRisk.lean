module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dolgov, Dante Kalise, Luca Saluzzi,
   "Statistical Proper Orthogonal Decomposition for model reduction in feedback control",
   arXiv:2311.16332, https://arxiv.org/abs/2311.16332. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16332.CovariancePerturbation
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Expected Risk Error Analysis of Statistical POD (Sect. 4.4–4.5)

Formalizes Proposition 1 (`prop1`, eq. `eq:er`), disproof of the literal un-expected second
inequality in eq. `eq:er`, sharp repaired expected-tail bound, and joint non-vacuity verification
from Section 4 of Dolgov–Kalise–Saluzzi (`arXiv:2311.16332`) inside
`namespace Papers.arxiv_2311_16332`:

1. **Expected POD projection risk bound (`prop1`, first inequality of `eq:er`, L526–528)**:
   `proposition_1_first_ineq` and `proposition_1_first_ineq_canonical`.
2. **Errata #1 disproof, sharp repair, and joint non-vacuity (`eq:er`, L527–533)**:
   `errata_eq_er_second_ineq_disproof`, `proposition_1_repaired_second_ineq`,
   `proposition_1_repaired_chain`, and `proposition_1_joint_nonvacuity_witness`.

## Source correspondence

- `main_arxiv.tex`, Section 4 ("Expected risk of statistical POD", `sec:err`, L500):
  - Proposition `prop1`, first inequality of eq. `eq:er` (L516–586): `proposition_1_first_ineq`,
    `proposition_1_first_ineq_canonical`.
  - Proposition `prop1`, literal second inequality of eq. `eq:er` (L528):
    `errata_eq_er_second_ineq_disproof` (disproof) and `proposition_1_repaired_second_ineq` /
    `proposition_1_repaired_chain` (sharp repaired expected-tail bound).

## Formalization Notes

1. `eq:er` (`main_arxiv.tex:528`): the second inequality omits the expectation `𝔼[·]` around the
   empirical tail eigenvalue sum `∑_{j=ℓ+1}^d λ_j` of the random sample covariance `G`. On a
   realization where all samples align with one eigenvector (`G` rank 1), `∑_{j=ℓ+1}^d λ_j = 0`
   and the literal un-expected inequality fails (`errata_eq_er_second_ineq_disproof`). Restoring
   `𝔼[·]` yields the true bound `proposition_1_repaired_second_ineq`.
2. Proof of Proposition 1 (`main_arxiv.tex:568, 591`): cites Bauer–Fike (`BFtheorem`) to bound
   `|λ^*_j - λ_j| ≤ ‖G^* - G‖_2` term-by-term for descending sorted eigenvalues, whereas
   Bauer–Fike only matches each perturbed eigenvalue to some unperturbed eigenvalue without
   preserving sorted-index order; the step instead holds via Weyl's sorted Hermitian eigenvalue
   perturbation inequality (`weyl_abs_measurableEigenvalues_sub_le`).
-/

public section

namespace Papers.arxiv_2311_16332

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix

/-! ### Section 4.4: Proposition 1 First Inequality -/

section Proposition1First

/-- **Expected projection risk bound (general measurable leading eigenmatrix form)**
(first inequality of `eq:er`, L526–528, L536–586). -/
theorem proposition_1_first_ineq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N d l : ℕ} (hl : l ≤ d) (hN : 0 < N)
    (y : Ω → EuclideanSpace ℝ (Fin d)) (ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (U_l : Ω → Matrix (Fin d) (Fin l) ℝ) (C : ℝ)
    (hyU : IndepFun y U_l P) (hU_meas : AEMeasurable U_l P)
    (hU_orth : ∀ᵐ ω ∂P, (U_l ω)ᵀ * U_l ω = 1)
    (hU_eig : ∀ᵐ ω ∂P, sampleCovMatrix N d ySample ω * U_l ω = U_l ω * Matrix.diagonal
      (fun k : Fin l ↦ Matrix.measurableEigenvalues (sampleCovMatrix N d ySample ω)
        (Fin.castLE hl k)))
    (hsample_indep : Pairwise fun a b ↦ IndepFun (ySample a) (ySample b) P)
    (hsample_ident : ∀ i : Fin N, IdentDistrib (ySample i) y P P)
    (hy_memLp : ∀ j k : Fin d, MemLp (fun ω ↦ y ω j * y ω k) 2 P)
    (hvar : ∀ j k : Fin d, Real.sqrt (ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P) ≤ C) :
    ∫ ω, ‖WithLp.toLp 2 ((1 - projMatrix (U_l ω)) *ᵥ (y ω).ofLp)‖ ^ 2 ∂P ≤
      tailEigenvalueSum (Matrix.measurableEigenvalues (popCovMatrix P y)) l +
        2 * (d : ℝ) * l * C / Real.sqrt N := by
  have hy_meas : AEMeasurable y P := (hsample_ident ⟨0, hN⟩).aemeasurable_snd
  have hy_sq : ∀ j : Fin d, Integrable (fun ω ↦ y ω j ^ 2) P := fun j ↦ by
    simpa only [sq] using (hy_memLp j j).integrable one_le_two
  let Gstar := popCovMatrix P y
  let G := sampleCovMatrix N d ySample
  have hGstar_herm : Gstar.IsHermitian := popCovMatrix_isHermitian P y
  have hG_herm : ∀ ω, (G ω).IsHermitian := sampleCovMatrix_isHermitian N d ySample
  obtain ⟨hnorm_int, -⟩ := integrable_l2OpNorm_sampleCov_sub P y ySample hsample_ident hy_memLp
  have hG_aemeas : AEMeasurable G P :=
    aemeasurable_sampleCovMatrix fun i ↦ (hsample_ident i).aemeasurable_fst
  let errTr : Ω → ℝ := fun ω ↦ ((U_l ω)ᵀ * (Gstar - G ω) * U_l ω).trace
  let fullTr : Ω → ℝ := fun ω ↦ ((U_l ω)ᵀ * Gstar * U_l ω).trace
  let leadTr : Ω → ℝ := fun ω ↦ ((U_l ω)ᵀ * G ω * U_l ω).trace
  have herrTr_meas : AEStronglyMeasurable errTr P := by
    have hU_entry : ∀ j r, AEMeasurable (fun ω ↦ U_l ω j r) P := fun j r ↦
      (Matrix.measurable_iff.mp measurable_id j r).comp_aemeasurable hU_meas
    have hG_entry : ∀ j k, AEMeasurable (fun ω ↦ G ω j k) P := fun j k ↦
      (Matrix.measurable_iff.mp measurable_id j k).comp_aemeasurable hG_aemeas
    have herr_eq : errTr = fun ω ↦ ∑ r : Fin l, ∑ k : Fin d,
        (∑ j : Fin d, U_l ω j r * (Gstar j k - G ω j k)) * U_l ω k r := by
      ext ω
      simp only [errTr, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.sub_apply]
    rw [herr_eq]
    refine (Finset.aemeasurable_fun_sum Finset.univ fun r _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_).aestronglyMeasurable
    refine (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ?_).mul (hU_entry k r)
    exact (hU_entry j r).mul (aemeasurable_const.sub (hG_entry j k))
  have herrTr_int : Integrable errTr P := by
    refine (hnorm_int.const_mul (l : ℝ)).mono' herrTr_meas ?_
    filter_upwards [hU_orth] with ω hω
    simpa only [Real.norm_eq_abs] using abs_trace_ortho_mul_le hω (Gstar - G ω)
  have hfullTr_meas : AEStronglyMeasurable fullTr P := by
    have hcont : Continuous (fun U : Matrix (Fin d) (Fin l) ℝ ↦ (Uᵀ * Gstar * U).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      fun_prop
    exact (hcont.measurable.comp_aemeasurable hU_meas).aestronglyMeasurable
  have hfullTr_int : Integrable fullTr P := by
    refine (integrable_const ((l : ℝ) * (open scoped Matrix.Norms.L2Operator in ‖Gstar‖))).mono'
      hfullTr_meas ?_
    filter_upwards [hU_orth] with ω hω
    simpa only [Real.norm_eq_abs] using abs_trace_ortho_mul_le hω Gstar
  have hfull_split : fullTr = leadTr + errTr := by
    ext ω
    simp only [fullTr, leadTr, errTr, Pi.add_apply, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.trace_sub]
    ring
  have hleadTr_int : Integrable leadTr P := by
    have hsub : leadTr = fullTr - errTr := eq_sub_of_add_eq hfull_split.symm
    rw [hsub]
    exact hfullTr_int.sub herrTr_int
  have hlead_ae : leadTr =ᵐ[P] fun ω ↦
      ∑ j : Fin d, if j.1 < l then Matrix.measurableEigenvalues (G ω) j else 0 := by
    filter_upwards [hU_orth, hU_eig] with ω hω1 hω2
    exact trace_leading_eigenvectors_eq hl hω1 hω2
  have hlead_eig_int : Integrable
      (fun ω ↦ ∑ j : Fin d, if j.1 < l then Matrix.measurableEigenvalues (G ω) j else 0) P :=
    hleadTr_int.congr hlead_ae
  have hlead_diff_int : Integrable
      (fun ω ↦ ∑ j : Fin d, if j.1 < l then
        Matrix.measurableEigenvalues Gstar j - Matrix.measurableEigenvalues (G ω) j else 0) P := by
    have heq :
        (fun ω ↦ ∑ j : Fin d, if j.1 < l then
          Matrix.measurableEigenvalues Gstar j - Matrix.measurableEigenvalues (G ω) j else 0) =
        fun ω ↦ (∑ j : Fin d, if j.1 < l then Matrix.measurableEigenvalues Gstar j else 0) -
          (∑ j : Fin d, if j.1 < l then Matrix.measurableEigenvalues (G ω) j else 0) := by
      ext ω
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [heq]
    exact (integrable_const _).sub hlead_eig_int
  have hcard_lt : (Finset.univ.filter fun j : Fin d ↦ j.1 < l).card = l := by
    have hmap : Finset.univ.filter (fun j : Fin d ↦ j.1 < l) =
        (Finset.univ : Finset (Fin l)).image (Fin.castLE hl) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
    rw [hmap, Finset.card_image_of_injective _ (Fin.castLE_injective hl), Finset.card_fin]
  have hlead_bound :
      (∫ ω, ∑ j : Fin d, if j.1 < l then
        Matrix.measurableEigenvalues Gstar j - Matrix.measurableEigenvalues (G ω) j else 0 ∂P) ≤
        (l : ℝ) * ∫ ω, (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) ∂P := by
    rw [← integral_const_mul]
    refine integral_mono hlead_diff_int (hnorm_int.const_mul (l : ℝ)) fun ω ↦ ?_
    calc ∑ j : Fin d, (if j.1 < l then
          Matrix.measurableEigenvalues Gstar j - Matrix.measurableEigenvalues (G ω) j else 0)
        ≤ ∑ j : Fin d, (if j.1 < l then
            (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) else 0) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs
          · exact (le_abs_self _).trans
              (weyl_abs_measurableEigenvalues_sub_le hGstar_herm (hG_herm ω) j)
          · exact le_rfl
      _ = (l : ℝ) * (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) := by
          rw [← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul]
  have herr_bound : -(∫ ω, errTr ω ∂P) ≤
      (l : ℝ) * ∫ ω, (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) ∂P := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono_ae herrTr_int.neg (hnorm_int.const_mul (l : ℝ)) ?_
    filter_upwards [hU_orth] with ω hω
    exact (neg_le_abs _).trans (abs_trace_ortho_mul_le hω (Gstar - G ω))
  have hGstar_split :
      Gstar.trace = tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l +
        ∑ j : Fin d, if j.1 < l then Matrix.measurableEigenvalues Gstar j else 0 := by
    rw [trace_eq_sum_measurableEigenvalues hGstar_herm, tailEigenvalueSum_def, add_comm,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt : j.1 < l
    · have hnot : ¬ l ≤ j.1 := by omega
      simp [hlt, hnot]
    · have hle : l ≤ j.1 := by omega
      simp [hlt, hle]
  have hlead_diff_eq :
      (∑ j : Fin d, if j.1 < l then Matrix.measurableEigenvalues Gstar j else 0) -
          (∫ ω, leadTr ω ∂P) =
        ∫ ω, ∑ j : Fin d, if j.1 < l then
          Matrix.measurableEigenvalues Gstar j -
            Matrix.measurableEigenvalues (G ω) j else 0 ∂P := by
    rw [integral_congr_ae hlead_ae]
    have hconst : (∑ j : Fin d, if j.1 < l then Matrix.measurableEigenvalues Gstar j else 0) =
        ∫ _ω, ∑ j : Fin d, if j.1 < l then Matrix.measurableEigenvalues Gstar j else 0 ∂P := by
      simp
    rw [hconst, ← integral_sub (integrable_const _) hlead_eig_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hconc := expected_l2OpNorm_sampleCov_sub_le P hN y ySample C hsample_indep hsample_ident
    hy_memLp hvar
  rw [indep_expected_proj_err_eq P y U_l hyU hU_orth hU_meas hy_meas hy_sq]
  have hfull_eq : ∫ ω, fullTr ω ∂P = ∫ ω, leadTr ω ∂P + ∫ ω, errTr ω ∂P := by
    rw [hfull_split]
    exact integral_add hleadTr_int herrTr_int
  change Gstar.trace - ∫ ω, fullTr ω ∂P ≤ _
  rw [hfull_eq, hGstar_split]
  have halg :
      tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l +
          (∑ j : Fin d, if j.1 < l then Matrix.measurableEigenvalues Gstar j else 0) -
          (∫ ω, leadTr ω ∂P + ∫ ω, errTr ω ∂P) =
        tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l +
          ((∑ j : Fin d, if j.1 < l then Matrix.measurableEigenvalues Gstar j else 0) -
            ∫ ω, leadTr ω ∂P) + (-(∫ ω, errTr ω ∂P)) := by ring
  rw [halg, hlead_diff_eq]
  calc tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l +
        (∫ ω, ∑ j : Fin d, if j.1 < l then
          Matrix.measurableEigenvalues Gstar j - Matrix.measurableEigenvalues (G ω) j else 0 ∂P) +
        (-(∫ ω, errTr ω ∂P))
      ≤ tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l +
          (l : ℝ) * (∫ ω, (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) ∂P) +
          (l : ℝ) * (∫ ω, (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) ∂P) := by
        gcongr
    _ = tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l +
          (2 * (l : ℝ)) * (∫ ω, (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) ∂P) := by
        ring
    _ ≤ tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l +
          (2 * (l : ℝ)) * ((d : ℝ) * C / Real.sqrt N) := by
        gcongr
    _ = tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l +
          2 * (d : ℝ) * l * C / Real.sqrt N := by ring

/-- **Expected projection risk bound (canonical measurable eigenframe instantiation)**
(first inequality of `eq:er`, L526–528): specializes `proposition_1_first_ineq` to
`U_l(ω) = canonicalLeadingEigenvectors l hl (sampleCovMatrix N d ySample ω)`. -/
theorem proposition_1_first_ineq_canonical {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N d l : ℕ} (hl : l ≤ d) (hN : 0 < N)
    (y : Ω → EuclideanSpace ℝ (Fin d)) (ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (C : ℝ) (hy_indep : IndepFun y (fun ω i ↦ ySample i ω) P)
    (hsample_indep : Pairwise fun a b ↦ IndepFun (ySample a) (ySample b) P)
    (hsample_ident : ∀ i : Fin N, IdentDistrib (ySample i) y P P)
    (hy_memLp : ∀ j k : Fin d, MemLp (fun ω ↦ y ω j * y ω k) 2 P)
    (hvar : ∀ j k : Fin d, Real.sqrt (ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P) ≤ C) :
    ∫ ω, ‖WithLp.toLp 2
      ((1 - projMatrix (canonicalLeadingEigenvectors l hl (sampleCovMatrix N d ySample ω))) *ᵥ
        (y ω).ofLp)‖ ^ 2 ∂P ≤
      tailEigenvalueSum (Matrix.measurableEigenvalues (popCovMatrix P y)) l +
        2 * (d : ℝ) * l * C / Real.sqrt N := by
  let U_l : Ω → Matrix (Fin d) (Fin l) ℝ :=
    fun ω ↦ canonicalLeadingEigenvectors l hl (sampleCovMatrix N d ySample ω)
  let Φ : (Fin N → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin l) ℝ := fun s ↦
    canonicalLeadingEigenvectors l hl
      ((N : ℝ)⁻¹ • ∑ i : Fin N, Matrix.vecMulVec (s i).ofLp (s i).ofLp)
  have hΦ_meas : Measurable Φ := by
    refine (measurable_canonicalLeadingEigenvectors hl).comp ?_
    rw [Matrix.measurable_iff]
    intro j k
    have heq : (fun s : Fin N → EuclideanSpace ℝ (Fin d) ↦
        ((N : ℝ)⁻¹ • ∑ i : Fin N, Matrix.vecMulVec (s i).ofLp (s i).ofLp) j k) =
        fun s ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (s i j) * (s i k) := by
      ext s
      simp [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [heq]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
      (measurable_pi_apply i)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.comp (measurable_pi_apply i))
  have hU_eq : U_l = fun ω ↦ Φ (fun i ↦ ySample i ω) := by
    ext ω j k
    simp [U_l, Φ, sampleCovMatrix_def]
  have hyU : IndepFun y U_l P := by
    rw [hU_eq]
    exact hy_indep.comp measurable_id hΦ_meas
  have hsample_aemeas : AEMeasurable (fun ω i ↦ ySample i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hsample_ident i).aemeasurable_fst
  have hU_meas : AEMeasurable U_l P := by
    rw [hU_eq]
    exact hΦ_meas.comp_aemeasurable hsample_aemeas
  have hU_orth : ∀ᵐ ω ∂P, (U_l ω)ᵀ * U_l ω = 1 := Filter.Eventually.of_forall fun ω ↦
    canonicalLeadingEigenvectors_transpose_mul_self hl (sampleCovMatrix_isHermitian N d ySample ω)
  have hU_eig : ∀ᵐ ω ∂P, sampleCovMatrix N d ySample ω * U_l ω = U_l ω * Matrix.diagonal
      (fun k : Fin l ↦ Matrix.measurableEigenvalues (sampleCovMatrix N d ySample ω)
        (Fin.castLE hl k)) := Filter.Eventually.of_forall fun ω ↦
    mul_canonicalLeadingEigenvectors hl (sampleCovMatrix_isHermitian N d ySample ω)
  exact proposition_1_first_ineq P hl hN y ySample U_l C hyU hU_meas hU_orth hU_eig
    hsample_indep hsample_ident hy_memLp hvar

end Proposition1First

/-! ### Section 4.5: Errata #1 Disproof, Sharp Repair, and Joint Non-Vacuity -/

section ErrataAndRepair

private lemma identDistrib_pi_coord {K : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i j : Fin K) :
    IdentDistrib (fun ω : Fin K → α ↦ ω i) (fun ω : Fin K → α ↦ ω j)
      (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) :=
  { aemeasurable_fst := (measurable_pi_apply i).aemeasurable
    aemeasurable_snd := (measurable_pi_apply j).aemeasurable
    map_eq := by
      rw [(measurePreserving_eval (fun _ ↦ μ) i).map_eq,
        (measurePreserving_eval (fun _ ↦ μ) j).map_eq] }

private lemma indepFun_pi_last_castSucc {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    IndepFun (fun ω : Fin (N + 1) → α ↦ ω (Fin.last N))
      (fun (ω : Fin (N + 1) → α) (i : Fin N) ↦ ω i.castSucc) (Measure.pi fun _ ↦ μ) := by
  have hindep_all : iIndepFun (fun (k : Fin (N + 1)) (ω : Fin (N + 1) → α) ↦ ω k)
      (Measure.pi fun _ ↦ μ) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  let S : Finset (Fin (N + 1)) := {Fin.last N}
  let T : Finset (Fin (N + 1)) := Finset.univ.image Fin.castSucc
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro k hkS hkT
    rw [Finset.mem_singleton] at hkS
    rw [Finset.mem_image] at hkT
    obtain ⟨i, _, hi⟩ := hkT
    exact Fin.castSucc_ne_last i (hi.trans hkS)
  have hindep_ST := iIndepFun.indepFun_finset S T hST hindep_all (fun k ↦ measurable_pi_apply k)
  let fS : (S → α) → α := fun g ↦ g ⟨Fin.last N, Finset.mem_singleton_self _⟩
  let fT : (T → α) → (Fin N → α) :=
    fun g i ↦ g ⟨i.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hfS : Measurable fS := measurable_pi_apply _
  have hfT : Measurable fT := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact hindep_ST.comp hfS hfT

private lemma measurableEigenvalues_diagonal_half_one :
    Matrix.measurableEigenvalues
      (Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 / 2 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2]
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal _
  have htr : Matrix.measurableEigenvalues D 0 + Matrix.measurableEigenvalues D 1 = 1 := by
    have ht := trace_eq_sum_measurableEigenvalues hD
    rw [Fin.sum_univ_two] at ht
    have hd : D.trace = 1 := by
      simp [D, Matrix.trace, Fin.sum_univ_two]
      norm_num
    linarith
  have hle0 : Matrix.measurableEigenvalues D 0 ≤ 1 / 2 := by
    have habs := Matrix.abs_measurableEigenvalues_le_l2OpNorm D 0
    have hnorm : (open scoped Matrix.Norms.L2Operator in ‖D‖) = 1 / 2 := by
      open scoped Matrix.Norms.L2Operator in
      rw [Matrix.l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> norm_num
      · simpa using norm_le_pi_norm ![(1 / 2 : ℝ), 1 / 2] 0
    rw [hnorm] at habs
    exact (le_abs_self _).trans habs
  have hanti : Matrix.measurableEigenvalues D 1 ≤ Matrix.measurableEigenvalues D 0 :=
    Matrix.measurableEigenvalues_antitone D (by decide)
  linarith

private lemma integral_bernoulli_half {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b : α) (f : α → ℝ) :
    ∫ z, f z ∂ProbabilityTheory.bernoulliMeasure a b ⟨1 / 2, by norm_num⟩ =
      (1 / 2 : ℝ) * (f a + f b) := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  norm_num [smul_eq_mul]
  ring

private lemma variance_bernoulli_half_le {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (a b : α) (f : α → ℝ) (M C : ℝ) (hfM : ∀ x, |f x| ≤ M)
    (hbound : (1 / 2 : ℝ) * (f a ^ 2 + f b ^ 2) - ((1 / 2 : ℝ) * (f a + f b)) ^ 2 ≤ C ^ 2)
    (hC : 0 ≤ C) :
    Real.sqrt (ProbabilityTheory.variance f
      (ProbabilityTheory.bernoulliMeasure a b ⟨1 / 2, by norm_num⟩)) ≤ C := by
  set μ := ProbabilityTheory.bernoulliMeasure a b ⟨1 / 2, by norm_num⟩
  have hm : AEStronglyMeasurable f μ :=
    (Measurable.of_discrete (α := α) (β := ℝ) (f := f)).aestronglyMeasurable
  have hmem : MemLp f 2 μ :=
    MemLp.of_bound hm M (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hfM x)
  rw [variance_eq_sub hmem]
  have h1 : ∫ x, (f ^ 2) x ∂μ = (1 / 2 : ℝ) * (f a ^ 2 + f b ^ 2) :=
    integral_bernoulli_half a b (fun x ↦ f x ^ 2)
  have h2 : ∫ x, f x ∂μ = (1 / 2 : ℝ) * (f a + f b) := integral_bernoulli_half a b f
  rw [h1, h2]
  exact Real.sqrt_le_iff.mpr ⟨hC, hbound⟩

private lemma popCovMatrix_pi_eval_last {K : ℕ} {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (φ : α → EuclideanSpace ℝ (Fin 2)) (idx : Fin K) (j k : Fin 2) :
    popCovMatrix (Measure.pi fun _ : Fin K ↦ μ) (fun ω ↦ φ (ω idx)) j k =
      ∫ b, φ b j * φ b k ∂μ := by
  rw [popCovMatrix_apply]
  have hmp : MeasurePreserving (fun ω : Fin K → α ↦ ω idx) (Measure.pi fun _ ↦ μ) μ :=
    measurePreserving_eval (fun _ ↦ μ) idx
  have hmeas : Measurable (fun b : α ↦ φ b j * φ b k) := Measurable.of_discrete
  calc ∫ ω : Fin K → α, φ (ω idx) j * φ (ω idx) k ∂(Measure.pi fun _ ↦ μ)
      = ∫ b : α, φ b j * φ b k ∂Measure.map (fun ω ↦ ω idx) (Measure.pi fun _ ↦ μ) :=
        (integral_map hmp.aemeasurable hmeas.aestronglyMeasurable).symm
    _ = ∫ b : α, φ b j * φ b k ∂μ := by rw [hmp.map_eq]

private lemma memLp_pi_eval_prod {K : ℕ} {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (φ : α → EuclideanSpace ℝ (Fin 2)) (idx : Fin K) (M : ℝ)
    (hM : ∀ b j, |φ b j| ≤ M) (j k : Fin 2) :
    MemLp (fun ω : Fin K → α ↦ φ (ω idx) j * φ (ω idx) k) 2 (Measure.pi fun _ ↦ μ) := by
  have hm_base : Measurable (fun b : α ↦ φ b j * φ b k) :=
    Measurable.of_discrete (α := α) (β := ℝ)
  have hm : AEStronglyMeasurable (fun ω : Fin K → α ↦ φ (ω idx) j * φ (ω idx) k)
      (Measure.pi fun _ ↦ μ) :=
    (hm_base.comp (measurable_pi_apply idx)).aestronglyMeasurable
  refine MemLp.of_bound hm (M * M) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hM (ω idx) j) (hM (ω idx) k) (abs_nonneg _)
    (le_trans (abs_nonneg _) (hM (ω idx) j))

private lemma variance_pi_eval_prod {K : ℕ} {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (φ : α → EuclideanSpace ℝ (Fin 2)) (idx : Fin K) (j k : Fin 2) :
    ProbabilityTheory.variance (fun ω : Fin K → α ↦ φ (ω idx) j * φ (ω idx) k)
        (Measure.pi fun _ ↦ μ) =
      ProbabilityTheory.variance (fun b : α ↦ φ b j * φ b k) μ := by
  have hm : AEMeasurable (fun b : α ↦ φ b j * φ b k) μ :=
    (Measurable.of_discrete (α := α) (β := ℝ) (f := fun b ↦ φ b j * φ b k)).aemeasurable
  exact (measurePreserving_eval (fun _ ↦ μ) idx).variance_fun_comp hm

/-- **Errata #1 (Disproof of literal second inequality of `eq:er`, `main_arxiv.tex:528`)**:
on `Ω = Fin 101 → Bool` with i.i.d. fair Bernoulli(1/2) coordinates (`d = 2, l = 1, N = 100`,
`C = 1 / 2`), all hypotheses of Proposition 1 hold, while at the positive-probability realization
`ω₀ = fun _ ↦ true` (`P {ω₀} = (1 / 2) ^ 101 > 0`), `G(ω₀) = diag(1, 0)` has `λ_2(G(ω₀)) = 0` and
the literal un-expected second inequality fails (`0.7 ≤ 0.3` is false). -/
theorem errata_eq_er_second_ineq_disproof :
    let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let P : Measure (Fin 101 → Bool) := Measure.pi (fun _ ↦ μ)
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let y : (Fin 101 → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ if ω (Fin.last 100) then e₀ else e₁
    let ySample : Fin 100 → (Fin 101 → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun i ω ↦ if ω i.castSucc then e₀ else e₁
    let C : ℝ := 1 / 2
    let ω₀ : Fin 101 → Bool := fun _ ↦ true
    0 < 100 ∧ 1 ≤ 2 ∧
      IndepFun y (fun ω i ↦ ySample i ω) P ∧
      (Pairwise fun a b ↦ IndepFun (ySample a) (ySample b) P) ∧
      (∀ i : Fin 100, IdentDistrib (ySample i) y P P) ∧
      (∀ j k : Fin 2, MemLp (fun ω ↦ y ω j * y ω k) 2 P) ∧
      (∀ j k : Fin 2, Real.sqrt (ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P) ≤ C) ∧
      0 < P {ω₀} ∧ P {ω₀} = (2 : ℝ≥0∞)⁻¹ ^ 101 ∧
      sampleCovMatrix 100 2 ySample ω₀ = Matrix.diagonal ![(1 : ℝ), 0] ∧
      tailEigenvalueSum (Matrix.measurableEigenvalues (sampleCovMatrix 100 2 ySample ω₀)) 1 = 0 ∧
      ¬ (tailEigenvalueSum (Matrix.measurableEigenvalues (popCovMatrix P y)) 1 +
          2 * 2 * 1 * C / Real.sqrt 100 ≤
        tailEigenvalueSum (Matrix.measurableEigenvalues (sampleCovMatrix 100 2 ySample ω₀)) 1 +
          (2 + 1) * 2 * C / Real.sqrt 100) := by
  intro μ P e₀ e₁ y ySample C ω₀
  let φ : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then e₀ else e₁
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have hy_eq : y = fun ω ↦ φ (ω (Fin.last 100)) := rfl
  have hys_eq : ySample = fun i ω ↦ φ (ω i.castSucc) := rfl
  have hy_indep : IndepFun y (fun ω i ↦ ySample i ω) P := by
    have hmap : Measurable (fun g : Fin 100 → Bool ↦ fun i : Fin 100 ↦ φ (g i)) :=
      Measurable.of_eval fun i ↦ hφ_meas.comp (measurable_pi_apply i)
    rw [hy_eq, hys_eq]
    exact (indepFun_pi_last_castSucc μ).comp hφ_meas hmap
  have hsample_indep : Pairwise fun a b ↦ IndepFun (ySample a) (ySample b) P := by
    have hindep_all : iIndepFun (fun (k : Fin 101) (ω : Fin 101 → Bool) ↦ ω k) P :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    intro a b hab
    rw [hys_eq]
    exact (hindep_all.indepFun ((Fin.castSucc_injective (n := 100)).ne hab)).comp
      hφ_meas hφ_meas
  have hsample_ident : ∀ i : Fin 100, IdentDistrib (ySample i) y P P := fun i ↦ by
    rw [hy_eq, hys_eq]
    exact (identDistrib_pi_coord μ i.castSucc (Fin.last 100)).comp hφ_meas
  have hφ_bound : ∀ b j, |φ b j| ≤ (1 : ℝ) := fun b j ↦ by
    cases b <;> fin_cases j <;> simp [φ, e₀, e₁]
  have hy_memLp : ∀ j k : Fin 2, MemLp (fun ω ↦ y ω j * y ω k) 2 P := fun j k ↦
    memLp_pi_eval_prod μ φ (Fin.last 100) 1 hφ_bound j k
  have hpop_eq : popCovMatrix P y = Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2] := by
    ext j k
    change popCovMatrix P (fun ω ↦ φ (ω (Fin.last 100))) j k = _
    rw [popCovMatrix_pi_eval_last μ φ (Fin.last 100) j k, integral_bernoulli_half]
    fin_cases j <;> fin_cases k <;> simp [φ, e₀, e₁]
  have hvar : ∀ j k : Fin 2,
      Real.sqrt (ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P) ≤ C := by
    intro j k
    change Real.sqrt (ProbabilityTheory.variance (fun ω ↦ φ (ω (Fin.last 100)) j *
      φ (ω (Fin.last 100)) k) P) ≤ C
    rw [variance_pi_eval_prod μ φ (Fin.last 100) j k]
    refine variance_bernoulli_half_le true false (fun b ↦ φ b j * φ b k) 1 C
      (fun b ↦ by
        rw [abs_mul]
        simpa using mul_le_mul (hφ_bound b j) (hφ_bound b k) (abs_nonneg _) zero_le_one)
      ?_ (by norm_num [C])
    fin_cases j <;> fin_cases k <;> simp [φ, e₀, e₁, C] <;> norm_num
  have hP_pos : P {ω₀} = (2 : ℝ≥0∞)⁻¹ ^ 101 := by
    rw [Measure.pi_singleton]
    have hμ_true : μ {true} = (2 : ℝ≥0∞)⁻¹ := by
      dsimp only [μ]
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
        (Set.mem_singleton true) Bool.false_ne_true]
      have hhalf : unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = (2 : NNReal)⁻¹ := by
        rw [NNReal.eq_iff, unitInterval.coe_toNNReal]
        norm_num
      rw [hhalf]
      simp
    simp [ω₀, hμ_true]
  have hP_gt : 0 < P {ω₀} := by
    rw [hP_pos]
    exact ENNReal.pow_pos (by norm_num) 101
  have hG0 : sampleCovMatrix 100 2 ySample ω₀ = Matrix.diagonal ![(1 : ℝ), 0] := by
    ext j k
    rw [sampleCovMatrix_apply]
    have hy0 : ∀ i : Fin 100, ySample i ω₀ = e₀ := fun i ↦ by simp [ySample, ω₀]
    simp_rw [hy0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    fin_cases j <;> fin_cases k <;> simp [e₀]
  have htail0 :
      tailEigenvalueSum (Matrix.measurableEigenvalues (sampleCovMatrix 100 2 ySample ω₀)) 1 =
        0 := by
    rw [hG0, tailEigenvalueSum_def, Fin.sum_univ_two]
    have hpsd : (Matrix.diagonal ![(1 : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro j; fin_cases j <;> norm_num
    have hrank : (Matrix.diagonal ![(1 : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 := by
      rw [Matrix.rank_diagonal]
      have hcard : Fintype.card {i : Fin 2 // (![(1 : ℝ), 0] i) ≠ 0} = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨0, by simp⟩, fun ⟨i, hi⟩ ↦ ?_⟩
        fin_cases i
        · rfl
        · simp at hi
      omega
    have heig1 : Matrix.measurableEigenvalues
        (Matrix.diagonal ![(1 : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 = 0 := by
      rw [Matrix.measurableEigenvalues_eq hpsd.isHermitian 1]
      exact hpsd.eigenvalues₀_eq_zero_of_rank_le hrank 1 le_rfl
    simp [heig1]
  have htail_star :
      tailEigenvalueSum (Matrix.measurableEigenvalues (popCovMatrix P y)) 1 = 1 / 2 := by
    rw [hpop_eq, tailEigenvalueSum_def, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, le_refl]
    norm_num [measurableEigenvalues_diagonal_half_one]
  refine ⟨by norm_num, by norm_num, hy_indep, hsample_indep, hsample_ident, hy_memLp, hvar,
    hP_gt, hP_pos, hG0, htail0, ?_⟩
  rw [htail_star, htail0]
  have hsqrt100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt100]
  norm_num [C]

/-- **Sharp repair of Errata #1 (`eq:er` second inequality, `main_arxiv.tex:528, 587–592`)**:
restoring the expectation `𝔼[·]` around the empirical tail eigenvalue sum `∑_{j=ℓ+1}^d λ_j`
gives `∑_{j=ℓ+1}^d λ^*_j + 2 d ℓ C / √N ≤ 𝔼[∑_{j=ℓ+1}^d λ_j] + (d + ℓ) d C / √N`. -/
theorem proposition_1_repaired_second_ineq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N d l : ℕ} (hl : l ≤ d) (hN : 0 < N)
    (y : Ω → EuclideanSpace ℝ (Fin d)) (ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (C : ℝ) (hindep : Pairwise fun a b ↦ IndepFun (ySample a) (ySample b) P)
    (hident : ∀ i : Fin N, IdentDistrib (ySample i) y P P)
    (hy_memLp : ∀ j k : Fin d, MemLp (fun ω ↦ y ω j * y ω k) 2 P)
    (hvar : ∀ j k : Fin d, Real.sqrt (ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P) ≤ C) :
    tailEigenvalueSum (Matrix.measurableEigenvalues (popCovMatrix P y)) l +
        2 * (d : ℝ) * l * C / Real.sqrt N ≤
      (∫ ω, tailEigenvalueSum
        (Matrix.measurableEigenvalues (sampleCovMatrix N d ySample ω)) l ∂P) +
        ((d : ℝ) + l) * d * C / Real.sqrt N := by
  let Gstar := popCovMatrix P y
  let G := sampleCovMatrix N d ySample
  have hGstar_herm : Gstar.IsHermitian := popCovMatrix_isHermitian P y
  have hG_herm : ∀ ω, (G ω).IsHermitian := sampleCovMatrix_isHermitian N d ySample
  obtain ⟨hnorm_int, -⟩ := integrable_l2OpNorm_sampleCov_sub P y ySample hident hy_memLp
  have hG_aemeas : AEMeasurable G P :=
    aemeasurable_sampleCovMatrix fun i ↦ (hident i).aemeasurable_fst
  have htail_meas : AEStronglyMeasurable
      (fun ω ↦ tailEigenvalueSum (Matrix.measurableEigenvalues (G ω)) l) P := by
    have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        tailEigenvalueSum (Matrix.measurableEigenvalues M) l) := by
      simp only [tailEigenvalueSum_def]
      refine continuous_finsetSum _ fun j _ ↦ ?_
      split_ifs
      · exact Matrix.continuous_measurableEigenvalues j
      · exact continuous_const
    exact (hcont.measurable.comp_aemeasurable hG_aemeas).aestronglyMeasurable
  have htail_int : Integrable
      (fun ω ↦ tailEigenvalueSum (Matrix.measurableEigenvalues (G ω)) l) P := by
    let c₀ : ℝ := |tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l|
    refine ((integrable_const c₀).add (hnorm_int.const_mul (d : ℝ))).mono' htail_meas
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hdiff : |tailEigenvalueSum (Matrix.measurableEigenvalues (G ω)) l -
        tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l| ≤
        (d : ℝ) * (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) := by
      simp only [tailEigenvalueSum_def, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin d, |((if l ≤ j.1 then Matrix.measurableEigenvalues (G ω) j else 0) -
              (if l ≤ j.1 then Matrix.measurableEigenvalues Gstar j else 0))|
          ≤ ∑ _j : Fin d, (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs
            · rw [abs_sub_comm]
              exact weyl_abs_measurableEigenvalues_sub_le hGstar_herm (hG_herm ω) j
            · open scoped Matrix.Norms.L2Operator in simp
        _ = (d : ℝ) * (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) := by simp
    rw [Real.norm_eq_abs]
    have htri : |tailEigenvalueSum (Matrix.measurableEigenvalues (G ω)) l| ≤
        c₀ + |tailEigenvalueSum (Matrix.measurableEigenvalues (G ω)) l -
          tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l| := by
      have := abs_add_le (tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l)
        (tailEigenvalueSum (Matrix.measurableEigenvalues (G ω)) l -
          tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l)
      simpa [c₀, add_sub_cancel] using this
    exact htri.trans (by change _ ≤ c₀ + _; gcongr)
  have hcard_ge : (Finset.univ.filter fun j : Fin d ↦ l ≤ j.1).card = d - l := by
    have hcompl : (Finset.univ.filter fun j : Fin d ↦ j.1 < l).card +
        (Finset.univ.filter fun j : Fin d ↦ l ≤ j.1).card = d := by
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin d ↦ j.1 < l)
          (Finset.univ.filter fun j : Fin d ↦ l ≤ j.1) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hunion : (Finset.univ.filter fun j : Fin d ↦ j.1 < l) ∪
          (Finset.univ.filter fun j : Fin d ↦ l ≤ j.1) = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (Nat.lt_or_ge j.1 l)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    have hlt : (Finset.univ.filter fun j : Fin d ↦ j.1 < l).card = l := by
      have hmap : Finset.univ.filter (fun j : Fin d ↦ j.1 < l) =
          (Finset.univ : Finset (Fin l)).image (Fin.castLE hl) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
      rw [hmap, Finset.card_image_of_injective _ (Fin.castLE_injective hl), Finset.card_fin]
    omega
  have hpt : ∀ ω : Ω,
      tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l ≤
        tailEigenvalueSum (Matrix.measurableEigenvalues (G ω)) l +
          ((d - l : ℕ) : ℝ) * (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) := by
    intro ω
    have hdiff : tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l -
        tailEigenvalueSum (Matrix.measurableEigenvalues (G ω)) l ≤
        ((d - l : ℕ) : ℝ) * (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) := by
      simp only [tailEigenvalueSum_def, ← Finset.sum_sub_distrib]
      calc ∑ j : Fin d, ((if l ≤ j.1 then Matrix.measurableEigenvalues Gstar j else 0) -
              (if l ≤ j.1 then Matrix.measurableEigenvalues (G ω) j else 0))
          ≤ ∑ j : Fin d, (if l ≤ j.1 then
              (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) else 0) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs
            · exact (le_abs_self _).trans
                (weyl_abs_measurableEigenvalues_sub_le hGstar_herm (hG_herm ω) j)
            · norm_num
        _ = ((d - l : ℕ) : ℝ) * (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) := by
            rw [← Finset.sum_filter, Finset.sum_const, hcard_ge, nsmul_eq_mul]
    linarith
  have hint_tail :
      tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l ≤
        (∫ ω, tailEigenvalueSum (Matrix.measurableEigenvalues (G ω)) l ∂P) +
          ((d - l : ℕ) : ℝ) *
            ∫ ω, (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) ∂P := by
    have hc : tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l =
        ∫ _ω, tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l ∂P := by simp
    rw [hc, ← integral_const_mul, ← integral_add htail_int (hnorm_int.const_mul _)]
    exact integral_mono (integrable_const _) (htail_int.add (hnorm_int.const_mul _)) hpt
  have hconc := expected_l2OpNorm_sampleCov_sub_le P hN y ySample C hindep hident hy_memLp hvar
  have hcast : ((d - l : ℕ) : ℝ) = (d : ℝ) - l := Nat.cast_sub hl
  have hle_dl :
      ((d - l : ℕ) : ℝ) * (∫ ω, (open scoped Matrix.Norms.L2Operator in ‖Gstar - G ω‖) ∂P) ≤
        ((d - l : ℕ) : ℝ) * ((d : ℝ) * C / Real.sqrt N) :=
    mul_le_mul_of_nonneg_left hconc (Nat.cast_nonneg _)
  calc tailEigenvalueSum (Matrix.measurableEigenvalues Gstar) l +
        2 * (d : ℝ) * l * C / Real.sqrt N
      ≤ (∫ ω, tailEigenvalueSum (Matrix.measurableEigenvalues (G ω)) l ∂P) +
          ((d - l : ℕ) : ℝ) * ((d : ℝ) * C / Real.sqrt N) +
          2 * (d : ℝ) * l * C / Real.sqrt N := by linarith [hint_tail, hle_dl]
    _ = (∫ ω, tailEigenvalueSum (Matrix.measurableEigenvalues (G ω)) l ∂P) +
          ((d : ℝ) + l) * d * C / Real.sqrt N := by
        rw [hcast]; ring

/-- **Full repaired expected-risk inequality chain of Proposition 1 (`eq:er`, L526–528)**:
combines `proposition_1_first_ineq_canonical` and `proposition_1_repaired_second_ineq`. -/
theorem proposition_1_repaired_chain {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N d l : ℕ} (hl : l ≤ d) (hN : 0 < N)
    (y : Ω → EuclideanSpace ℝ (Fin d)) (ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (C : ℝ) (hy_indep : IndepFun y (fun ω i ↦ ySample i ω) P)
    (hsample_indep : Pairwise fun a b ↦ IndepFun (ySample a) (ySample b) P)
    (hsample_ident : ∀ i : Fin N, IdentDistrib (ySample i) y P P)
    (hy_memLp : ∀ j k : Fin d, MemLp (fun ω ↦ y ω j * y ω k) 2 P)
    (hvar : ∀ j k : Fin d, Real.sqrt (ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P) ≤ C) :
    ∫ ω, ‖WithLp.toLp 2
      ((1 - projMatrix (canonicalLeadingEigenvectors l hl (sampleCovMatrix N d ySample ω))) *ᵥ
        (y ω).ofLp)‖ ^ 2 ∂P ≤
      tailEigenvalueSum (Matrix.measurableEigenvalues (popCovMatrix P y)) l +
        2 * (d : ℝ) * l * C / Real.sqrt N ∧
    tailEigenvalueSum (Matrix.measurableEigenvalues (popCovMatrix P y)) l +
        2 * (d : ℝ) * l * C / Real.sqrt N ≤
      (∫ ω, tailEigenvalueSum
        (Matrix.measurableEigenvalues (sampleCovMatrix N d ySample ω)) l ∂P) +
        ((d : ℝ) + l) * d * C / Real.sqrt N :=
  ⟨proposition_1_first_ineq_canonical P hl hN y ySample C hy_indep hsample_indep hsample_ident
      hy_memLp hvar,
    proposition_1_repaired_second_ineq P hl hN y ySample C hsample_indep hsample_ident
      hy_memLp hvar⟩

/-- **Joint non-vacuity witness for Proposition 1 (`d = 2, l = 1`) with non-diagonal positive
definite covariance**: for every `N > 0`, on `Ω = Fin (N + 1) → Fin 2` with fair Bernoulli(1/2)
coordinates and `y` taking non-orthogonal values `(1, 1)` and `(2, 0)`, `popCovMatrix P y` is
strictly positive definite and non-diagonal (`G^*_{0,1} = 1/2 ≠ 0`), `C = 3/2 > 0`, all
hypotheses of `proposition_1_first_ineq_canonical` and `proposition_1_repaired_second_ineq` hold
jointly, and both repaired expected-risk inequalities hold. -/
theorem proposition_1_joint_nonvacuity_witness (N : ℕ) (hN : 0 < N) :
    let μ : Measure (Fin 2) := ProbabilityTheory.bernoulliMeasure 0 1 ⟨1 / 2, by norm_num⟩
    let P : Measure (Fin (N + 1) → Fin 2) := Measure.pi (fun _ ↦ μ)
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let y : (Fin (N + 1) → Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ if ω (Fin.last N) = 0 then v₀ else v₁
    let ySample : Fin N → (Fin (N + 1) → Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i ω ↦ if ω i.castSucc = 0 then v₀ else v₁
    let C : ℝ := 3 / 2
    1 < 2 ∧ 0 < C ∧ (popCovMatrix P y).PosDef ∧ popCovMatrix P y 0 1 ≠ 0 ∧
      IndepFun y (fun ω i ↦ ySample i ω) P ∧
      (Pairwise fun a b ↦ IndepFun (ySample a) (ySample b) P) ∧
      (∀ i : Fin N, IdentDistrib (ySample i) y P P) ∧
      (∀ j k : Fin 2, MemLp (fun ω ↦ y ω j * y ω k) 2 P) ∧
      (∀ j k : Fin 2, Real.sqrt (ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P) ≤ C) ∧
      ∫ ω, ‖WithLp.toLp 2
        ((1 - projMatrix (canonicalLeadingEigenvectors 1 (by decide)
          (sampleCovMatrix N 2 ySample ω))) *ᵥ (y ω).ofLp)‖ ^ 2 ∂P ≤
        tailEigenvalueSum (Matrix.measurableEigenvalues (popCovMatrix P y)) 1 +
          2 * 2 * 1 * C / Real.sqrt N ∧
      tailEigenvalueSum (Matrix.measurableEigenvalues (popCovMatrix P y)) 1 +
          2 * 2 * 1 * C / Real.sqrt N ≤
        (∫ ω, tailEigenvalueSum
          (Matrix.measurableEigenvalues (sampleCovMatrix N 2 ySample ω)) 1 ∂P) +
          (2 + 1) * 2 * C / Real.sqrt N := by
  intro μ P v₀ v₁ y ySample C
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b = 0 then v₀ else v₁
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have hy_eq : y = fun ω ↦ φ (ω (Fin.last N)) := rfl
  have hys_eq : ySample = fun i ω ↦ φ (ω i.castSucc) := rfl
  have hy_indep : IndepFun y (fun ω i ↦ ySample i ω) P := by
    have hmap : Measurable (fun g : Fin N → Fin 2 ↦ fun i : Fin N ↦ φ (g i)) :=
      Measurable.of_eval fun i ↦ hφ_meas.comp (measurable_pi_apply i)
    rw [hy_eq, hys_eq]
    exact (indepFun_pi_last_castSucc μ).comp hφ_meas hmap
  have hsample_indep : Pairwise fun a b ↦ IndepFun (ySample a) (ySample b) P := by
    have hindep_all : iIndepFun (fun (k : Fin (N + 1)) (ω : Fin (N + 1) → Fin 2) ↦ ω k) P :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    intro a b hab
    rw [hys_eq]
    exact (hindep_all.indepFun ((Fin.castSucc_injective (n := N)).ne hab)).comp hφ_meas hφ_meas
  have hsample_ident : ∀ i : Fin N, IdentDistrib (ySample i) y P P := fun i ↦ by
    rw [hy_eq, hys_eq]
    exact (identDistrib_pi_coord μ i.castSucc (Fin.last N)).comp hφ_meas
  have hφ_bound : ∀ b j, |φ b j| ≤ (2 : ℝ) := fun b j ↦ by
    fin_cases b <;> fin_cases j <;> simp [φ, v₀, v₁]
  have hy_memLp : ∀ j k : Fin 2, MemLp (fun ω ↦ y ω j * y ω k) 2 P := fun j k ↦
    memLp_pi_eval_prod μ φ (Fin.last N) 2 hφ_bound j k
  have hpop_eq : popCovMatrix P y = Matrix.of ![![(5 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] := by
    ext j k
    change popCovMatrix P (fun ω ↦ φ (ω (Fin.last N))) j k = _
    rw [popCovMatrix_pi_eval_last μ φ (Fin.last N) j k, integral_bernoulli_half]
    fin_cases j <;> fin_cases k <;> simp [φ, v₀, v₁]; norm_num
  have hpop_psd : (popCovMatrix P y).PosSemidef :=
    popCovMatrix_posSemidef P y fun j k ↦ (hy_memLp j k).integrable one_le_two
  have hpop_posdef : (popCovMatrix P y).PosDef := by
    rw [hpop_psd.posDef_iff_det_ne_zero, hpop_eq, Matrix.det_fin_two]
    norm_num
  have hpop_nondiag : popCovMatrix P y 0 1 ≠ 0 := by
    rw [hpop_eq]
    norm_num
  have hvar : ∀ j k : Fin 2,
      Real.sqrt (ProbabilityTheory.variance (fun ω ↦ y ω j * y ω k) P) ≤ C := by
    intro j k
    change Real.sqrt (ProbabilityTheory.variance (fun ω ↦ φ (ω (Fin.last N)) j *
      φ (ω (Fin.last N)) k) P) ≤ C
    rw [variance_pi_eval_prod μ φ (Fin.last N) j k]
    refine variance_bernoulli_half_le (0 : Fin 2) (1 : Fin 2) (fun b ↦ φ b j * φ b k) 4 C
      (fun b ↦ by
        rw [abs_mul]
        calc |φ b j| * |φ b k| ≤ 2 * 2 :=
              mul_le_mul (hφ_bound b j) (hφ_bound b k) (abs_nonneg _) (by norm_num)
          _ = 4 := by norm_num)
      ?_ (by norm_num [C])
    fin_cases j <;> fin_cases k <;> simp [φ, v₀, v₁, C] <;> norm_num
  have hchain := proposition_1_repaired_chain P (by decide : 1 ≤ 2) hN y ySample C
    hy_indep hsample_indep hsample_ident hy_memLp hvar
  simp only [Nat.cast_ofNat, Nat.cast_one] at hchain
  exact ⟨by norm_num, by norm_num [C], hpop_posdef, hpop_nondiag, hy_indep, hsample_indep,
    hsample_ident, hy_memLp, hvar, hchain.1, hchain.2⟩

end ErrataAndRepair

end Papers.arxiv_2311_16332
