module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Lounici, Grégoire Pacreau, "Robust covariance estimation with missing values and cell-wise
contamination", arXiv:2306.00752 (v3), https://arxiv.org/abs/2306.00752. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_00752.ContaminatedCrossBounds
public import Papers.arxiv_2306_00752.MissingValuesConcentration

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Cell-Wise Contaminated Covariance Estimation Upper Bounds (Theorem 4 and Display `(4)`)

Completes the upper-bound concentration theory for the debiased covariance estimator
`\widehat{\Sigma}` (`mcarCovEst δ`) under the cell-wise contamination model
`\eqref{eqn:contaminated}` from Section 3.3 and Appendix F.3 of Lounici and Pacreau
(`arXiv:2306.00752v3`) under standard Lean axioms:

1. **Repaired isotropic noise sample-covariance concentration
   (`\eqref{eq:proof_contaminated_proof3}`, `main.tex:964-974`)**:
   `contaminated_noise_sampleCov_upper_bound`.
2. **Theorem 4 (`\label{th:upper_contaminated}`, `main.tex:280-296`)**:
   `contaminated_covEst_opNorm_upper_bound`.
3. **Display `\eqref{eq:corcontaminated}` (`main.tex:300-307`)**:
   `contaminated_covEst_opNorm_upper_bound_filtered`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2306_00752

/-! ### Section 1: Mask independence, measurability, and union-bound utilities -/

section Helpers

private lemma proj_meas {p : ℕ} (j : Fin p) :
    Measurable (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin p) → ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma iIndepFun_one_sub_mul_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {d e : Ω → EuclideanSpace ℝ (Fin p)}
    (hd_m : Measurable d) (he_m : Measurable e)
    (hd_ind : iIndepFun (fun j ω ↦ d ω j) μ)
    (he_ind : iIndepFun (fun j ω ↦ e ω j) μ)
    (hde_ind : IndepFun d e μ) :
    iIndepFun (fun j ω ↦ (1 - d ω j) * e ω j) μ := by
  let D : Ω → Fin p → ℝ := fun ω j ↦ d ω j
  let E : Ω → Fin p → ℝ := fun ω j ↦ e ω j
  have hD_m : Measurable D := Measurable.of_eval fun j ↦ (proj_meas j).comp hd_m
  have hE_m : Measurable E := Measurable.of_eval fun j ↦ (proj_meas j).comp he_m
  have hDE_ind : IndepFun D E μ :=
    hde_ind.comp (Measurable.of_eval fun j ↦ proj_meas j)
      (Measurable.of_eval fun j ↦ proj_meas j)
  have hmap_DE : μ.map (fun ω ↦ (D ω, E ω)) = (μ.map D).prod (μ.map E) :=
    (indepFun_iff_map_prod_eq_prod_map_map hD_m.aemeasurable hE_m.aemeasurable).mp hDE_ind
  have hmap_D : μ.map D = Measure.pi (fun j ↦ μ.map (fun ω ↦ D ω j)) :=
    (iIndepFun_iff_map_fun_eq_pi_map
      (fun j ↦ ((measurable_pi_apply j).comp hD_m).aemeasurable)).mp hd_ind
  have hmap_E : μ.map E = Measure.pi (fun j ↦ μ.map (fun ω ↦ E ω j)) :=
    (iIndepFun_iff_map_fun_eq_pi_map
      (fun j ↦ ((measurable_pi_apply j).comp hE_m).aemeasurable)).mp he_ind
  let P : Fin p → Measure ℝ := fun j ↦ μ.map (fun ω ↦ D ω j)
  let Q : Fin p → Measure ℝ := fun j ↦ μ.map (fun ω ↦ E ω j)
  have _ : ∀ j, IsProbabilityMeasure (P j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_pi_apply j).comp hD_m).aemeasurable).mpr inferInstance
  have _ : ∀ j, IsProbabilityMeasure (Q j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_pi_apply j).comp hE_m).aemeasurable).mpr inferInstance
  let ev := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin p)
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin p) P Q
  have hsymm_eq : ((Measure.pi P).prod (Measure.pi Q)).map ev.symm =
      Measure.pi fun j ↦ (P j).prod (Q j) := by
    rw [← hmp.map_eq, Measure.map_map ev.symm.measurable ev.measurable,
      ev.symm_comp_self, Measure.map_id]
  have hcoord_prod (j : Fin p) : μ.map (fun ω ↦ (D ω j, E ω j)) = (P j).prod (Q j) := by
    have hj_ind : IndepFun (fun ω ↦ D ω j) (fun ω ↦ E ω j) μ :=
      hDE_ind.comp (measurable_pi_apply j) (measurable_pi_apply j)
    exact (indepFun_iff_map_prod_eq_prod_map_map
      ((measurable_pi_apply j).comp hD_m).aemeasurable
      ((measurable_pi_apply j).comp hE_m).aemeasurable).mp hj_ind
  have hpair_ind : iIndepFun (fun j ω ↦ (D ω j, E ω j)) μ := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦
      (((measurable_pi_apply j).comp hD_m).prodMk
        ((measurable_pi_apply j).comp hE_m)).aemeasurable).mpr ?_
    have hcomp : (fun ω (j : Fin p) ↦ (D ω j, E ω j)) = ev.symm ∘ fun ω ↦ (D ω, E ω) := rfl
    simp only [Function.comp_def]
    rw [hcomp, ← Measure.map_map ev.symm.measurable (hD_m.prodMk hE_m),
      hmap_DE, hmap_D, hmap_E, hsymm_eq]
    exact congrArg Measure.pi (funext fun j ↦ (hcoord_prod j).symm)
  exact hpair_ind.comp (fun _ (q : ℝ × ℝ) ↦ (1 - q.1) * q.2) (fun _ ↦ by fun_prop)

private lemma integral_one_sub_bool {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {c : ℝ} (hf_m : Measurable f)
    (hf_bool : ∀ᵐ ω ∂μ, f ω = 0 ∨ f ω = 1) (hf_mean : ∫ ω, f ω ∂μ = c) :
    ∫ ω, (1 - f ω) ∂μ = 1 - c := by
  have hint : Integrable f μ := Integrable.of_bound hf_m.aestronglyMeasurable 1
    (hf_bool.mono fun ω h ↦ by rw [Real.norm_eq_abs]; rcases h with h | h <;> simp [h])
  rw [integral_sub (integrable_const (1 : ℝ)) hint, integral_const, probReal_univ, one_smul,
    hf_mean]

private lemma measurable_l2_opNorm_sub {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    Measurable fun M : Matrix (Fin p) (Fin p) ℝ ↦ ‖M - S‖ := by
  let L : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ]
      EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap).toLinearMap
  rw [show (fun M : Matrix (Fin p) (Fin p) ℝ ↦ ‖M - S‖) = fun M ↦ ‖L (M - S)‖ by
    ext M; rw [Matrix.l2_opNorm_def]; rfl]
  exact ((LinearMap.continuous_of_finiteDimensional L).comp
    (continuous_id.sub continuous_const)).norm.measurable

private lemma nullMeasurableSet_opNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {M : Ω → Matrix (Fin p) (Fin p) ℝ} (S : Matrix (Fin p) (Fin p) ℝ) (B : ℝ)
    (hM : ∀ j k, AEMeasurable (fun ω ↦ M ω j k) μ) :
    NullMeasurableSet {ω | ‖M ω - S‖ ≤ B} μ := by
  have hM_aem : AEMeasurable M μ :=
    AEMeasurable.of_eval fun j ↦ AEMeasurable.of_eval fun k ↦ hM j k
  have hf_aem : AEMeasurable (fun ω ↦ ‖M ω - S‖) μ :=
    (measurable_l2_opNorm_sub S).comp_aemeasurable hM_aem
  exact hf_aem.nullMeasurableSet_preimage measurableSet_Iic

private lemma log_three_le_two_mul_log_two : Real.log 3 ≤ 2 * Real.log 2 := by
  have h : Real.log 3 ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
    Real.log_le_log (by positivity) (by norm_num)
  rwa [Real.log_pow, Nat.cast_ofNat] at h

private lemma exp_neg_add_log_three (t : ℝ) :
    Real.exp (-(t + Real.log 3)) = Real.exp (-t) / 3 := by
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 3), Real.exp_log (by positivity),
    div_eq_mul_inv]

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma prob_inter3_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E₁ E₂ E₃ : Set Ω} {t : ℝ}
    (hm1 : NullMeasurableSet E₁ μ) (hm2 : NullMeasurableSet E₂ μ)
    (hm3 : NullMeasurableSet E₃ μ)
    (h1 : 1 - Real.exp (-t) / 3 ≤ μ.real E₁)
    (h2 : 1 - Real.exp (-t) / 3 ≤ μ.real E₂)
    (h3 : 1 - Real.exp (-t) / 3 ≤ μ.real E₃) :
    1 - Real.exp (-t) ≤ μ.real (E₁ ∩ E₂ ∩ E₃) := by
  have hc1 := probReal_compl_eq_one_sub₀ hm1
  have hc2 := probReal_compl_eq_one_sub₀ hm2
  have hc3 := probReal_compl_eq_one_sub₀ hm3
  have hc123 := probReal_compl_eq_one_sub₀ ((hm1.inter hm2).inter hm3)
  rw [show (E₁ ∩ E₂ ∩ E₃)ᶜ = E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ by ext ω; simp [or_assoc]] at hc123
  have hu1 := measureReal_union_le (μ := μ) (E₁ᶜ ∪ E₂ᶜ) E₃ᶜ
  have hu2 := measureReal_union_le (μ := μ) E₁ᶜ E₂ᶜ
  linarith

end Helpers

/-! ### Section 2: Repaired `\eqref{eq:proof_contaminated_proof3}` isotropic noise concentration -/

section NoiseConcentration

/-- **Repaired isotropic noise sample-covariance concentration
(`\eqref{eq:proof_contaminated_proof3}`, `main.tex:964-974`)**: for masked outliers
`W_i = ((1 - d_i) ⊙ e_i) ⊙ ξ_i` with effective Bernoulli observation probability
`ε' = (1 - δ) * ε` and isotropic covariance `σ_ξ ^ 2 • 1`, the sample covariance `sampleCov W`
concentrates around `(ε * (1 - δ)) • (σ_ξ ^ 2 • 1)` with probability at least `1 - exp (-t)` at
the Matrix Bernstein rate. -/
theorem contaminated_noise_sampleCov_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {p n : ℕ}, 0 < n →
        ∀ {δ ε σ_ξ K_ξ : ℝ}, 0 ≤ δ → δ ≤ 1 → 0 ≤ ε → ε ≤ 1 →
        ∀ {ξ d e : Fin n → Ω → EuclideanSpace ℝ (Fin p)},
          iIndepFun (fun i ω ↦ (ξ i ω, d i ω, e i ω)) μ →
          (∀ i, IsSubgaussianCovVec (ξ i) μ K_ξ) →
          (∀ i, TauCeti.covMatrix (μ.map (ξ i)) = σ_ξ ^ 2 • 1) →
          (∀ i, Measurable (d i)) → (∀ i, Measurable (e i)) →
          (∀ i, iIndepFun (fun j ω ↦ d i ω j) μ) →
          (∀ i, iIndepFun (fun j ω ↦ e i ω j) μ) →
          (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) →
          (∀ i j, ∀ᵐ ω ∂μ, e i ω j = 0 ∨ e i ω j = 1) →
          (∀ i j, ∫ ω, d i ω j ∂μ = δ) → (∀ i j, ∫ ω, e i ω j ∂μ = ε) →
          (∀ i, iIndepFun ![ξ i, d i, e i] μ) →
          ∀ t : ℝ, 0 < t →
            1 - Real.exp (-t) ≤
              μ.real {ω | ‖sampleCov (fun i ↦
                  hadamardVec (WithLp.toLp 2 fun j ↦ (1 - d i ω j) * e i ω j) (ξ i ω)) -
                  (ε * (1 - δ)) • (σ_ξ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ))‖ ≤
                C * K_ξ ^ 2 * σ_ξ ^ 2 *
                  max (max (Real.sqrt ((1 - δ) * ε * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)))
                           (Real.sqrt ((1 - δ) * ε * t / (n : ℝ))))
                      ((p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ) *
                        Real.log (max 2 (n : ℝ)))} := by
  obtain ⟨C, hC_pos, hmcar⟩ := mcar_sampleCov_opNorm_upper_bound
  refine ⟨C, hC_pos, fun {Ω} _ {μ} _ {p n} hn {δ ε σ_ξ K_ξ} hδ0 hδ1 hε0 hε1
      {ξ d e} hsample hξ hξ_cov hd_m he_m hd_ind he_ind hd_b he_b hd_mean he_mean h_mut t ht ↦ ?_⟩
  by_cases hp : p = 0
  · subst hp
    have hRHS_nn : 0 ≤ C * K_ξ ^ 2 * σ_ξ ^ 2 *
        max (max (Real.sqrt ((1 - δ) * ε * ((0 : ℕ) : ℝ) *
              Real.log (max 2 ((0 : ℕ) : ℝ)) / (n : ℝ)))
            (Real.sqrt ((1 - δ) * ε * t / (n : ℝ))))
          (((0 : ℕ) : ℝ) * (t + Real.log (max 2 ((0 : ℕ) : ℝ))) / (n : ℝ) *
            Real.log (max 2 (n : ℝ))) := by
      have : 0 ≤ max (max (Real.sqrt ((1 - δ) * ε * ((0 : ℕ) : ℝ) *
              Real.log (max 2 ((0 : ℕ) : ℝ)) / (n : ℝ)))
            (Real.sqrt ((1 - δ) * ε * t / (n : ℝ))))
          (((0 : ℕ) : ℝ) * (t + Real.log (max 2 ((0 : ℕ) : ℝ))) / (n : ℝ) *
            Real.log (max 2 (n : ℝ))) :=
        (Real.sqrt_nonneg _).trans ((le_max_right _ _).trans (le_max_left _ _))
      positivity
    rw [show ({ω : Ω | ‖sampleCov (fun i ↦
            hadamardVec (WithLp.toLp 2 fun j ↦ (1 - d i ω j) * e i ω j) (ξ i ω)) -
            (ε * (1 - δ)) • (σ_ξ ^ 2 • (1 : Matrix (Fin 0) (Fin 0) ℝ))‖ ≤ _}) = Set.univ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [Subsingleton.elim (sampleCov _ - _) (0 : Matrix (Fin 0) (Fin 0) ℝ), norm_zero]
      exact hRHS_nn, probReal_univ]
    linarith [Real.exp_pos (-t)]
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
    let d' : Fin n → Ω → EuclideanSpace ℝ (Fin p) :=
      fun i ω ↦ WithLp.toLp 2 fun j ↦ (1 - d i ω j) * e i ω j
    set ε' : ℝ := (1 - δ) * ε
    have hε'_nn : 0 ≤ ε' := mul_nonneg (sub_nonneg.mpr hδ1) hε0
    have hε'_le1 : ε' ≤ 1 := by dsimp only [ε']; nlinarith
    let maskComb : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) →
        EuclideanSpace ℝ (Fin p) :=
      fun q ↦ WithLp.toLp 2 fun j ↦ (1 - q.1 j) * q.2 j
    have hmc_m : Measurable maskComb :=
      (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp <| Measurable.of_eval fun j ↦
        (measurable_const.sub ((proj_meas j).comp measurable_fst)).mul
          ((proj_meas j).comp measurable_snd)
    have hjoint : iIndepFun (fun i ω ↦ (ξ i ω, d' i ω)) μ :=
      hsample.comp (fun _ q ↦ (q.1, maskComb q.2)) fun _ ↦
        measurable_fst.prodMk (hmc_m.comp measurable_snd)
    have hd'_m (i : Fin n) : Measurable (d' i) := hmc_m.comp ((hd_m i).prodMk (he_m i))
    have hd'_indξ (i : Fin n) : IndepFun (d' i) (ξ i) μ := by
      have h_aem : ∀ k : Fin 3, AEMeasurable (![ξ i, d i, e i] k) μ := fun k ↦ by
        fin_cases k
        exacts [(hξ i).2.1.aestronglyMeasurable.aemeasurable, (hd_m i).aemeasurable,
          (he_m i).aemeasurable]
      exact ((h_mut i).indepFun_finset₀ ({1, 2} : Finset (Fin 3)) ({0} : Finset (Fin 3))
        (by decide) h_aem).comp
        (hmc_m.comp ((measurable_pi_apply (⟨1, by decide⟩ : ({1, 2} : Finset (Fin 3)))).prodMk
          (measurable_pi_apply (⟨2, by decide⟩ : ({1, 2} : Finset (Fin 3))))))
        (measurable_pi_apply (⟨0, by decide⟩ : ({0} : Finset (Fin 3))))
    have hd'_iInd (i : Fin n) : iIndepFun (fun j ω ↦ d' i ω j) μ :=
      iIndepFun_one_sub_mul_of_indep (hd_m i) (he_m i) (hd_ind i) (he_ind i)
        ((h_mut i).indepFun (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide))
    have hd'_b (i : Fin n) (j : Fin p) : ∀ᵐ ω ∂μ, d' i ω j = 0 ∨ d' i ω j = 1 := by
      filter_upwards [hd_b i j, he_b i j] with ω hd he
      rcases hd with hd | hd <;> rcases he with he | he <;> simp [d', hd, he]
    have hd'_mean (i : Fin n) (j : Fin p) : ∫ ω, d' i ω j ∂μ = ε' := by
      have hind_de : IndepFun (fun ω ↦ 1 - d i ω j) (fun ω ↦ e i ω j) μ :=
        ((h_mut i).indepFun (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)).comp
          (measurable_const.sub (proj_meas j)) (proj_meas j)
      change ∫ ω, (1 - d i ω j) * e i ω j ∂μ = (1 - δ) * ε
      rw [hind_de.integral_fun_mul_eq_mul_integral
          (measurable_const.sub ((proj_meas j).comp (hd_m i))).aestronglyMeasurable
          ((proj_meas j).comp (he_m i)).aestronglyMeasurable,
        integral_one_sub_bool (f := fun ω ↦ d i ω j)
          ((proj_meas j).comp (hd_m i)) (hd_b i j) (hd_mean i j),
        he_mean i j]
    set L : Matrix (Fin p) (Fin p) ℝ := σ_ξ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)
    have hprob := hmcar hn hjoint hξ hξ_cov hd'_m hd'_indξ hd'_iInd hd'_b hd'_mean hε'_nn
      hε'_le1 t ht
    have hcenter : ε' ^ 2 • L + (ε' - ε' ^ 2) • diagPart L = (ε * (1 - δ)) • L := by
      ext j k; by_cases hjk : j = k
      · subst hjk
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagPart_apply_diag, ε']
        ring
      · simp [L, hjk]
    have hnorm1 : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ = 1 :=
      le_antisymm (Matrix.l2_opNorm_one_le (n := Fin p) (𝕜 := ℝ))
        (by simpa using
          Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin p) (Fin p) ℝ) ⟨0, hp1⟩ ⟨0, hp1⟩)
    have hnormL : ‖L‖ = σ_ξ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg σ_ξ), hnorm1, mul_one]
    have hrhs_eq : C * K_ξ ^ 2 * ‖L‖ *
        max (max (Real.sqrt (ε' * effectiveRank L * Real.log (max 2 (effectiveRank L)) / (n : ℝ)))
                 (Real.sqrt (ε' * t / (n : ℝ))))
            (effectiveRank L * (t + Real.log (max 2 (effectiveRank L))) / (n : ℝ) *
              Real.log (max 2 (n : ℝ))) =
        C * K_ξ ^ 2 * σ_ξ ^ 2 *
          max (max (Real.sqrt (ε' * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)))
                   (Real.sqrt (ε' * t / (n : ℝ))))
              ((p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ) *
                Real.log (max 2 (n : ℝ))) := by
      rw [hnormL]
      by_cases hσ : σ_ξ = 0
      · subst hσ; simp
      · have hσ2 : 0 < σ_ξ ^ 2 := sq_pos_of_ne_zero hσ
        have herL : effectiveRank L = (p : ℝ) := by
          rw [effectiveRank_def, Matrix.intrinsicDim_def, hnormL,
            show L.trace = (p : ℝ) * σ_ξ ^ 2 by
              rw [Matrix.trace]
              simp [L, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]]
          field_simp [hσ2.ne']
        rw [herL]
    refine hprob.trans_eq (congrArg μ.real (Set.ext fun ω ↦ ?_))
    simp only [Set.mem_ofPred_eq, mcarObs_def, d', hcenter, hrhs_eq]

end NoiseConcentration

/-! ### Section 3: Theorem 4 (`\label{th:upper_contaminated}`) and Display `(4)` -/

section MainContaminatedUpperBounds

private lemma contaminated_noise_shift_bound {p n : ℕ} (hn : 0 < n)
    {δ ε σ_ξ K_ξ C₂ C₀ t u : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε) (ht : 0 < t)
    (hC₂ : 0 < C₂) (hC2_le : C₂ ≤ C₀) (hu_zero : p = 0 → u = 0)
    (hu : u ≤ C₂ * K_ξ ^ 2 * σ_ξ ^ 2 *
      max (max (Real.sqrt ((1 - δ) * ε * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)))
               (Real.sqrt ((1 - δ) * ε * (t + Real.log 3) / (n : ℝ))))
          ((p : ℝ) * (t + Real.log 3 + Real.log (max 2 (p : ℝ))) / (n : ℝ) *
            Real.log (max 2 (n : ℝ)))) :
    2 * δ⁻¹ ^ 2 * u ≤ 6 * C₀ * ((K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2) *
      max (max (Real.sqrt ((1 - δ) * ε * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)))
               (Real.sqrt ((1 - δ) * ε * t / (n : ℝ))))
          ((p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ) * Real.log (max 2 (n : ℝ)))) := by
  set M₂ : ℝ :=
    max (max (Real.sqrt ((1 - δ) * ε * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)))
             (Real.sqrt ((1 - δ) * ε * t / (n : ℝ))))
        ((p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ) * Real.log (max 2 (n : ℝ)))
  have hM₂_nn : 0 ≤ M₂ := (Real.sqrt_nonneg _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hC₂ hC2_le
  by_cases hp : p = 0
  · rw [hu_zero hp, mul_zero]; positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
    have hlogp : Real.log 2 ≤ Real.log (max 2 (p : ℝ)) :=
      Real.log_le_log two_pos (le_max_left _ _)
    have hlog3_le : Real.log 3 ≤ 2 * (p : ℝ) * Real.log (max 2 (p : ℝ)) := by
      nlinarith [log_three_le_two_mul_log_two, mul_nonneg (by linarith : 0 ≤ (p : ℝ) - 1)
        (hlog2.le.trans hlogp)]
    have h1δ_nn : 0 ≤ (1 - δ) * ε := mul_nonneg (sub_nonneg.mpr hδ1) hε0
    have hb1 : Real.sqrt ((1 - δ) * ε * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)) ≤
        3 * M₂ := by
      linarith [show Real.sqrt ((1 - δ) * ε * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)) ≤
        M₂ from (le_max_left _ _).trans (le_max_left _ _)]
    have hb2 : Real.sqrt ((1 - δ) * ε * (t + Real.log 3) / (n : ℝ)) ≤ 3 * M₂ := by
      have hdiv : (1 - δ) * ε * (t + Real.log 3) / (n : ℝ) ≤ (1 - δ) * ε * t / (n : ℝ) +
          2 * ((1 - δ) * ε * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)) := by
        rw [mul_add, add_div, ← mul_div_assoc]
        refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hn_pos.le)
        exact (mul_le_mul_of_nonneg_left hlog3_le h1δ_nn).trans_eq (by ring)
      have hsq := (Real.sqrt_le_sqrt hdiv).trans (sqrt_add_le
        (div_nonneg (mul_nonneg h1δ_nn ht.le) hn_pos.le)
        (mul_nonneg zero_le_two (div_nonneg (mul_nonneg (mul_nonneg h1δ_nn (Nat.cast_nonneg p))
          (hlog2.le.trans hlogp)) hn_pos.le)))
      rw [Real.sqrt_mul zero_le_two] at hsq
      have hm_a : Real.sqrt ((1 - δ) * ε * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)) ≤ M₂ :=
        (le_max_left _ _).trans (le_max_left _ _)
      have hm_b : Real.sqrt ((1 - δ) * ε * t / (n : ℝ)) ≤ M₂ :=
        (le_max_right _ _).trans (le_max_left _ _)
      have hmul_a := mul_le_mul hsqrt2_le hm_a (Real.sqrt_nonneg _) zero_le_two
      linarith only [hsq, hm_b, hmul_a]
    have hb3 : (p : ℝ) * (t + Real.log 3 + Real.log (max 2 (p : ℝ))) / (n : ℝ) *
        Real.log (max 2 (n : ℝ)) ≤ 3 * M₂ := by
      have ht'_le : t + Real.log 3 + Real.log (max 2 (p : ℝ)) ≤
          3 * (t + Real.log (max 2 (p : ℝ))) := by linarith [log_three_le_two_mul_log_two]
      have hlogn : 0 ≤ Real.log (max 2 (n : ℝ)) :=
        Real.log_nonneg (one_le_two.trans (le_max_left _ _))
      have hmul : (p : ℝ) * (t + Real.log 3 + Real.log (max 2 (p : ℝ))) / (n : ℝ) *
            Real.log (max 2 (n : ℝ)) ≤
          3 * ((p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ) *
            Real.log (max 2 (n : ℝ))) :=
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht'_le (Nat.cast_nonneg p)) hn_pos.le) hlogn).trans_eq
          (by ring)
      exact hmul.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have hmax_le := max_le (max_le hb1 hb2) hb3
    have h1 := mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity)))
      (by positivity : 0 ≤ 2 * δ⁻¹ ^ 2)
    calc 2 * δ⁻¹ ^ 2 * u ≤ 2 * δ⁻¹ ^ 2 * (C₂ * K_ξ ^ 2 * σ_ξ ^ 2 * (3 * M₂)) := h1
      _ ≤ 2 * δ⁻¹ ^ 2 * (C₀ * K_ξ ^ 2 * σ_ξ ^ 2 * (3 * M₂)) := by gcongr
      _ = 6 * C₀ * ((K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2) * M₂) := by
          rw [div_eq_mul_inv (K_ξ ^ 2 * σ_ξ ^ 2), inv_pow]; ring

private lemma contaminated_cross_shift_bound {p n : ℕ} (hn : 0 < n)
    {δ ε σ_ξ K_X K_ξ trS normS C₃ C₀ t u : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε) (hKX : 0 < K_X) (hKξ : 0 < K_ξ)
    (htrS : 0 ≤ trS) (hnormS : 0 ≤ normS) (ht : 0 < t) (hC₃ : 0 < C₃) (hC3_le : C₃ ≤ C₀)
    (hu : u ≤ C₃ * (Real.sqrt (δ * (1 - δ) * ε * σ_ξ ^ 2 *
          (trS + max 0 ((p : ℝ) - 2) * normS) * (t + Real.log 3 + Real.log (max 2 (p : ℝ))) /
          (n : ℝ)) +
        K_X * K_ξ * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * trS) *
          Real.log (max 2 (n : ℝ)) * ((t + Real.log 3 + Real.log (max 2 (p : ℝ))) / (n : ℝ)))) :
    2 * δ⁻¹ ^ 2 * u ≤ 6 * C₀ *
      (Real.sqrt ((1 - δ) * ε * σ_ξ ^ 2 * (trS + max 0 ((p : ℝ) - 2) * normS) *
          (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ))) +
        (K_X * K_ξ / δ ^ 2) * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * trS) *
          Real.log (max 2 (n : ℝ)) * ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogp : Real.log 2 ≤ Real.log (max 2 (p : ℝ)) :=
    Real.log_le_log two_pos (le_max_left _ _)
  have ht'_le : t + Real.log 3 + Real.log (max 2 (p : ℝ)) ≤
      3 * (t + Real.log (max 2 (p : ℝ))) := by
    linarith [log_three_le_two_mul_log_two, hlog2, hlogp]
  set A_c : ℝ := (1 - δ) * ε * σ_ξ ^ 2 * (trS + max 0 ((p : ℝ) - 2) * normS)
  have hA_nn : 0 ≤ A_c := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ1) hε0)
    (sq_nonneg _)) (add_nonneg htrS (mul_nonneg (le_max_left _ _) hnormS))
  set M₃_var : ℝ := Real.sqrt (A_c * (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ)))
  set M₃_orl : ℝ := (K_X * K_ξ / δ ^ 2) * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * trS) *
    Real.log (max 2 (n : ℝ)) * ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ))
  have h2sqrt3 : 2 * Real.sqrt 3 ≤ 6 := by
    have : Real.sqrt 3 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  set U_in : ℝ := A_c * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ)
  have hvar_part : 2 * δ⁻¹ ^ 2 * Real.sqrt (δ * (1 - δ) * ε * σ_ξ ^ 2 *
      (trS + max 0 ((p : ℝ) - 2) * normS) * (t + Real.log 3 + Real.log (max 2 (p : ℝ))) /
      (n : ℝ)) ≤ 6 * M₃_var := by
    have hsq_in : δ * (1 - δ) * ε * σ_ξ ^ 2 * (trS + max 0 ((p : ℝ) - 2) * normS) *
        (t + Real.log 3 + Real.log (max 2 (p : ℝ))) / (n : ℝ) ≤ 3 * (δ * U_in) :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht'_le (by dsimp only [A_c] at hA_nn; nlinarith))
        hn_pos.le).trans_eq (by dsimp only [U_in, A_c]; ring)
    have h1 := mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hsq_in).trans_eq
      (Real.sqrt_mul (by norm_num) (δ * U_in))) (by positivity : 0 ≤ 2 * δ⁻¹ ^ 2)
    have hδ_id : δ⁻¹ ^ 2 * Real.sqrt (δ * U_in) = M₃_var := by
      dsimp only [U_in, M₃_var]
      rw [show δ⁻¹ ^ 2 = Real.sqrt ((δ ^ 4)⁻¹) by
          rw [Real.sqrt_inv, show δ ^ 4 = (δ ^ 2) ^ 2 by ring,
            Real.sqrt_sq (sq_nonneg δ), inv_pow],
        ← Real.sqrt_mul (by positivity)]
      congr 1
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, show δ ^ 4 = δ * δ ^ 3 by ring, mul_inv]
      have hcancel : δ⁻¹ * (δ ^ 3)⁻¹ * (δ * (A_c * (t + Real.log (max 2 (p : ℝ))) * (n : ℝ)⁻¹)) =
          (δ⁻¹ * δ) * ((δ ^ 3)⁻¹ * (A_c * (t + Real.log (max 2 (p : ℝ))) * (n : ℝ)⁻¹)) := by ring
      rw [hcancel, inv_mul_cancel₀ hδ0.ne']; ring
    calc _ ≤ 2 * δ⁻¹ ^ 2 * (Real.sqrt 3 * Real.sqrt (δ * U_in)) := h1
      _ = (2 * Real.sqrt 3) * (δ⁻¹ ^ 2 * Real.sqrt (δ * U_in)) := by ring
      _ = (2 * Real.sqrt 3) * M₃_var := by rw [hδ_id]
      _ ≤ 6 * M₃_var := mul_le_mul_of_nonneg_right h2sqrt3 (Real.sqrt_nonneg _)
  have hlogn : 0 ≤ Real.log (max 2 (n : ℝ)) :=
    Real.log_nonneg (one_le_two.trans (le_max_left _ _))
  have horl_part : 2 * δ⁻¹ ^ 2 * (K_X * K_ξ * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * trS) *
      Real.log (max 2 (n : ℝ)) * ((t + Real.log 3 + Real.log (max 2 (p : ℝ))) / (n : ℝ))) ≤
      6 * M₃_orl :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ht'_le hn_pos.le) (by positivity)) (by positivity)).trans_eq
      (by dsimp only [M₃_orl]; rw [div_eq_mul_inv (K_X * K_ξ), inv_pow]; ring)
  have hsum := add_le_add hvar_part horl_part
  have horl_nn3 : 0 ≤ 6 * M₃_var + 6 * M₃_orl := by
    have := hlog2.le.trans hlogp
    dsimp only [M₃_var, M₃_orl]; positivity
  calc 2 * δ⁻¹ ^ 2 * u
      ≤ 2 * δ⁻¹ ^ 2 * (C₃ * (Real.sqrt (δ * (1 - δ) * ε * σ_ξ ^ 2 *
            (trS + max 0 ((p : ℝ) - 2) * normS) *
            (t + Real.log 3 + Real.log (max 2 (p : ℝ))) / (n : ℝ)) +
          K_X * K_ξ * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * trS) *
            Real.log (max 2 (n : ℝ)) *
            ((t + Real.log 3 + Real.log (max 2 (p : ℝ))) / (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
    _ = C₃ * (2 * δ⁻¹ ^ 2 * Real.sqrt (δ * (1 - δ) * ε * σ_ξ ^ 2 *
            (trS + max 0 ((p : ℝ) - 2) * normS) *
            (t + Real.log 3 + Real.log (max 2 (p : ℝ))) / (n : ℝ)) +
          2 * δ⁻¹ ^ 2 * (K_X * K_ξ * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * trS) *
            Real.log (max 2 (n : ℝ)) *
            ((t + Real.log 3 + Real.log (max 2 (p : ℝ))) / (n : ℝ)))) := by ring
    _ ≤ C₃ * (6 * M₃_var + 6 * M₃_orl) := mul_le_mul_of_nonneg_left hsum hC₃.le
    _ ≤ C₀ * (6 * M₃_var + 6 * M₃_orl) := mul_le_mul_of_nonneg_right hC3_le horl_nn3
    _ = 6 * C₀ * (M₃_var + M₃_orl) := by ring

/-- **Theorem 4 (repaired cell-wise contaminated covariance upper bound,
`\label{th:upper_contaminated}`, `main.tex:280-296`)**: under the cell-wise contamination model
`\eqref{eqn:contaminated}` with observation rate `δ ∈ (0, 1]`, contamination rate `ε ∈ [0, 1]`,
covariance-adaptive sub-Gaussian signal `X_i` (covariance `S`), and isotropic sub-Gaussian outliers
`ξ_i` (covariance `σ_ξ ^ 2 • 1`), for every `t > 0`, with probability at least `1 - exp (-t)`,
`‖mcarCovEst δ Y - S‖` is bounded by the non-vanishing bias `(ε * (1 - δ) / δ) * σ_ξ ^ 2` plus `C`
times the MCAR signal rate, the repaired isotropic noise Matrix Bernstein rate, and the repaired
cross-covariance variance and Orlicz tail rates. -/
theorem contaminated_covEst_opNorm_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {p n : ℕ}, 0 < n →
        ∀ {δ ε σ_ξ K_X K_ξ : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ ε → ε ≤ 1 →
        ∀ {X ξ d e : Fin n → Ω → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ},
          iIndepFun (fun i ω ↦ (X i ω, ξ i ω, d i ω, e i ω)) μ →
          (∀ i, IsSubgaussianCovVec (X i) μ K_X) →
          (∀ i, TauCeti.covMatrix (μ.map (X i)) = S) →
          (∀ i, IsSubgaussianCovVec (ξ i) μ K_ξ) →
          (∀ i, TauCeti.covMatrix (μ.map (ξ i)) = σ_ξ ^ 2 • 1) →
          (∀ i, Measurable (d i)) → (∀ i, Measurable (e i)) →
          (∀ i, iIndepFun (fun j ω ↦ d i ω j) μ) →
          (∀ i, iIndepFun (fun j ω ↦ e i ω j) μ) →
          (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) →
          (∀ i j, ∀ᵐ ω ∂μ, e i ω j = 0 ∨ e i ω j = 1) →
          (∀ i j, ∫ ω, d i ω j ∂μ = δ) → (∀ i j, ∫ ω, e i ω j ∂μ = ε) →
          (∀ i, iIndepFun ![X i, ξ i, d i, e i] μ) →
          ∀ t : ℝ, 0 < t →
            1 - Real.exp (-t) ≤
              μ.real {ω |
                ‖mcarCovEst δ (fun i ↦ contaminatedObs (d i ω) (e i ω) (X i ω) (ξ i ω)) - S‖ ≤
                  (ε * (1 - δ) / δ) * σ_ξ ^ 2 +
                    C * (K_X ^ 2 * ‖S‖ *
                          max (max (Real.sqrt (effectiveRank S *
                                      Real.log (max 2 (effectiveRank S)) / (δ ^ 2 * (n : ℝ))))
                                   (Real.sqrt (t / (δ ^ 2 * (n : ℝ)))))
                              (effectiveRank S * (t + Real.log (max 2 (effectiveRank S))) /
                                (δ ^ 2 * (n : ℝ)) * Real.log (max 2 (n : ℝ))) +
                        (K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2) *
                          max (max (Real.sqrt ((1 - δ) * ε * (p : ℝ) *
                                      Real.log (max 2 (p : ℝ)) / (n : ℝ)))
                                   (Real.sqrt ((1 - δ) * ε * t / (n : ℝ))))
                              ((p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ) *
                                Real.log (max 2 (n : ℝ))) +
                        Real.sqrt ((1 - δ) * ε * σ_ξ ^ 2 *
                          (S.trace + max 0 ((p : ℝ) - 2) * ‖S‖) *
                          (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ))) +
                        (K_X * K_ξ / δ ^ 2) * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * S.trace) *
                          Real.log (max 2 (n : ℝ)) *
                          ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ)))} := by
  obtain ⟨C₁, hC₁, hmcar⟩ := mcar_covEst_opNorm_upper_bound
  obtain ⟨C₂, hC₂, hnoise⟩ := contaminated_noise_sampleCov_upper_bound
  obtain ⟨C₃, hC₃, hcross⟩ := contaminated_cross_sampleCov_upper_bound
  set C₀ : ℝ := max C₁ (max C₂ C₃)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨6 * C₀, by positivity, fun {Ω} _ {μ} _ {p n} hn {δ ε σ_ξ K_X K_ξ}
      hδ0 hδ1 hε0 hε1 {X ξ d e S} hsample hX hS hξ hξ_cov hd_m he_m hd_ind he_ind
      hd_b he_b hd_mean he_mean h_mut t ht ↦ ?_⟩
  set i₀ : Fin n := ⟨0, hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hKX : 0 < K_X := (hX i₀).1; have hKξ : 0 < K_ξ := (hξ i₀).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set t' : ℝ := t + Real.log 3
  have ht' : 0 < t' := add_pos ht hlog3
  have hsample_Xd : iIndepFun (fun i ω ↦ (X i ω, d i ω)) μ :=
    hsample.comp (fun _ q ↦ (q.1, q.2.2.1)) fun _ ↦
      measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hd_indX (i : Fin n) : IndepFun (d i) (X i) μ :=
    (h_mut i).indepFun (i := (2 : Fin 4)) (j := (0 : Fin 4)) (by decide)
  have hsample_ξde : iIndepFun (fun i ω ↦ (ξ i ω, d i ω, e i ω)) μ :=
    hsample.comp (fun _ q ↦ q.2) fun _ ↦ measurable_snd
  have h_mut_ξde (i : Fin n) : iIndepFun ![ξ i, d i, e i] μ := by
    have hemb : Function.Injective (![(1 : Fin 4), 2, 3]) := by decide
    have hcomp := (h_mut i).precomp hemb
    convert hcomp using 1; ext k ω; fin_cases k <;> rfl
  have hP1 := hmcar hn hsample_Xd hX hS hd_m hd_indX hd_ind hd_b hd_mean hδ0 hδ1 t' ht'
  have hP2 := hnoise hn hδ0.le hδ1 hε0 hε1 hsample_ξde hξ hξ_cov hd_m he_m hd_ind he_ind
    hd_b he_b hd_mean he_mean h_mut_ξde t' ht'
  have hP3 := hcross hn hδ0.le hδ1 hε0 hε1 hsample hX hS hξ hξ_cov hd_m he_m hd_ind
    hd_b he_b hd_mean he_mean h_mut t' ht'
  rw [exp_neg_add_log_three] at hP1 hP2 hP3
  have hX_c (i : Fin n) (j : Fin p) : AEMeasurable (fun ω ↦ X i ω j) μ :=
    (proj_meas j).comp_aemeasurable (hX i).2.1.aestronglyMeasurable.aemeasurable
  have hξ_c (i : Fin n) (j : Fin p) : AEMeasurable (fun ω ↦ ξ i ω j) μ :=
    (proj_meas j).comp_aemeasurable (hξ i).2.1.aestronglyMeasurable.aemeasurable
  have hd_c (i : Fin n) (j : Fin p) : AEMeasurable (fun ω ↦ d i ω j) μ :=
    ((proj_meas j).comp (hd_m i)).aemeasurable
  have he_c (i : Fin n) (j : Fin p) : AEMeasurable (fun ω ↦ e i ω j) μ :=
    ((proj_meas j).comp (he_m i)).aemeasurable
  have hm1 (B : ℝ) : NullMeasurableSet _ μ := nullMeasurableSet_opNorm_le S B
    (M := fun ω ↦ mcarCovEst δ (fun i ↦ mcarObs (d i ω) (X i ω))) fun j k ↦ by
      simp only [mcarCovEst_def, mcarDebias_apply, sampleCov_def, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul, outerProd_apply, mcarObs_apply]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte]
        exact aemeasurable_const.mul (aemeasurable_const.mul
          (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
            ((hd_c i j).mul (hX_c i j)).mul ((hd_c i j).mul (hX_c i j))))
      · simp only [hjk, ↓reduceIte]
        exact aemeasurable_const.mul (aemeasurable_const.mul
          (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
            ((hd_c i j).mul (hX_c i j)).mul ((hd_c i k).mul (hX_c i k))))
  have hm2 (B : ℝ) : NullMeasurableSet _ μ := nullMeasurableSet_opNorm_le
    ((ε * (1 - δ)) • (σ_ξ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ))) B
    (M := fun ω ↦ sampleCov (fun i ↦
      hadamardVec (WithLp.toLp 2 fun j ↦ (1 - d i ω j) * e i ω j) (ξ i ω))) fun j k ↦ by
      simp only [sampleCov_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        outerProd_apply, hadamardVec_apply]
      exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        ((((aemeasurable_const.sub (hd_c i j)).mul (he_c i j)).mul (hξ_c i j)).mul
          (((aemeasurable_const.sub (hd_c i k)).mul (he_c i k)).mul (hξ_c i k))))
  have hm3 (B : ℝ) : NullMeasurableSet
      {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n, contaminatedCrossMat (d i ω) (e i ω) (X i ω) (ξ i ω)‖ ≤ B}
      μ := by
    have h0 := nullMeasurableSet_opNorm_le (0 : Matrix (Fin p) (Fin p) ℝ) B
      (M := fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, contaminatedCrossMat (d i ω) (e i ω) (X i ω) (ξ i ω))
      fun j k ↦ by
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, contaminatedCrossMat_apply]
        exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          (((hd_c i j).mul (hX_c i j)).mul
            (((aemeasurable_const.sub (hd_c i k)).mul (he_c i k)).mul (hξ_c i k))).add
          ((((aemeasurable_const.sub (hd_c i j)).mul (he_c i j)).mul (hξ_c i j)).mul
            ((hd_c i k).mul (hX_c i k))))
    simpa only [sub_zero] using h0
  refine (prob_inter3_ge (hm1 _) (hm2 _) (hm3 _) hP1 hP2 hP3).trans
    (measureReal_mono fun ω hω ↦ ?_)
  rcases hω with ⟨⟨hω1, hω2⟩, hω3⟩
  simp only [Set.mem_ofPred_eq] at hω1 hω2 hω3 ⊢
  set L : Matrix (Fin p) (Fin p) ℝ := σ_ξ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hdecomp := l2_opNorm_mcarCovEst_contaminatedObs_decomp hδ0 hδ1 hε0
    (fun i ↦ d i ω) (fun i ↦ e i ω) (fun i ↦ X i ω) (fun i ↦ ξ i ω) S L
    (fun j k hjk ↦ by simp [L, hjk])
  have hL_le : (ε * (1 - δ) / δ) * ‖L‖ ≤ (ε * (1 - δ) / δ) * σ_ξ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hδ1)) hδ0.le)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg σ_ξ)]
    exact mul_le_of_le_one_right (sq_nonneg σ_ξ) (Matrix.l2_opNorm_one_le (n := Fin p) (𝕜 := ℝ))
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]; norm_num
  have htrS : 0 ≤ S.trace := by
    rw [← hS i₀, ← integral_norm_sq_eq_trace_covMatrix (hX i₀).2.1 (hX i₀).2.2.1]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hS_psd : S.PosSemidef := by
    rw [← hS i₀]
    have _ : IsProbabilityMeasure (μ.map (X i₀)) :=
      (Measure.isProbabilityMeasure_map_iff
        (hX i₀).2.1.aestronglyMeasurable.aemeasurable).mpr inferInstance
    exact TauCeti.posSemidef_covMatrix (μ.map (X i₀))
      ((memLp_map_measure_iff aestronglyMeasurable_id
        (hX i₀).2.1.aestronglyMeasurable.aemeasurable).mpr (hX i₀).2.1)
  set M₁ : ℝ :=
    max (max (Real.sqrt (effectiveRank S * Real.log (max 2 (effectiveRank S)) / (δ ^ 2 * (n : ℝ))))
             (Real.sqrt (t / (δ ^ 2 * (n : ℝ)))))
        (effectiveRank S * (t + Real.log (max 2 (effectiveRank S))) / (δ ^ 2 * (n : ℝ)) *
          Real.log (max 2 (n : ℝ)))
  have hM₁_nn : 0 ≤ M₁ := (Real.sqrt_nonneg _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hterm1 : ‖mcarCovEst δ (fun i ↦ mcarObs (d i ω) (X i ω)) - S‖ ≤
      6 * C₀ * (K_X ^ 2 * ‖S‖ * M₁) := by
    by_cases hS0 : S = 0
    · subst hS0; simp only [norm_zero, mul_zero, zero_mul] at hω1 ⊢; exact hω1
    · have her1 : 1 ≤ effectiveRank S := by
        rw [effectiveRank_eq_intrinsicDim]; exact hS_psd.one_le_intrinsicDim_of_ne_zero hS0
      have hlogS : Real.log 2 ≤ Real.log (max 2 (effectiveRank S)) :=
        Real.log_le_log two_pos (le_max_left _ _)
      have hlog3_le : Real.log 3 ≤ 2 * effectiveRank S * Real.log (max 2 (effectiveRank S)) := by
        nlinarith [log_three_le_two_mul_log_two, mul_nonneg (by linarith : 0 ≤ effectiveRank S - 1)
          (hlog2.le.trans hlogS)]
      have hb1 : Real.sqrt (effectiveRank S * Real.log (max 2 (effectiveRank S)) /
          (δ ^ 2 * (n : ℝ))) ≤ 3 * M₁ := by
        linarith [show Real.sqrt (effectiveRank S * Real.log (max 2 (effectiveRank S)) /
            (δ ^ 2 * (n : ℝ))) ≤ M₁ from (le_max_left _ _).trans (le_max_left _ _)]
      have hb2 : Real.sqrt (t' / (δ ^ 2 * (n : ℝ))) ≤ 3 * M₁ := by
        have hdiv : t' / (δ ^ 2 * (n : ℝ)) ≤ t / (δ ^ 2 * (n : ℝ)) +
            2 * (effectiveRank S * Real.log (max 2 (effectiveRank S)) / (δ ^ 2 * (n : ℝ))) := by
          dsimp only [t']
          rw [add_div, ← mul_div_assoc, ← mul_assoc 2]
          exact add_le_add le_rfl (div_le_div_of_nonneg_right hlog3_le (by positivity))
        have hsq := (Real.sqrt_le_sqrt hdiv).trans (sqrt_add_le (by positivity)
          (mul_nonneg zero_le_two (div_nonneg (mul_nonneg (by linarith) (hlog2.le.trans hlogS))
            (by positivity))))
        rw [Real.sqrt_mul zero_le_two] at hsq
        have hm_a : Real.sqrt (effectiveRank S * Real.log (max 2 (effectiveRank S)) /
            (δ ^ 2 * (n : ℝ))) ≤ M₁ := (le_max_left _ _).trans (le_max_left _ _)
        have hm_b : Real.sqrt (t / (δ ^ 2 * (n : ℝ))) ≤ M₁ :=
          (le_max_right _ _).trans (le_max_left _ _)
        have hmul_a := mul_le_mul hsqrt2_le hm_a (Real.sqrt_nonneg _) zero_le_two
        linarith only [hsq, hm_b, hmul_a]
      have hb3 : effectiveRank S * (t' + Real.log (max 2 (effectiveRank S))) /
          (δ ^ 2 * (n : ℝ)) * Real.log (max 2 (n : ℝ)) ≤ 3 * M₁ := by
        have ht'_le : t' + Real.log (max 2 (effectiveRank S)) ≤
            3 * (t + Real.log (max 2 (effectiveRank S))) := by
          dsimp only [t']; linarith [log_three_le_two_mul_log_two]
        have hlogn : 0 ≤ Real.log (max 2 (n : ℝ)) :=
          Real.log_nonneg (one_le_two.trans (le_max_left _ _))
        have hmul : effectiveRank S * (t' + Real.log (max 2 (effectiveRank S))) /
            (δ ^ 2 * (n : ℝ)) * Real.log (max 2 (n : ℝ)) ≤
            3 * (effectiveRank S * (t + Real.log (max 2 (effectiveRank S))) /
              (δ ^ 2 * (n : ℝ)) * Real.log (max 2 (n : ℝ))) := by
          calc _ ≤ effectiveRank S * (3 * (t + Real.log (max 2 (effectiveRank S)))) /
                  (δ ^ 2 * (n : ℝ)) * Real.log (max 2 (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ht'_le (by linarith)) (by positivity)) hlogn
            _ = _ := by ring
        exact hmul.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      have hmax_le := max_le (max_le hb1 hb2) hb3
      have hC1_le : C₁ ≤ 2 * C₀ := by linarith [le_max_left C₁ (max C₂ C₃)]
      calc _ ≤ C₁ * K_X ^ 2 * ‖S‖ * (3 * M₁) :=
            hω1.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
        _ ≤ (2 * C₀) * K_X ^ 2 * ‖S‖ * (3 * M₁) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC1_le (sq_nonneg _)) (norm_nonneg S)) (by positivity)
        _ = 6 * C₀ * (K_X ^ 2 * ‖S‖ * M₁) := by ring
  set M₂ : ℝ :=
    max (max (Real.sqrt ((1 - δ) * ε * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)))
             (Real.sqrt ((1 - δ) * ε * t / (n : ℝ))))
        ((p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ) * Real.log (max 2 (n : ℝ)))
  have hterm2 : 2 * δ⁻¹ ^ 2 *
      ‖sampleCov (fun i ↦ hadamardVec (WithLp.toLp 2 fun j ↦ (1 - d i ω j) * e i ω j) (ξ i ω)) -
        (ε * (1 - δ)) • L‖ ≤ 6 * C₀ * ((K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2) * M₂) :=
    contaminated_noise_shift_bound hn hδ0 hδ1 hε0 ht hC₂
      ((le_max_left _ _).trans (le_max_right _ _))
      (fun hp ↦ by
        subst hp
        rw [Subsingleton.elim (sampleCov _ - (ε * (1 - δ)) • L) (0 : Matrix (Fin 0) (Fin 0) ℝ),
          norm_zero])
      hω2
  set M₃_var : ℝ := Real.sqrt ((1 - δ) * ε * σ_ξ ^ 2 * (S.trace + max 0 ((p : ℝ) - 2) * ‖S‖) *
    (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ)))
  set M₃_orl : ℝ := (K_X * K_ξ / δ ^ 2) * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * S.trace) *
    Real.log (max 2 (n : ℝ)) * ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ))
  have hterm3 : 2 * δ⁻¹ ^ 2 *
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, contaminatedCrossMat (d i ω) (e i ω) (X i ω) (ξ i ω)‖ ≤
      6 * C₀ * (M₃_var + M₃_orl) :=
    contaminated_cross_shift_bound hn hδ0 hδ1 hε0 hKX hKξ htrS (norm_nonneg S) ht hC₃
      ((le_max_right _ _).trans (le_max_right _ _)) hω3
  have hcomb6 : 6 * C₀ * (K_X ^ 2 * ‖S‖ * M₁) + 6 * C₀ * ((K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2) * M₂) +
      6 * C₀ * (M₃_var + M₃_orl) =
      6 * C₀ * (K_X ^ 2 * ‖S‖ * M₁ + (K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2) * M₂ + M₃_var + M₃_orl) := by ring
  linarith only [hdecomp, hL_le, hterm1, hterm2, hterm3, hcomb6]

/-- **Display `\eqref{eq:corcontaminated}` (repaired filtered cell-wise contaminated upper bound,
`main.tex:300-307`)**: when post-filtering reduces the contamination rate `ε` so that
`(1 - δ) * ε * ((p : ℝ) * σ_ξ ^ 2) ≤ δ * S.trace`, `ε * σ_ξ ^ 2 ≤ δ * ‖S‖`, and `‖S‖ ≤ σ_ξ ^ 2`
(`1 ≤ p`), the noise and cross-covariance variance terms of Theorem 4 simplify to
`(1 + K_ξ ^ 2) * √(S.trace * σ_ξ ^ 2 * (t + log (max 2 p)) / (δ ^ 3 * n))`, while retaining the
mathematically necessary unbounded sub-exponential outlier tails. -/
theorem contaminated_covEst_opNorm_upper_bound_filtered :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {p n : ℕ}, 1 ≤ p → 0 < n →
        ∀ {δ ε σ_ξ K_X K_ξ : ℝ}, 0 < δ → δ ≤ 1 → 0 ≤ ε → ε ≤ 1 →
        ∀ {X ξ d e : Fin n → Ω → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ},
          (1 - δ) * ε * ((p : ℝ) * σ_ξ ^ 2) ≤ δ * S.trace →
          ε * σ_ξ ^ 2 ≤ δ * ‖S‖ →
          ‖S‖ ≤ σ_ξ ^ 2 →
          iIndepFun (fun i ω ↦ (X i ω, ξ i ω, d i ω, e i ω)) μ →
          (∀ i, IsSubgaussianCovVec (X i) μ K_X) →
          (∀ i, TauCeti.covMatrix (μ.map (X i)) = S) →
          (∀ i, IsSubgaussianCovVec (ξ i) μ K_ξ) →
          (∀ i, TauCeti.covMatrix (μ.map (ξ i)) = σ_ξ ^ 2 • 1) →
          (∀ i, Measurable (d i)) → (∀ i, Measurable (e i)) →
          (∀ i, iIndepFun (fun j ω ↦ d i ω j) μ) →
          (∀ i, iIndepFun (fun j ω ↦ e i ω j) μ) →
          (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) →
          (∀ i j, ∀ᵐ ω ∂μ, e i ω j = 0 ∨ e i ω j = 1) →
          (∀ i j, ∫ ω, d i ω j ∂μ = δ) → (∀ i j, ∫ ω, e i ω j ∂μ = ε) →
          (∀ i, iIndepFun ![X i, ξ i, d i, e i] μ) →
          ∀ t : ℝ, 0 < t →
            1 - Real.exp (-t) ≤
              μ.real {ω |
                ‖mcarCovEst δ (fun i ↦ contaminatedObs (d i ω) (e i ω) (X i ω) (ξ i ω)) - S‖ ≤
                  (ε * (1 - δ) / δ) * σ_ξ ^ 2 +
                    C * (K_X ^ 2 * ‖S‖ *
                          max (max (Real.sqrt (effectiveRank S *
                                      Real.log (max 2 (effectiveRank S)) / (δ ^ 2 * (n : ℝ))))
                                   (Real.sqrt (t / (δ ^ 2 * (n : ℝ)))))
                              (effectiveRank S * (t + Real.log (max 2 (effectiveRank S))) /
                                (δ ^ 2 * (n : ℝ)) * Real.log (max 2 (n : ℝ))) +
                        (1 + K_ξ ^ 2) * Real.sqrt (S.trace * σ_ξ ^ 2 *
                          (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ))) +
                        ((K_ξ ^ 2 * σ_ξ ^ 2 * (p : ℝ) +
                            K_X * K_ξ * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * S.trace)) / δ ^ 2) *
                          Real.log (max 2 (n : ℝ)) *
                          ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ)))} := by
  obtain ⟨C, hC_pos, hthm4⟩ := contaminated_covEst_opNorm_upper_bound
  refine ⟨2 * C, by positivity, fun {Ω} _ {μ} _ {p n} hp hn {δ ε σ_ξ K_X K_ξ}
      hδ0 hδ1 hε0 hε1 {X ξ d e S} hfilt_tr hfilt_op hS_le_ξ hsample hX hS hξ hξ_cov
      hd_m he_m hd_ind he_ind hd_b he_b hd_mean he_mean h_mut t ht ↦ ?_⟩
  refine (hthm4 hn hδ0 hδ1 hε0 hε1 hsample hX hS hξ hξ_cov hd_m he_m hd_ind he_ind
    hd_b he_b hd_mean he_mean h_mut t ht).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogp : 0 ≤ Real.log (max 2 (p : ℝ)) :=
    Real.log_nonneg (one_le_two.trans (le_max_left _ _))
  have htrS : 0 ≤ S.trace := by
    rw [← hS ⟨0, hn⟩, ← integral_norm_sq_eq_trace_covMatrix (hX ⟨0, hn⟩).2.1 (hX ⟨0, hn⟩).2.2.1]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have h1δ_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hA12_le : max (Real.sqrt ((1 - δ) * ε * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)))
      (Real.sqrt ((1 - δ) * ε * t / (n : ℝ))) ≤
      Real.sqrt ((1 - δ) * ε * (p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ)) := by
    refine max_le (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hn_pos.le))
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hn_pos.le))
    · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · calc (1 - δ) * ε * t ≤ (1 - δ) * ε * ((p : ℝ) * t) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg h1δ_nn hε0)
        _ ≤ (1 - δ) * ε * (p : ℝ) * (t + Real.log (max 2 (p : ℝ))) := by
            nlinarith [mul_nonneg (mul_nonneg h1δ_nn hε0) (Nat.cast_nonneg p)]
  have hnoise_var : (K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2) *
      Real.sqrt ((1 - δ) * ε * (p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ)) ≤
      K_ξ ^ 2 * Real.sqrt (S.trace * σ_ξ ^ 2 *
        (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ))) := by
    rw [show K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2 = K_ξ ^ 2 * Real.sqrt ((σ_ξ ^ 2 / δ ^ 2) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]; ring,
      mul_assoc (K_ξ ^ 2), ← Real.sqrt_mul (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (sq_nonneg K_ξ)
    rw [show (σ_ξ ^ 2 / δ ^ 2) ^ 2 *
        ((1 - δ) * ε * (p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ)) =
        (((1 - δ) * ε * ((p : ℝ) * σ_ξ ^ 2)) * σ_ξ ^ 2 *
          (t + Real.log (max 2 (p : ℝ)))) / (δ ^ 4 * (n : ℝ)) by field_simp [hδ0.ne']]
    calc _ ≤ ((δ * S.trace) * σ_ξ ^ 2 *
              (t + Real.log (max 2 (p : ℝ)))) / (δ ^ 4 * (n : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfilt_tr (sq_nonneg _)) (by positivity)) (by positivity)
      _ = S.trace * σ_ξ ^ 2 * (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ)) := by
          field_simp [hδ0.ne']
  have hnoise_split : (K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2) *
      max (max (Real.sqrt ((1 - δ) * ε * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)))
               (Real.sqrt ((1 - δ) * ε * t / (n : ℝ))))
          ((p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ) * Real.log (max 2 (n : ℝ))) ≤
      K_ξ ^ 2 * Real.sqrt (S.trace * σ_ξ ^ 2 *
        (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ))) +
      (K_ξ ^ 2 * σ_ξ ^ 2 * (p : ℝ) / δ ^ 2) * Real.log (max 2 (n : ℝ)) *
        ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ)) := by
    have hmax_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → max a b ≤ a + b := fun a b ha hb ↦
      max_le (by linarith) (by linarith)
    have ha_nn : 0 ≤ max (Real.sqrt ((1 - δ) * ε * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)))
        (Real.sqrt ((1 - δ) * ε * t / (n : ℝ))) := (Real.sqrt_nonneg _).trans (le_max_left _ _)
    have hb_nn : 0 ≤ (p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ) *
        Real.log (max 2 (n : ℝ)) := by
      have := Real.log_nonneg (one_le_two.trans (le_max_left _ (n : ℝ)))
      positivity
    calc _ ≤ (K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2) *
            (max _ _ + (p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ) *
              Real.log (max 2 (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (hmax_add _ _ ha_nn hb_nn) (by positivity)
      _ ≤ (K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2) *
            Real.sqrt ((1 - δ) * ε * (p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ)) +
          (K_ξ ^ 2 * σ_ξ ^ 2 * (p : ℝ) / δ ^ 2) * Real.log (max 2 (n : ℝ)) *
            ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hA12_le
            (by positivity : 0 ≤ K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2)
          linarith [show (K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2) *
              ((p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ) * Real.log (max 2 (n : ℝ))) =
            (K_ξ ^ 2 * σ_ξ ^ 2 * (p : ℝ) / δ ^ 2) * Real.log (max 2 (n : ℝ)) *
              ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ)) by ring]
      _ ≤ _ := add_le_add hnoise_var le_rfl
  have hcross_var : Real.sqrt ((1 - δ) * ε * σ_ξ ^ 2 * (S.trace + max 0 ((p : ℝ) - 2) * ‖S‖) *
      (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ))) ≤
      2 * Real.sqrt (S.trace * σ_ξ ^ 2 * (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ))) := by
    have hp_max : max 0 ((p : ℝ) - 2) ≤ (p : ℝ) := max_le (Nat.cast_nonneg p) (by linarith)
    have h1 : (1 - δ) * ε * σ_ξ ^ 2 * S.trace ≤ S.trace * σ_ξ ^ 2 := by
      have h1a : ε * σ_ξ ^ 2 ≤ δ * σ_ξ ^ 2 := hfilt_op.trans
        (mul_le_mul_of_nonneg_left hS_le_ξ hδ0.le)
      have h1b : (1 - δ) * (ε * σ_ξ ^ 2) ≤ σ_ξ ^ 2 := by
        calc (1 - δ) * (ε * σ_ξ ^ 2) ≤ 1 * (δ * σ_ξ ^ 2) :=
              mul_le_mul (by linarith) h1a (by positivity) zero_le_one
          _ ≤ 1 * σ_ξ ^ 2 := by nlinarith [sq_nonneg σ_ξ]
          _ = σ_ξ ^ 2 := one_mul _
      nlinarith
    have h2 : (1 - δ) * ε * σ_ξ ^ 2 * (max 0 ((p : ℝ) - 2) * ‖S‖) ≤ S.trace * σ_ξ ^ 2 := by
      calc (1 - δ) * ε * σ_ξ ^ 2 * (max 0 ((p : ℝ) - 2) * ‖S‖)
          ≤ (1 - δ) * ε * σ_ξ ^ 2 * ((p : ℝ) * σ_ξ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hp_max hS_le_ξ (norm_nonneg S) (Nat.cast_nonneg p)) (by positivity)
        _ = ((1 - δ) * ε * ((p : ℝ) * σ_ξ ^ 2)) * σ_ξ ^ 2 := by ring
        _ ≤ (δ * S.trace) * σ_ξ ^ 2 := mul_le_mul_of_nonneg_right hfilt_tr (sq_nonneg σ_ξ)
        _ ≤ S.trace * σ_ξ ^ 2 := by nlinarith [mul_nonneg htrS (sq_nonneg σ_ξ)]
    have hsum : (1 - δ) * ε * σ_ξ ^ 2 * (S.trace + max 0 ((p : ℝ) - 2) * ‖S‖) ≤
        4 * (S.trace * σ_ξ ^ 2) := by nlinarith [mul_nonneg htrS (sq_nonneg σ_ξ)]
    have hdiv : (1 - δ) * ε * σ_ξ ^ 2 * (S.trace + max 0 ((p : ℝ) - 2) * ‖S‖) *
        (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ)) ≤
        4 * (S.trace * σ_ξ ^ 2 * (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ))) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by
        calc _ ≤ 4 * (S.trace * σ_ξ ^ 2) * (t + Real.log (max 2 (p : ℝ))) :=
              mul_le_mul_of_nonneg_right hsum (by positivity)
          _ = _ := by ring) (by positivity)
    exact (Real.sqrt_le_sqrt hdiv).trans_eq
      (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]])
  set A_sig := K_X ^ 2 * ‖S‖ *
    max (max (Real.sqrt (effectiveRank S *
                Real.log (max 2 (effectiveRank S)) / (δ ^ 2 * (n : ℝ))))
             (Real.sqrt (t / (δ ^ 2 * (n : ℝ)))))
        (effectiveRank S * (t + Real.log (max 2 (effectiveRank S))) /
          (δ ^ 2 * (n : ℝ)) * Real.log (max 2 (n : ℝ)))
  have hAsig_nn : 0 ≤ A_sig :=
    mul_nonneg (mul_nonneg (sq_nonneg K_X) (norm_nonneg S))
      (((Real.sqrt_nonneg (t / (δ ^ 2 * (n : ℝ)))).trans (le_max_right _ _)).trans
        (le_max_left _ _))
  set A_var := Real.sqrt (S.trace * σ_ξ ^ 2 *
    (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ)))
  have hAvar_nn : 0 ≤ A_var := Real.sqrt_nonneg _
  have hlogn_nn : 0 ≤ Real.log (max 2 (n : ℝ)) :=
    Real.log_nonneg (one_le_two.trans (le_max_left _ _))
  have hKX : 0 ≤ K_X := (hX ⟨0, hn⟩).1.le
  have hKξ : 0 ≤ K_ξ := (hξ ⟨0, hn⟩).1.le
  set A_noi : ℝ := (K_ξ ^ 2 * σ_ξ ^ 2 / δ ^ 2) *
    max (max (Real.sqrt ((1 - δ) * ε * (p : ℝ) * Real.log (max 2 (p : ℝ)) / (n : ℝ)))
             (Real.sqrt ((1 - δ) * ε * t / (n : ℝ))))
        ((p : ℝ) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ) * Real.log (max 2 (n : ℝ)))
  set A_cr : ℝ := Real.sqrt ((1 - δ) * ε * σ_ξ ^ 2 * (S.trace + max 0 ((p : ℝ) - 2) * ‖S‖) *
    (t + Real.log (max 2 (p : ℝ))) / (δ ^ 3 * (n : ℝ)))
  set A_orl1 : ℝ := (K_ξ ^ 2 * σ_ξ ^ 2 * (p : ℝ) / δ ^ 2) * Real.log (max 2 (n : ℝ)) *
    ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ))
  set A_orl2 : ℝ := (K_X * K_ξ / δ ^ 2) * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * S.trace) *
    Real.log (max 2 (n : ℝ)) * ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ))
  set A_orl : ℝ := ((K_ξ ^ 2 * σ_ξ ^ 2 * (p : ℝ) +
      K_X * K_ξ * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * S.trace)) / δ ^ 2) *
    Real.log (max 2 (n : ℝ)) * ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ))
  have horl_nn : 0 ≤ A_orl := by dsimp only [A_orl]; positivity
  have horl_eq : A_orl1 + A_orl2 = A_orl := by dsimp only [A_orl1, A_orl2, A_orl]; ring
  have hkA : 0 ≤ K_ξ ^ 2 * A_var := mul_nonneg (sq_nonneg K_ξ) hAvar_nn
  have hrhs_lin : 2 * A_sig + 2 * A_var + 2 * (K_ξ ^ 2 * A_var) + 2 * A_orl =
      2 * (A_sig + (1 + K_ξ ^ 2) * A_var + A_orl) := by ring
  have hinner : A_sig + A_noi + A_cr + A_orl2 ≤
      2 * (A_sig + (1 + K_ξ ^ 2) * A_var + A_orl) := by
    linarith only [hAsig_nn, hnoise_split, hcross_var, horl_eq, horl_nn, hkA, hrhs_lin]
  have hmul_C : C * (A_sig + A_noi + A_cr + A_orl2) ≤
      2 * C * (A_sig + (1 + K_ξ ^ 2) * A_var + A_orl) :=
    (mul_le_mul_of_nonneg_left hinner hC_pos.le).trans_eq (by ring)
  linarith only [hω, hmul_C]

end MainContaminatedUpperBounds

end Papers.arxiv_2306_00752
