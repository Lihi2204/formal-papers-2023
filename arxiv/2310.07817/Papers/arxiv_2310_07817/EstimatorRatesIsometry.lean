module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satarupa Bhattacharjee, Bing Li, Lingzhou
   Xue, "Nonlinear global Fréchet regression for random objects via weak conditional
   expectation", arXiv:2310.07817, https://arxiv.org/abs/2310.07817, DOI:
   https://doi.org/10.1214/24-aos2457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_07817/README.md.
-/

public import Papers.arxiv_2310_07817.EstimatorRatesPeeling

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Unconditional $O_P(\alpha_n)$ Rates for Hilbert-Isometric Object Spaces

This module completes Section 5.2 Theorem 8 (`\label{thm:rate}`, `draft3.tex` lines 782–792) in
the Hilbert-isometric regime (covering Section 6 Scenarios 1, 3, and 4: univariate Wasserstein-2
distributions, correlation matrices, and graph Laplacians).

On any metric space $\Omega_Y$ admitting an isometry $\rho : \Omega_Y \to H$ into a real Hilbert
space with convex range, the empirical Tikhonov estimator achieves
$d_Y(\hat{f}_\oplus(x), f_\oplus(x)) = O_P(\alpha_n)$ directly from Hilbert-space projection
nonexpansiveness, $O_P(n^{-1/2})$ empirical mean and joint-product covariance operator tightness on
separable range subspaces (`WithLp 2 (K_M × K_H)`), and the vector-valued Tikhonov resolvent
perturbation bound under Mercer source smoothness, without assuming local Dudley entropy
(Assumption 12) or compactness of $\Omega_Y$.

## Main declarations

* `empFrechetEstimator_rate_linear_isometry_isTight`.

## Source correspondence

In `draft3.tex`:
* Section 5.2 Theorem 8 (`\label{thm:rate}`, lines 782–792) & Section 6:
  `empFrechetEstimator_rate_linear_isometry_isTight`.

## Formalization Notes

* Lemma 1(2) & Theorem 8 (`draft3.tex` lines 710, 782–792): requires fourth-moment integrability
  `hdiag2` and `hY4` together with two-sided Mercer source smoothness `hρ_smooth` for the
  $O_P(\alpha_n)$ convergence rate; line 792 prints $\alpha_n^{-1}$ where $\alpha_n$ is intended.
  See `README.md#formalization-notes`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2310_07817

/-! ### 1. Tightness and Spectral Helpers -/

section Helpers

private lemma isTightFamily_mul_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℕ → Ω → ℝ} (hF : IsTightFamily P atTop F) (hG : IsTightFamily P atTop G) :
    IsTightFamily P atTop (fun n ω ↦ F n ω * G n ω) := by
  intro δ hδ
  obtain ⟨M₁, hM₁, hev₁⟩ := hF (δ / 2) (by positivity)
  obtain ⟨M₂, hM₂, hev₂⟩ := hG (δ / 2) (by positivity)
  refine ⟨M₁ * M₂, mul_nonneg hM₁ hM₂, (hev₁.and hev₂).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
  have hsub : {ω | M₁ * M₂ < ‖F n ω * G n ω‖} ⊆
      {ω | M₁ < ‖F n ω‖} ∪ {ω | M₂ < ‖G n ω‖} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hmul : ‖F n ω * G n ω‖ ≤ M₁ * M₂ := by
      rw [norm_mul]; exact mul_le_mul hnot.1 hnot.2 (norm_nonneg _) hM₁
    exact not_lt_of_ge hmul hω
  calc P {ω | M₁ * M₂ < ‖F n ω * G n ω‖}
      ≤ P {ω | M₁ < ‖F n ω‖} + P {ω | M₂ < ‖G n ω‖} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hn₁ hn₂
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

private lemma inner_eigenvector_apply_iso {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] {T : M →L[ℝ] M} {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ}
    (heig : ∀ j, T (b j) = lam j • b j) (j : ℕ) (v : M) : ⟪b j, T v⟫_ℝ = lam j * b.repr v j := by
  have h2 : HasSum (fun i : ℕ ↦ ⟪b j, T (b.repr v i • b i)⟫_ℝ) ⟪b j, T v⟫_ℝ :=
    ((b.hasSum_repr v).mapL T).mapL (innerSL ℝ (b j))
  have hfun : (fun i : ℕ ↦ ⟪b j, T (b.repr v i • b i)⟫_ℝ) =
      fun i ↦ if i = j then lam j * b.repr v j else 0 := funext fun i ↦ by
    rw [T.map_smul, heig i, smul_smul, real_inner_smul_right]; split_ifs with hij
    · subst hij; rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    · rw [b.orthonormal.2 (Ne.symm hij), mul_zero]
  rw [hfun] at h2; exact h2.unique (hasSum_ite_eq j _)

private lemma exists_vector_source_vec_of_smooth {Ω Ω_X H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M Ω_X ℝ] {X_0 : Ω → Ω_X} {ρY : Ω → H} {P : Measure Ω}
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {β : ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hlam_sum : Summable (fun j ↦ lam j ^ 2))
    (heig : ∀ j, RKHS.centeredCovOp M X_0 P (b j) = lam j • b j)
    {R_XY : H →L[ℝ] M}
    (hsol : ∀ α : H, RKHS.centeredCovOp M X_0 P (R_XY α) =
      RKHS.centeredCrossCovOp M X_0 ρY P α)
    (hmem : ∀ α : H, R_XY α ∈
      (LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M)).topologicalClosure)
    {L_ρ : ℝ} (hLρ_nn : 0 ≤ L_ρ)
    (hρ_smooth : ∀ (j : ℕ) (α : H),
      |⟪b j, RKHS.centeredCrossCovOp M X_0 ρY P α⟫_ℝ| ≤ L_ρ * ‖α‖ * lam j ^ (2 + β))
    (α : H) :
    ∃ w : M, ‖w‖ ≤ (L_ρ * √(∑' j, lam j ^ 2)) * ‖α‖ ∧
      ∀ j : ℕ, b.repr (R_XY α) j = lam j ^ β * b.repr w j := by
  let C_lam : ℝ := √(∑' j : ℕ, lam j ^ 2)
  let c : ℕ → ℝ := fun j ↦ if lam j = 0 then 0 else b.repr (R_XY α) j / lam j ^ β
  have hc_abs : ∀ j, |c j| ≤ (L_ρ * ‖α‖) * lam j := fun j ↦ by
    by_cases h0 : lam j = 0
    · simp only [c, h0, ↓reduceIte, abs_zero, mul_zero, le_refl]
    · have hj : 0 < lam j := lt_of_le_of_ne (hlam j) (Ne.symm h0)
      have hjb : 0 < lam j ^ β := Real.rpow_pos_of_pos hj β
      have hmul : lam j * |b.repr (R_XY α) j| ≤ lam j * ((L_ρ * ‖α‖) * lam j ^ (1 + β)) := by
        calc lam j * |b.repr (R_XY α) j|
            = |⟪b j, RKHS.centeredCovOp M X_0 P (R_XY α)⟫_ℝ| := by
              rw [inner_eigenvector_apply_iso heig j (R_XY α), abs_mul, abs_of_pos hj]
          _ = |⟪b j, RKHS.centeredCrossCovOp M X_0 ρY P α⟫_ℝ| := by rw [hsol α]
          _ ≤ L_ρ * ‖α‖ * lam j ^ (2 + β) := hρ_smooth j α
          _ = lam j * ((L_ρ * ‖α‖) * lam j ^ (1 + β)) := by
              rw [show (2 + β : ℝ) = 1 + (1 + β) by ring, Real.rpow_add hj, Real.rpow_one]; ring
      simp only [c, h0, ↓reduceIte, abs_div, abs_of_pos hjb, div_le_iff₀ hjb]
      exact (le_of_mul_le_mul_left hmul hj).trans_eq (by
        rw [Real.rpow_add hj, Real.rpow_one]; ring)
  have hc_mem : Memℓp c 2 := (memℓp_gen_iff (by norm_num)).mpr <|
    (hlam_sum.mul_left ((L_ρ * ‖α‖) ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ by
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hc_abs j) 2
  let w : M := b.repr.symm ⟨c, hc_mem⟩
  have hrepr_eq : ∀ j, b.repr (R_XY α) j = lam j ^ β * b.repr w j := fun j ↦ by
    simp only [w, LinearIsometryEquiv.apply_symm_apply]
    by_cases h0 : lam j = 0
    · simp only [c, h0, ↓reduceIte, mul_zero]
      rw [b.repr_apply_apply]
      refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (abs_nonneg _))
      obtain ⟨_, ⟨u, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hmem α) η hη
      calc |⟪b j, R_XY α⟫_ℝ| = |⟪b j, R_XY α - RKHS.centeredCovOp M X_0 P u⟫_ℝ| := by
            rw [inner_sub_right, inner_eigenvector_apply_iso heig j u, h0, zero_mul, sub_zero]
        _ ≤ ‖b j‖ * ‖R_XY α - RKHS.centeredCovOp M X_0 P u‖ := abs_real_inner_le_norm _ _
        _ ≤ 0 + η := by
            rw [b.orthonormal.norm_eq_one j, one_mul, zero_add, ← dist_eq_norm]; exact hdist.le
    · simp only [c, h0, ↓reduceIte]
      exact (mul_div_cancel₀ _ (Real.rpow_pos_of_pos
        (lt_of_le_of_ne (hlam j) (Ne.symm h0)) β).ne').symm
  have hw_norm : ‖w‖ ≤ (L_ρ * C_lam) * ‖α‖ := by
    have hsq : ‖w‖ ^ 2 ≤ ((L_ρ * C_lam) * ‖α‖) ^ 2 := by
      have hparseval : ∑' j, (b.repr w j) ^ 2 = ‖w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner w w]
        exact tsum_congr fun j ↦ by rw [sq, b.repr_apply_apply, real_inner_comm]
      have hsum_w : Summable (fun j ↦ (b.repr w j) ^ 2) := by
        convert b.summable_inner_mul_inner w w with j
        rw [sq, b.repr_apply_apply, real_inner_comm]
      rw [← hparseval]
      refine (hsum_w.tsum_le_tsum (fun j ↦ ?_)
        (hlam_sum.mul_left ((L_ρ * ‖α‖) ^ 2))).trans_eq ?_
      · simp only [w, b.repr.apply_symm_apply]
        exact (sq_abs _).symm.trans_le
          ((pow_le_pow_left₀ (abs_nonneg _) (hc_abs j) 2).trans_eq (mul_pow _ _ 2))
      · rw [tsum_mul_left]
        have hC_sq : C_lam ^ 2 = ∑' j, lam j ^ 2 :=
          Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
        rw [← hC_sq]; ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  exact ⟨w, hw_norm, hrepr_eq⟩

private noncomputable def empVecCrossCovOp {Ω_X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [CompleteSpace M] [RKHS ℝ M Ω_X ℝ] {n : ℕ} (X_emp : Fin n → Ω_X) (Z_emp : Fin n → H) :
    H →L[ℝ] M :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ (empCenteredFeature M X_emp i) (Z_emp i)

private lemma empVecCrossCovOp_apply {Ω_X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [CompleteSpace M] [RKHS ℝ M Ω_X ℝ] {n : ℕ} (X_emp : Fin n → Ω_X) (Z_emp : Fin n → H)
    (α : H) :
    empVecCrossCovOp M X_emp Z_emp α =
      (n : ℝ)⁻¹ • ∑ i : Fin n, ⟪Z_emp i, α⟫_ℝ • empCenteredFeature M X_emp i := by
  simp [empVecCrossCovOp, InnerProductSpace.rankOne_apply]

private lemma empVecCrossCovOp_centered {Ω_X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [CompleteSpace M] [RKHS ℝ M Ω_X ℝ] {n : ℕ} (hn : 0 < n)
    (X_emp : Fin n → Ω_X) (Z_emp : Fin n → H) :
    empVecCrossCovOp M X_emp Z_emp =
      (n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ (empCenteredFeature M X_emp i)
        (Z_emp i - (n : ℝ)⁻¹ • ∑ j : Fin n, Z_emp j) := by
  ext α : 1
  rw [empVecCrossCovOp_apply]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.rankOne_apply,
    inner_sub_left, sub_smul, Finset.sum_sub_distrib]
  have hzero : ∑ i : Fin n, ⟪(n : ℝ)⁻¹ • ∑ j : Fin n, Z_emp j, α⟫_ℝ •
      empCenteredFeature M X_emp i = 0 := by
    rw [← Finset.smul_sum, sum_empCenteredFeature M hn X_emp, smul_zero]
  simp only [hzero, sub_zero]

private lemma empVecMean_isTight_aux {Ω Ω_X Ω_Y H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω_X] [PseudoMetricSpace Ω_Y]
    [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [mH : MeasurableSpace H] [bmH : BorelSpace H]
    {X_seq : ℕ → Ω → Ω_X} {Y_seq : ℕ → Ω → Ω_Y} {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y}
    (hXY_indep : iIndepFun (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P)
    (hXY_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ (X_seq i ω, Y_seq i ω))
      (fun ω ↦ (X_0 ω, Y_0 ω)) P P)
    {ρ : Ω_Y → H} (hρ : Isometry ρ) (hY2 : MemLp (fun ω ↦ ρ (Y_0 ω)) 2 P) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) •
      ((n : ℝ)⁻¹ • ∑ i : Fin n, ρ (Y_seq i ω) - ∫ ω', ρ (Y_0 ω') ∂P)) := by
  let ψ : Ω_X × Ω_Y → H := fun p ↦ ρ p.2
  have hψ_meas : Measurable ψ := hρ.continuous.measurable.comp measurable_snd
  let Z : ℕ → Ω → H := fun i ω ↦ ρ (Y_seq i ω)
  have hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j :=
    fun i j hij ↦ (hXY_indep.indepFun hij).comp hψ_meas hψ_meas
  have hident : ∀ i : ℕ, IdentDistrib (Z i) (Z 0) P P :=
    fun i ↦ ((hXY_ident i).trans (hXY_ident 0).symm).comp hψ_meas
  have hZ0_lp : MemLp (Z 0) 2 P := ((hXY_ident 0).symm.comp hψ_meas).memLp_snd hY2
  have hmean : ∫ ω', Z 0 ω' ∂P = ∫ ω', ρ (Y_0 ω') ∂P :=
    ((hXY_ident 0).comp hψ_meas).integral_eq
  refine (isTightFamily_sqrt_mul_empiricalMean_sub (Z := Z) hindep hident hZ0_lp).congr'
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_)
  dsimp only [Z]; rw [hmean]

private noncomputable def sepProdBlockCLM {M H : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K_M : Submodule ℝ M) (K_H : Submodule ℝ H) [CompleteSpace K_H] :
    (WithLp 2 (K_M × K_H) →L[ℝ] WithLp 2 (K_M × K_H)) →L[ℝ] (H →L[ℝ] M) :=
  let E := WithLp 2 (K_M × K_H)
  let in_H : K_H →L[ℝ] E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ K_M K_H).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ K_M K_H
  let out_M : E →L[ℝ] K_M :=
    ContinuousLinearMap.fst ℝ K_M K_H ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ K_M K_H).toContinuousLinearMap
  let leftMap : E →L[ℝ] M := K_M.subtypeL ∘L out_M
  let rightMap : H →L[ℝ] E := in_H ∘L K_H.orthogonalProjectionOnto
  have hleft_le : ∀ z : E, ‖leftMap z‖ ≤ ‖z‖ := fun z ↦ by
    change ‖((WithLp.ofLp z).1 : M)‖ ≤ ‖z‖
    exact WithLp.norm_fst_le K_M z
  have hright_le : ∀ α : H, ‖rightMap α‖ ≤ ‖α‖ := fun α ↦ by
    have hin_norm : ‖in_H (K_H.orthogonalProjectionOnto α)‖ =
        ‖K_H.orthogonalProjectionOnto α‖ := by
      have hsq : ‖in_H (K_H.orthogonalProjectionOnto α)‖ ^ 2 =
          ‖K_H.orthogonalProjectionOnto α‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [in_H]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hproj : ‖K_H.orthogonalProjectionOnto α‖ ≤ ‖α‖ := by
      have heq : ‖K_H.orthogonalProjectionOnto α‖ = ‖K_H.starProjection α‖ := by
        change ‖(K_H.orthogonalProjectionOnto α : H)‖ = _
        rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact heq.trans_le (K_H.norm_starProjection_apply_le α)
    exact hin_norm.trans_le hproj
  LinearMap.mkContinuous
    { toFun := fun T ↦ leftMap ∘L T ∘L rightMap
      map_add' := fun T₁ T₂ ↦ by ext α; simp
      map_smul' := fun c T ↦ by ext α; simp } 1 fun T ↦ by
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun α ↦ ?_
    change ‖leftMap (T (rightMap α))‖ ≤ ‖T‖ * ‖α‖
    exact (hleft_le _).trans ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hright_le α) (norm_nonneg T)))

private lemma sepProdBlockCLM_norm_le {M H : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K_M : Submodule ℝ M) (K_H : Submodule ℝ H) [CompleteSpace K_H] :
    ‖sepProdBlockCLM K_M K_H‖ ≤ 1 := by
  dsimp only [sepProdBlockCLM]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma sepProdBlockCLM_rankOne {M H : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K_M : Submodule ℝ M) (K_H : Submodule ℝ H) [CompleteSpace K_H]
    (a₁ a₂ : K_M) (b₁ b₂ : K_H) :
    sepProdBlockCLM K_M K_H
        (InnerProductSpace.rankOne ℝ (WithLp.toLp 2 (a₁, b₁)) (WithLp.toLp 2 (a₂, b₂))) =
      InnerProductSpace.rankOne ℝ (a₁ : M) (b₂ : H) := by
  ext α
  have h_inner : ⟪WithLp.toLp 2 (a₂, b₂), WithLp.toLp 2 (0, K_H.orthogonalProjectionOnto α)⟫_ℝ =
      ⟪(b₂ : H), α⟫_ℝ := by
    have h1 : ⟪WithLp.toLp 2 (a₂, b₂), WithLp.toLp 2 (0, K_H.orthogonalProjectionOnto α)⟫_ℝ =
        ⟪b₂, K_H.orthogonalProjectionOnto α⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      simp
    have h2 : ⟪(b₂ : H), α - K_H.starProjection α⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal b₂.2 (Submodule.sub_starProjection_mem_orthogonal α)
    rw [inner_sub_right] at h2
    have h3 : ⟪b₂, K_H.orthogonalProjectionOnto α⟫_ℝ = ⟪(b₂ : H), K_H.starProjection α⟫_ℝ := rfl
    linarith
  dsimp only [sepProdBlockCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  change (K_M.subtypeL ((WithLp.ofLp
      ((InnerProductSpace.rankOne ℝ (WithLp.toLp 2 (a₁, b₁)) (WithLp.toLp 2 (a₂, b₂)))
        (WithLp.toLp 2 (0, K_H.orthogonalProjectionOnto α)))).1)) = _
  rw [InnerProductSpace.rankOne_apply, h_inner, InnerProductSpace.rankOne_apply]
  rfl

private lemma sepProd_crossCov_isTight_aux
    {Ω Ω_X Ω_Y H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω_X] [PseudoMetricSpace Ω_Y] [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M Ω_X ℝ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K_M : Submodule ℝ M) [CompleteSpace K_M]
    [SecondCountableTopology K_M] [mKM : MeasurableSpace K_M] [bmKM : BorelSpace K_M]
    (K_H : Submodule ℝ H) [CompleteSpace K_H]
    [SecondCountableTopology K_H] [mKH : MeasurableSpace K_H] [bmKH : BorelSpace K_H]
    [mOp : MeasurableSpace (WithLp 2 (K_M × K_H) →L[ℝ] WithLp 2 (K_M × K_H))]
    [bmOp : BorelSpace (WithLp 2 (K_M × K_H) →L[ℝ] WithLp 2 (K_M × K_H))]
    {X_seq : ℕ → Ω → Ω_X} {Y_seq : ℕ → Ω → Ω_Y} {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y}
    (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hXY_indep : iIndepFun (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P)
    (hXY_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ (X_seq i ω, Y_seq i ω))
      (fun ω ↦ (X_0 ω, Y_0 ω)) P P)
    (hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P)
    (hdiag1 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1) P)
    (hker_cm : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X_0 ω) 1) P)
    {ρ : Ω_Y → H} (hρ : Isometry ρ) (hY4 : MemLp (fun ω ↦ ρ (Y_0 ω)) 4 P)
    (hKM0 : ∀ᵐ ω ∂P, RKHS.kerFun M (X_0 ω) 1 ∈ K_M)
    (hKM_seq : ∀ i : ℕ, ∀ᵐ ω ∂P, RKHS.kerFun M (X_seq i ω) 1 ∈ K_M)
    (hKH0 : ∀ᵐ ω ∂P, ρ (Y_0 ω) ∈ K_H)
    (hKH_seq : ∀ i : ℕ, ∀ᵐ ω ∂P, ρ (Y_seq i ω) ∈ K_H) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (empVecCrossCovOp M (fun i : Fin n ↦ X_seq i ω) (fun i : Fin n ↦ ρ (Y_seq i ω)) -
        RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ ρ (Y_0 ω')) P)) := by
  let E := WithLp 2 (K_M × K_H)
  let π_M : M →L[ℝ] K_M := K_M.orthogonalProjectionOnto
  let ι_M : K_M →L[ℝ] M := K_M.subtypeL
  let π_H : H →L[ℝ] K_H := K_H.orthogonalProjectionOnto
  let ι_H : K_H →L[ℝ] H := K_H.subtypeL
  let ψ_M : Ω_X → K_M := fun x ↦ π_M (RKHS.kerFun M x 1)
  let ψ_H : Ω_Y → K_H := fun y ↦ π_H (ρ y)
  let ψ : Ω_X × Ω_Y → E := fun p ↦ WithLp.toLp 2 (ψ_M p.1, ψ_H p.2)
  have hψM_meas : Measurable ψ_M :=
    (π_M.continuous.comp_stronglyMeasurable hker_meas).measurable
  have hψH_meas : Measurable ψ_H := (π_H.continuous.comp hρ.continuous).measurable
  have hψ_meas : Measurable ψ :=
    (WithLp.measurable_toLp 2 (K_M × K_H)).comp
      ((hψM_meas.comp measurable_fst).prodMk (hψH_meas.comp measurable_snd))
  let Φ : ℕ → Ω → E := fun i ω ↦ ψ (X_seq i ω, Y_seq i ω)
  let Φ_0 : Ω → E := fun ω ↦ ψ (X_0 ω, Y_0 ω)
  have hΦ_indep : Pairwise fun i j ↦ Φ i ⟂ᵢ[P] Φ j := fun i j hij ↦
    (hXY_indep.indepFun hij).comp hψ_meas hψ_meas
  have hΦ_ident : ∀ i : ℕ, IdentDistrib (Φ i) (Φ 0) P P := fun i ↦
    ((hXY_ident i).trans (hXY_ident 0).symm).comp hψ_meas
  have hΦ0_meas : AEStronglyMeasurable Φ_0 P :=
    (hψ_meas.comp_aemeasurable (hXY_ident 0).aemeasurable_snd).aestronglyMeasurable
  have hΦ_0_meas : AEStronglyMeasurable (Φ 0) P :=
    (hψ_meas.comp_aemeasurable (hXY_ident 0).aemeasurable_fst).aestronglyMeasurable
  have hΦ0_lp4 : MemLp (fun ω ↦ ‖Φ_0 ω‖ ^ 2) 2 P := by
    have hY4_int : Integrable (fun ω ↦ ‖ρ (Y_0 ω)‖ ^ 4) P :=
      hY4.integrable_norm_pow (by norm_num)
    have hdom : Integrable (fun ω ↦
        2 * RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2 + 2 * ‖ρ (Y_0 ω)‖ ^ 4) P :=
      (hdiag2.const_mul 2).add (hY4_int.const_mul 2)
    have h4 : Integrable (fun ω ↦ (‖Φ_0 ω‖ ^ 2) ^ 2) P := by
      refine hdom.mono' ((hΦ0_meas.norm.pow 2).pow 2) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hnorm_sq : ‖Φ_0 ω‖ ^ 2 = ‖ψ_M (X_0 ω)‖ ^ 2 + ‖ψ_H (Y_0 ω)‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 _
      have hM_le : ‖ψ_M (X_0 ω)‖ ≤ ‖RKHS.kerFun M (X_0 ω) 1‖ := by
        have heq : ‖ψ_M (X_0 ω)‖ = ‖K_M.starProjection (RKHS.kerFun M (X_0 ω) 1)‖ := by
          dsimp only [ψ_M, π_M]
          change ‖(K_M.orthogonalProjectionOnto (RKHS.kerFun M (X_0 ω) 1) : M)‖ = _
          rw [Submodule.coe_orthogonalProjectionOnto_apply]
        exact heq.trans_le (K_M.norm_starProjection_apply_le _)
      have hH_le : ‖ψ_H (Y_0 ω)‖ ≤ ‖ρ (Y_0 ω)‖ := by
        have heq : ‖ψ_H (Y_0 ω)‖ = ‖K_H.starProjection (ρ (Y_0 ω))‖ := by
          dsimp only [ψ_H, π_H]
          change ‖(K_H.orthogonalProjectionOnto (ρ (Y_0 ω)) : H)‖ = _
          rw [Submodule.coe_orthogonalProjectionOnto_apply]
        exact heq.trans_le (K_H.norm_starProjection_apply_le _)
      have hM_sq : ‖ψ_M (X_0 ω)‖ ^ 2 ≤ RKHS.kernel M (X_0 ω) (X_0 ω) 1 := by
        calc ‖ψ_M (X_0 ω)‖ ^ 2 ≤ ‖RKHS.kerFun M (X_0 ω) 1‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hM_le 2
          _ = RKHS.kernel M (X_0 ω) (X_0 ω) 1 := RKHS.norm_sq_kerFun_one M (X_0 ω)
      have hH_sq : ‖ψ_H (Y_0 ω)‖ ^ 2 ≤ ‖ρ (Y_0 ω)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hH_le 2
      have hsum_le : ‖Φ_0 ω‖ ^ 2 ≤ RKHS.kernel M (X_0 ω) (X_0 ω) 1 + ‖ρ (Y_0 ω)‖ ^ 2 := by
        linarith
      have ha : 0 ≤ RKHS.kernel M (X_0 ω) (X_0 ω) 1 := RKHS.kernel_diag_one_nonneg M (X_0 ω)
      have hb : 0 ≤ ‖ρ (Y_0 ω)‖ ^ 2 := sq_nonneg _
      have hsq_le : (‖Φ_0 ω‖ ^ 2) ^ 2 ≤ (RKHS.kernel M (X_0 ω) (X_0 ω) 1 + ‖ρ (Y_0 ω)‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hsum_le 2
      nlinarith [sq_nonneg (RKHS.kernel M (X_0 ω) (X_0 ω) 1 - ‖ρ (Y_0 ω)‖ ^ 2)]
    exact (memLp_two_iff_integrable_sq_norm (hΦ0_meas.norm.pow 2)).mpr
      (by simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using h4)
  have hΦ_0_lp4 : MemLp (fun ω ↦ ‖Φ 0 ω‖ ^ 2) 2 P :=
    ((hXY_ident 0).symm.comp ((continuous_norm.pow 2).measurable.comp hψ_meas)).memLp_snd hΦ0_lp4
  have htight_E := isTightFamily_sqrt_mul_centeredEmpiricalCov_sub (Φ := Φ) hΦ_indep hΦ_ident
    hΦ_0_meas hΦ_0_lp4
  have hcov_Φ_eq : ∫ ω', InnerProductSpace.rankOne ℝ (Φ 0 ω' - ∫ ω'', Φ 0 ω'' ∂P)
        (Φ 0 ω' - ∫ ω'', Φ 0 ω'' ∂P) ∂P =
      ∫ ω', InnerProductSpace.rankOne ℝ (Φ_0 ω' - ∫ ω'', Φ_0 ω'' ∂P)
        (Φ_0 ω' - ∫ ω'', Φ_0 ω'' ∂P) ∂P := by
    have hmean_eq : ∫ ω'', Φ 0 ω'' ∂P = ∫ ω'', Φ_0 ω'' ∂P :=
      ((hXY_ident 0).comp hψ_meas).integral_eq
    rw [hmean_eq]
    have hrank_cont : Continuous (fun z : E ↦ InnerProductSpace.rankOne ℝ
        (z - ∫ ω'', Φ_0 ω'' ∂P) (z - ∫ ω'', Φ_0 ω'' ∂P)) :=
      ((InnerProductSpace.rankOne ℝ (E := E) (F := E)).continuous.clm_apply continuous_id).comp
        (continuous_id.sub continuous_const)
    exact ((hXY_ident 0).comp (hrank_cont.measurable.comp hψ_meas)).integral_eq
  let blockCLM := sepProdBlockCLM K_M K_H
  have hΦ0_lp2 : MemLp Φ_0 2 P := by
    refine (memLp_two_iff_integrable_sq_norm hΦ0_meas).mpr ?_
    have h4 : Integrable (fun ω ↦ (‖Φ_0 ω‖ ^ 2) ^ 2) P := by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hΦ0_lp4.norm.integrable_sq
    refine (h4.add (integrable_const (1 : ℝ))).mono' (hΦ0_meas.norm.pow 2)
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply, Pi.pow_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖Φ_0 ω‖ ^ 2 - 1)]
  have hΦ0_int : Integrable Φ_0 P := hΦ0_lp2.integrable one_le_two
  have hker_int : Integrable (fun ω ↦ RKHS.kerFun M (X_0 ω) 1) P :=
    RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hker_cm hdiag1
  have hY_lp2 : MemLp (fun ω ↦ ρ (Y_0 ω)) 2 P := hY4.mono_exponent (by norm_num)
  have hY_int : Integrable (fun ω ↦ ρ (Y_0 ω)) P := hY_lp2.integrable one_le_two
  have hcross_rho : Integrable (fun ω ↦ √(RKHS.kernel M (X_0 ω) (X_0 ω) 1) * ‖ρ (Y_0 ω)‖) P := by
    have hk2 : MemLp (fun ω ↦ √(RKHS.kernel M (X_0 ω) (X_0 ω) 1)) 2 P :=
      (memLp_two_iff_integrable_sq_norm (hker_cm.norm.congr (Eventually.of_forall fun ω ↦
        RKHS.norm_kerFun_one M (X_0 ω)))).mpr (hdiag1.congr (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (RKHS.kernel_diag_one_nonneg M (X_0 ω))]))
    exact hk2.integrable_mul hY_lp2.norm
  have hcc_pop_int : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P)
      (ρ (Y_0 ω) - ∫ ω', ρ (Y_0 ω') ∂P)) P :=
    RKHS.integrable_rankOne_kerFun_centered_cross M hker_cm hdiag1 hcross_rho hY_int
  have hrank_Φ0 : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (Φ_0 ω - ∫ ω', Φ_0 ω' ∂P) (Φ_0 ω - ∫ ω', Φ_0 ω' ∂P)) P := by
    have hdiff_lp2 : MemLp (fun ω ↦ Φ_0 ω - ∫ ω', Φ_0 ω' ∂P) 2 P :=
      hΦ0_lp2.sub (memLp_const _)
    exact (hdiff_lp2.norm.integrable_sq).mono'
      (aestronglyMeasurable_rankOne_self (hΦ0_meas.sub aestronglyMeasurable_const))
      (Eventually.of_forall fun ω ↦ by rw [InnerProductSpace.norm_rankOne, ← sq])
  have hmean_Φ0 : ∫ ω', Φ_0 ω' ∂P =
      WithLp.toLp 2 (π_M (RKHS.featureMean M X_0 P), π_H (∫ ω', ρ (Y_0 ω') ∂P)) := by
    let eqv := WithLp.prodContinuousLinearEquiv 2 ℝ K_M K_H
    apply eqv.injective
    apply Prod.ext
    · have h1 : ContinuousLinearMap.fst ℝ K_M K_H (eqv (∫ ω', Φ_0 ω' ∂P)) =
          ∫ ω', π_M (RKHS.kerFun M (X_0 ω') 1) ∂P := by
        change (ContinuousLinearMap.fst ℝ K_M K_H ∘L eqv.toContinuousLinearMap)
            (∫ ω', Φ_0 ω' ∂P) = _
        rw [← ContinuousLinearMap.integral_comp_comm _ hΦ0_int]
        rfl
      rw [show (eqv (∫ ω', Φ_0 ω' ∂P)).1 =
        ContinuousLinearMap.fst ℝ K_M K_H (eqv (∫ ω', Φ_0 ω' ∂P)) from rfl]
      rw [h1, π_M.integral_comp_comm hker_int, RKHS.featureMean_def]
      rfl
    · have h2 : ContinuousLinearMap.snd ℝ K_M K_H (eqv (∫ ω', Φ_0 ω' ∂P)) =
          ∫ ω', π_H (ρ (Y_0 ω')) ∂P := by
        change (ContinuousLinearMap.snd ℝ K_M K_H ∘L eqv.toContinuousLinearMap)
            (∫ ω', Φ_0 ω' ∂P) = _
        rw [← ContinuousLinearMap.integral_comp_comm _ hΦ0_int]
        rfl
      rw [show (eqv (∫ ω', Φ_0 ω' ∂P)).2 =
        ContinuousLinearMap.snd ℝ K_M K_H (eqv (∫ ω', Φ_0 ω' ∂P)) from rfl]
      rw [h2, π_H.integral_comp_comm hY_int]
      rfl
  have hKM_mean : (π_M (RKHS.featureMean M X_0 P) : M) = RKHS.featureMean M X_0 P := by
    have hae : (fun ω ↦ (ι_M.comp π_M) (RKHS.kerFun M (X_0 ω) 1)) =ᵐ[P]
        fun ω ↦ RKHS.kerFun M (X_0 ω) 1 := by
      filter_upwards [hKM0] with ω hω
      exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hω⟩)
    change (ι_M.comp π_M) (RKHS.featureMean M X_0 P) = RKHS.featureMean M X_0 P
    rw [RKHS.featureMean_def, ← (ι_M.comp π_M).integral_comp_comm hker_int,
      integral_congr_ae hae]
  have hKH_mean : (π_H (∫ ω', ρ (Y_0 ω') ∂P) : H) = ∫ ω', ρ (Y_0 ω') ∂P := by
    have hae : (fun ω ↦ (ι_H.comp π_H) (ρ (Y_0 ω))) =ᵐ[P] fun ω ↦ ρ (Y_0 ω) := by
      filter_upwards [hKH0] with ω hω
      exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hω⟩)
    change (ι_H.comp π_H) (∫ ω', ρ (Y_0 ω') ∂P) = ∫ ω', ρ (Y_0 ω') ∂P
    rw [← (ι_H.comp π_H).integral_comp_comm hY_int, integral_congr_ae hae]
  have hblock_pop : blockCLM (∫ ω', InnerProductSpace.rankOne ℝ
      (Φ_0 ω' - ∫ ω'', Φ_0 ω'' ∂P) (Φ_0 ω' - ∫ ω'', Φ_0 ω'' ∂P) ∂P) =
      RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ ρ (Y_0 ω')) P := by
    rw [← blockCLM.integral_comp_comm hrank_Φ0, RKHS.centeredCrossCovOp_def]
    refine integral_congr_ae ?_
    filter_upwards [hKM0, hKH0] with ω hωM hωH
    have hdiff_eq : Φ_0 ω - ∫ ω'', Φ_0 ω'' ∂P =
        WithLp.toLp 2 (π_M (RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P),
          π_H (ρ (Y_0 ω) - ∫ ω', ρ (Y_0 ω') ∂P)) := by
      rw [hmean_Φ0]
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ K_M K_H).injective
      apply Prod.ext <;> simp [Φ_0, ψ, ψ_M, ψ_H, map_sub]
    rw [hdiff_eq, sepProdBlockCLM_rankOne]
    have h1 : (π_M (RKHS.kerFun M (X_0 ω) 1) : M) = RKHS.kerFun M (X_0 ω) 1 :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hωM⟩)
    have h2 : (π_H (ρ (Y_0 ω)) : H) = ρ (Y_0 ω) :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hωH⟩)
    have hM_eq : (π_M (RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P) : M) =
        RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P := by
      rw [map_sub, Submodule.coe_sub, h1, hKM_mean]
    have hH_eq : (π_H (ρ (Y_0 ω) - ∫ ω', ρ (Y_0 ω') ∂P) : H) =
        ρ (Y_0 ω) - ∫ ω', ρ (Y_0 ω') ∂P := by
      rw [map_sub, Submodule.coe_sub, h2, hKH_mean]
    rw [hM_eq, hH_eq]
  have hblock_0 : blockCLM (∫ ω', InnerProductSpace.rankOne ℝ
      (Φ 0 ω' - ∫ ω'', Φ 0 ω'' ∂P) (Φ 0 ω' - ∫ ω'', Φ 0 ω'' ∂P) ∂P) =
      RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ ρ (Y_0 ω')) P := by
    rw [hcov_Φ_eq, hblock_pop]
  refine htight_E.of_norm_le_mul (C := 1) zero_le_one
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
  have hM_all : ∀ᵐ ω ∂P, ∀ i : Fin n, RKHS.kerFun M (X_seq i ω) 1 ∈ K_M :=
    ae_all_iff.mpr fun i ↦ hKM_seq i
  have hH_all : ∀ᵐ ω ∂P, ∀ i : Fin n, ρ (Y_seq i ω) ∈ K_H :=
    ae_all_iff.mpr fun i ↦ hKH_seq i
  filter_upwards [hM_all, hH_all] with ω hωM hωH
  let X_emp := fun i : Fin n ↦ X_seq i ω
  let Y_emp := fun i : Fin n ↦ ρ (Y_seq i ω)
  have hblock_emp : blockCLM ((n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ
      (Φ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, Φ j ω)
      (Φ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, Φ j ω)) =
      empVecCrossCovOp M X_emp Y_emp := by
    rw [empVecCrossCovOp_centered M hn_pos X_emp Y_emp, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiff_i : Φ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, Φ j ω =
        WithLp.toLp 2 (π_M (empCenteredFeature M X_emp i),
          π_H (Y_emp i - (n : ℝ)⁻¹ • ∑ j : Fin n, Y_emp j)) := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ K_M K_H).injective
      apply Prod.ext <;> simp [Φ, ψ, ψ_M, ψ_H, X_emp, Y_emp, empCenteredFeature_def,
        empFeatureMean_def, map_sub, map_smul, map_sum, Prod.fst_sum, Prod.snd_sum]
    rw [hdiff_i, sepProdBlockCLM_rankOne]
    have hM_mean : ((n : ℝ)⁻¹ • ∑ j : Fin n, RKHS.kerFun M (X_emp j) 1) ∈ K_M :=
      K_M.smul_mem _ (K_M.sum_mem fun j _ ↦ hωM j)
    have hH_mean : ((n : ℝ)⁻¹ • ∑ j : Fin n, Y_emp j) ∈ K_H :=
      K_H.smul_mem _ (K_H.sum_mem fun j _ ↦ hωH j)
    have hM_mem : empCenteredFeature M X_emp i ∈ K_M := by
      rw [empCenteredFeature_def]
      exact K_M.sub_mem (hωM i) (by simpa [empFeatureMean_def, X_emp] using hM_mean)
    have hH_mem : Y_emp i - (n : ℝ)⁻¹ • ∑ j : Fin n, Y_emp j ∈ K_H :=
      K_H.sub_mem (hωH i) hH_mean
    have hM_sub : (π_M (empCenteredFeature M X_emp i) : M) = empCenteredFeature M X_emp i :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hM_mem⟩)
    have hH_sub : (π_H (Y_emp i - (n : ℝ)⁻¹ • ∑ j : Fin n, Y_emp j) : H) =
        Y_emp i - (n : ℝ)⁻¹ • ∑ j : Fin n, Y_emp j :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hH_mem⟩)
    rw [hM_sub, hH_sub]
  have hS_eq : √(n : ℝ) • (empVecCrossCovOp M X_emp Y_emp -
        RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ ρ (Y_0 ω')) P) =
      blockCLM (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.rankOne ℝ
          (Φ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, Φ j ω)
          (Φ i ω - (n : ℝ)⁻¹ • ∑ j : Fin n, Φ j ω) -
        ∫ ω', InnerProductSpace.rankOne ℝ
          (Φ 0 ω' - ∫ ω'', Φ 0 ω'' ∂P) (Φ 0 ω' - ∫ ω'', Φ 0 ω'' ∂P) ∂P)) := by
    rw [map_smul, map_sub, hblock_emp, hblock_0]
  rw [hS_eq, one_mul]
  exact (blockCLM.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (sepProdBlockCLM_norm_le K_M K_H))

end Helpers

/-! ### 2. Unconditional $O_P(\alpha_n)$ Rate for Hilbert-Isometric Spaces -/

section IsometryTheorem

private lemma empFrechetEstimator_rate_linear_isometry_isTight_aux
    {Ω Ω_X Ω_Y H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω_X] [MetricSpace Ω_Y] [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M Ω_X ℝ]
    [mH : MeasurableSpace H] [bmH : BorelSpace H]
    {X_seq : ℕ → Ω → Ω_X} {Y_seq : ℕ → Ω → Ω_Y} {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y}
    (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hXY_indep : iIndepFun (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P)
    (hXY_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ (X_seq i ω, Y_seq i ω))
      (fun ω ↦ (X_0 ω, Y_0 ω)) P P)
    (hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P)
    {ρ : Ω_Y → H} (hρ : Isometry ρ) (hY4 : MemLp (fun ω ↦ ρ (Y_0 ω)) 4 P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X_0 P))
    (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M))
    {R_XY : H →L[ℝ] M}
    (hsol : ∀ α : H, RKHS.centeredCovOp M X_0 P (R_XY α) =
      RKHS.centeredCrossCovOp M X_0 (fun ω ↦ ρ (Y_0 ω)) P α)
    (hmem : ∀ α : H, R_XY α ∈
      (LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M)).topologicalClosure)
    (hconv : Convex ℝ (Set.range ρ))
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hlam : ∀ j : ℕ, 0 ≤ lam j)
    (hlam_sum : Summable (fun j ↦ lam j ^ 2))
    (heig : ∀ j : ℕ, RKHS.centeredCovOp M X_0 P (b j) = lam j • b j)
    {L_ρ : ℝ} (hLρ_nn : 0 ≤ L_ρ)
    (hρ_smooth : ∀ (j : ℕ) (α : H),
      |⟪b j, RKHS.centeredCrossCovOp M X_0 (fun ω ↦ ρ (Y_0 ω)) P α⟫_ℝ| ≤
        L_ρ * ‖α‖ * lam j ^ (2 + β))
    {ε : ℕ → ℝ} (hε : ∀ n : ℕ, 0 < ε n)
    (hα_tend : Tendsto (tikhonovRate β ε) atTop (𝓝 0))
    (x : Ω_X) {f_x : Ω_Y}
    (hf_x : IsWeakCondFrechetMeanAt M X_0 Y_0 P hself hran x f_x)
    {f_hat : ℕ → Ω → Ω_Y}
    (hf_min : ∀ n : ℕ, ∀ᵐ ω ∂P,
      IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ Y_seq i ω) (hε n) x) Set.univ (f_hat n ω)) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦
      (tikhonovRate β ε n)⁻¹ * dist (f_hat n ω) f_x) := by
  have hX_id : ∀ i, IdentDistrib (X_seq i) X_0 P P := fun i ↦ (hXY_ident i).comp measurable_fst
  have hX0_aem : AEMeasurable X_0 P := (hX_id 0).aemeasurable_snd
  have hdiag1 := integrable_kernel_diag_of_sq M hker_meas hX0_aem hdiag2
  have hker_cm := hker_meas.aestronglyMeasurable.comp_aemeasurable hX0_aem
  have hker_int := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hker_cm hdiag1
  have hA_pos := RKHS.isPositive_centeredCovOp M
    (RKHS.integrable_rankOne_kerFun_centered_self M hker_cm hdiag1)
  have hY2 : MemLp (fun ω ↦ ρ (Y_0 ω)) 2 P := hY4.mono_exponent (by norm_num)
  have hcross₀ : Integrable (fun ω ↦ √(RKHS.kernel M (X_0 ω) (X_0 ω) 1) *
      dist (Y_0 ω) f_x ^ 2) P := by
    have hk2 : MemLp (fun ω ↦ √(RKHS.kernel M (X_0 ω) (X_0 ω) 1)) 2 P :=
      (memLp_two_iff_integrable_sq_norm (hker_cm.norm.congr (Eventually.of_forall fun ω ↦
        RKHS.norm_kerFun_one M (X_0 ω)))).mpr (hdiag1.congr (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (RKHS.kernel_diag_one_nonneg M (X_0 ω))]))
    have hsub_lp : MemLp (fun ω ↦ ρ (Y_0 ω) - ρ f_x) 4 P := hY4.sub (memLp_const (ρ f_x))
    have hd_sm : AEStronglyMeasurable (fun ω ↦ dist (Y_0 ω) f_x ^ 2) P :=
      (hsub_lp.aestronglyMeasurable.norm.pow 2).congr (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.pow_apply]; rw [← hρ.dist_eq (Y_0 ω) f_x, dist_eq_norm])
    have hd4 : Integrable (fun ω ↦ ‖dist (Y_0 ω) f_x ^ 2‖ ^ 2) P :=
      (hsub_lp.integrable_norm_pow (by norm_num)).congr (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), ← hρ.dist_eq (Y_0 ω) f_x, dist_eq_norm]
        ring)
    have hd2 : MemLp (fun ω ↦ dist (Y_0 ω) f_x ^ 2) 2 P :=
      (memLp_two_iff_integrable_sq_norm hd_sm).mpr hd4
    exact hk2.integrable_mul hd2
  -- Tightness of empirical feature mean, centered covariance, `ρ ∘ Y` mean, and cross-covariance:
  have hT_feat := empFeatureMean_norm_sub_isTight M hker_meas
    (hXY_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)) hX_id hdiag1
  have hT_cov := empCenteredCovOp_opNorm_sub_isTight M hker_meas
    (hXY_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)) hX_id hdiag2
  have hT_Y := empVecMean_isTight_aux hXY_indep hXY_ident hρ hY2
  obtain ⟨s_M, hsM_sep, hsM_ae⟩ := hker_cm.isSeparable_ae_range
  let K_M : Submodule ℝ M := (Submodule.span ℝ s_M).topologicalClosure
  have hKM_closed : IsClosed (K_M : Set M) := Submodule.isClosed_topologicalClosure _
  have : TopologicalSpace.SeparableSpace K_M := hsM_sep.span.closure.separableSpace
  have : SecondCountableTopology K_M := UniformSpace.secondCountable_of_separable K_M
  have : CompleteSpace K_M := hKM_closed.completeSpace_coe
  obtain ⟨s_H, hsH_sep, hsH_ae⟩ := hY4.aestronglyMeasurable.isSeparable_ae_range
  let K_H : Submodule ℝ H := (Submodule.span ℝ s_H).topologicalClosure
  have hKH_closed : IsClosed (K_H : Set H) := Submodule.isClosed_topologicalClosure _
  have : TopologicalSpace.SeparableSpace K_H := hsH_sep.span.closure.separableSpace
  have : SecondCountableTopology K_H := UniformSpace.secondCountable_of_separable K_H
  have : CompleteSpace K_H := hKH_closed.completeSpace_coe
  have hKM0 : ∀ᵐ ω ∂P, RKHS.kerFun M (X_0 ω) 1 ∈ K_M :=
    hsM_ae.mono fun ω hω ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span hω)
  have hKH0 : ∀ᵐ ω ∂P, ρ (Y_0 ω) ∈ K_H :=
    hsH_ae.mono fun ω hω ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span hω)
  have hKM_seq : ∀ i : ℕ, ∀ᵐ ω ∂P, RKHS.kerFun M (X_seq i ω) 1 ∈ K_M := fun i ↦ by
    let S_M : Set (Ω_X × Ω_Y) := Prod.fst ⁻¹' ((fun x ↦ RKHS.kerFun M x 1) ⁻¹' (K_M : Set M))
    let mM₀ : MeasurableSpace M := borel M
    have : BorelSpace M := ⟨rfl⟩
    have hS_M : MeasurableSet S_M :=
      measurable_fst (hker_meas.measurable (hKM_closed.measurableSet))
    exact (hXY_ident i).symm.ae_mem_snd hS_M hKM0
  have hKH_seq : ∀ i : ℕ, ∀ᵐ ω ∂P, ρ (Y_seq i ω) ∈ K_H := fun i ↦ by
    let S_H : Set (Ω_X × Ω_Y) := Prod.snd ⁻¹' (ρ ⁻¹' (K_H : Set H))
    have hS_H : MeasurableSet S_H :=
      measurable_snd (hKH_closed.preimage hρ.continuous).measurableSet
    exact (hXY_ident i).symm.ae_mem_snd hS_H hKH0
  have hT_cross := sepProd_crossCov_isTight_aux M K_M (mKM := borel K_M)
    (bmKM := @BorelSpace.mk K_M _ (borel K_M) rfl) K_H (mKH := borel K_H)
    (bmKH := @BorelSpace.mk K_H _ (borel K_H) rfl) (mOp := borel _)
    (bmOp := @BorelSpace.mk _ _ (borel _) rfl)
    hker_meas hXY_indep hXY_ident hdiag2 hdiag1 hker_cm hρ hY4 hKM0 hKM_seq hKH0 hKH_seq
  -- Eventual `ε n ≤ 1` from `tikhonovRate β ε → 0`:
  have hε_le : ∀ᶠ n in atTop, ε n ≤ 1 := by
    refine (hα_tend.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_
    rw [tikhonovRate_def] at hn
    have hnn : 0 ≤ (ε n)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (inv_nonneg.mpr (hε n).le) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    by_contra! hgt; linarith [Real.one_le_rpow hgt.le hβ0.le]
  let C_w : ℝ := L_ρ * √(∑' j : ℕ, lam j ^ 2)
  have hCw_nn : 0 ≤ C_w := mul_nonneg hLρ_nn (Real.sqrt_nonneg _)
  let v_pop : M := RKHS.kerFun M x 1 - RKHS.featureMean M X_0 P
  let m_pop : H := weakCondExpAt R_XY X_0 (fun ω' ↦ ρ (Y_0 ω')) P x
  let T_emp : ℕ → Ω → H →L[ℝ] M := fun n ω ↦
    (ContinuousLinearMap.posAddSmulEquiv
      (empCenteredCovOp M (fun i : Fin n ↦ X_seq i ω))
      (isPositive_empCenteredCovOp M (fun i : Fin n ↦ X_seq i ω))
      (hε n)).symm.toContinuousLinearMap ∘L
      empVecCrossCovOp M (fun i : Fin n ↦ X_seq i ω) (fun i : Fin n ↦ ρ (Y_seq i ω))
  let m_emp : ℕ → Ω → H := fun n ω ↦ ∑ i : Fin n,
    empTikhonovWeights M (fun j : Fin n ↦ X_seq j ω) (hε n) x i • ρ (Y_seq i ω)
  have hT_diff_tight : IsTightFamily P atTop
      (fun (n : ℕ) ω ↦ (tikhonovRate β ε n)⁻¹ * ‖T_emp n ω - R_XY‖) := by
    have hT_cross_n := (isTightFamily_norm_iff P atTop _).mpr hT_cross
    have hT_cov_n := (isTightFamily_norm_iff P atTop _).mpr hT_cov
    have hsum_tight := (hT_cross_n.add (hT_cov_n.const_smul ‖R_XY‖)).add
      (isTightFamily_const (μ := P) atTop (Y := fun _ ↦ C_w) aemeasurable_const)
    refine hsum_tight.of_norm_le_mul (C := 1) zero_le_one
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ Eventually.of_forall fun ω ↦ ?_)
    have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
    have hεn : 0 < ε n := hε n
    have hα_pos : 0 < tikhonovRate β ε n := by rw [tikhonovRate_def]; positivity
    have hinv_eps_sqrt_le : (tikhonovRate β ε n)⁻¹ * (ε n)⁻¹ ≤ √(n : ℝ) := by
      have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * √(n : ℝ) = 1 := by
        rw [Real.rpow_neg hnR.le, ← Real.sqrt_eq_rpow]
        exact inv_mul_cancel₀ hsqrt_pos.ne'
      have hprod : (ε n)⁻¹ ≤ tikhonovRate β ε n * √(n : ℝ) := by
        rw [tikhonovRate_def, add_mul, mul_assoc, h1, mul_one]
        exact le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hεn.le β) hsqrt_pos.le)
      rw [inv_mul_le_iff₀ hα_pos]
      linarith [mul_comm (tikhonovRate β ε n) (√(n : ℝ))]
    have hinv_pow_le : (tikhonovRate β ε n)⁻¹ * ε n ^ β ≤ 1 := by
      rw [inv_mul_le_iff₀ hα_pos, mul_one, tikhonovRate_def]
      exact le_add_of_nonneg_right (by positivity)
    let X_emp := fun i : Fin n ↦ X_seq i ω
    let Y_emp := fun i : Fin n ↦ ρ (Y_seq i ω)
    have hT_op : ‖T_emp n ω - R_XY‖ ≤
        (ε n)⁻¹ * ‖empVecCrossCovOp M X_emp Y_emp -
            RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ ρ (Y_0 ω')) P‖ +
          (ε n)⁻¹ * ‖empCenteredCovOp M X_emp - RKHS.centeredCovOp M X_0 P‖ * ‖R_XY‖ +
          ε n ^ β * C_w := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun α ↦ ?_
      obtain ⟨w_α, hw_norm, hw_repr⟩ := exists_vector_source_vec_of_smooth M hlam hlam_sum heig
        hsol hmem hLρ_nn hρ_smooth α
      have hbase := ContinuousLinearMap.norm_posAddSmulEquiv_symm_sub_le b hA_pos
        (isPositive_empCenteredCovOp M X_emp) hlam heig hεn hβ0 hβ1 hw_repr
        (empVecCrossCovOp M X_emp Y_emp α)
      have h1 : ‖empVecCrossCovOp M X_emp Y_emp α -
            RKHS.centeredCovOp M X_0 P (R_XY α)‖ ≤
          ‖empVecCrossCovOp M X_emp Y_emp -
            RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ ρ (Y_0 ω')) P‖ * ‖α‖ := by
        rw [hsol α]
        exact ContinuousLinearMap.le_opNorm
          (empVecCrossCovOp M X_emp Y_emp -
            RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ ρ (Y_0 ω')) P) α
      have h2 : ‖R_XY α‖ ≤ ‖R_XY‖ * ‖α‖ := R_XY.le_opNorm α
      refine hbase.trans ?_
      calc (ε n)⁻¹ * ‖empVecCrossCovOp M X_emp Y_emp α -
              RKHS.centeredCovOp M X_0 P (R_XY α)‖ +
            (ε n)⁻¹ * ‖empCenteredCovOp M X_emp - RKHS.centeredCovOp M X_0 P‖ * ‖R_XY α‖ +
            ε n ^ β * ‖w_α‖
          ≤ (ε n)⁻¹ * (‖empVecCrossCovOp M X_emp Y_emp -
                RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ ρ (Y_0 ω')) P‖ * ‖α‖) +
              (ε n)⁻¹ * ‖empCenteredCovOp M X_emp - RKHS.centeredCovOp M X_0 P‖ *
                (‖R_XY‖ * ‖α‖) +
              ε n ^ β * (C_w * ‖α‖) := by
            refine add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hεn.le))
              (mul_le_mul_of_nonneg_left h2 (by positivity)))
              (mul_le_mul_of_nonneg_left hw_norm (Real.rpow_nonneg hεn.le β))
        _ = _ := by ring
    have hmul := mul_le_mul_of_nonneg_left hT_op (inv_nonneg.mpr hα_pos.le)
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hα_pos.le) (norm_nonneg _))]
    have hT_calc :
        (tikhonovRate β ε n)⁻¹ * ‖T_emp n ω - R_XY‖ ≤
          (‖√(n : ℝ) • (empVecCrossCovOp M X_emp Y_emp -
              RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ ρ (Y_0 ω')) P)‖ +
            ‖R_XY‖ • ‖√(n : ℝ) • (empCenteredCovOp M X_emp - RKHS.centeredCovOp M X_0 P)‖) +
            C_w := by
      rw [smul_eq_mul, norm_smul, norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
      calc (tikhonovRate β ε n)⁻¹ * ‖T_emp n ω - R_XY‖
          ≤ (tikhonovRate β ε n)⁻¹ * (ε n)⁻¹ * ‖empVecCrossCovOp M X_emp Y_emp -
                RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ ρ (Y_0 ω')) P‖ +
              (tikhonovRate β ε n)⁻¹ * (ε n)⁻¹ *
                ‖empCenteredCovOp M X_emp - RKHS.centeredCovOp M X_0 P‖ * ‖R_XY‖ +
              (tikhonovRate β ε n)⁻¹ * ε n ^ β * C_w := by
            refine hmul.trans_eq ?_; ring
        _ ≤ √(n : ℝ) * ‖empVecCrossCovOp M X_emp Y_emp -
                RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ ρ (Y_0 ω')) P‖ +
              √(n : ℝ) * ‖empCenteredCovOp M X_emp - RKHS.centeredCovOp M X_0 P‖ * ‖R_XY‖ +
              1 * C_w := by
            refine add_le_add (add_le_add
              (mul_le_mul_of_nonneg_right hinv_eps_sqrt_le (norm_nonneg _))
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hinv_eps_sqrt_le (norm_nonneg _)) (norm_nonneg _)))
              (mul_le_mul_of_nonneg_right hinv_pow_le hCw_nn)
        _ = _ := by ring
    exact hT_calc.trans ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
  have hT_feat_n := (isTightFamily_norm_iff P atTop _).mpr hT_feat
  have hV_tight : IsTightFamily P atTop
      (fun (n : ℕ) ω ↦ ‖RKHS.kerFun M x 1 - empFeatureMean M (fun i : Fin n ↦ X_seq i ω)‖) := by
    have hsum := (isTightFamily_const (μ := P) atTop (Y := fun _ ↦ ‖v_pop‖) aemeasurable_const).add
      hT_feat_n
    refine hsum.of_norm_le_mul (C := 1) zero_le_one
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ Eventually.of_forall fun ω ↦ ?_)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    have hsqrt1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
    have hsub_eq : RKHS.kerFun M x 1 - empFeatureMean M (fun i : Fin n ↦ X_seq i ω) =
        v_pop - (empFeatureMean M (fun i : Fin n ↦ X_seq i ω) - RKHS.featureMean M X_0 P) := by
      dsimp only [v_pop]; abel
    rw [one_mul, Real.norm_of_nonneg (norm_nonneg _)]
    have hle1 : ‖empFeatureMean M (fun i : Fin n ↦ X_seq i ω) - RKHS.featureMean M X_0 P‖ ≤
        √(n : ℝ) * ‖empFeatureMean M (fun i : Fin n ↦ X_seq i ω) - RKHS.featureMean M X_0 P‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hsqrt1
    have hV_calc : ‖RKHS.kerFun M x 1 - empFeatureMean M (fun i : Fin n ↦ X_seq i ω)‖ ≤
        ‖v_pop‖ + ‖√(n : ℝ) •
          (empFeatureMean M (fun i : Fin n ↦ X_seq i ω) - RKHS.featureMean M X_0 P)‖ := by
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hle1)
    exact hV_calc.trans ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
  have hm_tight : IsTightFamily P atTop
      (fun (n : ℕ) ω ↦ (tikhonovRate β ε n)⁻¹ • (m_emp n ω - m_pop)) := by
    have hT_Y_n := (isTightFamily_norm_iff P atTop _).mpr hT_Y
    have hT_comb := (hT_Y_n.add (isTightFamily_mul_real hT_diff_tight hV_tight)).add
      (hT_feat_n.const_smul ‖R_XY‖)
    refine hT_comb.of_norm_le_mul (C := 1) zero_le_one
      (((eventually_ge_atTop 1).and hε_le).mono fun n ⟨hn, hεn_le⟩ ↦
        Eventually.of_forall fun ω ↦ ?_)
    have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
    have hεn : 0 < ε n := hε n
    have hα_pos : 0 < tikhonovRate β ε n := by rw [tikhonovRate_def]; positivity
    have hinv_α_le_sqrt : (tikhonovRate β ε n)⁻¹ ≤ √(n : ℝ) := by
      rw [inv_le_comm₀ hα_pos hsqrt_pos, tikhonovRate_def]
      have h1 : (1 : ℝ) ≤ (ε n)⁻¹ := (one_le_inv₀ hεn).mpr hεn_le
      calc (√(n : ℝ))⁻¹ = 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [one_mul, Real.rpow_neg hnR.le, ← Real.sqrt_eq_rpow]
        _ ≤ (ε n)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnR.le _)
        _ ≤ ε n ^ β + (ε n)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            le_add_of_nonneg_left (Real.rpow_nonneg hεn.le β)
    let X_emp := fun i : Fin n ↦ X_seq i ω
    let v_emp : M := RKHS.kerFun M x 1 - empFeatureMean M X_emp
    let R_op := (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X_emp)
      (isPositive_empCenteredCovOp M X_emp) hεn).symm
    have hm_emp_eq : m_emp n ω =
        (n : ℝ)⁻¹ • ∑ i : Fin n, ρ (Y_seq i ω) + (T_emp n ω).adjoint v_emp := by
      dsimp only [m_emp]
      have hsum_split : (∑ i : Fin n, empTikhonovWeights M X_emp hεn x i • ρ (Y_seq i ω)) =
          (n : ℝ)⁻¹ • ∑ i : Fin n, ρ (Y_seq i ω) +
            ∑ i : Fin n, ⟪v_emp, R_op ((n : ℝ)⁻¹ • empCenteredFeature M X_emp i)⟫_ℝ •
              ρ (Y_seq i ω) := by
        simp_rw [empTikhonovWeights_def, add_smul, Finset.sum_add_distrib, Finset.smul_sum]
        rfl
      rw [hsum_split]
      congr 1
      refine ext_inner_left ℝ fun α ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, inner_sum]
      have hT_α : T_emp n ω α =
          R_op ((n : ℝ)⁻¹ • ∑ i : Fin n, ⟪ρ (Y_seq i ω), α⟫_ℝ • empCenteredFeature M X_emp i) := by
        dsimp only [T_emp]; rw [comp_apply, ContinuousLinearEquiv.coe_coe, empVecCrossCovOp_apply]
      rw [hT_α, map_smul, map_sum, real_inner_smul_left, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, map_smul, map_smul, real_inner_smul_right, real_inner_smul_left,
        real_inner_comm α (ρ (Y_seq i ω)),
        real_inner_comm v_emp (R_op (empCenteredFeature M X_emp i))]
      ring
    have hm_pop_eq : m_pop = (∫ ω', ρ (Y_0 ω') ∂P) + R_XY.adjoint v_pop :=
      weakCondExpAt_eq_add_adjoint_sub_featureMean R_XY _ hker_int x
    have hsplit : m_emp n ω - m_pop =
        ((n : ℝ)⁻¹ • ∑ i : Fin n, ρ (Y_seq i ω) - ∫ ω', ρ (Y_0 ω') ∂P) +
          (T_emp n ω - R_XY).adjoint v_emp + R_XY.adjoint (v_emp - v_pop) := by
      have hsub1 : (T_emp n ω - R_XY).adjoint v_emp =
          (T_emp n ω).adjoint v_emp - R_XY.adjoint v_emp := by
        rw [ContinuousLinearMap.adjoint.map_sub]; rfl
      have hsub2 : R_XY.adjoint (v_emp - v_pop) = R_XY.adjoint v_emp - R_XY.adjoint v_pop :=
        map_sub _ _ _
      rw [hm_emp_eq, hm_pop_eq, hsub1, hsub2]
      abel
    have hdiff_v : v_emp - v_pop = -(empFeatureMean M X_emp - RKHS.featureMean M X_0 P) := by
      dsimp only [v_emp, v_pop]; abel
    have hnorm_diff : ‖m_emp n ω - m_pop‖ ≤
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ρ (Y_seq i ω) - ∫ ω', ρ (Y_0 ω') ∂P‖ +
          ‖T_emp n ω - R_XY‖ * ‖v_emp‖ +
          ‖R_XY‖ * ‖empFeatureMean M X_emp - RKHS.featureMean M X_0 P‖ := by
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
        ?_)
      · calc ‖(T_emp n ω - R_XY).adjoint v_emp‖
            ≤ ‖(T_emp n ω - R_XY).adjoint‖ * ‖v_emp‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖T_emp n ω - R_XY‖ * ‖v_emp‖ := by
              rw [ContinuousLinearMap.adjoint.norm_map]
      · calc ‖R_XY.adjoint (v_emp - v_pop)‖
            ≤ ‖R_XY.adjoint‖ * ‖v_emp - v_pop‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖R_XY‖ * ‖empFeatureMean M X_emp - RKHS.featureMean M X_0 P‖ := by
              rw [ContinuousLinearMap.adjoint.norm_map, hdiff_v, norm_neg]
    rw [one_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
    have hmul := mul_le_mul_of_nonneg_left hnorm_diff (inv_nonneg.mpr hα_pos.le)
    refine hmul.trans ?_
    have h1 : (tikhonovRate β ε n)⁻¹ *
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, ρ (Y_seq i ω) - ∫ ω', ρ (Y_0 ω') ∂P‖ ≤
        ‖√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, ρ (Y_seq i ω) - ∫ ω', ρ (Y_0 ω') ∂P)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
      exact mul_le_mul_of_nonneg_right hinv_α_le_sqrt (norm_nonneg _)
    have h2 : (tikhonovRate β ε n)⁻¹ * (‖T_emp n ω - R_XY‖ * ‖v_emp‖) =
        (tikhonovRate β ε n)⁻¹ * ‖T_emp n ω - R_XY‖ * ‖v_emp‖ := (mul_assoc _ _ _).symm
    have h3 : (tikhonovRate β ε n)⁻¹ *
          (‖R_XY‖ * ‖empFeatureMean M X_emp - RKHS.featureMean M X_0 P‖) ≤
        ‖R_XY‖ • ‖√(n : ℝ) • (empFeatureMean M X_emp - RKHS.featureMean M X_0 P)‖ := by
      rw [smul_eq_mul, norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
      calc (tikhonovRate β ε n)⁻¹ *
            (‖R_XY‖ * ‖empFeatureMean M X_emp - RKHS.featureMean M X_0 P‖)
          = ‖R_XY‖ * ((tikhonovRate β ε n)⁻¹ *
              ‖empFeatureMean M X_emp - RKHS.featureMean M X_0 P‖) := by ring
        _ ≤ ‖R_XY‖ * (√(n : ℝ) * ‖empFeatureMean M X_emp - RKHS.featureMean M X_0 P‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hinv_α_le_sqrt (norm_nonneg _)) (norm_nonneg _)
    have hcomb_le : (tikhonovRate β ε n)⁻¹ *
          (‖(n : ℝ)⁻¹ • ∑ i : Fin n, ρ (Y_seq i ω) - ∫ ω', ρ (Y_0 ω') ∂P‖ +
            ‖T_emp n ω - R_XY‖ * ‖v_emp‖ +
            ‖R_XY‖ * ‖empFeatureMean M X_emp - RKHS.featureMean M X_0 P‖) ≤
        (‖√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, ρ (Y_seq i ω) - ∫ ω', ρ (Y_0 ω') ∂P)‖ +
          (tikhonovRate β ε n)⁻¹ * ‖T_emp n ω - R_XY‖ * ‖v_emp‖) +
          ‖R_XY‖ • ‖√(n : ℝ) • (empFeatureMean M X_emp - RKHS.featureMean M X_0 P)‖ := by
      rw [mul_add, mul_add, h2]
      exact add_le_add (add_le_add h1 le_rfl) h3
    exact hcomb_le.trans ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
  -- Hilbert-space convex projection nonexpansiveness `dist (f_hat n ω) f_x ≤ ‖m_emp n ω - m_pop‖`:
  refine hm_tight.of_norm_le_mul (C := 1) zero_le_one
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  filter_upwards [hf_min n] with ω hmin
  have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
  have hα_pos : 0 < tikhonovRate β ε n := by rw [tikhonovRate_def]; have := hε n; positivity
  have hproj_pop : IsMinOn (fun y ↦ ‖ρ y - m_pop‖ ^ 2) Set.univ f_x :=
    (isWeakCondFrechetMeanAt_iff_isMinOn_norm_sub_of_isometry M hker_cm hdiag1 hρ hY2 hcross₀
      hself hran hsol hmem x f_x).1 hf_x
  have hproj_emp : IsMinOn (fun y ↦ ‖ρ y - m_emp n ω‖ ^ 2) Set.univ (f_hat n ω) := by
    have hw := sum_empTikhonovWeights_eq_one M hn_pos (fun j : Fin n ↦ X_seq j ω) (hε n) x
    have heq : empTikhonovObjective M (fun j : Fin n ↦ X_seq j ω)
        (fun j : Fin n ↦ Y_seq j ω) (hε n) x =
        fun y ↦ ∑ i : Fin n, empTikhonovWeights M (fun j : Fin n ↦ X_seq j ω) (hε n) x i *
          dist (Y_seq i ω) y ^ 2 :=
      funext fun y ↦ empTikhonovObjective_eq_sum_weights M _ _ (hε n) x y
    rw [heq] at hmin
    exact (isMinOn_sum_weights_dist_sq_iff_norm_sub_sq hρ hw (fun i ↦ Y_seq i ω) (f_hat n ω)).1
      hmin
  have hvar (z : H) (y₁ y₂ : Ω_Y) (hmin_z : IsMinOn (fun y ↦ ‖ρ y - z‖ ^ 2) Set.univ y₁) :
      0 ≤ ⟪ρ y₁ - z, ρ y₂ - ρ y₁⟫_ℝ := by
    by_contra! hneg
    set v : H := ρ y₂ - ρ y₁
    have hvn : 0 < ‖v‖ ^ 2 := by
      by_contra! h0
      have hv0 : v = 0 :=
        norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))
      rw [hv0, inner_zero_right] at hneg; linarith
    let t : ℝ := min (1 / 2) ((-⟪ρ y₁ - z, v⟫_ℝ) / ‖v‖ ^ 2)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hneg) hvn)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    obtain ⟨η, hη⟩ := hconv ⟨y₁, rfl⟩ ⟨y₂, rfl⟩ (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hopt : ‖ρ y₁ - z‖ ^ 2 ≤ ‖ρ η - z‖ ^ 2 := (isMinOn_univ_iff.mp hmin_z) η
    have hcomb : ρ η - z = (ρ y₁ - z) + t • v := by
      rw [hη, sub_smul, one_smul]; dsimp only [v]; rw [smul_sub]; abel
    rw [hcomb, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le,
      mul_pow] at hopt
    have ht_le : t * ‖v‖ ^ 2 ≤ -⟪ρ y₁ - z, v⟫_ℝ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hvn.le).trans_eq (div_mul_cancel₀ _ hvn.ne')
    nlinarith
  have hv1 := hvar m_pop f_x (f_hat n ω) hproj_pop
  have hv2 := hvar (m_emp n ω) (f_hat n ω) f_x hproj_emp
  have hsq_le : ‖ρ (f_hat n ω) - ρ f_x‖ ^ 2 ≤
      ‖ρ (f_hat n ω) - ρ f_x‖ * ‖m_emp n ω - m_pop‖ := by
    have h1 : ‖ρ (f_hat n ω) - ρ f_x‖ ^ 2 ≤
        ⟪m_emp n ω - m_pop, ρ (f_hat n ω) - ρ f_x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      have hdecomp : ⟪ρ (f_hat n ω) - ρ f_x, ρ (f_hat n ω) - ρ f_x⟫_ℝ -
            ⟪m_emp n ω - m_pop, ρ (f_hat n ω) - ρ f_x⟫_ℝ =
          -⟪ρ f_x - m_pop, ρ (f_hat n ω) - ρ f_x⟫_ℝ -
            ⟪ρ (f_hat n ω) - m_emp n ω, ρ f_x - ρ (f_hat n ω)⟫_ℝ := by
        rw [← inner_sub_left, show ρ f_x - ρ (f_hat n ω) = -(ρ (f_hat n ω) - ρ f_x) by abel,
          inner_neg_right, sub_neg_eq_add]
        have hstep : ⟪(ρ (f_hat n ω) - m_emp n ω) - (ρ f_x - m_pop),
              ρ (f_hat n ω) - ρ f_x⟫_ℝ =
            -⟪ρ f_x - m_pop, ρ (f_hat n ω) - ρ f_x⟫_ℝ +
              ⟪ρ (f_hat n ω) - m_emp n ω, ρ (f_hat n ω) - ρ f_x⟫_ℝ := by
          rw [inner_sub_left]; ring
        rw [← hstep]; congr 1; abel
      linarith
    exact h1.trans ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)))
  have hnonexp : dist (f_hat n ω) f_x ≤ ‖m_emp n ω - m_pop‖ := by
    rw [← hρ.dist_eq (f_hat n ω) f_x, dist_eq_norm]
    by_cases h0 : ‖ρ (f_hat n ω) - ρ f_x‖ = 0
    · rw [h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_left (by rwa [sq] at hsq_le)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hα_pos.le) dist_nonneg),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
  exact mul_le_mul_of_nonneg_left hnonexp (inv_nonneg.mpr hα_pos.le)

/-- **Hilbert-Isometric $O_P(\alpha_n)$ Convergence Rate (Theorem 8 without Assumption 12)**:
on any metric space `Ω_Y` admitting an isometry `ρ : Ω_Y → H` into a real Hilbert space with convex
range, under i.i.d. sampling, fourth-moment integrability `hdiag2` and `hY4`, and the vector-valued
Mercer source condition `hρ_smooth`, the empirical Tikhonov weak conditional Fréchet estimator
achieves $d_Y(\hat{f}_n(x), f_\oplus(x)) = O_P(\alpha_n)$ without requiring Assumption 12
(`HasBoundedLocalDudleyEntropy`) or compactness of `Ω_Y`. -/
theorem empFrechetEstimator_rate_linear_isometry_isTight {Ω Ω_X Ω_Y H : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω_X] [MetricSpace Ω_Y] [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M Ω_X ℝ] {X_seq : ℕ → Ω → Ω_X} {Y_seq : ℕ → Ω → Ω_Y}
    {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y}
    (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hXY_indep : iIndepFun (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P)
    (hXY_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ (X_seq i ω, Y_seq i ω))
      (fun ω ↦ (X_0 ω, Y_0 ω)) P P)
    (hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P)
    {ρ : Ω_Y → H} (hρ : Isometry ρ) (hY4 : MemLp (fun ω ↦ ρ (Y_0 ω)) 4 P)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X_0 P))
    (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M))
    {R_XY : H →L[ℝ] M}
    (hsol : ∀ α : H, RKHS.centeredCovOp M X_0 P (R_XY α) =
      RKHS.centeredCrossCovOp M X_0 (fun ω ↦ ρ (Y_0 ω)) P α)
    (hmem : ∀ α : H, R_XY α ∈
      (LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M)).topologicalClosure)
    (hconv : Convex ℝ (Set.range ρ))
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hlam : ∀ j : ℕ, 0 ≤ lam j)
    (hlam_sum : Summable (fun j : ℕ ↦ lam j ^ 2))
    (heig : ∀ j : ℕ, RKHS.centeredCovOp M X_0 P (b j) = lam j • b j)
    {L_ρ : ℝ} (hLρ_nn : 0 ≤ L_ρ)
    (hρ_smooth : ∀ (j : ℕ) (α : H),
      |⟪b j, RKHS.centeredCrossCovOp M X_0 (fun ω ↦ ρ (Y_0 ω)) P α⟫_ℝ| ≤
        L_ρ * ‖α‖ * lam j ^ (2 + β))
    {ε : ℕ → ℝ} (hε : ∀ n : ℕ, 0 < ε n)
    (hα_tend : Tendsto (tikhonovRate β ε) atTop (𝓝 0))
    (x : Ω_X) {f_x : Ω_Y}
    (hf_x : IsWeakCondFrechetMeanAt M X_0 Y_0 P hself hran x f_x)
    {f_hat : ℕ → Ω → Ω_Y}
    (hf_min : ∀ n : ℕ, ∀ᵐ ω ∂P,
      IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ Y_seq i ω) (hε n) x) Set.univ (f_hat n ω)) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦
      (tikhonovRate β ε n)⁻¹ * dist (f_hat n ω) f_x) :=
  empFrechetEstimator_rate_linear_isometry_isTight_aux M (mH := borel H)
    (bmH := @BorelSpace.mk H _ (borel H) rfl) hker_meas hXY_indep hXY_ident hdiag2 hρ hY4 hself
    hran hsol hmem hconv hβ0 hβ1 hlam hlam_sum heig hLρ_nn hρ_smooth hε hα_tend x hf_x hf_min

end IsometryTheorem

end Papers.arxiv_2310_07817
