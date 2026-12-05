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

public import PaperLib.Probability.EmpiricalProcess.HilbertChaining
public import Papers.arxiv_2310_07817.Estimation

/-!
# Convergence Rates for Empirical RKHS Covariance and Tikhonov Regression Operators

Formalizes Section 5.1 of Bhattacharjee, Li, and Xue (`draft3.tex`,
lines 696–768): $O_P(n^{-1/2})$ empirical mean/covariance tightness, Mercer spectral source
smoothness, Dudley entropy and uniform $O_P(n^{-1/2})$ cross-covariance tightness, and uniform
$O_P(\alpha_n)$ convergence of Tikhonov regression operators.

## Main declarations

* `integrable_kernel_diag_of_sq`, `empFeatureMean_norm_sub_isTight`,
  `empCenteredCovOp_opNorm_sub_isTight`, `IsMercerCovSmooth`, `isMercerCovSmooth_def`,
  `norm_le_of_isMercerCovSmooth`, `IsMercerSourceSmooth`, `isMercerSourceSmooth_def`,
  `exists_source_vec_of_isMercerSourceSmooth`, `norm_le_of_isMercerSourceSmooth`,
  `HasFiniteDudleyEntropy`, `hasFiniteDudleyEntropy_def`,
  `hasFiniteDudleyEntropy_iff_integrableOn`,
  `integrableOn_shiftedMetricEntropyIntegrand_of_hasFiniteDudleyEntropy`,
  `dudleyEntropyIntegral_le_metricEntropyIntegral_of_hasFiniteDudleyEntropy`,
  `bddAbove_range_norm_empCenteredCrossCovOp_sub`, `sup_empCenteredCrossCovOp_distSq_sub_isTight`,
  `sup_empCenteredCrossCovOp_dist_sub_isTight`, `empRegOp`, `empRegOp_def`, `empRegOp_apply_one`,
  `norm_empRegOp_sub_rankOne_eq`, `tikhonovRate`, `tikhonovRate_def`,
  `bddAbove_range_norm_empRegOp_sub`, `sup_empRegOp_distSq_sub_isTight`,
  `sup_empRegOp_dist_sub_isTight`.

## Source correspondence (`draft3.tex`, Section 5.1, lines 696–768)

* `\label{lem:conv_aux1}`: `empFeatureMean_norm_sub_isTight`, `empCenteredCovOp_opNorm_sub_isTight`.
* `\label{ass:cov:smooth1}`, `\label{ass:rkhs:smooth2}`: `IsMercerCovSmooth`,
  `norm_le_of_isMercerCovSmooth`, `IsMercerSourceSmooth`,
  `exists_source_vec_of_isMercerSourceSmooth`, `norm_le_of_isMercerSourceSmooth`.
* `\label{ass:donsker}`, `\label{lem:conv_aux2}`: `HasFiniteDudleyEntropy`,
  `bddAbove_range_norm_empCenteredCrossCovOp_sub`, `sup_empCenteredCrossCovOp_distSq_sub_isTight`,
  `sup_empCenteredCrossCovOp_dist_sub_isTight`.
* `\eqref{eq:rkhs:rate}`, `\label{prop:conv_aux2}`: `empRegOp`, `tikhonovRate`,
  `sup_empRegOp_distSq_sub_isTight`, `sup_empRegOp_dist_sub_isTight`.

## Formalization Notes

* Lemma 1(2) (line 710): requires $E[\kappa_X(X, X)^2] < \infty$ (`README.md#formalization-notes`).
* Assumptions 8 & 10 (lines 722, 751): require $|\cdot|$ around cross-covariances
  (`README.md#formalization-notes`).
-/

public section
noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2310_07817

/-! ### 1. Empirical Feature Mean and Centered Covariance Operator Tightness -/

section EmpiricalMeanAndCov

variable {Ω Ω_X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω_X]
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [RKHS ℝ M Ω_X ℝ]

/-- Square-integrability of `κ(X_0, X_0)` on a probability space implies integrability of
`κ(X_0, X_0)`. -/
theorem integrable_kernel_diag_of_sq {X_0 : Ω → Ω_X}
    (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hX0_aem : AEMeasurable X_0 P)
    (hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P) :
    Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1) P := by
  have hsm : AEStronglyMeasurable (fun ω ↦ ‖RKHS.kerFun M (X_0 ω) 1‖ ^ 2) P :=
    (hker_meas.aestronglyMeasurable.comp_aemeasurable hX0_aem).norm.pow 2
  refine (hdiag2.add (integrable_const (1 : ℝ))).mono'
    (by simpa only [RKHS.norm_sq_kerFun_one] using hsm) (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (RKHS.kernel_diag_one_nonneg M (X_0 ω))]
  nlinarith [sq_nonneg (RKHS.kernel M (X_0 ω) (X_0 ω) 1 - 1)]

private lemma empFeatureMean_norm_sub_isTight_aux [mM : MeasurableSpace M] [bmM : BorelSpace M]
    {X_seq : ℕ → Ω → Ω_X} {X_0 : Ω → Ω_X}
    (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hX_indep : iIndepFun X_seq P) (hX_ident : ∀ i : ℕ, IdentDistrib (X_seq i) X_0 P P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1) P) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (empFeatureMean M (fun i : Fin n ↦ X_seq i ω) - RKHS.featureMean M X_0 P)) := by
  let Z : ℕ → Ω → M := fun i ω ↦ RKHS.kerFun M (X_seq i ω) 1; have hkm := hker_meas.measurable
  have hZ0_lp : MemLp (Z 0) 2 P := (memLp_two_iff_integrable_sq_norm
    (hker_meas.aestronglyMeasurable.comp_aemeasurable (hX_ident 0).aemeasurable_fst)).mpr <| by
      simpa only [Z, Pi.pow_apply, Function.comp_def] using ((hX_ident 0).comp
        ((continuous_norm.pow 2).measurable.comp hkm)).integrable_iff.mpr
        (by simpa only [Pi.pow_apply, Function.comp_def, RKHS.norm_sq_kerFun_one] using hdiag)
  have hmean : ∫ ω', Z 0 ω' ∂P = RKHS.featureMean M X_0 P := by
    rw [RKHS.featureMean_def]; exact ((hX_ident 0).comp hkm).integral_eq
  refine (isTightFamily_sqrt_mul_empiricalMean_sub (Z := Z) (fun i j hij ↦
    (hX_indep.indepFun hij).comp hkm hkm) (fun i ↦ ((hX_ident i).trans
    (hX_ident 0).symm).comp hkm) hZ0_lp).congr' (Eventually.of_forall fun _ ↦
    Eventually.of_forall fun _ ↦ by dsimp only [Z]; rw [← empFeatureMean_def, hmean])

/-- $O_P(n^{-1/2})$ tightness of the empirical RKHS feature mean `empFeatureMean` for an i.i.d.
sequence under finite expected diagonal kernel `E[κ(X_0, X_0)] < ∞`. -/
theorem empFeatureMean_norm_sub_isTight {X_seq : ℕ → Ω → Ω_X} {X_0 : Ω → Ω_X}
    (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hX_indep : iIndepFun X_seq P) (hX_ident : ∀ i : ℕ, IdentDistrib (X_seq i) X_0 P P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1) P) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (empFeatureMean M (fun i : Fin n ↦ X_seq i ω) - RKHS.featureMean M X_0 P)) :=
  empFeatureMean_norm_sub_isTight_aux (mM := borel M) (bmM := @BorelSpace.mk M _ (borel M) rfl) M
    hker_meas hX_indep hX_ident hdiag

private lemma empCenteredCovOp_opNorm_sub_isTight_aux
    [mM : MeasurableSpace M] [bmM : BorelSpace M]
    [mOp : MeasurableSpace (M →L[ℝ] M)] [bmOp : BorelSpace (M →L[ℝ] M)]
    {X_seq : ℕ → Ω → Ω_X} {X_0 : Ω → Ω_X}
    (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hX_indep : iIndepFun X_seq P) (hX_ident : ∀ i : ℕ, IdentDistrib (X_seq i) X_0 P P)
    (hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (empCenteredCovOp M (fun i : Fin n ↦ X_seq i ω) - RKHS.centeredCovOp M X_0 P)) := by
  let Φ : ℕ → Ω → M := fun i ω ↦ RKHS.kerFun M (X_seq i ω) 1; have hkm := hker_meas.measurable
  have hΦ0_m := hker_meas.aestronglyMeasurable.comp_aemeasurable (hX_ident 0).aemeasurable_fst
  have hΦ0_lp : MemLp (fun ω ↦ ‖Φ 0 ω‖ ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq_norm (hΦ0_m.norm.pow 2)).mpr <| by
      simpa only [Pi.pow_apply, Function.comp_def, Φ, Real.norm_of_nonneg (sq_nonneg _)] using
        ((hX_ident 0).comp (((continuous_norm.pow 2).pow 2).measurable.comp hkm)).integrable_iff.mpr
          (by simpa only [Pi.pow_apply, Function.comp_def, RKHS.norm_sq_kerFun_one] using hdiag2)
  have hcov : ∫ ω', InnerProductSpace.rankOne ℝ (Φ 0 ω' - ∫ ω'', Φ 0 ω'' ∂P)
        (Φ 0 ω' - ∫ ω'', Φ 0 ω'' ∂P) ∂P = RKHS.centeredCovOp M X_0 P := by
    rw [show ∫ ω'', Φ 0 ω'' ∂P = RKHS.featureMean M X_0 P by
        rw [RKHS.featureMean_def]; exact ((hX_ident 0).comp hkm).integral_eq,
      RKHS.centeredCovOp_def]
    exact ((hX_ident 0).comp ((((InnerProductSpace.rankOne ℝ (E := M)
      (F := M)).continuous.clm_apply continuous_id).comp
      (continuous_id.sub continuous_const)).measurable.comp hkm)).integral_eq
  refine (isTightFamily_sqrt_mul_centeredEmpiricalCov_sub (Φ := Φ) (fun i j hij ↦
    (hX_indep.indepFun hij).comp hkm hkm) (fun i ↦ ((hX_ident i).trans
    (hX_ident 0).symm).comp hkm) hΦ0_m hΦ0_lp).congr' (Eventually.of_forall fun _ ↦
    Eventually.of_forall fun _ ↦ by
      dsimp only [Φ]; rw [hcov, empCenteredCovOp_def]
      simp_rw [empCenteredFeature_def, empFeatureMean_def])

/-- $O_P(n^{-1/2})$ operator-norm tightness of the centered empirical RKHS covariance operator
`empCenteredCovOp` for an i.i.d. sequence with `E[κ(X_0, X_0)^2] < ∞`. -/
theorem empCenteredCovOp_opNorm_sub_isTight {X_seq : ℕ → Ω → Ω_X} {X_0 : Ω → Ω_X}
    (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hX_indep : iIndepFun X_seq P) (hX_ident : ∀ i : ℕ, IdentDistrib (X_seq i) X_0 P P)
    (hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (empCenteredCovOp M (fun i : Fin n ↦ X_seq i ω) - RKHS.centeredCovOp M X_0 P)) :=
  empCenteredCovOp_opNorm_sub_isTight_aux (mM := borel M) (bmM := @BorelSpace.mk M _ (borel M) rfl)
    (mOp := borel _) (bmOp := @BorelSpace.mk _ _ (borel _) rfl) M hker_meas hX_indep hX_ident hdiag2

end EmpiricalMeanAndCov

/-! ### 2. Mercer Spectral Source Smoothness -/

section MercerSource

variable {Ω Ω_X Ω_Y : Type*} [MeasurableSpace Ω]
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [RKHS ℝ M Ω_X ℝ]

/-- Centered covariance spectral smoothness (`β = 0`): `b` diagonalizes `Σ_XX` with
square-summable eigenvalues `lam j ≥ 0`, `r y` solves `Σ_XX (r y) = Σ_{Xu(y)} 1` in
`closure (range Σ_XX)`, and `|⟪b j, Σ_{Xu(y)} 1⟫_ℝ| ≤ lam j ^ 2`. -/
def IsMercerCovSmooth (X_0 : Ω → Ω_X) (u : Ω_Y → Ω → ℝ) (P : Measure Ω)
    (b : HilbertBasis ℕ ℝ M) (lam : ℕ → ℝ) (r : Ω_Y → M) : Prop :=
  (∀ j, 0 ≤ lam j) ∧ Summable (fun j ↦ lam j ^ 2) ∧
  (∀ j, RKHS.centeredCovOp M X_0 P (b j) = lam j • b j) ∧
  (∀ y, r y ∈ (LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M)).topologicalClosure) ∧
  (∀ y, RKHS.centeredCovOp M X_0 P (r y) = RKHS.centeredCrossCovOp M X_0 (u y) P 1) ∧
  (∀ j y, |⟪b j, RKHS.centeredCrossCovOp M X_0 (u y) P 1⟫_ℝ| ≤ lam j ^ 2)

/-- Definitional unfolding of `IsMercerCovSmooth`. -/
theorem isMercerCovSmooth_def (X_0 : Ω → Ω_X) (u : Ω_Y → Ω → ℝ) (P : Measure Ω)
    (b : HilbertBasis ℕ ℝ M) (lam : ℕ → ℝ) (r : Ω_Y → M) :
    IsMercerCovSmooth M X_0 u P b lam r = ((∀ j, 0 ≤ lam j) ∧ Summable (fun j ↦ lam j ^ 2) ∧
      (∀ j, RKHS.centeredCovOp M X_0 P (b j) = lam j • b j) ∧ (∀ y, r y ∈ (LinearMap.range
        (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M)).topologicalClosure) ∧ (∀ y,
        RKHS.centeredCovOp M X_0 P (r y) = RKHS.centeredCrossCovOp M X_0 (u y) P 1) ∧
      (∀ j y, |⟪b j, RKHS.centeredCrossCovOp M X_0 (u y) P 1⟫_ℝ| ≤ lam j ^ 2)) := by rfl

/-- Hölder spectral source smoothness (`0 < β ≤ 1`): `b` diagonalizes `Σ_XX` with
square-summable eigenvalues `lam j ≥ 0`, `r y` solves `Σ_XX (r y) = Σ_{Xu(y)} 1` in
`closure (range Σ_XX)`, and `|⟪b j, Σ_{Xu(y)} 1⟫_ℝ| ≤ lam j ^ (2 + β)`. -/
def IsMercerSourceSmooth (X_0 : Ω → Ω_X) (u : Ω_Y → Ω → ℝ) (P : Measure Ω)
    (b : HilbertBasis ℕ ℝ M) (lam : ℕ → ℝ) (r : Ω_Y → M) (β : ℝ) : Prop :=
  0 < β ∧ β ≤ 1 ∧ (∀ j, 0 ≤ lam j) ∧ Summable (fun j ↦ lam j ^ 2) ∧
  (∀ j, RKHS.centeredCovOp M X_0 P (b j) = lam j • b j) ∧
  (∀ y, r y ∈ (LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M)).topologicalClosure) ∧
  (∀ y, RKHS.centeredCovOp M X_0 P (r y) = RKHS.centeredCrossCovOp M X_0 (u y) P 1) ∧
  (∀ j y, |⟪b j, RKHS.centeredCrossCovOp M X_0 (u y) P 1⟫_ℝ| ≤ lam j ^ (2 + β))

/-- Definitional unfolding of `IsMercerSourceSmooth`. -/
theorem isMercerSourceSmooth_def (X_0 : Ω → Ω_X) (u : Ω_Y → Ω → ℝ) (P : Measure Ω)
    (b : HilbertBasis ℕ ℝ M) (lam : ℕ → ℝ) (r : Ω_Y → M) (β : ℝ) :
    IsMercerSourceSmooth M X_0 u P b lam r β = (0 < β ∧ β ≤ 1 ∧ (∀ j, 0 ≤ lam j) ∧
      Summable (fun j ↦ lam j ^ 2) ∧ (∀ j, RKHS.centeredCovOp M X_0 P (b j) = lam j • b j) ∧
      (∀ y, r y ∈ (LinearMap.range
        (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M)).topologicalClosure) ∧ (∀ y,
        RKHS.centeredCovOp M X_0 P (r y) = RKHS.centeredCrossCovOp M X_0 (u y) P 1) ∧
      (∀ j y, |⟪b j, RKHS.centeredCrossCovOp M X_0 (u y) P 1⟫_ℝ| ≤ lam j ^ (2 + β))) := by rfl

omit [CompleteSpace M] in
private lemma inner_eigenvector_apply {T : M →L[ℝ] M} {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ}
    (heig : ∀ j, T (b j) = lam j • b j) (j : ℕ) (v : M) : ⟪b j, T v⟫_ℝ = lam j * b.repr v j := by
  have h2 : HasSum (fun i : ℕ ↦ ⟪b j, T (b.repr v i • b i)⟫_ℝ) ⟪b j, T v⟫_ℝ :=
    ((b.hasSum_repr v).mapL T).mapL (innerSL ℝ (b j))
  have hfun : (fun i : ℕ ↦ ⟪b j, T (b.repr v i • b i)⟫_ℝ) =
      fun i ↦ if i = j then lam j * b.repr v j else 0 := funext fun i ↦ by
    rw [T.map_smul, heig i, smul_smul, real_inner_smul_right]; split_ifs with hij
    · subst hij; rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    · rw [b.orthonormal.2 (Ne.symm hij), mul_zero]
  rw [hfun] at h2; exact h2.unique (hasSum_ite_eq j _)

omit [CompleteSpace M] in
private lemma repr_eq_zero_of_eig_eq_zero {T : M →L[ℝ] M} {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ}
    (heig : ∀ j, T (b j) = lam j • b j) {v : M}
    (hv_cl : v ∈ (LinearMap.range (T : M →ₗ[ℝ] M)).topologicalClosure)
    {j : ℕ} (hlam0 : lam j = 0) : b.repr v j = 0 := by
  rw [b.repr_apply_apply]; refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add
    fun ε hε ↦ ?_) (abs_nonneg _))
  obtain ⟨_, ⟨u, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hv_cl ε hε
  calc |⟪b j, v⟫_ℝ| = |⟪b j, v - T u⟫_ℝ| := by
        rw [inner_sub_right, inner_eigenvector_apply M heig j u, hlam0, zero_mul, sub_zero]
    _ ≤ ‖b j‖ * ‖v - T u‖ := abs_real_inner_le_norm _ _
    _ ≤ 0 + ε := by
        rw [b.orthonormal.norm_eq_one j, one_mul, zero_add, ← dist_eq_norm]; exact hdist.le

omit [CompleteSpace M] in
private lemma parseval_hilbertBasis (b : HilbertBasis ℕ ℝ M) (v : M) :
    ∑' j, (b.repr v j) ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner v v]
  exact tsum_congr fun j ↦ by rw [sq, b.repr_apply_apply, real_inner_comm (b j) v]

omit [CompleteSpace M] in
private lemma summable_sq_repr (b : HilbertBasis ℕ ℝ M) (v : M) :
    Summable (fun j ↦ (b.repr v j) ^ 2) := by
  convert b.summable_inner_mul_inner v v with j; rw [sq, b.repr_apply_apply, real_inner_comm]

private lemma exists_source_vec_aux {X_0 : Ω → Ω_X} {u : Ω_Y → Ω → ℝ} {P : Measure Ω}
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M} {β : ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hlam_sum : Summable (fun j ↦ lam j ^ 2))
    (heig : ∀ j, RKHS.centeredCovOp M X_0 P (b j) = lam j • b j)
    (hcl : ∀ y, r y ∈ (LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M)).topologicalClosure)
    (hsol : ∀ y, RKHS.centeredCovOp M X_0 P (r y) = RKHS.centeredCrossCovOp M X_0 (u y) P 1)
    (hbd : ∀ j y, |⟪b j, RKHS.centeredCrossCovOp M X_0 (u y) P 1⟫_ℝ| ≤ lam j ^ (2 + β)) :
    ∃ w : Ω_Y → M, ∀ y,
      ‖w y‖ ≤ √(∑' j, lam j ^ 2) ∧ ∀ j, b.repr (r y) j = lam j ^ β * b.repr (w y) j := by
  let c : Ω_Y → ℕ → ℝ := fun y j ↦ if lam j = 0 then 0 else b.repr (r y) j / lam j ^ β
  have hc_abs : ∀ y j, |c y j| ≤ lam j := fun y j ↦ by
    by_cases h0 : lam j = 0
    · simp only [c, h0, ↓reduceIte, abs_zero, le_refl]
    · have hj : 0 < lam j := lt_of_le_of_ne (hlam j) (Ne.symm h0)
      have hjb : 0 < lam j ^ β := Real.rpow_pos_of_pos hj β
      have hmul : lam j * |b.repr (r y) j| ≤ lam j * lam j ^ (1 + β) := by
        calc lam j * |b.repr (r y) j| = |⟪b j, RKHS.centeredCrossCovOp M X_0 (u y) P 1⟫_ℝ| := by
              rw [← hsol y, inner_eigenvector_apply M heig j (r y), abs_mul, abs_of_pos hj]
          _ ≤ lam j ^ (2 + β) := hbd j y
          _ = lam j * lam j ^ (1 + β) := by
              rw [show (2 + β : ℝ) = 1 + (1 + β) by ring, Real.rpow_add hj, Real.rpow_one]
      simp only [c, h0, ↓reduceIte, abs_div, abs_of_pos hjb, div_le_iff₀ hjb]
      exact (le_of_mul_le_mul_left hmul hj).trans_eq (by
        rw [Real.rpow_add hj, Real.rpow_one, mul_comm])
  have hc_mem : ∀ y, Memℓp (c y) 2 := fun y ↦ (memℓp_gen_iff (by norm_num)).mpr <|
    hlam_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ by
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] using pow_le_pow_left₀ (abs_nonneg _) (hc_abs y j) 2
  refine ⟨fun y ↦ b.repr.symm ⟨c y, hc_mem y⟩, fun y ↦ ⟨Real.le_sqrt_of_sq_le ?_, fun j ↦ ?_⟩⟩
  · rw [← parseval_hilbertBasis M b _]
    exact (summable_sq_repr M b _).tsum_le_tsum (fun j ↦ by
      rw [b.repr.apply_symm_apply]
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hc_abs y j) 2)) hlam_sum
  · simp only [LinearIsometryEquiv.apply_symm_apply]; by_cases h0 : lam j = 0
    · simp only [c, h0, ↓reduceIte, mul_zero]; exact repr_eq_zero_of_eig_eq_zero M heig (hcl y) h0
    · simp only [c, h0, ↓reduceIte]; exact (mul_div_cancel₀ _ (Real.rpow_pos_of_pos
        (lt_of_le_of_ne (hlam j) (Ne.symm h0)) β).ne').symm

/-- Centered covariance smoothness (`β = 0`) implies uniform boundedness of `r y`:
`‖r y‖ ≤ √(∑' j, lam j ^ 2)` for all `y : Ω_Y`. -/
theorem norm_le_of_isMercerCovSmooth {X_0 : Ω → Ω_X} {u : Ω_Y → Ω → ℝ} {P : Measure Ω}
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M}
    (hsmooth : IsMercerCovSmooth M X_0 u P b lam r) (y : Ω_Y) :
    ‖r y‖ ≤ √(∑' j, lam j ^ 2) := by
  rcases hsmooth with ⟨hlam, hlam_sum, heig, hcl, hsol, hbd⟩
  obtain ⟨w, hw⟩ := exists_source_vec_aux M (β := 0) hlam hlam_sum heig hcl hsol
    (fun j z ↦ by simpa only [add_zero, Real.rpow_two] using hbd j z)
  exact (b.repr.injective (lp.ext <| funext fun j ↦ by
    simpa only [Real.rpow_zero, one_mul] using (hw y).2 j)) ▸ (hw y).1

/-- Spectral source representation under Hölder source smoothness (`0 < β ≤ 1`): constructs
`w : Ω_Y → M` with `‖w y‖ ≤ √(∑' j, lam j ^ 2)` and
`b.repr (r y) j = lam j ^ β * b.repr (w y) j` for all `y : Ω_Y` and `j : ℕ`. -/
theorem exists_source_vec_of_isMercerSourceSmooth {X_0 : Ω → Ω_X} {u : Ω_Y → Ω → ℝ}
    {P : Measure Ω} {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M} {β : ℝ}
    (hsmooth : IsMercerSourceSmooth M X_0 u P b lam r β) :
    ∃ w : Ω_Y → M, ∀ y,
      ‖w y‖ ≤ √(∑' j, lam j ^ 2) ∧ ∀ j, b.repr (r y) j = lam j ^ β * b.repr (w y) j :=
  exists_source_vec_aux M hsmooth.2.2.1 hsmooth.2.2.2.1 hsmooth.2.2.2.2.1 hsmooth.2.2.2.2.2.1
    hsmooth.2.2.2.2.2.2.1 hsmooth.2.2.2.2.2.2.2

/-- Uniform norm bound on the regression solutions `r y` under Hölder source smoothness:
`‖r y‖ ≤ (√(∑' j, lam j ^ 2)) ^ β * √(∑' j, lam j ^ 2)` for all `y : Ω_Y`. -/
theorem norm_le_of_isMercerSourceSmooth {X_0 : Ω → Ω_X} {u : Ω_Y → Ω → ℝ} {P : Measure Ω}
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M} {β : ℝ}
    (hsmooth : IsMercerSourceSmooth M X_0 u P b lam r β) (y : Ω_Y) :
    ‖r y‖ ≤ (√(∑' j, lam j ^ 2)) ^ β * √(∑' j, lam j ^ 2) := by
  obtain ⟨w, hw⟩ := exists_source_vec_of_isMercerSourceSmooth M hsmooth
  rcases hsmooth with ⟨hβ0, -, hlam, hlam_sum, -⟩
  refine (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_left (hw y).1 (by positivity))
  rw [← parseval_hilbertBasis M b (r y), mul_pow, ← parseval_hilbertBasis M b (w y),
    ← tsum_mul_left]
  exact (summable_sq_repr M b (r y)).tsum_le_tsum (fun j ↦ by
    rw [(hw y).2 j, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg (hlam j) β)
      (Real.rpow_le_rpow (hlam j) (Real.le_sqrt_of_sq_le
        (hlam_sum.le_tsum j fun _ _ ↦ sq_nonneg _)) hβ0.le) 2) (sq_nonneg _))
    ((summable_sq_repr M b (w y)).mul_left _)

end MercerSource

/-! ### 3. Dudley Metric Entropy and Uniform Cross-Covariance Tightness -/

section DudleyCrossCov

/-- Finite Dudley shifted metric entropy integral condition on a pseudometric space `Ω_Y`:
total boundedness of `Ω_Y` and integrability of `ε ↦ √(1 + log N(ε, Ω_Y))` on `(0, 1]`,
formulated via `ProbabilityTheory.shiftedMetricEntropyIntegrand`. -/
def HasFiniteDudleyEntropy (Ω_Y : Type*) [PseudoMetricSpace Ω_Y] : Prop :=
  TotallyBounded (Set.univ : Set Ω_Y) ∧
    IntegrableOn (ProbabilityTheory.shiftedMetricEntropyIntegrand (Set.univ : Set Ω_Y))
      (Set.Ioc 0 1) volume

/-- Definitional unfolding of `HasFiniteDudleyEntropy`. -/
theorem hasFiniteDudleyEntropy_def (Ω_Y : Type*) [PseudoMetricSpace Ω_Y] :
    HasFiniteDudleyEntropy Ω_Y = (TotallyBounded (Set.univ : Set Ω_Y) ∧
      IntegrableOn (ProbabilityTheory.shiftedMetricEntropyIntegrand (Set.univ : Set Ω_Y))
        (Set.Ioc 0 1) volume) := by rw [HasFiniteDudleyEntropy]

/-- Equivalence between `HasFiniteDudleyEntropy` and integrability of
`ProbabilityTheory.shiftedMetricEntropyIntegrand Set.univ` on `(0, 1]`. -/
theorem hasFiniteDudleyEntropy_iff_integrableOn (Ω_Y : Type*) [PseudoMetricSpace Ω_Y] :
    HasFiniteDudleyEntropy Ω_Y ↔
      TotallyBounded (Set.univ : Set Ω_Y) ∧
        IntegrableOn (ProbabilityTheory.shiftedMetricEntropyIntegrand (Set.univ : Set Ω_Y))
          (Set.Ioc 0 1) volume := Iff.rfl

/-- Under `HasFiniteDudleyEntropy Ω_Y`, the shifted Dudley entropy integrand is integrable on
`(0, D]` for every `D : ℝ`. -/
theorem integrableOn_shiftedMetricEntropyIntegrand_of_hasFiniteDudleyEntropy {Ω_Y : Type*}
    [PseudoMetricSpace Ω_Y] (h : HasFiniteDudleyEntropy Ω_Y) (D : ℝ) :
    IntegrableOn (ProbabilityTheory.shiftedMetricEntropyIntegrand (Set.univ : Set Ω_Y))
      (Set.Ioc 0 D) volume :=
  ProbabilityTheory.integrableOn_metricEntropyIntegrand_of_one h.1 h.2 D

/-- Under `HasFiniteDudleyEntropy Ω_Y`, the unshifted Dudley entropy integral on `(0, D]` is
bounded by `ProbabilityTheory.metricEntropyIntegral D Set.univ`. -/
theorem dudleyEntropyIntegral_le_metricEntropyIntegral_of_hasFiniteDudleyEntropy {Ω_Y : Type*}
    [PseudoMetricSpace Ω_Y] (h : HasFiniteDudleyEntropy Ω_Y) (D : ℝ) :
    ProbabilityTheory.dudleyEntropyIntegral D (Set.univ : Set Ω_Y) ≤
      ProbabilityTheory.metricEntropyIntegral D (Set.univ : Set Ω_Y) :=
  ProbabilityTheory.dudleyEntropyIntegral_le_metricEntropyIntegral
    (integrableOn_shiftedMetricEntropyIntegrand_of_hasFiniteDudleyEntropy h D)

private lemma opNorm_real_eq_norm_apply_one {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M] (T : ℝ →L[ℝ] M) : ‖T‖ = ‖T 1‖ :=
  le_antisymm (T.opNorm_le_bound (norm_nonneg _) fun c ↦ by
    rw [show T c = c • T 1 by rw [← T.map_smul, smul_eq_mul, mul_one], norm_smul, mul_comm,
      Real.norm_eq_abs]) (by simpa only [norm_one, mul_one] using T.le_opNorm (1 : ℝ))

private lemma norm_inv_smul_sum_smul_le {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {n : ℕ} {B : ℝ} {u : Fin n → ℝ} (hu : ∀ i, |u i| ≤ B) (v : Fin n → M) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, u i • v i‖ ≤ B * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖) := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_left_comm, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _)))
    (by positivity)

private lemma norm_integral_smul_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ω → ℝ} {v : Ω → E} {B : ℝ}
    (hu : ∀ ω, |u ω| ≤ B) (hum : AEStronglyMeasurable u P) (hv : Integrable v P) :
    ‖∫ ω, u ω • v ω ∂P‖ ≤ B * ∫ ω, ‖v ω‖ ∂P := by
  have hle : ∀ ω, ‖u ω • v ω‖ ≤ B * ‖v ω‖ := fun ω ↦ by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hu ω) (norm_nonneg _)
  exact (norm_integral_le_integral_norm _).trans ((integral_mono ((hv.norm.const_mul B).mono'
    (hum.smul hv.aestronglyMeasurable).norm (Eventually.of_forall fun ω ↦
      (Real.norm_of_nonneg (norm_nonneg _)).trans_le (hle ω)))
    (hv.norm.const_mul B) hle).trans_eq (integral_const_mul _ _))

private lemma iSup_norm_nonneg {ι E : Type*} [NormedAddCommGroup E] (i₀ : ι) {f : ι → E}
    (hbdd : BddAbove (Set.range fun i ↦ ‖f i‖)) : 0 ≤ ⨆ i, ‖f i‖ :=
  (norm_nonneg (f i₀)).trans (le_ciSup hbdd i₀)

private lemma integrable_rankOne_kerFun_centered_real {Ω Ω_X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : Type*) [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ] {X_0 : Ω → Ω_X}
    (hker_meas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X_0 ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1) P)
    {u : Ω → ℝ} {B : ℝ} (hu_bd : ∀ ω, |u ω| ≤ B) (hu_meas : AEStronglyMeasurable u P) :
    Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
      (RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P) (u ω)) P :=
  (((RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hker_meas hdiag).sub
    (integrable_const _)).norm.const_mul B).mono' ((InnerProductSpace.rankOne ℝ (E := M)
    (F := ℝ)).aestronglyMeasurable_comp₂ (hker_meas.sub aestronglyMeasurable_const) hu_meas)
    (Eventually.of_forall fun ω ↦ by
      rw [InnerProductSpace.norm_rankOne, Real.norm_eq_abs, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hu_bd ω) (norm_nonneg _))

/-- Guarded upper-boundedness of `y ↦ ‖empCenteredCrossCovOp ... - RKHS.centeredCrossCovOp ...‖`
for uniformly bounded scalar response families `u` and `u_emp`. -/
theorem bddAbove_range_norm_empCenteredCrossCovOp_sub {Ω Ω_X Ω_Y : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M Ω_X ℝ] {X_0 : Ω → Ω_X}
    (hker_meas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X_0 ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1) P)
    (u : Ω_Y → Ω → ℝ) {B : ℝ} (hu_bd : ∀ y ω, |u y ω| ≤ B)
    (hu_meas : ∀ y, AEStronglyMeasurable (u y) P) {n : ℕ} (X_emp : Fin n → Ω_X)
    (u_emp : Ω_Y → Fin n → ℝ) (hu_emp_bd : ∀ y i, |u_emp y i| ≤ B) :
    BddAbove (Set.range fun y : Ω_Y ↦
      ‖empCenteredCrossCovOp M X_emp (u_emp y) - RKHS.centeredCrossCovOp M X_0 (u y) P‖) := by
  refine ⟨B * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖empCenteredFeature M X_emp i‖) +
      B * ∫ ω, ‖RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P‖ ∂P, ?_⟩
  rintro _ ⟨y, rfl⟩; dsimp only; rw [opNorm_real_eq_norm_apply_one, sub_apply,
    empCenteredCrossCovOp_apply_one, empCenteredCrossCovVec_def]
  have hker_int := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hker_meas hdiag
  refine (norm_sub_le _ _).trans (add_le_add
    (norm_inv_smul_sum_smul_le (hu_emp_bd y) (empCenteredFeature M X_emp)) ?_)
  rw [RKHS.centeredCrossCovOp_real_apply_one M hker_int
    (integrable_rankOne_kerFun_centered_real M hker_meas hdiag (hu_bd y) (hu_meas y))]
  exact norm_integral_smul_le (hu_bd y) (hu_meas y) (hker_int.sub (integrable_const _))

private lemma empCenteredCrossCovOp_sub_norm_le_split {Ω Ω_X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : Type*) [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ] {X_0 : Ω → Ω_X}
    (hker : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X_0 ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1) P) {u : Ω → ℝ} {B : ℝ}
    (hu_bd : ∀ ω, |u ω| ≤ B) (hu_m : AEStronglyMeasurable u P) {n : ℕ} (hn : 0 < n)
    (X_emp : Fin n → Ω_X) (u_emp : Fin n → ℝ) (hu_emp_bd : ∀ i, |u_emp i| ≤ B) :
    ‖empCenteredCrossCovOp M X_emp u_emp - RKHS.centeredCrossCovOp M X_0 u P‖ ≤
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, u_emp i • RKHS.kerFun M (X_emp i) 1 -
          ∫ ω, u ω • RKHS.kerFun M (X_0 ω) 1 ∂P‖ +
        ‖RKHS.featureMean M X_0 P‖ * ‖(n : ℝ)⁻¹ * ∑ i : Fin n, u_emp i - ∫ ω, u ω ∂P‖ +
        B * ‖empFeatureMean M X_emp - RKHS.featureMean M X_0 P‖ := by
  have hker_int := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hker hdiag
  have huk_int : Integrable (fun ω ↦ u ω • RKHS.kerFun M (X_0 ω) 1) P :=
    (hker_int.norm.const_mul B).mono' (hu_m.smul hker) (Eventually.of_forall fun ω ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hu_bd ω) (norm_nonneg _))
  have hu_int := (integrable_const B).mono' hu_m (Eventually.of_forall hu_bd)
  have hsplit : empCenteredCrossCovOp M X_emp u_emp 1 - RKHS.centeredCrossCovOp M X_0 u P 1 =
      ((n : ℝ)⁻¹ • ∑ i : Fin n, u_emp i • RKHS.kerFun M (X_emp i) 1 -
        ∫ ω, u ω • RKHS.kerFun M (X_0 ω) 1 ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, u_emp i -
        ∫ ω, u ω ∂P) • RKHS.featureMean M X_0 P - ((n : ℝ)⁻¹ * ∑ i : Fin n, u_emp i) •
        (empFeatureMean M X_emp - RKHS.featureMean M X_0 P) := by
    rw [empCenteredCrossCovOp_apply_one, empCenteredCrossCovVec_def,
      RKHS.centeredCrossCovOp_real_apply_one M hker_int
        (integrable_rankOne_kerFun_centered_real M hker hdiag hu_bd hu_m)]
    simp_rw [empCenteredFeature_def, smul_sub, Finset.sum_sub_distrib, smul_sub,
      ← Finset.sum_smul, smul_smul]
    rw [integral_sub huk_int (hu_int.smul_const _), integral_smul_const]; simp only [sub_smul]; abel
  have havg_bd : |(n : ℝ)⁻¹ * ∑ i : Fin n, u_emp i| ≤ B := by
    rw [abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (s := Finset.univ)
      fun i (_ : i ∈ Finset.univ) ↦ hu_emp_bd i).trans_eq (by simp [mul_comm]))
  rw [opNorm_real_eq_norm_apply_one, sub_apply, hsplit]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl
    (by rw [norm_smul, mul_comm]))) ?_)
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right havg_bd (norm_nonneg _)

private lemma bddAbove_empiricalProcess_norm_map {Ω Ω_X Ω_Y E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasurableSpace Ω_X] [MeasurableSpace Ω_Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y}
    {g : Ω_Y → Ω_Y → ℝ} {B : ℝ} (hg_bdd : ∀ y z : Ω_Y, |g y z| ≤ B)
    (hg_m : ∀ y : Ω_Y, AEStronglyMeasurable (fun ω ↦ g y (Y_0 ω)) P) (φ : Ω_X → E)
    (hφ : Integrable (fun ω ↦ φ (X_0 ω)) P) {μ : Measure (Ω_X × Ω_Y)}
    (hint_eq : ∀ y : Ω_Y, ∫ p : Ω_X × Ω_Y, g y p.2 • φ p.1 ∂μ = ∫ ω, g y (Y_0 ω) • φ (X_0 ω) ∂P)
    {n : ℕ} (X_emp : Fin n → Ω_X) (Y_emp : Fin n → Ω_Y) :
    BddAbove (Set.range fun t : (Set.univ : Set Ω_Y) ↦ ‖(n : ℝ)⁻¹ •
      ∑ i : Fin n, g t.1 (Y_emp i) • φ (X_emp i) - ∫ p : Ω_X × Ω_Y, g t.1 p.2 • φ p.1 ∂μ‖) :=
  ⟨B * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖φ (X_emp i)‖) + B * ∫ ω, ‖φ (X_0 ω)‖ ∂P, by
    rintro _ ⟨t, rfl⟩; dsimp only; rw [hint_eq t.1]; exact (norm_sub_le _ _).trans (add_le_add
      (norm_inv_smul_sum_smul_le (fun i ↦ hg_bdd t.1 (Y_emp i)) (fun i ↦ φ (X_emp i)))
      (norm_integral_smul_le (fun ω ↦ hg_bdd t.1 (Y_0 ω)) (hg_m t.1) hφ))⟩

private lemma dist_and_distSq_bdd_lip {Ω_Y : Type*} [PseudoMetricSpace Ω_Y]
    (hTB : TotallyBounded (Set.univ : Set Ω_Y)) (y₀ : Ω_Y) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ y z : Ω_Y, |dist z y| ≤ C) ∧
      (∀ y₁ y₂ z : Ω_Y, |dist z y₁ - dist z y₂| ≤ 1 * dist y₁ y₂) ∧
      (∀ y z : Ω_Y, |dist z y ^ 2| ≤ C ^ 2) ∧
      (∀ y₁ y₂ z : Ω_Y, |dist z y₁ ^ 2 - dist z y₂ ^ 2| ≤ (2 * C) * dist y₁ y₂) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hTB.isBounded
  have hbd : ∀ a b : Ω_Y, dist a b ≤ C := fun a b ↦ hC (Set.mem_univ a) (Set.mem_univ b)
  have hlip : ∀ y₁ y₂ z : Ω_Y, |dist z y₁ - dist z y₂| ≤ dist y₁ y₂ := fun y₁ y₂ z ↦ by
    rw [dist_comm z y₁, dist_comm z y₂]; exact abs_dist_sub_le y₁ y₂ z
  refine ⟨C, (dist_self y₀).symm.trans_le (hbd y₀ y₀),
    fun y z ↦ (abs_of_nonneg dist_nonneg).trans_le (hbd z y),
    fun y₁ y₂ z ↦ (hlip y₁ y₂ z).trans_eq (one_mul _).symm,
    fun y z ↦ (abs_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ dist_nonneg (hbd z y) 2),
    fun y₁ y₂ z ↦ ?_⟩
  rw [show dist z y₁ ^ 2 - dist z y₂ ^ 2 =
      (dist z y₁ - dist z y₂) * (dist z y₁ + dist z y₂) by ring,
    abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  exact (mul_le_mul (hlip y₁ y₂ z) (add_le_add (hbd z y₁) (hbd z y₂))
    (add_nonneg dist_nonneg dist_nonneg) dist_nonneg).trans_eq (by ring)

section UniformCrossCov

variable {Ω Ω_X Ω_Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω_X] [PseudoMetricSpace Ω_Y] [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y]
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [RKHS ℝ M Ω_X ℝ] {X_seq : ℕ → Ω → Ω_X} {Y_seq : ℕ → Ω → Ω_Y} {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y}
variable (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
  (hXY_indep : iIndepFun (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P)
  (hXY_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ (X_seq i ω, Y_seq i ω))
    (fun ω ↦ (X_0 ω, Y_0 ω)) P P)
  (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1) P)
  (hdud : HasFiniteDudleyEntropy Ω_Y)
include hker_meas hXY_indep hXY_ident hdiag hdud

private lemma sup_empCenteredCrossCovOp_sub_isTight_of_lipschitz
    (g : Ω_Y → Ω_Y → ℝ) {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hg_cont : ∀ y : Ω_Y, Continuous (g y))
    (hg_bdd : ∀ y z : Ω_Y, |g y z| ≤ B) (hg_lip : ∀ y₁ y₂ z, |g y₁ z - g y₂ z| ≤ L * dist y₁ y₂) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) *
      ⨆ y : Ω_Y, ‖empCenteredCrossCovOp M (fun i : Fin n ↦ X_seq i ω)
          (fun i : Fin n ↦ g y (Y_seq i ω)) -
        RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ g y (Y_0 ω')) P‖) := by
  let y₀ := Y_0 (nonempty_of_isProbabilityMeasure P).some; have : Nonempty Ω_Y := ⟨y₀⟩
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hdud.1.isBounded
  let D := max C 1; have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let μ := P.map (fun ω ↦ (X_0 ω, Y_0 ω)); have hXY0_m := (hXY_ident 0).aemeasurable_snd
  have hX_id : ∀ i, IdentDistrib (X_seq i) X_0 P P := fun i ↦ (hXY_ident i).comp measurable_fst
  have hker_cm := hker_meas.aestronglyMeasurable.comp_aemeasurable (hX_id 0).aemeasurable_snd
  have hsm_ker : AEStronglyMeasurable (fun p : Ω_X × Ω_Y ↦ RKHS.kerFun M p.1 1) μ :=
    (hker_meas.comp_measurable measurable_fst).aestronglyMeasurable
  have hφ₁_lp : MemLp (fun p : Ω_X × Ω_Y ↦ RKHS.kerFun M p.1 1) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hsm_ker).mpr ((integrable_map_measure (hsm_ker.norm.pow 2)
      hXY0_m).mpr <| by
        simpa only [Pi.pow_apply, Function.comp_def, RKHS.norm_sq_kerFun_one] using hdiag)
  have hg_m : ∀ y ∈ (Set.univ : Set Ω_Y), AEMeasurable (fun p : Ω_X × Ω_Y ↦ g y p.2) μ :=
    fun y _ ↦ ((hg_cont y).measurable.comp measurable_snd).aemeasurable
  have hg_mP : ∀ y, AEStronglyMeasurable (fun ω ↦ g y (Y_0 ω)) P := fun y ↦
    ((hg_cont y).measurable.comp_aemeasurable
      (measurable_snd.comp_aemeasurable hXY0_m)).aestronglyMeasurable
  have hintD := integrableOn_metricEntropyIntegrand_of_one hdud.1 hdud.2 D
  have hdiam : ∀ y ∈ (Set.univ : Set Ω_Y), dist y y₀ ≤ D := fun y _ ↦
    (hC (Set.mem_univ y) (Set.mem_univ y₀)).trans (le_max_left C 1)
  have hT₁ := isTightFamily_sqrt_mul_iSup_norm_hilbertEmpiricalProcess (P := P) (μ := μ)
    (φ := fun x ↦ RKHS.kerFun M x 1) hdud.1 (Set.mem_univ y₀) hD hdiam hintD
    (fun i ↦ (hXY_ident i).aemeasurable_fst) hXY_indep (fun i ↦ (hXY_ident i).map_eq)
    hφ₁_lp hB hL hg_m (fun z ↦ hg_bdd y₀ z) (fun y₁ _ y₂ _ z ↦ hg_lip y₁ y₂ z)
  have hT₂ := isTightFamily_sqrt_mul_iSup_norm_hilbertEmpiricalProcess (P := P) (μ := μ)
    (φ := fun _ ↦ (1 : ℝ)) hdud.1 (Set.mem_univ y₀) hD hdiam hintD
    (fun i ↦ (hXY_ident i).aemeasurable_fst) hXY_indep (fun i ↦ (hXY_ident i).map_eq)
    (memLp_const (1 : ℝ)) hB hL hg_m (fun z ↦ hg_bdd y₀ z) (fun y₁ _ y₂ _ z ↦ hg_lip y₁ y₂ z)
  have hT₃ := (isTightFamily_norm_iff P atTop _).mpr (empFeatureMean_norm_sub_isTight M hker_meas
    (hXY_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)) hX_id hdiag)
  refine ((hT₁.add (hT₂.const_smul ‖RKHS.featureMean M X_0 P‖)).add
    (hT₃.const_smul B)).of_norm_le_mul (C := 1) zero_le_one
    (eventually_atTop.mpr ⟨1, fun n hn ↦ Eventually.of_forall fun ω ↦ ?_⟩)
  have hint_eq₁ : ∀ y, ∫ p : Ω_X × Ω_Y, g y p.2 • RKHS.kerFun M p.1 1 ∂μ =
      ∫ ω', g y (Y_0 ω') • RKHS.kerFun M (X_0 ω') 1 ∂P := fun y ↦
    integral_map hXY0_m ((hg_m y (Set.mem_univ y)).aestronglyMeasurable.smul hsm_ker)
  have hint_eq₂ : ∀ y, ∫ p : Ω_X × Ω_Y, g y p.2 • (1 : ℝ) ∂μ = ∫ ω', g y (Y_0 ω') • (1 : ℝ) ∂P :=
    fun y ↦ integral_map hXY0_m ((hg_m y (Set.mem_univ y)).aestronglyMeasurable.smul
      aestronglyMeasurable_const)
  let X_emp := fun i : Fin n ↦ X_seq i ω; let Y_emp := fun i : Fin n ↦ Y_seq i ω
  have hbdd₁ := bddAbove_empiricalProcess_norm_map (X_0 := X_0) hg_bdd hg_mP
    (fun x ↦ RKHS.kerFun M x 1)
    (RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hker_cm hdiag) hint_eq₁ X_emp Y_emp
  have hbdd₂ := bddAbove_empiricalProcess_norm_map (X_0 := X_0) hg_bdd hg_mP
    (fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ)) hint_eq₂ X_emp Y_emp
  have hbdd_m := bddAbove_range_norm_empCenteredCrossCovOp_sub M hker_cm hdiag
    (fun y ω' ↦ g y (Y_0 ω')) (fun y ω' ↦ hg_bdd y (Y_0 ω')) hg_mP X_emp
    (fun y i ↦ g y (Y_emp i)) (fun y i ↦ hg_bdd y (Y_emp i))
  have hsup_le := ciSup_le fun y : Ω_Y ↦ (empCenteredCrossCovOp_sub_norm_le_split M hker_cm hdiag
    (fun ω' ↦ hg_bdd y (Y_0 ω')) (hg_mP y) (Nat.succ_le_iff.mp hn) X_emp
    (fun i ↦ g y (Y_emp i)) (fun i ↦ hg_bdd y (Y_emp i))).trans (add_le_add (add_le_add
    (by simpa only [hint_eq₁ y] using le_ciSup hbdd₁ ⟨y, Set.mem_univ y⟩)
    (mul_le_mul_of_nonneg_left ((le_of_eq (by
      rw [hint_eq₂ y]; simp only [smul_eq_mul, mul_one])).trans
      (le_ciSup hbdd₂ ⟨y, Set.mem_univ y⟩)) (norm_nonneg _))) le_rfl)
  have h_m := iSup_norm_nonneg y₀ hbdd_m; have h_1 := iSup_norm_nonneg ⟨y₀, Set.mem_univ y₀⟩ hbdd₁
  have h_2 := iSup_norm_nonneg ⟨y₀, Set.mem_univ y₀⟩ hbdd₂
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hsup_le (Real.sqrt_nonneg n)).trans_eq ?_
  simp only [smul_eq_mul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n), mul_add]
  rw [mul_left_comm (√(n : ℝ)) ‖RKHS.featureMean M X_0 P‖, mul_left_comm (√(n : ℝ)) B]; rfl

/-- Uniform $O_P(n^{-1/2})$ tightness of `empCenteredCrossCovOp` for squared-distance responses
`U(y) = d_Y(Y, y)²` under finite Dudley metric entropy and `E[κ(X_0, X_0)] < ∞`. -/
theorem sup_empCenteredCrossCovOp_distSq_sub_isTight :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) *
      ⨆ y : Ω_Y, ‖empCenteredCrossCovOp M (fun i : Fin n ↦ X_seq i ω)
          (fun i : Fin n ↦ dist (Y_seq i ω) y ^ 2) -
        RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ dist (Y_0 ω') y ^ 2) P‖) := by
  obtain ⟨C, hC0, -, -, hb, hl⟩ := dist_and_distSq_bdd_lip (Ω_Y := Ω_Y) hdud.1
    (Y_0 (nonempty_of_isProbabilityMeasure P).some)
  exact sup_empCenteredCrossCovOp_sub_isTight_of_lipschitz M hker_meas hXY_indep hXY_ident hdiag
    hdud (fun y z ↦ dist z y ^ 2) (sq_nonneg C) (mul_nonneg zero_le_two hC0)
    (fun _ ↦ (continuous_id.dist continuous_const).pow 2) hb hl

/-- Uniform $O_P(n^{-1/2})$ tightness of `empCenteredCrossCovOp` for unsquared-distance responses
`V(y) = d_Y(Y, y)` under finite Dudley metric entropy and `E[κ(X_0, X_0)] < ∞`. -/
theorem sup_empCenteredCrossCovOp_dist_sub_isTight :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ √(n : ℝ) *
      ⨆ y : Ω_Y, ‖empCenteredCrossCovOp M (fun i : Fin n ↦ X_seq i ω)
          (fun i : Fin n ↦ dist (Y_seq i ω) y) -
        RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ dist (Y_0 ω') y) P‖) := by
  obtain ⟨C, hC0, hb, hl, -, -⟩ := dist_and_distSq_bdd_lip (Ω_Y := Ω_Y) hdud.1
    (Y_0 (nonempty_of_isProbabilityMeasure P).some)
  exact sup_empCenteredCrossCovOp_sub_isTight_of_lipschitz M hker_meas hXY_indep hXY_ident hdiag
    hdud (fun y z ↦ dist z y) hC0 zero_le_one
    (fun _ ↦ continuous_id.dist continuous_const) hb hl

end UniformCrossCov

end DudleyCrossCov

/-! ### 4. Tikhonov Regression Operator Convergence Rates -/

section TikhonovRates

section RegOpDefs

variable {Ω_X : Type*} (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [RKHS ℝ M Ω_X ℝ] {n : ℕ} (X : Fin n → Ω_X) (u : Fin n → ℝ)
  {ε : ℝ} (hε : 0 < ε)

/-- Empirical Tikhonov-regularized regression operator `(Σ̂_XX + ε I)⁻¹ ∘ Σ̂_{Xu} : ℝ →L[ℝ] M`. -/
def empRegOp : ℝ →L[ℝ] M :=
  (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
    (isPositive_empCenteredCovOp M X) hε).symm.toContinuousLinearMap.comp
    (empCenteredCrossCovOp M X u)

/-- Definitional unfolding of `empRegOp`. -/
theorem empRegOp_def :
    empRegOp M X u hε = (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
      (isPositive_empCenteredCovOp M X) hε).symm.toContinuousLinearMap.comp
      (empCenteredCrossCovOp M X u) := by rfl

/-- Evaluating `empRegOp` at `1 : ℝ` yields `(Σ̂_XX + ε I)⁻¹ (Σ̂_{Xu} 1)`. -/
@[simp, grind =]
theorem empRegOp_apply_one :
    empRegOp M X u hε 1 = (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X)
      (isPositive_empCenteredCovOp M X) hε).symm (empCenteredCrossCovVec M X u) := by
  rw [empRegOp_def, comp_apply, ContinuousLinearEquiv.coe_coe, empCenteredCrossCovOp_apply_one]

end RegOpDefs

/-- Operator norm of `T - rankOne ℝ v 1` on `ℝ →L[ℝ] M` equals `‖T 1 - v‖`. -/
theorem norm_empRegOp_sub_rankOne_eq {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] (T : ℝ →L[ℝ] M) (v : M) :
    ‖T - InnerProductSpace.rankOne ℝ v (1 : ℝ)‖ = ‖T 1 - v‖ := by
  rw [opNorm_real_eq_norm_apply_one, sub_apply, InnerProductSpace.rankOne_apply,
    RCLike.inner_apply, conj_trivial, one_mul, one_smul]

/-- Tikhonov regression convergence rate `α_n = ε_n ^ β + ε_n⁻¹ * n ^ (-1/2)`. -/
def tikhonovRate (β : ℝ) (ε : ℕ → ℝ) (n : ℕ) : ℝ :=
  ε n ^ β + (ε n)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `tikhonovRate`. -/
theorem tikhonovRate_def (β : ℝ) (ε : ℕ → ℝ) (n : ℕ) :
    tikhonovRate β ε n = ε n ^ β + (ε n)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Guarded upper-boundedness of `y ↦ ‖empRegOp M X_emp (u_emp y) hε - rankOne ℝ (r y) 1‖`
whenever the cross-covariance residual and `r y` are uniformly bounded. -/
theorem bddAbove_range_norm_empRegOp_sub {Ω_X Ω_Y : Type*} {M : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {n : ℕ} (X_emp : Fin n → Ω_X) (u_emp : Ω_Y → Fin n → ℝ) {ε : ℝ} (hε : 0 < ε)
    {B : ℝ} (hu_emp_bd : ∀ y i, |u_emp y i| ≤ B) (r : Ω_Y → M) {C_r : ℝ}
    (hr_bd : ∀ y, ‖r y‖ ≤ C_r) :
    BddAbove (Set.range fun y : Ω_Y ↦
      ‖empRegOp M X_emp (u_emp y) hε - InnerProductSpace.rankOne ℝ (r y) (1 : ℝ)‖) := by
  refine ⟨ε⁻¹ * (max B 0 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖empCenteredFeature M X_emp i‖)) + C_r, ?_⟩
  rintro _ ⟨y, rfl⟩; dsimp only
  rw [norm_empRegOp_sub_rankOne_eq, empRegOp_apply_one, ← empCenteredCrossCovOp_apply_one]
  refine (norm_sub_le _ _).trans (add_le_add (((ContinuousLinearMap.posAddSmulEquiv
    (empCenteredCovOp M X_emp) (isPositive_empCenteredCovOp M X_emp)
    hε).symm.toContinuousLinearMap.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.opNorm_posAddSmulEquiv_symm_le _ _ hε) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (by
      rw [empCenteredCrossCovOp_apply_one, empCenteredCrossCovVec_def]
      exact norm_inv_smul_sum_smul_le (fun i ↦ (hu_emp_bd y i).trans (le_max_left B 0)) _)
      (inv_nonneg.mpr hε.le)))) (hr_bd y))

section UniformTikhonov

variable {Ω Ω_X Ω_Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω_X] [PseudoMetricSpace Ω_Y] [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y]
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [RKHS ℝ M Ω_X ℝ] {X_seq : ℕ → Ω → Ω_X} {Y_seq : ℕ → Ω → Ω_Y} {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y}
variable (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
  (hXY_indep : iIndepFun (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P)
  (hXY_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ (X_seq i ω, Y_seq i ω))
    (fun ω ↦ (X_0 ω, Y_0 ω)) P P)
  (hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P)
  (hdud : HasFiniteDudleyEntropy Ω_Y)
include hker_meas hXY_indep hXY_ident hdiag2 hdud

private lemma sup_empRegOp_sub_isTight_of_lipschitz
    (g : Ω_Y → Ω_Y → ℝ) {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hg_cont : ∀ y : Ω_Y, Continuous (g y))
    (hg_bdd : ∀ y z : Ω_Y, |g y z| ≤ B)
    (hg_lip : ∀ y₁ y₂ z : Ω_Y, |g y₁ z - g y₂ z| ≤ L * dist y₁ y₂)
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M} {β : ℝ}
    (hsmooth : IsMercerSourceSmooth M X_0 (fun y ω ↦ g y (Y_0 ω)) P b lam r β)
    {ε : ℕ → ℝ} (hε : ∀ n : ℕ, 0 < ε n) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ (tikhonovRate β ε n)⁻¹ *
      ⨆ y : Ω_Y, ‖empRegOp M (fun i : Fin n ↦ X_seq i ω)
          (fun i : Fin n ↦ g y (Y_seq i ω)) (hε n) -
        InnerProductSpace.rankOne ℝ (r y) (1 : ℝ)‖) := by
  let y₀ : Ω_Y := Y_0 (nonempty_of_isProbabilityMeasure P).some; have : Nonempty Ω_Y := ⟨y₀⟩
  have hX_id : ∀ i : ℕ, IdentDistrib (X_seq i) X_0 P P := fun i ↦ (hXY_ident i).comp measurable_fst
  have hX0_aem : AEMeasurable X_0 P := (hX_id 0).aemeasurable_snd
  have hker_cm := hker_meas.aestronglyMeasurable.comp_aemeasurable hX0_aem
  have hdiag1 := integrable_kernel_diag_of_sq M hker_meas hX0_aem hdiag2
  have hA_pos := RKHS.isPositive_centeredCovOp M
    (RKHS.integrable_rankOne_kerFun_centered_self M hker_cm hdiag1)
  obtain ⟨w, hw⟩ := exists_source_vec_of_isMercerSourceSmooth M hsmooth
  have hr_bd := norm_le_of_isMercerSourceSmooth M hsmooth
  rcases hsmooth with ⟨hβ0, hβ1, hlam, _, heig, _, hsol, _⟩
  let C_w : ℝ := √(∑' j : ℕ, lam j ^ 2); let C_r : ℝ := C_w ^ β * C_w
  have hCw_nn : 0 ≤ C_w := Real.sqrt_nonneg _; have hCr_nn : 0 ≤ C_r := by positivity
  have hT_cross := sup_empCenteredCrossCovOp_sub_isTight_of_lipschitz M hker_meas hXY_indep
    hXY_ident hdiag1 hdud g hB hL hg_cont hg_bdd hg_lip
  have hT_cov := (isTightFamily_norm_iff P atTop _).mpr (empCenteredCovOp_opNorm_sub_isTight M
    hker_meas (hXY_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)) hX_id hdiag2)
  refine ((hT_cross.add (hT_cov.const_smul C_r)).add (isTightFamily_const atTop
    (Y := fun _ : Ω ↦ C_w) aestronglyMeasurable_const.norm.aemeasurable)).of_norm_le_mul
    (C := 1) zero_le_one (eventually_atTop.mpr ⟨1, fun n hn ↦ Eventually.of_forall fun ω ↦ ?_⟩)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0; have hεn : 0 < ε n := hε n
  have hα_pos : 0 < tikhonovRate β ε n := by rw [tikhonovRate_def]; positivity
  have hcoef1 : (tikhonovRate β ε n)⁻¹ * (ε n)⁻¹ ≤ √(n : ℝ) := by
    rw [← div_eq_inv_mul, div_le_iff₀ hα_pos, tikhonovRate_def, mul_add, mul_left_comm (√(n : ℝ)),
      Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
    exact le_add_of_nonneg_left (by positivity)
  have hcoef2 : (tikhonovRate β ε n)⁻¹ * (ε n) ^ β ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one hα_pos, tikhonovRate_def]
    exact le_add_of_nonneg_right (by positivity)
  have hg_mP : ∀ y : Ω_Y, AEStronglyMeasurable (fun ω' ↦ g y (Y_0 ω')) P := fun y ↦
    ((hg_cont y).measurable.comp_aemeasurable
      (measurable_snd.comp_aemeasurable (hXY_ident 0).aemeasurable_snd)).aestronglyMeasurable
  let X_emp := fun i : Fin n ↦ X_seq i ω
  let supCross := ⨆ z : Ω_Y, ‖empCenteredCrossCovOp M X_emp (fun i ↦ g z (Y_seq i ω)) -
    RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ g z (Y_0 ω')) P‖
  have hbdd_cross := bddAbove_range_norm_empCenteredCrossCovOp_sub M hker_cm hdiag1
    (fun y ω' ↦ g y (Y_0 ω')) (fun y ω' ↦ hg_bdd y (Y_0 ω')) hg_mP
    X_emp (fun y i ↦ g y (Y_seq i ω)) (fun y i ↦ hg_bdd y (Y_seq i ω))
  have hbdd_reg := bddAbove_range_norm_empRegOp_sub X_emp (fun y i ↦ g y (Y_seq i ω)) (hε n)
    (fun y i ↦ hg_bdd y (Y_seq i ω)) r hr_bd
  have hsup_le : (⨆ y : Ω_Y, ‖empRegOp M X_emp (fun i ↦ g y (Y_seq i ω)) (hε n) -
        InnerProductSpace.rankOne ℝ (r y) (1 : ℝ)‖) ≤ (ε n)⁻¹ * supCross +
      (ε n)⁻¹ * C_r * ‖empCenteredCovOp M X_emp - RKHS.centeredCovOp M X_0 P‖ +
      (ε n) ^ β * C_w := ciSup_le fun y ↦ by
    rw [norm_empRegOp_sub_rankOne_eq, empRegOp_apply_one]
    have hcross_eq : ‖empCenteredCrossCovVec M X_emp (fun i ↦ g y (Y_seq i ω)) -
          RKHS.centeredCovOp M X_0 P (r y)‖ =
        ‖empCenteredCrossCovOp M X_emp (fun i ↦ g y (Y_seq i ω)) -
          RKHS.centeredCrossCovOp M X_0 (fun ω' ↦ g y (Y_0 ω')) P‖ := by
      rw [hsol y, opNorm_real_eq_norm_apply_one, sub_apply, empCenteredCrossCovOp_apply_one]
    exact (ContinuousLinearMap.norm_posAddSmulEquiv_symm_sub_le b hA_pos
      (isPositive_empCenteredCovOp M X_emp) hlam heig hεn hβ0 hβ1 (hw y).2 _).trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hcross_eq ▸ le_ciSup hbdd_cross y)
        (inv_nonneg.mpr hεn.le)) ((mul_le_mul_of_nonneg_left (hr_bd y)
        (by positivity)).trans_eq (by ring))) (mul_le_mul_of_nonneg_left (hw y).1 (by positivity)))
  have hcross_nn := iSup_norm_nonneg y₀ hbdd_cross; have hreg_nn := iSup_norm_nonneg y₀ hbdd_reg
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.mpr hα_pos.le)).trans ?_
  rw [mul_add, mul_add]
  simp only [smul_eq_mul, norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef1 hcross_nn
  · calc (tikhonovRate β ε n)⁻¹ * ((ε n)⁻¹ * C_r *
          ‖empCenteredCovOp M X_emp - RKHS.centeredCovOp M X_0 P‖)
        = C_r * ((tikhonovRate β ε n)⁻¹ * (ε n)⁻¹ *
          ‖empCenteredCovOp M X_emp - RKHS.centeredCovOp M X_0 P‖) := by ring
      _ ≤ C_r * (√(n : ℝ) *
          ‖empCenteredCovOp M (fun i ↦ X_seq i ω) - RKHS.centeredCovOp M X_0 P‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef1 (norm_nonneg _)) hCr_nn
  · rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hcoef2 hCw_nn).trans_eq (one_mul C_w)

/-- Uniform $O_P(\alpha_n)$ convergence rate of the Tikhonov-regularized empirical regression
operator `empRegOp` for squared-distance responses `U(y) = d_Y(Y, y)²`. -/
theorem sup_empRegOp_distSq_sub_isTight
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M} {β : ℝ}
    (hsmooth : IsMercerSourceSmooth M X_0 (fun y ω ↦ dist (Y_0 ω) y ^ 2) P b lam r β)
    {ε : ℕ → ℝ} (hε : ∀ n : ℕ, 0 < ε n) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ (tikhonovRate β ε n)⁻¹ *
      ⨆ y : Ω_Y, ‖empRegOp M (fun i : Fin n ↦ X_seq i ω)
          (fun i : Fin n ↦ dist (Y_seq i ω) y ^ 2) (hε n) -
        InnerProductSpace.rankOne ℝ (r y) (1 : ℝ)‖) := by
  obtain ⟨C, hC0, -, -, hb, hl⟩ := dist_and_distSq_bdd_lip (Ω_Y := Ω_Y) hdud.1
    (Y_0 (nonempty_of_isProbabilityMeasure P).some)
  exact sup_empRegOp_sub_isTight_of_lipschitz M hker_meas hXY_indep hXY_ident hdiag2 hdud
    (fun y z ↦ dist z y ^ 2) (sq_nonneg C) (mul_nonneg zero_le_two hC0)
    (fun _ ↦ (continuous_id.dist continuous_const).pow 2) hb hl hsmooth hε

/-- Uniform $O_P(\alpha_n)$ convergence rate of the Tikhonov-regularized empirical regression
operator `empRegOp` for unsquared-distance responses `V(y) = d_Y(Y, y)`. -/
theorem sup_empRegOp_dist_sub_isTight
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M} {β : ℝ}
    (hsmooth : IsMercerSourceSmooth M X_0 (fun y ω ↦ dist (Y_0 ω) y) P b lam r β)
    {ε : ℕ → ℝ} (hε : ∀ n : ℕ, 0 < ε n) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦ (tikhonovRate β ε n)⁻¹ *
      ⨆ y : Ω_Y, ‖empRegOp M (fun i : Fin n ↦ X_seq i ω)
          (fun i : Fin n ↦ dist (Y_seq i ω) y) (hε n) -
        InnerProductSpace.rankOne ℝ (r y) (1 : ℝ)‖) := by
  obtain ⟨C, hC0, hb, hl, -, -⟩ := dist_and_distSq_bdd_lip (Ω_Y := Ω_Y) hdud.1
    (Y_0 (nonempty_of_isProbabilityMeasure P).some)
  exact sup_empRegOp_sub_isTight_of_lipschitz M hker_meas hXY_indep hXY_ident hdiag2 hdud
    (fun y z ↦ dist z y) hC0 zero_le_one
    (fun _ ↦ continuous_id.dist continuous_const) hb hl hsmooth hε

end UniformTikhonov

end TikhonovRates

end Papers.arxiv_2310_07817
