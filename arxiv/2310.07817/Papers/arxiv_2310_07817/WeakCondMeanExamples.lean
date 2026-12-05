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

public import Papers.arxiv_2310_07817.WeakCondMeanCentered

/-!
# Linear-Kernel Weak Conditional Expectation and Separation Witnesses

This module formalizes Example 1 and concrete separation/agreement witnesses for Section 2 of
Bhattacharjee, Li, and Xue, *Nonlinear global Fréchet regression for random objects via weak
conditional expectation* (`draft3.tex`, lines 404–462): the linear
kernel $\kappa_X(x_1, x_2) = \langle x_1, x_2 \rangle$ on $\mathbb{R}^p$, recovery of affine
conditional expectations $E[U] + \Sigma_{UX} \Sigma_{XX}^{-1}(X - E[X])$, a binary witness
separating uncentered and centered weak conditional expectations when $\mathbbm{1}_X \notin M$,
and a discrete-kernel witness where $\mathbbm{1}_X \in M$ forces agreement.

## Main declarations

* `linearKernelEquiv`, `linearKernelEquiv_kerFun_one`, `linearKernelEquiv_symm_apply_eval`,
  `apply_eq_inner_linearKernelEquiv`, `linearKernel_centered_recovers_affine_condExp`.
* `uniformFinTwoMeasure`, `instIsProbabilityMeasureUniformFinTwo`,
  `linearKernel_example_uncentered_ne_centered`, `discreteKernel_const_one_mem_witness`.

## Source correspondence

In `draft3.tex` (Section 2, lines 404–462):
* Example 1 (`\label{eq:EUX}`, lines 404–446): `linearKernelEquiv`,
  `linearKernel_centered_recovers_affine_condExp`, `linearKernel_example_uncentered_ne_centered`.
* Theorem 2 witness:
  `discreteKernel_const_one_mem_witness`.

## Formalization Notes

* Minor source notation typo corrected quietly: Example 1 (`draft3.tex` line 408) writes
  $a \in \mathbb{R}^p$ for $a \in \mathbb{R}^q$.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2310_07817

/-! ### 5. Linear-Kernel Example and Nontrivial Separation & Agreement Witnesses -/

section LinearKernelExample

variable {p q : ℕ}

/-- Canonical linear isometry equivalence `M ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p)` for any complete real
scalar RKHS `M` on `EuclideanSpace ℝ (Fin p)` with linear reproducing kernel
`κ(x₁, x₂) = ⟪x₁, x₂⟫_ℝ`. -/
def linearKernelEquiv (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [CompleteSpace M] [RKHS ℝ M (EuclideanSpace ℝ (Fin p)) ℝ]
    (hk : ∀ x y : EuclideanSpace ℝ (Fin p), RKHS.kernel M x y 1 = ⟪x, y⟫_ℝ) :
    M ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) := by
  let e : Fin p → EuclideanSpace ℝ (Fin p) := EuclideanSpace.basisFun (Fin p) ℝ
  let invFun : EuclideanSpace ℝ (Fin p) → M :=
    fun a ↦ ∑ i : Fin p, a i • RKHS.kerFun M (e i) 1
  have hinv_eval : ∀ (a x : EuclideanSpace ℝ (Fin p)), invFun a x = ⟪a, x⟫_ℝ := fun a x ↦ by
    rw [← RKHS.inner_kerFun_one_real M (invFun a) x, PiLp.inner_apply]
    change ⟪∑ i : Fin p, a i • RKHS.kerFun M (e i) 1, RKHS.kerFun M x 1⟫_ℝ = _
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, RKHS.inner_kerFun_one_real, RKHS.kerFun_apply, hk]
    simp only [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul,
      RCLike.inner_apply, conj_trivial]
    ring
  have hinv_ker : ∀ x : EuclideanSpace ℝ (Fin p), invFun x = RKHS.kerFun M x 1 := fun x ↦
    RKHS.ext fun y ↦ by rw [hinv_eval, RKHS.kerFun_apply, hk y x, real_inner_comm]
  let toFun : M → EuclideanSpace ℝ (Fin p) := fun f ↦ WithLp.toLp 2 fun i : Fin p ↦ f (e i)
  have hleft : Function.LeftInverse invFun toFun := fun f ↦ RKHS.ext fun x ↦ by
    rw [hinv_eval, ← RKHS.inner_kerFun_one_real M f x, ← hinv_ker x, PiLp.inner_apply]
    change _ = ⟪f, ∑ i : Fin p, x i • RKHS.kerFun M (e i) 1⟫_ℝ
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, RKHS.inner_kerFun_one_real, RCLike.inner_apply, conj_trivial,
      mul_comm]
  have hright : Function.RightInverse invFun toFun := fun a ↦ by
    ext i
    simp only [toFun, hinv_eval, e, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  have hnorm_inv : ∀ a : EuclideanSpace ℝ (Fin p), ‖invFun a‖ = ‖a‖ := fun a ↦ by
    have hsq : ‖invFun a‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hinv_ker a, RKHS.inner_kerFun_one_real, RKHS.kerFun_apply,
        hk a a, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (invFun a), norm_nonneg a]
  exact
    { toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright
      map_add' := fun f g ↦ by ext i; simp [toFun]
      map_smul' := fun c f ↦ by ext i; simp [toFun]
      norm_map' := fun f ↦ by have h := hnorm_inv (toFun f); rw [hleft f] at h; exact h.symm }

@[simp, grind =]
theorem linearKernelEquiv_kerFun_one (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [CompleteSpace M] [RKHS ℝ M (EuclideanSpace ℝ (Fin p)) ℝ]
    (hk : ∀ x y : EuclideanSpace ℝ (Fin p), RKHS.kernel M x y 1 = ⟪x, y⟫_ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    linearKernelEquiv M hk (RKHS.kerFun M x 1) = x := by
  ext i
  change (RKHS.kerFun M x 1) (EuclideanSpace.basisFun (Fin p) ℝ i) = x i
  rw [RKHS.kerFun_apply, hk, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    RCLike.conj_to_real, one_mul]

@[simp, grind =]
theorem linearKernelEquiv_symm_apply_eval (M : Type*) [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M (EuclideanSpace ℝ (Fin p)) ℝ]
    (hk : ∀ x y : EuclideanSpace ℝ (Fin p), RKHS.kernel M x y 1 = ⟪x, y⟫_ℝ)
    (a x : EuclideanSpace ℝ (Fin p)) :
    (linearKernelEquiv M hk).symm a x = ⟪a, x⟫_ℝ := by
  rw [← RKHS.inner_kerFun_one_real M ((linearKernelEquiv M hk).symm a) x,
    ← (linearKernelEquiv M hk).inner_map_map, (linearKernelEquiv M hk).apply_symm_apply,
    linearKernelEquiv_kerFun_one]

/-- Every `f : M` in a linear-kernel RKHS evaluates as `f x = ⟪linearKernelEquiv M hk f, x⟫_ℝ`. -/
theorem apply_eq_inner_linearKernelEquiv (M : Type*) [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M (EuclideanSpace ℝ (Fin p)) ℝ]
    (hk : ∀ x y : EuclideanSpace ℝ (Fin p), RKHS.kernel M x y 1 = ⟪x, y⟫_ℝ)
    (f : M) (x : EuclideanSpace ℝ (Fin p)) :
    f x = ⟪linearKernelEquiv M hk f, x⟫_ℝ := by
  rw [← RKHS.inner_kerFun_one_real M f x, ← (linearKernelEquiv M hk).inner_map_map,
    linearKernelEquiv_kerFun_one]

/-- **Linear-kernel affine regression characterization**: on `EuclideanSpace ℝ (Fin p)` with linear
reproducing kernel `κ(x₁, x₂) = ⟪x₁, x₂⟫_ℝ` and an affine conditional mean model
`P[U | comap X] =ᵐ[P] fun ω ↦ a + L (X ω)`, the bounded operator
`R_c = (linearKernelEquiv M hk).symm ∘L L.adjoint` solves `Σ_XX (R_c α) = Σ_XU α` and its
centered weak conditional expectation recovers `a + L x = E(U) + L (x - E(X))` at every `x`,
whereas any bounded `R_XU` vanishes at `x = 0` and differs from `a + L x` at `0` when `a ≠ 0`. -/
theorem linearKernel_centered_recovers_affine_condExp {Ω : Type*} [MeasurableSpace Ω]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M (EuclideanSpace ℝ (Fin p)) ℝ]
    (hk : ∀ x y : EuclideanSpace ℝ (Fin p), RKHS.kernel M x y 1 = ⟪x, y⟫_ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin p)} {U : Ω → EuclideanSpace ℝ (Fin q)} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : Measurable X) (hX2 : MemLp X 2 P) (hU : Integrable U P)
    (hXU : Integrable (fun ω ↦ ‖X ω‖ * ‖U ω‖) P)
    (a : EuclideanSpace ℝ (Fin q))
    (L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (hmodel : P[U | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω ↦ a + L (X ω)) :
    let R_c : EuclideanSpace ℝ (Fin q) →L[ℝ] M :=
      (linearKernelEquiv M hk).symm.toContinuousLinearMap.comp L.adjoint
    (∀ α, RKHS.centeredCovOp M X P (R_c α) = RKHS.centeredCrossCovOp M X U P α) ∧
    (∀ x, weakCondExpAt R_c X U P x = a + L x) ∧
    (∀ x, weakCondExpAt R_c X U P x = (∫ ω, U ω ∂P) + L (x - ∫ ω, X ω ∂P)) ∧
    (∀ (R_XU : EuclideanSpace ℝ (Fin q) →L[ℝ] M),
      uncenteredWeakCondExpAt R_XU 0 = 0 ∧
        (a ≠ 0 → uncenteredWeakCondExpAt R_XU 0 ≠ weakCondExpAt R_c X U P 0)) := by
  let T := linearKernelEquiv M hk
  let R_c : EuclideanSpace ℝ (Fin q) →L[ℝ] M := T.symm.toContinuousLinearMap.comp L.adjoint
  have hmX : MeasurableSpace.comap X
      (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin p))) ≤ ‹MeasurableSpace Ω› :=
    hX.comap_le
  have hker_eq : (fun x : EuclideanSpace ℝ (Fin p) ↦ RKHS.kerFun M x 1) = T.symm :=
    funext fun x ↦ T.injective (by simp [T])
  have hmeas_ker : StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin p) ↦ RKHS.kerFun M x 1) := by
    rw [hker_eq]; exact T.symm.continuous.stronglyMeasurable
  have hmeas_X := aestronglyMeasurable_kerFun_comp M P hX hmeas_ker
  have hdiag : Integrable (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) P := by
    rw [show (fun ω ↦ RKHS.kernel M (X ω) (X ω) 1) = fun ω ↦ ‖X ω‖ ^ 2 from
      funext fun ω ↦ by rw [hk, real_inner_self_eq_norm_sq]]
    exact (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX2
  have hcross : Integrable (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) P := by
    rwa [show (fun ω ↦ Real.sqrt (RKHS.kernel M (X ω) (X ω) 1) * ‖U ω‖) =
      fun ω ↦ ‖X ω‖ * ‖U ω‖ from funext fun ω ↦ by
        rw [hk, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]]
  have hker_int := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hmeas_X hdiag
  have hccov_int := RKHS.integrable_rankOne_kerFun_centered_self M hmeas_X hdiag
  have hccross_int := RKHS.integrable_rankOne_kerFun_centered_cross M hmeas_X hdiag hcross hU
  have hX_int : Integrable X P := hX2.integrable one_le_two
  have hEU : ∫ ω, U ω ∂P = a + L (∫ ω, X ω ∂P) := by
    rw [← integral_condExp hmX, integral_congr_ae hmodel,
      integral_add (integrable_const a) (L.integrable_comp hX_int),
      integral_const, probReal_univ, one_smul, L.integral_comp_comm hX_int]
  have hRadj : ∀ x : EuclideanSpace ℝ (Fin p), R_c.adjoint (RKHS.kerFun M x 1) = L x := fun x ↦ by
    refine ext_inner_left ℝ fun α ↦ ?_
    rw [adjoint_inner_right, RKHS.inner_kerFun_one_real]
    change (T.symm (L.adjoint α)) x = ⟪α, L x⟫_ℝ
    rw [linearKernelEquiv_symm_apply_eval, adjoint_inner_left]
  have hsol : ∀ α, RKHS.centeredCovOp M X P (R_c α) = RKHS.centeredCrossCovOp M X U P α := by
    intro α
    refine ext_inner_left ℝ fun f ↦ ?_
    rw [RKHS.inner_centeredCovOp M hker_int hccov_int f (R_c α),
      RKHS.inner_centeredCrossCovOp M hker_int hU hccross_int f α]
    have hf_memLp := memLp_two_comp_of_integrable_kernel_diag M hX hmeas_ker hdiag f
    have hf_int : Integrable (fun ω ↦ f (X ω)) P := hf_memLp.integrable one_le_two
    have hR_memLp := memLp_two_comp_of_integrable_kernel_diag M hX hmeas_ker hdiag (R_c α)
    have hR_int : Integrable (fun ω ↦ R_c α (X ω)) P := hR_memLp.integrable one_le_two
    have hfR_int : Integrable (fun ω ↦ f (X ω) * R_c α (X ω)) P := hf_memLp.integrable_mul hR_memLp
    have hαU_int : Integrable (fun ω ↦ ⟪α, U ω⟫_ℝ) P := (innerSL ℝ α).integrable_comp hU
    have hf_int_U := integrable_comp_mul_inner M hX hmeas_ker hU.aestronglyMeasurable hcross f α
    have hUα_int : Integrable (fun ω ↦ ⟪U ω, α⟫_ℝ) P :=
      hαU_int.congr (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _)
    have hfUα_int : Integrable (fun ω ↦ f (X ω) * ⟪U ω, α⟫_ℝ) P :=
      hf_int_U.congr (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [real_inner_comm])
    have hR_eval : ∀ ω, R_c α (X ω) = ⟪α, L (X ω)⟫_ℝ := fun ω ↦ by
      change (T.symm (L.adjoint α)) (X ω) = ⟪α, L (X ω)⟫_ℝ
      rw [linearKernelEquiv_symm_apply_eval, adjoint_inner_left]
    have hcond_α : P[fun ω ↦ ⟪α, U ω⟫_ℝ | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω ↦ ⟪α, a⟫_ℝ + R_c α (X ω) := by
      filter_upwards [(innerSL ℝ α).comp_condExp_comm hU
          (m := MeasurableSpace.comap X inferInstance), hmodel] with ω h1ω h2ω
      have h1' : ⟪α, P[U | MeasurableSpace.comap X inferInstance] ω⟫_ℝ =
          P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X inferInstance] ω := h1ω
      rw [← h1', h2ω, inner_add_right, hR_eval ω]
    have hfU_eq : ∫ ω, f (X ω) * ⟪U ω, α⟫_ℝ ∂P =
        (∫ ω, f (X ω) ∂P) * ⟪α, a⟫_ℝ + ∫ ω, f (X ω) * R_c α (X ω) ∂P := by
      have hce : ∫ ω, f (X ω) *
            P[fun ω' ↦ ⟪α, U ω'⟫_ℝ | MeasurableSpace.comap X inferInstance] ω ∂P =
          ∫ ω, f (X ω) * (⟪α, a⟫_ℝ + R_c α (X ω)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hcond_α] with ω hω
        simp only [hω]
      have hsp : (fun ω ↦ f (X ω) * (⟪α, a⟫_ℝ + R_c α (X ω))) =
          fun ω ↦ f (X ω) * ⟪α, a⟫_ℝ + f (X ω) * R_c α (X ω) := funext fun ω ↦ by ring
      rw [← integral_mul_condExp_inner M hX hmeas_ker hcross hU f α, hce, hsp,
        integral_add (hf_int.mul_const _) hfR_int, integral_mul_const]
    have hμU_eq : ∫ ω', ⟪U ω', α⟫_ℝ ∂P = ⟪α, a⟫_ℝ + ∫ ω', R_c α (X ω') ∂P := by
      have h1 : ∫ ω', ⟪U ω', α⟫_ℝ ∂P = ∫ ω', ⟪α, U ω'⟫_ℝ ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _)
      rw [h1, ← integral_condExp hmX, integral_congr_ae hcond_α,
        integral_add (integrable_const _) hR_int, integral_const, probReal_univ, one_smul]
    rw [integral_sub_mean_mul_sub_mean hf_int hR_int hfR_int,
      integral_sub_mean_mul_sub_mean hf_int hUα_int hfUα_int, hfU_eq, hμU_eq]
    ring
  have hweak_aff : ∀ x, weakCondExpAt R_c X U P x = a + L x := fun x ↦ by
    rw [weakCondExpAt_def, hRadj x]
    simp_rw [hRadj]
    rw [hEU, L.integral_comp_comm hX_int]; abel
  refine ⟨hsol, hweak_aff, fun x ↦ by rw [hweak_aff x, hEU, map_sub]; abel, fun R_XU ↦ ?_⟩
  have hker0 : RKHS.kerFun M (0 : EuclideanSpace ℝ (Fin p)) 1 = 0 := by
    have hsq : ‖RKHS.kerFun M (0 : EuclideanSpace ℝ (Fin p)) 1‖ ^ 2 = 0 := by
      rw [RKHS.norm_sq_kerFun_one, hk, inner_zero_left]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hu0 : uncenteredWeakCondExpAt R_XU 0 = 0 := by
    rw [uncenteredWeakCondExpAt_eq_adjoint_kerFun, hker0, map_zero]
  refine ⟨hu0, fun ha ↦ ?_⟩
  rw [hu0, hweak_aff 0, map_zero, add_zero]
  exact ha.symm

/-- Uniform probability measure `(1/2) δ_0 + (1/2) δ_1` on `Fin 2`. -/
def uniformFinTwoMeasure : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- `uniformFinTwoMeasure` is a probability measure on `Fin 2`. -/
instance instIsProbabilityMeasureUniformFinTwo : IsProbabilityMeasure uniformFinTwoMeasure where
  measure_univ := by
    simp only [uniformFinTwoMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [one_div, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma integral_uniformFinTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 2 → E) :
    ∫ ω, f ω ∂uniformFinTwoMeasure = (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f 1 := by
  have hint0 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hint1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [uniformFinTwoMeasure, integral_add_measure hint0 hint1, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]

/-- **Concrete separation witness for Example 1 (`p = q = 1`)**: on `Ω = Fin 2` with uniform
probability measure, `X = (-1, 1)`, `U = 1 + X`, and the linear-kernel RKHS on
`EuclideanSpace ℝ (Fin 1)`, `ker M_XX = ⊥` and both regression operators exist and are bounded;
the centered weak conditional expectation recovers `P[U | comap X]` everywhere, whereas the
uncentered weak conditional expectation vanishes at `0` and fails to equal `P[U | comap X]` a.e. -/
theorem linearKernel_example_uncentered_ne_centered :
    let P := uniformFinTwoMeasure
    let oneVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let X : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun ω ↦ if ω = 0 then -oneVec else oneVec
    let U : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun ω ↦ oneVec + X ω
    ∃ (M : Type) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℝ M) (_ : CompleteSpace M)
      (_ : RKHS ℝ M (EuclideanSpace ℝ (Fin 1)) ℝ) (_ : SeparableSpace M)
      (R_XU R_c : EuclideanSpace ℝ (Fin 1) →L[ℝ] M),
      (∀ x y : EuclideanSpace ℝ (Fin 1), RKHS.kernel M x y 1 = ⟪x, y⟫_ℝ) ∧
      LinearMap.ker (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M) = ⊥ ∧
      (∀ α, RKHS.uncenteredCovOp M X P (R_XU α) = RKHS.uncenteredCrossCovOp M X U P α) ∧
      (∀ α, RKHS.centeredCovOp M X P (R_c α) = RKHS.centeredCrossCovOp M X U P α) ∧
      weakCondExp R_c X U P =ᵐ[P] P[U | MeasurableSpace.comap X inferInstance] ∧
      ¬ (uncenteredWeakCondExp R_XU X =ᵐ[P] P[U | MeasurableSpace.comap X inferInstance]) ∧
      uncenteredWeakCondExpAt R_XU 0 ≠ weakCondExpAt R_c X U P 0 := by
  let P := uniformFinTwoMeasure
  let oneVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let X : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun ω ↦ if ω = 0 then -oneVec else oneVec
  let U : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun ω ↦ oneVec + X ω
  have hpsd : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, y⟫_ℝ) :=
    TauCeti.posSemidef_of_inner_eq (fun _ _ ↦ rfl)
  obtain ⟨M, _, _, _, _, hk⟩ :=
    ((TauCeti.posSemidef_feature_rkhs_tfae
      (fun x y : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, y⟫_ℝ)).out 1 4).mp hpsd
  let T : M ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := linearKernelEquiv M hk
  have hsepM : SeparableSpace M := T.symm.surjective.denseRange.separableSpace T.symm.continuous
  let R_eq : EuclideanSpace ℝ (Fin 1) →L[ℝ] M := T.symm.toContinuousLinearMap
  have hX_inj : Function.Injective X := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
      simp only [X, oneVec, Fin.isValue] at h0; norm_num at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
      simp only [X, oneVec, Fin.isValue] at h0; norm_num at h0
  have hX_meas : Measurable X := measurable_of_finite X
  have hmX_top : MeasurableSpace.comap X inferInstance = (⊤ : MeasurableSpace (Fin 2)) :=
    le_antisymm le_top fun s _ ↦
      ⟨X '' s, (Set.toFinite (X '' s)).measurableSet, Set.preimage_image_eq s hX_inj⟩
  have hcond_eq : P[U | MeasurableSpace.comap X inferInstance] = U := by
    refine condExp_of_stronglyMeasurable (hm := hX_meas.comap_le) ?_ Integrable.of_finite
    rw [hmX_top]; exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hlin := linearKernel_centered_recovers_affine_condExp M hk hX_meas MemLp.of_discrete
    Integrable.of_finite Integrable.of_finite oneVec
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (Filter.EventuallyEq.of_eq hcond_eq)
  have hadj_id : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).adjoint =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    refine ContinuousLinearMap.ext fun α ↦ ext_inner_left ℝ fun β ↦ ?_
    rw [adjoint_inner_right, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  have hRc_eq : (linearKernelEquiv M hk).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).adjoint = R_eq := by
    rw [hadj_id]; rfl
  have hsol_c : ∀ α, RKHS.centeredCovOp M X P (R_eq α) = RKHS.centeredCrossCovOp M X U P α := by
    have h := hlin.1; rwa [hRc_eq] at h
  have hweak_aff : ∀ x, weakCondExpAt R_eq X U P x = oneVec + x := by
    have h := hlin.2.1; rwa [hRc_eq] at h
  have hfeval0 (f : M) : f (X 0) = -(T f 0) := by
    rw [apply_eq_inner_linearKernelEquiv M hk f (X 0)]; simp [T, X, oneVec, PiLp.inner_apply]
  have hfeval1 (f : M) : f (X 1) = T f 0 := by
    rw [apply_eq_inner_linearKernelEquiv M hk f (X 1)]; simp [T, X, oneVec, PiLp.inner_apply]
  have hMXX_id : RKHS.uncenteredCovOp M X P = ContinuousLinearMap.id ℝ M := by
    refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℝ fun f ↦ ?_
    rw [RKHS.inner_uncenteredCovOp M Integrable.of_finite f g, ContinuousLinearMap.id_apply,
      integral_uniformFinTwo, ← T.inner_map_map f g, hfeval0 f, hfeval1 f, hfeval0 g, hfeval1 g]
    simp only [smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
    ring
  have hker_bot : LinearMap.ker (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M) = ⊥ := by
    rw [hMXX_id]; ext f; simp
  have hsol_u : ∀ α, RKHS.uncenteredCovOp M X P (R_eq α) = RKHS.uncenteredCrossCovOp M X U P α := by
    intro α
    rw [hMXX_id, ContinuousLinearMap.id_apply]
    refine ext_inner_left ℝ fun f ↦ ?_
    rw [RKHS.inner_uncenteredCrossCovOp M Integrable.of_finite f α, integral_uniformFinTwo,
      ← T.inner_map_map f (R_eq α), show T (R_eq α) = α from T.apply_symm_apply α,
      hfeval0 f, hfeval1 f]
    have hU0 : ⟪U 0, α⟫_ℝ = 0 := by simp [U, X, oneVec]
    have hU1 : ⟪U 1, α⟫_ℝ = 2 * α 0 := by
      simp only [U, X, oneVec, Fin.isValue, one_ne_zero, ↓reduceIte, PiLp.inner_apply,
        Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, PiLp.add_apply]; ring
    simp only [hU0, hU1, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
      conj_trivial]; ring
  have ha_ne : oneVec ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp only [oneVec, PiLp.zero_apply] at h; norm_num at h
  have hsep0 : uncenteredWeakCondExpAt R_eq 0 ≠ weakCondExpAt R_eq X U P 0 := by
    have h := (hlin.2.2.2 R_eq).2 ha_ne; rwa [hRc_eq] at h
  have huncent_ne_ae :
      ¬ (uncenteredWeakCondExp R_eq X =ᵐ[P] P[U | MeasurableSpace.comap X inferInstance]) := by
    intro hae
    have hsupp : P ({0} : Set (Fin 2)) ≠ 0 := by simp [P, uniformFinTwoMeasure]
    have h0eq : uncenteredWeakCondExp R_eq X 0 =
        P[U | MeasurableSpace.comap X inferInstance] 0 := by
      by_contra hne
      have hsub : ({0} : Set (Fin 2)) ⊆
          {ω | uncenteredWeakCondExp R_eq X ω ≠
            P[U | MeasurableSpace.comap X inferInstance] ω} := fun ω hω ↦ by
        rw [Set.mem_singleton_iff.mp hω]; exact hne
      exact hsupp (measure_mono_null hsub hae)
    rw [hcond_eq, uncenteredWeakCondExp_apply] at h0eq
    have hu_at : uncenteredWeakCondExpAt R_eq (X 0) = X 0 := ext_inner_left ℝ fun α ↦ by
      rw [inner_uncenteredWeakCondExpAt]; exact linearKernelEquiv_symm_apply_eval M hk α (X 0)
    rw [hu_at] at h0eq
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0eq
    simp only [U, X, oneVec, ↓reduceIte, PiLp.add_apply, PiLp.neg_apply] at hc0; norm_num at hc0
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, hsepM, R_eq, R_eq, hk,
    hker_bot, hsol_u, hsol_c,
    Filter.EventuallyEq.of_eq (funext fun ω ↦ by rw [hcond_eq, weakCondExp_apply, hweak_aff]),
    huncent_ne_ae, hsep0⟩

/-- **Concrete active agreement witness (constant-one function in `M`)**: on `Ω = Ω_X = Fin 2`
with uniform probability measure, discrete kernel `κ(i, j) = δ_{ij}`, `X = id`, and
`U 0 = 0`, `U 1 = 2`, the constant-one function belongs to `M`, `ker M_XX = ⊥`, and the uncentered
and centered weak conditional expectations coincide everywhere. -/
theorem discreteKernel_const_one_mem_witness :
    let P := uniformFinTwoMeasure
    let X : Fin 2 → Fin 2 := id
    let U : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ WithLp.toLp 2 (fun _ ↦ if ω = 0 then (0 : ℝ) else 2)
    ∃ (M : Type) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℝ M) (_ : CompleteSpace M)
      (_ : RKHS ℝ M (Fin 2) ℝ)
      (R_XU R_c : EuclideanSpace ℝ (Fin 1) →L[ℝ] M),
      (∃ oneM : M, ∀ x : Fin 2, oneM x = 1) ∧
      LinearMap.ker (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M) = ⊥ ∧
      (∀ α, RKHS.uncenteredCovOp M X P (R_XU α) = RKHS.uncenteredCrossCovOp M X U P α) ∧
      (∀ α, RKHS.centeredCovOp M X P (R_c α) = RKHS.centeredCrossCovOp M X U P α) ∧
      (∀ x : Fin 2, uncenteredWeakCondExpAt R_XU x = weakCondExpAt R_c X U P x) ∧
      uncenteredWeakCondExp R_XU X = weakCondExp R_c X U P := by
  let P := uniformFinTwoMeasure
  let X : Fin 2 → Fin 2 := id
  let U : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun ω ↦ WithLp.toLp 2 (fun _ ↦ if ω = 0 then (0 : ℝ) else 2)
  let K : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  have hpsd : Matrix.PosSemidef K :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := fun i : Fin 2 ↦ EuclideanSpace.basisFun (Fin 2) ℝ i)
      fun i j ↦ by fin_cases i <;> fin_cases j <;>
        simp [K, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
  obtain ⟨M, _, _, _, _, hk⟩ := ((TauCeti.posSemidef_feature_rkhs_tfae K).out 1 4).mp hpsd
  have hone : ∃ oneM : M, ∀ x : Fin 2, oneM x = 1 :=
    ⟨RKHS.kerFun M 0 1 + RKHS.kerFun M 1 1, fun x ↦ by
      fin_cases x <;> simp [RKHS.kerFun_apply, hk, K]⟩
  have hker_int : Integrable (fun ω ↦ RKHS.kerFun M (X ω) 1) P := Integrable.of_finite
  have hker_bot : LinearMap.ker (RKHS.uncenteredCovOp M X P : M →ₗ[ℝ] M) = ⊥ := by
    ext f
    simp only [LinearMap.mem_ker, coe_coe, Submodule.mem_bot]
    refine ⟨fun hf ↦ ?_, fun hf ↦ by rw [hf, map_zero]⟩
    have h0 : ⟪f, RKHS.uncenteredCovOp M X P f⟫_ℝ = 0 := by rw [hf, inner_zero_right]
    rw [RKHS.inner_uncenteredCovOp M Integrable.of_finite f f, integral_uniformFinTwo] at h0
    simp only [X, id_eq, smul_eq_mul] at h0
    have hf0 : f 0 = 0 := by nlinarith [mul_self_nonneg (f 0), mul_self_nonneg (f 1)]
    have hf1 : f 1 = 0 := by nlinarith [mul_self_nonneg (f 0), mul_self_nonneg (f 1)]
    exact RKHS.ext fun x ↦ by fin_cases x <;> simp [hf0, hf1]
  let R_u : EuclideanSpace ℝ (Fin 1) →L[ℝ] M :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap).smulRight
        ((2 : ℝ) • RKHS.kerFun M 1 1)
  have hRu_apply : ∀ (α : EuclideanSpace ℝ (Fin 1)) (x : Fin 2),
      R_u α x = if x = 0 then 0 else 2 * α 0 := fun α x ↦ by
    change (α 0 • ((2 : ℝ) • RKHS.kerFun M 1 1)) x = _
    fin_cases x
    · simp [RKHS.kerFun_apply, hk, K]
    · simp [RKHS.kerFun_apply, hk, K]; ring
  have hsol_u : ∀ α, RKHS.uncenteredCovOp M X P (R_u α) = RKHS.uncenteredCrossCovOp M X U P α := by
    intro α
    refine ext_inner_left ℝ fun f ↦ ?_
    rw [RKHS.inner_uncenteredCovOp M Integrable.of_finite f (R_u α),
      RKHS.inner_uncenteredCrossCovOp M Integrable.of_finite f α,
      integral_uniformFinTwo, integral_uniformFinTwo]
    simp only [X, id_eq, hRu_apply, U, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
      conj_trivial, smul_eq_mul, ↓reduceIte, Fin.isValue, one_ne_zero]; ring
  have hsol_c : ∀ α, RKHS.centeredCovOp M X P (R_u α) = RKHS.centeredCrossCovOp M X U P α := by
    intro α
    refine ext_inner_left ℝ fun f ↦ ?_
    rw [RKHS.inner_centeredCovOp M hker_int Integrable.of_finite f (R_u α),
      RKHS.inner_centeredCrossCovOp M hker_int Integrable.of_finite Integrable.of_finite f α]
    have hRHS_eq : ∀ ω : Fin 2, ⟪U ω, α⟫_ℝ = R_u α (X ω) := fun ω ↦ by
      fin_cases ω
      · simp [U, X, hRu_apply, PiLp.inner_apply]
      · have h10 : ((1 : Fin 2) : Fin 2) ≠ 0 := by decide
        change ⟪U 1, α⟫_ℝ = R_u α 1
        simp only [U, hRu_apply, h10, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_one,
          RCLike.inner_apply, conj_trivial]; ring
    simp_rw [hRHS_eq]
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, R_u, R_u, hone, hker_bot,
    hsol_u, hsol_c,
    uncenteredWeakCondExpAt_eq_weakCondExpAt_of_const_one_mem M hker_int.aestronglyMeasurable
      Integrable.of_finite Integrable.of_finite Integrable.of_finite hsol_u hsol_c hker_bot hone,
    uncenteredWeakCondExp_eq_weakCondExp_of_const_one_mem M hker_int.aestronglyMeasurable
      Integrable.of_finite Integrable.of_finite Integrable.of_finite hsol_u hsol_c hker_bot hone⟩

end LinearKernelExample

end Papers.arxiv_2310_07817
