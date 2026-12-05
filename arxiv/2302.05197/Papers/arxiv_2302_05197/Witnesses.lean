module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Kereta, B. Jin, "On the Convergence of
   Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces", arXiv:2302.05197
   (v1), https://arxiv.org/abs/2302.05197. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2302_05197.ConditionalStabilityRates
public import Papers.arxiv_2302_05197.GeneralizedKaczmarz
public import Papers.arxiv_2302_05197.Regularisation

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

This module provides:
1. **Joint intended-domain non-vacuity witnesses** on the genuine 2-dimensional non-Hilbert Banach
   space `X = lp (fun _ : Fin 2 ↦ ℝ) 3` (`ℓ_3^2(ℝ)`, `p = 3`, `p^* = 3/2`) with `N = 2` Kaczmarz
   blocks and an i.i.d. uniform index process on `(ℕ → Fin 2, Measure.infinitePi ...)`:
   - `witness_ell3Fin2_non_degenerate_convergence`: jointly inhabits `as_convergence_kaczmarz`,
     `L1_convergence_kaczmarz`, `convergence_q_kaczmarz`, and `regularisation_property` with
     non-zero data `y = ![1, -1]` and non-zero solution `x† = (1, -1)`;
   - `witness_ell3Fin2_nonsmooth_codomain`: jointly inhabits `as_convergence_kaczmarz` and
     `L1_convergence_kaczmarz` on the genuinely **non-smooth** codomain `Y = Fin 2 → ℝ` (`ℓ_∞^2`,
     `¬ NormedSpace.IsSmoothNorm (Fin 2 → ℝ)`) using `dualitySelectionP 3`;
   - `witness_ell3Fin2_conditional_stability_and_exp_rate`: jointly inhabits
     `IsConditionallyStable`, `conditional_stability_rates`, and `const_stepsize_exp_rate`.
2. **Formalized errata counterexamples** (all on rank-`≥ 2` Banach spaces satisfying the standing
   and local assumptions of `arXiv:2302.05197v1`):
   - `erratum_dualityMapP_not_uniformContinuous`: `rem:dmap_properties`(iii) (`SGD.tex:274`),
     `J_3^X` is not globally `UniformContinuous` on `X = ℓ_3^2(ℝ)`;
   - `erratum_const_stepsize_exp_rate_exponent`: `SGD.tex:868-869`, the inverted exponent
     `(p^* / G_{p^*})^{p^* / p}` fails after `k = 1` step on `X = Y = ℓ_3^2(ℝ)`, `p = 3`;
   - `erratum_regularisation_without_range_closure`: `thm:regularisation_property` (`SGD.tex:940`),
     without `J_p^X(x_0) ∈ closure (range A^*)`, noisy iterates on `ℝ^2` from `x_0 = (0, 1)` with
     `A(x_0, x_1) = x_0` satisfy all other hypotheses yet fail to converge to `x† = 0`;
   - `erratum_rpow_subadditivity_gt_two`: `lem:uniform_bounded_on_filtration` (`SGD.tex:1353`),
     `‖x_k - x†‖^{p-1} ≤ ‖x_k‖^{p-1} + ‖x†‖^{p-1}` fails on `X = ℓ_3^2(ℝ)` for `p = 3 > 2`.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_05197

section IntendedDomainWitnesses

/-- `1 ≤ (3 : ℝ≥0∞)` for `ℓ_3^2(ℝ)` typeclass synthesis. -/
instance instFactOneLeThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The genuine non-Hilbert 2-dimensional Banach space `ℓ_3^2(ℝ)`. -/
abbrev Ell3Fin2 : Type := lp (fun _ : Fin 2 ↦ ℝ) 3

/-- Canonical probability space of i.i.d. uniform index sequences in `Fin 2`. -/
noncomputable def iidUniformFin2Measure : Measure (ℕ → Fin 2) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))

private instance instIsProbabilityMeasureUniformFin2 :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) :=
  ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩

private instance instIsProbabilityMeasureIidFin2 :
    IsProbabilityMeasure iidUniformFin2Measure := by
  dsimp only [iidUniformFin2Measure]
  infer_instance

/-- `ℓ_3^2(ℝ)` is `3`-convex. -/
theorem ell3Fin2_isPConvex : NormedSpace.IsPConvex Ell3Fin2 3 := by
  have h := lp.isPConvex (ι := Fin 2) (by norm_num : (1 : ℝ≥0∞) < 3) ENNReal.coe_ne_top
  rwa [ENNReal.toReal_ofNat, max_eq_left (by norm_num)] at h

/-- `ℓ_3^2(ℝ)` is `2`-smooth. -/
theorem ell3Fin2_isQSmooth : NormedSpace.IsQSmooth Ell3Fin2 2 := by
  have h := lp.isQSmooth (ι := Fin 2) (by norm_num : (1 : ℝ≥0∞) < 3) ENNReal.coe_ne_top
  rwa [ENNReal.toReal_ofNat, min_eq_right (by norm_num)] at h

private lemma conjExponent_three : Real.conjExponent 3 = 3 / 2 := by
  have hpq : (3 : ℝ).HolderConjugate (Real.conjExponent 3) :=
    Real.HolderConjugate.conjExponent (by norm_num)
  have hconj := hpq.inv_add_inv_eq_one
  have hq_ne : Real.conjExponent 3 ≠ 0 := hpq.symm.ne_zero
  field_simp [hq_ne] at hconj
  linarith

local instance instUniformConvexEll3Fin2 : UniformConvexSpace Ell3Fin2 :=
  ell3Fin2_isPConvex.uniformConvexSpace (by norm_num : (1 : ℝ) < 3)

local instance instIsSmoothNormEll3Fin2 : NormedSpace.IsSmoothNorm Ell3Fin2 :=
  ell3Fin2_isQSmooth.isSmoothNorm

local instance instIsUniformlySmoothEll3Fin2 : NormedSpace.IsUniformlySmooth Ell3Fin2 :=
  ell3Fin2_isQSmooth.isUniformlySmooth

local instance instIsSmoothNormStrongDualEll3Fin2 :
    NormedSpace.IsSmoothNorm (StrongDual ℝ Ell3Fin2) :=
  ell3Fin2_isPConvex.isSmoothNorm_strongDual (by norm_num : (1 : ℝ) < 3)

/-- Coordinate projection `x ↦ x i` on `ℓ_3^2(ℝ)`. -/
noncomputable def ell3CoordProj (i : Fin 2) : Ell3Fin2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (3 : ℝ≥0∞) ≠ 0) x i)

private lemma ell3CoordProj_apply (i : Fin 2) (x : Ell3Fin2) :
    ell3CoordProj i x = x i :=
  rfl

/-- Two-coordinate vector `(a, b)` in `ℓ_3^2(ℝ)`. -/
noncomputable def ell3Vec (a b : ℝ) : Ell3Fin2 :=
  ⟨![a, b], memℓp_gen (hasSum_fintype _).summable⟩

private lemma ell3Vec_apply_zero (a b : ℝ) : ell3Vec a b 0 = a := rfl

private lemma ell3Vec_apply_one (a b : ℝ) : ell3Vec a b 1 = b := rfl

private lemma norm_ell3Vec_zero (a : ℝ) : ‖ell3Vec a 0‖ = |a| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (3 : ℝ≥0∞).toReal),
    ENNReal.toReal_ofNat, tsum_fintype, Fin.sum_univ_two]
  simp only [ell3Vec_apply_zero, ell3Vec_apply_one, Real.norm_eq_abs, abs_zero,
    Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0), add_zero]
  rw [← Real.rpow_mul (abs_nonneg a)]
  norm_num

private lemma norm_zero_ell3Vec (b : ℝ) : ‖ell3Vec 0 b‖ = |b| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (3 : ℝ≥0∞).toReal),
    ENNReal.toReal_ofNat, tsum_fintype, Fin.sum_univ_two]
  simp only [ell3Vec_apply_zero, ell3Vec_apply_one, Real.norm_eq_abs, abs_zero,
    Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0), zero_add]
  rw [← Real.rpow_mul (abs_nonneg b)]
  norm_num

private lemma kaczmarzOp_ell3CoordProj_injective :
    Function.Injective (kaczmarzOp 2 ell3CoordProj) := by
  intro x z hxz
  ext i
  have hi := congrArg (fun w ↦ w i) hxz
  simpa [kaczmarzOp_apply, ell3CoordProj_apply] using hi

private noncomputable def ell3CoordInv : PiLp 2 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] Ell3Fin2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ell3Vec (y 0) (y 1)
      map_add' := fun y z ↦ by
        ext i
        fin_cases i <;> rfl
      map_smul' := fun c y ↦ by
        ext i
        fin_cases i <;> rfl }
    2
    (fun y ↦ by
      change ‖ell3Vec (y 0) (y 1)‖ ≤ 2 * ‖y‖
      have htri : ‖ell3Vec (y 0) (y 1)‖ ≤ |y 0| + |y 1| := by
        have h1 : ell3Vec (y 0) (y 1) = ell3Vec (y 0) 0 + ell3Vec 0 (y 1) := by
          ext i
          fin_cases i <;> simp [ell3Vec_apply_zero, ell3Vec_apply_one]
        rw [h1]
        exact (norm_add_le _ _).trans_eq (by rw [norm_ell3Vec_zero, norm_zero_ell3Vec])
      have hy0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
      have hy1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 1
      linarith)

private lemma ell3CoordInv_kaczmarzOp (x : Ell3Fin2) :
    ell3CoordInv (kaczmarzOp 2 ell3CoordProj x) = x := by
  ext i
  fin_cases i <;> rfl

private lemma precomp_kaczmarzOp_ell3CoordProj_range_top :
    ((ContinuousLinearMap.precomp ℝ (kaczmarzOp 2 ell3CoordProj) :
      StrongDual ℝ (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) →L[ℝ] StrongDual ℝ Ell3Fin2).range :
        Set (StrongDual ℝ Ell3Fin2)) = Set.univ := by
  ext f
  simp only [Set.mem_univ, iff_true]
  refine ⟨f.comp ell3CoordInv, ?_⟩
  ext x
  simp [ContinuousLinearMap.precomp_apply, ell3CoordInv_kaczmarzOp]

/-- Coordinate evaluation process `(k, ω) ↦ ω k` on `ℕ → Fin 2`. -/
def iidUniformFin2Idx : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k

private def iidUniformFin2Real : ℕ → (ℕ → Fin 2) → ℝ := fun k ω ↦ ((ω k : ℕ) : ℝ)

private lemma iidUniformFin2Real_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable (iidUniformFin2Real k) :=
  ((measurable_of_finite fun i : Fin 2 ↦ ((i : ℕ) : ℝ)).comp
    (measurable_pi_apply k)).stronglyMeasurable

private noncomputable def iidUniformFin2Filtration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2)) :=
  Filtration.natural iidUniformFin2Real iidUniformFin2Real_stronglyMeasurable

private lemma comap_fin2_eq_comap_real (k : ℕ) :
    MeasurableSpace.comap (iidUniformFin2Idx k) inferInstance =
      MeasurableSpace.comap (iidUniformFin2Real k) inferInstance := by
  have hinj : Function.Injective (fun i : Fin 2 ↦ ((i : ℕ) : ℝ)) :=
    fun _ _ hab ↦ Fin.ext (Nat.cast_injective hab)
  have htop : MeasurableSpace.comap (fun i : Fin 2 ↦ ((i : ℕ) : ℝ)) inferInstance = ⊤ := by
    ext s
    simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_top, iff_true]
    refine ⟨(fun i : Fin 2 ↦ ((i : ℕ) : ℝ)) '' s,
      (Set.toFinite _).measurableSet, hinj.preimage_image s⟩
  change MeasurableSpace.comap (iidUniformFin2Idx k) inferInstance =
    MeasurableSpace.comap ((fun i : Fin 2 ↦ ((i : ℕ) : ℝ)) ∘ iidUniformFin2Idx k) inferInstance
  rw [← MeasurableSpace.comap_comp, htop]
  rfl

private lemma iidUniformFin2_props :
    (∀ k, Measurable[iidUniformFin2Filtration k] (iidUniformFin2Idx k)) ∧
    (∀ k, ProbabilityTheory.Indep
      (MeasurableSpace.comap (iidUniformFin2Idx (k + 1)) inferInstance)
      (iidUniformFin2Filtration k) iidUniformFin2Measure) ∧
    (∀ k (j : Fin 2),
      iidUniformFin2Measure (iidUniformFin2Idx (k + 1) ⁻¹' {j}) = ((2 : ℕ) : ℝ≥0∞)⁻¹) := by
  have hind : iIndepFun iidUniformFin2Real iidUniformFin2Measure := by
    have hbase : iIndepFun iidUniformFin2Idx iidUniformFin2Measure :=
      iIndepFun_infinitePi fun _ ↦ measurable_id
    exact hbase.comp (fun _ (i : Fin 2) ↦ ((i : ℕ) : ℝ)) (fun _ ↦ measurable_of_finite _)
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k j ↦ ?_⟩
  · have hm : Measurable[iidUniformFin2Filtration k] (iidUniformFin2Real k) :=
      measurable_iff_comap_le.mpr (le_iSup₂_of_le k (le_rfl : k ≤ k) le_rfl)
    rw [measurable_iff_comap_le, comap_fin2_eq_comap_real k]
    exact measurable_iff_comap_le.mp hm
  · rw [comap_fin2_eq_comap_real (k + 1)]
    exact hind.indep_comap_natural_of_lt iidUniformFin2Real_stronglyMeasurable (Nat.lt_succ_self k)
  · have hmap : iidUniformFin2Measure.map (iidUniformFin2Idx (k + 1)) =
        Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) :=
      Measure.infinitePi_map_eval
        (μ := fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) (k + 1)
    have hmeas_j : MeasurableSet ({j} : Set (Fin 2)) := measurableSet_singleton j
    have h1 : (iidUniformFin2Measure.map (iidUniformFin2Idx (k + 1))) {j} =
        iidUniformFin2Measure (iidUniformFin2Idx (k + 1) ⁻¹' {j}) :=
      Measure.map_apply (measurable_pi_apply (k + 1)) hmeas_j
    rw [hmap] at h1
    rw [← h1, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ j)]
    simp

/-- **Joint intended-domain non-vacuity witness for `as_convergence_kaczmarz`,
`L1_convergence_kaczmarz`, `convergence_q_kaczmarz`, and `regularisation_property`** on the
genuine non-Hilbert Banach space `X = lp (fun _ : Fin 2 ↦ ℝ) 3` (`p = 3`, `N = 2`, `r = 2`,
non-zero data `y = ![1, -1]`, non-zero minimum-norm solution `x† = (1, -1)`, and polynomial
step sizes `μ_k = c₀ k^{-3/4}`). -/
theorem witness_ell3Fin2_non_degenerate_convergence :
    ∃ (y : Fin 2 → ℝ) (xDagger x₀ : Ell3Fin2) (μ : ℕ → ℝ) (yNoisy : ℝ → Fin 2 → ℝ)
      (k_stop : ℝ → ℕ),
      xDagger ≠ 0 ∧ x₀ ≠ xDagger ∧
      IsMinNormSolution (kaczmarzOp 2 ell3CoordProj) (WithLp.toLp 2 y) xDagger ∧
      (∀ᵐ ω ∂iidUniformFin2Measure,
        Tendsto (fun k ↦ bregman 3
          (sgdIterates 3 (NormedSpace.dualityMapP 3) ell3CoordProj y μ x₀ iidUniformFin2Idx k ω)
          xDagger) atTop (𝓝 0) ∧
        Tendsto (fun k ↦
          sgdIterates 3 (NormedSpace.dualityMapP 3) ell3CoordProj y μ x₀ iidUniformFin2Idx k ω)
          atTop (𝓝 xDagger)) ∧
      (∀ s : ℝ, 1 ≤ s → s ≤ 3 →
        Tendsto (fun k ↦
          ∫ ω, ‖sgdIterates 3 (NormedSpace.dualityMapP 3) ell3CoordProj y μ x₀
            iidUniformFin2Idx k ω - xDagger‖ ^ s ∂iidUniformFin2Measure) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂iidUniformFin2Measure,
        Tendsto (fun k ↦ bregman 3
          (sgdIterates 3 (NormedSpace.dualityMapP 2) ell3CoordProj y μ x₀ iidUniformFin2Idx k ω)
          xDagger) atTop (𝓝 0)) ∧
      Tendsto (fun δ : ℝ ↦
        ∫ ω, bregman 3 (sgdIterates 3 (NormedSpace.dualityMapP 3) ell3CoordProj (yNoisy δ) μ x₀
          iidUniformFin2Idx (k_stop δ) ω) xDagger ∂iidUniformFin2Measure)
        (𝓝[>] 0) (𝓝 0) := by
  have hp : (1 : ℝ) < 3 := by norm_num
  have hq2_lt : (1 : ℝ) < 2 := by norm_num
  have hjY3 : ∀ w : ℝ, NormedSpace.dualityMapP 3 w ∈ NormedSpace.dualitySetP 3 w :=
    NormedSpace.dualityMapP_mem_dualitySetP hp
  have hjY2 : ∀ w : ℝ, NormedSpace.dualityMapP 2 w ∈ NormedSpace.dualitySetP 2 w :=
    NormedSpace.dualityMapP_mem_dualitySetP hq2_lt
  have hX : NormedSpace.IsPConvex Ell3Fin2 3 := ell3Fin2_isPConvex
  have hpq : (3 : ℝ).HolderConjugate (Real.conjExponent 3) := Real.HolderConjugate.conjExponent hp
  obtain ⟨_, hG_ex⟩ := hX.exists_dual_bregman_constants hp
  obtain ⟨G, hG_pos, hG⟩ := hG_ex hpq
  let y : Fin 2 → ℝ := ![1, -1]
  let xDagger : Ell3Fin2 := ell3Vec 1 (-1)
  let x₀ : Ell3Fin2 := 0
  have hxDagger_ne : xDagger ≠ 0 := by
    intro h0
    have h1 : xDagger 0 = (0 : Ell3Fin2) 0 := congrArg (fun z ↦ z 0) h0
    simp [xDagger, ell3Vec_apply_zero] at h1
  have hx₀_ne : x₀ ≠ xDagger := hxDagger_ne.symm
  have hxDagger_sol : kaczmarzOp 2 ell3CoordProj xDagger = WithLp.toLp 2 y := by
    ext i
    fin_cases i <;>
      simp [kaczmarzOp_apply, ell3CoordProj_apply, xDagger, y,
        ell3Vec_apply_zero, ell3Vec_apply_one]
  have hxDagger : IsMinNormSolution (kaczmarzOp 2 ell3CoordProj) (WithLp.toLp 2 y) xDagger := by
    refine ⟨hxDagger_sol, fun z hz ↦ ?_⟩
    rw [kaczmarzOp_ell3CoordProj_injective (hz.trans hxDagger_sol.symm)]
  set qStar : ℝ := Real.conjExponent 3
  have hqStar_eq : qStar = 3 / 2 := conjExponent_three
  have hq_sub_pos : 0 < qStar - 1 := by linarith
  set Lmax : ℝ := maxBlockNorm ell3CoordProj
  set denom : ℝ := Lmax ^ qStar * (G / qStar) + 1
  have hdenom_pos : 0 < denom := by
    have : 0 ≤ Lmax ^ qStar * (G / qStar) :=
      mul_nonneg (Real.rpow_nonneg (maxBlockNorm_nonneg _) _) (div_nonneg hG_pos.le (by linarith))
    dsimp only [denom]
    linarith
  set c₀ : ℝ := (1 / (2 * denom)) ^ (1 / (qStar - 1))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  let μ : ℕ → ℝ := fun k ↦ c₀ * (k : ℝ) ^ (-(3 / 4 : ℝ))
  have hμ_nonneg : ∀ k, 0 ≤ μ k := fun k ↦
    mul_nonneg hc₀_pos.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hβ_low : 1 / qStar < (3 / 4 : ℝ) := by rw [hqStar_eq]; norm_num
  have hβ_lt1 : (3 / 4 : ℝ) < 1 := by norm_num
  obtain ⟨hμ_div, hμ_qStar⟩ := summable_polyStepsize hc₀_pos hp hβ_low hβ_lt1.le
  have hc₀_step :
      maxBlockNorm ell3CoordProj ^ Real.conjExponent 3 * (G / Real.conjExponent 3) *
        c₀ ^ (Real.conjExponent 3 - 1) < 1 / 2 := by
    change Lmax ^ qStar * (G / qStar) * c₀ ^ (qStar - 1) < 1 / 2
    have hpow : c₀ ^ (qStar - 1) = 1 / (2 * denom) := by
      dsimp only [c₀]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_sub_pos.ne', Real.rpow_one]
    rw [hpow]
    have hlt_denom : Lmax ^ qStar * (G / qStar) < denom := by dsimp only [denom]; linarith
    calc
      Lmax ^ qStar * (G / qStar) * (1 / (2 * denom))
        < denom * (1 / (2 * denom)) := mul_lt_mul_of_pos_right hlt_denom (by positivity)
      _ = 1 / 2 := by field_simp [hdenom_pos.ne']
  let yNoisy : ℝ → Fin 2 → ℝ := fun δ i ↦ y i + δ
  have hnoise : ∀ δ : ℝ, 0 < δ → ∀ i : Fin 2, ‖yNoisy δ i - y i‖ ≤ δ := fun δ hδ i ↦ by
    simp [yNoisy, Real.norm_eq_abs, abs_of_pos hδ]
  let k_stop : ℝ → ℕ := fun δ ↦ Nat.floor (δ ^ (-(1 : ℝ)))
  have hk_infty : Tendsto k_stop (𝓝[>] 0) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    have hpow_lim : Tendsto (fun δ : ℝ ↦ δ ^ (-(1 : ℝ))) (𝓝[>] 0) atTop := by
      have h1 : (fun δ : ℝ ↦ δ ^ (-(1 : ℝ))) = fun δ : ℝ ↦ δ⁻¹ := by
        ext δ; exact Real.rpow_neg_one δ
      rw [h1]; exact tendsto_inv_nhdsGT_zero
    filter_upwards [Filter.tendsto_atTop.mp hpow_lim (M : ℝ)] with δ hδ
    exact Nat.le_floor hδ
  have hk_rate : Tendsto (fun δ : ℝ ↦ (k_stop δ : ℝ) * δ ^ ((3 : ℝ) / (1 - (3 / 4 : ℝ))))
      (𝓝[>] 0) (𝓝 0) := by
    have hexp_eq : (3 : ℝ) / (1 - (3 / 4 : ℝ)) = 12 := by norm_num
    rw [hexp_eq]
    have h_up : ∀ δ : ℝ, 0 < δ → (k_stop δ : ℝ) * δ ^ (12 : ℝ) ≤ δ ^ (11 : ℝ) := by
      intro δ hδ
      have hfl : (k_stop δ : ℝ) ≤ δ ^ (-(1 : ℝ)) := Nat.floor_le (Real.rpow_nonneg hδ.le _)
      calc
        (k_stop δ : ℝ) * δ ^ (12 : ℝ) ≤ δ ^ (-(1 : ℝ)) * δ ^ (12 : ℝ) :=
          mul_le_mul_of_nonneg_right hfl (Real.rpow_nonneg hδ.le _)
        _ = δ ^ (-(1 : ℝ) + 12) := (Real.rpow_add hδ _ _).symm
        _ = δ ^ (11 : ℝ) := by norm_num
    have hlim11 : Tendsto (fun δ : ℝ ↦ δ ^ (11 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ ↦ δ ^ (11 : ℝ)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (11 : ℝ))) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).tendsto 0
      rw [Real.zero_rpow (by norm_num)] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hlim11
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hδ.le _)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact h_up δ hδ
  obtain ⟨_, ⟨C_step, hC_step_pos, hC_step_all⟩, hk_sum⟩ :=
    poly_stepsize_stopping_rule hp hG_pos (maxBlockNorm_nonneg _) hc₀_pos
      (by linarith : maxBlockNorm ell3CoordProj ^ Real.conjExponent 3 *
        (G / Real.conjExponent 3) * c₀ ^ (Real.conjExponent 3 - 1) < 1)
      hβ_low hβ_lt1 k_stop hk_rate
  have hμ_bound : ∀ k, maxBlockNorm ell3CoordProj ^ qStar * (G / qStar) *
      μ (k + 1) ^ (qStar - 1) ≤ 1 := fun k ↦ by
    have h1 := hC_step_all k
    dsimp only [μ, Lmax, qStar] at h1 ⊢
    push_cast at h1 ⊢
    linarith
  have hx₀_mem : NormedSpace.dualityMapP 3 x₀ ∈
      closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp 2 ell3CoordProj) :
        StrongDual ℝ (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) →L[ℝ] StrongDual ℝ Ell3Fin2).range :
          Set (StrongDual ℝ Ell3Fin2)) := by
    rw [precomp_kaczmarzOp_ell3CoordProj_range_top, closure_univ]
    trivial
  obtain ⟨h_adap, h_indep, h_unif⟩ := iidUniformFin2_props
  have has := (as_convergence_kaczmarz 2 hp hX hjY3 ell3CoordProj y xDagger hxDagger μ
    hμ_nonneg hμ_div hμ_qStar x₀ iidUniformFin2Filtration iidUniformFin2Measure iidUniformFin2Idx
    h_adap h_indep h_unif).2.2 hx₀_mem
  have hL1 := (L1_convergence_kaczmarz 2 hp hX hG hjY3 ell3CoordProj y xDagger hxDagger μ
    hμ_nonneg hμ_div hμ_qStar hμ_bound x₀ hx₀_mem iidUniformFin2Filtration iidUniformFin2Measure
    iidUniformFin2Idx h_adap h_indep h_unif).2.1
  have hq2 := (convergence_q_kaczmarz 2 hp hq2_lt le_rfl hX hG hjY2 ell3CoordProj y xDagger
    hxDagger μ hμ_nonneg hμ_div hμ_qStar hμ_bound x₀ iidUniformFin2Filtration
    iidUniformFin2Measure iidUniformFin2Idx h_adap h_indep h_unif).2.2 hx₀_mem
  have hreg := regularisation_property 2 hp hX hG hC_step_pos hjY3 ell3CoordProj y xDagger
    hxDagger yNoisy hnoise μ hμ_nonneg hμ_div hμ_qStar hC_step_all x₀ hx₀_mem
    iidUniformFin2Filtration iidUniformFin2Measure iidUniformFin2Idx h_adap h_indep h_unif
    k_stop hk_infty hk_sum
  exact ⟨y, xDagger, x₀, μ, yNoisy, k_stop, hxDagger_ne, hx₀_ne, hxDagger, has, hL1,
    hq2.1.mono fun _ h ↦ h.1, hreg⟩

/-- Diagonal coordinate-embedding block operators `A_i : ℓ_3^2(ℝ) →L[ℝ] (Fin 2 → ℝ)` into the
non-smooth codomain `ℓ_∞^2(ℝ)`. -/
noncomputable def ell3BlockInf (i : Fin 2) : Ell3Fin2 →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x j ↦ if j = i then x i else 0
      map_add' := fun x z ↦ by
        ext j
        by_cases h : j = i <;> simp [h]
      map_smul' := fun c x ↦ by
        ext j
        by_cases h : j = i <;> simp [h] }
    1
    (fun x ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro j
      change ‖if j = i then x i else 0‖ ≤ ‖x‖
      split_ifs
      · exact lp.norm_apply_le_norm (by norm_num : (3 : ℝ≥0∞) ≠ 0) x i
      · simp)

/-- **Joint intended-domain non-vacuity witness on a non-smooth codomain `Y = ℓ_∞^2(ℝ)`**:
with `X = lp (fun _ : Fin 2 ↦ ℝ) 3` (`p = 3`) and `Y = Fin 2 → ℝ` (`¬ IsSmoothNorm (Fin 2 → ℝ)`),
using the measurable/classical selection `dualitySelectionP 3`, `as_convergence_kaczmarz` and
`L1_convergence_kaczmarz` hold on non-zero data `y` and non-zero solution `x† = (1, -1)`. -/
theorem witness_ell3Fin2_nonsmooth_codomain :
    ¬ NormedSpace.IsSmoothNorm (Fin 2 → ℝ) ∧
    ∃ (y : Fin 2 → Fin 2 → ℝ) (xDagger x₀ : Ell3Fin2) (μ : ℕ → ℝ),
      xDagger ≠ 0 ∧ x₀ ≠ xDagger ∧
      IsMinNormSolution (kaczmarzOp 2 ell3BlockInf) (WithLp.toLp 2 y) xDagger ∧
      (∀ᵐ ω ∂iidUniformFin2Measure,
        Tendsto (fun k ↦ bregman 3
          (sgdIterates 3 (dualitySelectionP 3) ell3BlockInf y μ x₀ iidUniformFin2Idx k ω)
          xDagger) atTop (𝓝 0) ∧
        Tendsto (fun k ↦
          sgdIterates 3 (dualitySelectionP 3) ell3BlockInf y μ x₀ iidUniformFin2Idx k ω)
          atTop (𝓝 xDagger)) ∧
      (∀ s : ℝ, 1 ≤ s → s ≤ 3 →
        Tendsto (fun k ↦
          ∫ ω, ‖sgdIterates 3 (dualitySelectionP 3) ell3BlockInf y μ x₀
            iidUniformFin2Idx k ω - xDagger‖ ^ s ∂iidUniformFin2Measure) atTop (𝓝 0)) := by
  refine ⟨NormedSpace.not_isSmoothNorm_pi_fin_two, ?_⟩
  have hp : (1 : ℝ) < 3 := by norm_num
  have hjY : ∀ w : Fin 2 → ℝ, dualitySelectionP 3 w ∈ NormedSpace.dualitySetP 3 w :=
    dualitySelectionP_mem_dualitySetP hp
  have hX : NormedSpace.IsPConvex Ell3Fin2 3 := ell3Fin2_isPConvex
  have hpq : (3 : ℝ).HolderConjugate (Real.conjExponent 3) := Real.HolderConjugate.conjExponent hp
  obtain ⟨_, hG_ex⟩ := hX.exists_dual_bregman_constants hp
  obtain ⟨G, hG_pos, hG⟩ := hG_ex hpq
  let xDagger : Ell3Fin2 := ell3Vec 1 (-1)
  let y : Fin 2 → Fin 2 → ℝ := fun i ↦ ell3BlockInf i xDagger
  let x₀ : Ell3Fin2 := 0
  have hxDagger_ne : xDagger ≠ 0 := by
    intro h0
    have h1 : xDagger 0 = (0 : Ell3Fin2) 0 := congrArg (fun z ↦ z 0) h0
    simp [xDagger, ell3Vec_apply_zero] at h1
  have hxDagger_sol : kaczmarzOp 2 ell3BlockInf xDagger = WithLp.toLp 2 y := by
    ext i j; rfl
  have hxDagger : IsMinNormSolution (kaczmarzOp 2 ell3BlockInf) (WithLp.toLp 2 y) xDagger := by
    refine ⟨hxDagger_sol, fun z hz ↦ ?_⟩
    have heq : z = xDagger := by
      ext i
      have hi := congrArg (fun w ↦ w i i) (hz.trans hxDagger_sol.symm)
      simpa [kaczmarzOp_apply, ell3BlockInf, LinearMap.mkContinuous_apply] using hi
    rw [heq]
  set qStar : ℝ := Real.conjExponent 3
  have hqStar_eq : qStar = 3 / 2 := conjExponent_three
  set denom : ℝ := maxBlockNorm ell3BlockInf ^ qStar * (G / qStar) + 1
  have hdenom_pos : 0 < denom := by
    have : 0 ≤ maxBlockNorm ell3BlockInf ^ qStar * (G / qStar) :=
      mul_nonneg (Real.rpow_nonneg (maxBlockNorm_nonneg _) _) (div_nonneg hG_pos.le (by linarith))
    dsimp only [denom]; linarith
  set c₀ : ℝ := (1 / (2 * denom)) ^ (1 / (qStar - 1))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  let μ : ℕ → ℝ := fun k ↦ c₀ * (k : ℝ) ^ (-(3 / 4 : ℝ))
  have hμ_nonneg : ∀ k, 0 ≤ μ k := fun k ↦
    mul_nonneg hc₀_pos.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hβ_low : 1 / Real.conjExponent 3 < (3 / 4 : ℝ) := by
    change 1 / qStar < 3 / 4
    rw [hqStar_eq]
    norm_num
  obtain ⟨hμ_div, hμ_qStar⟩ := summable_polyStepsize hc₀_pos hp hβ_low (by norm_num)
  have hμ_bound : ∀ k, maxBlockNorm ell3BlockInf ^ qStar * (G / qStar) *
      μ (k + 1) ^ (qStar - 1) ≤ 1 := fun k ↦ by
    have hle1 : ((k + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_cast; omega) (by norm_num)
    have hμ_le : μ (k + 1) ≤ c₀ := by
      dsimp only [μ]
      exact mul_le_of_le_one_right hc₀_pos.le hle1
    have hpow_le : μ (k + 1) ^ (qStar - 1) ≤ 1 / (2 * denom) := by
      have h1 : μ (k + 1) ^ (qStar - 1) ≤ c₀ ^ (qStar - 1) :=
        Real.rpow_le_rpow (hμ_nonneg (k + 1)) hμ_le (by linarith)
      have h2 : c₀ ^ (qStar - 1) = 1 / (2 * denom) := by
        dsimp only [c₀]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
      rwa [h2] at h1
    have hnn : 0 ≤ maxBlockNorm ell3BlockInf ^ qStar * (G / qStar) :=
      mul_nonneg (Real.rpow_nonneg (maxBlockNorm_nonneg _) _) (div_nonneg hG_pos.le (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hpow_le hnn
    have hlt_d : maxBlockNorm ell3BlockInf ^ qStar * (G / qStar) ≤ denom := by
      dsimp only [denom]; linarith
    have hd_half : denom * (1 / (2 * denom)) = 1 / 2 := by field_simp [hdenom_pos.ne']
    have hprod_le : maxBlockNorm ell3BlockInf ^ qStar * (G / qStar) * (1 / (2 * denom)) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hlt_d (by positivity)).trans_eq hd_half
    linarith
  have hx₀_mem : NormedSpace.dualityMapP 3 x₀ ∈
      closure ((ContinuousLinearMap.precomp ℝ (kaczmarzOp 2 ell3BlockInf) :
        StrongDual ℝ (PiLp 2 (fun _ : Fin 2 ↦ Fin 2 → ℝ)) →L[ℝ] StrongDual ℝ Ell3Fin2).range :
          Set (StrongDual ℝ Ell3Fin2)) := by
    dsimp only [x₀]
    rw [NormedSpace.dualityMapP_zero]
    exact subset_closure ⟨0, map_zero _⟩
  obtain ⟨h_adap, h_indep, h_unif⟩ := iidUniformFin2_props
  have has := (as_convergence_kaczmarz 2 hp hX hjY ell3BlockInf y xDagger hxDagger μ
    hμ_nonneg hμ_div hμ_qStar x₀ iidUniformFin2Filtration iidUniformFin2Measure iidUniformFin2Idx
    h_adap h_indep h_unif).2.2 hx₀_mem
  have hL1 := (L1_convergence_kaczmarz 2 hp hX hG hjY ell3BlockInf y xDagger hxDagger μ
    hμ_nonneg hμ_div hμ_qStar hμ_bound x₀ hx₀_mem iidUniformFin2Filtration iidUniformFin2Measure
    iidUniformFin2Idx h_adap h_indep h_unif).2.1
  exact ⟨y, xDagger, x₀, μ, hxDagger_ne, hxDagger_ne.symm, hxDagger, has, hL1⟩

/-- **Joint intended-domain non-vacuity witness for `IsConditionallyStable`,
`conditional_stability_rates`, and `const_stepsize_exp_rate`** on the non-Hilbert Banach space
`X = lp (fun _ : Fin 2 ↦ ℝ) 3` (`p = 3`, `α = 1`, `C₁ = 3 / 4`, `x₀ = (1, -1) ≠ 0`). -/
theorem witness_ell3Fin2_conditional_stability_and_exp_rate :
    ∃ (x₀ : Ell3Fin2) (μ₀ G : ℝ),
      x₀ ≠ 0 ∧ 0 < μ₀ ∧ 0 < G ∧
      IsConditionallyStable 2 ell3CoordProj 0 3 1 (3 / 4) ∧
      ∀ k : ℕ,
        ∫ ω, bregman 3 (sgdIterates 3 (NormedSpace.dualityMapP 3) ell3CoordProj (fun _ ↦ 0)
          (fun _ ↦ μ₀) x₀ iidUniformFin2Idx k ω) 0 ∂iidUniformFin2Measure ≤
          (1 - (2 : ℝ) ^ (-(3 : ℝ)) * maxBlockNorm ell3CoordProj ^ (-(3 : ℝ)) *
            (Real.conjExponent 3 / G) ^ (3 / Real.conjExponent 3) *
            kaczmarzNormConst 2 2 3 * (3 / 4)) ^ k *
            bregman 3 x₀ 0 := by
  have hp : (1 : ℝ) < 3 := by norm_num
  have hjY : ∀ w : ℝ, NormedSpace.dualityMapP 3 w ∈ NormedSpace.dualitySetP 3 w :=
    NormedSpace.dualityMapP_mem_dualitySetP hp
  have hX : NormedSpace.IsPConvex Ell3Fin2 3 := ell3Fin2_isPConvex
  have hpq : (3 : ℝ).HolderConjugate (Real.conjExponent 3) := Real.HolderConjugate.conjExponent hp
  obtain ⟨G, hG_pos, hG⟩ := (hX.exists_dual_bregman_constants hp).2 hpq
  have hstab : IsConditionallyStable 2 ell3CoordProj 0 3 1 (3 / 4) := by
    intro x
    rw [Real.rpow_one, map_zero, sub_zero, bregman_eq_add_sub hp]
    have hbreg : (3 - 1) / 3 * ‖x‖ ^ (3 : ℝ) + ‖(0 : Ell3Fin2)‖ ^ (3 : ℝ) / 3 -
        NormedSpace.dualityMapP 3 x (0 : Ell3Fin2) = 2 / 3 * ‖x‖ ^ (3 : ℝ) := by
      rw [norm_zero, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0), zero_div, add_zero,
        map_zero, sub_zero]
      ring
    rw [hbreg]
    have hnorm3 : ‖x‖ ^ (3 : ℝ) = |x 0| ^ (3 : ℝ) + |x 1| ^ (3 : ℝ) := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (3 : ℝ≥0∞).toReal) x
      rw [ENNReal.toReal_ofNat, tsum_fintype, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs] using h
    have hcoord0 : |x 0| ≤ ‖kaczmarzOp 2 ell3CoordProj x‖ := by
      have h := PiLp.norm_apply_le (kaczmarzOp 2 ell3CoordProj x) 0
      simpa [kaczmarzOp_apply, ell3CoordProj_apply, Real.norm_eq_abs] using h
    have hcoord1 : |x 1| ≤ ‖kaczmarzOp 2 ell3CoordProj x‖ := by
      have h := PiLp.norm_apply_le (kaczmarzOp 2 ell3CoordProj x) 1
      simpa [kaczmarzOp_apply, ell3CoordProj_apply, Real.norm_eq_abs] using h
    have hpow0 : |x 0| ^ (3 : ℝ) ≤ ‖kaczmarzOp 2 ell3CoordProj x‖ ^ (3 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hcoord0 (by norm_num)
    have hpow1 : |x 1| ^ (3 : ℝ) ≤ ‖kaczmarzOp 2 ell3CoordProj x‖ ^ (3 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hcoord1 (by norm_num)
    have hinv : ((3 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
    rw [hinv, hnorm3]
    linarith
  set qStar : ℝ := Real.conjExponent 3
  have hqStar_eq : qStar = 3 / 2 := conjExponent_three
  have hL_pos : 0 < maxBlockNorm ell3CoordProj := by
    have h0 : ‖ell3CoordProj 0‖ ≤ maxBlockNorm ell3CoordProj :=
      norm_le_maxBlockNorm ell3CoordProj 0
    have h1 : (1 : ℝ) ≤ ‖ell3CoordProj 0‖ := by
      have heval := (ell3CoordProj 0).le_opNorm (ell3Vec 1 0)
      have hnorm_v : ‖ell3Vec 1 0‖ = 1 := by simp [norm_ell3Vec_zero]
      have hval : ‖ell3CoordProj 0 (ell3Vec 1 0)‖ = 1 := by
        simp [ell3CoordProj_apply, ell3Vec_apply_zero]
      rwa [hval, hnorm_v, mul_one] at heval
    linarith
  set μ₀ : ℝ := (qStar / (2 * maxBlockNorm ell3CoordProj ^ qStar * G)) ^ (1 / (qStar - 1))
  have hμ₀_pos : 0 < μ₀ := Real.rpow_pos_of_pos (by positivity) _
  have hμ_eq :
      1 - maxBlockNorm ell3CoordProj ^ qStar * (G / qStar) * μ₀ ^ (qStar - 1) = 1 / 2 := by
    have hpow : μ₀ ^ (qStar - 1) = qStar / (2 * maxBlockNorm ell3CoordProj ^ qStar * G) := by
      dsimp only [μ₀]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
    rw [hpow]
    have hL_ne : maxBlockNorm ell3CoordProj ^ qStar ≠ 0 :=
      (Real.rpow_pos_of_pos hL_pos _).ne'
    have hq_ne : qStar ≠ 0 := by linarith
    field_simp [hL_ne, hq_ne, hG_pos.ne']
    ring
  let x₀ : Ell3Fin2 := ell3Vec 1 (-1)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have h1 : x₀ 0 = (0 : Ell3Fin2) 0 := congrArg (fun z ↦ z 0) h0
    simp [x₀, ell3Vec_apply_zero] at h1
  obtain ⟨h_adap, h_indep, h_unif⟩ := iidUniformFin2_props
  refine ⟨x₀, μ₀, G, hx₀_ne, hμ₀_pos, hG_pos, hstab, fun k ↦ ?_⟩
  exact const_stepsize_exp_rate 2 hp (by norm_num) hμ₀_pos hG hjY ell3CoordProj (fun _ ↦ 0) 0
    (fun _ ↦ by simp) hstab hμ_eq x₀ iidUniformFin2Filtration iidUniformFin2Measure
    iidUniformFin2Idx h_adap h_indep h_unif k

end IntendedDomainWitnesses

section ErrataCounterexamples

local instance instUniformConvexEll3Err : UniformConvexSpace Ell3Fin2 :=
  ell3Fin2_isPConvex.uniformConvexSpace (by norm_num : (1 : ℝ) < 3)

local instance instIsSmoothNormEll3Err : NormedSpace.IsSmoothNorm Ell3Fin2 :=
  ell3Fin2_isQSmooth.isSmoothNorm

local instance instIsUniformlySmoothEll3Err : NormedSpace.IsUniformlySmooth Ell3Fin2 :=
  ell3Fin2_isQSmooth.isUniformlySmooth

local instance instIsSmoothNormStrongDualEll3Err :
    NormedSpace.IsSmoothNorm (StrongDual ℝ Ell3Fin2) :=
  ell3Fin2_isPConvex.isSmoothNorm_strongDual (by norm_num : (1 : ℝ) < 3)

local instance instIsSmoothNormStrongDualEucl2 :
    NormedSpace.IsSmoothNorm (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :=
  (NormedSpace.isPConvex_iff.mpr
    ⟨1, InnerProductSpace.isPConvexWith_two_one (H := EuclideanSpace ℝ (Fin 2))⟩
  ).isSmoothNorm_strongDual (by norm_num : (1 : ℝ) < 2)

private lemma dualityMapP_ell3Vec_pos {t : ℝ} (ht : 0 < t) :
    NormedSpace.dualityMapP 3 (ell3Vec t 0) (ell3Vec 1 0) = t ^ 2 := by
  have hp : (1 : ℝ) < 3 := by norm_num
  have hsmul : ell3Vec t 0 = t • ell3Vec 1 0 := by
    ext i
    fin_cases i <;> simp [ell3Vec_apply_zero, ell3Vec_apply_one]
  have hnorm1 : ‖ell3Vec 1 0‖ = 1 := by simp [norm_ell3Vec_zero]
  rw [hsmul, NormedSpace.dualityMapP_smul_of_nonneg hp ht.le, smul_apply,
    smul_eq_mul, NormedSpace.dualityMapP_apply_self hp, hnorm1, Real.one_rpow, mul_one]
  norm_num

/-- **Counterexample to `rem:dmap_properties`(iii) (`SGD.tex:274`)**:
on the 2-dimensional `3`-convex and `2`-smooth Banach space `X = ℓ_3^2(ℝ)`, `dualityMapP 3` is
uniformly continuous on bounded sets (`NormedSpace.uniformContinuousOn_dualityMapP`), not globally
`UniformContinuous`. -/
theorem erratum_dualityMapP_not_uniformContinuous :
    NormedSpace.IsPConvex Ell3Fin2 3 ∧
    NormedSpace.IsUniformlySmooth Ell3Fin2 ∧
    ¬ UniformContinuous (NormedSpace.dualityMapP (E := Ell3Fin2) 3) := by
  refine ⟨ell3Fin2_isPConvex, inferInstance, fun hunif ↦ ?_⟩
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif 1 zero_lt_one
  set n : ℕ := Nat.ceil (2 / δ) + 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hn_gt : 2 / δ < (n : ℝ) := by
    have hceil : 2 / δ ≤ Nat.ceil (2 / δ) := Nat.le_ceil _
    have hsucc : (Nat.ceil (2 / δ) : ℝ) < (n : ℝ) := by
      dsimp only [n]; push_cast; linarith
    exact lt_of_le_of_lt hceil hsucc
  set x : Ell3Fin2 := ell3Vec ((n : ℝ) + δ / 2) 0
  set y : Ell3Fin2 := ell3Vec (n : ℝ) 0
  have hdist_xy : dist x y < δ := by
    rw [dist_eq_norm]
    have hsub : x - y = ell3Vec (δ / 2) 0 := by
      ext i
      fin_cases i <;> simp [x, y, ell3Vec_apply_zero, ell3Vec_apply_one]
    rw [hsub, norm_ell3Vec_zero, abs_of_pos (by positivity)]
    linarith
  have hdist_J := hδ hdist_xy
  have hJx : NormedSpace.dualityMapP 3 x (ell3Vec 1 0) = ((n : ℝ) + δ / 2) ^ 2 :=
    dualityMapP_ell3Vec_pos (by positivity)
  have hJy : NormedSpace.dualityMapP 3 y (ell3Vec 1 0) = (n : ℝ) ^ 2 :=
    dualityMapP_ell3Vec_pos hn_pos
  have hnorm1 : ‖ell3Vec 1 0‖ = 1 := by simp [norm_ell3Vec_zero]
  have hop := (NormedSpace.dualityMapP 3 x - NormedSpace.dualityMapP 3 y).le_opNorm (ell3Vec 1 0)
  rw [sub_apply, hJx, hJy, hnorm1, mul_one, Real.norm_eq_abs, ← dist_eq_norm] at hop
  have hdiff : ((n : ℝ) + δ / 2) ^ 2 - (n : ℝ) ^ 2 = (n : ℝ) * δ + δ ^ 2 / 4 := by ring
  have hnδ : (2 : ℝ) < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn_gt
  have habs : 2 < |((n : ℝ) + δ / 2) ^ 2 - (n : ℝ) ^ 2| := by
    rw [hdiff, abs_of_pos (by positivity)]
    linarith [sq_pos_of_pos hδ_pos]
  linarith

/-- **Counterexample to `SGD.tex:868-869` (`const_stepsize_exp_rate` exponent)**:
on `X = Y = ℓ_3^2(ℝ)`, `N = 1`, `r = 3`, `p = 3` (`p^* = 3/2`, `p / p^* = 2`, `p^* / p = 1/2`),
with a genuine dual Bregman smoothness constant `G ≥ 100` (`IsQSmoothBregmanWith`), `A 0 = id`,
`y 0 = 0`, `x† = 0`, `x₀ = (1, 0)`, `C₁ = 3 / 2`, and `μ₀ = (p^* / (2 G))^2` satisfying all
hypotheses of `const_stepsize_exp_rate`, the paper's inverted exponent `(p^* / G)^{p^* / p}` fails
at step `k = 1`. -/
theorem erratum_const_stepsize_exp_rate_exponent :
    let A : Fin 1 → Ell3Fin2 →L[ℝ] Ell3Fin2 := fun _ ↦ ContinuousLinearMap.id ℝ Ell3Fin2
    let pStar : ℝ := Real.conjExponent 3
    let x₀ : Ell3Fin2 := ell3Vec 1 0
    ∃ G μ₀ : ℝ,
      0 < μ₀ ∧
      NormedSpace.IsPConvex Ell3Fin2 3 ∧
      NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ Ell3Fin2) pStar G ∧
      1 - maxBlockNorm A ^ pStar * (G / pStar) * μ₀ ^ (pStar - 1) = 1 / 2 ∧
      IsConditionallyStable 3 A 0 3 1 (3 / 2) ∧
      (1 - (2 : ℝ) ^ (-(3 : ℝ)) * maxBlockNorm A ^ (-(3 : ℝ)) *
        (pStar / G) ^ (pStar / 3) * kaczmarzNormConst 1 3 3 * (3 / 2)) ^ 1 *
          bregman 3 x₀ 0 <
        bregman 3 (sgdStep 3 (NormedSpace.dualityMapP 3) A (fun _ ↦ 0) μ₀ 0 x₀) 0 := by
  intro A pStar x₀
  have hp : (1 : ℝ) < 3 := by norm_num
  have hpq : (3 : ℝ).HolderConjugate pStar := Real.HolderConjugate.conjExponent hp
  have hpStar_eq : pStar = 3 / 2 := conjExponent_three
  obtain ⟨G₀, hG₀_pos, hG₀⟩ := (ell3Fin2_isPConvex.exists_dual_bregman_constants hp).2 hpq
  set G : ℝ := max G₀ 100
  have hG100 : 100 ≤ G := le_max_right G₀ 100
  have hG_pos : 0 < G := by linarith
  have hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ Ell3Fin2) pStar G := by
    rw [NormedSpace.isQSmoothBregmanWith_iff] at hG₀ ⊢
    refine ⟨hG_pos, fun ξ η ↦ (hG₀.2 ξ η).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left G₀ 100) hpq.symm.pos.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hL : maxBlockNorm A = 1 := by
    rw [maxBlockNorm_def]
    simp only [Finset.univ_unique, Finset.sup'_singleton, A]
    refine le_antisymm ContinuousLinearMap.norm_id_le ?_
    have heval := (ContinuousLinearMap.id ℝ Ell3Fin2).le_opNorm x₀
    have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀, norm_ell3Vec_zero]
    rwa [ContinuousLinearMap.id_apply, hx₀_norm, mul_one] at heval
  have hCN : kaczmarzNormConst 1 3 3 = 1 := by
    rw [kaczmarzNormConst_eq_inv_of_le 1 (Or.inl (by norm_num))]
    norm_num
  set μ₀ : ℝ := (3 / (4 * G)) ^ 2
  have hμ₀_pos : 0 < μ₀ := by positivity
  have hμ₀_lt1 : μ₀ < 1 := by
    dsimp only [μ₀]
    have h1 : 3 / (4 * G) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 3) (by positivity : 0 < 4 * G)]
  have hμ_eq : 1 - maxBlockNorm A ^ pStar * (G / pStar) * μ₀ ^ (pStar - 1) = 1 / 2 := by
    rw [hL, hpStar_eq, Real.one_rpow, one_mul]
    have hsub : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    rw [hsub]
    have hpow : μ₀ ^ (1 / 2 : ℝ) = 3 / (4 * G) := by
      dsimp only [μ₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow]
    field_simp [hG_pos.ne']
    ring
  have hstab : IsConditionallyStable 3 A 0 3 1 (3 / 2) := by
    intro x
    rw [Real.rpow_one, map_zero, sub_zero, bregman_eq_add_sub hp]
    have hbreg : (3 - 1) / 3 * ‖x‖ ^ (3 : ℝ) + ‖(0 : Ell3Fin2)‖ ^ (3 : ℝ) / 3 -
        NormedSpace.dualityMapP 3 x (0 : Ell3Fin2) = 2 / 3 * ‖x‖ ^ (3 : ℝ) := by
      rw [norm_zero, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0), zero_div, add_zero,
        map_zero, sub_zero]
      ring
    have hnorm : ‖kaczmarzOp 3 A x‖ = ‖x‖ := by
      rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (3 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat,
        Finset.univ_unique, Finset.sum_singleton, kaczmarzOp_apply]
      simp only [A, ContinuousLinearMap.id_apply]
      rw [← Real.rpow_mul (norm_nonneg x)]
      norm_num
    rw [hbreg, hnorm]
    norm_num
  refine ⟨G, μ₀, hμ₀_pos, ell3Fin2_isPConvex, hG, hμ_eq, hstab, ?_⟩
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀, norm_ell3Vec_zero]
  have hbreg_0 : bregman 3 x₀ 0 = 2 / 3 := by
    rw [bregman_eq_add_sub hp, hx₀_norm, Real.one_rpow, norm_zero,
      Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0), zero_div, add_zero, map_zero, sub_zero]
    norm_num
  have hstep1 : sgdStep 3 (NormedSpace.dualityMapP 3) A (fun _ ↦ 0) μ₀ 0 x₀ =
      ((1 - μ₀) ^ (1 / 2 : ℝ)) • x₀ := by
    rw [sgdStep_def, stochGrad_def]
    have harg : NormedSpace.dualityMapP 3 x₀ -
        μ₀ • ((ContinuousLinearMap.precomp ℝ (A 0)) (NormedSpace.dualityMapP 3 (A 0 x₀ - 0))) =
        (1 - μ₀) • NormedSpace.dualityMapP 3 x₀ := by
      ext z
      simp [A, sub_mul]
    rw [harg]
    have h1m_pos : 0 < 1 - μ₀ := by linarith
    have hJ_smul : NormedSpace.dualityMapP 3 (((1 - μ₀) ^ (1 / 2 : ℝ)) • x₀) =
        (1 - μ₀) • NormedSpace.dualityMapP 3 x₀ := by
      rw [NormedSpace.dualityMapP_smul_of_nonneg hp (by positivity), ← Real.rpow_mul h1m_pos.le]
      norm_num
    rw [← hJ_smul]
    exact dualInvMap_dualityMapP hp _
  have hbreg_1 : bregman 3 (sgdStep 3 (NormedSpace.dualityMapP 3) A (fun _ ↦ 0) μ₀ 0 x₀) 0 =
      2 / 3 * (1 - μ₀) ^ (3 / 2 : ℝ) := by
    rw [hstep1, bregman_eq_add_sub hp, norm_smul, Real.norm_eq_abs, hx₀_norm, mul_one,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith),
      norm_zero, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0), zero_div, add_zero, map_zero, sub_zero]
    norm_num
  rw [hbreg_0, hbreg_1, hL, hCN, hpStar_eq, pow_one, Real.one_rpow, mul_one, mul_one]
  have h1m_pow : 1 - 2 * μ₀ ≤ (1 - μ₀) ^ (3 / 2 : ℝ) := by
    have hsq_le : (1 - μ₀) ^ (2 : ℝ) ≤ (1 - μ₀) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by norm_num)
    rw [Real.rpow_two] at hsq_le
    nlinarith [sq_nonneg μ₀]
  have hrpow_gt : 3 / (2 * G) < ((3 / 2 : ℝ) / G) ^ ((3 / 2 : ℝ) / 3) := by
    have hdiv_eq : (3 / 2 : ℝ) / G = 3 / (2 * G) := by ring
    have hexp_eq : (3 / 2 : ℝ) / 3 = 1 / 2 := by norm_num
    rw [hdiv_eq, hexp_eq]
    have ht_pos : 0 < 3 / (2 * G) := by positivity
    have ht_lt1 : 3 / (2 * G) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    simpa using Real.rpow_lt_rpow_of_exponent_gt ht_pos ht_lt1 (by norm_num : (1 / 2 : ℝ) < 1)
  have h2pow : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by norm_num
  rw [h2pow]
  have hrat_le : 2 * μ₀ ≤ (1 / 8 : ℝ) * (3 / (2 * G)) * (3 / 2) := by
    dsimp only [μ₀]
    rw [← sub_nonneg]
    have hdiff_eq : (1 / 8 : ℝ) * (3 / (2 * G)) * (3 / 2) - 2 * (3 / (4 * G)) ^ 2 =
        9 * (G - 4) / (32 * G ^ 2) := by
      field_simp [hG_pos.ne']
      ring
    rw [hdiff_eq]
    exact div_nonneg (by linarith) (by positivity)
  nlinarith

/-- **Counterexample to `thm:regularisation_property` (`SGD.tex:940`) without range-closure
initialization**: on `X = EuclideanSpace ℝ (Fin 2)` (`p = 2`), `Y = ℝ`, `N = 1`, `r = 2`,
`A 0 (x₀, x₁) = x₀`, `y 0 = 0`, `x† = 0`, and `x₀ = (0, 1) ∉ closure (range A^*)`, there exist a
genuine dual Bregman smoothness constant `G > 0` and harmonic step sizes `μ_k = c₀ k⁻¹` satisfying
all other hypotheses of `regularisation_property`, yet for exact data `yNoisy δ 0 = 0` every
iterate remains at `x₀` with `B_2(x_{k(δ)}^δ, x†) = 1 / 2`. -/
theorem erratum_regularisation_without_range_closure :
    let X := EuclideanSpace ℝ (Fin 2)
    let A : Fin 1 → X →L[ℝ] ℝ := fun _ ↦
      LinearMap.mkContinuous
        { toFun := fun x ↦ x 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1
        (fun x ↦ by
          change |x 0| ≤ 1 * ‖x‖
          rw [one_mul]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0)
    let xDagger : X := 0
    let x₀ : X := WithLp.toLp 2 ![0, 1]
    let k_stop : ℝ → ℕ := fun δ ↦ Nat.floor (δ ^ (-(1 : ℝ)))
    ∃ (G C_step : ℝ) (μ : ℕ → ℝ),
      NormedSpace.IsPConvex X 2 ∧
      NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) (Real.conjExponent 2) G ∧
      0 < C_step ∧
      (∀ k, 0 ≤ μ k) ∧
      IsMinNormSolution (kaczmarzOp 2 A) (WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))) xDagger ∧
      (¬ Summable fun k ↦ μ (k + 1)) ∧
      Summable (fun k ↦ μ (k + 1) ^ Real.conjExponent 2) ∧
      (∀ k, C_step < 1 - maxBlockNorm A ^ Real.conjExponent 2 *
        (G / Real.conjExponent 2) * μ (k + 1) ^ (Real.conjExponent 2 - 1)) ∧
      Tendsto k_stop (𝓝[>] 0) atTop ∧
      Tendsto (fun δ : ℝ ↦ δ ^ (2 : ℝ) * ∑ ℓ ∈ Finset.range (k_stop δ), μ (ℓ + 1))
        (𝓝[>] 0) (𝓝 0) ∧
      ∀ (δ : ℝ) (idx : ℕ → Unit → Fin 1),
        bregman 2 (sgdIterates 2 (NormedSpace.dualityMapP 2) A (fun _ ↦ 0) μ x₀ idx
          (k_stop δ) ()) xDagger = 1 / 2 := by
  intro X A xDagger x₀ k_stop
  have hp : (1 : ℝ) < 2 := by norm_num
  have hX : NormedSpace.IsPConvex X 2 :=
    NormedSpace.isPConvex_iff.mpr ⟨1, InnerProductSpace.isPConvexWith_two_one⟩
  have hpq : (2 : ℝ).HolderConjugate (Real.conjExponent 2) := Real.HolderConjugate.conjExponent hp
  obtain ⟨G, hG_pos, hG⟩ := (hX.exists_dual_bregman_constants hp).2 hpq
  have hq2 : Real.conjExponent 2 = 2 := by
    have hconj := hpq.inv_add_inv_eq_one
    have hq_ne : Real.conjExponent 2 ≠ 0 := hpq.symm.ne_zero
    field_simp [hq_ne] at hconj
    linarith
  have hL_le : maxBlockNorm A ≤ 1 := by
    rw [maxBlockNorm_def]
    simp only [Finset.univ_unique, Finset.sup'_singleton, A]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  set c₀ : ℝ := 1 / (2 * (G + 1))
  have hc₀_pos : 0 < c₀ := by positivity
  let μ : ℕ → ℝ := fun k ↦ c₀ * (k : ℝ)⁻¹
  have hμ_nonneg : ∀ k, 0 ≤ μ k := fun k ↦
    mul_nonneg hc₀_pos.le (inv_nonneg.mpr (Nat.cast_nonneg k))
  have hc₀_lt : maxBlockNorm A ^ Real.conjExponent 2 * (G / Real.conjExponent 2) *
      c₀ ^ (Real.conjExponent 2 - 1) < 1 / 2 := by
    rw [hq2]
    have hsub : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hsub, Real.rpow_one]
    have hL2 : maxBlockNorm A ^ (2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (maxBlockNorm_nonneg A) hL_le (by norm_num)
    have h1 : maxBlockNorm A ^ (2 : ℝ) * (G / 2) * c₀ < 1 * (G + 1) * c₀ := by
      have ha : maxBlockNorm A ^ (2 : ℝ) * (G / 2) ≤ 1 * (G / 2) :=
        mul_le_mul_of_nonneg_right hL2 (by positivity)
      have hb : 1 * (G / 2) < 1 * (G + 1) := by linarith
      exact mul_lt_mul_of_pos_right (ha.trans_lt hb) hc₀_pos
    have h2 : 1 * (G + 1) * c₀ = 1 / 2 := by
      dsimp only [c₀]
      field_simp [(by positivity : 0 < G + 1).ne']
    linarith
  have hk_infty : Tendsto k_stop (𝓝[>] 0) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    have hpow_lim : Tendsto (fun δ : ℝ ↦ δ ^ (-(1 : ℝ))) (𝓝[>] 0) atTop := by
      have h1 : (fun δ : ℝ ↦ δ ^ (-(1 : ℝ))) = fun δ : ℝ ↦ δ⁻¹ := by
        ext δ; exact Real.rpow_neg_one δ
      rw [h1]; exact tendsto_inv_nhdsGT_zero
    filter_upwards [Filter.tendsto_atTop.mp hpow_lim (M : ℝ)] with δ hδ
    exact Nat.le_floor hδ
  have hk_log : Tendsto (fun δ : ℝ ↦ δ ^ (2 : ℝ) * Real.log (k_stop δ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
    rcases Nat.eq_zero_or_pos (k_stop δ) with hk0 | hk_pos
    · simp [hk0, hδ.1.le]
    · have hk_ge1 : (1 : ℝ) ≤ (k_stop δ : ℝ) := by exact_mod_cast hk_pos
      have hlog_nn : 0 ≤ Real.log (k_stop δ : ℝ) := Real.log_nonneg hk_ge1
      have hlog_le : Real.log (k_stop δ : ℝ) ≤ (k_stop δ : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hfl : (k_stop δ : ℝ) ≤ δ⁻¹ :=
        (Nat.floor_le (Real.rpow_nonneg hδ.1.le (-(1 : ℝ)))).trans_eq (Real.rpow_neg_one δ)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hδ.1.le _) hlog_nn),
        Real.rpow_two]
      have hmul := mul_le_mul_of_nonneg_left (hlog_le.trans hfl) (sq_nonneg δ)
      have hcancel : δ ^ 2 * δ⁻¹ = δ := by field_simp [hδ.1.ne']
      rwa [hcancel] at hmul
  obtain ⟨⟨hdiv_rpow, hsum_rpow⟩, ⟨C_step, hC_pos, hC_all⟩, hk_sum_rpow⟩ :=
    harmonic_stepsize_stopping_rule hp hG_pos (maxBlockNorm_nonneg A) hc₀_pos
      (by linarith) k_stop hk_log
  have hμ_eq_rpow : ∀ ℓ : ℕ, μ (ℓ + 1) = c₀ * ((ℓ + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := fun ℓ ↦ by
    dsimp only [μ]
    rw [Real.rpow_neg_one]
  have hxDagger :
      IsMinNormSolution (kaczmarzOp 2 A) (WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ))) xDagger :=
    ⟨by ext i; fin_cases i; simp [A, xDagger], fun z _ ↦ by simp [xDagger]⟩
  refine ⟨G, C_step, μ, hX, hG, hC_pos, hμ_nonneg, hxDagger,
    fun hs ↦ hdiv_rpow (hs.congr hμ_eq_rpow),
    hsum_rpow.congr (fun ℓ ↦ by rw [← hμ_eq_rpow]),
    fun k ↦ by simpa only [← hμ_eq_rpow] using hC_all k,
    hk_infty,
    hk_sum_rpow.congr (fun δ ↦ by simp_rw [← hμ_eq_rpow]),
    fun δ idx ↦ ?_⟩
  have hfixed : ∀ k : ℕ,
      sgdIterates 2 (NormedSpace.dualityMapP 2) A (fun _ ↦ 0) μ x₀ idx k () = x₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sgdIterates_succ, ih]
      exact sgdStep_eq_self_of_sol hp hp (NormedSpace.dualityMapP_mem_dualitySetP hp) A
        (fun _ ↦ 0) (μ (k + 1)) (idx (k + 1) ()) x₀ (fun i ↦ by
          fin_cases i
          change x₀.ofLp 0 = 0
          simp [x₀])
  rw [hfixed]
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x₀, Fin.sum_univ_two]
  rw [bregman_eq_add_sub hp]
  simp [hx₀_norm, xDagger]
  norm_num

/-- **Counterexample to `SGD.tex:1353` (`lem:uniform_bounded_on_filtration` proof step)**:
for `p = 3 > 2`, the inequality `‖x_k - x†‖^{p-1} ≤ ‖x_k‖^{p-1} + ‖x†‖^{p-1}` fails on the
`3`-convex, `2`-smooth Banach space `X = ℓ_3^2(ℝ)` at `x_k = (1, 0)`, `x† = (-1, 0)` (`4 > 2`). -/
theorem erratum_rpow_subadditivity_gt_two :
    let xk : Ell3Fin2 := ell3Vec 1 0
    let xDagger : Ell3Fin2 := ell3Vec (-1) 0
    let p : ℝ := 3
    NormedSpace.IsPConvex Ell3Fin2 p ∧
    ‖xk‖ ^ (p - 1) + ‖xDagger‖ ^ (p - 1) < ‖xk - xDagger‖ ^ (p - 1) := by
  intro xk xDagger p
  refine ⟨ell3Fin2_isPConvex, ?_⟩
  have h1 : ‖xk‖ = 1 := by simp [xk, norm_ell3Vec_zero]
  have h2 : ‖xDagger‖ = 1 := by simp [xDagger, norm_ell3Vec_zero]
  have hsub : xk - xDagger = ell3Vec 2 0 := by
    ext i
    fin_cases i <;> simp [xk, xDagger, ell3Vec_apply_zero, ell3Vec_apply_one]; norm_num
  have h3 : ‖xk - xDagger‖ = 2 := by rw [hsub, norm_ell3Vec_zero]; norm_num
  rw [h1, h2, h3]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2302_05197
