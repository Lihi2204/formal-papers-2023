module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemdar Hasanov, Onur Baysal, Alexandre
   Kawano, "Reconstruction of shear force in Atomic Force Microscopy from measured displacement
   of the cone-shaped cantilever tip", arXiv:2306.03037 (v1), https://arxiv.org/abs/2306.03037.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03037.FrechetGradient
public import Papers.arxiv_2306_03037.GalerkinBeam

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Inhabited Benchmark Adjoint Trajectory and Erratum Counterexample

Constructs a concrete nonzero backward adjoint trajectory `galerkinAdjointSolution` on
`afmBenchmarkBeam` (`\label{22}`, Section 5) and proves the constructive counterexample
`adjoint_formula_cThetaSq_counterexample` refuting the paper's `C_θ²` factor in `\label{23}`,
and Theorem 3 with concrete inhabited forward and
adjoint solutions.

## Main declarations

* `Papers.arxiv_2306_03037.galerkinAdjointLoad` &
  `Papers.arxiv_2306_03037.galerkinAdjointSolution`: concrete nonzero terminal shear load
  `p ∈ L²(0, 1)` and backward adjoint solution `φ(x, t) = (1 - t)² (x² - x³ / 3)` on
  `afmBenchmarkBeam`.
* `Papers.arxiv_2306_03037.adjoint_formula_cThetaSq_counterexample`: constructive inhabited
  counterexample on `afmBenchmarkBeam` and `unitRampShearForce` proving that the `C_θ²` input-output
  identity fails.

## Source correspondence

* `AH-OB-AK-AFM2023.tex` (`arXiv:2306.03037v1`):
  * Section 5 & Section 6.3:
    `galerkinAdjointLoad`, `galerkinAdjointSolution`, `adjoint_formula_cThetaSq_counterexample`.

## Formalization Notes

* In Section 4 (line 340) and Section 5,
  the paper writes `δM(t) = C_θ² δg(t)` and `φ(ℓ, t) + C_θ² φ_x(ℓ, t)` instead of
  `δM(t) = C_θ δg(t)` and `φ(ℓ, t) + C_θ φ_x(ℓ, t)`. Theorem
  `adjoint_formula_cThetaSq_counterexample` exhibits concrete inhabited forward and adjoint
  solutions on `afmBenchmarkBeam` and `unitRampShearForce` refuting the `C_θ²` formula.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_03037

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Real Topology

section BenchmarkCounterexample

/-- Quadratic backward modal amplitude `q_φ(t) = (1 - t)²` vanishing with zero velocity
at `t = 1`. -/
def adjointQuadAmp (t : ℝ) : ℝ :=
  (1 - t) ^ 2

/-- Smoothness (`C¹`) of `adjointQuadAmp`. -/
lemma adjointQuadAmp_contDiff : ContDiff ℝ 1 adjointQuadAmp := by
  unfold adjointQuadAmp
  fun_prop

private lemma adjointQuadAmp_hasDerivAt (t : ℝ) :
    HasDerivAt adjointQuadAmp (-2 * (1 - t)) t := by
  unfold adjointQuadAmp
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
  exact (h1.pow 2).congr_deriv (by ring)

/-- Continuous representative of the terminal shear load `p(t)` matching
`galerkinAdjointSolution`. -/
def galerkinAdjointLoadFn (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (galerkinMass afmBenchmarkBeam * 2 -
    galerkinDamping afmBenchmarkBeam * (-2 * (1 - t)) +
    galerkinStiffness afmBenchmarkBeam * adjointQuadAmp t)

/-- Continuity of `galerkinAdjointLoadFn` on `ℝ`. -/
lemma galerkinAdjointLoadFn_continuous : Continuous galerkinAdjointLoadFn := by
  unfold galerkinAdjointLoadFn adjointQuadAmp
  fun_prop

/-- Concrete nonzero terminal shear load `p ∈ L²(0, 1)` on `afmBenchmarkBeam` driving the
quadratic modal adjoint trajectory `φ(x, t) = (1 - t)² (x² - x³ / 3)`. -/
def galerkinAdjointLoad : L2Time 1 :=
  (continuous_memLp_Ioo galerkinAdjointLoadFn galerkinAdjointLoadFn_continuous).toLp
    galerkinAdjointLoadFn

private lemma benchmark_shape_ae :
    (TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 1)] galerkinShapeFn 1 := by
  have hv1 := TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) zero_lt_one
    (TauCeti.Wkp.firstOrderL 1 (galerkinShape 1 zero_lt_one : H2Space 1))
  filter_upwards [hv1, ae_restrict_mem measurableSet_Ioo] with x hx hmem
  conv_lhs at hx =>
    rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one,
      TauCeti.Wkp.value_lowerOrder_one]
  rw [hx]
  change (galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) = galerkinShapeFn 1 x
  rw [galerkinShape_eval, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]

private lemma benchmark_shape_smul_eval (a x : ℝ) :
    (a • galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) =
      a * galerkinShapeFn 1 (projIcc 0 1 zero_le_one x).1 := by
  have hev1 : (a • galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) =
      a * (galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) := by
    rw [V2Beam.eval_smul]
  rw [hev1, galerkinShape_eval]

private lemma benchmark_shape_smul_curvature_ae (a : ℝ) :
    ((a • galerkinShape 1 zero_lt_one).curvature : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 1)] fun x ↦ a * (2 - (2 / 1) * x) := by
  have hc1 : (a • galerkinShape 1 zero_lt_one).curvature =
      a • (galerkinShape 1 zero_lt_one).curvature := by
    rw [V2Beam.curvature_def, V2Beam.curvature_def, Submodule.coe_smul, map_smul,
      ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  rw [hc1]
  filter_upwards [Lp.coeFn_smul a (galerkinShape 1 zero_lt_one).curvature,
    galerkinShape_curvature_ae zero_lt_one] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]

private lemma benchmark_mode_damping_ratio {w : V2Beam 1 zero_lt_one}
    (hw : w ∈ galerkinModeSubmodule afmBenchmarkBeam) :
    (∫ x in (0 : ℝ)..1,
      (afmBenchmarkBeam.μ x * w.eval (projIcc 0 1 zero_le_one x) *
          (galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) +
        afmBenchmarkBeam.κ x * w.curvature x * (galerkinShape 1 zero_lt_one).curvature x)) =
      (galerkinDamping afmBenchmarkBeam / galerkinMass afmBenchmarkBeam) *
        (∫ x in (0 : ℝ)..1,
          afmBenchmarkBeam.ρA x * w.eval (projIcc 0 1 zero_le_one x) *
            (galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x)) := by
  change w ∈ Submodule.span ℝ {galerkinShape 1 zero_lt_one} at hw
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨a, rfl⟩
  have hmass : (∫ x in (0 : ℝ)..1,
      afmBenchmarkBeam.ρA x * (a • galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) *
        (galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x)) =
      a * galerkinMass afmBenchmarkBeam := by
    change ∫ x in (0 : ℝ)..1,
      afmBenchmarkBeam.ρA x * (a • galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) *
        (galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) =
      a * ∫ x in (0 : ℝ)..1, afmBenchmarkBeam.ρA x * galerkinShapeFn 1 x ^ 2
    rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hmem
    rw [benchmark_shape_smul_eval, galerkinShape_eval,
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    ring
  have hdamp : (∫ x in (0 : ℝ)..1,
      (afmBenchmarkBeam.μ x * (a • galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) *
          (galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) +
        afmBenchmarkBeam.κ x * (a • galerkinShape 1 zero_lt_one).curvature x *
          (galerkinShape 1 zero_lt_one).curvature x)) =
      a * galerkinDamping afmBenchmarkBeam := by
    change ∫ x in (0 : ℝ)..1,
      (afmBenchmarkBeam.μ x * (a • galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) *
          (galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) +
        afmBenchmarkBeam.κ x * (a • galerkinShape 1 zero_lt_one).curvature x *
          (galerkinShape 1 zero_lt_one).curvature x) =
      a * ((∫ x in (0 : ℝ)..1, afmBenchmarkBeam.μ x * galerkinShapeFn 1 x ^ 2) +
        (∫ x in (0 : ℝ)..1, afmBenchmarkBeam.κ x * (2 - (2 / 1) * x) ^ 2))
    rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, mul_add, ← integral_const_mul,
      ← integral_const_mul]
    have hadd : (∫ x in Ioo (0 : ℝ) 1, a * (afmBenchmarkBeam.μ x * galerkinShapeFn 1 x ^ 2)) +
        (∫ x in Ioo (0 : ℝ) 1, a * (afmBenchmarkBeam.κ x * (2 - (2 / 1) * x) ^ 2)) =
        ∫ x in Ioo (0 : ℝ) 1,
          (a * (afmBenchmarkBeam.μ x * galerkinShapeFn 1 x ^ 2) +
            a * (afmBenchmarkBeam.κ x * (2 - (2 / 1) * x) ^ 2)) := by
      refine (integral_add ?_ ?_).symm
      · have hm : IntegrableOn afmBenchmarkBeam.μ (Ioo 0 1) volume :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        have hcont : Continuous fun x : ℝ ↦ galerkinShapeFn 1 x ^ 2 :=
          (galerkinShapeFn_contDiff 1).continuous.pow 2
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
        exact ((hm.bdd_mul (f := fun x ↦ galerkinShapeFn 1 x ^ 2) (c := C)
          hcont.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
            hC x (Ioo_subset_Icc_self hx))).congr
          (Eventually.of_forall fun x ↦ mul_comm _ _)).const_mul _
      · have hκ_c : Continuous fun x : ℝ ↦
            a * (afmBenchmarkBeam.κ x * (2 - (2 / 1) * x) ^ 2) := by
          rw [afmBenchmarkBeam_κ]; fun_prop
        exact hκ_c.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hadd]
    refine integral_congr_ae ?_
    filter_upwards [benchmark_shape_smul_curvature_ae a, galerkinShape_curvature_ae zero_lt_one,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
    rw [benchmark_shape_smul_eval, galerkinShape_eval, hx1, hx2,
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    ring
  have hM : galerkinMass afmBenchmarkBeam ≠ 0 :=
    ne_of_gt (galerkinMass_pos afmBenchmarkBeam)
  rw [hdamp, hmass]
  field_simp

private lemma benchmark_mode_stiff_ratio {w : V2Beam 1 zero_lt_one}
    (hw : w ∈ galerkinModeSubmodule afmBenchmarkBeam) :
    (∫ x in (0 : ℝ)..1,
      afmBenchmarkBeam.r x * w.curvature x * (galerkinShape 1 zero_lt_one).curvature x) =
      (galerkinStiffness afmBenchmarkBeam / galerkinMass afmBenchmarkBeam) *
        (∫ x in (0 : ℝ)..1,
          afmBenchmarkBeam.ρA x * w.eval (projIcc 0 1 zero_le_one x) *
            (galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x)) := by
  change w ∈ Submodule.span ℝ {galerkinShape 1 zero_lt_one} at hw
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨a, rfl⟩
  have hmass : (∫ x in (0 : ℝ)..1,
      afmBenchmarkBeam.ρA x * (a • galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) *
        (galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x)) =
      a * galerkinMass afmBenchmarkBeam := by
    change ∫ x in (0 : ℝ)..1,
      afmBenchmarkBeam.ρA x * (a • galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) *
        (galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) =
      a * ∫ x in (0 : ℝ)..1, afmBenchmarkBeam.ρA x * galerkinShapeFn 1 x ^ 2
    rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hmem
    rw [benchmark_shape_smul_eval, galerkinShape_eval,
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    ring
  have hstiff : (∫ x in (0 : ℝ)..1,
      afmBenchmarkBeam.r x * (a • galerkinShape 1 zero_lt_one).curvature x *
        (galerkinShape 1 zero_lt_one).curvature x) =
      a * galerkinStiffness afmBenchmarkBeam := by
    change ∫ x in (0 : ℝ)..1,
      afmBenchmarkBeam.r x * (a • galerkinShape 1 zero_lt_one).curvature x *
        (galerkinShape 1 zero_lt_one).curvature x =
      a * ∫ x in (0 : ℝ)..1, afmBenchmarkBeam.r x * (2 - (2 / 1) * x) ^ 2
    rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [benchmark_shape_smul_curvature_ae a,
      galerkinShape_curvature_ae zero_lt_one] with x hx1 hx2
    rw [hx1, hx2]
    ring
  have hM : galerkinMass afmBenchmarkBeam ≠ 0 :=
    ne_of_gt (galerkinMass_pos afmBenchmarkBeam)
  rw [hstiff, hmass]
  field_simp

/-- Concrete non-degenerate backward adjoint solution `φ(x, t) = (1 - t)² (x² - x³ / 3)` on
`afmBenchmarkBeam` (`\label{22}`, Section 5), satisfying `φ(·, 1) = φ_t(·, 1) = 0`,
`φ(0, t) = φ_x(0, t) = 0`, `(r φ_{xx} - κ φ_{xxt})(1, t) = 0`, and tip shear load
`galerkinAdjointLoad`. -/
def galerkinAdjointSolution :
    AdjointBeamSolution afmBenchmarkBeam (galerkinModeSubmodule afmBenchmarkBeam)
      galerkinAdjointLoad where
  disp t := adjointQuadAmp t.1 • galerkinShape 1 zero_lt_one
  vel t := (-2 * (1 - t.1)) •
    TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1)
  velBeam t := (-2 * (1 - t.1)) • galerkinShape 1 zero_lt_one
  acc t := (2 : ℝ) • TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1)
  tipDisp := ((2 / 3 : ℝ)) •
    h1OfContDiff zero_lt_one adjointQuadAmp adjointQuadAmp_contDiff
  tipSlope := (1 : ℝ) • h1OfContDiff zero_lt_one adjointQuadAmp adjointQuadAmp_contDiff
  disp_mem _ := Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  velBeam_mem _ := Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  disp_terminal := by
    have h1 : adjointQuadAmp (1 : ℝ) = 0 := by simp [adjointQuadAmp]
    change adjointQuadAmp (1 : ℝ) • galerkinShape 1 zero_lt_one = 0
    rw [h1, zero_smul]
  vel_terminal := by
    change (-2 * (1 - (1 : ℝ))) •
      TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1) = 0
    norm_num
  velBeam_ae t := by
    change (fun x ↦ ((-2 * (1 - t.1)) • galerkinShape 1 zero_lt_one).eval
      (projIcc 0 1 zero_le_one x)) =ᵐ[volume.restrict (Ioo 0 1)]
      ((-2 * (1 - t.1)) • TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1) :
        L2Space 1)
    filter_upwards [benchmark_shape_ae, Lp.coeFn_smul (-2 * (1 - t.1))
      (TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1)),
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
    rw [hx2, Pi.smul_apply, smul_eq_mul, hx1, benchmark_shape_smul_eval,
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
  tipDisp_eq t := by
    change (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
      (((2 / 3 : ℝ)) • h1OfContDiff zero_lt_one adjointQuadAmp adjointQuadAmp_contDiff))
      ⟨t.1, t.2⟩ = (adjointQuadAmp t.1 • galerkinShape 1 zero_lt_one).tipDisp
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, h1OfContDiff_rep, V2Beam.tipDisp_smul,
      galerkinShape_tipDisp zero_lt_one]
    ring
  tipSlope_eq t := by
    change (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
      ((1 : ℝ) • h1OfContDiff zero_lt_one adjointQuadAmp adjointQuadAmp_contDiff))
      ⟨t.1, t.2⟩ = (adjointQuadAmp t.1 • galerkinShape 1 zero_lt_one).tipSlope
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, h1OfContDiff_rep, V2Beam.tipSlope_smul,
      galerkinShape_tipSlope zero_lt_one]
    ring
  loadRep := galerkinAdjointLoadFn
  loadRep_ae := (continuous_memLp_Ioo galerkinAdjointLoadFn
    galerkinAdjointLoadFn_continuous).coeFn_toLp.symm
  weak_pde t v hv := by
    have h_goal : ∀ (w : V2Beam 1 zero_lt_one),
        w ∈ Submodule.span ℝ {galerkinShape 1 zero_lt_one} →
        ((∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
            afmBenchmarkBeam.ρA x * ((2 : ℝ) •
              TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1)) x *
              w.eval (projIcc 0 1 zero_le_one x)) -
          (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
            afmBenchmarkBeam.μ x * ((-2 * (1 - t.1)) •
              TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1)) x *
              w.eval (projIcc 0 1 zero_le_one x)) +
          (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
            (afmBenchmarkBeam.r x *
                (adjointQuadAmp t.1 • galerkinShape 1 zero_lt_one).curvature x -
              afmBenchmarkBeam.κ x *
                ((-2 * (1 - t.1)) • galerkinShape 1 zero_lt_one).curvature x) *
              w.curvature x)) =
        galerkinAdjointLoadFn t.1 * w.tipDisp := by
      intro w hw
      rw [Submodule.mem_span_singleton] at hw
      rcases hw with ⟨c, rfl⟩
      have h1 : ∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
          afmBenchmarkBeam.ρA x * ((2 : ℝ) •
            TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1)) x *
            (c • galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) =
          c * 2 * galerkinMass afmBenchmarkBeam := by
        change ∫ x in (0 : ℝ)..1,
          afmBenchmarkBeam.ρA x * ((2 : ℝ) •
            TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1)) x *
            (c • galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) =
          c * 2 * ∫ x in (0 : ℝ)..1, afmBenchmarkBeam.ρA x * galerkinShapeFn 1 x ^ 2
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (2 : ℝ)
          (TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1)),
          benchmark_shape_ae, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, benchmark_shape_smul_eval,
          projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
        ring
      have h2 : ∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
          afmBenchmarkBeam.μ x * ((-2 * (1 - t.1)) •
            TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1)) x *
            (c • galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) =
          c * (-2 * (1 - t.1)) *
            (∫ x in (0 : ℝ)..1, afmBenchmarkBeam.μ x * galerkinShapeFn 1 x ^ 2) := by
        change ∫ x in (0 : ℝ)..1,
          afmBenchmarkBeam.μ x * ((-2 * (1 - t.1)) •
            TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1)) x *
            (c • galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) = _
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (-2 * (1 - t.1))
          (TauCeti.Wkp.value 2 (galerkinShape 1 zero_lt_one : H2Space 1)),
          benchmark_shape_ae, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, benchmark_shape_smul_eval,
          projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
        ring
      have h3 : ∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
          (afmBenchmarkBeam.r x *
              (adjointQuadAmp t.1 • galerkinShape 1 zero_lt_one).curvature x -
            afmBenchmarkBeam.κ x *
              ((-2 * (1 - t.1)) • galerkinShape 1 zero_lt_one).curvature x) *
            (c • galerkinShape 1 zero_lt_one).curvature x =
          c * adjointQuadAmp t.1 * galerkinStiffness afmBenchmarkBeam -
            c * (-2 * (1 - t.1)) *
              (∫ x in (0 : ℝ)..1, afmBenchmarkBeam.κ x * (2 - (2 / 1) * x) ^ 2) := by
        change ∫ x in (0 : ℝ)..1,
          (afmBenchmarkBeam.r x *
              (adjointQuadAmp t.1 • galerkinShape 1 zero_lt_one).curvature x -
            afmBenchmarkBeam.κ x *
              ((-2 * (1 - t.1)) • galerkinShape 1 zero_lt_one).curvature x) *
            (c • galerkinShape 1 zero_lt_one).curvature x =
          c * adjointQuadAmp t.1 *
            (∫ x in (0 : ℝ)..1, afmBenchmarkBeam.r x * (2 - (2 / 1) * x) ^ 2) -
            c * (-2 * (1 - t.1)) *
              (∫ x in (0 : ℝ)..1, afmBenchmarkBeam.κ x * (2 - (2 / 1) * x) ^ 2)
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
          ← integral_const_mul]
        have hsub : (∫ x in Ioo (0 : ℝ) 1,
            c * adjointQuadAmp t.1 * (afmBenchmarkBeam.r x * (2 - (2 / 1) * x) ^ 2)) -
            (∫ x in Ioo (0 : ℝ) 1,
              c * (-2 * (1 - t.1)) * (afmBenchmarkBeam.κ x * (2 - (2 / 1) * x) ^ 2)) =
            ∫ x in Ioo (0 : ℝ) 1,
              (c * adjointQuadAmp t.1 * (afmBenchmarkBeam.r x * (2 - (2 / 1) * x) ^ 2) -
                c * (-2 * (1 - t.1)) * (afmBenchmarkBeam.κ x * (2 - (2 / 1) * x) ^ 2)) := by
          have hr_c : Continuous fun x : ℝ ↦
              c * adjointQuadAmp t.1 * (afmBenchmarkBeam.r x * (2 - (2 / 1) * x) ^ 2) := by
            rw [afmBenchmarkBeam_r]; fun_prop
          have hκ_c : Continuous fun x : ℝ ↦
              c * (-2 * (1 - t.1)) * (afmBenchmarkBeam.κ x * (2 - (2 / 1) * x) ^ 2) := by
            rw [afmBenchmarkBeam_κ]; fun_prop
          refine (integral_sub
            (hr_c.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (hκ_c.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).symm
        rw [hsub]
        refine integral_congr_ae ?_
        filter_upwards [benchmark_shape_smul_curvature_ae (adjointQuadAmp t.1),
          benchmark_shape_smul_curvature_ae (-2 * (1 - t.1)),
          benchmark_shape_smul_curvature_ae c] with x hx1 hx2 hx3
        rw [hx1, hx2, hx3]
        ring
      rw [h1, h2, h3, V2Beam.tipDisp_smul, galerkinShape_tipDisp zero_lt_one]
      dsimp only [galerkinAdjointLoadFn]
      rw [galerkinDamping_def, afmBenchmarkBeam_ℓ]
      ring
    exact h_goal v hv
  lagrange_green_hasDerivAt {δg} δu t := by
    set ψ₀ : V2Beam 1 zero_lt_one := galerkinShape 1 zero_lt_one
    have hψ₀_mem : ψ₀ ∈ galerkinModeSubmodule afmBenchmarkBeam :=
      Submodule.subset_span (Set.mem_singleton _)
    set M₀ : ℝ := galerkinMass afmBenchmarkBeam
    set C₀ : ℝ := galerkinDamping afmBenchmarkBeam
    set K₀ : ℝ := galerkinStiffness afmBenchmarkBeam
    set I_disp : Icc (0 : ℝ) 1 → ℝ := fun s ↦
      ∫ x in (0 : ℝ)..1,
        afmBenchmarkBeam.ρA x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
          ψ₀.eval (projIcc 0 1 zero_le_one x)
    set I_vel : Icc (0 : ℝ) 1 → ℝ := fun s ↦
      ∫ x in (0 : ℝ)..1,
        afmBenchmarkBeam.ρA x * δu.vel s x * ψ₀.eval (projIcc 0 1 zero_le_one x)
    set I_acc : Icc (0 : ℝ) 1 → ℝ := fun s ↦
      ∫ x in (0 : ℝ)..1,
        afmBenchmarkBeam.ρA x * δu.acc s x * ψ₀.eval (projIcc 0 1 zero_le_one x)
    have h_vel_eq : ∀ s : Icc (0 : ℝ) 1,
        I_vel s =
          ∫ x in (0 : ℝ)..1,
            afmBenchmarkBeam.ρA x * (δu.velBeam s).eval (projIcc 0 1 zero_le_one x) *
              ψ₀.eval (projIcc 0 1 zero_le_one x) := by
      intro s
      dsimp only [I_vel]
      rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [δu.velBeam_ae s] with x hx
      exact congrArg
        (fun z ↦ afmBenchmarkBeam.ρA x * z * ψ₀.eval (projIcc 0 1 zero_le_one x)) hx.symm
    have h_damp_vel : ∀ s : Icc (0 : ℝ) 1,
        (∫ x in (0 : ℝ)..1,
          (afmBenchmarkBeam.μ x * δu.vel s x * ψ₀.eval (projIcc 0 1 zero_le_one x) +
            afmBenchmarkBeam.κ x * (δu.velBeam s).curvature x * ψ₀.curvature x)) =
          (C₀ / M₀) * I_vel s := by
      intro s
      have hae_int :
          (∫ x in (0 : ℝ)..1,
            (afmBenchmarkBeam.μ x * δu.vel s x * ψ₀.eval (projIcc 0 1 zero_le_one x) +
              afmBenchmarkBeam.κ x * (δu.velBeam s).curvature x * ψ₀.curvature x)) =
          ∫ x in (0 : ℝ)..1,
            (afmBenchmarkBeam.μ x * (δu.velBeam s).eval (projIcc 0 1 zero_le_one x) *
                ψ₀.eval (projIcc 0 1 zero_le_one x) +
              afmBenchmarkBeam.κ x * (δu.velBeam s).curvature x * ψ₀.curvature x) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [δu.velBeam_ae s] with x hx
        exact congrArg (fun z ↦
          afmBenchmarkBeam.μ x * z * ψ₀.eval (projIcc 0 1 zero_le_one x) +
            afmBenchmarkBeam.κ x * (δu.velBeam s).curvature x * ψ₀.curvature x) hx.symm
      rw [hae_int, h_vel_eq s]
      exact benchmark_mode_damping_ratio (δu.velBeam_mem s)
    have h_lhs_simp : ∀ s : Icc (0 : ℝ) 1,
        (∫ x in (0 : ℝ)..1,
          (afmBenchmarkBeam.ρA x * δu.vel s x *
              (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) -
            afmBenchmarkBeam.ρA x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
              ((-2 * (1 - s.1)) •
                TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x +
            afmBenchmarkBeam.μ x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
              (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) +
            afmBenchmarkBeam.κ x * (δu.disp s).curvature x *
              (adjointQuadAmp s.1 • ψ₀).curvature x)) =
        I_vel s * adjointQuadAmp s.1 +
          I_disp s * (2 * (1 - s.1) + (C₀ / M₀) * adjointQuadAmp s.1) := by
      intro s
      have hterm1 : (∫ x in (0 : ℝ)..1,
          afmBenchmarkBeam.ρA x * δu.vel s x *
            (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x)) =
          I_vel s * adjointQuadAmp s.1 := by
        dsimp only [I_vel]
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
          mul_comm, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards with x
        rw [benchmark_shape_smul_eval, galerkinShape_eval]
        ring
      have hterm2 : (∫ x in (0 : ℝ)..1,
          afmBenchmarkBeam.ρA x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
            ((-2 * (1 - s.1)) •
              TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x) =
          I_disp s * (-2 * (1 - s.1)) := by
        dsimp only [I_disp]
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
          mul_comm (∫ _ in Ioo 0 1, _), ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (-2 * (1 - s.1))
          (TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)), benchmark_shape_ae,
          ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, galerkinShape_eval,
          projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
        ring
      have hterm34 : (∫ x in (0 : ℝ)..1,
          (afmBenchmarkBeam.μ x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
              (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) +
            afmBenchmarkBeam.κ x * (δu.disp s).curvature x *
              (adjointQuadAmp s.1 • ψ₀).curvature x)) =
          ((C₀ / M₀) * I_disp s) * adjointQuadAmp s.1 := by
        refine Eq.trans ?_
          (congrArg (· * adjointQuadAmp s.1) (benchmark_mode_damping_ratio (δu.disp_mem s)))
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
          mul_comm, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [benchmark_shape_smul_curvature_ae (adjointQuadAmp s.1),
          galerkinShape_curvature_ae zero_lt_one] with x hx1 hx2
        rw [benchmark_shape_smul_eval, galerkinShape_eval, hx1, hx2]
        exact (congrArg₂ (· + ·) (mul_left_comm _ _ _) (mul_left_comm _ _ _)).trans
          (mul_add _ _ _).symm
      have hsplit : (∫ x in (0 : ℝ)..1,
          (afmBenchmarkBeam.ρA x * δu.vel s x *
              (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) -
            afmBenchmarkBeam.ρA x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
              ((-2 * (1 - s.1)) •
                TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x +
            afmBenchmarkBeam.μ x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
              (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) +
            afmBenchmarkBeam.κ x * (δu.disp s).curvature x *
              (adjointQuadAmp s.1 • ψ₀).curvature x)) =
          (∫ x in (0 : ℝ)..1,
            afmBenchmarkBeam.ρA x * δu.vel s x *
              (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x)) -
          (∫ x in (0 : ℝ)..1,
            afmBenchmarkBeam.ρA x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
              ((-2 * (1 - s.1)) •
                TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x) +
          (∫ x in (0 : ℝ)..1,
            (afmBenchmarkBeam.μ x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
                (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) +
              afmBenchmarkBeam.κ x * (δu.disp s).curvature x *
                (adjointQuadAmp s.1 • ψ₀).curvature x)) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        have hi1 : IntegrableOn (fun x ↦ afmBenchmarkBeam.ρA x * δu.vel s x *
            (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x)) (Ioo 0 1) volume := by
          have hv : IntegrableOn (δu.vel s) (Ioo 0 1) volume := by
            have hfin : volume.restrict (Ioo (0 : ℝ) 1) Set.univ < ⊤ := by
              rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top
            have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨hfin⟩
            exact (Lp.memLp (δu.vel s)).integrable one_le_two
          have h1 : IntegrableOn (fun x ↦ afmBenchmarkBeam.ρA x * δu.vel s x) (Ioo 0 1) volume :=
            hv.bdd_mul (c := afmBenchmarkBeam.ρ₁) afmBenchmarkBeam.hρA_meas
              (Eventually.of_forall fun _ ↦ by
                rw [Real.norm_eq_abs, afmBenchmarkBeam_ρA, afmBenchmarkBeam_ρ₁]; norm_num)
          have hcont : Continuous fun x : ℝ ↦
              (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) :=
            ((TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
              (TauCeti.Wkp.firstOrderL 1 (adjointQuadAmp s.1 • ψ₀ : H2Space 1))).continuous.comp
              continuous_projIcc)
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
          exact (h1.bdd_mul (c := C) hcont.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
              hC x (Ioo_subset_Icc_self hx))).congr (Eventually.of_forall fun x ↦ mul_comm _ _)
        have hi2 : IntegrableOn (fun x ↦ afmBenchmarkBeam.ρA x *
            (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
            ((-2 * (1 - s.1)) • TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x) (Ioo 0 1) volume := by
          have hl : IntegrableOn (fun x ↦
              ((-2 * (1 - s.1)) • TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x) (Ioo 0 1) volume := by
            have hfin : volume.restrict (Ioo (0 : ℝ) 1) Set.univ < ⊤ := by
              rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top
            have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨hfin⟩
            exact (Lp.memLp _).integrable one_le_two
          have hcont : Continuous fun x : ℝ ↦
              afmBenchmarkBeam.ρA x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) :=
            continuous_const.mul
              ((TauCeti.W1p.intervalRepresentativeL (p := 2) afmBenchmarkBeam.hℓ
                (TauCeti.Wkp.firstOrderL 1
                  (δu.disp s : H2Space afmBenchmarkBeam.ℓ))).continuous.comp
                continuous_projIcc)
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
          exact hl.bdd_mul (c := C) hcont.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
              hC x (Ioo_subset_Icc_self hx))
        have hi3 : IntegrableOn (fun x ↦ afmBenchmarkBeam.μ x *
            (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
            (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x)) (Ioo 0 1) volume := by
          have hcont : Continuous fun x : ℝ ↦ afmBenchmarkBeam.μ x *
              (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
              (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) :=
            (continuous_const.mul
              ((TauCeti.W1p.intervalRepresentativeL (p := 2) afmBenchmarkBeam.hℓ
                (TauCeti.Wkp.firstOrderL 1
                  (δu.disp s : H2Space afmBenchmarkBeam.ℓ))).continuous.comp
                continuous_projIcc)).mul
              ((TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
                (TauCeti.Wkp.firstOrderL 1 (adjointQuadAmp s.1 • ψ₀ : H2Space 1))).continuous.comp
                continuous_projIcc)
          have hfin : volume.restrict (Ioo (0 : ℝ) 1) Set.univ < ⊤ := by
            rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top
          have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨hfin⟩
          exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hi4 : IntegrableOn (fun x ↦ afmBenchmarkBeam.κ x * (δu.disp s).curvature x *
            (adjointQuadAmp s.1 • ψ₀).curvature x) (Ioo 0 1) volume := by
          have hc_lp : IntegrableOn (fun x ↦ (δu.disp s).curvature x) (Ioo 0 1) volume := by
            have hfin : volume.restrict (Ioo (0 : ℝ) 1) Set.univ < ⊤ := by
              rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top
            have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨hfin⟩
            exact (Lp.memLp (δu.disp s).curvature).integrable one_le_two
          have hc_ae : (fun x ↦ afmBenchmarkBeam.κ x * (δu.disp s).curvature x *
              (adjointQuadAmp s.1 • ψ₀).curvature x) =ᵐ[volume.restrict (Ioo 0 1)]
              fun x ↦ (afmBenchmarkBeam.κ x * (adjointQuadAmp s.1 * (2 - (2 / 1) * x))) *
                (δu.disp s).curvature x := by
            filter_upwards [benchmark_shape_smul_curvature_ae (adjointQuadAmp s.1)] with x hx
            rw [hx]
            ring
          refine Integrable.congr ?_ hc_ae.symm
          have hcont : Continuous fun x : ℝ ↦
              afmBenchmarkBeam.κ x * (adjointQuadAmp s.1 * (2 - (2 / 1) * x)) := by
            rw [afmBenchmarkBeam_κ]; fun_prop
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
          exact hc_lp.bdd_mul (c := C) hcont.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
              hC x (Ioo_subset_Icc_self hx))
        have h12 := integral_sub hi1 hi2
        have h1234 := integral_add (hi1.sub hi2) (hi3.add hi4)
        simp only [Pi.sub_apply, Pi.add_apply] at h1234
        exact (integral_congr_ae (ae_of_all _ fun x ↦ by ring)).trans
          (h1234.trans (congrArg (fun z ↦ z + _) h12))
      rw [hsplit, hterm1, hterm2, hterm34]
      ring
    have h_rhs_simp :
        ((∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
              afmBenchmarkBeam.ρA x * δu.acc t x *
                (adjointQuadAmp t.1 • ψ₀).eval (projIcc 0 1 zero_le_one x)) +
            (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
              afmBenchmarkBeam.μ x * δu.vel t x *
                (adjointQuadAmp t.1 • ψ₀).eval (projIcc 0 1 zero_le_one x)) +
            (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
              (afmBenchmarkBeam.r x * (δu.disp t).curvature x +
                afmBenchmarkBeam.κ x * (δu.velBeam t).curvature x) *
                (adjointQuadAmp t.1 • ψ₀).curvature x)) -
          ((∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
              afmBenchmarkBeam.ρA x * ((2 : ℝ) •
                TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x *
                (δu.disp t).eval (projIcc 0 1 zero_le_one x)) -
            (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
              afmBenchmarkBeam.μ x * ((-2 * (1 - t.1)) •
                TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x *
                (δu.disp t).eval (projIcc 0 1 zero_le_one x)) +
            (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
              (afmBenchmarkBeam.r x * (adjointQuadAmp t.1 • ψ₀).curvature x -
                afmBenchmarkBeam.κ x * ((-2 * (1 - t.1)) • ψ₀).curvature x) *
                (δu.disp t).curvature x)) =
        (I_acc t * adjointQuadAmp t.1 + I_vel t * (-2 * (1 - t.1))) +
          (I_vel t * (2 * (1 - t.1) + (C₀ / M₀) * adjointQuadAmp t.1) +
            I_disp t * (-2 + (C₀ / M₀) * (-2 * (1 - t.1)))) := by
      have hf1 : (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
          afmBenchmarkBeam.ρA x * δu.acc t x *
            (adjointQuadAmp t.1 • ψ₀).eval (projIcc 0 1 zero_le_one x)) =
          I_acc t * adjointQuadAmp t.1 := by
        change ∫ x in (0 : ℝ)..1,
          afmBenchmarkBeam.ρA x * δu.acc t x *
            (adjointQuadAmp t.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) = _
        dsimp only [I_acc]
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
          mul_comm, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards with x
        rw [benchmark_shape_smul_eval, galerkinShape_eval]
        ring
      have hf23 : (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
          afmBenchmarkBeam.μ x * δu.vel t x *
            (adjointQuadAmp t.1 • ψ₀).eval (projIcc 0 1 zero_le_one x)) +
          (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
            (afmBenchmarkBeam.r x * (δu.disp t).curvature x +
              afmBenchmarkBeam.κ x * (δu.velBeam t).curvature x) *
              (adjointQuadAmp t.1 • ψ₀).curvature x) =
          ((C₀ / M₀) * I_vel t + (K₀ / M₀) * I_disp t) * adjointQuadAmp t.1 := by
        change (∫ x in (0 : ℝ)..1,
          afmBenchmarkBeam.μ x * δu.vel t x *
            (adjointQuadAmp t.1 • ψ₀).eval (projIcc 0 1 zero_le_one x)) +
          (∫ x in (0 : ℝ)..1,
            (afmBenchmarkBeam.r x * (δu.disp t).curvature x +
              afmBenchmarkBeam.κ x * (δu.velBeam t).curvature x) *
              (adjointQuadAmp t.1 • ψ₀).curvature x) = _
        have h_eq : (∫ x in (0 : ℝ)..1,
            afmBenchmarkBeam.μ x * δu.vel t x *
              (adjointQuadAmp t.1 • ψ₀).eval (projIcc 0 1 zero_le_one x)) +
            (∫ x in (0 : ℝ)..1,
              (afmBenchmarkBeam.r x * (δu.disp t).curvature x +
                afmBenchmarkBeam.κ x * (δu.velBeam t).curvature x) *
                (adjointQuadAmp t.1 • ψ₀).curvature x) =
            adjointQuadAmp t.1 *
              ((∫ x in (0 : ℝ)..1,
                (afmBenchmarkBeam.μ x * δu.vel t x * ψ₀.eval (projIcc 0 1 zero_le_one x) +
                  afmBenchmarkBeam.κ x * (δu.velBeam t).curvature x * ψ₀.curvature x)) +
               (∫ x in (0 : ℝ)..1,
                afmBenchmarkBeam.r x * (δu.disp t).curvature x * ψ₀.curvature x)) := by
          rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
            mul_add, ← integral_const_mul, ← integral_const_mul]
          have hfin : volume.restrict (Ioo (0 : ℝ) 1) Set.univ < ⊤ := by
            rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top
          have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨hfin⟩
          have hi1 : IntegrableOn (fun x ↦ afmBenchmarkBeam.μ x * δu.vel t x *
              (adjointQuadAmp t.1 • ψ₀).eval (projIcc 0 1 zero_le_one x)) (Ioo 0 1) volume := by
            have hv := (Lp.memLp (δu.vel t)).integrable one_le_two
            have h1 := hv.bdd_mul (c := afmBenchmarkBeam.μ₁) afmBenchmarkBeam.hμ_meas
              (Eventually.of_forall fun _ ↦ by
                rw [Real.norm_eq_abs, afmBenchmarkBeam_μ, afmBenchmarkBeam_μ₁]; norm_num)
            have hcont : Continuous fun x : ℝ ↦
                (adjointQuadAmp t.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) :=
              ((TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
                (TauCeti.Wkp.firstOrderL 1 (adjointQuadAmp t.1 • ψ₀ : H2Space 1))).continuous.comp
                continuous_projIcc)
            obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
            exact (h1.bdd_mul (c := C) hcont.aestronglyMeasurable
              (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
                hC x (Ioo_subset_Icc_self hx))).congr (Eventually.of_forall fun x ↦ mul_comm _ _)
          have hi2 : IntegrableOn (fun x ↦
              (afmBenchmarkBeam.r x * (δu.disp t).curvature x +
                afmBenchmarkBeam.κ x * (δu.velBeam t).curvature x) *
                (adjointQuadAmp t.1 • ψ₀).curvature x) (Ioo 0 1) volume := by
            have hc1 := (Lp.memLp (δu.disp t).curvature).integrable one_le_two
            have hc2 := (Lp.memLp (δu.velBeam t).curvature).integrable one_le_two
            have hcont1 : Continuous fun x : ℝ ↦
                afmBenchmarkBeam.r x * (adjointQuadAmp t.1 * (2 - (2 / 1) * x)) := by
              rw [afmBenchmarkBeam_r]; fun_prop
            have hcont2 : Continuous fun x : ℝ ↦
                afmBenchmarkBeam.κ x * (adjointQuadAmp t.1 * (2 - (2 / 1) * x)) := by
              rw [afmBenchmarkBeam_κ]; fun_prop
            obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1.continuousOn
            obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2.continuousOn
            have ha := (hc1.bdd_mul (c := C1) hcont1.aestronglyMeasurable
              (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
                hC1 x (Ioo_subset_Icc_self hx))).add
              (hc2.bdd_mul (c := C2) hcont2.aestronglyMeasurable
                (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
                  hC2 x (Ioo_subset_Icc_self hx)))
            refine ha.congr ?_
            filter_upwards [benchmark_shape_smul_curvature_ae (adjointQuadAmp t.1)] with x hx
            rw [Pi.add_apply, hx]
            ring
          have hi3 : IntegrableOn (fun x ↦ adjointQuadAmp t.1 *
              (afmBenchmarkBeam.μ x * δu.vel t x * ψ₀.eval (projIcc 0 1 zero_le_one x) +
                afmBenchmarkBeam.κ x * (δu.velBeam t).curvature x * ψ₀.curvature x))
              (Ioo 0 1) volume := by
            have hv := (Lp.memLp (δu.vel t)).integrable one_le_two
            have hc2 := (Lp.memLp (δu.velBeam t).curvature).integrable one_le_two
            have hcont1 : Continuous fun x : ℝ ↦
                afmBenchmarkBeam.μ x * ψ₀.eval (projIcc 0 1 zero_le_one x) :=
              continuous_const.mul
                ((TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
                  (TauCeti.Wkp.firstOrderL 1 (ψ₀ : H2Space 1))).continuous.comp continuous_projIcc)
            have hcont2 : Continuous fun x : ℝ ↦
                afmBenchmarkBeam.κ x * (2 - (2 / 1) * x) := by
              rw [afmBenchmarkBeam_κ]; fun_prop
            obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1.continuousOn
            obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2.continuousOn
            have ha := (hv.bdd_mul (c := C1) hcont1.aestronglyMeasurable
              (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
                hC1 x (Ioo_subset_Icc_self hx))).add
              (hc2.bdd_mul (c := C2) hcont2.aestronglyMeasurable
                (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
                  hC2 x (Ioo_subset_Icc_self hx)))
            refine (ha.const_mul (adjointQuadAmp t.1)).congr ?_
            filter_upwards [galerkinShape_curvature_ae zero_lt_one] with x hx
            rw [Pi.add_apply, hx]
            ring
          have hi4 : IntegrableOn (fun x ↦ adjointQuadAmp t.1 *
              (afmBenchmarkBeam.r x * (δu.disp t).curvature x * ψ₀.curvature x))
              (Ioo 0 1) volume := by
            have hc1 := (Lp.memLp (δu.disp t).curvature).integrable one_le_two
            have hcont1 : Continuous fun x : ℝ ↦
                afmBenchmarkBeam.r x * (2 - (2 / 1) * x) := by
              rw [afmBenchmarkBeam_r]; fun_prop
            obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1.continuousOn
            refine ((hc1.bdd_mul (c := C1) hcont1.aestronglyMeasurable
              (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
                hC1 x (Ioo_subset_Icc_self hx))).const_mul (adjointQuadAmp t.1)).congr ?_
            filter_upwards [galerkinShape_curvature_ae zero_lt_one] with x hx
            rw [hx]
            ring
          rw [← integral_add hi1 hi2, ← integral_add hi3 hi4]
          refine integral_congr_ae ?_
          filter_upwards [benchmark_shape_smul_curvature_ae (adjointQuadAmp t.1),
            galerkinShape_curvature_ae zero_lt_one] with x hx1 hx2
          rw [benchmark_shape_smul_eval, galerkinShape_eval, hx1, hx2]
          ring
        have hstiff_disp :
            (∫ x in (0 : ℝ)..1,
              afmBenchmarkBeam.r x * (δu.disp t).curvature x * ψ₀.curvature x) =
            (K₀ / M₀) * I_disp t :=
          benchmark_mode_stiff_ratio (δu.disp_mem t)
        rw [h_eq, h_damp_vel t, hstiff_disp]
        ring
      have hb1 : (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
          afmBenchmarkBeam.ρA x * ((2 : ℝ) •
            TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x *
            (δu.disp t).eval (projIcc 0 1 zero_le_one x)) =
          I_disp t * 2 := by
        change ∫ x in (0 : ℝ)..1,
          afmBenchmarkBeam.ρA x * ((2 : ℝ) •
            TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x *
            (δu.disp t).eval (projIcc 0 1 zero_le_one x) = _
        dsimp only [I_disp]
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
          mul_comm, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (2 : ℝ) (TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)),
          benchmark_shape_ae, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, galerkinShape_eval,
          projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
        ring
      have hb23 : -(∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
          afmBenchmarkBeam.μ x * ((-2 * (1 - t.1)) •
            TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x *
            (δu.disp t).eval (projIcc 0 1 zero_le_one x)) +
          (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
            (afmBenchmarkBeam.r x * (adjointQuadAmp t.1 • ψ₀).curvature x -
              afmBenchmarkBeam.κ x * ((-2 * (1 - t.1)) • ψ₀).curvature x) *
              (δu.disp t).curvature x) =
          -((C₀ / M₀) * I_disp t) * (-2 * (1 - t.1)) +
            ((K₀ / M₀) * I_disp t) * adjointQuadAmp t.1 := by
        change -(∫ x in (0 : ℝ)..1,
          afmBenchmarkBeam.μ x * ((-2 * (1 - t.1)) •
            TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x *
            (δu.disp t).eval (projIcc 0 1 zero_le_one x)) +
          (∫ x in (0 : ℝ)..1,
            (afmBenchmarkBeam.r x * (adjointQuadAmp t.1 • ψ₀).curvature x -
              afmBenchmarkBeam.κ x * ((-2 * (1 - t.1)) • ψ₀).curvature x) *
              (δu.disp t).curvature x) = _
        have h_eq : -(∫ x in (0 : ℝ)..1,
            afmBenchmarkBeam.μ x * ((-2 * (1 - t.1)) •
              TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x *
              (δu.disp t).eval (projIcc 0 1 zero_le_one x)) +
            (∫ x in (0 : ℝ)..1,
              (afmBenchmarkBeam.r x * (adjointQuadAmp t.1 • ψ₀).curvature x -
                afmBenchmarkBeam.κ x * ((-2 * (1 - t.1)) • ψ₀).curvature x) *
                (δu.disp t).curvature x) =
            -((-2 * (1 - t.1)) *
              (∫ x in (0 : ℝ)..1,
                (afmBenchmarkBeam.μ x * (δu.disp t).eval (projIcc 0 1 zero_le_one x) *
                    ψ₀.eval (projIcc 0 1 zero_le_one x) +
                  afmBenchmarkBeam.κ x * (δu.disp t).curvature x * ψ₀.curvature x))) +
            adjointQuadAmp t.1 *
              (∫ x in (0 : ℝ)..1,
                afmBenchmarkBeam.r x * (δu.disp t).curvature x * ψ₀.curvature x) := by
          rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
            ← integral_const_mul, ← integral_const_mul, ← integral_neg]
          have hfin : volume.restrict (Ioo (0 : ℝ) 1) Set.univ < ⊤ := by
            rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top
          have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨hfin⟩
          have hi1 : IntegrableOn (fun x ↦ -(afmBenchmarkBeam.μ x *
              ((-2 * (1 - t.1)) • TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x *
              (δu.disp t).eval (projIcc 0 1 zero_le_one x))) (Ioo 0 1) volume := by
            have hl := (Lp.memLp ((-2 * (1 - t.1)) •
              TauCeti.Wkp.value 2 (ψ₀ : H2Space 1))).integrable one_le_two
            have hcont : Continuous fun x : ℝ ↦
                afmBenchmarkBeam.μ x * (δu.disp t).eval (projIcc 0 1 zero_le_one x) :=
              continuous_const.mul
                ((TauCeti.W1p.intervalRepresentativeL (p := 2) afmBenchmarkBeam.hℓ
                  (TauCeti.Wkp.firstOrderL 1
                    (δu.disp t : H2Space afmBenchmarkBeam.ℓ))).continuous.comp
                  continuous_projIcc)
            obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
            refine (hl.bdd_mul (c := C) hcont.aestronglyMeasurable
              (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
                hC x (Ioo_subset_Icc_self hx))).neg.congr ?_
            filter_upwards with x
            rw [Pi.neg_apply]
            ring
          have hi2 : IntegrableOn (fun x ↦
              (afmBenchmarkBeam.r x * (adjointQuadAmp t.1 • ψ₀).curvature x -
                afmBenchmarkBeam.κ x * ((-2 * (1 - t.1)) • ψ₀).curvature x) *
                (δu.disp t).curvature x) (Ioo 0 1) volume := by
            have hc1 := (Lp.memLp (δu.disp t).curvature).integrable one_le_two
            have hcont : Continuous fun x : ℝ ↦
                afmBenchmarkBeam.r x * (adjointQuadAmp t.1 * (2 - (2 / 1) * x)) -
                  afmBenchmarkBeam.κ x * (-2 * (1 - t.1) * (2 - (2 / 1) * x)) := by
              rw [afmBenchmarkBeam_r, afmBenchmarkBeam_κ]; fun_prop
            obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
            refine (hc1.bdd_mul (c := C) hcont.aestronglyMeasurable
              (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
                hC x (Ioo_subset_Icc_self hx))).congr ?_
            filter_upwards [benchmark_shape_smul_curvature_ae (adjointQuadAmp t.1),
              benchmark_shape_smul_curvature_ae (-2 * (1 - t.1))] with x hx1 hx2
            rw [hx1, hx2]
          have hi3 : IntegrableOn (fun x ↦ -((-2 * (1 - t.1)) *
              (afmBenchmarkBeam.μ x * (δu.disp t).eval (projIcc 0 1 zero_le_one x) *
                  ψ₀.eval (projIcc 0 1 zero_le_one x) +
                afmBenchmarkBeam.κ x * (δu.disp t).curvature x * ψ₀.curvature x)))
              (Ioo 0 1) volume := by
            have hc1 := (Lp.memLp (δu.disp t).curvature).integrable one_le_two
            have hcont1 : Continuous fun x : ℝ ↦ afmBenchmarkBeam.μ x *
                (δu.disp t).eval (projIcc 0 1 zero_le_one x) *
                ψ₀.eval (projIcc 0 1 zero_le_one x) :=
              (continuous_const.mul
                ((TauCeti.W1p.intervalRepresentativeL (p := 2) afmBenchmarkBeam.hℓ
                  (TauCeti.Wkp.firstOrderL 1
                    (δu.disp t : H2Space afmBenchmarkBeam.ℓ))).continuous.comp
                  continuous_projIcc)).mul
                ((TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
                  (TauCeti.Wkp.firstOrderL 1 (ψ₀ : H2Space 1))).continuous.comp continuous_projIcc)
            have hcont2 : Continuous fun x : ℝ ↦
                afmBenchmarkBeam.κ x * (2 - (2 / 1) * x) := by
              rw [afmBenchmarkBeam_κ]; fun_prop
            obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2.continuousOn
            have ha := hcont1.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.add
              (hc1.bdd_mul (c := C) hcont2.aestronglyMeasurable
                (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
                  hC x (Ioo_subset_Icc_self hx)))
            refine (ha.const_mul (-2 * (1 - t.1))).neg.congr ?_
            filter_upwards [galerkinShape_curvature_ae zero_lt_one] with x hx
            rw [Pi.neg_apply, Pi.add_apply, hx]
            ring
          have hi4 : IntegrableOn (fun x ↦ adjointQuadAmp t.1 *
              (afmBenchmarkBeam.r x * (δu.disp t).curvature x * ψ₀.curvature x))
              (Ioo 0 1) volume := by
            have hc1 := (Lp.memLp (δu.disp t).curvature).integrable one_le_two
            have hcont : Continuous fun x : ℝ ↦
                afmBenchmarkBeam.r x * (2 - (2 / 1) * x) := by
              rw [afmBenchmarkBeam_r]; fun_prop
            obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
            refine ((hc1.bdd_mul (c := C) hcont.aestronglyMeasurable
              (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
                hC x (Ioo_subset_Icc_self hx))).const_mul (adjointQuadAmp t.1)).congr ?_
            filter_upwards [galerkinShape_curvature_ae zero_lt_one] with x hx
            rw [hx]
            ring
          have h12 := integral_add hi1 hi2
          have h34 := integral_add hi3 hi4
          refine h12.symm.trans ((integral_congr_ae ?_).trans
            (h34.trans (congrArg (fun z ↦ z + _) (integral_neg _))))
          filter_upwards [Lp.coeFn_smul (-2 * (1 - t.1))
            (TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)), benchmark_shape_ae,
            benchmark_shape_smul_curvature_ae (adjointQuadAmp t.1),
            benchmark_shape_smul_curvature_ae (-2 * (1 - t.1)),
            galerkinShape_curvature_ae zero_lt_one,
            ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hx3 hx4 hx5 hmem
          rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, galerkinShape_eval,
            projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem), hx3, hx4, hx5]
          ring
        have hdamp_disp :
            (∫ x in (0 : ℝ)..1,
              (afmBenchmarkBeam.μ x * (δu.disp t).eval (projIcc 0 1 zero_le_one x) *
                  (galerkinShape 1 zero_lt_one).eval (projIcc 0 1 zero_le_one x) +
                afmBenchmarkBeam.κ x * (δu.disp t).curvature x *
                  (galerkinShape 1 zero_lt_one).curvature x)) =
            (C₀ / M₀) * I_disp t :=
          benchmark_mode_damping_ratio (δu.disp_mem t)
        have hstiff_disp :
            (∫ x in (0 : ℝ)..1,
              afmBenchmarkBeam.r x * (δu.disp t).curvature x *
                (galerkinShape 1 zero_lt_one).curvature x) =
            (K₀ / M₀) * I_disp t :=
          benchmark_mode_stiff_ratio (δu.disp_mem t)
        rw [h_eq, hdamp_disp, hstiff_disp]
        ring
      linarith [hf1, hf23, hb1, hb23]
    have hd_disp : HasDerivWithinAt
        (fun τ : ℝ ↦ I_disp (projIcc 0 1 zero_le_one τ)) (I_vel t) (Icc 0 1) t.1 :=
      δu.disp_vel_hasDerivAt ψ₀ hψ₀_mem t
    have hd_vel : HasDerivWithinAt
        (fun τ : ℝ ↦ I_vel (projIcc 0 1 zero_le_one τ)) (I_acc t) (Icc 0 1) t.1 :=
      δu.vel_acc_hasDerivAt ψ₀ hψ₀_mem t
    have hd_q : HasDerivWithinAt adjointQuadAmp (-2 * (1 - t.1)) (Icc 0 1) t.1 :=
      (adjointQuadAmp_hasDerivAt t.1).hasDerivWithinAt
    have hd_lin : HasDerivWithinAt
        (fun τ : ℝ ↦ 2 * (1 - τ) + (C₀ / M₀) * adjointQuadAmp τ)
        (-2 + (C₀ / M₀) * (-2 * (1 - t.1))) (Icc 0 1) t.1 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s)) (-2) t.1 := by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t.1 :=
          ((hasDerivAt_const t.1 (1 : ℝ)).sub (hasDerivAt_id t.1)).congr_deriv (by ring)
        exact (hsub.const_mul 2).congr_deriv (by ring)
      exact (h1.add ((adjointQuadAmp_hasDerivAt t.1).const_mul (C₀ / M₀))).hasDerivWithinAt
    have hprod1 := hd_vel.mul hd_q
    have hprod2 := hd_disp.mul hd_lin
    have hsum := hprod1.add hprod2
    have hcongr : EqOn
        (fun τ : ℝ ↦
          let s := projIcc 0 1 zero_le_one τ
          ∫ x in (0 : ℝ)..1,
            (afmBenchmarkBeam.ρA x * δu.vel s x *
                (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) -
              afmBenchmarkBeam.ρA x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
                ((-2 * (1 - s.1)) •
                  TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x +
              afmBenchmarkBeam.μ x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
                (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) +
              afmBenchmarkBeam.κ x * (δu.disp s).curvature x *
                (adjointQuadAmp s.1 • ψ₀).curvature x))
        (fun τ : ℝ ↦
          I_vel (projIcc 0 1 zero_le_one τ) * adjointQuadAmp τ +
            I_disp (projIcc 0 1 zero_le_one τ) *
              (2 * (1 - τ) + (C₀ / M₀) * adjointQuadAmp τ))
        (Icc 0 1) := by
      intro τ hτ
      dsimp only
      rw [h_lhs_simp (projIcc 0 1 zero_le_one τ), projIcc_of_mem zero_le_one hτ]
    have hval_eq :
        (let s := projIcc 0 1 zero_le_one t.1
         ∫ x in (0 : ℝ)..1,
           (afmBenchmarkBeam.ρA x * δu.vel s x *
               (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) -
             afmBenchmarkBeam.ρA x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
               ((-2 * (1 - s.1)) •
                 TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x +
             afmBenchmarkBeam.μ x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
               (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) +
             afmBenchmarkBeam.κ x * (δu.disp s).curvature x *
               (adjointQuadAmp s.1 • ψ₀).curvature x)) =
        I_vel (projIcc 0 1 zero_le_one t.1) * adjointQuadAmp t.1 +
          I_disp (projIcc 0 1 zero_le_one t.1) *
            (2 * (1 - t.1) + (C₀ / M₀) * adjointQuadAmp t.1) :=
      hcongr t.2
    change HasDerivWithinAt
      (fun τ : ℝ ↦
        let s := projIcc 0 1 zero_le_one τ
        ∫ x in (0 : ℝ)..1,
          (afmBenchmarkBeam.ρA x * δu.vel s x *
              (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) -
            afmBenchmarkBeam.ρA x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
              ((-2 * (1 - s.1)) •
                TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x +
            afmBenchmarkBeam.μ x * (δu.disp s).eval (projIcc 0 1 zero_le_one x) *
              (adjointQuadAmp s.1 • ψ₀).eval (projIcc 0 1 zero_le_one x) +
            afmBenchmarkBeam.κ x * (δu.disp s).curvature x *
              (adjointQuadAmp s.1 • ψ₀).curvature x))
      (((∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
            afmBenchmarkBeam.ρA x * δu.acc t x *
              (adjointQuadAmp t.1 • ψ₀).eval (projIcc 0 1 zero_le_one x)) +
          (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
            afmBenchmarkBeam.μ x * δu.vel t x *
              (adjointQuadAmp t.1 • ψ₀).eval (projIcc 0 1 zero_le_one x)) +
          (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
            (afmBenchmarkBeam.r x * (δu.disp t).curvature x +
              afmBenchmarkBeam.κ x * (δu.velBeam t).curvature x) *
              (adjointQuadAmp t.1 • ψ₀).curvature x)) -
        ((∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
            afmBenchmarkBeam.ρA x * ((2 : ℝ) •
              TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x *
              (δu.disp t).eval (projIcc 0 1 zero_le_one x)) -
          (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
            afmBenchmarkBeam.μ x * ((-2 * (1 - t.1)) •
              TauCeti.Wkp.value 2 (ψ₀ : H2Space 1)) x *
              (δu.disp t).eval (projIcc 0 1 zero_le_one x)) +
          (∫ x in (0 : ℝ)..afmBenchmarkBeam.ℓ,
            (afmBenchmarkBeam.r x * (adjointQuadAmp t.1 • ψ₀).curvature x -
              afmBenchmarkBeam.κ x * ((-2 * (1 - t.1)) • ψ₀).curvature x) *
              (δu.disp t).curvature x)))
      (Icc 0 1) t.1
    rw [h_rhs_simp]
    have hproj_t : projIcc 0 1 zero_le_one t.1 = ⟨t.1, t.2⟩ :=
      projIcc_of_mem zero_le_one t.2
    rw [hproj_t] at hsum
    exact hsum.congr hcongr hval_eq

private lemma integral_adjointSlope_unitRamp :
    (∫ t in (0 : ℝ)..1,
      TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
        (galerkinAdjointSolution.tipSlope : H1Time 1) (projIcc 0 1 zero_le_one t) *
        unitRampShearForce.eval (projIcc 0 1 zero_le_one t)) = 1 / 12 := by
  have heq : (∫ t in (0 : ℝ)..1,
      TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
        (galerkinAdjointSolution.tipSlope : H1Time 1) (projIcc 0 1 zero_le_one t) *
        unitRampShearForce.eval (projIcc 0 1 zero_le_one t)) =
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 * t) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hmem
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    have h1 : TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
        (galerkinAdjointSolution.tipSlope : H1Time 1) ⟨t, Ioo_subset_Icc_self hmem⟩ =
        (1 - t) ^ 2 := by
      change TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
        ((1 : ℝ) • h1OfContDiff zero_lt_one adjointQuadAmp adjointQuadAmp_contDiff)
        ⟨t, Ioo_subset_Icc_self hmem⟩ = (1 - t) ^ 2
      rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, h1OfContDiff_rep]
      simp [adjointQuadAmp]
    have h2 : unitRampShearForce.eval ⟨t, Ioo_subset_Icc_self hmem⟩ = t := by
      change TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
        (TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2)) ⟨t, Ioo_subset_Icc_self hmem⟩ = t
      rw [TauCeti.W1p.intervalRepresentativeL_intervalCoord]
    rw [h1, h2]
  rw [heq]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - 2 * s ^ 3 / 3 + s ^ 4 / 4) ((1 - t) ^ 2 * t) t := by
    intro t _
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t / 2) t := by
      simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have hd3 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3 / 3) (2 * (3 * t ^ 2) / 3) t := by
      simpa using ((hasDerivAt_pow 3 t).const_mul (2 : ℝ)).div_const (3 : ℝ)
    have hd4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4) (4 * t ^ 3 / 4) t := by
      simpa using (hasDerivAt_pow 4 t).div_const (4 : ℝ)
    exact ((hd2.sub hd3).add hd4).congr_deriv (by ring)
  have hint_poly : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ 2 * s) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_poly]
  norm_num

/-- Constructive counterexample on `afmBenchmarkBeam` (`h = 0.2`, `θ = π / 36`, `0 < C_θ < 1`),
`unitRampShearForce` (`g(t) = t`), and `galerkinAdjointSolution` (`φ(x, t) = (1 - t)² ψ₀(x)`)
proving that replacing `C_θ` by `C_θ²` in the input-output identity `\label{23}` (and hence in the
Fréchet gradient `\label{26}`–`\label{28}`) fails. -/
theorem adjoint_formula_cThetaSq_counterexample :
    ∃ (V : Submodule ℝ (V2Beam afmBenchmarkBeam.ℓ afmBenchmarkBeam.hℓ))
      (p : L2Time 1)
      (φ : AdjointBeamSolution afmBenchmarkBeam V p)
      (δu : WeakBeamSolution afmBenchmarkBeam V unitRampShearForce),
      ∫ t in (0 : ℝ)..1, p t * δu.tipDisp.eval (projIcc 0 1 zero_le_one t) ≠
        ∫ t in (0 : ℝ)..1,
          (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one φ.tipDisp
              (projIcc 0 1 zero_le_one t) +
            afmBenchmarkBeam.tipMomentCoeffSq *
              TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one φ.tipSlope
                (projIcc 0 1 zero_le_one t)) *
            unitRampShearForce.eval (projIcc 0 1 zero_le_one t) := by
  refine ⟨galerkinModeSubmodule afmBenchmarkBeam, galerkinAdjointLoad,
    galerkinAdjointSolution, (galerkinForwardSolver afmBenchmarkBeam).solve unitRampShearForce, ?_⟩
  have htrue := galerkinAdjointSolution.adjoint_duality
    ((galerkinForwardSolver afmBenchmarkBeam).solve unitRampShearForce)
  intro hfalse
  have heq :
      (∫ t in (0 : ℝ)..1,
        (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
            (galerkinAdjointSolution.tipDisp : H1Time 1) (projIcc 0 1 zero_le_one t) +
          afmBenchmarkBeam.tipMomentCoeff *
            TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
              (galerkinAdjointSolution.tipSlope : H1Time 1) (projIcc 0 1 zero_le_one t)) *
          unitRampShearForce.eval (projIcc 0 1 zero_le_one t)) =
      ∫ t in (0 : ℝ)..1,
        (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
            (galerkinAdjointSolution.tipDisp : H1Time 1) (projIcc 0 1 zero_le_one t) +
          afmBenchmarkBeam.tipMomentCoeffSq *
            TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
              (galerkinAdjointSolution.tipSlope : H1Time 1) (projIcc 0 1 zero_le_one t)) *
          unitRampShearForce.eval (projIcc 0 1 zero_le_one t) :=
    htrue.symm.trans hfalse
  have hsub_zero :
      (∫ t in (0 : ℝ)..1,
        (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
            (galerkinAdjointSolution.tipDisp : H1Time 1) (projIcc 0 1 zero_le_one t) +
          afmBenchmarkBeam.tipMomentCoeff *
            TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
              (galerkinAdjointSolution.tipSlope : H1Time 1) (projIcc 0 1 zero_le_one t)) *
          unitRampShearForce.eval (projIcc 0 1 zero_le_one t)) -
      (∫ t in (0 : ℝ)..1,
        (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
            (galerkinAdjointSolution.tipDisp : H1Time 1) (projIcc 0 1 zero_le_one t) +
          afmBenchmarkBeam.tipMomentCoeffSq *
            TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
              (galerkinAdjointSolution.tipSlope : H1Time 1) (projIcc 0 1 zero_le_one t)) *
          unitRampShearForce.eval (projIcc 0 1 zero_le_one t)) = 0 :=
    sub_eq_zero.2 heq
  have hc_disp : Continuous fun t : ℝ ↦
      TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
        (galerkinAdjointSolution.tipDisp : H1Time 1) (projIcc 0 1 zero_le_one t) :=
    (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
      (galerkinAdjointSolution.tipDisp : H1Time 1)).continuous.comp continuous_projIcc
  have hc_slope : Continuous fun t : ℝ ↦
      TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
        (galerkinAdjointSolution.tipSlope : H1Time 1) (projIcc 0 1 zero_le_one t) :=
    (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
      (galerkinAdjointSolution.tipSlope : H1Time 1)).continuous.comp continuous_projIcc
  have hc_g : Continuous fun t : ℝ ↦ unitRampShearForce.eval (projIcc 0 1 zero_le_one t) :=
    (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
      (unitRampShearForce : H1Time 1)).continuous.comp continuous_projIcc
  have hi1 : IntervalIntegrable (fun t : ℝ ↦
      (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
          (galerkinAdjointSolution.tipDisp : H1Time 1) (projIcc 0 1 zero_le_one t) +
        afmBenchmarkBeam.tipMomentCoeff *
          TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
            (galerkinAdjointSolution.tipSlope : H1Time 1) (projIcc 0 1 zero_le_one t)) *
        unitRampShearForce.eval (projIcc 0 1 zero_le_one t)) volume 0 1 :=
    ((hc_disp.add (continuous_const.mul hc_slope)).mul hc_g).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t : ℝ ↦
      (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
          (galerkinAdjointSolution.tipDisp : H1Time 1) (projIcc 0 1 zero_le_one t) +
        afmBenchmarkBeam.tipMomentCoeffSq *
          TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
            (galerkinAdjointSolution.tipSlope : H1Time 1) (projIcc 0 1 zero_le_one t)) *
        unitRampShearForce.eval (projIcc 0 1 zero_le_one t)) volume 0 1 :=
    ((hc_disp.add (continuous_const.mul hc_slope)).mul hc_g).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hi1 hi2] at hsub_zero
  have hfactor :
      (∫ t in (0 : ℝ)..1,
        ((TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
            (galerkinAdjointSolution.tipDisp : H1Time 1) (projIcc 0 1 zero_le_one t) +
          afmBenchmarkBeam.tipMomentCoeff *
            TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
              (galerkinAdjointSolution.tipSlope : H1Time 1) (projIcc 0 1 zero_le_one t)) *
          unitRampShearForce.eval (projIcc 0 1 zero_le_one t) -
        (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
            (galerkinAdjointSolution.tipDisp : H1Time 1) (projIcc 0 1 zero_le_one t) +
          afmBenchmarkBeam.tipMomentCoeffSq *
            TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
              (galerkinAdjointSolution.tipSlope : H1Time 1) (projIcc 0 1 zero_le_one t)) *
          unitRampShearForce.eval (projIcc 0 1 zero_le_one t))) =
      (afmBenchmarkBeam.tipMomentCoeff - afmBenchmarkBeam.tipMomentCoeffSq) *
        (∫ t in (0 : ℝ)..1,
          TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
            (galerkinAdjointSolution.tipSlope : H1Time 1) (projIcc 0 1 zero_le_one t) *
            unitRampShearForce.eval (projIcc 0 1 zero_le_one t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hfactor, integral_adjointSlope_unitRamp] at hsub_zero
  have hne_c : afmBenchmarkBeam.tipMomentCoeff ≠ afmBenchmarkBeam.tipMomentCoeffSq := by
    rw [afmBenchmarkBeam.tipMomentCoeffSq_def, afmBenchmarkBeam.tipMomentCoeff_def,
      afmBenchmarkBeam_h, afmBenchmarkBeam_θ]
    have hcos_pos : 0 < Real.cos (Real.pi / 36) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_le : Real.cos (Real.pi / 36) ≤ 1 := Real.cos_le_one _
    have hc_pos : 0 < 2 * (1 / 5 : ℝ) * Real.cos (Real.pi / 36) / Real.pi := by positivity
    have hc_lt : 2 * (1 / 5 : ℝ) * Real.cos (Real.pi / 36) / Real.pi < 1 := by
      rw [div_lt_one Real.pi_pos]
      linarith [Real.two_le_pi]
    nlinarith
  rcases mul_eq_zero.1 hsub_zero with hc | h12
  · exact hne_c (sub_eq_zero.1 hc)
  · norm_num at h12

end BenchmarkCounterexample

end Papers.arxiv_2306_03037
