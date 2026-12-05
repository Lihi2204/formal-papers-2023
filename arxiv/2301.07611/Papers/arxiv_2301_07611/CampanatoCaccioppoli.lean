module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2301_07611.Defs
public import Papers.arxiv_2301_07611.PeriodicLift
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.MeasureTheory.Function.Campanato
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.PDE.Caccioppoli.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
import TauCeti.Topology.MetricSpace.Holder

/-!
# Campanato Spaces, Uniform Ellipticity, and Caccioppoli Inequalities

This module formalizes the Campanato–Hölder embedding, scaling of the Poincaré–Wirtinger constant,
gradient Campanato criterion, scaled cutoff functions, uniform ellipticity, and Caccioppoli energy
inequalities from Appendix B of `JMFM_resubmission.tex`
(`arXiv:2301.07611v2`, `def:Campanato` through `cor:Caccioppoli`, lines 1808–1959) under standard
Lean axioms.

## Main declarations

* `IsCampanato`, `IsCampanatoTorus`, `campanato_implies_holder`: Campanato spaces and the
  embedding of $L^2$-based Campanato functions into Hölder spaces $C^{0,\alpha}$.
* `scaling_Poincare_constant`, `suff_Campanato_cond_gradients`: scaling of the Poincaré–Wirtinger
  constant on balls and Morrey–Campanato gradient criterion for Hölder continuity on
  $\mathbb{T}^3$.
* `careful_scale_test_func`: smooth radial cutoffs between concentric balls with $O((R - r)^{-1})$
  gradient bound.
* `IsUniformlyElliptic`: uniform ellipticity for symmetric matrix-valued coefficient fields.
* `liftW1p_energyFormH1_eq_zero`, `prelude_Caccioppoli`, `cor_Caccioppoli`: Caccioppoli energy
  inequalities for homogeneous elliptic equations in divergence form.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set TopologicalSpace Topology UnitAddTorus
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

/-! ### 1. Campanato Functions and Embedding into Hölder Spaces -/

/-- A function `u : EuclideanSpace ℝ (Fin d) → ℝ` is Campanato regular of order `α ∈ (0, 1)`
with constant `K > 0` if `u ∈ L²_loc(ℝ^d)` and for every ball `B(x, R)` (`R > 0`),
`∫_{B(x, R)} (u - u_{x,R})^2 ≤ K^2 * R^(d + 2α)`. -/
def IsCampanato (d : ℕ) (α K : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ 0 < K ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      MemLp u 2 (volume.restrict (Metric.ball x R))) ∧
    ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      ∫ y in Metric.ball x R, (u y - ⨍ z in Metric.ball x R, u z) ^ 2 ≤
        K ^ 2 * R ^ ((d : ℝ) + 2 * α)

/-- Definitional unfolding of `IsCampanato`. -/
theorem isCampanato_def (d : ℕ) (α K : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCampanato d α K u ↔
      0 < α ∧ α < 1 ∧ 0 < K ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
          MemLp u 2 (volume.restrict (Metric.ball x R))) ∧
        ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
          ∫ y in Metric.ball x R, (u y - ⨍ z in Metric.ball x R, u z) ^ 2 ≤
            K ^ 2 * R ^ ((d : ℝ) + 2 * α) := Iff.rfl

/-- Unfolding lemma for `IsCampanato`. -/
@[simp]
theorem isCampanato_iff (d : ℕ) (α K : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCampanato d α K u ↔
      0 < α ∧ α < 1 ∧ 0 < K ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
          MemLp u 2 (volume.restrict (Metric.ball x R))) ∧
        ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
          ∫ y in Metric.ball x R, (u y - ⨍ z in Metric.ball x R, u z) ^ 2 ≤
            K ^ 2 * R ^ ((d : ℝ) + 2 * α) := Iff.rfl

/-- A periodic function `u : L2Torus` is Campanato regular of order `α ∈ (0, 1)` with constant
`K > 0` if `∫_{B(x, R)} (liftTorus u - u_{x,R})^2 ≤ K^2 * R^(3 + 2α)` for all `x`, `R > 0`. -/
def IsCampanatoTorus (α K : ℝ) (u : L2Torus) : Prop :=
  0 < α ∧ α < 1 ∧ 0 < K ∧
    ∀ (x : EuclideanSpace ℝ (Fin 3)) (R : ℝ), 0 < R →
      ∫ y in Metric.ball x R,
          (liftTorus u y - ⨍ z in Metric.ball x R, liftTorus u z) ^ 2 ≤
        K ^ 2 * R ^ ((3 : ℝ) + 2 * α)

/-- Definitional unfolding of `IsCampanatoTorus`. -/
theorem isCampanatoTorus_def (α K : ℝ) (u : L2Torus) :
    IsCampanatoTorus α K u ↔
      0 < α ∧ α < 1 ∧ 0 < K ∧
        ∀ (x : EuclideanSpace ℝ (Fin 3)) (R : ℝ), 0 < R →
          ∫ y in Metric.ball x R,
              (liftTorus u y - ⨍ z in Metric.ball x R, liftTorus u z) ^ 2 ≤
            K ^ 2 * R ^ ((3 : ℝ) + 2 * α) := Iff.rfl

/-- Unfolding lemma for `IsCampanatoTorus`. -/
@[simp]
theorem isCampanatoTorus_iff (α K : ℝ) (u : L2Torus) :
    IsCampanatoTorus α K u ↔
      0 < α ∧ α < 1 ∧ 0 < K ∧
        ∀ (x : EuclideanSpace ℝ (Fin 3)) (R : ℝ), 0 < R →
          ∫ y in Metric.ball x R,
              (liftTorus u y - ⨍ z in Metric.ball x R, liftTorus u z) ^ 2 ≤
            K ^ 2 * R ^ ((3 : ℝ) + 2 * α) := Iff.rfl

/-- A periodic Campanato function lifts to a Euclidean Campanato function on $\mathbb{R}^3$. -/
theorem IsCampanatoTorus.isCampanato {α K : ℝ} {u : L2Torus} (hu : IsCampanatoTorus α K u) :
    IsCampanato 3 α K (liftTorus u) :=
  ⟨hu.1, hu.2.1, hu.2.2.1,
    fun _ _ _ ↦ memLp_liftTorus_of_isBounded Metric.isBounded_ball (Lp.memLp u), hu.2.2.2⟩

private lemma restrict_closedBall_eq_ball {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.closedBall x R) =
      volume.restrict (Metric.ball x R) :=
  Measure.restrict_congr_set
    (Measure.addHaar_closedBall_ae_eq_ball_of_ne_zero volume x R hR.ne')

private lemma measureReal_closedBall_eq_ball {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall x R) =
      volume.real (Metric.ball x R) := by
  rw [measureReal_def, ← Measure.restrict_apply_univ, restrict_closedBall_eq_ball x hR,
    Measure.restrict_apply_univ, ← measureReal_def]

private lemma locallyIntegrable_of_ball_memLp {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      MemLp u 2 (volume.restrict (Metric.ball x R))) :
    LocallyIntegrable u volume := fun x ↦
  have : IsFiniteMeasure (volume.restrict (Metric.ball x 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
    (hu x 1 zero_lt_one).integrable one_le_two⟩

/-- Bridge from `IsCampanato` to `campanatoSeminormPow`: `[u]_{2, d+2α}^2 ≤ K^2`. -/
theorem campanatoSeminormPow_le_of_isCampanato {d : ℕ} {α K : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsCampanato d α K u) :
    TauCeti.MeasureTheory.campanatoSeminormPow volume Set.univ 2 ((d : ℝ) + 2 * α) u ≤
      ENNReal.ofReal (K ^ 2) := by
  refine TauCeti.MeasureTheory.campanatoSeminormPow_le_iff.2 fun x _ r hr ↦ ?_
  rw [Measure.restrict_univ, restrict_closedBall_eq_ball x hr]
  have : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint : IntegrableOn (fun y ↦ (u y - ⨍ z in Metric.ball x r, u z) ^ 2)
      (Metric.ball x r) volume := ((hu.2.2.2.1 x r hr).sub (memLp_const _)).integrable_sq
  have hlin : ∫⁻ y in Metric.ball x r, ‖u y - ⨍ z in Metric.ball x r, u z‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ y in Metric.ball x r, (u y - ⨍ z in Metric.ball x r, u z) ^ 2) := by
    simp_rw [fun y ↦ show ‖u y - ⨍ z in Metric.ball x r, u z‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal ((u y - ⨍ z in Metric.ball x r, u z) ^ 2) by
      rw [← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]]
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  rw [hlin, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hu.2.2.2.2 x r hr)
    (Real.rpow_nonneg hr.le _)).trans_eq ?_)
  rw [mul_left_comm, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma setAverage_norm_sub_le_of_ball_sq {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {α M : ℝ} (hM : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hmem : MemLp u 2 (volume.restrict (Metric.ball x r)))
    (hb : ∫ y in Metric.ball x r, (u y - ⨍ z in Metric.ball x r, u z) ^ 2 ≤
      M ^ 2 * r ^ ((d : ℝ) + 2 * α)) :
    ⨍ y in Metric.closedBall x r, ‖u y - ⨍ z in Metric.closedBall x r, u z‖ ≤
      (M / Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))) * r ^ α := by
  let vol0 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvol0 : 0 < vol0 :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hres := restrict_closedBall_eq_ball x hr
  have hvol_real := measureReal_closedBall_eq_ball x hr
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall x r)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  let a := ⨍ z in Metric.closedBall x r, u z
  have ha_eq : a = ⨍ z in Metric.ball x r, u z := by simp only [a, setAverage_eq, hres, hvol_real]
  have hsub : MemLp (fun y ↦ u y - a) 2 (volume.restrict (Metric.closedBall x r)) :=
    (hres ▸ hmem).sub (memLp_const a)
  have hcs := TauCeti.sq_setAverage_norm_le_setAverage_norm_sq
    (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne
    (hsub.integrable one_le_two) hsub.norm.integrable_sq
  have hvol : volume.real (Metric.closedBall x r) = r ^ d * vol0 := by
    rw [hvol_real, Measure.addHaar_real_ball_of_pos volume x hr, finrank_euclideanSpace_fin]
  refine le_of_sq_le_sq (hcs.trans ?_) (by positivity)
  rw [setAverage_eq, smul_eq_mul, hvol, show ∫ y in Metric.closedBall x r, ‖u y - a‖ ^ 2 =
    ∫ y in Metric.ball x r, (u y - ⨍ z in Metric.ball x r, u z) ^ 2 by
    simp only [hres, ha_eq, Real.norm_eq_abs, sq_abs]]
  calc (r ^ d * vol0)⁻¹ * ∫ y in Metric.ball x r, (u y - ⨍ z in Metric.ball x r, u z) ^ 2
      ≤ (r ^ d * vol0)⁻¹ * (M ^ 2 * r ^ ((d : ℝ) + 2 * α)) := by gcongr
    _ = (M ^ 2 / vol0) * (r ^ (-(d : ℝ)) * r ^ ((d : ℝ) + 2 * α)) := by
        rw [← Real.rpow_natCast r d, Real.rpow_neg hr.le, mul_inv]; ring
    _ = (M / Real.sqrt vol0 * r ^ α) ^ 2 := by
        rw [← Real.rpow_add hr, show -(d : ℝ) + ((d : ℝ) + 2 * α) = 2 * α by ring, mul_pow,
          div_pow, Real.sq_sqrt hvol0.le, ← Real.rpow_natCast (r ^ α) 2, ← Real.rpow_mul hr.le,
          Nat.cast_ofNat, mul_comm α 2]

/-- **Campanato implies Hölder (Euclidean spaces)**: if `u : EuclideanSpace ℝ (Fin d) → ℝ`
is Campanato of order `α ∈ (0, 1)` with constant `K`, then `u` agrees a.e. with its
precise representative, which is globally `α`-Hölder continuous with constant `C(d, α) * K`. -/
theorem campanato_implies_holder_euclidean (d : ℕ) {α : ℝ} (hα0 : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ},
      IsCampanato d α K u →
        u =ᵐ[volume] TauCeti.MeasureTheory.preciseRepresentative volume u ∧
        HolderWith (Real.toNNReal (C * K)) ⟨α, hα0.le⟩
          (TauCeti.MeasureTheory.preciseRepresentative volume u) := by
  let vol0 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvol0 : 0 < vol0 :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let C₀ : ℝ := 2 * 2 ^ α * (2 ^ d / (1 - 2 ^ (-α)))
  have hC₀ : 0 < C₀ := mul_pos (by positivity) (div_pos (by positivity)
    (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα0))))
  refine ⟨C₀ / Real.sqrt vol0, div_pos hC₀ (Real.sqrt_pos.2 hvol0), fun {K u} hu ↦ ?_⟩
  have hK : 0 < K := hu.2.2.1
  have hloc := locallyIntegrable_of_ball_memLp hu.2.2.2.1
  let αnn : ℝ≥0 := ⟨α, hα0.le⟩
  have hhol := TauCeti.MeasureTheory.holderWith_preciseRepresentative_of_setAverage_norm_sub_le
    (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (μ := volume) (f := u)
    (α := αnn) (M := Real.toNNReal (K / Real.sqrt vol0)) hα0 hloc
    fun x r hr ↦ by
      rw [Real.coe_toNNReal _ (by positivity)]
      exact setAverage_norm_sub_le_of_ball_sq hK.le hr (hu.2.2.2.1 x r hr) (hu.2.2.2.2 x r hr)
  have hαnn_coe : (αnn : ℝ) = α := rfl
  have hconst_eq : (Real.toNNReal
      (2 * 2 ^ (αnn : ℝ) * (2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) /
        (1 - 2 ^ (-(αnn : ℝ))))) *
      Real.toNNReal (K / Real.sqrt vol0) : ℝ≥0) = Real.toNNReal ((C₀ / Real.sqrt vol0) * K) := by
    rw [hαnn_coe, finrank_euclideanSpace_fin, ← Real.toNNReal_mul (by positivity)]
    congr 1; dsimp only [C₀]; ring
  rw [hconst_eq] at hhol
  exact ⟨TauCeti.MeasureTheory.ae_eq_preciseRepresentative hloc, hhol⟩

private lemma setAverage_closedBall_liftTorus_add_latticeShift (u : L2Torus)
    (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℤ) (r : ℝ) :
    ⨍ y in Metric.closedBall (x + latticeShift k) r, liftTorus u y =
      ⨍ y in Metric.closedBall x r, liftTorus u y := by
  let e := MeasurableEquiv.addRight (latticeShift k)
  have hpre : e ⁻¹' Metric.closedBall (x + latticeShift k) r = Metric.closedBall x r := by
    ext y; simp [e, Metric.mem_closedBall, dist_eq_norm]
  have h1 := TauCeti.setAverage_comp_preimage_of_map_eq_smul (e := e) (μ := volume) (ν := volume)
    (a := 1) (by simpa [e] using map_add_right_eq_self volume (latticeShift k)) one_ne_zero
    ENNReal.one_ne_top (liftTorus u) (Metric.closedBall (x + latticeShift k) r)
  rw [hpre] at h1
  simpa only [e, MeasurableEquiv.coe_addRight, liftTorus_periodic] using h1.symm

open TauCeti.MeasureTheory in
/-- **Local-scale Campanato implies Hölder on $\mathbb{T}^3$**: if `u : L2Torus` satisfies
`∫_{B(x, r)} |liftTorus u - u_{x, r}|^2 ≤ K^2 * r^(3 + 2α)` for all `x ∈ ℝ³` and `0 < r ≤ 1`,
then `u` agrees a.e. with a continuous `ū : C(T3, ℝ)` satisfying both `|ū z| ≤ C(α) * (K + ‖u‖)`
and global `α`-Hölder continuity on `ℝ³` with constant `C(α) * (K + ‖u‖)`. -/
theorem campanato_implies_holder_of_local {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ}, 0 ≤ K → ∀ (u : L2Torus),
      (∀ (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r → r ≤ 1 →
        ∫ y in Metric.ball x r,
            (liftTorus u y - ⨍ z in Metric.ball x r, liftTorus u z) ^ 2 ≤
          K ^ 2 * r ^ ((3 : ℝ) + 2 * α)) →
      ∃ ū : C(T3, ℝ),
        (u : T3 → ℝ) =ᵐ[torusMeasure] ū ∧
        (∀ z : T3, |ū z| ≤ C * (K + ‖u‖)) ∧
        HolderWith (Real.toNNReal (C * (K + ‖u‖))) ⟨α, hα0.le⟩
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ ū (toTorus x)) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3),
          ū (toTorus x) = TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus u) x := by
  let vol0 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hvol0 : 0 < vol0 :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let C₁ : ℝ := 2 ^ (3 : ℕ) / (1 - 2 ^ (-α))
  have hC₁ : 0 < C₁ := div_pos (by positivity)
    (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα0)))
  let M₀ : ℝ := max (C₁ / Real.sqrt vol0) (1 / Real.sqrt vol0)
  let C : ℝ := max (2 * 2 ^ α * M₀) M₀
  refine ⟨C, lt_of_lt_of_le (lt_max_of_lt_left (div_pos hC₁ (Real.sqrt_pos.2 hvol0)))
    (le_max_right _ _), fun {K} hK u hcamp ↦ ?_⟩
  have hmem (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
      MemLp (liftTorus u) 2 (volume.restrict (Metric.ball x r)) :=
    memLp_liftTorus_of_isBounded Metric.isBounded_ball (Lp.memLp u)
  have hloc := locallyIntegrable_of_ball_memLp fun x r _ ↦ hmem x r
  have havg_bd (x : EuclideanSpace ℝ (Fin 3)) :
      ‖⨍ y in Metric.closedBall x 1, liftTorus u y‖ ≤ (1 / Real.sqrt vol0) * ‖u‖ := by
    have hres := restrict_closedBall_eq_ball x zero_lt_one
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall x 1)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    have hmem_c : MemLp (liftTorus u) 2 (volume.restrict (Metric.closedBall x 1)) := hres ▸ hmem x 1
    have hcs := TauCeti.sq_setAverage_norm_le_setAverage_norm_sq
      (measure_closedBall_pos volume x zero_lt_one).ne' measure_closedBall_lt_top.ne
      (hmem_c.integrable one_le_two) hmem_c.norm.integrable_sq
    have hl2 : ∫ y in Metric.ball x 1, (liftTorus u y) ^ 2 ≤ ‖u‖ ^ 2 := by
      have hm1 := hmem x 1
      rw [show ∫ y in Metric.ball x 1, (liftTorus u y) ^ 2 = ‖hm1.toLp (liftTorus u)‖ ^ 2 by
        rw [hm1.norm_toLp_sq]; simp only [Real.norm_eq_abs, sq_abs], Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae hm1.coeFn_toLp, liftTorus_def]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
        (eLpNorm_ball_comp_toTorus_le (Lp.memLp u).aestronglyMeasurable 2 x
          (by linarith [Real.two_le_pi]))) 2
    have hvol1 : volume.real (Metric.closedBall x 1) = vol0 := by
      rw [measureReal_closedBall_eq_ball x zero_lt_one, Measure.addHaar_real_ball_of_pos volume x
        zero_lt_one, finrank_euclideanSpace_fin, one_pow, one_mul]
    have hnorm_sq : (⨍ y in Metric.closedBall x 1, ‖liftTorus u y‖) ^ 2 ≤
        ((1 / Real.sqrt vol0) * ‖u‖) ^ 2 := hcs.trans <| by
      rw [setAverage_eq, smul_eq_mul, hvol1, show ∫ y in Metric.closedBall x 1,
          ‖liftTorus u y‖ ^ 2 = ∫ y in Metric.ball x 1, (liftTorus u y) ^ 2 by simp [hres],
        mul_pow, _root_.one_div_pow, Real.sq_sqrt hvol0.le, ← inv_eq_one_div]
      gcongr
    have havg_norm : ‖⨍ y in Metric.closedBall x 1, liftTorus u y‖ ≤
        ⨍ y in Metric.closedBall x 1, ‖liftTorus u y‖ := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (inv_nonneg.2 measureReal_nonneg)
    exact havg_norm.trans (le_of_sq_le_sq hnorm_sq (by positivity))
  have hhol_univ := holderOnWith_univ.1 <|
    TauCeti.MeasureTheory.holderOnWith_preciseRepresentative_of_setAverage_norm_sub_le
      (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ) (μ := volume) (f := liftTorus u) (S := Set.univ)
      (B := (1 / Real.sqrt vol0) * ‖u‖) (α := (⟨α, hα0.le⟩ : ℝ≥0))
      (M := Real.toNNReal (K / Real.sqrt vol0)) (ρ := 1) hα0 zero_lt_one
      (fun x _ ↦ hloc.integrableOn_isCompact (isCompact_closedBall x 1))
      (fun x _ r hr hr1 ↦ by
        rw [Real.coe_toNNReal _ (by positivity)]
        exact setAverage_norm_sub_le_of_ball_sq hK hr (hmem x r) (hcamp x r hr hr1))
      (fun x _ ↦ havg_bd x)
  have hrate (x : EuclideanSpace ℝ (Fin 3)) :
      ‖TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus u) x‖ ≤ C * (K + ‖u‖) := by
    have hr := TauCeti.MeasureTheory.norm_setAverage_closedBall_sub_preciseRepresentative_le
      (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ) (μ := volume) (f := liftTorus u) (x := x)
      (M := K / Real.sqrt vol0) (α := α) (ρ := 1) hα0
      (hloc.integrableOn_isCompact (isCompact_closedBall x 1))
      (fun r hr hr1 ↦ setAverage_norm_sub_le_of_ball_sq hK hr (hmem x r) (hcamp x r hr hr1))
      zero_lt_one le_rfl
    rw [finrank_euclideanSpace_fin, Real.one_rpow, mul_one] at hr
    have htri := norm_sub_le (⨍ y in Metric.closedBall x 1, liftTorus u y)
      ((⨍ y in Metric.closedBall x 1, liftTorus u y) -
        TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus u) x)
    rw [sub_sub_cancel] at htri
    calc ‖TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus u) x‖
        ≤ (1 / Real.sqrt vol0) * ‖u‖ + C₁ * (K / Real.sqrt vol0) :=
          htri.trans (add_le_add (havg_bd x) hr)
      _ = (C₁ / Real.sqrt vol0) * K + (1 / Real.sqrt vol0) * ‖u‖ := by dsimp only [C₁]; ring
      _ ≤ M₀ * (K + ‖u‖) := by
          rw [mul_add]; gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ ≤ C * (K + ‖u‖) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hlim (x : EuclideanSpace ℝ (Fin 3)) :
      Tendsto (fun r ↦ ⨍ y in Metric.closedBall x r, liftTorus u y) (𝓝[>] 0)
        (𝓝 (TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus u) x)) :=
    tendsto_setAverage_closedBall_preciseRepresentative_of_setAverage_norm_sub_le
      hα0 zero_lt_one
      fun r hr hr1 ↦ setAverage_norm_sub_le_of_ball_sq hK hr (hmem x r) (hcamp x r hr hr1)
  let G : (Fin 3 → ℝ) → ℝ := fun y ↦
    TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus u)
      ((2 * Real.pi) • WithLp.toLp 2 y)
  have hG_cont : Continuous G := (hhol_univ.continuous hα0).comp ((continuous_const_smul _).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous)
  have hG_per : ∀ m : Fin 3 → ℤ, Function.Periodic G fun i ↦ (m i : ℝ) := fun m y ↦ by
    dsimp only [G]
    rw [show (2 * Real.pi) • WithLp.toLp 2 (y + fun i ↦ (m i : ℝ)) =
        (2 * Real.pi) • WithLp.toLp 2 y + latticeShift m by ext i; simp [latticeShift_apply]]
    exact TauCeti.MeasureTheory.preciseRepresentative_eq_of_tendsto <| by
      simpa only [setAverage_closedBall_liftTorus_add_latticeShift] using
        hlim ((2 * Real.pi) • WithLp.toLp 2 y)
  obtain ⟨g, hg_cont, hg_eq⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hG_cont hG_per
  let ū : C(T3, ℝ) := ⟨g, hg_cont⟩
  have hū_eq (x : EuclideanSpace ℝ (Fin 3)) :
      ū (toTorus x) = TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus u) x := by
    have hxeq : (2 * Real.pi) • WithLp.toLp 2 (fun i ↦ x i / (2 * Real.pi)) = x := by
      ext i; simp [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    simpa only [ū, ContinuousMap.coe_mk, toTorus_def, G, hxeq] using
      hg_eq (fun i ↦ x i / (2 * Real.pi))
  have hae_torus : (u : T3 → ℝ) =ᵐ[torusMeasure] ū := by
    let gm := (Lp.memLp u).aestronglyMeasurable.mk (u : T3 → ℝ)
    have hmk : (u : T3 → ℝ) =ᵐ[torusMeasure] gm := (Lp.memLp u).aestronglyMeasurable.ae_eq_mk
    have hcube : (fun x ↦ gm (toTorus x)) =ᵐ[volume.restrict (periodicCube 0)]
        fun x ↦ ū (toTorus x) := by
      filter_upwards [ae_restrict_of_ae (ae_liftTorus hmk),
        ae_restrict_of_ae (TauCeti.MeasureTheory.ae_eq_preciseRepresentative hloc)] with x h1 h2
      rw [← h1, ← liftTorus_apply (u : T3 → ℝ) x, hū_eq x]; exact h2
    exact hmk.trans <| by
      rw [← map_toTorus_restrict_cube 0]
      exact (ae_map_iff measurable_toTorus.aemeasurable (measurableSet_eq_fun
        (Lp.memLp u).aestronglyMeasurable.stronglyMeasurable_mk.measurable
        ū.continuous.measurable)).2 hcube
  have hC_const : Real.toNNReal (2 * 2 ^ α *
      (2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) / (1 - 2 ^ (-α)) *
        (Real.toNNReal (K / Real.sqrt vol0) : ℝ) +
        1 / Real.sqrt vol0 * ‖u‖ * (1 : ℝ) ^ (-α))) ≤ Real.toNNReal (C * (K + ‖u‖)) := by
    rw [finrank_euclideanSpace_fin, Real.coe_toNNReal _ (by positivity), Real.one_rpow, mul_one]
    refine Real.toNNReal_mono ?_
    calc 2 * 2 ^ α * (C₁ * (K / Real.sqrt vol0) + 1 / Real.sqrt vol0 * ‖u‖)
        = 2 * 2 ^ α * ((C₁ / Real.sqrt vol0) * K + (1 / Real.sqrt vol0) * ‖u‖) := by
          dsimp only [C₁]; ring
      _ ≤ 2 * 2 ^ α * (M₀ * (K + ‖u‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [mul_add]; gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = (2 * 2 ^ α * M₀) * (K + ‖u‖) := by ring
      _ ≤ C * (K + ‖u‖) :=
          mul_le_mul_of_nonneg_right (le_max_left (2 * 2 ^ α * M₀) M₀) (by positivity)
  refine ⟨ū, hae_torus, fun z ↦ ?_, ?_, hū_eq⟩
  · obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    have hxeq : (fun i : Fin 3 ↦ (y i : UnitAddCircle)) =
        toTorus ((2 * Real.pi) • WithLp.toLp 2 y) := by ext i; simp [toTorus_apply, mul_comm]
    change |ū (fun i : Fin 3 ↦ (y i : UnitAddCircle))| ≤ _
    rw [hxeq, hū_eq]; simpa [Real.norm_eq_abs] using hrate ((2 * Real.pi) • WithLp.toLp 2 y)
  · rw [show (fun x ↦ ū (toTorus x)) =
      TauCeti.MeasureTheory.preciseRepresentative volume (liftTorus u) from funext hū_eq]
    exact hhol_univ.mono hC_const

/-- **Campanato implies Hölder on $\mathbb{T}^3$**: every `u : L2Torus` satisfying
`IsCampanatoTorus α K u` agrees `torusMeasure`-a.e. with `ū : C(T3, ℝ)` whose $L^\infty$ norm and
$\alpha$-Hölder seminorm are bounded by `C(α) * (K + ‖u‖)`. -/
theorem campanato_implies_holder {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} {u : L2Torus}, IsCampanatoTorus α K u →
      ∃ ū : C(T3, ℝ),
        (u : T3 → ℝ) =ᵐ[torusMeasure] ū ∧
        (∀ z : T3, |ū z| ≤ C * (K + ‖u‖)) ∧
        HolderWith (Real.toNNReal (C * (K + ‖u‖))) ⟨α, hα0.le⟩
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ ū (toTorus x)) := by
  obtain ⟨C, hC, hloc⟩ := campanato_implies_holder_of_local hα0 hα1
  refine ⟨C, hC, fun {K u} hu ↦ ?_⟩
  obtain ⟨ū, hae, hbd, hhol, -⟩ := hloc hu.2.2.1.le u (fun x r hr _ ↦ hu.2.2.2 x r hr)
  exact ⟨ū, hae, hbd, hhol⟩

/-! ### 2. Scaling of the Poincaré Constant and Gradient Campanato Criterion -/

/-- **Scaling of the Poincaré constant on balls (Euclidean spaces)**: there exists
`C = C(d) > 0` such that for any `B(x, r) ⊆ Ω` and `u ∈ H¹(Ω)`,
`∫_{B(x, r)} (u - u_{x,r})^2 ≤ C r^2 ∫_{B(x, r)} ‖∇u‖^2`. -/
theorem scaling_Poincare_constant_euclidean (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ},
        Metric.ball x r ⊆ (Omega : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ u : TauCeti.W1p volume Omega 2,
          ∫ y in Metric.ball x r,
              (TauCeti.W1p.value u y - ⨍ z in Metric.ball x r, TauCeti.W1p.value u z) ^ 2 ≤
            C * r ^ 2 * ∫ y in Metric.ball x r, ‖TauCeti.W1p.gradient u y‖ ^ 2 := by
  refine ⟨((2 : ℝ) ^ (d + 1)) ^ 2, by positivity, fun hball u ↦ ?_⟩
  have hpw := TauCeti.W1p.setIntegral_value_sub_setAverage_sq_le_of_ball_subset
    (mu := volume) hball u
  rwa [finrank_euclideanSpace_fin, mul_pow] at hpw

/-- **Scaling of the Poincaré constant on balls ($\mathbb{T}^3$)**: there exists `C > 0` such that
for every `x ∈ ℝ³`, `r > 0`, and `u : H1Torus`,
`∫_{B(x, r)} (liftTorus u.val - u_{x,r})^2 ≤ C r^2 ∫_{B(x, r)} ‖liftTorusVec (gradH1 u)‖^2`. -/
theorem scaling_Poincare_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (u : H1Torus),
      ∫ y in Metric.ball x r,
          (liftTorus u.val y - ⨍ z in Metric.ball x r, liftTorus u.val z) ^ 2 ≤
        C * r ^ 2 * ∫ y in Metric.ball x r, ‖liftTorusVec (gradH1 u) y‖ ^ 2 := by
  obtain ⟨C, hC, hP⟩ := scaling_Poincare_constant_euclidean 3
  refine ⟨C, hC, fun x r u ↦ ?_⟩
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x r, Metric.isOpen_ball⟩
  let w := liftW1p (Omega := B) Metric.isBounded_ball u
  have hv := liftW1p_value_ae (Omega := B) Metric.isBounded_ball u
  have havg : (⨍ z in Metric.ball x r, TauCeti.W1p.value w z) =
      ⨍ z in Metric.ball x r, liftTorus u.val z :=
    average_congr hv
  have hPw := hP (Omega := B) subset_rfl w
  have hlhs : ∫ y in Metric.ball x r,
        (TauCeti.W1p.value w y - ⨍ z in Metric.ball x r, TauCeti.W1p.value w z) ^ 2 =
      ∫ y in Metric.ball x r,
        (liftTorus u.val y - ⨍ z in Metric.ball x r, liftTorus u.val z) ^ 2 :=
    integral_congr_ae (hv.mono fun _ hy ↦ by dsimp only at hy ⊢; rw [hy, havg])
  have hrhs : ∫ y in Metric.ball x r, ‖TauCeti.W1p.gradient w y‖ ^ 2 =
      ∫ y in Metric.ball x r, ‖liftTorusVec (gradH1 u) y‖ ^ 2 :=
    integral_congr_ae ((liftW1p_gradient_ae (Omega := B) Metric.isBounded_ball u).mono
      fun _ hy ↦ by dsimp only at hy ⊢; rw [hy])
  rwa [hlhs, hrhs] at hPw

/-- **Sufficient Campanato condition involving local integrals of gradients**: if `u : H1Torus`
satisfies `∫_{B(x, r)} ‖∇u‖^2 ≤ K^2 r^(3 + 2α - 2)` for all `x ∈ ℝ³` and `0 < r ≤ 1`, then `u`
agrees a.e. with `ū : C(T3, ℝ)` with $C^{0,\alpha}$ bound `C(α) * (K + ‖u‖_{L²(𝕋³)})`. -/
theorem suff_Campanato_cond_gradients {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ}, 0 ≤ K → ∀ (u : H1Torus),
      (∀ (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r → r ≤ 1 →
        ∫ y in Metric.ball x r, ‖liftTorusVec (gradH1 u) y‖ ^ 2 ≤
          K ^ 2 * r ^ ((3 : ℝ) + 2 * α - 2)) →
      ∃ ū : C(T3, ℝ),
        (PeriodicSobolev.toL2 u : T3 → ℝ) =ᵐ[torusMeasure] ū ∧
        (∀ z : T3, |ū z| ≤ C * (K + ‖PeriodicSobolev.toL2 u‖)) ∧
        HolderWith (Real.toNNReal (C * (K + ‖PeriodicSobolev.toL2 u‖))) ⟨α, hα0.le⟩
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ ū (toTorus x)) := by
  obtain ⟨C_p, hC_p, hP⟩ := scaling_Poincare_constant
  obtain ⟨C_h, hC_h, hH⟩ := campanato_implies_holder_of_local hα0 hα1
  let C := C_h * max (Real.sqrt C_p) 1
  refine ⟨C, mul_pos hC_h (lt_max_of_lt_right zero_lt_one), fun {K} hK u hgrad ↦ ?_⟩
  have hcamp : ∀ (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r → r ≤ 1 →
      ∫ y in Metric.ball x r, (liftTorus (PeriodicSobolev.toL2 u : T3 → ℝ) y -
          ⨍ z in Metric.ball x r, liftTorus (PeriodicSobolev.toL2 u : T3 → ℝ) z) ^ 2 ≤
        (Real.sqrt C_p * K) ^ 2 * r ^ ((3 : ℝ) + 2 * α) := fun x r hr hr1 ↦ by
    rw [PeriodicSobolev.toL2_apply]
    calc ∫ y in Metric.ball x r,
          (liftTorus u.val y - ⨍ z in Metric.ball x r, liftTorus u.val z) ^ 2
        ≤ C_p * r ^ 2 * ∫ y in Metric.ball x r, ‖liftTorusVec (gradH1 u) y‖ ^ 2 := hP x r u
      _ ≤ C_p * r ^ 2 * (K ^ 2 * r ^ ((3 : ℝ) + 2 * α - 2)) := by gcongr; exact hgrad x r hr hr1
      _ = (Real.sqrt C_p * K) ^ 2 * r ^ ((3 : ℝ) + 2 * α) := by
          rw [mul_pow, Real.sq_sqrt hC_p.le, ← Real.rpow_two,
            show (3 : ℝ) + 2 * α = 2 + ((3 : ℝ) + 2 * α - 2) by ring, Real.rpow_add hr]
          ring_nf
  obtain ⟨ū, hae, hbd, hhol, -⟩ :=
    hH (K := Real.sqrt C_p * K) (by positivity) (PeriodicSobolev.toL2 u) hcamp
  have hKbd : C_h * (Real.sqrt C_p * K + ‖PeriodicSobolev.toL2 u‖) ≤
      C * (K + ‖PeriodicSobolev.toL2 u‖) := by
    have hsum : Real.sqrt C_p * K + ‖PeriodicSobolev.toL2 u‖ ≤
        max (Real.sqrt C_p) 1 * (K + ‖PeriodicSobolev.toL2 u‖) := by
      rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hK)
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left hsum hC_h.le).trans_eq (by dsimp only [C]; ring)
  exact ⟨ū, hae, fun z ↦ (hbd z).trans hKbd, hhol.mono (Real.toNNReal_mono hKbd)⟩

/-! ### 3. Scaled Cutoff Test Functions and Uniform Ellipticity -/

/-- **Careful scaling of a test function**: there exists a universal constant `C > 0` such that
for any `x₀` and `0 ≤ r < R`, there is `φ ∈ C_c^∞(B_R)` with `0 ≤ φ ≤ 1`, `φ = 1` on `B_r`, and
`‖∇φ‖_∞ ≤ C / (R - r)`. -/
theorem careful_scale_test_func {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∀ x ∈ Metric.ball x₀ r, φ x = 1) ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ Metric.ball x₀ R ∧ ∀ x, ‖∇ φ x‖ ≤ C / (R - r) := by
  obtain ⟨c, hc0, hc⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := E)
  refine ⟨2 * (c + 1), by positivity, fun x₀ {r R} hr hrR ↦ ?_⟩
  obtain ⟨φ, hφ, hrange, heq, hts, hgrad, -⟩ := hc x₀ hr (by linarith : r < (r + R) / 2)
  refine ⟨φ, hφ, fun x ↦ hrange (Set.mem_range_self x),
    fun x hx ↦ heq (Metric.ball_subset_closedBall hx),
    (isCompact_closedBall x₀ ((r + R) / 2)).of_isClosed_subset (isClosed_tsupport φ) hts,
    hts.trans (Metric.closedBall_subset_ball (by linarith)), fun x ↦ ?_⟩
  refine (hgrad x).trans ?_
  rw [show (r + R) / 2 - r = (R - r) / 2 by ring, div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- A pointwise symmetric matrix-valued coefficient field `A : X → Matrix (Fin d) (Fin d) ℝ` is
uniformly elliptic on `U ⊆ X` with constants `θ, Λ > 0` if `A(x)` is symmetric and satisfies
`θ ‖ξ‖² ≤ ξᵀ A(x) ξ` for every `x ∈ U`, and `‖A(x)‖_{op} ≤ Λ` everywhere on `X`. -/
def IsUniformlyElliptic {X : Type*} {d : ℕ} (U : Set X)
    (A : X → Matrix (Fin d) (Fin d) ℝ) (θ Λ : ℝ) : Prop :=
  0 < θ ∧ 0 < Λ ∧
    (∀ x ∈ U, (A x).IsSymm ∧
      ∀ ξ : EuclideanSpace ℝ (Fin d), θ * ‖ξ‖ ^ 2 ≤ dotProduct ξ ((A x) *ᵥ ξ)) ∧
    ∀ x : X, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)‖ ≤ Λ

/-- Definitional unfolding of `IsUniformlyElliptic`. -/
theorem isUniformlyElliptic_def {X : Type*} {d : ℕ} (U : Set X)
    (A : X → Matrix (Fin d) (Fin d) ℝ) (θ Λ : ℝ) :
    IsUniformlyElliptic U A θ Λ ↔
      0 < θ ∧ 0 < Λ ∧
        (∀ x ∈ U, (A x).IsSymm ∧
          ∀ ξ : EuclideanSpace ℝ (Fin d), θ * ‖ξ‖ ^ 2 ≤ dotProduct ξ ((A x) *ᵥ ξ)) ∧
        ∀ x : X, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)‖ ≤ Λ := Iff.rfl

/-- Unfolding lemma for `IsUniformlyElliptic`. -/
@[simp]
theorem isUniformlyElliptic_iff {X : Type*} {d : ℕ} (U : Set X)
    (A : X → Matrix (Fin d) (Fin d) ℝ) (θ Λ : ℝ) :
    IsUniformlyElliptic U A θ Λ ↔
      0 < θ ∧ 0 < Λ ∧
        (∀ x ∈ U, (A x).IsSymm ∧
          ∀ ξ : EuclideanSpace ℝ (Fin d), θ * ‖ξ‖ ^ 2 ≤ dotProduct ξ ((A x) *ᵥ ξ)) ∧
        ∀ x : X, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)‖ ≤ Λ := Iff.rfl

private lemma inner_toEuclideanCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (η ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪η, Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ⟫_ℝ = dotProduct η (A *ᵥ ξ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.toEuclideanCLM_apply_apply]; rfl

namespace IsUniformlyElliptic

variable {X : Type*} {d : ℕ} {U : Set X} {A : X → Matrix (Fin d) (Fin d) ℝ} {θ Λ : ℝ}

/-- The lower ellipticity constant `θ` is positive. -/
theorem pos_theta (h : IsUniformlyElliptic U A θ Λ) : 0 < θ := h.1

/-- The upper ellipticity constant `Λ` is positive. -/
theorem pos_Lambda (h : IsUniformlyElliptic U A θ Λ) : 0 < Λ := h.2.1

/-- The coefficient matrix `A x` is symmetric for `x ∈ U`. -/
theorem isSymm (h : IsUniformlyElliptic U A θ Λ) {x : X} (hx : x ∈ U) : (A x).IsSymm :=
  (h.2.2.1 x hx).1

/-- Quadratic lower bound `θ ‖ξ‖² ≤ ξᵀ A(x) ξ` for `x ∈ U`. -/
theorem lower_bound (h : IsUniformlyElliptic U A θ Λ) {x : X} (hx : x ∈ U)
    (ξ : EuclideanSpace ℝ (Fin d)) : θ * ‖ξ‖ ^ 2 ≤ dotProduct ξ ((A x) *ᵥ ξ) :=
  (h.2.2.1 x hx).2 ξ

/-- Operator norm bound `‖Matrix.toEuclideanCLM (A x)‖ ≤ Λ`. -/
theorem opNorm_le (h : IsUniformlyElliptic U A θ Λ) (x : X) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)‖ ≤ Λ := h.2.2.2 x

/-- Bilinear upper bound `|ηᵀ A(x) ξ| ≤ Λ ‖η‖ ‖ξ‖` everywhere on `X`. -/
theorem upper_bound (h : IsUniformlyElliptic U A θ Λ) (x : X)
    (η ξ : EuclideanSpace ℝ (Fin d)) : |dotProduct η ((A x) *ᵥ ξ)| ≤ Λ * ‖η‖ * ‖ξ‖ := by
  rw [← inner_toEuclideanCLM]
  calc |⟪η, Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) ξ⟫_ℝ|
      ≤ ‖η‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) ξ‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖η‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)‖ * ‖ξ‖) := by
        gcongr; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)).le_opNorm ξ
    _ ≤ ‖η‖ * (Λ * ‖ξ‖) := by gcongr; exact h.opNorm_le x
    _ = Λ * ‖η‖ * ‖ξ‖ := by ring

/-- When `U` is nonempty and `d ≥ 1`, `θ ≤ Λ`. -/
theorem le_constants [NeZero d] (hU : U.Nonempty) (h : IsUniformlyElliptic U A θ Λ) :
    θ ≤ Λ := by
  obtain ⟨x, hx⟩ := hU
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hlo := h.lower_bound hx e
  have hhi := (le_abs_self _).trans (h.upper_bound x e e)
  rw [he] at hlo hhi; norm_num at hlo hhi; exact hlo.trans hhi

/-- Conversion from `IsUniformlyElliptic` to `TauCeti.PDE.UniformlyEllipticOn` with upper
constant `max θ Λ`. -/
theorem toUniformlyEllipticOn_max (h : IsUniformlyElliptic U A θ Λ) :
    TauCeti.PDE.UniformlyEllipticOn U A θ (max θ Λ) :=
  TauCeti.PDE.UniformlyEllipticOn.of_bounds h.pos_theta (le_max_left _ _)
    (fun {_} hx ξ ↦ by simpa [Matrix.toQuadraticForm'_apply] using h.lower_bound hx ξ)
    (fun {_} _ η ξ ↦ (h.upper_bound _ η ξ).trans (by gcongr; exact le_max_right _ _))

/-- Conversion from `IsUniformlyElliptic` to `TauCeti.PDE.UniformlyEllipticOn` when `U` is
nonempty and `d ≥ 1`. -/
theorem toUniformlyEllipticOn [NeZero d] (hU : U.Nonempty) (h : IsUniformlyElliptic U A θ Λ) :
    TauCeti.PDE.UniformlyEllipticOn U A θ Λ :=
  TauCeti.PDE.UniformlyEllipticOn.of_bounds h.pos_theta (h.le_constants hU)
    (fun {_} hx ξ ↦ by simpa [Matrix.toQuadraticForm'_apply] using h.lower_bound hx ξ)
    (fun {_} _ η ξ ↦ h.upper_bound _ η ξ)

/-- Restricting the ellipticity domain preserves `IsUniformlyElliptic`. -/
theorem mono_set {V : Set X} (h : IsUniformlyElliptic U A θ Λ) (hVU : V ⊆ U) :
    IsUniformlyElliptic V A θ Λ :=
  ⟨h.pos_theta, h.pos_Lambda, fun x hx ↦ h.2.2.1 x (hVU hx), h.2.2.2⟩

/-- Pulling back a uniformly elliptic coefficient field on $\mathbb{T}^3$ along `toTorus`
preserves uniform ellipticity with the same constants. -/
theorem comp_toTorus {U : Set T3} {A : T3 → Matrix (Fin 3) (Fin 3) ℝ} {θ Λ : ℝ}
    (h : IsUniformlyElliptic U A θ Λ) :
    IsUniformlyElliptic (toTorus ⁻¹' U) (fun x ↦ A (toTorus x)) θ Λ :=
  ⟨h.pos_theta, h.pos_Lambda, fun x hx ↦ h.2.2.1 (toTorus x) hx, fun x ↦ h.opNorm_le (toTorus x)⟩

end IsUniformlyElliptic

/-- Characterization of `IsUniformlyElliptic` from `TauCeti.PDE.UniformlyEllipticOn` when the
coefficient matrix is pointwise symmetric on `U` and bounded by `Λ` everywhere. -/
theorem isUniformlyElliptic_of_uniformlyEllipticOn {X : Type*} {d : ℕ} {U : Set X}
    {A : X → Matrix (Fin d) (Fin d) ℝ} {θ Λ : ℝ}
    (h : TauCeti.PDE.UniformlyEllipticOn U A θ Λ) (hsymm : ∀ x ∈ U, (A x).IsSymm)
    (hbdd : ∀ x : X, ∀ η ξ : EuclideanSpace ℝ (Fin d),
      |dotProduct η ((A x) *ᵥ ξ)| ≤ Λ * ‖η‖ * ‖ξ‖) :
    IsUniformlyElliptic U A θ Λ := by
  refine ⟨h.pos, h.pos.trans_le h.le, fun x hx ↦ ⟨hsymm x hx, fun ξ ↦ ?_⟩, fun x ↦ ?_⟩
  · simpa [Matrix.toQuadraticForm'_apply] using h.lower_bound hx ξ
  · refine ContinuousLinearMap.opNorm_le_bound _ h.upper_nonneg fun ξ ↦ ?_
    let y := Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) ξ
    have hy : ‖y‖ * ‖y‖ ≤ Λ * ‖y‖ * ‖ξ‖ := by
      rw [← sq, ← real_inner_self_eq_norm_sq, inner_toEuclideanCLM]
      exact (le_abs_self _).trans (hbdd x y ξ)
    rcases (norm_nonneg y).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg h.upper_nonneg (norm_nonneg _)
    · exact le_of_mul_le_mul_left (hy.trans_eq (by ring)) hpos

/-! ### 4. Caccioppoli Inequalities -/

private lemma matrixBilinearForm_eq_inner_toEuclideanCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (η ξ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.matrixBilinearForm A η ξ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ, η⟫_ℝ := by
  rw [TauCeti.PDE.matrixBilinearForm_apply, real_inner_comm, inner_toEuclideanCLM]

private lemma aestronglyMeasurable_comp_toTorus {E : Type*} [TopologicalSpace E]
    {f : T3 → E} (hf : AEStronglyMeasurable f torusMeasure) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    AEStronglyMeasurable (fun x ↦ f (toTorus x)) (volume.restrict S) :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_toTorus.mono_left
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))

private lemma memLp_gradH1_torus' (u : H1Torus) : MemLp (gradH1 u) 2 torusMeasure :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_gradH1 u)).2
    (by simpa only [real_inner_self_eq_norm_sq, sq] using integrable_inner_gradH1 u u)

private lemma memLp_matrixCLM_gradH1 {A : T3 → Matrix (Fin 3) (Fin 3) ℝ} {θ Λ : ℝ}
    (hA : IsUniformlyElliptic Set.univ A θ Λ) (hA_meas : AEStronglyMeasurable A torusMeasure)
    (u : H1Torus) :
    MemLp (fun z : T3 ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A z) (gradH1 u z)) 2 torusMeasure := by
  have hgm : AEStronglyMeasurable (fun z : T3 ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A z) (gradH1 u z))
      torusMeasure :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((Matrix.continuous_toEuclideanCLM.comp_aestronglyMeasurable hA_meas).prodMk
        (aestronglyMeasurable_gradH1 u))
  refine (memLp_two_iff_integrable_sq_norm hgm).2
    (((memLp_gradH1_torus' u).norm.integrable_sq.const_mul (Λ ^ 2)).mono' (hgm.norm.pow 2)
      (Eventually.of_forall fun z ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) (A z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hA.opNorm_le z) (norm_nonneg _))) 2

private lemma liftW1p_energyFormH1_locally_vanishing
    {A : T3 → Matrix (Fin 3) (Fin 3) ℝ} {θ Λ : ℝ}
    (hA : IsUniformlyElliptic Set.univ A θ Λ) (hA_meas : AEStronglyMeasurable A torusMeasure)
    {u : H1Torus}
    (hu : ∀ ψ : ZeroMeanH1Dot,
      ∫ z : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A z) (gradH1 u z), gradH1 ψ.toH1 z⟫_ℝ
        ∂torusMeasure = 0)
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : 𝓓(Omega, ℝ))
    (hψ : tsupport (ψ : EuclideanSpace ℝ (Fin 3) → ℝ) ⊆ (Omega : Set _) ∩ Metric.ball x 1) :
    TauCeti.PDE.energyFormH1 (fun y ↦ A (toTorus y)) 0 0 (liftW1p hOmega u)
      (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 ψ) = 0 := by
  let U : Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨(Omega : Set _) ∩ Metric.ball x 1, Omega.isOpen.inter Metric.isOpen_ball⟩
  have hUO : U ≤ Omega := Set.inter_subset_left
  have hU_bd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 3))) :=
    Metric.isBounded_ball.subset Set.inter_subset_right
  let ψ_U : 𝓓(U, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩
  let v_U : TauCeti.W1p0 volume U 2 := ⟨TauCeti.W1p.ofTestFunctionₗ volume U 2 ψ_U,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ_U⟩
  have hmono : (TestFunction.monoCLM ℝ ψ_U : 𝓓(Omega, ℝ)) = ψ :=
    TestFunction.ext fun y ↦ by rw [TestFunction.monoCLM_apply]; simp [hUO]; rfl
  have hext : ((TauCeti.W1p0.extendByZeroL hUO v_U : TauCeti.W1p0 volume Omega 2) :
      TauCeti.W1p volume Omega 2) = TauCeti.W1p.ofTestFunctionₗ volume Omega 2 ψ := by
    apply Subtype.ext
    rw [TauCeti.W1p0.coe_extendByZeroL, ← hmono]
    exact TauCeti.Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ hUO ψ_U
  rw [← hext, ← TauCeti.PDE.energyFormH1_restrictL, liftW1p_restrictL hUO hOmega hU_bd u,
    TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  have hint_eq : ∫ y in U, TauCeti.PDE.matrixBilinearForm (A (toTorus y))
        (TauCeti.W1p.gradient (v_U : TauCeti.W1p volume U 2) y)
        (TauCeti.W1p.gradient (liftW1p hU_bd u) y) =
      ∫ y in U, ⟪liftTorusVec (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A z) (gradH1 u z)) y,
        TauCeti.W1p.gradient (v_U : TauCeti.W1p volume U 2) y⟫_ℝ := by
    refine integral_congr_ae ((liftW1p_gradient_ae hU_bd u).mono fun y hy ↦ ?_)
    dsimp only at hy ⊢
    rw [matrixBilinearForm_eq_inner_toEuclideanCLM, hy, liftTorusVec_apply, liftTorusVec_apply]
  have h1pi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  rw [hint_eq, liftW1p_test_zeroMean_eq Set.inter_subset_right h1pi
    (memLp_matrixCLM_gradH1 hA hA_meas u) v_U]
  exact hu (periodizeW1p0ZeroMean Set.inter_subset_right h1pi v_U)

/-- Transport of global $\mathbb{T}^3$-weak solutions of $-\nabla\cdot(A\nabla u) = 0$ to
`TauCeti.W1p` weak solutions of `energyFormH1 (A ∘ toTorus) 0 0 (liftW1p hOmega u) v = 0` on any
bounded open set `Omega ⊆ ℝ³`. -/
theorem liftW1p_energyFormH1_eq_zero {A : T3 → Matrix (Fin 3) (Fin 3) ℝ} {θ Λ : ℝ}
    (hA : IsUniformlyElliptic Set.univ A θ Λ) (hA_meas : AEStronglyMeasurable A torusMeasure)
    {u : H1Torus}
    (hu : ∀ ψ : ZeroMeanH1Dot,
      ∫ z : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A z) (gradH1 u z), gradH1 ψ.toH1 z⟫_ℝ
        ∂torusMeasure = 0)
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∀ v : TauCeti.W1p0 volume Omega 2,
      TauCeti.PDE.energyFormH1 (fun x ↦ A (toTorus x)) 0 0 (liftW1p hOmega u)
        (v : TauCeti.W1p volume Omega 2) = 0 := by
  have hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A (toTorus x))
      ((0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x)
      ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x)) ⊤ (volume.restrict Omega) :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
      hA.pos_Lambda.le (aestronglyMeasurable_comp_toTorus hA_meas Omega)
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun x _ η ξ ↦ hA.upper_bound (toTorus x) η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let L : TauCeti.W1p volume Omega 2 →L[ℝ] ℝ :=
    TauCeti.PDE.energyFormH1L hcoeff (liftW1p hOmega u)
  have htest : ∀ φ : 𝓓(Omega, ℝ), L (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) = 0 := by
    let T : 𝓓(Omega, ℝ) →+ ℝ :=
      { toFun := fun ψ ↦ TauCeti.PDE.energyFormH1 (fun x ↦ A (toTorus x)) 0 0
          (liftW1p hOmega u) (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 ψ)
        map_zero' := by simp [map_zero, TauCeti.PDE.energyFormH1_zero_right]
        map_add' := fun ψ₁ ψ₂ ↦ by
          rw [map_add]; exact TauCeti.PDE.energyFormH1_add_right hcoeff _ _ _ }
    have hT0 : T = 0 :=
      AddMonoidHom.eq_zero_of_locally_vanishing T fun x hx ↦
        ⟨(Omega : Set _) ∩ Metric.ball x 1, Omega.isOpen.inter Metric.isOpen_ball,
          ⟨hx, Metric.mem_ball_self zero_lt_one⟩, fun ψ hψ ↦
            liftW1p_energyFormH1_locally_vanishing hA hA_meas hu hOmega x ψ hψ⟩
    intro φ
    rw [TauCeti.PDE.energyFormH1L_apply]
    exact DFunLike.congr_fun hT0 φ
  have hsub : (TauCeti.w1p0Submodule volume Omega 2 : Set (TauCeti.W1p volume Omega 2)) ⊆
      {w | L w = 0} :=
    TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous continuous_const) htest
  intro v
  simpa only [L, TauCeti.PDE.energyFormH1L_apply, Set.mem_ofPred_eq] using hsub v.2

/-- **Energy inequality, a.k.a. prelude to the Caccioppoli inequality (Euclidean domains)**:
if `u ∈ H¹(Ω)` satisfies `-\nabla \cdot (A \nabla u) = 0` weakly on `Ω`, then for every
`φ ∈ C_c^\infty(Ω)`, `∫_Ω φ² ‖∇u‖² ≤ (4 Λ² / θ²) ∫_Ω u² ‖∇φ‖²`. -/
theorem prelude_Caccioppoli_euclidean {d : ℕ} [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {θ Λ : ℝ} (hA : IsUniformlyElliptic (Omega : Set _) A θ Λ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict Omega))
    {u : TauCeti.W1p volume Omega 2}
    (hu : ∀ v : TauCeti.W1p0 volume Omega 2,
      TauCeti.PDE.energyFormH1 A 0 0 u (v : TauCeti.W1p volume Omega 2) = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcpt : HasCompactSupport φ) (hts : tsupport φ ⊆ (Omega : Set _)) :
    ∫ x in Omega, φ x ^ 2 * ‖TauCeti.W1p.gradient u x‖ ^ 2 ≤
      4 * Λ ^ 2 / θ ^ 2 * ∫ x in Omega, TauCeti.W1p.value u x ^ 2 * ‖∇ φ x‖ ^ 2 := by
  rcases eq_empty_or_nonempty (Omega : Set (EuclideanSpace ℝ (Fin d))) with hOm_empty | hOm_ne
  · simp [hOm_empty]
  obtain ⟨v, -, -, hcac⟩ :=
    (hA.toUniformlyEllipticOn hOm_ne).exists_setIntegral_sq_mul_norm_gradient_sq_le_energyFormH1
      hA_meas u hφ hcpt hts
  rw [hu v, mul_zero, add_zero] at hcac
  refine hcac.trans_eq ?_
  rw [show (2 * Λ / θ) ^ 2 = 4 * Λ ^ 2 / θ ^ 2 by ring]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- **Caccioppoli inequality (Euclidean domains)**: there exists `C = C(d) > 0` such that for
every weak solution `u ∈ H¹(Ω)` of `-∇ · (A ∇u) = 0`, every `B(x₀, r) ⊆ B(x₀, R) ⊆ Ω` with
`r < R`, and `a ∈ ℝ`, `∫_{B(x₀, r)} ‖∇u‖² ≤ C Λ² / (θ² (R - r)²) ∫_{B(x₀, R)} (u - a)²`. -/
theorem cor_Caccioppoli_euclidean (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin d))}
      {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {θ Λ : ℝ},
      IsUniformlyElliptic (Omega : Set _) A θ Λ →
      AEStronglyMeasurable A (volume.restrict Omega) →
      ∀ {u : TauCeti.W1p volume Omega 2},
      (∀ v : TauCeti.W1p0 volume Omega 2,
        TauCeti.PDE.energyFormH1 A 0 0 u (v : TauCeti.W1p volume Omega 2) = 0) →
      ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {r R : ℝ},
      r < R → Metric.ball x₀ R ⊆ (Omega : Set _) → ∀ a : ℝ,
      ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient u x‖ ^ 2 ≤
        C * Λ ^ 2 / (θ ^ 2 * (R - r) ^ 2) *
          ∫ x in Metric.ball x₀ R, (TauCeti.W1p.value u x - a) ^ 2 := by
  obtain ⟨C₀, _, hloc⟩ :=
    TauCeti.PDE.exists_setIntegral_ball_norm_gradient_sq_le_of_cutoff (ι := Fin d)
  refine ⟨4 * C₀ ^ 2, by positivity,
    fun {Omega A θ Λ} hA hA_meas {u} hu {x₀ r R} hrR hball a ↦ ?_⟩
  rcases le_or_gt R 0 with hR | _
  · simp [Metric.ball_eq_empty.2 (hrR.le.trans hR), Metric.ball_eq_empty.2 hR]
  let B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  have hB : B ≤ Omega := hball
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let uB : TauCeti.W1p volume B 2 := TauCeti.W1p.restrictL hB u
  let w : TauCeti.W1p volume B 2 := uB + TauCeti.W1p.const (-a)
  have hw : ∀ v : TauCeti.W1p0 volume B 2,
      TauCeti.PDE.energyFormH1 A 0 0 w (v : TauCeti.W1p volume B 2) = 0 := fun v ↦ by
    rw [TauCeti.PDE.energyFormH1_add_const_left, TauCeti.PDE.energyFormH1_restrictL]
    exact hu (TauCeti.W1p0.extendByZeroL hB v)
  have hA_B : AEStronglyMeasurable A (volume.restrict B) :=
    hA_meas.mono_measure (Measure.restrict_mono hball le_rfl)
  have hcacc := hloc w (A := 4 * Λ ^ 2 / θ ^ 2) (B := 0) (x₀ := x₀) (r := r) (R := R)
    (by positivity) le_rfl hrR subset_rfl fun ψ hψ hcpt hts ↦ by
      rw [zero_mul, add_zero]
      refine (prelude_Caccioppoli_euclidean (hA.mono_set hball) hA_B hw hψ hcpt hts).trans_eq ?_
      congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have e1 : ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient w x‖ ^ 2 =
      ∫ x in Metric.ball x₀ r, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
    refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_ball hrR.le) ?_)
    rw [TauCeti.W1p.gradient_add_const]
    exact (TauCeti.W1p.gradient_restrictL_ae hB u).mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]
  have e2 : ∫ x in Metric.ball x₀ R, TauCeti.W1p.value w x ^ 2 =
      ∫ x in Metric.ball x₀ R, (TauCeti.W1p.value u x - a) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_add_const_ae uB (-a),
      TauCeti.W1p.value_restrictL_ae hB u] with x h1 h2
    rw [h1, h2, sub_eq_add_neg]
  rw [e1, e2, add_zero] at hcacc; exact hcacc.trans_eq (by field_simp)

/-- **Energy inequality, a.k.a. prelude to the Caccioppoli inequality ($\mathbb{T}^3$)**:
periodic version for `u : H1Torus` solving `-∇ · (A ∇u) = 0` weakly on $\mathbb{T}^3$. -/
theorem prelude_Caccioppoli {A : T3 → Matrix (Fin 3) (Fin 3) ℝ} {θ Λ : ℝ}
    (hA : IsUniformlyElliptic Set.univ A θ Λ) (hA_meas : AEStronglyMeasurable A torusMeasure)
    {u : H1Torus}
    (hu : ∀ ψ : ZeroMeanH1Dot,
      ∫ z : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A z) (gradH1 u z), gradH1 ψ.toH1 z⟫_ℝ
        ∂torusMeasure = 0)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {R : ℝ} {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcpt : HasCompactSupport φ)
    (hts : tsupport φ ⊆ Metric.ball x₀ R) :
    ∫ x in Metric.ball x₀ R, φ x ^ 2 * ‖liftTorusVec (gradH1 u) x‖ ^ 2 ≤
      4 * Λ ^ 2 / θ ^ 2 *
        ∫ x in Metric.ball x₀ R, liftTorus u.val x ^ 2 * ‖∇ φ x‖ ^ 2 := by
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  have hp := prelude_Caccioppoli_euclidean (hA.comp_toTorus.mono_set (Set.subset_univ _))
    (aestronglyMeasurable_comp_toTorus hA_meas B)
    (liftW1p_energyFormH1_eq_zero hA hA_meas hu Metric.isBounded_ball) hφ hcpt hts
  have hlhs : ∫ x in Metric.ball x₀ R,
        φ x ^ 2 * ‖TauCeti.W1p.gradient (liftW1p (Omega := B) Metric.isBounded_ball u) x‖ ^ 2 =
      ∫ x in Metric.ball x₀ R, φ x ^ 2 * ‖liftTorusVec (gradH1 u) x‖ ^ 2 :=
    integral_congr_ae ((liftW1p_gradient_ae (Omega := B) Metric.isBounded_ball u).mono
      fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hrhs : ∫ x in Metric.ball x₀ R,
        TauCeti.W1p.value (liftW1p (Omega := B) Metric.isBounded_ball u) x ^ 2 * ‖∇ φ x‖ ^ 2 =
      ∫ x in Metric.ball x₀ R, liftTorus u.val x ^ 2 * ‖∇ φ x‖ ^ 2 :=
    integral_congr_ae ((liftW1p_value_ae (Omega := B) Metric.isBounded_ball u).mono
      fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  change ∫ x in Metric.ball x₀ R,
      φ x ^ 2 * ‖TauCeti.W1p.gradient (liftW1p (Omega := B) Metric.isBounded_ball u) x‖ ^ 2 ≤
      4 * Λ ^ 2 / θ ^ 2 * ∫ x in Metric.ball x₀ R,
        TauCeti.W1p.value (liftW1p (Omega := B) Metric.isBounded_ball u) x ^ 2 * ‖∇ φ x‖ ^ 2
    at hp
  rwa [hlhs, hrhs] at hp

/-- **Caccioppoli inequality ($\mathbb{T}^3$)**: periodic version for `u : H1Torus` solving
`-∇ · (A ∇u) = 0` weakly on $\mathbb{T}^3$, on concentric balls `B(x₀, r) ⊆ B(x₀, R)`. -/
theorem cor_Caccioppoli :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : T3 → Matrix (Fin 3) (Fin 3) ℝ} {θ Λ : ℝ},
      IsUniformlyElliptic Set.univ A θ Λ →
      AEStronglyMeasurable A torusMeasure →
      ∀ {u : H1Torus},
      (∀ ψ : ZeroMeanH1Dot,
        ∫ z : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A z) (gradH1 u z), gradH1 ψ.toH1 z⟫_ℝ
          ∂torusMeasure = 0) →
      ∀ {x₀ : EuclideanSpace ℝ (Fin 3)} {r R : ℝ}, r < R → ∀ a : ℝ,
      ∫ x in Metric.ball x₀ r, ‖liftTorusVec (gradH1 u) x‖ ^ 2 ≤
        C * Λ ^ 2 / (θ ^ 2 * (R - r) ^ 2) *
          ∫ x in Metric.ball x₀ R, (liftTorus u.val x - a) ^ 2 := by
  obtain ⟨C, hC, hcor⟩ := cor_Caccioppoli_euclidean 3
  refine ⟨C, hC, fun {A θ Λ} hA hA_meas {u} hu {x₀ r R} hrR a ↦ ?_⟩
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  have hc := hcor (hA.comp_toTorus.mono_set (Set.subset_univ _))
    (aestronglyMeasurable_comp_toTorus hA_meas B)
    (liftW1p_energyFormH1_eq_zero hA hA_meas hu Metric.isBounded_ball) hrR
    (subset_rfl : Metric.ball x₀ R ⊆ B) a
  have hlhs : ∫ x in Metric.ball x₀ r,
        ‖TauCeti.W1p.gradient (liftW1p (Omega := B) Metric.isBounded_ball u) x‖ ^ 2 =
      ∫ x in Metric.ball x₀ r, ‖liftTorusVec (gradH1 u) x‖ ^ 2 :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_ball hrR.le : Metric.ball x₀ r ⊆ (B : Set _))
      ((liftW1p_gradient_ae (Omega := B) Metric.isBounded_ball u).mono fun _ hx ↦ by
        dsimp only at hx ⊢; rw [hx]))
  have hrhs : ∫ x in Metric.ball x₀ R,
        (TauCeti.W1p.value (liftW1p (Omega := B) Metric.isBounded_ball u) x - a) ^ 2 =
      ∫ x in Metric.ball x₀ R, (liftTorus u.val x - a) ^ 2 :=
    integral_congr_ae ((liftW1p_value_ae (Omega := B) Metric.isBounded_ball u).mono
      fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  rwa [hlhs, hrhs] at hc

end Papers.arxiv_2301_07611
