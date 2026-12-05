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

public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2301_07611.Defs
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Torus-to-Euclidean Bridge and Test-Function Periodization

Canonical bridge between periodic functions on `T3` (`torusMeasure`) and Euclidean Sobolev
spaces `TauCeti.W1p` / `TauCeti.W1p0` on bounded open sets and balls in ℝ³:
`toTorus`, `liftTorus`, `liftW1p`, `periodizeFun`, `periodizeTestFunc`, `periodizeW1p0`, and
`liftW1p_test_value_eq` / `liftW1p_test_eq`.
-/

public section
noncomputable section
open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
namespace Papers.arxiv_2301_07611

private lemma twoPi_pos' : 0 < 2 * Real.pi := Real.two_pi_pos

/-! ### 1. Coordinate Projection, Periodic Cubes, and Measure Preservation -/

/-- Canonical $2\pi$-periodic projection from $\mathbb{R}^3$ to the $3$-torus `T3`. -/
def toTorus (x : EuclideanSpace ℝ (Fin 3)) : T3 :=
  fun i ↦ ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)
/-- Definitional unfolding of `toTorus`. -/
theorem toTorus_def : toTorus = fun x : EuclideanSpace ℝ (Fin 3) ↦
    fun i : Fin 3 ↦ ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle) := by rfl
/-- Component evaluation of `toTorus`. -/
@[simp] theorem toTorus_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    toTorus x i = ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle) := by rfl
/-- Continuity of `toTorus`. -/
theorem continuous_toTorus : Continuous toTorus := continuous_pi fun i ↦
  QuotientAddGroup.continuous_mk.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.div_const _)
/-- Measurability of `toTorus`. -/
theorem measurable_toTorus : Measurable toTorus := continuous_toTorus.measurable
/-- `toTorus` is additive. -/
theorem toTorus_add (x y : EuclideanSpace ℝ (Fin 3)) : toTorus (x + y) = toTorus x + toTorus y :=
  funext fun _ ↦ by simp [add_div, QuotientAddGroup.mk_add]
/-- `toTorus` preserves subtraction. -/
theorem toTorus_sub (x y : EuclideanSpace ℝ (Fin 3)) : toTorus (x - y) = toTorus x - toTorus y :=
  funext fun _ ↦ by simp [sub_div, QuotientAddGroup.mk_sub]
/-- `toTorus` preserves negation. -/
theorem toTorus_neg (x : EuclideanSpace ℝ (Fin 3)) : toTorus (-x) = -toTorus x :=
  funext fun _ ↦ by simp [neg_div, QuotientAddGroup.mk_neg]
/-- Lattice shift vector $(2\pi k_0, 2\pi k_1, 2\pi k_2)$ in $\mathbb{R}^3$. -/
def latticeShift (k : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  (2 * Real.pi) • WithLp.toLp 2 fun i ↦ (k i : ℝ)
/-- Definitional unfolding of `latticeShift`. -/
theorem latticeShift_def (k : Fin 3 → ℤ) :
    latticeShift k = (2 * Real.pi) • WithLp.toLp 2 fun i ↦ (k i : ℝ) := by rfl
/-- Component evaluation of `latticeShift`. -/
@[simp] theorem latticeShift_apply (k : Fin 3 → ℤ) (i : Fin 3) :
    latticeShift k i = 2 * Real.pi * (k i : ℝ) := by simp [latticeShift]
/-- `toTorus` is invariant under $2\pi \mathbb{Z}^3$ lattice translations. -/
theorem toTorus_add_latticeShift (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℤ) :
    toTorus (x + latticeShift k) = toTorus x := by
  rw [toTorus_add, show toTorus (latticeShift k) = 0 from funext fun i ↦ by
    simp [toTorus_apply, mul_div_cancel_left₀ _ twoPi_pos'.ne'], add_zero]
/-- Two points project to the same torus point iff they differ by a $2\pi\mathbb{Z}^3$ shift. -/
theorem toTorus_eq_toTorus_iff {x y : EuclideanSpace ℝ (Fin 3)} :
    toTorus x = toTorus y ↔ ∃ k : Fin 3 → ℤ, y = x + latticeShift k := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ (toTorus_add_latticeShift x k).symm⟩
  obtain ⟨k, hk⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1 h; refine ⟨k, ?_⟩; ext i
  have hi := congrArg (fun t ↦ 2 * Real.pi * t) (congrFun hk i); simp only [Pi.add_apply] at hi
  rw [mul_div_cancel₀ _ twoPi_pos'.ne', mul_add, mul_div_cancel₀ _ twoPi_pos'.ne'] at hi
  rw [PiLp.add_apply, latticeShift_apply, hi]
/-- `toTorus` maps `h • e_i` to the corresponding coordinate shift on `T3`. -/
theorem toTorus_smul_single (i : Fin 3) (h : ℝ) :
    toTorus (h • EuclideanSpace.single i (1 : ℝ)) =
      fun j ↦ if j = i then ((h / (2 * Real.pi) : ℝ) : UnitAddCircle) else 0 := by
  ext j; by_cases hj : j = i <;> simp [hj, EuclideanSpace.single]
/-- `toTorus` is injective on every Euclidean ball of radius `r ≤ Real.pi`. -/
theorem toTorus_injOn_ball (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : r ≤ Real.pi) :
    Set.InjOn toTorus (Metric.ball x₀ r) := by
  intro x hx y hy hxy; obtain ⟨k, rfl⟩ := toTorus_eq_toTorus_iff.1 hxy
  suffices k = 0 by simp [show latticeShift k = 0 from by ext i; simp [this]]
  ext i; rw [Metric.mem_ball] at hx hy
  have hdist : dist (x + latticeShift k) x < 2 * Real.pi := (dist_triangle _ x₀ x).trans_lt
    ((add_lt_add hy (dist_comm x₀ x ▸ hx)).trans_le (by linarith))
  have hcoord : 2 * Real.pi * |(k i : ℝ)| ≤ dist (x + latticeShift k) x := by
    simpa [dist_eq_norm, latticeShift_apply, abs_mul, abs_of_pos twoPi_pos'] using
      PiLp.norm_apply_le (x + latticeShift k - x) i
  have hlt : |(k i : ℝ)| < 1 :=
    (mul_lt_mul_iff_right₀ twoPi_pos').1 ((hcoord.trans_lt hdist).trans_eq (mul_one _).symm)
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
/-- Pullback (periodic lift) of a scalar function `f : T3 → ℝ` to $\mathbb{R}^3$. -/
def liftTorus (f : T3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := f (toTorus x)
/-- Definitional unfolding of `liftTorus`. -/
theorem liftTorus_def (f : T3 → ℝ) :
    liftTorus f = fun x : EuclideanSpace ℝ (Fin 3) ↦ f (toTorus x) := by rfl
/-- Pointwise evaluation of `liftTorus`. -/
@[simp] theorem liftTorus_apply (f : T3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    liftTorus f x = f (toTorus x) := by rfl
/-- Pullback (periodic lift) of a vector field `g : T3 → ℝ³` to $\mathbb{R}^3$. -/
def liftTorusVec (g : T3 → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := g (toTorus x)
/-- Definitional unfolding of `liftTorusVec`. -/
theorem liftTorusVec_def (g : T3 → EuclideanSpace ℝ (Fin 3)) :
    liftTorusVec g = fun x : EuclideanSpace ℝ (Fin 3) ↦ g (toTorus x) := by rfl
/-- Pointwise evaluation of `liftTorusVec`. -/
@[simp] theorem liftTorusVec_apply (g : T3 → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : liftTorusVec g x = g (toTorus x) := by rfl
/-- `liftTorus f` is $2\pi\mathbb{Z}^3$-periodic. -/
theorem liftTorus_periodic (f : T3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℤ) :
    liftTorus f (x + latticeShift k) = liftTorus f x := by simp [toTorus_add_latticeShift]
/-- Lifting a torus translate equals translating the lifted function. -/
theorem liftTorus_translate (v : EuclideanSpace ℝ (Fin 3)) (f : T3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    liftTorus (fun z ↦ f (z + toTorus v)) x = liftTorus f (x + v) := by simp [toTorus_add]
/-- Half-open fundamental periodic cube $\prod_{i=1}^3 (a_i, a_i + 2\pi]$ in $\mathbb{R}^3$. -/
def periodicCube (a : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, x i ∈ Set.Ioc (a i) (a i + 2 * Real.pi)}
/-- Definitional unfolding of `periodicCube`. -/
theorem periodicCube_def (a : Fin 3 → ℝ) :
    periodicCube a = {x | ∀ i : Fin 3, x i ∈ Set.Ioc (a i) (a i + 2 * Real.pi)} := by rfl
/-- Every `periodicCube a` is measurable. -/
theorem periodicCube_measurableSet (a : Fin 3 → ℝ) : MeasurableSet (periodicCube a) :=
  (show periodicCube a = ⋂ i : Fin 3, (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) ⁻¹'
      Set.Ioc (a i) (a i + 2 * Real.pi) by ext; simp [periodicCube]) ▸
    MeasurableSet.iInter fun i ↦
      measurableSet_Ioc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
private def openPeriodicCube (a : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, x i ∈ Set.Ioo (a i) (a i + 2 * Real.pi)}
private lemma openPeriodicCube_isOpen (a : Fin 3 → ℝ) : IsOpen (openPeriodicCube a) :=
  (show openPeriodicCube a = ⋂ i : Fin 3, (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) ⁻¹'
      Set.Ioo (a i) (a i + 2 * Real.pi) by ext; simp [openPeriodicCube]) ▸
    isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
private lemma volume_restrict_openPeriodicCube (a : Fin 3 → ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (openPeriodicCube a) =
      volume.restrict (periodicCube a) :=
  ((show openPeriodicCube a = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
        Set.univ.pi (fun i ↦ Set.Ioo (a i) (a i + 2 * Real.pi)) by ext; simp [openPeriodicCube]) ▸
    (show periodicCube a = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
        Set.univ.pi (fun i ↦ Set.Ioc (a i) (a i + 2 * Real.pi)) by ext; simp [periodicCube]) ▸
    Measure.restrict_congr_set
      ((PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.preimage_ae_eq
        ((Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ))).trans
          (Measure.pi_Ioc_ae_eq_pi_Icc (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ))).symm)))
/-- `setLIntegral` over any fundamental periodic cube equals the `torusMeasure` `lintegral`. -/
theorem setLIntegral_cube_eq_torusMeasure (f : T3 → ℝ≥0∞) (a : Fin 3 → ℝ) :
    ∫⁻ x in periodicCube a, f (toTorus x) = ∫⁻ z : T3, f z ∂torusMeasure := by
  let Q : Set (Fin 3 → ℝ) := {y | ∀ i : Fin 3, y i ∈ Set.Ioc (a i) (a i + 2 * Real.pi)}
  let e : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (Homeomorph.smul (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero twoPi_pos'.ne'))).toMeasurableEquiv
  let Q1 : Set (Fin 3 → ℝ) :=
    {y | ∀ i : Fin 3, y i ∈ Set.Ioc (a i / (2 * Real.pi)) (a i / (2 * Real.pi) + 1)}
  have hpre : e ⁻¹' Q1 = Q := Set.ext fun y ↦ forall_congr' fun i ↦ by
    change (2 * Real.pi)⁻¹ * y i ∈ Set.Ioc (a i / (2 * Real.pi)) (a i / (2 * Real.pi) + 1) ↔ _
    rw [Set.mem_Ioc, Set.mem_Ioc, show a i / (2 * Real.pi) + 1 =
        (2 * Real.pi)⁻¹ * (a i + 2 * Real.pi) by field_simp [twoPi_pos'.ne'], div_eq_inv_mul,
      mul_lt_mul_iff_right₀ (inv_pos.2 twoPi_pos'), mul_le_mul_iff_right₀ (inv_pos.2 twoPi_pos')]
  rw [show ∫⁻ x in periodicCube a, f (toTorus x) =
      ∫⁻ y in Q, f (fun i ↦ ((y i / (2 * Real.pi) : ℝ) : UnitAddCircle)) by
    simpa [Q, periodicCube_def, toTorus_def] using
      (PiLp.volume_preserving_ofLp (Fin 3)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
        (fun y : Fin 3 → ℝ ↦ f (fun i ↦ ((y i / (2 * Real.pi) : ℝ) : UnitAddCircle))) Q, ← hpre]
  simp_rw [div_eq_inv_mul]
  change ∫⁻ y in e ⁻¹' Q1, f (fun i ↦ ((e y i : ℝ) : UnitAddCircle)) =
    ∫⁻ z : T3, f z ∂(periodicBoxMeasure 3 (2 * Real.pi))
  rw [show ∫⁻ y in e ⁻¹' Q1, f (fun i ↦ ((e y i : ℝ) : UnitAddCircle)) =
      ∫⁻ z in Q1, f (fun i ↦ ((z i : ℝ) : UnitAddCircle)) ∂(Measure.map e volume) from by
      rw [e.measurableEmbedding.restrict_map, e.measurableEmbedding.lintegral_map _],
    show Measure.map e (volume : Measure (Fin 3 → ℝ)) =
      ENNReal.ofReal ((2 * Real.pi) ^ 3) • (volume : Measure (Fin 3 → ℝ)) from by
      change Measure.map (fun y : Fin 3 → ℝ ↦ (2 * Real.pi)⁻¹ • y) volume = _
      rw [Measure.map_addHaar_smul volume (inv_ne_zero twoPi_pos'.ne'), Module.finrank_pi,
        Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (pow_pos twoPi_pos' 3)],
    Measure.restrict_smul, lintegral_smul_measure, periodicBoxMeasure_def, lintegral_smul_measure]
  congr 1; rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact (UnitAddTorus.lintegral_preimage f (fun i ↦ a i / (2 * Real.pi))).symm
/-- Pushing forward Lebesgue measure on `periodicCube a` by `toTorus` yields `torusMeasure`. -/
theorem map_toTorus_restrict_cube (a : Fin 3 → ℝ) :
    Measure.map toTorus (volume.restrict (periodicCube a)) = torusMeasure := by
  ext s hs; rw [Measure.map_apply measurable_toTorus hs,
    ← lintegral_indicator_one (measurable_toTorus hs), show (fun x ↦ (toTorus ⁻¹' s).indicator
        (1 : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) x) = fun x ↦ s.indicator (1 : T3 → ℝ≥0∞)
      (toTorus x) from funext fun x ↦ by by_cases hx : toTorus x ∈ s <;> simp [hx],
    setLIntegral_cube_eq_torusMeasure _ a, lintegral_indicator hs]; simp
/-- `toTorus` is measure-preserving from `volume.restrict (periodicCube a)` to `torusMeasure`. -/
theorem measurePreserving_toTorus_cube (a : Fin 3 → ℝ) :
    MeasurePreserving toTorus (volume.restrict (periodicCube a)) torusMeasure :=
  ⟨measurable_toTorus, map_toTorus_restrict_cube a⟩
/-- Integrability on a fundamental cube under `toTorus` iff `torusMeasure`-integrable. -/
theorem integrableOn_cube_comp_toTorus_iff {E : Type*} [NormedAddCommGroup E] {f : T3 → E}
    (hf : AEStronglyMeasurable f torusMeasure) (a : Fin 3 → ℝ) :
    IntegrableOn (fun x ↦ f (toTorus x)) (periodicCube a) volume ↔ Integrable f torusMeasure := by
  have h := map_toTorus_restrict_cube a; change Integrable (f ∘ toTorus) _ ↔ _; rw [← h]
  exact (integrable_map_measure (h ▸ hf) measurable_toTorus.aemeasurable).symm
/-- Bochner integral of `f ∘ toTorus` over a cube equals `∫ f ∂torusMeasure`. -/
theorem setIntegral_cube_eq_torusMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : T3 → E} (hf : AEStronglyMeasurable f torusMeasure) (a : Fin 3 → ℝ) :
    ∫ x in periodicCube a, f (toTorus x) = ∫ z : T3, f z ∂torusMeasure := by
  rw [← map_toTorus_restrict_cube a]
  exact (integral_map measurable_toTorus.aemeasurable (map_toTorus_restrict_cube a ▸ hf)).symm
private lemma mem_periodicCube_ceil (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ periodicCube (fun i ↦ 2 * Real.pi * ((⌈x i / (2 * Real.pi)⌉ - 1 : ℤ) : ℝ)) := fun i ↦
  ⟨(mul_lt_mul_of_pos_left (by push_cast; linarith [Int.ceil_lt_add_one (x i / (2 * Real.pi))])
      twoPi_pos').trans_eq (mul_div_cancel₀ _ twoPi_pos'.ne'),
    (by simpa [mul_div_cancel₀ _ twoPi_pos'.ne'] using
      mul_le_mul_of_nonneg_left (Int.le_ceil (x i / (2 * Real.pi))) twoPi_pos'.le :
      x i ≤ _).trans_eq (by push_cast; ring)⟩
/-- `toTorus` is quasi-measure-preserving from Euclidean Lebesgue measure to `torusMeasure`. -/
theorem quasiMeasurePreserving_toTorus :
    QuasiMeasurePreserving toTorus (volume : Measure (EuclideanSpace ℝ (Fin 3))) torusMeasure :=
  ⟨measurable_toTorus.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    rw [Measure.map_apply measurable_toTorus hs]
    refine measure_mono_null
      (t := ⋃ k : Fin 3 → ℤ, toTorus ⁻¹' s ∩ periodicCube (fun i ↦ 2 * Real.pi * (k i : ℝ)))
      (fun x hx ↦ Set.mem_iUnion.2 ⟨_, hx, mem_periodicCube_ceil x⟩)
      (measure_iUnion_null fun k ↦ by
        rw [← Measure.restrict_apply (measurable_toTorus hs),
          ← Measure.map_apply measurable_toTorus hs, map_toTorus_restrict_cube, h0])⟩
/-- Null sets on `T3` pull back to null sets on $\mathbb{R}^3$. -/
theorem ae_liftTorus {p : T3 → Prop} (hp : ∀ᵐ z ∂torusMeasure, p z) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 3), p (toTorus x) := quasiMeasurePreserving_toTorus.ae hp
/-- `torusMeasure`-a.e. equal scalar functions have `volume`-a.e. equal lifts. -/
theorem ae_liftTorus_eq {f g : T3 → ℝ} (h : f =ᵐ[torusMeasure] g) :
    liftTorus f =ᵐ[volume] liftTorus g := ae_liftTorus h
/-- `torusMeasure`-a.e. equal vector fields have `volume`-a.e. equal lifts. -/
theorem ae_liftTorusVec_eq {f g : T3 → EuclideanSpace ℝ (Fin 3)} (h : f =ᵐ[torusMeasure] g) :
    liftTorusVec f =ᵐ[volume] liftTorusVec g := ae_liftTorus h
/-- Every bounded subset of $\mathbb{R}^3$ is covered by finitely many periodic lattice cubes. -/
theorem exists_finset_subset_iUnion_periodicCube {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : Bornology.IsBounded S) :
    ∃ K : Finset (Fin 3 → ℤ), S ⊆ ⋃ k ∈ K, periodicCube (fun i ↦ 2 * Real.pi * (k i : ℝ)) := by
  obtain ⟨R, hR⟩ := hS.subset_ball 0
  let N : ℤ := ⌈(|R| + 1) / (2 * Real.pi)⌉ + 1
  refine ⟨Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-N) N, fun x hx ↦
    Set.mem_iUnion₂.2 ⟨fun i ↦ ⌈x i / (2 * Real.pi)⌉ - 1, ?_, mem_periodicCube_ceil x⟩⟩
  simp only [Fintype.mem_piFinset, Finset.mem_Icc]; intro i
  have hxi : |x i| < R := (PiLp.norm_apply_le x i).trans_lt (by simpa using hR hx)
  have hdiv : |x i / (2 * Real.pi)| < (|R| + 1) / (2 * Real.pi) := by
    rw [abs_div, abs_of_pos twoPi_pos']
    exact div_lt_div_of_pos_right (by linarith [le_abs_self R]) twoPi_pos'
  have hN : (|R| + 1) / (2 * Real.pi) + 1 ≤ (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Int.le_ceil ((|R| + 1) / (2 * Real.pi))]
  exact ⟨by exact_mod_cast (by
      push_cast; linarith [(abs_lt.1 hdiv).1, Int.le_ceil (x i / (2 * Real.pi))] :
      -(N : ℝ) ≤ ((⌈x i / (2 * Real.pi)⌉ - 1 : ℤ) : ℝ)),
    by exact_mod_cast (by
      push_cast; linarith [(abs_lt.1 hdiv).2, Int.ceil_lt_add_one (x i / (2 * Real.pi))] :
      ((⌈x i / (2 * Real.pi)⌉ - 1 : ℤ) : ℝ) ≤ N)⟩
private lemma isBounded_periodicCube (a : Fin 3 → ℝ) : Bornology.IsBounded (periodicCube a) :=
  (Metric.isBounded_ball (x := 0)
    (r := 1 + Real.sqrt (∑ i : Fin 3, (|a i| + 2 * Real.pi) ^ 2))).subset fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt (Real.le_sqrt_of_sq_le ?_) (lt_one_add _)
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.2 ⟨by linarith [(hx i).1, neg_abs_le (a i), twoPi_pos'],
        by linarith [(hx i).2, le_abs_self (a i), twoPi_pos']⟩) 2
/-- On any bounded set covered by `K` periodic cubes, `eLpNorm` of `f ∘ toTorus` is at most
`(K.card) ^ (1 / p)` times that of `f` (for `0 < p < ∞`). -/
theorem eLpNorm_comp_toTorus_le_of_subset_iUnion {E : Type*} [NormedAddCommGroup E] {f : T3 → E}
    (hf : AEStronglyMeasurable f torusMeasure) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {S : Set (EuclideanSpace ℝ (Fin 3))} {K : Finset (Fin 3 → ℤ)}
    (hK : S ⊆ ⋃ k ∈ K, periodicCube (fun i ↦ 2 * Real.pi * (k i : ℝ))) :
    eLpNorm (fun x ↦ f (toTorus x)) p (volume.restrict S) ≤
      (K.card : ℝ≥0∞) ^ (1 / p.toReal) * eLpNorm f p torusMeasure := by
  have hqmp := quasiMeasurePreserving_toTorus.mono_left
    (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := S)))
  change eLpNorm (f ∘ toTorus) p (volume.restrict S) ≤ _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hf.comp_quasiMeasurePreserving hqmp),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p.toReal)]
  refine ENNReal.rpow_le_rpow ((lintegral_mono_set hK).trans
    ((TauCeti.lintegral_biUnion_finset_le K _ _).trans_eq ?_)) (by positivity)
  dsimp only [Function.comp_def]
  rw [Finset.sum_congr rfl fun _ _ ↦
    setLIntegral_cube_eq_torusMeasure (fun z ↦ ‖f z‖ₑ ^ p.toReal) _,
    Finset.sum_const, nsmul_eq_mul]
/-- Pulling back any `f ∈ L^p(torusMeasure)` to a bounded set `S ⊆ ℝ³` stays in `L^p(S)`. -/
theorem memLp_comp_toTorus_of_isBounded {E : Type*} [NormedAddCommGroup E] {f : T3 → E}
    {p : ℝ≥0∞} {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Bornology.IsBounded S)
    (hf : MemLp f p torusMeasure) : MemLp (fun x ↦ f (toTorus x)) p (volume.restrict S) := by
  have hqmp := quasiMeasurePreserving_toTorus.mono_left
    (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := S)))
  have hmeas := hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  change MemLp (f ∘ toTorus) p (volume.restrict S); rw [memLp_iff]
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hmeas]; exact ENNReal.zero_lt_top
  rcases eq_or_ne p (⊤ : ℝ≥0∞) with rfl | hp_top
  · rw [eLpNorm_exponent_top hmeas]
    exact (eLpNormEssSup_le_of_ae_eNorm_bound (hqmp.ae (eNorm_ae_le_eLpNormEssSup f _))).trans_lt
      (by simpa only [← eLpNorm_exponent_top hf.aestronglyMeasurable] using hf.eLpNorm_lt_top)
  · obtain ⟨K, hK⟩ := exists_finset_subset_iUnion_periodicCube hS
    exact (eLpNorm_comp_toTorus_le_of_subset_iUnion hf.aestronglyMeasurable hp0 hp_top
      hK).trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp))
        hf.eLpNorm_lt_top)
/-- Scalar specialization of `memLp_comp_toTorus_of_isBounded` for `liftTorus`. -/
theorem memLp_liftTorus_of_isBounded {f : T3 → ℝ} {p : ℝ≥0∞}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Bornology.IsBounded S)
    (hf : MemLp f p torusMeasure) : MemLp (liftTorus f) p (volume.restrict S) :=
  memLp_comp_toTorus_of_isBounded hS hf
/-- Vector specialization of `memLp_comp_toTorus_of_isBounded` for `liftTorusVec`. -/
theorem memLp_liftTorusVec_of_isBounded {g : T3 → EuclideanSpace ℝ (Fin 3)} {p : ℝ≥0∞}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Bornology.IsBounded S)
    (hg : MemLp g p torusMeasure) : MemLp (liftTorusVec g) p (volume.restrict S) :=
  memLp_comp_toTorus_of_isBounded hS hg
/-- Any Euclidean ball of radius `r ≤ π` lies in a fundamental periodic cube at `x₀`. -/
theorem ball_subset_periodicCube (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : r ≤ Real.pi) :
    Metric.ball x₀ r ⊆ periodicCube (fun i ↦ x₀ i - Real.pi) := fun x hx i ↦ by
  have hlt := (PiLp.norm_apply_le (x - x₀) i).trans_lt (by simpa [dist_eq_norm] using hx)
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hlt; exact ⟨by linarith, by linarith⟩
/-- Pushforward of `volume` on `ball x₀ r` (`r ≤ π`) by `toTorus` is `≤ torusMeasure`. -/
theorem map_toTorus_restrict_ball_le (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : r ≤ Real.pi) :
    Measure.map toTorus (volume.restrict (Metric.ball x₀ r)) ≤ torusMeasure :=
  Measure.le_iff.2 fun s hs ↦ by
    rw [Measure.map_apply measurable_toTorus hs, ← map_toTorus_restrict_cube
        (fun i ↦ x₀ i - Real.pi), Measure.map_apply measurable_toTorus hs]
    exact Measure.restrict_mono (ball_subset_periodicCube x₀ hr) le_rfl _
/-- Nonnegative `setLIntegral` over a ball of radius `r ≤ π` is `≤ ∫⁻ f ∂torusMeasure`. -/
theorem setLIntegral_ball_comp_toTorus_le (f : T3 → ℝ≥0∞) (x₀ : EuclideanSpace ℝ (Fin 3))
    {r : ℝ} (hr : r ≤ Real.pi) :
    ∫⁻ x in Metric.ball x₀ r, f (toTorus x) ≤ ∫⁻ z : T3, f z ∂torusMeasure :=
  (lintegral_mono_set (ball_subset_periodicCube x₀ hr)).trans_eq
    (setLIntegral_cube_eq_torusMeasure f _)
/-- For `r ≤ π` and `f ≥ 0`, `∫ x in ball x₀ r, liftTorus f x ≤ ∫ f ∂torusMeasure`. -/
theorem setIntegral_ball_liftTorus_le_of_nonneg {f : T3 → ℝ} (hf : Integrable f torusMeasure)
    (hf0 : ∀ z, 0 ≤ f z) (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : r ≤ Real.pi) :
    ∫ x in Metric.ball x₀ r, liftTorus f x ≤ ∫ z : T3, f z ∂torusMeasure :=
  (setIntegral_mono_set ((integrableOn_cube_comp_toTorus_iff hf.aestronglyMeasurable _).2 hf)
    (Eventually.of_forall fun x ↦ hf0 (toTorus x))
    (ball_subset_periodicCube x₀ hr).eventuallySubset).trans_eq
    (setIntegral_cube_eq_torusMeasure hf.aestronglyMeasurable _)
/-- On any ball of radius `r ≤ π`, `∫ x in ball x₀ r, liftTorus f x ≤ ∫ |f|`. -/
theorem setIntegral_ball_liftTorus_le_abs {f : T3 → ℝ} (hf : Integrable f torusMeasure)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : r ≤ Real.pi) :
    ∫ x in Metric.ball x₀ r, liftTorus f x ≤ ∫ z : T3, |f z| ∂torusMeasure :=
  have hb := ((integrableOn_cube_comp_toTorus_iff hf.aestronglyMeasurable
    (fun i ↦ x₀ i - Real.pi)).2 hf).mono_set (ball_subset_periodicCube x₀ hr)
  (integral_mono hb hb.norm fun _ ↦ le_abs_self _).trans
    (setIntegral_ball_liftTorus_le_of_nonneg hf.norm (fun _ ↦ abs_nonneg _) x₀ hr)
/-- On a ball of radius `r ≤ π`, `eLpNorm` of `f ∘ toTorus` is at most that of `f`. -/
theorem eLpNorm_ball_comp_toTorus_le {E : Type*} [NormedAddCommGroup E] {f : T3 → E}
    (hf : AEStronglyMeasurable f torusMeasure) (p : ℝ≥0∞) (x₀ : EuclideanSpace ℝ (Fin 3))
    {r : ℝ} (hr : r ≤ Real.pi) :
    eLpNorm (fun x ↦ f (toTorus x)) p (volume.restrict (Metric.ball x₀ r)) ≤
      eLpNorm f p torusMeasure := by
  have hle := map_toTorus_restrict_ball_le x₀ hr
  change eLpNorm (f ∘ toTorus) p (volume.restrict (Metric.ball x₀ r)) ≤ _
  rw [← eLpNorm_map_measure (hf.mono_measure hle) measurable_toTorus.aemeasurable]
  exact eLpNorm_mono_measure f hle
private lemma memLp_gradH1_torus (u : H1Torus) : MemLp (gradH1 u) 2 torusMeasure :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_gradH1 u)).2
    (by simpa only [real_inner_self_eq_norm_sq, sq] using integrable_inner_gradH1 u u)
private lemma eLpNorm_two_comp_toTorus_le {E : Type*} [NormedAddCommGroup E] {f : T3 → E}
    (hf : MemLp f 2 torusMeasure) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : Bornology.IsBounded S) {K : Finset (Fin 3 → ℤ)}
    (hK : S ⊆ ⋃ k ∈ K, periodicCube (fun i ↦ 2 * Real.pi * (k i : ℝ)))
    {b : ℝ} (hb0 : 0 ≤ b) (hb : eLpNorm f 2 torusMeasure = ENNReal.ofReal b) :
    (eLpNorm (fun x ↦ f (toTorus x)) 2 (volume.restrict S)).toReal ≤ Real.sqrt K.card * b := by
  have hbd := eLpNorm_comp_toTorus_le_of_subset_iUnion (p := (2 : ℝ≥0∞))
    hf.aestronglyMeasurable (by norm_num) (by simp) hK
  rw [hb, ENNReal.toReal_ofNat, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity), ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hbd
  rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_toReal (memLp_comp_toTorus_of_isBounded hS hf).eLpNorm_ne_top]
private def liftL2On {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Bornology.IsBounded S) :
    L2Torus →L[ℝ] Lp ℝ 2 (volume.restrict S) :=
  let hKex := exists_finset_subset_iUnion_periodicCube hS
  have hm (w : L2Torus) := memLp_liftTorus_of_isBounded hS (Lp.memLp w)
  LinearMap.mkContinuous {
    toFun := fun f ↦ (hm f).toLp (liftTorus f)
    map_add' := fun f g ↦ Lp.ext <| by
      filter_upwards [(hm (f + g)).coeFn_toLp, (hm f).coeFn_toLp, (hm g).coeFn_toLp,
        Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _),
        ae_restrict_of_ae (ae_liftTorus_eq (Lp.coeFn_add f g))] with x h1 h2 h3 ha hb
      rw [h1, ha, Pi.add_apply, h2, h3]; simpa [liftTorus_apply] using hb
    map_smul' := fun c f ↦ Lp.ext <| by
      filter_upwards [(hm (c • f)).coeFn_toLp, (hm f).coeFn_toLp,
        Lp.coeFn_smul c ((hm f).toLp _),
        ae_restrict_of_ae (ae_liftTorus_eq (Lp.coeFn_smul c f))] with x h1 h2 hs hb
      rw [h1, RingHom.id_apply, hs, Pi.smul_apply, smul_eq_mul, h2]
      simpa [liftTorus_apply] using hb } (Real.sqrt hKex.choose.card) fun f ↦ by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
    exact eLpNorm_two_comp_toTorus_le (Lp.memLp f) hS hKex.choose_spec (norm_nonneg f)
      (by rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)])
private lemma liftL2On_ae {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Bornology.IsBounded S)
    (f : L2Torus) :
    (liftL2On hS f : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict S] liftTorus f :=
  (memLp_liftTorus_of_isBounded hS (Lp.memLp f)).coeFn_toLp
/-! ### 2. Sobolev Lift `liftW1p : H1Torus →L[ℝ] W1p volume Omega 2` -/
private lemma complex_mFourierCoeff_ofReal (f : T3 → ℝ) (hf : Integrable f) (n : Fin 3 → ℤ) :
    mFourierCoeff (fun z ↦ (f z : ℂ)) n =
      ((torusCosCoeff f n : ℝ) : ℂ) + ((torusSinCoeff f n : ℝ) : ℂ) * I := by
  have hint (g : T3 → ℝ) (hg : Continuous g) (hb : ∀ z, |g z| ≤ 1) :=
    hf.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hb)
  have h1 := hint _ (by fun_prop) fun z ↦
    (Complex.abs_re_le_norm (mFourier (-n) z)).trans_eq (norm_mFourier_apply _ z)
  have h2 := hint _ (by fun_prop) fun z ↦
    (Complex.abs_im_le_norm (mFourier (-n) z)).trans_eq (norm_mFourier_apply _ z)
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusCosCoeff_def, torusSinCoeff_def,
    show (fun z : T3 ↦ mFourier (-n) z • ((f z : ℝ) : ℂ)) = fun z ↦
      Complex.ofRealCLM ((mFourier (-n) z).re * f z) +
        Complex.ofRealCLM ((mFourier (-n) z).im * f z) * I from
      funext fun _ ↦ Complex.ext (by simp [smul_eq_mul]) (by simp [smul_eq_mul]),
    integral_add (Complex.ofRealCLM.integrable_comp h1)
      ((Complex.ofRealCLM.integrable_comp h2).mul_const I),
    integral_mul_const, Complex.ofRealCLM.integral_comp_comm h1,
    Complex.ofRealCLM.integral_comp_comm h2]; simp [smul_eq_mul]
private lemma torusCoeff_realTrigSum (T : Finset (Fin 3 → ℤ)) (hT : ∀ k, -k ∈ T ↔ k ∈ T)
    (c s : (Fin 3 → ℤ) → ℝ) (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k) (n : Fin 3 → ℤ) :
    let F : T3 → ℝ := fun z ↦ ∑ k ∈ T, (c k * (mFourier k z).re - s k * (mFourier k z).im)
    torusCosCoeff F n = (if n ∈ T then c n else 0) ∧
    torusSinCoeff F n = (if n ∈ T then s n else 0) := by
  intro F; let a : (Fin 3 → ℤ) → ℂ := fun k ↦ ((c k : ℂ) + (s k : ℂ) * I) / 2
  let b : (Fin 3 → ℤ) → ℂ := fun k ↦ ((c k : ℂ) - (s k : ℂ) * I) / 2
  have hm (j : Fin 3 → ℤ) : Integrable (mFourier j : T3 → ℂ) :=
    (mFourier j).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _ : HasCompactSupport (mFourier j : T3 → ℂ))
  have hcoeff_c : mFourierCoeff (fun z : T3 ↦ (F z : ℂ)) n =
      if n ∈ T then (c n : ℂ) + (s n : ℂ) * I else 0 := by
    rw [show (fun z : T3 ↦ (F z : ℂ)) =
        fun z ↦ ∑ k ∈ T, (a k • (mFourier k z : ℂ) + b k • (mFourier (-k) z : ℂ)) from
      funext fun z ↦ (Complex.ofReal_sum _ _).trans <| Finset.sum_congr rfl fun k _ ↦ Complex.ext
        (by simp [smul_eq_mul, mFourier_neg, a, b]; ring)
        (by simp [smul_eq_mul, mFourier_neg, a, b]; ring),
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp_rw [Finset.smul_sum]
    change ∫ z : T3, ∑ k ∈ T,
      (mFourier (-n) z • (a k • (mFourier k z : ℂ) + b k • (mFourier (-k) z : ℂ))) ∂volume = _
    rw [integral_finsetSum T fun _ _ ↦ Continuous.integrable_of_hasCompactSupport
      (by fun_prop) (.of_compactSpace _)]
    simp_rw [show ∀ k : Fin 3 → ℤ, ∫ z : T3, mFourier (-n) z •
        (a k • (mFourier k z : ℂ) + b k • (mFourier (-k) z : ℂ)) ∂volume =
        a k * (Pi.single k 1 : (Fin 3 → ℤ) → ℂ) n +
          b k * (Pi.single (-k) 1 : (Fin 3 → ℤ) → ℂ) n from fun k ↦ by
      have h1 := TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume
        (a k • (mFourier k : T3 → ℂ) + b k • (mFourier (-k) : T3 → ℂ)) n
      rw [mFourierCoeff_add ((hm k).smul _) ((hm (-k)).smul _), mFourierCoeff_smul,
        mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
        TauCeti.UnitAddTorus.mFourierCoeff_mFourier, smul_eq_mul, smul_eq_mul] at h1
      simpa only [Pi.add_apply, Pi.smul_apply] using h1.symm, Finset.sum_add_distrib]
    by_cases hn : n ∈ T <;> simp only [hn, ↓reduceIte]
    · rw [Finset.sum_eq_single n (fun _ _ hk ↦ by simp [Ne.symm hk]) (fun h ↦ absurd hn h),
        Finset.sum_eq_single (-n) (fun _ _ hk ↦ by simp [show n ≠ -_ from
          fun h ↦ hk (by rw [h, neg_neg])]) (fun h ↦ absurd ((hT n).2 hn) h)]
      simp only [Pi.single_eq_same, neg_neg, mul_one, a, b, hc n, hs n, ofReal_neg]; ring
    · rw [Finset.sum_eq_zero fun _ hk ↦ by simp [show _ ≠ n from fun h ↦ hn (h ▸ hk)],
        Finset.sum_eq_zero fun _ hk ↦ by simp [show n ≠ -_ from fun h ↦ hn (h ▸ (hT _).2 hk)],
        add_zero]
  rw [complex_mFourierCoeff_ofReal F (Continuous.integrable_of_hasCompactSupport
    (by dsimp only [F]; fun_prop) (.of_compactSpace _)) n] at hcoeff_c
  by_cases hn : n ∈ T <;> simp only [hn, ↓reduceIte] at hcoeff_c ⊢ <;>
    exact ⟨by simpa using congrArg Complex.re hcoeff_c,
      by simpa using congrArg Complex.im hcoeff_c⟩
private lemma mFourier_toTorus_re_im (k : Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    (mFourier k (toTorus x)).re = Real.cos (∑ i : Fin 3, (k i : ℝ) * x i) ∧
    (mFourier k (toTorus x)).im = Real.sin (∑ i : Fin 3, (k i : ℝ) * x i) := by
  let θ : ℝ := ∑ i : Fin 3, (k i : ℝ) * x i
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast twoPi_pos'.ne'
  have harg : (2 * ↑Real.pi * I * ∑ i : Fin 3, (k i : ℂ) * ((x i / (2 * Real.pi) : ℝ) : ℂ)) =
      (θ : ℂ) * I := by
    dsimp only [θ]; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hpi]
  rw [toTorus_def]; dsimp only
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  exact ⟨by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, θ],
    by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, θ]⟩
private def trigPoly3 (S : Finset (Fin 3 → ℤ)) (u : HmTorus 0) : C(T3, ℝ) :=
  ⟨fun z ↦ ∑ k ∈ S ∪ S.image Neg.neg,
      (torusCosCoeff u.val k * (mFourier k z).re - torusSinCoeff u.val k * (mFourier k z).im),
    by fun_prop⟩
private lemma freqTrunc_val_ae_eq_trigPoly3 (S : Finset (Fin 3 → ℤ)) (u : HmTorus 0) :
    ((PeriodicSobolev.freqTrunc S u).val : T3 → ℝ) =ᵐ[torusMeasure] trigPoly3 S u := by
  have hmem : MemLp (trigPoly3 S u : T3 → ℝ) 2 torusMeasure :=
    (trigPoly3 S u).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hsym : ∀ k, -k ∈ S ∪ S.image Neg.neg ↔ k ∈ S ∪ S.image Neg.neg := fun k ↦ by
    simp only [Finset.mem_union, Finset.mem_image]
    exact ⟨fun h ↦ h.elim (fun hk ↦ .inr ⟨-k, hk, neg_neg k⟩)
        (fun ⟨_, hj, hjk⟩ ↦ .inl (neg_inj.1 hjk ▸ hj)),
      fun h ↦ h.elim (fun hk ↦ .inr ⟨k, hk, rfl⟩)
        fun ⟨_, hj, hjk⟩ ↦ .inl (by rwa [← hjk, neg_neg])⟩
  rw [show (PeriodicSobolev.freqTrunc S u).val = hmem.toLp (trigPoly3 S u : T3 → ℝ) from
    eq_of_torusCoeff_eq_periodic twoPi_pos'
      (fun n ↦ by
        rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff twoPi_pos').1 hmem.coeFn_toLp),
          PeriodicSobolev.torusCosCoeff_freqTrunc]
        exact (torusCoeff_realTrigSum _ hsym _ _ (torusCosCoeff_neg _)
          (torusSinCoeff_neg _) n).1.symm)
      (fun n ↦ by
        rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff twoPi_pos').1 hmem.coeFn_toLp),
          PeriodicSobolev.torusSinCoeff_freqTrunc]
        exact (torusCoeff_realTrigSum _ hsym _ _ (torusCosCoeff_neg _)
          (torusSinCoeff_neg _) n).2.symm)]
  exact hmem.coeFn_toLp
private lemma partialDeriv_freqTrunc (j : Fin 3) (S : Finset (Fin 3 → ℤ)) (u : H1Torus) :
    partialDeriv j (PeriodicSobolev.freqTrunc S u) =
      PeriodicSobolev.freqTrunc S (partialDeriv j u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic twoPi_pos' (fun _ ↦ ?_) fun _ ↦ ?_
  · rw [torusCosCoeff_partialDeriv, PeriodicSobolev.torusSinCoeff_freqTrunc,
      PeriodicSobolev.torusCosCoeff_freqTrunc, torusCosCoeff_partialDeriv]; split_ifs <;> ring
  · rw [torusSinCoeff_partialDeriv, PeriodicSobolev.torusCosCoeff_freqTrunc,
      PeriodicSobolev.torusSinCoeff_freqTrunc, torusSinCoeff_partialDeriv]; split_ifs <;> ring
private lemma hasWeakFDerivOn_freqTrunc
    (Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (S : Finset (Fin 3 → ℤ)) (u : H1Torus) :
    TauCeti.HasWeakFDerivOn volume Omega (liftTorus (PeriodicSobolev.freqTrunc S u).val)
      fun x ↦ innerSL ℝ (liftTorusVec (gradH1 (PeriodicSobolev.freqTrunc S u)) x) := by
  let tl : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ∑ k ∈ S ∪ S.image Neg.neg,
    (torusCosCoeff u.val k * Real.cos (∑ i : Fin 3, (k i : ℝ) * x i) -
      torusSinCoeff u.val k * Real.sin (∑ i : Fin 3, (k i : ℝ) * x i))
  have hC1 : ContDiff ℝ 1 tl := ContDiff.sum fun k _ ↦ by
    have hlin : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ∑ i : Fin 3, (k i : ℝ) * x i) :=
      ContDiff.sum fun i _ ↦ contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (contDiff_const.mul (Real.contDiff_cos.comp hlin)).sub
      (contDiff_const.mul (Real.contDiff_sin.comp hlin))
  have hgrad (x : EuclideanSpace ℝ (Fin 3)) : HasGradientAt tl
      (WithLp.toLp 2 fun j : Fin 3 ↦ trigPoly3 S (partialDeriv j u) (toTorus x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    let vk (k : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun r : Fin 3 ↦ (k r : ℝ)
    let θ (k : Fin 3 → ℤ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ := ∑ i : Fin 3, (k i : ℝ) * y i
    let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
    have hθ (k) : HasFDerivAt (θ k) (D (vk k)) x :=
      (show θ k = (D (vk k) : _ → ℝ) from funext fun y ↦ by
        simp [θ, D, vk, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]) ▸
        (D (vk k)).hasFDerivAt
    refine (HasFDerivAt.fun_sum (u := S ∪ S.image Neg.neg) fun k _ ↦
      (((Real.hasDerivAt_cos (θ k x)).comp_hasFDerivAt x (hθ k)).const_mul _).sub
        (((Real.hasDerivAt_sin (θ k x)).comp_hasFDerivAt x (hθ k)).const_mul _)).congr_fderiv ?_
    ext y; simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, vk, θ, D]
    simp_rw [show ∀ j, trigPoly3 S (partialDeriv j u) (toTorus x) =
        ∑ k ∈ S ∪ S.image Neg.neg, (k j : ℝ) * (-(torusCosCoeff u.val k *
          Real.sin (∑ i : Fin 3, (k i : ℝ) * x i)) - torusSinCoeff u.val k *
          Real.cos (∑ i : Fin 3, (k i : ℝ) * x i)) from fun j ↦
      Finset.sum_congr rfl fun k _ ↦ by
        rw [torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv,
          (mFourier_toTorus_re_im k x).1, (mFourier_toTorus_re_im k x).2]; ring,
      Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hveq : (PeriodicSobolev.freqTrunc S
      (PeriodicSobolev.toLower (m₁ := 0) (m₂ := 1) (by norm_num) u)).val =
      (PeriodicSobolev.freqTrunc S u).val := eq_of_torusCoeff_eq_periodic twoPi_pos'
    (fun _ ↦ by simp [PeriodicSobolev.torusCosCoeff_freqTrunc, PeriodicSobolev.val_toLower])
    (fun _ ↦ by simp [PeriodicSobolev.torusSinCoeff_freqTrunc, PeriodicSobolev.val_toLower])
  have htl_ae : tl =ᵐ[volume.restrict Omega] liftTorus (PeriodicSobolev.freqTrunc S u).val :=
    (show tl = fun x ↦ trigPoly3 S (PeriodicSobolev.toLower (by norm_num) u) (toTorus x) from
      funext fun x ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [PeriodicSobolev.val_toLower, (mFourier_toTorus_re_im k x).1,
          (mFourier_toTorus_re_im k x).2]) ▸ ae_restrict_of_ae (ae_liftTorus
      (hveq ▸ freqTrunc_val_ae_eq_trigPoly3 S (PeriodicSobolev.toLower (by norm_num) u)).symm)
  have hc : (fun z ↦ WithLp.toLp 2 fun j : Fin 3 ↦ trigPoly3 S (partialDeriv j u) z)
      =ᵐ[torusMeasure] gradH1 (PeriodicSobolev.freqTrunc S u) := by
    filter_upwards [ae_all_iff.2 fun j : Fin 3 ↦
      (freqTrunc_val_ae_eq_trigPoly3 S (partialDeriv j u)).symm] with z hz; ext j
    rw [gradH1_apply, partialDeriv_freqTrunc j S u]; exact hz j
  exact ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Omega)
    hC1.contDiffOn).congr_ae htl_ae).congr_ae_deriv
    ((ae_restrict_of_ae (ae_liftTorus hc)).mono fun x hx ↦
      congrArg (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))) ((hgrad x).gradient.trans hx))
private lemma locallyIntegrable_comp_toTorus {E : Type*} [NormedAddCommGroup E]
    {f : T3 → E} (hf : MemLp f 2 torusMeasure) :
    LocallyIntegrable (fun x ↦ f (toTorus x)) volume := fun x ↦
  have : IsFiniteMeasure (volume.restrict (Metric.ball x 1)) :=
    isFiniteMeasure_restrict.2 Metric.isBounded_ball.measure_lt_top.ne
  ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
    (memLp_comp_toTorus_of_isBounded Metric.isBounded_ball hf).integrable one_le_two⟩
/-- Every `u : H1Torus` lifts to a weakly differentiable function on `Omega` with weak gradient
`liftTorusVec (gradH1 u)`. -/
theorem liftTorus_hasWeakFDerivOn (Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (u : H1Torus) :
    TauCeti.HasWeakFDerivOn volume Omega (liftTorus u.val)
      fun x ↦ innerSL ℝ (liftTorusVec (gradH1 u) x) := by
  rw [TauCeti.hasWeakFDerivOn_iff]; intro v; rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, (locallyIntegrable_comp_toTorus (Lp.memLp u.val)).locallyIntegrableOn _,
    ?_, fun φ ↦ ?_⟩
  · simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).locallyIntegrableOn_comp
        ((locallyIntegrable_comp_toTorus (memLp_gradH1_torus u)).locallyIntegrableOn Omega))
  let K := tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
  let dφ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x v
  have hdφ_eq : ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Omega, ℝ)) : _ → ℝ) = dφ :=
    funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
  have hdφ_mem : MemLp dφ 2 (volume.restrict K) :=
    (hdφ_eq ▸ (TestFunction.lineDerivCLM ℝ v φ).continuous).memLp_of_hasCompactSupport
      (hdφ_eq ▸ (TestFunction.lineDerivCLM ℝ v φ).hasCompactSupport)
  have hφ_mem : MemLp (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 2 (volume.restrict K) :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  let A := liftL2On φ.hasCompactSupport.isBounded
  let L₁ : H1Torus →L[ℝ] ℝ := (innerSL ℝ (hdφ_mem.toLp dφ)).comp (A.comp PeriodicSobolev.toL2)
  let L₂ : H1Torus →L[ℝ] ℝ := -∑ j : Fin 3, (v j) • ((innerSL ℝ (hφ_mem.toLp (φ : _ → ℝ))).comp
    (A.comp (PeriodicSobolev.toL2.comp (partialDeriv j))))
  have hinner_A (g : EuclideanSpace ℝ (Fin 3) → ℝ) (hg : MemLp g 2 (volume.restrict K))
      (f : L2Torus) : ⟪hg.toLp g, A f⟫_ℝ = ∫ x in K, g x * liftTorus f x := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, liftL2On_ae φ.hasCompactSupport.isBounded f] with x ha hb
    rw [hb, ha, RCLike.inner_apply, conj_trivial, mul_comm]
  have hL₁_eq (w : H1Torus) : L₁ w = ∫ x, dφ x * liftTorus w.val x := by
    simp only [L₁, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      PeriodicSobolev.toL2_apply, hinner_A]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [show dφ x = 0 from TauCeti.lineDeriv_of_notMem_tsupport hx v, zero_mul]
  have hL₂_eq (w : H1Torus) : L₂ w =
      -∫ x, (φ : _ → ℝ) x * (innerSL ℝ (liftTorusVec (gradH1 w) x)) v := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]]
    have hsum_fn : (fun x ↦ (φ : _ → ℝ) x * (innerSL ℝ (liftTorusVec (gradH1 w) x)) v) =
        fun x ↦ ∑ j : Fin 3, v j * ((φ : _ → ℝ) x * liftTorus (partialDeriv j w).val x) :=
      funext fun x ↦ by
        simp only [innerSL_apply_apply, PiLp.inner_apply, Finset.mul_sum, RCLike.inner_apply,
          conj_trivial, liftTorusVec_apply, gradH1_apply, liftTorus_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint : ∫ x in K, (φ : _ → ℝ) x * (innerSL ℝ (liftTorusVec (gradH1 w) x)) v =
        ∑ j : Fin 3, v j * ∫ x in K, (φ : _ → ℝ) x * liftTorus (partialDeriv j w).val x := by
      rw [hsum_fn, integral_finsetSum Finset.univ
        (f := fun j x ↦ v j * ((φ : _ → ℝ) x * liftTorus (partialDeriv j w).val x)) fun j _ ↦
        (hφ_mem.integrable_mul
          (memLp_liftTorus_of_isBounded φ.hasCompactSupport.isBounded (Lp.memLp _))).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦
        integral_const_mul (v j) fun x ↦ (φ : _ → ℝ) x * liftTorus (partialDeriv j w).val x
    rw [hint]; simp [L₂, ContinuousLinearMap.comp_apply, PeriodicSobolev.toL2_apply, hinner_A]
  have heq := tendsto_nhds_unique
    (((L₁.continuous.tendsto u).comp (PeriodicSobolev.tendsto_freqTrunc u)).congr fun S ↦ by
      change L₁ (PeriodicSobolev.freqTrunc S u) = L₂ (PeriodicSobolev.freqTrunc S u)
      rw [hL₁_eq, hL₂_eq]; simpa only [dφ, smul_eq_mul] using
        ((hasWeakFDerivOn_freqTrunc Omega S u).hasWeakLineDerivOn
          v).integral_lineDeriv_smul_eq_neg_integral_smul φ)
    ((L₂.continuous.tendsto u).comp (PeriodicSobolev.tendsto_freqTrunc u))
  rw [hL₁_eq, hL₂_eq] at heq; simpa only [dφ, smul_eq_mul] using heq
private def liftW1pRaw {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (u : H1Torus) : TauCeti.W1p volume Omega 2 :=
  let hu := memLp_liftTorus_of_isBounded hOmega (Lp.memLp u.val)
  let hg := memLp_liftTorusVec_of_isBounded hOmega (memLp_gradH1_torus u)
  TauCeti.W1p.mk (hu.toLp (liftTorus u.val)) (hg.toLp (liftTorusVec (gradH1 u)))
    (((liftTorus_hasWeakFDerivOn Omega u).congr_ae hu.coeFn_toLp.symm).congr_ae_deriv
      (hg.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]))
private lemma liftW1pRaw_add {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (u v : H1Torus) :
    liftW1pRaw hOmega (u + v) = liftW1pRaw hOmega u + liftW1pRaw hOmega v :=
  TauCeti.W1p.ext_value <| Lp.ext <| by
    have hval (w : H1Torus) : (TauCeti.W1p.value (liftW1pRaw hOmega w) : _ → ℝ)
        =ᵐ[volume.restrict Omega] liftTorus w.val := by
      dsimp only [liftW1pRaw]; rw [TauCeti.W1p.value_mk]
      exact (memLp_liftTorus_of_isBounded hOmega (Lp.memLp w.val)).coeFn_toLp
    have hadd := ae_restrict_of_ae (μ := volume) (s := (Omega : Set _))
      (ae_liftTorus_eq (PeriodicSobolev.val_add u v ▸ Lp.coeFn_add u.val v.val))
    filter_upwards [hval (u + v), hval u, hval v,
      TauCeti.W1p.value_add_ae (liftW1pRaw hOmega u) (liftW1pRaw hOmega v), hadd] with
      x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3]; simpa [liftTorus_apply] using h5
private lemma liftW1pRaw_smul {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (c : ℝ) (u : H1Torus) : liftW1pRaw hOmega (c • u) = c • liftW1pRaw hOmega u :=
  TauCeti.W1p.ext_value <| Lp.ext <| by
    have hval (w : H1Torus) : (TauCeti.W1p.value (liftW1pRaw hOmega w) : _ → ℝ)
        =ᵐ[volume.restrict Omega] liftTorus w.val := by
      dsimp only [liftW1pRaw]; rw [TauCeti.W1p.value_mk]
      exact (memLp_liftTorus_of_isBounded hOmega (Lp.memLp w.val)).coeFn_toLp
    have hsmul := ae_restrict_of_ae (μ := volume) (s := (Omega : Set _))
      (ae_liftTorus_eq (PeriodicSobolev.val_smul c u ▸ Lp.coeFn_smul c u.val))
    filter_upwards [hval (c • u), hval u,
      TauCeti.W1p.value_smul_ae c (liftW1pRaw hOmega u), hsmul] with x h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]; simpa [liftTorus_apply] using h4
private lemma norm_liftW1pRaw_le {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (K : Finset (Fin 3 → ℤ)) (hK : (Omega : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      ⋃ k ∈ K, periodicCube (fun i ↦ 2 * Real.pi * (k i : ℝ)))
    (u : H1Torus) : ‖liftW1pRaw hOmega u‖ ≤ Real.sqrt (K.card : ℝ) * ‖u‖ := by
  have hval_sq : ‖TauCeti.W1p.value (liftW1pRaw hOmega u)‖ ^ 2 ≤
      (K.card : ℝ) * ‖PeriodicSobolev.toL2 u‖ ^ 2 := by
    dsimp only [liftW1pRaw]; rw [TauCeti.W1p.value_mk, Lp.norm_toLp, liftTorus_def]
    have h1 := eLpNorm_two_comp_toTorus_le (Lp.memLp u.val) hOmega hK
      (norm_nonneg (PeriodicSobolev.toL2 u))
      (by rw [PeriodicSobolev.toL2_apply, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)])
    simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using
      pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
  have hgrad_sq : ‖TauCeti.W1p.gradient (liftW1pRaw hOmega u)‖ ^ 2 ≤
      (K.card : ℝ) * periodicGradEnergy 3 (2 * Real.pi) u := by
    dsimp only [liftW1pRaw]; rw [TauCeti.W1p.gradient_mk, Lp.norm_toLp, liftTorusVec_def]
    have heg : eLpNorm (gradH1 u) 2 torusMeasure =
        ENNReal.ofReal (Real.sqrt (periodicGradEnergy 3 (2 * Real.pi) u)) := by
      rw [← ENNReal.ofReal_toReal (memLp_gradH1_torus u).eLpNorm_ne_top,
        ← Lp.norm_toLp (gradH1 u) (memLp_gradH1_torus u), ← Real.sqrt_sq (norm_nonneg _),
        ← Lp.integral_norm_sq_eq_norm_sq, ← integral_norm_sq_gradH1_eq u]
      exact congrArg (ENNReal.ofReal ∘ Real.sqrt) <| integral_congr_ae
        ((memLp_gradH1_torus u).coeFn_toLp.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
    have h1 := eLpNorm_two_comp_toTorus_le (memLp_gradH1_torus u) hOmega hK
      (Real.sqrt_nonneg _) heg
    simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (periodicGradEnergy_nonneg u)] using
      pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), norm_sq_one_eq_L2_add_periodicGradEnergy]; linarith
/-- Continuous linear Sobolev lift `liftW1p : H1Torus →L[ℝ] W1p volume Omega 2` on bounded open
`Omega ⊆ ℝ³`. -/
def liftW1p {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :
    H1Torus →L[ℝ] TauCeti.W1p volume Omega 2 :=
  let hKex := exists_finset_subset_iUnion_periodicCube hOmega
  LinearMap.mkContinuous {
    toFun := liftW1pRaw hOmega
    map_add' := liftW1pRaw_add hOmega
    map_smul' := liftW1pRaw_smul hOmega }
    (Real.sqrt (hKex.choose.card : ℝ)) (norm_liftW1pRaw_le hOmega hKex.choose hKex.choose_spec)
/-- The Sobolev value of `liftW1p hOmega u` equals `liftTorus u.val` a.e. on `Omega`. -/
theorem liftW1p_value_ae {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (u : H1Torus) :
    TauCeti.W1p.value (liftW1p hOmega u) =ᵐ[volume.restrict Omega] liftTorus u.val := by
  change TauCeti.W1p.value (liftW1pRaw hOmega u) =ᵐ[volume.restrict Omega] _
  dsimp only [liftW1pRaw]; rw [TauCeti.W1p.value_mk]
  exact (memLp_liftTorus_of_isBounded hOmega (Lp.memLp u.val)).coeFn_toLp
/-- The weak gradient of `liftW1p hOmega u` equals `liftTorusVec (gradH1 u)` a.e. on `Omega`. -/
theorem liftW1p_gradient_ae {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (u : H1Torus) :
    TauCeti.W1p.gradient (liftW1p hOmega u)
      =ᵐ[volume.restrict Omega] liftTorusVec (gradH1 u) := by
  change TauCeti.W1p.gradient (liftW1pRaw hOmega u) =ᵐ[volume.restrict Omega] _
  dsimp only [liftW1pRaw]; rw [TauCeti.W1p.gradient_mk]
  exact (memLp_liftTorusVec_of_isBounded hOmega (memLp_gradH1_torus u)).coeFn_toLp
/-- The `j`-th coordinate of the weak gradient of `liftW1p hOmega u` equals
`liftTorus (partialDeriv j u).val` a.e. on `Omega`. -/
theorem liftW1p_gradient_coord_ae {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (u : H1Torus)
    (j : Fin 3) :
    (fun x ↦ TauCeti.W1p.gradient (liftW1p hOmega u) x j) =ᵐ[volume.restrict Omega]
      liftTorus (partialDeriv j u).val :=
  (liftW1p_gradient_ae hOmega u).mono fun _ hx ↦ by
    dsimp only at hx ⊢; rw [hx, liftTorusVec_apply, gradH1_apply, liftTorus_apply]
/-- Restriction compatibility for `liftW1p` on nested bounded open subsets `U ≤ Omega`. -/
theorem liftW1p_restrictL {U Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : U ≤ Omega) (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (hU' : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 3)))) (u : H1Torus) :
    TauCeti.W1p.restrictL hU (liftW1p hOmega u) = liftW1p hU' u :=
  TauCeti.W1p.restrictL_eq_of_value_ae_eq hU
    (((liftW1p_value_ae hOmega u).filter_mono (ae_mono (Measure.restrict_mono hU le_rfl))).trans
      (liftW1p_value_ae hU' u).symm)
/-- Restricting `liftW1p hOmega u` to `Metric.ball x₀ r` agrees with lifting on the ball. -/
theorem liftW1p_eq_of_ball {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (hsub : (⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) ≤ Omega) (u : H1Torus) :
    TauCeti.W1p.restrictL hsub (liftW1p hOmega u) =
      liftW1p (Omega := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩) Metric.isBounded_ball u :=
  liftW1p_restrictL hsub hOmega Metric.isBounded_ball u
/-- On any ball `Metric.ball x₀ r` (`r ≤ π`), `liftW1p` is a contraction `‖liftW1p u‖ ≤ ‖u‖`. -/
theorem norm_liftW1p_ball_le (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : r ≤ Real.pi)
    (u : H1Torus) :
    ‖liftW1p (Omega := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩) Metric.isBounded_ball u‖ ≤
      ‖u‖ := by
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hval_le : ‖TauCeti.W1p.value (liftW1p (Omega := B) Metric.isBounded_ball u)‖ ≤
      ‖PeriodicSobolev.toL2 u‖ := by
    rw [Lp.norm_def, Lp.norm_def, PeriodicSobolev.toL2_apply,
      eLpNorm_congr_ae (liftW1p_value_ae (Omega := B) Metric.isBounded_ball u)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u.val)
      (eLpNorm_ball_comp_toTorus_le (Lp.memLp u.val).aestronglyMeasurable 2 x₀ hr)
  have hgrad_sq : ‖TauCeti.W1p.gradient (liftW1p (Omega := B) Metric.isBounded_ball u)‖ ^ 2 ≤
      periodicGradEnergy 3 (2 * Real.pi) u := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, integral_congr_ae
      ((liftW1p_gradient_ae (Omega := B) Metric.isBounded_ball u).mono fun _ hx ↦ by
        dsimp only at hx ⊢; rw [hx]; rfl :
        (fun x ↦ ‖TauCeti.W1p.gradient (liftW1p (Omega := B) Metric.isBounded_ball u) x‖ ^ 2)
          =ᵐ[volume.restrict B] fun x ↦ liftTorus (fun z ↦ ‖gradH1 u z‖ ^ 2) x)]
    exact (setIntegral_ball_liftTorus_le_of_nonneg (f := fun z ↦ ‖gradH1 u z‖ ^ 2)
      (by simpa only [real_inner_self_eq_norm_sq, sq] using integrable_inner_gradH1 u u)
      (fun _ ↦ sq_nonneg _) x₀ hr).trans_eq (integral_norm_sq_gradH1_eq u)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    norm_sq_one_eq_L2_add_periodicGradEnergy]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hval_le 2]

/-! ### 3. Test-Function Periodization and $W^{1,2}_0(B)$ Lift -/
private lemma setIntegral_congr_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 3) → E} {S T : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : ∀ x ∉ S, f x = 0) (hT : ∀ x ∉ T, f x = 0) : ∫ x in S, f x = ∫ x in T, f x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero hS).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero hT).symm
/-- Pointwise $2\pi\mathbb{Z}^3$-periodization `∑_{k ∈ ℤ³} φ(x + 2π k)` of `φ : ℝ³ → ℝ`. -/
def periodizeFun (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑' k : Fin 3 → ℤ, φ (x + latticeShift k)
/-- Definitional unfolding of `periodizeFun`. -/
theorem periodizeFun_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    periodizeFun φ = fun x ↦ ∑' k : Fin 3 → ℤ, φ (x + latticeShift k) := by rfl
private lemma exists_finset_periodizeFun_eq {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : HasCompactSupport φ) (y₀ : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    ∃ T : Finset (Fin 3 → ℤ), ∀ x ∈ Metric.ball y₀ ρ,
      (∀ k ∉ T, φ (x + latticeShift k) = 0) ∧
      periodizeFun φ x = ∑ k ∈ T, φ (x + latticeShift k) := by
  obtain ⟨R, hR⟩ := hφ.isBounded.subset_ball 0
  let N : ℤ := ⌈(|ρ| + ‖y₀‖ + |R| + 1) / (2 * Real.pi)⌉
  refine ⟨Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-N) N, fun x hx ↦ ?_⟩
  have hv : ∀ k ∉ Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-N) N,
      φ (x + latticeShift k) = 0 := fun k hk ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hk <|
      Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 <| abs_le.1 <| by
        have h1 : 2 * Real.pi * |(k i : ℝ)| < 2 * Real.pi * (N : ℝ) := by
          have hb := (PiLp.norm_apply_le (x + latticeShift k) i).trans_lt
            (by simpa [dist_zero_right] using hR hmem)
          have h2 := abs_add_le (x i + 2 * Real.pi * (k i : ℝ)) (-x i)
          have h3 : |x i| < ρ + ‖y₀‖ := (PiLp.norm_apply_le x i).trans_lt <|
            (sub_add_cancel x y₀ ▸ norm_add_le (x - y₀) y₀).trans_lt
              (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
          have hN : |ρ| + ‖y₀‖ + |R| + 1 ≤ 2 * Real.pi * (N : ℝ) :=
            (mul_div_cancel₀ _ twoPi_pos'.ne').symm.trans_le
              (mul_le_mul_of_nonneg_left (Int.le_ceil _) twoPi_pos'.le)
          simp only [PiLp.add_apply, latticeShift_apply, Real.norm_eq_abs] at hb
          rw [add_neg_cancel_comm, abs_mul, abs_of_pos twoPi_pos', abs_neg] at h2
          linarith [le_abs_self ρ, le_abs_self R]
        exact_mod_cast ((mul_lt_mul_iff_right₀ twoPi_pos').1 h1 : |(k i : ℝ)| < N).le
  exact ⟨hv, tsum_eq_sum hv⟩
/-- `periodizeFun φ` is smooth whenever `φ` is smooth with compact support. -/
theorem contDiff_periodizeFun {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ) :
    ContDiff ℝ (⊤ : ℕ∞) (periodizeFun φ) :=
  contDiff_iff_contDiffAt.2 fun x₀ ↦ by
    obtain ⟨T, hT⟩ := exists_finset_periodizeFun_eq hφ_cpt x₀ 1
    exact (ContDiff.sum fun _ _ ↦ hφ_diff.comp (contDiff_id.add contDiff_const)).contDiffAt
      |>.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one)
        fun x hx ↦ (hT x hx).2)
/-- `periodizeFun φ` is $2\pi\mathbb{Z}^3$-periodic. -/
theorem periodizeFun_add_latticeShift (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (n : Fin 3 → ℤ) :
    periodizeFun φ (x + latticeShift n) = periodizeFun φ x := by
  dsimp only [periodizeFun]
  rw [show (fun k : Fin 3 → ℤ ↦ φ (x + latticeShift n + latticeShift k)) =
      fun k ↦ φ (x + latticeShift (Equiv.addLeft n k)) from
    funext fun k ↦ by congr 1; ext i; simp [latticeShift_apply]; ring]
  exact (Equiv.addLeft n).tsum_eq (fun k ↦ φ (x + latticeShift k))
/-- Differentiation commutes with periodization for smooth compactly supported functions. -/
theorem fderiv_periodizeFun {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (periodizeFun φ) x v = periodizeFun (fun y ↦ fderiv ℝ φ y v) x := by
  obtain ⟨T, hT⟩ := exists_finset_periodizeFun_eq hφ_cpt x 1
  have hev : (fun y ↦ ∑ k ∈ T, φ (y + latticeShift k)) =ᶠ[𝓝 x] periodizeFun φ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x zero_lt_one) fun y hy ↦ (hT y hy).2.symm
  have hsum : HasFDerivAt (fun y ↦ ∑ k ∈ T, φ (y + latticeShift k))
      (∑ k ∈ T, fderiv ℝ φ (x + latticeShift k)) x :=
    (HasFDerivAt.fun_sum (u := T) fun k _ ↦ (((hφ_diff.differentiable (by simp)) _).hasFDerivAt
      |>.comp x ((hasFDerivAt_id x).add_const (latticeShift k))).congr_fderiv
      (by ext; simp)).congr_fderiv rfl
  rw [← hev.fderiv_eq, hsum.fderiv, sum_apply]; refine (tsum_eq_sum fun k hk ↦ ?_).symm
  have hev0 : φ =ᶠ[𝓝 (x + latticeShift k)] 0 := Filter.eventually_of_mem
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)) fun z hz ↦ by
      simpa only [sub_add_cancel, Pi.zero_apply] using (hT (z - latticeShift k)
        (by rw [Metric.mem_ball, dist_eq_norm] at hz ⊢; convert hz using 2; abel)).1 k hk
  rw [hev0.fderiv_eq]; simp
private lemma exists_periodizeCont {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ) :
    ∃ g : T3 → ℝ, Continuous g ∧ ∀ y : Fin 3 → ℝ,
      g (fun i ↦ (y i : UnitAddCircle)) = periodizeFun φ ((2 * Real.pi) • WithLp.toLp 2 y) :=
  TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
    ((contDiff_periodizeFun hφ_diff hφ_cpt).continuous.comp ((continuous_const_smul _).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous))
    (fun m y ↦ by
      rw [show (2 * Real.pi) • WithLp.toLp 2 (y + fun i ↦ (m i : ℝ)) =
          (2 * Real.pi) • WithLp.toLp 2 y + latticeShift m by ext i; simp [latticeShift_apply],
        periodizeFun_add_latticeShift])
private def periodizeCont {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ) : C(T3, ℝ) :=
  ⟨(exists_periodizeCont hφ_diff hφ_cpt).choose,
    (exists_periodizeCont hφ_diff hφ_cpt).choose_spec.1⟩
private lemma periodizeCont_toTorus {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    periodizeCont hφ_diff hφ_cpt (toTorus x) = periodizeFun φ x := by
  have hxeq : (2 * Real.pi) • WithLp.toLp 2 (fun i ↦ x i / (2 * Real.pi)) = x := by
    ext i; simp [mul_div_cancel₀ _ twoPi_pos'.ne']
  simpa only [periodizeCont, ContinuousMap.coe_mk, toTorus_def, hxeq] using
    (exists_periodizeCont hφ_diff hφ_cpt).choose_spec.2 (fun i ↦ x i / (2 * Real.pi))
private lemma memPeriodicSobolev_periodizeCont (m : ℕ) {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ) :
    MemPeriodicSobolev (2 * Real.pi) m
      (((periodizeCont hφ_diff hφ_cpt).continuous.memLp_of_hasCompactSupport
        (.of_compactSpace _)).toLp (periodizeCont hφ_diff hφ_cpt : T3 → ℝ)) := by
  let f := periodizeCont hφ_diff hφ_cpt
  have hmem : MemLp (f : T3 → ℝ) 2 torusMeasure :=
    f.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hcd : ContDiff ℝ (⊤ : ℕ∞)
      fun y : Fin 3 → ℝ ↦ ((f fun i ↦ (y i : UnitAddCircle) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((funext fun y ↦
      (exists_periodizeCont hφ_diff hφ_cpt).choose_spec.2 y :
        (fun y : Fin 3 → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) = _) ▸
      (contDiff_periodizeFun hφ_diff hφ_cpt).comp ((2 * Real.pi) •
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap).contDiff)
  obtain ⟨C, hC⟩ := TauCeti.UnitAddTorus.exists_pow_mul_norm_mFourierCoeff_le
    (f := fun z : T3 ↦ (f z : ℂ)) (k := m + 2) (hcd.of_le (WithTop.coe_le_coe.mpr le_top))
  rw [memPeriodicSobolev_iff]
  refine Summable.of_norm_bounded_eventually
    ((PaperLib.UnitAddTorus.summable_inv_one_add_periodicFreqSq_pow (d := 3) (m := 2)
      (by norm_num) twoPi_pos').mul_left ((4 : ℝ) ^ (m + 2) * C ^ 2)) ?_
  filter_upwards [(Set.finite_singleton (0 : Fin 3 → ℤ)).compl_mem_cofinite] with k hk
  have hnorm_ge1 : (1 : ℝ) ≤ ‖k‖ := let ⟨i, hi⟩ := not_forall.1 fun h ↦ hk (funext h)
    (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(k i : ℝ)|).trans (norm_le_pi_norm k i)
  have hfreq_le : periodicFreqSq (2 * Real.pi) k ≤ 3 * ‖k‖ ^ 2 := by
    rw [periodicFreqSq_def]
    calc ∑ i : Fin 3, (2 * Real.pi * (k i : ℝ) / (2 * Real.pi)) ^ 2
        = ∑ i : Fin 3, |(k i : ℝ)| ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_cancel_left₀ _ twoPi_pos'.ne', sq_abs]
      _ ≤ ∑ _i : Fin 3, ‖k‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm k i) 2
      _ = 3 * ‖k‖ ^ 2 := by simp
  have hpow_le : (1 + periodicFreqSq (2 * Real.pi) k) ^ (m + 2) ≤
      (4 : ℝ) ^ (m + 2) * (‖k‖ ^ (m + 2)) ^ 2 := by
    have hk2 : 1 ≤ ‖k‖ ^ 2 := one_le_pow₀ hnorm_ge1 (n := 2)
    have hbase : 1 + periodicFreqSq (2 * Real.pi) k ≤ 4 * ‖k‖ ^ 2 := by linarith
    exact (pow_le_pow_left₀ (by linarith [periodicFreqSq_nonneg (2 * Real.pi) k])
      hbase (m + 2)).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm 2 (m + 2), pow_mul])
  have hcoe := (ae_periodicBoxMeasure_iff twoPi_pos').1 hmem.coeFn_toLp
  have hcoeff_sq : torusCosCoeff (hmem.toLp (f : T3 → ℝ) : T3 → ℝ) k ^ 2 +
      torusSinCoeff (hmem.toLp (f : T3 → ℝ) : T3 → ℝ) k ^ 2 =
      ‖mFourierCoeff (fun z : T3 ↦ (f z : ℂ)) k‖ ^ 2 := by
    rw [torusCosCoeff_congr_ae hcoe, torusSinCoeff_congr_ae hcoe, complex_mFourierCoeff_ofReal f
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) k, Complex.sq_norm,
      Complex.normSq_apply]; simp [sq]
  have hw2 := one_add_periodicFreqSq_pow_pos (2 * Real.pi) 2 k
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (one_add_periodicFreqSq_pow_pos _ m k).le
    (by positivity)), hcoeff_sq, mul_comm ((4 : ℝ) ^ (m + 2) * C ^ 2), show
      (1 + periodicFreqSq (2 * Real.pi) k) ^ m * ‖mFourierCoeff (fun z : T3 ↦ (f z : ℂ)) k‖ ^ 2 =
      ((1 + periodicFreqSq (2 * Real.pi) k) ^ 2)⁻¹ * ((1 + periodicFreqSq (2 * Real.pi) k) ^
        (m + 2) * ‖mFourierCoeff (fun z : T3 ↦ (f z : ℂ)) k‖ ^ 2) by
      rw [add_comm m 2, pow_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hw2.ne', one_mul]]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)).trans <|
    (by ring : (4 : ℝ) ^ (m + 2) * (‖k‖ ^ (m + 2)) ^ 2 * _ =
      (4 : ℝ) ^ (m + 2) * (‖k‖ ^ (m + 2) * ‖mFourierCoeff (fun z : T3 ↦ (f z : ℂ)) k‖) ^ 2)
    |>.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hC k) 2)
      (by positivity))) (inv_nonneg.2 hw2.le)
private def periodizeContDiff (m : ℕ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ) : HmTorus m :=
  ⟨((periodizeCont hφ_diff hφ_cpt).continuous.memLp_of_hasCompactSupport
      (.of_compactSpace _)).toLp (periodizeCont hφ_diff hφ_cpt : T3 → ℝ),
    memPeriodicSobolev_periodizeCont m hφ_diff hφ_cpt⟩
private lemma liftTorus_periodizeContDiff_ae (m : ℕ) {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ) :
    liftTorus (periodizeContDiff m φ hφ_diff hφ_cpt).val =ᵐ[volume] periodizeFun φ :=
  (ae_liftTorus ((periodizeCont hφ_diff hφ_cpt).continuous.memLp_of_hasCompactSupport
    (.of_compactSpace _)).coeFn_toLp).mono fun _ hx ↦ hx.trans (periodizeCont_toTorus _ _ _)
/-- Periodization of a test function `φ : 𝓓(Omega, ℝ)` into `HmTorus m`. -/
def periodizeTestFuncHm {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (m : ℕ) (φ : 𝓓(Omega, ℝ)) : HmTorus m := periodizeContDiff m φ φ.contDiff φ.hasCompactSupport
/-- Periodization of a test function `φ : 𝓓(Omega, ℝ)` into `H1Torus`. -/
def periodizeTestFunc {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (φ : 𝓓(Omega, ℝ)) : H1Torus := periodizeTestFuncHm 1 φ
private lemma periodizeTestFunc_val_ae {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (m : ℕ) (φ : 𝓓(Omega, ℝ)) :
    ((periodizeTestFuncHm m φ).val : T3 → ℝ) =ᵐ[torusMeasure]
      periodizeCont φ.contDiff φ.hasCompactSupport :=
  ((periodizeCont φ.contDiff φ.hasCompactSupport).continuous.memLp_of_hasCompactSupport
    (.of_compactSpace _)).coeFn_toLp
/-- `liftTorus (periodizeTestFunc φ).val` agrees `volume`-a.e. with `periodizeFun φ`. -/
theorem liftTorus_periodizeTestFunc_ae {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (φ : 𝓓(Omega, ℝ)) : liftTorus (periodizeTestFunc φ).val =ᵐ[volume] periodizeFun (φ : _ → ℝ) :=
  liftTorus_periodizeContDiff_ae 1 φ.contDiff φ.hasCompactSupport
private lemma toTorus_surjective (z : T3) : ∃ x : EuclideanSpace ℝ (Fin 3), toTorus x = z := by
  obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  exact ⟨(2 * Real.pi) • WithLp.toLp 2 y, funext fun i ↦ by simp [toTorus_apply, mul_comm]⟩
private def periodizeTestFuncₗ {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} :
    𝓓(Omega, ℝ) →ₗ[ℝ] H1Torus where
  toFun := periodizeTestFunc
  map_add' φ ψ := PeriodicSobolev.ext <| Lp.ext <| by
    filter_upwards [periodizeTestFunc_val_ae 1 (φ + ψ), periodizeTestFunc_val_ae 1 φ,
      periodizeTestFunc_val_ae 1 ψ,
      Lp.coeFn_add (periodizeTestFunc φ).val (periodizeTestFunc ψ).val] with z h1 h2 h3 hp
    obtain ⟨x, rfl⟩ := toTorus_surjective z
    obtain ⟨T₁, h₁⟩ := exists_finset_periodizeFun_eq φ.hasCompactSupport x 1
    obtain ⟨T₂, h₂⟩ := exists_finset_periodizeFun_eq ψ.hasCompactSupport x 1
    have hT₁ := (h₁ x (Metric.mem_ball_self zero_lt_one)).1
    have hT₂ := (h₂ x (Metric.mem_ball_self zero_lt_one)).1
    rw [PeriodicSobolev.val_add, hp, Pi.add_apply]; change ((periodizeTestFuncHm 1 (φ + ψ)).val :
      T3 → ℝ) (toTorus x) = ((periodizeTestFuncHm 1 φ).val : T3 → ℝ) (toTorus x) +
      ((periodizeTestFuncHm 1 ψ).val : T3 → ℝ) (toTorus x)
    rw [h1, h2, h3, periodizeCont_toTorus, periodizeCont_toTorus, periodizeCont_toTorus,
      periodizeFun_def, periodizeFun_def, periodizeFun_def]
    simp_rw [FunLike.coe_add, Pi.add_apply]
    rw [tsum_eq_sum (s := T₁ ∪ T₂) fun k hk ↦ by
          simp only [Finset.mem_union, not_or] at hk; rw [hT₁ k hk.1, hT₂ k hk.2, add_zero],
      tsum_eq_sum (s := T₁ ∪ T₂) fun k hk ↦ hT₁ k (hk <| Finset.mem_union_left _ ·),
      tsum_eq_sum (s := T₁ ∪ T₂) fun k hk ↦ hT₂ k (hk <| Finset.mem_union_right _ ·),
      Finset.sum_add_distrib]
  map_smul' c φ := PeriodicSobolev.ext <| Lp.ext <| by
    filter_upwards [periodizeTestFunc_val_ae 1 (c • φ), periodizeTestFunc_val_ae 1 φ,
      Lp.coeFn_smul c (periodizeTestFunc φ).val] with z h1 h2 hp
    obtain ⟨x, rfl⟩ := toTorus_surjective z
    rw [PeriodicSobolev.val_smul, RingHom.id_apply, hp, Pi.smul_apply, smul_eq_mul]
    change ((periodizeTestFuncHm 1 (c • φ)).val : T3 → ℝ) (toTorus x) =
      c * ((periodizeTestFuncHm 1 φ).val : T3 → ℝ) (toTorus x)
    rw [h1, h2, periodizeCont_toTorus, periodizeCont_toTorus, periodizeFun_def, periodizeFun_def]
    simpa [smul_eq_mul] using
      tsum_mul_left (a := c) (f := fun k : Fin 3 → ℤ ↦ (φ : _ → ℝ) (x + latticeShift k))
/-- Spectral derivative `partialDeriv j (periodizeTestFunc φ)` equals
`periodizeTestFuncHm 0 ∂_j φ`. -/
theorem partialDeriv_periodizeTestFunc_eq
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (j : Fin 3) (φ : 𝓓(Omega, ℝ)) :
    partialDeriv j (periodizeTestFunc φ) = periodizeTestFuncHm 0
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) φ) := by
  let ψ : 𝓓(Omega, ℝ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) φ
  let f : T3 → ℂ := fun z ↦ (periodizeCont φ.contDiff φ.hasCompactSupport z : ℂ)
  let g : T3 → ℂ := fun z ↦ (periodizeCont ψ.contDiff ψ.hasCompactSupport z : ℂ)
  let w : Fin 3 → ℝ := (2 * Real.pi)⁻¹ • (Pi.single j (1 : ℝ) : Fin 3 → ℝ)
  have hfg (z : T3) :
      HasDerivAt (fun t : ℝ ↦ f (z + fun i ↦ ((t * w i : ℝ) : UnitAddCircle))) (g z) 0 := by
    obtain ⟨x, rfl⟩ := toTorus_surjective z
    have hshift (t : ℝ) : (toTorus x + fun i ↦ ((t * w i : ℝ) : UnitAddCircle)) =
        toTorus (x + t • EuclideanSpace.single j (1 : ℝ)) := by
      rw [toTorus_add, toTorus_smul_single]; congr 1; funext i
      by_cases hi : i = j <;> simp [w, hi, mul_comm, div_eq_inv_mul]
    have hψ_eq : periodizeFun (ψ : _ → ℝ) x =
        fderiv ℝ (periodizeFun (φ : _ → ℝ)) x (EuclideanSpace.single j (1 : ℝ)) := by
      rw [fderiv_periodizeFun φ.contDiff φ.hasCompactSupport]
      exact tsum_congr fun _ ↦ by rw [TestFunction.lineDerivCLM_apply_of_le le_top,
        ((φ.contDiff.differentiable (by simp)) _).lineDeriv_eq_fderiv]
    rw [show (fun t : ℝ ↦ f (toTorus x + fun i ↦ ((t * w i : ℝ) : UnitAddCircle))) =
        fun t ↦ (periodizeFun (φ : _ → ℝ) (x + t • EuclideanSpace.single j (1 : ℝ)) : ℂ) from
        funext fun t ↦ by dsimp only [f]; rw [hshift t, periodizeCont_toTorus],
      show g (toTorus x) = (periodizeFun (ψ : _ → ℝ) x : ℂ) from by
        dsimp only [g]; rw [periodizeCont_toTorus]]
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
    have hder : HasDerivAt (fun t : ℝ ↦ periodizeFun (φ : _ → ℝ)
        (x + t • EuclideanSpace.single j (1 : ℝ))) (periodizeFun (ψ : _ → ℝ) x) 0 := by
      rw [hψ_eq]
      exact (((contDiff_periodizeFun φ.contDiff φ.hasCompactSupport).differentiable (by simp)
        (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.congr_fderiv
        (by rw [zero_smul, add_zero])).comp_hasDerivAt 0 hlin
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hder
  have hm := TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt
    (by fun_prop : Continuous f) (by fun_prop : Continuous g) hfg
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast twoPi_pos'.ne'
  have hm_eq (k : Fin 3 → ℤ) :
      ((torusCosCoeff (periodizeCont ψ.contDiff ψ.hasCompactSupport : T3 → ℝ) k : ℝ) : ℂ) +
        ((torusSinCoeff (periodizeCont ψ.contDiff ψ.hasCompactSupport : T3 → ℝ) k : ℝ) : ℂ) * I =
      ((k j : ℂ) * I) * (((torusCosCoeff (periodizeCont φ.contDiff φ.hasCompactSupport : T3 → ℝ)
        k : ℝ) : ℂ) + ((torusSinCoeff (periodizeCont φ.contDiff φ.hasCompactSupport : T3 → ℝ)
        k : ℝ) : ℂ) * I) := by
    have hmk := hm k
    have hsum_w : (∑ i : Fin 3, (k i : ℂ) * (w i : ℂ)) = (k j : ℂ) * ((2 * Real.pi : ℂ)⁻¹) := by
      rw [Finset.sum_eq_single j (fun _ _ hi ↦ by simp [w, hi])
        (fun h ↦ absurd (Finset.mem_univ j) h)]; simp [w]
    rwa [show (2 * ↑Real.pi * I * ∑ i : Fin 3, (k i : ℂ) * (w i : ℂ)) = (k j : ℂ) * I by
        rw [hsum_w]; field_simp [hpi], smul_eq_mul,
      complex_mFourierCoeff_ofReal _ ((periodizeCont φ.contDiff
        φ.hasCompactSupport).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) k,
      complex_mFourierCoeff_ofReal _ ((periodizeCont ψ.contDiff
        ψ.hasCompactSupport).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) k]
      at hmk
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic twoPi_pos' (fun k ↦ ?_) fun k ↦ ?_
  · have hre := congrArg Complex.re (hm_eq k); simp at hre
    rw [torusCosCoeff_partialDeriv, show (periodizeTestFunc φ).val =
        (periodizeTestFuncHm 1 φ).val from rfl, torusCosCoeff_congr_ae
      ((ae_periodicBoxMeasure_iff twoPi_pos').1 (periodizeTestFunc_val_ae 0 ψ)),
      torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff twoPi_pos').1
        (periodizeTestFunc_val_ae 1 φ))]; linarith
  · have him := congrArg Complex.im (hm_eq k); simp at him
    rw [torusSinCoeff_partialDeriv, show (periodizeTestFunc φ).val =
        (periodizeTestFuncHm 1 φ).val from rfl, torusSinCoeff_congr_ae
      ((ae_periodicBoxMeasure_iff twoPi_pos').1 (periodizeTestFunc_val_ae 0 ψ)),
      torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff twoPi_pos').1
        (periodizeTestFunc_val_ae 1 φ))]; linarith
/-- On `periodicCube (x₀ - π)`, `periodizeFun φ = φ` if `tsupport φ ⊆ ball x₀ r`, `r ≤ π`. -/
theorem periodizeFun_eq_of_subset_ball {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : r ≤ Real.pi)
    (hsupp : tsupport φ ⊆ Metric.ball x₀ r)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ periodicCube (fun i ↦ x₀ i - Real.pi)) :
    periodizeFun φ x = φ x := by
  dsimp only [periodizeFun]; rw [tsum_eq_single (0 : Fin 3 → ℤ) fun k hk ↦ ?_]
  · rw [show latticeShift 0 = 0 by ext i; simp, add_zero]
  · refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hk ?_
    have hb := Metric.mem_ball.1 (hsupp hmem); rw [dist_eq_norm] at hb
    ext i; by_contra hki
    have hki' : k i ≠ 0 := by simpa only [Pi.zero_apply] using hki
    have hxi := Set.mem_Ioc.1 (hx i)
    have hcoord : |x i + 2 * Real.pi * (k i : ℝ) - x₀ i| < r := by
      simpa only [PiLp.sub_apply, PiLp.add_apply, latticeShift_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (x + latticeShift k - x₀) i).trans_lt hb
    rcases le_or_gt (k i) (-1) with hle | _
    · have : (k i : ℝ) ≤ -1 := by exact_mod_cast hle
      nlinarith [twoPi_pos', hxi.2, (abs_lt.1 hcoord).1]
    · have : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k i)
      nlinarith [twoPi_pos', hxi.1, (abs_lt.1 hcoord).2]
/-- `liftTorus (periodizeTestFunc φ).val = φ` a.e. on `periodicCube (x₀ - π)` when `r ≤ π`. -/
theorem liftTorus_periodizeTestFunc_eq_on_cube
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (φ : 𝓓(Omega, ℝ))
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : r ≤ Real.pi)
    (hsupp : tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℝ) ⊆ Metric.ball x₀ r) :
    liftTorus (periodizeTestFunc φ).val
      =ᵐ[volume.restrict (periodicCube (fun i ↦ x₀ i - Real.pi))]
      (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :=
  ((ae_restrict_of_ae (liftTorus_periodizeTestFunc_ae φ)).and
    (ae_restrict_mem (periodicCube_measurableSet (fun i ↦ x₀ i - Real.pi)))).mono
    fun _ ⟨hx, hxc⟩ ↦ hx.trans (periodizeFun_eq_of_subset_ball hr hsupp hxc)
/-- `liftTorusVec (gradH1 (periodizeTestFunc φ)) = ∇ φ` a.e. on `periodicCube (x₀ - π)`. -/
theorem liftTorusVec_gradH1_periodizeTestFunc_eq_on_cube
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (φ : 𝓓(Omega, ℝ))
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : r ≤ Real.pi)
    (hsupp : tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℝ) ⊆ Metric.ball x₀ r) :
    liftTorusVec (gradH1 (periodizeTestFunc φ))
      =ᵐ[volume.restrict (periodicCube (fun i ↦ x₀ i - Real.pi))]
      ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  rw [← volume_restrict_openPeriodicCube]
  have hj (j : Fin 3) : (fun x ↦ liftTorusVec (gradH1 (periodizeTestFunc φ)) x j)
      =ᵐ[volume.restrict (openPeriodicCube (fun i ↦ x₀ i - Real.pi))]
      fun x ↦ fderiv ℝ (φ : _ → ℝ) x (EuclideanSpace.single j (1 : ℝ)) := by
    let ψ : 𝓓(Omega, ℝ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) φ
    filter_upwards [ae_restrict_of_ae (liftTorus_periodizeContDiff_ae 0 ψ.contDiff
        ψ.hasCompactSupport),
      ae_restrict_mem (openPeriodicCube_isOpen (fun i ↦ x₀ i - Real.pi)).measurableSet]
      with x hxj hxo
    have hfd : fderiv ℝ (periodizeFun (φ : _ → ℝ)) x = fderiv ℝ (φ : _ → ℝ) x :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
        ((openPeriodicCube_isOpen (fun i ↦ x₀ i - Real.pi)).mem_nhds hxo)
        fun _ hy ↦ periodizeFun_eq_of_subset_ball hr hsupp fun i ↦ ⟨(hy i).1, (hy i).2.le⟩)
    rw [liftTorusVec_apply, gradH1_apply, partialDeriv_periodizeTestFunc_eq j φ]
    change liftTorus (periodizeContDiff 0 ψ ψ.contDiff ψ.hasCompactSupport).val x = _
    rw [hxj, show periodizeFun (ψ : _ → ℝ) x =
        periodizeFun (fun y ↦ fderiv ℝ (φ : _ → ℝ) y (EuclideanSpace.single j (1 : ℝ))) x from
      tsum_congr fun _ ↦ by rw [TestFunction.lineDerivCLM_apply_of_le le_top,
        ((φ.contDiff.differentiable (by simp)) _).lineDeriv_eq_fderiv],
      ← fderiv_periodizeFun φ.contDiff φ.hasCompactSupport, hfd]
  filter_upwards [ae_all_iff.2 hj] with x hx; ext j
  rw [show (∇ (φ : _ → ℝ) x) j = ⟪∇ (φ : _ → ℝ) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ by
      rw [PiLp.inner_apply]; simp [EuclideanSpace.single],
    gradient, InnerProductSpace.toDual_symm_apply, hx j]
/-- Integral pairing of `f : L2Torus` with `periodizeTestFunc φ` equals ball integral of
`liftTorus f * φ`. -/
theorem integral_mul_periodizeTestFunc
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (f : L2Torus)
    (φ : 𝓓(Omega, ℝ)) {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : r ≤ Real.pi)
    (hsupp : tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℝ) ⊆ Metric.ball x₀ r) :
    ∫ z : T3, f z * (periodizeTestFunc φ).val z ∂torusMeasure =
      ∫ x in Metric.ball x₀ r, liftTorus f x * φ x :=
  (setIntegral_cube_eq_torusMeasure (f := fun z ↦ f z * (periodizeTestFunc φ).val z)
    ((Lp.memLp f).aestronglyMeasurable.mul (Lp.memLp _).aestronglyMeasurable) _).symm.trans <|
    (integral_congr_ae ((liftTorus_periodizeTestFunc_eq_on_cube φ hr hsupp).mono fun _ hx ↦ by
      rw [← liftTorus_apply (periodizeTestFunc φ).val, ← liftTorus_apply f.val, hx])).trans <|
      setIntegral_congr_support
        (fun _ hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦
          hx (ball_subset_periodicCube x₀ hr (hsupp h)), mul_zero])
        (fun _ hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h), mul_zero])
/-- Pairing of `g` (`MemLp g 2`) with `gradH1 (periodizeTestFunc φ)` over `T3` and `ball x₀ r`. -/
theorem integral_inner_gradH1_periodizeTestFunc
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {g : T3 → EuclideanSpace ℝ (Fin 3)} (hg : MemLp g 2 torusMeasure)
    (φ : 𝓓(Omega, ℝ)) {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : r ≤ Real.pi)
    (hsupp : tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℝ) ⊆ Metric.ball x₀ r) :
    ∫ z : T3, ⟪g z, gradH1 (periodizeTestFunc φ) z⟫_ℝ ∂torusMeasure =
      ∫ x in Metric.ball x₀ r, ⟪liftTorusVec g x, ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ :=
  (setIntegral_cube_eq_torusMeasure (f := fun z ↦ ⟪g z, gradH1 (periodizeTestFunc φ) z⟫_ℝ)
    (hg.aestronglyMeasurable.inner (aestronglyMeasurable_gradH1 _)) _).symm.trans <|
    (integral_congr_ae ((liftTorusVec_gradH1_periodizeTestFunc_eq_on_cube φ hr hsupp).mono
      fun _ hx ↦ by rw [← liftTorusVec_apply (gradH1 (periodizeTestFunc φ)),
        ← liftTorusVec_apply g, hx])).trans <| setIntegral_congr_support
      (fun _ hx ↦ by rw [TauCeti.gradient_of_notMem_tsupport fun h ↦
        hx (ball_subset_periodicCube x₀ hr (hsupp h)), inner_zero_right])
      (fun _ hx ↦ by rw [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hsupp h),
        inner_zero_right])
/-- `periodizeTestFunc` preserves the $H^1$ norm of test functions supported in `ball x₀ r`. -/
theorem norm_periodizeTestFunc_eq {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r) (hr : r ≤ Real.pi)
    (φ : 𝓓(B, ℝ)) :
    ‖periodizeTestFunc φ‖ = ‖TauCeti.W1p.ofTestFunctionₗ volume B 2 φ‖ := by
  have hsupp := φ.tsupport_subset.trans hB
  have hres : ae (volume.restrict (Metric.ball x₀ r)) ≤
      ae (volume.restrict (periodicCube fun i ↦ x₀ i - Real.pi)) :=
    ae_mono (Measure.restrict_mono (ball_subset_periodicCube x₀ hr) le_rfl)
  have hval_sq : ‖PeriodicSobolev.toL2 (periodizeTestFunc φ)‖ ^ 2 =
      ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      PeriodicSobolev.toL2_apply, show (fun z : T3 ↦ ‖(periodizeTestFunc φ).val z‖ ^ 2) =
        fun z ↦ (periodizeTestFunc φ).val z * (periodizeTestFunc φ).val z from
        funext fun _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq],
      integral_mul_periodizeTestFunc (periodizeTestFunc φ).val φ hr hsupp]
    have h1 : (fun x ↦ (liftTorus (periodizeTestFunc φ).val x : ℝ) * φ x)
        =ᵐ[volume.restrict (Metric.ball x₀ r)] fun x ↦ φ x * φ x :=
      ((liftTorus_periodizeTestFunc_eq_on_cube φ hr hsupp).filter_mono hres).mono
        fun _ hx ↦ by dsimp only; rw [hx]
    have h2 : (fun x ↦ ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) x‖ ^ 2)
        =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))] fun x ↦ φ x * φ x :=
      (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).mono fun x hx ↦ by
        dsimp only; rw [hx, Real.norm_eq_abs, sq_abs, sq]
    exact (integral_congr_ae h1).trans <| (setIntegral_congr_support
      (fun _ hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h), mul_zero])
      (fun _ hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h),
        mul_zero])).trans (integral_congr_ae h2).symm
  have hgrad_sq : periodicGradEnergy 3 (2 * Real.pi) (periodizeTestFunc φ) =
      ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ)‖ ^ 2 := by
    rw [← integral_norm_sq_gradH1_eq, ← Lp.integral_norm_sq_eq_norm_sq,
      show (fun z : T3 ↦ ‖gradH1 (periodizeTestFunc φ) z‖ ^ 2) =
        fun z ↦ ⟪gradH1 (periodizeTestFunc φ) z, gradH1 (periodizeTestFunc φ) z⟫_ℝ from
        funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm,
      integral_inner_gradH1_periodizeTestFunc (memLp_gradH1_torus _) φ hr hsupp,
      TauCeti.W1p.gradient_ofTestFunctionₗ]
    have h1 : (fun x ↦ ⟪liftTorusVec (gradH1 (periodizeTestFunc φ)) x,
          ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ)
        =ᵐ[volume.restrict (Metric.ball x₀ r)] fun x ↦ ‖∇ (φ : _ → ℝ) x‖ ^ 2 :=
      ((liftTorusVec_gradH1_periodizeTestFunc_eq_on_cube φ hr hsupp).filter_mono hres).mono
        fun _ hx ↦ by dsimp only; rw [hx, real_inner_self_eq_norm_sq]
    have h2 : (fun x ↦ ‖TauCeti.gradientTestFunctionLp (mu := volume) (Omega := B) 2 φ x‖ ^ 2)
        =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 3)))] fun x ↦ ‖∇ (φ : _ → ℝ) x‖ ^ 2 :=
      (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) 2 φ).mono
        fun _ hx ↦ by simp [hx]
    exact (integral_congr_ae h1).trans <| (setIntegral_congr_support
      (fun _ hx ↦ by rw [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (hsupp h),
        norm_zero, zero_pow two_ne_zero])
      (fun _ hx ↦ by rw [TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h),
        norm_zero, zero_pow two_ne_zero])).trans (integral_congr_ae h2).symm
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_one_eq_L2_add_periodicGradEnergy,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval_sq, hgrad_sq]
private def w1p0TestIncl (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :
    𝓓(B, ℝ) →ₗ[ℝ] TauCeti.W1p0 volume B 2 where
  toFun φ := ⟨TauCeti.W1p.ofTestFunctionₗ volume B 2 φ,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  map_add' φ ψ := Subtype.ext (map_add (TauCeti.W1p.ofTestFunctionₗ volume B 2) φ ψ)
  map_smul' c φ := Subtype.ext (map_smul (TauCeti.W1p.ofTestFunctionₗ volume B 2) c φ)
private lemma denseRange_w1p0TestIncl (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :
    DenseRange (w1p0TestIncl B) := by
  rw [Metric.denseRange_iff]; intro u ε hε
  obtain ⟨_, ⟨φ, rfl⟩, hv⟩ := Metric.mem_closure_iff.1
    ((TauCeti.coe_w1p0Submodule (mu := (volume : Measure _)) (Omega := B) (p := 2) ▸ u.2 :
      (u : TauCeti.W1p volume B 2) ∈
        closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume B 2)))) ε hε
  exact ⟨φ, by simpa [w1p0TestIncl, Subtype.dist_eq] using hv⟩
section
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
private def periodizeW1p0Iso {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r) (hr : r ≤ Real.pi) :
    TauCeti.W1p0 volume B 2 →ₗᵢ[ℝ] H1Torus :=
  LinearMap.extendOfIsometry (Eₗ := TauCeti.W1p0 volume B 2) (periodizeTestFuncₗ (Omega := B))
    (e := w1p0TestIncl B) (denseRange_w1p0TestIncl B) (fun φ ↦ norm_periodizeTestFunc_eq hB hr φ)
/-- Continuous linear periodization `W^{1,2}_0(B) →L[ℝ] H¹(𝕋³)` for `B ⊆ ball x₀ r`, `r ≤ π`. -/
def periodizeW1p0 {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r) (hr : r ≤ Real.pi) :
    TauCeti.W1p0 volume B 2 →L[ℝ] H1Torus := (periodizeW1p0Iso hB hr).toContinuousLinearMap
/-- `periodizeW1p0` extends `periodizeTestFunc` on test functions. -/
@[simp] theorem periodizeW1p0_ofTestFunction
    {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r) (hr : r ≤ Real.pi)
    (φ : 𝓓(B, ℝ)) :
    periodizeW1p0 hB hr ⟨TauCeti.W1p.ofTestFunctionₗ volume B 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ = periodizeTestFunc φ :=
  LinearMap.extendOfIsometry_eq (Eₗ := TauCeti.W1p0 volume B 2) (periodizeTestFuncₗ (Omega := B))
    (e := w1p0TestIncl B) (denseRange_w1p0TestIncl B)
    (fun φ ↦ norm_periodizeTestFunc_eq hB hr φ) φ
/-- `periodizeW1p0` preserves the Hilbert norm: `‖periodizeW1p0 hB hr v‖ = ‖v‖`. -/
theorem norm_periodizeW1p0 {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r) (hr : r ≤ Real.pi)
    (v : TauCeti.W1p0 volume B 2) : ‖periodizeW1p0 hB hr v‖ = ‖v‖ :=
  (periodizeW1p0Iso hB hr).norm_map v
end
/-- Canonical fluctuation projection from `H1Torus` onto `ZeroMeanH1Dot`. -/
def h1ToZeroMean : H1Torus →L[ℝ] ZeroMeanH1Dot :=
  LinearMap.mkContinuous {
    toFun := fun u ↦
      ⟨periodicFluctProj 3 (2 * Real.pi) 1 u, isPeriodicZeroMean_periodicFluctProj u⟩
    map_add' := fun u v ↦ ZeroMeanH1Dot.ext (map_add _ u v)
    map_smul' := fun c u ↦ ZeroMeanH1Dot.ext (map_smul _ c u) } 1 fun u ↦ by
    rw [one_mul]; exact (ZeroMeanH1Dot.norm_le_toH1 _).trans (norm_periodicFluctProj_le u)
/-- The underlying `H1Torus` element of `h1ToZeroMean u` is `periodicFluctProj 3 (2π) 1 u`. -/
theorem h1ToZeroMean_toH1 (u : H1Torus) :
    (h1ToZeroMean u).toH1 = periodicFluctProj 3 (2 * Real.pi) 1 u := by rfl
/-- Spectral partial derivatives are unaffected by `h1ToZeroMean`. -/
@[simp] theorem partialDeriv_h1ToZeroMean (j : Fin 3) (u : H1Torus) :
    partialDeriv j (h1ToZeroMean u).toH1 = partialDeriv j u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic twoPi_pos' (fun k ↦ ?_) fun k ↦ ?_
  · rw [torusCosCoeff_partialDeriv, torusCosCoeff_partialDeriv, h1ToZeroMean_toH1,
      torusSinCoeff_periodicFluctProj]; by_cases hk : k = 0 <;> simp [hk]
  · rw [torusSinCoeff_partialDeriv, torusSinCoeff_partialDeriv, h1ToZeroMean_toH1,
      torusCosCoeff_periodicFluctProj]; by_cases hk : k = 0 <;> simp [hk]
/-- Pointwise gradients are preserved identically by `h1ToZeroMean`. -/
@[simp] theorem gradH1_h1ToZeroMean (u : H1Torus) : gradH1 (h1ToZeroMean u).toH1 = gradH1 u := by
  ext z j; rw [gradH1_apply, gradH1_apply, partialDeriv_h1ToZeroMean]
/-- Periodization of a test function into the zero-mean space `ZeroMeanH1Dot`. -/
def periodizeZeroMean {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (φ : 𝓓(Omega, ℝ)) : ZeroMeanH1Dot := h1ToZeroMean (periodizeTestFunc φ)
/-- Continuous linear periodization `W^{1,2}_0(B) →L[ℝ] ZeroMeanH1Dot` for `B ⊆ ball x₀ r`. -/
def periodizeW1p0ZeroMean {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r) (hr : r ≤ Real.pi) :
    TauCeti.W1p0 volume B 2 →L[ℝ] ZeroMeanH1Dot := h1ToZeroMean.comp (periodizeW1p0 hB hr)
/-- Gradient identity for `periodizeW1p0ZeroMean`. -/
@[simp] theorem gradH1_periodizeW1p0ZeroMean
    {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r) (hr : r ≤ Real.pi)
    (v : TauCeti.W1p0 volume B 2) :
    gradH1 (periodizeW1p0ZeroMean hB hr v).toH1 = gradH1 (periodizeW1p0 hB hr v) :=
  gradH1_h1ToZeroMean _
section
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
private lemma w1p0_extendByZero_ae_eq {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r) (hr : r ≤ Real.pi)
    {L : H1Torus →L[ℝ] L2Torus}
    {T : TauCeti.W1p0 volume B 2 →L[ℝ] Lp ℝ 2 (volume.restrict (B : Set _))}
    {g : H1Torus → EuclideanSpace ℝ (Fin 3) → ℝ}
    {h : TauCeti.W1p0 volume B 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hL : ∀ u, liftTorus (L u : T3 → ℝ) = g u) (hT : ∀ w, (T w : _ → ℝ) =ᵐ[volume.restrict B] h w)
    (htest : ∀ φ : 𝓓(B, ℝ), g (periodizeTestFunc φ)
      =ᵐ[volume.restrict (periodicCube fun i ↦ x₀ i - Real.pi)]
      (B : Set (EuclideanSpace ℝ (Fin 3))).indicator (h (w1p0TestIncl B φ)))
    (v : TauCeti.W1p0 volume B 2) :
    g (periodizeW1p0 hB hr v) =ᵐ[volume.restrict (periodicCube fun i ↦ x₀ i - Real.pi)]
      (B : Set (EuclideanSpace ℝ (Fin 3))).indicator (h v) := by
  let Q := periodicCube (fun i ↦ x₀ i - Real.pi)
  have hQ_bd := isBounded_periodicCube (fun i ↦ x₀ i - Real.pi)
  have hBQ : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Q := hB.trans (ball_subset_periodicCube x₀ hr)
  let F₁ : TauCeti.W1p0 volume B 2 →L[ℝ] Lp ℝ 2 (volume.restrict Q) :=
    (liftL2On hQ_bd).comp (L.comp (periodizeW1p0 hB hr))
  let F₂ : TauCeti.W1p0 volume B 2 →L[ℝ] Lp ℝ 2 (volume.restrict Q) :=
    (TauCeti.extendByZeroLpₗᵢ ℝ volume B.isOpen.nullMeasurableSet hBQ).toContinuousLinearMap.comp T
  have hF₁ (w) : (F₁ w : _ → ℝ) =ᵐ[volume.restrict Q] g (periodizeW1p0 hB hr w) :=
    (liftL2On_ae hQ_bd _).trans (Eventually.of_forall fun _ ↦ congrFun (hL _) _)
  have hF₂ (w) : (F₂ w : _ → ℝ) =ᵐ[volume.restrict Q] (B : Set _).indicator (h w) :=
    (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ B.isOpen.nullMeasurableSet hBQ (T w)).trans
      (ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq B.isOpen.measurableSet).1 (hT w)))
  have hEq : F₁ v = F₂ v := (denseRange_w1p0TestIncl B).induction_on v
    (isClosed_eq F₁.continuous F₂.continuous) fun φ ↦ Lp.ext <|
      (hF₁ (w1p0TestIncl B φ)).trans <|
        (EventuallyEq.of_eq (congrArg g (periodizeW1p0_ofTestFunction hB hr φ))).trans <|
          (htest φ).trans (hF₂ (w1p0TestIncl B φ)).symm
  exact (hF₁ v).symm.trans ((EventuallyEq.of_eq
    (congrArg (fun u : Lp ℝ 2 (volume.restrict Q) ↦ (u : _ → ℝ)) hEq)).trans (hF₂ v))
/-- `liftTorus (periodizeW1p0 v).val` equals the zero-extension of `W1p.value v` on the cube. -/
theorem liftTorus_periodizeW1p0_value_ae_on_cube
    {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r) (hr : r ≤ Real.pi)
    (v : TauCeti.W1p0 volume B 2) :
    liftTorus (periodizeW1p0 hB hr v).val
      =ᵐ[volume.restrict (periodicCube (fun i ↦ x₀ i - Real.pi))]
      (B : Set (EuclideanSpace ℝ (Fin 3))).indicator
        (TauCeti.W1p.value (v : TauCeti.W1p volume B 2)) :=
  w1p0_extendByZero_ae_eq hB hr (L := PeriodicSobolev.toL2) (T := TauCeti.W1p0.valueL)
    (g := fun u ↦ liftTorus u.val)
    (h := fun w ↦ (TauCeti.W1p.value (w : TauCeti.W1p volume B 2) : _ → ℝ))
    (fun u ↦ by rw [PeriodicSobolev.toL2_apply]) (fun w ↦ by rw [TauCeti.W1p0.valueL_apply])
    (fun φ ↦ (liftTorus_periodizeTestFunc_eq_on_cube φ hr (φ.tsupport_subset.trans hB)).trans <|
      ((Set.indicator_eq_self.2 ((subset_tsupport _).trans φ.tsupport_subset) :
          (B : Set _).indicator (φ : _ → ℝ) = _).symm.eventuallyEq.trans <|
        ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq B.isOpen.measurableSet).1
          (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).symm))) v
/-- `liftTorusVec (gradH1 (periodizeW1p0 v))` equals the zero-extension of `W1p.gradient v`. -/
theorem liftTorusVec_gradH1_periodizeW1p0_ae_on_cube
    {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r) (hr : r ≤ Real.pi)
    (v : TauCeti.W1p0 volume B 2) :
    liftTorusVec (gradH1 (periodizeW1p0 hB hr v))
      =ᵐ[volume.restrict (periodicCube (fun i ↦ x₀ i - Real.pi))]
      (B : Set (EuclideanSpace ℝ (Fin 3))).indicator
        (TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2)) := by
  let gradCoord (j : Fin 3) := ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 _).comp
    (TauCeti.W1p.gradientL (mu := volume) (Omega := B) (p := 2))
  have hj (j : Fin 3) : (fun x ↦ liftTorusVec (gradH1 (periodizeW1p0 hB hr v)) x j)
      =ᵐ[volume.restrict (periodicCube (fun i ↦ x₀ i - Real.pi))]
      (B : Set (EuclideanSpace ℝ (Fin 3))).indicator
        (fun x ↦ TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2) x j) :=
    w1p0_extendByZero_ae_eq hB hr (L := PeriodicSobolev.toL2.comp (partialDeriv j))
      (T := (gradCoord j).comp (TauCeti.w1p0Submodule volume B 2).toSubmodule.subtypeL)
      (g := fun u x ↦ liftTorusVec (gradH1 u) x j)
      (h := fun w x ↦ TauCeti.W1p.gradient (w : TauCeti.W1p volume B 2) x j)
      (fun u ↦ funext fun _ ↦ by
        rw [ContinuousLinearMap.comp_apply, PeriodicSobolev.toL2_apply, liftTorus_apply,
          liftTorusVec_apply, gradH1_apply])
      (fun w ↦ by
        dsimp only [gradCoord, ContinuousLinearMap.comp_apply]; rw [TauCeti.W1p.gradientL_apply]
        exact (ContinuousLinearMap.coeFn_compLpL (EuclideanSpace.proj (𝕜 := ℝ) j)
          (TauCeti.W1p.gradient (w : TauCeti.W1p volume B 2))).mono fun _ hx ↦ hx)
      (fun φ ↦ by
        have h3 := (liftTorusVec_gradH1_periodizeTestFunc_eq_on_cube φ hr
          (φ.tsupport_subset.trans hB)).mono fun _ hx ↦ congrArg (fun u ↦ u j) hx
        have hind : (B : Set _).indicator (fun x ↦ (∇ (φ : _ → ℝ) x) j) =
            fun x ↦ (∇ (φ : _ → ℝ) x) j := Set.indicator_eq_self.2 fun x hx ↦
          TauCeti.support_gradient_testFunction_subset φ
            (fun h0 ↦ hx (by dsimp only [Function.mem_support]; simp [h0]))
        have hgrad : (fun x ↦ (∇ (φ : _ → ℝ) x) j) =ᵐ[volume.restrict B]
            fun x ↦ TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) x j := by
          rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
          exact (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) 2 φ).mono
            fun _ hx ↦ (congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u j) hx).symm
        exact Filter.EventuallyEq.trans h3 (hind.symm.eventuallyEq.trans (ae_restrict_of_ae
          ((ae_eq_restrict_iff_indicator_ae_eq B.isOpen.measurableSet).1 hgrad)))) v
  filter_upwards [ae_all_iff.2 hj] with x hx; ext j
  by_cases hxB : x ∈ (B : Set (EuclideanSpace ℝ (Fin 3))) <;>
    simpa [hxB, Set.indicator_of_mem, Set.indicator_of_notMem] using hx j
end
/-- `∫ B, liftTorus f * W1p.value v = ∫ T3, f * (periodizeW1p0 v).val` for `v : W^{1,2}_0(B)`. -/
theorem liftW1p_test_value_eq {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r) (hr : r ≤ Real.pi)
    (f : L2Torus) (v : TauCeti.W1p0 volume B 2) :
    ∫ x in B, liftTorus f x * TauCeti.W1p.value (v : TauCeti.W1p volume B 2) x =
      ∫ z : T3, f z * (periodizeW1p0 hB hr v).val z ∂torusMeasure := by
  have hBQ : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ periodicCube (fun i ↦ x₀ i - Real.pi) :=
    hB.trans (ball_subset_periodicCube x₀ hr)
  rw [← integral_indicator B.isOpen.measurableSet,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := periodicCube (fun i ↦ x₀ i - Real.pi))
      fun _ hx ↦ Set.indicator_of_notMem (fun hxB ↦ hx (hBQ hxB)) _]
  refine (integral_congr_ae ((liftTorus_periodizeW1p0_value_ae_on_cube hB hr v).mono
    fun x hx ↦ by
      change liftTorus f x * liftTorus (periodizeW1p0 hB hr v).val x =
        (B : Set _).indicator (fun x ↦ liftTorus f x *
          TauCeti.W1p.value (v : TauCeti.W1p volume B 2) x) x
      rw [hx, Set.indicator_mul_right])).symm.trans ?_
  simpa only [liftTorus_apply] using setIntegral_cube_eq_torusMeasure
    (f := fun z ↦ f z * (periodizeW1p0 hB hr v).val z)
    ((Lp.memLp f).aestronglyMeasurable.mul (Lp.memLp _).aestronglyMeasurable) _
/-- `∫ B, ⟪liftTorusVec g, W1p.gradient v⟫ = ∫ T3, ⟪g, gradH1 (periodizeW1p0 v)⟫`. -/
theorem liftW1p_test_eq {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r) (hr : r ≤ Real.pi)
    {g : T3 → EuclideanSpace ℝ (Fin 3)} (hg : MemLp g 2 torusMeasure)
    (v : TauCeti.W1p0 volume B 2) :
    ∫ x in B, ⟪liftTorusVec g x, TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2) x⟫_ℝ =
      ∫ z : T3, ⟪g z, gradH1 (periodizeW1p0 hB hr v) z⟫_ℝ ∂torusMeasure := by
  have hBQ : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ periodicCube (fun i ↦ x₀ i - Real.pi) :=
    hB.trans (ball_subset_periodicCube x₀ hr)
  rw [← integral_indicator B.isOpen.measurableSet,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := periodicCube (fun i ↦ x₀ i - Real.pi))
      fun _ hx ↦ Set.indicator_of_notMem (fun hxB ↦ hx (hBQ hxB)) _]
  refine (integral_congr_ae ((liftTorusVec_gradH1_periodizeW1p0_ae_on_cube hB hr v).mono
    fun x hx ↦ by
      rw [← liftTorusVec_apply (gradH1 (periodizeW1p0 hB hr v)), hx]
      by_cases hxB : x ∈ (B : Set (EuclideanSpace ℝ (Fin 3))) <;> simp [hxB])).symm.trans
    (setIntegral_cube_eq_torusMeasure
      (hg.aestronglyMeasurable.inner (aestronglyMeasurable_gradH1 _)) _)
/-- Zero-mean variant of `liftW1p_test_eq` pairing against `periodizeW1p0ZeroMean`. -/
theorem liftW1p_test_zeroMean_eq {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball x₀ r) (hr : r ≤ Real.pi)
    {g : T3 → EuclideanSpace ℝ (Fin 3)} (hg : MemLp g 2 torusMeasure)
    (v : TauCeti.W1p0 volume B 2) :
    ∫ x in B, ⟪liftTorusVec g x, TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2) x⟫_ℝ =
      ∫ z : T3, ⟪g z, gradH1 (periodizeW1p0ZeroMean hB hr v).toH1 z⟫_ℝ ∂torusMeasure := by
  simpa only [gradH1_periodizeW1p0ZeroMean] using liftW1p_test_eq hB hr hg v

end Papers.arxiv_2301_07611
