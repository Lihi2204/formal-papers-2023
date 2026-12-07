module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v4, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TorusHeatKernel
public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Damped Periodic Heat Semigroup on the Unit Flat Torus

Develops the canonical quotient projection `torusProj`, periodization bridges between
`UnitAddTorus.torusHeatKernel` and Euclidean Gaussian convolution `TauCeti.heatKernel`, and the
damped periodic heat semigroup `S_t^{λ, γ}` (`torusDampedSemigroup`) on `UnitAddTorus (Fin d)` for
the Schelling hydrodynamic limit PDE (`arXiv:2302.09866v4`), proved under standard Lean axioms.

## Main declarations

* `torusProj`: canonical quotient projection from `EuclideanSpace ℝ (Fin d)` onto
  `UnitAddTorus (Fin d)`, together with continuity, open-quotient, Lipschitz, metric-lift, and
  quasi-measure-preserving properties.
* `continuousOn_torusHeatKernel`,
  `torusHeatKernel_conv_torusHeatKernel`: joint continuity on `(0, ∞) × 𝕋^d` and
  Chapman–Kolmogorov semigroup identity for `UnitAddTorus.torusHeatKernel`.
* `torusDampedSemigroup`: damped periodic heat semigroup `S_t^{λ, γ}` with
  linearity, monotonicity, `L^∞` contraction, Euclidean Gaussian convolution bridge, semigroup
  composition `torusDampedSemigroup_add`, joint continuity, and uniform convergence as `t → 0⁺`.

## Source correspondence (`schelling_fin1_arxiv_fev2023_v2.tex`)

* `\label{lapl_semigroup}`: `torusDampedSemigroup`, `torusDampedSemigroup_eq_integral_heatKernel`,
  `torusDampedSemigroup_eq_integral_heatKernel_sub`, `torusDampedSemigroup_add`,
  `tendstoUniformly_torusDampedSemigroup`, `continuousOn_torusDampedSemigroup_Ici`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology WithLp
open scoped BoundedContinuousFunction ContDiff Convolution

namespace Papers.arxiv_2302_09866

/-! ### 1. Canonical Torus Projection and Periodization Bridges -/

/-- Canonical quotient projection from `EuclideanSpace ℝ (Fin d)` onto the unit flat torus
`UnitAddTorus (Fin d)`. -/
def torusProj {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun i ↦ (x.ofLp i : UnitAddCircle)

/-- Unfolding formula for `torusProj`. -/
theorem torusProj_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    torusProj x = fun i ↦ (x.ofLp i : UnitAddCircle) := rfl

@[simp, grind =]
theorem torusProj_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    torusProj x i = (x.ofLp i : UnitAddCircle) := rfl

@[simp]
theorem torusProj_zero {d : ℕ} : torusProj (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i; simp

@[simp]
theorem torusProj_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    torusProj (x + y) = torusProj x + torusProj y := by ext i; simp

@[simp]
theorem torusProj_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    torusProj (x - y) = torusProj x - torusProj y := by ext i; simp

@[simp]
theorem torusProj_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    torusProj (-x) = -torusProj x := by ext i; simp

private abbrev intVec {d : ℕ} (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 (fun i ↦ (m i : ℝ))

private def unitCube {d : ℕ} (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x.ofLp i ∈ Ioc (m i : ℝ) ((m i : ℝ) + 1)}

/-- Shifting by an integer lattice vector leaves `torusProj` unchanged. -/
theorem torusProj_add_int {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    torusProj (x + toLp 2 (fun i ↦ (m i : ℝ))) = torusProj x := by ext i; simp

/-- The canonical projection `torusProj` is continuous. -/
theorem continuous_torusProj (d : ℕ) : Continuous (torusProj (d := d)) :=
  continuous_pi fun i ↦ continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)

/-- The canonical projection `torusProj` is measurable. -/
theorem measurable_torusProj (d : ℕ) : Measurable (torusProj (d := d)) :=
  (continuous_torusProj d).measurable

/-- The canonical projection `torusProj` is surjective. -/
theorem surjective_torusProj (d : ℕ) : Surjective (torusProj (d := d)) := fun z ↦
  let ⟨x, hx⟩ := TauCeti.UnitAddTorus.surjective_coe z; ⟨toLp 2 x, hx⟩

/-- The canonical projection `torusProj` is an open quotient map. -/
theorem isOpenQuotientMap_torusProj (d : ℕ) : IsOpenQuotientMap (torusProj (d := d)) :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.comp
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isOpenQuotientMap

/-- The canonical projection `torusProj` is `1`-Lipschitz. -/
theorem lipschitzWith_torusProj (d : ℕ) : LipschitzWith 1 (torusProj (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  rw [dist_eq_norm, torusProj_apply, torusProj_apply, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  have hle : |(x.ofLp i - y.ofLp i) - round (x.ofLp i - y.ofLp i)| ≤ |x.ofLp i - y.ofLp i| := by
    simpa using round_le (x.ofLp i - y.ofLp i) 0
  exact hle.trans (by simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (x - y) i)

/-- Every pair of points on `UnitAddTorus (Fin d)` lifts to representatives in
`EuclideanSpace ℝ (Fin d)` whose Euclidean distance is at most `√d * dist x y`. -/
theorem exists_torusProj_eq_and_norm_sub_le {d : ℕ} (x y : UnitAddTorus (Fin d)) :
    ∃ x' y' : EuclideanSpace ℝ (Fin d),
      torusProj x' = x ∧ torusProj y' = y ∧ ‖x' - y'‖ ≤ √d * dist x y := by
  obtain ⟨x', hx'⟩ := surjective_torusProj d x
  obtain ⟨r, hr⟩ := TauCeti.UnitAddTorus.surjective_coe (y - x)
  set δ : EuclideanSpace ℝ (Fin d) := toLp 2 (fun i ↦ r i - round (r i))
  refine ⟨x', x' + δ, hx', ?_, ?_⟩
  · ext i
    have hxi : (x'.ofLp i : UnitAddCircle) = x i := congr_fun hx' i
    have hri : (r i : UnitAddCircle) = y i - x i := congr_fun hr i
    have hzero : ((round (r i) : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨round (r i), by simp⟩
    rw [torusProj_add, Pi.add_apply, torusProj_apply, torusProj_apply]
    simp only [δ, AddCircle.coe_sub, hxi, hri, hzero, sub_zero, add_sub_cancel]
  · rw [show x' - (x' + δ) = -δ by abel, norm_neg]
    have hsq : ‖δ‖ ^ 2 ≤ (√d * dist x y) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, ‖δ.ofLp i‖ ^ 2
          ≤ ∑ _i : Fin d, (dist x y) ^ 2 := Finset.sum_le_sum fun i _ ↦ ?_
        _ = (d : ℝ) * (dist x y) ^ 2 := by simp
      have hri : (r i : UnitAddCircle) = y i - x i := congr_fun hr i
      have hi : ‖δ.ofLp i‖ = dist (y i) (x i) := by
        simp only [δ, Real.norm_eq_abs, ← UnitAddCircle.norm_eq, hri, dist_eq_norm]
      rw [hi, dist_comm]
      exact pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x y i) 2
    exact le_of_sq_le_sq hsq (by positivity)

private lemma measurableSet_unitCube {d : ℕ} (m : Fin d → ℤ) : MeasurableSet (unitCube m) := by
  rw [show unitCube m = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.univ.pi (fun i ↦ Ioc (m i : ℝ) ((m i : ℝ) + 1)) by ext x; simp [unitCube]]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

private lemma pairwise_disjoint_unitCube (d : ℕ) :
    Pairwise (Disjoint on (unitCube (d := d))) := fun m₁ m₂ hne ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext i
  have h1 : m₁ i < m₂ i + 1 := by exact_mod_cast lt_of_lt_of_le (hx₁ i).1 (hx₂ i).2
  have h2 : m₂ i < m₁ i + 1 := by exact_mod_cast lt_of_lt_of_le (hx₂ i).1 (hx₁ i).2
  omega

private lemma iUnion_unitCube (d : ℕ) : ⋃ m : Fin d → ℤ, unitCube m = Set.univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨fun i ↦ ⌈x.ofLp i⌉ - 1, fun i ↦ ?_⟩
  simp only [Int.cast_sub, Int.cast_one, sub_add_cancel]
  exact ⟨by linarith [Int.ceil_lt_add_one (x.ofLp i)], Int.le_ceil (x.ofLp i)⟩

private lemma setIntegral_unitCube_zero_add {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : EuclideanSpace ℝ (Fin d) → E) (m : Fin d → ℤ) :
    ∫ x in unitCube (0 : Fin d → ℤ), F (x + intVec m) = ∫ x in unitCube m, F x := by
  have hpre : (fun x ↦ x + intVec m) ⁻¹' unitCube m = unitCube (0 : Fin d → ℤ) := by
    ext x; simp only [mem_preimage, unitCube, mem_ofPred_eq, PiLp.add_apply, Pi.zero_apply,
      Int.cast_zero, zero_add, mem_Ioc]
    exact forall_congr' fun i ↦ by constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← hpre]
  exact (measurePreserving_add_right volume (intVec m)).setIntegral_preimage_emb
    (Homeomorph.addRight (intVec m)).measurableEmbedding F (unitCube m)

private lemma integral_torus_eq_setIntegral_unitCube {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : UnitAddTorus (Fin d) → E) :
    ∫ z : UnitAddTorus (Fin d), f z = ∫ x in unitCube (0 : Fin d → ℤ), f (torusProj x) := by
  have hpre : ∫ z : UnitAddTorus (Fin d), f z =
      ∫ (y : Fin d → ℝ) in {y : Fin d → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1},
        f (fun i ↦ (y i : UnitAddCircle)) := by
    have h1 := UnitAddTorus.integral_preimage f (0 : Fin d → ℝ)
    simp only [Pi.zero_apply, zero_add] at h1
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact h1
  rw [hpre, show unitCube (0 : Fin d → ℤ) = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      {y : Fin d → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1} by ext x; simp [unitCube]]
  exact ((PiLp.volume_preserving_ofLp (Fin d)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun y : Fin d → ℝ ↦ f (fun i ↦ (y i : UnitAddCircle))) _).symm

/-- `torusProj` is quasi-measure-preserving from Lebesgue measure on `EuclideanSpace ℝ (Fin d)`
to the Haar probability measure on `UnitAddTorus (Fin d)`. -/
theorem quasiMeasurePreserving_torusProj (d : ℕ) :
    QuasiMeasurePreserving (torusProj (d := d)) volume volume := by
  refine ⟨(measurable_torusProj d).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
  rw [Measure.map_apply (measurable_torusProj d) hs,
    show torusProj (d := d) ⁻¹' s = ⋃ m : Fin d → ℤ, (torusProj ⁻¹' s ∩ unitCube m) by
      rw [← Set.inter_iUnion, iUnion_unitCube, Set.inter_univ],
    measure_iUnion (fun m₁ m₂ hne ↦ (pairwise_disjoint_unitCube d hne).mono
      Set.inter_subset_right Set.inter_subset_right)
      (fun m ↦ ((measurable_torusProj d) hs).inter (measurableSet_unitCube m))]
  have hzero (m : Fin d → ℤ) : volume (torusProj (d := d) ⁻¹' s ∩ unitCube m) = 0 := by
    have hshift : (fun x ↦ x + intVec m) ⁻¹' (torusProj ⁻¹' s ∩ unitCube m) =
        torusProj ⁻¹' s ∩ unitCube (0 : Fin d → ℤ) := by
      ext x
      simp only [mem_preimage, mem_inter_iff, torusProj_add_int, unitCube, mem_ofPred_eq,
        PiLp.add_apply, Pi.zero_apply, Int.cast_zero, zero_add, mem_Ioc]
      exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h1 : volume (torusProj (d := d) ⁻¹' s ∩ unitCube m) =
        volume (torusProj (d := d) ⁻¹' s ∩ unitCube (0 : Fin d → ℤ)) := by
      rw [← hshift]
      exact ((measurePreserving_add_right volume (intVec m)).measure_preimage
        (((measurable_torusProj d) hs).inter (measurableSet_unitCube m)).nullMeasurableSet).symm
    have h2 : volume (torusProj (d := d) ⁻¹' s ∩ unitCube (0 : Fin d → ℤ)) =
        ∫⁻ x in unitCube (0 : Fin d → ℤ),
          s.indicator (1 : UnitAddTorus (Fin d) → ENNReal)
            (fun i ↦ (x.ofLp i : UnitAddCircle)) := by
      rw [← Measure.restrict_apply ((measurable_torusProj d) hs),
        ← lintegral_indicator_one ((measurable_torusProj d) hs)]
      congr 1 with x
    rw [h1, h2, show unitCube (0 : Fin d → ℤ) = (WithLp.ofLp (p := 2) (V := Fin d → ℝ)) ⁻¹'
        {y : Fin d → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1} by ext x; simp [unitCube],
      (PiLp.volume_preserving_ofLp (Fin d)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
        (fun y : Fin d → ℝ ↦ s.indicator (1 : UnitAddTorus (Fin d) → ENNReal)
          (fun i ↦ (y i : UnitAddCircle))) _]
    have hpre : ∫⁻ z : UnitAddTorus (Fin d),
          s.indicator (1 : UnitAddTorus (Fin d) → ENNReal) z =
        ∫⁻ (y : Fin d → ℝ) in {y : Fin d → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1},
          s.indicator (1 : UnitAddTorus (Fin d) → ENNReal) (fun i ↦ (y i : UnitAddCircle)) := by
      have h4 := UnitAddTorus.lintegral_preimage (s.indicator (1 : UnitAddTorus (Fin d) → ENNReal))
        (0 : Fin d → ℝ)
      simp only [Pi.zero_apply, zero_add] at h4
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact h4
    rw [← hpre, lintegral_indicator_one hs, hvol]
  simp [hzero]

private lemma summable_heatKernel_intVec {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Summable fun m : Fin d → ℤ ↦ TauCeti.heatKernel t (intVec m) := by
  obtain ⟨C, _, hC⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d)) ht (d + 1)
  set B : ℝ := C * (4 * π * (2 * t)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ (TauCeti.heatKernel_pos ht _).le) (fun m ↦ ?_)
    ((TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin d)).mul_left B)
  rw [Fintype.card_fin, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hle : ‖m‖ ≤ ‖intVec m‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
    rw [← Int.norm_cast_real]; simpa using PiLp.norm_apply_le (intVec m) i
  calc TauCeti.heatKernel t (intVec m) * (1 + ‖m‖) ^ (d + 1)
      ≤ (1 + ‖intVec m‖) ^ (d + 1) * TauCeti.heatKernel t (intVec m) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by gcongr) (TauCeti.heatKernel_pos ht _).le
    _ ≤ C * TauCeti.heatKernel (2 * t) (intVec m) := hC (intVec m)
    _ ≤ B := mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le (by positivity) _) (by positivity)

private lemma summable_heatKernel_add_intVec {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun m : Fin d → ℤ ↦ TauCeti.heatKernel t (x + intVec m) := by
  set A : ℝ := 2 ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
    Real.exp (‖x‖ ^ 2 / (4 * t))
  refine Summable.of_nonneg_of_le (fun _ ↦ (TauCeti.heatKernel_pos ht _).le) (fun m ↦ ?_)
    ((summable_heatKernel_intVec (d := d) (t := 2 * t) (by positivity)).mul_left A)
  rw [add_comm]; exact TauCeti.heatKernel_add_le ht (intVec m) x

/-- Joint continuity of the periodic heat kernel `(t, z) ↦ torusHeatKernel d t z` on
`(0, ∞) × 𝕋^d`. -/
theorem continuousOn_torusHeatKernel (d : ℕ) :
    ContinuousOn (fun p : ℝ × UnitAddTorus (Fin d) ↦ UnitAddTorus.torusHeatKernel d p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (torusProj (d := d))) :=
    IsOpenQuotientMap.prodMap IsOpenQuotientMap.id (isOpenQuotientMap_torusProj d)
  have hcont_lift : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ UnitAddTorus.torusHeatKernel d p.1 (torusProj p.2))
      (Ioi (0 : ℝ) ×ˢ univ) := by
    intro ⟨t₀, x₀⟩ ⟨ht₀', _⟩
    have ht₀ : 0 < t₀ := ht₀'
    have hmem : Icc (t₀ / 2) (2 * t₀) ×ˢ closedBall x₀ 1 ∈ 𝓝 (t₀, x₀) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (closedBall_mem_nhds x₀ one_pos)
    set n : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)
    set A : ℝ := 4 ^ (n / 2) * (2 ^ (n / 2) * Real.exp ((‖x₀‖ + 1) ^ 2 / (4 * (2 * t₀))))
    have hdom : Summable fun m : Fin d → ℤ ↦ A * TauCeti.heatKernel (2 * (2 * t₀)) (intVec m) :=
      (summable_heatKernel_intVec (d := d) (t := 2 * (2 * t₀)) (by positivity)).mul_left A
    have htsum_cont : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ∑' m : Fin d → ℤ, TauCeti.heatKernel p.1 (p.2 + intVec m))
        (Icc (t₀ / 2) (2 * t₀) ×ˢ closedBall x₀ 1) := by
      refine continuousOn_tsum (fun m ↦ ?_) hdom (fun m ⟨t, x⟩ ⟨⟨ht1, ht2⟩, hx⟩ ↦ ?_)
      · rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel p.1 (p.2 + intVec m)) =
            fun p ↦ (4 * π * p.1) ^ (-n / 2) * Real.exp (-‖p.2 + intVec m‖ ^ 2 / (4 * p.1)) from
          funext fun p ↦ TauCeti.heatKernel_apply p.1 (p.2 + intVec m)]
        refine (ContinuousOn.rpow_const (by fun_prop) fun p hp ↦ Or.inl ?_).mul
          (Real.continuous_exp.comp_continuousOn
            (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_))
        · have hp1 : 0 < p.1 := lt_of_lt_of_le (half_pos ht₀) hp.1.1
          positivity
        · have hp1 : 0 < p.1 := lt_of_lt_of_le (half_pos ht₀) hp.1.1
          positivity
      · have htpos : 0 < t := lt_of_lt_of_le (half_pos ht₀) ht1
        have hxle : ‖x‖ ≤ ‖x₀‖ + 1 := by
          rw [mem_closedBall, dist_eq_norm] at hx; linarith [norm_sub_norm_le x x₀]
        rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos htpos _).le]
        have hstep1 : TauCeti.heatKernel t (x + intVec m) ≤
            4 ^ (n / 2) * TauCeti.heatKernel (2 * t₀) (x + intVec m) :=
          (TauCeti.heatKernel_le_mul_heatKernel htpos ht2 _).trans
            (mul_le_mul_of_nonneg_right
              (rpow_le_rpow (by positivity)
                ((div_le_iff₀ htpos).2 (by linarith [show t₀ / 2 ≤ t from ht1])) (by positivity))
              (TauCeti.heatKernel_pos (by positivity) _).le)
        have hstep2 : TauCeti.heatKernel (2 * t₀) (x + intVec m) ≤
            2 ^ (n / 2) * Real.exp ((‖x₀‖ + 1) ^ 2 / (4 * (2 * t₀))) *
              TauCeti.heatKernel (2 * (2 * t₀)) (intVec m) := by
          rw [add_comm]
          refine (TauCeti.heatKernel_add_le (by positivity) (intVec m) x).trans ?_
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hxle 2) (by positivity))) (by positivity))
            (TauCeti.heatKernel_pos (by positivity) _).le
        exact (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))).trans_eq
          (by simp only [A]; ring)
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          UnitAddTorus.torusHeatKernel d p.1 (torusProj p.2)) =
        fun p ↦ ∑' m : Fin d → ℤ, TauCeti.heatKernel p.1 (p.2 + intVec m) from
      funext fun p ↦ UnitAddTorus.torusHeatKernel_coe p.1 p.2]
    exact (htsum_cont.continuousAt hmem).continuousWithinAt
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    isOpen_Ioi.prod isOpen_univ
  rw [hopen.continuousOn_iff]
  intro ⟨t₀, z₀⟩ hz₀
  obtain ⟨x₀, rfl⟩ := surjective_torusProj d z₀
  have hca := (isOpen_Ioi.prod isOpen_univ).continuousOn_iff.1 hcont_lift
    (show (t₀, x₀) ∈ Ioi (0 : ℝ) ×ˢ univ from hz₀)
  change Tendsto (fun p ↦ UnitAddTorus.torusHeatKernel d p.1 p.2)
    (𝓝 (Prod.map id torusProj (t₀, x₀))) _
  rw [← hq.map_nhds_eq (t₀, x₀)]
  exact hca

private lemma integral_torusHeatKernel_mul_eq_heatKernel_conv {d : ℕ} {τ M : ℝ} (hτ : 0 < τ)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : AEStronglyMeasurable f) (hM : ∀ᵐ y, |f y| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : UnitAddTorus (Fin d), UnitAddTorus.torusHeatKernel d τ (torusProj x - y) * f y =
      (TauCeti.heatKernel τ ⋆ (fun w : EuclideanSpace ℝ (Fin d) ↦ f (torusProj w))) x := by
  have hflift_m : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin d) ↦ f (torusProj w)) :=
    hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_torusProj d)
  have hflift_b : ∀ᵐ w : EuclideanSpace ℝ (Fin d), |f (torusProj w)| ≤ M :=
    QuasiMeasurePreserving.ae (quasiMeasurePreserving_torusProj d) hM
  have hqmp_sub := quasiMeasurePreserving_sub_left_of_right_invariant
    (volume : Measure (EuclideanSpace ℝ (Fin d))) x
  have hF_int : Integrable fun w : EuclideanSpace ℝ (Fin d) ↦
      TauCeti.heatKernel τ w * f (torusProj (x - w)) := by
    refine ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hτ).mul_const M).mono'
      (((TauCeti.contDiff_heatKernel τ (k := 0)).continuous.aestronglyMeasurable).mul
        (hflift_m.comp_quasiMeasurePreserving hqmp_sub)) ?_
    filter_upwards [hqmp_sub.ae hflift_b] with w hw
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hτ w)]
    exact mul_le_mul_of_nonneg_left hw (TauCeti.heatKernel_pos hτ w).le
  have hsub : ∫ y : UnitAddTorus (Fin d),
        UnitAddTorus.torusHeatKernel d τ (torusProj x - y) * f y =
      ∫ z : UnitAddTorus (Fin d), UnitAddTorus.torusHeatKernel d τ z * f (torusProj x - z) := by
    simpa [sub_sub_cancel] using integral_sub_left_eq_self
      (fun y ↦ UnitAddTorus.torusHeatKernel d τ y * f (torusProj x - y))
      (volume : Measure (UnitAddTorus (Fin d))) (torusProj x)
  rw [hsub, integral_torus_eq_setIntegral_unitCube]
  have hterm (w : EuclideanSpace ℝ (Fin d)) :
      UnitAddTorus.torusHeatKernel d τ (torusProj w) * f (torusProj x - torusProj w) =
        ∑' m : Fin d → ℤ,
          TauCeti.heatKernel τ (w + intVec m) * f (torusProj (x - (w + intVec m))) := by
    rw [torusProj_def w, UnitAddTorus.torusHeatKernel_coe,
      ← (summable_heatKernel_add_intVec hτ w).tsum_mul_right]
    exact tsum_congr fun m ↦ by rw [torusProj_sub, torusProj_add_int, ← torusProj_def w]
  simp_rw [hterm]
  have hnorm_sum : Summable fun m : Fin d → ℤ ↦
      ∫ w in unitCube (0 : Fin d → ℤ),
        ‖TauCeti.heatKernel τ (w + intVec m) * f (torusProj (x - (w + intVec m)))‖ := by
    simp_rw [show ∀ m : Fin d → ℤ,
      ∫ w in unitCube (0 : Fin d → ℤ),
        ‖TauCeti.heatKernel τ (w + intVec m) * f (torusProj (x - (w + intVec m)))‖ =
      ∫ w in unitCube m, ‖TauCeti.heatKernel τ w * f (torusProj (x - w))‖ from
      fun m ↦ setIntegral_unitCube_zero_add
        (fun w ↦ ‖TauCeti.heatKernel τ w * f (torusProj (x - w))‖) m]
    exact (hasSum_integral_iUnion measurableSet_unitCube (pairwise_disjoint_unitCube d)
      (by rw [iUnion_unitCube]; exact hF_int.norm.integrableOn)).summable
  rw [← integral_tsum_of_summable_integral_norm
    (fun m ↦ (hF_int.comp_add_right (intVec m)).integrableOn) hnorm_sum]
  simp_rw [show ∀ m : Fin d → ℤ,
    ∫ w in unitCube (0 : Fin d → ℤ),
      TauCeti.heatKernel τ (w + intVec m) * f (torusProj (x - (w + intVec m))) =
    ∫ w in unitCube m, TauCeti.heatKernel τ w * f (torusProj (x - w)) from
    fun m ↦ setIntegral_unitCube_zero_add
      (fun w ↦ TauCeti.heatKernel τ w * f (torusProj (x - w))) m]
  rw [← integral_iUnion measurableSet_unitCube (pairwise_disjoint_unitCube d)
    (by rw [iUnion_unitCube]; exact hF_int.integrableOn), iUnion_unitCube, setIntegral_univ,
    convolution_def]
  rfl

/-- Chapman–Kolmogorov semigroup identity for the periodic heat kernel on `UnitAddTorus (Fin d)`. -/
theorem torusHeatKernel_conv_torusHeatKernel {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x y : UnitAddTorus (Fin d)) :
    ∫ z : UnitAddTorus (Fin d),
      UnitAddTorus.torusHeatKernel d a (x - z) * UnitAddTorus.torusHeatKernel d b (z - y) =
        UnitAddTorus.torusHeatKernel d (a + b) (x - y) := by
  obtain ⟨x', rfl⟩ := surjective_torusProj d x
  obtain ⟨y', rfl⟩ := surjective_torusProj d y
  have hcont : Continuous fun z : UnitAddTorus (Fin d) ↦
      UnitAddTorus.torusHeatKernel d b (z - torusProj y') :=
    (UnitAddTorus.continuous_torusHeatKernel hb).comp (continuous_id.sub continuous_const)
  rw [torusProj_def x', UnitAddTorus.torusHeatKernel_conv_eq_heatKernel_conv ha hcont x',
    convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hterm (w : EuclideanSpace ℝ (Fin d)) :
      TauCeti.heatKernel a w *
        UnitAddTorus.torusHeatKernel d b
          ((fun i ↦ ((x' - w).ofLp i : UnitAddCircle)) - torusProj y') =
      ∑' m : Fin d → ℤ,
        TauCeti.heatKernel a w * TauCeti.heatKernel b ((x' - y' + intVec m) - w) := by
    rw [← torusProj_def (x' - w), ← torusProj_sub, torusProj_def,
      UnitAddTorus.torusHeatKernel_coe,
      ← (summable_heatKernel_add_intVec hb (x' - w - y')).tsum_mul_left]
    exact tsum_congr fun m ↦ by congr 2; abel
  have hterm_eq (m : Fin d → ℤ) :
      ∫ w : EuclideanSpace ℝ (Fin d),
        TauCeti.heatKernel a w * TauCeti.heatKernel b ((x' - y' + intVec m) - w) =
      TauCeti.heatKernel (a + b) (x' - y' + intVec m) := by
    simpa [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      congrFun (TauCeti.heatKernel_convolution_heatKernel (E := EuclideanSpace ℝ (Fin d)) ha hb)
        (x' - y' + intVec m)
  have hterm_int (m : Fin d → ℤ) :
      Integrable fun w : EuclideanSpace ℝ (Fin d) ↦
        TauCeti.heatKernel a w * TauCeti.heatKernel b ((x' - y' + intVec m) - w) :=
    ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) ha).mul_const
      ((4 * π * b) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2))).mono'
      (((TauCeti.contDiff_heatKernel a (k := 0)).continuous).mul
        (((TauCeti.contDiff_heatKernel b (k := 0)).continuous).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ha w),
          abs_of_pos (TauCeti.heatKernel_pos hb _)]
        exact mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le hb _)
          (TauCeti.heatKernel_pos ha w).le)
  have hnorm_sum : Summable fun m : Fin d → ℤ ↦
      ∫ w : EuclideanSpace ℝ (Fin d),
        ‖TauCeti.heatKernel a w * TauCeti.heatKernel b ((x' - y' + intVec m) - w)‖ := by
    rw [show (fun m : Fin d → ℤ ↦ ∫ w : EuclideanSpace ℝ (Fin d),
          ‖TauCeti.heatKernel a w * TauCeti.heatKernel b ((x' - y' + intVec m) - w)‖) =
        fun m ↦ TauCeti.heatKernel (a + b) (x' - y' + intVec m) from funext fun m ↦ by
      rw [← hterm_eq m]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.heatKernel_pos ha w).le
          (TauCeti.heatKernel_pos hb _).le)])]
    exact summable_heatKernel_add_intVec (add_pos ha hb) (x' - y')
  simp_rw [hterm]
  rw [← integral_tsum_of_summable_integral_norm hterm_int hnorm_sum]
  simp_rw [hterm_eq]
  rw [← torusProj_def x', ← torusProj_sub, torusProj_def, UnitAddTorus.torusHeatKernel_coe]

/-! ### 2. The Damped Periodic Heat Semigroup `S_t^{λ, γ}` -/

/-- The **damped periodic heat semigroup** `S_t^{λ, γ}` on `UnitAddTorus (Fin d)`, acting by
`S_t^{λ, γ} f (x) = e^{-λ t} ∫_{𝕋^d} p_{γ t / 2}(x - y) f(y) dy` for `t > 0` and by the identity
for `t ≤ 0`. -/
def torusDampedSemigroup {d : ℕ} (lam γ t : ℝ)
    (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  if t ≤ 0 then f x else
    Real.exp (-lam * t) *
      ∫ y : UnitAddTorus (Fin d), UnitAddTorus.torusHeatKernel d (γ * t / 2) (x - y) * f y

/-- Unfolding formula for `torusDampedSemigroup`. -/
theorem torusDampedSemigroup_def {d : ℕ} (lam γ t : ℝ)
    (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ t f x =
      if t ≤ 0 then f x else
        Real.exp (-lam * t) *
          ∫ y : UnitAddTorus (Fin d),
            UnitAddTorus.torusHeatKernel d (γ * t / 2) (x - y) * f y := rfl

@[simp]
theorem torusDampedSemigroup_of_nonpos {d : ℕ} {lam γ t : ℝ} (ht : t ≤ 0)
    (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ t f x = f x := by simp [torusDampedSemigroup_def, ht]

/-- At `t = 0`, `torusDampedSemigroup` returns `f x`. -/
theorem torusDampedSemigroup_zero {d : ℕ} (lam γ : ℝ)
    (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ 0 f x = f x := torusDampedSemigroup_of_nonpos le_rfl f x

/-- At `t = 0`, `torusDampedSemigroup` acts as the identity operator on functions. -/
theorem torusDampedSemigroup_zero_eq {d : ℕ} (lam γ : ℝ) (f : UnitAddTorus (Fin d) → ℝ) :
    torusDampedSemigroup lam γ 0 f = f := funext (torusDampedSemigroup_zero lam γ f)

/-- Integral formula for `torusDampedSemigroup` at positive time `t > 0`. -/
theorem torusDampedSemigroup_pos {d : ℕ} {lam γ t : ℝ} (ht : 0 < t)
    (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ t f x =
      Real.exp (-lam * t) *
        ∫ y : UnitAddTorus (Fin d),
          UnitAddTorus.torusHeatKernel d (γ * t / 2) (x - y) * f y := by
  simp [torusDampedSemigroup_def, not_le.2 ht]

/-- Shifting the damping rate multiplies `torusDampedSemigroup` by `e^{-μ t}` for `t ≥ 0`. -/
theorem torusDampedSemigroup_add_lam {d : ℕ} (lam μ γ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup (lam + μ) γ t f x =
      Real.exp (-μ * t) * torusDampedSemigroup lam γ t f x := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · rw [torusDampedSemigroup_pos ht, torusDampedSemigroup_pos ht, ← mul_assoc, ← Real.exp_add]
    congr 2; ring

private lemma integrable_torusHeatKernel_mul {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f) (x : UnitAddTorus (Fin d)) :
    Integrable fun y : UnitAddTorus (Fin d) ↦ UnitAddTorus.torusHeatKernel d τ (x - y) * f y := by
  set K : C(UnitAddTorus (Fin d), ℝ) :=
    ⟨fun y ↦ UnitAddTorus.torusHeatKernel d τ (x - y),
      (UnitAddTorus.continuous_torusHeatKernel hτ).comp (continuous_const.sub continuous_id)⟩
  refine (hf.norm.const_mul ‖K‖).mono'
    (K.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (K.norm_coe_le_norm y) (abs_nonneg _))

@[simp]
theorem torusDampedSemigroup_zero_fun {d : ℕ} (lam γ t : ℝ) (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ t (0 : UnitAddTorus (Fin d) → ℝ) x = 0 := by
  rw [torusDampedSemigroup_def]; split_ifs <;> simp

/-- `torusDampedSemigroup` commutes with negation of functions. -/
theorem torusDampedSemigroup_neg {d : ℕ} (lam γ t : ℝ)
    (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ t (-f) x = -torusDampedSemigroup lam γ t f x := by
  rw [torusDampedSemigroup_def, torusDampedSemigroup_def]
  split_ifs
  · rfl
  · simp only [Pi.neg_apply, mul_neg, integral_neg]

/-- `torusDampedSemigroup` is homogeneous with respect to real scalar multiplication. -/
theorem torusDampedSemigroup_smul {d : ℕ} (lam γ t c : ℝ)
    (f : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ t (c • f) x = c * torusDampedSemigroup lam γ t f x := by
  rw [torusDampedSemigroup_def, torusDampedSemigroup_def]
  split_ifs
  · simp
  · simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]; ring

/-- Additivity of `torusDampedSemigroup` on integrable functions when `γ > 0`. -/
theorem torusDampedSemigroup_add_fun {d : ℕ} {lam γ t : ℝ} (hγ : 0 < γ)
    {f g : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f) (hg : Integrable g)
    (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ t (f + g) x =
      torusDampedSemigroup lam γ t f x + torusDampedSemigroup lam γ t g x := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · rw [torusDampedSemigroup_pos ht, torusDampedSemigroup_pos ht, torusDampedSemigroup_pos ht]
    simp_rw [Pi.add_apply, mul_add]
    rw [integral_add (integrable_torusHeatKernel_mul (by positivity) hf x)
      (integrable_torusHeatKernel_mul (by positivity) hg x), mul_add]

/-- Linearity of `torusDampedSemigroup` under subtraction of integrable functions when `γ > 0`. -/
theorem torusDampedSemigroup_sub {d : ℕ} {lam γ t : ℝ} (hγ : 0 < γ)
    {f g : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f) (hg : Integrable g)
    (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ t (f - g) x =
      torusDampedSemigroup lam γ t f x - torusDampedSemigroup lam γ t g x := by
  rw [sub_eq_add_neg, torusDampedSemigroup_add_fun hγ hf hg.neg, torusDampedSemigroup_neg,
    sub_eq_add_neg]

/-- Action of `torusDampedSemigroup` on constant functions for `γ > 0` and `t ≥ 0`. -/
theorem torusDampedSemigroup_const {d : ℕ} {lam γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) (c : ℝ)
    (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ t (fun _ ↦ c) x = Real.exp (-lam * t) * c := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · rw [torusDampedSemigroup_pos ht, integral_mul_const,
      integral_sub_left_eq_self (UnitAddTorus.torusHeatKernel d (γ * t / 2)) volume x,
      UnitAddTorus.integral_torusHeatKernel (by positivity), one_mul]

/-- At positive time `t > 0`, `torusDampedSemigroup` depends only on the a.e. equivalence class of
its input. -/
theorem torusDampedSemigroup_congr_ae {d : ℕ} {lam γ t : ℝ} (ht : 0 < t)
    {f g : UnitAddTorus (Fin d) → ℝ} (hfg : f =ᵐ[volume] g) (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ t f x = torusDampedSemigroup lam γ t g x := by
  rw [torusDampedSemigroup_pos ht, torusDampedSemigroup_pos ht]
  congr 1; exact integral_congr_ae (hfg.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Monotonicity of `torusDampedSemigroup` for a.e.-ordered integrable functions at `t > 0`. -/
theorem torusDampedSemigroup_mono_ae {d : ℕ} {lam γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    {f g : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hle : f ≤ᵐ[volume] g) (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ t f x ≤ torusDampedSemigroup lam γ t g x := by
  rw [torusDampedSemigroup_pos ht, torusDampedSemigroup_pos ht]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae
    (integrable_torusHeatKernel_mul (by positivity) hf x)
    (integrable_torusHeatKernel_mul (by positivity) hg x)
    (hle.mono fun y hy ↦ mul_le_mul_of_nonneg_left hy
      (UnitAddTorus.torusHeatKernel_pos (by positivity) _).le)) (Real.exp_pos _).le

/-- Pointwise monotonicity of `torusDampedSemigroup` for `t ≥ 0`. -/
theorem torusDampedSemigroup_mono {d : ℕ} {lam γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    {f g : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hle : ∀ y, f y ≤ g y) (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ t f x ≤ torusDampedSemigroup lam γ t g x := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using hle x
  · exact torusDampedSemigroup_mono_ae hγ ht hf hg (ae_of_all _ hle) x

/-- Pointwise `L^∞` contraction bound for `torusDampedSemigroup` with a.e.-bounded data at
`t > 0`. -/
theorem abs_torusDampedSemigroup_le_of_ae {d : ℕ} {lam γ t M : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    {f : UnitAddTorus (Fin d) → ℝ} (hM : ∀ᵐ y, |f y| ≤ M) (x : UnitAddTorus (Fin d)) :
    |torusDampedSemigroup lam γ t f x| ≤ Real.exp (-lam * t) * M := by
  rw [torusDampedSemigroup_pos ht, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hKint : Integrable fun y : UnitAddTorus (Fin d) ↦
      UnitAddTorus.torusHeatKernel d (γ * t / 2) (x - y) * M :=
    (((UnitAddTorus.continuous_torusHeatKernel (by positivity)).comp
      (continuous_const.sub continuous_id)).mul_const M).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  calc |∫ y : UnitAddTorus (Fin d), UnitAddTorus.torusHeatKernel d (γ * t / 2) (x - y) * f y|
      ≤ ∫ y : UnitAddTorus (Fin d), UnitAddTorus.torusHeatKernel d (γ * t / 2) (x - y) * M := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hKint (hM.mono fun y hy ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (UnitAddTorus.torusHeatKernel_pos (by positivity) _)]
        exact mul_le_mul_of_nonneg_left hy (UnitAddTorus.torusHeatKernel_pos (by positivity) _).le
    _ = M := by
        rw [integral_mul_const,
          integral_sub_left_eq_self (UnitAddTorus.torusHeatKernel d (γ * t / 2)) volume x,
          UnitAddTorus.integral_torusHeatKernel (by positivity), one_mul]

/-- Pointwise `L^∞` contraction bound for `torusDampedSemigroup` for `t ≥ 0`. -/
theorem abs_torusDampedSemigroup_le {d : ℕ} {lam γ t M : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    {f : UnitAddTorus (Fin d) → ℝ} (hM : ∀ y, |f y| ≤ M) (x : UnitAddTorus (Fin d)) :
    |torusDampedSemigroup lam γ t f x| ≤ Real.exp (-lam * t) * M := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using hM x
  · exact abs_torusDampedSemigroup_le_of_ae hγ ht (ae_of_all _ hM) x

/-- Bridge relating `torusDampedSemigroup` on the torus to Euclidean Gaussian convolution
with `TauCeti.heatKernel (γ * t / 2)`. -/
theorem torusDampedSemigroup_eq_integral_heatKernel {d : ℕ} {lam γ t M : ℝ}
    (hγ : 0 < γ) (ht : 0 < t) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f) (hM : ∀ᵐ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    torusDampedSemigroup lam γ t f (torusProj x) =
      Real.exp (-lam * t) *
        (TauCeti.heatKernel (γ * t / 2) ⋆
          (fun w : EuclideanSpace ℝ (Fin d) ↦ f (torusProj w))) x := by
  rw [torusDampedSemigroup_pos ht,
    integral_torusHeatKernel_mul_eq_heatKernel_conv (by positivity) hf hM x]

/-- Explicit Euclidean integral representation of `torusDampedSemigroup` for `t > 0`. -/
theorem torusDampedSemigroup_eq_integral_heatKernel_sub {d : ℕ} {lam γ t M : ℝ}
    (hγ : 0 < γ) (ht : 0 < t) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f) (hM : ∀ᵐ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    torusDampedSemigroup lam γ t f (torusProj x) =
      Real.exp (-lam * t) *
        ∫ y : EuclideanSpace ℝ (Fin d),
          TauCeti.heatKernel (γ * t / 2) (x - y) * f (torusProj y) := by
  rw [torusDampedSemigroup_eq_integral_heatKernel hγ ht hf hM x, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  congr 1
  have hsub := integral_sub_left_eq_self
    (fun w ↦ TauCeti.heatKernel (γ * t / 2) w * f (torusProj (x - w))) volume x
  simpa [sub_sub_cancel] using hsub.symm

/-- Spatial continuity of `torusDampedSemigroup lam γ t f` for `t > 0` and integrable `f`. -/
theorem continuous_torusDampedSemigroup_space {d : ℕ} {lam γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f) :
    Continuous (torusDampedSemigroup lam γ t f) := by
  rw [show torusDampedSemigroup lam γ t f = fun x ↦ Real.exp (-lam * t) *
      ∫ y : UnitAddTorus (Fin d), UnitAddTorus.torusHeatKernel d (γ * t / 2) (x - y) * f y from
    funext fun x ↦ torusDampedSemigroup_pos ht f x]
  set K : C(UnitAddTorus (Fin d), ℝ) :=
    ⟨UnitAddTorus.torusHeatKernel d (γ * t / 2),
      UnitAddTorus.continuous_torusHeatKernel (by positivity)⟩
  refine continuous_const.mul (continuous_of_dominated (bound := fun y ↦ ‖K‖ * |f y|)
    (fun x ↦ ((K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (K.norm_coe_le_norm (x - y)) (abs_nonneg _))
    (hf.norm.const_mul ‖K‖)
    (ae_of_all _ fun y ↦ (K.continuous.comp (continuous_id.sub continuous_const)).mul
      continuous_const))

/-- Semigroup composition property `S_s^{λ, γ} (S_t^{λ, γ} f) = S_{s + t}^{λ, γ} f` for
`s, t ≥ 0` and integrable `f`. -/
theorem torusDampedSemigroup_add {d : ℕ} {lam γ s t : ℝ} (hγ : 0 < γ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) {f : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f)
    (x : UnitAddTorus (Fin d)) :
    torusDampedSemigroup lam γ s (torusDampedSemigroup lam γ t f) x =
      torusDampedSemigroup lam γ (s + t) f x := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  rcases ht.eq_or_lt with rfl | ht
  · simp [torusDampedSemigroup_zero_eq]
  rw [torusDampedSemigroup_pos hs, torusDampedSemigroup_pos (add_pos hs ht)]
  have hinner (z : UnitAddTorus (Fin d)) :
      UnitAddTorus.torusHeatKernel d (γ * s / 2) (x - z) * torusDampedSemigroup lam γ t f z =
        Real.exp (-lam * t) *
          ∫ y : UnitAddTorus (Fin d),
            UnitAddTorus.torusHeatKernel d (γ * s / 2) (x - z) *
              UnitAddTorus.torusHeatKernel d (γ * t / 2) (z - y) * f y := by
    rw [torusDampedSemigroup_pos ht, mul_left_comm, ← integral_const_mul]
    congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  simp_rw [hinner, integral_const_mul, ← mul_assoc, ← Real.exp_add,
    show -lam * s + -lam * t = -lam * (s + t) by ring]
  congr 1
  set Ks : C(UnitAddTorus (Fin d), ℝ) :=
    ⟨UnitAddTorus.torusHeatKernel d (γ * s / 2),
      UnitAddTorus.continuous_torusHeatKernel (by positivity)⟩
  set Kt : C(UnitAddTorus (Fin d), ℝ) :=
    ⟨UnitAddTorus.torusHeatKernel d (γ * t / 2),
      UnitAddTorus.continuous_torusHeatKernel (by positivity)⟩
  have hprod_int : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
      UnitAddTorus.torusHeatKernel d (γ * s / 2) (x - p.1) *
        UnitAddTorus.torusHeatKernel d (γ * t / 2) (p.1 - p.2) * f p.2) (volume.prod volume) :=
    ((integrable_const (‖Ks‖ * ‖Kt‖)).mul_prod hf.norm).mono'
      ((((Ks.continuous.comp (continuous_const.sub continuous_fst)).mul
        (Kt.continuous.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable).mul
          hf.aestronglyMeasurable.comp_snd)
      (ae_of_all _ fun ⟨z, y⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (Ks.norm_coe_le_norm _) (Kt.norm_coe_le_norm _) (abs_nonneg _)
            (norm_nonneg _)) (abs_nonneg _))
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [integral_mul_const,
    torusHeatKernel_conv_torusHeatKernel (by positivity) (by positivity) x y,
    show γ * s / 2 + γ * t / 2 = γ * (s + t) / 2 by ring]

/-- Joint continuity of `(t, x) ↦ torusDampedSemigroup lam γ t f x` on `(0, ∞) × 𝕋^d` for
integrable `f`. -/
theorem continuousOn_torusDampedSemigroup {d : ℕ} {lam γ : ℝ} (hγ : 0 < γ)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f) :
    ContinuousOn
      (fun p : ℝ × UnitAddTorus (Fin d) ↦ torusDampedSemigroup lam γ p.1 f p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    isOpen_Ioi.prod isOpen_univ
  rw [hopen.continuousOn_iff]
  intro ⟨t₀, x₀⟩ ⟨ht₀', _⟩
  have ht₀ : 0 < t₀ := ht₀'
  have hK : ContinuousOn
      (fun q : (ℝ × UnitAddTorus (Fin d)) × UnitAddTorus (Fin d) ↦
        UnitAddTorus.torusHeatKernel d (γ * q.1.1 / 2) (q.1.2 - q.2))
      ((Icc (t₀ / 2) (2 * t₀) ×ˢ univ) ×ˢ univ) :=
    (continuousOn_torusHeatKernel d).comp
      (f := fun q : (ℝ × UnitAddTorus (Fin d)) × UnitAddTorus (Fin d) ↦
        (γ * q.1.1 / 2, q.1.2 - q.2)) (by fun_prop) fun q hq ↦
      ⟨mem_Ioi.2 (by have hq0 : 0 < q.1.1 := lt_of_lt_of_le (half_pos ht₀) hq.1.1.1; positivity),
        trivial⟩
  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc.prod isCompact_univ).prod isCompact_univ).exists_bound_of_continuousOn hK
  have hmem : Icc (t₀ / 2) (2 * t₀) ×ˢ (univ : Set (UnitAddTorus (Fin d))) ∈ 𝓝 (t₀, x₀) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem
  have hint_cont : ContinuousAt
      (fun p : ℝ × UnitAddTorus (Fin d) ↦
        ∫ y : UnitAddTorus (Fin d),
          UnitAddTorus.torusHeatKernel d (γ * p.1 / 2) (p.2 - y) * f y) (t₀, x₀) := by
    refine continuousAt_of_dominated (bound := fun y ↦ C * |f y|) ?_ ?_ (hf.norm.const_mul C) ?_
    · filter_upwards [hmem] with p hp
      have hp0 : 0 < p.1 := lt_of_lt_of_le (half_pos ht₀) hp.1.1
      exact (((UnitAddTorus.continuous_torusHeatKernel (by positivity)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf.aestronglyMeasurable
    · filter_upwards [hmem] with p hp
      exact ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hC (p, y) ⟨hp, trivial⟩) (abs_nonneg _)
    · refine ae_of_all _ fun y ↦ ?_
      have hsub_ca : ContinuousAt
          (fun p : ℝ × UnitAddTorus (Fin d) ↦ (γ * p.1 / 2, p.2 - y)) (t₀, x₀) := by fun_prop
      have hker_ca : ContinuousAt
          (fun q : ℝ × UnitAddTorus (Fin d) ↦ UnitAddTorus.torusHeatKernel d q.1 q.2)
          ((fun p : ℝ × UnitAddTorus (Fin d) ↦ (γ * p.1 / 2, p.2 - y)) (t₀, x₀)) :=
        (continuousOn_torusHeatKernel d).continuousAt
          (hopen.mem_nhds ⟨mem_Ioi.2 (by positivity), trivial⟩)
      exact (Filter.Tendsto.comp hker_ca hsub_ca).mul continuousAt_const
  refine ((by fun_prop : ContinuousAt (fun p : ℝ × UnitAddTorus (Fin d) ↦
      Real.exp (-lam * p.1)) (t₀, x₀)).mul hint_cont).congr ?_
  filter_upwards [prod_mem_nhds (Ioi_mem_nhds ht₀) univ_mem] with ⟨t, x⟩ ⟨ht, _⟩
  exact (torusDampedSemigroup_pos ht f x).symm

/-- Uniform convergence `S_t^{λ, γ} f → f` on `UnitAddTorus (Fin d)` as `t → 0⁺` for continuous
`f`. -/
theorem tendstoUniformly_torusDampedSemigroup {d : ℕ} (lam : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : Continuous f) :
    TendstoUniformly (fun t ↦ torusDampedSemigroup lam γ t f) f (𝓝[>] 0) := by
  set M : ℝ := ‖(⟨f, hf⟩ : C(UnitAddTorus (Fin d), ℝ))‖
  have hM : ∀ z, |f z| ≤ M := fun z ↦ (ContinuousMap.mk f hf).norm_coe_le_norm z
  set g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ f (torusProj x), hf.comp (continuous_torusProj d)⟩ (2 * M) fun x y ↦ by
        rw [Real.dist_eq]
        calc |f (torusProj x) - f (torusProj y)|
            ≤ |f (torusProj x)| + |f (torusProj y)| := abs_sub _ _
          _ ≤ 2 * M := by linarith [hM (torusProj x), hM (torusProj y)]
  have hunif_K := TauCeti.tendstoUniformly_heatKernel_convolution g
    ((CompactSpace.uniformContinuous_of_continuous hf).comp
      (lipschitzWith_torusProj d).uniformContinuous)
  have hscale : Tendsto (fun t : ℝ ↦ γ * t / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
      mem_Ioi.2 (by positivity)⟩
    simpa [ContinuousWithinAt] using
      (by fun_prop : Continuous fun t : ℝ ↦ γ * t / 2).continuousWithinAt (s := Ioi 0) (x := 0)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) (𝓝[>] 0) (𝓝 1) := by
    simpa [ContinuousWithinAt] using
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-lam * t)).continuousWithinAt
        (s := Ioi 0) (x := 0)
  rw [Metric.tendstoUniformly_iff] at hunif_K ⊢
  intro ε hε
  have hev1 := hscale.eventually (hunif_K (ε / 4) (by positivity))
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |Real.exp (-lam * t) - 1| * M < ε / 2 :=
    (show Tendsto (fun t : ℝ ↦ |Real.exp (-lam * t) - 1| * M) (𝓝[>] 0) (𝓝 0) by
      simpa using ((hexp.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).mul_const M).eventually
      (gt_mem_nhds (half_pos hε))
  have hev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.exp (-lam * t) < 2 :=
    hexp.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hev1, hev2, hev3] with t (ht : 0 < t) hK hE hE2 z
  obtain ⟨x, rfl⟩ := surjective_torusProj d z
  rw [Real.dist_eq, torusDampedSemigroup_eq_integral_heatKernel hγ ht hf.aestronglyMeasurable
    (ae_of_all _ hM) x]
  have hK' : |(TauCeti.heatKernel (γ * t / 2) ⋆ ⇑g) x - f (torusProj x)| < ε / 4 := by
    simpa [Real.dist_eq, abs_sub_comm, g] using hK x
  change |f (torusProj x) - Real.exp (-lam * t) * (TauCeti.heatKernel (γ * t / 2) ⋆ ⇑g) x| < ε
  rw [show f (torusProj x) - Real.exp (-lam * t) * (TauCeti.heatKernel (γ * t / 2) ⋆ ⇑g) x =
      Real.exp (-lam * t) * (f (torusProj x) - (TauCeti.heatKernel (γ * t / 2) ⋆ ⇑g) x) +
        (1 - Real.exp (-lam * t)) * f (torusProj x) by ring]
  calc |Real.exp (-lam * t) * (f (torusProj x) - (TauCeti.heatKernel (γ * t / 2) ⋆ ⇑g) x) +
          (1 - Real.exp (-lam * t)) * f (torusProj x)|
      ≤ Real.exp (-lam * t) * |f (torusProj x) - (TauCeti.heatKernel (γ * t / 2) ⋆ ⇑g) x| +
          |Real.exp (-lam * t) - 1| * |f (torusProj x)| :=
        (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos (Real.exp_pos _)])
          (by rw [abs_mul, abs_sub_comm]))
    _ < 2 * (ε / 4) + ε / 2 := add_lt_add
        (by rw [abs_sub_comm]; exact mul_lt_mul'' hE2 hK' (Real.exp_pos _).le (abs_nonneg _))
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)) hE)
    _ = ε := by ring

/-- Joint continuity of `(t, x) ↦ torusDampedSemigroup lam γ t f x` on `[0, ∞) × 𝕋^d` for
continuous `f`. -/
theorem continuousOn_torusDampedSemigroup_Ici {d : ℕ} {lam γ : ℝ} (hγ : 0 < γ)
    {f : UnitAddTorus (Fin d) → ℝ} (hf : Continuous f) :
    ContinuousOn
      (fun p : ℝ × UnitAddTorus (Fin d) ↦ torusDampedSemigroup lam γ p.1 f p.2)
      (Ici (0 : ℝ) ×ˢ univ) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  rcases eq_or_lt_of_le (mem_Ici.1 ht₀) with rfl | ht₀
  · rw [ContinuousWithinAt, torusDampedSemigroup_zero, Metric.tendsto_nhds]
    intro ε hε
    have hunif := Metric.tendstoUniformly_iff.1 (tendstoUniformly_torusDampedSemigroup lam hγ hf)
      (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff] at hunif
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 hunif
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.1 hf.continuousAt (ε / 2) (half_pos hε)
    have hmem : (Ico (0 : ℝ) δ₁ ×ˢ ball x₀ δ₂) ∈ 𝓝[Ici (0 : ℝ) ×ˢ univ] (0, x₀) :=
      mem_nhdsWithin.2 ⟨Iio δ₁ ×ˢ ball x₀ δ₂, isOpen_Iio.prod isOpen_ball,
        ⟨hδ₁, mem_ball_self hδ₂⟩, fun ⟨_, _⟩ ⟨⟨ht1, hx⟩, ⟨ht0, _⟩⟩ ↦ ⟨⟨ht0, ht1⟩, hx⟩⟩
    filter_upwards [hmem] with ⟨t, x⟩ ⟨⟨ht0, ht1⟩, hx⟩
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · rw [torusDampedSemigroup_zero]; exact (h2 hx).trans (half_lt_self hε)
    · have ht_ball : dist t 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos htpos]; exact ht1
      calc dist (torusDampedSemigroup lam γ t f x) (f x₀)
          ≤ dist (torusDampedSemigroup lam γ t f x) (f x) + dist (f x) (f x₀) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact h1 ht_ball htpos x) (h2 hx)
        _ = ε := add_halves ε
  · exact ((isOpen_Ioi.prod isOpen_univ).continuousOn_iff.1
      (continuousOn_torusDampedSemigroup hγ
        (hf.integrable_of_hasCompactSupport (.of_compactSpace _)))
      ⟨ht₀, trivial⟩).continuousWithinAt

end Papers.arxiv_2302_09866
