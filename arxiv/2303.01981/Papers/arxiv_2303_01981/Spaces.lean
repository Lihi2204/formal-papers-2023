module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runzhe Zhang, Hua Wang, "Several
   inequalities concerning interpolation in classical Fourier analysis", arXiv:2303.01981,
   https://arxiv.org/abs/2303.01981. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Function Spaces on Euclidean Space: Axis-Parallel Cubes, Weak Lebesgue, and BMO

This module formalizes axis-parallel cubes, the weak Lebesgue spaces $WL^p(\mathbb{R}^n)$, and
the cube-based bounded mean oscillation space $\mathrm{BMO}(\mathbb{R}^n)$ on
`EuclideanSpace ℝ (Fin n)` equipped with Lebesgue measure (`volume`) from Runzhe Zhang and Hua
Wang, *Several inequalities concerning interpolation in classical Fourier analysis*
(`arXiv:2303.01981`), together with their bridges to `Mathlib`, `TauCeti`, and `PaperLib` in
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.01981».openCube`, `Papers.«arxiv-2303.01981».closedCube`,
  `Papers.«arxiv-2303.01981».halfOpenCube`, `Papers.«arxiv-2303.01981».IsAxisCube`,
  `Papers.«arxiv-2303.01981».cubeAvg`: axis-parallel cubes in `EuclideanSpace ℝ (Fin n)`, exact
  Lebesgue volume formulas, almost-everywhere equivalence between open, half-open, dyadic, and
  closed cubes, and integral averages over cubes.
* `Papers.«arxiv-2303.01981».distFun`, `Papers.«arxiv-2303.01981».eWeakLp`,
  `Papers.«arxiv-2303.01981».weakLpNorm`, `Papers.«arxiv-2303.01981».MemWeakLp`: distribution
  function and weak Lebesgue space $WL^p(\mathbb{R}^n)$, exact bridge `eWeakLp_eq_eLorentzNorm` to
  `MeasureTheory.eLorentzNorm`, tail bounds, and Chebyshev embedding $L^p(\mathbb{R}^n) \subseteq
  WL^p(\mathbb{R}^n)$ (`eWeakLp_le_eLpNorm`, `MemLp.memWeakLp`, `weakLpNorm_le_lpNorm`).
* `Papers.«arxiv-2303.01981».eCubeBMO`, `Papers.«arxiv-2303.01981».cubeBMONorm`,
  `Papers.«arxiv-2303.01981».MemCubeBMO`: cube-based bounded mean oscillation space
  $\mathrm{BMO}(\mathbb{R}^n)$, exact bridge `eCubeBMO_eq_bmoSeminorm` and
  `memCubeBMO_iff_memBMO_comp_toLp` to `TauCeti.bmoSeminorm` and `TauCeti.MemBMO`, closed-cube
  characterization, Lipschitz post-composition, vanishing modulo constants, and the embedding
  $L^\infty(\mathbb{R}^n) \subseteq \mathrm{BMO}(\mathbb{R}^n)$.

## Source correspondence

* `main.tex`, Section 1 (lines 107–136).
-/

public section

open Filter MeasureTheory Metric Set WithLp
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_01981

/-! ### 1. Axis-Parallel Cubes in `EuclideanSpace ℝ (Fin n)` -/

section Cubes

private theorem map_volume_ofLp_eq (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).map
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm = (1 : ℝ≥0∞) • volume := by
  rw [one_smul]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).map_eq

/-- The open axis-parallel cube in `EuclideanSpace ℝ (Fin n)` with coordinate centre `c` and
half-side `r`, i.e. the preimage under `WithLp.ofLp` of the sup-norm open ball `Metric.ball c r`. -/
@[expose, nolint defsWithUnderscore]
def openCube {n : ℕ} (c : Fin n → ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  WithLp.ofLp ⁻¹' Metric.ball c r

/-- The closed axis-parallel cube in `EuclideanSpace ℝ (Fin n)` with coordinate centre `c` and
half-side `r`, i.e. the preimage under `WithLp.ofLp` of `Metric.closedBall c r`. -/
@[expose, nolint defsWithUnderscore]
def closedCube {n : ℕ} (c : Fin n → ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  WithLp.ofLp ⁻¹' Metric.closedBall c r

/-- The half-open axis-parallel cube $\prod_{i=1}^n [a_i, a_i + L)$ in `EuclideanSpace ℝ (Fin n)`
with lower corner `a` and side length `L`. -/
@[expose, nolint defsWithUnderscore]
def halfOpenCube {n : ℕ} (a : Fin n → ℝ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, a i ≤ x.ofLp i ∧ x.ofLp i < a i + L}

/-- Predicate stating that `Q` is a nondegenerate measurable axis-parallel cube in
`EuclideanSpace ℝ (Fin n)`: a measurable set sandwiched between `openCube c r` and `closedCube c r`
for some centre `c : Fin n → ℝ` and positive half-side `r > 0`. -/
@[expose, nolint defsWithUnderscore]
def IsAxisCube {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (c : Fin n → ℝ) (r : ℝ), 0 < r ∧ MeasurableSet Q ∧ openCube c r ⊆ Q ∧ Q ⊆ closedCube c r

/-- Definitional unfolding of `openCube`. -/
theorem openCube_def {n : ℕ} (c : Fin n → ℝ) (r : ℝ) :
    openCube c r = WithLp.ofLp ⁻¹' Metric.ball c r := rfl

/-- Definitional unfolding of `closedCube`. -/
theorem closedCube_def {n : ℕ} (c : Fin n → ℝ) (r : ℝ) :
    closedCube c r = WithLp.ofLp ⁻¹' Metric.closedBall c r := rfl

/-- Definitional unfolding of `halfOpenCube`. -/
theorem halfOpenCube_def {n : ℕ} (a : Fin n → ℝ) (L : ℝ) :
    halfOpenCube a L = {x | ∀ i, a i ≤ x.ofLp i ∧ x.ofLp i < a i + L} := rfl

/-- Definitional unfolding of `IsAxisCube`. -/
theorem isAxisCube_def {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n))) :
    IsAxisCube Q = ∃ (c : Fin n → ℝ) (r : ℝ),
      0 < r ∧ MeasurableSet Q ∧ openCube c r ⊆ Q ∧ Q ⊆ closedCube c r := rfl

/-- Membership characterization for `IsAxisCube`. -/
@[grind =]
theorem isAxisCube_iff {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))} :
    IsAxisCube Q ↔ ∃ (c : Fin n → ℝ) (r : ℝ),
      0 < r ∧ MeasurableSet Q ∧ openCube c r ⊆ Q ∧ Q ⊆ closedCube c r := Iff.rfl

/-- `openCube c r` is measurable. -/
theorem measurableSet_openCube {n : ℕ} (c : Fin n → ℝ) (r : ℝ) :
    MeasurableSet (openCube c r) :=
  measurableSet_ball.preimage (PiLp.continuous_ofLp 2 _).measurable

/-- `closedCube c r` is measurable. -/
theorem measurableSet_closedCube {n : ℕ} (c : Fin n → ℝ) (r : ℝ) :
    MeasurableSet (closedCube c r) :=
  measurableSet_closedBall.preimage (PiLp.continuous_ofLp 2 _).measurable

/-- `closedCube c r` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_closedCube {n : ℕ} (c : Fin n → ℝ) (r : ℝ) :
    IsCompact (closedCube c r) := by
  have heq : closedCube c r = WithLp.toLp 2 '' Metric.closedBall c r := by
    ext x
    simp only [closedCube, mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, WithLp.toLp_ofLp 2 x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  rw [heq]
  exact (isCompact_closedBall c r).image (PiLp.continuous_toLp 2 _)

private theorem halfOpenCube_eq_preimage_pi {n : ℕ} (a : Fin n → ℝ) (L : ℝ) :
    halfOpenCube a L = WithLp.ofLp ⁻¹' (univ.pi fun i ↦ Ico (a i) (a i + L)) := by
  ext x
  simp [halfOpenCube]

/-- `halfOpenCube a L` is measurable. -/
theorem measurableSet_halfOpenCube {n : ℕ} (a : Fin n → ℝ) (L : ℝ) :
    MeasurableSet (halfOpenCube a L) := by
  rw [halfOpenCube_eq_preimage_pi]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 _).measurable

/-- An open cube of positive half-side `r > 0` is an axis-parallel cube. -/
theorem isAxisCube_openCube {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    IsAxisCube (openCube c r) :=
  ⟨c, r, hr, measurableSet_openCube c r, Subset.rfl, preimage_mono ball_subset_closedBall⟩

/-- A closed cube of positive half-side `r > 0` is an axis-parallel cube. -/
theorem isAxisCube_closedCube {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    IsAxisCube (closedCube c r) :=
  ⟨c, r, hr, measurableSet_closedCube c r, preimage_mono ball_subset_closedBall, Subset.rfl⟩

/-- A half-open cube of positive side length `L > 0` is an axis-parallel cube. -/
theorem isAxisCube_halfOpenCube {n : ℕ} (a : Fin n → ℝ) {L : ℝ} (hL : 0 < L) :
    IsAxisCube (halfOpenCube a L) := by
  refine ⟨fun i ↦ a i + L / 2, L / 2, half_pos hL, measurableSet_halfOpenCube a L, ?_, ?_⟩
  · intro x hx
    rw [openCube, mem_preimage, mem_ball, dist_pi_lt_iff (half_pos hL)] at hx
    intro i
    have hi := hx i
    rw [Real.dist_eq, abs_sub_lt_iff] at hi
    constructor <;> linarith
  · intro x hx
    rw [closedCube, mem_preimage, mem_closedBall, dist_pi_le_iff (half_pos hL).le]
    intro i
    have hi := hx i
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith

/-- The preimage in `EuclideanSpace ℝ (Fin n)` of any dyadic cube `TauCeti.dyadicCube k m` is an
axis-parallel cube. -/
theorem isAxisCube_preimage_dyadicCube {n : ℕ} (k : ℤ) (m : Fin n → ℤ) :
    IsAxisCube (WithLp.ofLp ⁻¹' TauCeti.dyadicCube k m) := by
  have hr : (0 : ℝ) < (2 : ℝ) ^ k / 2 := half_pos (zpow_pos two_pos k)
  refine ⟨fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k, 2 ^ k / 2, hr,
    (TauCeti.measurableSet_dyadicCube k m).preimage (PiLp.continuous_ofLp 2 _).measurable,
    preimage_mono (TauCeti.ball_subset_dyadicCube k m),
    preimage_mono (TauCeti.dyadicCube_subset_closedBall k m)⟩

/-- Every axis-parallel cube is measurable. -/
theorem IsAxisCube.measurableSet {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) :
    MeasurableSet Q := by
  obtain ⟨_, _, _, hmeas, _, _⟩ := hQ
  exact hmeas

/-- Every axis-parallel cube is nonempty. -/
theorem IsAxisCube.nonempty {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) :
    Q.Nonempty := by
  obtain ⟨c, r, hr, _, hopen, _⟩ := hQ
  refine ⟨WithLp.toLp 2 c, hopen ?_⟩
  simp [openCube, hr]

/-- The Lebesgue volume of `openCube c r` for `r > 0` is `(2 * r) ^ n`. -/
theorem volume_openCube {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (openCube c r) = ENNReal.ofReal ((2 * r) ^ n) := by
  simpa [openCube] using EuclideanSpace.measure_preimage_ofLp_ball (map_volume_ofLp_eq n) c hr

/-- The Lebesgue volume of `closedCube c r` for `r ≥ 0` is `(2 * r) ^ n`. -/
theorem volume_closedCube {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedCube c r) = ENNReal.ofReal ((2 * r) ^ n) := by
  simpa [closedCube] using
    EuclideanSpace.measure_preimage_ofLp_closedBall (map_volume_ofLp_eq n) c hr

/-- The Lebesgue volume of `halfOpenCube a L` for `L ≥ 0` is `L ^ n`. -/
theorem volume_halfOpenCube {n : ℕ} (a : Fin n → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    volume (halfOpenCube a L) = ENNReal.ofReal (L ^ n) := by
  rw [halfOpenCube_eq_preimage_pi,
    EuclideanSpace.measure_preimage_ofLp (map_volume_ofLp_eq n), one_mul, Real.volume_pi_Ico]
  simp [add_sub_cancel_left, ENNReal.ofReal_pow hL]

/-- Up to a Lebesgue null set, `openCube c r` and `closedCube c r` coincide for `r > 0`. -/
theorem openCube_ae_eq_closedCube {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    openCube c r =ᵐ[volume] closedCube c r := by
  refine MeasureTheory.ae_eq_of_subset_of_measure_ge (preimage_mono ball_subset_closedBall) ?_
    (measurableSet_openCube c r).nullMeasurableSet ?_
  · rw [volume_closedCube c hr.le, volume_openCube c hr]
  · rw [volume_closedCube c hr.le]
    exact ENNReal.ofReal_ne_top

/-- Every axis-parallel cube coincides `volume`-a.e. with a closed cube `closedCube c r` (`r > 0`)
and has volume `ENNReal.ofReal ((2 * r) ^ n)`. -/
theorem IsAxisCube.exists_ae_eq_closedCube {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsAxisCube Q) :
    ∃ (c : Fin n → ℝ) (r : ℝ), 0 < r ∧ Q =ᵐ[volume] closedCube c r ∧
      volume Q = ENNReal.ofReal ((2 * r) ^ n) := by
  obtain ⟨c, r, hr, hmeas, hopen, hclosed⟩ := hQ
  have hvol : volume Q = ENNReal.ofReal ((2 * r) ^ n) :=
    le_antisymm ((measure_mono hclosed).trans_eq (volume_closedCube c hr.le))
      ((volume_openCube c hr).symm.trans_le (measure_mono hopen))
  refine ⟨c, r, hr, ?_, hvol⟩
  refine MeasureTheory.ae_eq_of_subset_of_measure_ge hclosed ?_ hmeas.nullMeasurableSet ?_
  · rw [volume_closedCube c hr.le, hvol]
  · rw [volume_closedCube c hr.le]
    exact ENNReal.ofReal_ne_top

/-- Every axis-parallel cube coincides `volume`-a.e. with an open cube `openCube c r` (`r > 0`)
and has volume `ENNReal.ofReal ((2 * r) ^ n)`. -/
theorem IsAxisCube.exists_ae_eq_openCube {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsAxisCube Q) :
    ∃ (c : Fin n → ℝ) (r : ℝ), 0 < r ∧ Q =ᵐ[volume] openCube c r ∧
      volume Q = ENNReal.ofReal ((2 * r) ^ n) := by
  obtain ⟨c, r, hr, hae, hvol⟩ := hQ.exists_ae_eq_closedCube
  exact ⟨c, r, hr, hae.trans (openCube_ae_eq_closedCube c hr).symm, hvol⟩

/-- Every axis-parallel cube has strictly positive Lebesgue volume. -/
theorem IsAxisCube.volume_pos {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) :
    0 < volume Q := by
  obtain ⟨_, r, hr, _, hvol⟩ := hQ.exists_ae_eq_closedCube
  rw [hvol]
  exact ENNReal.ofReal_pos.2 (by positivity)

/-- Every axis-parallel cube has nonzero Lebesgue volume. -/
theorem IsAxisCube.volume_ne_zero {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsAxisCube Q) : volume Q ≠ 0 :=
  hQ.volume_pos.ne'

/-- Every axis-parallel cube has finite Lebesgue volume (`< ∞`). -/
theorem IsAxisCube.volume_lt_top {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) :
    volume Q < ∞ := by
  obtain ⟨_, _, _, _, hvol⟩ := hQ.exists_ae_eq_closedCube
  rw [hvol]
  exact ENNReal.ofReal_lt_top

/-- Every axis-parallel cube has Lebesgue volume `≠ ∞`. -/
theorem IsAxisCube.volume_ne_top {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) :
    volume Q ≠ ∞ :=
  hQ.volume_lt_top.ne

/-- Every axis-parallel cube has strictly positive real Lebesgue volume `volume.real Q`. -/
theorem IsAxisCube.volumeReal_pos {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsAxisCube Q) : 0 < volume.real Q :=
  ENNReal.toReal_pos hQ.volume_ne_zero hQ.volume_ne_top

/-- The integral mean $f_Q = \frac{1}{|Q|} \int_Q f(y)\,dy$ of a real-valued function `f` over a set
`Q` in `EuclideanSpace ℝ (Fin n)` with respect to Lebesgue measure. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cubeAvg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ⨍ y in Q, f y ∂volume

/-- Definitional unfolding of `cubeAvg`. -/
theorem cubeAvg_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin n))) :
    cubeAvg f Q = ⨍ y in Q, f y ∂volume := rfl

/-- Explicit Bochner-integral formula for `cubeAvg`. -/
theorem cubeAvg_eq_inv_volumeReal_mul_integral {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin n))) :
    cubeAvg f Q = (volume.real Q)⁻¹ * ∫ y in Q, f y ∂volume := by
  rw [cubeAvg_def, setAverage_eq, smul_eq_mul]

/-- `cubeAvg` depends on the domain `Q` only up to `volume`-null symmetric difference. -/
theorem cubeAvg_congr_set {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin n))} (hQ : Q₁ =ᵐ[volume] Q₂) :
    cubeAvg f Q₁ = cubeAvg f Q₂ := by
  rw [cubeAvg_eq_inv_volumeReal_mul_integral, cubeAvg_eq_inv_volumeReal_mul_integral,
    measureReal_def, measureReal_def, measure_congr hQ, setIntegral_congr_set hQ]

/-- The integral mean of a constant `b` over any axis-parallel cube `Q` equals `b`. -/
theorem cubeAvg_const {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) (b : ℝ) :
    cubeAvg (fun _ ↦ b) Q = b :=
  setAverage_const hQ.volume_ne_zero hQ.volume_ne_top b

end Cubes

/-! ### 2. Distribution Function and Weak Lebesgue Space `WL^p(ℝ^n)` -/

section WeakLp

/-- The distribution function $d_f(\lambda) = |\{x \in \mathbb{R}^n : |f(x)| > \lambda\}|$ of
`f : EuclideanSpace ℝ (Fin n) → ℝ` with respect to Lebesgue measure. -/
@[expose, nolint defsWithUnderscore]
noncomputable def distFun {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) : ℝ≥0∞ :=
  volume {x | lam < |f x|}

/-- The extended weak-$L^p$ quasinorm $\sup_{\lambda > 0} \lambda \, d_f(\lambda)^{1/p}$ on
`EuclideanSpace ℝ (Fin n)` valued in `ℝ≥0∞`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eWeakLp {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ⨆ lam ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal lam * (distFun f lam) ^ (1 / p)

/-- The real-valued weak-$L^p$ quasinorm
$\|f\|_{WL^p} = (\mathrm{eWeakLp}\;f\;p).\mathrm{toReal}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def weakLpNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) : ℝ :=
  (eWeakLp f p).toReal

/-- Membership in the weak Lebesgue space $WL^p(\mathbb{R}^n)$: `f` is `volume`-a.e. strongly
measurable and has finite extended weak-$L^p$ quasinorm `eWeakLp f p < ∞`. -/
@[expose, nolint defsWithUnderscore]
def MemWeakLp {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) : Prop :=
  MeasureTheory.AEStronglyMeasurable f volume ∧ eWeakLp f p < ∞

/-- Definitional unfolding of `distFun`. -/
theorem distFun_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) :
    distFun f lam = volume {x | lam < |f x|} := rfl

/-- Definitional unfolding of `eWeakLp`. -/
theorem eWeakLp_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) :
    eWeakLp f p = ⨆ lam ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal lam * (distFun f lam) ^ (1 / p) := rfl

/-- Definitional unfolding of `weakLpNorm`. -/
theorem weakLpNorm_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) :
    weakLpNorm f p = (eWeakLp f p).toReal := rfl

/-- Definitional unfolding of `MemWeakLp`. -/
theorem memWeakLp_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) :
    MemWeakLp f p = (MeasureTheory.AEStronglyMeasurable f volume ∧ eWeakLp f p < ∞) := rfl

/-- Equivalence characterization for `MemWeakLp`. -/
@[grind =]
theorem memWeakLp_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} :
    MemWeakLp f p ↔ MeasureTheory.AEStronglyMeasurable f volume ∧ eWeakLp f p < ∞ := Iff.rfl

/-- Extraction of `AEStronglyMeasurable` from `MemWeakLp`. -/
theorem MemWeakLp.aestronglyMeasurable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hf : MemWeakLp f p) : MeasureTheory.AEStronglyMeasurable f volume := hf.1

/-- Extraction of finiteness of `eWeakLp` from `MemWeakLp`. -/
theorem MemWeakLp.eWeakLp_lt_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hf : MemWeakLp f p) : eWeakLp f p < ∞ := hf.2

/-- Non-topness of `eWeakLp` for `f ∈ WL^p(ℝ^n)`. -/
theorem MemWeakLp.eWeakLp_ne_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hf : MemWeakLp f p) : eWeakLp f p ≠ ∞ := hf.2.ne

/-- Coercing `weakLpNorm f p` via `ENNReal.ofReal` recovers `eWeakLp f p` for `f ∈ WL^p(ℝ^n)`. -/
theorem ofReal_weakLpNorm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hf : MemWeakLp f p) : ENNReal.ofReal (weakLpNorm f p) = eWeakLp f p :=
  ENNReal.ofReal_toReal hf.eWeakLp_ne_top

/-- `weakLpNorm f p` is always nonnegative. -/
@[simp]
theorem weakLpNorm_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) :
    0 ≤ weakLpNorm f p :=
  ENNReal.toReal_nonneg

/-- `distFun` depends only on the `volume`-a.e. class of `f`. -/
theorem distFun_congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : f =ᵐ[volume] g)
    (lam : ℝ) : distFun f lam = distFun g lam :=
  measure_congr (h.mono fun x hx ↦ by simp [hx])

/-- `eWeakLp` depends only on the `volume`-a.e. class of `f`. -/
theorem eWeakLp_congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : f =ᵐ[volume] g)
    (p : ℝ) : eWeakLp f p = eWeakLp g p := by
  simp only [eWeakLp_def, distFun_congr_ae h]

/-- `weakLpNorm` depends only on the `volume`-a.e. class of `f`. -/
theorem weakLpNorm_congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : f =ᵐ[volume] g)
    (p : ℝ) : weakLpNorm f p = weakLpNorm g p := by
  rw [weakLpNorm_def, weakLpNorm_def, eWeakLp_congr_ae h]

/-- `MemWeakLp` is invariant under `volume`-a.e. equality. -/
theorem MemWeakLp.congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hf : MemWeakLp f p) (h : f =ᵐ[volume] g) : MemWeakLp g p :=
  ⟨hf.1.congr h, eWeakLp_congr_ae h p ▸ hf.2⟩

private theorem setOf_lt_abs_eq_enorm {α : Type*} {f : α → ℝ} {lam : ℝ} (hlam : 0 < lam) :
    {x | lam < |f x|} = {x | ENNReal.ofReal lam < ‖f x‖ₑ} := by
  ext x
  simp only [mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs]
  exact ⟨fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (hlam.trans h)).2 h,
    fun h ↦ (ENNReal.ofReal_lt_ofReal_iff'.1 h).1⟩

/-- **Exact bridge to Lorentz spaces (`L^{p,∞}`)**: for `0 < p`, `eWeakLp f p` coincides with
`MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) ⊤ volume`. -/
theorem eWeakLp_eq_eLorentzNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ} (hp : 0 < p) :
    eWeakLp f p = MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) ⊤ volume := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rw [MeasureTheory.eLorentzNorm_top_right_eq_iSup_meas_lt f hp0 ENNReal.ofReal_ne_top volume,
    eWeakLp_def]
  refine iSup_congr fun lam ↦ iSup_congr fun (hlam : 0 < lam) ↦ ?_
  rw [distFun_def, setOf_lt_abs_eq_enorm hlam, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le,
    one_div]

/-- For `0 < p`, `MemWeakLp f p` is equivalent to
`MeasureTheory.MemLorentz f (ENNReal.ofReal p) ⊤ volume`. -/
theorem memWeakLp_iff_memLorentz {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ} (hp : 0 < p) :
    MemWeakLp f p ↔ MeasureTheory.MemLorentz f (ENNReal.ofReal p) ⊤ volume := by
  rw [memWeakLp_iff, MeasureTheory.memLorentz_iff, eWeakLp_eq_eLorentzNorm f hp]

/-- Tail bound in `ℝ≥0∞`: for `0 < p` and `0 < lam`,
`distFun f lam ≤ (eWeakLp f p / ENNReal.ofReal lam) ^ p`. -/
theorem distFun_le_eWeakLp {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p lam : ℝ}
    (hp : 0 < p) (hlam : 0 < lam) :
    distFun f lam ≤ (eWeakLp f p / ENNReal.ofReal lam) ^ p := by
  have hle : ENNReal.ofReal lam * (distFun f lam) ^ (1 / p) ≤ eWeakLp f p :=
    le_iSup₂_of_le lam hlam le_rfl
  have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  have hdiv : (distFun f lam) ^ (1 / p) ≤ eWeakLp f p / ENNReal.ofReal lam := by
    rw [ENNReal.le_div_iff_mul_le (.inl hlam0) (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hle
  have hrpow := ENNReal.rpow_le_rpow hdiv hp.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hrpow

/-- Real-valued superlevel tail bound for `f ∈ WL^p(ℝ^n)` (`0 < p`, `0 < lam`):
`volume.real {x | lam < |f x|} ≤ (weakLpNorm f p / lam) ^ p`. -/
theorem volumeReal_gt_le_weakLpNorm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p lam : ℝ}
    (hp : 0 < p) (hlam : 0 < lam) (hf : MemWeakLp f p) :
    volume.real {x | lam < |f x|} ≤ (weakLpNorm f p / lam) ^ p := by
  have hle := distFun_le_eWeakLp f hp hlam
  have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  have hrhs_ne_top : (eWeakLp f p / ENNReal.ofReal lam) ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.div_ne_top hf.eWeakLp_ne_top hlam0)
  rw [measureReal_def, ← distFun_def]
  refine (ENNReal.toReal_mono hrhs_ne_top hle).trans_eq ?_
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_div, ENNReal.toReal_ofReal hlam.le, ← weakLpNorm_def]

/-- `distFun` vanishes on the zero function for `0 ≤ lam`. -/
theorem distFun_zero_of_nonneg {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    distFun (0 : EuclideanSpace ℝ (Fin n) → ℝ) lam = 0 := by
  have hempty : {x : EuclideanSpace ℝ (Fin n) | lam < |(0 : EuclideanSpace ℝ (Fin n) → ℝ) x|} =
      ∅ := by
    ext x
    simp only [Pi.zero_apply, abs_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact hlam
  rw [distFun_def, hempty, measure_empty]

/-- `eWeakLp` of the zero function vanishes for `0 < p`. -/
@[simp]
theorem eWeakLp_zero {n : ℕ} {p : ℝ} (hp : 0 < p) :
    eWeakLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) p = 0 := by
  rw [eWeakLp_def]
  refine le_antisymm (iSup₂_le fun lam (hlam : 0 < lam) ↦ ?_) zero_le
  rw [distFun_zero_of_nonneg hlam.le, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp), mul_zero]

/-- `weakLpNorm` of the zero function vanishes for `0 < p`. -/
@[simp]
theorem weakLpNorm_zero {n : ℕ} {p : ℝ} (hp : 0 < p) :
    weakLpNorm (0 : EuclideanSpace ℝ (Fin n) → ℝ) p = 0 := by
  simp [weakLpNorm_def, hp]

/-- The zero function belongs to `WL^p(ℝ^n)` for every `0 < p`. -/
theorem memWeakLp_zero {n : ℕ} {p : ℝ} (hp : 0 < p) :
    MemWeakLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) p :=
  ⟨aestronglyMeasurable_zero, by simp [hp]⟩

/-- Negation invariance of `distFun`. -/
@[simp]
theorem distFun_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) :
    distFun (-f) lam = distFun f lam := by
  simp [distFun_def]

/-- Negation invariance of `eWeakLp`. -/
@[simp]
theorem eWeakLp_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) :
    eWeakLp (-f) p = eWeakLp f p := by
  simp [eWeakLp_def]

/-- Negation invariance of `weakLpNorm`. -/
@[simp]
theorem weakLpNorm_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) :
    weakLpNorm (-f) p = weakLpNorm f p := by
  simp [weakLpNorm_def]

/-- Negation closure of `MemWeakLp`. -/
theorem MemWeakLp.neg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hf : MemWeakLp f p) :
    MemWeakLp (-f) p :=
  ⟨hf.1.neg, by simpa using hf.2⟩

/-- Scalar homogeneity of `eWeakLp` for `0 < p`: `eWeakLp (k • f) p = ‖k‖ₑ * eWeakLp f p`. -/
@[simp]
theorem eWeakLp_const_smul {n : ℕ} (k : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ}
    (hp : 0 < p) :
    eWeakLp (k • f) p = ‖k‖ₑ * eWeakLp f p := by
  rw [eWeakLp_eq_eLorentzNorm _ hp, eWeakLp_eq_eLorentzNorm _ hp,
    MeasureTheory.eLorentzNorm_const_smul]

/-- Scalar homogeneity of `weakLpNorm` for `0 < p`:
`weakLpNorm (k • f) p = |k| * weakLpNorm f p`. -/
@[simp]
theorem weakLpNorm_const_smul {n : ℕ} (k : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ}
    (hp : 0 < p) :
    weakLpNorm (k • f) p = |k| * weakLpNorm f p := by
  rw [weakLpNorm_def, eWeakLp_const_smul k f hp, ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_eq_abs, weakLpNorm_def]

/-- Scalar multiplication closure of `MemWeakLp` (`0 < p`). -/
theorem MemWeakLp.const_smul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hp : 0 < p) (hf : MemWeakLp f p) (k : ℝ) : MemWeakLp (k • f) p :=
  ⟨hf.1.const_smul k, by
    rw [eWeakLp_const_smul k f hp]
    exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

/-- Addition closure of `MemWeakLp` (`0 < p`). -/
theorem MemWeakLp.add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hp : 0 < p) (hf : MemWeakLp f p) (hg : MemWeakLp g p) : MemWeakLp (f + g) p := by
  rw [memWeakLp_iff_memLorentz _ hp] at hf hg ⊢
  exact hf.add hg

/-- Subtraction closure of `MemWeakLp` (`0 < p`). -/
theorem MemWeakLp.sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hp : 0 < p) (hf : MemWeakLp f p) (hg : MemWeakLp g p) : MemWeakLp (f - g) p := by
  simpa [sub_eq_add_neg] using hf.add hp hg.neg

/-- **Chebyshev embedding in extended norms (`L^p(ℝ^n) ⊆ WL^p(ℝ^n)`)**: for `1 ≤ p` and
`f : EuclideanSpace ℝ (Fin n) → ℝ`,
`eWeakLp f p ≤ MeasureTheory.eLpNorm f (ENNReal.ofReal p) volume`. -/
theorem eWeakLp_le_eLpNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    eWeakLp f p ≤ MeasureTheory.eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_cases hf : AEStronglyMeasurable f volume
  · rw [eWeakLp_eq_eLorentzNorm f hp0, ← MeasureTheory.eLorentzNorm_same_eq_eLpNorm hf]
    exact MeasureTheory.eLorentzNorm_top_right_le_same f (ENNReal.ofReal p) volume
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

/-- **Chebyshev embedding (`L^p(ℝ^n) ⊆ WL^p(ℝ^n)`)**: for `1 ≤ p`, every
`f ∈ L^p(ℝ^n)` belongs to `WL^p(ℝ^n)`. -/
theorem MemLp.memWeakLp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) volume) : MemWeakLp f p :=
  ⟨hf.aestronglyMeasurable, (eWeakLp_le_eLpNorm f hp).trans_lt hf.eLpNorm_lt_top⟩

/-- **Chebyshev norm inequality**: for `1 ≤ p` and `f ∈ L^p(ℝ^n)`,
`weakLpNorm f p ≤ MeasureTheory.lpNorm f (ENNReal.ofReal p) volume`. -/
theorem weakLpNorm_le_lpNorm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    weakLpNorm f p ≤ MeasureTheory.lpNorm f (ENNReal.ofReal p) volume := by
  rw [weakLpNorm_def, ← MeasureTheory.toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eWeakLp_le_eLpNorm f hp)

end WeakLp

/-! ### 3. Bounded Mean Oscillation `BMO(ℝ^n)` -/

section BMO

/-- The extended cube-based BMO seminorm
$\sup_{Q} \frac{1}{|Q|} \int_Q |f(x) - f_Q|\,dx$ valued in `ℝ≥0∞`, where `Q` ranges over all
axis-parallel cubes in `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eCubeBMO {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ⨆ (Q : Set (EuclideanSpace ℝ (Fin n))) (_ : IsAxisCube Q), ⨍⁻ x in Q, ‖f x - cubeAvg f Q‖ₑ ∂volume

/-- The real-valued cube-based BMO seminorm
$\|f\|_{\mathrm{BMO}} = (\mathrm{eCubeBMO}\;f).\mathrm{toReal}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cubeBMONorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (eCubeBMO f).toReal

/-- Membership in the space $\mathrm{BMO}(\mathbb{R}^n)$: `f` is locally integrable on
`EuclideanSpace ℝ (Fin n)` and has finite cube-based BMO seminorm `eCubeBMO f < ∞`. -/
@[expose, nolint defsWithUnderscore]
def MemCubeBMO {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MeasureTheory.LocallyIntegrable f volume ∧ eCubeBMO f < ∞

/-- Definitional unfolding of `eCubeBMO`. -/
theorem eCubeBMO_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    eCubeBMO f =
      ⨆ (Q : Set (EuclideanSpace ℝ (Fin n))) (_ : IsAxisCube Q),
        ⨍⁻ x in Q, ‖f x - cubeAvg f Q‖ₑ ∂volume := rfl

/-- Definitional unfolding of `cubeBMONorm`. -/
theorem cubeBMONorm_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    cubeBMONorm f = (eCubeBMO f).toReal := rfl

/-- Definitional unfolding of `MemCubeBMO`. -/
theorem memCubeBMO_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemCubeBMO f = (MeasureTheory.LocallyIntegrable f volume ∧ eCubeBMO f < ∞) := rfl

/-- Equivalence characterization for `MemCubeBMO`. -/
@[grind =]
theorem memCubeBMO_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemCubeBMO f ↔ MeasureTheory.LocallyIntegrable f volume ∧ eCubeBMO f < ∞ := Iff.rfl

/-- Extraction of `LocallyIntegrable` from `MemCubeBMO`. -/
theorem MemCubeBMO.locallyIntegrable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemCubeBMO f) : MeasureTheory.LocallyIntegrable f volume := hf.1

/-- Extraction of `AEStronglyMeasurable` from `MemCubeBMO`. -/
theorem MemCubeBMO.aestronglyMeasurable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemCubeBMO f) : MeasureTheory.AEStronglyMeasurable f volume :=
  hf.1.aestronglyMeasurable

/-- Extraction of `eCubeBMO f < ∞` from `MemCubeBMO`. -/
theorem MemCubeBMO.eCubeBMO_lt_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemCubeBMO f) : eCubeBMO f < ∞ := hf.2

/-- Extraction of `eCubeBMO f ≠ ∞` from `MemCubeBMO`. -/
theorem MemCubeBMO.eCubeBMO_ne_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemCubeBMO f) : eCubeBMO f ≠ ∞ := hf.2.ne

/-- Every `f ∈ BMO(ℝ^n)` is integrable on every axis-parallel cube `Q`. -/
theorem MemCubeBMO.integrableOn_cube {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemCubeBMO f) {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) :
    IntegrableOn f Q volume := by
  obtain ⟨c, r, _, _, _, hclosed⟩ := hQ
  exact (hf.1.integrableOn_isCompact (isCompact_closedCube c r)).mono_set hclosed

/-- Coercing `cubeBMONorm f` via `ENNReal.ofReal` recovers `eCubeBMO f` for `f ∈ BMO(ℝ^n)`. -/
theorem ofReal_cubeBMONorm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemCubeBMO f) :
    ENNReal.ofReal (cubeBMONorm f) = eCubeBMO f :=
  ENNReal.ofReal_toReal hf.eCubeBMO_ne_top

/-- `cubeBMONorm f` is always nonnegative. -/
@[simp]
theorem cubeBMONorm_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ cubeBMONorm f :=
  ENNReal.toReal_nonneg

/-- On any axis-parallel cube `Q`, the lower mean oscillation `⨍⁻ x in Q, ‖f x - cubeAvg f Q‖ₑ` is
bounded above by `eCubeBMO f`. -/
theorem setLAverage_le_eCubeBMO {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) :
    ⨍⁻ x in Q, ‖f x - cubeAvg f Q‖ₑ ∂volume ≤ eCubeBMO f :=
  le_iSup₂_of_le Q hQ le_rfl

/-- Upper-bound characterization of `eCubeBMO`. -/
theorem eCubeBMO_le_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : ℝ≥0∞} :
    eCubeBMO f ≤ a ↔
      ∀ Q, IsAxisCube Q → ⨍⁻ x in Q, ‖f x - cubeAvg f Q‖ₑ ∂volume ≤ a :=
  iSup₂_le_iff

private theorem setLAverage_osc_congr_set {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin n))} (hQ : Q₁ =ᵐ[volume] Q₂) :
    ⨍⁻ x in Q₁, ‖f x - cubeAvg f Q₁‖ₑ ∂volume = ⨍⁻ x in Q₂, ‖f x - cubeAvg f Q₂‖ₑ ∂volume := by
  rw [cubeAvg_congr_set f hQ, setLAverage_eq, setLAverage_eq, measure_congr hQ,
    setLIntegral_congr hQ]

/-- **Closed-cube characterization of `eCubeBMO`**: taking the supremum over all axis-parallel
cubes agrees with taking the supremum over closed cubes `closedCube c r` with `r > 0`. -/
theorem eCubeBMO_eq_iSup_closedCube {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    eCubeBMO f =
      ⨆ (c : Fin n → ℝ) (r : ℝ) (_ : 0 < r),
        ⨍⁻ x in closedCube c r, ‖f x - cubeAvg f (closedCube c r)‖ₑ ∂volume := by
  refine le_antisymm (eCubeBMO_le_iff.2 fun Q hQ ↦ ?_)
    (iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun hr ↦
      setLAverage_le_eCubeBMO f (isAxisCube_closedCube c hr))
  obtain ⟨c, r, hr, hae, _⟩ := hQ.exists_ae_eq_closedCube
  rw [setLAverage_osc_congr_set f hae]
  exact le_iSup₂_of_le c r (le_iSup_of_le hr le_rfl)

/-- **Exact bridge to `TauCeti.bmoSeminorm`**: the cube-based BMO seminorm on
`EuclideanSpace ℝ (Fin n)` equals `TauCeti.bmoSeminorm (f ∘ WithLp.toLp 2) volume` on the sup-norm
space `Fin n → ℝ`. -/
theorem eCubeBMO_eq_bmoSeminorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    eCubeBMO f = TauCeti.bmoSeminorm (f ∘ WithLp.toLp 2) volume := by
  have he : (volume : Measure (EuclideanSpace ℝ (Fin n))).map
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm = (1 : ℝ≥0∞) • volume :=
    map_volume_ofLp_eq n
  have hosc (c : Fin n → ℝ) (r : ℝ) :
      ⨍⁻ x in openCube c r, ‖f x - cubeAvg f (openCube c r)‖ₑ ∂volume =
        ⨍⁻ y in ball c r, ‖(f ∘ WithLp.toLp 2) y -
          ⨍ z in ball c r, (f ∘ WithLp.toLp 2) z ∂volume‖ₑ ∂volume := by
    have h0 := TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul
      (e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm) he one_ne_zero ENNReal.one_ne_top
      (f ∘ WithLp.toLp 2) (ball c r)
    simpa only [MeasurableEquiv.coe_toLp_symm, Function.comp_def, openCube, cubeAvg] using h0
  refine le_antisymm (eCubeBMO_le_iff.2 fun Q hQ ↦ ?_) (TauCeti.bmoSeminorm_le fun c r ↦ ?_)
  · obtain ⟨c, r, _, hae, _⟩ := hQ.exists_ae_eq_openCube
    rw [setLAverage_osc_congr_set f hae, hosc c r]
    exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm _ volume c r
  · rcases le_or_gt r 0 with hr | hr
    · simp [ball_eq_empty.2 hr]
    · rw [← hosc c r]
      exact setLAverage_le_eCubeBMO f (isAxisCube_openCube c hr)

private theorem locallyIntegrable_iff_comp_toLp {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    LocallyIntegrable f volume ↔ LocallyIntegrable (f ∘ WithLp.toLp 2) volume := by
  let e : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
  rw [← hmp.map_eq, locallyIntegrable_map_homeomorph e]
  rfl

/-- **Exact membership bridge to `TauCeti.MemBMO`**: `MemCubeBMO f` holds if and only if
`TauCeti.MemBMO (f ∘ WithLp.toLp 2) volume` holds on `Fin n → ℝ`. -/
theorem memCubeBMO_iff_memBMO_comp_toLp {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemCubeBMO f ↔ TauCeti.MemBMO (f ∘ WithLp.toLp 2) volume := by
  rw [memCubeBMO_iff, TauCeti.memBMO_iff, locallyIntegrable_iff_comp_toLp, eCubeBMO_eq_bmoSeminorm]

/-- `eCubeBMO` depends only on the `volume`-a.e. class of `f`. -/
theorem eCubeBMO_congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : f =ᵐ[volume] g) :
    eCubeBMO f = eCubeBMO g := by
  rw [eCubeBMO_eq_bmoSeminorm, eCubeBMO_eq_bmoSeminorm]
  exact TauCeti.bmoSeminorm_congr_ae
    ((PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving.ae_eq_comp h)

/-- `cubeBMONorm` depends only on the `volume`-a.e. class of `f`. -/
theorem cubeBMONorm_congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : f =ᵐ[volume] g) :
    cubeBMONorm f = cubeBMONorm g := by
  rw [cubeBMONorm_def, cubeBMONorm_def, eCubeBMO_congr_ae h]

/-- `MemCubeBMO` is invariant under `volume`-a.e. equality. -/
theorem MemCubeBMO.congr_ae {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemCubeBMO f) (h : f =ᵐ[volume] g) : MemCubeBMO g :=
  ⟨hf.1.congr h, eCubeBMO_congr_ae h ▸ hf.2⟩

/-- Real-valued Bochner mean-oscillation bound on any axis-parallel cube `Q` for `f ∈ BMO(ℝ^n)`:
`(volume.real Q)⁻¹ * ∫ x in Q, |f x - cubeAvg f Q| ∂volume ≤ cubeBMONorm f`. -/
theorem inv_volumeReal_mul_setIntegral_sub_cubeAvg_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemCubeBMO f) {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) :
    (volume.real Q)⁻¹ * ∫ x in Q, |f x - cubeAvg f Q| ∂volume ≤ cubeBMONorm f := by
  have hint : IntegrableOn (fun x ↦ f x - cubeAvg f Q) Q volume :=
    (hf.integrableOn_cube hQ).sub (integrableOn_const hQ.volume_ne_top)
  have havg_eq : ⨍⁻ x in Q, ‖f x - cubeAvg f Q‖ₑ ∂volume =
      ENNReal.ofReal ((volume.real Q)⁻¹ * ∫ x in Q, |f x - cubeAvg f Q| ∂volume) := by
    rw [TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hint, setAverage_eq, smul_eq_mul]
    simp only [Real.norm_eq_abs]
  have hle := setLAverage_le_eCubeBMO f hQ
  rw [havg_eq, ← ofReal_cubeBMONorm hf] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (cubeBMONorm_nonneg f)).1 hle

/-- **Oscillation-from-constant bound**: on any axis-parallel cube `Q`, if `f` is integrable on `Q`,
then for every constant `c₀ : ℝ`,
`⨍⁻ x in Q, ‖f x - cubeAvg f Q‖ₑ ∂volume ≤ 2 * ⨍⁻ x in Q, ‖f x - c₀‖ₑ ∂volume`. -/
theorem setLAverage_sub_cubeAvg_le_two_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsAxisCube Q) (hfQ : IntegrableOn f Q volume)
    (c₀ : ℝ) :
    ⨍⁻ x in Q, ‖f x - cubeAvg f Q‖ₑ ∂volume ≤ 2 * ⨍⁻ x in Q, ‖f x - c₀‖ₑ ∂volume := by
  have _ : MeasurableSet Q := hQ.measurableSet
  exact TauCeti.setLAverage_enorm_sub_setAverage_le hfQ c₀

private theorem locallyIntegrable_comp_lipschitzWith {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyIntegrable f volume) {Φ : ℝ → ℝ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) :
    LocallyIntegrable (Φ ∘ f) volume := by
  have hnorm : LocallyIntegrable (fun x ↦ (K : ℝ) * ‖f x‖) volume :=
    fun x ↦ (hf x).norm.smul (K : ℝ)
  have hsub : LocallyIntegrable (fun x ↦ Φ (f x) - Φ 0) volume := by
    refine hnorm.mono
      ((hΦ.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable).sub
        aestronglyMeasurable_const)
      (.of_forall fun x ↦ ?_)
    simpa [Real.dist_eq, Real.norm_eq_abs] using hΦ.dist_le_mul (f x) 0
  exact (hsub.add (locallyIntegrable_const (Φ 0))).congr
    (.of_forall fun x ↦ sub_add_cancel (Φ (f x)) (Φ 0))

/-- Extended BMO seminorm bound under post-composition by a `K`-Lipschitz map `Φ : ℝ → ℝ`:
if `f` is locally integrable, then `eCubeBMO (Φ ∘ f) ≤ 2 * (K : ℝ≥0∞) * eCubeBMO f`. -/
theorem eCubeBMO_comp_lipschitzWith_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyIntegrable f volume) {Φ : ℝ → ℝ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) :
    eCubeBMO (Φ ∘ f) ≤ 2 * (K : ℝ≥0∞) * eCubeBMO f := by
  have hΦloc := locallyIntegrable_comp_lipschitzWith hf hΦ
  refine eCubeBMO_le_iff.2 fun Q hQ ↦ ?_
  have hQ' := hQ
  obtain ⟨c, r, _, _, _, hclosed⟩ := hQ
  have hΦfQ : IntegrableOn (Φ ∘ f) Q volume :=
    (hΦloc.integrableOn_isCompact (isCompact_closedCube c r)).mono_set hclosed
  calc ⨍⁻ x in Q, ‖(Φ ∘ f) x - cubeAvg (Φ ∘ f) Q‖ₑ ∂volume
      ≤ 2 * ⨍⁻ x in Q, ‖Φ (f x) - Φ (cubeAvg f Q)‖ₑ ∂volume :=
        setLAverage_sub_cubeAvg_le_two_mul hQ' hΦfQ (Φ (cubeAvg f Q))
    _ ≤ 2 * ⨍⁻ x in Q, (K : ℝ≥0∞) * ‖f x - cubeAvg f Q‖ₑ ∂volume := by
        refine mul_le_mul_right ?_ _
        rw [setLAverage_eq, setLAverage_eq]
        refine ENNReal.div_le_div_right (lintegral_mono fun x ↦ ?_) _
        simpa [eDist_eq_eNorm_sub] using hΦ.edist_le_mul (f x) (cubeAvg f Q)
    _ = 2 * (K : ℝ≥0∞) * ⨍⁻ x in Q, ‖f x - cubeAvg f Q‖ₑ ∂volume := by
        rw [TauCeti.laverage_const_mul ENNReal.coe_ne_top, mul_assoc]
    _ ≤ 2 * (K : ℝ≥0∞) * eCubeBMO f := by
        gcongr
        exact setLAverage_le_eCubeBMO f hQ'

/-- **Lipschitz post-composition on `BMO(ℝ^n)`**: if `Φ : ℝ → ℝ` is `K`-Lipschitz and
`f ∈ BMO(ℝ^n)`, then `Φ ∘ f ∈ BMO(ℝ^n)` with `eCubeBMO (Φ ∘ f) ≤ 2 * (K : ℝ≥0∞) * eCubeBMO f`. -/
theorem MemCubeBMO.comp_lipschitzWith {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : ℝ → ℝ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) (hf : MemCubeBMO f) :
    MemCubeBMO (Φ ∘ f) ∧ eCubeBMO (Φ ∘ f) ≤ 2 * (K : ℝ≥0∞) * eCubeBMO f := by
  have hbound := eCubeBMO_comp_lipschitzWith_le hf.1 hΦ
  exact ⟨⟨locallyIntegrable_comp_lipschitzWith hf.1 hΦ,
    hbound.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top) hf.2)⟩,
    hbound⟩

/-- `eCubeBMO` of a constant function vanishes. -/
@[simp]
theorem eCubeBMO_const {n : ℕ} (b : ℝ) :
    eCubeBMO (fun _ : EuclideanSpace ℝ (Fin n) ↦ b) = 0 := by
  rw [eCubeBMO_eq_bmoSeminorm]
  exact TauCeti.bmoSeminorm_const b

/-- `cubeBMONorm` of a constant function vanishes. -/
@[simp]
theorem cubeBMONorm_const {n : ℕ} (b : ℝ) :
    cubeBMONorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ b) = 0 := by
  simp [cubeBMONorm_def]

/-- Every constant function belongs to `BMO(ℝ^n)`. -/
theorem memCubeBMO_const {n : ℕ} (b : ℝ) :
    MemCubeBMO (fun _ : EuclideanSpace ℝ (Fin n) ↦ b) :=
  ⟨locallyIntegrable_const b, by simp⟩

/-- `eCubeBMO` of the zero function vanishes. -/
@[simp]
theorem eCubeBMO_zero {n : ℕ} :
    eCubeBMO (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
  rw [eCubeBMO_eq_bmoSeminorm]
  exact TauCeti.bmoSeminorm_zero

/-- `cubeBMONorm` of the zero function vanishes. -/
@[simp]
theorem cubeBMONorm_zero {n : ℕ} :
    cubeBMONorm (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
  simp [cubeBMONorm_def]

/-- The zero function belongs to `BMO(ℝ^n)`. -/
theorem memCubeBMO_zero {n : ℕ} :
    MemCubeBMO (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
  ⟨locallyIntegrable_zero, by simp⟩

/-- Negation invariance of `eCubeBMO`. -/
@[simp]
theorem eCubeBMO_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    eCubeBMO (-f) = eCubeBMO f := by
  rw [eCubeBMO_eq_bmoSeminorm, eCubeBMO_eq_bmoSeminorm]
  exact TauCeti.bmoSeminorm_neg

/-- Negation invariance of `cubeBMONorm`. -/
@[simp]
theorem cubeBMONorm_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    cubeBMONorm (-f) = cubeBMONorm f := by
  simp [cubeBMONorm_def]

/-- Negation closure of `MemCubeBMO`. -/
theorem MemCubeBMO.neg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemCubeBMO f) :
    MemCubeBMO (-f) :=
  ⟨hf.1.neg, by simpa using hf.2⟩

/-- Adding a constant to an a.e. strongly measurable function leaves `eCubeBMO` unchanged. -/
@[simp]
theorem eCubeBMO_add_const {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f volume) (b : ℝ) :
    eCubeBMO (fun x ↦ f x + b) = eCubeBMO f := by
  rw [eCubeBMO_eq_bmoSeminorm, eCubeBMO_eq_bmoSeminorm]
  exact TauCeti.bmoSeminorm_add_const
    (hf.comp_quasiMeasurePreserving (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving) b

/-- Adding a constant to an a.e. strongly measurable function leaves `cubeBMONorm` unchanged. -/
@[simp]
theorem cubeBMONorm_add_const {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f volume) (b : ℝ) :
    cubeBMONorm (fun x ↦ f x + b) = cubeBMONorm f := by
  simp [cubeBMONorm_def, eCubeBMO_add_const hf b]

/-- Scalar homogeneity of `eCubeBMO`: `eCubeBMO (k • f) = ‖k‖ₑ * eCubeBMO f`. -/
@[simp]
theorem eCubeBMO_const_smul {n : ℕ} (k : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    eCubeBMO (k • f) = ‖k‖ₑ * eCubeBMO f := by
  rw [eCubeBMO_eq_bmoSeminorm, eCubeBMO_eq_bmoSeminorm]
  exact TauCeti.bmoSeminorm_const_smul (f := f ∘ WithLp.toLp 2) k

/-- Scalar homogeneity of `cubeBMONorm`: `cubeBMONorm (k • f) = |k| * cubeBMONorm f`. -/
@[simp]
theorem cubeBMONorm_const_smul {n : ℕ} (k : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    cubeBMONorm (k • f) = |k| * cubeBMONorm f := by
  rw [cubeBMONorm_def, eCubeBMO_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs,
    cubeBMONorm_def]

/-- Scalar multiplication closure of `MemCubeBMO`. -/
theorem MemCubeBMO.const_smul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemCubeBMO f) (k : ℝ) : MemCubeBMO (k • f) :=
  ⟨hf.1.smul k, by rw [eCubeBMO_const_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

/-- Subadditivity of `eCubeBMO` on a.e. strongly measurable functions. -/
theorem eCubeBMO_add_le {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eCubeBMO (f + g) ≤ eCubeBMO f + eCubeBMO g := by
  rw [eCubeBMO_eq_bmoSeminorm, eCubeBMO_eq_bmoSeminorm, eCubeBMO_eq_bmoSeminorm]
  exact TauCeti.bmoSeminorm_add_le
    (hf.comp_quasiMeasurePreserving (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving)
    (hg.comp_quasiMeasurePreserving (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving)

/-- Addition closure of `MemCubeBMO`. -/
theorem MemCubeBMO.add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemCubeBMO f) (hg : MemCubeBMO g) : MemCubeBMO (f + g) :=
  ⟨hf.1.add hg.1, (eCubeBMO_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
    (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

/-- Subtraction closure of `MemCubeBMO`. -/
theorem MemCubeBMO.sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemCubeBMO f) (hg : MemCubeBMO g) : MemCubeBMO (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Subadditivity of `cubeBMONorm` on `BMO(ℝ^n)`. -/
theorem cubeBMONorm_add_le {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemCubeBMO f) (hg : MemCubeBMO g) :
    cubeBMONorm (f + g) ≤ cubeBMONorm f + cubeBMONorm g := by
  rw [cubeBMONorm_def, cubeBMONorm_def, cubeBMONorm_def,
    ← ENNReal.toReal_add hf.eCubeBMO_ne_top hg.eCubeBMO_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eCubeBMO_ne_top, hg.eCubeBMO_ne_top⟩)
    (eCubeBMO_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable)

/-- **Vanishing modulo constants (`eCubeBMO`)**: for locally integrable `f`, `eCubeBMO f = 0` holds
if and only if `f` is `volume`-a.e. constant. -/
theorem eCubeBMO_eq_zero_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyIntegrable f volume) :
    eCubeBMO f = 0 ↔ ∃ b : ℝ, f =ᵐ[volume] fun _ ↦ b := by
  rw [eCubeBMO_eq_bmoSeminorm,
    TauCeti.bmoSeminorm_eq_zero_iff ((locallyIntegrable_iff_comp_toLp f).1 hf)]
  refine exists_congr fun b ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae_eq_comp h
    exact h'.trans (.of_forall fun _ ↦ rfl)
  · exact (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving.ae_eq_comp h

/-- **Vanishing modulo constants (`cubeBMONorm`)**: for `f ∈ BMO(ℝ^n)`, `cubeBMONorm f = 0` holds if
and only if `f` is `volume`-a.e. constant. -/
theorem cubeBMONorm_eq_zero_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemCubeBMO f) :
    cubeBMONorm f = 0 ↔ ∃ b : ℝ, f =ᵐ[volume] fun _ ↦ b := by
  rw [cubeBMONorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hf.eCubeBMO_ne_top,
    eCubeBMO_eq_zero_iff hf.1]

/-- **Embedding `L^∞(ℝ^n) ⊆ BMO(ℝ^n)` in extended norms**:
`eCubeBMO f ≤ 2 * MeasureTheory.eLpNorm f ⊤ volume`. -/
theorem eCubeBMO_le_two_mul_eLpNorm_top {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    eCubeBMO f ≤ 2 * MeasureTheory.eLpNorm f ⊤ volume := by
  have heq : MeasureTheory.eLpNorm (f ∘ WithLp.toLp 2) ⊤ volume =
      MeasureTheory.eLpNorm f ⊤ volume := by
    by_cases hf : AEStronglyMeasurable f volume
    · exact eLpNorm_comp_measurePreserving hf (PiLp.volume_preserving_toLp (Fin n))
    · have hf' : ¬AEStronglyMeasurable (f ∘ WithLp.toLp 2) volume := fun h ↦ by
        have hcomp := h.comp_quasiMeasurePreserving
          (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving
        exact hf (hcomp.congr (.of_forall fun _ ↦ rfl))
      rw [eLpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable hf']
  rw [eCubeBMO_eq_bmoSeminorm, ← heq]
  exact TauCeti.bmoSeminorm_le_two_mul_eLpNorm_top _ volume

/-- **Embedding `L^∞(ℝ^n) ⊆ BMO(ℝ^n)`**: every essentially bounded function belongs to
`BMO(ℝ^n)`. -/
theorem MemLp.memCubeBMO {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f ⊤ volume) : MemCubeBMO f :=
  ⟨hf.locallyIntegrable le_top, (eCubeBMO_le_two_mul_eLpNorm_top f).trans_lt
    (ENNReal.mul_lt_top (by simp) hf.eLpNorm_lt_top)⟩

/-- Real-valued norm inequality for `L^∞(ℝ^n) ⊆ BMO(ℝ^n)`:
`cubeBMONorm f ≤ 2 * MeasureTheory.lpNorm f ⊤ volume` for `f ∈ L^∞(ℝ^n)`. -/
theorem cubeBMONorm_le_two_mul_lpNorm_top {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f ⊤ volume) :
    cubeBMONorm f ≤ 2 * MeasureTheory.lpNorm f ⊤ volume := by
  rw [cubeBMONorm_def, ← MeasureTheory.toReal_eLpNorm]
  have htop : (2 : ℝ≥0∞) * eLpNorm f ⊤ volume ≠ ∞ := ENNReal.mul_ne_top (by simp) hf.eLpNorm_ne_top
  refine (ENNReal.toReal_mono htop (eCubeBMO_le_two_mul_eLpNorm_top f)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]

end BMO

end Papers.arxiv_2303_01981
