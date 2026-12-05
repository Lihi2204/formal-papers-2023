module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, Boumediène
   Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo Muñoz, "On the boundary stabilization of
   the KdV-KdV system with time-dependent delay", arXiv:2305.15532 (arXiv:2305.15532v1),
   https://arxiv.org/abs/2305.15532, DOI: https://doi.org/10.1016/j.nonrwa2024.104122. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2305.15532/README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.UniformSpace.CompleteSeparated
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Core Function Spaces, Sobolev Projections, and Bourgain Space for the KdV--KdV System

This module defines the canonical Hilbert, Sobolev, weighted phase, and Bourgain-type function
spaces used throughout the formalization of Capistrano-Filho, Chentouf, Gonzalez Martinez, and
Muñoz (`arXiv:2305.15532v1`), built directly on `Mathlib` and `TauCeti` carriers.

## Main declarations

* `SpatialL2`, `DelayL2`, `PairL2`, `PhaseSpace`: the canonical spaces $L^2(0, L)$, $L^2(0, 1)$,
  $X_0 = L^2(0, L)^2$, and $H = X_0 \times L^2(0, 1)$.
* `kineticEnergy`, `delayInner`, `totalEnergy`: the uncontrolled energy $E_0$, the time-weighted
  inner product on $H$, and the total delay energy $E(t)$.
* `WeightedPhaseSpace`, `weightedPhaseEquivL`: $H$ endowed with the equivalent weighted inner
  product $\langle u, v\rangle_1 + w \langle u_2, v_2\rangle$ for $w > 0$.
* `SpatialH1`, `SpatialH01Submodule`, `SpatialH2`, `SpatialH3`, `DelayH1`: the canonical Sobolev
  spaces $H^1(0, L)$, $H^1_0(0, L)$, $H^2(0, L)$, $H^3(0, L)$, and $H^1(0, 1)$.
* `h3ToH2L`, `h3ToH1L`, `h3ValueL`, `h3Deriv1H2L`, `h3Deriv1H1L`, `h3Deriv1L2L`, `h3Deriv2H1L`,
  `h3Deriv2L2L`, `h3Deriv3L2L`, `h3Rep0L`, `h3Rep1L`, `h3Rep2L`, `h3Trace0`, `h3TraceL`,
  `h3DerivTrace0`, `h3DerivTraceL`: continuous linear derivative, representative, and endpoint
  trace operators on $H^3(0, L)$, together with `exists_spatialH3_of_contDiffOn`.
* `delayValueL`, `delayDerivL`, `delayRepL`, `delayTrace0`, `delayTrace1`: continuous linear
  value, weak derivative, representative, and endpoint traces on $H^1(0, 1)$.
* `BourgainSpace`: the Banach space
  $\mathcal{B} = C([0, T], X_0) \cap L^2(0, T; [H^1(0, L)]^2)$ with exact norm
  $\|u\|_{\mathcal{B}} = \sup_{t \in [0, T]} \|u(t)\|_{X_0} + \|u_x\|_{L^2(0, T; X_0)}$.

## Source correspondence

* `KdV-KdV-Boundary-time-dep-delay.tex` (`arXiv:2305.15532v1`):
  * Uncontrolled energy $E_0$: Section 1.2 (`kineticEnergy`).
  * Spaces $X_0$, $H$, $\mathcal{B}$, and total energy $E(t)$ (`\label{eq:En}`): Section 1.3
    (`PairL2`, `PhaseSpace`, `BourgainSpace`, `totalEnergy`).
  * Weighted inner product (`\label{inner}`): Section 2.1 (`delayInner`, `WeightedPhaseSpace`).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff

namespace Papers.arxiv_2305_15532

/-! ### Section 1: Canonical `L²` Spaces, Energies, and Weighted Phase Space -/

/-- The spatial Hilbert space `L²(0, L)`. -/
abbrev SpatialL2 (L : ℝ) : Type :=
  Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L))

/-- The delay transport Hilbert space `L²(0, 1)`. -/
abbrev DelayL2 : Type :=
  Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))

/-- The coupled spatial Hilbert space `X₀ = L²(0, L) × L²(0, L)` with its Euclidean `L²` norm. -/
abbrev PairL2 (L : ℝ) : Type :=
  WithLp 2 (SpatialL2 L × SpatialL2 L)

/-- The phase space `H = X₀ × L²(0, 1)` with its standard `L²` product inner product. -/
abbrev PhaseSpace (L : ℝ) : Type :=
  WithLp 2 (PairL2 L × DelayL2)

/-- The uncontrolled energy `E₀(w) = (1 / 2) * ‖w‖²` on `X₀`. -/
def kineticEnergy {L : ℝ} (w : PairL2 L) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2

/-- Definitional formula for `kineticEnergy`. -/
theorem kineticEnergy_def {L : ℝ} (w : PairL2 L) :
    kineticEnergy w = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  rfl

/-- `kineticEnergy` is nonnegative. -/
theorem kineticEnergy_nonneg {L : ℝ} (w : PairL2 L) : 0 ≤ kineticEnergy w := by
  rw [kineticEnergy_def]
  positivity

@[simp]
theorem kineticEnergy_zero {L : ℝ} : kineticEnergy (0 : PairL2 L) = 0 := by
  simp [kineticEnergy_def]

/-- Integral representation of `kineticEnergy` over `(0, L)`. -/
theorem kineticEnergy_eq_integral {L : ℝ} (w : PairL2 L) :
    kineticEnergy w = (1 / 2 : ℝ) * ∫ x in Ioo (0 : ℝ) L, (w.fst x ^ 2 + w.snd x ^ 2) := by
  rw [kineticEnergy_def, WithLp.prod_norm_sq_eq_of_L2]
  have h1 : ‖w.fst‖ ^ 2 = ∫ x in Ioo (0 : ℝ) L, w.fst x ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq w.fst).symm
  have h2 : ‖w.snd‖ ^ 2 = ∫ x in Ioo (0 : ℝ) L, w.snd x ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq w.snd).symm
  have hint1 : Integrable (fun x ↦ w.fst x ^ 2) (volume.restrict (Ioo (0 : ℝ) L)) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w.fst)).mp (Lp.memLp w.fst)
  have hint2 : Integrable (fun x ↦ w.snd x ^ 2) (volume.restrict (Ioo (0 : ℝ) L)) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w.snd)).mp (Lp.memLp w.snd)
  rw [h1, h2, ← integral_add hint1 hint2]

/-- The time-weighted inner product `⟨u, v⟩_t = ⟨u₁, v₁⟩_{X₀} + |β| τ(t) ⟨u₂, v₂⟩_{L²(0, 1)}`. -/
def delayInner {L : ℝ} (β τ_t : ℝ) (u v : PhaseSpace L) : ℝ :=
  ⟪u.fst, v.fst⟫_ℝ + |β| * τ_t * ⟪u.snd, v.snd⟫_ℝ

/-- Definitional formula for `delayInner`. -/
theorem delayInner_def {L : ℝ} (β τ_t : ℝ) (u v : PhaseSpace L) :
    delayInner β τ_t u v = ⟪u.fst, v.fst⟫_ℝ + |β| * τ_t * ⟪u.snd, v.snd⟫_ℝ := by
  rfl

/-- Symmetry of `delayInner`. -/
theorem delayInner_comm {L : ℝ} (β τ_t : ℝ) (u v : PhaseSpace L) :
    delayInner β τ_t u v = delayInner β τ_t v u := by
  rw [delayInner_def, delayInner_def, real_inner_comm u.fst, real_inner_comm u.snd]

/-- Left additivity of `delayInner`. -/
theorem delayInner_add_left {L : ℝ} (β τ_t : ℝ) (u₁ u₂ v : PhaseSpace L) :
    delayInner β τ_t (u₁ + u₂) v = delayInner β τ_t u₁ v + delayInner β τ_t u₂ v := by
  simp only [delayInner_def, WithLp.add_fst, WithLp.add_snd, inner_add_left]
  ring

/-- Left scalar linearity of `delayInner`. -/
theorem delayInner_smul_left {L : ℝ} (β τ_t c : ℝ) (u v : PhaseSpace L) :
    delayInner β τ_t (c • u) v = c * delayInner β τ_t u v := by
  simp only [delayInner_def, WithLp.smul_fst, WithLp.smul_snd, real_inner_smul_left]
  ring

/-- The total delay energy `E(t) = (1 / 2) ‖u₁‖² + (|β| / 2) τ(t) ‖u₂‖²` on `H`. -/
def totalEnergy {L : ℝ} (β τ_t : ℝ) (u : PhaseSpace L) : ℝ :=
  (1 / 2 : ℝ) * ‖u.fst‖ ^ 2 + (|β| / 2) * τ_t * ‖u.snd‖ ^ 2

/-- Definitional formula for `totalEnergy`. -/
theorem totalEnergy_def {L : ℝ} (β τ_t : ℝ) (u : PhaseSpace L) :
    totalEnergy β τ_t u = (1 / 2 : ℝ) * ‖u.fst‖ ^ 2 + (|β| / 2) * τ_t * ‖u.snd‖ ^ 2 := by
  rfl

/-- `totalEnergy` equals half the diagonal value of `delayInner`. -/
theorem totalEnergy_eq_half_delayInner {L : ℝ} (β τ_t : ℝ) (u : PhaseSpace L) :
    totalEnergy β τ_t u = (1 / 2 : ℝ) * delayInner β τ_t u u := by
  rw [totalEnergy_def, delayInner_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- Nonnegativity of `totalEnergy` when `0 ≤ τ_t`. -/
theorem totalEnergy_nonneg {L : ℝ} (β : ℝ) {τ_t : ℝ} (hτ : 0 ≤ τ_t) (u : PhaseSpace L) :
    0 ≤ totalEnergy β τ_t u := by
  rw [totalEnergy_def]
  positivity

@[simp]
theorem totalEnergy_zero {L : ℝ} (β τ_t : ℝ) : totalEnergy β τ_t (0 : PhaseSpace L) = 0 := by
  simp [totalEnergy_def]

/-- Integral representation of `totalEnergy` over `(0, L)` and `(0, 1)`. -/
theorem totalEnergy_eq_integral {L : ℝ} (β τ_t : ℝ) (u : PhaseSpace L) :
    totalEnergy β τ_t u =
      ((1 / 2 : ℝ) * ∫ x in Ioo (0 : ℝ) L, (u.fst.fst x ^ 2 + u.fst.snd x ^ 2)) +
        (|β| / 2) * τ_t * ∫ ρ in Ioo (0 : ℝ) 1, u.snd ρ ^ 2 := by
  rw [totalEnergy_def, ← kineticEnergy_def, kineticEnergy_eq_integral]
  have h2 : ‖u.snd‖ ^ 2 = ∫ ρ in Ioo (0 : ℝ) 1, u.snd ρ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.integral_norm_sq_eq_norm_sq u.snd).symm
  rw [h2]

/-- The phase space `H` equipped with the weighted inner product
`⟪u₁, v₁⟫_{X₀} + weight * ⟪u₂, v₂⟫_{L²(0, 1)}` for `0 < weight`. -/
structure WeightedPhaseSpace (L weight : ℝ) where
  /-- The underlying phase-space element in `H = X₀ × L²(0, 1)`. -/
  toPhase : PhaseSpace L

namespace WeightedPhaseSpace

/-- Extensionality for `WeightedPhaseSpace`. -/
@[ext]
theorem ext {L weight : ℝ} {u v : WeightedPhaseSpace L weight} (h : u.toPhase = v.toPhase) :
    u = v := by
  cases u
  cases v
  cases h
  rfl

instance instAddCommGroup (L weight : ℝ) : AddCommGroup (WeightedPhaseSpace L weight) where
  add u v := ⟨u.toPhase + v.toPhase⟩
  add_assoc u v w := ext (add_assoc u.toPhase v.toPhase w.toPhase)
  zero := ⟨0⟩
  zero_add u := ext (zero_add u.toPhase)
  add_zero u := ext (add_zero u.toPhase)
  nsmul n u := ⟨n • u.toPhase⟩
  nsmul_zero u := ext (zero_nsmul u.toPhase)
  nsmul_succ n u := ext (succ_nsmul u.toPhase n)
  neg u := ⟨-u.toPhase⟩
  sub u v := ⟨u.toPhase - v.toPhase⟩
  sub_eq_add_neg u v := ext (sub_eq_add_neg u.toPhase v.toPhase)
  zsmul z u := ⟨z • u.toPhase⟩
  zsmul_zero' u := ext (zero_zsmul u.toPhase)
  zsmul_succ' n u := ext (by
    change ((n + 1 : ℕ) : ℤ) • u.toPhase = (n : ℤ) • u.toPhase + u.toPhase
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n u := ext (by
    change Int.negSucc n • u.toPhase = -(((n + 1 : ℕ) : ℤ) • u.toPhase)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel u := ext (neg_add_cancel u.toPhase)
  add_comm u v := ext (add_comm u.toPhase v.toPhase)

instance instModule (L weight : ℝ) : Module ℝ (WeightedPhaseSpace L weight) where
  smul c u := ⟨c • u.toPhase⟩
  one_smul u := ext (one_smul ℝ u.toPhase)
  mul_smul a b u := ext (mul_smul a b u.toPhase)
  smul_zero c := ext (smul_zero c)
  smul_add c u v := ext (smul_add c u.toPhase v.toPhase)
  add_smul a b u := ext (add_smul a b u.toPhase)
  zero_smul u := ext (zero_smul ℝ u.toPhase)

@[simp] theorem toPhase_zero (L weight : ℝ) :
    (0 : WeightedPhaseSpace L weight).toPhase = 0 := by rfl
@[simp] theorem toPhase_add {L weight : ℝ} (u v : WeightedPhaseSpace L weight) :
    (u + v).toPhase = u.toPhase + v.toPhase := by rfl
@[simp] theorem toPhase_sub {L weight : ℝ} (u v : WeightedPhaseSpace L weight) :
    (u - v).toPhase = u.toPhase - v.toPhase := by rfl
@[simp] theorem toPhase_neg {L weight : ℝ} (u : WeightedPhaseSpace L weight) :
    (-u).toPhase = -u.toPhase := by rfl
@[simp] theorem toPhase_smul {L weight : ℝ} (c : ℝ) (u : WeightedPhaseSpace L weight) :
    (c • u).toPhase = c • u.toPhase := by rfl

/-- The linear equivalence identifying `WeightedPhaseSpace L weight` with `PhaseSpace L` via
scaling the delay coordinate by `√weight`, so that the weighted inner product pulls back from the
standard inner product on `PhaseSpace L`. -/
def scaleLinearEquiv (L weight : ℝ) (hw : 0 < weight) :
    WeightedPhaseSpace L weight ≃ₗ[ℝ] PhaseSpace L where
  toFun u := WithLp.toLp 2 (u.toPhase.fst, Real.sqrt weight • u.toPhase.snd)
  invFun v := ⟨WithLp.toLp 2 (v.fst, (Real.sqrt weight)⁻¹ • v.snd)⟩
  map_add' u v := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (smul_add (Real.sqrt weight) u.toPhase.snd v.toPhase.snd)
  map_smul' c u := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl ?_
    change Real.sqrt weight • (c • u.toPhase.snd) = c • (Real.sqrt weight • u.toPhase.snd)
    exact smul_comm (Real.sqrt weight) c u.toPhase.snd
  left_inv u := by
    ext
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl ?_
    change (Real.sqrt weight)⁻¹ • (Real.sqrt weight • u.toPhase.snd) = u.toPhase.snd
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hw), one_smul]
  right_inv v := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl ?_
    change Real.sqrt weight • ((Real.sqrt weight)⁻¹ • v.snd) = v.snd
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hw), one_smul]

/-- The core inner product on `WeightedPhaseSpace L weight` for `0 < weight`. -/
@[instance_reducible] def innerCore (L weight : ℝ) [Fact (0 < weight)] :
    InnerProductSpace.Core ℝ (WeightedPhaseSpace L weight) where
  inner u v := ⟪u.toPhase.fst, v.toPhase.fst⟫_ℝ + weight * ⟪u.toPhase.snd, v.toPhase.snd⟫_ℝ
  conj_inner_symm u v := by
    simp [real_inner_comm]
  re_inner_nonneg u := by
    have hw : 0 < weight := Fact.out
    simp only [RCLike.re_to_real]
    exact add_nonneg real_inner_self_nonneg (mul_nonneg hw.le real_inner_self_nonneg)
  definite u hu := by
    have hw : 0 < weight := Fact.out
    have h1 : 0 ≤ ⟪u.toPhase.fst, u.toPhase.fst⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪u.toPhase.snd, u.toPhase.snd⟫_ℝ := real_inner_self_nonneg
    have hf : ⟪u.toPhase.fst, u.toPhase.fst⟫_ℝ = 0 := by nlinarith
    have hs : ⟪u.toPhase.snd, u.toPhase.snd⟫_ℝ = 0 := by nlinarith
    ext
    apply WithLp.ofLp_injective 2
    exact Prod.ext (inner_self_eq_zero.mp hf) (inner_self_eq_zero.mp hs)
  add_left u v w := by
    simp only [toPhase_add, WithLp.add_fst, WithLp.add_snd, inner_add_left]
    ring
  smul_left u v c := by
    simp only [toPhase_smul, WithLp.smul_fst, WithLp.smul_snd, real_inner_smul_left,
      conj_trivial]
    ring

/-- The normed group structure induced by the weighted inner product. -/
instance instNormedAddCommGroup (L weight : ℝ) [Fact (0 < weight)] :
    NormedAddCommGroup (WeightedPhaseSpace L weight) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WeightedPhaseSpace L weight) _ _ _
    (innerCore L weight)

/-- The weighted inner product space instance on `WeightedPhaseSpace L weight`. -/
instance instInnerProductSpace (L weight : ℝ) [Fact (0 < weight)] :
    InnerProductSpace ℝ (WeightedPhaseSpace L weight) :=
  InnerProductSpace.ofCore (innerCore L weight).toCore

/-- Explicit formula for the inner product on `WeightedPhaseSpace L weight`. -/
@[simp]
theorem inner_apply {L weight : ℝ} [Fact (0 < weight)] (u v : WeightedPhaseSpace L weight) :
    ⟪u, v⟫_ℝ = ⟪u.toPhase.fst, v.toPhase.fst⟫_ℝ + weight * ⟪u.toPhase.snd, v.toPhase.snd⟫_ℝ := by
  rfl

/-- Explicit formula for the squared norm on `WeightedPhaseSpace L weight`. -/
theorem norm_sq_eq {L weight : ℝ} [Fact (0 < weight)] (u : WeightedPhaseSpace L weight) :
    ‖u‖ ^ 2 = ‖u.toPhase.fst‖ ^ 2 + weight * ‖u.toPhase.snd‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- The linear isometric equivalence from `WeightedPhaseSpace L weight` to `PhaseSpace L` given
by scaling the delay coordinate by `√weight`. -/
def toPhaseIsometryEquiv (L weight : ℝ) [Fact (0 < weight)] :
    WeightedPhaseSpace L weight ≃ₗᵢ[ℝ] PhaseSpace L where
  __ := scaleLinearEquiv L weight Fact.out
  norm_map' u := by
    have hw : 0 < weight := Fact.out
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2]
    change ‖u.toPhase.fst‖ ^ 2 + ‖Real.sqrt weight • u.toPhase.snd‖ ^ 2 =
      ‖u.toPhase.fst‖ ^ 2 + weight * ‖u.toPhase.snd‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg weight), Real.sq_sqrt hw.le]

/-- `WeightedPhaseSpace L weight` is complete (a Hilbert space) for `0 < weight`. -/
instance instCompleteSpace (L weight : ℝ) [Fact (0 < weight)] :
    CompleteSpace (WeightedPhaseSpace L weight) :=
  (toPhaseIsometryEquiv L weight).toIsometryEquiv.completeSpace_iff.mpr inferInstance

end WeightedPhaseSpace

/-- The canonical continuous linear equivalence `PhaseSpace L ≃L[ℝ] WeightedPhaseSpace L weight`
whose underlying map is the identity on coordinates. -/
def weightedPhaseEquivL (L weight : ℝ) [Fact (0 < weight)] :
    PhaseSpace L ≃L[ℝ] WeightedPhaseSpace L weight :=
  let hw : 0 < weight := Fact.out
  let C₁ : ℝ := max 1 (Real.sqrt weight)
  let C₂ : ℝ := max 1 (Real.sqrt weight)⁻¹
  let e : PhaseSpace L ≃ₗ[ℝ] WeightedPhaseSpace L weight :=
    { toFun := WeightedPhaseSpace.mk
      invFun := WeightedPhaseSpace.toPhase
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  { toLinearEquiv := e
    continuous_toFun :=
      AddMonoidHomClass.continuous_of_bound e C₁ fun u ↦ by
        have hC₁ : 0 ≤ C₁ := le_trans zero_le_one (le_max_left _ _)
        refine le_of_sq_le_sq ?_ (mul_nonneg hC₁ (norm_nonneg _))
        rw [WeightedPhaseSpace.norm_sq_eq, mul_pow]
        have hu_sq : ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 u
        rw [hu_sq]
        have h1 : 1 ≤ C₁ ^ 2 := by
          have := le_max_left (1 : ℝ) (Real.sqrt weight)
          nlinarith
        have h2 : weight ≤ C₁ ^ 2 := by
          have := le_max_right (1 : ℝ) (Real.sqrt weight)
          have hsq : Real.sqrt weight ^ 2 ≤ C₁ ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
          rwa [Real.sq_sqrt hw.le] at hsq
        change ‖u.fst‖ ^ 2 + weight * ‖u.snd‖ ^ 2 ≤ C₁ ^ 2 * (‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2)
        nlinarith [sq_nonneg ‖u.fst‖, sq_nonneg ‖u.snd‖]
    continuous_invFun :=
      AddMonoidHomClass.continuous_of_bound e.symm C₂ fun u ↦ by
        have hC₂ : 0 ≤ C₂ := le_trans zero_le_one (le_max_left _ _)
        refine le_of_sq_le_sq ?_ (mul_nonneg hC₂ (norm_nonneg _))
        rw [mul_pow, WeightedPhaseSpace.norm_sq_eq]
        have hu_sq : ‖e.symm u‖ ^ 2 = ‖u.toPhase.fst‖ ^ 2 + ‖u.toPhase.snd‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 u.toPhase
        rw [hu_sq]
        have h1 : 1 ≤ C₂ ^ 2 := by
          have := le_max_left (1 : ℝ) (Real.sqrt weight)⁻¹
          nlinarith
        have h2 : 1 ≤ C₂ ^ 2 * weight := by
          have := le_max_right (1 : ℝ) (Real.sqrt weight)⁻¹
          have hsq : ((Real.sqrt weight)⁻¹) ^ 2 ≤ C₂ ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) this 2
          have hmul : ((Real.sqrt weight)⁻¹) ^ 2 * weight = 1 := by
            rw [inv_pow, Real.sq_sqrt hw.le, inv_mul_cancel₀ hw.ne']
          nlinarith [mul_le_mul_of_nonneg_right hsq hw.le]
        nlinarith [sq_nonneg ‖u.toPhase.fst‖, sq_nonneg ‖u.toPhase.snd‖] }

@[simp]
theorem weightedPhaseEquivL_apply {L weight : ℝ} [Fact (0 < weight)] (u : PhaseSpace L) :
    (weightedPhaseEquivL L weight u).toPhase = u := by
  rfl

@[simp]
theorem weightedPhaseEquivL_symm_apply {L weight : ℝ} [Fact (0 < weight)]
    (u : WeightedPhaseSpace L weight) :
    (weightedPhaseEquivL L weight).symm u = u.toPhase := by
  rfl

/-! ### Section 2: Spatial and Delay Sobolev Spaces, Derivatives, and Endpoint Traces -/

/-- The first-order spatial Sobolev space `H¹(0, L) = W^{1,2}(0, L)`. -/
abbrev SpatialH1 (L : ℝ) : Type :=
  TauCeti.W1p volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2

/-- The closed zero-trace subspace `H₀¹(0, L) = W₀^{1,2}(0, L)` inside `H¹(0, L)`. -/
abbrev SpatialH01Submodule (L : ℝ) : ClosedSubmodule ℝ (SpatialH1 L) :=
  TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2

/-- The second-order spatial Sobolev space `H²(0, L) = W^{2,2}(0, L)`. -/
abbrev SpatialH2 (L : ℝ) : Type :=
  TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 2

/-- The third-order spatial Sobolev space `H³(0, L) = W^{3,2}(0, L)`. -/
abbrev SpatialH3 (L : ℝ) : Type :=
  TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 3

/-- The delay transport Sobolev space `H¹(0, 1) = W^{1,2}(0, 1)`. -/
abbrev DelayH1 : Type :=
  TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2

private def evalOneL : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)

/-- Forget the third derivative: continuous projection `H³(0, L) →L[ℝ] H²(0, L)`. -/
def h3ToH2L {L : ℝ} : SpatialH3 L →L[ℝ] SpatialH2 L :=
  TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩) (p := 2) 2

/-- Forget the second and third derivatives: continuous projection `H³(0, L) →L[ℝ] H¹(0, L)`. -/
def h3ToH1L {L : ℝ} : SpatialH3 L →L[ℝ] SpatialH1 L :=
  (TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩) (p := 2) 1).comp
    h3ToH2L

/-- Continuous `L²(0, L)` value projection on `H³(0, L)`. -/
def h3ValueL {L : ℝ} : SpatialH3 L →L[ℝ] SpatialL2 L :=
  TauCeti.Wkp.valueL (mu := volume) (Omega := ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩) (p := 2) 3

/-- Definitional formula for `h3ToH2L`. -/
theorem h3ToH2L_apply {L : ℝ} (u : SpatialH3 L) :
    h3ToH2L u = TauCeti.Wkp.lowerOrder 2 u :=
  TauCeti.Wkp.lowerOrderL_apply 2 u

/-- Definitional formula for `h3ToH1L`. -/
theorem h3ToH1L_apply {L : ℝ} (u : SpatialH3 L) :
    h3ToH1L u = TauCeti.Wkp.lowerOrder 1 (h3ToH2L u) :=
  TauCeti.Wkp.lowerOrderL_apply 1 (h3ToH2L u)

/-- Definitional formula for `h3ValueL`. -/
theorem h3ValueL_apply {L : ℝ} (u : SpatialH3 L) :
    h3ValueL u = TauCeti.Wkp.value 3 u :=
  TauCeti.Wkp.valueL_apply 3 u

/-- `h3ValueL` is injective: an element of `H³(0, L)` is uniquely determined by its `L²` value. -/
theorem h3ValueL_injective {L : ℝ} : Function.Injective (h3ValueL (L := L)) := by
  intro u v h
  rw [h3ValueL_apply, h3ValueL_apply] at h
  exact TauCeti.Wkp.ext 3 h

/-- Compatibility of `h3ValueL` with `W1p.value ∘ h3ToH1L`. -/
theorem value_h3ToH1L {L : ℝ} (u : SpatialH3 L) :
    TauCeti.W1p.value (h3ToH1L u) = h3ValueL u := by
  rw [h3ToH1L_apply, h3ToH2L_apply, h3ValueL_apply, TauCeti.Wkp.value_lowerOrder_one,
    ← TauCeti.Wkp.value_succ 2 u]

/-- Helper constructing the weak first derivative of `u ∈ H³(0, L)` inside `H²(0, L)`. -/
private def h3Deriv1H2Fun {L : ℝ} (u : SpatialH3 L) : SpatialH2 L :=
  let w₁ : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ 2 1 :=
    TauCeti.Wkp.derivW1pL 0 L 2 (h3ToH2L u)
  let compEval : (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ ℝ (ℝ →L[ℝ] ℝ) ℝ evalOneL
  let D : Lp (ℝ →L[ℝ] ℝ) 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    compEval.compLpL 2 (volume.restrict (Ioo (0 : ℝ) L)) (TauCeti.Wkp.iteratedGradient 2 u)
  have hD : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩
      (TauCeti.Wkp.iteratedGradient 0 w₁) D := by
    have hH := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 1 u
    have hcomp := hH.clm_comp evalOneL
    rw [TauCeti.Wkp.iteratedGradient_zero w₁]
    refine (hcomp.congr_ae ?_).congr_ae_deriv ?_
    · have hlo : TauCeti.Wkp.lowerOrder 2 u = h3ToH2L u := (h3ToH2L_apply u).symm
      rw [hlo]
      filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae (h3ToH2L u)] with x hx
      exact hx.symm
    · filter_upwards [compEval.coeFn_compLpL (μ := volume.restrict (Ioo (0 : ℝ) L)) (p := 2)
        (TauCeti.Wkp.iteratedGradient 2 u)] with x hx
      exact hx.symm
  TauCeti.Wkp.mk 0 w₁ D hD

private lemma lowerOrder_h3Deriv1H2Fun {L : ℝ} (u : SpatialH3 L) :
    TauCeti.Wkp.lowerOrder 1 (h3Deriv1H2Fun u) = TauCeti.Wkp.derivW1pL 0 L 2 (h3ToH2L u) :=
  TauCeti.Wkp.lowerOrder_mk 0 _ _ _

private lemma value_h3Deriv1H2Fun {L : ℝ} (u : SpatialH3 L) :
    TauCeti.Wkp.value 2 (h3Deriv1H2Fun u) = TauCeti.W1p.gradient (h3ToH1L u) := by
  rw [← TauCeti.Wkp.value_lowerOrder_one, lowerOrder_h3Deriv1H2Fun, TauCeti.Wkp.value_derivW1pL,
    ← h3ToH1L_apply]

private lemma iteratedGradient_h3Deriv1H2Fun {L : ℝ} (u : SpatialH3 L) :
    TauCeti.Wkp.iteratedGradient 1 (h3Deriv1H2Fun u) =
      (ContinuousLinearMap.compL ℝ ℝ (ℝ →L[ℝ] ℝ) ℝ evalOneL).compLpL 2
        (volume.restrict (Ioo (0 : ℝ) L)) (TauCeti.Wkp.iteratedGradient 2 u) :=
  TauCeti.Wkp.iteratedGradient_mk 0 _ _ _

/-- Continuous linear weak first-derivative map `H³(0, L) →L[ℝ] H²(0, L)`. -/
def h3Deriv1H2L {L : ℝ} : SpatialH3 L →L[ℝ] SpatialH2 L :=
  LinearMap.mkContinuous
    { toFun := h3Deriv1H2Fun
      map_add' := fun u v ↦ by
        apply TauCeti.Wkp.ext 2
        rw [TauCeti.Wkp.value_add, value_h3Deriv1H2Fun, value_h3Deriv1H2Fun,
          value_h3Deriv1H2Fun, map_add, TauCeti.W1p.gradient_add]
      map_smul' := fun c u ↦ by
        apply TauCeti.Wkp.ext 2
        rw [RingHom.id_apply, TauCeti.Wkp.value_smul, value_h3Deriv1H2Fun,
          value_h3Deriv1H2Fun, map_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
          TauCeti.W1p.gradientL_apply] }
    3 fun u ↦ by
      have h1 : ‖TauCeti.Wkp.lowerOrder 1 (h3Deriv1H2Fun u)‖ ≤ 2 * ‖u‖ := by
        rw [lowerOrder_h3Deriv1H2Fun]
        calc
          ‖TauCeti.Wkp.derivW1pL 0 L 2 (h3ToH2L u)‖
              ≤ ‖TauCeti.Wkp.derivW1pL (a := 0) (b := L) (p := 2)‖ * ‖h3ToH2L u‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ 2 * ‖h3ToH2L u‖ :=
            mul_le_mul_of_nonneg_right TauCeti.Wkp.norm_derivW1pL_le (norm_nonneg _)
          _ ≤ 2 * ‖u‖ := by
            rw [h3ToH2L_apply]
            exact mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_lowerOrder_le 2 u) (by norm_num)
      have heval : ‖evalOneL‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
        simpa [evalOneL] using A.le_opNorm (1 : ℝ)
      have h2 : ‖TauCeti.Wkp.iteratedGradient 1 (h3Deriv1H2Fun u)‖ ≤ ‖u‖ := by
        rw [iteratedGradient_h3Deriv1H2Fun]
        have hcomp_le :
            ‖(ContinuousLinearMap.compL ℝ ℝ (ℝ →L[ℝ] ℝ) ℝ evalOneL).compLpL 2
              (volume.restrict (Ioo (0 : ℝ) L)) (TauCeti.Wkp.iteratedGradient 2 u)‖ ≤
              ‖TauCeti.Wkp.iteratedGradient 2 u‖ := by
          refine Lp.norm_le_norm_of_ae_le ?_
          have hae := (ContinuousLinearMap.compL ℝ ℝ (ℝ →L[ℝ] ℝ) ℝ evalOneL).coeFn_compLpL
            (p := 2) (μ := volume.restrict (Ioo (0 : ℝ) L)) (TauCeti.Wkp.iteratedGradient 2 u)
          filter_upwards [hae] with x hx
          rw [hx]
          change ‖evalOneL.comp (TauCeti.Wkp.iteratedGradient 2 u x)‖ ≤ _
          calc
            ‖evalOneL.comp (TauCeti.Wkp.iteratedGradient 2 u x)‖
                ≤ ‖evalOneL‖ * ‖TauCeti.Wkp.iteratedGradient 2 u x‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ 1 * ‖TauCeti.Wkp.iteratedGradient 2 u x‖ :=
              mul_le_mul_of_nonneg_right heval (norm_nonneg _)
            _ = ‖TauCeti.Wkp.iteratedGradient 2 u x‖ := one_mul _
        exact hcomp_le.trans (TauCeti.Wkp.norm_iteratedGradient_le 2 u)
      change ‖h3Deriv1H2Fun u‖ ≤ 3 * ‖u‖
      have hsum := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 (h3Deriv1H2Fun u)
      linarith

/-- Continuous linear weak first-derivative map `H³(0, L) →L[ℝ] H¹(0, L)`. -/
def h3Deriv1H1L {L : ℝ} : SpatialH3 L →L[ℝ] SpatialH1 L :=
  (TauCeti.Wkp.derivW1pL 0 L 2).comp h3ToH2L

/-- Continuous linear weak first-derivative map `H³(0, L) →L[ℝ] L²(0, L)` (`η ↦ η_x`). -/
def h3Deriv1L2L {L : ℝ} : SpatialH3 L →L[ℝ] SpatialL2 L :=
  TauCeti.W1p.gradientL.comp h3ToH1L

/-- Continuous linear weak second-derivative map `H³(0, L) →L[ℝ] H¹(0, L)` (`η ↦ η_{xx}`). -/
def h3Deriv2H1L {L : ℝ} : SpatialH3 L →L[ℝ] SpatialH1 L :=
  (TauCeti.Wkp.derivW1pL 0 L 2).comp h3Deriv1H2L

/-- Continuous linear weak second-derivative map `H³(0, L) →L[ℝ] L²(0, L)` (`η ↦ η_{xx}`). -/
def h3Deriv2L2L {L : ℝ} : SpatialH3 L →L[ℝ] SpatialL2 L :=
  TauCeti.W1p.valueL.comp h3Deriv2H1L

/-- Continuous linear weak third-derivative map `H³(0, L) →L[ℝ] L²(0, L)` (`η ↦ η_{xxx}`). -/
def h3Deriv3L2L {L : ℝ} : SpatialH3 L →L[ℝ] SpatialL2 L :=
  TauCeti.W1p.gradientL.comp h3Deriv2H1L

/-- `h3Deriv1H2L` projects to `h3Deriv1H1L` under `Wkp.lowerOrder 1`. -/
theorem lowerOrder_h3Deriv1H2L {L : ℝ} (u : SpatialH3 L) :
    TauCeti.Wkp.lowerOrder 1 (h3Deriv1H2L u) = h3Deriv1H1L u :=
  lowerOrder_h3Deriv1H2Fun u

/-- The `L²` value of `h3Deriv1H1L u` equals `h3Deriv1L2L u`. -/
theorem value_h3Deriv1H1L {L : ℝ} (u : SpatialH3 L) :
    TauCeti.W1p.value (h3Deriv1H1L u) = h3Deriv1L2L u := by
  change TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 L 2 (h3ToH2L u)) =
    TauCeti.W1p.gradientL (h3ToH1L u)
  rw [TauCeti.Wkp.value_derivW1pL, TauCeti.W1p.gradientL_apply, h3ToH1L_apply]

/-- The `L²` value of `h3Deriv2H1L u` equals `h3Deriv2L2L u`. -/
theorem value_h3Deriv2H1L {L : ℝ} (u : SpatialH3 L) :
    TauCeti.W1p.value (h3Deriv2H1L u) = h3Deriv2L2L u :=
  (TauCeti.W1p.valueL_apply (h3Deriv2H1L u)).symm

/-- The weak gradient of `h3ToH1L u` equals `h3Deriv1L2L u`. -/
theorem gradient_h3ToH1L {L : ℝ} (u : SpatialH3 L) :
    TauCeti.W1p.gradient (h3ToH1L u) = h3Deriv1L2L u :=
  (TauCeti.W1p.gradientL_apply (h3ToH1L u)).symm

/-- The weak gradient of `h3Deriv1H1L u` equals `h3Deriv2L2L u`. -/
theorem gradient_h3Deriv1H1L {L : ℝ} (u : SpatialH3 L) :
    TauCeti.W1p.gradient (h3Deriv1H1L u) = h3Deriv2L2L u := by
  rw [← value_h3Deriv2H1L]
  change TauCeti.W1p.gradient (h3Deriv1H1L u) =
    TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 L 2 (h3Deriv1H2L u))
  rw [TauCeti.Wkp.value_derivW1pL, lowerOrder_h3Deriv1H2L]

/-- The weak gradient of `h3Deriv2H1L u` equals `h3Deriv3L2L u`. -/
theorem gradient_h3Deriv2H1L {L : ℝ} (u : SpatialH3 L) :
    TauCeti.W1p.gradient (h3Deriv2H1L u) = h3Deriv3L2L u :=
  (TauCeti.W1p.gradientL_apply (h3Deriv2H1L u)).symm

/-- Almost everywhere on `(0, L)`, `h3Deriv2L2L u` equals
`x ↦ iteratedGradient 1 (h3ToH2L u) x 1`. -/
theorem h3Deriv2L2L_ae_eq {L : ℝ} (u : SpatialH3 L) :
    (h3Deriv2L2L u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 (h3ToH2L u) x 1 := by
  rw [← gradient_h3Deriv1H1L]
  exact TauCeti.Wkp.gradient_derivW1pL_ae (h3ToH2L u)

/-- Almost everywhere on `(0, L)`, `h3Deriv3L2L u` equals `x ↦ iteratedGradient 2 u x 1 1`. -/
theorem h3Deriv3L2L_ae_eq {L : ℝ} (u : SpatialH3 L) :
    (h3Deriv3L2L u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 2 u x 1 1 := by
  have h1 := TauCeti.Wkp.gradient_derivW1pL_ae (h3Deriv1H2L u)
  have h2 := (ContinuousLinearMap.compL ℝ ℝ (ℝ →L[ℝ] ℝ) ℝ evalOneL).coeFn_compLpL
    (p := 2) (μ := volume.restrict (Ioo (0 : ℝ) L)) (TauCeti.Wkp.iteratedGradient 2 u)
  have h3 : TauCeti.Wkp.iteratedGradient 1 (h3Deriv1H2L u) =
      (ContinuousLinearMap.compL ℝ ℝ (ℝ →L[ℝ] ℝ) ℝ evalOneL).compLpL 2
        (volume.restrict (Ioo (0 : ℝ) L)) (TauCeti.Wkp.iteratedGradient 2 u) :=
    iteratedGradient_h3Deriv1H2Fun u
  filter_upwards [h1, h2] with x hx1 hx2
  have hgrad : h3Deriv3L2L u = TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 L 2 (h3Deriv1H2L u)) :=
    TauCeti.W1p.gradientL_apply _
  rw [hgrad, hx1, h3, hx2]
  rfl

/-- Continuous representative of `u ∈ H³(0, L)` on `[0, L]`. -/
def h3Rep0L {L : ℝ} (hL : 0 < L) : SpatialH3 L →L[ℝ] C(Icc (0 : ℝ) L, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL hL).comp h3ToH1L

/-- Continuous representative of the first derivative `u_x` on `[0, L]` for `u ∈ H³(0, L)`. -/
def h3Rep1L {L : ℝ} (hL : 0 < L) : SpatialH3 L →L[ℝ] C(Icc (0 : ℝ) L, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL hL).comp h3Deriv1H1L

/-- Continuous representative of the second derivative `u_{xx}` on `[0, L]` for `u ∈ H³(0, L)`. -/
def h3Rep2L {L : ℝ} (hL : 0 < L) : SpatialH3 L →L[ℝ] C(Icc (0 : ℝ) L, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL hL).comp h3Deriv2H1L

/-- Evaluation formula for `h3Rep0L` via `W1p.intervalRepresentativeL`. -/
theorem h3Rep0L_apply {L : ℝ} (hL : 0 < L) (u : SpatialH3 L) :
    h3Rep0L hL u = TauCeti.W1p.intervalRepresentativeL hL (h3ToH1L u) := by
  rfl

/-- Evaluation formula for `h3Rep1L` via `W1p.intervalRepresentativeL`. -/
theorem h3Rep1L_apply {L : ℝ} (hL : 0 < L) (u : SpatialH3 L) :
    h3Rep1L hL u = TauCeti.W1p.intervalRepresentativeL hL (h3Deriv1H1L u) := by
  rfl

/-- Evaluation formula for `h3Rep2L` via `W1p.intervalRepresentativeL`. -/
theorem h3Rep2L_apply {L : ℝ} (hL : 0 < L) (u : SpatialH3 L) :
    h3Rep2L hL u = TauCeti.W1p.intervalRepresentativeL hL (h3Deriv2H1L u) := by
  rfl

/-- Continuous linear trace `u ↦ u(0)` on `H³(0, L)`. -/
def h3Trace0 {L : ℝ} (hL : 0 < L) : SpatialH3 L →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨0, left_mem_Icc.mpr hL.le⟩ : Icc (0 : ℝ) L)).comp (h3Rep0L hL)

/-- Continuous linear trace `u ↦ u(L)` on `H³(0, L)`. -/
def h3TraceL {L : ℝ} (hL : 0 < L) : SpatialH3 L →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨L, right_mem_Icc.mpr hL.le⟩ : Icc (0 : ℝ) L)).comp (h3Rep0L hL)

/-- Continuous linear first-derivative trace `u ↦ u_x(0)` on `H³(0, L)`. -/
def h3DerivTrace0 {L : ℝ} (hL : 0 < L) : SpatialH3 L →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨0, left_mem_Icc.mpr hL.le⟩ : Icc (0 : ℝ) L)).comp (h3Rep1L hL)

/-- Continuous linear first-derivative trace `u ↦ u_x(L)` on `H³(0, L)`. -/
def h3DerivTraceL {L : ℝ} (hL : 0 < L) : SpatialH3 L →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨L, right_mem_Icc.mpr hL.le⟩ : Icc (0 : ℝ) L)).comp (h3Rep1L hL)

/-- Evaluation formula for `h3Trace0` via the continuous representative `h3Rep0L`. -/
theorem h3Trace0_apply {L : ℝ} (hL : 0 < L) (u : SpatialH3 L) :
    h3Trace0 hL u = h3Rep0L hL u ⟨0, left_mem_Icc.mpr hL.le⟩ := by
  rfl

/-- Evaluation formula for `h3TraceL` via the continuous representative `h3Rep0L`. -/
theorem h3TraceL_apply {L : ℝ} (hL : 0 < L) (u : SpatialH3 L) :
    h3TraceL hL u = h3Rep0L hL u ⟨L, right_mem_Icc.mpr hL.le⟩ := by
  rfl

/-- Evaluation formula for `h3DerivTrace0` via the continuous representative `h3Rep1L`. -/
theorem h3DerivTrace0_apply {L : ℝ} (hL : 0 < L) (u : SpatialH3 L) :
    h3DerivTrace0 hL u = h3Rep1L hL u ⟨0, left_mem_Icc.mpr hL.le⟩ := by
  rfl

/-- Evaluation formula for `h3DerivTraceL` via the continuous representative `h3Rep1L`. -/
theorem h3DerivTraceL_apply {L : ℝ} (hL : 0 < L) (u : SpatialH3 L) :
    h3DerivTraceL hL u = h3Rep1L hL u ⟨L, right_mem_Icc.mpr hL.le⟩ := by
  rfl

/-- Membership of `h3ToH1L u` in `H₀¹(0, L)` is equivalent to vanishing endpoint traces
`u(0) = 0` and `u(L) = 0`. -/
theorem h3ToH1L_mem_h01_iff {L : ℝ} (hL : 0 < L) (u : SpatialH3 L) :
    h3ToH1L u ∈ SpatialH01Submodule L ↔ h3Trace0 hL u = 0 ∧ h3TraceL hL u = 0 := by
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hL,
    TauCeti.W1p.intervalTraceL_apply, Prod.ext_iff]
  rfl

/-- Smooth `C³([0, L])` constructor for `SpatialH3 L`: any `u ∈ C³([0, L])` defines an element
`w ∈ H³(0, L)` whose continuous representatives `h3Rep0L`, `h3Rep1L`, `h3Rep2L` agree pointwise on
`[0, L]` with `u`, `u'`, and `u''`, and whose weak third derivative agrees almost everywhere on
`(0, L)` with `iteratedDerivWithin 3 u [0, L]`. -/
theorem exists_spatialH3_of_contDiffOn {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 u (Icc (0 : ℝ) L)) :
    ∃ w : SpatialH3 L,
      (∀ x : Icc (0 : ℝ) L, h3Rep0L hL w x = u x) ∧
      (∀ x : Icc (0 : ℝ) L, h3Rep1L hL w x = derivWithin u (Icc (0 : ℝ) L) x) ∧
      (∀ x : Icc (0 : ℝ) L,
        h3Rep2L hL w x = derivWithin (derivWithin u (Icc (0 : ℝ) L)) (Icc (0 : ℝ) L) x) ∧
      (h3Deriv3L2L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
        iteratedDerivWithin 3 u (Icc (0 : ℝ) L) := by
  have hun : UniqueDiffOn ℝ (Icc (0 : ℝ) L) := uniqueDiffOn_Icc hL
  set u1 : ℝ → ℝ := derivWithin u (Icc (0 : ℝ) L)
  set u2 : ℝ → ℝ := derivWithin u1 (Icc (0 : ℝ) L)
  set u3 : ℝ → ℝ := iteratedDerivWithin 3 u (Icc (0 : ℝ) L)
  have hu1_cd : ContDiffOn ℝ 2 u1 (Icc (0 : ℝ) L) := hu.derivWithin hun (by norm_num)
  have hu2_cd : ContDiffOn ℝ 1 u2 (Icc (0 : ℝ) L) := hu1_cd.derivWithin hun (by norm_num)
  have hu3_eq : EqOn u3 (derivWithin u2 (Icc (0 : ℝ) L)) (Icc (0 : ℝ) L) := by
    intro x hx
    change iteratedDerivWithin 3 u (Icc (0 : ℝ) L) x = derivWithin u2 (Icc (0 : ℝ) L) x
    rw [iteratedDerivWithin_succ]
    have h2eq : EqOn (iteratedDerivWithin 2 u (Icc (0 : ℝ) L)) u2 (Icc (0 : ℝ) L) := by
      intro y _
      simp only [u2, u1, iteratedDerivWithin_succ, iteratedDerivWithin_zero]
    exact derivWithin_congr h2eq (h2eq hx)
  have hu3_cont : ContinuousOn u3 (Icc (0 : ℝ) L) :=
    (hu2_cd.continuousOn_derivWithin hun le_rfl).congr hu3_eq
  have hm0 : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    hu.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hm1 : MemLp u1 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    hu1_cd.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hm2 : MemLp u2 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    hu2_cd.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hm3 : MemLp u3 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    hu3_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have h1_Ioo : ∀ x ∈ Ioo (0 : ℝ) L, HasDerivAt u (u1 x) x := fun x hx ↦ by
    have hmem : Icc (0 : ℝ) L ∈ nhds x :=
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
    have hdiff : DifferentiableAt ℝ u x :=
      ((hu x (Ioo_subset_Icc_self hx)).contDiffAt hmem).differentiableAt (by norm_num)
    have hdw : u1 x = deriv u x := derivWithin_of_mem_nhds hmem
    rw [hdw]
    exact hdiff.hasDerivAt
  have h2_Ioo : ∀ x ∈ Ioo (0 : ℝ) L, HasDerivAt u1 (u2 x) x := fun x hx ↦ by
    have hmem : Icc (0 : ℝ) L ∈ nhds x :=
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
    have hdiff : DifferentiableAt ℝ u1 x :=
      ((hu1_cd x (Ioo_subset_Icc_self hx)).contDiffAt hmem).differentiableAt (by norm_num)
    have hdw : u2 x = deriv u1 x := derivWithin_of_mem_nhds hmem
    rw [hdw]
    exact hdiff.hasDerivAt
  have h3_Ioo : ∀ x ∈ Ioo (0 : ℝ) L, HasDerivAt u2 (u3 x) x := fun x hx ↦ by
    have hmem : Icc (0 : ℝ) L ∈ nhds x :=
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
    have hdiff : DifferentiableAt ℝ u2 x :=
      ((hu2_cd x (Ioo_subset_Icc_self hx)).contDiffAt hmem).differentiableAt one_ne_zero
    rw [hu3_eq (Ioo_subset_Icc_self hx), derivWithin_of_mem_nhds hmem]
    exact hdiff.hasDerivAt
  have hd1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ u u1 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hu.continuousOn.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      (hu1_cd.continuousOn.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      fun x hx ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          (h1_Ioo x hx).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ u1 u2 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hu1_cd.continuousOn.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      (hu2_cd.continuousOn.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      fun x hx ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          (h2_Ioo x hx).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd3 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ u2 u3 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hu2_cd.continuousOn.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      (hu3_cont.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      fun x hx ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
          (h3_Ioo x hx).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  obtain ⟨w₂, hw₂0, hw₂1, hw₂2⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hm0 hm1 hm2 hd1 hd2
  let smulOne1 : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  let smulOne2 : ℝ →L[ℝ] TauCeti.IteratedGradient ℝ 2 :=
    (ContinuousLinearMap.smulRightL ℝ ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ →L[ℝ] ℝ)).comp smulOne1
  let D₃ : Lp (TauCeti.IteratedGradient ℝ 2) 2 (volume.restrict (Ioo (0 : ℝ) L)) :=
    smulOne2.compLpL 2 (volume.restrict (Ioo (0 : ℝ) L)) (hm3.toLp u3)
  have hD₃_ae : (D₃ : ℝ → TauCeti.IteratedGradient ℝ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun x ↦ smulOne2 (u3 x) := by
    filter_upwards [smulOne2.coeFn_compLpL (μ := volume.restrict (Ioo (0 : ℝ) L)) (p := 2)
      (hm3.toLp u3), hm3.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  have hiter1_ae : (TauCeti.Wkp.iteratedGradient 1 w₂ : ℝ → ℝ →L[ℝ] ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) L)] fun x ↦ smulOne1 (u2 x) := by
    filter_upwards [hw₂2] with x hx
    apply ContinuousLinearMap.ext
    intro v
    have hv : TauCeti.Wkp.iteratedGradient 1 w₂ x v =
        v * TauCeti.Wkp.iteratedGradient 1 w₂ x 1 := by
      simpa only [smul_eq_mul, mul_one] using
        map_smul (TauCeti.Wkp.iteratedGradient 1 w₂ x) v (1 : ℝ)
    rw [hv, hx]
    simp [smulOne1, smul_eq_mul]
  have hF₃ : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩
      (TauCeti.Wkp.iteratedGradient 1 w₂) D₃ := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := (hd3.clm_comp smulOne1).smul_direction v
    simp only [smul_eq_mul, mul_one] at hsmul
    refine (hsmul.congr_ae hiter1_ae.symm).congr_ae_deriv ?_
    filter_upwards [hD₃_ae] with x hx
    rw [hx]
    apply ContinuousLinearMap.ext
    intro y
    simp only [Pi.smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul, smulOne2, smulOne1]
  let w : SpatialH3 L := TauCeti.Wkp.mk 1 w₂ D₃ hF₃
  have hw_toH2 : h3ToH2L w = w₂ := by
    rw [h3ToH2L_apply]
    exact TauCeti.Wkp.lowerOrder_mk 1 w₂ D₃ hF₃
  have hw_val : (h3ValueL w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] u := by
    rw [h3ValueL_apply]
    change (TauCeti.Wkp.value 3 (TauCeti.Wkp.mk 1 w₂ D₃ hF₃) : ℝ → ℝ) =ᵐ[_] u
    rw [TauCeti.Wkp.value_mk 1 w₂ D₃ hF₃]
    exact hw₂0
  have hw_d1 : (h3Deriv1L2L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] u1 := by
    have : h3Deriv1L2L w = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w₂) := by
      rw [← value_h3Deriv1H1L]
      change TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 L 2 (h3ToH2L w)) = _
      rw [hw_toH2, TauCeti.Wkp.value_derivW1pL]
    rw [this]
    exact hw₂1
  have hw_d2 : (h3Deriv2L2L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] u2 := by
    refine (h3Deriv2L2L_ae_eq w).trans ?_
    rw [hw_toH2]
    exact hw₂2
  have hw_d3 : (h3Deriv3L2L w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] u3 := by
    refine (h3Deriv3L2L_ae_eq w).trans ?_
    change (fun x ↦ TauCeti.Wkp.iteratedGradient 2 (TauCeti.Wkp.mk 1 w₂ D₃ hF₃) x 1 1) =ᵐ[_] u3
    rw [TauCeti.Wkp.iteratedGradient_mk 1 w₂ D₃ hF₃]
    filter_upwards [hD₃_ae] with x hx
    rw [hx]
    change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (u3 x)) 1) 1 = u3 x
    simp [ContinuousLinearMap.smulRight_apply]
  let c0 : C(Icc (0 : ℝ) L, ℝ) := ⟨(Icc (0 : ℝ) L).domRestrict u, hu.continuousOn.domRestrict⟩
  let c1 : C(Icc (0 : ℝ) L, ℝ) := ⟨(Icc (0 : ℝ) L).domRestrict u1, hu1_cd.continuousOn.domRestrict⟩
  let c2 : C(Icc (0 : ℝ) L, ℝ) := ⟨(Icc (0 : ℝ) L).domRestrict u2, hu2_cd.continuousOn.domRestrict⟩
  have hrep0 : h3Rep0L hL w = c0 := by
    change TauCeti.W1p.intervalRepresentativeL hL (h3ToH1L w) = c0
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff hL (h3ToH1L w) c0).2 ?_
    rw [value_h3ToH1L]
    filter_upwards [hw_val, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx]
    change u x = u (projIcc (0 : ℝ) L hL.le x).1
    rw [projIcc_of_mem hL.le (Ioo_subset_Icc_self hmem)]
  have hrep1 : h3Rep1L hL w = c1 := by
    change TauCeti.W1p.intervalRepresentativeL hL (h3Deriv1H1L w) = c1
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff hL (h3Deriv1H1L w) c1).2 ?_
    rw [value_h3Deriv1H1L]
    filter_upwards [hw_d1, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx]
    change u1 x = u1 (projIcc (0 : ℝ) L hL.le x).1
    rw [projIcc_of_mem hL.le (Ioo_subset_Icc_self hmem)]
  have hrep2 : h3Rep2L hL w = c2 := by
    change TauCeti.W1p.intervalRepresentativeL hL (h3Deriv2H1L w) = c2
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff hL (h3Deriv2H1L w) c2).2 ?_
    rw [value_h3Deriv2H1L]
    filter_upwards [hw_d2, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx]
    change u2 x = u2 (projIcc (0 : ℝ) L hL.le x).1
    rw [projIcc_of_mem hL.le (Ioo_subset_Icc_self hmem)]
  refine ⟨w, ?_, ?_, ?_, hw_d3⟩
  · intro x; exact congrArg (fun f : C(Icc (0 : ℝ) L, ℝ) ↦ f x) hrep0
  · intro x; exact congrArg (fun f : C(Icc (0 : ℝ) L, ℝ) ↦ f x) hrep1
  · intro x; exact congrArg (fun f : C(Icc (0 : ℝ) L, ℝ) ↦ f x) hrep2

/-- Continuous linear `L²(0, 1)` value projection on `DelayH1`. -/
def delayValueL : DelayH1 →L[ℝ] DelayL2 :=
  TauCeti.W1p.valueL

/-- Continuous linear weak-derivative map `z ↦ z_ρ` on `DelayH1`. -/
def delayDerivL : DelayH1 →L[ℝ] DelayL2 :=
  TauCeti.W1p.gradientL

/-- Evaluation formula for `delayValueL` via `W1p.value`. -/
@[simp]
theorem delayValueL_apply (z : DelayH1) :
    delayValueL z = TauCeti.W1p.value z :=
  TauCeti.W1p.valueL_apply z

/-- Evaluation formula for `delayDerivL` via `W1p.gradient`. -/
@[simp]
theorem delayDerivL_apply (z : DelayH1) :
    delayDerivL z = TauCeti.W1p.gradient z :=
  TauCeti.W1p.gradientL_apply z

/-- `delayValueL` is injective on `DelayH1`. -/
theorem delayValueL_injective : Function.Injective delayValueL := by
  intro u v h
  apply TauCeti.W1p.ext_value
  rw [← delayValueL_apply, ← delayValueL_apply]
  exact h

/-- Continuous representative of `z ∈ H¹(0, 1)` on `[0, 1]`. -/
def delayRepL : DelayH1 →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one

/-- Evaluation formula for `delayRepL` via `W1p.intervalRepresentativeL`. -/
theorem delayRepL_apply (z : DelayH1) :
    delayRepL z = TauCeti.W1p.intervalRepresentativeL zero_lt_one z := by
  rfl

/-- Continuous linear endpoint trace `z ↦ z(0)` on `DelayH1`. -/
def delayTrace0 : DelayH1 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1)).comp delayRepL

/-- Continuous linear endpoint trace `z ↦ z(1)` on `DelayH1`. -/
def delayTrace1 : DelayH1 →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1)).comp delayRepL

@[simp]
theorem delayTrace0_apply (z : DelayH1) :
    delayTrace0 z = delayRepL z ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
  rfl

@[simp]
theorem delayTrace1_apply (z : DelayH1) :
    delayTrace1 z = delayRepL z ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
  rfl

/-! ### Section 3: The Bourgain-Type Space `B = C([0, T], X₀) ∩ L²(0, T; [H¹(0, L)]²)` -/

/-- The coupled spatial `H¹` space `[H¹(0, L)]²` with its `L²` product norm. -/
abbrev PairH1 (L : ℝ) : Type :=
  WithLp 2 (SpatialH1 L × SpatialH1 L)

/-- The canonical continuous linear value embedding `[H¹(0, L)]² →L[ℝ] X₀`. -/
def pairH1ValueL (L : ℝ) : PairH1 L →L[ℝ] PairL2 L :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialL2 L) (SpatialL2 L)).symm.toContinuousLinearMap.comp
    ((TauCeti.W1p.valueL.prodMap TauCeti.W1p.valueL).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialH1 L) (SpatialH1 L)).toContinuousLinearMap)

/-- The canonical continuous linear spatial-derivative operator `[H¹(0, L)]² →L[ℝ] X₀`. -/
def pairH1DerivL (L : ℝ) : PairH1 L →L[ℝ] PairL2 L :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialL2 L) (SpatialL2 L)).symm.toContinuousLinearMap.comp
    ((TauCeti.W1p.gradientL.prodMap TauCeti.W1p.gradientL).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (SpatialH1 L) (SpatialH1 L)).toContinuousLinearMap)

@[simp]
theorem pairH1ValueL_fst {L : ℝ} (w : PairH1 L) :
    (pairH1ValueL L w).fst = TauCeti.W1p.value w.fst := by
  exact TauCeti.W1p.valueL_apply w.fst

@[simp]
theorem pairH1ValueL_snd {L : ℝ} (w : PairH1 L) :
    (pairH1ValueL L w).snd = TauCeti.W1p.value w.snd := by
  exact TauCeti.W1p.valueL_apply w.snd

@[simp]
theorem pairH1DerivL_fst {L : ℝ} (w : PairH1 L) :
    (pairH1DerivL L w).fst = TauCeti.W1p.gradient w.fst := by
  exact TauCeti.W1p.gradientL_apply w.fst

@[simp]
theorem pairH1DerivL_snd {L : ℝ} (w : PairH1 L) :
    (pairH1DerivL L w).snd = TauCeti.W1p.gradient w.snd := by
  exact TauCeti.W1p.gradientL_apply w.snd

/-- Exact Hilbert norm identity `‖w‖_{[H¹]²}² = ‖pairH1ValueL w‖_{X₀}² + ‖pairH1DerivL w‖_{X₀}²`. -/
theorem pairH1_norm_sq_eq {L : ℝ} (w : PairH1 L) :
    ‖w‖ ^ 2 = ‖pairH1ValueL L w‖ ^ 2 + ‖pairH1DerivL L w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    pairH1ValueL_fst, pairH1ValueL_snd, pairH1DerivL_fst, pairH1DerivL_snd,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  ring

/-- `pairH1ValueL L` is injective on `PairH1 L`. -/
theorem pairH1ValueL_injective (L : ℝ) : Function.Injective (pairH1ValueL L) := by
  intro u v h
  apply WithLp.ofLp_injective 2
  refine Prod.ext (TauCeti.W1p.ext_value ?_) (TauCeti.W1p.ext_value ?_)
  · exact (pairH1ValueL_fst u).symm.trans ((congrArg WithLp.fst h).trans (pairH1ValueL_fst v))
  · exact (pairH1ValueL_snd u).symm.trans ((congrArg WithLp.snd h).trans (pairH1ValueL_snd v))

/-- The Bourgain-type Banach space `B = C([0, T], X₀) ∩ L²(0, T; [H¹(0, L)]²)` consisting of pairs
whose `X₀` values agree almost everywhere on `(0, T)`. -/
structure BourgainSpace (L T : ℝ) where
  /-- Continuous trajectory in `C([0, T], X₀)`. -/
  contPart : C(Icc (0 : ℝ) T, PairL2 L)
  /-- Spatial-`H¹` trajectory in `L²(0, T; [H¹(0, L)]²)`. -/
  h1Part : Lp (PairH1 L) 2 (volume.restrict (Ioo (0 : ℝ) T))
  /-- Compatibility: the `X₀` value of `h1Part` agrees a.e. on `(0, T)` with `contPart`. -/
  compat : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∃ ht : t ∈ Icc (0 : ℝ) T, pairH1ValueL L (h1Part t) = contPart ⟨t, ht⟩

namespace BourgainSpace

/-- The spatial derivative trajectory `(η_x, ω_x) ∈ L²(0, T; X₀)` of a `BourgainSpace` element. -/
def derivPart {L T : ℝ} (u : BourgainSpace L T) :
    Lp (PairL2 L) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  (pairH1DerivL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) u.h1Part

/-- Definitional formula for `derivPart`. -/
theorem derivPart_def {L T : ℝ} (u : BourgainSpace L T) :
    u.derivPart = (pairH1DerivL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) u.h1Part := by
  rfl

/-- Extensionality for `BourgainSpace L T`: equality of `contPart` and `h1Part` suffices. -/
@[ext]
theorem ext {L T : ℝ} {u v : BourgainSpace L T}
    (hc : u.contPart = v.contPart) (hh : u.h1Part = v.h1Part) : u = v := by
  cases u
  cases v
  cases hc
  cases hh
  rfl

/-- Equality of `contPart` alone determines an element of `BourgainSpace L T`. -/
theorem ext_contPart {L T : ℝ} {u v : BourgainSpace L T} (hc : u.contPart = v.contPart) :
    u = v := by
  refine ext hc (Lp.ext ?_)
  filter_upwards [u.compat, v.compat] with t hu hv
  rcases hu with ⟨ht, hu⟩
  rcases hv with ⟨_, hv⟩
  rw [hc] at hu
  exact pairH1ValueL_injective L (hu.trans hv.symm)

instance instAddCommGroup (L T : ℝ) : AddCommGroup (BourgainSpace L T) where
  add u v :=
    { contPart := u.contPart + v.contPart
      h1Part := u.h1Part + v.h1Part
      compat := by
        filter_upwards [u.compat, v.compat, Lp.coeFn_add u.h1Part v.h1Part] with t hu hv hadd
        rcases hu with ⟨ht, hu⟩
        rcases hv with ⟨_, hv⟩
        exact ⟨ht, by rw [hadd, Pi.add_apply, map_add, hu, hv]; rfl⟩ }
  add_assoc u v w := ext (add_assoc u.contPart v.contPart w.contPart)
    (add_assoc u.h1Part v.h1Part w.h1Part)
  zero :=
    { contPart := 0
      h1Part := 0
      compat := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          Lp.coeFn_zero (PairH1 L) 2 (volume.restrict (Ioo (0 : ℝ) T))] with t hmem hz
        refine ⟨Ioo_subset_Icc_self hmem, ?_⟩
        rw [hz]
        exact map_zero (pairH1ValueL L) }
  zero_add u := ext (zero_add u.contPart) (zero_add u.h1Part)
  add_zero u := ext (add_zero u.contPart) (add_zero u.h1Part)
  nsmul n u :=
    { contPart := n • u.contPart
      h1Part := n • u.h1Part
      compat := by
        have hns : (n • u.h1Part : Lp (PairH1 L) 2 (volume.restrict (Ioo (0 : ℝ) T))) =
            (n : ℝ) • u.h1Part := (Nat.cast_smul_eq_nsmul ℝ n u.h1Part).symm
        filter_upwards [u.compat, Lp.coeFn_smul (n : ℝ) u.h1Part] with t hu hsmul
        rcases hu with ⟨ht, hu⟩
        refine ⟨ht, ?_⟩
        have ht' : (n • u.h1Part) t = (n : ℝ) • u.h1Part t := by
          rw [hns]
          exact hsmul
        rw [ht', map_smul, hu, Nat.cast_smul_eq_nsmul]
        rfl }
  nsmul_zero u := ext (zero_nsmul u.contPart) (zero_nsmul u.h1Part)
  nsmul_succ n u := ext (succ_nsmul u.contPart n) (succ_nsmul u.h1Part n)
  neg u :=
    { contPart := -u.contPart
      h1Part := -u.h1Part
      compat := by
        filter_upwards [u.compat, Lp.coeFn_neg u.h1Part] with t hu hneg
        rcases hu with ⟨ht, hu⟩
        exact ⟨ht, by rw [hneg, Pi.neg_apply, map_neg, hu]; rfl⟩ }
  sub u v :=
    { contPart := u.contPart - v.contPart
      h1Part := u.h1Part - v.h1Part
      compat := by
        filter_upwards [u.compat, v.compat, Lp.coeFn_sub u.h1Part v.h1Part] with t hu hv hsub
        rcases hu with ⟨ht, hu⟩
        rcases hv with ⟨_, hv⟩
        exact ⟨ht, by rw [hsub, Pi.sub_apply, map_sub, hu, hv]; rfl⟩ }
  sub_eq_add_neg u v := ext (sub_eq_add_neg u.contPart v.contPart)
    (sub_eq_add_neg u.h1Part v.h1Part)
  zsmul z u :=
    { contPart := z • u.contPart
      h1Part := z • u.h1Part
      compat := by
        have hzs : (z • u.h1Part : Lp (PairH1 L) 2 (volume.restrict (Ioo (0 : ℝ) T))) =
            (z : ℝ) • u.h1Part := (Int.cast_smul_eq_zsmul ℝ z u.h1Part).symm
        filter_upwards [u.compat, Lp.coeFn_smul (z : ℝ) u.h1Part] with t hu hsmul
        rcases hu with ⟨ht, hu⟩
        refine ⟨ht, ?_⟩
        have ht' : (z • u.h1Part) t = (z : ℝ) • u.h1Part t := by
          rw [hzs]
          exact hsmul
        rw [ht', map_smul, hu, Int.cast_smul_eq_zsmul]
        rfl }
  zsmul_zero' u := ext (zero_zsmul u.contPart) (zero_zsmul u.h1Part)
  zsmul_succ' n u := ext (by
    change ((n + 1 : ℕ) : ℤ) • u.contPart = (n : ℤ) • u.contPart + u.contPart
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]) (by
    change ((n + 1 : ℕ) : ℤ) • u.h1Part = (n : ℤ) • u.h1Part + u.h1Part
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n u := ext (by
    change Int.negSucc n • u.contPart = -(((n + 1 : ℕ) : ℤ) • u.contPart)
    rw [negSucc_zsmul, natCast_zsmul]) (by
    change Int.negSucc n • u.h1Part = -(((n + 1 : ℕ) : ℤ) • u.h1Part)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel u := ext (neg_add_cancel u.contPart) (neg_add_cancel u.h1Part)
  add_comm u v := ext (add_comm u.contPart v.contPart) (add_comm u.h1Part v.h1Part)

instance instModule (L T : ℝ) : Module ℝ (BourgainSpace L T) where
  smul c u :=
    { contPart := c • u.contPart
      h1Part := c • u.h1Part
      compat := by
        filter_upwards [u.compat, Lp.coeFn_smul c u.h1Part] with t hu hsmul
        rcases hu with ⟨ht, hu⟩
        exact ⟨ht, by rw [hsmul, Pi.smul_apply, map_smul, hu]; rfl⟩ }
  one_smul u := ext (one_smul ℝ u.contPart) (one_smul ℝ u.h1Part)
  mul_smul a b u := ext (mul_smul a b u.contPart) (mul_smul a b u.h1Part)
  smul_zero c := ext (smul_zero c) (smul_zero c)
  smul_add c u v := ext (smul_add c u.contPart v.contPart) (smul_add c u.h1Part v.h1Part)
  add_smul a b u := ext (add_smul a b u.contPart) (add_smul a b u.h1Part)
  zero_smul u := ext (zero_smul ℝ u.contPart) (zero_smul ℝ u.h1Part)

@[simp] theorem contPart_zero (L T : ℝ) : (0 : BourgainSpace L T).contPart = 0 := by rfl
@[simp] theorem h1Part_zero (L T : ℝ) : (0 : BourgainSpace L T).h1Part = 0 := by rfl
@[simp] theorem contPart_add {L T : ℝ} (u v : BourgainSpace L T) :
    (u + v).contPart = u.contPart + v.contPart := by rfl
@[simp] theorem h1Part_add {L T : ℝ} (u v : BourgainSpace L T) :
    (u + v).h1Part = u.h1Part + v.h1Part := by rfl
@[simp] theorem contPart_sub {L T : ℝ} (u v : BourgainSpace L T) :
    (u - v).contPart = u.contPart - v.contPart := by rfl
@[simp] theorem h1Part_sub {L T : ℝ} (u v : BourgainSpace L T) :
    (u - v).h1Part = u.h1Part - v.h1Part := by rfl
@[simp] theorem contPart_neg {L T : ℝ} (u : BourgainSpace L T) :
    (-u).contPart = -u.contPart := by rfl
@[simp] theorem h1Part_neg {L T : ℝ} (u : BourgainSpace L T) :
    (-u).h1Part = -u.h1Part := by rfl
@[simp] theorem contPart_smul {L T : ℝ} (c : ℝ) (u : BourgainSpace L T) :
    (c • u).contPart = c • u.contPart := by rfl
@[simp] theorem h1Part_smul {L T : ℝ} (c : ℝ) (u : BourgainSpace L T) :
    (c • u).h1Part = c • u.h1Part := by rfl

@[simp] theorem derivPart_sub {L T : ℝ} (u v : BourgainSpace L T) :
    (u - v).derivPart = u.derivPart - v.derivPart := by
  rw [derivPart_def, derivPart_def, derivPart_def, h1Part_sub, map_sub]

/-- The injective linear embedding into `WithLp 1 (C([0, T], X₀) × L²(0, T; X₀))` whose `ℓ¹` norm
is the exact Bourgain norm `‖u.contPart‖ + ‖u.derivPart‖`. -/
def toNormProdₗ (L T : ℝ) :
    BourgainSpace L T →ₗ[ℝ]
      WithLp 1 (C(Icc (0 : ℝ) T, PairL2 L) ×
        Lp (PairL2 L) 2 (volume.restrict (Ioo (0 : ℝ) T))) where
  toFun u := WithLp.toLp 1 (u.contPart, u.derivPart)
  map_add' u v := by
    apply WithLp.ofLp_injective 1
    exact Prod.ext rfl (map_add _ u.h1Part v.h1Part)
  map_smul' c u := by
    apply WithLp.ofLp_injective 1
    exact Prod.ext rfl (map_smul _ c u.h1Part)

theorem toNormProdₗ_injective (L T : ℝ) : Function.Injective (toNormProdₗ L T) := by
  intro u v h
  exact ext_contPart (congrArg WithLp.fst h)

/-- Normed additive group instance on `BourgainSpace L T` with exact norm
`‖u‖ = ‖u.contPart‖ + ‖u.derivPart‖`. -/
instance instNormedAddCommGroup (L T : ℝ) : NormedAddCommGroup (BourgainSpace L T) :=
  { SeminormedAddCommGroup.induced (BourgainSpace L T) _ (toNormProdₗ L T) with
    eq_of_dist_eq_zero := fun h ↦
      toNormProdₗ_injective L T (dist_eq_zero.mp h) }

/-- Normed `ℝ`-vector space instance on `BourgainSpace L T`. -/
instance instNormedSpace (L T : ℝ) : NormedSpace ℝ (BourgainSpace L T) where
  norm_smul_le c u := by
    change ‖toNormProdₗ L T (c • u)‖ ≤ ‖c‖ * ‖toNormProdₗ L T u‖
    rw [map_smul]
    exact norm_smul_le c (toNormProdₗ L T u)

/-- Exact Bourgain norm formula:
`‖u‖ = ‖u.contPart‖ + ‖(pairH1DerivL L).compLpL 2 (volume.restrict (Ioo 0 T)) u.h1Part‖`. -/
theorem norm_eq {L T : ℝ} (u : BourgainSpace L T) :
    ‖u‖ = ‖u.contPart‖ + ‖u.derivPart‖ := by
  change ‖toNormProdₗ L T u‖ = _
  exact WithLp.prod_norm_eq_of_L1 (toNormProdₗ L T u)

/-- Bound on the `L²(0, T; [H¹(0, L)]²)` norm of `u.h1Part` by the Bourgain norm of `u`. -/
theorem norm_h1Part_le {L T : ℝ} (hT : 0 ≤ T) (u : BourgainSpace L T) :
    ‖u.h1Part‖ ≤ (Real.sqrt T + 1) * ‖u‖ := by
  have hval_sq : ‖(pairH1ValueL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) u.h1Part‖ ^ 2 ≤
      T * ‖u.contPart‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        ‖((pairH1ValueL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) u.h1Part) t‖ ^ 2 ≤
          ‖u.contPart‖ ^ 2 := by
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (pairH1ValueL L) u.h1Part, u.compat]
        with t hcomp ⟨ht, hcompat⟩
      rw [hcomp, hcompat]
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm u.contPart ⟨t, ht⟩) 2
    have hint : Integrable
        (fun t ↦ ‖((pairH1ValueL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) u.h1Part) t‖ ^ 2)
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    have hfin : volume (Ioo (0 : ℝ) T) ≠ ⊤ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    have hconst : Integrable (fun _ : ℝ ↦ ‖u.contPart‖ ^ 2) (volume.restrict (Ioo (0 : ℝ) T)) :=
      integrableOn_const hfin
    calc
      ∫ t in Ioo (0 : ℝ) T,
          ‖((pairH1ValueL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) u.h1Part) t‖ ^ 2
          ≤ ∫ _ in Ioo (0 : ℝ) T, ‖u.contPart‖ ^ 2 := integral_mono_ae hint hconst hae
      _ = T * ‖u.contPart‖ ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hT]
  have hsplit : ‖u.h1Part‖ ^ 2 =
      ‖(pairH1ValueL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) u.h1Part‖ ^ 2 +
        ‖u.derivPart‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      ← Lp.integral_norm_sq_eq_norm_sq]
    have h1 : Integrable
        (fun t ↦ ‖((pairH1ValueL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) u.h1Part) t‖ ^ 2)
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    have h2 : Integrable (fun t ↦ ‖u.derivPart t‖ ^ 2) (volume.restrict (Ioo (0 : ℝ) T)) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (pairH1ValueL L) u.h1Part,
      ContinuousLinearMap.coeFn_compLpL (pairH1DerivL L) u.h1Part] with t hv hd
    rw [derivPart_def, hv, hd, pairH1_norm_sq_eq]
  have hsq : ‖u.h1Part‖ ^ 2 ≤ ((Real.sqrt T + 1) * ‖u‖) ^ 2 := by
    rw [hsplit, norm_eq]
    have hTsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
    have hnn1 : 0 ≤ ‖u.contPart‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖u.derivPart‖ := norm_nonneg _
    have hnnT : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
    have hlin : (Real.sqrt T * ‖u.contPart‖) ^ 2 + ‖u.derivPart‖ ^ 2 ≤
        (Real.sqrt T * ‖u.contPart‖ + ‖u.derivPart‖) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hnnT hnn1) hnn2]
    have hmono : Real.sqrt T * ‖u.contPart‖ + ‖u.derivPart‖ ≤
        (Real.sqrt T + 1) * (‖u.contPart‖ + ‖u.derivPart‖) := by
      nlinarith
    have hpow := pow_le_pow_left₀ (by positivity) hmono 2
    have hmulT : (Real.sqrt T * ‖u.contPart‖) ^ 2 = T * ‖u.contPart‖ ^ 2 := by
      rw [mul_pow, hTsq]
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- `BourgainSpace L T` is a Banach space (`CompleteSpace`) whenever `0 ≤ T` (in particular under
`[Fact (0 < T)]`). -/
theorem completeSpace_of_nonneg {L T : ℝ} (hT : 0 ≤ T) :
    CompleteSpace (BourgainSpace L T) := by
  refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
  have hc_cauchy : CauchySeq (fun n ↦ (s n).contPart) := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hs ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    rw [dist_eq_norm, norm_eq, contPart_sub] at hmn
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) hmn
  have hh_cauchy : CauchySeq (fun n ↦ (s n).h1Part) := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    have hpos : 0 < Real.sqrt T + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hs (ε / (Real.sqrt T + 1)) (div_pos hε hpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    rw [dist_eq_norm] at hmn ⊢
    calc
      ‖(s m).h1Part - (s n).h1Part‖ = ‖(s m - s n).h1Part‖ :=
        congrArg norm (h1Part_sub (s m) (s n)).symm
      _ ≤ (Real.sqrt T + 1) * ‖s m - s n‖ := norm_h1Part_le hT (s m - s n)
      _ < (Real.sqrt T + 1) * (ε / (Real.sqrt T + 1)) :=
        mul_lt_mul_of_pos_left hmn hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  obtain ⟨cLim, hcLim⟩ := cauchySeq_tendsto_of_complete hc_cauchy
  obtain ⟨hLim, hhLim⟩ := cauchySeq_tendsto_of_complete hh_cauchy
  have hvalLim : Filter.Tendsto
      (fun n ↦ (pairH1ValueL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) (s n).h1Part)
      Filter.atTop
      (nhds ((pairH1ValueL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) hLim)) :=
    ((pairH1ValueL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T))).continuous.tendsto hLim |>.comp
      hhLim
  have hcompat : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∃ ht : t ∈ Icc (0 : ℝ) T, pairH1ValueL L (hLim t) = cLim ⟨t, ht⟩ := by
    obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hvalLim).exists_seq_tendsto_ae
    filter_upwards [hφ_ae, ae_restrict_mem measurableSet_Ioo,
      ContinuousLinearMap.coeFn_compLpL (pairH1ValueL L) hLim,
      ae_all_iff.mpr fun n ↦ (s (φ n)).compat,
      ae_all_iff.mpr fun n ↦
        ContinuousLinearMap.coeFn_compLpL (pairH1ValueL L) (s (φ n)).h1Part]
      with t htLim htIoo hlimComp hcompat_n hcomp_n
    refine ⟨Ioo_subset_Icc_self htIoo, ?_⟩
    have hcont_t : Filter.Tendsto (fun n ↦ (s (φ n)).contPart ⟨t, Ioo_subset_Icc_self htIoo⟩)
        Filter.atTop (nhds (cLim ⟨t, Ioo_subset_Icc_self htIoo⟩)) :=
      ((ContinuousMap.evalCLM ℝ (⟨t, Ioo_subset_Icc_self htIoo⟩ : Icc (0 : ℝ) T)).continuous.tendsto
        cLim).comp (hcLim.comp hφ_mono.tendsto_atTop)
    have hEq_n : ∀ n,
        ((pairH1ValueL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) (s (φ n)).h1Part) t =
          (s (φ n)).contPart ⟨t, Ioo_subset_Icc_self htIoo⟩ := fun n ↦ by
      rw [hcomp_n n]
      rcases hcompat_n n with ⟨_, hEq⟩
      exact hEq
    have hlim1 : Filter.Tendsto (fun n ↦ (s (φ n)).contPart ⟨t, Ioo_subset_Icc_self htIoo⟩)
        Filter.atTop (nhds (pairH1ValueL L (hLim t))) := by
      rw [← hlimComp]
      exact htLim.congr hEq_n
    exact tendsto_nhds_unique hlim1 hcont_t
  let uLim : BourgainSpace L T := ⟨cLim, hLim, hcompat⟩
  refine ⟨uLim, ?_⟩
  have hdLim : Filter.Tendsto (fun n ↦ (s n).derivPart) Filter.atTop (nhds uLim.derivPart) :=
    ((pairH1DerivL L).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T))).continuous.tendsto hLim |>.comp
      hhLim
  rw [Metric.tendsto_atTop] at hcLim hdLim ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hcLim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hdLim (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_eq, contPart_sub, derivPart_sub]
  have h1 := hN₁ n (le_of_max_le_left hn)
  have h2 := hN₂ n (le_of_max_le_right hn)
  rw [dist_eq_norm] at h1 h2
  linarith

/-- Completeness instance on `BourgainSpace L T` under `[Fact (0 < T)]`. -/
instance instCompleteSpace (L T : ℝ) [Fact (0 < T)] : CompleteSpace (BourgainSpace L T) :=
  completeSpace_of_nonneg (Fact.out : 0 < T).le

end BourgainSpace

end Papers.arxiv_2305_15532

end
