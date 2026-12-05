module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Paulina Sepulveda-Salas, Maciej
   Paszyński, "Solver algorithm for stabilized space-time formulation of advection-dominated
   diffusion problem", arXiv:2306.16514, https://arxiv.org/abs/2306.16514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SobolevDivergence
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Core Space-Time Sobolev Spaces, Operators, Functionals, and Galerkin Matrices

This module defines the canonical Hilbert-space and matrix carriers for the formalization of
`arXiv:2306.16514` (*Solver algorithm for stabilized space-time formulation of
advection-dominated diffusion problem*):

1. Space-time domains `spaceTimeDomain Ω T ⊆ EuclideanSpace ℝ (Fin 3)`, isometric identification
   `spaceTimeToProdEquiv` with `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`, and trace-defined
   trial/test Sobolev subspaces `trialAffSet`, `trialZeroSubmodule` via
   `TauCeti.W1p.frontierTrace`.
2. The weak space-time divergence Hilbert space `HDivSpace ΩT` constructed as a closed subspace of
   `L²(Ω_T; ℝ³) × L²(Ω_T)` via distributional integration by parts against `𝓓(Ω_T, ℝ)`, together
   with spatial/temporal projections and embedding from `(Fin 3 → W1p volume ΩT 2)`.
3. The spatial advection-diffusion operator `ℒφ = -ε ∇_x φ + β φ` (`advDiffCompOp`,
   `advDiffOpX`, `advDiffOpY`, `advDiffSpatialOp`), least-squares functional `leastSquaresJ`,
   Lagrangian `lagrangianG`, and variational system predicates (`SolvesFirstOrderStrong`,
   `SolvesSaddlePointSystem`, `SolvesExpandedConstraintSystem`).
4. Discrete Galerkin matrices (`massMatrix`, `phiMassMatrix`, `phiSigmaMassMatrix`, `derivMatrix`,
   `advDiffMatrix`, `kStiffMatrix`, `spaceTimeStiffMatrix`) built on `Matrix.gramMass` and
   `Matrix.galerkinStiffness`.

## Main declarations

* `SpacePoint`, `SpaceTimePoint`, `spaceTimeDomain`, `spaceTimeToProdEquiv`, `lateralBoundary`,
  `initialSlice`, `trialZeroSubmodule`, `InTrialSpace`.
* `HasWeakDiv`, `HDivJetLp`, `hDivSubmodule`, `HDivSpace`, `HDivSpace.mk`, `HDivSpace.val`,
  `HDivSpace.div`, `HDivSpace.spatialX`, `HDivSpace.spatialY`, `HDivSpace.timeComp`,
  `HDivSpace.ofW1pVec`.
* `advDiffCompOp`, `advDiffOpX`, `advDiffOpY`, `classicalAdvDiffSpatial`, `leastSquaresJ`,
  `lagrangianG`, `SolvesFirstOrderStrong`, `SolvesSaddlePointSystem`,
  `SolvesExpandedConstraintSystem`.
* `massMatrix`, `phiMassMatrix`, `phiSigmaMassMatrix`, `derivMatrix`, `advDiffMatrix`,
  `kStiffMatrix`, `spaceTimeStiffMatrix`.

## Source correspondence

* `camwa.tex` (`arXiv:2306.16514`):
  * Section 2 (`\label{Sec:formulation}`, eqs. `\eqref{eq:Loperator}`, `\eqref{eq:first-order}`,
    `\eqref{eq:strong}`): `spaceTimeDomain`, `HDivSpace`, `advDiffCompOp`, `trialZeroSubmodule`,
    `InTrialSpace`, `SolvesFirstOrderStrong`.
  * Section 4 (`\label{Sec:Stabilization}`, eqs. `\eqref{eq:stab}`, `\eqref{eq:system}`,
    `\eqref{eq:constraint-problem}`, `\eqref{eq:matrices}`): `leastSquaresJ`, `lagrangianG`,
    `SolvesSaddlePointSystem`, `SolvesExpandedConstraintSystem`, `massMatrix`, `phiMassMatrix`,
    `phiSigmaMassMatrix`, `derivMatrix`, `advDiffMatrix`, `kStiffMatrix`, `spaceTimeStiffMatrix`.

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16514

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Space-Time Geometry and Boundary/Initial Trace Spaces -/

/-- Two-dimensional spatial ambient space `ℝ²`. -/
abbrev SpacePoint : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional space-time ambient space `ℝ³` with coordinates `(x, y, t)`. -/
abbrev SpaceTimePoint : Type := EuclideanSpace ℝ (Fin 3)

private def spaceProjFun (p : SpaceTimePoint) : SpacePoint :=
  WithLp.toLp 2 ![p 0, p 1]

private lemma continuous_spaceProjFun : Continuous spaceProjFun := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous

/-- Space-time open cylinder `Ω_T = Ω × (0, T) ⊆ EuclideanSpace ℝ (Fin 3)` for an open spatial
domain `Ω ⊆ ℝ²` and horizon `T : ℝ`. -/
def spaceTimeDomain (Ω : Opens SpacePoint) (T : ℝ) : Opens SpaceTimePoint where
  carrier := {p | spaceProjFun p ∈ (Ω : Set SpacePoint) ∧ 0 < p 2 ∧ p 2 < T}
  is_open' := by
    have hEq : {p : SpaceTimePoint | spaceProjFun p ∈ (Ω : Set SpacePoint) ∧ 0 < p 2 ∧ p 2 < T} =
        spaceProjFun ⁻¹' (Ω : Set SpacePoint) ∩
          ((EuclideanSpace.proj (𝕜 := ℝ) 2) ⁻¹' Ioo 0 T) := by
      ext p; simp [Set.mem_Ioo]
    rw [hEq]
    exact (Ω.isOpen.preimage continuous_spaceProjFun).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous)

/-- Membership in `spaceTimeDomain Ω T` in terms of spatial projection and time interval `(0, T)`.
-/
@[simp, grind =]
theorem mem_spaceTimeDomain_iff {Ω : Opens SpacePoint} {T : ℝ} {p : SpaceTimePoint} :
    p ∈ spaceTimeDomain Ω T ↔
      WithLp.toLp 2 ![p 0, p 1] ∈ (Ω : Set SpacePoint) ∧ 0 < p 2 ∧ p 2 < T :=
  Iff.rfl

/-- Boundedness of `Ω` implies boundedness of `spaceTimeDomain Ω T`. -/
theorem isBounded_spaceTimeDomain {Ω : Opens SpacePoint}
    (hΩ : Bornology.IsBounded (Ω : Set SpacePoint)) (T : ℝ) :
    Bornology.IsBounded (spaceTimeDomain Ω T : Set SpaceTimePoint) := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : SpacePoint)
  rw [Metric.isBounded_iff_subset_closedBall (0 : SpaceTimePoint)]
  refine ⟨max R 0 + max T 0 + 1, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hp' := mem_spaceTimeDomain_iff.mp hp
  have hxy : ‖WithLp.toLp 2 ![p 0, p 1]‖ < R := by
    simpa [Metric.mem_ball, dist_zero_right] using hR hp'.1
  have ht0 : 0 < p 2 := hp'.2.1
  have htT : p 2 < T := hp'.2.2
  have hnorm_sq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hxy_sq : (p 0) ^ 2 + (p 1) ^ 2 < R ^ 2 := by
    have hxy0 : 0 ≤ ‖WithLp.toLp 2 ![p 0, p 1]‖ := norm_nonneg _
    have hsq : ‖WithLp.toLp 2 ![p 0, p 1]‖ ^ 2 < R ^ 2 :=
      pow_lt_pow_left₀ hxy hxy0 (by norm_num)
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
  have hsq_le : ‖p‖ ^ 2 ≤ (max R 0 + max T 0 + 1) ^ 2 := by
    have hR_le : R ≤ max R 0 := le_max_left R 0
    have hT_le : T ≤ max T 0 := le_max_left T 0
    have h0R : 0 ≤ max R 0 := le_max_right R 0
    have h0T : 0 ≤ max T 0 := le_max_right T 0
    have hp2_sq : (p 2) ^ 2 ≤ (max T 0) ^ 2 := by nlinarith
    have hR_sq : R ^ 2 ≤ (max R 0) ^ 2 := by nlinarith [norm_nonneg (WithLp.toLp 2 ![p 0, p 1])]
    nlinarith
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- Nonemptiness of `spaceTimeDomain Ω T` when `Ω` is nonempty and `0 < T`. -/
theorem nonempty_spaceTimeDomain {Ω : Opens SpacePoint}
    (hΩ : (Ω : Set SpacePoint).Nonempty) {T : ℝ} (hT : 0 < T) :
    (spaceTimeDomain Ω T : Set SpaceTimePoint).Nonempty := by
  obtain ⟨x, hx⟩ := hΩ
  refine ⟨WithLp.toLp 2 ![x 0, x 1, T / 2], ?_⟩
  change WithLp.toLp 2 ![_, _] ∈ (Ω : Set SpacePoint) ∧ _
  have hxeq : WithLp.toLp 2 ![x 0, x 1] = x := by
    ext i; fin_cases i <;> rfl
  refine ⟨?_, half_pos hT, half_lt_self hT⟩
  simpa [hxeq] using hx

private def spaceTimeToProdLinear : SpaceTimePoint ≃ₗ[ℝ] WithLp 2 (ℝ × SpacePoint) where
  toFun p := WithLp.toLp 2 (p 2, WithLp.toLp 2 ![p 0, p 1])
  invFun q := WithLp.toLp 2 ![q.ofLp.2 0, q.ofLp.2 1, q.ofLp.1]
  map_add' p q := by
    apply (WithLp.equiv 2 (ℝ × SpacePoint)).injective
    apply Prod.ext
    · simp
    · simp only [WithLp.equiv_apply, WithLp.ofLp_add]
      ext i; fin_cases i <;> simp
  map_smul' c p := by
    apply (WithLp.equiv 2 (ℝ × SpacePoint)).injective
    apply Prod.ext
    · simp
    · simp only [WithLp.equiv_apply, WithLp.ofLp_smul, RingHom.id_apply]
      ext i; fin_cases i <;> simp
  left_inv p := by
    ext i; fin_cases i <;> rfl
  right_inv q := by
    apply (WithLp.equiv 2 (ℝ × SpacePoint)).injective
    apply Prod.ext
    · simp
    · simp only [WithLp.equiv_apply]
      ext i; fin_cases i <;> simp

/-- Canonical linear isometric equivalence `(x, y, t) ↔ (t, (x, y))` identifying `SpaceTimePoint`
with `WithLp 2 (ℝ × SpacePoint)` for Lipschitz boundary traces. -/
def spaceTimeToProdEquiv : SpaceTimePoint ≃ₗᵢ[ℝ] WithLp 2 (ℝ × SpacePoint) where
  toLinearEquiv := spaceTimeToProdLinear
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 : (spaceTimeToProdLinear p).fst = p 2 := rfl
    have h2 : (spaceTimeToProdLinear p).snd 0 = p 0 := rfl
    have h3 : (spaceTimeToProdLinear p).snd 1 = p 1 := rfl
    change (spaceTimeToProdLinear p).fst ^ 2 +
      ((spaceTimeToProdLinear p).snd 0 ^ 2 + (spaceTimeToProdLinear p).snd 1 ^ 2) =
      p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
    rw [h1, h2, h3]
    ring

@[simp, grind =]
theorem spaceTimeToProdEquiv_fst (p : SpaceTimePoint) : (spaceTimeToProdEquiv p).fst = p 2 := by
  rfl

@[simp, grind =]
theorem spaceTimeToProdEquiv_snd (p : SpaceTimePoint) :
    (spaceTimeToProdEquiv p).snd = WithLp.toLp 2 ![p 0, p 1] := by rfl

@[simp, grind =]
theorem spaceTimeToProdEquiv_symm_apply (q : WithLp 2 (ℝ × SpacePoint)) :
    spaceTimeToProdEquiv.symm q = WithLp.toLp 2 ![q.snd 0, q.snd 1, q.fst] := by rfl

/-- Image of `spaceTimeDomain Ω T` in `WithLp 2 (ℝ × SpacePoint)` under `spaceTimeToProdEquiv`. -/
def spaceTimeProdDomain (Ω : Opens SpacePoint) (T : ℝ) : Opens (WithLp 2 (ℝ × SpacePoint)) where
  carrier := spaceTimeToProdEquiv.symm ⁻¹' (spaceTimeDomain Ω T : Set SpaceTimePoint)
  is_open' := (spaceTimeDomain Ω T).isOpen.preimage
    spaceTimeToProdEquiv.symm.continuous

@[simp, grind =]
theorem mem_spaceTimeProdDomain_iff {Ω : Opens SpacePoint} {T : ℝ}
    {q : WithLp 2 (ℝ × SpacePoint)} :
    q ∈ spaceTimeProdDomain Ω T ↔ 0 < q.fst ∧ q.fst < T ∧ q.snd ∈ (Ω : Set SpacePoint) := by
  change spaceTimeToProdEquiv.symm q ∈ spaceTimeDomain Ω T ↔ _
  rw [mem_spaceTimeDomain_iff, spaceTimeToProdEquiv_symm_apply]
  have hq : WithLp.toLp 2 ![q.snd.ofLp 0, q.snd.ofLp 1] = q.snd := by
    ext i; fin_cases i <;> rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hq]
  tauto

/-- Lateral space-time boundary `Γ_S = ∂Ω × (0, T)` in `WithLp 2 (ℝ × SpacePoint)`
coordinates. -/
def lateralBoundary (Ω : Opens SpacePoint) (T : ℝ) : Set (WithLp 2 (ℝ × SpacePoint)) :=
  {q | 0 < q.fst ∧ q.fst < T ∧ q.snd ∈ frontier (Ω : Set SpacePoint)}

/-- Initial time slice `Ω × {0}` in `WithLp 2 (ℝ × SpacePoint)` coordinates. -/
def initialSlice (Ω : Opens SpacePoint) : Set (WithLp 2 (ℝ × SpacePoint)) :=
  {q | q.fst = 0 ∧ q.snd ∈ (Ω : Set SpacePoint)}

@[simp, grind =]
theorem mem_lateralBoundary_iff {Ω : Opens SpacePoint} {T : ℝ}
    {q : WithLp 2 (ℝ × SpacePoint)} :
    q ∈ lateralBoundary Ω T ↔
      0 < q.fst ∧ q.fst < T ∧ q.snd ∈ frontier (Ω : Set SpacePoint) :=
  Iff.rfl

@[simp, grind =]
theorem mem_initialSlice_iff {Ω : Opens SpacePoint} {q : WithLp 2 (ℝ × SpacePoint)} :
    q ∈ initialSlice Ω ↔ q.fst = 0 ∧ q.snd ∈ (Ω : Set SpacePoint) :=
  Iff.rfl

/-- Surface measure `(μHE[2])` restricted to the frontier of `spaceTimeProdDomain Ω T`. -/
def spaceTimeFrontierMeasure (Ω : Opens SpacePoint) (T : ℝ) :
    Measure (WithLp 2 (ℝ × SpacePoint)) :=
  (μHE[Module.finrank ℝ SpacePoint] : Measure (WithLp 2 (ℝ × SpacePoint))).restrict
    (frontier (spaceTimeProdDomain Ω T : Set (WithLp 2 (ℝ × SpacePoint))))

/-- Boundary-value condition on `W1p volume (spaceTimeDomain Ω T) 2` using
`TauCeti.W1p.frontierTrace`: `v|_{Γ_S} = 0` and `v(·, 0) = u₀` almost everywhere with respect
to surface measure. -/
def InTrialSpace {Ω : Opens SpacePoint} {T : ℝ} {L : ℝ≥0}
    (hΩT : (spaceTimeProdDomain Ω T : Set (WithLp 2 (ℝ × SpacePoint))).IsLipschitzDomainWith L)
    (hbΩT : Bornology.IsBounded
      (spaceTimeProdDomain Ω T : Set (WithLp 2 (ℝ × SpacePoint))))
    (u₀ : SpacePoint → ℝ) (v : W1p volume (spaceTimeDomain Ω T) 2) : Prop :=
  let tr := W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
    (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl v)
  (∀ᵐ q ∂spaceTimeFrontierMeasure Ω T, q ∈ lateralBoundary Ω T → tr q = 0) ∧
  (∀ᵐ q ∂spaceTimeFrontierMeasure Ω T, q ∈ initialSlice Ω → tr q = u₀ q.snd)

/-- Homogeneous trial/variation subspace `V₀` of `W^{1,2}(Ω_T)` with zero trace on `Γ_S` and
`Ω × {0}`. -/
def trialZeroSubmodule {Ω : Opens SpacePoint} {T : ℝ} {L : ℝ≥0}
    (hΩT : (spaceTimeProdDomain Ω T : Set (WithLp 2 (ℝ × SpacePoint))).IsLipschitzDomainWith L)
    (hbΩT : Bornology.IsBounded
      (spaceTimeProdDomain Ω T : Set (WithLp 2 (ℝ × SpacePoint)))) :
    Submodule ℝ (W1p volume (spaceTimeDomain Ω T) 2) where
  carrier := {v | InTrialSpace hΩT hbΩT 0 v}
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · simp only [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (spaceTimeFrontierMeasure Ω T)] with q hq _
      exact hq
    · simp only [map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (spaceTimeFrontierMeasure Ω T)] with q hq _
      exact hq
  add_mem' {u v} hu hv := by
    have hadd :
        W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
          (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl
            (u + v)) =
        W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
          (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl u) +
        W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
          (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl v) := by
      simp only [map_add]
    have hae := Lp.coeFn_add
      (W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
        (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl u))
      (W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
        (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl v))
    refine ⟨?_, ?_⟩
    · filter_upwards [hae, hu.1, hv.1] with q hq hqu hqv hlat
      rw [hadd, hq, Pi.add_apply, hqu hlat, hqv hlat, add_zero]
    · filter_upwards [hae, hu.2, hv.2] with q hq hqu hqv hinit
      rw [hadd, hq, Pi.add_apply, hqu hinit, hqv hinit, Pi.zero_apply, add_zero]
  smul_mem' c u hu := by
    have hsm :
        W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
          (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl
            (c • u)) =
        c • W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
          (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl u) := by
      simp only [map_smul]
    have hae := Lp.coeFn_smul c
      (W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
        (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl u))
    refine ⟨?_, ?_⟩
    · filter_upwards [hae, hu.1] with q hq hqu hlat
      rw [hsm, hq, Pi.smul_apply, smul_eq_mul, hqu hlat, mul_zero]
    · filter_upwards [hae, hu.2] with q hq hqu hinit
      rw [hsm, hq, Pi.smul_apply, smul_eq_mul, hqu hinit, Pi.zero_apply, mul_zero]

/-- Difference of two elements in `InTrialSpace hΩT hbΩT u₀` lies in `trialZeroSubmodule`. -/
theorem sub_mem_trialZeroSubmodule {Ω : Opens SpacePoint} {T : ℝ} {L : ℝ≥0}
    {hΩT : (spaceTimeProdDomain Ω T : Set (WithLp 2 (ℝ × SpacePoint))).IsLipschitzDomainWith L}
    {hbΩT : Bornology.IsBounded
      (spaceTimeProdDomain Ω T : Set (WithLp 2 (ℝ × SpacePoint)))}
    {u₀ : SpacePoint → ℝ} {u v : W1p volume (spaceTimeDomain Ω T) 2}
    (hu : InTrialSpace hΩT hbΩT u₀ u) (hv : InTrialSpace hΩT hbΩT u₀ v) :
    u - v ∈ trialZeroSubmodule hΩT hbΩT := by
  change InTrialSpace hΩT hbΩT 0 (u - v)
  have hsub :
      W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
        (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl
          (u - v)) =
      W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
        (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl u) -
      W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
        (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl v) := by
    simp only [map_sub]
  have hae := Lp.coeFn_sub
    (W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
      (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl u))
    (W1p.frontierTrace (ENNReal.ofNat_ne_top (n := 2)) hΩT hbΩT
      (W1p.compAffineIsometryEquivL spaceTimeToProdEquiv.toAffineIsometryEquiv.symm rfl v))
  refine ⟨?_, ?_⟩
  · filter_upwards [hae, hu.1, hv.1] with q hq hqu hqv hlat
    rw [hsub, hq, Pi.sub_apply, hqu hlat, hqv hlat, sub_zero]
  · filter_upwards [hae, hu.2, hv.2] with q hq hqu hqv hinit
    rw [hsub, hq, Pi.sub_apply, hqu hinit, hqv hinit, sub_self, Pi.zero_apply]

/-! ### 2. Space-Time `H(div, Ω_T)` Hilbert Space -/

/-- Ambient `L²` jet space `L²(Ω_T; ℝ³) × L²(Ω_T)` for `H(div, Ω_T)`. -/
abbrev HDivJetLp (ΩT : Opens SpaceTimePoint) : Type :=
  WithLp 2 (Lp SpaceTimePoint 2 (volume.restrict (ΩT : Set SpaceTimePoint)) ×
    Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))

/-- Distributional space-time weak divergence predicate: `d = div_{x,t} σ` iff for every smooth
compactly supported test function `φ ∈ 𝓓(Ω_T, ℝ)`, `∫_{Ω_T} (⟪∇φ, σ⟫ + φ * d) = 0`. -/
def HasWeakDiv (ΩT : Opens SpaceTimePoint)
    (σ : Lp SpaceTimePoint 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (d : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) : Prop :=
  ∀ φ : 𝓓(ΩT, ℝ),
    ∫ x in (ΩT : Set SpaceTimePoint),
      ⟪∇ (φ : SpaceTimePoint → ℝ) x, σ x⟫_ℝ + (φ : SpaceTimePoint → ℝ) x * d x = 0

theorem hasWeakDiv_def (ΩT : Opens SpaceTimePoint)
    (σ : Lp SpaceTimePoint 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (d : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    HasWeakDiv ΩT σ d =
      (∀ φ : 𝓓(ΩT, ℝ),
        ∫ x in (ΩT : Set SpaceTimePoint),
          ⟪∇ (φ : SpaceTimePoint → ℝ) x, σ x⟫_ℝ + (φ : SpaceTimePoint → ℝ) x * d x = 0) := by
  rfl

private def hDivTestFunctional (ΩT : Opens SpaceTimePoint) (φ : 𝓓(ΩT, ℝ)) :
    HDivJetLp ΩT →L[ℝ] ℝ :=
  (innerSL ℝ (gradientTestFunctionLp (mu := volume) (Omega := ΩT) 2 φ)).comp
      (WithLp.fstL 2 ℝ _ _) +
    (innerSL ℝ (testFunctionLp (mu := volume) (Omega := ΩT) 2 φ)).comp
      (WithLp.sndL 2 ℝ _ _)

private lemma hDivTestFunctional_apply (ΩT : Opens SpaceTimePoint) (φ : 𝓓(ΩT, ℝ))
    (J : HDivJetLp ΩT) :
    hDivTestFunctional ΩT φ J =
      ∫ x in (ΩT : Set SpaceTimePoint),
        ⟪∇ (φ : SpaceTimePoint → ℝ) x, (WithLp.fst J) x⟫_ℝ +
          (φ : SpaceTimePoint → ℝ) x * (WithLp.snd J) x := by
  have hint1 :
      Integrable (fun x ↦ ⟪gradientTestFunctionLp (mu := volume) (Omega := ΩT) 2 φ x,
        (WithLp.fst J) x⟫_ℝ)
        (volume.restrict (ΩT : Set SpaceTimePoint)) :=
    L2.integrable_inner (gradientTestFunctionLp (mu := volume) (Omega := ΩT) 2 φ)
      (WithLp.fst J)
  have hint2 :
      Integrable (fun x ↦ ⟪testFunctionLp (mu := volume) (Omega := ΩT) 2 φ x,
        (WithLp.snd J) x⟫_ℝ)
        (volume.restrict (ΩT : Set SpaceTimePoint)) :=
    L2.integrable_inner (testFunctionLp (mu := volume) (Omega := ΩT) 2 φ) (WithLp.snd J)
  rw [hDivTestFunctional, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply,
    WithLp.sndL_apply, innerSL_apply_apply, innerSL_apply_apply, L2.inner_def, L2.inner_def,
    ← integral_add hint1 hint2]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ΩT) 2 φ,
    testFunctionLp_apply_ae (mu := volume) (Omega := ΩT) 2 φ] with x h1 h2
  simp only [RCLike.inner_apply, conj_trivial, h1, h2]
  rw [mul_comm ((WithLp.snd J) x)]

/-- Closed `H(div, Ω_T)` subspace of `HDivJetLp ΩT`. -/
def hDivSubmodule (ΩT : Opens SpaceTimePoint) : ClosedSubmodule ℝ (HDivJetLp ΩT) :=
  ⨅ φ : 𝓓(ΩT, ℝ),
    { toSubmodule := LinearMap.ker (hDivTestFunctional ΩT φ : HDivJetLp ΩT →ₗ[ℝ] ℝ)
      isClosed' := isClosed_eq (hDivTestFunctional ΩT φ).continuous continuous_const }

theorem mem_hDivSubmodule_iff {ΩT : Opens SpaceTimePoint} {J : HDivJetLp ΩT} :
    J ∈ hDivSubmodule ΩT ↔ HasWeakDiv ΩT (WithLp.fst J) (WithLp.snd J) := by
  change J ∈ ⨅ φ : 𝓓(ΩT, ℝ), _ ↔ _
  rw [ClosedSubmodule.mem_iInf]
  refine forall_congr' fun φ ↦ ?_
  change hDivTestFunctional ΩT φ J = 0 ↔ _
  rw [hDivTestFunctional_apply]

/-- The space-time divergence Hilbert space `H(div_{x,t}, Ω_T)`. -/
abbrev HDivSpace (ΩT : Opens SpaceTimePoint) : Type := (hDivSubmodule ΩT).toSubmodule

namespace HDivSpace

variable {ΩT : Opens SpaceTimePoint}

/-- Continuous linear projection onto the `L²(Ω_T; ℝ³)` vector field component. -/
def valL (ΩT : Opens SpaceTimePoint) :
    HDivSpace ΩT →L[ℝ] Lp SpaceTimePoint 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
  (WithLp.fstL 2 ℝ _ _).comp (hDivSubmodule ΩT).toSubmodule.subtypeL

/-- The `L²(Ω_T; ℝ³)` vector field component `σ̲ = (σ_x, σ_y, σ_*)` of `σ̲ ∈ H(div, Ω_T)`. -/
def val (σ : HDivSpace ΩT) :
    Lp SpaceTimePoint 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
  valL ΩT σ

@[simp, grind =]
theorem valL_apply (σ : HDivSpace ΩT) : valL ΩT σ = σ.val := by rfl

/-- Continuous linear projection onto the scalar weak divergence `div_{x,t} σ̲ ∈ L²(Ω_T)`. -/
def divL (ΩT : Opens SpaceTimePoint) :
    HDivSpace ΩT →L[ℝ] Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
  (WithLp.sndL 2 ℝ _ _).comp (hDivSubmodule ΩT).toSubmodule.subtypeL

/-- The weak space-time divergence `div_{x,t} σ̲ ∈ L²(Ω_T)`. -/
def div (σ : HDivSpace ΩT) : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
  divL ΩT σ

@[simp, grind =]
theorem divL_apply (σ : HDivSpace ΩT) : divL ΩT σ = σ.div := by rfl

/-- Coordinate projection of an `HDivSpace` field onto coordinate `j : Fin 3` in `L²(Ω_T)`. -/
def coordL (ΩT : Opens SpaceTimePoint) (j : Fin 3) :
    HDivSpace ΩT →L[ℝ] Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
  ((InnerProductSpace.toDual ℝ SpaceTimePoint (EuclideanSpace.single j (1 : ℝ))).compLpL 2
    (volume.restrict (ΩT : Set SpaceTimePoint))).comp (valL ΩT)

/-- Spatial `x`-component `σ_x ∈ L²(Ω_T)`. -/
def spatialX (σ : HDivSpace ΩT) : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
  coordL ΩT 0 σ

/-- Spatial `y`-component `σ_y ∈ L²(Ω_T)`. -/
def spatialY (σ : HDivSpace ΩT) : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
  coordL ΩT 1 σ

/-- Temporal component `σ_* ∈ L²(Ω_T)`. -/
def timeComp (σ : HDivSpace ΩT) : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
  coordL ΩT 2 σ

@[simp]
theorem spatialX_add (σ τ : HDivSpace ΩT) : (σ + τ).spatialX = σ.spatialX + τ.spatialX :=
  map_add (coordL ΩT 0) σ τ

@[simp]
theorem spatialY_add (σ τ : HDivSpace ΩT) : (σ + τ).spatialY = σ.spatialY + τ.spatialY :=
  map_add (coordL ΩT 1) σ τ

@[simp]
theorem timeComp_add (σ τ : HDivSpace ΩT) : (σ + τ).timeComp = σ.timeComp + τ.timeComp :=
  map_add (coordL ΩT 2) σ τ

@[simp]
theorem div_add (σ τ : HDivSpace ΩT) : (σ + τ).div = σ.div + τ.div :=
  map_add (divL ΩT) σ τ

@[simp]
theorem spatialX_smul (c : ℝ) (σ : HDivSpace ΩT) : (c • σ).spatialX = c • σ.spatialX :=
  map_smul (coordL ΩT 0) c σ

@[simp]
theorem spatialY_smul (c : ℝ) (σ : HDivSpace ΩT) : (c • σ).spatialY = c • σ.spatialY :=
  map_smul (coordL ΩT 1) c σ

@[simp]
theorem timeComp_smul (c : ℝ) (σ : HDivSpace ΩT) : (c • σ).timeComp = c • σ.timeComp :=
  map_smul (coordL ΩT 2) c σ

@[simp]
theorem div_smul (c : ℝ) (σ : HDivSpace ΩT) : (c • σ).div = c • σ.div :=
  map_smul (divL ΩT) c σ

@[simp]
theorem spatialX_zero : (0 : HDivSpace ΩT).spatialX = 0 := map_zero (coordL ΩT 0)

@[simp]
theorem spatialY_zero : (0 : HDivSpace ΩT).spatialY = 0 := map_zero (coordL ΩT 1)

@[simp]
theorem timeComp_zero : (0 : HDivSpace ΩT).timeComp = 0 := map_zero (coordL ΩT 2)

@[simp]
theorem div_zero : (0 : HDivSpace ΩT).div = 0 := map_zero (divL ΩT)

/-- Construct an element of `HDivSpace ΩT` from a vector field `σ ∈ L²(Ω_T; ℝ³)` and its weak
divergence `d ∈ L²(Ω_T)`. -/
def mk (σ : Lp SpaceTimePoint 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (d : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (hd : HasWeakDiv ΩT σ d) : HDivSpace ΩT :=
  ⟨WithLp.toLp 2 (σ, d), mem_hDivSubmodule_iff.mpr hd⟩

@[simp]
theorem val_mk (σ : Lp SpaceTimePoint 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (d : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) (hd : HasWeakDiv ΩT σ d) :
    (mk σ d hd).val = σ := by rfl

@[simp]
theorem div_mk (σ : Lp SpaceTimePoint 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (d : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) (hd : HasWeakDiv ΩT σ d) :
    (mk σ d hd).div = d := by rfl

/-- Almost everywhere, `coordL ΩT j σ` equals `(σ.val x).ofLp j`. -/
theorem coordL_apply_ae (σ : HDivSpace ΩT) (j : Fin 3) :
    ∀ᵐ x ∂volume.restrict (ΩT : Set SpaceTimePoint),
      coordL ΩT j σ x = (σ.val x).ofLp j := by
  filter_upwards [(InnerProductSpace.toDual ℝ SpaceTimePoint
    (EuclideanSpace.single j (1 : ℝ))).coeFn_compLpL
      (μ := volume.restrict (ΩT : Set SpaceTimePoint)) (p := 2) σ.val] with x hx
  rw [coordL, ContinuousLinearMap.comp_apply, valL_apply, hx, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul]

/-- Almost everywhere, `σ.spatialX`, `σ.spatialY`, and `σ.timeComp` recover the three coordinates
of `σ.val`. -/
theorem coords_apply_ae (σ : HDivSpace ΩT) :
    ∀ᵐ x ∂volume.restrict (ΩT : Set SpaceTimePoint),
      σ.spatialX x = (σ.val x).ofLp 0 ∧
      σ.spatialY x = (σ.val x).ofLp 1 ∧
      σ.timeComp x = (σ.val x).ofLp 2 := by
  filter_upwards [coordL_apply_ae σ 0, coordL_apply_ae σ 1, coordL_apply_ae σ 2] with x h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- Two elements of `HDivSpace ΩT` are equal iff their field and divergence components agree. -/
@[ext]
theorem ext {σ τ : HDivSpace ΩT} (hv : σ.val = τ.val) (hd : σ.div = τ.div) : σ = τ := by
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext hv hd

/-- Weak integration-by-parts property satisfied by every element of `HDivSpace ΩT`. -/
theorem hasWeakDiv (σ : HDivSpace ΩT) : HasWeakDiv ΩT σ.val σ.div :=
  mem_hDivSubmodule_iff.mp σ.2

/-- Norm squared on `HDivSpace ΩT` equals `‖σ.val‖² + ‖σ.div‖²`. -/
theorem norm_sq_eq (σ : HDivSpace ΩT) : ‖σ‖ ^ 2 = ‖σ.val‖ ^ 2 + ‖σ.div‖ ^ 2 := by
  change ‖(σ : HDivJetLp ΩT)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

private lemma memLp_assembleVec
    (σ : Fin 3 → Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    MemLp (fun x ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ σ j x)) 2
      (volume.restrict (ΩT : Set SpaceTimePoint)) := by
  let L₀ : ℝ →L[ℝ] SpaceTimePoint :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  let L₁ : ℝ →L[ℝ] SpaceTimePoint :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  let L₂ : ℝ →L[ℝ] SpaceTimePoint :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  let vLp : Lp SpaceTimePoint 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
    L₀.compLp (σ 0) + L₁.compLp (σ 1) + L₂.compLp (σ 2)
  refine (Lp.memLp vLp).ae_eq ?_
  filter_upwards [Lp.coeFn_add (L₀.compLp (σ 0) + L₁.compLp (σ 1)) (L₂.compLp (σ 2)),
    Lp.coeFn_add (L₀.compLp (σ 0)) (L₁.compLp (σ 1)),
    L₀.coeFn_compLp (σ 0), L₁.coeFn_compLp (σ 1), L₂.coeFn_compLp (σ 2)] with x h1 h2 h0 h1' h2'
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h0, h1', h2']
  ext j
  fin_cases j <;> simp [L₀, L₁, L₂]

/-- Embed any `(Fin 3 → W^{1,2}(Ω_T))` vector field into `HDivSpace ΩT` with weak divergence
`TauCeti.w1pVecDiv σ`. -/
def ofW1pVec (σ : Fin 3 → W1p volume ΩT 2) : HDivSpace ΩT :=
  let v := (memLp_assembleVec (fun j ↦ W1p.value (σ j))).toLp
    (fun x ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ W1p.value (σ j) x))
  mk v (w1pVecDiv σ) (by
    intro φ
    have hweak : ∀ j : Fin 3,
        ∫ x in (ΩT : Set SpaceTimePoint),
          lineDeriv ℝ (φ : SpaceTimePoint → ℝ) x (EuclideanSpace.single j (1 : ℝ)) *
            W1p.value (σ j) x +
          (φ : SpaceTimePoint → ℝ) x * w1pPartialL volume ΩT j (σ j) x = 0 := by
      intro j
      have hm := (mem_w1pSubmodule_iff (σ j).1).mp (σ j).2 φ (EuclideanSpace.single j (1 : ℝ))
      refine (integral_congr_ae ?_).trans hm
      filter_upwards [w1pPartialL_apply_ae_inner j (σ j)] with x hx
      simp only [Sobolev1JetLp.candidateWeakFDeriv_apply, W1p.value_coe, W1p.gradient_coe] at hx ⊢
      rw [hx]
    have hint1 : ∀ j : Fin 3,
        Integrable (fun x ↦
          lineDeriv ℝ (φ : SpaceTimePoint → ℝ) x (EuclideanSpace.single j (1 : ℝ)) *
            W1p.value (σ j) x) (volume.restrict (ΩT : Set SpaceTimePoint)) := fun j ↦ by
      have hφ := memLp_testFunction (mu := volume) (Omega := ΩT) 2
        (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) φ)
      have hφ' : MemLp (fun x ↦ lineDeriv ℝ (φ : SpaceTimePoint → ℝ) x
          (EuclideanSpace.single j (1 : ℝ))) 2 (volume.restrict (ΩT : Set SpaceTimePoint)) := by
        convert hφ using 1
        ext x
        exact (TestFunction.lineDerivCLM_apply_of_le (k := (⊤ : ℕ∞)) le_top).symm
      exact hφ'.integrable_mul (Lp.memLp (W1p.value (σ j)))
    have hint2 : ∀ j : Fin 3,
        Integrable (fun x ↦ (φ : SpaceTimePoint → ℝ) x * w1pPartialL volume ΩT j (σ j) x)
          (volume.restrict (ΩT : Set SpaceTimePoint)) := fun j ↦
      (memLp_testFunction (mu := volume) (Omega := ΩT) 2 φ).integrable_mul
        (Lp.memLp (w1pPartialL volume ΩT j (σ j)))
    have hsum : ∑ j : Fin 3, ∫ x in (ΩT : Set SpaceTimePoint),
        ((fun y ↦ lineDeriv ℝ (φ : SpaceTimePoint → ℝ) y (EuclideanSpace.single j (1 : ℝ)) *
            W1p.value (σ j) y) +
          (fun y ↦ (φ : SpaceTimePoint → ℝ) y * w1pPartialL volume ΩT j (σ j) y)) x = 0 := by
      simp [hweak]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ (hint1 j).add (hint2 j)] at hsum
    refine (integral_congr_ae ?_).trans hsum
    filter_upwards [(memLp_assembleVec (fun j ↦ W1p.value (σ j))).coeFn_toLp,
      w1pVecDiv_apply_ae σ,
      Filter.eventually_all.2 fun j ↦ w1pPartialL_apply_ae_inner j (σ j)]
      with x hv hdiv hj
    rw [hv, hdiv]
    have hgrad : ⟪∇ (φ : SpaceTimePoint → ℝ) x,
        WithLp.toLp 2 (fun j : Fin 3 ↦ W1p.value (σ j) x)⟫_ℝ =
        ∑ j : Fin 3,
          lineDeriv ℝ (φ : SpaceTimePoint → ℝ) x (EuclideanSpace.single j (1 : ℝ)) *
            W1p.value (σ j) x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd : DifferentiableAt ℝ (φ : SpaceTimePoint → ℝ) x :=
        φ.contDiff.differentiable (by simp) x
      rw [hd.lineDeriv_eq_fderiv, ← inner_gradient_left, EuclideanSpace.inner_single_right,
        conj_trivial]
      ring
    have hd_eq : (φ : SpaceTimePoint → ℝ) x * ∑ j : Fin 3, (W1p.gradient (σ j) x).ofLp j =
        ∑ j : Fin 3, (φ : SpaceTimePoint → ℝ) x * w1pPartialL volume ΩT j (σ j) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hj j, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    rw [hgrad, hd_eq, ← Finset.sum_add_distrib]
    rfl)

theorem val_ofW1pVec_ae (σ : Fin 3 → W1p volume ΩT 2) :
    ∀ᵐ x ∂volume.restrict (ΩT : Set SpaceTimePoint),
      (ofW1pVec σ).val x = WithLp.toLp 2 (fun j : Fin 3 ↦ W1p.value (σ j) x) :=
  (memLp_assembleVec (fun j ↦ W1p.value (σ j))).coeFn_toLp

theorem coordL_ofW1pVec (σ : Fin 3 → W1p volume ΩT 2) (j : Fin 3) :
    coordL ΩT j (ofW1pVec σ) = W1p.value (σ j) := by
  ext1
  filter_upwards [coordL_apply_ae (ofW1pVec σ) j, val_ofW1pVec_ae σ] with x h1 h2
  rw [h1, h2]

@[simp, grind =]
theorem spatialX_ofW1pVec (σ : Fin 3 → W1p volume ΩT 2) :
    (ofW1pVec σ).spatialX = W1p.value (σ 0) :=
  coordL_ofW1pVec σ 0

@[simp, grind =]
theorem spatialY_ofW1pVec (σ : Fin 3 → W1p volume ΩT 2) :
    (ofW1pVec σ).spatialY = W1p.value (σ 1) :=
  coordL_ofW1pVec σ 1

@[simp, grind =]
theorem timeComp_ofW1pVec (σ : Fin 3 → W1p volume ΩT 2) :
    (ofW1pVec σ).timeComp = W1p.value (σ 2) :=
  coordL_ofW1pVec σ 2

@[simp]
theorem div_ofW1pVec (σ : Fin 3 → W1p volume ΩT 2) :
    (ofW1pVec σ).div = w1pVecDiv σ := by rfl

@[simp]
theorem ofW1pVec_add (σ τ : Fin 3 → W1p volume ΩT 2) :
    ofW1pVec (σ + τ) = ofW1pVec σ + ofW1pVec τ := by
  apply ext
  · ext1
    have hval_add : (ofW1pVec σ + ofW1pVec τ).val = (ofW1pVec σ).val + (ofW1pVec τ).val :=
      map_add (valL ΩT) (ofW1pVec σ) (ofW1pVec τ)
    filter_upwards [val_ofW1pVec_ae (σ + τ), val_ofW1pVec_ae σ, val_ofW1pVec_ae τ,
      Lp.coeFn_add (ofW1pVec σ).val (ofW1pVec τ).val,
      Filter.eventually_all.2 fun j ↦ Lp.coeFn_add (W1p.value (σ j)) (W1p.value (τ j))]
      with x hst hs ht hsum hj
    rw [hst, hval_add, hsum, Pi.add_apply, hs, ht]
    ext j
    have hvj : W1p.value (σ j + τ j) = W1p.value (σ j) + W1p.value (τ j) := by
      simpa only [W1p.valueL_apply] using map_add W1p.valueL (σ j) (τ j)
    simp only [WithLp.ofLp_add, Pi.add_apply]
    rw [hvj]
    exact hj j
  · simp [div_add, w1pVecDiv_add]

@[simp]
theorem ofW1pVec_smul (c : ℝ) (σ : Fin 3 → W1p volume ΩT 2) :
    ofW1pVec (c • σ) = c • ofW1pVec σ := by
  apply ext
  · ext1
    have hval_smul : (c • ofW1pVec σ).val = c • (ofW1pVec σ).val :=
      map_smul (valL ΩT) c (ofW1pVec σ)
    filter_upwards [val_ofW1pVec_ae (c • σ), val_ofW1pVec_ae σ,
      Lp.coeFn_smul c (ofW1pVec σ).val,
      Filter.eventually_all.2 fun j ↦ Lp.coeFn_smul c (W1p.value (σ j))]
      with x hcs hs hsm hj
    rw [hcs, hval_smul, hsm, Pi.smul_apply, hs]
    ext j
    have hvj : W1p.value (c • σ j) = c • W1p.value (σ j) := by
      simpa only [W1p.valueL_apply] using map_smul W1p.valueL c (σ j)
    simp only [WithLp.ofLp_smul, Pi.smul_apply]
    rw [hvj]
    exact hj j
  · simp [div_smul, w1pVecDiv_smul]

@[simp]
theorem ofW1pVec_zero : ofW1pVec (0 : Fin 3 → W1p volume ΩT 2) = 0 := by
  simpa using ofW1pVec_smul 0 (0 : Fin 3 → W1p volume ΩT 2)

/-- Linear embedding `(Fin 3 → W^{1,2}(Ω_T)) →ₗ[ℝ] H(div, Ω_T)`. -/
def ofW1pVecLinear (ΩT : Opens SpaceTimePoint) :
    (Fin 3 → W1p volume ΩT 2) →ₗ[ℝ] HDivSpace ΩT where
  toFun := ofW1pVec
  map_add' := ofW1pVec_add
  map_smul' := ofW1pVec_smul

@[simp, grind =]
theorem ofW1pVecLinear_apply (σ : Fin 3 → W1p volume ΩT 2) :
    ofW1pVecLinear ΩT σ = ofW1pVec σ := by rfl

/-- Injectivity of `HDivSpace.ofW1pVec`. -/
theorem ofW1pVec_injective : Function.Injective (ofW1pVec (ΩT := ΩT)) := by
  intro σ τ h
  funext j
  apply W1p.ext_value
  simpa only [coordL_ofW1pVec] using congrArg (coordL ΩT j) h

/-- Subspace of `HDivSpace ΩT` whose components lie in `U ≤ W^{1,2}(Ω_T)`. -/
def hDivOfW1pVecSubmodule (U : Submodule ℝ (W1p volume ΩT 2)) :
    Submodule ℝ (HDivSpace ΩT) :=
  Submodule.map (ofW1pVecLinear ΩT) (Submodule.pi Set.univ fun _ : Fin 3 ↦ U)

theorem mem_hDivOfW1pVecSubmodule_iff {U : Submodule ℝ (W1p volume ΩT 2)} {τ : HDivSpace ΩT} :
    τ ∈ hDivOfW1pVecSubmodule U ↔
      ∃ σ : Fin 3 → W1p volume ΩT 2, (∀ j : Fin 3, σ j ∈ U) ∧ τ = ofW1pVec σ := by
  simp only [hDivOfW1pVecSubmodule, Submodule.mem_map, Submodule.mem_pi, Set.mem_univ,
    forall_true_left, ofW1pVecLinear_apply]
  exact ⟨fun ⟨σ, hσ, hτ⟩ ↦ ⟨σ, hσ, hτ.symm⟩, fun ⟨σ, hσ, hτ⟩ ↦ ⟨σ, hσ, hτ.symm⟩⟩

@[simp]
theorem ofW1pVec_mem_hDivOfW1pVecSubmodule_iff {U : Submodule ℝ (W1p volume ΩT 2)}
    {σ : Fin 3 → W1p volume ΩT 2} :
    ofW1pVec σ ∈ hDivOfW1pVecSubmodule U ↔ ∀ j : Fin 3, σ j ∈ U := by
  rw [mem_hDivOfW1pVecSubmodule_iff]
  refine ⟨?_, fun h ↦ ⟨σ, h, rfl⟩⟩
  rintro ⟨τ, hτ, heq⟩ j
  rw [ofW1pVec_injective heq]
  exact hτ j

end HDivSpace

/-! ### 3. Advection-Diffusion Operator `ℒ`, Functionals `J` and `G`, and Variational Formulations
-/

section OperatorsAndFunctionals

variable {ΩT : Opens SpaceTimePoint}

/-- Component advection-diffusion operator `ℒ_j φ = -ε ∂_j φ + β_c φ` mapping
`W^{1,2}(Ω_T) →L[ℝ] L²(Ω_T)`. -/
def advDiffCompOp (ε βc : ℝ) (j : Fin 3) :
    W1p volume ΩT 2 →L[ℝ] Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
  (-ε) • w1pPartialL volume ΩT j + βc • W1p.valueL

theorem advDiffCompOp_def (ε βc : ℝ) (j : Fin 3) :
    advDiffCompOp (ΩT := ΩT) ε βc j = (-ε) • w1pPartialL volume ΩT j + βc • W1p.valueL := by
  rfl

@[simp, grind =]
theorem advDiffCompOp_apply (ε βc : ℝ) (j : Fin 3) (φ : W1p volume ΩT 2) :
    advDiffCompOp ε βc j φ = (-ε) • w1pPartialL volume ΩT j φ + βc • W1p.value φ := by
  simp [advDiffCompOp]

/-- `x`-component `ℒ_x φ = -ε ∂_x φ + β_x φ` (eq. `\eqref{eq:Loperator}`). -/
def advDiffOpX (ε : ℝ) (β : SpacePoint) :
    W1p volume ΩT 2 →L[ℝ] Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
  advDiffCompOp ε (β 0) 0

/-- `y`-component `ℒ_y φ = -ε ∂_y φ + β_y φ` (eq. `\eqref{eq:Loperator}`). -/
def advDiffOpY (ε : ℝ) (β : SpacePoint) :
    W1p volume ΩT 2 →L[ℝ] Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
  advDiffCompOp ε (β 1) 1

@[simp, grind =]
theorem advDiffOpX_apply (ε : ℝ) (β : SpacePoint) (φ : W1p volume ΩT 2) :
    advDiffOpX ε β φ = (-ε) • w1pPartialL volume ΩT 0 φ + (β 0) • W1p.value φ := by
  simp [advDiffOpX]

@[simp, grind =]
theorem advDiffOpY_apply (ε : ℝ) (β : SpacePoint) (φ : W1p volume ΩT 2) :
    advDiffOpY ε β φ = (-ε) • w1pPartialL volume ΩT 1 φ + (β 1) • W1p.value φ := by
  simp [advDiffOpY]

/-- Classical `C¹` spatial advection-diffusion flux `ℒφ(p) = -ε ∇_x φ(p) + β φ(p)` on
`SpaceTimePoint`. -/
def classicalAdvDiffSpatial (ε : ℝ) (β : SpacePoint) (φ : SpaceTimePoint → ℝ)
    (p : SpaceTimePoint) : SpacePoint :=
  WithLp.toLp 2
    ![-ε * fderiv ℝ φ p (EuclideanSpace.single 0 1) + β 0 * φ p,
      -ε * fderiv ℝ φ p (EuclideanSpace.single 1 1) + β 1 * φ p]

@[simp, grind =]
theorem classicalAdvDiffSpatial_apply_zero (ε : ℝ) (β : SpacePoint) (φ : SpaceTimePoint → ℝ)
    (p : SpaceTimePoint) :
    classicalAdvDiffSpatial ε β φ p 0 =
      -ε * fderiv ℝ φ p (EuclideanSpace.single 0 1) + β 0 * φ p := by
  rfl

@[simp, grind =]
theorem classicalAdvDiffSpatial_apply_one (ε : ℝ) (β : SpacePoint) (φ : SpaceTimePoint → ℝ)
    (p : SpaceTimePoint) :
    classicalAdvDiffSpatial ε β φ p 1 =
      -ε * fderiv ℝ φ p (EuclideanSpace.single 1 1) + β 1 * φ p := by
  rfl

/-- Constrained least-squares functional `J(σ̲, φ)` from `\eqref{eq:stab}`:
`J(σ̲, φ) = ½ ‖σ_x - ℒ_x φ‖²_{L²} + ½ ‖σ_y - ℒ_y φ‖²_{L²} + ½ ‖σ_* - φ‖²_{L²}`. -/
def leastSquaresJ (ε : ℝ) (β : SpacePoint) (σ : HDivSpace ΩT)
    (φ : W1p volume ΩT 2) : ℝ :=
  (1 / 2 : ℝ) *
    (‖σ.spatialX - advDiffOpX ε β φ‖ ^ 2 +
      ‖σ.spatialY - advDiffOpY ε β φ‖ ^ 2 +
      ‖σ.timeComp - W1p.value φ‖ ^ 2)

theorem leastSquaresJ_def (ε : ℝ) (β : SpacePoint) (σ : HDivSpace ΩT) (φ : W1p volume ΩT 2) :
    leastSquaresJ ε β σ φ =
      (1 / 2 : ℝ) *
        (‖σ.spatialX - advDiffOpX ε β φ‖ ^ 2 +
          ‖σ.spatialY - advDiffOpY ε β φ‖ ^ 2 +
          ‖σ.timeComp - W1p.value φ‖ ^ 2) := by
  rfl

/-- Nonnegativity of `leastSquaresJ`. -/
theorem leastSquaresJ_nonneg (ε : ℝ) (β : SpacePoint) (σ : HDivSpace ΩT)
    (φ : W1p volume ΩT 2) : 0 ≤ leastSquaresJ ε β σ φ := by
  rw [leastSquaresJ_def]
  positivity

/-- Lagrangian `G(σ̲, φ, λ) = J(σ̲, φ) + (div_{x,t} σ̲ - f, λ)_{L²}` from Section 4. -/
def lagrangianG (ε : ℝ) (β : SpacePoint)
    (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (σ : HDivSpace ΩT) (φ : W1p volume ΩT 2)
    (lam : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) : ℝ :=
  leastSquaresJ ε β σ φ + ⟪σ.div - f, lam⟫_ℝ

theorem lagrangianG_def (ε : ℝ) (β : SpacePoint)
    (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (σ : HDivSpace ΩT) (φ : W1p volume ΩT 2)
    (lam : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    lagrangianG ε β f σ φ lam = leastSquaresJ ε β σ φ + ⟪σ.div - f, lam⟫_ℝ := by
  rfl

/-- Strong first-order variational formulation `\eqref{eq:strong}` for
`(φ, σ_x, σ_y) ∈ W^{1,2}(Ω_T) × W^{1,2}(Ω_T) × W^{1,2}(Ω_T)` against test subspaces
`Ψ, Τₓ, Τᵧ ⊆ L²(Ω_T)`. -/
def SolvesFirstOrderStrong (ε : ℝ) (β : SpacePoint)
    (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (Ψ Τx Τy : Submodule ℝ (Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))))
    (φ σx σy : W1p volume ΩT 2) : Prop :=
  (∀ ψ ∈ Ψ,
    ⟪w1pPartialL volume ΩT 2 φ, ψ⟫_ℝ +
      ⟪w1pPartialL volume ΩT 0 σx, ψ⟫_ℝ +
      ⟪w1pPartialL volume ΩT 1 σy, ψ⟫_ℝ = ⟪f, ψ⟫_ℝ) ∧
  (∀ τx ∈ Τx, ⟪W1p.value σx, τx⟫_ℝ - ⟪advDiffOpX ε β φ, τx⟫_ℝ = 0) ∧
  (∀ τy ∈ Τy, ⟪W1p.value σy, τy⟫_ℝ - ⟪advDiffOpY ε β φ, τy⟫_ℝ = 0)

/-- Condensed saddle-point variational formulation `\eqref{eq:system}` on `H(div, Ω_T) × V × L²`,
using linear test variation space `V₀` for `w` (equals `V` when `u₀ = 0`). -/
def SolvesSaddlePointSystem (ε : ℝ) (β : SpacePoint)
    (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (SigmaH : Submodule ℝ (HDivSpace ΩT))
    (V₀ : Submodule ℝ (W1p volume ΩT 2))
    (Qₕ : Submodule ℝ (Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))))
    (σ : HDivSpace ΩT) (φ : W1p volume ΩT 2)
    (lam : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) : Prop :=
  ∀ τ ∈ SigmaH, ∀ w ∈ V₀, ∀ μ ∈ Qₕ,
    ⟪σ.spatialX - advDiffOpX ε β φ, τ.spatialX - advDiffOpX ε β w⟫_ℝ +
      ⟪σ.spatialY - advDiffOpY ε β φ, τ.spatialY - advDiffOpY ε β w⟫_ℝ +
      ⟪σ.timeComp - W1p.value φ, τ.timeComp - W1p.value w⟫_ℝ +
      ⟪τ.div, lam⟫_ℝ +
      ⟪σ.div - f, μ⟫_ℝ = 0

/-- Expanded four-equation saddle-point system `\eqref{eq:constraint-problem}` for component
fields `σ 0 = σ_x`, `σ 1 = σ_y`, `σ 2 = σ_*` in `W^{1,2}(Ω_T)` tested against `Uₕ ⊆ W^{1,2}(Ω_T)`,
`V₀ ⊆ W^{1,2}(Ω_T)`, and `Qₕ ⊆ L²(Ω_T)`. -/
def SolvesExpandedConstraintSystem (ε : ℝ) (β : SpacePoint)
    (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (Uₕ V₀ : Submodule ℝ (W1p volume ΩT 2))
    (Qₕ : Submodule ℝ (Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))))
    (σ : Fin 3 → W1p volume ΩT 2) (φ : W1p volume ΩT 2)
    (lam : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) : Prop :=
  (∀ w ∈ V₀,
    ⟪W1p.value φ, W1p.value w⟫_ℝ +
      (⟪advDiffOpX ε β φ, advDiffOpX ε β w⟫_ℝ + ⟪advDiffOpY ε β φ, advDiffOpY ε β w⟫_ℝ) -
      ⟪W1p.value (σ 2), W1p.value w⟫_ℝ -
      (⟪W1p.value (σ 0), advDiffOpX ε β w⟫_ℝ + ⟪W1p.value (σ 1), advDiffOpY ε β w⟫_ℝ) = 0) ∧
  (∀ τstar ∈ Uₕ,
    -⟪W1p.value φ, W1p.value τstar⟫_ℝ + ⟪W1p.value (σ 2), W1p.value τstar⟫_ℝ +
      ⟪lam, w1pPartialL volume ΩT 2 τstar⟫_ℝ = 0) ∧
  (∀ τx ∈ Uₕ, ∀ τy ∈ Uₕ,
    -(⟪advDiffOpX ε β φ, W1p.value τx⟫_ℝ + ⟪advDiffOpY ε β φ, W1p.value τy⟫_ℝ) +
      (⟪W1p.value (σ 0), W1p.value τx⟫_ℝ + ⟪W1p.value (σ 1), W1p.value τy⟫_ℝ) +
      ⟪lam, w1pPartialL volume ΩT 0 τx + w1pPartialL volume ΩT 1 τy⟫_ℝ = 0) ∧
  (∀ μ ∈ Qₕ,
    ⟪w1pPartialL volume ΩT 2 (σ 2), μ⟫_ℝ +
      ⟪w1pPartialL volume ΩT 0 (σ 0) + w1pPartialL volume ΩT 1 (σ 1), μ⟫_ℝ = ⟪f, μ⟫_ℝ)

end OperatorsAndFunctionals

/-! ### 4. Discrete Galerkin Block Matrices (`\eqref{eq:matrices}`) -/

section DiscreteMatrices

variable {ΩT : Opens SpaceTimePoint} {N n : ℕ}

/-- Full discrete mass matrix `M_{ij} = (e_j, e_i)_{L²}` on `U_h = span{e_0, ..., e_{N-1}}`,
constructed via `Matrix.gramMass`. -/
def massMatrix (e : Fin N → W1p volume ΩT 2) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.gramMass W1p.valueL.toLinearMap e

theorem massMatrix_def (e : Fin N → W1p volume ΩT 2) :
    massMatrix e = Matrix.gramMass W1p.valueL.toLinearMap e := by rfl

@[simp, grind =]
theorem massMatrix_apply (e : Fin N → W1p volume ΩT 2) (i j : Fin N) :
    massMatrix e i j = ⟪W1p.value (e j), W1p.value (e i)⟫_ℝ := by
  simp [massMatrix, Matrix.gramMass_apply]

/-- Symmetry of `massMatrix e`. -/
theorem isSymm_massMatrix (e : Fin N → W1p volume ΩT 2) : (massMatrix e).IsSymm := by
  rw [massMatrix_def]
  exact Matrix.isSymm_gramMass _ e

/-- Positive semidefiniteness of `massMatrix e`. -/
theorem posSemidef_massMatrix (e : Fin N → W1p volume ΩT 2) : (massMatrix e).PosSemidef := by
  rw [massMatrix_def]
  exact Matrix.posSemidef_gramMass _ e

/-- Interior mass matrix `M_φ` on `V_h = span{e_0, ..., e_{n-1}} ⊆ U_h`. -/
def phiMassMatrix (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.gramMass W1p.valueL.toLinearMap (e ∘ Fin.castLE hn)

theorem phiMassMatrix_def (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2) :
    phiMassMatrix hn e = Matrix.gramMass W1p.valueL.toLinearMap (e ∘ Fin.castLE hn) := by rfl

@[simp, grind =]
theorem phiMassMatrix_apply (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2) (i j : Fin n) :
    phiMassMatrix hn e i j =
      ⟪W1p.value (e (Fin.castLE hn j)), W1p.value (e (Fin.castLE hn i))⟫_ℝ := by
  simp [phiMassMatrix, Matrix.gramMass_apply]

/-- Symmetry of `phiMassMatrix hn e`. -/
theorem isSymm_phiMassMatrix (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2) :
    (phiMassMatrix hn e).IsSymm := by
  rw [phiMassMatrix_def]
  exact Matrix.isSymm_gramMass _ _

/-- Positive semidefiniteness of `phiMassMatrix hn e`. -/
theorem posSemidef_phiMassMatrix (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2) :
    (phiMassMatrix hn e).PosSemidef := by
  rw [phiMassMatrix_def]
  exact Matrix.posSemidef_gramMass _ _

/-- Mixed interior-full mass matrix `M_{φσ} ∈ ℝ^{n × N}` with `(M_{φσ})_{ij} = (e_j, e_i)_{L²}`
for `i < n` and `j < N` (matching `\eqref{eq:matrices}` / Section 5 L916). -/
def phiSigmaMassMatrix (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ⟪W1p.value (e j), W1p.value (e (Fin.castLE hn i))⟫_ℝ

theorem phiSigmaMassMatrix_def (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2) :
    phiSigmaMassMatrix hn e =
      Matrix.of fun i j ↦ ⟪W1p.value (e j), W1p.value (e (Fin.castLE hn i))⟫_ℝ := by
  rfl

@[simp, grind =]
theorem phiSigmaMassMatrix_apply (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2)
    (i : Fin n) (j : Fin N) :
    phiSigmaMassMatrix hn e i j =
      ⟪W1p.value (e j), W1p.value (e (Fin.castLE hn i))⟫_ℝ := by
  rfl

/-- Discrete partial derivative matrix `(A_γ)_{ij} = (∂_γ e_j, e_i)_{L²}` matching Section 5
`[w_h]^T A_γ [u_h] = (∂_γ u_h, w_h)`. -/
def derivMatrix (γ : Fin 3) (e : Fin N → W1p volume ΩT 2) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ⟪w1pPartialL volume ΩT γ (e j), W1p.value (e i)⟫_ℝ

theorem derivMatrix_def (γ : Fin 3) (e : Fin N → W1p volume ΩT 2) :
    derivMatrix γ e =
      Matrix.of fun i j ↦ ⟪w1pPartialL volume ΩT γ (e j), W1p.value (e i)⟫_ℝ := by
  rfl

@[simp, grind =]
theorem derivMatrix_apply (γ : Fin 3) (e : Fin N → W1p volume ΩT 2) (i j : Fin N) :
    derivMatrix γ e i j = ⟪w1pPartialL volume ΩT γ (e j), W1p.value (e i)⟫_ℝ := by
  rfl

/-- Discrete advection-diffusion matrix `(L_γ)_{ij} = (ℒ_γ e_j, e_i)_{L²}` of size `N × n`
(trial `e_j ∈ V_h`, test `e_i ∈ U_h`). -/
def advDiffMatrix (ε βc : ℝ) (γ : Fin 3) (hn : n ≤ N)
    (e : Fin N → W1p volume ΩT 2) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ⟪advDiffCompOp ε βc γ (e (Fin.castLE hn j)), W1p.value (e i)⟫_ℝ

theorem advDiffMatrix_def (ε βc : ℝ) (γ : Fin 3) (hn : n ≤ N)
    (e : Fin N → W1p volume ΩT 2) :
    advDiffMatrix ε βc γ hn e =
      Matrix.of fun i j ↦ ⟪advDiffCompOp ε βc γ (e (Fin.castLE hn j)), W1p.value (e i)⟫_ℝ := by
  rfl

@[simp, grind =]
theorem advDiffMatrix_apply (ε βc : ℝ) (γ : Fin 3) (hn : n ≤ N)
    (e : Fin N → W1p volume ΩT 2) (i : Fin N) (j : Fin n) :
    advDiffMatrix ε βc γ hn e i j =
      ⟪advDiffCompOp ε βc γ (e (Fin.castLE hn j)), W1p.value (e i)⟫_ℝ := by
  rfl

/-- Advection-diffusion stiffness matrix `K_{ij} = (ℒ_x e_j, ℒ_x e_i) + (ℒ_y e_j, ℒ_y e_i)` on
`V_h`. -/
def kStiffMatrix (ε : ℝ) (β : SpacePoint) (hn : n ≤ N)
    (e : Fin N → W1p volume ΩT 2) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.gramMass (advDiffOpX ε β).toLinearMap (e ∘ Fin.castLE hn) +
    Matrix.gramMass (advDiffOpY ε β).toLinearMap (e ∘ Fin.castLE hn)

theorem kStiffMatrix_def (ε : ℝ) (β : SpacePoint) (hn : n ≤ N)
    (e : Fin N → W1p volume ΩT 2) :
    kStiffMatrix ε β hn e =
      Matrix.gramMass (advDiffOpX ε β).toLinearMap (e ∘ Fin.castLE hn) +
        Matrix.gramMass (advDiffOpY ε β).toLinearMap (e ∘ Fin.castLE hn) := by
  rfl

@[simp, grind =]
theorem kStiffMatrix_apply (ε : ℝ) (β : SpacePoint) (hn : n ≤ N)
    (e : Fin N → W1p volume ΩT 2) (i j : Fin n) :
    kStiffMatrix ε β hn e i j =
      ⟪advDiffOpX ε β (e (Fin.castLE hn j)), advDiffOpX ε β (e (Fin.castLE hn i))⟫_ℝ +
        ⟪advDiffOpY ε β (e (Fin.castLE hn j)), advDiffOpY ε β (e (Fin.castLE hn i))⟫_ℝ := by
  rfl

/-- Symmetry of `kStiffMatrix`. -/
theorem isSymm_kStiffMatrix (ε : ℝ) (β : SpacePoint) (hn : n ≤ N)
    (e : Fin N → W1p volume ΩT 2) : (kStiffMatrix ε β hn e).IsSymm :=
  (Matrix.isSymm_gramMass _ _).add (Matrix.isSymm_gramMass _ _)

/-- Positive semidefiniteness of `kStiffMatrix`. -/
theorem posSemidef_kStiffMatrix (ε : ℝ) (β : SpacePoint) (hn : n ≤ N)
    (e : Fin N → W1p volume ΩT 2) : (kStiffMatrix ε β hn e).PosSemidef :=
  (Matrix.posSemidef_gramMass _ _).add (Matrix.posSemidef_gramMass _ _)

/-- Space-time `H¹` stiffness matrix `S_{ij} = (∇_{x,t} e_j, ∇_{x,t} e_i)_{L²}` (Section 5 L878),
built via `Matrix.gramMass W1p.gradientL.toLinearMap e`. -/
def spaceTimeStiffMatrix (e : Fin N → W1p volume ΩT 2) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.gramMass W1p.gradientL.toLinearMap e

theorem spaceTimeStiffMatrix_def (e : Fin N → W1p volume ΩT 2) :
    spaceTimeStiffMatrix e = Matrix.gramMass W1p.gradientL.toLinearMap e := by rfl

@[simp, grind =]
theorem spaceTimeStiffMatrix_apply (e : Fin N → W1p volume ΩT 2) (i j : Fin N) :
    spaceTimeStiffMatrix e i j = ⟪W1p.gradient (e j), W1p.gradient (e i)⟫_ℝ := by
  simp [spaceTimeStiffMatrix, Matrix.gramMass_apply]

/-- Symmetry of `spaceTimeStiffMatrix`. -/
theorem isSymm_spaceTimeStiffMatrix (e : Fin N → W1p volume ΩT 2) :
    (spaceTimeStiffMatrix e).IsSymm := by
  rw [spaceTimeStiffMatrix_def]
  exact Matrix.isSymm_gramMass _ e

/-- Positive semidefiniteness of `spaceTimeStiffMatrix`. -/
theorem posSemidef_spaceTimeStiffMatrix (e : Fin N → W1p volume ΩT 2) :
    (spaceTimeStiffMatrix e).PosSemidef := by
  rw [spaceTimeStiffMatrix_def]
  exact Matrix.posSemidef_gramMass _ e

/-- Componentwise expansion `S_{ij} = ∑_{γ=0}^2 (∂_γ e_j, ∂_γ e_i)_{L²}`. -/
theorem spaceTimeStiffMatrix_eq_sum_gramMass (e : Fin N → W1p volume ΩT 2) :
    spaceTimeStiffMatrix e =
      ∑ γ : Fin 3, Matrix.gramMass (w1pPartialL volume ΩT γ).toLinearMap e := by
  ext i j
  simp only [spaceTimeStiffMatrix_apply, Matrix.sum_apply, Matrix.gramMass_apply,
    ContinuousLinearMap.coe_coe]
  rw [L2.inner_def]
  have hint : ∀ γ : Fin 3,
      Integrable (fun x ↦ ⟪w1pPartialL volume ΩT γ (e j) x,
        w1pPartialL volume ΩT γ (e i) x⟫_ℝ)
        (volume.restrict (ΩT : Set SpaceTimePoint)) := fun γ ↦
    L2.integrable_inner (w1pPartialL volume ΩT γ (e j)) (w1pPartialL volume ΩT γ (e i))
  have hsum : ∑ γ : Fin 3, ⟪w1pPartialL volume ΩT γ (e j), w1pPartialL volume ΩT γ (e i)⟫_ℝ =
      ∫ x in (ΩT : Set SpaceTimePoint), ∑ γ : Fin 3,
        ⟪w1pPartialL volume ΩT γ (e j) x, w1pPartialL volume ΩT γ (e i) x⟫_ℝ := by
    simp_rw [L2.inner_def]
    exact (integral_finsetSum Finset.univ fun γ _ ↦ hint γ).symm
  rw [hsum]
  refine integral_congr_ae ?_
  filter_upwards [Filter.eventually_all.2 fun γ ↦ w1pPartialL_apply_ae γ (e i),
    Filter.eventually_all.2 fun γ ↦ w1pPartialL_apply_ae γ (e j)] with x hi hj
  simp only [RCLike.inner_apply, conj_trivial]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [hi γ, hj γ, mul_comm]

end DiscreteMatrices

end Papers.arxiv_2306_16514
