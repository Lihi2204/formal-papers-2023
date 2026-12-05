module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_16585.BoseCondensation

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Quantum Maxwell Wall Boundary Conditions and Exact Polylogarithm Normal Flux

Formalization of the quantum Maxwell diffuse-reflection wall boundary operator, half-space normal
mass flux decomposition, Householder rotational reduction, and exact polylogarithm / classical
normal mass flux formulas from Section 5.4 of Li, Lu, and Wang
(`arXiv:2312.16585v1`), proved entirely under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

* Boundary operator & normal mass flux decomposition: `quantumMaxwellBoundary`,
  `quantumMaxwellBoundary_def`, `quantumMaxwellBoundary_apply`, `quantumMaxwellBoundary_of_le`,
  `quantumMaxwellBoundary_of_gt`, `quantumMaxwellBoundary_nonneg`,
  `isPauliBounded_quantumMaxwellBoundary`, `boundaryNormalMassFlux`,
  `boundaryNormalMassFlux_def`, `boundaryNormalMassFlux_apply`, `outgoingNormalMassFlux`,
  `outgoingNormalMassFlux_def`, `outgoingNormalMassFlux_apply`,
  `measurableSet_incomingHalfSpace`, `measurableSet_outgoingHalfSpace`,
  `outgoingNormalMassFlux_nonneg`, `incomingWallNormalFlux`, `incomingWallNormalFlux_def`,
  `incomingWallNormalFlux_apply`, `incomingWallNormalFlux_nonneg`,
  `boundaryNormalMassFlux_quantumMaxwellBoundary`,
  `boundaryNormalMassFlux_quantumMaxwellBoundary_eq_zero_iff`.
* Exact polylogarithm & classical closed forms (`2 ≤ D` and `D = 3`):
  `integrableOn_incomingWallNormalFlux`, `incomingWallNormalFlux_eq_polylog`,
  `incomingWallNormalFlux_three_eq_polylog`, `incomingWallNormalFlux_three_bose_critical`,
  `incomingWallNormalFlux_zero_theta`, `outgoingNormalMassFlux_quantumMaxwellian_eq`,
  `integrableOn_outgoingNormalMassFlux_globalMaxwellian`,
  `outgoingNormalMassFlux_globalMaxwellian`.

## Source correspondence

* `article_experiment.tex`, Section 5.4 (`\label{sec:cavity}`, lines 293–315):
  `\label{eq:Boundary}`, together with `\label{eq:Maxwellian}` and
  `\label{eq:theta_BE}` (`article_ansatz.tex`, Section 2.2).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2312_16585

/-! ### Section 1: Quantum Maxwell Wall Operator and Half-Space Normal Mass Flux -/

section BoundaryDefs

variable {D : ℕ}

/-- Quantum Maxwell diffuse-reflection boundary distribution at a wall with velocity `uWall`,
temperature `TWall`, quantum parameter `θ₀`, fugacity `zWall`, and outer unit normal `n₀`:
incoming velocities (`⟨v - uWall, n₀⟩ ≤ 0`) follow the wall quantum Maxwellian while outgoing
velocities (`⟨v - uWall, n₀⟩ > 0`) retain the interior distribution `f`. -/
noncomputable def quantumMaxwellBoundary (zWall : ℝ) (uWall : EuclideanSpace ℝ (Fin D))
    (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  if inner ℝ (v - uWall) n₀ ≤ 0 then quantumMaxwellian zWall uWall TWall θ₀ v else f v

/-- Unfolding identity for `quantumMaxwellBoundary`. -/
theorem quantumMaxwellBoundary_def (zWall : ℝ) (uWall : EuclideanSpace ℝ (Fin D))
    (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f =
      fun v ↦ if inner ℝ (v - uWall) n₀ ≤ 0 then
        quantumMaxwellian zWall uWall TWall θ₀ v else f v := by
  rfl

/-- Pointwise evaluation of `quantumMaxwellBoundary`. -/
@[simp, grind =]
theorem quantumMaxwellBoundary_apply (zWall : ℝ) (uWall : EuclideanSpace ℝ (Fin D))
    (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f v =
      if inner ℝ (v - uWall) n₀ ≤ 0 then quantumMaxwellian zWall uWall TWall θ₀ v else f v := by
  rfl

/-- Incoming-velocity branch (`⟨v - uWall, n₀⟩ ≤ 0`) of `quantumMaxwellBoundary`. -/
theorem quantumMaxwellBoundary_of_le (zWall : ℝ) (uWall : EuclideanSpace ℝ (Fin D))
    (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    {v : EuclideanSpace ℝ (Fin D)} (hv : inner ℝ (v - uWall) n₀ ≤ 0) :
    quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f v =
      quantumMaxwellian zWall uWall TWall θ₀ v := by
  rw [quantumMaxwellBoundary_apply, ite_eq_left_iff]
  exact fun h ↦ absurd hv h

/-- Outgoing-velocity branch (`0 < ⟨v - uWall, n₀⟩`) of `quantumMaxwellBoundary`. -/
theorem quantumMaxwellBoundary_of_gt (zWall : ℝ) (uWall : EuclideanSpace ℝ (Fin D))
    (TWall θ₀ : ℝ) (n₀ : EuclideanSpace ℝ (Fin D)) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    {v : EuclideanSpace ℝ (Fin D)} (hv : 0 < inner ℝ (v - uWall) n₀) :
    quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f v = f v := by
  rw [quantumMaxwellBoundary_apply, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le.mpr hv)

private lemma quantumMaxwellian_nonneg_of_ge_neg_one {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hy : -1 ≤ z * θ₀) (u v : EuclideanSpace ℝ (Fin D)) :
    0 ≤ quantumMaxwellian z u T θ₀ v := by
  rw [quantumMaxwellian_def, inv_nonneg]
  have hexp : 1 ≤ Real.exp (‖v - u‖ ^ 2 / (2 * T)) :=
    Real.one_le_exp (div_nonneg (sq_nonneg _) (by positivity))
  have h1 : 0 ≤ z⁻¹ + θ₀ := by
    have hmul : z * (z⁻¹ + θ₀) = 1 + z * θ₀ := by rw [mul_add, mul_inv_cancel₀ hz.ne']
    nlinarith
  nlinarith [inv_pos.mpr hz]

/-- Pointwise non-negativity of `quantumMaxwellBoundary` whenever `zWall > 0`, `TWall > 0`,
`-1 ≤ zWall * θ₀`, and `f` is non-negative on the outgoing velocity half-space. -/
theorem quantumMaxwellBoundary_nonneg {zWall TWall θ₀ : ℝ} (hz : 0 < zWall) (hT : 0 < TWall)
    (hy : -1 ≤ zWall * θ₀) (uWall n₀ : EuclideanSpace ℝ (Fin D))
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ∀ v, 0 < inner ℝ (v - uWall) n₀ → 0 ≤ f v)
    (v : EuclideanSpace ℝ (Fin D)) :
    0 ≤ quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f v := by
  rw [quantumMaxwellBoundary_apply]
  split_ifs with hv
  · exact quantumMaxwellian_nonneg_of_ge_neg_one hz hT hy uWall v
  · exact hf v (not_le.mp hv)

/-- In the Fermi–Dirac regime (`0 < θ₀`), `quantumMaxwellBoundary` preserves the Pauli exclusion
bound `0 ≤ f^w ≤ 1 / θ₀` whenever `zWall > 0`, `TWall > 0`, and `IsPauliBounded θ₀ f`. -/
theorem isPauliBounded_quantumMaxwellBoundary {zWall TWall θ₀ : ℝ} (hθ : 0 < θ₀)
    (hz : 0 < zWall) (hT : 0 < TWall) (uWall n₀ : EuclideanSpace ℝ (Fin D))
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsPauliBounded θ₀ f) :
    IsPauliBounded θ₀ (quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f) := by
  rw [isPauliBounded_iff] at hf ⊢
  have hM := isPauliBounded_iff.mp (isPauliBounded_quantumMaxwellian hθ hz hT uWall)
  intro v
  rw [quantumMaxwellBoundary_apply]
  split_ifs
  · exact hM v
  · exact hf v

/-- Total normal mass flux `∫_{ℝ^D} ⟨v - uWall, n₀⟩ g(v) dv` across a wall moving at `uWall`
with outer normal vector `n₀`. -/
noncomputable def boundaryNormalMassFlux (uWall n₀ : EuclideanSpace ℝ (Fin D))
    (g : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  ∫ v, inner ℝ (v - uWall) n₀ * g v

/-- Unfolding identity for `boundaryNormalMassFlux`. -/
theorem boundaryNormalMassFlux_def (uWall n₀ : EuclideanSpace ℝ (Fin D)) :
    boundaryNormalMassFlux uWall n₀ = fun g ↦ ∫ v, inner ℝ (v - uWall) n₀ * g v := by
  rfl

/-- Evaluation of `boundaryNormalMassFlux` on a velocity distribution `g`. -/
@[simp, grind =]
theorem boundaryNormalMassFlux_apply (uWall n₀ : EuclideanSpace ℝ (Fin D))
    (g : EuclideanSpace ℝ (Fin D) → ℝ) :
    boundaryNormalMassFlux uWall n₀ g = ∫ v, inner ℝ (v - uWall) n₀ * g v := by
  rfl

/-- Outgoing normal mass flux `∫_{⟨v - uWall, n₀⟩ > 0} ⟨v - uWall, n₀⟩ f(v) dv` carried from
the interior toward the boundary wall. -/
noncomputable def outgoingNormalMassFlux (uWall n₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  ∫ v in {v | 0 < inner ℝ (v - uWall) n₀}, inner ℝ (v - uWall) n₀ * f v

/-- Unfolding identity for `outgoingNormalMassFlux`. -/
theorem outgoingNormalMassFlux_def (uWall n₀ : EuclideanSpace ℝ (Fin D)) :
    outgoingNormalMassFlux uWall n₀ =
      fun f ↦ ∫ v in {v | 0 < inner ℝ (v - uWall) n₀}, inner ℝ (v - uWall) n₀ * f v := by
  rfl

/-- Evaluation of `outgoingNormalMassFlux` on an interior distribution `f`. -/
@[simp, grind =]
theorem outgoingNormalMassFlux_apply (uWall n₀ : EuclideanSpace ℝ (Fin D))
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    outgoingNormalMassFlux uWall n₀ f =
      ∫ v in {v | 0 < inner ℝ (v - uWall) n₀}, inner ℝ (v - uWall) n₀ * f v := by
  rfl

/-- Measurability of the incoming velocity half-space `{v | ⟨v - uWall, n₀⟩ ≤ 0}`. -/
theorem measurableSet_incomingHalfSpace (uWall n₀ : EuclideanSpace ℝ (Fin D)) :
    MeasurableSet {v : EuclideanSpace ℝ (Fin D) | inner ℝ (v - uWall) n₀ ≤ 0} :=
  isClosed_le ((continuous_id.sub continuous_const).inner continuous_const)
    continuous_const |>.measurableSet

/-- Measurability of the outgoing velocity half-space `{v | 0 < ⟨v - uWall, n₀⟩}`. -/
theorem measurableSet_outgoingHalfSpace (uWall n₀ : EuclideanSpace ℝ (Fin D)) :
    MeasurableSet {v : EuclideanSpace ℝ (Fin D) | 0 < inner ℝ (v - uWall) n₀} :=
  isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const) |>.measurableSet

/-- Non-negativity of `outgoingNormalMassFlux` for distributions non-negative on outgoing
velocities. -/
theorem outgoingNormalMassFlux_nonneg (uWall n₀ : EuclideanSpace ℝ (Fin D))
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ∀ v, 0 < inner ℝ (v - uWall) n₀ → 0 ≤ f v) :
    0 ≤ outgoingNormalMassFlux uWall n₀ f := by
  rw [outgoingNormalMassFlux_apply]
  exact setIntegral_nonneg (measurableSet_outgoingHalfSpace uWall n₀) fun v hv ↦
    mul_nonneg (le_of_lt hv) (hf v hv)

/-- Magnitude of the inward normal mass flux emitted by the wall quantum Maxwellian:
`∫_{⟨v - uWall, n₀⟩ ≤ 0} (-⟨v - uWall, n₀⟩) M_q^w(v) dv`. -/
noncomputable def incomingWallNormalFlux (uWall n₀ : EuclideanSpace ℝ (Fin D))
    (zWall TWall θ₀ : ℝ) : ℝ :=
  ∫ v in {v | inner ℝ (v - uWall) n₀ ≤ 0},
    (-inner ℝ (v - uWall) n₀) * quantumMaxwellian zWall uWall TWall θ₀ v

/-- Unfolding identity for `incomingWallNormalFlux`. -/
theorem incomingWallNormalFlux_def (uWall n₀ : EuclideanSpace ℝ (Fin D)) :
    incomingWallNormalFlux uWall n₀ = fun zWall TWall θ₀ ↦
      ∫ v in {v | inner ℝ (v - uWall) n₀ ≤ 0},
        (-inner ℝ (v - uWall) n₀) * quantumMaxwellian zWall uWall TWall θ₀ v := by
  rfl

/-- Evaluation of `incomingWallNormalFlux`. -/
@[simp, grind =]
theorem incomingWallNormalFlux_apply (uWall n₀ : EuclideanSpace ℝ (Fin D))
    (zWall TWall θ₀ : ℝ) :
    incomingWallNormalFlux uWall n₀ zWall TWall θ₀ =
      ∫ v in {v | inner ℝ (v - uWall) n₀ ≤ 0},
        (-inner ℝ (v - uWall) n₀) * quantumMaxwellian zWall uWall TWall θ₀ v := by
  rfl

/-- Non-negativity of `incomingWallNormalFlux` whenever `zWall > 0`, `TWall > 0`, and
`-1 ≤ zWall * θ₀`. -/
theorem incomingWallNormalFlux_nonneg (uWall n₀ : EuclideanSpace ℝ (Fin D))
    {zWall TWall θ₀ : ℝ} (hz : 0 < zWall) (hT : 0 < TWall) (hy : -1 ≤ zWall * θ₀) :
    0 ≤ incomingWallNormalFlux uWall n₀ zWall TWall θ₀ := by
  rw [incomingWallNormalFlux_apply]
  exact setIntegral_nonneg (measurableSet_incomingHalfSpace uWall n₀) fun v hv ↦
    mul_nonneg (neg_nonneg.mpr hv) (quantumMaxwellian_nonneg_of_ge_neg_one hz hT hy uWall v)

/-- Half-space decomposition of the boundary normal mass flux: under integrability of the
incoming wall flux and outgoing interior flux, the net normal mass flux equals outgoing minus
incoming normal flux. -/
theorem boundaryNormalMassFlux_quantumMaxwellBoundary (uWall n₀ : EuclideanSpace ℝ (Fin D))
    (zWall TWall θ₀ : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (hIn : IntegrableOn
      (fun v ↦ (-inner ℝ (v - uWall) n₀) * quantumMaxwellian zWall uWall TWall θ₀ v)
      {v | inner ℝ (v - uWall) n₀ ≤ 0})
    (hOut : IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * f v)
      {v | 0 < inner ℝ (v - uWall) n₀}) :
    boundaryNormalMassFlux uWall n₀ (quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f) =
      outgoingNormalMassFlux uWall n₀ f - incomingWallNormalFlux uWall n₀ zWall TWall θ₀ := by
  let s := {v : EuclideanSpace ℝ (Fin D) | inner ℝ (v - uWall) n₀ ≤ 0}
  have hs : MeasurableSet s := measurableSet_incomingHalfSpace uWall n₀
  have hsc : sᶜ = {v : EuclideanSpace ℝ (Fin D) | 0 < inner ℝ (v - uWall) n₀} := by
    ext v; simp [s]
  let F : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun v ↦ inner ℝ (v - uWall) n₀ * quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f v
  have hFs : IntegrableOn F s := by
    refine hIn.neg.congr_fun (fun v hv ↦ ?_) hs
    dsimp [F]; rw [quantumMaxwellBoundary_of_le _ _ _ _ _ _ hv]; ring
  have hFsc : IntegrableOn F sᶜ := by
    rw [hsc]
    refine hOut.congr_fun (fun v hv ↦ ?_) (measurableSet_outgoingHalfSpace uWall n₀)
    dsimp [F]; rw [quantumMaxwellBoundary_of_gt _ _ _ _ _ _ hv]
  have hF : Integrable F :=
    integrableOn_univ.mp (by simpa [union_compl_self] using hFs.union hFsc)
  rw [boundaryNormalMassFlux_apply, show (fun v ↦ inner ℝ (v - uWall) n₀ *
      quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f v) = F from rfl,
    ← integral_add_compl hs hF]
  have hIntS : (∫ v in s, F v) = -incomingWallNormalFlux uWall n₀ zWall TWall θ₀ := by
    rw [incomingWallNormalFlux_apply, ← integral_neg]
    refine setIntegral_congr_fun hs fun v hv ↦ ?_
    dsimp [F]; rw [quantumMaxwellBoundary_of_le _ _ _ _ _ _ hv]; ring
  have hIntSc : (∫ v in sᶜ, F v) = outgoingNormalMassFlux uWall n₀ f := by
    rw [hsc, outgoingNormalMassFlux_apply]
    refine setIntegral_congr_fun (measurableSet_outgoingHalfSpace uWall n₀) fun v hv ↦ ?_
    dsimp [F]; rw [quantumMaxwellBoundary_of_gt _ _ _ _ _ _ hv]
  rw [hIntS, hIntSc]; ring

/-- Zero normal mass flux across the boundary holds if and only if the incoming wall normal flux
matches the outgoing interior normal mass flux. -/
theorem boundaryNormalMassFlux_quantumMaxwellBoundary_eq_zero_iff
    (uWall n₀ : EuclideanSpace ℝ (Fin D)) (zWall TWall θ₀ : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (hIn : IntegrableOn
      (fun v ↦ (-inner ℝ (v - uWall) n₀) * quantumMaxwellian zWall uWall TWall θ₀ v)
      {v | inner ℝ (v - uWall) n₀ ≤ 0})
    (hOut : IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * f v)
      {v | 0 < inner ℝ (v - uWall) n₀}) :
    boundaryNormalMassFlux uWall n₀ (quantumMaxwellBoundary zWall uWall TWall θ₀ n₀ f) = 0 ↔
      incomingWallNormalFlux uWall n₀ zWall TWall θ₀ = outgoingNormalMassFlux uWall n₀ f := by
  rw [boundaryNormalMassFlux_quantumMaxwellBoundary uWall n₀ zWall TWall θ₀ f hIn hOut,
    sub_eq_zero, eq_comm]

end BoundaryDefs

/-! ### Section 2: Householder Reduction and Exact Polylogarithm Wall Normal Flux -/

section PolylogWallFlux

/-- Householder linear isometry equivalence mapping one unit vector `e₀` to another unit vector
`n₀` in any real inner product space. -/
private noncomputable def unitVectorIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e₀ n₀ : E) : E ≃ₗᵢ[ℝ] E := by
  classical
  by_cases h : e₀ = n₀
  · exact LinearIsometryEquiv.refl ℝ E
  · let u := e₀ - n₀
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr h
    have hu_sq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
    let c : ℝ := 2 / ‖u‖ ^ 2
    have hcu : c * ‖u‖ ^ 2 = 2 := div_mul_cancel₀ 2 hu_sq_ne
    let L : E →ₗ[ℝ] E :=
      { toFun := fun x ↦ x - (c * inner ℝ u x) • u
        map_add' := fun x y ↦ by rw [inner_add_right, mul_add, add_smul]; abel
        map_smul' := fun r x ↦ by
          simp only [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
          congr 2; ring }
    have hinv : ∀ x, L (L x) = x := fun x ↦ by
      dsimp [L]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoef : c * (inner ℝ u x - c * inner ℝ u x * ‖u‖ ^ 2) = -(c * inner ℝ u x) := by
        linear_combination -(c * inner ℝ u x) * hcu
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x, ‖L x‖ = ‖x‖ := fun x ↦ by
      have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
        dsimp [L]
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, real_inner_comm x u]
        have hcr : c * ‖u‖ ^ 2 = 2 := hcu
        calc ‖x‖ ^ 2 - 2 * (c * inner ℝ x u * inner ℝ x u) +
              (c * inner ℝ x u) ^ 2 * ‖u‖ ^ 2
            = ‖x‖ ^ 2 - 2 * c * (inner ℝ x u) ^ 2 +
                (c * (inner ℝ x u) ^ 2) * (c * ‖u‖ ^ 2) := by ring
          _ = ‖x‖ ^ 2 - 2 * c * (inner ℝ x u) ^ 2 + (c * (inner ℝ x u) ^ 2) * 2 := by rw [hcr]
          _ = ‖x‖ ^ 2 := by ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact LinearIsometryEquiv.mk (LinearEquiv.ofInvolutive L hinv) hnorm

private lemma unitVectorIsometryEquiv_apply_first {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e₀ n₀ : E} (he₀ : ‖e₀‖ = 1) (hn₀ : ‖n₀‖ = 1) :
    unitVectorIsometryEquiv e₀ n₀ e₀ = n₀ := by
  classical
  unfold unitVectorIsometryEquiv
  split_ifs with h
  · exact h
  · dsimp [LinearEquiv.ofInvolutive]
    let u := e₀ - n₀
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr h
    have hu_sq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
    have hu_sq : ‖u‖ ^ 2 = 2 * inner ℝ u e₀ := by
      dsimp [u]
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, he₀, hn₀,
        real_inner_comm n₀ e₀]
      ring
    have hc1 : 2 / ‖u‖ ^ 2 * inner ℝ u e₀ = 1 := by
      rw [div_mul_eq_mul_div, show 2 * inner ℝ u e₀ = ‖u‖ ^ 2 from hu_sq.symm,
        div_self hu_sq_ne]
    change e₀ - (2 / ‖u‖ ^ 2 * inner ℝ u e₀) • u = n₀
    rw [hc1, one_smul]; dsimp [u]; abel

/-- Measure-preserving coordinate peel splitting `EuclideanSpace ℝ (Fin (m + 1))` into its
zeroth coordinate and the orthogonal `EuclideanSpace ℝ (Fin m)` complement. -/
private noncomputable def coordZeroSplitEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
  ((MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)))

private lemma measurePreserving_coordZeroSplitEquiv (m : ℕ) :
    MeasurePreserving (coordZeroSplitEquiv m) volume volume :=
  ((PiLp.volume_preserving_ofLp (Fin (m + 1))).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)).trans
    ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m)))

private lemma coordZeroSplitEquiv_symm_zero (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    (coordZeroSplitEquiv m).symm p 0 = p.1 := by
  simp [coordZeroSplitEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rfl

private lemma norm_sq_coordZeroSplitEquiv_symm (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    ‖(coordZeroSplitEquiv m).symm p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  simp [coordZeroSplitEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rfl

private lemma lintegral_halfline_quadratic_shift {T : ℝ} (hT : 0 < T) (a : ℝ)
    {K : ℝ → ℝ≥0∞} :
    (∫⁻ x₀ in Iic (0 : ℝ), ENNReal.ofReal (-x₀) * K ((x₀ ^ 2 + 2 * T * a) / (2 * T))) =
      ∫⁻ t in Ioi a, ENNReal.ofReal T * K t := by
  have hIic : (∫⁻ x₀ in Iic (0 : ℝ),
        ENNReal.ofReal (-x₀) * K ((x₀ ^ 2 + 2 * T * a) / (2 * T))) =
      ∫⁻ x₀ in Iio (0 : ℝ),
        ENNReal.ofReal (-x₀) * K ((x₀ ^ 2 + 2 * T * a) / (2 * T)) :=
    setLIntegral_congr Iio_ae_eq_Iic.symm
  rw [hIic]
  have hneg : (∫⁻ x₀ in Iio (0 : ℝ),
        ENNReal.ofReal (-x₀) * K ((x₀ ^ 2 + 2 * T * a) / (2 * T))) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * K (r ^ 2 / (2 * T) + a) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hemb := MeasurableEquiv.neg ℝ |>.measurableEmbedding
    have hpre : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext r; simp
    calc (∫⁻ x₀ in Iio (0 : ℝ),
          ENNReal.ofReal (-x₀) * K ((x₀ ^ 2 + 2 * T * a) / (2 * T)))
        = ∫⁻ r in Neg.neg ⁻¹' Iio (0 : ℝ),
            ENNReal.ofReal (-(-r)) * K (((-r) ^ 2 + 2 * T * a) / (2 * T)) := by
          rw [← hmp.setLIntegral_comp_preimage_emb hemb]
      _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * K (r ^ 2 / (2 * T) + a) := by
          rw [hpre]
          refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
          rw [neg_neg, neg_sq]
          congr 2; field_simp [hT.ne']
  rw [hneg]
  let φ : ℝ → ℝ := fun r ↦ r ^ 2 / (2 * T) + a
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi a := by
    ext t; simp only [mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hpos : 0 < r ^ 2 / (2 * T) := div_pos (sq_pos_of_pos hr) (by positivity)
      linarith
    · intro ht
      have hsub : 0 < 2 * T * (t - a) := mul_pos (by positivity) (sub_pos.mpr ht)
      refine ⟨Real.sqrt (2 * T * (t - a)), Real.sqrt_pos.mpr hsub, ?_⟩
      rw [Real.sq_sqrt hsub.le, mul_div_cancel_left₀ _ (by positivity), sub_add_cancel]
  have hφ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (r / T) (Ioi 0) r := fun r _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * T)) (2 * r / (2 * T)) r := by
      simpa using (hasDerivAt_pow 2 r).div_const (2 * T)
    have hd2 : HasDerivAt φ (r / T) r := by
      simpa [φ, mul_div_mul_left r T two_ne_zero] using hd1.add_const a
    exact hd2.hasDerivWithinAt
  have hφ_mono : MonotoneOn φ (Ioi (0 : ℝ)) := fun r₁ (hr₁ : 0 < r₁) r₂ _ hle ↦ by
    dsimp [φ]
    exact add_le_add_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hr₁.le hle 2) (by positivity)) a
  rw [← hφ_img, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    hφ_deriv hφ_mono (fun t ↦ ENNReal.ofReal T * K t)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hr.le hT.le), div_mul_cancel₀ r hT.ne']

private lemma volume_ball_sqrt_two_mul_eq {m : ℕ} (hm : 1 ≤ m) {T t : ℝ} (hT : 0 < T)
    (ht : 0 < t) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (2 * T * t))) =
      ENNReal.ofReal ((2 * Real.pi) ^ ((m : ℝ) / 2) * T ^ ((m : ℝ) / 2) /
        Real.Gamma (((m + 2 : ℕ) : ℝ) / 2) * t ^ (((m + 2 : ℕ) : ℝ) / 2 - 1)) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  have hrad_nonneg : 0 ≤ Real.sqrt (2 * T * t) := Real.sqrt_nonneg _
  rw [← ENNReal.ofReal_pow hrad_nonneg, ← ENNReal.ofReal_mul (pow_nonneg hrad_nonneg m)]
  congr 1
  have h2Tt : 0 < 2 * T * t := by positivity
  have hpow1 : (Real.sqrt (2 * T * t)) ^ m =
      (2 : ℝ) ^ ((m : ℝ) / 2) * T ^ ((m : ℝ) / 2) * t ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m, ← Real.rpow_mul h2Tt.le,
      show (1 / 2 : ℝ) * (m : ℝ) = (m : ℝ) / 2 by ring,
      Real.mul_rpow (by positivity) ht.le, Real.mul_rpow zero_le_two hT.le]
  have hpow2 : (Real.sqrt Real.pi) ^ m = Real.pi ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  have h2pi : (2 : ℝ) ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2) =
      (2 * Real.pi) ^ ((m : ℝ) / 2) :=
    (Real.mul_rpow zero_le_two Real.pi_pos.le).symm
  have hexp_s : (m : ℝ) / 2 + 1 = ((m + 2 : ℕ) : ℝ) / 2 := by push_cast; ring
  have hexp_t : (m : ℝ) / 2 = ((m + 2 : ℕ) : ℝ) / 2 - 1 := by push_cast; ring
  rw [hpow1, hpow2, hexp_s, ← hexp_t]
  calc (2 : ℝ) ^ ((m : ℝ) / 2) * T ^ ((m : ℝ) / 2) * t ^ ((m : ℝ) / 2) *
        (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma (((m + 2 : ℕ) : ℝ) / 2))
      = ((2 : ℝ) ^ ((m : ℝ) / 2) * Real.pi ^ ((m : ℝ) / 2)) * T ^ ((m : ℝ) / 2) /
          Real.Gamma (((m + 2 : ℕ) : ℝ) / 2) * t ^ ((m : ℝ) / 2) := by ring
    _ = (2 * Real.pi) ^ ((m : ℝ) / 2) * T ^ ((m : ℝ) / 2) /
          Real.Gamma (((m + 2 : ℕ) : ℝ) / 2) * t ^ ((m : ℝ) / 2) := by rw [h2pi]

private lemma integrableOn_polylog_kernel_of_le_one {s y : ℝ} (hs : 1 < s) (hy : y ≤ 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) / (Real.exp t - y)) (Ioi 0) := by
  refine (Real.integrableOn_boseEinsteinKernel_one hs).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have h1 : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have h2 : Real.exp t - 1 ≤ Real.exp t - y := by linarith
  have hnn : 0 ≤ t ^ (s - 1) / (Real.exp t - y) :=
    div_nonneg (Real.rpow_nonneg ht.le _) (by linarith)
  rw [Real.norm_of_nonneg hnn]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg ht.le _) h1 h2

/-- Master Tonelli evaluation of the incoming wall normal flux `lintegral` on `ℝ^{m+1}` (`1 ≤ m`)
along coordinate `0`: simultaneous finiteness and exact reduction to the 1D Bose/Fermi kernel. -/
private lemma lintegral_coordZero_incoming_eq {m : ℕ} (hm : 1 ≤ m) {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hy : -1 ≤ z * θ₀) :
    (∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)) in {x | x 0 ≤ 0},
        ENNReal.ofReal ((-x 0) * quantumMaxwellian z 0 T θ₀ x)) =
      ENNReal.ofReal ((2 * Real.pi) ^ ((m : ℝ) / 2) * T ^ (((m + 2 : ℕ) : ℝ) / 2) *
        (z / Real.Gamma (((m + 2 : ℕ) : ℝ) / 2)) *
        ∫ t in Ioi (0 : ℝ), t ^ (((m + 2 : ℕ) : ℝ) / 2 - 1) / (Real.exp t - (-z * θ₀))) := by
  let s : ℝ := ((m + 2 : ℕ) : ℝ) / 2
  have hs : 1 < s := by
    dsimp [s]; have : (3 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 2)
    linarith
  let K_real : ℝ → ℝ := fun t ↦ (z⁻¹ * Real.exp t + θ₀)⁻¹
  let K : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (K_real t)
  have hK_meas : Measurable K := by dsimp [K, K_real]; fun_prop
  have hK_pos : ∀ {t : ℝ}, 0 < t → K_real t = z / (Real.exp t - (-z * θ₀)) ∧ 0 ≤ K_real t := by
    intro t ht
    have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have hsub : 0 < Real.exp t - (-z * θ₀) := by linarith
    have hfac : z⁻¹ * Real.exp t + θ₀ = z⁻¹ * (Real.exp t - (-z * θ₀)) := by
      field_simp [hz.ne']; ring
    have heq : K_real t = z / (Real.exp t - (-z * θ₀)) := by
      dsimp [K_real]; rw [hfac, mul_inv, inv_inv, div_eq_mul_inv]
    exact ⟨heq, heq ▸ div_nonneg hz.le hsub.le⟩
  have hmp := (measurePreserving_coordZeroSplitEquiv m).symm
  have hemb := (coordZeroSplitEquiv m).symm.measurableEmbedding
  have hpre : (coordZeroSplitEquiv m).symm ⁻¹'
      {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 ≤ 0} =
      Iic (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin m))) := by
    ext p; simp [coordZeroSplitEquiv_symm_zero]
  have hprod_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal (-(coordZeroSplitEquiv m).symm p 0 *
        quantumMaxwellian z 0 T θ₀ ((coordZeroSplitEquiv m).symm p))) := by
    have hqm : Measurable (quantumMaxwellian z (0 : EuclideanSpace ℝ (Fin (m + 1))) T θ₀) := by
      rw [funext (quantumMaxwellian_def z 0 T θ₀)]; fun_prop
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.neg.measurable.comp
      (coordZeroSplitEquiv m).symm.measurable).mul
      (hqm.comp (coordZeroSplitEquiv m).symm.measurable)).ennreal_ofReal
  have hsplit : (∫⁻ x : EuclideanSpace ℝ (Fin (m + 1)) in {x | x 0 ≤ 0},
        ENNReal.ofReal ((-x 0) * quantumMaxwellian z 0 T θ₀ x)) =
      ∫⁻ y : EuclideanSpace ℝ (Fin m),
        ∫⁻ x₀ in Iic (0 : ℝ),
          ENNReal.ofReal (-x₀) * K ((x₀ ^ 2 + ‖y‖ ^ 2) / (2 * T)) := by
    rw [← hmp.setLIntegral_comp_preimage_emb hemb, hpre, Measure.volume_eq_prod,
      setLIntegral_prod _ hprod_meas.aemeasurable,
      lintegral_lintegral_swap hprod_meas.aemeasurable, setLIntegral_univ]
    refine lintegral_congr fun y ↦ setLIntegral_congr_fun measurableSet_Iic fun x₀ hx₀ ↦ ?_
    dsimp only [K, K_real]
    rw [coordZeroSplitEquiv_symm_zero, quantumMaxwellian_def, sub_zero,
      norm_sq_coordZeroSplitEquiv_symm, ENNReal.ofReal_mul (neg_nonneg.mpr hx₀)]
  rw [hsplit]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin m),
      (∫⁻ x₀ in Iic (0 : ℝ), ENNReal.ofReal (-x₀) * K ((x₀ ^ 2 + ‖y‖ ^ 2) / (2 * T))) =
        ∫⁻ t in Ioi (0 : ℝ),
          (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (2 * T * t))).indicator
            (fun _ ↦ ENNReal.ofReal T * K t) y := fun y ↦ by
    let a := ‖y‖ ^ 2 / (2 * T)
    have ha_eq : ‖y‖ ^ 2 = 2 * T * a := by dsimp [a]; field_simp [hT.ne']
    have ha_nonneg : 0 ≤ a := div_nonneg (sq_nonneg _) (by positivity)
    rw [ha_eq, lintegral_halfline_quadratic_shift hT a,
      ← lintegral_indicator measurableSet_Ioi]
    have hsub : Ioi a ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ha_nonneg
    rw [← setLIntegral_eq_of_support_subset
      (subset_trans support_indicator_subset hsub)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hmem :
        a < t ↔ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (2 * T * t)) := by
      rw [Metric.mem_ball, dist_zero_right]
      constructor
      · intro hat
        have hlt : ‖y‖ ^ 2 < 2 * T * t := by
          dsimp [a] at hat; linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * T)).mp hat]
        exact Real.lt_sqrt_of_sq_lt hlt
      · intro hyb
        have hlt : ‖y‖ ^ 2 < 2 * T * t := (Real.lt_sqrt (norm_nonneg y)).mp hyb
        dsimp [a]; exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    by_cases hat : a < t
    · rw [Set.indicator_of_mem hat, Set.indicator_of_mem (hmem.mp hat)]
    · rw [Set.indicator_of_notMem hat, Set.indicator_of_notMem (mt hmem.mpr hat)]
  simp_rw [hinner]
  have hswap_meas : Measurable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) ↦
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (2 * T * t))).indicator
        (fun _ ↦ ENNReal.ofReal T * K t) y) := by
    have heq : (Function.uncurry fun (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) ↦
        (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (2 * T * t))).indicator
          (fun _ ↦ ENNReal.ofReal T * K t) y) =
        {p : EuclideanSpace ℝ (Fin m) × ℝ | ‖p.1‖ < Real.sqrt (2 * T * p.2)}.indicator
          (fun p ↦ ENNReal.ofReal T * K p.2) := by
      ext ⟨y, t⟩
      by_cases hb : ‖y‖ < Real.sqrt (2 * T * t)
      · have hbm : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (2 * T * t)) := by
          rwa [Metric.mem_ball, dist_zero_right]
        have hmem :
            (y, t) ∈ {p : EuclideanSpace ℝ (Fin m) × ℝ | ‖p.1‖ < Real.sqrt (2 * T * p.2)} := hb
        rw [Function.uncurry_apply_pair, Set.indicator_of_mem hbm, Set.indicator_of_mem hmem]
      · have hbm : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (2 * T * t)) := by
          rwa [Metric.mem_ball, dist_zero_right]
        have hnmem :
            (y, t) ∉ {p : EuclideanSpace ℝ (Fin m) × ℝ | ‖p.1‖ < Real.sqrt (2 * T * p.2)} := hb
        rw [Function.uncurry_apply_pair, Set.indicator_of_notMem hbm,
          Set.indicator_of_notMem hnmem]
    rw [heq]
    exact (measurable_const.mul (hK_meas.comp measurable_snd)).indicator
      (isOpen_lt continuous_fst.norm
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_snd))).measurableSet
  rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
  have hC_nonneg : 0 ≤ (2 * Real.pi) ^ ((m : ℝ) / 2) * T ^ s * (z / Real.Gamma s) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hT.le _))
      (div_nonneg hz.le (Real.Gamma_pos_of_pos (by linarith)).le)
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      (∫⁻ y : EuclideanSpace ℝ (Fin m),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt (2 * T * t))).indicator
          (fun _ ↦ ENNReal.ofReal T * K t) y) =
        ENNReal.ofReal ((2 * Real.pi) ^ ((m : ℝ) / 2) * T ^ s * (z / Real.Gamma s)) *
          ENNReal.ofReal (t ^ (s - 1) / (Real.exp t - (-z * θ₀))) := by
    intro t (ht : 0 < t)
    obtain ⟨hK_eq, hK_nn⟩ := hK_pos ht
    rw [lintegral_indicator_const measurableSet_ball, volume_ball_sqrt_two_mul_eq hm hT ht]
    dsimp [K]
    have hV_nn : 0 ≤ (2 * Real.pi) ^ ((m : ℝ) / 2) * T ^ ((m : ℝ) / 2) /
        Real.Gamma (((m + 2 : ℕ) : ℝ) / 2) * t ^ (((m + 2 : ℕ) : ℝ) / 2 - 1) :=
      mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg hT.le _)) (Real.Gamma_pos_of_pos (by positivity)).le)
        (Real.rpow_nonneg ht.le _)
    have hTK_nn : 0 ≤ T * K_real t := mul_nonneg hT.le hK_nn
    have hker_nn : 0 ≤ t ^ (s - 1) / (Real.exp t - (-z * θ₀)) :=
      div_nonneg (Real.rpow_nonneg ht.le _) (by linarith [Real.one_lt_exp_iff.mpr ht])
    rw [← ENNReal.ofReal_mul hT.le, ← ENNReal.ofReal_mul hTK_nn,
      ← ENNReal.ofReal_mul hC_nonneg, hK_eq]
    congr 1
    have hTs : T * T ^ ((m : ℝ) / 2) = T ^ s := by
      have hexp : s = 1 + (m : ℝ) / 2 := by dsimp [s]; push_cast; ring
      rw [hexp, Real.rpow_add hT, Real.rpow_one]
    dsimp [s] at hTs ⊢
    calc T * (z / (Real.exp t - -z * θ₀)) * ((2 * Real.pi) ^ ((m : ℝ) / 2) * T ^ ((m : ℝ) / 2) /
          Real.Gamma (((m + 2 : ℕ) : ℝ) / 2) * t ^ (((m + 2 : ℕ) : ℝ) / 2 - 1))
        = (2 * Real.pi) ^ ((m : ℝ) / 2) * (T * T ^ ((m : ℝ) / 2)) *
            (z / Real.Gamma (((m + 2 : ℕ) : ℝ) / 2)) *
            (t ^ (((m + 2 : ℕ) : ℝ) / 2 - 1) / (Real.exp t - -z * θ₀)) := by ring
      _ = (2 * Real.pi) ^ ((m : ℝ) / 2) * T ^ (((m + 2 : ℕ) : ℝ) / 2) *
            (z / Real.Gamma (((m + 2 : ℕ) : ℝ) / 2)) *
            (t ^ (((m + 2 : ℕ) : ℝ) / 2 - 1) / (Real.exp t - -z * θ₀)) := by rw [hTs]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpoint]
  have hker_meas : Measurable (fun x : ℝ ↦
      ENNReal.ofReal (x ^ (s - 1) / (Real.exp x - (-z * θ₀)))) :=
    ((measurable_id.pow_const _).div
      ((Real.continuous_exp.measurable).sub measurable_const)).ennreal_ofReal
  rw [lintegral_const_mul _ hker_meas]
  have hker_int : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) / (Real.exp t - (-z * θ₀))) (Ioi 0) :=
    integrableOn_polylog_kernel_of_le_one hs (by linarith)
  have hker_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ t ^ (s - 1) / (Real.exp t - (-z * θ₀)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact div_nonneg (Real.rpow_nonneg ht.le _) (by linarith [Real.one_lt_exp_iff.mpr ht])
  rw [← ofReal_integral_eq_lintegral_ofReal hker_int hker_nn, ← ENNReal.ofReal_mul hC_nonneg]

/-- Reduction of any half-space normal flux integral along a unit normal `n₀`
(`‖n₀‖ = 1`, `0 < D`) to the canonical coordinate-zero half-space `{x | x ⟨0, hD⟩ ≤ 0}`
at zero drift. -/
private lemma incomingWall_reduce_to_coordZero {D : ℕ} (hD : 0 < D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    (zWall TWall θ₀ : ℝ) :
    (IntegrableOn
        (fun v ↦ (-inner ℝ (v - uWall) n₀) * quantumMaxwellian zWall uWall TWall θ₀ v)
        {v | inner ℝ (v - uWall) n₀ ≤ 0} ↔
      IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin D) ↦
          (-x ⟨0, hD⟩) * quantumMaxwellian zWall 0 TWall θ₀ x)
        {x | x ⟨0, hD⟩ ≤ 0}) ∧
    incomingWallNormalFlux uWall n₀ zWall TWall θ₀ =
      ∫ x : EuclideanSpace ℝ (Fin D) in {x | x ⟨0, hD⟩ ≤ 0},
        (-x ⟨0, hD⟩) * quantumMaxwellian zWall 0 TWall θ₀ x := by
  let i₀ : Fin D := ⟨0, hD⟩
  let e₀ : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single i₀ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let R := unitVectorIsometryEquiv e₀ n₀
  have hRe₀ : R e₀ = n₀ := unitVectorIsometryEquiv_apply_first he₀ hn₀
  let T_map : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) := fun x ↦ R x + uWall
  have hmp : MeasurePreserving T_map volume volume :=
    (measurePreserving_add_right volume uWall).comp R.measurePreserving
  have hemb : MeasurableEmbedding T_map :=
    (Homeomorph.addRight uWall).measurableEmbedding.comp R.toHomeomorph.measurableEmbedding
  have hinner : ∀ x : EuclideanSpace ℝ (Fin D), inner ℝ (T_map x - uWall) n₀ = x i₀ := fun x ↦ by
    dsimp [T_map]
    rw [add_sub_cancel_right, ← hRe₀, R.inner_map_map]
    simp [e₀, EuclideanSpace.inner_single_right]
  have hmq : ∀ x : EuclideanSpace ℝ (Fin D),
      quantumMaxwellian zWall uWall TWall θ₀ (T_map x) =
        quantumMaxwellian zWall 0 TWall θ₀ x := fun x ↦ by
    dsimp [T_map]
    rw [quantumMaxwellian_def, quantumMaxwellian_def, add_sub_cancel_right, sub_zero, R.norm_map]
  let G : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun v ↦ (-inner ℝ (v - uWall) n₀) * quantumMaxwellian zWall uWall TWall θ₀ v
  let S : Set (EuclideanSpace ℝ (Fin D)) := {v | inner ℝ (v - uWall) n₀ ≤ 0}
  have hpre : T_map ⁻¹' S = {x : EuclideanSpace ℝ (Fin D) | x i₀ ≤ 0} := by
    ext x; simp [S, hinner]
  have hcomp : G ∘ T_map = fun x : EuclideanSpace ℝ (Fin D) ↦
      (-x i₀) * quantumMaxwellian zWall 0 TWall θ₀ x := by
    ext x; simp [G, hinner, hmq]
  refine ⟨?_, ?_⟩
  · rw [← hmp.integrableOn_comp_preimage hemb, hpre, hcomp]
  · rw [incomingWallNormalFlux_apply, ← hmp.setIntegral_preimage_emb hemb G S, hpre]
    have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin D) | x i₀ ≤ 0} :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous continuous_const).measurableSet
    exact setIntegral_congr_fun hm fun x _ ↦ by simpa using congrFun hcomp x

/-- Bochner integrability of the incoming wall normal mass flux on `{v | ⟨v - uWall, n₀⟩ ≤ 0}`
across all dimensions `2 ≤ D` and across all Fermi, classical, subcritical Bose, and critical
Bose fugacities (`0 < zWall`, `0 < TWall`, `-1 ≤ zWall * θ₀`). -/
theorem integrableOn_incomingWallNormalFlux {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {zWall TWall θ₀ : ℝ} (hz : 0 < zWall) (hT : 0 < TWall) (hy : -1 ≤ zWall * θ₀) :
    IntegrableOn
      (fun v ↦ (-inner ℝ (v - uWall) n₀) * quantumMaxwellian zWall uWall TWall θ₀ v)
      {v | inner ℝ (v - uWall) n₀ ≤ 0} := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [(incomingWall_reduce_to_coordZero (Nat.succ_pos m) uWall hn₀ zWall TWall θ₀).1]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      (-x 0) * quantumMaxwellian zWall 0 TWall θ₀ x) := by
    have hqm : Measurable
        (quantumMaxwellian zWall (0 : EuclideanSpace ℝ (Fin (m + 1))) TWall θ₀) := by
      rw [funext (quantumMaxwellian_def zWall 0 TWall θ₀)]; fun_prop
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.neg.measurable.mul hqm
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 ≤ 0} :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous
      continuous_const).measurableSet
  have hnn : 0 ≤ᵐ[volume.restrict {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 ≤ 0}]
      fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (-x 0) * quantumMaxwellian zWall 0 TWall θ₀ x := by
    filter_upwards [ae_restrict_mem hset] with x (hx : x 0 ≤ 0)
    exact mul_nonneg (neg_nonneg.mpr hx) (quantumMaxwellian_nonneg_of_ge_neg_one hz hT hy 0 x)
  refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
  rw [lintegral_coordZero_incoming_eq hm hz hT hy]
  exact ENNReal.ofReal_lt_top

private lemma incomingWallNormalFlux_eq_kernel_integral {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {zWall TWall θ₀ : ℝ} (hz : 0 < zWall) (hT : 0 < TWall) (hy : -1 ≤ zWall * θ₀) :
    incomingWallNormalFlux uWall n₀ zWall TWall θ₀ =
      (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * TWall ^ (((D + 1 : ℕ) : ℝ) / 2) *
        (zWall / Real.Gamma (((D + 1 : ℕ) : ℝ) / 2)) *
        ∫ t in Ioi (0 : ℝ),
          t ^ (((D + 1 : ℕ) : ℝ) / 2 - 1) / (Real.exp t - (-zWall * θ₀)) := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [(incomingWall_reduce_to_coordZero (Nat.succ_pos m) uWall hn₀ zWall TWall θ₀).2]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      (-x 0) * quantumMaxwellian zWall 0 TWall θ₀ x) := by
    have hqm : Measurable
        (quantumMaxwellian zWall (0 : EuclideanSpace ℝ (Fin (m + 1))) TWall θ₀) := by
      rw [funext (quantumMaxwellian_def zWall 0 TWall θ₀)]; fun_prop
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.neg.measurable.mul hqm
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 ≤ 0} :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous
      continuous_const).measurableSet
  have hnn : 0 ≤ᵐ[volume.restrict {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 ≤ 0}]
      fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (-x 0) * quantumMaxwellian zWall 0 TWall θ₀ x := by
    filter_upwards [ae_restrict_mem hset] with x (hx : x 0 ≤ 0)
    exact mul_nonneg (neg_nonneg.mpr hx) (quantumMaxwellian_nonneg_of_ge_neg_one hz hT hy 0 x)
  change (∫ x : EuclideanSpace ℝ (Fin (m + 1)) in {x | x 0 ≤ 0},
      (-x 0) * quantumMaxwellian zWall 0 TWall θ₀ x) = _
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable,
    lintegral_coordZero_incoming_eq hm hz hT hy,
    show (m + 1 - 1 : ℕ) = m by omega, show (m + 1 + 1 : ℕ) = m + 2 by omega,
    ENNReal.toReal_ofReal]
  have hs_pos : 0 < ((m + 2 : ℕ) : ℝ) / 2 := by positivity
  refine mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg hT.le _)) (div_nonneg hz.le (Real.Gamma_pos_of_pos hs_pos).le)) ?_
  refine setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  exact div_nonneg (Real.rpow_nonneg ht.le _) (by linarith [Real.one_lt_exp_iff.mpr ht])

/-- Exact polylogarithm closed form for the incoming quantum Maxwellian wall normal flux across
all dimensions `2 ≤ D` and all physical quantum parameters (`θ₀ ≠ 0`, `0 < zWall`, `0 < TWall`,
`-1 ≤ zWall * θ₀`, `‖n₀‖ = 1`). -/
theorem incomingWallNormalFlux_eq_polylog {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {zWall TWall θ₀ : ℝ} (hz : 0 < zWall) (hT : 0 < TWall) (hθ : θ₀ ≠ 0)
    (hy : -1 ≤ zWall * θ₀) :
    incomingWallNormalFlux uWall n₀ zWall TWall θ₀ =
      -(1 / θ₀) * (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) *
        TWall ^ (((D + 1 : ℕ) : ℝ) / 2) *
        Real.boseEinsteinIntegral (((D + 1 : ℕ) : ℝ) / 2) (-zWall * θ₀) := by
  rw [incomingWallNormalFlux_eq_kernel_integral hD uWall hn₀ hz hT hy,
    Real.boseEinsteinIntegral_eq_mul_integral]
  field_simp [hθ]

/-- Three-dimensional specialization (`D = 3`) of the incoming quantum Maxwellian wall normal
flux in terms of the dilogarithm `Real.boseEinsteinIntegral 2 (-zWall * θ₀)`. -/
theorem incomingWallNormalFlux_three_eq_polylog
    (uWall : EuclideanSpace ℝ (Fin 3)) {n₀ : EuclideanSpace ℝ (Fin 3)} (hn₀ : ‖n₀‖ = 1)
    {zWall TWall θ₀ : ℝ} (hz : 0 < zWall) (hT : 0 < TWall) (hθ : θ₀ ≠ 0)
    (hy : -1 ≤ zWall * θ₀) :
    incomingWallNormalFlux uWall n₀ zWall TWall θ₀ =
      -(2 * Real.pi * TWall ^ 2 / θ₀) * Real.boseEinsteinIntegral 2 (-zWall * θ₀) := by
  have h1 : ((3 - 1 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have h2 : ((3 + 1 : ℕ) : ℝ) / 2 = 2 := by norm_num
  rw [incomingWallNormalFlux_eq_polylog (by decide : 2 ≤ 3) uWall hn₀ hz hT hθ hy,
    h1, h2, Real.rpow_one, Real.rpow_two]
  ring

/-- At the three-dimensional critical Bose point `zWall = -θ₀⁻¹` (`θ₀ < 0`), the incoming wall
normal mass flux evaluates to `π^3 (T^w)^2 / (3 |θ₀|)` via `Li_2(1) = π^2 / 6`. -/
theorem incomingWallNormalFlux_three_bose_critical
    (uWall : EuclideanSpace ℝ (Fin 3)) {n₀ : EuclideanSpace ℝ (Fin 3)} (hn₀ : ‖n₀‖ = 1)
    {TWall θ₀ : ℝ} (hT : 0 < TWall) (hθ : θ₀ < 0) :
    incomingWallNormalFlux uWall n₀ (-θ₀⁻¹) TWall θ₀ =
      Real.pi ^ 3 * TWall ^ 2 / (3 * |θ₀|) := by
  have hz : 0 < -θ₀⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hθ)
  have hcrit : (-θ₀⁻¹) * θ₀ = -1 := by rw [neg_mul, inv_mul_cancel₀ hθ.ne]
  rw [incomingWallNormalFlux_three_eq_polylog uWall hn₀ hz hT hθ.ne hcrit.ge,
    show -(-θ₀⁻¹) * θ₀ = 1 by linear_combination -hcrit, Real.boseEinsteinIntegral_two_one,
    abs_of_neg hθ]
  field_simp [hθ.ne]; ring

/-- Classical (`θ₀ = 0`) incoming wall normal flux of `quantumMaxwellian zWall uWall TWall 0`. -/
theorem incomingWallNormalFlux_zero_theta {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {zWall TWall : ℝ} (hz : 0 < zWall) (hT : 0 < TWall) :
    incomingWallNormalFlux uWall n₀ zWall TWall 0 =
      (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * TWall ^ (((D + 1 : ℕ) : ℝ) / 2) * zWall := by
  rw [incomingWallNormalFlux_eq_kernel_integral hD uWall hn₀ hz hT (by simp)]
  let s : ℝ := ((D + 1 : ℕ) : ℝ) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hker : (∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t - (-zWall * 0))) = Real.Gamma s := by
    simp_rw [mul_zero, sub_zero]
    rw [Real.Gamma_eq_integral hs]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Real.exp_neg, div_eq_inv_mul]
  change (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * TWall ^ s * (zWall / Real.Gamma s) *
      (∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (Real.exp t - (-zWall * 0))) =
    (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * TWall ^ s * zWall
  rw [hker, mul_assoc ((2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * TWall ^ s),
    div_mul_cancel₀ zWall (Real.Gamma_pos_of_pos hs).ne']

/-- Pointwise equivalence between outgoing flux on `{0 < ⟨v - uWall, n₀⟩}` and incoming flux
with reversed normal `-n₀` on `{⟨v - uWall, -n₀⟩ ≤ 0}`, since the weight `⟨v - uWall, n₀⟩`
vanishes identically on the separating hyperplane `{⟨v - uWall, n₀⟩ = 0}`. -/
private lemma indicator_outgoing_eq_indicator_incoming_neg {D : ℕ}
    (uWall n₀ : EuclideanSpace ℝ (Fin D)) (g : EuclideanSpace ℝ (Fin D) → ℝ) :
    Set.indicator {v | 0 < inner ℝ (v - uWall) n₀} (fun v ↦ inner ℝ (v - uWall) n₀ * g v) =
      Set.indicator {v | inner ℝ (v - uWall) (-n₀) ≤ 0}
        (fun v ↦ (-inner ℝ (v - uWall) (-n₀)) * g v) := by
  ext v
  simp only [inner_neg_right, neg_neg]
  by_cases hpos : 0 < inner ℝ (v - uWall) n₀
  · have hle : -inner ℝ (v - uWall) n₀ ≤ 0 := neg_nonpos.mpr hpos.le
    rw [Set.indicator_of_mem hpos, Set.indicator_of_mem hle]
  · rw [Set.indicator_of_notMem hpos]
    by_cases hle : -inner ℝ (v - uWall) n₀ ≤ 0
    · have hz : inner ℝ (v - uWall) n₀ = 0 := by linarith
      rw [Set.indicator_of_mem hle, hz, zero_mul]
    · rw [Set.indicator_of_notMem hle]

/-- Equivalence between the outgoing half-space normal mass flux of `quantumMaxwellian` along
`n₀` and the incoming half-space normal mass flux along `-n₀`. -/
theorem outgoingNormalMassFlux_quantumMaxwellian_eq {D : ℕ}
    (uWall n₀ : EuclideanSpace ℝ (Fin D)) (zWall TWall θ₀ : ℝ) :
    (IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * quantumMaxwellian zWall uWall TWall θ₀ v)
        {v | 0 < inner ℝ (v - uWall) n₀} ↔
      IntegrableOn
        (fun v ↦ (-inner ℝ (v - uWall) (-n₀)) * quantumMaxwellian zWall uWall TWall θ₀ v)
        {v | inner ℝ (v - uWall) (-n₀) ≤ 0}) ∧
    outgoingNormalMassFlux uWall n₀ (quantumMaxwellian zWall uWall TWall θ₀) =
      incomingWallNormalFlux uWall (-n₀) zWall TWall θ₀ := by
  have hind := indicator_outgoing_eq_indicator_incoming_neg uWall n₀
    (quantumMaxwellian zWall uWall TWall θ₀)
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff (measurableSet_outgoingHalfSpace uWall n₀),
      ← integrable_indicator_iff (measurableSet_incomingHalfSpace uWall (-n₀)), hind]
  · rw [outgoingNormalMassFlux_apply, ← integral_indicator
      (measurableSet_outgoingHalfSpace uWall n₀), incomingWallNormalFlux_apply,
      ← integral_indicator (measurableSet_incomingHalfSpace uWall (-n₀)), hind]

/-- Outgoing half-space normal flux integrability for
`MeasureTheory.globalMaxwellian ρ uWall TWall` (`2 ≤ D`, `‖n₀‖ = 1`, `0 < ρ`, `0 < TWall`). -/
theorem integrableOn_outgoingNormalMassFlux_globalMaxwellian {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {ρ TWall : ℝ} (hρ : 0 < ρ) (hT : 0 < TWall) :
    IntegrableOn (fun v ↦ inner ℝ (v - uWall) n₀ * globalMaxwellian ρ uWall TWall v)
      {v | 0 < inner ℝ (v - uWall) n₀} := by
  let z₀ := ρ * (2 * Real.pi * TWall) ^ (-(D : ℝ) / 2)
  have hz₀ : 0 < z₀ := mul_pos hρ (Real.rpow_pos_of_pos (by positivity) _)
  have heq : globalMaxwellian ρ uWall TWall = quantumMaxwellian z₀ uWall TWall 0 := by
    ext v; exact (quantumMaxwellian_zero_eq_globalMaxwellian ρ uWall TWall v).symm
  rw [heq, (outgoingNormalMassFlux_quantumMaxwellian_eq uWall n₀ z₀ TWall 0).1]
  exact integrableOn_incomingWallNormalFlux hD uWall (by rw [norm_neg]; exact hn₀)
    hz₀ hT (by simp)

/-- Exact classical half-space normal mass flux `ρ √(T^w / (2 π))` of
`MeasureTheory.globalMaxwellian` across any moving wall (`2 ≤ D`, `‖n₀‖ = 1`, `0 < ρ`,
`0 < TWall`). -/
theorem outgoingNormalMassFlux_globalMaxwellian {D : ℕ} (hD : 2 ≤ D)
    (uWall : EuclideanSpace ℝ (Fin D)) {n₀ : EuclideanSpace ℝ (Fin D)} (hn₀ : ‖n₀‖ = 1)
    {ρ TWall : ℝ} (hρ : 0 < ρ) (hT : 0 < TWall) :
    outgoingNormalMassFlux uWall n₀ (globalMaxwellian ρ uWall TWall) =
      ρ * Real.sqrt (TWall / (2 * Real.pi)) := by
  let z₀ := ρ * (2 * Real.pi * TWall) ^ (-(D : ℝ) / 2)
  have hz₀ : 0 < z₀ := mul_pos hρ (Real.rpow_pos_of_pos (by positivity) _)
  have heq : globalMaxwellian ρ uWall TWall = quantumMaxwellian z₀ uWall TWall 0 := by
    ext v; exact (quantumMaxwellian_zero_eq_globalMaxwellian ρ uWall TWall v).symm
  rw [heq, (outgoingNormalMassFlux_quantumMaxwellian_eq uWall n₀ z₀ TWall 0).2,
    incomingWallNormalFlux_zero_theta hD uWall (by rw [norm_neg]; exact hn₀) hz₀ hT]
  dsimp [z₀]
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hT.le,
    Real.sqrt_eq_rpow, Real.div_rpow hT.le (by positivity)]
  have h2pi : (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * (2 * Real.pi) ^ (-(D : ℝ) / 2) =
      ((2 * Real.pi) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ D)]; ring
  have hTpow : TWall ^ (((D + 1 : ℕ) : ℝ) / 2) * TWall ^ (-(D : ℝ) / 2) =
      TWall ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hT]; congr 1; push_cast; ring
  calc (2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * TWall ^ (((D + 1 : ℕ) : ℝ) / 2) *
        (ρ * ((2 * Real.pi) ^ (-(D : ℝ) / 2) * TWall ^ (-(D : ℝ) / 2)))
      = ρ * ((TWall ^ (((D + 1 : ℕ) : ℝ) / 2) * TWall ^ (-(D : ℝ) / 2)) *
          ((2 * Real.pi) ^ (((D - 1 : ℕ) : ℝ) / 2) * (2 * Real.pi) ^ (-(D : ℝ) / 2))) := by ring
    _ = ρ * (TWall ^ (1 / 2 : ℝ) / (2 * Real.pi) ^ (1 / 2 : ℝ)) := by
          rw [hTpow, h2pi, ← div_eq_mul_inv]

end PolylogWallFlux

end Papers.arxiv_2312_16585
