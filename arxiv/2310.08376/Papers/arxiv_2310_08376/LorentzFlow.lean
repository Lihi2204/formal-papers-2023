module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Etl, Mauro Ballicchia, Mihail
   Nedjalkov, Josef Weinbub, "Wigner transport in linear electromagnetic fields",
   arXiv:2310.08376 (v1), https://arxiv.org/abs/2310.08376, DOI:
   https://doi.org/10.1088/1751-8121/ad29a8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08376.Defs
import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.PDE.BesovTransport.Flow
import PaperLib.Analysis.PDE.IncompressibleFluid
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Newtonian Phase-Space Flows and Liouville Volume Preservation in Linear Electromagnetic Fields

Formalizes Section 2.1 of Clemens Etl, Mauro Ballicchia, Mihail Nedjalkov, and Josef Weinbub,
*Wigner transport in linear electromagnetic fields* (`arXiv:2310.08376v1`): backward–forward
Newtonian trajectory equivalence,
scattering-offset inversion, `constantForcePhaseFlow`, and global existence, uniqueness, joint
continuity, and Liouville volume preservation (`linearLorentzPhaseFlow`,
`isVolumePreservingFlow_linearLorentzPhaseFlow`) for `linearLorentzForce2D e m B₀ B₁ E_x E_y`.

## Main declarations

* `Papers.arxiv_2310_08376.isBackwardNewtonianTrajectory_iff_isForwardNewtonianTrajectory`,
  `Papers.arxiv_2310_08376.NewtonianPhaseFlow.isForward_flow`,
  `Papers.arxiv_2310_08376.bwFlow_phaseShift1D_eq_iff_eq_fwFlow`
* `Papers.arxiv_2310_08376.constantForcePhaseFlow`,
  `Papers.arxiv_2310_08376.isVolumePreservingFlow_constantForcePhaseFlow`
* `Papers.arxiv_2310_08376.linearLorentzPhaseFlow`,
  `Papers.arxiv_2310_08376.continuous_linearLorentzPhaseFlow_uncurry`,
  `Papers.arxiv_2310_08376.eq_linearLorentzPhaseFlow_of_isBackwardNewtonianTrajectory`,
  `Papers.arxiv_2310_08376.isVolumePreservingFlow_linearLorentzPhaseFlow`,
  `Papers.arxiv_2310_08376.linearLorentzPhaseFlow_nondegenerate_witness`

## Source correspondence

* `\label{Newton1}`, Liouville theorem (Section 2.1).

## Formalization notes

None — see `Papers/arxiv_2310_08376/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2310_08376

/-! ### Backward–forward Newtonian trajectory equivalence and flow inversion (Section 2.1) -/

private theorem isBackward_iff_isForward_same {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {p x : Fin 2 → ℝ} {t : ℝ}
    {P X : ℝ → (Fin 2 → ℝ)} :
    IsBackwardNewtonianTrajectory m F p x t P X ↔ IsForwardNewtonianTrajectory m F p x t P X := by
  simp only [isBackwardNewtonianTrajectory_iff, isForwardNewtonianTrajectory_iff]
  refine and_congr (forall₂_congr fun s i ↦ ?_) (forall₂_congr fun s i ↦ ?_) <;>
    rw [intervalIntegral.integral_symm t s, sub_neg_eq_add]

/-- Along a continuous momentum curve `P` with continuous composite force `τ ↦ F (P τ) (X τ)`, the
backward parameterization at `t` is equivalent to the
forward parameterization at `t'`. -/
theorem isBackwardNewtonianTrajectory_iff_isForwardNewtonianTrajectory_of_comp {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {P X : ℝ → (Fin 2 → ℝ)} (hP : Continuous P)
    (hFX : Continuous (fun τ ↦ F (P τ) (X τ))) (t t' : ℝ) :
    IsBackwardNewtonianTrajectory m F (P t) (X t) t P X ↔
      IsForwardNewtonianTrajectory m F (P t') (X t') t' P X := by
  rw [isBackwardNewtonianTrajectory_iff, isForwardNewtonianTrajectory_iff]
  have hadj {g : ℝ → ℝ} (hg : Continuous g) (a b c : ℝ) :
      (∫ τ in a..b, g τ) + ∫ τ in b..c, g τ = ∫ τ in a..c, g τ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) a b) (hg.intervalIntegrable (μ := volume) b c)
  have hPi (i : Fin 2) : Continuous (fun τ ↦ P τ i / m) :=
    ((continuous_apply i).comp hP).div_const m
  have hFi (i : Fin 2) : Continuous (fun τ ↦ F (P τ) (X τ) i) := (continuous_apply i).comp hFX
  exact ⟨fun ⟨hX, hP'⟩ ↦ ⟨fun s i ↦ by linarith [hX s i, hX t' i, hadj (hPi i) t' s t],
      fun s i ↦ by linarith [hP' s i, hP' t' i, hadj (hFi i) t' s t]⟩,
    fun ⟨hX, hP'⟩ ↦ ⟨fun s i ↦ by linarith [hX s i, hX t i, hadj (hPi i) t' s t],
      fun s i ↦ by linarith [hP' s i, hP' t i, hadj (hFi i) t' s t]⟩⟩

/-- Backward–forward equivalence (`\label{Newton1}`–`\label{Newtonfor1}`) for continuous `F`. -/
theorem isBackwardNewtonianTrajectory_iff_isForwardNewtonianTrajectory {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hF : Continuous (Function.uncurry F))
    {P X : ℝ → (Fin 2 → ℝ)} (hP : Continuous P) (hX : Continuous X) (t t' : ℝ) :
    IsBackwardNewtonianTrajectory m F (P t) (X t) t P X ↔
      IsForwardNewtonianTrajectory m F (P t') (X t') t' P X :=
  isBackwardNewtonianTrajectory_iff_isForwardNewtonianTrajectory_of_comp hP
    (hF.comp (hP.prodMk hX)) t t'

/-- Every trajectory of a `NewtonianPhaseFlow` satisfies `\label{Newtonfor1}` at its anchor. -/
theorem NewtonianPhaseFlow.isForward_flow {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t' : ℝ) (z' : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    IsForwardNewtonianTrajectory m F z'.1 z'.2 t'
      (fun τ ↦ (Φ.flow τ t' z').1) (fun τ ↦ (Φ.flow τ t' z').2) :=
  isBackward_iff_isForward_same.mp (Φ.isBackward_flow t' z')

@[simp, grind =] theorem bwFlow_self {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t : ℝ) (p x : Fin 2 → ℝ) :
    bwFlow Φ t p x t = (p, x) := by rw [bwFlow_def, Φ.flow_self]
@[simp, grind =] theorem fwFlow_self {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t' : ℝ) (p' x' : Fin 2 → ℝ) :
    fwFlow Φ t' p' x' t' = (p', x') := by rw [fwFlow_def, Φ.flow_self]
@[simp, grind =] theorem fwFlow_bwFlow {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t' : ℝ) (p x : Fin 2 → ℝ) (t : ℝ) :
    fwFlow Φ t (bwFlow Φ t' p x t).1 (bwFlow Φ t' p x t).2 t' = (p, x) := by
  simp only [fwFlow_def, bwFlow_def, Prod.mk.eta, Φ.flow_trans, Φ.flow_self]
@[simp, grind =] theorem bwFlow_fwFlow {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t : ℝ) (p' x' : Fin 2 → ℝ) (t' : ℝ) :
    bwFlow Φ t' (fwFlow Φ t p' x' t').1 (fwFlow Φ t p' x' t').2 t = (p', x') := by
  simp only [fwFlow_def, bwFlow_def, Prod.mk.eta, Φ.flow_trans, Φ.flow_self]

/-- Phase-space scattering-offset inversion between backward and forward parameterizations. -/
theorem bwFlow_add_eq_iff_eq_fwFlow_sub {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t' t : ℝ) (p x p' x' δp δx : Fin 2 → ℝ) :
    bwFlow Φ t' p x t + (δp, δx) = (p', x') ↔ (p, x) = fwFlow Φ t (p' - δp) (x' - δx) t' := by
  rw [← eq_sub_iff_add_eq, Prod.mk_sub_mk, bwFlow_def, fwFlow_def, ← Φ.flowEquiv_apply,
    ← Φ.flowEquiv_symm_apply]; exact (Equiv.eq_symm_apply (Φ.flowEquiv t' t)).symm

/-- Grid-shift specialization of `bwFlow_add_eq_iff_eq_fwFlow_sub` for integer stencil offsets. -/
theorem bwFlow_phaseShift1D_eq_iff_eq_fwFlow {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX t' t : ℝ) (p x p' x' : Fin 2 → ℝ) (i j : Fin 2 → ℤ) :
    (phaseShift1D ΔP (bwFlow Φ t' p x t).1 i, phaseShift1D ΔX (bwFlow Φ t' p x t).2 j) = (p', x') ↔
      (p, x) = fwFlow Φ t (phaseShift1D (-ΔP) p' i) (phaseShift1D (-ΔX) x' j) t' := by
  convert bwFlow_add_eq_iff_eq_fwFlow_sub Φ t' t p x p' x'
    (fun a ↦ (i a : ℝ) * ΔP) (fun a ↦ (j a : ℝ) * ΔX) using 2
  · ext a <;> simp [phaseShift1D_apply]
  · congr 1 <;> (ext a; simp [sub_eq_add_neg])

/-! ### Explicit constant-force phase-space flow -/

/-- Explicit phase-space flow for a particle of mass `m` under a constant force `F₀ : Fin 2 → ℝ`. -/
noncomputable def constantForcePhaseFlow (m : ℝ) (F₀ : Fin 2 → ℝ) :
    NewtonianPhaseFlow m (fun _ _ ↦ F₀) where
  flow τ t z := (fun i ↦ z.1 i + (τ - t) * F₀ i,
    fun i ↦ z.2 i + (τ - t) * (z.1 i / m) + (τ - t) ^ 2 / 2 * (F₀ i / m))
  flow_self t z := by ext i <;> simp
  flow_trans t₂ t₁ t₀ z := by
    ext i
    · dsimp; ring
    · dsimp; rw [add_div, mul_div_assoc]; ring
  isBackward_flow t z := by
    rw [isBackwardNewtonianTrajectory_iff]; refine ⟨fun t' i ↦ ?_, fun t' i ↦ ?_⟩
    · dsimp
      let G : ℝ → ℝ := fun τ ↦ (τ - t) * (z.1 i / m) + (τ - t) * (τ - t) / 2 * (F₀ i / m)
      have hderiv : ∀ τ ∈ uIcc t' t, HasDerivAt G ((z.1 i + (τ - t) * F₀ i) / m) τ := fun τ _ ↦ by
        have hs : HasDerivAt (fun s ↦ s - t) 1 τ := (hasDerivAt_id τ).sub_const t
        refine ((hs.mul_const (z.1 i / m)).add (((hs.mul hs).div_const 2).mul_const
          (F₀ i / m))).congr_deriv (by rw [add_div, mul_div_assoc]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous (fun τ ↦ (z.1 i + (τ - t) * F₀ i) / m)).intervalIntegrable
          (μ := volume) t' t)]; simp only [G]; ring
    · dsimp; rw [intervalIntegral.integral_const, smul_eq_mul]; ring

@[simp, grind =] theorem constantForcePhaseFlow_flow (m : ℝ) (F₀ : Fin 2 → ℝ) (τ t : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (constantForcePhaseFlow m F₀).flow τ t z = (fun i ↦ z.1 i + (τ - t) * F₀ i,
      fun i ↦ z.2 i + (τ - t) * (z.1 i / m) + (τ - t) ^ 2 / 2 * (F₀ i / m)) := by rfl

/-- Trajectories of `constantForcePhaseFlow` satisfy backward and forward Newton equations. -/
theorem constantForcePhaseFlow_trajectories (m : ℝ) (F₀ : Fin 2 → ℝ) (t : ℝ) (p x : Fin 2 → ℝ) :
    IsBackwardNewtonianTrajectory m (fun _ _ ↦ F₀) p x t
        (fun τ ↦ ((constantForcePhaseFlow m F₀).flow τ t (p, x)).1)
        (fun τ ↦ ((constantForcePhaseFlow m F₀).flow τ t (p, x)).2) ∧
      IsForwardNewtonianTrajectory m (fun _ _ ↦ F₀) p x t
        (fun τ ↦ ((constantForcePhaseFlow m F₀).flow τ t (p, x)).1)
        (fun τ ↦ ((constantForcePhaseFlow m F₀).flow τ t (p, x)).2) :=
  ⟨(constantForcePhaseFlow m F₀).isBackward_flow t (p, x),
   (constantForcePhaseFlow m F₀).isForward_flow t (p, x)⟩

/-- Liouville's theorem for `constantForcePhaseFlow`: phase-space Lebesgue measure is preserved. -/
theorem isVolumePreservingFlow_constantForcePhaseFlow (m : ℝ) (F₀ : Fin 2 → ℝ) :
    IsVolumePreservingFlow (constantForcePhaseFlow m F₀) := by
  rw [isVolumePreservingFlow_iff]; intro t₁ t₀; rw [Measure.volume_eq_prod]
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun p x ↦ x + fun i ↦ (t₁ - t₀) * (p i / m) + (t₁ - t₀) ^ 2 / 2 * (F₀ i / m)
  convert (measurePreserving_add_right (volume : Measure (Fin 2 → ℝ))
      (fun i ↦ (t₁ - t₀) * F₀ i)).skew_product
    (by fun_prop : Continuous (Function.uncurry g)).measurable
    (Filter.Eventually.of_forall fun p ↦ (measurePreserving_add_right volume
      (fun i ↦ (t₁ - t₀) * (p i / m) + (t₁ - t₀) ^ 2 / 2 * (F₀ i / m))).map_eq) using 1
  ext z i <;> simp only [constantForcePhaseFlow, g, Pi.add_apply]
  ring

/-! ### Global volume-preserving flow for the 2D linear-field Lorentz force (`B₁` arbitrary) -/

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)
private noncomputable abbrev eBasis (k : Fin 4) : E4 := EuclideanSpace.single k (1 : ℝ)
private noncomputable def phaseToE4 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ WithLp.toLp 2 ![z.1 0, z.1 1, z.2 0, z.2 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      invFun := fun y ↦ (![y 0, y 1], ![y 2, y 3])
      left_inv := fun _ ↦ by ext i <;> (fin_cases i <;> rfl)
      right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl }
private lemma measurePreserving_phaseToE4 : MeasurePreserving phaseToE4 volume volume := by
  convert (PiLp.volume_preserving_toLp (Fin 4)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ ℝ)
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ))) using 1
  ext z i; fin_cases i <;> rfl
private lemma measurePreserving_phaseToE4_symm :
    MeasurePreserving phaseToE4.symm volume volume := by
  convert (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm).comp
      (PiLp.volume_preserving_ofLp (Fin 4))) using 1
  ext y i <;> (fin_cases i <;> rfl)
private noncomputable def vTrue (e m B₀ B₁ E_x E_y : ℝ) (z : E4) : E4 :=
  (e * (E_x * z 2 + z 1 * (B₀ + B₁ * z 3) / m)) • eBasis 0 +
    (e * (E_y * z 3 - z 0 * (B₀ + B₁ * z 3) / m)) • eBasis 1 +
    (z 0 / m) • eBasis 2 + (z 1 / m) • eBasis 3
private lemma continuous_vTrue (e m B₀ B₁ E_x E_y : ℝ) :
    Continuous (vTrue e m B₀ B₁ E_x E_y) := by
  have hp (k : Fin 4) : Continuous (fun z : E4 ↦ z k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  unfold vTrue; fun_prop
private lemma vTrue_neg_time (e m B₀ B₁ E_x E_y : ℝ) (z : E4) :
    vTrue e (-m) B₀ B₁ (-E_x) (-E_y) z = -vTrue e m B₀ B₁ E_x E_y z := by
  ext k; fin_cases k <;> simp [vTrue, div_neg] <;> ring
private noncomputable def cutoffBump (R : ℝ) : ContDiffBump (0 : ℝ) :=
  ⟨max R 1, max R 1 + 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), lt_add_one _⟩
private noncomputable def ψ_R (R u : ℝ) : ℝ := cutoffBump R u * u
private lemma contDiff_ψ_R (R : ℝ) : ContDiff ℝ ∞ (ψ_R R) :=
  (cutoffBump R).contDiff.mul contDiff_id
private lemma ψ_R_eq_self {R u : ℝ} (hu : |u| ≤ R) : ψ_R R u = u := by
  have hmem : u ∈ Metric.closedBall (0 : ℝ) (cutoffBump R).rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hu.trans (le_max_left R 1)
  rw [ψ_R, (cutoffBump R).one_of_mem_closedBall hmem, one_mul]
private lemma abs_ψ_R_le (R u : ℝ) : |ψ_R R u| ≤ max R 1 + 1 := by
  by_cases h : |u| < max R 1 + 1
  · rw [ψ_R, abs_mul, abs_of_nonneg (cutoffBump R).nonneg]
    exact (mul_le_mul (cutoffBump R).le_one h.le (abs_nonneg u) zero_le_one).trans_eq (one_mul _)
  · rw [ψ_R, (cutoffBump R).zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact not_lt.mp h),
      zero_mul, abs_zero]
    linarith [le_max_right R 1]
private lemma exists_lipschitz_ψ_R (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : ℝ, |ψ_R R u - ψ_R R v| ≤ K * |u - v| := by
  have hs : ContDiff ℝ 1 (ψ_R R) := (contDiff_ψ_R R).of_le (by simp)
  obtain ⟨K₀, hK₀⟩ := (hs.continuous_deriv le_rfl).bounded_above_of_compact_support
    ((cutoffBump R).hasCompactSupport.mul_right).deriv
  refine ⟨max K₀ 0, le_max_right _ _, fun u v ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ hs.differentiable one_ne_zero x)
    (fun x _ ↦ (hK₀ x).trans (le_max_left K₀ 0)) (mem_univ v) (mem_univ u)
private noncomputable def vTrunc (e m B₀ B₁ E_x E_y R : ℝ) (z : E4) : E4 :=
  (e * (E_x * z 2 + ψ_R R (z 1) * (B₀ + B₁ * ψ_R R (z 3)) / m)) • eBasis 0 +
    (e * (E_y * z 3 - ψ_R R (z 0) * (B₀ + B₁ * ψ_R R (z 3)) / m)) • eBasis 1 +
    (z 0 / m) • eBasis 2 + (z 1 / m) • eBasis 3
private lemma vTrunc_zero_pt (e m B₀ B₁ E_x E_y R : ℝ) : vTrunc e m B₀ B₁ E_x E_y R 0 = 0 := by
  ext k; fin_cases k <;> simp [vTrunc, ψ_R]
private lemma vTrunc_eq_vTrue_of_norm_le {e m B₀ B₁ E_x E_y R : ℝ} {z : E4} (hz : ‖z‖ ≤ R) :
    vTrunc e m B₀ B₁ E_x E_y R z = vTrue e m B₀ B₁ E_x E_y z := by
  have hc (k : Fin 4) : ψ_R R (z k) = z k :=
    ψ_R_eq_self ((Real.norm_eq_abs (z k) ▸ PiLp.norm_apply_le z k).trans hz)
  simp only [vTrunc, vTrue, hc]
private lemma contDiff_vTrunc (e m B₀ B₁ E_x E_y R : ℝ) :
    ContDiff ℝ ∞ (vTrunc e m B₀ B₁ E_x E_y R) := by
  have hp (k : Fin 4) : ContDiff ℝ ∞ (fun z : E4 ↦ z k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hψ : ContDiff ℝ ∞ (ψ_R R) := contDiff_ψ_R R
  unfold vTrunc; fun_prop
private lemma trace_smul_single_eq_zero_of_indep {f : E4 → ℝ} (k : Fin 4) {z : E4}
    (hf : DifferentiableAt ℝ f z) (hind : ∀ s : ℝ, f (z + s • eBasis k) = f z) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ f y • eBasis k) z = 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ z + s • eBasis k) (eBasis k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eBasis k)).const_add z
  have hf' : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • eBasis k) := by simpa using hf.hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ f (z + s • eBasis k)) 0 0 := by
    simpa only [hind] using hasDerivAt_const (0 : ℝ) (f z)
  rw [TauCeti.PDE.pointwiseDiv_apply, (hf.hasFDerivAt.smul_const (eBasis k)).fderiv,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
  exact (hf'.comp_hasDerivAt (0 : ℝ) hline).unique h2
private lemma pointwiseDiv_vTrunc (e m B₀ B₁ E_x E_y R : ℝ) (z : E4) :
    TauCeti.PDE.pointwiseDiv (vTrunc e m B₀ B₁ E_x E_y R) z = 0 := by
  have hp (k : Fin 4) : Differentiable ℝ (fun y : E4 ↦ y k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiable
  have hψ : Differentiable ℝ (ψ_R R) := (contDiff_ψ_R R).differentiable (by simp)
  have hadd {u v : E4 → E4} (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
      TauCeti.PDE.pointwiseDiv (fun y ↦ u y + v y) z =
        TauCeti.PDE.pointwiseDiv u z + TauCeti.PDE.pointwiseDiv v z := by
    change TauCeti.PDE.pointwiseDiv (u + v) z = _
    simp only [TauCeti.PDE.pointwiseDiv_apply, fderiv_add hu hv,
      ContinuousLinearMap.toLinearMap_add, map_add]
  unfold vTrunc
  rw [hadd (by fun_prop) (by fun_prop), hadd (by fun_prop) (by fun_prop),
    hadd (by fun_prop) (by fun_prop),
    trace_smul_single_eq_zero_of_indep 0 (by fun_prop) (fun s ↦ by simp [eBasis]),
    trace_smul_single_eq_zero_of_indep 1 (by fun_prop) (fun s ↦ by simp [eBasis]),
    trace_smul_single_eq_zero_of_indep 2 (by fun_prop) (fun s ↦ by simp [eBasis]),
    trace_smul_single_eq_zero_of_indep 3 (by fun_prop) (fun s ↦ by simp [eBasis])]
  ring
private lemma exists_lipschitz_vTrunc (e m B₀ B₁ E_x E_y R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E4, ‖vTrunc e m B₀ B₁ E_x E_y R x - vTrunc e m B₀ B₁ E_x E_y R y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_lipschitz_ψ_R R
  let M : ℝ := max R 1 + 1; let K₁ := K * (|B₀| + |B₁| * M); let K₂ := M * (|B₁| * K)
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  let C := K₁ + K₂; have hC0 : 0 ≤ C := by positivity
  have hC (u₁ v₁ u₂ v₂ : ℝ) : |ψ_R R u₁ * (B₀ + B₁ * ψ_R R v₁) -
      ψ_R R u₂ * (B₀ + B₁ * ψ_R R v₂)| ≤ C * (|u₁ - u₂| + |v₁ - v₂|) := by
    have hb₁ : |B₀ + B₁ * ψ_R R v₁| ≤ |B₀| + |B₁| * M :=
      (abs_add_le _ _).trans (add_le_add le_rfl (by rw [abs_mul]; gcongr; exact abs_ψ_R_le R v₁))
    have ht₁ : |(ψ_R R u₁ - ψ_R R u₂) * (B₀ + B₁ * ψ_R R v₁)| ≤ K₁ * |u₁ - u₂| := by
      rw [abs_mul]
      exact (mul_le_mul (hK u₁ u₂) hb₁ (abs_nonneg _) (by positivity)).trans_eq
        (by dsimp [K₁]; ring)
    have ht₂ : |ψ_R R u₂ * (B₁ * (ψ_R R v₁ - ψ_R R v₂))| ≤ K₂ * |v₁ - v₂| := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (abs_ψ_R_le R u₂) (mul_le_mul_of_nonneg_left (hK v₁ v₂) (abs_nonneg B₁))
        (by positivity) (by positivity)).trans_eq (by dsimp [K₂, M]; ring)
    have hadd := (abs_add_le _ _).trans (add_le_add ht₁ ht₂)
    rw [show ψ_R R u₁ * (B₀ + B₁ * ψ_R R v₁) - ψ_R R u₂ * (B₀ + B₁ * ψ_R R v₂) =
      (ψ_R R u₁ - ψ_R R u₂) * (B₀ + B₁ * ψ_R R v₁) + ψ_R R u₂ * (B₁ * (ψ_R R v₁ - ψ_R R v₂))
      by ring]; dsimp [C]; nlinarith [abs_nonneg (u₁ - u₂), abs_nonneg (v₁ - v₂)]
  refine ⟨(|e * E_x| + |e / m| * (2 * C)) + (|e * E_y| + |-e / m| * (2 * C)) + 2 * |1 / m|,
    by positivity, fun x y ↦ ?_⟩
  have hc (j : Fin 4) : |x j - y j| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j
  have hcoord (a b : ℝ) (j₁ j₂ j₃ : Fin 4) :
      |a * (x j₁ - y j₁) + b * (ψ_R R (x j₂) * (B₀ + B₁ * ψ_R R (x j₃)) -
        ψ_R R (y j₂) * (B₀ + B₁ * ψ_R R (y j₃)))| ≤ (|a| + |b| * (2 * C)) * ‖x - y‖ := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    have hd : |ψ_R R (x j₂) * (B₀ + B₁ * ψ_R R (x j₃)) -
        ψ_R R (y j₂) * (B₀ + B₁ * ψ_R R (y j₃))| ≤ 2 * C * ‖x - y‖ :=
      (hC _ _ _ _).trans (by nlinarith [hc j₂, hc j₃])
    linarith [mul_le_mul_of_nonneg_left (hc j₁) (abs_nonneg a),
      mul_le_mul_of_nonneg_left hd (abs_nonneg b)]
  let w := vTrunc e m B₀ B₁ E_x E_y R x - vTrunc e m B₀ B₁ E_x E_y R y
  have hw0 : |w 0| ≤ (|e * E_x| + |e / m| * (2 * C)) * ‖x - y‖ := by
    simpa [show w 0 = (e * E_x) * (x 2 - y 2) + (e / m) * (ψ_R R (x 1) * (B₀ + B₁ * ψ_R R (x 3)) -
      ψ_R R (y 1) * (B₀ + B₁ * ψ_R R (y 3))) by simp [w, vTrunc]; ring] using
      hcoord (e * E_x) (e / m) 2 1 3
  have hw1 : |w 1| ≤ (|e * E_y| + |-e / m| * (2 * C)) * ‖x - y‖ := by
    simpa [show w 1 = (e * E_y) * (x 3 - y 3) + (-e / m) * (ψ_R R (x 0) * (B₀ + B₁ * ψ_R R (x 3)) -
      ψ_R R (y 0) * (B₀ + B₁ * ψ_R R (y 3))) by simp [w, vTrunc]; ring] using
      hcoord (e * E_y) (-e / m) 3 0 3
  have hw2 : |w 2| ≤ |1 / m| * ‖x - y‖ := by
    rw [show w 2 = (1 / m) * (x 0 - y 0) by simp [w, vTrunc]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (hc 0) (abs_nonneg _)
  have hw3 : |w 3| ≤ |1 / m| * ‖x - y‖ := by
    rw [show w 3 = (1 / m) * (x 1 - y 1) by simp [w, vTrunc]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (hc 1) (abs_nonneg _)
  have hsq : ‖w‖ ^ 2 ≤ (|w 0| + |w 1| + |w 2| + |w 3|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]; simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2), abs_nonneg (w 3)]
  nlinarith [norm_nonneg w, abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2), abs_nonneg (w 3)]
private lemma isIncompressible_vTrunc (e m B₀ B₁ E_x E_y R : ℝ) {a b : ℝ} (hab : a ≤ b) :
    TauCeti.PDE.IsIncompressibleCaratheodoryOn (fun _ ↦ vTrunc e m B₀ B₁ E_x E_y R) a b
      (fun _ ↦ (exists_lipschitz_vTrunc e m B₀ B₁ E_x E_y R).choose) := by
  rw [TauCeti.PDE.isIncompressibleCaratheodoryOn_iff, ODE.isCaratheodoryLipschitzOn_iff]
  have hspec := (exists_lipschitz_vTrunc e m B₀ B₁ E_x E_y R).choose_spec
  have hcd := contDiff_vTrunc e m B₀ B₁ E_x E_y R
  have hdiv : TauCeti.PDE.IsClassicalDivergenceFreeOn univ (vTrunc e m B₀ B₁ E_x E_y R) :=
    ⟨(hcd.differentiable (by simp)).differentiableOn,
      fun z _ ↦ pointwiseDiv_vTrunc e m B₀ B₁ E_x E_y R z⟩
  exact ⟨⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Filter.Eventually.of_forall fun _ ↦ hspec.1, fun _ ↦ aestronglyMeasurable_const,
    by simpa only [vTrunc_zero_pt] using integrableOn_zero (μ := volume),
    Filter.Eventually.of_forall fun _ x y ↦ hspec.2 x y⟩,
    Filter.Eventually.of_forall fun _ ↦
      hdiv.isWeakDivergenceFreeOn (hcd.of_le (by simp)).contDiffOn⟩
private noncomputable def lorentzGrowth (e m E_x E_y : ℝ) : ℝ :=
  |e * E_x + 1 / m| + |e * E_y + 1 / m| + 1
private lemma abs_inner_vTrue_le (e m B₀ B₁ E_x E_y : ℝ) (z : E4) :
    |⟪z, vTrue e m B₀ B₁ E_x E_y z⟫_ℝ| ≤ lorentzGrowth e m E_x E_y * ‖z‖ ^ 2 := by
  have hnorm : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
  have hp (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≤ ‖z‖ ^ 2) : |a * b| ≤ ‖z‖ ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hp02 := hp (z 0) (z 2) (by linarith [sq_nonneg (z 1), sq_nonneg (z 3)])
  have hp13 := hp (z 1) (z 3) (by linarith [sq_nonneg (z 0), sq_nonneg (z 2)])
  have htri := (abs_add_le ((e * E_x + 1 / m) * (z 0 * z 2))
    ((e * E_y + 1 / m) * (z 1 * z 3))).trans
    (by rw [abs_mul (e * E_x + 1 / m), abs_mul (e * E_y + 1 / m)])
  rw [show ⟪z, vTrue e m B₀ B₁ E_x E_y z⟫_ℝ =
    (e * E_x + 1 / m) * (z 0 * z 2) + (e * E_y + 1 / m) * (z 1 * z 3) by
    rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [vTrue, RCLike.inner_apply]; ring]
  unfold lorentzGrowth
  nlinarith [abs_nonneg (e * E_x + 1 / m), abs_nonneg (e * E_y + 1 / m), sq_nonneg ‖z‖]
private lemma norm_le_of_forward_vTrue {e m B₀ B₁ E_x E_y a b : ℝ} {γ : ℝ → E4} {z₀ : E4}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hsol : ∀ t ∈ Icc a b, γ t = z₀ + ∫ s in a..t, vTrue e m B₀ B₁ E_x E_y (γ s)) :
    ∀ t ∈ Icc a b, ‖γ t‖ ≤ ‖z₀‖ * Real.exp (lorentzGrowth e m E_x E_y * (t - a)) := by
  have hγa : γ a = z₀ := by simpa using hsol a ⟨le_rfl, hab⟩
  have hg_int : IntegrableOn (fun s ↦ vTrue e m B₀ B₁ E_x E_y (γ s)) (Icc a b) volume :=
    ((continuous_vTrue e m B₀ B₁ E_x E_y).comp_continuousOn hγ).integrableOn_compact isCompact_Icc
  have hγ_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := γ) hab hg_int).mpr fun t ht ↦ by rw [hγa]; exact hsol t ht
  let C := lorentzGrowth e m E_x E_y
  have hC0 : 0 ≤ 2 * C := by dsimp [C, lorentzGrowth]; positivity
  let u : ℝ → ℝ := fun t ↦ ‖γ t‖ ^ 2
  have hu_eq : u = fun t ↦ ⟪γ t, γ t⟫_ℝ := funext fun t ↦ (real_inner_self_eq_norm_sq (γ t)).symm
  have hu_cont : ContinuousOn u (Icc a b) := hγ.norm.pow 2
  have hu_ac : AbsolutelyContinuousOnInterval u a b := hu_eq ▸
    (hγ_ac.1.prodMk hγ_ac.1).comp_of_contDiffAt
      (φ := fun q : E4 × E4 ↦ ⟪q.1, q.2⟫_ℝ) fun _ _ ↦ contDiff_inner.contDiffAt
  have hle : ∀ t ∈ Icc a b, u t ≤ ‖z₀‖ ^ 2 + ∫ s in a..t, (2 * C) * u s := fun t ht ↦ by
    have hu_sub : AbsolutelyContinuousOnInterval u a t :=
      hu_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
    have hd_le : ∀ᵐ s ∂volume.restrict (Icc a t), deriv u s ≤ (2 * C) * u s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hγ_ac.2] with s hs hst
      have hdu : HasDerivAt u (2 * ⟪γ s, vTrue e m B₀ B₁ E_x E_y (γ s)⟫_ℝ) s := by
        rw [hu_eq]
        exact ((hs ⟨hst.1, hst.2.trans ht.2⟩).inner ℝ (hs ⟨hst.1, hst.2.trans ht.2⟩)).congr_deriv
          (by rw [real_inner_comm]; ring)
      rw [hdu.deriv]; linarith [le_abs_self ⟪γ s, vTrue e m B₀ B₁ E_x E_y (γ s)⟫_ℝ,
        abs_inner_vTrue_le e m B₀ B₁ E_x E_y (γ s)]
    have hint_le := intervalIntegral.integral_mono_ae_restrict ht.1 hu_sub.intervalIntegrable_deriv
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((hu_cont.mono (Icc_subset_Icc_right ht.2)).const_mul (2 * C)).integrableOn_compact
          isCompact_Icc)) hd_le
    linarith [hu_sub.integral_deriv_eq_sub, show u a = ‖z₀‖ ^ 2 by simp [u, hγa]]
  intro t ht
  have h1 := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Filter.Eventually.of_forall fun _ ↦ hC0)
    hle t ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hsq : ‖γ t‖ ^ 2 ≤ (‖z₀‖ * Real.exp (C * (t - a))) ^ 2 :=
    h1.trans_eq (by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf)
  nlinarith [norm_nonneg (γ t), show 0 ≤ ‖z₀‖ * Real.exp (C * (t - a)) by positivity]
private lemma forwardSol_vTrunc_solves_vTrue {e m B₀ B₁ E_x E_y R a b : ℝ} {z₀ : E4}
    (hab : a ≤ b) (hR : (‖z₀‖ + 1) * Real.exp (lorentzGrowth e m E_x E_y * (b - a)) < R) :
    let hv := isIncompressible_vTrunc e m B₀ B₁ E_x E_y R hab
    (∀ t ∈ Icc a b, ‖hv.toCaratheodory.forwardSol z₀ t‖ ≤
        ‖z₀‖ * Real.exp (lorentzGrowth e m E_x E_y * (t - a))) ∧
      (∀ t ∈ Icc a b, hv.toCaratheodory.forwardSol z₀ t =
        z₀ + ∫ s in a..t, vTrue e m B₀ B₁ E_x E_y (hv.toCaratheodory.forwardSol z₀ s)) := by
  intro hv; let γ := hv.toCaratheodory.forwardSol z₀
  have hγ_cont : ContinuousOn γ (Icc a b) := hv.toCaratheodory.continuousOn_forwardSol z₀
  have htrue_of {t : ℝ} (ht : t ∈ Icc a b)
      (hb : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ uIoc a t → ‖γ s‖ ≤ R) :
      γ t = z₀ + ∫ s in a..t, vTrue e m B₀ B₁ E_x E_y (γ s) := by
    dsimp only [γ]; rw [hv.toCaratheodory.forwardSol_eq_add_intervalIntegral z₀ t ht]; congr 1
    exact intervalIntegral.integral_congr_ae (hb.mono fun s hs hmem ↦
      vTrunc_eq_vTrue_of_norm_le (hs hmem))
  let C := lorentzGrowth e m E_x E_y
  have hC_pos : 0 < C := by dsimp [C, lorentzGrowth]; positivity
  have hall_lt : ∀ t ∈ Icc a b, ‖γ t‖ ≤ R := by
    by_contra! hbad; obtain ⟨t₁, ht₁, hRt₁⟩ := hbad
    let S : Set ℝ := {s ∈ Icc a b | R ≤ ‖γ s‖}
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hγ_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) fun _ hs ↦ hs.1
    have hs_mem : sInf S ∈ S := hS_comp.sInf_mem ⟨t₁, ht₁, hRt₁.le⟩
    let s₀ := sInf S; have hs₀_ab : s₀ ∈ Icc a b := hs_mem.1
    have htrue_sub : ∀ t ∈ Icc a s₀, γ t = z₀ + ∫ s in a..t, vTrue e m B₀ B₁ E_x E_y (γ s) :=
      fun t ht ↦ htrue_of ⟨ht.1, ht.2.trans hs₀_ab.2⟩
        ((ae_iff.mpr (by simp) : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ s₀).mono fun s hsne hs ↦ by
          rw [uIoc_of_le ht.1] at hs
          have hlt : s < s₀ := (hs.2.trans ht.2).lt_of_ne hsne
          exact le_of_not_ge fun hge ↦
            not_le.mpr hlt (csInf_le hS_comp.bddBelow ⟨⟨hs.1.le, hlt.le.trans hs₀_ab.2⟩, hge⟩))
    have hgr_s₀ := norm_le_of_forward_vTrue hs₀_ab.1
      (hγ_cont.mono (Icc_subset_Icc_right hs₀_ab.2)) htrue_sub s₀ ⟨hs₀_ab.1, le_rfl⟩
    have hexp_mono : Real.exp (C * (s₀ - a)) ≤ Real.exp (C * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs₀_ab.2 a) hC_pos.le)
    nlinarith [hs_mem.2, mul_le_mul_of_nonneg_left hexp_mono (norm_nonneg z₀),
      Real.exp_pos (C * (b - a))]
  have htrue : ∀ t ∈ Icc a b, γ t = z₀ + ∫ s in a..t, vTrue e m B₀ B₁ E_x E_y (γ s) :=
    fun t ht ↦ htrue_of ht (Filter.Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs; exact hall_lt s ⟨hs.1.le, hs.2.trans ht.2⟩)
  exact ⟨norm_le_of_forward_vTrue hab hγ_cont htrue, htrue⟩
private lemma eqOn_of_forward_vTrue {e m B₀ B₁ E_x E_y a b : ℝ} {γ₁ γ₂ : ℝ → E4} {z₀ : E4}
    (hab : a ≤ b) (hγ₁ : ContinuousOn γ₁ (Icc a b)) (hγ₂ : ContinuousOn γ₂ (Icc a b))
    (h₁ : ∀ t ∈ Icc a b, γ₁ t = z₀ + ∫ s in a..t, vTrue e m B₀ B₁ E_x E_y (γ₁ s))
    (h₂ : ∀ t ∈ Icc a b, γ₂ t = z₀ + ∫ s in a..t, vTrue e m B₀ B₁ E_x E_y (γ₂ s)) :
    EqOn γ₁ γ₂ (Icc a b) := by
  let C := lorentzGrowth e m E_x E_y
  have hC : 0 ≤ C := by dsimp [C, lorentzGrowth]; positivity
  let hv := isIncompressible_vTrunc e m B₀ B₁ E_x E_y (‖z₀‖ * Real.exp (C * (b - a))) hab
  have htr {γ : ℝ → E4} (hb : ∀ s ∈ Icc a b, ‖γ s‖ ≤ ‖z₀‖ * Real.exp (C * (s - a)))
      (hsol : ∀ t ∈ Icc a b, γ t = z₀ + ∫ s in a..t, vTrue e m B₀ B₁ E_x E_y (γ s)) :
      ∀ t ∈ Icc a b,
        γ t = z₀ + ∫ s in a..t, vTrunc e m B₀ B₁ E_x E_y (‖z₀‖ * Real.exp (C * (b - a))) (γ s) := by
    intro t ht; rw [hsol t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    exact (vTrunc_eq_vTrue_of_norm_le ((hb s ⟨hs.1, hs.2.trans ht.2⟩).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (hs.2.trans ht.2) a) hC))
        (norm_nonneg z₀)))).symm
  exact (hv.toCaratheodory.eqOn_forwardSol_of_eq_add_intervalIntegral
    hγ₁ (htr (norm_le_of_forward_vTrue hab hγ₁ h₁) h₁)).trans
    (hv.toCaratheodory.eqOn_forwardSol_of_eq_add_intervalIntegral
      hγ₂ (htr (norm_le_of_forward_vTrue hab hγ₂ h₂) h₂)).symm
private noncomputable abbrev fwdRadius (e m E_x E_y δ : ℝ) (z₀ : E4) : ℝ :=
  (‖z₀‖ + 1) * Real.exp (lorentzGrowth e m E_x E_y * δ) + 1
private noncomputable def e4Fwd (e m B₀ B₁ E_x E_y δ : ℝ) (hδ : 0 ≤ δ) (z₀ : E4) : E4 :=
  (isIncompressible_vTrunc e m B₀ B₁ E_x E_y (fwdRadius e m E_x E_y δ z₀) hδ).flowEquiv
    (right_mem_Icc.mpr hδ) z₀
private lemma e4Fwd_eq_forwardSol_on_Icc {e m B₀ B₁ E_x E_y N R s : ℝ} {z₀ : E4} (hN : 0 ≤ N)
    (hR : (‖z₀‖ + 1) * Real.exp (lorentzGrowth e m E_x E_y * N) < R) (hs : s ∈ Icc 0 N) :
    e4Fwd e m B₀ B₁ E_x E_y s hs.1 z₀ =
      (isIncompressible_vTrunc e m B₀ B₁ E_x E_y R hN).toCaratheodory.forwardSol z₀ s := by
  let hv₀ := isIncompressible_vTrunc e m B₀ B₁ E_x E_y (fwdRadius e m E_x E_y s z₀) hs.1
  let hv := isIncompressible_vTrunc e m B₀ B₁ E_x E_y R hN
  rw [e4Fwd, hv₀.flowEquiv_apply]
  exact eqOn_of_forward_vTrue hs.1 (hv₀.toCaratheodory.continuousOn_forwardSol z₀)
    ((hv.toCaratheodory.continuousOn_forwardSol z₀).mono (Icc_subset_Icc_right hs.2))
    (forwardSol_vTrunc_solves_vTrue hs.1 (by simp [fwdRadius])).2
    (fun r hr ↦ (forwardSol_vTrunc_solves_vTrue hN (by simpa using hR)).2 r ⟨hr.1, hr.2.trans hs.2⟩)
    (right_mem_Icc.mpr hs.1)
private noncomputable def e4Auto (e m B₀ B₁ E_x E_y s : ℝ) (z₀ : E4) : E4 :=
  if hs : 0 ≤ s then e4Fwd e m B₀ B₁ E_x E_y s hs z₀
  else e4Fwd e (-m) B₀ B₁ (-E_x) (-E_y) (-s) (by linarith) z₀
private lemma e4Auto_zero (e m B₀ B₁ E_x E_y : ℝ) (z₀ : E4) :
    e4Auto e m B₀ B₁ E_x E_y 0 z₀ = z₀ := by
  let hv := isIncompressible_vTrunc e m B₀ B₁ E_x E_y (fwdRadius e m E_x E_y 0 z₀)
    (le_rfl : (0 : ℝ) ≤ 0)
  simp only [e4Auto, le_rfl, ↓reduceDIte, e4Fwd, hv.flowEquiv_apply,
    hv.toCaratheodory.forwardSol_initial]
private lemma e4Auto_neg (e m B₀ B₁ E_x E_y s : ℝ) (z₀ : E4) :
    e4Auto e m B₀ B₁ E_x E_y (-s) z₀ = e4Auto e (-m) B₀ B₁ (-E_x) (-E_y) s z₀ := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have h1 : 0 ≤ -s := by linarith
    have h2 : ¬ 0 ≤ s := by linarith
    simp [e4Auto, h1, h2]
  · simp [e4Auto_zero]
  · have h1 : ¬ 0 ≤ -s := by linarith
    simp [e4Auto, h1, hgt.le]
private lemma continuous_e4Auto_uncurry (e m B₀ B₁ E_x E_y : ℝ) :
    Continuous (fun p : ℝ × E4 ↦ e4Auto e m B₀ B₁ E_x E_y p.1 p.2) := by
  have hnonneg {m' E_x' E_y' N : ℝ} (hN : 0 ≤ N) (r : ℝ) :
      ContinuousOn (fun p : ℝ × E4 ↦ e4Auto e m' B₀ B₁ E_x' E_y' p.1 p.2)
        (Icc 0 N ×ˢ Metric.closedBall 0 r) := by
    let R := (max r 0 + 1) * Real.exp (lorentzGrowth e m' E_x' E_y' * N) + 1
    let hv := isIncompressible_vTrunc e m' B₀ B₁ E_x' E_y' R hN
    refine (hv.continuousOn_forwardSol_prod.mono (prod_mono_right (subset_univ _))).congr ?_
    rintro ⟨s, z⟩ ⟨hs, hz⟩; rw [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [e4Auto, hs.1, ↓reduceDIte]
    exact e4Fwd_eq_forwardSol_on_Icc hN ((mul_le_mul_of_nonneg_right
      (by linarith [hz.trans (le_max_left r 0)]) (Real.exp_nonneg _)).trans_lt (lt_add_one _)) hs
  rw [continuous_iff_continuousAt]; rintro ⟨s₀, z₀⟩
  let N := |s₀| + 1; let r := ‖z₀‖ + 1
  have hN : 0 ≤ N := by positivity
  have hneg : ContinuousOn (fun p : ℝ × E4 ↦ e4Auto e m B₀ B₁ E_x E_y p.1 p.2)
      (Icc (-N) 0 ×ˢ Metric.closedBall 0 r) := by
    refine ((hnonneg (m' := -m) (E_x' := -E_x) (E_y' := -E_y) hN r).comp
      (by fun_prop : Continuous fun p : ℝ × E4 ↦ (-p.1, p.2)).continuousOn ?_).congr
      fun p _ ↦ by dsimp; rw [← e4Auto_neg, neg_neg]
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    exact ⟨⟨by dsimp at hs ⊢; linarith [hs.2], by dsimp at hs ⊢; linarith [hs.1]⟩, hz⟩
  have hK : ContinuousOn (fun p : ℝ × E4 ↦ e4Auto e m B₀ B₁ E_x E_y p.1 p.2)
      (Icc (-N) N ×ˢ Metric.closedBall 0 r) := by
    rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr hN) hN, union_prod]
    exact hneg.union_of_isClosed (hnonneg hN r) (isClosed_Icc.prod Metric.isClosed_closedBall)
      (isClosed_Icc.prod Metric.isClosed_closedBall)
  exact hK.continuousAt (prod_mem_nhds
    (Icc_mem_nhds (by dsimp [N]; linarith [neg_abs_le s₀])
      (by dsimp [N]; linarith [le_abs_self s₀]))
    (Metric.closedBall_mem_nhds_of_mem (by simp [Metric.mem_ball, r])))
private lemma continuous_e4Auto {X : Type*} [TopologicalSpace X] {e m B₀ B₁ E_x E_y : ℝ}
    {s : X → ℝ} {z : X → E4} (hs : Continuous s) (hz : Continuous z) :
    Continuous (fun x ↦ e4Auto e m B₀ B₁ E_x E_y (s x) (z x)) :=
  (continuous_e4Auto_uncurry e m B₀ B₁ E_x E_y).comp (hs.prodMk hz)
private lemma neg_time_integral_eq (e m B₀ B₁ E_x E_y : ℝ) (φ : ℝ → E4) (r : ℝ) :
    (∫ u in (0 : ℝ)..r, vTrue e (-m) B₀ B₁ (-E_x) (-E_y) (φ (-u))) =
      ∫ u in (0 : ℝ)..(-r), vTrue e m B₀ B₁ E_x E_y (φ u) := by
  simp_rw [vTrue_neg_time, intervalIntegral.integral_neg]
  have hc := intervalIntegral.integral_comp_neg
    (fun w ↦ vTrue e m B₀ B₁ E_x E_y (φ w)) (a := (0 : ℝ)) (b := r)
  rw [hc, neg_zero, intervalIntegral.integral_symm 0 (-r), neg_neg]
private lemma e4Auto_eq_add_integral (e m B₀ B₁ E_x E_y s : ℝ) (z₀ : E4) :
    e4Auto e m B₀ B₁ E_x E_y s z₀ =
      z₀ + ∫ r in (0 : ℝ)..s, vTrue e m B₀ B₁ E_x E_y (e4Auto e m B₀ B₁ E_x E_y r z₀) := by
  have hnonneg {m' E_x' E_y' t : ℝ} (ht : 0 ≤ t) :
      e4Auto e m' B₀ B₁ E_x' E_y' t z₀ =
        z₀ + ∫ r in (0 : ℝ)..t, vTrue e m' B₀ B₁ E_x' E_y' (e4Auto e m' B₀ B₁ E_x' E_y' r z₀) := by
    let hv := isIncompressible_vTrunc e m' B₀ B₁ E_x' E_y' (fwdRadius e m' E_x' E_y' t z₀) ht
    have heq : ∀ r ∈ Icc 0 t,
        e4Auto e m' B₀ B₁ E_x' E_y' r z₀ = hv.toCaratheodory.forwardSol z₀ r := fun r hr ↦ by
      simp only [e4Auto, hr.1, ↓reduceDIte]; exact e4Fwd_eq_forwardSol_on_Icc ht (lt_add_one _) hr
    rw [heq t ⟨ht, le_rfl⟩, (forwardSol_vTrunc_solves_vTrue ht
      (by simp [fwdRadius])).2 t ⟨ht, le_rfl⟩]; congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht] at hr; rw [heq r hr]
  by_cases hs : 0 ≤ s
  · exact hnonneg hs
  · have hn := hnonneg (m' := -m) (E_x' := -E_x) (E_y' := -E_y) (show 0 ≤ -s by linarith)
    simp_rw [← e4Auto_neg] at hn
    rwa [neg_neg, neg_time_integral_eq e m B₀ B₁ E_x E_y
      (fun u ↦ e4Auto e m B₀ B₁ E_x E_y u z₀) (-s), neg_neg] at hn
private lemma e4Auto_sub_eq_sub_integral (e m B₀ B₁ E_x E_y τ t₀ : ℝ) (z₀ : E4) :
    e4Auto e m B₀ B₁ E_x E_y (τ - t₀) z₀ =
      z₀ - ∫ s in τ..t₀, vTrue e m B₀ B₁ E_x E_y (e4Auto e m B₀ B₁ E_x E_y (s - t₀) z₀) := by
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun w ↦ vTrue e m B₀ B₁ E_x E_y (e4Auto e m B₀ B₁ E_x E_y w z₀)) t₀ (a := t₀) (b := τ)
  simp only [sub_self] at hcomp
  rw [e4Auto_eq_add_integral, ← hcomp, intervalIntegral.integral_symm τ t₀, ← sub_eq_add_neg]
private lemma eq_e4Auto_of_sub_integral {e m B₀ B₁ E_x E_y t₀ : ℝ} {z₀ : E4} {γ : ℝ → E4}
    (hγ : Continuous γ)
    (hsol : ∀ τ, γ τ = z₀ - ∫ s in τ..t₀, vTrue e m B₀ B₁ E_x E_y (γ s)) (τ : ℝ) :
    γ τ = e4Auto e m B₀ B₁ E_x E_y (τ - t₀) z₀ := by
  have hnonneg {m' E_x' E_y' s : ℝ} {ψ : ℝ → E4} (hs : 0 ≤ s) (hψ : Continuous ψ)
      (hψ_sol : ∀ r, ψ r = z₀ + ∫ u in (0 : ℝ)..r, vTrue e m' B₀ B₁ E_x' E_y' (ψ u)) :
      ψ s = e4Auto e m' B₀ B₁ E_x' E_y' s z₀ :=
    eqOn_of_forward_vTrue hs hψ.continuousOn
      (continuous_e4Auto continuous_id continuous_const).continuousOn
      (fun r _ ↦ hψ_sol r) (fun r _ ↦ e4Auto_eq_add_integral e m' B₀ B₁ E_x' E_y' r z₀) ⟨hs, le_rfl⟩
  let φ : ℝ → E4 := fun r ↦ γ (r + t₀)
  have hφ_cont : Continuous φ := hγ.comp (continuous_id.add continuous_const)
  have hφ_sol (r : ℝ) : φ r = z₀ + ∫ u in (0 : ℝ)..r, vTrue e m B₀ B₁ E_x E_y (φ u) := by
    have hc := intervalIntegral.integral_comp_add_right
      (fun w ↦ vTrue e m B₀ B₁ E_x E_y (γ w)) t₀ (a := (0 : ℝ)) (b := r)
    simp only [zero_add] at hc
    rw [hc, intervalIntegral.integral_symm (r + t₀) t₀, ← sub_eq_add_neg]; exact hsol (r + t₀)
  suffices φ (τ - t₀) = e4Auto e m B₀ B₁ E_x E_y (τ - t₀) z₀ by simpa [φ] using this
  by_cases hs : 0 ≤ τ - t₀
  · exact hnonneg hs hφ_cont hφ_sol
  · have hn := hnonneg (m' := -m) (E_x' := -E_x) (E_y' := -E_y) (ψ := fun u ↦ φ (-u))
      (show 0 ≤ -(τ - t₀) by linarith) (hφ_cont.comp continuous_neg)
      (fun r ↦ by rw [neg_time_integral_eq e m B₀ B₁ E_x E_y φ r]; exact hφ_sol (-r))
    simpa only [← e4Auto_neg, neg_neg] using hn
private lemma e4Auto_trans (e m B₀ B₁ E_x E_y t₂ t₁ t₀ : ℝ) (z₀ : E4) :
    e4Auto e m B₀ B₁ E_x E_y (t₂ - t₁) (e4Auto e m B₀ B₁ E_x E_y (t₁ - t₀) z₀) =
      e4Auto e m B₀ B₁ E_x E_y (t₂ - t₀) z₀ := by
  let γ : ℝ → E4 := fun s ↦ e4Auto e m B₀ B₁ E_x E_y (s - t₀) z₀
  have hγ_cont : Continuous γ := continuous_e4Auto (by fun_prop) continuous_const
  have hv_cont : Continuous (fun s ↦ vTrue e m B₀ B₁ E_x E_y (γ s)) :=
    (continuous_vTrue e m B₀ B₁ E_x E_y).comp hγ_cont
  have hsol : ∀ τ, γ τ = γ t₁ - ∫ s in τ..t₁, vTrue e m B₀ B₁ E_x E_y (γ s) := fun τ ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hv_cont.intervalIntegrable (μ := volume) τ t₁)
      (hv_cont.intervalIntegrable (μ := volume) t₁ t₀)
    dsimp only [γ] at hadj ⊢
    rw [e4Auto_sub_eq_sub_integral e m B₀ B₁ E_x E_y τ t₀ z₀,
      e4Auto_sub_eq_sub_integral e m B₀ B₁ E_x E_y t₁ t₀ z₀, ← hadj]
    abel
  exact (eq_e4Auto_of_sub_integral hγ_cont hsol t₂).symm
private lemma measurePreserving_e4Auto (e m B₀ B₁ E_x E_y s : ℝ) :
    MeasurePreserving (e4Auto e m B₀ B₁ E_x E_y s) volume volume := by
  have hfwd {m' E_x' E_y' δ : ℝ} (hδ : 0 ≤ δ) :
      MeasurePreserving (e4Fwd e m' B₀ B₁ E_x' E_y' δ hδ) volume volume := by
    let f := e4Fwd e m' B₀ B₁ E_x' E_y' δ hδ
    have hf_eq : f = e4Auto e m' B₀ B₁ E_x' E_y' δ := by funext z; simp [f, e4Auto, hδ]
    have hcont : Continuous f := hf_eq ▸ continuous_e4Auto continuous_const continuous_id
    have hsurj : Function.Surjective f := Function.RightInverse.surjective
      (g := e4Auto e m' B₀ B₁ E_x' E_y' (-δ)) fun z ↦ by
        simpa only [hf_eq, sub_neg_eq_add, zero_add, sub_self, sub_zero, e4Auto_zero] using
          e4Auto_trans e m' B₀ B₁ E_x' E_y' 0 (-δ) 0 z
    refine ⟨hcont.measurable, Measure.ext fun B hB ↦ ?_⟩
    rw [Measure.map_apply hcont.measurable hB]
    let A : ℕ → Set E4 := fun n ↦ f ⁻¹' B ∩ Metric.closedBall (0 : E4) (n : ℝ)
    have hmono : Monotone A := fun _ _ h ↦
      inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h))
    have hunion : (⋃ n : ℕ, A n) = f ⁻¹' B := subset_antisymm
      (iUnion_subset fun _ ↦ inter_subset_left) fun z hz ↦
      mem_iUnion.mpr ⟨⌈‖z‖⌉₊, hz, by simp [Nat.le_ceil]⟩
    have hvol (n : ℕ) : volume (f '' A n) = volume (A n) := by
      let R := ((n : ℝ) + 1) * Real.exp (lorentzGrowth e m' E_x' E_y' * δ) + 1
      let hv := isIncompressible_vTrunc e m' B₀ B₁ E_x' E_y' R hδ
      have hΦ : ∀ z ∈ A n, f z = hv.flowEquiv (right_mem_Icc.mpr hδ) z := fun z hz ↦ by
        have hzn : ‖z‖ ≤ (n : ℝ) := by simpa [Metric.mem_closedBall] using hz.2
        rw [hv.flowEquiv_apply]
        exact e4Fwd_eq_forwardSol_on_Icc hδ ((mul_le_mul_of_nonneg_right (by linarith)
          (Real.exp_nonneg _)).trans_lt (lt_add_one _)) (right_mem_Icc.mpr hδ)
      rw [image_congr hΦ, Equiv.image_eq_preimage_symm,
        (hv.measurePreserving_flowEquiv_symm (right_mem_Icc.mpr hδ)).measure_preimage
          ((hcont.measurable hB).inter measurableSet_closedBall).nullMeasurableSet]
    rw [← hunion, hmono.measure_iUnion]; simp_rw [← hvol]
    rw [← (Monotone.measure_iUnion fun _ _ h ↦ image_mono (hmono h)),
      ← image_iUnion, hunion, hsurj.image_preimage]
  by_cases hs : 0 ≤ s
  · simpa only [show e4Auto e m B₀ B₁ E_x E_y s = e4Fwd e m B₀ B₁ E_x E_y s hs from
      funext fun _ ↦ by simp [e4Auto, hs]] using hfwd hs
  · have hns : 0 ≤ -s := by linarith
    simpa only [show e4Auto e m B₀ B₁ E_x E_y s = e4Fwd e (-m) B₀ B₁ (-E_x) (-E_y) (-s) hns from
      funext fun _ ↦ by simp [e4Auto, hs]] using hfwd hns
private lemma isBackward_lorentz_iff_e4 {e m B₀ B₁ E_x E_y t : ℝ} {p x : Fin 2 → ℝ}
    {P X : ℝ → (Fin 2 → ℝ)} (hP : Continuous P) (hX : Continuous X) :
    IsBackwardNewtonianTrajectory m (linearLorentzForce2D e m B₀ B₁ E_x E_y) p x t P X ↔
      ∀ s, phaseToE4 (P s, X s) = phaseToE4 (p, x) -
        ∫ r in s..t, vTrue e m B₀ B₁ E_x E_y (phaseToE4 (P r, X r)) := by
  rw [isBackwardNewtonianTrajectory_iff]
  have hv_int (s : ℝ) : IntervalIntegrable
      (fun r ↦ vTrue e m B₀ B₁ E_x E_y (phaseToE4 (P r, X r))) volume s t :=
    ((continuous_vTrue e m B₀ B₁ E_x E_y).comp
      (phaseToE4.continuous.comp (hP.prodMk hX))).intervalIntegrable (μ := volume) s t
  refine ⟨fun ⟨hX', hP'⟩ s ↦ ?_, fun h ↦ ?_⟩
  · ext k; simp only [PiLp.sub_apply]
    change phaseToE4 (P s, X s) k = phaseToE4 (p, x) k -
      (EuclideanSpace.proj (𝕜 := ℝ) k)
        (∫ r in s..t, vTrue e m B₀ B₁ E_x E_y (phaseToE4 (P r, X r)))
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) k).intervalIntegral_comp_comm (hv_int s)]
    fin_cases k
    · simpa [phaseToE4, vTrue, linearLorentzForce2D_zero] using hP' s 0
    · simpa [phaseToE4, vTrue, linearLorentzForce2D_one] using hP' s 1
    · simpa [phaseToE4, vTrue] using hX' s 0
    · simpa [phaseToE4, vTrue] using hX' s 1
  · have hk (s : ℝ) (k : Fin 4) : phaseToE4 (P s, X s) k = phaseToE4 (p, x) k -
        ∫ r in s..t, vTrue e m B₀ B₁ E_x E_y (phaseToE4 (P r, X r)) k := by
      have heq := congrArg (EuclideanSpace.proj (𝕜 := ℝ) k) (h s)
      rwa [map_sub, ← (EuclideanSpace.proj (𝕜 := ℝ) k).intervalIntegral_comp_comm (hv_int s)] at heq
    refine ⟨fun s i ↦ ?_, fun s i ↦ ?_⟩
    · fin_cases i
      · simpa [phaseToE4, vTrue] using hk s 2
      · simpa [phaseToE4, vTrue] using hk s 3
    · fin_cases i
      · simpa [phaseToE4, vTrue, linearLorentzForce2D_zero] using hk s 0
      · simpa [phaseToE4, vTrue, linearLorentzForce2D_one] using hk s 1

/-- Global Newtonian phase-space flow on `(Fin 2 → ℝ) × (Fin 2 → ℝ)` generated by the full 2D
linear-field Lorentz force `linearLorentzForce2D e m B₀ B₁ E_x E_y` (including `B₁ ≠ 0`). -/
noncomputable def linearLorentzPhaseFlow (e m B₀ B₁ E_x E_y : ℝ) :
    NewtonianPhaseFlow m (linearLorentzForce2D e m B₀ B₁ E_x E_y) where
  flow τ t z := phaseToE4.symm (e4Auto e m B₀ B₁ E_x E_y (τ - t) (phaseToE4 z))
  flow_self t z := by simp [e4Auto_zero]
  flow_trans t₂ t₁ t₀ z := by simp [e4Auto_trans]
  isBackward_flow t z := by
    have htr := phaseToE4.symm.continuous.comp
      (continuous_e4Auto (e := e) (m := m) (B₀ := B₀) (B₁ := B₁) (E_x := E_x) (E_y := E_y)
        (s := fun τ : ℝ ↦ τ - t) (z := fun _ ↦ phaseToE4 z) (by fun_prop) continuous_const)
    refine (isBackward_lorentz_iff_e4 (p := z.1) (x := z.2)
      (continuous_fst.comp htr) (continuous_snd.comp htr)).mpr fun s ↦ ?_
    simp only [Function.comp_apply, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
    exact e4Auto_sub_eq_sub_integral e m B₀ B₁ E_x E_y s t (phaseToE4 z)

/-- Joint continuity of `(τ, t, z) ↦ (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y).flow τ t z`. -/
theorem continuous_linearLorentzPhaseFlow_uncurry (e m B₀ B₁ E_x E_y : ℝ) :
    Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y).flow p.1 p.2.1 p.2.2) :=
  phaseToE4.symm.continuous.comp (continuous_e4Auto (by fun_prop) (by fun_prop))

/-- Time continuity of every trajectory generated by `linearLorentzPhaseFlow`. -/
theorem continuous_linearLorentzPhaseFlow_traj (e m B₀ B₁ E_x E_y t : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    Continuous (fun τ ↦ (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y).flow τ t z) :=
  phaseToE4.symm.continuous.comp (continuous_e4Auto (by fun_prop) continuous_const)

/-- Phase-space continuity of the evolution map `(linearLorentzPhaseFlow ...).flow τ t`. -/
theorem continuous_linearLorentzPhaseFlow_flow (e m B₀ B₁ E_x E_y τ t : ℝ) :
    Continuous ((linearLorentzPhaseFlow e m B₀ B₁ E_x E_y).flow τ t) :=
  phaseToE4.symm.continuous.comp (continuous_e4Auto continuous_const phaseToE4.continuous)

/-- Global uniqueness of continuous backward trajectories. -/
theorem eq_linearLorentzPhaseFlow_of_isBackwardNewtonianTrajectory {e m B₀ B₁ E_x E_y t : ℝ}
    {p x : Fin 2 → ℝ} {P X : ℝ → (Fin 2 → ℝ)} (hP : Continuous P) (hX : Continuous X)
    (htraj : IsBackwardNewtonianTrajectory m (linearLorentzForce2D e m B₀ B₁ E_x E_y) p x t P X)
    (τ : ℝ) : (P τ, X τ) = (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y).flow τ t (p, x) :=
  by simpa [linearLorentzPhaseFlow] using congrArg phaseToE4.symm (eq_e4Auto_of_sub_integral
      (phaseToE4.continuous.comp (hP.prodMk hX)) ((isBackward_lorentz_iff_e4 hP hX).mp htraj) τ)

/-- Global uniqueness of continuous forward Newtonian trajectories. -/
theorem eq_linearLorentzPhaseFlow_of_isForwardNewtonianTrajectory {e m B₀ B₁ E_x E_y t' : ℝ}
    {p' x' : Fin 2 → ℝ} {P' X' : ℝ → (Fin 2 → ℝ)} (hP : Continuous P') (hX : Continuous X')
    (htraj : IsForwardNewtonianTrajectory m (linearLorentzForce2D e m B₀ B₁ E_x E_y) p' x' t' P' X')
    (τ : ℝ) : (P' τ, X' τ) = (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y).flow τ t' (p', x') :=
  eq_linearLorentzPhaseFlow_of_isBackwardNewtonianTrajectory hP hX
    (isBackward_iff_isForward_same.mpr htraj) τ

/-- **Liouville's Theorem for 2D Linear Electromagnetic Fields** (Section 2.1, line 414):
`linearLorentzPhaseFlow` preserves 4D Lebesgue measure for all `(e, m, B₀, B₁, E_x, E_y)`. -/
theorem isVolumePreservingFlow_linearLorentzPhaseFlow (e m B₀ B₁ E_x E_y : ℝ) :
    IsVolumePreservingFlow (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) := by
  rw [isVolumePreservingFlow_iff]; intro t₁ t₀; exact measurePreserving_phaseToE4_symm.comp
    ((measurePreserving_e4Auto e m B₀ B₁ E_x E_y (t₁ - t₀)).comp measurePreserving_phaseToE4)

/-- Non-vacuity witness at unit parameters `(1, 1, 1, 1, 1, 1)` with `B₁ = 1 ≠ 0`. -/
theorem linearLorentzPhaseFlow_nondegenerate_witness :
    0 < wignerDampingGamma 1 1 1 1 1 1 ∧
      IsVolumePreservingFlow (linearLorentzPhaseFlow 1 1 1 1 1 1) :=
  ⟨by rw [wignerDampingGamma_def]; norm_num,
   isVolumePreservingFlow_linearLorentzPhaseFlow 1 1 1 1 1 1⟩

end Papers.arxiv_2310_08376
