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

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2306_03037.EnergyBounds

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Neumann-to-Dirichlet Operator, Compactness, Lipschitz Continuity, and Quasi-Solutions

Formalizes Section 4 and the exact quadratic line-search minimization in Section 6.2 of
Hasanov, Baysal, and Kawano (`arXiv:2306.03037v1`).

## Main declarations

* `Papers.arxiv_2306_03037.ForwardBeamSolver.tipDispH1L`: bounded linear tip trace operator
  `H¹₀(0, T) →L[ℝ] H¹(0, T)` mapping `g ↦ u(ℓ, ·; g)` with bound `√(C₃²)` for all `T > 0`.
* `Papers.arxiv_2306_03037.ForwardBeamSolver.neumannToDirichlet`: Neumann-to-Dirichlet
  input-output operator `Ψ : H¹₀(0, T) →L[ℝ] L²(0, T)`.
* `Papers.arxiv_2306_03037.ForwardBeamSolver.isCompactOperator_neumannToDirichlet`:
  Lemma 1, compactness of `Ψ` via Corollary 1 and Rellich–Kondrachov.
* `Papers.arxiv_2306_03037.ForwardBeamSolver.lipschitz_neumannToDirichlet` (and supplementary
  `T`-scaled estimate `lipschitz_neumannToDirichlet_scaled`): Lemma 2, Lipschitz continuity of
  `Ψ` with constant `L₀ = √(ℓ³ / 3) C₁` for all `T > 0`.
* `Papers.arxiv_2306_03037.ForwardBeamSolver.tikhonovFunctional`: Tikhonov least-squares
  functional `J(g) = (1 / 2) ‖u(ℓ, ·; g) - ν‖²_{L²(0, T)}`.
* `Papers.arxiv_2306_03037.ForwardBeamSolver.IsQuasiSolution` &
  `ForwardBeamSolver.exists_quasiSolution`: Theorem 2, existence of a quasi-solution in `𝒢`.
* `Papers.arxiv_2306_03037.ForwardBeamSolver.exact_lineSearch_minimizer`: Section 6.2 exact
  line-search step size `α_* = ‖∇J(g)‖² / ‖Ψ p‖²` minimizing `α ↦ J(g + α p)`.

## Source correspondence

* `AH-OB-AK-AFM2023.tex` (`arXiv:2306.03037v1`):
  * Equations `\label{1-5}`–`\label{1-8}` (Section 2): `neumannToDirichlet`,
    `tikhonovFunctional`, `IsQuasiSolution`.
  * Lemma 1 (`\label{Lemma-1}`, Section 4): `isCompactOperator_neumannToDirichlet`.
  * Lemma 2 (`\label{Lemma-2}`, Section 4): `lipschitz_neumannToDirichlet`
    (and supplementary `T`-scaled estimate `lipschitz_neumannToDirichlet_scaled`).
  * Theorem 2 (`\label{Theorem-2}`, Section 4): `exists_quasiSolution`.
  * Section 6.2 (lines 473–477): `tikhonovFunctional_add_smul`, `exact_lineSearch_minimizer`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_03037

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Real Topology

/-! ### 1. Neumann-to-Dirichlet Operator, Lemma 1, and Lemma 2 -/

section NeumannToDirichlet

private lemma deriv_norm_sq_le_h1_norm_sq {T : ℝ} {hT : 0 < T} (g : H1ZeroTime T hT) :
    ∫ τ in (0 : ℝ)..T, g.deriv τ ^ 2 ≤ ‖g‖ ^ 2 := by
  have hnorm := TauCeti.W1p.norm_sq_eq_intervalIntegral_intervalRepresentativeL hT (g : H1Time T)
  have hint1 : IntervalIntegrable
      (fun τ : ℝ ↦ g.eval (projIcc 0 T hT.le τ) ^ 2) volume 0 T :=
    (((TauCeti.W1p.intervalRepresentativeL (p := 2) hT (g : H1Time T)).continuous.comp
      continuous_projIcc).pow 2).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun τ : ℝ ↦ g.deriv τ ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    have h : Integrable (fun τ ↦ ‖g.deriv τ‖ ^ 2) (volume.restrict (Ioo 0 T)) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp g.deriv).aestronglyMeasurable).1
        (Lp.memLp g.deriv)
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h
  have hadd := intervalIntegral.integral_add hint1 hint2
  have hnn : 0 ≤ ∫ τ in (0 : ℝ)..T, g.eval (projIcc 0 T hT.le τ) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  change ‖g‖ ^ 2 =
    ∫ τ in (0 : ℝ)..T, g.eval (projIcc 0 T hT.le τ) ^ 2 + g.deriv τ ^ 2 at hnorm
  linarith

/-- Bounded linear tip trace operator `H¹₀(0, T) →L[ℝ] H¹(0, T)` sending a causal shear force
`g` to the tip deflection trajectory `u(ℓ, ·; g)` with bound `√(C₃²)` for all `T > 0`. -/
def ForwardBeamSolver.tipDispH1L {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) :
    H1ZeroTime beam.T beam.hT →L[ℝ] H1Time beam.T :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ((solver.solve g).tipDisp : H1Time beam.T)
      map_add' := fun g₁ g₂ ↦ by
        rw [solver.tipDisp_add g₁ g₂, Submodule.coe_add]
      map_smul' := fun c g ↦ by
        rw [solver.tipDisp_smul c g, Submodule.coe_smul, RingHom.id_apply] }
    (Real.sqrt beam.constC3Sq)
    (fun g ↦ by
      have hC3_nn : 0 ≤ beam.constC3Sq := beam.constC3Sq_pos.le
      have hb := (solver.solve g).corollary1_tipDisp_H1_bound
      have hg := deriv_norm_sq_le_h1_norm_sq g
      have hsq : ‖((solver.solve g).tipDisp : H1Time beam.T)‖ ^ 2 ≤
          (Real.sqrt beam.constC3Sq * ‖g‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC3_nn]
        exact hb.trans (mul_le_mul_of_nonneg_left hg hC3_nn)
      change ‖((solver.solve g).tipDisp : H1Time beam.T)‖ ≤ Real.sqrt beam.constC3Sq * ‖g‖
      nlinarith [norm_nonneg ((solver.solve g).tipDisp : H1Time beam.T),
        mul_nonneg (Real.sqrt_nonneg beam.constC3Sq) (norm_nonneg g)])

@[simp]
theorem ForwardBeamSolver.tipDispH1L_apply {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (g : H1ZeroTime beam.T beam.hT) :
    solver.tipDispH1L g = ((solver.solve g).tipDisp : H1Time beam.T) :=
  rfl

/-- The Neumann-to-Dirichlet input-output operator `Ψ : H¹₀(0, T) →L[ℝ] L²(0, T)`,
mapping a causal shear force `g` to the tip displacement `u(ℓ, ·; g)` in `L²(0, T)`. -/
def ForwardBeamSolver.neumannToDirichlet {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) :
    H1ZeroTime beam.T beam.hT →L[ℝ] L2Time beam.T :=
  (TauCeti.W1p.valueL (mu := volume) (Omega := ⟨Ioo 0 beam.T, isOpen_Ioo⟩) (p := 2)).comp
    solver.tipDispH1L

@[simp]
theorem ForwardBeamSolver.neumannToDirichlet_apply {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (g : H1ZeroTime beam.T beam.hT) :
    solver.neumannToDirichlet g =
      TauCeti.W1p.value ((solver.solve g).tipDisp : H1Time beam.T) := by
  rw [neumannToDirichlet, ContinuousLinearMap.comp_apply, tipDispH1L_apply,
    TauCeti.W1p.valueL_apply]

theorem ForwardBeamSolver.norm_sq_neumannToDirichlet {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (g : H1ZeroTime beam.T beam.hT) :
    ‖solver.neumannToDirichlet g‖ ^ 2 =
      ∫ t in (0 : ℝ)..beam.T,
        (solver.solve g).tipDisp.eval (projIcc 0 beam.T beam.hT.le t) ^ 2 := by
  let w : H1ZeroTime beam.T beam.hT := (solver.solve g).tipDisp
  have h1 := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w : H1Time beam.T)
  have h2 := TauCeti.W1p.norm_sq_eq_intervalIntegral_intervalRepresentativeL beam.hT
    (w : H1Time beam.T)
  have h3 := TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (w : H1Time beam.T)
  simp only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] at h3
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le beam.hT.le] at h3
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ w.eval (projIcc 0 beam.T beam.hT.le t) ^ 2) volume 0 beam.T :=
    (((TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT (w : H1Time beam.T)).continuous.comp
      continuous_projIcc).pow 2).intervalIntegrable 0 beam.T
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ w.deriv t ^ 2) volume 0 beam.T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le beam.hT.le]
    have h : Integrable (fun t ↦ ‖w.deriv t‖ ^ 2) (volume.restrict (Ioo 0 beam.T)) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp w.deriv).aestronglyMeasurable).1
        (Lp.memLp w.deriv)
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h
  have hadd := intervalIntegral.integral_add hint1 hint2
  rw [solver.neumannToDirichlet_apply]
  change ‖TauCeti.W1p.value (w : H1Time beam.T)‖ ^ 2 = _
  change ‖(w : H1Time beam.T)‖ ^ 2 =
    ∫ t in (0 : ℝ)..beam.T, w.eval (projIcc 0 beam.T beam.hT.le t) ^ 2 + w.deriv t ^ 2 at h2
  change ∫ t in (0 : ℝ)..beam.T, w.deriv t ^ 2 =
    ‖TauCeti.W1p.gradient (w : H1Time beam.T)‖ ^ 2 at h3
  linarith

/-- **Lemma 1** (`\label{Lemma-1}`, Section 4):
Under the basic conditions, the Neumann-to-Dirichlet operator
`Ψ : H¹₀(0, T) →L[ℝ] L²(0, T)` is a linear compact operator. -/
theorem ForwardBeamSolver.isCompactOperator_neumannToDirichlet {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) :
    IsCompactOperator solver.neumannToDirichlet :=
  (TauCeti.W1p.isCompactOperator_valueL_interval (by norm_num) beam.hT).comp_clm
    solver.tipDispH1L

/-- Supplementary `T`-scaled Lipschitz continuity estimate for `Ψ` (valid for all `T > 0`,
and sharper than `lipschitz_neumannToDirichlet` for `T < 1`):
`‖Ψ g₁ - Ψ g₂‖_{L²(0, T)} ≤ √T L₀ ‖g₁' - g₂'‖_{L²(0, T)}`. -/
theorem ForwardBeamSolver.lipschitz_neumannToDirichlet_scaled {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (g₁ g₂ : H1ZeroTime beam.T beam.hT) :
    ‖solver.neumannToDirichlet g₁ - solver.neumannToDirichlet g₂‖ ≤
      Real.sqrt beam.T * beam.lipschitzConstL0 * ‖(g₁ - g₂).deriv‖ := by
  let δg : H1ZeroTime beam.T beam.hT := g₁ - g₂
  rw [← map_sub]
  have hnorm_sq := solver.norm_sq_neumannToDirichlet δg
  have hcor := (solver.solve δg).corollary1_tipDisp_L2_bound_scaled
  have hgrad := TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (δg : H1Time beam.T)
  simp only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] at hgrad
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le beam.hT.le] at hgrad
  change ∫ τ in (0 : ℝ)..beam.T, δg.deriv τ ^ 2 = ‖δg.deriv‖ ^ 2 at hgrad
  have hT := beam.hT
  have hL0 := beam.lipschitzConstL0_pos
  have hL0_sq : beam.lipschitzConstL0 ^ 2 = (beam.ℓ ^ 3 / 3) * beam.constC1Sq :=
    beam.lipschitzConstL0_sq
  have hsq : ‖solver.neumannToDirichlet δg‖ ^ 2 ≤
      (Real.sqrt beam.T * beam.lipschitzConstL0 * ‖δg.deriv‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, mul_pow, Real.sq_sqrt hT.le, hL0_sq, ← hgrad]
    linarith [show beam.T * ((beam.ℓ ^ 3 / 3) * beam.constC1Sq *
        ∫ τ in (0 : ℝ)..beam.T, δg.deriv τ ^ 2) =
      beam.T * ((beam.ℓ ^ 3 / 3) * beam.constC1Sq) *
        ∫ τ in (0 : ℝ)..beam.T, δg.deriv τ ^ 2 by ring]
  nlinarith [norm_nonneg (solver.neumannToDirichlet δg),
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg beam.T) hL0.le) (norm_nonneg δg.deriv)]

/-- **Lemma 2** (`\label{Lemma-2}`, Section 4):
Under the basic conditions, for all `T > 0`, the Neumann-to-Dirichlet operator
is Lipschitz continuous with constant `L₀ = √(ℓ³ / 3) C₁ > 0`:
`‖Ψ g₁ - Ψ g₂‖_{L²(0, T)} ≤ L₀ ‖g₁' - g₂'‖_{L²(0, T)}`. -/
theorem ForwardBeamSolver.lipschitz_neumannToDirichlet {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V)
    (g₁ g₂ : H1ZeroTime beam.T beam.hT) :
    ‖solver.neumannToDirichlet g₁ - solver.neumannToDirichlet g₂‖ ≤
      beam.lipschitzConstL0 * ‖(g₁ - g₂).deriv‖ := by
  let δg : H1ZeroTime beam.T beam.hT := g₁ - g₂
  rw [← map_sub]
  have hnorm_sq := solver.norm_sq_neumannToDirichlet δg
  have hcor := (solver.solve δg).corollary1_tipDisp_L2_bound
  have hgrad := TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (δg : H1Time beam.T)
  simp only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] at hgrad
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le beam.hT.le] at hgrad
  change ∫ τ in (0 : ℝ)..beam.T, δg.deriv τ ^ 2 = ‖δg.deriv‖ ^ 2 at hgrad
  have hL0 := beam.lipschitzConstL0_pos
  have hL0_sq : beam.lipschitzConstL0 ^ 2 = (beam.ℓ ^ 3 / 3) * beam.constC1Sq :=
    beam.lipschitzConstL0_sq
  have hsq : ‖solver.neumannToDirichlet δg‖ ^ 2 ≤
      (beam.lipschitzConstL0 * ‖δg.deriv‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, hL0_sq, ← hgrad]
    exact hcor
  nlinarith [norm_nonneg (solver.neumannToDirichlet δg),
    mul_nonneg hL0.le (norm_nonneg δg.deriv)]

end NeumannToDirichlet

/-! ### 2. Tikhonov Functional, Quasi-Solutions, and Theorem 2 -/

section QuasiSolutions

/-- The Tikhonov least-squares functional (`\label{1-7}`, Section 2):
`J(g) := (1 / 2) ‖u(ℓ, ·; g) - ν‖²_{L²(0, T)}` for `g ∈ H¹₀(0, T)` and `ν ∈ L²(0, T)`. -/
def ForwardBeamSolver.tikhonovFunctional {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (ν : L2Time beam.T)
    (g : H1ZeroTime beam.T beam.hT) : ℝ :=
  (1 / 2 : ℝ) * ‖solver.neumannToDirichlet g - ν‖ ^ 2

theorem ForwardBeamSolver.tikhonovFunctional_nonneg {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (ν : L2Time beam.T)
    (g : H1ZeroTime beam.T beam.hT) :
    0 ≤ solver.tikhonovFunctional ν g := by
  unfold ForwardBeamSolver.tikhonovFunctional
  positivity

theorem ForwardBeamSolver.continuous_tikhonovFunctional {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (ν : L2Time beam.T) :
    Continuous (solver.tikhonovFunctional ν) := by
  unfold ForwardBeamSolver.tikhonovFunctional
  exact continuous_const.mul
    ((solver.neumannToDirichlet.continuous.sub continuous_const).norm.pow 2)

/-- Quasi-solution predicate (`\label{1-8}`, Section 2): `g ∈ 𝒢` minimizes `J` over the
admissible set `𝒢 = {g ∈ H¹₀(0, T) : ‖g‖_{H¹(0, T)} ≤ C_g}`. -/
def ForwardBeamSolver.IsQuasiSolution {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (ν : L2Time beam.T) (Cg : ℝ)
    (g : H1ZeroTime beam.T beam.hT) : Prop :=
  g ∈ admissibleForces beam.T beam.hT Cg ∧
    ∀ g_tilde ∈ admissibleForces beam.T beam.hT Cg,
      solver.tikhonovFunctional ν g ≤ solver.tikhonovFunctional ν g_tilde

private lemma convex_admissibleForces {T : ℝ} {hT : 0 < T} (Cg : ℝ) :
    Convex ℝ (admissibleForces T hT Cg) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  rw [mem_admissibleForces_iff] at hg₁ hg₂ ⊢
  calc
    ‖a • g₁ + b • g₂‖ ≤ ‖a • g₁‖ + ‖b • g₂‖ := norm_add_le _ _
    _ = a * ‖g₁‖ + b * ‖g₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * Cg + b * Cg := by gcongr
    _ = Cg := by linear_combination Cg * hab

private lemma isClosed_admissibleForces {T : ℝ} {hT : 0 < T} (Cg : ℝ) :
    IsClosed (admissibleForces T hT Cg) := by
  have heq : admissibleForces T hT Cg = Metric.closedBall (0 : H1ZeroTime T hT) Cg := by
    ext g
    simp [mem_admissibleForces_iff, dist_zero_right]
  rw [heq]
  exact Metric.isClosed_closedBall

private instance instCompleteSpaceH1ZeroTime {T : ℝ} {hT : 0 < T} :
    CompleteSpace (H1ZeroTime T hT) := by
  have hclosed : IsClosed (h1ZeroTimeSubmodule hT : Set (H1Time T)) :=
    isClosed_singleton.preimage (intervalEvalL hT ⟨0, left_mem_Icc.2 hT.le⟩).continuous
  exact hclosed.completeSpace_coe

private lemma isClosed_image_bounded_convex_hilbert {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (T : H →L[ℝ] Y) {G : Set H} (hG_conv : Convex ℝ G) (hG_closed : IsClosed G)
    {Cg : ℝ} (hG_bdd : ∀ g ∈ G, ‖g‖ ≤ Cg) :
    IsClosed (T '' G) := by
  let S_dual : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' (InnerProductSpace.toDual ℝ H '' G)
  have hS_sub : S_dual ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) Cg := by
    intro φ hφ
    rcases hφ with ⟨g, hg, hEq⟩
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, ← hEq,
      LinearIsometryEquiv.norm_map]
    exact hG_bdd g hg
  have hS_closed : IsClosed S_dual := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro φ hφ
    let x : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ)
    have hx_not_mem : x ∉ G := by
      intro hxG
      apply hφ
      exact ⟨x, hxG, by simp [x]⟩
    obtain ⟨f, u, hfG, hfx⟩ := geometric_hahn_banach_closed_point hG_conv hG_closed hx_not_mem
    let y : H := (InnerProductSpace.toDual ℝ H).symm f
    have hfy : ∀ z : H, f z = InnerProductSpace.toDual ℝ H z y := by
      intro z
      have h1 : ⟪y, z⟫_ℝ = f z := InnerProductSpace.toDual_symm_apply
      have h2 : InnerProductSpace.toDual ℝ H z y = ⟪z, y⟫_ℝ :=
        InnerProductSpace.toDual_apply_apply
      rw [← h1, real_inner_comm]
      exact h2.symm
    have heval_cont : Continuous fun ψ : WeakDual ℝ H ↦ ψ y :=
      WeakBilin.eval_continuous (topDualPairing ℝ H) y
    refine Filter.mem_of_superset
      ((heval_cont.isOpen_preimage (Ioi u) isOpen_Ioi).mem_nhds ?_) ?_
    · change u < WeakDual.toStrongDual φ y
      have hφx : WeakDual.toStrongDual φ = InnerProductSpace.toDual ℝ H x := by simp [x]
      rw [hφx, ← hfy x]
      exact hfx
    · intro ψ hψ hψS
      rcases hψS with ⟨g, hgG, hEq⟩
      have hlt := hfG g hgG
      have hψy : WeakDual.toStrongDual ψ y = InnerProductSpace.toDual ℝ H g y := by
        rw [hEq]
      rw [hfy g, ← hψy] at hlt
      exact not_lt.2 hlt.le hψ
  have hS_compact : IsCompact S_dual :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) Cg).of_isClosed_subset hS_closed hS_sub
  let Φ_dual : WeakDual ℝ H → WeakDual ℝ Y :=
    fun φ ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℝ Y
      (T ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ))))
  have hΦ_cont : Continuous Φ_dual := by
    refine WeakDual.continuous_of_continuous_eval_re fun w ↦ ?_
    have heq : (fun φ : WeakDual ℝ H ↦ RCLike.re (Φ_dual φ w)) =
        fun φ : WeakDual ℝ H ↦ φ (T.adjoint w) := by
      ext φ
      simp only [RCLike.re_to_real, Φ_dual]
      change InnerProductSpace.toDual ℝ Y
          (T ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ))) w =
        WeakDual.toStrongDual φ (T.adjoint w)
      rw [InnerProductSpace.toDual_apply_apply, ← ContinuousLinearMap.adjoint_inner_right,
        InnerProductSpace.toDual_symm_apply]
    rw [heq]
    exact WeakBilin.eval_continuous (topDualPairing ℝ H) (T.adjoint w)
  have hIm_compact : IsCompact (Φ_dual '' S_dual) := hS_compact.image hΦ_cont
  have hToWeak_cont : Continuous
      (fun v : Y ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℝ Y v)) := by
    refine WeakDual.continuous_of_continuous_eval_re fun w ↦ ?_
    have heq : (fun v : Y ↦
        RCLike.re (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ Y v) w)) =
        fun v : Y ↦ ⟪v, w⟫_ℝ := by
      ext v
      simp only [RCLike.re_to_real]
      exact InnerProductSpace.toDual_apply_apply
    rw [heq]
    exact Continuous.inner continuous_id continuous_const
  have hpre : T '' G =
      (fun v : Y ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℝ Y v)) ⁻¹'
        (Φ_dual '' S_dual) := by
    ext v
    constructor
    · rintro ⟨g, hgG, rfl⟩
      refine ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H g), ⟨g, hgG, rfl⟩, ?_⟩
      have h1 : (InnerProductSpace.toDual ℝ H).symm
          (WeakDual.toStrongDual (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H g))) = g :=
        (InnerProductSpace.toDual ℝ H).symm_apply_apply g
      dsimp only [Φ_dual]
      rw [h1]
    · rintro ⟨φ, ⟨g, hgG, hEq⟩, hv⟩
      refine ⟨g, hgG, ?_⟩
      have hφ_eq : (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ) = g := by
        rw [← hEq]
        simp
      apply (InnerProductSpace.toDual ℝ Y).injective
      apply StrongDual.toWeakDual.injective
      dsimp only [Φ_dual] at hv
      rw [hφ_eq] at hv
      exact hv
  rw [hpre]
  exact hIm_compact.isClosed.preimage hToWeak_cont

private lemma exists_minimizer_norm_sub_sq_image_of_closed_convex {H Y : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (T : H →L[ℝ] Y) {G : Set H} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_closed : IsClosed G) {Cg : ℝ} (hG_bdd : ∀ g ∈ G, ‖g‖ ≤ Cg) (ν : Y) :
    ∃ g ∈ G, ∀ g_tilde ∈ G,
      (1 / 2 : ℝ) * ‖T g - ν‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖T g_tilde - ν‖ ^ 2 := by
  let K : Set Y := T '' G
  have hKne : K.Nonempty := hG_ne.image T
  have hKclosed : IsClosed K :=
    isClosed_image_bounded_convex_hilbert T hG_conv hG_closed hG_bdd
  have hKconv : Convex ℝ K := hG_conv.linear_image T.toLinearMap
  obtain ⟨v, hvK, hvmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hKne hKclosed.isComplete hKconv ν
  rcases hvK with ⟨g, hgG, rfl⟩
  refine ⟨g, hgG, fun g_tilde hg_tilde ↦ ?_⟩
  have hle : ‖ν - T g‖ ≤ ‖ν - T g_tilde‖ := by
    rw [hvmin]
    exact ciInf_le (f := fun w : K ↦ ‖ν - w.1‖)
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨T g_tilde, g_tilde, hg_tilde, rfl⟩
  rw [norm_sub_rev ν, norm_sub_rev ν] at hle
  nlinarith [norm_nonneg (T g - ν), norm_nonneg (T g_tilde - ν)]

/-- **Theorem 2** (`\label{Theorem-2}`, Section 4):
Under the basic conditions, for every measured output `ν ∈ L²(0, T)` and
radius `C_g ≥ 0`, there exists a quasi-solution `g ∈ 𝒢` of the inverse
problem–. -/
theorem ForwardBeamSolver.exists_quasiSolution {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (ν : L2Time beam.T) {Cg : ℝ} (hCg : 0 ≤ Cg) :
    ∃ g : H1ZeroTime beam.T beam.hT, solver.IsQuasiSolution ν Cg g :=
  exists_minimizer_norm_sub_sq_image_of_closed_convex solver.neumannToDirichlet
    ⟨0, zero_mem_admissibleForces hCg⟩ (convex_admissibleForces Cg)
    (isClosed_admissibleForces Cg) (fun _ hg ↦ mem_admissibleForces_iff.1 hg) ν

end QuasiSolutions

/-! ### 3. Exact Quadratic Line-Search Minimization (Section 6.2) -/

section LineSearch

/-- Exact quadratic expansion of the Tikhonov functional along a search direction `p`
(Section 6.2, lines 473–477):
`J(g + α p) = J(g) + α ⟪Ψ g - ν, Ψ p⟫_{L²(0, T)} + (1 / 2) α² ‖Ψ p‖²_{L²(0, T)}`. -/
theorem ForwardBeamSolver.tikhonovFunctional_add_smul {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (ν : L2Time beam.T)
    (g p : H1ZeroTime beam.T beam.hT) (α : ℝ) :
    solver.tikhonovFunctional ν (g + α • p) =
      solver.tikhonovFunctional ν g +
        α * ⟪solver.neumannToDirichlet g - ν, solver.neumannToDirichlet p⟫_ℝ +
        (1 / 2 : ℝ) * α ^ 2 * ‖solver.neumannToDirichlet p‖ ^ 2 := by
  unfold ForwardBeamSolver.tikhonovFunctional
  rw [map_add, map_smul, add_sub_right_comm, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_right]
  ring

/-- Exact optimal line-search step size `α_* = ‖∇J(g)‖² / ‖Ψ p‖²` in the Conjugate Gradient
Algorithm (Section 6.2, line 477), minimizing `α ↦ J(g + α p)` over all `α ∈ ℝ` whenever
`⟪Ψ g - ν, Ψ p⟫ = -‖∇J(g)‖²` and `Ψ p ≠ 0`. -/
theorem ForwardBeamSolver.exact_lineSearch_minimizer {beam : CantileverBeam}
    {V : Submodule ℝ (V2Beam beam.ℓ beam.hℓ)}
    (solver : ForwardBeamSolver beam V) (ν : L2Time beam.T)
    (g p : H1ZeroTime beam.T beam.hT) {gradNormSq : ℝ}
    (hdesc : ⟪solver.neumannToDirichlet g - ν, solver.neumannToDirichlet p⟫_ℝ = -gradNormSq)
    (hp : solver.neumannToDirichlet p ≠ 0) (α : ℝ) :
    solver.tikhonovFunctional ν (g + (gradNormSq / ‖solver.neumannToDirichlet p‖ ^ 2) • p) ≤
      solver.tikhonovFunctional ν (g + α • p) := by
  let α_star : ℝ := gradNormSq / ‖solver.neumannToDirichlet p‖ ^ 2
  have h1 := solver.tikhonovFunctional_add_smul ν g p α_star
  have h2 := solver.tikhonovFunctional_add_smul ν g p α
  rw [hdesc] at h1 h2
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖solver.neumannToDirichlet p‖ ^ 2 * (α - α_star) ^ 2 := by
    positivity
  have hdiff : (α * -gradNormSq + (1 / 2 : ℝ) * α ^ 2 * ‖solver.neumannToDirichlet p‖ ^ 2) -
      (α_star * -gradNormSq + (1 / 2 : ℝ) * α_star ^ 2 * ‖solver.neumannToDirichlet p‖ ^ 2) =
      (1 / 2 : ℝ) * ‖solver.neumannToDirichlet p‖ ^ 2 * (α - α_star) ^ 2 := by
    dsimp only [α_star]
    field_simp
    ring
  linarith

end LineSearch

end Papers.arxiv_2306_03037
