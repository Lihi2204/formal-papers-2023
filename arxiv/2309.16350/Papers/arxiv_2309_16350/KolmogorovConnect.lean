module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.GalileanGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Non-Homogeneous Kolmogorov Drift, Commutator, and Connecting Trajectory

Formalization of Section 5 (Eqs. (77)–(94) and Lemma `17`) of
Manfredini–Pagliarani–Polidoro (`arXiv:2309.16350v2`):
1. Block Kolmogorov drift `BlockDrift`, rank-$d$ non-degeneracy `BlockDrift.NonDegenerate`,
   continuous linear inverse `BlockDrift.invB₁₂`, and `galileanBlockDrift` / `langevinBlockDrift`.
2. Non-homogeneous Hörmander commutator `commutator_YB_ZB` (`eq:commutator2`).
3. Six-step trajectory `trajZ₂`–`trajZ₆`, remainder series `remainderSeries`, closed-form
   expansion `z₆_eq`, and velocity-corrected connecting map `connectMap`.
4. Counterexample `erratum_lem_connect_counterexample` to the printed bound in Lemma `17`
   (`lem:connect`) and sharp repaired existence theorem `exists_connectMap_eq`.

All declarations live in `Papers.arxiv_2309_16350` and depend only on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Phase (d : ℕ) := Vec d × Vec d
private abbrev PhaseProd (d : ℕ) := ℝ × Phase d

/-! ### 1. Block Kolmogorov Drift and Rank-$d$ Non-Degeneracy -/

/-- A $(2d \times 2d)$ real block drift operator
$B = \begin{pmatrix} B_{11} & B_{12} \\ B_{21} & B_{22} \end{pmatrix}$ on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
@[ext] structure BlockDrift (d : ℕ) where
  /-- Upper-left $(d \times d)$ spatial drift block $B_{11}$. -/
  B₁₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  /-- Upper-right $(d \times d)$ non-degenerate coupling block $B_{12}$. -/
  B₁₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  /-- Lower-left $(d \times d)$ spatial-to-velocity block $B_{21}$. -/
  B₂₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  /-- Lower-right $(d \times d)$ velocity drift block $B_{22}$. -/
  B₂₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)

namespace BlockDrift
variable {d : ℕ}

/-- Assembled continuous linear drift operator `B.toCLM` on $\mathbb{R}^d \times \mathbb{R}^d$. -/
@[expose] def toCLM (B : BlockDrift d) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (B.B₁₁.comp (ContinuousLinearMap.fst ℝ _ _) + B.B₁₂.comp (ContinuousLinearMap.snd ℝ _ _)).prod
    (B.B₂₁.comp (ContinuousLinearMap.fst ℝ _ _) + B.B₂₂.comp (ContinuousLinearMap.snd ℝ _ _))

theorem toCLM_def (B : BlockDrift d) : B.toCLM =
    (B.B₁₁.comp (ContinuousLinearMap.fst ℝ _ _) + B.B₁₂.comp (ContinuousLinearMap.snd ℝ _ _)).prod
      (B.B₂₁.comp (ContinuousLinearMap.fst ℝ _ _) +
        B.B₂₂.comp (ContinuousLinearMap.snd ℝ _ _)) := rfl

@[simp] theorem toCLM_apply (B : BlockDrift d)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    B.toCLM p = (B.B₁₁ p.1 + B.B₁₂ p.2, B.B₂₁ p.1 + B.B₂₂ p.2) := rfl

/-- Hörmander rank-$d$ non-degeneracy condition $\mathrm{rank}(B_{12}) = d$. -/
@[expose] def NonDegenerate (B : BlockDrift d) : Prop :=
  Module.finrank ℝ (LinearMap.range B.B₁₂.toLinearMap) = d

theorem nonDegenerate_def (B : BlockDrift d) :
    B.NonDegenerate ↔ Module.finrank ℝ (LinearMap.range B.B₁₂.toLinearMap) = d := Iff.rfl

private theorem NonDegenerate.range_eq_top {B : BlockDrift d} (hB : B.NonDegenerate) :
    LinearMap.range B.B₁₂.toLinearMap = ⊤ :=
  Submodule.eq_top_of_finrank_eq (hB.trans (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)

private theorem NonDegenerate.ker_eq_bot {B : BlockDrift d} (hB : B.NonDegenerate) :
    LinearMap.ker B.B₁₂.toLinearMap = ⊥ :=
  (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank rfl).mpr hB.range_eq_top

/-- Rank-$d$ non-degeneracy implies bijectivity of $B_{12}$ on $\mathbb{R}^d$. -/
theorem NonDegenerate.bijective {B : BlockDrift d} (hB : B.NonDegenerate) :
    Function.Bijective B.B₁₂ :=
  ⟨LinearMap.ker_eq_bot.mp hB.ker_eq_bot, LinearMap.range_eq_top.mp hB.range_eq_top⟩

/-- Continuous linear inverse $B_{12}^{-1}$ of the upper-right coupling block $B_{12}$. -/
def invB₁₂ (B : BlockDrift d) (hB : B.NonDegenerate) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearEquiv.ofBijective B.B₁₂ hB.ker_eq_bot hB.range_eq_top).symm.toContinuousLinearMap

@[simp] theorem B₁₂_invB₁₂ (B : BlockDrift d) (hB : B.NonDegenerate)
    (h : EuclideanSpace ℝ (Fin d)) : B.B₁₂ (B.invB₁₂ hB h) = h :=
  ContinuousLinearEquiv.ofBijective_apply_symm_apply B.B₁₂ hB.ker_eq_bot hB.range_eq_top h

@[simp] theorem invB₁₂_B₁₂ (B : BlockDrift d) (hB : B.NonDegenerate)
    (v : EuclideanSpace ℝ (Fin d)) : B.invB₁₂ hB (B.B₁₂ v) = v :=
  ContinuousLinearEquiv.ofBijective_symm_apply_apply B.B₁₂ hB.ker_eq_bot hB.range_eq_top v

theorem invB₁₂_injective (B : BlockDrift d) (hB : B.NonDegenerate) :
    Function.Injective (B.invB₁₂ hB) :=
  (ContinuousLinearEquiv.ofBijective B.B₁₂ hB.ker_eq_bot hB.range_eq_top).symm.injective
end BlockDrift

private theorem nonDegenerate_of_B₁₂_id {d : ℕ} {B : BlockDrift d}
    (h : B.B₁₂ = ContinuousLinearMap.id ℝ _) : B.NonDegenerate := by
  rw [BlockDrift.nonDegenerate_def, h,
    show LinearMap.range (ContinuousLinearMap.id ℝ (Vec d)).toLinearMap = ⊤ from
      LinearMap.range_id, finrank_top, finrank_euclideanSpace_fin]

/-- Homogeneous Galilean block drift with $B_{12} = I_d$ and $B_{11} = B_{21} = B_{22} = 0$. -/
def galileanBlockDrift (d : ℕ) : BlockDrift d where
  B₁₁ := 0; B₁₂ := ContinuousLinearMap.id ℝ _; B₂₁ := 0; B₂₂ := 0

@[simp] theorem galileanBlockDrift_B₁₁ (d : ℕ) : (galileanBlockDrift d).B₁₁ = 0 := by
  rw [galileanBlockDrift]
@[simp] theorem galileanBlockDrift_B₁₂ (d : ℕ) :
    (galileanBlockDrift d).B₁₂ = ContinuousLinearMap.id ℝ _ := by rw [galileanBlockDrift]
@[simp] theorem galileanBlockDrift_B₂₁ (d : ℕ) : (galileanBlockDrift d).B₂₁ = 0 := by
  rw [galileanBlockDrift]
@[simp] theorem galileanBlockDrift_B₂₂ (d : ℕ) : (galileanBlockDrift d).B₂₂ = 0 := by
  rw [galileanBlockDrift]

@[simp] theorem galileanBlockDrift_toCLM (d : ℕ) : (galileanBlockDrift d).toCLM =
    KineticTransport.galileanShearCLM (EuclideanSpace ℝ (Fin d)) := by
  ext p <;> simp [galileanBlockDrift]

/-- The Galilean block drift is rank-$d$ non-degenerate. -/
theorem galileanBlockDrift_nonDegenerate (d : ℕ) : (galileanBlockDrift d).NonDegenerate :=
  nonDegenerate_of_B₁₂_id (galileanBlockDrift_B₁₂ d)

@[simp] theorem galileanBlockDrift_invB₁₂ (d : ℕ) :
    (galileanBlockDrift d).invB₁₂ (galileanBlockDrift_nonDegenerate d) =
      ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v ↦ by
    simpa using BlockDrift.invB₁₂_B₁₂ (galileanBlockDrift d) (galileanBlockDrift_nonDegenerate d) v

/-- Viscous Langevin block drift with $B_{12} = I_d$, $B_{22} = \gamma I_d$,
and $B_{11} = B_{21} = 0$. -/
def langevinBlockDrift (d : ℕ) (γ : ℝ) : BlockDrift d where
  B₁₁ := 0; B₁₂ := ContinuousLinearMap.id ℝ _; B₂₁ := 0; B₂₂ := γ • ContinuousLinearMap.id ℝ _

@[simp] theorem langevinBlockDrift_B₁₁ (d : ℕ) (γ : ℝ) :
    (langevinBlockDrift d γ).B₁₁ = 0 := by rw [langevinBlockDrift]
@[simp] theorem langevinBlockDrift_B₁₂ (d : ℕ) (γ : ℝ) :
    (langevinBlockDrift d γ).B₁₂ = ContinuousLinearMap.id ℝ _ := by rw [langevinBlockDrift]
@[simp] theorem langevinBlockDrift_B₂₁ (d : ℕ) (γ : ℝ) :
    (langevinBlockDrift d γ).B₂₁ = 0 := by rw [langevinBlockDrift]
@[simp] theorem langevinBlockDrift_B₂₂ (d : ℕ) (γ : ℝ) :
    (langevinBlockDrift d γ).B₂₂ = γ • ContinuousLinearMap.id ℝ _ := by rw [langevinBlockDrift]

theorem langevinBlockDrift_toCLM_apply (d : ℕ) (γ : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (langevinBlockDrift d γ).toCLM p = (p.2, γ • p.2) := by
  simp [langevinBlockDrift]

/-- The viscous Langevin block drift is rank-$d$ non-degenerate for every viscosity $\gamma$. -/
theorem langevinBlockDrift_nonDegenerate (d : ℕ) (γ : ℝ) :
    (langevinBlockDrift d γ).NonDegenerate :=
  nonDegenerate_of_B₁₂_id (langevinBlockDrift_B₁₂ d γ)

/-! ### 2. Integral Curves and Non-Homogeneous Commutator Identity (`eq:commutator2`) -/

section FlowsAndCommutator
variable {d : ℕ}

/-- Integral curve $e^{\tau Y_B}(t, x, v) = (t + \tau, e^{\tau B}(x, v))$ of $Y_B$. -/
@[expose] def expYB (B : BlockDrift d) (τ : ℝ) (z : KineticTransport.KolmogorovGroup B.toCLM) :
    KineticTransport.KolmogorovGroup B.toCLM := KineticTransport.KolmogorovGroup.expYB τ z
theorem expYB_def (B : BlockDrift d) (τ : ℝ) (z : KineticTransport.KolmogorovGroup B.toCLM) :
    expYB B τ z = ⟨z.t + τ, (NormedSpace.exp (τ • B.toCLM)) z.ξ⟩ := rfl
@[simp] theorem expYB_t (B : BlockDrift d) (τ : ℝ) (z : KineticTransport.KolmogorovGroup B.toCLM) :
    (expYB B τ z).t = z.t + τ := rfl
@[simp] theorem expYB_ξ (B : BlockDrift d) (τ : ℝ) (z : KineticTransport.KolmogorovGroup B.toCLM) :
    (expYB B τ z).ξ = (NormedSpace.exp (τ • B.toCLM)) z.ξ := rfl

/-- Integral curve $e^{\tau Z_{B, h}}(t, x, v) = (t, x, v + \tau h)$ in velocity direction $h$. -/
@[expose] def expZB (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : KineticTransport.KolmogorovGroup B.toCLM :=
  ⟨z.t, (z.ξ.1, z.ξ.2 + τ • h)⟩
theorem expZB_def (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    expZB B h τ z = ⟨z.t, (z.ξ.1, z.ξ.2 + τ • h)⟩ := rfl
@[simp] theorem expZB_t (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : (expZB B h τ z).t = z.t := rfl
@[simp] theorem expZB_ξ (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    (expZB B h τ z).ξ = (z.ξ.1, z.ξ.2 + τ • h) := rfl

/-- Spatial translation curve $e^{\tau X_{B, h}}(t, x, v) = (t, x + \tau h, v)$. -/
@[expose] def expXB (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : KineticTransport.KolmogorovGroup B.toCLM :=
  ⟨z.t, (z.ξ.1 + τ • h, z.ξ.2)⟩
theorem expXB_def (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    expXB B h τ z = ⟨z.t, (z.ξ.1 + τ • h, z.ξ.2)⟩ := rfl
@[simp] theorem expXB_t (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : (expXB B h τ z).t = z.t := rfl
@[simp] theorem expXB_ξ (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    (expXB B h τ z).ξ = (z.ξ.1 + τ • h, z.ξ.2) := rfl

/-- Differentiability of `u` at `z` along the flow `expYB`. -/
def YBDifferentiableAt (B : BlockDrift d) (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : Prop :=
  DifferentiableAt ℝ (fun τ : ℝ ↦ u (expYB B τ z)) 0

theorem yBDifferentiableAt_def (B : BlockDrift d)
    (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    YBDifferentiableAt B u z ↔ DifferentiableAt ℝ (fun τ : ℝ ↦ u (expYB B τ z)) 0 := Iff.rfl

/-- Directional derivative $(Y_B u)(z) = \frac{d}{d\tau}\big|_{\tau=0} u(e^{\tau Y_B}(z))$. -/
def YBDeriv (B : BlockDrift d) (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : ℝ := deriv (fun τ : ℝ ↦ u (expYB B τ z)) 0

theorem YBDeriv_def (B : BlockDrift d) (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    YBDeriv B u z = deriv (fun τ : ℝ ↦ u (expYB B τ z)) 0 := by rw [YBDeriv]

@[simp] theorem YBDeriv_const (B : BlockDrift d) (c : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : YBDeriv B (fun _ ↦ c) z = 0 := by
  simp [YBDeriv]

theorem YBDeriv_add {B : BlockDrift d} {u w : KineticTransport.KolmogorovGroup B.toCLM → ℝ}
    {z : KineticTransport.KolmogorovGroup B.toCLM}
    (hu : YBDifferentiableAt B u z) (hw : YBDifferentiableAt B w z) :
    YBDeriv B (u + w) z = YBDeriv B u z + YBDeriv B w z := by
  rw [YBDeriv, YBDeriv, YBDeriv]
  exact deriv_fun_add hu hw

theorem YBDeriv_smul (B : BlockDrift d) (c : ℝ)
    (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    YBDeriv B (c • u) z = c * YBDeriv B u z := by
  rw [YBDeriv, YBDeriv]; exact deriv_const_mul_field c

/-- Differentiability of `u` at `z` along the velocity flow `expZB`. -/
def ZBDifferentiableAt (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d))
    (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : Prop :=
  DifferentiableAt ℝ (fun τ : ℝ ↦ u (expZB B h τ z)) 0

theorem zBDifferentiableAt_def (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d))
    (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    ZBDifferentiableAt B h u z ↔ DifferentiableAt ℝ (fun τ : ℝ ↦ u (expZB B h τ z)) 0 :=
  Iff.rfl

/-- Directional derivative $(Z_{B, h} u)(z) = \frac{d}{d\tau}\big|_{\tau=0}
u(e^{\tau Z_{B,h}}(z))$. -/
def ZBDeriv (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d))
    (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : ℝ := deriv (fun τ : ℝ ↦ u (expZB B h τ z)) 0

theorem ZBDeriv_def (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d))
    (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    ZBDeriv B h u z = deriv (fun τ : ℝ ↦ u (expZB B h τ z)) 0 := by rw [ZBDeriv]

@[simp] theorem ZBDeriv_const (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : ZBDeriv B h (fun _ ↦ c) z = 0 := by
  simp [ZBDeriv]

theorem ZBDeriv_add {B : BlockDrift d} {h : EuclideanSpace ℝ (Fin d)}
    {u w : KineticTransport.KolmogorovGroup B.toCLM → ℝ}
    {z : KineticTransport.KolmogorovGroup B.toCLM}
    (hu : ZBDifferentiableAt B h u z) (hw : ZBDifferentiableAt B h w z) :
    ZBDeriv B h (u + w) z = ZBDeriv B h u z + ZBDeriv B h w z := by
  rw [ZBDeriv, ZBDeriv, ZBDeriv]
  exact deriv_fun_add hu hw

theorem ZBDeriv_smul (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    ZBDeriv B h (c • u) z = c * ZBDeriv B h u z := by
  rw [ZBDeriv, ZBDeriv]; exact deriv_const_mul_field c

/-- Differentiability of `u` at `z` along the spatial flow `expXB`. -/
def XBDifferentiableAt (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d))
    (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : Prop :=
  DifferentiableAt ℝ (fun τ : ℝ ↦ u (expXB B h τ z)) 0

theorem xBDifferentiableAt_def (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d))
    (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    XBDifferentiableAt B h u z ↔ DifferentiableAt ℝ (fun τ : ℝ ↦ u (expXB B h τ z)) 0 :=
  Iff.rfl

/-- Directional derivative $(X_{B, h} u)(z) = \frac{d}{d\tau}\big|_{\tau=0}
u(e^{\tau X_{B,h}}(z))$. -/
def XBDeriv (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d))
    (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : ℝ := deriv (fun τ : ℝ ↦ u (expXB B h τ z)) 0

theorem XBDeriv_def (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d))
    (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    XBDeriv B h u z = deriv (fun τ : ℝ ↦ u (expXB B h τ z)) 0 := by rw [XBDeriv]

@[simp] theorem XBDeriv_const (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : XBDeriv B h (fun _ ↦ c) z = 0 := by
  simp [XBDeriv]

theorem XBDeriv_add {B : BlockDrift d} {h : EuclideanSpace ℝ (Fin d)}
    {u w : KineticTransport.KolmogorovGroup B.toCLM → ℝ}
    {z : KineticTransport.KolmogorovGroup B.toCLM}
    (hu : XBDifferentiableAt B h u z) (hw : XBDifferentiableAt B h w z) :
    XBDeriv B h (u + w) z = XBDeriv B h u z + XBDeriv B h w z := by
  rw [XBDeriv, XBDeriv, XBDeriv]
  exact deriv_fun_add hu hw

theorem XBDeriv_smul (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    XBDeriv B h (c • u) z = c * XBDeriv B h u z := by
  rw [XBDeriv, XBDeriv]; exact deriv_const_mul_field c

private def liftPhase (B : BlockDrift d) (u : KineticTransport.KolmogorovGroup B.toCLM → ℝ)
    (p : PhaseProd d) : ℝ := u ⟨p.1, p.2⟩

private lemma hasDerivAt_exp_smul_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (A : W →L[ℝ] W) (v : W) :
    HasDerivAt (fun τ : ℝ ↦ (NormedSpace.exp (τ • A)) v) (A v) 0 := by
  have h0 := (hasStrictFDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)).hasFDerivAt.hasDerivAt
  have h1 := (ContinuousLinearMap.apply ℝ W v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0
  have hval : (NormedSpace.exp ((0 : ℝ) • A) • (1 : ℝ →L[ℝ] ℝ).smulRight A) 1 = A := by
    rw [zero_smul, NormedSpace.exp_zero, smul_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul]; exact one_mul A
  exact h1.congr_deriv (congrFun (congrArg DFunLike.coe hval) v)

private lemma deriv_liftPhase (B : BlockDrift d) {u : KineticTransport.KolmogorovGroup B.toCLM → ℝ}
    (hu : Differentiable ℝ (liftPhase B u)) (p₀ : PhaseProd d) {γ : ℝ → PhaseProd d}
    {v : PhaseProd d} (hγ0 : γ 0 = p₀) (hγ : HasDerivAt γ v 0) :
    deriv (fun τ : ℝ ↦ liftPhase B u (γ τ)) 0 = fderiv ℝ (liftPhase B u) p₀ v := by
  have hf := (hu p₀).hasFDerivAt; rw [← hγ0] at hf
  exact (hf.comp_hasDerivAt (0 : ℝ) hγ).deriv.trans (by rw [hγ0])

private lemma YBDeriv_eq_fderiv (B : BlockDrift d)
    {u : KineticTransport.KolmogorovGroup B.toCLM → ℝ}
    (hu : Differentiable ℝ (liftPhase B u)) (z : KineticTransport.KolmogorovGroup B.toCLM) :
    YBDeriv B u z = fderiv ℝ (liftPhase B u) (z.t, z.ξ) (1, B.toCLM z.ξ) := by
  have h0 : ((expYB B 0 z).t, (expYB B 0 z).ξ) = (z.t, z.ξ) := by
    rw [expYB_t, expYB_ξ, add_zero, zero_smul, NormedSpace.exp_zero,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  have hγ : HasDerivAt (fun τ : ℝ ↦ ((expYB B τ z).t, (expYB B τ z).ξ)) (1, B.toCLM z.ξ) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add z.t).prodMk (hasDerivAt_exp_smul_apply B.toCLM z.ξ)
  exact deriv_liftPhase B hu (z.t, z.ξ) h0 hγ

private lemma ZBDeriv_eq_fderiv (B : BlockDrift d) (h : Vec d)
    {u : KineticTransport.KolmogorovGroup B.toCLM → ℝ}
    (hu : Differentiable ℝ (liftPhase B u)) (z : KineticTransport.KolmogorovGroup B.toCLM) :
    ZBDeriv B h u z = fderiv ℝ (liftPhase B u) (z.t, z.ξ) (0, ((0 : Vec d), h)) := by
  have hv : HasDerivAt (fun τ : ℝ ↦ z.ξ.2 + τ • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z.ξ.2
  have hγ : HasDerivAt (fun τ : ℝ ↦ ((expZB B h τ z).t, (expZB B h τ z).ξ))
      (0, ((0 : Vec d), h)) 0 :=
    (hasDerivAt_const (0 : ℝ) z.t).prodMk ((hasDerivAt_const (0 : ℝ) z.ξ.1).prodMk hv)
  exact deriv_liftPhase B hu (z.t, z.ξ) (by simp) hγ

private lemma XBDeriv_eq_fderiv (B : BlockDrift d) (h : Vec d)
    {u : KineticTransport.KolmogorovGroup B.toCLM → ℝ}
    (hu : Differentiable ℝ (liftPhase B u)) (z : KineticTransport.KolmogorovGroup B.toCLM) :
    XBDeriv B h u z = fderiv ℝ (liftPhase B u) (z.t, z.ξ) (0, (h, (0 : Vec d))) := by
  have hx : HasDerivAt (fun τ : ℝ ↦ z.ξ.1 + τ • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z.ξ.1
  have hγ : HasDerivAt (fun τ : ℝ ↦ ((expXB B h τ z).t, (expXB B h τ z).ξ))
      (0, (h, (0 : Vec d))) 0 :=
    (hasDerivAt_const (0 : ℝ) z.t).prodMk (hx.prodMk (hasDerivAt_const (0 : ℝ) z.ξ.2))
  exact deriv_liftPhase B hu (z.t, z.ξ) (by simp) hγ

/-- Non-homogeneous Hörmander commutator identity (`eq:commutator2`):
for any $C^2$ function $u$ on $\mathbb{K}_B$,
$Z_{B,h}(Y_B u) - Y_B(Z_{B,h} u) = X_{B, B_{12} h} u + Z_{B, B_{22} h} u$. -/
theorem commutator_YB_ZB (B : BlockDrift d) (h : EuclideanSpace ℝ (Fin d))
    {u : KineticTransport.KolmogorovGroup B.toCLM → ℝ}
    (hu : ContDiff ℝ 2 (fun p : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      u ⟨p.1, p.2⟩))
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    ZBDeriv B h (YBDeriv B u) z - YBDeriv B (ZBDeriv B h u) z =
      XBDeriv B (B.B₁₂ h) u z + ZBDeriv B (B.B₂₂ h) u z := by
  change ContDiff ℝ 2 (liftPhase B u) at hu
  have hu1 : Differentiable ℝ (liftPhase B u) := hu.differentiable (by decide)
  have hDf : Differentiable ℝ (fderiv ℝ (liftPhase B u)) :=
    (hu.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      (by decide : (1 : WithTop ℕ∞) ≠ 0)
  let p₀ : PhaseProd d := (z.t, z.ξ); let vh : PhaseProd d := (0, ((0 : Vec d), h))
  let V_Y : PhaseProd d → PhaseProd d := fun p ↦ (1, B.toCLM p.2); let w₀ := V_Y p₀
  have hVY_diff : Differentiable ℝ V_Y :=
    (differentiable_const (1 : ℝ)).prodMk (B.toCLM.differentiable.comp differentiable_snd)
  have hVY_fderiv : fderiv ℝ V_Y p₀ vh = (0, (B.B₁₂ h, B.B₂₂ h)) := by
    have h1 : HasFDerivAt V_Y
        ((0 : PhaseProd d →L[ℝ] ℝ).prod (B.toCLM.comp (ContinuousLinearMap.snd ℝ ℝ _))) p₀ :=
      (hasFDerivAt_const (1 : ℝ) p₀).prodMk (B.toCLM.hasFDerivAt.comp p₀ hasFDerivAt_snd)
    rw [h1.fderiv]; ext <;> simp [vh]
  have hlift_YB : liftPhase B (YBDeriv B u) = fun p ↦ fderiv ℝ (liftPhase B u) p (V_Y p) :=
    funext fun p ↦ YBDeriv_eq_fderiv B hu1 ⟨p.1, p.2⟩
  have hlift_ZB : liftPhase B (ZBDeriv B h u) = fun p ↦ fderiv ℝ (liftPhase B u) p vh :=
    funext fun p ↦ ZBDeriv_eq_fderiv B h hu1 ⟨p.1, p.2⟩
  rw [ZBDeriv_eq_fderiv B h (by rw [hlift_YB]; exact hDf.clm_apply hVY_diff) z,
    YBDeriv_eq_fderiv B (by rw [hlift_ZB]; exact hDf.clm_apply (differentiable_const _)) z,
    XBDeriv_eq_fderiv B (B.B₁₂ h) hu1 z, ZBDeriv_eq_fderiv B (B.B₂₂ h) hu1 z]
  change fderiv ℝ (liftPhase B (YBDeriv B u)) p₀ vh -
      fderiv ℝ (liftPhase B (ZBDeriv B h u)) p₀ w₀ =
    fderiv ℝ (liftPhase B u) p₀ (0, (B.B₁₂ h, (0 : Vec d))) +
      fderiv ℝ (liftPhase B u) p₀ (0, ((0 : Vec d), B.B₂₂ h))
  have hZY : fderiv ℝ (liftPhase B (YBDeriv B u)) p₀ vh =
      fderiv ℝ (fderiv ℝ (liftPhase B u)) p₀ vh w₀ +
        fderiv ℝ (liftPhase B u) p₀ (0, (B.B₁₂ h, B.B₂₂ h)) := by
    rw [hlift_YB, fderiv_clm_apply (hDf p₀) (hVY_diff p₀)]
    simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      hVY_fderiv, w₀]; exact add_comm _ _
  have hYZ : fderiv ℝ (liftPhase B (ZBDeriv B h u)) p₀ w₀ =
      fderiv ℝ (fderiv ℝ (liftPhase B u)) p₀ w₀ vh := by
    rw [hlift_ZB, fderiv_clm_apply (hDf p₀) (differentiable_const _ p₀)]; simp
  have hsymm : fderiv ℝ (fderiv ℝ (liftPhase B u)) p₀ vh w₀ =
      fderiv ℝ (fderiv ℝ (liftPhase B u)) p₀ w₀ vh :=
    (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hsplit : (0, (B.B₁₂ h, B.B₂₂ h)) =
      ((0, (B.B₁₂ h, (0 : Vec d))) : PhaseProd d) + (0, ((0 : Vec d), B.B₂₂ h)) := by ext <;> simp
  rw [hZY, hYZ, hsymm, hsplit, map_add]; exact add_sub_cancel_left _ _
end FlowsAndCommutator

/-! ### 3. Six-Step Trajectory and Velocity-Corrected Connecting Map (`eq:def_g1`) -/

section ConnectingTrajectory
variable {d : ℕ}

/-- Second point $z_2 = e^{\tau Z_{B,w}}(z)$ of the six-step connecting trajectory. -/
@[expose] def trajZ₂ (B : BlockDrift d) (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : KineticTransport.KolmogorovGroup B.toCLM :=
  expZB B w τ z
/-- Third point $z_3 = e^{\tau^\theta Y_B}(z_2)$ of the six-step connecting trajectory. -/
@[expose] def trajZ₃ (B : BlockDrift d) (θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : KineticTransport.KolmogorovGroup B.toCLM :=
  expYB B (τ ^ θ) (trajZ₂ B w τ z)
/-- Fourth point $z_4 = e^{-\tau Z_{B,w}}(z_3)$ of the six-step connecting trajectory. -/
@[expose] def trajZ₄ (B : BlockDrift d) (θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : KineticTransport.KolmogorovGroup B.toCLM :=
  expZB B w (-τ) (trajZ₃ B θ w τ z)
/-- Fifth point $z_5 = e^{-\tau^\theta Y_B}(z_4)$ of the six-step connecting trajectory. -/
@[expose] def trajZ₅ (B : BlockDrift d) (θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : KineticTransport.KolmogorovGroup B.toCLM :=
  expYB B (-(τ ^ θ)) (trajZ₄ B θ w τ z)
/-- Sixth point $z_6 = e^{-\tau^{\theta+1} Z_{B, B_{22} w}}(z_5)$ of the six-step trajectory. -/
@[expose] def trajZ₆ (B : BlockDrift d) (θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : KineticTransport.KolmogorovGroup B.toCLM :=
  expZB B (B.B₂₂ w) (-(τ ^ (θ + 1))) (trajZ₅ B θ w τ z)

/-- Higher-order exponential remainder series
$\sum_{n=0}^{\infty} \frac{(-1)^n \tau^{\theta n}}{(n+2)!} B^{n+2}(0, w)$ in Eq. (91)
(`eq:gamma_k1_ter_non`). -/
@[expose] def remainderSeries (B : BlockDrift d) (θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  ∑' n : ℕ, (((-1 : ℝ) ^ n * τ ^ (θ * (n : ℝ))) / ((n + 2).factorial : ℝ)) •
    ((B.toCLM ^ (n + 2)) (0, w))

theorem remainderSeries_def (B : BlockDrift d) (θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    remainderSeries B θ w τ =
      ∑' n : ℕ, (((-1 : ℝ) ^ n * τ ^ (θ * (n : ℝ))) / ((n + 2).factorial : ℝ)) •
        ((B.toCLM ^ (n + 2)) (0, w)) := rfl

private lemma exp_neg_smul_mul_exp_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (s : ℝ) (A : W →L[ℝ] W) :
    NormedSpace.exp ((-s) • A) * NormedSpace.exp (s • A) = 1 := by
  let : NormedAlgebra ℚ (W →L[ℝ] W) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left (-s)).smul_right s),
    ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

private lemma summable_exp_tail_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (s : ℝ) (A : W →L[ℝ] W) (v : W) :
    Summable (fun n : ℕ ↦
      (((-1 : ℝ) ^ n * s ^ n) / ((n + 2).factorial : ℝ)) • ((A ^ (n + 2)) v)) := by
  let r : ℝ := max (|s|) 1 * ‖A‖; have hr : 0 ≤ r := by positivity
  have hg : Summable (fun n : ℕ ↦ ‖v‖ * (r ^ (n + 2) / ((n + 2).factorial : ℝ))) :=
    ((Real.summable_pow_div_factorial r).comp_injective
      (fun _ _ h ↦ Nat.add_right_cancel h)).mul_left _
  refine Summable.of_norm_bounded hg fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow, Nat.abs_cast]
  have hpow : |s| ^ n ≤ (max (|s|) 1) ^ (n + 2) :=
    (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) n).trans
      (pow_le_pow_right₀ (le_max_right _ _) (by omega))
  have hA : ‖(A ^ (n + 2)) v‖ ≤ ‖A‖ ^ (n + 2) * ‖v‖ :=
    ((A ^ (n + 2)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le' A (by omega)) (norm_nonneg _))
  exact (mul_le_mul (div_le_div_of_nonneg_right hpow (by positivity)) hA (norm_nonneg _)
    (by positivity)).trans_eq (by dsimp [r]; rw [mul_pow]; ring)

private lemma exp_neg_smul_sub_linear {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (s : ℝ) (A : W →L[ℝ] W) (v : W) :
    v - (NormedSpace.exp ((-s) • A)) v =
      s • A v - (s ^ 2) • ∑' n : ℕ,
        (((-1 : ℝ) ^ n * s ^ n) / ((n + 2).factorial : ℝ)) • ((A ^ (n + 2)) v) := by
  let f : ℕ → W := fun n ↦ (n.factorial : ℝ)⁻¹ • ((((-s) • A) ^ n) v)
  have hsum_op : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (((-s) • A) ^ n)) := by
    refine Summable.of_norm_bounded_eventually_nat (Real.summable_pow_div_factorial ‖(-s) • A‖)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' _ hn) (by positivity)
  have hsum_f : Summable f := (ContinuousLinearMap.apply ℝ W v).summable hsum_op
  have hexp : (NormedSpace.exp ((-s) • A)) v = ∑' n : ℕ, f n := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) ((-s) • A)]
    exact (ContinuousLinearMap.apply ℝ W v).map_tsum hsum_op
  have hsplit := hsum_f.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit; rw [hexp, ← hsplit]
  have hsmul := ((s ^ 2) • ContinuousLinearMap.id ℝ W).map_tsum (summable_exp_tail_clm s A v)
  simp only [smul_apply, ContinuousLinearMap.id_apply] at hsmul
  have htail : (∑' n : ℕ, f (n + 2)) = (s ^ 2) • ∑' n : ℕ,
      (((-1 : ℝ) ^ n * s ^ n) / ((n + 2).factorial : ℝ)) • ((A ^ (n + 2)) v) := by
    rw [hsmul]; refine tsum_congr fun n ↦ ?_
    have hneg : (-s) ^ (n + 2) = (-1 : ℝ) ^ n * (s ^ 2 * s ^ n) := by
      rw [neg_eq_neg_one_mul, mul_pow, pow_add (-1 : ℝ) n 2, neg_one_sq, mul_one, pow_add s n 2]
      ring
    simp only [f, smul_pow, smul_apply, smul_smul, hneg]; congr 1; ring
  rw [show f 0 = v by simp [f], show f 1 = -(s • A v) by simp [f, neg_smul], htail]; abel

private lemma summable_remainderSeries {τ : ℝ} (hτ : 0 ≤ τ) (B : BlockDrift d) (θ : ℝ)
    (w : Vec d) : Summable (fun n : ℕ ↦
      (((-1 : ℝ) ^ n * τ ^ (θ * (n : ℝ))) / ((n + 2).factorial : ℝ)) •
        ((B.toCLM ^ (n + 2)) (0, w))) := by
  convert summable_exp_tail_clm (τ ^ θ) B.toCLM (0, w) using 2 with n; rw [Real.rpow_mul_natCast hτ]

/-- Closed-form six-step trajectory expansion (`eq:gamma_k1_ter_non`). -/
theorem z₆_eq (B : BlockDrift d) {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 ≤ τ)
    (w : EuclideanSpace ℝ (Fin d)) (z : KineticTransport.KolmogorovGroup B.toCLM) :
    trajZ₆ B θ w τ z =
      ⟨z.t,
        (z.ξ.1 + (τ ^ (θ + 1)) • (B.B₁₂ w) - (τ ^ (2 * θ + 1)) • (remainderSeries B θ w τ).1,
         z.ξ.2 - (τ ^ (2 * θ + 1)) • (remainderSeries B θ w τ).2)⟩ := by
  have hz₅_ξ : (trajZ₅ B θ w τ z).ξ =
      z.ξ + τ • ((0, w) - (NormedSpace.exp ((-(τ ^ θ)) • B.toCLM)) (0, w)) := by
    have hsplit : ∀ (q : Phase d) (s : ℝ), (q.1, q.2 + s • w) = q + s • (0, w) :=
      fun q s ↦ by ext <;> simp
    have hcancel : ∀ q : Phase d,
        (NormedSpace.exp ((-(τ ^ θ)) • B.toCLM)) ((NormedSpace.exp ((τ ^ θ) • B.toCLM)) q) = q :=
      fun q ↦ by rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        exp_neg_smul_mul_exp_smul, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    simp only [trajZ₅, trajZ₄, trajZ₃, trajZ₂, expYB_ξ, expZB_ξ, hsplit, map_add, map_smul,
      hcancel]; rw [neg_smul, smul_sub]; abel
  have hpow₁ : τ * τ ^ θ = τ ^ (θ + 1) := by
    rw [mul_comm, Real.rpow_add' hτ (by linarith : θ + 1 ≠ 0), Real.rpow_one]
  have hpow₂ : τ * (τ ^ θ) ^ 2 = τ ^ (2 * θ + 1) := by
    have h2 : (τ ^ θ) ^ 2 = τ ^ (2 * θ) := by
      rw [← Real.rpow_natCast (τ ^ θ) 2, ← Real.rpow_mul hτ]; ring_nf
    rw [h2, mul_comm, Real.rpow_add' hτ (by linarith : 2 * θ + 1 ≠ 0), Real.rpow_one]
  have hrem_eq : (∑' n : ℕ, (((-1 : ℝ) ^ n * (τ ^ θ) ^ n) / ((n + 2).factorial : ℝ)) •
      ((B.toCLM ^ (n + 2)) (0, w))) = remainderSeries B θ w τ := by
    rw [remainderSeries_def]; refine tsum_congr fun n ↦ ?_; rw [Real.rpow_mul_natCast hτ]
  have hz₅_expanded : (trajZ₅ B θ w τ z).ξ =
      z.ξ + (τ ^ (θ + 1)) • (B.B₁₂ w, B.B₂₂ w) - (τ ^ (2 * θ + 1)) • remainderSeries B θ w τ := by
    rw [hz₅_ξ, exp_neg_smul_sub_linear (τ ^ θ) B.toCLM (0, w), hrem_eq, smul_sub, smul_smul,
      smul_smul, hpow₁, hpow₂, ← add_sub_assoc]; simp
  ext
  · simp [trajZ₆, trajZ₅, trajZ₄, trajZ₃, trajZ₂]
  · simp [trajZ₆, hz₅_expanded, sub_eq_add_neg, add_assoc]
  · simp only [trajZ₆, expZB_ξ, hz₅_expanded, Prod.snd_sub, Prod.snd_add, Prod.smul_snd,
      neg_smul]; abel_nf

/-- Velocity-correcting direction $w'(\tau, w)$ defined in Eq. (92) (`eq:def_g1`). -/
@[expose] def wPrime (B : BlockDrift d) (θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin d) := (remainderSeries B θ w τ).2
theorem wPrime_def (B : BlockDrift d) (θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    wPrime B θ w τ = (remainderSeries B θ w τ).2 := rfl

/-- Velocity-corrected connecting map $g_{w,\tau}(z) = e^{\tau^{2\theta+1} Z_{B, w'}}(z_6)$
defined in Eq. (92) (`eq:def_g1`). -/
@[expose] def connectMap (B : BlockDrift d) (θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) : KineticTransport.KolmogorovGroup B.toCLM :=
  expZB B (wPrime B θ w τ) (τ ^ (2 * θ + 1)) (trajZ₆ B θ w τ z)
theorem connectMap_def (B : BlockDrift d) (θ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (z : KineticTransport.KolmogorovGroup B.toCLM) :
    connectMap B θ w τ z = expZB B (wPrime B θ w τ) (τ ^ (2 * θ + 1)) (trajZ₆ B θ w τ z) := rfl

/-- Exact action of `connectMap` canceling the velocity drift error (`eq:def_g1`). -/
theorem connectMap_eq (B : BlockDrift d) {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 ≤ τ)
    (w : EuclideanSpace ℝ (Fin d)) (z : KineticTransport.KolmogorovGroup B.toCLM) :
    connectMap B θ w τ z =
      ⟨z.t,
        (z.ξ.1 + (τ ^ (θ + 1)) • (B.B₁₂ w) - (τ ^ (2 * θ + 1)) • (remainderSeries B θ w τ).1,
         z.ξ.2)⟩ := by
  rw [connectMap_def, z₆_eq B hθ hτ w z, wPrime_def]; ext <;> simp
end ConnectingTrajectory

/-! ### 4. Erratum Counterexample and Sharp Repaired Connecting Lemma (`lem:connect`) -/

/-- Counterexample in $d = 1$, $\vartheta = 1$ with $B_{12} = 10 I_1$ showing that the literal
bound $|\tau| \le \frac{2}{\|B_{12}\|} |h|^{\frac{1}{\vartheta + 1}}$ printed in Lemma `17`
(`lem:connect`) fails due to the missing $\frac{1}{\vartheta + 1}$ exponent on $\|B_{12}\|^{-1}$.
-/
theorem erratum_lem_connect_counterexample :
    ∃ (B : BlockDrift 1) (_hB : B.NonDegenerate),
      ∀ ε > 0, ∃ h : EuclideanSpace ℝ (Fin 1), 0 < ‖h‖ ∧ ‖h‖ ≤ ε ∧
        ∀ (w : EuclideanSpace ℝ (Fin 1)) (τ : ℝ),
          ‖w‖ = 1 → 0 ≤ τ →
          (∀ z : KineticTransport.KolmogorovGroup B.toCLM,
            connectMap B 1 w τ z = ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩) →
          (2 / ‖B.B₁₂‖) * ‖h‖ ^ (1 / ((1 : ℝ) + 1)) < τ := by
  let B : BlockDrift 1 :=
    { B₁₁ := 0, B₁₂ := (10 : ℝ) • ContinuousLinearMap.id ℝ _, B₂₁ := 0, B₂₂ := 0 }
  have hB : B.NonDegenerate := by
    rw [BlockDrift.nonDegenerate_def,
      LinearMap.range_eq_top.mpr (fun y ↦ ⟨(10 : ℝ)⁻¹ • y, by simp [B, smul_smul]⟩),
      finrank_top, finrank_euclideanSpace_fin]
  refine ⟨B, hB, fun ε hε ↦ ?_⟩
  let c : ℝ := min ε 1; have hc_pos : 0 < c := lt_min hε zero_lt_one
  let h : Vec 1 := c • EuclideanSpace.single 0 1
  have hh_norm : ‖h‖ = c := by simp [h, norm_smul, Real.norm_of_nonneg hc_pos.le]
  refine ⟨h, by rwa [hh_norm], by rw [hh_norm]; exact min_le_left _ _, fun w τ hw hτ hconn ↦ ?_⟩
  have hB_sq : B.toCLM ^ 2 = 0 := by ext p <;> simp [B, sq, ContinuousLinearMap.mul_def]
  have h0 := congrArg (fun z ↦ z.ξ.1) (hconn 1)
  rw [connectMap_eq B zero_lt_one hτ w 1,
    show remainderSeries B 1 w τ = 0 by simp [remainderSeries_def, pow_add, hB_sq]] at h0
  simp only [Prod.fst_zero, smul_zero, sub_zero, add_right_inj, B,
    smul_apply, ContinuousLinearMap.id_apply, smul_smul] at h0
  have hnorm_eq : τ ^ ((1 : ℝ) + 1) * 10 = c := by
    have hn := congrArg norm h0
    rwa [norm_smul, Real.norm_of_nonneg (by positivity), hw, mul_one, hh_norm] at hn
  have hτ_sq : τ ^ 2 = c / 10 := by linarith [show τ ^ ((1 : ℝ) + 1) = τ ^ 2 by norm_num]
  have hrhs_sq : ((2 / ‖B.B₁₂‖) * ‖h‖ ^ (1 / ((1 : ℝ) + 1))) ^ 2 = c / 25 := by
    rw [show ‖B.B₁₂‖ = 10 by simp [B, norm_smul], hh_norm, mul_pow,
      ← Real.rpow_natCast (c ^ _) 2, ← Real.rpow_mul hc_pos.le]; norm_num; ring
  nlinarith [sq_nonneg (τ - (2 / ‖B.B₁₂‖) * ‖h‖ ^ (1 / ((1 : ℝ) + 1))),
    show 0 ≤ (2 / ‖B.B₁₂‖) * ‖h‖ ^ (1 / ((1 : ℝ) + 1)) by positivity]

private noncomputable def scaledRemainderTerm {d : ℕ} (B : BlockDrift d) (hB : B.NonDegenerate)
    (θ : ℝ) (n : ℕ) (u : Vec d) : Vec d :=
  (((-1 : ℝ) ^ n / ((n + 2).factorial : ℝ)) * ‖u‖ ^ (θ * ((n : ℝ) + 1) / (θ + 1))) •
    B.invB₁₂ hB (((B.toCLM ^ (n + 2)) (0, u)).1)

private lemma tsum_pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, x ^ k / (k.factorial : ℝ)) ≤ Real.exp x :=
  Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun s ↦
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
      (fun _ _ _ ↦ by positivity)).trans (Real.sum_le_exp_of_nonneg hx _)

private lemma tsum_pow_add_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (∑' n : ℕ, x ^ (n + m) / ((n + m).factorial : ℝ)) ≤ Real.exp x := by
  have hs := (Real.summable_pow_div_factorial x).sum_add_tsum_nat_add m
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, x ^ k / (k.factorial : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [tsum_pow_div_factorial_le_exp hx]

private lemma norm_rpow_sub_le {d : ℕ} {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {u v : Vec d}
    (hu_lo : r / 2 ≤ ‖u‖) (hu_hi : ‖u‖ ≤ 2 * r) (hv_lo : r / 2 ≤ ‖v‖) (hv_hi : ‖v‖ ≤ 2 * r) :
    |‖u‖ ^ α - ‖v‖ ^ α| ≤ α * (2 : ℝ) ^ (α + 1) * r ^ (α - 1) * ‖u - v‖ := by
  have hbound : ∀ t ∈ Set.Icc (r / 2) (2 * r),
      ‖α * t ^ (α - 1)‖ ≤ α * (2 : ℝ) ^ (α + 1) * r ^ (α - 1) := fun t ht ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg hα.le (Real.rpow_nonneg (by linarith [ht.1]) _))]
    rcases le_or_gt 1 α with hα1 | hα1
    · have ht_pow := Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (sub_nonneg.mpr hα1)
      rw [Real.mul_rpow zero_le_two hr.le] at ht_pow
      have h2 := Real.rpow_le_rpow_of_exponent_le one_le_two (show α - 1 ≤ α + 1 by linarith)
      exact (mul_le_mul_of_nonneg_left (ht_pow.trans (mul_le_mul_of_nonneg_right h2
        (Real.rpow_nonneg hr.le _))) hα.le).trans_eq (by ring)
    · have ht_pow := Real.rpow_le_rpow_of_nonpos (by positivity) ht.1 (by linarith : α - 1 ≤ 0)
      rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hr.le, Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, neg_sub] at ht_pow
      have h2 := Real.rpow_le_rpow_of_exponent_le one_le_two (show 1 - α ≤ α + 1 by linarith)
      exact (mul_le_mul_of_nonneg_left (ht_pow.trans (mul_le_mul_of_nonneg_right h2
        (Real.rpow_nonneg hr.le _))) hα.le).trans_eq (by ring)
  have hmvt := (convex_Icc (r / 2) (2 * r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).hasDerivWithinAt)
    hbound ⟨hv_lo, hv_hi⟩ ⟨hu_lo, hu_hi⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v)
    (mul_nonneg (by positivity) (Real.rpow_nonneg hr.le _)))

private lemma norm_scaledRemainderTerm_sub_le {d : ℕ} (B : BlockDrift d) (hB : B.NonDegenerate)
    {θ r : ℝ} (hθ : 0 < θ) (hr_pos : 0 < r) (n : ℕ) {u v : Vec d}
    (hu_lo : r / 2 ≤ ‖u‖) (hu_hi : ‖u‖ ≤ 2 * r) (hv_lo : r / 2 ≤ ‖v‖) (hv_hi : ‖v‖ ≤ 2 * r) :
    ‖scaledRemainderTerm B hB θ n u - scaledRemainderTerm B hB θ n v‖ ≤
      r ^ (θ * ((n : ℝ) + 1) / (θ + 1)) * ‖B.invB₁₂ hB‖ *
        (32 * ‖B.toCLM‖ * ((2 * ‖B.toCLM‖) ^ (n + 1) / ((n + 1).factorial : ℝ))) * ‖u - v‖ := by
  let α : ℝ := θ * ((n : ℝ) + 1) / (θ + 1); have hα_pos : 0 < α := by positivity
  have hα_lt : α ≤ (n : ℝ) + 2 := by
    dsimp [α]; rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let p₁ := ContinuousLinearMap.fst ℝ (Vec d) (Vec d)
  let i₂ := ContinuousLinearMap.inr ℝ (Vec d) (Vec d)
  let L : Vec d →L[ℝ] Vec d := (B.invB₁₂ hB).comp (p₁.comp ((B.toCLM ^ (n + 2)).comp i₂))
  have hL_norm : ‖L‖ ≤ ‖B.invB₁₂ hB‖ * ‖B.toCLM‖ ^ (n + 2) := by
    have hp₁ : ‖p₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p ↦ by
      simp [p₁, norm_fst_le])
    have hi₂ : ‖i₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x ↦ by simp [i₂])
    refine ((B.invB₁₂ hB).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (p₁.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_right hp₁ (norm_nonneg _)).trans ?_)
    rw [one_mul]; exact ((B.toCLM ^ (n + 2)).opNorm_comp_le i₂).trans ((mul_le_mul
      (norm_pow_le' B.toCLM (by omega : 0 < n + 2)) hi₂ (norm_nonneg _) (by positivity)).trans_eq
      (mul_one _))
  have hvec : ∀ w, scaledRemainderTerm B hB θ n w =
      ((-1 : ℝ) ^ n / ((n + 2).factorial : ℝ)) • (‖w‖ ^ α • L w) := fun w ↦ by
    simp [scaledRemainderTerm, L, p₁, i₂, α, smul_smul]
  rw [hvec u, hvec v, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
    abs_one, one_pow, Nat.abs_cast]
  have hdiff : ‖‖u‖ ^ α • L u - ‖v‖ ^ α • L v‖ ≤
      (α * (2 : ℝ) ^ (α + 2) + (2 : ℝ) ^ α) * r ^ α * ‖L‖ * ‖u - v‖ := by
    have hsplit : ‖u‖ ^ α • L u - ‖v‖ ^ α • L v =
        (‖u‖ ^ α - ‖v‖ ^ α) • L u + ‖v‖ ^ α • (L u - L v) := by rw [sub_smul, smul_sub]; abel
    have h1 : ‖(‖u‖ ^ α - ‖v‖ ^ α) • L u‖ ≤ α * (2 : ℝ) ^ (α + 2) * r ^ α * ‖L‖ * ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hr_pow : r ^ (α - 1) * r = r ^ α := by
        conv_lhs => arg 2; rw [← Real.rpow_one r]
        rw [← Real.rpow_add hr_pos, sub_add_cancel]
      have h2_pow : (2 : ℝ) ^ (α + 1) * 2 = (2 : ℝ) ^ (α + 2) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add zero_lt_two]; ring_nf
      exact (mul_le_mul (norm_rpow_sub_le hα_pos hr_pos hu_lo hu_hi hv_lo hv_hi)
        ((L.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu_hi (norm_nonneg _)))
        (norm_nonneg _) (by positivity)).trans_eq (by rw [← h2_pow, ← hr_pow]; ring)
    have h2 : ‖‖v‖ ^ α • (L u - L v)‖ ≤ (2 : ℝ) ^ α * r ^ α * ‖L‖ * ‖u - v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← map_sub]
      have hv_pow : ‖v‖ ^ α ≤ (2 : ℝ) ^ α * r ^ α := by
        rw [← Real.mul_rpow zero_le_two hr_pos.le]; exact Real.rpow_le_rpow (norm_nonneg _) hv_hi
          hα_pos.le
      exact (mul_le_mul hv_pow (L.le_opNorm _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    rw [hsplit]; linarith [norm_add_le ((‖u‖ ^ α - ‖v‖ ^ α) • L u) (‖v‖ ^ α • (L u - L v))]
  have h2_bound : α * (2 : ℝ) ^ (α + 2) + (2 : ℝ) ^ α ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 5) := by
    have h2_le : ∀ {y : ℝ}, y ≤ (n : ℝ) + 4 → (2 : ℝ) ^ y ≤ (2 : ℝ) ^ (n + 4) := fun hy ↦ by
      rw [← Real.rpow_natCast (2 : ℝ) (n + 4), Nat.cast_add, Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hy
    have h2a := h2_le (show α + 2 ≤ (n : ℝ) + 4 by linarith)
    have h2b := h2_le (show α ≤ (n : ℝ) + 4 by linarith)
    have h2c : (2 : ℝ) ^ (n + 5) = (2 : ℝ) ^ (n + 4) + (2 : ℝ) ^ (n + 4) := by rw [pow_succ]; ring
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (n + 4) by positivity, Nat.cast_nonneg (α := ℝ) n]
  have hfac : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
    rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hcoeff : (1 / ((n + 2).factorial : ℝ)) * (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 5)) *
      (‖B.invB₁₂ hB‖ * ‖B.toCLM‖ ^ (n + 2)) ≤
      ‖B.invB₁₂ hB‖ * (32 * ‖B.toCLM‖ * ((2 * ‖B.toCLM‖) ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
    rw [hfac, show n + 5 = (n + 1) + 4 by omega, pow_add, show n + 2 = (n + 1) + 1 by omega,
      pow_succ ‖B.toCLM‖ (n + 1), mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num]
    have h16 : (1 / (((n : ℝ) + 2) * ((n + 1).factorial : ℝ))) *
          (((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * 16)) *
          (‖B.invB₁₂ hB‖ * (‖B.toCLM‖ ^ (n + 1) * ‖B.toCLM‖)) =
        ‖B.invB₁₂ hB‖ * (16 * ‖B.toCLM‖ *
          ((2 : ℝ) ^ (n + 1) * ‖B.toCLM‖ ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
      field_simp [show ((n : ℝ) + 2) ≠ 0 by positivity, show ((n + 1).factorial : ℝ) ≠ 0 by
        positivity]
    rw [h16]; have hnn : 0 ≤ ‖B.invB₁₂ hB‖ * (‖B.toCLM‖ *
        ((2 : ℝ) ^ (n + 1) * ‖B.toCLM‖ ^ (n + 1) / ((n + 1).factorial : ℝ))) := by positivity
    nlinarith
  calc (1 / ((n + 2).factorial : ℝ)) * ‖‖u‖ ^ α • L u - ‖v‖ ^ α • L v‖
    _ ≤ (1 / ((n + 2).factorial : ℝ)) *
          ((α * (2 : ℝ) ^ (α + 2) + (2 : ℝ) ^ α) * r ^ α * ‖L‖ * ‖u - v‖) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ ≤ ((1 / ((n + 2).factorial : ℝ)) * (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 5)) *
          (‖B.invB₁₂ hB‖ * ‖B.toCLM‖ ^ (n + 2))) * (r ^ α * ‖u - v‖) := by
      have h1 : (α * (2 : ℝ) ^ (α + 2) + (2 : ℝ) ^ α) * r ^ α * ‖L‖ * ‖u - v‖ ≤
          (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 5)) * r ^ α *
            (‖B.invB₁₂ hB‖ * ‖B.toCLM‖ ^ (n + 2)) * ‖u - v‖ := by gcongr
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    _ ≤ (‖B.invB₁₂ hB‖ * (32 * ‖B.toCLM‖ *
          ((2 * ‖B.toCLM‖) ^ (n + 1) / ((n + 1).factorial : ℝ)))) * (r ^ α * ‖u - v‖) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = r ^ α * ‖B.invB₁₂ hB‖ *
          (32 * ‖B.toCLM‖ * ((2 * ‖B.toCLM‖) ^ (n + 1) / ((n + 1).factorial : ℝ))) * ‖u - v‖ := by
      ring

private lemma fixedPoint_connect_eq {d : ℕ} (B : BlockDrift d) (hB : B.NonDegenerate)
    {θ : ℝ} (hθ : 0 < θ) {h u : Vec d} (hu_ne : u ≠ 0)
    (hfix : B.invB₁₂ hB h + ∑' n : ℕ, scaledRemainderTerm B hB θ n u = u) :
    let w : Vec d := ‖u‖⁻¹ • u; let τ : ℝ := ‖u‖ ^ (1 / (θ + 1))
    ∀ z : KineticTransport.KolmogorovGroup B.toCLM,
      connectMap B θ w τ z = ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ := by
  intro w τ z
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hτ_nonneg : 0 ≤ τ := Real.rpow_nonneg hu_pos.le _
  let L_rem : Phase d →L[ℝ] Vec d := (B.invB₁₂ hB).comp (ContinuousLinearMap.fst ℝ _ _)
  have hrem_rel : (τ ^ (2 * θ + 1)) • B.invB₁₂ hB (remainderSeries B θ w τ).1 =
      ∑' n : ℕ, scaledRemainderTerm B hB θ n u := by
    have hsmul := ((τ ^ (2 * θ + 1)) • ContinuousLinearMap.id ℝ (Vec d)).map_tsum
      ((summable_remainderSeries hτ_nonneg B θ w).map L_rem L_rem.continuous)
    simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hsmul
    change (τ ^ (2 * θ + 1)) • L_rem (remainderSeries B θ w τ) = _
    rw [remainderSeries_def, L_rem.map_tsum (summable_remainderSeries hτ_nonneg B θ w), hsmul]
    refine tsum_congr fun n ↦ ?_
    have hw_pair : ((0 : Vec d), w) = ‖u‖⁻¹ • (0, u) := by ext <;> simp [w]
    have hlin : L_rem (((B.toCLM ^ (n + 2)) (0, w))) =
        ‖u‖⁻¹ • B.invB₁₂ hB (((B.toCLM ^ (n + 2)) (0, u)).1) := by
      rw [hw_pair, map_smul, map_smul]; rfl
    have hexp_eq : τ ^ (2 * θ + 1) * τ ^ (θ * (n : ℝ)) * ‖u‖⁻¹ =
        ‖u‖ ^ (θ * ((n : ℝ) + 1) / (θ + 1)) := by
      have h1 : τ ^ (2 * θ + 1) = ‖u‖ ^ ((2 * θ + 1) / (θ + 1)) := by
        dsimp [τ]; rw [← Real.rpow_mul hu_pos.le, one_div_mul_eq_div]
      have h2 : τ ^ (θ * (n : ℝ)) = ‖u‖ ^ (θ * (n : ℝ) / (θ + 1)) := by
        dsimp [τ]; rw [← Real.rpow_mul hu_pos.le, one_div_mul_eq_div]
      rw [h1, h2, ← Real.rpow_neg_one ‖u‖, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
      congr 1; field_simp [show θ + 1 ≠ 0 by linarith]; ring
    simp only [map_smul, hlin, scaledRemainderTerm, smul_smul]; congr 1; rw [← hexp_eq]; ring
  have hB12_u : B.B₁₂ u = (τ ^ (θ + 1)) • B.B₁₂ w := by
    have hτ_pow : τ ^ (θ + 1) = ‖u‖ := by
      dsimp [τ]; rw [← Real.rpow_mul hu_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
    have hu_w : (τ ^ (θ + 1)) • w = u := by
      rw [hτ_pow]; dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    conv_lhs => rw [← hu_w]; exact map_smul B.B₁₂ _ _
  have hB12_fix := congrArg B.B₁₂ hfix
  rw [← hrem_rel, map_add, map_smul, B.B₁₂_invB₁₂, B.B₁₂_invB₁₂, hB12_u] at hB12_fix
  rw [connectMap_eq B hθ hτ_nonneg w z]; ext; · rfl
  · dsimp only; rw [← hB12_fix]; abel_nf
  · rfl

/-- Sharp repaired Lemma `17` (`lem:connect`): for any rank-$d$ non-degenerate block drift $B$
and $\vartheta > 0$, every sufficiently small spatial displacement $h \in \mathbb{R}^d$ is
realized by the velocity-corrected connecting map $g_{w,\tau}$ with $\|w\| = 1$ and
$0 \le \tau \le 2 \|B_{12}^{-1}\|^{\frac{1}{\vartheta + 1}} \|h\|^{\frac{1}{\vartheta + 1}}$. -/
theorem exists_connectMap_eq {d : ℕ} [NeZero d] (B : BlockDrift d) (hB : B.NonDegenerate)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε > 0, ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ ≤ ε →
      ∃ (w : EuclideanSpace ℝ (Fin d)) (τ : ℝ), ‖w‖ = 1 ∧ 0 ≤ τ ∧
        τ ≤ 2 * ‖B.invB₁₂ hB‖ ^ (1 / (θ + 1)) * ‖h‖ ^ (1 / (θ + 1)) ∧
        ∀ z : KineticTransport.KolmogorovGroup B.toCLM,
          connectMap B θ w τ z = ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩ := by
  let β : ℝ := θ / (θ + 1); have hβ : 0 < β := by positivity
  let M : ℝ := ‖B.invB₁₂ hB‖ * (32 * ‖B.toCLM‖ + 1) * Real.exp (2 * ‖B.toCLM‖ + 1) + 1
  have hM : 1 ≤ M := by
    have : 0 ≤ ‖B.invB₁₂ hB‖ * (32 * ‖B.toCLM‖ + 1) * Real.exp (2 * ‖B.toCLM‖ + 1) := by positivity
    linarith
  let r_max : ℝ := min (1 / 2) ((1 / (4 * M)) ^ (1 / β))
  have hr_max : 0 < r_max := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨r_max / (‖B.invB₁₂ hB‖ + 1), by positivity, fun h hh ↦ ?_⟩
  by_cases hh0 : h = 0
  · subst hh0
    refine ⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0, by simp, le_rfl, ?_, fun z ↦ ?_⟩
    · rw [norm_zero, Real.zero_rpow (one_div_ne_zero (by linarith))]; simp
    · rw [connectMap_eq B hθ le_rfl]; ext <;> simp [Real.zero_rpow (by linarith : θ + 1 ≠ 0),
        Real.zero_rpow (by linarith : 2 * θ + 1 ≠ 0)]
  · let u₀ : Vec d := B.invB₁₂ hB h; let r : ℝ := ‖u₀‖
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hh0 (B.invB₁₂_injective hB (h0.trans (map_zero _).symm))
    have hr_pos : 0 < r := norm_pos_iff.mpr hu₀_ne
    have hr_le_rmax : r ≤ r_max := ((B.invB₁₂ hB).le_opNorm h).trans
      ((mul_le_mul (by linarith) hh (norm_nonneg _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
    have hr_half : r ≤ 1 / 2 := hr_le_rmax.trans (min_le_left _ _)
    have hrβM : r ^ β * M ≤ 1 / 4 := by
      have hle := Real.rpow_le_rpow hr_pos.le (hr_le_rmax.trans (min_le_right _ _)) hβ.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one] at hle
      exact (mul_le_mul_of_nonneg_right hle (by linarith)).trans_eq
        (by field_simp [show M ≠ 0 by linarith])
    let Φ : Vec d → Vec d := fun u ↦ u₀ + ∑' n : ℕ, scaledRemainderTerm B hB θ n u
    let S : Set (Vec d) := Metric.closedBall u₀ (r / 2)
    have hS_bounds : ∀ u ∈ S, r / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 2 * r := fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      have h1 := norm_sub_norm_le u₀ u; rw [norm_sub_rev] at h1
      have h2 := norm_add_le (u - u₀) u₀; rw [sub_add_cancel] at h2
      exact ⟨by linarith, by linarith⟩
    let x₀ : ℝ := 2 * ‖B.toCLM‖ + 1
    have hα_ge : ∀ n : ℕ, β ≤ θ * ((n : ℝ) + 1) / (θ + 1) := fun n ↦ by
      dsimp [β]; rw [div_le_div_iff_of_pos_right (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hg_sum : ∀ c x : ℝ,
        Summable (fun n : ℕ ↦ c * (x ^ (n + 2) / ((n + 2).factorial : ℝ))) := fun c x ↦
      ((Real.summable_pow_div_factorial x).comp_injective
        (fun _ _ h ↦ Nat.add_right_cancel h)).mul_left c
    have hterm_bound : ∀ {w : Vec d} {ρ : ℝ} (hρ_pos : 0 < ρ) (hw_le : ‖w‖ ≤ ρ) (hρ_le : ρ ≤ 1)
        (n : ℕ), ‖scaledRemainderTerm B hB θ n w‖ ≤
          (ρ ^ β * ‖B.invB₁₂ hB‖ * ρ) * (x₀ ^ (n + 2) / ((n + 2).factorial : ℝ)) := by
      intro w ρ hρ_pos hw_le hρ_le n
      have hpow_le : ‖w‖ ^ (θ * ((n : ℝ) + 1) / (θ + 1)) ≤ ρ ^ β :=
        (Real.rpow_le_rpow (norm_nonneg _) hw_le (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le (hα_ge n))
      have hBx : ‖B.toCLM ^ (n + 2)‖ ≤ x₀ ^ (n + 2) :=
        (norm_pow_le' B.toCLM (by omega : 0 < n + 2)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (by dsimp [x₀]; linarith [norm_nonneg B.toCLM]) _)
      have hLu : ‖B.invB₁₂ hB (((B.toCLM ^ (n + 2)) (0, w)).1)‖ ≤
          ‖B.invB₁₂ hB‖ * x₀ ^ (n + 2) * ρ :=
        ((B.invB₁₂ hB).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
          ((norm_fst_le _).trans (((B.toCLM ^ (n + 2)).le_opNorm ((0 : Vec d), w)).trans
            (mul_le_mul hBx (by simpa using hw_le) (norm_nonneg _) (by positivity))))
          (norm_nonneg _)).trans_eq (by ring))
      rw [scaledRemainderTerm, norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
        abs_one, one_pow, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hLu
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hsum_term : ∀ u ∈ S, Summable (fun n : ℕ ↦ scaledRemainderTerm B hB θ n u) := fun u hu ↦
      Summable.of_norm_bounded (hg_sum _ x₀)
        (hterm_bound (by positivity) (hS_bounds u hu).2 (by linarith))
    have hΦ_lip : ∀ u ∈ S, ∀ v ∈ S, ‖Φ u - Φ v‖ ≤ (1 / 4) * ‖u - v‖ := by
      intro u hu v hv
      obtain ⟨hu_lo, hu_hi⟩ := hS_bounds u hu; obtain ⟨hv_lo, hv_hi⟩ := hS_bounds v hv
      let c_lip : ℝ := r ^ β * ‖B.invB₁₂ hB‖ * (32 * ‖B.toCLM‖) * ‖u - v‖
      have hg_lip : Summable (fun n : ℕ ↦
          c_lip * ((2 * ‖B.toCLM‖) ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
        ((Real.summable_pow_div_factorial (2 * ‖B.toCLM‖)).comp_injective
          (fun _ _ h ↦ Nat.add_right_cancel h)).mul_left _
      have htsum_bound : ‖Φ u - Φ v‖ ≤ c_lip * Real.exp (2 * ‖B.toCLM‖) := by
        dsimp [Φ]; rw [add_sub_add_left_eq_sub, ← (hsum_term u hu).tsum_sub (hsum_term v hv)]
        refine (tsum_of_norm_bounded hg_lip.hasSum fun n ↦ ?_).trans ?_
        · have hr_pow : r ^ (θ * ((n : ℝ) + 1) / (θ + 1)) ≤ r ^ β :=
            Real.rpow_le_rpow_of_exponent_ge hr_pos (by linarith) (hα_ge n)
          exact (norm_scaledRemainderTerm_sub_le B hB hθ hr_pos n hu_lo hu_hi hv_lo hv_hi).trans
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hr_pow (norm_nonneg _)) (by positivity))
              (norm_nonneg _)).trans_eq (by dsimp [c_lip]; ring))
        · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left
            (tsum_pow_add_div_factorial_le_exp (by positivity) 1) (by positivity)
      have hA_le : ‖B.invB₁₂ hB‖ * (32 * ‖B.toCLM‖) * Real.exp (2 * ‖B.toCLM‖) ≤ M := by
        dsimp [M]; have hexp_le := Real.exp_le_exp.mpr (show 2 * ‖B.toCLM‖ ≤ 2 * ‖B.toCLM‖ + 1 by
          linarith)
        have hmul : ‖B.invB₁₂ hB‖ * (32 * ‖B.toCLM‖) * Real.exp (2 * ‖B.toCLM‖) ≤
            ‖B.invB₁₂ hB‖ * (32 * ‖B.toCLM‖ + 1) * Real.exp (2 * ‖B.toCLM‖ + 1) := by
          gcongr; linarith
        linarith
      have hc_le : c_lip * Real.exp (2 * ‖B.toCLM‖) ≤ (r ^ β * M) * ‖u - v‖ :=
        (show c_lip * Real.exp (2 * ‖B.toCLM‖) =
          r ^ β * (‖B.invB₁₂ hB‖ * (32 * ‖B.toCLM‖) * Real.exp (2 * ‖B.toCLM‖)) * ‖u - v‖ by
          dsimp [c_lip]; ring).trans_le (by gcongr)
      exact htsum_bound.trans (hc_le.trans (mul_le_mul_of_nonneg_right hrβM (norm_nonneg _)))
    have hu₀_mem : u₀ ∈ S := Metric.mem_closedBall_self (by positivity)
    have hΦ_u₀ : ‖Φ u₀ - u₀‖ ≤ (1 / 4) * r := by
      have hB0_le : ‖B.invB₁₂ hB‖ * Real.exp (2 * ‖B.toCLM‖ + 1) ≤ M := by
        dsimp [M]; have h1 : 1 ≤ 32 * ‖B.toCLM‖ + 1 := by linarith [norm_nonneg B.toCLM]
        have hmul : ‖B.invB₁₂ hB‖ * Real.exp (2 * ‖B.toCLM‖ + 1) ≤
            ‖B.invB₁₂ hB‖ * (32 * ‖B.toCLM‖ + 1) * Real.exp (2 * ‖B.toCLM‖ + 1) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) h1) (by positivity)
        linarith
      calc ‖Φ u₀ - u₀‖ = ‖∑' n : ℕ, scaledRemainderTerm B hB θ n u₀‖ := by dsimp [Φ]; abel_nf
        _ ≤ ∑' n : ℕ, (r ^ β * ‖B.invB₁₂ hB‖ * r) * (x₀ ^ (n + 2) / ((n + 2).factorial : ℝ)) :=
          tsum_of_norm_bounded (hg_sum _ x₀).hasSum (hterm_bound hr_pos le_rfl (by linarith))
        _ ≤ (r ^ β * ‖B.invB₁₂ hB‖ * r) * Real.exp x₀ := by
          rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left
            (tsum_pow_add_div_factorial_le_exp (by positivity) 2) (by positivity)
        _ = r ^ β * (‖B.invB₁₂ hB‖ * Real.exp (2 * ‖B.toCLM‖ + 1)) * r := by dsimp [x₀]; ring
        _ ≤ (r ^ β * M) * r := by gcongr
        _ ≤ (1 / 4) * r := mul_le_mul_of_nonneg_right hrβM hr_pos.le
    have hMaps : MapsTo Φ S S := fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
      have htri : ‖Φ u - u₀‖ ≤ ‖Φ u - Φ u₀‖ + ‖Φ u₀ - u₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (Φ u - Φ u₀) (Φ u₀ - u₀)
      linarith [hΦ_lip u hu u₀ hu₀_mem]
    have hContract : ContractingWith (1 / 2 : ℝ≥0) (MapsTo.restrict Φ S S hMaps) :=
      show (1 / 2 : ℝ≥0) < 1 ∧ LipschitzWith (1 / 2 : ℝ≥0) (MapsTo.restrict Φ S S hMaps) from
        ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ by
          have hlip := hΦ_lip x.1 x.2 y.1 y.2
          change dist (Φ x.1) (Φ y.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.1 y.1
          rw [dist_eq_norm, dist_eq_norm]; norm_num; linarith [norm_nonneg (x.1 - y.1)]⟩
    obtain ⟨u, huS, hfix, _, _⟩ :=
      hContract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hMaps hu₀_mem
        (edist_ne_top _ _)
    obtain ⟨hu_lo, hu_hi⟩ := hS_bounds u huS; have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
    refine ⟨‖u‖⁻¹ • u, ‖u‖ ^ (1 / (θ + 1)), ?_, Real.rpow_nonneg (norm_nonneg u) _, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
    · have hu_le_h : ‖u‖ ≤ 2 * (‖B.invB₁₂ hB‖ * ‖h‖) :=
        hu_hi.trans (mul_le_mul_of_nonneg_left ((B.invB₁₂ hB).le_opNorm h) zero_le_two)
      have h1 : (2 : ℝ) ^ (1 / (θ + 1)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two
          ((div_le_one (show 0 < θ + 1 by linarith)).mpr (by linarith))
      have h2_le : (2 : ℝ) ^ (1 / (θ + 1)) ≤ 2 := by simpa using h1
      calc ‖u‖ ^ (1 / (θ + 1))
        _ ≤ (2 * (‖B.invB₁₂ hB‖ * ‖h‖)) ^ (1 / (θ + 1)) :=
          Real.rpow_le_rpow (norm_nonneg _) hu_le_h (by positivity)
        _ = (2 : ℝ) ^ (1 / (θ + 1)) * ‖B.invB₁₂ hB‖ ^ (1 / (θ + 1)) * ‖h‖ ^ (1 / (θ + 1)) := by
          rw [Real.mul_rpow zero_le_two (by positivity),
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_assoc]
        _ ≤ 2 * ‖B.invB₁₂ hB‖ ^ (1 / (θ + 1)) * ‖h‖ ^ (1 / (θ + 1)) := by gcongr
    · exact fixedPoint_connect_eq B hB hθ hu_ne hfix

end Papers.arxiv_2309_16350
