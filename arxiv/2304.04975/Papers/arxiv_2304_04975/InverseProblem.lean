module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Noah
   Palmer, "Inverse problem for the nonlinear long wave runup on a plane sloping beach",
   arXiv:2304.04975 (v1), https://arxiv.org/abs/2304.04975v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04975.CarrierGreenspanSynthesis
public import Papers.arxiv_2304_04975.ShorelineEquation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Inverse Tsunami Run-up Recovery Algorithm

Formalizes Section 4 (*Inverse problem*) of Rybkin, Pelinovsky, and Palmer (`arXiv:2304.04975v1`),
reconstructing $\eta_0(x)$ from the observed shoreline trajectory $x_0(t)$ under $u_0(x) = 0$:

* `shoreline_abel_eq_of_zero_velocity` (`\label{abel}`, line 346): $\psi_0(\sigma) =
  \frac{2}{\pi}(\mathcal{A}\Psi)(\sigma)$ when $\varphi(\sigma, 0) = 0$.
* `IsShorelineCGData`, `shoreline_cg_relations`, `shoreline_velocity_eq_flow_of_wetDomain`,
  `shoreline_cg_relations_of_swe` (`\label{CG1}`, lines 353–363): shoreline hodograph system from
  `IsPhysicalCGTransform`, `IsShorelineTrajectory`, and `IsShallowWaterSolution`.
* Steps 1–3 (`shorelineTau`, `shorelineTau_zero_of_zero_velocity`,
  `shorelineTau_image_of_subcritical`, `recoveredShorelinePsi`, `recoveredInitialPsi`,
  `continuousOn_recoveredInitialPsi`, `step2_initial_psi_recovery_Icc`, `recoveredInitialProfileX`,
  `strictMonoOn_gamma_of_nonbreaking`, `recoveredInitialEta`), `inverse_tsunami_runup_recovery`,
  `inverse_tsunami_runup_recovery_of_swe`, and `parabolic_runup_joint_witness`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2304_04975

/-! ### Zero-Velocity Shoreline Abel Equation -/

section ZeroVelocityAbel

/-- **Zero-velocity shoreline Abel equation** (`\label{abel}`, `RybkinetalAML2023.tex`, line 346):
when $\varphi(\sigma, 0) = 0$ on $[0, R]$, $\psi_0(\sigma) = \frac{2}{\pi}(\mathcal{A}\Psi)(\sigma)$
for every $\sigma \in (0, R)$, where $\Psi(\tau) = \psi(0, \tau)$. -/
theorem shoreline_abel_eq_of_zero_velocity {φ ψ : ℝ → ℝ → ℝ} {ψ₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {σ R : ℝ}
    (hU : IsOpen U) (hσ0 : 0 < σ) (hσR : σ < R) (hU_sub : Icc 0 R ×ˢ Icc 0 R ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hsys : IsLinearCGSystem φ ψ U)
    (hφ_zero : ∀ s ∈ Icc 0 R, φ s 0 = 0)
    (hψ_ic : ∀ s ∈ Icc 0 R, ψ s 0 = ψ₀ s) :
    ψ₀ σ = (2 / Real.pi) * abelTransform (fun τ ↦ ψ 0 τ) σ := by
  have heq := shoreline_integral_equation (φ₀ := fun _ ↦ 0)
    hU hσ0 hσR hU_sub hφ hψ hsys hφ_zero hψ_ic
  simp only [mul_zero, sub_zero, intervalIntegral.integral_zero, add_zero] at heq
  exact heq

end ZeroVelocityAbel

/-! ### Shoreline Carrier-Greenspan Hodograph Relations -/

section ShorelineCG

/-- Shoreline Carrier-Greenspan hodograph system (`\label{CG1}`, `RybkinetalAML2023.tex`,
lines 353–363): along the moving shoreline $x = x_0(t)$ ($t \in I$) with $v_0(t) = x_0'(t)$ and
$\tau = (t - v_0(t)) / 2$, $\varphi(0, \tau) = v_0(t)$,
$\psi(0, \tau) = \eta(x_0(t), t) + v_0(t)^2 / 2$, and $x_0(t) + \eta(x_0(t), t) = 0$. -/
def IsShorelineCGData (η φ ψ : ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    let v₀ := deriv x₀ t
    let τ := (t - v₀) / 2
    φ 0 τ = v₀ ∧
      ψ 0 τ = η (x₀ t) t + v₀ ^ 2 / 2 ∧
      x₀ t + η (x₀ t) t = 0 ∧
      τ = (t - v₀) / 2

/-- Derivation of `IsShorelineCGData` directly from `IsShorelineTrajectory`,
$x_0'(t) = u(x_0(t), t)$, and `IsPhysicalCGTransform` on $\{(x_0(t), t) : t \in I\}$. -/
theorem shoreline_cg_relations {η u φ ψ : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {I : Set ℝ}
    (hshore : IsShorelineTrajectory η x₀ I)
    (hvel : ∀ t ∈ I, deriv x₀ t = u (x₀ t) t)
    (hphys : IsPhysicalCGTransform η u φ ψ ((fun t ↦ (x₀ t, t)) '' I)) :
    IsShorelineCGData η φ ψ x₀ I := by
  intro t ht
  dsimp only
  obtain ⟨_, hφ_eq, hψ_eq⟩ := hphys (x₀ t, t) ⟨t, ht, rfl⟩
  have hdepth : x₀ t + η (x₀ t) t = 0 := hshore t ht
  have hv₀ : deriv x₀ t = u (x₀ t) t := hvel t ht
  rw [hdepth, Real.sqrt_zero, ← hv₀] at hφ_eq hψ_eq
  exact ⟨hφ_eq, hψ_eq, hdepth, rfl⟩

private lemma continuity_eq_at_shoreline_of_wetDomain {η u : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {t : ℝ}
    (hswe : IsShallowWaterSolution η u (wetDomain η))
    (hdepth0 : x₀ t + η (x₀ t) t = 0)
    (hη_c1 : ContDiffAt ℝ 1 (Function.uncurry η) (x₀ t, t))
    (hu_c1 : ContDiffAt ℝ 1 (Function.uncurry u) (x₀ t, t))
    (hnondeg : 1 + curriedPartialX η (x₀ t) t ≠ 0) :
    curriedPartialY η (x₀ t) t + (x₀ t + η (x₀ t) t) * curriedPartialX u (x₀ t) t +
      (1 + curriedPartialX η (x₀ t) t) * u (x₀ t) t = 0 := by
  obtain ⟨V₁, hV₁_nhds, hV₁_c1⟩ := hη_c1.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨V₂, hV₂_nhds, hV₂_c1⟩ := hu_c1.contDiffOn (m := 1) le_rfl (by simp)
  rcases mem_nhds_iff.mp (inter_mem hV₁_nhds hV₂_nhds) with ⟨W, hW_sub, hW_open, hp_W⟩
  have hηW : ∀ q ∈ W, ContDiffAt ℝ 1 (Function.uncurry η) q := fun q hq ↦
    (hV₁_c1.mono (hW_sub.trans inter_subset_left)).contDiffAt (hW_open.mem_nhds hq)
  have huW : ∀ q ∈ W, ContDiffAt ℝ 1 (Function.uncurry u) q := fun q hq ↦
    (hV₂_c1.mono (hW_sub.trans inter_subset_right)).contDiffAt (hW_open.mem_nhds hq)
  let F : ℝ × ℝ → ℝ := fun q ↦ curriedPartialY η q.1 q.2 +
    (q.1 + η q.1 q.2) * curriedPartialX u q.1 q.2 + (1 + curriedPartialX η q.1 q.2) * u q.1 q.2
  have hF_at : ContinuousAt F (x₀ t, t) :=
    ((continuousOn_curriedPartialY_of_contDiffAt hηW).add
      ((continuousOn_fst.add (hV₁_c1.continuousOn.mono (hW_sub.trans inter_subset_left))).mul
        (continuousOn_curriedPartialX_of_contDiffAt huW)) |>.add
      ((continuousOn_const.add (continuousOn_curriedPartialX_of_contDiffAt hηW)).mul
        (hV₂_c1.continuousOn.mono (hW_sub.trans inter_subset_right)))).continuousAt
      (hW_open.mem_nhds hp_W)
  let d := 1 + curriedPartialX η (x₀ t) t
  let s : ℝ := if 0 < d then 1 else -1
  have hds_pos : 0 < d * s := by
    dsimp only [s]; split_ifs with hd
    · simpa
    · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp hd) hnondeg) (by norm_num)
  let g : ℝ → ℝ := fun r ↦ (x₀ t + s * r) + η (x₀ t + s * r) t
  have hg_deriv : HasDerivAt g (d * s) 0 := by
    have hf : HasDerivAt (fun x' ↦ x' + η x' t) d (x₀ t + s * 0) := by
      rw [mul_zero, add_zero]
      convert (hasDerivAt_id (x₀ t)).add
        (WaterWave.differentiableAt_slice_left (hη_c1.differentiableAt one_ne_zero)).hasDerivAt
        using 1
      · funext x'; rfl
      · simp [d, curriedPartialX_apply]
    have harg : HasDerivAt (fun r ↦ x₀ t + s * r) s 0 := by
      convert (hasDerivAt_const 0 (x₀ t)).add ((hasDerivAt_id 0).const_mul s) using 1
      · funext r; rfl
      · ring
    exact hf.comp 0 harg
  have hslope : Tendsto (fun r ↦ r⁻¹ * g r) (𝓝[>] 0) (𝓝 (d * s)) := by
    have hs0 := (hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv).mono_left
      (nhdsWithin_mono 0 fun r (hr : r ∈ Ioi (0 : ℝ)) ↦ (ne_of_gt hr : r ∈ ({0} : Set ℝ)ᶜ))
    have hg0 : g 0 = 0 := by simpa [g] using hdepth0
    exact hs0.congr' (Eventually.of_forall fun r ↦ by simp only [zero_add, hg0, sub_zero,
      smul_eq_mul])
  have hwet_ev : ∀ᶠ r in 𝓝[>] 0, (x₀ t + s * r, t) ∈ wetDomain η := by
    filter_upwards [hslope (Ioi_mem_nhds hds_pos), self_mem_nhdsWithin] with r hr_pos hr0
    exact pos_of_mul_pos_right hr_pos (inv_pos.mpr hr0).le
  have hpath : Tendsto (fun r ↦ (x₀ t + s * r, t)) (𝓝[>] 0) (𝓝 (x₀ t, t)) := by
    have hc : ContinuousAt (fun r ↦ (x₀ t + s * r, t)) 0 :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).prodMk continuousAt_const
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (hF_at.tendsto.comp hpath)
    (tendsto_const_nhds.congr' (hwet_ev.mono fun r hr ↦ (hswe.continuity hr).symm))

/-- Kinematic shoreline velocity $x_0'(t) = u(x_0(t), t)$ on $[0, T_1]$ ($0 < T_1$) derived from
`IsShallowWaterSolution η u (wetDomain η)` up to $1 + \partial_x \eta(x_0(t), t) \ne 0$. -/
theorem shoreline_velocity_eq_flow_of_wetDomain {η u : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {T₁ t : ℝ}
    (hT₁ : 0 < T₁) (ht : t ∈ Icc 0 T₁) (hswe : IsShallowWaterSolution η u (wetDomain η))
    (hshore : IsShorelineTrajectory η x₀ (Icc 0 T₁)) (hx₀ : DifferentiableAt ℝ x₀ t)
    (hη_c1 : ContDiffAt ℝ 1 (Function.uncurry η) (x₀ t, t))
    (hu_c1 : ContDiffAt ℝ 1 (Function.uncurry u) (x₀ t, t))
    (hnondeg : 1 + curriedPartialX η (x₀ t) t ≠ 0) : deriv x₀ t = u (x₀ t) t :=
  shoreline_velocity_eq_flow_of_Icc hT₁ ht hshore hx₀ (hη_c1.differentiableAt one_ne_zero)
    (continuity_eq_at_shoreline_of_wetDomain hswe (hshore t ht) hη_c1 hu_c1 hnondeg) hnondeg

/-- Derivation of `IsShorelineCGData` on $[0, T_1]$ ($0 < T_1$) from `IsShallowWaterSolution` on
`wetDomain η`, $C^1$ regularity with $1 + \partial_x \eta \ne 0$ along the shoreline,
`IsShorelineTrajectory`, and `IsPhysicalCGTransform`. -/
theorem shoreline_cg_relations_of_swe {η u φ ψ : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {T₁ : ℝ}
    (hT₁ : 0 < T₁) (hswe : IsShallowWaterSolution η u (wetDomain η))
    (hshore : IsShorelineTrajectory η x₀ (Icc 0 T₁)) (hx₀ : ∀ t ∈ Icc 0 T₁, DifferentiableAt ℝ x₀ t)
    (hη_c1 : ∀ t ∈ Icc 0 T₁, ContDiffAt ℝ 1 (Function.uncurry η) (x₀ t, t))
    (hu_c1 : ∀ t ∈ Icc 0 T₁, ContDiffAt ℝ 1 (Function.uncurry u) (x₀ t, t))
    (hnondeg : ∀ t ∈ Icc 0 T₁, 1 + curriedPartialX η (x₀ t) t ≠ 0)
    (hphys : IsPhysicalCGTransform η u φ ψ ((fun t ↦ (x₀ t, t)) '' Icc 0 T₁)) :
    IsShorelineCGData η φ ψ x₀ (Icc 0 T₁) :=
  shoreline_cg_relations hshore (fun t ht ↦ shoreline_velocity_eq_flow_of_wetDomain hT₁ ht hswe
    hshore (hx₀ t ht) (hη_c1 t ht) (hu_c1 t ht) (hnondeg t ht)) hphys

end ShorelineCG

/-! ### Three-Step Explicit Inverse Tsunami Run-up Recovery Algorithm -/

section ThreeStepRecovery

/-- Hodograph shoreline time $\tau(t) = \frac{1}{2}(t - x_0'(t))$ (Step 1 of Section 4). -/
@[expose] noncomputable def shorelineTau (x₀ : ℝ → ℝ) (t : ℝ) : ℝ := (t - deriv x₀ t) / 2

/-- Parametric shoreline wave-energy trace
$\Psi_{\mathrm{param}}(t) = -x_0(t) + \frac{1}{2}x_0'(t)^2$. -/
@[expose] noncomputable def shorelinePsiParam (x₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -x₀ t + (deriv x₀ t) ^ 2 / 2

/-- **Step 1 (implicit form)**: $\psi(0, \tau(t)) = -x_0(t) + \frac{1}{2}x_0'(t)^2$ for
$t \in I$. -/
theorem step1_shoreline_psi_implicit {η φ ψ : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {I : Set ℝ}
    (hdata : IsShorelineCGData η φ ψ x₀ I) {t : ℝ} (ht : t ∈ I) :
    ψ 0 (shorelineTau x₀ t) = shorelinePsiParam x₀ t := by
  obtain ⟨_, hψ, hshore, _⟩ := hdata t ht
  have hη : η (x₀ t) t = -x₀ t := by linarith
  dsimp only [shorelineTau, shorelinePsiParam]; rw [hψ, hη]

/-- Continuity of $t \mapsto \tau(t)$ on $[0, T_1]$ when $x_0$ is $C^2$ near $[0, T_1]$. -/
theorem continuousOn_shorelineTau {x₀ : ℝ → ℝ} {T₁ : ℝ}
    (hx₀ : ∀ t ∈ Icc 0 T₁, ContDiffAt ℝ 2 x₀ t) : ContinuousOn (shorelineTau x₀) (Icc 0 T₁) := by
  have hderiv_cont : ContinuousOn (deriv x₀) (Icc 0 T₁) := fun t ht ↦
    (((hx₀ t ht).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).continuousAt
      |>.continuousWithinAt
  exact (continuousOn_id.sub hderiv_cont).div_const 2

/-- Strict monotonicity of $t \mapsto \tau(t)$ on $[0, T_1]$ when $x_0$ is $C^2$ near $[0, T_1]$
and satisfies $x_0''(t) < 1$ on $(0, T_1)$. -/
theorem strictMonoOn_shorelineTau {x₀ : ℝ → ℝ} {T₁ : ℝ}
    (hx₀ : ∀ t ∈ Icc 0 T₁, ContDiffAt ℝ 2 x₀ t)
    (hacc : ∀ t ∈ Ioo 0 T₁,
      deriv (deriv x₀) t < 1) : StrictMonoOn (shorelineTau x₀) (Icc 0 T₁) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 T₁) (continuousOn_shorelineTau hx₀) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hd1 : ContDiffAt ℝ 1 (deriv x₀) t :=
    ((hx₀ t (Ioo_subset_Icc_self ht)).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  have htau_deriv : HasDerivAt (shorelineTau x₀) ((1 - deriv (deriv x₀) t) / 2) t :=
    ((hasDerivAt_id t).sub (hd1.differentiableAt one_ne_zero).hasDerivAt).div_const 2
  rw [htau_deriv.deriv]; linarith [hacc t ht]

/-- At $t = 0$, zero initial shoreline velocity $x_0'(0) = 0$ gives $\tau(0) = 0$. -/
theorem shorelineTau_zero_of_zero_velocity {x₀ : ℝ → ℝ} (hvel0 : deriv x₀ 0 = 0) :
    shorelineTau x₀ 0 = 0 := by simp [shorelineTau, hvel0]

/-- Intermediate Value Theorem coverage $[0, \tau(T_1)] \subseteq \tau([0, T_1])$ for $0 \le T_1$,
$C^2$ shoreline $x_0$, and $x_0'(0) = 0$. -/
theorem shorelineTau_image_of_subcritical {x₀ : ℝ → ℝ} {T₁ : ℝ}
    (hT₁ : 0 ≤ T₁) (hx₀ : ∀ t ∈ Icc 0 T₁, ContDiffAt ℝ 2 x₀ t) (hvel0 : deriv x₀ 0 = 0) :
    Icc 0 (shorelineTau x₀ T₁) ⊆ shorelineTau x₀ '' Icc 0 T₁ := by
  simpa [shorelineTau_zero_of_zero_velocity hvel0] using
    intermediate_value_Icc hT₁ (continuousOn_shorelineTau hx₀)

/-- Exact equality $\tau([0, T_1]) = [0, \tau(T_1)]$ under $x_0''(t) < 1$ and $x_0'(0) = 0$. -/
theorem shorelineTau_image_eq_of_subcritical {x₀ : ℝ → ℝ} {T₁ : ℝ} (hT₁ : 0 ≤ T₁)
    (hx₀ : ∀ t ∈ Icc 0 T₁, ContDiffAt ℝ 2 x₀ t) (hvel0 : deriv x₀ 0 = 0)
    (hacc : ∀ t ∈ Ioo 0 T₁, deriv (deriv x₀) t < 1) :
    shorelineTau x₀ '' Icc 0 T₁ = Icc 0 (shorelineTau x₀ T₁) := by
  refine Subset.antisymm ?_ (shorelineTau_image_of_subcritical hT₁ hx₀ hvel0)
  have hmono := strictMonoOn_shorelineTau hx₀ hacc
  have h0_mem : (0 : ℝ) ∈ Icc 0 T₁ := ⟨le_rfl, hT₁⟩
  have hT_mem : T₁ ∈ Icc 0 T₁ := ⟨hT₁, le_rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨?_, hmono.monotoneOn ht hT_mem ht.2⟩
  rw [← shorelineTau_zero_of_zero_velocity hvel0]; exact hmono.monotoneOn h0_mem ht ht.1

/-- Inverse physical shoreline time $t = \tau^{-1}(\tau) \in [0, T_1]$. -/
@[expose] noncomputable def shorelineTimeOfTau (x₀ : ℝ → ℝ) (T₁ τ : ℝ) : ℝ :=
  Function.invFunOn (shorelineTau x₀) (Icc 0 T₁) τ

/-- Left-inverse property `shorelineTimeOfTau x₀ T₁ (shorelineTau x₀ t) = t` for $t \in [0, T_1]$.
-/
theorem shorelineTimeOfTau_shorelineTau {x₀ : ℝ → ℝ} {T₁ t : ℝ}
    (hmono : StrictMonoOn (shorelineTau x₀) (Icc 0 T₁)) (ht : t ∈ Icc 0 T₁) :
    shorelineTimeOfTau x₀ T₁ (shorelineTau x₀ t) = t := hmono.injOn.leftInvOn_invFunOn ht

/-- **Step 1 explicit shoreline trace**:
$\Psi_{\mathrm{rec}}(\tau) = -x_0(\tau^{-1}(\tau)) + \frac{1}{2}x_0'(\tau^{-1}(\tau))^2$. -/
@[expose] noncomputable def recoveredShorelinePsi (x₀ : ℝ → ℝ) (T₁ τ : ℝ) : ℝ :=
  shorelinePsiParam x₀ (shorelineTimeOfTau x₀ T₁ τ)

/-- **Step 1 recovery**: along $\tau([0, T_1])$, $\Psi_{\mathrm{rec}}(\tau) = \psi(0, \tau)$. -/
theorem step1_shoreline_psi_recovery {η φ ψ : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {T₁ τ : ℝ}
    (hdata : IsShorelineCGData η φ ψ x₀ (Icc 0 T₁))
    (hmono : StrictMonoOn (shorelineTau x₀) (Icc 0 T₁))
    (hτ : τ ∈ shorelineTau x₀ '' Icc 0 T₁) : recoveredShorelinePsi x₀ T₁ τ = ψ 0 τ := by
  rcases hτ with ⟨t, ht, rfl⟩; dsimp only [recoveredShorelinePsi]
  rw [shorelineTimeOfTau_shorelineTau hmono ht, ← step1_shoreline_psi_implicit hdata ht]

/-- **Step 2 recovered initial wave-energy potential**:
$\psi_{0,\mathrm{rec}}(\sigma) = \frac{2}{\pi}\int_0^{\pi/2}
\Psi_{\mathrm{rec}}(\sigma\sin\theta)\,d\theta$. -/
@[expose] noncomputable def recoveredInitialPsi (x₀ : ℝ → ℝ) (T₁ σ : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), recoveredShorelinePsi x₀ T₁ (σ * Real.sin θ)

/-- Agreement of `recoveredInitialPsi x₀ T₁ σ` with `(2 / Real.pi) * abelTransform ... σ` for
$\sigma > 0$. -/
theorem recoveredInitialPsi_eq_abelTransform {x₀ : ℝ → ℝ} {T₁ σ : ℝ} (hσ : 0 < σ) :
    recoveredInitialPsi x₀ T₁ σ =
      (2 / Real.pi) * abelTransform (recoveredShorelinePsi x₀ T₁) σ := by
  dsimp only [recoveredInitialPsi]; rw [abelTransform_eq_integral_sin hσ]

/-- At $\sigma = 0$, `recoveredInitialPsi x₀ T₁ 0 = recoveredShorelinePsi x₀ T₁ 0`. -/
@[simp]
theorem recoveredInitialPsi_zero (x₀ : ℝ → ℝ) (T₁ : ℝ) :
    recoveredInitialPsi x₀ T₁ 0 = recoveredShorelinePsi x₀ T₁ 0 := by
  dsimp only [recoveredInitialPsi]
  simp only [zero_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-- Automatic continuity of $\psi_{0,\mathrm{rec}}$ on $[0, R]$ whenever $\tau([0, T_1])$ covers
$(0, R)$ and $0$ and $\tau \mapsto \psi(0, \tau)$ is continuous on $[0, R]$. -/
theorem continuousOn_recoveredInitialPsi {η φ ψ : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ} {T₁ R : ℝ}
    (hdata : IsShorelineCGData η φ ψ x₀ (Icc 0 T₁))
    (hmono : StrictMonoOn (shorelineTau x₀) (Icc 0 T₁))
    (hcov : Ioo 0 R ⊆ shorelineTau x₀ '' Icc 0 T₁)
    (hcov0 : 0 ∈ shorelineTau x₀ '' Icc 0 T₁)
    (hψ_cont : ContinuousOn (fun τ ↦ ψ 0 τ) (Icc 0 R)) :
    ContinuousOn (recoveredInitialPsi x₀ T₁) (Icc 0 R) := by
  by_cases hR : 0 ≤ R
  · let clampR : ℝ → ℝ := fun τ ↦ max 0 (min R τ)
    have hker : Continuous (fun p : ℝ × ℝ ↦ ψ 0 (clampR (p.1 * Real.sin p.2))) :=
      (hψ_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun τ ↦ ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩).comp
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
    have hcont_int : Continuous (fun σ ↦
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), ψ 0 (clampR (σ * Real.sin θ))) :=
      continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hker 0 (Real.pi / 2))
    refine hcont_int.continuousOn.congr fun σ hσ ↦ ?_
    dsimp only [recoveredInitialPsi]; congr 1
    refine intervalIntegral.integral_congr_uIoo fun θ hθ ↦ ?_
    rw [uIoo_of_le (by positivity)] at hθ
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
    have hsin_lt : Real.sin θ < 1 := by
      have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [hθ.1, Real.pi_pos]) le_rfl hθ.2
      rwa [Real.sin_pi_div_two] at hlt
    have hclamp_eq : clampR (σ * Real.sin θ) = σ * Real.sin θ := by
      have hmem : σ * Real.sin θ ∈ Icc 0 R :=
        ⟨mul_nonneg hσ.1 hsin_pos.le, by nlinarith [hσ.2, hsin_lt]⟩
      dsimp only [clampR]; rw [min_eq_right hmem.2, max_eq_right hmem.1]
    rw [hclamp_eq]
    rcases eq_or_lt_of_le hσ.1 with rfl | hσ_pos
    · simp only [zero_mul]; exact step1_shoreline_psi_recovery hdata hmono hcov0
    · exact step1_shoreline_psi_recovery hdata hmono
        (hcov ⟨mul_pos hσ_pos hsin_pos, by nlinarith [hσ.2, hsin_lt]⟩)
  · rw [Icc_eq_empty hR]; exact continuousOn_empty _

/-- **Step 2 recovery theorem**: under $u_0 \equiv 0$ and $(0, \sigma) \subseteq \tau([0, T_1])$,
`recoveredInitialPsi x₀ T₁ σ = ψ₀ σ` for $\sigma \in (0, R)$. -/
theorem step2_initial_psi_recovery {η φ ψ : ℝ → ℝ → ℝ} {ψ₀ x₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {T₁ σ R : ℝ} (hU : IsOpen U) (hσ0 : 0 < σ) (hσR : σ < R)
    (hU_sub : Icc 0 R ×ˢ Icc 0 R ⊆ U) (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p) (hsys : IsLinearCGSystem φ ψ U)
    (hφ_zero : ∀ s ∈ Icc 0 R, φ s 0 = 0) (hψ_ic : ∀ s ∈ Icc 0 R, ψ s 0 = ψ₀ s)
    (hdata : IsShorelineCGData η φ ψ x₀ (Icc 0 T₁))
      (hmono : StrictMonoOn (shorelineTau x₀) (Icc 0 T₁))
    (hcov : Ioo 0 σ ⊆ shorelineTau x₀ '' Icc 0 T₁) : recoveredInitialPsi x₀ T₁ σ = ψ₀ σ := by
  rw [recoveredInitialPsi_eq_abelTransform hσ0,
    shoreline_abel_eq_of_zero_velocity hU hσ0 hσR hU_sub hφ hψ hsys hφ_zero hψ_ic]
  congr 1
  rw [abelTransform_def, abelTransform_def, intervalIntegral.integral_of_le hσ0.le,
    intervalIntegral.integral_of_le hσ0.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  rw [step1_shoreline_psi_recovery hdata hmono (hcov hτ)]

/-- **Step 2 full-interval recovery theorem**: without auxiliary continuity assumptions on
`recoveredInitialPsi` or $\psi_0$, `recoveredInitialPsi x₀ T₁ σ = ψ₀ σ` holds on all of $[0, R]$.
-/
theorem step2_initial_psi_recovery_Icc {η φ ψ : ℝ → ℝ → ℝ} {ψ₀ x₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {T₁ R : ℝ} (hR : 0 < R) (hU : IsOpen U) (hU_sub : Icc 0 R ×ˢ Icc 0 R ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p) (hsys : IsLinearCGSystem φ ψ U)
    (hφ_zero : ∀ s ∈ Icc 0 R, φ s 0 = 0) (hψ_ic : ∀ s ∈ Icc 0 R, ψ s 0 = ψ₀ s)
    (hdata : IsShorelineCGData η φ ψ x₀ (Icc 0 T₁))
      (hmono : StrictMonoOn (shorelineTau x₀) (Icc 0 T₁))
    (hcov : Ioo 0 R ⊆ shorelineTau x₀ '' Icc 0 T₁) (hcov0 : 0 ∈ shorelineTau x₀ '' Icc 0 T₁) :
    ∀ σ ∈ Icc 0 R, recoveredInitialPsi x₀ T₁ σ = ψ₀ σ := by
  have hψ0_cont : ContinuousOn (fun τ ↦ ψ 0 τ) (Icc 0 R) := fun τ hτ ↦
    ((hψ (0, τ) (hU_sub ⟨⟨le_rfl, hR.le⟩, hτ⟩)).comp τ
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt
  have hψ_rec_cont := continuousOn_recoveredInitialPsi hdata hmono hcov hcov0 hψ0_cont
  have hψ₀_cont : ContinuousOn ψ₀ (Icc 0 R) := by
    have hψ_slice_U : ContinuousOn (Function.uncurry ψ) (Icc 0 R ×ˢ {0}) := fun p hp ↦
      (hψ p (hU_sub ⟨hp.1, by rw [hp.2]; exact ⟨le_rfl, hR.le⟩⟩)).continuousAt.continuousWithinAt
    exact (hψ_slice_U.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hs ↦ ⟨hs, rfl⟩).congr fun s hs ↦ (hψ_ic s hs).symm
  have heq_Ioo : EqOn (recoveredInitialPsi x₀ T₁) ψ₀ (Ioo 0 R) := fun σ hσ ↦
    step2_initial_psi_recovery hU hσ.1 hσ.2 hU_sub hφ hψ hsys hφ_zero hψ_ic
      hdata hmono ((Ioo_subset_Ioo_right hσ.2.le).trans hcov)
  refine Set.EqOn.of_subset_closure heq_Ioo hψ_rec_cont hψ₀_cont Ioo_subset_Icc_self ?_
  rw [closure_Ioo hR.ne]

/-- **Step 3 recovered initial profile abscissa**
$X_{0,\mathrm{rec}}(\sigma) = \sigma^2 - \psi_{0,\mathrm{rec}}(\sigma)$. -/
@[expose] noncomputable def recoveredInitialProfileX (x₀ : ℝ → ℝ) (T₁ σ : ℝ) : ℝ :=
  σ ^ 2 - recoveredInitialPsi x₀ T₁ σ

/-- Strict monotonicity of $\sigma \mapsto X_{0,\mathrm{rec}}(\sigma)$ on $[0, R]$ when
$\psi_{0,\mathrm{rec}}'(\sigma) < 2\sigma$ on $(0, R)$. -/
theorem strictMonoOn_recoveredInitialProfileX {x₀ : ℝ → ℝ} {T₁ R : ℝ}
    (hψ_cont : ContinuousOn (recoveredInitialPsi x₀ T₁) (Icc 0 R))
    (hψ_diff : ∀ σ ∈ Ioo 0 R, DifferentiableAt ℝ (recoveredInitialPsi x₀ T₁) σ)
    (hcond : ∀ σ ∈ Ioo 0 R, deriv (recoveredInitialPsi x₀ T₁) σ < 2 * σ) :
    StrictMonoOn (recoveredInitialProfileX x₀ T₁) (Icc 0 R) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 R) ((continuousOn_id.pow 2).sub hψ_cont)
    fun σ hσ ↦ ?_
  rw [interior_Icc] at hσ
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ) σ := by
    convert hasDerivAt_pow 2 σ using 1; simp
  have hdx : HasDerivAt (recoveredInitialProfileX x₀ T₁)
      (2 * σ - deriv (recoveredInitialPsi x₀ T₁) σ) σ := hsq.sub (hψ_diff σ hσ).hasDerivAt
  rw [hdx.deriv]; linarith [hcond σ hσ]

/-- Strict monotonicity of $\gamma : [0, R] \to \mathbb{R}$ derived from
`IsInitialProfileMap η₀ γ (Icc 0 R)` and $1 + \eta_0'(\gamma(\sigma)) > 0$ on $(0, R)$. -/
theorem strictMonoOn_gamma_of_nonbreaking {η₀ γ : ℝ → ℝ} {R : ℝ}
    (hγ : IsInitialProfileMap η₀ γ (Icc 0 R)) (hγ_cont : ContinuousOn γ (Icc 0 R))
    (hγ_diff : ∀ σ ∈ Ioo 0 R, DifferentiableAt ℝ γ σ)
    (hη₀_diff : ∀ σ ∈ Ioo 0 R, DifferentiableAt ℝ η₀ (γ σ))
    (hnonbreak : ∀ σ ∈ Ioo 0 R, 0 < 1 + deriv η₀ (γ σ)) : StrictMonoOn γ (Icc 0 R) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 R) hγ_cont fun σ hσ ↦ ?_
  rw [interior_Icc] at hσ
  have hev : (fun s ↦ γ s + η₀ (γ s)) =ᶠ[𝓝 σ] fun s : ℝ ↦ s ^ 2 := by
    filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with s hs; exact hγ s (Ioo_subset_Icc_self hs)
  have hd_lhs : HasDerivAt (fun s ↦ γ s + η₀ (γ s))
      ((1 + deriv η₀ (γ σ)) * deriv γ σ) σ := by
    have hcomp := (hη₀_diff σ hσ).hasDerivAt.comp σ (hγ_diff σ hσ).hasDerivAt
    convert (hγ_diff σ hσ).hasDerivAt.add hcomp using 1
    · funext s; rfl
    · ring
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ) σ := by
    convert hasDerivAt_pow 2 σ using 1; simp
  have h_eq : (1 + deriv η₀ (γ σ)) * deriv γ σ = 2 * σ :=
    (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have h2σ : 0 < 2 * σ := mul_pos two_pos hσ.1
  by_contra hle
  have hle0 : (1 + deriv η₀ (γ σ)) * deriv γ σ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hnonbreak σ hσ).le (not_lt.mp hle)
  linarith

/-- Inverse hodograph coordinate $\Sigma_0(x) = X_{0,\mathrm{rec}}^{-1}(x) \in [0, R]$. -/
@[expose] noncomputable def recoveredSigmaOfX (x₀ : ℝ → ℝ) (T₁ R x : ℝ) : ℝ :=
  Function.invFunOn (recoveredInitialProfileX x₀ T₁) (Icc 0 R) x

/-- **Step 3 explicit reconstructed initial free-surface elevation**
$\eta_{0,\mathrm{rec}}(x) = \psi_{0,\mathrm{rec}}(\Sigma_0(x))$. -/
@[expose] noncomputable def recoveredInitialEta (x₀ : ℝ → ℝ) (T₁ R x : ℝ) : ℝ :=
  recoveredInitialPsi x₀ T₁ (recoveredSigmaOfX x₀ T₁ R x)

/-- **Step 3 implicit consistency**: when $X_{0,\mathrm{rec}}$ is strictly monotone on $[0, R]$,
evaluating $\eta_{0,\mathrm{rec}}$ at $x = X_{0,\mathrm{rec}}(\sigma)$ gives
$\eta_{0,\mathrm{rec}}(x) = \psi_{0,\mathrm{rec}}(\sigma)$ and
$\sigma = \sqrt{x + \eta_{0,\mathrm{rec}}(x)}$. -/
theorem step3_implicit_initial_eta {x₀ : ℝ → ℝ} {T₁ R σ : ℝ}
    (hmonoX : StrictMonoOn (recoveredInitialProfileX x₀ T₁) (Icc 0 R)) (hσ : σ ∈ Icc 0 R) :
    let x := recoveredInitialProfileX x₀ T₁ σ
    recoveredSigmaOfX x₀ T₁ R x = σ ∧
      recoveredInitialEta x₀ T₁ R x = recoveredInitialPsi x₀ T₁ σ ∧
      x + recoveredInitialEta x₀ T₁ R x = σ ^ 2 ∧
      Real.sqrt (x + recoveredInitialEta x₀ T₁ R x) = σ := by
  intro x
  have hsig : recoveredSigmaOfX x₀ T₁ R x = σ := hmonoX.injOn.leftInvOn_invFunOn hσ
  have heta : recoveredInitialEta x₀ T₁ R x = recoveredInitialPsi x₀ T₁ σ := by
    dsimp only [recoveredInitialEta]; rw [hsig]
  have hsum : x + recoveredInitialEta x₀ T₁ R x = σ ^ 2 := by
    rw [heta]; dsimp only [x, recoveredInitialProfileX]; ring
  refine ⟨hsig, heta, hsum, ?_⟩; rw [hsum, Real.sqrt_sq hσ.1]

/-- **Step 3 explicit recovery theorem**: whenever $\gamma$ satisfies `IsInitialProfileMap`,
$X_{0,\mathrm{rec}}$ is strictly monotone on $[0, R]$, and
$\psi_{0,\mathrm{rec}}(\sigma) = \eta_0(\gamma(\sigma))$ on $[0, R]$,
$\eta_{0,\mathrm{rec}}(x) = \eta_0(x)$ for every $x \in \gamma([0, R])$. -/
theorem step3_explicit_initial_eta {η₀ γ x₀ : ℝ → ℝ} {T₁ R : ℝ}
    (hγ : IsInitialProfileMap η₀ γ (Icc 0 R))
    (hmonoX : StrictMonoOn (recoveredInitialProfileX x₀ T₁) (Icc 0 R))
    (hψ_rec : ∀ σ ∈ Icc 0 R, recoveredInitialPsi x₀ T₁ σ = η₀ (γ σ)) :
    (∀ σ ∈ Icc 0 R, recoveredInitialProfileX x₀ T₁ σ = γ σ) ∧
      (∀ x ∈ γ '' Icc 0 R, recoveredInitialEta x₀ T₁ R x = η₀ x) := by
  have hX_eq : ∀ σ ∈ Icc 0 R, recoveredInitialProfileX x₀ T₁ σ = γ σ := fun σ hσ ↦ by
    dsimp only [recoveredInitialProfileX]; rw [hψ_rec σ hσ]; linarith [hγ σ hσ]
  refine ⟨hX_eq, ?_⟩
  rintro x ⟨σ, hσ, rfl⟩; rw [← hX_eq σ hσ]
  have hstep := step3_implicit_initial_eta hmonoX hσ; dsimp only at hstep
  rw [hstep.2.1, hψ_rec σ hσ, hX_eq σ hσ]

/-- **Complete end-to-end inverse tsunami run-up recovery theorem** (`arXiv:2304.04975v1`,
Section 4): reconstructs $\Psi$, $\psi_0$, and $\eta_0$ identically without auxiliary continuity
assumptions. -/
theorem inverse_tsunami_runup_recovery {η φ ψ : ℝ → ℝ → ℝ} {η₀ γ x₀ : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {T₁ R : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hU_sub : Icc 0 R ×ˢ Icc 0 R ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hsys : IsLinearCGSystem φ ψ U) (hγ : IsInitialProfileMap η₀ γ (Icc 0 R))
    (hγ_mono : StrictMonoOn γ (Icc 0 R)) (hφ_zero : ∀ s ∈ Icc 0 R, φ s 0 = 0)
    (hψ_ic : ∀ s ∈ Icc 0 R, ψ s 0 = η₀ (γ s)) (hdata : IsShorelineCGData η φ ψ x₀ (Icc 0 T₁))
    (hx₀ : ∀ t ∈ Icc 0 T₁, ContDiffAt ℝ 2 x₀ t) (hacc : ∀ t ∈ Ioo 0 T₁, deriv (deriv x₀) t < 1)
    (hcov : Ioo 0 R ⊆ shorelineTau x₀ '' Icc 0 T₁) (hcov0 : 0 ∈ shorelineTau x₀ '' Icc 0 T₁) :
    (∀ τ ∈ shorelineTau x₀ '' Icc 0 T₁, recoveredShorelinePsi x₀ T₁ τ = ψ 0 τ) ∧
      (∀ σ ∈ Icc 0 R, recoveredInitialPsi x₀ T₁ σ = η₀ (γ σ)) ∧
      (∀ x ∈ γ '' Icc 0 R, recoveredInitialEta x₀ T₁ R x = η₀ x) := by
  have hmonoTau := strictMonoOn_shorelineTau hx₀ hacc
  have hstep1 : ∀ τ ∈ shorelineTau x₀ '' Icc 0 T₁, recoveredShorelinePsi x₀ T₁ τ = ψ 0 τ :=
    fun _ hτ ↦ step1_shoreline_psi_recovery hdata hmonoTau hτ
  have hstep2 : ∀ σ ∈ Icc 0 R, recoveredInitialPsi x₀ T₁ σ = η₀ (γ σ) :=
    step2_initial_psi_recovery_Icc hR hU hU_sub hφ hψ hsys hφ_zero hψ_ic
      hdata hmonoTau hcov hcov0
  have hX_eq : EqOn (recoveredInitialProfileX x₀ T₁) γ (Icc 0 R) := fun σ hσ ↦ by
    dsimp only [recoveredInitialProfileX]; rw [hstep2 σ hσ]; linarith [hγ σ hσ]
  have hmonoX : StrictMonoOn (recoveredInitialProfileX x₀ T₁) (Icc 0 R) :=
    fun a ha b hb hab ↦ by rw [hX_eq ha, hX_eq hb]; exact hγ_mono ha hb hab
  exact ⟨hstep1, hstep2, (step3_explicit_initial_eta hγ hmonoX hstep2).2⟩

/-- **End-to-end physical shallow-water inverse run-up recovery theorem**: starting from
`IsShallowWaterSolution η u (wetDomain η)`, $C^1$ nondegenerate `IsShorelineTrajectory`,
`IsPhysicalCGTransform`, `HasStandardInitialData η u η₀ (fun _ ↦ 0) I`, monotone
`IsInitialProfileMap η₀ γ (Icc 0 R)`, subcritical $x_0'' < 1$, and $R \le \tau(T_1)$,
reconstructs $\Psi$, $\psi_0$, and $\eta_0$ identically. -/
theorem inverse_tsunami_runup_recovery_of_swe {η u φ ψ : ℝ → ℝ → ℝ} {η₀ γ x₀ : ℝ → ℝ}
    {U Ω : Set (ℝ × ℝ)} {I : Set ℝ} {T₁ R : ℝ}
    (hR : 0 < R) (hT₁ : 0 < T₁) (hU : IsOpen U) (hU_sub : Icc 0 R ×ˢ Icc 0 R ⊆ U)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry φ) p)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p) (hsys : IsLinearCGSystem φ ψ U)
    (hswe : IsShallowWaterSolution η u (wetDomain η))
    (hshore : IsShorelineTrajectory η x₀ (Icc 0 T₁))
    (hx₀ : ∀ t ∈ Icc 0 T₁, ContDiffAt ℝ 2 x₀ t) (hacc : ∀ t ∈ Ioo 0 T₁, deriv (deriv x₀) t < 1)
    (hη_c1 : ∀ t ∈ Icc 0 T₁, ContDiffAt ℝ 1 (Function.uncurry η) (x₀ t, t))
    (hu_c1 : ∀ t ∈ Icc 0 T₁, ContDiffAt ℝ 1 (Function.uncurry u) (x₀ t, t))
    (hnondeg : ∀ t ∈ Icc 0 T₁, 1 + curriedPartialX η (x₀ t) t ≠ 0)
    (hic : HasStandardInitialData η u η₀ (fun _ ↦ 0) I) (hx₀_mem : x₀ 0 ∈ I)
    (hγ : IsInitialProfileMap η₀ γ (Icc 0 R)) (hγ_mono : StrictMonoOn γ (Icc 0 R))
    (hγ_mem : ∀ σ ∈ Icc 0 R, γ σ ∈ I) (hphys : IsPhysicalCGTransform η u φ ψ Ω)
    (hΩ_shore : (fun t ↦ (x₀ t, t)) '' Icc 0 T₁ ⊆ Ω)
    (hΩ_init : (fun σ ↦ (γ σ, 0)) '' Icc 0 R ⊆ Ω) (hR_tau : R ≤ shorelineTau x₀ T₁) :
    (∀ τ ∈ shorelineTau x₀ '' Icc 0 T₁, recoveredShorelinePsi x₀ T₁ τ = ψ 0 τ) ∧
      (∀ σ ∈ Icc 0 R, recoveredInitialPsi x₀ T₁ σ = η₀ (γ σ)) ∧
      (∀ x ∈ γ '' Icc 0 R, recoveredInitialEta x₀ T₁ R x = η₀ x) := by
  have hdata := shoreline_cg_relations_of_swe hT₁ hswe hshore
    (fun t ht ↦ (hx₀ t ht).differentiableAt two_ne_zero) hη_c1 hu_c1 hnondeg
    fun q hq ↦ hphys q (hΩ_shore hq)
  have h0_mem : (0 : ℝ) ∈ Icc 0 T₁ := ⟨le_rfl, hT₁.le⟩
  have hvel0 : deriv x₀ 0 = 0 :=
    (shoreline_velocity_eq_flow_of_wetDomain hT₁ h0_mem hswe hshore
      ((hx₀ 0 h0_mem).differentiableAt two_ne_zero) (hη_c1 0 h0_mem) (hu_c1 0 h0_mem)
      (hnondeg 0 h0_mem)).trans (hic.u_zero hx₀_mem)
  have hcov0 : 0 ∈ shorelineTau x₀ '' Icc 0 T₁ :=
    ⟨0, h0_mem, shorelineTau_zero_of_zero_velocity hvel0⟩
  have hsub : Ioo 0 R ⊆ Icc 0 (shorelineTau x₀ T₁) := fun _ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans hR_tau⟩
  have hcov := hsub.trans (shorelineTau_image_of_subcritical hT₁.le hx₀ hvel0)
  have hzero_ic := (hasCGInitialData_of_zero_velocity (φ := φ) (ψ := ψ) (η₀ := η₀)
    (γ := γ) (S := Icc 0 R) (fun _ ↦ rfl)).mp
    (hasCGInitialData_of_physicalCGTransform (fun _ hσ ↦ hσ.1) hγ hic hγ_mem
      fun q hq ↦ hphys q (hΩ_init hq))
  exact inverse_tsunami_runup_recovery hR hU hU_sub hφ hψ hsys hγ hγ_mono
    (fun s hs ↦ (hzero_ic s hs).1) (fun s hs ↦ (hzero_ic s hs).2) hdata hx₀ hacc hcov hcov0

end ThreeStepRecovery

/-! ### Non-Vacuous Analytical Parabolic Run-up Joint Witness -/

section ParabolicRunupWitness

/-- **Non-vacuous joint-satisfiability theorem**: on the analytical parabolic run-up wave
$\eta(x, t) = -\frac{1}{5}x + \frac{4}{5} - \frac{2}{25}t^2$, $u(x, t) = \frac{1}{5}t$,
$x_0(t) = -1 + \frac{1}{10}t^2$, with $\varphi(\sigma, \tau) = \frac{1}{2}\tau$,
$\psi(\sigma, \tau) = -\frac{1}{4}\sigma^2 - \frac{1}{2}\tau^2 + 1$,
$\eta_0(x) = -\frac{1}{5}x + \frac{4}{5}$, $u_0(x) = 0$, $\gamma(\sigma) = \frac{5}{4}\sigma^2 - 1$,
$T_1 = 5$, and $R = 1$, every physical, hodograph, Jacobian, and recovery predicate holds
simultaneously across $[-1, 1/4]$. -/
theorem parabolic_runup_joint_witness :
    let η := affineBeachEta (-1 / 5) (4 / 5) 0
    let u := affineBeachU (-1 / 5) 0
    let x₀ := affineBeachShoreline (-1 / 5) (4 / 5) 0
    let φ := quadCGPhi (1 / 2)
    let ψ := quadCGPsi (1 / 2) 1
    let η₀ : ℝ → ℝ := fun x ↦ (-1 / 5) * x + 4 / 5
    let u₀ : ℝ → ℝ := fun _ ↦ 0
    let γ : ℝ → ℝ := fun σ ↦ (5 / 4) * σ ^ 2 - 1
    IsShallowWaterSolution η u Set.univ ∧
      (∀ p ∈ wetDomain η,
        deriv (fun s ↦ totalDepth η p.1 s) p.2 +
          deriv (fun y ↦ totalDepth η y p.2 * u y p.2) p.1 = 0 ∧
        deriv (fun s ↦ totalDepth η p.1 s * u p.1 s) p.2 +
          deriv (fun y ↦ totalDepth η y p.2 * u y p.2 ^ 2 +
            (1 : ℝ) / 2 * totalDepth η y p.2 ^ 2) p.1 +
          1 * totalDepth η p.1 p.2 * deriv (fun y : ℝ ↦ -y) p.1 = 0) ∧
      IsShorelineTrajectory η x₀ Set.univ ∧
      HasStandardInitialData η u η₀ u₀ Set.univ ∧
      IsCarrierGreenspanTransform η u φ ψ Set.univ ∧
      IsPhysicalCGTransform η u φ ψ {p : ℝ × ℝ | 0 ≤ totalDepth η p.1 p.2} ∧
      IsLinearCGSystem φ ψ Set.univ ∧
      IsCylindricalWaveSolution ψ {p : ℝ × ℝ | 0 < p.1} ∧
      (∀ p : ℝ × ℝ, 0 < p.1 → 0 < cgJacobian φ ψ p.1 p.2) ∧
      IsShorelineCGData η φ ψ x₀ (Icc 0 5) ∧
      IsInitialProfileMap η₀ γ (Icc 0 1) ∧
      StrictMonoOn γ (Icc 0 1) ∧
      HasCGInitialData φ ψ η₀ u₀ γ (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 5, deriv (deriv x₀) t < 1) ∧
      (∀ σ ∈ Ioo (0 : ℝ) 1, deriv (recoveredInitialPsi x₀ 5) σ < 2 * σ) ∧
      (∀ τ ∈ shorelineTau x₀ '' Icc 0 5, recoveredShorelinePsi x₀ 5 τ = ψ 0 τ) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, recoveredInitialPsi x₀ 5 σ = η₀ (γ σ)) ∧
      (∀ x ∈ Icc (-1 : ℝ) (1 / 4), recoveredInitialEta x₀ 5 1 x = η₀ x) := by
  intro η u x₀ φ ψ η₀ u₀ γ
  have hη_ev : ∀ x t, η x t =
    (-1 / 5) * x + 4 / 5 - (1 + -1 / 5) * (0 * t - (-1 / 5) * t ^ 2 / 2) :=
    fun _ _ ↦ rfl
  have hu_ev : ∀ x t, u x t = 0 - (-1 / 5) * t := fun _ _ ↦ rfl
  have hx₀_ev : ∀ t, x₀ t = 0 * t - (-1 / 5) * t ^ 2 / 2 - (4 / 5) / (1 + -1 / 5) := fun _ ↦ rfl
  have hφ_ev : ∀ σ τ, φ σ τ = (1 / 2) * τ := fun _ _ ↦ rfl
  have hψ_ev : ∀ σ τ, ψ σ τ = -(1 / 2 / 2) * σ ^ 2 - (1 / 2) * τ ^ 2 + 1 := fun _ _ ↦ rfl
  have hswe := isShallowWaterSolution_affineBeach (-1 / 5) (4 / 5) 0
  have hswe_wet : IsShallowWaterSolution η u (wetDomain η) := hswe.mono (subset_univ _)
  have hshore : IsShorelineTrajectory η x₀ Set.univ :=
    isShorelineTrajectory_affineBeach (by norm_num)
  have hic := hasStandardInitialData_affineBeach (-1 / 5) (4 / 5) 0
  have hcg : IsCarrierGreenspanTransform η u φ ψ Set.univ := fun ⟨σ, τ⟩ _ ↦ by
    simp only [cgPhysicalX_apply, cgPhysicalT_apply, hη_ev, hu_ev, hφ_ev, hψ_ev]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hphys : IsPhysicalCGTransform η u φ ψ {p : ℝ × ℝ | 0 ≤ totalDepth η p.1 p.2} := by
    rintro ⟨x, t⟩ hnn
    have hnn' : 0 ≤ x + η x t := hnn
    refine ⟨hnn', by rw [hφ_ev, hu_ev]; ring, by rw [hψ_ev, Real.sq_sqrt hnn', hη_ev, hu_ev]; ring⟩
  have hsys := isLinearCGSystem_quadCG (1 / 2) 1
  have hwave := isCylindricalWaveSolution_quadCG (1 / 2) 1
  have hφ_c2 : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), ContDiffAt ℝ 2 (Function.uncurry φ) p := fun _ _ ↦ by
    rw [show Function.uncurry φ = fun q : ℝ × ℝ ↦ (1 / 2) * q.2 from rfl]
    exact contDiffAt_const.mul contDiffAt_snd
  have hψ_c2 : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)), ContDiffAt ℝ 2 (Function.uncurry ψ) p := fun p _ ↦ by
    rw [show Function.uncurry ψ = fun q : ℝ × ℝ ↦
      -(1 / 2 / 2) * q.1 ^ 2 - (1 / 2) * q.2 ^ 2 + 1 from rfl]
    exact ((contDiffAt_const.mul (contDiffAt_id.pow 2)).comp p contDiffAt_fst).sub
      ((contDiffAt_const.mul (contDiffAt_id.pow 2)).comp p contDiffAt_snd) |>.add contDiffAt_const
  have hjac : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < cgJacobian φ ψ p.1 p.2 := by
    rintro ⟨σ, τ⟩ hσ
    have hlin := hsys (σ, τ) trivial
    rw [cgJacobian_eq_of_isLinearCGSystem ((hφ_c2 (σ, τ) trivial).differentiableAt two_ne_zero)
      ((hψ_c2 (σ, τ) trivial).differentiableAt two_ne_zero) hlin.1 hlin.2]
    have hφx : curriedPartialX φ σ τ = 0 := by rw [curriedPartialX_apply]; exact deriv_const σ _
    have hφy : curriedPartialY φ σ τ = 1 / 2 := by
      have hd : HasDerivAt (fun τ' ↦ φ σ τ') (1 / 2) τ := by
        convert (hasDerivAt_id τ).const_mul (1 / 2 : ℝ) using 1
        · funext τ'; rw [hφ_ev]; rfl
        · ring
      exact (curriedPartialY_apply φ σ τ).symm ▸ hd.deriv
    rw [hφx, hφy]; nlinarith
  have hx₀_deriv : ∀ t : ℝ, deriv x₀ t = (1 / 5) * t := fun t ↦
    (by convert (((hasDerivAt_pow 2 t).const_mul (1 / 10 : ℝ)).sub_const 1) using 1
        · funext s; rw [hx₀_ev]; ring
        · simp; ring : HasDerivAt x₀ ((1 / 5) * t) t).deriv
  have hx₀_d2 : ∀ t : ℝ, deriv (deriv x₀) t = 1 / 5 := fun t ↦ by
    rw [show deriv x₀ = fun s ↦ (1 / 5) * s from funext hx₀_deriv]
    exact (by convert (hasDerivAt_id t).const_mul (1 / 5 : ℝ) using 1 <;> simp :
      HasDerivAt (fun s : ℝ ↦ (1 / 5) * s) (1 / 5) t).deriv
  have hx₀_c2 : ∀ t ∈ Icc (0 : ℝ) 5, ContDiffAt ℝ 2 x₀ t := fun t _ ↦ by
    rw [show x₀ = fun s : ℝ ↦ (1 / 10) * s ^ 2 - 1 from funext fun s ↦ by rw [hx₀_ev]; ring]
    exact (contDiffAt_const.mul (contDiffAt_id.pow 2)).sub contDiffAt_const
  have hη_c1 : ∀ t ∈ Icc (0 : ℝ) 5, ContDiffAt ℝ 1 (Function.uncurry η) (x₀ t, t) := fun t _ ↦ by
    rw [show Function.uncurry η = fun q : ℝ × ℝ ↦ (-1 / 5) * q.1 + 4 / 5 - (2 / 25) * q.2 ^ 2 from
      by ext ⟨x, s⟩; change η x s = _; rw [hη_ev]; ring]
    exact ((contDiffAt_const.mul contDiffAt_fst).add contDiffAt_const).sub
      (contDiffAt_const.mul (contDiffAt_snd.pow 2))
  have hu_c1 : ∀ t ∈ Icc (0 : ℝ) 5, ContDiffAt ℝ 1 (Function.uncurry u) (x₀ t, t) := fun t _ ↦ by
    rw [show Function.uncurry u = fun q : ℝ × ℝ ↦ (1 / 5) * q.2 from by
      ext ⟨x, s⟩; change u x s = _; rw [hu_ev]; ring]
    exact contDiffAt_const.mul contDiffAt_snd
  have hnondeg : ∀ t ∈ Icc (0 : ℝ) 5, 1 + curriedPartialX η (x₀ t) t ≠ 0 := fun t _ ↦ by
    have hd : HasDerivAt (fun x' ↦ η x' t) (-1 / 5) (x₀ t) := by
      convert ((hasDerivAt_id (x₀ t)).const_mul (-1 / 5 : ℝ)).add_const
        (4 / 5 - (2 / 25) * t ^ 2) using 1
      · funext x'; rw [hη_ev]; dsimp; ring
      · simp
    rw [curriedPartialX_apply, hd.deriv]; norm_num
  have hΩ_shore : (fun t ↦ (x₀ t, t)) '' Icc 0 5 ⊆ {p : ℝ × ℝ | 0 ≤ totalDepth η p.1 p.2} := by
    rintro _ ⟨t, _, rfl⟩; change 0 ≤ x₀ t + η (x₀ t) t; rw [hshore t trivial]
  have hdata := shoreline_cg_relations_of_swe (by norm_num) hswe_wet (fun t _ ↦ hshore t trivial)
    (fun t ht ↦ (hx₀_c2 t ht).differentiableAt two_ne_zero) hη_c1 hu_c1 hnondeg
    fun q hq ↦ hphys q (hΩ_shore hq)
  have hγ_map : IsInitialProfileMap η₀ γ (Icc 0 1) := fun σ _ ↦ by dsimp [η₀, γ]; ring
  have hγ_mono : StrictMonoOn γ (Icc 0 1) := by
    refine strictMonoOn_gamma_of_nonbreaking hγ_map
      ((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).continuousOn
      (fun σ _ ↦ ((differentiableAt_id.pow 2).const_mul (5 / 4 : ℝ)).sub (differentiableAt_const 1))
      (fun σ _ ↦ (differentiableAt_id.const_mul (-1 / 5 : ℝ)).add (differentiableAt_const (4 / 5)))
      fun σ _ ↦ ?_
    have hd : HasDerivAt η₀ (-1 / 5) (γ σ) := by
      convert ((hasDerivAt_id (γ σ)).const_mul (-1 / 5 : ℝ)).add_const (4 / 5) using 1
      · funext x; dsimp [η₀]
      · simp
    rw [hd.deriv]; norm_num
  have hcg_ic : HasCGInitialData φ ψ η₀ u₀ γ (Icc 0 1) :=
    (hasCGInitialData_of_zero_velocity (fun _ ↦ rfl)).mpr fun σ _ ↦ by
      rw [hφ_ev, hψ_ev]; dsimp [η₀, γ]; constructor <;> ring
  have hΩ_init : (fun σ ↦ (γ σ, 0)) '' Icc 0 1 ⊆ {p : ℝ × ℝ | 0 ≤ totalDepth η p.1 p.2} := by
    rintro _ ⟨σ, hσ, rfl⟩; change 0 ≤ γ σ + η (γ σ) 0
    have h1 : η (γ σ) 0 = η₀ (γ σ) := (hic (γ σ) trivial).1
    rw [h1, hγ_map σ hσ]; exact sq_nonneg σ
  have hR_tau : (1 : ℝ) ≤ shorelineTau x₀ 5 := by
    dsimp only [shorelineTau]; rw [hx₀_deriv 5]; norm_num
  have hrec := inverse_tsunami_runup_recovery_of_swe (by norm_num) (by norm_num) isOpen_univ
    (subset_univ _) hφ_c2 hψ_c2 hsys hswe_wet (fun t _ ↦ hshore t trivial) hx₀_c2
    (fun t _ ↦ by rw [hx₀_d2 t]; norm_num) hη_c1 hu_c1 hnondeg hic trivial hγ_map hγ_mono
    (fun _ _ ↦ trivial) hphys hΩ_shore hΩ_init hR_tau
  have hψ_rec_diff : ∀ σ ∈ Ioo (0 : ℝ) 1, deriv (recoveredInitialPsi x₀ 5) σ < 2 * σ :=
    fun σ hσ ↦ by
    have hev : (fun s : ℝ ↦ -(1 / 4) * s ^ 2 + 1) =ᶠ[𝓝 σ] recoveredInitialPsi x₀ 5 := by
      filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with s hs
      rw [hrec.2.1 s (Ioo_subset_Icc_self hs)]; dsimp [η₀, γ]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ -(1 / 4) * s ^ 2 + 1) (-(1 / 2) * σ) σ := by
      convert ((hasDerivAt_pow 2 σ).const_mul (-(1 / 4 : ℝ))).add_const 1 using 1; simp; ring
    rw [(hd.congr_of_eventuallyEq hev.symm).deriv]; linarith [hσ.1]
  have h_img : Icc (-1 : ℝ) (1 / 4) ⊆ γ '' Icc 0 1 := fun x hx ↦
    ⟨Real.sqrt ((4 / 5) * (x + 1)), ⟨Real.sqrt_nonneg _,
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [hx.2]⟩⟩,
      by dsimp [γ]; rw [Real.sq_sqrt (by linarith [hx.1])]; ring⟩
  refine ⟨hswe, fun p hp ↦ hswe_wet.pdeShallowWater hp, hshore, hic, hcg, hphys, hsys, hwave,
    hjac, hdata, hγ_map, hγ_mono, hcg_ic, fun t _ ↦ by rw [hx₀_d2 t]; norm_num, hψ_rec_diff,
    hrec.1, hrec.2.1, fun x hx ↦ hrec.2.2 x (h_img hx)⟩

end ParabolicRunupWitness

end Papers.arxiv_2304_04975
