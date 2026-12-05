module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Calin Iulian Martin, "Liouville-type results for time-dependent stratified water flows over
variable bottom in the \beta-plane approximation", arXiv:2310.06937 (Physics of Fluids, 2023,
DOI 10.1063/5.0156126), https://arxiv.org/abs/2310.06937. Original paper copyright (c) 2023
Calin Iulian Martin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2310_06937.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# Vorticity Equation, Harmonicity, and Spatial Constancy in a Single $\beta$-Plane Layer

This module establishes the core PDE reduction for a single layer `U(t)` of a three-dimensional
incompressible water flow in the equatorial $\beta$-plane approximation under the assumption of
constant vorticity:

1. **Vorticity equation (`\label{vort_eq}`)**: Eliminating the pressure between the three Euler
   momentum equations (`\label{Euler_eq}`) under constant vorticity $\Omega = (\Omega_1, \Omega_2,
   \Omega_3)$ yields the linear system
   $$\Omega_1 u_x + (\Omega_2 + 2\omega) u_y + (\Omega_3 + \beta y) u_z = 0,$$
   $$\Omega_1 v_x + (\Omega_2 + 2\omega) v_y + (\Omega_3 + \beta y) v_z = 0,$$
   $$\Omega_1 w_x + (\Omega_2 + 2\omega) w_y + (\Omega_3 + \beta y) w_z = \beta v.$$
2. **Harmonicity and real-analyticity**: From $\nabla \cdot \mathbf{u} = 0$ and
   $\nabla \times \mathbf{u} = \Omega_0$ (constant), every velocity component $u, v, w$ is harmonic
   on `U(t)`, hence real-analytic and $C^\infty$ on `U(t)` via
   `InnerProductSpace.HarmonicOnNhd.analyticOnNhd`.
3. **Vanishing of all second spatial derivatives (`\label{u_yz}`–`\label{u_xx}`)**: Applying
   $\Delta$ to the vorticity equations gives $u_{yz} = v_{yz} = w_{yz} = 0$, followed by
   $w_{yx} = w_{yy} = w_{yz} = 0$, $w_z = v_y$, $w_{zz} = v_{yy} = 0$, $u_{xz} = u_{xy} = 0$,
   $u_{zz} = w_{xz} = 0$, and $u_{xx} = u_{yy} = 0$ (covering all cases $\Omega_1 \neq 0$,
   $\Omega_1 = 0 \land \Omega_2 + 2\omega \neq 0$, and $\Omega_1 = 0 \land \Omega_2 + 2\omega = 0$).
4. **Spatial constancy and vanishing of `v` (`\label{v=0}`)**: On any horizontally unbounded
   connected finite-depth layer $U(t) = \{(x, y, z) : h_-(x, y, t) < z < h_+(x, y, t)\}$,
   boundedness of $(u, v, w)$ with constant spatial gradients $\nabla u, \nabla v, \nabla w$
   forces $u, v, w$ to be spatially constant (functions of $t$ alone) and $v \equiv 0$, hence
   $\Omega_0 = 0$.

## Main declarations

* `Papers.arxiv_2310_06937.harmonicOnNhd_of_div_zero_curl_const`: harmonicity of velocity
  components for constant-vorticity incompressible flows.
* `Papers.arxiv_2310_06937.IsBetaPlaneEulerLayer.vorticity_eq`: the three components of the
  vorticity equation (Eq. (2.11)) derived by pressure elimination.
* `Papers.arxiv_2310_06937.IsBetaPlaneEulerLayer.second_pderiv_eq_zero`: vanishing of all second
  spatial partial derivatives of $u, v, w$ on a connected open layer.
* `Papers.arxiv_2310_06937.IsBetaPlaneEulerLayer.velocity_spatial_const_and_v_eq_zero`: spatial
  constancy $u(x,y,z,t) = u(t)$, $w(x,y,z,t) = w(t)$, and $v(x,y,z,t) = 0$ for bounded
  constant-vorticity solutions on a horizontally unbounded layer `layerOpen hLow hHigh`.
* `Papers.arxiv_2310_06937.hasConstantVorticity_of_spatial_const`: the converse direction of
  the first equivalence in Theorem 2.1.

## Source correspondence

* `Liouville_interface_betaplane_archiv_version.tex`, proof of
  Theorem 2.1 (lines 267–337):
  * Eq. (2.11): `IsBetaPlaneEulerLayer.vorticity_eq`.
  * Eqs. (2.12)–(2.21): `IsBetaPlaneEulerLayer.second_pderiv_eq_zero`.
  * Eq. (2.24) and first equivalence of Theorem 2.1:
    `IsBetaPlaneEulerLayer.velocity_spatial_const_and_v_eq_zero`,
    `hasConstantVorticity_of_spatial_const`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Set Filter InnerProductSpace Laplacian

namespace Papers.«arxiv_2310_06937»

/-! ### Section 1: Harmonicity and $C^\infty$ regularity of constant-vorticity flows -/

section Harmonicity

variable {U : Set Vec3} {u v w : Vec3 → ℝ}

/-- If `(u, v, w)` is `C²`, divergence-free, and has constant curl on an open set `U`, then
`u`, `v`, and `w` are harmonic on a neighborhood of `U`. -/
theorem harmonicOnNhd_of_div_zero_curl_const (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U)
    (hdiv : ∀ p ∈ U, div3 u v w p = 0)
    (hcurl : ∃ Ω₀ : Vec3, ∀ p ∈ U, curl3 u v w p = Ω₀) :
    HarmonicOnNhd u U ∧ HarmonicOnNhd v U ∧ HarmonicOnNhd w U := by
  obtain ⟨Ω₀, hΩ⟩ := hcurl
  have hmem : ∀ p ∈ U, U ∈ 𝓝 p := fun p hp ↦ hU.mem_nhds hp
  have hu2 : ∀ p ∈ U, ContDiffAt ℝ 2 u p := fun p hp ↦ (hu p hp).contDiffAt (hmem p hp)
  have hv2 : ∀ p ∈ U, ContDiffAt ℝ 2 v p := fun p hp ↦ (hv p hp).contDiffAt (hmem p hp)
  have hw2 : ∀ p ∈ U, ContDiffAt ℝ 2 w p := fun p hp ↦ (hw p hp).contDiffAt (hmem p hp)
  have hdiv_ev : ∀ p ∈ U, (fun q ↦ pderiv 0 u q + pderiv 1 v q + pderiv 2 w q) =ᶠ[𝓝 p] 0 := by
    intro p hp
    filter_upwards [hmem p hp] with q hq
    exact hdiv q hq
  have hcurl0_ev : ∀ p ∈ U, (fun q ↦ pderiv 1 w q - pderiv 2 v q) =ᶠ[𝓝 p] fun _ ↦ Ω₀ 0 := by
    intro p hp
    filter_upwards [hmem p hp] with q hq
    exact congrArg (fun r : Vec3 ↦ r 0) (hΩ q hq)
  have hcurl1_ev : ∀ p ∈ U, (fun q ↦ pderiv 2 u q - pderiv 0 w q) =ᶠ[𝓝 p] fun _ ↦ Ω₀ 1 := by
    intro p hp
    filter_upwards [hmem p hp] with q hq
    exact congrArg (fun r : Vec3 ↦ r 1) (hΩ q hq)
  have hcurl2_ev : ∀ p ∈ U, (fun q ↦ pderiv 0 v q - pderiv 1 u q) =ᶠ[𝓝 p] fun _ ↦ Ω₀ 2 := by
    intro p hp
    filter_upwards [hmem p hp] with q hq
    exact congrArg (fun r : Vec3 ↦ r 2) (hΩ q hq)
  have hd_u : ∀ p ∈ U, ∀ i : Fin 3, DifferentiableAt ℝ (pderiv i u) p := fun p hp i ↦
    (contDiffAt_pderiv i (hu2 p hp)).differentiableAt (by norm_num)
  have hd_v : ∀ p ∈ U, ∀ i : Fin 3, DifferentiableAt ℝ (pderiv i v) p := fun p hp i ↦
    (contDiffAt_pderiv i (hv2 p hp)).differentiableAt (by norm_num)
  have hd_w : ∀ p ∈ U, ∀ i : Fin 3, DifferentiableAt ℝ (pderiv i w) p := fun p hp i ↦
    (contDiffAt_pderiv i (hw2 p hp)).differentiableAt (by norm_num)
  have hlap_u : ∀ p ∈ U, Δ u p = 0 := fun p hp ↦ by
    rw [laplacian_eq_sum_pderiv (hu2 p hp)]
    have hdx : pderiv 0 (fun q ↦ pderiv 0 u q + pderiv 1 v q + pderiv 2 w q) p = 0 := by
      rw [pderiv_congr_nhds 0 (hdiv_ev p hp), pderiv_zero_fun]
    rw [pderiv_add_three 0 (hd_u p hp 0) (hd_v p hp 1) (hd_w p hp 2)] at hdx
    have hdy : pderiv 1 (fun q ↦ pderiv 0 v q - pderiv 1 u q) p = 0 := by
      rw [pderiv_congr_nhds 1 (hcurl2_ev p hp), pderiv_const]
    rw [pderiv_sub 1 (hd_v p hp 0) (hd_u p hp 1)] at hdy
    have hdz : pderiv 2 (fun q ↦ pderiv 2 u q - pderiv 0 w q) p = 0 := by
      rw [pderiv_congr_nhds 2 (hcurl1_ev p hp), pderiv_const]
    rw [pderiv_sub 2 (hd_u p hp 2) (hd_w p hp 0)] at hdz
    have hcv : pderiv 0 (pderiv 1 v) p = pderiv 1 (pderiv 0 v) p := pderiv_comm 0 1 (hv2 p hp)
    have hcw : pderiv 0 (pderiv 2 w) p = pderiv 2 (pderiv 0 w) p := pderiv_comm 0 2 (hw2 p hp)
    change pderiv 0 (pderiv 0 u) p + pderiv 1 (pderiv 1 u) p + pderiv 2 (pderiv 2 u) p = 0
    linarith
  have hlap_v : ∀ p ∈ U, Δ v p = 0 := fun p hp ↦ by
    rw [laplacian_eq_sum_pderiv (hv2 p hp)]
    have hdy : pderiv 1 (fun q ↦ pderiv 0 u q + pderiv 1 v q + pderiv 2 w q) p = 0 := by
      rw [pderiv_congr_nhds 1 (hdiv_ev p hp), pderiv_zero_fun]
    rw [pderiv_add_three 1 (hd_u p hp 0) (hd_v p hp 1) (hd_w p hp 2)] at hdy
    have hdx : pderiv 0 (fun q ↦ pderiv 0 v q - pderiv 1 u q) p = 0 := by
      rw [pderiv_congr_nhds 0 (hcurl2_ev p hp), pderiv_const]
    rw [pderiv_sub 0 (hd_v p hp 0) (hd_u p hp 1)] at hdx
    have hdz : pderiv 2 (fun q ↦ pderiv 1 w q - pderiv 2 v q) p = 0 := by
      rw [pderiv_congr_nhds 2 (hcurl0_ev p hp), pderiv_const]
    rw [pderiv_sub 2 (hd_w p hp 1) (hd_v p hp 2)] at hdz
    have hcu : pderiv 1 (pderiv 0 u) p = pderiv 0 (pderiv 1 u) p := pderiv_comm 1 0 (hu2 p hp)
    have hcw : pderiv 1 (pderiv 2 w) p = pderiv 2 (pderiv 1 w) p := pderiv_comm 1 2 (hw2 p hp)
    change pderiv 0 (pderiv 0 v) p + pderiv 1 (pderiv 1 v) p + pderiv 2 (pderiv 2 v) p = 0
    linarith
  have hlap_w : ∀ p ∈ U, Δ w p = 0 := fun p hp ↦ by
    rw [laplacian_eq_sum_pderiv (hw2 p hp)]
    have hdz : pderiv 2 (fun q ↦ pderiv 0 u q + pderiv 1 v q + pderiv 2 w q) p = 0 := by
      rw [pderiv_congr_nhds 2 (hdiv_ev p hp), pderiv_zero_fun]
    rw [pderiv_add_three 2 (hd_u p hp 0) (hd_v p hp 1) (hd_w p hp 2)] at hdz
    have hdx : pderiv 0 (fun q ↦ pderiv 2 u q - pderiv 0 w q) p = 0 := by
      rw [pderiv_congr_nhds 0 (hcurl1_ev p hp), pderiv_const]
    rw [pderiv_sub 0 (hd_u p hp 2) (hd_w p hp 0)] at hdx
    have hdy : pderiv 1 (fun q ↦ pderiv 1 w q - pderiv 2 v q) p = 0 := by
      rw [pderiv_congr_nhds 1 (hcurl0_ev p hp), pderiv_const]
    rw [pderiv_sub 1 (hd_w p hp 1) (hd_v p hp 2)] at hdy
    have hcu : pderiv 2 (pderiv 0 u) p = pderiv 0 (pderiv 2 u) p := pderiv_comm 2 0 (hu2 p hp)
    have hcv : pderiv 2 (pderiv 1 v) p = pderiv 1 (pderiv 2 v) p := pderiv_comm 2 1 (hv2 p hp)
    change pderiv 0 (pderiv 0 w) p + pderiv 1 (pderiv 1 w) p + pderiv 2 (pderiv 2 w) p = 0
    linarith
  refine ⟨fun p hp ↦ ⟨hu2 p hp, ?_⟩, fun p hp ↦ ⟨hv2 p hp, ?_⟩, fun p hp ↦ ⟨hw2 p hp, ?_⟩⟩
  · filter_upwards [hmem p hp] with q hq; exact hlap_u q hq
  · filter_upwards [hmem p hp] with q hq; exact hlap_v q hq
  · filter_upwards [hmem p hp] with q hq; exact hlap_w q hq

/-- Every harmonic function on an open set `U ⊆ Vec3` is `C^∞` at every point of `U`. -/
theorem contDiffAt_top_of_harmonicOnNhd {f : Vec3 → ℝ} (hf : HarmonicOnNhd f U)
    {p : Vec3} (hp : p ∈ U) : ContDiffAt ℝ ∞ f p :=
  (hf p hp).analyticAt.contDiffAt

/-- Every coordinate partial derivative of a harmonic function on an open set `U` is again
harmonic on `U`. -/
theorem harmonicOnNhd_pderiv_of_harmonicOnNhd (hU : IsOpen U) {f : Vec3 → ℝ}
    (hf : HarmonicOnNhd f U) (i : Fin 3) :
    HarmonicOnNhd (pderiv i f) U := by
  intro p hp
  have hsm : ContDiffAt ℝ ∞ f p := contDiffAt_top_of_harmonicOnNhd hf hp
  have hpi2 : ContDiffAt ℝ 2 (pderiv i f) p := contDiffAt_pderiv i (hsm.of_le (by simp))
  refine ⟨hpi2, ?_⟩
  filter_upwards [hU.mem_nhds hp] with q hq
  have hsmq : ContDiffAt ℝ 3 f q := (contDiffAt_top_of_harmonicOnNhd hf hq).of_le (by simp)
  rw [laplacian_pderiv i hsmq]
  have hev : Δ f =ᶠ[𝓝 q] 0 := (hf q hq).2
  rw [pderiv_congr_nhds i hev, pderiv_zero_fun]
  rfl

end Harmonicity

/-! ### Section 2: Derivation of the vorticity equation (`\label{vort_eq}`) -/

section VorticityEquation

variable {c : Params} {ρ : ℝ} {U : ℝ → Set Vec3} {u v w P : Vec3 → ℝ → ℝ}

/-- Helper: if `(u, v, w)` has constant vorticity `Ω₀` on `U(t)`, then
`curl (u_t, v_t, w_t) = 0`. -/
private theorem curl_tderiv_eq_zero (hl : IsBetaPlaneEulerLayer c ρ U u v w P)
    {Ω₀ : Vec3} (hΩ : ∀ t, ∀ p ∈ U t, vorticity3 u v w p t = Ω₀)
    (t : ℝ) {p : Vec3} (hp : p ∈ U t)
    (hopen_t : ∀ᶠ s in 𝓝 t, p ∈ U s) :
    pderiv 1 (fun q ↦ tderiv w q t) p - pderiv 2 (fun q ↦ tderiv v q t) p = 0 ∧
    pderiv 2 (fun q ↦ tderiv u q t) p - pderiv 0 (fun q ↦ tderiv w q t) p = 0 ∧
    pderiv 0 (fun q ↦ tderiv v q t) p - pderiv 1 (fun q ↦ tderiv u q t) p = 0 := by
  have h0 : (fun s ↦ pderiv 1 (fun q ↦ w q s) p - pderiv 2 (fun q ↦ v q s) p) =ᶠ[𝓝 t]
      fun _ ↦ Ω₀ 0 :=
    hopen_t.mono fun s hs ↦ congrArg (fun r : Vec3 ↦ r 0) (hΩ s p hs)
  have h1 : (fun s ↦ pderiv 2 (fun q ↦ u q s) p - pderiv 0 (fun q ↦ w q s) p) =ᶠ[𝓝 t]
      fun _ ↦ Ω₀ 1 :=
    hopen_t.mono fun s hs ↦ congrArg (fun r : Vec3 ↦ r 1) (hΩ s p hs)
  have h2 : (fun s ↦ pderiv 0 (fun q ↦ v q s) p - pderiv 1 (fun q ↦ u q s) p) =ᶠ[𝓝 t]
      fun _ ↦ Ω₀ 2 :=
    hopen_t.mono fun s hs ↦ congrArg (fun r : Vec3 ↦ r 2) (hΩ s p hs)
  have hsub_any : ∀ (f g : ℝ → ℝ) (k : ℝ), (fun s ↦ f s - g s) =ᶠ[𝓝 t] (fun _ ↦ k) →
      deriv f t - deriv g t = 0 := by
    intro f g k hev
    by_cases hf : DifferentiableAt ℝ f t
    · have hg : DifferentiableAt ℝ g t := by
        have hgeq : g =ᶠ[𝓝 t] fun s ↦ f s - k := hev.mono fun s hs ↦ by linarith
        exact (hf.fun_sub (differentiableAt_const k)).congr_of_eventuallyEq hgeq
      have hd := hev.deriv_eq
      rw [deriv_const, deriv_fun_sub hf hg] at hd
      exact hd
    · have hg : ¬ DifferentiableAt ℝ g t := by
        intro hg
        have hfeq : f =ᶠ[𝓝 t] fun s ↦ g s + k := hev.mono fun s hs ↦ by linarith
        exact hf ((hg.fun_add (differentiableAt_const k)).congr_of_eventuallyEq hfeq)
      rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hg, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · rw [hl.comm_tw t p hp 1, hl.comm_tv t p hp 2]
    exact hsub_any _ _ (Ω₀ 0) h0
  · rw [hl.comm_tu t p hp 2, hl.comm_tw t p hp 0]
    exact hsub_any _ _ (Ω₀ 1) h1
  · rw [hl.comm_tv t p hp 0, hl.comm_tu t p hp 1]
    exact hsub_any _ _ (Ω₀ 2) h2

private theorem pderiv_neg_div_sub_const {Pt : Vec3 → ℝ} {p : Vec3} (i j : Fin 3) (ρ g0 : ℝ)
    (hP2 : ContDiffAt ℝ 2 Pt p) :
    pderiv i (fun q ↦ -(pderiv j Pt q / ρ) - g0) p = -(pderiv i (pderiv j Pt) p / ρ) := by
  have hPj : DifferentiableAt ℝ (pderiv j Pt) p :=
    (contDiffAt_pderiv j hP2).differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (fun q ↦ -(pderiv j Pt q / ρ)) p := by
    have hmul : DifferentiableAt ℝ (fun q ↦ (-ρ⁻¹) * pderiv j Pt q) p := hPj.const_mul (-ρ⁻¹)
    exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by ring)
  rw [pderiv_sub i hd (differentiableAt_const g0), pderiv_const, sub_zero, pderiv_neg,
    show (fun q ↦ pderiv j Pt q / ρ) = fun q ↦ ρ⁻¹ * pderiv j Pt q from by ext q; ring,
    pderiv_const_mul i ρ⁻¹ hPj]
  ring

private theorem pderiv_neg_div_comm {Pt : Vec3 → ℝ} {p : Vec3} (i j : Fin 3) (ρ g1 g2 : ℝ)
    (hP2 : ContDiffAt ℝ 2 Pt p) :
    pderiv i (fun q ↦ -(pderiv j Pt q / ρ) - g1) p =
      pderiv j (fun q ↦ -(pderiv i Pt q / ρ) - g2) p := by
  rw [pderiv_neg_div_sub_const i j ρ g1 hP2, pderiv_neg_div_sub_const j i ρ g2 hP2,
    pderiv_comm i j hP2]

/-- **Vorticity equation (`\label{vort_eq}`)** for a single $\beta$-plane layer with constant
vorticity $\Omega_0 = (\Omega_1, \Omega_2, \Omega_3)$: eliminating the pressure between the three
Euler momentum equations (`\label{Euler_eq}`) yields
$$\Omega_1 u_x + (\Omega_2 + 2\omega) u_y + (\Omega_3 + \beta y) u_z = 0,$$
$$\Omega_1 v_x + (\Omega_2 + 2\omega) v_y + (\Omega_3 + \beta y) v_z = 0,$$
$$\Omega_1 w_x + (\Omega_2 + 2\omega) w_y + (\Omega_3 + \beta y) w_z = \beta v.$$ -/
theorem IsBetaPlaneEulerLayer.vorticity_eq (hl : IsBetaPlaneEulerLayer c ρ U u v w P)
    {Ω₀ : Vec3} (hΩ : ∀ t, ∀ p ∈ U t, vorticity3 u v w p t = Ω₀)
    (t : ℝ) {p : Vec3} (hp : p ∈ U t)
    (hopen_t : ∀ᶠ s in 𝓝 t, p ∈ U s) :
    (Ω₀ 0 * pderiv 0 (fun q ↦ u q t) p + (Ω₀ 1 + 2 * c.omega) * pderiv 1 (fun q ↦ u q t) p +
      (Ω₀ 2 + c.beta * p 1) * pderiv 2 (fun q ↦ u q t) p = 0) ∧
    (Ω₀ 0 * pderiv 0 (fun q ↦ v q t) p + (Ω₀ 1 + 2 * c.omega) * pderiv 1 (fun q ↦ v q t) p +
      (Ω₀ 2 + c.beta * p 1) * pderiv 2 (fun q ↦ v q t) p = 0) ∧
    (Ω₀ 0 * pderiv 0 (fun q ↦ w q t) p + (Ω₀ 1 + 2 * c.omega) * pderiv 1 (fun q ↦ w q t) p +
      (Ω₀ 2 + c.beta * p 1) * pderiv 2 (fun q ↦ w q t) p = c.beta * v p t) := by
  set ut := fun q ↦ u q t
  set vt := fun q ↦ v q t
  set wt := fun q ↦ w q t
  set Pt := fun q ↦ P q t
  have hnhds : U t ∈ 𝓝 p := (hl.isOpen_dom t).mem_nhds hp
  have hu2 : ContDiffAt ℝ 2 ut p := (hl.contDiff_u t p hp).contDiffAt hnhds
  have hv2 : ContDiffAt ℝ 2 vt p := (hl.contDiff_v t p hp).contDiffAt hnhds
  have hw2 : ContDiffAt ℝ 2 wt p := (hl.contDiff_w t p hp).contDiffAt hnhds
  have hP2 : ContDiffAt ℝ 2 Pt p := (hl.contDiff_P t p hp).contDiffAt hnhds
  have hdu : DifferentiableAt ℝ ut p := hu2.differentiableAt (by norm_num)
  have hdv : DifferentiableAt ℝ vt p := hv2.differentiableAt (by norm_num)
  have hdw : DifferentiableAt ℝ wt p := hw2.differentiableAt (by norm_num)
  have hdu_i : ∀ i : Fin 3, DifferentiableAt ℝ (pderiv i ut) p := fun i ↦
    (contDiffAt_pderiv i hu2).differentiableAt (by norm_num)
  have hdv_i : ∀ i : Fin 3, DifferentiableAt ℝ (pderiv i vt) p := fun i ↦
    (contDiffAt_pderiv i hv2).differentiableAt (by norm_num)
  have hdw_i : ∀ i : Fin 3, DifferentiableAt ℝ (pderiv i wt) p := fun i ↦
    (contDiffAt_pderiv i hw2).differentiableAt (by norm_num)
  have hd_ut : DifferentiableAt ℝ (fun q ↦ tderiv u q t) p :=
    (hl.diff_ut t p hp).differentiableAt hnhds
  have hd_vt : DifferentiableAt ℝ (fun q ↦ tderiv v q t) p :=
    (hl.diff_vt t p hp).differentiableAt hnhds
  have hd_wt : DifferentiableAt ℝ (fun q ↦ tderiv w q t) p :=
    (hl.diff_wt t p hp).differentiableAt hnhds
  have hd_y : DifferentiableAt ℝ (fun q : Vec3 ↦ q 1) p :=
    (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt
  set Fx : Vec3 → ℝ := fun q ↦
    tderiv u q t + ut q * pderiv 0 ut q + vt q * pderiv 1 ut q + wt q * pderiv 2 ut q +
      2 * c.omega * wt q - c.beta * q 1 * vt q
  set Fy : Vec3 → ℝ := fun q ↦
    tderiv v q t + ut q * pderiv 0 vt q + vt q * pderiv 1 vt q + wt q * pderiv 2 vt q +
      c.beta * q 1 * ut q + c.omega ^ 2 * q 1
  set Fz : Vec3 → ℝ := fun q ↦
    tderiv w q t + ut q * pderiv 0 wt q + vt q * pderiv 1 wt q + wt q * pderiv 2 wt q -
      2 * c.omega * ut q - c.omega ^ 2 * c.radius
  have hFx_ev : Fx =ᶠ[𝓝 p] fun q ↦ -(pderiv 0 Pt q / ρ) - 0 :=
    Filter.eventually_of_mem hnhds fun q hq ↦ by simpa only [sub_zero] using hl.euler_x t q hq
  have hFy_ev : Fy =ᶠ[𝓝 p] fun q ↦ -(pderiv 1 Pt q / ρ) - 0 :=
    Filter.eventually_of_mem hnhds fun q hq ↦ by simpa only [sub_zero] using hl.euler_y t q hq
  have hFz_ev : Fz =ᶠ[𝓝 p] fun q ↦ -(pderiv 2 Pt q / ρ) - c.gravity :=
    Filter.eventually_of_mem hnhds fun q hq ↦ hl.euler_z t q hq
  have hPz_y_eq_Py_z : pderiv 1 Fz p = pderiv 2 Fy p := by
    rw [pderiv_congr_nhds 1 hFz_ev, pderiv_congr_nhds 2 hFy_ev]
    exact pderiv_neg_div_comm 1 2 ρ c.gravity 0 hP2
  have hPx_z_eq_Pz_x : pderiv 2 Fx p = pderiv 0 Fz p := by
    rw [pderiv_congr_nhds 2 hFx_ev, pderiv_congr_nhds 0 hFz_ev]
    exact pderiv_neg_div_comm 2 0 ρ 0 c.gravity hP2
  have hPy_x_eq_Px_y : pderiv 0 Fy p = pderiv 1 Fx p := by
    rw [pderiv_congr_nhds 0 hFy_ev, pderiv_congr_nhds 1 hFx_ev]
    exact pderiv_neg_div_comm 0 1 ρ 0 0 hP2
  have hFx_d : ∀ i : Fin 3, pderiv i Fx p =
      pderiv i (fun q ↦ tderiv u q t) p +
      (pderiv i ut p * pderiv 0 ut p + ut p * pderiv i (pderiv 0 ut) p) +
      (pderiv i vt p * pderiv 1 ut p + vt p * pderiv i (pderiv 1 ut) p) +
      (pderiv i wt p * pderiv 2 ut p + wt p * pderiv i (pderiv 2 ut) p) +
      2 * c.omega * pderiv i wt p -
      (c.beta * (if (1 : Fin 3) = i then 1 else 0) * vt p +
        c.beta * p 1 * pderiv i vt p) := fun i ↦ by
    have hd1 := hdu.fun_mul (hdu_i 0); have hd2 := hdv.fun_mul (hdu_i 1)
    have hd3 := hdw.fun_mul (hdu_i 2); have hd4 := hdw.const_mul (2 * c.omega)
    have hd5 := (hd_y.const_mul c.beta).fun_mul hdv
    have ha1 := hd_ut.fun_add hd1; have ha2 := ha1.fun_add hd2
    have ha3 := ha2.fun_add hd3; have ha4 := ha3.fun_add hd4
    dsimp only [Fx]
    rw [pderiv_sub i ha4 hd5, pderiv_add i ha3 hd4, pderiv_add i ha2 hd3,
      pderiv_add i ha1 hd2, pderiv_add i hd_ut hd1, pderiv_mul i hdu (hdu_i 0),
      pderiv_mul i hdv (hdu_i 1), pderiv_mul i hdw (hdu_i 2), pderiv_const_mul i (2 * c.omega) hdw,
      pderiv_mul i (hd_y.const_mul c.beta) hdv, pderiv_const_mul i c.beta hd_y, pderiv_coord i 1 p]
  have hFy_d : ∀ i : Fin 3, pderiv i Fy p =
      pderiv i (fun q ↦ tderiv v q t) p +
      (pderiv i ut p * pderiv 0 vt p + ut p * pderiv i (pderiv 0 vt) p) +
      (pderiv i vt p * pderiv 1 vt p + vt p * pderiv i (pderiv 1 vt) p) +
      (pderiv i wt p * pderiv 2 vt p + wt p * pderiv i (pderiv 2 vt) p) +
      (c.beta * (if (1 : Fin 3) = i then 1 else 0) * ut p + c.beta * p 1 * pderiv i ut p) +
      c.omega ^ 2 * (if (1 : Fin 3) = i then 1 else 0) := fun i ↦ by
    have hd1 := hdu.fun_mul (hdv_i 0); have hd2 := hdv.fun_mul (hdv_i 1)
    have hd3 := hdw.fun_mul (hdv_i 2); have hd4 := (hd_y.const_mul c.beta).fun_mul hdu
    have hd5 := hd_y.const_mul (c.omega ^ 2)
    have ha1 := hd_vt.fun_add hd1; have ha2 := ha1.fun_add hd2
    have ha3 := ha2.fun_add hd3; have ha4 := ha3.fun_add hd4
    dsimp only [Fy]
    rw [pderiv_add i ha4 hd5, pderiv_add i ha3 hd4, pderiv_add i ha2 hd3,
      pderiv_add i ha1 hd2, pderiv_add i hd_vt hd1, pderiv_mul i hdu (hdv_i 0),
      pderiv_mul i hdv (hdv_i 1), pderiv_mul i hdw (hdv_i 2),
      pderiv_mul i (hd_y.const_mul c.beta) hdu, pderiv_const_mul i c.beta hd_y,
      pderiv_const_mul i (c.omega ^ 2) hd_y, pderiv_coord i 1 p]
  have hFz_d : ∀ i : Fin 3, pderiv i Fz p =
      pderiv i (fun q ↦ tderiv w q t) p +
      (pderiv i ut p * pderiv 0 wt p + ut p * pderiv i (pderiv 0 wt) p) +
      (pderiv i vt p * pderiv 1 wt p + vt p * pderiv i (pderiv 1 wt) p) +
      (pderiv i wt p * pderiv 2 wt p + wt p * pderiv i (pderiv 2 wt) p) -
      2 * c.omega * pderiv i ut p := fun i ↦ by
    have hd1 := hdu.fun_mul (hdw_i 0); have hd2 := hdv.fun_mul (hdw_i 1)
    have hd3 := hdw.fun_mul (hdw_i 2); have hd4 := hdu.const_mul (2 * c.omega)
    have ha1 := hd_wt.fun_add hd1; have ha2 := ha1.fun_add hd2
    have ha3 := ha2.fun_add hd3; have ha4 := ha3.fun_sub hd4
    dsimp only [Fz]
    rw [pderiv_sub i ha4 (differentiableAt_const _), pderiv_const, sub_zero,
      pderiv_sub i ha3 hd4, pderiv_add i ha2 hd3, pderiv_add i ha1 hd2, pderiv_add i hd_wt hd1,
      pderiv_mul i hdu (hdw_i 0), pderiv_mul i hdv (hdw_i 1), pderiv_mul i hdw (hdw_i 2),
      pderiv_const_mul i (2 * c.omega) hdu]
  have hΩ_p := hΩ t p hp
  have hΩ0 : pderiv 1 wt p - pderiv 2 vt p = Ω₀ 0 := congrArg (fun r : Vec3 ↦ r 0) hΩ_p
  have hΩ1 : pderiv 2 ut p - pderiv 0 wt p = Ω₀ 1 := congrArg (fun r : Vec3 ↦ r 1) hΩ_p
  have hΩ2 : pderiv 0 vt p - pderiv 1 ut p = Ω₀ 2 := congrArg (fun r : Vec3 ↦ r 2) hΩ_p
  have hdiv_p : pderiv 0 ut p + pderiv 1 vt p + pderiv 2 wt p = 0 := hl.incomp t p hp
  have hcurl_d : ∀ i : Fin 3,
      (pderiv i (pderiv 1 wt) p - pderiv i (pderiv 2 vt) p = 0) ∧
      (pderiv i (pderiv 2 ut) p - pderiv i (pderiv 0 wt) p = 0) ∧
      (pderiv i (pderiv 0 vt) p - pderiv i (pderiv 1 ut) p = 0) := fun i ↦ by
    have hev0 : (fun q ↦ pderiv 1 wt q - pderiv 2 vt q) =ᶠ[𝓝 p] fun _ ↦ Ω₀ 0 :=
      Filter.eventually_of_mem hnhds fun q hq ↦ congrArg (fun r : Vec3 ↦ r 0) (hΩ t q hq)
    have hev1 : (fun q ↦ pderiv 2 ut q - pderiv 0 wt q) =ᶠ[𝓝 p] fun _ ↦ Ω₀ 1 :=
      Filter.eventually_of_mem hnhds fun q hq ↦ congrArg (fun r : Vec3 ↦ r 1) (hΩ t q hq)
    have hev2 : (fun q ↦ pderiv 0 vt q - pderiv 1 ut q) =ᶠ[𝓝 p] fun _ ↦ Ω₀ 2 :=
      Filter.eventually_of_mem hnhds fun q hq ↦ congrArg (fun r : Vec3 ↦ r 2) (hΩ t q hq)
    have h0 := pderiv_congr_nhds i hev0; rw [pderiv_const, pderiv_sub i (hdw_i 1) (hdv_i 2)] at h0
    have h1 := pderiv_congr_nhds i hev1; rw [pderiv_const, pderiv_sub i (hdu_i 2) (hdw_i 0)] at h1
    have h2 := pderiv_congr_nhds i hev2; rw [pderiv_const, pderiv_sub i (hdv_i 0) (hdu_i 1)] at h2
    exact ⟨h0, h1, h2⟩
  have hsu01 := pderiv_comm 0 1 hu2; have hsu02 := pderiv_comm 0 2 hu2
  have hsu12 := pderiv_comm 1 2 hu2; have hsv01 := pderiv_comm 0 1 hv2
  have hsv02 := pderiv_comm 0 2 hv2; have hsv12 := pderiv_comm 1 2 hv2
  have hsw01 := pderiv_comm 0 1 hw2; have hsw02 := pderiv_comm 0 2 hw2
  have hsw12 := pderiv_comm 1 2 hw2
  obtain ⟨hct0, hct1, hct2⟩ := curl_tderiv_eq_zero hl hΩ t hp hopen_t
  obtain ⟨hc00, hc10, hc20⟩ := hcurl_d 0
  obtain ⟨hc01, hc11, hc21⟩ := hcurl_d 1
  obtain ⟨hc02, hc12, hc22⟩ := hcurl_d 2
  refine ⟨?_, ?_, ?_⟩
  · have hEq := hPz_y_eq_Py_z; rw [hFz_d 1, hFy_d 2] at hEq
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, zero_add, add_zero] at hEq
    linear_combination -hEq + hct0 + ut p * hc00 + vt p * hc01 + wt p * hc02 -
      ut p * hsw01 + ut p * hsv02 + vt p * hsv12 + wt p * hsw12 +
      (pderiv 1 wt p - pderiv 2 vt p) * hdiv_p -
      pderiv 0 ut p * hΩ0 - pderiv 1 ut p * hΩ1 - pderiv 2 ut p * hΩ2
  · have hEq := hPx_z_eq_Pz_x; rw [hFx_d 2, hFz_d 0] at hEq
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, zero_add] at hEq
    linear_combination -hEq + hct1 + ut p * hc10 + vt p * hc11 + wt p * hc12 -
      ut p * hsu02 - vt p * hsu12 - vt p * hsw01 - wt p * hsw02 +
      (pderiv 2 ut p - pderiv 0 wt p + 2 * c.omega) * hdiv_p -
      pderiv 0 vt p * hΩ0 - pderiv 1 vt p * hΩ1 - pderiv 2 vt p * hΩ2
  · have hEq := hPy_x_eq_Px_y; rw [hFy_d 0, hFx_d 1] at hEq
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, mul_one, zero_add, add_zero] at hEq
    linear_combination -hEq + hct2 + ut p * hc20 + vt p * hc21 + wt p * hc22 +
      ut p * hsu01 + vt p * hsv01 - wt p * hsu12 + wt p * hsv02 +
      (pderiv 0 vt p - pderiv 1 ut p + c.beta * p 1) * hdiv_p -
      pderiv 0 wt p * hΩ0 - pderiv 1 wt p * hΩ1 - pderiv 2 wt p * hΩ2

end VorticityEquation

/-! ### Section 3: Vanishing of all second spatial derivatives -/

section SecondDerivatives

variable {c : Params} {ρ : ℝ} {U : ℝ → Set Vec3} {u v w P : Vec3 → ℝ → ℝ}

/-- Applying `Δ` to a linear relation `a f_x + b f_y + (d + β y) f_z = g` where `f` and `g`
are harmonic on an open set `S` forces `f_{yz} = 0` on `S` (provided `β ≠ 0`). -/
private theorem pderivY_pderivZ_eq_zero_of_vort_eq {S : Set Vec3} (hS : IsOpen S)
    {f g : Vec3 → ℝ} (hf : HarmonicOnNhd f S) (hg : HarmonicOnNhd g S)
    {a b d beta : ℝ} (hbeta : beta ≠ 0)
    (heq : ∀ p ∈ S, a * pderiv 0 f p + b * pderiv 1 f p + (d + beta * p 1) * pderiv 2 f p = g p)
    {p : Vec3} (hp : p ∈ S) :
    pderiv 1 (pderiv 2 f) p = 0 := by
  have hnhds : S ∈ 𝓝 p := hS.mem_nhds hp
  have hfx_h : HarmonicOnNhd (pderiv 0 f) S := harmonicOnNhd_pderiv_of_harmonicOnNhd hS hf 0
  have hfy_h : HarmonicOnNhd (pderiv 1 f) S := harmonicOnNhd_pderiv_of_harmonicOnNhd hS hf 1
  have hfz_h : HarmonicOnNhd (pderiv 2 f) S := harmonicOnNhd_pderiv_of_harmonicOnNhd hS hf 2
  have hfx2 : ContDiffAt ℝ 2 (pderiv 0 f) p := (hfx_h p hp).1
  have hfy2 : ContDiffAt ℝ 2 (pderiv 1 f) p := (hfy_h p hp).1
  have hfz2 : ContDiffAt ℝ 2 (pderiv 2 f) p := (hfz_h p hp).1
  have hy2 : ContDiffAt ℝ 2 (fun q : Vec3 ↦ q 1) p :=
    (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt
  have hF_ev : (fun q : Vec3 ↦ a * pderiv 0 f q + b * pderiv 1 f q + d * pderiv 2 f q +
      beta * (q 1 * pderiv 2 f q)) =ᶠ[𝓝 p] g := by
    filter_upwards [hnhds] with q hq
    have h := heq q hq
    linarith
  have h1 : ContDiffAt ℝ 2 (fun q : Vec3 ↦ a * pderiv 0 f q) p := contDiffAt_const.mul hfx2
  have h2 : ContDiffAt ℝ 2 (fun q : Vec3 ↦ b * pderiv 1 f q) p := contDiffAt_const.mul hfy2
  have h3 : ContDiffAt ℝ 2 (fun q : Vec3 ↦ d * pderiv 2 f q) p := contDiffAt_const.mul hfz2
  have h4 : ContDiffAt ℝ 2 (fun q : Vec3 ↦ beta * (q 1 * pderiv 2 f q)) p :=
    contDiffAt_const.mul (hy2.mul hfz2)
  have h12 : ContDiffAt ℝ 2 (fun q : Vec3 ↦ a * pderiv 0 f q + b * pderiv 1 f q) p := h1.add h2
  have h123 : ContDiffAt ℝ 2 (fun q : Vec3 ↦ a * pderiv 0 f q + b * pderiv 1 f q +
      d * pderiv 2 f q) p := h12.add h3
  have h1234 : ContDiffAt ℝ 2 (fun q : Vec3 ↦ a * pderiv 0 f q + b * pderiv 1 f q +
      d * pderiv 2 f q + beta * (q 1 * pderiv 2 f q)) p := h123.add h4
  have hlap_eq : Δ (fun q : Vec3 ↦ a * pderiv 0 f q + b * pderiv 1 f q + d * pderiv 2 f q +
      beta * (q 1 * pderiv 2 f q)) p = Δ g p := by
    rw [laplacian_eq_sum_pderiv h1234, laplacian_eq_sum_pderiv (hg p hp).1]
    have hpd : ∀ i : Fin 3, pderiv i (pderiv i (fun q : Vec3 ↦ a * pderiv 0 f q + b * pderiv 1 f q +
        d * pderiv 2 f q + beta * (q 1 * pderiv 2 f q))) p = pderiv i (pderiv i g) p := fun i ↦ by
      have hev1 : pderiv i (fun q : Vec3 ↦ a * pderiv 0 f q + b * pderiv 1 f q + d * pderiv 2 f q +
          beta * (q 1 * pderiv 2 f q)) =ᶠ[𝓝 p] pderiv i g :=
        hF_ev.eventually_nhds.mono fun q hq ↦ pderiv_congr_nhds i hq
      exact pderiv_congr_nhds i hev1
    simp only [pderivX_def, pderivY_def, pderivZ_def, hpd]
  have hlap_lin : ∀ (c1 : ℝ) (k1 : Vec3 → ℝ), ContDiffAt ℝ 2 k1 p →
      Δ (fun q ↦ c1 * k1 q) p = c1 * Δ k1 p := fun c1 k1 hk1 ↦ by
    rw [laplacian_eq_sum_pderiv (contDiffAt_const.mul hk1), laplacian_eq_sum_pderiv hk1]
    have hfd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ k1 q :=
      (hk1.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
    have hpd : ∀ i : Fin 3, pderiv i (pderiv i (fun q ↦ c1 * k1 q)) p =
        c1 * pderiv i (pderiv i k1) p := fun i ↦ by
      have hev : pderiv i (fun q ↦ c1 * k1 q) =ᶠ[𝓝 p] fun q ↦ c1 * pderiv i k1 q :=
        hfd.mono fun q hq ↦ pderiv_const_mul i c1 hq
      rw [pderiv_congr_nhds i hev,
        pderiv_const_mul i c1 ((contDiffAt_pderiv i hk1).differentiableAt (by norm_num))]
    simp only [pderivX_def, pderivY_def, pderivZ_def, hpd]
    ring
  have hlap_add : ∀ (k1 k2 : Vec3 → ℝ), ContDiffAt ℝ 2 k1 p → ContDiffAt ℝ 2 k2 p →
      Δ (fun q ↦ k1 q + k2 q) p = Δ k1 p + Δ k2 p := fun k1 k2 hk1 hk2 ↦ by
    rw [laplacian_eq_sum_pderiv (hk1.add hk2), laplacian_eq_sum_pderiv hk1,
      laplacian_eq_sum_pderiv hk2]
    have hfd1 : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ k1 q :=
      (hk1.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
    have hfd2 : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ k2 q :=
      (hk2.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
    have hpd : ∀ i : Fin 3, pderiv i (pderiv i (fun q ↦ k1 q + k2 q)) p =
        pderiv i (pderiv i k1) p + pderiv i (pderiv i k2) p := fun i ↦ by
      have hev : pderiv i (fun q ↦ k1 q + k2 q) =ᶠ[𝓝 p] fun q ↦ pderiv i k1 q + pderiv i k2 q := by
        filter_upwards [hfd1, hfd2] with q hq1 hq2
        exact pderiv_add i hq1 hq2
      rw [pderiv_congr_nhds i hev,
        pderiv_add i ((contDiffAt_pderiv i hk1).differentiableAt (by norm_num))
          ((contDiffAt_pderiv i hk2).differentiableAt (by norm_num))]
    simp only [pderivX_def, pderivY_def, pderivZ_def, hpd]
    ring
  rw [hlap_add _ _ h123 h4, hlap_add _ _ h12 h3, hlap_add _ _ h1 h2,
    hlap_lin a _ hfx2, hlap_lin b _ hfy2, hlap_lin d _ hfz2,
    hlap_lin beta _ (hy2.mul hfz2), laplacian_coord_one_mul hfz2] at hlap_eq
  have hΔg : Δ g p = 0 := (hg p hp).2.eq_of_nhds
  have hΔfx : Δ (pderiv 0 f) p = 0 := (hfx_h p hp).2.eq_of_nhds
  have hΔfy : Δ (pderiv 1 f) p = 0 := (hfy_h p hp).2.eq_of_nhds
  have hΔfz : Δ (pderiv 2 f) p = 0 := (hfz_h p hp).2.eq_of_nhds
  rw [hΔg, hΔfx, hΔfy, hΔfz] at hlap_eq
  have hprod_zero : 2 * beta * pderiv 1 (pderiv 2 f) p = 0 := by linarith
  have h2b : 2 * beta ≠ 0 := mul_ne_zero two_ne_zero hbeta
  exact (mul_eq_zero.mp hprod_zero).resolve_left h2b

/-- If a continuous function `f` on an open set `S` satisfies `(d + β y) * f(x, y, z) = 0` for all
`(x, y, z) ∈ S` with `β ≠ 0`, then `f = 0` everywhere on `S`. -/
private theorem eq_zero_of_affine_y_mul_eq_zero {S : Set Vec3} (hS : IsOpen S)
    {f : Vec3 → ℝ} (hf : ContinuousOn f S) {d beta : ℝ} (hbeta : beta ≠ 0)
    (hmul : ∀ p ∈ S, (d + beta * p 1) * f p = 0)
    {p : Vec3} (hp : p ∈ S) : f p = 0 := by
  by_cases hne : d + beta * p 1 ≠ 0
  · exact (mul_eq_zero.mp (hmul p hp)).resolve_left hne
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS p hp
    have hlim : Tendsto (fun n : ℕ ↦ p + (ε / (2 * ((n : ℝ) + 2))) • eBasis 1) atTop (𝓝 p) := by
      have h0 : Tendsto (fun n : ℕ ↦ ε / (2 * ((n : ℝ) + 2))) atTop (𝓝 (0 : ℝ)) := by
        have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp hadd
        have hsc : Tendsto (fun n : ℕ ↦ (ε / 2) * ((n : ℝ) + 2)⁻¹) atTop (𝓝 ((ε / 2) * 0)) :=
          hinv.const_mul (ε / 2)
        rw [mul_zero] at hsc
        exact hsc.congr fun n ↦ by field_simp
      have hsm : Tendsto (fun n : ℕ ↦ (ε / (2 * ((n : ℝ) + 2))) • eBasis 1)
          atTop (𝓝 ((0 : ℝ) • eBasis 1)) := h0.smul tendsto_const_nhds
      have haddp : Tendsto (fun n : ℕ ↦ p + (ε / (2 * ((n : ℝ) + 2))) • eBasis 1)
          atTop (𝓝 (p + (0 : ℝ) • eBasis 1)) := tendsto_const_nhds.add hsm
      simpa using haddp
    have hmem : ∀ n : ℕ, p + (ε / (2 * ((n : ℝ) + 2))) • eBasis 1 ∈ S := fun n ↦ by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hne1 : ‖eBasis 1‖ = 1 := norm_eBasis 1
      rw [hne1, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 2) := by positivity
      rw [div_lt_iff₀ hpos]
      nlinarith
    have hval0 : ∀ n : ℕ, f (p + (ε / (2 * ((n : ℝ) + 2))) • eBasis 1) = 0 := fun n ↦ by
      have hq := hmul _ (hmem n)
      refine (mul_eq_zero.mp hq).resolve_left ?_
      have hq1 : (p + (ε / (2 * ((n : ℝ) + 2))) • eBasis 1) 1 =
          p 1 + ε / (2 * ((n : ℝ) + 2)) := by
        simp
      rw [hq1]
      have hzero : d + beta * p 1 = 0 := not_not.mp hne
      have hpos : 0 < ε / (2 * ((n : ℝ) + 2)) := by positivity
      have hrewrite : d + beta * (p 1 + ε / (2 * ((n : ℝ) + 2))) =
          beta * (ε / (2 * ((n : ℝ) + 2))) := by linarith
      rw [hrewrite]
      exact mul_ne_zero hbeta hpos.ne'
    have hcont : ContinuousAt f p := (hf p hp).continuousAt (hS.mem_nhds hp)
    have htend : Tendsto (fun n : ℕ ↦ f (p + (ε / (2 * ((n : ℝ) + 2))) • eBasis 1))
        atTop (𝓝 (f p)) := hcont.tendsto.comp hlim
    have htend0 : Tendsto (fun n : ℕ ↦ f (p + (ε / (2 * ((n : ℝ) + 2))) • eBasis 1))
        atTop (𝓝 0) := by
      simp_rw [hval0]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique htend htend0

/-- **Vanishing of all second spatial derivatives (`\label{u_yz}`–`\label{u_xx}`)** for a single
constant-vorticity $\beta$-plane Euler layer on an open domain `U t`. -/
theorem IsBetaPlaneEulerLayer.second_pderiv_eq_zero (hl : IsBetaPlaneEulerLayer c ρ U u v w P)
    {Ω₀ : Vec3} (hΩ : ∀ t, ∀ p ∈ U t, vorticity3 u v w p t = Ω₀)
    (t : ℝ) (hopen_t : ∀ p ∈ U t, ∀ᶠ s in 𝓝 t, p ∈ U s) :
    ∀ p ∈ U t, ∀ i j : Fin 3,
      pderiv i (pderiv j (fun q ↦ u q t)) p = 0 ∧
      pderiv i (pderiv j (fun q ↦ v q t)) p = 0 ∧
      pderiv i (pderiv j (fun q ↦ w q t)) p = 0 := by
  set S := U t
  set ut := fun q ↦ u q t
  set vt := fun q ↦ v q t
  set wt := fun q ↦ w q t
  have hS : IsOpen S := hl.isOpen_dom t
  have hbeta : c.beta ≠ 0 := c.beta_pos.ne'
  obtain ⟨hhu, hhv, hhw⟩ := harmonicOnNhd_of_div_zero_curl_const hS
    (hl.contDiff_u t) (hl.contDiff_v t) (hl.contDiff_w t) (hl.incomp t) ⟨Ω₀, hΩ t⟩
  have hu_inf : ∀ p ∈ S, ContDiffAt ℝ ∞ ut p := fun p hp ↦ contDiffAt_top_of_harmonicOnNhd hhu hp
  have hv_inf : ∀ p ∈ S, ContDiffAt ℝ ∞ vt p := fun p hp ↦ contDiffAt_top_of_harmonicOnNhd hhv hp
  have hw_inf : ∀ p ∈ S, ContDiffAt ℝ ∞ wt p := fun p hp ↦ contDiffAt_top_of_harmonicOnNhd hhw hp
  have hu2_at : ∀ p ∈ S, ContDiffAt ℝ 2 ut p := fun p hp ↦ (hu_inf p hp).of_le (by simp)
  have hv2_at : ∀ p ∈ S, ContDiffAt ℝ 2 vt p := fun p hp ↦ (hv_inf p hp).of_le (by simp)
  have hw2_at : ∀ p ∈ S, ContDiffAt ℝ 2 wt p := fun p hp ↦ (hw_inf p hp).of_le (by simp)
  have hvort : ∀ p ∈ S,
      (Ω₀ 0 * pderiv 0 ut p + (Ω₀ 1 + 2 * c.omega) * pderiv 1 ut p +
        (Ω₀ 2 + c.beta * p 1) * pderiv 2 ut p = 0) ∧
      (Ω₀ 0 * pderiv 0 vt p + (Ω₀ 1 + 2 * c.omega) * pderiv 1 vt p +
        (Ω₀ 2 + c.beta * p 1) * pderiv 2 vt p = 0) ∧
      (Ω₀ 0 * pderiv 0 wt p + (Ω₀ 1 + 2 * c.omega) * pderiv 1 wt p +
        (Ω₀ 2 + c.beta * p 1) * pderiv 2 wt p = c.beta * vt p) :=
    fun p hp ↦ hl.vorticity_eq hΩ t hp (hopen_t p hp)
  have hzero_harm : HarmonicOnNhd (fun _ : Vec3 ↦ (0 : ℝ)) S := fun p _ ↦
    ⟨contDiffAt_const, Filter.Eventually.of_forall fun q ↦ by
      change Δ (fun _ : Vec3 ↦ (0 : ℝ)) q = 0
      rw [laplacian_eq_sum_pderiv contDiffAt_const]
      change pderiv 0 (pderiv 0 (fun _ : Vec3 ↦ (0 : ℝ))) q +
          pderiv 1 (pderiv 1 (fun _ : Vec3 ↦ (0 : ℝ))) q +
          pderiv 2 (pderiv 2 (fun _ : Vec3 ↦ (0 : ℝ))) q = 0
      have hz : ∀ i : Fin 3, pderiv i (fun _ : Vec3 ↦ (0 : ℝ)) = 0 := fun i ↦
        funext fun r ↦ pderiv_zero i r
      simp only [hz, pderiv_zero_fun, add_zero]⟩
  have hbv_harm : HarmonicOnNhd (fun q ↦ c.beta * vt q) S := fun p hp ↦ by
    have h2 : ContDiffAt ℝ 2 (fun q ↦ c.beta * vt q) p := contDiffAt_const.mul (hhv p hp).1
    refine ⟨h2, ?_⟩
    filter_upwards [hS.mem_nhds hp] with q hq
    have h2q : ContDiffAt ℝ 2 vt q := (hhv q hq).1
    change Δ (fun r ↦ c.beta * vt r) q = 0
    rw [laplacian_eq_sum_pderiv (contDiffAt_const.mul h2q)]
    have hfd : ∀ᶠ r in 𝓝 q, DifferentiableAt ℝ vt r :=
      (h2q.eventually (by simp)).mono fun r hr ↦ hr.differentiableAt (by norm_num)
    have hpd : ∀ i : Fin 3, pderiv i (pderiv i (fun r ↦ c.beta * vt r)) q =
        c.beta * pderiv i (pderiv i vt) q := fun i ↦ by
      have hev : pderiv i (fun r ↦ c.beta * vt r) =ᶠ[𝓝 q] fun r ↦ c.beta * pderiv i vt r :=
        hfd.mono fun r hr ↦ pderiv_const_mul i c.beta hr
      rw [pderiv_congr_nhds i hev,
        pderiv_const_mul i c.beta ((contDiffAt_pderiv i h2q).differentiableAt (by norm_num))]
    have hlap0 : Δ vt q = 0 := (hhv q hq).2.eq_of_nhds
    rw [laplacian_eq_sum_pderiv h2q] at hlap0
    change pderiv 0 (pderiv 0 (fun r ↦ c.beta * vt r)) q +
        pderiv 1 (pderiv 1 (fun r ↦ c.beta * vt r)) q +
        pderiv 2 (pderiv 2 (fun r ↦ c.beta * vt r)) q = 0
    change pderiv 0 (pderiv 0 vt) q + pderiv 1 (pderiv 1 vt) q +
        pderiv 2 (pderiv 2 vt) q = 0 at hlap0
    rw [hpd 0, hpd 1, hpd 2]
    linear_combination c.beta * hlap0
  have huyz : ∀ p ∈ S, pderiv 1 (pderiv 2 ut) p = 0 := fun p hp ↦
    pderivY_pderivZ_eq_zero_of_vort_eq hS hhu hzero_harm hbeta (fun q hq ↦ (hvort q hq).1) hp
  have hvyz : ∀ p ∈ S, pderiv 1 (pderiv 2 vt) p = 0 := fun p hp ↦
    pderivY_pderivZ_eq_zero_of_vort_eq hS hhv hzero_harm hbeta (fun q hq ↦ (hvort q hq).2.1) hp
  have hwyz : ∀ p ∈ S, pderiv 1 (pderiv 2 wt) p = 0 := fun p hp ↦
    pderivY_pderivZ_eq_zero_of_vort_eq hS hhw hbv_harm hbeta (fun q hq ↦ (hvort q hq).2.2) hp
  have hΩ_diff : ∀ p ∈ S, ∀ i : Fin 3,
      pderiv i (pderiv 1 wt) p = pderiv i (pderiv 2 vt) p ∧
      pderiv i (pderiv 2 ut) p = pderiv i (pderiv 0 wt) p ∧
      pderiv i (pderiv 0 vt) p = pderiv i (pderiv 1 ut) p := by
    intro p hp i
    have hnhds := hS.mem_nhds hp
    have hu2 := hu2_at p hp
    have hv2 := hv2_at p hp
    have hw2 := hw2_at p hp
    have hev0 : (fun q ↦ pderiv 1 wt q - pderiv 2 vt q) =ᶠ[𝓝 p] fun _ ↦ Ω₀ 0 :=
      Filter.eventually_of_mem hnhds fun q hq ↦ congrArg (fun r : Vec3 ↦ r 0) (hΩ t q hq)
    have h0 : pderiv i (fun q ↦ pderiv 1 wt q - pderiv 2 vt q) p = 0 := by
      rw [pderiv_congr_nhds i hev0, pderiv_const]
    rw [pderiv_sub i ((contDiffAt_pderiv 1 hw2).differentiableAt (by norm_num))
      ((contDiffAt_pderiv 2 hv2).differentiableAt (by norm_num))] at h0
    have hev1 : (fun q ↦ pderiv 2 ut q - pderiv 0 wt q) =ᶠ[𝓝 p] fun _ ↦ Ω₀ 1 :=
      Filter.eventually_of_mem hnhds fun q hq ↦ congrArg (fun r : Vec3 ↦ r 1) (hΩ t q hq)
    have h1 : pderiv i (fun q ↦ pderiv 2 ut q - pderiv 0 wt q) p = 0 := by
      rw [pderiv_congr_nhds i hev1, pderiv_const]
    rw [pderiv_sub i ((contDiffAt_pderiv 2 hu2).differentiableAt (by norm_num))
      ((contDiffAt_pderiv 0 hw2).differentiableAt (by norm_num))] at h1
    have hev2 : (fun q ↦ pderiv 0 vt q - pderiv 1 ut q) =ᶠ[𝓝 p] fun _ ↦ Ω₀ 2 :=
      Filter.eventually_of_mem hnhds fun q hq ↦ congrArg (fun r : Vec3 ↦ r 2) (hΩ t q hq)
    have h2 : pderiv i (fun q ↦ pderiv 0 vt q - pderiv 1 ut q) p = 0 := by
      rw [pderiv_congr_nhds i hev2, pderiv_const]
    rw [pderiv_sub i ((contDiffAt_pderiv 0 hv2).differentiableAt (by norm_num))
      ((contDiffAt_pderiv 1 hu2).differentiableAt (by norm_num))] at h2
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  have hwyx : ∀ p ∈ S, pderiv 0 (pderiv 1 wt) p = 0 := fun p hp ↦ by
    have h1 := (hΩ_diff p hp 1).2.1
    rw [pderiv_comm 0 1 (hw2_at p hp), ← h1, huyz p hp]
  have hwyy : ∀ p ∈ S, pderiv 1 (pderiv 1 wt) p = 0 := fun p hp ↦ by
    rw [(hΩ_diff p hp 1).1, hvyz p hp]
  have hvzx : ∀ p ∈ S, pderiv 0 (pderiv 2 vt) p = 0 := fun p hp ↦ by
    rw [← (hΩ_diff p hp 0).1, hwyx p hp]
  have hvzz : ∀ p ∈ S, pderiv 2 (pderiv 2 vt) p = 0 := fun p hp ↦ by
    rw [← (hΩ_diff p hp 2).1, pderiv_comm 2 1 (hw2_at p hp), hwyz p hp]
  have hvort_diff : ∀ {f : Vec3 → ℝ} {p : Vec3} (hf : ContDiffAt ℝ 2 f p) (a b d : ℝ) (i : Fin 3),
      pderiv i (fun q : Vec3 ↦ a * pderiv 0 f q + b * pderiv 1 f q +
          (d + c.beta * q 1) * pderiv 2 f q) p =
        a * pderiv i (pderiv 0 f) p + b * pderiv i (pderiv 1 f) p +
          (c.beta * (if (1 : Fin 3) = i then 1 else 0) * pderiv 2 f p +
            (d + c.beta * p 1) * pderiv i (pderiv 2 f) p) := by
    intro f p hf a b d i
    have hd0 : DifferentiableAt ℝ (pderiv 0 f) p :=
      (contDiffAt_pderiv 0 hf).differentiableAt (by norm_num)
    have hd1 : DifferentiableAt ℝ (pderiv 1 f) p :=
      (contDiffAt_pderiv 1 hf).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (pderiv 2 f) p :=
      (contDiffAt_pderiv 2 hf).differentiableAt (by norm_num)
    have hdy : DifferentiableAt ℝ (fun q : Vec3 ↦ q 1) p :=
      (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt
    have hdy1 : DifferentiableAt ℝ (fun q : Vec3 ↦ d + c.beta * q 1) p :=
      (differentiableAt_const d).fun_add (hdy.const_mul c.beta)
    rw [pderiv_add_three i (hd0.const_mul a) (hd1.const_mul b) (hdy1.fun_mul hd2),
      pderiv_const_mul i a hd0, pderiv_const_mul i b hd1,
      pderiv_mul i hdy1 hd2,
      pderiv_add i (differentiableAt_const d) (hdy.const_mul c.beta),
      pderiv_const, zero_add, pderiv_const_mul i c.beta hdy, pderiv_coord i 1 p]
  have hwz_eq_vy : ∀ p ∈ S, pderiv 2 wt p = pderiv 1 vt p := fun p hp ↦ by
    have hev : (fun q : Vec3 ↦ Ω₀ 0 * pderiv 0 wt q + (Ω₀ 1 + 2 * c.omega) * pderiv 1 wt q +
        (Ω₀ 2 + c.beta * q 1) * pderiv 2 wt q) =ᶠ[𝓝 p] fun q ↦ c.beta * vt q :=
      Filter.eventually_of_mem (hS.mem_nhds hp) fun q hq ↦ (hvort q hq).2.2
    have hdy := pderiv_congr_nhds 1 hev
    rw [hvort_diff (hw2_at p hp) _ _ _ 1,
      pderiv_const_mul 1 c.beta ((hv2_at p hp).differentiableAt (by norm_num))] at hdy
    have hwyx' : pderiv 1 (pderiv 0 wt) p = 0 := by
      rw [← pderiv_comm 0 1 (hw2_at p hp)]
      exact hwyx p hp
    simp only [↓reduceIte, mul_one, hwyx', hwyy p hp, hwyz p hp, mul_zero, zero_add,
      add_zero] at hdy
    exact mul_left_cancel₀ hbeta hdy
  have hwzz : ∀ p ∈ S, pderiv 2 (pderiv 2 wt) p = 0 := fun p hp ↦ by
    have hev : pderiv 2 wt =ᶠ[𝓝 p] pderiv 1 vt :=
      Filter.eventually_of_mem (hS.mem_nhds hp) fun q hq ↦ hwz_eq_vy q hq
    rw [pderiv_congr_nhds 2 hev, pderiv_comm 2 1 (hv2_at p hp), hvyz p hp]
  have hvyy : ∀ p ∈ S, pderiv 1 (pderiv 1 vt) p = 0 := fun p hp ↦ by
    have hev : pderiv 1 vt =ᶠ[𝓝 p] pderiv 2 wt :=
      Filter.eventually_of_mem (hS.mem_nhds hp) fun q hq ↦ (hwz_eq_vy q hq).symm
    rw [pderiv_congr_nhds 1 hev, hwyz p hp]
  have hdiv_d : ∀ p ∈ S, ∀ i : Fin 3,
      pderiv i (pderiv 0 ut) p + pderiv i (pderiv 1 vt) p + pderiv i (pderiv 2 wt) p = 0 := by
    intro p hp i
    have hev : (fun q ↦ pderiv 0 ut q + pderiv 1 vt q + pderiv 2 wt q) =ᶠ[𝓝 p] 0 :=
      Filter.eventually_of_mem (hS.mem_nhds hp) fun q hq ↦ hl.incomp t q hq
    have h := pderiv_congr_nhds i hev
    rw [pderiv_zero_fun,
      pderiv_add_three i ((contDiffAt_pderiv 0 (hu2_at p hp)).differentiableAt (by norm_num))
        ((contDiffAt_pderiv 1 (hv2_at p hp)).differentiableAt (by norm_num))
        ((contDiffAt_pderiv 2 (hw2_at p hp)).differentiableAt (by norm_num))] at h
    exact h
  have huxz : ∀ p ∈ S, pderiv 2 (pderiv 0 ut) p = 0 := fun p hp ↦ by
    have h := hdiv_d p hp 2
    rw [pderiv_comm 2 1 (hv2_at p hp), hvyz p hp, hwzz p hp] at h
    linarith
  have huxy : ∀ p ∈ S, pderiv 1 (pderiv 0 ut) p = 0 := fun p hp ↦ by
    have h := hdiv_d p hp 1
    rw [hvyy p hp, hwyz p hp] at h
    linarith
  have huzz : ∀ p ∈ S, pderiv 2 (pderiv 2 ut) p = 0 := fun p hp ↦ by
    have hcont : ContinuousOn (pderiv 2 (pderiv 2 ut)) S := fun q hq ↦
      have hu3 : ContDiffAt ℝ 3 ut q := (hu_inf q hq).of_le (by simp)
      (contDiffAt_pderiv 2 (contDiffAt_pderiv 2 hu3)).continuousAt.continuousWithinAt
    have hmul : ∀ q ∈ S, (Ω₀ 2 + c.beta * q 1) * pderiv 2 (pderiv 2 ut) q = 0 := fun q hq ↦ by
      have hev : (fun r : Vec3 ↦ Ω₀ 0 * pderiv 0 ut r + (Ω₀ 1 + 2 * c.omega) * pderiv 1 ut r +
          (Ω₀ 2 + c.beta * r 1) * pderiv 2 ut r) =ᶠ[𝓝 q] 0 :=
        Filter.eventually_of_mem (hS.mem_nhds hq) fun r hr ↦ (hvort r hr).1
      have hdz := pderiv_congr_nhds 2 hev
      rw [pderiv_zero_fun, hvort_diff (hu2_at q hq) _ _ _ 2] at hdz
      have huyz' : pderiv 2 (pderiv 1 ut) q = 0 := by
        rw [pderiv_comm 2 1 (hu2_at q hq)]
        exact huyz q hq
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, huxz q hq, huyz',
        zero_add, add_zero] at hdz
      exact hdz
    exact eq_zero_of_affine_y_mul_eq_zero hS hcont hbeta hmul hp
  have hwxz : ∀ p ∈ S, pderiv 2 (pderiv 0 wt) p = 0 := fun p hp ↦ by
    rw [← (hΩ_diff p hp 2).2.1, huzz p hp]
  have huxx : ∀ p ∈ S, pderiv 0 (pderiv 0 ut) p = 0 := by
    by_cases hΩ0_ne : Ω₀ 0 ≠ 0
    · intro p hp
      have hev : (fun r : Vec3 ↦ Ω₀ 0 * pderiv 0 ut r + (Ω₀ 1 + 2 * c.omega) * pderiv 1 ut r +
          (Ω₀ 2 + c.beta * r 1) * pderiv 2 ut r) =ᶠ[𝓝 p] 0 :=
        Filter.eventually_of_mem (hS.mem_nhds hp) fun r hr ↦ (hvort r hr).1
      have hdx := pderiv_congr_nhds 0 hev
      rw [pderiv_zero_fun, hvort_diff (hu2_at p hp) _ _ _ 0] at hdx
      have huxy' : pderiv 0 (pderiv 1 ut) p = 0 := by
        rw [pderiv_comm 0 1 (hu2_at p hp)]; exact huxy p hp
      have huxz' : pderiv 0 (pderiv 2 ut) p = 0 := by
        rw [pderiv_comm 0 2 (hu2_at p hp)]; exact huxz p hp
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, huxy', huxz', add_zero] at hdx
      exact (mul_eq_zero.mp hdx).resolve_left hΩ0_ne
    · have hΩ0_eq : Ω₀ 0 = 0 := not_not.mp hΩ0_ne
      by_cases hΩ1_ne : Ω₀ 1 + 2 * c.omega ≠ 0
      · have hvxy : ∀ p ∈ S, pderiv 0 (pderiv 1 vt) p = 0 := fun p hp ↦ by
          have hev : (fun r : Vec3 ↦ Ω₀ 0 * pderiv 0 vt r + (Ω₀ 1 + 2 * c.omega) * pderiv 1 vt r +
              (Ω₀ 2 + c.beta * r 1) * pderiv 2 vt r) =ᶠ[𝓝 p] 0 :=
            Filter.eventually_of_mem (hS.mem_nhds hp) fun r hr ↦ (hvort r hr).2.1
          have hdx := pderiv_congr_nhds 0 hev
          rw [pderiv_zero_fun, hvort_diff (hv2_at p hp) _ _ _ 0] at hdx
          simp only [hΩ0_eq, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, hvzx p hp,
            zero_add, add_zero] at hdx
          exact (mul_eq_zero.mp hdx).resolve_left hΩ1_ne
        intro p hp
        have huyy : pderiv 1 (pderiv 1 ut) p = 0 := by
          rw [← (hΩ_diff p hp 1).2.2, pderiv_comm 1 0 (hv2_at p hp), hvxy p hp]
        have hlap := (hhu p hp).2.eq_of_nhds
        rw [laplacian_eq_sum_pderiv (hu2_at p hp)] at hlap
        change pderiv 0 (pderiv 0 ut) p + pderiv 1 (pderiv 1 ut) p +
            pderiv 2 (pderiv 2 ut) p = 0 at hlap
        rw [huyy, huzz p hp] at hlap
        linarith
      · have hΩ1_eq : Ω₀ 1 + 2 * c.omega = 0 := not_not.mp hΩ1_ne
        have hvx0 : ∀ p ∈ S, pderiv 0 vt p = 0 := fun p hp ↦ by
          have hev : (fun r : Vec3 ↦ Ω₀ 0 * pderiv 0 wt r + (Ω₀ 1 + 2 * c.omega) * pderiv 1 wt r +
              (Ω₀ 2 + c.beta * r 1) * pderiv 2 wt r) =ᶠ[𝓝 p] fun r ↦ c.beta * vt r :=
            Filter.eventually_of_mem (hS.mem_nhds hp) fun r hr ↦ (hvort r hr).2.2
          have hdx := pderiv_congr_nhds 0 hev
          have hdv_p : DifferentiableAt ℝ vt p := (hv2_at p hp).differentiableAt (by norm_num)
          rw [hvort_diff (hw2_at p hp) _ _ _ 0, pderiv_const_mul 0 c.beta hdv_p] at hdx
          have hwxz' : pderiv 0 (pderiv 2 wt) p = 0 := by
            rw [pderiv_comm 0 2 (hw2_at p hp)]; exact hwxz p hp
          simp only [hΩ0_eq, hΩ1_eq, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, hwxz',
            zero_add] at hdx
          exact (mul_eq_zero.mp hdx.symm).resolve_left hbeta
        intro p hp
        have huyy : pderiv 1 (pderiv 1 ut) p = 0 := by
          rw [← (hΩ_diff p hp 1).2.2]
          have hev : pderiv 0 vt =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (hS.mem_nhds hp) fun r hr ↦ hvx0 r hr
          rw [pderiv_congr_nhds 1 hev, pderiv_zero]
        have hlap := (hhu p hp).2.eq_of_nhds
        rw [laplacian_eq_sum_pderiv (hu2_at p hp)] at hlap
        change pderiv 0 (pderiv 0 ut) p + pderiv 1 (pderiv 1 ut) p +
            pderiv 2 (pderiv 2 ut) p = 0 at hlap
        rw [huyy, huzz p hp] at hlap
        linarith
  have huyy : ∀ p ∈ S, pderiv 1 (pderiv 1 ut) p = 0 := fun p hp ↦ by
    have hlap := (hhu p hp).2.eq_of_nhds
    rw [laplacian_eq_sum_pderiv (hu2_at p hp)] at hlap
    change pderiv 0 (pderiv 0 ut) p + pderiv 1 (pderiv 1 ut) p +
        pderiv 2 (pderiv 2 ut) p = 0 at hlap
    rw [huxx p hp, huzz p hp] at hlap
    linarith
  have hvxy : ∀ p ∈ S, pderiv 1 (pderiv 0 vt) p = 0 := fun p hp ↦ by
    rw [(hΩ_diff p hp 1).2.2, huyy p hp]
  have hvxx : ∀ p ∈ S, pderiv 0 (pderiv 0 vt) p = 0 := fun p hp ↦ by
    have hlap := (hhv p hp).2.eq_of_nhds
    rw [laplacian_eq_sum_pderiv (hv2_at p hp)] at hlap
    change pderiv 0 (pderiv 0 vt) p + pderiv 1 (pderiv 1 vt) p +
        pderiv 2 (pderiv 2 vt) p = 0 at hlap
    rw [hvyy p hp, hvzz p hp] at hlap
    linarith
  have hwxx : ∀ p ∈ S, pderiv 0 (pderiv 0 wt) p = 0 := fun p hp ↦ by
    have hlap := (hhw p hp).2.eq_of_nhds
    rw [laplacian_eq_sum_pderiv (hw2_at p hp)] at hlap
    change pderiv 0 (pderiv 0 wt) p + pderiv 1 (pderiv 1 wt) p +
        pderiv 2 (pderiv 2 wt) p = 0 at hlap
    rw [hwyy p hp, hwzz p hp] at hlap
    linarith
  intro p hp i j
  have hu2 := (hu_inf p hp).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hv2 := (hv_inf p hp).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hw2 := (hw_inf p hp).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact ⟨huxx p hp, hvxx p hp, hwxx p hp⟩
  · exact ⟨(pderiv_comm 0 1 hu2).trans (huxy p hp),
           (pderiv_comm 0 1 hv2).trans (hvxy p hp),
           hwyx p hp⟩
  · exact ⟨(pderiv_comm 0 2 hu2).trans (huxz p hp),
           hvzx p hp,
           (pderiv_comm 0 2 hw2).trans (hwxz p hp)⟩
  · exact ⟨huxy p hp, hvxy p hp, (pderiv_comm 1 0 hw2).trans (hwyx p hp)⟩
  · exact ⟨huyy p hp, hvyy p hp, hwyy p hp⟩
  · exact ⟨huyz p hp, hvyz p hp, hwyz p hp⟩
  · exact ⟨huxz p hp, (pderiv_comm 2 0 hv2).trans (hvzx p hp), hwxz p hp⟩
  · exact ⟨(pderiv_comm 2 1 hu2).trans (huyz p hp),
           (pderiv_comm 2 1 hv2).trans (hvyz p hp),
           (pderiv_comm 2 1 hw2).trans (hwyz p hp)⟩
  · exact ⟨huzz p hp, hvzz p hp, hwzz p hp⟩

end SecondDerivatives

/-! ### Section 4: Affine representation and Liouville spatial constancy on a fluid layer -/

section SpatialConstancy

/-- If a `C²` function `f : Vec3 → ℝ` on a connected open set `S` has all second partial
derivatives vanishing identically on `S`, then `f` is affine on `S`: there exist `a, b, c, d ∈ ℝ`
such that `f(x, y, z) = a x + b y + c z + d` on `S`. -/
theorem exists_affine_of_second_pderiv_eq_zero {S : Set Vec3} (hS : IsOpen S)
    (hconn : IsConnected S) {f : Vec3 → ℝ} (hf : ContDiffOn ℝ 2 f S)
    (h2 : ∀ p ∈ S, ∀ i j : Fin 3, pderiv i (pderiv j f) p = 0) :
    ∃ a b c d : ℝ, ∀ p ∈ S, f p = a * p 0 + b * p 1 + c * p 2 + d := by
  obtain ⟨p₀, hp₀⟩ := hconn.nonempty
  set a := pderiv 0 f p₀
  set b := pderiv 1 f p₀
  set c := pderiv 2 f p₀
  have hconst_i : ∀ i : Fin 3, ∀ p ∈ S, pderiv i f p = pderiv i f p₀ := fun i p hp ↦ by
    have hdiff_i : DifferentiableOn ℝ (pderiv i f) S :=
      (contDiffOn_pderiv i hS hf).differentiableOn (by norm_num)
    exact eq_of_pderiv_eq_zero_on_connected hS hconn hdiff_i
      (fun q hq ↦ h2 q hq 0 i) (fun q hq ↦ h2 q hq 1 i) (fun q hq ↦ h2 q hq 2 i) hp hp₀
  set g : Vec3 → ℝ := fun p ↦ f p - (a * p 0 + b * p 1 + c * p 2)
  have hlin_diff : Differentiable ℝ (fun p : Vec3 ↦ a * p 0 + b * p 1 + c * p 2) :=
    (((EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiable.const_mul a).fun_add
      ((EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiable.const_mul b)).fun_add
      ((EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiable.const_mul c)
  have hg_diff : DifferentiableOn ℝ g S :=
    (hf.differentiableOn (by norm_num)).sub hlin_diff.differentiableOn
  have hg_pderiv : ∀ i : Fin 3, ∀ p ∈ S, pderiv i g p = 0 := fun i p hp ↦ by
    have hfp : DifferentiableAt ℝ f p := (hf.differentiableOn (by norm_num) p hp).differentiableAt
      (hS.mem_nhds hp)
    dsimp only [g]
    rw [pderiv_sub i hfp (hlin_diff p)]
    have hproj : ∀ j : Fin 3, DifferentiableAt ℝ (fun q : Vec3 ↦ q j) p := fun j ↦
      (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).differentiableAt
    rw [pderiv_const_mul_add_three i a b c (hproj 0) (hproj 1) (hproj 2),
      pderiv_coord i 0 p, pderiv_coord i 1 p, pderiv_coord i 2 p, hconst_i i p hp]
    fin_cases i <;> simp [a, b, c]
  refine ⟨a, b, c, g p₀, fun p hp ↦ ?_⟩
  have hgp : g p = g p₀ := eq_of_pderiv_eq_zero_on_connected hS hconn hg_diff
    (hg_pderiv 0) (hg_pderiv 1) (hg_pderiv 2) hp hp₀
  dsimp only [g] at hgp
  linarith

/-- If an affine function `a x + b y + c z + d` is bounded on a layer `layerOpen hLow hHigh`
admitting a bounded vertical section `z(x, y)`, then `a = 0` and `b = 0`. -/
theorem affine_coeffs_xy_eq_zero_of_bounded_on_layer {hLow hHigh : ℝ → ℝ → ℝ}
    (hsec : ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, hLow x y < z ∧ z < hHigh x y ∧ |z| ≤ Mz)
    {a b c d : ℝ}
    (hbdd : ∃ M : ℝ, ∀ p ∈ layerOpen hLow hHigh, |a * p 0 + b * p 1 + c * p 2 + d| ≤ M) :
    a = 0 ∧ b = 0 := by
  obtain ⟨Mz, hMz⟩ := hsec
  obtain ⟨M, hM⟩ := hbdd
  have ha : a = 0 := by
    by_contra ha_ne
    set x := (|M| + |c| * |Mz| + |d| + 1) / |a|
    obtain ⟨z, hz1, hz2, hzb⟩ := hMz x 0
    have hmem : mkVec3 x 0 z ∈ layerOpen hLow hHigh := ⟨hz1, hz2⟩
    have hbound := hM (mkVec3 x 0 z) hmem
    simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, mul_zero, add_zero] at hbound
    have hax : |a * x| = |M| + |c| * |Mz| + |d| + 1 := by
      rw [abs_mul, abs_of_pos (div_pos (by positivity) (abs_pos.mpr ha_ne))]
      field_simp [abs_ne_zero.mpr ha_ne]
    have hcz : |c * z| ≤ |c| * |Mz| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hzb.trans (le_abs_self Mz)) (abs_nonneg c)
    have htri : |a * x| ≤ |a * x + c * z + d| + |c * z| + |d| := by
      have h1 := abs_add_le (a * x + c * z + d) (-(c * z + d))
      have h2 : a * x + c * z + d + -(c * z + d) = a * x := by ring
      rw [h2, abs_neg] at h1
      exact h1.trans (by linarith [abs_add_le (c * z) d])
    linarith [le_abs_self M]
  have hb : b = 0 := by
    by_contra hb_ne
    set y := (|M| + |c| * |Mz| + |d| + 1) / |b|
    obtain ⟨z, hz1, hz2, hzb⟩ := hMz 0 y
    have hmem : mkVec3 0 y z ∈ layerOpen hLow hHigh := ⟨hz1, hz2⟩
    have hbound := hM (mkVec3 0 y z) hmem
    simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, mul_zero, zero_add] at hbound
    have hby : |b * y| = |M| + |c| * |Mz| + |d| + 1 := by
      rw [abs_mul, abs_of_pos (div_pos (by positivity) (abs_pos.mpr hb_ne))]
      field_simp [abs_ne_zero.mpr hb_ne]
    have hcz : |c * z| ≤ |c| * |Mz| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hzb.trans (le_abs_self Mz)) (abs_nonneg c)
    have htri : |b * y| ≤ |b * y + c * z + d| + |c * z| + |d| := by
      have h1 := abs_add_le (b * y + c * z + d) (-(c * z + d))
      have h2 : b * y + c * z + d + -(c * z + d) = b * y := by ring
      rw [h2, abs_neg] at h1
      exact h1.trans (by linarith [abs_add_le (c * z) d])
    linarith [le_abs_self M]
  exact ⟨ha, hb⟩

/-- A layer `layerOpen hLow hHigh` with bounded boundary surfaces `hLow < hHigh` automatically
admits a bounded vertical section `z = (hLow + hHigh) / 2`. -/
theorem exists_bounded_section_of_bounded_bounds {hLow hHigh : ℝ → ℝ → ℝ}
    (hsep : ∀ x y, hLow x y < hHigh x y)
    (hLowBdd : ∃ M₁ : ℝ, ∀ x y, |hLow x y| ≤ M₁)
    (hHighBdd : ∃ M₂ : ℝ, ∀ x y, |hHigh x y| ≤ M₂) :
    ∃ Mz : ℝ, ∀ x y : ℝ, ∃ z : ℝ, hLow x y < z ∧ z < hHigh x y ∧ |z| ≤ Mz := by
  obtain ⟨M₁, hM₁⟩ := hLowBdd
  obtain ⟨M₂, hM₂⟩ := hHighBdd
  refine ⟨(|M₁| + |M₂|) / 2, fun x y ↦ ⟨(hLow x y + hHigh x y) / 2, ?_, ?_, ?_⟩⟩
  · linarith [hsep x y]
  · linarith [hsep x y]
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le (hLow x y) (hHigh x y)
    have h1 := (hM₁ x y).trans (le_abs_self M₁)
    have h2 := (hM₂ x y).trans (le_abs_self M₂)
    linarith

/-- **Single-layer Liouville theorem (first part of Theorem `\label{main}`)**:
If a classical constant-vorticity solution `(u, v, w, P)` of the 3D equatorial $\beta$-plane Euler
equations in a layer `U(t) = layerOpen (hLow · · t) (hHigh · · t)` has spatially bounded velocity
`(u, v, w)`, then `u` and `w` depend only on time `t` on `U(t)` and `v = 0` identically on
`U(t)`. -/
theorem IsBetaPlaneEulerLayer.velocity_spatial_const_and_v_eq_zero
    {c : Params} {ρ : ℝ} {hLow hHigh : ℝ → ℝ → ℝ → ℝ}
    {u v w P : Vec3 → ℝ → ℝ}
    (hLowCont : ∀ t, Continuous (fun q : ℝ × ℝ ↦ hLow q.1 q.2 t))
    (hHighCont : ∀ t, Continuous (fun q : ℝ × ℝ ↦ hHigh q.1 q.2 t))
    (hLowContT : ∀ x y, Continuous (fun t ↦ hLow x y t))
    (hHighContT : ∀ x y, Continuous (fun t ↦ hHigh x y t))
    (hsep : ∀ x y t, hLow x y t < hHigh x y t)
    (hl : IsBetaPlaneEulerLayer c ρ (fun t ↦ layerOpen (fun x y ↦ hLow x y t)
      (fun x y ↦ hHigh x y t)) u v w P)
    (hvort : HasConstantVorticity (fun t ↦ layerOpen (fun x y ↦ hLow x y t)
      (fun x y ↦ hHigh x y t)) u v w)
    (hu_bdd : IsSpatiallyBoundedOn (fun t ↦ layerOpen (fun x y ↦ hLow x y t)
      (fun x y ↦ hHigh x y t)) u)
    (hv_bdd : IsSpatiallyBoundedOn (fun t ↦ layerOpen (fun x y ↦ hLow x y t)
      (fun x y ↦ hHigh x y t)) v)
    (hw_bdd : IsSpatiallyBoundedOn (fun t ↦ layerOpen (fun x y ↦ hLow x y t)
      (fun x y ↦ hHigh x y t)) w) :
    (∃ u₀ w₀ : ℝ → ℝ, ∀ t, ∀ p ∈ layerOpen (fun x y ↦ hLow x y t) (fun x y ↦ hHigh x y t),
      u p t = u₀ t ∧ v p t = 0 ∧ w p t = w₀ t) := by
  obtain ⟨Ω₀, hΩ⟩ := hvort
  suffices hslice : ∀ t, ∃ u_t w_t : ℝ,
      ∀ p ∈ layerOpen (fun x y ↦ hLow x y t) (fun x y ↦ hHigh x y t),
        u p t = u_t ∧ v p t = 0 ∧ w p t = w_t by
    exact ⟨fun t ↦ (hslice t).choose, fun t ↦ (hslice t).choose_spec.choose,
      fun t p hp ↦ (hslice t).choose_spec.choose_spec p hp⟩
  intro t
  set S := layerOpen (fun x y ↦ hLow x y t) (fun x y ↦ hHigh x y t)
  have hS : IsOpen S := isOpen_layerOpen (hLowCont t) (hHighCont t)
  have hconn : IsConnected S := isConnected_layerOpen (hLowCont t) (hHighCont t)
    (fun x y ↦ hsep x y t)
  have hopen_t : ∀ p ∈ S, ∀ᶠ s in 𝓝 t,
      p ∈ layerOpen (fun x y ↦ hLow x y s) (fun x y ↦ hHigh x y s) := by
    intro p ⟨hp1, hp2⟩
    have h1 : ∀ᶠ s in 𝓝 t, hLow (p 0) (p 1) s < p 2 :=
      (hLowContT (p 0) (p 1)).continuousAt.eventually (gt_mem_nhds hp1)
    have h2 : ∀ᶠ s in 𝓝 t, p 2 < hHigh (p 0) (p 1) s :=
      (hHighContT (p 0) (p 1)).continuousAt.eventually (lt_mem_nhds hp2)
    filter_upwards [h1, h2] with s hs1 hs2
    exact ⟨hs1, hs2⟩
  have h2 := hl.second_pderiv_eq_zero hΩ t hopen_t
  obtain ⟨au, bu, cu, du, hau⟩ := exists_affine_of_second_pderiv_eq_zero hS hconn (hl.contDiff_u t)
    (fun p hp i j ↦ (h2 p hp i j).1)
  obtain ⟨av, bv, cv, dv, hav⟩ := exists_affine_of_second_pderiv_eq_zero hS hconn (hl.contDiff_v t)
    (fun p hp i j ↦ (h2 p hp i j).2.1)
  obtain ⟨aw, bw, cw, dw, haw⟩ := exists_affine_of_second_pderiv_eq_zero hS hconn (hl.contDiff_w t)
    (fun p hp i j ↦ (h2 p hp i j).2.2)
  have haff_pd_all : ∀ (f : Vec3 → ℝ) (af bf cf df : ℝ),
      (∀ p ∈ S, f p = af * p 0 + bf * p 1 + cf * p 2 + df) →
      ∀ p ∈ S, pderiv 0 f p = af ∧ pderiv 1 f p = bf ∧ pderiv 2 f p = cf := by
    intro f af bf cf df hf p hp
    have hev : f =ᶠ[𝓝 p] fun q : Vec3 ↦ af * q 0 + bf * q 1 + cf * q 2 + df :=
      Filter.eventually_of_mem (hS.mem_nhds hp) hf
    have hp_proj : ∀ j : Fin 3, DifferentiableAt ℝ (fun q : Vec3 ↦ q j) p := fun j ↦
      (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).differentiableAt
    have hlin : DifferentiableAt ℝ (fun q : Vec3 ↦ af * q 0 + bf * q 1 + cf * q 2) p :=
      (((hp_proj 0).const_mul af).fun_add ((hp_proj 1).const_mul bf)).fun_add
        ((hp_proj 2).const_mul cf)
    have hcomp : ∀ i : Fin 3, pderiv i f p =
        af * (if (0 : Fin 3) = i then 1 else 0) +
        bf * (if (1 : Fin 3) = i then 1 else 0) +
        cf * (if (2 : Fin 3) = i then 1 else 0) := fun i ↦ by
      rw [pderiv_congr_nhds i hev,
        pderiv_add i hlin (differentiableAt_const df), pderiv_const, add_zero,
        pderiv_const_mul_add_three i af bf cf (hp_proj 0) (hp_proj 1) (hp_proj 2),
        pderiv_coord i 0 p, pderiv_coord i 1 p, pderiv_coord i 2 p]
    refine ⟨by simpa using hcomp 0, by simpa using hcomp 1, by simpa using hcomp 2⟩
  have hmid_mem : ∀ x y : ℝ, mkVec3 x y ((hLow x y t + hHigh x y t) / 2) ∈ S := by
    intro x y
    simp only [S, mem_layerOpen, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
    have h := hsep x y t
    constructor <;> linarith
  have hβ := c.beta_pos.ne'
  set y0 := -Ω₀ 2 / c.beta
  set y1 := (1 - Ω₀ 2) / c.beta
  have hy0_eq : Ω₀ 2 + c.beta * y0 = 0 := by
    dsimp only [y0]; field_simp [hβ]; ring
  have hy1_eq : Ω₀ 2 + c.beta * y1 = 1 := by
    dsimp only [y1]; field_simp [hβ]; ring
  set p0 := mkVec3 0 y0 ((hLow 0 y0 t + hHigh 0 y0 t) / 2)
  set p1 := mkVec3 0 y1 ((hLow 0 y1 t + hHigh 0 y1 t) / 2)
  have hp0 : p0 ∈ S := hmid_mem 0 y0
  have hp1 : p1 ∈ S := hmid_mem 0 y1
  have hcu : cu = 0 := by
    have hv0 := (hl.vorticity_eq hΩ t hp0 (hopen_t p0 hp0)).1
    have hv1 := (hl.vorticity_eq hΩ t hp1 (hopen_t p1 hp1)).1
    have hpu0 := haff_pd_all (fun q ↦ u q t) au bu cu du hau p0 hp0
    have hpu1 := haff_pd_all (fun q ↦ u q t) au bu cu du hau p1 hp1
    rw [hpu0.1, hpu0.2.1, hpu0.2.2] at hv0
    rw [hpu1.1, hpu1.2.1, hpu1.2.2] at hv1
    have hp01 : p0 1 = y0 := rfl
    have hp11 : p1 1 = y1 := rfl
    rw [hp01, hy0_eq, zero_mul, add_zero] at hv0
    rw [hp11, hy1_eq, one_mul] at hv1
    linarith
  have hcv : cv = 0 := by
    have hv0 := (hl.vorticity_eq hΩ t hp0 (hopen_t p0 hp0)).2.1
    have hv1 := (hl.vorticity_eq hΩ t hp1 (hopen_t p1 hp1)).2.1
    have hpv0 := haff_pd_all (fun q ↦ v q t) av bv cv dv hav p0 hp0
    have hpv1 := haff_pd_all (fun q ↦ v q t) av bv cv dv hav p1 hp1
    rw [hpv0.1, hpv0.2.1, hpv0.2.2] at hv0
    rw [hpv1.1, hpv1.2.1, hpv1.2.2] at hv1
    have hp01 : p0 1 = y0 := rfl
    have hp11 : p1 1 = y1 := rfl
    rw [hp01, hy0_eq, zero_mul, add_zero] at hv0
    rw [hp11, hy1_eq, one_mul] at hv1
    linarith
  have hxy_zero : ∀ (a b d : ℝ) (f : Vec3 → ℝ),
      (∀ p ∈ S, f p = a * p 0 + b * p 1 + d) →
      (∃ M : ℝ, ∀ p ∈ S, |f p| ≤ M) → a = 0 ∧ b = 0 := by
    intro a b d f hf ⟨M, hM⟩
    refine ⟨?_, ?_⟩
    · by_contra ha_ne
      set x := (|M| + |d| + 1) / |a|
      set q := mkVec3 x 0 ((hLow x 0 t + hHigh x 0 t) / 2)
      have hq : q ∈ S := hmid_mem x 0
      have hb := hM q hq
      rw [hf q hq] at hb
      have hq0 : q 0 = x := rfl
      have hq1 : q 1 = 0 := rfl
      rw [hq0, hq1, mul_zero, add_zero] at hb
      have hax : |a * x| = |M| + |d| + 1 := by
        rw [abs_mul, abs_of_pos (div_pos (by positivity) (abs_pos.mpr ha_ne))]
        field_simp [abs_ne_zero.mpr ha_ne]
      have htri : |a * x| ≤ |a * x + d| + |d| := by
        have h1 := abs_add_le (a * x + d) (-d)
        simpa [abs_neg] using h1
      linarith [le_abs_self M]
    · by_contra hb_ne
      set y := (|M| + |d| + 1) / |b|
      set q := mkVec3 0 y ((hLow 0 y t + hHigh 0 y t) / 2)
      have hq : q ∈ S := hmid_mem 0 y
      have hb := hM q hq
      rw [hf q hq] at hb
      have hq0 : q 0 = 0 := rfl
      have hq1 : q 1 = y := rfl
      rw [hq0, hq1, mul_zero, zero_add] at hb
      have hby : |b * y| = |M| + |d| + 1 := by
        rw [abs_mul, abs_of_pos (div_pos (by positivity) (abs_pos.mpr hb_ne))]
        field_simp [abs_ne_zero.mpr hb_ne]
      have htri : |b * y| ≤ |b * y + d| + |d| := by
        have h1 := abs_add_le (b * y + d) (-d)
        simpa [abs_neg] using h1
      linarith [le_abs_self M]
  have hu_ab : au = 0 ∧ bu = 0 := hxy_zero au bu du (fun p ↦ u p t)
    (fun p hp ↦ by rw [hau p hp, hcu, zero_mul, add_zero]) (hu_bdd t)
  have hv_ab : av = 0 ∧ bv = 0 := hxy_zero av bv dv (fun p ↦ v p t)
    (fun p hp ↦ by rw [hav p hp, hcv, zero_mul, add_zero]) (hv_bdd t)
  have hcw : cw = 0 := by
    have hdiv := hl.incomp t p0 hp0
    have hpu := haff_pd_all (fun q ↦ u q t) au bu cu du hau p0 hp0
    have hpv := haff_pd_all (fun q ↦ v q t) av bv cv dv hav p0 hp0
    have hpw := haff_pd_all (fun q ↦ w q t) aw bw cw dw haw p0 hp0
    change pderiv 0 (fun q ↦ u q t) p0 + pderiv 1 (fun q ↦ v q t) p0 +
        pderiv 2 (fun q ↦ w q t) p0 = 0 at hdiv
    rw [hpu.1, hpv.2.1, hpw.2.2, hu_ab.1, hv_ab.2] at hdiv
    linarith
  have hw_ab : aw = 0 ∧ bw = 0 := hxy_zero aw bw dw (fun p ↦ w p t)
    (fun p hp ↦ by rw [haw p hp, hcw, zero_mul, add_zero]) (hw_bdd t)
  have hdv : dv = 0 := by
    have hv3 := (hl.vorticity_eq hΩ t hp0 (hopen_t p0 hp0)).2.2
    have hpw := haff_pd_all (fun q ↦ w q t) aw bw cw dw haw p0 hp0
    rw [hpw.1, hpw.2.1, hpw.2.2, hw_ab.1, hw_ab.2, hcw, hav p0 hp0, hv_ab.1, hv_ab.2, hcv] at hv3
    simp only [mul_zero, zero_mul, add_zero, zero_add] at hv3
    exact (mul_eq_zero.mp hv3.symm).resolve_left hβ
  refine ⟨du, dw, fun p hp ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [hau p hp, hu_ab.1, hu_ab.2, hcu]; ring
  · rw [hav p hp, hv_ab.1, hv_ab.2, hcv, hdv]; ring
  · rw [haw p hp, hw_ab.1, hw_ab.2, hcw]; ring

/-- **Converse direction of the first equivalence in Theorem `\label{main}`**:
If `u(p, t) = u₀(t)`, `v(p, t) = v₀(t)`, and `w(p, t) = w₀(t)` on an open domain `U(t)`, then the
vorticity vector vanishes identically (`Ω = 0`) and in particular is constant. -/
theorem hasConstantVorticity_of_spatial_const {U : ℝ → Set Vec3} (hU : ∀ t, IsOpen (U t))
    {u v w : Vec3 → ℝ → ℝ} {u₀ v₀ w₀ : ℝ → ℝ}
    (hconst : ∀ t, ∀ p ∈ U t, u p t = u₀ t ∧ v p t = v₀ t ∧ w p t = w₀ t) :
    HasConstantVorticity U u v w := by
  refine ⟨0, fun t p hp ↦ ?_⟩
  have hnhds := (hU t).mem_nhds hp
  have hevu : (fun q ↦ u q t) =ᶠ[𝓝 p] fun _ ↦ u₀ t :=
    Filter.eventually_of_mem hnhds fun q hq ↦ (hconst t q hq).1
  have hevv : (fun q ↦ v q t) =ᶠ[𝓝 p] fun _ ↦ v₀ t :=
    Filter.eventually_of_mem hnhds fun q hq ↦ (hconst t q hq).2.1
  have hevw : (fun q ↦ w q t) =ᶠ[𝓝 p] fun _ ↦ w₀ t :=
    Filter.eventually_of_mem hnhds fun q hq ↦ (hconst t q hq).2.2
  apply vec3_ext
  · change pderiv 1 (fun q ↦ w q t) p - pderiv 2 (fun q ↦ v q t) p = 0
    rw [pderiv_congr_nhds 1 hevw, pderiv_congr_nhds 2 hevv, pderiv_const, pderiv_const, sub_self]
  · change pderiv 2 (fun q ↦ u q t) p - pderiv 0 (fun q ↦ w q t) p = 0
    rw [pderiv_congr_nhds 2 hevu, pderiv_congr_nhds 0 hevw, pderiv_const, pderiv_const, sub_self]
  · change pderiv 0 (fun q ↦ v q t) p - pderiv 1 (fun q ↦ u q t) p = 0
    rw [pderiv_congr_nhds 0 hevv, pderiv_congr_nhds 1 hevu, pderiv_const, pderiv_const, sub_self]

/-- Extension of spatial constancy from the open interior `layerOpen hLow hHigh` to the closed
layer `layerClosed hLow hHigh` by continuity. -/
theorem eq_const_on_layerClosed_of_layerOpen {hLow hHigh : ℝ → ℝ → ℝ}
    (hsep : ∀ x y, hLow x y < hHigh x y)
    {f : Vec3 → ℝ} (hcont : ContinuousOn f (layerClosed hLow hHigh))
    {val : ℝ} (hopen : ∀ p ∈ layerOpen hLow hHigh, f p = val) :
    ∀ p ∈ layerClosed hLow hHigh, f p = val := by
  intro p hp
  set zmid := (hLow (p 0) (p 1) + hHigh (p 0) (p 1)) / 2
  set γ : ℕ → Vec3 := fun n ↦
    mkVec3 (p 0) (p 1) ((1 - 1 / ((n : ℝ) + 2)) * p 2 + (1 / ((n : ℝ) + 2)) * zmid)
  have hγ_open : ∀ n : ℕ, γ n ∈ layerOpen hLow hHigh := fun n ↦ by
    dsimp only [γ]
    simp only [mem_layerOpen, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
    have hs : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hs1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have h1s : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by linarith
    have hzmid_lo : hLow (p 0) (p 1) < zmid := by dsimp [zmid]; linarith [hsep (p 0) (p 1)]
    have hzmid_hi : zmid < hHigh (p 0) (p 1) := by dsimp [zmid]; linarith [hsep (p 0) (p 1)]
    obtain ⟨hp_lo, hp_hi⟩ := hp
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hp_lo h1s
      have h2 := mul_lt_mul_of_pos_left hzmid_lo hs
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hp_hi h1s
      have h2 := mul_lt_mul_of_pos_left hzmid_hi hs
      linarith
  have hγ_tend : Tendsto γ atTop (𝓝 p) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact hinv.congr fun n ↦ (one_div _).symm
    have h2 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * p 2 +
        (1 / ((n : ℝ) + 2)) * zmid) atTop (𝓝 (p 2)) := by
      have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h0
      have hm1 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * p 2)
          atTop (𝓝 ((1 - 0) * p 2)) := hsub.mul tendsto_const_nhds
      have hm2 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) * zmid)
          atTop (𝓝 (0 * zmid)) := h0.mul tendsto_const_nhds
      simpa using hm1.add hm2
    have hmk : Continuous (fun z : ℝ ↦ mkVec3 (p 0) (p 1) z) :=
      continuous_mkVec3 continuous_const continuous_const continuous_id
    have hcomp : Tendsto (fun n : ℕ ↦ mkVec3 (p 0) (p 1)
        ((1 - 1 / ((n : ℝ) + 2)) * p 2 + (1 / ((n : ℝ) + 2)) * zmid))
        atTop (𝓝 (mkVec3 (p 0) (p 1) (p 2))) :=
      hmk.continuousAt.tendsto.comp h2
    simpa only [mkVec3_eta] using hcomp
  have hγ_within : Tendsto γ atTop (𝓝[layerClosed hLow hHigh] p) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hγ_tend
      (Filter.Eventually.of_forall fun n ↦ layerOpen_subset_layerClosed hLow hHigh (hγ_open n))
  have hf_tend : Tendsto (fun n ↦ f (γ n)) atTop (𝓝 (f p)) := (hcont p hp).tendsto.comp hγ_within
  have hf_const : Tendsto (fun n ↦ f (γ n)) atTop (𝓝 val) := by
    simp_rw [fun n ↦ hopen (γ n) (hγ_open n)]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hf_tend hf_const

end SpatialConstancy

end Papers.«arxiv_2310_06937»
