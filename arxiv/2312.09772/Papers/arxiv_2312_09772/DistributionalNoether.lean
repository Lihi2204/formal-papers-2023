module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf, Jan Nordström, "The
   crucial role of Lagrange multipliers in a space-time symmetry preserving discretization
   scheme for IVPs", arXiv:2312.09772, https://arxiv.org/abs/2312.09772v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf and Jan Nordström,
"The crucial role of Lagrange multipliers in a space-time symmetry preserving discretization
scheme for IVPs", arXiv:2312.09772 (v1), https://arxiv.org/abs/2312.09772v1.
Original paper copyright (c) 2023 Alexander Rothkopf and Jan Nordström, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2312_09772/README.md.
-/

public import PaperLib.Analysis.Distribution.PointSupport
public import Papers.arxiv_2312_09772.ContinuumWorldline

import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Explicit Lagrange Multipliers, Central-Relative Coordinates, and Distributional Noether Theory

This module formalizes Section 2 of Alexander Rothkopf and Jan Nordström,
*"The crucial role of Lagrange multipliers in a space-time symmetry preserving discretization
scheme for IVPs"* (`arXiv:2312.09772v1`, ):

1. **Explicit 8-multiplier action and time-shift identities** (, lines
   217–223): the multiplier-augmented action $\mathcal{E}_{\mathrm{IVP}}^\lambda$
   (`lam : Fin 8 → ℝ`), clock-origin invariance when $t_i$ is co-shifted, dynamical time-shift
   differences when $t_i$ is held fixed, and vanishing of $\lambda_1$ under stationary uniform
   time shifts.
2. **Central and relative coordinates** (lines 236–256): the coordinate transformation
   $u_+ = \frac{1}{2}(u_1 + u_2)$, $u_- = u_1 - u_2$, exact reconstruction
   $u_1 = u_+ + \frac{1}{2}u_-$, $u_2 = u_+ - \frac{1}{2}u_-$, and the quadratic action
   decomposition of $E_{\mathrm{BVP}}^{(1)} - E_{\mathrm{BVP}}^{(2)}$ into central and relative
   parts.
3. **1D Schwartz distributional branch densities, modified Noether charges, and conservation
   laws** (, , , lines
   225–270): the distributional branch densities $\tilde E_{\mathrm{BVP}}^{(1,2)} \in
   \mathcal{D}'(\mathbb{R})$ recovering $\mathcal{E}_{\mathrm{IVP}}^\lambda$ against unit-plateau
   cutoffs on $[\gamma_i, \gamma_f]$, the modified distributional Noether charges
   $Q_{t,1}^\lambda$ and $Q_{t,2}^\lambda$, the distributional Euler–Lagrange operators, the
   distributional Noether identity, and physical-limit conservation laws.

## Main declarations

* `Papers.arxiv_2312_09772.ivpLagrangeAction`,
  `Papers.arxiv_2312_09772.ivpLagrangeAction_time_shift_with_init`,
  `Papers.arxiv_2312_09772.ivpLagrangeAction_time_shift_sub`,
  `Papers.arxiv_2312_09772.lam_zero_eq_zero_of_stationary_time_shift`,
  `Papers.arxiv_2312_09772.lam_four_eq_zero_of_stationary_branch2_time_shift`.
* `Papers.arxiv_2312_09772.centralCoord`,
  `Papers.arxiv_2312_09772.relativeCoord`,
  `Papers.arxiv_2312_09772.branch1_eq_central_add_half_relative`,
  `Papers.arxiv_2312_09772.branch2_eq_central_sub_half_relative`,
  `Papers.arxiv_2312_09772.ivpLagrangian_eq_central_relative`.
* `Papers.arxiv_2312_09772.lineDerivOp_one_ofFun_of_contDiff`,
  `Papers.arxiv_2312_09772.modifiedBvpDist1`,
  `Papers.arxiv_2312_09772.modifiedBvpDist2`,
  `Papers.arxiv_2312_09772.modifiedBvpDist_sub_apply_eq_ivpLagrangeAction`.
* `Papers.arxiv_2312_09772.modifiedNoetherChargeDist1`,
  `Papers.arxiv_2312_09772.modifiedNoetherChargeDist2`,
  `Papers.arxiv_2312_09772.lineDerivOp_modifiedNoetherChargeDist1`,
  `Papers.arxiv_2312_09772.lineDerivOp_modifiedNoetherChargeDist2`,
  `Papers.arxiv_2312_09772.modifiedTemporalELDist1`,
  `Papers.arxiv_2312_09772.modifiedTemporalELDist2`,
  `Papers.arxiv_2312_09772.noether_distributional_identity`,
  `Papers.arxiv_2312_09772.lineDerivOp_modifiedNoetherChargeDist_sub_eq_zero`,
  `Papers.arxiv_2312_09772.lineDerivOp_modifiedNoetherChargeDist1_eq_zero`,
  `Papers.arxiv_2312_09772.modifiedNoetherChargeDist_sub_physical`,
  `Papers.arxiv_2312_09772.modifiedNoetherChargeDist_sub_eq_zero_of_physical`,
  `Papers.arxiv_2312_09772.modifiedNoetherChargeDist_sub_eq_zero_iff_of_physical`.

## Source correspondence

* `main.tex` (`arXiv:2312.09772v1`):
  - Section 2,  (lines 217–223): `ivpLagrangeAction`,
    `ivpLagrangeAction_time_shift_with_init`, `ivpLagrangeAction_time_shift_sub`,
    `lam_zero_eq_zero_of_stationary_time_shift`,
    `lam_four_eq_zero_of_stationary_branch2_time_shift`.
  - Section 2,  (lines 225–234): `modifiedBvpDist1`, `modifiedBvpDist2`,
    `modifiedBvpDist_sub_apply_eq_ivpLagrangeAction`.
  - Section 2, central and relative coordinates (lines 236–256): `centralCoord`, `relativeCoord`,
    `branch1_eq_central_add_half_relative`, `branch2_eq_central_sub_half_relative`,
    `ivpLagrangian_eq_central_relative`.
  - Section 2,  and  (lines 258–269):
    `lineDerivOp_one_ofFun_of_contDiff`, `modifiedNoetherChargeDist1`,
    `modifiedNoetherChargeDist2`, `lineDerivOp_modifiedNoetherChargeDist1`,
    `modifiedTemporalELDist1`, `modifiedTemporalELDist2`, `noether_distributional_identity`,
    `lineDerivOp_modifiedNoetherChargeDist_sub_eq_zero`,
    `lineDerivOp_modifiedNoetherChargeDist1_eq_zero`,
    `modifiedNoetherChargeDist_sub_eq_zero_of_physical`.

## Formalization Notes

* Formalization note on Section 2,  (lines 258–263): under a uniform shift of
  the dynamical time paths $(t_1, t_2) \mapsto (t_1 + c_t, t_2 + c_t)$ with the prescribed initial
  datum $t_i$ held fixed, the explicit multiplier term $\lambda_1(t_1(\gamma_i) - t_i)$ (`lam 0`)
  appears only on the forward branch, shifting $\mathcal{E}_{\mathrm{IVP}}^\lambda$ by
  $\lambda_1 c_t$ (`ivpLagrangeAction_time_shift_sub`) and contributing
  $\lambda_1 \delta_{\gamma_i}$ to the distributional Noether identity
  (`noether_distributional_identity`). Exact invariance holds either when $t_i$ is co-shifted
  (`ivpLagrangeAction_time_shift_with_init`) or when $\lambda_1 = 0$ (`lam 0 = 0`), as enforced by
  stationarity under uniform time shifts (`lam_zero_eq_zero_of_stationary_time_shift`). In the
  physical limit $t_1 = t_2$, $x_1 = x_2$, $Q_{t,1}^\lambda - Q_{t,2}^\lambda$ equals
  $\lambda_2 \delta_{\gamma_i}$ (`modifiedNoetherChargeDist_sub_physical`), vanishing precisely
  when $\lambda_2 = 0$ (`lam 1 = 0`, matching Section 3 line 320).
-/

@[expose] public section

namespace Papers.arxiv_2312_09772

noncomputable section

open Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Interval Topology

/-! ### Explicit 8-multiplier action and time-shift identities -/

section ExplicitMultiplierAction

/-- The explicit 8-multiplier continuum IVP action $\mathcal{E}_{\mathrm{IVP}}^\lambda$ augmenting
`ivpAction` with four initial-condition multipliers `lam 0`..`lam 3` ($\lambda_1, \dots, \lambda_4$)
at $\gamma_i$ and four forward-backward connecting multipliers `lam 4`..`lam 7`
($\lambda_5, \dots, \lambda_8$) at $\gamma_f$. -/
def ivpLagrangeAction (c m : ℝ) (V : ℝ → ℝ)
    (γi γf ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) : ℝ :=
  ivpAction c m V γi γf t1 x1 t2 x2 +
    lam 0 * (t1 γi - ti) + lam 1 * (deriv t1 γi - tDoti) +
    lam 2 * (x1 γi - xi) + lam 3 * (deriv x1 γi - xDoti) +
    lam 4 * (t1 γf - t2 γf) + lam 5 * (deriv t1 γf - deriv t2 γf) +
    lam 6 * (x1 γf - x2 γf) + lam 7 * (deriv x1 γf - deriv x2 γf)

/-- Definitional formula for `ivpLagrangeAction`. -/
theorem ivpLagrangeAction_def (c m : ℝ) (V : ℝ → ℝ)
    (γi γf ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) :
    ivpLagrangeAction c m V γi γf ti tDoti xi xDoti t1 x1 t2 x2 lam =
      ivpAction c m V γi γf t1 x1 t2 x2 +
        lam 0 * (t1 γi - ti) + lam 1 * (deriv t1 γi - tDoti) +
        lam 2 * (x1 γi - xi) + lam 3 * (deriv x1 γi - xDoti) +
        lam 4 * (t1 γf - t2 γf) + lam 5 * (deriv t1 γf - deriv t2 γf) +
        lam 6 * (x1 γf - x2 γf) + lam 7 * (deriv x1 γf - deriv x2 γf) := rfl

@[simp, grind =]
theorem ivpLagrangeAction_zero_lam (c m : ℝ) (V : ℝ → ℝ)
    (γi γf ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : ℝ → ℝ) :
    ivpLagrangeAction c m V γi γf ti tDoti xi xDoti t1 x1 t2 x2 0 =
      ivpAction c m V γi γf t1 x1 t2 x2 := by simp [ivpLagrangeAction_def]

/-- When all 8 initial and connecting constraints are satisfied, `ivpLagrangeAction` agrees with
`ivpAction` for every multiplier vector `lam`. -/
theorem ivpLagrangeAction_eq_ivpAction_of_constraints (c m : ℝ) (V : ℝ → ℝ)
    {γi γf ti tDoti xi xDoti : ℝ} {t1 x1 t2 x2 : ℝ → ℝ} (lam : Fin 8 → ℝ)
    (ht_i : t1 γi = ti) (htd_i : deriv t1 γi = tDoti)
    (hx_i : x1 γi = xi) (hxd_i : deriv x1 γi = xDoti)
    (ht_f : t1 γf = t2 γf) (htd_f : deriv t1 γf = deriv t2 γf)
    (hx_f : x1 γf = x2 γf) (hxd_f : deriv x1 γf = deriv x2 γf) :
    ivpLagrangeAction c m V γi γf ti tDoti xi xDoti t1 x1 t2 x2 lam =
      ivpAction c m V γi γf t1 x1 t2 x2 := by
  simp [ivpLagrangeAction_def, ht_i, htd_i, hx_i, hxd_i, ht_f, htd_f, hx_f, hxd_f]

/-- **Exact clock-origin shift invariance of `ivpLagrangeAction`.** Simultaneously shifting both
time branches $t_{1,2} \mapsto t_{1,2} + c_t$ and the initial time datum $t_i \mapsto t_i + c_t$
leaves $\mathcal{E}_{\mathrm{IVP}}^\lambda$ strictly invariant for all $\lambda$. -/
@[simp]
theorem ivpLagrangeAction_time_shift_with_init (c m : ℝ) (V : ℝ → ℝ)
    (γi γf ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) (ct : ℝ) :
    ivpLagrangeAction c m V γi γf (ti + ct) tDoti xi xDoti
        (fun γ ↦ t1 γ + ct) x1 (fun γ ↦ t2 γ + ct) x2 lam =
      ivpLagrangeAction c m V γi γf ti tDoti xi xDoti t1 x1 t2 x2 lam := by
  simp only [ivpLagrangeAction_def, ivpAction_add_const_time, deriv_add_const]; ring

/-- **Dynamical time-shift difference formula for `ivpLagrangeAction`.** Shifting the dynamical
time paths $t_1 \mapsto t_1 + c_t$ and $t_2 \mapsto t_2 + c_t$ while keeping the prescribed datum
$t_i$ fixed changes $\mathcal{E}_{\mathrm{IVP}}^\lambda$ by $\lambda_1 c_t = \mathrm{lam}\,0 \cdot
c_t$. -/
theorem ivpLagrangeAction_time_shift_sub (c m : ℝ) (V : ℝ → ℝ)
    (γi γf ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) (ct : ℝ) :
    ivpLagrangeAction c m V γi γf ti tDoti xi xDoti
        (fun γ ↦ t1 γ + ct) x1 (fun γ ↦ t2 γ + ct) x2 lam -
      ivpLagrangeAction c m V γi γf ti tDoti xi xDoti t1 x1 t2 x2 lam =
      lam 0 * ct := by
  simp only [ivpLagrangeAction_def, ivpAction_add_const_time, deriv_add_const]; ring

/-- Shifting only the forward time branch $t_1 \mapsto t_1 + c_t$ changes `ivpLagrangeAction` by
$(\mathrm{lam}\,0 + \mathrm{lam}\,4) c_t = (\lambda_1 + \lambda_5) c_t$. -/
theorem ivpLagrangeAction_branch1_time_shift_sub (c m : ℝ) (V : ℝ → ℝ)
    (γi γf ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) (ct : ℝ) :
    ivpLagrangeAction c m V γi γf ti tDoti xi xDoti (fun γ ↦ t1 γ + ct) x1 t2 x2 lam -
      ivpLagrangeAction c m V γi γf ti tDoti xi xDoti t1 x1 t2 x2 lam =
      (lam 0 + lam 4) * ct := by
  simp only [ivpLagrangeAction_def, ivpAction_add_const_time_left, deriv_add_const]; ring

/-- Shifting only the backward time branch $t_2 \mapsto t_2 + c_t$ changes `ivpLagrangeAction` by
$-\mathrm{lam}\,4 \cdot c_t = -\lambda_5 c_t$. -/
theorem ivpLagrangeAction_branch2_time_shift_sub (c m : ℝ) (V : ℝ → ℝ)
    (γi γf ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) (ct : ℝ) :
    ivpLagrangeAction c m V γi γf ti tDoti xi xDoti t1 x1 (fun γ ↦ t2 γ + ct) x2 lam -
      ivpLagrangeAction c m V γi γf ti tDoti xi xDoti t1 x1 t2 x2 lam =
      -lam 4 * ct := by
  simp only [ivpLagrangeAction_def, ivpAction_add_const_time_right, deriv_add_const]; ring

/-- Stationarity of `ivpLagrangeAction` under uniform dynamical time shifts
$(t_1, t_2) \mapsto (t_1 + \varepsilon, t_2 + \varepsilon)$ forces $\lambda_1 = \mathrm{lam}\,0 =
0$. -/
theorem lam_zero_eq_zero_of_stationary_time_shift {c m : ℝ} {V : ℝ → ℝ}
    {γi γf ti tDoti xi xDoti : ℝ} {t1 x1 t2 x2 : ℝ → ℝ} {lam : Fin 8 → ℝ}
    (hstat : HasDerivAt (fun ε ↦ ivpLagrangeAction c m V γi γf ti tDoti xi xDoti
      (fun γ ↦ t1 γ + ε) x1 (fun γ ↦ t2 γ + ε) x2 lam) 0 0) :
    lam 0 = 0 := by
  set E₀ := ivpLagrangeAction c m V γi γf ti tDoti xi xDoti t1 x1 t2 x2 lam
  have heq : (fun ε ↦ ivpLagrangeAction c m V γi γf ti tDoti xi xDoti
      (fun γ ↦ t1 γ + ε) x1 (fun γ ↦ t2 γ + ε) x2 lam) = fun ε ↦ E₀ + lam 0 * ε := by
    ext ε
    linarith [ivpLagrangeAction_time_shift_sub c m V γi γf ti tDoti xi xDoti t1 x1 t2 x2 lam ε]
  rw [heq] at hstat
  have hd : HasDerivAt (fun ε ↦ E₀ + lam 0 * ε) (lam 0) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (lam 0)).const_add E₀).congr_deriv (by ring)
  exact hd.unique hstat

/-- Stationarity of `ivpLagrangeAction` under backward-branch constant time shifts
$t_2 \mapsto t_2 + \varepsilon$ forces $\lambda_5 = \mathrm{lam}\,4 = 0$. -/
theorem lam_four_eq_zero_of_stationary_branch2_time_shift {c m : ℝ} {V : ℝ → ℝ}
    {γi γf ti tDoti xi xDoti : ℝ} {t1 x1 t2 x2 : ℝ → ℝ} {lam : Fin 8 → ℝ}
    (hstat : HasDerivAt (fun ε ↦ ivpLagrangeAction c m V γi γf ti tDoti xi xDoti
      t1 x1 (fun γ ↦ t2 γ + ε) x2 lam) 0 0) :
    lam 4 = 0 := by
  set E₀ := ivpLagrangeAction c m V γi γf ti tDoti xi xDoti t1 x1 t2 x2 lam
  have heq : (fun ε ↦ ivpLagrangeAction c m V γi γf ti tDoti xi xDoti
      t1 x1 (fun γ ↦ t2 γ + ε) x2 lam) = fun ε ↦ E₀ + (-lam 4) * ε := by
    ext ε
    linarith [ivpLagrangeAction_branch2_time_shift_sub
      c m V γi γf ti tDoti xi xDoti t1 x1 t2 x2 lam ε]
  rw [heq] at hstat
  have hd : HasDerivAt (fun ε ↦ E₀ + (-lam 4) * ε) (-lam 4) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (-lam 4)).const_add E₀).congr_deriv (by ring)
  exact neg_eq_zero.mp (hd.unique hstat)

end ExplicitMultiplierAction

/-! ### Central and relative coordinates (Keldysh / Galley rotation) -/

section CentralRelativeCoordinates

/-- The central (average) coordinate $u_+ = \frac{1}{2}(u_1 + u_2)$ of forward and backward
branches (Section 2, line 236). -/
def centralCoord (u1 u2 : ℝ) : ℝ :=
  2⁻¹ * (u1 + u2)

/-- Definitional formula for `centralCoord`. -/
theorem centralCoord_def (u1 u2 : ℝ) : centralCoord u1 u2 = 2⁻¹ * (u1 + u2) := rfl

/-- The relative (difference) coordinate $u_- = u_1 - u_2$ of forward and backward branches
(Section 2, line 236). -/
def relativeCoord (u1 u2 : ℝ) : ℝ :=
  u1 - u2

/-- Definitional formula for `relativeCoord`. -/
theorem relativeCoord_def (u1 u2 : ℝ) : relativeCoord u1 u2 = u1 - u2 := rfl

@[simp, grind =]
theorem centralCoord_same (u : ℝ) : centralCoord u u = u := by
  rw [centralCoord_def]; ring

@[simp, grind =]
theorem relativeCoord_same (u : ℝ) : relativeCoord u u = 0 := by
  rw [relativeCoord_def]; ring

/-- Reconstruction of the forward coordinate $u_1 = u_+ + \frac{1}{2} u_-$. -/
theorem branch1_eq_central_add_half_relative (u1 u2 : ℝ) :
    u1 = centralCoord u1 u2 + 2⁻¹ * relativeCoord u1 u2 := by
  rw [centralCoord_def, relativeCoord_def]; ring

/-- Reconstruction of the backward coordinate $u_2 = u_+ - \frac{1}{2} u_-$. -/
theorem branch2_eq_central_sub_half_relative (u1 u2 : ℝ) :
    u2 = centralCoord u1 u2 - 2⁻¹ * relativeCoord u1 u2 := by
  rw [centralCoord_def, relativeCoord_def]; ring

/-- **Central-relative decomposition of the doubled-DOF world-line Lagrangian.** Writing
$t_+ = \frac{1}{2}(t_1 + t_2)$, $t_- = t_1 - t_2$, $x_+ = \frac{1}{2}(x_1 + x_2)$, and
$x_- = x_1 - x_2$, the doubled-DOF Lagrangian `ivpLagrangian` splits bilinearly into
central-relative kinetic couplings plus the potential-metric difference. -/
theorem ivpLagrangian_eq_central_relative (c m : ℝ) (V : ℝ → ℝ)
    (t1Dot x1 x1Dot t2Dot x2 x2Dot : ℝ) :
    ivpLagrangian c m V t1Dot x1 x1Dot t2Dot x2 x2Dot =
      2⁻¹ * (effectiveMetricG00 c m V x1 + effectiveMetricG00 c m V x2) *
          centralCoord t1Dot t2Dot * relativeCoord t1Dot t2Dot +
        2⁻¹ * (effectiveMetricG00 c m V x1 - effectiveMetricG00 c m V x2) *
          (centralCoord t1Dot t2Dot ^ 2 + (2⁻¹ * relativeCoord t1Dot t2Dot) ^ 2) -
        centralCoord x1Dot x2Dot * relativeCoord x1Dot x2Dot := by
  rw [ivpLagrangian_def, bvpLagrangian_def, bvpLagrangian_def, centralCoord_def, centralCoord_def,
    relativeCoord_def, relativeCoord_def]
  ring

end CentralRelativeCoordinates

/-! ### 1D Schwartz distribution formulation and modified Noether charges -/

section DistributionalFormulation

/-- **Distributional derivative of a $C^1$ regular distribution on $\mathbb{R}$.** For any
$f : \mathbb{R} \to \mathbb{R}$ with `ContDiff ℝ 1 f`, the directional derivative $\partial_1$ of
`Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤` in `𝓓'((⊤ : Opens ℝ), ℝ)` equals the regular
distribution induced by `deriv f`. -/
theorem lineDerivOp_one_ofFun_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ) f MeasureTheory.volume ⊤) =
      Distribution.ofFun (⊤ : Opens ℝ) (deriv f) MeasureTheory.volume ⊤ := by
  ext φ
  have hf_loc : LocallyIntegrableOn f (⊤ : Opens ℝ) volume :=
    hf.continuous.locallyIntegrable.locallyIntegrableOn _
  have hdf_loc : LocallyIntegrableOn (deriv f) (⊤ : Opens ℝ) volume :=
    (hf.continuous_deriv le_rfl).locallyIntegrable.locallyIntegrableOn _
  rw [Distribution.lineDerivOp_apply_apply, map_neg,
    Distribution.ofFun_apply hf_loc, Distribution.ofFun_apply hdf_loc]
  obtain ⟨R, hR_pos, hR_supp⟩ : ∃ R : ℝ, 0 < R ∧ tsupport (φ : ℝ → ℝ) ⊆ Ioo (-R) R := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_ball (0 : ℝ) |>.mp φ.hasCompactSupport.isBounded
    refine ⟨max R 1, by positivity, hR.trans ?_⟩
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact Ioo_subset_Ioo (neg_le_neg (le_max_left R 1)) (le_max_left R 1)
  have hφ_out : ∀ x, x ∉ Ioo (-R) R → (φ : ℝ → ℝ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hR_supp hmem)
  have hdφ_out : ∀ x, x ∉ Ioo (-R) R → ∂_{(1 : ℝ)} φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx (hR_supp (TestFunction.tsupport_lineDerivOp_subset φ 1 hmem))
  have hint_lhs : (∫ x, ∂_{(1 : ℝ)} φ x • f x) = ∫ x in (-R)..R, f x * deriv (φ : ℝ → ℝ) x := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
    · refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      rw [TestFunction.lineDerivOp_one_apply_eq_deriv, smul_eq_mul, mul_comm]
    · rw [hdφ_out x fun h ↦ hx ⟨h.1, h.2.le⟩, zero_smul]
  have hint_rhs : (∫ x, φ x • deriv f x) = ∫ x in (-R)..R, deriv f x * φ x := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
    · exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by rw [smul_eq_mul, mul_comm]
    · rw [hφ_out x fun h ↦ hx ⟨h.1, h.2.le⟩, zero_smul]
  rw [hint_lhs, hint_rhs]
  have hφ_cd : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
    (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hφ_cd.differentiable one_ne_zero x).hasDerivAt)
    ((hf.continuous_deriv le_rfl).intervalIntegrable (-R) R)
    ((hφ_cd.continuous_deriv le_rfl).intervalIntegrable (-R) R)
  rw [hibp, hφ_out R fun h ↦ h.2.ne rfl, hφ_out (-R) fun h ↦ h.1.ne rfl]
  ring

/-- The forward-branch modified Lagrangian distribution $\tilde E_{\mathrm{BVP}}^{(1)} \in
\mathcal{D}'(\mathbb{R})$, combining the bulk world-line Lagrangian density on
$[\gamma_i, \gamma_f]$ with the initial-condition Dirac mass at $\gamma_i$ (`lam 0`..`lam 3`) and
the forward endpoint connecting Dirac mass at $\gamma_f$ (`lam 4`..`lam 7`). -/
def modifiedBvpDist1 (c m : ℝ) (V : ℝ → ℝ)
    (γi γf ti tDoti xi xDoti : ℝ) (t1 x1 : ℝ → ℝ) (lam : Fin 8 → ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  Distribution.ofFun (⊤ : Opens ℝ)
      ((Icc γi γf).indicator (fun γ ↦ bvpLagrangian c m V (deriv t1 γ) (x1 γ) (deriv x1 γ)))
      MeasureTheory.volume ⊤ +
    (lam 0 * (t1 γi - ti) + lam 1 * (deriv t1 γi - tDoti) +
      lam 2 * (x1 γi - xi) + lam 3 * (deriv x1 γi - xDoti)) • Distribution.delta γi +
    (lam 4 * t1 γf + lam 5 * deriv t1 γf + lam 6 * x1 γf + lam 7 * deriv x1 γf) •
      Distribution.delta γf

/-- Definitional formula for `modifiedBvpDist1`. -/
theorem modifiedBvpDist1_def (c m : ℝ) (V : ℝ → ℝ)
    (γi γf ti tDoti xi xDoti : ℝ) (t1 x1 : ℝ → ℝ) (lam : Fin 8 → ℝ) :
    modifiedBvpDist1 c m V γi γf ti tDoti xi xDoti t1 x1 lam =
      Distribution.ofFun (⊤ : Opens ℝ)
          ((Icc γi γf).indicator (fun γ ↦ bvpLagrangian c m V (deriv t1 γ) (x1 γ) (deriv x1 γ)))
          MeasureTheory.volume ⊤ +
        (lam 0 * (t1 γi - ti) + lam 1 * (deriv t1 γi - tDoti) +
          lam 2 * (x1 γi - xi) + lam 3 * (deriv x1 γi - xDoti)) • Distribution.delta γi +
        (lam 4 * t1 γf + lam 5 * deriv t1 γf + lam 6 * x1 γf + lam 7 * deriv x1 γf) •
          Distribution.delta γf := rfl

@[simp, grind =]
theorem modifiedBvpDist1_apply (c m : ℝ) (V : ℝ → ℝ)
    (γi γf ti tDoti xi xDoti : ℝ) (t1 x1 : ℝ → ℝ) (lam : Fin 8 → ℝ)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    modifiedBvpDist1 c m V γi γf ti tDoti xi xDoti t1 x1 lam φ =
      Distribution.ofFun (⊤ : Opens ℝ)
          ((Icc γi γf).indicator (fun γ ↦ bvpLagrangian c m V (deriv t1 γ) (x1 γ) (deriv x1 γ)))
          MeasureTheory.volume ⊤ φ +
        (lam 0 * (t1 γi - ti) + lam 1 * (deriv t1 γi - tDoti) +
          lam 2 * (x1 γi - xi) + lam 3 * (deriv x1 γi - xDoti)) * φ γi +
        (lam 4 * t1 γf + lam 5 * deriv t1 γf + lam 6 * x1 γf + lam 7 * deriv x1 γf) * φ γf := by
  simp [modifiedBvpDist1_def]

/-- The backward-branch modified Lagrangian distribution $\tilde E_{\mathrm{BVP}}^{(2)} \in
\mathcal{D}'(\mathbb{R})$, combining the backward bulk world-line Lagrangian density on
$[\gamma_i, \gamma_f]$ with the backward endpoint connecting Dirac mass at $\gamma_f$
(`lam 4`..`lam 7`). -/
def modifiedBvpDist2 (c m : ℝ) (V : ℝ → ℝ)
    (γi γf : ℝ) (t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  Distribution.ofFun (⊤ : Opens ℝ)
      ((Icc γi γf).indicator (fun γ ↦ bvpLagrangian c m V (deriv t2 γ) (x2 γ) (deriv x2 γ)))
      MeasureTheory.volume ⊤ +
    (lam 4 * t2 γf + lam 5 * deriv t2 γf + lam 6 * x2 γf + lam 7 * deriv x2 γf) •
      Distribution.delta γf

/-- Definitional formula for `modifiedBvpDist2`. -/
theorem modifiedBvpDist2_def (c m : ℝ) (V : ℝ → ℝ)
    (γi γf : ℝ) (t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) :
    modifiedBvpDist2 c m V γi γf t2 x2 lam =
      Distribution.ofFun (⊤ : Opens ℝ)
          ((Icc γi γf).indicator (fun γ ↦ bvpLagrangian c m V (deriv t2 γ) (x2 γ) (deriv x2 γ)))
          MeasureTheory.volume ⊤ +
        (lam 4 * t2 γf + lam 5 * deriv t2 γf + lam 6 * x2 γf + lam 7 * deriv x2 γf) •
          Distribution.delta γf := rfl

@[simp, grind =]
theorem modifiedBvpDist2_apply (c m : ℝ) (V : ℝ → ℝ)
    (γi γf : ℝ) (t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    modifiedBvpDist2 c m V γi γf t2 x2 lam φ =
      Distribution.ofFun (⊤ : Opens ℝ)
          ((Icc γi γf).indicator (fun γ ↦ bvpLagrangian c m V (deriv t2 γ) (x2 γ) (deriv x2 γ)))
          MeasureTheory.volume ⊤ φ +
        (lam 4 * t2 γf + lam 5 * deriv t2 γf + lam 6 * x2 γf + lam 7 * deriv x2 γf) * φ γf := by
  simp [modifiedBvpDist2_def]

private lemma ofFun_indicator_Icc_bvpLagrangian_eq_bvpAction (c m : ℝ) {V : ℝ → ℝ}
    (hV : Continuous V) {γi γf : ℝ} (hγ : γi ≤ γf) {t x : ℝ → ℝ}
    (ht : ContDiff ℝ 1 t) (hx : ContDiff ℝ 1 x) {χ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hχ : ∀ γ ∈ Icc γi γf, (χ : ℝ → ℝ) γ = 1) :
    Distribution.ofFun (⊤ : Opens ℝ)
        ((Icc γi γf).indicator (fun γ ↦ bvpLagrangian c m V (deriv t γ) (x γ) (deriv x γ)))
        MeasureTheory.volume ⊤ χ =
      bvpAction c m V γi γf t x := by
  set g : ℝ → ℝ := fun γ ↦ bvpLagrangian c m V (deriv t γ) (x γ) (deriv x γ)
  have hg : Continuous g := by
    have h1 : Continuous (fun γ ↦ effectiveMetricG00 c m V (x γ)) := by
      rw [funext (effectiveMetricG00_def c m V)]
      exact continuous_const.add ((continuous_const.mul (hV.comp hx.continuous)).div_const m)
    have h2 : g =
        fun γ ↦ 2⁻¹ * (effectiveMetricG00 c m V (x γ) * deriv t γ ^ 2 - deriv x γ ^ 2) := by
      ext γ; dsimp only [g]; rw [bvpLagrangian_def]
    rw [h2]
    exact continuous_const.mul
      ((h1.mul ((ht.continuous_deriv le_rfl).pow 2)).sub ((hx.continuous_deriv le_rfl).pow 2))
  have hint_ind : Integrable ((Icc γi γf).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hg.continuousOn.integrableOn_Icc
  rw [Distribution.ofFun_apply (hint_ind.locallyIntegrable.locallyIntegrableOn _)]
  have hsmul : (fun γ ↦ (χ : ℝ → ℝ) γ • (Icc γi γf).indicator g γ) =
      (Icc γi γf).indicator (fun γ ↦ (χ : ℝ → ℝ) γ * g γ) := by
    ext γ; by_cases hmem : γ ∈ Icc γi γf <;> simp [hmem]
  rw [hsmul, integral_indicator measurableSet_Icc]
  have hcongr : ∫ γ in Icc γi γf, (χ : ℝ → ℝ) γ * g γ = ∫ γ in Icc γi γf, g γ :=
    setIntegral_congr_fun measurableSet_Icc fun γ hγ_mem ↦ by rw [hχ γ hγ_mem, one_mul]
  rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hγ, bvpAction_def]

/-- **Distributional representation of `ivpLagrangeAction`.** For $\gamma_i \le \gamma_f$,
continuous potential $V$, $C^1$ trajectories $(t_1, x_1)$ and $(t_2, x_2)$, and any smooth
compactly supported test function $\chi \in \mathcal{D}(\mathbb{R})$ equal to $1$ on
$[\gamma_i, \gamma_f]$, pairing $\tilde E_{\mathrm{BVP}}^{(1)} - \tilde E_{\mathrm{BVP}}^{(2)}$
with $\chi$ recovers $\mathcal{E}_{\mathrm{IVP}}^\lambda$ exactly. -/
theorem modifiedBvpDist_sub_apply_eq_ivpLagrangeAction (c m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    {γi γf : ℝ} (hγ : γi ≤ γf) (ti tDoti xi xDoti : ℝ)
    {t1 x1 t2 x2 : ℝ → ℝ} (ht1 : ContDiff ℝ 1 t1) (hx1 : ContDiff ℝ 1 x1)
    (ht2 : ContDiff ℝ 1 t2) (hx2 : ContDiff ℝ 1 x2) (lam : Fin 8 → ℝ)
    {χ : 𝓓((⊤ : Opens ℝ), ℝ)} (hχ : ∀ γ ∈ Icc γi γf, (χ : ℝ → ℝ) γ = 1) :
    (modifiedBvpDist1 c m V γi γf ti tDoti xi xDoti t1 x1 lam -
        modifiedBvpDist2 c m V γi γf t2 x2 lam) χ =
      ivpLagrangeAction c m V γi γf ti tDoti xi xDoti t1 x1 t2 x2 lam := by
  have hχi : (χ : ℝ → ℝ) γi = 1 := hχ γi ⟨le_rfl, hγ⟩
  have hχf : (χ : ℝ → ℝ) γf = 1 := hχ γf ⟨hγ, le_rfl⟩
  simp only [sub_apply, modifiedBvpDist1_apply, modifiedBvpDist2_apply,
    ofFun_indicator_Icc_bvpLagrangian_eq_bvpAction c m hV hγ ht1 hx1 hχ,
    ofFun_indicator_Icc_bvpLagrangian_eq_bvpAction c m hV hγ ht2 hx2 hχ, hχi, hχf]
  rw [ivpLagrangeAction_def, ivpAction_eq_sub_bvpAction c m hV γi γf ht1 hx1 ht2 hx2]; ring

/-- The forward-branch modified distributional Noether charge
$Q_{t,1}^\lambda = \frac{\partial \tilde E_{\mathrm{BVP}}^{(1)}}{\partial \dot t_1} =
g_{00}(x_1)\dot t_1 + \lambda_2 \delta_{\gamma_i} + \lambda_6 \delta_{\gamma_f}$ in
`𝓓'((⊤ : Opens ℝ), ℝ)` (`lam 1` corresponds to $\lambda_2$ and `lam 5` to $\lambda_6$). -/
def modifiedNoetherChargeDist1 (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ)
    (t1 x1 : ℝ → ℝ) (lam : Fin 8 → ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  Distribution.ofFun (⊤ : Opens ℝ)
      (fun γ ↦ continuumNoetherCharge c m V (deriv t1 γ) (x1 γ)) MeasureTheory.volume ⊤ +
    lam 1 • Distribution.delta γi + lam 5 • Distribution.delta γf

/-- Definitional formula for `modifiedNoetherChargeDist1`. -/
theorem modifiedNoetherChargeDist1_def (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ)
    (t1 x1 : ℝ → ℝ) (lam : Fin 8 → ℝ) :
    modifiedNoetherChargeDist1 c m V γi γf t1 x1 lam =
      Distribution.ofFun (⊤ : Opens ℝ)
          (fun γ ↦ continuumNoetherCharge c m V (deriv t1 γ) (x1 γ)) MeasureTheory.volume ⊤ +
        lam 1 • Distribution.delta γi + lam 5 • Distribution.delta γf := rfl

@[simp, grind =]
theorem modifiedNoetherChargeDist1_apply (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ)
    (t1 x1 : ℝ → ℝ) (lam : Fin 8 → ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    modifiedNoetherChargeDist1 c m V γi γf t1 x1 lam φ =
      Distribution.ofFun (⊤ : Opens ℝ)
          (fun γ ↦ continuumNoetherCharge c m V (deriv t1 γ) (x1 γ)) MeasureTheory.volume ⊤ φ +
        lam 1 * φ γi + lam 5 * φ γf := by simp [modifiedNoetherChargeDist1_def]

/-- Integral evaluation of `modifiedNoetherChargeDist1` for continuous $V$, $C^1$ time path $t_1$,
and continuous spatial path $x_1$. -/
theorem modifiedNoetherChargeDist1_apply_integral (c m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (γi γf : ℝ) {t1 x1 : ℝ → ℝ} (ht1 : ContDiff ℝ 1 t1) (hx1 : Continuous x1)
    (lam : Fin 8 → ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    modifiedNoetherChargeDist1 c m V γi γf t1 x1 lam φ =
      (∫ γ, φ γ * continuumNoetherCharge c m V (deriv t1 γ) (x1 γ)) +
        lam 1 * φ γi + lam 5 * φ γf := by
  have hcont : Continuous (fun γ ↦ continuumNoetherCharge c m V (deriv t1 γ) (x1 γ)) := by
    have h2 : (fun γ ↦ continuumNoetherCharge c m V (deriv t1 γ) (x1 γ)) =
        fun γ ↦ (c ^ 2 + 2 * V (x1 γ) / m) * deriv t1 γ := by
      ext γ; rw [continuumNoetherCharge_def, effectiveMetricG00_def]
    rw [h2]
    exact (continuous_const.add ((continuous_const.mul (hV.comp hx1)).div_const m)).mul
      (ht1.continuous_deriv le_rfl)
  rw [modifiedNoetherChargeDist1_apply,
    Distribution.ofFun_apply (hcont.locallyIntegrable.locallyIntegrableOn _)]
  simp [smul_eq_mul]

/-- The backward-branch modified distributional Noether charge
$Q_{t,2}^\lambda = \frac{\partial \tilde E_{\mathrm{BVP}}^{(2)}}{\partial \dot t_2} =
g_{00}(x_2)\dot t_2 + \lambda_6 \delta_{\gamma_f}$ in `𝓓'((⊤ : Opens ℝ), ℝ)`. -/
def modifiedNoetherChargeDist2 (c m : ℝ) (V : ℝ → ℝ) (γf : ℝ)
    (t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  Distribution.ofFun (⊤ : Opens ℝ)
      (fun γ ↦ continuumNoetherCharge c m V (deriv t2 γ) (x2 γ)) MeasureTheory.volume ⊤ +
    lam 5 • Distribution.delta γf

/-- Definitional formula for `modifiedNoetherChargeDist2`. -/
theorem modifiedNoetherChargeDist2_def (c m : ℝ) (V : ℝ → ℝ) (γf : ℝ)
    (t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) :
    modifiedNoetherChargeDist2 c m V γf t2 x2 lam =
      Distribution.ofFun (⊤ : Opens ℝ)
          (fun γ ↦ continuumNoetherCharge c m V (deriv t2 γ) (x2 γ)) MeasureTheory.volume ⊤ +
        lam 5 • Distribution.delta γf := rfl

@[simp, grind =]
theorem modifiedNoetherChargeDist2_apply (c m : ℝ) (V : ℝ → ℝ) (γf : ℝ)
    (t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    modifiedNoetherChargeDist2 c m V γf t2 x2 lam φ =
      Distribution.ofFun (⊤ : Opens ℝ)
          (fun γ ↦ continuumNoetherCharge c m V (deriv t2 γ) (x2 γ)) MeasureTheory.volume ⊤ φ +
        lam 5 * φ γf := by simp [modifiedNoetherChargeDist2_def]

/-- Integral evaluation of `modifiedNoetherChargeDist2` for continuous $V$, $C^1$ time path $t_2$,
and continuous spatial path $x_2$. -/
theorem modifiedNoetherChargeDist2_apply_integral (c m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (γf : ℝ) {t2 x2 : ℝ → ℝ} (ht2 : ContDiff ℝ 1 t2) (hx2 : Continuous x2)
    (lam : Fin 8 → ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    modifiedNoetherChargeDist2 c m V γf t2 x2 lam φ =
      (∫ γ, φ γ * continuumNoetherCharge c m V (deriv t2 γ) (x2 γ)) + lam 5 * φ γf := by
  have hcont : Continuous (fun γ ↦ continuumNoetherCharge c m V (deriv t2 γ) (x2 γ)) := by
    have h2 : (fun γ ↦ continuumNoetherCharge c m V (deriv t2 γ) (x2 γ)) =
        fun γ ↦ (c ^ 2 + 2 * V (x2 γ) / m) * deriv t2 γ := by
      ext γ; rw [continuumNoetherCharge_def, effectiveMetricG00_def]
    rw [h2]
    exact (continuous_const.add ((continuous_const.mul (hV.comp hx2)).div_const m)).mul
      (ht2.continuous_deriv le_rfl)
  rw [modifiedNoetherChargeDist2_apply,
    Distribution.ofFun_apply (hcont.locallyIntegrable.locallyIntegrableOn _)]
  simp [smul_eq_mul]

private lemma contDiff_noetherCurve (c m : ℝ) {V t x : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (ht : ContDiff ℝ 2 t) (hx : ContDiff ℝ 1 x) :
    ContDiff ℝ 1 (fun s ↦ continuumNoetherCharge c m V (deriv t s) (x s)) := by
  have h2 : (fun s ↦ continuumNoetherCharge c m V (deriv t s) (x s)) =
      fun s ↦ (c ^ 2 + 2 * V (x s) / m) * deriv t s := by
    ext s; rw [continuumNoetherCharge_def, effectiveMetricG00_def]
  rw [h2]
  exact (contDiff_const.add ((contDiff_const.mul (hV.comp hx)).div_const m)).mul ht.deriv'

/-- **Distributional derivative of the forward modified Noether charge $Q_{t,1}^\lambda$.** For
$C^1$ potential $V$, $C^2$ time trajectory $t_1$, and $C^1$ spatial trajectory $x_1$,
$\partial_1 Q_{t,1}^\lambda$ equals the negative continuum temporal Euler–Lagrange residual plus
$\lambda_2 \delta'_{\gamma_i} + \lambda_6 \delta'_{\gamma_f}$. -/
theorem lineDerivOp_modifiedNoetherChargeDist1 (c m : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (γi γf : ℝ) {t1 x1 : ℝ → ℝ} (ht1 : ContDiff ℝ 2 t1) (hx1 : ContDiff ℝ 1 x1)
    (lam : Fin 8 → ℝ) :
    ∂_{(1 : ℝ)} (modifiedNoetherChargeDist1 c m V γi γf t1 x1 lam) =
      Distribution.ofFun (⊤ : Opens ℝ) (fun γ ↦ -temporalELResidual c m V t1 x1 γ)
          MeasureTheory.volume ⊤ +
        lam 1 • Distribution.deltaDeriv γi 1 + lam 5 • Distribution.deltaDeriv γf 1 := by
  have hQ := contDiff_noetherCurve c m hV ht1 hx1
  rw [modifiedNoetherChargeDist1_def, lineDerivOp_add, lineDerivOp_add,
    lineDerivOp_one_ofFun_of_contDiff hQ, lineDerivOp_smul, lineDerivOp_smul,
    ← Distribution.deltaDeriv_zero γi, Distribution.lineDerivOp_one_deltaDeriv,
    ← Distribution.deltaDeriv_zero γf, Distribution.lineDerivOp_one_deltaDeriv]
  have hfun : deriv (fun s ↦ continuumNoetherCharge c m V (deriv t1 s) (x1 s)) =
      fun γ ↦ -temporalELResidual c m V t1 x1 γ := by ext γ; simp [temporalELResidual_def]
  rw [hfun]

/-- **Distributional derivative of the backward modified Noether charge $Q_{t,2}^\lambda$.** For
$C^1$ potential $V$, $C^2$ time trajectory $t_2$, and $C^1$ spatial trajectory $x_2$,
$\partial_1 Q_{t,2}^\lambda$ equals the negative backward temporal Euler–Lagrange residual plus
$\lambda_6 \delta'_{\gamma_f}$. -/
theorem lineDerivOp_modifiedNoetherChargeDist2 (c m : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (γf : ℝ) {t2 x2 : ℝ → ℝ} (ht2 : ContDiff ℝ 2 t2) (hx2 : ContDiff ℝ 1 x2)
    (lam : Fin 8 → ℝ) :
    ∂_{(1 : ℝ)} (modifiedNoetherChargeDist2 c m V γf t2 x2 lam) =
      Distribution.ofFun (⊤ : Opens ℝ) (fun γ ↦ -temporalELResidual c m V t2 x2 γ)
          MeasureTheory.volume ⊤ +
        lam 5 • Distribution.deltaDeriv γf 1 := by
  have hQ := contDiff_noetherCurve c m hV ht2 hx2
  rw [modifiedNoetherChargeDist2_def, lineDerivOp_add, lineDerivOp_one_ofFun_of_contDiff hQ,
    lineDerivOp_smul, ← Distribution.deltaDeriv_zero γf, Distribution.lineDerivOp_one_deltaDeriv]
  have hfun : deriv (fun s ↦ continuumNoetherCharge c m V (deriv t2 s) (x2 s)) =
      fun γ ↦ -temporalELResidual c m V t2 x2 γ := by ext γ; simp [temporalELResidual_def]
  rw [hfun]

/-- The forward-branch modified distributional temporal Euler–Lagrange operator
$\frac{\partial \tilde E_{\mathrm{BVP}}^{(1)}}{\partial t_1} -
\partial_\gamma \frac{\partial \tilde E_{\mathrm{BVP}}^{(1)}}{\partial \dot t_1}$, combining the
continuum temporal Euler–Lagrange residual with $\lambda_1 \delta_{\gamma_i} +
\lambda_5 \delta_{\gamma_f} - \lambda_2 \delta'_{\gamma_i} - \lambda_6 \delta'_{\gamma_f}$. -/
def modifiedTemporalELDist1 (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ)
    (t1 x1 : ℝ → ℝ) (lam : Fin 8 → ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  Distribution.ofFun (⊤ : Opens ℝ) (temporalELResidual c m V t1 x1) MeasureTheory.volume ⊤ +
    lam 0 • Distribution.delta γi + lam 4 • Distribution.delta γf -
    lam 1 • Distribution.deltaDeriv γi 1 - lam 5 • Distribution.deltaDeriv γf 1

/-- Definitional formula for `modifiedTemporalELDist1`. -/
theorem modifiedTemporalELDist1_def (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ)
    (t1 x1 : ℝ → ℝ) (lam : Fin 8 → ℝ) :
    modifiedTemporalELDist1 c m V γi γf t1 x1 lam =
      Distribution.ofFun (⊤ : Opens ℝ) (temporalELResidual c m V t1 x1) MeasureTheory.volume ⊤ +
        lam 0 • Distribution.delta γi + lam 4 • Distribution.delta γf -
        lam 1 • Distribution.deltaDeriv γi 1 - lam 5 • Distribution.deltaDeriv γf 1 := rfl

@[simp, grind =]
theorem modifiedTemporalELDist1_apply (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ)
    (t1 x1 : ℝ → ℝ) (lam : Fin 8 → ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    modifiedTemporalELDist1 c m V γi γf t1 x1 lam φ =
      Distribution.ofFun (⊤ : Opens ℝ) (temporalELResidual c m V t1 x1) MeasureTheory.volume ⊤ φ +
        lam 0 * φ γi + lam 4 * φ γf + lam 1 * deriv (φ : ℝ → ℝ) γi +
        lam 5 * deriv (φ : ℝ → ℝ) γf := by
  simp only [modifiedTemporalELDist1_def, sub_apply, add_apply, smul_apply,
    Distribution.delta_apply, Distribution.deltaDeriv_apply, pow_one, iteratedDeriv_one,
    smul_eq_mul]
  ring

/-- The backward-branch modified distributional temporal Euler–Lagrange operator
$\frac{\partial \tilde E_{\mathrm{BVP}}^{(2)}}{\partial t_2} -
\partial_\gamma \frac{\partial \tilde E_{\mathrm{BVP}}^{(2)}}{\partial \dot t_2}$, combining the
backward temporal Euler–Lagrange residual with
$\lambda_5 \delta_{\gamma_f} - \lambda_6 \delta'_{\gamma_f}$. -/
def modifiedTemporalELDist2 (c m : ℝ) (V : ℝ → ℝ) (γf : ℝ)
    (t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  Distribution.ofFun (⊤ : Opens ℝ) (temporalELResidual c m V t2 x2) MeasureTheory.volume ⊤ +
    lam 4 • Distribution.delta γf - lam 5 • Distribution.deltaDeriv γf 1

/-- Definitional formula for `modifiedTemporalELDist2`. -/
theorem modifiedTemporalELDist2_def (c m : ℝ) (V : ℝ → ℝ) (γf : ℝ)
    (t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) :
    modifiedTemporalELDist2 c m V γf t2 x2 lam =
      Distribution.ofFun (⊤ : Opens ℝ) (temporalELResidual c m V t2 x2) MeasureTheory.volume ⊤ +
        lam 4 • Distribution.delta γf - lam 5 • Distribution.deltaDeriv γf 1 := rfl

@[simp, grind =]
theorem modifiedTemporalELDist2_apply (c m : ℝ) (V : ℝ → ℝ) (γf : ℝ)
    (t2 x2 : ℝ → ℝ) (lam : Fin 8 → ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    modifiedTemporalELDist2 c m V γf t2 x2 lam φ =
      Distribution.ofFun (⊤ : Opens ℝ) (temporalELResidual c m V t2 x2) MeasureTheory.volume ⊤ φ +
        lam 4 * φ γf + lam 5 * deriv (φ : ℝ → ℝ) γf := by
  simp only [modifiedTemporalELDist2_def, sub_apply, add_apply, smul_apply,
    Distribution.delta_apply, Distribution.deltaDeriv_apply, pow_one, iteratedDeriv_one,
    smul_eq_mul]
  ring

/-- Bridge expressing `modifiedTemporalELDist1` directly as
$\lambda_1 \delta_{\gamma_i} + \lambda_5 \delta_{\gamma_f} - \partial_1 Q_{t,1}^\lambda$. -/
theorem modifiedTemporalELDist1_eq_sub_lineDerivOp (c m : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (γi γf : ℝ) {t1 x1 : ℝ → ℝ} (ht1 : ContDiff ℝ 2 t1) (hx1 : ContDiff ℝ 1 x1)
    (lam : Fin 8 → ℝ) :
    modifiedTemporalELDist1 c m V γi γf t1 x1 lam =
      lam 0 • Distribution.delta γi + lam 4 • Distribution.delta γf -
        ∂_{(1 : ℝ)} (modifiedNoetherChargeDist1 c m V γi γf t1 x1 lam) := by
  rw [modifiedTemporalELDist1_def, lineDerivOp_modifiedNoetherChargeDist1 c m hV γi γf ht1 hx1 lam]
  have hneg : Distribution.ofFun (⊤ : Opens ℝ) (fun γ ↦ -temporalELResidual c m V t1 x1 γ)
        MeasureTheory.volume ⊤ =
      -Distribution.ofFun (⊤ : Opens ℝ) (temporalELResidual c m V t1 x1) MeasureTheory.volume ⊤ :=
    Distribution.ofFun_neg (f := temporalELResidual c m V t1 x1)
  rw [hneg]; abel

/-- Bridge expressing `modifiedTemporalELDist2` directly as
$\lambda_5 \delta_{\gamma_f} - \partial_1 Q_{t,2}^\lambda$. -/
theorem modifiedTemporalELDist2_eq_sub_lineDerivOp (c m : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (γf : ℝ) {t2 x2 : ℝ → ℝ} (ht2 : ContDiff ℝ 2 t2) (hx2 : ContDiff ℝ 1 x2)
    (lam : Fin 8 → ℝ) :
    modifiedTemporalELDist2 c m V γf t2 x2 lam =
      lam 4 • Distribution.delta γf -
        ∂_{(1 : ℝ)} (modifiedNoetherChargeDist2 c m V γf t2 x2 lam) := by
  rw [modifiedTemporalELDist2_def, lineDerivOp_modifiedNoetherChargeDist2 c m hV γf ht2 hx2 lam]
  have hneg : Distribution.ofFun (⊤ : Opens ℝ) (fun γ ↦ -temporalELResidual c m V t2 x2 γ)
        MeasureTheory.volume ⊤ =
      -Distribution.ofFun (⊤ : Opens ℝ) (temporalELResidual c m V t2 x2) MeasureTheory.volume ⊤ :=
    Distribution.ofFun_neg (f := temporalELResidual c m V t2 x2)
  rw [hneg]; abel

/-- **Distributional Noether identity for uniform dynamical time translations.** For $C^1$
potential $V$, $C^2$ time trajectories $t_1, t_2$, and $C^1$ spatial trajectories $x_1, x_2$, the
connecting multiplier $\lambda_5 \delta_{\gamma_f}$ (`lam 4`) and all derivative multipliers
$\lambda_2, \lambda_6$ (`lam 1`, `lam 5`) cancel between the Euler–Lagrange difference and
$\partial_1(Q_{t,1}^\lambda - Q_{t,2}^\lambda)$, leaving $\lambda_1 \delta_{\gamma_i} =
\mathrm{lam}\,0 \cdot \delta_{\gamma_i}$. -/
theorem noether_distributional_identity (c m : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (γi γf : ℝ) {t1 x1 t2 x2 : ℝ → ℝ}
    (ht1 : ContDiff ℝ 2 t1) (hx1 : ContDiff ℝ 1 x1)
    (ht2 : ContDiff ℝ 2 t2) (hx2 : ContDiff ℝ 1 x2)
    (lam : Fin 8 → ℝ) :
    (modifiedTemporalELDist1 c m V γi γf t1 x1 lam -
        modifiedTemporalELDist2 c m V γf t2 x2 lam) +
      ∂_{(1 : ℝ)} (modifiedNoetherChargeDist1 c m V γi γf t1 x1 lam -
        modifiedNoetherChargeDist2 c m V γf t2 x2 lam) =
      lam 0 • Distribution.delta γi := by
  have hsub (S T : 𝓓'((⊤ : Opens ℝ), ℝ)) : ∂_{(1 : ℝ)} (S - T) = ∂_{(1 : ℝ)} S - ∂_{(1 : ℝ)} T := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ T, lineDerivOp_add, lineDerivOp_smul,
      neg_one_smul, ← sub_eq_add_neg]
  rw [modifiedTemporalELDist1_eq_sub_lineDerivOp c m hV γi γf ht1 hx1 lam,
    modifiedTemporalELDist2_eq_sub_lineDerivOp c m hV γf ht2 hx2 lam, hsub]
  abel

private lemma smul_delta_top_eq_zero_iff (a γ₀ : ℝ) :
    a • (Distribution.delta γ₀ : 𝓓'((⊤ : Opens ℝ), ℝ)) = 0 ↔ a = 0 := by
  have hne : (Distribution.delta γ₀ : 𝓓'((⊤ : Opens ℝ), ℝ)) ≠ 0 := by
    rw [← Distribution.deltaDeriv_zero γ₀]
    exact (Distribution.linearIndependent_deltaDeriv (Ω := (⊤ : Opens ℝ)) (a := γ₀) trivial).ne_zero
      0
  exact smul_eq_zero.trans (or_iff_left hne)

/-- The distributional Noether combination vanishes identically in `𝓓'((⊤ : Opens ℝ), ℝ)` if and
only if $\lambda_1 = \mathrm{lam}\,0 = 0$. -/
theorem noether_distributional_identity_eq_zero_iff (c m : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (γi γf : ℝ) {t1 x1 t2 x2 : ℝ → ℝ}
    (ht1 : ContDiff ℝ 2 t1) (hx1 : ContDiff ℝ 1 x1)
    (ht2 : ContDiff ℝ 2 t2) (hx2 : ContDiff ℝ 1 x2)
    (lam : Fin 8 → ℝ) :
    (modifiedTemporalELDist1 c m V γi γf t1 x1 lam -
        modifiedTemporalELDist2 c m V γf t2 x2 lam) +
      ∂_{(1 : ℝ)} (modifiedNoetherChargeDist1 c m V γi γf t1 x1 lam -
        modifiedNoetherChargeDist2 c m V γf t2 x2 lam) = 0 ↔ lam 0 = 0 := by
  rw [noether_distributional_identity c m hV γi γf ht1 hx1 ht2 hx2 lam, smul_delta_top_eq_zero_iff]

/-- **Distributional conservation of $Q_{t,1}^\lambda - Q_{t,2}^\lambda$.** When both branch
temporal Euler–Lagrange distributions vanish and $\lambda_1 = \mathrm{lam}\,0 = 0$, the
distributional derivative $\partial_1(Q_{t,1}^\lambda - Q_{t,2}^\lambda)$ vanishes identically in
`𝓓'((⊤ : Opens ℝ), ℝ)`. -/
theorem lineDerivOp_modifiedNoetherChargeDist_sub_eq_zero (c m : ℝ) {V : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (γi γf : ℝ) {t1 x1 t2 x2 : ℝ → ℝ}
    (ht1 : ContDiff ℝ 2 t1) (hx1 : ContDiff ℝ 1 x1)
    (ht2 : ContDiff ℝ 2 t2) (hx2 : ContDiff ℝ 1 x2)
    {lam : Fin 8 → ℝ}
    (hEL1 : modifiedTemporalELDist1 c m V γi γf t1 x1 lam = 0)
    (hEL2 : modifiedTemporalELDist2 c m V γf t2 x2 lam = 0)
    (hlam0 : lam 0 = 0) :
    ∂_{(1 : ℝ)} (modifiedNoetherChargeDist1 c m V γi γf t1 x1 lam -
        modifiedNoetherChargeDist2 c m V γf t2 x2 lam) = 0 := by
  have h := noether_distributional_identity c m hV γi γf ht1 hx1 ht2 hx2 lam
  rw [hEL1, hEL2, sub_zero, zero_add, hlam0, zero_smul] at h
  exact h

/-- **Exact distributional conservation of the forward modified Noether charge $Q_{t,1}^\lambda$.**
When the forward temporal Euler–Lagrange distribution vanishes and the non-derivative time
multipliers satisfy $\lambda_1 = \mathrm{lam}\,0 = 0$ and $\lambda_5 = \mathrm{lam}\,4 = 0$,
$\partial_1 Q_{t,1}^\lambda = 0$ in `𝓓'((⊤ : Opens ℝ), ℝ)`. -/
theorem lineDerivOp_modifiedNoetherChargeDist1_eq_zero (c m : ℝ) {V : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (γi γf : ℝ) {t1 x1 : ℝ → ℝ}
    (ht1 : ContDiff ℝ 2 t1) (hx1 : ContDiff ℝ 1 x1) {lam : Fin 8 → ℝ}
    (hEL1 : modifiedTemporalELDist1 c m V γi γf t1 x1 lam = 0)
    (hlam0 : lam 0 = 0) (hlam4 : lam 4 = 0) :
    ∂_{(1 : ℝ)} (modifiedNoetherChargeDist1 c m V γi γf t1 x1 lam) = 0 := by
  have h := modifiedTemporalELDist1_eq_sub_lineDerivOp c m hV γi γf ht1 hx1 lam
  rw [hEL1, hlam0, hlam4, zero_smul, zero_smul, add_zero, zero_sub] at h
  exact neg_eq_zero.mp h.symm

/-- **Physical-limit difference of the forward and backward modified Noether charges.** Along a
coincident trajectory $t_1 = t_2 = t$, $x_1 = x_2 = x$, both the bulk Noether charge and the
endpoint multiplier $\lambda_6 \delta_{\gamma_f}$ (`lam 5`) cancel, leaving
$Q_{t,1}^\lambda - Q_{t,2}^\lambda = \lambda_2 \delta_{\gamma_i} = \mathrm{lam}\,1 \cdot
\delta_{\gamma_i}$. -/
theorem modifiedNoetherChargeDist_sub_physical (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ)
    (t x : ℝ → ℝ) (lam : Fin 8 → ℝ) :
    modifiedNoetherChargeDist1 c m V γi γf t x lam -
      modifiedNoetherChargeDist2 c m V γf t x lam =
      lam 1 • Distribution.delta γi := by
  rw [modifiedNoetherChargeDist1_def, modifiedNoetherChargeDist2_def]; abel

/-- In the physical limit $t_1 = t_2$, $x_1 = x_2$ with $\lambda_2 = \mathrm{lam}\,1 = 0$, the
forward and backward modified distributional Noether charges coincide identically. -/
theorem modifiedNoetherChargeDist_sub_eq_zero_of_physical (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ)
    {t1 x1 t2 x2 : ℝ → ℝ} {lam : Fin 8 → ℝ}
    (ht_phys : t1 = t2) (hx_phys : x1 = x2) (hlam1 : lam 1 = 0) :
    modifiedNoetherChargeDist1 c m V γi γf t1 x1 lam -
      modifiedNoetherChargeDist2 c m V γf t2 x2 lam = 0 := by
  subst ht_phys hx_phys
  rw [modifiedNoetherChargeDist_sub_physical, hlam1, zero_smul]

/-- In the physical limit $t_1 = t_2$, $x_1 = x_2$, the forward and backward modified distributional
Noether charges agree if and only if $\lambda_2 = \mathrm{lam}\,1 = 0$. -/
theorem modifiedNoetherChargeDist_sub_eq_zero_iff_of_physical (c m : ℝ) (V : ℝ → ℝ) (γi γf : ℝ)
    {t1 x1 t2 x2 : ℝ → ℝ} (ht_phys : t1 = t2) (hx_phys : x1 = x2) (lam : Fin 8 → ℝ) :
    modifiedNoetherChargeDist1 c m V γi γf t1 x1 lam -
      modifiedNoetherChargeDist2 c m V γf t2 x2 lam = 0 ↔ lam 1 = 0 := by
  subst ht_phys hx_phys
  rw [modifiedNoetherChargeDist_sub_physical, smul_delta_top_eq_zero_iff]

end DistributionalFormulation

end

end Papers.arxiv_2312_09772
