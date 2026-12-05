module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Dektor, Daniele Venturi,
   "Coordinate-adaptive integration of PDEs on tensor manifolds", arXiv:2308.02659,
   https://arxiv.org/abs/2308.02659. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Dynamic Tensor Approximation and TDVP Variational Principle

Formalization of Sections 2.1 and 2.2 (equations `\eqref{Hilbert}`--`\eqref{E-L-scalar}` and
Proposition 2.1) of Alec Dektor and Daniele Venturi, *"Coordinate-adaptive integration of PDEs
on tensor manifolds"* (`arXiv:2308.02659`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_02659.L2Domain`: the ambient Hilbert space $L^2(\Omega)$ on a domain
  $\Omega \subseteq \mathbb{R}^d$ (`\eqref{Hilbert}`).
- `Papers.arxiv_2308_02659.tangentProj`, `Papers.arxiv_2308_02659.normalProj`: orthogonal
  projections $\mathcal{P}_T$ and $\mathcal{P}_N = \mathcal{I} - \mathcal{P}_T$ onto the tangent
  and normal subspaces at $v_{\bm r} \in \mathcal{M}_{\bm r}(t)$, together with their direct sum
  decomposition, orthogonality, Pythagorean identity, idempotence, and symmetry
  (`\eqref{tangent_normal_partition}`--`\eqref{tangent_plus_normal}`).
- `Papers.arxiv_2308_02659.projectedRhs`, `Papers.arxiv_2308_02659.normalResidualNorm`,
  `Papers.arxiv_2308_02659.error_deriv_bound_of_normalBound`: projected PDE dynamics and
  differential approximation-error bound controlled by the normal residual
  (`\eqref{nonlinear_IBVP_proj}`--`\eqref{normal_bound}`).
- `Papers.arxiv_2308_02659.tdvpCost`, `Papers.arxiv_2308_02659.tdvpCost_add_smul`,
  `Papers.arxiv_2308_02659.convexOn_tdvpCost`, `Papers.arxiv_2308_02659.hasDerivAt_tdvpCost`,
  `Papers.arxiv_2308_02659.isMinOn_tdvpCost_iff`: the convex time-dependent variational principle
  (TDVP) cost functional, its quadratic expansion, convexity, first variation, and global
  optimality characterization (`\eqref{TDVP}`--`\eqref{TTv}`).
- `Papers.arxiv_2308_02659.gradAdvOp`, `Papers.arxiv_2308_02659.tdvp_eulerLagrange_scalar`,
  `Papers.arxiv_2308_02659.tdvp_eulerLagrange_vec`,
  `Papers.arxiv_2308_02659.tdvp_normal_eq_zero_of_grad_ne_zero`: Proposition 2.1, deriving the
  componentwise and vector Euler--Lagrange linear system for optimal coordinate-flow generators
  and the zero-normal-component corollary when $\nabla_{\bm y} v_{\bm r} \neq 0$
  (`\eqref{E-L-scalar}`, `\eqref{linear_system_for_f}`).

## Source correspondence

- `\eqref{Hilbert}`: `L2Domain`
- `\eqref{tangent_normal_partition}`: `tangentNormal_isCompl`, `tangentNormal_sup_eq_top`
- `\eqref{tangent_plus_normal}`: `tangentProj`, `normalProj`, `normalProj_eq_one_sub_tangentProj`,
  `tangentProj_add_normalProj`, `inner_tangentProj_normalProj`,
  `norm_sq_eq_tangentProj_add_normalProj`, `normalProj_idem`, `inner_normalProj_left_eq_right`
- `\eqref{nonlinear_IBVP_proj}`--`\eqref{normal_bound}`: `projectedRhs`, `normalResidualNorm`,
  `error_deriv_bound_of_normalBound`
- `\eqref{TDVP}`, `\eqref{TDVP_cost_fun}`: `tdvpCost`, `tdvpCost_add_smul`, `convexOn_tdvpCost`,
  `isMinOn_tdvpCost_iff`
- `\eqref{TTv}`: `hasDerivAt_tdvpCost`, `hasDerivAt_tdvpCost_integral`
- Proposition 2.1, `\eqref{E-L-scalar}`, `\eqref{linear_system_for_f}`: `gradAdvOp`,
  `tdvp_eulerLagrange_scalar`, `tdvp_eulerLagrange_vec`, `tdvp_normal_eq_zero_of_grad_ne_zero`

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace MeasureTheory

namespace Papers.arxiv_2308_02659

/-! ### Ambient Hilbert Space and Orthogonal Projections -/

section Projections

variable {d : ℕ}

/-- The ambient Hilbert space $\mathcal{H}(\Omega) = L^2(\Omega)$ of square-integrable real-valued
functions on a spatial domain $\Omega \subseteq \mathbb{R}^d$ (`\eqref{Hilbert}`). -/
abbrev L2Domain (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Ω)

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Orthogonal projection $\mathcal{P}_T(v_{\bm r})$ onto the tangent space
$T = T_{v_{\bm r}} \mathcal{M}_{\bm r}$ (`\eqref{tangent_plus_normal}`). -/
noncomputable def tangentProj (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection] :
    L2Domain Ω →L[ℝ] L2Domain Ω :=
  T.starProjection

/-- Orthogonal projection $\mathcal{P}_N(v_{\bm r})$ onto the normal space
$N_{v_{\bm r}} \mathcal{M}_{\bm r} = T^\perp$ (`\eqref{tangent_plus_normal}`). -/
noncomputable def normalProj (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection] :
    L2Domain Ω →L[ℝ] L2Domain Ω :=
  Tᗮ.starProjection

@[simp]
theorem tangentProj_def (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection] :
    tangentProj T = T.starProjection :=
  rfl

@[simp]
theorem normalProj_def (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection] :
    normalProj T = Tᗮ.starProjection :=
  rfl

/-- Direct-sum complementarity $\mathcal{H}(\Omega) = T \oplus T^\perp$
(`\eqref{tangent_normal_partition}`). -/
theorem tangentNormal_isCompl (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection] :
    IsCompl T Tᗮ :=
  Submodule.isCompl_orthogonal T

/-- Span identity $T \sqcup T^\perp = \top$ for the tangent-normal decomposition
(`\eqref{tangent_normal_partition}`). -/
theorem tangentNormal_sup_eq_top (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection] :
    T ⊔ Tᗮ = ⊤ :=
  Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Identity $\mathcal{P}_N = \mathcal{I} - \mathcal{P}_T$ relating the normal and tangent
orthogonal projections (`\eqref{tangent_plus_normal}`). -/
theorem normalProj_eq_one_sub_tangentProj (T : Submodule ℝ (L2Domain Ω))
    [T.HasOrthogonalProjection] :
    normalProj T = 1 - tangentProj T :=
  Submodule.starProjection_orthogonal' T

/-- Orthogonal decomposition $w = \mathcal{P}_T w + \mathcal{P}_N w$ into tangential and normal
components (`\eqref{tangent_plus_normal}`). -/
theorem tangentProj_add_normalProj (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (w : L2Domain Ω) :
    tangentProj T w + normalProj T w = w :=
  Submodule.starProjection_add_starProjection_orthogonal w

/-- Orthogonality $\langle \mathcal{P}_T u, \mathcal{P}_N v \rangle_{L^2(\Omega)} = 0$ between
tangential and normal components. -/
theorem inner_tangentProj_normalProj (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (u v : L2Domain Ω) :
    ⟪tangentProj T u, normalProj T v⟫_ℝ = 0 := by
  have hmem : tangentProj T u ∈ T := Submodule.starProjection_apply_mem T u
  have horth : normalProj T v ∈ Tᗮ := Submodule.starProjection_apply_mem Tᗮ v
  exact (Submodule.mem_orthogonal T (normalProj T v)).mp horth (tangentProj T u) hmem

/-- Pythagorean norm identity $\|w\|^2 = \|\mathcal{P}_T w\|^2 + \|\mathcal{P}_N w\|^2$. -/
theorem norm_sq_eq_tangentProj_add_normalProj (T : Submodule ℝ (L2Domain Ω))
    [T.HasOrthogonalProjection] (w : L2Domain Ω) :
    ‖w‖ ^ 2 = ‖tangentProj T w‖ ^ 2 + ‖normalProj T w‖ ^ 2 := by
  have hdecomp : w = tangentProj T w + normalProj T w := (tangentProj_add_normalProj T w).symm
  have horth : ⟪tangentProj T w, normalProj T w⟫_ℝ = 0 := inner_tangentProj_normalProj T w w
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq_real, horth]
  ring

/-- Idempotence $\mathcal{P}_N(\mathcal{P}_N w) = \mathcal{P}_N w$ of the normal projection. -/
theorem normalProj_idem (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (w : L2Domain Ω) :
    normalProj T (normalProj T w) = normalProj T w := by
  have hmem : normalProj T w ∈ Tᗮ := Submodule.starProjection_apply_mem Tᗮ w
  exact Submodule.starProjection_eq_self_iff.mpr hmem

/-- Symmetry $\langle \mathcal{P}_N u, v \rangle = \langle u, \mathcal{P}_N v \rangle$
of the normal projection in $L^2(\Omega)$ (used in `\eqref{TTv}`). -/
theorem inner_normalProj_left_eq_right (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (u v : L2Domain Ω) :
    ⟪normalProj T u, v⟫_ℝ = ⟪u, normalProj T v⟫_ℝ :=
  Submodule.starProjection_isSymmetric (K := Tᗮ) u v

end Projections

/-! ### Projected PDE Dynamics and Normal-Component Error Bound -/

section ProjectedDynamics

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Tangential projection $\mathcal{P}_T(v_{\bm r}) Q_{\bm y}(v_{\bm r}, \dot{\bm y})$ forming
the right-hand side of the projected PDE (`\eqref{nonlinear_IBVP_proj}`). -/
noncomputable def projectedRhs (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (Q : L2Domain Ω) : L2Domain Ω :=
  tangentProj T Q

/-- Norm $\|\mathcal{P}_N(v_{\bm r}) Q_{\bm y}(v_{\bm r}, \dot{\bm y})\|_{L^2(\Omega)}$ of the
normal component of the PDE dynamics (`\eqref{normal_bound}`). -/
noncomputable def normalResidualNorm (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (Q : L2Domain Ω) : ℝ :=
  ‖normalProj T Q‖

/-- Differential error estimate for `\eqref{dyn_approx_error}` under `\eqref{normal_bound}`:
if the approximation error $r(t) = v(\cdot, t) - v_{\bm r}(\cdot, t)$ evolves with
$\dot{r}(t) = Q_{\bm y}(v) - \mathcal{P}_T Q_{\bm y}(v_{\bm r})$, $Q_{\bm y}$ satisfies the
one-sided Lipschitz bound
$\langle r(t), Q_{\bm y}(v) - Q_{\bm y}(v_{\bm r}) \rangle \le L \|r(t)\|^2$,
and the normal residual obeys $\|\mathcal{P}_N Q_{\bm y}(v_{\bm r})\| \le \varepsilon$, then
$$\frac{d}{dt}\|r(t)\|^2 = 2\langle r(t), Q_{\bm y}(v) - \mathcal{P}_T Q_{\bm y}(v_{\bm r})\rangle
\le (2L + 1)\|r(t)\|^2 + \varepsilon^2.$$ -/
theorem error_deriv_bound_of_normalBound (T : Submodule ℝ (L2Domain Ω))
    [T.HasOrthogonalProjection] {r : ℝ → L2Domain Ω} {Q_v Q_vr : L2Domain Ω} {t L ε : ℝ}
    (hr : HasDerivAt r (Q_v - tangentProj T Q_vr) t)
    (hLip : ⟪r t, Q_v - Q_vr⟫_ℝ ≤ L * ‖r t‖ ^ 2)
    (hNorm : ‖normalProj T Q_vr‖ ≤ ε) :
    HasDerivAt (fun s ↦ ‖r s‖ ^ 2) (2 * ⟪r t, Q_v - tangentProj T Q_vr⟫_ℝ) t ∧
      2 * ⟪r t, Q_v - tangentProj T Q_vr⟫_ℝ ≤ (2 * L + 1) * ‖r t‖ ^ 2 + ε ^ 2 := by
  refine ⟨hr.norm_sq, ?_⟩
  have hsplit : Q_v - tangentProj T Q_vr = (Q_v - Q_vr) + normalProj T Q_vr := by
    have hq : tangentProj T Q_vr = Q_vr - normalProj T Q_vr :=
      eq_sub_of_add_eq (tangentProj_add_normalProj T Q_vr)
    rw [hq, sub_sub_eq_add_sub, add_sub_right_comm]
  have hinner : ⟪r t, Q_v - tangentProj T Q_vr⟫_ℝ =
      ⟪r t, Q_v - Q_vr⟫_ℝ + ⟪r t, normalProj T Q_vr⟫_ℝ := by
    rw [hsplit, inner_add_right]
  have hcs : ⟪r t, normalProj T Q_vr⟫_ℝ ≤ ‖r t‖ * ‖normalProj T Q_vr‖ :=
    real_inner_le_norm (r t) (normalProj T Q_vr)
  have hamgm : 2 * (‖r t‖ * ‖normalProj T Q_vr‖) ≤ ‖r t‖ ^ 2 + ‖normalProj T Q_vr‖ ^ 2 := by
    nlinarith [sq_nonneg (‖r t‖ - ‖normalProj T Q_vr‖)]
  have hnorm_sq : ‖normalProj T Q_vr‖ ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  linarith

end ProjectedDynamics

/-! ### Convex TDVP Variational Principle -/

section TDVP

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- The convex TDVP cost functional (`\eqref{TDVP}`, `\eqref{TDVP_cost_fun}`)
$$C(\dot{\bm y}) = \left\| \mathcal{P}_N(v_{\bm r})\big[G_{\bm y}(v_{\bm r}) -
\dot{\bm y} \cdot \nabla_{\bm y} v_{\bm r}\big] \right\|_{L^2(\Omega)}^2,$$
parameterized by a linear advection operator `advOp : G →ₗ[ℝ] L2Domain Ω` on the Lie algebra
`G` of infinitesimal coordinate-flow generators. -/
noncomputable def tdvpCost (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (G_y : L2Domain Ω) (advOp : G →ₗ[ℝ] L2Domain Ω) (f : G) : ℝ :=
  ‖normalProj T (G_y - advOp f)‖ ^ 2

theorem tdvpCost_def (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (G_y : L2Domain Ω) (advOp : G →ₗ[ℝ] L2Domain Ω) (f : G) :
    tdvpCost T G_y advOp f = ‖normalProj T (G_y - advOp f)‖ ^ 2 :=
  rfl

/-- Exact quadratic expansion of `tdvpCost` along a perturbation $f + \varepsilon \eta$
(`\eqref{TDVP_cost_fun}`--`\eqref{TTv}`). -/
theorem tdvpCost_add_smul (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (G_y : L2Domain Ω) (advOp : G →ₗ[ℝ] L2Domain Ω) (f η : G) (ε : ℝ) :
    tdvpCost T G_y advOp (f + ε • η) =
      tdvpCost T G_y advOp f - 2 * ε * ⟪normalProj T (G_y - advOp f), advOp η⟫_ℝ +
        ε ^ 2 * ‖normalProj T (advOp η)‖ ^ 2 := by
  unfold tdvpCost
  have hlin : normalProj T (G_y - advOp (f + ε • η)) =
      normalProj T (G_y - advOp f) - ε • normalProj T (advOp η) := by
    rw [map_add, map_smul, sub_add_eq_sub_sub, map_sub, map_smul]
  rw [hlin, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs]
  have hsymm : ⟪normalProj T (G_y - advOp f), normalProj T (advOp η)⟫_ℝ =
      ⟪normalProj T (G_y - advOp f), advOp η⟫_ℝ := by
    rw [← inner_normalProj_left_eq_right, normalProj_idem]
  rw [hsymm, mul_pow, sq_abs]
  ring

/-- Convexity of the TDVP cost functional $C : \mathfrak{g} \to \mathbb{R}$ on all of
$\mathfrak{g}$ (`\eqref{TDVP}`, Proposition 2.1). -/
theorem convexOn_tdvpCost (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (G_y : L2Domain Ω) (advOp : G →ₗ[ℝ] L2Domain Ω) :
    ConvexOn ℝ Set.univ (tdvpCost T G_y advOp) := by
  refine ⟨convex_univ, fun f _ g _ a b ha hb hab ↦ ?_⟩
  unfold tdvpCost
  have hcomb : normalProj T (G_y - advOp (a • f + b • g)) =
      a • normalProj T (G_y - advOp f) + b • normalProj T (G_y - advOp g) := by
    have h1 : G_y - advOp (a • f + b • g) =
        a • (G_y - advOp f) + b • (G_y - advOp g) := by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab,
        one_smul]
    rw [h1, map_add, map_smul, map_smul]
  set u := normalProj T (G_y - advOp f)
  set v := normalProj T (G_y - advOp g)
  rw [hcomb, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  simp only [smul_eq_mul]
  have hdiff : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have hdiff_nonneg : 0 ≤ a * b * ‖u - v‖ ^ 2 := by positivity
  have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 -
      ((a * ‖u‖) ^ 2 + 2 * (a * (b * ⟪u, v⟫_ℝ)) + (b * ‖v‖) ^ 2) =
      a * b * ‖u - v‖ ^ 2 + (1 - (a + b)) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) := by
    rw [hdiff]
    ring
  rw [hab, sub_self, zero_mul, add_zero] at hid
  linarith

/-- First variation of the TDVP cost functional at $f$ along $\eta \in \mathfrak{g}$
(`\eqref{TTv}`):
$$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} C(f + \varepsilon \eta)
= -2 \left\langle \mathcal{P}_N(G_{\bm y} - \mathrm{advOp}(f)),\, \mathrm{advOp}(\eta)
\right\rangle_{L^2(\Omega)}.$$ -/
theorem hasDerivAt_tdvpCost (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (G_y : L2Domain Ω) (advOp : G →ₗ[ℝ] L2Domain Ω) (f η : G) :
    HasDerivAt (fun ε : ℝ ↦ tdvpCost T G_y advOp (f + ε • η))
      (-2 * ⟪normalProj T (G_y - advOp f), advOp η⟫_ℝ) 0 := by
  have hfun : (fun ε : ℝ ↦ tdvpCost T G_y advOp (f + ε • η)) =
      fun ε ↦ tdvpCost T G_y advOp f - 2 * ε * ⟪normalProj T (G_y - advOp f), advOp η⟫_ℝ +
        ε ^ 2 * ‖normalProj T (advOp η)‖ ^ 2 := by
    ext ε
    exact tdvpCost_add_smul T G_y advOp f η ε
  rw [hfun]
  have hid : HasDerivAt (fun ε : ℝ ↦ ε) 1 0 := hasDerivAt_id (0 : ℝ)
  have hd1 : HasDerivAt (fun _ : ℝ ↦ tdvpCost T G_y advOp f) 0 0 := hasDerivAt_const 0 _
  have hd2 : HasDerivAt (fun ε : ℝ ↦ 2 * ε * ⟪normalProj T (G_y - advOp f), advOp η⟫_ℝ)
      ((2 * ⟪normalProj T (G_y - advOp f), advOp η⟫_ℝ) * 1) 0 := by
    have hmul : (fun ε : ℝ ↦ 2 * ε * ⟪normalProj T (G_y - advOp f), advOp η⟫_ℝ) =
        fun ε : ℝ ↦ (2 * ⟪normalProj T (G_y - advOp f), advOp η⟫_ℝ) * ε := by
      ext ε
      ring
    rw [hmul]
    exact HasDerivAt.const_mul (2 * ⟪normalProj T (G_y - advOp f), advOp η⟫_ℝ) hid
  have hd3 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * ‖normalProj T (advOp η)‖ ^ 2)
      (‖normalProj T (advOp η)‖ ^ 2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1)) 0 := by
    have hmul : (fun ε : ℝ ↦ ε ^ 2 * ‖normalProj T (advOp η)‖ ^ 2) =
        fun ε : ℝ ↦ ‖normalProj T (advOp η)‖ ^ 2 * ε ^ 2 := by
      ext ε
      ring
    rw [hmul]
    exact HasDerivAt.const_mul (‖normalProj T (advOp η)‖ ^ 2) (HasDerivAt.pow hid 2)
  have hder : (0 : ℝ) - (2 * ⟪normalProj T (G_y - advOp f), advOp η⟫_ℝ) * 1 +
      ‖normalProj T (advOp η)‖ ^ 2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) =
      -2 * ⟪normalProj T (G_y - advOp f), advOp η⟫_ℝ := by
    norm_num
  rw [← hder]
  exact (hd1.sub hd2).add hd3

/-- Integral representation of the first variation (`\eqref{TTv}`) over $\Omega$ via
`MeasureTheory.L2.inner_def`. -/
theorem hasDerivAt_tdvpCost_integral (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (G_y : L2Domain Ω) (advOp : G →ₗ[ℝ] L2Domain Ω) (f η : G) :
    HasDerivAt (fun ε : ℝ ↦ tdvpCost T G_y advOp (f + ε • η))
      (2 * ∫ y, (normalProj T (G_y - advOp f) : EuclideanSpace ℝ (Fin d) → ℝ) y *
        (-(advOp η : EuclideanSpace ℝ (Fin d) → ℝ) y)
        ∂(MeasureTheory.volume.restrict Ω)) 0 := by
  convert hasDerivAt_tdvpCost T G_y advOp f η using 1
  rw [MeasureTheory.L2.inner_def]
  have hint : ∫ y, (normalProj T (G_y - advOp f) : EuclideanSpace ℝ (Fin d) → ℝ) y *
      (-(advOp η : EuclideanSpace ℝ (Fin d) → ℝ) y) ∂(MeasureTheory.volume.restrict Ω) =
      -∫ y, ⟪(normalProj T (G_y - advOp f) : EuclideanSpace ℝ (Fin d) → ℝ) y,
        (advOp η : EuclideanSpace ℝ (Fin d) → ℝ) y⟫_ℝ ∂(MeasureTheory.volume.restrict Ω) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hint]
  ring

/-- Global optimality characterization for the convex TDVP optimization problem (`\eqref{TDVP}`,
Proposition 2.1): $f \in \mathfrak{g}$ minimizes `tdvpCost` over $\mathfrak{g}$ if and only if
$\langle \mathcal{P}_N(G_{\bm y} - \mathrm{advOp}(f)),\, \mathrm{advOp}(\eta) \rangle = 0$
for all $\eta \in \mathfrak{g}$. -/
theorem isMinOn_tdvpCost_iff (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (G_y : L2Domain Ω) (advOp : G →ₗ[ℝ] L2Domain Ω) (f : G) :
    IsMinOn (tdvpCost T G_y advOp) Set.univ f ↔
      ∀ η : G, ⟪normalProj T (G_y - advOp f), advOp η⟫_ℝ = 0 := by
  constructor
  · intro hmin η
    set b := ⟪normalProj T (G_y - advOp f), advOp η⟫_ℝ
    set a := ‖normalProj T (advOp η)‖ ^ 2
    have ha : 0 ≤ a := sq_nonneg _
    have ha1 : 0 < a + 1 := by linarith
    have hquad : ∀ ε : ℝ, 0 ≤ ε * (a * ε - 2 * b) := by
      intro ε
      have hle : tdvpCost T G_y advOp f ≤ tdvpCost T G_y advOp (f + ε • η) :=
        hmin (Set.mem_univ (f + ε • η))
      rw [tdvpCost_add_smul] at hle
      dsimp only [a, b]
      linarith
    have hb_le : b ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hε_pos : 0 < b / (a + 1) := div_pos hpos ha1
      have h0 := hquad (b / (a + 1))
      have hneg : a * (b / (a + 1)) - 2 * b < 0 := by
        rw [← mul_div_assoc, sub_lt_zero, div_lt_iff₀ ha1]
        nlinarith
      have hprod_neg : (b / (a + 1)) * (a * (b / (a + 1)) - 2 * b) < 0 :=
        mul_neg_of_pos_of_neg hε_pos hneg
      linarith
    have hneg_b_le : -b ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hε_neg : -(-b / (a + 1)) < 0 := neg_lt_zero.mpr (div_pos hpos ha1)
      have h0 := hquad (-(-b / (a + 1)))
      have hpos_fac : 0 < a * (-(-b / (a + 1))) - 2 * b := by
        have hstep : 0 < (-b) * (a + 2) / (a + 1) :=
          div_pos (mul_pos hpos (by linarith)) ha1
        have heq_fac : a * (-(-b / (a + 1))) - 2 * b = (-b) * (a + 2) / (a + 1) := by
          field_simp [ha1.ne']
          ring
        linarith
      have hprod_neg : (-(-b / (a + 1))) * (a * (-(-b / (a + 1))) - 2 * b) < 0 :=
        mul_neg_of_neg_of_pos hε_neg hpos_fac
      linarith
    linarith
  · intro horth g _
    change tdvpCost T G_y advOp f ≤ tdvpCost T G_y advOp g
    have hg : g = f + (1 : ℝ) • (g - f) := by simp
    rw [hg, tdvpCost_add_smul, horth (g - f)]
    have hnonneg : 0 ≤ (1 : ℝ) ^ 2 * ‖normalProj T (advOp (g - f))‖ ^ 2 := by positivity
    linarith

end TDVP

/-! ### Proposition 2.1: Euler--Lagrange Equations for Optimal Coordinate-Flow Generators -/

section EulerLagrange

variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
variable (gradVr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (hgrad_meas : MeasureTheory.AEStronglyMeasurable gradVr (MeasureTheory.volume.restrict Ω))
variable {M : ℝ} (hgrad_bdd : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), ‖gradVr y‖ ≤ M)

include hgrad_meas hgrad_bdd in
/-- Pointwise multiplication by $\partial v_{\bm r} / \partial y_i$ preserves $L^2(\Omega)$ when
$\nabla_{\bm y} v_{\bm r}$ is measurable and essentially bounded on $\Omega$. -/
theorem memLp_grad_mul (i : Fin d) (u : L2Domain Ω) :
    MeasureTheory.MemLp (fun y ↦ gradVr y i * (u : EuclideanSpace ℝ (Fin d) → ℝ) y) 2
      (MeasureTheory.volume.restrict Ω) := by
  have hcomp_meas : MeasureTheory.AEStronglyMeasurable (fun y ↦ gradVr y i)
      (MeasureTheory.volume.restrict Ω) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable hgrad_meas
  have hprod_meas : MeasureTheory.AEStronglyMeasurable
      (fun y ↦ gradVr y i * (u : EuclideanSpace ℝ (Fin d) → ℝ) y)
      (MeasureTheory.volume.restrict Ω) :=
    hcomp_meas.mul (MeasureTheory.Lp.aestronglyMeasurable u)
  refine (MeasureTheory.Lp.memLp u).of_le_mul (c := |M|) hprod_meas ?_
  refine hgrad_bdd.mono fun y hy ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hi : |gradVr y i| ≤ M := (PiLp.norm_apply_le (gradVr y) i).trans hy
  have hi_abs : |gradVr y i| ≤ |M| := hi.trans (le_abs_self M)
  exact mul_le_mul_of_nonneg_right hi_abs (abs_nonneg _)

include hgrad_meas hgrad_bdd in
/-- Componentwise advection operator $\eta_i \mapsto \frac{\partial v_{\bm r}}{\partial y_i}\eta_i$
as an $\mathbb{R}$-linear endomorphism of $L^2(\Omega)$. -/
noncomputable def gradComponentAdvOp (i : Fin d) : L2Domain Ω →ₗ[ℝ] L2Domain Ω where
  toFun u := (memLp_grad_mul Ω gradVr hgrad_meas hgrad_bdd i u).toLp
    (fun y ↦ gradVr y i * (u : EuclideanSpace ℝ (Fin d) → ℝ) y)
  map_add' u v := by
    ext1
    refine (MeasureTheory.MemLp.coeFn_toLp _).trans ?_
    filter_upwards [MeasureTheory.Lp.coeFn_add u v,
      MeasureTheory.Lp.coeFn_add
        ((memLp_grad_mul Ω gradVr hgrad_meas hgrad_bdd i u).toLp _)
        ((memLp_grad_mul Ω gradVr hgrad_meas hgrad_bdd i v).toLp _),
      MeasureTheory.MemLp.coeFn_toLp (memLp_grad_mul Ω gradVr hgrad_meas hgrad_bdd i u),
      MeasureTheory.MemLp.coeFn_toLp (memLp_grad_mul Ω gradVr hgrad_meas hgrad_bdd i v)]
      with y huv hadd hu hv
    simp only [Pi.add_apply] at huv hadd ⊢
    rw [hadd, hu, hv, huv, mul_add]
  map_smul' c u := by
    ext1
    refine (MeasureTheory.MemLp.coeFn_toLp _).trans ?_
    filter_upwards [MeasureTheory.Lp.coeFn_smul c u,
      MeasureTheory.Lp.coeFn_smul c
        ((memLp_grad_mul Ω gradVr hgrad_meas hgrad_bdd i u).toLp _),
      MeasureTheory.MemLp.coeFn_toLp (memLp_grad_mul Ω gradVr hgrad_meas hgrad_bdd i u)]
      with y hcu hsmul hu
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hcu hsmul ⊢
    rw [hsmul, hu, hcu]
    ring

include hgrad_meas hgrad_bdd in
theorem gradComponentAdvOp_ae (i : Fin d) (u : L2Domain Ω) :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω),
      (gradComponentAdvOp Ω gradVr hgrad_meas hgrad_bdd i u :
        EuclideanSpace ℝ (Fin d) → ℝ) y =
        gradVr y i * (u : EuclideanSpace ℝ (Fin d) → ℝ) y :=
  MeasureTheory.MemLp.coeFn_toLp (memLp_grad_mul Ω gradVr hgrad_meas hgrad_bdd i u)

include hgrad_meas hgrad_bdd in
/-- Full directional derivative operator
$\bm{\eta} \mapsto \bm{\eta} \cdot \nabla_{\bm y} v_{\bm r}
= \sum_{i=1}^d \frac{\partial v_{\bm r}}{\partial y_i} \eta_i$ on $(L^2(\Omega))^d$. -/
noncomputable def gradAdvOp : (Fin d → L2Domain Ω) →ₗ[ℝ] L2Domain Ω :=
  ∑ i : Fin d, (gradComponentAdvOp Ω gradVr hgrad_meas hgrad_bdd i).comp (LinearMap.proj i)

include hgrad_meas hgrad_bdd in
theorem gradAdvOp_single (i : Fin d) (w : L2Domain Ω) :
    gradAdvOp Ω gradVr hgrad_meas hgrad_bdd (Pi.single i w) =
      gradComponentAdvOp Ω gradVr hgrad_meas hgrad_bdd i w := by
  classical
  simp only [gradAdvOp, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

include hgrad_meas hgrad_bdd in
/-- **Proposition 2.1 (Scalar Euler--Lagrange equations, `\eqref{E-L-scalar}`)**:
if $\bm f = (f_1, \dots, f_d) \in (L^2(\Omega))^d$ minimizes the TDVP cost functional
`\eqref{TDVP}`, then for each coordinate $i \in \{1, \dots, d\}$,
$$\mathcal{P}_N(v_{\bm r})\big[\bm f \cdot \nabla_{\bm y} v_{\bm r}\big]
\frac{\partial v_{\bm r}}{\partial y_i}
= \mathcal{P}_N(v_{\bm r})\big[G_{\bm y}(v_{\bm r})\big]
\frac{\partial v_{\bm r}}{\partial y_i}$$
almost everywhere on $\Omega$. -/
theorem tdvp_eulerLagrange_scalar (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (G_y : L2Domain Ω) (f : Fin d → L2Domain Ω)
    (hf : IsMinOn (tdvpCost T G_y (gradAdvOp Ω gradVr hgrad_meas hgrad_bdd)) Set.univ f)
    (i : Fin d) :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω),
      (normalProj T (gradAdvOp Ω gradVr hgrad_meas hgrad_bdd f) :
        EuclideanSpace ℝ (Fin d) → ℝ) y * gradVr y i =
        (normalProj T G_y : EuclideanSpace ℝ (Fin d) → ℝ) y * gradVr y i := by
  classical
  set μ := MeasureTheory.volume.restrict Ω
  set adv := gradAdvOp Ω gradVr hgrad_meas hgrad_bdd
  set u := normalProj T (G_y - adv f)
  set w := gradComponentAdvOp Ω gradVr hgrad_meas hgrad_bdd i u
  have horth : ⟪u, adv (Pi.single i w)⟫_ℝ = 0 :=
    (isMinOn_tdvpCost_iff T G_y adv f).mp hf (Pi.single i w)
  have hsingle : adv (Pi.single i w) =
      gradComponentAdvOp Ω gradVr hgrad_meas hgrad_bdd i w :=
    gradAdvOp_single Ω gradVr hgrad_meas hgrad_bdd i w
  rw [hsingle, MeasureTheory.L2.inner_def] at horth
  have hae_integrand :
      (fun y ↦ ⟪(u : EuclideanSpace ℝ (Fin d) → ℝ) y,
        (gradComponentAdvOp Ω gradVr hgrad_meas hgrad_bdd i w :
          EuclideanSpace ℝ (Fin d) → ℝ) y⟫_ℝ) =ᵐ[μ]
        fun y ↦ ((u : EuclideanSpace ℝ (Fin d) → ℝ) y * gradVr y i) ^ 2 := by
    filter_upwards [gradComponentAdvOp_ae Ω gradVr hgrad_meas hgrad_bdd i w,
      gradComponentAdvOp_ae Ω gradVr hgrad_meas hgrad_bdd i u] with y h1 h2
    simp only [RCLike.inner_apply, conj_trivial]
    rw [h1, h2]
    ring
  have hint_sq : ∫ y, ((u : EuclideanSpace ℝ (Fin d) → ℝ) y * gradVr y i) ^ 2 ∂μ = 0 := by
    rw [← MeasureTheory.integral_congr_ae hae_integrand]
    exact horth
  have hmem_prod : MeasureTheory.MemLp
      (fun y ↦ (u : EuclideanSpace ℝ (Fin d) → ℝ) y * gradVr y i) 2 μ := by
    simpa only [mul_comm] using memLp_grad_mul Ω gradVr hgrad_meas hgrad_bdd i u
  have hsq_zero : (fun y ↦ ((u : EuclideanSpace ℝ (Fin d) → ℝ) y * gradVr y i) ^ 2) =ᵐ[μ] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun y ↦ sq_nonneg _) hmem_prod.integrable_sq).mp hint_sq
  have hprod_zero : ∀ᵐ y ∂μ, (u : EuclideanSpace ℝ (Fin d) → ℝ) y * gradVr y i = 0 := by
    filter_upwards [hsq_zero] with y hy
    exact sq_eq_zero_iff.mp hy
  have hu_sub : u = normalProj T G_y - normalProj T (adv f) := map_sub (normalProj T) G_y (adv f)
  filter_upwards [hprod_zero,
    MeasureTheory.Lp.coeFn_sub (normalProj T G_y) (normalProj T (adv f))] with y hy hsub
  rw [hu_sub] at hy
  rw [hsub, Pi.sub_apply] at hy
  linarith

include hgrad_meas hgrad_bdd in
/-- **Proposition 2.1 (Vector Euler--Lagrange system, `\eqref{linear_system_for_f}`)**:
writing `\eqref{E-L-scalar}` in vector notation gives
$$\mathcal{P}_N(v_{\bm r})\big[\bm f \cdot \nabla_{\bm y} v_{\bm r}\big]\,\nabla_{\bm y} v_{\bm r}
= \mathcal{P}_N(v_{\bm r})\big[G_{\bm y}(v_{\bm r})\big]\,\nabla_{\bm y} v_{\bm r}$$
almost everywhere on $\Omega$. -/
theorem tdvp_eulerLagrange_vec (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (G_y : L2Domain Ω) (f : Fin d → L2Domain Ω)
    (hf : IsMinOn (tdvpCost T G_y (gradAdvOp Ω gradVr hgrad_meas hgrad_bdd)) Set.univ f) :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω),
      (normalProj T (gradAdvOp Ω gradVr hgrad_meas hgrad_bdd f) :
        EuclideanSpace ℝ (Fin d) → ℝ) y • gradVr y =
        (normalProj T G_y : EuclideanSpace ℝ (Fin d) → ℝ) y • gradVr y := by
  have hall : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), ∀ i : Fin d,
      (normalProj T (gradAdvOp Ω gradVr hgrad_meas hgrad_bdd f) :
        EuclideanSpace ℝ (Fin d) → ℝ) y * gradVr y i =
        (normalProj T G_y : EuclideanSpace ℝ (Fin d) → ℝ) y * gradVr y i :=
    MeasureTheory.ae_all_iff.mpr fun i ↦
      tdvp_eulerLagrange_scalar Ω gradVr hgrad_meas hgrad_bdd T G_y f hf i
  filter_upwards [hall] with y hy
  ext i
  exact hy i

include hgrad_meas hgrad_bdd in
/-- **Corollary (Section 2.2, lines 548--555)**: if $\nabla_{\bm y} v_{\bm r} \neq 0$ almost
everywhere on $\Omega$, then any TDVP minimizer $\bm f$ satisfies
$\mathcal{P}_N(v_{\bm r})[\bm f \cdot \nabla_{\bm y} v_{\bm r}] =
\mathcal{P}_N(v_{\bm r}) G_{\bm y}(v_{\bm r})$ and attains zero normal residual cost
$C(\bm f) = 0$. -/
theorem tdvp_normal_eq_zero_of_grad_ne_zero (T : Submodule ℝ (L2Domain Ω))
    [T.HasOrthogonalProjection] (G_y : L2Domain Ω) (f : Fin d → L2Domain Ω)
    (hf : IsMinOn (tdvpCost T G_y (gradAdvOp Ω gradVr hgrad_meas hgrad_bdd)) Set.univ f)
    (hgrad_ne : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), gradVr y ≠ 0) :
    normalProj T (gradAdvOp Ω gradVr hgrad_meas hgrad_bdd f) = normalProj T G_y ∧
      tdvpCost T G_y (gradAdvOp Ω gradVr hgrad_meas hgrad_bdd) f = 0 := by
  have hvec := tdvp_eulerLagrange_vec Ω gradVr hgrad_meas hgrad_bdd T G_y f hf
  have heq : normalProj T (gradAdvOp Ω gradVr hgrad_meas hgrad_bdd f) = normalProj T G_y := by
    ext1
    filter_upwards [hvec, hgrad_ne] with y hy hne
    exact smul_left_injective ℝ hne hy
  refine ⟨heq, ?_⟩
  unfold tdvpCost
  rw [map_sub, heq, sub_self, norm_zero, sq, mul_zero]

end EulerLagrange

/-! ### Concrete Non-Vacuity Instantiation on the Two-Dimensional Unit Cube -/

section NonVacuity

/-- The two-dimensional unit cube $\Omega = [0, 1]^2 \subset \mathbb{R}^2$. -/
def unitCube2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∀ i : Fin 2, y i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube2_measurableSet : MeasurableSet unitCube2 := by
  have heq : unitCube2 =
      ⋂ i : Fin 2, (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext y
    simp [unitCube2]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable measurableSet_Icc

theorem unitCube2_subset_closedBall :
    unitCube2 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖y‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
    have h0 : (y 0) ^ 2 ≤ 1 := by nlinarith [(hy 0).1, (hy 0).2]
    have h1 : (y 1) ^ 2 ≤ 1 := by nlinarith [(hy 1).1, (hy 1).2]
    linarith
  nlinarith [norm_nonneg y]

theorem unitCube2_measure_lt_top : MeasureTheory.volume unitCube2 < ⊤ :=
  lt_of_le_of_lt (MeasureTheory.measure_mono unitCube2_subset_closedBall)
    (ProperSpace.isCompact_closedBall _ _).measure_lt_top

/-- Constant function $1$ embedded in $L^2([0, 1]^2)$. -/
noncomputable def unitCube2_constOne : L2Domain unitCube2 :=
  have : Fact (MeasureTheory.volume unitCube2 < ⊤) := ⟨unitCube2_measure_lt_top⟩
  (MeasureTheory.memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)

/-- First coordinate function $(y_0, y_1) \mapsto y_0$ embedded in $L^2([0, 1]^2)$. -/
noncomputable def unitCube2_coordZero : L2Domain unitCube2 :=
  have : Fact (MeasureTheory.volume unitCube2 < ⊤) := ⟨unitCube2_measure_lt_top⟩
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (MeasureTheory.volume.restrict unitCube2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).aestronglyMeasurable
  have hmem : MeasureTheory.MemLp (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) 2
      (MeasureTheory.volume.restrict unitCube2) := by
    refine (MeasureTheory.memLp_const (1 : ℝ)).of_le_mul (c := 1) hmeas ?_
    rw [MeasureTheory.ae_restrict_iff' unitCube2_measurableSet]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_le]
    exact ⟨by linarith [(hy 0).1], (hy 0).2⟩
  hmem.toLp (fun y ↦ y 0)

/-- A concrete two-dimensional tangent subspace $T = \mathrm{span}\{1, y_0\} \subset L^2([0, 1]^2)$,
which is finite-dimensional and hence admits an orthogonal projection. -/
noncomputable def unitCube2_tangentSubspace : Submodule ℝ (L2Domain unitCube2) :=
  Submodule.span ℝ ({unitCube2_constOne, unitCube2_coordZero} : Set (L2Domain unitCube2))

noncomputable instance instUnitCube2TangentHasOrthogonalProjection :
    unitCube2_tangentSubspace.HasOrthogonalProjection := by
  have hfin : FiniteDimensional ℝ unitCube2_tangentSubspace :=
    FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  have : CompleteSpace unitCube2_tangentSubspace := FiniteDimensional.completeSpace ℝ _
  infer_instance

/-- Constant non-zero gradient field $\nabla_{\bm y} v_{\bm r} \equiv (1, 1)$ on $[0, 1]^2$. -/
noncomputable def unitCube2_constGrad :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)

theorem unitCube2_constGrad_aestronglyMeasurable :
    MeasureTheory.AEStronglyMeasurable unitCube2_constGrad
      (MeasureTheory.volume.restrict unitCube2) :=
  MeasureTheory.aestronglyMeasurable_const

theorem unitCube2_constGrad_bound :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict unitCube2), ‖unitCube2_constGrad y‖ ≤ 2 := by
  refine Filter.Eventually.of_forall fun y ↦ ?_
  have hsq : ‖unitCube2_constGrad y‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [unitCube2_constGrad]
    norm_num
  nlinarith [norm_nonneg (unitCube2_constGrad y)]

/-- Non-vacuity witness: on $\Omega = [0, 1]^2$ with the two-dimensional tangent space
$T = \mathrm{span}\{1, y_0\}$, $G_{\bm y} = 1 \in T$, $\nabla_{\bm y} v_{\bm r} \equiv (1, 1)$,
and $\bm f = (0, 0)$, the TDVP cost vanishes, $\bm f$ is a global minimizer, and both the scalar
and vector Euler--Lagrange equations hold with zero normal residual. -/
theorem unitCube2_tdvp_nonvacuity :
    let adv := gradAdvOp unitCube2 unitCube2_constGrad
      unitCube2_constGrad_aestronglyMeasurable unitCube2_constGrad_bound
    let f₀ : Fin 2 → L2Domain unitCube2 := fun _ ↦ 0
    tdvpCost unitCube2_tangentSubspace unitCube2_constOne adv f₀ = 0 ∧
      IsMinOn (tdvpCost unitCube2_tangentSubspace unitCube2_constOne adv) Set.univ f₀ ∧
      ∀ i : Fin 2, ∀ᵐ y ∂(MeasureTheory.volume.restrict unitCube2),
        (normalProj unitCube2_tangentSubspace (adv f₀) :
          EuclideanSpace ℝ (Fin 2) → ℝ) y * unitCube2_constGrad y i =
          (normalProj unitCube2_tangentSubspace unitCube2_constOne :
            EuclideanSpace ℝ (Fin 2) → ℝ) y * unitCube2_constGrad y i := by
  intro adv f₀
  have hmem : unitCube2_constOne ∈ unitCube2_tangentSubspace :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hnorm_zero : normalProj unitCube2_tangentSubspace unitCube2_constOne = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero hmem
  have hadv_zero : adv f₀ = 0 := by
    have hf₀ : f₀ = 0 := rfl
    rw [hf₀, map_zero]
  have hcost : tdvpCost unitCube2_tangentSubspace unitCube2_constOne adv f₀ = 0 := by
    unfold tdvpCost
    rw [hadv_zero, sub_zero, hnorm_zero, norm_zero, sq, mul_zero]
  have hmin : IsMinOn (tdvpCost unitCube2_tangentSubspace unitCube2_constOne adv) Set.univ f₀ := by
    rw [isMinOn_tdvpCost_iff]
    intro η
    rw [hadv_zero, sub_zero, hnorm_zero, inner_zero_left]
  exact ⟨hcost, hmin, fun i ↦
    tdvp_eulerLagrange_scalar unitCube2 unitCube2_constGrad
      unitCube2_constGrad_aestronglyMeasurable unitCube2_constGrad_bound
      unitCube2_tangentSubspace unitCube2_constOne f₀ hmin i⟩

end NonVacuity

end Papers.arxiv_2308_02659
