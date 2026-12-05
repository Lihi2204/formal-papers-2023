module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen and Sina Ober-Blöbaum, "Learning discrete Lagrangians for variational PDEs from
data and detection of travelling waves", arXiv:2302.08232 (arXiv:2302.08232),
https://arxiv.org/abs/2302.08232, DOI: 10.1007/978-3-031-38271-0_57. Original paper copyright
(c) 2023 Christian Offen and Sina Ober-Blöbaum, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.SecondOrder.NewtonKantorovich
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2302_08232.DiscreteVariational
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Newton Iteration Convergence for Discrete Euler–Lagrange Equations

This module formalizes Proposition 1 (`prop:SolveDELNewton`, `eq:rho`,
`eq:NewtonQuadraticConvergence`), its complete Appendix A proof (`proof_Proposition.tex`), and the
corresponding counterexample showing the necessity of closed-ball containment
$\overline{B}(u^\ast, \|u^{(0)} - u^\ast\|) \subseteq O$ of Christian Offen and Sina Ober-Blöbaum,
*Learning discrete Lagrangians for variational PDEs from data and detection of travelling waves*
(`arXiv:2302.08232`).

## Main declarations

- **Banach-space Newton quadratic convergence (`prop:SolveDELNewton`, `proof_Proposition.tex`)**:
  - `Papers.arxiv_2302_08232.NewtonQuadraticConclusion`,
    `Papers.arxiv_2302_08232.newton_quadratic_convergence_of_lipschitz_deriv_and_inv`,
    `Papers.arxiv_2302_08232.newton_quadratic_convergence_min_bound`: real Banach-space Newton
    quadratic convergence theorem, proving closed-ball invariance, the exact Newton recurrence,
    quadratic error bound $\|u^{(n+1)} - u^\ast\| \le \rho^\ast \theta \|u^{(n)} - u^\ast\|^2$,
    $1/2$ contraction, geometric decay $2^{-n}\|u^{(0)} - u^\ast\|$, and convergence
    $u^{(n)} \to u^\ast$.
- **Arbitrary-norm coordinate and matrix DEL Newton convergence (`prop:SolveDELNewton`)**:
  - `Papers.arxiv_2302_08232.delPointCoord`,
    `Papers.arxiv_2302_08232.delPointCoord_eq_zero_iff_discreteELStencil`,
    `Papers.arxiv_2302_08232.delNextSliceCoord`, `Papers.arxiv_2302_08232.coordMatrixCLM`,
    `Papers.arxiv_2302_08232.coordMatrixCLE`,
    `Papers.arxiv_2302_08232.hasFDerivAt_delNextSliceCoord`,
    `Papers.arxiv_2302_08232.del_newton_quadratic_convergence_normed`,
    `Papers.arxiv_2302_08232.del_newton_quadratic_convergence_normed_matrix`: full-generality DEL
    Newton convergence over any normed model `V` of $\mathbb{R}^d$ (`e : V ≃L[ℝ] (Fin d → ℝ)`)
    with its induced operator norm on $\mathbb{R}^{d \times d}$ and `min`-bound hypothesis.
- **Hilbert-space and Euclidean spectral-norm specializations**:
  - `Papers.arxiv_2302_08232.delPointGrad`,
    `Papers.arxiv_2302_08232.toDual_delPointGrad_eq_discreteELStencil`,
    `Papers.arxiv_2302_08232.delPointGrad_eq_zero_iff_discreteELStencil`,
    `Papers.arxiv_2302_08232.delNextSliceMap`, `Papers.arxiv_2302_08232.delMixedSecondDeriv`,
    `Papers.arxiv_2302_08232.hasFDerivAt_delNextSliceMap`,
    `Papers.arxiv_2302_08232.del_newton_quadratic_convergence`,
    `Papers.arxiv_2302_08232.del_newton_quadratic_convergence_min_bound`,
    `Papers.arxiv_2302_08232.del_newton_quadratic_convergence_matrix`,
    `Papers.arxiv_2302_08232.del_newton_quadratic_convergence_matrix_min_bound`.
- **Erratum counterexample without closed-ball containment**:
  - `Papers.arxiv_2302_08232.exists_counterexample_prop_solveDELNewton_without_closedBall`:
    explicit $C^\infty$ discrete Lagrangian $L_d : \mathbb{R}^3 \to \mathbb{R}$ and convex open
    neighborhood $O = (-1/100, 1/2)$ of $u^\ast = 0$ with $u^{(0)} = 1/4 \in O$ satisfying
    $|u^{(0)} - u^\ast| = \min(\rho^\ast / \overline{\theta}, 1/(2\theta\rho^\ast))$ whose first
    Newton iterate exits $O$ with invertible Jacobian $p(u^{(1)}) = 1/100 \neq 0$ and violates
    $|u^{(2)} - u^\ast| \le \rho^\ast \theta |u^{(1)} - u^\ast|^2$.
- **Intended-domain non-vacuity witnesses**:
  - `Papers.arxiv_2302_08232.exists_del_newton_witness_linf_fin2`: non-Euclidean $\ell^\infty$
    witness on `Fin 2 → ℝ` jointly satisfying all hypotheses of
    `del_newton_quadratic_convergence_normed_matrix`.
  - `Papers.arxiv_2302_08232.exists_del_newton_witness_fin2`: Euclidean $\ell^2$ witness on
    `EuclideanSpace ℝ (Fin 2)` jointly satisfying all hypotheses of
    `del_newton_quadratic_convergence_matrix_min_bound`.

## Source correspondence

Read against `LDensityLearning.tex` (lines 218–247) and
`proof_Proposition.tex` (lines 1–34):
`\label{prop:SolveDELNewton}`, and `\label{eq:NewtonQuadraticConvergence}`.

## Formalization Notes

In Proposition 1 (`prop:SolveDELNewton`, `LDensityLearning.tex` lines 220–237), requiring only that
$O \subset \mathbb{R}^d$ is a convex neighborhood of $u^\ast$ and $u^{(0)} \in O$ with
$\|u^{(0)} - u^\ast\| \le \min(\rho^\ast / \overline{\theta}, 1 / (2 \theta \rho^\ast))$ does not
ensure that the Newton iterate $u^{(1)}$ remains inside $O$, since $u^{(1)} - u^\ast$ may point in
a direction where $O$ extends strictly less than $\|u^{(0)} - u^\ast\|$ from $u^\ast$. Adding the
closed-ball inclusion $\overline{B}(u^\ast, \|u^{(0)} - u^\ast\|) \subseteq O$ repairs the
induction; `exists_counterexample_prop_solveDELNewton_without_closedBall` constructs a $C^\infty$
counterexample showing that the unguarded statement fails at $n = 1$.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2302_08232

/-! ### Part 1: Banach-Space Newton Quadratic Convergence -/

section BanachNewton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integral-free Banach-space Taylor remainder estimate along a segment in a convex domain `O`:
if `f` has Fréchet derivative `p u` on `O` and `p` is `θ`-Lipschitz on `O`, then
`‖f y - f x - p x (y - x)‖ ≤ (θ / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ O`. -/
private lemma norm_sub_deriv_le_half_mul_sq {f : E → E} {p : E → (E →L[ℝ] E)} {O : Set E}
    (hO : Convex ℝ O) (hderiv : ∀ u ∈ O, HasFDerivAt f (p u) u) {θ : ℝ}
    (hp_lip : ∀ x ∈ O, ∀ y ∈ O, ‖p x - p y‖ ≤ θ * ‖x - y‖)
    {x y : E} (hx : x ∈ O) (hy : y ∈ O) :
    ‖f y - f x - p x (y - x)‖ ≤ (θ / 2) * ‖y - x‖ ^ 2 := by
  let v : E := y - x
  let γ : ℝ → E := fun t ↦ x + t • v
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ O := fun t ht ↦ by
    rw [show γ t = (1 - t) • x + t • y by simp only [γ, v, smul_sub, sub_smul, one_smul]; abel]
    exact hO hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
  let φ : ℝ → E := fun t ↦ f (γ t) - f x - t • p x v
  let φ' : ℝ → E := fun t ↦ (p (γ t) - p x) v
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦
    (((hderiv (γ t) (hγ_mem t ht)).comp_hasDerivAt t (hγ_deriv t)).sub_const (f x)).sub
      (by simpa using (hasDerivAt_id t).smul_const (p x v))
  have hBnd : ∀ t : ℝ, HasDerivAt (fun s ↦ (θ / 2) * ‖v‖ ^ 2 * s ^ 2) (θ * ‖v‖ ^ 2 * t) t :=
    fun t ↦ by
      convert (hasDerivAt_pow 2 t).const_mul ((θ / 2) * ‖v‖ ^ 2) using 1
      simp; ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ θ * ‖v‖ ^ 2 * t := fun t ht ↦ by
    have hop := hp_lip (γ t) (hγ_mem t (Ico_subset_Icc_self ht)) x hx
    have hval := ((p (γ t) - p x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg v))
    rw [show ‖γ t - x‖ = t * ‖v‖ by simp [γ, norm_smul, abs_of_nonneg ht.1]] at hval
    exact hval.trans_eq (by ring)
  simpa [φ, γ, v] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [φ, γ]) hBnd hbound (right_mem_Icc.mpr zero_le_one)

/-- Single-step quadratic estimate: if `u ∈ O` satisfies `θBar * ‖u - uStar‖ ≤ ρStar`, then the
Newton step satisfies
`‖PaperLib.Optimization.newtonStep f u - uStar‖ ≤ ρStar * θ * ‖u - uStar‖ ^ 2`. -/
private lemma newtonStep_quadratic_bound {f : E → E} {p : E → (E ≃L[ℝ] E)} {O : Set E}
    {uStar u : E} {θ θBar : ℝ}
    (hO : Convex ℝ O) (huStar : uStar ∈ O) (hu : u ∈ O) (hf_root : f uStar = 0)
    (hderiv : ∀ z ∈ O, HasFDerivAt f (p z : E →L[ℝ] E) z)
    (hp_lip : ∀ x ∈ O, ∀ y ∈ O, ‖(p x : E →L[ℝ] E) - (p y : E →L[ℝ] E)‖ ≤ θ * ‖x - y‖)
    (hpInv_lip : ∀ x ∈ O, ∀ y ∈ O,
      ‖((p x).symm : E →L[ℝ] E) - ((p y).symm : E →L[ℝ] E)‖ ≤ θBar * ‖x - y‖)
    (hθBar : θBar * ‖u - uStar‖ ≤ ‖((p uStar).symm : E →L[ℝ] E)‖) :
    PaperLib.Optimization.newtonStep f u = u - (p u).symm (f u) ∧
      ‖PaperLib.Optimization.newtonStep f u - uStar‖ ≤
        ‖((p uStar).symm : E →L[ℝ] E)‖ * θ * ‖u - uStar‖ ^ 2 := by
  set ρStar := ‖((p uStar).symm : E →L[ℝ] E)‖
  have hstep : PaperLib.Optimization.newtonStep f u = u - (p u).symm (f u) :=
    PaperLib.Optimization.HasFDerivAt.newtonStep_eq (hderiv u hu)
  have hinv_le : ‖((p u).symm : E →L[ℝ] E)‖ ≤ 2 * ρStar := by
    have htri : ‖((p u).symm : E →L[ℝ] E)‖ ≤
        ‖((p u).symm : E →L[ℝ] E) - ((p uStar).symm : E →L[ℝ] E)‖ + ρStar := by
      simpa only [sub_add_cancel] using
        norm_add_le (((p u).symm : E →L[ℝ] E) - ((p uStar).symm : E →L[ℝ] E))
          ((p uStar).symm : E →L[ℝ] E)
    have hlip := hpInv_lip u hu uStar huStar
    linarith
  have hrew : PaperLib.Optimization.newtonStep f u - uStar =
      ((p u).symm : E →L[ℝ] E) (f uStar - f u - (p u : E →L[ℝ] E) (uStar - u)) := by
    rw [hstep, hf_root, zero_sub, map_sub, map_neg, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    abel
  have hrem := norm_sub_deriv_le_half_mul_sq hO hderiv hp_lip hu huStar
  rw [norm_sub_rev uStar u] at hrem
  have hbound : ‖PaperLib.Optimization.newtonStep f u - uStar‖ ≤ ρStar * θ * ‖u - uStar‖ ^ 2 := by
    rw [hrew]
    calc ‖((p u).symm : E →L[ℝ] E) (f uStar - f u - (p u : E →L[ℝ] E) (uStar - u))‖
        ≤ ‖((p u).symm : E →L[ℝ] E)‖ * ‖f uStar - f u - (p u : E →L[ℝ] E) (uStar - u)‖ :=
          ((p u).symm : E →L[ℝ] E).le_opNorm _
      _ ≤ (2 * ρStar) * ((θ / 2) * ‖u - uStar‖ ^ 2) :=
          mul_le_mul hinv_le hrem (norm_nonneg _) (by positivity)
      _ = ρStar * θ * ‖u - uStar‖ ^ 2 := by ring
  exact ⟨hstep, hbound⟩

/-- Bundled convergence conclusion for a Newton sequence `u` around a root `uStar` with
derivative family `p : E → (E ≃L[ℝ] E)` and Lipschitz constant `θ`: closed-ball invariance,
exact Newton recurrence, quadratic error bound `‖u (n + 1) - uStar‖ ≤ ρStar * θ *
‖u n - uStar‖ ^ 2`, `1 / 2`-contraction, geometric decay `2⁻ⁿ ‖u₀ - uStar‖`, and convergence to
`uStar`. -/
def NewtonQuadraticConclusion (f : E → E) (p : E → (E ≃L[ℝ] E)) (uStar u₀ : E) (θ : ℝ) : Prop :=
  let u := PaperLib.Optimization.newtonIter f u₀
  let ρStar := ‖((p uStar).symm : E →L[ℝ] E)‖
  (∀ n, u n ∈ Metric.closedBall uStar ‖u₀ - uStar‖) ∧
    (∀ n, u (n + 1) = u n - (p (u n)).symm (f (u n))) ∧
    (∀ n, ‖u (n + 1) - uStar‖ ≤ ρStar * θ * ‖u n - uStar‖ ^ 2) ∧
    (∀ n, ‖u (n + 1) - uStar‖ ≤ (1 / 2) * ‖u n - uStar‖) ∧
    (∀ n, ‖u n - uStar‖ ≤ (1 / 2) ^ n * ‖u₀ - uStar‖) ∧
    Tendsto u atTop (𝓝 uStar)

/-- Definitional expansion of `NewtonQuadraticConclusion`. -/
theorem newtonQuadraticConclusion_def (f : E → E) (p : E → (E ≃L[ℝ] E))
    (uStar u₀ : E) (θ : ℝ) :
    NewtonQuadraticConclusion f p uStar u₀ θ =
      (let u := PaperLib.Optimization.newtonIter f u₀
       let ρStar := ‖((p uStar).symm : E →L[ℝ] E)‖
       (∀ n, u n ∈ Metric.closedBall uStar ‖u₀ - uStar‖) ∧
         (∀ n, u (n + 1) = u n - (p (u n)).symm (f (u n))) ∧
         (∀ n, ‖u (n + 1) - uStar‖ ≤ ρStar * θ * ‖u n - uStar‖ ^ 2) ∧
         (∀ n, ‖u (n + 1) - uStar‖ ≤ (1 / 2) * ‖u n - uStar‖) ∧
         (∀ n, ‖u n - uStar‖ ≤ (1 / 2) ^ n * ‖u₀ - uStar‖) ∧
         Tendsto u atTop (𝓝 uStar)) := rfl

/-- **Division-free Banach-space Newton quadratic convergence theorem**: let `O ⊆ E` be a convex
set containing the closed ball $\overline{B}(u^\ast, \|u_0 - u^\ast\|)$, let `f : E → E` vanish at
`uStar` with Fréchet derivative `p u : E ≃L[ℝ] E` on `O`, and let `θ` and `θBar` be Lipschitz
constants on `O` for `p` and `u ↦ (p u).symm`. If `θBar * ‖u₀ - uStar‖ ≤ ρStar` and
`2 * θ * ρStar * ‖u₀ - uStar‖ ≤ 1` where `ρStar = ‖((p uStar).symm : E →L[ℝ] E)‖`, then the Newton
iterates `u := PaperLib.Optimization.newtonIter f u₀` remain in
$\overline{B}(u^\ast, \|u_0 - u^\ast\|)
\subseteq O$, obey the exact Newton recurrence `u (n + 1) = u n - (p (u n)).symm (f (u n))`,
satisfy the quadratic estimate `‖u (n + 1) - uStar‖ ≤ ρStar * θ * ‖u n - uStar‖ ^ 2`, contract by
`1 / 2` at every step, decay as `‖u n - uStar‖ ≤ (1 / 2) ^ n * ‖u₀ - uStar‖`, and converge to
`uStar`. -/
theorem newton_quadratic_convergence_of_lipschitz_deriv_and_inv
    {f : E → E} {p : E → (E ≃L[ℝ] E)} {O : Set E} {uStar u₀ : E} {θ θBar : ℝ}
    (hO_conv : Convex ℝ O)
    (hball : Metric.closedBall uStar ‖u₀ - uStar‖ ⊆ O)
    (hf_root : f uStar = 0)
    (hderiv : ∀ u ∈ O, HasFDerivAt f (p u : E →L[ℝ] E) u)
    (hp_lip : ∀ x ∈ O, ∀ y ∈ O, ‖(p x : E →L[ℝ] E) - (p y : E →L[ℝ] E)‖ ≤ θ * ‖x - y‖)
    (hpInv_lip : ∀ x ∈ O, ∀ y ∈ O,
      ‖((p x).symm : E →L[ℝ] E) - ((p y).symm : E →L[ℝ] E)‖ ≤ θBar * ‖x - y‖)
    (hθ_nonneg : 0 ≤ θ) (hθBar_nonneg : 0 ≤ θBar)
    (hinit₁ : θBar * ‖u₀ - uStar‖ ≤ ‖((p uStar).symm : E →L[ℝ] E)‖)
    (hinit₂ : 2 * θ * ‖((p uStar).symm : E →L[ℝ] E)‖ * ‖u₀ - uStar‖ ≤ 1) :
    NewtonQuadraticConclusion f p uStar u₀ θ := by
  rw [newtonQuadraticConclusion_def]
  intro u ρStar
  have huStar : uStar ∈ O := hball (Metric.mem_closedBall_self (norm_nonneg _))
  have hρ_nonneg : 0 ≤ ρStar := norm_nonneg _
  have hmain : ∀ n, ‖u n - uStar‖ ≤ (1 / 2 : ℝ) ^ n * ‖u₀ - uStar‖ := by
    intro n
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hhalf_le_one : (1 / 2 : ℝ) ^ n ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hdist_le : ‖u n - uStar‖ ≤ ‖u₀ - uStar‖ :=
        ih.trans (mul_le_of_le_one_left (norm_nonneg _) hhalf_le_one)
      have hun_mem : u n ∈ O := hball (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))
      have hθBar_n : θBar * ‖u n - uStar‖ ≤ ρStar :=
        (mul_le_mul_of_nonneg_left hdist_le hθBar_nonneg).trans hinit₁
      have hquad := (newtonStep_quadratic_bound hO_conv huStar hun_mem hf_root hderiv hp_lip
        hpInv_lip hθBar_n).2
      have hmul_le : ρStar * θ * ‖u n - uStar‖ ≤ 1 / 2 := by
        have h1 : 2 * θ * ρStar * ‖u n - uStar‖ ≤ 1 :=
          (mul_le_mul_of_nonneg_left hdist_le (by positivity)).trans hinit₂
        linarith
      have hcontr : ‖u (n + 1) - uStar‖ ≤ (1 / 2) * ‖u n - uStar‖ := by
        calc ‖u (n + 1) - uStar‖ ≤ ρStar * θ * ‖u n - uStar‖ ^ 2 := hquad
          _ = (ρStar * θ * ‖u n - uStar‖) * ‖u n - uStar‖ := by ring
          _ ≤ (1 / 2) * ‖u n - uStar‖ :=
            mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _)
      calc ‖u (n + 1) - uStar‖ ≤ (1 / 2) * ‖u n - uStar‖ := hcontr
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ n * ‖u₀ - uStar‖) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * ‖u₀ - uStar‖ := by rw [pow_succ']; ring
  have hmem_ball : ∀ n, u n ∈ Metric.closedBall uStar ‖u₀ - uStar‖ := fun n ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hmain n).trans (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num)))
  have hstep_quad : ∀ n, u (n + 1) = u n - (p (u n)).symm (f (u n)) ∧
      ‖u (n + 1) - uStar‖ ≤ ρStar * θ * ‖u n - uStar‖ ^ 2 := fun n ↦ by
    have hdist_le : ‖u n - uStar‖ ≤ ‖u₀ - uStar‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem_ball n
    exact newtonStep_quadratic_bound hO_conv huStar (hball (hmem_ball n)) hf_root hderiv hp_lip
      hpInv_lip ((mul_le_mul_of_nonneg_left hdist_le hθBar_nonneg).trans hinit₁)
  have hcontr : ∀ n, ‖u (n + 1) - uStar‖ ≤ (1 / 2) * ‖u n - uStar‖ := fun n ↦ by
    have hdist_le : ‖u n - uStar‖ ≤ ‖u₀ - uStar‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem_ball n
    have hmul_le : ρStar * θ * ‖u n - uStar‖ ≤ 1 / 2 := by
      have h1 : 2 * θ * ρStar * ‖u n - uStar‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_left hdist_le (by positivity)).trans hinit₂
      linarith
    calc ‖u (n + 1) - uStar‖ ≤ ρStar * θ * ‖u n - uStar‖ ^ 2 := (hstep_quad n).2
      _ = (ρStar * θ * ‖u n - uStar‖) * ‖u n - uStar‖ := by ring
      _ ≤ (1 / 2) * ‖u n - uStar‖ :=
        mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _)
  have htend : Tendsto u atTop (𝓝 uStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) hmain ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖u₀ - uStar‖
  exact ⟨hmem_ball, fun n ↦ (hstep_quad n).1, fun n ↦ (hstep_quad n).2, hcontr, hmain, htend⟩

/-- **Newton quadratic convergence with explicit step-radius bound**: under `0 < θ`, `0 < θBar`,
`0 < ρStar`, and `‖u₀ - uStar‖ ≤ min (ρStar / θBar) (1 / (2 * θ * ρStar))`, all six convergence
and quadratic error-bound conclusions hold. -/
theorem newton_quadratic_convergence_min_bound
    {f : E → E} {p : E → (E ≃L[ℝ] E)} {O : Set E} {uStar u₀ : E} {θ θBar : ℝ}
    (hO_conv : Convex ℝ O)
    (hball : Metric.closedBall uStar ‖u₀ - uStar‖ ⊆ O)
    (hf_root : f uStar = 0)
    (hderiv : ∀ u ∈ O, HasFDerivAt f (p u : E →L[ℝ] E) u)
    (hp_lip : ∀ x ∈ O, ∀ y ∈ O, ‖(p x : E →L[ℝ] E) - (p y : E →L[ℝ] E)‖ ≤ θ * ‖x - y‖)
    (hpInv_lip : ∀ x ∈ O, ∀ y ∈ O,
      ‖((p x).symm : E →L[ℝ] E) - ((p y).symm : E →L[ℝ] E)‖ ≤ θBar * ‖x - y‖)
    (hθ_pos : 0 < θ) (hθBar_pos : 0 < θBar)
    (hρ_pos : 0 < ‖((p uStar).symm : E →L[ℝ] E)‖)
    (hinit : ‖u₀ - uStar‖ ≤
      min (‖((p uStar).symm : E →L[ℝ] E)‖ / θBar)
        (1 / (2 * θ * ‖((p uStar).symm : E →L[ℝ] E)‖))) :
    NewtonQuadraticConclusion f p uStar u₀ θ := by
  have h1 : θBar * ‖u₀ - uStar‖ ≤ ‖((p uStar).symm : E →L[ℝ] E)‖ := by
    have hle := hinit.trans (min_le_left _ _)
    rw [le_div_iff₀ hθBar_pos] at hle
    linarith
  have h2 : 2 * θ * ‖((p uStar).symm : E →L[ℝ] E)‖ * ‖u₀ - uStar‖ ≤ 1 := by
    have hle := hinit.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at hle
    linarith
  exact newton_quadratic_convergence_of_lipschitz_deriv_and_inv hO_conv hball hf_root hderiv
    hp_lip hpInv_lip hθ_pos.le hθBar_pos.le h1 h2

end BanachNewton

/-! ### Part 2: Arbitrary-Norm Coordinate and Matrix DEL Newton Convergence -/

section NormedCoordDELNewton

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coordinate representation of `discreteELStencil` in any normed model
`V` of `ℝ^d` identified with `Fin d → ℝ` via a continuous linear equivalence `e`. -/
noncomputable def delPointCoord (e : V ≃L[ℝ] (Fin d → ℝ)) (L_d : V × V × V → ℝ)
    (u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : V) : V :=
  e.symm fun k ↦
    discreteELStencil L_d
      u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 (e.symm (Pi.single k 1))

/-- Definitional expansion of `delPointCoord`. -/
theorem delPointCoord_def (e : V ≃L[ℝ] (Fin d → ℝ)) (L_d : V × V × V → ℝ)
    (u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : V) :
    delPointCoord e L_d u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 =
      e.symm fun k ↦
        discreteELStencil L_d
          u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 (e.symm (Pi.single k 1)) :=
  rfl

/-- Coordinate discrete Euler–Lagrange residual `delPointCoord` vanishes iff
`discreteELStencil` vanishes. -/
theorem delPointCoord_eq_zero_iff_discreteELStencil (e : V ≃L[ℝ] (Fin d → ℝ))
    (L_d : V × V × V → ℝ)
    (u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : V) :
    delPointCoord e L_d u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 = 0 ↔
      discreteELStencil L_d
        u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 = 0 := by
  rw [delPointCoord_def, e.symm.map_eq_zero_iff]
  constructor
  · intro h
    ext v
    have hv : v = ∑ k : Fin d, (e v k) • e.symm (Pi.single k 1) := by
      apply e.injective
      rw [map_sum]
      simp_rw [map_smul, e.apply_symm_apply]
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := congrFun h k
    dsimp only [Pi.zero_apply] at hk
    rw [map_smul, hk, smul_zero]
  · intro h
    ext k
    rw [h]
    rfl

/-- Next-slice coordinate DEL residual `u ↦ delPointCoord e L_d u_ij u u_i_jp1 ...` as a map
`V → V` on an arbitrary normed model `V` of `ℝ^d`. -/
noncomputable def delNextSliceCoord (e : V ≃L[ℝ] (Fin d → ℝ)) (L_d : V × V × V → ℝ)
    (u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : V) (u : V) : V :=
  delPointCoord e L_d u_ij u u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1

/-- Definitional expansion of `delNextSliceCoord`. -/
theorem delNextSliceCoord_def (e : V ≃L[ℝ] (Fin d → ℝ)) (L_d : V × V × V → ℝ)
    (u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 u : V) :
    delNextSliceCoord e L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 u =
      delPointCoord e L_d u_ij u u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 := rfl

/-- The continuous linear operator on `V` induced by a `d × d` real matrix `A` via `e`; its
operator norm `‖coordMatrixCLM e A‖` is the matrix operator norm induced by the norm on `V`. -/
noncomputable def coordMatrixCLM (e : V ≃L[ℝ] (Fin d → ℝ)) (A : Matrix (Fin d) (Fin d) ℝ) :
    V →L[ℝ] V :=
  (e.symm : (Fin d → ℝ) →L[ℝ] V).comp
    ((ContinuousLinearMap.pi fun i : Fin d ↦
      ∑ j : Fin d, A i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
      (e : V →L[ℝ] (Fin d → ℝ)))

/-- Coordinate action of `coordMatrixCLM e A` on `v : V`. -/
@[simp]
theorem e_coordMatrixCLM (e : V ≃L[ℝ] (Fin d → ℝ)) (A : Matrix (Fin d) (Fin d) ℝ) (v : V) :
    e (coordMatrixCLM e A v) = A.mulVec (e v) := by
  simp only [coordMatrixCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    e.apply_symm_apply]
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Evaluation formula for `coordMatrixCLM`. -/
theorem coordMatrixCLM_apply (e : V ≃L[ℝ] (Fin d → ℝ)) (A : Matrix (Fin d) (Fin d) ℝ) (v : V) :
    coordMatrixCLM e A v = e.symm (A.mulVec (e v)) := by
  apply e.injective
  rw [e_coordMatrixCLM, e.apply_symm_apply]

/-- Continuous linear equivalence on `V` induced by an invertible `d × d` real matrix `A`. -/
noncomputable def coordMatrixCLE (e : V ≃L[ℝ] (Fin d → ℝ)) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.det ≠ 0) : V ≃L[ℝ] V where
  toFun := coordMatrixCLM e A
  invFun := coordMatrixCLM e A⁻¹
  left_inv v := by
    apply e.injective
    rw [e_coordMatrixCLM, e_coordMatrixCLM, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  right_inv v := by
    apply e.injective
    rw [e_coordMatrixCLM, e_coordMatrixCLM, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  map_add' x y := (coordMatrixCLM e A).map_add x y
  map_smul' c x := (coordMatrixCLM e A).map_smul c x
  continuous_toFun := (coordMatrixCLM e A).continuous
  continuous_invFun := (coordMatrixCLM e A⁻¹).continuous

/-- Coercion of `coordMatrixCLE e A hA` to a continuous linear map equals `coordMatrixCLM e A`. -/
@[simp]
theorem coe_coordMatrixCLE (e : V ≃L[ℝ] (Fin d → ℝ)) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.det ≠ 0) :
    (coordMatrixCLE e A hA : V →L[ℝ] V) = coordMatrixCLM e A := rfl

/-- Coercion of `(coordMatrixCLE e A hA).symm` to a continuous linear map equals
`coordMatrixCLM e A⁻¹`. -/
theorem coe_coordMatrixCLE_symm (e : V ≃L[ℝ] (Fin d → ℝ)) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.det ≠ 0) :
    ((coordMatrixCLE e A hA).symm : V →L[ℝ] V) = coordMatrixCLM e A⁻¹ := rfl

/-- Evaluation of `(coordMatrixCLE e A hA).symm` equals `coordMatrixCLM e A⁻¹`. -/
@[simp]
theorem coordMatrixCLE_symm_apply (e : V ≃L[ℝ] (Fin d → ℝ)) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.det ≠ 0) (v : V) :
    (coordMatrixCLE e A hA).symm v = coordMatrixCLM e A⁻¹ v := rfl

/-- Fréchet derivative of `delNextSliceCoord` at `u` equals the Fréchet derivative of the
first-slot coordinate derivative `v ↦ e.symm (k ↦ discreteDeriv₁ L_d u_ij v u_i_jp1 (e.symm
(Pi.single k 1)))`. -/
theorem hasFDerivAt_delNextSliceCoord (e : V ≃L[ℝ] (Fin d → ℝ)) {L_d : V × V × V → ℝ}
    {u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 u : V} {A : V →L[ℝ] V}
    (hA : HasFDerivAt (fun v ↦ e.symm fun k ↦
      discreteDeriv₁ L_d u_ij v u_i_jp1 (e.symm (Pi.single k 1))) A u) :
    HasFDerivAt
      (delNextSliceCoord e L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1) A u := by
  let c₀ : V := e.symm fun k ↦
    (discreteDeriv₂ L_d u_im1_j u_ij u_im1_jp1 +
      discreteDeriv₃ L_d u_i_jm1 u_ip1_jm1 u_ij) (e.symm (Pi.single k 1))
  have hsum := hA.add_const c₀
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  change delNextSliceCoord e L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 v =
    e.symm (fun k ↦ discreteDeriv₁ L_d u_ij v u_i_jp1
      (e.symm (Pi.single k 1))) + c₀
  rw [delNextSliceCoord_def, delPointCoord_def, ← map_add]
  congr 1
  ext k
  simp [discreteELStencil_def, add_assoc]

/-- **Arbitrary-norm DEL Newton quadratic convergence theorem**: on any normed model `V` of
`ℝ^d` (`e : V ≃L[ℝ] (Fin d → ℝ)`), if `O` is a convex neighborhood of a solution `uStar` to
`discreteELStencil = 0` containing `closedBall uStar ‖u₀ - uStar‖`, and the mixed second
derivative family `p : V → (V ≃L[ℝ] V)` and `u ↦ (p u).symm` are Lipschitz on `O` with positive
constants `θ`, `θBar` and `0 < ρStar`, then under `‖u₀ - uStar‖ ≤ min (ρStar / θBar) (1 / (2 * θ
* ρStar))` Newton's iteration for `delNextSliceCoord` converges quadratically to `uStar`. -/
theorem del_newton_quadratic_convergence_normed (e : V ≃L[ℝ] (Fin d → ℝ)) {L_d : V × V × V → ℝ}
    {u_ij uStar u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 u₀ : V}
    {p : V → (V ≃L[ℝ] V)} {O : Set V} {θ θBar : ℝ}
    (hO_conv : Convex ℝ O)
    (hball : Metric.closedBall uStar ‖u₀ - uStar‖ ⊆ O)
    (hDEL : discreteELStencil L_d
      u_ij uStar u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 = 0)
    (hderiv : ∀ u ∈ O, HasFDerivAt (fun v ↦ e.symm fun k ↦
      discreteDeriv₁ L_d u_ij v u_i_jp1 (e.symm (Pi.single k 1)))
      (p u : V →L[ℝ] V) u)
    (hp_lip : ∀ x ∈ O, ∀ y ∈ O, ‖(p x : V →L[ℝ] V) - (p y : V →L[ℝ] V)‖ ≤ θ * ‖x - y‖)
    (hpInv_lip : ∀ x ∈ O, ∀ y ∈ O,
      ‖((p x).symm : V →L[ℝ] V) - ((p y).symm : V →L[ℝ] V)‖ ≤ θBar * ‖x - y‖)
    (hθ_pos : 0 < θ) (hθBar_pos : 0 < θBar)
    (hρ_pos : 0 < ‖((p uStar).symm : V →L[ℝ] V)‖)
    (hinit : ‖u₀ - uStar‖ ≤
      min (‖((p uStar).symm : V →L[ℝ] V)‖ / θBar)
        (1 / (2 * θ * ‖((p uStar).symm : V →L[ℝ] V)‖))) :
    NewtonQuadraticConclusion
      (delNextSliceCoord e L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1) p uStar u₀ θ :=
  newton_quadratic_convergence_min_bound hO_conv hball
    ((delPointCoord_eq_zero_iff_discreteELStencil e L_d
      u_ij uStar u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1).mpr hDEL)
    (fun u hu ↦ hasFDerivAt_delNextSliceCoord e (hderiv u hu))
    hp_lip hpInv_lip hθ_pos hθBar_pos hρ_pos hinit

/-- **Arbitrary-norm matrix DEL Newton quadratic convergence theorem**: over any normed model `V`
of `ℝ^d` (`e : V ≃L[ℝ] (Fin d → ℝ)`) with induced matrix operator norm `‖coordMatrixCLM e ·‖`,
when the mixed second partial derivative is represented by an invertible matrix family
`P : V → Matrix (Fin d) (Fin d) ℝ` with Lipschitz constants `θ` for `P` and `θBar` for `P⁻¹`
on `O` and `‖u₀ - uStar‖ ≤ min (ρStar / θBar) (1 / (2 * θ * ρStar))`, Newton's iteration
`u (n + 1) = u n - coordMatrixCLM e (P (u n))⁻¹ (f (u n))` converges quadratically to `uStar`. -/
theorem del_newton_quadratic_convergence_normed_matrix (e : V ≃L[ℝ] (Fin d → ℝ))
    {L_d : V × V × V → ℝ}
    {u_ij uStar u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 u₀ : V}
    {P : V → Matrix (Fin d) (Fin d) ℝ} {O : Set V} {θ θBar : ℝ}
    (hO_conv : Convex ℝ O)
    (hball : Metric.closedBall uStar ‖u₀ - uStar‖ ⊆ O)
    (hDEL : discreteELStencil L_d
      u_ij uStar u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 = 0)
    (hP_det : ∀ u ∈ O, (P u).det ≠ 0)
    (hderiv : ∀ u ∈ O, HasFDerivAt (fun v ↦ e.symm fun k ↦
      discreteDeriv₁ L_d u_ij v u_i_jp1 (e.symm (Pi.single k 1)))
      (coordMatrixCLM e (P u)) u)
    (hP_lip : ∀ x ∈ O, ∀ y ∈ O,
      ‖coordMatrixCLM e (P x) - coordMatrixCLM e (P y)‖ ≤ θ * ‖x - y‖)
    (hPInv_lip : ∀ x ∈ O, ∀ y ∈ O,
      ‖coordMatrixCLM e (P x)⁻¹ - coordMatrixCLM e (P y)⁻¹‖ ≤ θBar * ‖x - y‖)
    (hθ_pos : 0 < θ) (hθBar_pos : 0 < θBar)
    (hρ_pos : 0 < ‖coordMatrixCLM e (P uStar)⁻¹‖)
    (hinit : ‖u₀ - uStar‖ ≤
      min (‖coordMatrixCLM e (P uStar)⁻¹‖ / θBar)
        (1 / (2 * θ * ‖coordMatrixCLM e (P uStar)⁻¹‖))) :
    let f := delNextSliceCoord e L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1
    let u := PaperLib.Optimization.newtonIter f u₀
    let ρStar := ‖coordMatrixCLM e (P uStar)⁻¹‖
    (∀ n, u n ∈ Metric.closedBall uStar ‖u₀ - uStar‖) ∧
      (∀ n, u (n + 1) = u n - coordMatrixCLM e (P (u n))⁻¹ (f (u n))) ∧
      (∀ n, ‖u (n + 1) - uStar‖ ≤ ρStar * θ * ‖u n - uStar‖ ^ 2) ∧
      (∀ n, ‖u (n + 1) - uStar‖ ≤ (1 / 2) * ‖u n - uStar‖) ∧
      (∀ n, ‖u n - uStar‖ ≤ (1 / 2) ^ n * ‖u₀ - uStar‖) ∧
      Tendsto u atTop (𝓝 uStar) := by
  classical
  let p : V → (V ≃L[ℝ] V) := fun u ↦
    if hu : u ∈ O then coordMatrixCLE e (P u) (hP_det u hu)
    else ContinuousLinearEquiv.refl ℝ V
  have hp_coe : ∀ u ∈ O, (p u : V →L[ℝ] V) = coordMatrixCLM e (P u) := fun u hu ↦ by
    simp only [p, dite_eq_left, hu, coe_coordMatrixCLE]
  have hp_symm_coe : ∀ u ∈ O, ((p u).symm : V →L[ℝ] V) = coordMatrixCLM e (P u)⁻¹ := fun u hu ↦ by
    simp only [p, dite_eq_left, hu, coe_coordMatrixCLE_symm]
  have huStar : uStar ∈ O := hball (Metric.mem_closedBall_self (norm_nonneg _))
  have hρ_eq : ‖((p uStar).symm : V →L[ℝ] V)‖ = ‖coordMatrixCLM e (P uStar)⁻¹‖ := by
    rw [hp_symm_coe uStar huStar]
  have hres := del_newton_quadratic_convergence_normed e hO_conv hball hDEL
    (fun u hu ↦ by rw [hp_coe u hu]; exact hderiv u hu)
    (fun x hx y hy ↦ by rw [hp_coe x hx, hp_coe y hy]; exact hP_lip x hx y hy)
    (fun x hx y hy ↦ by rw [hp_symm_coe x hx, hp_symm_coe y hy]; exact hPInv_lip x hx y hy)
    hθ_pos hθBar_pos (by rwa [hρ_eq]) (by rwa [hρ_eq])
  rw [newtonQuadraticConclusion_def] at hres
  rcases hres with ⟨hmem, hrec, hquad, hhalf, hpow, htend⟩
  refine ⟨hmem, fun n ↦ ?_, by simpa only [hρ_eq] using hquad, hhalf, hpow, htend⟩
  have hstep := hrec n
  have hun : PaperLib.Optimization.newtonIter
      (delNextSliceCoord e L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1) u₀ n ∈ O :=
    hball (hmem n)
  simpa only [p, dite_eq_left, hun, coordMatrixCLE_symm_apply] using hstep

end NormedCoordDELNewton

/-! ### Part 3: Hilbert-Space and Euclidean Matrix DEL Specializations -/

section DELNewton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise discrete Euler–Lagrange gradient at an interior stencil
`(u_ij, u_ip1_j, u_i_jp1, u_im1_j, u_im1_jp1, u_i_jm1, u_ip1_jm1)`:
$$\mathrm{DEL}(L_d)^i_j = \nabla_1 L_d(u_j^i, u_j^{i+1}, u_{j+1}^i)
  + \nabla_2 L_d(u_j^{i-1}, u_j^i, u_{j+1}^{i-1})
  + \nabla_3 L_d(u_{j-1}^i, u_{j-1}^{i+1}, u_j^i),$$
implemented via Mathlib's Riesz-represented `gradient` on a real Hilbert space `E`. -/
noncomputable def delPointGrad (L_d : E × E × E → ℝ)
    (u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : E) : E :=
  gradient (fun a ↦ L_d (a, u_ip1_j, u_i_jp1)) u_ij +
    gradient (fun b ↦ L_d (u_im1_j, b, u_im1_jp1)) u_ij +
    gradient (fun c ↦ L_d (u_i_jm1, u_ip1_jm1, c)) u_ij

/-- Definitional expansion of `delPointGrad`. -/
theorem delPointGrad_def (L_d : E × E × E → ℝ)
    (u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : E) :
    delPointGrad L_d u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 =
      gradient (fun a ↦ L_d (a, u_ip1_j, u_i_jp1)) u_ij +
        gradient (fun b ↦ L_d (u_im1_j, b, u_im1_jp1)) u_ij +
        gradient (fun c ↦ L_d (u_i_jm1, u_ip1_jm1, c)) u_ij := rfl

/-- Under the Riesz identification `InnerProductSpace.toDual ℝ E`, `delPointGrad` equals
`discreteELStencil`. -/
theorem toDual_delPointGrad_eq_discreteELStencil (L_d : E × E × E → ℝ)
    (u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : E) :
    InnerProductSpace.toDual ℝ E
        (delPointGrad L_d u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1) =
      discreteELStencil L_d
        u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 := by
  rw [delPointGrad_def, discreteELStencil_def,
    discreteDeriv₁_def, discreteDeriv₂_def,
    discreteDeriv₃_def, map_add, map_add, toDual_gradient, toDual_gradient,
    toDual_gradient]

/-- `delPointGrad` vanishes iff `discreteELStencil` vanishes. -/
theorem delPointGrad_eq_zero_iff_discreteELStencil (L_d : E × E × E → ℝ)
    (u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : E) :
    delPointGrad L_d u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 = 0 ↔
      discreteELStencil L_d
        u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 = 0 := by
  rw [← toDual_delPointGrad_eq_discreteELStencil,
    (InnerProductSpace.toDual ℝ E).map_eq_zero_iff]

/-- The map $f(u) = \mathrm{DEL}(L_d)^i_j$ viewed as a function of the unknown next time-slice
value $u = u_j^{i+1}$, with the remaining six stencil entries held fixed. -/
noncomputable def delNextSliceMap (L_d : E × E × E → ℝ)
    (u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : E) (u : E) : E :=
  delPointGrad L_d u_ij u u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1

/-- Definitional expansion of `delNextSliceMap`. -/
theorem delNextSliceMap_def (L_d : E × E × E → ℝ)
    (u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 u : E) :
    delNextSliceMap L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 u =
      delPointGrad L_d u_ij u u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 := rfl

/-- The mixed second partial derivative operator
$\frac{\partial^2 L_d}{\partial u_j^i \partial u}(a, b, c) : E \toL[\mathbb{R}] E$,
defined as the Fréchet derivative with respect to the second argument `b` of the first-slot
gradient `v ↦ gradient (fun x ↦ L_d (x, v, c)) a`. -/
noncomputable def delMixedSecondDeriv (L_d : E × E × E → ℝ) (a b c : E) : E →L[ℝ] E :=
  fderiv ℝ (fun v ↦ gradient (fun x ↦ L_d (x, v, c)) a) b

/-- Definitional expansion of `delMixedSecondDeriv`. -/
theorem delMixedSecondDeriv_def (L_d : E × E × E → ℝ) (a b c : E) :
    delMixedSecondDeriv L_d a b c =
      fderiv ℝ (fun v ↦ gradient (fun x ↦ L_d (x, v, c)) a) b := rfl

/-- Constant discrete Lagrangians have identically zero discrete Euler–Lagrange gradient. -/
@[simp]
theorem delPointGrad_const (c : ℝ)
    (u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : E) :
    delPointGrad (fun _ : E × E × E ↦ c)
      u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 = 0 := by
  simp [delPointGrad_def]

/-- Constant discrete Lagrangians have identically zero mixed second partial derivative. -/
@[simp]
theorem delMixedSecondDeriv_const (k : ℝ) (a b c : E) :
    delMixedSecondDeriv (fun _ : E × E × E ↦ k) a b c = 0 := by
  simp [delMixedSecondDeriv_def]

/-- Because the second and third terms of `delPointGrad` are independent of $u = u_j^{i+1}$, the
Fréchet derivative of `delNextSliceMap` at `u` is identical to the Fréchet derivative of
`v ↦ gradient (fun a ↦ L_d (a, v, u_i_jp1)) u_ij` at `u`. -/
theorem hasFDerivAt_delNextSliceMap {L_d : E × E × E → ℝ}
    {u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 u : E} {A : E →L[ℝ] E}
    (hA : HasFDerivAt (fun v ↦ gradient (fun a ↦ L_d (a, v, u_i_jp1)) u_ij) A u) :
    HasFDerivAt (delNextSliceMap L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1) A u := by
  have hconst : HasFDerivAt
      (fun _ : E ↦ gradient (fun b ↦ L_d (u_im1_j, b, u_im1_jp1)) u_ij +
        gradient (fun c ↦ L_d (u_i_jm1, u_ip1_jm1, c)) u_ij) (0 : E →L[ℝ] E) u :=
    hasFDerivAt_const _ u
  have hsum := hA.add hconst
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  simp [delNextSliceMap_def, delPointGrad_def, add_assoc]

/-- The Fréchet derivative of `delNextSliceMap` at `u` equals `delMixedSecondDeriv` when the
first-slot gradient is differentiable in the second argument at `u`. -/
theorem fderiv_delNextSliceMap {L_d : E × E × E → ℝ}
    {u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 u : E}
    (hdiff : DifferentiableAt ℝ (fun v ↦ gradient (fun a ↦ L_d (a, v, u_i_jp1)) u_ij) u) :
    fderiv ℝ (delNextSliceMap L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1) u =
      delMixedSecondDeriv L_d u_ij u u_i_jp1 :=
  (hasFDerivAt_delNextSliceMap hdiff.hasFDerivAt).fderiv

/-- Real Hilbert-space specialization of DEL Newton quadratic convergence: given a discrete
Lagrangian `L_d : E × E × E → ℝ` and stencil values solving `delPointGrad L_d ... = 0` at `uStar`,
if `p u : E ≃L[ℝ] E` represents the mixed second partial derivative on a convex domain `O`
containing $\overline{B}(u^\ast, \|u_0 - u^\ast\|)$ with Lipschitz constants `θ` for `p` and
`θBar` for `p⁻¹`, then Newton's iteration for `delNextSliceMap` converges quadratically to
`uStar` with $\|u^{(n+1)} - u^\ast\| \le \rho^\ast \theta \|u^{(n)} - u^\ast\|^2$. -/
theorem del_newton_quadratic_convergence
    {L_d : E × E × E → ℝ}
    {u_ij uStar u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 u₀ : E}
    {p : E → (E ≃L[ℝ] E)} {O : Set E} {θ θBar : ℝ}
    (hO_conv : Convex ℝ O)
    (hball : Metric.closedBall uStar ‖u₀ - uStar‖ ⊆ O)
    (hDEL : delPointGrad L_d u_ij uStar u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 = 0)
    (hderiv : ∀ u ∈ O,
      HasFDerivAt (fun v ↦ gradient (fun a ↦ L_d (a, v, u_i_jp1)) u_ij) (p u : E →L[ℝ] E) u)
    (hp_lip : ∀ x ∈ O, ∀ y ∈ O, ‖(p x : E →L[ℝ] E) - (p y : E →L[ℝ] E)‖ ≤ θ * ‖x - y‖)
    (hpInv_lip : ∀ x ∈ O, ∀ y ∈ O,
      ‖((p x).symm : E →L[ℝ] E) - ((p y).symm : E →L[ℝ] E)‖ ≤ θBar * ‖x - y‖)
    (hθ_nonneg : 0 ≤ θ) (hθBar_nonneg : 0 ≤ θBar)
    (hinit₁ : θBar * ‖u₀ - uStar‖ ≤ ‖((p uStar).symm : E →L[ℝ] E)‖)
    (hinit₂ : 2 * θ * ‖((p uStar).symm : E →L[ℝ] E)‖ * ‖u₀ - uStar‖ ≤ 1) :
    NewtonQuadraticConclusion
      (delNextSliceMap L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1) p uStar u₀ θ :=
  newton_quadratic_convergence_of_lipschitz_deriv_and_inv hO_conv hball hDEL
    (fun u hu ↦ hasFDerivAt_delNextSliceMap (hderiv u hu))
    hp_lip hpInv_lip hθ_nonneg hθBar_nonneg hinit₁ hinit₂

/-- Real Hilbert-space DEL Newton quadratic convergence under the explicit step-radius condition
`‖u₀ - uStar‖ ≤ min (ρStar / θBar) (1 / (2 * θ * ρStar))`. -/
theorem del_newton_quadratic_convergence_min_bound
    {L_d : E × E × E → ℝ}
    {u_ij uStar u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 u₀ : E}
    {p : E → (E ≃L[ℝ] E)} {O : Set E} {θ θBar : ℝ}
    (hO_conv : Convex ℝ O)
    (hball : Metric.closedBall uStar ‖u₀ - uStar‖ ⊆ O)
    (hDEL : delPointGrad L_d u_ij uStar u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 = 0)
    (hderiv : ∀ u ∈ O,
      HasFDerivAt (fun v ↦ gradient (fun a ↦ L_d (a, v, u_i_jp1)) u_ij) (p u : E →L[ℝ] E) u)
    (hp_lip : ∀ x ∈ O, ∀ y ∈ O, ‖(p x : E →L[ℝ] E) - (p y : E →L[ℝ] E)‖ ≤ θ * ‖x - y‖)
    (hpInv_lip : ∀ x ∈ O, ∀ y ∈ O,
      ‖((p x).symm : E →L[ℝ] E) - ((p y).symm : E →L[ℝ] E)‖ ≤ θBar * ‖x - y‖)
    (hθ_pos : 0 < θ) (hθBar_pos : 0 < θBar)
    (hρ_pos : 0 < ‖((p uStar).symm : E →L[ℝ] E)‖)
    (hinit : ‖u₀ - uStar‖ ≤
      min (‖((p uStar).symm : E →L[ℝ] E)‖ / θBar)
        (1 / (2 * θ * ‖((p uStar).symm : E →L[ℝ] E)‖))) :
    NewtonQuadraticConclusion
      (delNextSliceMap L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1) p uStar u₀ θ :=
  newton_quadratic_convergence_min_bound hO_conv hball hDEL
    (fun u hu ↦ hasFDerivAt_delNextSliceMap (hderiv u hu))
    hp_lip hpInv_lip hθ_pos hθBar_pos hρ_pos hinit

/-- **Finite-dimensional matrix form of DEL Newton convergence on `EuclideanSpace ℝ (Fin d)`**:
when the mixed second partial derivative is represented by a family of invertible matrices
`P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ` with spectral-norm Lipschitz constants
`θ` for `P` and `θBar` for `u ↦ (P u)⁻¹`, Newton's iteration
$u^{(n+1)} = u^{(n)} - (P(u^{(n)}))^{-1} f(u^{(n)})$ converges quadratically to $u^\ast$ with
$\rho^\ast = \|(P(u^\ast))^{-1}\|_2$. -/
theorem del_newton_quadratic_convergence_matrix {d : ℕ}
    {L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {u_ij uStar u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 u₀ : EuclideanSpace ℝ (Fin d)}
    {P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {O : Set (EuclideanSpace ℝ (Fin d))}
    {θ θBar : ℝ}
    (hO_conv : Convex ℝ O)
    (hball : Metric.closedBall uStar ‖u₀ - uStar‖ ⊆ O)
    (hDEL : delPointGrad L_d u_ij uStar u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 = 0)
    (hP_det : ∀ u ∈ O, (P u).det ≠ 0)
    (hderiv : ∀ u ∈ O,
      HasFDerivAt (fun v ↦ gradient (fun a ↦ L_d (a, v, u_i_jp1)) u_ij)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (P u)) u)
    (hP_lip : ∀ x ∈ O, ∀ y ∈ O, ‖P x - P y‖ ≤ θ * ‖x - y‖)
    (hPInv_lip : ∀ x ∈ O, ∀ y ∈ O, ‖(P x)⁻¹ - (P y)⁻¹‖ ≤ θBar * ‖x - y‖)
    (hθ_nonneg : 0 ≤ θ) (hθBar_nonneg : 0 ≤ θBar)
    (hinit₁ : θBar * ‖u₀ - uStar‖ ≤ ‖(P uStar)⁻¹‖)
    (hinit₂ : 2 * θ * ‖(P uStar)⁻¹‖ * ‖u₀ - uStar‖ ≤ 1) :
    let f := delNextSliceMap L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1
    let u := PaperLib.Optimization.newtonIter f u₀
    let ρStar := ‖(P uStar)⁻¹‖
    (∀ n, u n ∈ Metric.closedBall uStar ‖u₀ - uStar‖) ∧
      (∀ n, u (n + 1) = u n - (P (u n))⁻¹.toEuclideanLin (f (u n))) ∧
      (∀ n, ‖u (n + 1) - uStar‖ ≤ ρStar * θ * ‖u n - uStar‖ ^ 2) ∧
      (∀ n, ‖u (n + 1) - uStar‖ ≤ (1 / 2) * ‖u n - uStar‖) ∧
      (∀ n, ‖u n - uStar‖ ≤ (1 / 2) ^ n * ‖u₀ - uStar‖) ∧
      Tendsto u atTop (𝓝 uStar) := by
  classical
  let p : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) := fun u ↦
    if hu : u ∈ O then (P u).toEuclideanCLE (hP_det u hu)
    else ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))
  have hp_coe : ∀ u ∈ O,
      (p u : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (P u) := fun u hu ↦ by
    simp only [p, dite_eq_left, hu, Matrix.coe_toEuclideanCLE]
  have hp_symm_coe : ∀ u ∈ O,
      ((p u).symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (P u)⁻¹ := fun u hu ↦ by
    ext x
    simp only [p, dite_eq_left, hu, ContinuousLinearEquiv.coe_coe, Matrix.toEuclideanCLE_symm_apply,
      Matrix.toEuclideanCLM_apply]
  have huStar : uStar ∈ O := hball (Metric.mem_closedBall_self (norm_nonneg _))
  have hρ_eq : ‖((p uStar).symm :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ = ‖(P uStar)⁻¹‖ := by
    rw [hp_symm_coe uStar huStar, Matrix.l2_opNorm_toEuclideanCLM]
  have hres := del_newton_quadratic_convergence (p := p) hO_conv hball hDEL
    (fun u hu ↦ by rw [hp_coe u hu]; exact hderiv u hu)
    (fun x hx y hy ↦ by
      rw [hp_coe x hx, hp_coe y hy, ← map_sub, Matrix.l2_opNorm_toEuclideanCLM]
      exact hP_lip x hx y hy)
    (fun x hx y hy ↦ by
      rw [hp_symm_coe x hx, hp_symm_coe y hy, ← map_sub, Matrix.l2_opNorm_toEuclideanCLM]
      exact hPInv_lip x hx y hy)
    hθ_nonneg hθBar_nonneg (by rwa [hρ_eq]) (by rwa [hρ_eq])
  rw [newtonQuadraticConclusion_def] at hres
  rcases hres with ⟨hmem, hrec, hquad, hhalf, hpow, htend⟩
  refine ⟨hmem, fun n ↦ ?_, by simpa only [hρ_eq] using hquad, hhalf, hpow, htend⟩
  have hstep := hrec n
  have hun : PaperLib.Optimization.newtonIter
      (delNextSliceMap L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1) u₀ n ∈ O :=
    hball (hmem n)
  simpa only [p, dite_eq_left, hun, Matrix.toEuclideanCLE_symm_apply] using hstep

/-- Euclidean spectral-norm matrix DEL Newton quadratic convergence under the explicit step-radius
condition `‖u₀ - uStar‖ ≤ min (‖(P uStar)⁻¹‖ / θBar) (1 / (2 * θ * ‖(P uStar)⁻¹‖))`. -/
theorem del_newton_quadratic_convergence_matrix_min_bound {d : ℕ}
    {L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {u_ij uStar u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 u₀ : EuclideanSpace ℝ (Fin d)}
    {P : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {O : Set (EuclideanSpace ℝ (Fin d))}
    {θ θBar : ℝ}
    (hO_conv : Convex ℝ O)
    (hball : Metric.closedBall uStar ‖u₀ - uStar‖ ⊆ O)
    (hDEL : delPointGrad L_d u_ij uStar u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 = 0)
    (hP_det : ∀ u ∈ O, (P u).det ≠ 0)
    (hderiv : ∀ u ∈ O,
      HasFDerivAt (fun v ↦ gradient (fun a ↦ L_d (a, v, u_i_jp1)) u_ij)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (P u)) u)
    (hP_lip : ∀ x ∈ O, ∀ y ∈ O, ‖P x - P y‖ ≤ θ * ‖x - y‖)
    (hPInv_lip : ∀ x ∈ O, ∀ y ∈ O, ‖(P x)⁻¹ - (P y)⁻¹‖ ≤ θBar * ‖x - y‖)
    (hθ_pos : 0 < θ) (hθBar_pos : 0 < θBar)
    (hρ_pos : 0 < ‖(P uStar)⁻¹‖)
    (hinit : ‖u₀ - uStar‖ ≤
      min (‖(P uStar)⁻¹‖ / θBar) (1 / (2 * θ * ‖(P uStar)⁻¹‖))) :
    let f := delNextSliceMap L_d u_ij u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1
    let u := PaperLib.Optimization.newtonIter f u₀
    let ρStar := ‖(P uStar)⁻¹‖
    (∀ n, u n ∈ Metric.closedBall uStar ‖u₀ - uStar‖) ∧
      (∀ n, u (n + 1) = u n - (P (u n))⁻¹.toEuclideanLin (f (u n))) ∧
      (∀ n, ‖u (n + 1) - uStar‖ ≤ ρStar * θ * ‖u n - uStar‖ ^ 2) ∧
      (∀ n, ‖u (n + 1) - uStar‖ ≤ (1 / 2) * ‖u n - uStar‖) ∧
      (∀ n, ‖u n - uStar‖ ≤ (1 / 2) ^ n * ‖u₀ - uStar‖) ∧
      Tendsto u atTop (𝓝 uStar) := by
  have h1 : θBar * ‖u₀ - uStar‖ ≤ ‖(P uStar)⁻¹‖ := by
    have hle := hinit.trans (min_le_left _ _)
    rw [le_div_iff₀ hθBar_pos] at hle
    linarith
  have h2 : 2 * θ * ‖(P uStar)⁻¹‖ * ‖u₀ - uStar‖ ≤ 1 := by
    have hle := hinit.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at hle
    linarith
  exact del_newton_quadratic_convergence_matrix hO_conv hball hDEL hP_det hderiv hP_lip
    hPInv_lip hθ_pos.le hθBar_pos.le h1 h2

end DELNewton

/-! ### Part 4: Counterexample Without Closed-Ball Containment -/

section ErratumCounterexample

/-- Explicit positive bump amplitude `C` used in the closed-ball counterexample, tuned so that
at `b₁ = -1/24` the modified derivative equals `1/100`. -/
private noncomputable def ceAmp : ℝ :=
  (25 / 24 - 1 / 100) / ((19 / 600 : ℝ)⁻¹ ^ 2 * expNegInvGlue (19 / 600))

/-- Smooth scalar profile $g(b) = b - \frac{1}{2} b^2 + C\,\mathrm{expNegInvGlue}(-1/100 - b)$
agreeing identically with $b - \frac{1}{2} b^2$ on $O = (-1/100, 1/2)$ while flattening its slope
to $1/100$ at the escaped iterate $b_1 = -1/24 \notin O$. -/
private noncomputable def ceProfile (b : ℝ) : ℝ :=
  b - (1 / 2 : ℝ) * b ^ 2 + ceAmp * expNegInvGlue (-(1 / 100 : ℝ) - b)

private lemma hasDerivAt_expNegInvGlue (t : ℝ) :
    HasDerivAt expNegInvGlue (t⁻¹ ^ 2 * expNegInvGlue t) t := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
  simpa [Polynomial.derivative_one, sub_zero, Polynomial.eval_pow, Polynomial.eval_X] using h

private lemma ceProfile_eq_quad_of_ge {b : ℝ} (hb : -(1 / 100 : ℝ) ≤ b) :
    ceProfile b = b - (1 / 2 : ℝ) * b ^ 2 := by
  have hle : -(1 / 100 : ℝ) - b ≤ 0 := by linarith
  rw [ceProfile, expNegInvGlue.zero_of_nonpos hle, mul_zero, add_zero]

private lemma hasDerivAt_ceProfile_on_Ioo {b : ℝ} (hb : -(1 / 100 : ℝ) < b) :
    HasDerivAt ceProfile (1 - b) b := by
  have hq : HasDerivAt (fun x : ℝ ↦ x - (1 / 2 : ℝ) * x ^ 2) (1 - b) b := by
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * b) b := by simpa using hasDerivAt_pow 2 b
    have hmul : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) b b := by
      convert h2.const_mul (1 / 2 : ℝ) using 1; ring
    exact (hasDerivAt_id b).sub hmul
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hb] with y hy
  exact ceProfile_eq_quad_of_ge hy.le

private lemma hasDerivAt_ceProfile_neg_one_div_24 :
    HasDerivAt ceProfile (1 / 100 : ℝ) (-(1 / 24 : ℝ)) := by
  set b₁ : ℝ := -(1 / 24 : ℝ)
  set t₁ : ℝ := 19 / 600
  have ht₁_eq : -(1 / 100 : ℝ) - b₁ = t₁ := by norm_num [b₁, t₁]
  have ht₁_pos : 0 < t₁ := by norm_num [t₁]
  have hexp_pos : 0 < expNegInvGlue t₁ := expNegInvGlue.pos_of_pos ht₁_pos
  have hden_pos : 0 < t₁⁻¹ ^ 2 * expNegInvGlue t₁ := by positivity
  have hlin : HasDerivAt (fun x : ℝ ↦ -(1 / 100 : ℝ) - x) (-1) b₁ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(1 / 100 : ℝ) + (-x)) (0 + (-1)) b₁ :=
      (hasDerivAt_const b₁ (-(1 / 100 : ℝ))).add (hasDerivAt_id b₁).neg
    simpa only [sub_eq_add_neg, zero_add] using h1
  have hcomp : HasDerivAt (fun x : ℝ ↦ expNegInvGlue (-(1 / 100 : ℝ) - x))
      ((t₁⁻¹ ^ 2 * expNegInvGlue t₁) * (-1)) b₁ := by
    have hd : HasDerivAt expNegInvGlue (t₁⁻¹ ^ 2 * expNegInvGlue t₁) (-(1 / 100 : ℝ) - b₁) := by
      rw [ht₁_eq]; exact hasDerivAt_expNegInvGlue t₁
    exact hd.comp b₁ hlin
  have hq : HasDerivAt (fun x : ℝ ↦ x - (1 / 2 : ℝ) * x ^ 2) (1 - b₁) b₁ := by
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * b₁) b₁ := by simpa using hasDerivAt_pow 2 b₁
    have hmul : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) b₁ b₁ := by
      convert h2.const_mul (1 / 2 : ℝ) using 1; ring
    exact (hasDerivAt_id b₁).sub hmul
  have htot : HasDerivAt ceProfile
      ((1 - b₁) + ceAmp * ((t₁⁻¹ ^ 2 * expNegInvGlue t₁) * (-1))) b₁ :=
    hq.add (hcomp.const_mul ceAmp)
  have hval : (1 - b₁) + ceAmp * ((t₁⁻¹ ^ 2 * expNegInvGlue t₁) * (-1)) = 1 / 100 := by
    have h1 : 1 - b₁ = (25 / 24 : ℝ) := by norm_num [b₁]
    have hcancel : ceAmp * (t₁⁻¹ ^ 2 * expNegInvGlue t₁) = 25 / 24 - 1 / 100 := by
      dsimp only [ceAmp, t₁]
      exact div_mul_cancel₀ _ hden_pos.ne'
    linarith
  rwa [hval] at htot

private lemma ceProfile_neg_one_div_24_lt : ceProfile (-(1 / 24 : ℝ)) < -(1 / 25 : ℝ) := by
  set b₁ : ℝ := -(1 / 24 : ℝ)
  set t₁ : ℝ := 19 / 600
  have ht₁_eq : -(1 / 100 : ℝ) - b₁ = t₁ := by norm_num [b₁, t₁]
  have ht₁_pos : 0 < t₁ := by norm_num [t₁]
  have hexp_pos : 0 < expNegInvGlue t₁ := expNegInvGlue.pos_of_pos ht₁_pos
  have hterm : ceAmp * expNegInvGlue t₁ = (25 / 24 - 1 / 100) * t₁ ^ 2 := by
    dsimp only [ceAmp, t₁]
    have hne : expNegInvGlue (19 / 600 : ℝ) ≠ 0 := hexp_pos.ne'
    field_simp [hne]
  rw [ceProfile, ht₁_eq, hterm]
  norm_num [b₁, t₁]

private lemma contDiff_ceProfile : ContDiff ℝ (⊤ : ℕ∞) ceProfile := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun b : ℝ ↦ -(1 / 100 : ℝ) - b) :=
    contDiff_const.sub contDiff_id
  have hglue : ContDiff ℝ (⊤ : ℕ∞) (fun b : ℝ ↦ expNegInvGlue (-(1 / 100 : ℝ) - b)) :=
    expNegInvGlue.contDiff.comp hlin
  have hquad : ContDiff ℝ (⊤ : ℕ∞) (fun b : ℝ ↦ b - (1 / 2 : ℝ) * b ^ 2) :=
    contDiff_id.sub (contDiff_const.mul (contDiff_id.pow 2))
  exact hquad.add (contDiff_const.mul hglue)

/-- **Counterexample without closed-ball containment**: there exist a $C^\infty$ discrete
Lagrangian $L_d : \mathbb{R}^3 \to \mathbb{R}$ (modeling $d = 1$), a convex open neighborhood
$O = (-1/100, 1/2)$ of the root $u^\ast = 0$ of
$f(u) = \mathrm{DEL}(L_d)(0, u, 0, 0, 0, 0, 0)$, Lipschitz constants $\theta = 1$ and
$\overline{\theta} = 4$ on $O$ for $p(u) = f'(u)$ and $u \mapsto p(u)^{-1}$ with
$\rho^\ast = |p(u^\ast)^{-1}| = 1$, and an initial point $u^{(0)} = 1/4 \in O$ satisfying the
exact bound $|u^{(0)} - u^\ast| \le \min(\rho^\ast / \overline{\theta}, 1 / (2 \theta \rho^\ast))$,
such that:
1. the first Newton iterate $u^{(1)} = -1/24$ leaves $O$,
2. $f$ is differentiable at $u^{(1)}$ with strictly nonzero derivative $p(u^{(1)}) = 1/100 \neq 0$
   (so the second Newton step is genuinely well-defined without division by zero), and
3. the second Newton iterate $u^{(2)}$ violates the quadratic convergence inequality
   $|u^{(2)} - u^\ast| \le \rho^\ast \theta |u^{(1)} - u^\ast|^2$. -/
theorem exists_counterexample_prop_solveDELNewton_without_closedBall :
    ∃ (L_d : ℝ × ℝ × ℝ → ℝ) (O : Set ℝ) (uStar u₀ θ θBar : ℝ) (p : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) L_d ∧
      IsOpen O ∧ Convex ℝ O ∧ uStar ∈ O ∧ u₀ ∈ O ∧
      delPointGrad L_d 0 uStar 0 0 0 0 0 = 0 ∧
      0 < θ ∧ 0 < θBar ∧
      (∀ u ∈ O, HasDerivAt (delNextSliceMap L_d 0 0 0 0 0 0) (p u) u ∧ p u ≠ 0) ∧
      (∀ x ∈ O, ∀ y ∈ O, |p x - p y| ≤ θ * |x - y|) ∧
      (∀ x ∈ O, ∀ y ∈ O, |(p x)⁻¹ - (p y)⁻¹| ≤ θBar * |x - y|) ∧
      |u₀ - uStar| ≤ min (|(p uStar)⁻¹| / θBar) (1 / (2 * θ * |(p uStar)⁻¹|)) ∧
      let f := delNextSliceMap L_d 0 0 0 0 0 0
      let u := PaperLib.Optimization.newtonIter f u₀
      u 1 ∉ O ∧
      (∃ dp₁ : ℝ, HasDerivAt f dp₁ (u 1) ∧ dp₁ ≠ 0) ∧
      ¬ (|u 2 - uStar| ≤ |(p uStar)⁻¹| * θ * |u 1 - uStar| ^ 2) := by
  let L_d : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 * ceProfile q.2.1
  let O : Set ℝ := Ioo (-(1 / 100 : ℝ)) (1 / 2)
  let p : ℝ → ℝ := fun u ↦ 1 - u
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) L_d :=
    contDiff_fst.mul (contDiff_ceProfile.comp (contDiff_fst.comp contDiff_snd))
  have hf_eq : delNextSliceMap L_d 0 0 0 0 0 0 = ceProfile := by
    ext u
    have h1 : gradient (fun a : ℝ ↦ L_d (a, u, 0)) 0 = ceProfile u := by
      have hd : HasDerivAt (fun a : ℝ ↦ a * ceProfile u) (ceProfile u) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (ceProfile u)
      rw [gradient_eq_deriv]; exact hd.deriv
    have h2 : gradient (fun b : ℝ ↦ L_d (0, b, 0)) 0 = 0 := by
      simp [L_d]
    have h3 : gradient (fun c : ℝ ↦ L_d (0, 0, c)) 0 = 0 := by
      simp [L_d]
    rw [delNextSliceMap_def, delPointGrad_def, h1, h2, h3, add_zero, add_zero]
  have hroot : delPointGrad L_d 0 0 0 0 0 0 0 = 0 := by
    change delNextSliceMap L_d 0 0 0 0 0 0 0 = 0
    rw [hf_eq, ceProfile_eq_quad_of_ge (by norm_num)]
    norm_num
  have hderiv_O : ∀ u ∈ O,
      HasDerivAt (delNextSliceMap L_d 0 0 0 0 0 0) (p u) u ∧ p u ≠ 0 := fun u hu ↦ by
    rw [hf_eq]
    exact ⟨hasDerivAt_ceProfile_on_Ioo hu.1, by dsimp [p]; linarith [hu.2]⟩
  have hp_lip : ∀ x ∈ O, ∀ y ∈ O, |p x - p y| ≤ 1 * |x - y| := fun x _ y _ ↦ by
    dsimp [p]
    rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg, one_mul]
  have hpInv_lip : ∀ x ∈ O, ∀ y ∈ O, |(p x)⁻¹ - (p y)⁻¹| ≤ 4 * |x - y| := fun x hx y hy ↦ by
    dsimp [p]
    have hx_pos : (1 / 2 : ℝ) < 1 - x := by linarith [hx.2]
    have hy_pos : (1 / 2 : ℝ) < 1 - y := by linarith [hy.2]
    have hprod : (1 / 4 : ℝ) < (1 - x) * (1 - y) := by nlinarith
    have hdiff : (1 - x)⁻¹ - (1 - y)⁻¹ = (x - y) / ((1 - x) * (1 - y)) := by
      field_simp [show (1 - x) ≠ 0 by linarith, show (1 - y) ≠ 0 by linarith]
      ring
    rw [hdiff, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (1 - x) * (1 - y))]
    calc |x - y| / ((1 - x) * (1 - y))
        ≤ |x - y| / (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hprod.le
      _ = 4 * |x - y| := by ring
  have hu1_eq : PaperLib.Optimization.newtonIter (delNextSliceMap L_d 0 0 0 0 0 0) (1 / 4 : ℝ) 1 =
      -(1 / 24 : ℝ) := by
    rw [PaperLib.Optimization.newtonIter_def, Function.iterate_one,
      PaperLib.Optimization.HasDerivAt.newtonStep_eq
        (hderiv_O (1 / 4) ⟨by norm_num, by norm_num⟩).1,
      hf_eq, ceProfile_eq_quad_of_ge (by norm_num)]
    dsimp [p]
    norm_num
  have hu2_gt : (1 : ℝ) <
      PaperLib.Optimization.newtonIter (delNextSliceMap L_d 0 0 0 0 0 0) (1 / 4 : ℝ) 2 := by
    have hd1 : HasDerivAt (delNextSliceMap L_d 0 0 0 0 0 0) (1 / 100 : ℝ) (-(1 / 24 : ℝ)) := by
      rw [hf_eq]; exact hasDerivAt_ceProfile_neg_one_div_24
    rw [PaperLib.Optimization.newtonIter_def, Function.iterate_succ_apply',
      ← PaperLib.Optimization.newtonIter_def, hu1_eq,
      PaperLib.Optimization.HasDerivAt.newtonStep_eq hd1, hf_eq]
    linarith [ceProfile_neg_one_div_24_lt]
  refine ⟨L_d, O, 0, 1 / 4, 1, 4, p, hsmooth, isOpen_Ioo, convex_Ioo _ _,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hroot, by norm_num, by norm_num,
    hderiv_O, hp_lip, hpInv_lip, ?_, ?_, ?_, ?_⟩
  · simp only [p, sub_zero, inv_one, abs_one]; norm_num
  · rw [hu1_eq]; intro hmem; linarith [hmem.1]
  · refine ⟨1 / 100, ?_, by norm_num⟩
    rw [hu1_eq, hf_eq]; exact hasDerivAt_ceProfile_neg_one_div_24
  · rw [hu1_eq]
    have h2 : (1 : ℝ) <
        |PaperLib.Optimization.newtonIter (delNextSliceMap L_d 0 0 0 0 0 0) (1 / 4) 2 - 0| := by
      rw [sub_zero, abs_of_pos (by linarith)]
      exact hu2_gt
    simp only [p, sub_zero, inv_one, abs_one, one_mul]
    norm_num at h2 ⊢
    linarith

end ErratumCounterexample

/-! ### Part 5: Non-Vacuity Intended-Domain Witnesses in Dimension 2 -/

section NonVacuityWitness

/-- Explicit genuinely nonlinear 2D discrete Lagrangian on `(Fin 2 → ℝ)` with the `ℓ^∞` norm. -/
private noncomputable def witnessLdLinf (q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  q.1 0 * q.2.1 0 + q.1 1 * q.2.1 1 +
    (1 / 10 : ℝ) * (q.1 0 * (q.2.1 0) ^ 2 + q.1 1 * (q.2.1 1) ^ 2)

private lemma witnessLdLinf_deriv1 (u v : Fin 2 → ℝ) (k : Fin 2) :
    discreteDeriv₁ witnessLdLinf u v 0 (Pi.single k 1) =
      v k + (1 / 10 : ℝ) * (v k) ^ 2 := by
  let g : Fin 2 → ℝ := fun i ↦ v i + (1 / 10 : ℝ) * (v i) ^ 2
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin 2, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hlin : ∀ x : Fin 2 → ℝ, witnessLdLinf (x, v, 0) = L x := fun x ↦ by
    simp only [L, witnessLdLinf, Fin.sum_univ_two, ContinuousLinearMap.proj_apply,
      smul_apply, smul_eq_mul, add_apply, g]
    ring
  have hfd : HasFDerivAt (fun x ↦ witnessLdLinf (x, v, 0)) L u :=
    L.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall hlin)
  rw [discreteDeriv₁_def, hfd.fderiv]
  fin_cases k <;> simp [L, g]

private lemma witnessLdLinf_stencil_zero :
    discreteELStencil witnessLdLinf 0 (0 : Fin 2 → ℝ) 0 0 0 0 0 = 0 := by
  have h1 : discreteDeriv₁ witnessLdLinf 0 (0 : Fin 2 → ℝ) 0 = 0 := by
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ := 0
    have h0 : (fun w : Fin 2 → ℝ ↦ witnessLdLinf (w, 0, 0)) = fun _ ↦ (0 : ℝ) := by
      ext w; simp [witnessLdLinf]
    rw [discreteDeriv₁_def, h0]
    exact hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ) |>.fderiv
  have h2 : discreteDeriv₂ witnessLdLinf 0 (0 : Fin 2 → ℝ) 0 = 0 := by
    have h0 : (fun w : Fin 2 → ℝ ↦ witnessLdLinf (0, w, 0)) = fun _ ↦ (0 : ℝ) := by
      ext w; simp [witnessLdLinf]
    rw [discreteDeriv₂_def, h0]
    exact hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ) |>.fderiv
  have h3 : discreteDeriv₃ witnessLdLinf 0 (0 : Fin 2 → ℝ) 0 = 0 := by
    have h0 : (fun w : Fin 2 → ℝ ↦ witnessLdLinf (0, 0, w)) = fun _ ↦ (0 : ℝ) := by
      ext w; simp [witnessLdLinf]
    rw [discreteDeriv₃_def, h0]
    exact hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ) |>.fderiv
  rw [discreteELStencil_def, h1, h2, h3, add_zero, add_zero]

private lemma witnessLdLinf_deriv_diag (u : Fin 2 → ℝ) :
    HasFDerivAt
      (fun v ↦ (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ)).symm fun k ↦
        discreteDeriv₁ witnessLdLinf 0 v 0
          ((ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ)).symm (Pi.single k 1)))
      (coordMatrixCLM (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ))
        (Matrix.diagonal (fun i : Fin 2 ↦ (1 : ℝ) + (1 / 5 : ℝ) * u i))) u := by
  have hfun :
      (fun v ↦ (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ)).symm fun k ↦
        discreteDeriv₁ witnessLdLinf 0 v 0
          ((ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ)).symm (Pi.single k 1))) =
      fun v k ↦ v k + (1 / 10 : ℝ) * (v k) ^ 2 := by
    ext v k
    exact witnessLdLinf_deriv1 0 v k
  rw [hfun]
  have hcoord : ∀ i : Fin 2,
      HasFDerivAt (fun v : Fin 2 → ℝ ↦ v i + (1 / 10 : ℝ) * (v i) ^ 2)
        (((1 : ℝ) + (1 / 5 : ℝ) * u i) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)) u := fun i ↦ by
    have hp : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt
    have hsq : HasFDerivAt (fun v : Fin 2 → ℝ ↦ (v i) ^ 2)
        ((2 * u i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)) u := by
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u i) (u i) := by
        simpa using hasDerivAt_pow 2 (u i)
      exact h2.comp_hasFDerivAt u hp
    have hsum := hp.add (hsq.const_mul (1 / 10 : ℝ))
    have hlin : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) +
        (1 / 10 : ℝ) • ((2 * u i) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)) =
        ((1 : ℝ) + (1 / 5 : ℝ) * u i) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) := by
      ext x
      change x i + (1 / 10 : ℝ) * ((2 * u i) * x i) = ((1 : ℝ) + (1 / 5 : ℝ) * u i) * x i
      ring
    rwa [hlin] at hsum
  have hpi := hasFDerivAt_pi.mpr hcoord
  have hclm_eq : (ContinuousLinearMap.pi fun i : Fin 2 ↦
        ((1 : ℝ) + (1 / 5 : ℝ) * u i) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)) =
      coordMatrixCLM (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ))
        (Matrix.diagonal (fun i : Fin 2 ↦ (1 : ℝ) + (1 / 5 : ℝ) * u i)) := by
    ext x i
    simp [coordMatrixCLM_apply, Matrix.mulVec_diagonal]
  rwa [hclm_eq] at hpi

/-- **Non-Euclidean (`ℓ^∞`) 2D non-vacuity witness for DEL Newton convergence**:
there exists a genuinely nonlinear smooth discrete Lagrangian `L_d` on `Fin 2 → ℝ` (equipped with
the non-Euclidean `ℓ^∞` norm) jointly satisfying every hypothesis of
`del_newton_quadratic_convergence_normed_matrix` with `u₀ ≠ uStar` and non-constant Jacobian
matrix `P`, yielding quadratic convergence of the Newton iteration to `uStar = 0`. -/
theorem exists_del_newton_witness_linf_fin2 :
    ∃ (L_d : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ)
      (P : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (O : Set (Fin 2 → ℝ)) (uStar u₀ : Fin 2 → ℝ) (θ θBar : ℝ),
      let e := ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ)
      Convex ℝ O ∧
      Metric.closedBall uStar ‖u₀ - uStar‖ ⊆ O ∧
      u₀ ≠ uStar ∧
      P u₀ ≠ P uStar ∧
      discreteELStencil L_d 0 uStar 0 0 0 0 0 = 0 ∧
      (∀ u ∈ O, (P u).det ≠ 0) ∧
      (∀ u ∈ O, HasFDerivAt (fun v ↦ e.symm fun k ↦
        discreteDeriv₁ L_d 0 v 0 (e.symm (Pi.single k 1)))
        (coordMatrixCLM e (P u)) u) ∧
      (∀ x ∈ O, ∀ y ∈ O, ‖coordMatrixCLM e (P x) - coordMatrixCLM e (P y)‖ ≤ θ * ‖x - y‖) ∧
      (∀ x ∈ O, ∀ y ∈ O,
        ‖coordMatrixCLM e (P x)⁻¹ - coordMatrixCLM e (P y)⁻¹‖ ≤ θBar * ‖x - y‖) ∧
      0 < θ ∧ 0 < θBar ∧ 0 < ‖coordMatrixCLM e (P uStar)⁻¹‖ ∧
      ‖u₀ - uStar‖ ≤ min (‖coordMatrixCLM e (P uStar)⁻¹‖ / θBar)
        (1 / (2 * θ * ‖coordMatrixCLM e (P uStar)⁻¹‖)) ∧
      Tendsto (PaperLib.Optimization.newtonIter
        (delNextSliceCoord e L_d 0 0 0 0 0 0) u₀) atTop (𝓝 uStar) := by
  let e := ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ)
  let P : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun u ↦ Matrix.diagonal (fun i : Fin 2 ↦ (1 : ℝ) + (1 / 5 : ℝ) * u i)
  let O : Set (Fin 2 → ℝ) := Metric.closedBall 0 (1 / 2 : ℝ)
  let u₀ : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  have hcoord_le : ∀ (u : Fin 2 → ℝ) (i : Fin 2), |u i| ≤ ‖u‖ := fun u i ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm u i
  have hnorm_u0 : ‖u₀ - 0‖ = 1 / 4 := by
    rw [sub_zero]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      fin_cases i <;> norm_num [u₀]
    · simpa [u₀] using hcoord_le u₀ 0
  have hdiag_lb : ∀ u ∈ O, ∀ i : Fin 2, (9 / 10 : ℝ) ≤ 1 + (1 / 5 : ℝ) * u i := fun u hu i ↦ by
    have h1 : ‖u‖ ≤ 1 / 2 := by simpa [O, Metric.mem_closedBall, dist_zero_right] using hu
    have h2 : |u i| ≤ 1 / 2 := (hcoord_le u i).trans h1
    linarith [(abs_le.mp h2).1]
  have hP_det : ∀ u ∈ O, (P u).det ≠ 0 := fun u hu ↦ by
    simp only [P, Matrix.det_diagonal, Fin.prod_univ_two]
    have h0 : (0 : ℝ) < 1 + (1 / 5 : ℝ) * u 0 := by linarith [hdiag_lb u hu 0]
    have h1 : (0 : ℝ) < 1 + (1 / 5 : ℝ) * u 1 := by linarith [hdiag_lb u hu 1]
    exact mul_ne_zero h0.ne' h1.ne'
  have hP_inv_eq : ∀ u ∈ O, (P u)⁻¹ =
      Matrix.diagonal (fun i : Fin 2 ↦ (1 + (1 / 5 : ℝ) * u i)⁻¹) := fun u hu ↦ by
    have hmul : P u * Matrix.diagonal (fun i : Fin 2 ↦ (1 + (1 / 5 : ℝ) * u i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hpos : (0 : ℝ) < 1 + (1 / 5 : ℝ) * u i := by linarith [hdiag_lb u hu i]
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact mul_inv_cancel₀ hpos.ne'
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hdet : IsUnit (P u).det := isUnit_iff_ne_zero.mpr (hP_det u hu)
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun i : Fin 2 ↦ (1 + (1 / 5 : ℝ) * u i)⁻¹)
    calc (P u)⁻¹ = (P u)⁻¹ * (P u * D) := by rw [hmul, Matrix.mul_one]
      _ = D := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hdiag_norm_le : ∀ (f g : Fin 2 → ℝ) (c : ℝ), 0 ≤ c →
      (∀ i : Fin 2, |f i - g i| ≤ c) →
      ‖coordMatrixCLM e (Matrix.diagonal f) - coordMatrixCLM e (Matrix.diagonal g)‖ ≤ c := by
    intro f g c hc hbd
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg v))).mpr fun i ↦ ?_
    simp only [sub_apply, Pi.sub_apply, coordMatrixCLM_apply, e,
      ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply, Matrix.mulVec_diagonal]
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    exact mul_le_mul (hbd i) (hcoord_le v i) (abs_nonneg _) hc
  have hP_lip : ∀ x ∈ O, ∀ y ∈ O,
      ‖coordMatrixCLM e (P x) - coordMatrixCLM e (P y)‖ ≤ (1 / 5 : ℝ) * ‖x - y‖ :=
    fun x _ y _ ↦ by
      refine hdiag_norm_le _ _ ((1 / 5 : ℝ) * ‖x - y‖) (by positivity) fun i ↦ ?_
      rw [show (1 + (1 / 5 : ℝ) * x i) - (1 + (1 / 5 : ℝ) * y i) = (1 / 5 : ℝ) * (x i - y i)
        by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
      exact mul_le_mul_of_nonneg_left (by simpa using hcoord_le (x - y) i) (by norm_num)
  have hPInv_lip : ∀ x ∈ O, ∀ y ∈ O,
      ‖coordMatrixCLM e (P x)⁻¹ - coordMatrixCLM e (P y)⁻¹‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
    fun x hx y hy ↦ by
      rw [hP_inv_eq x hx, hP_inv_eq y hy]
      refine hdiag_norm_le _ _ ((1 / 2 : ℝ) * ‖x - y‖) (by positivity) fun i ↦ ?_
      set ax : ℝ := 1 + (1 / 5 : ℝ) * x i
      set ay : ℝ := 1 + (1 / 5 : ℝ) * y i
      have hx_lb : (9 / 10 : ℝ) ≤ ax := hdiag_lb x hx i
      have hy_lb : (9 / 10 : ℝ) ≤ ay := hdiag_lb y hy i
      have hx_pos : (0 : ℝ) < ax := by linarith
      have hy_pos : (0 : ℝ) < ay := by linarith
      have hprod : (81 / 100 : ℝ) ≤ ax * ay := by nlinarith
      have hdiff : ax⁻¹ - ay⁻¹ = ((1 / 5 : ℝ) * (y i - x i)) / (ax * ay) := by
        rw [inv_sub_inv hx_pos.ne' hy_pos.ne']; congr 1; dsimp [ax, ay]; ring
      rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5),
        abs_sub_comm, abs_of_pos (mul_pos hx_pos hy_pos)]
      have hle : (1 / 5 : ℝ) * |x i - y i| / (ax * ay) ≤
          (1 / 5 : ℝ) * |x i - y i| / (81 / 100 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hprod
      have hc : |x i - y i| ≤ ‖x - y‖ := by simpa using hcoord_le (x - y) i
      calc (1 / 5 : ℝ) * |x i - y i| / (ax * ay)
          ≤ (1 / 5 : ℝ) * |x i - y i| / (81 / 100 : ℝ) := hle
        _ = (20 / 81 : ℝ) * |x i - y i| := by ring
        _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by nlinarith [abs_nonneg (x i - y i)]
  have hP0_inv_norm : ‖coordMatrixCLM e (P 0)⁻¹‖ = 1 := by
    have h0mem : (0 : Fin 2 → ℝ) ∈ O := by simp [O]
    rw [hP_inv_eq 0 h0mem]
    have hid : coordMatrixCLM e
        (Matrix.diagonal fun i : Fin 2 ↦ (1 + (1 / 5 : ℝ) * (0 : Fin 2 → ℝ) i)⁻¹) =
        ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
      ext v i
      simp [coordMatrixCLM_apply, e]
    rw [hid, ContinuousLinearMap.norm_id]
  have hball : Metric.closedBall (0 : Fin 2 → ℝ) ‖u₀ - 0‖ ⊆ O := by
    rw [hnorm_u0]; exact Metric.closedBall_subset_closedBall (by norm_num)
  have hinit : ‖u₀ - 0‖ ≤ min (‖coordMatrixCLM e (P 0)⁻¹‖ / (1 / 2 : ℝ))
      (1 / (2 * (1 / 5 : ℝ) * ‖coordMatrixCLM e (P 0)⁻¹‖)) := by
    rw [hnorm_u0, hP0_inv_norm]; norm_num
  have htend := (del_newton_quadratic_convergence_normed_matrix e (convex_closedBall 0 (1 / 2))
    hball witnessLdLinf_stencil_zero hP_det (fun u _ ↦ witnessLdLinf_deriv_diag u) hP_lip
    hPInv_lip (by norm_num) (by norm_num) (by rw [hP0_inv_norm]; norm_num) hinit).2.2.2.2.2
  have hu0_ne : u₀ ≠ 0 := by
    intro h0; have hval : u₀ 0 = 0 := by simp [h0]
    norm_num [u₀] at hval
  have hP_ne : P u₀ ≠ P 0 := by
    intro hEq; have hval := congrFun (congrFun hEq 0) 0; simp [P, u₀] at hval
  exact ⟨witnessLdLinf, P, O, 0, u₀, 1 / 5, 1 / 2, convex_closedBall 0 (1 / 2), hball, hu0_ne,
    hP_ne, witnessLdLinf_stencil_zero, hP_det, fun u _ ↦ witnessLdLinf_deriv_diag u, hP_lip,
    hPInv_lip, by norm_num, by norm_num, by rw [hP0_inv_norm]; norm_num, hinit, htend⟩

/-- Explicit genuinely nonlinear 2D discrete Lagrangian
$L_d(a, b, c) = \langle a, b \rangle + \frac{1}{10} \bigl(a_0 b_0^2 + a_1 b_1^2\bigr)$
on `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def witnessLd2D (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
    EuclideanSpace ℝ (Fin 2)) : ℝ :=
  q.1 0 * q.2.1 0 + q.1 1 * q.2.1 1 +
    (1 / 10 : ℝ) * (q.1 0 * (q.2.1 0) ^ 2 + q.1 1 * (q.2.1 1) ^ 2)

private lemma witnessLd2D_grad1 (a b c : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun x ↦ witnessLd2D (x, b, c)) a =
      WithLp.toLp 2 (fun i : Fin 2 ↦ b i + (1 / 10 : ℝ) * (b i) ^ 2) := by
  let g : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ b i + (1 / 10 : ℝ) * (b i) ^ 2)
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 2), witnessLd2D (x, b, c) = ⟪g, x⟫_ℝ := fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [g, RCLike.inner_apply, conj_trivial, witnessLd2D]
    ring
  have hgrad : HasGradientAt (fun x ↦ witnessLd2D (x, b, c)) g a := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : HasFDerivAt (fun x ↦ ⟪g, x⟫_ℝ) (InnerProductSpace.toDual ℝ _ g) a :=
      (InnerProductSpace.toDual ℝ _ g).hasFDerivAt
    exact hlin.congr_of_eventuallyEq (Eventually.of_forall hinner)
  exact hgrad.gradient

private lemma witnessLd2D_grad2_zero (b c : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ witnessLd2D (0, y, c)) b = 0 := by
  have hzero : (fun y ↦ witnessLd2D (0, y, c)) = fun _ ↦ (0 : ℝ) := by
    ext y; simp [witnessLd2D]
  rw [hzero]; simp

private lemma witnessLd2D_grad3_zero (a b c : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z ↦ witnessLd2D (a, b, z)) c = 0 := by
  have hconst : (fun z ↦ witnessLd2D (a, b, z)) = fun _ ↦ witnessLd2D (a, b, c) := rfl
  rw [hconst]; simp

private lemma witnessLd2D_deriv_diag (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun v ↦ gradient (fun a ↦ witnessLd2D (a, v, 0)) 0)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal (fun i : Fin 2 ↦ (1 : ℝ) + (1 / 5 : ℝ) * u i))) u := by
  have hfun : (fun v ↦ gradient (fun a ↦ witnessLd2D (a, v, 0)) 0) =
      fun v ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ v i + (1 / 10 : ℝ) * (v i) ^ 2) := by
    ext v i; simp [witnessLd2D_grad1]
  rw [hfun]
  have hcoord : ∀ i : Fin 2,
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i + (1 / 10 : ℝ) * (v i) ^ 2)
        (((1 : ℝ) + (1 / 5 : ℝ) * u i) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) u := fun i ↦ by
    have hp : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hsq : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v i) ^ 2)
        ((2 * u i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) u := by
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u i) (u i) := by
        simpa using hasDerivAt_pow 2 (u i)
      exact h2.comp_hasFDerivAt u hp
    have hsum := hp.add (hsq.const_mul (1 / 10 : ℝ))
    have hlin : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (1 / 10 : ℝ) • ((2 * u i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) =
        ((1 : ℝ) + (1 / 5 : ℝ) * u i) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      ext x
      change (EuclideanSpace.proj (𝕜 := ℝ) i) x +
          (1 / 10 : ℝ) * ((2 * u i) * (EuclideanSpace.proj (𝕜 := ℝ) i) x) =
        ((1 : ℝ) + (1 / 5 : ℝ) * u i) * (EuclideanSpace.proj (𝕜 := ℝ) i) x
      ring
    rwa [hlin] at hsum
  have hpi : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ fun i : Fin 2 ↦ v i + (1 / 10 : ℝ) * (v i) ^ 2)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        ((1 : ℝ) + (1 / 5 : ℝ) * u i) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) u :=
    hasFDerivAt_pi.mpr hcoord
  let toLpCLM : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv
  have htoLp := toLpCLM.hasFDerivAt.comp u hpi
  have hclm_eq : toLpCLM.comp (ContinuousLinearMap.pi fun i : Fin 2 ↦
        ((1 : ℝ) + (1 / 5 : ℝ) * u i) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal (fun i : Fin 2 ↦ (1 : ℝ) + (1 / 5 : ℝ) * u i)) := by
    ext x i
    simp [toLpCLM, Matrix.mulVec_diagonal]
  rw [hclm_eq] at htoLp
  exact htoLp

/-- **Euclidean 2D non-vacuity witness for DEL Newton convergence**: there exists a genuinely
nonlinear smooth discrete Lagrangian `L_d` on `EuclideanSpace ℝ (Fin 2)` (whose mixed second
partial derivative is non-constant on `O = closedBall 0 (1/2)`) jointly satisfying every
hypothesis of `del_newton_quadratic_convergence_matrix` with nonzero initial error `u₀ ≠ uStar`,
yielding quadratic convergence of the 2D Newton iteration to `uStar = 0`. -/
theorem exists_del_newton_witness_fin2 :
    ∃ (L_d : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
      (P : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (O : Set (EuclideanSpace ℝ (Fin 2))) (uStar u₀ : EuclideanSpace ℝ (Fin 2)) (θ θBar : ℝ),
      Convex ℝ O ∧
      Metric.closedBall uStar ‖u₀ - uStar‖ ⊆ O ∧
      u₀ ≠ uStar ∧
      P u₀ ≠ P uStar ∧
      delPointGrad L_d 0 uStar 0 0 0 0 0 = 0 ∧
      (∀ u ∈ O, (P u).det ≠ 0) ∧
      (∀ u ∈ O, HasFDerivAt (fun v ↦ gradient (fun a ↦ L_d (a, v, 0)) 0)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (P u)) u) ∧
      (∀ x ∈ O, ∀ y ∈ O, ‖P x - P y‖ ≤ θ * ‖x - y‖) ∧
      (∀ x ∈ O, ∀ y ∈ O, ‖(P x)⁻¹ - (P y)⁻¹‖ ≤ θBar * ‖x - y‖) ∧
      0 ≤ θ ∧ 0 ≤ θBar ∧
      θBar * ‖u₀ - uStar‖ ≤ ‖(P uStar)⁻¹‖ ∧
      2 * θ * ‖(P uStar)⁻¹‖ * ‖u₀ - uStar‖ ≤ 1 ∧
      Tendsto (PaperLib.Optimization.newtonIter
        (delNextSliceMap L_d 0 0 0 0 0 0) u₀) atTop (𝓝 uStar) := by
  let P : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun u ↦ Matrix.diagonal (fun i : Fin 2 ↦ (1 : ℝ) + (1 / 5 : ℝ) * u i)
  let O : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (1 / 2 : ℝ)
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  have hnorm_u0 : ‖u₀ - 0‖ = 1 / 4 := by
    rw [sub_zero, EuclideanSpace.norm_eq]
    simp [u₀, Fin.sum_univ_two]
  have hcoord_le : ∀ (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), |u i| ≤ ‖u‖ := fun u i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hdiag_lb : ∀ u ∈ O, ∀ i : Fin 2, (9 / 10 : ℝ) ≤ 1 + (1 / 5 : ℝ) * u i := fun u hu i ↦ by
    have h1 : ‖u‖ ≤ 1 / 2 := by simpa [O, Metric.mem_closedBall, dist_zero_right] using hu
    have h2 : |u i| ≤ 1 / 2 := (hcoord_le u i).trans h1
    linarith [(abs_le.mp h2).1]
  have hP_det : ∀ u ∈ O, (P u).det ≠ 0 := fun u hu ↦ by
    simp only [P, Matrix.det_diagonal, Fin.prod_univ_two]
    have h0 : (0 : ℝ) < 1 + (1 / 5 : ℝ) * u 0 := by linarith [hdiag_lb u hu 0]
    have h1 : (0 : ℝ) < 1 + (1 / 5 : ℝ) * u 1 := by linarith [hdiag_lb u hu 1]
    exact mul_ne_zero h0.ne' h1.ne'
  have hP_inv_eq : ∀ u ∈ O, (P u)⁻¹ =
      Matrix.diagonal (fun i : Fin 2 ↦ (1 + (1 / 5 : ℝ) * u i)⁻¹) := fun u hu ↦ by
    have hmul : P u * Matrix.diagonal (fun i : Fin 2 ↦ (1 + (1 / 5 : ℝ) * u i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hpos : (0 : ℝ) < 1 + (1 / 5 : ℝ) * u i := by linarith [hdiag_lb u hu i]
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact mul_inv_cancel₀ hpos.ne'
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hdet : IsUnit (P u).det := isUnit_iff_ne_zero.mpr (hP_det u hu)
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun i : Fin 2 ↦ (1 + (1 / 5 : ℝ) * u i)⁻¹)
    calc (P u)⁻¹ = (P u)⁻¹ * (P u * D) := by rw [hmul, Matrix.mul_one]
      _ = D := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hP_lip : ∀ x ∈ O, ∀ y ∈ O, ‖P x - P y‖ ≤ (1 / 5 : ℝ) * ‖x - y‖ := fun x _ y _ ↦ by
    have hsub : P x - P y = Matrix.diagonal (fun i : Fin 2 ↦ (1 / 5 : ℝ) * (x i - y i)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [P, Matrix.diagonal_apply_eq]; ring
      · simp [P, Matrix.diagonal_apply_ne _ hij]
    rw [hsub, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
    exact mul_le_mul_of_nonneg_left (by simpa using hcoord_le (x - y) i) (by norm_num)
  have hPInv_lip : ∀ x ∈ O, ∀ y ∈ O, ‖(P x)⁻¹ - (P y)⁻¹‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
    fun x hx y hy ↦ by
      rw [hP_inv_eq x hx, hP_inv_eq y hy]
      have hsub : Matrix.diagonal (fun i : Fin 2 ↦ (1 + (1 / 5 : ℝ) * x i)⁻¹) -
          Matrix.diagonal (fun i : Fin 2 ↦ (1 + (1 / 5 : ℝ) * y i)⁻¹) =
          Matrix.diagonal (fun i : Fin 2 ↦
            (1 + (1 / 5 : ℝ) * x i)⁻¹ - (1 + (1 / 5 : ℝ) * y i)⁻¹) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Matrix.diagonal_apply_eq]
        · simp [Matrix.diagonal_apply_ne _ hij]
      rw [hsub, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      set ax : ℝ := 1 + (1 / 5 : ℝ) * x i
      set ay : ℝ := 1 + (1 / 5 : ℝ) * y i
      have hx_lb : (9 / 10 : ℝ) ≤ ax := hdiag_lb x hx i
      have hy_lb : (9 / 10 : ℝ) ≤ ay := hdiag_lb y hy i
      have hx_pos : (0 : ℝ) < ax := by linarith
      have hy_pos : (0 : ℝ) < ay := by linarith
      have hprod : (81 / 100 : ℝ) ≤ ax * ay := by nlinarith
      have hdiff : ax⁻¹ - ay⁻¹ = ((1 / 5 : ℝ) * (y i - x i)) / (ax * ay) := by
        rw [inv_sub_inv hx_pos.ne' hy_pos.ne']
        congr 1
        dsimp [ax, ay]
        ring
      rw [Real.norm_eq_abs, hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5),
        abs_sub_comm, abs_of_pos (mul_pos hx_pos hy_pos)]
      have hle : (1 / 5 : ℝ) * |x i - y i| / (ax * ay) ≤
          (1 / 5 : ℝ) * |x i - y i| / (81 / 100 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hprod
      have hc : |x i - y i| ≤ ‖x - y‖ := by simpa using hcoord_le (x - y) i
      calc (1 / 5 : ℝ) * |x i - y i| / (ax * ay)
          ≤ (1 / 5 : ℝ) * |x i - y i| / (81 / 100 : ℝ) := hle
        _ = (20 / 81 : ℝ) * |x i - y i| := by ring
        _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by nlinarith [abs_nonneg (x i - y i)]
  have hP0_inv_norm : ‖(P 0)⁻¹‖ = 1 := by
    have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ O := by simp [O]
    rw [hP_inv_eq 0 h0mem]
    have hdiag1 : Matrix.diagonal
        (fun i : Fin 2 ↦ (1 + (1 / 5 : ℝ) * (0 : EuclideanSpace ℝ (Fin 2)) i)⁻¹) =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag1, Matrix.l2_opNorm_diagonal]
    exact norm_one (α := Fin 2 → ℝ)
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖u₀ - 0‖ ⊆ O := by
    rw [hnorm_u0]
    exact Metric.closedBall_subset_closedBall (by norm_num)
  have hDEL : delPointGrad witnessLd2D 0 0 0 0 0 0 0 = 0 := by
    rw [delPointGrad_def, witnessLd2D_grad1, witnessLd2D_grad2_zero, witnessLd2D_grad3_zero]
    ext i; simp
  have hinit₁ : (1 / 2 : ℝ) * ‖u₀ - 0‖ ≤ ‖(P 0)⁻¹‖ := by
    rw [hnorm_u0, hP0_inv_norm]; norm_num
  have hinit₂ : 2 * (1 / 5 : ℝ) * ‖(P 0)⁻¹‖ * ‖u₀ - 0‖ ≤ 1 := by
    rw [hnorm_u0, hP0_inv_norm]; norm_num
  have htend := (del_newton_quadratic_convergence_matrix (convex_closedBall 0 (1 / 2)) hball hDEL
    hP_det (fun u _ ↦ witnessLd2D_deriv_diag u) hP_lip hPInv_lip
    (by norm_num) (by norm_num) hinit₁ hinit₂).2.2.2.2.2
  have hu0_ne : u₀ ≠ 0 := by
    intro h0
    have hval : u₀ 0 = 0 := by simp [h0]
    norm_num [u₀] at hval
  have hP_ne : P u₀ ≠ P 0 := by
    intro hEq
    have hval := congrFun (congrFun hEq 0) 0
    simp [P, u₀] at hval
  exact ⟨witnessLd2D, P, O, 0, u₀, 1 / 5, 1 / 2, convex_closedBall 0 (1 / 2), hball, hu0_ne,
    hP_ne, hDEL, hP_det, fun u _ ↦ witnessLd2D_deriv_diag u, hP_lip, hPInv_lip,
    by norm_num, by norm_num, hinit₁, hinit₂, htend⟩

end NonVacuityWitness

end Papers.arxiv_2302_08232
