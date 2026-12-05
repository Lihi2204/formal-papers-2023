module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justino Sánchez, "Existence of solutions
   for a $k$-Hessian equation and its connection with self-similar solutions", arXiv:2305.19364,
   https://arxiv.org/abs/2305.19364v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianRadial
public import Papers.arxiv_2305_19364.SelfSimilarReductions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Radial $k$-Hessian Profile ODE and Radial-to-Euclidean Lifting

Classical local and global radial solutions of the governing ODE
$c_{n,k} r^{1-n} (r^{n-k} (v')^k)' + \alpha v + \beta r v' = 0$ with $v(0) = a$, $v'(0) = 0$,
together with the exact radial $k$-Hessian identity
away from the origin and $C^2(\mathbb{R}^n)$ radial lifting theorems across $r = 0$.

## Main declarations

* `Papers.arxiv_2305_19364.IsRadialProfileODESolution`,
  `Papers.arxiv_2305_19364.IsGlobalRadialProfileSolution`: local on $[0, R_0)$ and global on
  $[0, \infty)$ classical positive radial ODE solutions.
* `Papers.arxiv_2305_19364.deriv_radial_flux_eq`,
  `Papers.arxiv_2305_19364.radial_kHessian_expanded`: product-chain expansion of
  $(r^{n-k} (v')^k)'$ and expanded second-order radial $k$-Hessian operator.
* `Papers.arxiv_2305_19364.gradient_radial_ne_zero`,
  `Papers.arxiv_2305_19364.euclidHessian_radial_ne_zero`,
  `Papers.arxiv_2305_19364.kHessianOp_radial_ne_zero`: exact radial gradient, Hessian matrix,
  and $k$-Hessian formulas for $x \mapsto v(\|x\|)$ on $\mathbb{R}^n \setminus \{0\}$.
* `Papers.arxiv_2305_19364.contDiff_and_kHessianOp_comp_norm_sq_zero`,
  `Papers.arxiv_2305_19364.contDiffOn_ball_radial_of_limit_zero`,
  `Papers.arxiv_2305_19364.contDiff_radial_of_limit_zero`,
  `Papers.arxiv_2305_19364.IsRadialProfileODESolution.lift_to_ball`,
  `Papers.arxiv_2305_19364.IsGlobalRadialProfileSolution.toIsProfilePDESolution`,
  `Papers.arxiv_2305_19364.IsProfilePDESolution.toIsGlobalRadialProfileSolution`: $C^2$ radial
  extension across the origin and equivalence between the radial ODE and the radial profile PDE.

## Source correspondence

* Section 1 (`k-Hessian_similarity_solutions.tex`, lines 154–166): ,
  .

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset InnerProductSpace Matrix Metric Set
open scoped Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2305_19364

/-- Classical positive solution of the radial $k$-Hessian profile ODE
$c_{n,k} r^{1 - n} (r^{n - k} (v')^k)' + \alpha v + \beta r v' = 0$ on $[0, R_0)$ with initial
conditions $v(0) = a$, $v'(0) = 0$. -/
def IsRadialProfileODESolution (n k : ℕ) (α β a R₀ : ℝ) (v : ℝ → ℝ) : Prop :=
  0 < R₀ ∧
    ContinuousOn v (Set.Ico 0 R₀) ∧
    ContDiffOn ℝ 2 v (Set.Ioo 0 R₀) ∧
    v 0 = a ∧
    HasDerivWithinAt v 0 (Set.Ici 0) 0 ∧
    (∀ r ∈ Set.Ico 0 R₀, 0 < v r) ∧
    ∀ r ∈ Set.Ioo 0 R₀,
      hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
          deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r +
        α * v r + β * r * deriv v r = 0

/-- Definitional unfolding of `IsRadialProfileODESolution`. -/
@[grind =]
theorem isRadialProfileODESolution_iff (n k : ℕ) (α β a R₀ : ℝ) (v : ℝ → ℝ) :
    IsRadialProfileODESolution n k α β a R₀ v ↔
      0 < R₀ ∧
        ContinuousOn v (Set.Ico 0 R₀) ∧
        ContDiffOn ℝ 2 v (Set.Ioo 0 R₀) ∧
        v 0 = a ∧
        HasDerivWithinAt v 0 (Set.Ici 0) 0 ∧
        (∀ r ∈ Set.Ico 0 R₀, 0 < v r) ∧
        ∀ r ∈ Set.Ioo 0 R₀,
          hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
              deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r +
            α * v r + β * r * deriv v r = 0 :=
  Iff.rfl

/-- Classical global positive solution of the radial $k$-Hessian profile ODE on $[0, \infty)$ with
initial conditions $v(0) = a$, $v'(0) = 0$. -/
def IsGlobalRadialProfileSolution (n k : ℕ) (α β a : ℝ) (v : ℝ → ℝ) : Prop :=
  ContinuousOn v (Set.Ici 0) ∧
    ContDiffOn ℝ 2 v (Set.Ioi 0) ∧
    v 0 = a ∧
    HasDerivWithinAt v 0 (Set.Ici 0) 0 ∧
    (∀ r ∈ Set.Ici 0, 0 < v r) ∧
    ∀ r ∈ Set.Ioi 0,
      hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
          deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r +
        α * v r + β * r * deriv v r = 0

/-- Definitional unfolding of `IsGlobalRadialProfileSolution`. -/
@[grind =]
theorem isGlobalRadialProfileSolution_iff (n k : ℕ) (α β a : ℝ) (v : ℝ → ℝ) :
    IsGlobalRadialProfileSolution n k α β a v ↔
      ContinuousOn v (Set.Ici 0) ∧
        ContDiffOn ℝ 2 v (Set.Ioi 0) ∧
        v 0 = a ∧
        HasDerivWithinAt v 0 (Set.Ici 0) 0 ∧
        (∀ r ∈ Set.Ici 0, 0 < v r) ∧
        ∀ r ∈ Set.Ioi 0,
          hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
              deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r +
            α * v r + β * r * deriv v r = 0 :=
  Iff.rfl

/-- Every global radial profile solution on $[0, \infty)$ restricts to a local radial profile
solution on $[0, R_0)$ for every $R_0 > 0$. -/
theorem IsGlobalRadialProfileSolution.restrict {n k : ℕ} {α β a : ℝ} {v : ℝ → ℝ}
    (hv : IsGlobalRadialProfileSolution n k α β a v) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    IsRadialProfileODESolution n k α β a R₀ v :=
  ⟨hR₀,
    hv.1.mono (fun _ hr ↦ hr.1),
    hv.2.1.mono (fun _ hr ↦ hr.1),
    hv.2.2.1,
    hv.2.2.2.1,
    fun r hr ↦ hv.2.2.2.2.1 r hr.1,
    fun r hr ↦ hv.2.2.2.2.2 r hr.1⟩

/-- Product-chain expansion of $(r^{n - k} (v'(r))^k)'$ for $1 \le k \le n$ and $v$ of class $C^2$
at $r > 0$. -/
theorem deriv_radial_flux_eq {n k : ℕ} {v : ℝ → ℝ} {r : ℝ}
    (hv : ContDiffAt ℝ 2 v r) :
    deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r =
      ((n - k : ℕ) : ℝ) * r ^ (n - k - 1) * (deriv v r) ^ k +
        (k : ℝ) * r ^ (n - k) * (deriv v r) ^ (k - 1) * deriv (deriv v) r := by
  have hdv_cd : ContDiffAt ℝ 1 (deriv v) r :=
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hdv : HasDerivAt (deriv v) (deriv (deriv v) r) r :=
    (hdv_cd.differentiableAt one_ne_zero).hasDerivAt
  have hd_pow1 : HasDerivAt (fun s : ℝ ↦ s ^ (n - k))
      (((n - k : ℕ) : ℝ) * r ^ (n - k - 1)) r := by
    simpa using hasDerivAt_pow (n - k) r
  have hd_pow2 : HasDerivAt (fun s : ℝ ↦ (deriv v s) ^ k)
      ((k : ℝ) * (deriv v r) ^ (k - 1) * deriv (deriv v) r) r :=
    ((hasDerivAt_pow k (deriv v r)).comp r hdv).congr_deriv (by ring)
  rw [(hd_pow1.fun_mul hd_pow2).deriv]
  ring

/-- Expanded second-order form of the radial $k$-Hessian differential operator for $1 \le k \le n$
and $r > 0$:
$c_{n,k} r^{1 - n} (r^{n - k} (v')^k)' = c_{n,k} \bigl(k (v'(r)/r)^{k - 1} v''(r) +
(n - k) (v'(r)/r)^k\bigr)$. -/
theorem radial_kHessian_expanded {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {v : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hv : ContDiffAt ℝ 2 v r) :
    hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
        deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) r =
      hessianRadialConst n k *
        ((k : ℝ) * (deriv v r / r) ^ (k - 1) * deriv (deriv v) r +
          ((n - k : ℕ) : ℝ) * (deriv v r / r) ^ k) := by
  rw [deriv_radial_flux_eq hv, div_pow, div_pow]
  have hr_ne : r ≠ 0 := hr.ne'
  by_cases hnk : n = k
  · subst hnk
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, pow_zero, mul_one]
    field_simp [pow_ne_zero (n - 1) hr_ne]
    ring
  · have hr1 : r ^ (n - 1) = r ^ (n - k - 1) * r ^ k := by rw [← pow_add]; congr 1; omega
    have hr2 : r ^ (n - 1) = r ^ (n - k) * r ^ (k - 1) := by rw [← pow_add]; congr 1; omega
    have hterm1 : (r ^ (n - 1))⁻¹ * (((n - k : ℕ) : ℝ) * r ^ (n - k - 1) * (deriv v r) ^ k) =
        ((n - k : ℕ) : ℝ) * ((deriv v r) ^ k / r ^ k) := by
      rw [hr1]; field_simp [pow_ne_zero (n - k - 1) hr_ne, pow_ne_zero k hr_ne]
    have hterm2 : (r ^ (n - 1))⁻¹ *
        ((k : ℝ) * r ^ (n - k) * (deriv v r) ^ (k - 1) * deriv (deriv v) r) =
        (k : ℝ) * ((deriv v r) ^ (k - 1) / r ^ (k - 1)) * deriv (deriv v) r := by
      rw [hr2]; field_simp [pow_ne_zero (n - k) hr_ne, pow_ne_zero (k - 1) hr_ne]
    calc hessianRadialConst n k * (r ^ (n - 1))⁻¹ *
          (((n - k : ℕ) : ℝ) * r ^ (n - k - 1) * (deriv v r) ^ k +
            (k : ℝ) * r ^ (n - k) * (deriv v r) ^ (k - 1) * deriv (deriv v) r)
        = hessianRadialConst n k *
            ((r ^ (n - 1))⁻¹ * (((n - k : ℕ) : ℝ) * r ^ (n - k - 1) * (deriv v r) ^ k) +
              (r ^ (n - 1))⁻¹ *
                ((k : ℝ) * r ^ (n - k) * (deriv v r) ^ (k - 1) * deriv (deriv v) r)) := by ring
      _ = hessianRadialConst n k *
            ((k : ℝ) * ((deriv v r) ^ (k - 1) / r ^ (k - 1)) * deriv (deriv v) r +
              ((n - k : ℕ) : ℝ) * ((deriv v r) ^ k / r ^ k)) := by
          rw [hterm1, hterm2]; ring

/-- Fréchet derivative of the Euclidean norm at $x \ne 0$. -/
private lemma hasFDerivAt_norm_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using hasStrictFDerivAt_norm_sq x |>.hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_pos hr_pos 2).ne'
  have hcomp := hsqrt.comp_hasFDerivAt x hsq
  rw [Real.sqrt_sq hr_pos.le] at hcomp
  have hL : (1 / (2 * ‖x‖)) • ((2 : ℝ) • innerSL ℝ x) = ‖x‖⁻¹ • innerSL ℝ x := by
    ext w
    change (1 / (2 * ‖x‖)) * ((2 : ℝ) * inner ℝ x w) = ‖x‖⁻¹ * inner ℝ x w
    field_simp [hr_pos.ne']
  have heq_fun : (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) = fun y ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [heq_fun, hL] at hcomp
  exact hcomp

/-- Gradient and radial directional derivative of $y \mapsto v(\|y\|)$ away from the origin. -/
theorem gradient_radial_ne_zero {n : ℕ} {v : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hv : DifferentiableAt ℝ v ‖x‖) :
    gradient (fun y ↦ v ‖y‖) x = (deriv v ‖x‖ / ‖x‖) • x ∧
      inner ℝ x (gradient (fun y ↦ v ‖y‖) x) = ‖x‖ * deriv v ‖x‖ := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ v ‖y‖)
      ((deriv v ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
    have h1 := hv.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_norm_ne_zero hx)
    have hL : deriv v ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x) =
        (deriv v ‖x‖ / ‖x‖) • innerSL ℝ x := by
      ext w
      change deriv v ‖x‖ * (‖x‖⁻¹ * inner ℝ x w) = (deriv v ‖x‖ / ‖x‖) * inner ℝ x w
      rw [div_eq_mul_inv, mul_assoc]
    exact hL ▸ h1
  have hgrad : gradient (fun y ↦ v ‖y‖) x = (deriv v ‖x‖ / ‖x‖) • x := by
    have hg : HasGradientAt (fun y ↦ v ‖y‖) ((deriv v ‖x‖ / ‖x‖) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hdual : toDual ℝ (EuclideanSpace ℝ (Fin n)) ((deriv v ‖x‖ / ‖x‖) • x) =
          (deriv v ‖x‖ / ‖x‖) • innerSL ℝ x := by
        ext w; simp [innerSL_apply_apply]
      rwa [hdual]
    exact hg.gradient
  refine ⟨hgrad, ?_⟩
  rw [hgrad, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hr_pos.ne']

/-- Explicit Hessian matrix of a radially symmetric function $y \mapsto v(\|y\|)$ at any $x \ne 0$
when $v$ is $C^2$ at $r = \|x\|$:
$D^2(v \circ \|\cdot\|)(x) = \frac{v'(r)}{r} I +
\frac{v''(r) - v'(r)/r}{r^2} x x^\top$. -/
theorem euclidHessian_radial_ne_zero {n : ℕ} {v : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hv : ContDiffAt ℝ 2 v ‖x‖) :
    TauCeti.PDE.euclidHessian (fun y ↦ v ‖y‖) x =
      (deriv v ‖x‖ / ‖x‖) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        ((deriv (deriv v) ‖x‖ - deriv v ‖x‖ / ‖x‖) / ‖x‖ ^ 2) •
          Matrix.vecMulVec x.ofLp x.ofLp := by
  set r : ℝ := ‖x‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hx
  have hsq_pos : 0 < r ^ 2 := pow_pos hr_pos 2
  let g : ℝ → ℝ := fun s ↦ v (Real.sqrt s)
  have hsqrt_cd : ContDiffAt ℝ 2 Real.sqrt (r ^ 2) := by
    have heq : Real.sqrt =ᶠ[𝓝 (r ^ 2)] fun s : ℝ ↦ s ^ ((1 : ℝ) / 2) :=
      Filter.mem_of_superset (Ioi_mem_nhds hsq_pos) fun s _ ↦ Real.sqrt_eq_rpow s
    exact (Real.contDiffAt_rpow_const_of_ne hsq_pos.ne').congr_of_eventuallyEq heq
  have hg_cd : ContDiffAt ℝ 2 g (r ^ 2) := by
    have hv_at : ContDiffAt ℝ 2 v (Real.sqrt (r ^ 2)) := by rwa [Real.sqrt_sq hr_pos.le]
    exact hv_at.comp (r ^ 2) hsqrt_cd
  have hev_g1 : deriv g =ᶠ[𝓝 (r ^ 2)] fun s ↦ deriv v (Real.sqrt s) / (2 * Real.sqrt s) := by
    have hev_v : ∀ᶠ s in 𝓝 (r ^ 2), ContDiffAt ℝ 2 v (Real.sqrt s) := by
      have hcont_s : ContinuousAt Real.sqrt (r ^ 2) := Real.continuous_sqrt.continuousAt
      have hv_sq : ContDiffAt ℝ 2 v (Real.sqrt (r ^ 2)) := by rwa [Real.sqrt_sq hr_pos.le]
      exact hcont_s.eventually (hv_sq.eventually (by norm_num))
    filter_upwards [hev_v, Ioi_mem_nhds hsq_pos] with s hvs hs_pos
    have hd_s : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s :=
      Real.hasDerivAt_sqrt hs_pos.ne'
    have hd_v : HasDerivAt v (deriv v (Real.sqrt s)) (Real.sqrt s) :=
      (hvs.differentiableAt (by norm_num)).hasDerivAt
    change deriv (v ∘ Real.sqrt) s = _
    rw [(hd_v.comp s hd_s).deriv, mul_one_div]
  have hdg1 : deriv g (r ^ 2) = deriv v r / (2 * r) := by
    rw [hev_g1.eq_of_nhds, Real.sqrt_sq hr_pos.le]
  have hdg2 : deriv (deriv g) (r ^ 2) =
      (deriv (deriv v) r - deriv v r / r) / (4 * r ^ 2) := by
    rw [hev_g1.deriv_eq]
    have hdv_cd : ContDiffAt ℝ 1 (deriv v) (Real.sqrt (r ^ 2)) := by
      rw [Real.sqrt_sq hr_pos.le]
      exact (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * r)) (r ^ 2) := by
      simpa [Real.sqrt_sq hr_pos.le] using Real.hasDerivAt_sqrt hsq_pos.ne'
    have hd_dv : HasDerivAt (fun s ↦ deriv v (Real.sqrt s))
        (deriv (deriv v) r * (1 / (2 * r))) (r ^ 2) := by
      have h1 : HasDerivAt (deriv v) (deriv (deriv v) r) (Real.sqrt (r ^ 2)) := by
        simpa [Real.sqrt_sq hr_pos.le] using (hdv_cd.differentiableAt one_ne_zero).hasDerivAt
      exact h1.comp (r ^ 2) hd_sqrt
    have hd_den : HasDerivAt (fun s ↦ 2 * Real.sqrt s) (2 * (1 / (2 * r))) (r ^ 2) :=
      hd_sqrt.const_mul 2
    have hquot := (hd_dv.fun_div hd_den (by rw [Real.sqrt_sq hr_pos.le]; positivity)).deriv
    rw [Real.sqrt_sq hr_pos.le] at hquot
    rw [hquot]
    field_simp [hr_pos.ne']
    ring
  have hcomp := TauCeti.PDE.hessianMatrix_comp_norm_sq (0 : EuclideanSpace ℝ (Fin n)) x
    (by simpa [r] using hg_cd)
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ v ‖y‖) = fun y ↦ g (‖y - 0‖ ^ 2) :=
    funext fun y ↦ by simp [g, Real.sqrt_sq (norm_nonneg y)]
  rw [hfun, hcomp]
  simp only [sub_zero]
  change (2 * deriv g (r ^ 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (4 * deriv (deriv g) (r ^ 2)) • Matrix.vecMulVec x.ofLp x.ofLp = _
  rw [hdg1, hdg2]
  congr 1
  · congr 1; field_simp [hr_pos.ne']
  · congr 1; field_simp [hr_pos.ne']

/-- Exact radial $k$-Hessian identity on $\mathbb{R}^n \setminus \{0\}$ ($1 \le k \le n$):
for $v$ of class $C^2$ at $r = \|x\| > 0$,
$S_k(D^2(v \circ \|\cdot\|))(x) = c_{n,k} r^{1 - n} (r^{n - k} (v'(r))^k)'$. -/
theorem kHessianOp_radial_ne_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {v : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hv : ContDiffAt ℝ 2 v ‖x‖) :
    TauCeti.PDE.kHessianOp k (fun y ↦ v ‖y‖) x =
      hessianRadialConst n k * (‖x‖ ^ (n - 1))⁻¹ *
        deriv (fun s ↦ s ^ (n - k) * (deriv v s) ^ k) ‖x‖ := by
  set r : ℝ := ‖x‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hx
  have hdot : x.ofLp ⬝ᵥ x.ofLp = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [TauCeti.PDE.kHessianOp_def, euclidHessian_radial_ne_zero hx hv,
    TauCeti.PDE.elemSymmMatrix_smul_one_add_vecMulVec hk1 hkn, hdot,
    radial_kHessian_expanded hk1 hkn hr_pos hv]
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hch1 := mul_hessianRadialConst hn1 k
  have hch2 := choose_pred_eq_mul_hessianRadialConst hk1 hkn
  have hcancel : (deriv (deriv v) r - deriv v r / r) / r ^ 2 * r ^ 2 =
      deriv (deriv v) r - deriv v r / r :=
    div_mul_cancel₀ _ (pow_pos hr_pos 2).ne'
  change (deriv v r / r) ^ (k - 1) *
      ((Nat.choose n k : ℝ) * (deriv v r / r) +
        (Nat.choose (n - 1) (k - 1) : ℝ) *
          ((deriv (deriv v) r - deriv v r / r) / r ^ 2) * r ^ 2) =
    hessianRadialConst n k *
      ((k : ℝ) * (deriv v r / r) ^ (k - 1) * deriv (deriv v) r +
        ((n - k : ℕ) : ℝ) * (deriv v r / r) ^ k)
  rw [mul_assoc (Nat.choose (n - 1) (k - 1) : ℝ), hcancel, ← hch1, hch2, Nat.cast_sub hkn]
  have hpow_k : (deriv v r / r) ^ k = (deriv v r / r) ^ (k - 1) * (deriv v r / r) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
  rw [hpow_k]
  ring

/-- Smooth radial lifting via an even square-profile $v(r) = g(r^2)$: if $g \in C^2(\mathbb{R})$,
then $x \mapsto g(\|x\|^2)$ is $C^2(\mathbb{R}^n)$ with Hessian $2 g'(0) I_n$ at $0$ and
$S_k(D^2(g \circ \|\cdot\|^2))(0) = \binom{n}{k} (2 g'(0))^k$. -/
theorem contDiff_and_kHessianOp_comp_norm_sq_zero (n k : ℕ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y‖ ^ 2)) ∧
      TauCeti.PDE.euclidHessian (fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y‖ ^ 2)) 0 =
        (2 * deriv g 0) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      TauCeti.PDE.kHessianOp k (fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y‖ ^ 2)) 0 =
        (Nat.choose n k : ℝ) * (2 * deriv g 0) ^ k := by
  have h := TauCeti.PDE.hessianMatrix_comp_norm_sq
    (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin n))
    (by simpa using hg.contDiffAt)
  have h0 : Matrix.vecMulVec (0 : EuclideanSpace ℝ (Fin n)).ofLp
      (0 : EuclideanSpace ℝ (Fin n)).ofLp = 0 := by
    ext i j; simp [Matrix.vecMulVec_apply]
  have hH : TauCeti.PDE.euclidHessian (fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y‖ ^ 2)) 0 =
      (2 * deriv g 0) • (1 : Matrix (Fin n) (Fin n) ℝ) := by simpa [h0] using h
  refine ⟨hg.comp (contDiff_norm_sq ℝ), hH, ?_⟩
  rw [TauCeti.PDE.kHessianOp_def, hH, elemSymmMatrix_smul,
    TauCeti.PDE.elemSymmMatrix_one_matrix, mul_comm]

/-- $C^2$ radial extension across the origin on an open ball $B(0, R_0)$ ($R_0 > 0$):
if $v$ is continuous on $[0, R_0)$, $C^2$ on $(0, R_0)$, and satisfies
$\lim_{r \to 0^+} v'(r)/r = L$ and $\lim_{r \to 0^+} v''(r) = L$, then $V(x) = v(\|x\|)$ is
$C^2$ on $B(0, R_0)$ with $\nabla V(0) = 0$, $D^2 V(0) = L I_n$, and
$S_k(D^2 V)(0) = \binom{n}{k} L^k$. -/
theorem contDiffOn_ball_radial_of_limit_zero {n : ℕ} {R₀ L : ℝ} (hR₀ : 0 < R₀)
    {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Ico 0 R₀))
    (hv_cd : ContDiffOn ℝ 2 v (Set.Ioo 0 R₀))
    (hlim1 : Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0) (𝓝 L))
    (hlim2 : Tendsto (deriv (deriv v)) (𝓝[>] 0) (𝓝 L)) :
    ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) (Metric.ball 0 R₀) ∧
      gradient (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) 0 = 0 ∧
      TauCeti.PDE.euclidHessian (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) 0 =
        L • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      ∀ k : ℕ, TauCeti.PDE.kHessianOp k (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) 0 =
        (Nat.choose n k : ℝ) * L ^ k := by
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ v ‖x‖
  let q : ℝ → ℝ := fun r ↦ if r = 0 then L else deriv v r / r
  let J : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := innerSL ℝ
  let F₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun x ↦ q ‖x‖ • J x
  have hq_pos : ∀ {r : ℝ}, 0 < r → q r = deriv v r / r := fun hr ↦ ite_eq_right hr.ne'
  have hq_cont_zero : Tendsto q (𝓝[≥] 0) (𝓝 (q 0)) := by
    simp only [q, ↓reduceIte]
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim1 ⊢
    intro ε hε
    rcases hlim1 ε hε with ⟨δ, hδ, hbd⟩
    refine ⟨δ, hδ, fun r hr_nn hr_dist ↦ ?_⟩
    rcases eq_or_lt_of_le hr_nn with rfl | hr_pos
    · simpa using hε
    · simpa [hr_pos.ne'] using hbd hr_pos hr_dist
  have hq_cont : ContinuousOn q (Set.Ico 0 R₀) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · exact hq_cont_zero.mono_left (nhdsWithin_mono 0 fun s hs ↦ hs.1)
    · have hdv_cd : ContDiffAt ℝ 1 (deriv v) r :=
        ((hv_cd.contDiffAt (Ioo_mem_nhds hr_pos hr.2)).fderiv_right (m := 1)
          (by norm_num)).clm_apply contDiffAt_const
      have hcont_at : ContinuousAt (fun s ↦ deriv v s / s) r :=
        hdv_cd.continuousAt.div continuousAt_id hr_pos.ne'
      have hev : q =ᶠ[𝓝 r] fun s ↦ deriv v s / s :=
        Filter.mem_of_superset (Ioi_mem_nhds hr_pos) fun s hs ↦ ite_eq_right hs.ne'
      exact (hcont_at.congr hev.symm).continuousWithinAt
  have hv_diff_Ioo : DifferentiableOn ℝ v (Set.Ioo 0 R₀) := hv_cd.differentiableOn (by norm_num)
  have hv_deriv_zero : Tendsto (fun r ↦ (v r - v 0) / r) (𝓝[>] 0) (𝓝 0) := by
    have hprod : Tendsto (fun r ↦ (deriv v r / r) * r) (𝓝[>] 0) (𝓝 (L * 0)) :=
      hlim1.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at hprod
    have hdv_lim : Tendsto (deriv v) (𝓝[>] 0) (𝓝 0) :=
      hprod.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) ↦
        div_mul_cancel₀ _ hr.ne')
    rw [Metric.tendsto_nhdsWithin_nhds] at hdv_lim ⊢
    intro ε hε
    rcases hdv_lim ε hε with ⟨δ₁, hδ₁, hbd⟩
    refine ⟨min δ₁ R₀, lt_min hδ₁ hR₀, fun r hr_pos hr_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
    have hr_lt_R₀ : r < R₀ := hr_dist.trans_le (min_le_right δ₁ R₀)
    have hr_lt_δ₁ : r < δ₁ := hr_dist.trans_le (min_le_left δ₁ R₀)
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope v hr_pos
      (hv_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hr_lt_R₀⟩)
      (hv_diff_Ioo.mono fun s hs ↦ ⟨hs.1, hs.2.trans hr_lt_R₀⟩)
    rw [sub_zero] at hslope
    rw [Real.dist_eq, sub_zero, ← hslope]
    have hc_dist : dist c 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2.trans hr_lt_δ₁
    simpa [Real.dist_eq] using hbd hc.1 hc_dist
  have hF₁_zero : HasFDerivAt V (F₁ 0) 0 := by
    have hF0 : F₁ 0 = 0 := by simp [F₁]
    rw [hF0, hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hv_deriv_zero
    rcases hv_deriv_zero ε hε with ⟨δ, hδ, hbd⟩
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    simp only [dist_zero_right] at hx ⊢
    by_cases hx0 : x = 0
    · subst hx0; simpa using hε
    · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hd_r : dist ‖x‖ 0 < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      have h1 := hbd hr_pos hd_r
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hr_pos, div_eq_inv_mul] at h1
      simp only [V, norm_zero, sub_zero, zero_apply, Real.norm_eq_abs]
      rwa [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hr_pos.le) (abs_nonneg _))]
  have hF₁_all : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀,
      HasFDerivAt V (F₁ x) x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact hF₁_zero
    · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hr_lt : ‖x‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hv_at : DifferentiableAt ℝ v ‖x‖ :=
        (hv_cd.contDiffAt (Ioo_mem_nhds hr_pos hr_lt)).differentiableAt (by norm_num)
      have h1 := hv_at.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_norm_ne_zero hx0)
      have hL : deriv v ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x) = F₁ x := by
        ext w
        change deriv v ‖x‖ * (‖x‖⁻¹ * inner ℝ x w) = q ‖x‖ * inner ℝ x w
        rw [hq_pos hr_pos, div_eq_mul_inv, mul_assoc]
      exact hL ▸ h1
  let p : ℝ → ℝ := fun r ↦ if r = 0 then 0 else (deriv (deriv v) r - deriv v r / r) / r ^ 2
  let rankOneCLM : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun x ↦ (J x).smulRight (J x)
  let F₂ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun x ↦ q ‖x‖ • J + p ‖x‖ • rankOneCLM x
  have hF₂_zero_eq : F₂ 0 = L • J := by simp [F₂, q, p]
  have hp_r2_lim : Tendsto (fun r ↦ p r * r ^ 2) (𝓝[≥] 0) (𝓝 0) := by
    have hdiff_lim : Tendsto (fun r ↦ deriv (deriv v) r - deriv v r / r) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlim2.sub hlim1
    rw [Metric.tendsto_nhdsWithin_nhds] at hdiff_lim ⊢
    intro ε hε
    rcases hdiff_lim ε hε with ⟨δ, hδ, hbd⟩
    refine ⟨δ, hδ, fun r hr_nn hr_dist ↦ ?_⟩
    rcases eq_or_lt_of_le hr_nn with rfl | hr_pos
    · simpa [p] using hε
    · have hcancel : p r * r ^ 2 = deriv (deriv v) r - deriv v r / r := by
        simp only [p, ite_eq_right hr_pos.ne']
        exact div_mul_cancel₀ _ (pow_pos hr_pos 2).ne'
      rw [hcancel]
      exact hbd hr_pos hr_dist
  have hnorm_tendsto_zero :
      Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) (𝓝 0) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall norm_nonneg⟩
    simpa only [norm_zero] using (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin n)))
  have hF₂_cont_zero : ContinuousWithinAt F₂ (Metric.ball 0 R₀) 0 := by
    have hterm1 : ContinuousWithinAt
        (fun x : EuclideanSpace ℝ (Fin n) ↦ q ‖x‖ • J) (Metric.ball 0 R₀) 0 := by
      have hq0 : ContinuousWithinAt q (Set.Ico 0 R₀) 0 := hq_cont 0 ⟨le_rfl, hR₀⟩
      have hnorm_c : ContinuousWithinAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
          (Metric.ball 0 R₀) 0 := continuous_norm.continuousWithinAt
      have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
          (Metric.ball 0 R₀) (Set.Ico 0 R₀) := fun x hx ↦
        ⟨norm_nonneg x, by simpa [Metric.mem_ball, dist_zero_right] using hx⟩
      have hcomp : ContinuousWithinAt (fun x : EuclideanSpace ℝ (Fin n) ↦ q ‖x‖)
          (Metric.ball 0 R₀) 0 := by
        have hq0' : ContinuousWithinAt q (Set.Ico 0 R₀)
            ((fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) 0) := by simpa using hq0
        exact hq0'.comp hnorm_c hmaps
      exact hcomp.smul continuousWithinAt_const
    have hterm2 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦ p ‖x‖ • rankOneCLM x) 0 := by
      change Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ p ‖x‖ • rankOneCLM x) (𝓝 0)
        (𝓝 (p ‖(0 : EuclideanSpace ℝ (Fin n))‖ • rankOneCLM 0))
      simp only [norm_zero, p, ↓reduceIte, zero_smul]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm_le : ∀ x : EuclideanSpace ℝ (Fin n),
          ‖p ‖x‖ • rankOneCLM x‖ ≤ |p ‖x‖ * ‖x‖ ^ 2| := fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖x‖) fun w ↦ ?_
        simp only [rankOneCLM, J, ContinuousLinearMap.smulRight_apply]
        rw [norm_smul, Real.norm_eq_abs, innerSL_apply_apply]
        calc |inner ℝ x w| * ‖innerSL ℝ x‖
            ≤ (‖x‖ * ‖w‖) * ‖x‖ :=
              mul_le_mul (abs_real_inner_le_norm x w) (innerSL_apply_norm ℝ x).le
                (norm_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg w))
          _ = ‖x‖ ^ 2 * ‖w‖ := by ring
      have hlim_abs : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ |p ‖x‖ * ‖x‖ ^ 2|)
          (𝓝 0) (𝓝 0) := by
        have h1 := (continuous_abs.tendsto (0 : ℝ)).comp (hp_r2_lim.comp hnorm_tendsto_zero)
        simpa [Function.comp_def] using h1
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hlim_abs
    exact hterm1.add hterm2.continuousWithinAt
  have hF₂_cont : ContinuousOn F₂ (Metric.ball 0 R₀) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact hF₂_cont_zero
    · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hr_lt : ‖x‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hdv_cd : ContDiffAt ℝ 1 (deriv v) ‖x‖ :=
        ((hv_cd.contDiffAt (Ioo_mem_nhds hr_pos hr_lt)).fderiv_right (m := 1)
          (by norm_num)).clm_apply contDiffAt_const
      have hddv_cont : ContinuousAt (deriv (deriv v)) ‖x‖ :=
        ((hdv_cd.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
      have hnorm_ca : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
        continuous_norm.continuousAt
      have hq_ca : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ q ‖y‖) x := by
        have h1 : ContinuousAt (fun r ↦ deriv v r / r) ‖x‖ :=
          hdv_cd.continuousAt.div continuousAt_id hr_pos.ne'
        have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ q ‖y‖) =ᶠ[𝓝 x]
            fun y ↦ deriv v ‖y‖ / ‖y‖ :=
          (hnorm_ca.eventually (Ioi_mem_nhds hr_pos)).mono fun y hy ↦ ite_eq_right hy.ne'
        exact (h1.comp hnorm_ca).congr hev.symm
      have hp_ca : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ p ‖y‖) x := by
        have h1 : ContinuousAt (fun r ↦ (deriv (deriv v) r - deriv v r / r) / r ^ 2) ‖x‖ :=
          (hddv_cont.sub (hdv_cd.continuousAt.div continuousAt_id hr_pos.ne')).div
            (continuousAt_id.pow 2) (pow_pos hr_pos 2).ne'
        have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ p ‖y‖) =ᶠ[𝓝 x]
            fun y ↦ (deriv (deriv v) ‖y‖ - deriv v ‖y‖ / ‖y‖) / ‖y‖ ^ 2 :=
          (hnorm_ca.eventually (Ioi_mem_nhds hr_pos)).mono fun y hy ↦ ite_eq_right hy.ne'
        exact (h1.comp hnorm_ca).congr hev.symm
      have hro_cont : Continuous rankOneCLM := by
        have hsmul : Continuous
            (fun pair : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ×
                (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ↦
              pair.1.smulRight pair.2) :=
          (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).continuous₂
        exact hsmul.comp (J.continuous.prodMk J.continuous)
      exact ((hq_ca.smul continuousAt_const).add (hp_ca.smul hro_cont.continuousAt))
        |>.continuousWithinAt
  have hF₁_deriv_zero : HasFDerivAt F₁ (F₂ 0) 0 := by
    have hF10 : F₁ 0 = 0 := by simp [F₁]
    rw [hasFDerivAt_iff_tendsto, hF10, hF₂_zero_eq]
    have hq_diff : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ |q ‖x‖ - L|) (𝓝 0) (𝓝 0) := by
      have hsub0 : Tendsto (fun r ↦ q r - L) (𝓝[≥] 0) (𝓝 0) := by
        have h1 := hq_cont_zero.sub (tendsto_const_nhds (x := L))
        simpa [q] using h1
      have h1 := ((continuous_abs.tendsto (0 : ℝ)).comp hsub0).comp hnorm_tendsto_zero
      simpa [Function.comp_def] using h1
    refine squeeze_zero (fun _ ↦ by positivity) (fun x ↦ ?_) hq_diff
    simp only [sub_zero]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hdiff_eq : F₁ x - (L • J) x = (q ‖x‖ - L) • J x := by
        ext w; simp [F₁, sub_mul]
      rw [hdiff_eq, norm_smul, Real.norm_eq_abs]
      have hJnorm : ‖J x‖ = ‖x‖ := innerSL_apply_norm ℝ x
      rw [hJnorm]
      field_simp [hr_pos.ne']
      exact le_rfl
  have hF₁_deriv_all : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀,
      HasFDerivAt F₁ (F₂ x) x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact hF₁_deriv_zero
    · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hr_lt : ‖x‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hdv_cd : ContDiffAt ℝ 1 (deriv v) ‖x‖ :=
        ((hv_cd.contDiffAt (Ioo_mem_nhds hr_pos hr_lt)).fderiv_right (m := 1)
          (by norm_num)).clm_apply contDiffAt_const
      have hdv_d : HasDerivAt (deriv v) (deriv (deriv v) ‖x‖) ‖x‖ :=
        (hdv_cd.differentiableAt one_ne_zero).hasDerivAt
      have hqr_d : HasDerivAt (fun r ↦ deriv v r / r) (‖x‖ * p ‖x‖) ‖x‖ := by
        have h1 := hdv_d.div (hasDerivAt_id' ‖x‖) hr_pos.ne'
        refine h1.congr_deriv ?_
        simp only [p, ite_eq_right hr_pos.ne']
        field_simp [hr_pos.ne']
      have hqx_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ q ‖y‖)
          (p ‖x‖ • J x) x := by
        have h1 := hqr_d.comp_hasFDerivAt x (hasFDerivAt_norm_ne_zero hx0)
        have hL : (‖x‖ * p ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x) = p ‖x‖ • J x := by
          ext w
          change (‖x‖ * p ‖x‖) * (‖x‖⁻¹ * inner ℝ x w) = p ‖x‖ * inner ℝ x w
          field_simp [hr_pos.ne']
        have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ q ‖y‖) =ᶠ[𝓝 x]
            fun y ↦ deriv v ‖y‖ / ‖y‖ :=
          (continuous_norm.continuousAt.eventually (Ioi_mem_nhds hr_pos)).mono fun y hy ↦
            ite_eq_right hy.ne'
        exact (hL ▸ h1).congr_of_eventuallyEq hev
      have hsmul_d := hqx_d.smul J.hasFDerivAt
      refine hsmul_d.congr_fderiv ?_
      ext y w
      simp [F₂, rankOneCLM, J, mul_assoc]
  have hF₁_cd1 : ContDiffOn ℝ 1 F₁ (Metric.ball 0 R₀) := by
    rw [Metric.isOpen_ball.contDiffOn_iff]
    intro x hx
    rw [contDiffAt_one_iff]
    exact ⟨F₂, Metric.ball 0 R₀, Metric.isOpen_ball.mem_nhds hx, hF₂_cont, hF₁_deriv_all⟩
  have hV_cd2 : ContDiffOn ℝ 2 V (Metric.ball 0 R₀) := by
    rw [Metric.isOpen_ball.contDiffOn_iff]
    intro x hx
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨F₁, ⟨Metric.ball 0 R₀, Metric.isOpen_ball.mem_nhds hx, hF₁_all⟩,
      hF₁_cd1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)⟩
  have hgrad0 : gradient V 0 = 0 := by
    have hg : HasGradientAt V 0 0 := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]
      simpa [F₁] using hF₁_zero
    exact hg.gradient
  have hH0 : TauCeti.PDE.euclidHessian V 0 = L • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    have hev : (fun y ↦ fderiv ℝ V y (EuclideanSpace.single j 1)) =ᶠ[𝓝 0]
        fun y ↦ F₁ y (EuclideanSpace.single j 1) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀))
        fun y hy ↦ congrArg (fun φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
          φ (EuclideanSpace.single j 1)) (hF₁_all y hy).fderiv
    rw [TauCeti.PDE.euclidHessian_apply, hev.fderiv_eq]
    have hd_j : fderiv ℝ (fun y ↦ F₁ y (EuclideanSpace.single j 1)) 0
        (EuclideanSpace.single i 1) =
        F₂ 0 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      have h1 := (hF₁_deriv_zero.clm_apply
        (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) 0)).fderiv
      rw [h1]
      simp
    rw [hd_j, hF₂_zero_eq]
    change L * inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      L * (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [EuclideanSpace.inner_single_left, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, EuclideanSpace.single]
  refine ⟨hV_cd2, hgrad0, hH0, fun k ↦ ?_⟩
  rw [TauCeti.PDE.kHessianOp_def, hH0, elemSymmMatrix_smul,
    TauCeti.PDE.elemSymmMatrix_one_matrix, mul_comm]

/-- Global $C^2(\mathbb{R}^n)$ radial lifting: if $v$ is continuous on $[0, \infty)$, $C^2$ on
$(0, \infty)$, and satisfies $\lim_{r \to 0^+} v'(r)/r = L$ and $\lim_{r \to 0^+} v''(r) = L$,
then $x \mapsto v(\|x\|)$ is $C^2(\mathbb{R}^n)$ with gradient $0$ at $0$, Hessian $L I_n$ at $0$,
and $S_k(D^2(v \circ \|\cdot\|))(0) = \binom{n}{k} L^k$. -/
theorem contDiff_radial_of_limit_zero (n : ℕ) {L : ℝ} {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_cd : ContDiffOn ℝ 2 v (Set.Ioi 0))
    (hlim1 : Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0) (𝓝 L))
    (hlim2 : Tendsto (deriv (deriv v)) (𝓝[>] 0) (𝓝 L)) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) ∧
      gradient (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) 0 = 0 ∧
      TauCeti.PDE.euclidHessian (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) 0 =
        L • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      ∀ k : ℕ, TauCeti.PDE.kHessianOp k (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) 0 =
        (Nat.choose n k : ℝ) * L ^ k := by
  have hball : ∀ R : ℝ, 0 < R →
      ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) (Metric.ball 0 R) :=
    fun R hR ↦ (contDiffOn_ball_radial_of_limit_zero hR
      (hv_cont.mono fun _ hr ↦ hr.1) (hv_cd.mono fun _ hr ↦ hr.1) hlim1 hlim2).1
  have h1 := contDiffOn_ball_radial_of_limit_zero (n := n) zero_lt_one
    (hv_cont.mono fun _ hr ↦ hr.1) (hv_cd.mono fun _ hr ↦ hr.1) hlim1 hlim2
  refine ⟨contDiff_iff_contDiffAt.mpr fun x ↦ ?_, h1.2.1, h1.2.2.1, h1.2.2.2⟩
  exact (hball (‖x‖ + 1) (by positivity)).contDiffAt
    (Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, dist_zero_right]))

/-- Equivalence between radial ODE solutions and classical solutions of the profile PDE on an open
ball $B(0, R_0)$ ($1 \le k \le n$): if $v$ solves `IsRadialProfileODESolution n k α β a R₀ v` and
$v'(r)/r \to L$, $v''(r) \to L$ as $r \to 0^+$, then $V(x) = v(\|x\|)$ is $C^2$ and positive on
$B(0, R_0)$ with $V(0) = a$ and satisfies $S_k(D^2 V) + \alpha V + \beta \langle x, \nabla V
\rangle = 0$ everywhere on $B(0, R_0)$. -/
theorem IsRadialProfileODESolution.lift_to_ball {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β a R₀ L : ℝ} {v : ℝ → ℝ}
    (hv : IsRadialProfileODESolution n k α β a R₀ v)
    (hlim1 : Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0) (𝓝 L))
    (hlim2 : Tendsto (deriv (deriv v)) (𝓝[>] 0) (𝓝 L)) :
    ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) (Metric.ball 0 R₀) ∧
      (fun x : EuclideanSpace ℝ (Fin n) ↦ v ‖x‖) 0 = a ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀, 0 < v ‖x‖) ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀,
        TauCeti.PDE.kHessianOp k (fun y ↦ v ‖y‖) x + α * v ‖x‖ +
          β * inner ℝ x (gradient (fun y ↦ v ‖y‖) x) = 0 := by
  obtain ⟨hR₀, hv_cont, hv_cd, hv0, _, hv_pos, hv_ode⟩ := hv
  obtain ⟨hV_cd, _, _, hSk0⟩ :=
    contDiffOn_ball_radial_of_limit_zero (n := n) hR₀ hv_cont hv_cd hlim1 hlim2
  refine ⟨hV_cd, by simp [hv0], fun x hx ↦ hv_pos ‖x‖ ⟨norm_nonneg x,
    by simpa [Metric.mem_ball, dist_zero_right] using hx⟩, fun x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rw [hSk0 k, norm_zero, hv0, inner_zero_left, mul_zero, add_zero]
    have hn1 : 1 ≤ n := hk1.trans hkn
    have hv_lim : Tendsto v (𝓝[>] 0) (𝓝 a) := by
      have h1 : Tendsto v (𝓝[Set.Ico 0 R₀] 0) (𝓝 a) := by
        rw [← hv0]; exact (hv_cont 0 ⟨le_rfl, hR₀⟩).tendsto
      refine h1.mono_left ?_
      rw [nhdsWithin_le_iff]
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR₀)] with s (hs1 : 0 < s) (hs2 : s < R₀)
      exact ⟨hs1.le, hs2⟩
    have hdv_lim : Tendsto (fun r ↦ β * r * deriv v r) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r ↦ β * r ^ 2 * (deriv v r / r)) (𝓝[>] 0)
          (𝓝 (β * 0 ^ 2 * L)) :=
        ((tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)).mul hlim1)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul] at h1
      refine h1.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
      change β * r ^ 2 * (deriv v r / r) = β * r * deriv v r
      field_simp [hr.ne']
    have hode_lim : Tendsto
        (fun r ↦ hessianRadialConst n k *
            ((k : ℝ) * (deriv v r / r) ^ (k - 1) * deriv (deriv v) r +
              ((n - k : ℕ) : ℝ) * (deriv v r / r) ^ k) +
          α * v r + β * r * deriv v r)
        (𝓝[>] 0)
        (𝓝 (hessianRadialConst n k *
            ((k : ℝ) * L ^ (k - 1) * L + ((n - k : ℕ) : ℝ) * L ^ k) + α * a + 0)) :=
      ((tendsto_const_nhds.mul
        (((tendsto_const_nhds.mul (hlim1.pow (k - 1))).mul hlim2).add
          (tendsto_const_nhds.mul (hlim1.pow k)))).add
        (tendsto_const_nhds.mul hv_lim)).add hdv_lim
    have hev_zero : (fun r ↦ hessianRadialConst n k *
            ((k : ℝ) * (deriv v r / r) ^ (k - 1) * deriv (deriv v) r +
              ((n - k : ℕ) : ℝ) * (deriv v r / r) ^ k) +
          α * v r + β * r * deriv v r) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR₀)] with r hr_pos hr_lt
      have hv_at : ContDiffAt ℝ 2 v r := hv_cd.contDiffAt (Ioo_mem_nhds hr_pos hr_lt)
      rw [← radial_kHessian_expanded hk1 hkn hr_pos hv_at]
      exact hv_ode r ⟨hr_pos, hr_lt⟩
    have hzero_lim : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
    have heq_lim := tendsto_nhds_unique (hode_lim.congr' hev_zero) hzero_lim
    have hLk : L ^ (k - 1) * L = L ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
    have hconst : hessianRadialConst n k *
        ((k : ℝ) * L ^ (k - 1) * L + ((n - k : ℕ) : ℝ) * L ^ k) =
        (Nat.choose n k : ℝ) * L ^ k := by
      rw [mul_assoc (k : ℝ), hLk, ← add_mul, Nat.cast_sub hkn, add_sub_cancel,
        ← mul_assoc, mul_comm (hessianRadialConst n k), mul_hessianRadialConst hn1]
    linarith
  · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hr_lt : ‖x‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hv_at : ContDiffAt ℝ 2 v ‖x‖ := hv_cd.contDiffAt (Ioo_mem_nhds hr_pos hr_lt)
    rw [kHessianOp_radial_ne_zero hk1 hkn hx0 hv_at,
      (gradient_radial_ne_zero hx0 (hv_at.differentiableAt (by norm_num))).2, ← mul_assoc]
    exact hv_ode ‖x‖ ⟨hr_pos, hr_lt⟩

/-- Global radial-to-Euclidean lifting ($1 \le k \le n$): every `IsGlobalRadialProfileSolution`
whose second-order origin limits exist lifts to a classical `IsProfilePDESolution` on
$\mathbb{R}^n$. -/
theorem IsGlobalRadialProfileSolution.toIsProfilePDESolution {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α β a L : ℝ} {v : ℝ → ℝ}
    (hv : IsGlobalRadialProfileSolution n k α β a v)
    (hlim1 : Tendsto (fun r ↦ deriv v r / r) (𝓝[>] 0) (𝓝 L))
    (hlim2 : Tendsto (deriv (deriv v)) (𝓝[>] 0) (𝓝 L)) :
    IsProfilePDESolution n k α β a (fun x ↦ v ‖x‖) := by
  have hcd := (contDiff_radial_of_limit_zero n hv.1 hv.2.1 hlim1 hlim2).1
  rw [isProfilePDESolution_iff]
  refine ⟨hcd, by simp [hv.2.2.1], fun x ↦ hv.2.2.2.2.1 ‖x‖ (norm_nonneg x), fun x ↦ ?_⟩
  exact (hv.restrict (R₀ := ‖x‖ + 1) (by positivity)).lift_to_ball hk1 hkn hlim1 hlim2
    |>.2.2.2 x (by simp [Metric.mem_ball, dist_zero_right])

/-- Converse radial restriction ($1 \le k \le n$): if $v \in C^2(\mathbb{R})$ satisfies $v'(0) = 0$
and $V(x) = v(\|x\|)$ solves `IsProfilePDESolution n k α β a V`, then $v$ solves
`IsGlobalRadialProfileSolution n k α β a v`. -/
theorem IsProfilePDESolution.toIsGlobalRadialProfileSolution {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {α β a : ℝ} {v : ℝ → ℝ}
    (hv_cd : ContDiff ℝ 2 v) (hv0' : deriv v 0 = 0)
    (hV : IsProfilePDESolution n k α β a (fun x ↦ v ‖x‖)) :
    IsGlobalRadialProfileSolution n k α β a v := by
  obtain ⟨_, hV0, hV_pos, hV_eq⟩ := (isProfilePDESolution_iff _ _ _ _ _ _).mp hV
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨hv_cd.continuous.continuousOn, hv_cd.contDiffOn, ?_, ?_, ?_, ?_⟩
  · simpa using hV0
  · have hd := (hv_cd.differentiable (by norm_num) 0).hasDerivAt
    rw [hv0'] at hd
    exact hd.hasDerivWithinAt
  · intro r hr
    have hnorm : ‖r • e₀‖ = r := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
    have hpos : 0 < v ‖r • e₀‖ := hV_pos (r • e₀)
    rwa [hnorm] at hpos
  · intro r (hr : 0 < r)
    have hnorm : ‖r • e₀‖ = r := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    have hne : r • e₀ ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [hnorm, norm_zero] at this
      linarith
    have hpde : TauCeti.PDE.kHessianOp k (fun y ↦ v ‖y‖) (r • e₀) + α * v ‖r • e₀‖ +
        β * inner ℝ (r • e₀) (gradient (fun y ↦ v ‖y‖) (r • e₀)) = 0 := hV_eq (r • e₀)
    have hv_at : ContDiffAt ℝ 2 v ‖r • e₀‖ := hv_cd.contDiffAt
    rw [kHessianOp_radial_ne_zero hk1 hkn hne hv_at,
      (gradient_radial_ne_zero hne (hv_at.differentiableAt (by norm_num))).2,
      hnorm, ← mul_assoc] at hpde
    exact hpde

end Papers.arxiv_2305_19364
end
