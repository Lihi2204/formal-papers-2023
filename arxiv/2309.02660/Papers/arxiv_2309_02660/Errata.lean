module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Jingzhe Wang, Xiaohua Zhou, Yijie
   Mao, "A Bi-level Globalization Strategy for Non-convex Consensus ADMM and ALADIN",
   arXiv:2309.02660v1, https://arxiv.org/abs/2309.02660. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2309_02660.LowerLevelLyapunov
public import Papers.arxiv_2309_02660.LowerLevelMerit

import Papers.arxiv_2309_02660.GlobalConvergence
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Bi-level Consensus ADMM and ALADIN: Errata Counterexamples and Non-Vacuity

Concrete Lean 4 counterexamples and intended-domain non-vacuity certificates for
Xu Du, Jingzhe Wang, Xiaohua Zhou, and Yijie Mao, *"A Bi-level Globalization Strategy for
Non-convex Consensus ADMM and ALADIN"* (`arXiv:2309.02660v1`):

1. **Theorem 3 counterexample when $\beta > 0$
   (`erratum_lyapunov_increases_of_pos_beta`)**: even with exact proximal local minimization
   and $\lambda = 0$, the consensus proximal weight $\beta = 5 > 0$ violates
   $\sum_i \lambda_i^+ = 0$ in Appendix E (Eq. (47)), causing $\mathcal{L}(y, \lambda)$
   to strictly increase from $1$ to $149/81$.
2. **Theorem 3 counterexample for Algorithm 1's linearized local step
   (`erratum_lyapunov_increases_of_linearized_step`)**: even at $\beta = 0$, the linearized local
   step Eq. (12) (`localStepCaladin`) overshoots when $\gamma = 3 > 1 = B_0$,
   causing $\mathcal{L}(y, \lambda)$ to strictly increase from $1$ to $49$.
3. **Theorem 3 counterexample when $\sum_i \lambda_i \neq 0$
   (`erratum_lyapunov_increases_of_nonzero_dual_sum`)**: even at $\beta = 0$ with exact proximal
   local minimization and strongly convex $F_0^z$, an unbalanced initial dual $\lambda_0 = -20$
   causes $\mathcal{L}(y, \lambda)$ to strictly increase from $40$ to $6480/121$.
4. **Theorem 2 strict-inequality counterexample at consensus
   (`erratum_theorem_decrease2_at_consensus`)**: when $x_i^+ = y^+ = 0$ so $\Delta\tilde{x} = 0$,
   the directional derivative $\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}]$ equals $0$
   rather than being strictly negative, even when $\sigma_i = 1 > 0 = \|\lambda_i^+\|_\infty$.
5. **Theorem 2 counterexample for Algorithm 1's linearized local step
   (`erratum_theorem_decrease2_of_linearized_step`)**: even when $x_0^+ \neq y^+$ and
   $\sigma_0 > \|\lambda_0^+\|_\infty$, using `localStepCaladin` and `approxSubgrad` instead of
   exact proximal stationarity yields $\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}] = 287 > 0$.
6. **Non-smooth Theorem 1 counterexample (`erratum_theorem_decrease1_nonsmooth_abs`)**: for the
   non-smooth objective $f_0(x) = \|x\|_1 = |x_0|$ at $y = 0$, the valid convex subgradient
   $g_0 = 1 \in \partial f_0(0)$ satisfies Eq. (12) and Eq. (22)
   with $\gamma = 1$, yet $\mathrm{D}\Phi^{(0, 0)}(0)[\Delta x] = \frac{3}{2} > 0$.
7. **Non-smooth Theorem 2 counterexample (`erratum_theorem_decrease2_nonsmooth_abs`)**: for
   $f_0(x) = \|x\|_1$ at $z = 0, \gamma = 1, B_0 = I_1, \beta = 0, y = 1, \lambda_0 = 0,
   \sigma_0 = \frac{1}{2}$, the exact unique global minimizer of the local proximal subproblem is
   $x_0^+ = 0$ with valid convex subgradient $g_0 = 1 \in \partial F_0^0(0)$, producing
   $y^+ = -1 \neq x_0^+$ and $\lambda_0^+ = 0$ ($\sigma_0 > \|\lambda_0^+\|_\infty$), yet
   $\mathrm{D}\Phi^{(0, -1)}(0)[\Delta\tilde{x}] = \frac{1}{2} > 0$.
8. **Remark 5 upper-level rate counterexample
   (`erratum_remark5_upper_rate_not_determined_by_lower_rate`)**: on $f_0(x) = \frac{1}{2}\|x\|^2$
   with $\gamma = 10$, exact lower-level minimization yields $y^+(z) = \frac{10}{11} z$, so the
   upper-level contraction is governed by $\gamma$ rather than the inner solver rate $\delta(z^k)$.
9. **Joint intended-domain non-vacuity (`nonvacuity_joint_intended_domain`)**: concrete
   non-convex 2-agent quadratic instance ($f_0(x) = -\frac{1}{2}\|x\|^2$, $f_1(x) = \|x\|^2$,
   $\gamma = 2 > 1$) simultaneously satisfying weak convexity / proximal strong convexity,
   unique lower-level global minimization, lower-level KKT conditions, CADMM-Prox and
   CALADIN-Prox lower-level steps ($y_{\mathrm{admm}} = \frac{5}{6}$ vs.
   $y_{\mathrm{aladin}} = \frac{2}{3}$, Remark 2), and strict upper-level merit decrease.
10. **Non-smooth joint non-vacuity (`nonvacuity_nonsmooth_clarke_and_rate`)**: concrete
    genuinely non-differentiable instance $f_0(x) = \|x\|_1 + \frac{1}{2}\|x\|^2$ ($\gamma = 1$,
    not differentiable at $0$) simultaneously witnessing `IsLowerLevelKKTClarke`, strict
    Lyapunov decrease via `theorem_lyapunov_strict_decrease_of_strongConvex_of_isMinOn`,
    unconditional geometric convergence via `linear_rate_of_strongConvexOn_lowerLevel_min`, and
    non-smooth limit criticality via `isConsensusClarkeCritical_of_tendsto_lowerLevel_min`.

## Main declarations

- `vec1`.
- `erratum_lyapunov_increases_of_pos_beta`.
- `erratum_lyapunov_increases_of_linearized_step`.
- `erratum_lyapunov_increases_of_nonzero_dual_sum`.
- `erratum_theorem_decrease2_at_consensus`.
- `erratum_theorem_decrease2_of_linearized_step`.
- `erratum_theorem_decrease1_nonsmooth_abs`.
- `erratum_theorem_decrease2_nonsmooth_abs`.
- `erratum_remark5_upper_rate_not_determined_by_lower_rate`.
- `nonvacuity_joint_intended_domain`.
- `nonvacuity_nonsmooth_clarke_and_rate`.
-/

public section

namespace Papers.arxiv_2309_02660

open Filter Matrix Set
open VariationalAnalysis (HasDirDerivAt dirDeriv hasDirDerivAt_def)
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### 2. One-Dimensional Euclidean Helpers -/

section OneDimHelpers

/-- Embed a real scalar into `EuclideanSpace ℝ (Fin 1)`. -/
def vec1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ a)

private lemma vec1_apply (a : ℝ) (j : Fin 1) : vec1 a j = a := rfl

private lemma vec1_neg (a : ℝ) : -vec1 a = vec1 (-a) := by
  ext j; rfl

private lemma vec1_add (a b : ℝ) : vec1 a + vec1 b = vec1 (a + b) := by
  ext j; rfl

private lemma vec1_sub (a b : ℝ) : vec1 a - vec1 b = vec1 (a - b) := by
  ext j; rfl

private lemma vec1_smul (c a : ℝ) : c • vec1 a = vec1 (c * a) := by
  ext j; rfl

private lemma norm_vec1_sq (a : ℝ) : ‖vec1 a‖ ^ 2 = a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vec1_apply, Real.norm_eq_abs]

private lemma mulVecLp_one_vec1 (a : ℝ) :
    mulVecLp (1 : Matrix (Fin 1) (Fin 1) ℝ) (vec1 a) = vec1 a := by
  rw [mulVecLp_one]

private lemma quadForm_one_vec1 (a : ℝ) :
    quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) (vec1 a) = a ^ 2 := by
  rw [quadForm_one, norm_vec1_sq]

private lemma hasGradientAt_half_norm_sq (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x x := by
  have h1 : HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) (w - 0))
      (mulVecLp (1 : Matrix (Fin 1) (Fin 1) ℝ) (x - 0)) x :=
    hasGradientAt_half_quadForm_sub Matrix.isSymm_one 0 x
  have hfn : (fun w : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) (w - 0)) =
      fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    ext w
    rw [sub_zero, quadForm_one]
  rw [hfn, sub_zero, mulVecLp_one] at h1
  exact h1

private lemma gradient_half_norm_sq (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x = x :=
  (hasGradientAt_half_norm_sq x).gradient

private lemma gradient_norm_sq (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) x = (2 : ℝ) • x := by
  have h1 : HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) ((2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    have hsmul := (hasGradientAt_half_norm_sq x).hasFDerivAt.const_smul (2 : ℝ)
    have hfn : ((2 : ℝ) • fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) =
        fun w ↦ ‖w‖ ^ 2 := by
      ext w
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hfn] at hsmul
  exact h1.gradient

end OneDimHelpers

/-! ### 3. Counterexamples to Theorem 3 and Theorem 2 -/

section ErrataCounterexamples

/-- **Counterexample 1 to Theorem 3 when $\beta > 0$**:
on $\iota = \mathrm{Fin}\,1$, $\kappa = \mathrm{Fin}\,1$ with $f_0(x) = \frac{1}{2}\|x\|^2$,
$\gamma = 1$, $B_0 = I_1 \succ 0$, $\beta = 5 > 0$, lower-level KKT point
$(y^*, \lambda^*) = (0, 0)$, initial $(y, \lambda) = (1, 0)$, and exact proximal local minimizer
$x_0^+ = \frac{1}{3}$, the consensus QP step Eq. (16) produces $y^+ = \frac{7}{9}$ and
$\lambda_0^+ = -\frac{10}{9}$, strictly increasing the Lyapunov function Eq. (28) from
$\mathcal{L}(y, \lambda) = 1$ to $\mathcal{L}(y^+, \lambda^+) = \frac{149}{81}$. -/
theorem erratum_lyapunov_increases_of_pos_beta :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let yStar : EuclideanSpace ℝ (Fin 1) := 0
    let lamStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let y : EuclideanSpace ℝ (Fin 1) := vec1 1
    let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let xPlus : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 (1 / 3)
    let g := approxSubgrad B y xPlus lam
    let yPlus := consensusStepCaladin B g 5 y xPlus
    let lamPlus := consensusDualCaladin B g xPlus yPlus
    (B 0).PosDef ∧
      IsLowerLevelKKT f 0 1 yStar lamStar ∧
      IsMinOn (fun w ↦ proxObj (f 0) 0 1 w + ⟪lam 0, w⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (B 0) (w - y)) Set.univ (xPlus 0) ∧
      ∇ (proxObj (f 0) 0 1) (xPlus 0) + lam 0 + mulVecLp (B 0) (xPlus 0 - y) = 0 ∧
      lyapunovFun B yStar lamStar y lam = 1 ∧
      lyapunovFun B yStar lamStar yPlus lamPlus = 149 / 81 ∧
      lyapunovFun B yStar lamStar y lam < lyapunovFun B yStar lamStar yPlus lamPlus := by
  dsimp only
  set f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  set B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  set yStar : EuclideanSpace ℝ (Fin 1) := 0
  set lamStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set y : EuclideanSpace ℝ (Fin 1) := vec1 1
  set lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set xPlus : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 (1 / 3)
  set g := approxSubgrad B y xPlus lam
  set yPlus := consensusStepCaladin B g 5 y xPlus
  set lamPlus := consensusDualCaladin B g xPlus yPlus
  have hdiff_f : ∀ x : EuclideanSpace ℝ (Fin 1), DifferentiableAt ℝ (f 0) x := fun x ↦
    (hasGradientAt_half_norm_sq x).differentiableAt
  have hgrad_prox : ∀ x : EuclideanSpace ℝ (Fin 1),
      ∇ (proxObj (f 0) 0 1) x = (2 : ℝ) • x := fun x ↦ by
    rw [gradient_proxObj 1 (hdiff_f x), gradient_half_norm_sq, sub_zero, one_smul, two_smul]
  have hkkt : IsLowerLevelKKT f 0 1 yStar lamStar := by
    rw [isLowerLevelKKT_iff]
    refine ⟨fun _ ↦ hdiff_f _, fun i ↦ ?_, by simp [lamStar]⟩
    fin_cases i
    simp [yStar, lamStar, hgrad_prox]
  have hstat_x : ∇ (proxObj (f 0) 0 1) (xPlus 0) + lam 0 + mulVecLp (B 0) (xPlus 0 - y) = 0 := by
    rw [hgrad_prox, show lam 0 = 0 from rfl, add_zero, show B 0 = 1 from rfl, mulVecLp_one]
    ext j
    simp only [xPlus, y, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, vec1_apply, smul_eq_mul]
    norm_num
  have hmin_x : IsMinOn (fun w ↦ proxObj (f 0) 0 1 w + ⟪lam 0, w⟫_ℝ +
      (1 / 2 : ℝ) * quadForm (B 0) (w - y)) Set.univ (xPlus 0) := by
    intro w _
    have hw_a : w = vec1 (w.ofLp 0) := by ext j; fin_cases j; rfl
    rw [hw_a]
    change proxObj (f 0) 0 1 (vec1 (1 / 3)) + ⟪lam 0, vec1 (1 / 3)⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (B 0) (vec1 (1 / 3) - y) ≤
      proxObj (f 0) 0 1 (vec1 (w.ofLp 0)) + ⟪lam 0, vec1 (w.ofLp 0)⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (B 0) (vec1 (w.ofLp 0) - y)
    simp only [proxObj_def, f, B, lam, y, inner_zero_left, add_zero, sub_zero,
      norm_vec1_sq, quadForm_one_vec1, vec1_sub]
    nlinarith [sq_nonneg (w.ofLp 0 - 1 / 3)]
  have hg0 : g 0 = vec1 (2 / 3) := by
    simp only [g, approxSubgrad_apply, B, y, xPlus, lam, sub_zero, vec1_sub, mulVecLp_one_vec1]
    norm_num
  have hyPlus : yPlus = vec1 (7 / 9) := by
    rw [show yPlus = consensusStepCaladin B g 5 y xPlus from rfl, consensusStepCaladin_def]
    have hmat : (∑ i : Fin 1, B i) + (5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B]
      ext a b
      fin_cases a; fin_cases b
      simp; norm_num
    rw [hmat, mulVecLp_smul_one_inv (by norm_num : (6 : ℝ) ≠ 0)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hg0, B, y, xPlus,
      mulVecLp_one_vec1, vec1_smul, vec1_sub, vec1_add]
    norm_num
  have hlamPlus0 : lamPlus 0 = vec1 (-10 / 9) := by
    simp only [lamPlus, consensusDualCaladin_apply, B, xPlus, hyPlus, hg0, vec1_sub,
      mulVecLp_one_vec1]
    norm_num
  have hL0 : lyapunovFun B yStar lamStar y lam = 1 := by
    simp only [lyapunovFun_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B,
      yStar, lamStar, y, lam, sub_zero, inv_one, quadForm_zero, add_zero, quadForm_one_vec1]
    norm_num
  have hL1 : lyapunovFun B yStar lamStar yPlus lamPlus = 149 / 81 := by
    simp only [lyapunovFun_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B,
      yStar, lamStar, hyPlus, hlamPlus0, sub_zero, inv_one, quadForm_one_vec1]
    norm_num
  refine ⟨Matrix.PosDef.one, hkkt, hmin_x, hstat_x, hL0, hL1, ?_⟩
  rw [hL0, hL1]
  norm_num

/-- **Counterexample 2 to Theorem 3 for Algorithm 1's linearized local step**:
on $\iota = \mathrm{Fin}\,1$, $\kappa = \mathrm{Fin}\,1$ with $f_0(x) = \frac{1}{2}\|x\|^2$,
$\gamma = 3$, $B_0 = I_1$, $\beta = 0$, KKT point $(y^*, \lambda^*) = (0, 0)$, and initial
$(y, \lambda) = (1, 0)$, Algorithm 1's linearized step Eq. (12)
(`localStepCaladin`) yields $x_0^+ = -3$, $g_0 = 4$, $y^+ = -7$, and $\lambda_0^+ = 0$,
increasing the Lyapunov function Eq. (28) from $1$ to $49$. -/
theorem erratum_lyapunov_increases_of_linearized_step :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let yStar : EuclideanSpace ℝ (Fin 1) := 0
    let lamStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let y : EuclideanSpace ℝ (Fin 1) := vec1 1
    let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let xPlus := localStepCaladin f 0 3 B y lam
    let g := approxSubgrad B y xPlus lam
    let yPlus := consensusStepCaladin B g 0 y xPlus
    let lamPlus := consensusDualCaladin B g xPlus yPlus
    IsLowerLevelKKT f 0 3 yStar lamStar ∧
      IsCaladinProxLowerStep f 0 3 0 B y lam σ xPlus g yPlus lamPlus
        (updatePenaltySigma σ lamPlus) ∧
      lyapunovFun B yStar lamStar y lam = 1 ∧
      lyapunovFun B yStar lamStar yPlus lamPlus = 49 ∧
      lyapunovFun B yStar lamStar y lam < lyapunovFun B yStar lamStar yPlus lamPlus := by
  dsimp only
  set f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  set B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  set yStar : EuclideanSpace ℝ (Fin 1) := 0
  set lamStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set y : EuclideanSpace ℝ (Fin 1) := vec1 1
  set lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set σ : Fin 1 → ℝ := fun _ ↦ 1
  set xPlus := localStepCaladin f 0 3 B y lam
  set g := approxSubgrad B y xPlus lam
  set yPlus := consensusStepCaladin B g 0 y xPlus
  set lamPlus := consensusDualCaladin B g xPlus yPlus
  have hdiff_f : ∀ x : EuclideanSpace ℝ (Fin 1), DifferentiableAt ℝ (f 0) x := fun x ↦
    (hasGradientAt_half_norm_sq x).differentiableAt
  have hkkt : IsLowerLevelKKT f 0 3 yStar lamStar := by
    rw [isLowerLevelKKT_iff]
    refine ⟨fun _ ↦ hdiff_f _, fun i ↦ ?_, by simp [lamStar]⟩
    fin_cases i
    rw [gradient_proxObj 3 (hdiff_f _), gradient_half_norm_sq]
    simp [yStar, lamStar]
  have hx0 : xPlus 0 = vec1 (-3) := by
    simp only [xPlus, localStepCaladin_apply, B, inv_one, mulVecLp_one, zero_sub, lam, sub_zero,
      f, gradient_half_norm_sq, y, vec1_neg]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, vec1_apply, smul_eq_mul]
    norm_num
  have hg0 : g 0 = vec1 4 := by
    simp only [g, approxSubgrad_apply, B, y, hx0, lam, sub_zero, vec1_sub, mulVecLp_one_vec1]
    norm_num
  have hyPlus : yPlus = vec1 (-7) := by
    rw [show yPlus = consensusStepCaladin B g 0 y xPlus from rfl, consensusStepCaladin_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B, zero_smul,
      add_zero, inv_one, mulVecLp_one, zero_add, hx0, hg0, vec1_sub]
    norm_num
  have hlamPlus0 : lamPlus 0 = 0 := by
    simp only [lamPlus, consensusDualCaladin_apply, B, hx0, hyPlus, hg0, vec1_sub,
      mulVecLp_one_vec1]
    ext j
    simp only [vec1_apply, PiLp.zero_apply]
    norm_num
  have hL0 : lyapunovFun B yStar lamStar y lam = 1 := by
    simp only [lyapunovFun_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B,
      yStar, lamStar, y, lam, sub_zero, inv_one, quadForm_zero, add_zero, quadForm_one_vec1]
    norm_num
  have hL1 : lyapunovFun B yStar lamStar yPlus lamPlus = 49 := by
    simp only [lyapunovFun_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B,
      yStar, lamStar, hyPlus, hlamPlus0, sub_zero, inv_one, quadForm_zero, add_zero,
      quadForm_one_vec1]
    norm_num
  refine ⟨hkkt, by rw [isCaladinProxLowerStep_def]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, hL0, hL1, ?_⟩
  rw [hL0, hL1]
  norm_num

/-- **Counterexample 3 to Theorem 3 when $\sum_i \lambda_i \neq 0$**:
on $\iota = \mathrm{Fin}\,1$, $\kappa = \mathrm{Fin}\,1$ with $f_0(x) = \frac{1}{2}\|x\|^2$,
$\gamma = 1$, $B_0 = 20 I_1 \succ 0$, $\beta = 0$, KKT point $(y^*, \lambda^*) = (0, 0)$,
initial $(y, \lambda_0) = (1, -20)$ (so $\sum_i \lambda_i = -20 \neq 0$), and exact proximal
local minimizer $x_0^+ = \frac{20}{11}$, the consensus QP step Eq. (16) produces
$y^+ = \frac{18}{11}$ and $\lambda_0^+ = 0$, strictly increasing the Lyapunov function Eq. (28)
from $\mathcal{L}(y, \lambda) = 40$ to $\mathcal{L}(y^+, \lambda^+) = \frac{6480}{121}$. -/
theorem erratum_lyapunov_increases_of_nonzero_dual_sum :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (20 : ℝ) • 1
    let yStar : EuclideanSpace ℝ (Fin 1) := 0
    let lamStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let y : EuclideanSpace ℝ (Fin 1) := vec1 1
    let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 (-20)
    let xPlus : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 (20 / 11)
    let g := approxSubgrad B y xPlus lam
    let yPlus := consensusStepCaladin B g 0 y xPlus
    let lamPlus := consensusDualCaladin B g xPlus yPlus
    (B 0).PosDef ∧
      IsLowerLevelKKT f 0 1 yStar lamStar ∧
      ∑ i : Fin 1, lam i ≠ 0 ∧
      IsMinOn (fun w ↦ proxObj (f 0) 0 1 w + ⟪lam 0, w⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (B 0) (w - y)) Set.univ (xPlus 0) ∧
      ∇ (proxObj (f 0) 0 1) (xPlus 0) + lam 0 + mulVecLp (B 0) (xPlus 0 - y) = 0 ∧
      lyapunovFun B yStar lamStar y lam = 40 ∧
      lyapunovFun B yStar lamStar yPlus lamPlus = 6480 / 121 ∧
      lyapunovFun B yStar lamStar y lam < lyapunovFun B yStar lamStar yPlus lamPlus := by
  dsimp only
  set f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  set B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (20 : ℝ) • 1
  set yStar : EuclideanSpace ℝ (Fin 1) := 0
  set lamStar : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set y : EuclideanSpace ℝ (Fin 1) := vec1 1
  set lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 (-20)
  set xPlus : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 (20 / 11)
  set g := approxSubgrad B y xPlus lam
  set yPlus := consensusStepCaladin B g 0 y xPlus
  set lamPlus := consensusDualCaladin B g xPlus yPlus
  have hB0 : (B 0).PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 20)
  have hdiff_f : ∀ x : EuclideanSpace ℝ (Fin 1), DifferentiableAt ℝ (f 0) x := fun x ↦
    (hasGradientAt_half_norm_sq x).differentiableAt
  have hgrad_prox : ∀ x : EuclideanSpace ℝ (Fin 1),
      ∇ (proxObj (f 0) 0 1) x = (2 : ℝ) • x := fun x ↦ by
    rw [gradient_proxObj 1 (hdiff_f x), gradient_half_norm_sq, sub_zero, one_smul, two_smul]
  have hkkt : IsLowerLevelKKT f 0 1 yStar lamStar := by
    rw [isLowerLevelKKT_iff]
    refine ⟨fun _ ↦ hdiff_f _, fun i ↦ ?_, by simp [lamStar]⟩
    fin_cases i
    simp [yStar, lamStar, hgrad_prox]
  have hlam_ne : ∑ i : Fin 1, lam i ≠ 0 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, lam, vec1_apply,
      PiLp.zero_apply] at h0
    norm_num at h0
  have hstat_x : ∇ (proxObj (f 0) 0 1) (xPlus 0) + lam 0 + mulVecLp (B 0) (xPlus 0 - y) = 0 := by
    rw [hgrad_prox]
    ext j
    simp only [xPlus, lam, B, y, mulVecLp_smul_matrix, mulVecLp_one_vec1, vec1_sub, vec1_smul,
      PiLp.add_apply, vec1_apply, PiLp.zero_apply]
    norm_num
  have hmin_x : IsMinOn (fun w ↦ proxObj (f 0) 0 1 w + ⟪lam 0, w⟫_ℝ +
      (1 / 2 : ℝ) * quadForm (B 0) (w - y)) Set.univ (xPlus 0) := by
    intro w _
    have hw_a : w = vec1 (w.ofLp 0) := by ext j; fin_cases j; rfl
    rw [hw_a]
    change proxObj (f 0) 0 1 (vec1 (20 / 11)) + ⟪lam 0, vec1 (20 / 11)⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (B 0) (vec1 (20 / 11) - y) ≤
      proxObj (f 0) 0 1 (vec1 (w.ofLp 0)) + ⟪lam 0, vec1 (w.ofLp 0)⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (B 0) (vec1 (w.ofLp 0) - y)
    simp only [proxObj_def, f, B, lam, y, sub_zero, norm_vec1_sq, vec1_sub,
      quadForm_smul_one]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, vec1_apply]
    nlinarith [sq_nonneg (w.ofLp 0 - 20 / 11)]
  have hg0 : g 0 = vec1 (40 / 11) := by
    simp only [g, approxSubgrad_apply, B, y, xPlus, lam, vec1_sub, mulVecLp_smul_matrix,
      mulVecLp_one_vec1, vec1_smul]
    norm_num
  have hyPlus : yPlus = vec1 (18 / 11) := by
    rw [show yPlus = consensusStepCaladin B g 0 y xPlus from rfl, consensusStepCaladin_def]
    have hmat : (∑ i : Fin 1, B i) + (0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B, zero_smul,
        add_zero]
    rw [hmat, mulVecLp_smul_one_inv (by norm_num : (20 : ℝ) ≠ 0)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zero_smul, zero_add,
      B, xPlus, hg0, mulVecLp_smul_matrix, mulVecLp_one_vec1, vec1_smul, vec1_sub]
    norm_num
  have hlamPlus0 : lamPlus 0 = 0 := by
    simp only [lamPlus, consensusDualCaladin_apply, B, xPlus, hyPlus, hg0, vec1_sub,
      mulVecLp_smul_matrix, mulVecLp_one_vec1, vec1_smul]
    ext j
    simp only [vec1_apply, PiLp.zero_apply]
    norm_num
  have hBinv : (B 0)⁻¹ = (20 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show B 0 = (20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl,
      inv_smul_one_eq (by norm_num : (20 : ℝ) ≠ 0)]
  have hL0 : lyapunovFun B yStar lamStar y lam = 40 := by
    simp only [lyapunovFun_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      yStar, lamStar, y, lam, sub_zero, hBinv]
    simp only [B, quadForm_smul_one, norm_vec1_sq]
    norm_num
  have hL1 : lyapunovFun B yStar lamStar yPlus lamPlus = 6480 / 121 := by
    simp only [lyapunovFun_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      yStar, lamStar, hyPlus, hlamPlus0, sub_zero, hBinv, quadForm_zero, add_zero]
    simp only [B, quadForm_smul_one, norm_vec1_sq]
    norm_num
  refine ⟨hB0, hkkt, hlam_ne, hmin_x, hstat_x, hL0, hL1, ?_⟩
  rw [hL0, hL1]
  norm_num

/-- **Counterexample 4 to Theorem 2 at consensus**:
when $x_0^+ = y^+ = 0$ so that $\Delta\tilde{x} = y^+ - x^+ = 0$, the directional derivative
$\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}]$ equals $0$ rather than $< 0$, even when
$\sigma_0 = 1 > 0 = \|\lambda_0^+\|_\infty$ (Eq. (25)). -/
theorem erratum_theorem_decrease2_at_consensus :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let z : EuclideanSpace ℝ (Fin 1) := 0
    let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let xPlus := localStepCaladin f z 1 B y lam
    let g := approxSubgrad B y xPlus lam
    let yPlus := consensusStepCaladin B g 0 y xPlus
    let lamPlus := consensusDualCaladin B g xPlus yPlus
    IsCaladinProxLowerStep f z 1 0 B y lam σ xPlus g yPlus lamPlus
        (updatePenaltySigma σ lamPlus) ∧
      lInfNorm (lamPlus 0) < σ 0 ∧
      dirDeriv (meritFun f z 1 σ yPlus) xPlus (consensusIncrement yPlus xPlus) = 0 := by
  dsimp only
  set f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  set z : EuclideanSpace ℝ (Fin 1) := 0
  set B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  set y : EuclideanSpace ℝ (Fin 1) := 0
  set lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set σ : Fin 1 → ℝ := fun _ ↦ 1
  set xPlus := localStepCaladin f z 1 B y lam
  set g := approxSubgrad B y xPlus lam
  set yPlus := consensusStepCaladin B g 0 y xPlus
  set lamPlus := consensusDualCaladin B g xPlus yPlus
  have hgrad0 : ∇ (f 0) 0 = 0 := by
    simpa [f] using gradient_half_norm_sq 0
  have hx0 : xPlus 0 = 0 := by
    simp [xPlus, localStepCaladin_apply, z, y, lam, hgrad0]
  have hg0 : g 0 = 0 := by
    simp [g, approxSubgrad_apply, y, hx0, lam]
  have hyPlus : yPlus = 0 := by
    rw [show yPlus = consensusStepCaladin B g 0 y xPlus from rfl, consensusStepCaladin_def]
    simp [B, y, hx0, hg0]
  have hlamPlus0 : lamPlus 0 = 0 := by
    simp [lamPlus, consensusDualCaladin_apply, hx0, hyPlus, hg0]
  have hinc : consensusIncrement yPlus xPlus = 0 := by
    ext i j
    fin_cases i
    simp [consensusIncrement_apply, hyPlus, hx0]
  refine ⟨by rw [isCaladinProxLowerStep_def]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp [hlamPlus0]
  · rw [hinc, (VariationalAnalysis.hasDirDerivAt_zero_right _ _).dirDeriv_eq]

/-- **Counterexample 5 to Theorem 2 for Algorithm 1's linearized local step**:
on $\iota = \mathrm{Fin}\,1$, $\kappa = \mathrm{Fin}\,1$ with $f_0(x) = 3\|x\|^2$, $z = 0$,
$\gamma = 1$, $B_0 = I_1$, $\beta = 0$, $y = 1$, $\lambda_0 = 0$, and $\sigma_0 = 1$,
Algorithm 1's linearized step Eq. (12) (`localStepCaladin`) yields
$x_0^+ = -6$, $g_0 = 7$, $y^+ = -13$, and $\lambda_0^+ = 0$, so both non-consensus
$x_0^+ \neq y^+$ ($\Delta\tilde{x}_0 = -7 \neq 0$) and $\sigma_0 > \|\lambda_0^+\|_\infty$
(Eq. (25)) hold, yet
$\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}] = 287 > 0$. -/
theorem erratum_theorem_decrease2_of_linearized_step :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (3 : ℝ) * ‖x‖ ^ 2
    let z : EuclideanSpace ℝ (Fin 1) := 0
    let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let y : EuclideanSpace ℝ (Fin 1) := vec1 1
    let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let xPlus := localStepCaladin f z 1 B y lam
    let g := approxSubgrad B y xPlus lam
    let yPlus := consensusStepCaladin B g 0 y xPlus
    let lamPlus := consensusDualCaladin B g xPlus yPlus
    IsCaladinProxLowerStep f z 1 0 B y lam σ xPlus g yPlus lamPlus
        (updatePenaltySigma σ lamPlus) ∧
      lInfNorm (lamPlus 0) < σ 0 ∧
      xPlus 0 ≠ yPlus ∧
      dirDeriv (meritFun f z 1 σ yPlus) xPlus (consensusIncrement yPlus xPlus) = 287 ∧
      0 < dirDeriv (meritFun f z 1 σ yPlus) xPlus (consensusIncrement yPlus xPlus) := by
  dsimp only
  set f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (3 : ℝ) * ‖x‖ ^ 2
  set z : EuclideanSpace ℝ (Fin 1) := 0
  set B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  set y : EuclideanSpace ℝ (Fin 1) := vec1 1
  set lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set σ : Fin 1 → ℝ := fun _ ↦ 1
  set xPlus := localStepCaladin f z 1 B y lam
  set g := approxSubgrad B y xPlus lam
  set yPlus := consensusStepCaladin B g 0 y xPlus
  set lamPlus := consensusDualCaladin B g xPlus yPlus
  have hasGrad_f : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (f 0) ((6 : ℝ) • x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    have hsmul := (hasGradientAt_half_norm_sq x).hasFDerivAt.const_smul (6 : ℝ)
    have hfn : ((6 : ℝ) • fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) = f 0 := by
      ext w
      simp only [f, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hfn] at hsmul
  have hdiff_f : ∀ i : Fin 1, DifferentiableAt ℝ (f i) (xPlus i) := fun i ↦ by
    fin_cases i
    exact (hasGrad_f _).differentiableAt
  have hgrad_f : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ (f 0) x = (6 : ℝ) • x := fun x ↦
    (hasGrad_f x).gradient
  have hx0 : xPlus 0 = vec1 (-6) := by
    simp only [xPlus, localStepCaladin_apply, B, inv_one, mulVecLp_one, z, zero_sub, lam,
      sub_zero, hgrad_f, y, vec1_neg, vec1_smul]
    ext j
    simp only [PiLp.add_apply, PiLp.sub_apply, vec1_apply]
    norm_num
  have hg0 : g 0 = vec1 7 := by
    simp only [g, approxSubgrad_apply, B, y, hx0, lam, sub_zero, vec1_sub, mulVecLp_one_vec1]
    norm_num
  have hyPlus : yPlus = vec1 (-13) := by
    rw [show yPlus = consensusStepCaladin B g 0 y xPlus from rfl, consensusStepCaladin_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B, zero_smul,
      add_zero, inv_one, mulVecLp_one, zero_add, hx0, hg0, vec1_sub]
    norm_num
  have hlamPlus0 : lamPlus 0 = 0 := by
    simp only [lamPlus, consensusDualCaladin_apply, B, hx0, hyPlus, hg0, vec1_sub,
      mulVecLp_one_vec1]
    ext j
    simp only [vec1_apply, PiLp.zero_apply]
    norm_num
  have hne : xPlus 0 ≠ yPlus := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    rw [hx0, hyPlus] at h0
    simp only [vec1_apply] at h0
    norm_num at h0
  have hdir : dirDeriv (meritFun f z 1 σ yPlus) xPlus (consensusIncrement yPlus xPlus) = 287 := by
    rw [dirDeriv_meritFun_consensusIncrement z 1 σ yPlus hdiff_f]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [gradient_proxObj 1 (hdiff_f 0), hgrad_f, hx0, consensusIncrement_apply, hyPlus, hx0]
    simp only [z, sub_zero, one_smul, vec1_sub, vec1_smul, vec1_add, l1Norm_def,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, vec1_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, σ]
    norm_num
  refine ⟨by rw [isCaladinProxLowerStep_def]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, hne, hdir, ?_⟩
  · simp [hlamPlus0]
  · rw [hdir]
    norm_num

/-- **Counterexample 6 (non-smooth Theorem 1)**: for $f_0(x) = \|x\|_1 = |x_0|$ on
`EuclideanSpace ℝ (Fin 1)` at $y = z = 0$, $\gamma = 1$, $\lambda_0 = 0$, $B_0 = I_1$, and
$\sigma_0 = \frac{1}{2}$, the valid convex subgradient $g_0 = 1 \in \partial f_0(0)$ gives the
Eq. (12) step $\Delta x_0 = -1$ satisfying Eq. (22)
($\sigma_0 \|\Delta x_0\|_1 = \frac{1}{2} < 1 = \langle \lambda_0, \Delta x_0\rangle +
\|\Delta x_0\|_{B_0}^2$), yet $\mathrm{D}\Phi^{(0, 0)}(0)[\Delta x] = \frac{3}{2} > 0$. -/
theorem erratum_theorem_decrease1_nonsmooth_abs :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ l1Norm x
    let z : EuclideanSpace ℝ (Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let σ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let subg : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 1
    let xPlus : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ y + mulVecLp (B i)⁻¹ ((1 : ℝ) • (z - y) - lam i - subg i)
    let Δx := localIncrement xPlus y
    (∀ i w, f i y + ⟪subg i, w - y⟫_ℝ ≤ f i w) ∧
      ∑ i : Fin 1, σ i * l1Norm (Δx i) <
        ∑ i : Fin 1, ⟪lam i, Δx i⟫_ℝ + ∑ i : Fin 1, quadForm (B i) (Δx i) ∧
      dirDeriv (meritFun f z 1 σ y) (fun _ ↦ y) Δx = 3 / 2 ∧
      0 < dirDeriv (meritFun f z 1 σ y) (fun _ ↦ y) Δx := by
  dsimp only
  set f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ l1Norm x
  set z : EuclideanSpace ℝ (Fin 1) := 0
  set y : EuclideanSpace ℝ (Fin 1) := 0
  set B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  set lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set σ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  set subg : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 1
  set xPlus : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ y + mulVecLp (B i)⁻¹ ((1 : ℝ) • (z - y) - lam i - subg i)
  set Δx := localIncrement xPlus y
  have hsubg : ∀ i w, f i y + ⟪subg i, w - y⟫_ℝ ≤ f i w := fun i w ↦ by
    fin_cases i
    simp only [f, y, sub_zero, l1Norm_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, PiLp.zero_apply, abs_zero, zero_add, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, subg, vec1_apply, mul_one]
    exact le_abs_self (w 0)
  have hdx0 : Δx 0 = vec1 (-1) := by
    simp only [Δx, localIncrement_apply, xPlus, add_sub_cancel_left, B, inv_one, mulVecLp_one,
      z, y, sub_self, smul_zero, lam, subg, zero_sub, vec1_neg]
  have hassump : ∑ i : Fin 1, σ i * l1Norm (Δx i) <
      ∑ i : Fin 1, ⟪lam i, Δx i⟫_ℝ + ∑ i : Fin 1, quadForm (B i) (Δx i) := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hdx0, σ, lam,
      inner_zero_left, zero_add, B, quadForm_one_vec1, l1Norm_def, vec1_apply]
    norm_num
  have hhas : HasDirDerivAt (meritFun f z 1 σ y) (3 / 2) (fun _ ↦ y) Δx := by
    rw [hasDirDerivAt_def]
    have hfun : (fun t : ℝ ↦ (meritFun f z 1 σ y ((fun _ ↦ y) + t • Δx) -
          meritFun f z 1 σ y (fun _ ↦ y)) / t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t : ℝ ↦ (3 / 2 : ℝ) + (1 / 2 : ℝ) * t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [meritFun_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        proxObj_def, f, z, y, Pi.add_apply, Pi.smul_apply, hdx0, zero_add, sub_zero, l1Norm_zero,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        l1Norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, σ]
      have hl1 : l1Norm (vec1 (-1)) = 1 := by
        simp [l1Norm_def, vec1_apply]
      have hnorm : ‖vec1 (-1)‖ ^ 2 = 1 := by
        rw [norm_vec1_sq]; norm_num
      rw [hl1, mul_pow, hnorm]
      field_simp [ht.ne']
      ring
    have htend : Tendsto (fun t : ℝ ↦ (3 / 2 : ℝ) + (1 / 2 : ℝ) * t) (𝓝[>] 0) (𝓝 (3 / 2)) := by
      have h0 : Tendsto (fun t : ℝ ↦ (3 / 2 : ℝ) + (1 / 2 : ℝ) * t) (𝓝 (0 : ℝ))
          (𝓝 ((3 / 2 : ℝ) + (1 / 2 : ℝ) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact htend.congr' hfun.symm
  have hdir : dirDeriv (meritFun f z 1 σ y) (fun _ ↦ y) Δx = 3 / 2 := hhas.dirDeriv_eq
  refine ⟨hsubg, hassump, hdir, ?_⟩
  rw [hdir]
  norm_num

/-- **Counterexample 7 (non-smooth Theorem 2 even under exact local proximal minimization)**:
for $f_0(x) = \|x\|_1 = |x_0|$ on `EuclideanSpace ℝ (Fin 1)` with $z = 0$, $\gamma = 1$,
$B_0 = I_1$, $\beta = 0$, $y = 1$, $\lambda_0 = 0$, and $\sigma_0 = \frac{1}{2}$, the exact
global minimizer of the local proximal subproblem is $x_0^+ = 0$ and the approximate subgradient
$g_0 = B_0(y - x_0^+) - \lambda_0 = 1$ is a valid convex subgradient of $F_0^0$ at $x_0^+ = 0$.
The consensus QP step yields $y^+ = -1 \neq x_0^+$ and $\lambda_0^+ = 0$ (so Eq. (25) holds), yet
$\mathrm{D}\Phi^{(0, -1)}(0)[\Delta\tilde{x}] = \frac{1}{2} > 0$. -/
theorem erratum_theorem_decrease2_nonsmooth_abs :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ l1Norm x
    let z : EuclideanSpace ℝ (Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1) := vec1 1
    let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let σ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let xPlus : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let g := approxSubgrad B y xPlus lam
    let yPlus := consensusStepCaladin B g 0 y xPlus
    let lamPlus := consensusDualCaladin B g xPlus yPlus
    IsMinOn (fun w ↦ proxObj (f 0) z 1 w + ⟪lam 0, w⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (B 0) (w - y)) Set.univ (xPlus 0) ∧
      (∀ w, proxObj (f 0) z 1 (xPlus 0) + ⟪g 0, w - xPlus 0⟫_ℝ ≤ proxObj (f 0) z 1 w) ∧
      lInfNorm (lamPlus 0) < σ 0 ∧
      xPlus 0 ≠ yPlus ∧
      dirDeriv (meritFun f z 1 σ yPlus) xPlus (consensusIncrement yPlus xPlus) = 1 / 2 ∧
      0 < dirDeriv (meritFun f z 1 σ yPlus) xPlus (consensusIncrement yPlus xPlus) := by
  dsimp only
  set f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ l1Norm x
  set z : EuclideanSpace ℝ (Fin 1) := 0
  set y : EuclideanSpace ℝ (Fin 1) := vec1 1
  set B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  set lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set σ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  set xPlus : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set g := approxSubgrad B y xPlus lam
  set yPlus := consensusStepCaladin B g 0 y xPlus
  set lamPlus := consensusDualCaladin B g xPlus yPlus
  have hg0 : g 0 = vec1 1 := by
    simp only [g, approxSubgrad_apply, B, y, xPlus, lam, sub_zero, mulVecLp_one_vec1]
  have hyPlus : yPlus = vec1 (-1) := by
    rw [show yPlus = consensusStepCaladin B g 0 y xPlus from rfl, consensusStepCaladin_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B, zero_smul,
      add_zero, inv_one, mulVecLp_one, zero_add, xPlus, mulVecLp_zero, hg0, zero_sub, vec1_neg]
  have hlamPlus0 : lamPlus 0 = 0 := by
    simp only [lamPlus, consensusDualCaladin_apply, B, xPlus, hyPlus, hg0, zero_sub, vec1_neg,
      mulVecLp_one_vec1]
    ext j
    simp only [PiLp.sub_apply, vec1_apply, PiLp.zero_apply]
    norm_num
  have hmin : IsMinOn (fun w ↦ proxObj (f 0) z 1 w + ⟪lam 0, w⟫_ℝ +
      (1 / 2 : ℝ) * quadForm (B 0) (w - y)) Set.univ (xPlus 0) := by
    intro w _
    change proxObj (f 0) z 1 (xPlus 0) + ⟪lam 0, xPlus 0⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (B 0) (xPlus 0 - y) ≤
      proxObj (f 0) z 1 w + ⟪lam 0, w⟫_ℝ + (1 / 2 : ℝ) * quadForm (B 0) (w - y)
    have hw_sq : ‖w‖ ^ 2 = (w 0) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, RCLike.inner_apply, conj_trivial, sq]
    have hwy_sq : ‖w - y‖ ^ 2 = (w 0 - 1) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, sq]
      simp only [y, vec1_apply]
    have hl1w : l1Norm w = |w 0| := by
      simp [l1Norm_def]
    simp only [proxObj_def, f, z, xPlus, lam, B, sub_zero, l1Norm_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, inner_zero_left,
      quadForm_one, zero_sub, norm_neg, hw_sq, hwy_sq, hl1w]
    simp only [y, norm_vec1_sq]
    have habs : w 0 ≤ |w 0| := le_abs_self (w 0)
    nlinarith [sq_nonneg (w 0)]
  have hsubg : ∀ w, proxObj (f 0) z 1 (xPlus 0) + ⟪g 0, w - xPlus 0⟫_ℝ ≤
      proxObj (f 0) z 1 w := fun w ↦ by
    simp only [proxObj_def, f, z, xPlus, sub_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      RCLike.inner_apply, conj_trivial, hg0, vec1_apply, mul_one, l1Norm_def, PiLp.zero_apply,
      abs_zero, zero_add]
    have habs : w 0 ≤ |w 0| := le_abs_self (w 0)
    nlinarith [sq_nonneg ‖w‖]
  have hne : xPlus 0 ≠ yPlus := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    rw [hyPlus] at h0
    simp only [xPlus, PiLp.zero_apply, vec1_apply] at h0
    norm_num at h0
  have hhas : HasDirDerivAt (meritFun f z 1 σ yPlus) (1 / 2) xPlus
      (consensusIncrement yPlus xPlus) := by
    rw [hasDirDerivAt_def]
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    have hfun : (fun t : ℝ ↦ (meritFun f z 1 σ yPlus (xPlus + t • consensusIncrement yPlus xPlus) -
          meritFun f z 1 σ yPlus xPlus) / t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * t := by
      filter_upwards [hmem] with t ht
      have hinc0 : consensusIncrement yPlus xPlus 0 = vec1 (-1) := by
        simp [consensusIncrement_apply, hyPlus, xPlus]
      have hpoint : (xPlus + t • consensusIncrement yPlus xPlus) 0 = vec1 (-t) := by
        simp only [Pi.add_apply, Pi.smul_apply, xPlus, hinc0, zero_add, vec1_smul, mul_neg, mul_one]
      have hdiff_pt : vec1 (-t) - yPlus = vec1 (1 - t) := by
        rw [hyPlus, vec1_sub]; ring_nf
      have hl1_pt : l1Norm (vec1 (-t)) = t := by
        simp [l1Norm_def, vec1_apply, abs_neg, abs_of_pos ht.1]
      have hl1_gap : l1Norm (vec1 (1 - t)) = 1 - t := by
        have h1t : 0 < 1 - t := by linarith [ht.2]
        simp [l1Norm_def, vec1_apply, abs_of_pos h1t]
      have hl1_yPlus : l1Norm (0 - yPlus) = 1 := by
        rw [zero_sub, l1Norm_neg, hyPlus]
        simp [l1Norm_def, vec1_apply]
      have hnorm_pt : ‖vec1 (-t)‖ ^ 2 = t ^ 2 := by
        rw [norm_vec1_sq]; ring
      simp only [meritFun_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        proxObj_def, f, z, σ, hpoint, hdiff_pt, hl1_pt, hl1_gap, hnorm_pt, xPlus, sub_zero,
        l1Norm_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, hl1_yPlus]
      field_simp [ht.1.ne']
      ring
    have htend : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * t) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have h0 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * t) (𝓝 (0 : ℝ))
          (𝓝 ((1 / 2 : ℝ) + (1 / 2 : ℝ) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact htend.congr' hfun.symm
  have hdir : dirDeriv (meritFun f z 1 σ yPlus) xPlus (consensusIncrement yPlus xPlus) = 1 / 2 :=
    hhas.dirDeriv_eq
  refine ⟨hmin, hsubg, ?_, hne, hdir, ?_⟩
  · simp [hlamPlus0]
  · rw [hdir]
    norm_num

/-- **Counterexample 8 (Remark 5 upper-level contraction vs. lower-level rate)**:
on $\iota = \mathrm{Fin}\,1$, $\kappa = \mathrm{Fin}\,1$ with $f_0(x) = \frac{1}{2}\|x\|^2$,
global optimizer $z^* = 0$, and proximal parameter $\gamma = 10$, the exact unique lower-level
global minimizer for any $z \neq 0$ is $y^+(z) = \frac{10}{11} z$. Thus
$\|y^+(z) - z^*\| = \frac{10}{11}\|z - z^*\| > (1 + \delta)^{-1/2}\|z - z^*\|$ for
$\delta = 1$ (indeed for any $\delta > \frac{21}{100}$), showing that Remark 5's upper-level rate
cannot follow from the lower-level solver's rate $\delta(z^k)$ alone. -/
theorem erratum_remark5_upper_rate_not_determined_by_lower_rate
    {z : EuclideanSpace ℝ (Fin 1)} (hz : z ≠ 0) :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let zStar : EuclideanSpace ℝ (Fin 1) := 0
    let yPlus : EuclideanSpace ℝ (Fin 1) := (10 / 11 : ℝ) • z
    IsConsensusGlobalMin f zStar ∧
      IsMinOn (lowerLevelObj f z 10) Set.univ yPlus ∧
      (∀ w, lowerLevelObj f z 10 w = lowerLevelObj f z 10 yPlus → w = yPlus) ∧
      (Real.sqrt (1 + 1))⁻¹ * ‖z - zStar‖ < ‖yPlus - zStar‖ := by
  dsimp only
  set f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  set zStar : EuclideanSpace ℝ (Fin 1) := 0
  set yPlus : EuclideanSpace ℝ (Fin 1) := (10 / 11 : ℝ) • z
  have hglobal : IsConsensusGlobalMin f zStar := by
    rw [isConsensusGlobalMin_iff]
    intro w
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, f, zStar,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hdiff_id : ∀ w : EuclideanSpace ℝ (Fin 1),
      lowerLevelObj f z 10 w - lowerLevelObj f z 10 yPlus = (11 / 2 : ℝ) * ‖w - yPlus‖ ^ 2 := by
    intro w
    simp only [lowerLevelObj_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      proxObj_def, f, yPlus]
    have h1 : ‖w - z‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, z⟫_ℝ + ‖z‖ ^ 2 := norm_sub_sq_real w z
    have h2 : ‖(10 / 11 : ℝ) • z - z‖ ^ 2 = (1 / 121 : ℝ) * ‖z‖ ^ 2 := by
      rw [show (10 / 11 : ℝ) • z - z = (-1 / 11 : ℝ) • z by module, norm_smul, Real.norm_eq_abs,
        mul_pow]
      norm_num
    have h3 : ‖(10 / 11 : ℝ) • z‖ ^ 2 = (100 / 121 : ℝ) * ‖z‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      norm_num
    have h4 : ‖w - (10 / 11 : ℝ) • z‖ ^ 2 =
        ‖w‖ ^ 2 - 2 * (10 / 11 : ℝ) * ⟪w, z⟫_ℝ + (100 / 121 : ℝ) * ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, h3]
      ring
    rw [h1, h2, h3, h4]
    ring
  have hmin : IsMinOn (lowerLevelObj f z 10) Set.univ yPlus := fun w _ ↦
    sub_nonneg.mp (hdiff_id w ▸ by positivity)
  have huniq : ∀ w, lowerLevelObj f z 10 w = lowerLevelObj f z 10 yPlus → w = yPlus := fun w hw ↦ by
    have h := hdiff_id w
    rw [hw, sub_self] at h
    have hsq : ‖w - yPlus‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hrate : (Real.sqrt (1 + 1))⁻¹ * ‖z - zStar‖ < ‖yPlus - zStar‖ := by
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hy : ‖yPlus - zStar‖ = (10 / 11 : ℝ) * ‖z‖ := by
      simp [yPlus, zStar, norm_smul]
    have hfactor : (Real.sqrt 2)⁻¹ < (10 / 11 : ℝ) := by
      have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
      rw [inv_lt_comm₀ hsqrt_pos (by norm_num)]
      have hsq : ((11 / 10 : ℝ)) ^ 2 < (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    rw [hy]
    simp only [zStar, sub_zero, show (1 + 1 : ℝ) = 2 by norm_num]
    exact mul_lt_mul_of_pos_right hfactor hzn
  exact ⟨hglobal, hmin, huniq, hrate⟩

end ErrataCounterexamples

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- **Joint intended-domain non-vacuity witness**: on $\iota = \mathrm{Fin}\,2$,
$\kappa = \mathrm{Fin}\,1$ with non-convex $f_0(x) = -\frac{1}{2}\|x\|^2$ and strongly convex
$f_1(x) = \|x\|^2$, choosing $\gamma = 2 > 1$ simultaneously satisfies:
1. Genuine non-convexity of $f_0$;
2. $1$-strong convexity of each proximal objective $F_i^z$;
3. Existence and uniqueness of the lower-level global minimizer $y^* = \frac{4}{5} z$ at
   $z = 1$;
4. Lower-level KKT stationarity at $(y^*, \lambda^*)$ with
   $\lambda^* = (\frac{6}{5}, -\frac{6}{5})$;
5. Realization of both `IsCadmmProxLowerStep` (producing $y_{\mathrm{admm}} = \frac{5}{6}$) and
   `IsCaladinProxLowerStep` (producing $y_{\mathrm{aladin}} = \frac{2}{3}$, Remark 2) at
   $\rho = 3, \beta = 0$, each achieving strict lower-level descent;
6. Strict upper-level merit decrease (`theorem_global_convergence_strict`) at $y^*$,
   $y_{\mathrm{admm}}$, and $y_{\mathrm{aladin}}$. -/
theorem nonvacuity_joint_intended_domain :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i x ↦ if i = 0 then -(1 / 2 : ℝ) * ‖x‖ ^ 2 else ‖x‖ ^ 2
    let z : EuclideanSpace ℝ (Fin 1) := vec1 1
    let yStar : EuclideanSpace ℝ (Fin 1) := vec1 (4 / 5)
    let lamStar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ if i = 0 then vec1 (6 / 5) else vec1 (-6 / 5)
    let σ : Fin 2 → ℝ := fun _ ↦ 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (3 : ℝ) • 1
    let xAlg := localStepCadmm f z 2 3 z (fun _ ↦ 0)
    let yAdmm := consensusStepCadmm 3 0 z xAlg (fun _ ↦ 0)
    let lamAdmm : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ (3 : ℝ) • (xAlg i - yAdmm)
    let gCal := approxSubgrad B z xAlg (fun _ ↦ 0)
    let yCal := consensusStepCaladin B gCal 0 z xAlg
    let lamCal := consensusDualCaladin B gCal xAlg yCal
    ¬ ConvexOn ℝ Set.univ (f 0) ∧
      (∀ i : Fin 2, StrongConvexOn Set.univ 1 (proxObj (f i) z 2)) ∧
      (∃! yMin : EuclideanSpace ℝ (Fin 1), IsMinOn (lowerLevelObj f z 2) Set.univ yMin) ∧
      IsMinOn (lowerLevelObj f z 2) Set.univ yStar ∧
      IsLowerLevelKKT f z 2 yStar lamStar ∧
      IsCadmmProxLowerStep f z 2 3 0 z (fun _ ↦ 0) σ xAlg yAdmm lamAdmm
        (updatePenaltySigma σ lamAdmm) ∧
      IsCaladinProxLowerStep f z 2 0 B z (fun _ ↦ 0) σ xAlg gCal yCal lamCal
        (updatePenaltySigma σ lamCal) ∧
      (2 * (Fintype.card (Fin 2) : ℝ) / 2) * ‖yStar - z‖ ^ 2 <
        meritFun f z 2 σ z (fun _ ↦ z) - meritFun f yStar 2 σ yStar (fun _ ↦ yStar) ∧
      (2 * (Fintype.card (Fin 2) : ℝ) / 2) * ‖yAdmm - z‖ ^ 2 <
        meritFun f z 2 σ z (fun _ ↦ z) - meritFun f yAdmm 2 σ yAdmm (fun _ ↦ yAdmm) ∧
      (2 * (Fintype.card (Fin 2) : ℝ) / 2) * ‖yCal - z‖ ^ 2 <
        meritFun f z 2 σ z (fun _ ↦ z) - meritFun f yCal 2 σ yCal (fun _ ↦ yCal) := by
  dsimp only
  set f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun i x ↦ if i = 0 then -(1 / 2 : ℝ) * ‖x‖ ^ 2 else ‖x‖ ^ 2
  set z : EuclideanSpace ℝ (Fin 1) := vec1 1
  set yStar : EuclideanSpace ℝ (Fin 1) := vec1 (4 / 5)
  set lamStar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ if i = 0 then vec1 (6 / 5) else vec1 (-6 / 5)
  set σ : Fin 2 → ℝ := fun _ ↦ 1
  set B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (3 : ℝ) • 1
  set xAlg := localStepCadmm f z 2 3 z (fun _ ↦ 0)
  set yAdmm := consensusStepCadmm 3 0 z xAlg (fun _ ↦ 0)
  set lamAdmm : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ (3 : ℝ) • (xAlg i - yAdmm)
  set gCal := approxSubgrad B z xAlg (fun _ ↦ 0)
  set yCal := consensusStepCaladin B gCal 0 z xAlg
  set lamCal := consensusDualCaladin B gCal xAlg yCal
  have hf0_eq : f 0 = fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2 := by ext x; simp [f]
  have hf1_eq : f 1 = fun x ↦ ‖x‖ ^ 2 := by ext x; simp [f]
  have hnonconv : ¬ ConvexOn ℝ Set.univ (f 0) := by
    intro hconv
    have hmid := hconv.2 (Set.mem_univ (vec1 (-1))) (Set.mem_univ (vec1 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpt : (1 / 2 : ℝ) • vec1 (-1) + (1 / 2 : ℝ) • vec1 1 = 0 := by
      ext j; simp [vec1_apply]
    rw [hpt, hf0_eq] at hmid
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      norm_vec1_sq, smul_eq_mul] at hmid
    norm_num at hmid
  have hsc : ∀ i : Fin 2, StrongConvexOn Set.univ 1 (proxObj (f i) z 2) := by
    intro i
    fin_cases i
    · change StrongConvexOn Set.univ 1 (proxObj (f 0) z 2)
      have hwc : NonsmoothOptimization.IsWeaklyConvex 1 (f 0) := by
        rw [NonsmoothOptimization.isWeaklyConvex_iff, hf0_eq]
        have hzero : (fun x : EuclideanSpace ℝ (Fin 1) ↦
            -(1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
          ext x; ring
        rw [hzero]
        exact convexOn_const 0 convex_univ
      have h1 := strongConvexOn_proxObj_of_isWeaklyConvex (γ := 2) hwc z
      norm_num at h1
      exact h1
    · change StrongConvexOn Set.univ 1 (proxObj (f 1) z 2)
      have hnorm_sc : StrongConvexOn Set.univ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) := by
        have h0wc : NonsmoothOptimization.IsWeaklyConvex 0
            (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) := by
          rw [NonsmoothOptimization.isWeaklyConvex_iff]
          simpa using convexOn_const (0 : ℝ) convex_univ
        have h0 := strongConvexOn_proxObj_of_isWeaklyConvex (γ := 2) h0wc 0
        have hfn : proxObj (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) 0 2 =
            fun x ↦ ‖x‖ ^ 2 := by
          ext x; simp [proxObj_def]
        rw [hfn, sub_zero] at h0
        exact h0
      have hwc : NonsmoothOptimization.IsWeaklyConvex 1 (f 1) := by
        rw [NonsmoothOptimization.isWeaklyConvex_iff, hf1_eq]
        have hpos : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2) =
            fun x ↦ (3 / 2 : ℝ) * ‖x‖ ^ 2 := by
          ext x; ring
        rw [hpos]
        exact (hnorm_sc.convexOn (fun _ ↦ by positivity)).smul (by norm_num)
      have h1 := strongConvexOn_proxObj_of_isWeaklyConvex (γ := 2) hwc z
      norm_num at h1
      exact h1
  have hcont : ∀ i : Fin 2, Continuous (f i) := by
    intro i
    fin_cases i
    · change Continuous (f 0); rw [hf0_eq]; exact continuous_const.mul (continuous_norm.pow 2)
    · change Continuous (f 1); rw [hf1_eq]; exact continuous_norm.pow 2
  have hex_uniq : ∃! yMin : EuclideanSpace ℝ (Fin 1), IsMinOn (lowerLevelObj f z 2) Set.univ yMin :=
    existsUnique_isMinOn_lowerLevel (by norm_num : (0 : ℝ) < ∑ _i : Fin 2, (1 : ℝ)) hsc hcont
  have hll_formula : ∀ a : ℝ,
      lowerLevelObj f z 2 (vec1 a) = (5 / 2 : ℝ) * (a - 4 / 5) ^ 2 + 2 / 5 := fun a ↦ by
      simp only [lowerLevelObj_def, Fin.sum_univ_two, proxObj_def, hf0_eq, hf1_eq, z, vec1_sub,
        norm_vec1_sq]
      ring
  have hmin_yStar : IsMinOn (lowerLevelObj f z 2) Set.univ yStar := by
    intro w _
    have hw_a : w = vec1 (w.ofLp 0) := by ext j; fin_cases j; rfl
    rw [hw_a]
    change lowerLevelObj f z 2 (vec1 (4 / 5)) ≤ lowerLevelObj f z 2 (vec1 (w.ofLp 0))
    rw [hll_formula (w.ofLp 0), hll_formula (4 / 5)]
    nlinarith [sq_nonneg (w.ofLp 0 - 4 / 5)]
  have hasGrad_f0 : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ -(1 / 2 : ℝ) * ‖w‖ ^ 2) (-x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    have hneg := (hasGradientAt_half_norm_sq x).hasFDerivAt.neg
    have hfn : (-fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) =
        fun w ↦ -(1 / 2 : ℝ) * ‖w‖ ^ 2 := by
      ext w
      simp only [Pi.neg_apply]
      ring
    rwa [hfn] at hneg
  have hdiff_f : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)), DifferentiableAt ℝ (f i) x := by
    intro i x
    fin_cases i
    · change DifferentiableAt ℝ (f 0) x; rw [hf0_eq]
      exact (hasGrad_f0 x).differentiableAt
    · change DifferentiableAt ℝ (f 1) x; rw [hf1_eq]
      have h1 : HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2) ((2 : ℝ) • x) x := by
        rw [hasGradientAt_iff_hasFDerivAt, map_smul]
        have hsmul := (hasGradientAt_half_norm_sq x).hasFDerivAt.const_smul (2 : ℝ)
        have hfn : ((2 : ℝ) • fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) =
            fun w ↦ ‖w‖ ^ 2 := by
          ext w
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rwa [hfn] at hsmul
      exact h1.differentiableAt
  have hgrad_f0 : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ (f 0) x = -x := fun x ↦ by
    rw [hf0_eq]; exact (hasGrad_f0 x).gradient
  have hgrad_f1 : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ (f 1) x = (2 : ℝ) • x := fun x ↦ by
    rw [hf1_eq]; exact gradient_norm_sq x
  have hkkt : IsLowerLevelKKT f z 2 yStar lamStar := by
    rw [isLowerLevelKKT_iff]
    refine ⟨fun i ↦ hdiff_f i yStar, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change ∇ (proxObj (f 0) z 2) yStar + lamStar 0 = 0
        rw [gradient_proxObj 2 (hdiff_f 0 yStar), hgrad_f0]
        ext j
        simp only [yStar, z, lamStar, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        change -(4 / 5 : ℝ) + 2 * (4 / 5 - 1) + (vec1 (6 / 5)) j = 0
        simp only [vec1_apply]
        norm_num
      · change ∇ (proxObj (f 1) z 2) yStar + lamStar 1 = 0
        rw [gradient_proxObj 2 (hdiff_f 1 yStar), hgrad_f1]
        ext j
        simp only [yStar, z, lamStar, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        change 2 * (4 / 5 : ℝ) + 2 * (4 / 5 - 1) + (vec1 (-6 / 5)) j = 0
        simp only [vec1_apply]
        norm_num
    · simp only [Fin.sum_univ_two, lamStar]
      ext j
      change (vec1 (6 / 5)) j + (vec1 (-6 / 5)) j = 0
      simp only [vec1_apply]
      norm_num
  have hxAlg0 : xAlg 0 = vec1 (4 / 3) := by
    simp only [xAlg, localStepCadmm_apply, sub_self, smul_zero, zero_sub, hgrad_f0, neg_neg, z,
      vec1_smul, vec1_add]
    norm_num
  have hxAlg1 : xAlg 1 = vec1 (1 / 3) := by
    simp only [xAlg, localStepCadmm_apply, sub_self, smul_zero, zero_sub, hgrad_f1, z, vec1_smul,
      vec1_neg, vec1_add]
    norm_num
  have hyAdmm : yAdmm = vec1 (5 / 6) := by
    rw [show yAdmm = consensusStepCadmm 3 0 z xAlg (fun _ ↦ 0) from rfl, consensusStepCadmm_def]
    simp only [Fintype.card_fin, Nat.cast_ofNat, zero_smul, zero_add, add_zero, Fin.sum_univ_two,
      hxAlg0, hxAlg1, vec1_smul, vec1_add]
    norm_num
  have hgCal0 : gCal 0 = vec1 (-1) := by
    simp only [gCal, approxSubgrad_apply, B, z, hxAlg0, mulVecLp_smul_matrix, mulVecLp_one_vec1,
      vec1_sub, vec1_smul, sub_zero]
    norm_num
  have hgCal1 : gCal 1 = vec1 2 := by
    simp only [gCal, approxSubgrad_apply, B, z, hxAlg1, mulVecLp_smul_matrix, mulVecLp_one_vec1,
      vec1_sub, vec1_smul, sub_zero]
    norm_num
  have hyCal : yCal = vec1 (2 / 3) := by
    rw [show yCal = consensusStepCaladin B gCal 0 z xAlg from rfl, consensusStepCaladin_def]
    have hmat : (∑ i : Fin 2, B i) + (0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp only [Fin.sum_univ_two, B, zero_smul, add_zero]
      ext a b
      fin_cases a; fin_cases b
      simp; norm_num
    rw [hmat, mulVecLp_smul_one_inv (by norm_num : (6 : ℝ) ≠ 0)]
    simp only [zero_smul, zero_add, Fin.sum_univ_two, B, hxAlg0, hxAlg1, hgCal0, hgCal1,
      mulVecLp_smul_matrix, mulVecLp_one_vec1, vec1_smul, vec1_sub, vec1_add]
    norm_num
  have hcadmm : IsCadmmProxLowerStep f z 2 3 0 z (fun _ ↦ 0) σ xAlg yAdmm lamAdmm
      (updatePenaltySigma σ lamAdmm) := by
    rw [isCadmmProxLowerStep_def]
    exact ⟨rfl, rfl, fun _ ↦ by simp [lamAdmm], rfl⟩
  have hcaladin : IsCaladinProxLowerStep f z 2 0 B z (fun _ ↦ 0) σ xAlg gCal yCal lamCal
      (updatePenaltySigma σ lamCal) := by
    rw [isCaladinProxLowerStep_def]
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    rw [show B = fun _ ↦ (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl,
      localStepCaladin_smul_one_eq_localStepCadmm f z 2 (by norm_num : (3 : ℝ) ≠ 0)]
  have hdec_yStar : lowerLevelObj f z 2 yStar < lowerLevelObj f z 2 z := by
    dsimp only [yStar, z]
    rw [hll_formula (4 / 5), hll_formula 1]
    norm_num
  have hdec_yAdmm : lowerLevelObj f z 2 yAdmm < lowerLevelObj f z 2 z := by
    rw [hyAdmm]
    dsimp only [z]
    rw [hll_formula (5 / 6), hll_formula 1]
    norm_num
  have hdec_yCal : lowerLevelObj f z 2 yCal < lowerLevelObj f z 2 z := by
    rw [hyCal]
    dsimp only [z]
    rw [hll_formula (2 / 3), hll_formula 1]
    norm_num
  exact ⟨hnonconv, hsc, hex_uniq, hmin_yStar, hkkt, hcadmm, hcaladin,
    (theorem_global_convergence_strict σ (by norm_num : (0 : ℝ) < 2) hdec_yStar).1,
    (theorem_global_convergence_strict σ (by norm_num : (0 : ℝ) < 2) hdec_yAdmm).1,
    (theorem_global_convergence_strict σ (by norm_num : (0 : ℝ) < 2) hdec_yCal).1⟩

/-- **Non-smooth joint non-vacuity certificate**: on $\iota = \mathrm{Fin}\,1$,
$\kappa = \mathrm{Fin}\,1$ with the genuinely non-differentiable objective
$f_0(x) = \|x\|_1 + \frac{1}{2}\|x\|^2$, $\gamma = 1$, $B_0 = I_1$, $z^* = 0$,
and exact upper-level proximal-point iterates $z^0 = 3, z^1 = 1, z^k = 0$ ($k \ge 2$):
1. $f_0$ is not Fréchet differentiable at $0$.
2. $(0, 0)$ satisfies non-smooth Clarke lower-level KKT optimality `IsLowerLevelKKTClarke`.
3. From $(y, \lambda) = (2, 0)$ with exact local proximal minimizer $x_0^+ = \frac{1}{3}$,
   non-smooth Theorem 3 (`theorem_lyapunov_strict_decrease_of_strongConvex_of_isMinOn`) yields
   strict Lyapunov decrease $\mathcal{L}(y^+, \lambda^+) < \mathcal{L}(y, \lambda)$ and preserves
   $\sum_i \lambda_i^+ = 0$.
4. The upper-level iterates satisfy `linear_rate_of_strongConvexOn_lowerLevel_min` with
   $\bar{\delta} = 3$ (contraction factor $\frac{1}{2}$) and converge to $0$.
5. `isConsensusClarkeCritical_of_tendsto_lowerLevel_min` certifies `IsConsensusClarkeCritical f 0`.
-/
theorem nonvacuity_nonsmooth_clarke_and_rate :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ x ↦ l1Norm x + (1 / 2 : ℝ) * ‖x‖ ^ 2
    let zStar : EuclideanSpace ℝ (Fin 1) := 0
    let zSeq : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ match k with | 0 => vec1 3 | 1 => vec1 1 | _ => 0
    let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let y : EuclideanSpace ℝ (Fin 1) := vec1 2
    let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let xPlus : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 (1 / 3)
    let g := approxSubgrad B y xPlus lam
    let yPlus := consensusStepCaladin B g 0 y xPlus
    let lamPlus := consensusDualCaladin B g xPlus yPlus
    ¬ DifferentiableAt ℝ (f 0) 0 ∧
      IsLowerLevelKKTClarke f zStar 1 zStar (fun _ ↦ 0) ∧
      ∑ i : Fin 1, lamPlus i = 0 ∧
      lyapunovFun B zStar (fun _ ↦ 0) yPlus lamPlus < lyapunovFun B zStar (fun _ ↦ 0) y lam ∧
      (∀ k : ℕ, ‖zSeq k - zStar‖ ≤ ((Real.sqrt (1 + 3))⁻¹) ^ k * ‖zSeq 0 - zStar‖) ∧
      Tendsto zSeq atTop (nhds zStar) ∧
      IsConsensusClarkeCritical f zStar := by
  dsimp only
  set f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ x ↦ l1Norm x + (1 / 2 : ℝ) * ‖x‖ ^ 2
  set zStar : EuclideanSpace ℝ (Fin 1) := 0
  set zSeq : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ match k with | 0 => vec1 3 | 1 => vec1 1 | _ => 0
  set B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  set y : EuclideanSpace ℝ (Fin 1) := vec1 2
  set lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set xPlus : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 (1 / 3)
  set g := approxSubgrad B y xPlus lam
  set yPlus := consensusStepCaladin B g 0 y xPlus
  set lamPlus := consensusDualCaladin B g xPlus yPlus
  have hnorm_sq : ∀ w : EuclideanSpace ℝ (Fin 1), ‖w‖ ^ 2 = (w 0) ^ 2 := fun w ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, RCLike.inner_apply, conj_trivial, sq]
  have hl1_eq : ∀ w : EuclideanSpace ℝ (Fin 1), l1Norm w = |w 0| := fun w ↦ by
    simp [l1Norm_def]
  have hnotdiff : ¬ DifferentiableAt ℝ (f 0) 0 := by
    intro hdiff
    have hline : HasDerivAt (fun t : ℝ ↦ t • vec1 1) (vec1 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (vec1 1)
    have hfd : HasFDerivAt (f 0) (fderiv ℝ (f 0) 0) ((0 : ℝ) • vec1 1) := by
      simpa using hdiff.hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (f 0 (t • vec1 1) - f 0 0))
        (𝓝[≠] 0) (𝓝 ((fderiv ℝ (f 0) 0) (vec1 1))) := by
      simpa only [Function.comp_apply, zero_add, zero_smul] using
        hasDerivAt_iff_tendsto_slope_zero.mp hcomp
    have hval : ∀ t : ℝ, f 0 (t • vec1 1) = |t| + (1 / 2 : ℝ) * t ^ 2 := fun t ↦ by
      simp only [f, vec1_smul, mul_one, hl1_eq, hnorm_sq, vec1_apply]
    have hval0 : f 0 0 = 0 := by
      simp [f]
    have hright : Tendsto (fun t : ℝ ↦ t⁻¹ • (f 0 (t • vec1 1) - f 0 0))
        (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      have hfun : (fun t : ℝ ↦ t⁻¹ • (f 0 (t • vec1 1) - f 0 0)) =ᶠ[𝓝[>] 0]
          fun t : ℝ ↦ (1 : ℝ) + (1 / 2 : ℝ) * t := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp only [hval, hval0, sub_zero, smul_eq_mul, abs_of_pos ht]
        field_simp [ht.ne']
      have h0 : Tendsto (fun t : ℝ ↦ (1 : ℝ) + (1 / 2 : ℝ) * t) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
        have h : Tendsto (fun t : ℝ ↦ (1 : ℝ) + (1 / 2 : ℝ) * t) (𝓝 (0 : ℝ))
            (𝓝 ((1 : ℝ) + (1 / 2 : ℝ) * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
        simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      exact h0.congr' hfun.symm
    have hleft : Tendsto (fun t : ℝ ↦ t⁻¹ • (f 0 (t • vec1 1) - f 0 0))
        (𝓝[<] 0) (𝓝 (-1 : ℝ)) := by
      have hfun : (fun t : ℝ ↦ t⁻¹ • (f 0 (t • vec1 1) - f 0 0)) =ᶠ[𝓝[<] 0]
          fun t : ℝ ↦ (-1 : ℝ) + (1 / 2 : ℝ) * t := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
        simp only [hval, hval0, sub_zero, smul_eq_mul, abs_of_neg ht]
        field_simp [ht.ne]
      have h0 : Tendsto (fun t : ℝ ↦ (-1 : ℝ) + (1 / 2 : ℝ) * t) (𝓝[<] 0) (𝓝 (-1 : ℝ)) := by
        have h : Tendsto (fun t : ℝ ↦ (-1 : ℝ) + (1 / 2 : ℝ) * t) (𝓝 (0 : ℝ))
            (𝓝 ((-1 : ℝ) + (1 / 2 : ℝ) * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
        simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
      exact h0.congr' hfun.symm
    have hsub_gt : (Set.Ioi (0 : ℝ)) ⊆ ({(0 : ℝ)}ᶜ) := fun _ ht ↦ ne_of_gt ht
    have hsub_lt : (Set.Iio (0 : ℝ)) ⊆ ({(0 : ℝ)}ᶜ) := fun _ ht ↦ ne_of_lt ht
    have hd1 : (fderiv ℝ (f 0) 0) (vec1 1) = 1 :=
      tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 hsub_gt)) hright
    have hd2 : (fderiv ℝ (f 0) 0) (vec1 1) = -1 :=
      tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 hsub_lt)) hleft
    linarith
  have hl1_conv : ConvexOn ℝ Set.univ (l1Norm : EuclideanSpace ℝ (Fin 1) → ℝ) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
    calc l1Norm (a • u + b • v) ≤ l1Norm (a • u) + l1Norm (b • v) := l1Norm_add_le _ _
      _ = a • l1Norm u + b • l1Norm v := by
        rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul, smul_eq_mul]
  have hcont : ∀ i : Fin 1, Continuous (f i) := fun _ ↦ by
    have hl1_cont : Continuous (l1Norm : EuclideanSpace ℝ (Fin 1) → ℝ) := by
      have heq : (l1Norm : EuclideanSpace ℝ (Fin 1) → ℝ) = fun w ↦ |w 0| := funext hl1_eq
      rw [heq]
      exact continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    exact hl1_cont.add (continuous_const.mul (continuous_norm.pow 2))
  have hsc_sum : StrongConvexOn Set.univ 1 (fun w ↦ ∑ i : Fin 1, f i w) := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun w : EuclideanSpace ℝ (Fin 1) ↦
        (∑ i : Fin 1, f i w) - (1 / 2 : ℝ) * ‖w‖ ^ 2) = l1Norm := by
      ext w
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, f]
      ring
    rw [heq]
    exact hl1_conv
  have hwc : ∀ i : Fin 1, NonsmoothOptimization.IsWeaklyConvex 0 (f i) := fun i ↦ by
    fin_cases i
    rw [NonsmoothOptimization.isWeaklyConvex_iff]
    have hconv_f : ConvexOn ℝ Set.univ (f 0) := by
      have h1 := hsc_sum.convexOn (fun r ↦ by positivity)
      simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using h1
    simpa only [zero_div, zero_mul, add_zero] using hconv_f
  have hsc_prox : ∀ i : Fin 1, StrongConvexOn Set.univ 2 (proxObj (f i) zStar 1) := fun i ↦ by
    fin_cases i
    rw [strongConvexOn_iff_convex]
    have heq : (fun w : EuclideanSpace ℝ (Fin 1) ↦
        proxObj (f 0) zStar 1 w - (2 / 2 : ℝ) * ‖w‖ ^ 2) = l1Norm := by
      ext w
      simp only [proxObj_def, f, zStar, sub_zero]
      ring
    rw [heq]
    exact hl1_conv
  have hkkt : IsLowerLevelKKTClarke f zStar 1 zStar (fun _ ↦ 0) := by
    rw [isLowerLevelKKTClarke_iff]
    refine ⟨fun i ↦ ?_, by simp⟩
    fin_cases i
    have hmin0 : IsMinOn (fun w : EuclideanSpace ℝ (Fin 1) ↦
        proxObj (f 0) zStar 1 w + ⟪(0 : EuclideanSpace ℝ (Fin 1)), w⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (B 0) (w - 0)) Set.univ 0 := by
      intro w _
      change proxObj (f 0) zStar 1 0 + ⟪(0 : EuclideanSpace ℝ (Fin 1)), 0⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (B 0) (0 - 0) ≤
        proxObj (f 0) zStar 1 w + ⟪(0 : EuclideanSpace ℝ (Fin 1)), w⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (B 0) (w - 0)
      simp only [proxObj_def, f, zStar, B, sub_zero, l1Norm_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, inner_zero_left,
        quadForm_one]
      have hl1_nn : 0 ≤ l1Norm w := l1Norm_nonneg w
      nlinarith [sq_nonneg ‖w‖]
    have hsub0 := neg_add_mulVecLp_mem_clarkeGradSet_of_isMinOn
      (B := B 0) (Matrix.PosDef.one.isHermitian)
      ((hsc_prox 0).convexOn (fun r ↦ by positivity)) (hcont 0).continuousAt hmin0
    simpa only [sub_self, mulVecLp_zero, add_zero, neg_zero] using hsub0
  have hmin_local : ∀ i : Fin 1, IsMinOn (fun w : EuclideanSpace ℝ (Fin 1) ↦
      proxObj (f i) zStar 1 w + ⟪lam i, w⟫_ℝ + (1 / 2 : ℝ) * quadForm (B i) (w - y))
    Set.univ (xPlus i) := fun i ↦ by
    fin_cases i
    intro w _
    change proxObj (f 0) zStar 1 (xPlus 0) + ⟪lam 0, xPlus 0⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (B 0) (xPlus 0 - y) ≤
      proxObj (f 0) zStar 1 w + ⟪lam 0, w⟫_ℝ + (1 / 2 : ℝ) * quadForm (B 0) (w - y)
    simp only [proxObj_def, f, zStar, lam, B, sub_zero, inner_zero_left, add_zero, quadForm_one,
      xPlus, y, vec1_sub, hnorm_sq, hl1_eq, PiLp.sub_apply, vec1_apply]
    have h1 : w 0 ≤ |w 0| := le_abs_self (w 0)
    have h2 : |(1 / 3 : ℝ)| = 1 / 3 := by norm_num
    rw [h2]
    nlinarith [sq_nonneg (w 0 - 1 / 3)]
  have hlyap := theorem_lyapunov_strict_decrease_of_strongConvex_of_isMinOn
    (f := f) (z := zStar) (γ := 1) (B := B) (μ := fun _ ↦ 2)
    (fun _ ↦ Matrix.PosDef.one) (by simp [lam]) hkkt rfl rfl rfl hcont hmin_local hsc_prox
    (fun _ ↦ by norm_num)
  have hlyap_lt : lyapunovFun B zStar (fun _ ↦ 0) yPlus lamPlus <
      lyapunovFun B zStar (fun _ ↦ 0) y lam := by
    have hdec := hlyap.2.1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, xPlus, zStar,
      sub_zero, norm_vec1_sq] at hdec
    linarith
  have hminStar : IsMinOn (fun w ↦ ∑ i : Fin 1, f i w) Set.univ zStar := by
    intro w _
    change ∑ i : Fin 1, f i zStar ≤ ∑ i : Fin 1, f i w
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, f, zStar,
      l1Norm_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    have hl1_nn : 0 ≤ l1Norm w := l1Norm_nonneg w
    nlinarith [sq_nonneg ‖w‖]
  have hminSeq : ∀ k : ℕ, IsMinOn (lowerLevelObj f (zSeq k) 1) Set.univ (zSeq (k + 1)) := by
    intro k w _
    change lowerLevelObj f (zSeq k) 1 (zSeq (k + 1)) ≤ lowerLevelObj f (zSeq k) 1 w
    rw [lowerLevelObj_eq_add_half_mul, lowerLevelObj_eq_add_half_mul]
    match k with
    | 0 =>
      simp only [zSeq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Fintype.card_fin, Nat.cast_one, f, vec1_sub, hnorm_sq, hl1_eq, PiLp.sub_apply, vec1_apply]
      have habs : w 0 ≤ |w 0| := le_abs_self (w 0)
      have h1 : |(1 : ℝ)| = 1 := by norm_num
      rw [h1]
      nlinarith [sq_nonneg (w 0 - 1)]
    | 1 =>
      simp only [zSeq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Fintype.card_fin, Nat.cast_one, f, zero_sub, norm_neg, hnorm_sq, hl1_eq, PiLp.sub_apply,
        PiLp.zero_apply, vec1_apply, abs_zero]
      have habs : w 0 ≤ |w 0| := le_abs_self (w 0)
      nlinarith [sq_nonneg (w 0)]
    | n + 2 =>
      simp only [zSeq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Fintype.card_fin, Nat.cast_one, f, sub_zero, l1Norm_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      have hl1_nn : 0 ≤ l1Norm w := l1Norm_nonneg w
      nlinarith [sq_nonneg ‖w‖]
  have hrate := linear_rate_of_strongConvexOn_lowerLevel_min
    (f := f) (S := Set.univ) (zSeq := zSeq) (zStar := zStar) (γ := 1) (μ := 1)
    zero_lt_one zero_lt_one hsc_sum (Set.mem_univ _) hminStar (fun _ ↦ Set.mem_univ _) hminSeq
  have hδ_eq : (2 : ℝ) * 1 / ((Fintype.card (Fin 1) : ℝ) * 1) +
      (1 / ((Fintype.card (Fin 1) : ℝ) * 1)) ^ 2 = 3 := by
    simp only [Fintype.card_fin, Nat.cast_one]
    norm_num
  have hrate_bound : ∀ k : ℕ,
      ‖zSeq k - zStar‖ ≤ ((Real.sqrt (1 + 3))⁻¹) ^ k * ‖zSeq 0 - zStar‖ := by
    simpa only [hδ_eq] using hrate.2.1
  have hcrit : IsConsensusClarkeCritical f zStar :=
    isConsensusClarkeCritical_of_tendsto_lowerLevel_min (γ := 1) (μ := fun _ ↦ 0)
      hrate.2.2 hcont hwc (by simp) hminSeq
  exact ⟨hnotdiff, hkkt, hlyap.1, hlyap_lt, hrate_bound, hrate.2.2, hcrit⟩

end NonVacuity

end Papers.arxiv_2309_02660
