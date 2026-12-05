module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Jingzhe Wang, Xiaohua Zhou, Yijie
   Mao, "A Bi-level Globalization Strategy for Non-convex Consensus ADMM and ALADIN",
   arXiv:2309.02660, https://arxiv.org/abs/2309.02660. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_02660/README.md.
-/

public import Papers.arxiv_2309_02660.GlobalConvergence
public import Papers.arxiv_2309_02660.LowerLevelLyapunov
public import Papers.arxiv_2309_02660.LowerLevelMerit
public import Mathlib.Order.Filter.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Bi-level Consensus ADMM and ALADIN: Errata Counterexamples and Non-Vacuity

Concrete Lean 4 counterexamples and intended-domain non-vacuity certificates for
Xu Du, Jingzhe Wang, Xiaohua Zhou, and Yijie Mao, *"A Bi-level Globalization Strategy for
Non-convex Consensus ADMM and ALADIN"* (`arXiv:2309.02660`):

1. **Theorem 3 counterexample when $\beta > 0$
   (`erratum_lyapunov_increases_of_pos_beta`)**: even with exact proximal local minimization
   and $\lambda = 0$, the consensus proximal weight $\beta = 5 > 0$ violates
   $\sum_i \lambda_i^+ = 0$ in Appendix E (`\eqref{eq: lam}`), causing $\mathcal{L}(y, \lambda)$
   to strictly increase from $1$ to $149/81$.
2. **Theorem 3 counterexample for Algorithm 1's linearized local step
   (`erratum_lyapunov_increases_of_linearized_step`)**: even at $\beta = 0$, the linearized local
   step `\eqref{eq: local update}` (`localStepCaladin`) overshoots when $\gamma = 3 > 1 = B_0$,
   causing $\mathcal{L}(y, \lambda)$ to strictly increase from $1$ to $49$.
3. **Theorem 2 strict-inequality counterexample at consensus
   (`erratum_theorem_decrease2_at_consensus`)**: when $x_i^+ = y^+ = 0$ so $\Delta\tilde{x} = 0$,
   the directional derivative $\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}]$ equals $0$
   rather than being strictly negative, even when $\sigma_i = 1 > 0 = \|\lambda_i^+\|_\infty$.
4. **Joint intended-domain non-vacuity (`nonvacuity_joint_intended_domain`)**: concrete
   non-convex 2-agent quadratic instance ($f_0(x) = -\frac{1}{2}\|x\|^2$, $f_1(x) = \|x\|^2$,
   $\gamma = 2 > 1$) simultaneously satisfying weak convexity / proximal strong convexity,
   unique lower-level global minimization, lower-level KKT conditions, CADMM-Prox and
   CALADIN-Prox lower-level steps ($y_{\mathrm{admm}} = \frac{5}{6}$ vs.
   $y_{\mathrm{aladin}} = \frac{2}{3}$, Remark 2), and strict upper-level merit decrease.

## Main declarations

- `vec1`.
- `erratum_lyapunov_increases_of_pos_beta`.
- `erratum_lyapunov_increases_of_linearized_step`.
- `erratum_theorem_decrease2_at_consensus`.
- `nonvacuity_joint_intended_domain`.
-/

@[expose] public section

namespace Papers.arxiv_2309_02660

open Filter Matrix Set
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
$x_0^+ = \frac{1}{3}$, the consensus QP step `\eqref{eq: y_ALADIN}` produces $y^+ = \frac{7}{9}$ and
$\lambda_0^+ = -\frac{10}{9}$, strictly increasing the Lyapunov function `\eqref{eq: lya}` from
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
$(y, \lambda) = (1, 0)$, Algorithm 1's linearized step `\eqref{eq: local update}`
(`localStepCaladin`) yields $x_0^+ = -3$, $g_0 = 4$, $y^+ = -7$, and $\lambda_0^+ = 0$,
increasing the Lyapunov function `\eqref{eq: lya}` from $1$ to $49$. -/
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
  refine ⟨hkkt, ⟨rfl, rfl, rfl, rfl, rfl⟩, hL0, hL1, ?_⟩
  rw [hL0, hL1]
  norm_num

private lemma dirDeriv_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Λ : E → ℝ) (ξ : E) :
    dirDeriv Λ ξ 0 = 0 := by
  have _ : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot (le_refl 0)
  have h0 : (fun t : ℝ ↦ (Λ (ξ + t • (0 : E)) - Λ ξ) / t) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext t; simp
  rw [dirDeriv_def, h0]
  exact (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq

/-- **Counterexample 3 to Theorem 2 at consensus**:
when $x_0^+ = y^+ = 0$ so that $\Delta\tilde{x} = y^+ - x^+ = 0$, the directional derivative
$\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}]$ equals $0$ rather than $< 0$, even when
$\sigma_0 = 1 > 0 = \|\lambda_0^+\|_\infty$ (`\eqref{eq: condition}`). -/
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
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp [hlamPlus0]
  · rw [hinc, dirDeriv_zero]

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
      (updatePenaltySigma σ lamAdmm) :=
    ⟨rfl, rfl, fun _ ↦ by simp [lamAdmm], rfl⟩
  have hcaladin : IsCaladinProxLowerStep f z 2 0 B z (fun _ ↦ 0) σ xAlg gCal yCal lamCal
      (updatePenaltySigma σ lamCal) := by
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

end NonVacuity

end Papers.arxiv_2309_02660
