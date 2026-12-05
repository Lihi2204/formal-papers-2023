module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Doheon Kim, Seok-Bae Yun,
   "On the convergence result of the gradient-push algorithm on directed graphs with constant
   stepsize", arXiv:2302.08779, https://arxiv.org/abs/2302.08779. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Papers.arxiv_2302_08779.KroneckerNorm
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Gradient-Push Dynamics, Weighted Consensus, and Optimizer-Distance Descent

This module formalizes the gradient-push algorithm (`\eqref{eq-2-1}`/`\eqref{eq-2-2}`), the
weighted consensus estimates of Section 5, and the
optimizer-distance estimates of Section 6 of Choi–Kim–Yun
(`arXiv:2302.08779`).

## Main declarations

- `Papers.arxiv_2302_08779.totalObjective`, `Papers.arxiv_2302_08779.totalGrad`,
  `Papers.arxiv_2302_08779.avgObjective`, `Papers.arxiv_2302_08779.avgGrad`,
  `Papers.arxiv_2302_08779.minimizer`.
- `Papers.arxiv_2302_08779.gpTriple`, `Papers.arxiv_2302_08779.xSeq`,
  `Papers.arxiv_2302_08779.wSeq`, `Papers.arxiv_2302_08779.zSeq`.
- `Papers.arxiv_2302_08779.piKronNorm_zSeq_sub_avg_le`.
- `Papers.arxiv_2302_08779.consensusCoeffD1`, `Papers.arxiv_2302_08779.consensusCoeffD2`,
  `Papers.arxiv_2302_08779.piKronNorm_wSeq_succ_sub_le` (`\label{lem-3-2}` / `\eqref{eq-3-1}`).
- `Papers.arxiv_2302_08779.inner_grad_sub_ge_nesterov`.
- `Papers.arxiv_2302_08779.norm_avgVec_wSeq_succ_sub_le_total` and
  `Papers.arxiv_2302_08779.norm_avgVec_wSeq_succ_sub_le_avg` (`\label{lem-4-1}` /
  `\eqref{eq-3-2}`).

## Source correspondence

- `Near_DGD-Direct_gp-version11.tex`:
  - `\eqref{goal}` (line 115), `(F1)`–`(F2)` (lines 447–457): `totalObjective`,
    `existsUnique_minimizer`, `minimizer`.
  - `\eqref{eq-2-1}` & `\eqref{eq-2-2}` (lines 227–251): `gpTriple`, `xSeq`, `wSeq`, `zSeq`.
  - Section 5, Lemma `\label{lem-2-5}` (line 564): `piKronNorm_zSeq_sub_avg_le`.
  - Section 5, Proposition `\label{lem-3-2}` (`\eqref{eq-3-1}`, line 613):
    `piKronNorm_wSeq_succ_sub_le`.
  - Section 6, Lemma `\label{lem-2-3}` (line 725): `inner_grad_sub_ge_nesterov`.
  - Section 6, Proposition `\label{lem-4-1}` (`\eqref{eq-3-2}`, line 733):
    `norm_avgVec_wSeq_succ_sub_le_total` (for $f = \sum_{i = 1}^n f_i$ with repaired rate
    $\gamma_n = \frac{\beta L}{\beta + n L}$ and stepsize $\alpha \le \frac{2 n}{n L + \beta}$)
    and `norm_avgVec_wSeq_succ_sub_le_avg` (for the normalized objective
    $f_{\mathrm{avg}} = \frac{1}{n} \sum_{i = 1}^n f_i$ matching lines 404 and 764–781 verbatim
    with $\gamma = \frac{\beta L}{\beta + L}$ and $\alpha \le \frac{2}{L + \beta}$).

## Formalization Notes

- Section 6, Proposition `\label{lem-4-1}` (lines 733–783): `\eqref{eq-3-3}` shows that $\bar w$
  takes an $\frac{\alpha}{n}$-step along $\sum_{i = 1}^n \nabla f_i$, whereas line 764 writes
  $\bar w(t) - w_* - \alpha \nabla f(\bar w(t))$ as if
  $\nabla f = \frac{1}{n}\sum_{i = 1}^n \nabla f_i$ (matching Section 9's normalized objectives
  $f = \frac{1}{n}\sum_j f_j$). Under the unnormalized convention `\eqref{goal}`
  ($f = \sum_{i = 1}^n f_i$ $\beta$-strongly convex, each $f_i$ $L$-smooth), $f$ is $(n L)$-smooth
  and $\frac{1}{n} f$ is $(\beta / n)$-strongly convex and $L$-smooth, so the exact contraction
  rate in `\eqref{eq-3-4}` is $\gamma_n = \frac{\beta L}{\beta + n L}$ with step bound
  $\alpha \le \frac{2 n}{\beta + n L}$; moreover $\gamma = \frac{\beta L}{\beta + L}$ need not lie
  in $(0, 1)$ when $\beta, L > 1$ (e.g. $\beta = L = 4$ gives $\gamma = 2$). Both the repaired
  unnormalized form and the verbatim normalized-objective form are proved here, with
  counterexamples in `Papers/arxiv_2302_08779/ErrataAndWitnesses.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2302_08779

open Finset Matrix Set TauCeti
open scoped BigOperators InnerProductSpace

section MinimizerAndNesterov

variable {d : ℕ}

/-- Existence and uniqueness of the global minimizer $w_*$ of a $\beta$-strongly convex function
$f : \mathbb{R}^d \to \mathbb{R}$ (`\beta > 0`, line 457). -/
theorem existsUnique_minimizer {β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hβ : 0 < β) (hf : StrongConvexOn univ β f) :
    ∃! wStar : EuclideanSpace ℝ (Fin d), IsMinOn f univ wStar :=
  PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hβ hf

/-- Unique global minimizer $w_* \in \mathbb{R}^d$ of a $\beta$-strongly convex objective $f$
(`0 < β`). -/
noncomputable def minimizer {β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hβ : 0 < β) (hf : StrongConvexOn univ β f) : EuclideanSpace ℝ (Fin d) :=
  (existsUnique_minimizer hβ hf).choose

theorem minimizer_isMinOn {β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hβ : 0 < β) (hf : StrongConvexOn univ β f) :
    IsMinOn f univ (minimizer hβ hf) :=
  (existsUnique_minimizer hβ hf).choose_spec.1

theorem eq_minimizer_of_isMinOn {β : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hβ : 0 < β) (hf : StrongConvexOn univ β f) {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsMinOn f univ x) :
    x = minimizer hβ hf :=
  (existsUnique_minimizer hβ hf).choose_spec.2 x hx

theorem grad_minimizer_eq_zero {β L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ : 0 < β) (hf : StrongConvexOn univ β f) (hsmooth : HasLipschitzGrad L f g) :
    g (minimizer hβ hf) = 0 :=
  hsmooth.grad_eq_zero_of_isMin (minimizer_isMinOn hβ hf)

/-- Coercivity inequality for $\beta$-strongly convex and $L$-smooth functions (`\label{lem-2-3}`,
lines 725–731): if $f : \mathbb{R}^d \to \mathbb{R}$ is $\beta$-strongly convex (`0 < β`) and
$L$-smooth (`0 < L`, `HasLipschitzGrad L f g`), then
$\langle \nabla f(x) - \nabla f(y), x - y \rangle \ge \frac{L \beta}{L + \beta} \|x - y\|^2
+ \frac{1}{L + \beta} \|\nabla f(x) - \nabla f(y)\|^2$ for all $x, y \in \mathbb{R}^d$. -/
theorem inner_grad_sub_ge_nesterov {β L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ : 0 < β) (hL : 0 < L) (hf : StrongConvexOn univ β f)
    (hsmooth : HasLipschitzGrad L f g) (x y : EuclideanSpace ℝ (Fin d)) :
    L * β / (L + β) * ‖x - y‖ ^ 2 + 1 / (L + β) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
  have h := nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hβ hL hf hsmooth x y
  simpa only [mul_comm β L, add_comm β L] using h

/-- Exact gradient-step contraction derived directly from `\label{lem-2-3}` following lines
762–781: if $f$ is $\beta$-strongly convex and $M$-smooth (`0 < β`, `0 < M`), $g(w_*) = 0$, and
$0 \le \alpha \le \frac{2}{M + \beta}$, then
$\|x - w_* - \alpha g(x)\| \le (1 - \frac{\beta M}{M + \beta} \alpha) \|x - w_*\|$. -/
theorem norm_sub_grad_step_le_harmonic {β M α : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ : 0 < β) (hM : 0 < M) (hf : StrongConvexOn univ β f)
    (hsmooth : HasLipschitzGrad M f g) {wStar : EuclideanSpace ℝ (Fin d)}
    (hwStar : g wStar = 0) (hα0 : 0 ≤ α) (hα : α ≤ 2 / (M + β))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - wStar - α • g x‖ ≤ (1 - (β * M / (M + β)) * α) * ‖x - wStar‖ := by
  let γ : ℝ := β * M / (M + β)
  have hsum_pos : 0 < M + β := add_pos hM hβ
  have hγ_pos : 0 < γ := div_pos (mul_pos hβ hM) hsum_pos
  have h2γ_le : 2 * γ ≤ M + β := by
    dsimp only [γ]
    rw [show 2 * (β * M / (M + β)) = (2 * β * M) / (M + β) by ring, div_le_iff₀ hsum_pos]
    nlinarith [sq_nonneg (M - β)]
  have hγα_le_one : γ * α ≤ 1 := by
    have hα_mul : α * (M + β) ≤ 2 := (le_div_iff₀ hsum_pos).mp hα
    nlinarith
  have hnest := inner_grad_sub_ge_nesterov hβ hM hf hsmooth x wStar
  rw [hwStar, sub_zero] at hnest
  have hexp : ‖x - wStar - α • g x‖ ^ 2 =
      ‖x - wStar‖ ^ 2 - 2 * α * ⟪g x, x - wStar⟫_ℝ + α ^ 2 * ‖g x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα0, real_inner_smul_right,
      real_inner_comm (g x) (x - wStar), mul_pow]
    ring
  have hcoeff_grad : α ^ 2 - 2 * α / (M + β) ≤ 0 := by
    have hdiv : α - 2 / (M + β) ≤ 0 := sub_nonpos.mpr hα
    have hprod : α * (α - 2 / (M + β)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0 hdiv
    linarith [show α * (α - 2 / (M + β)) = α ^ 2 - 2 * α / (M + β) by ring]
  have hsq_bound : ‖x - wStar - α • g x‖ ^ 2 ≤ (1 - γ * α) ^ 2 * ‖x - wStar‖ ^ 2 := by
    have h1 : 2 * α * (M * β / (M + β) * ‖x - wStar‖ ^ 2 + 1 / (M + β) * ‖g x‖ ^ 2) ≤
        2 * α * ⟪g x, x - wStar⟫_ℝ := mul_le_mul_of_nonneg_left hnest (by positivity)
    have h2 : (α ^ 2 - 2 * α / (M + β)) * ‖g x‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff_grad (sq_nonneg _)
    have h3 : 0 ≤ (γ * α) ^ 2 * ‖x - wStar‖ ^ 2 := by positivity
    have hγ_eq : M * β / (M + β) = γ := by dsimp [γ]; ring
    rw [hγ_eq] at h1
    calc ‖x - wStar - α • g x‖ ^ 2
        = ‖x - wStar‖ ^ 2 - 2 * α * ⟪g x, x - wStar⟫_ℝ + α ^ 2 * ‖g x‖ ^ 2 := hexp
      _ ≤ ‖x - wStar‖ ^ 2 - 2 * γ * α * ‖x - wStar‖ ^ 2 +
            (α ^ 2 - 2 * α / (M + β)) * ‖g x‖ ^ 2 := by
          have hrw : 2 * α * (γ * ‖x - wStar‖ ^ 2 + 1 / (M + β) * ‖g x‖ ^ 2) =
              2 * γ * α * ‖x - wStar‖ ^ 2 + (2 * α / (M + β)) * ‖g x‖ ^ 2 := by ring
          linarith
      _ ≤ (1 - 2 * γ * α) * ‖x - wStar‖ ^ 2 := by linarith
      _ ≤ (1 - γ * α) ^ 2 * ‖x - wStar‖ ^ 2 := by linarith
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (sub_nonneg.mpr hγα_le_one) (norm_nonneg _))).mp ?_
  simpa [mul_pow] using hsq_bound

end MinimizerAndNesterov

section NetworkConsensusAndDescent

variable {V : Type*} [Fintype V] {d : ℕ}

/-- Unnormalized total objective $f(x) = \sum_{i \in V} f_i(x)$ (`\eqref{goal}`). -/
def totalObjective (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : V, f i x

/-- Sum of local gradients $\sum_{i \in V} \nabla f_i(x)$ of `totalObjective`. -/
def totalGrad (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : V, g i x

/-- Normalized average objective $f_{\mathrm{avg}}(x) = \frac{1}{|V|} \sum_{i \in V} f_i(x)$
(matching lines 404, 764, 980, and 997). -/
noncomputable def avgObjective (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((Fintype.card V : ℝ))⁻¹ * ∑ i : V, f i x

/-- Normalized average gradient $\frac{1}{|V|} \sum_{i \in V} \nabla f_i(x)$. -/
noncomputable def avgGrad (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((Fintype.card V : ℝ))⁻¹ • ∑ i : V, g i x

@[simp]
theorem totalObjective_apply (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    totalObjective f x = ∑ i : V, f i x := rfl

@[simp]
theorem totalGrad_apply (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    totalGrad g x = ∑ i : V, g i x := rfl

@[simp]
theorem avgObjective_apply (f : V → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    avgObjective f x = ((Fintype.card V : ℝ))⁻¹ * ∑ i : V, f i x := rfl

@[simp]
theorem avgGrad_apply (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    avgGrad g x = ((Fintype.card V : ℝ))⁻¹ • ∑ i : V, g i x := rfl

/-- Uniform Lipschitz smoothness modulus $L := \max_{i \in V} L_i > 0$ obtained from heterogeneous
per-agent smoothness constants $L_i > 0$ (`(F1)`, Section 4, lines 447–451). -/
theorem exists_uniform_lipschitz_of_local [Nonempty V] {LLoc : V → ℝ}
    (hpos : ∀ i : V, 0 < LLoc i)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : V, HasLipschitzGrad (LLoc i) (f i) (g i)) :
    let L := Finset.univ.sup' Finset.univ_nonempty LLoc
    0 < L ∧ (∀ i : V, LLoc i ≤ L) ∧ ∀ i : V, HasLipschitzGrad L (f i) (g i) := by
  intro L
  have hle : ∀ i : V, LLoc i ≤ L := fun i ↦ Finset.le_sup' LLoc (Finset.mem_univ i)
  refine ⟨lt_of_lt_of_le (hpos (Classical.arbitrary V)) (hle _), hle, fun i ↦ ?_⟩
  exact (hf i).mono (hle i)

/-- If each $f_i$ has $L$-Lipschitz gradient $g_i$, then $f = \sum_{i \in V} f_i$ has
$(|V| \cdot L)$-Lipschitz gradient $\sum_{i \in V} g_i$. -/
theorem hasLipschitzGrad_totalObjective {L : ℝ} (hL : 0 ≤ L)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : V, HasLipschitzGrad L (f i) (g i)) :
    HasLipschitzGrad ((Fintype.card V : ℝ) * L) (totalObjective f) (totalGrad g) := by
  rw [hasLipschitzGrad_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (∑ i : V, f i)
        (∑ i : V, innerSL ℝ (g i x)) x :=
      HasFDerivAt.sum fun i _ ↦ (hf i).hasFDerivAt x
    have hlin : (∑ i : V, innerSL ℝ (g i x)) = innerSL ℝ (∑ i : V, g i x) :=
      (map_sum (innerSL ℝ) (fun i ↦ g i x) Finset.univ).symm
    rw [hlin] at hsum
    exact hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (Finset.sum_apply z Finset.univ f).symm)
  · calc ‖totalGrad g x - totalGrad g y‖
        = ‖∑ i : V, (g i x - g i y)‖ := by simp [totalGrad, Finset.sum_sub_distrib]
      _ ≤ ∑ i : V, ‖g i x - g i y‖ := norm_sum_le _ _
      _ ≤ ∑ _i : V, L * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ (hf i).lipschitz x y
      _ = (Fintype.card V : ℝ) * L * ‖x - y‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- If each $f_i$ has $L$-Lipschitz gradient $g_i$ (`Nonempty V`), then
$f_{\mathrm{avg}} = \frac{1}{|V|} \sum_{i \in V} f_i$ has $L$-Lipschitz gradient
$\frac{1}{|V|} \sum_{i \in V} g_i$. -/
theorem hasLipschitzGrad_avgObjective [Nonempty V] {L : ℝ} (hL : 0 ≤ L)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : V, HasLipschitzGrad L (f i) (g i)) :
    HasLipschitzGrad L (avgObjective f) (avgGrad g) := by
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htot := hasLipschitzGrad_totalObjective hL hf
  rw [hasLipschitzGrad_iff]
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (htot.hasFDerivAt x).const_smul ((Fintype.card V : ℝ))⁻¹
    have hlin : ((Fintype.card V : ℝ))⁻¹ • innerSL ℝ (totalGrad g x) =
        innerSL ℝ (avgGrad g x) := by
      simp [avgGrad, totalGrad, map_smul]
    rw [hlin] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ rfl)
  · calc ‖avgGrad g x - avgGrad g y‖
        = ((Fintype.card V : ℝ))⁻¹ * ‖totalGrad g x - totalGrad g y‖ := by
          rw [avgGrad, avgGrad, ← smul_sub, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), totalGrad, totalGrad]
      _ ≤ ((Fintype.card V : ℝ))⁻¹ * ((Fintype.card V : ℝ) * L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (htot.lipschitz x y) (inv_nonneg.mpr hn_pos.le)
      _ = L * ‖x - y‖ := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- If `totalObjective f` is $\beta$-strongly convex (`Nonempty V`), then `avgObjective f` is
$(\beta / |V|)$-strongly convex. -/
theorem strongConvexOn_avgObjective_of_totalObjective [Nonempty V] {β : ℝ}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : StrongConvexOn univ β (totalObjective f)) :
    StrongConvexOn univ (β / (Fintype.card V : ℝ)) (avgObjective f) := by
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [strongConvexOn_iff_convex] at hf ⊢
  have hsmul := hf.smul (inv_nonneg.mpr hn_pos.le)
  refine hsmul.congr fun x _ ↦ ?_
  simp only [smul_eq_mul, avgObjective_apply, totalObjective_apply]
  ring

/-- Minimizers of `totalObjective f` and `avgObjective f` coincide (`Nonempty V`). -/
theorem isMinOn_avgObjective_iff_totalObjective [Nonempty V]
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (avgObjective f) univ x ↔ IsMinOn (totalObjective f) univ x := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro hmin y hy
    change totalObjective f x ≤ totalObjective f y
    have hle : avgObjective f x ≤ avgObjective f y := hmin hy
    have h := mul_le_mul_of_nonneg_left hle hn.le
    simpa only [avgObjective_apply, totalObjective_apply, ← mul_assoc,
      mul_inv_cancel₀ hn.ne', one_mul] using h
  · intro hmin y hy
    change avgObjective f x ≤ avgObjective f y
    have hle : totalObjective f x ≤ totalObjective f y := hmin hy
    exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn.le)

/-! ### Gradient-push algorithm trajectories (`\eqref{eq-2-1}` and `\eqref{eq-2-2}`) -/

/-- Coupled iterate triple `(x(t), w(t), z(t))` of the gradient-push algorithm (`\eqref{eq-2-1}`,
`\eqref{eq-2-2}`). Initialized at `w(0) = w₀`, `y(0) = 1_n`, `z_i(0) = w₀_i`, and
`x(0) = w(0) - α ∇F(z(0))` so that both `\eqref{eq-2-2}` and `\eqref{eq-2-37}` hold for every
$t \in \mathbb{N}$. -/
noncomputable def gpTriple (W : Matrix V V ℝ) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) :
    ℕ → (V → EuclideanSpace ℝ (Fin d)) × (V → EuclideanSpace ℝ (Fin d)) ×
      (V → EuclideanSpace ℝ (Fin d))
  | 0 =>
    let z₀ := w₀
    let x₀ := w₀ - α • stackedGrad g z₀
    (x₀, w₀, z₀)
  | t + 1 =>
    let prev := gpTriple W α g w₀ t
    let wNext := kronAct W prev.1
    let yNext := ySeq W (t + 1)
    let zNext : V → EuclideanSpace ℝ (Fin d) := fun i ↦ (yNext i)⁻¹ • wNext i
    let xNext := wNext - α • stackedGrad g zNext
    (xNext, wNext, zNext)

/-- Agent iterate $x(t)$ of the gradient-push algorithm (`\eqref{eq-2-2}`). -/
noncomputable def xSeq (W : Matrix V V ℝ) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) : V → EuclideanSpace ℝ (Fin d) :=
  (gpTriple W α g w₀ t).1

/-- Mixed iterate $w(t)$ of the gradient-push algorithm (`\eqref{eq-2-2}`, `\eqref{eq-2-37}`). -/
noncomputable def wSeq (W : Matrix V V ℝ) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) : V → EuclideanSpace ℝ (Fin d) :=
  (gpTriple W α g w₀ t).2.1

/-- De-biased consensus ratio $z_i(t) = w_i(t) / y_i(t)$ of the gradient-push algorithm
(`\eqref{eq-2-1}`, `\eqref{eq-2-2}`). -/
noncomputable def zSeq (W : Matrix V V ℝ) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) : V → EuclideanSpace ℝ (Fin d) :=
  (gpTriple W α g w₀ t).2.2

@[simp]
theorem wSeq_zero (W : Matrix V V ℝ) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) :
    wSeq W α g w₀ 0 = w₀ := rfl

@[simp]
theorem wSeq_succ (W : Matrix V V ℝ) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    wSeq W α g w₀ (t + 1) = kronAct W (xSeq W α g w₀ t) := rfl

@[simp]
theorem xSeq_eq_wSeq_sub (W : Matrix V V ℝ) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    xSeq W α g w₀ t = wSeq W α g w₀ t - α • stackedGrad g (zSeq W α g w₀ t) := by
  cases t <;> rfl

@[simp]
theorem zSeq_apply (W : Matrix V V ℝ) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : V) :
    zSeq W α g w₀ t i = (ySeq W t i)⁻¹ • wSeq W α g w₀ t i := by
  cases t
  · simp [zSeq, gpTriple]
  · rfl

/-- Equation `\eqref{eq-2-37}`: $w(t + 1) = (W \otimes I_d)(w(t) - \alpha \nabla F(z(t)))$ for all
$t \in \mathbb{N}$. -/
theorem wSeq_succ_eq_kronAct_sub (W : Matrix V V ℝ) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    wSeq W α g w₀ (t + 1) =
      kronAct W (wSeq W α g w₀ t - α • stackedGrad g (zSeq W α g w₀ t)) := by
  rw [wSeq_succ, xSeq_eq_wSeq_sub]

/-- Compatibility of `wSeq` with `wPerturbedSeq` driven by `stackedGrad g (zSeq ...)`. -/
theorem wSeq_eq_wPerturbedSeq (W : Matrix V V ℝ) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    wSeq W α g w₀ t =
      wPerturbedSeq W α w₀ (fun s ↦ stackedGrad g (zSeq W α g w₀ s)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [wSeq_succ_eq_kronAct_sub, wPerturbedSeq_succ, ih]

/-- Average evolution identity (lines 402 and 747–752): under `(G1)`,
$\bar w(t + 1) = \bar w(t) - \frac{\alpha}{|V|} \sum_{i \in V} \nabla f_i(z_i(t))$. -/
theorem avgVec_wSeq_succ {G : Digraph V} (hG1 : HasSelfLoops G) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let W := pushWeightMatrix G
    avgVec (wSeq W α g w₀ (t + 1)) =
      avgVec (wSeq W α g w₀ t) -
        (α / (Fintype.card V : ℝ)) • ∑ i : V, g i (zSeq W α g w₀ t i) := by
  intro W
  rw [wSeq_succ_eq_kronAct_sub, avgVec_kronAct_of_colStochastic (sum_col_pushWeightMatrix hG1)]
  ext k
  simp only [avgVec_def, Pi.sub_apply, Pi.smul_apply, stackedGrad_apply, Finset.sum_sub_distrib,
    ← Finset.smul_sum, WithLp.ofLp_sub, WithLp.ofLp_smul, smul_eq_mul]
  ring

/-! ### Section 5: Weighted consensus (`\label{lem-2-5}` and `\label{lem-3-2}`) -/

/-- Weighted consensus bound for $z(t)$ (`\label{lem-2-5}`, lines 564–611): under `(G1)` and
`(G2)`, for every $t \in \mathbb{N}$ and reference point $w_* \in \mathbb{R}^d$,
$\|z(t) - 1_n \otimes \bar w(t)\|_{\pi \otimes 1_d}$ is bounded by
$\delta \|w(t) - n\pi \otimes \bar w(t)\|_{\pi \otimes 1_d}
+ \delta \|1_n - n\pi\|_\pi \sigma_W^t (\|\bar w(t) - w_*\| + \|w_*\|)$. -/
theorem piKronNorm_zSeq_sub_avg_le [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (α : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let W := pushWeightMatrix G
    let π := stationaryDist G hG1 hG2
    let δ := invYSup G
    let w := wSeq W α g w₀
    let z := zSeq W α g w₀
    piKronNorm π (z t - kronTensor (fun _ ↦ 1) (avgVec (w t))) ≤
      δ * piKronNorm π (w t - kronTensor ((Fintype.card V : ℝ) • π) (avgVec (w t))) +
        δ * piNorm π ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • π) *
          (sigmaW G hG1 hG2) ^ t * (‖avgVec (w t) - wStar‖ + ‖wStar‖) := by
  intro W π δ w z
  obtain ⟨hπ, -, -⟩ := stationaryDist_spec hG1 hG2
  have hδ_pos : 0 < δ := invYSup_pos hG1 hG2
  have hstep1 : piKronNorm π (z t - kronTensor (fun _ ↦ 1) (avgVec (w t))) ≤
      δ * piKronNorm π (w t - kronTensor (ySeq W t) (avgVec (w t))) := by
    refine (sq_le_sq₀ (piKronNorm_nonneg π _)
      (mul_nonneg hδ_pos.le (piKronNorm_nonneg π _))).mp ?_
    rw [piKronNorm_sq hπ, mul_pow, piKronNorm_sq hπ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hy_pos : 0 < ySeq W t i := ySeq_pos hG1 t i
    have hinv_le : (ySeq W t i)⁻¹ ≤ δ := inv_ySeq_le_invYSup hG1 hG2 t i
    have hfactor : (z t - kronTensor (fun _ : V ↦ (1 : ℝ)) (avgVec (w t))) i =
        (ySeq W t i)⁻¹ • (w t i - kronTensor (ySeq W t) (avgVec (w t)) i) := by
      simp only [Pi.sub_apply, z, w, zSeq_apply, kronTensor_apply, one_smul, smul_sub,
        inv_smul_smul₀ hy_pos.ne']
    rw [hfactor, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), mul_pow]
    have hsq_inv : ((ySeq W t i)⁻¹) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hy_pos.le) hinv_le 2
    calc (π i)⁻¹ * (((ySeq W t i)⁻¹) ^ 2 * ‖w t i - kronTensor (ySeq W t) (avgVec (w t)) i‖ ^ 2)
        ≤ (π i)⁻¹ * (δ ^ 2 * ‖w t i - kronTensor (ySeq W t) (avgVec (w t)) i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq_inv (sq_nonneg _))
            (inv_nonneg.mpr (hπ i).le)
      _ = δ ^ 2 * ((π i)⁻¹ * ‖(w t - kronTensor (ySeq W t) (avgVec (w t))) i‖ ^ 2) := by
          simp only [Pi.sub_apply]
          ring
  let n : ℝ := (Fintype.card V : ℝ)
  have hdecomp : w t - kronTensor (ySeq W t) (avgVec (w t)) =
      (w t - kronTensor (n • π) (avgVec (w t))) +
        kronTensor (n • π - ySeq W t) (avgVec (w t)) := by
    rw [kronTensor_sub_left]
    abel
  have hstep2 : piKronNorm π (w t - kronTensor (ySeq W t) (avgVec (w t))) ≤
      piKronNorm π (w t - kronTensor (n • π) (avgVec (w t))) +
        piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (sigmaW G hG1 hG2) ^ t *
          ‖avgVec (w t)‖ := by
    rw [hdecomp]
    refine (piKronNorm_add_le hπ _ _).trans ?_
    rw [add_le_add_iff_left, piKronNorm_kronTensor hπ]
    have hcomm : piNorm π (n • π - ySeq W t) = piNorm π (ySeq W t - n • π) := by
      rw [← piNorm_neg, neg_sub]
    rw [hcomm]
    have hy_est := piNorm_ySeq_sub_le hG1 hG2 t
    calc piNorm π (ySeq W t - n • π) * ‖avgVec (w t)‖
        ≤ ((sigmaW G hG1 hG2) ^ t * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π)) *
            ‖avgVec (w t)‖ :=
          mul_le_mul_of_nonneg_right hy_est (norm_nonneg _)
      _ = piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (sigmaW G hG1 hG2) ^ t *
            ‖avgVec (w t)‖ := by ring
  have hnorm_avg : ‖avgVec (w t)‖ ≤ ‖avgVec (w t) - wStar‖ + ‖wStar‖ :=
    norm_le_norm_sub_add (avgVec (w t)) wStar
  calc piKronNorm π (z t - kronTensor (fun _ ↦ 1) (avgVec (w t)))
      ≤ δ * piKronNorm π (w t - kronTensor (ySeq W t) (avgVec (w t))) := hstep1
    _ ≤ δ * (piKronNorm π (w t - kronTensor (n • π) (avgVec (w t))) +
          piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (sigmaW G hG1 hG2) ^ t *
            ‖avgVec (w t)‖) := mul_le_mul_of_nonneg_left hstep2 hδ_pos.le
    _ ≤ δ * (piKronNorm π (w t - kronTensor (n • π) (avgVec (w t))) +
          piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (sigmaW G hG1 hG2) ^ t *
            (‖avgVec (w t) - wStar‖ + ‖wStar‖)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (le_refl _) ?_) hδ_pos.le
        exact mul_le_mul_of_nonneg_left hnorm_avg
          (mul_nonneg (piNorm_nonneg π _) (pow_nonneg (sigmaW_nonneg hG1 hG2) t))
    _ = δ * piKronNorm π (w t - kronTensor (n • π) (avgVec (w t))) +
          δ * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (sigmaW G hG1 hG2) ^ t *
            (‖avgVec (w t) - wStar‖ + ‖wStar‖) := by ring

/-- Time-dependent coefficient
$D_1[t] = \delta \|1_n - n\pi\|_\pi \sigma_W^t + \sqrt{\sum_j \pi_j^{-1}}$
from `\label{lem-3-2}` (line 625). -/
noncomputable def consensusCoeffD1 [DecidableEq V] (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (t : ℕ) : ℝ :=
  let π := stationaryDist G hG1 hG2
  invYSup G * piNorm π ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • π) *
    (sigmaW G hG1 hG2) ^ t + Real.sqrt (∑ j : V, (π j)⁻¹)

theorem consensusCoeffD1_def [DecidableEq V] (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (t : ℕ) :
    consensusCoeffD1 G hG1 hG2 t =
      invYSup G *
          piNorm (stationaryDist G hG1 hG2)
            ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
          (sigmaW G hG1 hG2) ^ t +
        Real.sqrt (∑ j : V, (stationaryDist G hG1 hG2 j)⁻¹) := rfl

/-- Time-dependent coefficient
$D_2[t] = L \delta \|1_n - n\pi\|_\pi \sigma_W^t \|w_*\|
+ \|\nabla F(1_n \otimes w_*)\|_{\pi \otimes 1_d}$ from `\label{lem-3-2}` (line 627). -/
noncomputable def consensusCoeffD2 [DecidableEq V] (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (L : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  let π := stationaryDist G hG1 hG2
  L * invYSup G * piNorm π ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • π) *
    (sigmaW G hG1 hG2) ^ t * ‖wStar‖ +
    piKronNorm π (stackedGrad g (kronTensor (fun _ ↦ 1) wStar))

theorem consensusCoeffD2_def [DecidableEq V] (G : Digraph V) [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (L : ℝ)
    (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    consensusCoeffD2 G hG1 hG2 L g wStar t =
      L * invYSup G *
          piNorm (stationaryDist G hG1 hG2)
            ((fun _ : V ↦ (1 : ℝ)) - (Fintype.card V : ℝ) • stationaryDist G hG1 hG2) *
          (sigmaW G hG1 hG2) ^ t * ‖wStar‖ +
        piKronNorm (stationaryDist G hG1 hG2)
          (stackedGrad g (kronTensor (fun _ ↦ 1) wStar)) := rfl

/-- One-step weighted consensus contraction (`\label{lem-3-2}` / `\eqref{eq-3-1}`, lines 613–715):
under `(G1)`, `(G2)`, and `L`-Lipschitz local gradients `(F1)`, for any $\alpha \ge 0$ and
$w_* \in \mathbb{R}^d$,
$\|w(t + 1) - n\pi \otimes \bar w(t + 1)\|_{\pi \otimes 1_d}
\le \sigma_W (1 + \alpha L \delta) \|w(t) - n\pi \otimes \bar w(t)\|_{\pi \otimes 1_d}
+ \alpha L \sigma_W D_1[t] \|\bar w(t) - w_*\| + \alpha \sigma_W D_2[t]$. -/
theorem piKronNorm_wSeq_succ_sub_le [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) {L α : ℝ} (hL : 0 ≤ L) (hα : 0 ≤ α)
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (wStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let W := pushWeightMatrix G
    let π := stationaryDist G hG1 hG2
    let w := wSeq W α g w₀
    piKronNorm π (w (t + 1) - kronTensor ((Fintype.card V : ℝ) • π) (avgVec (w (t + 1)))) ≤
      sigmaW G hG1 hG2 * (1 + α * L * invYSup G) *
          piKronNorm π (w t - kronTensor ((Fintype.card V : ℝ) • π) (avgVec (w t))) +
        α * L * sigmaW G hG1 hG2 * consensusCoeffD1 G hG1 hG2 t * ‖avgVec (w t) - wStar‖ +
        α * sigmaW G hG1 hG2 * consensusCoeffD2 G hG1 hG2 L g wStar t := by
  intro W π w
  let WInf := limitMatrix π
  let z := zSeq W α g w₀
  obtain ⟨hπ, hπ_sum, hWπ⟩ := stationaryDist_spec hG1 hG2
  have hcol : ∀ j, ∑ i, W i j = 1 := sum_col_pushWeightMatrix hG1
  have hWInf_W : WInf * W = WInf := limitMatrix_mul_of_colStochastic hcol π
  have hW_WInf : W * WInf = WInf := mul_limitMatrix_of_mulVec_eq hWπ
  have hWInf_sq : WInf * WInf = WInf := limitMatrix_mul_limitMatrix hπ_sum
  have hmat_left : (1 - WInf) * W = W - WInf := by
    rw [sub_mul, Matrix.one_mul, hWInf_W]
  have hmat_id : (1 - WInf) * W = (W - WInf) * (1 - WInf) := by
    rw [hmat_left, mul_sub, sub_mul, sub_mul, Matrix.mul_one, Matrix.mul_one, hW_WInf, hWInf_sq,
      sub_self, sub_zero]
  have hstep_eq : w (t + 1) - kronTensor ((Fintype.card V : ℝ) • π) (avgVec (w (t + 1))) =
      kronAct (W - WInf) ((w t - kronTensor ((Fintype.card V : ℝ) • π) (avgVec (w t))) -
        α • stackedGrad g (z t)) := by
    rw [← kronAct_limitMatrix π (w (t + 1)), ← kronAct_limitMatrix π (w t)]
    have h1 : w (t + 1) - kronAct WInf (w (t + 1)) = kronAct (1 - WInf) (w (t + 1)) := by
      rw [kronAct_sub, kronAct_one]
    have h2 : w t - kronAct WInf (w t) = kronAct (1 - WInf) (w t) := by
      rw [kronAct_sub, kronAct_one]
    have hw_succ : w (t + 1) = kronAct W (w t - α • stackedGrad g (z t)) :=
      wSeq_succ_eq_kronAct_sub W α g w₀ t
    rw [h1, h2, hw_succ, ← kronAct_mul, hmat_left, kronAct_map_sub,
      kronAct_map_sub, ← kronAct_mul, ← hmat_id, hmat_left]
  have hstep_312 : piKronNorm π
      (w (t + 1) - kronTensor ((Fintype.card V : ℝ) • π) (avgVec (w (t + 1)))) ≤
      sigmaW G hG1 hG2 *
        (piKronNorm π (w t - kronTensor ((Fintype.card V : ℝ) • π) (avgVec (w t))) +
          α * piKronNorm π (stackedGrad g (z t))) := by
    rw [hstep_eq]
    calc piKronNorm π (kronAct (W - WInf)
          ((w t - kronTensor ((Fintype.card V : ℝ) • π) (avgVec (w t))) -
            α • stackedGrad g (z t)))
        ≤ piOpNorm π (W - WInf) *
            piKronNorm π ((w t - kronTensor ((Fintype.card V : ℝ) • π) (avgVec (w t))) -
              α • stackedGrad g (z t)) := piKronNorm_kronAct_le hπ _ _
      _ ≤ sigmaW G hG1 hG2 *
            (piKronNorm π (w t - kronTensor ((Fintype.card V : ℝ) • π) (avgVec (w t))) +
              piKronNorm π (α • stackedGrad g (z t))) :=
          mul_le_mul_of_nonneg_left (piKronNorm_sub_le hπ _ _) (sigmaW_nonneg hG1 hG2)
      _ = sigmaW G hG1 hG2 *
            (piKronNorm π (w t - kronTensor ((Fintype.card V : ℝ) • π) (avgVec (w t))) +
              α * piKronNorm π (stackedGrad g (z t))) := by
          rw [piKronNorm_smul hπ, abs_of_nonneg hα]
  have hlip_pi : ∀ x y : V → EuclideanSpace ℝ (Fin d),
      piKronNorm π (stackedGrad g x - stackedGrad g y) ≤ L * piKronNorm π (x - y) := by
    intro x y
    refine (sq_le_sq₀ (piKronNorm_nonneg π _) (mul_nonneg hL (piKronNorm_nonneg π _))).mp ?_
    rw [piKronNorm_sq hπ, mul_pow, piKronNorm_sq hπ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hli := (hf i).lipschitz (x i) (y i)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mpr hli
    rw [mul_pow] at hsq
    calc (π i)⁻¹ * ‖(stackedGrad g x - stackedGrad g y) i‖ ^ 2
        = (π i)⁻¹ * ‖g i (x i) - g i (y i)‖ ^ 2 := rfl
      _ ≤ (π i)⁻¹ * (L ^ 2 * ‖x i - y i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (hπ i).le)
      _ = L ^ 2 * ((π i)⁻¹ * ‖(x - y) i‖ ^ 2) := by
          simp only [Pi.sub_apply]
          ring
  have hones_norm : piNorm π (fun _ : V ↦ (1 : ℝ)) = Real.sqrt (∑ j : V, (π j)⁻¹) :=
    piNorm_ones π
  have hgrad_bound : piKronNorm π (stackedGrad g (z t)) ≤
      L * piKronNorm π (z t - kronTensor (fun _ ↦ 1) (avgVec (w t))) +
        L * Real.sqrt (∑ j : V, (π j)⁻¹) * ‖avgVec (w t) - wStar‖ +
        piKronNorm π (stackedGrad g (kronTensor (fun _ ↦ 1) wStar)) := by
    let u₁ := stackedGrad g (z t) - stackedGrad g (kronTensor (fun _ ↦ 1) (avgVec (w t)))
    let u₂ := stackedGrad g (kronTensor (fun _ ↦ 1) (avgVec (w t))) -
      stackedGrad g (kronTensor (fun _ ↦ 1) wStar)
    let u₃ := stackedGrad g (kronTensor (fun _ ↦ 1) wStar)
    have hsplit : stackedGrad g (z t) = u₁ + u₂ + u₃ := by
      dsimp only [u₁, u₂, u₃]
      abel
    rw [hsplit]
    have htri := (piKronNorm_add_le hπ (u₁ + u₂) u₃).trans
      (add_le_add (piKronNorm_add_le hπ u₁ u₂) (le_refl _))
    have hb1 : piKronNorm π u₁ ≤
        L * piKronNorm π (z t - kronTensor (fun _ ↦ 1) (avgVec (w t))) := hlip_pi _ _
    have hb2 : piKronNorm π u₂ ≤ L * Real.sqrt (∑ j : V, (π j)⁻¹) * ‖avgVec (w t) - wStar‖ := by
      calc piKronNorm π u₂
          ≤ L * piKronNorm π (kronTensor (fun _ ↦ 1) (avgVec (w t)) -
              kronTensor (fun _ ↦ 1) wStar) := hlip_pi _ _
        _ = L * (piNorm π (fun _ : V ↦ (1 : ℝ)) * ‖avgVec (w t) - wStar‖) := by
            rw [← kronTensor_sub_right, piKronNorm_kronTensor hπ]
        _ = L * Real.sqrt (∑ j : V, (π j)⁻¹) * ‖avgVec (w t) - wStar‖ := by
            rw [hones_norm, mul_assoc]
    linarith
  have hlem25 := piKronNorm_zSeq_sub_avg_le hG1 hG2 α g w₀ wStar t
  have hσ_nn : 0 ≤ sigmaW G hG1 hG2 := sigmaW_nonneg hG1 hG2
  have hα_σ : 0 ≤ α * sigmaW G hG1 hG2 := mul_nonneg hα hσ_nn
  have hcomb : piKronNorm π (stackedGrad g (z t)) ≤
      L * invYSup G *
          piKronNorm π (w t - kronTensor ((Fintype.card V : ℝ) • π) (avgVec (w t))) +
        L * consensusCoeffD1 G hG1 hG2 t * ‖avgVec (w t) - wStar‖ +
        consensusCoeffD2 G hG1 hG2 L g wStar t := by
    have hmulL := mul_le_mul_of_nonneg_left hlem25 hL
    dsimp only [consensusCoeffD1, consensusCoeffD2]
    linarith
  have hmul_comb := mul_le_mul_of_nonneg_left hcomb hα_σ
  linarith

/-! ### Section 6: Optimizer-distance step -/

/-- Cauchy–Schwarz bridge (lines 790–793): for any probability vector $\pi$ ($\pi_i > 0$,
$\sum_i \pi_i = 1$),
$\sum_{i \in V} \|\bar w - z_i\| \le \|1_n \otimes \bar w - z\|_{\pi \otimes 1_d}$. -/
theorem sum_norm_avg_sub_le_piKronNorm {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (hπ_sum : ∑ i : V, π i = 1) (barW : EuclideanSpace ℝ (Fin d))
    (z : V → EuclideanSpace ℝ (Fin d)) :
    ∑ i : V, ‖barW - z i‖ ≤ piKronNorm π (kronTensor (fun _ ↦ 1) barW - z) := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (piKronNorm_nonneg π _)).mp ?_
  rw [piKronNorm_sq hπ]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun i ↦ Real.sqrt (π i))
    (fun i ↦ (Real.sqrt (π i))⁻¹ * ‖barW - z i‖)
  have hl : (∑ i : V, Real.sqrt (π i) * ((Real.sqrt (π i))⁻¹ * ‖barW - z i‖)) =
      ∑ i : V, ‖barW - z i‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hπ i)), one_mul]
  have hr1 : ∑ i : V, Real.sqrt (π i) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hπ _).le, hπ_sum]
  have hr2 : ∑ i : V, ((Real.sqrt (π i))⁻¹ * ‖barW - z i‖) ^ 2 =
      ∑ i : V, (π i)⁻¹ * ‖(kronTensor (fun _ : V ↦ (1 : ℝ)) barW - z) i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.sub_apply, kronTensor_apply, one_smul]
    rw [mul_pow, inv_pow, Real.sq_sqrt (hπ i).le]
  rw [hl, hr1, one_mul, hr2] at hcs
  exact hcs

/-- One-step average-to-optimizer estimate (`\label{lem-4-1}` / `\eqref{eq-3-2}`, normalized
objective $f_{\mathrm{avg}} = \frac{1}{n} \sum_{i = 1}^n f_i$): when each $f_i$ has $L$-Lipschitz
gradient $g_i$ (`0 < L`) and `avgObjective f` is $\beta$-strongly convex (`0 < β`), setting
$\gamma = \frac{\beta L}{L + \beta}$, for every $\alpha \in (0, \frac{2}{L + \beta}]$ and
$t \in \mathbb{N}$, $\|\bar w(t + 1) - w_*\|$ satisfies `\eqref{eq-3-2}`. -/
theorem norm_avgVec_wSeq_succ_sub_le_avg [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G)
    {β L α : ℝ} (hβ : 0 < β) (hL : 0 < L) (hα0 : 0 < α) (hα : α ≤ 2 / (L + β))
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_smooth : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    (hf_sc : StrongConvexOn univ β (avgObjective f))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let W := pushWeightMatrix G
    let π := stationaryDist G hG1 hG2
    let n : ℝ := (Fintype.card V : ℝ)
    let δ := invYSup G
    let γ := β * L / (L + β)
    let wStar := minimizer hβ hf_sc
    let w := wSeq W α g w₀
    ‖avgVec (w (t + 1)) - wStar‖ ≤
      (1 - γ * α + (α * L * δ / n) *
          piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (sigmaW G hG1 hG2) ^ t) *
          ‖avgVec (w t) - wStar‖ +
        (α * L * δ / n) * piKronNorm π (kronAct (limitMatrix π) (w t) - w t) +
        (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) *
          (sigmaW G hG1 hG2) ^ t * ‖wStar‖ := by
  intro W π n δ γ wStar w
  obtain ⟨hπ, hπ_sum, -⟩ := stationaryDist_spec hG1 hG2
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have havg_smooth : HasLipschitzGrad L (avgObjective f) (avgGrad g) :=
    hasLipschitzGrad_avgObjective hL.le hf_smooth
  have hwStar_grad : avgGrad g wStar = 0 :=
    grad_minimizer_eq_zero hβ hf_sc havg_smooth
  let z := zSeq W α g w₀
  have hdecomp : avgVec (w (t + 1)) - wStar =
      (avgVec (w t) - wStar - α • avgGrad g (avgVec (w t))) +
        (α / n) • ∑ i : V, (g i (avgVec (w t)) - g i (z t i)) := by
    have hsucc : avgVec (w (t + 1)) =
        avgVec (w t) - (α / n) • ∑ i : V, g i (z t i) :=
      avgVec_wSeq_succ hG1 α g w₀ t
    rw [hsucc]
    ext k
    simp only [avgGrad_apply, n, Finset.sum_sub_distrib, WithLp.ofLp_add, WithLp.ofLp_sub,
      WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hmain_step : ‖avgVec (w t) - wStar - α • avgGrad g (avgVec (w t))‖ ≤
      (1 - γ * α) * ‖avgVec (w t) - wStar‖ :=
    norm_sub_grad_step_le_harmonic hβ hL hf_sc havg_smooth hwStar_grad hα0.le hα (avgVec (w t))
  have herr_step : ‖(α / n) • ∑ i : V, (g i (avgVec (w t)) - g i (z t i))‖ ≤
      (α * L / n) * piKronNorm π (z t - kronTensor (fun _ ↦ 1) (avgVec (w t))) := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hα0.le hn_pos.le)]
    calc (α / n) * ‖∑ i : V, (g i (avgVec (w t)) - g i (z t i))‖
        ≤ (α / n) * ∑ i : V, ‖g i (avgVec (w t)) - g i (z t i)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (div_nonneg hα0.le hn_pos.le)
      _ ≤ (α / n) * ∑ i : V, L * ‖avgVec (w t) - z t i‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ (hf_smooth i).lipschitz _ _)
            (div_nonneg hα0.le hn_pos.le)
      _ = (α * L / n) * ∑ i : V, ‖avgVec (w t) - z t i‖ := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ (α * L / n) * piKronNorm π (kronTensor (fun _ ↦ 1) (avgVec (w t)) - z t) :=
          mul_le_mul_of_nonneg_left (sum_norm_avg_sub_le_piKronNorm hπ hπ_sum _ _)
            (div_nonneg (mul_nonneg hα0.le hL.le) hn_pos.le)
      _ = (α * L / n) * piKronNorm π (z t - kronTensor (fun _ ↦ 1) (avgVec (w t))) := by
          rw [piKronNorm_comm_sub]
  have hlem25 : piKronNorm π (z t - kronTensor (fun _ ↦ 1) (avgVec (w t))) ≤
      δ * piKronNorm π (w t - kronTensor (n • π) (avgVec (w t))) +
        δ * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) *
          (sigmaW G hG1 hG2) ^ t * (‖avgVec (w t) - wStar‖ + ‖wStar‖) :=
    piKronNorm_zSeq_sub_avg_le hG1 hG2 α g w₀ wStar t
  have hkron_comm : piKronNorm π (w t - kronTensor (n • π) (avgVec (w t))) =
      piKronNorm π (kronAct (limitMatrix π) (w t) - w t) := by
    rw [kronAct_limitMatrix π (w t), piKronNorm_comm_sub]
  rw [hkron_comm] at hlem25
  have hmul_lem25 := mul_le_mul_of_nonneg_left hlem25
    (show 0 ≤ α * L / n from div_nonneg (mul_nonneg hα0.le hL.le) hn_pos.le)
  have htri : ‖avgVec (w (t + 1)) - wStar‖ ≤
      ‖avgVec (w t) - wStar - α • avgGrad g (avgVec (w t))‖ +
        ‖(α / n) • ∑ i : V, (g i (avgVec (w t)) - g i (z t i))‖ := by
    rw [hdecomp]
    exact norm_add_le _ _
  calc ‖avgVec (w (t + 1)) - wStar‖
      ≤ (1 - γ * α) * ‖avgVec (w t) - wStar‖ +
          (α * L / n) * (δ * piKronNorm π (kronAct (limitMatrix π) (w t) - w t) +
            δ * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (sigmaW G hG1 hG2) ^ t *
              (‖avgVec (w t) - wStar‖ + ‖wStar‖)) := by
        linarith
    _ = (1 - γ * α + (α * L * δ / n) *
          piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (sigmaW G hG1 hG2) ^ t) *
          ‖avgVec (w t) - wStar‖ +
        (α * L * δ / n) * piKronNorm π (kronAct (limitMatrix π) (w t) - w t) +
        (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) *
          (sigmaW G hG1 hG2) ^ t * ‖wStar‖ := by ring

/-- One-step average-to-optimizer estimate (`\label{lem-4-1}` / `\eqref{eq-3-2}`, repaired
unnormalized-sum convention $f = \sum_{i \in V} f_i$ from `\eqref{goal}`): when each $f_i$ has
$L$-Lipschitz gradient $g_i$ (`0 < L`) and `totalObjective f` is $\beta$-strongly convex (`0 < β`),
setting $\gamma_n = \frac{\beta L}{n L + \beta}$, for every
$\alpha \in (0, \frac{2 n}{n L + \beta}]$ (including $\alpha \in (0, \frac{2}{L + \beta}]$) and
$t \in \mathbb{N}$, $\|\bar w(t + 1) - w_*\|$ satisfies `\eqref{eq-3-2}` with $\gamma_n$. -/
theorem norm_avgVec_wSeq_succ_sub_le_total [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G)
    {β L α : ℝ} (hβ : 0 < β) (hL : 0 < L) (hα0 : 0 < α)
    (hα : α ≤ 2 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) * L + β))
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_smooth : ∀ i : V, HasLipschitzGrad L (f i) (g i))
    (hf_sc : StrongConvexOn univ β (totalObjective f))
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let W := pushWeightMatrix G
    let π := stationaryDist G hG1 hG2
    let n : ℝ := (Fintype.card V : ℝ)
    let δ := invYSup G
    let γ_n := β * L / (n * L + β)
    let wStar := minimizer hβ hf_sc
    let w := wSeq W α g w₀
    ‖avgVec (w (t + 1)) - wStar‖ ≤
      (1 - γ_n * α + (α * L * δ / n) *
          piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) * (sigmaW G hG1 hG2) ^ t) *
          ‖avgVec (w t) - wStar‖ +
        (α * L * δ / n) * piKronNorm π (kronAct (limitMatrix π) (w t) - w t) +
        (α * L * δ / n) * piNorm π ((fun _ : V ↦ (1 : ℝ)) - n • π) *
          (sigmaW G hG1 hG2) ^ t * ‖wStar‖ := by
  intro W π n δ γ_n wStar w
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hβn : 0 < β / n := div_pos hβ hn_pos
  have hsc_avg : StrongConvexOn univ (β / n) (avgObjective f) :=
    strongConvexOn_avgObjective_of_totalObjective hf_sc
  have hα_avg : α ≤ 2 / (L + β / n) := by
    have h1 : 2 / (L + β / n) = 2 * n / (n * L + β) := by
      have hne : n ≠ 0 := hn_pos.ne'
      have hden1 : L + β / n ≠ 0 := (add_pos hL hβn).ne'
      have hden2 : n * L + β ≠ 0 := (add_pos (mul_pos hn_pos hL) hβ).ne'
      field_simp
    rwa [h1]
  have hmin_eq : minimizer hβn hsc_avg = wStar :=
    eq_minimizer_of_isMinOn hβ hf_sc
      ((isMinOn_avgObjective_iff_totalObjective _).mp (minimizer_isMinOn hβn hsc_avg))
  have hγ_eq : (β / n) * L / (L + β / n) = γ_n := by
    dsimp only [γ_n]
    have hne : n ≠ 0 := hn_pos.ne'
    have hden1 : L + β / n ≠ 0 := (add_pos hL hβn).ne'
    have hden2 : n * L + β ≠ 0 := (add_pos (mul_pos hn_pos hL) hβ).ne'
    field_simp
  have hbase := norm_avgVec_wSeq_succ_sub_le_avg hG1 hG2 hβn hL hα0 hα_avg hf_smooth hsc_avg w₀ t
  simpa only [hmin_eq, hγ_eq] using hbase

end NetworkConsensusAndDescent

end Papers.arxiv_2302_08779
