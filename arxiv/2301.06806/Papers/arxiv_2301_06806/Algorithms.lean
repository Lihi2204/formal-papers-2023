module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# First-Order Meta-Learning Algorithms and Combinatorial Minibatch Identities (`arXiv:2301.06806v1`)

Deterministic inner-loop and outer-loop algorithms on general real Hilbert spaces and finite
combinatorial minibatch mean/variance identities for Mishchenko, Hanzely, and Richtárik,
*Convergence of First-Order Algorithms for Meta-Learning with Moreau Envelopes*
(`arXiv:2301.06806v1`):

1. **Multi-step inner-loop fixed-point iterations and step-size mismatch bounds**:
   anchored inner-loop recursion $z_{l+1} = x - \gamma \nabla f_i(z_l)$ starting from $z_0 = x$,
   contraction $(\alpha L)^{s+1} \|\nabla F_i(x)\|$ at matched step size $\gamma = \alpha$, and
   exact geometric-sum perturbation bound under mismatched inner step size $\gamma \neq \alpha$.
2. **Outer-loop update operators and trajectory recursions**:
   one-step minibatch updates and recursive outer-loop sequences for FO-MuML, FO-MAML, and general
   inexact proximal meta-learning, with exact reductions of FO-MAML ($s = 1$) to FO-MuML and of
   FO-MuML to the general inexact proximal framework.
3. **Finite combinatorial minibatch mean and variance identities**:
   exact finite-sum unbiasedness, centered Pythagorean variance identity, and uniform
   with-replacement minibatch variance identity over `Fin τ → ι`.

## Main declarations

* `Papers.arxiv_2301_06806.innerGradLoop`,
  `Papers.arxiv_2301_06806.norm_innerGradLoop_sub_le`,
  `Papers.arxiv_2301_06806.norm_grad_innerGradLoop_sub_le`,
  `Papers.arxiv_2301_06806.norm_grad_innerGradLoop_one_sub_le`,
  `Papers.arxiv_2301_06806.inv_mul_norm_sub_innerGradLoop_sub_le`,
  `Papers.arxiv_2301_06806.norm_innerGradLoop_sub_le_of_step_mismatch`,
  `Papers.arxiv_2301_06806.inv_mul_norm_innerGradLoop_sub_le_of_step_mismatch`,
  `Papers.arxiv_2301_06806.inv_mul_norm_innerGradLoop_one_sub_le_of_step_mismatch`,
  `Papers.arxiv_2301_06806.innerGradLoop_two_step_mismatch_sharpness`.
* `Papers.arxiv_2301_06806.foMumlStep`, `Papers.arxiv_2301_06806.foMamlStep`,
  `Papers.arxiv_2301_06806.inexactProxStep`, `Papers.arxiv_2301_06806.foMumlIter`,
  `Papers.arxiv_2301_06806.foMamlIter`, `Papers.arxiv_2301_06806.inexactProxIter`.
* `Papers.arxiv_2301_06806.taskMean`, `Papers.arxiv_2301_06806.minibatchMean`,
  `Papers.arxiv_2301_06806.sum_eval_minibatch_eq`,
  `Papers.arxiv_2301_06806.sum_minibatchMean_eq`,
  `Papers.arxiv_2301_06806.inv_card_mul_sum_norm_sub_taskMean_sq_eq`,
  `Papers.arxiv_2301_06806.inv_card_mul_sum_norm_sub_taskMean_sq_le`,
  `Papers.arxiv_2301_06806.sum_norm_minibatchMean_sub_taskMean_sq_eq`.

## Source correspondence

* `\label{alg:fo_maml}` in `algs/fo_maml.tex`:
  `Papers.arxiv_2301_06806.foMamlStep`, `Papers.arxiv_2301_06806.foMamlIter`,
  `Papers.arxiv_2301_06806.foMamlStep_eq_foMumlStep_one`,
  `Papers.arxiv_2301_06806.foMamlIter_eq_foMumlIter_one`.
* `\label{alg:mamlP}` in `algs/maml_prox.tex`:
  `Papers.arxiv_2301_06806.inexactProxStep`, `Papers.arxiv_2301_06806.inexactProxIter`.
* `\label{alg:maml2}` in `algs/maml2.tex`:
  `Papers.arxiv_2301_06806.innerGradLoop`, `Papers.arxiv_2301_06806.foMumlStep`,
  `Papers.arxiv_2301_06806.foMumlIter`,
  `Papers.arxiv_2301_06806.foMumlStep_eq_inexactProxStep`,
  `Papers.arxiv_2301_06806.foMumlIter_eq_inexactProxIter`.
* `\label{lem:approx_implicit}` in `arxiv.tex`:
  `Papers.arxiv_2301_06806.norm_innerGradLoop_sub_le`,
  `Papers.arxiv_2301_06806.norm_grad_innerGradLoop_sub_le`,
  `Papers.arxiv_2301_06806.norm_grad_innerGradLoop_one_sub_le`,
  `Papers.arxiv_2301_06806.inv_mul_norm_sub_innerGradLoop_sub_le`.
* `\label{lem:locstep_different}` in
  `arxiv.tex`:
  `Papers.arxiv_2301_06806.norm_innerGradLoop_sub_le_of_step_mismatch`,
  `Papers.arxiv_2301_06806.inv_mul_norm_innerGradLoop_sub_le_of_step_mismatch`,
  `Papers.arxiv_2301_06806.inv_mul_norm_innerGradLoop_one_sub_le_of_step_mismatch`.

## Formalization Notes

* In `\label{lem:locstep_different}`, the display bounds
  $\frac{1}{\gamma} \|z_{i,s}^k - (x^k - \gamma \nabla F_i(x^k))\|$ by
  $((\gamma L)^s + |\alpha - \gamma| L) \|\nabla F_i(x^k)\|$. Unrolling the mismatched fixed-point
  perturbation across $s$ inner steps accumulates the geometric factor
  $\sum_{j=0}^{s-1} (\gamma L)^j$ on the $|\alpha - \gamma| L$ mismatch term; for $s = 1$ this sum
  equals $1$, recovering the exact displayed constant $(\gamma L + |\alpha - \gamma| L)
  \|\nabla F_i(x^k)\|$, whereas for $s \ge 2$ and $\gamma L > 0$ the geometric sum is strictly
  larger than $1$ (`Papers.arxiv_2301_06806.innerGradLoop_two_step_mismatch_sharpness`). Both
  the exact general-$s$ bound
  (`Papers.arxiv_2301_06806.inv_mul_norm_innerGradLoop_sub_le_of_step_mismatch`) and the $s = 1$
  specialization
  (`Papers.arxiv_2301_06806.inv_mul_norm_innerGradLoop_one_sub_le_of_step_mismatch`) are proved
  here.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2301_06806

/-! ### Inner-Loop Fixed-Point Iteration and Contraction Bounds -/

section InnerGradLoop

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Anchored multi-step inner gradient recursion `z_0 = x`, `z_{l+1} = x - γ • gf z_l` used in
first-order multistep meta-learning (`FO-MuML`) to approximate the proximal point of a task loss
with gradient operator `gf : E → E` and inner step size `γ : ℝ`. -/
def innerGradLoop (gf : E → E) (γ : ℝ) : ℕ → E → E
  | 0, x => x
  | l + 1, x => x - γ • gf (innerGradLoop gf γ l x)

/-- Structural pattern-matching characterization of `Papers.arxiv_2301_06806.innerGradLoop`. -/
theorem innerGradLoop_def (gf : E → E) (γ : ℝ) (s : ℕ) (x : E) :
    innerGradLoop gf γ s x =
      match s with
      | 0 => x
      | l + 1 => x - γ • gf (innerGradLoop gf γ l x) := by
  cases s <;> rfl

@[simp, grind =] theorem innerGradLoop_zero (gf : E → E) (γ : ℝ) (x : E) :
    innerGradLoop gf γ 0 x = x := rfl

@[simp, grind =] theorem innerGradLoop_succ (gf : E → E) (γ : ℝ) (l : ℕ) (x : E) :
    innerGradLoop gf γ (l + 1) x = x - γ • gf (innerGradLoop gf γ l x) := rfl

@[simp, grind =] theorem innerGradLoop_one (gf : E → E) (γ : ℝ) (x : E) :
    innerGradLoop gf γ 1 x = x - γ • gf x := rfl

end InnerGradLoop

section InnerLoopBounds

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Inner-loop fixed-point contraction**: if `gf : H → H` is `L`-Lipschitz (`0 ≤ L`), `0 ≤ α`,
and `zStar = x - α • gf zStar`, then after `s` anchored inner gradient steps with step size `α`,
`‖innerGradLoop gf α s x - zStar‖ ≤ (α * L) ^ s * ‖x - zStar‖`. -/
theorem norm_innerGradLoop_sub_le {gf : H → H} {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    (hlip : ∀ u v : H, ‖gf u - gf v‖ ≤ L * ‖u - v‖) {x zStar : H}
    (hfp : zStar = x - α • gf zStar) (s : ℕ) :
    ‖innerGradLoop gf α s x - zStar‖ ≤ (α * L) ^ s * ‖x - zStar‖ := by
  induction s with
  | zero => simp
  | succ l ih =>
    have hdiff : innerGradLoop gf α (l + 1) x - zStar =
        α • (gf zStar - gf (innerGradLoop gf α l x)) := by
      calc
        innerGradLoop gf α (l + 1) x - zStar
            = (x - α • gf (innerGradLoop gf α l x)) - (x - α • gf zStar) := by
              rw [innerGradLoop_succ, ← hfp]
        _ = α • gf zStar - α • gf (innerGradLoop gf α l x) := sub_sub_sub_cancel_left _ _ _
        _ = α • (gf zStar - gf (innerGradLoop gf α l x)) := (smul_sub _ _ _).symm
    calc
      ‖innerGradLoop gf α (l + 1) x - zStar‖
          = α * ‖gf (innerGradLoop gf α l x) - gf zStar‖ := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg hα, norm_sub_rev]
      _ ≤ α * (L * ‖innerGradLoop gf α l x - zStar‖) :=
            mul_le_mul_of_nonneg_left (hlip _ _) hα
      _ ≤ α * (L * ((α * L) ^ l * ‖x - zStar‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih hL) hα
      _ = (α * L) ^ (l + 1) * ‖x - zStar‖ := by rw [pow_succ']; ring

/-- **Implicit-gradient approximation bound**: if `gf : H → H` is
`L`-Lipschitz (`0 ≤ L`), `0 ≤ α`, `zStar = x - α • gF`, and `gf zStar = gF`, then for every
`s : ℕ`, `‖gf (innerGradLoop gf α s x) - gF‖ ≤ (α * L) ^ (s + 1) * ‖gF‖`. -/
theorem norm_grad_innerGradLoop_sub_le {gf : H → H} {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    (hlip : ∀ u v : H, ‖gf u - gf v‖ ≤ L * ‖u - v‖) {x zStar gF : H}
    (hz : zStar = x - α • gF) (hg : gf zStar = gF) (s : ℕ) :
    ‖gf (innerGradLoop gf α s x) - gF‖ ≤ (α * L) ^ (s + 1) * ‖gF‖ := by
  have hfp : zStar = x - α • gf zStar := by rw [hg, hz]
  have hxz : ‖x - zStar‖ = α * ‖gF‖ := by
    rw [hz, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hα]
  calc
    ‖gf (innerGradLoop gf α s x) - gF‖
        = ‖gf (innerGradLoop gf α s x) - gf zStar‖ := by rw [hg]
    _ ≤ L * ‖innerGradLoop gf α s x - zStar‖ := hlip _ _
    _ ≤ L * ((α * L) ^ s * ‖x - zStar‖) :=
          mul_le_mul_of_nonneg_left (norm_innerGradLoop_sub_le hα hL hlip hfp s) hL
    _ = (α * L) ^ (s + 1) * ‖gF‖ := by rw [hxz, pow_succ]; ring

/-- Single-step FO-MAML specialization (`s = 1`) of
`Papers.arxiv_2301_06806.norm_grad_innerGradLoop_sub_le`:
`‖gf (x - α • gf x) - gF‖ ≤ (α * L) ^ 2 * ‖gF‖`. -/
theorem norm_grad_innerGradLoop_one_sub_le {gf : H → H} {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    (hlip : ∀ u v : H, ‖gf u - gf v‖ ≤ L * ‖u - v‖) {x zStar gF : H}
    (hz : zStar = x - α • gF) (hg : gf zStar = gF) :
    ‖gf (innerGradLoop gf α 1 x) - gF‖ ≤ (α * L) ^ 2 * ‖gF‖ :=
  norm_grad_innerGradLoop_sub_le hα hL hlip hz hg 1

/-- **Inexact-proximal accuracy of `innerGradLoop`**: for `0 < α`, `0 ≤ L`, `L`-Lipschitz `gf`,
`zStar = x - α • gF`, and `gf zStar = gF`, the `s`-step inner iterate `z_s = innerGradLoop gf α s x`
satisfies the proximal-oracle condition `‖α⁻¹ • (x - z_s) - gF‖ ≤ (α * L) ^ s * ‖gF‖` with
accuracy parameter `δ = (α * L) ^ s`. -/
theorem inv_mul_norm_sub_innerGradLoop_sub_le {gf : H → H} {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (hlip : ∀ u v : H, ‖gf u - gf v‖ ≤ L * ‖u - v‖) {x zStar gF : H}
    (hz : zStar = x - α • gF) (hg : gf zStar = gF) (s : ℕ) :
    ‖α⁻¹ • (x - innerGradLoop gf α s x) - gF‖ ≤ (α * L) ^ s * ‖gF‖ := by
  have hfp : zStar = x - α • gf zStar := by rw [hg, hz]
  have hxz : ‖x - zStar‖ = α * ‖gF‖ := by
    rw [hz, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hα.le]
  have hvec : α⁻¹ • (x - innerGradLoop gf α s x) - gF =
      α⁻¹ • (zStar - innerGradLoop gf α s x) := by
    have hsub : zStar - innerGradLoop gf α s x =
        (x - innerGradLoop gf α s x) - α • gF := by rw [hz, sub_right_comm]
    rw [hsub, smul_sub α⁻¹ (x - innerGradLoop gf α s x) (α • gF), inv_smul_smul₀ hα.ne']
  calc
    ‖α⁻¹ • (x - innerGradLoop gf α s x) - gF‖
        = α⁻¹ * ‖innerGradLoop gf α s x - zStar‖ := by
          rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le), norm_sub_rev]
    _ ≤ α⁻¹ * ((α * L) ^ s * ‖x - zStar‖) :=
          mul_le_mul_of_nonneg_left (norm_innerGradLoop_sub_le hα.le hL hlip hfp s)
            (inv_nonneg.mpr hα.le)
    _ = (α * L) ^ s * ‖gF‖ := by rw [hxz]; field_simp [hα.ne']

/-- **Mismatched inner step-size unnormalized perturbation bound**: if `gf` is `L`-Lipschitz
(`0 ≤ L`), `0 ≤ γ`, `zStar = x - α • gF`, and `gf zStar = gF`, then running `s` inner steps with
step size `γ` instead of `α` satisfies `‖innerGradLoop gf γ s x - (x - γ • gF)‖ ≤`
`γ * ((γ * L) ^ s + |α - γ| * L * ∑ j ∈ range s, (γ * L) ^ j) * ‖gF‖`. -/
theorem norm_innerGradLoop_sub_le_of_step_mismatch {gf : H → H} {α γ L : ℝ}
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hlip : ∀ u v : H, ‖gf u - gf v‖ ≤ L * ‖u - v‖)
    {x zStar gF : H} (hz : zStar = x - α • gF) (hg : gf zStar = gF) (s : ℕ) :
    ‖innerGradLoop gf γ s x - (x - γ • gF)‖ ≤
      γ * ((γ * L) ^ s + |α - γ| * L * ∑ j ∈ Finset.range s, (γ * L) ^ j) * ‖gF‖ := by
  induction s with
  | zero =>
    rw [innerGradLoop_zero, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hγ]
    simp
  | succ l ih =>
    let w : H := x - γ • gF
    have hw_sub_z : w - zStar = (α - γ) • gF := by
      dsimp only [w]; rw [hz, sub_sub_sub_cancel_left, ← sub_smul]
    have hstep_vec : innerGradLoop gf γ (l + 1) x - w =
        γ • (gF - gf (innerGradLoop gf γ l x)) := by
      dsimp only [w]; rw [innerGradLoop_succ, sub_sub_sub_cancel_left, ← smul_sub]
    have hzl_z : ‖innerGradLoop gf γ l x - zStar‖ ≤
        ‖innerGradLoop gf γ l x - w‖ + |α - γ| * ‖gF‖ := by
      calc
        ‖innerGradLoop gf γ l x - zStar‖
            = ‖(innerGradLoop gf γ l x - w) + (w - zStar)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖innerGradLoop gf γ l x - w‖ + ‖w - zStar‖ := norm_add_le _ _
        _ = ‖innerGradLoop gf γ l x - w‖ + |α - γ| * ‖gF‖ := by
              rw [hw_sub_z, norm_smul, Real.norm_eq_abs]
    have hsum_succ : ∑ j ∈ Finset.range (l + 1), (γ * L) ^ j =
        (γ * L) * (∑ j ∈ Finset.range l, (γ * L) ^ j) + 1 := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      exact congr_arg (· + 1) (Finset.sum_congr rfl fun j _ ↦ pow_succ' (γ * L) j)
    calc
      ‖innerGradLoop gf γ (l + 1) x - w‖
          = γ * ‖gf (innerGradLoop gf γ l x) - gf zStar‖ := by
            rw [hstep_vec, ← hg, norm_smul, Real.norm_of_nonneg hγ, norm_sub_rev]
      _ ≤ γ * (L * ‖innerGradLoop gf γ l x - zStar‖) :=
            mul_le_mul_of_nonneg_left (hlip _ _) hγ
      _ ≤ γ * (L * (‖innerGradLoop gf γ l x - w‖ + |α - γ| * ‖gF‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzl_z hL) hγ
      _ ≤ γ * (L * (γ * ((γ * L) ^ l + |α - γ| * L * ∑ j ∈ Finset.range l, (γ * L) ^ j) * ‖gF‖ +
              |α - γ| * ‖gF‖)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hL) hγ
            exact add_le_add ih le_rfl
      _ = γ * ((γ * L) ^ (l + 1) + |α - γ| * L * ∑ j ∈ Finset.range (l + 1), (γ * L) ^ j) *
            ‖gF‖ := by rw [hsum_succ, pow_succ]; ring

/-- **Mismatched inner step-size bound**:
for `0 < γ`, `0 ≤ L`, `L`-Lipschitz `gf`, `zStar = x - α • gF`, and `gf zStar = gF`,
`γ⁻¹ * ‖innerGradLoop gf γ s x - (x - γ • gF)‖ ≤`
`((γ * L) ^ s + |α - γ| * L * ∑ j ∈ range s, (γ * L) ^ j) * ‖gF‖`. -/
theorem inv_mul_norm_innerGradLoop_sub_le_of_step_mismatch {gf : H → H} {α γ L : ℝ}
    (hγ : 0 < γ) (hL : 0 ≤ L) (hlip : ∀ u v : H, ‖gf u - gf v‖ ≤ L * ‖u - v‖)
    {x zStar gF : H} (hz : zStar = x - α • gF) (hg : gf zStar = gF) (s : ℕ) :
    γ⁻¹ * ‖innerGradLoop gf γ s x - (x - γ • gF)‖ ≤
      ((γ * L) ^ s + |α - γ| * L * ∑ j ∈ Finset.range s, (γ * L) ^ j) * ‖gF‖ := by
  have h := mul_le_mul_of_nonneg_left
    (norm_innerGradLoop_sub_le_of_step_mismatch hγ.le hL hlip hz hg s) (inv_nonneg.mpr hγ.le)
  calc
    γ⁻¹ * ‖innerGradLoop gf γ s x - (x - γ • gF)‖
        ≤ γ⁻¹ * (γ * ((γ * L) ^ s + |α - γ| * L * ∑ j ∈ Finset.range s, (γ * L) ^ j) * ‖gF‖) := h
    _ = ((γ * L) ^ s + |α - γ| * L * ∑ j ∈ Finset.range s, (γ * L) ^ j) * ‖gF‖ := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]

/-- Single-step (`s = 1`) specialization of
`Papers.arxiv_2301_06806.inv_mul_norm_innerGradLoop_sub_le_of_step_mismatch`, where the geometric
mismatch sum reduces to `1`:
`γ⁻¹ * ‖innerGradLoop gf γ 1 x - (x - γ • gF)‖ ≤ (γ * L + |α - γ| * L) * ‖gF‖`. -/
theorem inv_mul_norm_innerGradLoop_one_sub_le_of_step_mismatch {gf : H → H} {α γ L : ℝ}
    (hγ : 0 < γ) (hL : 0 ≤ L) (hlip : ∀ u v : H, ‖gf u - gf v‖ ≤ L * ‖u - v‖)
    {x zStar gF : H} (hz : zStar = x - α • gF) (hg : gf zStar = gF) :
    γ⁻¹ * ‖innerGradLoop gf γ 1 x - (x - γ • gF)‖ ≤ (γ * L + |α - γ| * L) * ‖gF‖ := by
  simpa using inv_mul_norm_innerGradLoop_sub_le_of_step_mismatch hγ hL hlip hz hg 1

/-- Concrete 2-step (`s = 2`) scalar quadratic witness demonstrating that the geometric sum factor
`∑ j ∈ range s, (γ * L) ^ j` in
`Papers.arxiv_2301_06806.inv_mul_norm_innerGradLoop_sub_le_of_step_mismatch` cannot be omitted for
`s ≥ 2`: for the `1`-smooth loss `f(z) = -(1 / 2) * z ^ 2` (`gf z = -z`, `L = 1`), objective
parameter `α = 2 / 3 < 1 / L` (so `z ↦ f(z) + (1 / (2 * α)) * (z - x) ^ 2` is `(1 / 2)`-strongly
convex), `γ = 1 / 2`, and `x = 2 / 3`, the unique Moreau proximal minimizer is `zStar = 2` with
`gF = -2`, while `γ⁻¹ * |innerGradLoop gf (1 / 2) 2 (2 / 3) - (x - γ * gF)| = 1 > 5 / 6 =`
`((γ * L) ^ 2 + |α - γ| * L) * |gF|`, matching
`((γ * L) ^ 2 + |α - γ| * L * (1 + γ * L)) * |gF| = 1` with exact equality. -/
theorem innerGradLoop_two_step_mismatch_sharpness :
    let gf : ℝ → ℝ := fun z ↦ -z; let α : ℝ := 2 / 3; let γ : ℝ := 1 / 2
    let L : ℝ := 1; let x : ℝ := 2 / 3; let zStar : ℝ := 2; let gF : ℝ := -2
    zStar = x - α • gF ∧ gf zStar = gF ∧
      (∀ z : ℝ, -(1 / 2 : ℝ) * zStar ^ 2 + (1 / (2 * α)) * (zStar - x) ^ 2 ≤
        -(1 / 2 : ℝ) * z ^ 2 + (1 / (2 * α)) * (z - x) ^ 2) ∧
      γ⁻¹ * ‖innerGradLoop gf γ 2 x - (x - γ • gF)‖ =
        ((γ * L) ^ 2 + |α - γ| * L * ∑ j ∈ Finset.range 2, (γ * L) ^ j) * ‖gF‖ ∧
      ((γ * L) ^ 2 + |α - γ| * L) * ‖gF‖ <
        γ⁻¹ * ‖innerGradLoop gf γ 2 x - (x - γ • gF)‖ := by
  intro gf α γ L x zStar gF
  refine ⟨by norm_num [α, x, zStar, gF, smul_eq_mul], by norm_num [gf, zStar, gF],
    fun z ↦ by dsimp only [α, x, zStar]; nlinarith [sq_nonneg (z - 2)], ?_, ?_⟩
  · rw [innerGradLoop_succ, innerGradLoop_succ, innerGradLoop_zero, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    simp only [gf, α, γ, L, x, gF, smul_eq_mul, Real.norm_eq_abs]; norm_num
  · rw [innerGradLoop_succ, innerGradLoop_succ, innerGradLoop_zero]
    simp only [gf, α, γ, L, x, gF, smul_eq_mul, Real.norm_eq_abs]; norm_num

end InnerLoopBounds

/-! ### FO-MuML, FO-MAML, and Inexact Proximal Meta-Learning Updates and Trajectories -/

section MeanDefs

variable {ι E : Type*}

/-- Population mean `(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, v i` over a finite task family `ι`. -/
noncomputable def taskMean [Fintype ι] [AddCommMonoid E] [Module ℝ E] (v : ι → E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, v i

/-- Definitional unfolding of `Papers.arxiv_2301_06806.taskMean`. -/
theorem taskMean_def [Fintype ι] [AddCommMonoid E] [Module ℝ E] (v : ι → E) :
    taskMean v = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, v i := rfl

@[simp]
theorem taskMean_const [Fintype ι] [Nonempty ι] [AddCommMonoid E] [Module ℝ E] (c : E) :
    taskMean (fun _ : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [taskMean_def, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

@[simp] theorem taskMean_add [Fintype ι] [AddCommMonoid E] [Module ℝ E] (v w : ι → E) :
    taskMean (fun i ↦ v i + w i) = taskMean v + taskMean w := by
  simp only [taskMean_def, Finset.sum_add_distrib, smul_add]

@[simp] theorem taskMean_sub [Fintype ι] [AddCommGroup E] [Module ℝ E] (v w : ι → E) :
    taskMean (fun i ↦ v i - w i) = taskMean v - taskMean w := by
  simp only [taskMean_def, Finset.sum_sub_distrib, smul_sub]

@[simp] theorem taskMean_smul [Fintype ι] [AddCommMonoid E] [Module ℝ E] (c : ℝ) (v : ι → E) :
    taskMean (fun i ↦ c • v i) = c • taskMean v := by
  rw [taskMean_def, taskMean_def, ← smul_sum, smul_comm]

/-- Empirical minibatch average `(τ : ℝ)⁻¹ • ∑ j : Fin τ, v (b j)` of a task-indexed vector family
`v : ι → E` over a sampled tuple `b : Fin τ → ι` of batch size `τ`. -/
noncomputable def minibatchMean [AddCommMonoid E] [Module ℝ E] {τ : ℕ} (v : ι → E)
    (b : Fin τ → ι) : E :=
  (τ : ℝ)⁻¹ • ∑ j : Fin τ, v (b j)

/-- Definitional unfolding of `Papers.arxiv_2301_06806.minibatchMean`. -/
theorem minibatchMean_def [AddCommMonoid E] [Module ℝ E] {τ : ℕ} (v : ι → E) (b : Fin τ → ι) :
    minibatchMean v b = (τ : ℝ)⁻¹ • ∑ j : Fin τ, v (b j) := rfl

@[simp] theorem minibatchMean_zero [AddCommMonoid E] [Module ℝ E] (v : ι → E) (b : Fin 0 → ι) :
    minibatchMean v b = 0 := by simp [minibatchMean_def]

@[simp] theorem minibatchMean_const [AddCommMonoid E] [Module ℝ E] {τ : ℕ} (hτ : 0 < τ) (c : E)
    (b : Fin τ → ι) :
    minibatchMean (fun _ : ι ↦ c) b = c := by
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  rw [minibatchMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hτ0, one_smul]

@[simp] theorem minibatchMean_add [AddCommMonoid E] [Module ℝ E] {τ : ℕ} (v w : ι → E)
    (b : Fin τ → ι) :
    minibatchMean (fun i ↦ v i + w i) b = minibatchMean v b + minibatchMean w b := by
  simp only [minibatchMean_def, Finset.sum_add_distrib, smul_add]

@[simp] theorem minibatchMean_sub [AddCommGroup E] [Module ℝ E] {τ : ℕ} (v w : ι → E)
    (b : Fin τ → ι) :
    minibatchMean (fun i ↦ v i - w i) b = minibatchMean v b - minibatchMean w b := by
  simp only [minibatchMean_def, Finset.sum_sub_distrib, smul_sub]

@[simp] theorem minibatchMean_smul [AddCommMonoid E] [Module ℝ E] {τ : ℕ} (c : ℝ) (v : ι → E)
    (b : Fin τ → ι) :
    minibatchMean (fun i ↦ c • v i) b = c • minibatchMean v b := by
  rw [minibatchMean_def, minibatchMean_def, ← smul_sum, smul_comm]

end MeanDefs

section OuterAlgorithms

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One outer-loop step of the general inexact-proximal first-order multistep meta-learning
algorithm: given task gradients `gf : ι → E → E`, approximate proximal iterates
`proxEst : ι → E → E` (`z_i^k = proxEst i x^k`), outer step size `β : ℝ`, and sampled minibatch
`b : Fin τ → ι`, returns `x - (β / τ) • ∑ j : Fin τ, gf (b j) (proxEst (b j) x)`. -/
noncomputable def inexactProxStep {τ : ℕ} (gf proxEst : ι → E → E) (β : ℝ) (b : Fin τ → ι)
    (x : E) : E :=
  x - (β / (τ : ℝ)) • ∑ j : Fin τ, gf (b j) (proxEst (b j) x)

/-- Definitional unfolding of `Papers.arxiv_2301_06806.inexactProxStep`. -/
theorem inexactProxStep_def {τ : ℕ} (gf proxEst : ι → E → E) (β : ℝ) (b : Fin τ → ι) (x : E) :
    inexactProxStep gf proxEst β b x =
      x - (β / (τ : ℝ)) • ∑ j : Fin τ, gf (b j) (proxEst (b j) x) := rfl

/-- Representation of `Papers.arxiv_2301_06806.inexactProxStep` via
`Papers.arxiv_2301_06806.minibatchMean`. -/
theorem inexactProxStep_eq_sub_smul_minibatchMean {τ : ℕ} (gf proxEst : ι → E → E) (β : ℝ)
    (b : Fin τ → ι) (x : E) :
    inexactProxStep gf proxEst β b x =
      x - β • minibatchMean (fun i ↦ gf i (proxEst i x)) b := by
  rw [inexactProxStep_def, minibatchMean_def, smul_smul, div_eq_mul_inv]

/-- One outer-loop step of `FO-MuML` with `s` anchored inner gradient steps of step size `α` and
outer step size `β` on minibatch `b : Fin τ → ι`. -/
noncomputable def foMumlStep {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (s : ℕ) (b : Fin τ → ι)
    (x : E) : E :=
  x - (β / (τ : ℝ)) • ∑ j : Fin τ, gf (b j) (innerGradLoop (gf (b j)) α s x)

/-- Definitional unfolding of `Papers.arxiv_2301_06806.foMumlStep`. -/
theorem foMumlStep_def {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (s : ℕ) (b : Fin τ → ι) (x : E) :
    foMumlStep gf α β s b x =
      x - (β / (τ : ℝ)) • ∑ j : Fin τ, gf (b j) (innerGradLoop (gf (b j)) α s x) := rfl

/-- Exact identification of `Papers.arxiv_2301_06806.foMumlStep` as
`Papers.arxiv_2301_06806.inexactProxStep` with proximal estimator
`fun i x ↦ innerGradLoop (gf i) α s x`. -/
theorem foMumlStep_eq_inexactProxStep {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (s : ℕ)
    (b : Fin τ → ι) (x : E) :
    foMumlStep gf α β s b x =
      inexactProxStep gf (fun i y ↦ innerGradLoop (gf i) α s y) β b x := rfl

/-- One outer-loop step of `FO-MAML` with inner step size `α` and outer step size `β` on minibatch
`b : Fin τ → ι`: `x - (β / τ) • ∑ j : Fin τ, gf (b j) (x - α • gf (b j) x)`. -/
noncomputable def foMamlStep {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (b : Fin τ → ι) (x : E) : E :=
  x - (β / (τ : ℝ)) • ∑ j : Fin τ, gf (b j) (x - α • gf (b j) x)

/-- Definitional unfolding of `Papers.arxiv_2301_06806.foMamlStep`. -/
theorem foMamlStep_def {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (b : Fin τ → ι) (x : E) :
    foMamlStep gf α β b x =
      x - (β / (τ : ℝ)) • ∑ j : Fin τ, gf (b j) (x - α • gf (b j) x) := rfl

/-- `FO-MAML` is the `s = 1` specialization of `FO-MuML`. -/
@[simp, grind =]
theorem foMamlStep_eq_foMumlStep_one {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (b : Fin τ → ι) (x : E) :
    foMamlStep gf α β b x = foMumlStep gf α β 1 b x := rfl

/-- Exact identification of `Papers.arxiv_2301_06806.foMamlStep` as
`Papers.arxiv_2301_06806.inexactProxStep` with one-step inner gradient update
`fun i y ↦ y - α • gf i y`. -/
theorem foMamlStep_eq_inexactProxStep {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (b : Fin τ → ι)
    (x : E) :
    foMamlStep gf α β b x =
      inexactProxStep gf (fun i y ↦ y - α • gf i y) β b x := rfl

/-- Recursive trajectory of the general inexact-proximal meta-learning algorithm allowing
step-dependent approximate proximal operators `proxEst : ℕ → ι → E → E` and a sequence of sampled
minibatches `b : ℕ → Fin τ → ι` starting from `x₀ : E`. -/
noncomputable def inexactProxIter {τ : ℕ} (gf : ι → E → E) (proxEst : ℕ → ι → E → E) (β : ℝ)
    (b : ℕ → Fin τ → ι) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => inexactProxStep gf (proxEst k) β (b k) (inexactProxIter gf proxEst β b x₀ k)

/-- Structural pattern-matching characterization of `Papers.arxiv_2301_06806.inexactProxIter`. -/
theorem inexactProxIter_def {τ : ℕ} (gf : ι → E → E) (proxEst : ℕ → ι → E → E) (β : ℝ)
    (b : ℕ → Fin τ → ι) (x₀ : E) (k : ℕ) :
    inexactProxIter gf proxEst β b x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => inexactProxStep gf (proxEst m) β (b m) (inexactProxIter gf proxEst β b x₀ m) := by
  cases k <;> rfl

@[simp, grind =] theorem inexactProxIter_zero {τ : ℕ} (gf : ι → E → E) (proxEst : ℕ → ι → E → E)
    (β : ℝ) (b : ℕ → Fin τ → ι) (x₀ : E) :
    inexactProxIter gf proxEst β b x₀ 0 = x₀ := rfl

@[simp, grind =] theorem inexactProxIter_succ {τ : ℕ} (gf : ι → E → E) (proxEst : ℕ → ι → E → E)
    (β : ℝ) (b : ℕ → Fin τ → ι) (x₀ : E) (k : ℕ) :
    inexactProxIter gf proxEst β b x₀ (k + 1) =
      inexactProxStep gf (proxEst k) β (b k) (inexactProxIter gf proxEst β b x₀ k) := rfl

/-- Recursive trajectory of `FO-MuML` with `s` inner gradient steps of step size `α`, outer step
size `β`, and minibatch sequence `b : ℕ → Fin τ → ι` starting from `x₀ : E`. -/
noncomputable def foMumlIter {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (s : ℕ) (b : ℕ → Fin τ → ι)
    (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => foMumlStep gf α β s (b k) (foMumlIter gf α β s b x₀ k)

/-- Structural pattern-matching characterization of `Papers.arxiv_2301_06806.foMumlIter`. -/
theorem foMumlIter_def {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (s : ℕ) (b : ℕ → Fin τ → ι)
    (x₀ : E) (k : ℕ) :
    foMumlIter gf α β s b x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => foMumlStep gf α β s (b m) (foMumlIter gf α β s b x₀ m) := by
  cases k <;> rfl

@[simp, grind =] theorem foMumlIter_zero {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (s : ℕ)
    (b : ℕ → Fin τ → ι) (x₀ : E) :
    foMumlIter gf α β s b x₀ 0 = x₀ := rfl

@[simp, grind =] theorem foMumlIter_succ {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (s : ℕ)
    (b : ℕ → Fin τ → ι) (x₀ : E) (k : ℕ) :
    foMumlIter gf α β s b x₀ (k + 1) =
      foMumlStep gf α β s (b k) (foMumlIter gf α β s b x₀ k) := rfl

/-- `Papers.arxiv_2301_06806.foMumlIter` is an instance of
`Papers.arxiv_2301_06806.inexactProxIter` with stationary inner-loop proximal estimator
`fun _ i y ↦ innerGradLoop (gf i) α s y`. -/
theorem foMumlIter_eq_inexactProxIter {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (s : ℕ)
    (b : ℕ → Fin τ → ι) (x₀ : E) (k : ℕ) :
    foMumlIter gf α β s b x₀ k =
      inexactProxIter gf (fun _ i y ↦ innerGradLoop (gf i) α s y) β b x₀ k := by
  induction k with
  | zero => rfl
  | succ m ih => rw [foMumlIter_succ, inexactProxIter_succ, ih, foMumlStep_eq_inexactProxStep]

/-- Recursive trajectory of `FO-MAML` with inner step size `α`, outer step size `β`, and minibatch
sequence `b : ℕ → Fin τ → ι` starting from `x₀ : E`. -/
noncomputable def foMamlIter {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (b : ℕ → Fin τ → ι)
    (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => foMamlStep gf α β (b k) (foMamlIter gf α β b x₀ k)

/-- Structural pattern-matching characterization of `Papers.arxiv_2301_06806.foMamlIter`. -/
theorem foMamlIter_def {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (b : ℕ → Fin τ → ι) (x₀ : E) (k : ℕ) :
    foMamlIter gf α β b x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => foMamlStep gf α β (b m) (foMamlIter gf α β b x₀ m) := by
  cases k <;> rfl

@[simp, grind =] theorem foMamlIter_zero {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (b : ℕ → Fin τ → ι)
    (x₀ : E) :
    foMamlIter gf α β b x₀ 0 = x₀ := rfl

@[simp, grind =] theorem foMamlIter_succ {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (b : ℕ → Fin τ → ι)
    (x₀ : E) (k : ℕ) :
    foMamlIter gf α β b x₀ (k + 1) =
      foMamlStep gf α β (b k) (foMamlIter gf α β b x₀ k) := rfl

/-- The `FO-MAML` trajectory equals the `s = 1` specialization of `FO-MuML`. -/
@[simp, grind =] theorem foMamlIter_eq_foMumlIter_one {τ : ℕ} (gf : ι → E → E) (α β : ℝ)
    (b : ℕ → Fin τ → ι) (x₀ : E) (k : ℕ) :
    foMamlIter gf α β b x₀ k = foMumlIter gf α β 1 b x₀ k := by
  induction k with
  | zero => rfl
  | succ m ih => rw [foMamlIter_succ, foMumlIter_succ, ih, foMamlStep_eq_foMumlStep_one]

/-- Exact identification of `Papers.arxiv_2301_06806.foMamlIter` as
`Papers.arxiv_2301_06806.inexactProxIter` with one-step inner update
`fun _ i y ↦ y - α • gf i y`. -/
theorem foMamlIter_eq_inexactProxIter {τ : ℕ} (gf : ι → E → E) (α β : ℝ) (b : ℕ → Fin τ → ι)
    (x₀ : E) (k : ℕ) :
    foMamlIter gf α β b x₀ k =
      inexactProxIter gf (fun _ i y ↦ y - α • gf i y) β b x₀ k := by
  rw [foMamlIter_eq_foMumlIter_one, foMumlIter_eq_inexactProxIter]; rfl

end OuterAlgorithms

/-! ### Uniform With-Replacement Minibatch Combinatorial Identities -/

section MinibatchCombinatorics

variable {ι : Type*} [Fintype ι]

private lemma card_fiber_eval_eq [DecidableEq ι] {τ : ℕ} (j : Fin τ) (i : ι) :
    (Finset.univ.filter (fun b : Fin τ → ι ↦ b j = i)).card =
      Fintype.card ι ^ (τ - 1) := by
  have hcard_all : Fintype.card (Fin τ → ι) =
      Fintype.card ι * (Finset.univ.filter (fun b : Fin τ → ι ↦ b j = i)).card := by
    have hbij : ∀ i' : ι,
        (Finset.univ.filter (fun b : Fin τ → ι ↦ b j = i')).card =
          (Finset.univ.filter (fun b : Fin τ → ι ↦ b j = i)).card := fun i' ↦ by
      refine Finset.card_bij (fun b _ ↦ Function.update b j i) (fun _ _ ↦ by simp) ?_ ?_
      · intro b₁ hb₁ b₂ hb₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        ext l
        by_cases hlj : l = j
        · rw [hlj, hb₁, hb₂]
        · simpa [Function.update_of_ne hlj] using congr_fun hEq l
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨Function.update b j i', by simp, ?_⟩
        ext l; by_cases hlj : l = j <;> simp [hlj, hb]
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin τ → ι))) (t := (Finset.univ : Finset ι))
      (f := fun b ↦ b j) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_congr rfl fun i' _ ↦ hbij i', Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  have hτ : 1 ≤ τ := Nat.succ_le_of_lt (Nat.zero_le j.1 |>.trans_lt j.isLt)
  have hpow : Fintype.card (Fin τ → ι) = Fintype.card ι * Fintype.card ι ^ (τ - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    conv_lhs => rw [← Nat.sub_add_cancel hτ]
    rw [pow_succ']
  have hcpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  exact Nat.eq_of_mul_eq_mul_left hcpos (hcard_all.symm.trans hpow)

private lemma card_fiber_pair_eval_eq [DecidableEq ι] {τ : ℕ} {j₁ j₂ : Fin τ} (hne : j₁ ≠ j₂)
    (i₁ i₂ : ι) :
    (Finset.univ.filter (fun b : Fin τ → ι ↦ b j₁ = i₁ ∧ b j₂ = i₂)).card =
      Fintype.card ι ^ (τ - 2) := by
  have hτ : 2 ≤ τ := by by_contra hlt; exact hne (Fin.ext (by omega))
  have hcard_all : Fintype.card (Fin τ → ι) =
      (Fintype.card ι * Fintype.card ι) *
        (Finset.univ.filter (fun b : Fin τ → ι ↦ b j₁ = i₁ ∧ b j₂ = i₂)).card := by
    have hbij : ∀ p : ι × ι,
        (Finset.univ.filter (fun b : Fin τ → ι ↦ (b j₁, b j₂) = p)).card =
          (Finset.univ.filter (fun b : Fin τ → ι ↦ b j₁ = i₁ ∧ b j₂ = i₂)).card := fun p ↦ by
      refine Finset.card_bij
        (fun b _ ↦ Function.update (Function.update b j₁ i₁) j₂ i₂)
        (fun _ _ ↦ by simp [Function.update_of_ne hne]) ?_ ?_
      · intro b₁ hb₁ b₂ hb₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        obtain ⟨hb₁_1, hb₁_2⟩ := Prod.mk.inj hb₁
        obtain ⟨hb₂_1, hb₂_2⟩ := Prod.mk.inj hb₂
        ext l
        by_cases hlj₁ : l = j₁
        · rw [hlj₁, hb₁_1, hb₂_1]
        · by_cases hlj₂ : l = j₂
          · rw [hlj₂, hb₁_2, hb₂_2]
          · simpa [Function.update_of_ne hlj₁, Function.update_of_ne hlj₂] using congr_fun hEq l
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨Function.update (Function.update b j₁ p.1) j₂ p.2,
          by simp [Function.update_of_ne hne], ?_⟩
        ext l
        by_cases hlj₁ : l = j₁
        · simp [hlj₁, hb.1, Function.update_of_ne hne]
        · by_cases hlj₂ : l = j₂ <;> simp [hlj₁, hlj₂, hb.2]
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin τ → ι))) (t := (Finset.univ : Finset (ι × ι)))
      (f := fun b ↦ (b j₁, b j₂)) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_congr rfl fun p _ ↦ hbij p, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, smul_eq_mul]
  have hpow : Fintype.card (Fin τ → ι) =
      (Fintype.card ι * Fintype.card ι) * Fintype.card ι ^ (τ - 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    conv_lhs => rw [← Nat.sub_add_cancel hτ]
    rw [pow_add, sq]; ring
  have hpos : 0 < Fintype.card ι * Fintype.card ι :=
    Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨i₁⟩) (Fintype.card_pos_iff.mpr ⟨i₁⟩)
  exact Nat.eq_of_mul_eq_mul_left hpos (hcard_all.symm.trans hpow)

/-- Exact sum of a single coordinate `b ↦ v (b j)` over all `b : Fin τ → ι`. -/
theorem sum_eval_minibatch_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {τ : ℕ} (j : Fin τ) (v : ι → E) :
    ∑ b : Fin τ → ι, v (b j) = (Fintype.card ι ^ (τ - 1) : ℝ) • ∑ i : ι, v i := by
  classical
  have hpart := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin τ → ι)))
    (t := (Finset.univ : Finset ι)) (g := fun b ↦ b j) (fun _ _ ↦ Finset.mem_univ _)
    (f := fun b ↦ v (b j))).symm
  rw [hpart, smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : ∑ b ∈ Finset.univ.filter (fun b : Fin τ → ι ↦ b j = i), v (b j) =
      ∑ _b ∈ Finset.univ.filter (fun b : Fin τ → ι ↦ b j = i), v i :=
    Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]
  rw [hcongr, Finset.sum_const, card_fiber_eval_eq j i, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]

/-- Combinatorial unbiasedness of `Papers.arxiv_2301_06806.minibatchMean` summed over all tuples
`b : Fin τ → ι` (`0 < τ`). -/
theorem sum_minibatchMean_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] [Nonempty ι]
    {τ : ℕ} (hτ : 0 < τ) (v : ι → E) :
    (Fintype.card (Fin τ → ι) : ℝ)⁻¹ • ∑ b : Fin τ → ι, minibatchMean v b = taskMean v := by
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [minibatchMean_def]
  rw [← smul_sum, Finset.sum_comm]
  have hinner : ∑ j : Fin τ, ∑ b : Fin τ → ι, v (b j) =
      (τ : ℝ) • (Fintype.card ι ^ (τ - 1) : ℝ) • ∑ i : ι, v i := by
    rw [Finset.sum_congr rfl fun j _ ↦ sum_eval_minibatch_eq j v, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hinner, smul_smul, smul_smul, smul_smul, taskMean_def, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  congr 1
  have hpow : (Fintype.card ι : ℝ) ^ τ =
      (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) ^ (τ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hτ]
    rw [pow_succ']
  rw [hpow]; field_simp [hτ0, hn0]

/-- Centered Pythagorean variance identity for `Papers.arxiv_2301_06806.taskMean` in any real
inner product space: `(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i - taskMean v‖ ^ 2 =`
`((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i‖ ^ 2) - ‖taskMean v‖ ^ 2`. -/
theorem inv_card_mul_sum_norm_sub_taskMean_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nonempty ι] (v : ι → H) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i - taskMean v‖ ^ 2 =
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i‖ ^ 2) - ‖taskMean v‖ ^ 2 := by
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_v : ∑ i : ι, v i = (Fintype.card ι : ℝ) • taskMean v := by
    rw [taskMean_def, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  have hexp : ∑ i : ι, ‖v i - taskMean v‖ ^ 2 =
      (∑ i : ι, ‖v i‖ ^ 2) - (Fintype.card ι : ℝ) * ‖taskMean v‖ ^ 2 := by
    calc
      ∑ i : ι, ‖v i - taskMean v‖ ^ 2
          = ∑ i : ι, (‖v i‖ ^ 2 - 2 * ⟪v i, taskMean v⟫_ℝ + ‖taskMean v‖ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ norm_sub_sq_real _ _
      _ = (∑ i : ι, ‖v i‖ ^ 2) - 2 * ⟪∑ i : ι, v i, taskMean v⟫_ℝ +
            (Fintype.card ι : ℝ) * ‖taskMean v‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∑ i : ι, ‖v i‖ ^ 2) - (Fintype.card ι : ℝ) * ‖taskMean v‖ ^ 2 := by
            rw [hsum_v, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  rw [hexp, mul_sub, inv_mul_cancel_left₀ hn0]

/-- Centered variance upper bound for `Papers.arxiv_2301_06806.taskMean`:
`(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i - taskMean v‖ ^ 2 ≤`
`(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i‖ ^ 2`. -/
theorem inv_card_mul_sum_norm_sub_taskMean_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nonempty ι] (v : ι → H) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i - taskMean v‖ ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i‖ ^ 2 := by
  rw [inv_card_mul_sum_norm_sub_taskMean_sq_eq]
  linarith [sq_nonneg ‖taskMean v‖]

/-- **Exact combinatorial variance identity for uniform with-replacement minibatches**: in any real
inner product space `H`, for `0 < τ` and `[Nonempty ι]`, averaging
`‖minibatchMean v b - taskMean v‖ ^ 2` uniformly over all `b : Fin τ → ι` equals
`(τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i - taskMean v‖ ^ 2)`. -/
theorem sum_norm_minibatchMean_sub_taskMean_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nonempty ι] {τ : ℕ} (hτ : 0 < τ) (v : ι → H) :
    (Fintype.card (Fin τ → ι) : ℝ)⁻¹ *
        ∑ b : Fin τ → ι, ‖minibatchMean v b - taskMean v‖ ^ 2 =
      (τ : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i - taskMean v‖ ^ 2) := by
  classical
  let u : ι → H := fun i ↦ v i - taskMean v
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hu_zero : ∑ i : ι, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, taskMean_def, smul_smul, mul_inv_cancel₀ hn0, one_smul, sub_self]
  have hdiff : ∀ b : Fin τ → ι,
      ‖minibatchMean v b - taskMean v‖ ^ 2 = (τ : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin τ, u (b j)‖ ^ 2 := by
    intro b
    have hmb : minibatchMean v b - taskMean v = (τ : ℝ)⁻¹ • ∑ j : Fin τ, u (b j) := by
      rw [← minibatchMean_const hτ (taskMean v) b, ← minibatchMean_sub, minibatchMean_def]
    rw [hmb, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hexpand : ∀ b : Fin τ → ι,
      ‖∑ j : Fin τ, u (b j)‖ ^ 2 =
        (∑ j : Fin τ, ‖u (b j)‖ ^ 2) +
          ∑ j₁ : Fin τ, ∑ j₂ : Fin τ, if j₁ ≠ j₂ then ⟪u (b j₁), u (b j₂)⟫_ℝ else 0 := by
    intro b
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hrow : ∀ j₁ ∈ (Finset.univ : Finset (Fin τ)),
        ⟪u (b j₁), ∑ j₂ : Fin τ, u (b j₂)⟫_ℝ =
          ‖u (b j₁)‖ ^ 2 + ∑ j₂ : Fin τ, if j₁ ≠ j₂ then ⟪u (b j₁), u (b j₂)⟫_ℝ else 0 := by
      intro j₁ _
      rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), real_inner_self_eq_norm_sq]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun j₂ hj₂ ↦ by simp [(Finset.mem_erase.mp hj₂).1.symm]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  have hoff_zero : ∀ j₁ j₂ : Fin τ, j₁ ≠ j₂ →
      ∑ b : Fin τ → ι, ⟪u (b j₁), u (b j₂)⟫_ℝ = 0 := by
    intro j₁ j₂ hne
    have hpart := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin τ → ι)))
      (t := (Finset.univ : Finset (ι × ι))) (g := fun b ↦ (b j₁, b j₂))
      (fun _ _ ↦ Finset.mem_univ _) (f := fun b ↦ ⟪u (b j₁), u (b j₂)⟫_ℝ)).symm
    rw [hpart]
    have hpair : ∀ p : ι × ι,
        (∑ b ∈ Finset.univ.filter (fun b : Fin τ → ι ↦ (b j₁, b j₂) = p),
            ⟪u (b j₁), u (b j₂)⟫_ℝ) =
          (Fintype.card ι ^ (τ - 2) : ℝ) * ⟪u p.1, u p.2⟫_ℝ := fun p ↦ by
      have hcongr :
          (∑ b ∈ Finset.univ.filter (fun b : Fin τ → ι ↦ (b j₁, b j₂) = p),
              ⟪u (b j₁), u (b j₂)⟫_ℝ) =
            ∑ _b ∈ Finset.univ.filter (fun b : Fin τ → ι ↦ b j₁ = p.1 ∧ b j₂ = p.2),
              ⟪u p.1, u p.2⟫_ℝ := by
        refine Finset.sum_congr (by ext b; simp [Prod.ext_iff]) fun b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [hb.1, hb.2]
      rw [hcongr, Finset.sum_const, card_fiber_pair_eval_eq hne p.1 p.2, nsmul_eq_mul, Nat.cast_pow]
    rw [Finset.sum_congr rfl fun p _ ↦ hpair p, ← Finset.mul_sum, Fintype.sum_prod_type]
    have hsum_inner : ∑ i₁ : ι, ∑ i₂ : ι, ⟪u i₁, u i₂⟫_ℝ = 0 := by
      simp_rw [← inner_sum, hu_zero, inner_zero_right, Finset.sum_const_zero]
    rw [hsum_inner, mul_zero]
  have hsum_off :
      ∑ b : Fin τ → ι, ∑ j₁ : Fin τ, ∑ j₂ : Fin τ,
          (if j₁ ≠ j₂ then ⟪u (b j₁), u (b j₂)⟫_ℝ else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
    by_cases hne : j₁ ≠ j₂
    · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]; exact hoff_zero j₁ j₂ hne
    · simp [hne]
  have hsum_diag :
      ∑ b : Fin τ → ι, ∑ j : Fin τ, ‖u (b j)‖ ^ 2 =
        (τ : ℝ) * (Fintype.card ι : ℝ) ^ (τ - 1) * ∑ i : ι, ‖u i‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hj : ∀ j : Fin τ,
        ∑ b : Fin τ → ι, ‖u (b j)‖ ^ 2 =
          (Fintype.card ι : ℝ) ^ (τ - 1) * ∑ i : ι, ‖u i‖ ^ 2 := fun j ↦ by
      simpa only [smul_eq_mul, Nat.cast_pow] using sum_eval_minibatch_eq j (fun i ↦ ‖u i‖ ^ 2)
    rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]
  have hpow : (Fintype.card (Fin τ → ι) : ℝ) =
      (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) ^ (τ - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    conv_lhs => rw [← Nat.sub_add_cancel hτ]
    rw [pow_succ']
  have hpow_ne : ((Fintype.card ι : ℝ) ^ (τ - 1)) ≠ 0 := by positivity
  simp_rw [hdiff]
  rw [← Finset.mul_sum]
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, hsum_off, add_zero, hsum_diag, hpow]
  dsimp only [u]; field_simp [hτ0, hn0, hpow_ne]

end MinibatchCombinatorics

end Papers.arxiv_2301_06806

end
