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

public import Papers.arxiv_2305_19364.KHessianOperator
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Profile PDE, Evolution PDE, Scaling Group, Mass Conservation, and Blow-Up

Definitions and reduction theorems for the $k$-Hessian profile PDE, the $k$-Hessian evolution
equation $u_t = S_k(D^2 u)$, its three-parameter scaling symmetry, Type I/II/III self-similar
ansätze, total mass scaling and conservation laws, and finite-time $L^\infty$ blow-up from
Section 1 of `arXiv:2305.19364`.

## Main declarations

* `Papers.arxiv_2305_19364.IsProfilePDESolution`: classical positive solution of
  $S_k(D^2 V) + \alpha V + \beta \langle \xi, \nabla V \rangle = 0$ with $V(0) = a$.
* `Papers.arxiv_2305_19364.IsKHessianEvolutionSolution`,
  `Papers.arxiv_2305_19364.IsKHessianEvolutionSolutionOn`: global and local classical solutions of
  $u_t = S_k(D^2 u)$.
* `Papers.arxiv_2305_19364.rescaleEvolution`,
  `Papers.arxiv_2305_19364.IsKHessianEvolutionSolution.rescale`,
  `Papers.arxiv_2305_19364.IsKHessianEvolutionSolution.rescale_inv`,
  `Papers.arxiv_2305_19364.IsKHessianEvolutionSolution.rescale_heat`,
  `Papers.arxiv_2305_19364.rescaleEvolution_counterexample_of_mul_pow_eq`: scaling group
  invariance and heat specialization.
* `Papers.arxiv_2305_19364.IsSelfSimilarExponent`,
  `Papers.arxiv_2305_19364.typeISolution`,
  `Papers.arxiv_2305_19364.typeIISolution`,
  `Papers.arxiv_2305_19364.typeIIISolution`: Type I/II/III self-similar ansätze and PDE
  reductions (global and on open cones).
* `Papers.arxiv_2305_19364.solutionMass`,
  `Papers.arxiv_2305_19364.solutionMass_typeISolution_const_of_eq`,
  `Papers.arxiv_2305_19364.solutionMass_typeIISolution_const_of_eq`,
  `Papers.arxiv_2305_19364.solutionMass_typeIIISolution_not_const`: total mass scaling laws,
  conservation for Type I/II when $\alpha = n\beta$, and non-conservation for Type III.
* `Papers.arxiv_2305_19364.BlowsUpAtTime`: finite-time $L^\infty$ blow-up at $T < \infty$.

## Source correspondence

* Section 1 (`k-Hessian_similarity_solutions.tex`, lines 93–153): ,
  , scaling group $(Su)(t,x) = c u(at, bx)$, ,
  , , , , and finite-time
  blow-up.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2305_19364

/-- Classical positive solution of the $k$-Hessian profile equation
$S_k(D^2 V) + \alpha V + \beta \langle \xi, \nabla V(\xi) \rangle = 0$ on $\mathbb{R}^n$ with
central value $V(0) = a$. -/
def IsProfilePDESolution (n k : ℕ) (α β a : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 2 V ∧ V 0 = a ∧ (∀ x, 0 < V x) ∧
    ∀ x, TauCeti.PDE.kHessianOp k V x + α * V x + β * inner ℝ x (gradient V x) = 0

/-- Definitional unfolding of `IsProfilePDESolution`. -/
@[grind =]
theorem isProfilePDESolution_iff (n k : ℕ) (α β a : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsProfilePDESolution n k α β a V ↔
      ContDiff ℝ 2 V ∧ V 0 = a ∧ (∀ x, 0 < V x) ∧
        ∀ x, TauCeti.PDE.kHessianOp k V x + α * V x + β * inner ℝ x (gradient V x) = 0 :=
  Iff.rfl

/-- Classical solution of the $k$-Hessian evolution equation $u_t = S_k(D^2 u)$ on
$I \times \mathbb{R}^n$. -/
def IsKHessianEvolutionSolution (n k : ℕ) (I : Set ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ t ∈ I, ContDiff ℝ 2 (u t)) ∧
    ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin n),
      HasDerivAt (fun s ↦ u s x) (TauCeti.PDE.kHessianOp k (u t) x) t

/-- Definitional unfolding of `IsKHessianEvolutionSolution`. -/
@[grind =]
theorem isKHessianEvolutionSolution_iff (n k : ℕ) (I : Set ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsKHessianEvolutionSolution n k I u ↔
      (∀ t ∈ I, ContDiff ℝ 2 (u t)) ∧
        ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin n),
          HasDerivAt (fun s ↦ u s x) (TauCeti.PDE.kHessianOp k (u t) x) t :=
  Iff.rfl

/-- Every `IsKHessianEvolutionSolution` is differentiable in time on $I$ and satisfies
$\partial_t u(t, x) = S_k(D^2 u(t))(x)$. -/
theorem IsKHessianEvolutionSolution.deriv_eq {n k : ℕ} {I : Set ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsKHessianEvolutionSolution n k I u) {t : ℝ} (ht : t ∈ I)
    (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ u s x) t = TauCeti.PDE.kHessianOp k (u t) x :=
  (hu.2 t ht x).deriv

/-- Every `IsKHessianEvolutionSolution` is differentiable in time on $I$ at each spatial point. -/
theorem IsKHessianEvolutionSolution.differentiableOn_time {n k : ℕ} {I : Set ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsKHessianEvolutionSolution n k I u) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableOn ℝ (fun t ↦ u t x) I :=
  fun t ht ↦ (hu.2 t ht x).differentiableAt.differentiableWithinAt

/-- Local classical solution of $u_t = S_k(D^2 u)$ on a spacetime region
$\Omega \subseteq \mathbb{R} \times \mathbb{R}^n$. -/
def IsKHessianEvolutionSolutionOn (n k : ℕ) (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsOpen Ω ∧
    (∀ p ∈ Ω, ContDiffAt ℝ 2 (u p.1) p.2) ∧
    ∀ p ∈ Ω, HasDerivAt (fun s ↦ u s p.2) (TauCeti.PDE.kHessianOp k (u p.1) p.2) p.1

/-- Definitional unfolding of `IsKHessianEvolutionSolutionOn`. -/
@[grind =]
theorem isKHessianEvolutionSolutionOn_iff (n k : ℕ) (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsKHessianEvolutionSolutionOn n k Ω u ↔
      IsOpen Ω ∧
        (∀ p ∈ Ω, ContDiffAt ℝ 2 (u p.1) p.2) ∧
        ∀ p ∈ Ω, HasDerivAt (fun s ↦ u s p.2) (TauCeti.PDE.kHessianOp k (u p.1) p.2) p.1 :=
  Iff.rfl

/-- An evolution solution on an open time interval $I$ restricts to a local spacetime solution
on $I \times \mathbb{R}^n$. -/
theorem IsKHessianEvolutionSolution.toOn {n k : ℕ} {I : Set ℝ} (hIo : IsOpen I)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsKHessianEvolutionSolution n k I u) :
    IsKHessianEvolutionSolutionOn n k (I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) u :=
  ⟨hIo.prod isOpen_univ, fun p hp ↦ (hu.1 p.1 hp.1).contDiffAt, fun p hp ↦ hu.2 p.1 hp.1 p.2⟩

/-- Three-parameter scaling action $(S u)(t, x) = c\, u(a t, b x)$ on spacetime functions. -/
def rescaleEvolution {n : ℕ} (a b c : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c * u (a * t) (b • x)

/-- Definitional unfolding of `rescaleEvolution`. -/
theorem rescaleEvolution_def {n : ℕ} (a b c : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    rescaleEvolution a b c u = fun t x ↦ c * u (a * t) (b • x) :=
  (rfl)

/-- Pointwise evaluation of `rescaleEvolution`. -/
@[simp, grind =]
theorem rescaleEvolution_apply {n : ℕ} (a b c : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rescaleEvolution a b c u t x = c * u (a * t) (b • x) :=
  (rfl)

/-- Scaling group invariance of $u_t = S_k(D^2 u)$ ($1 \le k$): for $(S u)(t, x) = c\, u(a t, b x)$,
$\partial_t(S u) = c a u_t(a t, b x)$ while $S_k(D^2(S u)) = c^k b^{2k} S_k(D^2 u)(a t, b x)$, so
whenever $a = c^{k - 1} b^{2k}$ (in particular, $a = b^2$ for the heat equation $k = 1$, or
$a (c^{-1})^{k - 1} = b^{2k}$ in terms of $c^{-1}$), `rescaleEvolution a b c u` solves the
evolution equation on $\{t \mid a t \in I\}$. -/
theorem IsKHessianEvolutionSolution.rescale {n k : ℕ} (hk1 : 1 ≤ k) {I : Set ℝ}
    {a b c : ℝ} (hscale : a = c ^ (k - 1) * b ^ (2 * k))
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsKHessianEvolutionSolution n k I u) :
    IsKHessianEvolutionSolution n k {t | a * t ∈ I} (rescaleEvolution a b c u) := by
  refine ⟨fun t ht ↦ ?_, fun t ht x ↦ ?_⟩
  · have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ b • y) :=
      (b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff
    exact contDiff_const.mul ((hu.1 (a * t) ht).comp hlin)
  · have htime : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have hd1 := ((hu.2 (a * t) ht (b • x)).comp t htime).const_mul c
    have hc_pow : c ^ k = c * c ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    have hsp : TauCeti.PDE.kHessianOp k (rescaleEvolution a b c u t) x =
        c * (TauCeti.PDE.kHessianOp k (u (a * t)) (b • x) * a) := by
      have hcd_dil : ContDiffAt ℝ 2 (fun y ↦ u (a * t) (b • y)) x := by
        have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ b • y) :=
          (b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff
        exact ((hu.1 (a * t) ht).comp hlin).contDiffAt
      change TauCeti.PDE.kHessianOp k (fun y ↦ c * u (a * t) (b • y)) x = _
      rw [kHessianOp_smul k c hcd_dil, kHessianOp_comp_smul k b (hu.1 (a * t) ht).contDiffAt,
        hc_pow, hscale]
      ring
    rw [hsp]
    exact hd1

/-- Equivalent form of scaling group invariance with amplitude written as $c^{-1}$:
$(t, x) \mapsto c^{-1} u(a t, b x)$ solves $u_t = S_k(D^2 u)$ when $a c^{k - 1} = b^{2k}$ and
$c > 0$. -/
theorem IsKHessianEvolutionSolution.rescale_inv {n k : ℕ} (hk1 : 1 ≤ k) {I : Set ℝ}
    {a b c : ℝ} (hc : 0 < c) (hscale : a * c ^ (k - 1) = b ^ (2 * k))
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsKHessianEvolutionSolution n k I u) :
    IsKHessianEvolutionSolution n k {t | a * t ∈ I} (rescaleEvolution a b c⁻¹ u) := by
  refine hu.rescale hk1 ?_
  have hc_pow : c ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hc.ne'
  rw [inv_pow]
  field_simp [hc_pow]
  linarith

/-- Parabolic heat scaling specialization ($k = 1$): if $u$ solves $u_t = \Delta u$ on $I$, then
$(t, x) \mapsto u(\mu^2 t, \mu x)$ solves $u_t = \Delta u$ on $\{t \mid \mu^2 t \in I\}$. -/
theorem IsKHessianEvolutionSolution.rescale_heat {n : ℕ} {I : Set ℝ} (μ : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsKHessianEvolutionSolution n 1 I u) :
    IsKHessianEvolutionSolution n 1 {t | μ ^ 2 * t ∈ I}
      (fun t x ↦ u (μ ^ 2 * t) (μ • x)) := by
  have h := hu.rescale le_rfl (a := μ ^ 2) (b := μ) (c := 1) (by ring)
  simpa [rescaleEvolution_def] using h

/-- Counterexample witness for the scaling relation when $k \ge 2$: the stationary quadratic
solution $u(t, x) = \binom{n}{k} t + \frac{1}{2}\|x\|^2$ of $u_t = S_k(D^2 u)$ on $\mathbb{R}
\times \mathbb{R}^n$ satisfies $a c^{k - 1} = b^{2k}$ for $(a, b, c) = (2^{-(k - 1)}, 1, 2)$,
yet $\tilde u(t, x) = c\, u(a t, b x)$ fails $\tilde u_t = S_k(D^2 \tilde u)$ everywhere because
$a \ne c^{k - 1} b^{2k}$. -/
theorem rescaleEvolution_counterexample_of_mul_pow_eq {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (a b c : ℝ),
      0 < a ∧ 0 < b ∧ 0 < c ∧
      a * c ^ (k - 1) = b ^ (2 * k) ∧
      IsKHessianEvolutionSolution n k Set.univ u ∧
      ¬ IsKHessianEvolutionSolution n k Set.univ (rescaleEvolution a b c u) := by
  let u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t x ↦ (Nat.choose n k : ℝ) * t + (1 / 2 : ℝ) * ‖x‖ ^ 2
  refine ⟨u, ((2 : ℝ) ^ (k - 1))⁻¹, 1, 2, by positivity, zero_lt_one, two_pos, ?_, ?_, ?_⟩
  · rw [one_pow, inv_mul_cancel₀ (pow_ne_zero (k - 1) two_ne_zero)]
  · refine ⟨fun t _ ↦ contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ)),
      fun t _ x ↦ ?_⟩
    have hH : TauCeti.PDE.kHessianOp k (u t) x = (Nat.choose n k : ℝ) := by
      have heq : u t = fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + (Nat.choose n k : ℝ) * t :=
        funext fun y ↦ add_comm _ _
      rw [heq, TauCeti.PDE.kHessianOp_add_const, TauCeti.PDE.kHessianOp_half_norm_sq]
    rw [hH]
    simpa [u] using ((hasDerivAt_id' t).const_mul (Nat.choose n k : ℝ)).add_const
      ((1 / 2 : ℝ) * ‖x‖ ^ 2)
  · intro hbad
    have hd := (hbad.2 0 (Set.mem_univ 0) 0).deriv
    have hd_lhs : deriv (fun s ↦ rescaleEvolution (((2 : ℝ) ^ (k - 1))⁻¹) 1 2 u s 0) 0 =
        2 * (((2 : ℝ) ^ (k - 1))⁻¹ * (Nat.choose n k : ℝ)) := by
      have hfun : (fun s : ℝ ↦ rescaleEvolution (((2 : ℝ) ^ (k - 1))⁻¹) 1 2 u s 0) =
          fun s ↦ (2 * (((2 : ℝ) ^ (k - 1))⁻¹ * (Nat.choose n k : ℝ))) * s := by
        funext s; simp [rescaleEvolution, u]; ring
      rw [hfun]
      have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul
        (2 * (((2 : ℝ) ^ (k - 1))⁻¹ * (Nat.choose n k : ℝ)))).deriv
      rw [mul_one] at h1
      exact h1
    have hd_rhs : TauCeti.PDE.kHessianOp k
        (rescaleEvolution (((2 : ℝ) ^ (k - 1))⁻¹) 1 2 u 0) 0 =
        (2 : ℝ) ^ k * (Nat.choose n k : ℝ) := by
      have hfun : rescaleEvolution (((2 : ℝ) ^ (k - 1))⁻¹) 1 2 u 0 =
          fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * ((1 / 2 : ℝ) * ‖y‖ ^ 2) := by
        funext y; simp [rescaleEvolution, u]
      have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) :=
        contDiff_const.mul (contDiff_norm_sq ℝ)
      rw [hfun, kHessianOp_smul k 2 hcd.contDiffAt, TauCeti.PDE.kHessianOp_half_norm_sq]
    rw [hd_lhs, hd_rhs] at hd
    have hch_ne : (Nat.choose n k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    have hpow_eq : 2 * ((2 : ℝ) ^ (k - 1))⁻¹ = (2 : ℝ) ^ k :=
      mul_right_cancel₀ hch_ne (by linarith)
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (k - 1) :=
      one_lt_pow₀ one_lt_two (by omega : k - 1 ≠ 0)
    have hlt2 : 2 * ((2 : ℝ) ^ (k - 1))⁻¹ < 2 := by
      have hinv : ((2 : ℝ) ^ (k - 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
      linarith
    have hge4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hk2
    linarith

/-- Self-similar exponent relation $\alpha (k - 1) + 2 k \beta = \rho$, where $\rho = 1$ for
Type I, $\rho = -1$ for Type II, and $\rho = 0$ for Type III. -/
def IsSelfSimilarExponent (k : ℕ) (α β ρ : ℝ) : Prop :=
  α * ((k : ℝ) - 1) + 2 * (k : ℝ) * β = ρ

/-- Definitional unfolding of `IsSelfSimilarExponent`. -/
@[simp, grind =]
theorem isSelfSimilarExponent_iff (k : ℕ) (α β ρ : ℝ) :
    IsSelfSimilarExponent k α β ρ ↔ α * ((k : ℝ) - 1) + 2 * (k : ℝ) * β = ρ :=
  Iff.rfl

/-- Type I forward self-similar ansatz $u(t, x) = t^{-\alpha} V(t^{-\beta} x)$ on $(0, \infty)$. -/
def typeISolution {n : ℕ} (α β : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  t ^ (-α) * V ((t ^ (-β)) • x)

/-- Definitional unfolding of `typeISolution`. -/
theorem typeISolution_def {n : ℕ} (α β : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    typeISolution α β V = fun t x ↦ t ^ (-α) * V ((t ^ (-β)) • x) :=
  (rfl)

/-- Pointwise evaluation of `typeISolution`. -/
@[simp, grind =]
theorem typeISolution_apply {n : ℕ} (α β : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    typeISolution α β V t x = t ^ (-α) * V ((t ^ (-β)) • x) :=
  (rfl)

/-- Type II backward (finite-time) self-similar ansatz
$u(t, x) = (T - t)^\alpha V((T - t)^\beta x)$ on $(0, T)$. -/
def typeIISolution {n : ℕ} (T α β : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (T - t) ^ α * V (((T - t) ^ β) • x)

/-- Definitional unfolding of `typeIISolution`. -/
theorem typeIISolution_def {n : ℕ} (T α β : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    typeIISolution T α β V = fun t x ↦ (T - t) ^ α * V (((T - t) ^ β) • x) :=
  (rfl)

/-- Pointwise evaluation of `typeIISolution`. -/
@[simp, grind =]
theorem typeIISolution_apply {n : ℕ} (T α β : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    typeIISolution T α β V t x = (T - t) ^ α * V (((T - t) ^ β) • x) :=
  (rfl)

/-- Type III eternal exponential self-similar ansatz
$u(t, x) = e^{-\alpha t} V(e^{-\beta t} x)$ on $(-\infty, \infty)$. -/
def typeIIISolution {n : ℕ} (α β : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-α * t) * V (Real.exp (-β * t) • x)

/-- Definitional unfolding of `typeIIISolution`. -/
theorem typeIIISolution_def {n : ℕ} (α β : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    typeIIISolution α β V = fun t x ↦ Real.exp (-α * t) * V (Real.exp (-β * t) • x) :=
  (rfl)

/-- Pointwise evaluation of `typeIIISolution`. -/
@[simp, grind =]
theorem typeIIISolution_apply {n : ℕ} (α β : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    typeIIISolution α β V t x = Real.exp (-α * t) * V (Real.exp (-β * t) • x) :=
  (rfl)

/-- Chain rule for $s \mapsto a(s) V(b(s) \cdot x)$ along a scalar time curve. -/
private lemma hasDerivAt_ansatz_aux {n : ℕ} {a b : ℝ → ℝ} {a' b' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hb_ne : b t ≠ 0)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hV : DifferentiableAt ℝ V (b t • x)) :
    HasDerivAt (fun s ↦ a s * V (b s • x))
      (a' * V (b t • x) + a t * (b' / b t) * inner ℝ (b t • x) (gradient V (b t • x))) t := by
  have hcurve : HasDerivAt (fun s ↦ b s • x) (b' • x) t := hb.smul_const x
  have hcomp : HasDerivAt (fun s ↦ V (b s • x)) (fderiv ℝ V (b t • x) (b' • x)) t :=
    hV.hasFDerivAt.comp_hasDerivAt t hcurve
  have hprod := ha.mul hcomp
  refine hprod.congr_deriv ?_
  have hgrad : fderiv ℝ V (b t • x) (b' • x) =
      (b' / b t) * inner ℝ (b t • x) (gradient V (b t • x)) := by
    have hsmul : b' • x = (b' / b t) • (b t • x) := by
      rw [smul_smul, div_mul_cancel₀ _ hb_ne]
    rw [hsmul, map_smul, smul_eq_mul]
    congr 1
    simp [inner_gradient_right]
  rw [hgrad]
  ring

/-- Local pointwise Type I reduction: if $V$ is $C^2$ at $\xi = t^{-\beta} x$ ($t > 0$) and solves
$S_k(D^2 V)(\xi) + \alpha V(\xi) + \beta \langle \xi, \nabla V(\xi) \rangle = 0$ with
`IsSelfSimilarExponent k α β 1`, then `typeISolution α β V` is $C^2$ in space and satisfies
$\partial_t u(t, x) = S_k(D^2 u(t))(x)$. -/
theorem typeISolution_pointwise_reduction {n k : ℕ} {α β : ℝ}
    (hsse : IsSelfSimilarExponent k α β 1)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin n)}
    (hV_cd : ContDiffAt ℝ 2 V ((t ^ (-β)) • x))
    (hV_eq : TauCeti.PDE.kHessianOp k V ((t ^ (-β)) • x) + α * V ((t ^ (-β)) • x) +
      β * inner ℝ ((t ^ (-β)) • x) (gradient V ((t ^ (-β)) • x)) = 0) :
    ContDiffAt ℝ 2 (typeISolution α β V t) x ∧
      HasDerivAt (fun s ↦ typeISolution α β V s x)
        (TauCeti.PDE.kHessianOp k (typeISolution α β V t) x) t := by
  set ξ : EuclideanSpace ℝ (Fin n) := (t ^ (-β)) • x
  have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ (t ^ (-β)) • y) :=
    ((t ^ (-β)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff
  have hcd_sp : ContDiffAt ℝ 2 (typeISolution α β V t) x :=
    contDiffAt_const.mul (hV_cd.comp x hlin.contDiffAt)
  refine ⟨hcd_sp, ?_⟩
  have ha : HasDerivAt (fun s : ℝ ↦ s ^ (-α)) (-α * t ^ (-α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hb : HasDerivAt (fun s : ℝ ↦ s ^ (-β)) (-β * t ^ (-β - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hb_pos : 0 < t ^ (-β) := Real.rpow_pos_of_pos ht (-β)
  have hd := hasDerivAt_ansatz_aux ha hb hb_pos.ne' (hV_cd.differentiableAt (by norm_num))
  have hcd_dil : ContDiffAt ℝ 2 (fun y ↦ V ((t ^ (-β)) • y)) x :=
    hV_cd.comp x hlin.contDiffAt
  have hsp : TauCeti.PDE.kHessianOp k (typeISolution α β V t) x =
      (t ^ (-α)) ^ k * (t ^ (-β)) ^ (2 * k) * TauCeti.PDE.kHessianOp k V ξ := by
    change TauCeti.PDE.kHessianOp k (fun y ↦ t ^ (-α) * V ((t ^ (-β)) • y)) x = _
    rw [kHessianOp_smul k (t ^ (-α)) hcd_dil, kHessianOp_comp_smul k (t ^ (-β)) hV_cd, mul_assoc]
  have hexp_sp : (t ^ (-α)) ^ k * (t ^ (-β)) ^ (2 * k) = t ^ (-α - 1) := by
    rw [← Real.rpow_natCast (t ^ (-α)) k, ← Real.rpow_mul ht.le,
      ← Real.rpow_natCast (t ^ (-β)) (2 * k), ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1
    have hsse' := (isSelfSimilarExponent_iff k α β 1).mp hsse
    push_cast
    linarith
  have hquot : -β * t ^ (-β - 1) / t ^ (-β) = -β * t⁻¹ := by
    rw [Real.rpow_sub_one ht.ne']
    field_simp [hb_pos.ne', ht.ne']
  have ht_sub : t ^ (-α) * (-β * t⁻¹) = -β * t ^ (-α - 1) := by
    rw [Real.rpow_sub_one ht.ne']
    ring
  rw [hsp, hexp_sp]
  refine hd.congr_deriv ?_
  change -α * t ^ (-α - 1) * V ξ + t ^ (-α) * (-β * t ^ (-β - 1) / t ^ (-β)) *
      inner ℝ ξ (gradient V ξ) =
    t ^ (-α - 1) * TauCeti.PDE.kHessianOp k V ξ
  rw [hquot, ht_sub]
  have hSk : TauCeti.PDE.kHessianOp k V ξ = -α * V ξ - β * inner ℝ ξ (gradient V ξ) := by
    linarith
  rw [hSk]
  ring

/-- Global Type I self-similar reduction: if $V \in C^2(\mathbb{R}^n)$ satisfies
$S_k(D^2 V) + \alpha V + \beta \langle \xi, \nabla V \rangle = 0$ on $\mathbb{R}^n$ and
`IsSelfSimilarExponent k α β 1`, then `typeISolution α β V` solves $u_t = S_k(D^2 u)$ on
$(0, \infty) \times \mathbb{R}^n$. -/
theorem typeISolution_isKHessianEvolutionSolution {n k : ℕ} {α β : ℝ}
    (hsse : IsSelfSimilarExponent k α β 1)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_cd : ContDiff ℝ 2 V)
    (hV_eq : ∀ ξ, TauCeti.PDE.kHessianOp k V ξ + α * V ξ + β * inner ℝ ξ (gradient V ξ) = 0) :
    IsKHessianEvolutionSolution n k (Set.Ioi 0) (typeISolution α β V) := by
  refine ⟨fun t _ ↦ ?_, fun t ht x ↦
    (typeISolution_pointwise_reduction hsse ht hV_cd.contDiffAt (hV_eq _)).2⟩
  have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ (t ^ (-β)) • y) :=
    ((t ^ (-β)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff
  exact contDiff_const.mul (hV_cd.comp hlin)

/-- Corollary of Type I reduction for any `IsProfilePDESolution`. -/
theorem IsProfilePDESolution.typeISolution_isKHessianEvolutionSolution {n k : ℕ} {α β a : ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsProfilePDESolution n k α β a V)
    (hsse : IsSelfSimilarExponent k α β 1) :
    IsKHessianEvolutionSolution n k (Set.Ioi 0) (typeISolution α β V) :=
  Papers.arxiv_2305_19364.typeISolution_isKHessianEvolutionSolution hsse hV.1 hV.2.2.2

/-- Open-cone Type I reduction on an open profile domain $U \subseteq \mathbb{R}^n$: if $V \in
C^2(U)$ satisfies the profile PDE on $U$ and `IsSelfSimilarExponent k α β 1`, then
`typeISolution α β V` solves $u_t = S_k(D^2 u)$ on
$\{(t, x) \mid t > 0 \land t^{-\beta} x \in U\}$. -/
theorem typeISolution_isKHessianEvolutionSolutionOn {n k : ℕ} {α β : ℝ}
    (hsse : IsSelfSimilarExponent k α β 1)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_cd : ContDiffOn ℝ 2 V U)
    (hV_eq : ∀ ξ ∈ U,
      TauCeti.PDE.kHessianOp k V ξ + α * V ξ + β * inner ℝ ξ (gradient V ξ) = 0) :
    IsKHessianEvolutionSolutionOn n k
      {p : ℝ × EuclideanSpace ℝ (Fin n) | 0 < p.1 ∧ (p.1 ^ (-β)) • p.2 ∈ U}
      (typeISolution α β V) := by
  have hΩo : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin n) | 0 < p.1 ∧ (p.1 ^ (-β)) • p.2 ∈ U} := by
    let Φ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ (p.1 ^ (-β)) • p.2
    have hΦ_cont : ContinuousOn Φ {p | 0 < p.1} :=
      (ContinuousOn.rpow_const continuousOn_fst (fun p (hp : 0 < p.1) ↦ Or.inl hp.ne')).smul
        continuousOn_snd
    have h1 : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin n) | 0 < p.1} :=
      isOpen_lt continuous_const continuous_fst
    simpa [Set.inter_def, Φ] using hΦ_cont.isOpen_inter_preimage h1 hUo
  refine ⟨hΩo, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · exact (typeISolution_pointwise_reduction hsse hp.1
      (hV_cd.contDiffAt (hUo.mem_nhds hp.2)) (hV_eq _ hp.2)).1
  · exact (typeISolution_pointwise_reduction hsse hp.1
      (hV_cd.contDiffAt (hUo.mem_nhds hp.2)) (hV_eq _ hp.2)).2

/-- Local pointwise Type II reduction: if $V$ is $C^2$ at $\xi = (T - t)^\beta x$ ($t < T$) and
solves $S_k(D^2 V)(\xi) + \alpha V(\xi) + \beta \langle \xi, \nabla V(\xi) \rangle = 0$ with
`IsSelfSimilarExponent k α β (-1)`, then `typeIISolution T α β V` is $C^2$ in space and satisfies
$\partial_t u(t, x) = S_k(D^2 u(t))(x)$. -/
theorem typeIISolution_pointwise_reduction {n k : ℕ} {T α β : ℝ}
    (hsse : IsSelfSimilarExponent k α β (-1))
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} (ht : t < T)
    {x : EuclideanSpace ℝ (Fin n)}
    (hV_cd : ContDiffAt ℝ 2 V (((T - t) ^ β) • x))
    (hV_eq : TauCeti.PDE.kHessianOp k V (((T - t) ^ β) • x) + α * V (((T - t) ^ β) • x) +
      β * inner ℝ (((T - t) ^ β) • x) (gradient V (((T - t) ^ β) • x)) = 0) :
    ContDiffAt ℝ 2 (typeIISolution T α β V t) x ∧
      HasDerivAt (fun s ↦ typeIISolution T α β V s x)
        (TauCeti.PDE.kHessianOp k (typeIISolution T α β V t) x) t := by
  set τ : ℝ := T - t
  have hτ : 0 < τ := sub_pos.mpr ht
  set ξ : EuclideanSpace ℝ (Fin n) := (τ ^ β) • x
  have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ (τ ^ β) • y) :=
    ((τ ^ β) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff
  have hcd_sp : ContDiffAt ℝ 2 (typeIISolution T α β V t) x :=
    contDiffAt_const.mul (hV_cd.comp x hlin.contDiffAt)
  refine ⟨hcd_sp, ?_⟩
  have hsub_d : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub T
  have ha : HasDerivAt (fun s : ℝ ↦ (T - s) ^ α) (-α * τ ^ (α - 1)) t := by
    have h1 := (Real.hasDerivAt_rpow_const (x := τ) (p := α) (Or.inl hτ.ne')).comp t hsub_d
    exact h1.congr_deriv (by ring)
  have hb : HasDerivAt (fun s : ℝ ↦ (T - s) ^ β) (-β * τ ^ (β - 1)) t := by
    have h1 := (Real.hasDerivAt_rpow_const (x := τ) (p := β) (Or.inl hτ.ne')).comp t hsub_d
    exact h1.congr_deriv (by ring)
  have hb_pos : 0 < τ ^ β := Real.rpow_pos_of_pos hτ β
  have hd := hasDerivAt_ansatz_aux ha hb hb_pos.ne' (hV_cd.differentiableAt (by norm_num))
  have hcd_dil : ContDiffAt ℝ 2 (fun y ↦ V ((τ ^ β) • y)) x :=
    hV_cd.comp x hlin.contDiffAt
  have hsp : TauCeti.PDE.kHessianOp k (typeIISolution T α β V t) x =
      (τ ^ α) ^ k * (τ ^ β) ^ (2 * k) * TauCeti.PDE.kHessianOp k V ξ := by
    change TauCeti.PDE.kHessianOp k (fun y ↦ τ ^ α * V ((τ ^ β) • y)) x = _
    rw [kHessianOp_smul k (τ ^ α) hcd_dil, kHessianOp_comp_smul k (τ ^ β) hV_cd, mul_assoc]
  have hexp_sp : (τ ^ α) ^ k * (τ ^ β) ^ (2 * k) = τ ^ (α - 1) := by
    rw [← Real.rpow_natCast (τ ^ α) k, ← Real.rpow_mul hτ.le,
      ← Real.rpow_natCast (τ ^ β) (2 * k), ← Real.rpow_mul hτ.le, ← Real.rpow_add hτ]
    congr 1
    have hsse' := (isSelfSimilarExponent_iff k α β (-1)).mp hsse
    push_cast
    linarith
  have hquot : -β * τ ^ (β - 1) / τ ^ β = -β * τ⁻¹ := by
    rw [Real.rpow_sub_one hτ.ne']
    field_simp [hb_pos.ne', hτ.ne']
  have hτ_sub : τ ^ α * (-β * τ⁻¹) = -β * τ ^ (α - 1) := by
    rw [Real.rpow_sub_one hτ.ne']
    ring
  rw [hsp, hexp_sp]
  refine hd.congr_deriv ?_
  change -α * τ ^ (α - 1) * V ξ + τ ^ α * (-β * τ ^ (β - 1) / τ ^ β) *
      inner ℝ ξ (gradient V ξ) =
    τ ^ (α - 1) * TauCeti.PDE.kHessianOp k V ξ
  rw [hquot, hτ_sub]
  have hSk : TauCeti.PDE.kHessianOp k V ξ = -α * V ξ - β * inner ℝ ξ (gradient V ξ) := by
    linarith
  rw [hSk]
  ring

/-- Global Type II self-similar reduction on $(0, T)$: if $V \in C^2(\mathbb{R}^n)$ satisfies
$S_k(D^2 V) + \alpha V + \beta \langle \xi, \nabla V \rangle = 0$ on $\mathbb{R}^n$ and
`IsSelfSimilarExponent k α β (-1)`, then `typeIISolution T α β V` solves $u_t = S_k(D^2 u)$ on
$(0, T) \times \mathbb{R}^n$. -/
theorem typeIISolution_isKHessianEvolutionSolution {n k : ℕ} {T α β : ℝ}
    (hsse : IsSelfSimilarExponent k α β (-1))
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_cd : ContDiff ℝ 2 V)
    (hV_eq : ∀ ξ, TauCeti.PDE.kHessianOp k V ξ + α * V ξ + β * inner ℝ ξ (gradient V ξ) = 0) :
    IsKHessianEvolutionSolution n k (Set.Ioo 0 T) (typeIISolution T α β V) := by
  refine ⟨fun t _ ↦ ?_, fun t ht x ↦
    (typeIISolution_pointwise_reduction hsse ht.2 hV_cd.contDiffAt (hV_eq _)).2⟩
  have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ((T - t) ^ β) • y) :=
    (((T - t) ^ β) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff
  exact contDiff_const.mul (hV_cd.comp hlin)

/-- Corollary of Type II reduction for any `IsProfilePDESolution`. -/
theorem IsProfilePDESolution.typeIISolution_isKHessianEvolutionSolution {n k : ℕ} {T α β a : ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsProfilePDESolution n k α β a V)
    (hsse : IsSelfSimilarExponent k α β (-1)) :
    IsKHessianEvolutionSolution n k (Set.Ioo 0 T) (typeIISolution T α β V) :=
  Papers.arxiv_2305_19364.typeIISolution_isKHessianEvolutionSolution hsse hV.1 hV.2.2.2

/-- Open-cone Type II reduction on an open profile domain $U \subseteq \mathbb{R}^n$. -/
theorem typeIISolution_isKHessianEvolutionSolutionOn {n k : ℕ} {T α β : ℝ}
    (hsse : IsSelfSimilarExponent k α β (-1))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_cd : ContDiffOn ℝ 2 V U)
    (hV_eq : ∀ ξ ∈ U,
      TauCeti.PDE.kHessianOp k V ξ + α * V ξ + β * inner ℝ ξ (gradient V ξ) = 0) :
    IsKHessianEvolutionSolutionOn n k
      {p : ℝ × EuclideanSpace ℝ (Fin n) | p.1 ∈ Set.Ioo 0 T ∧ ((T - p.1) ^ β) • p.2 ∈ U}
      (typeIISolution T α β V) := by
  have hΩo : IsOpen
      {p : ℝ × EuclideanSpace ℝ (Fin n) | p.1 ∈ Set.Ioo 0 T ∧ ((T - p.1) ^ β) • p.2 ∈ U} := by
    let Φ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ ((T - p.1) ^ β) • p.2
    have hΦ_cont : ContinuousOn Φ {p | p.1 ∈ Set.Ioo 0 T} :=
      (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_fst)
        (fun p (hp : p.1 ∈ Set.Ioo 0 T) ↦ Or.inl (sub_pos.mpr hp.2).ne')).smul continuousOn_snd
    have h1 : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin n) | p.1 ∈ Set.Ioo 0 T} :=
      isOpen_Ioo.preimage continuous_fst
    simpa [Set.inter_def, Φ] using hΦ_cont.isOpen_inter_preimage h1 hUo
  refine ⟨hΩo, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · exact (typeIISolution_pointwise_reduction hsse hp.1.2
      (hV_cd.contDiffAt (hUo.mem_nhds hp.2)) (hV_eq _ hp.2)).1
  · exact (typeIISolution_pointwise_reduction hsse hp.1.2
      (hV_cd.contDiffAt (hUo.mem_nhds hp.2)) (hV_eq _ hp.2)).2

/-- Local pointwise Type III reduction: if $V$ is $C^2$ at $\xi = e^{-\beta t} x$ and solves
$S_k(D^2 V)(\xi) + \alpha V(\xi) + \beta \langle \xi, \nabla V(\xi) \rangle = 0$ with
`IsSelfSimilarExponent k α β 0`, then `typeIIISolution α β V` is $C^2$ in space and satisfies
$\partial_t u(t, x) = S_k(D^2 u(t))(x)$. -/
theorem typeIIISolution_pointwise_reduction {n k : ℕ} {α β : ℝ}
    (hsse : IsSelfSimilarExponent k α β 0)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (t : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hV_cd : ContDiffAt ℝ 2 V (Real.exp (-β * t) • x))
    (hV_eq : TauCeti.PDE.kHessianOp k V (Real.exp (-β * t) • x) +
      α * V (Real.exp (-β * t) • x) +
      β * inner ℝ (Real.exp (-β * t) • x) (gradient V (Real.exp (-β * t) • x)) = 0) :
    ContDiffAt ℝ 2 (typeIIISolution α β V t) x ∧
      HasDerivAt (fun s ↦ typeIIISolution α β V s x)
        (TauCeti.PDE.kHessianOp k (typeIIISolution α β V t) x) t := by
  set ξ : EuclideanSpace ℝ (Fin n) := Real.exp (-β * t) • x
  have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-β * t) • y) :=
    (Real.exp (-β * t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff
  have hcd_sp : ContDiffAt ℝ 2 (typeIIISolution α β V t) x :=
    contDiffAt_const.mul (hV_cd.comp x hlin.contDiffAt)
  refine ⟨hcd_sp, ?_⟩
  have ha : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s)) (-α * Real.exp (-α * t)) t := by
    have h1 := ((hasDerivAt_id' t).const_mul (-α)).exp
    exact h1.congr_deriv (by ring)
  have hb : HasDerivAt (fun s : ℝ ↦ Real.exp (-β * s)) (-β * Real.exp (-β * t)) t := by
    have h1 := ((hasDerivAt_id' t).const_mul (-β)).exp
    exact h1.congr_deriv (by ring)
  have hb_ne : Real.exp (-β * t) ≠ 0 := Real.exp_ne_zero _
  have hd := hasDerivAt_ansatz_aux ha hb hb_ne (hV_cd.differentiableAt (by norm_num))
  have hcd_dil : ContDiffAt ℝ 2 (fun y ↦ V (Real.exp (-β * t) • y)) x :=
    hV_cd.comp x hlin.contDiffAt
  have hsp : TauCeti.PDE.kHessianOp k (typeIIISolution α β V t) x =
      (Real.exp (-α * t)) ^ k * (Real.exp (-β * t)) ^ (2 * k) * TauCeti.PDE.kHessianOp k V ξ := by
    change TauCeti.PDE.kHessianOp k (fun y ↦ Real.exp (-α * t) * V (Real.exp (-β * t) • y)) x = _
    rw [kHessianOp_smul k (Real.exp (-α * t)) hcd_dil,
      kHessianOp_comp_smul k (Real.exp (-β * t)) hV_cd, mul_assoc]
  have hexp_sp : (Real.exp (-α * t)) ^ k * (Real.exp (-β * t)) ^ (2 * k) =
      Real.exp (-α * t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have hsse' := (isSelfSimilarExponent_iff k α β 0).mp hsse
    push_cast
    calc (k : ℝ) * (-α * t) + 2 * (k : ℝ) * (-β * t)
        = -α * t - (α * ((k : ℝ) - 1) + 2 * (k : ℝ) * β) * t := by ring
      _ = -α * t := by rw [hsse', zero_mul, sub_zero]
  have hquot : -β * Real.exp (-β * t) / Real.exp (-β * t) = -β := by
    field_simp [hb_ne]
  rw [hsp, hexp_sp]
  refine hd.congr_deriv ?_
  change -α * Real.exp (-α * t) * V ξ +
      Real.exp (-α * t) * (-β * Real.exp (-β * t) / Real.exp (-β * t)) *
        inner ℝ ξ (gradient V ξ) =
    Real.exp (-α * t) * TauCeti.PDE.kHessianOp k V ξ
  rw [hquot]
  have hSk : TauCeti.PDE.kHessianOp k V ξ = -α * V ξ - β * inner ℝ ξ (gradient V ξ) := by
    linarith
  rw [hSk]
  ring

/-- Global Type III eternal self-similar reduction on $\mathbb{R} \times \mathbb{R}^n$. -/
theorem typeIIISolution_isKHessianEvolutionSolution {n k : ℕ} {α β : ℝ}
    (hsse : IsSelfSimilarExponent k α β 0)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_cd : ContDiff ℝ 2 V)
    (hV_eq : ∀ ξ, TauCeti.PDE.kHessianOp k V ξ + α * V ξ + β * inner ℝ ξ (gradient V ξ) = 0) :
    IsKHessianEvolutionSolution n k Set.univ (typeIIISolution α β V) := by
  refine ⟨fun t _ ↦ ?_, fun t _ x ↦
    (typeIIISolution_pointwise_reduction hsse t hV_cd.contDiffAt (hV_eq _)).2⟩
  have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-β * t) • y) :=
    (Real.exp (-β * t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).contDiff
  exact contDiff_const.mul (hV_cd.comp hlin)

/-- Corollary of Type III reduction for any `IsProfilePDESolution`. -/
theorem IsProfilePDESolution.typeIIISolution_isKHessianEvolutionSolution {n k : ℕ} {α β a : ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsProfilePDESolution n k α β a V)
    (hsse : IsSelfSimilarExponent k α β 0) :
    IsKHessianEvolutionSolution n k Set.univ (typeIIISolution α β V) :=
  Papers.arxiv_2305_19364.typeIIISolution_isKHessianEvolutionSolution hsse hV.1 hV.2.2.2

/-- Total spatial mass $M(t) = \int_{\mathbb{R}^n} u(t, x)\,dx$ of a spacetime function at time
$t$. -/
def solutionMass {n : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), u t x

/-- Definitional unfolding of `solutionMass`. -/
theorem solutionMass_def {n : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    solutionMass u t = ∫ x : EuclideanSpace ℝ (Fin n), u t x :=
  (rfl)

/-- Pointwise evaluation of `solutionMass`. -/
@[simp, grind =]
theorem solutionMass_apply {n : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    solutionMass u t = ∫ x : EuclideanSpace ℝ (Fin n), u t x :=
  (rfl)

/-- Mass scaling law for Type I self-similar solutions: for $t > 0$,
$M(t) = t^{n \beta - \alpha} \int_{\mathbb{R}^n} V(\xi)\,d\xi$. -/
theorem solutionMass_typeISolution {n : ℕ} (α β : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    {t : ℝ} (ht : 0 < t) :
    solutionMass (typeISolution α β V) t =
      t ^ ((n : ℝ) * β - α) * ∫ ξ : EuclideanSpace ℝ (Fin n), V ξ := by
  have hb_pos : 0 < t ^ (-β) := Real.rpow_pos_of_pos ht (-β)
  rw [solutionMass_apply]
  simp only [typeISolution_apply, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume V (t ^ (-β)) (hR := hb_pos.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast (t ^ (-β)) n, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le,
    ← Real.rpow_add ht]
  congr 1
  ring

/-- Mass conservation for Type I self-similar solutions when $\alpha = n \beta$: for all $t > 0$,
$M(t) = \int_{\mathbb{R}^n} V(\xi)\,d\xi$. -/
theorem solutionMass_typeISolution_const_of_eq {n : ℕ} {α β : ℝ} (hα : α = (n : ℝ) * β)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) {t : ℝ} (ht : 0 < t) :
    solutionMass (typeISolution α β V) t = ∫ ξ : EuclideanSpace ℝ (Fin n), V ξ := by
  rw [solutionMass_typeISolution α β V ht, hα, sub_self, Real.rpow_zero, one_mul]

/-- Mass scaling law for Type II self-similar solutions: for $t < T$,
$M(t) = (T - t)^{\alpha - n \beta} \int_{\mathbb{R}^n} V(\xi)\,d\xi$. -/
theorem solutionMass_typeIISolution {n : ℕ} (T α β : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    {t : ℝ} (ht : t < T) :
    solutionMass (typeIISolution T α β V) t =
      (T - t) ^ (α - (n : ℝ) * β) * ∫ ξ : EuclideanSpace ℝ (Fin n), V ξ := by
  set τ : ℝ := T - t
  have hτ : 0 < τ := sub_pos.mpr ht
  have hb_pos : 0 < τ ^ β := Real.rpow_pos_of_pos hτ β
  rw [solutionMass_apply]
  simp only [typeIISolution_apply, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume V (τ ^ β) (hR := hb_pos.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast (τ ^ β) n, ← Real.rpow_mul hτ.le, ← Real.rpow_neg hτ.le,
    ← Real.rpow_add hτ]
  congr 1
  ring

/-- Mass conservation for Type II self-similar solutions when $\alpha = n \beta$: for all $t < T$,
$M(t) = \int_{\mathbb{R}^n} V(\xi)\,d\xi$. -/
theorem solutionMass_typeIISolution_const_of_eq {n : ℕ} {T α β : ℝ} (hα : α = (n : ℝ) * β)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) {t : ℝ} (ht : t < T) :
    solutionMass (typeIISolution T α β V) t = ∫ ξ : EuclideanSpace ℝ (Fin n), V ξ := by
  rw [solutionMass_typeIISolution T α β V ht, hα, sub_self, Real.rpow_zero, one_mul]

/-- Mass scaling law for Type III eternal self-similar solutions: for all $t \in \mathbb{R}$,
$M(t) = e^{(n \beta - \alpha) t} \int_{\mathbb{R}^n} V(\xi)\,d\xi$. -/
theorem solutionMass_typeIIISolution {n : ℕ} (α β : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) :
    solutionMass (typeIIISolution α β V) t =
      Real.exp (((n : ℝ) * β - α) * t) * ∫ ξ : EuclideanSpace ℝ (Fin n), V ξ := by
  have hb_pos : 0 < Real.exp (-β * t) := Real.exp_pos _
  rw [solutionMass_apply]
  simp only [typeIIISolution_apply, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume V (Real.exp (-β * t)) (hR := hb_pos.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

/-- Non-conservation of total mass for Type III eternal self-similar solutions: when $1 \le k$,
$1 \le n$, `IsSelfSimilarExponent k α β 0`, $\beta \ne 0$, and $\int V \ne 0$, the mass
$M(t)$ is non-constant in $t$ because $n \beta - \alpha \ne 0$. -/
theorem solutionMass_typeIIISolution_not_const {n k : ℕ} (hn1 : 1 ≤ n) (hk1 : 1 ≤ k)
    {α β : ℝ} (hsse : IsSelfSimilarExponent k α β 0) (hβ : β ≠ 0)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV_int : (∫ ξ : EuclideanSpace ℝ (Fin n), V ξ) ≠ 0) :
    solutionMass (typeIIISolution α β V) 1 ≠ solutionMass (typeIIISolution α β V) 0 := by
  rw [solutionMass_typeIIISolution, solutionMass_typeIIISolution]
  simp only [mul_one, mul_zero, Real.exp_zero, one_mul, ne_eq]
  intro heq
  have hexp_eq : Real.exp ((n : ℝ) * β - α) = Real.exp 0 := by
    rw [Real.exp_zero]
    exact mul_right_cancel₀ hV_int (by linarith)
  have hexp_zero : (n : ℝ) * β - α = 0 := Real.exp_injective hexp_eq
  have hα : α = (n : ℝ) * β := by linarith
  have hsse' := (isSelfSimilarExponent_iff k α β 0).mp hsse
  rw [hα] at hsse'
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hcoef_pos : 0 < (n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ) := by nlinarith
  have hmul : ((n : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ)) * β = 0 := by linarith
  exact hβ ((mul_eq_zero.mp hmul).resolve_left hcoef_pos.ne')

/-- Finite-time $L^\infty$ blow-up at $T < \infty$:
$\lim_{t \uparrow T} \sup_{x \in \mathbb{R}^n} |u(t, x)| = \infty$. -/
def BlowsUpAtTime {n : ℕ} (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ M : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x : EuclideanSpace ℝ (Fin n), M ≤ |u t x|

/-- Definitional unfolding of `BlowsUpAtTime`. -/
@[grind =]
theorem blowsUpAtTime_iff {n : ℕ} (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    BlowsUpAtTime T u ↔
      ∀ M : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x : EuclideanSpace ℝ (Fin n), M ≤ |u t x| :=
  Iff.rfl

/-- Equivalence of `BlowsUpAtTime T u` with divergence of the `ℝ≥0∞`-valued supremum norm
`⨆ x, (‖u t x‖₊ : ℝ≥0∞)` to `⊤` along `𝓝[<] T`. -/
theorem blowsUpAtTime_iff_tendsto_iSup_ennreal {n : ℕ} (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    BlowsUpAtTime T u ↔
      Tendsto (fun t ↦ ⨆ x : EuclideanSpace ℝ (Fin n), (‖u t x‖₊ : ℝ≥0∞))
        (𝓝[<] T) (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  constructor
  · intro h M
    filter_upwards [h ((M : ℝ) + 1)] with t ⟨x, hx⟩
    have hlt : (M : ℝ≥0∞) < (‖u t x‖₊ : ℝ≥0∞) := by
      rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs]
      linarith
    exact hlt.trans_le (le_iSup (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖u t y‖₊ : ℝ≥0∞)) x)
  · intro h M
    set M₀ : ℝ≥0 := Real.toNNReal (max M 0)
    filter_upwards [h M₀] with t ht
    rw [lt_iSup_iff] at ht
    rcases ht with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs] at hx
    have hM₀ : M ≤ (M₀ : ℝ) := by
      dsimp only [M₀]
      rw [Real.coe_toNNReal _ (le_max_right M 0)]
      exact le_max_left M 0
    linarith

/-- Pointwise blow-up at a single point $x_0$ ($\lim_{t \uparrow T} |u(t, x_0)| = +\infty$)
implies `BlowsUpAtTime T u`. -/
theorem blowsUpAtTime_of_tendsto_atTop {n : ℕ} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (h : Tendsto (fun t ↦ |u t x₀|) (𝓝[<] T) atTop) :
    BlowsUpAtTime T u := by
  intro M
  filter_upwards [h.eventually (eventually_ge_atTop M)] with t ht
  exact ⟨x₀, ht⟩

end Papers.arxiv_2305_19364
end
