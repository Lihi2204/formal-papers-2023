module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06849.Defs
public import Papers.arxiv_2311_06849.AsymptoticTriple

import Papers.arxiv_2311_06849.Preliminaries
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Taylor Remainder, Boundary, and Outer Residual Estimates

This module establishes the real-trace smoothness and scaled iterated derivative identities for
entire boundary-layer functions, Taylor remainder bounds on $[0, 1]$ at $x = 0$ and $x = 1$,
exponential bounds on the boundary values and slopes of the remainder $r_M$, and the interior
exponential bound on the outer operator residual $L_\varepsilon(u - u_M^S)$.

## Main declarations

- `entire_real_iteratedDeriv_re_and_im`, `entire_real_leftScale_contDiff`,
  `entire_real_rightScale_contDiff`, `entire_real_leftScale_iteratedDeriv`,
  `entire_real_rightScale_iteratedDeriv`: smoothness and scaled iterated derivative formulas for
  real traces of entire boundary-layer functions.
- `leftLayerExpansion_contDiff`, `rightLayerExpansion_contDiff`,
  `leftLayerExpansion_iteratedDeriv`, `rightLayerExpansion_iteratedDeriv`: global smoothness
  and termwise iterated derivatives of boundary-layer expansions.
- `taylor_remainder_Icc_left_of_bound`, `taylor_remainder_Icc_right_of_bound`: Taylor remainder
  bounds on $[0, 1]$ at $0$ and $1$.
- `remainder_boundary_bound`: exponential bound on
  $\|r_M\|_{L^\infty(\partial I)} + \|r_M'\|_{L^\infty(\partial I)}$.
- `outer_residual_bound`: exponential pointwise bound on $L_\varepsilon(u - u_M^S)$ on
  $(0, 1)$.

## Source correspondence

- Supports Section 3.3 (`\label{thm:main}`) of Constantinou and Xenophontos.
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff NNReal Pointwise Topology
open Filter Metric Set

public section

/-! ### Section 1: Real-Trace Smoothness and Scaled Derivative Formulas -/

/-- Iterated derivatives of the real trace $t \mapsto \mathrm{Re}\,W(t)$ of a real-valued entire
function $W$ agree with the real parts of $W^{(n)}(t)$, and $\mathrm{Im}\,W^{(n)}(t) = 0$. -/
theorem entire_real_iteratedDeriv_re_and_im {W : ℂ → ℂ} (hW : Differentiable ℂ W)
    (hreal : ∀ x : ℝ, (W (x : ℂ)).im = 0) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ (W (t : ℂ)).re) x = (iteratedDeriv n W (x : ℂ)).re ∧
      (iteratedDeriv n W (x : ℂ)).im = 0 := by
  induction n generalizing x with
  | zero => exact ⟨rfl, hreal x⟩
  | succ n ih =>
    set G := iteratedDeriv n W
    have hG : Differentiable ℂ G := differentiableOn_univ.mp
      (differentiableOn_iteratedDeriv_of_isOpen isOpen_univ hW.differentiableOn n)
    have hd1 : HasDerivAt (fun t : ℝ ↦ G (t : ℂ)) (deriv G (x : ℂ)) x := by
      simpa [Function.comp_def] using
        (hG (x : ℂ)).hasDerivAt.comp x (hasDerivAt_id x).ofReal_comp
    have hd_re : HasDerivAt (fun t : ℝ ↦ (G (t : ℂ)).re) (deriv G (x : ℂ)).re x := by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd1
    have hd2 : HasDerivAt (fun t : ℝ ↦ ((G (t : ℂ)).re : ℂ))
        (((deriv G (x : ℂ)).re : ℝ) : ℂ) x := hd_re.ofReal_comp
    have heq : (fun t : ℝ ↦ G (t : ℂ)) = fun t : ℝ ↦ ((G (t : ℂ)).re : ℂ) := by
      ext t; exact Complex.ext rfl (by simp [(ih t).2])
    rw [heq] at hd1
    have huniq := hd1.unique hd2
    have hfun : iteratedDeriv n (fun t : ℝ ↦ (W (t : ℂ)).re) =
        fun t : ℝ ↦ (G (t : ℂ)).re := funext fun t ↦ (ih t).1
    rw [iteratedDeriv_succ, hfun, hd_re.deriv, iteratedDeriv_succ]
    refine ⟨rfl, ?_⟩
    rw [huniq, Complex.ofReal_im]

private lemma entire_real_trace_contDiff {W : ℂ → ℂ} (hW : Differentiable ℂ W) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ (W (t : ℂ)).re) := by
  have h1 : ContDiff ℝ ⊤ W := hW.contDiff.restrict_scalars ℝ
  have h2 : ContDiff ℝ ⊤ (fun t : ℝ ↦ W (t : ℂ)) := h1.comp Complex.ofRealCLM.contDiff
  exact Complex.reCLM.contDiff.comp h2

/-- Smoothness of the left-scaled real trace $t \mapsto \mathrm{Re}\,W(t/\varepsilon)$ for an
entire function $W$. -/
theorem entire_real_leftScale_contDiff {W : ℂ → ℂ} (hW : Differentiable ℂ W) (ε : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ (W ((t / ε : ℝ) : ℂ)).re) := by
  have hbase := entire_real_trace_contDiff hW
  have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ t / ε) := contDiff_id.div_const ε
  exact hbase.comp hlin

/-- Smoothness of the right-scaled real trace $t \mapsto \mathrm{Re}\,W((1-t)/\varepsilon)$ for
an entire function $W$. -/
theorem entire_real_rightScale_contDiff {W : ℂ → ℂ} (hW : Differentiable ℂ W) (ε : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ (W (((1 - t) / ε : ℝ) : ℂ)).re) := by
  have hbase := entire_real_trace_contDiff hW
  have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ (1 - t) / ε) :=
    (contDiff_const.sub contDiff_id).div_const ε
  exact hbase.comp hlin

/-- Iterated derivative of the left-scaled real trace $t \mapsto \mathrm{Re}\,W(t/\varepsilon)$. -/
theorem entire_real_leftScale_iteratedDeriv {W : ℂ → ℂ} (hW : Differentiable ℂ W)
    (hreal : ∀ x : ℝ, (W (x : ℂ)).im = 0) (ε : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ (W ((t / ε : ℝ) : ℂ)).re) x =
      (1 / ε) ^ n * (iteratedDeriv n W ((x / ε : ℝ) : ℂ)).re := by
  let g : ℝ → ℝ := fun y ↦ (W (y : ℂ)).re
  have hg : ContDiff ℝ n g := (entire_real_trace_contDiff hW).of_le le_top
  have heq : (fun t : ℝ ↦ (W ((t / ε : ℝ) : ℂ)).re) = fun t : ℝ ↦ g ((1 / ε) * t) := by
    ext t; simp [g, div_eq_inv_mul, mul_comm]
  rw [heq, iteratedDeriv_comp_const_mul hg (1 / ε)]
  dsimp only
  rw [show (1 / ε) * x = x / ε by ring]
  congr 1
  exact (entire_real_iteratedDeriv_re_and_im hW hreal n (x / ε)).1

/-- Iterated derivative of the right-scaled real trace
$t \mapsto \mathrm{Re}\,W((1 - t)/\varepsilon)$. -/
theorem entire_real_rightScale_iteratedDeriv {W : ℂ → ℂ} (hW : Differentiable ℂ W)
    (hreal : ∀ x : ℝ, (W (x : ℂ)).im = 0) (ε : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ (W (((1 - t) / ε : ℝ) : ℂ)).re) x =
      (-1 / ε) ^ n * (iteratedDeriv n W (((1 - x) / ε : ℝ) : ℂ)).re := by
  let h : ℝ → ℝ := fun u ↦ (W ((u / ε : ℝ) : ℂ)).re
  have heq : (fun t : ℝ ↦ (W (((1 - t) / ε : ℝ) : ℂ)).re) = fun t : ℝ ↦ h (1 - t) := rfl
  rw [heq, iteratedDeriv_comp_const_sub n h (1 : ℝ)]
  simp only [smul_eq_mul]
  rw [entire_real_leftScale_iteratedDeriv hW hreal ε n (1 - x), ← mul_assoc, ← mul_pow]
  congr 2; ring

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 N, f j = ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ, ← ih, hIcc, Finset.sum_insert (by simp), add_comm]

/-- Global smoothness of `leftLayerExpansion Utilde M ε` when each `Utilde j` is entire. -/
theorem leftLayerExpansion_contDiff {Utilde : ℕ → ℂ → ℂ}
    (hUt : ∀ j : ℕ, Differentiable ℂ (Utilde j)) (M : ℕ) (ε : ℝ) :
    ContDiff ℝ ⊤ (leftLayerExpansion Utilde M ε) := by
  have heq : leftLayerExpansion Utilde M ε =
      fun x ↦ ∑ j ∈ Finset.range (M + 2), ε ^ j * (Utilde j ((x / ε : ℝ) : ℂ)).re :=
    funext fun x ↦ leftLayerExpansion_def Utilde M ε x
  rw [heq]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (entire_real_leftScale_contDiff (hUt j) ε)

/-- Global smoothness of `rightLayerExpansion Uhat M ε` when each `Uhat j` is entire. -/
theorem rightLayerExpansion_contDiff {Uhat : ℕ → ℂ → ℂ}
    (hUh : ∀ j : ℕ, Differentiable ℂ (Uhat j)) (M : ℕ) (ε : ℝ) :
    ContDiff ℝ ⊤ (rightLayerExpansion Uhat M ε) := by
  have heq : rightLayerExpansion Uhat M ε =
      fun x ↦ ∑ j ∈ Finset.range (M + 2), ε ^ j * (Uhat j (((1 - x) / ε : ℝ) : ℂ)).re :=
    funext fun x ↦ rightLayerExpansion_def Uhat M ε x
  rw [heq]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (entire_real_rightScale_contDiff (hUh j) ε)

/-- Termwise iterated derivative of `leftLayerExpansion Utilde M ε`. -/
theorem leftLayerExpansion_iteratedDeriv {Utilde : ℕ → ℂ → ℂ}
    (hUt : ∀ j : ℕ, Differentiable ℂ (Utilde j)) (hUt0 : ∀ z : ℂ, Utilde 0 z = 0)
    (hreal : ∀ j : ℕ, ∀ x : ℝ, (Utilde j (x : ℂ)).im = 0) (M : ℕ) (ε : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (leftLayerExpansion Utilde M ε) x =
      ∑ j ∈ Finset.Icc 1 (M + 1),
        ε ^ j * (1 / ε) ^ n * (iteratedDeriv n (Utilde j) ((x / ε : ℝ) : ℂ)).re := by
  have heq : leftLayerExpansion Utilde M ε =
      fun t ↦ ∑ j ∈ Finset.range (M + 2), ε ^ j * (Utilde j ((t / ε : ℝ) : ℂ)).re :=
    funext fun t ↦ leftLayerExpansion_def Utilde M ε t
  rw [heq, iteratedDeriv_fun_sum (fun j _ ↦
    (contDiff_const.mul (entire_real_leftScale_contDiff (hUt j) ε)).contDiffAt.of_le le_top),
    Finset.sum_range_succ']
  have h0 : iteratedDeriv n (fun t : ℝ ↦ ε ^ 0 * (Utilde 0 ((t / ε : ℝ) : ℂ)).re) x = 0 := by
    have hfun0 : (fun t : ℝ ↦ ε ^ 0 * (Utilde 0 ((t / ε : ℝ) : ℂ)).re) = fun _ ↦ 0 := by
      ext t; simp [hUt0]
    rw [hfun0, iteratedDeriv_const]; simp
  rw [h0, add_zero, sum_Icc_one_eq_sum_range (M + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_mul_field,
    entire_real_leftScale_iteratedDeriv (hUt (j + 1)) (hreal (j + 1))]
  ring

/-- Termwise iterated derivative of `rightLayerExpansion Uhat M ε`. -/
theorem rightLayerExpansion_iteratedDeriv {Uhat : ℕ → ℂ → ℂ}
    (hUh : ∀ j : ℕ, Differentiable ℂ (Uhat j)) (hUh0 : ∀ z : ℂ, Uhat 0 z = 0)
    (hreal : ∀ j : ℕ, ∀ x : ℝ, (Uhat j (x : ℂ)).im = 0) (M : ℕ) (ε : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (rightLayerExpansion Uhat M ε) x =
      ∑ j ∈ Finset.Icc 1 (M + 1),
        ε ^ j * (-1 / ε) ^ n * (iteratedDeriv n (Uhat j) (((1 - x) / ε : ℝ) : ℂ)).re := by
  have heq : rightLayerExpansion Uhat M ε =
      fun t ↦ ∑ j ∈ Finset.range (M + 2), ε ^ j * (Uhat j (((1 - t) / ε : ℝ) : ℂ)).re :=
    funext fun t ↦ rightLayerExpansion_def Uhat M ε t
  rw [heq, iteratedDeriv_fun_sum (fun j _ ↦
    (contDiff_const.mul (entire_real_rightScale_contDiff (hUh j) ε)).contDiffAt.of_le le_top),
    Finset.sum_range_succ']
  have h0 :
      iteratedDeriv n (fun t : ℝ ↦ ε ^ 0 * (Uhat 0 (((1 - t) / ε : ℝ) : ℂ)).re) x = 0 := by
    have hfun0 : (fun t : ℝ ↦ ε ^ 0 * (Uhat 0 (((1 - t) / ε : ℝ) : ℂ)).re) = fun _ ↦ 0 := by
      ext t; simp [hUh0]
    rw [hfun0, iteratedDeriv_const]; simp
  rw [h0, add_zero, sum_Icc_one_eq_sum_range (M + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_mul_field,
    entire_real_rightScale_iteratedDeriv (hUh (j + 1)) (hreal (j + 1))]
  ring

/-! ### Section 2: Taylor Remainder Bounds on $[0, 1]$ at $0$ and $1$ -/

/-- Taylor remainder bound at $x = 0$ on $[0, 1]$ using an upper bound on
$\|g^{(N)}\|_{\infty, I}$, uniformly valid for all $N \in \mathbb{N}$ (including $N = 0$). -/
theorem taylor_remainder_Icc_left_of_bound {g : ℝ → ℝ} {M_N : ℝ} {N : ℕ}
    (hg_cd : ContDiffOn ℝ ⊤ g (Icc (0 : ℝ) 1))
    (hM_N : supNormI (iteratedDerivWithin N g (Icc (0 : ℝ) 1)) ≤ M_N)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |g x - ∑ k ∈ Finset.range N,
        (iteratedDerivWithin k g (Icc (0 : ℝ) 1) 0 / (k.factorial : ℝ)) * x ^ k| ≤
      M_N / ((N - 1).factorial : ℝ) * x ^ N := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  rcases N with _ | n
  · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.zero_sub, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, mul_one]
    have hcont : ContinuousOn (iteratedDerivWithin 0 g (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
      simpa using hg_cd.continuousOn
    have h0 := abs_le_supNormI hcont hx
    simp only [iteratedDerivWithin_zero] at h0 hM_N
    exact h0.trans hM_N
  · have hcont : ContinuousOn (iteratedDerivWithin (n + 1) g (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      hg_cd.continuousOn_iteratedDerivWithin (by simp) hs
    have hbound :
        ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (n + 1) g (Icc (0 : ℝ) 1) y‖ ≤ M_N :=
      fun y hy ↦ (abs_le_supNormI hcont hy).trans hM_N
    have htay := taylor_mean_remainder_bound
      (hg_cd.of_le (by simp : ((n + 1 : ℕ) : ℕ∞ω) ≤ ⊤)) hx hbound
    rw [taylor_within_apply] at htay
    have hsum : ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * (x - 0) ^ k) • iteratedDerivWithin k g (Icc (0 : ℝ) 1) 0 =
        ∑ k ∈ Finset.range (n + 1),
          (iteratedDerivWithin k g (Icc (0 : ℝ) 1) 0 / (k.factorial : ℝ)) * x ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sub_zero, smul_eq_mul, inv_eq_one_div]; ring
    rw [hsum, sub_zero, Real.norm_eq_abs] at htay
    simp only [Nat.add_sub_cancel]
    exact htay.trans_eq (by ring)

private lemma one_vadd_neg_Icc_zero_one : (1 : ℝ) +ᵥ -(Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 := by
  ext y
  simp only [Set.mem_vadd_set, Set.mem_neg, Set.mem_Icc, vadd_eq_add]
  constructor
  · rintro ⟨z, hz, rfl⟩
    constructor <;> linarith [hz.1, hz.2]
  · intro hy
    refine ⟨-(1 - y), ⟨?_, ?_⟩, by ring⟩ <;> linarith [hy.1, hy.2]

/-- Taylor remainder bound at $x = 1$ on $[0, 1]$ using an upper bound on
$\|g^{(N)}\|_{\infty, I}$, uniformly valid for all $N \in \mathbb{N}$. -/
theorem taylor_remainder_Icc_right_of_bound {g : ℝ → ℝ} {M_N : ℝ} {N : ℕ}
    (hg_cd : ContDiffOn ℝ ⊤ g (Icc (0 : ℝ) 1))
    (hM_N : supNormI (iteratedDerivWithin N g (Icc (0 : ℝ) 1)) ≤ M_N)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |g x - ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k * (iteratedDerivWithin k g (Icc (0 : ℝ) 1) 1 / (k.factorial : ℝ))) *
          (1 - x) ^ k| ≤
      M_N / ((N - 1).factorial : ℝ) * (1 - x) ^ N := by
  let g_rev : ℝ → ℝ := fun t ↦ g (1 - t)
  have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun t ht ↦
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hrev_cd : ContDiffOn ℝ ⊤ g_rev (Icc (0 : ℝ) 1) :=
    hg_cd.comp (contDiffOn_const.sub contDiffOn_id) hmaps
  have hderiv_rev : ∀ k : ℕ, ∀ t : ℝ,
      iteratedDerivWithin k g_rev (Icc (0 : ℝ) 1) t =
        (-1 : ℝ) ^ k * iteratedDerivWithin k g (Icc (0 : ℝ) 1) (1 - t) := by
    intro k t
    change iteratedDerivWithin k (fun z ↦ g (1 - z)) (Icc (0 : ℝ) 1) t = _
    rw [iteratedDerivWithin_comp_const_sub, one_vadd_neg_Icc_zero_one]
    dsimp only; rw [smul_eq_mul]
  have hM_rev : supNormI (iteratedDerivWithin N g_rev (Icc (0 : ℝ) 1)) ≤ M_N := by
    have hM_nn : 0 ≤ M_N := (supNormI_nonneg _).trans hM_N
    refine supNormI_le hM_nn fun t ht ↦ ?_
    rw [hderiv_rev N t, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hcont : ContinuousOn (iteratedDerivWithin N g (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      hg_cd.continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Icc zero_lt_one)
    exact (abs_le_supNormI hcont (hmaps ht)).trans hM_N
  have hrem := taylor_remainder_Icc_left_of_bound hrev_cd hM_rev (hmaps hx)
  have hsum : ∑ k ∈ Finset.range N,
      (iteratedDerivWithin k g_rev (Icc (0 : ℝ) 1) 0 / (k.factorial : ℝ)) * (1 - x) ^ k =
      ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k * (iteratedDerivWithin k g (Icc (0 : ℝ) 1) 1 / (k.factorial : ℝ))) *
          (1 - x) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hderiv_rev k 0, sub_zero]; ring
  rw [hsum] at hrem
  simpa [g_rev] using hrem

/-! ### Section 3: Exponential Decay Helpers -/

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma one_div_exp_one_lt_half : 1 / Real.exp 1 < 1 / 2 :=
  one_div_lt_one_div_of_lt (by norm_num) two_lt_exp_one

private lemma sum_Icc_one_geom_half_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, r ^ (j - 1) ≤ 2 := by
  rw [sum_Icc_one_eq_sum_range]
  simpa only [Nat.add_sub_cancel] using geom_sum_half_pow_le hr0 hr1 N

/-! ### Section 4: Boundary Residual and Outer Operator Residual Estimates -/

private lemma stirling_boundary_tail_bound {a γstar C₀ κ ε σ : ℝ} {M : ℕ}
    (_ha : 1 < a) (_hγstar : 1 < γstar) (hC₀ : 0 < C₀) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hM_cond : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (hσ_M : Real.exp (-(M : ℝ)) ≤ Real.exp (-σ / ε)) :
    ε ^ (M + 1) * (C₀ * γstar ^ (M + 1) * (1 / (M.factorial : ℝ)) *
      (a * ((M + 1 : ℕ) : ℝ) + ‖(0 : ℂ)‖) ^ (2 * M) * Real.exp (-κ * (0 : ℂ).re)) ≤
      C₀ * γstar * Real.exp (-σ / ε) := by
  simp only [norm_zero, add_zero, Complex.zero_re, mul_zero, Real.exp_zero, mul_one]
  push_cast
  have hst := stirling_boundary_bound (show 1 ≤ M + 1 by omega)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hst
  have hpow_a : (a * ((M : ℝ) + 1)) ^ (2 * M) = (a ^ 2) ^ M * ((M : ℝ) + 1) ^ (2 * M) := by
    rw [mul_pow, ← pow_mul a 2 M]
  have hexp_M : (Real.exp 1) ^ M = Real.exp (M : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  have hprod_le : (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ M ≤ Real.exp (-(M : ℝ)) := by
    calc (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ M
        ≤ (1 / Real.exp 1) ^ M := pow_le_pow_left₀ (by positivity) hM_cond M
      _ = Real.exp (-(M : ℝ)) := by rw [div_pow, one_pow, hexp_M, one_div, Real.exp_neg]
  calc ε ^ (M + 1) * (C₀ * γstar ^ (M + 1) * (1 / (M.factorial : ℝ)) *
        (a * ((M : ℝ) + 1)) ^ (2 * M))
      = C₀ * ε * γstar * (ε ^ M * γstar ^ M * (a ^ 2) ^ M *
          (((M : ℝ) + 1) ^ (2 * M) / (M.factorial : ℝ))) := by
        rw [hpow_a, pow_succ, pow_succ γstar M]; ring
    _ ≤ C₀ * 1 * γstar * (ε ^ M * γstar ^ M * (a ^ 2) ^ M *
          (Real.exp (M : ℝ) * ((M : ℝ) + 1) ^ M)) := by gcongr
    _ = C₀ * γstar * (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ M := by
        rw [← hexp_M, mul_pow, mul_pow, mul_pow, mul_pow]; ring
    _ ≤ C₀ * γstar * Real.exp (-(M : ℝ)) := by gcongr
    _ ≤ C₀ * γstar * Real.exp (-σ / ε) := by gcongr

private lemma boundary_tail_sum_bound {a γstar ε σ : ℝ} {M : ℕ}
    (_ha : 1 < a) (_hγstar : 1 < γstar) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hM_cond : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (W : ℕ → ℂ → ℂ) (Cbl Kbl κ : ℝ) (hCbl : 0 < Cbl) (hKbl : 0 < Kbl) (_hκ : 0 < κ)
    (hW : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv n (W j) (x : ℂ)‖ ≤
        Cbl * Kbl ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(κ / 2) * x))
    (hσ_k : Real.exp (-(κ / 2) * (1 / ε)) ≤ Real.exp (-σ / ε))
    {m n : ℕ} (_hm1 : m ≤ 1) :
    ∑ j ∈ Finset.Icc 1 (M + 1), ε ^ (j + m - 1) * ‖iteratedDeriv n (W j) ((1 / ε : ℝ) : ℂ)‖ ≤
      2 * Cbl * Kbl ^ n * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε) := by
  have hr_geom : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / 2 :=
    hM_cond.trans one_div_exp_one_lt_half.le
  have h1_pos : (0 : ℝ) ≤ 1 / ε := by positivity
  calc ∑ j ∈ Finset.Icc 1 (M + 1),
        ε ^ (j + m - 1) * ‖iteratedDeriv n (W j) ((1 / ε : ℝ) : ℂ)‖
      ≤ ∑ j ∈ Finset.Icc 1 (M + 1), ε ^ (j - 1) *
          (Cbl * Kbl ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
            Real.exp (-(κ / 2) * (1 / ε))) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hep : ε ^ (j + m - 1) ≤ ε ^ (j - 1) := by
          rcases Nat.eq_zero_or_pos m with rfl | _
          · exact le_rfl
          · have hm_eq : m = 1 := by omega
            subst hm_eq
            rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
            exact mul_le_of_le_one_right (by positivity) hε1
        exact mul_le_mul hep (hW j hj1 n (1 / ε) h1_pos) (norm_nonneg _) (by positivity)
    _ ≤ ∑ j ∈ Finset.Icc 1 (M + 1),
          Cbl * Kbl ^ n * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε) *
            (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ (j - 1) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hj_le : (j : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (Finset.mem_Icc.mp hj).2
        have hpow_j : (j : ℝ) ^ (j - 1) ≤ ((M : ℝ) + 1) ^ (j - 1) :=
          pow_le_pow_left₀ (by positivity) hj_le (j - 1)
        have hpow_split : (a ^ 2 * Real.exp 1 * γstar) ^ j =
            (a ^ 2 * Real.exp 1 * γstar) * (a ^ 2 * Real.exp 1 * γstar) ^ (j - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hj1]
        calc ε ^ (j - 1) * (Cbl * Kbl ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j *
              (j : ℝ) ^ (j - 1) * Real.exp (-(κ / 2) * (1 / ε)))
            ≤ ε ^ (j - 1) * (Cbl * Kbl ^ n *
                ((a ^ 2 * Real.exp 1 * γstar) * (a ^ 2 * Real.exp 1 * γstar) ^ (j - 1)) *
                ((M : ℝ) + 1) ^ (j - 1) * Real.exp (-σ / ε)) := by
              rw [hpow_split]; gcongr
          _ = Cbl * Kbl ^ n * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε) *
                (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ (j - 1) := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
    _ = Cbl * Kbl ^ n * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε) *
          ∑ j ∈ Finset.Icc 1 (M + 1),
            (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ (j - 1) := by
        rw [← Finset.mul_sum]
    _ ≤ Cbl * Kbl ^ n * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε) * 2 := by
        gcongr; exact sum_Icc_one_geom_half_le (by positivity) hr_geom (M + 1)
    _ = 2 * Cbl * Kbl ^ n * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε) := by ring

/-- Exponential bound on the boundary values and boundary slopes of the remainder $r_M$
under the truncation condition $a^2 e \gamma_* \varepsilon (M + 1) \le e^{-1}$. -/
theorem remainder_boundary_bound {α β f : ℝ → ℝ} {a γstar C₀ Cbl_L Kbl_L Cbl_R Kbl_R : ℝ}
    {U : ℕ → ℝ → ℝ} {Utilde Uhat : ℕ → ℂ → ℂ} {ε σ : ℝ} {M : ℕ}
    (ha : 1 < a) (hγstar : 1 < γstar) (hC₀ : 0 < C₀)
    (hCbl_L : 0 < Cbl_L) (hKbl_L : 0 < Kbl_L) (hCbl_R : 0 < Cbl_R) (hKbl_R : 0 < Kbl_R)
    (hα0 : 0 < α 0) (hα1 : 0 < α 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hM_cond : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (hσ_M : Real.exp (-(M : ℝ)) ≤ Real.exp (-σ / ε))
    (hσ_L : Real.exp (-(Real.sqrt (α 0) / 2) * (1 / ε)) ≤ Real.exp (-σ / ε))
    (hσ_R : Real.exp (-(Real.sqrt (α 1) / 2) * (1 / ε)) ≤ Real.exp (-σ / ε))
    (htriple : IsAsymptoticTriple α β f U Utilde Uhat)
    (hreal : ∀ j : ℕ, ∀ x : ℝ, (Utilde j (x : ℂ)).im = 0 ∧ (Uhat j (x : ℂ)).im = 0)
    (hUt0_bd : ‖Utilde (M + 1) 0‖ ≤ C₀ * γstar ^ (M + 1) * (1 / (M.factorial : ℝ)) *
      (a * ((M + 1 : ℕ) : ℝ) + ‖(0 : ℂ)‖) ^ (2 * M) * Real.exp (-Real.sqrt (α 0) * (0 : ℂ).re))
    (hUh0_bd : ‖Uhat (M + 1) 0‖ ≤ C₀ * γstar ^ (M + 1) * (1 / (M.factorial : ℝ)) *
      (a * ((M + 1 : ℕ) : ℝ) + ‖(0 : ℂ)‖) ^ (2 * M) * Real.exp (-Real.sqrt (α 1) * (0 : ℂ).re))
    (hUt_der_bd : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv n (Utilde j) (x : ℂ)‖ ≤
        Cbl_L * Kbl_L ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(Real.sqrt (α 0) / 2) * x))
    (hUh_der_bd : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv n (Uhat j) (x : ℂ)‖ ≤
        Cbl_R * Kbl_R ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(Real.sqrt (α 1) / 2) * x))
    {u : ℝ → ℝ} (hu : IsModelBVPSolution ε α β f u) :
    let r := remainderExpansion u U Utilde Uhat M ε
    boundarySupNorm r + boundarySupNorm (derivWithin r (Icc (0 : ℝ) 1)) ≤
      (2 * C₀ * γstar + 4 * a ^ 2 * Real.exp 1 * γstar *
        (Cbl_L * (1 + Kbl_L) + Cbl_R * (1 + Kbl_R))) * Real.exp (-σ / ε) := by
  intro r
  have htr := (isAsymptoticTriple_iff α β f U Utilde Uhat).mp htriple
  rcases htr with ⟨hU_cd, hUt_diff, hUh_diff, _, _, _, hUt0, hUh0, _, _, _, _,
    hU0_0, hU0_1, hUj_0, hUj_1, hUt_d0, hUh_d0, _, _⟩
  rcases (isModelBVPSolution_iff ε α β f u).mp hu with ⟨hu_cd, _, hu0, hu'0, hu1, hu'1⟩
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hr_sub_rfl : ∀ x, r x = u x - (smoothExpansion U M ε x +
      leftLayerExpansion Utilde M ε x + rightLayerExpansion Uhat M ε x) := fun x ↦
    remainderExpansion_def u U Utilde Uhat M ε x
  have hU_0_re : ∀ j : ℕ, 1 ≤ j → U j 0 = -(Utilde j 0).re := fun j hj ↦ by
    simpa using congrArg Complex.re (hUj_0 j hj)
  have hU_1_re : ∀ j : ℕ, 1 ≤ j → U j 1 = -(Uhat j 0).re := fun j hj ↦ by
    simpa using congrArg Complex.re (hUj_1 j hj)
  have hr0_eq : r 0 = -ε ^ (M + 1) * (Utilde (M + 1) 0).re -
      ∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Uhat j ((1 / ε : ℝ) : ℂ)).re := by
    rw [hr_sub_rfl, hu0, zero_sub, smoothExpansion_def, leftLayerExpansion_def,
      rightLayerExpansion_def, Finset.sum_range_succ', hU0_0, pow_zero, one_mul, add_zero]
    have hL : ∑ j ∈ Finset.range (M + 2), ε ^ j * (Utilde j ((0 / ε : ℝ) : ℂ)).re =
        ∑ j ∈ Finset.range (M + 1), ε ^ (j + 1) * (Utilde (j + 1) 0).re := by
      rw [Finset.sum_range_succ']; simp [hUt0, zero_div]
    have hR : ∑ j ∈ Finset.range (M + 2), ε ^ j * (Uhat j (((1 - 0) / ε : ℝ) : ℂ)).re =
        ∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Uhat j ((1 / ε : ℝ) : ℂ)).re := by
      rw [Finset.sum_range_succ']
      simp only [hUh0, Complex.zero_re, mul_zero, add_zero, sub_zero]
      rw [sum_Icc_one_eq_sum_range (M + 1)]
    rw [hL, Finset.sum_range_succ (fun j ↦ ε ^ (j + 1) * (Utilde (j + 1) 0).re) M, hR]
    have hcancel : ∑ x ∈ Finset.range M, ε ^ (x + 1) * U (x + 1) 0 +
        ∑ j ∈ Finset.range M, ε ^ (j + 1) * (Utilde (j + 1) 0).re = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hU_0_re (j + 1) (by omega)]; ring
    linarith
  have hr1_eq : r 1 = -ε ^ (M + 1) * (Uhat (M + 1) 0).re -
      ∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Utilde j ((1 / ε : ℝ) : ℂ)).re := by
    rw [hr_sub_rfl, hu1, zero_sub, smoothExpansion_def, leftLayerExpansion_def,
      rightLayerExpansion_def, Finset.sum_range_succ', hU0_1, pow_zero, one_mul, add_zero]
    have hR : ∑ j ∈ Finset.range (M + 2), ε ^ j * (Uhat j (((1 - 1) / ε : ℝ) : ℂ)).re =
        ∑ j ∈ Finset.range (M + 1), ε ^ (j + 1) * (Uhat (j + 1) 0).re := by
      rw [Finset.sum_range_succ']; simp [hUh0, sub_self, zero_div]
    have hL : ∑ j ∈ Finset.range (M + 2), ε ^ j * (Utilde j ((1 / ε : ℝ) : ℂ)).re =
        ∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Utilde j ((1 / ε : ℝ) : ℂ)).re := by
      rw [Finset.sum_range_succ']
      simp only [hUt0, Complex.zero_re, mul_zero, add_zero]
      rw [sum_Icc_one_eq_sum_range (M + 1)]
    rw [hR, Finset.sum_range_succ (fun j ↦ ε ^ (j + 1) * (Uhat (j + 1) 0).re) M, hL]
    have hcancel : ∑ x ∈ Finset.range M, ε ^ (x + 1) * U (x + 1) 1 +
        ∑ j ∈ Finset.range M, ε ^ (j + 1) * (Uhat (j + 1) 0).re = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hU_1_re (j + 1) (by omega)]; ring
    linarith
  have hS_cd : ContDiffOn ℝ ⊤ (smoothExpansion U M ε) (Icc (0 : ℝ) 1) := by
    have heq : smoothExpansion U M ε = fun t ↦ ∑ j ∈ Finset.range (M + 1), ε ^ j * U j t :=
      funext fun t ↦ smoothExpansion_def U M ε t
    rw [heq]; exact ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hU_cd j)
  have hL_cd : ContDiff ℝ ⊤ (leftLayerExpansion Utilde M ε) :=
    leftLayerExpansion_contDiff hUt_diff M ε
  have hR_cd : ContDiff ℝ ⊤ (rightLayerExpansion Uhat M ε) :=
    rightLayerExpansion_contDiff hUh_diff M ε
  have hr_derivWithin : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin r (Icc (0 : ℝ) 1) x = derivWithin u (Icc (0 : ℝ) 1) x -
        (derivWithin (smoothExpansion U M ε) (Icc (0 : ℝ) 1) x +
          deriv (leftLayerExpansion Utilde M ε) x + deriv (rightLayerExpansion Uhat M ε) x) := by
    intro x hx
    have hdu : DifferentiableWithinAt ℝ u (Icc (0 : ℝ) 1) x :=
      hu_cd.differentiableOn (by norm_num) x hx
    have hdS : DifferentiableWithinAt ℝ (smoothExpansion U M ε) (Icc (0 : ℝ) 1) x :=
      hS_cd.differentiableOn (by simp) x hx
    have hdL : DifferentiableAt ℝ (leftLayerExpansion Utilde M ε) x :=
      hL_cd.differentiable (by simp) x
    have hdR : DifferentiableAt ℝ (rightLayerExpansion Uhat M ε) x :=
      hR_cd.differentiable (by simp) x
    have hdr_eq : r = u - (smoothExpansion U M ε +
        (leftLayerExpansion Utilde M ε + rightLayerExpansion Uhat M ε)) := by
      ext t; rw [hr_sub_rfl]; simp [Pi.sub_apply, Pi.add_apply]; ring
    rw [hdr_eq, derivWithin_sub hdu (hdS.add (hdL.differentiableWithinAt.add
        hdR.differentiableWithinAt)),
      derivWithin_add hdS (hdL.differentiableWithinAt.add hdR.differentiableWithinAt),
      derivWithin_add hdL.differentiableWithinAt hdR.differentiableWithinAt,
      hdL.hasDerivAt.hasDerivWithinAt.derivWithin (hs x hx),
      hdR.hasDerivAt.hasDerivWithinAt.derivWithin (hs x hx)]
    ring
  have hS_derivWithin : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (smoothExpansion U M ε) (Icc (0 : ℝ) 1) x =
        ∑ j ∈ Finset.range (M + 1), ε ^ j * derivWithin (U j) (Icc (0 : ℝ) 1) x := by
    intro x hx
    have heq : smoothExpansion U M ε = fun t ↦ ∑ j ∈ Finset.range (M + 1), ε ^ j * U j t :=
      funext fun t ↦ smoothExpansion_def U M ε t
    rw [heq, ← iteratedDerivWithin_one, iteratedDerivWithin_fun_sum hx hs fun j _ ↦
      (contDiffOn_const.mul (hU_cd j)).contDiffWithinAt hx |>.of_le le_top]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDerivWithin_one,
      derivWithin_const_mul _ ((hU_cd j).differentiableOn (by simp) x hx)]
  have h_pow_mul_inv : ∀ j : ℕ, 1 ≤ j → ε ^ j * (1 / ε) = ε ^ (j - 1) := fun j hj ↦ by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    field_simp [hε.ne']
  have hrealL : ∀ j : ℕ, ∀ x : ℝ, (Utilde j (x : ℂ)).im = 0 := fun j x ↦ (hreal j x).1
  have hrealR : ∀ j : ℕ, ∀ x : ℝ, (Uhat j (x : ℂ)).im = 0 := fun j x ↦ (hreal j x).2
  have hr'0_eq : derivWithin r (Icc (0 : ℝ) 1) 0 =
      ∑ j ∈ Finset.Icc 1 (M + 1), ε ^ (j - 1) * (deriv (Uhat j) ((1 / ε : ℝ) : ℂ)).re := by
    rw [hr_derivWithin 0 (left_mem_Icc.mpr zero_le_one), hu'0, zero_sub,
      hS_derivWithin 0 (left_mem_Icc.mpr zero_le_one), ← iteratedDeriv_one,
      leftLayerExpansion_iteratedDeriv hUt_diff hUt0 hrealL M ε 1 0, ← iteratedDeriv_one,
      rightLayerExpansion_iteratedDeriv hUh_diff hUh0 hrealR M ε 1 0]
    have hL0 : ∑ j ∈ Finset.Icc 1 (M + 1),
        ε ^ j * (1 / ε) ^ 1 * (iteratedDeriv 1 (Utilde j) ((0 / ε : ℝ) : ℂ)).re =
        - ∑ j ∈ Finset.range (M + 1), ε ^ j * derivWithin (U j) (Icc (0 : ℝ) 1) 0 := by
      rw [sum_Icc_one_eq_sum_range (M + 1), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_one, zero_div, Complex.ofReal_zero, iteratedDeriv_one, hUt_d0 (j + 1) (by omega),
        Nat.add_sub_cancel, Complex.neg_re, Complex.ofReal_re, pow_succ']
      field_simp [hε.ne']
    have hR0 : ∑ j ∈ Finset.Icc 1 (M + 1),
        ε ^ j * (-1 / ε) ^ 1 * (iteratedDeriv 1 (Uhat j) (((1 - 0) / ε : ℝ) : ℂ)).re =
        - ∑ j ∈ Finset.Icc 1 (M + 1), ε ^ (j - 1) * (deriv (Uhat j) ((1 / ε : ℝ) : ℂ)).re := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [sub_zero, pow_one, iteratedDeriv_one,
        show ε ^ j * (-1 / ε) = -(ε ^ j * (1 / ε)) by ring,
        h_pow_mul_inv j (Finset.mem_Icc.mp hj).1]
      ring
    rw [hL0, hR0]; ring
  have hr'1_eq : derivWithin r (Icc (0 : ℝ) 1) 1 =
      - ∑ j ∈ Finset.Icc 1 (M + 1), ε ^ (j - 1) * (deriv (Utilde j) ((1 / ε : ℝ) : ℂ)).re := by
    rw [hr_derivWithin 1 (right_mem_Icc.mpr zero_le_one), hu'1, zero_sub,
      hS_derivWithin 1 (right_mem_Icc.mpr zero_le_one), ← iteratedDeriv_one,
      leftLayerExpansion_iteratedDeriv hUt_diff hUt0 hrealL M ε 1 1, ← iteratedDeriv_one,
      rightLayerExpansion_iteratedDeriv hUh_diff hUh0 hrealR M ε 1 1]
    have hR1 : ∑ j ∈ Finset.Icc 1 (M + 1),
        ε ^ j * (-1 / ε) ^ 1 * (iteratedDeriv 1 (Uhat j) (((1 - 1) / ε : ℝ) : ℂ)).re =
        - ∑ j ∈ Finset.range (M + 1), ε ^ j * derivWithin (U j) (Icc (0 : ℝ) 1) 1 := by
      rw [sum_Icc_one_eq_sum_range (M + 1), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_self, zero_div, Complex.ofReal_zero, pow_one, iteratedDeriv_one,
        hUh_d0 (j + 1) (by omega), Nat.add_sub_cancel, Complex.ofReal_re, pow_succ']
      field_simp [hε.ne']
    have hL1 : ∑ j ∈ Finset.Icc 1 (M + 1),
        ε ^ j * (1 / ε) ^ 1 * (iteratedDeriv 1 (Utilde j) ((1 / ε : ℝ) : ℂ)).re =
        ∑ j ∈ Finset.Icc 1 (M + 1), ε ^ (j - 1) * (deriv (Utilde j) ((1 / ε : ℝ) : ℂ)).re := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [pow_one, iteratedDeriv_one, h_pow_mul_inv j (Finset.mem_Icc.mp hj).1]
    rw [hR1, hL1]; ring
  have hstirl_L :=
    stirling_boundary_tail_bound ha hγstar hC₀ hε hε1 hM_cond hσ_M (κ := Real.sqrt (α 0))
  have hstirl_R :=
    stirling_boundary_tail_bound ha hγstar hC₀ hε hε1 hM_cond hσ_M (κ := Real.sqrt (α 1))
  have hsum_R0 := boundary_tail_sum_bound ha hγstar hε hε1 hM_cond Uhat Cbl_R Kbl_R
    (Real.sqrt (α 1)) hCbl_R hKbl_R (Real.sqrt_pos.mpr hα1) hUh_der_bd hσ_R (m := 1) (n := 0)
    le_rfl
  simp only [Nat.add_sub_cancel, pow_zero, mul_one, iteratedDeriv_zero] at hsum_R0
  have hsum_L0 := boundary_tail_sum_bound ha hγstar hε hε1 hM_cond Utilde Cbl_L Kbl_L
    (Real.sqrt (α 0)) hCbl_L hKbl_L (Real.sqrt_pos.mpr hα0) hUt_der_bd hσ_L (m := 1) (n := 0)
    le_rfl
  simp only [Nat.add_sub_cancel, pow_zero, mul_one, iteratedDeriv_zero] at hsum_L0
  have hsum_R1 := boundary_tail_sum_bound ha hγstar hε hε1 hM_cond Uhat Cbl_R Kbl_R
    (Real.sqrt (α 1)) hCbl_R hKbl_R (Real.sqrt_pos.mpr hα1) hUh_der_bd hσ_R (m := 0) (n := 1)
    (by omega)
  simp only [Nat.add_zero, pow_one, iteratedDeriv_one] at hsum_R1
  have hsum_L1 := boundary_tail_sum_bound ha hγstar hε hε1 hM_cond Utilde Cbl_L Kbl_L
    (Real.sqrt (α 0)) hCbl_L hKbl_L (Real.sqrt_pos.mpr hα0) hUt_der_bd hσ_L (m := 0) (n := 1)
    (by omega)
  simp only [Nat.add_zero, pow_one, iteratedDeriv_one] at hsum_L1
  have hr0_bd : |r 0| ≤
      (C₀ * γstar + 2 * Cbl_R * (a ^ 2 * Real.exp 1 * γstar)) * Real.exp (-σ / ε) := by
    rw [hr0_eq]
    have h1 : |ε ^ (M + 1) * (Utilde (M + 1) 0).re| ≤ C₀ * γstar * Real.exp (-σ / ε) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hUt0_bd (by positivity)).trans hstirl_L)
    have h2 : |∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Uhat j ((1 / ε : ℝ) : ℂ)).re| ≤
        2 * Cbl_R * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
        hsum_R0)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    calc |-(ε ^ (M + 1)) * (Utilde (M + 1) 0).re -
            ∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Uhat j ((1 / ε : ℝ) : ℂ)).re|
        = |(-(ε ^ (M + 1) * (Utilde (M + 1) 0).re)) +
            -(∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Uhat j ((1 / ε : ℝ) : ℂ)).re)| := by
          rw [sub_eq_add_neg, neg_mul]
      _ ≤ |-(ε ^ (M + 1) * (Utilde (M + 1) 0).re)| +
            |-(∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Uhat j ((1 / ε : ℝ) : ℂ)).re)| :=
          abs_add_le _ _
      _ = |ε ^ (M + 1) * (Utilde (M + 1) 0).re| +
            |∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Uhat j ((1 / ε : ℝ) : ℂ)).re| := by
          rw [abs_neg, abs_neg]
      _ ≤ C₀ * γstar * Real.exp (-σ / ε) +
            2 * Cbl_R * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε) := add_le_add h1 h2
      _ = (C₀ * γstar + 2 * Cbl_R * (a ^ 2 * Real.exp 1 * γstar)) * Real.exp (-σ / ε) := by ring
  have hr1_bd : |r 1| ≤
      (C₀ * γstar + 2 * Cbl_L * (a ^ 2 * Real.exp 1 * γstar)) * Real.exp (-σ / ε) := by
    rw [hr1_eq]
    have h1 : |ε ^ (M + 1) * (Uhat (M + 1) 0).re| ≤ C₀ * γstar * Real.exp (-σ / ε) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hUh0_bd (by positivity)).trans hstirl_R)
    have h2 : |∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Utilde j ((1 / ε : ℝ) : ℂ)).re| ≤
        2 * Cbl_L * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
        hsum_L0)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    calc |-(ε ^ (M + 1)) * (Uhat (M + 1) 0).re -
            ∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Utilde j ((1 / ε : ℝ) : ℂ)).re|
        = |(-(ε ^ (M + 1) * (Uhat (M + 1) 0).re)) +
            -(∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Utilde j ((1 / ε : ℝ) : ℂ)).re)| := by
          rw [sub_eq_add_neg, neg_mul]
      _ ≤ |-(ε ^ (M + 1) * (Uhat (M + 1) 0).re)| +
            |-(∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Utilde j ((1 / ε : ℝ) : ℂ)).re)| :=
          abs_add_le _ _
      _ = |ε ^ (M + 1) * (Uhat (M + 1) 0).re| +
            |∑ j ∈ Finset.Icc 1 (M + 1), ε ^ j * (Utilde j ((1 / ε : ℝ) : ℂ)).re| := by
          rw [abs_neg, abs_neg]
      _ ≤ C₀ * γstar * Real.exp (-σ / ε) +
            2 * Cbl_L * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε) := add_le_add h1 h2
      _ = (C₀ * γstar + 2 * Cbl_L * (a ^ 2 * Real.exp 1 * γstar)) * Real.exp (-σ / ε) := by ring
  have hr'0_bd : |derivWithin r (Icc (0 : ℝ) 1) 0| ≤
      2 * Cbl_R * Kbl_R * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε) := by
    rw [hr'0_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans hsum_R1)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
  have hr'1_bd : |derivWithin r (Icc (0 : ℝ) 1) 1| ≤
      2 * Cbl_L * Kbl_L * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε) := by
    rw [hr'1_eq, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans hsum_L1)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
  have hmax1 : boundarySupNorm r ≤ |r 0| + |r 1| := by
    rw [boundarySupNorm_def]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hmax2 : boundarySupNorm (derivWithin r (Icc (0 : ℝ) 1)) ≤
      |derivWithin r (Icc (0 : ℝ) 1) 0| + |derivWithin r (Icc (0 : ℝ) 1) 1| := by
    rw [boundarySupNorm_def]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hpos_extra : 0 ≤ 2 * a ^ 2 * Real.exp 1 * γstar *
      (Cbl_L * (1 + Kbl_L) + Cbl_R * (1 + Kbl_R)) * Real.exp (-σ / ε) := by positivity
  have hsum4 : |r 0| + |r 1| + (|derivWithin r (Icc (0 : ℝ) 1) 0| +
      |derivWithin r (Icc (0 : ℝ) 1) 1|) ≤
      (2 * C₀ * γstar + 2 * a ^ 2 * Real.exp 1 * γstar *
        (Cbl_L * (1 + Kbl_L) + Cbl_R * (1 + Kbl_R))) * Real.exp (-σ / ε) := by
    calc |r 0| + |r 1| + (|derivWithin r (Icc (0 : ℝ) 1) 0| +
            |derivWithin r (Icc (0 : ℝ) 1) 1|)
        ≤ (C₀ * γstar + 2 * Cbl_R * (a ^ 2 * Real.exp 1 * γstar)) * Real.exp (-σ / ε) +
            (C₀ * γstar + 2 * Cbl_L * (a ^ 2 * Real.exp 1 * γstar)) * Real.exp (-σ / ε) +
            (2 * Cbl_R * Kbl_R * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε) +
            2 * Cbl_L * Kbl_L * (a ^ 2 * Real.exp 1 * γstar) * Real.exp (-σ / ε)) :=
          add_le_add (add_le_add hr0_bd hr1_bd) (add_le_add hr'0_bd hr'1_bd)
      _ = (2 * C₀ * γstar + 2 * a ^ 2 * Real.exp 1 * γstar *
            (Cbl_L * (1 + Kbl_L) + Cbl_R * (1 + Kbl_R))) * Real.exp (-σ / ε) := by ring
  have hhalf : (2 * C₀ * γstar + 2 * a ^ 2 * Real.exp 1 * γstar *
      (Cbl_L * (1 + Kbl_L) + Cbl_R * (1 + Kbl_R))) * Real.exp (-σ / ε) +
      2 * a ^ 2 * Real.exp 1 * γstar *
        (Cbl_L * (1 + Kbl_L) + Cbl_R * (1 + Kbl_R)) * Real.exp (-σ / ε) =
      (2 * C₀ * γstar + 4 * a ^ 2 * Real.exp 1 * γstar *
        (Cbl_L * (1 + Kbl_L) + Cbl_R * (1 + Kbl_R))) * Real.exp (-σ / ε) := by ring
  linarith [add_le_add hmax1 hmax2]

/-- Interior exponential bound on $|L_\varepsilon(u - u_M^S)(x)|$ for $x \in (0, 1)$. -/
theorem outer_residual_bound {α β f : ℝ → ℝ} {Cα γα C₀ K₀ a γstar : ℝ}
    {U : ℕ → ℝ → ℝ} {Utilde Uhat : ℕ → ℂ → ℂ} {ε σ : ℝ} {M : ℕ}
    (hα : IsAnalyticBoundOnI α Cα γα)
    (_ha : 1 < a) (_hγstar : 1 < γstar) (_hC₀ : 0 < C₀) (_hK₀ : 0 < K₀)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hM_ge : 1 ≤ M)
    (hM_cond : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (hσ_M : Real.exp (-(M : ℝ)) ≤ Real.exp (-σ / ε))
    (htriple : IsAsymptoticTriple α β f U Utilde Uhat)
    (hU_bd : ∀ j n : ℕ, supNormI (iteratedDerivWithin n (U j) (Icc (0 : ℝ) 1)) ≤
      C₀ * γstar ^ j * (a ^ (2 * j) * (j : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
        K₀ ^ n * (n.factorial : ℝ))
    {u : ℝ → ℝ} (hu : IsModelBVPSolution ε α β f u) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |FourthOrderOp ε α β (fun t ↦ u t - smoothExpansion U M ε t) x| ≤
      24 * (1 + Real.exp 1) * C₀ * K₀ ^ 4 * Real.exp (-σ / ε) := by
  have htr := (isAsymptoticTriple_iff α β f U Utilde Uhat).mp htriple
  rcases htr with ⟨hU_cd, _, _, hSL0, hSL1, hSL2, _⟩
  rcases (isModelBVPSolution_iff ε α β f u).mp hu with ⟨hu_cd, hu_ode, _⟩
  have hS_cd : ContDiffOn ℝ ⊤ (smoothExpansion U M ε) (Icc (0 : ℝ) 1) := by
    have heq : smoothExpansion U M ε = fun t ↦ ∑ j ∈ Finset.range (M + 1), ε ^ j * U j t :=
      funext fun t ↦ smoothExpansion_def U M ε t
    rw [heq]; exact ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hU_cd j)
  have hnb : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hL_sub : FourthOrderOp ε α β (fun t ↦ u t - smoothExpansion U M ε t) x =
      FourthOrderOp ε α β u x - FourthOrderOp ε α β (smoothExpansion U M ε) x := by
    rw [fourthOrderOp_def, fourthOrderOp_def, fourthOrderOp_def]
    have h4 : iteratedDeriv 4 (fun t ↦ u t - smoothExpansion U M ε t) x =
        iteratedDeriv 4 u x - iteratedDeriv 4 (smoothExpansion U M ε) x :=
      iteratedDeriv_sub (hu_cd.contDiffAt hnb) ((hS_cd.of_le le_top).contDiffAt hnb)
    have hderiv_nhds : (fun t ↦ α t * deriv (fun r ↦ u r - smoothExpansion U M ε r) t) =ᶠ[𝓝 x]
        (fun t ↦ α t * deriv u t - α t * deriv (smoothExpansion U M ε) t) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      have hnb_t : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hdu : DifferentiableAt ℝ u t :=
        ((hu_cd.differentiableOn (by norm_num)) t (Ioo_subset_Icc_self ht)).differentiableAt hnb_t
      have hdS : DifferentiableAt ℝ (smoothExpansion U M ε) t :=
        ((hS_cd.differentiableOn (by simp)) t (Ioo_subset_Icc_self ht)).differentiableAt hnb_t
      change α t * deriv (u - smoothExpansion U M ε) t = _
      rw [deriv_sub hdu hdS]; ring
    have hα_at : DifferentiableAt ℝ α x :=
      ((hα.contDiffOn.differentiableOn (by simp)) x (Ioo_subset_Icc_self hx)).differentiableAt hnb
    have hdu'_at : DifferentiableAt ℝ (deriv u) x := by
      have heq : deriv u =ᶠ[𝓝 x] derivWithin u (Icc (0 : ℝ) 1) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦
          (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
      rw [heq.differentiableAt_iff, ← iteratedDerivWithin_one]
      exact (hu_cd.differentiableOn_iteratedDerivWithin (by norm_num : (1 : ℕ∞ω) < 4)
        (uniqueDiffOn_Icc zero_lt_one) x (Ioo_subset_Icc_self hx)).differentiableAt hnb
    have hdS'_at : DifferentiableAt ℝ (deriv (smoothExpansion U M ε)) x := by
      have heq : deriv (smoothExpansion U M ε) =ᶠ[𝓝 x]
          derivWithin (smoothExpansion U M ε) (Icc (0 : ℝ) 1) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦
          (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
      rw [heq.differentiableAt_iff, ← iteratedDerivWithin_one]
      exact (hS_cd.differentiableOn_iteratedDerivWithin (by simp)
        (uniqueDiffOn_Icc zero_lt_one) x (Ioo_subset_Icc_self hx)).differentiableAt hnb
    rw [h4, hderiv_nhds.deriv_eq,
      deriv_fun_sub (hα_at.fun_mul hdu'_at) (hα_at.fun_mul hdS'_at)]; ring
  have hS_op : FourthOrderOp ε α β (smoothExpansion U M ε) x =
      ε ^ 2 * iteratedDeriv 4 (smoothExpansion U M ε) x +
        SturmLiouvilleOp α β (smoothExpansion U M ε) x := by
    rw [fourthOrderOp_def, sturmLiouvilleOp_def]; ring
  have hS_4 : iteratedDeriv 4 (smoothExpansion U M ε) x =
      ∑ j ∈ Finset.range (M + 1), ε ^ j * iteratedDeriv 4 (U j) x := by
    have heq : smoothExpansion U M ε = fun t ↦ ∑ j ∈ Finset.range (M + 1), ε ^ j * U j t :=
      funext fun t ↦ smoothExpansion_def U M ε t
    rw [heq, iteratedDeriv_four_sum _ _ (fun j _ ↦ contDiffOn_const.mul (hU_cd j)) hx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_const_mul_field]
  have hS_SL : SturmLiouvilleOp α β (smoothExpansion U M ε) x =
      ∑ j ∈ Finset.range (M + 1), ε ^ j * SturmLiouvilleOp α β (U j) x := by
    have heq : smoothExpansion U M ε = fun t ↦ ∑ j ∈ Finset.range (M + 1), ε ^ j * U j t :=
      funext fun t ↦ smoothExpansion_def U M ε t
    rw [heq,
      sturmLiouvilleOp_sum _ _ hα.contDiffOn (fun j _ ↦ contDiffOn_const.mul (hU_cd j)) hx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sturmLiouvilleOp_def, sturmLiouvilleOp_def]
    have hmul_eq : (fun t : ℝ ↦ α t * deriv (fun s ↦ ε ^ j * U j s) t) =
        fun t : ℝ ↦ ε ^ j * (α t * deriv (U j) t) := by
      ext t; rw [deriv_const_mul_field]; ring
    rw [hmul_eq, deriv_const_mul_field]; ring
  have htele : FourthOrderOp ε α β (fun t ↦ u t - smoothExpansion U M ε t) x =
      -(ε ^ (M + 1) * iteratedDeriv 4 (U (M - 1)) x +
        ε ^ (M + 2) * iteratedDeriv 4 (U M) x) := by
    rw [hL_sub, hu_ode x hx, hS_op, hS_4, hS_SL, Finset.mul_sum]
    have hm_eq : M + 1 = (M - 1) + 2 := by omega
    have hsplit : ∑ j ∈ Finset.range (M + 1), ε ^ j * SturmLiouvilleOp α β (U j) x =
        f x - ∑ j ∈ Finset.range (M - 1), ε ^ (j + 2) * iteratedDeriv 4 (U j) x := by
      rw [hm_eq, Finset.sum_range_succ', Finset.sum_range_succ']
      have h0 : ε ^ 0 * SturmLiouvilleOp α β (U 0) x = f x := by
        rw [pow_zero, one_mul, hSL0 x hx]
      have h1 : ε ^ (0 + 1) * SturmLiouvilleOp α β (U (0 + 1)) x = 0 := by
        rw [Nat.zero_add, hSL1 x hx, mul_zero]
      have hrest :
          ∑ j ∈ Finset.range (M - 1),
            ε ^ (j + 1 + 1) * SturmLiouvilleOp α β (U (j + 1 + 1)) x =
          - ∑ j ∈ Finset.range (M - 1), ε ^ (j + 2) * iteratedDeriv 4 (U j) x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show j + 1 + 1 = j + 2 by omega, hSL2 (j + 2) (by omega) x hx, Nat.add_sub_cancel]
        ring
      rw [h0, h1, hrest]; ring
    have hsplit4 : ∑ j ∈ Finset.range (M + 1), ε ^ 2 * (ε ^ j * iteratedDeriv 4 (U j) x) =
        ∑ j ∈ Finset.range (M - 1), ε ^ (j + 2) * iteratedDeriv 4 (U j) x +
          ε ^ (M + 1) * iteratedDeriv 4 (U (M - 1)) x +
          ε ^ (M + 2) * iteratedDeriv 4 (U M) x := by
      conv_lhs => rw [hm_eq, Finset.sum_range_succ, Finset.sum_range_succ]
      have hcong : ∑ j ∈ Finset.range (M - 1), ε ^ 2 * (ε ^ j * iteratedDeriv 4 (U j) x) =
          ∑ j ∈ Finset.range (M - 1), ε ^ (j + 2) * iteratedDeriv 4 (U j) x := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]; ring
      rw [hcong, show M - 1 + 1 = M by omega,
        show ε ^ 2 * (ε ^ (M - 1) * iteratedDeriv 4 (U (M - 1)) x) =
          ε ^ (M + 1) * iteratedDeriv 4 (U (M - 1)) x by
            rw [show M + 1 = 2 + (M - 1) by omega, pow_add]; ring,
        show ε ^ 2 * (ε ^ M * iteratedDeriv 4 (U M) x) =
          ε ^ (M + 2) * iteratedDeriv 4 (U M) x by rw [pow_add]; ring]
    rw [hsplit, hsplit4]; ring
  have hterm_bd : ∀ j : ℕ, j ≤ M →
      ε ^ (j + 2) * |iteratedDeriv 4 (U j) x| ≤ 24 * C₀ * K₀ ^ 4 * (1 / Real.exp 1) ^ j := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : j ≤ M + 1)
    have h4_cont : ContinuousOn (iteratedDerivWithin 4 (U j) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      (hU_cd j).continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Icc zero_lt_one)
    have h4_eq : iteratedDeriv 4 (U j) x = iteratedDerivWithin 4 (U j) (Icc (0 : ℝ) 1) x :=
      (iteratedDeriv_eqOn_Ioo_and_abs_le (hU_cd j) 4).1 hx
    have h4fac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    have h4_bd : |iteratedDeriv 4 (U j) x| ≤
        C₀ * γstar ^ j * (a ^ (2 * j) * ((j : ℝ) ^ (2 * j) / (j.factorial : ℝ))) *
          K₀ ^ 4 * 24 := by
      rw [h4_eq]
      exact (abs_le_supNormI h4_cont (Ioo_subset_Icc_self hx)).trans
        ((hU_bd j 4).trans_eq (by rw [h4fac]; ring))
    have h_st :
        (j : ℝ) ^ (2 * j) / (j.factorial : ℝ) ≤ (Real.exp 1) ^ j * ((M : ℝ) + 1) ^ j := by
      rw [two_mul, pow_add, mul_div_right_comm]
      have h1 := pow_div_factorial_le_exp j
      have hexp_j : Real.exp (j : ℝ) = (Real.exp 1) ^ j := by
        rw [← Real.exp_nat_mul, mul_one]
      have h2 : (j : ℝ) ^ j ≤ ((M : ℝ) + 1) ^ j := pow_le_pow_left₀ (by positivity) hj_le j
      rw [hexp_j] at h1
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hpow_M : (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ j ≤ (1 / Real.exp 1) ^ j :=
      pow_le_pow_left₀ (by positivity) hM_cond j
    calc ε ^ (j + 2) * |iteratedDeriv 4 (U j) x|
        ≤ ε ^ 2 * ε ^ j *
            (C₀ * γstar ^ j * (a ^ (2 * j) * ((j : ℝ) ^ (2 * j) / (j.factorial : ℝ))) *
              K₀ ^ 4 * 24) := by
          rw [show j + 2 = 2 + j by omega, pow_add]; gcongr
      _ ≤ 1 ^ 2 * ε ^ j *
            (C₀ * γstar ^ j * ((a ^ 2) ^ j * ((Real.exp 1) ^ j * ((M : ℝ) + 1) ^ j)) *
              K₀ ^ 4 * 24) := by
          rw [← pow_mul a 2 j]; gcongr
      _ = 24 * C₀ * K₀ ^ 4 * (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ j := by
          rw [one_pow, mul_pow, mul_pow, mul_pow, mul_pow]; ring
      _ ≤ 24 * C₀ * K₀ ^ 4 * (1 / Real.exp 1) ^ j := by gcongr
  have h1 : ε ^ (M + 1) * |iteratedDeriv 4 (U (M - 1)) x| ≤
      24 * C₀ * K₀ ^ 4 * Real.exp 1 * Real.exp (-(M : ℝ)) := by
    have hle := hterm_bd (M - 1) (by omega)
    rw [show M - 1 + 2 = M + 1 by omega] at hle
    have hinv : (1 / Real.exp 1) ^ (M - 1) = Real.exp 1 * Real.exp (-(M : ℝ)) := by
      have hsucc : (M - 1) + 1 = M := by omega
      calc (1 / Real.exp 1) ^ (M - 1)
          = Real.exp 1 * (1 / Real.exp 1) ^ ((M - 1) + 1) := by
            rw [pow_succ']; field_simp [(Real.exp_pos 1).ne']
        _ = Real.exp 1 * Real.exp (-(M : ℝ)) := by
            rw [hsucc, div_pow, one_pow, ← Real.exp_nat_mul, mul_one, one_div, Real.exp_neg]
    exact hle.trans_eq (by rw [hinv]; ring)
  have h2 : ε ^ (M + 2) * |iteratedDeriv 4 (U M) x| ≤
      24 * C₀ * K₀ ^ 4 * Real.exp (-(M : ℝ)) := by
    have hle := hterm_bd M le_rfl
    have hinv : (1 / Real.exp 1) ^ M = Real.exp (-(M : ℝ)) := by
      rw [div_pow, one_pow, ← Real.exp_nat_mul, mul_one, one_div, Real.exp_neg]
    exact hle.trans_eq (by rw [hinv])
  rw [htele, abs_neg]
  calc |ε ^ (M + 1) * iteratedDeriv 4 (U (M - 1)) x + ε ^ (M + 2) * iteratedDeriv 4 (U M) x|
      ≤ ε ^ (M + 1) * |iteratedDeriv 4 (U (M - 1)) x| +
          ε ^ (M + 2) * |iteratedDeriv 4 (U M) x| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hε.le _),
          abs_of_nonneg (pow_nonneg hε.le _)]
    _ ≤ 24 * C₀ * K₀ ^ 4 * Real.exp 1 * Real.exp (-(M : ℝ)) +
          24 * C₀ * K₀ ^ 4 * Real.exp (-(M : ℝ)) := add_le_add h1 h2
    _ = 24 * (1 + Real.exp 1) * C₀ * K₀ ^ 4 * Real.exp (-(M : ℝ)) := by ring
    _ ≤ 24 * (1 + Real.exp 1) * C₀ * K₀ ^ 4 * Real.exp (-σ / ε) := by gcongr

end

end Papers.arxiv_2311_06849
