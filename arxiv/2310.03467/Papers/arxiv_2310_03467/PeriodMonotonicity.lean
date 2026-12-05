module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Period Monotonicity and Even-Kernel Nondegeneracy (arXiv:2310.03467)

This module proves from first principles (under standard Lean axioms) that for any non-constant
positive even $L$-periodic solution $\varphi \in C^2(\mathbb{R})$ of minimal period $L > 0$ to
$-\varphi'' + \omega \varphi - |\varphi|^\alpha \varphi = 0$ ($\alpha, \omega > 0$), the even
kernel of the linearized Hill operator $\mathcal{L}_1 = -\partial_x^2 + \omega - (\alpha + 1)
|\varphi|^\alpha$ is trivial (`ker_hillOp1_even_eq_zero_of_nonconstant`).

The proof proceeds via Chicone's monotonicity criterion for the period function of the normalized
Hamiltonian ODE $\psi'' = -V'(\psi)$ with potential
$V(z) = z^{\alpha+2}/(\alpha+2) - z^2/2 + \alpha/(2(\alpha+2))$:
1. We establish the strict positivity of the Chicone numerator
   $N(\alpha, z) = 6 V V''^2 - 3 V'^2 V'' - 2 V V' V'''$ for all $\alpha > 0$ and $z > 0$,
   $z \neq 1$ (`chicone_numerator_pos`), via four iterated exponential-damped integrations from
   $t = \log z = 0$.
2. We rescale to $\omega = 1$, prove conservation of energy and absence of interior critical points
   on $(0, L_1/2)$ by ODE uniqueness and reflection symmetry, and shift by $L_1/2$ if needed so
   that $\psi' > 0$ on $(0, L_1/2)$.
3. Given a nontrivial even periodic solution $v$ of $\mathcal{L}_1 v = 0$, we construct Chicone's
   explicit Lyapunov function $K$ on $[0, L_1/2]$, show $K' < 0$ on $(0, x_*) \cup (x_*, L_1/2)$
   and $K(0^+) = K((L_1/2)^-) = 0$ with matching finite left/right limits at $x_* = \psi^{-1}(1)$,
   yielding the contradiction $0 = K(0) > K(x_*) > K(L_1/2) = 0$.
-/

public section

noncomputable section

open Set Filter Topology

namespace Papers.arxiv_2310_03467

/-! ### 1. Chicone Potential and Numerator Inequality -/

/-- Normalized potential $V(z) = \frac{z^{q+2}}{q+2} - \frac{z^2}{2} + \frac{q}{2(q+2)}$ for the
Hamiltonian standing-wave ODE $\psi'' = -V'(\psi)$. -/
def chiconeV (q z : ℝ) : ℝ :=
  z ^ (q + 2) / (q + 2) - z ^ 2 / 2 + q / (2 * (q + 2))

/-- First derivative $V'(z) = z^{q+1} - z$ of `chiconeV`. -/
def chiconeV1 (q z : ℝ) : ℝ :=
  z ^ (q + 1) - z

/-- Second derivative $V''(z) = (q + 1) z^q - 1$ of `chiconeV`. -/
def chiconeV2 (q z : ℝ) : ℝ :=
  (q + 1) * z ^ q - 1

/-- Third derivative $V'''(z) = q (q + 1) z^{q-1}$ of `chiconeV`. -/
def chiconeV3 (q z : ℝ) : ℝ :=
  q * (q + 1) * z ^ (q - 1)

/-- Definitional formula for `chiconeV`. -/
@[simp]
theorem chiconeV_apply (q z : ℝ) :
    chiconeV q z = z ^ (q + 2) / (q + 2) - z ^ 2 / 2 + q / (2 * (q + 2)) := by
  rfl

/-- Definitional formula for `chiconeV1`. -/
@[simp]
theorem chiconeV1_apply (q z : ℝ) : chiconeV1 q z = z ^ (q + 1) - z := by
  rfl

/-- Definitional formula for `chiconeV2`. -/
@[simp]
theorem chiconeV2_apply (q z : ℝ) : chiconeV2 q z = (q + 1) * z ^ q - 1 := by
  rfl

/-- Definitional formula for `chiconeV3`. -/
@[simp]
theorem chiconeV3_apply (q z : ℝ) : chiconeV3 q z = q * (q + 1) * z ^ (q - 1) := by
  rfl

private lemma pos_and_neg_of_exp_deriv_pos {h k : ℝ → ℝ} {μ : ℝ}
    (h0 : h 0 = 0)
    (hderiv : ∀ t, HasDerivAt (fun s ↦ Real.exp (-μ * s) * h s) (Real.exp (-μ * t) * k t) t)
    (hk : ∀ t, t ≠ 0 → 0 < k t) :
    (∀ t, 0 < t → 0 < h t) ∧ (∀ t, t < 0 → h t < 0) := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-μ * s) * h s
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hF0 : F 0 = 0 := by simp [F, h0]
  have hmono_pos : StrictMonoOn F (Ici 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hFcont.continuousOn
    · intro t _; exact (hderiv t).hasDerivWithinAt
    · intro t ht; rw [interior_Ici] at ht; exact mul_pos (Real.exp_pos _) (hk t ht.ne')
  have hmono_neg : StrictMonoOn F (Iic 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic 0) hFcont.continuousOn
    · intro t _; exact (hderiv t).hasDerivWithinAt
    · intro t ht; rw [interior_Iic] at ht; exact mul_pos (Real.exp_pos _) (hk t ht.ne)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hlt : F 0 < F t := hmono_pos (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht.le ht
    rw [hF0] at hlt; exact (mul_pos_iff_of_pos_left (Real.exp_pos (-μ * t))).mp hlt
  · have hlt : F t < F 0 := hmono_neg ht.le (show (0 : ℝ) ∈ Iic 0 from le_rfl) ht
    rw [hF0] at hlt; nlinarith [Real.exp_pos (-μ * t)]

private lemma pos_of_exp_deriv_odd {h k : ℝ → ℝ} {μ : ℝ}
    (h0 : h 0 = 0)
    (hderiv : ∀ t, HasDerivAt (fun s ↦ Real.exp (-μ * s) * h s) (Real.exp (-μ * t) * k t) t)
    (hk_pos : ∀ t, 0 < t → 0 < k t) (hk_neg : ∀ t, t < 0 → k t < 0) :
    ∀ t, t ≠ 0 → 0 < h t := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-μ * s) * h s
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hF0 : F 0 = 0 := by simp [F, h0]
  have hmono_pos : StrictMonoOn F (Ici 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hFcont.continuousOn
    · intro t _; exact (hderiv t).hasDerivWithinAt
    · intro t ht; rw [interior_Ici] at ht; exact mul_pos (Real.exp_pos _) (hk_pos t ht)
  have hanti_neg : StrictAntiOn F (Iic 0) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic 0) hFcont.continuousOn
    · intro t _; exact (hderiv t).hasDerivWithinAt
    · intro t ht; rw [interior_Iic] at ht
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hk_neg t ht)
  intro t ht
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hFt : F 0 < F t := hanti_neg hlt.le (show (0 : ℝ) ∈ Iic 0 from le_rfl) hlt
    rw [hF0] at hFt; exact (mul_pos_iff_of_pos_left (Real.exp_pos (-μ * t))).mp hFt
  · have hFt : F 0 < F t := hmono_pos (show (0 : ℝ) ∈ Ici 0 from le_rfl) hgt.le hgt
    rw [hF0] at hFt; exact (mul_pos_iff_of_pos_left (Real.exp_pos (-μ * t))).mp hFt

private lemma hasDerivAt_exp_mul_sum {n : ℕ} (a lam : Fin n → ℝ) (μ t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-μ * s) * ∑ i, a i * Real.exp (lam i * s))
      (Real.exp (-μ * t) * ∑ i, a i * (lam i - μ) * Real.exp (lam i * t)) t := by
  have heq : (fun s ↦ Real.exp (-μ * s) * ∑ i, a i * Real.exp (lam i * s)) =
      fun s ↦ ∑ i, a i * Real.exp ((lam i - μ) * s) := by
    ext s; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hval : Real.exp (-μ * t) * ∑ i, a i * (lam i - μ) * Real.exp (lam i * t) =
      ∑ i, a i * (Real.exp ((lam i - μ) * t) * (lam i - μ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : Real.exp (-μ * t) * Real.exp (lam i * t) = Real.exp ((lam i - μ) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  rw [heq, hval]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have h1 : HasDerivAt (fun s ↦ (lam i - μ) * s) (lam i - μ) t := by
    simpa using (hasDerivAt_id t).const_mul (lam i - μ)
  exact h1.exp.const_mul (a i)

private lemma expSum_pos_of_four_thresholds {n : ℕ} (c lam : Fin n → ℝ) (μ₁ μ₂ μ₃ μ₄ : ℝ)
    (hm0 : ∑ i, c i = 0) (hm1 : ∑ i, c i * lam i = 0)
    (hm2 : ∑ i, c i * lam i ^ 2 = 0) (hm3 : ∑ i, c i * lam i ^ 3 = 0)
    (hpos : ∀ t, 0 < ∑ i, c i * (lam i - μ₁) * (lam i - μ₂) * (lam i - μ₃) * (lam i - μ₄) *
      Real.exp (lam i * t)) :
    ∀ t, t ≠ 0 → 0 < ∑ i, c i * Real.exp (lam i * t) := by
  let a1 : Fin n → ℝ := fun i ↦ c i * (lam i - μ₁)
  let a2 : Fin n → ℝ := fun i ↦ a1 i * (lam i - μ₂)
  let a3 : Fin n → ℝ := fun i ↦ a2 i * (lam i - μ₃)
  let g0 : ℝ → ℝ := fun t ↦ ∑ i, c i * Real.exp (lam i * t)
  let g1 : ℝ → ℝ := fun t ↦ ∑ i, a1 i * Real.exp (lam i * t)
  let g2 : ℝ → ℝ := fun t ↦ ∑ i, a2 i * Real.exp (lam i * t)
  let g3 : ℝ → ℝ := fun t ↦ ∑ i, a3 i * Real.exp (lam i * t)
  have hg0_zero : g0 0 = 0 := by simp [g0, hm0]
  have hg1_zero : g1 0 = 0 := by
    simp only [g1, a1, mul_zero, Real.exp_zero, mul_one]
    have hsplit : ∑ i, c i * (lam i - μ₁) = (∑ i, c i * lam i) - μ₁ * ∑ i, c i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hm1, hm0]; ring
  have hg2_zero : g2 0 = 0 := by
    simp only [g2, a2, a1, mul_zero, Real.exp_zero, mul_one]
    have hsplit : ∑ i, c i * (lam i - μ₁) * (lam i - μ₂) =
        (∑ i, c i * lam i ^ 2) - (μ₁ + μ₂) * (∑ i, c i * lam i) + μ₁ * μ₂ * ∑ i, c i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hm2, hm1, hm0]; ring
  have hg3_zero : g3 0 = 0 := by
    simp only [g3, a3, a2, a1, mul_zero, Real.exp_zero, mul_one]
    have hsplit : ∑ i, c i * (lam i - μ₁) * (lam i - μ₂) * (lam i - μ₃) =
        (∑ i, c i * lam i ^ 3) - (μ₁ + μ₂ + μ₃) * (∑ i, c i * lam i ^ 2) +
          (μ₁ * μ₂ + μ₁ * μ₃ + μ₂ * μ₃) * (∑ i, c i * lam i) - μ₁ * μ₂ * μ₃ * ∑ i, c i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hm3, hm2, hm1, hm0]; ring
  have hg3_sign := pos_and_neg_of_exp_deriv_pos hg3_zero
    (fun t ↦ hasDerivAt_exp_mul_sum a3 lam μ₄ t) (fun t _ ↦ hpos t)
  have hg2_pos := pos_of_exp_deriv_odd hg2_zero
    (fun t ↦ hasDerivAt_exp_mul_sum a2 lam μ₃ t) hg3_sign.1 hg3_sign.2
  have hg1_sign := pos_and_neg_of_exp_deriv_pos hg1_zero
    (fun t ↦ hasDerivAt_exp_mul_sum a1 lam μ₂ t) hg2_pos
  exact pos_of_exp_deriv_odd hg0_zero
    (fun t ↦ hasDerivAt_exp_mul_sum c lam μ₁ t) hg1_sign.1 hg1_sign.2

private lemma sum6_exp_pos {a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 l5 s : ℝ}
    (h0 : 0 < a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) :
    0 < a0 * Real.exp (l0 * s) + a1 * Real.exp (l1 * s) + a2 * Real.exp (l2 * s) +
        a3 * Real.exp (l3 * s) + a4 * Real.exp (l4 * s) + a5 * Real.exp (l5 * s) := by
  have e0 : 0 < a0 * Real.exp (l0 * s) := mul_pos h0 (Real.exp_pos _)
  have e1 : 0 ≤ a1 * Real.exp (l1 * s) := mul_nonneg h1 (Real.exp_pos _).le
  have e2 : 0 ≤ a2 * Real.exp (l2 * s) := mul_nonneg h2 (Real.exp_pos _).le
  have e3 : 0 ≤ a3 * Real.exp (l3 * s) := mul_nonneg h3 (Real.exp_pos _).le
  have e4 : 0 ≤ a4 * Real.exp (l4 * s) := mul_nonneg h4 (Real.exp_pos _).le
  have e5 : 0 ≤ a5 * Real.exp (l5 * s) := mul_nonneg h5 (Real.exp_pos _).le
  linarith

private lemma poly4_pos0 {x a b c d : ℝ} (h1 : x < a) (h2 : x < b) (h3 : x < c) (h4 : x < d) :
    0 < (x - a) * (x - b) * (x - c) * (x - d) := by
  rw [show (x - a) * (x - b) * (x - c) * (x - d) = (a - x) * (b - x) * (c - x) * (d - x) by ring]
  have := sub_pos.mpr h1; have := sub_pos.mpr h2; have := sub_pos.mpr h3; have := sub_pos.mpr h4
  positivity

private lemma poly4_neg1 {x a b c d : ℝ} (h1 : a < x) (h2 : x < b) (h3 : x < c) (h4 : x < d) :
    (x - a) * (x - b) * (x - c) * (x - d) < 0 := by
  have h : 0 < (x - a) * (b - x) * (c - x) * (d - x) := by
    have := sub_pos.mpr h1; have := sub_pos.mpr h2; have := sub_pos.mpr h3; have := sub_pos.mpr h4
    positivity
  linarith

private lemma poly4_pos2 {x a b c d : ℝ} (h1 : a < x) (h2 : b < x) (h3 : x < c) (h4 : x < d) :
    0 < (x - a) * (x - b) * (x - c) * (x - d) := by
  rw [show (x - a) * (x - b) * (x - c) * (x - d) = (x - a) * (x - b) * (c - x) * (d - x) by ring]
  have := sub_pos.mpr h1; have := sub_pos.mpr h2; have := sub_pos.mpr h3; have := sub_pos.mpr h4
  positivity

private lemma poly4_neg3 {x a b c d : ℝ} (h1 : a < x) (h2 : b < x) (h3 : c < x) (h4 : x < d) :
    (x - a) * (x - b) * (x - c) * (x - d) < 0 := by
  have h : 0 < (x - a) * (x - b) * (x - c) * (d - x) := by
    have := sub_pos.mpr h1; have := sub_pos.mpr h2; have := sub_pos.mpr h3; have := sub_pos.mpr h4
    positivity
  linarith

private lemma poly4_pos4 {x a b c d : ℝ} (h1 : a < x) (h2 : b < x) (h3 : c < x) (h4 : d < x) :
    0 < (x - a) * (x - b) * (x - c) * (x - d) := by
  have := sub_pos.mpr h1; have := sub_pos.mpr h2; have := sub_pos.mpr h3; have := sub_pos.mpr h4
  positivity

private lemma term_nonneg_of_pos_pos {k x a b c d : ℝ} (hk : 0 ≤ k)
    (hp : 0 < (x - a) * (x - b) * (x - c) * (x - d)) :
    0 ≤ k * (x - a) * (x - b) * (x - c) * (x - d) := by
  have := mul_nonneg hk hp.le; linarith

private lemma term_nonneg_of_neg_neg {k x a b c d : ℝ} (hk : k ≤ 0)
    (hp : (x - a) * (x - b) * (x - c) * (x - d) < 0) :
    0 ≤ k * (x - a) * (x - b) * (x - c) * (x - d) := by
  have := mul_nonneg_of_nonpos_of_nonpos hk hp.le; linarith

private lemma term_pos_of_pos_pos {k x a b c d : ℝ} (hk : 0 < k)
    (hp : 0 < (x - a) * (x - b) * (x - c) * (x - d)) :
    0 < k * (x - a) * (x - b) * (x - c) * (x - d) := by
  have := mul_pos hk hp; linarith

/-- Chicone's numerator inequality: for all $q > 0$ and $z > 0$ with $z \neq 1$,
$6 V(z) V''(z)^2 - 3 V'(z)^2 V''(z) - 2 V(z) V'(z) V'''(z) > 0$. -/
theorem chicone_numerator_pos {q z : ℝ} (hq : 0 < q) (hz : 0 < z) (hne : z ≠ 1) :
    0 < 6 * chiconeV q z * (chiconeV2 q z) ^ 2 - 3 * (chiconeV1 q z) ^ 2 * chiconeV2 q z -
      2 * chiconeV q z * chiconeV1 q z * chiconeV3 q z := by
  let t : ℝ := Real.log z
  have ht : t ≠ 0 := by
    intro ht0; apply hne; rw [← Real.exp_log hz]; simpa [t] using congrArg Real.exp ht0
  have hz_eq : z = Real.exp t := (Real.exp_log hz).symm
  let c : Fin 6 → ℝ := fun i ↦ match i with
    | 0 => 3 | 1 => -((q + 1) * (6 - q)) | 2 => (q + 1) * (2 * q + 3)
    | 3 => 1 - q ^ 2 | 4 => -(2 * q ^ 2 + q + 2) | 5 => q + 1
  let lam : Fin 6 → ℝ := fun i ↦ match i with
    | 0 => 0 | 1 => q | 2 => 2 * q | 3 => q + 2 | 4 => 2 * q + 2 | 5 => 3 * q + 2
  have hsum_eq : (q + 2) / q *
      (6 * chiconeV q z * (chiconeV2 q z) ^ 2 - 3 * (chiconeV1 q z) ^ 2 * chiconeV2 q z -
        2 * chiconeV q z * chiconeV1 q z * chiconeV3 q z) =
      ∑ i : Fin 6, c i * Real.exp (lam i * t) := by
    rw [Fin.sum_univ_six]
    simp only [chiconeV_apply, chiconeV1_apply, chiconeV2_apply, chiconeV3_apply, c, lam,
      zero_mul, Real.exp_zero, mul_one]
    have hA : z ^ q = Real.exp (q * t) := by
      rw [hz_eq, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm]
    have hB : z ^ (2 : ℕ) = Real.exp (2 * t) := by rw [hz_eq, ← Real.exp_nat_mul]; norm_num
    have hq2 : z ^ (q + 2) = Real.exp (q * t) * Real.exp (2 * t) := by
      rw [hz_eq, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, ← Real.exp_add]; congr 1; ring
    have hq1 : z ^ (q + 1) = Real.exp (q * t) * Real.exp t := by
      rw [hz_eq, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, ← Real.exp_add]; congr 1; ring
    have hqm1 : z ^ (q - 1) = Real.exp (q * t) / Real.exp t := by
      rw [hz_eq, Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, ← Real.exp_sub]; congr 1; ring
    have h2q : Real.exp (2 * q * t) = Real.exp (q * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hqp2 : Real.exp ((q + 2) * t) = Real.exp (q * t) * Real.exp (2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2qp2 : Real.exp ((2 * q + 2) * t) = Real.exp (q * t) ^ 2 * Real.exp (2 * t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h3qp2 : Real.exp ((3 * q + 2) * t) = Real.exp (q * t) ^ 3 * Real.exp (2 * t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h2t : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hq2_ne : q + 2 ≠ 0 := by linarith
    have hexp_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    rw [hA, hB, hq2, hq1, hqm1, h2q, hqp2, h2qp2, h3qp2, hz_eq, h2t]
    field_simp [hq.ne', hq2_ne, hexp_ne]; ring
  have hm0 : ∑ i : Fin 6, c i = 0 := by rw [Fin.sum_univ_six]; simp [c]; ring
  have hm1 : ∑ i : Fin 6, c i * lam i = 0 := by rw [Fin.sum_univ_six]; simp [c, lam]; ring
  have hm2 : ∑ i : Fin 6, c i * lam i ^ 2 = 0 := by rw [Fin.sum_univ_six]; simp [c, lam]; ring
  have hm3 : ∑ i : Fin 6, c i * lam i ^ 3 = 0 := by rw [Fin.sum_univ_six]; simp [c, lam]; ring
  have hc2 : 0 ≤ (q + 1) * (2 * q + 3) := by positivity
  have hc4 : -(2 * q ^ 2 + q + 2) ≤ 0 := by nlinarith
  have hc5 : 0 ≤ q + 1 := by linarith
  have hsum_pos : 0 < ∑ i : Fin 6, c i * Real.exp (lam i * t) := by
    by_cases hq1 : q ≤ 1
    · refine expSum_pos_of_four_thresholds c lam
        (q / 2) (3 * q / 2) (3 * q / 2 + 2) (5 * q / 2 + 2) hm0 hm1 hm2 hm3 (fun s ↦ ?_) t ht
      rw [Fin.sum_univ_six]; simp only [c, lam]
      exact sum6_exp_pos
        (term_pos_of_pos_pos (by norm_num) (poly4_pos0 (by linarith) (by linarith) (by linarith)
          (by linarith)))
        (term_nonneg_of_neg_neg (by nlinarith) (poly4_neg1 (by linarith) (by linarith) (by linarith)
          (by linarith)))
        (term_nonneg_of_pos_pos hc2 (poly4_pos2 (by linarith) (by linarith) (by linarith)
          (by linarith)))
        (term_nonneg_of_pos_pos (by nlinarith) (poly4_pos2 (by linarith) (by linarith) (by linarith)
          (by linarith)))
        (term_nonneg_of_neg_neg hc4 (poly4_neg3 (by linarith) (by linarith) (by linarith)
          (by linarith)))
        (term_nonneg_of_pos_pos hc5 (poly4_pos4 (by linarith) (by linarith) (by linarith)
          (by linarith)))
    · push Not at hq1
      by_cases hq2 : q < 2
      · refine expSum_pos_of_four_thresholds c lam
          (q / 2) (3 * q / 2) (3 * q / 2 + 1) (5 * q / 2 + 2) hm0 hm1 hm2 hm3 (fun s ↦ ?_) t ht
        rw [Fin.sum_univ_six]; simp only [c, lam]
        exact sum6_exp_pos
          (term_pos_of_pos_pos (by norm_num) (poly4_pos0 (by linarith) (by linarith) (by linarith)
            (by linarith)))
          (term_nonneg_of_neg_neg (by nlinarith) (poly4_neg1 (by linarith) (by linarith)
            (by linarith) (by linarith)))
          (term_nonneg_of_pos_pos hc2 (poly4_pos2 (by linarith) (by linarith) (by linarith)
            (by linarith)))
          (term_nonneg_of_neg_neg (by nlinarith) (poly4_neg3 (by linarith) (by linarith)
            (by linarith) (by linarith)))
          (term_nonneg_of_neg_neg hc4 (poly4_neg3 (by linarith) (by linarith) (by linarith)
            (by linarith)))
          (term_nonneg_of_pos_pos hc5 (poly4_pos4 (by linarith) (by linarith) (by linarith)
            (by linarith)))
      · push Not at hq2
        rcases eq_or_lt_of_le hq2 with rfl | hq2_lt
        · refine expSum_pos_of_four_thresholds c lam 1 3 5 7 hm0 hm1 hm2 hm3 (fun s ↦ ?_) t ht
          rw [Fin.sum_univ_six]; simp only [c, lam, zero_mul, Real.exp_zero, mul_one]
          have heq : 3 * (0 - 1) * (0 - 3) * (0 - 5) * (0 - 7) +
              -((2 + 1) * (6 - 2)) * (2 - 1) * (2 - 3) * (2 - 5) * (2 - 7) * Real.exp (2 * s) +
              (2 + 1) * (2 * 2 + 3) * (2 * 2 - 1) * (2 * 2 - 3) * (2 * 2 - 5) * (2 * 2 - 7) *
                Real.exp (2 * 2 * s) +
              (1 - 2 ^ 2) * (2 + 2 - 1) * (2 + 2 - 3) * (2 + 2 - 5) * (2 + 2 - 7) *
                Real.exp ((2 + 2) * s) +
              -(2 * 2 ^ 2 + 2 + 2) * (2 * 2 + 2 - 1) * (2 * 2 + 2 - 3) * (2 * 2 + 2 - 5) *
                (2 * 2 + 2 - 7) * Real.exp ((2 * 2 + 2) * s) +
              (2 + 1) * (3 * 2 + 2 - 1) * (3 * 2 + 2 - 3) * (3 * 2 + 2 - 5) * (3 * 2 + 2 - 7) *
                Real.exp ((3 * 2 + 2) * s) =
              315 + 180 * Real.exp (2 * s) + 162 * Real.exp (4 * s) + 180 * Real.exp (6 * s) +
                315 * Real.exp (8 * s) := by
            rw [show (2 : ℝ) * 2 * s = 4 * s by ring, show ((2 : ℝ) + 2) * s = 4 * s by ring,
              show (2 * (2 : ℝ) + 2) * s = 6 * s by ring,
              show (3 * (2 : ℝ) + 2) * s = 8 * s by ring]; ring
          rw [heq]; positivity
        · by_cases hq6 : q ≤ 6
          · refine expSum_pos_of_four_thresholds c lam
              (q / 2) (3 * q / 2 + 1) (2 * q + 1) (5 * q / 2 + 2) hm0 hm1 hm2 hm3
              (fun s ↦ ?_) t ht
            rw [Fin.sum_univ_six]; simp only [c, lam]
            exact sum6_exp_pos
              (term_pos_of_pos_pos (by norm_num) (poly4_pos0 (by linarith) (by linarith)
                (by linarith) (by linarith)))
              (term_nonneg_of_neg_neg (by nlinarith) (poly4_neg1 (by linarith) (by linarith)
                (by linarith) (by linarith)))
              (term_nonneg_of_pos_pos hc2 (poly4_pos2 (by linarith) (by linarith) (by linarith)
                (by linarith)))
              (term_nonneg_of_neg_neg (by nlinarith) (poly4_neg1 (by linarith) (by linarith)
                (by linarith) (by linarith)))
              (term_nonneg_of_neg_neg hc4 (poly4_neg3 (by linarith) (by linarith) (by linarith)
                (by linarith)))
              (term_nonneg_of_pos_pos hc5 (poly4_pos4 (by linarith) (by linarith) (by linarith)
                (by linarith)))
          · push Not at hq6
            refine expSum_pos_of_four_thresholds c lam
              (q + 1) (3 * q / 2 + 1) (2 * q + 1) (5 * q / 2 + 2) hm0 hm1 hm2 hm3
              (fun s ↦ ?_) t ht
            rw [Fin.sum_univ_six]; simp only [c, lam]
            exact sum6_exp_pos
              (term_pos_of_pos_pos (by norm_num) (poly4_pos0 (by linarith) (by linarith)
                (by linarith) (by linarith)))
              (term_nonneg_of_pos_pos (by nlinarith) (poly4_pos0 (by linarith) (by linarith)
                (by linarith) (by linarith)))
              (term_nonneg_of_pos_pos hc2 (poly4_pos2 (by linarith) (by linarith) (by linarith)
                (by linarith)))
              (term_nonneg_of_neg_neg (by nlinarith) (poly4_neg1 (by linarith) (by linarith)
                (by linarith) (by linarith)))
              (term_nonneg_of_neg_neg hc4 (poly4_neg3 (by linarith) (by linarith) (by linarith)
                (by linarith)))
              (term_nonneg_of_pos_pos hc5 (poly4_pos4 (by linarith) (by linarith) (by linarith)
                (by linarith)))
  rw [← hsum_eq] at hsum_pos
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < (q + 2) / q)).mp hsum_pos

/-! ### 2. Calculus Properties and Limits of the Chicone Potential -/

private lemma hasDerivAt_chiconeV {q z : ℝ} (hq : 0 < q) (hz : 0 < z) :
    HasDerivAt (chiconeV q) (chiconeV1 q z) z := by
  rw [show chiconeV q = fun y ↦ y ^ (q + 2) / (q + 2) - y ^ 2 / 2 + q / (2 * (q + 2)) from
    funext (chiconeV_apply q)]
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (q + 2)) ((q + 2) * z ^ (q + 2 - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
  have h := ((h1.div_const (q + 2)).fun_sub (h2.div_const 2)).add_const (q / (2 * (q + 2)))
  convert h using 1
  simp only [chiconeV1_apply]
  have hq2 : q + 2 ≠ 0 := by linarith
  rw [show q + 2 - 1 = q + 1 by ring]; field_simp [hq2]; ring

private lemma hasDerivAt_chiconeV1 {q z : ℝ} (hz : 0 < z) :
    HasDerivAt (chiconeV1 q) (chiconeV2 q z) z := by
  rw [show chiconeV1 q = fun y ↦ y ^ (q + 1) - y from funext (chiconeV1_apply q)]
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (q + 1)) ((q + 1) * z ^ (q + 1 - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have h := h1.fun_sub (hasDerivAt_id z)
  rwa [add_sub_cancel_right, ← chiconeV2_apply] at h

private lemma hasDerivAt_chiconeV2 {q z : ℝ} (hz : 0 < z) :
    HasDerivAt (chiconeV2 q) (chiconeV3 q z) z := by
  rw [show chiconeV2 q = fun y ↦ (q + 1) * y ^ q - 1 from funext (chiconeV2_apply q)]
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ q) (q * z ^ (q - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have h := (h1.const_mul (q + 1)).sub_const 1
  convert h using 1
  simp only [chiconeV3_apply]; ring

private lemma chiconeV_one {q : ℝ} (hq : 0 < q) : chiconeV q 1 = 0 := by
  simp only [chiconeV_apply, Real.one_rpow, one_pow]
  have hq2 : q + 2 ≠ 0 := by linarith
  field_simp [hq2]; ring

private lemma chiconeV1_one (q : ℝ) : chiconeV1 q 1 = 0 := by simp [chiconeV1_apply]
private lemma chiconeV2_one (q : ℝ) : chiconeV2 q 1 = q := by simp [chiconeV2_apply]
private lemma chiconeV3_one (q : ℝ) : chiconeV3 q 1 = q * (q + 1) := by simp [chiconeV3_apply]

private lemma chiconeV1_neg_of_lt_one {q z : ℝ} (hq : 0 < q) (hz : 0 < z) (hz1 : z < 1) :
    chiconeV1 q z < 0 := by
  simp only [chiconeV1_apply]
  have hpow : z ^ q < 1 := Real.rpow_lt_one hz.le hz1 hq
  rw [Real.rpow_add hz, Real.rpow_one]; nlinarith

private lemma chiconeV1_pos_of_one_lt {q z : ℝ} (hq : 0 < q) (hz1 : 1 < z) :
    0 < chiconeV1 q z := by
  simp only [chiconeV1_apply]
  have hz : 0 < z := by linarith
  have hpow : 1 < z ^ q := Real.one_lt_rpow hz1 hq
  rw [Real.rpow_add hz, Real.rpow_one]; nlinarith

private lemma chiconeV1_ne_zero {q z : ℝ} (hq : 0 < q) (hz : 0 < z) (hne : z ≠ 1) :
    chiconeV1 q z ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (chiconeV1_neg_of_lt_one hq hz hlt).ne
  · exact (chiconeV1_pos_of_one_lt hq hgt).ne'

private lemma strictAntiOn_chiconeV_Ioc {q : ℝ} (hq : 0 < q) :
    StrictAntiOn (chiconeV q) (Ioc 0 1) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 1)
  · intro z hz; exact (hasDerivAt_chiconeV hq hz.1).continuousAt.continuousWithinAt
  · intro z hz; rw [interior_Ioc] at hz; exact (hasDerivAt_chiconeV hq hz.1).hasDerivWithinAt
  · intro z hz; rw [interior_Ioc] at hz; exact chiconeV1_neg_of_lt_one hq hz.1 hz.2

private lemma strictMonoOn_chiconeV_Ici {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (chiconeV q) (Ici 1) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
  · intro z hz
    exact (hasDerivAt_chiconeV hq (lt_of_lt_of_le zero_lt_one hz)).continuousAt.continuousWithinAt
  · intro z hz; rw [interior_Ici] at hz
    exact (hasDerivAt_chiconeV hq (lt_trans zero_lt_one hz)).hasDerivWithinAt
  · intro z hz; rw [interior_Ici] at hz; exact chiconeV1_pos_of_one_lt hq hz

private lemma tendsto_chiconeV_div_V1_sq {q : ℝ} (hq : 0 < q) :
    Tendsto (fun z ↦ chiconeV q z / (chiconeV1 q z) ^ 2) (𝓝[≠] 1) (𝓝 (1 / (2 * q))) := by
  have hpos_ev : ∀ᶠ z in 𝓝[≠] (1 : ℝ), 0 < z := nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hne_ev : ∀ᶠ z in 𝓝[≠] (1 : ℝ), z ≠ 1 := self_mem_nhdsWithin
  have hV2_cont : ContinuousAt (chiconeV2 q) 1 := (hasDerivAt_chiconeV2 zero_lt_one).continuousAt
  have hV2_pos_ev : ∀ᶠ z in 𝓝[≠] (1 : ℝ), 0 < chiconeV2 q z :=
    nhdsWithin_le_nhds (hV2_cont.eventually (Ioi_mem_nhds (by rw [chiconeV2_one]; exact hq)))
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f' := chiconeV1 q) (g' := fun z ↦ 2 * chiconeV1 q z * chiconeV2 q z) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hpos_ev] with z hz; exact hasDerivAt_chiconeV hq hz
  · filter_upwards [hpos_ev] with z hz
    have h := (hasDerivAt_chiconeV1 (q := q) hz).pow 2
    convert h using 1; ring
  · filter_upwards [hpos_ev, hne_ev, hV2_pos_ev] with z hz hne hV2
    exact mul_ne_zero (mul_ne_zero two_ne_zero (chiconeV1_ne_zero hq hz hne)) hV2.ne'
  · rw [← chiconeV_one hq]
    exact (hasDerivAt_chiconeV hq zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · have hcont : ContinuousAt (fun z ↦ (chiconeV1 q z) ^ 2) 1 :=
      ((hasDerivAt_chiconeV1 zero_lt_one).pow 2).continuousAt
    rw [← show (chiconeV1 q 1) ^ 2 = 0 by rw [chiconeV1_one]; ring]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hdiv_ev : (fun z ↦ chiconeV1 q z / (2 * chiconeV1 q z * chiconeV2 q z)) =ᶠ[𝓝[≠] 1]
        fun z ↦ 1 / (2 * chiconeV2 q z) := by
      filter_upwards [hpos_ev, hne_ev] with z hz hne
      have hv1 : chiconeV1 q z ≠ 0 := chiconeV1_ne_zero hq hz hne
      field_simp [hv1]
    rw [tendsto_congr' hdiv_ev]
    have hlim : Tendsto (fun z ↦ 1 / (2 * chiconeV2 q z)) (𝓝 1) (𝓝 (1 / (2 * chiconeV2 q 1))) :=
      tendsto_const_nhds.div (hV2_cont.tendsto.const_mul 2) (by rw [chiconeV2_one]; positivity)
    rw [chiconeV2_one] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds

private lemma tendsto_chiconeV_div_V1 {q : ℝ} (hq : 0 < q) :
    Tendsto (fun z ↦ chiconeV q z / chiconeV1 q z) (𝓝[≠] 1) (𝓝 0) := by
  have hpos_ev : ∀ᶠ z in 𝓝[≠] (1 : ℝ), 0 < z := nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hne_ev : ∀ᶠ z in 𝓝[≠] (1 : ℝ), z ≠ 1 := self_mem_nhdsWithin
  have heq : (fun z ↦ chiconeV q z / chiconeV1 q z) =ᶠ[𝓝[≠] 1]
      fun z ↦ (chiconeV q z / (chiconeV1 q z) ^ 2) * chiconeV1 q z := by
    filter_upwards [hpos_ev, hne_ev] with z hz hne
    have hv1 : chiconeV1 q z ≠ 0 := chiconeV1_ne_zero hq hz hne
    field_simp [hv1]
  rw [tendsto_congr' heq]
  have hV1 : Tendsto (chiconeV1 q) (𝓝[≠] 1) (𝓝 0) := by
    rw [← chiconeV1_one q]
    exact (hasDerivAt_chiconeV1 zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa using (tendsto_chiconeV_div_V1_sq hq).mul hV1

private lemma tendsto_chiconeG_at_one {q : ℝ} (hq : 0 < q) :
    Tendsto
      (fun z ↦ ((chiconeV1 q z) ^ 2 - 2 * chiconeV q z * chiconeV2 q z) / (chiconeV1 q z) ^ 3)
      (𝓝[≠] 1) (𝓝 (-(q + 1) / (3 * q))) := by
  have hpos_ev : ∀ᶠ z in 𝓝[≠] (1 : ℝ), 0 < z := nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hne_ev : ∀ᶠ z in 𝓝[≠] (1 : ℝ), z ≠ 1 := self_mem_nhdsWithin
  have hV2_cont : ContinuousAt (chiconeV2 q) 1 := (hasDerivAt_chiconeV2 zero_lt_one).continuousAt
  have hV3_cont : ContinuousAt (chiconeV3 q) 1 :=
    ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl one_ne_zero)).continuousAt).const_mul
      (q * (q + 1))
  have hV2_pos_ev : ∀ᶠ z in 𝓝[≠] (1 : ℝ), 0 < chiconeV2 q z :=
    nhdsWithin_le_nhds (hV2_cont.eventually (Ioi_mem_nhds (by rw [chiconeV2_one]; exact hq)))
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun z ↦ -2 * chiconeV q z * chiconeV3 q z)
    (g' := fun z ↦ 3 * (chiconeV1 q z) ^ 2 * chiconeV2 q z) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hpos_ev] with z hz
    have h1 := (hasDerivAt_chiconeV1 (q := q) hz).pow 2
    have h2 := ((hasDerivAt_chiconeV hq hz).const_mul 2).fun_mul (hasDerivAt_chiconeV2 (q := q) hz)
    convert h1.fun_sub h2 using 1; ring
  · filter_upwards [hpos_ev] with z hz
    have h := (hasDerivAt_chiconeV1 (q := q) hz).pow 3
    convert h using 1
  · filter_upwards [hpos_ev, hne_ev, hV2_pos_ev] with z hz hne hV2
    have hv1 : chiconeV1 q z ≠ 0 := chiconeV1_ne_zero hq hz hne
    positivity
  · have hcont : ContinuousAt (fun z ↦ (chiconeV1 q z) ^ 2 - 2 * chiconeV q z * chiconeV2 q z) 1 :=
      (((hasDerivAt_chiconeV1 zero_lt_one).pow 2).continuousAt).sub
        ((((hasDerivAt_chiconeV hq zero_lt_one).continuousAt).const_mul 2).mul hV2_cont)
    rw [← show (chiconeV1 q 1) ^ 2 - 2 * chiconeV q 1 * chiconeV2 q 1 = 0 by
      rw [chiconeV1_one, chiconeV_one hq]; ring]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hcont : ContinuousAt (fun z ↦ (chiconeV1 q z) ^ 3) 1 :=
      ((hasDerivAt_chiconeV1 zero_lt_one).pow 3).continuousAt
    rw [← show (chiconeV1 q 1) ^ 3 = 0 by rw [chiconeV1_one]; ring]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have heq : (fun z ↦ (-2 * chiconeV q z * chiconeV3 q z) /
        (3 * (chiconeV1 q z) ^ 2 * chiconeV2 q z)) =ᶠ[𝓝[≠] 1]
        fun z ↦ (-2 * chiconeV3 q z / (3 * chiconeV2 q z)) *
          (chiconeV q z / (chiconeV1 q z) ^ 2) := by
      filter_upwards [hpos_ev, hne_ev, hV2_pos_ev] with z hz hne hV2
      have hv1 : chiconeV1 q z ≠ 0 := chiconeV1_ne_zero hq hz hne
      field_simp [hv1, hV2.ne']
    rw [tendsto_congr' heq]
    have hfac : Tendsto (fun z ↦ -2 * chiconeV3 q z / (3 * chiconeV2 q z)) (𝓝[≠] 1)
        (𝓝 (-2 * (q * (q + 1)) / (3 * q))) := by
      have hlim : Tendsto (fun z ↦ -2 * chiconeV3 q z / (3 * chiconeV2 q z)) (𝓝 1)
          (𝓝 (-2 * chiconeV3 q 1 / (3 * chiconeV2 q 1))) :=
        (hV3_cont.tendsto.const_mul (-2)).div (hV2_cont.tendsto.const_mul 3)
          (by rw [chiconeV2_one]; positivity)
      rw [chiconeV3_one, chiconeV2_one] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    convert hfac.mul (tendsto_chiconeV_div_V1_sq hq) using 1
    field_simp [hq.ne']

/-! ### 3. Elementary Second-Order ODE Uniqueness and Parity Helpers -/

private lemma secondOrder_ode_unique_zero_ge {u : ℝ → ℝ} {M x₀ : ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hM : 0 ≤ M) (hbound : ∀ x, |deriv (deriv u) x| ≤ M * |u x|)
    (h0 : u x₀ = 0) (h0' : deriv u x₀ = 0) :
    ∀ x, x₀ ≤ x → u x = 0 := by
  let C : ℝ := 1 + M
  let E : ℝ → ℝ := fun t ↦ u t ^ 2 + deriv u t ^ 2
  let F : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * E t
  have hF_deriv : ∀ t, HasDerivAt F
      (Real.exp (-C * t) * (2 * u t * deriv u t + 2 * deriv u t * deriv (deriv u) t - C * E t))
      t := by
    intro t
    have hexp : HasDerivAt (fun s ↦ Real.exp (-C * s)) (Real.exp (-C * t) * (-C)) t := by
      have hlin : HasDerivAt (fun s ↦ -C * s) (-C) t := by
        simpa using (hasDerivAt_id t).const_mul (-C)
      exact hlin.exp
    have hE : HasDerivAt E (2 * u t * deriv u t + 2 * deriv u t * deriv (deriv u) t) t := by
      have h1 : HasDerivAt (fun s ↦ u s ^ 2) (2 * u t ^ 1 * deriv u t) t := (hu t).hasDerivAt.pow 2
      have h2 : HasDerivAt (fun s ↦ deriv u s ^ 2) (2 * deriv u t ^ 1 * deriv (deriv u) t) t :=
        (hu' t).hasDerivAt.pow 2
      simpa [pow_one] using h1.fun_add h2
    convert hexp.fun_mul hE using 1; ring
  have hF_anti : Antitone F := by
    apply antitone_of_deriv_nonpos (fun t ↦ (hF_deriv t).differentiableAt)
    intro t; rw [(hF_deriv t).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have h1 : 2 * u t * deriv u t ≤ 2 * |u t| * |deriv u t| := by
      calc 2 * u t * deriv u t ≤ |2 * u t * deriv u t| := le_abs_self _
        _ = 2 * |u t| * |deriv u t| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 * deriv u t * deriv (deriv u) t ≤ 2 * M * |u t| * |deriv u t| := by
      calc 2 * deriv u t * deriv (deriv u) t ≤ |2 * deriv u t * deriv (deriv u) t| := le_abs_self _
        _ = 2 * |deriv u t| * |deriv (deriv u) t| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |deriv u t| * (M * |u t|) :=
          mul_le_mul_of_nonneg_left (hbound t) (by positivity)
        _ = 2 * M * |u t| * |deriv u t| := by ring
    have h3 : 2 * |u t| * |deriv u t| ≤ u t ^ 2 + deriv u t ^ 2 := by
      nlinarith [sq_nonneg (|u t| - |deriv u t|), sq_abs (u t), sq_abs (deriv u t)]
    have h4 : 2 * C * |u t| * |deriv u t| ≤ C * E t := by
      rw [show 2 * C * |u t| * |deriv u t| = C * (2 * |u t| * |deriv u t|) by ring]
      exact mul_le_mul_of_nonneg_left h3 (by linarith)
    have hsum : 2 * u t * deriv u t + 2 * deriv u t * deriv (deriv u) t ≤
        2 * C * |u t| * |deriv u t| := by
      rw [show 2 * C * |u t| * |deriv u t| =
        2 * |u t| * |deriv u t| + 2 * M * |u t| * |deriv u t| by dsimp [C]; ring]
      linarith
    linarith
  intro x hx
  have hFx_le : F x ≤ 0 := by rw [← show F x₀ = 0 by simp [F, E, h0, h0']]; exact hF_anti hx
  have hEx_le : E x ≤ 0 := by nlinarith [Real.exp_pos (-C * x)]
  have hsq : u x ^ 2 ≤ 0 := by have := sq_nonneg (deriv u x); dsimp [E] at hEx_le; linarith
  exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

/-- Uniqueness for a linear-growth second-order ODE: if $u \in C^1(\mathbb{R})$ has differentiable
derivative satisfying $|u''(x)| \le M |u(x)|$ everywhere for some $M \ge 0$, with $u(x_0) = 0$
and $u'(x_0) = 0$, then $u$ vanishes identically on $\mathbb{R}$. -/
theorem secondOrder_ode_unique_zero {u : ℝ → ℝ} {M x₀ : ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hM : 0 ≤ M) (hbound : ∀ x, |deriv (deriv u) x| ≤ M * |u x|)
    (h0 : u x₀ = 0) (h0' : deriv u x₀ = 0) :
    ∀ x, u x = 0 := by
  intro x
  rcases le_total x₀ x with hge | hle
  · exact secondOrder_ode_unique_zero_ge hu hu' hM hbound h0 h0' x hge
  · let w : ℝ → ℝ := fun t ↦ u (2 * x₀ - t)
    have hlin : ∀ t, HasDerivAt (fun s ↦ 2 * x₀ - s) (-1) t := fun t ↦ by
      simpa using (hasDerivAt_const t (2 * x₀)).fun_sub (hasDerivAt_id t)
    have hw_deriv : ∀ t, HasDerivAt w (-deriv u (2 * x₀ - t)) t := fun t ↦ by
      have h := (hu (2 * x₀ - t)).hasDerivAt.comp t (hlin t)
      simpa [w, Function.comp_def] using h
    have hw_deriv_eq : deriv w = fun t ↦ -deriv u (2 * x₀ - t) :=
      funext fun t ↦ (hw_deriv t).deriv
    have hw2_deriv : ∀ t, HasDerivAt (deriv w) (deriv (deriv u) (2 * x₀ - t)) t := by
      intro t; rw [hw_deriv_eq]
      have h := ((hu' (2 * x₀ - t)).hasDerivAt.comp t (hlin t)).fun_neg
      simpa [Function.comp_def] using h
    have hwb : ∀ t, |deriv (deriv w) t| ≤ M * |w t| := by
      intro t; rw [(hw2_deriv t).deriv]; exact hbound (2 * x₀ - t)
    have hwx : w (2 * x₀ - x) = 0 :=
      secondOrder_ode_unique_zero_ge (x₀ := x₀) (fun t ↦ (hw_deriv t).differentiableAt)
        (fun t ↦ (hw2_deriv t).differentiableAt) hM hwb
        (by simp [w, two_mul, h0]) (by simp [hw_deriv_eq, two_mul, h0'])
        (2 * x₀ - x) (by linarith)
    simpa [w] using hwx

private lemma deriv_even_eq_neg {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (heven : ∀ x, f (-x) = f x) (x : ℝ) :
    deriv f (-x) = -deriv f x := by
  have h1 : HasDerivAt (fun s ↦ f (-s)) (-deriv f (-x)) x := by
    have h := (hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    simpa [Function.comp_def] using h
  rw [show (fun s ↦ f (-s)) = f from funext heven] at h1
  have := h1.deriv; linarith

private lemma deriv_periodic {f : ℝ → ℝ} {L : ℝ} (hper : Function.Periodic f L) :
    Function.Periodic (deriv f) L := fun x ↦ by
  have h := deriv_comp_add_const f L x
  rw [show (fun s ↦ f (s + L)) = f from funext hper] at h
  exact h.symm

private lemma deriv_even_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (heven : ∀ x, f (-x) = f x) : deriv f 0 = 0 := by
  have h := deriv_even_eq_neg hf heven 0; rw [neg_zero] at h; linarith

private lemma deriv_even_half_period {f : ℝ → ℝ} {L : ℝ} (hf : Differentiable ℝ f)
    (heven : ∀ x, f (-x) = f x) (hper : Function.Periodic f L) :
    deriv f (L / 2) = 0 := by
  have h1 := deriv_even_eq_neg hf heven (L / 2)
  have h2 := deriv_periodic hper (-(L / 2))
  rw [show -(L / 2) + L = L / 2 by ring] at h2; linarith

private lemma periodic_continuous_pos_bounds {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : Continuous f) (hper : Function.Periodic f L) (hpos : ∀ x, 0 < f x) :
    ∃ m M, 0 < m ∧ ∀ x, m ≤ f x ∧ f x ≤ M := by
  have hne : (Icc (0 : ℝ) L).Nonempty := ⟨0, left_mem_Icc.mpr hL.le⟩
  obtain ⟨x_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf.continuousOn
  obtain ⟨x_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf.continuousOn
  refine ⟨f x_min, f x_max, hpos x_min, fun x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ hL x
  rw [hxy]; exact ⟨hmin ⟨hy.1, hy.2.le⟩, hmax ⟨hy.1, hy.2.le⟩⟩

private lemma chiconeV1_lipschitz_on_Icc {α m M : ℝ} (hα : 0 < α) (hm : 0 < m) :
    ∃ K, 0 ≤ K ∧ ∀ z₁ ∈ Icc m M, ∀ z₂ ∈ Icc m M,
      |chiconeV1 α z₁ - chiconeV1 α z₂| ≤ K * |z₁ - z₂| := by
  let K : ℝ := (α + 1) * max m M ^ α + 1
  have hmax : 0 ≤ max m M := le_trans hm.le (le_max_left m M)
  refine ⟨K, by dsimp [K]; positivity, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hbound : ∀ z ∈ Icc m M, ‖chiconeV2 α z‖ ≤ K := by
    intro z hz; rw [Real.norm_eq_abs, chiconeV2_apply]
    have hz_pos : 0 < z := lt_of_lt_of_le hm hz.1
    have hpow : z ^ α ≤ max m M ^ α :=
      Real.rpow_le_rpow hz_pos.le (le_trans hz.2 (le_max_right m M)) hα.le
    calc |(α + 1) * z ^ α - 1| ≤ |(α + 1) * z ^ α| + |1| := abs_sub _ _
      _ = (α + 1) * z ^ α + 1 := by rw [abs_of_nonneg (by positivity), abs_one]
      _ ≤ (α + 1) * max m M ^ α + 1 := by nlinarith
  have hderiv : ∀ z ∈ Icc m M, HasDerivWithinAt (chiconeV1 α) (chiconeV2 α z) (Icc m M) z :=
    fun z hz ↦ (hasDerivAt_chiconeV1 (lt_of_lt_of_le hm hz.1)).hasDerivWithinAt
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc m M) hz₂ hz₁

private lemma sign_const_on_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Ioo a b)
    (hf : Continuous f) (hne : ∀ x ∈ Ioo a b, f x ≠ 0) :
    (0 < f c → ∀ x ∈ Ioo a b, 0 < f x) ∧ (f c < 0 → ∀ x ∈ Ioo a b, f x < 0) := by
  refine ⟨fun hpos x hx ↦ ?_, fun hneg x hx ↦ ?_⟩
  · by_contra hle; push Not at hle
    rcases le_total x c with h | h
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc h hf.continuousOn ⟨hle, hpos.le⟩
      exact hne y ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 hc.2⟩ hy0
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' h hf.continuousOn ⟨hle, hpos.le⟩
      exact hne y ⟨lt_of_lt_of_le hc.1 hy.1, lt_of_le_of_lt hy.2 hx.2⟩ hy0
  · by_contra hge; push Not at hge
    rcases le_total x c with h | h
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' h hf.continuousOn ⟨hneg.le, hge⟩
      exact hne y ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 hc.2⟩ hy0
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc h hf.continuousOn ⟨hneg.le, hge⟩
      exact hne y ⟨lt_of_lt_of_le hc.1 hy.1, lt_of_le_of_lt hy.2 hx.2⟩ hy0

/-! ### 4. Normalized Nondegeneracy via Chicone's Lyapunov Function -/

private lemma tendsto_chiconeK_at_critical {α E x₀ : ℝ} {ψ w : ℝ → ℝ}
    (hα : 0 < α) (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ))
    (hw : Differentiable ℝ w) (hψ_pos : 0 < ψ x₀) (hψ_ne1 : ψ x₀ ≠ 1)
    (hψ'_0 : deriv ψ x₀ = 0) (hψ''_0 : deriv (deriv ψ) x₀ = -chiconeV1 α (ψ x₀))
    (hE_0 : chiconeV α (ψ x₀) = E)
    (hw_0 : w x₀ = 2 / chiconeV1 α (ψ x₀)) (hw'_0 : deriv w x₀ = 0) :
    Tendsto
      (fun x ↦
        (E * w x - 2 * chiconeV α (ψ x) / chiconeV1 α (ψ x)) / deriv ψ x -
          ((chiconeV1 α (ψ x)) ^ 2 - 2 * chiconeV α (ψ x) * chiconeV2 α (ψ x)) /
            (chiconeV1 α (ψ x)) ^ 3 * deriv ψ x)
      (𝓝[≠] x₀) (𝓝 0) := by
  have hv1_ne : chiconeV1 α (ψ x₀) ≠ 0 := chiconeV1_ne_zero hα hψ_pos hψ_ne1
  let N₀ : ℝ → ℝ := fun x ↦ E * w x - 2 * chiconeV α (ψ x) / chiconeV1 α (ψ x)
  have hN₀_zero : N₀ x₀ = 0 := by simp only [N₀, hw_0, hE_0]; ring
  have hN₀_deriv : HasDerivAt N₀ 0 x₀ := by
    have h1 : HasDerivAt (fun x ↦ E * w x) (E * deriv w x₀) x₀ := (hw x₀).hasDerivAt.const_mul E
    have hV : HasDerivAt (fun x ↦ chiconeV α (ψ x)) (chiconeV1 α (ψ x₀) * deriv ψ x₀) x₀ :=
      (hasDerivAt_chiconeV hα hψ_pos).comp x₀ (hψ x₀).hasDerivAt
    have hV1 : HasDerivAt (fun x ↦ chiconeV1 α (ψ x)) (chiconeV2 α (ψ x₀) * deriv ψ x₀) x₀ :=
      (hasDerivAt_chiconeV1 (q := α) hψ_pos).comp x₀ (hψ x₀).hasDerivAt
    convert h1.fun_sub ((hV.const_mul 2).fun_div hV1 hv1_ne) using 1
    simp [hw'_0, hψ'_0]
  have hterm1 : Tendsto (fun x ↦ N₀ x / deriv ψ x) (𝓝[≠] x₀) (𝓝 0) := by
    have hslopeN := hasDerivAt_iff_tendsto_slope.mp hN₀_deriv
    have hslopeP : Tendsto (slope (deriv ψ) x₀) (𝓝[≠] x₀) (𝓝 (-chiconeV1 α (ψ x₀))) := by
      rw [← hψ''_0]; exact hasDerivAt_iff_tendsto_slope.mp (hψ' x₀).hasDerivAt
    have hdiv := hslopeN.div hslopeP (neg_ne_zero.mpr hv1_ne)
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
    simp only [Pi.div_apply, slope_def_field, hN₀_zero, hψ'_0, sub_zero]; field_simp [hsub]
  have hterm2 : Tendsto
      (fun x ↦ ((chiconeV1 α (ψ x)) ^ 2 - 2 * chiconeV α (ψ x) * chiconeV2 α (ψ x)) /
        (chiconeV1 α (ψ x)) ^ 3 * deriv ψ x) (𝓝[≠] x₀) (𝓝 0) := by
    have hψ_cont : ContinuousAt ψ x₀ := (hψ x₀).continuousAt
    have hV_cont : ContinuousAt (fun x ↦ chiconeV α (ψ x)) x₀ :=
      (hasDerivAt_chiconeV hα hψ_pos).continuousAt.comp hψ_cont
    have hV1_cont : ContinuousAt (fun x ↦ chiconeV1 α (ψ x)) x₀ :=
      (hasDerivAt_chiconeV1 hψ_pos).continuousAt.comp hψ_cont
    have hV2_cont : ContinuousAt (fun x ↦ chiconeV2 α (ψ x)) x₀ :=
      (hasDerivAt_chiconeV2 hψ_pos).continuousAt.comp hψ_cont
    have hg_cont : ContinuousAt
        (fun x ↦ ((chiconeV1 α (ψ x)) ^ 2 - 2 * chiconeV α (ψ x) * chiconeV2 α (ψ x)) /
          (chiconeV1 α (ψ x)) ^ 3) x₀ :=
      ((hV1_cont.pow 2).sub ((hV_cont.const_mul 2).mul hV2_cont)).div (hV1_cont.pow 3)
        (pow_ne_zero 3 hv1_ne)
    have hp_tend : Tendsto (deriv ψ) (𝓝[≠] x₀) (𝓝 0) := by
      rw [← hψ'_0]; exact (hψ' x₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hp_tend
  simpa [N₀] using hterm1.sub hterm2

private lemma hasDerivAt_chiconeK {α E x : ℝ} {ψ w : ℝ → ℝ}
    (hα : 0 < α) (hψ : DifferentiableAt ℝ ψ x) (hψ' : DifferentiableAt ℝ (deriv ψ) x)
    (hw : DifferentiableAt ℝ w x) (hψ_pos : 0 < ψ x) (hψ_ne1 : ψ x ≠ 1) (hp_ne : deriv ψ x ≠ 0)
    (hψ_ode : deriv (deriv ψ) x = -chiconeV1 α (ψ x))
    (hE : (deriv ψ x) ^ 2 / 2 + chiconeV α (ψ x) = E)
    (hW : deriv w x * deriv ψ x + w x * chiconeV1 α (ψ x) = 2) :
    HasDerivAt
      (fun s ↦
        (E * w s - 2 * chiconeV α (ψ s) / chiconeV1 α (ψ s)) / deriv ψ s -
          ((chiconeV1 α (ψ s)) ^ 2 - 2 * chiconeV α (ψ s) * chiconeV2 α (ψ s)) /
            (chiconeV1 α (ψ s)) ^ 3 * deriv ψ s)
      (-(6 * chiconeV α (ψ x) * (chiconeV2 α (ψ x)) ^ 2 -
          3 * (chiconeV1 α (ψ x)) ^ 2 * chiconeV2 α (ψ x) -
          2 * chiconeV α (ψ x) * chiconeV1 α (ψ x) * chiconeV3 α (ψ x)) /
        (chiconeV1 α (ψ x)) ^ 4 * (deriv ψ x) ^ 2) x := by
  have hv1_ne : chiconeV1 α (ψ x) ≠ 0 := chiconeV1_ne_zero hα hψ_pos hψ_ne1
  have hV : HasDerivAt (fun s ↦ chiconeV α (ψ s)) (chiconeV1 α (ψ x) * deriv ψ x) x :=
    (hasDerivAt_chiconeV hα hψ_pos).comp x hψ.hasDerivAt
  have hV1 : HasDerivAt (fun s ↦ chiconeV1 α (ψ s)) (chiconeV2 α (ψ x) * deriv ψ x) x :=
    (hasDerivAt_chiconeV1 (q := α) hψ_pos).comp x hψ.hasDerivAt
  have hV2 : HasDerivAt (fun s ↦ chiconeV2 α (ψ s)) (chiconeV3 α (ψ x) * deriv ψ x) x :=
    (hasDerivAt_chiconeV2 (q := α) hψ_pos).comp x hψ.hasDerivAt
  have hp : HasDerivAt (deriv ψ) (-chiconeV1 α (ψ x)) x := by rw [← hψ_ode]; exact hψ'.hasDerivAt
  have hT1 := ((hw.hasDerivAt.const_mul E).fun_sub ((hV.const_mul 2).fun_div hV1 hv1_ne)).fun_div
    hp hp_ne
  have hg_num := (hV1.pow 2).fun_sub ((hV.const_mul 2).fun_mul hV2)
  have hg := hg_num.fun_div (hV1.pow 3) (pow_ne_zero 3 hv1_ne)
  convert hT1.fun_sub (hg.fun_mul hp) using 1
  simp only [Pi.pow_apply]
  have hE_eq : E = (deriv ψ x) ^ 2 / 2 + chiconeV α (ψ x) := hE.symm
  have hw'_eq : deriv w x = (2 - w x * chiconeV1 α (ψ x)) / deriv ψ x := by
    field_simp [hp_ne]; linarith
  rw [hE_eq, hw'_eq]; field_simp [hv1_ne, hp_ne]; ring

private lemma strictAntiOn_Icc_of_tendsto {a b la lb : ℝ} {K : ℝ → ℝ}
    (hab : a < b) (hfa : Tendsto K (𝓝[≠] a) (𝓝 la)) (hfb : Tendsto K (𝓝[≠] b) (𝓝 lb))
    (hfderiv : ∀ x ∈ Ioo a b, ∃ d < 0, HasDerivAt K d x) :
    lb < la := by
  let g : ℝ → ℝ := fun x ↦ if x = a then la else if x = b then lb else K x
  have hga : g a = la := by simp [g]
  have hgb : g b = lb := by simp [g, hab.ne']
  have hgeq : ∀ x ∈ Ioo a b, g x = K x := fun x hx ↦ by simp [g, hx.1.ne', hx.2.ne]
  have hg_cont : ContinuousOn g (Icc a b) := by
    intro x hx
    by_cases hxa : x = a
    · rw [hxa, ContinuousWithinAt, hga]
      have hnhds : 𝓝[Icc a b] a = pure a ⊔ 𝓝[Ioo a b] a := by
        rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hab))]
        have hinter : Iio b ∩ Icc a b = insert a (Ioo a b) := by
          ext y; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_insert_iff, mem_Ioo]
          refine ⟨fun ⟨h2, h1, _⟩ ↦ h1.eq_or_lt.imp Eq.symm fun h ↦ ⟨h, h2⟩, ?_⟩
          rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hab, le_rfl, hab.le⟩
          · exact ⟨h2, h1.le, h2.le⟩
        rw [hinter, nhdsWithin_insert]
      rw [hnhds, tendsto_sup]
      refine ⟨by simpa [hga] using tendsto_pure_nhds g a, ?_⟩
      rw [tendsto_congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hgeq y hy)]
      exact hfa.mono_left (nhdsWithin_mono a fun y hy ↦ hy.1.ne')
    · by_cases hxb : x = b
      · rw [hxb, ContinuousWithinAt, hgb]
        have hnhds : 𝓝[Icc a b] b = pure b ⊔ 𝓝[Ioo a b] b := by
          rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hab))]
          have hinter : Ioi a ∩ Icc a b = insert b (Ioo a b) := by
            ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_insert_iff, mem_Ioo]
            refine ⟨fun ⟨h1, _, h2⟩ ↦ h2.eq_or_lt.imp id fun h ↦ ⟨h1, h⟩, ?_⟩
            rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hab, hab.le, le_rfl⟩
            · exact ⟨h1, h1.le, h2.le⟩
          rw [hinter, nhdsWithin_insert]
        rw [hnhds, tendsto_sup]
        refine ⟨by simpa [hgb] using tendsto_pure_nhds g b, ?_⟩
        rw [tendsto_congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hgeq y hy)]
        exact hfb.mono_left (nhdsWithin_mono b fun y hy ↦ hy.2.ne)
      · have hmem : x ∈ Ioo a b := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
        obtain ⟨_, _, hd⟩ := hfderiv x hmem
        have hev : g =ᶠ[𝓝 x] K :=
          Filter.eventually_of_mem (Ioo_mem_nhds hmem.1 hmem.2) fun y hy ↦ hgeq y hy
        exact (hd.congr_of_eventuallyEq hev).continuousAt.continuousWithinAt
  have hg_anti : StrictAntiOn g (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) hg_cont
    intro x hx; rw [interior_Icc] at hx
    obtain ⟨d, hd_neg, hd⟩ := hfderiv x hx
    have hev : g =ᶠ[𝓝 x] K :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hgeq y hy
    rw [(hd.congr_of_eventuallyEq hev).deriv]; exact hd_neg
  have hlt := hg_anti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  rwa [hga, hgb] at hlt

private lemma ker_hillOp1_even_normalized_increasing {L α : ℝ} (hL : 0 < L) (hα : 0 < α)
    {ψ w : ℝ → ℝ} (hψ_c2 : ContDiff ℝ 2 ψ) (hψ_per : Function.Periodic ψ L)
    (hψ_even : ∀ x, ψ (-x) = ψ x) (hψ_pos : ∀ x, 0 < ψ x)
    (hψ_ode : ∀ x, deriv (deriv ψ) x = -chiconeV1 α (ψ x))
    (hψ_inc : ∀ x ∈ Ioo 0 (L / 2), 0 < deriv ψ x)
    (hw_c2 : ContDiff ℝ 2 w) (hw_per : Function.Periodic w L)
    (hw_even : ∀ x, w (-x) = w x)
    (hw_ode : ∀ x, deriv (deriv w) x = -chiconeV2 α (ψ x) * w x) :
    ∀ x, w x = 0 := by
  have hψ_diff : Differentiable ℝ ψ := hψ_c2.differentiable (by norm_num)
  have hψ'_diff : Differentiable ℝ (deriv ψ) := hψ_c2.differentiable_deriv_two
  have hw_diff : Differentiable ℝ w := hw_c2.differentiable (by norm_num)
  have hw'_diff : Differentiable ℝ (deriv w) := hw_c2.differentiable_deriv_two
  have hψ'_0 : deriv ψ 0 = 0 := deriv_even_zero hψ_diff hψ_even
  have hψ'_half : deriv ψ (L / 2) = 0 := deriv_even_half_period hψ_diff hψ_even hψ_per
  have hw'_0 : deriv w 0 = 0 := deriv_even_zero hw_diff hw_even
  have hw'_half : deriv w (L / 2) = 0 := deriv_even_half_period hw_diff hw_even hw_per
  -- Conservation of energy
  let E : ℝ := chiconeV α (ψ 0)
  have hEnergy : ∀ x, (deriv ψ x) ^ 2 / 2 + chiconeV α (ψ x) = E := by
    let Ef : ℝ → ℝ := fun x ↦ (deriv ψ x) ^ 2 / 2 + chiconeV α (ψ x)
    have hEf_deriv : ∀ x, HasDerivAt Ef 0 x := fun x ↦ by
      have h1 := ((hψ'_diff x).hasDerivAt.pow 2).div_const 2
      have h2 := (hasDerivAt_chiconeV hα (hψ_pos x)).comp x (hψ_diff x).hasDerivAt
      have h12 : HasDerivAt Ef _ x := h1.fun_add h2
      convert h12 using 1
      rw [hψ_ode x]; norm_num; ring
    have hconst : ∀ x, Ef x = Ef 0 := fun x ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hEf_deriv s).differentiableAt)
        (fun s ↦ (hEf_deriv s).deriv) x 0
    intro x; simpa [Ef, E, hψ'_0] using hconst x
  -- Monotonicity of ψ on [0, L/2] and unique x_* ∈ (0, L/2) with ψ(x_*) = 1
  have hψ_mono : StrictMonoOn ψ (Icc 0 (L / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (L / 2)) hψ_diff.continuous.continuousOn
    intro x hx; rw [interior_Icc] at hx; exact hψ_inc x hx
  have hψ0_lt_half : ψ 0 < ψ (L / 2) :=
    hψ_mono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hE_half : chiconeV α (ψ (L / 2)) = E := by simpa [hψ'_half] using hEnergy (L / 2)
  have hψ0_lt_one : ψ 0 < 1 := by
    by_contra hge; push Not at hge
    have := strictMonoOn_chiconeV_Ici hα hge (le_trans hge hψ0_lt_half.le) hψ0_lt_half
    linarith
  have hone_lt_ψhalf : 1 < ψ (L / 2) := by
    by_contra hle; push Not at hle
    have := strictAntiOn_chiconeV_Ioc hα ⟨hψ_pos 0, le_trans hψ0_lt_half.le hle⟩
      ⟨hψ_pos (L / 2), hle⟩ hψ0_lt_half
    linarith
  obtain ⟨x_star, hx_star_mem, hψ_xstar⟩ :=
    intermediate_value_Icc (by linarith : (0 : ℝ) ≤ L / 2) hψ_diff.continuous.continuousOn
      ⟨hψ0_lt_one.le, hone_lt_ψhalf.le⟩
  have hx_star_pos : 0 < x_star := lt_of_le_of_ne hx_star_mem.1 (by rintro rfl; linarith)
  have hx_star_lt : x_star < L / 2 := lt_of_le_of_ne hx_star_mem.2 (by rintro rfl; linarith)
  -- Suppose for contradiction that w is not identically zero
  by_contra hwnz
  obtain ⟨m, M, hm_pos, hbounds⟩ :=
    periodic_continuous_pos_bounds hL hψ_diff.continuous hψ_per hψ_pos
  have hw0_ne : w 0 ≠ 0 := by
    intro hw0; apply hwnz
    let Kw : ℝ := (α + 1) * max m M ^ α + 1
    have hmax : 0 ≤ max m M := le_trans hm_pos.le (le_max_left m M)
    have hKw : 0 ≤ Kw := by dsimp [Kw]; positivity
    refine secondOrder_ode_unique_zero (x₀ := 0) hw_diff hw'_diff hKw (fun x ↦ ?_) hw0 hw'_0
    rw [hw_ode x, abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [chiconeV2_apply]
    have hpow : ψ x ^ α ≤ max m M ^ α :=
      Real.rpow_le_rpow (hψ_pos x).le (le_trans (hbounds x).2 (le_max_right m M)) hα.le
    calc |(α + 1) * ψ x ^ α - 1| ≤ |(α + 1) * ψ x ^ α| + |1| := abs_sub _ _
      _ = (α + 1) * ψ x ^ α + 1 := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (hψ_pos x).le _)), abs_one]
      _ ≤ Kw := by dsimp [Kw]; nlinarith
  -- Rescale w so that u(0) = 2 / V'(ψ(0))
  have hv1_0_ne : chiconeV1 α (ψ 0) ≠ 0 := chiconeV1_ne_zero hα (hψ_pos 0) hψ0_lt_one.ne
  have hv1_half_ne : chiconeV1 α (ψ (L / 2)) ≠ 0 :=
    chiconeV1_ne_zero hα (hψ_pos (L / 2)) hone_lt_ψhalf.ne'
  let sc : ℝ := 2 / (chiconeV1 α (ψ 0) * w 0)
  let u : ℝ → ℝ := fun x ↦ sc * w x
  have hu_diff : Differentiable ℝ u := hw_diff.const_mul sc
  have hu_deriv_eq : deriv u = fun x ↦ sc * deriv w x :=
    funext fun x ↦ deriv_const_mul sc (hw_diff x)
  have hu'_diff : Differentiable ℝ (deriv u) := by rw [hu_deriv_eq]; exact hw'_diff.const_mul sc
  have hu_0 : u 0 = 2 / chiconeV1 α (ψ 0) := by simp only [u, sc]; field_simp [hv1_0_ne, hw0_ne]
  have hu'_0 : deriv u 0 = 0 := by simp [hu_deriv_eq, hw'_0]
  have hu'_half : deriv u (L / 2) = 0 := by simp [hu_deriv_eq, hw'_half]
  have hu_ode : ∀ x, deriv (deriv u) x = -chiconeV2 α (ψ x) * u x := fun x ↦ by
    rw [hu_deriv_eq, deriv_const_mul sc (hw'_diff x), hw_ode x]; dsimp [u]; ring
  -- Constant Wronskian W(x) = 2
  have hW : ∀ x, deriv u x * deriv ψ x + u x * chiconeV1 α (ψ x) = 2 := by
    let Wf : ℝ → ℝ := fun x ↦ deriv u x * deriv ψ x - u x * deriv (deriv ψ) x
    have hWf_deriv : ∀ x, HasDerivAt Wf 0 x := fun x ↦ by
      have hψ3 : HasDerivAt (deriv (deriv ψ)) (-(chiconeV2 α (ψ x) * deriv ψ x)) x := by
        rw [show deriv (deriv ψ) = fun s ↦ -chiconeV1 α (ψ s) from funext hψ_ode]
        exact ((hasDerivAt_chiconeV1 (q := α) (hψ_pos x)).comp x (hψ_diff x).hasDerivAt).fun_neg
      have h1 := (hu'_diff x).hasDerivAt.fun_mul (hψ'_diff x).hasDerivAt
      have h2 := (hu_diff x).hasDerivAt.fun_mul hψ3
      convert h1.fun_sub h2 using 1; rw [hu_ode x]; ring
    have hconst : ∀ x, Wf x = Wf 0 := fun x ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hWf_deriv s).differentiableAt)
        (fun s ↦ (hWf_deriv s).deriv) x 0
    intro x; have hx := hconst x
    simp only [Wf, hψ_ode, hu'_0, hψ'_0, hu_0] at hx
    have hW0 : 0 * 0 - 2 / chiconeV1 α (ψ 0) * -chiconeV1 α (ψ 0) = 2 := by
      field_simp [hv1_0_ne]; ring
    linarith
  have hu_half : u (L / 2) = 2 / chiconeV1 α (ψ (L / 2)) := by
    have h := hW (L / 2); rw [hu'_half, hψ'_half, mul_zero, zero_add] at h
    field_simp [hv1_half_ne]; linarith
  -- Chicone's Lyapunov function K, its limits, and its strictly negative derivative
  let K : ℝ → ℝ := fun x ↦
    (E * u x - 2 * chiconeV α (ψ x) / chiconeV1 α (ψ x)) / deriv ψ x -
      ((chiconeV1 α (ψ x)) ^ 2 - 2 * chiconeV α (ψ x) * chiconeV2 α (ψ x)) /
        (chiconeV1 α (ψ x)) ^ 3 * deriv ψ x
  let Lstar : ℝ := E * u x_star / deriv ψ x_star + (α + 1) / (3 * α) * deriv ψ x_star
  have hK_xstar : Tendsto K (𝓝[≠] x_star) (𝓝 Lstar) := by
    have hp_star_pos : 0 < deriv ψ x_star := hψ_inc x_star ⟨hx_star_pos, hx_star_lt⟩
    have hψ_tend : Tendsto ψ (𝓝[≠] x_star) (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · rw [← hψ_xstar]
        exact (hψ_diff x_star).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx_star_pos hx_star_lt),
          self_mem_nhdsWithin] with x hx hne
        change ψ x ≠ 1; rw [← hψ_xstar]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hψ_mono ⟨hx.1.le, hx.2.le⟩ hx_star_mem hlt).ne
        · exact (hψ_mono hx_star_mem ⟨hx.1.le, hx.2.le⟩ hgt).ne'
    have hVV1 := (tendsto_chiconeV_div_V1 hα).comp hψ_tend
    have hG := (tendsto_chiconeG_at_one hα).comp hψ_tend
    have hu_tend := (hu_diff x_star).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {x_star}ᶜ))
    have hp_tend := (hψ'_diff x_star).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {x_star}ᶜ))
    have hsub := (((hu_tend.const_mul E).sub (hVV1.const_mul 2)).div hp_tend
      hp_star_pos.ne').sub (hG.mul hp_tend)
    have hlim : (E * u x_star - 2 * 0) / deriv ψ x_star - -(α + 1) / (3 * α) * deriv ψ x_star =
        Lstar := by dsimp [Lstar]; ring
    rw [hlim] at hsub
    exact hsub.congr fun x ↦ by simp only [Pi.div_apply, Function.comp_def]; dsimp [K]; ring
  have hK_0 : Tendsto K (𝓝[≠] 0) (𝓝 0) :=
    tendsto_chiconeK_at_critical hα hψ_diff hψ'_diff hu_diff (hψ_pos 0) hψ0_lt_one.ne
      hψ'_0 (hψ_ode 0) rfl hu_0 hu'_0
  have hK_half : Tendsto K (𝓝[≠] (L / 2)) (𝓝 0) :=
    tendsto_chiconeK_at_critical hα hψ_diff hψ'_diff hu_diff (hψ_pos (L / 2)) hone_lt_ψhalf.ne'
      hψ'_half (hψ_ode (L / 2)) hE_half hu_half hu'_half
  have hK_deriv_neg : ∀ x ∈ Ioo 0 (L / 2), x ≠ x_star → ∃ d < 0, HasDerivAt K d x := by
    intro x hx hne
    have hψ_ne1 : ψ x ≠ 1 := by
      rw [← hψ_xstar]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hψ_mono ⟨hx.1.le, hx.2.le⟩ hx_star_mem hlt).ne
      · exact (hψ_mono hx_star_mem ⟨hx.1.le, hx.2.le⟩ hgt).ne'
    have hp_pos : 0 < deriv ψ x := hψ_inc x hx
    refine ⟨-(6 * chiconeV α (ψ x) * (chiconeV2 α (ψ x)) ^ 2 -
        3 * (chiconeV1 α (ψ x)) ^ 2 * chiconeV2 α (ψ x) -
        2 * chiconeV α (ψ x) * chiconeV1 α (ψ x) * chiconeV3 α (ψ x)) /
      (chiconeV1 α (ψ x)) ^ 4 * (deriv ψ x) ^ 2, ?_, ?_⟩
    · have hnum := chicone_numerator_pos hα (hψ_pos x) hψ_ne1
      have hv1_sq : 0 < (chiconeV1 α (ψ x)) ^ 2 :=
        sq_pos_of_ne_zero (chiconeV1_ne_zero hα (hψ_pos x) hψ_ne1)
      have hden : 0 < (chiconeV1 α (ψ x)) ^ 4 := by
        rw [show (chiconeV1 α (ψ x)) ^ 4 = ((chiconeV1 α (ψ x)) ^ 2) ^ 2 by ring]; positivity
      have hdiv : 0 < (6 * chiconeV α (ψ x) * (chiconeV2 α (ψ x)) ^ 2 -
          3 * (chiconeV1 α (ψ x)) ^ 2 * chiconeV2 α (ψ x) -
          2 * chiconeV α (ψ x) * chiconeV1 α (ψ x) * chiconeV3 α (ψ x)) /
          (chiconeV1 α (ψ x)) ^ 4 * (deriv ψ x) ^ 2 := by positivity
      rw [neg_div, neg_mul]; linarith
    · exact hasDerivAt_chiconeK hα (hψ_diff x) (hψ'_diff x) (hu_diff x) (hψ_pos x) hψ_ne1
        hp_pos.ne' (hψ_ode x) (hEnergy x) (hW x)
  have hLstar_neg : Lstar < 0 := strictAntiOn_Icc_of_tendsto hx_star_pos hK_0 hK_xstar fun x hx ↦
    hK_deriv_neg x ⟨hx.1, lt_trans hx.2 hx_star_lt⟩ hx.2.ne
  have hLstar_pos : 0 < Lstar := strictAntiOn_Icc_of_tendsto hx_star_lt hK_xstar hK_half fun x hx ↦
    hK_deriv_neg x ⟨lt_trans hx_star_pos hx.1, hx.2⟩ hx.1.ne'
  linarith

/-! ### 5. Main Nondegeneracy Theorem -/

/-- For any non-constant positive even $L$-periodic $C^2$ solution $\varphi$ of minimal period
$L > 0$ to $-\varphi'' + \omega \varphi - |\varphi|^\alpha \varphi = 0$ ($\alpha, \omega > 0$),
every even $L$-periodic $C^2$ solution $v$ of the linearized Hill equation
$-v'' + (\omega - (\alpha + 1) |\varphi|^\alpha) v = 0$ vanishes identically. -/
theorem ker_hillOp1_even_eq_zero_of_nonconstant
    {L α ω : ℝ} (hL : 0 < L) (hα : 0 < α) (hω : 0 < ω)
    {φ : ℝ → ℝ} (hφ_c2 : ContDiff ℝ 2 φ) (hφ_per : Function.Periodic φ L)
    (hφ_even : ∀ x, φ (-x) = φ x) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_ode : ∀ x, -(deriv (deriv φ) x) + ω * φ x - |φ x| ^ α * φ x = 0)
    (hφ_min : ∀ T, 0 < T → T < L → ¬ Function.Periodic φ T)
    {v : ℝ → ℝ} (hv_c2 : ContDiff ℝ 2 v) (hv_per : Function.Periodic v L)
    (hv_even : ∀ x, v (-x) = v x)
    (hv_ode : ∀ x, -(deriv (deriv v) x) + (ω - (α + 1) * |φ x| ^ α) * v x = 0) :
    ∀ x, v x = 0 := by
  -- Step 1: Rescale to ω = 1
  let s : ℝ := Real.sqrt ω
  have hs : 0 < s := Real.sqrt_pos.mpr hω
  have hs_sq : s ^ 2 = ω := Real.sq_sqrt hω.le
  let c : ℝ := ω ^ (-1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos hω _
  have hc_pow : c ^ α = ω⁻¹ := by
    dsimp [c]; rw [← Real.rpow_mul hω.le, show -1 / α * α = -1 by field_simp [hα.ne'],
      Real.rpow_neg_one]
  let L₁ : ℝ := L * s
  have hL₁ : 0 < L₁ := mul_pos hL hs
  let ψ : ℝ → ℝ := fun x ↦ c * φ (x / s)
  let w : ℝ → ℝ := fun x ↦ v (x / s)
  have hψ_c2 : ContDiff ℝ 2 ψ := contDiff_const.mul (hφ_c2.comp (contDiff_id.div_const s))
  have hw_c2 : ContDiff ℝ 2 w := hv_c2.comp (contDiff_id.div_const s)
  have hψ_per : Function.Periodic ψ L₁ := fun x ↦ by
    simp only [ψ, L₁]; rw [show (x + L * s) / s = x / s + L by field_simp [hs.ne'], hφ_per]
  have hw_per : Function.Periodic w L₁ := fun x ↦ by
    simp only [w, L₁]; rw [show (x + L * s) / s = x / s + L by field_simp [hs.ne'], hv_per]
  have hψ_even : ∀ x, ψ (-x) = ψ x := fun x ↦ by simp only [ψ, neg_div, hφ_even]
  have hw_even : ∀ x, w (-x) = w x := fun x ↦ by simp only [w, neg_div, hv_even]
  have hψ_pos : ∀ x, 0 < ψ x := fun x ↦ mul_pos hc (hφ_pos (x / s))
  have hψ_min : ∀ T, 0 < T → T < L₁ → ¬ Function.Periodic ψ T := by
    intro T hT hTL hper
    apply hφ_min (T / s) (div_pos hT hs) ((div_lt_iff₀ hs).mpr hTL)
    intro x; have h1 : ψ (x * s + T) = ψ (x * s) := hper (x * s)
    simp only [ψ] at h1
    rw [show (x * s + T) / s = x + T / s by field_simp [hs.ne'],
      show x * s / s = x by field_simp [hs.ne']] at h1
    exact mul_left_cancel₀ hc.ne' h1
  have hφ_diff : Differentiable ℝ φ := hφ_c2.differentiable (by norm_num)
  have hφ'_diff : Differentiable ℝ (deriv φ) := hφ_c2.differentiable_deriv_two
  have hv_diff : Differentiable ℝ v := hv_c2.differentiable (by norm_num)
  have hv'_diff : Differentiable ℝ (deriv v) := hv_c2.differentiable_deriv_two
  have hψ_deriv : deriv ψ = fun x ↦ c / s * deriv φ (x / s) := by
    ext x
    have hlin : HasDerivAt (fun t ↦ t / s) (1 / s) x := (hasDerivAt_id x).div_const s
    have h2 : HasDerivAt ψ (c * (deriv φ (x / s) * (1 / s))) x :=
      ((hφ_diff (x / s)).hasDerivAt.comp x hlin).const_mul c
    rw [h2.deriv]; ring
  have hψ_ode : ∀ x, deriv (deriv ψ) x = -chiconeV1 α (ψ x) := by
    intro x; rw [hψ_deriv]
    have hlin : HasDerivAt (fun t ↦ t / s) (1 / s) x := (hasDerivAt_id x).div_const s
    have h2 : HasDerivAt (fun t ↦ c / s * deriv φ (t / s))
        (c / s * (deriv (deriv φ) (x / s) * (1 / s))) x :=
      ((hφ'_diff (x / s)).hasDerivAt.comp x hlin).const_mul (c / s)
    rw [h2.deriv]
    have hode := hφ_ode (x / s); rw [abs_of_pos (hφ_pos (x / s))] at hode
    have hd2 : deriv (deriv φ) (x / s) = ω * φ (x / s) - φ (x / s) ^ α * φ (x / s) := by linarith
    rw [hd2, chiconeV1_apply]
    have hpow : ψ x ^ (α + 1) = c / ω * (φ (x / s) ^ α * φ (x / s)) := by
      simp only [ψ]
      rw [Real.rpow_add (mul_pos hc (hφ_pos (x / s))), Real.rpow_one,
        Real.mul_rpow hc.le (hφ_pos (x / s)).le, hc_pow]; ring
    rw [hpow, show c / s * ((ω * φ (x / s) - φ (x / s) ^ α * φ (x / s)) * (1 / s)) =
      c / s ^ 2 * (ω * φ (x / s) - φ (x / s) ^ α * φ (x / s)) by ring, hs_sq]
    simp only [ψ]; field_simp [hω.ne']; ring
  have hw_deriv : deriv w = fun x ↦ 1 / s * deriv v (x / s) := by
    ext x
    have hlin : HasDerivAt (fun t ↦ t / s) (1 / s) x := (hasDerivAt_id x).div_const s
    have h1 : HasDerivAt w (deriv v (x / s) * (1 / s)) x :=
      (hv_diff (x / s)).hasDerivAt.comp x hlin
    rw [h1.deriv]; ring
  have hw_ode : ∀ x, deriv (deriv w) x = -chiconeV2 α (ψ x) * w x := by
    intro x; rw [hw_deriv]
    have hlin : HasDerivAt (fun t ↦ t / s) (1 / s) x := (hasDerivAt_id x).div_const s
    have h1 : HasDerivAt (fun t ↦ 1 / s * deriv v (t / s))
        (1 / s * (deriv (deriv v) (x / s) * (1 / s))) x :=
      ((hv'_diff (x / s)).hasDerivAt.comp x hlin).const_mul (1 / s)
    rw [h1.deriv]
    have hode := hv_ode (x / s); rw [abs_of_pos (hφ_pos (x / s))] at hode
    have hd2 : deriv (deriv v) (x / s) = (ω - (α + 1) * φ (x / s) ^ α) * v (x / s) := by linarith
    rw [hd2, chiconeV2_apply]
    have hpow : ψ x ^ α = ω⁻¹ * φ (x / s) ^ α := by
      simp only [ψ]; rw [Real.mul_rpow hc.le (hφ_pos (x / s)).le, hc_pow]
    rw [hpow, show 1 / s * (((ω - (α + 1) * φ (x / s) ^ α) * v (x / s)) * (1 / s)) =
      1 / s ^ 2 * ((ω - (α + 1) * φ (x / s) ^ α) * v (x / s)) by ring, hs_sq]
    simp only [w]; field_simp [hω.ne']; ring
  -- Step 2: Show deriv ψ has no zeros in (0, L₁/2) via reflection symmetry + minimal period
  have hψ_diff : Differentiable ℝ ψ := hψ_c2.differentiable (by norm_num)
  have hψ'_diff : Differentiable ℝ (deriv ψ) := hψ_c2.differentiable_deriv_two
  obtain ⟨m, M, hm_pos, hbounds⟩ :=
    periodic_continuous_pos_bounds hL₁ hψ_diff.continuous hψ_per hψ_pos
  obtain ⟨K, hK_nonneg, hK_lip⟩ := chiconeV1_lipschitz_on_Icc (M := M) hα hm_pos
  have hψ'_ne : ∀ x ∈ Ioo 0 (L₁ / 2), deriv ψ x ≠ 0 := by
    intro x₀ hx₀ hzero
    let d : ℝ → ℝ := fun t ↦ ψ (x₀ + t) - ψ (x₀ - t)
    have hlin_add : ∀ t, HasDerivAt (fun r ↦ x₀ + r) 1 t := fun t ↦ by
      simpa using (hasDerivAt_const t x₀).fun_add (hasDerivAt_id t)
    have hlin_sub : ∀ t, HasDerivAt (fun r ↦ x₀ - r) (-1) t := fun t ↦ by
      simpa using (hasDerivAt_const t x₀).fun_sub (hasDerivAt_id t)
    have hd_deriv : ∀ t, HasDerivAt d (deriv ψ (x₀ + t) + deriv ψ (x₀ - t)) t := fun t ↦ by
      have h1 : HasDerivAt (fun r ↦ ψ (x₀ + r)) (deriv ψ (x₀ + t) * 1) t :=
        (hψ_diff (x₀ + t)).hasDerivAt.comp t (hlin_add t)
      have h2 : HasDerivAt (fun r ↦ ψ (x₀ - r)) (deriv ψ (x₀ - t) * (-1)) t :=
        (hψ_diff (x₀ - t)).hasDerivAt.comp t (hlin_sub t)
      convert h1.fun_sub h2 using 1; ring
    have hd_deriv_eq : deriv d = fun t ↦ deriv ψ (x₀ + t) + deriv ψ (x₀ - t) :=
      funext fun t ↦ (hd_deriv t).deriv
    have hd2_deriv : ∀ t, HasDerivAt (deriv d)
        (deriv (deriv ψ) (x₀ + t) - deriv (deriv ψ) (x₀ - t)) t := fun t ↦ by
      rw [hd_deriv_eq]
      have h1 : HasDerivAt (fun r ↦ deriv ψ (x₀ + r)) (deriv (deriv ψ) (x₀ + t) * 1) t :=
        (hψ'_diff (x₀ + t)).hasDerivAt.comp t (hlin_add t)
      have h2 : HasDerivAt (fun r ↦ deriv ψ (x₀ - r)) (deriv (deriv ψ) (x₀ - t) * (-1)) t :=
        (hψ'_diff (x₀ - t)).hasDerivAt.comp t (hlin_sub t)
      convert h1.fun_add h2 using 1; ring
    have hd_zero : ∀ t, d t = 0 := by
      refine secondOrder_ode_unique_zero (x₀ := 0) (fun t ↦ (hd_deriv t).differentiableAt)
        (fun t ↦ (hd2_deriv t).differentiableAt) hK_nonneg (fun t ↦ ?_)
        (by simp [d]) (by simp [hd_deriv_eq, hzero])
      rw [(hd2_deriv t).deriv, hψ_ode (x₀ + t), hψ_ode (x₀ - t),
        show -chiconeV1 α (ψ (x₀ + t)) - -chiconeV1 α (ψ (x₀ - t)) =
          -(chiconeV1 α (ψ (x₀ + t)) - chiconeV1 α (ψ (x₀ - t))) by ring, abs_neg]
      exact hK_lip (ψ (x₀ + t)) (hbounds (x₀ + t)) (ψ (x₀ - t)) (hbounds (x₀ - t))
    have hrefl : ∀ t, ψ (x₀ + t) = ψ (x₀ - t) := fun t ↦ sub_eq_zero.mp (hd_zero t)
    have hper2 : Function.Periodic ψ (2 * x₀) := fun x ↦ by
      rw [show x + 2 * x₀ = x₀ + (x + x₀) by ring, hrefl (x + x₀),
        show x₀ - (x + x₀) = -x by ring, hψ_even]
    exact hψ_min (2 * x₀) (by linarith [hx₀.1]) (by linarith [hx₀.2]) hper2
  -- Step 3: Either deriv ψ > 0 or deriv ψ < 0 on (0, L₁/2)
  have hmid_mem : L₁ / 4 ∈ Ioo 0 (L₁ / 2) := ⟨by linarith, by linarith⟩
  have hsign := sign_const_on_Ioo hmid_mem hψ'_diff.continuous hψ'_ne
  have hw_zero : ∀ x, w x = 0 := by
    rcases lt_or_gt_of_ne (hψ'_ne (L₁ / 4) hmid_mem) with hmid_neg | hmid_pos
    · have hψ'_neg := hsign.2 hmid_neg
      let ψs : ℝ → ℝ := fun x ↦ ψ (x + L₁ / 2)
      let ws : ℝ → ℝ := fun x ↦ w (x + L₁ / 2)
      have hψs_per : Function.Periodic ψs L₁ := fun x ↦ by
        simp only [ψs]; rw [show x + L₁ + L₁ / 2 = x + L₁ / 2 + L₁ by ring, hψ_per]
      have hws_per : Function.Periodic ws L₁ := fun x ↦ by
        simp only [ws]; rw [show x + L₁ + L₁ / 2 = x + L₁ / 2 + L₁ by ring, hw_per]
      have hψs_even : ∀ x, ψs (-x) = ψs x := fun x ↦ by
        simp only [ψs]
        rw [show -x + L₁ / 2 = -(x - L₁ / 2) by ring, hψ_even, ← hψ_per (x - L₁ / 2),
          show x - L₁ / 2 + L₁ = x + L₁ / 2 by ring]
      have hws_even : ∀ x, ws (-x) = ws x := fun x ↦ by
        simp only [ws]
        rw [show -x + L₁ / 2 = -(x - L₁ / 2) by ring, hw_even, ← hw_per (x - L₁ / 2),
          show x - L₁ / 2 + L₁ = x + L₁ / 2 by ring]
      have hψs_deriv : deriv ψs = fun x ↦ deriv ψ (x + L₁ / 2) :=
        funext fun x ↦ deriv_comp_add_const ψ (L₁ / 2) x
      have hws_deriv : deriv ws = fun x ↦ deriv w (x + L₁ / 2) :=
        funext fun x ↦ deriv_comp_add_const w (L₁ / 2) x
      have hψs_inc : ∀ x ∈ Ioo 0 (L₁ / 2), 0 < deriv ψs x := fun x hx ↦ by
        rw [hψs_deriv]
        have hneg := hψ'_neg (L₁ / 2 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have h1 := deriv_even_eq_neg hψ_diff hψ_even (L₁ / 2 - x)
        have h2 := deriv_periodic hψ_per (-(L₁ / 2 - x))
        rw [show -(L₁ / 2 - x) + L₁ = x + L₁ / 2 by ring] at h2; linarith
      have hψs_c2 : ContDiff ℝ 2 ψs := hψ_c2.comp (contDiff_id.add contDiff_const)
      have hws_c2 : ContDiff ℝ 2 ws := hw_c2.comp (contDiff_id.add contDiff_const)
      have hws_zero := ker_hillOp1_even_normalized_increasing hL₁ hα
        hψs_c2 hψs_per hψs_even (fun x ↦ hψ_pos (x + L₁ / 2))
        (fun x ↦ by rw [hψs_deriv, deriv_comp_add_const (deriv ψ) (L₁ / 2) x, hψ_ode]) hψs_inc
        hws_c2 hws_per hws_even
        (fun x ↦ by rw [hws_deriv, deriv_comp_add_const (deriv w) (L₁ / 2) x, hw_ode])
      intro x; simpa [ws] using hws_zero (x - L₁ / 2)
    · exact ker_hillOp1_even_normalized_increasing hL₁ hα hψ_c2 hψ_per hψ_even hψ_pos
        hψ_ode (hsign.1 hmid_pos) hw_c2 hw_per hw_even hw_ode
  intro x
  have hx := hw_zero (x * s)
  simpa [w, show x * s / s = x by field_simp [hs.ne']] using hx

end Papers.arxiv_2310_03467

end

end
