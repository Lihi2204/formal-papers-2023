module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Nguyen, "Polynomial formulations of
   Multivariable Arithmetic Progressions of Alternating Powers", arXiv:2312.00974,
   https://arxiv.org/abs/2312.00974. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2312_00974.GeneralizedEuler

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Generalized Euler–Zeta Function and Entire Analytic Continuation

Formalizes `genEulerZeta` / `eulerZeta`, absolute convergence for $\mathrm{Re}(s) > r$, the
Mellin integral formula `integral_Ioi_genEulerKernel_eq_genEulerZeta`, and the entire analytic
continuation `genEulerZetaCont` via `taylorSubtractedMellin`.

## Main declarations & source correspondence (`main.tex` Sec. 1–2)

- Series & Mellin representation: `genEulerZeta`, `eulerZeta`, `summable_norm_genEulerZeta`,
  `summable_genEulerZeta`, `integral_Ioi_genEulerKernel_eq_genEulerZeta`
- Analytic continuation: `taylorSubtractedMellin`, `genEulerZetaCont`,
  `exists_norm_genEulerKernel_sub_taylor_le`, `differentiableOn_taylorSubtractedMellin`,
  `taylorSubtractedMellin_eq_genEulerZeta`, `taylorSubtractedMellin_eq_genEulerZetaCont`,
  `differentiable_genEulerZetaCont`, `genEulerZetaCont_eq_genEulerZeta`
-/

@[expose] public section

namespace Papers.arxiv_2312_00974

open Complex Filter Finset MeasureTheory Set
open scoped BigOperators Interval Topology

/-! ### 1. Generalized Euler–Zeta Dirichlet Series -/

section DirichletSeries

/-- Multivariable generalized Euler–Zeta Dirichlet series:
$\zeta_E(s, x, c; A) = 2^r \sum_{M \in \mathbb{N}^r} e^{c (A \cdot M)} (A \cdot M + x)^{-s}$. -/
noncomputable def genEulerZeta {r : ℕ} (s : ℂ) (x : ℝ) (c : ℂ) (A : Fin r → ℝ) : ℂ :=
  (2 : ℂ) ^ r * ∑' M : Fin r → ℕ, Complex.exp (c * ∑ l, (A l : ℂ) * (M l : ℂ)) /
    ((∑ l, A l * (M l : ℝ)) + x : ℂ) ^ s

/-- Definitional formula for `genEulerZeta`. -/
theorem genEulerZeta_def {r : ℕ} (s : ℂ) (x : ℝ) (c : ℂ) (A : Fin r → ℝ) :
    genEulerZeta s x c A = (2 : ℂ) ^ r * ∑' M : Fin r → ℕ, Complex.exp (c * ∑ l, (A l : ℂ) *
      (M l : ℂ)) / ((∑ l, A l * (M l : ℝ)) + x : ℂ) ^ s := rfl

/-- Classical Euler–Zeta (Dirichlet eta) function $\zeta_E(s, x) = \zeta_E(s, x, \pi i; (1))$. -/
noncomputable def eulerZeta (s : ℂ) (x : ℝ) : ℂ := genEulerZeta s x (Real.pi * Complex.I) ![1]

/-- Definitional formula for `eulerZeta`. -/
theorem eulerZeta_def (s : ℂ) (x : ℝ) :
    eulerZeta s x = genEulerZeta s x (Real.pi * Complex.I) ![1] := rfl

/-- Explicit single-sum formula: $\zeta_E(s, x) = 2 \sum_{n=0}^\infty (-1)^n (n + x)^{-s}$. -/
theorem eulerZeta_eq_tsum (s : ℂ) (x : ℝ) :
    eulerZeta s x = 2 * ∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℝ) + x : ℂ) ^ s := by
  rw [eulerZeta_def, genEulerZeta_def, pow_one]; congr 1
  let e : ℕ ≃ (Fin 1 → ℕ) := ⟨fun n _ ↦ n, fun M ↦ M 0, fun _ ↦ rfl,
    fun M ↦ by ext i; fin_cases i; rfl⟩
  exact (Equiv.tsum_eq e _).symm.trans (tsum_congr fun n ↦ by
    simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_one, Matrix.cons_val_zero, Complex.ofReal_one,
      one_mul, Complex.ofReal_natCast, mul_comm (Real.pi * Complex.I) (n : ℂ),
      Complex.exp_nat_mul, Complex.exp_pi_mul_I])

private lemma summable_fin_prod_of_summable_nonneg {r : ℕ} {g : ℕ → ℝ}
    (hg0 : ∀ m, 0 ≤ g m) (hg : Summable g) : Summable (fun M : Fin r → ℕ ↦ ∏ l, g (M l)) := by
  induction r with
  | zero => exact Summable.of_finite
  | succ r ih =>
    let e : ℕ × (Fin r → ℕ) ≃ (Fin (r + 1) → ℕ) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun M ↦ (M 0, Fin.tail M), fun _ ↦ rfl, Fin.cons_self_tail⟩
    rw [← e.summable_iff]
    exact (hg.mul_of_nonneg ih hg0 fun M ↦ Finset.prod_nonneg fun l _ ↦ hg0 (M l)).congr
      fun p ↦ by dsimp [Function.comp_def, e]; rw [Fin.prod_univ_succ]; rfl

private lemma real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (a : ℝ) : (∏ i ∈ s, f i) ^ a = ∏ i ∈ s, f i ^ a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Real.mul_rpow (hf i (Finset.mem_insert_self i s))
      (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.prod_insert hi]

private lemma denom_pos_of_pos {r : ℕ} {x : ℝ} (hx : 0 < x) {A : Fin r → ℝ}
    (hA : ∀ l, 0 < A l) (M : Fin r → ℕ) : 0 < (∑ l : Fin r, A l * (M l : ℝ)) + x := by
  linarith [Finset.sum_nonneg (s := Finset.univ) fun l _ ↦
    mul_nonneg (hA l).le (Nat.cast_nonneg (M l))]

/-- Norm summability of `genEulerZeta` for $x > 0$, $\mathrm{Re}(c) \le 0$, $A_l > 0$,
and $\mathrm{Re}(s) > r$. -/
theorem summable_norm_genEulerZeta {r : ℕ} {s : ℂ} {x : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hx : 0 < x) (hc : c.re ≤ 0) (hA : ∀ l : Fin r, 0 < A l) (hs : (r : ℝ) < s.re) :
    Summable fun M : Fin r → ℕ ↦ ‖Complex.exp (c * ∑ l, (A l : ℂ) * (M l : ℂ)) /
      ((∑ l, A l * (M l : ℝ)) + x : ℂ) ^ s‖ := by
  cases r with
  | zero => exact Summable.of_finite
  | succ r =>
    let m₀ : ℝ := min (Finset.univ.inf' Finset.univ_nonempty A) x
    have hm₀ : 0 < m₀ := lt_min ((Finset.lt_inf'_iff _).mpr fun l _ ↦ hA l) hx
    let g : ℕ → ℝ := fun m ↦ (1 + (m : ℝ)) ^ (-s.re / ((r + 1 : ℕ) : ℝ))
    have hg_sum : Summable g := ((Real.summable_nat_rpow_inv.mpr ((one_lt_div
      (by positivity)).mpr hs)).comp_injective Nat.succ_injective).congr fun m ↦ by
        dsimp [g]; rw [← Real.rpow_neg (Nat.cast_nonneg (m + 1)), neg_div,
          show (1 + (m : ℝ)) = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
    refine ((summable_fin_prod_of_summable_nonneg (fun _ ↦ Real.rpow_nonneg (by positivity) _)
      hg_sum).mul_left (m₀ ^ (-s.re))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun M ↦ ?_
    have hden_pos := denom_pos_of_pos hx hA M
    have h1S_pos : 0 < 1 + ∑ l : Fin (r + 1), (M l : ℝ) := by positivity
    have hs_nonpos : -s.re ≤ 0 := by linarith [show (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) by positivity]
    have hd_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hnorm_eq : ‖Complex.exp (c * ∑ l : Fin (r + 1), (A l : ℂ) * (M l : ℂ)) /
        ((∑ l : Fin (r + 1), A l * (M l : ℝ)) + x : ℂ) ^ s‖ ≤
        ((∑ l : Fin (r + 1), A l * (M l : ℝ)) + x) ^ (-s.re) := by
      rw [norm_div, ← Complex.ofReal_add, Complex.norm_cpow_eq_rpow_re_of_pos hden_pos,
        Real.rpow_neg hden_pos.le, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg hden_pos.le _)) (by
        rw [Complex.norm_exp, Real.exp_le_one_iff, show (c * ∑ l : Fin (r + 1), (A l : ℂ) *
          (M l : ℂ)) = c * (((∑ l : Fin (r + 1), A l * (M l : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hc (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hA l).le
          (Nat.cast_nonneg _)))
    have hden_ge : m₀ * (1 + ∑ l : Fin (r + 1), (M l : ℝ)) ≤
        (∑ l : Fin (r + 1), A l * (M l : ℝ)) + x := by
      have hsum_le : m₀ * ∑ l : Fin (r + 1), (M l : ℝ) ≤ ∑ l : Fin (r + 1), A l * (M l : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
          ((min_le_left _ _).trans (Finset.inf'_le A (Finset.mem_univ l))) (Nat.cast_nonneg _)
      linarith [min_le_right (Finset.univ.inf' Finset.univ_nonempty A) x]
    have hpow_le : (1 + ∑ l : Fin (r + 1), (M l : ℝ)) ^ (-s.re) ≤ ∏ l, g (M l) := calc
      (1 + ∑ l : Fin (r + 1), (M l : ℝ)) ^ (-s.re) = ((1 + ∑ l : Fin (r + 1), (M l : ℝ)) ^
          (r + 1)) ^ (-s.re / ((r + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1S_pos.le, mul_div_cancel₀ _ hd_pos.ne']
      _ ≤ (∏ l : Fin (r + 1), (1 + (M l : ℝ))) ^ (-s.re / ((r + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Finset.prod_pos fun _ _ ↦ by positivity)
          ((Finset.prod_le_prod₀ (f := fun l ↦ 1 + (M l : ℝ))
            (g := fun _ ↦ 1 + ∑ l : Fin (r + 1), (M l : ℝ)) (fun _ _ ↦ by positivity) fun l _ ↦ by
            linarith [Finset.single_le_sum (f := fun j ↦ (M j : ℝ)) (fun j _ ↦ Nat.cast_nonneg
              (M j)) (Finset.mem_univ l)]).trans_eq (by simp))
          (div_nonpos_iff.mpr (Or.inr ⟨hs_nonpos, hd_pos.le⟩))
      _ = ∏ l : Fin (r + 1), g (M l) := real_prod_rpow _ _ (fun _ _ ↦ by positivity) _
    exact (hnorm_eq.trans ((Real.rpow_le_rpow_of_nonpos (by positivity) hden_ge hs_nonpos).trans_eq
      (Real.mul_rpow hm₀.le h1S_pos.le))).trans
      (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hm₀.le _))

/-- Summability of `genEulerZeta` for $x > 0$, $\mathrm{Re}(c) \le 0$, $A_l > 0$, and
$\mathrm{Re}(s) > r$. -/
theorem summable_genEulerZeta {r : ℕ} {s : ℂ} {x : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hx : 0 < x) (hc : c.re ≤ 0) (hA : ∀ l : Fin r, 0 < A l) (hs : (r : ℝ) < s.re) :
    Summable fun M : Fin r → ℕ ↦ Complex.exp (c * ∑ l, (A l : ℂ) * (M l : ℂ)) /
      ((∑ l, A l * (M l : ℝ)) + x : ℂ) ^ s := (summable_norm_genEulerZeta hx hc hA hs).of_norm

end DirichletSeries

/-! ### 2. Taylor-Subtracted Mellin Integral and Entire Continuation -/

section AnalyticContinuation

/-- Taylor-subtracted Mellin integral representation of $\zeta_E(s, x, c; A)$ using $M$ Taylor
terms at basepoint $y$. -/
noncomputable def taylorSubtractedMellin {r : ℕ} (M : ℕ) (s : ℂ) (x y : ℝ) (c : ℂ)
    (A : Fin r → ℝ) : ℂ := (∑ m ∈ Finset.range M, Ring.choose (-s) m *
    (genEulerPoly c (fun l ↦ (A l : ℂ)) m).eval (y : ℂ) * ((x - y : ℝ) : ℂ) ^ (-s - (m : ℂ))) +
  (Complex.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(x - y) * t) : ℂ) * (t : ℂ) ^ (s - 1) *
    (genEulerKernel (y : ℂ) c (fun l ↦ (A l : ℂ)) (-t) - ∑ m ∈ Finset.range M,
      (genEulerPoly c (fun l ↦ (A l : ℂ)) m).eval (y : ℂ) * ((-t : ℂ) ^ m / (m.factorial : ℂ)))

/-- Definitional formula for `taylorSubtractedMellin`. -/
theorem taylorSubtractedMellin_def {r : ℕ} (M : ℕ) (s : ℂ) (x y : ℝ) (c : ℂ) (A : Fin r → ℝ) :
    taylorSubtractedMellin M s x y c A = (∑ m ∈ Finset.range M, Ring.choose (-s) m *
        (genEulerPoly c (fun l ↦ (A l : ℂ)) m).eval (y : ℂ) * ((x - y : ℝ) : ℂ) ^ (-s - (m : ℂ)))
      + (Complex.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(x - y) * t) : ℂ) *
        (t : ℂ) ^ (s - 1) * (genEulerKernel (y : ℂ) c (fun l ↦ (A l : ℂ)) (-t) -
          ∑ m ∈ Finset.range M, (genEulerPoly c (fun l ↦ (A l : ℂ)) m).eval (y : ℂ) *
            ((-t : ℂ) ^ m / (m.factorial : ℂ))) := rfl

/-- Entire analytic continuation of `genEulerZeta` to all $s \in \mathbb{C}$. -/
noncomputable def genEulerZetaCont {r : ℕ} (s : ℂ) (x : ℝ) (c : ℂ) (A : Fin r → ℝ) : ℂ :=
  taylorSubtractedMellin (Nat.floor (max 0 (-s.re)) + 1) s x 0 c A

/-- Definitional formula for `genEulerZetaCont`. -/
theorem genEulerZetaCont_def {r : ℕ} (s : ℂ) (x : ℝ) (c : ℂ) (A : Fin r → ℝ) :
    genEulerZetaCont s x c A =
      taylorSubtractedMellin (Nat.floor (max 0 (-s.re)) + 1) s x 0 c A := rfl

private noncomputable def kernelTaylorRem {r : ℕ} (M : ℕ) (y : ℝ) (c : ℂ) (A : Fin r → ℝ)
    (t : ℝ) : ℂ := genEulerKernel (y : ℂ) c (fun l ↦ (A l : ℂ)) (-t) - ∑ m ∈ Finset.range M,
  (genEulerPoly c (fun l ↦ (A l : ℂ)) m).eval (y : ℂ) * ((-t : ℂ) ^ m / (m.factorial : ℂ))

private lemma gamma_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.Gamma s ≠ 0 :=
  Complex.Gamma_ne_zero fun k hk ↦ by
    have hre := congr_arg Complex.re hk; simp at hre; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private lemma one_sub_exp_mul_ne_zero {a t : ℝ} {c : ℂ} (ha : 0 < a) (ht : 0 < t)
    (hc : c.re ≤ 0) : 1 - Complex.exp ((a : ℂ) * (-(t : ℂ) + c)) ≠ 0 := fun h0 ↦ by
  have h := congr_arg norm (sub_eq_zero.mp h0).symm
  rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff,
    show ((a : ℂ) * (-(t : ℂ) + c)).re = a * (-t + c.re) by simp] at h; nlinarith

private lemma one_div_ofReal_cpow {r : ℝ} (hr : 0 < r) (a : ℂ) :
    (1 / (r : ℂ)) ^ a = (r : ℂ) ^ (-a) := by
  rw [one_div, ← Complex.ofReal_inv, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr
    (inv_ne_zero hr.ne')), Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log (inv_pos.mpr hr).le, ← Complex.ofReal_log hr.le, Real.log_inv,
    Complex.ofReal_neg]; congr 1; ring

private lemma abs_re_sub_le_of_mem_ball {s s₀ : ℂ} {δ : ℝ} (hs : s ∈ Metric.ball s₀ δ) :
    |s.re - s₀.re| ≤ δ := (Complex.abs_re_le_norm (s - s₀)).trans_eq'
  (by simp [Complex.sub_re]) |>.trans (dist_eq_norm s s₀ ▸ (Metric.mem_ball.mp hs).le)

private lemma hasDerivAt_ofReal_cpow_sub_one {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w - 1)) ((Real.log t : ℂ) * (t : ℂ) ^ (s - 1)) s := by
  have hd := (hasStrictDerivAt_const_cpow (y := s - 1)
    (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))).hasDerivAt.comp s ((hasDerivAt_id s).sub_const 1)
  rw [← Complex.ofReal_log ht.le] at hd; exact hd.congr_deriv (by simp; ring)

private lemma differentiableOn_cpow_mul_integral {S : Set ℝ} (hS : MeasurableSet S)
    (hS0 : S ⊆ Set.Ioi 0) {K : ℝ → ℂ} (hK : ContinuousOn K S) {s₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hInt : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s₀ - 1) * K t) S) {bound : ℝ → ℝ}
    (hb : IntegrableOn bound S)
    (hle : ∀ t ∈ S, ∀ s ∈ Metric.ball s₀ δ, |Real.log t| * (t ^ (s.re - 1) * ‖K t‖) ≤ bound t) :
    DifferentiableAt ℂ (fun s : ℂ ↦ ∫ t in S, (t : ℂ) ^ (s - 1) * K t) s₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (s : ℂ) (t : ℝ) ↦ (t : ℂ) ^ (s - 1) *
      K t) (F' := fun (s : ℂ) (t : ℝ) ↦ (Real.log t : ℂ) * ((t : ℂ) ^ (s - 1) * K t))
    (Metric.ball_mem_nhds s₀ hδ) (Eventually.of_forall fun _ ↦
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun _ ht ↦
        Complex.ofReal_mem_slitPlane.mpr (hS0 ht)).mul hK).aestronglyMeasurable hS) hInt
    (((Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun _ ht ↦
      (hS0 ht).ne')).mul ((Complex.continuous_ofReal.continuousOn.cpow_const fun _ ht ↦
        Complex.ofReal_mem_slitPlane.mpr (hS0 ht)).mul hK)).aestronglyMeasurable hS) (by
      filter_upwards [ae_restrict_mem hS] with t ht s hs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (hS0 ht), Complex.sub_re, Complex.one_re]
      exact hle t ht s hs) hb (by
      filter_upwards [ae_restrict_mem hS] with t ht s _
      exact ((hasDerivAt_ofReal_cpow_sub_one (hS0 ht) s).mul_const (K t)).congr_deriv
        (by ring))).2.differentiableAt

private lemma continuousOn_genEulerKernel_neg {r : ℕ} {c : ℂ} {A : Fin r → ℝ}
    (hc_re : c.re ≤ 0) (hA : ∀ l, 0 < A l) (y : ℝ) {S : Set ℝ} (hS : S ⊆ Set.Ioi 0) :
    ContinuousOn (fun t : ℝ ↦ genEulerKernel (y : ℂ) c (fun l ↦ (A l : ℂ)) (-t)) S :=
  fun t ht ↦ ContinuousAt.continuousWithinAt (by
    simp_rw [genEulerKernel_def]; exact ContinuousAt.div (by fun_prop) (by fun_prop)
      (Finset.prod_ne_zero_iff.mpr fun l _ ↦ one_sub_exp_mul_ne_zero (hA l) (hS ht) hc_re))

private lemma prod_exp_pow_eq {r : ℕ} (c : ℂ) (A : Fin r → ℝ) (t : ℝ)
    (S : Finset (Fin r)) (N : Fin r → ℕ) :
    (∏ l ∈ S, Complex.exp ((A l : ℂ) * (-(t : ℂ) + c)) ^ N l) = Complex.exp (c * ∑ l ∈ S,
      (A l : ℂ) * (N l : ℂ)) * Complex.exp (-((∑ l ∈ S, A l * (N l : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
  have h1 : ∀ l ∈ S, Complex.exp ((A l : ℂ) * (-(t : ℂ) + c)) ^ N l = Complex.exp (c *
      ((A l : ℂ) * (N l : ℂ)) + -((A l : ℂ) * (N l : ℂ) * (t : ℂ))) :=
    fun l _ ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [Finset.prod_congr rfl h1, ← Complex.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_neg_distrib, ← Finset.sum_mul, Complex.exp_add]; congr 2; push_cast; ring

private lemma integrableOn_rpow_mul_exp_neg_Ioi {a b : ℝ} (ha : -1 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ a * Real.exp (-b * t)) (Set.Ioi 0) := by
  simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow ha zero_lt_one hb

private lemma integrableOn_const_mul_cpow_exp_neg {C : ℂ} {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : 0 < w.re) : IntegrableOn (fun t : ℝ ↦ C * ((t : ℂ) ^ (w - 1) *
      Complex.exp (-(r : ℂ) * (t : ℂ)))) (Set.Ioi 0) :=
  Integrable.mono' ((integrableOn_rpow_mul_exp_neg_Ioi (a := w.re - 1) (b := r)
    (by linarith) hr).const_mul ‖C‖) ((continuousOn_const.mul
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun _ ht ↦
        Complex.ofReal_mem_slitPlane.mpr ht).mul (by fun_prop))).aestronglyMeasurable
      measurableSet_Ioi) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ht : 0 < t), Complex.sub_re,
      Complex.one_re, Complex.norm_exp, show (-(r : ℂ) * (t : ℂ)).re = -r * t by simp]; rfl)

private lemma integral_const_mul_cpow_exp_neg {C : ℂ} {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : 0 < w.re) : (∫ t in Set.Ioi (0 : ℝ), C * ((t : ℂ) ^ (w - 1) *
      Complex.exp (-(r : ℂ) * (t : ℂ)))) = C * Complex.Gamma w / (r : ℂ) ^ w := by
  rw [integral_const_mul, setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by
      dsimp only; congr 2; ring : Set.EqOn _ (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) *
        Complex.exp (-((r : ℂ) * (t : ℂ)))) (Set.Ioi 0)),
    Complex.integral_cpow_mul_exp_neg_mul_Ioi hw hr, one_div_ofReal_cpow hr w, Complex.cpow_neg,
    div_eq_mul_inv]; ring

private lemma exists_norm_kernel_bound_on_tail {r : ℕ} {y ρ : ℝ} (hy : 0 ≤ y) (hρ : 0 < ρ)
    {c : ℂ} (hc_re : c.re ≤ 0) {A : Fin r → ℝ} (hA : ∀ l : Fin r, 0 < A l) :
    ∃ K > (0 : ℝ), ∀ t : ℝ, ρ ≤ t → ‖genEulerKernel (y : ℂ) c (fun l ↦ (A l : ℂ)) (-t)‖ ≤ K := by
  let D : ℝ := ∏ l : Fin r, (1 - Real.exp (-A l * ρ))
  have hD : 0 < D := Finset.prod_pos fun l _ ↦ sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (by nlinarith [hA l]))
  refine ⟨(2 : ℝ) ^ r / D, by positivity, fun t ht ↦ ?_⟩
  rw [genEulerKernel_def, norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_exp]
  refine div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by
      rw [show ((y : ℂ) * (-t : ℂ)).re = -(y * t) by simp]; nlinarith [hρ.le.trans ht]))) hD ?_
  rw [Complex.norm_prod]; refine Finset.prod_le_prod₀ (fun l _ ↦ sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by nlinarith [hA l, hρ.le]))) fun l _ ↦ ?_
  have hexp_le : ‖Complex.exp ((A l : ℂ) * (-t + c))‖ ≤ Real.exp (-A l * ρ) := by
    rw [Complex.norm_exp, show ((A l : ℂ) * (-t + c)).re = A l * (-t + c.re) by simp]
    exact Real.exp_le_exp.mpr (by nlinarith [hA l])
  linarith [show 1 - ‖Complex.exp ((A l : ℂ) * (-t + c))‖ ≤
      ‖(1 : ℂ) - Complex.exp ((A l : ℂ) * (-t + c))‖ by
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (Complex.exp ((A l : ℂ) * (-t + c)))]

/-- Global Taylor-remainder bound on $[0, \infty)$: $\|K(y, c; A; -t) - \sum_{m < M}
E_m(y, c; A) (-t)^m / m!\| \le C t^M$. -/
theorem exists_norm_genEulerKernel_sub_taylor_le {r : ℕ} (M : ℕ) {y : ℝ} {c : ℂ}
    {A : Fin r → ℝ} (hy : 0 ≤ y) (hA : ∀ l : Fin r, 0 < A l) (hc_re : c.re ≤ 0)
    (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) :
    ∃ C > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → ‖genEulerKernel (y : ℂ) c (fun l ↦ (A l : ℂ)) (-t) -
      ∑ m ∈ Finset.range M, (genEulerPoly c (fun l ↦ (A l : ℂ)) m).eval (y : ℂ) *
        ((-t : ℂ) ^ m / (m.factorial : ℂ))‖ ≤ C * t ^ M := by
  let AC : Fin r → ℂ := fun l ↦ (A l : ℂ)
  obtain ⟨R, hR0, hR⟩ := exists_pos_poleFree_genEulerKernel (c := c) (A := AC) hc_ne
  let ρ : ℝ := R / 2; have hρ0 : 0 < ρ := half_pos hR0; let f := genEulerKernel (y : ℂ) c AC
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R) := fun w hw ↦
    ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ r * Complex.exp ((y : ℂ) * z)) w).div
      (by fun_prop) (Finset.prod_ne_zero_iff.mpr fun l _ ↦
        hR l w (by simpa [Metric.mem_ball, dist_zero_right] using hw))).differentiableWithinAt
  obtain ⟨F, hF0, hF_eq⟩ := ((hf_diff.analyticOnNhd Metric.isOpen_ball) 0
    (Metric.mem_ball_self hR0)).exists_eq_sum_add_pow_mul M
  let P : ℂ → ℂ := fun w ↦
    ∑ m ∈ Finset.range M, (genEulerPoly c AC m).eval (y : ℂ) * (w ^ m / (m.factorial : ℂ))
  have hP_eq : ∀ w : ℂ, f w = P w + w ^ M * F w := fun w ↦ by
    rw [hF_eq w]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_eq_mul, iteratedDeriv_genEulerKernel_zero (y : ℂ) c AC hR0 hR m]; ring
  have hF_cont : ContinuousOn F (Metric.closedBall 0 ρ) := fun w hw ↦
    ContinuousAt.continuousWithinAt (if hw0 : w = 0 then hw0 ▸ hF0.continuousAt else
      (((hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball
        (half_lt_self hR0) hw))).continuousAt.sub
          (by dsimp [P]; fun_prop : Continuous P).continuousAt).div
        (continuousAt_id.pow M) (pow_ne_zero M hw0)).congr (by
        filter_upwards [isOpen_ne.mem_nhds hw0] with u hu
        dsimp only [Pi.div_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
        rw [show f u - P u = u ^ M * F u by rw [hP_eq u, add_sub_cancel_left],
          mul_div_cancel_left₀ _ (pow_ne_zero M hu)]))
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℂ) ρ).bddAbove_image hF_cont.norm
  obtain ⟨K, hK0, hK⟩ := exists_norm_kernel_bound_on_tail hy hρ0 hc_re hA
  let C_tail : ℝ := K / ρ ^ M + ∑ m ∈ Finset.range M,
    ‖(genEulerPoly c AC m).eval (y : ℂ)‖ / ((m.factorial : ℝ) * ρ ^ (M - m))
  refine ⟨max B₀ C_tail + 1, by
    have : 0 ≤ C_tail := by dsimp [C_tail]; positivity
    linarith [le_max_right B₀ C_tail], fun t ht ↦ ?_⟩
  change ‖kernelTaylorRem M y c A t‖ ≤ (max B₀ C_tail + 1) * t ^ M
  rcases le_or_gt t ρ with htρ | htρ
  · rw [show kernelTaylorRem M y c A t = (-t : ℂ) ^ M * F (-t) by
      have hp := hP_eq (-t); dsimp only [kernelTaylorRem, f, P] at hp ⊢
      rw [hp, add_sub_cancel_left], norm_mul, norm_pow, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht, mul_comm (t ^ M)]
    exact mul_le_mul_of_nonneg_right (by linarith [hB₀ ⟨-t, (by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht]; exact htρ), rfl⟩, le_max_left B₀ C_tail]) (pow_nonneg ht M)
  · have hK_le : K ≤ (K / ρ ^ M) * t ^ M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hρ0 M)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le htρ.le M) hK0.le
    have hsum_le : ∑ m ∈ Finset.range M, ‖(genEulerPoly c AC m).eval (y : ℂ)‖ * (t ^ m /
        (m.factorial : ℝ)) ≤ (∑ m ∈ Finset.range M, ‖(genEulerPoly c AC m).eval (y : ℂ)‖ /
          ((m.factorial : ℝ) * ρ ^ (M - m))) * t ^ M := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm_fac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hm_fac (pow_pos hρ0 _))]
      calc ‖(genEulerPoly c AC m).eval (y : ℂ)‖ * (t ^ m / (m.factorial : ℝ)) * ((m.factorial : ℝ)
              * ρ ^ (M - m)) = ‖(genEulerPoly c AC m).eval (y : ℂ)‖ * (t ^ m * ρ ^ (M - m)) := by
            field_simp [hm_fac.ne']
        _ ≤ ‖(genEulerPoly c AC m).eval (y : ℂ)‖ * (t ^ m * t ^ (M - m)) := by gcongr
        _ = ‖(genEulerPoly c AC m).eval (y : ℂ)‖ * t ^ M := by
            rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hm).le]
    have hrem : ‖kernelTaylorRem M y c A t‖ ≤ K + ∑ m ∈ Finset.range M,
        ‖(genEulerPoly c AC m).eval (y : ℂ)‖ * (t ^ m / (m.factorial : ℝ)) :=
      (norm_sub_le _ _).trans (add_le_add (hK t htρ.le) ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun m _ ↦ by rw [norm_mul, norm_div, norm_pow, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, Complex.norm_natCast])))
    have hC_mul : C_tail * t ^ M ≤ (max B₀ C_tail + 1) * t ^ M :=
      mul_le_mul_of_nonneg_right (by linarith [le_max_right B₀ C_tail]) (pow_nonneg ht M)
    dsimp [C_tail] at hC_mul; linarith

private lemma ring_choose_neg_succ (s : ℂ) (m : ℕ) :
    Ring.choose (-s) (m + 1) = Ring.choose (-s) m * ((-s - (m : ℂ)) / ((m : ℂ) + 1)) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
    descPochhammer_succ_right ℤ m, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one, npow_zero, nsmul_eq_mul, mul_one,
    show ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring]
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1_ne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp [hm_ne, hm1_ne]

private lemma differentiable_ring_choose_neg (m : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ Ring.choose (-s) m) := by
  induction m with
  | zero => simpa only [Ring.choose_zero_right] using differentiable_const (1 : ℂ)
  | succ m ih =>
    simp_rw [ring_choose_neg_succ]; exact ih.mul (((differentiable_id.neg).sub_const _).div_const _)

private lemma gamma_choose_identity {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    (-1 : ℂ) ^ m * Complex.Gamma (s + (m : ℂ)) / (m.factorial : ℂ) * (Complex.Gamma s)⁻¹ =
      Ring.choose (-s) m := by
  induction m with
  | zero => simp [mul_inv_cancel₀ (gamma_ne_zero_of_re_pos hs)]
  | succ m ih =>
    rw [ring_choose_neg_succ, ← ih]
    have hsm_ne : s + (m : ℂ) ≠ 0 := fun h ↦ by
      have hre := congr_arg Complex.re h; simp at hre; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_ne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [show Complex.Gamma (s + ((m + 1 : ℕ) : ℂ)) = (s + (m : ℂ)) * Complex.Gamma (s + (m : ℂ))
        by rw [show s + ((m + 1 : ℕ) : ℂ) = (s + (m : ℂ)) + 1 by push_cast; ring]
           exact Complex.Gamma_add_one _ hsm_ne,
      show ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring, pow_succ]
    field_simp [hm_ne, hm1_ne]; ring

private lemma exp_neg_sub_mul_genEulerKernel {r : ℕ} (x y : ℝ) (c : ℂ) (AC : Fin r → ℂ) (t : ℝ) :
    (Real.exp (-(x - y) * t) : ℂ) * genEulerKernel (y : ℂ) c AC (-t) =
      (Real.exp (-x * t) : ℂ) * genEulerKernel 0 c AC (-t) := by
  simp only [genEulerKernel_def, zero_mul, Complex.exp_zero, mul_one]
  rw [mul_div_assoc', mul_div_assoc']; congr 1
  rw [← mul_assoc, mul_right_comm _ ((2 : ℂ) ^ r), show (Real.exp (-(x - y) * t) : ℂ) *
    Complex.exp ((y : ℂ) * (-t : ℂ)) = (Real.exp (-x * t) : ℂ) by
      rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring,
    mul_comm]

private lemma integrableOn_exp_neg_mul_cpow_genEulerKernel {r : ℕ} {x y : ℝ} {c : ℂ}
    {A : Fin r → ℝ} (hx : 0 < x) (hc_re : c.re ≤ 0) (hA : ∀ l : Fin r, 0 < A l)
    (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-(x - y) * t) : ℂ) * (t : ℂ) ^ (s - 1) *
        genEulerKernel (y : ℂ) c (fun l ↦ (A l : ℂ)) (-t)) (Set.Ioi 0) := by
  let AC : Fin r → ℂ := fun l ↦ (A l : ℂ)
  have heq : Set.EqOn (fun t : ℝ ↦ (Real.exp (-x * t) : ℂ) * (t : ℂ) ^ (s - 1) *
      genEulerKernel 0 c AC (-t)) (fun t : ℝ ↦ (Real.exp (-(x - y) * t) : ℂ) * (t : ℂ) ^ (s - 1) *
        genEulerKernel (y : ℂ) c AC (-t)) (Set.Ioi 0) := fun t _ ↦ by
    dsimp only; rw [mul_right_comm, ← exp_neg_sub_mul_genEulerKernel x y c AC t]; ring
  obtain ⟨K, _, hK⟩ := exists_norm_genEulerKernel_sub_taylor_le 0 le_rfl hA hc_re hc_ne
  refine IntegrableOn.congr_fun (Integrable.mono' ((integrableOn_rpow_mul_exp_neg_Ioi
    (a := s.re - 1) (b := x) (by linarith) hx).const_mul K) ((((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
      (Complex.continuous_ofReal.continuousOn.cpow_const fun _ ht ↦
        Complex.ofReal_mem_slitPlane.mpr ht)).mul (continuousOn_genEulerKernel_neg hc_re hA 0
        Subset.rfl)).aestronglyMeasurable measurableSet_Ioi) ?_) heq measurableSet_Ioi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hKt := hK t (ht : 0 < t).le
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at hKt
  dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re, mul_comm K, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKt
    (Real.rpow_nonneg (ht : 0 < t).le _)) (Real.exp_pos _).le).trans_eq (by ring)

private lemma differentiableOn_taylorSubtractedMellin_integral {r : ℕ} (M : ℕ) {x y : ℝ}
    {c : ℂ} {A : Fin r → ℝ} (hy : 0 ≤ y) (hyx : y < x) (hA : ∀ l : Fin r, 0 < A l)
    (hc_re : c.re ≤ 0) (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-(x - y) * t) : ℂ) * (t : ℂ) ^ (s - 1) * kernelTaylorRem M y c A t)
      {s : ℂ | -(M : ℝ) < s.re} := by
  obtain ⟨C, _, hC⟩ := exists_norm_genEulerKernel_sub_taylor_le M hy hA hc_re hc_ne
  let K : ℝ → ℂ := fun t ↦ (Real.exp (-(x - y) * t) : ℂ) * kernelTaylorRem M y c A t
  have hK_cont : ContinuousOn K (Set.Ioi 0) := (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.mul
      ((continuousOn_genEulerKernel_neg hc_re hA y Subset.rfl).sub (by fun_prop))
  have hxy : 0 < x - y := sub_pos.mpr hyx; intro s₀ hs₀; have hs₀M : -(M : ℝ) < s₀.re := hs₀
  let δ : ℝ := min 1 ((s₀.re + (M : ℝ)) / 2); have hδ0 : 0 < δ := lt_min zero_lt_one (by linarith)
  let aMin : ℝ := s₀.re - δ; let aMax : ℝ := s₀.re + δ; let ε : ℝ := (aMin + (M : ℝ)) / 2
  have hε0 : 0 < ε := by
    have : δ ≤ (s₀.re + (M : ℝ)) / 2 := min_le_right _ _; dsimp [ε, aMin]; linarith
  have hK_norm : ∀ t : ℝ, 0 ≤ t → ‖K t‖ ≤ Real.exp (-(x - y) * t) * (C * t ^ M) := fun t ht ↦ by
    dsimp [K]; rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]; gcongr; exact hC t ht
  have hInt : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s₀ - 1) * K t) (Set.Ioi 0) :=
    Integrable.mono' ((integrableOn_rpow_mul_exp_neg_Ioi (a := s₀.re + M - 1) (b := x - y)
      (by linarith) hxy).const_mul C) (((Complex.continuous_ofReal.continuousOn.cpow_const
        fun _ ht ↦ Complex.ofReal_mem_slitPlane.mpr ht).mul hK_cont).aestronglyMeasurable
        measurableSet_Ioi) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; have ht0 : 0 < t := ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
      exact (mul_le_mul_of_nonneg_left (hK_norm t ht0.le) (Real.rpow_nonneg ht0.le _)).trans_eq
        (by rw [← show t ^ (s₀.re - 1) * t ^ M = t ^ (s₀.re + (M : ℝ) - 1) by
          rw [← Real.rpow_natCast t M, ← Real.rpow_add ht0]; congr 1; ring]; ring))
  let c₁ : ℝ := Real.exp (x - y) * ε⁻¹ * C
  let bound : ℝ → ℝ := fun t ↦ c₁ * (t ^ (ε - 1) * Real.exp (-(x - y) * t)) +
    C * (t ^ (aMax + (M : ℝ)) * Real.exp (-(x - y) * t))
  have hb_int : IntegrableOn bound (Set.Ioi 0) := ((integrableOn_rpow_mul_exp_neg_Ioi (a := ε - 1)
    (b := x - y) (by linarith) hxy).const_mul c₁).add ((integrableOn_rpow_mul_exp_neg_Ioi
      (a := aMax + (M : ℝ)) (b := x - y)
      (by have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; dsimp [aMax]; linarith) hxy).const_mul C)
  rw [show (fun s : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(x - y) * t) : ℂ) * (t : ℂ) ^ (s - 1)
      * kernelTaylorRem M y c A t) = fun s : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * K t
    from funext fun s ↦ setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [K]; ring]
  refine (differentiableOn_cpow_mul_integral measurableSet_Ioi Subset.rfl hK_cont hδ0 hInt hb_int
    fun t ht s hs ↦ ?_).differentiableWithinAt
  have ht0 : 0 < t := ht; have hs_dist := abs_re_sub_le_of_mem_ball hs
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK_norm t ht0.le)
    (Real.rpow_nonneg ht0.le _)) (abs_nonneg _)).trans ?_
  dsimp only [bound]; rcases le_or_gt t 1 with ht1 | ht1
  · have hlog : |Real.log t| ≤ ε⁻¹ * t ^ (-ε) := by
      rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1)]
      have hle := Real.neg_rpow_div_le_log ht0.le hε0; rw [neg_div, div_eq_inv_mul] at hle; linarith
    have hrpow := Real.rpow_le_rpow_of_exponent_ge ht0 ht1
      (by dsimp [aMin]; linarith [(abs_le.mp hs_dist).1] : aMin - 1 ≤ s.re - 1)
    have hexp1 : (1 : ℝ) ≤ Real.exp (x - y) * Real.exp (-(x - y) * t) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [hxy, ht1])
    calc |Real.log t| * (t ^ (s.re - 1) * (Real.exp (-(x - y) * t) * (C * t ^ M)))
        ≤ (ε⁻¹ * t ^ (-ε)) * (t ^ (aMin - 1) * (1 * (C * t ^ M))) := by
          gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith [hxy, ht0])
      _ = ε⁻¹ * C * t ^ (ε - 1) * 1 := by
          rw [← show t ^ (-ε) * t ^ (aMin - 1) * t ^ M = t ^ (ε - 1) by
            rw [← Real.rpow_natCast t M, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
            congr 1; dsimp [ε]; ring]; ring
      _ ≤ ε⁻¹ * C * t ^ (ε - 1) * (Real.exp (x - y) * Real.exp (-(x - y) * t)) := by gcongr
      _ ≤ _ := (le_add_of_nonneg_right (by positivity)).trans_eq' (by dsimp [c₁]; ring)
  · have hlog : |Real.log t| ≤ t := by
      rw [abs_of_nonneg (Real.log_nonneg ht1.le)]; linarith [Real.log_le_sub_one_of_pos ht0]
    have hrpow := Real.rpow_le_rpow_of_exponent_le ht1.le
      (by dsimp [aMax]; linarith [(abs_le.mp hs_dist).2] : s.re - 1 ≤ aMax - 1)
    calc |Real.log t| * (t ^ (s.re - 1) * (Real.exp (-(x - y) * t) * (C * t ^ M)))
        ≤ t * (t ^ (aMax - 1) * (Real.exp (-(x - y) * t) * (C * t ^ M))) := by gcongr
      _ = C * (t ^ (aMax + (M : ℝ)) * Real.exp (-(x - y) * t)) := by
          rw [← show t * t ^ (aMax - 1) * t ^ M = t ^ (aMax + (M : ℝ)) by
            nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_natCast t M, ← Real.rpow_add ht0,
              ← Real.rpow_add ht0]; congr 1; ring]; ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- `taylorSubtractedMellin M · x y c A` is complex-differentiable on $\mathrm{Re}(s) > -M$. -/
theorem differentiableOn_taylorSubtractedMellin {r : ℕ} (M : ℕ) {x y : ℝ} {c : ℂ}
    {A : Fin r → ℝ} (hy : 0 ≤ y) (hyx : y < x) (hA : ∀ l : Fin r, 0 < A l)
    (hc_re : c.re ≤ 0) (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) :
    DifferentiableOn ℂ (fun s : ℂ ↦ taylorSubtractedMellin M s x y c A)
      {s : ℂ | -(M : ℝ) < s.re} := by
  have hxy_ne : ((x - y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hyx).ne'
  have hsum_diff : Differentiable ℂ (fun s : ℂ ↦ ∑ m ∈ Finset.range M,
      Ring.choose (-s) m * (genEulerPoly c (fun l ↦ (A l : ℂ)) m).eval (y : ℂ) *
        ((x - y : ℝ) : ℂ) ^ (-s - (m : ℂ))) :=
    Differentiable.fun_sum fun m _ ↦ ((differentiable_ring_choose_neg m).mul_const _).mul
      (((differentiable_id.neg).sub_const _).const_cpow (Or.inl hxy_ne))
  exact hsum_diff.differentiableOn.add (Complex.differentiable_one_div_Gamma.differentiableOn.mul
    (differentiableOn_taylorSubtractedMellin_integral M hy hyx hA hc_re hc_ne))

private lemma prod_tsum_eq_tsum_prod {r : ℕ} (g : Fin r → ℕ → ℂ)
    (hg : ∀ l : Fin r, Summable fun m : ℕ ↦ ‖g l m‖) :
    Summable (fun M : Fin r → ℕ ↦ ‖∏ l : Fin r, g l (M l)‖) ∧
      (∏ l : Fin r, ∑' m : ℕ, g l m) = ∑' M : Fin r → ℕ, ∏ l : Fin r, g l (M l) := by
  induction r with
  | zero => exact ⟨Summable.of_finite, by simp⟩
  | succ r ih =>
    obtain ⟨hsum_tail, hprod_tail⟩ := ih (fun l ↦ g l.succ) (fun l ↦ hg l.succ)
    let e : ℕ × (Fin r → ℕ) ≃ (Fin (r + 1) → ℕ) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun M ↦ (M 0, Fin.tail M), fun _ ↦ rfl, Fin.cons_self_tail⟩
    have hnorm : Summable (fun M : Fin (r + 1) → ℕ ↦ ‖∏ l : Fin (r + 1), g l (M l)‖) := by
      rw [← e.summable_iff]; exact ((hg 0).mul_norm hsum_tail).congr fun p ↦ by
        simp only [Function.comp_def, e, Fin.prod_univ_succ, norm_mul]; rfl
    refine ⟨hnorm, ?_⟩
    rw [Fin.prod_univ_succ, hprod_tail, tsum_mul_tsum_of_summable_norm (hg 0)
      (by simpa only [norm_norm] using hsum_tail)]
    exact (tsum_congr fun p ↦ by simp only [e, Fin.prod_univ_succ]; rfl).trans
      (Equiv.tsum_eq e (fun M ↦ ∏ l, g l (M l)))

/-- Mellin integral formula for `genEulerZeta` on $\mathrm{Re}(s) > r$:
$\Gamma(s)^{-1} \int_0^\infty e^{-xt} t^{s-1} K_0(c; A; -t)\,dt = \zeta_E(s, x, c; A)$. -/
theorem integral_Ioi_genEulerKernel_eq_genEulerZeta {r : ℕ} {s : ℂ} {x : ℝ} {c : ℂ}
    {A : Fin r → ℝ} (hx : 0 < x) (hc_re : c.re ≤ 0) (hA : ∀ l : Fin r, 0 < A l)
    (hs : (r : ℝ) < s.re) : (Complex.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
      (Real.exp (-x * t) : ℂ) * (t : ℂ) ^ (s - 1) * genEulerKernel 0 c (fun l ↦ (A l : ℂ)) (-t) =
      genEulerZeta s x c A := by
  let AC : Fin r → ℂ := fun l ↦ (A l : ℂ); have hs0 : 0 < s.re := lt_of_le_of_lt
    (Nat.cast_nonneg r) hs
  let denom : (Fin r → ℕ) → ℝ := fun M ↦ (∑ l : Fin r, A l * (M l : ℝ)) + x
  let F : (Fin r → ℕ) → ℝ → ℂ := fun M t ↦ Complex.exp (c * ∑ l : Fin r, AC l * (M l : ℂ)) *
    ((t : ℂ) ^ (s - 1) * Complex.exp (-((denom M : ℝ) : ℂ) * (t : ℂ)))
  have hF_eq : ∀ t : ℝ, 0 < t → (Real.exp (-x * t) : ℂ) * (t : ℂ) ^ (s - 1) *
      genEulerKernel 0 c AC (-t) = (2 : ℂ) ^ r * ∑' M : Fin r → ℕ, F M t := fun t ht ↦ by
    have hlt1 : ∀ l : Fin r, ‖Complex.exp (AC l * (-(t : ℂ) + c))‖ < 1 := fun l ↦ by
      have hre : (AC l * (-(t : ℂ) + c)).re = A l * (-t + c.re) := by simp [AC]
      rw [Complex.norm_exp, Real.exp_lt_one_iff, hre]; nlinarith [hA l]
    have hg_sum : ∀ l : Fin r, Summable fun m : ℕ ↦ ‖Complex.exp (AC l * (-(t : ℂ) + c)) ^ m‖ :=
      fun l ↦ by simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) (hlt1 l)
    obtain ⟨hsum_norm, hprod⟩ := prod_tsum_eq_tsum_prod _ hg_sum
    rw [genEulerKernel_def, zero_mul, Complex.exp_zero, mul_one, div_eq_mul_inv,
      ← Finset.prod_inv_distrib]
    simp_rw [fun l ↦ (tsum_geometric_of_norm_lt_one (hlt1 l)).symm]
    rw [hprod, mul_left_comm _ ((2 : ℂ) ^ r), ← hsum_norm.of_norm.tsum_mul_left]; congr 1
    refine tsum_congr fun M ↦ ?_
    have hexp_x : (Real.exp (-x * t) : ℂ) * Complex.exp (-((∑ l : Fin r, A l * (M l : ℝ) : ℝ) : ℂ)
        * (t : ℂ)) = Complex.exp (-((denom M : ℝ) : ℂ) * (t : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; dsimp [denom]; push_cast; ring
    change (Real.exp (-x * t) : ℂ) * (t : ℂ) ^ (s - 1) * ∏ l ∈ Finset.univ, Complex.exp ((A l : ℂ)
      * (-(t : ℂ) + c)) ^ M l = Complex.exp (c * ∑ l : Fin r, (A l : ℂ) * (M l : ℂ)) *
      ((t : ℂ) ^ (s - 1) * Complex.exp (-((denom M : ℝ) : ℂ) * (t : ℂ)))
    rw [prod_exp_pow_eq c A t Finset.univ M]
    linear_combination ((t : ℂ) ^ (s - 1) * Complex.exp (c * ∑ l : Fin r, (A l : ℂ) * (M l : ℂ)))
      * hexp_x
  have hF_norm_int : ∀ M : Fin r → ℕ, ∫ t in Set.Ioi (0 : ℝ), ‖F M t‖ =
      ‖Complex.exp (c * ∑ l : Fin r, AC l * (M l : ℂ)) / ((denom M : ℝ) : ℂ) ^ s‖ *
        Real.Gamma s.re := fun M ↦ by
    have hden := denom_pos_of_pos hx hA M
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by dsimp only [F]; simp only [norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (ht : 0 < t), Complex.norm_exp, Complex.sub_re,
        Complex.one_re, show (-((denom M : ℝ) : ℂ) * (t : ℂ)).re = -(denom M * t) by simp] :
        Set.EqOn _ (fun t : ℝ ↦ ‖Complex.exp (c * ∑ l : Fin r, AC l * (M l : ℂ))‖ *
          (t ^ (s.re - 1) * Real.exp (-(denom M * t)))) (Set.Ioi 0)),
      integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hden, norm_div,
      Complex.norm_cpow_eq_rpow_re_of_pos hden, one_div, Real.inv_rpow hden.le, div_eq_mul_inv]
    ring
  have hF_norm_sum : Summable fun M : Fin r → ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F M t‖ := by
    simp_rw [hF_norm_int]; exact ((summable_norm_genEulerZeta hx hc_re hA hs).mul_right
      (Real.Gamma s.re)).congr fun M ↦ by dsimp [denom, AC]; rw [Complex.ofReal_add]
  have hF_int : ∀ M : Fin r → ℕ, IntegrableOn (F M) (Set.Ioi 0) :=
    fun M ↦ integrableOn_const_mul_cpow_exp_neg (denom_pos_of_pos hx hA M) hs0
  have hint_congr : (∫ t in Set.Ioi (0 : ℝ), (Real.exp (-x * t) : ℂ) * (t : ℂ) ^ (s - 1) *
      genEulerKernel 0 c AC (-t)) = (2 : ℂ) ^ r * ∫ t in Set.Ioi (0 : ℝ), ∑' M : Fin r → ℕ,
      F M t := by rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi hF_eq
  have hF_eval : ∀ M : Fin r → ℕ, ∫ t in Set.Ioi (0 : ℝ), F M t = Complex.Gamma s *
      (Complex.exp (c * ∑ l : Fin r, AC l * (M l : ℂ)) / ((denom M : ℝ) : ℂ) ^ s) := fun M ↦ by
    rw [integral_const_mul_cpow_exp_neg (denom_pos_of_pos hx hA M) hs0]; ring
  rw [hint_congr, ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]; simp_rw [hF_eval]
  rw [((summable_genEulerZeta (s := s) hx hc_re hA hs).congr fun M ↦ by
    dsimp only [denom, AC]; rw [Complex.ofReal_add]).tsum_mul_left, genEulerZeta_def]
  simp only [denom, AC, Complex.ofReal_add]; field_simp [gamma_ne_zero_of_re_pos hs0]

/-- On $\mathrm{Re}(s) > r$, `taylorSubtractedMellin M s x y c A = genEulerZeta s x c A`. -/
theorem taylorSubtractedMellin_eq_genEulerZeta {r : ℕ} (M : ℕ) {s : ℂ} {x y : ℝ} {c : ℂ}
    {A : Fin r → ℝ} (hy : 0 ≤ y) (hyx : y < x) (hA : ∀ l : Fin r, 0 < A l)
    (hc_re : c.re ≤ 0) (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1)
    (hs : (r : ℝ) < s.re) : taylorSubtractedMellin M s x y c A = genEulerZeta s x c A := by
  let AC : Fin r → ℂ := fun l ↦ (A l : ℂ); have hx : 0 < x := lt_of_le_of_lt hy hyx
  have hxy : 0 < x - y := sub_pos.mpr hyx
  have hs0 : 0 < s.re := lt_of_le_of_lt (Nat.cast_nonneg r) hs
  have hterm_eq : ∀ m : ℕ, Set.EqOn (fun t : ℝ ↦ ((genEulerPoly c AC m).eval (y : ℂ) *
      (-1 : ℂ) ^ m / (m.factorial : ℂ)) * ((t : ℂ) ^ (s + (m : ℂ) - 1) *
        Complex.exp (-((x - y : ℝ) : ℂ) * (t : ℂ)))) (fun t : ℝ ↦ (Real.exp (-(x - y) * t) : ℂ) *
          (t : ℂ) ^ (s - 1) * ((genEulerPoly c AC m).eval (y : ℂ) *
            ((-t : ℂ) ^ m / (m.factorial : ℂ)))) (Set.Ioi 0) := fun m t ht ↦ by
    have hpow : (t : ℂ) ^ (s - 1) * (-t : ℂ) ^ m = (-1 : ℂ) ^ m * (t : ℂ) ^ (s + (m : ℂ) - 1) := by
      rw [show (-t : ℂ) = (-1 : ℂ) * (t : ℂ) by ring, mul_pow, ← Complex.cpow_natCast (t : ℂ) m,
        ← mul_assoc, mul_comm ((t : ℂ) ^ (s - 1)), mul_assoc,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))]; congr 2; ring
    dsimp only; rw [Complex.ofReal_exp, show (-(x - y) * t : ℝ) = -((x - y) * t) by ring,
      Complex.ofReal_neg, Complex.ofReal_mul,
      show -((x - y : ℝ) : ℂ) * (t : ℂ) = -(((x - y : ℝ) : ℂ) * t) by ring]
    linear_combination -((genEulerPoly c AC m).eval (y : ℂ) *
      Complex.exp (-(((x - y : ℝ) : ℂ) * (t : ℂ))) / (m.factorial : ℂ)) * hpow
  have hsm0 : ∀ m : ℕ, 0 < (s + (m : ℂ)).re := fun m ↦ by
    simp only [Complex.add_re, Complex.natCast_re]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hterm_int : ∀ m : ℕ, IntegrableOn (fun t : ℝ ↦ (Real.exp (-(x - y) * t) : ℂ) *
      (t : ℂ) ^ (s - 1) * ((genEulerPoly c AC m).eval (y : ℂ) * ((-t : ℂ) ^ m /
        (m.factorial : ℂ)))) (Set.Ioi 0) := fun m ↦ IntegrableOn.congr_fun
    (integrableOn_const_mul_cpow_exp_neg hxy (hsm0 m)) (hterm_eq m) measurableSet_Ioi
  have hterm_eval : ∀ m : ℕ, (Complex.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
      (Real.exp (-(x - y) * t) : ℂ) * (t : ℂ) ^ (s - 1) * ((genEulerPoly c AC m).eval (y : ℂ) *
        ((-t : ℂ) ^ m / (m.factorial : ℂ))) = Ring.choose (-s) m *
          (genEulerPoly c AC m).eval (y : ℂ) * ((x - y : ℝ) : ℂ) ^ (-s - (m : ℂ)) := fun m ↦ by
    rw [← setIntegral_congr_fun measurableSet_Ioi (hterm_eq m),
      integral_const_mul_cpow_exp_neg hxy (hsm0 m),
      show ((x - y : ℝ) : ℂ) ^ (s + (m : ℂ)) = (((x - y : ℝ) : ℂ) ^ (-s - (m : ℂ)))⁻¹ by
        rw [← Complex.cpow_neg]; congr 1; ring, div_inv_eq_mul, ← gamma_choose_identity hs0 m]; ring
  rw [taylorSubtractedMellin_def, setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by
      dsimp only; rw [mul_sub, Finset.mul_sum] : Set.EqOn _ (fun t : ℝ ↦ (Real.exp (-(x - y) * t)
        : ℂ) * (t : ℂ) ^ (s - 1) * genEulerKernel (y : ℂ) c AC (-t) - ∑ m ∈ Finset.range M,
        (Real.exp (-(x - y) * t) : ℂ) * (t : ℂ) ^ (s - 1) * ((genEulerPoly c AC m).eval (y : ℂ) *
          ((-t : ℂ) ^ m / (m.factorial : ℂ)))) (Set.Ioi 0)),
    integral_sub (integrableOn_exp_neg_mul_cpow_genEulerKernel hx hc_re hA hc_ne hs0)
      (integrable_finsetSum _ fun m _ ↦ hterm_int m),
    setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by
      rw [mul_right_comm _ ((t : ℂ) ^ (s - 1)), exp_neg_sub_mul_genEulerKernel x y c AC t]; ring :
      Set.EqOn _ (fun t : ℝ ↦ (Real.exp (-x * t) : ℂ) * (t : ℂ) ^ (s - 1) *
        genEulerKernel 0 c AC (-t)) (Set.Ioi 0)),
    integral_finsetSum _ fun m _ ↦ hterm_int m, mul_sub, Finset.mul_sum]
  simp_rw [hterm_eval]; dsimp only [AC]
  rw [add_sub_cancel, integral_Ioi_genEulerKernel_eq_genEulerZeta hx hc_re hA hs]

private lemma convex_halfSpace_re_gt (a : ℝ) : Convex ℝ {s : ℂ | a < s.re} := by
  intro s₁ hs₁ s₂ hs₂ p q hp hq hpq; change a < (p • s₁ + q • s₂).re
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hs₁' : a < s₁.re := hs₁; have hs₂' : a < s₂.re := hs₂
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · have : q = 1 := by linarith
    subst this; linarith
  · linarith [mul_lt_mul_of_pos_left hs₁' hp_pos, mul_le_mul_of_nonneg_left hs₂'.le hq,
      (show p * a + q * a = a by rw [← add_mul, hpq, one_mul])]

/-- On $\mathrm{Re}(s) > -M$, `taylorSubtractedMellin M s x y c A = genEulerZetaCont s x c A`. -/
theorem taylorSubtractedMellin_eq_genEulerZetaCont {r : ℕ} (M : ℕ) {s : ℂ} {x y : ℝ} {c : ℂ}
    {A : Fin r → ℝ} (hy : 0 ≤ y) (hyx : y < x) (hA : ∀ l : Fin r, 0 < A l)
    (hc_re : c.re ≤ 0) (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1)
    (hs : -(M : ℝ) < s.re) : taylorSubtractedMellin M s x y c A = genEulerZetaCont s x c A := by
  have hx : 0 < x := lt_of_le_of_lt hy hyx; let M₀ : ℕ := Nat.floor (max 0 (-s.re)) + 1
  have hsM₀ : -(M₀ : ℝ) < s.re := by
    have hlt : max 0 (-s.re) < (M₀ : ℝ) := by dsimp [M₀]; exact_mod_cast Nat.lt_floor_add_one _
    linarith [le_max_right 0 (-s.re)]
  let N : ℕ := max M M₀
  have hagree : ∀ (K : ℕ) (z : ℝ), 0 ≤ z → z < x → ∀ w : ℂ, -(K : ℝ) < w.re → K ≤ N →
      taylorSubtractedMellin K w x z c A = taylorSubtractedMellin N w x 0 c A :=
    fun K z hz hzx w hwK hKN ↦ ((differentiableOn_taylorSubtractedMellin K hz hzx hA hc_re
      hc_ne).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
      |>.eqOn_of_preconnected_of_eventuallyEq (((differentiableOn_taylorSubtractedMellin N le_rfl hx
        hA hc_re hc_ne).mono fun u hu ↦ lt_of_le_of_lt (by
          exact_mod_cast neg_le_neg (Nat.cast_le.mpr hKN) : -(N : ℝ) ≤ -(K : ℝ)) hu).analyticOnNhd
        (isOpen_lt continuous_const Complex.continuous_re))
      (convex_halfSpace_re_gt (-(K : ℝ))).isPreconnected (by
        change -(K : ℝ) < ((r : ℂ) + 1).re; simp
        linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
      (by filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by simp : (r : ℝ) < ((r : ℂ) + 1).re)] with u hu
          rw [taylorSubtractedMellin_eq_genEulerZeta K hz hzx hA hc_re hc_ne hu,
            taylorSubtractedMellin_eq_genEulerZeta N le_rfl hx hA hc_re hc_ne hu]) hwK)
  exact (hagree M y hy hyx s hs (le_max_left M M₀)).trans
    (hagree M₀ 0 le_rfl hx s hsM₀ (le_max_right M M₀)).symm

/-- `genEulerZetaCont · x c A` is an entire function on $\mathbb{C}$. -/
theorem differentiable_genEulerZetaCont {r : ℕ} {x : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hx : 0 < x) (hA : ∀ l : Fin r, 0 < A l) (hc_re : c.re ≤ 0)
    (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) :
    Differentiable ℂ (fun s : ℂ ↦ genEulerZetaCont s x c A) := fun s₀ ↦ by
  let M : ℕ := Nat.floor (max 0 (-s₀.re)) + 1
  have hs₀U : s₀ ∈ {s : ℂ | -(M : ℝ) < s.re} := by
    change -(M : ℝ) < s₀.re
    have hlt : max 0 (-s₀.re) < (M : ℝ) := by dsimp [M]; exact_mod_cast Nat.lt_floor_add_one _
    linarith [le_max_right 0 (-s₀.re)]
  refine ((differentiableOn_taylorSubtractedMellin M le_rfl hx hA hc_re hc_ne).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀U)).congr_of_eventuallyEq
    (by filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀U] with s hs
        exact (taylorSubtractedMellin_eq_genEulerZetaCont M le_rfl hx hA hc_re hc_ne hs).symm)

/-- On $\mathrm{Re}(s) > r$, `genEulerZetaCont s x c A = genEulerZeta s x c A`. -/
theorem genEulerZetaCont_eq_genEulerZeta {r : ℕ} {s : ℂ} {x : ℝ} {c : ℂ} {A : Fin r → ℝ}
    (hx : 0 < x) (hA : ∀ l : Fin r, 0 < A l) (hc_re : c.re ≤ 0)
    (hc_ne : ∀ l : Fin r, Complex.exp ((A l : ℂ) * c) ≠ 1) (hs : (r : ℝ) < s.re) :
    genEulerZetaCont s x c A = genEulerZeta s x c A := by
  have hs0 : (0 : ℝ) < s.re := lt_of_le_of_lt (Nat.cast_nonneg r) hs
  rw [← taylorSubtractedMellin_eq_genEulerZetaCont 0 le_rfl hx hA hc_re hc_ne (by simpa using hs0),
    taylorSubtractedMellin_eq_genEulerZeta 0 le_rfl hx hA hc_re hc_ne hs]

end AnalyticContinuation

end Papers.arxiv_2312_00974
