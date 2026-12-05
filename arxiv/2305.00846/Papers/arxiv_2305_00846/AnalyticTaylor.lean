module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayad Al-Saidi, Alexey Kuznetsov, Mikhail
   Nediak, "On ordered beta distribution and the generalized incomplete beta function",
   arXiv:2305.00846 (v1), https://arxiv.org/abs/2305.00846. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00846.Properties
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Polynomial

/-!
# Analytic Continuation and Taylor Expansion of the Normalized Generalized Incomplete Beta Function

This module formalizes Section 3 Proposition 2, the post-Proposition
2 analyticity and polynomiality remarks, and Section 4.1 of
Al-Saidi, Kuznetsov, and Nediak (`arXiv:2305.00846v1`):

* Complex analytic continuations `genBetaRegComplex` and `genIncompleteBetaComplex` agreeing with
  `genBetaReg` and `genIncompleteBeta` on $(0, 1)$ (`genBetaReg_succ_eq_integral`,
  `genBetaRegComplex_eq_genBetaReg`, `genIncompleteBetaComplex_eq_genIncompleteBeta`).
* Analyticity of `genBetaRegComplex` on $\mathbb{C} \setminus [1, \infty)$
  (`differentiableOn_genBetaRegComplex`, Proposition 2), analyticity of `genIncompleteBetaComplex`
  on $\mathbb{C} \setminus ((-\infty, 0] \cup [1, \infty))$
  (`differentiableOn_genIncompleteBetaComplex`), and polynomiality when $b_i \in \mathbb{N}$ with
  $b_i \ge 1$ (`exists_polynomial_genBetaReg_of_nat_pos` on $(0, 1]$,
  `exists_polynomial_genIncompleteBeta_of_nat_pos` on $[0, 1]$).
* Recursive Taylor coefficients `taylorBetaCoeff` (`taylorBetaCoeff_one`,
  `taylorBetaCoeff_succ`), Taylor series convergence on $(0, 1)$ (`hasSum_taylorBetaCoeff`) and on
  the open complex unit disk $|z| < 1$ (`hasSum_taylorBetaCoeff_complex`,
  `hasSum_taylorBetaCoeff_one_complex`, Proposition 3), coefficient decay $c_k^{(n)} \to 0$
  (`tendsto_taylorBetaCoeff_zero`), and the $O(2^{-N})$ truncation error bound
  `taylorBetaApprox_error_bound` on $(0, 1/2]$.
-/

public section

namespace Papers.arxiv_2305_00846

open MeasureTheory Set Filter Finset
open scoped BigOperators Topology Nat

private lemma ae_Ioc_mem_Ioo :
    ∀ᵐ y ∂volume.restrict (Set.Ioc (0 : ℝ) 1), y ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine ae_iff.mpr (measure_mono_null (t := ({1} : Set ℝ)) (fun y hy ↦ ?_) Real.volume_singleton)
  simp only [Set.mem_ofPred_eq, not_imp, Set.mem_Ioc, Set.mem_Ioo, not_and, not_lt] at hy
  exact mem_singleton_iff.mpr (le_antisymm hy.1.2 (hy.2 hy.1.1))

private lemma polynomial_eval_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_pos_of_pos {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 < a i) :
    0 < ∑ i : Fin (n + 1), a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty

/-! ### Recursive Integral Identity and Complex Analytic Continuation -/

/-- Analytic continuation of the normalized generalized incomplete beta function
$\beta(a_1, \dots, a_n; b_1, \dots, b_n \mid z)$ to $\mathbb{C} \setminus [1, \infty)$, defined
recursively via Equation `beta_integral_identity`. -/
noncomputable def genBetaRegComplex : {n : ℕ} → (a b : Fin n → ℝ) → ℂ → ℂ
  | 0, _, _, _ => 1
  | n + 1, a, b, z =>
    ∫ y in (0 : ℝ)..1,
      (y : ℂ) ^ ((∑ i : Fin (n + 1), a i : ℝ) - 1 : ℂ) *
        (1 - (y : ℂ) * z) ^ ((b (Fin.last n) - 1 : ℝ) : ℂ) *
        genBetaRegComplex (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc) ((y : ℂ) * z)

@[simp]
theorem genBetaRegComplex_zero (a b : Fin 0 → ℝ) (z : ℂ) :
    genBetaRegComplex a b z = 1 := by simp [genBetaRegComplex]

theorem genBetaRegComplex_succ {n : ℕ} (a b : Fin (n + 1) → ℝ) (z : ℂ) :
    genBetaRegComplex a b z =
      ∫ y in (0 : ℝ)..1,
        (y : ℂ) ^ ((∑ i : Fin (n + 1), a i : ℝ) - 1 : ℂ) *
          (1 - (y : ℂ) * z) ^ ((b (Fin.last n) - 1 : ℝ) : ℂ) *
          genBetaRegComplex (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc) ((y : ℂ) * z) := by
  simp [genBetaRegComplex]

/-- Recursive integral identity for the normalized generalized incomplete beta function (Equation
`beta_integral_identity`): for $z \in (0, 1)$ and $a_i, b_i > 0$,
$\beta(a_1, \dots, a_{n+1}; b_1, \dots, b_{n+1} \mid z) = \int_0^1 y^{\sum_{i=1}^{n+1} a_i - 1}
(1 - y z)^{b_{n+1} - 1} \beta(a_1, \dots, a_n; b_1, \dots, b_n \mid y z)\,dy$. -/
theorem genBetaReg_succ_eq_integral {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    genBetaReg a b z =
      ∫ y in (0 : ℝ)..1,
        y ^ ((∑ i : Fin (n + 1), a i) - 1) * (1 - y * z) ^ (b (Fin.last n) - 1) *
          genBetaReg (fun i : Fin n ↦ a i.castSucc) (fun i : Fin n ↦ b i.castSucc) (y * z) := by
  let a' : Fin n → ℝ := fun i ↦ a i.castSucc
  let b' : Fin n → ℝ := fun i ↦ b i.castSucc
  let A : ℝ := ∑ i : Fin (n + 1), a i
  let A' : ℝ := ∑ i : Fin n, a' i
  have hA_split : A = A' + a (Fin.last n) := Fin.sum_univ_castSucc a
  have hz_ne : z ≠ 0 := hz.1.ne'
  rw [genBetaReg_def, genIncompleteBeta_succ_eq_integral ha hb ⟨hz.1.le, hz.2.le⟩]
  have hsub := intervalIntegral.integral_comp_mul_right
    (f := fun x ↦ x ^ (a (Fin.last n) - 1) * (1 - x) ^ (b (Fin.last n) - 1) *
      genIncompleteBeta a' b' x) (a := (0 : ℝ)) (b := (1 : ℝ)) hz_ne
  simp only [zero_mul, one_mul] at hsub
  rw [show (∫ x in (0 : ℝ)..z, x ^ (a (Fin.last n) - 1) * (1 - x) ^ (b (Fin.last n) - 1) *
      genIncompleteBeta a' b' x) =
      z * ∫ y in (0 : ℝ)..1, (y * z) ^ (a (Fin.last n) - 1) * (1 - y * z) ^ (b (Fin.last n) - 1) *
        genIncompleteBeta a' b' (y * z) by
      rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul],
    ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_Ioc_mem_Ioo] with y hy
  rw [show genIncompleteBeta a' b' (y * z) = (y * z) ^ A' * genBetaReg a' b' (y * z) by
    rw [genBetaReg_def, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos (mul_pos hy.1 hz.1) A').ne'],
    Real.mul_rpow hy.1.le hz.1.le, Real.mul_rpow hy.1.le hz.1.le]
  have hy_pow : y ^ (a (Fin.last n) - 1) * y ^ A' = y ^ (A - 1) := by
    rw [← Real.rpow_add hy.1, hA_split]; dsimp only [A, A']; ring
  have hz_pow : (z ^ A)⁻¹ * (z * (z ^ (a (Fin.last n) - 1) * z ^ A')) = 1 := by
    rw [show z * (z ^ (a (Fin.last n) - 1) * z ^ A') = z ^ A by
      calc z * (z ^ (a (Fin.last n) - 1) * z ^ A')
        _ = z ^ (1 : ℝ) * (z ^ (a (Fin.last n) - 1) * z ^ A') := by rw [Real.rpow_one]
        _ = z ^ A := by
          rw [← Real.rpow_add hz.1, ← Real.rpow_add hz.1, hA_split]; dsimp only [A, A']; ring,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hz.1 A).ne']
  calc (z ^ A)⁻¹ * z * (y ^ (a (Fin.last n) - 1) * z ^ (a (Fin.last n) - 1) *
        (1 - y * z) ^ (b (Fin.last n) - 1) * (y ^ A' * z ^ A' * genBetaReg a' b' (y * z)))
    _ = ((z ^ A)⁻¹ * (z * (z ^ (a (Fin.last n) - 1) * z ^ A'))) *
          ((y ^ (a (Fin.last n) - 1) * y ^ A') *
            (1 - y * z) ^ (b (Fin.last n) - 1) * genBetaReg a' b' (y * z)) := by ring
    _ = y ^ (A - 1) * (1 - y * z) ^ (b (Fin.last n) - 1) * genBetaReg a' b' (y * z) := by
          rw [hz_pow, hy_pow, one_mul]

/-- For $z \in (0, 1)$ and $a_i, b_i > 0$, `genBetaRegComplex a b z` agrees with
`genBetaReg a b z`. -/
theorem genBetaRegComplex_eq_genBetaReg {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    genBetaRegComplex a b (z : ℂ) = (genBetaReg a b z : ℂ) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [genBetaRegComplex_succ, genBetaReg_succ_eq_integral ha hb hz,
      ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_Ioc_mem_Ioo] with y hy
    have hyz : y * z ∈ Set.Ioo 0 1 := ⟨mul_pos hy.1 hz.1, by nlinarith [hy.1, hy.2, hz.1, hz.2]⟩
    have h_ih := ih (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc) hyz
    rw [← Complex.ofReal_mul, h_ih, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hy.1.le, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow (by linarith [hyz.2]), ← Complex.ofReal_mul, ← Complex.ofReal_mul]

/-! ### Analyticity on $\mathbb{C} \setminus [1, \infty)$ and Polynomial Cases (Proposition 2) -/

private lemma one_sub_mul_mem_slitPlane {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    1 - (y : ℂ) * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · left; simp
  · rcases hz with hre | him
    · left
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hre ⊢; nlinarith
    · right
      simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, neg_ne_zero] at him ⊢
      exact mul_ne_zero hy_pos.ne' him

/-- Analyticity of $\beta(a_1, \dots, a_n; b_1, \dots, b_n \mid z)$ on
$\mathbb{C} \setminus [1, \infty) = \{z \in \mathbb{C} : 1 - z \in \mathrm{slitPlane}\}$
(Proposition `prop_beta_analytic`). -/
theorem differentiableOn_genBetaRegComplex {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) :
    DifferentiableOn ℂ (genBetaRegComplex a b) {z : ℂ | 1 - z ∈ Complex.slitPlane} := by
  let U : Set ℂ := {z : ℂ | 1 - z ∈ Complex.slitPlane}
  have hU_open : IsOpen U := Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  induction n with
  | zero =>
    rw [show genBetaRegComplex a b = fun _ ↦ (1 : ℂ) by ext w; exact genBetaRegComplex_zero a b w]
    exact fun z _ ↦ (differentiableAt_const (1 : ℂ)).differentiableWithinAt
  | succ n ih =>
    let g : ℂ → ℂ := genBetaRegComplex (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
    let A : ℝ := ∑ i : Fin (n + 1), a i
    let bn : ℝ := b (Fin.last n)
    have hA_pos : 0 < A := sum_pos_of_pos ha
    have hg_diff : DifferentiableOn ℂ g U := ih (fun i ↦ ha i.castSucc)
    intro z₀ hz₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
    let ε : ℝ := r / 2
    have hε_pos : 0 < ε := half_pos hr_pos
    let K : Set ℂ := Metric.closedBall z₀ ε
    have hK_sub : K ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    let F : ℂ → ℝ → ℂ := fun z y ↦
      (y : ℂ) ^ ((A - 1 : ℝ) : ℂ) * (1 - (y : ℂ) * z) ^ ((bn - 1 : ℝ) : ℂ) * g ((y : ℂ) * z)
    let H : ℝ → ℂ → ℂ := fun y z ↦
      -(y : ℂ) * ((bn - 1 : ℝ) : ℂ) * (1 - (y : ℂ) * z) ^ ((bn - 2 : ℝ) : ℂ) * g ((y : ℂ) * z) +
        (1 - (y : ℂ) * z) ^ ((bn - 1 : ℝ) : ℂ) * (deriv g ((y : ℂ) * z) * (y : ℂ))
    let F' : ℂ → ℝ → ℂ := fun z y ↦ (y : ℂ) ^ ((A - 1 : ℝ) : ℂ) * H y z
    have h1yz_mem : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ U, 1 - (y : ℂ) * z ∈ Complex.slitPlane :=
      fun y hy z hz ↦ one_sub_mul_mem_slitPlane hy.1 hy.2 hz
    have hprod_cont : Continuous (fun p : ℝ × ℂ ↦ (p.1 : ℂ) * p.2) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
    have hmem_prod : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ K, 1 - (p.1 : ℂ) * p.2 ∈ Complex.slitPlane :=
      fun p hp ↦ h1yz_mem p.1 (Set.mem_prod.mp hp).1 p.2 (hK_sub (Set.mem_prod.mp hp).2)
    have hcpow_cont : ContinuousOn
        (fun p : ℝ × ℂ ↦ (1 - (p.1 : ℂ) * p.2) ^ ((bn - 1 : ℝ) : ℂ))
        (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
      ContinuousOn.cpow_const (continuousOn_const.sub hprod_cont.continuousOn) hmem_prod
    have hg_prod_cont : ContinuousOn (fun p : ℝ × ℂ ↦ g ((p.1 : ℂ) * p.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
      hg_diff.continuousOn.comp hprod_cont.continuousOn hmem_prod
    have hH_cont : ContinuousOn (fun p : ℝ × ℂ ↦ H p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
      ContinuousOn.add
        ((((Complex.continuous_ofReal.comp continuous_fst).neg.continuousOn.mul
          continuousOn_const).mul (ContinuousOn.cpow_const
            (continuousOn_const.sub hprod_cont.continuousOn) hmem_prod)).mul hg_prod_cont)
        (hcpow_cont.mul (((hg_diff.deriv hU_open).continuousOn.comp hprod_cont.continuousOn
          hmem_prod).mul (Complex.continuous_ofReal.comp continuous_fst).continuousOn))
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
      isCompact_Icc.prod (isCompact_closedBall z₀ ε)
    obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn (hcpow_cont.mul hg_prod_cont)
    obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hH_cont
    let M : ℝ := max (max M₀ M₁) 0
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
    have hrpow_int : Integrable (fun y : ℝ ↦ y ^ (A - 1)) μ :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < A - 1)).1
    have hy_cpow_cont : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ ((A - 1 : ℝ) : ℂ)) (Set.Ioc 0 1) :=
      ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
        fun (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) ↦ Complex.ofReal_mem_slitPlane.mpr hy.1
    have hF_meas : ∀ z ∈ Metric.ball z₀ ε, AEStronglyMeasurable (F z) μ := fun z hz ↦
      ContinuousOn.aestronglyMeasurable
        ((hy_cpow_cont.mul (ContinuousOn.cpow_const
            (continuousOn_const.sub (Complex.continuous_ofReal.mul continuous_const).continuousOn)
            fun y hy ↦ h1yz_mem y (Set.Ioc_subset_Icc_self hy) z
              (hK_sub (Metric.ball_subset_closedBall hz)))).mul
          (hg_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
            fun y hy ↦ h1yz_mem y (Set.Ioc_subset_Icc_self hy) z
              (hK_sub (Metric.ball_subset_closedBall hz))))
        measurableSet_Ioc
    have hF_int : Integrable (F z₀) μ := by
      refine (hrpow_int.const_mul M).mono' (hF_meas z₀ (Metric.mem_ball_self hε_pos)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hb0 := hM₀ (y, z₀) ⟨Set.Ioc_subset_Icc_self hy, Metric.mem_closedBall_self hε_pos.le⟩
      dsimp only [F]
      rw [mul_assoc, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy.1, mul_comm]
      simp only [Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right
        (hb0.trans ((le_max_left M₀ M₁).trans (le_max_left _ 0))) (Real.rpow_nonneg hy.1.le _)
    have hF'_meas : AEStronglyMeasurable (F' z₀) μ :=
      ContinuousOn.aestronglyMeasurable (hy_cpow_cont.mul
        (hH_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun y hy ↦ ⟨Set.Ioc_subset_Icc_self hy, Metric.mem_closedBall_self hε_pos.le⟩))
        measurableSet_Ioc
    have h_bound : ∀ᵐ y ∂μ, ∀ z ∈ Metric.ball z₀ ε, ‖F' z y‖ ≤ M * y ^ (A - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy z hz
      have hb1 := hM₁ (y, z) ⟨Set.Ioc_subset_Icc_self hy, Metric.ball_subset_closedBall hz⟩
      dsimp only [F']
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy.1, mul_comm]
      simp only [Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right
        (hb1.trans ((le_max_right M₀ M₁).trans (le_max_left _ 0))) (Real.rpow_nonneg hy.1.le _)
    have h_diff : ∀ᵐ y ∂μ, ∀ z ∈ Metric.ball z₀ ε, HasDerivAt (F · y) (F' z y) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy z hz
      have hy_icc := Set.Ioc_subset_Icc_self hy
      have hzU := hK_sub (Metric.ball_subset_closedBall hz)
      have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - (y : ℂ) * w) (-(y : ℂ)) z := by
        simpa using ((hasDerivAt_id z).const_mul (y : ℂ)).const_sub (1 : ℂ)
      have hd3 : HasDerivAt (fun w : ℂ ↦ (y : ℂ) * w) (y : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (y : ℂ)
      have hd5 := ((hd1.cpow_const (c := ((bn - 1 : ℝ) : ℂ)) (h1yz_mem y hy_icc z hzU)).mul
        (((hg_diff.differentiableAt (hU_open.mem_nhds
          (h1yz_mem y hy_icc z hzU))).hasDerivAt).comp z hd3)).const_mul
        ((y : ℂ) ^ ((A - 1 : ℝ) : ℂ))
      convert hd5 using 1
      · ext w; dsimp only [F, Pi.mul_apply, Function.comp_apply]; ring
      · dsimp only [F', H, Function.comp_apply]
        rw [show ((bn - 1 : ℝ) : ℂ) - 1 = ((bn - 2 : ℝ) : ℂ) by push_cast; ring]; ring
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ hε_pos)
      (Filter.Eventually.mono (Metric.ball_mem_nhds z₀ hε_pos) hF_meas)
      hF_int hF'_meas h_bound (hrpow_int.const_mul M) h_diff
    rw [show (fun z : ℂ ↦ ∫ y, F z y ∂μ) = genBetaRegComplex a b by
      ext z; rw [genBetaRegComplex_succ, intervalIntegral.integral_of_le zero_le_one]
      simp only [μ, F, A, bn, g, Complex.ofReal_sub, Complex.ofReal_one]] at hres
    exact hres.2.differentiableAt.differentiableWithinAt

/-- Corollary of `differentiableOn_genBetaRegComplex` with the branch cut written explicitly as
$\mathbb{C} \setminus [1, \infty)$. -/
theorem differentiableOn_genBetaRegComplex_compl_Ici {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) :
    DifferentiableOn ℂ (genBetaRegComplex a b) {z : ℂ | z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)} := by
  have heq : {z : ℂ | z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)} =
      {z : ℂ | 1 - z ∈ Complex.slitPlane} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ici, Complex.mem_slitPlane_iff,
      Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases him : z.im = 0
      · left; have : ¬ 1 ≤ z.re := fun hle ↦ h ⟨z.re, hle, Complex.ext rfl him.symm⟩; linarith
      · exact Or.inr him
    · rintro (hre | him) ⟨x, hx, hxz⟩
      · have : x = z.re := congrArg Complex.re hxz; linarith
      · exact him (congrArg Complex.im hxz).symm
  rw [heq]; exact differentiableOn_genBetaRegComplex ha

/-- Complex analytic continuation of the generalized incomplete beta function
$B(a_1, \dots, a_n; b_1, \dots, b_n \mid z) = z^{\sum_{i=1}^n a_i} \beta(a; b \mid z)$ to the
doubly slit plane $\mathbb{C} \setminus ((-\infty, 0] \cup [1, \infty))$
(Section 3, post-Proposition 2 remark). -/
noncomputable def genIncompleteBetaComplex {n : ℕ} (a b : Fin n → ℝ) (z : ℂ) : ℂ :=
  z ^ ((∑ i, a i : ℝ) : ℂ) * genBetaRegComplex a b z

theorem genIncompleteBetaComplex_def {n : ℕ} (a b : Fin n → ℝ) (z : ℂ) :
    genIncompleteBetaComplex a b z = z ^ ((∑ i, a i : ℝ) : ℂ) * genBetaRegComplex a b z := by
  simp [genIncompleteBetaComplex]

/-- For $z \in (0, 1)$ and $a_i, b_i > 0$, `genIncompleteBetaComplex a b z` agrees with
`genIncompleteBeta a b z`. -/
theorem genIncompleteBetaComplex_eq_genIncompleteBeta {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    genIncompleteBetaComplex a b (z : ℂ) = (genIncompleteBeta a b z : ℂ) := by
  rw [genIncompleteBetaComplex_def, genBetaRegComplex_eq_genBetaReg ha hb hz,
    ← Complex.ofReal_cpow hz.1.le, ← Complex.ofReal_mul]
  congr 1
  rw [genBetaReg_def, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hz.1 _).ne']

/-- Analyticity of $B(a_1, \dots, a_n; b_1, \dots, b_n \mid z)$ on the doubly slit plane
$\mathbb{C} \setminus ((-\infty, 0] \cup [1, \infty))$
(Section 3, post-Proposition 2 remark). -/
theorem differentiableOn_genIncompleteBetaComplex {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) :
    DifferentiableOn ℂ (genIncompleteBetaComplex a b)
      {z : ℂ | z ∈ Complex.slitPlane ∧ z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)} := by
  intro z hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ ((∑ i, a i : ℝ) : ℂ)) z :=
    ((hasDerivAt_id z).cpow_const hz.1).differentiableAt
  have h2 : DifferentiableWithinAt ℂ (genBetaRegComplex a b)
      {w : ℂ | w ∈ Complex.slitPlane ∧ w ∉ Complex.ofReal '' Set.Ici (1 : ℝ)} z :=
    (differentiableOn_genBetaRegComplex_compl_Ici ha z hz.2).mono (fun _ hw ↦ hw.2)
  exact h1.differentiableWithinAt.mul h2

private lemma tendsto_genIncompleteBeta_at_one {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {u : ℕ → ℝ}
    (hu_ioo : ∀ k, u k ∈ Set.Ioo (0 : ℝ) 1) (hu_lim : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun k ↦ genIncompleteBeta a b (u k)) atTop (𝓝 (genIncompleteBeta a b 1)) := by
  let S_cube : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1
  let f : (Fin n → ℝ) → ℝ := genBetaIntegrand a b
  have hB_eq_cube : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      genIncompleteBeta a b w = ∫ x in S_cube, (orderedSimplexUpTo n w).indicator f x := by
    intro w hw
    rw [genIncompleteBeta_def, ← integral_indicator (measurableSet_orderedSimplexUpTo n w),
      setIntegral_congr_set (pi_Ioo_ae_eq_pi_Icc n),
      ← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
    congr 1; ext x
    by_cases hx : x ∈ orderedSimplexUpTo n w
    · rw [Set.indicator_of_mem (f := (orderedSimplexUpTo n w).indicator f)
        (fun i _ ↦ ⟨hx.1 i, (hx.2.2 i).trans hw.2⟩)]
    · rw [Set.indicator_of_notMem hx]
      by_cases hx_icc : x ∈ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx_icc, Set.indicator_of_notMem hx]
      · rw [Set.indicator_of_notMem hx_icc]
  have h_dom_lim : Tendsto (fun k : ℕ ↦
      ∫ x in S_cube, (orderedSimplexUpTo n (u k)).indicator f x) atTop
      (𝓝 (∫ x in S_cube, (orderedSimplexUpTo n 1).indicator f x)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence f
      (Filter.Eventually.of_forall fun k ↦ ((measurable_genBetaIntegrand a b).indicator
        (measurableSet_orderedSimplexUpTo n (u k))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun k ↦ ae_restrict_of_forall_mem
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun x hx ↦ ?_)
      (integrableOn_genBetaIntegrand_pi_Ioo ha hb)
      (ae_restrict_of_forall_mem
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun x hx ↦ ?_)
    · have hnn := genBetaIntegrand_nonneg a b
        (fun i ↦ (hx i (mem_univ i)).1.le) (fun i ↦ (hx i (mem_univ i)).2.le)
      by_cases hxs : x ∈ orderedSimplexUpTo n (u k)
      · rw [Set.indicator_of_mem hxs, Real.norm_of_nonneg hnn]
      · rw [Set.indicator_of_notMem hxs, norm_zero]; exact hnn
    · by_cases hx1 : x ∈ orderedSimplexUpTo n 1
      · have hev : ∀ᶠ k in atTop, x ∈ orderedSimplexUpTo n (u k) := by
          filter_upwards [eventually_all.mpr fun i : Fin n ↦
            hu_lim.eventually (le_mem_nhds (hx i (mem_univ i)).2)] with k hk
          exact ⟨hx1.1, hx1.2.1, hk⟩
        rw [Set.indicator_of_mem hx1]
        exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ (Set.indicator_of_mem hk f).symm)
      · rw [Set.indicator_of_notMem hx1]
        exact tendsto_const_nhds.congr fun k ↦ (Set.indicator_of_notMem
          (fun (hk : x ∈ orderedSimplexUpTo n (u k)) ↦
            hx1 ⟨hk.1, hk.2.1, fun i ↦ (hk.2.2 i).trans (hu_ioo k).2.le⟩) f).symm
  simpa only [hB_eq_cube _ ⟨(hu_ioo _).1.le, (hu_ioo _).2.le⟩,
    hB_eq_cube 1 ⟨zero_le_one, le_rfl⟩] using h_dom_lim

/-- If $b_i \in \mathbb{N}$ with $b_i \ge 1$ for all $i$ and $a_i > 0$, then
$\beta(a_1, \dots, a_n; b_1, \dots, b_n \mid z)$ is a polynomial in $z$ on $(0, 1]$ and across
$\mathbb{C}$ (Proposition `prop_beta_analytic`). -/
theorem exists_polynomial_genBetaReg_of_nat_pos {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {b : Fin n → ℕ} (hb : ∀ i, 1 ≤ b i) :
    ∃ P : Polynomial ℝ,
      (∀ z ∈ Set.Ioc (0 : ℝ) 1, genBetaReg a (fun i ↦ (b i : ℝ)) z = P.eval z) ∧
      (∀ z : ℂ, genBetaRegComplex a (fun i ↦ (b i : ℝ)) z =
        (P.map (algebraMap ℝ ℂ)).eval z) := by
  induction n with
  | zero => refine ⟨1, fun z _ ↦ by simp, fun z ↦ by simp⟩
  | succ n ih =>
    let A : ℝ := ∑ i : Fin (n + 1), a i
    have hA_pos : 0 < A := sum_pos_of_pos ha
    obtain ⟨P', _, hP'_cplx⟩ := ih (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc)
    let m : ℕ := b (Fin.last n) - 1
    have hbn_cast : (((b (Fin.last n) : ℝ) - 1 : ℝ) : ℂ) = (m : ℂ) := by
      dsimp only [m]; rw [Nat.cast_sub (hb (Fin.last n))]; push_cast; ring
    let R : Polynomial ℝ := (1 - Polynomial.X) ^ m * P'
    let P : Polynomial ℝ :=
      ∑ k ∈ R.support, Polynomial.C (R.coeff k / (A + (k : ℝ))) * Polynomial.X ^ k
    have hP_cplx : ∀ z : ℂ,
        genBetaRegComplex a (fun i ↦ (b i : ℝ)) z = (P.map (algebraMap ℝ ℂ)).eval z := by
      intro z
      rw [genBetaRegComplex_succ]
      have h_int_eq :
          (∫ y in (0 : ℝ)..1,
            (y : ℂ) ^ ((∑ i : Fin (n + 1), a i : ℝ) - 1 : ℂ) *
              (1 - (y : ℂ) * z) ^ (((b (Fin.last n) : ℝ) - 1 : ℝ) : ℂ) *
              genBetaRegComplex (fun i ↦ a i.castSucc) (fun i ↦ ((b i.castSucc : ℕ) : ℝ))
                ((y : ℂ) * z)) =
          ∫ y in (0 : ℝ)..1,
            ∑ k ∈ R.support,
              (algebraMap ℝ ℂ (R.coeff k)) * z ^ k * ((y ^ (A + (k : ℝ) - 1) : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_Ioc_mem_Ioo] with y hy
        rw [hbn_cast, Complex.cpow_natCast, hP'_cplx ((y : ℂ) * z), mul_assoc,
          show (1 - (y : ℂ) * z) ^ m * (P'.map (algebraMap ℝ ℂ)).eval ((y : ℂ) * z) =
            (R.map (algebraMap ℝ ℂ)).eval ((y : ℂ) * z) by simp [R]]
        conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
        simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, polynomial_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc (y : ℂ) ^ ((∑ i : Fin (n + 1), a i : ℝ) - 1 : ℂ) *
              ((algebraMap ℝ ℂ (R.coeff k)) * ((y : ℂ) * z) ^ k)
          _ = (algebraMap ℝ ℂ (R.coeff k)) * z ^ k *
                ((y : ℂ) ^ ((∑ i : Fin (n + 1), a i : ℝ) - 1 : ℂ) * (y : ℂ) ^ k) := by
              rw [mul_pow]; ring
          _ = (algebraMap ℝ ℂ (R.coeff k)) * z ^ k * ((y ^ (A + (k : ℝ) - 1) : ℝ) : ℂ) := by
              congr 1
              rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hy.1.le,
                ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast y k,
                ← Real.rpow_add hy.1]; congr 1; dsimp only [A]; ring
      rw [h_int_eq, intervalIntegral.integral_of_le zero_le_one, integral_finsetSum]
      · simp only [P, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, polynomial_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
          integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < A + (k : ℝ) - 1)),
          show A + (k : ℝ) - 1 + 1 = A + (k : ℝ) by ring, Real.one_rpow,
          Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]), sub_zero,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_natCast,
          map_div₀ (algebraMap ℝ ℂ) (R.coeff k) (A + (k : ℝ)), map_add (algebraMap ℝ ℂ),
          map_natCast (algebraMap ℝ ℂ)]
        change (algebraMap ℝ ℂ) (R.coeff k) * z ^ k * (1 / ((A : ℂ) + (k : ℂ))) =
          (algebraMap ℝ ℂ) (R.coeff k) / ((A : ℂ) + (k : ℂ)) * z ^ k
        ring
      · intro k _
        exact ((intervalIntegral.intervalIntegrable_rpow'
          (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < A + (k : ℝ) - 1)).1.ofReal).const_mul _
    have hb_pos : ∀ i, 0 < (b i : ℝ) :=
      fun i ↦ Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hb i))
    have hP_ioo : ∀ z ∈ Set.Ioo (0 : ℝ) 1, genBetaReg a (fun i ↦ (b i : ℝ)) z = P.eval z := by
      intro z hz
      have hc := genBetaRegComplex_eq_genBetaReg ha hb_pos hz
      rw [hP_cplx (z : ℂ), show (P.map (algebraMap ℝ ℂ)).eval (z : ℂ) = ((P.eval z : ℝ) : ℂ) by
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum,
          Polynomial.sum_def, Polynomial.sum_def, Complex.ofReal_sum]
        simp only [Complex.ofReal_mul, Complex.ofReal_pow]; rfl] at hc
      exact Complex.ofReal_injective hc.symm
    refine ⟨P, fun z hz ↦ ?_, hP_cplx⟩
    rcases eq_or_lt_of_le hz.2 with rfl | hz1
    · let u : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
      have hu_ioo : ∀ k : ℕ, u k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
        have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        refine ⟨?_, ?_⟩
        · have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hk; dsimp [u]; linarith
        · have := one_div_pos.mpr (by linarith : (0 : ℝ) < (k : ℝ) + 2); dsimp [u]; linarith
      have hu_lim : Tendsto u atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [u] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1)
      have hB_lim := tendsto_genIncompleteBeta_at_one ha hb_pos hu_ioo hu_lim
      have hpow_lim : Tendsto (fun k : ℕ ↦ ((u k) ^ A)⁻¹) atTop (𝓝 (((1 : ℝ) ^ A)⁻¹)) :=
        ((Real.continuousAt_rpow_const (1 : ℝ) A (Or.inl one_ne_zero)).tendsto.comp hu_lim).inv₀
          (by simp)
      have hbeta_lim : Tendsto (fun k : ℕ ↦ genBetaReg a (fun i ↦ (b i : ℝ)) (u k)) atTop
          (𝓝 (genBetaReg a (fun i ↦ (b i : ℝ)) 1)) := by
        simpa only [genBetaReg_def, A] using hpow_lim.mul hB_lim
      exact tendsto_nhds_unique (hbeta_lim.congr fun k ↦ hP_ioo (u k) (hu_ioo k))
        ((P.continuous.tendsto 1).comp hu_lim)
    · exact hP_ioo z ⟨hz.1, hz1⟩

/-- If $a_i > 0$ with $\sum_{i=1}^n a_i = m \in \mathbb{N}$ ($m \ge 1$) and $b_i \in \mathbb{N}$
($b_i \ge 1$), then the generalized incomplete beta function $B(a; b \mid z)$ is a polynomial in
$z$ on $[0, 1]$ (Section 3, post-Proposition 2 remark). -/
theorem exists_polynomial_genIncompleteBeta_of_nat_pos {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {m : ℕ} (hm : 1 ≤ m) (hsum : ∑ i, a i = (m : ℝ))
    {b : Fin n → ℕ} (hb : ∀ i, 1 ≤ b i) :
    ∃ Q : Polynomial ℝ,
      ∀ z ∈ Set.Icc (0 : ℝ) 1, genIncompleteBeta a (fun i ↦ (b i : ℝ)) z = Q.eval z := by
  obtain ⟨P, hP_real, _⟩ := exists_polynomial_genBetaReg_of_nat_pos ha hb
  let Q : Polynomial ℝ := Polynomial.X ^ m * P
  refine ⟨Q, fun z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · have hn : 1 ≤ n := by
      by_contra hlt; have hn0 : n = 0 := by omega
      subst hn0; simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      linarith
    rw [genIncompleteBeta_at_zero hn]; simp [Q, zero_pow (by omega : m ≠ 0)]
  · rw [show genIncompleteBeta a (fun i ↦ (b i : ℝ)) z =
      z ^ (∑ i, a i) * genBetaReg a (fun i ↦ (b i : ℝ)) z by
        rw [genBetaReg_def, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hz0 _).ne'],
      hsum, Real.rpow_natCast, hP_real z ⟨hz0, hz.2⟩]
    simp [Q]

/-! ### Taylor Series Expansion and Truncation Error Bound (Section 4.1) -/

/-- Taylor series coefficients $c_k^{(n)}$ of $\beta(a_1, \dots, a_n; b_1, \dots, b_n \mid z)$ at
$z = 0$ (Equations `incomplete_beta_Taylor` and `c_k_n_recursive_formula`), with $c_0^{(0)} = 1$
and $c_k^{(0)} = 0$ for $k \ge 1$. -/
noncomputable def taylorBetaCoeff : {n : ℕ} → (a b : Fin n → ℝ) → ℕ → ℝ
  | 0, _, _, k => if k = 0 then 1 else 0
  | n + 1, a, b, k =>
    (k + ∑ i : Fin (n + 1), a i)⁻¹ *
      ∑ l ∈ Finset.range (k + 1),
        taylorBetaCoeff (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc) (k - l) *
          ((ascPochhammer ℝ l).eval (1 - b (Fin.last n)) / (l.factorial : ℝ))

@[simp]
theorem taylorBetaCoeff_zero (a b : Fin 0 → ℝ) (k : ℕ) :
    taylorBetaCoeff a b k = if k = 0 then 1 else 0 := by simp [taylorBetaCoeff]

theorem taylorBetaCoeff_succ {n : ℕ} (a b : Fin (n + 1) → ℝ) (k : ℕ) :
    taylorBetaCoeff a b k =
      (k + ∑ i : Fin (n + 1), a i)⁻¹ *
        ∑ l ∈ Finset.range (k + 1),
          taylorBetaCoeff (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc) (k - l) *
            ((ascPochhammer ℝ l).eval (1 - b (Fin.last n)) / (l.factorial : ℝ)) := by
  simp [taylorBetaCoeff]

/-- Closed-form Taylor coefficients $c_k^{(1)} = \frac{(1 - b_1)_k}{(a_1 + k) k!}$ in the $n = 1$
case (Equation `incomplete_beta_Taylor`). -/
theorem taylorBetaCoeff_one (a b : Fin 1 → ℝ) (k : ℕ) :
    taylorBetaCoeff a b k =
      (ascPochhammer ℝ k).eval (1 - b 0) / ((a 0 + k) * (k.factorial : ℝ)) := by
  rw [taylorBetaCoeff_succ, Fin.sum_univ_one]
  simp only [Fin.last_zero, taylorBetaCoeff_zero]
  rw [Finset.sum_eq_single k]
  · simp only [Nat.sub_self, ↓reduceIte, one_mul, div_eq_mul_inv, mul_inv]; ring
  · intro l hl hne
    have hsub : k - l ≠ 0 := by
      have := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hne; omega
    simp [hsub]
  · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

private lemma ring_choose_sub_one_eq_ascPochhammer (r : ℝ) (l : ℕ) :
    Ring.choose (r + l - 1) l = (ascPochhammer ℝ l).eval r / (l.factorial : ℝ) := by
  induction l with
  | zero => simp [Ring.choose]
  | succ l ih =>
    have hrec : ((l + 1 : ℕ) : ℝ) * Ring.choose (r + l) (l + 1) =
        (r + l) * Ring.choose (r + l - 1) l := by
      have h1 := Ring.choose_add_smul_choose (r + l - 1) l 1
      rw [show r + (l : ℝ) - 1 + (1 : ℕ) = r + (l : ℝ) by push_cast; ring,
        Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul] at h1
      exact h1
    have hl1 : (((l + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
    rw [show r + ((l + 1 : ℕ) : ℝ) - 1 = r + l by push_cast; ring, ← mul_left_inj' hl1,
      mul_comm _ (((l + 1 : ℕ) : ℝ)), hrec, ih,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l), hl1]

private lemma hasSum_one_sub_rpow_pochhammer (b : ℝ) {w : ℝ} (hw : |w| < 1) :
    HasSum (fun l : ℕ ↦ ((ascPochhammer ℝ l).eval (1 - b) / (l.factorial : ℝ)) * w ^ l)
      ((1 - w) ^ (b - 1)) := by
  have hw_ball : w ∈ Metric.eball 0 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.mpr hw
  have hfps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 - b)).hasSum hw_ball
  simp only [zero_add] at hfps
  rw [show 1 / (1 - w) ^ (1 - b) = (1 - w) ^ (b - 1) by
    rw [one_div, ← Real.rpow_neg (sub_pos.mpr (abs_lt.mp hw).2).le]; congr 1; ring] at hfps
  refine hfps.congr_fun fun l ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul, ring_choose_sub_one_eq_ascPochhammer]

private lemma pochhammer_div_factorial_bound {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ l : ℕ,
      |(ascPochhammer ℝ l).eval (1 - b) / (l.factorial : ℝ)| ≤ K := by
  obtain ⟨J, hJ⟩ := exists_nat_ge b
  let u : ℕ → ℝ := fun l ↦ |(ascPochhammer ℝ l).eval (1 - b) / (l.factorial : ℝ)|
  let K : ℝ := 1 + ∑ m ∈ Finset.range (J + 1), u m
  have hK_pos : 0 < K := by
    have : 0 ≤ ∑ m ∈ Finset.range (J + 1), u m := Finset.sum_nonneg fun m _ ↦ abs_nonneg _
    linarith
  refine ⟨K, hK_pos, fun l ↦ ?_⟩
  change u l ≤ K
  induction l with
  | zero =>
    have : u 0 ≤ ∑ m ∈ Finset.range (J + 1), u m :=
      Finset.single_le_sum (fun m _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ J))
    dsimp only [K]; linarith
  | succ l ih =>
    by_cases hl : l + 1 ≤ J
    · have : u (l + 1) ≤ ∑ m ∈ Finset.range (J + 1), u m :=
        Finset.single_le_sum (fun m _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
      dsimp only [K]; linarith
    · have hlJ : J ≤ l := by omega
      have hpos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos l)
      have hstep : u (l + 1) = u l * (|1 - b + (l : ℝ)| / ((l + 1 : ℕ) : ℝ)) := by
        dsimp only [u]
        rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
          show (ascPochhammer ℝ l).eval (1 - b) * (1 - b + (l : ℝ)) /
            (((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ)) =
            ((ascPochhammer ℝ l).eval (1 - b) / (l.factorial : ℝ)) *
              ((1 - b + (l : ℝ)) / ((l + 1 : ℕ) : ℝ)) by ring,
          abs_mul, abs_div (1 - b + (l : ℝ)) ((l + 1 : ℕ) : ℝ), abs_of_pos hpos]
      have hrat : |1 - b + (l : ℝ)| / ((l + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hpos, abs_le]; have : (J : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hlJ
        push_cast; constructor <;> linarith
      rw [hstep]; exact (mul_le_of_le_one_right (abs_nonneg _) hrat).trans ih

private lemma abs_sum_conv_le {f g : ℕ → ℝ} {M K : ℝ} (hM_pos : 0 < M)
    (hf : ∀ m, |f m| ≤ M) (hg : ∀ l, |g l| ≤ K) (k : ℕ) :
    |∑ l ∈ Finset.range (k + 1), f (k - l) * g l| ≤ ((k : ℝ) + 1) * (M * K) := by
  calc |∑ l ∈ Finset.range (k + 1), f (k - l) * g l|
    _ ≤ ∑ l ∈ Finset.range (k + 1), |f (k - l) * g l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.range (k + 1), M * K := Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hf (k - l)) (hg l) (abs_nonneg _) hM_pos.le
    _ = ((k : ℝ) + 1) * (M * K) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add]

private lemma summable_norm_mul_pow {g : ℕ → ℝ} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hg : ∀ k, |g k| ≤ C) : Summable fun k : ℕ ↦ ‖g k * r ^ k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 k)]
    exact mul_le_mul_of_nonneg_right (hg k) (pow_nonneg hr0 k))
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C)

private lemma taylorBetaCoeff_bound {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, |taylorBetaCoeff a b k| ≤ M := by
  induction n with
  | zero => refine ⟨1, zero_lt_one, fun k ↦ by rw [taylorBetaCoeff_zero]; split_ifs <;> norm_num⟩
  | succ n ih =>
    obtain ⟨M', hM'_pos, hM'⟩ := ih (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc)
    obtain ⟨K, hK_pos, hK⟩ := pochhammer_div_factorial_bound (hb (Fin.last n))
    let A : ℝ := ∑ i : Fin (n + 1), a i
    have hA_pos : 0 < A := sum_pos_of_pos ha
    let C₀ : ℝ := max 1 A⁻¹
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 A⁻¹)
    refine ⟨C₀ * M' * K, mul_pos (mul_pos hC₀_pos hM'_pos) hK_pos, fun k ↦ ?_⟩
    have hkA_pos : 0 < (k : ℝ) + A := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [taylorBetaCoeff_succ, abs_mul, abs_inv, abs_of_pos hkA_pos]
    have hfrac : ((k : ℝ) + A)⁻¹ * ((k : ℝ) + 1) ≤ C₀ := by
      rw [inv_mul_le_iff₀ hkA_pos]
      by_cases hA1 : 1 ≤ A
      · have : (1 : ℝ) ≤ C₀ := le_max_left 1 A⁻¹; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · push Not at hA1
        have : 1 ≤ A * C₀ := (mul_inv_cancel₀ hA_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (le_max_right 1 A⁻¹) hA_pos.le)
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc ((k : ℝ) + A)⁻¹ *
          |∑ l ∈ Finset.range (k + 1),
            taylorBetaCoeff (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc) (k - l) *
              ((ascPochhammer ℝ l).eval (1 - b (Fin.last n)) / (l.factorial : ℝ))|
      _ ≤ ((k : ℝ) + A)⁻¹ * (((k : ℝ) + 1) * (M' * K)) :=
          mul_le_mul_of_nonneg_left (abs_sum_conv_le hM'_pos hM' hK k) (inv_nonneg.mpr hkA_pos.le)
      _ ≤ C₀ * M' * K := by
          have := mul_le_mul_of_nonneg_right hfrac (mul_pos hM'_pos hK_pos).le; linarith

/-- Taylor series expansion $\beta(a_1, \dots, a_n; b_1, \dots, b_n \mid z) = \sum_{k=0}^\infty
c_k^{(n)} z^k$ for $z \in (0, 1)$ and $a_i, b_i > 0$ (Equation `beta_Taylor_series`). -/
theorem hasSum_taylorBetaCoeff {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    HasSum (fun k : ℕ ↦ taylorBetaCoeff a b k * z ^ k) (genBetaReg a b z) := by
  induction n generalizing z with
  | zero =>
    rw [genBetaReg_zero, show (fun k : ℕ ↦ taylorBetaCoeff a b k * z ^ k) =
      fun k ↦ if k = 0 then (1 : ℝ) else 0 by
        ext k; simp only [taylorBetaCoeff_zero]; split_ifs with hk <;> simp [hk]]
    exact hasSum_ite_eq 0 (1 : ℝ)
  | succ n ih =>
    let a' : Fin n → ℝ := fun i ↦ a i.castSucc
    let b' : Fin n → ℝ := fun i ↦ b i.castSucc
    let A : ℝ := ∑ i : Fin (n + 1), a i
    let bn : ℝ := b (Fin.last n)
    let S : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.range (k + 1),
      taylorBetaCoeff a' b' (k - l) * ((ascPochhammer ℝ l).eval (1 - bn) / (l.factorial : ℝ))
    have hA_pos : 0 < A := sum_pos_of_pos ha
    obtain ⟨M', hM'_pos, hM'⟩ :=
      taylorBetaCoeff_bound (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc)
    obtain ⟨K, hK_pos, hK⟩ := pochhammer_div_factorial_bound (hb (Fin.last n))
    rw [genBetaReg_succ_eq_integral ha hb hz, intervalIntegral.integral_of_le zero_le_one]
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
    let F : ℕ → ℝ → ℝ := fun k y ↦ y ^ (A - 1) * S k * (y * z) ^ k
    let bound : ℕ → ℝ → ℝ := fun k y ↦ y ^ (A - 1) * (((k : ℝ) + 1) * (M' * K) * z ^ k)
    have hrpow_int : Integrable (fun y : ℝ ↦ y ^ (A - 1)) μ :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < A - 1)).1
    have hsum_geom1 : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * z ^ k) := by
      have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * z ^ k) := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one 1
          (by rw [Real.norm_of_nonneg hz.1.le]; exact hz.2)
      simpa [add_mul] using h1.add ((summable_geometric_of_lt_one hz.1.le hz.2).mul_left 1)
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ := fun k ↦
      ContinuousOn.aestronglyMeasurable
        (((ContinuousOn.rpow_const continuousOn_id
          fun (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) ↦ Or.inl hy.1.ne').mul
          continuousOn_const).mul ((continuous_id.mul continuous_const).pow k).continuousOn)
        measurableSet_Ioc
    have h_bound : ∀ k : ℕ, ∀ᵐ y ∂μ, ‖F k y‖ ≤ bound k y := by
      intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy.1.le (A - 1)),
        abs_of_nonneg (pow_nonneg (mul_nonneg hy.1.le hz.1.le) k), mul_pow]
      calc y ^ (A - 1) * |S k| * (y ^ k * z ^ k)
        _ ≤ y ^ (A - 1) * (((k : ℝ) + 1) * (M' * K)) * (1 * z ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_sum_conv_le hM'_pos hM' hK k)
              (Real.rpow_nonneg hy.1.le (A - 1)))
            (mul_le_mul_of_nonneg_right (pow_le_one₀ hy.1.le hy.2) (pow_nonneg hz.1.le k))
            (mul_nonneg (pow_nonneg hy.1.le k) (pow_nonneg hz.1.le k))
            (mul_nonneg (Real.rpow_nonneg hy.1.le (A - 1))
              (mul_nonneg (by positivity) (mul_pos hM'_pos hK_pos).le))
        _ = y ^ (A - 1) * (((k : ℝ) + 1) * (M' * K) * z ^ k) := by ring
    have bound_summable : ∀ᵐ y ∂μ, Summable fun k : ℕ ↦ bound k y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
      exact (hsum_geom1.mul_left (y ^ (A - 1) * (M' * K))).congr fun k ↦ by
        dsimp only [bound]; ring
    have bound_integrable : Integrable (fun y : ℝ ↦ ∑' k : ℕ, bound k y) μ := by
      rw [show (fun y : ℝ ↦ ∑' k : ℕ, bound k y) =
        fun y : ℝ ↦ (M' * K * ∑' k : ℕ, ((k : ℝ) + 1) * z ^ k) * y ^ (A - 1) by
          ext y; rw [show (fun k : ℕ ↦ bound k y) =
            fun k : ℕ ↦ (y ^ (A - 1) * (M' * K)) * (((k : ℝ) + 1) * z ^ k) by
              ext k; dsimp only [bound]; ring, tsum_mul_left]; ring]
      exact hrpow_int.const_mul _
    have h_lim : ∀ᵐ y ∂μ, HasSum (fun k : ℕ ↦ F k y)
        (y ^ (A - 1) * (1 - y * z) ^ (bn - 1) * genBetaReg a' b' (y * z)) := by
      filter_upwards [ae_Ioc_mem_Ioo] with y hy
      have hyz : y * z ∈ Set.Ioo 0 1 := ⟨mul_pos hy.1 hz.1, by nlinarith [hy.1, hy.2, hz.1, hz.2]⟩
      have hs1 := hasSum_one_sub_rpow_pochhammer bn (abs_lt.mpr ⟨by linarith [hyz.1], hyz.2⟩)
      have hs2 := ih (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc) hyz
      have hcauchy := hasSum_sum_range_mul_of_summable_norm
        (summable_norm_mul_pow hyz.1.le hyz.2 hK) (summable_norm_mul_pow hyz.1.le hyz.2 hM')
      rw [hs1.tsum_eq, hs2.tsum_eq] at hcauchy
      have hmul := hcauchy.mul_left (y ^ (A - 1))
      rw [← mul_assoc] at hmul
      refine hmul.congr_fun fun k ↦ ?_
      dsimp only [F, S]; rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l + (k - l) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
      calc (taylorBetaCoeff a' b' (k - l) *
              ((ascPochhammer ℝ l).eval (1 - bn) / (l.factorial : ℝ))) * (y * z) ^ k
        _ = (taylorBetaCoeff a' b' (k - l) *
              ((ascPochhammer ℝ l).eval (1 - bn) / (l.factorial : ℝ))) *
              ((y * z) ^ l * (y * z) ^ (k - l)) := by rw [← pow_add, hlk]
        _ = ((ascPochhammer ℝ l).eval (1 - bn) / (l.factorial : ℝ)) * (y * z) ^ l *
              (taylorBetaCoeff a' b' (k - l) * (y * z) ^ (k - l)) := by ring
    refine (MeasureTheory.hasSum_integral_of_dominated_convergence
      bound hF_meas h_bound bound_summable bound_integrable h_lim).congr_fun fun k ↦ ?_
    dsimp only [F]; rw [← intervalIntegral.integral_of_le zero_le_one]
    have h_int_k : (∫ y in (0 : ℝ)..1, y ^ (A - 1) * S k * (y * z) ^ k) =
        ∫ y in (0 : ℝ)..1, (S k * z ^ k) * y ^ (A + (k : ℝ) - 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_Ioc_mem_Ioo] with y hy
      calc y ^ (A - 1) * S k * (y * z) ^ k
        _ = (S k * z ^ k) * (y ^ (A - 1) * y ^ k) := by rw [mul_pow]; ring
        _ = (S k * z ^ k) * y ^ (A + (k : ℝ) - 1) := by
          rw [← Real.rpow_natCast y k, ← Real.rpow_add hy.1]; congr 1; ring
    rw [h_int_k, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < A + (k : ℝ) - 1)),
      show A + (k : ℝ) - 1 + 1 = A + (k : ℝ) by ring, Real.one_rpow,
      Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]), sub_zero, taylorBetaCoeff_succ]
    dsimp only [S, A, bn, a', b']; ring

/-- Taylor series expansion $\beta(a_1, \dots, a_n; b_1, \dots, b_n \mid z) = \sum_{k=0}^\infty
c_k^{(n)} z^k$ on the open complex unit disk $|z| < 1$ for $a_i, b_i > 0$. -/
theorem hasSum_taylorBetaCoeff_complex {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (taylorBetaCoeff a b k : ℂ) * z ^ k) (genBetaRegComplex a b z) := by
  let c : ℕ → ℂ := fun k ↦ (taylorBetaCoeff a b k : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  obtain ⟨M, hM_pos, hM⟩ := taylorBetaCoeff_bound ha hb
  have hp_norm : ∀ k : ℕ, ‖p k‖ ≤ M := fun k ↦ by
    refine (p k).opNorm_le_bound hM_pos.le fun m ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, norm_mul, List.prod_ofFn,
      norm_prod]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    simpa [c, Complex.norm_real, Real.norm_eq_abs] using hM k
  have hrad : (1 : ENNReal) ≤ p.radius := by
    simpa using p.le_radius_of_bound M (r := (1 : NNReal)) (fun k ↦ by simpa using hp_norm k)
  have hp : HasFPowerSeriesOnBall p.sum p 0 p.radius :=
    p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)
  have hball_sub_rad : Metric.ball (0 : ℂ) 1 ⊆ Metric.eball (0 : ℂ) p.radius := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_one.mpr hw) hrad
  have hp_hasSum : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun k : ℕ ↦ c k * w ^ k) (p.sum w) := by
    intro w hw
    have hmem : w ∈ Metric.eball (0 : ℂ) p.radius :=
      hball_sub_rad (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have hs := hp.hasSum hmem
    simp only [zero_add] at hs
    refine hs.congr_fun fun k ↦ ?_
    simp [p, FormalMultilinearSeries.ofScalars, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  have hp_an : AnalyticOnNhd ℂ p.sum (Metric.ball (0 : ℂ) 1) :=
    hp.analyticOnNhd.mono hball_sub_rad
  have hball_sub_slit : Metric.ball (0 : ℂ) 1 ⊆ {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Set.mem_ofPred_eq, Complex.mem_slitPlane_iff]
    left
    have hre : w.re < 1 := (Complex.re_le_norm w).trans_lt hw
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hbeta_an : AnalyticOnNhd ℂ (genBetaRegComplex a b) (Metric.ball (0 : ℂ) 1) :=
    ((differentiableOn_genBetaRegComplex ha).mono hball_sub_slit).analyticOnNhd Metric.isOpen_ball
  have heq_real : ∀ x ∈ Set.Ioo (0 : ℝ) 1, p.sum (x : ℂ) = genBetaRegComplex a b (x : ℂ) := by
    intro x hx
    have hx_norm : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
    have hs1 := hp_hasSum (x : ℂ) hx_norm
    have hs2 : HasSum (fun k : ℕ ↦ c k * (x : ℂ) ^ k) (genBetaRegComplex a b (x : ℂ)) := by
      rw [genBetaRegComplex_eq_genBetaReg ha hb hx]
      simpa [c, Complex.ofReal_mul, Complex.ofReal_pow] using
        Complex.ofRealCLM.hasSum (hasSum_taylorBetaCoeff ha hb hx)
    exact hs1.unique hs2
  let z₀ : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; norm_num [z₀]
  have hfreq : ∃ᶠ w in 𝓝[≠] z₀, p.sum w = genBetaRegComplex a b w := by
    let u : ℕ → ℂ := fun m ↦ (((1 / 2 : ℝ) + 1 / ((m : ℝ) + 4) : ℝ) : ℂ)
    have hu_ioo : ∀ m : ℕ, (1 / 2 : ℝ) + 1 / ((m : ℝ) + 4) ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦ by
      have hm : (4 : ℝ) ≤ (m : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpos : 0 < 1 / ((m : ℝ) + 4) := one_div_pos.mpr (by linarith)
      have hle : 1 / ((m : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hm
      exact ⟨by linarith, by linarith⟩
    have hu_ne : ∀ m : ℕ, u m ≠ z₀ := fun m h ↦ by
      have h' := Complex.ofReal_injective h
      have : (0 : ℝ) < 1 / ((m : ℝ) + 4) :=
        one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    have hu_tend : Tendsto u atTop (𝓝[≠] z₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall hu_ne)
      have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 4) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hreal : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) + 1 / ((m : ℝ) + 4)) atTop (𝓝 (1 / 2 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1)
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact hu_tend.frequently
      (Filter.Eventually.of_forall fun m ↦ heq_real _ (hu_ioo m)).frequently
  have heqOn := hp_an.eqOn_of_preconnected_of_frequently_eq hbeta_an
    (convex_ball (0 : ℂ) 1).isPreconnected hz₀ hfreq
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [← heqOn hz_mem]
  exact hp_hasSum z hz

/-- Taylor series expansion in the one-dimensional case on the open complex unit disk $|z| < 1$:
$\beta(a_1; b_1 \mid z) = \sum_{k=0}^\infty \frac{(1 - b_1)_k}{(a_1 + k) k!} z^k$. -/
theorem hasSum_taylorBetaCoeff_one_complex {a b : Fin 1 → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦
        (((ascPochhammer ℝ k).eval (1 - b 0) / ((a 0 + k) * (k.factorial : ℝ)) : ℝ) : ℂ) * z ^ k)
      (genBetaRegComplex a b z) := by
  simpa only [taylorBetaCoeff_one] using hasSum_taylorBetaCoeff_complex ha hb hz

private lemma tendsto_pochhammer_div_factorial_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun l : ℕ ↦ (ascPochhammer ℝ l).eval (1 - b) / (l.factorial : ℝ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  let u : ℕ → ℝ := fun l ↦ |(ascPochhammer ℝ l).eval (1 - b) / (l.factorial : ℝ)|
  obtain ⟨J, hJ⟩ := exists_nat_ge b
  have hstep : ∀ l : ℕ, J ≤ l → u (l + 1) ≤ u l * Real.exp (-b / ((l + 1 : ℕ) : ℝ)) := by
    intro l hlJ
    have hpos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos l)
    have hnum_pos : 0 < 1 - b + (l : ℝ) := by
      have : (J : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hlJ
      linarith
    have heq : u (l + 1) = u l * (1 - b / ((l + 1 : ℕ) : ℝ)) := by
      dsimp only [u]
      rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
        show (ascPochhammer ℝ l).eval (1 - b) * (1 - b + (l : ℝ)) /
          (((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ)) =
          ((ascPochhammer ℝ l).eval (1 - b) / (l.factorial : ℝ)) *
            ((1 - b + (l : ℝ)) / ((l + 1 : ℕ) : ℝ)) by ring,
        abs_mul, abs_of_pos (div_pos hnum_pos hpos)]
      congr 1
      have hne : ((l + 1 : ℕ) : ℝ) ≠ 0 := hpos.ne'
      push_cast
      field_simp [hne]
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [show 1 - b / ((l + 1 : ℕ) : ℝ) = -b / ((l + 1 : ℕ) : ℝ) + 1 by ring]
    exact Real.add_one_le_exp (-b / ((l + 1 : ℕ) : ℝ))
  have hbound : ∀ m : ℕ,
      u (m + J) ≤ u J * Real.exp (-b * ∑ i ∈ Finset.range m, (1 / ((J + i + 1 : ℕ) : ℝ))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add, Finset.sum_range_succ, mul_add, Real.exp_add, ← mul_assoc]
      refine (hstep (m + J) (Nat.le_add_left J m)).trans ?_
      rw [show (m + J + 1 : ℕ) = J + m + 1 by omega,
        show -b * (1 / ((J + m + 1 : ℕ) : ℝ)) = -b / ((J + m + 1 : ℕ) : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
  have hharm : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range m, (1 / ((J + i + 1 : ℕ) : ℝ)))
      atTop atTop := by
    have hfull : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range (J + m), (1 / ((i : ℝ) + 1)))
        atTop atTop := by
      have hshift : Tendsto (fun m : ℕ ↦ J + m) atTop atTop := by
        simpa [add_comm] using tendsto_add_atTop_nat J
      exact Real.tendsto_sum_range_one_div_nat_succ_atTop.comp hshift
    have hsub : Tendsto (fun m : ℕ ↦
        (∑ i ∈ Finset.range (J + m), (1 / ((i : ℝ) + 1))) +
          -(∑ i ∈ Finset.range J, (1 / ((i : ℝ) + 1)))) atTop atTop :=
      hfull.atTop_add tendsto_const_nhds
    refine hsub.congr fun m ↦ ?_
    rw [Finset.sum_range_add, add_neg_cancel_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  have hexp_lim : Tendsto (fun m : ℕ ↦
      u J * Real.exp (-b * ∑ i ∈ Finset.range m, (1 / ((J + i + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have hbot : Tendsto (fun m : ℕ ↦ -b * ∑ i ∈ Finset.range m, (1 / ((J + i + 1 : ℕ) : ℝ)))
        atTop atBot := hharm.const_mul_atTop_of_neg (neg_lt_zero.mpr hb)
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (u J)
  have hshift_zero : Tendsto (fun m : ℕ ↦ u (m + J)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) hbound hexp_lim
  exact (tendsto_add_atTop_iff_nat J).mp hshift_zero

/-- The Taylor coefficients $c_k^{(n)}$ of $\beta(a_1, \dots, a_n; b_1, \dots, b_n \mid z)$
converge to $0$ as $k \to \infty$ whenever $a_i, b_i > 0$. -/
theorem tendsto_taylorBetaCoeff_zero {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Tendsto (taylorBetaCoeff a b) atTop (𝓝 0) := by
  cases n with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [taylorBetaCoeff_zero, show k ≠ 0 by omega]
  | succ n =>
    let a' : Fin n → ℝ := fun i ↦ a i.castSucc
    let b' : Fin n → ℝ := fun i ↦ b i.castSucc
    let A : ℝ := ∑ i : Fin (n + 1), a i
    let bn : ℝ := b (Fin.last n)
    let u : ℕ → ℝ := fun l ↦ |(ascPochhammer ℝ l).eval (1 - bn) / (l.factorial : ℝ)|
    have hA_pos : 0 < A := sum_pos_of_pos ha
    obtain ⟨M', hM'_pos, hM'⟩ :=
      taylorBetaCoeff_bound (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc)
    have hu_lim : Tendsto u atTop (𝓝 0) := by
      simpa only [abs_zero] using (tendsto_pochhammer_div_factorial_zero (hb (Fin.last n))).abs
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < ε / (4 * M') := div_pos hε (by positivity)
    obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.mp hu_lim) (ε / (4 * M')) hδ
    let S_head : ℝ := ∑ l ∈ Finset.range L, u l
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * M' * S_head / ε)
    refine ⟨max (max L 1) N₀, fun k hk ↦ ?_⟩
    have hkL : L ≤ k := (le_max_left L 1).trans ((le_max_left (max L 1) N₀).trans hk)
    have hk1 : 1 ≤ k := (le_max_right L 1).trans ((le_max_left (max L 1) N₀).trans hk)
    have hkN₀ : N₀ ≤ k := (le_max_right (max L 1) N₀).trans hk
    have hkA_pos : 0 < (k : ℝ) + A := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Real.dist_eq, sub_zero, taylorBetaCoeff_succ, abs_mul, abs_inv, abs_of_pos hkA_pos]
    have hsum_le : |∑ l ∈ Finset.range (k + 1),
        taylorBetaCoeff a' b' (k - l) * ((ascPochhammer ℝ l).eval (1 - bn) / (l.factorial : ℝ))| ≤
        M' * ∑ l ∈ Finset.range (k + 1), u l := by
      calc |∑ l ∈ Finset.range (k + 1),
            taylorBetaCoeff a' b' (k - l) *
              ((ascPochhammer ℝ l).eval (1 - bn) / (l.factorial : ℝ))|
        _ ≤ ∑ l ∈ Finset.range (k + 1),
            |taylorBetaCoeff a' b' (k - l) *
              ((ascPochhammer ℝ l).eval (1 - bn) / (l.factorial : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l ∈ Finset.range (k + 1), M' * u l := Finset.sum_le_sum fun l _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM' (k - l)) (abs_nonneg _)
        _ = M' * ∑ l ∈ Finset.range (k + 1), u l := (Finset.mul_sum _ _ _).symm
    have hu_split : ∑ l ∈ Finset.range (k + 1), u l ≤ S_head + ((k : ℝ) + 1) * (ε / (4 * M')) := by
      rw [← Finset.sum_range_add_sum_Ico u (by omega : L ≤ k + 1)]
      gcongr
      calc ∑ l ∈ Finset.Ico L (k + 1), u l
        _ ≤ ∑ _l ∈ Finset.Ico L (k + 1), (ε / (4 * M')) := Finset.sum_le_sum fun l hl ↦ by
            have hlL : L ≤ l := (Finset.mem_Ico.mp hl).1
            have hlt := hL l hlL
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hlt
            exact hlt.le
        _ = ((k + 1 - L : ℕ) : ℝ) * (ε / (4 * M')) := by
            simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ((k : ℝ) + 1) * (ε / (4 * M')) := by
            refine mul_le_mul_of_nonneg_right ?_ hδ.le
            have : (k + 1 - L : ℕ) ≤ k + 1 := Nat.sub_le (k + 1) L
            exact_mod_cast this
    have hhead_lt : ((k : ℝ) + A)⁻¹ * (M' * S_head) < ε / 2 := by
      rw [inv_mul_lt_iff₀ hkA_pos]
      have hkN₀' : (N₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN₀
      have h1 : 2 * M' * S_head < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
      nlinarith
    have htail_le : ((k : ℝ) + A)⁻¹ * (M' * (((k : ℝ) + 1) * (ε / (4 * M')))) ≤ ε / 2 := by
      rw [inv_mul_le_iff₀ hkA_pos]
      have hsimp : M' * (((k : ℝ) + 1) * (ε / (4 * M'))) = ((k : ℝ) + 1) * (ε / 4) := by
        field_simp [hM'_pos.ne']
      rw [hsimp]
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      nlinarith
    calc ((k : ℝ) + A)⁻¹ *
          |∑ l ∈ Finset.range (k + 1),
            taylorBetaCoeff a' b' (k - l) *
              ((ascPochhammer ℝ l).eval (1 - bn) / (l.factorial : ℝ))|
      _ ≤ ((k : ℝ) + A)⁻¹ * (M' * ∑ l ∈ Finset.range (k + 1), u l) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hkA_pos.le)
      _ ≤ ((k : ℝ) + A)⁻¹ * (M' * (S_head + ((k : ℝ) + 1) * (ε / (4 * M')))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_split hM'_pos.le)
            (inv_nonneg.mpr hkA_pos.le)
      _ = ((k : ℝ) + A)⁻¹ * (M' * S_head) +
            ((k : ℝ) + A)⁻¹ * (M' * (((k : ℝ) + 1) * (ε / (4 * M')))) := by ring
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead_lt htail_le
      _ = ε := add_halves ε

/-- $N$-term Taylor polynomial approximation $\sum_{k=0}^N c_k^{(n)} z^k$ of
$\beta(a_1, \dots, a_n; b_1, \dots, b_n \mid z)$ (Section 4.1, Step 3). -/
noncomputable def taylorBetaApprox (n : ℕ) (a b : Fin n → ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), taylorBetaCoeff a b k * z ^ k

theorem taylorBetaApprox_def (n : ℕ) (a b : Fin n → ℝ) (N : ℕ) (z : ℝ) :
    taylorBetaApprox n a b N z = ∑ k ∈ Finset.range (N + 1), taylorBetaCoeff a b k * z ^ k := by
  simp [taylorBetaApprox]

/-- $O(2^{-N})$ truncation error bound for the Taylor polynomial approximation on $(0, 1/2]$
(Section 4.1, lines 745–746): there exists $C > 0$ depending only on $a, b$ such that for all
$N \in \mathbb{N}$ and $z \in (0, 1/2]$,
$|\beta(a; b \mid z) - \sum_{k=0}^N c_k^{(n)} z^k| \le C \cdot (1/2)^{N + 1}$. -/
theorem taylorBetaApprox_error_bound {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ C > 0, ∀ N : ℕ, ∀ z ∈ Set.Ioc (0 : ℝ) (1 / 2),
      |genBetaReg a b z - taylorBetaApprox n a b N z| ≤ C * (1 / 2 : ℝ) ^ (N + 1) := by
  obtain ⟨M, hM_pos, hM⟩ := taylorBetaCoeff_bound ha hb
  refine ⟨2 * M, by linarith, fun N z hz ↦ ?_⟩
  have hz_ioo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
  have hnorm_sum := summable_norm_mul_pow hz_ioo.1.le hz_ioo.2 hM
  have hsplit := hnorm_sum.of_norm.sum_add_tsum_nat_add (N + 1)
  rw [(hasSum_taylorBetaCoeff ha hb hz_ioo).tsum_eq, ← taylorBetaApprox_def] at hsplit
  have htail_sum := (summable_nat_add_iff (N + 1)).mpr hnorm_sum
  rw [show genBetaReg a b z - taylorBetaApprox n a b N z =
      ∑' m : ℕ, taylorBetaCoeff a b (m + (N + 1)) * z ^ (m + (N + 1)) by linarith,
    ← Real.norm_eq_abs]
  calc ‖∑' m : ℕ, taylorBetaCoeff a b (m + (N + 1)) * z ^ (m + (N + 1))‖
    _ ≤ ∑' m : ℕ, ‖taylorBetaCoeff a b (m + (N + 1)) * z ^ (m + (N + 1))‖ :=
        norm_tsum_le_tsum_norm htail_sum
    _ ≤ ∑' m : ℕ, (M * (1 / 2 : ℝ) ^ (N + 1)) * (1 / 2 : ℝ) ^ m :=
        htail_sum.tsum_le_tsum (fun m ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.1.le _), pow_add]
          calc |taylorBetaCoeff a b (m + (N + 1))| * (z ^ m * z ^ (N + 1))
            _ ≤ M * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (N + 1)) :=
                mul_le_mul (hM _) (mul_le_mul (pow_le_pow_left₀ hz.1.le hz.2 m)
                    (pow_le_pow_left₀ hz.1.le hz.2 (N + 1))
                    (pow_nonneg hz.1.le _) (pow_nonneg (by norm_num) m))
                  (mul_nonneg (pow_nonneg hz.1.le _) (pow_nonneg hz.1.le _)) hM_pos.le
            _ = (M * (1 / 2 : ℝ) ^ (N + 1)) * (1 / 2 : ℝ) ^ m := by ring)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    _ = (2 * M) * (1 / 2 : ℝ) ^ (N + 1) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

end Papers.arxiv_2305_00846
