module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pishtiwan Othman Sabir, Ravi P. Agarwal,
   Shabaz Jalil MohammedFaeq, Pshtiwan Othman Mohammed, Nejmeddine Chorfi, Thabet Abdeljawad,
   "Hankel determinant for a general subclass of m-fold symmetric bi-univalent functions defined
   by Ruscheweyh operator", arXiv:2304.11695 (v1), https://arxiv.org/abs/2304.11695. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11695.BiUnivalent

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The $m$-Fold Ruscheweyh Operator and Subclass $\Xi_{\Sigma_m}(\lambda, \gamma; \beta)$

This module formalizes the $m$-fold Ruscheweyh derivative operator $\mathcal{R}^\gamma$ (Section 1,
L236), Definition 2.1 of the subclass $\Xi_{\Sigma_m}(\lambda, \gamma; \beta)$ (eqs. (2.1)–(2.2)),
its Carathéodory representation (eqs. (2.7)–(2.8)), the coefficient equations (2.11)–(2.20), the
exact algebraic expansion (2.21) for $a_{m+1} a_{3m+1} - a_{2m+1}^2$, rotational equivariance,
and non-vacuity via both the identity map and non-identity $m$-fold binomial functions.

## Main declarations

* `Papers.arxiv_2304_11695.mFoldRuscheweyhOp`: the $m$-fold Ruscheweyh derivative operator
  $\mathcal{R}^\gamma$ on $\mathcal{A}_m$ (L236).
* `Papers.arxiv_2304_11695.ruscheweyhCombOp`: the differential combination
  $(1 - \lambda)\frac{\mathcal{R}^\gamma f(z)}{z} + \lambda(\mathcal{R}^\gamma f(z))'$.
* `Papers.arxiv_2304_11695.IsRuscheweyhMFoldBiUnivalent`: the class
  $\Xi_{\Sigma_m}(\lambda, \gamma; \beta)$ (Definition 2.1, eqs. (2.1)–(2.2)), together with its
  specializations `IsMFoldBiUnivalentOrder` ($\Xi_{\Sigma_m}(\beta)$),
  `IsRuscheweyhBiUnivalent` ($\Xi_{\Sigma}(\lambda, \gamma; \beta)$),
  `IsLambdaBiUnivalent` ($\Xi_{\Sigma}(\lambda; \beta)$), and
  `IsBiUnivalentOrder` ($\Xi_{\Sigma}(\beta)$).
* `Papers.arxiv_2304_11695.exists_caratheodory_pair_of_isRuscheweyhMFoldBiUnivalent`:
  realization via $p, q \in \mathcal{P}_m$ satisfying eqs. (2.7)–(2.8).
* `Papers.arxiv_2304_11695.hankelDet_mFold_eq_of_caratheodory_pair`: exact algebraic
  expansion (2.21) of $a_{m+1} a_{3m+1} - a_{2m+1}^2$ in terms of $p_m, p_{2m} - q_{2m},
  p_{3m} - q_{3m}$.

## Source correspondence

In `Hankel-Sabir-etal-2023.tex` (`arXiv:2304.11695v1`):

* Section 1, L236: `mFoldRuscheweyhOp`, `taylorCoeffZero_mFoldRuscheweyhOp_mul_add_one`.
* Section 2, Definition 2.1 (L274–290, eqs. (2.1)–(2.2)): `IsRuscheweyhMFoldBiUnivalent`.
* Section 2, eqs. (2.7)–(2.21) (L318–412):
  `exists_caratheodory_pair_of_isRuscheweyhMFoldBiUnivalent`,
  `hankelDet_mFold_eq_of_caratheodory_pair`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_11695

/-! ### Auxiliary Taylor coefficient rules for `dslope` and `deriv` -/

section TaylorSlopeDeriv

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))

private lemma pow_mem_ball_zero_one {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z ^ m ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  simpa [norm_pow] using pow_lt_one₀ (norm_nonneg z) hz (by omega)

/-- For `H` holomorphic on `Metric.ball 0 1` with `H 0 = 0`, `taylorCoeffZero (dslope H 0) n`
equals `taylorCoeffZero H (n + 1)`. -/
theorem taylorCoeffZero_dslope_zero {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (Metric.ball 0 1))
    (hH0 : H 0 = 0) (n : ℕ) :
    Complex.taylorCoeffZero (dslope H 0) n = Complex.taylorCoeffZero H (n + 1) := by
  have hd_diff : DifferentiableOn ℂ (dslope H 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hH
  have hfeq : (fun z ↦ z * dslope H 0 z) = H := funext fun z ↦ by
    have hs := sub_smul_dslope H 0 z
    rwa [sub_zero, smul_eq_mul, hH0, sub_zero] at hs
  rw [← taylorCoeffZero_id_mul (analyticAt_zero_of_differentiableOn_ball one_pos hd_diff) n, hfeq]

/-- For any `H : ℂ → ℂ` and `n : ℕ`,
`taylorCoeffZero (deriv H) n = (n + 1) * taylorCoeffZero H (n + 1)`. -/
theorem taylorCoeffZero_deriv (H : ℂ → ℂ) (n : ℕ) :
    Complex.taylorCoeffZero (deriv H) n =
      ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero H (n + 1) := by
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul]
  field_simp [hne]

private lemma taylorCoeffZero_sub_const_succ (H : ℂ → ℂ) (c : ℂ) (d : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ H z - c) (d + 1) = Complex.taylorCoeffZero H (d + 1) := by
  have hd : deriv (fun z ↦ H z - c) = deriv H := funext fun _ ↦ deriv_sub_const c
  simp only [Complex.taylorCoeffZero_def, iteratedDeriv_succ', hd]

private lemma taylorCoeffZero_const_add_succ (c : ℂ) (H : ℂ → ℂ) (d : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ c + H z) (d + 1) = Complex.taylorCoeffZero H (d + 1) := by
  have hd : deriv (fun z ↦ c + H z) = deriv H := funext fun _ ↦ deriv_const_add c
  simp only [Complex.taylorCoeffZero_def, iteratedDeriv_succ', hd]

private lemma ascPochhammer_nat_add_one_div_factorial (gam n : ℕ) :
    (ascPochhammer ℝ n).eval ((gam : ℝ) + 1) / (n.factorial : ℝ) =
      ((Nat.choose (gam + n) n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hchoose : ((Nat.choose (gam + (n + 1)) (n + 1) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) =
        ((Nat.choose (gam + n) n : ℕ) : ℝ) * ((gam : ℝ) + 1 + (n : ℝ)) := by
      have h1 := Nat.choose_succ_succ (gam + n) n
      have h2 := Nat.choose_succ_right_eq (gam + n) n
      rw [show gam + n - n = gam by omega] at h2
      have hnat : (gam + n + 1).choose (n + 1) * (n + 1) =
          (gam + n).choose n * (gam + n + 1) := by
        calc (gam + n + 1).choose (n + 1) * (n + 1)
            = ((gam + n).choose n + (gam + n).choose (n + 1)) * (n + 1) := by rw [h1]
          _ = (gam + n).choose n * (n + 1) + (gam + n).choose (n + 1) * (n + 1) := by ring
          _ = (gam + n).choose n * (n + 1) + (gam + n).choose n * gam := by rw [h2]
          _ = (gam + n).choose n * (gam + n + 1) := by ring
      have hcast : (((gam + n + 1).choose (n + 1) * (n + 1) : ℕ) : ℝ) =
          (((gam + n).choose n * (gam + n + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [show gam + (n + 1) = gam + n + 1 by omega]
      push_cast at hcast ⊢
      linarith
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    calc Polynomial.eval ((gam : ℝ) + 1) (ascPochhammer ℝ n) * ((gam : ℝ) + 1 + (n : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))
        = (Polynomial.eval ((gam : ℝ) + 1) (ascPochhammer ℝ n) / (n.factorial : ℝ)) *
            ((gam : ℝ) + 1 + (n : ℝ)) / ((n + 1 : ℕ) : ℝ) := by ring
      _ = ((Nat.choose (gam + n) n : ℕ) : ℝ) * ((gam : ℝ) + 1 + (n : ℝ)) /
            ((n + 1 : ℕ) : ℝ) := by rw [ih]
      _ = ((Nat.choose (gam + (n + 1)) (n + 1) : ℕ) : ℝ) := by
            field_simp [hn1]; linarith

end TaylorSlopeDeriv

/-! ### The $m$-fold Ruscheweyh derivative operator $\mathcal{R}^\gamma$ (L236) -/

section MFoldRuscheweyh

/-- Auxiliary $m$-compressed function $w \mapsto \sum_{k=0}^\infty a_{mk+1} w^{k+1}$ used to
realize the $m$-fold Ruscheweyh operator via `Complex.ruscheweyhOp`. -/
noncomputable def compressMFold (m : ℕ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, Complex.taylorCoeffZero f (m * k + 1) * w ^ (k + 1)

private lemma hasFPowerSeriesOnBall_compressMFold {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    HasFPowerSeriesOnBall (compressMFold m f)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n : ℕ ↦ if n = 0 then 0 else Complex.taylorCoeffZero f (m * (n - 1) + 1))) 0 1 := by
  let b : ℕ → ℂ := fun n ↦ if n = 0 then 0 else Complex.taylorCoeffZero f (m * (n - 1) + 1)
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ b).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρ1 : (ρ : ℝ) < 1 := by exact_mod_cast hρ
    rcases eq_or_lt_of_le ρ.coe_nonneg with hρ0 | hρ_pos
    · refine FormalMultilinearSeries.le_radius_of_bound _ 0 fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      rcases n with _ | k
      · simp [b]
      · simp [← hρ0, zero_pow (Nat.succ_ne_zero k)]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
      let r : ℝ := (ρ : ℝ) ^ ((1 : ℝ) / (m : ℝ))
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hρ_pos _
      have hr_lt : r < 1 := Real.rpow_lt_one hρ_pos.le hρ1 (by positivity)
      have hrm : r ^ m = (ρ : ℝ) := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le,
          one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
      have hlim : Tendsto (fun j : ℕ ↦ ‖Complex.taylorCoeffZero f j * (r : ℂ) ^ j‖)
          atTop (𝓝 0) := by
        simpa [Nat.cofinite_eq_atTop] using
          (Complex.hasSum_taylorCoeffZero_mul_pow hf hmem).summable.tendsto_cofinite_zero.norm
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
      have hC_nonneg : 0 ≤ C := (norm_nonneg _).trans (mem_closedBall_zero_iff.mp (hC ⟨0, rfl⟩))
      refine FormalMultilinearSeries.le_radius_of_bound _ (C * ((ρ : ℝ) / r)) fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      rcases n with _ | k
      · simp only [b, ↓reduceIte, norm_zero, pow_zero, mul_one]
        exact mul_nonneg hC_nonneg (div_nonneg ρ.coe_nonneg hr_pos.le)
      · dsimp only [b]; rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one]
        have hbound_k : ‖Complex.taylorCoeffZero f (m * k + 1)‖ * r ^ (m * k + 1) ≤ C := by
          simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            Real.norm_of_nonneg (norm_nonneg _)] using
            mem_closedBall_zero_iff.mp (hC ⟨m * k + 1, rfl⟩)
        have hpow_eq : r ^ (m * k + 1) * ((ρ : ℝ) / r) = (ρ : ℝ) ^ (k + 1) := by
          rw [pow_succ', pow_mul, hrm, pow_succ']
          field_simp [hr_pos.ne']
        calc ‖Complex.taylorCoeffZero f (m * k + 1)‖ * (ρ : ℝ) ^ (k + 1)
            = (‖Complex.taylorCoeffZero f (m * k + 1)‖ * r ^ (m * k + 1)) * ((ρ : ℝ) / r) := by
                rw [mul_assoc, hpow_eq]
          _ ≤ C * ((ρ : ℝ) / r) :=
                mul_le_mul_of_nonneg_right hbound_k (div_nonneg ρ.coe_nonneg hr_pos.le)
  refine
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {w} hw ↦ ?_ }
  rw [eball_zero_one_eq_ball] at hw
  have hw' : w ∈ Metric.eball (0 : ℂ) 1 := by rwa [eball_zero_one_eq_ball]
  have hsum_full : HasSum (fun n : ℕ ↦ b n * w ^ n)
      (FormalMultilinearSeries.ofScalarsSum (E := ℂ) b w) :=
    (FormalMultilinearSeries.hasSum (FormalMultilinearSeries.ofScalars ℂ b)
      (Metric.mem_eball.mp hw' |>.trans_le hrad)).congr_fun fun n ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hsum_tail : HasSum (fun k : ℕ ↦ b (k + 1) * w ^ (k + 1)) (compressMFold m f w) := by
    have hsumm : Summable (fun k : ℕ ↦ b (k + 1) * w ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_full.summable
    have heq : (fun k : ℕ ↦ b (k + 1) * w ^ (k + 1)) =
        (fun k : ℕ ↦ Complex.taylorCoeffZero f (m * k + 1) * w ^ (k + 1)) := funext fun k ↦ by
      simp [b]
    rw [heq] at hsumm ⊢
    exact hsumm.hasSum
  have hshift := (hasSum_nat_add_iff' (f := fun n ↦ b n * w ^ n) 1).mp (by
    simpa [Finset.sum_range_one, b] using hsum_tail)
  rw [zero_add]
  refine hshift.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

/-- The $m$-fold Ruscheweyh derivative operator
$\mathcal{R}^\gamma : \mathcal{A}_m \to \mathcal{A}_m$ defined by
$\mathcal{R}^\gamma f(z) = z + \sum_{k=1}^\infty \binom{\gamma + k}{k} a_{mk+1} z^{mk+1}$
(Section 1, L236). -/
noncomputable def mFoldRuscheweyhOp (m gam : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * dslope (Complex.ruscheweyhOp ((gam : ℝ) + 1) (compressMFold m f)) 0 (z ^ m)

private lemma differentiableOn_compressMFold {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (compressMFold m f) (Metric.ball 0 1) := by
  rw [← eball_zero_one_eq_ball]
  exact (hasFPowerSeriesOnBall_compressMFold hm hf).analyticOnNhd.differentiableOn

private lemma taylorCoeffZero_compressMFold_succ {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    Complex.taylorCoeffZero (compressMFold m f) (k + 1) =
      Complex.taylorCoeffZero f (m * k + 1) := by
  have hfp := hasFPowerSeriesOnBall_compressMFold hm hf
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦
        (if n = 0 then 0 else Complex.taylorCoeffZero f (m * (n - 1) + 1)) * w ^ n)
        (compressMFold m f w) := fun w hw ↦ by
    have hw' : w ∈ Metric.eball (0 : ℂ) 1 := by rwa [eball_zero_one_eq_ball]
    have h0 := hfp.hasSum hw'
    rw [zero_add] at h0
    exact h0.congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  rw [Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 1),
    ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one]

/-- `mFoldRuscheweyhOp m gam f` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_mFoldRuscheweyhOp {m : ℕ} (hm : 1 ≤ m) (gam : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (mFoldRuscheweyhOp m gam f) (Metric.ball 0 1) := by
  have hcomp := differentiableOn_compressMFold hm hf
  have hr := Complex.differentiableOn_ruscheweyhOp ((gam : ℝ) + 1) hcomp
  have hd :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hr
  exact differentiableOn_id.mul
    (hd.comp (differentiableOn_id.pow m) fun _ hz ↦ pow_mem_ball_zero_one hm hz)

/-- Convergent $m$-gap Taylor series of `mFoldRuscheweyhOp m gam f` on `Metric.ball (0 : ℂ) 1`
(L236). -/
theorem hasSum_mFoldRuscheweyhOp {m : ℕ} (hm : 1 ≤ m) (gam : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      ((Nat.choose (gam + k) k : ℕ) : ℂ) * Complex.taylorCoeffZero f (m * k + 1) *
        z ^ (m * k + 1))
      (mFoldRuscheweyhOp m gam f z) := by
  have hcomp := differentiableOn_compressMFold hm hf
  have hr0 : Complex.ruscheweyhOp ((gam : ℝ) + 1) (compressMFold m f) 0 = 0 := by
    simpa [Complex.taylorCoeffZero_zero] using
      Complex.taylorCoeffZero_ruscheweyhOp_zero ((gam : ℝ) + 1) hcomp
  by_cases hz0 : z = 0
  · subst hz0
    simp only [mFoldRuscheweyhOp, zero_mul, zero_pow (Nat.succ_ne_zero _), mul_zero]
    exact hasSum_zero
  · have hzm_ne : z ^ m ≠ 0 := pow_ne_zero m hz0
    have hsum_w := Complex.hasSum_ruscheweyhOp ((gam : ℝ) + 1) hcomp (pow_mem_ball_zero_one hm hz)
    have hmul : HasSum (fun k : ℕ ↦
          ((Nat.choose (gam + k) k : ℕ) : ℂ) * Complex.taylorCoeffZero f (m * k + 1) *
            z ^ (m * k + 1))
        (z * (z ^ m)⁻¹ * Complex.ruscheweyhOp ((gam : ℝ) + 1) (compressMFold m f) (z ^ m)) := by
      refine (hsum_w.mul_left (z * (z ^ m)⁻¹)).congr_fun fun k ↦ ?_
      rw [taylorCoeffZero_compressMFold_succ hm hf k, ascPochhammer_nat_add_one_div_factorial]
      push_cast
      have hpow : z * ((z ^ m)⁻¹ * (z ^ m) ^ (k + 1)) = z ^ (m * k + 1) := by
        calc z * ((z ^ m)⁻¹ * (z ^ m) ^ (k + 1))
            = z * (((z ^ m)⁻¹ * z ^ m) * (z ^ m) ^ k) := by rw [pow_succ', mul_assoc]
          _ = z * (1 * (z ^ m) ^ k) := by rw [inv_mul_cancel₀ hzm_ne]
          _ = z ^ (m * k + 1) := by rw [one_mul, ← pow_mul, pow_succ']
      calc ((Nat.choose (gam + k) k : ℕ) : ℂ) * Complex.taylorCoeffZero f (m * k + 1) *
            z ^ (m * k + 1)
          = ((Nat.choose (gam + k) k : ℕ) : ℂ) * Complex.taylorCoeffZero f (m * k + 1) *
              (z * ((z ^ m)⁻¹ * (z ^ m) ^ (k + 1))) := by rw [← hpow]
        _ = z * (z ^ m)⁻¹ *
              (((Nat.choose (gam + k) k : ℕ) : ℂ) * Complex.taylorCoeffZero f (m * k + 1) *
                (z ^ m) ^ (k + 1)) := by ring
    have heval : z * (z ^ m)⁻¹ *
        Complex.ruscheweyhOp ((gam : ℝ) + 1) (compressMFold m f) (z ^ m) =
        mFoldRuscheweyhOp m gam f z := by
      dsimp only [mFoldRuscheweyhOp]
      rw [dslope_of_ne _ hzm_ne, slope_def_field, sub_zero, hr0, sub_zero]
      ring
    rwa [heval] at hmul

/-- General $m$-gap Taylor coefficient formula for `mFoldRuscheweyhOp m gam f` (L236). -/
theorem taylorCoeffZero_mFoldRuscheweyhOp_mul_add_one {m : ℕ} (hm : 1 ≤ m) (gam : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    Complex.taylorCoeffZero (mFoldRuscheweyhOp m gam f) (m * k + 1) =
      ((Nat.choose (gam + k) k : ℕ) : ℂ) * Complex.taylorCoeffZero f (m * k + 1) := by
  let a : ℕ → ℂ := fun n ↦
    if 1 ≤ n ∧ m ∣ (n - 1) then
      ((Nat.choose (gam + (n - 1) / m) ((n - 1) / m) : ℕ) : ℂ) *
        Complex.taylorCoeffZero f (m * ((n - 1) / m) + 1)
    else 0
  have hinj : Function.Injective (fun k : ℕ ↦ m * k + 1) := fun _ _ h ↦
    Nat.mul_left_cancel (by omega : 0 < m) (Nat.add_right_cancel h)
  have hfull : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a n * z ^ n) (mFoldRuscheweyhOp m gam f z) := fun z hz ↦ by
    refine (hinj.hasSum_iff ?_).mp ((hasSum_mFoldRuscheweyhOp hm gam hf hz).congr_fun fun j ↦ ?_)
    · intro n hn
      have hnot : ¬ (1 ≤ n ∧ m ∣ (n - 1)) := fun ⟨_, j, _⟩ ↦ hn ⟨j, by dsimp only; omega⟩
      simp [a, hnot]
    · dsimp only [Function.comp_apply, a]
      rw [ite_eq_left ⟨by omega, ⟨j, by omega⟩⟩]
      simp [Nat.mul_div_right j (by omega : 0 < m)]
  rw [Complex.taylorCoeffZero_eq_of_hasSum_on_ball hfull (m * k + 1)]
  dsimp only [a]
  rw [ite_eq_left ⟨by omega, ⟨k, by omega⟩⟩]
  simp [Nat.mul_div_right k (by omega : 0 < m)]

/-- Off-progression Taylor coefficients of `mFoldRuscheweyhOp m gam f` vanish. -/
theorem taylorCoeffZero_mFoldRuscheweyhOp_of_forall_ne {m : ℕ} (hm : 1 ≤ m) (gam : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {n : ℕ} (hn : ∀ k : ℕ, n ≠ m * k + 1) :
    Complex.taylorCoeffZero (mFoldRuscheweyhOp m gam f) n = 0 := by
  let a : ℕ → ℂ := fun n ↦
    if 1 ≤ n ∧ m ∣ (n - 1) then
      ((Nat.choose (gam + (n - 1) / m) ((n - 1) / m) : ℕ) : ℂ) *
        Complex.taylorCoeffZero f (m * ((n - 1) / m) + 1)
    else 0
  have hinj : Function.Injective (fun k : ℕ ↦ m * k + 1) := fun _ _ h ↦
    Nat.mul_left_cancel (by omega : 0 < m) (Nat.add_right_cancel h)
  have hfull : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a n * z ^ n) (mFoldRuscheweyhOp m gam f z) := fun z hz ↦ by
    refine (hinj.hasSum_iff ?_).mp ((hasSum_mFoldRuscheweyhOp hm gam hf hz).congr_fun fun j ↦ ?_)
    · intro n hn'
      have hnot : ¬ (1 ≤ n ∧ m ∣ (n - 1)) := fun ⟨_, j, _⟩ ↦ hn' ⟨j, by dsimp only; omega⟩
      simp [a, hnot]
    · dsimp only [Function.comp_apply, a]
      rw [ite_eq_left ⟨by omega, ⟨j, by omega⟩⟩]
      simp [Nat.mul_div_right j (by omega : 0 < m)]
  rw [Complex.taylorCoeffZero_eq_of_hasSum_on_ball hfull n]
  simp [a, show ¬ (1 ≤ n ∧ m ∣ (n - 1)) from fun ⟨_, k, _⟩ ↦ hn k (by omega)]

/-- The $m$-fold Ruscheweyh operator maps $\mathcal{A}_m$ into $\mathcal{A}_m$ (L234). -/
theorem isMFoldSymmetricAnalytic_mFoldRuscheweyhOp {m : ℕ} (gam : ℕ) {f : ℂ → ℂ}
    (hf : Complex.IsMFoldSymmetricAnalytic m f) :
    Complex.IsMFoldSymmetricAnalytic m (mFoldRuscheweyhOp m gam f) := by
  have hdiff := differentiableOn_mFoldRuscheweyhOp hf.one_le gam
    hf.isNormalizedAnalytic.differentiableOn
  have hd0 : deriv (mFoldRuscheweyhOp m gam f) 0 = 1 := by
    rw [← Complex.taylorCoeffZero_one]
    simpa [hf.isNormalizedAnalytic.taylorCoeffZero_eq_one] using
      taylorCoeffZero_mFoldRuscheweyhOp_mul_add_one hf.one_le gam
        hf.isNormalizedAnalytic.differentiableOn 0
  refine PaperLib.Complex.isMFoldSymmetricAnalytic_def.mpr
    ⟨hf.one_le, Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff, by simp [mFoldRuscheweyhOp], hd0⟩,
      fun n hn ↦ taylorCoeffZero_mFoldRuscheweyhOp_of_forall_ne hf.one_le gam
        hf.isNormalizedAnalytic.differentiableOn hn⟩

/-- `mFoldRuscheweyhOp` depends only on the restriction of `f` to `Metric.ball 0 1`. -/
theorem mFoldRuscheweyhOp_congr_ball {m : ℕ} (hm : 1 ≤ m) (gam : ℕ) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (mFoldRuscheweyhOp m gam f₁) (mFoldRuscheweyhOp m gam f₂) (Metric.ball 0 1) := by
  intro z hz
  have h1 := hasSum_mFoldRuscheweyhOp hm gam hf₁ hz
  have h2 : HasSum (fun k : ℕ ↦
      ((Nat.choose (gam + k) k : ℕ) : ℂ) * Complex.taylorCoeffZero f₁ (m * k + 1) *
        z ^ (m * k + 1)) (mFoldRuscheweyhOp m gam f₂ z) :=
    (hasSum_mFoldRuscheweyhOp hm gam hf₂ hz).congr_fun fun k ↦ by
      rw [Complex.taylorCoeffZero_congr_ball heq (m * k + 1)]
  exact h1.unique h2

/-- Rotational equivariance of `mFoldRuscheweyhOp` on `Metric.ball 0 1`. -/
theorem mFoldRuscheweyhOp_rotateConj {m : ℕ} (hm : 1 ≤ m) (gam : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (θ : ℝ) :
    Set.EqOn (mFoldRuscheweyhOp m gam (rotateConj θ f))
      (rotateConj θ (mFoldRuscheweyhOp m gam f)) (Metric.ball 0 1) := by
  have hrot_diff : DifferentiableOn ℂ (rotateConj θ f) (Metric.ball 0 1) := by
    refine (differentiableOn_const _).mul
      (hf.comp ((differentiableOn_const _).mul differentiableOn_id) fun z hz ↦ ?_)
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simpa using hz
  intro z hz
  have h1 := hasSum_mFoldRuscheweyhOp hm gam hrot_diff hz
  have hz_rot : Complex.exp ((θ : ℂ) * Complex.I) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simpa using hz
  have h2 := (hasSum_mFoldRuscheweyhOp hm gam hf hz_rot).mul_left
    (Complex.exp (-(θ : ℂ) * Complex.I))
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  rw [taylorCoeffZero_rotateConj_succ hf θ (m * k)]
  have hexp1 : Complex.exp (-(θ : ℂ) * Complex.I) *
      (Complex.exp ((θ : ℂ) * Complex.I) * z) ^ (m * k + 1) =
    Complex.exp (((m * k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) * z ^ (m * k + 1) := by
    rw [mul_pow, pow_succ', ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
      show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, one_mul,
      ← Complex.exp_nat_mul]
  calc ((Nat.choose (gam + k) k : ℕ) : ℂ) *
        (Complex.exp (((m * k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
          Complex.taylorCoeffZero f (m * k + 1)) * z ^ (m * k + 1)
      = ((Nat.choose (gam + k) k : ℕ) : ℂ) * Complex.taylorCoeffZero f (m * k + 1) *
          (Complex.exp (((m * k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) * z ^ (m * k + 1)) := by ring
    _ = ((Nat.choose (gam + k) k : ℕ) : ℂ) * Complex.taylorCoeffZero f (m * k + 1) *
          (Complex.exp (-(θ : ℂ) * Complex.I) *
            (Complex.exp ((θ : ℂ) * Complex.I) * z) ^ (m * k + 1)) := by rw [← hexp1]
    _ = Complex.exp (-(θ : ℂ) * Complex.I) *
          (((Nat.choose (gam + k) k : ℕ) : ℂ) * Complex.taylorCoeffZero f (m * k + 1) *
            (Complex.exp ((θ : ℂ) * Complex.I) * z) ^ (m * k + 1)) := by ring

end MFoldRuscheweyh

/-! ### The combination functional and subclass $\Xi_{\Sigma_m}(\lambda, \gamma; \beta)$ -/

section Subclass

/-- The differential-combination functional
$L_{\lambda,\gamma} f(z) = (1 - \lambda)\frac{\mathcal{R}^\gamma f(z)}{z}
+ \lambda(\mathcal{R}^\gamma f(z))'$
extended holomorphically across $z = 0$ via `dslope` (eqs. (2.1)–(2.2), (2.7)–(2.10)). -/
noncomputable def ruscheweyhCombOp (m : ℕ) (lam : ℝ) (gam : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 - (lam : ℂ)) * dslope (mFoldRuscheweyhOp m gam f) 0 z +
    (lam : ℂ) * deriv (mFoldRuscheweyhOp m gam f) z

/-- `ruscheweyhCombOp m lam gam f` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_ruscheweyhCombOp {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (gam : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (ruscheweyhCombOp m lam gam f) (Metric.ball 0 1) := by
  have hr := differentiableOn_mFoldRuscheweyhOp hm gam hf
  have hd :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hr
  exact ((differentiableOn_const _).mul hd).add
    ((differentiableOn_const _).mul (hr.deriv isOpen_ball))

/-- `ruscheweyhCombOp` depends only on the restriction of `f` to `Metric.ball 0 1`. -/
theorem ruscheweyhCombOp_congr_ball {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (gam : ℕ) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (ruscheweyhCombOp m lam gam f₁) (ruscheweyhCombOp m lam gam f₂) (Metric.ball 0 1) := by
  have hreq := mFoldRuscheweyhOp_congr_ball hm gam hf₁ hf₂ heq
  intro z hz
  dsimp only [ruscheweyhCombOp]
  have hev := hreq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  have hev0 := hreq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hdslope : dslope (mFoldRuscheweyhOp m gam f₁) 0 z =
      dslope (mFoldRuscheweyhOp m gam f₂) 0 z := by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, dslope_same, hev0.deriv_eq]
    · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
        hreq hz, hreq (mem_ball_self one_pos)]
  rw [hdslope, hev.deriv_eq]

/-- Rotational phase shift property of `ruscheweyhCombOp`:
$L_{\lambda,\gamma}(f_\theta)(z) = (L_{\lambda,\gamma} f)(e^{i\theta} z)$ on `Metric.ball 0 1`. -/
theorem ruscheweyhCombOp_rotateConj {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (gam : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (θ : ℝ) :
    Set.EqOn (ruscheweyhCombOp m lam gam (rotateConj θ f))
      (rotateCaratheodory θ (ruscheweyhCombOp m lam gam f)) (Metric.ball 0 1) := by
  have hreq := mFoldRuscheweyhOp_rotateConj hm gam hf θ
  have hr_diff := differentiableOn_mFoldRuscheweyhOp hm gam hf
  let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  have hc_inv : Complex.exp (-(θ : ℂ) * Complex.I) = c⁻¹ := by
    dsimp only [c]; rw [← Complex.exp_neg]; congr 1; ring
  have hderiv_rot : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      deriv (rotateConj θ (mFoldRuscheweyhOp m gam f)) w =
        deriv (mFoldRuscheweyhOp m gam f) (c * w) := by
    intro w hw
    have hcw : c * w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, show ‖c‖ = 1 by
        dsimp only [c]; rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; simp, one_mul]
      exact hw
    have hd1 := ((hr_diff.differentiableAt (isOpen_ball.mem_nhds hcw)).hasDerivAt.comp w
      ((hasDerivAt_id' w).const_mul c)).const_mul c⁻¹
    have hd1' : HasDerivAt (rotateConj θ (mFoldRuscheweyhOp m gam f))
        (deriv (mFoldRuscheweyhOp m gam f) (c * w)) w := by
      have heq_d : c⁻¹ * (deriv (mFoldRuscheweyhOp m gam f) (c * w) * (c * 1)) =
          deriv (mFoldRuscheweyhOp m gam f) (c * w) := by
        field_simp [hc_ne]
      rw [← heq_d]
      refine hd1.congr_of_eventuallyEq (EventuallyEq.of_eq (funext fun u ↦ ?_))
      dsimp only [rotateConj, Function.comp_apply, id_eq]
      rw [hc_inv]
    exact hd1'.deriv
  intro z hz
  have hev := hreq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  have hev0 := hreq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hdslope : dslope (mFoldRuscheweyhOp m gam (rotateConj θ f)) 0 z =
      dslope (mFoldRuscheweyhOp m gam f) 0 (c * z) := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [mul_zero, dslope_same, dslope_same, hev0.deriv_eq,
        hderiv_rot 0 (mem_ball_self one_pos), mul_zero]
    · have hcz0 : c * z ≠ 0 := mul_ne_zero hc_ne hz0
      have hr0 : mFoldRuscheweyhOp m gam f 0 = 0 := by simp [mFoldRuscheweyhOp]
      rw [dslope_of_ne _ hz0, dslope_of_ne _ hcz0, slope_def_field, slope_def_field,
        hreq hz, hreq (mem_ball_self one_pos)]
      dsimp only [rotateConj]
      rw [hc_inv, sub_zero, sub_zero]
      change (c⁻¹ * mFoldRuscheweyhOp m gam f (c * z) -
          c⁻¹ * mFoldRuscheweyhOp m gam f (c * 0)) / z =
        (mFoldRuscheweyhOp m gam f (c * z) - mFoldRuscheweyhOp m gam f 0) / (c * z)
      rw [mul_zero, hr0, mul_zero, sub_zero, sub_zero]
      field_simp [hc_ne, hz0]
  dsimp only [ruscheweyhCombOp]
  rw [rotateCaratheodory_apply, hdslope, hev.deriv_eq, hderiv_rot z hz]
  rfl

/-- At $z = 0$, `ruscheweyhCombOp m lam gam f 0 = 1` for $f \in \mathcal{A}_m$. -/
theorem ruscheweyhCombOp_zero {m : ℕ} (lam : ℝ) (gam : ℕ) {f : ℂ → ℂ}
    (hf : Complex.IsMFoldSymmetricAnalytic m f) :
    ruscheweyhCombOp m lam gam f 0 = 1 := by
  have hr := isMFoldSymmetricAnalytic_mFoldRuscheweyhOp gam hf
  dsimp only [ruscheweyhCombOp]
  rw [dslope_same, hr.isNormalizedAnalytic.deriv_zero]
  ring

/-- General $m$-gap Taylor coefficient formula for `ruscheweyhCombOp m lam gam f`
(eqs. (2.9)–(2.10)). -/
theorem taylorCoeffZero_ruscheweyhCombOp_mul {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (gam : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    Complex.taylorCoeffZero (ruscheweyhCombOp m lam gam f) (m * k) =
      (((m * k : ℕ) : ℂ) * (lam : ℂ) + 1) *
        ((Nat.choose (gam + k) k : ℕ) : ℂ) * Complex.taylorCoeffZero f (m * k + 1) := by
  have hr := differentiableOn_mFoldRuscheweyhOp hm gam hf
  have hr0 : mFoldRuscheweyhOp m gam f 0 = 0 := by simp [mFoldRuscheweyhOp]
  have hd :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hr
  have hderiv := hr.deriv isOpen_ball
  let f1 : ℂ → ℂ := fun z ↦ (1 - (lam : ℂ)) * dslope (mFoldRuscheweyhOp m gam f) 0 z
  let f2 : ℂ → ℂ := fun z ↦ (lam : ℂ) * deriv (mFoldRuscheweyhOp m gam f) z
  have hf1_an : AnalyticAt ℂ f1 0 :=
    analyticAt_zero_of_differentiableOn_ball one_pos ((differentiableOn_const _).mul hd)
  have hf2_an : AnalyticAt ℂ f2 0 :=
    analyticAt_zero_of_differentiableOn_ball one_pos ((differentiableOn_const _).mul hderiv)
  have hfun : ruscheweyhCombOp m lam gam f = f1 + f2 := funext fun _ ↦ rfl
  rw [hfun, taylorCoeffZero_add hf1_an hf2_an (m * k)]
  dsimp only [f1, f2]
  rw [taylorCoeffZero_const_mul, taylorCoeffZero_const_mul,
    taylorCoeffZero_dslope_zero hr hr0, taylorCoeffZero_deriv,
    taylorCoeffZero_mFoldRuscheweyhOp_mul_add_one hm gam hf k]
  push_cast
  ring

/-- Off-progression Taylor coefficients of `ruscheweyhCombOp m lam gam f` vanish. -/
theorem taylorCoeffZero_ruscheweyhCombOp_of_forall_ne {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (gam : ℕ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {n : ℕ}
    (hn : ∀ k : ℕ, n ≠ m * k) :
    Complex.taylorCoeffZero (ruscheweyhCombOp m lam gam f) n = 0 := by
  have hr := differentiableOn_mFoldRuscheweyhOp hm gam hf
  have hr0 : mFoldRuscheweyhOp m gam f 0 = 0 := by simp [mFoldRuscheweyhOp]
  have hd :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hr
  have hderiv := hr.deriv isOpen_ball
  let f1 : ℂ → ℂ := fun z ↦ (1 - (lam : ℂ)) * dslope (mFoldRuscheweyhOp m gam f) 0 z
  let f2 : ℂ → ℂ := fun z ↦ (lam : ℂ) * deriv (mFoldRuscheweyhOp m gam f) z
  have hf1_an : AnalyticAt ℂ f1 0 :=
    analyticAt_zero_of_differentiableOn_ball one_pos ((differentiableOn_const _).mul hd)
  have hf2_an : AnalyticAt ℂ f2 0 :=
    analyticAt_zero_of_differentiableOn_ball one_pos ((differentiableOn_const _).mul hderiv)
  have hfun : ruscheweyhCombOp m lam gam f = f1 + f2 := funext fun _ ↦ rfl
  rw [hfun, taylorCoeffZero_add hf1_an hf2_an n]
  dsimp only [f1, f2]
  rw [taylorCoeffZero_const_mul, taylorCoeffZero_const_mul,
    taylorCoeffZero_dslope_zero hr hr0, taylorCoeffZero_deriv,
    taylorCoeffZero_mFoldRuscheweyhOp_of_forall_ne hm gam hf fun k ↦ by
      have := hn k; omega]
  ring

/-- The subclass $\Xi_{\Sigma_m}(\lambda, \gamma; \beta)$ (`Hankel-Sabir-etal-2023.tex:274-290`,
eqs. (2.1)–(2.2)): a function $f \in \Sigma_m$ (`Complex.IsMFoldBiUnivalent m f`) belongs to
$\Xi_{\Sigma_m}(\lambda, \gamma; \beta)$ ($\lambda \ge 1$, $\gamma \in \mathbb{N}_0$,
$0 \le \beta < 1$, $m \in \mathbb{N}$) if both $L_{\lambda,\gamma} f$ and $L_{\lambda,\gamma} g$
($g = f^{-1}$) have real part strictly exceeding $\beta$ throughout the open unit disk
$\mathbb{U}$. -/
@[expose] def IsRuscheweyhMFoldBiUnivalent (m : ℕ) (lam : ℝ) (gam : ℕ) (beta : ℝ)
    (f : ℂ → ℂ) : Prop :=
  1 ≤ m ∧ 1 ≤ lam ∧ 0 ≤ beta ∧ beta < 1 ∧ Complex.IsMFoldBiUnivalent m f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, beta < (ruscheweyhCombOp m lam gam f z).re) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 1,
      beta < (ruscheweyhCombOp m lam gam (Complex.biUnivalentInv f) w).re)

/-- Specialization $\Xi_{\Sigma_m}(\beta) = \Xi_{\Sigma_m}(1, 0; \beta)$ (Corollary 2.1). -/
@[expose] def IsMFoldBiUnivalentOrder (m : ℕ) (beta : ℝ) (f : ℂ → ℂ) : Prop :=
  IsRuscheweyhMFoldBiUnivalent m 1 0 beta f

/-- Specialization $\Xi_{\Sigma}(\lambda, \gamma; \beta) = \Xi_{\Sigma_1}(\lambda, \gamma; \beta)$
(Corollary 2.2). -/
@[expose] def IsRuscheweyhBiUnivalent (lam : ℝ) (gam : ℕ) (beta : ℝ) (f : ℂ → ℂ) : Prop :=
  IsRuscheweyhMFoldBiUnivalent 1 lam gam beta f

/-- Specialization $\Xi_{\Sigma}(\lambda; \beta) = \Xi_{\Sigma_1}(\lambda, 0; \beta)$
(Corollary 2.3). -/
@[expose] def IsLambdaBiUnivalent (lam beta : ℝ) (f : ℂ → ℂ) : Prop :=
  IsRuscheweyhMFoldBiUnivalent 1 lam 0 beta f

/-- Specialization $\Xi_{\Sigma}(\beta) = \Xi_{\Sigma_1}(1, 0; \beta)$ (Corollary 2.4). -/
@[expose] def IsBiUnivalentOrder (beta : ℝ) (f : ℂ → ℂ) : Prop :=
  IsRuscheweyhMFoldBiUnivalent 1 1 0 beta f

/-- Non-vacuity witness: for all valid parameters `1 ≤ m`, `1 ≤ lam`, `gam : ℕ`, `0 ≤ beta`,
`beta < 1`, the identity map belongs to $\Xi_{\Sigma_m}(\lambda, \gamma; \beta)$. -/
theorem isRuscheweyhMFoldBiUnivalent_id {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam)
    (gam : ℕ) {beta : ℝ} (hb0 : 0 ≤ beta) (hb1 : beta < 1) :
    IsRuscheweyhMFoldBiUnivalent m lam gam beta id := by
  have hid := PaperLib.Complex.isMFoldBiUnivalent_id hm
  have hrid : Set.EqOn (mFoldRuscheweyhOp m gam id) id (Metric.ball 0 1) := fun z hz ↦ by
    have h1 := hasSum_mFoldRuscheweyhOp hm gam differentiableOn_id hz
    let g : ℕ → ℂ := fun k ↦
      ((Nat.choose (gam + k) k : ℕ) : ℂ) * Complex.taylorCoeffZero id (m * k + 1) *
        z ^ (m * k + 1)
    have h2 : HasSum g z := by
      rw [show z = g 0 by simp [g]]
      refine hasSum_single 0 fun k hk ↦ ?_
      have hgt : 1 < m * k + 1 := by
        have : 0 < m := hm
        have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        nlinarith
      have hzero : Complex.taylorCoeffZero id (m * k + 1) = 0 := by
        rcases Nat.exists_eq_add_of_lt hgt with ⟨d, hd⟩
        rw [hd, Complex.taylorCoeffZero_def, iteratedDeriv_succ',
          show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from funext deriv_id,
          Nat.add_comm 1 d, iteratedDeriv_succ', deriv_const']
        simp
      dsimp only [g]
      rw [hzero, mul_zero, zero_mul]
    exact h1.unique h2
  have hcomb_id : ∀ z ∈ Metric.ball (0 : ℂ) 1, ruscheweyhCombOp m lam gam id z = 1 := by
    intro z hz
    have hev := hrid.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hd : dslope (mFoldRuscheweyhOp m gam id) 0 z = 1 := by
      by_cases hz0 : z = 0
      · subst hz0
        have hev0 := hrid.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
        rw [dslope_same, hev0.deriv_eq, deriv_id]
      · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hrid hz,
          hrid (mem_ball_self one_pos), id_eq, id_eq, sub_zero, div_self hz0]
    dsimp only [ruscheweyhCombOp]
    rw [hd, hev.deriv_eq, deriv_id]
    ring
  have hinv_eq : Set.EqOn (Complex.biUnivalentInv id) id (Metric.ball 0 1) :=
    (Complex.isBiUnivalent_id.eqOn_biUnivalentInv differentiableOn_id
      (Complex.isLocalInverseAtZero_iff.mpr ⟨differentiableAt_id, rfl, EventuallyEq.rfl⟩)).symm
  have hinv_diff :=
    hid.biUnivalentInv.isMFoldSymmetricAnalytic.isNormalizedAnalytic.differentiableOn
  refine ⟨hm, hlam, hb0, hb1, hid, fun z hz ↦ by rw [hcomb_id z hz]; simpa using hb1,
    fun w hw ↦ ?_⟩
  rw [ruscheweyhCombOp_congr_ball hm lam gam hinv_diff differentiableOn_id hinv_eq hw,
    hcomb_id w hw]
  simpa using hb1

private lemma ruscheweyhCombOp_rescale {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) (gam : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Set.EqOn (ruscheweyhCombOp m lam gam (fun z ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * z)))
      (fun z ↦ ruscheweyhCombOp m lam gam f ((r : ℂ) * z)) (Metric.ball 0 1) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hmaps : Set.MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (mul_lt_mul_of_pos_left hz hr0).trans_le (by simpa using hr1)
  let fr : ℂ → ℂ := fun z ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * z)
  have hfr_diff : DifferentiableOn ℂ fr (Metric.ball 0 1) :=
    (differentiableOn_const _).mul
      (hf.comp ((differentiableOn_const _).mul differentiableOn_id) hmaps)
  have hreq : Set.EqOn (mFoldRuscheweyhOp m gam fr)
      (fun z ↦ (r : ℂ)⁻¹ * mFoldRuscheweyhOp m gam f ((r : ℂ) * z)) (Metric.ball 0 1) := by
    intro z hz
    have h1 := hasSum_mFoldRuscheweyhOp hm gam hfr_diff hz
    have h2 := (hasSum_mFoldRuscheweyhOp hm gam hf (hmaps hz)).mul_left (r : ℂ)⁻¹
    have hterm : ∀ k : ℕ,
        ((Nat.choose (gam + k) k : ℕ) : ℂ) * Complex.taylorCoeffZero fr (m * k + 1) *
          z ^ (m * k + 1) =
        (r : ℂ)⁻¹ * (((Nat.choose (gam + k) k : ℕ) : ℂ) *
          Complex.taylorCoeffZero f (m * k + 1) * ((r : ℂ) * z) ^ (m * k + 1)) := fun k ↦ by
      have hcomp := taylorCoeffZero_comp_const_mul (r : ℂ)
        (analyticAt_zero_of_differentiableOn_ball one_pos hf) (m * k + 1)
      have hcmul := taylorCoeffZero_const_mul (r : ℂ)⁻¹ (fun w ↦ f ((r : ℂ) * w)) (m * k + 1)
      change ((Nat.choose (gam + k) k : ℕ) : ℂ) *
          Complex.taylorCoeffZero (fun w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)) (m * k + 1) *
          z ^ (m * k + 1) = _
      rw [hcmul, hcomp, mul_pow]
      ring
    exact h1.unique (h2.congr_fun hterm)
  have hr_diff := differentiableOn_mFoldRuscheweyhOp hm gam hf
  have hderiv_rot : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun u ↦ (r : ℂ)⁻¹ * mFoldRuscheweyhOp m gam f ((r : ℂ) * u)) w =
        deriv (mFoldRuscheweyhOp m gam f) ((r : ℂ) * w) := by
    intro w hw
    have hd1 := ((hr_diff.differentiableAt (isOpen_ball.mem_nhds (hmaps hw))).hasDerivAt.comp w
      ((hasDerivAt_id' w).const_mul (r : ℂ))).const_mul (r : ℂ)⁻¹
    have heq_d : (r : ℂ)⁻¹ * (deriv (mFoldRuscheweyhOp m gam f) ((r : ℂ) * w) * ((r : ℂ) * 1)) =
        deriv (mFoldRuscheweyhOp m gam f) ((r : ℂ) * w) := by
      field_simp [hr_ne]
    rw [← heq_d]
    exact hd1.deriv
  intro z hz
  have hev := hreq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  have hev0 := hreq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hdslope : dslope (mFoldRuscheweyhOp m gam fr) 0 z =
      dslope (mFoldRuscheweyhOp m gam f) 0 ((r : ℂ) * z) := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [mul_zero, dslope_same, dslope_same, hev0.deriv_eq,
        hderiv_rot 0 (mem_ball_self one_pos), mul_zero]
    · have hrz0 : (r : ℂ) * z ≠ 0 := mul_ne_zero hr_ne hz0
      have hr0_val : mFoldRuscheweyhOp m gam f 0 = 0 := by simp [mFoldRuscheweyhOp]
      rw [dslope_of_ne _ hz0, dslope_of_ne _ hrz0, slope_def_field, slope_def_field,
        hreq hz, hreq (mem_ball_self one_pos)]
      dsimp only
      rw [mul_zero, hr0_val, mul_zero, sub_zero, sub_zero]
      field_simp [hr_ne, hz0]
      ring
  dsimp only [ruscheweyhCombOp]
  rw [hdslope, hev.deriv_eq, hderiv_rot z hz]

/-- Non-degenerate intended-domain witness: for all valid parameters `1 ≤ m`, `1 ≤ lam`,
`gam : ℕ`, `0 ≤ beta`, `beta < 1`, there exists a non-identity function
$f \in \Xi_{\Sigma_m}(\lambda, \gamma; \beta)$ with non-vanishing $(m+1)$-st Taylor
coefficient $a_{m+1} \ne 0$. -/
theorem exists_isRuscheweyhMFoldBiUnivalent_ne_id {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 1 ≤ lam)
    (gam : ℕ) {beta : ℝ} (hb0 : 0 ≤ beta) (hb1 : beta < 1) :
    ∃ f : ℂ → ℂ, IsRuscheweyhMFoldBiUnivalent m lam gam beta f ∧
      Complex.taylorCoeffZero f (m + 1) ≠ 0 := by
  have hc0_norm : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  have hnc0_norm : ‖-(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  let f₀ := PaperLib.Complex.mFoldBinomialFun m (1 / 2)
  let g₀ := PaperLib.Complex.mFoldBinomialFun m (-(1 / 2))
  have hf₀_bi := PaperLib.Complex.isMFoldBiUnivalent_mFoldBinomialFun hm hc0_norm
  have hg₀_bi := PaperLib.Complex.isMFoldBiUnivalent_mFoldBinomialFun hm hnc0_norm
  have hf₀_diff := hf₀_bi.isMFoldSymmetricAnalytic.isNormalizedAnalytic.differentiableOn
  have hg₀_diff := hg₀_bi.isMFoldSymmetricAnalytic.isNormalizedAnalytic.differentiableOn
  have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := mem_ball_self one_pos
  have hf₀_cont : ContinuousAt (fun z ↦ (ruscheweyhCombOp m lam gam f₀ z).re) 0 :=
    Complex.continuous_re.continuousAt.comp
      ((differentiableOn_ruscheweyhCombOp hm lam gam hf₀_diff).differentiableAt
        (isOpen_ball.mem_nhds h0)).continuousAt
  have hg₀_cont : ContinuousAt (fun w ↦ (ruscheweyhCombOp m lam gam g₀ w).re) 0 :=
    Complex.continuous_re.continuousAt.comp
      ((differentiableOn_ruscheweyhCombOp hm lam gam hg₀_diff).differentiableAt
        (isOpen_ball.mem_nhds h0)).continuousAt
  have hf₀_0 : (ruscheweyhCombOp m lam gam f₀ 0).re = 1 := by
    rw [ruscheweyhCombOp_zero lam gam hf₀_bi.isMFoldSymmetricAnalytic, Complex.one_re]
  have hg₀_0 : (ruscheweyhCombOp m lam gam g₀ 0).re = 1 := by
    rw [ruscheweyhCombOp_zero lam gam hg₀_bi.isMFoldSymmetricAnalytic, Complex.one_re]
  have h1b_pos : 0 < 1 - beta := by linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hf₀_cont (1 - beta) h1b_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hg₀_cont (1 - beta) h1b_pos
  set r : ℝ := min 1 (min δ₁ δ₂) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by
    have : min 1 (min δ₁ δ₂) ≤ 1 := min_le_left _ _
    dsimp only [r]; linarith
  have hr_le1 : r ≤ 1 := hr_lt1.le
  have hrm_pos : 0 < r ^ m := pow_pos hr_pos m
  have hrm_le1 : r ^ m ≤ 1 := pow_le_one₀ hr_pos.le hr_le1
  let c : ℂ := ((r ^ m / 2 : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hc_norm : ‖c‖ ≤ 1 := by
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hnc_norm : ‖-c‖ ≤ 1 := by rwa [norm_neg]
  let f := PaperLib.Complex.mFoldBinomialFun m c
  let g := PaperLib.Complex.mFoldBinomialFun m (-c)
  have hf_bi := PaperLib.Complex.isMFoldBiUnivalent_mFoldBinomialFun hm hc_norm
  have hg_bi := PaperLib.Complex.isMFoldBiUnivalent_mFoldBinomialFun hm hnc_norm
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hf_scale : f = fun z ↦ (r : ℂ)⁻¹ * f₀ ((r : ℂ) * z) := funext fun z ↦ by
    dsimp only [f, f₀, c]
    rw [PaperLib.Complex.mFoldBinomialFun_apply, PaperLib.Complex.mFoldBinomialFun_apply]
    have harg : (1 : ℂ) - ((r ^ m / 2 : ℝ) : ℂ) * z ^ m =
        1 - (1 / 2 : ℂ) * ((r : ℂ) * z) ^ m := by
      push_cast; rw [mul_pow]; ring
    rw [harg, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
  have hg_scale : g = fun z ↦ (r : ℂ)⁻¹ * g₀ ((r : ℂ) * z) := funext fun z ↦ by
    dsimp only [g, g₀, c]
    rw [PaperLib.Complex.mFoldBinomialFun_apply, PaperLib.Complex.mFoldBinomialFun_apply]
    have harg : (1 : ℂ) - -((r ^ m / 2 : ℝ) : ℂ) * z ^ m =
        1 - -(1 / 2 : ℂ) * ((r : ℂ) * z) ^ m := by
      push_cast; rw [mul_pow]; ring
    rw [harg, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
  have hrz_dist : ∀ z ∈ Metric.ball (0 : ℂ) 1, dist ((r : ℂ) * z) 0 < min δ₁ δ₂ := fun z hz ↦ by
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hm1 : min 1 (min δ₁ δ₂) ≤ min δ₁ δ₂ := min_le_right _ _
    have hmin_pos : 0 < min 1 (min δ₁ δ₂) := lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos)
    dsimp only [r]
    nlinarith
  have hinv_eq : Set.EqOn (Complex.biUnivalentInv f) g (Metric.ball 0 1) :=
    (PaperLib.Complex.isBiUnivalentInverse_mFoldBinomialFun hm hc_norm).eqOn_biUnivalentInv.symm
  have hinv_diff :=
    hf_bi.biUnivalentInv.isMFoldSymmetricAnalytic.isNormalizedAnalytic.differentiableOn
  have hg_diff := hg_bi.isMFoldSymmetricAnalytic.isNormalizedAnalytic.differentiableOn
  refine ⟨f, ⟨hm, hlam, hb0, hb1, hf_bi, fun z hz ↦ ?_, fun w hw ↦ ?_⟩, ?_⟩
  · rw [hf_scale, ruscheweyhCombOp_rescale hm lam gam hf₀_diff hr_pos hr_le1 hz]
    have hd := hδ₁ (lt_of_lt_of_le (hrz_dist z hz) (min_le_left _ _))
    rw [hf₀_0, Real.dist_eq, abs_sub_lt_iff] at hd
    linarith
  · have hcongr := ruscheweyhCombOp_congr_ball hm lam gam hinv_diff hg_diff hinv_eq hw
    rw [hcongr]
    change beta < (ruscheweyhCombOp m lam gam g w).re
    rw [hg_scale, ruscheweyhCombOp_rescale hm lam gam hg₀_diff hr_pos hr_le1 hw]
    have hd := hδ₂ (lt_of_lt_of_le (hrz_dist w hw) (min_le_right _ _))
    rw [hg₀_0, Real.dist_eq, abs_sub_lt_iff] at hd
    linarith
  · rw [PaperLib.Complex.taylorCoeffZero_mFoldBinomialFun_add_one hm hc_norm]
    exact div_ne_zero hc_ne (Nat.cast_ne_zero.mpr (by omega))

/-- Rotational invariance of $\Xi_{\Sigma_m}(\lambda, \gamma; \beta)$. -/
theorem IsRuscheweyhMFoldBiUnivalent.rotateConj {m : ℕ} {lam : ℝ} {gam : ℕ} {beta : ℝ}
    {f : ℂ → ℂ} (hf : IsRuscheweyhMFoldBiUnivalent m lam gam beta f) (θ : ℝ) :
    IsRuscheweyhMFoldBiUnivalent m lam gam beta (rotateConj θ f) := by
  obtain ⟨hm, hlam, hb0, hb1, hf_bi, hf_re, hg_re⟩ := hf
  have hrot_bi := isMFoldBiUnivalent_rotateConj hf_bi θ
  have hinv_eq := (isBiUnivalent_rotateConj hf_bi.isBiUnivalent θ).2
  have hf_diff := hf_bi.isMFoldSymmetricAnalytic.isNormalizedAnalytic.differentiableOn
  have hg_diff :=
    hf_bi.biUnivalentInv.isMFoldSymmetricAnalytic.isNormalizedAnalytic.differentiableOn
  have hrot_inv_diff :=
    hrot_bi.biUnivalentInv.isMFoldSymmetricAnalytic.isNormalizedAnalytic.differentiableOn
  have hinv_rot_diff :=
    (isMFoldSymmetricAnalytic_rotateConj
      hf_bi.biUnivalentInv.isMFoldSymmetricAnalytic θ).isNormalizedAnalytic.differentiableOn
  refine ⟨hm, hlam, hb0, hb1, hrot_bi, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · rw [ruscheweyhCombOp_rotateConj hm lam gam hf_diff θ hz, rotateCaratheodory_apply]
    refine hf_re _ ?_
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simpa using hz
  · rw [ruscheweyhCombOp_congr_ball hm lam gam hrot_inv_diff hinv_rot_diff hinv_eq hw,
      ruscheweyhCombOp_rotateConj hm lam gam hg_diff θ hw, rotateCaratheodory_apply]
    refine hg_re _ ?_
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simpa using hw

/-- **Carathéodory representation (eqs. (2.7)–(2.8))**:
Every $f \in \Xi_{\Sigma_m}(\lambda, \gamma; \beta)$ admits $p, q \in \mathcal{P}_m$ satisfying
$L_{\lambda,\gamma} f(z) = \beta + (1 - \beta) p(z)$ and
$L_{\lambda,\gamma} g(w) = \beta + (1 - \beta) q(w)$ ($g = f^{-1}$) on `Metric.ball 0 1`. -/
theorem exists_caratheodory_pair_of_isRuscheweyhMFoldBiUnivalent {m : ℕ} {lam : ℝ} {gam : ℕ}
    {beta : ℝ} {f : ℂ → ℂ} (hf : IsRuscheweyhMFoldBiUnivalent m lam gam beta f) :
    ∃ p q : ℂ → ℂ,
      Complex.IsMFoldSymmetricCaratheodory m p ∧
      Complex.IsMFoldSymmetricCaratheodory m q ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ruscheweyhCombOp m lam gam f z = (beta : ℂ) + ((1 - beta : ℝ) : ℂ) * p z) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        ruscheweyhCombOp m lam gam (Complex.biUnivalentInv f) w =
          (beta : ℂ) + ((1 - beta : ℝ) : ℂ) * q w) := by
  obtain ⟨hm, _, _, hb1, hf_bi, hf_re, hg_re⟩ := hf
  have h1b_pos : 0 < 1 - beta := by linarith
  have h1b_ne : ((1 - beta : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1b_pos.ne'
  have h1b_ne' : (1 : ℂ) - (beta : ℂ) ≠ 0 := by exact_mod_cast h1b_pos.ne'
  let p : ℂ → ℂ := fun z ↦
    (ruscheweyhCombOp m lam gam f z - (beta : ℂ)) / ((1 - beta : ℝ) : ℂ)
  let q : ℂ → ℂ := fun w ↦
    (ruscheweyhCombOp m lam gam (Complex.biUnivalentInv f) w - (beta : ℂ)) /
      ((1 - beta : ℝ) : ℂ)
  have hf_diff := hf_bi.isMFoldSymmetricAnalytic.isNormalizedAnalytic.differentiableOn
  have hg_diff :=
    hf_bi.biUnivalentInv.isMFoldSymmetricAnalytic.isNormalizedAnalytic.differentiableOn
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    ((differentiableOn_ruscheweyhCombOp hm lam gam hf_diff).sub
      (differentiableOn_const _)).div_const _
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    ((differentiableOn_ruscheweyhCombOp hm lam gam hg_diff).sub
      (differentiableOn_const _)).div_const _
  have hp0 : p 0 = 1 := by
    dsimp only [p]
    rw [ruscheweyhCombOp_zero lam gam hf_bi.isMFoldSymmetricAnalytic]
    push_cast; field_simp [h1b_ne']
  have hq0 : q 0 = 1 := by
    dsimp only [q]
    rw [ruscheweyhCombOp_zero lam gam hf_bi.biUnivalentInv.isMFoldSymmetricAnalytic]
    push_cast; field_simp [h1b_ne']
  have hp_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (p z).re := fun z hz ↦ by
    dsimp only [p]
    rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    exact div_nonneg (sub_nonneg.mpr (hf_re z hz).le) h1b_pos.le
  have hq_re : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (q w).re := fun w hw ↦ by
    dsimp only [q]
    rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    exact div_nonneg (sub_nonneg.mpr (hg_re w hw).le) h1b_pos.le
  have hp_fun : p = fun z ↦
      (((1 - beta : ℝ) : ℂ))⁻¹ * (ruscheweyhCombOp m lam gam f z - (beta : ℂ)) :=
    funext fun z ↦ by dsimp only [p]; ring
  have hq_fun : q = fun w ↦
      (((1 - beta : ℝ) : ℂ))⁻¹ *
        (ruscheweyhCombOp m lam gam (Complex.biUnivalentInv f) w - (beta : ℂ)) :=
    funext fun w ↦ by dsimp only [q]; ring
  have hp_symm : Complex.IsMFoldSymmetricCaratheodory m p := by
    refine PaperLib.Complex.isMFoldSymmetricCaratheodory_def.mpr
      ⟨hm, Complex.isNormalizedCaratheodory_iff.mpr
        ⟨Complex.isCaratheodoryOnDisc_iff.mpr ⟨hp_diff, hp_re⟩, hp0⟩, fun n hn ↦ ?_⟩
    rcases n with _ | d
    · exact absurd (dvd_zero m) hn
    · rw [hp_fun, taylorCoeffZero_const_mul, taylorCoeffZero_sub_const_succ,
        taylorCoeffZero_ruscheweyhCombOp_of_forall_ne hm lam gam hf_diff
          (fun k hk ↦ hn ⟨k, hk⟩), mul_zero]
  have hq_symm : Complex.IsMFoldSymmetricCaratheodory m q := by
    refine PaperLib.Complex.isMFoldSymmetricCaratheodory_def.mpr
      ⟨hm, Complex.isNormalizedCaratheodory_iff.mpr
        ⟨Complex.isCaratheodoryOnDisc_iff.mpr ⟨hq_diff, hq_re⟩, hq0⟩, fun n hn ↦ ?_⟩
    rcases n with _ | d
    · exact absurd (dvd_zero m) hn
    · rw [hq_fun, taylorCoeffZero_const_mul, taylorCoeffZero_sub_const_succ,
        taylorCoeffZero_ruscheweyhCombOp_of_forall_ne hm lam gam hg_diff
          (fun k hk ↦ hn ⟨k, hk⟩), mul_zero]
  refine ⟨p, q, hp_symm, hq_symm, fun z _ ↦ ?_, fun w _ ↦ ?_⟩
  · dsimp only [p]; field_simp [h1b_ne]; ring
  · dsimp only [q]; field_simp [h1b_ne]; ring

/-- **Exact expansion of $a_{m+1} a_{3m+1} - a_{2m+1}^2$ (eqs. (2.11)–(2.21))**:
Given $f \in \Xi_{\Sigma_m}(\lambda, \gamma; \beta)$ and $p, q \in \mathcal{P}_m$ satisfying
eqs. (2.7)–(2.8), $q_m = -p_m$ and $a_{m+1} a_{3m+1} - a_{2m+1}^2$ expands as in eq. (2.21). -/
theorem hankelDet_mFold_eq_of_caratheodory_pair {m : ℕ} {lam : ℝ} {gam : ℕ} {beta : ℝ}
    {f p q : ℂ → ℂ} (hf : IsRuscheweyhMFoldBiUnivalent m lam gam beta f)
    (hp_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ruscheweyhCombOp m lam gam f z = (beta : ℂ) + ((1 - beta : ℝ) : ℂ) * p z)
    (hq_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ruscheweyhCombOp m lam gam (Complex.biUnivalentInv f) w =
        (beta : ℂ) + ((1 - beta : ℝ) : ℂ) * q w) :
    Complex.taylorCoeffZero q m = -Complex.taylorCoeffZero p m ∧
    Complex.taylorCoeffZero f (m + 1) * Complex.taylorCoeffZero f (3 * m + 1) -
      Complex.taylorCoeffZero f (2 * m + 1) ^ 2 =
      -(((m + 1 : ℕ) : ℂ) ^ 2 * ((1 - beta : ℝ) : ℂ) ^ 4 /
          (4 * ((gam + 1 : ℕ) : ℂ) ^ 4 * ((m : ℂ) * (lam : ℂ) + 1) ^ 4)) *
        Complex.taylorCoeffZero p m ^ 4 +
      ((m : ℂ) * ((1 - beta : ℝ) : ℂ) ^ 3 /
          (2 * ((gam + 1 : ℕ) : ℂ) ^ 3 * ((gam + 2 : ℕ) : ℂ) *
            ((m : ℂ) * (lam : ℂ) + 1) ^ 2 * (2 * (m : ℂ) * (lam : ℂ) + 1))) *
        Complex.taylorCoeffZero p m ^ 2 *
          (Complex.taylorCoeffZero p (2 * m) - Complex.taylorCoeffZero q (2 * m)) +
      (3 * ((1 - beta : ℝ) : ℂ) ^ 2 /
          (((gam + 1 : ℕ) : ℂ) ^ 2 * ((gam + 2 : ℕ) : ℂ) * ((gam + 3 : ℕ) : ℂ) *
            ((m : ℂ) * (lam : ℂ) + 1) * (3 * (m : ℂ) * (lam : ℂ) + 1))) *
        Complex.taylorCoeffZero p m *
          (Complex.taylorCoeffZero p (3 * m) - Complex.taylorCoeffZero q (3 * m)) -
      (((1 - beta : ℝ) : ℂ) ^ 2 /
          (((gam + 1 : ℕ) : ℂ) ^ 2 * ((gam + 2 : ℕ) : ℂ) ^ 2 *
            (2 * (m : ℂ) * (lam : ℂ) + 1) ^ 2)) *
        (Complex.taylorCoeffZero p (2 * m) - Complex.taylorCoeffZero q (2 * m)) ^ 2 := by
  obtain ⟨hm, hlam, _, hb1, hf_bi, _, _⟩ := hf
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have h1b_ne : ((1 - beta : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hg1_ne : ((gam + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg2_ne : ((gam + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg3_ne : ((gam + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl1_ne : (m : ℂ) * (lam : ℂ) + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.one_re, Complex.zero_re] at hre
    nlinarith
  have hl2_ne : 2 * (m : ℂ) * (lam : ℂ) + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.ofReal_re, Complex.im_ofNat, Complex.natCast_im, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.one_re, Complex.zero_re] at hre
    nlinarith
  have hl3_ne : 3 * (m : ℂ) * (lam : ℂ) + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.ofReal_re, Complex.im_ofNat, Complex.natCast_im, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.one_re, Complex.zero_re] at hre
    nlinarith
  have hf_diff := hf_bi.isMFoldSymmetricAnalytic.isNormalizedAnalytic.differentiableOn
  have hg_diff :=
    hf_bi.biUnivalentInv.isMFoldSymmetricAnalytic.isNormalizedAnalytic.differentiableOn
  have hcoeff_p : ∀ k : ℕ, 1 ≤ k →
      Complex.taylorCoeffZero (ruscheweyhCombOp m lam gam f) (m * k) =
        ((1 - beta : ℝ) : ℂ) * Complex.taylorCoeffZero p (m * k) := fun k hk ↦ by
    have hmk_pos : 0 < m * k := Nat.mul_pos hm hk
    rcases Nat.exists_eq_succ_of_ne_zero hmk_pos.ne' with ⟨d, hd⟩
    rw [Complex.taylorCoeffZero_congr_ball hp_eq (m * k), hd,
      taylorCoeffZero_const_add_succ, taylorCoeffZero_const_mul]
  have hcoeff_q : ∀ k : ℕ, 1 ≤ k →
      Complex.taylorCoeffZero (ruscheweyhCombOp m lam gam (Complex.biUnivalentInv f)) (m * k) =
        ((1 - beta : ℝ) : ℂ) * Complex.taylorCoeffZero q (m * k) := fun k hk ↦ by
    have hmk_pos : 0 < m * k := Nat.mul_pos hm hk
    rcases Nat.exists_eq_succ_of_ne_zero hmk_pos.ne' with ⟨d, hd⟩
    rw [Complex.taylorCoeffZero_congr_ball hq_eq (m * k), hd,
      taylorCoeffZero_const_add_succ, taylorCoeffZero_const_mul]
  have hc1 : ((Nat.choose (gam + 1) 1 : ℕ) : ℂ) = ((gam + 1 : ℕ) : ℂ) := by simp
  have hc2 : ((Nat.choose (gam + 2) 2 : ℕ) : ℂ) =
      ((gam + 1 : ℕ) : ℂ) * ((gam + 2 : ℕ) : ℂ) / 2 := by
    have hnat : Nat.choose (gam + 2) 2 * 2 = (gam + 1) * (gam + 2) := by
      have hc := Nat.choose_succ_right_eq (gam + 2) 1
      rw [show gam + 2 - 1 = gam + 1 by omega, Nat.choose_one_right] at hc
      linarith
    have hcast : ((Nat.choose (gam + 2) 2 * 2 : ℕ) : ℂ) =
        (((gam + 1) * (gam + 2) : ℕ) : ℂ) := by exact_mod_cast hnat
    push_cast at hcast ⊢; linear_combination hcast / 2
  have hc3 : ((Nat.choose (gam + 3) 3 : ℕ) : ℂ) =
      ((gam + 1 : ℕ) : ℂ) * ((gam + 2 : ℕ) : ℂ) * ((gam + 3 : ℕ) : ℂ) / 6 := by
    have h1 := Nat.choose_succ_right_eq (gam + 3) 2
    rw [show gam + 3 - 2 = gam + 1 by omega] at h1
    have h2 : Nat.choose (gam + 3) 2 * 2 = (gam + 2) * (gam + 3) := by
      have hc := Nat.choose_succ_right_eq (gam + 3) 1
      rw [show gam + 3 - 1 = gam + 2 by omega, Nat.choose_one_right] at hc
      linarith
    have hnat : Nat.choose (gam + 3) 3 * 6 = (gam + 1) * (gam + 2) * (gam + 3) := by
      calc Nat.choose (gam + 3) 3 * 6
          = (Nat.choose (gam + 3) 3 * 3) * 2 := by ring
        _ = (Nat.choose (gam + 3) 2 * (gam + 1)) * 2 := by rw [← h1]
        _ = (Nat.choose (gam + 3) 2 * 2) * (gam + 1) := by ring
        _ = ((gam + 2) * (gam + 3)) * (gam + 1) := by rw [h2]
        _ = (gam + 1) * (gam + 2) * (gam + 3) := by ring
    have hcast : ((Nat.choose (gam + 3) 3 * 6 : ℕ) : ℂ) =
        (((gam + 1) * (gam + 2) * (gam + 3) : ℕ) : ℂ) := by exact_mod_cast hnat
    push_cast at hcast ⊢; linear_combination hcast / 6
  have h211 := taylorCoeffZero_ruscheweyhCombOp_mul hm lam gam hf_diff 1
  rw [hcoeff_p 1 le_rfl, mul_one, hc1] at h211
  have h212 := taylorCoeffZero_ruscheweyhCombOp_mul hm lam gam hf_diff 2
  rw [hcoeff_p 2 (by omega), hc2, mul_comm m 2] at h212; push_cast at h212
  have h213 := taylorCoeffZero_ruscheweyhCombOp_mul hm lam gam hf_diff 3
  rw [hcoeff_p 3 (by omega), hc3, mul_comm m 3] at h213; push_cast at h213
  have h214 := taylorCoeffZero_ruscheweyhCombOp_mul hm lam gam hg_diff 1
  rw [hcoeff_q 1 le_rfl, mul_one, hc1, hf_bi.taylorCoeffZero_biUnivalentInv_add_one] at h214
  have h215 := taylorCoeffZero_ruscheweyhCombOp_mul hm lam gam hg_diff 2
  rw [hcoeff_q 2 (by omega), hc2, mul_comm m 2,
    hf_bi.taylorCoeffZero_biUnivalentInv_two_mul_add_one] at h215; push_cast at h215
  have h216 := taylorCoeffZero_ruscheweyhCombOp_mul hm lam gam hg_diff 3
  rw [hcoeff_q 3 (by omega), hc3, mul_comm m 3,
    hf_bi.taylorCoeffZero_biUnivalentInv_three_mul_add_one] at h216; push_cast at h216
  let g₁ : ℂ := ((gam + 1 : ℕ) : ℂ)
  let g₂ : ℂ := ((gam + 2 : ℕ) : ℂ)
  let g₃ : ℂ := ((gam + 3 : ℕ) : ℂ)
  let l₁ : ℂ := (m : ℂ) * (lam : ℂ) + 1
  let l₂ : ℂ := 2 * (m : ℂ) * (lam : ℂ) + 1
  let l₃ : ℂ := 3 * (m : ℂ) * (lam : ℂ) + 1
  let u : ℂ := ((1 - beta : ℝ) : ℂ)
  let m₁ : ℂ := ((m + 1 : ℕ) : ℂ)
  let m₃ : ℂ := ((3 * m + 2 : ℕ) : ℂ)
  have hg1_eq : (gam : ℂ) + 1 = g₁ := by dsimp only [g₁]; push_cast; ring
  have hg2_eq : (gam : ℂ) + 2 = g₂ := by dsimp only [g₂]; push_cast; ring
  have hg3_eq : (gam : ℂ) + 3 = g₃ := by dsimp only [g₃]; push_cast; ring
  have hu_eq : 1 - (beta : ℂ) = u := by dsimp only [u]; push_cast; ring
  have hm1_eq : (m : ℂ) + 1 = m₁ := by dsimp only [m₁]; push_cast; ring
  have hm3_eq : 3 * (m : ℂ) + 2 = m₃ := by dsimp only [m₃]; push_cast; ring
  rw [hg1_eq, hg2_eq, hu_eq] at h212 h215
  rw [hg1_eq, hg2_eq, hg3_eq, hu_eq] at h213 h216
  rw [hm1_eq] at h215 h216
  rw [hm3_eq] at h216
  let a₁ : ℂ := Complex.taylorCoeffZero f (m + 1)
  let a₂ : ℂ := Complex.taylorCoeffZero f (2 * m + 1)
  let a₃ : ℂ := Complex.taylorCoeffZero f (3 * m + 1)
  let p₁ : ℂ := Complex.taylorCoeffZero p m
  let p₂ : ℂ := Complex.taylorCoeffZero p (2 * m)
  let p₃ : ℂ := Complex.taylorCoeffZero p (3 * m)
  let q₁ : ℂ := Complex.taylorCoeffZero q m
  let q₂ : ℂ := Complex.taylorCoeffZero q (2 * m)
  let q₃ : ℂ := Complex.taylorCoeffZero q (3 * m)
  have h212' : u * p₂ = l₂ * (g₁ * g₂ / 2) * a₂ := h212
  have h213' : u * p₃ = l₃ * (g₁ * g₂ * g₃ / 6) * a₃ := h213
  have h215' : u * q₂ = l₂ * (g₁ * g₂ / 2) * (m₁ * a₁ ^ 2 - a₂) := h215
  have h216' : u * q₃ = l₃ * (g₁ * g₂ * g₃ / 6) *
      -(1 / 2 * m₁ * m₃ * a₁ ^ 3 - m₃ * a₁ * a₂ + a₃) := h216
  have h212'' : 2 * u * p₂ = l₂ * g₁ * g₂ * a₂ := by linear_combination 2 * h212'
  have h215'' : 2 * u * q₂ = l₂ * g₁ * g₂ * (m₁ * a₁ ^ 2 - a₂) := by linear_combination 2 * h215'
  have h213'' : 6 * u * p₃ = l₃ * g₁ * g₂ * g₃ * a₃ := by linear_combination 6 * h213'
  have h216'' : 6 * u * q₃ = l₃ * g₁ * g₂ * g₃ *
      -(1 / 2 * m₁ * m₃ * a₁ ^ 3 - m₃ * a₁ * a₂ + a₃) := by
    linear_combination 6 * h216'
  dsimp only [l₂] at h212'' h215''
  dsimp only [l₃] at h213'' h216''
  have hqm : q₁ = -p₁ := by
    apply mul_left_cancel₀ h1b_ne
    linear_combination h214 + h211
  have ha1_mul : g₁ * l₁ * a₁ = u * p₁ := by
    linear_combination -h211
  have ha1 : a₁ = u / (g₁ * l₁) * p₁ := by
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hg1_ne hl1_ne)]
    linear_combination ha1_mul
  have ha2_mul : 2 * g₁ ^ 2 * g₂ * l₁ ^ 2 * l₂ * a₂ =
      m₁ * u ^ 2 * g₂ * l₂ * p₁ ^ 2 + 2 * g₁ * l₁ ^ 2 * u * (p₂ - q₂) := by
    have hd2 : g₁ * g₂ * l₂ * (2 * a₂ - m₁ * a₁ ^ 2) = 2 * u * (p₂ - q₂) := by
      linear_combination h215'' - h212''
    linear_combination g₁ * l₁ ^ 2 * hd2 + g₂ * l₂ * m₁ * (g₁ * l₁ * a₁ + u * p₁) * ha1_mul
  have ha2 : a₂ = m₁ * u ^ 2 / (2 * g₁ ^ 2 * l₁ ^ 2) * p₁ ^ 2 +
      u / (g₁ * g₂ * l₂) * (p₂ - q₂) := by
    have hden : 2 * g₁ ^ 2 * g₂ * l₁ ^ 2 * l₂ ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 hg1_ne)) hg2_ne) (pow_ne_zero 2 hl1_ne)) hl2_ne
    have ht1 : m₁ * u ^ 2 / (2 * g₁ ^ 2 * l₁ ^ 2) * p₁ ^ 2 =
        (m₁ * u ^ 2 * g₂ * l₂ * p₁ ^ 2) / (2 * g₁ ^ 2 * g₂ * l₁ ^ 2 * l₂) := by
      have hd : 2 * g₁ ^ 2 * l₁ ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hg1_ne)) (pow_ne_zero 2 hl1_ne)
      rw [div_mul_eq_mul_div, div_eq_div_iff hd hden]; ring
    have ht2 : u / (g₁ * g₂ * l₂) * (p₂ - q₂) =
        (2 * g₁ * l₁ ^ 2 * u * (p₂ - q₂)) / (2 * g₁ ^ 2 * g₂ * l₁ ^ 2 * l₂) := by
      have hd : g₁ * g₂ * l₂ ≠ 0 := mul_ne_zero (mul_ne_zero hg1_ne hg2_ne) hl2_ne
      rw [div_mul_eq_mul_div, div_eq_div_iff hd hden]; ring
    rw [ht1, ht2, ← add_div, eq_div_iff hden]
    linear_combination ha2_mul
  have ha3_mul : 2 * g₁ ^ 2 * g₂ * g₃ * l₁ * l₂ * l₃ * a₃ =
      m₃ * u ^ 2 * g₃ * l₃ * p₁ * (p₂ - q₂) + 6 * g₁ * l₁ * l₂ * u * (p₃ - q₃) := by
    have hd3 : g₁ * g₂ * g₃ * l₃ * (2 * a₃ + (1 / 2 : ℂ) * m₁ * m₃ * a₁ ^ 3 -
        m₃ * a₁ * a₂) = 6 * u * (p₃ - q₃) := by
      linear_combination h216'' - h213''
    have hc1 : g₁ ^ 3 * l₁ ^ 3 * a₁ ^ 3 = u ^ 3 * p₁ ^ 3 := by
      linear_combination
        (g₁ ^ 2 * l₁ ^ 2 * a₁ ^ 2 + g₁ * l₁ * a₁ * u * p₁ + u ^ 2 * p₁ ^ 2) * ha1_mul
    have hc12 : 2 * g₁ ^ 3 * g₂ * l₁ ^ 3 * l₂ * a₁ * a₂ =
        u * p₁ * (m₁ * u ^ 2 * g₂ * l₂ * p₁ ^ 2 + 2 * g₁ * l₁ ^ 2 * u * (p₂ - q₂)) := by
      linear_combination
        (2 * g₁ ^ 2 * g₂ * l₁ ^ 2 * l₂ * a₂) * ha1_mul + (u * p₁) * ha2_mul
    apply mul_left_cancel₀ (mul_ne_zero hg1_ne (pow_ne_zero 2 hl1_ne))
    have hmul_lhs : g₁ * l₁ ^ 2 * (2 * g₁ ^ 2 * g₂ * g₃ * l₁ * l₂ * l₃ * a₃) =
        2 * g₁ ^ 3 * g₂ * g₃ * l₁ ^ 3 * l₂ * l₃ * a₃ := by ring
    have hmul_rhs : g₁ * l₁ ^ 2 *
        (m₃ * u ^ 2 * g₃ * l₃ * p₁ * (p₂ - q₂) + 6 * g₁ * l₁ * l₂ * u * (p₃ - q₃)) =
        g₁ * g₃ * l₁ ^ 2 * l₃ * m₃ * u ^ 2 * p₁ * (p₂ - q₂) +
          6 * g₁ ^ 2 * l₁ ^ 3 * l₂ * u * (p₃ - q₃) := by ring
    rw [hmul_lhs, hmul_rhs]
    linear_combination
      g₁ ^ 2 * l₁ ^ 3 * l₂ * hd3 - (1 / 2 : ℂ) * g₂ * g₃ * l₂ * l₃ * m₁ * m₃ * hc1 +
        (1 / 2 : ℂ) * g₃ * l₃ * m₃ * hc12
  have ha3 : a₃ = m₃ * u ^ 2 / (2 * g₁ ^ 2 * g₂ * l₁ * l₂) * p₁ * (p₂ - q₂) +
      3 * u / (g₁ * g₂ * g₃ * l₃) * (p₃ - q₃) := by
    have hden1 : 2 * g₁ ^ 2 * g₂ * l₁ * l₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 hg1_ne)) hg2_ne) hl1_ne) hl2_ne
    have hden2 : g₁ * g₂ * g₃ * l₃ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hg1_ne hg2_ne) hg3_ne) hl3_ne
    have hden : 2 * g₁ ^ 2 * g₂ * g₃ * l₁ * l₂ * l₃ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (pow_ne_zero 2 hg1_ne)) hg2_ne) hg3_ne) hl1_ne) hl2_ne) hl3_ne
    have ht1 : m₃ * u ^ 2 / (2 * g₁ ^ 2 * g₂ * l₁ * l₂) * p₁ * (p₂ - q₂) =
        (m₃ * u ^ 2 * g₃ * l₃ * p₁ * (p₂ - q₂)) / (2 * g₁ ^ 2 * g₂ * g₃ * l₁ * l₂ * l₃) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hden1 hden]; ring
    have ht2 : 3 * u / (g₁ * g₂ * g₃ * l₃) * (p₃ - q₃) =
        (6 * g₁ * l₁ * l₂ * u * (p₃ - q₃)) / (2 * g₁ ^ 2 * g₂ * g₃ * l₁ * l₂ * l₃) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hden2 hden]; ring
    rw [ht1, ht2, ← add_div, eq_div_iff hden]
    linear_combination ha3_mul
  refine ⟨hqm, ?_⟩
  have hden_all : 4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (pow_ne_zero 4 hg1_ne)) (pow_ne_zero 2 hg2_ne)) hg3_ne)
      (pow_ne_zero 4 hl1_ne)) (pow_ne_zero 2 hl2_ne)) hl3_ne
  apply mul_left_cancel₀ hden_all
  have hlhs : 4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ * (a₁ * a₃ - a₂ ^ 2) =
      2 * g₁ * g₂ * l₁ ^ 2 * l₂ * (g₁ * l₁ * a₁) * (2 * g₁ ^ 2 * g₂ * g₃ * l₁ * l₂ * l₃ * a₃) -
        g₃ * l₃ * (2 * g₁ ^ 2 * g₂ * l₁ ^ 2 * l₂ * a₂) ^ 2 := by ring
  have hrhs : 4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ *
      (-(m₁ ^ 2 * u ^ 4 / (4 * g₁ ^ 4 * l₁ ^ 4)) * p₁ ^ 4 +
      ((m : ℂ) * u ^ 3 / (2 * g₁ ^ 3 * g₂ * l₁ ^ 2 * l₂)) * p₁ ^ 2 * (p₂ - q₂) +
      (3 * u ^ 2 / (g₁ ^ 2 * g₂ * g₃ * l₁ * l₃)) * p₁ * (p₃ - q₃) -
      (u ^ 2 / (g₁ ^ 2 * g₂ ^ 2 * l₂ ^ 2)) * (p₂ - q₂) ^ 2) =
      -(m₁ ^ 2 * u ^ 4 * g₂ ^ 2 * g₃ * l₂ ^ 2 * l₃) * p₁ ^ 4 +
      2 * (m : ℂ) * u ^ 3 * g₁ * g₂ * g₃ * l₁ ^ 2 * l₂ * l₃ * p₁ ^ 2 * (p₂ - q₂) +
      12 * u ^ 2 * g₁ ^ 2 * g₂ * l₁ ^ 3 * l₂ ^ 2 * p₁ * (p₃ - q₃) -
      4 * u ^ 2 * g₁ ^ 2 * g₃ * l₁ ^ 4 * l₃ * (p₂ - q₂) ^ 2 := by
    have h1 : 4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ *
        (m₁ ^ 2 * u ^ 4 / (4 * g₁ ^ 4 * l₁ ^ 4)) =
        m₁ ^ 2 * u ^ 4 * g₂ ^ 2 * g₃ * l₂ ^ 2 * l₃ := by
      have hd : 4 * g₁ ^ 4 * l₁ ^ 4 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hg1_ne)) (pow_ne_zero 4 hl1_ne)
      rw [← mul_div_assoc, div_eq_iff hd]; ring
    have h2 : 4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ *
        ((m : ℂ) * u ^ 3 / (2 * g₁ ^ 3 * g₂ * l₁ ^ 2 * l₂)) =
        2 * (m : ℂ) * u ^ 3 * g₁ * g₂ * g₃ * l₁ ^ 2 * l₂ * l₃ := by
      have hd : 2 * g₁ ^ 3 * g₂ * l₁ ^ 2 * l₂ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (pow_ne_zero 3 hg1_ne)) hg2_ne) (pow_ne_zero 2 hl1_ne)) hl2_ne
      rw [← mul_div_assoc, div_eq_iff hd]; ring
    have h3 : 4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ *
        (3 * u ^ 2 / (g₁ ^ 2 * g₂ * g₃ * l₁ * l₃)) =
        12 * u ^ 2 * g₁ ^ 2 * g₂ * l₁ ^ 3 * l₂ ^ 2 := by
      have hd : g₁ ^ 2 * g₂ * g₃ * l₁ * l₃ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hg1_ne) hg2_ne)
          hg3_ne) hl1_ne) hl3_ne
      rw [← mul_div_assoc, div_eq_iff hd]; ring
    have h4 : 4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ *
        (u ^ 2 / (g₁ ^ 2 * g₂ ^ 2 * l₂ ^ 2)) =
        4 * u ^ 2 * g₁ ^ 2 * g₃ * l₁ ^ 4 * l₃ := by
      have hd : g₁ ^ 2 * g₂ ^ 2 * l₂ ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hg1_ne) (pow_ne_zero 2 hg2_ne))
          (pow_ne_zero 2 hl2_ne)
      rw [← mul_div_assoc, div_eq_iff hd]; ring
    calc 4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ *
          (-(m₁ ^ 2 * u ^ 4 / (4 * g₁ ^ 4 * l₁ ^ 4)) * p₁ ^ 4 +
          ((m : ℂ) * u ^ 3 / (2 * g₁ ^ 3 * g₂ * l₁ ^ 2 * l₂)) * p₁ ^ 2 * (p₂ - q₂) +
          (3 * u ^ 2 / (g₁ ^ 2 * g₂ * g₃ * l₁ * l₃)) * p₁ * (p₃ - q₃) -
          (u ^ 2 / (g₁ ^ 2 * g₂ ^ 2 * l₂ ^ 2)) * (p₂ - q₂) ^ 2)
        = -(4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ *
              (m₁ ^ 2 * u ^ 4 / (4 * g₁ ^ 4 * l₁ ^ 4))) * p₁ ^ 4 +
          (4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ *
              ((m : ℂ) * u ^ 3 / (2 * g₁ ^ 3 * g₂ * l₁ ^ 2 * l₂))) * p₁ ^ 2 * (p₂ - q₂) +
          (4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ *
              (3 * u ^ 2 / (g₁ ^ 2 * g₂ * g₃ * l₁ * l₃))) * p₁ * (p₃ - q₃) -
          (4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ *
              (u ^ 2 / (g₁ ^ 2 * g₂ ^ 2 * l₂ ^ 2))) * (p₂ - q₂) ^ 2 := by ring
      _ = -(m₁ ^ 2 * u ^ 4 * g₂ ^ 2 * g₃ * l₂ ^ 2 * l₃) * p₁ ^ 4 +
          2 * (m : ℂ) * u ^ 3 * g₁ * g₂ * g₃ * l₁ ^ 2 * l₂ * l₃ * p₁ ^ 2 * (p₂ - q₂) +
          12 * u ^ 2 * g₁ ^ 2 * g₂ * l₁ ^ 3 * l₂ ^ 2 * p₁ * (p₃ - q₃) -
          4 * u ^ 2 * g₁ ^ 2 * g₃ * l₁ ^ 4 * l₃ * (p₂ - q₂) ^ 2 := by rw [h1, h2, h3, h4]
  change 4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ * (a₁ * a₃ - a₂ ^ 2) =
    4 * g₁ ^ 4 * g₂ ^ 2 * g₃ * l₁ ^ 4 * l₂ ^ 2 * l₃ *
      (-(m₁ ^ 2 * u ^ 4 / (4 * g₁ ^ 4 * l₁ ^ 4)) * p₁ ^ 4 +
      ((m : ℂ) * u ^ 3 / (2 * g₁ ^ 3 * g₂ * l₁ ^ 2 * l₂)) * p₁ ^ 2 * (p₂ - q₂) +
      (3 * u ^ 2 / (g₁ ^ 2 * g₂ * g₃ * l₁ * l₃)) * p₁ * (p₃ - q₃) -
      (u ^ 2 / (g₁ ^ 2 * g₂ ^ 2 * l₂ ^ 2)) * (p₂ - q₂) ^ 2)
  rw [hlhs, hrhs, ha1_mul, ha2_mul, ha3_mul]
  dsimp only [m₁, m₃]
  push_cast
  ring

end Subclass

end Papers.arxiv_2304_11695
