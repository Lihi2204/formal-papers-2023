module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Wu, "Simple blow-up solutions of
   singular Liouville equations", arXiv:2305.07264v1, https://arxiv.org/abs/2305.07264v1, DOI:
   https://doi.org/10.1090/proc/16639. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2305_07264.BubbleModeZeroODE
public import Papers.arxiv_2305_07264.FourierGreen

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2305_07264.ModeLBounds
import Papers.arxiv_2305_07264.ModeLODE
import Papers.arxiv_2305_07264.PolarCalculus
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Distributional Linearized PDE for the Planar Fourier-Green Operator

Circle-map Fourier expansion convergence for smooth compactly supported test functions and the
distributional linearized PDE satisfied by `fourierGreenOp α R g` on punctured discs
`ball 0 R \ {0}`, proved under standard Lean axioms.

## Main declarations

* `fourierGreenOp_distributional_pde`: distributional linearized equation
  `∫ Δψ · (fourierGreenOp g) + ∫ ψ · (bubblePotential · fourierGreenOp g) = ∫ ψ · g` on
  `ball 0 R \ {0}` in the non-quantized regime $\alpha > -1$, $\alpha \notin \mathbb{N}$.

## Source correspondence

`main.tex` (`arXiv:2305.07264`) §2: Fourier-series verification
of the distributional linearized equation on punctured discs.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_07264

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions Topology

private lemma circleMap_mem_closedBall {R r : ℝ} (hr : r ∈ Icc 0 R) (θ : ℝ) :
    circleMap 0 r θ ∈ closedBall (0 : ℂ) R := by
  rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg hr.1]; exact hr.2

private lemma continuous_cos_mul (l : ℕ) : Continuous (fun θ : ℝ ↦ Real.cos ((l : ℝ) * θ)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)
private lemma continuous_sin_mul (l : ℕ) : Continuous (fun θ : ℝ ↦ Real.sin ((l : ℝ) * θ)) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

private lemma intervalIntegrable_circleMap_mul {R : ℝ} {g : ℂ → ℝ}
    (hg : ContinuousOn g (closedBall 0 R)) {w : ℝ → ℝ} (hw : Continuous w)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    IntervalIntegrable (fun θ : ℝ ↦ g (circleMap 0 r θ) * w θ) volume 0 (2 * Real.pi) :=
  ((hg.comp (continuous_circleMap 0 r).continuousOn fun θ _ ↦
    circleMap_mem_closedBall hr θ).mul hw.continuousOn).intervalIntegrable

private lemma integral_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (N : ℕ) (hf : ∀ l < N, Integrable (f l) μ) :
    ∫ x, (∑ l ∈ Finset.range N, f l x) ∂μ = ∑ l ∈ Finset.range N, ∫ x, f l x ∂μ := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsum : Integrable (fun x ↦ ∑ l ∈ Finset.range k, f l x) μ := by
      clear ih; induction k with
      | zero => simp
      | succ j ihj =>
        simp_rw [Finset.sum_range_succ]
        exact (ihj fun l hl ↦ hf l (by omega)).add (hf j (by omega))
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hsum (hf k (Nat.lt_succ_self k)), ih fun l hl ↦ hf l (by omega)]

private lemma intervalIntegral_sum_range {f : ℕ → ℝ → ℝ} {a b : ℝ} (N : ℕ)
    (hf : ∀ l < N, IntervalIntegrable (f l) volume a b) :
    ∫ x in a..b, (∑ l ∈ Finset.range N, f l x) = ∑ l ∈ Finset.range N, ∫ x in a..b, f l x := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsum : IntervalIntegrable (fun x ↦ ∑ l ∈ Finset.range k, f l x) volume a b := by
      clear ih; induction k with
      | zero => simp
      | succ j ihj =>
        simp_rw [Finset.sum_range_succ]
        exact (ihj fun l hl ↦ hf l (by omega)).add (hf j (by omega))
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add hsum (hf k (Nat.lt_succ_self k)),
      ih fun l hl ↦ hf l (by omega)]

private lemma finset_Icc_neg_succ (k : ℕ) :
    Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
      insert ((k + 1 : ℕ) : ℤ)
        (insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma fourier_circleMap_uniform_and_pointwise {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {R : ℝ} :
    ∃ C_ψ > 0, ∀ r ∈ Icc 0 R, ∀ θ : ℝ,
      (∀ N : ℕ, |∑ l ∈ Finset.range N, if l = 0 then radProj0 ψ r
        else cosProj ψ l r * Real.cos ((l : ℝ) * θ) +
          sinProj ψ l r * Real.sin ((l : ℝ) * θ)| ≤ C_ψ) ∧
      Tendsto (fun N : ℕ ↦
        ∑ l ∈ Finset.range N, if l = 0 then radProj0 ψ r
          else cosProj ψ l r * Real.cos ((l : ℝ) * θ) +
            sinProj ψ l r * Real.sin ((l : ℝ) * θ)) atTop (𝓝 (ψ (circleMap 0 r θ))) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let D1 : ℂ → ℝ := fun z ↦ fderiv ℝ ψ z (z * Complex.I)
  let D2 : ℂ → ℝ := fun z ↦ fderiv ℝ D1 z (z * Complex.I)
  have hD1_cd : ContDiff ℝ 1 D1 := (hψ.fderiv_right (m := (1 : ℕ∞)) (by simp)).clm_apply
    ((contDiff_id.mul contDiff_const).of_le le_top)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (((hD1_cd.fderiv_right (m := (0 : ℕ∞)) (by simp)).clm_apply
      ((contDiff_id.mul contDiff_const).of_le le_top)).continuous.continuousOn)
  let M : ℝ := max (max M₀ 0) (max M₂ 0) + 1; have hM_pos : 0 < M := by positivity
  have hsum2 : Summable (fun l : ℕ ↦ 1 / (l : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  let C_ψ : ℝ := M + 2 * M * (∑' l : ℕ, 1 / (l : ℝ) ^ 2)
  have hCψ_pos : 0 < C_ψ := add_pos_of_pos_of_nonneg hM_pos
    (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  refine ⟨C_ψ, hCψ_pos, fun r hr θ ↦ ?_⟩
  have hper : Function.Periodic (fun t ↦ ψ (circleMap 0 r t)) (2 * Real.pi) :=
    fun t ↦ congrArg ψ (periodic_circleMap 0 r t)
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨fun z ↦ (hper.lift z : ℂ),
    Complex.continuous_ofReal.comp
      (continuous_quot_lift _ (hψ.continuous.comp (continuous_circleMap 0 r)))⟩
  let fr : ℝ → ℂ := fun t ↦ (ψ (circleMap 0 r t) : ℂ)
  have hfr_cd : ContDiff ℝ 2 fr := (Complex.ofRealCLM.contDiff.of_le le_top).comp
    ((hψ.of_le (by simp)).comp (contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.of_le le_top).mul contDiff_const)))))
  have hiter2 : iteratedDeriv 2 fr = fun t ↦ ((D2 (circleMap 0 r t) : ℝ) : ℂ) := funext fun t ↦ by
    have h1 : ∀ s, HasDerivAt fr ((D1 (circleMap 0 r s) : ℝ) : ℂ) s := fun s ↦
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        ((hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_circleMap 0 r s))
    have h2 : HasDerivAt (fun s ↦ ((D1 (circleMap 0 r s) : ℝ) : ℂ))
        ((D2 (circleMap 0 r t) : ℝ) : ℂ) t := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hD1_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_circleMap 0 r t))
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv fr = fun s ↦ ((D1 (circleMap 0 r s) : ℝ) : ℂ) from funext fun s ↦ (h1 s).deriv,
      h2.deriv]
  have hcf : ∀ n : ℤ, fourierCoeff F n =
      (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ψ (circleMap 0 r t) * Real.cos ((n : ℝ) * t) : ℝ) : ℂ) -
      (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
          ψ (circleMap 0 r t) * Real.sin ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I := fun n ↦ by
    rw [fourierCoeff_eq_intervalIntegral F n 0, zero_add, one_div, Complex.real_smul]
    have hpt : ∀ t : ℝ,
        fourier (-n) (t : AddCircle (2 * Real.pi)) • F (t : AddCircle (2 * Real.pi)) =
        ((ψ (circleMap 0 r t) * Real.cos ((n : ℝ) * t) : ℝ) : ℂ) -
        ((ψ (circleMap 0 r t) * Real.sin ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I := fun t ↦ by
      rw [smul_eq_mul, fourier_coe_apply]
      change Complex.exp (2 * Real.pi * Complex.I * (-n : ℤ) * t / ↑(2 * Real.pi)) *
          (ψ (circleMap 0 r t) : ℂ) = _
      rw [show (2 * Real.pi * Complex.I * (-n : ℤ) * t / ↑(2 * Real.pi) : ℂ) =
          (((-((n : ℝ) * t) : ℝ) : ℂ) * Complex.I) by push_cast; field_simp [hpiC],
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hc_i : IntervalIntegrable (fun t : ℝ ↦
        ((ψ (circleMap 0 r t) * Real.cos ((n : ℝ) * t) : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp ((hψ.continuous.comp (continuous_circleMap 0 r)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hs_i : IntervalIntegrable (fun t : ℝ ↦
        ((ψ (circleMap 0 r t) * Real.sin ((n : ℝ) * t) : ℝ) : ℂ) * Complex.I) volume 0
        (2 * Real.pi) :=
      ((Complex.continuous_ofReal.comp ((hψ.continuous.comp (continuous_circleMap 0 r)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).mul
        continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr fun t _ ↦ hpt t, intervalIntegral.integral_sub hc_i hs_i,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
    push_cast; ring
  have hbd0 : ‖fourierCoeff F 0‖ ≤ M := by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (T := 2 * Real.pi) 0 F 0]
    exact TauCeti.norm_fourierCoeffOn_le (lt_add_of_pos_right 0 Real.two_pi_pos) (g := fr) (M := M)
      (fun t _ ↦ by
        rw [show fr t = (ψ (circleMap 0 r t) : ℂ) from rfl, Complex.norm_real]
        exact ((hM₀ _ (circleMap_mem_closedBall hr t)).trans (le_max_left _ _)).trans
          (le_trans (le_max_left _ _) (by linarith))) 0
  have hbd : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeff F n‖ ≤ M / (n.natAbs : ℝ) ^ 2 := fun n hn ↦ by
    have hid := TauCeti.fourierCoeffOn_iteratedDeriv (T := 2 * Real.pi) hfr_cd
      (fun t ↦ congrArg Complex.ofReal (hper t)) 0 n le_rfl
    have hnb := TauCeti.norm_fourierCoeffOn_le (lt_add_of_pos_right 0 Real.two_pi_pos)
      (g := iteratedDeriv 2 fr) (M := M) (fun t _ ↦ by
        rw [hiter2, Complex.norm_real]
        exact ((hM₂ _ (circleMap_mem_closedBall hr t)).trans (le_max_left _ _)).trans
          (le_trans (le_max_right _ _) (by linarith))) n
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (T := 2 * Real.pi) 0 F n]
    change ‖fourierCoeffOn _ fr n‖ ≤ M / (n.natAbs : ℝ) ^ 2
    rw [hid, norm_mul, norm_pow,
      show ‖(2 * Real.pi * Complex.I * (n : ℂ) / ↑(2 * Real.pi) : ℂ)‖ = (n.natAbs : ℝ) from by
        rw [show (2 * Real.pi * Complex.I * (n : ℂ) / ↑(2 * Real.pi) : ℂ) =
            Complex.I * (n : ℂ) by push_cast; field_simp [hpiC],
          norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, ← Int.cast_abs,
          ← Int.natCast_natAbs, Int.cast_natCast]] at hnb
    exact (le_div_iff₀' (sq_pos_of_pos (Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn))))).mpr hnb
  have hf_e : ∀ m : ℤ, fourier m (θ : AddCircle (2 * Real.pi)) =
      (Real.cos ((m : ℝ) * θ) : ℂ) + (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I := fun m ↦ by
    rw [fourier_coe_apply,
      show (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ) / ↑(2 * Real.pi) : ℂ) =
        (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; field_simp [hpiC],
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hpair : ∀ l : ℕ,
      (fourierCoeff F (l : ℤ) • fourier (l : ℤ) (θ : AddCircle (2 * Real.pi))).re +
      (fourierCoeff F (-(l : ℤ)) • fourier (-(l : ℤ)) (θ : AddCircle (2 * Real.pi))).re =
      cosProj ψ l r * Real.cos ((l : ℝ) * θ) + sinProj ψ l r * Real.sin ((l : ℝ) * θ) := fun l ↦ by
    rw [smul_eq_mul, smul_eq_mul, hcf (l : ℤ), hcf (-(l : ℤ)), hf_e (l : ℤ), hf_e (-(l : ℤ)),
      cosProj_def, sinProj_def]
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, Real.sin_neg, mul_neg,
      intervalIntegral.integral_neg, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]; ring
  have hsum_eq : ∀ N : ℕ, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (fourierCoeff F n • fourier n (θ : AddCircle (2 * Real.pi))).re =
      ∑ l ∈ Finset.range (N + 1), if l = 0 then radProj0 ψ r
        else cosProj ψ l r * Real.cos ((l : ℝ) * θ) + sinProj ψ l r * Real.sin ((l : ℝ) * θ) := by
    intro N; induction N with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, smul_eq_mul,
        hcf 0, fourier_zero, mul_one, radProj0_def]; simp [Real.cos_zero, Real.sin_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, finset_Icc_neg_succ,
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [← hpair (k + 1)]; ring
  refine ⟨fun N ↦ ?_, ?_⟩
  · rcases N with _ | k
    · simp [hCψ_pos.le]
    · rw [← hsum_eq k]
      have hterm_re : ∀ n : ℤ,
          |(fourierCoeff F n • fourier n (θ : AddCircle (2 * Real.pi))).re| ≤
            ‖fourierCoeff F n‖ := fun n ↦ (Complex.abs_re_le_norm _).trans (by
          rw [smul_eq_mul, norm_mul, fourier_coe_apply,
            show (2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ) / ↑(2 * Real.pi) : ℂ) =
              (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; field_simp [hpiC],
            Complex.norm_exp_ofReal_mul_I, mul_one])
      have hstep : ∀ m : ℕ, ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), ‖fourierCoeff F n‖ ≤
          M + ∑ l ∈ Finset.range (m + 1), 2 * M * (1 / (l : ℝ) ^ 2) := fun m ↦ by
        induction m with
        | zero => simp [hbd0]
        | succ j ih =>
          rw [finset_Icc_neg_succ, Finset.sum_insert (by simp; omega),
            Finset.sum_insert (by simp), Finset.sum_range_succ]
          have hp := hbd ((j + 1 : ℕ) : ℤ) (by positivity)
          have hm := hbd (-((j + 1 : ℕ) : ℤ)) (by omega)
          simp only [Int.natAbs_natCast, Int.natAbs_neg] at hp hm
          linarith [show 2 * M * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) =
            M / ((j + 1 : ℕ) : ℝ) ^ 2 + M / ((j + 1 : ℕ) : ℝ) ^ 2 by ring]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ ↦ hterm_re n).trans
        ((hstep k).trans (by
          dsimp only [C_ψ]; gcongr; rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hsum2.sum_le_tsum (Finset.range (k + 1))
            fun _ _ ↦ by positivity) (by positivity))))
  · have hnat : Summable (fun k : ℕ ↦ M / (k : ℝ) ^ 2) := (hsum2.mul_left M).congr fun _ ↦ by ring
    have hg_Z : Summable (fun n : ℤ ↦ M / (n.natAbs : ℝ) ^ 2) :=
      summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hnat, by simpa using hnat⟩
    have hhas := has_pointwise_sum_fourier_series_of_summable (f := F)
      (Summable.of_norm_bounded_eventually hg_Z (by
        filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn; exact hbd n hn))
      (θ : AddCircle (2 * Real.pi))
    have hcof : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro s
      refine ⟨s.sup Int.natAbs, fun N hN x hx ↦ Finset.mem_Icc.mpr ?_⟩
      have hle : (x.natAbs : ℤ) ≤ N := Int.ofNat_le.mpr ((Finset.le_sup hx).trans hN)
      exact ⟨by linarith [neg_abs_le x, Int.natCast_natAbs x],
        by linarith [le_abs_self x, Int.natCast_natAbs x]⟩
    have hsym : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (fourierCoeff F n • fourier n (θ : AddCircle (2 * Real.pi))).re) atTop
        (𝓝 (ψ (circleMap 0 r θ))) := by
      refine ((Complex.continuous_re.tendsto _).comp (hhas.comp hcof)).congr fun N ↦ ?_
      change (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        fourierCoeff F n • fourier n (θ : AddCircle (2 * Real.pi))).re = _
      exact map_sum Complex.reAddGroupHom _ _
    rw [← tendsto_add_atTop_iff_nat 1]; exact hsym.congr hsum_eq

private lemma annulus_integral_eq_zero_two_pi {f : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ContinuousOn f {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b})
    (hsupp : Function.support f ⊆ {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b}) :
    ∫ y : ℂ, f y = ∫ r in a..b, r * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 r θ) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
        by by_contra hne; exact hy (hsupp (Function.mem_support.mpr hne)),
    TauCeti.integral_annulus_eq_integral_circleMap (f := f) ha hab hf]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hper : Function.Periodic (fun θ : ℝ ↦ f (circleMap 0 r θ)) (2 * Real.pi) :=
    fun θ ↦ congrArg f (periodic_circleMap 0 r θ)
  rw [smul_eq_mul, show ∫ θ in -Real.pi..Real.pi, f (circleMap 0 r θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 r θ) from by
    simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
      hper.intervalIntegral_add_eq (-Real.pi) 0]

private lemma circleMap_proj_linear_comb {R : ℝ} {g : ℂ → ℝ} (hg : ContinuousOn g (closedBall 0 R))
    {r : ℝ} (hr : r ∈ Icc 0 R) (a b : ℝ) (l : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (a * Real.cos ((l : ℝ) * θ) + b * Real.sin ((l : ℝ) * θ)) * g (circleMap 0 r θ) =
      a * (∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) * Real.cos ((l : ℝ) * θ)) +
      b * (∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) * Real.sin ((l : ℝ) * θ)) := by
  rw [show (fun θ ↦ (a * Real.cos ((l : ℝ) * θ) + b * Real.sin ((l : ℝ) * θ)) *
        g (circleMap 0 r θ)) = fun θ ↦ a * (g (circleMap 0 r θ) * Real.cos ((l : ℝ) * θ)) +
        b * (g (circleMap 0 r θ) * Real.sin ((l : ℝ) * θ)) by funext θ; ring,
    intervalIntegral.integral_add
      ((intervalIntegrable_circleMap_mul hg (continuous_cos_mul l) hr).const_mul a)
      ((intervalIntegrable_circleMap_mul hg (continuous_sin_mul l) hr).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Distributional PDE for `fourierGreenOp α R g` on the punctured ball `ball 0 R \ {0}`:
`∫ Δψ · (fourierGreenOp g) + ∫ ψ · (bubblePotential · fourierGreenOp g) = ∫ ψ · g`. -/
theorem fourierGreenOp_distributional_pde {α R M : ℝ} (hα : -1 < α)
    (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ)) (hR : 0 < R) (hM : 0 ≤ M) {g : ℂ → ℝ}
    (hg : ContinuousOn g (closedBall 0 R))
    (hg_bd : ∀ y ∈ closedBall (0 : ℂ) R, |g y| ≤ M * rhsWeight α ‖y‖)
    (ψ : 𝓓(⟨ball (0 : ℂ) R \ {0}, isOpen_ball.sdiff isClosed_singleton⟩, ℝ)) :
    (∫ y : ℂ, Laplacian.laplacian (ψ : ℂ → ℝ) y * fourierGreenOp α R g y) +
      (∫ y : ℂ, (ψ : ℂ → ℝ) y * (bubblePotential α ‖y‖ * fourierGreenOp α R g y)) =
      ∫ y : ℂ, (ψ : ℂ → ℝ) y * g y := by
  let U₀ : Opens ℂ := ⟨ball (0 : ℂ) R \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  let w : ℂ → ℝ := fourierGreenOp α R g
  let S : ℕ → ℂ → ℝ := fun N y ↦ ∑ l ∈ Finset.range N, modeGreenTerm α R g l y
  let gMode : ℕ → ℂ → ℝ := fun l y ↦ if l = 0 then radProj0 g ‖y‖
    else cosProj g l ‖y‖ * cosMode l y + sinProj g l ‖y‖ * sinMode l y
  let ψMode : ℕ → ℝ → ℝ → ℝ := fun l r θ ↦ if l = 0 then radProj0 (ψ : ℂ → ℝ) r
    else cosProj (ψ : ℂ → ℝ) l r * Real.cos ((l : ℝ) * θ) +
      sinProj (ψ : ℂ → ℝ) l r * Real.sin ((l : ℝ) * θ)
  obtain ⟨_, _, hFG⟩ := exists_fourierGreenOp_bound hα hα_nat
  obtain ⟨hunif, hw_cont, _, _⟩ := hFG R hR M hM g hg hg_bd
  by_cases hK : (tsupport (ψ : ℂ → ℝ)).Nonempty
  · have hK_cpt := ψ.hasCompactSupport; have hK_sub : tsupport (ψ : ℂ → ℝ) ⊆ U₀ := ψ.tsupport_subset
    obtain ⟨z_min, hz_min_mem, hz_min⟩ := hK_cpt.exists_isMinOn hK continuous_norm.continuousOn
    obtain ⟨z_max, hz_max_mem, hz_max⟩ := hK_cpt.exists_isMaxOn hK continuous_norm.continuousOn
    set a : ℝ := ‖z_min‖; set b : ℝ := ‖z_max‖
    have ha_pos : 0 < a := norm_pos_iff.mpr (hK_sub hz_min_mem).2
    have hab : a ≤ b := hz_min hz_max_mem
    have hb_lt : b < R := mem_ball_zero_iff.mp (hK_sub hz_max_mem).1
    let A : Set ℂ := {z : ℂ | a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b}
    have hK_A : tsupport (ψ : ℂ → ℝ) ⊆ A := fun z hz ↦ by
      simpa only [A, mem_ofPred_eq, sub_zero] using ⟨hz_min hz, hz_max hz⟩
    have hA_U₀ : A ⊆ ball (0 : ℂ) R \ {0} := fun z hz ↦ by
      simp only [A, mem_ofPred_eq, sub_zero] at hz
      exact ⟨mem_ball_zero_iff.mpr (hz.2.trans_lt hb_lt), norm_pos_iff.mp (ha_pos.trans_le hz.1)⟩
    have hA_cb : A ⊆ closedBall (0 : ℂ) R := hA_U₀.trans (sdiff_subset.trans ball_subset_closedBall)
    have hsub_ab : Icc a b ⊆ Icc 0 R := fun t ht ↦ ⟨ha_pos.le.trans ht.1, ht.2.trans hb_lt.le⟩
    have hV_cont := continuousOn_bubblePotential_punctured (R := R) hα
    have hm_cont := modeGreenTerm_continuousOn hα hα_nat hR hM hg hg_bd
    have hint_K : ∀ {F : ℂ → ℝ}, ContinuousOn F (tsupport (ψ : ℂ → ℝ)) →
        Function.support F ⊆ tsupport (ψ : ℂ → ℝ) → Integrable F volume := fun hFc hFs ↦
      (integrableOn_iff_integrable_of_support_subset hFs).mp (hFc.integrableOn_compact hK_cpt)
    have hterm_pde : ∀ l : ℕ,
        (∫ y : ℂ, Laplacian.laplacian (ψ : ℂ → ℝ) y * modeGreenTerm α R g l y) +
        (∫ y : ℂ, (ψ : ℂ → ℝ) y * (bubblePotential α ‖y‖ * modeGreenTerm α R g l y)) =
        ∫ r in a..b, r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψMode l r θ * g (circleMap 0 r θ) := by
      intro l
      have hw_cd : ContDiffOn ℝ 2 (modeGreenTerm α R g l) U₀ ∧
          ∀ y ∈ ball (0 : ℂ) R \ {0}, Laplacian.laplacian (modeGreenTerm α R g l) y +
            bubblePotential α ‖y‖ * modeGreenTerm α R g l y = gMode l y := by
        by_cases hl : l = 0
        · subst hl
          rw [show modeGreenTerm α R g 0 = fun y : ℂ ↦ modeZeroGreen α (radProj0 g) ‖y‖ from
            funext fun y ↦ by simp [modeGreenTerm_def]]
          have hpt : ∀ y ∈ ball (0 : ℂ) R \ {0},
              ContDiffAt ℝ 2 (fun y : ℂ ↦ modeZeroGreen α (radProj0 g) ‖y‖) y ∧
              Laplacian.laplacian (fun y : ℂ ↦ modeZeroGreen α (radProj0 g) ‖y‖) y +
                bubblePotential α ‖y‖ * modeZeroGreen α (radProj0 g) ‖y‖ = radProj0 g ‖y‖ := by
            intro y hy
            have hode := modeZeroGreen_ode hα (radProj0_continuousOn hg)
              ⟨norm_pos_iff.mpr hy.2, mem_ball_zero_iff.mp hy.1⟩
            have hlap := laplacian_radial_of_contDiffAt hode.1 hy.2
            exact ⟨hlap.1, by rw [hlap.2]; exact hode.2⟩
          exact ⟨U₀.isOpen.contDiffOn_iff.mpr fun y hy ↦ (hpt y hy).1,
            fun y hy ↦ by simp only [gMode, ↓reduceIte]; exact (hpt y hy).2⟩
        · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl
          let fc : ℂ → ℝ := fun z ↦ modeLGreen α l R (cosProj g l) ‖z‖ * cosMode l z
          let fs : ℂ → ℝ := fun z ↦ modeLGreen α l R (sinProj g l) ‖z‖ * sinMode l z
          rw [show modeGreenTerm α R g l = fc + fs from funext fun y ↦ by
            simp [modeGreenTerm_def, hl, fc, fs]]
          have hpt : ∀ y ∈ ball (0 : ℂ) R \ {0}, ContDiffAt ℝ 2 (fc + fs) y ∧
              Laplacian.laplacian (fc + fs) y + bubblePotential α ‖y‖ * (fc + fs) y =
              cosProj g l ‖y‖ * cosMode l y + sinProj g l ‖y‖ * sinMode l y := fun y hy ↦ by
            have hyr : ‖y‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hy.2, mem_ball_zero_iff.mp hy.1⟩
            have hc_ode := modeLGreen_ode hα hα_nat hl1 (cosProj_continuousOn hg l)
              (fun t ht ↦ by simpa only [rhsWeight_def] using abs_cosProj_le hg_bd l ht) hyr
            have hs_ode := modeLGreen_ode hα hα_nat hl1 (sinProj_continuousOn hg l)
              (fun t ht ↦ by simpa only [rhsWeight_def] using abs_sinProj_le hg_bd l ht) hyr
            have hlc := laplacian_radial_cosMode l hc_ode.1 hy.2
            have hls := laplacian_radial_sinMode l hs_ode.1 hy.2
            refine ⟨hlc.1.add hls.1, ?_⟩
            rw [hlc.1.laplacian_add hls.1, hlc.2, hls.2, Pi.add_apply,
              bubblePotential_def, radialBubble_def]
            dsimp only [fc, fs]
            linear_combination cosMode l y * hc_ode.2 + sinMode l y * hs_ode.2
          exact ⟨U₀.isOpen.contDiffOn_iff.mpr fun y hy ↦ (hpt y hy).1,
            fun y hy ↦ by simp only [gMode, hl, ↓reduceIte]; exact (hpt y hy).2⟩
      have hgc : ContinuousOn (gMode l) A := by
        have hmn : MapsTo (fun y : ℂ ↦ ‖y‖) A (Icc 0 R) := fun y hy ↦
          ⟨norm_nonneg y, mem_closedBall_zero_iff.mp (hA_cb hy)⟩
        by_cases hl : l = 0
        · subst hl; exact ((radProj0_continuousOn hg).comp continuous_norm.continuousOn hmn).congr
            fun _ _ ↦ by simp [gMode]
        · exact ((((cosProj_continuousOn hg l).comp continuous_norm.continuousOn hmn).mul
            ((contDiffOn_cosMode l).continuousOn.mono fun y hy ↦ (hA_U₀ hy).2)).add
            (((sinProj_continuousOn hg l).comp continuous_norm.continuousOn hmn).mul
            ((contDiffOn_sinMode l).continuousOn.mono fun y hy ↦ (hA_U₀ hy).2))).congr
            fun _ _ ↦ by simp [gMode, hl]
      have hstep1 : (∫ y : ℂ, Laplacian.laplacian (ψ : ℂ → ℝ) y * modeGreenTerm α R g l y) +
          (∫ y : ℂ, (ψ : ℂ → ℝ) y * (bubblePotential α ‖y‖ * modeGreenTerm α R g l y)) =
          ∫ y : ℂ, (ψ : ℂ → ℝ) y * gMode l y := by
        rw [integral_laplacian_mul_eq_integral_mul_laplacian U₀ hw_cd.1 ψ, ← integral_add
          (hint_K (show ContinuousOn (fun y ↦ (ψ : ℂ → ℝ) y *
              Laplacian.laplacian (modeGreenTerm α R g l) y) _ from
            ψ.continuous.continuousOn.mul ((hw_cd.1.continuousOn_laplacian U₀.isOpen).mono hK_sub))
            fun y hy ↦ subset_tsupport _ (left_ne_zero_of_mul (Function.mem_support.mp hy)))
          (hint_K (show ContinuousOn (fun y ↦ (ψ : ℂ → ℝ) y *
              (bubblePotential α ‖y‖ * modeGreenTerm α R g l y)) _ from
            ψ.continuous.continuousOn.mul ((hV_cont.mul hw_cd.1.continuousOn).mono hK_sub))
            fun y hy ↦ subset_tsupport _ (left_ne_zero_of_mul (Function.mem_support.mp hy)))]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ ball (0 : ℂ) R \ {0}
        · linear_combination (ψ : ℂ → ℝ) y * hw_cd.2 y hy
        · simp [ψ.zero_on_compl hy]
      rw [hstep1, annulus_integral_eq_zero_two_pi (f := fun y ↦ (ψ : ℂ → ℝ) y * gMode l y)
        ha_pos.le hab (ψ.continuous.continuousOn.mul hgc)
        fun y hy ↦ hK_A (subset_tsupport _ (left_ne_zero_of_mul (Function.mem_support.mp hy)))]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hab] at hr
      have hr_pos : 0 < r := ha_pos.trans_le hr.1; have hr_cb : r ∈ Icc 0 R := hsub_ab hr
      congr 1; by_cases hl : l = 0
      · subst hl
        simp only [gMode, ψMode, ↓reduceIte, norm_circleMap_zero, abs_of_pos hr_pos,
          intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, radProj0_def]
        ring
      · simp only [gMode, ψMode, hl, ↓reduceIte, norm_circleMap_zero, abs_of_pos hr_pos,
          cosMode_circleMap l hr_pos, sinMode_circleMap l hr_pos]
        rw [circleMap_proj_linear_comb hg hr_cb
            (cosProj (ψ : ℂ → ℝ) l r) (sinProj (ψ : ℂ → ℝ) l r) l,
          show (fun θ ↦ (ψ : ℂ → ℝ) (circleMap 0 r θ) *
            (cosProj g l r * Real.cos ((l : ℝ) * θ) + sinProj g l r * Real.sin ((l : ℝ) * θ))) =
            fun θ ↦ (cosProj g l r * Real.cos ((l : ℝ) * θ) +
              sinProj g l r * Real.sin ((l : ℝ) * θ)) * (ψ : ℂ → ℝ) (circleMap 0 r θ) by
            funext θ; ring,
          circleMap_proj_linear_comb ψ.continuous.continuousOn hr_cb
            (cosProj g l r) (sinProj g l r) l,
          cosProj_def, cosProj_def, sinProj_def, sinProj_def]; ring
    have hψ_cd2 : ContDiff ℝ 2 (ψ : ℂ → ℝ) := ψ.contDiff.of_le (by simp)
    have hlim_int : ∀ {F : ℂ → ℝ}, ContinuousOn F (ball 0 R \ {0}) →
        (∀ y ∉ tsupport (ψ : ℂ → ℝ), F y = 0) →
        Tendsto (fun N ↦ ∫ y : ℂ, F y * S N y) atTop (𝓝 (∫ y : ℂ, F y * w y)) := by
      intro F hFc hF0
      obtain ⟨B_F, hBF⟩ := hK_cpt.exists_bound_of_continuousOn (hFc.mono hK_sub)
      rw [Metric.tendsto_nhds]; intro ε hε
      let V_K : ℝ := (volume : Measure ℂ).real (tsupport (ψ : ℂ → ℝ))
      have hVK : 0 ≤ V_K := measureReal_nonneg
      let η : ℝ := ε / (max B_F 0 * V_K + 1); have hη : 0 < η := div_pos hε (by positivity)
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif η hη] with N hN
      have hsupp : ∀ {q : ℂ → ℝ}, Function.support (fun y ↦ F y * q y) ⊆ tsupport (ψ : ℂ → ℝ) :=
        fun {q} y hy ↦ by by_contra hnot; exact Function.mem_support.mp hy (by simp [hF0 y hnot])
      rw [Real.dist_eq, ← integral_sub
        (hint_K (show ContinuousOn (fun y ↦ F y * S N y) _ from (hFc.mono hK_sub).mul
          ((continuousOn_finsetSum _ fun l _ ↦ hm_cont l).mono (hK_A.trans hA_cb))) hsupp)
        (hint_K (show ContinuousOn (fun y ↦ F y * w y) _ from
          (hFc.mono hK_sub).mul (hw_cont.mono (hK_A.trans hA_cb))) hsupp)]
      let bnd : ℂ → ℝ := (tsupport (ψ : ℂ → ℝ)).indicator fun _ ↦ max B_F 0 * η
      have hbnd_int : Integrable bnd volume := (integrableOn_const
        hK_cpt.measure_lt_top.ne).integrable_indicator (isClosed_tsupport _).measurableSet
      calc |∫ y : ℂ, (F y * S N y - F y * w y)|
          = ‖∫ y : ℂ, (F y * S N y - F y * w y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y : ℂ, bnd y := norm_integral_le_of_norm_le hbnd_int (ae_of_all _ fun y ↦ by
            by_cases hy : y ∈ tsupport (ψ : ℂ → ℝ)
            · dsimp only [bnd]; rw [Set.indicator_of_mem hy, ← mul_sub, norm_mul]
              exact mul_le_mul ((hBF y hy).trans (le_max_left _ _))
                (by rw [← dist_eq_norm, dist_comm]; exact (hN y (hA_cb (hK_A hy))).le)
                (norm_nonneg _) (le_max_right _ _)
            · dsimp only [bnd]; rw [Set.indicator_of_notMem hy, hF0 y hy]; simp)
        _ = max B_F 0 * V_K * η := by
            rw [integral_indicator_const _ (isClosed_tsupport _).measurableSet, smul_eq_mul]
            dsimp only [V_K]; ring
        _ < (max B_F 0 * V_K + 1) * η := mul_lt_mul_of_pos_right (lt_add_one _) hη
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hL_lim1 := hlim_int hψ_cd2.continuous_laplacian.continuousOn fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (TauCeti.tsupport_laplacian_subset _ h)
    have hL_lim2 := hlim_int (F := fun y ↦ (ψ : ℂ → ℝ) y * bubblePotential α ‖y‖)
      (ψ.continuous.continuousOn.mul hV_cont) fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport hy]
    have hLHS_lim := hL_lim1.add (by simpa only [mul_assoc] using hL_lim2)
    have hψm_cont_r : ∀ l : ℕ, ContinuousOn (fun r : ℝ ↦
        r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψMode l r θ * g (circleMap 0 r θ)) (Icc a b) := by
      intro l; refine continuousOn_id.mul ?_; by_cases hl : l = 0
      · subst hl
        exact (((radProj0_continuousOn ψ.continuous.continuousOn).mul
          (continuousOn_circleMap_integral_mul hg (w := fun _ ↦ (1 : ℝ)) continuous_const)).mono
          hsub_ab).congr fun r _ ↦ by
            simp only [ψMode, ↓reduceIte, intervalIntegral.integral_const_mul,
              Pi.mul_apply, mul_one]
      · exact ((((cosProj_continuousOn ψ.continuous.continuousOn l).mul
          (continuousOn_circleMap_integral_mul hg (continuous_cos_mul l))).add
          ((sinProj_continuousOn ψ.continuous.continuousOn l).mul
          (continuousOn_circleMap_integral_mul hg (continuous_sin_mul l)))).mono hsub_ab).congr
          fun r hr ↦ by
            simpa only [ψMode, hl, ↓reduceIte, Pi.mul_apply, Pi.add_apply] using
              circleMap_proj_linear_comb hg (hsub_ab hr)
                (cosProj (ψ : ℂ → ℝ) l r) (sinProj (ψ : ℂ → ℝ) l r) l
    have hψm_int_θ : ∀ l : ℕ, ∀ r ∈ Icc 0 R,
        IntervalIntegrable (fun θ ↦ ψMode l r θ * g (circleMap 0 r θ)) volume 0 (2 * Real.pi) := by
      intro l r hr_cb; by_cases hl : l = 0
      · subst hl
        exact ((intervalIntegrable_circleMap_mul hg (w := fun _ ↦ (1 : ℝ)) continuous_const
          hr_cb).const_mul (radProj0 (ψ : ℂ → ℝ) r)).congr fun _ _ ↦ by simp [ψMode]
      · exact (((intervalIntegrable_circleMap_mul hg (continuous_cos_mul l) hr_cb).const_mul
            (cosProj (ψ : ℂ → ℝ) l r)).add
          ((intervalIntegrable_circleMap_mul hg (continuous_sin_mul l) hr_cb).const_mul
            (sinProj (ψ : ℂ → ℝ) l r))).congr fun _ _ ↦ by simp [ψMode, hl]; ring
    have hL_sum : ∀ {F : ℂ → ℝ}, ContinuousOn F (tsupport (ψ : ℂ → ℝ)) →
        (∀ y, F y ≠ 0 → y ∈ tsupport (ψ : ℂ → ℝ)) → ∀ N : ℕ,
        ∫ y : ℂ, F y * S N y = ∑ l ∈ Finset.range N, ∫ y : ℂ, F y * modeGreenTerm α R g l y :=
      fun {F} hFc hFs N ↦ by
        rw [← integral_sum_range N fun l _ ↦ hint_K
          (show ContinuousOn (fun y ↦ F y * modeGreenTerm α R g l y) _ from
            hFc.mul ((hm_cont l).mono (hK_A.trans hA_cb)))
          fun y hy ↦ hFs y (left_ne_zero_of_mul (Function.mem_support.mp hy))]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [S]; rw [Finset.mul_sum])
    have hsum_eq : ∀ N : ℕ,
        (∫ y : ℂ, Laplacian.laplacian (ψ : ℂ → ℝ) y * S N y) +
        (∫ y : ℂ, (ψ : ℂ → ℝ) y * (bubblePotential α ‖y‖ * S N y)) =
        ∫ r in a..b, r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∑ l ∈ Finset.range N, ψMode l r θ) * g (circleMap 0 r θ) := fun N ↦ by
      have hL1 := hL_sum hψ_cd2.continuous_laplacian.continuousOn
        (fun y hy ↦ TauCeti.tsupport_laplacian_subset _ (subset_tsupport _ hy)) N
      have hL2 := hL_sum (F := fun y ↦ (ψ : ℂ → ℝ) y * bubblePotential α ‖y‖)
        (ψ.continuous.continuousOn.mul (hV_cont.mono hK_sub))
        (fun y hy ↦ subset_tsupport _ (left_ne_zero_of_mul hy)) N
      simp only [mul_assoc] at hL2
      rw [hL1, hL2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun l _ ↦ hterm_pde l,
        ← intervalIntegral_sum_range N fun l _ ↦ (hψm_cont_r l).intervalIntegrable_of_Icc hab]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hab] at hr
      rw [← Finset.mul_sum, ← intervalIntegral_sum_range N fun l _ ↦ hψm_int_θ l r (hsub_ab hr)]
      exact congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ (Finset.sum_mul _ _ _).symm)
    obtain ⟨C_ψ, hCψ, hψN⟩ := fourier_circleMap_uniform_and_pointwise (R := R) ψ.contDiff
    obtain ⟨M_g, hMg⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg
    have hRHS_lim : Tendsto (fun N : ℕ ↦
        ∫ r in a..b, r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∑ l ∈ Finset.range N, ψMode l r θ) * g (circleMap 0 r θ))
        atTop (𝓝 (∫ y : ℂ, (ψ : ℂ → ℝ) y * g y)) := by
      rw [annulus_integral_eq_zero_two_pi (f := fun y ↦ (ψ : ℂ → ℝ) y * g y) ha_pos.le hab
        (ψ.continuous.continuousOn.mul (hg.mono hA_cb))
        fun y hy ↦ hK_A (subset_tsupport _ (left_ne_zero_of_mul (Function.mem_support.mp hy)))]
      simp_rw [intervalIntegral.integral_of_le hab]
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ b * (2 * Real.pi * (C_ψ * max M_g 0))) (fun N ↦ ?_)
        (integrableOn_const (measure_Ioc_lt_top (a := a) (b := b)).ne) (fun N ↦ ?_) ?_
      · exact (((continuousOn_finsetSum (Finset.range N) fun l _ ↦ hψm_cont_r l).congr
          fun r hr ↦ by
            rw [← Finset.mul_sum, ← intervalIntegral_sum_range N fun l _ ↦
              hψm_int_θ l r (hsub_ab hr)]
            exact congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ Finset.sum_mul _ _ _)
          ).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr_cb : r ∈ Icc 0 R := hsub_ab ⟨hr.1.le, hr.2⟩
        rw [norm_mul, Real.norm_of_nonneg (ha_pos.trans hr.1).le]
        refine mul_le_mul hr.2 ?_ (norm_nonneg _) (ha_pos.le.trans hab)
        have hbd_θ : ∀ θ ∈ uIoc (0 : ℝ) (2 * Real.pi),
            ‖(∑ l ∈ Finset.range N, ψMode l r θ) * g (circleMap 0 r θ)‖ ≤ C_ψ * max M_g 0 :=
          fun θ _ ↦ by
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul ((hψN r hr_cb θ).1 N)
              ((hMg _ (circleMap_mem_closedBall hr_cb θ)).trans (le_max_left _ _))
              (norm_nonneg _) hCψ.le
        simpa only [sub_zero, abs_of_pos Real.two_pi_pos, mul_comm (C_ψ * max M_g 0)] using
          intervalIntegral.norm_integral_le_of_norm_le_const hbd_θ
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr_cb : r ∈ Icc 0 R := hsub_ab ⟨hr.1.le, hr.2⟩
        refine tendsto_const_nhds.mul ?_
        simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_ψ * max M_g 0) (fun N ↦ ?_)
          (integrableOn_const (measure_Ioc_lt_top (a := (0 : ℝ)) (b := 2 * Real.pi)).ne)
          (fun N ↦ ?_) ?_
        · have hψN_c : Continuous (fun θ ↦ ∑ l ∈ Finset.range N, ψMode l r θ) :=
            continuous_finsetSum _ fun l _ ↦ by
              by_cases hl : l = 0
              · subst hl; simp only [ψMode, ↓reduceIte]; exact continuous_const
              · simp only [ψMode, hl, ↓reduceIte]
                exact (continuous_const.mul (continuous_cos_mul l)).add
                  (continuous_const.mul (continuous_sin_mul l))
          exact (hψN_c.continuousOn.mul (hg.comp (continuous_circleMap 0 r).continuousOn
            fun θ _ ↦ circleMap_mem_closedBall hr_cb θ)).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul ((hψN r hr_cb θ).1 N)
            ((hMg _ (circleMap_mem_closedBall hr_cb θ)).trans (le_max_left _ _))
            (norm_nonneg _) hCψ.le
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
          exact (hψN r hr_cb θ).2.mul tendsto_const_nhds
    exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun N ↦ (hsum_eq N).symm)
  · have hψ0 : ∀ y : ℂ, (ψ : ℂ → ℝ) y = 0 := fun y ↦ by
      by_contra hne; exact hK ⟨y, subset_tsupport _ hne⟩
    have hΔ0 : ∀ y : ℂ, Laplacian.laplacian (ψ : ℂ → ℝ) y = 0 := fun y ↦ by
      rw [show (ψ : ℂ → ℝ) = fun _ ↦ (0 : ℝ) from funext hψ0, laplacian_const, Pi.zero_apply]
    simp [hψ0, hΔ0]

end Papers.arxiv_2305_07264
end
