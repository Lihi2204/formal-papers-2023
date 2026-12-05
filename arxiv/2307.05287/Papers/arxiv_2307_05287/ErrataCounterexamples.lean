module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenzheng Guo, Jing Zhao, Qiao-Li Dong, "A stochastic two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems",
arXiv:2307.05287 (v1), https://arxiv.org/abs/2307.05287. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2307_05287.LyapunovSubgradient
public import Papers.arxiv_2307_05287.Minibatch

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Compiling Counterexamples to Source Discrepancies

This module provides self-contained, genuine-carrier counterexamples to all four mathematical
errata verified in Chenzheng Guo, Jing Zhao, and Qiao-Li Dong, *"A stochastic two-step inertial
Bregman proximal alternating linearized minimization algorithm for nonconvex and nonsmooth
problems"*, `arXiv:2307.05287v1`, under standard Lean axioms:

1. **Erratum 1 (`counterexample_saga_lemmaA2_paper_constants`)**: Refutes the published SAGA
   `y`-block variance bounds `(A.3)` and `(A.4)` in Lemma A.2 with the paper's
   published constants `V₁ = 16 N² γ² / b` and `V₂ = 4 N γ / √b` when `γ = 0`.
2. **Erratum 2 (`counterexample_sarah_lemmaB1_l1_misprint`)**: Refutes the misprinted step-`k`
   right-hand side in the SARAH conditional `L¹` bound of Lemma B.1.
3. **Erratum 3 (`counterexample_lemma44_and_theorem42_iii`)**: Refutes both Lemma 4.4 and
Theorem 4.2(iii) on a genuine `C¹ + |·|` problem with
   Kurdyka–Łojasiewicz exponent `ϑ = 0` everywhere and a geometric-tail stochastic run.
4. **Erratum 4 (`counterexample_theorem41_eq316_without_phi`)**: Refutes the finite-length bound
   `(3.16)` of Theorem 4.1(i) under the paper's stated definition of `Δ_{p,q}`
   omitting the desingularizing function `φ`.
-/

public section

open Filter InnerProductSpace MeasureTheory Optimization Set
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2307_05287

/-! ### 0. Shared Private Helpers -/

private def zeroSchedule : InertialSchedule :=
  { γ₁seq := 0, μ₁seq := 0, γ₂seq := 0, μ₂seq := 0
    α₁seq := 0, β₁seq := 0, α₂seq := 0, β₂seq := 0
    γ₁ := 0, γ₂ := 0, α₁ := 0, α₂ := 0
    γ₁_nonneg := le_rfl, γ₂_nonneg := le_rfl, α₁_nonneg := le_rfl, α₂_nonneg := le_rfl
    γ₁seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩, μ₁seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩
    γ₂seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩, μ₂seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩
    α₁seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩, β₁seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩
    α₂seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩, β₂seq_mem := fun _ ↦ ⟨le_rfl, le_rfl⟩ }

private def fin2Sign (i : Fin 2) : ℝ := if i.val = 0 then 1 else -1

private lemma abs_fin2Sign (i : Fin 2) : |fin2Sign i| = 1 := by fin_cases i <;> simp [fin2Sign]

private lemma hasGradientAt_quad (c x : ℝ) :
    HasGradientAt (fun t : ℝ ↦ (c / 2) * t ^ 2) (c * x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd : HasDerivAt (fun t : ℝ ↦ (c / 2) * t ^ 2) (c * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (c / 2) using 1; ring
  exact hd.hasFDerivAt.congr_fderiv (by ext; simp [toDual_apply_apply, RCLike.inner_apply])

private lemma bregmanDivergence_quad (c x x' : ℝ) :
    bregmanDivergence (fun t : ℝ ↦ (c / 2) * t ^ 2) x x' = (c / 2) * (x - x') ^ 2 := by
  rw [bregmanDivergence_eq_inner_grad (hasGradientAt_quad c x') x, RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_mkBlock_zero (a : ℝ) : ‖mkBlock a (0 : ℝ)‖ = |a| := by
  have hsq : ‖mkBlock a (0 : ℝ)‖ ^ 2 = |a| ^ 2 := by simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg (mkBlock a (0 : ℝ)), abs_nonneg a]

private lemma opNorm_fstL : ‖WithLp.fstL 2 ℝ ℝ ℝ‖ = 1 :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simpa [WithLp.fstL_apply] using norm_fst_le_block w) (by
    simpa [WithLp.fstL_apply, norm_mkBlock_zero] using
      ContinuousLinearMap.le_opNorm (WithLp.fstL 2 ℝ ℝ ℝ) (mkBlock (1 : ℝ) (0 : ℝ)))

private lemma contDiffAt_abs_fst {z : BlockSpace ℝ ℝ} (hz : z.fst ≠ 0) :
    ContDiffAt ℝ 1 (fun w : BlockSpace ℝ ℝ ↦ |w.fst|) z ∧
      fderiv ℝ (fun w : BlockSpace ℝ ℝ ↦ |w.fst|) z =
        if 0 < z.fst then WithLp.fstL 2 ℝ ℝ ℝ else -(WithLp.fstL 2 ℝ ℝ ℝ) := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hev : (fun w : BlockSpace ℝ ℝ ↦ |w.fst|) =ᶠ[𝓝 z]
        fun w : BlockSpace ℝ ℝ ↦ (-(WithLp.fstL 2 ℝ ℝ ℝ)) w := by
      filter_upwards [(isOpen_lt (WithLp.continuous_fst 2 ℝ ℝ) continuous_const).mem_nhds hneg]
        with w hw; simp [WithLp.fstL_apply, abs_of_neg hw]
    exact ⟨(-(WithLp.fstL 2 ℝ ℝ ℝ)).contDiff.contDiffAt.congr_of_eventuallyEq hev, by
      rw [hev.fderiv_eq, (-(WithLp.fstL 2 ℝ ℝ ℝ)).hasFDerivAt.fderiv,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)]⟩
  · have hev : (fun w : BlockSpace ℝ ℝ ↦ |w.fst|) =ᶠ[𝓝 z]
        fun w : BlockSpace ℝ ℝ ↦ WithLp.fstL 2 ℝ ℝ ℝ w := by
      filter_upwards [(isOpen_lt continuous_const (WithLp.continuous_fst 2 ℝ ℝ)).mem_nhds hpos]
        with w hw; simp [WithLp.fstL_apply, abs_of_pos hw]
    exact ⟨(WithLp.fstL 2 ℝ ℝ ℝ).contDiff.contDiffAt.congr_of_eventuallyEq hev, by
      rw [hev.fderiv_eq, (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt.fderiv,
        ite_eq_left_iff.mpr fun h ↦ absurd hpos h]⟩

private lemma norm_eq_one_of_mem_limitingSubdiff_abs_fst {z : BlockSpace ℝ ℝ} (hz : z.fst ≠ 0)
    {ξ : BlockSpace ℝ ℝ →L[ℝ] ℝ} (hξ : ξ ∈ VariationalAnalysis.limitingSubdiff
      (fun w : BlockSpace ℝ ℝ ↦ ((|w.fst| : ℝ) : EReal)) z) : ‖ξ‖ = 1 := by
  have ⟨hcd, hfd⟩ := contDiffAt_abs_fst hz
  rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd,
    Set.mem_singleton_iff, hfd] at hξ
  subst hξ; split_ifs <;> simp [opNorm_fstL]

private lemma erratum_hθ :
    1 + 2 * zeroSchedule.α₁ + 2 * zeroSchedule.α₂ +
      2 * Real.sqrt (10 * ((1 / 100 : ℝ) + (1 / 100) / (1 / 2)) +
        4 * 1 ^ 2 * (zeroSchedule.γ₁ ^ 2 + zeroSchedule.γ₂ ^ 2)) + 6 * 1 < min (100 : ℝ) 100 := by
  have hsqrt : Real.sqrt (10 * ((1 / 100 : ℝ) + (1 / 100) / (1 / 2)) +
      4 * 1 ^ 2 * (zeroSchedule.γ₁ ^ 2 + zeroSchedule.γ₂ ^ 2)) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; norm_num [zeroSchedule]
  simp only [zeroSchedule, min_self] at hsqrt ⊢; linarith

private noncomputable def mkQuadProblem {n : ℕ} (hn : 0 < n) (c : ℝ) (hc : 0 < c)
    (f : ℝ → EReal) (hf_bot : ∀ x, f x ≠ ⊥) (hf_prop : ∃ x, f x ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hTerm gradHX gradHY : Fin n → ℝ → ℝ → ℝ) (lipY lipX : ℝ → ℝ)
    (hderiv : ∀ i z, HasFDerivAt (fun w : BlockSpace ℝ ℝ ↦ hTerm i w.fst w.snd)
      (InnerProductSpace.toDual ℝ (BlockSpace ℝ ℝ) (mkBlock (gradHX i z.fst z.snd)
        (gradHY i z.fst z.snd))) z)
    (hbdd : ∀ z : BlockSpace ℝ ℝ,
      (0 : EReal) ≤ compositeObj f (finiteSumCoupling hTerm) (fun _ : ℝ ↦ (0 : EReal)) z)
    (hlipX : ∀ i y x₁ x₂, ‖gradHX i x₁ y - gradHX i x₂ y‖ ≤ lipY y * ‖x₁ - x₂‖)
    (hlipY_nn : ∀ y, 0 ≤ lipY y)
    (hlipY : ∀ i x y₁ y₂, ‖gradHY i x y₁ - gradHY i x y₂‖ ≤ lipX x * ‖y₁ - y₂‖)
    (hlipX_nn : ∀ x, 0 ≤ lipX x)
    (hlipOn : ∀ (B₁ B₂ : Set ℝ), Bornology.IsBounded B₁ → Bornology.IsBounded B₂ →
      ∃ M > 0, ∀ i (z₁ : BlockSpace ℝ ℝ), z₁ ∈ {z | z.fst ∈ B₁ ∧ z.snd ∈ B₂} →
        ∀ (z₂ : BlockSpace ℝ ℝ), z₂ ∈ {z | z.fst ∈ B₁ ∧ z.snd ∈ B₂} →
          ‖mkBlock (gradHX i z₁.fst z₁.snd) (gradHY i z₁.fst z₁.snd) -
            mkBlock (gradHX i z₂.fst z₂.snd) (gradHY i z₂.fst z₂.snd)‖ ≤ M * ‖z₁ - z₂‖) :
    StandingAssumptions n ℝ ℝ where
  f := f; g := fun _ ↦ (0 : EReal); hTerm := hTerm; gradHX := gradHX; gradHY := gradHY
  ϕ₁ := fun x ↦ (c / 2) * x ^ 2; ϕ₂ := fun y ↦ (c / 2) * y ^ 2
  gradPhi₁ := fun x ↦ c * x; gradPhi₂ := fun y ↦ c * y
  phiLow := 0; θ₁ := c; θ₂ := c; η₁ := c; η₂ := c; lipY := lipY; lipX := lipX; hn := hn
  f_ne_bot := hf_bot; f_proper := hf_prop; f_lsc := hf_lsc
  g_ne_bot := fun _ ↦ EReal.coe_ne_bot _; g_proper := ⟨0, EReal.coe_ne_top _⟩
  g_lsc := lowerSemicontinuous_const; hasFDerivAt_hTerm := hderiv; obj_bddBelow := hbdd
  lip_gradHX := hlipX; lipY_nonneg := hlipY_nn; lip_gradHY := hlipY; lipX_nonneg := hlipX_nn
  lipOn_gradHTerm := hlipOn; θ₁_pos := hc; θ₂_pos := hc; η₁_nonneg := hc.le; η₂_nonneg := hc.le
  hasGradientAt_ϕ₁ := hasGradientAt_quad c; hasGradientAt_ϕ₂ := hasGradientAt_quad c
  strongConvex_ϕ₁ := (strongConvexOn_univ_iff_grad_tangent (hasGradientAt_quad c)).mpr fun x y ↦
    by simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; nlinarith
  strongConvex_ϕ₂ := (strongConvexOn_univ_iff_grad_tangent (hasGradientAt_quad c)).mpr fun x y ↦
    by simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; nlinarith
  lip_gradPhi₁ := fun _ _ ↦ by
    rw [← mul_sub, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc.le]
  lip_gradPhi₂ := fun _ _ ↦ by
    rw [← mul_sub, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc.le]

private lemma nonneg_vr_quad_term {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m₀} (z : ℕ → Ω → BlockSpace ℝ ℝ) (k : ℕ) {ω : Ω}
    (hd : (0 : Ω → ℝ) ω ≤ μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω) :
    0 ≤ (1 / 100 : ℝ) *
      (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω +
        ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 +
        ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2 +
        ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖ ^ 2) := by
  have hd0 : 0 ≤ μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω := by simpa using hd
  exact mul_nonneg (by norm_num) (by positivity)

/-! ### 1. Counterexample 1: SAGA Lemma A.2 `(A.3)`–`(A.4)` with Published Constants -/

private lemma hasFDerivAt_sagaH (i : Fin 2) (z : BlockSpace ℝ ℝ) :
    HasFDerivAt (fun w : BlockSpace ℝ ℝ ↦ fin2Sign i * ((1 / 2 : ℝ) * w.fst * w.snd ^ 2))
      (InnerProductSpace.toDual ℝ (BlockSpace ℝ ℝ)
        (mkBlock (fin2Sign i * ((1 / 2 : ℝ) * z.snd ^ 2)) (fin2Sign i * (z.fst * z.snd)))) z := by
  have hsnd2 := (hasGradientAt_quad 1 z.snd).hasFDerivAt.comp z (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
  have hprod := ((WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt.mul hsnd2).const_mul (fin2Sign i)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_fderiv ?_
  · change fin2Sign i * ((1 / 2 : ℝ) * w.fst * w.snd ^ 2) =
      fin2Sign i * (w.fst * ((1 / 2 : ℝ) * w.snd ^ 2)); ring
  · ext v
    simp [WithLp.fstL_apply, WithLp.sndL_apply, toDual_apply_apply, WithLp.prod_inner_apply]; ring

private noncomputable def sagaErratumProblem : StandingAssumptions 2 ℝ ℝ :=
  mkQuadProblem (by decide) 1 zero_lt_one (fun _ ↦ 0) (fun _ ↦ EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩ lowerSemicontinuous_const
    (fun i x y ↦ fin2Sign i * ((1 / 2 : ℝ) * x * y ^ 2))
    (fun i _ y ↦ fin2Sign i * ((1 / 2 : ℝ) * y ^ 2))
    (fun i x y ↦ fin2Sign i * (x * y)) (fun _ ↦ 0) (fun x ↦ |x|) hasFDerivAt_sagaH
    (fun z ↦ by
      rw [compositeObj_def, finiteSumCoupling_def, Fin.sum_univ_two,
        show fin2Sign 0 * ((1 / 2 : ℝ) * z.fst * z.snd ^ 2) +
          fin2Sign 1 * ((1 / 2 : ℝ) * z.fst * z.snd ^ 2) = 0 by simp [fin2Sign]]; simp)
    (fun _ _ _ _ ↦ by simp) (fun _ ↦ le_rfl)
    (fun i x y₁ y₂ ↦ by
      simp only [Real.norm_eq_abs]
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_fin2Sign, one_mul])
    abs_nonneg
    (fun B₁ B₂ hB₁ hB₂ ↦ by
      obtain ⟨R₁, hR₁⟩ := hB₁.subset_closedBall (0 : ℝ)
      obtain ⟨R₂, hR₂⟩ := hB₂.subset_closedBall (0 : ℝ)
      set R : ℝ := max (max R₁ R₂) 0
      have hR_nn : 0 ≤ R := le_max_right _ _
      have hx_le : ∀ x ∈ B₁, |x| ≤ R := fun x hx ↦
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ hx : |x| ≤ R₁).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      have hy_le : ∀ y ∈ B₂, |y| ≤ R := fun y hy ↦
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₂ hy : |y| ≤ R₂).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      refine ⟨3 * R + 1, by linarith, fun i z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      have hfst := norm_fst_le_block (z₁ - z₂); have hsnd := norm_snd_le_block (z₁ - z₂)
      simp only [WithLp.sub_fst, WithLp.sub_snd, Real.norm_eq_abs] at hfst hsnd
      have hgx : |fin2Sign i * ((1 / 2 : ℝ) * z₁.snd ^ 2) -
          fin2Sign i * ((1 / 2 : ℝ) * z₂.snd ^ 2)| ≤ R * ‖z₁ - z₂‖ := by
        rw [← mul_sub, abs_mul, abs_fin2Sign, one_mul,
          show (1 / 2 : ℝ) * z₁.snd ^ 2 - (1 / 2 : ℝ) * z₂.snd ^ 2 =
            (1 / 2 : ℝ) * (z₁.snd + z₂.snd) * (z₁.snd - z₂.snd) by ring,
          abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hsum : |z₁.snd + z₂.snd| ≤ 2 * R :=
          (abs_add_le z₁.snd z₂.snd).trans (by linarith [hy_le z₁.snd hz₁.2, hy_le z₂.snd hz₂.2])
        nlinarith [abs_nonneg (z₁.snd - z₂.snd), norm_nonneg (z₁ - z₂)]
      have hgy : |fin2Sign i * (z₁.fst * z₁.snd) - fin2Sign i * (z₂.fst * z₂.snd)| ≤
          2 * R * ‖z₁ - z₂‖ := by
        rw [← mul_sub, abs_mul, abs_fin2Sign, one_mul, show z₁.fst * z₁.snd - z₂.fst * z₂.snd =
            z₁.fst * (z₁.snd - z₂.snd) + (z₁.fst - z₂.fst) * z₂.snd by ring]
        have h1 : |z₁.fst * (z₁.snd - z₂.snd)| ≤ R * ‖z₁ - z₂‖ := by
          rw [abs_mul]; exact mul_le_mul (hx_le z₁.fst hz₁.1) hsnd (abs_nonneg _) hR_nn
        have h2 : |(z₁.fst - z₂.fst) * z₂.snd| ≤ ‖z₁ - z₂‖ * R := by
          rw [abs_mul]; exact mul_le_mul hfst (hy_le z₂.snd hz₂.2) (abs_nonneg _) (norm_nonneg _)
        linarith [abs_add_le (z₁.fst * (z₁.snd - z₂.snd)) ((z₁.fst - z₂.fst) * z₂.snd)]
      have htri := norm_block_le_add
        (mkBlock (fin2Sign i * ((1 / 2 : ℝ) * z₁.snd ^ 2)) (fin2Sign i * (z₁.fst * z₁.snd)) -
          mkBlock (fin2Sign i * ((1 / 2 : ℝ) * z₂.snd ^ 2)) (fin2Sign i * (z₂.fst * z₂.snd)))
      simp only [WithLp.sub_fst, WithLp.sub_snd, mkBlock_fst, mkBlock_snd, Real.norm_eq_abs] at htri
      linarith [norm_nonneg (z₁ - z₂)])

/-- **Counterexample to Erratum 1 (SAGA Lemma A.2 `(A.3)`–`(A.4)` with published constants)**:
on a genuine `StandingAssumptions 2 ℝ ℝ` problem with zero inertia (`γ₁ = γ₂ = 0`, `γ = 0`) and
minibatch size `b = 1`, the uniform minibatch average over `B ∈ powersetCard 1 univ` gives
`𝔼 ‖sagaGradY - ∇_y H‖² = 1 / 4` and `𝔼 ‖sagaGradY - ∇_y H‖ = 1 / 2`, while for every `M, L : ℝ`
the published `(A.3)` and `(A.4)` right-hand sides both vanish identically. -/
theorem counterexample_saga_lemmaA2_paper_constants :
    ∃ (P : StandingAssumptions 2 ℝ ℝ) (sched : InertialSchedule) (ξ : Fin 2 → ℝ)
      (z_km2 z_km1 z_k z_kp1 : BlockSpace ℝ ℝ),
      sched.γ₁ = 0 ∧ sched.γ₂ = 0 ∧
      z_k.fst = 0 ∧ z_kp1.fst = 1 ∧ z_k.snd = 1 ∧ z_kp1.snd = 1 ∧
      let S := Finset.powersetCard 1 (Finset.univ : Finset (Fin 2))
      let mse := (S.card : ℝ)⁻¹ * ∑ B ∈ S,
        ‖sagaGradY P.gradHY 1 B ξ z_kp1.fst z_k.snd - P.fullGradHY z_kp1.fst z_k.snd‖ ^ 2
      let l1 := (S.card : ℝ)⁻¹ * ∑ B ∈ S,
        ‖sagaGradY P.gradHY 1 B ξ z_kp1.fst z_k.snd - P.fullGradHY z_kp1.fst z_k.snd‖
      mse = 1 / 4 ∧ l1 = 1 / 2 ∧
      ∀ M L : ℝ,
        let N := max M L
        let γ := max sched.γ₁ sched.γ₂
        let rhsA3 := (4 / ((1 : ℝ) * 2)) *
            ∑ j : Fin 2, ‖P.gradHY j z_k.fst z_k.snd - P.gradHY j z_k.fst (ξ j)‖ ^ 2 +
          (16 * N ^ 2 * γ ^ 2 / 1) *
            (‖z_kp1 - z_k‖ ^ 2 + ‖z_k - z_km1‖ ^ 2 + ‖z_km1 - z_km2‖ ^ 2)
        let rhsA4 := (2 / Real.sqrt ((1 : ℝ) * 2)) *
            ∑ j : Fin 2, ‖P.gradHY j z_k.fst z_k.snd - P.gradHY j z_k.fst (ξ j)‖ +
          (4 * N * γ / Real.sqrt 1) *
            (‖z_kp1 - z_k‖ + ‖z_k - z_km1‖ + ‖z_km1 - z_km2‖)
        rhsA3 = 0 ∧ rhsA4 = 0 ∧ ¬ (mse ≤ rhsA3) ∧ ¬ (l1 ≤ rhsA4) := by
  let P := sagaErratumProblem; let ξ : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 0 else 1
  let z0 : BlockSpace ℝ ℝ := mkBlock 0 1; let z1 : BlockSpace ℝ ℝ := mkBlock 1 1
  refine ⟨P, zeroSchedule, ξ, z0, z0, z0, z1, rfl, rfl, mkBlock_fst 0 1, mkBlock_fst 1 1,
    mkBlock_snd 0 1, mkBlock_snd 1 1, ?_⟩
  have hS : Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)) =
      ({{(0 : Fin 2)}, {(1 : Fin 2)}} : Finset (Finset (Fin 2))) := by decide
  have hne : ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {(1 : Fin 2)} := by decide
  have hfull : P.fullGradHY 1 1 = 0 := by
    rw [StandingAssumptions.fullGradHY_def, Fin.sum_univ_two]
    simp [P, sagaErratumProblem, mkQuadProblem, fin2Sign]
  have hB0 : sagaGradY P.gradHY 1 {(0 : Fin 2)} ξ 1 1 = 1 / 2 := by
    rw [sagaGradY_def, Finset.sum_singleton, Fin.sum_univ_two]
    simp [P, sagaErratumProblem, mkQuadProblem, fin2Sign, ξ]; norm_num
  have hB1 : sagaGradY P.gradHY 1 {(1 : Fin 2)} ξ 1 1 = -(1 / 2) := by
    rw [sagaGradY_def, Finset.sum_singleton, Fin.sum_univ_two]
    simp [P, sagaErratumProblem, mkQuadProblem, fin2Sign, ξ]
  have hmse : ((Finset.powersetCard 1 (Finset.univ : Finset (Fin 2))).card : ℝ)⁻¹ *
      ∑ B ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)),
        ‖sagaGradY P.gradHY 1 B ξ 1 1 - P.fullGradHY 1 1‖ ^ 2 = 1 / 4 := by
    rw [hS, Finset.card_pair hne, Finset.sum_pair hne, hB0, hB1, hfull]; norm_num
  have hl1 : ((Finset.powersetCard 1 (Finset.univ : Finset (Fin 2))).card : ℝ)⁻¹ *
      ∑ B ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)),
        ‖sagaGradY P.gradHY 1 B ξ 1 1 - P.fullGradHY 1 1‖ = 1 / 2 := by
    rw [hS, Finset.card_pair hne, Finset.sum_pair hne, hB0, hB1, hfull]; norm_num
  simp only [z0, z1, mkBlock_fst, mkBlock_snd]
  have hgrad0 : ∀ j : Fin 2, P.gradHY j 0 1 - P.gradHY j 0 (ξ j) = 0 := fun j ↦ by
    fin_cases j <;> simp [P, sagaErratumProblem, mkQuadProblem, fin2Sign, ξ]
  exact ⟨hmse, hl1, fun _ _ ↦ ⟨by simp [hgrad0, zeroSchedule], by simp [hgrad0, zeroSchedule],
    by rw [hmse]; simp [hgrad0, zeroSchedule], by rw [hl1]; simp [hgrad0, zeroSchedule]⟩⟩

/-! ### 2. Counterexample 2: SARAH Lemma B.1 (`lem54`) Misprinted Step-`k` `L¹` RHS -/

private noncomputable def coinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance isProbabilityMeasure_coinMeasure : IsProbabilityMeasure coinMeasure :=
  ⟨by
    simp only [coinMeasure, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩

private noncomputable def sarahErratumProblem : StandingAssumptions 2 ℝ ℝ :=
  mkQuadProblem (by decide) 1 zero_lt_one (fun _ ↦ 0) (fun _ ↦ EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩ lowerSemicontinuous_const
    (fun i x _ ↦ fin2Sign i * x) (fun i _ _ ↦ fin2Sign i) (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun i z ↦ ((WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt.const_mul (fin2Sign i)).congr_fderiv (by
      ext v; simp [WithLp.fstL_apply, toDual_apply_apply, WithLp.prod_inner_apply]; ring))
    (fun z ↦ by
      rw [compositeObj_def, finiteSumCoupling_def, Fin.sum_univ_two,
        show fin2Sign 0 * z.fst + fin2Sign 1 * z.fst = 0 by simp [fin2Sign]]; simp)
    (fun _ _ _ _ ↦ by simp) (fun _ ↦ le_rfl) (fun _ _ _ _ ↦ by simp) (fun _ ↦ le_rfl)
    (fun _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ by simp⟩)

/-- **Counterexample to Erratum 2 (SARAH Lemma B.1 misprinted step-`k` `L¹` RHS)**: on the fair-coin
probability space `(Bool, μ)` with refresh probability `1 / 2` (`p = 2`), constant iterate `z ≡ 0`,
and `prevEst = 1`, the conditional expectation `𝔼[‖estX - ∇_x H(0, 0)‖ | ⊥]` equals `1 / 2` a.e.,
while on the positive-probability refresh event `{ω | p_k ω = 0}` (`μ = 1 / 2`) the misprinted
step-`k` right-hand side `√(1 - 1 / 2) * ‖estX ω - ∇_x H(0, 0)‖` vanishes (`0 < 1 / 2`). -/
theorem counterexample_sarah_lemmaB1_l1_misprint :
    ∃ (P : StandingAssumptions 2 ℝ ℝ) (μ : Measure Bool) (p_k : Bool → ℕ) (estX : Bool → ℝ),
      IsProbabilityMeasure μ ∧
      μ {ω | p_k ω = 0} = 1 / 2 ∧
      (∀ ω, estX ω = sarahGradXStep P.gradHX 1 (p_k ω) {0} 0 0 0 0 1) ∧
      (μ[fun ω ↦ ‖estX ω - P.fullGradHX 0 0‖ | ⊥] =ᵐ[μ] fun _ ↦ (1 / 2 : ℝ)) ∧
      (∀ ω, p_k ω = 0 →
        Real.sqrt (1 - 1 / (2 : ℝ)) * ‖estX ω - P.fullGradHX 0 0‖ = 0) ∧
      ¬ (μ[fun ω ↦ ‖estX ω - P.fullGradHX 0 0‖ | ⊥] ≤ᵐ[μ]
        fun ω ↦ Real.sqrt (1 - 1 / (2 : ℝ)) * ‖estX ω - P.fullGradHX 0 0‖) := by
  let P := sarahErratumProblem; let p_k : Bool → ℕ := fun ω ↦ if ω then 1 else 0
  let estX : Bool → ℝ := fun ω ↦ sarahGradXStep P.gradHX 1 (p_k ω) {0} 0 0 0 0 1
  have hfull : P.fullGradHX 0 0 = 0 := by
    rw [StandingAssumptions.fullGradHX_def, Fin.sum_univ_two]
    simp [P, sarahErratumProblem, mkQuadProblem, fin2Sign]
  have hest_false : estX false = 0 := by
    simp [estX, p_k, sarahGradXStep_zero, Fin.sum_univ_two, P, sarahErratumProblem,
      mkQuadProblem, fin2Sign]
  have hest_true : estX true = 1 := by simp [estX, p_k, P, sarahErratumProblem, mkQuadProblem]
  have hmeas_false : coinMeasure ({false} : Set Bool) = 1 / 2 := by
    simp [coinMeasure, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
  have hint : ∫ ω, ‖estX ω - P.fullGradHX 0 0‖ ∂coinMeasure = 1 / 2 := by
    simp only [coinMeasure, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul, integral_add_measure Integrable.of_finite
        Integrable.of_finite, integral_dirac, hest_false, hest_true, hfull]; norm_num
  have hce : coinMeasure[fun ω ↦ ‖estX ω - P.fullGradHX 0 0‖ | ⊥] =ᵐ[coinMeasure]
      fun _ ↦ (1 / 2 : ℝ) := by
    rw [condExp_bot' (f := fun ω ↦ ‖estX ω - P.fullGradHX 0 0‖)]
    exact Eventually.of_forall fun _ ↦ by
      dsimp only; rw [hint, Measure.real, measure_univ, ENNReal.toReal_one, inv_one, one_smul]
  refine ⟨P, coinMeasure, p_k, estX, inferInstance,
    by rw [show {ω : Bool | p_k ω = 0} = {false} by ext ω; cases ω <;> simp [p_k], hmeas_false],
    fun _ ↦ rfl, hce, fun ω hω ↦ by
      have hfalse : ω = false := by cases ω <;> simp [p_k] at hω ⊢
      subst hfalse; rw [hest_false, hfull]; simp,
    fun hle ↦ ?_⟩
  have hcomb : ∀ᵐ ω ∂coinMeasure,
      (1 / 2 : ℝ) ≤ Real.sqrt (1 - 1 / (2 : ℝ)) * ‖estX ω - P.fullGradHX 0 0‖ := by
    filter_upwards [hce, hle] with ω h1 h2; linarith
  have hfalse_mem : (1 / 2 : ℝ) ≤
      Real.sqrt (1 - 1 / (2 : ℝ)) * ‖estX false - P.fullGradHX 0 0‖ := by
    by_contra hnot
    exact (by rw [hmeas_false]; norm_num : coinMeasure ({false} : Set Bool) ≠ 0)
      (measure_mono_null (fun ω hω ↦ by rw [Set.mem_singleton_iff] at hω; subst hω; exact hnot)
        (ae_iff.mp hcomb))
  rw [hest_false, hfull] at hfalse_mem; norm_num at hfalse_mem

/-! ### 3. Counterexample 3: Lemma 4.4 (`lem34`) and Theorem 4.2(iii) (`th31`) -/

private noncomputable def geomMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n

private instance isProbabilityMeasure_geomMeasure : IsProbabilityMeasure geomMeasure :=
  ⟨by
    rw [geomMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    have h1 : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n := by
      rw [← ENNReal.tsum_mul_left]; congr 1; ext n; rw [pow_succ']
    rw [h1, ENNReal.tsum_geometric,
      ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)⟩

private lemma geomMeasure_tail (k : ℕ) : geomMeasure {n : ℕ | k ≤ n} = (2 : ℝ≥0∞)⁻¹ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : geomMeasure {n : ℕ | k ≤ n} =
        geomMeasure {k} + geomMeasure {n : ℕ | k + 1 ≤ n} := by
      rw [show {n : ℕ | k ≤ n} = {k} ∪ {n : ℕ | k + 1 ≤ n} by
            ext n; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega,
        measure_union (Set.disjoint_left.mpr fun n h1 h2 ↦ by simp at h1 h2; omega)
          MeasurableSet.of_discrete]
    have hsing : geomMeasure {k} = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
      rw [geomMeasure, Measure.sum_apply _ (MeasurableSet.singleton k), tsum_eq_single k]
      · simp [Measure.dirac_apply' _ (MeasurableSet.singleton k)]
      · intro n hn; simp [Measure.dirac_apply' _ (MeasurableSet.singleton k), hn]
    have hpow : (2 : ℝ≥0∞)⁻¹ ^ k = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) + (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
      rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    rw [ih, hsing, hpow] at hadd
    exact (ENNReal.add_right_inj (a := (2 : ℝ≥0∞)⁻¹ ^ (k + 1))
      (ENNReal.pow_ne_top (by simp))).mp hadd.symm

private lemma geomMeasure_tail_real (k : ℕ) : geomMeasure.real {n : ℕ | k ≤ n} = (2 : ℝ)⁻¹ ^ k := by
  rw [Measure.real, geomMeasure_tail, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private lemma integrable_geomMeasure_of_bdd {f : ℕ → ℝ} {C : ℝ} (hbdd : ∀ n, |f n| ≤ C) :
    Integrable f geomMeasure :=
  Integrable.mono' (integrable_const (max C 0)) (measurable_of_countable f).aestronglyMeasurable
    (Eventually.of_forall fun n ↦ by rw [Real.norm_eq_abs]; exact (hbdd n).trans (le_max_left C 0))

private lemma integral_geomMeasure_ite_tail (k : ℕ) (c : ℝ) :
    ∫ ω, (if k ≤ ω then c else 0) ∂geomMeasure = c * (2 : ℝ)⁻¹ ^ k := by
  rw [show (fun ω : ℕ ↦ if k ≤ ω then c else (0 : ℝ)) =
      Set.indicator {n : ℕ | k ≤ n} (fun _ ↦ c) by ext ω; simp [Set.indicator],
    integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
    geomMeasure_tail_real, mul_comm]

private def tailFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℕ) where
  seq k :=
    { MeasurableSet' := fun s ↦ ∀ n ≥ k, n ∈ s ↔ k ∈ s
      measurableSet_empty := fun _ _ ↦ Iff.rfl
      measurableSet_compl := fun _ hs n hn ↦ not_congr (hs n hn)
      measurableSet_iUnion := fun _ hf n hn ↦ by
        simp only [Set.mem_iUnion]; exact exists_congr fun i ↦ hf i n hn }
  mono' _ k₂ hk _ hs n hn := (hs n (hk.trans hn)).trans (hs k₂ hk).symm
  le' _ _ _ := MeasurableSet.of_discrete

private lemma stronglyMeasurable_tailSigma_of_const_tail {E : Type*} [TopologicalSpace E]
    {k : ℕ} {g : ℕ → E} (hconst : ∀ n ≥ k, g n = g k) :
    StronglyMeasurable[tailFiltration k] g := by
  classical
  let _ : MeasurableSpace ℕ := tailFiltration k
  refine ⟨fun _ ↦ ⟨g, fun s n hn ↦ by change g n = s ↔ g k = s; rw [hconst n hn], ?_⟩,
    fun _ ↦ tendsto_const_nhds⟩
  refine ((Finset.range (k + 1)).image g).finite_toSet.subset ?_
  rintro _ ⟨n, rfl⟩
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  exact if hn : n < k then ⟨n, by omega, rfl⟩ else ⟨k, by omega, (hconst n (by omega)).symm⟩

private lemma condExp_ite_succ_tail (k : ℕ) (c : ℝ) :
    geomMeasure[fun ω : ℕ ↦ if k + 1 ≤ ω then c else 0 | tailFiltration k] =ᵐ[geomMeasure]
      fun ω : ℕ ↦ if k ≤ ω then c / 2 else 0 := by
  set f : ℕ → ℝ := fun ω ↦ if k + 1 ≤ ω then c else 0
  set g : ℕ → ℝ := fun ω ↦ if k ≤ ω then c / 2 else 0
  have hint_f := integrable_geomMeasure_of_bdd (f := f) (C := |c|) fun _ ↦ by
    dsimp [f]; split_ifs <;> simp
  have hint_g := integrable_geomMeasure_of_bdd (f := g) (C := |c / 2|) fun _ ↦ by
    dsimp [g]; split_ifs <;> simp
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (tailFiltration.le k) hint_f
    (fun _ _ _ ↦ hint_g.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_tailSigma_of_const_tail fun n hn ↦ by simp [g, hn]).aestronglyMeasurable
  rw [show f = Set.indicator {n : ℕ | k + 1 ≤ n} (fun _ ↦ c) by ext; simp [f, Set.indicator],
    show g = Set.indicator {n : ℕ | k ≤ n} (fun _ ↦ c / 2) by ext; simp [g, Set.indicator],
    setIntegral_indicator MeasurableSet.of_discrete,
    setIntegral_indicator MeasurableSet.of_discrete,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  classical
  have hsub : ∀ j ≥ k, s ∩ {n : ℕ | j ≤ n} = if k ∈ s then {n : ℕ | j ≤ n} else ∅ := fun j hj ↦ by
    ext n; split_ifs with hk <;> simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
      and_iff_right_iff_imp, Set.mem_empty_iff_false, iff_false, not_and]
    · exact fun hn ↦ (hs n (hj.trans hn)).mpr hk
    · exact fun hns hn ↦ hk ((hs n (hj.trans hn)).mp hns)
  rw [hsub k le_rfl, hsub (k + 1) (Nat.le_succ k)]
  split_ifs
  · rw [geomMeasure_tail_real, geomMeasure_tail_real, pow_succ]; ring
  · simp

private noncomputable def erratum3Problem : StandingAssumptions 1 ℝ ℝ :=
  mkQuadProblem (by decide) 100 (by norm_num) (fun x ↦ ((|x| : ℝ) : EReal))
    (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩
    (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ z ↦ (hasFDerivAt_const (0 : ℝ) z).congr_fderiv
      (by ext v; simp [toDual_apply_apply, WithLp.prod_inner_apply]))
    (fun z ↦ by rw [compositeObj_def, finiteSumCoupling_def]; simp)
    (fun _ _ _ _ ↦ by simp) (fun _ ↦ le_rfl) (fun _ _ _ _ ↦ by simp) (fun _ ↦ le_rfl)
    (fun _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ by simp⟩)

private lemma erratum3_fullObj_eq :
    erratum3Problem.fullObj = fun w : BlockSpace ℝ ℝ ↦ ((|w.fst| : ℝ) : EReal) := by
  ext w; rw [StandingAssumptions.fullObj_def, compositeObj_def, StandingAssumptions.fullH_def,
    finiteSumCoupling_def]; simp [erratum3Problem, mkQuadProblem]

/-- **Counterexample to Erratum 3 (Lemma 4.4 and Theorem 4.2(iii))**: on a genuine
`StandingAssumptions 1 ℝ ℝ` problem whose objective `Φ(x, y) = |x|` has Kurdyka–Łojasiewicz
exponent `ϑ` for every `ϑ ∈ [0, 1)` (in particular `ϑ = 0`) at every point, together with a
genuine probability space `(ℕ, μ)` and filtration `ℱ`, there exists a uniformly bounded STiBPALM
run with a variance-reduced estimator satisfying every hypothesis of Lemma 4.3, Lemma 4.4, and
Theorem 4.2(iii), converging pointwise to `0` (`𝔼 Φ(0) = 0`), yet:
- `𝔼 Φ(z_k) ≥ (1 / 2) * 2⁻¹ ^ k > 0` for every `k` (refuting Theorem 4.2(iii)), and
- for every `η > 0`, every desingularizing function `φ` on `[0, η)`, every monotone sequence
  `Φ_seq → 0`, and every `m`, there exists `k > m` with
  `deriv φ (𝔼 Φ(z_k) - Φ_seq k) * 𝔼 dist(0, ∂Φ(z_k)) < 1` (refuting Lemma 4.4). -/
theorem counterexample_lemma44_and_theorem42_iii :
    ∃ (P : StandingAssumptions 1 ℝ ℝ) (sched : InertialSchedule) (μ : Measure ℕ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ))
      (z : ℕ → ℕ → BlockSpace ℝ ℝ) (estX estY : ℕ → ℕ → ℝ) (v : ℕ → Fin 1 → ℕ → ℝ),
      IsProbabilityMeasure μ ∧
      IsSTiBPALMRun P sched ℱ z estX estY ∧
      IsVarianceReducedEstimator P sched ℱ μ z estX estY 1 v (1 / 100) 0 (1 / 100) (1 / 2) ∧
      Assumption41 P z 1 ∧
      0 < 10 * ((1 / 100 : ℝ) + (1 / 100) / (1 / 2)) +
        4 * 1 ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2) ∧
      1 + 2 * sched.α₁ + 2 * sched.α₂ +
        2 * Real.sqrt (10 * ((1 / 100 : ℝ) + (1 / 100) / (1 / 2)) +
          4 * 1 ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2)) + 6 * 1 < min P.θ₁ P.θ₂ ∧
      (∀ k ω, ‖z k ω‖ ≤ 1) ∧
      (∀ k, Integrable (fun ω ↦ (P.fullObj (z k ω)).toReal) μ) ∧
      (∀ z₀ : BlockSpace ℝ ℝ, ∀ ϑ ∈ Set.Ico (0 : ℝ) 1, HasKLExponentAt P.fullObj z₀ ϑ) ∧
      (∀ k, 0 < μ {ω | (0 : BlockSpace ℝ ℝ →L[ℝ] ℝ) ∉
        VariationalAnalysis.limitingSubdiff P.fullObj (z k ω)}) ∧
      (∀ ω, Tendsto (fun k ↦ z k ω) atTop (𝓝 0)) ∧
      (∫ _, (P.fullObj 0).toReal ∂μ = 0) ∧
      (∀ k, (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) ∧
      (¬ ∃ m : ℕ, ∀ k ≥ m,
        ∫ ω, (P.fullObj (z k ω)).toReal ∂μ = ∫ _, (P.fullObj 0).toReal ∂μ) ∧
      (∀ (η : ℝ) (φ : ℝ → ℝ), TauCeti.IsDesingularizingOn η φ →
        ∀ Φ_seq : ℕ → ℝ, Monotone Φ_seq → Tendsto Φ_seq atTop (𝓝 0) →
        ∀ m : ℕ, ∃ k > m,
          deriv φ ((∫ ω, (P.fullObj (z k ω)).toReal ∂μ) - Φ_seq k) *
            (∫ ω, subgradDist P.fullObj (z k ω) ∂μ) < 1) := by
  let P := erratum3Problem
  let x : ℕ → ℕ → ℝ := fun k ω ↦ if k ≤ ω then (1 / 2 : ℝ) + (2 : ℝ)⁻¹ ^ (k + 10) else 0
  let z : ℕ → ℕ → BlockSpace ℝ ℝ := fun k ω ↦ mkBlock (x k ω) 0
  let estX : ℕ → ℕ → ℝ := fun k ω ↦
    if k < ω then 100 * (2 : ℝ)⁻¹ ^ (k + 11) - 1 else if k = ω then 100 * x k ω else 0
  let estY : ℕ → ℕ → ℝ := fun _ _ ↦ 0
  let v : ℕ → Fin 1 → ℕ → ℝ := fun k _ ω ↦ if k ≤ ω then 100 else 0
  have hx_nn : ∀ k ω, 0 ≤ x k ω := fun k ω ↦ by dsimp [x]; split_ifs <;> positivity
  have hx_le1 : ∀ k ω, x k ω ≤ 1 := fun k ω ↦ by
    dsimp [x]; split_ifs
    · have := pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
        (show 10 ≤ k + 10 by omega); norm_num at this; linarith
    · norm_num
  have hz_norm : ∀ k ω, ‖z k ω‖ = x k ω := fun k ω ↦ by
    rw [show z k ω = mkBlock (x k ω) 0 from rfl, norm_mkBlock_zero, abs_of_nonneg (hx_nn k ω)]
  have hfullHX : ∀ a b, P.fullGradHX a b = 0 := fun _ _ ↦ by
    rw [StandingAssumptions.fullGradHX_def]; simp [P, erratum3Problem, mkQuadProblem]
  have hfullHY : ∀ a b, P.fullGradHY a b = 0 := fun _ _ ↦ by
    rw [StandingAssumptions.fullGradHY_def]; simp [P, erratum3Problem, mkQuadProblem]
  have hestX_bdd : ∀ k ω, |estX k ω| ≤ 100 := fun k ω ↦ by
    dsimp only [estX]; split_ifs
    · have := pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
        (show 11 ≤ k + 11 by omega); norm_num at this
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 11) := by positivity
      rw [abs_le]; constructor <;> linarith
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100), abs_of_nonneg (hx_nn k ω)]
      linarith [hx_le1 k ω]
    · norm_num
  have hestX_sq_le : ∀ k ω, estX k ω ^ 2 ≤ 10000 := fun k ω ↦ by
    have := pow_le_pow_left₀ (abs_nonneg _) (hestX_bdd k ω) 2; rw [sq_abs] at this; linarith
  have hrun : IsSTiBPALMRun P zeroSchedule tailFiltration z estX estY := by
    refine ⟨fun k ↦ stronglyMeasurable_tailSigma_of_const_tail fun n hn ↦ by simp [z, x, hn],
      fun k ↦ stronglyMeasurable_tailSigma_of_const_tail fun n hn ↦ by
        simp [estX, show k < n by omega, show k < k + 1 by omega],
      fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ EReal.coe_ne_top _, fun _ _ ↦ EReal.coe_ne_top _,
      fun k ω x' _ ↦ ?_, fun k ω y' _ ↦ ?_⟩
    · change stibpalmXObj P zeroSchedule (fun m ↦ (z m ω).fst) (estX k ω) k (z (k + 1) ω).fst ≤
        stibpalmXObj P zeroSchedule (fun m ↦ (z m ω).fst) (estX k ω) k x'
      rw [stibpalmXObj_def, stibpalmXObj_def]
      simp only [P, erratum3Problem, mkQuadProblem, zeroSchedule, Pi.zero_apply, z, mkBlock_fst,
        zero_mul, add_zero, RCLike.inner_apply, conj_trivial, bregmanDivergence_quad,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      by_cases hlt : k < ω
      · have hxstep : x k ω - x (k + 1) ω = (2 : ℝ)⁻¹ ^ (k + 11) := by
          simp only [x, show k ≤ ω by omega, show k + 1 ≤ ω by omega, ↓reduceIte,
            show k + 1 + 10 = (k + 10) + 1 by omega, pow_succ]; ring
        have hdx : estX k ω = 100 * (x k ω - x (k + 1) ω) - 1 := by
          simp only [estX, hlt, ↓reduceIte, hxstep]
        rw [abs_of_nonneg (hx_nn (k + 1) ω), hdx]
        nlinarith [le_abs_self x', sq_nonneg (x' - x (k + 1) ω)]
      · by_cases heq : k = ω
        · rw [show estX k ω = 100 * x k ω by simp [estX, heq],
            show x (k + 1) ω = 0 by simp [x, show ¬ (k + 1 ≤ ω) by omega], abs_zero]
          nlinarith [abs_nonneg x', sq_nonneg x']
        · rw [show estX k ω = 0 by simp [estX, hlt, heq],
            show x k ω = 0 by simp [x, show ¬ (k ≤ ω) by omega],
            show x (k + 1) ω = 0 by simp [x, show ¬ (k + 1 ≤ ω) by omega], abs_zero]
          nlinarith [abs_nonneg x', sq_nonneg x']
    · change stibpalmYObj P zeroSchedule (fun m ↦ (z m ω).snd) (estY k ω) k (z (k + 1) ω).snd ≤
        stibpalmYObj P zeroSchedule (fun m ↦ (z m ω).snd) (estY k ω) k y'
      rw [stibpalmYObj_def, stibpalmYObj_def]
      simp only [P, erratum3Problem, mkQuadProblem, zeroSchedule, Pi.zero_apply, z, mkBlock_snd,
        estY, zero_mul, add_zero, zero_add, RCLike.inner_apply, conj_trivial,
        bregmanDivergence_quad, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg y']
  have herr2 : ∀ k, (fun ω ↦
      ‖estX k ω - P.fullGradHX (extrapX zeroSchedule (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ^ 2 +
      ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst
        (extrapY zeroSchedule (fun m ↦ (z m ω).snd) k)‖ ^ 2) = fun ω ↦ estX k ω ^ 2 := fun _ ↦ by
    ext; rw [hfullHX, hfullHY]; simp [estY]
  have herr1 : ∀ k, (fun ω ↦
      ‖estX k ω - P.fullGradHX (extrapX zeroSchedule (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ +
      ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst
        (extrapY zeroSchedule (fun m ↦ (z m ω).snd) k)‖) = fun ω ↦ |estX k ω| := fun _ ↦ by
    ext; rw [hfullHX, hfullHY]; simp [estY]
  have hUps_eq : ∀ k, vUpsilon 1 v k = fun ω ↦ if k ≤ ω then (10000 : ℝ) else 0 := fun k ↦ by
    ext ω; rw [vUpsilon_def, Fin.sum_univ_one]; dsimp [v]; split_ifs <;> norm_num
  have hGam_eq : ∀ k, vGamma 1 v k = fun ω ↦ if k ≤ ω then (100 : ℝ) else 0 := fun k ↦ by
    ext ω; rw [vGamma_def, Fin.sum_univ_one]
  have hce_d_nn : ∀ k, (0 : ℕ → ℝ) ≤ᵐ[geomMeasure]
      geomMeasure[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | tailFiltration k] := fun _ ↦
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hcond_le : ∀ (k : ℕ) (f g : ℕ → ℝ) (C : ℝ), (∀ n, |f n| ≤ C) → (∀ n, |g n| ≤ C) →
      (∀ n ≥ k, g n = g k) → (∀ ω, f ω ≤ g ω) →
      geomMeasure[f | tailFiltration k] ≤ᵐ[geomMeasure] g := fun k f g C hf hg hcg hfg ↦ by
    have hgi := integrable_geomMeasure_of_bdd hg
    have hm := condExp_mono (m := tailFiltration k) (integrable_geomMeasure_of_bdd hf) hgi
      (Eventually.of_forall hfg)
    rwa [condExp_of_stronglyMeasurable (tailFiltration.le k)
      (stronglyMeasurable_tailSigma_of_const_tail hcg) hgi] at hm
  have hvr : IsVarianceReducedEstimator P zeroSchedule tailFiltration geomMeasure z estX estY 1 v
      (1 / 100) 0 (1 / 100) (1 / 2) := by
    have hdiff_le : ∀ k n, ‖z (k + 1) n - z k n‖ ≤ 2 := fun k n ↦ (norm_sub_le _ _).trans
      (by rw [hz_norm, hz_norm]; linarith [hx_le1 (k + 1) n, hx_le1 k n])
    have hv_bdd : ∀ k i ω, |v k i ω| ≤ 100 := fun _ _ _ ↦ by dsimp [v]; split_ifs <;> norm_num
    refine ⟨by norm_num, le_rfl, by norm_num, ⟨by norm_num, by norm_num⟩,
      fun k _ ω ↦ by dsimp [v]; split_ifs <;> norm_num,
      fun _ k ↦ stronglyMeasurable_tailSigma_of_const_tail fun n hn ↦ by simp [v, hn],
      fun k i ↦ integrable_geomMeasure_of_bdd (C := 10000) fun ω ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        have := pow_le_pow_left₀ (abs_nonneg _) (hv_bdd k i ω) 2; rw [sq_abs] at this; linarith,
      fun k i ↦ integrable_geomMeasure_of_bdd (hv_bdd k i),
      fun k ↦ by
        rw [herr2 k]; exact integrable_geomMeasure_of_bdd (C := 10000) fun n ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]; exact hestX_sq_le k n,
      fun k ↦ by
        rw [herr1 k]; exact integrable_geomMeasure_of_bdd (C := 100) fun n ↦ by
          rw [abs_abs]; exact hestX_bdd k n,
      fun k ↦ integrable_geomMeasure_of_bdd (C := 4) fun n ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; have := hdiff_le k n
        nlinarith [norm_nonneg (z (k + 1) n - z k n)],
      fun k ↦ integrable_geomMeasure_of_bdd (C := 2) fun n ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]; exact hdiff_le k n,
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun _ ↦ ?_⟩
    · rw [herr2 k]
      have hm := hcond_le k (fun ω ↦ estX k ω ^ 2) (vUpsilon 1 v k) 10000
        (fun n ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hestX_sq_le k n)
        (fun n ↦ by rw [hUps_eq k]; dsimp only; split_ifs <;> norm_num)
        (fun n hn ↦ by rw [hUps_eq k]; simp [hn]) (fun ω ↦ by
          rw [hUps_eq k]; dsimp only; split_ifs with hk
          · exact hestX_sq_le k ω
          · simp [estX, show ¬ (k < ω) by omega, show k ≠ ω by omega])
      filter_upwards [hm, hce_d_nn k] with ω hω hd; linarith [nonneg_vr_quad_term z k hd]
    · rw [herr1 k]
      have hm := hcond_le k (fun ω ↦ |estX k ω|) (vGamma 1 v k) 100
        (fun n ↦ by rw [abs_abs]; exact hestX_bdd k n)
        (fun n ↦ by rw [hGam_eq k]; dsimp only; split_ifs <;> norm_num)
        (fun n hn ↦ by rw [hGam_eq k]; simp [hn]) (fun ω ↦ by
          rw [hGam_eq k]; dsimp only; split_ifs with hk
          · exact hestX_bdd k ω
          · simp [estX, show ¬ (k < ω) by omega, show k ≠ ω by omega])
      filter_upwards [hm] with ω hω; simpa using hω
    · rw [hUps_eq (k + 1)]
      filter_upwards [condExp_ite_succ_tail k 10000, hce_d_nn k] with ω hω hd
      rw [hω, hUps_eq k]; dsimp only; have hnn := nonneg_vr_quad_term z k hd; split_ifs <;> linarith
    · rw [show (fun k ↦ ∫ ω, vUpsilon 1 v k ω ∂geomMeasure) = fun k ↦ 10000 * (2 : ℝ)⁻¹ ^ k by
          ext k; rw [hUps_eq k, integral_geomMeasure_ite_tail],
        show (fun k ↦ ∫ ω, vGamma 1 v k ω ∂geomMeasure) = fun k ↦ 100 * (2 : ℝ)⁻¹ ^ k by
          ext k; rw [hGam_eq k, integral_geomMeasure_ite_tail]]
      have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
      exact ⟨by simpa using hlim.const_mul 10000, by simpa using hlim.const_mul 100⟩
  have hz_ne : ∀ k ω, k ≤ ω → (z k ω).fst ≠ 0 := fun k ω hk ↦ by
    dsimp only [z, x]; rw [mkBlock_fst, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]; positivity
  have hobj_eq : ∀ k, (fun ω ↦ (P.fullObj (z k ω)).toReal) =
      fun ω ↦ if k ≤ ω then (1 / 2 : ℝ) + (2 : ℝ)⁻¹ ^ (k + 10) else 0 := fun k ↦ by
    ext ω; rw [erratum3_fullObj_eq, EReal.toReal_coe]
    dsimp only [z]; rw [mkBlock_fst, abs_of_nonneg (hx_nn k ω)]
  have hobj_int : ∀ k, ∫ ω, (P.fullObj (z k ω)).toReal ∂geomMeasure =
      ((1 / 2 : ℝ) + (2 : ℝ)⁻¹ ^ (k + 10)) * (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    rw [hobj_eq k, integral_geomMeasure_ite_tail]
  have hdist_int : ∀ k,
      ∫ ω, subgradDist P.fullObj (z k ω) ∂geomMeasure = (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    have heq : (fun ω ↦ subgradDist P.fullObj (z k ω)) = fun ω ↦ if k ≤ ω then (1 : ℝ) else 0 := by
      ext ω; rw [erratum3_fullObj_eq]; split_ifs with hk
      · have ⟨hcd, hfd⟩ := contDiffAt_abs_fst (hz_ne k ω hk)
        rw [subgradDist_def, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd,
          Metric.infDist_singleton, dist_zero_left, hfd]; split_ifs <;> simp [opNorm_fstL]
      · rw [show z k ω = 0 from WithLp.ofLp_injective 2 (by ext <;> simp [z, x, hk])]
        exact subgradDist_eq_zero_of_zero_mem
          (VariationalAnalysis.zero_mem_limitingSubdiff_of_isMinOn
            (EReal.coe_ne_bot _) (EReal.coe_ne_top _) Filter.univ_mem fun _ _ ↦ by simp)
    rw [heq, integral_geomMeasure_ite_tail, one_mul]
  have hobj0 : ∫ _, (P.fullObj 0).toReal ∂geomMeasure = 0 := by
    rw [show (P.fullObj 0).toReal = 0 by rw [erratum3_fullObj_eq]; simp]; simp
  refine ⟨P, zeroSchedule, geomMeasure, tailFiltration, z, estX, estY, v, inferInstance, hrun, hvr,
    ⟨zero_lt_one, fun _ _ ↦ ⟨by norm_num [P, erratum3Problem, mkQuadProblem],
      by norm_num [P, erratum3Problem, mkQuadProblem],
      by norm_num [P, erratum3Problem, mkQuadProblem]⟩⟩,
    by norm_num [zeroSchedule], erratum_hθ, fun k ω ↦ by rw [hz_norm]; exact hx_le1 k ω,
    fun k ↦ integrable_geomMeasure_of_bdd (C := 1) fun ω ↦ by
      rw [congr_fun (hobj_eq k) ω]; split_ifs with hk
      · rw [abs_of_nonneg (by positivity)]; simpa [x, hk] using hx_le1 k ω
      · norm_num,
    fun z₀ ϑ hϑ ↦ by
      rw [hasKLExponentAt_iff_exists_rpow_le_norm, erratum3_fullObj_eq]
      refine ⟨hϑ, EReal.coe_ne_bot _, EReal.coe_ne_top _, Set.univ, Filter.univ_mem, 1, zero_lt_one,
        1, zero_lt_one, fun w _ _ _ hval ξ hξ ↦ ?_⟩
      simp only [EReal.toReal_coe, Set.mem_Ioo] at hval ⊢
      have hw_ne : w.fst ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hval; linarith [abs_nonneg z₀.fst]
      rw [norm_eq_one_of_mem_limitingSubdiff_abs_fst hw_ne hξ, mul_one]
      exact Real.rpow_le_one (by linarith) (by linarith) hϑ.1,
    fun k ↦ lt_of_lt_of_le (by rw [geomMeasure_tail]; exact ENNReal.pow_pos (by simp) k)
      (measure_mono fun ω hω h0 ↦ by
        rw [erratum3_fullObj_eq] at h0
        have := norm_eq_one_of_mem_limitingSubdiff_abs_fst (hz_ne k ω hω) h0; norm_num at this),
    fun ω ↦ tendsto_atTop_of_eventually_const (i₀ := ω + 1) fun k hk ↦
      WithLp.ofLp_injective 2 (by ext <;> simp [z, x, show ¬ (k ≤ ω) by omega]),
    hobj0, fun k ↦ by
      rw [hobj_int k]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k,
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (k + 10)],
    fun ⟨m, hm⟩ ↦ by
      have h1 := hm m le_rfl; rw [hobj0, hobj_int m] at h1
      have : (0 : ℝ) < ((1 / 2 : ℝ) + (2 : ℝ)⁻¹ ^ (m + 10)) * (2 : ℝ)⁻¹ ^ m := by positivity
      linarith,
    fun η φ hφ Φ_seq hmono hΦ_lim m ↦ ?_⟩
  have hΦ_nonpos : ∀ k, Φ_seq k ≤ 0 := fun k ↦ hmono.ge_of_tendsto hΦ_lim k
  let t : ℕ → ℝ := fun k ↦ (∫ ω, (P.fullObj (z k ω)).toReal ∂geomMeasure) - Φ_seq k
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by
    dsimp only [t]; rw [hobj_int k]
    have : (0 : ℝ) < ((1 / 2 : ℝ) + (2 : ℝ)⁻¹ ^ (k + 10)) * (2 : ℝ)⁻¹ ^ k := by positivity
    linarith [hΦ_nonpos k]
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    have hs : Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂geomMeasure) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ by rw [hobj_int k]; positivity) (fun k ↦ by
        rw [hobj_int k]; have h1 := hx_le1 k k; simp only [x, le_rfl, ↓reduceIte] at h1
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k])
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
    simpa [t] using hs.sub hΦ_lim
  have hφ_lim : Tendsto (fun k ↦ φ (t k)) atTop (𝓝 0) := by
    have h2 := (hφ.continuousOn.continuousWithinAt (Set.left_mem_Ico.mpr hφ.eta_pos)).tendsto
    rw [hφ.map_zero] at h2
    exact h2.comp (tendsto_nhdsWithin_iff.mpr ⟨ht_lim, by
      filter_upwards [ht_lim.eventually (Iio_mem_nhds hφ.eta_pos)] with k hk
      exact ⟨(ht_pos k).le, hk⟩⟩)
  obtain ⟨k, htk_lt, hφk_lt, hkm⟩ := ((ht_lim.eventually (Iio_mem_nhds hφ.eta_pos)).and
    ((hφ_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_gt_atTop m))).exists
  refine ⟨k, hkm, ?_⟩
  have hmul_le : deriv φ (t k) * t k ≤ φ (t k) := by
    simpa [hφ.map_zero] using hφ.mul_sub_le_sub le_rfl (ht_pos k).le htk_lt (ht_pos k)
  have hd_le : ∫ ω, subgradDist P.fullObj (z k ω) ∂geomMeasure ≤ 2 * t k := by
    rw [hdist_int k]; dsimp only [t]; rw [hobj_int k]
    nlinarith [hΦ_nonpos k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k,
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (k + 10)]
  have hderiv_pos : 0 < deriv φ (t k) := hφ.deriv_pos ⟨ht_pos k, htk_lt⟩
  change deriv φ (t k) * (∫ ω, subgradDist P.fullObj (z k ω) ∂geomMeasure) < 1; nlinarith

/-! ### 4. Counterexample 4: Theorem 4.1(i) `(3.16)` with `Δ_{p,q}` Omitting `φ` -/

private lemma hasFDerivAt_quadX (z : BlockSpace ℝ ℝ) :
    HasFDerivAt (fun w : BlockSpace ℝ ℝ ↦ (1 / 2 : ℝ) * w.fst ^ 2)
      (InnerProductSpace.toDual ℝ (BlockSpace ℝ ℝ) (mkBlock z.fst 0)) z := by
  refine ((hasGradientAt_quad 1 z.fst).hasFDerivAt.comp z
    (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
  ext v; simp [WithLp.fstL_apply, toDual_apply_apply, WithLp.prod_inner_apply]

private noncomputable def erratum4Problem : StandingAssumptions 1 ℝ ℝ :=
  mkQuadProblem (by decide) 100 (by norm_num) (fun _ ↦ 0) (fun _ ↦ EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩ lowerSemicontinuous_const
    (fun _ x _ ↦ (1 / 2 : ℝ) * x ^ 2) (fun _ x _ ↦ x) (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ z ↦ hasFDerivAt_quadX z)
    (fun z ↦ by
      rw [compositeObj_def, finiteSumCoupling_def, zero_add, add_zero, Fin.sum_univ_one]
      simp only [Nat.cast_one, div_one, one_mul, EReal.coe_nonneg]; positivity)
    (fun _ _ _ _ ↦ by simp) (fun _ ↦ zero_le_one) (fun _ _ _ _ ↦ by simp) (fun _ ↦ le_rfl)
    (fun _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ z₁ _ z₂ _ ↦ by
      have hsq : ‖mkBlock z₁.fst (0 : ℝ) - mkBlock z₂.fst 0‖ ^ 2 = ‖z₁.fst - z₂.fst‖ ^ 2 := by
        simp [norm_block_sub_sq]
      rw [show ‖mkBlock z₁.fst (0 : ℝ) - mkBlock z₂.fst 0‖ = ‖z₁.fst - z₂.fst‖ by
        nlinarith [norm_nonneg (mkBlock z₁.fst (0 : ℝ) - mkBlock z₂.fst 0),
          norm_nonneg (z₁.fst - z₂.fst)], one_mul]
      exact norm_fst_le_block (z₁ - z₂)⟩)

private lemma erratum4_fullObj_eq :
    erratum4Problem.fullObj = fun w : BlockSpace ℝ ℝ ↦ (((1 / 2 : ℝ) * w.fst ^ 2 : ℝ) : EReal) := by
  ext w; rw [StandingAssumptions.fullObj_def, compositeObj_def, StandingAssumptions.fullH_def,
    finiteSumCoupling_def]; simp [erratum4Problem, mkQuadProblem]

private lemma erratum4_limitingSubdiff_eq (z : BlockSpace ℝ ℝ) :
    VariationalAnalysis.limitingSubdiff erratum4Problem.fullObj z =
      {InnerProductSpace.toDual ℝ (BlockSpace ℝ ℝ) (mkBlock z.fst 0)} := by
  rw [erratum4_fullObj_eq]
  have hcd : ContDiff ℝ 1 (fun w : BlockSpace ℝ ℝ ↦ (1 / 2 : ℝ) * w.fst ^ 2) := by
    simpa [erratum4Problem, mkQuadProblem] using erratum4Problem.contDiff_fullH
  rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcd.contDiffAt,
    (hasFDerivAt_quadX z).fderiv]

private lemma sum_Icc_geom_diff (r : ℝ) (m i : ℕ) (hmi : m ≤ i) :
    ∑ k ∈ Finset.Icc m i, (1 - r) * r ^ k = r ^ m - r ^ (i + 1) := by
  induction i, hmi using Nat.le_induction with
  | base => simp [pow_succ]; ring
  | succ j hmj ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring

private lemma erratum4_eq316_violated {x₀ K₃ : ℝ} {z : ℕ → Unit → BlockSpace ℝ ℝ}
    {v : ℕ → Fin 1 → Unit → ℝ} (hx₀_pos : 0 < x₀) (hK₃_pos : 0 < K₃)
    (hK₃CΨx₀ : K₃ * ((1 / 2 : ℝ) +
      lyapC1 1 zeroSchedule.α₁ zeroSchedule.α₂ (1 / 100) (1 / 100) (1 / 2)
        zeroSchedule.γ₁ zeroSchedule.γ₂ 1 +
      lyapC2 1 zeroSchedule.α₂ (1 / 100) (1 / 100) (1 / 2) zeroSchedule.γ₁ zeroSchedule.γ₂ 1 +
      lyapC3 1 (1 / 100) (1 / 100) (1 / 2) zeroSchedule.γ₁ zeroSchedule.γ₂ 1) * x₀ < 1 / 100)
    (hz_eq : ∀ k, z k () = mkBlock (x₀ * (99 / 100 : ℝ) ^ k) 0) (hv_eq : ∀ k i ω, v k i ω = 0)
    (hΨ_low : ∀ k, 0 ≤ lyapunovSeq erratum4Problem zeroSchedule 1 z 1 v (1 / 100) (1 / 100)
      (1 / 2) 1 k ()) (m : ℕ) :
    ∃ i > m,
      let Ψ := lyapunovSeq erratum4Problem zeroSchedule 1 z 1 v (1 / 100) (1 / 100) (1 / 2) 1
      let d (t : ℤ) := ‖histAt (fun l ↦ z l ()) t - histAt (fun l ↦ z l ()) (t - 1)‖
      d m + d ((m : ℤ) - 1) + d ((m : ℤ) - 2) + d ((m : ℤ) - 3) +
          K₃ * (Ψ m () - Ψ (i + 1) ()) <
        (∑ k ∈ Finset.Icc m i, ‖z (k + 1) () - z k ()‖) + (∑ k ∈ Finset.Icc m i, d k) +
        (∑ k ∈ Finset.Icc m i, d ((k : ℤ) - 1)) + (∑ k ∈ Finset.Icc m i, d ((k : ℤ) - 2)) := by
  have ⟨hC1_nn, hC2_nn, hC3_nn⟩ := lyapC_nonneg (L := 1) (α₁ := zeroSchedule.α₁)
    (α₂ := zeroSchedule.α₂) (V₁ := 1 / 100) (V_Υ := 1 / 100) (ρ := 1 / 2)
    (γ₁ := zeroSchedule.γ₁) (γ₂ := zeroSchedule.γ₂) (ε := 1)
    zero_lt_one le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) zero_le_one
  set C_Ψ := (1 / 2 : ℝ) +
    lyapC1 1 zeroSchedule.α₁ zeroSchedule.α₂ (1 / 100) (1 / 100) (1 / 2)
      zeroSchedule.γ₁ zeroSchedule.γ₂ 1 +
    lyapC2 1 zeroSchedule.α₂ (1 / 100) (1 / 100) (1 / 2) zeroSchedule.γ₁ zeroSchedule.γ₂ 1 +
    lyapC3 1 (1 / 100) (1 / 100) (1 / 2) zeroSchedule.γ₁ zeroSchedule.γ₂ 1
  let r : ℝ := 99 / 100
  let d : ℤ → ℝ := fun t ↦ ‖histAt (fun l ↦ z l ()) t - histAt (fun l ↦ z l ()) (t - 1)‖
  have hstep : ∀ k : ℕ, ‖z (k + 1) () - z k ()‖ = x₀ * ((1 - r) * r ^ k) := fun k ↦ by
    have hsq : ‖z (k + 1) () - z k ()‖ ^ 2 = (x₀ * ((1 - r) * r ^ k)) ^ 2 := by
      rw [norm_block_sub_sq, hz_eq (k + 1), hz_eq k]
      simp only [mkBlock_fst, mkBlock_snd, sub_self, norm_zero, Real.norm_eq_abs, sq_abs, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      dsimp only [r]; rw [pow_succ]; ring
    nlinarith [norm_nonneg (z (k + 1) () - z k ()),
      show (0 : ℝ) ≤ x₀ * ((1 - r) * r ^ k) by dsimp [r]; positivity]
  have hd_le : ∀ j : ℕ, j ≤ 3 → d ((m : ℤ) - j) ≤ (1 / 100 : ℝ) * (100 / 99 : ℝ) ^ 4 * x₀ * r ^ m :=
    fun j hj ↦ by
      dsimp only [d]; by_cases hmj : (m : ℤ) - j ≤ 0
      · rw [histAt_of_nonpos _ hmj, histAt_of_nonpos _ (by omega), sub_self, norm_zero]
        dsimp [r]; positivity
      · set a : ℕ := ((m : ℤ) - j - 1).toNat
        rw [show (m : ℤ) - j - 1 = (a : ℤ) by omega,
          show (m : ℤ) - j = ((a + 1 : ℕ) : ℤ) by omega, histAt_natCast, histAt_natCast, hstep a]
        have h1 : r ^ (a + 4) ≤ r ^ m :=
          pow_le_pow_of_le_one (by norm_num [r]) (by norm_num [r]) (by omega)
        have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ (100 / 99 : ℝ) ^ 4)
        have hlhs : (100 / 99 : ℝ) ^ 4 * r ^ (a + 4) = r ^ a := by
          rw [pow_add, mul_comm (r ^ a), ← mul_assoc, show (100 / 99 : ℝ) ^ 4 * r ^ 4 = 1 by
            dsimp [r]; norm_num, one_mul]
        rw [show 1 - r = 1 / 100 by dsimp [r]; norm_num]; nlinarith [hx₀_pos]
  obtain ⟨N, hN_pos, hN_lt⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [r]) (by norm_num [r] : r < 1)).comp
      (tendsto_add_atTop_nat 1)).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  refine ⟨m + N, by omega, ?_⟩; intro Ψ _
  change d m + d ((m : ℤ) - 1) + d ((m : ℤ) - 2) + d ((m : ℤ) - 3) +
      K₃ * (Ψ m () - Ψ (m + N + 1) ()) <
    (∑ k ∈ Finset.Icc m (m + N), ‖z (k + 1) () - z k ()‖) + (∑ k ∈ Finset.Icc m (m + N), d k) +
    (∑ k ∈ Finset.Icc m (m + N), d ((k : ℤ) - 1)) + (∑ k ∈ Finset.Icc m (m + N), d ((k : ℤ) - 2))
  have hsum1 : ∑ k ∈ Finset.Icc m (m + N), ‖z (k + 1) () - z k ()‖ =
      x₀ * r ^ m * (1 - r ^ (N + 1)) := by
    simp_rw [hstep]
    rw [← Finset.mul_sum, sum_Icc_geom_diff r m (m + N) (Nat.le_add_right m N),
      show m + N + 1 = m + (N + 1) by omega, pow_add]; ring
  have hpos : (0 : ℝ) < x₀ * r ^ m := by dsimp [r]; positivity
  have hb0 : d m ≤ (1 / 100 : ℝ) * (100 / 99 : ℝ) ^ 4 * x₀ * r ^ m := by
    simpa using hd_le 0 (by omega)
  have hb1 : d ((m : ℤ) - 1) ≤ (1 / 100 : ℝ) * (100 / 99 : ℝ) ^ 4 * x₀ * r ^ m := by
    simpa using hd_le 1 (by omega)
  have hb2 : d ((m : ℤ) - 2) ≤ (1 / 100 : ℝ) * (100 / 99 : ℝ) ^ 4 * x₀ * r ^ m := by
    simpa using hd_le 2 (by omega)
  have hb3 : d ((m : ℤ) - 3) ≤ (1 / 100 : ℝ) * (100 / 99 : ℝ) ^ 4 * x₀ * r ^ m := by
    simpa using hd_le 3 (by omega)
  have hcoeff : (1 / 100 : ℝ) * (100 / 99 : ℝ) ^ 4 ≤ 1 := by norm_num
  have hΨ_up : Ψ m () ≤ C_Ψ * (x₀ * r ^ m) ^ 2 := by
    dsimp only [Ψ]; rw [lyapunovSeq_def, erratum4_fullObj_eq, hz_eq m]; dsimp only [C_Ψ]
    rw [EReal.toReal_coe, mkBlock_fst, vUpsilon_def, Fin.sum_univ_one, hv_eq, zero_pow two_ne_zero,
      mul_zero, add_zero]
    have hsq : ∀ t : ℤ, d t ≤ (1 / 100 : ℝ) * (100 / 99 : ℝ) ^ 4 * x₀ * r ^ m →
        d t ^ 2 ≤ (x₀ * r ^ m) ^ 2 := fun t ht ↦
      pow_le_pow_left₀ (norm_nonneg _) (ht.trans (by nlinarith)) 2
    have h0 := hsq m hb0; have h1 := hsq ((m : ℤ) - 1) hb1; have h2 := hsq ((m : ℤ) - 2) hb2
    simp only [d, sub_sub, show (1 : ℤ) + 1 = 2 by norm_num,
      show (2 : ℤ) + 1 = 3 by norm_num] at h0 h1 h2; nlinarith
  have hK3Δ : K₃ * (Ψ m () - Ψ (m + N + 1) ()) ≤ (1 / 100 : ℝ) * x₀ * r ^ m := by
    have h1 : (K₃ * C_Ψ * x₀) * (x₀ * r ^ m) * r ^ m ≤ (1 / 100 : ℝ) * (x₀ * r ^ m) * r ^ m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₃CΨx₀.le hpos.le)
        (by dsimp [r]; positivity)
    have h2 : (1 / 100 : ℝ) * (x₀ * r ^ m) * r ^ m ≤ (1 / 100 : ℝ) * (x₀ * r ^ m) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num [r]) (by norm_num [r])) (by positivity)
    nlinarith [hΨ_low (m + N + 1)]
  dsimp only [Function.comp_apply] at hN_lt
  have h4lt : 4 * ((1 / 100 : ℝ) * (100 / 99 : ℝ) ^ 4) + 1 / 100 < 1 / 2 := by norm_num
  have hnn : ∀ g : ℕ → ℤ, 0 ≤ ∑ k ∈ Finset.Icc m (m + N), d (g k) :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [hsum1]
  nlinarith [hnn (fun k ↦ (k : ℤ)), hnn (fun k ↦ (k : ℤ) - 1), hnn (fun k ↦ (k : ℤ) - 2)]

/-- **Counterexample to Erratum 4 (Theorem 4.1(i) `(3.16)` with `Δ_{p,q}` omitting `φ`)**:
on the deterministic quadratic problem `Φ(x, y) = (1 / 2) * x²` with KŁ exponent `1 / 2` at `0`,
zero inertia, and exact Bregman gradient descent `x_k = x₀ * (99 / 100) ^ k` (`x₀ > 0` explicit),
all hypotheses of Theorem 4.1 hold and `z_k` is never critical, yet for every `m : ℕ` there exists
`i > m` for which the four-sum left-hand side of `(3.16)` strictly exceeds the right-hand side
evaluated with `Δ_{m, i+1} = 𝔼[Ψ_m] - 𝔼[Ψ_{i+1}]` (omitting the desingularizing function `φ`). -/
theorem counterexample_theorem41_eq316_without_phi :
    ∃ (P : StandingAssumptions 1 ℝ ℝ) (sched : InertialSchedule) (μ : Measure Unit)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (z : ℕ → Unit → BlockSpace ℝ ℝ) (estX estY : ℕ → Unit → ℝ) (v : ℕ → Fin 1 → Unit → ℝ),
      IsProbabilityMeasure μ ∧
      IsSTiBPALMRun P sched ℱ z estX estY ∧
      IsVarianceReducedEstimator P sched ℱ μ z estX estY 1 v (1 / 100) 0 (1 / 100) (1 / 2) ∧
      Assumption41 P z 1 ∧
      0 < 10 * ((1 / 100 : ℝ) + (1 / 100) / (1 / 2)) +
        4 * 1 ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2) ∧
      1 + 2 * sched.α₁ + 2 * sched.α₂ +
        2 * Real.sqrt (10 * ((1 / 100 : ℝ) + (1 / 100) / (1 / 2)) +
          4 * 1 ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2)) + 6 * 1 < min P.θ₁ P.θ₂ ∧
      (∀ k ω, ‖z k ω‖ ≤ 1) ∧
      (∀ k, Integrable (fun ω ↦ (P.fullObj (z k ω)).toReal) μ) ∧
      HasKLExponentAt P.fullObj 0 (1 / 2) ∧
      (∀ k ω, (0 : BlockSpace ℝ ℝ →L[ℝ] ℝ) ∉
        VariationalAnalysis.limitingSubdiff P.fullObj (z k ω)) ∧
      (∀ ω, Tendsto (fun k ↦ z k ω) atTop (𝓝 0)) ∧
      ∀ m : ℕ, ∃ i > m,
        let p := subgradBoundConst 1 1 P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ 0
        let K₁ := p + 2 * Real.sqrt ((1 : ℝ) * (1 / 100)) / (1 / 2)
        let κ := lyapKappa (min P.θ₁ P.θ₂) 1 sched.α₁ sched.α₂ (1 / 100) (1 / 100) (1 / 2)
          sched.γ₁ sched.γ₂ 1
        let Z := lyapZ 1 (1 / 100) (1 / 100) (1 / 2) sched.γ₁ sched.γ₂ 1
        let K₂ := min κ (min 1 Z)
        let K₃ := 4 * K₁ / K₂
        let Ψ := lyapunovSeq P sched 1 z 1 v (1 / 100) (1 / 100) (1 / 2) 1
        let Δ := (∫ ω, Ψ m ω ∂μ) - (∫ ω, Ψ (i + 1) ω ∂μ)
        let lhs :=
          (∑ k ∈ Finset.Icc m i, ∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ) +
          (∑ k ∈ Finset.Icc m i, ∫ ω,
            ‖histAt (fun l ↦ z l ω) k - histAt (fun l ↦ z l ω) ((k : ℤ) - 1)‖ ∂μ) +
          (∑ k ∈ Finset.Icc m i, ∫ ω,
            ‖histAt (fun l ↦ z l ω) ((k : ℤ) - 1) - histAt (fun l ↦ z l ω) ((k : ℤ) - 2)‖ ∂μ) +
          (∑ k ∈ Finset.Icc m i, ∫ ω,
            ‖histAt (fun l ↦ z l ω) ((k : ℤ) - 2) - histAt (fun l ↦ z l ω) ((k : ℤ) - 3)‖ ∂μ)
        let rhs :=
          Real.sqrt (∫ ω, ‖histAt (fun l ↦ z l ω) m -
            histAt (fun l ↦ z l ω) ((m : ℤ) - 1)‖ ^ 2 ∂μ) +
          Real.sqrt (∫ ω, ‖histAt (fun l ↦ z l ω) ((m : ℤ) - 1) -
            histAt (fun l ↦ z l ω) ((m : ℤ) - 2)‖ ^ 2 ∂μ) +
          Real.sqrt (∫ ω, ‖histAt (fun l ↦ z l ω) ((m : ℤ) - 2) -
            histAt (fun l ↦ z l ω) ((m : ℤ) - 3)‖ ^ 2 ∂μ) +
          Real.sqrt (∫ ω, ‖histAt (fun l ↦ z l ω) ((m : ℤ) - 3) -
            histAt (fun l ↦ z l ω) ((m : ℤ) - 4)‖ ^ 2 ∂μ) +
          (2 * Real.sqrt 1 / (K₁ * (1 / 2))) *
            Real.sqrt (∫ ω, vUpsilon 1 v (m - 1) ω ∂μ) +
          K₃ * Δ
        rhs < lhs := by
  let P := erratum4Problem; let μ : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  let r : ℝ := 99 / 100
  let p := subgradBoundConst 1 1 P.η₁ P.η₂ zeroSchedule.γ₁ zeroSchedule.γ₂
    zeroSchedule.α₁ zeroSchedule.α₂ 0
  let K₁ := p + 2 * Real.sqrt ((1 : ℝ) * (1 / 100)) / (1 / 2)
  let κ := lyapKappa (min P.θ₁ P.θ₂) 1 zeroSchedule.α₁ zeroSchedule.α₂ (1 / 100) (1 / 100) (1 / 2)
    zeroSchedule.γ₁ zeroSchedule.γ₂ 1
  let Z := lyapZ 1 (1 / 100) (1 / 100) (1 / 2) zeroSchedule.γ₁ zeroSchedule.γ₂ 1
  let K₃ := 4 * K₁ / min κ (min 1 Z)
  let C_Ψ := (1 / 2 : ℝ) +
    lyapC1 1 zeroSchedule.α₁ zeroSchedule.α₂ (1 / 100) (1 / 100) (1 / 2)
      zeroSchedule.γ₁ zeroSchedule.γ₂ 1 +
    lyapC2 1 zeroSchedule.α₂ (1 / 100) (1 / 100) (1 / 2) zeroSchedule.γ₁ zeroSchedule.γ₂ 1 +
    lyapC3 1 (1 / 100) (1 / 100) (1 / 2) zeroSchedule.γ₁ zeroSchedule.γ₂ 1
  have hK₃_pos : 0 < K₃ := div_pos (by
    have : 0 < K₁ := by
      dsimp only [K₁, p]; rw [subgradBoundConst_def]
      simp only [P, erratum4Problem, mkQuadProblem, zeroSchedule]; positivity
    positivity) (lt_min (lyapKappa_pos erratum_hθ)
      (lt_min zero_lt_one (lyapZ_pos (by norm_num) (by norm_num) (by norm_num) zero_lt_one)))
  have hCΨ_pos : 0 < C_Ψ := by
    have ⟨h1, h2, h3⟩ := lyapC_nonneg (L := 1) (α₁ := zeroSchedule.α₁) (α₂ := zeroSchedule.α₂)
      (V₁ := 1 / 100) (V_Υ := 1 / 100) (ρ := 1 / 2) (γ₁ := zeroSchedule.γ₁)
      (γ₂ := zeroSchedule.γ₂) (ε := 1) zero_lt_one le_rfl le_rfl (by norm_num) (by norm_num)
      (by norm_num) zero_le_one
    dsimp only [C_Ψ]; linarith
  let x₀ : ℝ := (100 * K₃ * C_Ψ + 1)⁻¹
  have hx₀_pos : 0 < x₀ := inv_pos.mpr (by positivity)
  have hx₀_le1 : x₀ ≤ 1 := by dsimp only [x₀]; rw [inv_le_one₀ (by positivity)]; nlinarith
  have hK₃CΨx₀ : K₃ * C_Ψ * x₀ < 1 / 100 := by
    dsimp only [x₀]; rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < 100 * K₃ * C_Ψ + 1)]; linarith
  let x : ℕ → ℝ := fun k ↦ x₀ * r ^ k
  let z : ℕ → Unit → BlockSpace ℝ ℝ := fun k _ ↦ mkBlock (x k) 0
  let estX : ℕ → Unit → ℝ := fun k _ ↦ x k
  let estY : ℕ → Unit → ℝ := fun _ _ ↦ 0; let v : ℕ → Fin 1 → Unit → ℝ := fun _ _ _ ↦ 0
  have hx_pos : ∀ k, 0 < x k := fun k ↦ by dsimp [x, r]; positivity
  have hfullHX : ∀ a b, P.fullGradHX a b = a := fun a _ ↦ by
    rw [StandingAssumptions.fullGradHX_def]; simp [P, erratum4Problem, mkQuadProblem]
  have hfullHY : ∀ a b, P.fullGradHY a b = 0 := fun _ _ ↦ by
    rw [StandingAssumptions.fullGradHY_def]; simp [P, erratum4Problem, mkQuadProblem]
  have hrun : IsSTiBPALMRun P zeroSchedule ℱ z estX estY := by
    refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ EReal.coe_ne_top _, fun _ _ ↦ EReal.coe_ne_top _,
      fun k ω x' _ ↦ ?_, fun k ω y' _ ↦ ?_⟩
    · change stibpalmXObj P zeroSchedule (fun m ↦ (z m ω).fst) (estX k ω) k (z (k + 1) ω).fst ≤
        stibpalmXObj P zeroSchedule (fun m ↦ (z m ω).fst) (estX k ω) k x'
      rw [stibpalmXObj_def, stibpalmXObj_def]
      simp only [P, erratum4Problem, mkQuadProblem, zeroSchedule, Pi.zero_apply, z, mkBlock_fst,
        estX, zero_mul, add_zero, zero_add, RCLike.inner_apply, conj_trivial,
        bregmanDivergence_quad, EReal.coe_le_coe_iff]
      rw [show x (k + 1) = (99 / 100 : ℝ) * x k by dsimp [x, r]; rw [pow_succ]; ring]
      nlinarith [sq_nonneg (x' - (99 / 100 : ℝ) * x k)]
    · change stibpalmYObj P zeroSchedule (fun m ↦ (z m ω).snd) (estY k ω) k (z (k + 1) ω).snd ≤
        stibpalmYObj P zeroSchedule (fun m ↦ (z m ω).snd) (estY k ω) k y'
      rw [stibpalmYObj_def, stibpalmYObj_def]
      simp only [P, erratum4Problem, mkQuadProblem, zeroSchedule, Pi.zero_apply, z, mkBlock_snd,
        estY, zero_mul, add_zero, zero_add, RCLike.inner_apply, conj_trivial,
        bregmanDivergence_quad, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg y']
  have hd_nn : ∀ k, (0 : Unit → ℝ) ≤ᵐ[μ] μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] := fun _ ↦
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hvr : IsVarianceReducedEstimator P zeroSchedule ℱ μ z estX estY 1 v
      (1 / 100) 0 (1 / 100) (1 / 2) := by
    refine ⟨by norm_num, le_rfl, by norm_num, ⟨by norm_num, by norm_num⟩, fun _ _ _ ↦ le_rfl,
      fun _ _ ↦ stronglyMeasurable_const, fun _ _ ↦ Integrable.of_finite,
      fun _ _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite,
      fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun k ↦ ?_, fun k ↦ ?_,
      fun k ↦ ?_, fun _ ↦ by simp [vUpsilon_def, vGamma_def, v]⟩
    · rw [show (fun ω : Unit ↦
          ‖estX k ω - P.fullGradHX (extrapX zeroSchedule (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ^ 2 +
          ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst
            (extrapY zeroSchedule (fun m ↦ (z m ω).snd) k)‖ ^ 2) = 0 by
        ext; rw [hfullHX, hfullHY]; simp [extrapX_def, zeroSchedule, estX, estY, z], condExp_zero]
      filter_upwards [hd_nn k] with ω hω
      rw [vUpsilon_def, Fin.sum_univ_one]; simp only [v, Pi.zero_apply]
      linarith [nonneg_vr_quad_term z k hω]
    · rw [show (fun ω : Unit ↦
          ‖estX k ω - P.fullGradHX (extrapX zeroSchedule (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ +
          ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst
            (extrapY zeroSchedule (fun m ↦ (z m ω).snd) k)‖) = 0 by
        ext; rw [hfullHX, hfullHY]; simp [extrapX_def, zeroSchedule, estX, estY, z], condExp_zero]
      exact Eventually.of_forall fun _ ↦ by simp [vGamma_def, v]
    · rw [show vUpsilon 1 v (k + 1) = 0 by ext; simp [vUpsilon_def, v], condExp_zero]
      filter_upwards [hd_nn k] with ω hω
      rw [vUpsilon_def, Fin.sum_univ_one]; simp only [v, Pi.zero_apply]
      linarith [nonneg_vr_quad_term z k hω]
  have hz_norm : ∀ k, ‖z k ()‖ = x k := fun k ↦ by
    rw [show z k () = mkBlock (x k) 0 from rfl, norm_mkBlock_zero, abs_of_nonneg (hx_pos k).le]
  refine ⟨P, zeroSchedule, μ, ℱ, z, estX, estY, v, inferInstance, hrun, hvr,
    ⟨zero_lt_one, fun _ _ ↦ ⟨by norm_num [P, erratum4Problem, mkQuadProblem],
      by norm_num [P, erratum4Problem, mkQuadProblem],
      by norm_num [P, erratum4Problem, mkQuadProblem]⟩⟩,
    by norm_num [zeroSchedule], erratum_hθ, fun k _ ↦ by
      rw [hz_norm]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hx₀_pos.le).trans
        (by linarith),
    fun _ ↦ Integrable.of_finite, ?_, fun k _ h0 ↦ ?_, fun _ ↦ ?_, fun m ↦ ?_⟩
  · rw [hasKLExponentAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, by rw [erratum4_fullObj_eq]; exact EReal.coe_ne_bot _,
      by rw [erratum4_fullObj_eq]; exact EReal.coe_ne_top _, Set.univ, Filter.univ_mem,
      1, zero_lt_one, 1, zero_lt_one, fun w _ _ _ _ ξ hξ ↦ ?_⟩
    rw [erratum4_limitingSubdiff_eq, Set.mem_singleton_iff] at hξ; subst hξ
    rw [erratum4_fullObj_eq]; dsimp only
    rw [EReal.toReal_coe, EReal.toReal_coe, WithLp.zero_fst, zero_pow two_ne_zero, mul_zero,
      sub_zero, one_mul, (InnerProductSpace.toDual ℝ (BlockSpace ℝ ℝ)).norm_map,
      ← Real.sqrt_eq_rpow, norm_mkBlock_zero, Real.sqrt_le_iff]
    exact ⟨abs_nonneg w.fst, by nlinarith [sq_abs w.fst]⟩
  · rw [erratum4_limitingSubdiff_eq, Set.mem_singleton_iff] at h0
    have h1 := congr_arg (fun f : BlockSpace ℝ ℝ →L[ℝ] ℝ ↦ f (mkBlock 1 0)) h0
    simp only [zero_apply, toDual_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst,
      WithLp.ofLp_snd, mkBlock_fst, mkBlock_snd, RCLike.inner_apply, conj_trivial, mul_zero,
      add_zero, z] at h1; linarith [hx_pos k]
  · rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [hz_norm]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [r])
      (by norm_num [r] : r < 1)).const_mul x₀
  · obtain ⟨i, him, hlt⟩ := erratum4_eq316_violated hx₀_pos hK₃_pos hK₃CΨx₀ (fun _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun k ↦ phiLow_le_lyapunovSeq zero_lt_one (by norm_num) (by norm_num)
        (by norm_num) zero_le_one hrun k ()) m
    refine ⟨i, him, ?_⟩; dsimp only at hlt ⊢
    simp only [μ, integral_dirac, Real.sqrt_sq (norm_nonneg _), vUpsilon_def, Fin.sum_univ_one,
      v, zero_pow two_ne_zero, Real.sqrt_zero, mul_zero, add_zero]
    simpa only [sub_sub, show (1 : ℤ) + 1 = 2 by norm_num,
      show (2 : ℤ) + 1 = 3 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num] using hlt

end Papers.arxiv_2307_05287
