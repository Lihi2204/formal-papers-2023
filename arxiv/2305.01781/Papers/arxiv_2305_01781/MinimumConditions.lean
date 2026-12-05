module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "A method for finding a
   solution to the nonsmooth differential inclusion of a special structure", arXiv:2305.01781,
   https://arxiv.org/abs/2305.01781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01781.Superdifferential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Minimum Conditions for $I(x, z)$ (`arXiv:2305.01781v1`, Theorems 5.2 and 6.2)

Injectivity of `l2ToWeakDual`, necessary and repaired sufficient minimum conditions for $I(x, z)$
(Theorems 5.2 and 6.2), and
`errata_thm52_62_sufficiency_counterexample`.

## Main declarations

* `l2ToWeakDual_injective`: injectivity of `l2ToWeakDual`.
* `thm52_necessity_totalSpecial`, `thm52_necessity_totalSpecialL2`,
  `thm62_necessity_totalGeneral`, `thm62_necessity_totalGeneralL2`: $\overline\partial I = \{0\}$.
* `thm52_repaired_sufficiency`, `thm62_repaired_sufficiency`,
  `errata_thm52_62_sufficiency_counterexample`: repaired $I(x^*, z^*) = 0$ sufficiency & erratum.

## Source correspondence & errata

* `template.tex:435–447, 686–694`: Theorems 5.2 and 6.2.
* `template.tex:443, 692`: printed sufficiency omits `= 0`; refuted by
  `errata_thm52_62_sufficiency_counterexample`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781

/-! ### Injectivity of the weak* $L^2$ pairing and Fermat optimality -/

private noncomputable def phasePairCoordCLM {n : ℕ} (isFst : Bool) (i : Fin n) :
    PhasePair n →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp
    ((if isFst then ContinuousLinearMap.fst ℝ (PhaseVec n) (PhaseVec n)
      else ContinuousLinearMap.snd ℝ (PhaseVec n) (PhaseVec n)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).toContinuousLinearMap)

private lemma phasePairCoordCLM_apply {n : ℕ} (isFst : Bool) (i : Fin n) (p : PhasePair n) :
    phasePairCoordCLM isFst i p = if isFst then phaseFst p i else phaseSnd p i := by
  cases isFst <;> rfl

/-- The canonical $L^2$ pairing
`l2ToWeakDual : IntervalL2 n T →ₗ[ℝ] WeakDual ℝ (StateControlSpace n T)` is injective. -/
theorem l2ToWeakDual_injective {n : ℕ} {T : ℝ} :
    Function.Injective
      (l2ToWeakDual : IntervalL2 n T →ₗ[ℝ] WeakDual ℝ (StateControlSpace n T)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw_ker
  rw [LinearMap.mem_ker] at hw_ker
  rcases le_or_gt T 0 with hT | hT
  · have hμ : volume.restrict (Icc 0 T) = 0 := by
      rw [Measure.restrict_eq_zero, Real.volume_Icc]
      exact ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hT)
    ext1; exact Filter.eventuallyEq_iff_exists_mem.2 ⟨∅, by simp [hμ], fun _ h ↦ h.elim⟩
  have hint_w : IntegrableOn (w : ℝ → PhasePair n) (Icc 0 T) volume :=
    (Lp.memLp w).integrable (by norm_num)
  have hcoord : ∀ (isFst : Bool) (i : Fin n),
      (fun t ↦ phasePairCoordCLM isFst i (w t)) =ᵐ[volume.restrict (Icc 0 T)] 0 := fun isFst i ↦ by
    refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero
      ((phasePairCoordCLM isFst i).integrable_comp hint_w) fun s hs ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hs_ne; · simp
    let φ : ℕ → ℝ → ℝ := fun k t ↦ max 0 (1 - (k + 1 : ℝ) * infDist t s)
    have hφ_c : ∀ k, Continuous (φ k) := fun k ↦
      continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_infDist_pt s)))
    let fc : ℝ → ℝ := fun t ↦ phasePairCoordCLM isFst i (w t)
    have h_int : ∀ k, ∫ t in Icc 0 T, φ k t * fc t = 0 := fun k ↦ by
      let gv : ℝ → PhaseVec n := fun t ↦ φ k t • phaseBasis i
      have hgc : Continuous gv := (hφ_c k).smul continuous_const
      obtain ⟨g, heq⟩ : ∃ g : StateControlSpace n T,
          (fun t ↦ ⟪phaseFst (w t), g.fst t⟫ + ⟪phaseSnd (w t), g.snd t⟫) =
            fun t ↦ φ k t * fc t := by
        cases isFst
        · refine ⟨StateControlSpace.mkPair (fun _ ↦ 0) gv continuousOn_const
            (isPiecewiseContinuousOn_of_continuousOn hgc.continuousOn), ?_⟩
          ext t; rw [StateControlSpace.fst_mkPair, StateControlSpace.snd_mkPair]
          simp [gv, fc, phasePairCoordCLM_apply, inner_smul_right, inner_phaseBasis_right]
        · refine ⟨StateControlSpace.mkPair gv (fun _ ↦ 0) hgc.continuousOn
            (isPiecewiseContinuousOn_const (0 : PhaseVec n) 0 T), ?_⟩
          ext t; rw [StateControlSpace.fst_mkPair, StateControlSpace.snd_mkPair]
          simp [gv, fc, phasePairCoordCLM_apply, inner_smul_right, inner_phaseBasis_right]
      have h0 : l2ToWeakDual w g = 0 := by rw [hw_ker]; rfl
      rw [(Lp.toLp_coeFn w (Lp.memLp w)).symm, l2ToWeakDual_apply_integral hT.le (Lp.memLp w) g,
        intervalIntegral.integral_of_le hT.le, Measure.restrict_congr_set Ioc_ae_eq_Icc, heq] at h0
      exact h0
    have hlim : ∀ t, Tendsto (fun k ↦ φ k t * fc t) atTop (𝓝 (s.indicator fc t)) := fun t ↦ by
      by_cases hts : t ∈ s; · simp [φ, infDist_zero_of_mem hts, hts]
      have hdp : 0 < infDist t s :=
        (infDist_pos_iff_notMem_closure hs_ne).mp (by rwa [hs.closure_eq])
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / infDist t s)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
      have hlt : (K : ℝ) < (k : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hk
      simp [φ, hts, max_eq_left (sub_nonpos.mpr ((div_lt_iff₀ hdp).mp (lt_trans hK hlt)).le)]
    have htend := tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ ‖phasePairCoordCLM isFst i‖ * ‖w t‖)
      (Eventually.of_forall fun k ↦ (hφ_c k).aestronglyMeasurable.mul
        ((phasePairCoordCLM isFst i).continuous.comp_aestronglyMeasurable
          (Lp.memLp w).aestronglyMeasurable))
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun t ↦ by
        change ‖φ k t * fc t‖ ≤ _; rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one
          (sub_le_self 1 (mul_nonneg (by positivity) infDist_nonneg)))).trans
          ((phasePairCoordCLM isFst i).le_opNorm _))
      (hint_w.norm.const_mul _) (Eventually.of_forall hlim)
    have hind : ∫ t in Icc 0 T, s.indicator fc t = 0 := tendsto_nhds_unique
      (htend.congr fun k ↦ by simpa [Pi.mul_apply] using h_int k) tendsto_const_nhds
    rwa [integral_indicator hs.measurableSet] at hind
  ext1
  filter_upwards [ae_all_iff.mpr (hcoord true), ae_all_iff.mpr (hcoord false),
    Lp.coeFn_zero (PhasePair n) 2 (volume.restrict (Icc 0 T))] with t h1 h2 h0
  rw [h0, Pi.zero_apply]; exact phasePair_ext
    (by ext i; simpa [phasePairCoordCLM_apply] using h1 i)
    (by ext i; simpa [phasePairCoordCLM_apply] using h2 i)

/-- General Fermat necessary optimality condition for `HasFunctionalSuperdiffAt`: if $(x^*, z^*)$
minimizes $I$ over $C_n[0, T] \times P_n[0, T]$, then $\overline\partial I(x^*, z^*) = \{0\}$. -/
theorem hasFunctionalSuperdiffAt_eq_singleton_zero_of_isMin {n : ℕ} {T : ℝ}
    {I : (ℝ → PhaseVec n) → (ℝ → PhaseVec n) → ℝ} {xStar zStar : ℝ → PhaseVec n}
    {D : Set (WeakDual ℝ (StateControlSpace n T))}
    (hsup : HasFunctionalSuperdiffAt I xStar zStar D)
    (hmin : ∀ u : StateControlSpace n T,
      I xStar zStar ≤ I (fun t ↦ xStar t + u.fst t) (fun t ↦ zStar t + u.snd t)) : D = {0} := by
  rw [hasFunctionalSuperdiffAt_def] at hsup; rcases hsup with ⟨⟨w₀, hw₀⟩, _, _, hdir⟩
  have hzero : ∀ w ∈ D, w = 0 := fun w hw ↦ DFunLike.ext _ _ fun g ↦ by
    have hnn : ∀ d : StateControlSpace n T, 0 ≤ w d := fun d ↦ by
      obtain ⟨v, hd, _, hlb⟩ := hdir d
      exact (nonneg_of_isMin_of_hasRightDirDerivAt (fun α _ ↦ by simpa using hmin (α • d)) hd
        ).trans (hlb ⟨w, hw, rfl⟩)
    have h2 := hnn (-g); rw [map_neg] at h2; change w g = 0; linarith [hnn g]
  ext w; simp only [mem_singleton_iff]; exact ⟨hzero w, by rintro rfl; rwa [← hzero w₀ hw₀]⟩

/-- Corollary of `hasFunctionalSuperdiffAt_eq_singleton_zero_of_isMin` for global minimizers on
$C_n[0, T] \times P_n[0, T]$. -/
theorem hasFunctionalSuperdiffAt_eq_singleton_zero_of_isMinOn {n : ℕ} {T : ℝ}
    {I : (ℝ → PhaseVec n) → (ℝ → PhaseVec n) → ℝ} {xStar zStar : ℝ → PhaseVec n}
    {D : Set (WeakDual ℝ (StateControlSpace n T))}
    (hx : ContinuousOn xStar (Icc 0 T)) (hz : IsPiecewiseContinuousOn zStar 0 T)
    (hsup : HasFunctionalSuperdiffAt I xStar zStar D)
    (hmin : ∀ x z : ℝ → PhaseVec n,
      ContinuousOn x (Icc 0 T) → IsPiecewiseContinuousOn z 0 T → I xStar zStar ≤ I x z) :
    D = {0} :=
  hasFunctionalSuperdiffAt_eq_singleton_zero_of_isMin hsup fun u ↦
    hmin _ _ (hx.add u.continuousOn_fst) (hz.add u.isPiecewiseContinuousOn_snd)

/-! ### Total superdifferential sets and Theorems 5.2 and 6.2 -/

/-- Sum of the $L^2$ gradient curves of $\chi$, $\omega$, and $\upsilon$. -/
noncomputable def totalSmoothGradCurve {n m : ℕ} (T : ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (x z : ℝ → PhaseVec n) : ℝ → PhasePair n :=
  fun t ↦ chiGradCurve T x₀ J xT z t + omegaGradCurve s x t + upsilonGradCurve T x₀ x z t

theorem totalSmoothGradCurve_def {n m : ℕ} (T : ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) :
    totalSmoothGradCurve T x₀ J xT s x z =
      fun t ↦ chiGradCurve T x₀ J xT z t + omegaGradCurve s x t +
        upsilonGradCurve T x₀ x z t := by rfl

@[simp]
theorem totalSmoothGradCurve_apply {n m : ℕ} (T : ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) (t : ℝ) :
    totalSmoothGradCurve T x₀ J xT s x z t =
      chiGradCurve T x₀ J xT z t + omegaGradCurve s x t + upsilonGradCurve T x₀ x z t := by rfl

theorem memLp_totalSmoothGradCurve {n m : ℕ} (T : ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) {s : PhaseVec n → PhaseVec m}
    (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i)) {x z : ℝ → PhaseVec n}
    (hx : ContinuousOn x (Icc 0 T)) (hz : IsPiecewiseContinuousOn z 0 T) :
    MemLp (totalSmoothGradCurve T x₀ J xT s x z) 2 (volume.restrict (Icc 0 T)) :=
  ((memLp_chiGradCurve T x₀ J xT z).add
    (memLp_omegaGradCurve hs (isPiecewiseContinuousOn_of_continuousOn hx))).add
    (memLp_upsilonGradCurve x₀ (isPiecewiseContinuousOn_of_continuousOn hx) hz)

/-- Pointwise total superdifferential $\overline\partial I(x(t), z(t)) \subset \mathbb{R}^{2n}$
in the general Section 6 setting. -/
noncomputable def pointwiseTotalGeneralSuperdiff {n m r : ℕ} (T : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    (aBar : Fin n → Fin r → ℝ) (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) (t : ℝ) : Set (PhasePair n) :=
  halfHGeneralVecSuperdiff A k aBar f (x t) (z t) + {totalSmoothGradCurve T x₀ J xT s x z t}

theorem pointwiseTotalGeneralSuperdiff_def {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (x z : ℝ → PhaseVec n) (t : ℝ) :
    pointwiseTotalGeneralSuperdiff T A k aBar f x₀ J xT s x z t =
      halfHGeneralVecSuperdiff A k aBar f (x t) (z t) +
        {totalSmoothGradCurve T x₀ J xT s x z t} := by rfl

/-- Pointwise total superdifferential $\overline\partial I(x(t), z(t)) \subset \mathbb{R}^{2n}$
in the special Section 3–5 setting. -/
noncomputable def pointwiseTotalSpecialSuperdiff {n m : ℕ} (T : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (x z : ℝ → PhaseVec n) (t : ℝ) : Set (PhasePair n) :=
  halfHSpecialVecSuperdiff A aBar (x t) (z t) + {totalSmoothGradCurve T x₀ J xT s x z t}

theorem pointwiseTotalSpecialSuperdiff_def {n m : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) (t : ℝ) :
    pointwiseTotalSpecialSuperdiff T A aBar x₀ J xT s x z t =
      halfHSpecialVecSuperdiff A aBar (x t) (z t) +
        {totalSmoothGradCurve T x₀ J xT s x z t} := by rfl

@[simp]
theorem pointwiseTotalGeneralSuperdiff_specialBranchFun {n m : ℕ} (T : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (x z : ℝ → PhaseVec n) (t : ℝ) :
    pointwiseTotalGeneralSuperdiff T A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i)
        (fun _ ↦ specialBranchFun n) x₀ J xT s x z t =
      pointwiseTotalSpecialSuperdiff T A aBar x₀ J xT s x z t := by
  simp [pointwiseTotalGeneralSuperdiff_def, pointwiseTotalSpecialSuperdiff_def]

/-- Total $L^2$ superdifferential $\overline\partial I(x, z)$ in `IntervalL2 n T`,
general Section 6 setting. -/
def totalGeneralSelectorSetL2 {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (x z : ℝ → PhaseVec n) : Set (IntervalL2 n T) :=
  {w : IntervalL2 n T | ∀ᵐ t ∂volume.restrict (Icc 0 T),
    w t ∈ pointwiseTotalGeneralSuperdiff T A k aBar f x₀ J xT s x z t}

theorem totalGeneralSelectorSetL2_def {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (x z : ℝ → PhaseVec n) :
    totalGeneralSelectorSetL2 T A k aBar f x₀ J xT s x z =
      {w : IntervalL2 n T | ∀ᵐ t ∂volume.restrict (Icc 0 T),
        w t ∈ pointwiseTotalGeneralSuperdiff T A k aBar f x₀ J xT s x z t} := by rfl

/-- Total $L^2$ superdifferential $\overline\partial I(x, z)$ in `IntervalL2 n T`,
special Section 3–5 setting. -/
def totalSpecialSelectorSetL2 {n m : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) : Set (IntervalL2 n T) :=
  {w : IntervalL2 n T | ∀ᵐ t ∂volume.restrict (Icc 0 T),
    w t ∈ pointwiseTotalSpecialSuperdiff T A aBar x₀ J xT s x z t}

theorem totalSpecialSelectorSetL2_def {n m : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (aBar : Fin n → ℝ) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) :
    totalSpecialSelectorSetL2 T A aBar x₀ J xT s x z =
      {w : IntervalL2 n T | ∀ᵐ t ∂volume.restrict (Icc 0 T),
        w t ∈ pointwiseTotalSpecialSuperdiff T A aBar x₀ J xT s x z t} := by rfl

@[simp]
theorem totalGeneralSelectorSetL2_specialBranchFun {n m : ℕ} (T : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (x z : ℝ → PhaseVec n) :
    totalGeneralSelectorSetL2 T A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i)
        (fun _ ↦ specialBranchFun n) x₀ J xT s x z =
      totalSpecialSelectorSetL2 T A aBar x₀ J xT s x z := by
  ext w; simp [totalGeneralSelectorSetL2_def, totalSpecialSelectorSetL2_def]

/-- Weak$^*$ image of `totalGeneralSelectorSetL2` matches the Minkowski sum superdifferential in
`hasFunctionalSuperdiffAt_totalGeneral`. -/
theorem l2ToWeakDual_image_totalGeneralSelectorSetL2 {n m r : ℕ} (T : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    (aBar : Fin n → Fin r → ℝ) (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T))
    (hz : IsPiecewiseContinuousOn z 0 T) :
    l2ToWeakDual '' totalGeneralSelectorSetL2 T A k aBar f x₀ J xT s x z =
      phiGeneralSelectorSet T A k aBar f x z +
        {l2ToWeakDual ((memLp_chiGradCurve T x₀ J xT z).toLp (chiGradCurve T x₀ J xT z))} +
        {l2ToWeakDual ((memLp_omegaGradCurve hs (isPiecewiseContinuousOn_of_continuousOn hx)).toLp
          (omegaGradCurve s x))} +
        {l2ToWeakDual
          ((memLp_upsilonGradCurve x₀ (isPiecewiseContinuousOn_of_continuousOn hx) hz).toLp
            (upsilonGradCurve T x₀ x z))} := by
  have hx_pc := isPiecewiseContinuousOn_of_continuousOn hx
  let cChi := (memLp_chiGradCurve T x₀ J xT z).toLp (chiGradCurve T x₀ J xT z)
  let cOm := (memLp_omegaGradCurve hs hx_pc).toLp (omegaGradCurve s x)
  let cUps := (memLp_upsilonGradCurve x₀ hx_pc hz).toLp (upsilonGradCurve T x₀ x z)
  have hsum_ae : ((cChi + cOm + cUps : IntervalL2 n T) : ℝ → PhasePair n)
      =ᵐ[volume.restrict (Icc 0 T)] totalSmoothGradCurve T x₀ J xT s x z := by
    filter_upwards [Lp.coeFn_add (cChi + cOm) cUps, Lp.coeFn_add cChi cOm,
      (memLp_chiGradCurve T x₀ J xT z).coeFn_toLp, (memLp_omegaGradCurve hs hx_pc).coeFn_toLp,
      (memLp_upsilonGradCurve x₀ hx_pc hz).coeFn_toLp] with t h1 h2 hc ho hu
    rw [h1, Pi.add_apply, h2, Pi.add_apply, hc, ho, hu]; rfl
  ext φ; constructor
  · rintro ⟨w, hw, rfl⟩
    have hw_sub : w - (cChi + cOm + cUps) ∈ phiGeneralSelectorSetL2 T A k aBar f x z := by
      rw [phiGeneralSelectorSetL2_def]; rw [totalGeneralSelectorSetL2_def] at hw
      filter_upwards [hw, hsum_ae, Lp.coeFn_sub w (cChi + cOm + cUps)] with t hwt hct hsub
      rw [hsub, Pi.sub_apply, hct, pointwiseTotalGeneralSuperdiff_def, Set.mem_add] at *
      rcases hwt with ⟨u, hu, _, rfl, heq⟩; simpa [← heq] using hu
    rw [show w = (w - (cChi + cOm + cUps)) + cChi + cOm + cUps by abel, map_add, map_add, map_add]
    exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add
      (by rw [phiGeneralSelectorSet_def]; exact ⟨_, hw_sub, rfl⟩) (mem_singleton _))
      (mem_singleton _)) (mem_singleton _)
  · rintro ⟨_, ⟨_, ⟨u, hu, _, rfl, rfl⟩, _, rfl, rfl⟩, _, rfl, rfl⟩
    rw [phiGeneralSelectorSet_def] at hu; rcases hu with ⟨uL, huL, rfl⟩
    refine ⟨uL + cChi + cOm + cUps, ?_, by simp only [map_add]; rfl⟩
    rw [totalGeneralSelectorSetL2_def,
      show uL + cChi + cOm + cUps = uL + (cChi + cOm + cUps) by abel]
    rw [phiGeneralSelectorSetL2_def] at huL
    filter_upwards [huL, hsum_ae, Lp.coeFn_add uL (cChi + cOm + cUps)] with t hut hct hadd
    rw [hadd, Pi.add_apply, hct, pointwiseTotalGeneralSuperdiff_def]
    exact Set.add_mem_add hut (mem_singleton _)

/-- Weak$^*$ image of `totalSpecialSelectorSetL2` matches the Minkowski sum superdifferential in
`hasFunctionalSuperdiffAt_totalSpecial`. -/
theorem l2ToWeakDual_image_totalSpecialSelectorSetL2 {n m : ℕ} (T : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : ContinuousOn x (Icc 0 T))
    (hz : IsPiecewiseContinuousOn z 0 T) :
    l2ToWeakDual '' totalSpecialSelectorSetL2 T A aBar x₀ J xT s x z =
      phiSpecialSelectorSet T A aBar x z +
        {l2ToWeakDual ((memLp_chiGradCurve T x₀ J xT z).toLp (chiGradCurve T x₀ J xT z))} +
        {l2ToWeakDual ((memLp_omegaGradCurve hs (isPiecewiseContinuousOn_of_continuousOn hx)).toLp
          (omegaGradCurve s x))} +
        {l2ToWeakDual
          ((memLp_upsilonGradCurve x₀ (isPiecewiseContinuousOn_of_continuousOn hx) hz).toLp
            (upsilonGradCurve T x₀ x z))} := by
  simpa only [totalGeneralSelectorSetL2_specialBranchFun,
    phiGeneralSelectorSet_specialBranchFun] using
    l2ToWeakDual_image_totalGeneralSelectorSetL2 T A (fun _ : Fin n ↦ 2)
      (fun i _ ↦ aBar i) (fun _ ↦ specialBranchFun n) x₀ J xT hs hx hz

private lemma selectorSetL2_eq_zero_of_image {n : ℕ} {T : ℝ}
    {S : Set (IntervalL2 n T)} {P : ℝ → Set (PhasePair n)}
    (hS : S = {w : IntervalL2 n T | ∀ᵐ t ∂volume.restrict (Icc 0 T), w t ∈ P t})
    (himg : l2ToWeakDual '' S = {0}) :
    S = {0} ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T), (0 : PhasePair n) ∈ P t := by
  have hl2 : S = {0} := by
    ext w; simp only [mem_singleton_iff]
    refine ⟨fun hw ↦ l2ToWeakDual_injective (by
        have hmem : l2ToWeakDual w ∈ ({0} : Set _) := himg ▸ ⟨w, hw, rfl⟩
        simpa using hmem),
      by rintro rfl
         obtain ⟨w, hw, hw0⟩ := show (0 : WeakDual ℝ (StateControlSpace n T)) ∈ _ from
           himg ▸ mem_singleton 0
         exact (l2ToWeakDual_injective (hw0.trans (map_zero _).symm)) ▸ hw⟩
  refine ⟨hl2, ?_⟩
  have h0 : (0 : IntervalL2 n T) ∈ S := hl2 ▸ mem_singleton 0; rw [hS] at h0
  filter_upwards [h0, Lp.coeFn_zero (PhasePair n) 2 (volume.restrict (Icc 0 T))] with t ht h0t
  change ((0 : IntervalL2 n T) : ℝ → PhasePair n) t ∈ P t at ht; rwa [h0t] at ht

/-- Theorem 6.2, weak$^*$ necessary minimum condition. -/
theorem thm62_necessity_totalGeneral {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p))
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {xStar zStar : ℝ → PhaseVec n} (hx : ContinuousOn xStar (Icc 0 T))
    (hz : IsPiecewiseContinuousOn zStar 0 T)
    (hmin : ∀ x z : ℝ → PhaseVec n, ContinuousOn x (Icc 0 T) →
      IsPiecewiseContinuousOn z 0 T →
      totalGeneral T A k aBar f x₀ J xT s xStar zStar ≤
        totalGeneral T A k aBar f x₀ J xT s x z) :
    phiGeneralSelectorSet T A k aBar f xStar zStar +
        {l2ToWeakDual
          ((memLp_chiGradCurve T x₀ J xT zStar).toLp (chiGradCurve T x₀ J xT zStar))} +
        {l2ToWeakDual ((memLp_omegaGradCurve hs (isPiecewiseContinuousOn_of_continuousOn hx)).toLp
          (omegaGradCurve s xStar))} +
        {l2ToWeakDual
          ((memLp_upsilonGradCurve x₀ (isPiecewiseContinuousOn_of_continuousOn hx) hz).toLp
            (upsilonGradCurve T x₀ xStar zStar))} = {0} :=
  hasFunctionalSuperdiffAt_eq_singleton_zero_of_isMinOn hx hz
    (hasFunctionalSuperdiffAt_totalGeneral hT A k ha hf x₀ J xT hs hx hz) hmin

/-- Theorem 6.2, $L^2$ and pointwise a.e. necessary minimum
condition. -/
theorem thm62_necessity_totalGeneralL2 {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    {aBar : Fin n → Fin r → ℝ} {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (ha : ∀ i j, 0 ≤ aBar i j) (hf : ∀ i j p, ContDiff ℝ 1 (f i j p))
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {xStar zStar : ℝ → PhaseVec n} (hx : ContinuousOn xStar (Icc 0 T))
    (hz : IsPiecewiseContinuousOn zStar 0 T)
    (hmin : ∀ x z : ℝ → PhaseVec n, ContinuousOn x (Icc 0 T) →
      IsPiecewiseContinuousOn z 0 T →
      totalGeneral T A k aBar f x₀ J xT s xStar zStar ≤
        totalGeneral T A k aBar f x₀ J xT s x z) :
    totalGeneralSelectorSetL2 T A k aBar f x₀ J xT s xStar zStar = {0} ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (0 : PhasePair n) ∈
          pointwiseTotalGeneralSuperdiff T A k aBar f x₀ J xT s xStar zStar t :=
  selectorSetL2_eq_zero_of_image (totalGeneralSelectorSetL2_def _ _ _ _ _ _ _ _ _ _ _)
    ((l2ToWeakDual_image_totalGeneralSelectorSetL2 T A k aBar f x₀ J xT hs hx hz).trans
      (thm62_necessity_totalGeneral hT A k ha hf x₀ J xT hs hx hz hmin))

/-- Theorem 5.2, weak$^*$ necessary minimum condition. -/
theorem thm52_necessity_totalSpecial {n m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin n → ℝ} (ha : ∀ i, 0 ≤ aBar i)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {xStar zStar : ℝ → PhaseVec n} (hx : ContinuousOn xStar (Icc 0 T))
    (hz : IsPiecewiseContinuousOn zStar 0 T)
    (hmin : ∀ x z : ℝ → PhaseVec n, ContinuousOn x (Icc 0 T) →
      IsPiecewiseContinuousOn z 0 T →
      totalSpecial T A aBar x₀ J xT s xStar zStar ≤ totalSpecial T A aBar x₀ J xT s x z) :
    phiSpecialSelectorSet T A aBar xStar zStar +
        {l2ToWeakDual
          ((memLp_chiGradCurve T x₀ J xT zStar).toLp (chiGradCurve T x₀ J xT zStar))} +
        {l2ToWeakDual ((memLp_omegaGradCurve hs (isPiecewiseContinuousOn_of_continuousOn hx)).toLp
          (omegaGradCurve s xStar))} +
        {l2ToWeakDual
          ((memLp_upsilonGradCurve x₀ (isPiecewiseContinuousOn_of_continuousOn hx) hz).toLp
            (upsilonGradCurve T x₀ xStar zStar))} = {0} :=
  hasFunctionalSuperdiffAt_eq_singleton_zero_of_isMinOn hx hz
    (hasFunctionalSuperdiffAt_totalSpecial hT A ha x₀ J xT hs hx hz) hmin

/-- Theorem 5.2, $L^2$ and pointwise a.e. necessary minimum
condition. -/
theorem thm52_necessity_totalSpecialL2 {n m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) {aBar : Fin n → ℝ} (ha : ∀ i, 0 ≤ aBar i)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {xStar zStar : ℝ → PhaseVec n} (hx : ContinuousOn xStar (Icc 0 T))
    (hz : IsPiecewiseContinuousOn zStar 0 T)
    (hmin : ∀ x z : ℝ → PhaseVec n, ContinuousOn x (Icc 0 T) →
      IsPiecewiseContinuousOn z 0 T →
      totalSpecial T A aBar x₀ J xT s xStar zStar ≤ totalSpecial T A aBar x₀ J xT s x z) :
    totalSpecialSelectorSetL2 T A aBar x₀ J xT s xStar zStar = {0} ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (0 : PhasePair n) ∈ pointwiseTotalSpecialSuperdiff T A aBar x₀ J xT s xStar zStar t :=
  selectorSetL2_eq_zero_of_image (totalSpecialSelectorSetL2_def _ _ _ _ _ _ _ _ _)
    ((l2ToWeakDual_image_totalSpecialSelectorSetL2 T A aBar x₀ J xT hs hx hz).trans
      (thm52_necessity_totalSpecial hT A ha x₀ J xT hs hx hz hmin))

private lemma totalGeneral_nonneg {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    (aBar : Fin n → Fin r → ℝ) (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    (x z : ℝ → PhaseVec n) : 0 ≤ totalGeneral T A k aBar f x₀ J xT s x z := by
  rw [totalGeneral_def, phiGeneral_def, chiFunctional_def, omegaFunctional_def,
    upsilonFunctional_def]
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)))
    (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _))

/-- Repaired Theorem 6.2 sufficiency (`\label{th2'}`, `template.tex:692`): if $I(x^*, z^*) = 0$,
then $(x^*, z^*)$ globally minimizes $I$. -/
theorem thm62_repaired_sufficiency {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)]
    (aBar : Fin n → Fin r → ℝ) (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    {xStar zStar : ℝ → PhaseVec n}
    (hzero : totalGeneral T A k aBar f x₀ J xT s xStar zStar = 0) :
    ∀ x z : ℝ → PhaseVec n,
      totalGeneral T A k aBar f x₀ J xT s xStar zStar ≤
        totalGeneral T A k aBar f x₀ J xT s x z := fun x z ↦
  hzero ▸ totalGeneral_nonneg hT A k aBar f x₀ J xT s x z

/-- Repaired Theorem 5.2 sufficiency (`\label{th2}`, `template.tex:443`): if $I(x^*, z^*) = 0$,
then $(x^*, z^*)$ globally minimizes $I$ in the special setting. -/
theorem thm52_repaired_sufficiency {n m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (aBar : Fin n → ℝ) (x₀ : PhaseVec n)
    (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    {xStar zStar : ℝ → PhaseVec n}
    (hzero : totalSpecial T A aBar x₀ J xT s xStar zStar = 0) :
    ∀ x z : ℝ → PhaseVec n,
      totalSpecial T A aBar x₀ J xT s xStar zStar ≤ totalSpecial T A aBar x₀ J xT s x z := by
  simpa only [totalGeneral_specialBranchFun] using
    thm62_repaired_sufficiency hT A (fun _ : Fin n ↦ 2) (fun i _ ↦ aBar i)
      (fun _ ↦ specialBranchFun n) x₀ J xT s
      (by simpa [totalGeneral_specialBranchFun] using hzero)

private noncomputable def ceScalarDeriv (y : ℝ) : ℝ :=
  if y ≤ 4 then (33 / 10 : ℝ) - (41 / 40 : ℝ) * y else (-4 : ℝ) / Real.sqrt (57 - 8 * min y 6)

private noncomputable def ceScalar (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, ceScalarDeriv t

private lemma ceScalarDeriv_continuous : Continuous ceScalarDeriv := by
  refine Continuous.if_le (by fun_prop) (continuous_const.div (by fun_prop) fun y ↦
    (Real.sqrt_pos.mpr (by linarith [min_le_right y 6])).ne') continuous_id continuous_const
    fun y hy ↦ ?_
  have hsq : Real.sqrt (57 - 8 * 4) = 5 := by
    rw [show (57 - 8 * 4 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hy, show min (4 : ℝ) 6 = 4 by norm_num, hsq]; norm_num

private lemma ceScalar_hasDerivAt (y : ℝ) : HasDerivAt ceScalar (ceScalarDeriv y) y :=
  intervalIntegral.integral_hasDerivAt_right (ceScalarDeriv_continuous.intervalIntegrable 0 y)
    (ceScalarDeriv_continuous.stronglyMeasurableAtFilter volume (𝓝 y))
    ceScalarDeriv_continuous.continuousAt

private lemma ceScalar_mul_deriv_Icc {y : ℝ} (hy4 : 4 ≤ y) (hy6 : y ≤ 6) :
    ceScalar y * ceScalarDeriv y = -4 := by
  have hsq25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h04 : (∫ t in (0 : ℝ)..4, ceScalarDeriv t) = 5 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      rw [show ceScalarDeriv t = (33 / 10 : ℝ) - (41 / 40 : ℝ) * t by simp [ceScalarDeriv, ht.2]]
      exact (((hasDerivAt_id t).const_mul (33 / 10 : ℝ)).sub
        ((hasDerivAt_pow 2 t).const_mul (41 / 80 : ℝ))).congr_deriv (by ring))
      (ceScalarDeriv_continuous.intervalIntegrable 0 4)]; norm_num
  have hcd : ∀ t : ℝ, 4 ≤ t → t ≤ 6 → ceScalarDeriv t = (-4 : ℝ) / Real.sqrt (57 - 8 * t) :=
    fun t ht4 ht6 ↦ by
      rcases eq_or_lt_of_le ht4 with rfl | hlt
      · simp only [ceScalarDeriv, le_refl, ↓reduceIte]; norm_num [hsq25]
      · simp [ceScalarDeriv, not_le.mpr hlt, min_eq_left ht6]
  have h4y : (∫ t in (4 : ℝ)..y, ceScalarDeriv t) = Real.sqrt (57 - 8 * y) - 5 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
      rw [uIcc_of_le hy4] at ht; have hpos : 0 < 57 - 8 * t := by linarith [ht.2.trans hy6]
      rw [hcd t ht.1 (ht.2.trans hy6)]
      exact ((Real.hasDerivAt_sqrt hpos.ne').comp t
        ((hasDerivAt_const t (57 : ℝ)).sub ((hasDerivAt_id t).const_mul 8))).congr_deriv (by
          have hne : Real.sqrt (57 - 8 * t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          field_simp [hne]; ring))
      (ceScalarDeriv_continuous.intervalIntegrable 4 y)]; norm_num [hsq25]
  have hy_val : ceScalar y = Real.sqrt (57 - 8 * y) := by
    change (∫ t in (0 : ℝ)..y, ceScalarDeriv t) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ceScalarDeriv_continuous.intervalIntegrable 0 4)
      (ceScalarDeriv_continuous.intervalIntegrable 4 y), h04, h4y]; ring
  rw [hy_val, hcd y hy4 hy6]
  exact mul_div_cancel₀ (-4 : ℝ) (Real.sqrt_pos.mpr (by linarith)).ne'

/-- Counterexample refuting the unguarded sufficiency clause of Theorems 5.2 and 6.2
(`template.tex:443, 692`) when $I(x^*, z^*) = 0$ is omitted. -/
theorem errata_thm52_62_sufficiency_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (aBar : Fin 1 → ℝ) (x₀ : PhaseVec 1)
      (J : Finset (Fin 1)) (xT : Fin 1 → ℝ) (s : PhaseVec 1 → PhaseVec 1)
      (xStar zStar xZero zZero : ℝ → PhaseVec 1),
      (∀ i, 0 ≤ aBar i) ∧ (∀ i : Fin 1, ContDiff ℝ 1 (fun y ↦ s y i)) ∧
      ContinuousOn xStar (Icc 0 1) ∧ IsPiecewiseContinuousOn zStar 0 1 ∧
      ContinuousOn xZero (Icc 0 1) ∧ IsPiecewiseContinuousOn zZero 0 1 ∧
      IsSpecialBVPSolution 1 A aBar x₀ J xT s xZero ∧
      HasFunctionalSuperdiffAt (totalSpecial 1 A aBar x₀ J xT s) xStar zStar
        ({(0 : WeakDual ℝ (StateControlSpace 1 1))}) ∧
      (∀ t ∈ Icc 0 1, pointwiseTotalSpecialSuperdiff 1 A aBar x₀ J xT s xStar zStar t = {0}) ∧
      totalSpecial 1 A aBar x₀ J xT s xZero zZero <
        totalSpecial 1 A aBar x₀ J xT s xStar zStar := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let aBar : Fin 1 → ℝ := fun _ ↦ 0
  let x₀ : PhaseVec 1 := 0; let J : Finset (Fin 1) := ∅; let xT : Fin 1 → ℝ := fun _ ↦ 0
  let s : PhaseVec 1 → PhaseVec 1 := fun y ↦ WithLp.toLp 2 fun _ ↦ ceScalar (y 0)
  let xStar : ℝ → PhaseVec 1 := fun t ↦ WithLp.toLp 2 fun _ ↦ 4 + 4 * t - 2 * t ^ 2
  let zStar : ℝ → PhaseVec 1 := fun t ↦ WithLp.toLp 2 fun _ ↦ 4 * (1 - t)
  let xZero : ℝ → PhaseVec 1 := 0; let zZero : ℝ → PhaseVec 1 := 0
  have hs_cd : ∀ i : Fin 1, ContDiff ℝ 1 (fun y ↦ s y i) := fun i ↦ by
    cases Fin.eq_zero i
    exact (contDiff_one_iff_deriv.mpr ⟨fun y ↦ (ceScalar_hasDerivAt y).differentiableAt,
      (funext fun y ↦ (ceScalar_hasDerivAt y).deriv) ▸ ceScalarDeriv_continuous⟩).comp
      (EuclideanSpace.proj (0 : Fin 1) : PhaseVec 1 →L[ℝ] ℝ).contDiff
  have hx_cont : ContinuousOn xStar (Icc 0 1) := ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous
    |>.comp (continuous_pi fun _ ↦ by fun_prop)).continuousOn
  have hz_cont : Continuous zStar :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ by fun_prop)
  have hz_pc := isPiecewiseContinuousOn_of_continuousOn (hz_cont.continuousOn (s := Icc 0 1))
  have hce0 : ceScalar 0 = 0 := intervalIntegral.integral_same
  have hb0 : phaseBasis (0 : Fin 1) 0 = 1 := by
    have h1 := inner_phaseBasis_left (0 : Fin 1) (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h1; simpa using h1
  have hbvp0 : IsSpecialBVPSolution 1 A aBar x₀ J xT s xZero := by
    rw [isSpecialBVPSolution_def, isPiecewiseC1Traj_def]
    have hd0 : oneSidedDeriv 1 xZero = 0 := by ext t i; simp [oneSidedDeriv_def, xZero]
    have hzf : xZero = fun _ ↦ (0 : PhaseVec 1) := rfl
    refine ⟨⟨continuousOn_const, fun t _ ↦ by rw [hd0, hzf]; exact hasDerivWithinAt_const _ _ _,
        by rw [hd0, hzf]; exact hasDerivWithinAt_const _ _ _,
        hd0 ▸ isPiecewiseContinuousOn_const 0 0 1, fun t _ ↦ by simp [xZero, hd0]⟩,
      rfl, fun j hj ↦ by simp [J] at hj, fun t _ ↦ by ext i; simp [s, xZero, hce0], fun t _ ↦ ?_⟩
    rw [rhsSpecialSet_def]; intro i; rw [rhsSpecialCoordSet_def]
    exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp [xZero, matrixRowDot_def, oneSidedDeriv_def]⟩
  have htot0 : totalSpecial 1 A aBar x₀ J xT s xZero zZero = 0 := by
    have hv : hSpecialVec A aBar 0 0 = 0 := by
      ext i; simp [hSpecialCoord_def, ellSpecial_def, A, aBar, matrixRowDot_def]
    have hs0 : s 0 = 0 := by ext i; simp [s, hce0]
    simp [totalSpecial_def, phiSpecial_def, chiFunctional_def, omegaFunctional_def,
      upsilonFunctional_def, xZero, zZero, x₀, J, hv, hs0]
  have hint_z : ∀ t : ℝ,
      (∫ τ in (0 : ℝ)..t, zStar τ) = WithLp.toLp 2 fun _ ↦ 4 * t - 2 * t ^ 2 := fun t ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ (4 * u - 2 * u ^ 2 : ℝ)) (4 * (1 - τ)) τ :=
        (((hasDerivAt_id τ).const_mul 4).sub
          ((hasDerivAt_pow 2 τ).const_mul 2)).congr_deriv (by ring)
      rw [show zStar τ = (4 * (1 - τ)) • (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) by
        ext i; simp [zStar]]
      exact hd1.smul_const _) (hz_cont.intervalIntegrable 0 t)]; ext i; simp
  have hu_eq : ∀ t : ℝ, xStar t - x₀ - ∫ τ in (0 : ℝ)..t, zStar τ = WithLp.toLp 2 fun _ ↦ 4 :=
    fun t ↦ by rw [hint_z t]; ext i; simp [xStar, x₀]
  have hpt_zero : ∀ t ∈ Icc 0 1,
      pointwiseTotalSpecialSuperdiff 1 A aBar x₀ J xT s xStar zStar t = {0} := fun t ht ↦ by
    have hphi_pt :
        halfHSpecialVecSuperdiff A aBar (xStar t) (zStar t) = {mkPhasePair 0 (zStar t)} := by
      let c0 : PhasePair 1 →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1)).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec 1) (PhaseVec 1)).toContinuousLinearMap)
      have hc0 : ∀ p : PhasePair 1, c0 p = phaseSnd p 0 := fun _ ↦ rfl
      have hfn :
          (fun p : PhasePair 1 ↦ 2⁻¹ * ‖hSpecialVec A aBar (phaseFst p) (phaseSnd p)‖ ^ 2) =
            fun p ↦ 2⁻¹ * (c0 p) ^ 2 := by
        ext p
        have hc : hSpecialCoord A aBar 0 (phaseFst p) (phaseSnd p) = |c0 p| := by
          rw [hSpecialCoord_def, ellSpecial_def, ellSpecial_def, hc0 p]
          simp only [A, aBar, matrixRowDot_def, Matrix.zero_apply, zero_mul,
            Finset.sum_const_zero, mul_zero, zero_add, sub_zero, mul_one, abs_one, mul_neg]
          rcases le_total (phaseSnd p 0) 0 with h | h
          · rw [abs_of_nonpos h]; simp only [max_def]; split_ifs <;> linarith
          · rw [abs_of_nonneg h]; simp only [max_def]; split_ifs <;> linarith
        simp [EuclideanSpace.norm_sq_eq, hc, sq_abs]
      have hfd : HasFDerivAt (fun p : PhasePair 1 ↦ 2⁻¹ * (c0 p) ^ 2)
          (c0 (mkPhasePair (xStar t) (zStar t)) • c0) (mkPhasePair (xStar t) (zStar t)) := by
        convert ((c0.hasFDerivAt.pow 2).const_mul (2 : ℝ)⁻¹) using 1; ext v; simp [c0]; ring
      have hdual : (InnerProductSpace.toDual ℝ (PhasePair 1)).symm
          (c0 (mkPhasePair (xStar t) (zStar t)) • c0) = mkPhasePair 0 (zStar t) := by
        apply (InnerProductSpace.toDual ℝ (PhasePair 1)).injective; ext v
        simp only [InnerProductSpace.toDual_symm_apply, smul_apply, smul_eq_mul,
          InnerProductSpace.toDual_apply_apply, inner_phasePair, phaseFst_mkPhasePair,
          phaseSnd_mkPhasePair, inner_zero_left, zero_add, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        change phaseSnd (mkPhasePair (xStar t) (zStar t)) 0 * phaseSnd v 0 = _
        rw [phaseSnd_mkPhasePair]; simp [mul_comm]
      have hs1 := hasSuperdiffAt_half_hSpecialVec_sq A (fun _ ↦ le_rfl) (xStar t) (zStar t)
      rw [hfn] at hs1; exact hs1.unique (hdual ▸ hasSuperdiffAt_of_hasFDerivAt hfd)
    have hsmooth_pt :
        totalSmoothGradCurve 1 x₀ J xT s xStar zStar t = -(mkPhasePair 0 (zStar t)) := by
      have hu_curve : upsilonGradCurve 1 x₀ xStar zStar t =
          mkPhasePair (WithLp.toLp 2 fun _ ↦ 4) (-zStar t) := by
        rw [upsilonGradCurve_apply, hu_eq t]
        congr 1; rw [intervalIntegral.integral_congr fun τ _ ↦ hu_eq τ,
          intervalIntegral.integral_const]; ext i; simp [zStar]; ring
      have hom_curve : omegaGradCurve s xStar t = mkPhasePair (WithLp.toLp 2 fun _ ↦ -4) 0 := by
        have hf0 : fderiv ℝ (fun y ↦ s y 0) (xStar t) = ceScalarDeriv (xStar t 0) •
            (EuclideanSpace.proj (0 : Fin 1) : PhaseVec 1 →L[ℝ] ℝ) := by
          have hfun : (fun y : PhaseVec 1 ↦ s y 0) =
              ceScalar ∘ (EuclideanSpace.proj (0 : Fin 1) : PhaseVec 1 →L[ℝ] ℝ) := rfl
          rw [hfun]
          exact ((ceScalar_hasDerivAt (xStar t 0)).comp_hasFDerivAt (xStar t)
            (EuclideanSpace.proj (0 : Fin 1) : PhaseVec 1 →L[ℝ] ℝ).hasFDerivAt).fderiv
        have hdual : (InnerProductSpace.toDual ℝ (PhaseVec 1)).symm (fderiv ℝ (fun y ↦ s y 0)
            (xStar t)) = ceScalarDeriv (xStar t 0) • phaseBasis 0 := by
          apply (InnerProductSpace.toDual ℝ (PhaseVec 1)).injective; ext v
          simp [hf0, inner_phaseBasis_left]
        have hce_sq : s (xStar t) 0 * ceScalarDeriv (xStar t 0) = -4 :=
          ceScalar_mul_deriv_Icc (by change 4 ≤ 4 + 4 * t - 2 * t ^ 2; nlinarith [ht.1, ht.2])
            (by change 4 + 4 * t - 2 * t ^ 2 ≤ 6; nlinarith [ht.1, ht.2])
        rw [omegaGradCurve_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          hdual]
        ext i <;> [ (cases Fin.eq_zero i; simp [smul_smul, hce_sq, hb0]); simp ]
      rw [totalSmoothGradCurve_apply, chiGradCurve_apply, hu_curve, hom_curve]
      ext i <;> simp [J]
    rw [pointwiseTotalSpecialSuperdiff_def, hphi_pt, hsmooth_pt]; ext p; simp
  have hsup_tot : HasFunctionalSuperdiffAt (totalSpecial 1 A aBar x₀ J xT s) xStar zStar
      ({(0 : WeakDual ℝ (StateControlSpace 1 1))}) := by
    have hsup := hasFunctionalSuperdiffAt_totalSpecial (n := 1) (m := 1) (T := 1) zero_le_one
      A (fun _ ↦ le_rfl) x₀ J xT hs_cd hx_cont hz_pc
    have htot_eq : totalSpecialSelectorSetL2 1 A aBar x₀ J xT s xStar zStar = {0} := by
      ext w; simp only [totalSpecialSelectorSetL2_def, mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun hw ↦ ?_, by
        rintro rfl
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          Lp.coeFn_zero (PhasePair 1) 2 (volume.restrict (Icc 0 1))] with t ht h0t
        rw [h0t, hpt_zero t ht]; rfl⟩
      ext1; filter_upwards [hw, ae_restrict_mem measurableSet_Icc,
        Lp.coeFn_zero (PhasePair 1) 2 (volume.restrict (Icc 0 1))] with t hwt ht h0t
      rw [hpt_zero t ht, mem_singleton_iff] at hwt; rwa [h0t]
    have hset_eq : phiSpecialSelectorSet 1 A aBar xStar zStar +
        {l2ToWeakDual ((memLp_chiGradCurve 1 x₀ J xT zStar).toLp (chiGradCurve 1 x₀ J xT zStar))} +
        {l2ToWeakDual ((memLp_omegaGradCurve hs_cd
          (isPiecewiseContinuousOn_of_continuousOn hx_cont)).toLp (omegaGradCurve s xStar))} +
        {l2ToWeakDual ((memLp_upsilonGradCurve x₀
          (isPiecewiseContinuousOn_of_continuousOn hx_cont) hz_pc).toLp
          (upsilonGradCurve 1 x₀ xStar zStar))} = {0} := by
      rw [← l2ToWeakDual_image_totalSpecialSelectorSetL2 1 A aBar x₀ J xT hs_cd hx_cont hz_pc,
        htot_eq, Set.image_singleton, map_zero]
    rwa [hset_eq] at hsup
  have hlt_tot : totalSpecial 1 A aBar x₀ J xT s xZero zZero <
      totalSpecial 1 A aBar x₀ J xT s xStar zStar := by
    rw [htot0, totalSpecial_def, phiSpecial_def, chiFunctional_def, omegaFunctional_def,
      upsilonFunctional_def]
    have h1 : 0 ≤ (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, ‖hSpecialVec A aBar (xStar t) (zStar t)‖ ^ 2 :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    have h2 : 0 ≤ (2 : ℝ)⁻¹ * ∑ j ∈ J, (x₀ j + (∫ t in (0 : ℝ)..1, zStar t j) - xT j) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h3 : 0 ≤ (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, ‖s (xStar t)‖ ^ 2 :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    have h4 :
        (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, ‖xStar t - x₀ - ∫ τ in (0 : ℝ)..t, zStar τ‖ ^ 2 = 8 := by
      have hi : ∀ t : ℝ, ‖xStar t - x₀ - ∫ τ in (0 : ℝ)..t, zStar τ‖ ^ 2 = (16 : ℝ) := fun t ↦ by
        rw [hu_eq t, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct]; norm_num
      rw [intervalIntegral.integral_congr fun t _ ↦ hi t, intervalIntegral.integral_const]; norm_num
    linarith
  exact ⟨A, aBar, x₀, J, xT, s, xStar, zStar, xZero, zZero, fun _ ↦ le_rfl, hs_cd, hx_cont,
    hz_pc, continuousOn_const, isPiecewiseContinuousOn_const 0 0 1, hbvp0, hsup_tot, hpt_zero,
    hlt_tot⟩


end Papers.arxiv_2305_01781
