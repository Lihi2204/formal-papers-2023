module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher and William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617v1, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy3AlphaConv
public import Papers.arxiv_2309_13617.Cauchy3BProfile
public import Papers.arxiv_2309_13617.Cauchy3BModal
public import Papers.arxiv_2309_13617.Cauchy3BEst
public import Papers.arxiv_2309_13617.Cauchy3BLimitOps

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Problem 3b: Limiting Linearisation, Bias, and `L²`-Wronskian Stability Estimates

Provides the analytical estimates supporting the `α → 1⁻` convergence theorem
(`thm:convfrozenNewtonplus regbyalpha`, `fracCauchy.tex:1262–1272`) for Kaltenbacher and Rundell
(`arXiv:2309.13617v1`):
1. The limiting `α = 1` linearisation operators `ftilAlphaLimitSingleLinCLM`,
   `ftilAlphaLimitLinCLM`, operator-norm convergence (`norm_ftilAlphaLinCLM_sub_limit_le`,
   `tendsto_ftilAlphaLinCLM_opNorm`), and joint kernel triviality
   `ker_ftilAlphaLimitLinCLM_inf_ker_penaltyOp3Alpha_eq_bot`.
2. Uniform Hilbert-space Tikhonov bias vanishing `tendsto_smul_penalizedNormalEquiv_symm_uniform`
   along `K_α → K₁` and `x_alpha → x_dag`.
3. Pure `L²`-coefficient uniform Wronskian DAE stability `wronskianDAE_H1L2_L2coeff_uniform_bound`.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma withLp_prod_ext_conv {α β : Type*} {x y : WithLp 2 (α × β)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simpa only [WithLp.ofLp_fst] using h1
  · simpa only [WithLp.ofLp_snd] using h2

/-! ### 1. Limiting `α = 1` Linearisation, Operator-Norm Convergence, and Uniqueness -/

/-- Limiting `α = 1` single-excitation linearisation `(F̃¹_j)'(u₀, ℓ₀, γ̃₀)` obtained from
`ftilAlphaSingleLinCLM` by replacing `caputoRevYCLM` with `-(revYHoldAllL2CLM ∘ derivYCLM)`. -/
def ftilAlphaLimitSingleLinCLM {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L) :
    WithLp 2 (WithLp 2 (HoldAllSobolev L lbar s × HoldAllSobolev L lbar s) ×
        WithLp 2 (IntervalH1 L × IntervalL2 L)) →L[ℝ] ObsSingle3Alpha L 0 lbar :=
  let UV := WithLp 2 (HoldAllSobolev L lbar s × HoldAllSobolev L lbar s)
  let LG := WithLp 2 (IntervalH1 L × IntervalL2 L)
  let prPM : WithLp 2 (UV × LG) →L[ℝ] UV :=
    (ContinuousLinearMap.fst ℝ UV LG).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ UV LG).toContinuousLinearMap
  let prP : WithLp 2 (UV × LG) →L[ℝ] HoldAllSobolev L lbar s :=
    (ContinuousLinearMap.fst ℝ (HoldAllSobolev L lbar s) (HoldAllSobolev L lbar s)).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (HoldAllSobolev L lbar s)
        (HoldAllSobolev L lbar s)).toContinuousLinearMap.comp prPM)
  let prM : WithLp 2 (UV × LG) →L[ℝ] HoldAllSobolev L lbar s :=
    (ContinuousLinearMap.snd ℝ (HoldAllSobolev L lbar s) (HoldAllSobolev L lbar s)).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (HoldAllSobolev L lbar s)
        (HoldAllSobolev L lbar s)).toContinuousLinearMap.comp prPM)
  let prLG : WithLp 2 (UV × LG) →L[ℝ] LG :=
    (ContinuousLinearMap.snd ℝ UV LG).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ UV LG).toContinuousLinearMap
  clmProdLp
    (clmProdLp
      ((-(revYHoldAllL2CLM hL hl).comp (derivYCLM hL hl hs) +
          sqrtNegLapXRevYCLM hL hl hs).comp prP)
      ((derivYCLM hL hl hs + sqrtNegLapXCLM hL hl hs).comp prM))
    (clmProdLp
      (clmProdLp ((horizTraceValCLM hL hs 0).comp prP) ((horizTraceValCLM hL hs 0).comp prM))
      (clmProdLp
        (clmProdLp ((lateralRobinCLM hl hs α₀ 0 α_L 0).comp prP)
          ((lateralRobinCLM hl hs α₀ 0 α_L 0).comp prM))
        ((impedanceGraphLinU hL hs ℓ₀ gam₀).comp (prP + prM) -
          (shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀).comp prLG)))

/-- Full two-excitation limiting `α = 1` linearisation `(F̃¹)'(ξ₀)` on `State3Alpha L lbar s`. -/
def ftilAlphaLimitLinCLM {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ : State3Alpha L lbar s) :
    State3Alpha L lbar s →L[ℝ] Obs3Alpha L lbar :=
  clmProdLp
    ((ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L
        (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀)).comp
      (clmProdLp (clmProdLp state3AlphaUp1 state3AlphaUm1)
        (clmProdLp state3AlphaEll state3AlphaGam1)))
    ((ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam2 ξ₀)).comp
      (clmProdLp (clmProdLp state3AlphaUp2 state3AlphaUm2)
        (clmProdLp state3AlphaEll state3AlphaGam2)))

@[simp]
theorem ftilAlphaLimitLinCLM_fst_apply {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ dξ : State3Alpha L lbar s) :
    (ftilAlphaLimitLinCLM hL hl hs α₀ α_L ξ₀ dξ).fst =
      ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L
        (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀)
        (WithLp.toLp 2 (WithLp.toLp 2 (state3AlphaUp1 dξ, state3AlphaUm1 dξ),
          WithLp.toLp 2 (state3AlphaEll dξ, state3AlphaGam1 dξ))) := by
  simp only [ftilAlphaLimitLinCLM, clmProdLp_apply, ContinuousLinearMap.comp_apply, WithLp.toLp_fst]

@[simp]
theorem ftilAlphaLimitLinCLM_snd_apply {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ dξ : State3Alpha L lbar s) :
    (ftilAlphaLimitLinCLM hL hl hs α₀ α_L ξ₀ dξ).snd =
      ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam2 ξ₀)
        (WithLp.toLp 2 (WithLp.toLp 2 (state3AlphaUp2 dξ, state3AlphaUm2 dξ),
          WithLp.toLp 2 (state3AlphaEll dξ, state3AlphaGam2 dξ))) := by
  simp only [ftilAlphaLimitLinCLM, clmProdLp_apply, ContinuousLinearMap.comp_apply, WithLp.toLp_snd]

theorem ftilAlphaLimitSingleLinCLM_pde1 {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).fst.fst =
      -(revYHoldAllL2CLM hL hl (derivYCLM hL hl hs dup)) + sqrtNegLapXRevYCLM hL hl hs dup := by
  simp [ftilAlphaLimitSingleLinCLM]

theorem ftilAlphaLimitSingleLinCLM_pde2 {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).fst.snd =
      derivYCLM hL hl hs dum + sqrtNegLapXCLM hL hl hs dum := by
  simp [ftilAlphaLimitSingleLinCLM]

theorem ftilAlphaLimitSingleLinCLM_b1 {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).snd.fst.fst =
      horizTraceValCLM hL hs 0 dup := by
  simp [ftilAlphaLimitSingleLinCLM]

theorem ftilAlphaLimitSingleLinCLM_b2 {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).snd.fst.snd =
      horizTraceValCLM hL hs 0 dum := by
  simp [ftilAlphaLimitSingleLinCLM]

theorem ftilAlphaLimitSingleLinCLM_lat1 {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).snd.snd.fst.fst =
      lateralRobinCLM hl hs α₀ 0 α_L 0 dup := by
  simp [ftilAlphaLimitSingleLinCLM]

theorem ftilAlphaLimitSingleLinCLM_lat2 {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).snd.snd.fst.snd =
      lateralRobinCLM hl hs α₀ 0 α_L 0 dum := by
  simp [ftilAlphaLimitSingleLinCLM]

theorem ftilAlphaLimitSingleLinCLM_top {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).snd.snd.snd =
      impedanceGraphLinU hL hs ℓ₀ gam₀ (dup + dum) -
        shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (dl, dgam)) := by
  rw [map_add (impedanceGraphLinU hL hs ℓ₀ gam₀) dup dum]
  simp [ftilAlphaLimitSingleLinCLM, -impedanceGraphLinU_apply, -map_add]

private lemma obsSingle3Alpha_sub_eq_first {L l_lo l_hi : ℝ}
    {a b : ObsSingle3Alpha L l_lo l_hi} {w : StripL2 L l_lo l_hi}
    (h1 : a.fst.fst - b.fst.fst = w) (h2 : a.fst.snd = b.fst.snd)
    (h3 : a.snd.fst.fst = b.snd.fst.fst) (h4 : a.snd.fst.snd = b.snd.fst.snd)
    (h5 : a.snd.snd.fst.fst = b.snd.snd.fst.fst) (h6 : a.snd.snd.fst.snd = b.snd.snd.fst.snd)
    (h7 : a.snd.snd.snd = b.snd.snd.snd) :
    a - b = mkObsSingle3Alpha w 0 0 0 0 0 0 := by
  rw [mkObsSingle3Alpha_def]
  refine withLp_prod_ext_conv (withLp_prod_ext_conv ?_ ?_) (withLp_prod_ext_conv
    (withLp_prod_ext_conv ?_ ?_) (withLp_prod_ext_conv (withLp_prod_ext_conv ?_ ?_) ?_))
  · simpa only [WithLp.sub_fst, WithLp.toLp_fst] using h1
  · simpa only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, sub_eq_zero]
      using h2
  · simpa only [WithLp.sub_snd, WithLp.sub_fst, WithLp.toLp_snd, WithLp.toLp_fst, sub_eq_zero]
      using h3
  · simpa only [WithLp.sub_snd, WithLp.sub_fst, WithLp.toLp_snd, WithLp.toLp_fst, sub_eq_zero]
      using h4
  · simpa only [WithLp.sub_snd, WithLp.sub_fst, WithLp.toLp_snd, WithLp.toLp_fst, sub_eq_zero]
      using h5
  · simpa only [WithLp.sub_snd, WithLp.sub_fst, WithLp.toLp_snd, WithLp.toLp_fst, sub_eq_zero]
      using h6
  · simpa only [WithLp.sub_snd, WithLp.toLp_snd, sub_eq_zero] using h7

private lemma norm_sq_mkObsSingle3Alpha_first {L l_lo l_hi : ℝ} (w : StripL2 L l_lo l_hi) :
    ‖mkObsSingle3Alpha w 0 0 0 0 0 0‖ ^ 2 = ‖w‖ ^ 2 := by
  simp only [mkObsSingle3Alpha_def, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst,
    WithLp.toLp_snd, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]

private lemma norm_sq_ftilAlphaSingleLinCLM_sub {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar)
    (hs : 3 < s) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    ‖ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L u₀ ℓ₀ gam₀
          (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam))) -
        ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L u₀ ℓ₀ gam₀
          (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))‖ ^ 2 =
      ‖(caputoRevYCLM hL hl hs hα0 hα1 + (revYHoldAllL2CLM hL hl).comp (derivYCLM hL hl hs))
          dup‖ ^ 2 := by
  have heq := obsSingle3Alpha_sub_eq_first
    (a := ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L u₀ ℓ₀ gam₀
      (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam))))
    (b := ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L u₀ ℓ₀ gam₀
      (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam))))
    (w := (caputoRevYCLM hL hl hs hα0 hα1 + (revYHoldAllL2CLM hL hl).comp (derivYCLM hL hl hs))
      dup)
    (by
      rw [ftilAlphaSingleLinCLM_pde1, ftilAlphaLimitSingleLinCLM_pde1, add_apply,
        ContinuousLinearMap.comp_apply]
      abel)
    (by rw [ftilAlphaSingleLinCLM_pde2, ftilAlphaLimitSingleLinCLM_pde2])
    (by rw [ftilAlphaSingleLinCLM_b1, ftilAlphaLimitSingleLinCLM_b1])
    (by rw [ftilAlphaSingleLinCLM_b2, ftilAlphaLimitSingleLinCLM_b2])
    (by rw [ftilAlphaSingleLinCLM_lat1, ftilAlphaLimitSingleLinCLM_lat1])
    (by rw [ftilAlphaSingleLinCLM_lat2, ftilAlphaLimitSingleLinCLM_lat2])
    (by rw [ftilAlphaSingleLinCLM_top, ftilAlphaLimitSingleLinCLM_top])
  rw [heq, norm_sq_mkObsSingle3Alpha_first]

private lemma norm_sq_ftilAlphaLinCLM_sub_limit_fst {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ dξ : State3Alpha L lbar s) :
    ‖(ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀ dξ).fst -
        (ftilAlphaLimitLinCLM hL hl hs α₀ α_L ξ₀ dξ).fst‖ ^ 2 =
      ‖(caputoRevYCLM hL hl hs hα0 hα1 + (revYHoldAllL2CLM hL hl).comp (derivYCLM hL hl hs))
          (state3AlphaUp1 dξ)‖ ^ 2 := by
  have h1 := norm_sq_ftilAlphaSingleLinCLM_sub hL hl hs hα0 hα1 α₀ α_L
    (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀)
    (state3AlphaUp1 dξ) (state3AlphaUm1 dξ) (state3AlphaEll dξ) (state3AlphaGam1 dξ)
  rw [ftilAlphaLinCLM_fst_apply, ftilAlphaLimitLinCLM_fst_apply, h1]

private lemma norm_sq_ftilAlphaLinCLM_sub_limit_snd {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ dξ : State3Alpha L lbar s) :
    ‖(ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀ dξ).snd -
        (ftilAlphaLimitLinCLM hL hl hs α₀ α_L ξ₀ dξ).snd‖ ^ 2 =
      ‖(caputoRevYCLM hL hl hs hα0 hα1 + (revYHoldAllL2CLM hL hl).comp (derivYCLM hL hl hs))
          (state3AlphaUp2 dξ)‖ ^ 2 := by
  have h2 := norm_sq_ftilAlphaSingleLinCLM_sub hL hl hs hα0 hα1 α₀ α_L
    (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam2 ξ₀)
    (state3AlphaUp2 dξ) (state3AlphaUm2 dξ) (state3AlphaEll dξ) (state3AlphaGam2 dξ)
  rw [ftilAlphaLinCLM_snd_apply, ftilAlphaLimitLinCLM_snd_apply, h2]

private lemma norm_sq_obs3Alpha_sub {L lbar : ℝ} (x y : Obs3Alpha L lbar) :
    ‖x - y‖ ^ 2 = ‖x.fst - y.fst‖ ^ 2 + ‖x.snd - y.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]

private lemma norm_sq_ftilAlphaLinCLM_sub_limit_apply {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ dξ : State3Alpha L lbar s) :
    ‖(ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀ -
        ftilAlphaLimitLinCLM hL hl hs α₀ α_L ξ₀) dξ‖ ^ 2 =
      ‖(caputoRevYCLM hL hl hs hα0 hα1 + (revYHoldAllL2CLM hL hl).comp (derivYCLM hL hl hs))
          (state3AlphaUp1 dξ)‖ ^ 2 +
        ‖(caputoRevYCLM hL hl hs hα0 hα1 + (revYHoldAllL2CLM hL hl).comp (derivYCLM hL hl hs))
          (state3AlphaUp2 dξ)‖ ^ 2 := by
  rw [sub_apply]
  exact (norm_sq_obs3Alpha_sub (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀ dξ)
      (ftilAlphaLimitLinCLM hL hl hs α₀ α_L ξ₀ dξ)).trans
    (congrArg₂ (· + ·)
      (norm_sq_ftilAlphaLinCLM_sub_limit_fst hL hl hs hα0 hα1 α₀ α_L ξ₀ dξ)
      (norm_sq_ftilAlphaLinCLM_sub_limit_snd hL hl hs hα0 hα1 α₀ α_L ξ₀ dξ))

/-- `ξ₀`-independent operator-norm bound on `(F̃^α)'(ξ₀) - (F̃¹)'(ξ₀)`. -/
theorem norm_ftilAlphaLinCLM_sub_limit_le {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : State3Alpha L lbar s) :
    ‖ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀ -
        ftilAlphaLimitLinCLM hL hl hs α₀ α_L ξ₀‖ ≤
      ‖caputoRevYCLM hL hl hs hα0 hα1 + (revYHoldAllL2CLM hL hl).comp (derivYCLM hL hl hs)‖ := by
  let D := caputoRevYCLM hL hl hs hα0 hα1 + (revYHoldAllL2CLM hL hl).comp (derivYCLM hL hl hs)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun dξ ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg D) (norm_nonneg dξ))).mp ?_
  rw [norm_sq_ftilAlphaLinCLM_sub_limit_apply]
  have h1 : ‖D (state3AlphaUp1 dξ)‖ ^ 2 ≤ ‖D‖ ^ 2 * ‖state3AlphaUp1 dξ‖ ^ 2 :=
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (D.le_opNorm _)).trans_eq (mul_pow _ _ _)
  have h2 : ‖D (state3AlphaUp2 dξ)‖ ^ 2 ≤ ‖D‖ ^ 2 * ‖state3AlphaUp2 dξ‖ ^ 2 :=
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (D.le_opNorm _)).trans_eq (mul_pow _ _ _)
  have hsum : ‖state3AlphaUp1 dξ‖ ^ 2 + ‖state3AlphaUp2 dξ‖ ^ 2 ≤ ‖dξ‖ ^ 2 := by
    rw [norm_state3Alpha_sq dξ]
    nlinarith [sq_nonneg ‖state3AlphaUm1 dξ‖, sq_nonneg ‖state3AlphaUm2 dξ‖,
      sq_nonneg ‖state3AlphaEll dξ‖, sq_nonneg ‖state3AlphaGam1 dξ‖,
      sq_nonneg ‖state3AlphaGam2 dξ‖]
  calc ‖D (state3AlphaUp1 dξ)‖ ^ 2 + ‖D (state3AlphaUp2 dξ)‖ ^ 2
      ≤ ‖D‖ ^ 2 * (‖state3AlphaUp1 dξ‖ ^ 2 + ‖state3AlphaUp2 dξ‖ ^ 2) := by linarith
    _ ≤ ‖D‖ ^ 2 * ‖dξ‖ ^ 2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (‖D‖ * ‖dξ‖) ^ 2 := (mul_pow _ _ _).symm

/-- Operator-norm convergence `(F̃^α)'(ξ₀) → (F̃¹)'(ξ₀)` as `α → 1⁻`. -/
theorem tendsto_ftilAlphaLinCLM_opNorm {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : State3Alpha L lbar s) :
    Tendsto (fun α : ℝ ↦
        if h : 0 < α ∧ α < 1 then
          ‖ftilAlphaLinCLM hL hl hs h.1 h.2 α₀ α_L ξ₀ -
            ftilAlphaLimitLinCLM hL hl hs α₀ α_L ξ₀‖
        else 0)
      (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_caputoRevYCLM_opNorm hL hl hs) ?_ ?_
  · refine Eventually.of_forall fun α ↦ ?_
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  · refine Eventually.of_forall fun α ↦ ?_
    split_ifs with h
    · exact norm_ftilAlphaLinCLM_sub_limit_le hL hl hs h.1 h.2 α₀ α_L ξ₀
    · exact le_rfl

private lemma ker_ftilAlphaLimitSingleLinCLM {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar)
    (hs : 3 < s) {α₀ α_L : ℝ} (hα₀ : α₀ ≠ 0) (hαL : α_L ≠ 0)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u₀ : HoldAllSobolev L lbar s} {ℓ₀ : IntervalH1 L} {gam₀ : IntervalL2 L}
    {dup dum : HoldAllSobolev L lbar s} {dl : IntervalH1 L} {dgam : IntervalL2 L}
    (hF : ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L u₀ ℓ₀ gam₀
      (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam))) = 0) :
    dup = 0 ∧ dum = 0 ∧
      shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (dl, dgam)) = 0 := by
  have hdup : dup = 0 := holdAllSobolev_eq_zero_of_revDerivAdd_eq_zero hL hl hs hα₀ hαL _
    (by
      have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.snd.snd.fst.fst) hF
      rwa [ftilAlphaLimitSingleLinCLM_lat1, WithLp.zero_snd, WithLp.zero_snd, WithLp.zero_fst,
        WithLp.zero_fst] at h)
    (by
      have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.snd.fst.fst) hF
      rwa [ftilAlphaLimitSingleLinCLM_b1, WithLp.zero_snd, WithLp.zero_fst, WithLp.zero_fst] at h)
    (by
      have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.fst.fst) hF
      rwa [ftilAlphaLimitSingleLinCLM_pde1, WithLp.zero_fst, WithLp.zero_fst] at h)
  have hdum : dum = 0 := holdAllSobolev_eq_zero_of_derivAdd_eq_zero hL hl hs hα₀ hαL _
    (by
      have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.snd.snd.fst.snd) hF
      rwa [ftilAlphaLimitSingleLinCLM_lat2, WithLp.zero_snd, WithLp.zero_snd, WithLp.zero_fst,
        WithLp.zero_snd] at h)
    (by
      have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.snd.fst.snd) hF
      rwa [ftilAlphaLimitSingleLinCLM_b2, WithLp.zero_snd, WithLp.zero_fst, WithLp.zero_snd] at h)
    (by
      have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.fst.snd) hF
      rwa [ftilAlphaLimitSingleLinCLM_pde2, WithLp.zero_fst, WithLp.zero_snd] at h)
  have htop : shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (dl, dgam)) = 0 := by
    have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.snd.snd.snd) hF
    rw [ftilAlphaLimitSingleLinCLM_top, hdup, hdum, add_zero, map_zero, zero_sub,
      WithLp.zero_snd, WithLp.zero_snd, WithLp.zero_snd, neg_eq_zero] at h
    exact h
  exact ⟨hdup, hdum, htop⟩

private lemma ftilSingleLinCLM_eq_zero_of_zero_u_conv {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u₀ : HoldAllSobolev L lbar s} {ℓ₀ : IntervalH1 L} {gam₀ : IntervalL2 L}
    {dl : IntervalH1 L} {dgam : IntervalL2 L}
    (htop : shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (dl, dgam)) = 0) :
    ftilSingleLinCLM hL hl hs α₀ 0 α_L 0 u₀ ℓ₀ gam₀
      (WithLp.toLp 2 ((0 : HoldAllSobolev L lbar s), WithLp.toLp 2 (dl, dgam))) = 0 := by
  refine withLp_prod_ext_conv
    (by rw [ftilSingleLinCLM_pde, map_zero, WithLp.zero_fst]) ?_
  refine withLp_prod_ext_conv ?_ ?_
  · refine withLp_prod_ext_conv
      (by rw [ftilSingleLinCLM_b0, map_zero, WithLp.zero_snd, WithLp.zero_fst, WithLp.zero_fst])
      (by rw [ftilSingleLinCLM_b1, map_zero, WithLp.zero_snd, WithLp.zero_fst, WithLp.zero_snd])
  · refine withLp_prod_ext_conv
      (by rw [ftilSingleLinCLM_lat, map_zero, WithLp.zero_snd, WithLp.zero_snd, WithLp.zero_fst])
      (by rw [ftilSingleLinCLM_top, map_zero, htop, sub_self, WithLp.zero_snd, WithLp.zero_snd,
        WithLp.zero_snd])

private lemma collapseState3AlphaCLM_eq_zero_of_ker_conv {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {ξ₀ dξ : State3Alpha L lbar s}
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (hup₁ : state3AlphaUp1 dξ = 0) (hum₁ : state3AlphaUm1 dξ = 0)
    (hup₂ : state3AlphaUp2 dξ = 0) (hum₂ : state3AlphaUm2 dξ = 0)
    (htop₁ : shapeImpedanceLinCLM hL hs (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
      (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀)
      (WithLp.toLp 2 (state3AlphaEll dξ, state3AlphaGam1 dξ)) = 0)
    (htop₂ : shapeImpedanceLinCLM hL hs (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)
      (state3AlphaEll ξ₀) (state3AlphaGam2 ξ₀)
      (WithLp.toLp 2 (state3AlphaEll dξ, state3AlphaGam2 dξ)) = 0)
    (hP : penaltyOp3Alpha hL lbar s dξ = 0) : collapseState3AlphaCLM dξ = 0 := by
  have hker3 := (Optimization.RangeInvarianceNewton.inf_ker_eq_bot_iff _ _).mp
    (ker_ftilLinCLM_inf_ker_penaltyOp3_eq_bot hL (le_refl 0) hl hs α₀ 0 α_L 0
      (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀) (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)
      (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀) (state3AlphaGam2 ξ₀) hW_ne)
  have hu₁ : state3AlphaUp1 dξ + state3AlphaUm1 dξ = 0 := by rw [hup₁, hum₁, add_zero]
  have hu₂ : state3AlphaUp2 dξ + state3AlphaUm2 dξ = 0 := by rw [hup₂, hum₂, add_zero]
  refine hker3 (collapseState3AlphaCLM dξ) ?_ ?_
  · refine withLp_prod_ext_conv ?_ ?_
    · have hs1 := stripState3U1_collapseState3AlphaCLM dξ
      have hs2 := stripState3Ell_collapseState3AlphaCLM dξ
      have hs3 := stripState3Gam1_collapseState3AlphaCLM dξ
      simp only [ftilLinCLM_fst_apply, hs1, hs2, hs3, hu₁, WithLp.zero_fst]
      exact ftilSingleLinCLM_eq_zero_of_zero_u_conv hL hl hs α₀ α_L htop₁
    · have hs1 := stripState3U2_collapseState3AlphaCLM dξ
      have hs2 := stripState3Ell_collapseState3AlphaCLM dξ
      have hs3 := stripState3Gam2_collapseState3AlphaCLM dξ
      simp only [ftilLinCLM_snd_apply, hs1, hs2, hs3, hu₂, WithLp.zero_snd]
      exact ftilSingleLinCLM_eq_zero_of_zero_u_conv hL hl hs α₀ α_L htop₂
  · rw [penaltyOp3Alpha_def, ContinuousLinearMap.comp_apply] at hP
    exact hP

private lemma ftilAlphaLimitLinCLM_ker_split {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar)
    (hs : 3 < s) (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {ξ₀ dξ : State3Alpha L lbar s}
    (hF : ftilAlphaLimitLinCLM hL hl hs α₀ α_L ξ₀ dξ = 0) :
    ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L
        (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀)
        (WithLp.toLp 2 (WithLp.toLp 2 (state3AlphaUp1 dξ, state3AlphaUm1 dξ),
          WithLp.toLp 2 (state3AlphaEll dξ, state3AlphaGam1 dξ))) = 0 ∧
      ftilAlphaLimitSingleLinCLM hL hl hs α₀ α_L
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam2 ξ₀)
        (WithLp.toLp 2 (WithLp.toLp 2 (state3AlphaUp2 dξ, state3AlphaUm2 dξ),
          WithLp.toLp 2 (state3AlphaEll dξ, state3AlphaGam2 dξ))) = 0 := by
  refine ⟨?_, ?_⟩
  · have h := congrArg WithLp.fst hF
    rwa [ftilAlphaLimitLinCLM_fst_apply, WithLp.zero_fst] at h
  · have h := congrArg WithLp.snd hF
    rwa [ftilAlphaLimitLinCLM_snd_apply, WithLp.zero_snd] at h

private lemma state3Alpha_eq_zero_of_proj_conv {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] {dξ : State3Alpha L lbar s}
    (h1 : state3AlphaUp1 dξ = 0) (h2 : state3AlphaUm1 dξ = 0)
    (h3 : state3AlphaUp2 dξ = 0) (h4 : state3AlphaUm2 dξ = 0)
    (h5 : state3AlphaEll dξ = 0) (h6 : state3AlphaGam1 dξ = 0)
    (h7 : state3AlphaGam2 dξ = 0) : dξ = 0 := by
  rw [← mkState3Alpha_eta dξ, h1, h2, h3, h4, h5, h6, h7, mkState3Alpha_zero]

/-- Linearised uniqueness `ker (F̃¹)'(ξ₀) ⊓ ker P₀^α = ⊥` for the `α = 1` limit operator. -/
theorem ker_ftilAlphaLimitLinCLM_inf_ker_penaltyOp3Alpha_eq_bot {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) {α₀ α_L : ℝ} (hα₀ : α₀ ≠ 0) (hαL : α_L ≠ 0)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0) :
    LinearMap.ker (ftilAlphaLimitLinCLM hL hl hs α₀ α_L ξ₀ :
        State3Alpha L lbar s →ₗ[ℝ] Obs3Alpha L lbar) ⊓
      LinearMap.ker (penaltyOp3Alpha hL lbar s :
        State3Alpha L lbar s →ₗ[ℝ] PenaltySpace3 L) = ⊥ := by
  rw [Optimization.RangeInvarianceNewton.inf_ker_eq_bot_iff]
  intro dξ hF hP
  obtain ⟨hF1, hF2⟩ := ftilAlphaLimitLinCLM_ker_split hL hl hs α₀ α_L hF
  obtain ⟨hup₁, hum₁, htop₁⟩ := ker_ftilAlphaLimitSingleLinCLM hL hl hs hα₀ hαL hF1
  obtain ⟨hup₂, hum₂, htop₂⟩ := ker_ftilAlphaLimitSingleLinCLM hL hl hs hα₀ hαL hF2
  have hcol_zero := collapseState3AlphaCLM_eq_zero_of_ker_conv hL hl hs α₀ α_L hW_ne
    hup₁ hum₁ hup₂ hum₂ htop₁ htop₂ hP
  have hell : state3AlphaEll dξ = 0 := by
    have h := stripState3Ell_collapseState3AlphaCLM dξ
    simp only [hcol_zero, map_zero] at h
    exact h.symm
  have hgam₁ : state3AlphaGam1 dξ = 0 := by
    have h := stripState3Gam1_collapseState3AlphaCLM dξ
    simp only [hcol_zero, map_zero] at h
    exact h.symm
  have hgam₂ : state3AlphaGam2 dξ = 0 := by
    have h := stripState3Gam2_collapseState3AlphaCLM dξ
    simp only [hcol_zero, map_zero] at h
    exact h.symm
  exact state3Alpha_eq_zero_of_proj_conv hup₁ hum₁ hup₂ hum₂ hell hgam₁ hgam₂

/-! ### 2. Uniform Tikhonov Bias Bound along `K_α → K₁` and `x_alpha → x_dag` -/

private lemma exists_Ico_of_eventually_nhdsWithin_Iio_one {p : ℝ → Prop}
    (hp : ∀ᶠ α in nhdsWithin 1 (Iio 1), p α) :
    ∃ α_lo ∈ Ioo (0 : ℝ) 1, ∀ {α : ℝ}, α ∈ Ico α_lo 1 → p α := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hp
  obtain ⟨r, hr_pos, hr⟩ := hp
  refine ⟨max (1 / 2) (1 - r / 2), ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith)⟩, fun {α} hα ↦ ?_⟩
  have h1 : 1 - r / 2 ≤ α := (le_max_right _ _).trans hα.1
  have hdist : dist α 1 < r := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hα.2)]
    linarith
  exact hr hdist hα.2

/-- Uniform Tikhonov bias vanishing for `ε_k • (K_α^* K_α + P₀^* P₀ + ε_k I)⁻¹ (x₀ - x_α)`
as `α → 1⁻` and `k → ∞` when `K_α → K₁` in operator norm, `ker K₁ ⊓ ker P₀ = ⊥`, and
`x_α → x_dag`. -/
theorem tendsto_smul_penalizedNormalEquiv_symm_uniform
    {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (P₀ : X →L[ℝ] Z) (K₁ : X →L[ℝ] Y) (K_α : ℝ → (X →L[ℝ] Y))
    (hker : ∀ x, K₁ x = 0 → P₀ x = 0 → x = 0)
    (hK_lim : Tendsto (fun α ↦ ‖K_α α - K₁‖) (nhdsWithin 1 (Iio 1)) (𝓝 0))
    (x₀ x_dag : X) (x_alpha : ℝ → X)
    (hx_lim : Tendsto x_alpha (nhdsWithin 1 (Iio 1)) (𝓝 x_dag))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∀ η > 0, ∃ N : ℕ, ∃ α_lo ∈ Ioo (0 : ℝ) 1, ∀ {α : ℝ}, α ∈ Ico α_lo 1 → ∀ k ≥ N,
      ‖ε k • (Optimization.RangeInvarianceNewton.penalizedNormalEquiv (K_α α) P₀ (hε k)).symm
          (x₀ - x_alpha α)‖ ≤ η := by
  let T₁ : X →L[ℝ] X := K₁.adjoint.comp K₁ + P₀.adjoint.comp P₀
  let T_α : ℝ → (X →L[ℝ] X) := fun α ↦ (K_α α).adjoint.comp (K_α α) + P₀.adjoint.comp P₀
  let M : Submodule ℝ X := LinearMap.range (T₁ : X →ₗ[ℝ] X)
  have hM_orth : Mᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hT₁_eq : T₁ = (Optimization.RangeInvarianceNewton.combinedOp K₁ P₀).adjoint.comp
        (Optimization.RangeInvarianceNewton.combinedOp K₁ P₀) :=
      (Optimization.RangeInvarianceNewton.adjoint_combinedOp_comp_self K₁ P₀).symm
    have h0 : ⟪Optimization.RangeInvarianceNewton.combinedOp K₁ P₀ x,
        Optimization.RangeInvarianceNewton.combinedOp K₁ P₀ x⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, ← hT₁_eq]
      exact (Submodule.mem_orthogonal M x).mp hx _ ⟨x, rfl⟩
    have hcomb0 : Optimization.RangeInvarianceNewton.combinedOp K₁ P₀ x = 0 :=
      inner_self_eq_zero.mp h0
    refine hker x ?_ ?_
    · have hf := congrArg WithLp.fst hcomb0
      simpa only [Optimization.RangeInvarianceNewton.fst_combinedOp_apply, WithLp.zero_fst] using hf
    · have hs := congrArg WithLp.snd hcomb0
      simpa only [Optimization.RangeInvarianceNewton.snd_combinedOp_apply, WithLp.zero_snd] using hs
  have hv_cl : x₀ - x_dag ∈ closure (M : Set X) := by
    rw [← Submodule.topologicalClosure_coe, ← M.orthogonal_orthogonal_eq_closure, hM_orth,
      Submodule.bot_orthogonal_eq_top]
    trivial
  intro η hη
  obtain ⟨u, ⟨w, hw⟩, hvu⟩ := Metric.mem_closure_iff.mp hv_cl (η / 4) (by linarith)
  have hw' : T₁ w = u := hw
  rw [dist_eq_norm, ← hw'] at hvu
  have hT_lim : Tendsto (fun α ↦ ‖T_α α - T₁‖) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
    have hnorm_le : ∀ α : ℝ, ‖T_α α - T₁‖ ≤
        (‖K₁‖ + ‖K_α α - K₁‖ + ‖K₁‖) * ‖K_α α - K₁‖ := fun α ↦ by
      have hdecomp : T_α α - T₁ =
          (K_α α).adjoint.comp (K_α α - K₁) +
            ((K_α α - K₁).adjoint).comp K₁ := by
        ext x
        simp only [T_α, T₁, sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
        abel
      have hK_bd : ‖K_α α‖ ≤ ‖K₁‖ + ‖K_α α - K₁‖ := by
        simpa only [sub_add_cancel] using norm_add_le (K_α α - K₁) K₁ |>.trans_eq (add_comm _ _)
      have h1 : ‖(K_α α).adjoint.comp (K_α α - K₁)‖ ≤
          (‖K₁‖ + ‖K_α α - K₁‖) * ‖K_α α - K₁‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right hK_bd (norm_nonneg _)
      have h2 : ‖((K_α α - K₁).adjoint).comp K₁‖ ≤ ‖K_α α - K₁‖ * ‖K₁‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
      rw [hdecomp]
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have h_ub : Tendsto (fun α ↦ (‖K₁‖ + ‖K_α α - K₁‖ + ‖K₁‖) * ‖K_α α - K₁‖)
        (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
      have h := (((tendsto_const_nhds (x := ‖K₁‖)).add hK_lim).add
        (tendsto_const_nhds (x := ‖K₁‖))).mul hK_lim
      rwa [add_zero, mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hnorm_le)
  have hTw_lim : Tendsto (fun α ↦ ‖T_α α w - T₁ w‖) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
    have h_ub : Tendsto (fun α ↦ ‖T_α α - T₁‖ * ‖w‖) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
      simpa only [zero_mul] using hT_lim.mul_const ‖w‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun α ↦ ?_)
    simpa only [sub_apply] using (T_α α - T₁).le_opNorm w
  have hx_norm_lim : Tendsto (fun α ↦ ‖x_alpha α - x_dag‖) (nhdsWithin 1 (Iio 1)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hx_lim)
  obtain ⟨α_lo, hα_lo, hα_ev⟩ := exists_Ico_of_eventually_nhdsWithin_Iio_one
    ((hx_norm_lim.eventually (gt_mem_nhds (by linarith : 0 < η / 4))).and
      (hTw_lim.eventually (gt_mem_nhds (by linarith : 0 < η / 4))))
  have hεw_lim : Tendsto (fun k ↦ ε k * ‖w‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hε_lim.mul_const ‖w‖
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hεw_lim.eventually (gt_mem_nhds (by linarith : 0 < η / 4)))
  refine ⟨N, α_lo, hα_lo, fun {α} hα k hk ↦ ?_⟩
  let S := Optimization.RangeInvarianceNewton.penalizedNormalEquiv (K_α α) P₀ (hε k)
  have hsplit : x₀ - x_alpha α =
      (x_dag - x_alpha α) + ((x₀ - x_dag) - T₁ w) + (T₁ w - T_α α w) + T_α α w := by abel
  have hS_split : ε k • S.symm (x₀ - x_alpha α) =
      ε k • S.symm (x_dag - x_alpha α) +
      ε k • S.symm ((x₀ - x_dag) - T₁ w) +
      ε k • S.symm (T₁ w - T_α α w) +
      ε k • S.symm (T_α α w) := by
    conv_lhs => rw [hsplit]
    simp only [map_add, smul_add]
  have hb1 : ‖ε k • S.symm (x_dag - x_alpha α)‖ ≤ η / 4 := by
    refine (Optimization.RangeInvarianceNewton.norm_smul_penalizedNormalEquiv_symm_le
      (K_α α) P₀ (hε k) _).trans ?_
    rw [norm_sub_rev]
    exact (hα_ev hα).1.le
  have hb2 : ‖ε k • S.symm ((x₀ - x_dag) - T₁ w)‖ ≤ η / 4 :=
    (Optimization.RangeInvarianceNewton.norm_smul_penalizedNormalEquiv_symm_le
      (K_α α) P₀ (hε k) _).trans hvu.le
  have hb3 : ‖ε k • S.symm (T₁ w - T_α α w)‖ ≤ η / 4 := by
    refine (Optimization.RangeInvarianceNewton.norm_smul_penalizedNormalEquiv_symm_le
      (K_α α) P₀ (hε k) _).trans ?_
    rw [norm_sub_rev]
    exact (hα_ev hα).2.le
  have hb4 : ‖ε k • S.symm (T_α α w)‖ ≤ η / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (hε k).le]
    have hnorm :=
      Optimization.RangeInvarianceNewton.norm_penalizedNormalEquiv_symm_comp_normal_le_one
        (K_α α) P₀ (hε k) w
    exact (mul_le_mul_of_nonneg_left hnorm (hε k).le).trans (hN k hk).le
  rw [hS_split]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans (by linarith)

/-! ### 3. Pure `L²`-Coefficient Uniform Wronskian DAE Stability Estimate -/

private lemma intervalIoo_finiteMeasure_conv {a b : ℝ} :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegrable_of_memLp_conv {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 L))) : IntervalIntegrable f volume 0 L := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := intervalIoo_finiteMeasure_conv
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le, IntegrableOn,
    ← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  exact hf.integrable one_le_two

private lemma intervalIntegral_abs_le_sqrt_mul_norm_conv {L : ℝ} (hL : 0 < L) (f : IntervalL2 L) :
    ∫ t in (0 : ℝ)..L, |f t| ≤ √L * ‖f‖ := by
  have hL1 := MeasureTheory.Lp.integral_norm_le_mul_norm f
  have hpow : ((ENNReal.ofReal (L - 0)) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = √L := by
    rw [sub_zero, show (1 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le, Real.sqrt_eq_rpow]
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, hpow] at hL1
  rw [intervalIntegral.integral_of_le hL.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simpa only [Real.norm_eq_abs] using hL1

private lemma memLp_div_continuous_conv {L c_W : ℝ} (hcW : 0 < c_W) {W B : ℝ → ℝ}
    (hWc : ContinuousOn W (Icc 0 L)) (hW_low : ∀ t ∈ Icc 0 L, c_W ≤ |W t|)
    (hB : MemLp B 2 (volume.restrict (Ioo 0 L))) :
    MemLp (fun t ↦ B t / W t) 2 (volume.restrict (Ioo 0 L)) := by
  have hW_meas : AEStronglyMeasurable (fun t ↦ (W t)⁻¹) (volume.restrict (Ioo 0 L)) :=
    ((hWc.mono Ioo_subset_Icc_self).inv₀ fun t ht h0 ↦ by
      linarith [hW_low t (Ioo_subset_Icc_self ht), h0.symm ▸ abs_zero]).aestronglyMeasurable
      measurableSet_Ioo
  refine (hB.norm.const_mul c_W⁻¹ |>.of_le_mul (hB.aestronglyMeasurable.mul hW_meas) (c := 1)
    ?_).ae_eq (Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [one_mul, Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_inv,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hcW.le) (norm_nonneg _)), Real.norm_eq_abs,
    mul_comm |B t| _]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hcW (hW_low t (Ioo_subset_Icc_self ht)))
    (abs_nonneg _)

private lemma memLp_contOn_mul_conv {f g : ℝ → ℝ} {L : ℝ} (hf : ContinuousOn f (Icc 0 L))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ Icc 0 L, |f x| ≤ M)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 L))) :
    MemLp (fun x ↦ f x * g x) 2 (volume.restrict (Ioo 0 L)) := by
  refine (hg.norm.const_mul M).of_le_mul
    (((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      hg.aestronglyMeasurable) (c := 1) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun x hx ↦ ?_
  rw [one_mul, Real.norm_eq_abs, abs_mul,
    Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _)), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hf_bd x (Ioo_subset_Icc_self hx)) (abs_nonneg _)

private lemma wronskianWeakL2_L2coeff_uniform_bound {L c_W M_B : ℝ} (hL : 0 < L) (hcW : 0 < c_W)
    (hMB : 0 ≤ M_B) :
    let M_E := Real.exp (√L * (c_W⁻¹ * M_B))
    let C_sup := M_E * max 1 (M_E * c_W⁻¹ * √L)
    let C_grad := c_W⁻¹ * (1 + M_B * C_sup)
    let C_W := 1 + √L * C_sup + C_grad
    0 < C_W ∧ ∀ {W B : ℝ → ℝ} (_hWc : ContinuousOn W (Icc 0 L))
      (_hW_low : ∀ t ∈ Icc 0 L, c_W ≤ |W t|)
      (hB : MemLp B 2 (volume.restrict (Ioo 0 L)))
      (_hB_le : ‖hB.toLp B‖ ≤ M_B)
      (dl : IntervalH1 L) (rhs : IntervalL2 L)
      (_hode : ∀ᵐ t ∂volume.restrict (Ioo 0 L),
        W t * TauCeti.W1p.gradient dl t +
          B t * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t) = rhs t),
      ‖dl‖ ≤ C_W *
        (|TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩| + ‖rhs‖) := by
  intro M_E C_sup C_grad C_W
  have hME_pos : 0 < M_E := Real.exp_pos _
  have hCsup_pos : 0 < C_sup := mul_pos hME_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hCgrad_nn : 0 ≤ C_grad := by positivity
  refine ⟨by positivity, fun {W B} hWc hW_low hB hB_le dl rhs hode ↦ ?_⟩
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := intervalIoo_finiteMeasure_conv
  have hW_ne : ∀ t ∈ Icc 0 L, W t ≠ 0 := fun t ht h0 ↦ by
    have := hW_low t ht; rw [h0, abs_zero] at this; linarith
  have ha_mem := memLp_div_continuous_conv hcW hWc hW_low hB
  have ha_int := intervalIntegrable_of_memLp_conv hL ha_mem
  let a_lp : IntervalL2 L := ha_mem.toLp _
  let B_lp : IntervalL2 L := hB.toLp B
  have ha_norm : ‖a_lp‖ ≤ c_W⁻¹ * ‖B_lp‖ := by
    refine (Lp.norm_le_add_of_ae_norm_le (f := a_lp) (g := B_lp) (h := (0 : IntervalL2 L))
      (inv_nonneg.mpr hcW.le) zero_le_one (by
        filter_upwards [ha_mem.coeFn_toLp, hB.coeFn_toLp,
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L)), ae_restrict_mem measurableSet_Ioo] with
          t ha hb hz ht
        rw [ha, hb, hz, Pi.zero_apply, norm_zero, mul_zero, add_zero, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_div]
        exact (div_le_div₀ (abs_nonneg _) le_rfl hcW (hW_low t (Ioo_subset_Icc_self ht))).trans_eq
          (div_eq_inv_mul _ _))).trans_eq (by simp)
  have ha_norm_MB : ‖a_lp‖ ≤ c_W⁻¹ * M_B :=
    ha_norm.trans (mul_le_mul_of_nonneg_left hB_le (inv_nonneg.mpr hcW.le))
  let P : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, B t / W t
  let dl_fn : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t)
  let dl₀ : ℝ := TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩
  have hP_ac := ha_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hE_pos_ac := hP_ac.comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hE_pos_cont : ContinuousOn (fun s ↦ Real.exp (P s)) (Icc 0 L) :=
    uIcc_of_le hL.le ▸ hE_pos_ac.continuousOn'
  have hf_mem := memLp_div_continuous_conv hcW hWc hW_low (Lp.memLp rhs)
  have hf_int := intervalIntegrable_of_memLp_conv hL hf_mem
  have h_prod_int := hf_int.mul_continuousOn (uIcc_of_le hL.le ▸ hE_pos_cont)
  let Q : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, (rhs t / W t) * Real.exp (P t)
  have h_diff_ac :=
    (hE_pos_ac.mul (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL dl)).sub
      (h_prod_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have h_ode_ae : ∀ᵐ t, t ∈ Ioo 0 L →
      W t * TauCeti.W1p.gradient dl t + B t * dl_fn t = rhs t := by
    simpa only [ae_restrict_iff' measurableSet_Ioo] using hode
  have h_ae_zero : ∀ᵐ t, t ∈ uIcc 0 L →
      HasDerivAt (fun s ↦ Real.exp (P s) * dl_fn s - Q s) 0 t := by
    filter_upwards [ha_int.ae_hasDerivAt_integral,
      TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL dl, h_prod_int.ae_hasDerivAt_integral,
      h_ode_ae, volume.ae_ne 0, volume.ae_ne L] with t hP_t hdl_t hQ_t hode_t ht0 htL ht_uIcc
    rw [uIcc_of_le hL.le] at ht_uIcc
    have ht_Ioo : t ∈ Ioo 0 L := ⟨lt_of_le_of_ne ht_uIcc.1 ht0.symm, lt_of_le_of_ne ht_uIcc.2 htL⟩
    have hP_at : HasDerivAt P (B t / W t) t := hP_t (uIcc_of_le hL.le ▸ ht_uIcc) 0 left_mem_uIcc
    have hdl_at := hdl_t (uIoc_of_le hL.le ▸ Ioo_subset_Ioc_self ht_Ioo)
    have hQ_at : HasDerivAt Q ((rhs t / W t) * Real.exp (P t)) t :=
      hQ_t (uIcc_of_le hL.le ▸ ht_uIcc) 0 left_mem_uIcc
    refine ((hP_at.exp.fun_mul hdl_at).sub hQ_at).congr_deriv ?_
    have hode' := hode_t ht_Ioo
    have hWt := hW_ne t ht_uIcc
    have hgrad : TauCeti.W1p.gradient dl t = (rhs t - B t * dl_fn t) / W t := by
      field_simp [hWt]; linarith
    rw [hgrad]; ring
  obtain ⟨K, hK⟩ := h_diff_ac.const_of_ae_hasDerivAt_zero h_ae_zero
  have hK0 : K = dl₀ := by
    have h0 := (hK 0 left_mem_uIcc).symm
    change K = Real.exp (P 0) * dl_fn 0 - Q 0 at h0
    have hdl0 : dl_fn 0 = dl₀ := by simp only [dl_fn, dl₀, projIcc_left hL.le]
    rw [show P 0 = 0 from intervalIntegral.integral_same,
      show Q 0 = 0 from intervalIntegral.integral_same, hdl0, Real.exp_zero, one_mul,
        sub_zero] at h0
    exact h0
  have hrep_eq : ∀ s ∈ Icc 0 L, dl_fn s = Real.exp (-P s) * (dl₀ + Q s) := fun s hs ↦ by
    have hs' := (hK s (uIcc_of_le hL.le ▸ hs)).trans hK0
    change Real.exp (P s) * dl_fn s - Q s = dl₀ at hs'
    have hlin : Real.exp (P s) * dl_fn s = dl₀ + Q s := by linarith
    calc dl_fn s = Real.exp (-P s) * (Real.exp (P s) * dl_fn s) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (-P s) * (dl₀ + Q s) := by rw [hlin]
  have hP_abs : ∀ s ∈ Icc 0 L, |P s| ≤ √L * (c_W⁻¹ * M_B) := fun s hs ↦ by
    have h1 := intervalIntegral.norm_integral_le_integral_norm hs.1 (f := fun t ↦ B t / W t)
      (μ := volume)
    rw [Real.norm_eq_abs] at h1
    have ha_int_abs : IntervalIntegrable (fun t ↦ |a_lp t|) volume 0 L :=
      intervalIntegrable_of_memLp_conv hL (Lp.memLp a_lp).abs
    have h_ae : ∀ᵐ t ∂volume.restrict (uIcc 0 s), ‖B t / W t‖ = |a_lp t| := by
      have h_eq : (fun t ↦ B t / W t) =ᵐ[volume.restrict (Ioo 0 L)] a_lp := ha_mem.coeFn_toLp.symm
      have h_sub_vol : volume.restrict (uIcc 0 s) ≤ volume.restrict (Ioo 0 L) := by
        have : uIcc 0 s ⊆ Icc 0 L := by
          rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
        exact (Measure.restrict_mono this le_rfl).trans_eq
          (Measure.restrict_congr_set Ioo_ae_eq_Icc.symm)
      exact (h_eq.filter_mono (Measure.ae_mono' (Measure.absolutelyContinuous_of_le
        h_sub_vol))).mono fun t ht ↦ by dsimp only at ht; rw [ht, Real.norm_eq_abs]
    have h_eq_int := intervalIntegral.integral_congr_ae (by
      filter_upwards [ae_restrict_iff' measurableSet_uIcc |>.mp h_ae] with t ht ht_mem
      exact ht (uIoc_subset_uIcc ht_mem))
    have h2 : ∫ t in (0 : ℝ)..s, ‖B t / W t‖ ≤ ∫ t in (0 : ℝ)..L, |a_lp t| := by
      rw [h_eq_int]
      exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ha_int_abs
    exact h1.trans (h2.trans ((intervalIntegral_abs_le_sqrt_mul_norm_conv hL a_lp).trans
      (mul_le_mul_of_nonneg_left ha_norm_MB (Real.sqrt_nonneg _))))
  have hQ_abs : ∀ s ∈ Icc 0 L, |Q s| ≤ M_E * c_W⁻¹ * √L * ‖rhs‖ := fun s hs ↦ by
    have h1 := intervalIntegral.norm_integral_le_integral_norm hs.1
      (f := fun t ↦ (rhs t / W t) * Real.exp (P t)) (μ := volume)
    rw [Real.norm_eq_abs] at h1
    have hr_int := intervalIntegrable_of_memLp_conv hL (Lp.memLp rhs)
    have hsub : uIcc 0 s ⊆ uIcc 0 L := by
      rw [uIcc_of_le hL.le, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have h2 := intervalIntegral.integral_mono_on hs.1 (h_prod_int.mono_set hsub).norm
      ((hr_int.mono_set hsub).abs.const_mul (M_E * c_W⁻¹)) fun t ht ↦ by
        have ht_Icc : t ∈ Icc 0 L := ⟨ht.1, ht.2.trans hs.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _)]
        have hE : Real.exp (P t) ≤ M_E :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans (hP_abs t ht_Icc))
        calc |rhs t| / |W t| * Real.exp (P t)
            ≤ (|rhs t| / c_W) * M_E := mul_le_mul
                (div_le_div_of_nonneg_left (abs_nonneg _) hcW (hW_low t ht_Icc)) hE
                (Real.exp_pos _).le (div_nonneg (abs_nonneg _) hcW.le)
          _ = (M_E * c_W⁻¹) * |rhs t| := by ring
    have h3 := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _))
      (hr_int.abs.const_mul (M_E * c_W⁻¹))
    rw [intervalIntegral.integral_const_mul (a := (0 : ℝ)) (b := L)] at h3
    exact h1.trans (h2.trans (h3.trans ((mul_le_mul_of_nonneg_left
      (intervalIntegral_abs_le_sqrt_mul_norm_conv hL rhs) (by positivity)).trans_eq (by ring))))
  have hdl_sup : ∀ s ∈ Icc 0 L, |dl_fn s| ≤ C_sup * (|dl₀| + ‖rhs‖) := fun s hs ↦ by
    rw [hrep_eq s hs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hE : Real.exp (-P s) ≤ M_E := Real.exp_le_exp.mpr ((neg_le_abs _).trans (hP_abs s hs))
    have hQ : |dl₀ + Q s| ≤ max 1 (M_E * c_W⁻¹ * √L) * (|dl₀| + ‖rhs‖) := by
      have h1 : |dl₀| ≤ max 1 (M_E * c_W⁻¹ * √L) * |dl₀| :=
        le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
      have h2 : M_E * c_W⁻¹ * √L * ‖rhs‖ ≤ max 1 (M_E * c_W⁻¹ * √L) * ‖rhs‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      exact (abs_add_le _ _).trans (by linarith [hQ_abs s hs])
    exact (mul_le_mul hE hQ (abs_nonneg _) hME_pos.le).trans_eq (by dsimp only [C_sup]; ring)
  let S : ℝ := C_sup * (|dl₀| + ‖rhs‖)
  have hS_nn : 0 ≤ S := mul_nonneg hCsup_pos.le (by positivity)
  have h_val_norm : ‖TauCeti.W1p.value dl‖ ≤ √L * S := by
    have hconst_mem : MemLp (fun _ : ℝ ↦ S) 2 (volume.restrict (Ioo 0 L)) := memLp_const S
    have hle_const : ‖TauCeti.W1p.value dl‖ ≤ ‖hconst_mem.toLp (fun _ ↦ S)‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL dl,
        hconst_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t hv hc ht
      rw [hv, hc, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hS_nn]
      exact hdl_sup t (Ioo_subset_Icc_self ht)
    have hne0 : volume.restrict (Ioo 0 L) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; linarith
    have hcn : ‖hconst_mem.toLp (fun _ ↦ S)‖ = √L * S := by
      rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.eLpNorm_const _ (by norm_num) hne0,
        Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_mul,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg hS_nn, ENNReal.toReal_ofReal hS_nn,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le, Real.sqrt_eq_rpow,
        ENNReal.toReal_ofNat, one_div]; ring
    exact hle_const.trans_eq hcn
  have h_grad_norm : ‖TauCeti.W1p.gradient dl‖ ≤ C_grad * (|dl₀| + ‖rhs‖) := by
    have hdom := Lp.norm_le_add_of_ae_norm_le (f := TauCeti.W1p.gradient dl) (g := rhs)
      (h := B_lp) (a := c_W⁻¹) (b := c_W⁻¹ * S) (inv_nonneg.mpr hcW.le) (by positivity) (by
        filter_upwards [hode, hB.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with
          t htode hBt ht_mem
        have ht_Icc := Ioo_subset_Icc_self ht_mem
        have hWt := hW_ne t ht_Icc
        have hgrad : TauCeti.W1p.gradient dl t = (W t)⁻¹ * (rhs t - B t * dl_fn t) := by
          field_simp [hWt]; linarith
        rw [hgrad, hBt, Real.norm_eq_abs, abs_mul, abs_inv, Real.norm_eq_abs, Real.norm_eq_abs]
        have hBdl : |B t * dl_fn t| ≤ S * |B t| := by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hdl_sup t ht_Icc) (abs_nonneg _)
        have htri : |rhs t - B t * dl_fn t| ≤ |rhs t| + S * |B t| :=
          (abs_sub _ _).trans (add_le_add le_rfl hBdl)
        exact (mul_le_mul (inv_anti₀ hcW (hW_low t ht_Icc)) htri (abs_nonneg _)
          (inv_nonneg.mpr hcW.le)).trans_eq (by ring))
    have h_rhs_le : c_W⁻¹ * ‖rhs‖ ≤ c_W⁻¹ * (|dl₀| + ‖rhs‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (inv_nonneg.mpr hcW.le)
    have hB_le' : c_W⁻¹ * S * ‖B_lp‖ ≤ c_W⁻¹ * S * M_B :=
      mul_le_mul_of_nonneg_left hB_le (mul_nonneg (inv_nonneg.mpr hcW.le) hS_nn)
    calc ‖TauCeti.W1p.gradient dl‖ ≤ c_W⁻¹ * ‖rhs‖ + c_W⁻¹ * S * ‖B_lp‖ := hdom
      _ ≤ c_W⁻¹ * (|dl₀| + ‖rhs‖) + c_W⁻¹ * S * M_B := add_le_add h_rhs_le hB_le'
      _ = C_grad * (|dl₀| + ‖rhs‖) := by dsimp only [S, C_grad]; ring
  have hsq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq dl
  have hsum : ‖dl‖ ≤ ‖TauCeti.W1p.value dl‖ + ‖TauCeti.W1p.gradient dl‖ := by
    nlinarith [norm_nonneg dl, norm_nonneg (TauCeti.W1p.value dl),
      norm_nonneg (TauCeti.W1p.gradient dl)]
  calc ‖dl‖ ≤ √L * (C_sup * (|dl₀| + ‖rhs‖)) + C_grad * (|dl₀| + ‖rhs‖) :=
        hsum.trans (add_le_add h_val_norm h_grad_norm)
    _ ≤ C_W * (|dl₀| + ‖rhs‖) := by
        dsimp only [C_W]; nlinarith [show 0 ≤ |dl₀| + ‖rhs‖ by positivity]

/-- Pure `L²`-coefficient uniform `H¹(0, L) × L²(0, L)` stability estimate for the coupled
Wronskian DAE system (`fracCauchy.tex:1230–1255`), replacing pointwise `L^∞` bounds on `d₁, d₂`
by `L²(0, L)` norm bounds `‖d_j‖_{L²} ≤ M_d`. -/
theorem wronskianDAE_H1L2_L2coeff_uniform_bound {L c_W c_D M_U M_d : ℝ} (hL : 0 < L)
    (hcW : 0 < c_W) (hcD : 0 < c_D) (hMU : 0 ≤ M_U) (hMd : 0 ≤ M_d) :
    ∃ C > 0, ∀ (U₁ U₂ Ux₁ Ux₂ W : ℝ → ℝ) (d₁ d₂ : ℝ → ℝ) (dl : IntervalH1 L)
      (dgam b₁ b₂ : IntervalL2 L),
      ContinuousOn U₁ (Icc 0 L) → ContinuousOn U₂ (Icc 0 L) →
      ContinuousOn Ux₁ (Icc 0 L) → ContinuousOn Ux₂ (Icc 0 L) →
      (∀ x ∈ Icc 0 L, |U₁ x| ≤ M_U ∧ |U₂ x| ≤ M_U ∧ |Ux₁ x| ≤ M_U ∧ |Ux₂ x| ≤ M_U) →
      (∀ x ∈ Icc 0 L, W x = Ux₁ x * U₂ x - Ux₂ x * U₁ x ∧ c_W ≤ |W x| ∧
        c_D ≤ U₁ x ^ 2 + U₂ x ^ 2) →
      ∀ (hd₁ : MemLp d₁ 2 (volume.restrict (Ioo 0 L)))
        (hd₂ : MemLp d₂ 2 (volume.restrict (Ioo 0 L))),
        ‖hd₁.toLp d₁‖ ≤ M_d → ‖hd₂.toLp d₂‖ ≤ M_d →
        (∀ᵐ x ∂volume.restrict (Ioo 0 L),
          -Ux₁ x * TauCeti.W1p.gradient dl x +
            d₁ x * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) +
            U₁ x * dgam x = b₁ x) →
        (∀ᵐ x ∂volume.restrict (Ioo 0 L),
          -Ux₂ x * TauCeti.W1p.gradient dl x +
            d₂ x * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) +
            U₂ x * dgam x = b₂ x) →
        ‖dl‖ + ‖dgam‖ ≤ C *
          (|TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩| +
            ‖b₁‖ + ‖b₂‖) := by
  have hW_bd := wronskianWeakL2_L2coeff_uniform_bound hL hcW (by positivity : 0 ≤ 2 * M_U * M_d)
  let M_E := Real.exp (√L * (c_W⁻¹ * (2 * M_U * M_d)))
  let C_sup := M_E * max 1 (M_E * c_W⁻¹ * √L)
  let C_grad := c_W⁻¹ * (1 + (2 * M_U * M_d) * C_sup)
  let C_W := 1 + √L * C_sup + C_grad
  have hCW_pos : 0 < C_W := hW_bd.1
  let S_L : ℝ := TauCeti.sobolevIntervalConst L
  have hSL_nn : 0 ≤ S_L := (TauCeti.sobolevIntervalConst_pos hL).le
  let K_dl : ℝ := C_W * max 1 M_U
  let K_gam : ℝ := c_D⁻¹ * (M_U + (2 * M_U ^ 2 + 2 * M_U * M_d * S_L) * K_dl)
  refine ⟨K_dl + K_gam, by positivity, ?_⟩
  intro U₁ U₂ Ux₁ Ux₂ W d₁ d₂ dl dgam b₁ b₂ hU₁ hU₂ hUx₁ hUx₂ hU_bd hW_prop
    hd₁ hd₂ hd₁_norm hd₂_norm heq₁ heq₂
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := intervalIoo_finiteMeasure_conv
  let B : ℝ → ℝ := fun x ↦ U₁ x * d₂ x - U₂ x * d₁ x
  let rhs_fn : ℝ → ℝ := fun x ↦ U₁ x * b₂ x - U₂ x * b₁ x
  have hB₁_mem : MemLp (fun x ↦ U₁ x * d₂ x) 2 (volume.restrict (Ioo 0 L)) :=
    memLp_contOn_mul_conv hU₁ hMU (fun x hx ↦ (hU_bd x hx).1) hd₂
  have hB₂_mem : MemLp (fun x ↦ U₂ x * d₁ x) 2 (volume.restrict (Ioo 0 L)) :=
    memLp_contOn_mul_conv hU₂ hMU (fun x hx ↦ (hU_bd x hx).2.1) hd₁
  have hB_mem : MemLp B 2 (volume.restrict (Ioo 0 L)) := hB₁_mem.sub hB₂_mem
  have hrhs_mem : MemLp rhs_fn 2 (volume.restrict (Ioo 0 L)) :=
    (memLp_contOn_mul_conv hU₁ hMU (fun x hx ↦ (hU_bd x hx).1) (Lp.memLp b₂)).sub
      (memLp_contOn_mul_conv hU₂ hMU (fun x hx ↦ (hU_bd x hx).2.1) (Lp.memLp b₁))
  let rhs : IntervalL2 L := hrhs_mem.toLp _
  have hWc : ContinuousOn W (Icc 0 L) :=
    ((hUx₁.mul hU₂).sub (hUx₂.mul hU₁)).congr fun x hx ↦ (hW_prop x hx).1
  have hW_low : ∀ x ∈ Icc 0 L, c_W ≤ |W x| := fun x hx ↦ (hW_prop x hx).2.1
  have hB_norm : ‖hB_mem.toLp B‖ ≤ 2 * M_U * M_d := by
    have hm1 : ‖hB₁_mem.toLp _‖ ≤ M_U * M_d := by
      have hdom := Lp.norm_le_add_of_ae_norm_le (f := hB₁_mem.toLp _) (g := hd₂.toLp d₂)
        (h := (0 : IntervalL2 L)) hMU zero_le_one (by
          filter_upwards [hB₁_mem.coeFn_toLp, hd₂.coeFn_toLp,
            Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L)), ae_restrict_mem measurableSet_Ioo] with
            x hb hd hz hx
          rw [hb, hd, hz, Pi.zero_apply, norm_zero, mul_zero, add_zero, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hU_bd x (Ioo_subset_Icc_self hx)).1 (abs_nonneg _))
      rw [norm_zero, mul_zero, add_zero] at hdom
      exact hdom.trans (mul_le_mul_of_nonneg_left hd₂_norm hMU)
    have hm2 : ‖hB₂_mem.toLp _‖ ≤ M_U * M_d := by
      have hdom := Lp.norm_le_add_of_ae_norm_le (f := hB₂_mem.toLp _) (g := hd₁.toLp d₁)
        (h := (0 : IntervalL2 L)) hMU zero_le_one (by
          filter_upwards [hB₂_mem.coeFn_toLp, hd₁.coeFn_toLp,
            Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L)), ae_restrict_mem measurableSet_Ioo] with
            x hb hd hz hx
          rw [hb, hd, hz, Pi.zero_apply, norm_zero, mul_zero, add_zero, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hU_bd x (Ioo_subset_Icc_self hx)).2.1 (abs_nonneg _))
      rw [norm_zero, mul_zero, add_zero] at hdom
      exact hdom.trans (mul_le_mul_of_nonneg_left hd₁_norm hMU)
    have hB_eq : hB_mem.toLp B = hB₁_mem.toLp _ - hB₂_mem.toLp _ := Lp.ext (by
      filter_upwards [hB_mem.coeFn_toLp, Lp.coeFn_sub (hB₁_mem.toLp _) (hB₂_mem.toLp _),
        hB₁_mem.coeFn_toLp, hB₂_mem.coeFn_toLp] with x ha hb hc hd
      rw [ha, hb, Pi.sub_apply, hc, hd])
    rw [hB_eq]
    exact (norm_sub_le _ _).trans ((add_le_add hm1 hm2).trans_eq (by ring))
  have hode : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      W x * TauCeti.W1p.gradient dl x +
        B x * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) = rhs x := by
    filter_upwards [heq₁, heq₂, hrhs_mem.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with x h1 h2 hr hx
    rw [hr, (hW_prop x (Ioo_subset_Icc_self hx)).1]
    dsimp only [B, rhs_fn]
    linear_combination U₁ x * h2 - U₂ x * h1
  have hrhs_norm : ‖rhs‖ ≤ M_U * (‖b₁‖ + ‖b₂‖) := by
    have hdom := Lp.norm_le_add_of_ae_norm_le (f := rhs) (g := b₁) (h := b₂) hMU hMU (by
      filter_upwards [hrhs_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hr hx
      have hxU := hU_bd x (Ioo_subset_Icc_self hx)
      rw [hr, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp only [rhs_fn]
      have h1 : |U₁ x * b₂ x| ≤ M_U * |b₂ x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxU.1 (abs_nonneg _)
      have h2 : |U₂ x * b₁ x| ≤ M_U * |b₁ x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxU.2.1 (abs_nonneg _)
      exact (abs_sub _ _).trans (by linarith))
    linarith
  let dl₀ : ℝ := TauCeti.W1p.intervalRepresentativeL hL dl ⟨0, left_mem_Icc.mpr hL.le⟩
  let N_rhs : ℝ := |dl₀| + ‖b₁‖ + ‖b₂‖
  have hN_nn : 0 ≤ N_rhs := by positivity
  have hdl_le : ‖dl‖ ≤ K_dl * N_rhs := by
    have hraw := hW_bd.2 hWc hW_low hB_mem hB_norm dl rhs hode
    have h1 : |dl₀| ≤ max 1 M_U * |dl₀| := le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
    have h2 : ‖rhs‖ ≤ max 1 M_U * (‖b₁‖ + ‖b₂‖) :=
      hrhs_norm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    calc ‖dl‖ ≤ C_W * (|dl₀| + ‖rhs‖) := hraw
      _ ≤ C_W * (max 1 M_U * N_rhs) := by
          refine mul_le_mul_of_nonneg_left ?_ hCW_pos.le
          dsimp only [N_rhs]; linarith
      _ = K_dl * N_rhs := by dsimp only [K_dl]; ring
  let absL2 : IntervalL2 L → IntervalL2 L := fun f ↦ (Lp.memLp f).abs.toLp _
  have habs_norm : ∀ f : IntervalL2 L, ‖absL2 f‖ ≤ ‖f‖ := fun f ↦ by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(Lp.memLp f).abs.coeFn_toLp] with x hx
    change ‖((Lp.memLp f).abs.toLp _ : ℝ → ℝ) x‖ ≤ ‖f x‖
    rw [hx, Pi.abs_apply, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
  let d₁_lp : IntervalL2 L := hd₁.toLp d₁
  let d₂_lp : IntervalL2 L := hd₂.toLp d₂
  let g_b : IntervalL2 L := absL2 b₁ + absL2 b₂
  let g_u : IntervalL2 L :=
    (2 * M_U ^ 2) • absL2 (TauCeti.W1p.gradient dl) +
      (M_U * (S_L * ‖dl‖)) • (absL2 d₁_lp + absL2 d₂_lp)
  have hdgam_le : ‖dgam‖ ≤ K_gam * N_rhs := by
    have hdom := Lp.norm_le_add_of_ae_norm_le (f := dgam) (g := g_b) (h := g_u)
      (a := c_D⁻¹ * M_U) (b := c_D⁻¹) (by positivity) (by positivity) (by
        filter_upwards [heq₁, heq₂, hd₁.coeFn_toLp, hd₂.coeFn_toLp,
          Lp.coeFn_add (absL2 b₁) (absL2 b₂),
          Lp.coeFn_add ((2 * M_U ^ 2) • absL2 (TauCeti.W1p.gradient dl))
            ((M_U * (S_L * ‖dl‖)) • (absL2 d₁_lp + absL2 d₂_lp)),
          Lp.coeFn_smul (2 * M_U ^ 2) (absL2 (TauCeti.W1p.gradient dl)),
          Lp.coeFn_smul (M_U * (S_L * ‖dl‖)) (absL2 d₁_lp + absL2 d₂_lp),
          Lp.coeFn_add (absL2 d₁_lp) (absL2 d₂_lp),
          (Lp.memLp b₁).abs.coeFn_toLp, (Lp.memLp b₂).abs.coeFn_toLp,
          (Lp.memLp (TauCeti.W1p.gradient dl)).abs.coeFn_toLp,
          (Lp.memLp d₁_lp).abs.coeFn_toLp, (Lp.memLp d₂_lp).abs.coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with x h1 h2 hd1f hd2f hgb hgu hsm1 hsm2 hda
            hb1a hb2a hga hd1a hd2a hx
        have hxU := hU_bd x (Ioo_subset_Icc_self hx)
        have hD := (hW_prop x (Ioo_subset_Icc_self hx)).2.2
        have hD_pos : 0 < U₁ x ^ 2 + U₂ x ^ 2 := hcD.trans_le hD
        have hcomb : (U₁ x ^ 2 + U₂ x ^ 2) * dgam x =
            U₁ x * b₁ x + U₂ x * b₂ x + (U₁ x * Ux₁ x + U₂ x * Ux₂ x) *
              TauCeti.W1p.gradient dl x -
            (U₁ x * d₁ x + U₂ x * d₂ x) *
              TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) := by
          linear_combination U₁ x * h1 + U₂ x * h2
        let num_x : ℝ :=
          U₁ x * b₁ x + U₂ x * b₂ x +
            (U₁ x * Ux₁ x + U₂ x * Ux₂ x) * TauCeti.W1p.gradient dl x -
            (U₁ x * d₁ x + U₂ x * d₂ x) *
              TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)
        have hdgam_eq : dgam x = (U₁ x ^ 2 + U₂ x ^ 2)⁻¹ * num_x := by
          dsimp only [num_x]; rw [← hcomb]; field_simp [hD_pos.ne']
        have hgb_eq : g_b x = |b₁ x| + |b₂ x| := by
          dsimp only [g_b, absL2] at hgb hb1a hb2a ⊢; rw [hgb, Pi.add_apply, hb1a, hb2a]; rfl
        have hgu_eq : g_u x =
            (2 * M_U ^ 2) * |TauCeti.W1p.gradient dl x| +
              (M_U * (S_L * ‖dl‖)) * (|d₁ x| + |d₂ x|) := by
          dsimp only [g_u, absL2, d₁_lp, d₂_lp] at hgu hsm1 hsm2 hda hga hd1a hd2a hd1f hd2f ⊢
          rw [hgu, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul, hga, hda, Pi.add_apply, hd1a, hd2a]
          simp only [Pi.abs_apply, hd1f, hd2f]
        have hnn_b : 0 ≤ |b₁ x| + |b₂ x| := by positivity
        have hnn_u : 0 ≤ (2 * M_U ^ 2) * |TauCeti.W1p.gradient dl x| +
            (M_U * (S_L * ‖dl‖)) * (|d₁ x| + |d₂ x|) := by positivity
        rw [Real.norm_eq_abs, hdgam_eq, abs_mul, abs_inv,
          Real.norm_of_nonneg (by rw [hgb_eq]; exact hnn_b),
          Real.norm_of_nonneg (by rw [hgu_eq]; exact hnn_u), hgb_eq, hgu_eq,
          abs_of_pos hD_pos]
        have ht1 : |U₁ x * b₁ x + U₂ x * b₂ x| ≤ M_U * (|b₁ x| + |b₂ x|) := by
          have p1 : |U₁ x * b₁ x| ≤ M_U * |b₁ x| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxU.1 (abs_nonneg _)
          have p2 : |U₂ x * b₂ x| ≤ M_U * |b₂ x| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxU.2.1 (abs_nonneg _)
          exact (abs_add_le _ _).trans (by linarith)
        have ht2 : |(U₁ x * Ux₁ x + U₂ x * Ux₂ x) * TauCeti.W1p.gradient dl x| ≤
            (2 * M_U ^ 2) * |TauCeti.W1p.gradient dl x| := by
          rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have q1 : |U₁ x * Ux₁ x| ≤ M_U ^ 2 := by
            rw [abs_mul, sq]; exact mul_le_mul hxU.1 hxU.2.2.1 (abs_nonneg _) hMU
          have q2 : |U₂ x * Ux₂ x| ≤ M_U ^ 2 := by
            rw [abs_mul, sq]; exact mul_le_mul hxU.2.1 hxU.2.2.2 (abs_nonneg _) hMU
          exact (abs_add_le _ _).trans (by linarith)
        have hdl_pt : |TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)| ≤
            S_L * ‖dl‖ := by
          simpa only [sub_zero] using
            TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hL dl
              (projIcc 0 L hL.le x)
        have ht3 : |(U₁ x * d₁ x + U₂ x * d₂ x) *
            TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)| ≤
            (M_U * (S_L * ‖dl‖)) * (|d₁ x| + |d₂ x|) := by
          rw [abs_mul]
          have hd_sum : |U₁ x * d₁ x + U₂ x * d₂ x| ≤ M_U * (|d₁ x| + |d₂ x|) := by
            have r1 : |U₁ x * d₁ x| ≤ M_U * |d₁ x| := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxU.1 (abs_nonneg _)
            have r2 : |U₂ x * d₂ x| ≤ M_U * |d₂ x| := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxU.2.1 (abs_nonneg _)
            exact (abs_add_le _ _).trans (by linarith)
          exact (mul_le_mul hd_sum hdl_pt (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have hsum_abs : |num_x| ≤ M_U * (|b₁ x| + |b₂ x|) +
              ((2 * M_U ^ 2) * |TauCeti.W1p.gradient dl x| +
                (M_U * (S_L * ‖dl‖)) * (|d₁ x| + |d₂ x|)) := by
          have hsub := abs_sub (U₁ x * b₁ x + U₂ x * b₂ x + (U₁ x * Ux₁ x + U₂ x * Ux₂ x) *
              TauCeti.W1p.gradient dl x) ((U₁ x * d₁ x + U₂ x * d₂ x) *
              TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x))
          have hadd := abs_add_le (U₁ x * b₁ x + U₂ x * b₂ x)
            ((U₁ x * Ux₁ x + U₂ x * Ux₂ x) * TauCeti.W1p.gradient dl x)
          dsimp only [num_x]; linarith
        calc (U₁ x ^ 2 + U₂ x ^ 2)⁻¹ * |num_x| ≤ c_D⁻¹ * |num_x| :=
              mul_le_mul_of_nonneg_right (inv_anti₀ hcD hD) (abs_nonneg _)
          _ ≤ c_D⁻¹ * (M_U * (|b₁ x| + |b₂ x|) + ((2 * M_U ^ 2) * |TauCeti.W1p.gradient dl x| +
                (M_U * (S_L * ‖dl‖)) * (|d₁ x| + |d₂ x|))) :=
              mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hcD.le)
          _ = c_D⁻¹ * M_U * (|b₁ x| + |b₂ x|) + c_D⁻¹ * ((2 * M_U ^ 2) *
                |TauCeti.W1p.gradient dl x| + (M_U * (S_L * ‖dl‖)) * (|d₁ x| + |d₂ x|)) := by ring)
    have hgb_norm : ‖g_b‖ ≤ N_rhs := by
      calc ‖g_b‖ ≤ ‖absL2 b₁‖ + ‖absL2 b₂‖ := norm_add_le _ _
        _ ≤ ‖b₁‖ + ‖b₂‖ := add_le_add (habs_norm b₁) (habs_norm b₂)
        _ ≤ N_rhs := by dsimp only [N_rhs]; linarith [abs_nonneg dl₀]
    have hdl_sq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq dl
    have hgrad_le_dl : ‖TauCeti.W1p.gradient dl‖ ≤ ‖dl‖ := by
      have : ‖TauCeti.W1p.gradient dl‖ ^ 2 ≤ ‖dl‖ ^ 2 := by
        linarith [sq_nonneg ‖TauCeti.W1p.value dl‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    have hdsum_norm : ‖absL2 d₁_lp + absL2 d₂_lp‖ ≤ 2 * M_d := by
      calc ‖absL2 d₁_lp + absL2 d₂_lp‖ ≤ ‖absL2 d₁_lp‖ + ‖absL2 d₂_lp‖ := norm_add_le _ _
        _ ≤ ‖d₁_lp‖ + ‖d₂_lp‖ := add_le_add (habs_norm d₁_lp) (habs_norm d₂_lp)
        _ ≤ M_d + M_d := add_le_add hd₁_norm hd₂_norm
        _ = 2 * M_d := by ring
    have hgu_norm : ‖g_u‖ ≤ (2 * M_U ^ 2 + 2 * M_U * M_d * S_L) * ‖dl‖ := by
      calc ‖g_u‖ ≤ ‖(2 * M_U ^ 2) • absL2 (TauCeti.W1p.gradient dl)‖ +
            ‖(M_U * (S_L * ‖dl‖)) • (absL2 d₁_lp + absL2 d₂_lp)‖ := norm_add_le _ _
        _ = (2 * M_U ^ 2) * ‖absL2 (TauCeti.W1p.gradient dl)‖ +
            (M_U * (S_L * ‖dl‖)) * ‖absL2 d₁_lp + absL2 d₂_lp‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (by positivity)]
        _ ≤ (2 * M_U ^ 2) * ‖TauCeti.W1p.gradient dl‖ + (M_U * (S_L * ‖dl‖)) * (2 * M_d) :=
            add_le_add (mul_le_mul_of_nonneg_left (habs_norm _) (by positivity))
              (mul_le_mul_of_nonneg_left hdsum_norm (by positivity))
        _ ≤ (2 * M_U ^ 2) * ‖dl‖ + (M_U * (S_L * ‖dl‖)) * (2 * M_d) :=
            add_le_add (mul_le_mul_of_nonneg_left hgrad_le_dl (by positivity)) le_rfl
        _ = (2 * M_U ^ 2 + 2 * M_U * M_d * S_L) * ‖dl‖ := by ring
    calc ‖dgam‖ ≤ c_D⁻¹ * M_U * ‖g_b‖ + c_D⁻¹ * ‖g_u‖ := hdom
      _ ≤ c_D⁻¹ * M_U * N_rhs +
            c_D⁻¹ * ((2 * M_U ^ 2 + 2 * M_U * M_d * S_L) * (K_dl * N_rhs)) :=
          add_le_add (mul_le_mul_of_nonneg_left hgb_norm (by positivity))
            (mul_le_mul_of_nonneg_left (hgu_norm.trans
              (mul_le_mul_of_nonneg_left hdl_le (by positivity))) (inv_nonneg.mpr hcD.le))
      _ = K_gam * N_rhs := by dsimp only [K_gam]; ring
  exact (add_le_add hdl_le hdgam_le).trans_eq (by dsimp only [K_dl, K_gam, N_rhs]; ring)

private lemma le_pow_mul_add_of_step_conv {c η : ℝ} (hc₀ : 0 ≤ c) (hη : 0 ≤ η) {e : ℕ → ℝ}
    {N K_max : ℕ} (hstep : ∀ m < K_max, e (N + m + 1) ≤ c * e (N + m) + (1 - c) * η) :
    ∀ m ≤ K_max, e (N + m) ≤ c ^ m * e N + η := by
  intro m hm; induction m with
  | zero => simp [hη]
  | succ m ih =>
    have hm_lt : m < K_max := Nat.lt_of_succ_le hm
    have hmul := mul_le_mul_of_nonneg_left (ih hm_lt.le) hc₀
    rw [show N + (m + 1) = N + m + 1 by omega]
    linarith [hstep m hm_lt,
      show c * (c ^ m * e N + η) + (1 - c) * η = c ^ (m + 1) * e N + η by ring]

private lemma mem_ball_iter_conv {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {F : X → Y} {K : X →L[ℝ] Y} {P₀ : X →L[ℝ] Z} {r : X → X} {x_star x₀ : X} {ρ : ℝ}
    {h hδ : Y} {p₀ : Z} {δ ν : ℝ}
    (hrange : Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
      F K P₀ r (Metric.ball x_star ρ) x_star (1 / 2))
    (hF : F x_star = h) (hP : P₀ x_star = p₀) (hδ_err : ‖hδ - h‖ ≤ δ)
    (hx₀ : ‖x₀ - x_star‖ < (1 / 2 : ℝ) * ρ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    {N : ℕ} (hν_bd : ∀ k < N, (2 * √(ε k))⁻¹ * δ ≤ ν)
    (hν_lt : ν < (1 / 2 : ℝ) * ρ - ‖x₀ - x_star‖) :
    ∀ n ≤ N, Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
      F K P₀ p₀ x₀ hδ ε hε n ∈ Metric.ball x_star ρ := by
  have hρ : 0 < ρ := by linarith [norm_nonneg (x₀ - x_star)]
  intro n hn; induction n with
  | zero =>
    rw [Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter_zero, Metric.mem_ball,
      dist_eq_norm]
    linarith
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hn
    have hk_ball := ih hk_lt.le
    rw [Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter_succ, Metric.mem_ball,
      dist_eq_norm]
    have hstep := Optimization.RangeInvarianceNewton.norm_frozenNewtonPenaltyStep_sub_le
      hrange hF hP x₀ hδ_err (hε k) hk_ball
    have hprev : ‖Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
        F K P₀ p₀ x₀ hδ ε hε k - x_star‖ < ρ := by
      rwa [Metric.mem_ball, dist_eq_norm] at hk_ball
    linarith [hν_bd k hk_lt,
      Optimization.RangeInvarianceNewton.norm_smul_penalizedNormalEquiv_symm_le K P₀ (hε k)
        (x₀ - x_star)]

/-- Abstract Hilbert-space varying-`α` noisy penalized frozen Newton convergence as `δ → 0⁺`
with `α(δ) → 1⁻`, `K_α → K₁`, and `x_alpha → x_dag`. -/
theorem tendsto_frozenNewtonPenaltyIter_varying_alpha {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (P₀ : X →L[ℝ] Z) (K₁ : X →L[ℝ] Y)
    (K_α : ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 → (X →L[ℝ] Y))
    (F_α : ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 → (X → Y))
    (hker₁ : ∀ x, K₁ x = 0 → P₀ x = 0 → x = 0)
    (hK_lim : Tendsto (fun β ↦ if h : β ∈ Ioo (0 : ℝ) 1 then ‖K_α h - K₁‖ else 0)
      (nhdsWithin 1 (Iio 1)) (𝓝 0))
    {α_lo : ℝ} (hα_lo : α_lo ∈ Ioo (0 : ℝ) 1)
    (x_dag x₀ : X) (x_alpha : ℝ → X)
    (hx_lim : Tendsto x_alpha (nhdsWithin 1 (Iio 1)) (𝓝 x_dag))
    (p₀ : Z) (h_exact : Y) {ρ : ℝ} (hρ_pos : 0 < ρ) (hx₀ : ‖x₀ - x_dag‖ < ρ / 4)
    (hF_alpha : ∀ {β : ℝ} (hβ : β ∈ Ioo 0 1), α_lo ≤ β → F_α hβ (x_alpha β) = h_exact)
    (hP_alpha : ∀ {β : ℝ}, β ∈ Ico α_lo 1 → P₀ (x_alpha β) = p₀)
    (hrange_all : ∀ {β : ℝ} (hβ : β ∈ Ioo 0 1),
      ‖x_alpha β - x_dag‖ < ρ / 4 → ‖x₀ - x_alpha β‖ < ρ / 2 →
      ∃ r : X → X, Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
        (F_α hβ) (K_α hβ) P₀ r (Metric.ball (x_alpha β) ρ) (x_alpha β) (1 / 2))
    {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {α : ℝ → ℝ} (hα_in : ∀ᶠ δ in nhdsWithin 0 (Ioi 0), α δ ∈ Ioo 0 1)
    (hα_lim : Tendsto α (nhdsWithin 0 (Ioi 0)) (𝓝 1))
    {h_noisy : ℝ → Y} {c : ℝ} (hc_pos : 0 < c)
    (h_noisy_le : ∀ᶠ δ in nhdsWithin 0 (Ioi 0), ‖h_noisy δ - h_exact‖ ≤ c * δ)
    {n_star : ℝ → ℕ} (hn_top : Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop)
    (hδ_stop : Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∃ hα : α δ ∈ Ioo 0 1,
      ∀ n ≤ n_star δ,
        Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (F_α hα) (K_α hα) P₀ p₀ x₀ (h_noisy δ)
          (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈
            Metric.ball (x_alpha (α δ)) ρ) ∧
    Tendsto (fun δ ↦
      if hα : α δ ∈ Ioo 0 1 then
        ‖Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
            (F_α hα) (K_α hα) P₀ p₀ x₀ (h_noisy δ)
            (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ) -
          x_alpha (α δ)‖
      else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hα_Iio : Tendsto α (nhdsWithin 0 (Ioi 0)) (nhdsWithin 1 (Iio 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hα_lim, hα_in.mono fun _ h ↦ h.2⟩
  let ε : ℕ → ℝ := fun k ↦ ε₀ * θ ^ k
  have hε : ∀ k, 0 < ε k := fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)
  have hε_anti : Antitone ε := fun _ _ hmn ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ₀.le hθ₁.le hmn) hε₀.le
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀.le hθ₁).const_mul ε₀
  let ν : ℝ → ℝ := fun δ ↦ (c / 2) * √(δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1)))
  have hν_lim : Tendsto ν (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hc0 : Continuous (fun t : ℝ ↦ (c / 2) * √t) := by fun_prop
    have h0 : Tendsto (fun t : ℝ ↦ (c / 2) * √t) (𝓝 0) (𝓝 ((c / 2) * √0)) :=
      hc0.continuousAt.tendsto
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h0.comp hδ_stop
  have hν_bd : ∀ {δ : ℝ}, 0 < δ → ∀ {k : ℕ}, k < n_star δ →
      (2 * √(ε k))⁻¹ * (c * δ) ≤ ν δ := fun {δ} hδ_pos {k} hk ↦ by
    have hεm : 0 < ε (n_star δ - 1) := hε _
    have hrt_le : 2 * √(ε (n_star δ - 1)) ≤ 2 * √(ε k) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hε_anti (Nat.le_sub_one_of_lt hk))) zero_le_two
    have hinv_le : (2 * √(ε k))⁻¹ ≤ (2 * √(ε (n_star δ - 1)))⁻¹ :=
      inv_anti₀ (by positivity) hrt_le
    calc (2 * √(ε k))⁻¹ * (c * δ)
        ≤ (2 * √(ε (n_star δ - 1)))⁻¹ * (c * δ) :=
          mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = (c / 2) * √(δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1))) := by
          rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ_pos.le]
          dsimp only [ε]
          field_simp [(Real.sqrt_pos.mpr hεm).ne']
  have hx_alpha_norm : Tendsto (fun β ↦ ‖x_alpha β - x_dag‖) (nhdsWithin 1 (Iio 1)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hx_lim)
  have hα_ge_lo : ∀ᶠ β in nhdsWithin 1 (Iio 1), α_lo ≤ β := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨1 - α_lo, sub_pos.mpr hα_lo.2, fun {β} hdist hlt ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hdist; linarith
  have hball_ev : ∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∃ hα : α δ ∈ Ioo 0 1,
      ∀ n ≤ n_star δ,
        Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (F_α hα) (K_α hα) P₀ p₀ x₀ (h_noisy δ) ε hε n ∈ Metric.ball (x_alpha (α δ)) ρ := by
    filter_upwards [self_mem_nhdsWithin, hα_in, hα_Iio.eventually hα_ge_lo,
      (hx_alpha_norm.comp hα_Iio).eventually (gt_mem_nhds (by linarith : 0 < ρ / 8)),
      h_noisy_le, hν_lim.eventually (gt_mem_nhds (by linarith : 0 < ρ / 8))] with
      δ hδ_pos hα hα_lo_le hx_close hδ_err hν_lt
    dsimp only [Function.comp_def] at hx_close
    have hα_ico : α δ ∈ Ico α_lo 1 := ⟨hα_lo_le, hα.2⟩
    have hxa_lt : ‖x_alpha (α δ) - x_dag‖ < ρ / 4 := by linarith
    have hx₀_a : ‖x₀ - x_alpha (α δ)‖ < ρ / 2 := by
      have htri : ‖x₀ - x_alpha (α δ)‖ ≤ ‖x₀ - x_dag‖ + ‖x_dag - x_alpha (α δ)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (x₀ - x_dag) (x_dag - x_alpha (α δ))
      rw [norm_sub_rev x_dag (x_alpha (α δ))] at htri
      linarith
    obtain ⟨r, hr_ri⟩ := hrange_all hα hxa_lt hx₀_a
    have hν_gap : ν δ < (1 / 2 : ℝ) * ρ - ‖x₀ - x_alpha (α δ)‖ := by
      have htri : ‖x₀ - x_alpha (α δ)‖ ≤ ‖x₀ - x_dag‖ + ‖x_dag - x_alpha (α δ)‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (x₀ - x_dag) (x_dag - x_alpha (α δ))
      rw [norm_sub_rev x_dag (x_alpha (α δ))] at htri
      linarith
    exact ⟨hα, mem_ball_iter_conv hr_ri (hF_alpha hα hα_lo_le) (hP_alpha hα_ico) hδ_err
      (by linarith) hε (fun {k} hk ↦ hν_bd hδ_pos hk) hν_gap⟩
  refine ⟨hball_ev, ?_⟩
  let K_tot : ℝ → (X →L[ℝ] Y) := fun β ↦ if h : β ∈ Ioo 0 1 then K_α h else K₁
  have hK_tot_lim : Tendsto (fun β ↦ ‖K_tot β - K₁‖) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
    refine hK_lim.congr fun β ↦ ?_
    dsimp only [K_tot]
    split_ifs <;> simp only [sub_self, norm_zero]
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  obtain ⟨N, α_lo', hα_lo', hbias⟩ := tendsto_smul_penalizedNormalEquiv_symm_uniform
    P₀ K₁ K_tot hker₁ hK_tot_lim x₀ x_dag x_alpha hx_lim hε hε_lim (η / 6) (by linarith)
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * ρ) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const ρ
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hpow.eventually (gt_mem_nhds (by linarith : 0 < η / 3)))
  have hα_ge_lo' : ∀ᶠ β in nhdsWithin 1 (Iio 1), α_lo' ≤ β := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨1 - α_lo', sub_pos.mpr hα_lo'.2, fun {β} hdist hlt ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hdist; linarith
  filter_upwards [self_mem_nhdsWithin, hball_ev, hα_Iio.eventually hα_ge_lo,
    hα_Iio.eventually hα_ge_lo',
    (hx_alpha_norm.comp hα_Iio).eventually (gt_mem_nhds (by linarith : 0 < ρ / 4)),
    h_noisy_le, hn_top.eventually (eventually_ge_atTop (N + M)),
    hν_lim.eventually (gt_mem_nhds (by linarith : 0 < η / 6))] with
    δ hδ_pos ⟨hα, hball_δ⟩ hα_lo_le hα_lo'_le hxa_lt hδ_err hn_ge hν_lt
  rw [dite_eq_left_of_eq_true (eq_true hα), Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  dsimp only [Function.comp_def] at hxa_lt
  have hα_ico : α δ ∈ Ico α_lo 1 := ⟨hα_lo_le, hα.2⟩
  have hα_ico' : α δ ∈ Ico α_lo' 1 := ⟨hα_lo'_le, hα.2⟩
  have hx₀_a : ‖x₀ - x_alpha (α δ)‖ < ρ / 2 := by
    have htri : ‖x₀ - x_alpha (α δ)‖ ≤ ‖x₀ - x_dag‖ + ‖x_dag - x_alpha (α δ)‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x₀ - x_dag) (x_dag - x_alpha (α δ))
    rw [norm_sub_rev x_dag (x_alpha (α δ))] at htri
    linarith
  obtain ⟨r, hr_ri⟩ := hrange_all hα hxa_lt hx₀_a
  let e : ℕ → ℝ := fun k ↦
    ‖Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
        (F_α hα) (K_α hα) P₀ p₀ x₀ (h_noisy δ) ε hε k - x_alpha (α δ)‖
  have hrec := le_pow_mul_add_of_step_conv (c := (1 / 2 : ℝ)) (η := 2 * η / 3)
    (by norm_num) (by linarith) (e := e) (N := N) (K_max := n_star δ - N) (fun m hm ↦ by
      have hNm_lt : N + m < n_star δ := Nat.add_lt_of_lt_sub' hm
      have hstep := Optimization.RangeInvarianceNewton.norm_frozenNewtonPenaltyStep_sub_le
        hr_ri (hF_alpha hα hα_lo_le) (hP_alpha hα_ico) x₀ hδ_err (hε (N + m))
        (hball_δ (N + m) hNm_lt.le)
      have hbias_m := hbias hα_ico' (N + m) (Nat.le_add_right N m)
      have hK_eq : K_tot (α δ) = K_α hα := by
        dsimp only [K_tot]; rw [dite_eq_left_of_eq_true (eq_true hα)]
      rw [hK_eq] at hbias_m
      have hnoise_m : (2 * √(ε (N + m)))⁻¹ * (c * δ) ≤ η / 6 :=
        (hν_bd hδ_pos hNm_lt).trans hν_lt.le
      change e (N + m + 1) ≤ (1 / 2 : ℝ) * e (N + m) + (1 - 1 / 2) * (2 * η / 3)
      dsimp only [e]
      rw [Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter_succ]
      linarith) (n_star δ - N) le_rfl
  rw [Nat.add_sub_of_le ((Nat.le_add_right N M).trans hn_ge)] at hrec
  have heN : e N < ρ := by
    simpa only [Metric.mem_ball, dist_eq_norm, e] using
      hball_δ N ((Nat.le_add_right N M).trans hn_ge)
  have hpow_le : (1 / 2 : ℝ) ^ (n_star δ - N) ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_sub_of_add_le' hn_ge)
  have hpow_mul : (1 / 2 : ℝ) ^ (n_star δ - N) * e N < η / 3 := by
    calc (1 / 2 : ℝ) ^ (n_star δ - N) * e N ≤ (1 / 2 : ℝ) ^ (n_star δ - N) * ρ :=
          mul_le_mul_of_nonneg_left heN.le (pow_nonneg (by norm_num) _)
      _ ≤ (1 / 2 : ℝ) ^ M * ρ := mul_le_mul_of_nonneg_right hpow_le hρ_pos.le
      _ < η / 3 := hM M le_rfl
  change e (n_star δ) < η
  linarith

end Papers.arxiv_2309_13617
