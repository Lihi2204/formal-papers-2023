module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernd Hofmann, Chantal Klinkhammer, Robert Plato, "New results for variational regularization with
oversmoothing penalty term in Banach spaces", arXiv:2305.00232 (v1),
https://arxiv.org/abs/2305.00232. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PositiveTypeOperator.Scale
public import PaperLib.Analysis.PositiveTypeOperator.Volterra
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2305_00232.Assumptions
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Illustrative Volterra Exponential Example (Section 5)

This file formalizes Section 5 of `arXiv:2305.00232v1`:

* The nonlinear forward operator `volterraExpF : Lp ℝ ∞ μ01 → Lp ℝ ∞ μ01` (Eq. (17),
  `HKP_arxiv.tex:610-613`), given pointwise by `u ↦ (x ↦ exp (volterraFun u x))`, where
  `μ01 := volume.restrict (Icc 0 1)`.
* Norm Lipschitz bounds on bounded balls, continuity, and weak\*-to-weak sequential continuity
  (`weakStarToWeakCont_volterraExpF`) via the weak\*-to-norm continuity of `volterraLinf`.
* Fréchet differentiability (`hasFDerivAt_volterraExpF`) with derivative
  `volterraExpFDeriv u h = volterraExpF u * volterraLinf h`.
* Pointwise and norm estimates Eq. (18) (`HKP_arxiv.tex:631-634`), Hofmann's estimate
  Eq. (19) (`HKP_arxiv.tex:650-654`), and the local nonlinearity conditions Eq. (10) and Eq. (11)
  with degree of ill-posedness `a = 1`.
* Concrete inhabitation `volterraExpMainAssumptions` of `MainAssumptions` for this non-reflexive,
  non-separable Banach-space example (`L^∞(0, 1)` with separable predual `L^1(0, 1)`), together
  with the Sobolev identification `R(volterraLinf) = X₁ = W^{1,∞}_0(0, 1)` and `‖u‖₁ = ‖u'‖_∞`.

## Main declarations

* `Papers.arxiv_2305_00232.Linf01`, `Papers.arxiv_2305_00232.L101`,
  `Papers.arxiv_2305_00232.unitIntervalOpen`
* `Papers.arxiv_2305_00232.mulLinfCLM`, `Papers.arxiv_2305_00232.mulLinfCLM_coeFn_ae`,
  `Papers.arxiv_2305_00232.norm_mulLinfCLM_le`
* `Papers.arxiv_2305_00232.volterraExpFun`, `Papers.arxiv_2305_00232.volterraExpFun_def`,
  `Papers.arxiv_2305_00232.volterraExpF`, `Papers.arxiv_2305_00232.volterraExpF_coeFn_ae`
* `Papers.arxiv_2305_00232.norm_volterraExpF_sub_le`,
  `Papers.arxiv_2305_00232.continuous_volterraExpF`,
  `Papers.arxiv_2305_00232.weakStarToWeakCont_volterraExpF`
* `Papers.arxiv_2305_00232.volterraExpFDeriv`,
  `Papers.arxiv_2305_00232.volterraExpFDeriv_def`,
  `Papers.arxiv_2305_00232.volterraExpFDeriv_coeFn_ae`,
  `Papers.arxiv_2305_00232.hasFDerivAt_volterraExpF`
* `Papers.arxiv_2305_00232.volterraExpFun_bounds`,
  `Papers.arxiv_2305_00232.volterraExpFDeriv_bounds_ae`,
  `Papers.arxiv_2305_00232.hofmann_estimate_ae`,
  `Papers.arxiv_2305_00232.norm_volterraExpF_sub_le_upper`,
  `Papers.arxiv_2305_00232.lower_le_norm_volterraExpF_sub`
* `Papers.arxiv_2305_00232.volterraExpMainAssumptions`,
  `Papers.arxiv_2305_00232.volterraExpMainAssumptions_F`
* `Papers.arxiv_2305_00232.mem_range_volterraLinf_iff_W1infZero`,
  `Papers.arxiv_2305_00232.mem_posTypeScaleSubmodule_one_volterraLinf_iff_W1infZero`,
  `Papers.arxiv_2305_00232.posTypeScaleNorm_one_volterraLinf_eq_norm_gradient`

## Source correspondence

Formalizes `HKP_arxiv.tex` (`arXiv:2305.00232v1`), Section 5 (`HKP_arxiv.tex:572-732`) and the
Sobolev space characterization in Section 6 (`HKP_arxiv.tex:740-741`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2305_00232

local notation "μ01" => volume.restrict (Icc (0 : ℝ) 1)

/-- The non-reflexive, non-separable Banach space `L^∞(0, 1)`. -/
abbrev Linf01 := Lp ℝ ∞ (volume.restrict (Icc (0 : ℝ) 1))

/-- The separable predual space `L^1(0, 1)`. -/
abbrev L101 := Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))

private theorem ae_le_norm_Linf01 (u : Linf01) :
    ∀ᵐ x ∂μ01, |(u : ℝ → ℝ) x| ≤ ‖u‖ := by
  filter_upwards [Lp.ae_norm_le_norm_top u] with x hx
  simpa [Real.norm_eq_abs] using hx

/-! ### 1. Pointwise Multiplication and the Exponential Forward Operator `volterraExpF` -/

section ForwardOperator

private theorem memLp_mul_Linf (f g : Linf01) :
    MemLp (fun x ↦ (f : ℝ → ℝ) x * (g : ℝ → ℝ) x) ∞ μ01 := by
  refine memLp_top_of_bound ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g))
    (‖f‖ * ‖g‖) ?_
  filter_upwards [ae_le_norm_Linf01 f, ae_le_norm_Linf01 g] with x hf hg
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hf hg (abs_nonneg _) (norm_nonneg f)

/-- Bounded linear multiplication operator `h ↦ f * h` on `L^∞(0, 1)`. -/
def mulLinfCLM (f : Linf01) : Linf01 →L[ℝ] Linf01 :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_mul_Linf f g).toLp (fun x ↦ (f : ℝ → ℝ) x * (g : ℝ → ℝ) x)
      map_add' := fun g₁ g₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_mul_Linf f (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_Linf f g₁).toLp _) ((memLp_mul_Linf f g₂).toLp _),
          (memLp_mul_Linf f g₁).coeFn_toLp, (memLp_mul_Linf f g₂).coeFn_toLp,
          Lp.coeFn_add g₁ g₂] with x h1 h2 h3 h4 hadd
        rw [h1, h2, Pi.add_apply, h3, h4, hadd, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ Lp.ext <| by
        filter_upwards [(memLp_mul_Linf f (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_Linf f g).toLp _),
          (memLp_mul_Linf f g).coeFn_toLp, Lp.coeFn_smul c g] with x h1 h2 h3 hsm
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, hsm, Pi.smul_apply,
          smul_eq_mul, mul_left_comm] }
    ‖f‖ fun g ↦ by
      change ‖(memLp_mul_Linf f g).toLp _‖ ≤ ‖f‖ * ‖g‖
      refine Lp.norm_top_le_of_ae_bound (mul_nonneg (norm_nonneg f) (norm_nonneg g)) ?_
      filter_upwards [(memLp_mul_Linf f g).coeFn_toLp, ae_le_norm_Linf01 f,
        ae_le_norm_Linf01 g] with x hx hf hg
      rw [hx, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hf hg (abs_nonneg _) (norm_nonneg f)

/-- Almost-everywhere representative of `mulLinfCLM f g` on `[0, 1]`. -/
theorem mulLinfCLM_coeFn_ae (f g : Linf01) :
    (mulLinfCLM f g : ℝ → ℝ) =ᵐ[μ01] fun x ↦ (f : ℝ → ℝ) x * (g : ℝ → ℝ) x :=
  (memLp_mul_Linf f g).coeFn_toLp

/-- Operator-norm bound `‖mulLinfCLM f‖ ≤ ‖f‖`. -/
theorem norm_mulLinfCLM_le (f : Linf01) : ‖mulLinfCLM f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

/-- Pointwise representative `(x ↦ exp (volterraFun u x))` of the nonlinear forward operator
Eq. (17) (`HKP_arxiv.tex:610-613`). -/
def volterraExpFun (u : Linf01) (x : ℝ) : ℝ :=
  Real.exp (volterraFun u x)

/-- Definitional unfolding of `volterraExpFun`. -/
theorem volterraExpFun_def (u : Linf01) (x : ℝ) :
    volterraExpFun u x = Real.exp (volterraFun u x) := by
  rw [volterraExpFun]

private theorem memLp_volterraExpFun (u : Linf01) : MemLp (volterraExpFun u) ∞ μ01 := by
  have hcont : ContinuousOn (volterraExpFun u) (Icc (0 : ℝ) 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_volterraFun u)
  refine memLp_top_of_bound (hcont.aestronglyMeasurable measurableSet_Icc)
    (Real.exp ‖volterraLinf u‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [volterraExpFun_def, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_volterraFun_le_norm_volterraLinf u hx))

/-- The nonlinear Volterra exponential forward operator `F : L^∞(0, 1) → L^∞(0, 1)` from
Eq. (17) (`HKP_arxiv.tex:610-613`) of `arXiv:2305.00232v1`. -/
def volterraExpF (u : Linf01) : Linf01 :=
  (memLp_volterraExpFun u).toLp (volterraExpFun u)

/-- Almost-everywhere representative of `volterraExpF u` on `[0, 1]`. -/
theorem volterraExpF_coeFn_ae (u : Linf01) :
    (volterraExpF u : ℝ → ℝ) =ᵐ[μ01] volterraExpFun u :=
  (memLp_volterraExpFun u).coeFn_toLp

private lemma abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max |a| |b|) * |a - b| := by
  let s : Set ℝ := segment ℝ a b
  have hseg : Convex ℝ s := convex_segment a b
  have hderiv : ∀ t ∈ s, DifferentiableAt ℝ Real.exp t :=
    fun t _ ↦ (Real.hasDerivAt_exp t).differentiableAt
  have hbound : ∀ t ∈ s, ‖deriv Real.exp t‖ ≤ Real.exp (max |a| |b|) := by
    intro t ht
    rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    rcases ht with ⟨r, u, hr, hu, hru, rfl⟩
    have hsm : r * a + u * b ≤ r * max |a| |b| + u * max |a| |b| := add_le_add
      (mul_le_mul_of_nonneg_left ((le_abs_self a).trans (le_max_left _ _)) hr)
      (mul_le_mul_of_nonneg_left ((le_abs_self b).trans (le_max_right _ _)) hu)
    calc r • a + u • b = r * a + u * b := by simp [smul_eq_mul]
      _ ≤ (r + u) * max |a| |b| := by linarith
      _ = max |a| |b| := by rw [hru, one_mul]
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    hseg.norm_image_sub_le_of_norm_deriv_le hderiv hbound
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)

/-- Local Lipschitz bound for `volterraExpF` in terms of `volterraLinf`:
`‖volterraExpF u - volterraExpF v‖ ≤ exp (max ‖volterraLinf u‖ ‖volterraLinf v‖) *
  ‖volterraLinf (u - v)‖`. -/
theorem norm_volterraExpF_sub_le (u v : Linf01) :
    ‖volterraExpF u - volterraExpF v‖ ≤
      Real.exp (max ‖volterraLinf u‖ ‖volterraLinf v‖) * ‖volterraLinf (u - v)‖ := by
  refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (volterraExpF u) (volterraExpF v), volterraExpF_coeFn_ae u,
    volterraExpF_coeFn_ae v, ae_restrict_mem measurableSet_Icc] with x hsub hu hv hx
  rw [hsub, Pi.sub_apply, hu, hv, Real.norm_eq_abs, volterraExpFun_def, volterraExpFun_def]
  have hdiff : volterraFun u x - volterraFun v x = volterraFun (u - v) x := by
    rw [sub_eq_add_neg u v, ← neg_one_smul ℝ v, volterraFun_add u ((-1 : ℝ) • v) hx,
      volterraFun_smul (-1) v hx]
    ring
  calc |Real.exp (volterraFun u x) - Real.exp (volterraFun v x)|
      ≤ Real.exp (max |volterraFun u x| |volterraFun v x|) *
          |volterraFun u x - volterraFun v x| := abs_exp_sub_exp_le _ _
    _ ≤ Real.exp (max ‖volterraLinf u‖ ‖volterraLinf v‖) * ‖volterraLinf (u - v)‖ := by
        refine mul_le_mul (Real.exp_le_exp.mpr (max_le_max
          (abs_volterraFun_le_norm_volterraLinf u hx)
          (abs_volterraFun_le_norm_volterraLinf v hx))) ?_ (abs_nonneg _) (Real.exp_pos _).le
        rw [hdiff]
        exact abs_volterraFun_le_norm_volterraLinf (u - v) hx

/-- Norm continuity of `volterraExpF : L^∞(0, 1) → L^∞(0, 1)`. -/
theorem continuous_volterraExpF : Continuous volterraExpF := by
  rw [Metric.continuous_iff]
  intro v ε hε
  let C : ℝ := Real.exp (‖volterraLinf v‖ + 1)
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε (Real.exp_pos _)), fun {u} huv ↦ ?_⟩
  rw [dist_eq_norm] at huv ⊢
  have huv1 : ‖u - v‖ ≤ 1 := huv.le.trans (min_le_left _ _)
  have hGu : ‖volterraLinf u‖ ≤ ‖volterraLinf v‖ + 1 := by
    calc ‖volterraLinf u‖ = ‖volterraLinf (u - v) + volterraLinf v‖ := by
          rw [map_sub, sub_add_cancel]
      _ ≤ ‖volterraLinf (u - v)‖ + ‖volterraLinf v‖ := norm_add_le _ _
      _ ≤ ‖volterraLinf‖ * ‖u - v‖ + ‖volterraLinf v‖ := by
          gcongr; exact volterraLinf.le_opNorm _
      _ ≤ 1 * 1 + ‖volterraLinf v‖ := by
          gcongr; exact norm_volterraLinf_le_one
      _ = ‖volterraLinf v‖ + 1 := by ring
  have hGuv : ‖volterraLinf (u - v)‖ ≤ ‖u - v‖ :=
    (volterraLinf.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) norm_volterraLinf_le_one)
  calc ‖volterraExpF u - volterraExpF v‖
      ≤ Real.exp (max ‖volterraLinf u‖ ‖volterraLinf v‖) * ‖volterraLinf (u - v)‖ :=
        norm_volterraExpF_sub_le u v
    _ ≤ C * ‖u - v‖ := by
        refine mul_le_mul (Real.exp_le_exp.mpr (max_le hGu (by linarith))) hGuv
          (norm_nonneg _) (Real.exp_pos _).le
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (huv.trans_le (min_le_right _ _)) (Real.exp_pos _)
    _ = ε := mul_div_cancel₀ ε (Real.exp_pos _).ne'

/-- Sequential weak\*-to-weak continuity of `volterraExpF` on `L^∞(0, 1)` (in fact weak\*-to-norm
continuous via `tendsto_volterraLinf_of_weakStarTendsto`). -/
theorem weakStarToWeakCont_volterraExpF :
    IsWeakStarToWeakSeqContOn (Lp.dualOneEquiv ℝ μ01) volterraExpF Set.univ := by
  rw [isWeakStarToWeakSeqContOn_iff]
  intro u u₀ _ _ hu
  rw [weakStarTendsto_iff] at hu
  have hG : Tendsto (fun n ↦ volterraLinf (u n)) atTop (𝓝 (volterraLinf u₀)) :=
    tendsto_volterraLinf_of_weakStarTendsto hu
  have hnorm : Tendsto (fun n ↦ volterraExpF (u n)) atTop (𝓝 (volterraExpF u₀)) := by
    obtain ⟨C, _, hC⟩ := (Metric.isBounded_range_of_tendsto _ hG).exists_pos_norm_le
    rw [Metric.tendsto_atTop] at hG ⊢
    intro ε hε
    let M : ℝ := max C ‖volterraLinf u₀‖
    have hM : ∀ n, max ‖volterraLinf (u n)‖ ‖volterraLinf u₀‖ ≤ M := fun n ↦
      max_le_max (hC _ ⟨n, rfl⟩) le_rfl
    obtain ⟨N, hN⟩ := hG (ε / Real.exp M) (div_pos hε (Real.exp_pos M))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖volterraExpF (u n) - volterraExpF u₀‖
        ≤ Real.exp (max ‖volterraLinf (u n)‖ ‖volterraLinf u₀‖) *
            ‖volterraLinf (u n - u₀)‖ := norm_volterraExpF_sub_le (u n) u₀
      _ ≤ Real.exp M * ‖volterraLinf (u n) - volterraLinf u₀‖ := by
          rw [map_sub]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hM n)) (norm_nonneg _)
      _ < Real.exp M * (ε / Real.exp M) := by
          refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos M)
          simpa [dist_eq_norm] using hN n hn
      _ = ε := mul_div_cancel₀ ε (Real.exp_pos M).ne'
  exact weakTendsto_of_tendsto hnorm

end ForwardOperator

/-! ### 2. Fréchet Derivative and Hofmann's Nonlinearity Estimates (Section 5) -/

section Estimates

/-- Fréchet derivative `F'(u) h = F(u) * G h` of `volterraExpF` at `u`. -/
def volterraExpFDeriv (u : Linf01) : Linf01 →L[ℝ] Linf01 :=
  (mulLinfCLM (volterraExpF u)).comp volterraLinf

/-- Definitional unfolding of `volterraExpFDeriv`. -/
theorem volterraExpFDeriv_def (u : Linf01) :
    volterraExpFDeriv u = (mulLinfCLM (volterraExpF u)).comp volterraLinf := by
  rw [volterraExpFDeriv]

/-- Almost-everywhere representative of `volterraExpFDeriv u h` on `[0, 1]`. -/
theorem volterraExpFDeriv_coeFn_ae (u h : Linf01) :
    (volterraExpFDeriv u h : ℝ → ℝ) =ᵐ[μ01] fun x ↦ volterraExpFun u x * volterraFun h x := by
  filter_upwards [mulLinfCLM_coeFn_ae (volterraExpF u) (volterraLinf h),
    volterraExpF_coeFn_ae u, volterraLinf_coeFn_ae h] with x hmul hu hGh
  rw [volterraExpFDeriv_def, ContinuousLinearMap.comp_apply, hmul, hu, hGh]

/-- Fréchet differentiability of `volterraExpF` on `L^∞(0, 1)`:
`HasFDerivAt volterraExpF (volterraExpFDeriv u) u`. -/
theorem hasFDerivAt_volterraExpF (u : Linf01) :
    HasFDerivAt volterraExpF (volterraExpFDeriv u) u := by
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := Real.exp ‖volterraLinf u‖
  refine Metric.eventually_nhds_iff.mpr
    ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε (Real.exp_pos _)), fun {v} hv ↦ ?_⟩
  rw [dist_zero_right, norm_mul, norm_inv, norm_norm, norm_norm]
  rcases eq_or_ne v u with rfl | hne
  · simp [hε]
  have hpos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [inv_mul_lt_iff₀' hpos]
  rw [dist_eq_norm] at hv
  have hv1 : ‖v - u‖ ≤ 1 := hv.le.trans (min_le_left _ _)
  have hrem : ‖volterraExpF v - volterraExpF u - volterraExpFDeriv u (v - u)‖ ≤
      C * ‖v - u‖ ^ 2 := by
    refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
    filter_upwards [Lp.coeFn_sub (volterraExpF v - volterraExpF u) (volterraExpFDeriv u (v - u)),
      Lp.coeFn_sub (volterraExpF v) (volterraExpF u), volterraExpF_coeFn_ae v,
      volterraExpF_coeFn_ae u, volterraExpFDeriv_coeFn_ae u (v - u),
      ae_restrict_mem measurableSet_Icc] with x h1 h2 hv_ae hu_ae hd_ae hx
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, hv_ae, hu_ae, hd_ae, Real.norm_eq_abs]
    have hdiff : volterraFun v x - volterraFun u x = volterraFun (v - u) x := by
      rw [sub_eq_add_neg v u, ← neg_one_smul ℝ u, volterraFun_add v ((-1 : ℝ) • u) hx,
        volterraFun_smul (-1) u hx]
      ring
    set t : ℝ := volterraFun (v - u) x
    have ht_le : |t| ≤ ‖v - u‖ := by simpa [t] using abs_volterraFun_le (v - u) hx
    have ht1 : |t| ≤ 1 := ht_le.trans hv1
    have halg : volterraExpFun v x - volterraExpFun u x -
          volterraExpFun u x * volterraFun (v - u) x =
        Real.exp (volterraFun u x) * (Real.exp t - 1 - t) := by
      rw [volterraExpFun_def, volterraExpFun_def,
        show volterraFun v x = volterraFun u x + t by dsimp [t]; linarith [hdiff], Real.exp_add]
      ring
    rw [halg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hCu : Real.exp (volterraFun u x) ≤ C := Real.exp_le_exp.mpr <|
      (le_abs_self _).trans (abs_volterraFun_le_norm_volterraLinf u hx)
    have htsq : |Real.exp t - 1 - t| ≤ ‖v - u‖ ^ 2 :=
      (Real.abs_exp_sub_one_sub_id_le ht1).trans <|
        sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg (v - u))] using ht_le)
    exact mul_le_mul hCu htsq (abs_nonneg _) (Real.exp_pos _).le
  calc ‖volterraExpF v - volterraExpF u - volterraExpFDeriv u (v - u)‖
      ≤ C * ‖v - u‖ ^ 2 := hrem
    _ = C * ‖v - u‖ * ‖v - u‖ := by ring
    _ < C * (ε / C) * ‖v - u‖ := by gcongr; exact hv.trans_le (min_le_right _ _)
    _ = ε * ‖v - u‖ := by rw [mul_div_cancel₀ ε (Real.exp_pos _).ne']

/-- Pointwise bounds on `volterraExpF u_dag`: for `x ∈ [0, 1]`,
`exp (-‖volterraLinf u_dag‖) ≤ volterraExpFun u_dag x ≤ exp ‖volterraLinf u_dag‖`. -/
theorem volterraExpFun_bounds (u_dag : Linf01) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.exp (-‖volterraLinf u_dag‖) ≤ volterraExpFun u_dag x ∧
      volterraExpFun u_dag x ≤ Real.exp ‖volterraLinf u_dag‖ := by
  have habs := abs_le.mp (abs_volterraFun_le_norm_volterraLinf u_dag hx)
  rw [volterraExpFun_def]
  exact ⟨Real.exp_le_exp.mpr habs.1, Real.exp_le_exp.mpr habs.2⟩

/-- Pointwise derivative bounds Eq. (18) (`HKP_arxiv.tex:631-634`):
`c₁ * |volterraFun h x| ≤ |(volterraExpFDeriv u_dag h : ℝ → ℝ) x| ≤ c₂ * |volterraFun h x|`
almost everywhere on `[0, 1]`. -/
theorem volterraExpFDeriv_bounds_ae (u_dag h : Linf01) :
    ∀ᵐ x ∂μ01,
      Real.exp (-‖volterraLinf u_dag‖) * |volterraFun h x| ≤
        |(volterraExpFDeriv u_dag h : ℝ → ℝ) x| ∧
      |(volterraExpFDeriv u_dag h : ℝ → ℝ) x| ≤
        Real.exp ‖volterraLinf u_dag‖ * |volterraFun h x| := by
  filter_upwards [volterraExpFDeriv_coeFn_ae u_dag h, ae_restrict_mem measurableSet_Icc]
    with x hx hmem
  rw [hx, abs_mul, volterraExpFun_def, abs_of_pos (Real.exp_pos _), ← volterraExpFun_def]
  obtain ⟨hc1, hc2⟩ := volterraExpFun_bounds u_dag hmem
  exact ⟨mul_le_mul_of_nonneg_right hc1 (abs_nonneg _),
    mul_le_mul_of_nonneg_right hc2 (abs_nonneg _)⟩

private lemma abs_exp_sub_one_sub_le_mul_abs_exp_sub_one (t : ℝ) :
    |Real.exp t - 1 - t| ≤ |t| * |Real.exp t - 1| := by
  by_cases ht : 0 ≤ t
  · have h1 : 0 ≤ Real.exp t - 1 - t := by linarith [Real.add_one_le_exp t]
    have h2 : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht]
    rw [abs_of_nonneg h1, abs_of_nonneg ht, abs_of_nonneg h2]
    let g : ℝ → ℝ := fun s ↦ s * (Real.exp s - 1) - (Real.exp s - 1 - s)
    have hmono : MonotoneOn g (Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ ?_
      have hd : HasDerivAt g (s * Real.exp s) s := by
        have h1d : HasDerivAt (fun x ↦ x * (Real.exp x - 1))
            (1 * (Real.exp s - 1) + s * Real.exp s) s :=
          (hasDerivAt_id s).mul ((Real.hasDerivAt_exp s).sub_const 1)
        have h2d : HasDerivAt (fun x ↦ Real.exp x - 1 - x) (Real.exp s - 1) s :=
          ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)
        convert h1d.sub h2d using 1
        ring
      rw [hd.deriv]
      rw [interior_Ici] at hs
      exact mul_nonneg hs.le (Real.exp_pos s).le
    have hg0 : g 0 = 0 := by simp [g]
    have hgt : g 0 ≤ g t := hmono (by simp) ht ht
    dsimp [g] at hg0 hgt
    linarith
  · push Not at ht
    have h1 : 0 ≤ Real.exp t - 1 - t := by linarith [Real.add_one_le_exp t]
    have h2 : Real.exp t - 1 ≤ 0 := by linarith [Real.exp_le_one_iff.mpr ht.le]
    rw [abs_of_nonneg h1, abs_of_neg ht, abs_of_nonpos h2]
    let h : ℝ → ℝ := fun s ↦ (-s) * -(Real.exp s - 1) - (Real.exp s - 1 - s)
    have hanti : AntitoneOn h (Iic (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0) (by fun_prop) (by fun_prop) fun s hs ↦ ?_
      have hd : HasDerivAt h (s * Real.exp s) s := by
        have h1d : HasDerivAt (fun x ↦ (-x) * -(Real.exp x - 1))
            ((-1) * -(Real.exp s - 1) + (-s) * (-Real.exp s)) s :=
          (hasDerivAt_id s).neg.mul ((Real.hasDerivAt_exp s).sub_const 1).neg
        have h2d : HasDerivAt (fun x ↦ Real.exp x - 1 - x) (Real.exp s - 1) s :=
          ((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)
        convert h1d.sub h2d using 1
        ring
      rw [hd.deriv]
      rw [interior_Iic] at hs
      exact mul_nonpos_of_nonpos_of_nonneg hs.le (Real.exp_pos s).le
    have hh0 : h 0 = 0 := by simp [h]
    have hht : h 0 ≤ h t := hanti ht.le (by simp) ht.le
    dsimp [h] at hh0 hht
    linarith

/-- **Hofmann's estimate** Eq. (19) (`HKP_arxiv.tex:650-654`): for any `u, u_dag : L^∞(0, 1)`,
setting `Δ = volterraExpF u - volterraExpF u_dag` and `θ = volterraLinf (u - u_dag)`,
`|(Δ - volterraExpFDeriv u_dag (u - u_dag) : ℝ → ℝ) x| ≤ |(θ : ℝ → ℝ) x| * |(Δ : ℝ → ℝ) x|`
almost everywhere on `[0, 1]`. -/
theorem hofmann_estimate_ae (u u_dag : Linf01) :
    ∀ᵐ x ∂μ01,
      |((volterraExpF u - volterraExpF u_dag -
          volterraExpFDeriv u_dag (u - u_dag) : Linf01) : ℝ → ℝ) x| ≤
        |(volterraLinf (u - u_dag) : ℝ → ℝ) x| *
          |((volterraExpF u - volterraExpF u_dag : Linf01) : ℝ → ℝ) x| := by
  filter_upwards [Lp.coeFn_sub (volterraExpF u - volterraExpF u_dag)
      (volterraExpFDeriv u_dag (u - u_dag)),
    Lp.coeFn_sub (volterraExpF u) (volterraExpF u_dag),
    volterraExpF_coeFn_ae u, volterraExpF_coeFn_ae u_dag,
    volterraExpFDeriv_coeFn_ae u_dag (u - u_dag),
    volterraLinf_coeFn_ae (u - u_dag),
    ae_restrict_mem measurableSet_Icc] with x h1 h2 hu hu0 hd hθ hx
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, hu, hu0, hd, hθ]
  have hdiff : volterraFun u x - volterraFun u_dag x = volterraFun (u - u_dag) x := by
    rw [sub_eq_add_neg u u_dag, ← neg_one_smul ℝ u_dag,
      volterraFun_add u ((-1 : ℝ) • u_dag) hx, volterraFun_smul (-1) u_dag hx]
    ring
  set a : ℝ := volterraFun u_dag x
  set t : ℝ := volterraFun (u - u_dag) x
  have hb : volterraFun u x = a + t := by dsimp [a, t]; linarith [hdiff]
  rw [volterraExpFun_def, volterraExpFun_def, hb, Real.exp_add]
  have hlhs : Real.exp a * Real.exp t - Real.exp a - Real.exp a * t =
      Real.exp a * (Real.exp t - 1 - t) := by ring
  have hrhs : Real.exp a * Real.exp t - Real.exp a = Real.exp a * (Real.exp t - 1) := by ring
  rw [hlhs, hrhs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos a)]
  calc Real.exp a * |Real.exp t - 1 - t|
      ≤ Real.exp a * (|t| * |Real.exp t - 1|) :=
        mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le_mul_abs_exp_sub_one t)
          (Real.exp_pos a).le
    _ = |t| * (Real.exp a * |Real.exp t - 1|) := by ring

/-- Local upper nonlinearity estimate Eq. (10) (`HKP_arxiv.tex:286-289`) with degree `a = 1`:
if `‖volterraLinf (u - u_dag)‖ ≤ r₀` with `r₀ < 1`, then
`‖volterraExpF u - volterraExpF u_dag‖ ≤
  (exp ‖volterraLinf u_dag‖ / (1 - r₀)) * ‖volterraLinf (u - u_dag)‖`. -/
theorem norm_volterraExpF_sub_le_upper {u u_dag : Linf01} {r₀ : ℝ} (hr₀ : r₀ < 1)
    (hsmall : ‖volterraLinf (u - u_dag)‖ ≤ r₀) :
    ‖volterraExpF u - volterraExpF u_dag‖ ≤
      (Real.exp ‖volterraLinf u_dag‖ / (1 - r₀)) * ‖volterraLinf (u - u_dag)‖ := by
  have h1r : 0 < 1 - r₀ := sub_pos.mpr hr₀
  let c₂ : ℝ := Real.exp ‖volterraLinf u_dag‖
  refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
  filter_upwards [hofmann_estimate_ae u u_dag, volterraExpFDeriv_bounds_ae u_dag (u - u_dag),
    Lp.coeFn_sub (volterraExpF u - volterraExpF u_dag) (volterraExpFDeriv u_dag (u - u_dag)),
    volterraLinf_coeFn_ae (u - u_dag), ae_le_norm_Linf01 (volterraLinf (u - u_dag)),
    ae_restrict_mem measurableSet_Icc]
    with x hhof hdrv hsub hθ hθ_norm _
  rw [Real.norm_eq_abs]
  have hsub' : |((volterraExpF u - volterraExpF u_dag : Linf01) : ℝ → ℝ) x| -
        |(volterraExpFDeriv u_dag (u - u_dag) : ℝ → ℝ) x| ≤
      |((volterraExpF u - volterraExpF u_dag -
          volterraExpFDeriv u_dag (u - u_dag) : Linf01) : ℝ → ℝ) x| := by
    rw [hsub, Pi.sub_apply]
    exact abs_sub_abs_le_abs_sub ((volterraExpF u - volterraExpF u_dag : Linf01) x)
      ((volterraExpFDeriv u_dag (u - u_dag) : Linf01) x)
  have hθ_bd : |volterraFun (u - u_dag) x| ≤ r₀ := by
    rw [← hθ]
    exact hθ_norm.trans hsmall
  have hdrv_ub : |(volterraExpFDeriv u_dag (u - u_dag) : ℝ → ℝ) x| ≤
      c₂ * |volterraFun (u - u_dag) x| := hdrv.2
  have hmul_bd : |(volterraLinf (u - u_dag) : ℝ → ℝ) x| *
        |((volterraExpF u - volterraExpF u_dag : Linf01) : ℝ → ℝ) x| ≤
      r₀ * |((volterraExpF u - volterraExpF u_dag : Linf01) : ℝ → ℝ) x| := by
    rw [hθ]
    exact mul_le_mul_of_nonneg_right hθ_bd (abs_nonneg _)
  have h1 : |((volterraExpF u - volterraExpF u_dag : Linf01) : ℝ → ℝ) x| ≤
      r₀ * |((volterraExpF u - volterraExpF u_dag : Linf01) : ℝ → ℝ) x| +
        c₂ * |volterraFun (u - u_dag) x| := by
    linarith [hhof, hsub', hdrv_ub, hmul_bd]
  have hcomb : (1 - r₀) * |((volterraExpF u - volterraExpF u_dag : Linf01) : ℝ → ℝ) x| ≤
      c₂ * |volterraFun (u - u_dag) x| := by
    nlinarith
  have hcomb2 : (1 - r₀) * |((volterraExpF u - volterraExpF u_dag : Linf01) : ℝ → ℝ) x| ≤
      c₂ * ‖volterraLinf (u - u_dag)‖ := by
    refine hcomb.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [← hθ]
    exact hθ_norm
  rw [div_mul_eq_mul_div, le_div_iff₀' h1r]
  exact hcomb2

/-- Local lower nonlinearity estimate Eq. (11) (`HKP_arxiv.tex:294-297`) with degree `a = 1`:
if `0 < ε < exp (-‖volterraLinf u_dag‖)` and
`‖volterraExpF u - volterraExpF u_dag‖ ≤ exp (-‖volterraLinf u_dag‖) - ε`, then
`ε * ‖volterraLinf (u - u_dag)‖ ≤ ‖volterraExpF u - volterraExpF u_dag‖`. -/
theorem lower_le_norm_volterraExpF_sub {u u_dag : Linf01} {ε : ℝ} (hε : 0 < ε)
    (hsmall : ‖volterraExpF u - volterraExpF u_dag‖ ≤ Real.exp (-‖volterraLinf u_dag‖) - ε) :
    ε * ‖volterraLinf (u - u_dag)‖ ≤ ‖volterraExpF u - volterraExpF u_dag‖ := by
  let c₁ : ℝ := Real.exp (-‖volterraLinf u_dag‖)
  have hae : ∀ᵐ x ∂μ01,
      ε * |(volterraLinf (u - u_dag) : ℝ → ℝ) x| ≤ ‖volterraExpF u - volterraExpF u_dag‖ := by
    filter_upwards [hofmann_estimate_ae u u_dag, volterraExpFDeriv_bounds_ae u_dag (u - u_dag),
      Lp.coeFn_sub (volterraExpF u - volterraExpF u_dag) (volterraExpFDeriv u_dag (u - u_dag)),
      volterraLinf_coeFn_ae (u - u_dag), ae_le_norm_Linf01 (volterraExpF u - volterraExpF u_dag)]
      with x hhof hdrv hsub hθ hΔ_norm
    have hsub' : |(volterraExpFDeriv u_dag (u - u_dag) : ℝ → ℝ) x| -
          |((volterraExpF u - volterraExpF u_dag : Linf01) : ℝ → ℝ) x| ≤
        |((volterraExpF u - volterraExpF u_dag -
            volterraExpFDeriv u_dag (u - u_dag) : Linf01) : ℝ → ℝ) x| := by
      rw [hsub, Pi.sub_apply, abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    have hΔ_bd : |((volterraExpF u - volterraExpF u_dag : Linf01) : ℝ → ℝ) x| ≤ c₁ - ε :=
      hΔ_norm.trans hsmall
    have hmul_bd : |(volterraLinf (u - u_dag) : ℝ → ℝ) x| *
          |((volterraExpF u - volterraExpF u_dag : Linf01) : ℝ → ℝ) x| ≤
        (c₁ - ε) * |(volterraLinf (u - u_dag) : ℝ → ℝ) x| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hΔ_bd (abs_nonneg _)
    have hdrv_lb : c₁ * |(volterraLinf (u - u_dag) : ℝ → ℝ) x| ≤
        |(volterraExpFDeriv u_dag (u - u_dag) : ℝ → ℝ) x| := by
      rw [hθ]
      exact hdrv.1
    have hcomb : ε * |(volterraLinf (u - u_dag) : ℝ → ℝ) x| ≤
        |((volterraExpF u - volterraExpF u_dag : Linf01) : ℝ → ℝ) x| := by
      linarith [hhof, hsub', hdrv_lb, hmul_bd]
    exact hcomb.trans hΔ_norm
  have hnorm_div : ‖volterraLinf (u - u_dag)‖ ≤
      ‖volterraExpF u - volterraExpF u_dag‖ / ε := by
    refine Lp.norm_top_le_of_ae_bound (div_nonneg (norm_nonneg _) hε.le) ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, le_div_iff₀' hε]
    exact hx
  exact (le_div_iff₀' hε).mp hnorm_div

end Estimates

/-! ### 3. Inhabitation of `MainAssumptions` for the Volterra Exponential Example -/

section Inhabitance

local instance instSeparableSpaceL101 : TopologicalSpace.SeparableSpace L101 :=
  separableSpace_L1_Icc01

/-- Canonical `MainAssumptions` instance for the Volterra exponential example on
`X = Y = L^∞(0, 1)` with separable predual `Z = L^1(0, 1)`, generator `G = volterraLinf`,
`κ = 2`, degree of ill-posedness `a = 1`, `r₀ = 1 / 2`, and `ε = exp (-‖volterraLinf u_dag‖) / 2`.
Valid for any exact solution `u_dag : Linf01`, smooth initial guess `ubar ∈ range volterraLinf`,
and penalty exponent `r > 0`. -/
def volterraExpMainAssumptions (u_dag ubar : Linf01) {r : ℝ} (hr : 0 < r)
    (hubar_range : ubar ∈ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01)) :
    MainAssumptions (X := Linf01) (Y := Linf01) (Z := L101) (Lp.dualOneEquiv ℝ μ01) where
  G := volterraLinf
  κ := 2
  isPositiveType_G := isPositiveType_volterraLinf
  injective_G := volterraLinf_injective
  unboundedInv_G := not_boundedBelow_volterraLinf
  infiniteDim_X := not_finiteDimensional_Linf_Icc01
  preadjoint_G :=
    (hasPreadjoint_iff).mpr ⟨volterraPreadjoint, fun u v ↦ volterraLinf_preadjoint u v⟩
  F := volterraExpF
  DF := Set.univ
  weakStarToWeakCont_F := weakStarToWeakCont_volterraExpF
  seqWeakStarClosed_DF := (isSeqWeakStarClosed_iff).mpr fun _ _ _ _ ↦ trivial
  r := r
  r_pos := hr
  uDag := u_dag
  fDag := volterraExpF u_dag
  eq_u_dag := rfl
  u_dag_mem_interior := by simp
  ubar := ubar
  ubar_mem_DF := trivial
  ubar_mem_range := hubar_range
  a := 1
  cA := Real.exp (-‖volterraLinf u_dag‖) / 2
  cB := 2 * Real.exp ‖volterraLinf u_dag‖
  c₀ := 1 / 2
  c₁ := Real.exp (-‖volterraLinf u_dag‖) / 2
  a_pos := one_pos
  c_a_pos := half_pos (Real.exp_pos _)
  c_a_le_c_b := by
    have hc1 : Real.exp (-‖volterraLinf u_dag‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _))
    have hc2 : 1 ≤ Real.exp ‖volterraLinf u_dag‖ :=
      Real.one_le_exp (norm_nonneg _)
    linarith
  c₀_pos := by norm_num
  c₁_pos := half_pos (Real.exp_pos _)
  norm_sub_le_upper := fun u _ _ hsmall ↦ by
    rw [volterraLinf.posTypeScaleNorm_neg zero_le_one, volterraLinf.posTypePow_one,
      map_sub] at hsmall ⊢
    rw [← map_sub] at hsmall ⊢
    have hup := norm_volterraExpF_sub_le_upper (u := u) (u_dag := u_dag)
      (r₀ := (1 / 2 : ℝ)) (by norm_num) hsmall
    calc ‖volterraExpF u - volterraExpF u_dag‖
        ≤ (Real.exp ‖volterraLinf u_dag‖ / (1 - 1 / 2)) * ‖volterraLinf (u - u_dag)‖ := hup
      _ = 2 * Real.exp ‖volterraLinf u_dag‖ * ‖volterraLinf (u - u_dag)‖ := by ring
  lower_le_norm_sub := fun u _ _ hsmall ↦ by
    rw [volterraLinf.posTypeScaleNorm_neg zero_le_one, volterraLinf.posTypePow_one]
    have hsm : ‖volterraExpF u - volterraExpF u_dag‖ ≤
        Real.exp (-‖volterraLinf u_dag‖) - Real.exp (-‖volterraLinf u_dag‖) / 2 := by
      calc ‖volterraExpF u - volterraExpF u_dag‖
          ≤ Real.exp (-‖volterraLinf u_dag‖) / 2 := hsmall
        _ = Real.exp (-‖volterraLinf u_dag‖) - Real.exp (-‖volterraLinf u_dag‖) / 2 := by ring
    exact lower_le_norm_volterraExpF_sub (half_pos (Real.exp_pos _)) hsm

/-- Field equation `(volterraExpMainAssumptions u_dag ubar hr hubar_range).G = volterraLinf`. -/
@[simp]
theorem volterraExpMainAssumptions_G (u_dag ubar : Linf01) {r : ℝ} (hr : 0 < r)
    (hubar_range : ubar ∈ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01)) :
    (volterraExpMainAssumptions u_dag ubar hr hubar_range).G = volterraLinf := by
  rw [volterraExpMainAssumptions]

/-- Field equation `(volterraExpMainAssumptions u_dag ubar hr hubar_range).F = volterraExpF`. -/
@[simp]
theorem volterraExpMainAssumptions_F (u_dag ubar : Linf01) {r : ℝ} (hr : 0 < r)
    (hubar_range : ubar ∈ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01)) :
    (volterraExpMainAssumptions u_dag ubar hr hubar_range).F = volterraExpF := by
  rw [volterraExpMainAssumptions]

/-- Field equation `(volterraExpMainAssumptions u_dag ubar hr hubar_range).DF = Set.univ`. -/
@[simp]
theorem volterraExpMainAssumptions_DF (u_dag ubar : Linf01) {r : ℝ} (hr : 0 < r)
    (hubar_range : ubar ∈ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01)) :
    (volterraExpMainAssumptions u_dag ubar hr hubar_range).DF = Set.univ := by
  rw [volterraExpMainAssumptions]

/-- Field equation `(volterraExpMainAssumptions u_dag ubar hr hubar_range).r = r`. -/
@[simp]
theorem volterraExpMainAssumptions_r (u_dag ubar : Linf01) {r : ℝ} (hr : 0 < r)
    (hubar_range : ubar ∈ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01)) :
    (volterraExpMainAssumptions u_dag ubar hr hubar_range).r = r := by
  rw [volterraExpMainAssumptions]

/-- Field equation `(volterraExpMainAssumptions u_dag ubar hr hubar_range).uDag = u_dag`. -/
@[simp]
theorem volterraExpMainAssumptions_u_dag (u_dag ubar : Linf01) {r : ℝ} (hr : 0 < r)
    (hubar_range : ubar ∈ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01)) :
    (volterraExpMainAssumptions u_dag ubar hr hubar_range).uDag = u_dag := by
  rw [volterraExpMainAssumptions]

/-- Field equation
`(volterraExpMainAssumptions u_dag ubar hr hubar_range).fDag = volterraExpF u_dag`. -/
@[simp]
theorem volterraExpMainAssumptions_f_dag (u_dag ubar : Linf01) {r : ℝ} (hr : 0 < r)
    (hubar_range : ubar ∈ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01)) :
    (volterraExpMainAssumptions u_dag ubar hr hubar_range).fDag = volterraExpF u_dag := by
  rw [volterraExpMainAssumptions]

/-- Field equation `(volterraExpMainAssumptions u_dag ubar hr hubar_range).ubar = ubar`. -/
@[simp]
theorem volterraExpMainAssumptions_ubar (u_dag ubar : Linf01) {r : ℝ} (hr : 0 < r)
    (hubar_range : ubar ∈ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01)) :
    (volterraExpMainAssumptions u_dag ubar hr hubar_range).ubar = ubar := by
  rw [volterraExpMainAssumptions]

/-- Field equation `(volterraExpMainAssumptions u_dag ubar hr hubar_range).a = 1`. -/
@[simp]
theorem volterraExpMainAssumptions_a (u_dag ubar : Linf01) {r : ℝ} (hr : 0 < r)
    (hubar_range : ubar ∈ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01)) :
    (volterraExpMainAssumptions u_dag ubar hr hubar_range).a = 1 := by
  rw [volterraExpMainAssumptions]

end Inhabitance

/-! ### 5. Sobolev Characterization `R(G) = X₁ = W^{1,∞}_0(0, 1)` and `‖u‖₁ = ‖u'‖_∞` -/

section SobolevCharacterization

/-- The open unit interval `(0, 1)` as an open set in `ℝ`. -/
def unitIntervalOpen : TopologicalSpace.Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Definitional unfolding of `unitIntervalOpen`. -/
theorem unitIntervalOpen_coe : (unitIntervalOpen : Set ℝ) = Ioo (0 : ℝ) 1 := by
  rw [unitIntervalOpen]; rfl

private theorem restrict_unitIntervalOpen_eq_μ01 :
    volume.restrict (unitIntervalOpen : Set ℝ) = μ01 := by
  rw [unitIntervalOpen_coe]
  exact Measure.restrict_congr_set Ioo_ae_eq_Icc

private theorem memLp_unitIntervalOpen_iff {f : ℝ → ℝ} :
    MemLp f ∞ (volume.restrict (unitIntervalOpen : Set ℝ)) ↔ MemLp f ∞ μ01 := by
  rw [restrict_unitIntervalOpen_eq_μ01]

private theorem integrableOn_Ioo01_of_memLp_top {f : ℝ → ℝ}
    (hf : MemLp f ∞ (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn f (Ioo (0 : ℝ) 1) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact hf.integrable le_top

private theorem hasWeakFDerivOn_volterraFun (g : Linf01) :
    TauCeti.HasWeakFDerivOn volume unitIntervalOpen (volterraFun g)
      (fun x ↦ innerSL ℝ ((g : ℝ → ℝ) x)) := by
  have hg_mem : MemLp (g : ℝ → ℝ) ∞ (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact Lp.memLp g
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Ioo (0 : ℝ) 1) volume :=
    integrableOn_Ioo01_of_memLp_top hg_mem
  have hline : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen (volterraFun g)
      (g : ℝ → ℝ) 1 := by
    have h := TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg_int
    have heq : (fun t ↦ ∫ s in (0 : ℝ)..t, (g : ℝ → ℝ) s) = volterraFun g := by
      ext t; exact (volterraFun_def g t).symm
    rwa [heq] at h
  have hloc : LocallyIntegrableOn (volterraFun g) (unitIntervalOpen : Set ℝ) volume := by
    rw [unitIntervalOpen_coe]
    exact ((continuousOn_volterraFun g).mono Ioo_subset_Icc_self).locallyIntegrableOn
      measurableSet_Ioo
  let b : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  refine b.hasWeakFDerivOn_of_forall hloc (fun i ↦ ?_)
  have hb : b i = 1 := by
    cases i
    simp [b]
  rw [hb]
  convert hline using 1
  ext x
  simp [innerSL_apply_apply]

private theorem exists_volterraLinf_eq_of_W1infZero {u : Linf01}
    {w : TauCeti.W1p volume unitIntervalOpen ∞} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf0 : f 0 = 0)
    (huw : (u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (TauCeti.W1p.value w : ℝ → ℝ))
    (hwf : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f) :
    ∃ g : Linf01, u = volterraLinf g ∧ ‖g‖ = ‖TauCeti.W1p.gradient w‖ := by
  have hg_mem_Ioo : MemLp (TauCeti.W1p.gradient w : ℝ → ℝ) ∞
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [unitIntervalOpen_coe] using Lp.memLp (TauCeti.W1p.gradient w)
  have hg_mem_μ01 : MemLp (TauCeti.W1p.gradient w : ℝ → ℝ) ∞ μ01 := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  let g : Linf01 := hg_mem_μ01.toLp (TauCeti.W1p.gradient w : ℝ → ℝ)
  have hg_ae : (g : ℝ → ℝ) =ᵐ[μ01] (TauCeti.W1p.gradient w : ℝ → ℝ) :=
    hg_mem_μ01.coeFn_toLp
  have hg_int : IntegrableOn (TauCeti.W1p.gradient w : ℝ → ℝ) (Ioo (0 : ℝ) 1) volume :=
    integrableOn_Ioo01_of_memLp_top hg_mem_Ioo
  have hline : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen
      (TauCeti.W1p.value w : ℝ → ℝ) (TauCeti.W1p.gradient w : ℝ → ℝ) 1 := by
    have h := (TauCeti.hasWeakFDerivOn_iff.mp (TauCeti.W1p.hasWeakFDerivOn w)) (1 : ℝ)
    convert h using 1
    ext x
    simp [innerSL_apply_apply]
  have hvol_eq : ∀ x ∈ Icc (0 : ℝ) 1, volterraFun g x = f x := fun x hx ↦ by
    rw [volterraFun_def]
    have hint_eq : ∫ ξ in (0 : ℝ)..x, (g : ℝ → ℝ) ξ =
        ∫ ξ in (0 : ℝ)..x, (TauCeti.W1p.gradient w : ℝ → ℝ) ξ := by
      apply intervalIntegral.integral_congr_ae
      have hsub : uIoc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le hx.1]
        exact fun t ht ↦ ⟨ht.1.le, ht.2.trans hx.2⟩
      have hrest := ae_restrict_of_ae_restrict_of_subset hsub hg_ae
      filter_upwards [ae_imp_of_ae_restrict hrest] with t ht htmem
      exact ht htmem
    rw [hint_eq]
    have hsub := hline.integral_eq_sub hg_int hf hwf ⟨le_rfl, zero_le_one⟩ hx
    linarith
  have hu_eq : u = volterraLinf g := by
    apply Lp.ext
    have h1 : (volterraLinf g : ℝ → ℝ) =ᵐ[μ01] f := by
      filter_upwards [volterraLinf_coeFn_ae g,
        ae_restrict_mem measurableSet_Icc] with x hx hmem
      rw [hx, hvol_eq x hmem]
    have huf_Ioo : (fun x ↦ (u : ℝ → ℝ) x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f :=
      huw.trans hwf
    have h2 : (fun x ↦ (u : ℝ → ℝ) x) =ᵐ[μ01] f := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at huf_Ioo
    exact h2.trans h1.symm
  refine ⟨g, hu_eq, ?_⟩
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  have h1 : eLpNorm (g : ℝ → ℝ) ∞ μ01 =
      eLpNorm (TauCeti.W1p.gradient w : ℝ → ℝ) ∞ μ01 := eLpNorm_congr_ae hg_ae
  rw [h1, ← restrict_unitIntervalOpen_eq_μ01]

/-- Characterization of the range of the Volterra operator `volterraLinf` as the Sobolev space
`W^{1,∞}_0(0, 1) = { u ∈ W^{1,∞}(0, 1) : u(0) = 0 }` (Sections 5 and 6 of `arXiv:2305.00232v1`). -/
theorem mem_range_volterraLinf_iff_W1infZero (u : Linf01) :
    u ∈ LinearMap.range (volterraLinf : Linf01 →ₗ[ℝ] Linf01) ↔
      ∃ (w : TauCeti.W1p volume unitIntervalOpen ∞) (f : ℝ → ℝ),
        ContinuousOn f (Icc (0 : ℝ) 1) ∧ f 0 = 0 ∧
        (u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (TauCeti.W1p.value w : ℝ → ℝ) ∧
        (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
  constructor
  · rintro ⟨g, rfl⟩
    have hv_mem : MemLp (volterraFun g) ∞ (volume.restrict (unitIntervalOpen : Set ℝ)) := by
      rw [restrict_unitIntervalOpen_eq_μ01]
      exact (Lp.memLp (volterraLinf g)).ae_eq (volterraLinf_coeFn_ae g)
    have hD_mem : MemLp (fun x ↦ innerSL ℝ ((g : ℝ → ℝ) x)) ∞
        (volume.restrict (unitIntervalOpen : Set ℝ)) := by
      have hg_mem : MemLp (g : ℝ → ℝ) ∞ (volume.restrict (unitIntervalOpen : Set ℝ)) := by
        rw [restrict_unitIntervalOpen_eq_μ01]
        exact Lp.memLp g
      exact (innerSL ℝ (E := ℝ)).comp_memLp' hg_mem
    obtain ⟨w, hw_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      hv_mem hD_mem (hasWeakFDerivOn_volterraFun g)
    have hval_ae : (volterraLinf g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (TauCeti.W1p.value w : ℝ → ℝ) := by
      have h1 : (fun x ↦ (volterraLinf g : ℝ → ℝ) x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          volterraFun g := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact volterraLinf_coeFn_ae g
      exact h1.trans hw_val.symm
    exact ⟨w, volterraFun g, continuousOn_volterraFun g, volterraFun_zero g, hval_ae, hw_val⟩
  · rintro ⟨w, f, hf_cont, hf0, huw, hwf⟩
    obtain ⟨g, hu_eq, _⟩ := exists_volterraLinf_eq_of_W1infZero hf_cont hf0 huw hwf
    exact ⟨g, hu_eq.symm⟩

/-- Scale-space identification `X₁ = W^{1,∞}_0(0, 1)` for `volterraLinf`
(Sections 5 and 6 of `arXiv:2305.00232v1`). -/
theorem mem_posTypeScaleSubmodule_one_volterraLinf_iff_W1infZero (u : Linf01) :
    u ∈ volterraLinf.posTypeScaleSubmodule 1 ↔
      ∃ (w : TauCeti.W1p volume unitIntervalOpen ∞) (f : ℝ → ℝ),
        ContinuousOn f (Icc (0 : ℝ) 1) ∧ f 0 = 0 ∧
        (u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (TauCeti.W1p.value w : ℝ → ℝ) ∧
        (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
  rw [volterraLinf.posTypeScaleSubmodule_one]
  exact mem_range_volterraLinf_iff_W1infZero u

/-- Scale-1 norm identification `‖u‖₁ = ‖u'‖_∞` on `W^{1,∞}_0(0, 1)` for `volterraLinf`
(Sections 5 and 6 of `arXiv:2305.00232v1`). -/
theorem posTypeScaleNorm_one_volterraLinf_eq_norm_gradient {u : Linf01}
    {w : TauCeti.W1p volume unitIntervalOpen ∞} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hf0 : f 0 = 0)
    (huw : (u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (TauCeti.W1p.value w : ℝ → ℝ))
    (hwf : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f) :
    volterraLinf.posTypeScaleNorm 1 u = ‖TauCeti.W1p.gradient w‖ := by
  obtain ⟨g, rfl, hgnorm⟩ := exists_volterraLinf_eq_of_W1infZero hf hf0 huw hwf
  rw [volterraLinf.posTypeScaleNorm_one_apply volterraLinf_injective, hgnorm]

end SobolevCharacterization

end Papers.arxiv_2305_00232
