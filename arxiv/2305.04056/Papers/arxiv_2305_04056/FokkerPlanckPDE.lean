module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Fatehi, Y. N. Kyrychko, K. B. Blyuss, "A
   new approach to simulating stochastic delayed systems", arXiv:2305.04056 (v1),
   https://arxiv.org/abs/2305.04056v1, DOI: https://doi.org/10.1016/j.mbs.2020.108327. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04056.Defs
public import Papers.arxiv_2305_04056.FokkerPlanck
public import Papers.arxiv_2305_04056.SamplePathEquivalence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Support

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Strong Delay Fokker–Planck PDE, Covariance Invariance, and Witness

Formalization of the strong (density) Delay Fokker–Planck PDE (`Theorem 2.1`,
`paper.tex:128-144`), diffusion-covariance invariance (`paper.tex:184`), and a non-vacuous
delayed Brownian witness for `arXiv:2305.04056v1` inside `namespace Papers.arxiv_2305_04056`
under standard Lean axioms:

1. **Euclidean Calculus & Strong Delay Fokker–Planck PDE**:
   `integral_mul_eucPartialDeriv_eq_neg`, `eq_zero_of_integral_mul_eq_zero`, and
   `delayFokkerPlanck_pde`.
2. **Diffusion-Covariance Invariance**: `delayFpeWeakGen_eq_of_mul_transpose_eq`,
   `delayFpeDiffFlux_eq_of_mul_transpose_eq`, `delayFpeRhs_eq_of_mul_transpose_eq`, and
   `delayFokkerPlanck_cov_invariance`.
3. **Non-Vacuous Witness**: `exists_nontrivial_delayFokkerPlanck_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04056

open MeasureTheory ProbabilityTheory Filter Set Finset Metric TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix Real

/-! ### 1. Euclidean Integration by Parts, Du Bois–Reymond, and Strong Delay FPE -/

section StrongDelayFokkerPlanck

private lemma hasCompactSupport_eucPartialDeriv {N : ℕ} (i : Fin N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : HasCompactSupport F) :
    HasCompactSupport (eucPartialDeriv i F) := by
  rw [eucPartialDeriv_def]
  exact hF.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))

private lemma continuous_eucPartialDeriv_of_contDiff_one {N : ℕ} (i : Fin N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (eucPartialDeriv i u) := by
  rw [eucPartialDeriv_def]
  exact ((hu.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const

private lemma eucPartialDeriv_symm {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (i j : Fin N) (y : EuclideanSpace ℝ (Fin N)) :
    eucPartialDeriv i (eucPartialDeriv j u) y = eucPartialDeriv j (eucPartialDeriv i u) y := by
  rw [eucPartialDeriv_eucPartialDeriv_eq hu, eucPartialDeriv_eucPartialDeriv_eq hu]
  exact ((hu.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

/-- **Euclidean integration by parts** against a `C¹` compactly supported test function:
`∫ y, u y * ∂_i F y = - ∫ y, ∂_i u y * F y` on `EuclideanSpace ℝ (Fin N)`. -/
theorem integral_mul_eucPartialDeriv_eq_neg {N : ℕ} (i : Fin N)
    {u F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 1 u) (hF : ContDiff ℝ 1 F) (hF_supp : HasCompactSupport F) :
    ∫ y : EuclideanSpace ℝ (Fin N), u y * eucPartialDeriv i F y =
      -∫ y : EuclideanSpace ℝ (Fin N), eucPartialDeriv i u y * F y := by
  rcases N with _ | n
  · exact Fin.elim0 i
  · let e₀ : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    let e₁ : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
      MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    let e : ℝ × (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) := e₀.trans e₁
    have he₀ : MeasurePreserving e₀ (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
    have he₁ : MeasurePreserving e₁ volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
    have he : MeasurePreserving e (volume.prod volume) volume := he₁.comp he₀
    have he_line (w : Fin n → ℝ) (x : ℝ) :
        e (x, w) = e (0, w) + x • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      change (e (x, w)).ofLp j = (e (0, w)).ofLp j + x * (EuclideanSpace.single i (1 : ℝ)).ofLp j
      simp only [e, e₀, e₁, MeasurableEquiv.coe_trans, Function.comp_apply,
        MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Fin.succAbove_ne]
    have hderiv_line (w : Fin n → ℝ) (x : ℝ) :
        HasDerivAt (fun t : ℝ ↦ e (t, w)) (EuclideanSpace.single i (1 : ℝ)) x := by
      have h : HasDerivAt (fun t : ℝ ↦ e (0, w) + t • EuclideanSpace.single i (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) x :=
        ((hasDerivAt_id x).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (e (0, w))
      simpa only [one_smul, ← he_line w] using h
    have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
    have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
    have hF'_cont : Continuous (eucPartialDeriv i F) :=
      continuous_eucPartialDeriv_of_contDiff_one i hF
    have hu'_cont : Continuous (eucPartialDeriv i u) :=
      continuous_eucPartialDeriv_of_contDiff_one i hu
    have hF'_supp : HasCompactSupport (eucPartialDeriv i F) :=
      hasCompactSupport_eucPartialDeriv i hF_supp
    have hint1 : Integrable (fun y ↦ u y * eucPartialDeriv i F y) volume :=
      (hu.continuous.mul hF'_cont).integrable_of_hasCompactSupport hF'_supp.mul_left
    have hint2 : Integrable (fun y ↦ eucPartialDeriv i u y * F y) volume :=
      (hu'_cont.mul hF.continuous).integrable_of_hasCompactSupport hF_supp.mul_left
    have hint3 : Integrable (fun y ↦ u y * F y) volume :=
      (hu.continuous.mul hF.continuous).integrable_of_hasCompactSupport hF_supp.mul_left
    have h1_ae : ∀ᵐ w ∂(volume : Measure (Fin n → ℝ)),
        Integrable (fun x : ℝ ↦ u (e (x, w)) * eucPartialDeriv i F (e (x, w))) volume :=
      ((he.integrable_comp_emb e.measurableEmbedding).mpr hint1).prod_left_ae
    have h2_ae : ∀ᵐ w ∂(volume : Measure (Fin n → ℝ)),
        Integrable (fun x : ℝ ↦ eucPartialDeriv i u (e (x, w)) * F (e (x, w))) volume :=
      ((he.integrable_comp_emb e.measurableEmbedding).mpr hint2).prod_left_ae
    have h3_ae : ∀ᵐ w ∂(volume : Measure (Fin n → ℝ)),
        Integrable (fun x : ℝ ↦ u (e (x, w)) * F (e (x, w))) volume :=
      ((he.integrable_comp_emb e.measurableEmbedding).mpr hint3).prod_left_ae
    have hibp_ae : ∀ᵐ w ∂(volume : Measure (Fin n → ℝ)),
        ∫ x : ℝ, u (e (x, w)) * eucPartialDeriv i F (e (x, w)) =
          -∫ x : ℝ, eucPartialDeriv i u (e (x, w)) * F (e (x, w)) := by
      filter_upwards [h1_ae, h2_ae, h3_ae] with w hw1 hw2 hw3
      exact integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun x _ ↦ ((hu_diff (e (x, w))).hasFDerivAt.comp_hasDerivAt x
          (hderiv_line w x)).congr_deriv (eucPartialDeriv_apply i u (e (x, w))).symm)
        (fun x _ ↦ ((hF_diff (e (x, w))).hasFDerivAt.comp_hasDerivAt x
          (hderiv_line w x)).congr_deriv (eucPartialDeriv_apply i F (e (x, w))).symm)
        hw1 hw2 hw3
    have hL : ∫ y : EuclideanSpace ℝ (Fin (n + 1)), u y * eucPartialDeriv i F y =
        ∫ w : Fin n → ℝ, ∫ x : ℝ, u (e (x, w)) * eucPartialDeriv i F (e (x, w)) := by
      rw [← he.integral_comp' (fun y ↦ u y * eucPartialDeriv i F y), integral_prod_symm]
      exact (he.integrable_comp_emb e.measurableEmbedding).mpr hint1
    have hR : ∫ y : EuclideanSpace ℝ (Fin (n + 1)), eucPartialDeriv i u y * F y =
        ∫ w : Fin n → ℝ, ∫ x : ℝ, eucPartialDeriv i u (e (x, w)) * F (e (x, w)) := by
      rw [← he.integral_comp' (fun y ↦ eucPartialDeriv i u y * F y), integral_prod_symm]
      exact (he.integrable_comp_emb e.measurableEmbedding).mpr hint2
    rw [hL, hR, ← integral_neg]
    exact integral_congr_ae hibp_ae

private lemma eq_zero_of_integral_mul_eq_zero_of_pos {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : Continuous g)
    (hint : ∀ F : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 2 F → HasCompactSupport F → ∫ y, g y * F y = 0)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hg₀ : 0 < g y₀) : False := by
  have hs : {y : EuclideanSpace ℝ (Fin N) | 0 < g y} ∈ 𝓝 y₀ :=
    (isOpen_lt continuous_const hg).mem_nhds hg₀
  obtain ⟨F, hF_tsupp, hF_supp, hF_cd, hF_range, hF_y₀⟩ :=
    exists_contDiff_tsupport_subset (n := (2 : ℕ∞)) hs
  have hnonneg : 0 ≤ fun y ↦ g y * F y := fun y ↦ by
    by_cases hy : y ∈ tsupport F
    · have hgy : 0 < g y := hF_tsupp hy
      have hFy : 0 ≤ F y := (hF_range ⟨y, rfl⟩).1
      exact mul_nonneg hgy.le hFy
    · have hFy : F y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hFy]
  have hint_prod : Integrable (fun y ↦ g y * F y) volume :=
    (hg.mul hF_cd.continuous).integrable_of_hasCompactSupport hF_supp.mul_left
  have hpos : 0 < ∫ y, g y * F y :=
    integral_pos_of_integrable_nonneg_ne_zero (x := y₀) (hg.mul hF_cd.continuous) hint_prod
      hnonneg (by simp [hF_y₀, hg₀.ne'])
  linarith [hint F hF_cd hF_supp]

/-- **Euclidean du Bois–Reymond lemma**: if `g : EuclideanSpace ℝ (Fin N) → ℝ` is continuous and
`∫ y, g y * F y = 0` for every compactly supported `C²` test function `F`, then `g = 0`. -/
theorem eq_zero_of_integral_mul_eq_zero {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : Continuous g)
    (hint : ∀ F : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 2 F → HasCompactSupport F → ∫ y, g y * F y = 0)
    (y₀ : EuclideanSpace ℝ (Fin N)) : g y₀ = 0 := by
  rcases lt_trichotomy (g y₀) 0 with hlt | heq | hgt
  · exfalso
    refine eq_zero_of_integral_mul_eq_zero_of_pos hg.neg (fun F hF hF_supp ↦ ?_)
      (neg_pos.mpr hlt)
    simpa only [Pi.neg_apply, neg_mul, integral_neg, neg_eq_zero] using hint F hF hF_supp
  · exact heq
  · exact False.elim (eq_zero_of_integral_mul_eq_zero_of_pos hg hint hgt)

/-- **Strong (density) Delay Fokker–Planck PDE (`Theorem 2.1`,
`paper.tex:128-144`)**: if `Y` solves the multidimensional Itô SDDE `(τ, φ, f, G)` on `[0, T]`
with continuous coefficients `f, G` satisfying `L¹`/`L²` envelope bounds, and on an open time
interval `U ⊆ (0, T)` the marginal law of `Y_s` has nonnegative continuous density `p s`
differentiable in `s` with jointly continuous time derivative `p_t`, while the joint law of
`(Y_s, Y_{s-τ})` has nonnegative measurable density `pJoint s` whose drift fluxes
`delayFpeDriftFlux f pJoint s i` are `C¹` and diffusion-covariance fluxes
`delayFpeDiffFlux G pJoint s i j` are `C²`, then `p_t t y₀ = delayFpeRhs f G pJoint t y₀` for
every `t ∈ U` and `y₀ ∈ EuclideanSpace ℝ (Fin N)`. -/
theorem delayFokkerPlanck_pde {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0))
    (hf_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ f p.1 p.2.1 p.2.2)
    (hG_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ G p.1 p.2.1 p.2.2)
    (hf_bound : ∃ Kf : Ω → ℝ, Integrable Kf P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i,
      |(f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i| ≤ Kf ω)
    (hG_bound : ∃ KG : Ω → ℝ, MemLp KG 2 P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i k,
      |G (Y s ω) (delayedEval τ φ Y s ω) s i k| ≤ KG ω)
    {U : Set ℝ} (hU : IsOpen U) (hUT : U ⊆ Set.Ioo (0 : ℝ) (T : ℝ))
    {p p_t : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {pJoint : ℝ → EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ}
    (hp_nonneg : ∀ s ∈ U, ∀ y, 0 ≤ p s y)
    (hp_cont : ∀ s ∈ U, Continuous (p s))
    (hp_deriv : ∀ s ∈ U, ∀ y, HasDerivAt (fun r ↦ p r y) (p_t s y) s)
    (hp_t_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ p_t q.1 q.2)
      (U ×ˢ Set.univ))
    (h_marg : ∀ s ∈ U, Measure.map (fun ω ↦ Y s.toNNReal ω) P =
      volume.withDensity (fun y ↦ ENNReal.ofReal (p s y)))
    (hpJ_nonneg : ∀ s ∈ U, ∀ y yD, 0 ≤ pJoint s y yD)
    (hpJ_meas : ∀ s ∈ U, Measurable (Function.uncurry (pJoint s)))
    (h_joint : ∀ s ∈ U, Measure.map (fun ω ↦ (Y s.toNNReal ω, delayedEval τ φ Y s.toNNReal ω)) P =
      volume.withDensity (fun z ↦ ENNReal.ofReal (pJoint s z.1 z.2)))
    (hJ_cd : ∀ s ∈ U, ∀ i, ContDiff ℝ 1 (delayFpeDriftFlux f pJoint s i))
    (hD_cd : ∀ s ∈ U, ∀ i j, ContDiff ℝ 2 (delayFpeDiffFlux G pJoint s i j))
    {t : ℝ} (ht : t ∈ U) (y₀ : EuclideanSpace ℝ (Fin N)) :
    p_t t y₀ = delayFpeRhs f G pJoint t y₀ := by
  have := hB.isProbabilityMeasure
  have hY' := (isItoSDDESolution_iff hB τ φ f G Y T).mp hY
  obtain ⟨Kf, hKf_int, hKf_bdd⟩ := hf_bound
  obtain ⟨KG, hKG_lp, hKG_bdd⟩ := hG_bound
  have htIoo : t ∈ Ioo (0 : ℝ) (T : ℝ) := hUT ht
  let u : ℝ≥0 := t.toNNReal
  have huT : u ≤ T := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal t htIoo.1.le]
    exact htIoo.2.le
  have hpt_cont : Continuous (p_t t) :=
    hp_t_cont.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨ht, mem_univ y⟩
  have hJ'_cont (i : Fin N) : Continuous (eucPartialDeriv i (delayFpeDriftFlux f pJoint t i)) :=
    continuous_eucPartialDeriv_of_contDiff_one i (hJ_cd t ht i)
  have hD''_cont (i j : Fin N) :
      Continuous (eucPartialDeriv i (eucPartialDeriv j (delayFpeDiffFlux G pJoint t i j))) :=
    continuous_eucPartialDeriv_of_contDiff_one i
      (contDiff_eucPartialDeriv_one (hD_cd t ht i j) j)
  have hrhs_cont : Continuous (delayFpeRhs f G pJoint t) := by
    rw [show delayFpeRhs f G pJoint t = fun y ↦
        -(∑ i : Fin N, eucPartialDeriv i (delayFpeDriftFlux f pJoint t i) y) +
          (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            eucPartialDeriv i (eucPartialDeriv j (delayFpeDiffFlux G pJoint t i j)) y from
      funext fun y ↦ delayFpeRhs_def f G pJoint t y]
    exact (continuous_finsetSum Finset.univ fun i _ ↦ hJ'_cont i).neg.add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ hD''_cont i j))
  suffices hzero : (p_t t y₀ - delayFpeRhs f G pJoint t y₀) = 0 from sub_eq_zero.mp hzero
  refine eq_zero_of_integral_mul_eq_zero (hpt_cont.sub hrhs_cont) (fun F hF hF_supp ↦ ?_) y₀
  obtain ⟨C₀, hC₀⟩ := hF.continuous.bounded_above_of_compact_support hF_supp
  obtain ⟨C₁, C₂, -, -, hD₁, hD₂⟩ := eucPartialDeriv_norm_bound hF hF_supp
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ht)
  have hK_cpt : IsCompact (tsupport F) := hF_supp
  have hcpt : IsCompact (closedBall t r ×ˢ tsupport F) :=
    (isCompact_closedBall t r).prod hK_cpt
  obtain ⟨M_K, hMK⟩ := hcpt.exists_bound_of_continuousOn
    (hp_t_cont.mono (Set.prod_mono hr_sub (subset_univ _)))
  let bound : EuclideanSpace ℝ (Fin N) → ℝ :=
    (tsupport F).indicator fun _ ↦ M_K * max C₀ 0
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff hK_cpt.isClosed.measurableSet]
    exact integrableOn_const hK_cpt.measure_lt_top.ne
  have hLHS_deriv :
      HasDerivAt (fun s : ℝ ↦ ∫ ω, F (Y s.toNNReal ω) ∂P) (∫ y, p_t t y * F y) t := by
    have heq_on : ∀ s ∈ U, (fun s ↦ ∫ ω, F (Y s.toNNReal ω) ∂P) s = ∫ y, p s y * F y := by
      intro s hs
      dsimp only
      have hYs_meas : Measurable (fun ω ↦ Y s.toNNReal ω) :=
        (hY'.1 s.toNNReal).mono (ℱ.le s.toNNReal) le_rfl
      rw [← integral_map hYs_meas.aemeasurable hF.continuous.aestronglyMeasurable, h_marg s hs,
        integral_withDensity_ofReal (hp_cont s hs).measurable.aemeasurable
          (.of_forall (hp_nonneg s hs))]
      simp only [smul_eq_mul]
    have hint_diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s y ↦ p s y * F y) (F' := fun s y ↦ p_t s y * F y)
      (ball_mem_nhds t hr_pos) ?_ ?_ ?_ ?_ hbound_int ?_
    · exact hint_diff.2.congr_of_eventuallyEq (Eventually.mono (hU.mem_nhds ht) heq_on)
    · filter_upwards [Eventually.mono (hU.mem_nhds ht) fun s hs ↦ hs] with s hs
      exact ((hp_cont s hs).mul hF.continuous).aestronglyMeasurable
    · exact ((hp_cont t ht).mul hF.continuous).integrable_of_hasCompactSupport hF_supp.mul_left
    · exact (hpt_cont.mul hF.continuous).aestronglyMeasurable
    · refine .of_forall fun y s hs ↦ ?_
      have hs_cb : s ∈ closedBall t r := ball_subset_closedBall hs
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ tsupport F
      · have h1 := hMK (s, y) ⟨hs_cb, hy⟩
        rw [Real.norm_eq_abs] at h1
        have h2 : |F y| ≤ max C₀ 0 := (hC₀ y).trans (le_max_left C₀ 0)
        calc |p_t s y| * |F y|
            ≤ M_K * max C₀ 0 := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
          _ = bound y := by simp [bound, hy]
      · have hFy : F y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [bound, hy, hFy]
    · refine .of_forall fun y s hs ↦ ?_
      exact (hp_deriv s (hr_sub (ball_subset_closedBall hs)) y).mul_const (F y)
  have hweak := weakDelayFokkerPlanck_deriv hB hcB hY hφ hf_cont hG_cont
    ⟨Kf, hKf_int, hKf_bdd⟩ ⟨KG, hKG_lp, hKG_bdd⟩ hF hF_supp htIoo
  have hEq : ∫ y, p_t t y * F y =
      ∫ ω, delayFpeWeakGen f G F (Y u ω) (delayedEval τ φ Y u ω) u ∂P :=
    hLHS_deriv.unique hweak
  have hΦ_meas : Measurable (fun ω ↦ (Y u ω, delayedEval τ φ Y u ω)) :=
    ((hY'.1 u).mono (ℱ.le u) le_rfl).prodMk
      ((delayedEval_adapted τ φ hY'.1 u).mono (ℱ.le u) le_rfl)
  have hgen_cont : Continuous (fun z :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦
      delayFpeWeakGen f G F z.1 z.2 u) :=
    (continuous_delayFpeWeakGen hf_cont hG_cont hF).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hpJt_meas : AEMeasurable (fun z :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦ pJoint t z.1 z.2) volume :=
    (hpJ_meas t ht).aemeasurable
  have hRHS_dens :
      (∫ ω, delayFpeWeakGen f G F (Y u ω) (delayedEval τ φ Y u ω) u ∂P) =
        ∫ z : EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)),
          pJoint t z.1 z.2 * delayFpeWeakGen f G F z.1 z.2 u := by
    rw [← integral_map hΦ_meas.aemeasurable hgen_cont.aestronglyMeasurable, h_joint t ht,
      integral_withDensity_ofReal hpJt_meas (.of_forall fun z ↦ hpJ_nonneg t ht z.1 z.2)]
    simp only [smul_eq_mul]
  have hf_prod_int (i : Fin N) :
      Integrable (fun z : EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦
        pJoint t z.1 z.2 * (f z.1 z.2 u).ofLp i) volume := by
    have hf_cont_i : Continuous (fun z :
        EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦ (f z.1 z.2 u).ofLp i) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp hf_cont).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    have hf_int_P : Integrable (fun ω ↦ (f (Y u ω) (delayedEval τ φ Y u ω) u).ofLp i) P :=
      hKf_int.abs.mono' (hf_cont_i.measurable.comp hΦ_meas).aestronglyMeasurable
        (hKf_bdd.mono fun ω hω ↦ by
          rw [Real.norm_eq_abs]; exact (hω u huT i).trans (le_abs_self _))
    have hf_int_map : Integrable (fun z :
        EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦ (f z.1 z.2 u).ofLp i)
        (volume.withDensity (fun z ↦ ENNReal.ofReal (pJoint t z.1 z.2))) := by
      rw [← h_joint t ht]
      exact (integrable_map_measure hf_cont_i.aestronglyMeasurable hΦ_meas.aemeasurable).mpr
        hf_int_P
    simpa only [smul_eq_mul] using
      (integrable_withDensity_ofReal_iff hpJt_meas
        (.of_forall fun z ↦ hpJ_nonneg t ht z.1 z.2)).mp hf_int_map
  have hG_prod_int (i j : Fin N) :
      Integrable (fun z : EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦
        pJoint t z.1 z.2 * (G z.1 z.2 u * (G z.1 z.2 u)ᵀ) i j) volume := by
    have hG_cont_ij : Continuous (fun z :
        EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦
        (G z.1 z.2 u * (G z.1 z.2 u)ᵀ) i j) := by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
      have hGc (r : Fin N) : Continuous (fun z :
          EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦ G z.1 z.2 u r k) :=
        ((continuous_apply k).comp ((continuous_apply r).comp hG_cont)).comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
      exact (hGc i).mul (hGc j)
    have hG_int_P :
        Integrable (fun ω ↦ (G (Y u ω) (delayedEval τ φ Y u ω) u *
          (G (Y u ω) (delayedEval τ φ Y u ω) u)ᵀ) i j) P := by
      refine (hKG_lp.integrable_sq.const_mul (M : ℝ)).mono'
        (hG_cont_ij.measurable.comp hΦ_meas).aestronglyMeasurable ?_
      filter_upwards [hKG_bdd] with ω hω
      rw [Real.norm_eq_abs, Matrix.mul_apply]
      calc |∑ k : Fin M, G (Y u ω) (delayedEval τ φ Y u ω) u i k *
              (G (Y u ω) (delayedEval τ φ Y u ω) u)ᵀ k j|
          ≤ ∑ k : Fin M, |G (Y u ω) (delayedEval τ φ Y u ω) u i k *
              G (Y u ω) (delayedEval τ φ Y u ω) u j k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin M, (KG ω) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, sq]
            exact mul_le_mul (hω u huT i k) (hω u huT j k) (abs_nonneg _)
              ((abs_nonneg _).trans (hω u huT i k))
        _ = (M : ℝ) * (KG ω) ^ 2 := by simp
    have hG_int_map : Integrable (fun z :
        EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦
        (G z.1 z.2 u * (G z.1 z.2 u)ᵀ) i j)
        (volume.withDensity (fun z ↦ ENNReal.ofReal (pJoint t z.1 z.2))) := by
      rw [← h_joint t ht]
      exact (integrable_map_measure hG_cont_ij.aestronglyMeasurable hΦ_meas.aemeasurable).mpr
        hG_int_P
    simpa only [smul_eq_mul] using
      (integrable_withDensity_ofReal_iff hpJt_meas
        (.of_forall fun z ↦ hpJ_nonneg t ht z.1 z.2)).mp hG_int_map
  have hf_term_int (i : Fin N) :
      Integrable (fun z : EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦
        pJoint t z.1 z.2 * ((f z.1 z.2 u).ofLp i * eucPartialDeriv i F z.1)) volume := by
    have hD_i_cont : Continuous (eucPartialDeriv i F) :=
      continuous_eucPartialDeriv_of_contDiff_one i (hF.of_le (by norm_num))
    refine ((hf_prod_int i).abs.const_mul C₁).mono'
      (((hf_prod_int i).aestronglyMeasurable).mul
        (hD_i_cont.comp continuous_fst).aestronglyMeasurable |>.congr
          (.of_forall fun z ↦ by dsimp only [Pi.mul_apply, Function.comp_apply]; ring))
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, show pJoint t z.1 z.2 * ((f z.1 z.2 u).ofLp i * eucPartialDeriv i F z.1) =
      eucPartialDeriv i F z.1 * (pJoint t z.1 z.2 * (f z.1 z.2 u).ofLp i) by ring, abs_mul]
    exact mul_le_mul (hD₁ i z.1) le_rfl (abs_nonneg _) ((abs_nonneg _).trans (hD₁ i z.1))
  have hG_term_int (i j : Fin N) :
      Integrable (fun z : EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦
        pJoint t z.1 z.2 * ((G z.1 z.2 u * (G z.1 z.2 u)ᵀ) i j *
          eucPartialDeriv i (eucPartialDeriv j F) z.1)) volume := by
    have hD_ij_cont : Continuous (eucPartialDeriv i (eucPartialDeriv j F)) :=
      continuous_eucPartialDeriv_of_contDiff_one i (contDiff_eucPartialDeriv_one hF j)
    refine ((hG_prod_int i j).abs.const_mul C₂).mono'
      (((hG_prod_int i j).aestronglyMeasurable).mul
        (hD_ij_cont.comp continuous_fst).aestronglyMeasurable |>.congr
          (.of_forall fun z ↦ by dsimp only [Pi.mul_apply, Function.comp_apply]; ring))
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, show pJoint t z.1 z.2 *
      ((G z.1 z.2 u * (G z.1 z.2 u)ᵀ) i j * eucPartialDeriv i (eucPartialDeriv j F) z.1) =
      eucPartialDeriv i (eucPartialDeriv j F) z.1 *
        (pJoint t z.1 z.2 * (G z.1 z.2 u * (G z.1 z.2 u)ᵀ) i j) by ring, abs_mul]
    exact mul_le_mul (hD₂ i j z.1) le_rfl (abs_nonneg _) ((abs_nonneg _).trans (hD₂ i j z.1))
  have hf_term_eq (i : Fin N) :
      (∫ z : EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)),
        pJoint t z.1 z.2 * ((f z.1 z.2 u).ofLp i * eucPartialDeriv i F z.1)) =
        -∫ y, eucPartialDeriv i (delayFpeDriftFlux f pJoint t i) y * F y := by
    have hprod := hf_term_int i
    rw [Measure.volume_eq_prod] at hprod ⊢
    rw [integral_prod _ hprod]
    have hcon : (fun y ↦ ∫ yD : Fin q → EuclideanSpace ℝ (Fin N),
          pJoint t y yD * ((f y yD u).ofLp i * eucPartialDeriv i F y)) =
        fun y ↦ delayFpeDriftFlux f pJoint t i y * eucPartialDeriv i F y := by
      ext y
      simp_rw [show ∀ yD, pJoint t y yD * ((f y yD u).ofLp i * eucPartialDeriv i F y) =
        ((f y yD t.toNNReal).ofLp i * pJoint t y yD) * eucPartialDeriv i F y from fun _ ↦ by
          dsimp only [u]; ring]
      rw [integral_mul_const, ← delayFpeDriftFlux_def]
    rw [hcon]
    exact integral_mul_eucPartialDeriv_eq_neg i (hJ_cd t ht i) (hF.of_le (by norm_num)) hF_supp
  have hG_term_eq (i j : Fin N) :
      (∫ z : EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)),
        pJoint t z.1 z.2 * ((G z.1 z.2 u * (G z.1 z.2 u)ᵀ) i j *
          eucPartialDeriv i (eucPartialDeriv j F) z.1)) =
        ∫ y, eucPartialDeriv i (eucPartialDeriv j (delayFpeDiffFlux G pJoint t i j)) y * F y := by
    have hprod := hG_term_int i j
    rw [Measure.volume_eq_prod] at hprod ⊢
    rw [integral_prod _ hprod]
    have hcon : (fun y ↦ ∫ yD : Fin q → EuclideanSpace ℝ (Fin N),
          pJoint t y yD * ((G y yD u * (G y yD u)ᵀ) i j *
            eucPartialDeriv i (eucPartialDeriv j F) y)) =
        fun y ↦ delayFpeDiffFlux G pJoint t i j y * eucPartialDeriv i (eucPartialDeriv j F) y := by
      ext y
      simp_rw [show ∀ yD, pJoint t y yD * ((G y yD u * (G y yD u)ᵀ) i j *
            eucPartialDeriv i (eucPartialDeriv j F) y) =
          ((G y yD t.toNNReal * (G y yD t.toNNReal)ᵀ) i j * pJoint t y yD) *
            eucPartialDeriv i (eucPartialDeriv j F) y from fun _ ↦ by dsimp only [u]; ring]
      rw [integral_mul_const, ← delayFpeDiffFlux_def]
    rw [hcon, integral_mul_eucPartialDeriv_eq_neg i ((hD_cd t ht i j).of_le (by norm_num))
      (contDiff_eucPartialDeriv_one hF j) (hasCompactSupport_eucPartialDeriv j hF_supp),
      integral_mul_eucPartialDeriv_eq_neg j (contDiff_eucPartialDeriv_one (hD_cd t ht i j) i)
      (hF.of_le (by norm_num)) hF_supp, neg_neg]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [eucPartialDeriv_symm (hD_cd t ht i j) j i y]
  have hRHS_ibp :
      (∫ z : EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)),
        pJoint t z.1 z.2 * delayFpeWeakGen f G F z.1 z.2 u) =
        ∫ y, delayFpeRhs f G pJoint t y * F y := by
    have hsplit : (fun z : EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦
        pJoint t z.1 z.2 * delayFpeWeakGen f G F z.1 z.2 u) =
        fun z ↦
          (∑ i : Fin N, pJoint t z.1 z.2 * ((f z.1 z.2 u).ofLp i * eucPartialDeriv i F z.1)) +
          (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            pJoint t z.1 z.2 * ((G z.1 z.2 u * (G z.1 z.2 u)ᵀ) i j *
              eucPartialDeriv i (eucPartialDeriv j F) z.1) := by
      ext z; simp only [delayFpeWeakGen_def, mul_add, Finset.mul_sum]; ring_nf
    have hsum1_int : Integrable (fun z :
        EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦ ∑ i : Fin N,
        pJoint t z.1 z.2 * ((f z.1 z.2 u).ofLp i * eucPartialDeriv i F z.1)) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦ hf_term_int i
    have hsum2_int : Integrable (fun z :
        EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) ↦
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          pJoint t z.1 z.2 * ((G z.1 z.2 u * (G z.1 z.2 u)ᵀ) i j *
            eucPartialDeriv i (eucPartialDeriv j F) z.1)) volume :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hG_term_int i j).const_mul _
    rw [hsplit, integral_add hsum1_int hsum2_int,
      integral_finsetSum Finset.univ fun i _ ↦ hf_term_int i,
      integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hG_term_int i j]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hG_term_int _ j, hf_term_eq, hG_term_eq]
    have hJ_mul_int (i : Fin N) :
        Integrable (fun y ↦ eucPartialDeriv i (delayFpeDriftFlux f pJoint t i) y * F y) volume :=
      ((hJ'_cont i).mul hF.continuous).integrable_of_hasCompactSupport hF_supp.mul_left
    have hD_mul_int (i j : Fin N) :
        Integrable (fun y ↦
          eucPartialDeriv i (eucPartialDeriv j (delayFpeDiffFlux G pJoint t i j)) y * F y)
          volume :=
      ((hD''_cont i j).mul hF.continuous).integrable_of_hasCompactSupport hF_supp.mul_left
    have hJ_mul_neg (i : Fin N) :
        Integrable (fun y ↦ -(eucPartialDeriv i (delayFpeDriftFlux f pJoint t i) y * F y))
          volume :=
      (hJ_mul_int i).neg
    have hrhs_split : (fun y ↦ delayFpeRhs f G pJoint t y * F y) =
        fun y ↦ (∑ i : Fin N, -(eucPartialDeriv i (delayFpeDriftFlux f pJoint t i) y * F y)) +
          (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            eucPartialDeriv i (eucPartialDeriv j (delayFpeDiffFlux G pJoint t i j)) y * F y := by
      ext y
      simp only [delayFpeRhs_def, add_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul,
        mul_assoc]
    have hint_Jneg : Integrable (fun y ↦ ∑ i : Fin N,
        -(eucPartialDeriv i (delayFpeDriftFlux f pJoint t i) y * F y)) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦ hJ_mul_neg i
    have hint_Dsum : Integrable (fun y ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        eucPartialDeriv i (eucPartialDeriv j (delayFpeDiffFlux G pJoint t i j)) y * F y)
        volume :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hD_mul_int i j).const_mul _
    rw [hrhs_split, integral_add hint_Jneg hint_Dsum,
      integral_finsetSum Finset.univ fun i _ ↦ hJ_mul_neg i,
      integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hD_mul_int i j]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hD_mul_int _ j, integral_neg]
  have hint_pt : Integrable (fun y ↦ p_t t y * F y) volume :=
    (hpt_cont.mul hF.continuous).integrable_of_hasCompactSupport hF_supp.mul_left
  have hint_rhs : Integrable (fun y ↦ delayFpeRhs f G pJoint t y * F y) volume :=
    (hrhs_cont.mul hF.continuous).integrable_of_hasCompactSupport hF_supp.mul_left
  rw [show (fun y ↦ (p_t t - delayFpeRhs f G pJoint t) y * F y) =
      fun y ↦ p_t t y * F y - delayFpeRhs f G pJoint t y * F y by
        ext y; simp only [Pi.sub_apply]; ring,
    integral_sub hint_pt hint_rhs, hEq, hRHS_dens, hRHS_ibp, sub_self]

end StrongDelayFokkerPlanck

/-! ### 2. Diffusion-Covariance Invariance (`G * Gᵀ = Q * Qᵀ`) -/

section CovarianceInvariance

/-- Equality of diffusion covariances `(G * Gᵀ) = (Q * Qᵀ)` implies equality of weak Delay
Fokker–Planck generators `delayFpeWeakGen f G F = delayFpeWeakGen f Q F`. -/
theorem delayFpeWeakGen_eq_of_mul_transpose_eq {N M K q : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (Q : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin K) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ)
    {y : EuclideanSpace ℝ (Fin N)} {yD : Fin q → EuclideanSpace ℝ (Fin N)} {s : ℝ≥0}
    (hGQ : G y yD s * (G y yD s)ᵀ = Q y yD s * (Q y yD s)ᵀ) :
    delayFpeWeakGen f G F y yD s = delayFpeWeakGen f Q F y yD s := by
  simp only [delayFpeWeakGen_def, hGQ]

/-- Equality of diffusion covariances implies equality of the integrated diffusion fluxes
`delayFpeDiffFlux`. -/
theorem delayFpeDiffFlux_eq_of_mul_transpose_eq {N M K q : ℕ}
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (Q : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin K) ℝ)
    (pJoint : ℝ → EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ)
    {s : ℝ} (i j : Fin N) (y : EuclideanSpace ℝ (Fin N))
    (hGQ : ∀ yD, G y yD s.toNNReal * (G y yD s.toNNReal)ᵀ =
      Q y yD s.toNNReal * (Q y yD s.toNNReal)ᵀ) :
    delayFpeDiffFlux G pJoint s i j y = delayFpeDiffFlux Q pJoint s i j y := by
  simp only [delayFpeDiffFlux_def]
  congr 1 with yD
  rw [hGQ yD]

/-- Equality of diffusion covariances implies equality of the strong Delay Fokker–Planck PDE
right-hand side `delayFpeRhs f G pJoint s y = delayFpeRhs f Q pJoint s y`. -/
theorem delayFpeRhs_eq_of_mul_transpose_eq {N M K q : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (Q : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin K) ℝ)
    (pJoint : ℝ → EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ)
    {s : ℝ} (y : EuclideanSpace ℝ (Fin N))
    (hGQ : ∀ y' yD, G y' yD s.toNNReal * (G y' yD s.toNNReal)ᵀ =
      Q y' yD s.toNNReal * (Q y' yD s.toNNReal)ᵀ) :
    delayFpeRhs f G pJoint s y = delayFpeRhs f Q pJoint s y := by
  simp only [delayFpeRhs_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hflux : delayFpeDiffFlux G pJoint s i j = delayFpeDiffFlux Q pJoint s i j :=
    funext fun y' ↦ delayFpeDiffFlux_eq_of_mul_transpose_eq G Q pJoint i j y' (hGQ y')
  rw [hflux]

/-- **Delay Fokker–Planck diffusion-covariance invariance (`paper.tex:184`)**: whenever
`G * Gᵀ = Q * Qᵀ` pointwise and `Q` is Borel measurable, any continuous-path solution `Y` of the
`G`-SDDE induces a sample-path solution `(t, p) ↦ Y t p.1.1` of the `Q`-SDDE on the enlarged
product Wiener space with identical weak Delay Fokker–Planck generator, identical strong Delay
Fokker–Planck PDE right-hand side, identical finite-dimensional distributions, and identical
joint `(Y_s, Y_{s-τ})` marginals. -/
theorem delayFokkerPlanck_cov_invariance {N M K q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin M → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (τ : Fin q → ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (Q : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin K) ℝ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ≥0)
    (hY : IsItoSDDESolution hW τ φ f G Y T)
    (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hφ : ContinuousOn φ (Set.Iic 0)) (hY0 : ∀ ω, Y 0 ω = φ 0)
    (hGQ : ∀ y yD s, G y yD s * (G y yD s)ᵀ = Q y yD s * (Q y yD s)ᵀ)
    (hQ_meas : Measurable fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ Q p.1 p.2.1 p.2.2) :
    ∃ (WQ : Fin K → ℝ≥0 → (Ω × MultiWienerSpace (Fin N)) × MultiWienerSpace (Fin K) → ℝ)
      (hWQ : IsFilteredIndepPreBrownian
        ((ℱ.prod (multiWienerFiltration (Fin N))).prod (multiWienerFiltration (Fin K))) WQ
        ((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K)))),
      (∀ k, ∀ᵐ p ∂((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K))),
        Continuous (fun t ↦ WQ k t p)) ∧
      IsItoSDDESolution hWQ τ φ f Q (fun t p ↦ Y t p.1.1) T ∧
      (∀ F y yD s, delayFpeWeakGen f G F y yD s = delayFpeWeakGen f Q F y yD s) ∧
      (∀ pJoint s y, delayFpeRhs f G pJoint s y = delayFpeRhs f Q pJoint s y) ∧
      (∀ (m : ℕ) (ts : Fin m → ℝ≥0),
        Measure.map (fun p i ↦ Y (ts i) p.1.1)
          ((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K))) =
        Measure.map (fun ω i ↦ Y (ts i) ω) P) ∧
      (∀ s : ℝ≥0,
        Measure.map (fun p ↦ (Y s p.1.1, delayedEval τ φ (fun t p' ↦ Y t p'.1.1) s p))
          ((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K))) =
        Measure.map (fun ω ↦ (Y s ω, delayedEval τ φ Y s ω)) P) := by
  have := hW.isProbabilityMeasure
  obtain ⟨WQ, hWQ, hcWQ, hYQ⟩ :=
    samplePathEquivalence_of_mul_transpose_eq_of_measurable hW hcW τ φ f G Q Y T hY
      hY_cont hφ hY0 hGQ hQ_meas
  let P₁ := P.prod (multiWienerMeasure (Fin N))
  let P₂ := P₁.prod (multiWienerMeasure (Fin K))
  have hfst1 : MeasurePreserving (Prod.fst : Ω × MultiWienerSpace (Fin N) → Ω) P₁ P :=
    measurePreserving_fst
  have hfst2 : MeasurePreserving
      (Prod.fst : (Ω × MultiWienerSpace (Fin N)) × MultiWienerSpace (Fin K) →
        Ω × MultiWienerSpace (Fin N)) P₂ P₁ :=
    measurePreserving_fst
  have hfst : MeasurePreserving (fun p : (Ω × MultiWienerSpace (Fin N)) ×
      MultiWienerSpace (Fin K) ↦ p.1.1) P₂ P :=
    hfst1.comp hfst2
  have hY_meas (s : ℝ≥0) : Measurable (Y s) :=
    (((isItoSDDESolution_iff ..).mp hY).1 s).mono (ℱ.le s) le_rfl
  refine ⟨WQ, hWQ, hcWQ, hYQ,
    fun F y yD s ↦ delayFpeWeakGen_eq_of_mul_transpose_eq f G Q F (hGQ y yD s),
    fun pJoint s y ↦ delayFpeRhs_eq_of_mul_transpose_eq f G Q pJoint y fun y' yD ↦ hGQ y' yD _,
    fun m ts ↦ ?_, fun s ↦ ?_⟩
  · have hm : Measurable (fun ω (i : Fin m) ↦ Y (ts i) ω) :=
      measurable_pi_iff.mpr fun i ↦ hY_meas (ts i)
    have hcomp : (fun (p : (Ω × MultiWienerSpace (Fin N)) × MultiWienerSpace (Fin K))
        (i : Fin m) ↦ Y (ts i) p.1.1) =
        (fun ω (i : Fin m) ↦ Y (ts i) ω) ∘ fun p ↦ p.1.1 := rfl
    change Measure.map (fun (p : (Ω × MultiWienerSpace (Fin N)) × MultiWienerSpace (Fin K))
        (i : Fin m) ↦ Y (ts i) p.1.1) P₂ = Measure.map (fun ω i ↦ Y (ts i) ω) P
    rw [hcomp, ← Measure.map_map hm hfst.measurable, hfst.map_eq]
  · have hD_meas : Measurable (delayedEval τ φ Y s) :=
      (delayedEval_adapted τ φ ((isItoSDDESolution_iff ..).mp hY).1 s).mono (ℱ.le s) le_rfl
    have hΦ_meas : Measurable (fun ω ↦ (Y s ω, delayedEval τ φ Y s ω)) :=
      (hY_meas s).prodMk hD_meas
    have hdeq : (fun p : (Ω × MultiWienerSpace (Fin N)) × MultiWienerSpace (Fin K) ↦
        (Y s p.1.1, delayedEval τ φ (fun t p' ↦ Y t p'.1.1) s p)) =
        (fun ω ↦ (Y s ω, delayedEval τ φ Y s ω)) ∘ fun p ↦ p.1.1 := by
      ext1 p; simp only [Function.comp_apply, delayedEval_def]
    rw [hdeq, ← Measure.map_map hΦ_meas hfst.measurable, hfst.map_eq]

end CovarianceInvariance

/-! ### 3. Non-Vacuous Delayed Brownian Witness -/

section Witness

private lemma isFilteredIndepPreBrownian_multiWiener_one :
    IsFilteredIndepPreBrownian (multiWienerFiltration (Fin 1))
      (fun k : Fin 1 ↦ multiWienerCoord k) (multiWienerMeasure (Fin 1)) := by
  refine ⟨inferInstance,
    fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
    fun k ↦ adapted_multiWienerCoord k, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  rw [show MeasurableSpace.comap (fun (ω : MultiWienerSpace (Fin 1)) (k : Fin 1) ↦
      multiWienerCoord k t ω - multiWienerCoord k s ω) inferInstance =
      ⨆ k : Fin 1,
        MeasurableSpace.comap (multiWienerCoord k t - multiWienerCoord k s) inferInstance
    from by rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
            exact iSup_congr fun k ↦ by rw [MeasurableSpace.comap_comp]; rfl]
  exact indep_iSup_comap_sub_multiWienerFiltration hst

private lemma gaussianPDFReal_diag_hasDerivAt {s : ℝ} (hs : 0 < s) (z : ℝ) :
    HasDerivAt (fun r : ℝ ↦ gaussianPDFReal r r.toNNReal z)
      ((1 / 2 : ℝ) * (((z - s) ^ 2 / s ^ 2 - 1 / s) * gaussianPDFReal s s.toNNReal z) -
        (-(z - s) / s * gaussianPDFReal s s.toNNReal z)) s := by
  let k : ℝ → ℝ := fun r ↦ (√(2 * π * r))⁻¹ * Real.exp (-(z - r) ^ 2 / (2 * r))
  have heq : (fun r : ℝ ↦ gaussianPDFReal r r.toNNReal z) =ᶠ[𝓝 s] k := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    simp only [k, gaussianPDFReal_def, Real.coe_toNNReal r hr.le]
  have h2pis : 0 < 2 * π * s := by positivity
  have hsqrt_pos : 0 < √(2 * π * s) := Real.sqrt_pos.mpr h2pis
  have hinv : HasDerivAt (fun r : ℝ ↦ (√(2 * π * r))⁻¹)
      (-((√(2 * π * s)) ^ 2)⁻¹ * (2 * π / (2 * √(2 * π * s)))) s :=
    (hasDerivAt_inv hsqrt_pos.ne').comp s
      ((show HasDerivAt (fun r : ℝ ↦ 2 * π * r) (2 * π) s by
        simpa using (hasDerivAt_id s).const_mul (2 * π)).sqrt h2pis.ne')
  have hsub : HasDerivAt (fun r : ℝ ↦ z - r) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub z
  have hnum : HasDerivAt (fun r : ℝ ↦ -(z - r) ^ 2) (2 * (z - s)) s := by
    convert (hsub.fun_pow 2).neg using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hden : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  have hquo : HasDerivAt (fun r : ℝ ↦ -(z - r) ^ 2 / (2 * r))
      ((2 * (z - s) * (2 * s) - -(z - s) ^ 2 * 2) / (2 * s) ^ 2) s :=
    hnum.div hden (by positivity)
  refine ((hinv.mul hquo.exp).congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [gaussianPDFReal_def, Real.coe_toNNReal s hs.le]
  rw [Real.sq_sqrt h2pis.le]; field_simp [hs.ne', hsqrt_pos.ne', Real.pi_pos.ne']; ring

private lemma gaussianPDFReal_conv_add {s : ℝ} (hs : 1 / 2 < s) (y : ℝ) :
    ∫ yD : ℝ, gaussianPDFReal (yD + 1 / 4) (1 / 4 : ℝ≥0) y *
      gaussianPDFReal (s - 1 / 4) (s - 1 / 4).toNNReal yD =
      gaussianPDFReal s s.toNNReal y := by
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 / 4 := by linarith
  let vStar : ℝ≥0 := ⟨(s - 1 / 4) * (1 / 4) / s, by positivity⟩
  have hvStar_val : (vStar : ℝ) = (s - 1 / 4) * (1 / 4) / s := rfl
  have hvStar_ne : vStar ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hvStar_val]
    positivity
  let mStar : ℝ := (s - 1 / 4) * y / s
  have hmStar_val : mStar = (s - 1 / 4) * y / s := rfl
  have h14_val : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  have hpt (yD : ℝ) :
      gaussianPDFReal (yD + 1 / 4) (1 / 4 : ℝ≥0) y *
        gaussianPDFReal (s - 1 / 4) (s - 1 / 4).toNNReal yD =
        gaussianPDFReal s s.toNNReal y * gaussianPDFReal mStar vStar yD := by
    simp only [gaussianPDFReal_def, Real.coe_toNNReal s hs_pos.le,
      Real.coe_toNNReal (s - 1 / 4) hs1_pos.le]
    have hpre : (√(2 * π * ((1 / 4 : ℝ≥0) : ℝ)))⁻¹ * (√(2 * π * (s - 1 / 4)))⁻¹ =
        (√(2 * π * s))⁻¹ * (√(2 * π * (vStar : ℝ)))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity)]
      congr 2
      rw [hvStar_val, h14_val]
      field_simp [hs_pos.ne']
    have hexp :
        Real.exp (-(y - (yD + 1 / 4)) ^ 2 / (2 * ((1 / 4 : ℝ≥0) : ℝ))) *
          Real.exp (-(yD - (s - 1 / 4)) ^ 2 / (2 * (s - 1 / 4))) =
          Real.exp (-(y - s) ^ 2 / (2 * s)) *
            Real.exp (-(yD - mStar) ^ 2 / (2 * (vStar : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      rw [hvStar_val, hmStar_val, h14_val]
      have hs1_ne : s - 1 / 4 ≠ 0 := hs1_pos.ne'
      have hprod_ne : (2 : ℝ) * s * (s - 1 / 4) ≠ 0 := by positivity
      apply mul_right_cancel₀ hprod_ne
      simp only [add_mul]
      have ht1 : -(y - (yD + 1 / 4)) ^ 2 / (2 * (1 / 4 : ℝ)) * (2 * s * (s - 1 / 4)) =
          -(y - (yD + 1 / 4)) ^ 2 * (4 * s * (s - 1 / 4)) := by ring
      have ht2 : -(yD - (s - 1 / 4)) ^ 2 / (2 * (s - 1 / 4)) * (2 * s * (s - 1 / 4)) =
          -(yD - (s - 1 / 4)) ^ 2 * s := by
        rw [show 2 * s * (s - 1 / 4) = (2 * (s - 1 / 4)) * s by ring, ← mul_assoc,
          div_mul_cancel₀ _ (by positivity)]
      have ht3 : -(y - s) ^ 2 / (2 * s) * (2 * s * (s - 1 / 4)) =
          -(y - s) ^ 2 * (s - 1 / 4) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      have ht4 : -(yD - (s - 1 / 4) * y / s) ^ 2 / (2 * ((s - 1 / 4) * (1 / 4) / s)) *
          (2 * s * (s - 1 / 4)) = -4 * (s * yD - (s - 1 / 4) * y) ^ 2 := by
        rw [show (2 : ℝ) * ((s - 1 / 4) * (1 / 4) / s) = (s - 1 / 4) / (2 * s) by ring,
          div_div_eq_mul_div,
          show -(yD - (s - 1 / 4) * y / s) ^ 2 * (2 * s) / (s - 1 / 4) * (2 * s * (s - 1 / 4)) =
            -(yD - (s - 1 / 4) * y / s) ^ 2 * (2 * s) * (2 * s) * (s - 1 / 4) / (s - 1 / 4) by
            ring,
          mul_div_cancel_right₀ _ hs1_ne,
          show -(yD - (s - 1 / 4) * y / s) ^ 2 * (2 * s) * (2 * s) =
            -4 * (s * (yD - (s - 1 / 4) * y / s)) ^ 2 by ring,
          mul_sub, mul_div_cancel₀ _ hs_pos.ne']
      rw [ht1, ht2, ht3, ht4]
      ring
    rw [mul_mul_mul_comm, hpre, hexp, mul_mul_mul_comm]
  simp_rw [hpt, integral_const_mul, integral_gaussianPDFReal_eq_one mStar hvStar_ne, mul_one]

private def witnessF : EuclideanSpace ℝ (Fin 1) → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ≥0 →
    EuclideanSpace ℝ (Fin 1) :=
  fun _ _ _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)

private def witnessG : EuclideanSpace ℝ (Fin 1) → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ≥0 →
    Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)

private def witnessH : EuclideanSpace ℝ (Fin 1) → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ≥0 →
    Matrix (Fin 1) (Fin 2) ℝ :=
  fun _ _ _ ↦ Matrix.of ![![(3 / 5 : ℝ), (4 / 5 : ℝ)]]

private def witnessY (t : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (t : ℝ) + multiWienerCoord 0 t ω

private def witnessP (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  gaussianPDFReal s s.toNNReal (y.ofLp 0)

private def witnessPt (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * (((y.ofLp 0 - s) ^ 2 / s ^ 2 - 1 / s) *
    gaussianPDFReal s s.toNNReal (y.ofLp 0)) -
    (-(y.ofLp 0 - s) / s * gaussianPDFReal s s.toNNReal (y.ofLp 0))

private def witnessPJoint (s : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (yD : Fin 1 → EuclideanSpace ℝ (Fin 1)) : ℝ :=
  gaussianPDFReal ((yD 0).ofLp 0 + 1 / 4) (1 / 4 : ℝ≥0) (y.ofLp 0) *
    gaussianPDFReal (s - 1 / 4) (s - 1 / 4).toNNReal ((yD 0).ofLp 0)

private def witnessESpace : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma witnessESpace_mp : MeasurePreserving witnessESpace volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma witnessESpace_symm (r : ℝ) :
    witnessESpace.symm r = WithLp.toLp 2 fun _ : Fin 1 ↦ r := by
  ext i; fin_cases i; simp [witnessESpace]

private def witnessEDelay : (Fin 1 → EuclideanSpace ℝ (Fin 1)) ≃ᵐ ℝ :=
  (MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin 1))).trans witnessESpace

private lemma witnessEDelay_mp : MeasurePreserving witnessEDelay volume volume :=
  witnessESpace_mp.comp (volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin 1)))

private def witnessEProd :
    EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ≃ᵐ ℝ × ℝ :=
  witnessESpace.prodCongr witnessEDelay

private lemma witnessEProd_mp : MeasurePreserving witnessEProd volume volume := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact witnessESpace_mp.prod witnessEDelay_mp

private lemma witnessY_continuous (ω : MultiWienerSpace (Fin 1)) :
    Continuous (fun t ↦ witnessY t ω) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ NNReal.continuous_coe.add (continuous_multiWienerCoord 0 ω))

private lemma witnessY_zero (ω : MultiWienerSpace (Fin 1)) : witnessY 0 ω = 0 := by
  ext i; fin_cases i; simp [witnessY, multiWienerCoord_zero]

private lemma witness_isSol :
    IsItoSDDESolution isFilteredIndepPreBrownian_multiWiener_one (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0))
      (fun _ ↦ 0) witnessF witnessG witnessY 2 := by
  have hcB : ∀ᵐ ω ∂(multiWienerMeasure (Fin 1)),
      Continuous (fun t ↦ multiWienerCoord (κ := Fin 1) 0 t ω) :=
    .of_forall (continuous_multiWienerCoord 0)
  have hIto : multiLocalItoIntegral isFilteredIndepPreBrownian_multiWiener_one
      (fun k s ω' ↦ witnessG (witnessY s ω')
        (delayedEval (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0)) (fun _ ↦ 0) witnessY s ω') s 0 k)
      ≡ᵐ[multiWienerMeasure (Fin 1)] multiWienerCoord 0 := by
    have hc := (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1)
      0).localItoIntegral_one_indist hcB
    filter_upwards [hc] with ω hω t
    have heq : (fun s ω' ↦ witnessG (witnessY s ω')
        (delayedEval (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0)) (fun _ ↦ 0) witnessY s ω') s 0 0) =
        (1 : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ) := by
      ext s ω'; simp [witnessG]
    rw [multiLocalItoIntegral_apply, Fin.sum_univ_one, heq]
    exact hω t
  rw [isItoSDDESolution_iff]
  refine ⟨fun t ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp (by
      let _ : MeasurableSpace (MultiWienerSpace (Fin 1)) := multiWienerFiltration (Fin 1) t
      exact measurable_pi_iff.mpr fun _ ↦
        measurable_const.add (adapted_multiWienerCoord 0 t)),
    .of_forall witnessY_continuous, .of_forall witnessY_zero,
    fun _ _ ↦ (locallyBrownianIntegrable_const_iff
      (P := multiWienerMeasure (Fin 1))).mpr stronglyMeasurable_const,
    fun _ ↦ .of_forall fun _ ↦ integrableOn_const (by simp [nnvolume_Iic]),
    fun i ↦ ?_⟩
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  filter_upwards [hIto] with ω hω t _
  rw [hω t]
  have hf1 : ∀ s, (witnessF (witnessY s ω)
      (delayedEval (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0)) (fun _ ↦ 0) witnessY s ω) s).ofLp 0 = 1 :=
    fun _ ↦ rfl
  simp_rw [hf1]
  rw [setIntegral_const, Measure.real_def, nnvolume_Iic, ENNReal.coe_toReal, smul_eq_mul]
  simp [witnessY, multiWienerCoord_zero, add_comm]

private lemma witnessP_pos {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 2)
    (y : EuclideanSpace ℝ (Fin 1)) : 0 < witnessP s y := by
  have hs_pos : 0 < s := by linarith [hs.1]
  have hsn : s.toNNReal ≠ 0 := by
    intro h; have := congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) h
    simp [Real.coe_toNNReal s hs_pos.le] at this; linarith
  exact gaussianPDFReal_pos s s.toNNReal (y.ofLp 0) hsn

private lemma witnessP_continuous {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 2) :
    Continuous (witnessP s) := by
  have hs_pos : 0 < s := by linarith [hs.1]
  have hfun : witnessP s =
      fun y ↦ (√(2 * π * s))⁻¹ * Real.exp (-(y.ofLp 0 - s) ^ 2 / (2 * s)) := by
    ext y; simp only [witnessP, gaussianPDFReal_def, Real.coe_toNNReal s hs_pos.le]
  rw [hfun]
  have hcoord : Continuous fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  exact continuous_const.mul (Real.continuous_exp.comp
    ((((hcoord.sub continuous_const).pow 2).neg).div_const (2 * s)))

private lemma witnessP_contDiff {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 2) :
    ContDiff ℝ 2 (witnessP s) := by
  have hs_pos : 0 < s := by linarith [hs.1]
  have hfun : witnessP s =
      fun y ↦ (√(2 * π * s))⁻¹ * Real.exp (-(y.ofLp 0 - s) ^ 2 / (2 * s)) := by
    ext y; simp only [witnessP, gaussianPDFReal_def, Real.coe_toNNReal s hs_pos.le]
  rw [hfun]
  have hcoord : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.of_le le_top
  exact contDiff_const.mul (ContDiff.exp
    ((((hcoord.sub contDiff_const).pow 2).neg).div_const (2 * s)))

private lemma witnessPt_continuousOn :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ witnessPt q.1 q.2)
      (Ioo (1 / 2 : ℝ) 2 ×ˢ Set.univ) := by
  have hcon : EqOn (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ witnessPt q.1 q.2)
      (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * (((q.2.ofLp 0 - q.1) ^ 2 / q.1 ^ 2 - 1 / q.1) *
          ((√(2 * π * q.1))⁻¹ * Real.exp (-(q.2.ofLp 0 - q.1) ^ 2 / (2 * q.1)))) -
          (-(q.2.ofLp 0 - q.1) / q.1 *
            ((√(2 * π * q.1))⁻¹ * Real.exp (-(q.2.ofLp 0 - q.1) ^ 2 / (2 * q.1)))))
      (Ioo (1 / 2 : ℝ) 2 ×ˢ Set.univ) := by
    intro q hq
    have hq_pos : 0 < q.1 := by linarith [hq.1.1]
    simp only [witnessPt, gaussianPDFReal_def, Real.coe_toNNReal q.1 hq_pos.le]
  refine ContinuousOn.congr ?_ hcon
  have hq1 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.1)
      (Ioo (1 / 2 : ℝ) 2 ×ˢ Set.univ) := continuous_fst.continuousOn
  have hq2 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.2.ofLp 0)
      (Ioo (1 / 2 : ℝ) 2 ×ˢ Set.univ) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd).continuousOn
  have hne : ∀ q ∈ Ioo (1 / 2 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))), q.1 ≠ 0 :=
    fun q hq ↦ by linarith [hq.1.1]
  have hsqrt_ne : ∀ q ∈ Ioo (1 / 2 : ℝ) 2 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
      √(2 * π * q.1) ≠ 0 := fun q hq ↦ by
    have hq_pos : 0 < q.1 := by linarith [hq.1.1]
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpdf : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      (√(2 * π * q.1))⁻¹ * Real.exp (-(q.2.ofLp 0 - q.1) ^ 2 / (2 * q.1)))
      (Ioo (1 / 2 : ℝ) 2 ×ˢ Set.univ) :=
    ((continuousOn_const.mul hq1).sqrt.inv₀ hsqrt_ne).mul
      (Real.continuous_exp.comp_continuousOn
        (((((hq2.sub hq1).pow 2).neg).div (continuousOn_const.mul hq1)
          (fun q hq ↦ mul_ne_zero two_ne_zero (hne q hq)))))
  exact (continuousOn_const.mul
    ((((((hq2.sub hq1).pow 2).div (hq1.pow 2) (fun q hq ↦ pow_ne_zero 2 (hne q hq))).sub
      (continuousOn_const.div hq1 hne))).mul hpdf)).sub
    ((((hq2.sub hq1).neg.div hq1 hne)).mul hpdf)

private lemma witness_marginal {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 2) :
    Measure.map (fun ω ↦ witnessY s.toNNReal ω) (multiWienerMeasure (Fin 1)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (witnessP s y)) := by
  have hs_pos : 0 < s := by linarith [hs.1]
  have hsn : s.toNNReal ≠ 0 := by
    intro h; have := congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) h
    simp [Real.coe_toNNReal s hs_pos.le] at this; linarith
  have h_law : HasLaw (fun ω ↦ (witnessY s.toNNReal ω).ofLp 0) (gaussianReal s s.toNNReal)
      (multiWienerMeasure (Fin 1)) := by
    have hB0 : HasLaw (multiWienerCoord (κ := Fin 1) 0 s.toNNReal) (gaussianReal 0 s.toNNReal)
        (multiWienerMeasure (Fin 1)) :=
      (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) 0).toIsPreBrownianReal.hasLaw_eval
        s.toNNReal
    simpa only [zero_add, witnessY, Real.coe_toNNReal s hs_pos.le, WithLp.ofLp_toLp] using
      gaussianReal_const_add hB0 s
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hm_y : Measurable (fun ω ↦ (witnessY s.toNNReal ω).ofLp 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
      ((((isItoSDDESolution_iff ..).mp witness_isSol).1 s.toNNReal).mono
        ((multiWienerFiltration (Fin 1)).le s.toNNReal) le_rfl)
  have hcomp : (fun ω ↦ witnessY s.toNNReal ω) =
      witnessESpace.symm ∘ fun ω ↦ (witnessY s.toNNReal ω).ofLp 0 := by
    ext1 ω; exact (witnessESpace_symm ((witnessY s.toNNReal ω).ofLp 0)).symm
  rw [hcomp, ← Measure.map_map witnessESpace.symm.measurable hm_y, h_law.map_eq,
    gaussianReal_of_var_ne_zero s hsn, lintegral_map hg witnessESpace.symm.measurable]
  simp_rw [← Function.comp_apply (f := g) (g := witnessESpace.symm)]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF s s.toNNReal)
    (hg.comp witnessESpace.symm.measurable)]
  simp only [gaussianPDF_def]
  rw [← witnessESpace_mp.lintegral_comp
    (((measurable_gaussianPDFReal s s.toNNReal).ennreal_ofReal).mul
      (hg.comp witnessESpace.symm.measurable))]
  simp only [Pi.mul_apply, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  have heSpace_apply (y : EuclideanSpace ℝ (Fin 1)) : witnessESpace y = y.ofLp 0 := rfl
  simp only [heSpace_apply]
  rw [lintegral_withDensity_eq_lintegral_mul _
    ((witnessP_continuous hs).measurable.ennreal_ofReal) hg]
  rfl

private lemma witnessPJoint_pos {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 2)
    (y : EuclideanSpace ℝ (Fin 1)) (yD : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    0 < witnessPJoint s y yD := by
  have hs1_pos : 0 < s - 1 / 4 := by linarith [hs.1]
  have hs1n : (s - 1 / 4).toNNReal ≠ 0 := by
    intro h; have := congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) h
    simp at this; linarith
  exact mul_pos
    (gaussianPDFReal_pos ((yD 0).ofLp 0 + 1 / 4) (1 / 4 : ℝ≥0) (y.ofLp 0) (by norm_num))
    (gaussianPDFReal_pos (s - 1 / 4) (s - 1 / 4).toNNReal ((yD 0).ofLp 0) hs1n)

private lemma witnessPJoint_measurable (s : ℝ) :
    Measurable (Function.uncurry (witnessPJoint s)) := by
  let pJ : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun z ↦ gaussianPDFReal ((z.2 0).ofLp 0 + 1 / 4) (1 / 4 : ℝ≥0) (z.1.ofLp 0) *
      gaussianPDFReal (s - 1 / 4) (s - 1 / 4).toNNReal ((z.2 0).ofLp 0)
  change Measurable pJ
  have h1 : Measurable fun z :
      EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦ z.1.ofLp 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp measurable_fst
  have h2 : Measurable fun z :
      EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦ (z.2 0).ofLp 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
      ((measurable_pi_apply 0).comp measurable_snd)
  have hpdf1 : Measurable fun z :
      EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
      gaussianPDFReal ((z.2 0).ofLp 0 + 1 / 4) (1 / 4 : ℝ≥0) (z.1.ofLp 0) :=
    measurable_uncurry_gaussianPDFReal.comp ((h2.add_const _).prodMk (measurable_const.prodMk h1))
  have hpdf2 : Measurable fun z :
      EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
      gaussianPDFReal (s - 1 / 4) (s - 1 / 4).toNNReal ((z.2 0).ofLp 0) :=
    (measurable_gaussianPDFReal (s - 1 / 4) (s - 1 / 4).toNNReal).comp h2
  exact hpdf1.mul hpdf2

private lemma witness_joint {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 2) :
    Measure.map (fun ω ↦ (witnessY s.toNNReal ω,
        delayedEval (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0)) (fun _ ↦ 0) witnessY s.toNNReal ω))
        (multiWienerMeasure (Fin 1)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (witnessPJoint s z.1 z.2)) := by
  let P := multiWienerMeasure (Fin 1)
  let ℱ := multiWienerFiltration (Fin 1)
  let B : Fin 1 → ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := fun k ↦ multiWienerCoord k
  let τ : Fin 1 → ℝ≥0 := fun _ ↦ (1 / 4 : ℝ≥0)
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hs_pos : 0 < s := by linarith [hs.1]
  have hs1_pos : 0 < s - 1 / 4 := by linarith [hs.1]
  let u : ℝ≥0 := s.toNNReal
  let uτ : ℝ≥0 := u - (1 / 4 : ℝ≥0)
  have hu_eq : (u : ℝ) = s := Real.coe_toNNReal s hs_pos.le
  have htau_coe : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  have htau_le : (1 / 4 : ℝ≥0) ≤ u := by
    rw [← NNReal.coe_le_coe, hu_eq, htau_coe]; linarith [hs.1]
  have huτ_le : uτ ≤ u := tsub_le_self
  have huτ_eq : uτ = (s - 1 / 4).toNNReal := by
    ext; rw [NNReal.coe_sub htau_le, hu_eq, Real.coe_toNNReal (s - 1 / 4) hs1_pos.le]; norm_num
  have hu_sub_uτ : u - uτ = (1 / 4 : ℝ≥0) := tsub_tsub_cancel_of_le htau_le
  have huτ_ne : uτ ≠ 0 := by
    intro h; have := congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) h
    simp [huτ_eq] at this; linarith
  let X₁ : MultiWienerSpace (Fin 1) → ℝ := fun ω ↦ (s - 1 / 4) + B 0 uτ ω
  let Δ : MultiWienerSpace (Fin 1) → ℝ := fun ω ↦ B 0 u ω - B 0 uτ ω
  have hX₁_meas : Measurable[ℱ uτ] X₁ := measurable_const.add (adapted_multiWienerCoord 0 uτ)
  have hΔ_meas : Measurable Δ :=
    ((adapted_multiWienerCoord 0 u).mono (ℱ.le u) le_rfl).sub
      ((adapted_multiWienerCoord 0 uτ).mono (ℱ.le uτ) le_rfl)
  have hX₁_law : HasLaw X₁ (gaussianReal (s - 1 / 4) uτ) P := by
    have hB0 := (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1)
      0).toIsPreBrownianReal.hasLaw_eval uτ
    simpa only [zero_add] using gaussianReal_const_add hB0 (s - 1 / 4)
  have hΔ_law : HasLaw Δ (gaussianReal 0 (1 / 4)) P := by
    rw [← hu_sub_uτ]
    exact hasLaw_sub_multiWienerCoord (κ := Fin 1) 0 huτ_le
  have hIndep : IndepFun Δ X₁ P :=
    (IndepFun_iff_Indep Δ X₁ P).mpr
      (indep_of_indep_of_le_right
        ((isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) 0).indep_sub huτ_le)
        hX₁_meas.comap_le)
  have hprod_law : Measure.map (fun ω ↦ (Δ ω, X₁ ω)) P =
      (gaussianReal 0 (1 / 4)).prod (gaussianReal (s - 1 / 4) uτ) := by
    rw [hIndep.map_prod_eq_prod_map_map hΔ_meas.aemeasurable
      (hX₁_meas.mono (ℱ.le uτ) le_rfl).aemeasurable, hΔ_law.map_eq, hX₁_law.map_eq]
  let ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
    fun q ↦ witnessEProd.symm (q.2 + 1 / 4 + q.1, q.2)
  have hψ_meas : Measurable ψ :=
    witnessEProd.symm.measurable.comp
      (((measurable_snd.add_const _).add measurable_fst).prodMk measurable_snd)
  have hcomp_eq : (fun ω ↦ (witnessY s.toNNReal ω, delayedEval τ φ witnessY s.toNNReal ω)) =
      ψ ∘ fun ω ↦ (Δ ω, X₁ ω) := by
    ext1 ω
    simp only [Function.comp_apply, ψ]
    ext1
    · change witnessY s.toNNReal ω = witnessESpace.symm (X₁ ω + 1 / 4 + Δ ω)
      rw [witnessESpace_symm]
      ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
      simp [witnessY, u, hu_eq, X₁, Δ, B]; ring
    · change delayedEval τ φ witnessY s.toNNReal ω = witnessEDelay.symm (X₁ ω)
      funext k; have hk : k = 0 := Fin.eq_zero k; subst hk
      have hd : delayedEval τ φ witnessY s.toNNReal ω 0 = witnessY uτ ω :=
        delayedEval_of_le τ φ witnessY htau_le
      rw [hd]
      have heD_symm (r : ℝ) : (witnessEDelay.symm r) 0 = witnessESpace.symm r := rfl
      rw [heD_symm, witnessESpace_symm]
      ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
      simp only [witnessY, X₁, B, huτ_eq, Real.coe_toNNReal (s - 1 / 4) hs1_pos.le]
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hpair_meas : Measurable (fun ω ↦ (Δ ω, X₁ ω)) :=
    hΔ_meas.prodMk (hX₁_meas.mono (ℱ.le uτ) le_rfl)
  have hdens_m : Measurable (fun z : ℝ × ℝ ↦
      gaussianPDF 0 (1 / 4) z.1 * gaussianPDF (s - 1 / 4) uτ z.2) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)
  rw [hcomp_eq, ← Measure.map_map hψ_meas hpair_meas, hprod_law,
    lintegral_map hg hψ_meas, gaussianReal_of_var_ne_zero 0 (by norm_num),
    gaussianReal_of_var_ne_zero (s - 1 / 4) huτ_ne,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  simp_rw [← Function.comp_apply (f := g) (g := ψ)]
  rw [lintegral_withDensity_eq_lintegral_mul _ hdens_m (hg.comp hψ_meas)]
  have hprod_int : (∫⁻ q : ℝ × ℝ,
      ((fun z : ℝ × ℝ ↦ gaussianPDF 0 (1 / 4) z.1 * gaussianPDF (s - 1 / 4) uτ z.2) *
        (g ∘ ψ)) q ∂(volume.prod volume)) =
      ∫⁻ x₁ : ℝ, ∫⁻ y : ℝ,
        ENNReal.ofReal (gaussianPDFReal (x₁ + 1 / 4) (1 / 4 : ℝ≥0) y *
          gaussianPDFReal (s - 1 / 4) uτ x₁) *
          g (witnessEProd.symm (y, x₁)) := by
    rw [lintegral_prod _ (hdens_m.mul (hg.comp hψ_meas)).aemeasurable,
      lintegral_lintegral_swap (hdens_m.mul (hg.comp hψ_meas)).aemeasurable]
    refine lintegral_congr fun x₁ ↦ ?_
    rw [← lintegral_sub_right_eq_self (μ := volume) _ (x₁ + 1 / 4)]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply, Function.comp_apply, ψ, add_sub_cancel, gaussianPDF_def,
      gaussianPDFReal_sub, zero_add]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  have hm_swap : Measurable (Function.uncurry fun x₁ y : ℝ ↦
      ENNReal.ofReal (gaussianPDFReal (x₁ + 1 / 4) (1 / 4 : ℝ≥0) y *
        gaussianPDFReal (s - 1 / 4) uτ x₁) * g (witnessEProd.symm (y, x₁))) := by
    refine (Measurable.ennreal_ofReal ?_).mul
      (hg.comp (witnessEProd.symm.measurable.comp (measurable_snd.prodMk measurable_fst)))
    exact (measurable_uncurry_gaussianPDFReal.comp
      ((measurable_fst.add_const _).prodMk (measurable_const.prodMk measurable_snd))).mul
      ((measurable_gaussianPDFReal (s - 1 / 4) uτ).comp measurable_fst)
  have hswap := lintegral_lintegral_swap (μ := volume) (ν := volume) hm_swap.aemeasurable
  have hm_q : Measurable fun q : ℝ × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal (q.2 + 1 / 4) (1 / 4 : ℝ≥0) q.1 *
        gaussianPDFReal (s - 1 / 4) uτ q.2) * g (witnessEProd.symm q) := by
    refine (Measurable.ennreal_ofReal ?_).mul (hg.comp witnessEProd.symm.measurable)
    exact (measurable_uncurry_gaussianPDFReal.comp
      ((measurable_snd.add_const _).prodMk (measurable_const.prodMk measurable_fst))).mul
      ((measurable_gaussianPDFReal (s - 1 / 4) uτ).comp measurable_snd)
  have hback : (∫⁻ y : ℝ, ∫⁻ x₁ : ℝ,
      ENNReal.ofReal (gaussianPDFReal (x₁ + 1 / 4) (1 / 4 : ℝ≥0) y *
        gaussianPDFReal (s - 1 / 4) uτ x₁) *
        g (witnessEProd.symm (y, x₁))) =
      ∫⁻ q : ℝ × ℝ,
        ENNReal.ofReal (gaussianPDFReal (q.2 + 1 / 4) (1 / 4 : ℝ≥0) q.1 *
          gaussianPDFReal (s - 1 / 4) uτ q.2) *
          g (witnessEProd.symm q) ∂volume := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hm_q.aemeasurable]
  rw [hprod_int, hswap, hback, ← witnessEProd_mp.lintegral_comp hm_q]
  simp only [MeasurableEquiv.symm_apply_apply]
  have hpJ_m : Measurable (fun z : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
      ENNReal.ofReal (witnessPJoint s z.1 z.2)) := (witnessPJoint_measurable s).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hpJ_m hg]
  refine lintegral_congr fun z ↦ ?_
  have heSpace_apply (y : EuclideanSpace ℝ (Fin 1)) : witnessESpace y = y.ofLp 0 := rfl
  have heDelay_apply (yD : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
      witnessEDelay yD = (yD 0).ofLp 0 := rfl
  change ENNReal.ofReal (gaussianPDFReal (witnessEDelay z.2 + 1 / 4) (1 / 4) (witnessESpace z.1) *
      gaussianPDFReal (s - 1 / 4) uτ (witnessEDelay z.2)) * g z =
    ENNReal.ofReal (witnessPJoint s z.1 z.2) * g z
  simp only [witnessPJoint, huτ_eq, heSpace_apply, heDelay_apply]

private lemma witness_drift_eq {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 2) :
    delayFpeDriftFlux witnessF witnessPJoint s 0 = witnessP s := by
  ext y
  rw [delayFpeDriftFlux_def]
  simp only [witnessF, one_mul]
  have heDelay_apply (yD : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
      witnessEDelay yD = (yD 0).ofLp 0 := rfl
  have hpJ_comp : (fun yD : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ witnessPJoint s y yD) =
      fun yD ↦ gaussianPDFReal (witnessEDelay yD + 1 / 4) (1 / 4 : ℝ≥0) (y.ofLp 0) *
        gaussianPDFReal (s - 1 / 4) (s - 1 / 4).toNNReal (witnessEDelay yD) := rfl
  rw [hpJ_comp, witnessEDelay_mp.integral_comp' fun r : ℝ ↦
    gaussianPDFReal (r + 1 / 4) (1 / 4 : ℝ≥0) (y.ofLp 0) *
      gaussianPDFReal (s - 1 / 4) (s - 1 / 4).toNNReal r]
  exact gaussianPDFReal_conv_add hs.1 (y.ofLp 0)

private lemma witness_diff_eq {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 2) :
    delayFpeDiffFlux witnessG witnessPJoint s 0 0 = witnessP s := by
  ext y
  rw [delayFpeDiffFlux_def]
  simp only [witnessG, Matrix.transpose_one, mul_one, Matrix.one_apply_eq, one_mul]
  have hpJ_comp : (fun yD : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ witnessPJoint s y yD) =
      fun yD ↦ gaussianPDFReal (witnessEDelay yD + 1 / 4) (1 / 4 : ℝ≥0) (y.ofLp 0) *
        gaussianPDFReal (s - 1 / 4) (s - 1 / 4).toNNReal (witnessEDelay yD) := rfl
  rw [hpJ_comp, witnessEDelay_mp.integral_comp' fun r : ℝ ↦
    gaussianPDFReal (r + 1 / 4) (1 / 4 : ℝ≥0) (y.ofLp 0) *
      gaussianPDFReal (s - 1 / 4) (s - 1 / 4).toNNReal r]
  exact gaussianPDFReal_conv_add hs.1 (y.ofLp 0)

private lemma witness_pde_G :
    ∀ t ∈ Ioo (1 / 2 : ℝ) 2, ∀ y,
      witnessPt t y = delayFpeRhs witnessF witnessG witnessPJoint t y := by
  intro t ht y
  have hcB : ∀ k : Fin 1, ∀ᵐ ω ∂(multiWienerMeasure (Fin 1)),
      Continuous (fun t ↦ multiWienerCoord k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  refine delayFokkerPlanck_pde isFilteredIndepPreBrownian_multiWiener_one hcB witness_isSol
    continuousOn_const continuous_const continuous_const
    ⟨fun _ ↦ 1, integrable_const 1, .of_forall fun ω _ _ ↦ by simp [witnessF]⟩
    ⟨fun _ ↦ 1, memLp_const 1, .of_forall fun ω _ i k ↦ by
      simp only [witnessG, Matrix.one_apply]; intro k_1; split_ifs <;> norm_num⟩
    (U := Ioo (1 / 2 : ℝ) 2) isOpen_Ioo (fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩)
    (fun s hs y' ↦ (witnessP_pos hs y').le) (fun s hs ↦ witnessP_continuous hs)
    (fun s hs y' ↦ gaussianPDFReal_diag_hasDerivAt (by linarith [hs.1]) (y'.ofLp 0))
    witnessPt_continuousOn
    (fun s hs ↦ witness_marginal hs) (fun s hs y' yD ↦ (witnessPJoint_pos hs y' yD).le)
    (fun s _ ↦ witnessPJoint_measurable s) (fun s hs ↦ witness_joint hs)
    (fun s hs i ↦ by
      have hi : i = 0 := Fin.eq_zero i; subst hi
      rw [witness_drift_eq hs]; exact (witnessP_contDiff hs).of_le (by norm_num))
    (fun s hs i j ↦ by
      have hi : i = 0 := Fin.eq_zero i; subst hi
      have hj : j = 0 := Fin.eq_zero j; subst hj
      rw [witness_diff_eq hs]; exact witnessP_contDiff hs)
    ht y

/-- Non-vacuous delayed Gaussian witness jointly satisfying the hypotheses and conclusions of
`delayFokkerPlanck_pde` and `delayFokkerPlanck_cov_invariance`: `N = 1`, `M = 1`, `K = 2`,
`q = 1`, nonzero delay `τ = 1 / 4`, open time domain `U = Set.Ioo (1 / 2) 2 ⊆ (0, 2)`,
nonzero drift `f = 1`, diffusion covariance factorization `G * Gᵀ = H * Hᵀ` with
`G = [1]` and `H = [3/5, 4/5]`, strictly positive densities `p`, `pJoint`, nonvanishing PDE
time derivative `p_t 1 0 ≠ 0`, `p_t t y = delayFpeRhs f G pJoint t y = delayFpeRhs f H pJoint t y`
for all `t ∈ U` and `y`, and an equivalent sample-path `H`-SDDE solution on the enlarged
product Wiener space. -/
theorem exists_nontrivial_delayFokkerPlanck_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 1 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
      (φ : ℝ → EuclideanSpace ℝ (Fin 1))
      (f : EuclideanSpace ℝ (Fin 1) → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ≥0 →
        EuclideanSpace ℝ (Fin 1))
      (G : EuclideanSpace ℝ (Fin 1) → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ≥0 →
        Matrix (Fin 1) (Fin 1) ℝ)
      (H : EuclideanSpace ℝ (Fin 1) → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ≥0 →
        Matrix (Fin 1) (Fin 2) ℝ)
      (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (U : Set ℝ)
      (p p_t : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (pJoint : ℝ → EuclideanSpace ℝ (Fin 1) → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ),
      Nontrivial Ω ∧ IsOpen U ∧ U ⊆ Set.Ioo (0 : ℝ) (2 : ℝ) ∧ (1 : ℝ) ∈ U ∧
      f ≠ 0 ∧ G ≠ 0 ∧ H ≠ 0 ∧
      (∀ y yD s, G y yD s * (G y yD s)ᵀ = H y yD s * (H y yD s)ᵀ) ∧
      (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
      ContinuousOn φ (Set.Iic 0) ∧
      IsItoSDDESolution hB (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0)) φ f G Y 2 ∧
      (∀ s ∈ U, ∀ y, 0 < p s y ∧ Continuous (p s) ∧
        HasDerivAt (fun r ↦ p r y) (p_t s y) s ∧
        Measure.map (fun ω ↦ Y s.toNNReal ω) P =
          volume.withDensity (fun y' ↦ ENNReal.ofReal (p s y'))) ∧
      (∀ s ∈ U, ∀ y yD, 0 < pJoint s y yD) ∧
      p_t 1 0 ≠ 0 ∧
      (∀ t ∈ U, ∀ y, p_t t y = delayFpeRhs f G pJoint t y) ∧
      (∀ t ∈ U, ∀ y, p_t t y = delayFpeRhs f H pJoint t y) ∧
      (∃ (WH : Fin 2 → ℝ≥0 → (Ω × MultiWienerSpace (Fin 1)) × MultiWienerSpace (Fin 2) → ℝ)
        (hWH : IsFilteredIndepPreBrownian
          ((ℱ.prod (multiWienerFiltration (Fin 1))).prod (multiWienerFiltration (Fin 2))) WH
          ((P.prod (multiWienerMeasure (Fin 1))).prod (multiWienerMeasure (Fin 2)))),
        IsItoSDDESolution hWH (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0)) φ f H
          (fun t p' ↦ Y t p'.1.1) 2 ∧
        (∀ F y yD s, delayFpeWeakGen f G F y yD s = delayFpeWeakGen f H F y yD s) ∧
        (∀ s : ℝ≥0,
          Measure.map (fun p' ↦ (Y s p'.1.1,
              delayedEval (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0)) φ (fun t p'' ↦ Y t p''.1.1) s p'))
            ((P.prod (multiWienerMeasure (Fin 1))).prod (multiWienerMeasure (Fin 2))) =
          Measure.map (fun ω ↦ (Y s ω,
            delayedEval (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0)) φ Y s ω)) P)) := by
  have hcB : ∀ k : Fin 1, ∀ᵐ ω ∂(multiWienerMeasure (Fin 1)),
      Continuous (fun t ↦ multiWienerCoord k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hGQ : ∀ y yD s, witnessG y yD s * (witnessG y yD s)ᵀ =
      witnessH y yD s * (witnessH y yD s)ᵀ := by
    intro _ _ _; ext i j; fin_cases i; fin_cases j
    simp [witnessG, witnessH, Matrix.mul_apply]; norm_num
  have h_pde_H : ∀ t ∈ Ioo (1 / 2 : ℝ) 2, ∀ y,
      witnessPt t y = delayFpeRhs witnessF witnessH witnessPJoint t y := fun t ht y ↦
    (witness_pde_G t ht y).trans
      (delayFpeRhs_eq_of_mul_transpose_eq witnessF witnessG witnessH witnessPJoint y
        fun y' yD ↦ hGQ y' yD _)
  obtain ⟨WH, hWH, _, hYH, hweak_eq, _, _, hjoint_eq⟩ :=
    delayFokkerPlanck_cov_invariance isFilteredIndepPreBrownian_multiWiener_one hcB
      (fun _ : Fin 1 ↦ (1 / 4 : ℝ≥0)) (fun _ ↦ 0) witnessF witnessG witnessH witnessY 2
      witness_isSol witnessY_continuous continuousOn_const witnessY_zero hGQ measurable_const
  refine ⟨MultiWienerSpace (Fin 1), inferInstance, multiWienerMeasure (Fin 1), inferInstance,
    multiWienerFiltration (Fin 1), fun k ↦ multiWienerCoord k,
    isFilteredIndepPreBrownian_multiWiener_one, fun _ ↦ 0, witnessF, witnessG, witnessH,
    witnessY, Ioo (1 / 2 : ℝ) 2, witnessP, witnessPt, witnessPJoint,
    ⟨fun _ _ ↦ ContinuousMap.const unitInterval 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun ω : MultiWienerSpace (Fin 1) ↦
        (ω 0 0 : C(unitInterval, ℝ)) 0) h)⟩,
    isOpen_Ioo, fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩, ⟨by norm_num, by norm_num⟩,
    fun h0 ↦ by
      have h1 := congrArg (fun g ↦ (g 0 (fun _ ↦ 0) 0).ofLp 0) h0
      simp [witnessF] at h1,
    fun h0 ↦ by
      have h1 := congrArg (fun g ↦ g 0 (fun _ ↦ 0) 0 0 0) h0
      simp [witnessG] at h1,
    fun h0 ↦ by
      have h1 := congrArg (fun g ↦ g 0 (fun _ ↦ 0) 0 0 0) h0
      simp [witnessH] at h1,
    hGQ, hcB, continuousOn_const, witness_isSol,
    fun s hs y ↦ ⟨witnessP_pos hs y, witnessP_continuous hs,
      gaussianPDFReal_diag_hasDerivAt (by linarith [hs.1]) (y.ofLp 0), witness_marginal hs⟩,
    fun s hs y yD ↦ witnessPJoint_pos hs y yD,
    ?_, witness_pde_G, h_pde_H, ⟨WH, hWH, hYH, hweak_eq, hjoint_eq⟩⟩
  have hp_t_val : witnessPt 1 0 = -gaussianPDFReal 1 1 0 := by
    simp only [witnessPt, WithLp.ofLp_zero, Pi.zero_apply, Real.toNNReal_one]
    ring
  have hpos : 0 < gaussianPDFReal 1 1 0 := gaussianPDFReal_pos 1 1 0 one_ne_zero
  linarith

end Witness

end Papers.arxiv_2305_04056

end
