module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v1),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.ArcLengthLimit

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Limiting Subdifferential Inclusion, Heteroclinic Orbits, and Diverging Rescaled Clock

This module completes Proposition 2 (`prop:rescaled_limit`, `Appendix/appendix.tex` §E) and
establishes Lemma 4 (`app:lemma:diverging_time`, `Appendix/appendix.tex` §F) from Scott Pesme and
Nicolas Flammarion, *Saddle-to-Saddle Dynamics in Diagonal Linear Networks* (`arXiv:2304.00488v1`)
under standard Lean axioms:

1. **Limiting dual trajectory and subdifferential inclusion (`limitDual`,
   `RescaledSubseqLimit.limitDual_sub`, `RescaledSubseqLimit.continuous_limitDual`,
   `RescaledSubseqLimit.inRowSpan_limitDual`, `limitDual_mem_subdifferential`)**:
   `-∫₀^τ (deriv tHat s) • ∇L(betaHat s) ds ∈ ∂‖betaHat τ‖₁` and row-span membership for all
   `τ ≥ 0`.
2. **Heteroclinic ODE and strict loss decrease (`hasDerivAt_heteroclinic_of_ne_zero`,
   `antitoneOn_quadLoss_betaHat`)**: classical normalized gradient flow
   `d/dτ betaHat(τ) = -(‖|betaHat τ| ⊙ ∇L(betaHat τ)‖)⁻¹ • (|betaHat τ| ⊙ ∇L(betaHat τ))` and
   `d/dτ tHat(τ) = 0` with strictly negative loss derivative whenever
   `|betaHat τ| ⊙ ∇L(betaHat τ) ≠ 0`, plus global loss monotonicity on `[0, ∞)`.
3. **Diverging rescaled clock and uniform path-length bound (`sub_le_tHat`, `tendsto_tHat_atTop`,
   `integral_norm_deriv_betaHat_le`, `rescaled_limit_props`)**: `τ - C ≤ tHat τ` for all `τ ≥ 0`,
   divergence `tHat τ → +∞` as `τ → +∞`, and `T`-independent path-length bound
   `∫₀^T ‖deriv betaHat s‖ ds ≤ C`.

## Main declarations

* `Papers.arxiv_2304_00488.limitDual`
* `Papers.arxiv_2304_00488.limitDual_mem_subdifferential`
* `Papers.arxiv_2304_00488.hasDerivAt_heteroclinic_of_ne_zero`
* `Papers.arxiv_2304_00488.sub_le_tHat`
* `Papers.arxiv_2304_00488.tendsto_tHat_atTop`
* `Papers.arxiv_2304_00488.rescaled_limit_props`

## Source correspondence

- `Appendix/appendix.tex` §E, Proposition 2 (`prop:rescaled_limit`, `eq:ode_beta_hat`,
  `eq:heterocline`, lines 526–603).
- `Appendix/appendix.tex` §F, Lemma 4 (`app:lemma:diverging_time`, lines 806–818).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Metric Set Topology Real
open scoped BigOperators ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2304_00488

/-! ### 1. Limiting Dual Process and Subdifferential Inclusion -/

private lemma tendsto_sum_univ {ι E : Type*} [Fintype ι] [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {f : ι → ℕ → E} {g : ι → E}
    (h : ∀ i : ι, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i : ι, f i k) atTop (𝓝 (∑ i : ι, g i)) := by
  classical
  have hind : ∀ s : Finset ι, Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (h i).add ih
  exact hind Finset.univ

private lemma intervalIntegral_sum_univ {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i : ι, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i : ι, f i x) volume a b ∧
      ∫ x in a..b, ∑ i : ι, f i x = ∑ i : ι, ∫ x in a..b, f i x := by
  classical
  have hind : ∀ s : Finset ι,
      IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b ∧
        ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [intervalIntegrable_const]
    | @insert i s hi ih =>
      obtain ⟨his, hsum⟩ := ih
      refine ⟨?_, ?_⟩
      · simp only [Finset.sum_insert hi]; exact (hf i).add his
      · simp only [Finset.sum_insert hi]; rw [intervalIntegral.integral_add (hf i) his, hsum]
  exact hind Finset.univ

private lemma intervalIntegrable_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {a b : ℝ} (hφ : IntervalIntegrable φ volume a b) (v : E) :
    IntervalIntegrable (fun s ↦ φ s • v) volume a b := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  exact ⟨L.integrable_comp hφ.1, L.integrable_comp hφ.2⟩

/-- Limiting integrated negative-gradient process
`sHat(τ) = -∫₀^τ (deriv tHat s) • ∇L(betaHat s) ds`. -/
@[expose] def limitDual {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (tHat : ℝ → ℝ) (betaHat : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  -∫ s in (0 : ℝ)..τ, deriv tHat s • quadGrad X y (betaHat s)

/-- Definitional equality for `limitDual`. -/
theorem limitDual_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (tHat : ℝ → ℝ) (betaHat : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    limitDual X y tHat betaHat τ =
      -∫ s in (0 : ℝ)..τ, deriv tHat s • quadGrad X y (betaHat s) := rfl

@[simp] theorem limitDual_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (tHat : ℝ → ℝ) (betaHat : ℝ → EuclideanSpace ℝ (Fin d)) :
    limitDual X y tHat betaHat 0 = 0 := by
  simp [limitDual]

private lemma continuous_quadGrad_lim {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Continuous (quadGrad X y) := by
  have hg : Continuous (gradient (quadLoss X y)) :=
    ((analyticOnNhd_quadLoss X y).contDiff (n := ∞)).continuous_gradient (by simp)
  exact hg.congr fun β ↦ gradient_quadLoss X y β

private lemma euclidean_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  have hsum_j : (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) j =
      ∑ i : Fin d, (v i • EuclideanSpace.single i (1 : ℝ)) j := by
    let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    exact map_sum pj _ Finset.univ
  rw [hsum_j]
  simp [PiLp.single_apply]

private lemma intervalIntegrable_deriv_smul_quadGrad {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : LipschitzWith 1 tHat) (hb : LipschitzWith 1 betaHat) (a c : ℝ) :
    IntervalIntegrable (fun s ↦ deriv tHat s • quadGrad X y (betaHat s)) volume a c := by
  have ht_ac : AbsolutelyContinuousOnInterval tHat a c :=
    (ht.lipschitzOnWith (s := Set.uIcc a c)).absolutelyContinuousOnInterval
  have hdt : IntervalIntegrable (deriv tHat) volume a c :=
    ht_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hcont_g : Continuous (fun s ↦ quadGrad X y (betaHat s)) :=
    (continuous_quadGrad_lim X y).comp hb.continuous
  have hterm : ∀ i : Fin d,
      IntervalIntegrable
        (fun s ↦ (deriv tHat s * quadGrad X y (betaHat s) i) • EuclideanSpace.single i (1 : ℝ))
        volume a c := fun i ↦ by
    have hsc : IntervalIntegrable (fun s ↦ deriv tHat s * quadGrad X y (betaHat s) i)
        volume a c := by
      have hswap : (fun s ↦ deriv tHat s * quadGrad X y (betaHat s) i) =
          fun s ↦ quadGrad X y (betaHat s) i * deriv tHat s := funext fun _ ↦ mul_comm _ _
      rw [hswap]
      exact hdt.continuousOn_mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp hcont_g).continuousOn
    exact intervalIntegrable_smul_const hsc _
  have hfun : (fun s ↦ deriv tHat s • quadGrad X y (betaHat s)) =
      fun s ↦ ∑ i : Fin d,
        (deriv tHat s * quadGrad X y (betaHat s) i) • EuclideanSpace.single i (1 : ℝ) := by
    ext s j
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j)
      (euclidean_eq_sum_single (deriv tHat s • quadGrad X y (betaHat s)))
    simpa [PiLp.smul_apply, smul_eq_mul] using h1
  rw [hfun]
  exact (intervalIntegral_sum_univ hterm).1

/-- Increment formula `limitDual τ₂ - limitDual τ₁ = -∫_{τ₁}^{τ₂} (deriv tHat s) • ∇L(betaHat s)`
for any `RescaledSubseqLimit`. -/
theorem RescaledSubseqLimit.limitDual_sub {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) (τ₁ τ₂ : ℝ) :
    limitDual X y tHat betaHat τ₂ - limitDual X y tHat betaHat τ₁ =
      -∫ s in τ₁..τ₂, deriv tHat s • quadGrad X y (betaHat s) := by
  rw [limitDual_def, limitDual_def]
  have hi1 := intervalIntegrable_deriv_smul_quadGrad X y hlim.lipschitzWith_tHat
    hlim.lipschitzWith_betaHat 0 τ₁
  have hi2 := intervalIntegrable_deriv_smul_quadGrad X y hlim.lipschitzWith_tHat
    hlim.lipschitzWith_betaHat τ₁ τ₂
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [← hadd]
  abel

/-- Global continuity of `limitDual X y tHat betaHat` on `ℝ` for any `RescaledSubseqLimit`. -/
theorem RescaledSubseqLimit.continuous_limitDual {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) :
    Continuous (limitDual X y tHat betaHat) := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : Set ℝ := Set.Icc (τ₀ - 1) (τ₀ + 1)
  have hcont_g : ContinuousOn (fun s ↦ quadGrad X y (betaHat s)) K :=
    ((continuous_quadGrad_lim X y).comp hlim.lipschitzWith_betaHat.continuous).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_g
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM τ₀ ⟨by linarith, by linarith⟩)
  let δ : ℝ := min 1 (ε / (M + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun {τ} hτ ↦ ?_⟩
  rw [dist_eq_norm, hlim.limitDual_sub τ₀ τ, norm_neg]
  have hdiff_lt : |τ - τ₀| < δ := by simpa [Real.dist_eq] using hτ
  have hnorm_int : ‖∫ s in τ₀..τ, deriv tHat s • quadGrad X y (betaHat s)‖ ≤ M * |τ - τ₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hsK : s ∈ K := by
      rw [Set.uIoc_eq_union] at hs
      rcases hs with hs1 | hs2
      · exact ⟨by linarith [hs1.1, (abs_lt.1 hdiff_lt).1, min_le_left 1 (ε / (M + 1))],
          by linarith [hs1.2, (abs_lt.1 hdiff_lt).2, min_le_left 1 (ε / (M + 1))]⟩
      · exact ⟨by linarith [hs2.1, (abs_lt.1 hdiff_lt).1, min_le_left 1 (ε / (M + 1))],
          by linarith [hs2.2, (abs_lt.1 hdiff_lt).2, min_le_left 1 (ε / (M + 1))]⟩
    rw [norm_smul]
    have hd1 : ‖deriv tHat s‖ ≤ 1 := norm_deriv_le_of_lipschitz (x₀ := s) hlim.lipschitzWith_tHat
    calc ‖deriv tHat s‖ * ‖quadGrad X y (betaHat s)‖
        ≤ 1 * M := mul_le_mul hd1 (hM s hsK) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hδ_le : δ ≤ ε / (M + 1) := min_le_right 1 _
  have hmul : (M + 1) * |τ - τ₀| < ε :=
    (lt_div_iff₀' (by positivity : 0 < M + 1)).1 (hdiff_lt.trans_le hδ_le)
  nlinarith [abs_nonneg (τ - τ₀)]

/-- Row-span membership `inRowSpan X (limitDual X y tHat betaHat τ)` for every `τ : ℝ`. -/
theorem RescaledSubseqLimit.inRowSpan_limitDual {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) (τ : ℝ) :
    inRowSpan X (limitDual X y tHat betaHat τ) := by
  have hdt : IntervalIntegrable (deriv tHat) volume 0 τ :=
    ((hlim.lipschitzWith_tHat.lipschitzOnWith (s := Set.uIcc 0 τ)).absolutelyContinuousOnInterval
      ).intervalIntegrable_deriv_of_finiteDimensional
  let r : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦
    -(n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..τ, deriv tHat s * (⟪betaHat s, matrixRow X i⟫_ℝ - y i)
  refine ⟨r, fun j ↦ ?_⟩
  let proj_j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hi_vec := intervalIntegrable_deriv_smul_quadGrad X y hlim.lipschitzWith_tHat
    hlim.lipschitzWith_betaHat 0 τ
  have hproj_eq : (limitDual X y tHat betaHat τ) j =
      -∫ s in (0 : ℝ)..τ, deriv tHat s * quadGrad X y (betaHat s) j := by
    rw [limitDual_def, PiLp.neg_apply]
    congr 1
    exact (proj_j.intervalIntegral_comp_comm hi_vec).symm.trans (by simp [proj_j])
  rw [hproj_eq]
  have hres_cont : ∀ i : Fin n, Continuous (fun s ↦ ⟪betaHat s, matrixRow X i⟫_ℝ - y i) :=
    fun i ↦ (hlim.lipschitzWith_betaHat.continuous.inner continuous_const).sub continuous_const
  have hterm_int : ∀ i : Fin n,
      IntervalIntegrable
        (fun s ↦ deriv tHat s * ((⟪betaHat s, matrixRow X i⟫_ℝ - y i) * X i j)) volume 0 τ :=
    fun i ↦ by
      have hswap : (fun s ↦ deriv tHat s * ((⟪betaHat s, matrixRow X i⟫_ℝ - y i) * X i j)) =
          fun s ↦ ((⟪betaHat s, matrixRow X i⟫_ℝ - y i) * X i j) * deriv tHat s :=
        funext fun _ ↦ mul_comm _ _
      rw [hswap]
      exact hdt.continuousOn_mul ((hres_cont i).mul continuous_const).continuousOn
  have hfun_eq : (fun s ↦ deriv tHat s * quadGrad X y (betaHat s) j) =
      fun s ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        deriv tHat s * ((⟪betaHat s, matrixRow X i⟫_ℝ - y i) * X i j) := by
    ext s
    rw [quadGrad_apply, ← mul_assoc, mul_comm (deriv tHat s) (n : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun_eq, intervalIntegral.integral_const_mul,
    (intervalIntegral_sum_univ hterm_int).2, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpull : ∫ s in (0 : ℝ)..τ, deriv tHat s * ((⟪betaHat s, matrixRow X i⟫_ℝ - y i) * X i j) =
      (∫ s in (0 : ℝ)..τ, deriv tHat s * (⟪betaHat s, matrixRow X i⟫_ℝ - y i)) * X i j := by
    have hassoc : (fun s ↦ deriv tHat s * ((⟪betaHat s, matrixRow X i⟫_ℝ - y i) * X i j)) =
        fun s ↦ (deriv tHat s * (⟪betaHat s, matrixRow X i⟫_ℝ - y i)) * X i j :=
      funext fun _ ↦ (mul_assoc _ _ _).symm
    rw [hassoc, intervalIntegral.integral_mul_const]
  rw [hpull]
  simp only [r, RCLike.inner_apply, conj_trivial, matrixCol_apply]
  ring

/-- Convergence of `gradRescaledHypEntropy d (α (φ k)) (slowBeta X y (α (φ k)) τ)` to
`limitDual X y tHat betaHat τ` for every `τ ≥ 0`. -/
theorem tendsto_gradRescaledHypEntropy_slowBeta_limitDual {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun k ↦ gradRescaledHypEntropy d (α (φ k)) (slowBeta X y (α (φ k)) τ))
      atTop (𝓝 (limitDual X y tHat betaHat τ)) := by
  have hint_conv : Tendsto
      (fun k ↦ ∫ s in (0 : ℝ)..τ,
        deriv (slowTime X y (α (φ k))) s • quadGrad X y (slowBeta X y (α (φ k)) s))
      atTop (𝓝 (∫ s in (0 : ℝ)..τ, deriv tHat s • quadGrad X y (betaHat s))) := by
    have hdiff_one : Tendsto
        (fun k ↦ ∫ s in (0 : ℝ)..τ,
          (deriv (slowTime X y (α (φ k))) s • quadGrad X y (slowBeta X y (α (φ k)) s) -
            deriv (slowTime X y (α (φ k))) s • quadGrad X y (betaHat s)))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hcont_unif : TendstoUniformlyOn
          (fun k s ↦ quadGrad X y (slowBeta X y (α (φ k)) s))
          (fun s ↦ quadGrad X y (betaHat s)) atTop (Set.Icc 0 τ) := by
        let K_set : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (τ + 1)
        have huc : UniformContinuousOn (quadGrad X y) K_set :=
          (isCompact_closedBall 0 (τ + 1)).uniformContinuousOn_of_continuous
            (continuous_quadGrad_lim X y).continuousOn
        rw [Metric.tendstoUniformlyOn_iff]
        intro η hη
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
        filter_upwards [hlim.eventually_alpha_mem_Ioo_one,
          (Metric.tendstoUniformlyOn_iff.1 (hlim.tendstoUniformlyOn_betaHat τ hτ)) δ hδ_pos]
          with k hk_α hk_b s hs
        have hb1_mem : slowBeta X y (α (φ k)) s ∈ K_set := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hd := (lipschitzWith_iff_dist_le_mul.1 (lipschitzWith_slowBeta X y hk_α)) s 0
          rw [slowBeta_zero, NNReal.coe_one, one_mul, dist_zero_right, Real.dist_eq, sub_zero,
            abs_of_nonneg hs.1] at hd
          linarith [hs.2]
        have hb2_mem : betaHat s ∈ K_set := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hd := (lipschitzWith_iff_dist_le_mul.1 hlim.lipschitzWith_betaHat) s 0
          rw [hlim.betaHat_zero, NNReal.coe_one, one_mul, dist_zero_right, Real.dist_eq, sub_zero,
            abs_of_nonneg hs.1] at hd
          linarith [hs.2]
        exact hδ _ hb2_mem _ hb1_mem (hk_b s hs)
      let η : ℝ := ε / (τ + 1)
      have hη_pos : 0 < η := div_pos hε (by positivity)
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hlim.eventually_alpha_mem_Ioo_one
      obtain ⟨K₂, hK₂⟩ := eventually_atTop.1
        ((Metric.tendstoUniformlyOn_iff.1 hcont_unif) η hη_pos)
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      rw [dist_zero_right]
      have hk_α := hK₁ k ((le_max_left K₁ K₂).trans hk)
      have hk_u := hK₂ k ((le_max_right K₁ K₂).trans hk)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := η)
        (a := 0) (b := τ)
        (f := fun s ↦ deriv (slowTime X y (α (φ k))) s • quadGrad X y (slowBeta X y (α (φ k)) s) -
          deriv (slowTime X y (α (φ k))) s • quadGrad X y (betaHat s))
        fun s hs ↦ by
          rw [Set.uIoc_of_le hτ] at hs
          rw [← smul_sub, norm_smul]
          have hd1 : ‖deriv (slowTime X y (α (φ k))) s‖ ≤ 1 :=
            norm_deriv_le_of_lipschitz (x₀ := s) (lipschitzWith_slowTime X y hk_α)
          have hgs : ‖quadGrad X y (slowBeta X y (α (φ k)) s) - quadGrad X y (betaHat s)‖ ≤ η := by
            have hle_u := (hk_u s (Set.Ioc_subset_Icc_self hs)).le
            rwa [dist_eq_norm, norm_sub_rev] at hle_u
          calc ‖deriv (slowTime X y (α (φ k))) s‖ *
                ‖quadGrad X y (slowBeta X y (α (φ k)) s) - quadGrad X y (betaHat s)‖
              ≤ 1 * η := mul_le_mul hd1 hgs (norm_nonneg _) zero_le_one
            _ = η := one_mul η
      rw [sub_zero, abs_of_nonneg hτ] at hle
      have hmul : η * τ < ε := by
        dsimp [η]
        have hpos : 0 < τ + 1 := by positivity
        calc ε / (τ + 1) * τ = ε * τ / (τ + 1) := by ring
          _ < ε * (τ + 1) / (τ + 1) := by gcongr; linarith
          _ = ε := by field_simp [hpos.ne']
      exact hle.trans_lt hmul
    have hweak_two : Tendsto
        (fun k ↦ ∫ s in (0 : ℝ)..τ,
          deriv (slowTime X y (α (φ k))) s • quadGrad X y (betaHat s))
        atTop (𝓝 (∫ s in (0 : ℝ)..τ, deriv tHat s • quadGrad X y (betaHat s))) := by
      have hcoord_eq : ∀ (g : ℝ → ℝ), LipschitzWith 1 g →
          (∫ s in (0 : ℝ)..τ, deriv g s • quadGrad X y (betaHat s)) =
            ∑ i : Fin d,
              (∫ s in (0 : ℝ)..τ, deriv g s * quadGrad X y (betaHat s) i) •
                EuclideanSpace.single i (1 : ℝ) := by
        intro g hg
        have hdg : IntervalIntegrable (deriv g) volume 0 τ :=
          ((hg.lipschitzOnWith (s := Set.uIcc 0 τ)).absolutelyContinuousOnInterval
            ).intervalIntegrable_deriv_of_finiteDimensional
        have hcont_b := (continuous_quadGrad_lim X y).comp hlim.lipschitzWith_betaHat.continuous
        have hsc : ∀ i : Fin d,
            IntervalIntegrable (fun s ↦ deriv g s * quadGrad X y (betaHat s) i) volume 0 τ :=
          fun i ↦ by
            have hswap : (fun s ↦ deriv g s * quadGrad X y (betaHat s) i) =
                fun s ↦ quadGrad X y (betaHat s) i * deriv g s := funext fun _ ↦ mul_comm _ _
            rw [hswap]
            exact hdg.continuousOn_mul
              ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp hcont_b).continuousOn
        have hterm : ∀ i : Fin d,
            IntervalIntegrable
              (fun s ↦ (deriv g s * quadGrad X y (betaHat s) i) • EuclideanSpace.single i (1 : ℝ))
              volume 0 τ :=
          fun i ↦ intervalIntegrable_smul_const (hsc i) _
        have hvec_decomp : (fun s ↦ deriv g s • quadGrad X y (betaHat s)) =
            fun s ↦ ∑ i : Fin d,
              (deriv g s * quadGrad X y (betaHat s) i) • EuclideanSpace.single i (1 : ℝ) := by
          ext s j
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j)
            (euclidean_eq_sum_single (deriv g s • quadGrad X y (betaHat s)))
          simpa [PiLp.smul_apply, smul_eq_mul] using h1
        rw [hvec_decomp, (intervalIntegral_sum_univ hterm).2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        let Li : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))
        exact (Li.intervalIntegral_comp_comm (hsc i)).trans rfl
      have hsum_tend : Tendsto
          (fun k ↦ ∑ i : Fin d,
            (∫ s in (0 : ℝ)..τ,
              deriv (slowTime X y (α (φ k))) s * quadGrad X y (betaHat s) i) •
              EuclideanSpace.single i (1 : ℝ))
          atTop
          (𝓝 (∑ i : Fin d,
            (∫ s in (0 : ℝ)..τ, deriv tHat s * quadGrad X y (betaHat s) i) •
              EuclideanSpace.single i (1 : ℝ))) := by
        refine tendsto_sum_univ fun i ↦ ?_
        have hcont_i : ContinuousOn (fun s ↦ quadGrad X y (betaHat s) i) (Set.Icc 0 τ) :=
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp
            ((continuous_quadGrad_lim X y).comp hlim.lipschitzWith_betaHat.continuous)).continuousOn
        exact (tendsto_integral_deriv_slowTime_mul hlim hτ hcont_i.integrableOn_Icc).smul_const _
      rw [← hcoord_eq tHat hlim.lipschitzWith_tHat] at hsum_tend
      refine hsum_tend.congr' ?_
      filter_upwards [hlim.eventually_alpha_mem_Ioo_one] with k hk
      exact (hcoord_eq (slowTime X y (α (φ k))) (lipschitzWith_slowTime X y hk)).symm
    have hadd := hdiff_one.add hweak_two
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [hlim.eventually_alpha_mem_Ioo_one] with k hk
    have hi_k := intervalIntegrable_deriv_smul_quadGrad X y (lipschitzWith_slowTime X y hk)
      (lipschitzWith_slowBeta X y hk) 0 τ
    have hi_b := intervalIntegrable_deriv_smul_quadGrad X y (lipschitzWith_slowTime X y hk)
      hlim.lipschitzWith_betaHat 0 τ
    rw [← intervalIntegral.integral_add (hi_k.sub hi_b) hi_b]
    exact intervalIntegral.integral_congr fun s _ ↦ sub_add_cancel _ _
  rw [limitDual_def]
  refine hint_conv.neg.congr' ?_
  filter_upwards [hlim.eventually_alpha_mem_Ioo_one] with k hk
  exact (gradRescaledHypEntropy_slowBeta_eq_neg_integral X y hk hτ).symm

/-- Limiting subdifferential inclusion: for every `τ ≥ 0`,
`limitDual X y tHat betaHat τ ∈ ∂‖betaHat τ‖₁`. -/
theorem limitDual_mem_subdifferential {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) {τ : ℝ} (hτ : 0 ≤ τ) :
    limitDual X y tHat betaHat τ ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) (betaHat τ) :=
  (tendsto_gradRescaledHypEntropy_subdifferential hlim.tendsto_alpha_subseq
    (hlim.tendsto_betaHat_at τ)
    (tendsto_gradRescaledHypEntropy_slowBeta_limitDual hlim hτ)).2.2.2.2

/-! ### 2. Classical Heteroclinic Orbits and Loss Monotonicity -/

private lemma continuous_hadamard_vecAbs_quadGrad {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun β : EuclideanSpace ℝ (Fin d) ↦ hadamard (vecAbs β) (quadGrad X y β)) := by
  have hg := continuous_quadGrad_lim X y
  have hcoord : ∀ i : Fin d,
      Continuous (fun β : EuclideanSpace ℝ (Fin d) ↦ |β i| * quadGrad X y β i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).abs.mul
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp hg)
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi hcoord)

/-- Classical heteroclinic ODE and strict loss decrease: whenever
`hadamard (vecAbs (betaHat τ)) (quadGrad X y (betaHat τ)) ≠ 0`, `τ > 0`, `betaHat` is classically
differentiable at `τ` with unit-norm velocity
`-(‖|betaHat τ| ⊙ ∇L(betaHat τ)‖)⁻¹ • (|betaHat τ| ⊙ ∇L(betaHat τ))`, `tHat` has derivative `0`
at `τ`, and `s ↦ quadLoss X y (betaHat s)` has a strictly negative derivative at `τ`. -/
theorem hasDerivAt_heteroclinic_of_ne_zero {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) {τ : ℝ}
    (hne : hadamard (vecAbs (betaHat τ)) (quadGrad X y (betaHat τ)) ≠ 0) :
    let r := hadamard (vecAbs (betaHat τ)) (quadGrad X y (betaHat τ))
    0 < τ ∧
      HasDerivAt betaHat (-‖r‖⁻¹ • r) τ ∧
      HasDerivAt tHat 0 τ ∧
      HasDerivAt (fun s ↦ quadLoss X y (betaHat s))
        (-‖r‖⁻¹ * ∑ i : Fin d, |betaHat τ i| * (quadGrad X y (betaHat τ) i) ^ 2) τ ∧
      -‖r‖⁻¹ * ∑ i : Fin d, |betaHat τ i| * (quadGrad X y (betaHat τ) i) ^ 2 < 0 := by
  intro r
  have hτ_pos : 0 < τ := by
    by_contra! hτ_np
    have hb0 : betaHat τ = 0 := hlim.betaHat_nonpos τ hτ_np
    apply hne
    ext i
    simp [hb0, hadamard_apply, vecAbs_apply]
  let R_fn : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ hadamard (vecAbs (betaHat s)) (quadGrad X y (betaHat s))
  have hR_cont : Continuous R_fn :=
    (continuous_hadamard_vecAbs_quadGrad X y).comp hlim.lipschitzWith_betaHat.continuous
  let c₀ : ℝ := ‖R_fn τ‖ / 2
  have hc₀_pos : 0 < c₀ := half_pos (norm_pos_iff.2 hne)
  have hev_c₀ : ∀ᶠ s in 𝓝 τ, c₀ < ‖R_fn s‖ :=
    hR_cont.norm.continuousAt.eventually (Ioi_mem_nhds (half_lt_self (norm_pos_iff.2 hne)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.1 hev_c₀
  let δ : ℝ := min (δ₁ / 2) (τ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hτ_pos)
  let a : ℝ := τ - δ
  let b : ℝ := τ + δ
  have ha_pos : 0 < a := by
    dsimp [a, δ]; linarith [min_le_right (δ₁ / 2) (τ / 2)]
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hτ_ioo : τ ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hR_ge : ∀ s ∈ Set.Icc a b, c₀ ≤ ‖R_fn s‖ := fun s hs ↦ by
    have hball : s ∈ Metric.ball τ δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hd1 : δ ≤ δ₁ / 2 := min_le_left _ _
      exact ⟨by dsimp [a] at hs; linarith [hs.1], by dsimp [b] at hs; linarith [hs.2]⟩
    exact (hδ₁ hball).le
  let Rk : ℕ → ℝ → EuclideanSpace ℝ (Fin d) := fun k s ↦
    hadamard (WithLp.toLp 2 fun i : Fin d ↦ √(slowBeta X y (α (φ k)) s i ^ 2 + α (φ k) ^ 4))
      (quadGrad X y (slowBeta X y (α (φ k)) s))
  have hRk_unif : TendstoUniformlyOn Rk R_fn atTop (Set.Icc a b) := by
    have hsub_0b : Set.Icc a b ⊆ Set.Icc 0 b := Set.Icc_subset_Icc ha_pos.le le_rfl
    have hunif_b : TendstoUniformlyOn (fun k s ↦ slowBeta X y (α (φ k)) s) betaHat
        atTop (Set.Icc a b) :=
      (hlim.tendstoUniformlyOn_betaHat b (ha_pos.le.trans hab)).mono hsub_0b
    have hα_zero : Tendsto (fun k ↦ α (φ k)) atTop (𝓝 0) :=
      (tendsto_nhdsWithin_iff.1 hlim.tendsto_alpha_subseq).1
    have hα2_zero : Tendsto (fun k ↦ α (φ k) ^ 2) atTop (𝓝 0) := by
      simpa using hα_zero.pow 2
    obtain ⟨M_b, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hlim.lipschitzWith_betaHat.continuous.continuousOn : ContinuousOn betaHat (Set.Icc a b))
    obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((continuous_quadGrad_lim X y).comp
        hlim.lipschitzWith_betaHat.continuous).continuousOn :
        ContinuousOn (fun s ↦ quadGrad X y (betaHat s)) (Set.Icc a b))
    have huc_g : UniformContinuousOn (quadGrad X y) (Metric.closedBall 0 (b + 1)) :=
      (isCompact_closedBall 0 (b + 1)).uniformContinuousOn_of_continuous
        (continuous_quadGrad_lim X y).continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let K_const : ℝ := 2 * |M_g| + |M_b| + 3
    have hK_pos : 0 < K_const := by dsimp [K_const]; positivity
    let η : ℝ := min 1 (ε / (2 * ((d : ℝ) + 1) * K_const))
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
    have hη_le1 : η ≤ 1 := min_le_left 1 _
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.1 huc_g η hη_pos
    filter_upwards [hlim.eventually_alpha_mem_Ioo_one,
      (Metric.tendstoUniformlyOn_iff.1 hunif_b) (min η ρ) (lt_min hη_pos hρ_pos),
      hα2_zero.eventually (Iio_mem_nhds hη_pos)]
      with k hk_α hk_b hk_α2 s hs
    rw [dist_eq_norm]
    have hsb_mem : slowBeta X y (α (φ k)) s ∈ Metric.closedBall 0 (b + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hd := (lipschitzWith_iff_dist_le_mul.1 (lipschitzWith_slowBeta X y hk_α)) s 0
      rw [slowBeta_zero, NNReal.coe_one, one_mul, dist_zero_right, Real.dist_eq, sub_zero,
        abs_of_nonneg (ha_pos.le.trans hs.1)] at hd
      linarith [hs.2]
    have hbh_mem : betaHat s ∈ Metric.closedBall 0 (b + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hd := (lipschitzWith_iff_dist_le_mul.1 hlim.lipschitzWith_betaHat) s 0
      rw [hlim.betaHat_zero, NNReal.coe_one, one_mul, dist_zero_right, Real.dist_eq, sub_zero,
        abs_of_nonneg (ha_pos.le.trans hs.1)] at hd
      linarith [hs.2]
    have hbs_lt := hk_b s hs
    have hbs_η : ‖slowBeta X y (α (φ k)) s - betaHat s‖ < η := by
      have h1 : ‖slowBeta X y (α (φ k)) s - betaHat s‖ < min η ρ := by
        simpa [dist_eq_norm, norm_sub_rev] using hbs_lt
      exact h1.trans_le (min_le_left η ρ)
    have hbs_ρ : dist (betaHat s) (slowBeta X y (α (φ k)) s) < ρ :=
      hbs_lt.trans_le (min_le_right η ρ)
    have hgs_η : ‖quadGrad X y (slowBeta X y (α (φ k)) s) - quadGrad X y (betaHat s)‖ < η := by
      simpa [dist_eq_norm, norm_sub_rev] using hρ _ hbh_mem _ hsb_mem hbs_ρ
    have hcoord_le : ∀ i : Fin d, |(R_fn s - Rk k s) i| ≤ K_const * η := by
      intro i
      set x := betaHat s i
      set xk := slowBeta X y (α (φ k)) s i
      set g := quadGrad X y (betaHat s) i
      set gk := quadGrad X y (slowBeta X y (α (φ k)) s) i
      set sk := √(xk ^ 2 + α (φ k) ^ 4)
      change |(|x| * g) - (sk * gk)| ≤ K_const * η
      have hxk_diff : |xk - x| ≤ η := by
        have hle_n : |xk - x| ≤ ‖slowBeta X y (α (φ k)) s - betaHat s‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le
            (slowBeta X y (α (φ k)) s - betaHat s) i
        exact hle_n.trans hbs_η.le
      have hgk_diff : |gk - g| ≤ η := by
        have hle_n : |gk - g| ≤
            ‖quadGrad X y (slowBeta X y (α (φ k)) s) - quadGrad X y (betaHat s)‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le
            (quadGrad X y (slowBeta X y (α (φ k)) s) - quadGrad X y (betaHat s)) i
        exact hle_n.trans hgs_η.le
      have hsk_diff : |sk - (|x|)| ≤ 2 * η := by
        have hge : |xk| ≤ sk := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg xk, show 0 ≤ α (φ k) ^ 4 by positivity])
        have hle : sk ≤ |xk| + α (φ k) ^ 2 := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ |xk| + α (φ k) ^ 2)]
          exact Real.sqrt_le_sqrt (by
            have := sq_abs xk
            nlinarith [abs_nonneg xk, sq_nonneg (α (φ k)),
              show α (φ k) ^ 4 = (α (φ k) ^ 2) ^ 2 by ring])
        have h1 : |sk - (|xk|)| ≤ α (φ k) ^ 2 := by
          rw [abs_of_nonneg (sub_nonneg.2 hge)]; linarith
        have h2 : |(|xk| - (|x|))| ≤ η := (abs_abs_sub_abs_le_abs_sub xk x).trans hxk_diff
        have hα2_η : α (φ k) ^ 2 ≤ η := hk_α2.le
        linarith [abs_sub_le sk |xk| |x|]
      have hxg : |x| ≤ |M_b| := by
        have hle_n : |x| ≤ ‖betaHat s‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (betaHat s) i
        exact hle_n.trans ((hMb s hs).trans (le_abs_self M_b))
      have hgg : |g| ≤ |M_g| := by
        have hle_n : |g| ≤ ‖quadGrad X y (betaHat s)‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (quadGrad X y (betaHat s)) i
        exact hle_n.trans ((hMg s hs).trans (le_abs_self M_g))
      have hsk_bd : sk ≤ |M_b| + 2 := by
        have h1 : sk - |x| ≤ 2 * η := (le_abs_self _).trans hsk_diff
        linarith
      have hsk_nn : 0 ≤ sk := Real.sqrt_nonneg _
      have hdecomp : |x| * g - sk * gk = (|x| - sk) * g + sk * (g - gk) := by ring
      rw [hdecomp]
      calc |(|x| - sk) * g + sk * (g - gk)|
          ≤ |(|x| - sk) * g| + |sk * (g - gk)| := abs_add_le _ _
        _ = |sk - (|x|)| * |g| + sk * |gk - g| := by
            rw [abs_mul, abs_mul, abs_sub_comm, abs_of_nonneg hsk_nn, abs_sub_comm g gk]
        _ ≤ (2 * η) * |M_g| + (|M_b| + 2) * η :=
            add_le_add (mul_le_mul hsk_diff hgg (abs_nonneg _) (by positivity))
              (mul_le_mul hsk_bd hgk_diff (abs_nonneg _) (by positivity))
        _ ≤ K_const * η := by dsimp [K_const]; nlinarith
    have hnorm_sq : ‖R_fn s - Rk k s‖ ^ 2 ≤ (d : ℝ) * (K_const * η) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin d, ((R_fn s - Rk k s) i) ^ 2
          ≤ ∑ _ : Fin d, (K_const * η) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs ((R_fn s - Rk k s) i)]
              exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hcoord_le i)
        _ = (d : ℝ) * (K_const * η) ^ 2 := by simp
    have hnorm_le : ‖R_fn s - Rk k s‖ ≤ ((d : ℝ) + 1) * K_const * η := by
      have hd_le : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
      have hsq2 : ‖R_fn s - Rk k s‖ ^ 2 ≤ (((d : ℝ) + 1) * K_const * η) ^ 2 :=
        hnorm_sq.trans (by
          calc (d : ℝ) * (K_const * η) ^ 2
              ≤ ((d : ℝ) + 1) ^ 2 * (K_const * η) ^ 2 :=
                mul_le_mul_of_nonneg_right hd_le (sq_nonneg _)
            _ = (((d : ℝ) + 1) * K_const * η) ^ 2 := by ring)
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq2
    have hη_bound : η ≤ ε / (2 * ((d : ℝ) + 1) * K_const) := min_le_right 1 _
    have hprod_le : ((d : ℝ) + 1) * K_const * η ≤ ε / 2 := by
      have hm := mul_le_mul_of_nonneg_left hη_bound
        (by positivity : 0 ≤ ((d : ℝ) + 1) * K_const)
      refine hm.trans_eq ?_
      field_simp [(by positivity : ((d : ℝ) + 1) ≠ 0), hK_pos.ne']
    exact hnorm_le.trans_lt (by linarith)
  let V : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ -‖R_fn s‖⁻¹ • R_fn s
  have hV_cont : ContinuousOn V (Set.Icc a b) := by
    have hinv : ContinuousOn (fun s ↦ ‖R_fn s‖⁻¹) (Set.Icc a b) :=
      ContinuousOn.inv₀ hR_cont.norm.continuousOn fun s hs ↦
        (hc₀_pos.trans_le (hR_ge s hs)).ne'
    exact hinv.neg.smul hR_cont.continuousOn
  let Vk : ℕ → ℝ → EuclideanSpace ℝ (Fin d) := fun k s ↦
    -((2 * Real.log (1 / α (φ k)))⁻¹ + ‖Rk k s‖)⁻¹ • Rk k s
  have hVk_unif : TendstoUniformlyOn Vk V atTop (Set.Icc a b) := by
    obtain ⟨M_R, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hR_cont.continuousOn : ContinuousOn R_fn (Set.Icc a b))
    have hMR_nn : 0 ≤ M_R := (norm_nonneg _).trans (hMR τ (Set.Ioo_subset_Icc_self hτ_ioo))
    have hinv2L : Tendsto (fun k ↦ (2 * Real.log (1 / α (φ k)))⁻¹) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k ↦ 1 / α (φ k)) atTop atTop :=
        (tendsto_inv_nhdsGT_zero.comp hlim.tendsto_alpha_subseq).congr fun k ↦ (one_div _).symm
      exact tendsto_inv_atTop_zero.comp
        (Tendsto.const_mul_atTop zero_lt_two (Real.tendsto_log_atTop.comp hinv))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let C_lip : ℝ := (c₀ / 2)⁻¹ + 2 * (M_R + 1) / (c₀ / 2 * c₀)
    have hClip_pos : 0 < C_lip := by dsimp [C_lip]; positivity
    let η : ℝ := min (c₀ / 2) (ε / (2 * C_lip))
    have hη_pos : 0 < η := lt_min (half_pos hc₀_pos) (div_pos hε (by positivity))
    filter_upwards [hlim.eventually_alpha_mem_Ioo_one,
      (Metric.tendstoUniformlyOn_iff.1 hRk_unif) η hη_pos,
      hinv2L.eventually (Iio_mem_nhds
        (div_pos hε (by positivity : 0 < 4 * (M_R + 1) / (c₀ / 2 * c₀))))]
      with k hk_α hk_R hk_L s hs
    rw [dist_eq_norm]
    set invL := (2 * Real.log (1 / α (φ k)))⁻¹
    have hinvL_pos : 0 < invL :=
      inv_pos.2 (mul_pos zero_lt_two (Real.log_pos (one_lt_one_div hk_α.1 hk_α.2)))
    have hdiff_R : ‖Rk k s - R_fn s‖ < η := by
      simpa [dist_eq_norm, norm_sub_rev] using hk_R s hs
    have hR0_ge : c₀ ≤ ‖R_fn s‖ := hR_ge s hs
    have hRk_ge : c₀ / 2 ≤ ‖Rk k s‖ := by
      have h1 : ‖R_fn s‖ - ‖Rk k s‖ ≤ ‖Rk k s - R_fn s‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have hη_c : η ≤ c₀ / 2 := min_le_left _ _
      linarith
    set dk := invL + ‖Rk k s‖
    set d0 := ‖R_fn s‖
    have hdk_ge : c₀ / 2 ≤ dk := by dsimp [dk]; linarith
    have hdk_pos : 0 < dk := (half_pos hc₀_pos).trans_le hdk_ge
    have hd0_pos : 0 < d0 := hc₀_pos.trans_le hR0_ge
    have hdecomp : V s - Vk k s =
        dk⁻¹ • (Rk k s - R_fn s) + (dk⁻¹ - d0⁻¹) • R_fn s := by
      dsimp [V, Vk, dk, d0]
      rw [neg_smul, neg_smul, sub_neg_eq_add, smul_sub, sub_smul]
      abel
    rw [hdecomp]
    have hinv_diff : |dk⁻¹ - d0⁻¹| ≤ (invL + η) / (c₀ / 2 * c₀) := by
      have heq_inv : dk⁻¹ - d0⁻¹ = (d0 - dk) / (dk * d0) := by
        field_simp [hdk_pos.ne', hd0_pos.ne']
      rw [heq_inv, abs_div, abs_of_pos (mul_pos hdk_pos hd0_pos)]
      have hnum : |d0 - dk| ≤ invL + η := by
        dsimp [dk, d0]
        have hnr : |‖R_fn s‖ - ‖Rk k s‖| ≤ ‖Rk k s - R_fn s‖ := by
          rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
        linarith [abs_sub_le ‖R_fn s‖ ‖Rk k s‖ (invL + ‖Rk k s‖),
          show |‖Rk k s‖ - (invL + ‖Rk k s‖)| = invL by
            rw [show ‖Rk k s‖ - (invL + ‖Rk k s‖) = -invL by ring, abs_neg,
              abs_of_pos hinvL_pos]]
      have hden_ge : c₀ / 2 * c₀ ≤ dk * d0 :=
        mul_le_mul hdk_ge hR0_ge hc₀_pos.le hdk_pos.le
      exact (div_le_div_of_nonneg_right hnum (mul_pos hdk_pos hd0_pos).le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
    have hterm1 : ‖dk⁻¹ • (Rk k s - R_fn s)‖ ≤ (c₀ / 2)⁻¹ * η := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hdk_pos.le)]
      exact mul_le_mul (inv_anti₀ (half_pos hc₀_pos) hdk_ge) hdiff_R.le (norm_nonneg _)
        (inv_nonneg.2 (half_pos hc₀_pos).le)
    have hterm2 : ‖(dk⁻¹ - d0⁻¹) • R_fn s‖ ≤ ((invL + η) / (c₀ / 2 * c₀)) * (M_R + 1) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hinv_diff ((hMR s hs).trans (by linarith)) (norm_nonneg _)
        (by positivity)
    have hη_le : C_lip * η ≤ ε / 2 := by
      have hm := mul_le_mul_of_nonneg_left (min_le_right (c₀ / 2) (ε / (2 * C_lip))) hClip_pos.le
      refine hm.trans_eq ?_
      field_simp [hClip_pos.ne']
    have hinvL_lt : invL < ε / (4 * (M_R + 1) / (c₀ / 2 * c₀)) := hk_L
    have hL_term : invL / (c₀ / 2 * c₀) * (M_R + 1) < ε / 4 := by
      have hm := mul_lt_mul_of_pos_right hinvL_lt
        (by positivity : 0 < (M_R + 1) / (c₀ / 2 * c₀))
      refine (le_of_eq (by ring)).trans_lt (hm.trans_eq ?_)
      have hc_ne : c₀ / 2 * c₀ ≠ 0 := (mul_pos (half_pos hc₀_pos) hc₀_pos).ne'
      have hM_ne : M_R + 1 ≠ 0 := by positivity
      field_simp [hc_ne, hM_ne]
    calc ‖dk⁻¹ • (Rk k s - R_fn s) + (dk⁻¹ - d0⁻¹) • R_fn s‖
        ≤ ‖dk⁻¹ • (Rk k s - R_fn s)‖ + ‖(dk⁻¹ - d0⁻¹) • R_fn s‖ := norm_add_le _ _
      _ ≤ (c₀ / 2)⁻¹ * η + ((invL + η) / (c₀ / 2 * c₀)) * (M_R + 1) :=
          add_le_add hterm1 hterm2
      _ = ((c₀ / 2)⁻¹ + (M_R + 1) / (c₀ / 2 * c₀)) * η +
            invL / (c₀ / 2 * c₀) * (M_R + 1) := by ring
      _ ≤ C_lip * η + invL / (c₀ / 2 * c₀) * (M_R + 1) := by
          gcongr
          dsimp [C_lip]
          have hq_nn : 0 ≤ (M_R + 1) / (c₀ / 2 * c₀) := by positivity
          have h2q : 2 * (M_R + 1) / (c₀ / 2 * c₀) = 2 * ((M_R + 1) / (c₀ / 2 * c₀)) := by ring
          linarith
      _ < ε / 2 + ε / 4 := by linarith
      _ < ε := by linarith
  have hbeta_int : ∀ u ∈ Set.Icc a b, betaHat u = betaHat a + ∫ s in a..u, V s := by
    intro u hu
    have hlim_lhs : Tendsto (fun k ↦ slowBeta X y (α (φ k)) u - slowBeta X y (α (φ k)) a)
        atTop (𝓝 (betaHat u - betaHat a)) :=
      (hlim.tendsto_betaHat_at u).sub (hlim.tendsto_betaHat_at a)
    have hlim_rhs : Tendsto (fun k ↦ ∫ s in a..u, deriv (slowBeta X y (α (φ k))) s)
        atTop (𝓝 (∫ s in a..u, V s)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let η : ℝ := ε / (b - a + 1)
      have hη_pos : 0 < η := div_pos hε (by linarith)
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hlim.eventually_alpha_mem_Ioo_one
      obtain ⟨K₂, hK₂⟩ := eventually_atTop.1
        ((Metric.tendstoUniformlyOn_iff.1 hVk_unif) η hη_pos)
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have hk_α := hK₁ k ((le_max_left K₁ K₂).trans hk)
      have hk_V := hK₂ k ((le_max_right K₁ K₂).trans hk)
      rw [dist_eq_norm]
      have hsb_ac : AbsolutelyContinuousOnInterval (slowBeta X y (α (φ k))) a u :=
        ((lipschitzWith_slowBeta X y hk_α).lipschitzOnWith
          (s := Set.uIcc a u)).absolutelyContinuousOnInterval
      have hdb_int : IntervalIntegrable (deriv (slowBeta X y (α (φ k)))) volume a u :=
        hsb_ac.intervalIntegrable_deriv_of_finiteDimensional
      have hV_int : IntervalIntegrable V volume a u :=
        (hV_cont.mono (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
      rw [← intervalIntegral.integral_sub hdb_int hV_int]
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := η)
        (a := a) (b := u) (f := fun s ↦ deriv (slowBeta X y (α (φ k))) s - V s) fun s hs ↦ by
          rw [Set.uIoc_of_le hu.1] at hs
          have hs_ab : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.trans hu.2⟩
          have hd_eq : deriv (slowBeta X y (α (φ k))) s = Vk k s :=
            (hasDerivAt_slowBeta X y hk_α (lt_trans ha_pos hs.1)).deriv
          rw [hd_eq]
          have hle_V := (hk_V s hs_ab).le
          rwa [dist_eq_norm, norm_sub_rev] at hle_V
      rw [abs_of_nonneg (sub_nonneg.2 hu.1)] at hnorm_le
      have hmul : η * (u - a) < ε := by
        dsimp [η]
        have hpos : 0 < b - a + 1 := by linarith
        calc ε / (b - a + 1) * (u - a) = ε * (u - a) / (b - a + 1) := by ring
          _ < ε * (b - a + 1) / (b - a + 1) := by gcongr; linarith [hu.2]
          _ = ε := by field_simp [hpos.ne']
      exact hnorm_le.trans_lt hmul
    have hev_eq : (fun k ↦ slowBeta X y (α (φ k)) u - slowBeta X y (α (φ k)) a) =ᶠ[atTop]
        fun k ↦ ∫ s in a..u, deriv (slowBeta X y (α (φ k))) s := by
      filter_upwards [hlim.eventually_alpha_mem_Ioo_one] with k hk_α
      exact (((lipschitzWith_slowBeta X y hk_α).lipschitzOnWith
        (s := Set.uIcc a u)).absolutelyContinuousOnInterval
        ).integral_deriv_eq_sub_of_finiteDimensional.symm
    have heq := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev_eq.symm)
    rw [← heq]
    abel
  have hderiv_ioo : ∀ s ∈ Set.Ioo a b, HasDerivAt betaHat (V s) s := by
    intro s hs
    have hint_hd : HasDerivAt (fun u ↦ ∫ w in a..u, V w) (V s) s :=
      intervalIntegral.integral_hasDerivAt_right
        ((hV_cont.mono (Set.Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        ((hV_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hV_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hadd_hd := hint_hd.const_add (betaHat a)
    refine hadd_hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact hbeta_int u (Set.Ioo_subset_Icc_self hu)
  have hdb_tau : HasDerivAt betaHat (-‖r‖⁻¹ • r) τ := hderiv_ioo τ hτ_ioo
  have hdt_zero_ioo : ∀ s ∈ Set.Ioo a b, deriv tHat s = 0 := by
    intro s hs
    have hsp := deriv_tHat_add_norm_deriv_betaHat_le_one hlim s
    have hnorm_one : ‖deriv betaHat s‖ = 1 := by
      rw [(hderiv_ioo s hs).deriv]
      dsimp [V]
      have hpos : 0 < ‖R_fn s‖ := hc₀_pos.trans_le (hR_ge s (Set.Ioo_subset_Icc_self hs))
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
    linarith [hsp.1, hsp.2]
  have htHat_const : ∀ u ∈ Set.Ioo a b, tHat u = tHat a := by
    intro u hu
    have ht_ac : AbsolutelyContinuousOnInterval tHat a u :=
      (hlim.lipschitzWith_tHat.lipschitzOnWith (s := Set.uIcc a u)).absolutelyContinuousOnInterval
    have hftc := ht_ac.integral_deriv_eq_sub_of_finiteDimensional
    have hint0 : ∫ s in a..u, deriv tHat s = 0 := by
      rw [intervalIntegral.integral_of_le hu.1.le, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      exact hdt_zero_ioo s ⟨hs.1, hs.2.trans hu.2⟩
    linarith
  have hdt_tau : HasDerivAt tHat 0 τ :=
    (hasDerivAt_const τ (tHat a)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hτ_ioo.1 hτ_ioo.2] with u hu
      exact htHat_const u hu)
  have hloss_hd : HasDerivAt (fun s ↦ quadLoss X y (betaHat s))
      (-‖r‖⁻¹ * ∑ i : Fin d, |betaHat τ i| * (quadGrad X y (betaHat τ) i) ^ 2) τ := by
    have hcomp := (hasGradientAt_iff_hasFDerivAt.1
      (hasGradientAt_quadLoss X y (betaHat τ))).comp_hasDerivAt τ hdb_tau
    refine hcomp.congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, inner_smul_right, PiLp.inner_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [r, RCLike.inner_apply, conj_trivial, hadamard_apply, vecAbs_apply]
    ring
  have hsum_pos : 0 < ∑ i : Fin d, |betaHat τ i| * (quadGrad X y (betaHat τ) i) ^ 2 := by
    by_contra! hle
    have h0 := le_antisymm hle
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (abs_nonneg (betaHat τ i)) (sq_nonneg (quadGrad X y (betaHat τ) i))).1 h0
    apply hne
    ext i
    have hi := hall i (Finset.mem_univ i)
    simp only [hadamard_apply, vecAbs_apply, PiLp.zero_apply]
    have hsq0 : (|betaHat τ i| * quadGrad X y (betaHat τ) i) ^ 2 = 0 := by
      calc (|betaHat τ i| * quadGrad X y (betaHat τ) i) ^ 2
          = |betaHat τ i| * (|betaHat τ i| * (quadGrad X y (betaHat τ) i) ^ 2) := by ring
        _ = 0 := by rw [hi, mul_zero]
    exact sq_eq_zero_iff.1 hsq0
  have hloss_neg :
      -‖r‖⁻¹ * ∑ i : Fin d, |betaHat τ i| * (quadGrad X y (betaHat τ) i) ^ 2 < 0 := by
    have hr_pos : 0 < ‖r‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hne)
    nlinarith
  exact ⟨hτ_pos, hdb_tau, hdt_tau, hloss_hd, hloss_neg⟩

/-- Global monotonicity (`AntitoneOn`) of `τ ↦ quadLoss X y (betaHat τ)` on `[0, ∞)`. -/
theorem antitoneOn_quadLoss_betaHat {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) :
    AntitoneOn (fun τ ↦ quadLoss X y (betaHat τ)) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hle
  have hcont_L : Continuous (quadLoss X y) :=
    ((analyticOnNhd_quadLoss X y).contDiff (n := ∞)).continuous
  have hl1 : Tendsto (fun k ↦ quadLoss X y (slowBeta X y (α (φ k)) τ₁))
      atTop (𝓝 (quadLoss X y (betaHat τ₁))) :=
    (hcont_L.tendsto _).comp (hlim.tendsto_betaHat_at τ₁)
  have hl2 : Tendsto (fun k ↦ quadLoss X y (slowBeta X y (α (φ k)) τ₂))
      atTop (𝓝 (quadLoss X y (betaHat τ₂))) :=
    (hcont_L.tendsto _).comp (hlim.tendsto_betaHat_at τ₂)
  refine le_of_tendsto_of_tendsto hl2 hl1 ?_
  filter_upwards [hlim.eventually_alpha_mem_Ioo_one] with k hk
  rw [slowBeta_def, slowBeta_def]
  exact antitoneOn_quadLoss_accelBeta X y hk
    (slowTime_nonneg X y _ τ₁) (slowTime_nonneg X y _ τ₂)
    ((strictMonoOn_slowTime X y hk).monotoneOn hτ₁ hτ₂ hle)

/-! ### 3. Diverging Rescaled Clock and Uniform Path-Length Bound -/

/-- Rescaled clock lower bound: under `GeneralPosition X`, there exists a constant `C > 0`
(the uniform path-length bound independent of the subsequence) such that `τ - C ≤ tHat τ` for
every `τ ≥ 0` and every `RescaledSubseqLimit`. -/
theorem sub_le_tHat {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C > (0 : ℝ), ∀ {α : ℕ → ℝ} {φ : ℕ → ℕ} {tHat : ℝ → ℝ}
      {betaHat : ℝ → EuclideanSpace ℝ (Fin d)},
      RescaledSubseqLimit X y α φ tHat betaHat →
      ∀ τ ≥ (0 : ℝ), τ - C ≤ tHat τ := by
  obtain ⟨C, hC_pos, hbd⟩ := exists_bound_arcTime_and_slowTime hgp y
  refine ⟨C, hC_pos, fun {α φ tHat betaHat} hlim τ hτ ↦ ?_⟩
  have hev_ab : ∀ᶠ k in atTop, α (φ k) ∈ Set.Ioo 0 (alphaBound X y) :=
    hlim.tendsto_alpha_subseq.eventually (Ioo_mem_nhdsGT (alphaBound_pos X y))
  refine ge_of_tendsto (hlim.tendsto_tHat_at τ) ?_
  filter_upwards [hev_ab] with k hk
  exact (hbd (α (φ k)) hk).2.1 τ hτ

/-- Divergence `tHat τ → +∞` as `τ → +∞` under `GeneralPosition X`. -/
theorem tendsto_tHat_atTop {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) {y : EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ} {φ : ℕ → ℕ}
    {tHat : ℝ → ℝ} {betaHat : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlim : RescaledSubseqLimit X y α φ tHat betaHat) :
    Tendsto tHat atTop atTop := by
  obtain ⟨C, _, hge⟩ := sub_le_tHat hgp y
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max 0 (B + C), fun τ hτ ↦ ?_⟩
  have h0 : 0 ≤ τ := (le_max_left 0 (B + C)).trans hτ
  have hBC : B + C ≤ τ := (le_max_right 0 (B + C)).trans hτ
  linarith [hge hlim τ h0]

/-- Uniform `T`-independent path-length bound `∫₀^T ‖deriv betaHat s‖ ds ≤ C` and global
integrability on `[0, ∞)` under `GeneralPosition X`. -/
theorem integral_norm_deriv_betaHat_le {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C > (0 : ℝ), ∀ {α : ℕ → ℝ} {φ : ℕ → ℕ} {tHat : ℝ → ℝ}
      {betaHat : ℝ → EuclideanSpace ℝ (Fin d)},
      RescaledSubseqLimit X y α φ tHat betaHat →
      IntegrableOn (fun s ↦ ‖deriv betaHat s‖) (Set.Ici 0) ∧
        (∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, ‖deriv betaHat s‖ ≤ C) ∧
        ∫ s in Set.Ici 0, ‖deriv betaHat s‖ ≤ C := by
  obtain ⟨C, hC_pos, hge⟩ := sub_le_tHat hgp y
  refine ⟨C, hC_pos, fun {α φ tHat betaHat} hlim ↦ ?_⟩
  have hnb_ioc : ∀ T ≥ (0 : ℝ), IntegrableOn (fun s ↦ ‖deriv betaHat s‖) (Set.Ioc 0 T) := by
    intro T _
    exact ((hlim.lipschitzWith_betaHat.lipschitzOnWith
      (s := Set.uIcc 0 T)).absolutelyContinuousOnInterval).integrableOn_deriv_Ioc.norm
  have hT_bd : ∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, ‖deriv betaHat s‖ ≤ C := by
    intro T hT
    have ht_ac : AbsolutelyContinuousOnInterval tHat 0 T :=
      (hlim.lipschitzWith_tHat.lipschitzOnWith (s := Set.uIcc 0 T)).absolutelyContinuousOnInterval
    have hdt_int : IntervalIntegrable (deriv tHat) volume 0 T :=
      ht_ac.intervalIntegrable_deriv_of_finiteDimensional
    have hftc_t : ∫ s in (0 : ℝ)..T, deriv tHat s = tHat T := by
      have h := ht_ac.integral_deriv_eq_sub_of_finiteDimensional
      rwa [hlim.tHat_zero, sub_zero] at h
    have hnb_int : IntervalIntegrable (fun s ↦ ‖deriv betaHat s‖) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (hnb_ioc T hT)
    have hle_rhs : ∫ s in (0 : ℝ)..T, ‖deriv betaHat s‖ ≤
        ∫ s in (0 : ℝ)..T, (1 - deriv tHat s) :=
      intervalIntegral.integral_mono_on hT hnb_int (intervalIntegrable_const.sub hdt_int)
        fun s _ ↦ by linarith [(deriv_tHat_add_norm_deriv_betaHat_le_one hlim s).2]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hdt_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hftc_t] at hle_rhs
    linarith [hge hlim T hT]
  have hint_ioi : IntegrableOn (fun s ↦ ‖deriv betaHat s‖) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded C 0
      (fun N : ℕ ↦ hnb_ioc N (Nat.cast_nonneg N)) tendsto_natCast_atTop_atTop
      (Eventually.of_forall fun N ↦ by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hT_bd N (Nat.cast_nonneg N))
  have hint_ici : IntegrableOn (fun s ↦ ‖deriv betaHat s‖) (Set.Ici 0) := by
    rwa [IntegrableOn, ← MeasureTheory.restrict_Ioi_eq_restrict_Ici]
  have hici_bd : ∫ s in Set.Ici 0, ‖deriv betaHat s‖ ≤ C := by
    have hlim_int : Tendsto (fun N : ℕ ↦ ∫ s in (0 : ℝ)..(N : ℝ), ‖deriv betaHat s‖)
        atTop (𝓝 (∫ s in Set.Ioi 0, ‖deriv betaHat s‖)) := by
      simpa only [intervalIntegral.integral_of_le (Nat.cast_nonneg _)] using
        intervalIntegral_tendsto_integral_Ioi 0 hint_ioi tendsto_natCast_atTop_atTop
    rw [integral_Ici_eq_integral_Ioi]
    exact le_of_tendsto hlim_int (Eventually.of_forall fun N ↦ hT_bd N (Nat.cast_nonneg N))
  exact ⟨hint_ici, hT_bd, hici_bd⟩

/-- Combined statement of the limiting rescaled mirror-flow dynamics:
for any `α : ℕ → ℝ` converging to `0⁺` under `GeneralPosition X`, there exist a subsequence `φ`
and `1`-Lipschitz trajectories `(tHat, betaHat)` satisfying uniform `C⁰([0, T])` convergence,
weak `L¹([0, T])` derivative convergence, the limiting subdifferential equation, pointwise speed
bound, classical heteroclinic ODE with strict loss decrease, and uniform `T`-independent path
length bound. -/
theorem rescaled_limit_props {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n))
    {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝[>] 0)) :
    ∃ (φ : ℕ → ℕ) (tHat : ℝ → ℝ) (betaHat : ℝ → EuclideanSpace ℝ (Fin d)) (C : ℝ),
      0 < C ∧
      RescaledSubseqLimit X y α φ tHat betaHat ∧
      (∀ T ≥ (0 : ℝ), ∀ {ψ : ℝ → ℝ}, IntegrableOn ψ (Set.Icc 0 T) →
        Tendsto (fun k ↦ ∫ s in (0 : ℝ)..T, deriv (slowTime X y (α (φ k))) s * ψ s) atTop
          (𝓝 (∫ s in (0 : ℝ)..T, deriv tHat s * ψ s))) ∧
      (∀ T ≥ (0 : ℝ), ∀ {Ψ : ℝ → EuclideanSpace ℝ (Fin d)}, IntegrableOn Ψ (Set.Icc 0 T) →
        Tendsto (fun k ↦ ∫ s in (0 : ℝ)..T, ⟪deriv (slowBeta X y (α (φ k))) s, Ψ s⟫_ℝ) atTop
          (𝓝 (∫ s in (0 : ℝ)..T, ⟪deriv betaHat s, Ψ s⟫_ℝ))) ∧
      (∀ τ ≥ (0 : ℝ), limitDual X y tHat betaHat τ ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) (betaHat τ)) ∧
      (∀ τ : ℝ, 0 ≤ deriv tHat τ ∧ deriv tHat τ + ‖deriv betaHat τ‖ ≤ 1) ∧
      (∀ τ : ℝ, hadamard (vecAbs (betaHat τ)) (quadGrad X y (betaHat τ)) ≠ 0 →
        let r := hadamard (vecAbs (betaHat τ)) (quadGrad X y (betaHat τ))
        HasDerivAt betaHat (-‖r‖⁻¹ • r) τ ∧
        HasDerivAt tHat 0 τ ∧
        HasDerivAt (fun s ↦ quadLoss X y (betaHat s))
          (-‖r‖⁻¹ * ∑ i : Fin d, |betaHat τ i| * (quadGrad X y (betaHat τ) i) ^ 2) τ ∧
        -‖r‖⁻¹ * ∑ i : Fin d, |betaHat τ i| * (quadGrad X y (betaHat τ) i) ^ 2 < 0) ∧
      (∀ T ≥ (0 : ℝ), ∫ s in (0 : ℝ)..T, ‖deriv betaHat s‖ ≤ C) := by
  obtain ⟨φ, tHat, betaHat, hlim⟩ := exists_rescaledSubseqLimit X y hα
  obtain ⟨C, hC_pos, hpath⟩ := integral_norm_deriv_betaHat_le hgp y
  refine ⟨φ, tHat, betaHat, C, hC_pos, hlim,
    fun T hT _ hψ ↦ tendsto_integral_deriv_slowTime_mul hlim hT hψ,
    fun T hT _ hΨ ↦ tendsto_integral_deriv_slowBeta_inner hlim hT hΨ,
    fun τ hτ ↦ limitDual_mem_subdifferential hlim hτ,
    deriv_tHat_add_norm_deriv_betaHat_le_one hlim,
    fun τ hne ↦ ?_,
    (hpath hlim).2.1⟩
  have hh := hasDerivAt_heteroclinic_of_ne_zero hlim hne
  exact ⟨hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2⟩

end Papers.arxiv_2304_00488
