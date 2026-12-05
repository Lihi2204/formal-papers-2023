module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.Model
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeckCovariance
public import Papers.arxiv_2309_03328.FluxComputation
public import Papers.arxiv_2309_03328.FluxTimeBrackets
import Papers.arxiv_2309_03328.FluxStationaryLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Low-Temperature `τ → 0⁺` Evaluation of Stationary Pair Brackets

Low-temperature `τ → 0⁺` dominated-convergence limit of
`τ⁻¹ ^ 2 * ∫₀^∞ sinPairCovBracket (stationaryLagCov (τ • T)) du` together with explicit
`sylvesterSiteSol` evaluations at both position (`Sum.inl j`) and momentum (`Sum.inr j`)
coordinates, used for `W₁` and `W₂` in `arXiv:2309.03328v1` Section 2 (Eqs. (31), (33)).
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory Filter Finset
open scoped Topology

public section

noncomputable section

section SinPairLowTempLimits

/-- Integrand for the `τ → 0⁺` limit of `τ⁻¹ ^ 2 * sinPairCovBracket` at temperature `τ • T`. -/
def sinPairZeroLimitIntegrand {N : ℕ} (m M ζ T : Fin N → ℝ) (κ : ℝ)
    (α β j l : Fin N) (xVj : Fin N ⊕ Fin N) (u : ℝ) : ℝ :=
  let L := stationaryLagCov m M ζ T u
  let cUV := L (Sum.inr α) xVj / m α + L (Sum.inr β) xVj / m β
  let cUY := κ * ((L (Sum.inr α) (Sum.inl j) - L (Sum.inr α) (Sum.inl l)) / m α +
    (L (Sum.inr β) (Sum.inl j) - L (Sum.inr β) (Sum.inl l)) / m β)
  let cVX := κ * (L (Sum.inl α) xVj - L (Sum.inl β) xVj)
  let cXY := κ ^ 2 * (L (Sum.inl α) (Sum.inl j) - L (Sum.inl α) (Sum.inl l) -
    L (Sum.inl β) (Sum.inl j) + L (Sum.inl β) (Sum.inl l))
  cUV * cXY + cUY * cVX

theorem sinPairZeroLimitIntegrand_def {N : ℕ} : (@sinPairZeroLimitIntegrand N) =
    fun m M ζ T κ α β j l xVj u ↦
      let L := stationaryLagCov m M ζ T u
      let cUV := L (Sum.inr α) xVj / m α + L (Sum.inr β) xVj / m β
      let cUY := κ * ((L (Sum.inr α) (Sum.inl j) - L (Sum.inr α) (Sum.inl l)) / m α +
        (L (Sum.inr β) (Sum.inl j) - L (Sum.inr β) (Sum.inl l)) / m β)
      let cVX := κ * (L (Sum.inl α) xVj - L (Sum.inl β) xVj)
      let cXY := κ ^ 2 * (L (Sum.inl α) (Sum.inl j) - L (Sum.inl α) (Sum.inl l) -
        L (Sum.inl β) (Sum.inl j) + L (Sum.inl β) (Sum.inl l))
      cUV * cXY + cUY * cVX := by rfl

@[simp] theorem sinPairZeroLimitIntegrand_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (κ : ℝ)
    (α β j l : Fin N) (xVj : Fin N ⊕ Fin N) (u : ℝ) :
    sinPairZeroLimitIntegrand m M ζ T κ α β j l xVj u =
      (stationaryLagCov m M ζ T u (Sum.inr α) xVj / m α +
        stationaryLagCov m M ζ T u (Sum.inr β) xVj / m β) *
        (κ ^ 2 * (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl j) -
          stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl l) -
          stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl j) +
          stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl l))) +
      (κ * ((stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl j) -
          stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl l)) / m α +
        (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl j) -
          stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl l)) / m β)) *
        (κ * (stationaryLagCov m M ζ T u (Sum.inl α) xVj -
          stationaryLagCov m M ζ T u (Sum.inl β) xVj)) := by rfl

/-- Dominated-convergence evaluation of `τ⁻¹ ^ 2 * ∫₀^∞ sinPairCovBracket (τ • T) du` as
`τ → 0⁺`. -/
theorem tendsto_inv_sq_setIntegral_sinPairCovBracket_smul {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    (κ : ℝ) (α β j l : Fin N) (xVj : Fin N ⊕ Fin N) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ ^ 2 * ∫ u in Set.Ioi (0 : ℝ),
        sinPairCovBracket m κ (stationaryCov m M (τ • T)) (stationaryCov m M (τ • T))
          (stationaryLagCov m M ζ (τ • T) u) α β j l xVj)
      (𝓝[>] 0) (𝓝 (∫ u in Set.Ioi (0 : ℝ),
        sinPairZeroLimitIntegrand m M ζ T κ α β j l xVj u)) := by
  let C := stationaryCov m M T
  let L (u : ℝ) := stationaryLagCov m M ζ T u
  let cUV (u : ℝ) := L u (Sum.inr α) xVj / m α + L u (Sum.inr β) xVj / m β
  let cUY (u : ℝ) := κ * ((L u (Sum.inr α) (Sum.inl j) - L u (Sum.inr α) (Sum.inl l)) / m α +
    (L u (Sum.inr β) (Sum.inl j) - L u (Sum.inr β) (Sum.inl l)) / m β)
  let cVX (u : ℝ) := κ * (L u (Sum.inl α) xVj - L u (Sum.inl β) xVj)
  let cVY : ℝ := κ * (C xVj (Sum.inl j) - C xVj (Sum.inl l))
  let vX : ℝ := κ ^ 2 * (C (Sum.inl α) (Sum.inl α) - 2 * C (Sum.inl α) (Sum.inl β) +
    C (Sum.inl β) (Sum.inl β))
  let vY : ℝ := κ ^ 2 * (C (Sum.inl j) (Sum.inl j) - 2 * C (Sum.inl j) (Sum.inl l) +
    C (Sum.inl l) (Sum.inl l))
  let cXY (u : ℝ) := κ ^ 2 * (L u (Sum.inl α) (Sum.inl j) - L u (Sum.inl α) (Sum.inl l) -
    L u (Sum.inl β) (Sum.inl j) + L u (Sum.inl β) (Sum.inl l))
  let f (τ u : ℝ) : ℝ := τ⁻¹ ^ 2 * sinPairCovBracket m κ (stationaryCov m M (τ • T))
    (stationaryCov m M (τ • T)) (stationaryLagCov m M ζ (τ • T) u) α β j l xVj
  have hscale (τ : ℝ) (u : ℝ) :
      sinPairCovBracket m κ (stationaryCov m M (τ • T)) (stationaryCov m M (τ • T))
        (stationaryLagCov m M ζ (τ • T) u) α β j l xVj =
      sinProdCovBracket (τ * cUV u) 0 (τ * cUY u) (τ * cVX u) (τ * cVY) (τ * vX) (τ * vY)
        (τ * cXY u) := by
    have hsp := sinPairCovBracket_apply m κ (stationaryCov m M (τ • T))
      (stationaryCov m M (τ • T)) (stationaryLagCov m M ζ (τ • T) u) α β j l xVj
    rw [hsp]
    simp only [stationaryCov_smul_T, stationaryLagCov_smul_T,
      Matrix.smul_apply, smul_eq_mul, C, L, cUV, cUY, cVX, cVY, vX, vY, cXY]
    have hc0 (a b : Fin N) : stationaryCov m M T (Sum.inr a) (Sum.inl b) = 0 := by
      simp [stationaryCov_apply]
    simp only [hc0, mul_zero, sub_zero, zero_div, add_zero]
    congr 1 <;> ring
  obtain ⟨K, δ, hK_pos, hδ_pos, _, _, hbd_lag, _⟩ := exists_ou_decay_bounds hm hM hζ hT
  have hC_bd (x y : Fin N ⊕ Fin N) : |C x y| ≤ K := by
    have h0 : L 0 x y = C x y := by
      dsimp only [L, C]
      rw [stationaryLagCov_apply, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul]
    have h1 := hbd_lag 0 le_rfl x y
    rw [show stationaryLagCov m M ζ T 0 x y = C x y from h0, mul_zero, Real.exp_zero, mul_one] at h1
    exact h1
  let minv : ℝ := |(m α)⁻¹| + |(m β)⁻¹|
  let B : ℝ := minv * K * (4 * κ ^ 2 * K) + (2 * |κ| * minv * K) * (2 * |κ| * K) +
    (2 * |κ| * minv * K) * (2 * |κ| * K)
  let bound (u : ℝ) : ℝ := B * Real.exp (-δ * u)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ_pos) 0).const_mul B
  have hf_meas (τ : ℝ) (_ : τ ∈ Set.Ioc (0 : ℝ) 1) :
      AEStronglyMeasurable (f τ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hc : Continuous (f τ) :=
      Continuous.mul continuous_const (continuous_sinPairCovBracket_of_cts m κ
        (Ftt := fun _ ↦ stationaryCov m M (τ • T))
        (Fss := fun _ ↦ stationaryCov m M (τ • T))
        (fun _ _ ↦ continuous_const) (fun _ _ ↦ continuous_const)
        (continuous_stationaryLagCov m M ζ (τ • T)) α β j l xVj)
    exact hc.aestronglyMeasurable.restrict
  have hge_nonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ vX - 2 * cXY u + vY ∧ 0 ≤ vX + 2 * cXY u + vY := by
    have hge := stationary_pair_sin_cov_nonneg hm hM hζ hT hu α β j l
    have hκ2 : 0 ≤ κ ^ 2 := sq_nonneg κ
    dsimp only [vX, vY, cXY, C, L]
    exact ⟨by nlinarith [hge.2.2.1, hκ2], by nlinarith [hge.2.2.2, hκ2]⟩
  have hf_bound (τ : ℝ) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) :
      |f τ u| ≤ bound u := by
    dsimp only [f]
    rw [hscale τ u]
    have h0 := hge_nonneg u (Set.mem_Ioi.mp hu).le
    have hbd := abs_inv_sq_mul_sinProdCovBracket_zero_cUX_le
      (cUV := cUV u) (cUY := cUY u) (cVX := cVX u) (cVY := cVY)
      (vX := vX) (vY := vY) (cXY := cXY u) hτ.1 h0.1 h0.2
    have hL_bd (x y : Fin N ⊕ Fin N) : |L u x y| ≤ K * Real.exp (-δ * u) :=
      hbd_lag u (Set.mem_Ioi.mp hu).le x y
    have hL_bd1 (x y : Fin N ⊕ Fin N) : |L u x y| ≤ K :=
      (hL_bd x y).trans (mul_le_of_le_one_right hK_pos.le
        (Real.exp_le_one_iff.mpr (by nlinarith [hδ_pos, Set.mem_Ioi.mp hu])))
    have hUV : |cUV u| ≤ minv * K * Real.exp (-δ * u) := by
      simp only [cUV, div_eq_mul_inv, minv]
      calc |L u (Sum.inr α) xVj * (m α)⁻¹ + L u (Sum.inr β) xVj * (m β)⁻¹|
          ≤ |L u (Sum.inr α) xVj| * |(m α)⁻¹| + |L u (Sum.inr β) xVj| * |(m β)⁻¹| :=
            (abs_add_le _ _).trans_eq (by simp only [abs_mul])
        _ ≤ (K * Real.exp (-δ * u)) * |(m α)⁻¹| + (K * Real.exp (-δ * u)) * |(m β)⁻¹| := by
            gcongr; exacts [hL_bd _ _, hL_bd _ _]
        _ = _ := by ring
    have hXY : |cXY u| ≤ 4 * κ ^ 2 * K := by
      dsimp only [cXY]; rw [abs_mul, abs_of_nonneg (sq_nonneg κ)]
      have h1 := abs_sub (L u (Sum.inl α) (Sum.inl j)) (L u (Sum.inl α) (Sum.inl l))
      have h2 := abs_add_le (L u (Sum.inl α) (Sum.inl j) - L u (Sum.inl α) (Sum.inl l) -
        L u (Sum.inl β) (Sum.inl j)) (L u (Sum.inl β) (Sum.inl l))
      have h3 := abs_sub (L u (Sum.inl α) (Sum.inl j) - L u (Sum.inl α) (Sum.inl l))
        (L u (Sum.inl β) (Sum.inl j))
      have h4 : |L u (Sum.inl α) (Sum.inl j) - L u (Sum.inl α) (Sum.inl l) -
          L u (Sum.inl β) (Sum.inl j) + L u (Sum.inl β) (Sum.inl l)| ≤ 4 * K := by
        linarith [hL_bd1 (Sum.inl α) (Sum.inl j), hL_bd1 (Sum.inl α) (Sum.inl l),
          hL_bd1 (Sum.inl β) (Sum.inl j), hL_bd1 (Sum.inl β) (Sum.inl l)]
      exact (mul_le_mul_of_nonneg_left h4 (sq_nonneg κ)).trans_eq (by ring)
    have hUY : |cUY u| ≤ 2 * |κ| * minv * K * Real.exp (-δ * u) := by
      dsimp only [cUY, minv]; rw [abs_mul]
      have ha : |(L u (Sum.inr α) (Sum.inl j) - L u (Sum.inr α) (Sum.inl l)) / m α| ≤
          |(m α)⁻¹| * (2 * (K * Real.exp (-δ * u))) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [hL_bd (Sum.inr α) (Sum.inl j), hL_bd (Sum.inr α) (Sum.inl l)])) (abs_nonneg _)
      have hb : |(L u (Sum.inr β) (Sum.inl j) - L u (Sum.inr β) (Sum.inl l)) / m β| ≤
          |(m β)⁻¹| * (2 * (K * Real.exp (-δ * u))) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [hL_bd (Sum.inr β) (Sum.inl j), hL_bd (Sum.inr β) (Sum.inl l)])) (abs_nonneg _)
      have hsum : |(L u (Sum.inr α) (Sum.inl j) - L u (Sum.inr α) (Sum.inl l)) / m α +
          (L u (Sum.inr β) (Sum.inl j) - L u (Sum.inr β) (Sum.inl l)) / m β| ≤
          |(m α)⁻¹| * (2 * (K * Real.exp (-δ * u))) +
            |(m β)⁻¹| * (2 * (K * Real.exp (-δ * u))) :=
        (abs_add_le _ _).trans (add_le_add ha hb)
      exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg κ)).trans_eq (by ring)
    have hVX : |cVX u| ≤ 2 * |κ| * K := by
      dsimp only [cVX]; rw [abs_mul]
      have h1 : |L u (Sum.inl α) xVj - L u (Sum.inl β) xVj| ≤ 2 * K := by
        have := abs_sub (L u (Sum.inl α) xVj) (L u (Sum.inl β) xVj)
        linarith [hL_bd1 (Sum.inl α) xVj, hL_bd1 (Sum.inl β) xVj]
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg κ)).trans_eq (by ring)
    have hVY : |cVY| ≤ 2 * |κ| * K := by
      dsimp only [cVY]; rw [abs_mul]
      have h1 : |C xVj (Sum.inl j) - C xVj (Sum.inl l)| ≤ 2 * K := by
        have := abs_sub (C xVj (Sum.inl j)) (C xVj (Sum.inl l))
        linarith [hC_bd xVj (Sum.inl j), hC_bd xVj (Sum.inl l)]
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg κ)).trans_eq (by ring)
    calc |τ⁻¹ ^ 2 * sinProdCovBracket (τ * cUV u) 0 (τ * cUY u) (τ * cVX u) (τ * cVY)
            (τ * vX) (τ * vY) (τ * cXY u)|
        ≤ |cUV u| * |cXY u| + |cUY u| * |cVX u| + |cUY u| * |cVY| := hbd
      _ ≤ (minv * K * Real.exp (-δ * u)) * (4 * κ ^ 2 * K) +
            (2 * |κ| * minv * K * Real.exp (-δ * u)) * (2 * |κ| * K) +
            (2 * |κ| * minv * K * Real.exp (-δ * u)) * (2 * |κ| * K) := by gcongr
      _ = bound u := by dsimp [bound, B]; ring
  have hf_lim (u : ℝ) (_ : u ∈ Set.Ioi (0 : ℝ)) :
      Tendsto (fun τ : ℝ ↦ f τ u) (𝓝[>] 0)
        (𝓝 (sinPairZeroLimitIntegrand m M ζ T κ α β j l xVj u)) := by
    let aMin := (vX - 2 * cXY u + vY) / 2
    let aPlus := (vX + 2 * cXY u + vY) / 2
    have h1 : Tendsto (fun τ : ℝ ↦ (1 / 2 : ℝ) * cUV u *
        (τ⁻¹ * (Real.exp (-τ * aMin) - Real.exp (-τ * aPlus)))) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * cUV u * (aPlus - aMin))) :=
      (tendsto_inv_mul_exp_neg_sub_exp_neg aMin aPlus).const_mul _
    have hexp_lim (a : ℝ) : Tendsto (fun τ : ℝ ↦ Real.exp (-τ * a)) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous fun τ : ℝ ↦ Real.exp (-τ * a) :=
        Real.continuous_exp.comp (continuous_neg.mul continuous_const)
      have h0 : Tendsto (fun τ : ℝ ↦ Real.exp (-τ * a)) (𝓝 0) (𝓝 1) := by
        simpa using hcont.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun τ : ℝ ↦ (1 / 2 : ℝ) * cUY u * cVX u *
        (Real.exp (-τ * aMin) + Real.exp (-τ * aPlus))) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * cUY u * cVX u * (1 + 1))) :=
      ((hexp_lim aMin).add (hexp_lim aPlus)).const_mul _
    have h3 : Tendsto (fun τ : ℝ ↦ (1 / 2 : ℝ) * cUY u * cVY *
        (Real.exp (-τ * aPlus) - Real.exp (-τ * aMin))) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * cUY u * cVY * (1 - 1))) :=
      ((hexp_lim aPlus).sub (hexp_lim aMin)).const_mul _
    have hsum : Tendsto (fun τ : ℝ ↦
        (1 / 2 : ℝ) * cUV u * (τ⁻¹ * (Real.exp (-τ * aMin) - Real.exp (-τ * aPlus))) +
        (1 / 2 : ℝ) * cUY u * cVX u * (Real.exp (-τ * aMin) + Real.exp (-τ * aPlus)) +
        (1 / 2 : ℝ) * cUY u * cVY * (Real.exp (-τ * aPlus) - Real.exp (-τ * aMin)))
        (𝓝[>] 0) (𝓝 (sinPairZeroLimitIntegrand m M ζ T κ α β j l xVj u)) := by
      have hlim_eq : (1 / 2 : ℝ) * cUV u * (aPlus - aMin) +
          (1 / 2 : ℝ) * cUY u * cVX u * (1 + 1) +
          (1 / 2 : ℝ) * cUY u * cVY * (1 - 1) =
          sinPairZeroLimitIntegrand m M ζ T κ α β j l xVj u := by
        simp only [sinPairZeroLimitIntegrand_apply]
        dsimp only [aMin, aPlus, cUV, cUY, cVX, cXY, L]; ring
      rw [← hlim_eq]
      exact (h1.add h2).add h3
    refine hsum.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ ?_)
    dsimp only [f]
    rw [hscale τ u, inv_sq_mul_sinProdCovBracket_zero_cUX_eq hτ.ne']
  have hdct :=
    tendsto_setIntegral_Ioi_nhdsWithin_zero_of_dominated hbound_int hf_meas hf_bound hf_lim
  refine hdct.congr fun τ ↦ ?_
  dsimp only [f]
  rw [integral_const_mul]

private lemma lagCov_inl_inl_zero {N : ℕ} (m M ζ T : Fin N → ℝ) (u : ℝ) {a b : Fin N}
    (hab : a ≠ b) : stationaryLagCov m M ζ T u (Sum.inl a) (Sum.inl b) = 0 :=
  stationaryLagCov_diff_site_eq_zero m M ζ T u (by simpa using hab)

private lemma lagCov_inr_inl_zero {N : ℕ} (m M ζ T : Fin N → ℝ) (u : ℝ) {a b : Fin N}
    (hab : a ≠ b) : stationaryLagCov m M ζ T u (Sum.inr a) (Sum.inl b) = 0 :=
  stationaryLagCov_diff_site_eq_zero m M ζ T u (by simpa using hab)

private lemma lagCov_inl_inr_zero {N : ℕ} (m M ζ T : Fin N → ℝ) (u : ℝ) {a b : Fin N}
    (hab : a ≠ b) : stationaryLagCov m M ζ T u (Sum.inl a) (Sum.inr b) = 0 :=
  stationaryLagCov_diff_site_eq_zero m M ζ T u (by simpa using hab)

private lemma lagCov_inr_inr_zero {N : ℕ} (m M ζ T : Fin N → ℝ) (u : ℝ) {a b : Fin N}
    (hab : a ≠ b) : stationaryLagCov m M ζ T u (Sum.inr a) (Sum.inr b) = 0 :=
  stationaryLagCov_diff_site_eq_zero m M ζ T u (by simpa using hab)

/-- Exact evaluation of `∫₀^∞ sinPairZeroLimitIntegrand ... (Sum.inl j) du` for `W₁`. -/
theorem integral_sinPairZeroLimitIntegrand_inl {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    (κ : ℝ) {α β : Fin N} (hαβ : α < β) {j l : Fin N} (hlj : l ≠ j) :
    ∫ u in Set.Ioi (0 : ℝ),
        sinPairZeroLimitIntegrand m M ζ T κ α β j l (Sum.inl j) u =
      if j = α then
        if l = β then
          -κ ^ 2 * T α ^ 2 / M α ^ 2 +
            (κ ^ 2 / m α) * sylvesterSiteSol m M ζ T α β 0 0 1 0 -
            (κ ^ 2 / m β) * sylvesterSiteSol m M ζ T β α 0 0 1 0
        else -κ ^ 2 * T α ^ 2 / M α ^ 2
      else if j = β then
        if l = α then
          κ ^ 2 * T β ^ 2 / M β ^ 2 -
            (κ ^ 2 / m β) * sylvesterSiteSol m M ζ T β α 0 0 1 0 +
            (κ ^ 2 / m α) * sylvesterSiteSol m M ζ T α β 0 0 1 0
        else κ ^ 2 * T β ^ 2 / M β ^ 2
      else 0 := by
  have hne_αβ : α ≠ β := ne_of_lt hαβ
  have hi (x₁ y₁ x₂ y₂ : Fin N ⊕ Fin N) :=
    integrableOn_stationaryLagCov_mul T hm hM hζ x₁ y₁ x₂ y₂
  have hs (x₁ y₁ x₂ y₂ : Fin N ⊕ Fin N) :=
    setIntegral_Ioi_stationaryLagCov_mul T hm hM hζ x₁ y₁ x₂ y₂
  by_cases hjα : j = α
  · subst j
    rw [ite_eq_left rfl]
    by_cases hlβ : l = β
    · subst l
      rw [ite_eq_left rfl]
      have heq : sinPairZeroLimitIntegrand m M ζ T κ α β α β (Sum.inl α) = fun u : ℝ ↦
          (2 * κ ^ 2 / m α) * (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
            stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α)) +
          ((κ ^ 2 / m α) * (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
            stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β)) -
          (κ ^ 2 / m β) * (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
            stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α))) := by
        ext u; simp only [sinPairZeroLimitIntegrand_apply]
        simp only [lagCov_inl_inl_zero m M ζ T u hne_αβ,
          lagCov_inl_inl_zero m M ζ T u hne_αβ.symm,
          lagCov_inr_inl_zero m M ζ T u hne_αβ,
          lagCov_inr_inl_zero m M ζ T u hne_αβ.symm]
        ring
      have hI1 : IntegrableOn (fun u : ℝ ↦ (2 * κ ^ 2 / m α) *
          (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
            stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α))) (Set.Ioi 0) :=
        (hi _ _ _ _).const_mul _
      have hI2a : IntegrableOn (fun u : ℝ ↦ (κ ^ 2 / m α) *
          (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
            stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β))) (Set.Ioi 0) :=
        (hi _ _ _ _).const_mul _
      have hI2b : IntegrableOn (fun u : ℝ ↦ (κ ^ 2 / m β) *
          (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
            stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α))) (Set.Ioi 0) :=
        (hi _ _ _ _).const_mul _
      have hI2 : IntegrableOn (fun u : ℝ ↦ (κ ^ 2 / m α) *
          (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
            stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β)) -
          (κ ^ 2 / m β) * (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
            stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α))) (Set.Ioi 0) :=
        hI2a.sub hI2b
      rw [heq]; dsimp only
      rw [integral_add hI1 hI2, integral_sub hI2a hI2b,
        integral_const_mul, integral_const_mul, integral_const_mul, hs, hs, hs]
      simp only [Sum.elim_inl, Sum.elim_inr, id_eq, and_self, ↓reduceIte,
        sylvesterSiteSol_same_00_10 T hm hM hζ α]
      field_simp [(hm α).ne', (hm β).ne', (hM α).ne']
      ring
    · rw [ite_eq_right hlβ]
      have hlα : l ≠ α := hlj
      have heq : sinPairZeroLimitIntegrand m M ζ T κ α β α l (Sum.inl α) = fun u : ℝ ↦
          (2 * κ ^ 2 / m α) * (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
            stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α)) := by
        ext u; simp only [sinPairZeroLimitIntegrand_apply]
        simp only [lagCov_inl_inl_zero m M ζ T u hne_αβ.symm,
          lagCov_inr_inl_zero m M ζ T u hne_αβ.symm,
          lagCov_inl_inl_zero m M ζ T u hlα.symm,
          lagCov_inl_inl_zero m M ζ T u (Ne.symm hlβ),
          lagCov_inr_inl_zero m M ζ T u hlα.symm,
          lagCov_inr_inl_zero m M ζ T u (Ne.symm hlβ)]
        ring
      rw [heq, integral_const_mul, hs]
      simp only [Sum.elim_inl, Sum.elim_inr, id_eq, and_self, ↓reduceIte,
        sylvesterSiteSol_same_00_10 T hm hM hζ α]
      field_simp [(hm α).ne']
  · rw [ite_eq_right hjα]
    by_cases hjβ : j = β
    · subst j
      rw [ite_eq_left rfl]
      by_cases hlα : l = α
      · subst l
        rw [ite_eq_left rfl]
        have heq : sinPairZeroLimitIntegrand m M ζ T κ α β β α (Sum.inl β) = fun u : ℝ ↦
            -(2 * κ ^ 2 / m β) * (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
              stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β)) +
            (-(κ ^ 2 / m β) * (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
              stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α)) +
            (κ ^ 2 / m α) * (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
              stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β))) := by
          ext u; simp only [sinPairZeroLimitIntegrand_apply]
          simp only [lagCov_inl_inl_zero m M ζ T u hne_αβ,
            lagCov_inl_inl_zero m M ζ T u hne_αβ.symm,
            lagCov_inr_inl_zero m M ζ T u hne_αβ,
            lagCov_inr_inl_zero m M ζ T u hne_αβ.symm]
          ring
        have hI1 : IntegrableOn (fun u : ℝ ↦ -(2 * κ ^ 2 / m β) *
            (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
              stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β))) (Set.Ioi 0) :=
          (hi _ _ _ _).const_mul _
        have hI2a : IntegrableOn (fun u : ℝ ↦ -(κ ^ 2 / m β) *
            (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
              stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α))) (Set.Ioi 0) :=
          (hi _ _ _ _).const_mul _
        have hI2b : IntegrableOn (fun u : ℝ ↦ (κ ^ 2 / m α) *
            (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
              stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β))) (Set.Ioi 0) :=
          (hi _ _ _ _).const_mul _
        have hI2 : IntegrableOn (fun u : ℝ ↦ -(κ ^ 2 / m β) *
            (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
              stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α)) +
            (κ ^ 2 / m α) * (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
              stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β))) (Set.Ioi 0) :=
          hI2a.add hI2b
        rw [heq]; dsimp only
        rw [integral_add hI1 hI2, integral_add hI2a hI2b,
          integral_const_mul, integral_const_mul, integral_const_mul, hs, hs, hs]
        simp only [Sum.elim_inl, Sum.elim_inr, id_eq, and_self, ↓reduceIte,
          sylvesterSiteSol_same_00_10 T hm hM hζ β]
        field_simp [(hm α).ne', (hm β).ne', (hM β).ne']; ring
      · rw [ite_eq_right hlα]
        have hlβ : l ≠ β := hlj
        have heq : sinPairZeroLimitIntegrand m M ζ T κ α β β l (Sum.inl β) = fun u : ℝ ↦
            -(2 * κ ^ 2 / m β) * (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
              stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β)) := by
          ext u; simp only [sinPairZeroLimitIntegrand_apply]
          simp only [lagCov_inl_inl_zero m M ζ T u hne_αβ,
            lagCov_inr_inl_zero m M ζ T u hne_αβ,
            lagCov_inl_inl_zero m M ζ T u (Ne.symm hlα),
            lagCov_inl_inl_zero m M ζ T u hlβ.symm,
            lagCov_inr_inl_zero m M ζ T u (Ne.symm hlα),
            lagCov_inr_inl_zero m M ζ T u hlβ.symm]
          ring
        rw [heq, integral_const_mul, hs]
        simp only [Sum.elim_inl, Sum.elim_inr, id_eq, and_self, ↓reduceIte,
          sylvesterSiteSol_same_00_10 T hm hM hζ β]
        field_simp [(hm β).ne']
    · rw [ite_eq_right hjβ]
      have heq : sinPairZeroLimitIntegrand m M ζ T κ α β j l (Sum.inl j) = fun _ : ℝ ↦ 0 := by
        ext u; simp only [sinPairZeroLimitIntegrand_apply]
        simp only [lagCov_inl_inl_zero m M ζ T u (Ne.symm hjα),
          lagCov_inl_inl_zero m M ζ T u (Ne.symm hjβ),
          lagCov_inr_inl_zero m M ζ T u (Ne.symm hjα),
          lagCov_inr_inl_zero m M ζ T u (Ne.symm hjβ)]
        ring
      rw [heq, integral_zero]

/-- Exact evaluation of `∫₀^∞ sinPairZeroLimitIntegrand ... (Sum.inr j) du` for `W₂`. -/
theorem integral_sinPairZeroLimitIntegrand_inr {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    (κ : ℝ) {α β : Fin N} (hαβ : α < β) {j l : Fin N} (hlj : l ≠ j) :
    ∫ u in Set.Ioi (0 : ℝ),
        sinPairZeroLimitIntegrand m M ζ T κ α β j l (Sum.inr j) u =
      if j = α then
        if l = β then
          κ ^ 2 * (2 * T α * T β * (ζ α + ζ β) / (m β * denomD m M ζ α β))
        else 0
      else if j = β then
        if l = α then
          -κ ^ 2 * (2 * T β * T α * (ζ β + ζ α) / (m α * denomD m M ζ β α))
        else 0
      else 0 := by
  have hne_αβ : α ≠ β := ne_of_lt hαβ
  have hi (x₁ y₁ x₂ y₂ : Fin N ⊕ Fin N) :=
    integrableOn_stationaryLagCov_mul T hm hM hζ x₁ y₁ x₂ y₂
  have hs (x₁ y₁ x₂ y₂ : Fin N ⊕ Fin N) :=
    setIntegral_Ioi_stationaryLagCov_mul T hm hM hζ x₁ y₁ x₂ y₂
  by_cases hjα : j = α
  · subst j
    rw [ite_eq_left rfl]
    by_cases hlβ : l = β
    · subst l
      rw [ite_eq_left rfl]
      have heq : sinPairZeroLimitIntegrand m M ζ T κ α β α β (Sum.inr α) = fun u : ℝ ↦
          (κ ^ 2 / m α) * (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α) *
              stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α) +
            stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
              stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α)) +
          κ ^ 2 * ((1 / m α) * (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α) *
              stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β)) -
            (1 / m β) * (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
              stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α))) := by
        ext u; simp only [sinPairZeroLimitIntegrand_apply]
        simp only [lagCov_inl_inl_zero m M ζ T u hne_αβ,
          lagCov_inl_inl_zero m M ζ T u hne_αβ.symm,
          lagCov_inr_inl_zero m M ζ T u hne_αβ,
          lagCov_inr_inl_zero m M ζ T u hne_αβ.symm,
          lagCov_inl_inr_zero m M ζ T u hne_αβ.symm,
          lagCov_inr_inr_zero m M ζ T u hne_αβ.symm]
        ring
      have hI1 : IntegrableOn (fun u : ℝ ↦ (κ ^ 2 / m α) *
          (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α) *
            stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α) +
          stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
            stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α))) (Set.Ioi 0) :=
        ((hi _ _ _ _).add (hi _ _ _ _)).const_mul _
      have hI2 : IntegrableOn (fun u : ℝ ↦ κ ^ 2 *
          ((1 / m α) * (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α) *
            stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β)) -
          (1 / m β) * (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
            stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α)))) (Set.Ioi 0) :=
        (((hi _ _ _ _).const_mul _).sub ((hi _ _ _ _).const_mul _)).const_mul _
      rw [heq]; dsimp only
      rw [integral_add hI1 hI2, integral_const_mul, integral_add (hi _ _ _ _) (hi _ _ _ _),
        integral_const_mul, integral_sub ((hi _ _ _ _).const_mul _) ((hi _ _ _ _).const_mul _),
        integral_const_mul, integral_const_mul, hs, hs, hs, hs]
      simp only [Sum.elim_inl, Sum.elim_inr, id_eq, and_self, ↓reduceIte,
        sylvesterSiteSol_same_10_01_sum T hm hM hζ α, mul_zero, zero_add,
        sylvesterSiteSol_cross_10_01_sub T hm hM hζ α β]
    · rw [ite_eq_right hlβ]
      have hlα : l ≠ α := hlj
      have heq : sinPairZeroLimitIntegrand m M ζ T κ α β α l (Sum.inr α) = fun u : ℝ ↦
          (κ ^ 2 / m α) * (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α) *
              stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α) +
            stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
              stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α)) := by
        ext u; simp only [sinPairZeroLimitIntegrand_apply]
        simp only [lagCov_inl_inl_zero m M ζ T u hne_αβ.symm,
          lagCov_inr_inl_zero m M ζ T u hne_αβ.symm,
          lagCov_inl_inr_zero m M ζ T u hne_αβ.symm,
          lagCov_inr_inr_zero m M ζ T u hne_αβ.symm,
          lagCov_inl_inl_zero m M ζ T u hlα.symm,
          lagCov_inl_inl_zero m M ζ T u (Ne.symm hlβ),
          lagCov_inr_inl_zero m M ζ T u hlα.symm,
          lagCov_inr_inl_zero m M ζ T u (Ne.symm hlβ)]
        ring
      rw [heq, integral_const_mul, integral_add (hi _ _ _ _) (hi _ _ _ _), hs, hs]
      simp only [Sum.elim_inl, Sum.elim_inr, id_eq, and_self, ↓reduceIte,
        sylvesterSiteSol_same_10_01_sum T hm hM hζ α, mul_zero]
  · rw [ite_eq_right hjα]
    by_cases hjβ : j = β
    · subst j
      rw [ite_eq_left rfl]
      by_cases hlα : l = α
      · subst l
        rw [ite_eq_left rfl]
        have heq : sinPairZeroLimitIntegrand m M ζ T κ α β β α (Sum.inr β) = fun u : ℝ ↦
            -(κ ^ 2 / m β) * (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β) *
                stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β) +
              stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
                stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β)) +
            (-κ ^ 2) * ((1 / m β) * (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β) *
                stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α)) -
              (1 / m α) * (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
                stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β))) := by
          ext u; simp only [sinPairZeroLimitIntegrand_apply]
          simp only [lagCov_inl_inl_zero m M ζ T u hne_αβ,
            lagCov_inl_inl_zero m M ζ T u hne_αβ.symm,
            lagCov_inr_inl_zero m M ζ T u hne_αβ,
            lagCov_inr_inl_zero m M ζ T u hne_αβ.symm,
            lagCov_inl_inr_zero m M ζ T u hne_αβ,
            lagCov_inr_inr_zero m M ζ T u hne_αβ]
          ring
        have hI1 : IntegrableOn (fun u : ℝ ↦ -(κ ^ 2 / m β) *
            (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β) *
              stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β) +
            stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
              stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β))) (Set.Ioi 0) :=
          ((hi _ _ _ _).add (hi _ _ _ _)).const_mul _
        have hI2 : IntegrableOn (fun u : ℝ ↦ (-κ ^ 2) *
            ((1 / m β) * (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β) *
              stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl α)) -
            (1 / m α) * (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl α) *
              stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β)))) (Set.Ioi 0) :=
          (((hi _ _ _ _).const_mul _).sub ((hi _ _ _ _).const_mul _)).const_mul _
        rw [heq]; dsimp only
        rw [integral_add hI1 hI2, integral_const_mul, integral_add (hi _ _ _ _) (hi _ _ _ _),
          integral_const_mul, integral_sub ((hi _ _ _ _).const_mul _) ((hi _ _ _ _).const_mul _),
          integral_const_mul, integral_const_mul, hs, hs, hs, hs]
        simp only [Sum.elim_inl, Sum.elim_inr, id_eq, and_self, ↓reduceIte,
          sylvesterSiteSol_same_10_01_sum T hm hM hζ β, mul_zero, zero_add,
          sylvesterSiteSol_cross_10_01_sub T hm hM hζ β α]
      · rw [ite_eq_right hlα]
        have hlβ : l ≠ β := hlj
        have heq : sinPairZeroLimitIntegrand m M ζ T κ α β β l (Sum.inr β) = fun u : ℝ ↦
            -(κ ^ 2 / m β) * (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β) *
                stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl β) +
              stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl β) *
                stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β)) := by
          ext u; simp only [sinPairZeroLimitIntegrand_apply]
          simp only [lagCov_inl_inl_zero m M ζ T u hne_αβ,
            lagCov_inr_inl_zero m M ζ T u hne_αβ,
            lagCov_inl_inr_zero m M ζ T u hne_αβ,
            lagCov_inr_inr_zero m M ζ T u hne_αβ,
            lagCov_inl_inl_zero m M ζ T u (Ne.symm hlα),
            lagCov_inl_inl_zero m M ζ T u hlβ.symm,
            lagCov_inr_inl_zero m M ζ T u (Ne.symm hlα),
            lagCov_inr_inl_zero m M ζ T u hlβ.symm]
          ring
        rw [heq, integral_const_mul, integral_add (hi _ _ _ _) (hi _ _ _ _), hs, hs]
        simp only [Sum.elim_inl, Sum.elim_inr, id_eq, and_self, ↓reduceIte,
          sylvesterSiteSol_same_10_01_sum T hm hM hζ β, mul_zero]
    · rw [ite_eq_right hjβ]
      have heq : sinPairZeroLimitIntegrand m M ζ T κ α β j l (Sum.inr j) = fun _ : ℝ ↦ 0 := by
        ext u; simp only [sinPairZeroLimitIntegrand_apply]
        simp only [lagCov_inl_inr_zero m M ζ T u (Ne.symm hjα),
          lagCov_inl_inr_zero m M ζ T u (Ne.symm hjβ),
          lagCov_inr_inr_zero m M ζ T u (Ne.symm hjα),
          lagCov_inr_inr_zero m M ζ T u (Ne.symm hjβ)]
        ring
      rw [heq, integral_zero]

end SinPairLowTempLimits

end

end

end Papers.arxiv_2309_03328
