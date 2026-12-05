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
public import Papers.arxiv_2309_03328.FluxW3Finite
import Papers.arxiv_2309_03328.FluxStationaryLimit
import Papers.arxiv_2309_03328.FluxTimeBrackets
import Papers.arxiv_2309_03328.FluxW3Brackets
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FinCases
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Low-Temperature `τ → 0⁺` Evaluation of `-⟨Ω; ∫ W₃⟩₀` (Eq. (34))

Low-temperature `τ → 0⁺` limit `tendsto_inv_mul_w3FluxStationary_smul` giving `fluxW3Lim`
(corrected Eq. (34), `\label{eq:W3rotorTpeq}` with `κ⁴` scaling) and the Erratum #4e disproof of
the paper's `1 / κ` prefactor (`arXiv:2309.03328v1`, Section 2).
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Finset TauCeti TauCeti.Probability
open scoped NNReal Topology Matrix

public section

noncomputable section

section W3LowTempLimit

/-- Low-temperature `τ → 0⁺` limit of `τ⁻¹ * (-⟨Ω; ∫ W₃⟩₀)` (Eq. (34), `\label{eq:W3rotorTpeq}`,
corrected with `κ⁴` scaling). -/
def fluxW3Lim {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : ℝ :=
  -∑ β ∈ Finset.univ.filter (α < ·),
    (lam α β * κ ^ 4 / (2 * m α * m β * denomD m M ζ α β)) *
      (M α / m α - M β / m β) * (lam β α * T α / ζ β + lam α β * T β / ζ α)

theorem fluxW3Lim_def {N : ℕ} : (@fluxW3Lim N) = fun m M ζ T lam κ α ↦
    -∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β * κ ^ 4 / (2 * m α * m β * denomD m M ζ α β)) *
        (M α / m α - M β / m β) * (lam β α * T α / ζ β + lam α β * T β / ζ α) := by rfl

@[simp] theorem fluxW3Lim_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : fluxW3Lim m M ζ T lam κ α =
    -∑ β ∈ Finset.univ.filter (α < ·),
      (lam α β * κ ^ 4 / (2 * m α * m β * denomD m M ζ α β)) *
        (M α / m α - M β / m β) * (lam β α * T α / ζ β + lam α β * T β / ζ α) := by rfl

/-- Simplified `fluxW3Lim` when the coupling matrix `lam` is symmetric. -/
theorem fluxW3Lim_eq_of_symm {N : ℕ} (m M ζ T : Fin N → ℝ)
    {lam : Fin N → Fin N → ℝ} (hlam : ∀ j l, lam j l = lam l j) (κ : ℝ) (α : Fin N) :
    fluxW3Lim m M ζ T lam κ α =
      -∑ β ∈ Finset.univ.filter (α < ·),
        (lam α β ^ 2 * κ ^ 4 / (2 * m α * m β * denomD m M ζ α β)) *
          (M α / m α - M β / m β) * (T α / ζ β + T β / ζ α) := by
  simp only [fluxW3Lim_apply]; congr 1
  refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [hlam β α]; ring

private def w3ZeroLimitIntegrand {N : ℕ} (m M ζ T : Fin N → ℝ) (κ : ℝ)
    (α β j l : Fin N) (u : ℝ) : ℝ :=
  let L := stationaryLagCov m M ζ T u
  let cUV1 := L (Sum.inr α) (Sum.inr j) / m α + L (Sum.inr β) (Sum.inr j) / m β
  let cUV2 := (L (Sum.inr α) (Sum.inr j) / m j - L (Sum.inr α) (Sum.inr l) / m l) / m α +
    (L (Sum.inr β) (Sum.inr j) / m j - L (Sum.inr β) (Sum.inr l) / m l) / m β
  let cV1X := κ * (L (Sum.inl α) (Sum.inr j) - L (Sum.inl β) (Sum.inr j))
  let cV2X := κ * ((L (Sum.inl α) (Sum.inr j) - L (Sum.inl β) (Sum.inr j)) / m j -
    (L (Sum.inl α) (Sum.inr l) - L (Sum.inl β) (Sum.inr l)) / m l)
  cV1X * cUV2 + cV2X * cUV1

private lemma tendsto_inv_sq_setIntegral_w3PairCovBracket_smul {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    (κ : ℝ) (α β j l : Fin N) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ ^ 2 * ∫ u in Set.Ioi (0 : ℝ),
        w3PairCovBracket m κ (stationaryCov m M (τ • T)) (stationaryCov m M (τ • T))
          (stationaryLagCov m M ζ (τ • T) u) α β j l)
      (𝓝[>] 0) (𝓝 (∫ u in Set.Ioi (0 : ℝ), w3ZeroLimitIntegrand m M ζ T κ α β j l u)) := by
  let C := stationaryCov m M T
  let L (u : ℝ) := stationaryLagCov m M ζ T u
  let cUY (u : ℝ) := κ * ((L u (Sum.inr α) (Sum.inl j) - L u (Sum.inr α) (Sum.inl l)) / m α +
    (L u (Sum.inr β) (Sum.inl j) - L u (Sum.inr β) (Sum.inl l)) / m β)
  let cV1V2 : ℝ := C (Sum.inr j) (Sum.inr j) / m j - C (Sum.inr j) (Sum.inr l) / m l
  let cUV1 (u : ℝ) := L u (Sum.inr α) (Sum.inr j) / m α + L u (Sum.inr β) (Sum.inr j) / m β
  let cUV2 (u : ℝ) :=
    (L u (Sum.inr α) (Sum.inr j) / m j - L u (Sum.inr α) (Sum.inr l) / m l) / m α +
    (L u (Sum.inr β) (Sum.inr j) / m j - L u (Sum.inr β) (Sum.inr l) / m l) / m β
  let cV1X (u : ℝ) := κ * (L u (Sum.inl α) (Sum.inr j) - L u (Sum.inl β) (Sum.inr j))
  let cV1Y : ℝ := κ * (C (Sum.inr j) (Sum.inl j) - C (Sum.inr j) (Sum.inl l))
  let cV2X (u : ℝ) := κ * ((L u (Sum.inl α) (Sum.inr j) - L u (Sum.inl β) (Sum.inr j)) / m j -
    (L u (Sum.inl α) (Sum.inr l) - L u (Sum.inl β) (Sum.inr l)) / m l)
  let cV2Y : ℝ := κ * ((C (Sum.inr j) (Sum.inl j) - C (Sum.inr j) (Sum.inl l)) / m j -
    (C (Sum.inr l) (Sum.inl j) - C (Sum.inr l) (Sum.inl l)) / m l)
  let vX : ℝ := κ ^ 2 * (C (Sum.inl α) (Sum.inl α) - 2 * C (Sum.inl α) (Sum.inl β) +
    C (Sum.inl β) (Sum.inl β))
  let vY : ℝ := κ ^ 2 * (C (Sum.inl j) (Sum.inl j) - 2 * C (Sum.inl j) (Sum.inl l) +
    C (Sum.inl l) (Sum.inl l))
  let cXY (u : ℝ) := κ ^ 2 * (L u (Sum.inl α) (Sum.inl j) - L u (Sum.inl α) (Sum.inl l) -
    L u (Sum.inl β) (Sum.inl j) + L u (Sum.inl β) (Sum.inl l))
  let f (τ u : ℝ) : ℝ := τ⁻¹ ^ 2 * w3PairCovBracket m κ (stationaryCov m M (τ • T))
    (stationaryCov m M (τ • T)) (stationaryLagCov m M ζ (τ • T) u) α β j l
  have hscale (τ u : ℝ) :
      w3PairCovBracket m κ (stationaryCov m M (τ • T)) (stationaryCov m M (τ • T))
        (stationaryLagCov m M ζ (τ • T) u) α β j l =
      sinCosCubeCovBracket 0 (τ * cUY u) (τ * cV1V2) (τ * cUV1 u) (τ * cUV2 u)
        (τ * cV1X u) (τ * cV1Y) (τ * cV2X u) (τ * cV2Y) (τ * vX) (τ * vY) (τ * cXY u) := by
    have hsp := w3PairCovBracket_apply m κ (stationaryCov m M (τ • T))
      (stationaryCov m M (τ • T)) (stationaryLagCov m M ζ (τ • T) u) α β j l
    rw [hsp]
    simp only [stationaryCov_smul_T, stationaryLagCov_smul_T,
      Matrix.smul_apply, smul_eq_mul, C, L, cUY, cV1V2, cUV1, cUV2, cV1X, cV1Y, cV2X, cV2Y,
      vX, vY, cXY]
    have hc0 (a b : Fin N) : stationaryCov m M T (Sum.inr a) (Sum.inl b) = 0 := by
      simp [stationaryCov_apply]
    simp only [hc0, mul_zero, sub_zero, zero_div, add_zero]
    congr 1 <;> ring
  have hC0 : cV1Y = 0 ∧ cV2Y = 0 := by
    have hc0 (a b : Fin N) : C (Sum.inr a) (Sum.inl b) = 0 := by simp [C, stationaryCov_apply]
    simp [cV1Y, cV2Y, hc0]
  have hrew (τ u : ℝ) (hτ : τ ≠ 0) :
      τ⁻¹ ^ 2 * sinCosCubeCovBracket 0 (τ * cUY u) (τ * cV1V2) (τ * cUV1 u) (τ * cUV2 u)
        (τ * cV1X u) (τ * 0) (τ * cV2X u) (τ * 0) (τ * vX) (τ * vY) (τ * cXY u) =
      (1 / 2 : ℝ) * (cV1X u * cUV2 u + cV2X u * cUV1 u) *
          (Real.exp (-τ * ((vX + 2 * cXY u + vY) / 2)) +
            Real.exp (-τ * ((vX - 2 * cXY u + vY) / 2))) +
        (1 / 2 : ℝ) * (cUY u * cV1V2) *
          (Real.exp (-τ * ((vX + 2 * cXY u + vY) / 2)) -
            Real.exp (-τ * ((vX - 2 * cXY u + vY) / 2))) -
        (1 / 2 : ℝ) * τ * (cUY u * cV1X u * cV2X u *
          (Real.exp (-τ * ((vX + 2 * cXY u + vY) / 2)) -
            Real.exp (-τ * ((vX - 2 * cXY u + vY) / 2)))) := by
    simp only [sinCosCubeCovBracket_apply, mul_zero, zero_add, add_zero, sub_zero, zero_mul]
    rw [show -(τ * vX + 2 * (τ * cXY u) + τ * vY) / 2 = -τ * ((vX + 2 * cXY u + vY) / 2) by ring,
      show -(τ * vX - 2 * (τ * cXY u) + τ * vY) / 2 = -τ * ((vX - 2 * cXY u + vY) / 2) by ring]
    field_simp [hτ]; ring
  obtain ⟨K, δ, hK_pos, hδ_pos, _, _, hbd_lag, _⟩ := exists_ou_decay_bounds hm hM hζ hT
  have hC_bd (x y : Fin N ⊕ Fin N) : |C x y| ≤ K := by
    have h0 : L 0 x y = C x y := by
      dsimp only [L, C]
      rw [stationaryLagCov_apply, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul]
    have h1 := hbd_lag 0 le_rfl x y
    rw [show stationaryLagCov m M ζ T 0 x y = C x y from h0, mul_zero, Real.exp_zero, mul_one] at h1
    exact h1
  let minvαβ : ℝ := |(m α)⁻¹| + |(m β)⁻¹|
  let minvjl : ℝ := |(m j)⁻¹| + |(m l)⁻¹|
  let B : ℝ := (2 * |κ| * K) * (minvαβ * minvjl * K) + (2 * |κ| * minvjl * K) * (minvαβ * K) +
    (2 * |κ| * minvαβ * K) * (minvjl * K) +
    (2 * |κ| * minvαβ * K) * (2 * |κ| * K) * (2 * |κ| * minvjl * K)
  let bound (u : ℝ) : ℝ := B * Real.exp (-δ * u)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ_pos) 0).const_mul B
  have hf_meas (τ : ℝ) (_ : τ ∈ Set.Ioc (0 : ℝ) 1) :
      AEStronglyMeasurable (f τ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hc : Continuous (f τ) :=
      Continuous.mul continuous_const (continuous_w3PairCovBracket_of_cts m κ
        (Ftt := fun _ ↦ stationaryCov m M (τ • T))
        (Fss := fun _ ↦ stationaryCov m M (τ • T))
        (fun _ _ ↦ continuous_const) (fun _ _ ↦ continuous_const)
        (continuous_stationaryLagCov m M ζ (τ • T)) α β j l)
    exact hc.aestronglyMeasurable.restrict
  have hf_bound (τ : ℝ) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) :
      |f τ u| ≤ bound u := by
    dsimp only [f]
    rw [hscale τ u, hC0.1, hC0.2, hrew τ u hτ.1.ne']
    have hge := stationary_pair_sin_cov_nonneg hm hM hζ hT hu.le α β j l
    have hκ2 : 0 ≤ κ ^ 2 := sq_nonneg κ
    have hp : 0 ≤ (vX + 2 * cXY u + vY) / 2 := by
      dsimp only [vX, vY, cXY, C, L]; linarith [mul_nonneg hκ2 hge.2.2.2]
    have hm_nn : 0 ≤ (vX - 2 * cXY u + vY) / 2 := by
      dsimp only [vX, vY, cXY, C, L]; linarith [mul_nonneg hκ2 hge.2.2.1]
    have hep : Real.exp (-τ * ((vX + 2 * cXY u + vY) / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hτ.1, hp])
    have hem : Real.exp (-τ * ((vX - 2 * cXY u + vY) / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hτ.1, hm_nn])
    have hsum_exp : |Real.exp (-τ * ((vX + 2 * cXY u + vY) / 2)) +
        Real.exp (-τ * ((vX - 2 * cXY u + vY) / 2))| ≤ 2 :=
      (abs_add_le _ _).trans (by
        rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; linarith)
    have hsub_exp : |Real.exp (-τ * ((vX + 2 * cXY u + vY) / 2)) -
        Real.exp (-τ * ((vX - 2 * cXY u + vY) / 2))| ≤ 2 := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by
        rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; linarith)
    have hL_bd (x y : Fin N ⊕ Fin N) : |L u x y| ≤ K * Real.exp (-δ * u) :=
      hbd_lag u (Set.mem_Ioi.mp hu).le x y
    have heu : Real.exp (-δ * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hu, hδ_pos])
    have hL_bd1 (x y : Fin N ⊕ Fin N) : |L u x y| ≤ K :=
      (hL_bd x y).trans (mul_le_of_le_one_right hK_pos.le heu)
    have hUY : |cUY u| ≤ 2 * |κ| * minvαβ * K * Real.exp (-δ * u) := by
      dsimp only [cUY, minvαβ]; rw [abs_mul]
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
    have hV1V2 : |cV1V2| ≤ minvjl * K := by
      dsimp only [cV1V2, minvjl]; simp only [div_eq_mul_inv]
      calc |C (Sum.inr j) (Sum.inr j) * (m j)⁻¹ - C (Sum.inr j) (Sum.inr l) * (m l)⁻¹|
          ≤ |C (Sum.inr j) (Sum.inr j)| * |(m j)⁻¹| + |C (Sum.inr j) (Sum.inr l)| * |(m l)⁻¹| :=
            (abs_sub _ _).trans_eq (by simp only [abs_mul])
        _ ≤ K * |(m j)⁻¹| + K * |(m l)⁻¹| := by gcongr; exacts [hC_bd _ _, hC_bd _ _]
        _ = _ := by ring
    have hUV1 : |cUV1 u| ≤ minvαβ * K * Real.exp (-δ * u) := by
      dsimp only [cUV1, minvαβ]; simp only [div_eq_mul_inv]
      calc |L u (Sum.inr α) (Sum.inr j) * (m α)⁻¹ + L u (Sum.inr β) (Sum.inr j) * (m β)⁻¹|
          ≤ |L u (Sum.inr α) (Sum.inr j)| * |(m α)⁻¹| +
            |L u (Sum.inr β) (Sum.inr j)| * |(m β)⁻¹| :=
            (abs_add_le _ _).trans_eq (by simp only [abs_mul])
        _ ≤ (K * Real.exp (-δ * u)) * |(m α)⁻¹| + (K * Real.exp (-δ * u)) * |(m β)⁻¹| := by
            gcongr; exacts [hL_bd _ _, hL_bd _ _]
        _ = _ := by ring
    have hUV2 : |cUV2 u| ≤ minvαβ * minvjl * K * Real.exp (-δ * u) := by
      have ha (a : Fin N) : |(L u (Sum.inr a) (Sum.inr j) / m j -
          L u (Sum.inr a) (Sum.inr l) / m l) / m a| ≤
          |(m a)⁻¹| * (minvjl * K * Real.exp (-δ * u)) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simp only [div_eq_mul_inv, minvjl]
        calc |L u (Sum.inr a) (Sum.inr j) * (m j)⁻¹ - L u (Sum.inr a) (Sum.inr l) * (m l)⁻¹|
            ≤ |L u (Sum.inr a) (Sum.inr j)| * |(m j)⁻¹| +
              |L u (Sum.inr a) (Sum.inr l)| * |(m l)⁻¹| :=
              (abs_sub _ _).trans_eq (by simp only [abs_mul])
          _ ≤ (K * Real.exp (-δ * u)) * |(m j)⁻¹| + (K * Real.exp (-δ * u)) * |(m l)⁻¹| := by
              gcongr; exacts [hL_bd _ _, hL_bd _ _]
          _ = _ := by ring
      dsimp only [cUV2]
      exact (abs_add_le _ _).trans ((add_le_add (ha α) (ha β)).trans_eq (by dsimp [minvαβ]; ring))
    have hV1X : |cV1X u| ≤ 2 * |κ| * K := by
      dsimp only [cV1X]; rw [abs_mul]
      have h1 : |L u (Sum.inl α) (Sum.inr j) - L u (Sum.inl β) (Sum.inr j)| ≤ 2 * K := by
        linarith [abs_sub (L u (Sum.inl α) (Sum.inr j)) (L u (Sum.inl β) (Sum.inr j)),
          hL_bd1 (Sum.inl α) (Sum.inr j), hL_bd1 (Sum.inl β) (Sum.inr j)]
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg κ)).trans_eq (by ring)
    have hV2X : |cV2X u| ≤ 2 * |κ| * minvjl * K := by
      dsimp only [cV2X, minvjl]; rw [abs_mul]
      have ha (a : Fin N) : |(L u (Sum.inl α) (Sum.inr a) - L u (Sum.inl β) (Sum.inr a)) / m a| ≤
          |(m a)⁻¹| * (2 * K) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [hL_bd1 (Sum.inl α) (Sum.inr a), hL_bd1 (Sum.inl β) (Sum.inr a)]))
          (abs_nonneg _)
      have hdiff : |(L u (Sum.inl α) (Sum.inr j) - L u (Sum.inl β) (Sum.inr j)) / m j -
          (L u (Sum.inl α) (Sum.inr l) - L u (Sum.inl β) (Sum.inr l)) / m l| ≤
          |(m j)⁻¹| * (2 * K) + |(m l)⁻¹| * (2 * K) :=
        (abs_sub _ _).trans (add_le_add (ha j) (ha l))
      exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg κ)).trans_eq (by ring)
    have hsub : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y ↦ by
      rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have ht1 : |(1 / 2 : ℝ) * (cV1X u * cUV2 u + cV2X u * cUV1 u) *
        (Real.exp (-τ * ((vX + 2 * cXY u + vY) / 2)) +
          Real.exp (-τ * ((vX - 2 * cXY u + vY) / 2)))| ≤
        ((2 * |κ| * K) * (minvαβ * minvjl * K) + (2 * |κ| * minvjl * K) * (minvαβ * K)) *
          Real.exp (-δ * u) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hm1 : |cV1X u * cUV2 u + cV2X u * cUV1 u| ≤
          ((2 * |κ| * K) * (minvαβ * minvjl * K) + (2 * |κ| * minvjl * K) * (minvαβ * K)) *
            Real.exp (-δ * u) := by
        calc |cV1X u * cUV2 u + cV2X u * cUV1 u|
            ≤ |cV1X u| * |cUV2 u| + |cV2X u| * |cUV1 u| :=
              (abs_add_le _ _).trans_eq (by simp only [abs_mul])
          _ ≤ (2 * |κ| * K) * (minvαβ * minvjl * K * Real.exp (-δ * u)) +
                (2 * |κ| * minvjl * K) * (minvαβ * K * Real.exp (-δ * u)) := by gcongr
          _ = _ := by ring
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hm1 (by norm_num)) hsum_exp
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |(1 / 2 : ℝ) * (cUY u * cV1V2) *
        (Real.exp (-τ * ((vX + 2 * cXY u + vY) / 2)) -
          Real.exp (-τ * ((vX - 2 * cXY u + vY) / 2)))| ≤
        (2 * |κ| * minvαβ * K) * (minvjl * K) * Real.exp (-δ * u) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hUY hV1V2 (abs_nonneg _)
        (by positivity)) (by norm_num)) hsub_exp (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht3 : |(1 / 2 : ℝ) * τ * (cUY u * cV1X u * cV2X u *
        (Real.exp (-τ * ((vX + 2 * cXY u + vY) / 2)) -
          Real.exp (-τ * ((vX - 2 * cXY u + vY) / 2))))| ≤
        (2 * |κ| * minvαβ * K) * (2 * |κ| * K) * (2 * |κ| * minvjl * K) * Real.exp (-δ * u) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_pos hτ.1]
      have hmul : (1 / 2 : ℝ) * τ * (|cUY u| * |cV1X u| * |cV2X u| *
          |Real.exp (-τ * ((vX + 2 * cXY u + vY) / 2)) -
            Real.exp (-τ * ((vX - 2 * cXY u + vY) / 2))|) ≤
          (1 / 2 : ℝ) * 1 * ((2 * |κ| * minvαβ * K * Real.exp (-δ * u)) *
            (2 * |κ| * K) * (2 * |κ| * minvjl * K) * 2) := by
        gcongr; exact hτ.2
      exact hmul.trans_eq (by ring)
    exact (hsub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
      ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by dsimp [bound, B]; ring)))
  have hf_lim (u : ℝ) (_ : u ∈ Set.Ioi (0 : ℝ)) :
      Tendsto (fun τ : ℝ ↦ f τ u) (𝓝[>] 0) (𝓝 (w3ZeroLimitIntegrand m M ζ T κ α β j l u)) := by
    let aPlus := (vX + 2 * cXY u + vY) / 2
    let aMin := (vX - 2 * cXY u + vY) / 2
    have hexp_lim (a : ℝ) : Tendsto (fun τ : ℝ ↦ Real.exp (-τ * a)) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous fun τ : ℝ ↦ Real.exp (-τ * a) :=
        Real.continuous_exp.comp (continuous_neg.mul continuous_const)
      have h0 : Tendsto (fun τ : ℝ ↦ Real.exp (-τ * a)) (𝓝 0) (𝓝 1) := by
        simpa using hcont.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun τ : ℝ ↦ (1 / 2 : ℝ) * (cV1X u * cUV2 u + cV2X u * cUV1 u) *
        (Real.exp (-τ * aPlus) + Real.exp (-τ * aMin))) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * (cV1X u * cUV2 u + cV2X u * cUV1 u) * (1 + 1))) :=
      ((hexp_lim aPlus).add (hexp_lim aMin)).const_mul _
    have h2 : Tendsto (fun τ : ℝ ↦ (1 / 2 : ℝ) * (cUY u * cV1V2) *
        (Real.exp (-τ * aPlus) - Real.exp (-τ * aMin))) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * (cUY u * cV1V2) * (1 - 1))) :=
      ((hexp_lim aPlus).sub (hexp_lim aMin)).const_mul _
    have h3 : Tendsto (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ * (cUY u * cV1X u * cV2X u *
        (Real.exp (-τ * aPlus) - Real.exp (-τ * aMin)))) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * 0 * (cUY u * cV1X u * cV2X u * (1 - 1)))) :=
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul (1 / 2 : ℝ)).mul
        (((hexp_lim aPlus).sub (hexp_lim aMin)).const_mul _)
    have hsum : Tendsto (fun τ : ℝ ↦
        (1 / 2 : ℝ) * (cV1X u * cUV2 u + cV2X u * cUV1 u) *
          (Real.exp (-τ * aPlus) + Real.exp (-τ * aMin)) +
        (1 / 2 : ℝ) * (cUY u * cV1V2) *
          (Real.exp (-τ * aPlus) - Real.exp (-τ * aMin)) -
        (1 / 2 : ℝ) * τ * (cUY u * cV1X u * cV2X u *
          (Real.exp (-τ * aPlus) - Real.exp (-τ * aMin)))) (𝓝[>] 0)
        (𝓝 (w3ZeroLimitIntegrand m M ζ T κ α β j l u)) := by
      have hlim_eq : (1 / 2 : ℝ) * (cV1X u * cUV2 u + cV2X u * cUV1 u) * (1 + 1) +
          (1 / 2 : ℝ) * (cUY u * cV1V2) * (1 - 1) -
          (1 / 2 : ℝ) * 0 * (cUY u * cV1X u * cV2X u * (1 - 1)) =
          w3ZeroLimitIntegrand m M ζ T κ α β j l u := by
        dsimp only [w3ZeroLimitIntegrand, cV1X, cUV2, cV2X, cUV1, L]; ring
      rw [← hlim_eq]
      exact (h1.add h2).sub h3
    refine hsum.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ ?_)
    dsimp only [f]
    rw [hscale τ u, hC0.1, hC0.2, hrew τ u hτ.ne']
  have hdct :=
    tendsto_setIntegral_Ioi_nhdsWithin_zero_of_dominated hbound_int hf_meas hf_bound hf_lim
  refine hdct.congr fun τ ↦ ?_
  dsimp only [f]
  rw [integral_const_mul]

private lemma lagCov_w3_inl_inr_zero {N : ℕ} (m M ζ T : Fin N → ℝ) (u : ℝ) {a b : Fin N}
    (hab : a ≠ b) : stationaryLagCov m M ζ T u (Sum.inl a) (Sum.inr b) = 0 :=
  stationaryLagCov_diff_site_eq_zero m M ζ T u (by simpa using hab)

private lemma lagCov_w3_inr_inr_zero {N : ℕ} (m M ζ T : Fin N → ℝ) (u : ℝ) {a b : Fin N}
    (hab : a ≠ b) : stationaryLagCov m M ζ T u (Sum.inr a) (Sum.inr b) = 0 :=
  stationaryLagCov_diff_site_eq_zero m M ζ T u (by simpa using hab)

private lemma integral_w3ZeroLimitIntegrand {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    (κ : ℝ) {α β : Fin N} (hαβ : α < β) {j l : Fin N} (hlj : l ≠ j) :
    ∫ u in Set.Ioi (0 : ℝ), w3ZeroLimitIntegrand m M ζ T κ α β j l u =
      if j = α then
        if l = β then
          κ * (-(1 / m β ^ 2) * sylvesterSiteSol m M ζ T α β 1 1 0 1 +
            (1 / (m α * m β)) * sylvesterSiteSol m M ζ T β α 1 1 0 1)
        else 0
      else if j = β then
        if l = α then
          -κ * (-(1 / m α ^ 2) * sylvesterSiteSol m M ζ T β α 1 1 0 1 +
            (1 / (m β * m α)) * sylvesterSiteSol m M ζ T α β 1 1 0 1)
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
      have heq : w3ZeroLimitIntegrand m M ζ T κ α β α β = fun u : ℝ ↦
          (2 * κ / m α ^ 2) * (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α) *
            stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α)) +
          κ * (-(1 / m β ^ 2) * (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α) *
              stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β)) +
            (1 / (m α * m β)) * (stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β) *
              stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α))) := by
        ext u; dsimp only [w3ZeroLimitIntegrand]
        simp only [lagCov_w3_inl_inr_zero m M ζ T u hne_αβ,
          lagCov_w3_inl_inr_zero m M ζ T u hne_αβ.symm,
          lagCov_w3_inr_inr_zero m M ζ T u hne_αβ,
          lagCov_w3_inr_inr_zero m M ζ T u hne_αβ.symm]
        ring
      have hI1 : IntegrableOn (fun u : ℝ ↦ (2 * κ / m α ^ 2) *
          (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α) *
            stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α))) (Set.Ioi 0) :=
        (hi _ _ _ _).const_mul _
      have hI2a : IntegrableOn (fun u : ℝ ↦ -(1 / m β ^ 2) *
          (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α) *
            stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β))) (Set.Ioi 0) :=
        (hi _ _ _ _).const_mul _
      have hI2b : IntegrableOn (fun u : ℝ ↦ (1 / (m α * m β)) *
          (stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β) *
            stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α))) (Set.Ioi 0) :=
        (hi _ _ _ _).const_mul _
      have hI2c : IntegrableOn (fun u : ℝ ↦ -(1 / m β ^ 2) *
          (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α) *
            stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β)) +
          (1 / (m α * m β)) * (stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β) *
            stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α))) (Set.Ioi 0) :=
        hI2a.add hI2b
      have hI2 : IntegrableOn (fun u : ℝ ↦ κ * (-(1 / m β ^ 2) *
          (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α) *
            stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β)) +
          (1 / (m α * m β)) * (stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β) *
            stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α)))) (Set.Ioi 0) :=
        hI2c.const_mul _
      rw [heq]; dsimp only
      rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul, integral_add hI2a hI2b,
        integral_const_mul, integral_const_mul, hs, hs, hs]
      simp only [Sum.elim_inl, Sum.elim_inr, id_eq, and_self, ↓reduceIte,
        sylvesterSiteSol_same_11_01 T hm hM hζ α, mul_zero, zero_add]
    · rw [ite_eq_right hlβ]
      have hlα : l ≠ α := hlj
      have heq : w3ZeroLimitIntegrand m M ζ T κ α β α l = fun u : ℝ ↦
          (2 * κ / m α ^ 2) * (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α) *
            stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α)) := by
        ext u; dsimp only [w3ZeroLimitIntegrand]
        simp only [lagCov_w3_inl_inr_zero m M ζ T u hne_αβ.symm,
          lagCov_w3_inr_inr_zero m M ζ T u hne_αβ.symm,
          lagCov_w3_inl_inr_zero m M ζ T u hlα.symm,
          lagCov_w3_inl_inr_zero m M ζ T u (Ne.symm hlβ),
          lagCov_w3_inr_inr_zero m M ζ T u hlα.symm,
          lagCov_w3_inr_inr_zero m M ζ T u (Ne.symm hlβ)]
        ring
      rw [heq, integral_const_mul, hs]
      simp only [Sum.elim_inl, Sum.elim_inr, id_eq, and_self, ↓reduceIte,
        sylvesterSiteSol_same_11_01 T hm hM hζ α, mul_zero]
  · rw [ite_eq_right hjα]
    by_cases hjβ : j = β
    · subst j
      rw [ite_eq_left rfl]
      by_cases hlα : l = α
      · subst l
        rw [ite_eq_left rfl]
        have heq : w3ZeroLimitIntegrand m M ζ T κ α β β α = fun u : ℝ ↦
            -(2 * κ / m β ^ 2) * (stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β) *
              stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β)) +
            (-κ) * (-(1 / m α ^ 2) * (stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β) *
                stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α)) +
              (1 / (m β * m α)) * (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α) *
                stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β))) := by
          ext u; dsimp only [w3ZeroLimitIntegrand]
          simp only [lagCov_w3_inl_inr_zero m M ζ T u hne_αβ,
            lagCov_w3_inl_inr_zero m M ζ T u hne_αβ.symm,
            lagCov_w3_inr_inr_zero m M ζ T u hne_αβ,
            lagCov_w3_inr_inr_zero m M ζ T u hne_αβ.symm]
          ring
        have hI1 : IntegrableOn (fun u : ℝ ↦ -(2 * κ / m β ^ 2) *
            (stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β) *
              stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β))) (Set.Ioi 0) :=
          (hi _ _ _ _).const_mul _
        have hI2a : IntegrableOn (fun u : ℝ ↦ -(1 / m α ^ 2) *
            (stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β) *
              stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α))) (Set.Ioi 0) :=
          (hi _ _ _ _).const_mul _
        have hI2b : IntegrableOn (fun u : ℝ ↦ (1 / (m β * m α)) *
            (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α) *
              stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β))) (Set.Ioi 0) :=
          (hi _ _ _ _).const_mul _
        have hI2c : IntegrableOn (fun u : ℝ ↦ -(1 / m α ^ 2) *
            (stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β) *
              stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α)) +
            (1 / (m β * m α)) * (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α) *
              stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β))) (Set.Ioi 0) :=
          hI2a.add hI2b
        have hI2 : IntegrableOn (fun u : ℝ ↦ (-κ) * (-(1 / m α ^ 2) *
            (stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β) *
              stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr α)) +
            (1 / (m β * m α)) * (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr α) *
              stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β)))) (Set.Ioi 0) :=
          hI2c.const_mul _
        rw [heq]; dsimp only
        rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul, integral_add hI2a hI2b,
          integral_const_mul, integral_const_mul, hs, hs, hs]
        simp only [Sum.elim_inl, Sum.elim_inr, id_eq, and_self, ↓reduceIte,
          sylvesterSiteSol_same_11_01 T hm hM hζ β, mul_zero, zero_add]
      · rw [ite_eq_right hlα]
        have hlβ : l ≠ β := hlj
        have heq : w3ZeroLimitIntegrand m M ζ T κ α β β l = fun u : ℝ ↦
            -(2 * κ / m β ^ 2) * (stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr β) *
              stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr β)) := by
          ext u; dsimp only [w3ZeroLimitIntegrand]
          simp only [lagCov_w3_inl_inr_zero m M ζ T u hne_αβ,
            lagCov_w3_inr_inr_zero m M ζ T u hne_αβ,
            lagCov_w3_inl_inr_zero m M ζ T u (Ne.symm hlα),
            lagCov_w3_inl_inr_zero m M ζ T u hlβ.symm,
            lagCov_w3_inr_inr_zero m M ζ T u (Ne.symm hlα),
            lagCov_w3_inr_inr_zero m M ζ T u hlβ.symm]
          ring
        rw [heq, integral_const_mul, hs]
        simp only [Sum.elim_inl, Sum.elim_inr, id_eq, and_self, ↓reduceIte,
          sylvesterSiteSol_same_11_01 T hm hM hζ β, mul_zero]
    · rw [ite_eq_right hjβ]
      have heq : w3ZeroLimitIntegrand m M ζ T κ α β j l = fun _ : ℝ ↦ 0 := by
        ext u; dsimp only [w3ZeroLimitIntegrand]
        simp only [lagCov_w3_inl_inr_zero m M ζ T u (Ne.symm hjα),
          lagCov_w3_inl_inr_zero m M ζ T u (Ne.symm hjβ),
          lagCov_w3_inr_inr_zero m M ζ T u (Ne.symm hjα),
          lagCov_w3_inr_inr_zero m M ζ T u (Ne.symm hjβ)]
        ring
      rw [heq, integral_zero]

/-- **Low-temperature limit of `-⟨Ω; ∫ W₃⟩₀` (Eq. (34), `\label{eq:W3rotorTpeq}`, corrected)**:
as `τ → 0⁺`, `τ⁻¹ * w3FluxStationary m M ζ (τ • T) lam κ α → fluxW3Lim m M ζ T lam κ α`. -/
theorem tendsto_inv_mul_w3FluxStationary_smul {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 < T j)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ * w3FluxStationary m M ζ (τ • T) lam κ α)
      (𝓝[>] 0) (𝓝 (fluxW3Lim m M ζ T lam κ α)) := by
  have hT_nn : ∀ j, 0 ≤ T j := fun j ↦ (hT j).le
  let limSum : ℝ := ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 3 / (4 * ζ j * m j * T j)) *
      ∫ u in Set.Ioi (0 : ℝ), w3ZeroLimitIntegrand m M ζ T κ α β j l u
  have hlim : Tendsto (fun τ : ℝ ↦ τ⁻¹ * w3FluxStationary m M ζ (τ • T) lam κ α)
      (𝓝[>] 0) (𝓝 limSum) := by
    have ht0 : Tendsto (fun τ : ℝ ↦ ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N,
        ∑ l ∈ Finset.univ.erase j, (lam α β * lam j l * κ ^ 3 / (4 * ζ j * m j * T j)) *
          (τ⁻¹ ^ 2 * ∫ u in Set.Ioi (0 : ℝ), w3PairCovBracket m κ
            (stationaryCov m M (τ • T)) (stationaryCov m M (τ • T))
            (stationaryLagCov m M ζ (τ • T) u) α β j l)) (𝓝[>] 0) (𝓝 limSum) :=
      tendsto_finsetSum _ fun β _ ↦ tendsto_finsetSum _ fun j _ ↦
        tendsto_finsetSum _ fun l _ ↦
          (tendsto_inv_sq_setIntegral_w3PairCovBracket_smul hm hM hζ hT_nn κ α β j l).const_mul _
    refine ht0.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun τ (hτ : 0 < τ) ↦ ?_)
    simp only [w3FluxStationary_apply, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    field_simp [hτ.ne']
  suffices h_eq : limSum = fluxW3Lim m M ζ T lam κ α by rwa [← h_eq]
  have her (β : Fin N) : (Finset.univ.erase β).erase α = (Finset.univ.erase α).erase β := by
    ext l; simp only [Finset.mem_erase]; tauto
  dsimp only [limSum]
  rw [fluxW3Lim_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hlt : α < β := (Finset.mem_filter.mp hβ).2
  have hαβ : α ≠ β := ne_of_lt hlt
  let g (j : Fin N) : ℝ := ∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 3 / (4 * ζ j * m j * T j)) *
      ∫ u in Set.Ioi (0 : ℝ), w3ZeroLimitIntegrand m M ζ T κ α β j l u
  change ∑ j : Fin N, g j = _
  have hg0 : ∑ j ∈ (Finset.univ.erase α).erase β, g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun l hl ↦ by
      have hjα : j ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hjβ : j ≠ β := (Finset.mem_erase.mp hj).1
      rw [integral_w3ZeroLimitIntegrand hm hM hζ κ hlt (Finset.mem_erase.mp hl).1,
        ite_eq_right hjα, ite_eq_right hjβ, mul_zero]
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ α),
    ← Finset.add_sum_erase (Finset.univ.erase α) g
      (Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩), hg0, add_zero]
  have hgα : g α = (lam α β ^ 2 * κ ^ 3 / (4 * ζ α * m α * T α)) *
      (κ * (-(1 / m β ^ 2) * sylvesterSiteSol m M ζ T α β 1 1 0 1 +
        (1 / (m α * m β)) * sylvesterSiteSol m M ζ T β α 1 1 0 1)) := by
    dsimp only [g]
    rw [← Finset.add_sum_erase (Finset.univ.erase α) _
      (Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩),
      integral_w3ZeroLimitIntegrand hm hM hζ κ hlt hαβ.symm, ite_eq_left rfl, ite_eq_left rfl,
      Finset.sum_eq_zero (fun l hl ↦ by
        have hlα : l ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hlβ : l ≠ β := (Finset.mem_erase.mp hl).1
        rw [integral_w3ZeroLimitIntegrand hm hM hζ κ hlt hlα, ite_eq_left rfl, ite_eq_right hlβ,
          mul_zero]), add_zero]
    ring
  have hgβ : g β = (lam α β * lam β α * κ ^ 3 / (4 * ζ β * m β * T β)) *
      (-κ * (-(1 / m α ^ 2) * sylvesterSiteSol m M ζ T β α 1 1 0 1 +
        (1 / (m β * m α)) * sylvesterSiteSol m M ζ T α β 1 1 0 1)) := by
    dsimp only [g]
    rw [← Finset.add_sum_erase (Finset.univ.erase β) _
      (Finset.mem_erase.mpr ⟨hαβ, Finset.mem_univ α⟩), her β,
      integral_w3ZeroLimitIntegrand hm hM hζ κ hlt hαβ, ite_eq_right hαβ.symm, ite_eq_left rfl,
      ite_eq_left rfl, Finset.sum_eq_zero (fun l hl ↦ by
        have hlα : l ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hlβ : l ≠ β := (Finset.mem_erase.mp hl).1
        rw [integral_w3ZeroLimitIntegrand hm hM hζ κ hlt hlβ, ite_eq_right hαβ.symm,
          ite_eq_left rfl, ite_eq_right hlα, mul_zero]), add_zero]
  have hD := (denomD_pos (hm α) (hm β) (hM α) (hM β) (hζ α) (hζ β)).ne'
  rw [hgα, hgβ, sylvesterSiteSol_cross_11_01_sub T hm hM hζ α β,
    sylvesterSiteSol_cross_11_01_sub T hm hM hζ β α, denomD_symm]
  field_simp [(hm α).ne', (hm β).ne', (hζ α).ne', (hζ β).ne', (hT α).ne', (hT β).ne', hD]
  ring

/-- **Erratum #4e (`κ⁴` vs `1 / κ` scaling in Eq. (34))**:
the paper's `1 / κ` prefactor in Eq. (34) (`eq:W3rotorTpeq`, `2023-09-06.tex:391`) differs from the
true `κ⁴` scaling on a non-degenerate `N = 2` chain with unequal oscillator frequencies (`κ = 2`).
-/
theorem not_fluxW3Lim_inv_kappa_eq34 :
    let m : Fin 2 → ℝ := ![1, 2]
    let M : Fin 2 → ℝ := ![2, 1]
    let ζ : Fin 2 → ℝ := ![1, 2]
    let T : Fin 2 → ℝ := ![2, 1]
    let lam : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
    let κ : ℝ := 2
    let paperW3 : ℝ :=
      -∑ β ∈ Finset.univ.filter ((0 : Fin 2) < ·),
        (lam 0 β / (2 * m 0 * m β * κ)) * (M 0 / m 0 - M β / m β) *
          (1 / denomD m M ζ 0 β) * (lam β 0 * T 0 / ζ β + lam 0 β * T β / ζ 0)
    (∀ j, 0 < m j) ∧ (∀ j, 0 < M j) ∧ (∀ j, 0 < ζ j) ∧ (∀ j, 0 < T j) ∧
      fluxW3Lim m M ζ T lam κ 0 ≠ paperW3 := by
  intro m M ζ T lam κ paperW3
  have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ j : Fin 2, 0 < (![a, b] : Fin 2 → ℝ) j :=
    fun ha hb j ↦ by fin_cases j <;> simpa
  refine ⟨hpos one_pos two_pos, hpos two_pos one_pos, hpos one_pos two_pos,
    hpos two_pos one_pos, ?_⟩
  have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
  have hD : denomD m M ζ 0 1 = 63 / 4 := by
    simp only [denomD_apply, m, M, ζ, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  simp only [fluxW3Lim_apply, paperW3, hf0, Finset.sum_singleton, hD, m, M, ζ, T, lam, κ,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end W3LowTempLimit

end

end

end Papers.arxiv_2309_03328
