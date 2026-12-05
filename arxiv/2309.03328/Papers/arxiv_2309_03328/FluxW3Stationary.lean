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
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stationary `t → ∞` Limit of `-⟨Ω; ∫ W₃⟩₀`

Dominated-convergence proof that `w3FluxFinite m M ζ T lam κ α t → w3FluxStationary m M ζ T lam κ α`
as `t → ∞` (`arXiv:2309.03328v1`, Section 2).
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal Topology Matrix

public section

noncomputable section

section W3StationaryLimit

private def w3PairBracketZeroUX {N : ℕ} (m : Fin N → ℝ) (κ : ℝ)
    (Ctt Css Cts : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (α β j l : Fin N) : ℝ :=
  sinCosCubeCovBracket 0
    (κ * ((Cts (Sum.inr α) (Sum.inl j) - Cts (Sum.inr α) (Sum.inl l)) / m α +
      (Cts (Sum.inr β) (Sum.inl j) - Cts (Sum.inr β) (Sum.inl l)) / m β))
    (Css (Sum.inr j) (Sum.inr j) / m j - Css (Sum.inr j) (Sum.inr l) / m l)
    (Cts (Sum.inr α) (Sum.inr j) / m α + Cts (Sum.inr β) (Sum.inr j) / m β)
    ((Cts (Sum.inr α) (Sum.inr j) / m j - Cts (Sum.inr α) (Sum.inr l) / m l) / m α +
      (Cts (Sum.inr β) (Sum.inr j) / m j - Cts (Sum.inr β) (Sum.inr l) / m l) / m β)
    (κ * (Cts (Sum.inl α) (Sum.inr j) - Cts (Sum.inl β) (Sum.inr j)))
    (κ * (Css (Sum.inr j) (Sum.inl j) - Css (Sum.inr j) (Sum.inl l)))
    (κ * ((Cts (Sum.inl α) (Sum.inr j) - Cts (Sum.inl β) (Sum.inr j)) / m j -
      (Cts (Sum.inl α) (Sum.inr l) - Cts (Sum.inl β) (Sum.inr l)) / m l))
    (κ * ((Css (Sum.inr j) (Sum.inl j) - Css (Sum.inr j) (Sum.inl l)) / m j -
      (Css (Sum.inr l) (Sum.inl j) - Css (Sum.inr l) (Sum.inl l)) / m l))
    (κ ^ 2 * (Ctt (Sum.inl α) (Sum.inl α) - 2 * Ctt (Sum.inl α) (Sum.inl β) +
      Ctt (Sum.inl β) (Sum.inl β)))
    (κ ^ 2 * (Css (Sum.inl j) (Sum.inl j) - 2 * Css (Sum.inl j) (Sum.inl l) +
      Css (Sum.inl l) (Sum.inl l)))
    (κ ^ 2 * (Cts (Sum.inl α) (Sum.inl j) - Cts (Sum.inl α) (Sum.inl l) -
      Cts (Sum.inl β) (Sum.inl j) + Cts (Sum.inl β) (Sum.inl l)))

private lemma continuous_w3PairBracketZeroUX_of_cts {N : ℕ} {γ : Type*} [TopologicalSpace γ]
    (m : Fin N → ℝ) (κ : ℝ)
    {Ftt Fss Fts : γ → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (htt : ∀ x y, Continuous fun a ↦ Ftt a x y)
    (hss : ∀ x y, Continuous fun a ↦ Fss a x y)
    (hts : ∀ x y, Continuous fun a ↦ Fts a x y)
    (α β j l : Fin N) :
    Continuous fun r ↦ w3PairBracketZeroUX m κ (Ftt r) (Fss r) (Fts r) α β j l := by
  rw [continuous_iff_continuousAt]
  intro r
  dsimp only [w3PairBracketZeroUX]
  exact tendsto_sinCosCubeCovBracket tendsto_const_nhds
    (((((hts _ _).continuousAt.sub (hts _ _).continuousAt).div_const _).add
      (((hts _ _).continuousAt.sub (hts _ _).continuousAt).div_const _)).const_mul κ)
    (((hss _ _).continuousAt.div_const _).sub ((hss _ _).continuousAt.div_const _))
    (((hts _ _).continuousAt.div_const _).add ((hts _ _).continuousAt.div_const _))
    (((((hts _ _).continuousAt.div_const _).sub
        ((hts _ _).continuousAt.div_const _)).div_const _).add
      ((((hts _ _).continuousAt.div_const _).sub
        ((hts _ _).continuousAt.div_const _)).div_const _))
    (((hts _ _).continuousAt.sub (hts _ _).continuousAt).const_mul κ)
    (((hss _ _).continuousAt.sub (hss _ _).continuousAt).const_mul κ)
    (((((hts _ _).continuousAt.sub (hts _ _).continuousAt).div_const _).sub
      (((hts _ _).continuousAt.sub (hts _ _).continuousAt).div_const _)).const_mul κ)
    (((((hss _ _).continuousAt.sub (hss _ _).continuousAt).div_const _).sub
      (((hss _ _).continuousAt.sub (hss _ _).continuousAt).div_const _)).const_mul κ)
    ((((htt _ _).continuousAt.sub ((htt _ _).continuousAt.const_mul 2)).add
      (htt _ _).continuousAt).const_mul (κ ^ 2))
    ((((hss _ _).continuousAt.sub ((hss _ _).continuousAt.const_mul 2)).add
      (hss _ _).continuousAt).const_mul (κ ^ 2))
    (((((hts _ _).continuousAt.sub (hts _ _).continuousAt).sub
      (hts _ _).continuousAt).add (hts _ _).continuousAt).const_mul (κ ^ 2))

private lemma tendsto_integral_w3PairCovBracket {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    (κ : ℝ) (α β j l : Fin N) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ),
        w3PairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
          (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l)
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ),
        w3PairCovBracket m κ (stationaryCov m M T) (stationaryCov m M T)
          (stationaryLagCov m M ζ T u) α β j l)) := by
  obtain ⟨K, δ, hK_pos, hδ_pos, hbd_two, hbd_same, _, hbd_off⟩ :=
    exists_ou_decay_bounds hm hM hζ hT
  let g (t u : ℝ) : ℝ :=
    w3PairBracketZeroUX m κ (ouSameTimeCov m M ζ T t.toNNReal)
      (ouSameTimeCov m M ζ T (t - u).toNNReal)
      (NormedSpace.exp (-u • driftMatrix m M ζ) * ouSameTimeCov m M ζ T (t - u).toNNReal)
      α β j l
  let g_lim (u : ℝ) : ℝ :=
    w3PairCovBracket m κ (stationaryCov m M T) (stationaryCov m M T)
      (stationaryLagCov m M ζ T u) α β j l
  let minvαβ : ℝ := |(m α)⁻¹| + |(m β)⁻¹|
  let minvjl : ℝ := |(m j)⁻¹| + |(m l)⁻¹|
  let B₀ : ℝ := (2 * |κ| * minvαβ * K) * (minvjl * K) +
    (4 * |κ| * K) * (minvαβ * minvjl * K) +
    (4 * |κ| * minvjl * K) * (minvαβ * K) +
    (2 * |κ| * minvαβ * K) * (4 * |κ| * K) * (4 * |κ| * minvjl * K)
  have hB₀ : 0 ≤ B₀ := by positivity
  let bound (u : ℝ) : ℝ := B₀ * Real.exp (-δ * u)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ_pos) 0).const_mul B₀
  have hg_cont (t : ℝ) : Continuous (g t) := by
    have hc_cov (x y : Fin N ⊕ Fin N) :
        Continuous fun u : ℝ ↦ ouSameTimeCov m M ζ T (t - u).toNNReal x y :=
      (continuous_ouSameTimeCov_entry_any m M ζ T x y).comp (continuous_const.sub continuous_id)
    have hc_covM : Continuous fun u : ℝ ↦ ouSameTimeCov m M ζ T (t - u).toNNReal :=
      continuous_pi fun a ↦ continuous_pi fun b ↦ hc_cov a b
    have hc_ker (x y : Fin N ⊕ Fin N) : Continuous fun u : ℝ ↦
        (NormedSpace.exp (-u • driftMatrix m M ζ) *
          ouSameTimeCov m M ζ T (t - u).toNNReal) x y :=
      (continuous_apply y).comp ((continuous_apply x).comp
        (((Matrix.continuous_exp_smul _).comp continuous_neg).matrix_mul hc_covM))
    exact continuous_w3PairBracketZeroUX_of_cts m κ
      (Ftt := fun _ ↦ ouSameTimeCov m M ζ T t.toNNReal) (fun _ _ ↦ continuous_const)
      hc_cov hc_ker α β j l
  have hg_meas (t : ℝ) (_ : 0 ≤ t) :
      AEStronglyMeasurable (g t) (volume.restrict (Set.Ioc 0 t)) :=
    (hg_cont t).aestronglyMeasurable.restrict
  have hg_bound (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) t) :
      |g t u| ≤ bound u := by
    let t' : ℝ≥0 := t.toNNReal
    let s' : ℝ≥0 := (t - u).toNNReal
    have ht' : (t' : ℝ) = t := Real.coe_toNNReal t ht
    have hs' : (s' : ℝ) = t - u := Real.coe_toNNReal (t - u) (sub_nonneg.mpr hu.2)
    have hst : s' ≤ t' := NNReal.coe_le_coe.mp (by rw [ht', hs']; linarith [hu.1])
    have htwo : NormedSpace.exp (-u • driftMatrix m M ζ) * ouSameTimeCov m M ζ T s' =
        ouTwoTimeCov m M ζ T t' s' := by
      rw [ouTwoTimeCov_apply, ite_eq_left_iff.mpr fun h ↦ absurd hst h, ht', hs',
        show t - (t - u) = u by ring]
    have hge := ou_pair_sin_cov_nonneg m M ζ T t' s' α β j l
    have hκ2 : 0 ≤ κ ^ 2 := sq_nonneg κ
    dsimp only [g, w3PairBracketZeroUX]
    rw [htwo]
    have hbd0 := abs_sinCosCubeCovBracket_le
      (cUX := 0)
      (cUY := κ * ((ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl l)) / m α +
        (ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl l)) / m β))
      (cV1V2 := ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr j) / m j -
        ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr l) / m l)
      (cUV1 := ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inr j) / m α +
        ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inr j) / m β)
      (cUV2 := (ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inr j) / m j -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inr l) / m l) / m α +
        (ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inr j) / m j -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inr l) / m l) / m β)
      (cV1X := κ * (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inr j) -
        ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inr j)))
      (cV1Y := κ * (ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl j) -
        ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl l)))
      (cV2X := κ * ((ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inr j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inr j)) / m j -
        (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inr l) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inr l)) / m l))
      (cV2Y := κ * ((ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl j) -
          ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl l)) / m j -
        (ouSameTimeCov m M ζ T s' (Sum.inr l) (Sum.inl j) -
          ouSameTimeCov m M ζ T s' (Sum.inr l) (Sum.inl l)) / m l))
      (vX := κ ^ 2 * (ouSameTimeCov m M ζ T t' (Sum.inl α) (Sum.inl α) -
        2 * ouSameTimeCov m M ζ T t' (Sum.inl α) (Sum.inl β) +
        ouSameTimeCov m M ζ T t' (Sum.inl β) (Sum.inl β)))
      (vY := κ ^ 2 * (ouSameTimeCov m M ζ T s' (Sum.inl j) (Sum.inl j) -
        2 * ouSameTimeCov m M ζ T s' (Sum.inl j) (Sum.inl l) +
        ouSameTimeCov m M ζ T s' (Sum.inl l) (Sum.inl l)))
      (cXY := κ ^ 2 * (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl j) -
        ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl l) -
        ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inl j) +
        ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inl l)))
      (mul_nonneg hκ2 hge.1) (mul_nonneg hκ2 hge.2.1)
      (by nlinarith [hge.2.2.2, hκ2]) (by nlinarith [hge.2.2.1, hκ2])
    have heu : Real.exp (-δ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1, hδ_pos])
    have hts_eq : (t' : ℝ) - (s' : ℝ) = u := by rw [ht', hs']; ring
    have htwo_bd (x y : Fin N ⊕ Fin N) :
        |ouTwoTimeCov m M ζ T t' s' x y| ≤ K * Real.exp (-δ * u) := by
      simpa only [hts_eq] using hbd_two t' s' hst x y
    have htwo_bd1 (x y : Fin N ⊕ Fin N) : |ouTwoTimeCov m M ζ T t' s' x y| ≤ K :=
      (htwo_bd x y).trans (mul_le_of_le_one_right hK_pos.le heu)
    have hUY : |κ * ((ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl l)) / m α +
        (ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl l)) / m β)| ≤
        2 * |κ| * minvαβ * K * Real.exp (-δ * u) := by
      rw [abs_mul]
      have ha : |(ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl l)) / m α| ≤
          |(m α)⁻¹| * (2 * (K * Real.exp (-δ * u))) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [htwo_bd (Sum.inr α) (Sum.inl j), htwo_bd (Sum.inr α) (Sum.inl l)]))
          (abs_nonneg _)
      have hb : |(ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl l)) / m β| ≤
          |(m β)⁻¹| * (2 * (K * Real.exp (-δ * u))) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [htwo_bd (Sum.inr β) (Sum.inl j), htwo_bd (Sum.inr β) (Sum.inl l)]))
          (abs_nonneg _)
      calc |κ| * |_ + _| ≤ |κ| * (|_| + |_|) := mul_le_mul_of_nonneg_left (abs_add_le _ _)
            (abs_nonneg _)
        _ ≤ |κ| * (|(m α)⁻¹| * (2 * (K * Real.exp (-δ * u))) +
              |(m β)⁻¹| * (2 * (K * Real.exp (-δ * u)))) := by gcongr
        _ = 2 * |κ| * minvαβ * K * Real.exp (-δ * u) := by dsimp [minvαβ]; ring
    have hV1V2 : |ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr j) / m j -
        ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr l) / m l| ≤ minvjl * K := by
      simp only [div_eq_mul_inv, minvjl]
      calc |ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr j) * (m j)⁻¹ -
            ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr l) * (m l)⁻¹|
          ≤ |ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr j) * (m j)⁻¹| +
            |ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr l) * (m l)⁻¹| := abs_sub _ _
        _ ≤ K * |(m j)⁻¹| + K * |(m l)⁻¹| := by
            rw [abs_mul, abs_mul]; gcongr; exacts [hbd_same _ _ _, hbd_same _ _ _]
        _ = _ := by ring
    have hUV1 : |ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inr j) / m α +
        ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inr j) / m β| ≤
        minvαβ * K * Real.exp (-δ * u) := by
      simp only [div_eq_mul_inv, minvαβ]
      calc |ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inr j) * (m α)⁻¹ +
            ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inr j) * (m β)⁻¹|
          ≤ |ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inr j)| * |(m α)⁻¹| +
            |ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inr j)| * |(m β)⁻¹| :=
            (abs_add_le _ _).trans_eq (by simp only [abs_mul])
        _ ≤ (K * Real.exp (-δ * u)) * |(m α)⁻¹| + (K * Real.exp (-δ * u)) * |(m β)⁻¹| := by
            gcongr; exacts [htwo_bd _ _, htwo_bd _ _]
        _ = _ := by ring
    have hUV2 : |(ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inr j) / m j -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inr l) / m l) / m α +
        (ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inr j) / m j -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inr l) / m l) / m β| ≤
        minvαβ * minvjl * K * Real.exp (-δ * u) := by
      have ha (a : Fin N) : |(ouTwoTimeCov m M ζ T t' s' (Sum.inr a) (Sum.inr j) / m j -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr a) (Sum.inr l) / m l) / m a| ≤
          |(m a)⁻¹| * (minvjl * K * Real.exp (-δ * u)) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simp only [div_eq_mul_inv, minvjl]
        calc |ouTwoTimeCov m M ζ T t' s' (Sum.inr a) (Sum.inr j) * (m j)⁻¹ -
              ouTwoTimeCov m M ζ T t' s' (Sum.inr a) (Sum.inr l) * (m l)⁻¹|
            ≤ |ouTwoTimeCov m M ζ T t' s' (Sum.inr a) (Sum.inr j)| * |(m j)⁻¹| +
              |ouTwoTimeCov m M ζ T t' s' (Sum.inr a) (Sum.inr l)| * |(m l)⁻¹| :=
              (abs_sub _ _).trans_eq (by simp only [abs_mul])
          _ ≤ (K * Real.exp (-δ * u)) * |(m j)⁻¹| + (K * Real.exp (-δ * u)) * |(m l)⁻¹| := by
              gcongr; exacts [htwo_bd _ _, htwo_bd _ _]
          _ = _ := by ring
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ ≤ |(m α)⁻¹| * (minvjl * K * Real.exp (-δ * u)) +
              |(m β)⁻¹| * (minvjl * K * Real.exp (-δ * u)) := add_le_add (ha α) (ha β)
        _ = minvαβ * minvjl * K * Real.exp (-δ * u) := by dsimp [minvαβ]; ring
    have hV1X : |κ * (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inr j) -
        ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inr j))| ≤ 2 * |κ| * K := by
      rw [abs_mul]
      have h1 : |ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inr j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inr j)| ≤ 2 * K := by
        linarith [abs_sub (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inr j))
          (ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inr j)),
          htwo_bd1 (Sum.inl α) (Sum.inr j), htwo_bd1 (Sum.inl β) (Sum.inr j)]
      calc |κ| * |_ - _| ≤ |κ| * (2 * K) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = 2 * |κ| * K := by ring
    have hV1Y : |κ * (ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl j) -
        ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl l))| ≤ 2 * |κ| * K := by
      rw [abs_mul]
      have h1 : |ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl j) -
          ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl l)| ≤ 2 * K := by
        linarith [abs_sub (ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl j))
          (ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl l)),
          hbd_same s' (Sum.inr j) (Sum.inl j), hbd_same s' (Sum.inr j) (Sum.inl l)]
      calc |κ| * |_ - _| ≤ |κ| * (2 * K) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = 2 * |κ| * K := by ring
    have hV2X : |κ * ((ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inr j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inr j)) / m j -
        (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inr l) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inr l)) / m l)| ≤
        2 * |κ| * minvjl * K := by
      rw [abs_mul]
      have ha (a : Fin N) : |(ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inr a) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inr a)) / m a| ≤ |(m a)⁻¹| * (2 * K) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [htwo_bd1 (Sum.inl α) (Sum.inr a), htwo_bd1 (Sum.inl β) (Sum.inr a)]))
          (abs_nonneg _)
      calc |κ| * |_ - _| ≤ |κ| * (|_| + |_|) := mul_le_mul_of_nonneg_left (abs_sub _ _)
            (abs_nonneg _)
        _ ≤ |κ| * (|(m j)⁻¹| * (2 * K) + |(m l)⁻¹| * (2 * K)) := by gcongr; exacts [ha j, ha l]
        _ = 2 * |κ| * minvjl * K := by dsimp [minvjl]; ring
    have hV2Y : |κ * ((ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl j) -
          ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl l)) / m j -
        (ouSameTimeCov m M ζ T s' (Sum.inr l) (Sum.inl j) -
          ouSameTimeCov m M ζ T s' (Sum.inr l) (Sum.inl l)) / m l)| ≤
        2 * |κ| * minvjl * K := by
      rw [abs_mul]
      have ha (a : Fin N) : |(ouSameTimeCov m M ζ T s' (Sum.inr a) (Sum.inl j) -
          ouSameTimeCov m M ζ T s' (Sum.inr a) (Sum.inl l)) / m a| ≤ |(m a)⁻¹| * (2 * K) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [hbd_same s' (Sum.inr a) (Sum.inl j), hbd_same s' (Sum.inr a) (Sum.inl l)]))
          (abs_nonneg _)
      calc |κ| * |_ - _| ≤ |κ| * (|_| + |_|) := mul_le_mul_of_nonneg_left (abs_sub _ _)
            (abs_nonneg _)
        _ ≤ |κ| * (|(m j)⁻¹| * (2 * K) + |(m l)⁻¹| * (2 * K)) := by gcongr; exacts [ha j, ha l]
        _ = 2 * |κ| * minvjl * K := by dsimp [minvjl]; ring
    refine hbd0.trans ?_
    simp only [abs_zero, zero_add, zero_mul, add_zero]
    refine (add_le_add (add_le_add (add_le_add
      (mul_le_mul hUY hV1V2 (abs_nonneg _) (by positivity))
      (mul_le_mul (add_le_add hV1X hV1Y) hUV2 (abs_nonneg _) (by positivity)))
      (mul_le_mul (add_le_add hV2X hV2Y) hUV1 (abs_nonneg _) (by positivity)))
      (mul_le_mul (mul_le_mul hUY (add_le_add hV1X hV1Y) (by positivity) (by positivity))
        (add_le_add hV2X hV2Y) (by positivity) (by positivity))).trans_eq ?_
    dsimp [bound, B₀]; ring
  have hg_lim (u : ℝ) (_ : 0 < u) : Tendsto (fun t : ℝ ↦ g t u) atTop (𝓝 (g_lim u)) := by
    have ht_nn : Tendsto (fun t : ℝ ↦ t.toNNReal) atTop atTop :=
      NNReal.tendsto_coe_atTop.mp (tendsto_atTop_mono (fun t ↦ le_max_left t 0) tendsto_id)
    have htu_nn : Tendsto (fun t : ℝ ↦ (t - u).toNNReal) atTop atTop :=
      NNReal.tendsto_coe_atTop.mp (tendsto_atTop_atTop.mpr fun b ↦
        ⟨b + u, fun t ht ↦ (by linarith : b ≤ t - u).trans (le_max_left _ _)⟩)
    have htt (x y : Fin N ⊕ Fin N) :
        Tendsto (fun t : ℝ ↦ ouSameTimeCov m M ζ T t.toNNReal x y) atTop
          (𝓝 (stationaryCov m M T x y)) :=
      ((continuous_apply_apply x y).continuousAt.tendsto.comp
        (tendsto_ouSameTimeCov_atTop hm hM hζ hT)).comp ht_nn
    have hss (x y : Fin N ⊕ Fin N) :
        Tendsto (fun t : ℝ ↦ ouSameTimeCov m M ζ T (t - u).toNNReal x y) atTop
          (𝓝 (stationaryCov m M T x y)) :=
      ((continuous_apply_apply x y).continuousAt.tendsto.comp
        (tendsto_ouSameTimeCov_atTop hm hM hζ hT)).comp htu_nn
    have hts (x y : Fin N ⊕ Fin N) :
        Tendsto (fun t : ℝ ↦ (NormedSpace.exp (-u • driftMatrix m M ζ) *
            ouSameTimeCov m M ζ T (t - u).toNNReal) x y)
          atTop (𝓝 (stationaryLagCov m M ζ T u x y)) := by
      rw [stationaryLagCov_apply]
      exact (continuous_apply y).continuousAt.tendsto.comp
        ((continuous_apply x).continuousAt.tendsto.comp
          ((continuous_const.matrix_mul continuous_id).continuousAt.tendsto.comp
            ((tendsto_ouSameTimeCov_atTop hm hM hζ hT).comp htu_nn)))
    have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 (κ *
        ((stationaryCov m M T (Sum.inr α) (Sum.inl α) -
            stationaryCov m M T (Sum.inr α) (Sum.inl β)) / m α +
          (stationaryCov m M T (Sum.inr β) (Sum.inl α) -
            stationaryCov m M T (Sum.inr β) (Sum.inl β)) / m β))) := by
      simp [stationaryCov_apply]
    have hg_eq : g_lim u = sinCosCubeCovBracket
        (κ * ((stationaryCov m M T (Sum.inr α) (Sum.inl α) -
            stationaryCov m M T (Sum.inr α) (Sum.inl β)) / m α +
          (stationaryCov m M T (Sum.inr β) (Sum.inl α) -
            stationaryCov m M T (Sum.inr β) (Sum.inl β)) / m β))
        (κ * ((stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl j) -
            stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl l)) / m α +
          (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl j) -
            stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl l)) / m β))
        (stationaryCov m M T (Sum.inr j) (Sum.inr j) / m j -
          stationaryCov m M T (Sum.inr j) (Sum.inr l) / m l)
        (stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr j) / m α +
          stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr j) / m β)
        ((stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr j) / m j -
            stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inr l) / m l) / m α +
          (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr j) / m j -
            stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inr l) / m l) / m β)
        (κ * (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr j) -
          stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr j)))
        (κ * (stationaryCov m M T (Sum.inr j) (Sum.inl j) -
          stationaryCov m M T (Sum.inr j) (Sum.inl l)))
        (κ * ((stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr j) -
            stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr j)) / m j -
          (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inr l) -
            stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inr l)) / m l))
        (κ * ((stationaryCov m M T (Sum.inr j) (Sum.inl j) -
            stationaryCov m M T (Sum.inr j) (Sum.inl l)) / m j -
          (stationaryCov m M T (Sum.inr l) (Sum.inl j) -
            stationaryCov m M T (Sum.inr l) (Sum.inl l)) / m l))
        (κ ^ 2 * (stationaryCov m M T (Sum.inl α) (Sum.inl α) -
          2 * stationaryCov m M T (Sum.inl α) (Sum.inl β) +
          stationaryCov m M T (Sum.inl β) (Sum.inl β)))
        (κ ^ 2 * (stationaryCov m M T (Sum.inl j) (Sum.inl j) -
          2 * stationaryCov m M T (Sum.inl j) (Sum.inl l) +
          stationaryCov m M T (Sum.inl l) (Sum.inl l)))
        (κ ^ 2 * (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl j) -
          stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl l) -
          stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl j) +
          stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl l))) :=
      w3PairCovBracket_apply _ _ _ _ _ _ _ _ _
    rw [hg_eq]
    dsimp only [g, w3PairBracketZeroUX]
    exact tendsto_sinCosCubeCovBracket h0
      (((((hts _ _).sub (hts _ _)).div_const _).add
        (((hts _ _).sub (hts _ _)).div_const _)).const_mul κ)
      (((hss _ _).div_const _).sub ((hss _ _).div_const _))
      (((hts _ _).div_const _).add ((hts _ _).div_const _))
      (((((hts _ _).div_const _).sub ((hts _ _).div_const _)).div_const _).add
        ((((hts _ _).div_const _).sub ((hts _ _).div_const _)).div_const _))
      (((hts _ _).sub (hts _ _)).const_mul κ)
      (((hss _ _).sub (hss _ _)).const_mul κ)
      (((((hts _ _).sub (hts _ _)).div_const _).sub
        (((hts _ _).sub (hts _ _)).div_const _)).const_mul κ)
      (((((hss _ _).sub (hss _ _)).div_const _).sub
        (((hss _ _).sub (hss _ _)).div_const _)).const_mul κ)
      ((((htt _ _).sub ((htt _ _).const_mul 2)).add (htt _ _)).const_mul (κ ^ 2))
      ((((hss _ _).sub ((hss _ _).const_mul 2)).add (hss _ _)).const_mul (κ ^ 2))
      (((((hts _ _).sub (hts _ _)).sub (hts _ _)).add (hts _ _)).const_mul (κ ^ 2))
  have hmain := tendsto_integral_Ioc_sub_left_of_dominated hbound_int hg_meas hg_bound hg_lim
  have hdiff_zero : Tendsto (fun t : ℝ≥0 ↦
      (∫ s in (0 : ℝ)..(t : ℝ),
        w3PairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
          (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l) -
        ∫ s in (0 : ℝ)..(t : ℝ), g (t : ℝ) ((t : ℝ) - s)) atTop (𝓝 0) := by
    let cUX (t : ℝ≥0) : ℝ := κ *
      ((ouSameTimeCov m M ζ T t (Sum.inr α) (Sum.inl α) -
          ouSameTimeCov m M ζ T t (Sum.inr α) (Sum.inl β)) / m α +
        (ouSameTimeCov m M ζ T t (Sum.inr β) (Sum.inl α) -
          ouSameTimeCov m M ζ T t (Sum.inr β) (Sum.inl β)) / m β)
    let C_ux : ℝ := 2 * |κ| * minvαβ * K
    let C_diff : ℝ := C_ux * (2 * (minvjl * K) + (2 * |κ| * K) * (2 * |κ| * minvjl * K) +
      (4 * |κ| * K) * (4 * |κ| * minvjl * K))
    have hcUX_bd (t : ℝ≥0) : |cUX t| ≤ C_ux * Real.exp (-δ * (2 * (t : ℝ))) := by
      dsimp only [cUX, C_ux, minvαβ]; rw [abs_mul]
      have ha : |(ouSameTimeCov m M ζ T t (Sum.inr α) (Sum.inl α) -
          ouSameTimeCov m M ζ T t (Sum.inr α) (Sum.inl β)) / m α| ≤
          |(m α)⁻¹| * (2 * (K * Real.exp (-δ * (2 * (t : ℝ))))) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [hbd_off t α α, hbd_off t α β])) (abs_nonneg _)
      have hb : |(ouSameTimeCov m M ζ T t (Sum.inr β) (Sum.inl α) -
          ouSameTimeCov m M ζ T t (Sum.inr β) (Sum.inl β)) / m β| ≤
          |(m β)⁻¹| * (2 * (K * Real.exp (-δ * (2 * (t : ℝ))))) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [hbd_off t β α, hbd_off t β β])) (abs_nonneg _)
      calc |κ| * |_ + _| ≤ |κ| * (|_| + |_|) := mul_le_mul_of_nonneg_left (abs_add_le _ _)
            (abs_nonneg _)
        _ ≤ |κ| * (|(m α)⁻¹| * (2 * (K * Real.exp (-δ * (2 * (t : ℝ))))) +
              |(m β)⁻¹| * (2 * (K * Real.exp (-δ * (2 * (t : ℝ)))))) := by gcongr
        _ = (2 * |κ| * (|(m α)⁻¹| + |(m β)⁻¹|) * K) * Real.exp (-δ * (2 * (t : ℝ))) := by ring
    have hg_int (t : ℝ≥0) : IntervalIntegrable (fun s : ℝ ↦ g (t : ℝ) ((t : ℝ) - s))
        volume 0 (t : ℝ) :=
      ((hg_cont (t : ℝ)).comp (continuous_const.sub continuous_id)).intervalIntegrable 0 (t : ℝ)
    have hpt_bd (t : ℝ≥0) : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        ‖w3PairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
            (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l - g (t : ℝ) ((t : ℝ) - s)‖ ≤
          C_diff * Real.exp (-2 * δ * (t : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      let s' : ℝ≥0 := s.toNNReal
      have hs' : (s' : ℝ) = s := Real.coe_toNNReal s hs.1
      have hs't : s' ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hts_nn : 0 ≤ (t : ℝ) - (s' : ℝ) := by rw [hs']; linarith [hs.2]
      have htwo_s : NormedSpace.exp (-((t : ℝ) - s) • driftMatrix m M ζ) *
          ouSameTimeCov m M ζ T ((t : ℝ) - ((t : ℝ) - s)).toNNReal =
          ouTwoTimeCov m M ζ T t s' := by
        rw [show (t : ℝ) - ((t : ℝ) - s) = s by ring, ouTwoTimeCov_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd hs't h, hs']
      have hg_rew : g (t : ℝ) ((t : ℝ) - s) = w3PairBracketZeroUX m κ (ouSameTimeCov m M ζ T t)
          (ouSameTimeCov m M ζ T s') (ouTwoTimeCov m M ζ T t s') α β j l := by
        dsimp only [g]
        rw [Real.toNNReal_coe, htwo_s, show ((t : ℝ) - ((t : ℝ) - s)).toNNReal = s' from by
          rw [show (t : ℝ) - ((t : ℝ) - s) = s by ring]]
      have hge := ou_pair_sin_cov_nonneg m M ζ T t s' α β j l
      have hκ2 : 0 ≤ κ ^ 2 := sq_nonneg κ
      rw [Real.norm_eq_abs, hg_rew, show s.toNNReal = s' from rfl, w3PairCovBracket_apply]
      dsimp only [w3PairBracketZeroUX]
      have hsub := abs_sinCosCubeCovBracket_sub_zero_cUX_le
        (cUX := cUX t)
        (cUY := κ * ((ouTwoTimeCov m M ζ T t s' (Sum.inr α) (Sum.inl j) -
            ouTwoTimeCov m M ζ T t s' (Sum.inr α) (Sum.inl l)) / m α +
          (ouTwoTimeCov m M ζ T t s' (Sum.inr β) (Sum.inl j) -
            ouTwoTimeCov m M ζ T t s' (Sum.inr β) (Sum.inl l)) / m β))
        (cV1V2 := ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr j) / m j -
          ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr l) / m l)
        (cUV1 := ouTwoTimeCov m M ζ T t s' (Sum.inr α) (Sum.inr j) / m α +
          ouTwoTimeCov m M ζ T t s' (Sum.inr β) (Sum.inr j) / m β)
        (cUV2 := (ouTwoTimeCov m M ζ T t s' (Sum.inr α) (Sum.inr j) / m j -
            ouTwoTimeCov m M ζ T t s' (Sum.inr α) (Sum.inr l) / m l) / m α +
          (ouTwoTimeCov m M ζ T t s' (Sum.inr β) (Sum.inr j) / m j -
            ouTwoTimeCov m M ζ T t s' (Sum.inr β) (Sum.inr l) / m l) / m β)
        (cV1X := κ * (ouTwoTimeCov m M ζ T t s' (Sum.inl α) (Sum.inr j) -
          ouTwoTimeCov m M ζ T t s' (Sum.inl β) (Sum.inr j)))
        (cV1Y := κ * (ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl j) -
          ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl l)))
        (cV2X := κ * ((ouTwoTimeCov m M ζ T t s' (Sum.inl α) (Sum.inr j) -
            ouTwoTimeCov m M ζ T t s' (Sum.inl β) (Sum.inr j)) / m j -
          (ouTwoTimeCov m M ζ T t s' (Sum.inl α) (Sum.inr l) -
            ouTwoTimeCov m M ζ T t s' (Sum.inl β) (Sum.inr l)) / m l))
        (cV2Y := κ * ((ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl j) -
            ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl l)) / m j -
          (ouSameTimeCov m M ζ T s' (Sum.inr l) (Sum.inl j) -
            ouSameTimeCov m M ζ T s' (Sum.inr l) (Sum.inl l)) / m l))
        (vX := κ ^ 2 * (ouSameTimeCov m M ζ T t (Sum.inl α) (Sum.inl α) -
          2 * ouSameTimeCov m M ζ T t (Sum.inl α) (Sum.inl β) +
          ouSameTimeCov m M ζ T t (Sum.inl β) (Sum.inl β)))
        (vY := κ ^ 2 * (ouSameTimeCov m M ζ T s' (Sum.inl j) (Sum.inl j) -
          2 * ouSameTimeCov m M ζ T s' (Sum.inl j) (Sum.inl l) +
          ouSameTimeCov m M ζ T s' (Sum.inl l) (Sum.inl l)))
        (cXY := κ ^ 2 * (ouTwoTimeCov m M ζ T t s' (Sum.inl α) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t s' (Sum.inl α) (Sum.inl l) -
          ouTwoTimeCov m M ζ T t s' (Sum.inl β) (Sum.inl j) +
          ouTwoTimeCov m M ζ T t s' (Sum.inl β) (Sum.inl l)))
        (mul_nonneg hκ2 hge.1) (mul_nonneg hκ2 hge.2.1)
        (by nlinarith [hge.2.2.2, hκ2]) (by nlinarith [hge.2.2.1, hκ2])
      have he_le : Real.exp (-δ * ((t : ℝ) - (s' : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hδ_pos, hts_nn])
      have htwo1 (x y : Fin N ⊕ Fin N) : |ouTwoTimeCov m M ζ T t s' x y| ≤ K :=
        (hbd_two t s' hs't x y).trans (mul_le_of_le_one_right hK_pos.le he_le)
      have hV1V2 : |ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr j) / m j -
          ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr l) / m l| ≤ minvjl * K := by
        simp only [div_eq_mul_inv, minvjl]
        calc |ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr j) * (m j)⁻¹ -
              ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr l) * (m l)⁻¹|
            ≤ |ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr j) * (m j)⁻¹| +
              |ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inr l) * (m l)⁻¹| := abs_sub _ _
          _ ≤ K * |(m j)⁻¹| + K * |(m l)⁻¹| := by
              rw [abs_mul, abs_mul]; gcongr; exacts [hbd_same _ _ _, hbd_same _ _ _]
          _ = _ := by ring
      have hV1X : |κ * (ouTwoTimeCov m M ζ T t s' (Sum.inl α) (Sum.inr j) -
          ouTwoTimeCov m M ζ T t s' (Sum.inl β) (Sum.inr j))| ≤ 2 * |κ| * K := by
        rw [abs_mul]
        have h1 : |ouTwoTimeCov m M ζ T t s' (Sum.inl α) (Sum.inr j) -
            ouTwoTimeCov m M ζ T t s' (Sum.inl β) (Sum.inr j)| ≤ 2 * K := by
          linarith [abs_sub (ouTwoTimeCov m M ζ T t s' (Sum.inl α) (Sum.inr j))
            (ouTwoTimeCov m M ζ T t s' (Sum.inl β) (Sum.inr j)),
            htwo1 (Sum.inl α) (Sum.inr j), htwo1 (Sum.inl β) (Sum.inr j)]
        calc |κ| * |_ - _| ≤ |κ| * (2 * K) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = 2 * |κ| * K := by ring
      have hV1Y : |κ * (ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl j) -
          ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl l))| ≤ 2 * |κ| * K := by
        rw [abs_mul]
        have h1 : |ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl j) -
            ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl l)| ≤ 2 * K := by
          linarith [abs_sub (ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl j))
            (ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl l)),
            hbd_same s' (Sum.inr j) (Sum.inl j), hbd_same s' (Sum.inr j) (Sum.inl l)]
        calc |κ| * |_ - _| ≤ |κ| * (2 * K) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = 2 * |κ| * K := by ring
      have hV2X : |κ * ((ouTwoTimeCov m M ζ T t s' (Sum.inl α) (Sum.inr j) -
            ouTwoTimeCov m M ζ T t s' (Sum.inl β) (Sum.inr j)) / m j -
          (ouTwoTimeCov m M ζ T t s' (Sum.inl α) (Sum.inr l) -
            ouTwoTimeCov m M ζ T t s' (Sum.inl β) (Sum.inr l)) / m l)| ≤
          2 * |κ| * minvjl * K := by
        rw [abs_mul]
        have ha (a : Fin N) : |(ouTwoTimeCov m M ζ T t s' (Sum.inl α) (Sum.inr a) -
            ouTwoTimeCov m M ζ T t s' (Sum.inl β) (Sum.inr a)) / m a| ≤ |(m a)⁻¹| * (2 * K) := by
          rw [div_eq_mul_inv, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
            linarith [htwo1 (Sum.inl α) (Sum.inr a), htwo1 (Sum.inl β) (Sum.inr a)]))
            (abs_nonneg _)
        calc |κ| * |_ - _| ≤ |κ| * (|_| + |_|) := mul_le_mul_of_nonneg_left (abs_sub _ _)
              (abs_nonneg _)
          _ ≤ |κ| * (|(m j)⁻¹| * (2 * K) + |(m l)⁻¹| * (2 * K)) := by gcongr; exacts [ha j, ha l]
          _ = 2 * |κ| * minvjl * K := by dsimp [minvjl]; ring
      have hV2Y : |κ * ((ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl j) -
            ouSameTimeCov m M ζ T s' (Sum.inr j) (Sum.inl l)) / m j -
          (ouSameTimeCov m M ζ T s' (Sum.inr l) (Sum.inl j) -
            ouSameTimeCov m M ζ T s' (Sum.inr l) (Sum.inl l)) / m l)| ≤
          2 * |κ| * minvjl * K := by
        rw [abs_mul]
        have ha (a : Fin N) : |(ouSameTimeCov m M ζ T s' (Sum.inr a) (Sum.inl j) -
            ouSameTimeCov m M ζ T s' (Sum.inr a) (Sum.inl l)) / m a| ≤ |(m a)⁻¹| * (2 * K) := by
          rw [div_eq_mul_inv, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
            linarith [hbd_same s' (Sum.inr a) (Sum.inl j), hbd_same s' (Sum.inr a) (Sum.inl l)]))
            (abs_nonneg _)
        calc |κ| * |_ - _| ≤ |κ| * (|_| + |_|) := mul_le_mul_of_nonneg_left (abs_sub _ _)
              (abs_nonneg _)
          _ ≤ |κ| * (|(m j)⁻¹| * (2 * K) + |(m l)⁻¹| * (2 * K)) := by gcongr; exacts [ha j, ha l]
          _ = 2 * |κ| * minvjl * K := by dsimp [minvjl]; ring
      refine (hsub.trans (mul_le_mul (hcUX_bd t)
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hV1V2 (by norm_num))
            (mul_le_mul hV1Y hV2Y (abs_nonneg _) (by positivity)))
            (mul_le_mul (add_le_add hV1X hV1Y) (add_le_add hV2X hV2Y) (by positivity)
              (by positivity)))
          (by positivity) (by positivity))).trans_eq ?_
      dsimp only [C_diff]; rw [show -δ * (2 * (t : ℝ)) = -2 * δ * (t : ℝ) by ring]; ring
    have hnorm_bd (t : ℝ≥0) :
        ‖(∫ s in (0 : ℝ)..(t : ℝ), w3PairCovBracket m κ (ouSameTimeCov m M ζ T t)
            (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l) -
          ∫ s in (0 : ℝ)..(t : ℝ), g (t : ℝ) ((t : ℝ) - s)‖ ≤
          (C_diff / (2 * δ)) * ((2 * δ * (t : ℝ)) ^ 1 * Real.exp (-(2 * δ * (t : ℝ)))) := by
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_w3PairCovBracket m M ζ T κ α β j l t) (hg_int t)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s hs ↦ hpt_bd t s (Set.uIoc_subset_uIcc hs))
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg t.coe_nonneg] at hle
      refine hle.trans_eq ?_
      rw [show -(2 * δ * (t : ℝ)) = -2 * δ * (t : ℝ) by ring, pow_one]
      field_simp [hδ_pos.ne']
    have h_top : Tendsto (fun t : ℝ≥0 ↦
        (C_diff / (2 * δ)) * ((2 * δ * (t : ℝ)) ^ 1 * Real.exp (-(2 * δ * (t : ℝ)))))
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun t : ℝ≥0 ↦ 2 * δ * (t : ℝ)) atTop atTop :=
        (Tendsto.const_mul_atTop (by positivity : 0 < 2 * δ) tendsto_id).comp
          (NNReal.tendsto_coe_atTop.mpr tendsto_id)
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul).const_mul
        (C_diff / (2 * δ))
    exact squeeze_zero_norm' (.of_forall hnorm_bd) h_top
  have hadd := (hdiff_zero.add hmain).congr fun t ↦ sub_add_cancel _ _
  simpa only [zero_add, g_lim] using hadd

/-- **Stationary `t → ∞` limit of `-⟨Ω; ∫ W₃⟩₀`**:
`w3FluxFinite m M ζ T lam κ α t → w3FluxStationary m M ζ T lam κ α` as `t → ∞`. -/
theorem tendsto_w3FluxFinite_atTop {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    Tendsto (fun t : ℝ≥0 ↦ w3FluxFinite m M ζ T lam κ α t)
      atTop (𝓝 (w3FluxStationary m M ζ T lam κ α)) := by
  simp_rw [w3FluxFinite_apply, w3FluxStationary_apply]
  exact tendsto_finsetSum _ fun β _ ↦ tendsto_finsetSum _ fun j _ ↦
    tendsto_finsetSum _ fun l _ ↦
      (tendsto_integral_w3PairCovBracket hm hM hζ hT κ α β j l).const_mul _

end W3StationaryLimit

end

end

end Papers.arxiv_2309_03328
