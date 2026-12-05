module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.ApproxEigenfunctions

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.RieszTransform.Kernel
/-!
# Spectrum and Exact Resolvent Norm of $A_\Omega$ (Section 2.1)

This module proves the exact spectral characterization and resolvent norm identity for the finite
Hilbert transformation `finiteHilbertOp a b` ($A_\Omega = P_\Omega A P_\Omega^*$) on
$L^2((a, b); \mathbb{C})$ for $a < b$, completing the continuous-operator half of Proposition 2.1
(, continuous part of Eq. `\eqref{E:Res1D}`) in Section 2.1
of Martin Costabel's *Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`).

Using the local Mellin expansion and $L^2$-integrability of singular-endpoint approximate
eigenfunctions (`ApproxEigenfunctions.lean`), the hyperbolic-secant contour evaluations
(`MellinContour.lean`), and the general numerical-range resolvent bounds and self-adjointness /
numerical-range inclusion of `finiteHilbertOp a b` (`NumericalRangeResolvent.lean`), we verify via
Weyl's approximate-eigenfunction criterion that every $\mu \in (-1, 1)$ lies in the spectrum of
`finiteHilbertOp a b`. This yields `spectrum ℂ (finiteHilbertOp a b) = [-1, 1]`,
`closure (finiteHilbertOp a b).numericalRange = [-1, 1]`, and the exact resolvent norm equality
`‖(lam • 1 - A_Ω)⁻¹‖ = dist(lam, [-1, 1])⁻¹` for $\lambda \notin [-1, 1]$.

General numerical-range and resolvent bounds (`isUnit_sub_of_numericalRange_subset`,
`norm_resolvent_le_infDist_of_numericalRange_subset`, `mem_spectrum_of_approx_eigen`,
`inv_infDist_le_norm_resolvent`), properties of `wholeLineHilbertOp`, and
`isSelfAdjoint_finiteHilbertOp` / `numericalRange_finiteHilbertOp_subset` live in
`NumericalRangeResolvent.lean`; Mellin contour evaluations live in `MellinContour.lean`; and
approximate-eigenfunction asymptotics live in `ApproxEigenfunctions.lean`.

## Main declarations

- `Papers.arxiv_2303_13693.spectrum_finiteHilbertOp`,
  `Papers.arxiv_2303_13693.closure_numericalRange_finiteHilbertOp`,
  `Papers.arxiv_2303_13693.norm_resolvent_finiteHilbertOp_eq`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.1
  (, Proposition 2.1 , continuous part of
  Eq. `\eqref{E:Res1D}`): `spectrum_finiteHilbertOp`, `closure_numericalRange_finiteHilbertOp`,
  `norm_resolvent_finiteHilbertOp_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval FourierTransform Real
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2303_13693


private lemma mem_spectrum_finiteHilbertOp_of_mem_Ioo {a b μ : ℝ} (hab : a < b)
    (hμ : μ ∈ Ioo (-1 : ℝ) 1) :
    (μ : ℂ) ∈ spectrum ℂ (finiteHilbertOp a b) := by
  set γ : ℝ := Real.log ((1 + μ) / (1 - μ)) / (2 * Real.pi)
  obtain ⟨hD₀_ne, hN₀_eq⟩ := mellin_det_and_num_eq hμ
  set D₀ : ℂ := mellinIntegral (-1) (-1) 0 γ * mellinIntegral 1 1 0 γ -
    mellinIntegral (-1) 1 0 γ * mellinIntegral 1 (-1) 0 γ
  set N₀ : ℂ := mellinIntegral (-1) (-1) 0 γ * mellinIntegral 1 1 0 γ +
    mellinIntegral (-1) 1 0 γ * mellinIntegral 1 (-1) 0 γ
  let δ : ℕ → ℝ := fun n ↦ 1 / (4 * (n + 1 : ℝ))
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_le : ∀ n : ℕ, δ n ≤ 1 / 4 := fun n ↦ by
    dsimp [δ]
    have h1 : (4 : ℝ) ≤ 4 * (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact one_div_le_one_div_of_le (by norm_num) h1
  have hδ_le_eighth : ∀ n : ℕ, 1 ≤ n → δ n ≤ 1 / 8 := fun n hn ↦ by
    dsimp [δ]
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have h1 : (8 : ℝ) ≤ 4 * (n + 1 : ℝ) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h1
  have hδ_tend : Tendsto δ atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hδ_pos⟩
    have hlim : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) + 1)) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
        |>.const_mul_atTop (by norm_num)
    have hcomp : Tendsto (fun n : ℕ ↦ (4 * ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlim
    simpa [δ, one_div] using hcomp
  let c₁ : ℕ → ℂ := fun n ↦ mellinIntegral (-1) (-1) (δ n) γ
  let c₂ : ℕ → ℂ := fun n ↦ -mellinIntegral (-1) 1 (δ n) γ
  let den : ℕ → ℂ := fun n ↦
    c₁ n * mellinIntegral 1 1 (δ n) γ + c₂ n * mellinIntegral 1 (-1) (δ n) γ
  let num : ℕ → ℂ := fun n ↦
    c₁ n * mellinIntegral 1 1 (δ n) γ - c₂ n * mellinIntegral 1 (-1) (δ n) γ
  let lam : ℕ → ℂ := fun n ↦ num n / den n
  have hc₁_tend : Tendsto c₁ atTop (𝓝 (mellinIntegral (-1) (-1) 0 γ)) :=
    (tendsto_mellinIntegral_zero (c := -1) (σ := -1) (by norm_num) (by norm_num)).comp hδ_tend
  have hc₂_tend : Tendsto c₂ atTop (𝓝 (-mellinIntegral (-1) 1 0 γ)) :=
    ((tendsto_mellinIntegral_zero (c := -1) (σ := 1)
      (by norm_num) (by norm_num)).comp hδ_tend).neg
  have hden_tend : Tendsto den atTop (𝓝 D₀) := by
    have h1 : Tendsto (fun n ↦ c₁ n * mellinIntegral 1 1 (δ n) γ) atTop
        (𝓝 (mellinIntegral (-1) (-1) 0 γ * mellinIntegral 1 1 0 γ)) :=
      hc₁_tend.mul ((tendsto_mellinIntegral_zero (by norm_num) (by norm_num)).comp hδ_tend)
    have h2 : Tendsto (fun n ↦ c₂ n * mellinIntegral 1 (-1) (δ n) γ) atTop
        (𝓝 (-mellinIntegral (-1) 1 0 γ * mellinIntegral 1 (-1) 0 γ)) :=
      hc₂_tend.mul ((tendsto_mellinIntegral_zero (by norm_num) (by norm_num)).comp hδ_tend)
    simpa [den, D₀, sub_eq_add_neg, neg_mul] using h1.add h2
  have hnum_tend : Tendsto num atTop (𝓝 N₀) := by
    have h1 : Tendsto (fun n ↦ c₁ n * mellinIntegral 1 1 (δ n) γ) atTop
        (𝓝 (mellinIntegral (-1) (-1) 0 γ * mellinIntegral 1 1 0 γ)) :=
      hc₁_tend.mul ((tendsto_mellinIntegral_zero (by norm_num) (by norm_num)).comp hδ_tend)
    have h2 : Tendsto (fun n ↦ c₂ n * mellinIntegral 1 (-1) (δ n) γ) atTop
        (𝓝 (-mellinIntegral (-1) 1 0 γ * mellinIntegral 1 (-1) 0 γ)) :=
      hc₂_tend.mul ((tendsto_mellinIntegral_zero (by norm_num) (by norm_num)).comp hδ_tend)
    simpa [num, N₀, sub_eq_add_neg, neg_mul] using h1.sub h2
  have hlam_tend : Tendsto lam atTop (𝓝 (μ : ℂ)) := by
    have hdiv := hnum_tend.div hden_tend hD₀_ne
    have hval : N₀ / D₀ = (μ : ℂ) := by
      rw [hN₀_eq, mul_div_cancel_right₀ _ hD₀_ne]
    rwa [hval] at hdiv
  have hD₀_pos : 0 < ‖D₀‖ := norm_pos_iff.mpr hD₀_ne
  have hden_ev : ∀ᶠ n : ℕ in atTop, den n ≠ 0 ∧ ‖D₀‖ / 2 ≤ ‖den n‖ := by
    have hball : Metric.ball D₀ (‖D₀‖ / 2) ∈ 𝓝 D₀ := Metric.ball_mem_nhds D₀ (half_pos hD₀_pos)
    filter_upwards [hden_tend hball] with n hn
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hn
    have hsub := norm_sub_norm_le D₀ (den n)
    rw [norm_sub_rev] at hsub
    have hge : ‖D₀‖ / 2 ≤ ‖den n‖ := by
      have htri : ‖D₀‖ ≤ ‖den n‖ + ‖den n - D₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (den n) (D₀ - den n) |>.trans_eq (by
          rw [norm_sub_rev])
      linarith
    refine ⟨?_, hge⟩
    intro h0
    rw [h0, norm_zero] at hge
    linarith
  have hlam_ev : ∀ᶠ n : ℕ in atTop, ‖lam n‖ ≤ |μ| + 1 := by
    have hball : Metric.ball (μ : ℂ) 1 ∈ 𝓝 (μ : ℂ) := Metric.ball_mem_nhds _ zero_lt_one
    filter_upwards [hlam_tend hball] with n hn
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hn
    have htri := norm_sub_norm_le (lam n) (μ : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at htri
    linarith
  set M_dom := ∫ s in Ioi (0 : ℝ), mellinDomFun s
  have hM_nonneg : 0 ≤ M_dom := setIntegral_nonneg measurableSet_Ioi fun s hs ↦ by
    simp only [mellinDomFun_apply]; split_ifs <;> exact Real.rpow_nonneg hs.le _
  have hc_bound : ∀ n : ℕ, ‖c₁ n‖ ≤ M_dom ∧ ‖c₂ n‖ ≤ M_dom := fun n ↦
    ⟨norm_mellinIntegral_le_integral_dom (by norm_num) (by norm_num) (hδ_pos n).le (hδ_le n), by
      rw [norm_neg]
      exact norm_mellinIntegral_le_integral_dom (by norm_num) (by norm_num) (hδ_pos n).le (hδ_le n)⟩
  let Ψ : ℕ → L2Real := fun n ↦
    (memLp_approxFun (hδ_pos n) (hδ_le n) (a := a) (γ := γ) (c₁ := c₁ n) (c₂ := c₂ n)).toLp
      (fun x ↦ approxFun a (δ n) γ x (c₁ n) (c₂ n))
  let Φ : ℕ → L2Real := fun n ↦
    (memLp_approxFun (hδ_pos n) (hδ_le n) (a := a) (γ := γ) (c₁ := c₁ n) (c₂ := -c₂ n)).toLp
      (fun x ↦ approxFun a (δ n) γ x (c₁ n) (-c₂ n))
  have hH_eq : ∀ n : ℕ, wholeLineHilbertOp (Ψ n) = Φ n := fun n ↦
    wholeLineHilbertOp_approxFunLp (hδ_pos n) (hδ_le n)
  let outFun : ℕ → ℝ → ℂ := fun n ↦
    (Ioo a b)ᶜ.indicator (fun x ↦ approxFun a (δ n) γ x (c₁ n) (c₂ n))
  have hMemLp_out : ∀ n : ℕ, MemLp (outFun n) 2 volume := fun n ↦
    (memLp_approxFun (hδ_pos n) (hδ_le n) (a := a) (γ := γ) (c₁ := c₁ n) (c₂ := c₂ n)).indicator
      measurableSet_Ioo.compl.nullMeasurableSet
  let outLp : ℕ → L2Real := fun n ↦ (hMemLp_out n).toLp (outFun n)
  have hsplit_Ψ : ∀ n : ℕ,
      extendIntervalToL2 a b (restrictL2ToInterval a b (Ψ n)) + outLp n = Ψ n := by
    intro n
    apply Lp.ext
    have h1 := ae_extendIntervalToL2 a b (restrictL2ToInterval a b (Ψ n))
    have h2 : (restrictL2ToInterval a b (Ψ n) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
        (fun x ↦ approxFun a (δ n) γ x (c₁ n) (c₂ n)) :=
      (ae_restrictL2ToInterval a b (Ψ n)).trans
        (ae_restrict_of_ae ((memLp_approxFun (hδ_pos n) (hδ_le n) (a := a) (γ := γ)
          (c₁ := c₁ n) (c₂ := c₂ n)).coeFn_toLp))
    have h2' : ∀ᵐ x ∂volume, x ∈ Ioo a b →
        (restrictL2ToInterval a b (Ψ n) : ℝ → ℂ) x = approxFun a (δ n) γ x (c₁ n) (c₂ n) :=
      (ae_restrict_iff' measurableSet_Ioo).mp h2
    filter_upwards [Lp.coeFn_add
      (extendIntervalToL2 a b (restrictL2ToInterval a b (Ψ n))) (outLp n),
      h1, h2', (hMemLp_out n).coeFn_toLp,
      (memLp_approxFun (hδ_pos n) (hδ_le n) (a := a) (γ := γ)
        (c₁ := c₁ n) (c₂ := c₂ n)).coeFn_toLp] with x hadd hext hres hout hpsi
    rw [hadd, Pi.add_apply, hext, hout, hpsi]
    dsimp only [outFun]
    by_cases hxs : x ∈ Ioo a b
    · rw [indicator_of_mem hxs, hres hxs, indicator_of_notMem (notMem_compl_iff.mpr hxs), add_zero]
    · rw [indicator_of_notMem hxs, indicator_of_mem (mem_compl hxs), zero_add]
  have hint_out_left : IntegrableOn (fun x : ℝ ↦ (4 * M_dom) ^ 2 * (|x - a|⁻¹) ^ 2)
      (Iio (a - 1)) volume :=
    (integrableOn_inv_abs_sub_sq_Iio (a := a)).const_mul _
  have hint_out_mid : IntegrableOn (fun x : ℝ ↦ (8 * M_dom) ^ 2 * |x - a| ^ (-1 / 2 : ℝ))
      (Ioo (a - 1) (a + 1)) volume :=
    (integrableOn_abs_sub_rpow_Ioo (a := a) (p := -1 / 2) (by norm_num)).const_mul _
  have hint_out_right : IntegrableOn (fun x : ℝ ↦ (4 * M_dom) ^ 2 * (|x - a|⁻¹) ^ 2)
      (Ioi b) volume := by
    have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioi (b - a)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (sub_pos.mpr hab)
    have h1' : IntegrableOn (fun u : ℝ ↦ (4 * M_dom) ^ 2 * u ^ (-2 : ℝ))
        (Ioi (b - a)) volume :=
      h1.const_mul ((4 * M_dom) ^ 2)
    have h2 : IntegrableOn (fun u : ℝ ↦ (4 * M_dom) ^ 2 * (|u|⁻¹) ^ 2) (Ioi (b - a)) volume := by
      refine h1'.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
      have hu_pos : 0 < u := lt_trans (sub_pos.mpr hab) hu
      change (4 * M_dom) ^ 2 * u ^ (-2 : ℝ) = (4 * M_dom) ^ 2 * (|u|⁻¹) ^ 2
      congr 1
      rw [abs_of_pos hu_pos, ← Real.rpow_natCast]
      norm_num
    have h2_ind : Integrable ((Ioi (b - a)).indicator
        (fun u : ℝ ↦ (4 * M_dom) ^ 2 * (|u|⁻¹) ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr h2
    have hshift := h2_ind.comp_sub_right a
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hshift.congr (.of_forall fun x ↦ ?_)
    dsimp only
    have hmem_iff : x - a ∈ Ioi (b - a) ↔ x ∈ Ioi b := by simp [sub_lt_sub_iff_right]
    by_cases hx : x ∈ Ioi b
    · rw [indicator_of_mem (hmem_iff.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (fun h ↦ hx (hmem_iff.mp h)), indicator_of_notMem hx]
  set C_out_sq : ℝ :=
    (∫ x in Iio (a - 1), (4 * M_dom) ^ 2 * (|x - a|⁻¹) ^ 2) +
    (∫ x in Ioo (a - 1) (a + 1), (8 * M_dom) ^ 2 * |x - a| ^ (-1 / 2 : ℝ)) +
    (∫ x in Ioi b, (4 * M_dom) ^ 2 * (|x - a|⁻¹) ^ 2)
  have hout_bound : ∀ n : ℕ, ‖outLp n‖ ^ 2 ≤ C_out_sq := by
    intro n
    rw [l2_norm_sq_eq_integral (outLp n)]
    have hcongr : (∫ x : ℝ, ‖(outLp n : L2Real) x‖ ^ 2) = ∫ x : ℝ, ‖outFun n x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(hMemLp_out n).coeFn_toLp] with x hx
      rw [hx]
    rw [hcongr]
    have hsq_int : Integrable (fun x : ℝ ↦ ‖outFun n x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (hMemLp_out n).aestronglyMeasurable).mp (hMemLp_out n)
    have hunion : (∫ x : ℝ, ‖outFun n x‖ ^ 2) =
        (∫ x in Iio (a - 1), ‖outFun n x‖ ^ 2) +
        (∫ x in Ioo (a - 1) a, ‖outFun n x‖ ^ 2) +
        (∫ x in Ioi b, ‖outFun n x‖ ^ 2) := by
      have hae_set : (Iio (a - 1) ∪ (Ioo (a - 1) a ∪ Ioi b) : Set ℝ) =ᵐ[volume] (Ioo a b)ᶜ := by
        refine ae_eq_set.mpr ⟨?_, ?_⟩
        · have hemp : (Iio (a - 1) ∪ (Ioo (a - 1) a ∪ Ioi b)) \ (Ioo a b)ᶜ = ∅ := by
            ext x
            simp only [Set.mem_sdiff, mem_union, mem_Iio, mem_Ioo, mem_Ioi, mem_empty_iff_false,
              iff_false, not_and, Classical.not_not]
            intro hx hmem
            rcases hx with h1 | ⟨_, h2⟩ | h3 <;> linarith [hmem.1, hmem.2]
          rw [hemp]
          simp
        · refine measure_mono_null (fun x hx ↦ ?_)
            ((Set.toFinite ({a - 1, a, b} : Set ℝ)).measure_zero volume)
          simp only [Set.mem_sdiff, mem_compl_iff, mem_Ioo, not_and_or, not_lt, mem_union, mem_Iio,
            mem_Ioi, not_or] at hx
          rcases hx with ⟨hle_a | hge_b, hnot1, hnot2, hnot3⟩
          · rcases lt_trichotomy x (a - 1) with h1 | rfl | h2
            · linarith
            · exact mem_insert _ _
            · rcases hnot2 with hle1 | hge_a
              · linarith
              · have heq_a : x = a := le_antisymm hle_a hge_a
                simp [heq_a]
          · have heq_b : x = b := le_antisymm hnot3 hge_b
            simp [heq_b]
      rw [← setIntegral_univ]
      have hsupp : (∫ x in univ, ‖outFun n x‖ ^ 2) = ∫ x in (Ioo a b)ᶜ, ‖outFun n x‖ ^ 2 := by
        rw [setIntegral_univ, ← integral_indicator measurableSet_Ioo.compl]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ (Ioo a b)ᶜ
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          simp [outFun, hx]
      rw [hsupp, ← setIntegral_congr_set hae_set,
        setIntegral_union (disjoint_left.mpr fun x hx1 hx2 ↦ by
          simp only [mem_Iio, mem_union, mem_Ioo, mem_Ioi] at hx1 hx2
          rcases hx2 with h | h <;> linarith)
          (measurableSet_Ioo.union measurableSet_Ioi)
          hsq_int.integrableOn hsq_int.integrableOn,
        setIntegral_union (disjoint_left.mpr fun x hx1 hx2 ↦ by
          simp only [mem_Ioo, mem_Ioi] at hx1 hx2; linarith)
          measurableSet_Ioi hsq_int.integrableOn hsq_int.integrableOn,
        add_assoc]
    rw [hunion]
    have h1 : (∫ x in Iio (a - 1), ‖outFun n x‖ ^ 2) ≤
        ∫ x in Iio (a - 1), (4 * M_dom) ^ 2 * (|x - a|⁻¹) ^ 2 := by
      refine setIntegral_mono_on hsq_int.integrableOn hint_out_left measurableSet_Iio fun x hx ↦ ?_
      have hxa : x ≠ a := by linarith [show x < a - 1 from hx]
      have hnot : x ∈ (Ioo a b)ᶜ := by
        simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]
        left; linarith [show x < a - 1 from hx]
      have hout_eq : outFun n x = approxFun a (δ n) γ x (c₁ n) (c₂ n) := indicator_of_mem hnot _
      rw [hout_eq]
      have hpt := norm_approxFun_le_inv_abs (a := a) (δ := δ n) (γ := γ) (c₁ := c₁ n) (c₂ := c₂ n)
        (hδ_pos n).le hxa
      have hc12 : ‖c₁ n‖ + ‖c₂ n‖ ≤ 2 * M_dom := by linarith [(hc_bound n).1, (hc_bound n).2]
      have hpt' : ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ ≤ 4 * M_dom * |x - a|⁻¹ := by
        calc ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖
            ≤ 2 * (‖c₁ n‖ + ‖c₂ n‖) * |x - a|⁻¹ := hpt
          _ ≤ 2 * (2 * M_dom) * |x - a|⁻¹ := by gcongr
          _ = 4 * M_dom * |x - a|⁻¹ := by ring
      calc ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ ^ 2
          ≤ (4 * M_dom * |x - a|⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpt' 2
        _ = (4 * M_dom) ^ 2 * (|x - a|⁻¹) ^ 2 := by ring
    have h2 : (∫ x in Ioo (a - 1) a, ‖outFun n x‖ ^ 2) ≤
        ∫ x in Ioo (a - 1) (a + 1), (8 * M_dom) ^ 2 * |x - a| ^ (-1 / 2 : ℝ) := by
      have hsub_int : (∫ x in Ioo (a - 1) a, ‖outFun n x‖ ^ 2) ≤
          ∫ x in Ioo (a - 1) a, (8 * M_dom) ^ 2 * |x - a| ^ (-1 / 2 : ℝ) := by
        refine setIntegral_mono_on hsq_int.integrableOn
          (hint_out_mid.mono_set (Ioo_subset_Ioo le_rfl (by linarith)))
          measurableSet_Ioo fun x hx ↦ ?_
        have hx0 : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hx.2.ne)
        have hx1 : |x - a| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hnot : x ∈ (Ioo a b)ᶜ := by
          simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]; left; exact hx.2.le
        have hout_eq : outFun n x = approxFun a (δ n) γ x (c₁ n) (c₂ n) := indicator_of_mem hnot _
        rw [hout_eq]
        have hsub := norm_approxFun_sub_main_le (a := a) (γ := γ) (c₁ := c₁ n) (c₂ := c₂ n)
          (hδ_pos n).le (hδ_le n) hx0 hx1
        dsimp only at hsub
        have hif : (if a < x then (1 : ℝ) else -1) = -1 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.2.le)
        rw [hif] at hsub
        have hcancel : c₁ n * mellinIntegral (-1) 1 (δ n) γ +
            c₂ n * mellinIntegral (-1) (-1) (δ n) γ = 0 := by
          dsimp [c₁, c₂]; ring
        rw [hcancel, mul_zero, sub_zero] at hsub
        have hc12 : ‖c₁ n‖ + ‖c₂ n‖ ≤ 2 * M_dom := by linarith [(hc_bound n).1, (hc_bound n).2]
        have hpt : ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ ≤ 8 * M_dom * |x - a| ^ (-1 / 4 : ℝ) := by
          calc ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖
              ≤ 4 * (‖c₁ n‖ + ‖c₂ n‖) * |x - a| ^ (-1 / 4 : ℝ) := hsub
            _ ≤ 4 * (2 * M_dom) * |x - a| ^ (-1 / 4 : ℝ) := by gcongr
            _ = 8 * M_dom * |x - a| ^ (-1 / 4 : ℝ) := by ring
        calc ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ ^ 2
            ≤ (8 * M_dom * |x - a| ^ (-1 / 4 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hpt 2
          _ = (8 * M_dom) ^ 2 * (|x - a| ^ (-1 / 4 : ℝ)) ^ 2 := by ring
          _ = (8 * M_dom) ^ 2 * |x - a| ^ (-1 / 2 : ℝ) := by
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
              congr 1; norm_num
      refine hsub_int.trans (setIntegral_mono_set hint_out_mid ?_ ?_)
      · filter_upwards with x
        exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
      · exact Eventually.of_forall (Ioo_subset_Ioo le_rfl (by linarith))
    have h3 : (∫ x in Ioi b, ‖outFun n x‖ ^ 2) ≤
        ∫ x in Ioi b, (4 * M_dom) ^ 2 * (|x - a|⁻¹) ^ 2 := by
      refine setIntegral_mono_on hsq_int.integrableOn hint_out_right measurableSet_Ioi fun x hx ↦ ?_
      have hxb : b < x := hx
      have hxa : x ≠ a := by linarith
      have hnot : x ∈ (Ioo a b)ᶜ := by
        simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]; right; linarith
      have hout_eq : outFun n x = approxFun a (δ n) γ x (c₁ n) (c₂ n) := indicator_of_mem hnot _
      rw [hout_eq]
      have hpt := norm_approxFun_le_inv_abs (a := a) (δ := δ n) (γ := γ) (c₁ := c₁ n) (c₂ := c₂ n)
        (hδ_pos n).le hxa
      have hc12 : ‖c₁ n‖ + ‖c₂ n‖ ≤ 2 * M_dom := by linarith [(hc_bound n).1, (hc_bound n).2]
      have hpt' : ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ ≤ 4 * M_dom * |x - a|⁻¹ := by
        calc ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖
            ≤ 2 * (‖c₁ n‖ + ‖c₂ n‖) * |x - a|⁻¹ := hpt
          _ ≤ 2 * (2 * M_dom) * |x - a|⁻¹ := by gcongr
          _ = 4 * M_dom * |x - a|⁻¹ := by ring
      calc ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ ^ 2
          ≤ (4 * M_dom * |x - a|⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpt' 2
        _ = (4 * M_dom) ^ 2 * (|x - a|⁻¹) ^ 2 := by ring
    dsimp [C_out_sq]
    linarith
  have hC_out_nonneg : 0 ≤ C_out_sq := le_trans (sq_nonneg _) (hout_bound 0)
  set C_out : ℝ := Real.sqrt C_out_sq
  have hout_norm : ∀ n : ℕ, ‖outLp n‖ ≤ C_out := fun n ↦
    Real.le_sqrt_of_sq_le (hout_bound n)
  set K_res : ℝ := 8 * M_dom * (1 + (|μ| + 1))
  set B_res : ℝ := 4 * M_dom * (1 + (|μ| + 1))
  have hK_res_nonneg : 0 ≤ K_res := by positivity
  have hB_res_nonneg : 0 ≤ B_res := by positivity
  have hint_res_near : IntegrableOn (fun x : ℝ ↦ K_res ^ 2 * |x - a| ^ (-1 / 2 : ℝ))
      (Ioo (a - 1) (a + 1)) volume :=
    (integrableOn_abs_sub_rpow_Ioo (a := a) (p := -1 / 2) (by norm_num)).const_mul _
  have hint_res_far : IntegrableOn (fun x : ℝ ↦ B_res ^ 2 * (|x - a|⁻¹) ^ 2)
      (Ioi (a + 1)) volume :=
    (integrableOn_inv_abs_sub_sq_Ioi (a := a)).const_mul _
  set C_res_sq : ℝ :=
    (∫ x in Ioo (a - 1) (a + 1), K_res ^ 2 * |x - a| ^ (-1 / 2 : ℝ)) +
    (∫ x in Ioi (a + 1), B_res ^ 2 * (|x - a|⁻¹) ^ 2)
  have hC_res_nonneg : 0 ≤ C_res_sq := by
    have h1 : 0 ≤ ∫ x in Ioo (a - 1) (a + 1), K_res ^ 2 * |x - a| ^ (-1 / 2 : ℝ) :=
      setIntegral_nonneg measurableSet_Ioo fun x _ ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    have h2 : 0 ≤ ∫ x in Ioi (a + 1), B_res ^ 2 * (|x - a|⁻¹) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun x _ ↦ by positivity
    exact add_nonneg h1 h2
  set C_res : ℝ := Real.sqrt C_res_sq
  have hres_bound : ∀ᶠ n : ℕ in atTop,
      ‖restrictL2ToInterval a b (Φ n - lam n • Ψ n)‖ ≤ C_res := by
    filter_upwards [hden_ev, hlam_ev] with n ⟨hden0, _⟩ hlam_le
    refine Real.le_sqrt_of_sq_le ?_
    rw [l2_norm_sq_eq_integral]
    let resFun : ℝ → ℂ := fun x ↦
      approxFun a (δ n) γ x (c₁ n) (-c₂ n) - lam n * approxFun a (δ n) γ x (c₁ n) (c₂ n)
    have hres_ae : (restrictL2ToInterval a b (Φ n - lam n • Ψ n) : ℝ → ℂ) =ᵐ[
        volume.restrict (Ioo a b)]
        resFun := by
      have h1 := ae_restrictL2ToInterval a b (Φ n - lam n • Ψ n)
      have h2 := ae_restrict_of_ae (s := Ioo a b) (Lp.coeFn_sub (Φ n) (lam n • Ψ n))
      have h3 := ae_restrict_of_ae (s := Ioo a b) (Lp.coeFn_smul (lam n) (Ψ n))
      have h4 := ae_restrict_of_ae (s := Ioo a b)
        ((memLp_approxFun (hδ_pos n) (hδ_le n) (a := a) (γ := γ)
          (c₁ := c₁ n) (c₂ := -c₂ n)).coeFn_toLp)
      have h5 := ae_restrict_of_ae (s := Ioo a b)
        ((memLp_approxFun (hδ_pos n) (hδ_le n) (a := a) (γ := γ)
          (c₁ := c₁ n) (c₂ := c₂ n)).coeFn_toLp)
      filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
      rw [hx1, hx2, Pi.sub_apply, hx3, Pi.smul_apply, smul_eq_mul, hx4, hx5]
    have hcongr : (∫ x : ℝ in Ioo a b,
        ‖(restrictL2ToInterval a b (Φ n - lam n • Ψ n) : ℝ → ℂ) x‖ ^ 2) =
        ∫ x : ℝ in Ioo a b, ‖resFun x‖ ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      exact ((ae_restrict_iff' measurableSet_Ioo).mp hres_ae).mono fun x hx hmem ↦ by rw [hx hmem]
    rw [hcongr]
    have hres_memLp : MemLp resFun 2 volume :=
      (memLp_approxFun (hδ_pos n) (hδ_le n) (a := a) (γ := γ) (c₁ := c₁ n) (c₂ := -c₂ n)).sub
        ((memLp_approxFun (hδ_pos n) (hδ_le n) (a := a) (γ := γ)
          (c₁ := c₁ n) (c₂ := c₂ n)).const_mul
          (lam n))
    have hres_sq_int : Integrable (fun x : ℝ ↦ ‖resFun x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hres_memLp.aestronglyMeasurable).mp hres_memLp
    by_cases hba1 : b ≤ a + 1
    · have hsub_ioo : Ioo a b ⊆ Ioo (a - 1) (a + 1) := Ioo_subset_Ioo (by linarith) hba1
      have hle1 : (∫ x in Ioo a b, ‖resFun x‖ ^ 2) ≤
          ∫ x in Ioo a b, K_res ^ 2 * |x - a| ^ (-1 / 2 : ℝ) := by
        refine setIntegral_mono_on hres_sq_int.integrableOn
          (hint_res_near.mono_set hsub_ioo) measurableSet_Ioo fun x hx ↦ ?_
        have hx0 : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hx.1.ne')
        have hx1 : |x - a| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hif : (if a < x then (1 : ℝ) else -1) = 1 := by split_ifs <;> linarith [hx.1]
        have hsub_phi := norm_approxFun_sub_main_le (a := a) (γ := γ) (c₁ := c₁ n) (c₂ := -c₂ n)
          (hδ_pos n).le (hδ_le n) hx0 hx1
        have hsub_psi := norm_approxFun_sub_main_le (a := a) (γ := γ) (c₁ := c₁ n) (c₂ := c₂ n)
          (hδ_pos n).le (hδ_le n) hx0 hx1
        dsimp only at hsub_phi hsub_psi
        rw [hif, norm_neg] at hsub_phi
        rw [hif] at hsub_psi
        have hcancel : (c₁ n * mellinIntegral 1 1 (δ n) γ +
            (-c₂ n) * mellinIntegral 1 (-1) (δ n) γ) -
            lam n * (c₁ n * mellinIntegral 1 1 (δ n) γ +
              c₂ n * mellinIntegral 1 (-1) (δ n) γ) = 0 := by
          have hden0' := hden0
          dsimp [den] at hden0'
          dsimp [lam, num, den]
          field_simp [hden0']
          ring
        have hdecomp : resFun x =
            (approxFun a (δ n) γ x (c₁ n) (-c₂ n) - ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
              (c₁ n * mellinIntegral 1 1 (δ n) γ + (-c₂ n) * mellinIntegral 1 (-1) (δ n) γ)) -
            lam n * (approxFun a (δ n) γ x (c₁ n) (c₂ n) - ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
              (c₁ n * mellinIntegral 1 1 (δ n) γ + c₂ n * mellinIntegral 1 (-1) (δ n) γ)) := by
          have h0 : ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
              ((c₁ n * mellinIntegral 1 1 (δ n) γ + (-c₂ n) * mellinIntegral 1 (-1) (δ n) γ) -
                lam n * (c₁ n * mellinIntegral 1 1 (δ n) γ +
                  c₂ n * mellinIntegral 1 (-1) (δ n) γ)) = 0 := by
            rw [hcancel, mul_zero]
          dsimp [resFun]
          set A := approxFun a (δ n) γ x (c₁ n) (-c₂ n)
          set B := approxFun a (δ n) γ x (c₁ n) (c₂ n)
          set P := ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ
          set U := c₁ n * mellinIntegral 1 1 (δ n) γ + (-c₂ n) * mellinIntegral 1 (-1) (δ n) γ
          set V := c₁ n * mellinIntegral 1 1 (δ n) γ + c₂ n * mellinIntegral 1 (-1) (δ n) γ
          change A - lam n * B = (A - P * U) - lam n * (B - P * V)
          have h0' : P * (U - lam n * V) = 0 := h0
          calc A - lam n * B
              = (A - P * U) - lam n * (B - P * V) + P * (U - lam n * V) := by ring
            _ = (A - P * U) - lam n * (B - P * V) := by rw [h0', add_zero]
        have hc12 : ‖c₁ n‖ + ‖c₂ n‖ ≤ 2 * M_dom := by linarith [(hc_bound n).1, (hc_bound n).2]
        have hpt : ‖resFun x‖ ≤ K_res * |x - a| ^ (-1 / 4 : ℝ) := by
          rw [hdecomp]
          calc ‖(approxFun a (δ n) γ x (c₁ n) (-c₂ n) - ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
                  (c₁ n * mellinIntegral 1 1 (δ n) γ + (-c₂ n) * mellinIntegral 1 (-1) (δ n) γ)) -
                lam n * (approxFun a (δ n) γ x (c₁ n) (c₂ n) -
                  ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
                  (c₁ n * mellinIntegral 1 1 (δ n) γ + c₂ n * mellinIntegral 1 (-1) (δ n) γ))‖
              ≤ ‖approxFun a (δ n) γ x (c₁ n) (-c₂ n) - ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
                  (c₁ n * mellinIntegral 1 1 (δ n) γ + (-c₂ n) * mellinIntegral 1 (-1) (δ n) γ)‖ +
                ‖lam n‖ * ‖approxFun a (δ n) γ x (c₁ n) (c₂ n) -
                  ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
                  (c₁ n * mellinIntegral 1 1 (δ n) γ + c₂ n * mellinIntegral 1 (-1) (δ n) γ)‖ :=
                (norm_sub_le _ _).trans (by rw [norm_mul])
            _ ≤ 4 * (‖c₁ n‖ + ‖c₂ n‖) * |x - a| ^ (-1 / 4 : ℝ) +
                (|μ| + 1) * (4 * (‖c₁ n‖ + ‖c₂ n‖) * |x - a| ^ (-1 / 4 : ℝ)) := by
                gcongr
            _ ≤ 4 * (2 * M_dom) * |x - a| ^ (-1 / 4 : ℝ) +
                (|μ| + 1) * (4 * (2 * M_dom) * |x - a| ^ (-1 / 4 : ℝ)) := by
                gcongr
            _ = K_res * |x - a| ^ (-1 / 4 : ℝ) := by dsimp [K_res]; ring
        calc ‖resFun x‖ ^ 2
            ≤ (K_res * |x - a| ^ (-1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpt 2
          _ = K_res ^ 2 * |x - a| ^ (-1 / 2 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast (|x - a| ^ (-1 / 4 : ℝ)) 2,
                ← Real.rpow_mul hx0.le]
              congr 2; norm_num
      have hle2 : (∫ x in Ioo a b, K_res ^ 2 * |x - a| ^ (-1 / 2 : ℝ)) ≤
          ∫ x in Ioo (a - 1) (a + 1), K_res ^ 2 * |x - a| ^ (-1 / 2 : ℝ) :=
        setIntegral_mono_set hint_res_near
          (Eventually.of_forall fun _ ↦
            mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
          (Eventually.of_forall hsub_ioo)
      have hpos_far : 0 ≤ ∫ x in Ioi (a + 1), B_res ^ 2 * (|x - a|⁻¹) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
      dsimp [C_res_sq]
      linarith
    · push Not at hba1
      have hae_split : (Ioo a (a + 1) ∪ Ioo (a + 1) b : Set ℝ) =ᵐ[volume] Ioo a b := by
        refine ae_eq_set.mpr ⟨?_, ?_⟩
        · have hemp : ((Ioo a (a + 1) ∪ Ioo (a + 1) b) \ Ioo a b : Set ℝ) = ∅ := by
            ext x
            simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
            intro hu h1
            rcases hu with h | h <;> exact h1 (by linarith [h.1]) (by linarith [h.2])
          rw [hemp]; simp
        · refine measure_mono_null (fun x hx ↦ ?_) (show volume ({a + 1} : Set ℝ) = 0 by simp)
          simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt] at hx
          rw [mem_singleton_iff]
          by_cases hlt : a + 1 < x
          · linarith [hx.2.2 hlt, hx.1.2]
          · linarith [hx.2.1 hx.1.1]
      rw [← setIntegral_congr_set hae_split,
        setIntegral_union (disjoint_left.mpr fun x hx1 hx2 ↦ by
          simp only [mem_Ioo] at hx1 hx2; linarith)
          measurableSet_Ioo hres_sq_int.integrableOn hres_sq_int.integrableOn]
      have hsub1 : Ioo a (a + 1) ⊆ Ioo (a - 1) (a + 1) := Ioo_subset_Ioo (by linarith) le_rfl
      have hsub2 : Ioo (a + 1) b ⊆ Ioi (a + 1) := Ioo_subset_Ioi_self
      have hle_left : (∫ x in Ioo a (a + 1), ‖resFun x‖ ^ 2) ≤
          ∫ x in Ioo (a - 1) (a + 1), K_res ^ 2 * |x - a| ^ (-1 / 2 : ℝ) := by
        have h1 : (∫ x in Ioo a (a + 1), ‖resFun x‖ ^ 2) ≤
            ∫ x in Ioo a (a + 1), K_res ^ 2 * |x - a| ^ (-1 / 2 : ℝ) := by
          refine setIntegral_mono_on hres_sq_int.integrableOn
            (hint_res_near.mono_set hsub1) measurableSet_Ioo fun x hx ↦ ?_
          have hx0 : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hx.1.ne')
          have hx1 : |x - a| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hif : (if a < x then (1 : ℝ) else -1) = 1 := by split_ifs <;> linarith [hx.1]
          have hsub_phi := norm_approxFun_sub_main_le (a := a) (γ := γ) (c₁ := c₁ n) (c₂ := -c₂ n)
            (hδ_pos n).le (hδ_le n) hx0 hx1
          have hsub_psi := norm_approxFun_sub_main_le (a := a) (γ := γ) (c₁ := c₁ n) (c₂ := c₂ n)
            (hδ_pos n).le (hδ_le n) hx0 hx1
          dsimp only at hsub_phi hsub_psi
          rw [hif, norm_neg] at hsub_phi
          rw [hif] at hsub_psi
          have hcancel : (c₁ n * mellinIntegral 1 1 (δ n) γ +
              (-c₂ n) * mellinIntegral 1 (-1) (δ n) γ) -
              lam n * (c₁ n * mellinIntegral 1 1 (δ n) γ +
                c₂ n * mellinIntegral 1 (-1) (δ n) γ) = 0 := by
            have hden0' := hden0
            dsimp [den] at hden0'
            dsimp [lam, num, den]
            field_simp [hden0']
            ring
          have hdecomp : resFun x =
              (approxFun a (δ n) γ x (c₁ n) (-c₂ n) - ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
                (c₁ n * mellinIntegral 1 1 (δ n) γ + (-c₂ n) * mellinIntegral 1 (-1) (δ n) γ)) -
              lam n * (approxFun a (δ n) γ x (c₁ n) (c₂ n) -
                ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
                (c₁ n * mellinIntegral 1 1 (δ n) γ + c₂ n * mellinIntegral 1 (-1) (δ n) γ)) := by
            have h0 : ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
                ((c₁ n * mellinIntegral 1 1 (δ n) γ + (-c₂ n) * mellinIntegral 1 (-1) (δ n) γ) -
                  lam n * (c₁ n * mellinIntegral 1 1 (δ n) γ +
                    c₂ n * mellinIntegral 1 (-1) (δ n) γ)) = 0 := by
              rw [hcancel, mul_zero]
            dsimp [resFun]
            set A := approxFun a (δ n) γ x (c₁ n) (-c₂ n)
            set B := approxFun a (δ n) γ x (c₁ n) (c₂ n)
            set P := ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ
            set U := c₁ n * mellinIntegral 1 1 (δ n) γ + (-c₂ n) * mellinIntegral 1 (-1) (δ n) γ
            set V := c₁ n * mellinIntegral 1 1 (δ n) γ + c₂ n * mellinIntegral 1 (-1) (δ n) γ
            change A - lam n * B = (A - P * U) - lam n * (B - P * V)
            have h0' : P * (U - lam n * V) = 0 := h0
            calc A - lam n * B
                = (A - P * U) - lam n * (B - P * V) + P * (U - lam n * V) := by ring
              _ = (A - P * U) - lam n * (B - P * V) := by rw [h0', add_zero]
          have hc12 : ‖c₁ n‖ + ‖c₂ n‖ ≤ 2 * M_dom := by linarith [(hc_bound n).1, (hc_bound n).2]
          have hpt : ‖resFun x‖ ≤ K_res * |x - a| ^ (-1 / 4 : ℝ) := by
            rw [hdecomp]
            calc ‖(approxFun a (δ n) γ x (c₁ n) (-c₂ n) - ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
                    (c₁ n * mellinIntegral 1 1 (δ n) γ + (-c₂ n) * mellinIntegral 1 (-1) (δ n) γ)) -
                  lam n * (approxFun a (δ n) γ x (c₁ n) (c₂ n) -
                    ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
                    (c₁ n * mellinIntegral 1 1 (δ n) γ + c₂ n * mellinIntegral 1 (-1) (δ n) γ))‖
                ≤ ‖approxFun a (δ n) γ x (c₁ n) (-c₂ n) - ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
                    (c₁ n * mellinIntegral 1 1 (δ n) γ + (-c₂ n) * mellinIntegral 1 (-1) (δ n) γ)‖ +
                  ‖lam n‖ * ‖approxFun a (δ n) γ x (c₁ n) (c₂ n) -
                    ((|x - a| : ℝ) : ℂ) ^ mellinExp (δ n) γ *
                    (c₁ n * mellinIntegral 1 1 (δ n) γ + c₂ n * mellinIntegral 1 (-1) (δ n) γ)‖ :=
                  (norm_sub_le _ _).trans (by rw [norm_mul])
              _ ≤ 4 * (‖c₁ n‖ + ‖c₂ n‖) * |x - a| ^ (-1 / 4 : ℝ) +
                  (|μ| + 1) * (4 * (‖c₁ n‖ + ‖c₂ n‖) * |x - a| ^ (-1 / 4 : ℝ)) := by
                  gcongr
              _ ≤ 4 * (2 * M_dom) * |x - a| ^ (-1 / 4 : ℝ) +
                  (|μ| + 1) * (4 * (2 * M_dom) * |x - a| ^ (-1 / 4 : ℝ)) := by
                  gcongr
              _ = K_res * |x - a| ^ (-1 / 4 : ℝ) := by dsimp [K_res]; ring
          calc ‖resFun x‖ ^ 2
              ≤ (K_res * |x - a| ^ (-1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpt 2
            _ = K_res ^ 2 * |x - a| ^ (-1 / 2 : ℝ) := by
                rw [mul_pow, ← Real.rpow_natCast (|x - a| ^ (-1 / 4 : ℝ)) 2,
                  ← Real.rpow_mul hx0.le]
                congr 2; norm_num
        exact h1.trans (setIntegral_mono_set hint_res_near
          (Eventually.of_forall fun _ ↦
            mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
          (Eventually.of_forall hsub1))
      have hle_right : (∫ x in Ioo (a + 1) b, ‖resFun x‖ ^ 2) ≤
          ∫ x in Ioi (a + 1), B_res ^ 2 * (|x - a|⁻¹) ^ 2 := by
        have h1 : (∫ x in Ioo (a + 1) b, ‖resFun x‖ ^ 2) ≤
            ∫ x in Ioo (a + 1) b, B_res ^ 2 * (|x - a|⁻¹) ^ 2 := by
          refine setIntegral_mono_on hres_sq_int.integrableOn
            (hint_res_far.mono_set hsub2) measurableSet_Ioo fun x hx ↦ ?_
          have hxa : x ≠ a := by linarith [show a + 1 < x from hx.1]
          have hpt_phi := norm_approxFun_le_inv_abs (a := a) (δ := δ n) (γ := γ)
            (c₁ := c₁ n) (c₂ := -c₂ n) (hδ_pos n).le hxa
          have hpt_psi := norm_approxFun_le_inv_abs (a := a) (δ := δ n) (γ := γ)
            (c₁ := c₁ n) (c₂ := c₂ n) (hδ_pos n).le hxa
          rw [norm_neg] at hpt_phi
          have hc12 : ‖c₁ n‖ + ‖c₂ n‖ ≤ 2 * M_dom := by linarith [(hc_bound n).1, (hc_bound n).2]
          have hpt : ‖resFun x‖ ≤ B_res * |x - a|⁻¹ := by
            dsimp [resFun]
            calc ‖approxFun a (δ n) γ x (c₁ n) (-c₂ n) -
                    lam n * approxFun a (δ n) γ x (c₁ n) (c₂ n)‖
                ≤ ‖approxFun a (δ n) γ x (c₁ n) (-c₂ n)‖ +
                  ‖lam n‖ * ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ :=
                  (norm_sub_le _ _).trans (by rw [norm_mul])
              _ ≤ 2 * (‖c₁ n‖ + ‖c₂ n‖) * |x - a|⁻¹ +
                  (|μ| + 1) * (2 * (‖c₁ n‖ + ‖c₂ n‖) * |x - a|⁻¹) := by
                  gcongr
              _ ≤ 2 * (2 * M_dom) * |x - a|⁻¹ +
                  (|μ| + 1) * (2 * (2 * M_dom) * |x - a|⁻¹) := by
                  gcongr
              _ = B_res * |x - a|⁻¹ := by dsimp [B_res]; ring
          calc ‖resFun x‖ ^ 2
              ≤ (B_res * |x - a|⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpt 2
            _ = B_res ^ 2 * (|x - a|⁻¹) ^ 2 := by ring
        exact h1.trans (setIntegral_mono_set hint_res_far
          (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall hsub2))
      dsimp [C_res_sq]
      linarith
  set η₀ : ℝ := min (b - a) 1
  have hη₀_pos : 0 < η₀ := lt_min (sub_pos.mpr hab) zero_lt_one
  set q₀ : ℝ := ‖D₀‖ / (32 * M_dom + 1)
  have hq₀_pos : 0 < q₀ := by positivity
  set η₁ : ℝ := min η₀ (q₀ ^ 8)
  have hη₁_pos : 0 < η₁ := lt_min hη₀_pos (pow_pos hq₀_pos 8)
  have hη₁_le1 : η₁ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη₁_le_ba : η₁ ≤ b - a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη₁_small : 8 * M_dom * η₁ ^ (1 / 8 : ℝ) ≤ ‖D₀‖ / 4 := by
    have h1 : η₁ ^ (1 / 8 : ℝ) ≤ q₀ := by
      calc η₁ ^ (1 / 8 : ℝ)
          ≤ (q₀ ^ 8) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow hη₁_pos.le (min_le_right _ _) (by norm_num)
        _ = q₀ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq₀_pos.le]
            norm_num
    calc 8 * M_dom * η₁ ^ (1 / 8 : ℝ)
        ≤ 8 * M_dom * q₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (8 * M_dom / (32 * M_dom + 1)) * ‖D₀‖ := by dsimp [q₀]; ring
      _ ≤ (1 / 4 : ℝ) * ‖D₀‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hD₀_pos.le
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
      _ = ‖D₀‖ / 4 := by ring
  have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖restrictL2ToInterval a b (Ψ n)‖) atTop atTop := by
    have hlow_ev : ∀ᶠ n : ℕ in atTop,
        (‖D₀‖ / 4) ^ 2 * (η₁ ^ (2 * δ n) / (2 * δ n)) ≤
          ‖restrictL2ToInterval a b (Ψ n)‖ ^ 2 := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hden_ev] with n hn1 ⟨_, hden_ge⟩
      have hδ8 := hδ_le_eighth n hn1
      rw [l2_norm_sq_eq_integral]
      have hcongr : (∫ x : ℝ in Ioo a b,
          ‖(restrictL2ToInterval a b (Ψ n) : ℝ → ℂ) x‖ ^ 2) =
          ∫ x : ℝ in Ioo a b, ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ ^ 2 := by
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        have hae := (ae_restrictL2ToInterval a b (Ψ n)).trans
          (ae_restrict_of_ae ((memLp_approxFun (hδ_pos n) (hδ_le n) (a := a) (γ := γ)
            (c₁ := c₁ n) (c₂ := c₂ n)).coeFn_toLp))
        exact ((ae_restrict_iff' measurableSet_Ioo).mp hae).mono fun x hx hmem ↦ by rw [hx hmem]
      rw [hcongr]
      have hpsi_sq_int : Integrable (fun x : ℝ ↦
          ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm
          ((memLp_approxFun (hδ_pos n) (hδ_le n) (a := a) (γ := γ)
            (c₁ := c₁ n) (c₂ := c₂ n)).aestronglyMeasurable)).mp
          (memLp_approxFun (hδ_pos n) (hδ_le n) (a := a) (γ := γ) (c₁ := c₁ n) (c₂ := c₂ n))
      have hsub_ioo : Ioo a (a + η₁) ⊆ Ioo a b := Ioo_subset_Ioo le_rfl (by linarith)
      have hmono1 : (∫ x in Ioo a (a + η₁), ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ ^ 2) ≤
          ∫ x in Ioo a b, ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ ^ 2 :=
        setIntegral_mono_set hpsi_sq_int.integrableOn
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_ioo)
      have hrpow_int : IntegrableOn (fun x : ℝ ↦ (‖D₀‖ / 4) ^ 2 * (x - a) ^ (-1 + 2 * δ n))
          (Ioo a (a + η₁)) volume := by
        have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 + 2 * δ n)) volume 0 η₁ :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith [hδ_pos n])
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hη₁_pos.le] at h1
        have hind : Integrable
            ((Ioo (0 : ℝ) η₁).indicator fun u : ℝ ↦ (‖D₀‖ / 4) ^ 2 * u ^ (-1 + 2 * δ n)) volume :=
          (integrable_indicator_iff measurableSet_Ioo).mpr
            ((h1.mono_set Ioo_subset_Ioc_self).const_mul ((‖D₀‖ / 4) ^ 2))
        refine (hind.comp_sub_right a).integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
        have hmem : x - a ∈ Ioo (0 : ℝ) η₁ := ⟨sub_pos.mpr hx.1, by linarith [hx.2]⟩
        simp [indicator_of_mem hmem]
      have hpt_low : (∫ x in Ioo a (a + η₁), (‖D₀‖ / 4) ^ 2 * (x - a) ^ (-1 + 2 * δ n)) ≤
          ∫ x in Ioo a (a + η₁), ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ ^ 2 := by
        refine setIntegral_mono_on hrpow_int hpsi_sq_int.integrableOn
          measurableSet_Ioo fun x hx ↦ ?_
        have hxa_pos : 0 < x - a := sub_pos.mpr hx.1
        have hxa_lt : x - a < η₁ := by linarith [hx.2]
        have hx0 : 0 < |x - a| := abs_pos.mpr hxa_pos.ne'
        have hx1 : |x - a| ≤ 1 := by rw [abs_of_pos hxa_pos]; linarith
        have hsub := norm_approxFun_sub_main_le (a := a) (γ := γ) (c₁ := c₁ n) (c₂ := c₂ n)
          (hδ_pos n).le (hδ_le n) hx0 hx1
        dsimp only at hsub
        have hif : (if a < x then (1 : ℝ) else -1) = 1 := by split_ifs <;> linarith [hx.1]
        rw [hif, abs_of_pos hxa_pos] at hsub
        have hc12 : ‖c₁ n‖ + ‖c₂ n‖ ≤ 2 * M_dom := by linarith [(hc_bound n).1, (hc_bound n).2]
        have htail_le : ‖approxFun a (δ n) γ x (c₁ n) (c₂ n) -
            ((x - a : ℝ) : ℂ) ^ mellinExp (δ n) γ * den n‖ ≤
            (‖D₀‖ / 4) * (x - a) ^ (-1 / 2 + δ n) := by
          have hrp_split : (x - a) ^ (-1 / 4 : ℝ) =
              (x - a) ^ (1 / 4 - δ n) * (x - a) ^ (-1 / 2 + δ n) := by
            rw [← Real.rpow_add hxa_pos]; congr 1; ring
          have hrp_le : (x - a) ^ (1 / 4 - δ n) ≤ η₁ ^ (1 / 8 : ℝ) := by
            calc (x - a) ^ (1 / 4 - δ n)
                ≤ (x - a) ^ (1 / 8 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hxa_pos (by linarith) (by linarith)
              _ ≤ η₁ ^ (1 / 8 : ℝ) :=
                  Real.rpow_le_rpow hxa_pos.le hxa_lt.le (by norm_num)
          calc ‖approxFun a (δ n) γ x (c₁ n) (c₂ n) -
                  ((x - a : ℝ) : ℂ) ^ mellinExp (δ n) γ * den n‖
              ≤ 4 * (‖c₁ n‖ + ‖c₂ n‖) * (x - a) ^ (-1 / 4 : ℝ) := hsub
            _ ≤ 4 * (2 * M_dom) * (x - a) ^ (-1 / 4 : ℝ) := by gcongr
            _ = (8 * M_dom * (x - a) ^ (1 / 4 - δ n)) * (x - a) ^ (-1 / 2 + δ n) := by
                rw [hrp_split]; ring
            _ ≤ (8 * M_dom * η₁ ^ (1 / 8 : ℝ)) * (x - a) ^ (-1 / 2 + δ n) := by
                gcongr
            _ ≤ (‖D₀‖ / 4) * (x - a) ^ (-1 / 2 + δ n) := by
                gcongr
        have hmain_ge : (‖D₀‖ / 2) * (x - a) ^ (-1 / 2 + δ n) ≤
            ‖((x - a : ℝ) : ℂ) ^ mellinExp (δ n) γ * den n‖ := by
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxa_pos]
          have hre : (mellinExp (δ n) γ).re = -1 / 2 + δ n := by simp [mellinExp_def]
          rw [hre, mul_comm ((x - a) ^ (-1 / 2 + δ n))]
          exact mul_le_mul_of_nonneg_right hden_ge (Real.rpow_nonneg hxa_pos.le _)
        have htri := norm_sub_norm_le (((x - a : ℝ) : ℂ) ^ mellinExp (δ n) γ * den n)
          (((x - a : ℝ) : ℂ) ^ mellinExp (δ n) γ * den n -
            approxFun a (δ n) γ x (c₁ n) (c₂ n))
        rw [sub_sub_cancel, norm_sub_rev] at htri
        have hlower : (‖D₀‖ / 4) * (x - a) ^ (-1 / 2 + δ n) ≤
            ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ := by linarith
        calc (‖D₀‖ / 4) ^ 2 * (x - a) ^ (-1 + 2 * δ n)
            = ((‖D₀‖ / 4) * (x - a) ^ (-1 / 2 + δ n)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast ((x - a) ^ (-1 / 2 + δ n)) 2,
                ← Real.rpow_mul hxa_pos.le]
              congr 2; ring
          _ ≤ ‖approxFun a (δ n) γ x (c₁ n) (c₂ n)‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hlower 2
      have heval : (∫ x in Ioo a (a + η₁), (‖D₀‖ / 4) ^ 2 * (x - a) ^ (-1 + 2 * δ n)) =
          (‖D₀‖ / 4) ^ 2 * (η₁ ^ (2 * δ n) / (2 * δ n)) := by
        rw [integral_const_mul]
        congr 1
        have hshift : (∫ x in Ioo a (a + η₁), (x - a) ^ (-1 + 2 * δ n)) =
            ∫ u in Ioo (0 : ℝ) η₁, u ^ (-1 + 2 * δ n) := by
          rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
            ← integral_add_right_eq_self _ a]
          refine integral_congr_ae (.of_forall fun u ↦ ?_)
          dsimp only
          have hmem_iff : u + a ∈ Ioo a (a + η₁) ↔ u ∈ Ioo 0 η₁ := by
            simp only [mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
          by_cases hu : u ∈ Ioo 0 η₁
          · rw [indicator_of_mem (hmem_iff.mpr hu), indicator_of_mem hu, add_sub_cancel_right]
          · rw [indicator_of_notMem (fun h ↦ hu (hmem_iff.mp h)), indicator_of_notMem hu]
        rw [hshift, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hη₁_pos.le,
          integral_rpow (Or.inl (by linarith [hδ_pos n])),
          Real.zero_rpow (by linarith [hδ_pos n]), sub_zero, neg_add_cancel_comm]
      linarith
    have h_rhs_tend : Tendsto (fun n : ℕ ↦
        (‖D₀‖ / 4) ^ 2 * (η₁ ^ (2 * δ n) / (2 * δ n))) atTop atTop := by
      have h2δ_tend : Tendsto (fun n : ℕ ↦ 2 * δ n) atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ mul_pos zero_lt_two (hδ_pos n)⟩
        simpa using tendsto_const_nhds.mul (tendsto_nhdsWithin_iff.mp hδ_tend).1
      have hpow_tend : Tendsto (fun n : ℕ ↦ η₁ ^ (2 * δ n)) atTop (𝓝 1) := by
        have hcont : Continuous (fun y : ℝ ↦ η₁ ^ y) := Real.continuous_const_rpow hη₁_pos.ne'
        simpa [Function.comp_def] using
          (hcont.tendsto 0).comp (tendsto_nhdsWithin_iff.mp h2δ_tend).1
      have hinv_tend : Tendsto (fun n : ℕ ↦ (2 * δ n)⁻¹) atTop atTop :=
        tendsto_inv_nhdsGT_zero.comp h2δ_tend
      have hprod_tend : Tendsto (fun n : ℕ ↦ η₁ ^ (2 * δ n) * (2 * δ n)⁻¹) atTop atTop :=
        Filter.Tendsto.pos_mul_atTop zero_lt_one hpow_tend hinv_tend
      simpa [div_eq_mul_inv] using
        Filter.Tendsto.const_mul_atTop (sq_pos_of_pos (by positivity)) hprod_tend
    have hsq_tend : Tendsto (fun n : ℕ ↦ ‖restrictL2ToInterval a b (Ψ n)‖ ^ 2) atTop atTop :=
      tendsto_atTop_mono' atTop hlow_ev h_rhs_tend
    rw [tendsto_atTop] at hsq_tend ⊢
    intro M
    filter_upwards [hsq_tend (max M 0 ^ 2 + 1)] with n hn
    by_contra hlt
    push Not at hlt
    have h1 : ‖restrictL2ToInterval a b (Ψ n)‖ ≤ max M 0 := le_trans hlt.le (le_max_left _ _)
    have h2 : ‖restrictL2ToInterval a b (Ψ n)‖ ^ 2 ≤ max M 0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  set e₀ : L2Interval a b :=
    ((Real.sqrt (b - a))⁻¹ : ℂ) • Lp.const 2 (volume.restrict (Ioo a b)) (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hnorm1_sq : ‖Lp.const 2 (volume.restrict (Ioo a b)) (1 : ℂ)‖ ^ 2 = b - a := by
      rw [l2_norm_sq_eq_integral (Lp.const 2 (volume.restrict (Ioo a b)) (1 : ℂ))]
      have hae := Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (Ioo a b)) (1 : ℂ)
      rw [setIntegral_congr_ae measurableSet_Ioo
        (((ae_restrict_iff' measurableSet_Ioo).mp hae).mono fun x hx hmem ↦ by rw [hx hmem])]
      simp [hab.le]
    have hnorm1 : ‖Lp.const 2 (volume.restrict (Ioo a b)) (1 : ℂ)‖ = Real.sqrt (b - a) := by
      rw [← hnorm1_sq, Real.sqrt_sq (norm_nonneg _)]
    dsimp [e₀]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      hnorm1, inv_mul_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr hab)).ne']
  let u : ℕ → L2Interval a b := fun n ↦ restrictL2ToInterval a b (Ψ n)
  let v : ℕ → L2Interval a b := fun n ↦
    @ite _ (u n = 0) (Classical.propDecidable _) e₀ (((‖u n‖ : ℝ)⁻¹ : ℂ) • u n)
  have hv_norm : ∀ n : ℕ, ‖v n‖ = 1 := fun n ↦ by
    dsimp [v]
    split_ifs with h0
    · exact he₀_norm
    · have hpos : 0 < ‖u n‖ := norm_pos_iff.mpr h0
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ hpos.ne']
  have hres_un : ∀ᶠ n : ℕ in atTop,
      ‖(lam n • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) (u n)‖ ≤
        C_res + C_out := by
    filter_upwards [hres_bound] with n hn
    have hcomp_eq : finiteHilbertOp a b (u n) =
        restrictL2ToInterval a b (Φ n) -
          restrictL2ToInterval a b (wholeLineHilbertOp (outLp n)) := by
      rw [finiteHilbertOp_def, comp_apply, comp_apply, LinearIsometry.coe_toContinuousLinearMap]
      have hext_eq : extendIntervalToL2 a b (u n) = Ψ n - outLp n :=
        eq_sub_of_add_eq (hsplit_Ψ n)
      rw [hext_eq, map_sub, hH_eq n, map_sub]
    have hdiff_eq :
        (lam n • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) (u n) =
        restrictL2ToInterval a b (wholeLineHilbertOp (outLp n)) -
          restrictL2ToInterval a b (Φ n - lam n • Ψ n) := by
      simp only [sub_apply, smul_apply, one_def, id_apply, hcomp_eq, map_sub, map_smul]
      abel
    have hres_op : ‖restrictL2ToInterval a b‖ ≤ 1 :=
      LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hout_le : ‖restrictL2ToInterval a b (wholeLineHilbertOp (outLp n))‖ ≤ C_out := by
      calc ‖restrictL2ToInterval a b (wholeLineHilbertOp (outLp n))‖
          ≤ ‖restrictL2ToInterval a b‖ * ‖wholeLineHilbertOp (outLp n)‖ :=
            (restrictL2ToInterval a b).le_opNorm _
        _ ≤ 1 * (‖wholeLineHilbertOp‖ * ‖outLp n‖) :=
            mul_le_mul hres_op (wholeLineHilbertOp.le_opNorm _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * C_out) := by
            gcongr
            · exact norm_wholeLineHilbertOp_le
            · exact hout_norm n
        _ = C_out := by ring
    rw [hdiff_eq]
    calc ‖restrictL2ToInterval a b (wholeLineHilbertOp (outLp n)) -
            restrictL2ToInterval a b (Φ n - lam n • Ψ n)‖
        ≤ ‖restrictL2ToInterval a b (wholeLineHilbertOp (outLp n))‖ +
            ‖restrictL2ToInterval a b (Φ n - lam n • Ψ n)‖ := norm_sub_le _ _
      _ ≤ C_out + C_res := add_le_add hout_le hn
      _ = C_res + C_out := add_comm _ _
  have hv_tend : Tendsto (fun n : ℕ ↦
      ‖((μ : ℂ) • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) (v n)‖)
      atTop (𝓝 0) := by
    have hbound_ev : ∀ᶠ n : ℕ in atTop,
        ‖‖((μ : ℂ) • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) (v n)‖‖ ≤
          ‖(μ : ℂ) - lam n‖ + (C_res + C_out) * ‖u n‖⁻¹ := by
      filter_upwards [hnorm_tend (eventually_gt_atTop (0 : ℝ)), hres_un] with n hpos hres_n
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hu_ne : u n ≠ 0 := norm_pos_iff.mp hpos
      have hv_eq : v n = ((‖u n‖ : ℝ)⁻¹ : ℂ) • u n := by
        dsimp [v]
        split_ifs with h0
        · exact absurd h0 hu_ne
        · rfl
      have hsplit_op :
          ((μ : ℂ) • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) (v n) =
          ((μ : ℂ) - lam n) • v n +
            ((‖u n‖ : ℝ)⁻¹ : ℂ) •
              ((lam n • (1 : L2Interval a b →L[ℂ] L2Interval a b) -
                finiteHilbertOp a b) (u n)) := by
        calc ((μ : ℂ) • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) (v n)
            = ((μ : ℂ) - lam n) • v n +
                (lam n • (1 : L2Interval a b →L[ℂ] L2Interval a b) -
                  finiteHilbertOp a b) (v n) := by
              simp only [sub_apply, smul_apply, one_def, id_apply, sub_smul]
              abel
          _ = ((μ : ℂ) - lam n) • v n +
                ((‖u n‖ : ℝ)⁻¹ : ℂ) •
                  ((lam n • (1 : L2Interval a b →L[ℂ] L2Interval a b) -
                    finiteHilbertOp a b) (u n)) := by
              rw [hv_eq, map_smul]
      rw [hsplit_op]
      calc ‖((μ : ℂ) - lam n) • v n +
              ((‖u n‖ : ℝ)⁻¹ : ℂ) •
                ((lam n • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) (u n))‖
          ≤ ‖((μ : ℂ) - lam n) • v n‖ +
              ‖((‖u n‖ : ℝ)⁻¹ : ℂ) •
                ((lam n • (1 : L2Interval a b →L[ℂ] L2Interval a b) -
                  finiteHilbertOp a b) (u n))‖ :=
            norm_add_le _ _
        _ = ‖(μ : ℂ) - lam n‖ * ‖v n‖ +
              ‖u n‖⁻¹ * ‖(lam n • (1 : L2Interval a b →L[ℂ] L2Interval a b) -
                finiteHilbertOp a b) (u n)‖ := by
            rw [norm_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        _ ≤ ‖(μ : ℂ) - lam n‖ * 1 + ‖u n‖⁻¹ * (C_res + C_out) := by
            rw [hv_norm n]
            gcongr
        _ = ‖(μ : ℂ) - lam n‖ + (C_res + C_out) * ‖u n‖⁻¹ := by ring
    have hlim_rhs : Tendsto (fun n : ℕ ↦ ‖(μ : ℂ) - lam n‖ + (C_res + C_out) * ‖u n‖⁻¹)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ ↦ (μ : ℂ) - lam n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (μ : ℂ))).sub hlam_tend
      have h1 : Tendsto (fun n : ℕ ↦ ‖(μ : ℂ) - lam n‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hsub
      have h2 : Tendsto (fun n : ℕ ↦ (C_res + C_out) * ‖u n‖⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnorm_tend)
      simpa using h1.add h2
    exact squeeze_zero_norm' hbound_ev hlim_rhs
  exact mem_spectrum_of_approx_eigen (finiteHilbertOp a b) (μ : ℂ) v hv_norm hv_tend

/-- For $a < b$, the spectrum of `finiteHilbertOp a b` on $L^2((a, b); \mathbb{C})$ equals
$[-1, 1]$. -/
theorem spectrum_finiteHilbertOp {a b : ℝ} (hab : a < b) :
    spectrum ℂ (finiteHilbertOp a b) = unitRealIntervalℂ := by
  refine Subset.antisymm ?_ ?_
  · exact (finiteHilbertOp a b).spectrum_subset_closure_numericalRange.trans
      ((closure_mono (numericalRange_finiteHilbertOp_subset a b)).trans
        isClosed_unitRealIntervalℂ.closure_eq.subset)
  · have hopen : Complex.ofReal '' Ioo (-1 : ℝ) 1 ⊆ spectrum ℂ (finiteHilbertOp a b) := by
      rintro z ⟨μ, hμ, rfl⟩
      exact mem_spectrum_finiteHilbertOp_of_mem_Ioo hab hμ
    have hcl : closure (Complex.ofReal '' Ioo (-1 : ℝ) 1) ⊆ spectrum ℂ (finiteHilbertOp a b) :=
      (closure_mono hopen).trans (spectrum.isClosed (finiteHilbertOp a b)).closure_eq.subset
    have heq : unitRealIntervalℂ ⊆ closure (Complex.ofReal '' Ioo (-1 : ℝ) 1) := by
      change Complex.ofReal '' Icc (-1 : ℝ) 1 ⊆ closure (Complex.ofReal '' Ioo (-1 : ℝ) 1)
      rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
      exact image_closure_subset_closure_image Complex.continuous_ofReal
    exact heq.trans hcl

/-- For $a < b$, the closure of the numerical range of `finiteHilbertOp a b` equals $[-1, 1]$. -/
theorem closure_numericalRange_finiteHilbertOp {a b : ℝ} (hab : a < b) :
    closure (finiteHilbertOp a b).numericalRange = unitRealIntervalℂ := by
  refine Subset.antisymm ?_ ?_
  · exact (closure_mono (numericalRange_finiteHilbertOp_subset a b)).trans
      isClosed_unitRealIntervalℂ.closure_eq.subset
  · exact (spectrum_finiteHilbertOp hab).symm.subset.trans
      (finiteHilbertOp a b).spectrum_subset_closure_numericalRange

/-- Exact resolvent norm identity from Proposition 2.1 (`\eqref{E:Res1D}`): for $a < b$ and
$\lambda \notin [-1, 1]$, `‖(lam • 1 - A_Ω)⁻¹‖ = dist(lam, [-1, 1])⁻¹`. -/
theorem norm_resolvent_finiteHilbertOp_eq {a b : ℝ} (hab : a < b) {lam : ℂ}
    (hlam : lam ∉ unitRealIntervalℂ) :
    ‖((isUnit_sub_of_numericalRange_subset (lam := lam) (numericalRange_finiteHilbertOp_subset a b)
      (by rw [isClosed_unitRealIntervalℂ.closure_eq]; exact hlam)).unit.inv :
        L2Interval a b →L[ℂ] L2Interval a b)‖ =
      (Metric.infDist lam unitRealIntervalℂ)⁻¹ := by
  have hlam' : lam ∉ closure unitRealIntervalℂ := by
    rwa [isClosed_unitRealIntervalℂ.closure_eq]
  refine le_antisymm ?_ ?_
  · exact norm_resolvent_le_infDist_of_numericalRange_subset nonempty_unitRealIntervalℂ
      (numericalRange_finiteHilbertOp_subset a b) hlam'
  · exact inv_infDist_le_norm_resolvent (S := unitRealIntervalℂ) isCompact_unitRealIntervalℂ
      nonempty_unitRealIntervalℂ (spectrum_finiteHilbertOp hab).symm.subset
      (isUnit_sub_of_numericalRange_subset (lam := lam)
        (numericalRange_finiteHilbertOp_subset a b) hlam')

end Papers.arxiv_2303_13693
