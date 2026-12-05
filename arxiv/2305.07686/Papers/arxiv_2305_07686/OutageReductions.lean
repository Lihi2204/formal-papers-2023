module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Tyrovolas, Sotiris A. Tegos,
   Vasilis K. Papanikolaou, Yue Xiao, Prodromos-Vasileios Mekikis, Panagiotis D. Diamantoulakis,
   Sotiris Ioannidis, Christos K. Liaskos, George K. Karagiannidis, "Zero-Energy Reconfigurable
   Intelligent Surfaces (zeRIS)", arXiv:2305.07686 (v1), https://arxiv.org/abs/2305.07686.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07686.ChannelModel
public import Papers.arxiv_2305_07686.DistributionTheory
public import Papers.arxiv_2305_07686.OutageApproximations
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import PaperLib.Probability.Moments.GaussianMomentMatching
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.BesselI
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.FoldedNormal.Quantile
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Nakagami.Moments
import TauCeti.Probability.HasLaw

/-!
# Zero-Energy Reconfigurable Intelligent Surfaces: Exact Stochastic Reductions and Convergence

This module formalizes the exact stochastic inclusion-exclusion reductions, Gamma and fourth-order
Nakagami-`m` moment-matching theorems, exact small-element boundary regimes, and quantitative
Berry–Esseen Gaussian and folded-normal convergence rates for BS-side and UE-side zero-energy
reconfigurable intelligent surfaces (zeRIS) across Power Splitting (PS), Time Switching (TS), and
Element Splitting (ES) under standard Lean axioms.

## Main declarations

- BS-side stochastic reductions, moment matching, exact regimes, and Berry–Esseen bounds:
  `bsPSOutage_exact_factorization`, `bsPSOutage_moment_matching`,
  `bsPSOutage_phasor_re_berry_esseen`, `bsPSOutage_foldedNormal_berry_esseen`,
  `bsPSOutage_berry_esseen`, `bsPSOutage_phasor_norm_le`, `bsPSOutage_amp_sum_berry_esseen`,
  `bsTSOutage_exact_of_le`, `bsTSOutage_exact_of_lt`, `bsTSOutage_moment_matching`,
  `bsESOutage_exact_of_le`, `bsESOutage_exact_of_lt`, `bsESOutage_moment_matching`, and
  `bsESOutage_exact_of_N2_eq_one`.
- UE-side stochastic reductions, moment matching, and exact two-element ES reduction:
  `uePSOutage_exact`, `uePSOutage_moment_matching`, `ueTSOutage_exact`,
  `ueTSOutage_moment_matching`, `ueESOutage_exact_factorization`, `ueESOutage_moment_matching`,
  and `ueESOutage_exact_of_one`.

## Source correspondence

- Section III.A, Propositions 1–3 (eqs. 17–34) and Appendix A (eqs. 46–56): BS-side PS, TS,
  and ES stochastic derivations, folded-normal / Gamma / Nakagami-`m` moment matching, and exact
  `N₂ = 1` ES reduction.
- Section III.B, Propositions 4–6 (eqs. 35–45): UE-side PS, TS, and ES stochastic derivations,
  disjoint-element factorization, and exact `N₁ = N₂ = 1` ES reduction.

## Formalization Notes

None (all closed-form approximations use the corrected expressions from `OutageApproximations`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2305_07686

private local instance factTwoPiPos_outageReductions : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-! ### Private Measure-Theoretic and Berry–Esseen Helpers -/

private lemma fourier_one_coe_eq (x : ℝ) :
    fourier (1 : ℤ) (x : AddCircle (2 * π)) = Complex.exp ((x : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1; push_cast
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

private lemma measureReal_le_or_le_of_indepFun {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsFiniteMeasure P] {X Y : Ω₀ → ℝ} (hind : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (a b : ℝ) :
    P.real {ω | X ω ≤ a ∨ Y ω ≤ b} =
      P.real {ω | X ω ≤ a} + P.real {ω | Y ω ≤ b} -
        P.real {ω | X ω ≤ a} * P.real {ω | Y ω ≤ b} := by
  let X₀ := hX.mk X
  let Y₀ := hY.mk Y
  have hind₀ : IndepFun X₀ Y₀ P := hind.congr hX.ae_eq_mk hY.ae_eq_mk
  have hSY : MeasurableSet {ω | Y₀ ω ≤ b} := hY.measurable_mk measurableSet_Iic
  have hset_or : {ω | X ω ≤ a ∨ Y ω ≤ b} =ᵐ[P] ({ω | X₀ ω ≤ a} ∪ {ω | Y₀ ω ≤ b} : Set Ω₀) := by
    filter_upwards [hX.ae_eq_mk, hY.ae_eq_mk] with ω hωX hωY
    dsimp [X₀, Y₀]; rw [hωX, hωY]; rfl
  have hset_X : {ω | X ω ≤ a} =ᵐ[P] {ω | X₀ ω ≤ a} := by
    filter_upwards [hX.ae_eq_mk] with ω hωX; dsimp [X₀]; rw [hωX]
  have hset_Y : {ω | Y ω ≤ b} =ᵐ[P] {ω | Y₀ ω ≤ b} := by
    filter_upwards [hY.ae_eq_mk] with ω hωY; dsimp [Y₀]; rw [hωY]
  have hinter : P ({ω | X₀ ω ≤ a} ∩ {ω | Y₀ ω ≤ b}) =
      P {ω | X₀ ω ≤ a} * P {ω | Y₀ ω ≤ b} := by
    simpa [Set.preimage, Set.Iic] using
      hind₀.measure_inter_preimage_eq_mul (Iic a) (Iic b) measurableSet_Iic measurableSet_Iic
  have hinter_real : P.real ({ω | X₀ ω ≤ a} ∩ {ω | Y₀ ω ≤ b}) =
      P.real {ω | X₀ ω ≤ a} * P.real {ω | Y₀ ω ≤ b} := by
    simp [Measure.real, hinter, ENNReal.toReal_mul]
  rw [measureReal_congr hset_or, measureReal_congr hset_X, measureReal_congr hset_Y]
  linarith [measureReal_union_add_inter (μ := P) (s := {ω | X₀ ω ≤ a})
    (t := {ω | Y₀ ω ≤ b}) hSY]

private lemma iid_sum_berry_esseen {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {Y : Fin N → Ω₀ → ℝ} (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) ν P)
    (hint3 : Integrable (fun u : ℝ ↦ |u - ∫ t, t ∂ν| ^ 3) ν)
    (hvar : 0 < variance id ν) (x : ℝ) :
    |P.real {ω | ∑ i, Y i ω ≤ x} -
      cdf (gaussianReal ((N : ℝ) * ∫ t, t ∂ν) ((N : ℝ) * variance id ν).toNNReal) x| ≤
      (27 * (∫ u, |u - ∫ t, t ∂ν| ^ 3 ∂ν) / (√(variance id ν)) ^ 3) *
        (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  set μ₀ : ℝ := ∫ t, t ∂ν
  set v₀ : ℝ := variance id ν
  have hint_sub : Integrable (fun u : ℝ ↦ u - μ₀) ν := by
    refine ((integrable_const (1 : ℝ)).add hint3).mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_or_gt |u - μ₀| 1 with h | h
    · linarith [pow_nonneg (abs_nonneg (u - μ₀)) 3]
    · linarith [pow_le_pow_right₀ h.le (by omega : 1 ≤ 3)]
  let X : ℕ → Ω₀ → ℝ := fun j ω ↦ if h : j < N then Y ⟨j, h⟩ ω - μ₀ else 0
  have hX_meas : ∀ j < N, AEMeasurable (X j) P := fun j hj ↦ by
    rw [show X j = fun ω ↦ Y ⟨j, hj⟩ ω - μ₀ from funext fun ω ↦ dite_eq_left hj]
    exact (hY ⟨j, hj⟩).aemeasurable.sub_const μ₀
  have hindX : iIndepFun ((Finset.range N).restrict X) P := by
    let g : Finset.range N → Fin N := fun k ↦ ⟨k.1, Finset.mem_range.mp k.2⟩
    have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)
    have hcomp := (hind.comp (fun _ u ↦ u - μ₀) (fun _ ↦ measurable_sub_const μ₀)).precomp hg
    rwa [show (Finset.range N).restrict X = fun k ω ↦ Y (g k) ω - μ₀ from
      funext fun k ↦ funext fun ω ↦ dite_eq_left (Finset.mem_range.mp k.2)]
  have hint3X : ∀ j < N, Integrable (fun ω ↦ |X j ω| ^ 3) P := fun j hj ↦ by
    rw [show (fun ω ↦ |X j ω| ^ 3) = fun ω ↦ |Y ⟨j, hj⟩ ω - μ₀| ^ 3 from
      funext fun ω ↦ by simp [X, hj]]
    exact (hY ⟨j, hj⟩).integrable_fun_comp hint3
  have hmeanX : ∀ j < N, ∫ ω, X j ω ∂P = 0 := fun j hj ↦ by
    have hcomp : (fun ω ↦ Y ⟨j, hj⟩ ω - μ₀) = (fun u : ℝ ↦ u - μ₀) ∘ Y ⟨j, hj⟩ := rfl
    rw [show (fun ω ↦ X j ω) = fun ω ↦ Y ⟨j, hj⟩ ω - μ₀ from funext fun ω ↦ dite_eq_left hj,
      hcomp,
      (hY ⟨j, hj⟩).integral_comp (by fun_prop : Continuous fun u : ℝ ↦ u - μ₀).aestronglyMeasurable]
    have hint_id : Integrable (fun u : ℝ ↦ u) ν :=
      (hint_sub.add (integrable_const μ₀)).congr (ae_of_all _ fun u ↦ by simp)
    rw [integral_sub hint_id (integrable_const μ₀), integral_const, probReal_univ, one_smul]
    exact sub_self μ₀
  have hB_eq : ∑ j ∈ Finset.range N, ∫ ω, X j ω ^ 2 ∂P = (N : ℝ) * v₀ := by
    rw [Finset.sum_congr rfl (fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      have hcomp : (fun ω ↦ (Y ⟨j, hj'⟩ ω - μ₀) ^ 2) =
          (fun u : ℝ ↦ (u - μ₀) ^ 2) ∘ Y ⟨j, hj'⟩ := rfl
      rw [show (fun ω ↦ X j ω ^ 2) = fun ω ↦ (Y ⟨j, hj'⟩ ω - μ₀) ^ 2 from
        funext fun ω ↦ by simp [X, hj'], hcomp,
        (hY ⟨j, hj'⟩).integral_comp
          (by fun_prop : Continuous fun u : ℝ ↦ (u - μ₀) ^ 2).aestronglyMeasurable]),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show v₀ = ∫ x : ℝ, (x - μ₀) ^ 2 ∂ν from variance_eq_integral aemeasurable_id]
  have hn_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hB_pos : 0 < ∑ j ∈ Finset.range N, ∫ ω, X j ω ^ 2 ∂P := hB_eq.symm ▸ mul_pos hn_pos hvar
  have hcube_eq : ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ 3 ∂P =
      (N : ℝ) * ∫ u, |u - μ₀| ^ 3 ∂ν := by
    rw [Finset.sum_congr rfl (fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      have hcomp : (fun ω ↦ |Y ⟨j, hj'⟩ ω - μ₀| ^ 3) =
          (fun u : ℝ ↦ |u - μ₀| ^ 3) ∘ Y ⟨j, hj'⟩ := rfl
      rw [show (fun ω ↦ |X j ω| ^ 3) = fun ω ↦ |Y ⟨j, hj'⟩ ω - μ₀| ^ 3 from
        funext fun ω ↦ by simp [X, hj'], hcomp,
        (hY ⟨j, hj'⟩).integral_comp
          (by fun_prop : Continuous fun u : ℝ ↦ |u - μ₀| ^ 3).aestronglyMeasurable]),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let z : ℝ := (x - (N : ℝ) * μ₀) / √((N : ℝ) * v₀)
  have hbdd : BddAbove (Set.range fun y : ℝ ↦
      |P.real {ω | (√(∑ j ∈ Finset.range N, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
        ∑ j ∈ Finset.range N, X j ω ≤ y} - cdf (gaussianReal 0 1) y|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, rfl⟩
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (cdf_nonneg _ _)]
    linarith [measureReal_le_one (μ := P)
      (s := {ω | (√(∑ j ∈ Finset.range N, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
        ∑ j ∈ Finset.range N, X j ω ≤ y}),
      cdf_le_one (gaussianReal 0 1) y]
  have hbe := (le_csSup hbdd (Set.mem_range_self z)).trans
    (sSup_abs_measureReal_sum_le_sub_cdf_gaussianReal_le_div hX_meas hindX hint3X hmeanX hB_pos)
  have hsqrt_pos : 0 < √((N : ℝ) * v₀) := Real.sqrt_pos.mpr (mul_pos hn_pos hvar)
  have hset_eq : {ω | (√(∑ j ∈ Finset.range N, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
      ∑ j ∈ Finset.range N, X j ω ≤ z} = {ω | ∑ i, Y i ω ≤ x} := by
    ext ω
    have hsum : ∑ j ∈ Finset.range N, X j ω = (∑ i, Y i ω) - (N : ℝ) * μ₀ := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X j ω)]
      have hterm : ∀ i : Fin N, X i.1 ω = Y i ω - μ₀ := fun i ↦ dite_eq_left i.2
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    simp only [Set.mem_ofPred_eq]; rw [hB_eq, hsum]
    simp only [z, inv_mul_eq_div, div_le_div_iff_of_pos_right hsqrt_pos, sub_le_sub_iff_right]
  have hV_ne : ((N : ℝ) * v₀).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (mul_pos hn_pos hvar)).ne'
  have hcdf_eq : cdf (gaussianReal 0 1) z =
      cdf (gaussianReal ((N : ℝ) * μ₀) ((N : ℝ) * v₀).toNNReal) x := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one ((N : ℝ) * μ₀) hV_ne x,
      Real.coe_toNNReal _ (mul_pos hn_pos hvar).le]
  rw [hset_eq, hcdf_eq] at hbe
  refine hbe.trans_eq ?_
  rw [hcube_eq, hB_eq, Real.sqrt_mul hn_pos.le, mul_pow,
    show (√(N : ℝ)) ^ 3 = (N : ℝ) * √(N : ℝ) by
      calc (√(N : ℝ)) ^ 3 = (√(N : ℝ)) ^ 2 * √(N : ℝ) := by ring
        _ = (N : ℝ) * √(N : ℝ) := by rw [Real.sq_sqrt hn_pos.le],
    Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
  have hsqn : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsqv : √v₀ ≠ 0 := (Real.sqrt_pos.mpr hvar).ne'
  field_simp [hn_pos.ne', hsqn, hsqv]

private lemma abs_sum_berry_esseen_foldedNormal {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {S : Ω₀ → ℝ} (hS : AEMeasurable S P)
    {mu sigma2 C : ℝ} (hsigma2 : 0 < sigma2)
    (hbe : ∀ x : ℝ, |P.real {ω | S ω ≤ x} -
      cdf (gaussianReal mu sigma2.toNNReal) x| ≤ C)
    {w : ℝ} (hw : 0 ≤ w) :
    |P.real {ω | |S ω| ≤ w} - foldedNormalCdfExpr mu sigma2 w| ≤ 2 * C := by
  set σ : ℝ := √sigma2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hsigma2
  have hV_ne : sigma2.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hsigma2).ne'
  have hbe_std : ∀ x : ℝ, |P.real {ω | S ω ≤ x} -
      cdf (gaussianReal 0 1) ((x - mu) / σ)| ≤ C := fun x ↦ by
    have h := hbe x
    rwa [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one mu hV_ne x,
      Real.coe_toNNReal sigma2 hsigma2.le] at h
  have hfold_eq : foldedNormalCdfExpr mu sigma2 w =
      cdf (gaussianReal 0 1) ((w - mu) / σ) - cdf (gaussianReal 0 1) ((-w - mu) / σ) := by
    rw [← cdf_foldedNormalMeasure_eq_foldedNormalCdfExpr hsigma2 hw,
      TauCeti.Probability.cdf_foldedNormalMeasure_eq_sub_of_nonneg hσ_pos hw]
  let S₀ : Ω₀ → ℝ := hS.mk S
  have hS_eq : ∀ p : ℝ → Prop, P.real {ω | p (S ω)} = P.real {ω | p (S₀ ω)} := fun p ↦
    measureReal_congr (by filter_upwards [hS.ae_eq_mk] with ω hω; dsimp [S₀]; rw [hω])
  have hset_sdiff : {ω | |S₀ ω| ≤ w} = {ω | S₀ ω ≤ w} \ {ω | S₀ ω < -w} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, abs_le, not_lt]; tauto
  have hsub : {ω | S₀ ω < -w} ⊆ {ω | S₀ ω ≤ w} := fun ω (hω : S₀ ω < -w) ↦ by
    change S₀ ω ≤ w; linarith
  have hsdiff_prob : P.real {ω | |S ω| ≤ w} =
      P.real {ω | S ω ≤ w} - P.real {ω | S ω < -w} := by
    rw [hS_eq (fun x ↦ |x| ≤ w), hS_eq (· ≤ w), hS_eq (· < -w), hset_sdiff,
      measureReal_sdiff hsub (hS.measurable_mk measurableSet_Iio)]
  have hlt_upper : P.real {ω | S ω < -w} ≤ cdf (gaussianReal 0 1) ((-w - mu) / σ) + C := by
    have hmono : P.real {ω | S ω < -w} ≤ P.real {ω | S ω ≤ -w} :=
      measureReal_mono fun ω (h : S ω < -w) ↦ h.le
    linarith [(abs_le.mp (hbe_std (-w))).2]
  have hlt_lower : cdf (gaussianReal 0 1) ((-w - mu) / σ) - C ≤ P.real {ω | S ω < -w} := by
    let u : ℕ → ℝ := fun n ↦ (-w - 1 / ((n : ℝ) + 1) - mu) / σ
    have hu_lim : Tendsto u atTop (𝓝 ((-w - mu) / σ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [u, sub_zero] using ((tendsto_const_nhds.sub h1).sub_const mu).div_const σ
    have hcdf_eq : (fun x : ℝ ↦ (cdf (gaussianReal 0 1) x : ℝ)) =
        fun x : ℝ ↦ (1 + TauCeti.Real.erf (x / √2)) / 2 :=
      funext TauCeti.Probability.cdf_gaussianReal_zero_one
    have hcont : Continuous fun x : ℝ ↦ (cdf (gaussianReal 0 1) x : ℝ) := by
      rw [hcdf_eq]; fun_prop
    refine le_of_tendsto ((hcont.continuousAt.tendsto.comp hu_lim).sub_const C)
      (eventually_atTop.2 ⟨0, fun n _ ↦ ?_⟩)
    have hmono : P.real {ω | S ω ≤ -w - 1 / ((n : ℝ) + 1)} ≤ P.real {ω | S ω < -w} :=
      measureReal_mono fun ω (hω : S ω ≤ -w - 1 / ((n : ℝ) + 1)) ↦ by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        change S ω < -w; linarith
    have hu_n : u n = ((-w - 1 / ((n : ℝ) + 1)) - mu) / σ := rfl
    have hbe_n := (abs_le.mp (hbe_std (-w - 1 / ((n : ℝ) + 1)))).1
    change (cdf (gaussianReal 0 1) (u n) : ℝ) - C ≤ P.real {ω | S ω < -w}
    rw [hu_n]; linarith
  have h1 := abs_le.mp (hbe_std w)
  rw [hsdiff_prob, hfold_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma filter_lt_eq_map_emb {N K : ℕ} (hK : K ≤ N) :
    Finset.univ.filter (fun i : Fin N ↦ i.1 < K) =
      (Finset.univ : Finset (Fin K)).map
        ⟨fun k ↦ ⟨k.1, k.2.trans_le hK⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩

private lemma filter_ge_eq_map_emb {N K1 K2 : ℕ} (hN : K1 + K2 = N) :
    Finset.univ.filter (fun i : Fin N ↦ K1 ≤ i.1) =
      (Finset.univ : Finset (Fin K2)).map
        ⟨fun k ↦ ⟨K1 + k.1, by omega⟩,
          fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩ := by
  ext i
  have hiN := i.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  refine ⟨fun hi ↦ ⟨⟨i.1 - K1, by omega⟩, Fin.ext ?_⟩, ?_⟩
  · change K1 + (i.1 - K1) = i.1; omega
  · rintro ⟨k, rfl⟩; change K1 ≤ K1 + k.1; omega

private lemma matchesRealMomentsUpTo_two_nakagami_emb_sq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {N K : ℕ} (hK : 0 < K) {m Omega : ℝ} (hm : 0 < m) (hOmega : 0 < Omega)
    {X : Fin N → Ω₀ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (TauCeti.Probability.nakagamiMeasure m Omega) P)
    (emb : Fin K ↪ Fin N) :
    ProbabilityTheory.MatchesRealMomentsUpTo 2
      (P.map (fun ω ↦ (∑ i ∈ (Finset.univ : Finset (Fin K)).map emb, X i ω) ^ 2))
      (gammaMeasure (esShape K m Omega) (esShape K m Omega / esSecondMoment K m Omega)) := by
  rw [show (fun ω ↦ (∑ i ∈ (Finset.univ : Finset (Fin K)).map emb, X i ω) ^ 2) =
      fun ω ↦ (∑ k : Fin K, X (emb k) ω) ^ 2 from funext fun ω ↦ by rw [Finset.sum_map]]
  exact matchesRealMomentsUpTo_two_nakagami_sum_sq hK hm hOmega
    (hindep.precomp emb.injective) (fun k ↦ hX (emb k))

/-! ### 1. BS-Side Stochastic Reductions, Moment Matching, and Quantitative Berry–Esseen Bounds -/

/-- Exact stochastic inclusion-exclusion factorization of the BS-side Power Splitting (PS) joint
outage probability into the independent unit-phasor sum outage and amplitude sum outage events. -/
theorem bsPSOutage_exact_factorization {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {link : ZeRISLink} (hlink : AdmissibleLink link)
    {rho Rthr : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1) (hR : 0 ≤ Rthr)
    {h1 h2 : Fin link.N → Ω₀ → ℂ} (hh1 : ∀ i ω, ‖h1 i ω‖ = 1)
    {Θ2 : Fin link.N → Ω₀ → AddCircle (2 * π)}
    (hΘ2 : ∀ i ω, Θ2 i ω = (Complex.arg (h2 i ω) : AddCircle (2 * π)))
    (hmeasΘ : ∀ i, AEMeasurable (Θ2 i) P)
    (hmeasH2 : ∀ i, AEMeasurable (fun ω ↦ ‖h2 i ω‖) P)
    (hindep : IndepFun (fun ω i ↦ Θ2 i ω) (fun ω i ↦ ‖h2 i ω‖) P) :
    jointOutageProb P
        (fun ω ↦ psEnergyHarvested link rho (fun i ↦ h1 i ω) (fun i ↦ h2 i ω))
        (fun _ ↦ psEnergyReq link)
        (fun ω ↦ psRate link rho (fun i ↦ h1 i ω) (fun i ↦ h2 i ω))
        Rthr =
      P.real {ω | ‖∑ i, fourier 1 (Θ2 i ω)‖ ≤ psHarvestThresh link rho} +
        P.real {ω | ∑ i, ‖h2 i ω‖ ≤ psRateThresh link rho Rthr} -
        P.real {ω | ‖∑ i, fourier 1 (Θ2 i ω)‖ ≤ psHarvestThresh link rho} *
          P.real {ω | ∑ i, ‖h2 i ω‖ ≤ psRateThresh link rho Rthr} := by
  let X : Ω₀ → ℝ := fun ω ↦ ‖∑ i : Fin link.N, fourier 1 (Θ2 i ω)‖
  let Y : Ω₀ → ℝ := fun ω ↦ ∑ i : Fin link.N, ‖h2 i ω‖
  have hevent :
      {ω | psEnergyHarvested link rho (fun i ↦ h1 i ω) (fun i ↦ h2 i ω) ≤ psEnergyReq link ∨
        psRate link rho (fun i ↦ h1 i ω) (fun i ↦ h2 i ω) ≤ Rthr} =
      {ω | X ω ≤ psHarvestThresh link rho ∨ Y ω ≤ psRateThresh link rho Rthr} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    have hE := psEnergyHarvested_le_psEnergyReq_iff_bs hlink hrho0 (fun i ↦ hh1 i ω)
      (h2 := fun i ↦ h2 i ω)
    rw [show (∑ i : Fin link.N, Complex.exp (((Complex.arg (h2 i ω) : ℝ) : ℂ) * Complex.I)) =
      ∑ i : Fin link.N, fourier 1 (Θ2 i ω) from
      Finset.sum_congr rfl fun i _ ↦ by rw [hΘ2 i ω, fourier_one_coe_eq]] at hE
    have hRate := psRate_le_iff hlink hrho1 hR (fun i ↦ h1 i ω) (fun i ↦ h2 i ω)
    rw [show (∑ i : Fin link.N, ‖h1 i ω‖ * ‖h2 i ω‖) = ∑ i : Fin link.N, ‖h2 i ω‖ from
      Finset.sum_congr rfl fun i _ ↦ by rw [hh1 i ω, one_mul]] at hRate
    exact or_congr hE hRate
  have hf1 : Measurable (fun θ : Fin link.N → AddCircle (2 * π) ↦ ‖∑ i, fourier 1 (θ i)‖) :=
    (by fun_prop : Continuous fun θ : Fin link.N → AddCircle (2 * π) ↦
      ‖∑ i, fourier 1 (θ i)‖).measurable
  have hf2 : Measurable (fun r : Fin link.N → ℝ ↦ ∑ i, r i) :=
    (by fun_prop : Continuous fun r : Fin link.N → ℝ ↦ ∑ i, r i).measurable
  rw [jointOutageProb_def, hevent]
  exact measureReal_le_or_le_of_indepFun (hindep.comp hf1 hf2)
    (hf1.comp_aemeasurable (aemeasurable_pi_iff.mpr hmeasΘ))
    (hf2.comp_aemeasurable (aemeasurable_pi_iff.mpr hmeasH2)) _ _

/-- Second-order Gamma moment matching for the BS-side Power Splitting (PS) amplitude sum
`∑ i, ‖h₂ᵢ‖`. -/
theorem bsPSOutage_moment_matching {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {link : ZeRISLink} (hlink : AdmissibleLink link) {m Omega : ℝ} (hm : 0 < m)
    (hOmega : 0 < Omega) {h2 : Fin link.N → Ω₀ → ℂ}
    (hindep : iIndepFun (fun i ω ↦ ‖h2 i ω‖) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ ‖h2 i ω‖) (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    ProbabilityTheory.MatchesRealMomentsUpTo 2
      (P.map (fun ω ↦ ∑ i, ‖h2 i ω‖))
      (gammaMeasure (nakagamiSumShape link.N m) (1 / nakagamiSumScale m Omega)) :=
  matchesRealMomentsUpTo_two_nakagami_sum hlink.N_pos hm hOmega hindep hLaw

private lemma abdi_cos_law_moments {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa) :
    let ν := (abdiPhaseMeasure K kappa).map (fun θ : AddCircle (2 * π) ↦ (fourier 1 θ).re)
    IsProbabilityMeasure ν ∧
      (∫ u, u ∂ν = abdiTrigMoment K kappa 1) ∧
      (variance id ν = (1 + abdiTrigMoment K kappa 2 - 2 * abdiTrigMoment K kappa 1 ^ 2) / 2) ∧
      (0 < variance id ν) ∧
      (Integrable (fun u : ℝ ↦ |u - ∫ t, t ∂ν| ^ 3) ν) ∧
      (∫ u, |u - ∫ t, t ∂ν| ^ 3 ∂ν ≤ 8) := by
  have hpμ := isProbabilityMeasure_abdiPhaseMeasure hK hkappa
  let f : AddCircle (2 * π) → ℝ := fun θ ↦ (fourier 1 θ).re
  have hf_cont : Continuous f := Complex.continuous_re.comp (fourier 1).continuous
  let ν : Measure ℝ := (abdiPhaseMeasure K kappa).map f
  have hpν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hf_cont.aemeasurable).mpr hpμ
  have hE1 : ∫ u, u ∂ν = abdiTrigMoment K kappa 1 := by
    dsimp [ν]; rw [integral_map hf_cont.aemeasurable (by fun_prop)]
    exact integral_cos_abdiPhaseMeasure hK hkappa 1
  have hsq_id : ∀ θ : AddCircle (2 * π), f θ ^ 2 = (1 + (fourier 2 θ).re) / 2 := fun θ ↦ by
    induction θ using QuotientAddGroup.induction_on with | H x =>
    have h1 := fourier_one_coe_eq x
    have h2 : fourier 2 (x : AddCircle (2 * π)) =
        Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I) := by
      rw [fourier_coe_apply]; congr 1; push_cast
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
    change (fourier 1 (x : AddCircle (2 * π))).re ^ 2 = _
    rw [h1, h2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]
    ring
  have hE2 : ∫ u, u ^ 2 ∂ν = (1 + abdiTrigMoment K kappa 2) / 2 := by
    dsimp [ν]; rw [integral_map hf_cont.aemeasurable (continuous_pow 2).aestronglyMeasurable]
    simp_rw [hsq_id]
    have hint2 : Integrable (fun θ : AddCircle (2 * π) ↦ (fourier 2 θ).re)
        (abdiPhaseMeasure K kappa) :=
      (Complex.continuous_re.comp (fourier 2).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_div, integral_add (integrable_const 1) hint2, integral_const, probReal_univ,
      one_smul]
    congr 1; simpa using integral_cos_abdiPhaseMeasure hK hkappa 2
  have hmem2 : MemLp id 2 ν := by
    refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    refine (ae_map_iff hf_cont.aemeasurable (measurableSet_Iic.preimage measurable_norm)).mpr ?_
    exact ae_of_all _ fun θ ↦ (Complex.abs_re_le_norm (fourier 1 θ)).trans_eq (by simp)
  have hvar_eq : variance id ν =
      (1 + abdiTrigMoment K kappa 2 - 2 * abdiTrigMoment K kappa 1 ^ 2) / 2 := by
    rw [variance_eq_sub hmem2]; change (∫ u, u ^ 2 ∂ν) - (∫ u, u ∂ν) ^ 2 = _; rw [hE1, hE2]; ring
  have hvar_pos : 0 < variance id ν := by
    have hpos1 := abdiPhasorVar_pos one_pos hK hkappa
    rw [abdiPhasorVar_def, Nat.cast_one] at hpos1; linarith
  have hbound : ∀ θ : AddCircle (2 * π), |f θ - abdiTrigMoment K kappa 1| ^ 3 ≤ 8 := fun θ ↦ by
    have hf_le : |f θ| ≤ 1 := (Complex.abs_re_le_norm (fourier 1 θ)).trans_eq (by simp)
    have hm_le : |abdiTrigMoment K kappa 1| ≤ 1 :=
      (abs_of_nonneg (abdiTrigMoment_nonneg hK hkappa 1)).trans_le
        (abdiTrigMoment_le_one hK hkappa 1)
    have hdiff_le : |f θ - abdiTrigMoment K kappa 1| ≤ 2 := by
      linarith [abs_sub (f θ) (abdiTrigMoment K kappa 1)]
    calc |f θ - abdiTrigMoment K kappa 1| ^ 3
        ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hdiff_le 3
      _ = 8 := by norm_num
  have hint3_pre : Integrable (fun θ : AddCircle (2 * π) ↦
      |f θ - abdiTrigMoment K kappa 1| ^ 3) (abdiPhaseMeasure K kappa) :=
    Integrable.of_bound (by fun_prop) 8 (ae_of_all _ fun θ ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]; exact hbound θ)
  have hint3 : Integrable (fun u : ℝ ↦ |u - ∫ t, t ∂ν| ^ 3) ν := by
    dsimp [ν]; rw [hE1]
    exact (integrable_map_measure (by fun_prop) hf_cont.aemeasurable).mpr hint3_pre
  have hcube_le : ∫ u, |u - ∫ t, t ∂ν| ^ 3 ∂ν ≤ 8 := by
    dsimp [ν]; rw [hE1, integral_map hf_cont.aemeasurable (by fun_prop)]
    exact (integral_mono hint3_pre (integrable_const 8) hbound).trans_eq (by simp)
  exact ⟨hpν, hE1, hvar_eq, hvar_pos, hint3, hcube_le⟩

/-- Quantitative Berry–Esseen Gaussian convergence of the real part of the BS-side Power Splitting
(PS) unit-phasor sum `∑ i, Re(exp(j Θ₂ᵢ))` at rate `O(N ^ (-1/2))`. -/
theorem bsPSOutage_phasor_re_berry_esseen {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {link : ZeRISLink} (hlink : AdmissibleLink link)
    {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa)
    {Θ2 : Fin link.N → Ω₀ → AddCircle (2 * π)} (hindep : iIndepFun Θ2 P)
    (hΘ : ∀ i, HasLaw (Θ2 i) (abdiPhaseMeasure K kappa) P) (x : ℝ) :
    |P.real {ω | ∑ i, (fourier 1 (Θ2 i ω)).re ≤ x} -
      cdf (gaussianReal (abdiPhasorMean link.N K kappa)
        (abdiPhasorVar link.N K kappa).toNNReal) x| ≤
      (216 / (√((1 + abdiTrigMoment K kappa 2 - 2 * abdiTrigMoment K kappa 1 ^ 2) / 2)) ^ 3) *
        (link.N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hpν, hE1, hvar_eq, hvar_pos, hint3, hcube_le⟩ := abdi_cos_law_moments hK hkappa
  let f : AddCircle (2 * π) → ℝ := fun θ ↦ (fourier 1 θ).re
  have hf_cont : Continuous f := Complex.continuous_re.comp (fourier 1).continuous
  have hbe := iid_sum_berry_esseen hlink.N_pos
    (hindep.comp (fun _ ↦ f) (fun _ ↦ hf_cont.measurable))
    (fun i ↦ (hasLaw_map hf_cont.aemeasurable).comp (hΘ i)) hint3 hvar_pos x
  have hmean_eq : (link.N : ℝ) * ∫ t, t ∂((abdiPhaseMeasure K kappa).map f) =
      abdiPhasorMean link.N K kappa := by rw [hE1, abdiPhasorMean_def]
  have hvar_N : (link.N : ℝ) * variance id ((abdiPhaseMeasure K kappa).map f) =
      abdiPhasorVar link.N K kappa := by rw [hvar_eq, abdiPhasorVar_def]; ring
  rw [hmean_eq, hvar_N, hvar_eq] at hbe
  refine hbe.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [div_le_div_iff_of_pos_right (pow_pos (Real.sqrt_pos.mpr (hvar_eq ▸ hvar_pos)) 3)]
  linarith

/-- Quantitative Berry–Esseen folded-normal convergence of `|∑ i, Re(exp(j Θ₂ᵢ))|` to
`foldedNormalCdfExpr (abdiPhasorMean link.N K kappa) (abdiPhasorVar link.N K kappa) w` for any
`0 ≤ w` at rate `O(N ^ (-1/2))`. -/
theorem bsPSOutage_foldedNormal_berry_esseen {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {link : ZeRISLink} (hlink : AdmissibleLink link)
    {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa)
    {Θ2 : Fin link.N → Ω₀ → AddCircle (2 * π)} (hindep : iIndepFun Θ2 P)
    (hΘ : ∀ i, HasLaw (Θ2 i) (abdiPhaseMeasure K kappa) P) {w : ℝ} (hw : 0 ≤ w) :
    |P.real {ω | |∑ i, (fourier 1 (Θ2 i ω)).re| ≤ w} -
      foldedNormalCdfExpr (abdiPhasorMean link.N K kappa) (abdiPhasorVar link.N K kappa) w| ≤
      (432 / (√((1 + abdiTrigMoment K kappa 2 - 2 * abdiTrigMoment K kappa 1 ^ 2) / 2)) ^ 3) *
        (link.N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hS : AEMeasurable (fun ω ↦ ∑ i : Fin link.N, (fourier 1 (Θ2 i ω)).re) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (Complex.continuous_re.comp (fourier 1).continuous).measurable.comp_aemeasurable
        (hΘ i).aemeasurable
  refine (abs_sum_berry_esseen_foldedNormal hS (abdiPhasorVar_pos hlink.N_pos hK hkappa)
    (bsPSOutage_phasor_re_berry_esseen hlink hK hkappa hindep hΘ) hw).trans_eq ?_
  ring

/-- Quantitative Berry–Esseen convergence of the BS-side Power Splitting (PS) folded-normal real
phasor outage probability at threshold `w₁ = psHarvestThresh link rho` with Rice factor
`K = riceFactorApprox m`. -/
theorem bsPSOutage_berry_esseen {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {link : ZeRISLink} (hlink : AdmissibleLink link) (rho : ℝ)
    {m kappa : ℝ} (hm : 1 ≤ m) (hkappa : 0 ≤ kappa)
    {Θ2 : Fin link.N → Ω₀ → AddCircle (2 * π)} (hindep : iIndepFun Θ2 P)
    (hΘ : ∀ i, HasLaw (Θ2 i) (abdiPhaseMeasure (riceFactorApprox m) kappa) P) :
    |P.real {ω | |∑ i, (fourier 1 (Θ2 i ω)).re| ≤ psHarvestThresh link rho} -
      foldedNormalCdfExpr (abdiPhasorMean link.N (riceFactorApprox m) kappa)
        (abdiPhasorVar link.N (riceFactorApprox m) kappa) (psHarvestThresh link rho)| ≤
      (432 / (√((1 + abdiTrigMoment (riceFactorApprox m) kappa 2 -
        2 * abdiTrigMoment (riceFactorApprox m) kappa 1 ^ 2) / 2)) ^ 3) *
        (link.N : ℝ) ^ (-(1 / 2 : ℝ)) :=
  bsPSOutage_foldedNormal_berry_esseen hlink (riceFactorApprox_nonneg hm) hkappa hindep hΘ
    (psHarvestThresh_nonneg link rho)

/-- Quantitative upper bound on the BS-side Power Splitting (PS) unit-phasor norm outage
probability `P(‖∑ i, exp(j Θ₂ᵢ)‖ ≤ w₁)` via the folded-normal CDF and Berry–Esseen rate. -/
theorem bsPSOutage_phasor_norm_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {link : ZeRISLink} (hlink : AdmissibleLink link) (rho : ℝ)
    {m kappa : ℝ} (hm : 1 ≤ m) (hkappa : 0 ≤ kappa)
    {Θ2 : Fin link.N → Ω₀ → AddCircle (2 * π)} (hindep : iIndepFun Θ2 P)
    (hΘ : ∀ i, HasLaw (Θ2 i) (abdiPhaseMeasure (riceFactorApprox m) kappa) P) :
    P.real {ω | ‖∑ i, fourier 1 (Θ2 i ω)‖ ≤ psHarvestThresh link rho} ≤
      foldedNormalCdfExpr (abdiPhasorMean link.N (riceFactorApprox m) kappa)
        (abdiPhasorVar link.N (riceFactorApprox m) kappa) (psHarvestThresh link rho) +
      (432 / (√((1 + abdiTrigMoment (riceFactorApprox m) kappa 2 -
        2 * abdiTrigMoment (riceFactorApprox m) kappa 1 ^ 2) / 2)) ^ 3) *
        (link.N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hmono : P.real {ω | ‖∑ i, fourier 1 (Θ2 i ω)‖ ≤ psHarvestThresh link rho} ≤
      P.real {ω | |∑ i, (fourier 1 (Θ2 i ω)).re| ≤ psHarvestThresh link rho} :=
    measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← Complex.re_sum]
      exact (Complex.abs_re_le_norm _).trans hω
  linarith [(abs_le.mp (bsPSOutage_berry_esseen hlink rho hm hkappa hindep hΘ)).2]

/-- Quantitative Berry–Esseen Gaussian convergence of the BS-side Nakagami-`m` amplitude sum
`∑ i, ‖h₂ᵢ‖` at rate `O(N ^ (-1/2))`. -/
theorem bsPSOutage_amp_sum_berry_esseen {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {link : ZeRISLink} (hlink : AdmissibleLink link)
    {m Omega : ℝ} (hm : 0 < m) (hOmega : 0 < Omega) {h2 : Fin link.N → Ω₀ → ℂ}
    (hindep : iIndepFun (fun i ω ↦ ‖h2 i ω‖) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ ‖h2 i ω‖) (TauCeti.Probability.nakagamiMeasure m Omega) P)
    (x : ℝ) :
    |P.real {ω | ∑ i, ‖h2 i ω‖ ≤ x} -
      cdf (gaussianReal (nakagamiSumShape link.N m * nakagamiSumScale m Omega)
        (nakagamiSumShape link.N m * nakagamiSumScale m Omega ^ 2).toNNReal) x| ≤
      (27 * (∫ u, |u - √(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m| ^ 3
        ∂TauCeti.Probability.nakagamiMeasure m Omega) /
        (√(Omega * (1 - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 / m))) ^ 3) *
        (link.N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let ν := TauCeti.Probability.nakagamiMeasure m Omega
  have hpν := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hOmega
  have hE1 : ∫ t, t ∂ν = √(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m :=
    TauCeti.Probability.integral_id_nakagamiMeasure hm hOmega
  have hvar_eq : variance id ν =
      Omega * (1 - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 / m) :=
    TauCeti.Probability.variance_id_nakagamiMeasure hm hOmega
  have hvar_pos : 0 < variance id ν := by
    rw [hvar_eq]
    exact mul_pos hOmega (sub_pos.mpr ((div_lt_one hm).mpr (gamma_add_half_div_gamma_sq_lt hm)))
  have hint3 : Integrable (fun u : ℝ ↦ |u - ∫ t, t ∂ν| ^ 3) ν := by
    set μ₀ : ℝ := ∫ t, t ∂ν
    have h3 : Integrable (fun u : ℝ ↦ |u| ^ 3) ν :=
      (TauCeti.Probability.integrable_pow_nakagamiMeasure m Omega 3).congr (by
        filter_upwards [TauCeti.Probability.ae_pos_nakagamiMeasure m Omega] with u hu
        rw [abs_of_pos hu])
    refine ((h3.add (integrable_const (|μ₀| ^ 3))).const_mul 4).mono' (by fun_prop)
      (ae_of_all _ fun u ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_sub u μ₀) 3,
      mul_nonneg (by positivity : 0 ≤ 3 * (|u| + |μ₀|)) (sq_nonneg (|u| - |μ₀|))]
  have hbe := iid_sum_berry_esseen hlink.N_pos hindep hLaw hint3 hvar_pos x
  have hmean_N : (link.N : ℝ) * ∫ t, t ∂ν =
      nakagamiSumShape link.N m * nakagamiSumScale m Omega := by
    rw [hE1, nakagamiSumShape_mul_nakagamiSumScale link.N hm hOmega]; ring
  have hvar_N : (link.N : ℝ) * variance id ν =
      nakagamiSumShape link.N m * nakagamiSumScale m Omega ^ 2 := by
    rw [hvar_eq, nakagamiSumShape_mul_nakagamiSumScale_sq link.N hm hOmega]; ring
  rwa [hmean_N, hvar_N, hE1, hvar_eq] at hbe

/-- Exact BS-side Time Switching (TS) outage probability when `N ≤ w₃`: `P_B^TS = 1`. -/
theorem bsTSOutage_exact_of_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {link : ZeRISLink} (hlink : AdmissibleLink link)
    {tau : ℝ} (htau0 : 0 < tau) (htau1 : tau ≤ 1) (Rthr : ℝ)
    {h1 h2 : Fin link.N → Ω₀ → ℂ} (hh1 : ∀ i ω, ‖h1 i ω‖ = 1)
    (hle : (link.N : ℝ) ≤ tsHarvestThresh link tau) :
    jointOutageProb P
        (fun ω ↦ tsEnergyHarvested link tau (fun i ↦ h1 i ω))
        (fun _ ↦ tsEnergyReq link tau)
        (fun ω ↦ tsRate link tau (fun i ↦ h1 i ω) (fun i ↦ h2 i ω))
        Rthr = 1 := by
  rw [jointOutageProb_def, show
    {ω | tsEnergyHarvested link tau (fun i ↦ h1 i ω) ≤ tsEnergyReq link tau ∨
      tsRate link tau (fun i ↦ h1 i ω) (fun i ↦ h2 i ω) ≤ Rthr} = Set.univ from
    Set.eq_univ_iff_forall.mpr fun ω ↦ Or.inl
      ((tsEnergyHarvested_le_tsEnergyReq_iff_bs hlink htau0 htau1 (fun i ↦ hh1 i ω)).mpr hle),
    probReal_univ]

/-- Exact BS-side Time Switching (TS) outage probability when `w₃ < N`:
`P_B^TS = P(∑ i, ‖h₂ᵢ‖ ≤ w₄)`. -/
theorem bsTSOutage_exact_of_lt {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {link : ZeRISLink} (hlink : AdmissibleLink link)
    {tau Rthr : ℝ} (htau0 : 0 < tau) (htau1 : tau < 1) (hR : 0 ≤ Rthr)
    {h1 h2 : Fin link.N → Ω₀ → ℂ} (hh1 : ∀ i ω, ‖h1 i ω‖ = 1)
    (hlt : tsHarvestThresh link tau < (link.N : ℝ)) :
    jointOutageProb P
        (fun ω ↦ tsEnergyHarvested link tau (fun i ↦ h1 i ω))
        (fun _ ↦ tsEnergyReq link tau)
        (fun ω ↦ tsRate link tau (fun i ↦ h1 i ω) (fun i ↦ h2 i ω))
        Rthr =
      P.real {ω | ∑ i, ‖h2 i ω‖ ≤ tsRateThresh link tau Rthr} := by
  rw [jointOutageProb_def]; refine congrArg P.real (Set.ext fun ω ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  have hE : tsEnergyHarvested link tau (fun i ↦ h1 i ω) ≤ tsEnergyReq link tau ↔ False := by
    rw [tsEnergyHarvested_le_tsEnergyReq_iff_bs hlink htau0 htau1.le (fun i ↦ hh1 i ω)]
    exact iff_false_intro (not_le_of_gt hlt)
  have hR' := tsRate_le_iff hlink htau1 hR (fun i ↦ h1 i ω) (fun i ↦ h2 i ω)
  rw [show (∑ i : Fin link.N, ‖h1 i ω‖ * ‖h2 i ω‖) = ∑ i : Fin link.N, ‖h2 i ω‖ from
    Finset.sum_congr rfl fun i _ ↦ by rw [hh1 i ω, one_mul]] at hR'
  rw [hE, false_or, hR']

/-- Second-order Gamma moment matching for BS-side TS amplitude sum `∑ i, ‖h₂ᵢ‖`. -/
theorem bsTSOutage_moment_matching {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {link : ZeRISLink} (hlink : AdmissibleLink link) {m Omega : ℝ} (hm : 0 < m)
    (hOmega : 0 < Omega) {h2 : Fin link.N → Ω₀ → ℂ}
    (hindep : iIndepFun (fun i ω ↦ ‖h2 i ω‖) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ ‖h2 i ω‖) (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    ProbabilityTheory.MatchesRealMomentsUpTo 2
      (P.map (fun ω ↦ ∑ i, ‖h2 i ω‖))
      (gammaMeasure (nakagamiSumShape link.N m) (1 / nakagamiSumScale m Omega)) :=
  matchesRealMomentsUpTo_two_nakagami_sum hlink.N_pos hm hOmega hindep hLaw

/-- Exact BS-side Element Splitting (ES) outage probability when `N₁ ≤ w₅`: `P_B^ES = 1`. -/
theorem bsESOutage_exact_of_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {link : ZeRISLink} (hlink : AdmissibleLink link)
    {N1 N2 : ℕ} (hN : N1 + N2 = link.N) (Rthr : ℝ)
    {h1 h2 : Fin link.N → Ω₀ → ℂ} (hh1 : ∀ i ω, ‖h1 i ω‖ = 1)
    (hle : (N1 : ℝ) ≤ esHarvestThresh link N2) :
    jointOutageProb P
        (fun ω ↦ esEnergyHarvested link N1 (fun i ↦ h1 i ω))
        (fun _ ↦ esEnergyReq link N2)
        (fun ω ↦ esRate link N1 (fun i ↦ h1 i ω) (fun i ↦ h2 i ω))
        Rthr = 1 := by
  rw [jointOutageProb_def, show
    {ω | esEnergyHarvested link N1 (fun i ↦ h1 i ω) ≤ esEnergyReq link N2 ∨
      esRate link N1 (fun i ↦ h1 i ω) (fun i ↦ h2 i ω) ≤ Rthr} = Set.univ from
    Set.eq_univ_iff_forall.mpr fun ω ↦ Or.inl
      ((esEnergyHarvested_le_esEnergyReq_iff_bs hlink hN (fun i ↦ hh1 i ω)).mpr hle),
    probReal_univ]

/-- Exact BS-side Element Splitting (ES) outage probability when `w₅ < N₁`:
`P_B^ES = P(∑_{i ≥ N₁} ‖h₂ᵢ‖ ≤ w₆)`. -/
theorem bsESOutage_exact_of_lt {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {link : ZeRISLink} (hlink : AdmissibleLink link)
    {N1 N2 : ℕ} (hN : N1 + N2 = link.N) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    {h1 h2 : Fin link.N → Ω₀ → ℂ} (hh1 : ∀ i ω, ‖h1 i ω‖ = 1)
    (hlt : esHarvestThresh link N2 < (N1 : ℝ)) :
    jointOutageProb P
        (fun ω ↦ esEnergyHarvested link N1 (fun i ↦ h1 i ω))
        (fun _ ↦ esEnergyReq link N2)
        (fun ω ↦ esRate link N1 (fun i ↦ h1 i ω) (fun i ↦ h2 i ω))
        Rthr =
      P.real {ω | ∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1), ‖h2 i ω‖ ≤
        esRateThresh link Rthr} := by
  rw [jointOutageProb_def]; refine congrArg P.real (Set.ext fun ω ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  have hE : esEnergyHarvested link N1 (fun i ↦ h1 i ω) ≤ esEnergyReq link N2 ↔ False := by
    rw [esEnergyHarvested_le_esEnergyReq_iff_bs hlink hN (fun i ↦ hh1 i ω)]
    exact iff_false_intro (not_le_of_gt hlt)
  have hR' := esRate_le_iff hlink N1 hR (fun i ↦ h1 i ω) (fun i ↦ h2 i ω)
  rw [show (∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1), ‖h1 i ω‖ * ‖h2 i ω‖) =
    ∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1), ‖h2 i ω‖ from
    Finset.sum_congr rfl fun i _ ↦ by rw [hh1 i ω, one_mul]] at hR'
  rw [hE, false_or, hR']

/-- Yacoub fourth-order Gamma moment matching for squared BS-side ES beam-steering sum. -/
theorem bsESOutage_moment_matching {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {link : ZeRISLink} {N1 N2 : ℕ} (hN2 : 0 < N2) (hN : N1 + N2 = link.N)
    {m Omega : ℝ} (hm : 0 < m) (hOmega : 0 < Omega)
    {h2 : Fin link.N → Ω₀ → ℂ} (hindep : iIndepFun (fun i ω ↦ ‖h2 i ω‖) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ ‖h2 i ω‖) (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    ProbabilityTheory.MatchesRealMomentsUpTo 2
      (P.map (fun ω ↦
        (∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1), ‖h2 i ω‖) ^ 2))
      (gammaMeasure (esShape N2 m Omega) (esShape N2 m Omega / esSecondMoment N2 m Omega)) := by
  let emb : Fin N2 ↪ Fin link.N :=
    ⟨fun k ↦ ⟨N1 + k.1, by omega⟩, fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩
  rw [filter_ge_eq_map_emb hN]
  exact matchesRealMomentsUpTo_two_nakagami_emb_sq hN2 hm hOmega hindep hLaw emb

/-- Exactness of BS-side ES `bsESOutageApprox` when `N₂ = 1` (`N₁ + 1 = N`). -/
theorem bsESOutage_exact_of_N2_eq_one {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {link : ZeRISLink} (hlink : AdmissibleLink link)
    {N1 : ℕ} (hN : N1 + 1 = link.N) {Rthr m Omega : ℝ} (hR : 0 ≤ Rthr)
    (hm : 0 < m) (hOmega : 0 < Omega)
    {h1 h2 : Fin link.N → Ω₀ → ℂ} (hh1 : ∀ i ω, ‖h1 i ω‖ = 1)
    (hLaw : ∀ i, HasLaw (fun ω ↦ ‖h2 i ω‖) (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    jointOutageProb P
        (fun ω ↦ esEnergyHarvested link N1 (fun i ↦ h1 i ω))
        (fun _ ↦ esEnergyReq link 1)
        (fun ω ↦ esRate link N1 (fun i ↦ h1 i ω) (fun i ↦ h2 i ω))
        Rthr =
      bsESOutageApprox link N1 1 Rthr m Omega := by
  rw [bsESOutageApprox_def]
  by_cases hle : (N1 : ℝ) ≤ esHarvestThresh link 1
  · rw [ite_eq_left hle]
    exact bsESOutage_exact_of_le hlink hN Rthr hh1 hle
  · have hpν := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hOmega
    rw [ite_eq_right hle, bsESOutage_exact_of_lt hlink hN hR hh1 (not_le.mp hle),
      esShape_one hm hOmega, esSecondMoment_one m Omega]
    let i₀ : Fin link.N := ⟨N1, by omega⟩
    have hfilt : Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1) = {i₀} := by
      ext ⟨i, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff, i₀]; omega
    simp_rw [hfilt, Finset.sum_singleton]
    rw [(hLaw i₀).measureReal_eq (p := fun y : ℝ ↦ y ≤ esRateThresh link Rthr) measurableSet_Iic,
      Set.Iic_def, ← cdf_eq_real,
      cdf_nakagamiMeasure_eq_regularizedGamma hm hOmega (esRateThresh_nonneg link Rthr)]

/-! ### 2. UE-Side Stochastic Reductions, Moment Matching, and Exact Two-Element ES -/

/-- Exact UE-side Power Splitting (PS) outage probability under LoS zeRIS-UE channels. -/
theorem uePSOutage_exact {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {link : ZeRISLink} (hlink : AdmissibleLink link)
    {rho Rthr : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1) (hR : 0 ≤ Rthr)
    {h1 h2 : Fin link.N → Ω₀ → ℂ} (hh2 : ∀ i ω, ‖h2 i ω‖ = 1)
    {theta2 : ℝ} (harg2 : ∀ i ω, Complex.arg (h2 i ω) = theta2) :
    jointOutageProb P
        (fun ω ↦ psEnergyHarvested link rho (fun i ↦ h1 i ω) (fun i ↦ h2 i ω))
        (fun _ ↦ psEnergyReq link)
        (fun ω ↦ psRate link rho (fun i ↦ h1 i ω) (fun i ↦ h2 i ω))
        Rthr =
      P.real {ω | ∑ i, ‖h1 i ω‖ ≤ max (psHarvestThresh link rho) (psRateThresh link rho Rthr)} := by
  rw [jointOutageProb_def]; refine congrArg P.real (Set.ext fun ω ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  have hE := psEnergyHarvested_le_psEnergyReq_iff_ue hlink hrho0 (fun i ↦ harg2 i ω)
    (h1 := fun i ↦ h1 i ω)
  have hR' := psRate_le_iff hlink hrho1 hR (fun i ↦ h1 i ω) (fun i ↦ h2 i ω)
  rw [show (∑ i : Fin link.N, ‖h1 i ω‖ * ‖h2 i ω‖) = ∑ i : Fin link.N, ‖h1 i ω‖ from
    Finset.sum_congr rfl fun i _ ↦ by rw [hh2 i ω, mul_one]] at hR'
  exact (or_congr hE hR').trans le_max_iff.symm

/-- Second-order Gamma moment matching for UE-side PS amplitude sum `∑ i, ‖h₁ᵢ‖`. -/
theorem uePSOutage_moment_matching {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {link : ZeRISLink} (hlink : AdmissibleLink link) {m Omega : ℝ} (hm : 0 < m)
    (hOmega : 0 < Omega) {h1 : Fin link.N → Ω₀ → ℂ}
    (hindep : iIndepFun (fun i ω ↦ ‖h1 i ω‖) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ ‖h1 i ω‖) (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    ProbabilityTheory.MatchesRealMomentsUpTo 2
      (P.map (fun ω ↦ ∑ i, ‖h1 i ω‖))
      (gammaMeasure (nakagamiSumShape link.N m) (1 / nakagamiSumScale m Omega)) :=
  matchesRealMomentsUpTo_two_nakagami_sum hlink.N_pos hm hOmega hindep hLaw

/-- Exact UE-side Time Switching (TS) outage probability under LoS zeRIS-UE channels. -/
theorem ueTSOutage_exact {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {link : ZeRISLink} (hlink : AdmissibleLink link)
    {tau Rthr : ℝ} (htau0 : 0 < tau) (htau1 : tau < 1) (hR : 0 ≤ Rthr)
    {h1 h2 : Fin link.N → Ω₀ → ℂ} (hh2 : ∀ i ω, ‖h2 i ω‖ = 1) :
    jointOutageProb P
        (fun ω ↦ tsEnergyHarvested link tau (fun i ↦ h1 i ω))
        (fun _ ↦ tsEnergyReq link tau)
        (fun ω ↦ tsRate link tau (fun i ↦ h1 i ω) (fun i ↦ h2 i ω))
        Rthr =
      P.real {ω | ∑ i, ‖h1 i ω‖ ≤ max (tsHarvestThresh link tau) (tsRateThresh link tau Rthr)} := by
  rw [jointOutageProb_def]; refine congrArg P.real (Set.ext fun ω ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  have hE := tsEnergyHarvested_le_tsEnergyReq_iff_ue hlink htau0 htau1.le (fun i ↦ h1 i ω)
  have hR' := tsRate_le_iff hlink htau1 hR (fun i ↦ h1 i ω) (fun i ↦ h2 i ω)
  rw [show (∑ i : Fin link.N, ‖h1 i ω‖ * ‖h2 i ω‖) = ∑ i : Fin link.N, ‖h1 i ω‖ from
    Finset.sum_congr rfl fun i _ ↦ by rw [hh2 i ω, mul_one]] at hR'
  exact (or_congr hE hR').trans le_max_iff.symm

/-- Second-order Gamma moment matching for UE-side TS amplitude sum `∑ i, ‖h₁ᵢ‖`. -/
theorem ueTSOutage_moment_matching {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {link : ZeRISLink} (hlink : AdmissibleLink link) {m Omega : ℝ} (hm : 0 < m)
    (hOmega : 0 < Omega) {h1 : Fin link.N → Ω₀ → ℂ}
    (hindep : iIndepFun (fun i ω ↦ ‖h1 i ω‖) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ ‖h1 i ω‖) (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    ProbabilityTheory.MatchesRealMomentsUpTo 2
      (P.map (fun ω ↦ ∑ i, ‖h1 i ω‖))
      (gammaMeasure (nakagamiSumShape link.N m) (1 / nakagamiSumScale m Omega)) :=
  matchesRealMomentsUpTo_two_nakagami_sum hlink.N_pos hm hOmega hindep hLaw

/-- Exact inclusion-exclusion factorization of the UE-side Element Splitting (ES) joint outage
probability across the disjoint absorbing (`i.1 < N₁`) and beam-steering (`N₁ ≤ i.1`) blocks. -/
theorem ueESOutage_exact_factorization {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {link : ZeRISLink} (hlink : AdmissibleLink link)
    (N1 N2 : ℕ) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    {h1 h2 : Fin link.N → Ω₀ → ℂ} (hh2 : ∀ i ω, ‖h2 i ω‖ = 1)
    (hmeas : ∀ i, AEMeasurable (fun ω ↦ ‖h1 i ω‖) P)
    (hindep : iIndepFun (fun i ω ↦ ‖h1 i ω‖) P) :
    jointOutageProb P
        (fun ω ↦ esEnergyHarvested link N1 (fun i ↦ h1 i ω))
        (fun _ ↦ esEnergyReq link N2)
        (fun ω ↦ esRate link N1 (fun i ↦ h1 i ω) (fun i ↦ h2 i ω))
        Rthr =
      P.real {ω | ∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ i.1 < N1), ‖h1 i ω‖ ≤
          esHarvestThresh link N2} +
        P.real {ω | ∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1), ‖h1 i ω‖ ≤
          esRateThresh link Rthr} -
        P.real {ω | ∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ i.1 < N1), ‖h1 i ω‖ ≤
            esHarvestThresh link N2} *
          P.real {ω | ∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1), ‖h1 i ω‖ ≤
            esRateThresh link Rthr} := by
  let s₁ : Finset (Fin link.N) := Finset.univ.filter (fun i : Fin link.N ↦ i.1 < N1)
  let s₂ : Finset (Fin link.N) := Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1)
  let X : Ω₀ → ℝ := fun ω ↦ ∑ i ∈ s₁, ‖h1 i ω‖
  let Y : Ω₀ → ℝ := fun ω ↦ ∑ i ∈ s₂, ‖h1 i ω‖
  have hevent :
      {ω | esEnergyHarvested link N1 (fun i ↦ h1 i ω) ≤ esEnergyReq link N2 ∨
        esRate link N1 (fun i ↦ h1 i ω) (fun i ↦ h2 i ω) ≤ Rthr} =
      {ω | X ω ≤ esHarvestThresh link N2 ∨ Y ω ≤ esRateThresh link Rthr} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    have hE := esEnergyHarvested_le_esEnergyReq_iff_ue hlink N1 N2 (fun i ↦ h1 i ω)
    have hR' := esRate_le_iff hlink N1 hR (fun i ↦ h1 i ω) (fun i ↦ h2 i ω)
    have hsum : (∑ i ∈ s₂, ‖h1 i ω‖ * ‖h2 i ω‖) = ∑ i ∈ s₂, ‖h1 i ω‖ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hh2 i ω, mul_one]
    exact or_congr hE (by simpa only [s₂, hsum] using hR')
  have hdisj : Disjoint s₁ s₂ :=
    Finset.disjoint_filter.mpr fun i _ h1' h2' ↦ not_le_of_gt h1' h2'
  have hsum1 : Measurable (fun z : s₁ → ℝ ↦ ∑ i : s₁, z i) :=
    (by fun_prop : Continuous fun z : s₁ → ℝ ↦ ∑ i : s₁, z i).measurable
  have hsum2 : Measurable (fun z : s₂ → ℝ ↦ ∑ i : s₂, z i) :=
    (by fun_prop : Continuous fun z : s₂ → ℝ ↦ ∑ i : s₂, z i).measurable
  have hindXY : IndepFun X Y P := by
    have h := (hindep.indepFun_finset₀ s₁ s₂ hdisj hmeas).comp hsum1 hsum2
    rwa [show ((fun z : s₁ → ℝ ↦ ∑ i : s₁, z i) ∘ fun ω (i : s₁) ↦ ‖h1 i.1 ω‖) = X from
        funext fun ω ↦ Finset.sum_attach s₁ (fun i ↦ ‖h1 i ω‖),
      show ((fun z : s₂ → ℝ ↦ ∑ i : s₂, z i) ∘ fun ω (i : s₂) ↦ ‖h1 i.1 ω‖) = Y from
        funext fun ω ↦ Finset.sum_attach s₂ (fun i ↦ ‖h1 i ω‖)] at h
  rw [jointOutageProb_def, hevent]
  exact measureReal_le_or_le_of_indepFun hindXY
    (Finset.aemeasurable_fun_sum s₁ fun i _ ↦ hmeas i)
    (Finset.aemeasurable_fun_sum s₂ fun i _ ↦ hmeas i) _ _

/-- Yacoub fourth-order Gamma moment matching for both UE-side ES squared amplitude sums. -/
theorem ueESOutage_moment_matching {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {link : ZeRISLink} {N1 N2 : ℕ} (hN1 : 0 < N1) (hN2 : 0 < N2) (hN : N1 + N2 = link.N)
    {m Omega : ℝ} (hm : 0 < m) (hOmega : 0 < Omega)
    {h1 : Fin link.N → Ω₀ → ℂ} (hindep : iIndepFun (fun i ω ↦ ‖h1 i ω‖) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ ‖h1 i ω‖) (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    ProbabilityTheory.MatchesRealMomentsUpTo 2
      (P.map (fun ω ↦
        (∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ i.1 < N1), ‖h1 i ω‖) ^ 2))
      (gammaMeasure (esShape N1 m Omega) (esShape N1 m Omega / esSecondMoment N1 m Omega)) ∧
    ProbabilityTheory.MatchesRealMomentsUpTo 2
      (P.map (fun ω ↦
        (∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1), ‖h1 i ω‖) ^ 2))
      (gammaMeasure (esShape N2 m Omega) (esShape N2 m Omega / esSecondMoment N2 m Omega)) := by
  let emb₁ : Fin N1 ↪ Fin link.N :=
    ⟨fun k ↦ ⟨k.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let emb₂ : Fin N2 ↪ Fin link.N :=
    ⟨fun k ↦ ⟨N1 + k.1, by omega⟩, fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩
  refine ⟨?_, ?_⟩
  · rw [filter_lt_eq_map_emb (by omega : N1 ≤ link.N)]
    exact matchesRealMomentsUpTo_two_nakagami_emb_sq hN1 hm hOmega hindep hLaw emb₁
  · rw [filter_ge_eq_map_emb hN]
    exact matchesRealMomentsUpTo_two_nakagami_emb_sq hN2 hm hOmega hindep hLaw emb₂

/-- Exactness of UE-side ES `ueESOutageApprox` when `N₁ = 1` and `N₂ = 1` (`N = 2`). -/
theorem ueESOutage_exact_of_one {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {link : ZeRISLink} (hlink : AdmissibleLink link) (hN : link.N = 2)
    {Rthr m Omega : ℝ} (hR : 0 ≤ Rthr) (hm : 0 < m) (hOmega : 0 < Omega)
    {h1 h2 : Fin link.N → Ω₀ → ℂ} (hh2 : ∀ i ω, ‖h2 i ω‖ = 1)
    (hindep : iIndepFun (fun i ω ↦ ‖h1 i ω‖) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ ‖h1 i ω‖) (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    jointOutageProb P
        (fun ω ↦ esEnergyHarvested link 1 (fun i ↦ h1 i ω))
        (fun _ ↦ esEnergyReq link 1)
        (fun ω ↦ esRate link 1 (fun i ↦ h1 i ω) (fun i ↦ h2 i ω))
        Rthr =
      ueESOutageApprox link 1 1 Rthr m Omega := by
  have hpν := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hOmega
  have hfac := ueESOutage_exact_factorization hlink 1 1 hR hh2
    (fun i ↦ (hLaw i).aemeasurable) hindep
  let i₀ : Fin link.N := ⟨0, by omega⟩
  let i₁ : Fin link.N := ⟨1, by omega⟩
  have hfilt1 : Finset.univ.filter (fun i : Fin link.N ↦ i.1 < 1) = {i₀} := by
    ext ⟨i, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, i₀]; omega
  have hfilt2 : Finset.univ.filter (fun i : Fin link.N ↦ 1 ≤ i.1) = {i₁} := by
    ext ⟨i, hi⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, i₁]; omega
  simp_rw [hfilt1, hfilt2, Finset.sum_singleton] at hfac
  have hp : ∀ (i : Fin link.N) {x : ℝ}, 0 ≤ x → P.real {ω | ‖h1 i ω‖ ≤ x} =
      nakagamiCdfExpr (esShape 1 m Omega) (esSecondMoment 1 m Omega) x := by
    intro i x hx
    rw [esShape_one hm hOmega, esSecondMoment_one m Omega,
      (hLaw i).measureReal_eq (p := fun y : ℝ ↦ y ≤ x) measurableSet_Iic,
      Set.Iic_def, ← cdf_eq_real, cdf_nakagamiMeasure_eq_regularizedGamma hm hOmega hx]
  rw [hfac, hp i₀ (esHarvestThresh_nonneg link 1), hp i₁ (esRateThresh_nonneg link Rthr),
    ueESOutageApprox_def]

end Papers.arxiv_2305_07686
