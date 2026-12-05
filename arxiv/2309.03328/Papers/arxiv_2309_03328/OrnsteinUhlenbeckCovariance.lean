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

public import Papers.arxiv_2309_03328.EnergyBalance
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeck
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Ornstein–Uhlenbeck SDE Well-Posedness, Two-Time Covariance, and Asymptotics

This module establishes the uncoupled Ornstein–Uhlenbeck SDE well-posedness and covariance
theory from Section 2 (Eqs. (13)–(20)) of `arXiv:2309.03328v1`:

1. Pathwise existence, uniqueness up to indistinguishability, and exact identification of
   `ouDuhamelProcess m M ζ T W φ₀` with `IsUncoupledOUSolution` (Eqs. (13)–(14)).
2. Exact same-time and two-time covariance matrices `ouSameTimeCov` and `ouTwoTimeCov`,
   block-diagonal decoupling across sites, stationary limit `stationaryCov m M T`, and
   probabilistic equality `vecCrossMoment P (φ t) (φ t') = ouTwoTimeCov m M ζ T t t'`
   (Eqs. (15)–(17), (19)).
3. True exponential convergence of `ouTwoTimeCov` to `e^{-(t-t')A} C` / `C e^{-(t'-t)Aᵀ}` at
   rate `O(e^{-δ (t + t')})` together with a disproof of the paper's claimed `O(e^{-(t+t')ζ})`
   rate in the underdamped regime (Erratum #2 on Eq. (20), `\label{eq:Cttlinhaapprox}`).
4. Non-degenerate `N = 2` witness on `MultiWienerSpace (Fin 2)` with distinct underdamped sites
   and nonzero temperatures.
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix InnerProductSpace

public section

noncomputable section

/-! ### 1. OU SDE Equivalence, Existence, and Pathwise Uniqueness (Eqs. (13)–(14)) -/

section OUSDEWellPosedness

private def ouDiffCol {N : ℕ} (m ζ T : Fin N → ℝ) (k : Fin N) : PhaseSpace N :=
  WithLp.toLp 2 fun x ↦ diffusionMatrix m ζ T x (Sum.inr k)

private def ouProjCLM {N : ℕ} (i : Fin N ⊕ Fin N) : PhaseSpace N →L[ℝ] ℝ :=
  ⟨⟨⟨fun v ↦ v.ofLp i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin N ⊕ Fin N ↦ ℝ)⟩

private lemma ou_setIntegral_Ioc_coe_nnvolume {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map g
      (Set.Ioc 0 (t : ℝ)),
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

private lemma ou_setIntegral_Ioc_nnvolume_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ≥0 → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g s ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r.toNNReal := by
  rw [← ou_setIntegral_Ioc_coe_nnvolume (fun r ↦ g r.toNNReal) t]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [Real.toNNReal_coe]

private lemma ou_tendsto_leftRiemannSum {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) * f ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), f u)) := by
  rcases eq_or_ne t 0 with rfl | ht_ne; · simp
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) (ε / (2 * (t : ℝ)))
    (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a (k : ℕ) : ℝ := (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hstep (k : ℕ) : a (k + 1) - a k = (t : ℝ) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := (div_lt_iff₀ hn1).mpr <| by
    have h1 : (t : ℝ) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast hn.trans (Nat.le_succ n))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hint_split : ∫ u in (0 : ℝ)..(t : ℝ), f u =
      ∑ k ∈ Finset.range (n + 1), ∫ u in a k..a (k + 1), f u := by
    rw [show (0 : ℝ) = a 0 by simp [a],
      show (t : ℝ) = a (n + 1) by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hf.intervalIntegrable _ _).symm
  have hsum_int : ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * f (a k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), f (a k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, hstep k, smul_eq_mul]
  rw [Real.dist_eq, hsum_int, hint_split, ← Finset.sum_sub_distrib]
  have hcell (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      |(∫ _ in a k..a (k + 1), f (a k)) - ∫ u in a k..a (k + 1), f u| ≤
        ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) := by
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hle_ak : a k ≤ a (k + 1) := by linarith [hstep k, div_nonneg t.coe_nonneg hn1.le]
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hbd : ∀ u ∈ uIoc (a k) (a (k + 1)), ‖f (a k) - f u‖ ≤ ε / (2 * (t : ℝ)) := fun u hu ↦ by
      rw [uIoc_of_le hle_ak] at hu
      have hak_mem : a k ∈ Icc (0 : ℝ) t := ⟨by dsimp [a]; positivity,
        (div_le_iff₀ hn1).mpr (by nlinarith [show (k : ℝ) ≤ n + 1 by exact_mod_cast hk_lt.le])⟩
      have hu_mem : u ∈ Icc (0 : ℝ) t := ⟨hak_mem.1.trans hu.1.le, hu.2.trans <|
        (div_le_iff₀ hn1).mpr (by
          nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ n + 1 by exact_mod_cast hk_lt])⟩
      have hdist : dist (a k) u < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
        linarith [sub_le_sub_right hu.2 (a k), hstep k, hstep_lt]
      rw [← dist_eq_norm]; exact (hδ (a k) hak_mem u hu_mem hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_ak), hstep k, mul_comm] at hnorm
    exact hnorm
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hcell).trans_lt ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℝ) + 1) * ((t : ℝ) / ((n : ℝ) + 1) * (ε / (2 * (t : ℝ)))) = ε / 2 by field_simp]
  exact half_lt_self hε

private lemma ou_const_coeff_itoIntegral_indist {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (m ζ T : Fin N → ℝ) (i : Fin N ⊕ Fin N) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∑ k : Fin N, (hW k).itoIntegral (fun _ _ ↦ diffusionMatrix m ζ T i (Sum.inr k)) t ω) =
        (ofPosMom 0 (fun j ↦ Real.sqrt (2 * m j * ζ j * T j) * W j t ω)).ofLp i := by
  have hk_eq (k : Fin N) :
      (hW k).itoIntegral (fun _ _ ↦ diffusionMatrix m ζ T i (Sum.inr k)) ≡ᵐ[P]
        fun t ω ↦ diffusionMatrix m ζ T i (Sum.inr k) * W k t ω := by
    have hc := (hW k).itoIntegral_const_indist (hW_cont k)
      (ξ := fun _ ↦ diffusionMatrix m ζ T i (Sum.inr k)) stronglyMeasurable_const (memLp_const _)
    have hW0 : ∀ᵐ ω ∂P, W k 0 ω = 0 := (hW k).toIsPreBrownianReal.eval_zero_ae_eq_zero
    filter_upwards [hc, hW0] with ω hω h0 t
    rw [hω t, h0, sub_zero]
  filter_upwards [ae_all_iff.mpr hk_eq] with ω hω t
  simp_rw [fun k ↦ hω k t]
  cases i with
  | inl j => simp [diffusionMatrix_apply]
  | inr j =>
    rw [ofPosMom_ofLp, Sum.elim_inr]
    rw [Finset.sum_eq_single j]
    · simp [diffusionMatrix_apply]
    · intro k _ hkj; simp [diffusionMatrix_apply, Matrix.diagonal_apply_ne _ hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma stronglyAdapted_ouSitePath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hB_cont : ∀ ω, Continuous (fun t ↦ B t ω))
    (m M ζ T : ℝ) (a : Fin 2) :
    StronglyAdapted ℱ (fun t ω ↦ ouSitePath m M ζ T (fun s ↦ B s ω) t a) := by
  intro t
  let S : ℕ → Ω → ℝ := fun n ω ↦ Real.sqrt (2 * m * ζ * T) *
    ((if a = 0 then 0 else B t ω) + ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) *
        (((-siteBlockA m M ζ * NormedSpace.exp
          (-((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)) • siteBlockA m M ζ)) a 1) *
          B (((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal) ω))
  have hS_sm (n : ℕ) : StronglyMeasurable[ℱ t] (S n) := by
    refine StronglyMeasurable.const_mul (StronglyMeasurable.add ?_ ?_) _
    · split_ifs
      · exact stronglyMeasurable_const
      · exact (hB.adapted t).stronglyMeasurable
    · refine Finset.stronglyMeasurable_fun_sum (Finset.range (n + 1)) fun k hk ↦ ?_
      refine StronglyMeasurable.const_mul (StronglyMeasurable.const_mul ?_ _) _
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have harg_le : ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal ≤ t := by
        rw [Real.toNNReal_le_iff_le_coe]
        have h1 : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk_le.trans (Nat.le_succ n)
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [mul_comm (k : ℝ) (t : ℝ), mul_div_assoc]
        exact mul_le_of_le_one_right t.coe_nonneg ((div_le_one hpos).mpr h1)
      exact (hB.adapted _).stronglyMeasurable.mono (ℱ.mono harg_le)
  have htend (ω : Ω) :
      Tendsto (fun n ↦ S n ω) atTop (𝓝 (ouSitePath m M ζ T (fun s ↦ B s ω) t a)) := by
    have hcont : Continuous fun s : ℝ ↦
        ((-siteBlockA m M ζ *
          NormedSpace.exp (-((t : ℝ) - s) • siteBlockA m M ζ)) a 1) * B s.toNNReal ω :=
      ((continuous_apply 1).comp ((continuous_apply a).comp (continuous_const.matrix_mul
        ((Matrix.continuous_exp_smul _).comp (continuous_const.sub continuous_id).neg)))).mul
        ((hB_cont ω).comp continuous_real_toNNReal)
    have hlim := ((ou_tendsto_leftRiemannSum hcont t).const_add
      (if a = 0 then (0 : ℝ) else B t ω)).const_mul (Real.sqrt (2 * m * ζ * T))
    rw [ouSitePath_apply]
    refine hlim.congr fun n ↦ ?_
    dsimp only [S]
  exact stronglyMeasurable_of_tendsto atTop hS_sm (tendsto_pi_nhds.mpr htend)

private lemma stronglyAdapted_ouDuhamelProcess {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j ω, Continuous (fun t ↦ W j t ω))
    (m M ζ T : Fin N → ℝ) {φ₀ : Ω → PhaseSpace N} (hφ₀_meas : StronglyMeasurable[ℱ 0] φ₀) :
    StronglyAdapted ℱ (ouDuhamelProcess m M ζ T W φ₀) := by
  intro t
  have h1 : StronglyMeasurable[ℱ t] (fun ω ↦
      WithLp.toLp 2 (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp)) := by
    let L : PhaseSpace N →L[ℝ] PhaseSpace N :=
      { toFun := fun v ↦ WithLp.toLp 2 (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ v.ofLp)
        map_add' := fun u v ↦ by
          apply WithLp.ofLp_injective 2; ext x; simp [Matrix.mulVec_add]
        map_smul' := fun c v ↦ by
          apply WithLp.ofLp_injective 2; ext x; simp [Matrix.mulVec_smul]
        cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x ↦ by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum Finset.univ fun y _ ↦
            continuous_const.mul ((ouProjCLM y).continuous)) }
    exact L.continuous.comp_stronglyMeasurable (hφ₀_meas.mono (ℱ.mono bot_le))
  have h2 : StronglyMeasurable[ℱ t] (fun ω ↦ ofPosMom
      (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t 0)
      (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t 1)) := by
    rw [stronglyMeasurable_euclidean_iff]
    intro x
    simp only [ofPosMom_ofLp]
    cases x with
    | inl j => simpa using stronglyAdapted_ouSitePath (hW j) (hW_cont j) _ _ _ _ 0 t
    | inr j => simpa using stronglyAdapted_ouSitePath (hW j) (hW_cont j) _ _ _ _ 1 t
  have hsum : StronglyMeasurable[ℱ t] (fun ω ↦
      WithLp.toLp 2 (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp) +
        ofPosMom (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t 0)
          (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t 1)) :=
    h1.add h2
  simpa only [← ouDuhamelProcess_apply] using hsum

/-- **Pathwise uniqueness** for the uncoupled linear Ornstein–Uhlenbeck SDE `IsUncoupledOUSolution`:
any two strong `L²` solutions with `φ₀₁ =ᵐ[P] φ₀₂` are indistinguishable. -/
theorem isUncoupledOUSolution_indist {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {m M ζ T : Fin N → ℝ} {φ₀₁ φ₀₂ : Ω → PhaseSpace N}
    {φ₁ φ₂ : ℝ≥0 → Ω → PhaseSpace N} (hφ₀ : φ₀₁ =ᵐ[P] φ₀₂)
    (h₁ : IsUncoupledOUSolution ℱ W P hW m M ζ T φ₀₁ φ₁)
    (h₂ : IsUncoupledOUSolution ℱ W P hW m M ζ T φ₀₂ φ₂) :
    φ₁ ≡ᵐ[P] φ₂ := by
  rw [isUncoupledOUSolution_iff] at h₁ h₂
  exact IsLinearItoSDESolution.indist hW_cont (fun _ i j ↦ ⟨|(-driftMatrix m M ζ) i j|, by
    rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
    (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩) hφ₀ h₁ h₂

/-- **Global strong existence and uniqueness** for `IsUncoupledOUSolution` for any
`ℱ 0`-strongly measurable `L²(P)` initial state `φ₀`. -/
theorem exists_isUncoupledOUSolution {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (m M ζ T : Fin N → ℝ) {φ₀ : Ω → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[ℱ 0] φ₀) (hφ₀_lp : MemLp φ₀ 2 P) :
    ∃ φ : ℝ≥0 → Ω → PhaseSpace N,
      IsUncoupledOUSolution ℱ W P hW m M ζ T φ₀ φ ∧
        ∀ (φ₀' : Ω → PhaseSpace N) (φ' : ℝ≥0 → Ω → PhaseSpace N),
          φ₀' =ᵐ[P] φ₀ → IsUncoupledOUSolution ℱ W P hW m M ζ T φ₀' φ' → φ' ≡ᵐ[P] φ := by
  have hb (i : Fin N ⊕ Fin N) :
      BrownianIntegrable ℱ P (fun s ω ↦ ((0 : ℝ≥0 → Ω → PhaseSpace N) s ω).ofLp i) := by
    simpa only [Pi.zero_apply, WithLp.ofLp_zero] using
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, memLp_const 0⟩
  have hσ (k : Fin N) (i : Fin N ⊕ Fin N) :
      BrownianIntegrable ℱ P (fun _ _ ↦ (ouDiffCol m ζ T k).ofLp i) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  simp_rw [isUncoupledOUSolution_iff]
  exact exists_isLinearItoSDESolution hW hW_cont measurable_const
    (fun _ i j ↦ ⟨|(-driftMatrix m M ζ) i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩) hb
    (fun _ ↦ measurable_const) (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
    hσ hφ₀_meas hφ₀_lp

/-- **Duhamel representation of every uncoupled OU solution**: any `IsUncoupledOUSolution`
starting from `φ₀` is indistinguishable from `ouDuhamelProcess m M ζ T W φ₀`. -/
theorem isUncoupledOUSolution_ae_eq_ouDuhamelProcess {N : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {m M ζ T : Fin N → ℝ} {φ₀ : Ω → PhaseSpace N} {φ : ℝ≥0 → Ω → PhaseSpace N}
    (hφ : IsUncoupledOUSolution ℱ W P hW m M ζ T φ₀ φ) :
    φ ≡ᵐ[P] ouDuhamelProcess m M ζ T W φ₀ := by
  rw [isUncoupledOUSolution_iff] at hφ
  let A := -driftMatrix m M ζ
  let Alin : PhaseSpace N →ₗ[ℝ] PhaseSpace N :=
    { toFun := fun v ↦ WithLp.toLp 2 (A *ᵥ v.ofLp)
      map_add' := fun u v ↦ by apply WithLp.ofLp_injective 2; ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by apply WithLp.ofLp_injective 2; ext i; simp [Matrix.mulVec_smul] }
  let Aclm : PhaseSpace N →L[ℝ] PhaseSpace N := ⟨Alin, Alin.continuous_of_finiteDimensional⟩
  let L : ℝ := ‖Aclm‖
  have hL_nn : 0 ≤ L := norm_nonneg _
  have hA_lip (u v : PhaseSpace N) : ‖WithLp.toLp 2 (A *ᵥ u.ofLp) -
      WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ L * ‖u - v‖ := by
    have heq : WithLp.toLp 2 (A *ᵥ u.ofLp) - WithLp.toLp 2 (A *ᵥ v.ofLp) = Aclm (u - v) :=
      (Aclm.map_sub u v).symm
    rw [heq]; exact Aclm.le_opNorm (u - v)
  have hproc := hφ.isVectorMultiItoProcess
  have hcoord (i : Fin N ⊕ Fin N) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (φ t ω).ofLp i = (φ₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 t, (A *ᵥ (φ s ω).ofLp) i ∂nnvolume) +
        (ofPosMom 0 (fun j ↦ Real.sqrt (2 * m j * ζ j * T j) * W j t ω)).ofLp i := by
    have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ (φ₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 t, (A *ᵥ (φ s ω).ofLp) i ∂nnvolume) +
        (ofPosMom 0 (fun j ↦ Real.sqrt (2 * m j * ζ j * T j) * W j t ω)).ofLp i) := by
      have hbi := (hproc.coord i).brownianIntegrable_drift
      have hnat (k : ℕ) : ∀ᵐ ω ∂P, IntegrableOn
          (fun s ↦ (A *ᵥ (φ s ω).ofLp) i) (Set.Ioc 0 (k : ℝ≥0)) nnvolume := by
        filter_upwards [((hbi.memLp_timeMeasure (k : ℝ≥0)).integrable one_le_two).prod_left_ae]
          with ω hω
        simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
          Function.uncurry_apply_pair, Pi.zero_apply, WithLp.ofLp_zero, add_zero] using hω
      filter_upwards [ae_all_iff.mpr hnat, ae_all_iff.mpr hW_cont] with ω hω hWc
      have hI : Continuous fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, (A *ᵥ (φ s ω).ofLp) i ∂nnvolume :=
        continuous_integral_Ioc_of_forall_integrable fun U ↦
          let ⟨k, hk⟩ := exists_nat_ge U
          (hω k).mono_set (Set.Ioc_subset_Ioc_right hk)
      have hN : Continuous fun t : ℝ≥0 ↦
          (ofPosMom 0 (fun j ↦ Real.sqrt (2 * m j * ζ j * T j) * W j t ω)).ofLp i := by
        cases i with
        | inl j => simp [continuous_const]
        | inr j => simpa using (hWc j).const_mul _
      exact (continuous_const.add hI).add hN
    refine (indist_iff_forall_ae_eq (hproc.coord i).ae_continuous_X hY_cont).mpr fun t ↦ ?_
    filter_upwards [(hproc.coord i).ae_eq t,
      ou_const_coeff_itoIntegral_indist hW hW_cont m ζ T i] with ω h1 h2
    simp only [WithLp.ofLp_add, Pi.add_apply, Pi.zero_apply, WithLp.ofLp_toLp,
      Matrix.zero_mulVec, zero_add, add_zero] at h1
    rw [h1, h2 t]
  filter_upwards [hφ.ae_continuous, ae_all_iff.mpr hW_cont,
    ae_all_iff.mpr hcoord] with ω hCφ hWc hEq t
  have hdiff_eq (r : ℝ) (hr : 0 ≤ r) :
      φ r.toNNReal ω - ouDuhamelProcess m M ζ T W φ₀ r.toNNReal ω =
        ∫ s in (0 : ℝ)..r, (WithLp.toLp 2 (A *ᵥ (φ s.toNNReal ω).ofLp) -
          WithLp.toLp 2 (A *ᵥ (ouDuhamelProcess m M ζ T W φ₀ s.toNNReal ω).ofLp)) := by
    let φ' := ouDuhamelProcess m M ζ T W φ₀
    let g (s : ℝ) : PhaseSpace N :=
      WithLp.toLp 2 (A *ᵥ (φ s.toNNReal ω).ofLp) - WithLp.toLp 2 (A *ᵥ (φ' s.toNNReal ω).ofLp)
    have hCφ' : Continuous (fun s ↦ φ' s ω) :=
      continuous_ouDuhamelProcess m M ζ T φ₀ hWc
    have hg_cont : Continuous g :=
      (Aclm.continuous.comp (hCφ.comp continuous_real_toNNReal)).sub
        (Aclm.continuous.comp (hCφ'.comp continuous_real_toNNReal))
    have hg_int : IntervalIntegrable g volume 0 r := hg_cont.intervalIntegrable 0 r
    apply WithLp.ofLp_injective 2
    ext i
    have h1 := hEq i r.toNNReal
    have h2 := congrArg (fun v : PhaseSpace N ↦ v.ofLp i)
      (ouDuhamelProcess_eq_integral m M ζ T φ₀ hWc r.toNNReal)
    simp only [WithLp.ofLp_add, Pi.add_apply] at h2
    have h3 : (∫ s in (0 : ℝ)..r, g s).ofLp i = ∫ s in (0 : ℝ)..r, (g s).ofLp i :=
      ((ouProjCLM i).intervalIntegral_comp_comm hg_int).symm
    have hInt1 : IntervalIntegrable (fun s : ℝ ↦ (A *ᵥ (φ s.toNNReal ω).ofLp) i) volume 0 r :=
      ((ouProjCLM i).continuous.comp (Aclm.continuous.comp
        (hCφ.comp continuous_real_toNNReal))).intervalIntegrable 0 r
    have hInt2 : IntervalIntegrable (fun s : ℝ ↦ (A *ᵥ (φ' s.toNNReal ω).ofLp) i) volume 0 r :=
      ((ouProjCLM i).continuous.comp (Aclm.continuous.comp
        (hCφ'.comp continuous_real_toNNReal))).intervalIntegrable 0 r
    have h2_comm : (∫ s in (0 : ℝ)..(r.toNNReal : ℝ),
        (-driftMatrix m M ζ) *ᵥ (φ' s.toNNReal ω).ofLp) i =
        ∫ s in (0 : ℝ)..(r.toNNReal : ℝ), (A *ᵥ (φ' s.toNNReal ω).ofLp) i := by
      have hint2' : IntervalIntegrable (fun s : ℝ ↦ A *ᵥ (φ' s.toNNReal ω).ofLp)
          volume 0 (r.toNNReal : ℝ) :=
        (continuous_pi fun j ↦ by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum Finset.univ fun y _ ↦ continuous_const.mul
            ((ouProjCLM y).continuous.comp (hCφ'.comp continuous_real_toNNReal))).intervalIntegrable
          0 _
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ⊕ Fin N ↦ ℝ)
        i).intervalIntegral_comp_comm hint2').symm
    have hI1 : (∫ s in Set.Ioc 0 r.toNNReal, (A *ᵥ (φ s ω).ofLp) i ∂nnvolume) =
        ∫ s in (0 : ℝ)..r, (A *ᵥ (φ s.toNNReal ω).ofLp) i := by
      calc (∫ s in Set.Ioc 0 r.toNNReal, (A *ᵥ (φ s ω).ofLp) i ∂nnvolume)
          = ∫ s in Set.Ioc 0 r.toNNReal, (A *ᵥ (φ (s : ℝ).toNNReal ω).ofLp) i ∂nnvolume :=
            setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp only [Real.toNNReal_coe]
        _ = ∫ s in (0 : ℝ)..(r.toNNReal : ℝ), (A *ᵥ (φ s.toNNReal ω).ofLp) i :=
            ou_setIntegral_Ioc_coe_nnvolume (fun s ↦ (A *ᵥ (φ s.toNNReal ω).ofLp) i) r.toNNReal
        _ = ∫ s in (0 : ℝ)..r, (A *ᵥ (φ s.toNNReal ω).ofLp) i := by rw [Real.coe_toNNReal r hr]
    have hI2 : (∫ s in (0 : ℝ)..(r.toNNReal : ℝ), (A *ᵥ (φ' s.toNNReal ω).ofLp) i) =
        ∫ s in (0 : ℝ)..r, (A *ᵥ (φ' s.toNNReal ω).ofLp) i := by
      rw [Real.coe_toNNReal r hr]
    rw [h2_comm, hI2] at h2
    dsimp only [φ'] at h2 hInt2 hI2 ⊢
    rw [WithLp.ofLp_sub, Pi.sub_apply, h1, h2, hI1, h3]
    have hsub_int : (∫ s in (0 : ℝ)..r, (A *ᵥ (φ s.toNNReal ω).ofLp) i) -
        (∫ s in (0 : ℝ)..r, (A *ᵥ (φ' s.toNNReal ω).ofLp) i) =
        ∫ s in (0 : ℝ)..r, (g s).ofLp i := by
      rw [← intervalIntegral.integral_sub hInt1 hInt2]; rfl
    linarith
  let u (r : ℝ) : ℝ := ‖φ r.toNNReal ω - ouDuhamelProcess m M ζ T W φ₀ r.toNNReal ω‖
  have hCφ' : Continuous (fun s ↦ ouDuhamelProcess m M ζ T W φ₀ s ω) :=
    continuous_ouDuhamelProcess m M ζ T φ₀ hWc
  have hu_cont : Continuous u :=
    ((hCφ.comp continuous_real_toNNReal).sub (hCφ'.comp continuous_real_toNNReal)).norm
  have hgron : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), u r ≤ 0 + L * ∫ s in (0 : ℝ)..r, u s := by
    intro r hr
    have hg_cont : Continuous (fun s : ℝ ↦
        WithLp.toLp 2 (A *ᵥ (φ s.toNNReal ω).ofLp) -
          WithLp.toLp 2 (A *ᵥ (ouDuhamelProcess m M ζ T W φ₀ s.toNNReal ω).ofLp)) :=
      (Aclm.continuous.comp (hCφ.comp continuous_real_toNNReal)).sub
        (Aclm.continuous.comp (hCφ'.comp continuous_real_toNNReal))
    have hiF : IntervalIntegrable (fun s : ℝ ↦
        ‖WithLp.toLp 2 (A *ᵥ (φ s.toNNReal ω).ofLp) -
          WithLp.toLp 2 (A *ᵥ (ouDuhamelProcess m M ζ T W φ₀ s.toNNReal ω).ofLp)‖)
        volume 0 r := hg_cont.norm.intervalIntegrable 0 r
    have hi_rhs : IntervalIntegrable (fun s : ℝ ↦ L * u s) volume 0 r :=
      (continuous_const.mul hu_cont).intervalIntegrable 0 r
    calc u r = ‖∫ s in (0 : ℝ)..r, (WithLp.toLp 2 (A *ᵥ (φ s.toNNReal ω).ofLp) -
          WithLp.toLp 2 (A *ᵥ (ouDuhamelProcess m M ζ T W φ₀ s.toNNReal ω).ofLp))‖ := by
          dsimp only [u]; rw [hdiff_eq r hr.1]
      _ ≤ ∫ s in (0 : ℝ)..r, ‖WithLp.toLp 2 (A *ᵥ (φ s.toNNReal ω).ofLp) -
            WithLp.toLp 2 (A *ᵥ (ouDuhamelProcess m M ζ T W φ₀ s.toNNReal ω).ofLp)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ s in (0 : ℝ)..r, L * u s :=
          intervalIntegral.integral_mono_on hr.1 hiF hi_rhs fun s _ ↦ hA_lip _ _
      _ = 0 + L * ∫ s in (0 : ℝ)..r, u s := by
          rw [zero_add, intervalIntegral.integral_const_mul]
  have hgb := TauCeti.le_mul_exp_of_le_add_mul_integral hu_cont.continuousOn hL_nn hgron
    (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  simp only [u, Real.toNNReal_coe, zero_mul] at hgb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgb)

/-- Whenever the driving Brownian channels `W j` have everywhere-continuous sample paths, the
explicit Duhamel process `ouDuhamelProcess m M ζ T W φ₀` satisfies `IsUncoupledOUSolution`. -/
theorem isUncoupledOUSolution_ouDuhamelProcess {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j ω, Continuous (fun t ↦ W j t ω))
    (m M ζ T : Fin N → ℝ) {φ₀ : Ω → PhaseSpace N}
    (hφ₀_meas : StronglyMeasurable[ℱ 0] φ₀) (hφ₀_lp : MemLp φ₀ 2 P) :
    IsUncoupledOUSolution ℱ W P hW m M ζ T φ₀ (ouDuhamelProcess m M ζ T W φ₀) := by
  let φ := ouDuhamelProcess m M ζ T W φ₀
  have hB : ∀ j, IsBrownianReal (W j) P :=
    fun j ↦ ⟨(hW j).toIsPreBrownianReal, .of_forall (hW_cont j)⟩
  have hW_ae : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) := fun j ↦ .of_forall (hW_cont j)
  have hpred : IsStronglyPredictable ℱ φ :=
    (stronglyAdapted_ouDuhamelProcess hW hW_cont m M ζ T
      hφ₀_meas).isStronglyPredictable_of_continuous fun ω ↦
        continuous_ouDuhamelProcess m M ζ T φ₀ fun j ↦ hW_cont j ω
  obtain ⟨Y, hY, _⟩ := exists_isUncoupledOUSolution hW hW_ae m M ζ T hφ₀_meas hφ₀_lp
  have hind := isUncoupledOUSolution_ae_eq_ouDuhamelProcess hW_ae hY
  rw [isUncoupledOUSolution_iff] at hY
  have hYproc := hY.isVectorMultiItoProcess
  rw [isUncoupledOUSolution_iff, isLinearItoSDESolution_iff_isVectorMultiItoProcess,
    isVectorMultiItoProcess_iff]
  intro i
  rw [isMultiItoProcess_iff]
  dsimp only
  simp only [Pi.zero_apply, Matrix.zero_mulVec, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_toLp, add_zero, zero_add]
  have hbi_drift_Y := (hYproc.coord i).brownianIntegrable_drift
  have hdrift_pred : IsStronglyPredictable ℱ (fun s ω ↦
      ((-driftMatrix m M ζ) *ᵥ (φ s ω).ofLp) i) := by
    let A := -driftMatrix m M ζ
    let L : PhaseSpace N →L[ℝ] ℝ :=
      { toFun := fun v ↦ (A *ᵥ v.ofLp) i
        map_add' := fun u v ↦ by simp [Matrix.mulVec_add]
        map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul]
        cont := by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum Finset.univ fun y _ ↦
            continuous_const.mul ((ouProjCLM y).continuous) }
    unfold IsStronglyPredictable
    exact L.continuous.comp_stronglyMeasurable hpred
  have hbi_drift_φ : BrownianIntegrable ℱ P (fun s ω ↦
      ((-driftMatrix m M ζ) *ᵥ (φ s ω).ofLp) i) := by
    refine hbi_drift_Y.congr hdrift_pred fun U ↦ ?_
    have hae_prod : ∀ᵐ (p : ℝ≥0 × Ω) ∂(((volume.restrict (Set.Ioc 0 (U : ℝ))).comap
        ((↑) : ℝ≥0 → ℝ)).prod P), ∀ s, Y s p.2 = φ s p.2 :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hind
    filter_upwards [hae_prod] with ⟨s, ω⟩ hp
    change (WithLp.toLp 2 ((-driftMatrix m M ζ) *ᵥ (Y s ω).ofLp) +
      (0 : ℝ≥0 → Ω → PhaseSpace N) s ω).ofLp i = ((-driftMatrix m M ζ) *ᵥ (φ s ω).ofLp) i
    rw [hp s]
    simp only [Pi.zero_apply, add_zero]
  have hbi_diff_φ (k : Fin N) :
      BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ diffusionMatrix m ζ T i (Sum.inr k)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  refine ⟨(stronglyMeasurable_euclidean_iff.mp hφ₀_meas) i,
    (memLp_two_euclidean_iff.mp hφ₀_lp) i,
    (isStronglyPredictable_euclidean_iff.mp hpred) i,
    .of_forall (fun ω ↦ (ouProjCLM i).continuous.comp
      (continuous_ouDuhamelProcess m M ζ T φ₀ fun j ↦ hW_cont j ω)),
    fun t ↦ (memLp_two_euclidean_iff.mp (memLp_ouDuhamelProcess m M ζ T hB hφ₀_lp t)) i,
    hbi_drift_φ, hbi_diff_φ, fun t ↦ ?_⟩
  filter_upwards [ou_const_coeff_itoIntegral_indist hW hW_ae m ζ T i] with ω hIto
  have hdu := congrArg (fun v : PhaseSpace N ↦ v.ofLp i)
    (ouDuhamelProcess_eq_integral m M ζ T φ₀ (fun j ↦ hW_cont j ω) t)
  simp only [WithLp.ofLp_add, Pi.add_apply] at hdu
  have hint_cont : Continuous fun s : ℝ ↦
      ((-driftMatrix m M ζ) *ᵥ (φ s.toNNReal ω).ofLp) := by
    let A := -driftMatrix m M ζ
    refine continuous_pi fun x ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun y _ ↦ continuous_const.mul
      ((ouProjCLM y).continuous.comp
        ((continuous_ouDuhamelProcess m M ζ T φ₀ fun j ↦ hW_cont j ω).comp
          continuous_real_toNNReal))
  have hcomm : (∫ s in (0 : ℝ)..(t : ℝ),
      (-driftMatrix m M ζ) *ᵥ (φ s.toNNReal ω).ofLp) i =
      ∫ s in (0 : ℝ)..(t : ℝ), ((-driftMatrix m M ζ) *ᵥ (φ s.toNNReal ω).ofLp) i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ⊕ Fin N ↦ ℝ)
        i).intervalIntegral_comp_comm
      (hint_cont.intervalIntegrable 0 (t : ℝ))).symm
  rw [hdu, hcomm, ← ou_setIntegral_Ioc_nnvolume_eq_intervalIntegral
    (fun s ↦ ((-driftMatrix m M ζ) *ᵥ (φ s ω).ofLp) i) t, hIto t]

end OUSDEWellPosedness

/-! ### 2. Exact Same-Time and Two-Time Covariance (Eqs. (15)–(17), (19)) -/

section OUCovariance

/-- Finite-time uncoupled Ornstein–Uhlenbeck covariance matrix
`C(t, t) = ∫_0^t e^{-s A} σ σᵀ e^{-s Aᵀ} ds`. -/
noncomputable def ouSameTimeCov {N : ℕ} (m M ζ T : Fin N → ℝ) (t : ℝ≥0) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.matrixIntervalIntegral (fun s : ℝ ↦
    NormedSpace.exp (-s • driftMatrix m M ζ) *
      (diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ) *
      NormedSpace.exp (-s • (driftMatrix m M ζ)ᵀ)) 0 (t : ℝ)

theorem ouSameTimeCov_def {N : ℕ} (m M ζ T : Fin N → ℝ) :
    ouSameTimeCov m M ζ T = fun (t : ℝ≥0) ↦ Matrix.matrixIntervalIntegral (fun s : ℝ ↦
      NormedSpace.exp (-s • driftMatrix m M ζ) *
        (diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ) *
        NormedSpace.exp (-s • (driftMatrix m M ζ)ᵀ)) 0 (t : ℝ) := by rfl

@[simp] theorem ouSameTimeCov_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (t : ℝ≥0) :
    ouSameTimeCov m M ζ T t = Matrix.matrixIntervalIntegral (fun s : ℝ ↦
      NormedSpace.exp (-s • driftMatrix m M ζ) *
        (diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ) *
        NormedSpace.exp (-s • (driftMatrix m M ζ)ᵀ)) 0 (t : ℝ) := by rfl

/-- Two-time uncoupled Ornstein–Uhlenbeck covariance matrix `C(t, t')`. -/
noncomputable def ouTwoTimeCov {N : ℕ} (m M ζ T : Fin N → ℝ) (t t' : ℝ≥0) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  if t' ≤ t then
    NormedSpace.exp (-((t : ℝ) - (t' : ℝ)) • driftMatrix m M ζ) * ouSameTimeCov m M ζ T t'
  else
    ouSameTimeCov m M ζ T t * NormedSpace.exp (-((t' : ℝ) - (t : ℝ)) • (driftMatrix m M ζ)ᵀ)

theorem ouTwoTimeCov_def {N : ℕ} (m M ζ T : Fin N → ℝ) :
    ouTwoTimeCov m M ζ T = fun (t t' : ℝ≥0) ↦ if t' ≤ t then
      NormedSpace.exp (-((t : ℝ) - (t' : ℝ)) • driftMatrix m M ζ) * ouSameTimeCov m M ζ T t'
    else
      ouSameTimeCov m M ζ T t * NormedSpace.exp (-((t' : ℝ) - (t : ℝ)) • (driftMatrix m M ζ)ᵀ) := by
  rfl

@[simp] theorem ouTwoTimeCov_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (t t' : ℝ≥0) :
    ouTwoTimeCov m M ζ T t t' = if t' ≤ t then
      NormedSpace.exp (-((t : ℝ) - (t' : ℝ)) • driftMatrix m M ζ) * ouSameTimeCov m M ζ T t'
    else
      ouSameTimeCov m M ζ T t * NormedSpace.exp (-((t' : ℝ) - (t : ℝ)) • (driftMatrix m M ζ)ᵀ) := by
  rfl

/-- At equal times `t' = t`, `ouTwoTimeCov m M ζ T t t` reduces to `ouSameTimeCov m M ζ T t`. -/
theorem ouTwoTimeCov_self {N : ℕ} (m M ζ T : Fin N → ℝ) (t : ℝ≥0) :
    ouTwoTimeCov m M ζ T t t = ouSameTimeCov m M ζ T t := by
  simp [ouTwoTimeCov_apply]

/-- Closed-form Lyapunov representation `C(t, t) = C - e^{-t A} C e^{-t Aᵀ}`. -/
theorem ouSameTimeCov_eq_stationaryCov_sub {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, m j ≠ 0) (hM : ∀ j, M j ≠ 0) (h_nonneg : ∀ j, 0 ≤ 2 * m j * ζ j * T j)
    (t : ℝ≥0) :
    ouSameTimeCov m M ζ T t = stationaryCov m M T -
      NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) * stationaryCov m M T *
        NormedSpace.exp (-(t : ℝ) • (driftMatrix m M ζ)ᵀ) :=
  stationaryCov_integral_eq hm hM h_nonneg (t : ℝ)

/-- Symmetry `(ouSameTimeCov m M ζ T t)ᵀ = ouSameTimeCov m M ζ T t`. -/
theorem isSymm_ouSameTimeCov {N : ℕ} (m M ζ T : Fin N → ℝ) (t : ℝ≥0) :
    (ouSameTimeCov m M ζ T t).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply, ouSameTimeCov_apply, Matrix.matrixIntervalIntegral_apply,
    Matrix.matrixIntervalIntegral_apply]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hT : (NormedSpace.exp (-s • driftMatrix m M ζ) *
      (diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ) *
      NormedSpace.exp (-s • (driftMatrix m M ζ)ᵀ))ᵀ =
      NormedSpace.exp (-s • driftMatrix m M ζ) *
        (diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ) *
        NormedSpace.exp (-s • (driftMatrix m M ζ)ᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← Matrix.exp_transpose, ← Matrix.exp_transpose,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_transpose, ← Matrix.mul_assoc]
  exact (congrArg (fun M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ ↦ M y x) hT).symm

/-- Transposition law `(ouTwoTimeCov m M ζ T t t')ᵀ = ouTwoTimeCov m M ζ T t' t`. -/
theorem ouTwoTimeCov_transpose {N : ℕ} (m M ζ T : Fin N → ℝ) (t t' : ℝ≥0) :
    (ouTwoTimeCov m M ζ T t t')ᵀ = ouTwoTimeCov m M ζ T t' t := by
  by_cases h1 : t' ≤ t
  · by_cases h2 : t ≤ t'
    · have heq : t = t' := le_antisymm h2 h1
      subst heq; simpa only [ouTwoTimeCov_self] using (isSymm_ouSameTimeCov m M ζ T t).eq
    · rw [ouTwoTimeCov_apply, ite_eq_left h1, ouTwoTimeCov_apply, ite_eq_right h2,
        Matrix.transpose_mul, (isSymm_ouSameTimeCov m M ζ T t').eq,
        ← Matrix.exp_transpose, Matrix.transpose_smul]
  · have h2 : t ≤ t' := (lt_of_not_ge h1).le
    rw [ouTwoTimeCov_apply, ite_eq_right h1, ouTwoTimeCov_apply, ite_eq_left h2,
      Matrix.transpose_mul, (isSymm_ouSameTimeCov m M ζ T t).eq,
      ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_transpose]

/-- Stationary limit `ouSameTimeCov m M ζ T t → stationaryCov m M T` as `t → ∞`. -/
theorem tendsto_ouSameTimeCov_atTop {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j) :
    Tendsto (ouSameTimeCov m M ζ T) atTop (𝓝 (stationaryCov m M T)) := by
  exact (tendsto_stationaryCov_integral hm hM hζ hT).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)

private lemma ouSameTimeCov_eq_site_integral {N : ℕ} (m M ζ T : Fin N → ℝ) (t : ℝ≥0)
    (x y : Fin N ⊕ Fin N) :
    ouSameTimeCov m M ζ T t x y =
      if Sum.elim id id x = Sum.elim id id y then
        let j := Sum.elim id id x
        let ax : Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x
        let ay : Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y
        (Real.sqrt (2 * m j * ζ j * T j) * Real.sqrt (2 * m j * ζ j * T j)) *
          ∫ s in (0 : ℝ)..(t : ℝ),
            NormedSpace.exp (-s • siteBlockA (m j) (M j) (ζ j)) ax 1 *
              NormedSpace.exp (-s • siteBlockA (m j) (M j) (ζ j)) ay 1
      else 0 := by
  rw [ouSameTimeCov_apply, Matrix.matrixIntervalIntegral_apply]
  have hpt (s : ℝ) : (NormedSpace.exp (-s • driftMatrix m M ζ) *
      (diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ) *
      NormedSpace.exp (-s • (driftMatrix m M ζ)ᵀ)) x y =
      if Sum.elim id id x = Sum.elim id id y then
        let j := Sum.elim id id x
        let ax : Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x
        let ay : Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y
        (Real.sqrt (2 * m j * ζ j * T j) * Real.sqrt (2 * m j * ζ j * T j)) *
          (NormedSpace.exp (-s • siteBlockA (m j) (M j) (ζ j)) ax 1 *
            NormedSpace.exp (-s • siteBlockA (m j) (M j) (ζ j)) ay 1)
      else 0 := by
    have hdiff_mul (z₁ z₂ : Fin N ⊕ Fin N) :
        (diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ) z₁ z₂ =
          match z₁, z₂ with
          | Sum.inr k, Sum.inr l =>
              if k = l then Real.sqrt (2 * m k * ζ k * T k) * Real.sqrt (2 * m k * ζ k * T k)
              else 0
          | _, _ => 0 := by
      cases z₁ with
      | inl _ => simp [diffusionMatrix_apply, Matrix.mul_apply]
      | inr k =>
        cases z₂ with
        | inl _ => simp [diffusionMatrix_apply, Matrix.mul_apply]
        | inr l =>
          simp only [diffusionMatrix_apply, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
            Matrix.diagonal_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
            add_zero, zero_add, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_apply]
    have hsum_inr : (NormedSpace.exp (-s • driftMatrix m M ζ) *
        (diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ) *
        NormedSpace.exp (-s • (driftMatrix m M ζ)ᵀ)) x y =
        ∑ k : Fin N,
          NormedSpace.exp (-s • driftMatrix m M ζ) x (Sum.inr k) *
            (Real.sqrt (2 * m k * ζ k * T k) * Real.sqrt (2 * m k * ζ k * T k)) *
            NormedSpace.exp (-s • (driftMatrix m M ζ)ᵀ) (Sum.inr k) y := by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, hdiff_mul, mul_zero, zero_mul,
        Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum_inr]
    have htr (k : Fin N) :
        NormedSpace.exp (-s • (driftMatrix m M ζ)ᵀ) (Sum.inr k) y =
          NormedSpace.exp (-s • driftMatrix m M ζ) y (Sum.inr k) := by
      rw [← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.transpose_apply]
    simp_rw [htr]
    by_cases hxy : Sum.elim id id x = Sum.elim id id y
    · rw [ite_eq_left hxy]
      let j := Sum.elim id id x
      rw [Finset.sum_eq_single j]
      · have hx_eq : x = if (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) x) = 0 then Sum.inl j
            else Sum.inr j := by cases x <;> simp [j]
        have hy_eq : y = if (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) y) = 0 then Sum.inl j
            else Sum.inr j := by cases y <;> simp [j, hxy]
        have hx_block := exp_neg_driftMatrix_eq_siteBlockA m M ζ s j
          (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x) 1
        have hy_block := exp_neg_driftMatrix_eq_siteBlockA m M ζ s j
          (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y) 1
        simp only [one_ne_zero, ↓reduceIte] at hx_block hy_block
        rw [← hx_eq] at hx_block
        rw [← hy_eq] at hy_block
        rw [hx_block, hy_block]; ring
      · intro k _ hkj
        have hxk : Sum.elim id id x ≠ Sum.elim id id (Sum.inr k) := by simpa [j] using hkj.symm
        rw [exp_neg_driftMatrix_diff_site_eq_zero m M ζ s hxk]; simp
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · rw [ite_eq_right hxy]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hxk : Sum.elim id id x = k
      · have hyk : Sum.elim id id y ≠ Sum.elim id id (Sum.inr k) := by
          simpa [hxk] using fun h ↦ hxy (hxk.trans h.symm)
        rw [exp_neg_driftMatrix_diff_site_eq_zero m M ζ s hyk, mul_zero]
      · have hxk' : Sum.elim id id x ≠ Sum.elim id id (Sum.inr k) := by simpa using hxk
        rw [exp_neg_driftMatrix_diff_site_eq_zero m M ζ s hxk', zero_mul, zero_mul]
  simp_rw [hpt]
  split_ifs with hxy
  · rw [intervalIntegral.integral_const_mul]
  · simp

private def sitePathLimCov (m M ζ T : ℝ) (t : ℝ≥0) (a : Fin 2) (f : ℝ≥0 → ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ Real.sqrt (2 * m * ζ * T) * ((if a = 0 then 0 else f t) +
    ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) *
      (((-siteBlockA m M ζ * NormedSpace.exp
        (-((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)) • siteBlockA m M ζ)) a 1) *
        f (((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal)))) atTop

private lemma measurable_sitePathLimCov (m M ζ T : ℝ) (t : ℝ≥0) (a : Fin 2) :
    Measurable (sitePathLimCov m M ζ T t a) := by
  refine Measurable.liminf fun n ↦ measurable_const.mul (Measurable.add ?_
    (Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_const.mul (measurable_pi_apply _))))
  split_ifs <;> [exact measurable_const; exact measurable_pi_apply t]

private lemma exp_neg_sub_smul_cov {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (a b : ℝ) :
    NormedSpace.exp (-(a + b) • A) = NormedSpace.exp (-a • A) * NormedSpace.exp (-b • A) := by
  have hsp : -(a + b) • A = (-a • A) + (-b • A) := by module
  have hcomm : Commute (-a • A) (-b • A) := ((Commute.refl A).smul_left (-a)).smul_right (-b)
  rw [hsp, Matrix.exp_add_of_commute _ _ hcomm]

/-- Off-diagonal site entries (`Sum.elim id id x ≠ Sum.elim id id y`) of `ouSameTimeCov`
vanish identically. -/
theorem ouSameTimeCov_diff_site_eq_zero {N : ℕ} (m M ζ T : Fin N → ℝ) (t : ℝ≥0)
    {x y : Fin N ⊕ Fin N} (hxy : Sum.elim id id x ≠ Sum.elim id id y) :
    ouSameTimeCov m M ζ T t x y = 0 := by
  rw [ouSameTimeCov_eq_site_integral, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]

/-- Off-diagonal site entries (`Sum.elim id id x ≠ Sum.elim id id y`) of `ouTwoTimeCov`
vanish identically. -/
theorem ouTwoTimeCov_diff_site_eq_zero {N : ℕ} (m M ζ T : Fin N → ℝ) (t t' : ℝ≥0)
    {x y : Fin N ⊕ Fin N} (hxy : Sum.elim id id x ≠ Sum.elim id id y) :
    ouTwoTimeCov m M ζ T t t' x y = 0 := by
  rw [ouTwoTimeCov_apply]
  split_ifs with ht
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : Sum.elim id id x = Sum.elim id id z
    · rw [ouSameTimeCov_diff_site_eq_zero m M ζ T t' (by rw [← hxz]; exact hxy), mul_zero]
    · rw [exp_neg_driftMatrix_diff_site_eq_zero m M ζ _ hxz, zero_mul]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hxz : Sum.elim id id x = Sum.elim id id z
    · have hzy : Sum.elim id id z ≠ Sum.elim id id y := by rw [← hxz]; exact hxy
      have htr : NormedSpace.exp (-((t' : ℝ) - (t : ℝ)) • (driftMatrix m M ζ)ᵀ) z y =
          NormedSpace.exp (-((t' : ℝ) - (t : ℝ)) • driftMatrix m M ζ) y z := by
        rw [← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.transpose_apply]
      rw [htr, exp_neg_driftMatrix_diff_site_eq_zero m M ζ _ fun h ↦ hzy h.symm, mul_zero]
    · rw [ouSameTimeCov_diff_site_eq_zero m M ζ T t hxz, zero_mul]

/-- Exact **two-time cross-moment matrix** of the zero-initialized uncoupled Ornstein–Uhlenbeck
Duhamel process `ouDuhamelProcess m M ζ T W 0` under independent Brownian channels `W`. -/
theorem vecCrossMoment_ouDuhamelProcess {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P) (t t' : ℝ≥0) :
    vecCrossMoment P (ouDuhamelProcess m M ζ T W 0 t) (ouDuhamelProcess m M ζ T W 0 t') =
      ouTwoTimeCov m M ζ T t t' := by
  have := hind.isProbabilityMeasure
  let φ := ouDuhamelProcess m M ζ T W 0
  have hle_case (u v : ℝ≥0) (hvu : v ≤ u) :
      vecCrossMoment P (φ u) (φ v) = ouTwoTimeCov m M ζ T u v := by
    ext x y
    rw [vecCrossMoment_apply]
    have hφ_site (r : ℝ≥0) (z : Fin N ⊕ Fin N) (ω : Ω) :
        (φ r ω).ofLp z = ouSitePath (m (Sum.elim id id z)) (M (Sum.elim id id z))
          (ζ (Sum.elim id id z)) (T (Sum.elim id id z))
          (fun s ↦ W (Sum.elim id id z) s ω) r
          (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) z) := by
      cases z <;> simp [φ, ouDuhamelProcess_apply]
    by_cases hxy : Sum.elim id id x = Sum.elim id id y
    · let j := Sum.elim id id x
      let ax : Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x
      let ay : Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y
      have hax_eq : (fun ω ↦ (φ u ω).ofLp x) =ᵐ[P] fun ω ↦ Real.sqrt (2 * m j * ζ j * T j) *
          (hW j).toIsPreBrownianReal.wienerIntegralL2 u
            (ouSiteKernelLp (m j) (M j) (ζ j) ax u u) ω := by
        filter_upwards [ouSitePath_ae_eq_wienerIntegralL2 (hW j) (m j) (M j) (ζ j) (T j) ax
          le_rfl] with ω hω
        rw [hφ_site u x ω]; exact hω
      have hay_eq : (fun ω ↦ (φ v ω).ofLp y) =ᵐ[P] fun ω ↦ Real.sqrt (2 * m j * ζ j * T j) *
          (hW j).toIsPreBrownianReal.wienerIntegralL2 u
            (ouSiteKernelLp (m j) (M j) (ζ j) ay v u) ω := by
        filter_upwards [ouSitePath_ae_eq_wienerIntegralL2 (hW j) (m j) (M j) (ζ j) (T j) ay
          hvu] with ω hω
        have hy_site := hφ_site v y ω
        change _ = ouSitePath (m (Sum.elim id id y)) (M (Sum.elim id id y))
          (ζ (Sum.elim id id y)) (T (Sum.elim id id y))
          (fun s ↦ W (Sum.elim id id y) s ω) v ay at hy_site
        rw [← hxy] at hy_site
        rw [hy_site]; exact hω
      have hint_eq : ∫ ω, (φ u ω).ofLp x * (φ v ω).ofLp y ∂P =
          (Real.sqrt (2 * m j * ζ j * T j) * Real.sqrt (2 * m j * ζ j * T j)) *
            ⟪ouSiteKernelLp (m j) (M j) (ζ j) ax u u,
              ouSiteKernelLp (m j) (M j) (ζ j) ay v u⟫_ℝ := by
        have hae : (fun ω ↦ (φ u ω).ofLp x * (φ v ω).ofLp y) =ᵐ[P] fun ω ↦
            (Real.sqrt (2 * m j * ζ j * T j) * Real.sqrt (2 * m j * ζ j * T j)) *
              ((hW j).toIsPreBrownianReal.wienerIntegralL2 u
                  (ouSiteKernelLp (m j) (M j) (ζ j) ax u u) ω *
                (hW j).toIsPreBrownianReal.wienerIntegralL2 u
                  (ouSiteKernelLp (m j) (M j) (ζ j) ay v u) ω) := by
          filter_upwards [hax_eq, hay_eq] with ω h1 h2
          rw [h1, h2]; ring
        rw [integral_congr_ae hae, integral_const_mul]
        congr 1
        rw [← (hW j).toIsPreBrownianReal.inner_wienerIntegralL2 u, L2.inner_def]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp [RCLike.inner_apply, mul_comm]
      have hinner_eq : ⟪ouSiteKernelLp (m j) (M j) (ζ j) ax u u,
          ouSiteKernelLp (m j) (M j) (ζ j) ay v u⟫_ℝ =
          ∫ r in (0 : ℝ)..(v : ℝ),
            NormedSpace.exp (-((u : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) ax 1 *
              NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) ay 1 := by
        rw [L2.inner_def]
        have hae_ker : (fun s ↦ inner ℝ
            (ouSiteKernelLp (m j) (M j) (ζ j) ax u u s)
            (ouSiteKernelLp (m j) (M j) (ζ j) ay v u s)) =ᵐ[timeMeasure u]
            (Set.Ioc 0 v).indicator (fun s : ℝ≥0 ↦
              NormedSpace.exp (-((u : ℝ) - s) • siteBlockA (m j) (M j) (ζ j)) ax 1 *
                NormedSpace.exp (-((v : ℝ) - s) • siteBlockA (m j) (M j) (ζ j)) ay 1) := by
          rw [ouSiteKernelLp_def, ouSiteKernelLp_def]
          filter_upwards [(memLp_ouSiteKernel (m j) (M j) (ζ j) ax u u).coeFn_toLp,
            (memLp_ouSiteKernel (m j) (M j) (ζ j) ay v u).coeFn_toLp] with s hs1 hs2
          simp only [RCLike.inner_apply, conj_trivial, hs1, hs2]
          by_cases hmem_v : s ∈ Set.Ioc 0 v
          · have hmem_u : s ∈ Set.Ioc 0 u := ⟨hmem_v.1, hmem_v.2.trans hvu⟩
            rw [Set.indicator_of_mem hmem_u, Set.indicator_of_mem hmem_v,
              Set.indicator_of_mem hmem_v, mul_comm]
          · rw [Set.indicator_of_notMem hmem_v, Set.indicator_of_notMem hmem_v, zero_mul]
        rw [integral_congr_ae hae_ker, timeMeasure_eq_nnvolume_restrict,
          MeasureTheory.setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hvu),
          ou_setIntegral_Ioc_coe_nnvolume (fun r ↦
            NormedSpace.exp (-((u : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) ax 1 *
              NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) ay 1) v]
      have hker_split (r : ℝ) :
          NormedSpace.exp (-((u : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) ax 1 =
            ∑ b : Fin 2,
              NormedSpace.exp (-((u : ℝ) - (v : ℝ)) • siteBlockA (m j) (M j) (ζ j)) ax b *
                NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) b 1 := by
        have hsum : -((u : ℝ) - r) = -(((u : ℝ) - (v : ℝ)) + ((v : ℝ) - r)) := by ring
        rw [show -((u : ℝ) - r) • siteBlockA (m j) (M j) (ζ j) =
            -(((u : ℝ) - (v : ℝ)) + ((v : ℝ) - r)) • siteBlockA (m j) (M j) (ζ j) by
            rw [hsum],
          exp_neg_sub_smul_cov, Matrix.mul_apply]
      have hcont_ker (b : Fin 2) : Continuous fun r : ℝ ↦
          NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) b 1 *
            NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) ay 1 :=
        ((continuous_apply 1).comp ((continuous_apply b).comp
          ((Matrix.continuous_exp_smul _).comp (continuous_const.sub continuous_id).neg))).mul
          ((continuous_apply 1).comp ((continuous_apply ay).comp
            ((Matrix.continuous_exp_smul _).comp (continuous_const.sub continuous_id).neg)))
      have hcov_rhs : ouTwoTimeCov m M ζ T u v x y =
          (Real.sqrt (2 * m j * ζ j * T j) * Real.sqrt (2 * m j * ζ j * T j)) *
            ∑ b : Fin 2,
              NormedSpace.exp (-((u : ℝ) - (v : ℝ)) • siteBlockA (m j) (M j) (ζ j)) ax b *
                ∫ r in (0 : ℝ)..(v : ℝ),
                  NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) b 1 *
                    NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) ay 1 := by
        rw [ouTwoTimeCov_apply, ite_eq_left_iff.mpr fun h ↦ absurd hvu h, Matrix.mul_apply]
        have hx_eq : x = if ax = 0 then Sum.inl j else Sum.inr j := by cases x <;> simp [ax, j]
        have hy_eq : y = if ay = 0 then Sum.inl j else Sum.inr j := by cases y <;> simp [ay, j, hxy]
        have hsum_b : (∑ z : Fin N ⊕ Fin N,
            NormedSpace.exp (-((u : ℝ) - (v : ℝ)) • driftMatrix m M ζ) x z *
              ouSameTimeCov m M ζ T v z y) =
            ∑ b : Fin 2,
              NormedSpace.exp (-((u : ℝ) - (v : ℝ)) • siteBlockA (m j) (M j) (ζ j)) ax b *
                ouSameTimeCov m M ζ T v (if b = 0 then Sum.inl j else Sum.inr j) y := by
          rw [Fin.sum_univ_two]
          simp only [Fin.isValue]
          have hpair : ∑ z : Fin N ⊕ Fin N,
              NormedSpace.exp (-((u : ℝ) - (v : ℝ)) • driftMatrix m M ζ) x z *
                ouSameTimeCov m M ζ T v z y =
              NormedSpace.exp (-((u : ℝ) - (v : ℝ)) • driftMatrix m M ζ) x (Sum.inl j) *
                  ouSameTimeCov m M ζ T v (Sum.inl j) y +
                NormedSpace.exp (-((u : ℝ) - (v : ℝ)) • driftMatrix m M ζ) x (Sum.inr j) *
                  ouSameTimeCov m M ζ T v (Sum.inr j) y := by
            simp only [Fintype.sum_sum_type]
            congr 1
            · rw [Finset.sum_eq_single j]
              · intro k _ hkj
                rw [exp_neg_driftMatrix_diff_site_eq_zero m M ζ _
                  (by simpa [j] using hkj.symm), zero_mul]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            · rw [Finset.sum_eq_single j]
              · intro k _ hkj
                rw [exp_neg_driftMatrix_diff_site_eq_zero m M ζ _
                  (by simpa [j] using hkj.symm), zero_mul]
              · intro hj; exact absurd (Finset.mem_univ j) hj
          rw [hpair]; simp only [↓reduceIte, one_ne_zero]
          have hE0 := exp_neg_driftMatrix_eq_siteBlockA m M ζ ((u : ℝ) - v) j ax 0
          have hE1 := exp_neg_driftMatrix_eq_siteBlockA m M ζ ((u : ℝ) - v) j ax 1
          simp only [↓reduceIte, one_ne_zero] at hE0 hE1
          rw [← hx_eq] at hE0 hE1
          rw [hE0, hE1]
        rw [hsum_b]
        simp_rw [ouSameTimeCov_eq_site_integral]
        have heq_b (b : Fin 2) :
            ouSameTimeCov m M ζ T v (if b = 0 then Sum.inl j else Sum.inr j) y =
              (Real.sqrt (2 * m j * ζ j * T j) * Real.sqrt (2 * m j * ζ j * T j)) *
                ∫ r in (0 : ℝ)..(v : ℝ),
                  NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) b 1 *
                    NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) ay 1 := by
          rw [ouSameTimeCov_eq_site_integral]
          have hsite_b : Sum.elim id id (if b = 0 then Sum.inl j else Sum.inr j) = j := by
            fin_cases b <;> simp
          have hcond : Sum.elim id id (if b = 0 then Sum.inl j else Sum.inr j) =
              Sum.elim id id y := hsite_b.trans (by simpa [j] using hxy)
          rw [ite_eq_left hcond]
          have ha_b : Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)
              (if b = 0 then Sum.inl j else Sum.inr j) = b := by fin_cases b <;> simp
          dsimp only [ay]
          simp only [hsite_b, ha_b]
          congr 1
          symm
          rw [intervalIntegral.integral_comp_sub_left (fun s ↦
            NormedSpace.exp (-s • siteBlockA (m j) (M j) (ζ j)) b 1 *
              NormedSpace.exp (-s • siteBlockA (m j) (M j) (ζ j))
                (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y) 1) (v : ℝ), sub_self, sub_zero]
        simp_rw [← ouSameTimeCov_eq_site_integral, heq_b]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hint_eq, hinner_eq, hcov_rhs]
      congr 1
      have hrew : (fun r : ℝ ↦
          NormedSpace.exp (-((u : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) ax 1 *
            NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) ay 1) =
          fun r : ℝ ↦ ∑ b : Fin 2,
            NormedSpace.exp (-((u : ℝ) - (v : ℝ)) • siteBlockA (m j) (M j) (ζ j)) ax b *
              (NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) b 1 *
                NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) ay 1) := by
        ext r; rw [hker_split r, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hrew, intervalIntegral.integral_finsetSum (f := fun b r ↦
        NormedSpace.exp (-((u : ℝ) - (v : ℝ)) • siteBlockA (m j) (M j) (ζ j)) ax b *
          (NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) b 1 *
            NormedSpace.exp (-((v : ℝ) - r) • siteBlockA (m j) (M j) (ζ j)) ay 1)) fun b _ ↦
        (continuous_const.mul (hcont_ker b)).intervalIntegrable 0 (v : ℝ)]
      exact Finset.sum_congr rfl fun b _ ↦ intervalIntegral.integral_const_mul _ _
    · rw [ouTwoTimeCov_diff_site_eq_zero m M ζ T u v hxy]
      let jx := Sum.elim id id x
      let jy := Sum.elim id id y
      let ax : Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x
      let ay : Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y
      have hind_lim : IndepFun
          (fun ω ↦ sitePathLimCov (m jx) (M jx) (ζ jx) (T jx) u ax (fun s ↦ W jx s ω))
          (fun ω ↦ sitePathLimCov (m jy) (M jy) (ζ jy) (T jy) v ay (fun s ↦ W jy s ω)) P :=
        (hind.indepFun hxy).comp (measurable_sitePathLimCov _ _ _ _ _ _)
          (measurable_sitePathLimCov _ _ _ _ _ _)
      have hx_ae : (fun ω ↦ (φ u ω).ofLp x) =ᵐ[P]
          fun ω ↦ sitePathLimCov (m jx) (M jx) (ζ jx) (T jx) u ax (fun s ↦ W jx s ω) := by
        filter_upwards [(hW jx).cont] with ω hω
        have hcont : Continuous fun s : ℝ ↦
            ((-siteBlockA (m jx) (M jx) (ζ jx) *
              NormedSpace.exp (-((u : ℝ) - s) • siteBlockA (m jx) (M jx) (ζ jx))) ax 1) *
              W jx s.toNNReal ω :=
          ((continuous_apply 1).comp ((continuous_apply ax).comp (continuous_const.matrix_mul
            ((Matrix.continuous_exp_smul _).comp (continuous_const.sub continuous_id).neg)))).mul
            (hω.comp continuous_real_toNNReal)
        rw [hφ_site u x ω, ouSitePath_apply]
        exact (((ou_tendsto_leftRiemannSum hcont u).const_add
          (if ax = 0 then (0 : ℝ) else W jx u ω)).const_mul
          (Real.sqrt (2 * m jx * ζ jx * T jx))).liminf_eq.symm
      have hy_ae : (fun ω ↦ (φ v ω).ofLp y) =ᵐ[P]
          fun ω ↦ sitePathLimCov (m jy) (M jy) (ζ jy) (T jy) v ay (fun s ↦ W jy s ω) := by
        filter_upwards [(hW jy).cont] with ω hω
        have hcont : Continuous fun s : ℝ ↦
            ((-siteBlockA (m jy) (M jy) (ζ jy) *
              NormedSpace.exp (-((v : ℝ) - s) • siteBlockA (m jy) (M jy) (ζ jy))) ay 1) *
              W jy s.toNNReal ω :=
          ((continuous_apply 1).comp ((continuous_apply ay).comp (continuous_const.matrix_mul
            ((Matrix.continuous_exp_smul _).comp (continuous_const.sub continuous_id).neg)))).mul
            (hω.comp continuous_real_toNNReal)
        rw [hφ_site v y ω, ouSitePath_apply]
        exact (((ou_tendsto_leftRiemannSum hcont v).const_add
          (if ay = 0 then (0 : ℝ) else W jy v ω)).const_mul
          (Real.sqrt (2 * m jy * ζ jy * T jy))).liminf_eq.symm
      have hind_φ : IndepFun (fun ω ↦ (φ u ω).ofLp x) (fun ω ↦ (φ v ω).ofLp y) P :=
        hind_lim.congr hx_ae.symm hy_ae.symm
      have hmx : ∫ ω, (φ u ω).ofLp x ∂P = 0 := by
        have hm0 := (memLp_ouDuhamelProcess m M ζ T hW MemLp.zero u).integrable one_le_two
        have hx_proj : (fun ω ↦ (φ u ω).ofLp x) =
            fun ω ↦ ouProjCLM x (ouDuhamelProcess m M ζ T W 0 u ω) := rfl
        rw [hx_proj, (ouProjCLM x).integral_comp_comm hm0,
          integral_ouDuhamelProcess_zero_eq_zero m M ζ T hW u, map_zero]
      have hmy : ∫ ω, (φ v ω).ofLp y ∂P = 0 := by
        have hm0 := (memLp_ouDuhamelProcess m M ζ T hW MemLp.zero v).integrable one_le_two
        have hy_proj : (fun ω ↦ (φ v ω).ofLp y) =
            fun ω ↦ ouProjCLM y (ouDuhamelProcess m M ζ T W 0 v ω) := rfl
        rw [hy_proj, (ouProjCLM y).integral_comp_comm hm0,
          integral_ouDuhamelProcess_zero_eq_zero m M ζ T hW v, map_zero]
      rw [show (fun ω ↦ (φ u ω).ofLp x * (φ v ω).ofLp y) =
          (fun ω ↦ (φ u ω).ofLp x) * (fun ω ↦ (φ v ω).ofLp y) from rfl,
        hind_φ.integral_mul_eq_mul_integral
          ((memLp_two_euclidean_iff.mp (memLp_ouDuhamelProcess m M ζ T hW MemLp.zero u))
            x).aestronglyMeasurable
          ((memLp_two_euclidean_iff.mp (memLp_ouDuhamelProcess m M ζ T hW MemLp.zero v))
            y).aestronglyMeasurable,
        hmx, hmy, mul_zero]
  rcases le_total t' t with h | h
  · exact hle_case t t' h
  · rw [← Matrix.transpose_transpose (vecCrossMoment P (φ t) (φ t')),
      vecCrossMoment_transpose, hle_case t' t h, ouTwoTimeCov_transpose]

/-- Coordinatewise exact **two-time covariance** of `ouDuhamelProcess m M ζ T W 0`. -/
theorem covariance_ouDuhamelProcess_apply {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P) (t t' : ℝ≥0) (x y : Fin N ⊕ Fin N) :
    cov[fun ω ↦ (ouDuhamelProcess m M ζ T W 0 t ω).ofLp x,
      fun ω ↦ (ouDuhamelProcess m M ζ T W 0 t' ω).ofLp y; P] =
      ouTwoTimeCov m M ζ T t t' x y := by
  have := hind.isProbabilityMeasure
  have hx := (memLp_two_euclidean_iff.mp (memLp_ouDuhamelProcess m M ζ T hW MemLp.zero t)) x
  have hy := (memLp_two_euclidean_iff.mp (memLp_ouDuhamelProcess m M ζ T hW MemLp.zero t')) y
  have hmx : ∫ ω, (ouDuhamelProcess m M ζ T W 0 t ω).ofLp x ∂P = 0 := by
    have hx_proj : (fun ω ↦ (ouDuhamelProcess m M ζ T W 0 t ω).ofLp x) =
        fun ω ↦ ouProjCLM x (ouDuhamelProcess m M ζ T W 0 t ω) := rfl
    rw [hx_proj, (ouProjCLM x).integral_comp_comm
        ((memLp_ouDuhamelProcess m M ζ T hW MemLp.zero t).integrable one_le_two),
      integral_ouDuhamelProcess_zero_eq_zero m M ζ T hW t, map_zero]
  have hmy : ∫ ω, (ouDuhamelProcess m M ζ T W 0 t' ω).ofLp y ∂P = 0 := by
    have hy_proj : (fun ω ↦ (ouDuhamelProcess m M ζ T W 0 t' ω).ofLp y) =
        fun ω ↦ ouProjCLM y (ouDuhamelProcess m M ζ T W 0 t' ω) := rfl
    rw [hy_proj, (ouProjCLM y).integral_comp_comm
        ((memLp_ouDuhamelProcess m M ζ T hW MemLp.zero t').integrable one_le_two),
      integral_ouDuhamelProcess_zero_eq_zero m M ζ T hW t', map_zero]
  rw [covariance_eq_sub hx hy, hmx, hmy, mul_zero, sub_zero]
  simp only [Pi.mul_apply]
  let φ := ouDuhamelProcess m M ζ T W 0
  rw [← vecCrossMoment_apply P (φ t) (φ t') x y,
    vecCrossMoment_ouDuhamelProcess m M ζ T hW hind t t']

/-- Coordinatewise exact **same-time covariance** of `ouDuhamelProcess m M ζ T W 0`. -/
theorem covariance_ouDuhamelProcess_same_time {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (t : ℝ≥0) (x y : Fin N ⊕ Fin N) :
    cov[fun ω ↦ (ouDuhamelProcess m M ζ T W 0 t ω).ofLp x,
      fun ω ↦ (ouDuhamelProcess m M ζ T W 0 t ω).ofLp y; P] =
      ouSameTimeCov m M ζ T t x y := by
  rw [covariance_ouDuhamelProcess_apply m M ζ T hW hind t t x y, ouTwoTimeCov_self]

/-- Any `IsUncoupledOUSolution` with `φ₀ =ᵐ[P] 0` driven by independent continuous-path
Brownian channels has exact two-time cross-moment `ouTwoTimeCov m M ζ T t t'`. -/
theorem vecCrossMoment_isUncoupledOUSolution_zero_init {N : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin N → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin N, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    {m M ζ T : Fin N → ℝ} {φ₀ : Ω → PhaseSpace N} {φ : ℝ≥0 → Ω → PhaseSpace N}
    (hφ₀ : φ₀ =ᵐ[P] 0) (hφ : IsUncoupledOUSolution ℱ W P hW m M ζ T φ₀ φ)
    (t t' : ℝ≥0) :
    vecCrossMoment P (φ t) (φ t') = ouTwoTimeCov m M ζ T t t' := by
  have hB : ∀ j, IsBrownianReal (W j) P := fun j ↦ ⟨(hW j).toIsPreBrownianReal, hW_cont j⟩
  obtain ⟨φ₀_sol, h0_sol, -⟩ :=
    exists_isUncoupledOUSolution hW hW_cont m M ζ T stronglyMeasurable_zero MemLp.zero
  have hφ_ind : φ ≡ᵐ[P] ouDuhamelProcess m M ζ T W 0 := by
    refine (isUncoupledOUSolution_indist hW_cont hφ₀ hφ h0_sol).trans ?_
    exact isUncoupledOUSolution_ae_eq_ouDuhamelProcess hW_cont h0_sol
  rw [vecCrossMoment_congr_ae (hφ_ind.ae_eq_eval t) (hφ_ind.ae_eq_eval t')]
  exact vecCrossMoment_ouDuhamelProcess m M ζ T hB hind t t'

end OUCovariance

/-! ### 3. Asymptotic Two-Time Covariance & Erratum #2 (Eq. (20)) -/

section OUAsymptoticCovariance

/-- **True asymptotic two-time covariance convergence (Eq. (20) corrected)**: whenever
`m, M, ζ > 0` and `0 ≤ T`, there exist `K, δ > 0` (where `δ` comes from
`exists_exp_neg_driftMatrix_decay`) such that `C(t, t') - e^{-(t-t')A} C` (for `t ≥ t'`) and
`C(t, t') - C e^{-(t'-t)Aᵀ}` (for `t ≤ t'`) are bounded by `K * exp (-δ * (t + t'))`. -/
theorem exists_ouTwoTimeCov_asymptotic_bound {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ t t' : ℝ≥0, ∀ x y : Fin N ⊕ Fin N,
      (t' ≤ t → |ouTwoTimeCov m M ζ T t t' x y -
        (NormedSpace.exp (-((t : ℝ) - (t' : ℝ)) • driftMatrix m M ζ) *
          stationaryCov m M T) x y| ≤ K * Real.exp (-δ * ((t : ℝ) + (t' : ℝ)))) ∧
      (t ≤ t' → |ouTwoTimeCov m M ζ T t t' x y -
        (stationaryCov m M T *
          NormedSpace.exp (-((t' : ℝ) - (t : ℝ)) • (driftMatrix m M ζ)ᵀ)) x y| ≤
        K * Real.exp (-δ * ((t : ℝ) + (t' : ℝ)))) := by
  obtain ⟨K₁, δ, hK₁_pos, hδ_pos, hbd⟩ := exists_exp_neg_driftMatrix_decay hm hM hζ
  let C := stationaryCov m M T
  let S_C : ℝ := ∑ a : Fin N ⊕ Fin N, ∑ b : Fin N ⊕ Fin N, |C a b|
  have hSC_nn : 0 ≤ S_C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let K : ℝ := K₁ ^ 2 * S_C + 1
  have hK_pos : 0 < K := by positivity
  have hmain (u v : ℝ≥0) (x y : Fin N ⊕ Fin N) :
      |(NormedSpace.exp (-(u : ℝ) • driftMatrix m M ζ) * C *
          NormedSpace.exp (-(v : ℝ) • (driftMatrix m M ζ)ᵀ)) x y| ≤
        K * Real.exp (-δ * ((u : ℝ) + (v : ℝ))) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ b : Fin N ⊕ Fin N, |(NormedSpace.exp (-(u : ℝ) • driftMatrix m M ζ) * C) x b *
        NormedSpace.exp (-(v : ℝ) • (driftMatrix m M ζ)ᵀ) b y| ≤
        ∑ a : Fin N ⊕ Fin N, (K₁ * Real.exp (-δ * (u : ℝ))) * |C a b| *
          (K₁ * Real.exp (-δ * (v : ℝ))) := fun b ↦ by
      rw [abs_mul, Matrix.mul_apply]
      have htr : NormedSpace.exp (-(v : ℝ) • (driftMatrix m M ζ)ᵀ) b y =
          NormedSpace.exp (-(v : ℝ) • driftMatrix m M ζ) y b := by
        rw [← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.transpose_apply]
      have hb1 : |∑ a : Fin N ⊕ Fin N,
          NormedSpace.exp (-(u : ℝ) • driftMatrix m M ζ) x a * C a b| ≤
          ∑ a : Fin N ⊕ Fin N, (K₁ * Real.exp (-δ * (u : ℝ))) * |C a b| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hbd (u : ℝ) u.coe_nonneg x a) (abs_nonneg _)
      have hb2 : |NormedSpace.exp (-(v : ℝ) • (driftMatrix m M ζ)ᵀ) b y| ≤
          K₁ * Real.exp (-δ * (v : ℝ)) := by
        rw [htr]; exact hbd (v : ℝ) v.coe_nonneg y b
      calc |∑ a, NormedSpace.exp (-(u : ℝ) • driftMatrix m M ζ) x a * C a b| *
            |NormedSpace.exp (-(v : ℝ) • (driftMatrix m M ζ)ᵀ) b y|
          ≤ (∑ a, (K₁ * Real.exp (-δ * (u : ℝ))) * |C a b|) *
              (K₁ * Real.exp (-δ * (v : ℝ))) :=
            mul_le_mul hb1 hb2 (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
        _ = ∑ a, (K₁ * Real.exp (-δ * (u : ℝ))) * |C a b| * (K₁ * Real.exp (-δ * (v : ℝ))) :=
            Finset.sum_mul _ _ _
    refine (Finset.sum_le_sum fun b _ ↦ h1 b).trans ?_
    rw [Finset.sum_comm]
    have hsum : (∑ a : Fin N ⊕ Fin N, ∑ b : Fin N ⊕ Fin N,
        (K₁ * Real.exp (-δ * (u : ℝ))) * |C a b| * (K₁ * Real.exp (-δ * (v : ℝ)))) =
        (K₁ ^ 2 * S_C) * Real.exp (-δ * ((u : ℝ) + (v : ℝ))) := by
      have hexp : Real.exp (-δ * (u : ℝ)) * Real.exp (-δ * (v : ℝ)) =
          Real.exp (-δ * ((u : ℝ) + (v : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      calc ∑ a, ∑ b, (K₁ * Real.exp (-δ * (u : ℝ))) * |C a b| * (K₁ * Real.exp (-δ * (v : ℝ)))
          = ∑ a, ∑ b, (K₁ ^ 2 * Real.exp (-δ * (u : ℝ)) * Real.exp (-δ * (v : ℝ))) * |C a b| :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        _ = (K₁ ^ 2 * (Real.exp (-δ * (u : ℝ)) * Real.exp (-δ * (v : ℝ)))) * S_C := by
            simp_rw [← Finset.mul_sum, S_C]; ring
        _ = (K₁ ^ 2 * S_C) * Real.exp (-δ * ((u : ℝ) + (v : ℝ))) := by rw [hexp]; ring
    rw [hsum]
    have hle : K₁ ^ 2 * S_C ≤ K := by dsimp [K]; linarith
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  refine ⟨K, δ, hK_pos, hδ_pos, fun t t' x y ↦ ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩⟩
  · have hm_ne (j : Fin N) := (hm j).ne'
    have hM_ne (j : Fin N) := (hM j).ne'
    have hnn (j : Fin N) : 0 ≤ 2 * m j * ζ j * T j := by
      have := hm j; have := hζ j; have := hT j; positivity
    rw [ouTwoTimeCov_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      ouSameTimeCov_eq_stationaryCov_sub hm_ne hM_ne hnn, Matrix.mul_sub,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show NormedSpace.exp (-((t : ℝ) - (t' : ℝ)) • driftMatrix m M ζ) *
          NormedSpace.exp (-(t' : ℝ) • driftMatrix m M ζ) =
        NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) by
        rw [← exp_neg_sub_smul_cov, sub_add_cancel]]
    have hdiff : (NormedSpace.exp (-((t : ℝ) - (t' : ℝ)) • driftMatrix m M ζ) * C -
        NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) * C *
          NormedSpace.exp (-(t' : ℝ) • (driftMatrix m M ζ)ᵀ)) -
        NormedSpace.exp (-((t : ℝ) - (t' : ℝ)) • driftMatrix m M ζ) * C =
        -(NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) * C *
          NormedSpace.exp (-(t' : ℝ) • (driftMatrix m M ζ)ᵀ)) := sub_sub_cancel_left _ _
    rw [show (NormedSpace.exp (-((t : ℝ) - (t' : ℝ)) • driftMatrix m M ζ) * C -
        NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) * C *
          NormedSpace.exp (-(t' : ℝ) • (driftMatrix m M ζ)ᵀ)) x y -
        (NormedSpace.exp (-((t : ℝ) - (t' : ℝ)) • driftMatrix m M ζ) * C) x y =
      ((NormedSpace.exp (-((t : ℝ) - (t' : ℝ)) • driftMatrix m M ζ) * C -
        NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) * C *
          NormedSpace.exp (-(t' : ℝ) • (driftMatrix m M ζ)ᵀ)) -
        NormedSpace.exp (-((t : ℝ) - (t' : ℝ)) • driftMatrix m M ζ) * C) x y from rfl,
      hdiff, Matrix.neg_apply, abs_neg]
    exact hmain t t' x y
  · have hm_ne (j : Fin N) := (hm j).ne'
    have hM_ne (j : Fin N) := (hM j).ne'
    have hnn (j : Fin N) : 0 ≤ 2 * m j * ζ j * T j := by
      have := hm j; have := hζ j; have := hT j; positivity
    by_cases heq : t' ≤ t
    · have ht_eq : t = t' := le_antisymm hle heq
      subst ht_eq
      simp only [ouTwoTimeCov_self, sub_self, neg_zero, zero_smul, NormedSpace.exp_zero,
        Matrix.mul_one]
      rw [ouSameTimeCov_eq_stationaryCov_sub hm_ne hM_ne hnn]
      have hdiff : (C - NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) * C *
          NormedSpace.exp (-(t : ℝ) • (driftMatrix m M ζ)ᵀ)) x y - C x y =
          -(NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) * C *
            NormedSpace.exp (-(t : ℝ) • (driftMatrix m M ζ)ᵀ)) x y := by
        simp [sub_sub_cancel_left]
      rw [hdiff, abs_neg]
      exact hmain t t x y
    · rw [ouTwoTimeCov_apply, ite_eq_right_iff.mpr fun h ↦ absurd h heq,
        ouSameTimeCov_eq_stationaryCov_sub hm_ne hM_ne hnn, Matrix.sub_mul,
        Matrix.mul_assoc, Matrix.mul_assoc,
        show NormedSpace.exp (-(t : ℝ) • (driftMatrix m M ζ)ᵀ) *
            NormedSpace.exp (-((t' : ℝ) - (t : ℝ)) • (driftMatrix m M ζ)ᵀ) =
          NormedSpace.exp (-(t' : ℝ) • (driftMatrix m M ζ)ᵀ) by
          rw [← exp_neg_sub_smul_cov, add_sub_cancel]]
      have hdiff : (C * NormedSpace.exp (-((t' : ℝ) - (t : ℝ)) • (driftMatrix m M ζ)ᵀ) -
          NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) * (C *
            NormedSpace.exp (-(t' : ℝ) • (driftMatrix m M ζ)ᵀ))) x y -
          (C * NormedSpace.exp (-((t' : ℝ) - (t : ℝ)) • (driftMatrix m M ζ)ᵀ)) x y =
          -(NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) * C *
            NormedSpace.exp (-(t' : ℝ) • (driftMatrix m M ζ)ᵀ)) x y := by
        simp [sub_sub_cancel_left, Matrix.mul_assoc]
      rw [hdiff, abs_neg]
      exact hmain t t' x y

-- Erratum #2 counterexample on Eq. (20) (\label{eq:Cttlinhaapprox}) of arXiv:2309.03328v1.
/-- **Erratum #2 (two-time covariance rate)**: in any underdamped site `j`
(`siteDampingDisc (m j) (M j) (ζ j) < 0`) with `T j > 0`, the paper's claimed
`O(e^{-(t + t') ζ_j})` error bound for `C(t, t') - e^{-(t-t') A} C` in Eq. (20) fails because
at `t = t' = 2 π k / ω_j` the exact discrepancy equals `(T_j / M_j) e^{-ζ_j t} =
(T_j / M_j) e^{-(ζ_j / 2)(t + t')}`. -/
theorem not_ouTwoTimeCov_zeta_rate_underdamped {N : ℕ} {m M ζ T : Fin N → ℝ} (j : Fin N)
    (hm : ∀ l, 0 < m l) (hM : ∀ l, 0 < M l) (hζ : ∀ l, 0 < ζ l) (hT : ∀ l, 0 ≤ T l)
    (hTj : 0 < T j) (hdisc : siteDampingDisc (m j) (M j) (ζ j) < 0) :
    ¬ ∃ K : ℝ, ∀ t t' : ℝ≥0, t' ≤ t →
      |ouTwoTimeCov m M ζ T t t' (Sum.inl j) (Sum.inl j) -
          (NormedSpace.exp (-((t : ℝ) - (t' : ℝ)) • driftMatrix m M ζ) *
            stationaryCov m M T) (Sum.inl j) (Sum.inl j)| ≤
        K * Real.exp (-((t : ℝ) + (t' : ℝ)) * ζ j) := by
  rintro ⟨K, hK⟩
  let ω := Real.sqrt (-siteDampingDisc (m j) (M j) (ζ j))
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hdisc)
  have hm_ne (l : Fin N) := (hm l).ne'
  have hM_ne (l : Fin N) := (hM l).ne'
  have hnn (l : Fin N) : 0 ≤ 2 * m l * ζ l * T l := by
    have := hm l; have := hζ l; have := hT l; positivity
  obtain ⟨k0, hk0⟩ := exists_nat_gt (max K 0 * M j / T j * (1 : ℝ) + 1)
  have hdiag_eval (k : ℕ) :
      let tR : ℝ := 2 * Real.pi * (k : ℝ) / ω
      let t : ℝ≥0 := tR.toNNReal
      |ouTwoTimeCov m M ζ T t t (Sum.inl j) (Sum.inl j) -
          stationaryCov m M T (Sum.inl j) (Sum.inl j)| =
        (T j / M j) * Real.exp (-ζ j * tR) := by
    intro tR t
    have ht_nonneg : 0 ≤ tR := by dsimp [tR]; positivity
    have ht_coe : (t : ℝ) = tR := Real.coe_toNNReal tR ht_nonneg
    rw [ouTwoTimeCov_self, ouSameTimeCov_eq_stationaryCov_sub hm_ne hM_ne hnn,
      Matrix.sub_apply, sub_sub_cancel_left, abs_neg, ht_coe]
    have hE_site := (exp_neg_siteBlockA_underdamped_decay_exact (hm j) (hM j) (hζ j) hdisc).1 k
    dsimp only at hE_site
    have hsum : (NormedSpace.exp (-tR • driftMatrix m M ζ) * stationaryCov m M T *
        NormedSpace.exp (-tR • (driftMatrix m M ζ)ᵀ)) (Sum.inl j) (Sum.inl j) =
        (T j / M j) * Real.exp (-ζ j * tR) := by
      have hL (z : Fin N ⊕ Fin N) :
          NormedSpace.exp (-tR • driftMatrix m M ζ) (Sum.inl j) z =
            if z = Sum.inl j then Real.exp (-(ζ j / 2) * tR) else 0 := by
        split_ifs with hz
        · rcases hz with rfl
          have h00 := exp_neg_driftMatrix_eq_siteBlockA m M ζ tR j 0 0
          simp only [↓reduceIte] at h00
          rw [h00, show tR = 2 * Real.pi * (k : ℝ) / ω from rfl, hE_site]
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
          dsimp only [ω]
        · by_cases hsite : Sum.elim id id (Sum.inl j) = Sum.elim id id z
          · cases z with
            | inl l => exact absurd (by simpa using hsite.symm) hz
            | inr l =>
              have hlj : l = j := by simpa using hsite.symm
              rw [hlj]
              have h01 := exp_neg_driftMatrix_eq_siteBlockA m M ζ tR j 0 1
              simp only [↓reduceIte, one_ne_zero] at h01
              rw [h01, show tR = 2 * Real.pi * (k : ℝ) / ω from rfl, hE_site]
              simp only [Matrix.smul_apply, Matrix.one_apply_ne Fin.zero_ne_one, smul_eq_mul,
                mul_zero]
          · exact exp_neg_driftMatrix_diff_site_eq_zero m M ζ tR hsite
      have hR (z : Fin N ⊕ Fin N) :
          NormedSpace.exp (-tR • (driftMatrix m M ζ)ᵀ) z (Sum.inl j) =
            if z = Sum.inl j then Real.exp (-(ζ j / 2) * tR) else 0 := by
        rw [← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.transpose_apply]
        exact hL z
      rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl j)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl j)]
        · rw [hL (Sum.inl j), hR (Sum.inl j)]
          simp only [↓reduceIte, stationaryCov_apply, Matrix.fromBlocks_apply₁₁,
            Matrix.diagonal_apply_eq]
          rw [mul_right_comm, ← Real.exp_add, mul_comm _ (T j / M j)]
          congr 2; ring
        · intro z _ hz; rw [hL z, ite_eq_right hz, zero_mul]
        · intro hz; exact absurd (Finset.mem_univ _) hz
      · intro z _ hz; rw [hR z, ite_eq_right hz, mul_zero]
      · intro hz; exact absurd (Finset.mem_univ _) hz
    rw [hsum, abs_of_pos (mul_pos (div_pos (hTj) (hM j)) (Real.exp_pos _))]
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (max K 0 * M j / T j * ω / (2 * Real.pi * ζ j))
  let tR : ℝ := 2 * Real.pi * (k : ℝ) / ω
  have htR_nn : 0 ≤ tR := by dsimp [tR]; positivity
  let t : ℝ≥0 := tR.toNNReal
  have ht_coe : (t : ℝ) = tR := Real.coe_toNNReal tR htR_nn
  have hk_bound := hK t t le_rfl
  simp only [sub_self, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, ht_coe]
    at hk_bound
  have hev := hdiag_eval k
  dsimp only at hev
  rw [hev] at hk_bound
  have h1 : Real.exp (ζ j * tR) ≤ K * M j / T j := by
    have hmul := mul_le_mul_of_nonneg_right hk_bound (Real.exp_pos (2 * tR * ζ j)).le
    have hL : (T j / M j) * Real.exp (-ζ j * tR) * Real.exp (2 * tR * ζ j) =
        (T j / M j) * Real.exp (ζ j * tR) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hR : K * Real.exp (-(tR + tR) * ζ j) * Real.exp (2 * tR * ζ j) = K := by
      rw [mul_assoc, ← Real.exp_add, show -(tR + tR) * ζ j + 2 * tR * ζ j = 0 by ring,
        Real.exp_zero, mul_one]
    rw [hL, hR] at hmul
    have hTM : 0 < T j / M j := div_pos hTj (hM j)
    calc Real.exp (ζ j * tR) = ((T j / M j) * Real.exp (ζ j * tR)) / (T j / M j) := by
          rw [mul_div_cancel_left₀ _ hTM.ne']
      _ ≤ K / (T j / M j) := div_le_div_of_nonneg_right hmul hTM.le
      _ = K * M j / T j := div_div_eq_mul_div K (T j) (M j)
  have h2 : K * M j / T j < ζ j * tR := by
    have hK_le : K * M j / T j ≤ max K 0 * M j / T j :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left K 0) (hM j).le) hTj.le
    have h3 : max K 0 * M j / T j < (k : ℝ) * (2 * Real.pi * ζ j) / ω := by
      rw [lt_div_iff₀ hω_pos]
      exact (div_lt_iff₀ (mul_pos (mul_pos (by norm_num) Real.pi_pos) (hζ j))).mp hk_gt
    exact hK_le.trans_lt (h3.trans_eq (by dsimp [tR]; field_simp [hω_pos.ne']))
  linarith [Real.add_one_le_exp (ζ j * tR)]

end OUAsymptoticCovariance

/-! ### 4. Concrete `N = 2` Non-Degenerate OU Witness -/

section OUWitness

/-- Concrete non-degenerate `N = 2` witness on `MultiWienerSpace (Fin 2)` with distinct
underdamped sites (`m = ![1, 2]`, `M = ![2, 5]`, `ζ = ![2, 2]`, `T = ![1, 3]`), verifying
`IsUncoupledOUSolution`, `IsGaussianProcess`, exact two-time covariance, and stationary limit. -/
theorem exists_ou_fin2_witness :
    let m : Fin 2 → ℝ := ![1, 2]
    let M : Fin 2 → ℝ := ![2, 5]
    let ζ : Fin 2 → ℝ := ![2, 2]
    let T : Fin 2 → ℝ := ![1, 3]
    let φ := ouDuhamelProcess m M ζ T (fun k ↦ multiWienerCoord k) 0
    IsUncoupledOUSolution (multiWienerFiltration (Fin 2)) (fun k ↦ multiWienerCoord k)
        (multiWienerMeasure (Fin 2)) isFilteredPreBrownianReal_multiWienerCoord m M ζ T 0 φ ∧
      IsGaussianProcess φ (multiWienerMeasure (Fin 2)) ∧
      (∀ t t' : ℝ≥0,
        vecCrossMoment (multiWienerMeasure (Fin 2)) (φ t) (φ t') = ouTwoTimeCov m M ζ T t t') ∧
      Tendsto (ouSameTimeCov m M ζ T) atTop (𝓝 (stationaryCov m M T)) ∧
      0 < stationaryCov m M T (Sum.inl 0) (Sum.inl 0) ∧
      0 < stationaryCov m M T (Sum.inr 1) (Sum.inr 1) ∧
      siteDampingDisc (m 0) (M 0) (ζ 0) < 0 := by
  intro m M ζ T φ
  have hW_cont : ∀ j (ω : MultiWienerSpace (Fin 2)), Continuous (fun t ↦ multiWienerCoord j t ω) :=
    fun j ω ↦ continuous_multiWienerCoord j ω
  have hB : ∀ j : Fin 2, IsBrownianReal (multiWienerCoord j) (multiWienerMeasure (Fin 2)) :=
    fun j ↦ ⟨(isFilteredPreBrownianReal_multiWienerCoord j).toIsPreBrownianReal,
      .of_forall (continuous_multiWienerCoord j)⟩
  have hind : iIndepFun (fun (j : Fin 2) (ω : MultiWienerSpace (Fin 2)) t ↦ multiWienerCoord j t ω)
      (multiWienerMeasure (Fin 2)) := by
    rw [multiWienerMeasure_def]
    exact iIndepFun_pi fun j ↦ (measurable_pi_iff.mpr fun t ↦
      measurable_gluedWienerProcess t).aemeasurable
  have hm : ∀ j : Fin 2, 0 < m j := fun j ↦ by fin_cases j <;> norm_num [m]
  have hM : ∀ j : Fin 2, 0 < M j := fun j ↦ by fin_cases j <;> norm_num [M]
  have hζ : ∀ j : Fin 2, 0 < ζ j := fun j ↦ by fin_cases j <;> norm_num [ζ]
  have hT : ∀ j : Fin 2, 0 ≤ T j := fun j ↦ by fin_cases j <;> norm_num [T]
  refine ⟨isUncoupledOUSolution_ouDuhamelProcess isFilteredPreBrownianReal_multiWienerCoord hW_cont
      m M ζ T stronglyMeasurable_zero MemLp.zero,
    isGaussianProcess_ouDuhamelProcess m M ζ T hB hind,
    fun t t' ↦ vecCrossMoment_ouDuhamelProcess m M ζ T hB hind t t',
    tendsto_ouSameTimeCov_atTop hm hM hζ hT, ?_, ?_, ?_⟩
  · simp only [stationaryCov_apply, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq,
      M, T, Matrix.cons_val_zero]; norm_num
  · simp only [stationaryCov_apply, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq,
      m, T, Matrix.cons_val_one]; norm_num
  · simp only [siteDampingDisc_apply, m, M, ζ, Matrix.cons_val_zero]; norm_num

end OUWitness

end

end

end Papers.arxiv_2309_03328
