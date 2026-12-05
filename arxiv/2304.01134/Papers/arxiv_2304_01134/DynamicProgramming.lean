module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shutian Liu, Quanyan Zhu, "On the Impact of
   Gaslighting on Partially Observed Stochastic Control", arXiv:2304.01134,
   https://arxiv.org/abs/2304.01134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01134.GaslightingGame

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Backward Dynamic Programming for the DM Control Problem

This module formalizes the backward dynamic programming equation `Z` from Section IV-B of Liu and
Zhu (arXiv:2304.01134), establishes regularity, $L^1$ Lipschitz continuity, and attainment of the
stagewise infimum, and proves that `Z(\rho, 0) \le \mathcal{J}(u)` for every admissible causal
control policy `u`.

## Main declarations

* `Papers.arxiv_2304_01134.dmValueZ`: backward dynamic programming value function
  `Z(\sigma_k, k)` for the risk-sensitive DM problem.
* `Papers.arxiv_2304_01134.dmValueZ_abs_le`: $L^1$ growth bound on `dmValueZ`.
* `Papers.arxiv_2304_01134.dmValueZ_lipschitz`: $L^1$ Lipschitz continuity of `dmValueZ`.
* `Papers.arxiv_2304_01134.dmValueZ_exists_argmin`: attainment of the stagewise infimum in
  `dmValueZ` over compact nonempty `U_k`.
* `Papers.arxiv_2304_01134.dmValueZ_le_infoStateCost`: verification lower bound
  `Z(\rho, 0) \le \mathcal{J}(u)` for every admissible causal control `u`.

## Source correspondence

* Section IV-B in `gaslighting.tex`: equation
  `\eqref{eq:DP eq original}`.

## Formalization Notes

None for this module; the notation in the source writes `U_K` in `\eqref{eq:DP eq original}`
for the stage-`k` control set `U_k`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2304_01134

noncomputable section

/-! ### Separable L¹ measurability, integral bounds, and L¹ continuity helpers -/

private lemma measurable_of_dist_measurable {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : Ω → E} (hdist : ∀ e : E, Measurable (fun ω ↦ dist (f ω) e)) :
    Measurable f := by
  rw [BorelSpace.measurable_eq (α := E)]
  refine measurable_generateFrom fun U hU ↦ ?_
  rcases TopologicalSpace.exists_countable_dense E with ⟨s, hs_count, hs_dense⟩
  let Q₀ : Set (E × ℚ) := {p ∈ s ×ˢ {q : ℚ | 0 < q} | Metric.ball p.1 p.2 ⊆ U}
  have hQ₀_count : Q₀.Countable := (hs_count.prod (Set.to_countable _)).mono fun _ hp ↦ hp.1
  have hU_eq : U = ⋃ p ∈ Q₀, Metric.ball p.1 p.2 := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun _ hp ↦ hp.2)
    rcases Metric.isOpen_iff.mp hU x hx with ⟨r, hr_pos, hr_sub⟩
    rcases exists_rat_btwn (half_pos hr_pos) with ⟨q, hq_pos, hq_lt⟩
    rcases Metric.mem_closure_iff.mp (hs_dense x) q hq_pos with ⟨c, hc_mem, hdist_xc⟩
    refine mem_iUnion₂.mpr ⟨(c, q), ⟨⟨hc_mem, Rat.cast_pos.mp hq_pos⟩, fun y hy ↦ hr_sub ?_⟩, ?_⟩
    · rw [Metric.mem_ball] at hy ⊢
      linarith [dist_triangle y c x, dist_comm c x ▸ hdist_xc]
    · simpa [Metric.mem_ball, dist_comm] using hdist_xc
  rw [hU_eq, preimage_iUnion₂]
  exact MeasurableSet.biUnion hQ₀_count fun p _ ↦ measurableSet_lt (hdist p.1) measurable_const

private lemma measurable_prod_of_continuous_right {Ω E E' : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [Nonempty E] [PseudoMetricSpace E'] [MeasurableSpace E'] [BorelSpace E']
    {F : Ω × E → E'} (hmeas : ∀ e : E, Measurable (fun ω ↦ F (ω, e)))
    (hcont : ∀ ω : Ω, Continuous (fun e ↦ F (ω, e))) :
    Measurable F := by
  classical
  rcases TopologicalSpace.exists_countable_dense E with ⟨s, hs_count, hs_dense⟩
  obtain ⟨q, hq_range⟩ := hs_count.exists_eq_range hs_dense.nonempty
  have hq_dense : ∀ (e : E) (n : ℕ), ∃ j : ℕ, dist e (q j) < 1 / (n + 1 : ℝ) := by
    intro e n
    rcases Metric.mem_closure_iff.mp (hs_dense e) _ (by positivity : (0 : ℝ) < 1 / (n + 1)) with
      ⟨c, hc_mem, hc_dist⟩
    rw [hq_range] at hc_mem
    rcases hc_mem with ⟨j, rfl⟩
    exact ⟨j, hc_dist⟩
  let idx : ℕ → E → ℕ := fun n e ↦ Nat.find (hq_dense e n)
  have hidx_meas : ∀ n j, MeasurableSet {e : E | idx n e = j} := fun n j ↦ by
    have hball : ∀ k : ℕ, MeasurableSet {e : E | dist e (q k) < 1 / (n + 1 : ℝ)} :=
      fun k ↦ measurableSet_lt (continuous_id.dist continuous_const).measurable measurable_const
    have heq : {e : E | idx n e = j} =
        {e : E | dist e (q j) < 1 / (n + 1 : ℝ)} \
          ⋃ k < j, {e : E | dist e (q k) < 1 / (n + 1 : ℝ)} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and,
        idx]
      rw [Nat.find_eq_iff]
    rw [heq]
    exact (hball j).diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hball k)
  let approx : ℕ → Ω × E → E' := fun n p ↦ F (p.1, q (idx n p.2))
  have happrox_meas : ∀ n, Measurable (approx n) := fun n B hB ↦ by
    have hpre : approx n ⁻¹' B =
        ⋃ j : ℕ, ((fun ω ↦ F (ω, q j)) ⁻¹' B) ×ˢ {e : E | idx n e = j} := by
      ext p
      simp only [approx, mem_preimage, mem_iUnion, mem_prod, Set.mem_ofPred_eq]
      exact ⟨fun hp ↦ ⟨idx n p.2, hp, rfl⟩, fun ⟨j, hjB, hj_eq⟩ ↦ by simpa [hj_eq] using hjB⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun j ↦ ((hmeas (q j)) hB).prod (hidx_meas n j)
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  have hdist_lim : Tendsto (fun n ↦ q (idx n p.2)) atTop (𝓝 p.2) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : dist (q (idx n p.2)) p.2 < 1 / (n + 1 : ℝ) := by
      rw [dist_comm]; exact Nat.find_spec (hq_dense p.2 n)
    have h2 : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    linarith
  exact (hcont p.1).tendsto p.2 |>.comp hdist_lim

private lemma toL1_measurable_borel_of_joint {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    {f : Ω → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_joint : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2))
    (hf_int : ∀ ω, Integrable (f ω) volume) :
    @Measurable Ω (EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) mΩ
      (borel (EuclideanSpace ℝ (Fin n) →₁[volume] ℝ)) (fun ω ↦ (hf_int ω).toL1 (f ω)) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  refine @measurable_of_dist_measurable Ω (EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) mΩ _ _
    (borel _) (@BorelSpace.mk _ _ (borel _) rfl) _ fun e ↦ ?_
  have heq : (fun ω ↦ dist ((hf_int ω).toL1 (f ω)) e) =
      fun ω ↦ ∫ z, |f ω z - (e : EuclideanSpace ℝ (Fin n) → ℝ) z| := by
    ext ω
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hf_int ω).toL1 (f ω)) e, (hf_int ω).coeFn_toL1]
      with z hz1 hz2
    rw [hz1, Pi.sub_apply, hz2, Real.norm_eq_abs]
  rw [heq]
  exact (continuous_abs.measurable.comp
    (hf_joint.sub ((L1.measurable_coeFn e).comp measurable_snd))).stronglyMeasurable
    |>.integral_prod_right'.measurable

private lemma measurable_comp_toL1_of_continuous {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {f : Ω → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_joint : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2))
    (hf_int : ∀ ω, Integrable (f ω) volume)
    {Φ : (EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) → ℝ} (hΦ : Continuous Φ) :
    Measurable (fun ω ↦ Φ ((hf_int ω).toL1 (f ω))) :=
  (hΦ.borel_measurable.mono le_rfl (le_of_eq BorelSpace.measurable_eq)).comp
    (toL1_measurable_borel_of_joint hf_joint hf_int)

private lemma abs_sInf_sub_sInf_le {α : Type*} {S : Set α} {f g : α → ℝ} {C : ℝ}
    (hS : S.Nonempty) (hf_bdd : BddBelow (f '' S)) (hg_bdd : BddBelow (g '' S))
    (hdiff : ∀ a ∈ S, |f a - g a| ≤ C) :
    |sInf (f '' S) - sInf (g '' S)| ≤ C := by
  have h1 : sInf (f '' S) ≤ sInf (g '' S) + C := by
    have hle : sInf (f '' S) - C ≤ sInf (g '' S) := le_csInf (hS.image g) fun _ ⟨a, ha, h⟩ ↦ by
      subst h; linarith [csInf_le hf_bdd (mem_image_of_mem f ha),
        (abs_sub_le_iff.mp (hdiff a ha)).1]
    linarith
  have h2 : sInf (g '' S) ≤ sInf (f '' S) + C := by
    have hle : sInf (g '' S) - C ≤ sInf (f '' S) := le_csInf (hS.image f) fun _ ⟨a, ha, h⟩ ↦ by
      subst h; linarith [csInf_le hg_bdd (mem_image_of_mem g ha),
        (abs_sub_le_iff.mp (hdiff a ha)).2]
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma integrable_prod_shift_phi_mul {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f volume) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ sys.φ (p.1 - sys.h p.2) * |f p.2|)
      (volume.prod volume) ∧
      ∫ y : ℝ, ∫ ξ : EuclideanSpace ℝ (Fin n), sys.φ (y - sys.h ξ) * |f ξ| = ∫ ξ, |f ξ| := by
  have hm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      sys.φ (p.1 - sys.h p.2) * |f p.2|) :=
    (hsys.2.2.2.1.measurable.comp
      (measurable_fst.sub (hsys.2.2.2.2.2.2.1.comp measurable_snd))).mul
      ((continuous_abs.measurable.comp hf_meas).comp measurable_snd)
  have hlt : ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin n),
      ‖sys.φ (p.1 - sys.h p.2) * |f p.2|‖ₑ ∂(volume.prod volume) < ⊤ := by
    rw [lintegral_prod _ hm.eNorm.aemeasurable, lintegral_lintegral_swap hm.eNorm.aemeasurable]
    have hinner : ∀ ξ, ∫⁻ y : ℝ, ‖sys.φ (y - sys.h ξ) * |f ξ|‖ₑ ∂volume =
        ENNReal.ofReal |f ξ| := fun ξ ↦ by
      have hm_y : Measurable (fun y : ℝ ↦ ENNReal.ofReal (sys.φ (y - sys.h ξ))) :=
        (hsys.2.2.2.1.measurable.comp (measurable_id.sub_const _)).ennreal_ofReal
      have hfac : (fun y : ℝ ↦ ‖sys.φ (y - sys.h ξ) * |f ξ|‖ₑ) =
          fun y ↦ ENNReal.ofReal (sys.φ (y - sys.h ξ)) * ENNReal.ofReal |f ξ| := by
        ext y; rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hsys.2.2.2.1.nonneg _),
          abs_abs, ENNReal.ofReal_mul (hsys.2.2.2.1.nonneg _)]
      rw [hfac, lintegral_mul_const (ENNReal.ofReal |f ξ|) hm_y]
      have hsh : ∫⁻ y : ℝ, ENNReal.ofReal (sys.φ (y - sys.h ξ)) ∂volume = 1 := by
        have hs : ∫⁻ y : ℝ, ENNReal.ofReal (sys.φ (y - sys.h ξ)) ∂volume =
            ∫⁻ v : ℝ, ENNReal.ofReal (sys.φ v) ∂volume := by
          simpa [sub_eq_add_neg] using
            lintegral_add_right_eq_self (fun v ↦ ENNReal.ofReal (sys.φ v)) (-sys.h ξ)
        rw [hs, ← ofReal_integral_eq_lintegral_ofReal hsys.2.2.2.1.integrable
          (ae_of_all _ hsys.2.2.2.1.nonneg), hsys.2.2.2.1.integral_eq_one, ENNReal.ofReal_one]
      rw [hsh, one_mul]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hint : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      sys.φ (p.1 - sys.h p.2) * |f p.2|) (volume.prod volume) :=
    ⟨hm.aestronglyMeasurable, by rwa [hasFiniteIntegral_iff_eNorm]⟩
  refine ⟨hint, ?_⟩
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only; rw [integral_mul_const]
  have hsh : ∫ y : ℝ, sys.φ (y - sys.h ξ) = 1 := by
    simpa [sub_eq_add_neg] using
      (integral_add_right_eq_self sys.φ (-sys.h ξ)).trans hsys.2.2.2.1.integral_eq_one
  rw [hsh, one_mul]

private lemma gaslightUpdate_infoStateDist_mono_mul {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (φo : ℝ → ℝ) (hφo_nn : ∀ v, 0 ≤ φo v)
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ₁_meas : Measurable σ₁) (hσ₁_int : Integrable σ₁ volume)
    (hσ₂_meas : Measurable σ₂) (hσ₂_int : Integrable σ₂ volume) :
    φo y * infoStateDist (gaslightUpdate sys φo u y σ₁) (gaslightUpdate sys φo u y σ₂) ≤
      ∫ ξ, l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ| := by
  by_cases hy : φo y = 0
  · have hzero : ∀ σ, gaslightUpdate sys φo u y σ = 0 := fun σ ↦ by
      ext z; rw [gaslightUpdate_eq_div_kernel, hy, inv_zero, zero_mul, Pi.zero_apply]
    have hnn_rhs : 0 ≤ ∫ ξ, l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ| :=
      integral_nonneg fun ξ ↦ mul_nonneg (mul_nonneg (le_trans (Real.exp_pos _).le (hl 0 0))
        (hsys.2.2.2.1.nonneg _)) (abs_nonneg _)
    simpa [hy, hzero, infoStateDist_def] using hnn_rhs
  · have hφo_pos : 0 < φo y := lt_of_le_of_ne (hφo_nn y) (Ne.symm hy)
    have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
    have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
    have hm_joint : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        infoStateKernel sys u y p.1 p.2 * |σ₁ p.2 - σ₂ p.2|) := by
      simp only [infoStateKernel_def]
      exact (((hsys.2.2.1.measurable.comp (measurable_fst.sub (hsys.2.2.2.2.2.1.comp
        (measurable_snd.prodMk measurable_const)))).mul ((measurable_const.mul
        (hsys.2.2.2.2.2.2.2.1.comp (measurable_snd.prodMk measurable_const))).exp)).mul
        (hsys.2.2.2.1.measurable.comp (measurable_const.sub
          (hsys.2.2.2.2.2.2.1.comp measurable_snd)))).mul
        ((continuous_abs.measurable.comp (hσ₁_meas.sub hσ₂_meas)).comp measurable_snd)
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        infoStateKernel sys u y p.1 p.2 * |σ₁ p.2 - σ₂ p.2|) (volume.prod volume) := by
      refine ⟨hm_joint.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm_joint.eNorm.aemeasurable,
        lintegral_lintegral_swap hm_joint.eNorm.aemeasurable]
      have hinner : ∀ ξ, ∫⁻ z, ‖infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ|‖ₑ ∂volume =
          ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ|) := fun ξ ↦ by
        have hmψ : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
            ENNReal.ofReal (sys.ψ (z - sys.b ξ u))) :=
          (hsys.2.2.1.measurable.comp (measurable_id.sub_const _)).ennreal_ofReal
        have hfac : (fun z ↦ ‖infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ|‖ₑ) =
            fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) *
              ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ|) := by
          ext z
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg
            (infoStateKernel_nonneg sys hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg u y z ξ)
            (abs_nonneg _))]
          simp only [infoStateKernel_def, infoStateKernelMarginal_def]
          rw [← ENNReal.ofReal_mul (hsys.2.2.1.nonneg _)]; congr 1; ring
        rw [hfac, lintegral_mul_const (ENNReal.ofReal (infoStateKernelMarginal sys u y ξ *
          |σ₁ ξ - σ₂ ξ|)) hmψ]
        have hψ1 : ∫⁻ z, ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) ∂volume = 1 := by
          have hsh : ∫⁻ z, ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) ∂volume =
              ∫⁻ w, ENNReal.ofReal (sys.ψ w) ∂volume := by
            simpa [sub_eq_add_neg] using
              lintegral_add_right_eq_self (fun w ↦ ENNReal.ofReal (sys.ψ w)) (-sys.b ξ u)
          rw [hsh, ← ofReal_integral_eq_lintegral_ofReal hsys.2.2.1.integrable
            (ae_of_all _ hsys.2.2.1.nonneg), hsys.2.2.1.integral_eq_one, ENNReal.ofReal_one]
        rw [hψ1, one_mul]
      simp_rw [hinner]
      have hle : ∀ ξ, ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ|) ≤
          ENNReal.ofReal (φHat * l) * ENNReal.ofReal |σ₁ ξ - σ₂ ξ| := fun ξ ↦ by
        rw [← ENNReal.ofReal_mul (mul_nonneg hφHat_nn hl_nn)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        rw [infoStateKernelMarginal_def, mul_comm φHat l]
        exact mul_le_mul (hl ξ u) (hφHat _) (hsys.2.2.2.1.nonneg _) hl_nn
      calc
        ∫⁻ ξ, ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ|) ∂volume
          ≤ ∫⁻ ξ, ENNReal.ofReal (φHat * l) * ENNReal.ofReal |σ₁ ξ - σ₂ ξ| ∂volume :=
            lintegral_mono hle
        _ = ENNReal.ofReal (φHat * l) * ∫⁻ ξ, ENNReal.ofReal |σ₁ ξ - σ₂ ξ| ∂volume :=
            lintegral_const_mul _
              (continuous_abs.measurable.comp (hσ₁_meas.sub hσ₂_meas)).ennreal_ofReal
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
            have h0 := ofReal_integral_eq_lintegral_ofReal (hσ₁_int.sub hσ₂_int).abs
              (ae_of_all _ fun _ ↦ abs_nonneg _)
            simp only [Pi.sub_apply] at h0
            rw [← h0]; exact ENNReal.ofReal_lt_top)
    have hae₁ := gaslightUpdate_ae_integrable sys hsys hφo_nn hφHat hl u y hσ₁_meas hσ₁_int
    have hae₂ := gaslightUpdate_ae_integrable sys hsys hφo_nn hφHat hl u y hσ₂_meas hσ₂_int
    have hk₁ : ∀ᵐ z ∂volume, Integrable (fun ξ ↦ infoStateKernel sys u y z ξ * σ₁ ξ) volume := by
      filter_upwards [hae₁] with z hz
      convert hz.const_mul (φo y) using 1
      ext ξ
      simp only [infoStateKernel_def, gaslightLikelihoodRatio_def, div_eq_inv_mul]
      field_simp
    have hk₂ : ∀ᵐ z ∂volume, Integrable (fun ξ ↦ infoStateKernel sys u y z ξ * σ₂ ξ) volume := by
      filter_upwards [hae₂] with z hz
      convert hz.const_mul (φo y) using 1
      ext ξ
      simp only [infoStateKernel_def, gaslightLikelihoodRatio_def, div_eq_inv_mul]
      field_simp
    have hpoint : ∀ᵐ z ∂volume,
        |gaslightUpdate sys φo u y σ₁ z - gaslightUpdate sys φo u y σ₂ z| ≤
          (φo y)⁻¹ * ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ| := by
      filter_upwards [hk₁, hk₂] with z hz₁ hz₂
      rw [gaslightUpdate_eq_div_kernel, gaslightUpdate_eq_div_kernel, ← mul_sub,
        ← integral_sub hz₁ hz₂, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hφo_nn y))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hφo_nn y))
      calc
        |∫ ξ, (infoStateKernel sys u y z ξ * σ₁ ξ - infoStateKernel sys u y z ξ * σ₂ ξ)|
          = |∫ ξ, infoStateKernel sys u y z ξ * (σ₁ ξ - σ₂ ξ)| := by
            congr 1; exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
        _ ≤ ∫ ξ, |infoStateKernel sys u y z ξ * (σ₁ ξ - σ₂ ξ)| := abs_integral_le_integral_abs
        _ = ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ| :=
            integral_congr_ae (ae_of_all _ fun ξ ↦ by
              dsimp only; rw [abs_mul, abs_of_nonneg
                (infoStateKernel_nonneg sys hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg u y z ξ)])
    have hu₁ := (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y hσ₁_meas hσ₁_int).1
    have hu₂ := (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y hσ₂_meas hσ₂_int).1
    have hswap : (∫ z, ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ|) =
        ∫ ξ, infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ| := by
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only; rw [integral_mul_const, integral_infoStateKernel sys hsys.2.2.1]
    have hint_marg : Integrable (fun ξ ↦ infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ|)
        volume := by
      have hm_m : Measurable (fun ξ ↦ infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ|) :=
        (((measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
          (measurable_id.prodMk measurable_const))).exp).mul
          (hsys.2.2.2.1.measurable.comp (measurable_const.sub hsys.2.2.2.2.2.2.1))).mul
          (continuous_abs.measurable.comp (hσ₁_meas.sub hσ₂_meas))
      refine ((hσ₁_int.sub hσ₂_int).abs.const_mul (φHat * l)).mono' hm_m.aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, infoStateKernelMarginal_def,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hsys.2.2.2.1.nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (mul_comm φHat l ▸ mul_le_mul (hl ξ u) (hφHat _) (hsys.2.2.2.1.nonneg _) hl_nn)
        (abs_nonneg _)
    have hint_ub : Integrable (fun ξ ↦ l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ|) volume := by
      have hm_u : Measurable (fun ξ ↦ l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ|) :=
        (measurable_const.mul (hsys.2.2.2.1.measurable.comp
          (measurable_const.sub hsys.2.2.2.2.2.2.1))).mul
          (continuous_abs.measurable.comp (hσ₁_meas.sub hσ₂_meas))
      refine ((hσ₁_int.sub hσ₂_int).abs.const_mul (l * φHat)).mono' hm_u.aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs,
        abs_of_nonneg (mul_nonneg hl_nn (hsys.2.2.2.1.nonneg _))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hφHat _) hl_nn) (abs_nonneg _)
    have hint_rhs : Integrable (fun z ↦ (φo y)⁻¹ *
        ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ|) volume :=
      (hprod_int.integral_prod_left : Integrable (fun z ↦
        ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ|) volume).const_mul (φo y)⁻¹
    have hdist_le : infoStateDist (gaslightUpdate sys φo u y σ₁) (gaslightUpdate sys φo u y σ₂) ≤
        (φo y)⁻¹ * ∫ ξ, l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ| := calc
      infoStateDist (gaslightUpdate sys φo u y σ₁) (gaslightUpdate sys φo u y σ₂)
        ≤ ∫ z, (φo y)⁻¹ * ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ| :=
          integral_mono_ae (hu₁.sub hu₂).abs hint_rhs hpoint
      _ = (φo y)⁻¹ * ∫ z, ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ| :=
          integral_const_mul _ _
      _ = (φo y)⁻¹ * ∫ ξ, infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ| := by rw [hswap]
      _ ≤ (φo y)⁻¹ * ∫ ξ, l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ| :=
          mul_le_mul_of_nonneg_left (integral_mono hint_marg hint_ub fun ξ ↦
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hl ξ u)
              (hsys.2.2.2.1.nonneg _)) (abs_nonneg _)) (inv_nonneg.mpr (hφo_nn y))
    calc
      φo y * infoStateDist (gaslightUpdate sys φo u y σ₁) (gaslightUpdate sys φo u y σ₂)
        ≤ φo y * ((φo y)⁻¹ * ∫ ξ, l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ|) :=
          mul_le_mul_of_nonneg_left hdist_le hφo_pos.le
      _ = ∫ ξ, l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ| := by
          rw [← mul_assoc, mul_inv_cancel₀ hy, one_mul]

private lemma integrable_phi_mul_of_bound {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φo g : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    (hg_nn : ∀ v, 0 ≤ g v) (hg_int : Integrable g volume)
    {C φHat l M : ℝ} (hC_nn : 0 ≤ C) (hM_nn : 0 ≤ M)
    (h_maj : ∀ y, sys.φ y * (φo y)⁻¹ ≤ g y + C)
    (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ₁_meas : Measurable σ₁) (hσ₁_int : Integrable σ₁ volume)
    (hσ₂_meas : Measurable σ₂) (hσ₂_int : Integrable σ₂ volume)
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bd : ∀ y, |f y| ≤ M * infoStateDist (gaslightUpdate sys φo u y σ₁)
      (gaslightUpdate sys φo u y σ₂)) :
    Integrable (fun y ↦ sys.φ y * f y) volume ∧
      |∫ y, sys.φ y * f y| ≤ M * (φHat * (∫ y, g y) + C) * l * infoStateDist σ₁ σ₂ := by
  have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
  have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
  have hprod := integrable_prod_shift_phi_mul sys hsys (hσ₁_meas.sub hσ₂_meas) (hσ₁_int.sub hσ₂_int)
  let S : ℝ → ℝ := fun y ↦ ∫ ξ, sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ|
  have hS_int : Integrable S volume := hprod.1.integral_prod_left
  have hS_bd : ∀ y, S y ≤ φHat * infoStateDist σ₁ σ₂ := fun y ↦ by
    have h1 : Integrable (fun ξ ↦ sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ|) volume :=
      ((hσ₁_int.sub hσ₂_int).abs.const_mul φHat).mono ((hsys.2.2.2.1.measurable.comp
        (measurable_const.sub hsys.2.2.2.2.2.2.1)).mul
        (continuous_abs.measurable.comp (hσ₁_meas.sub hσ₂_meas))).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsys.2.2.2.1.nonneg _), abs_abs]
          simpa [Real.norm_of_nonneg (mul_nonneg hφHat_nn (abs_nonneg _)), Pi.sub_apply] using
            mul_le_mul_of_nonneg_right (hφHat _) (abs_nonneg (σ₁ ξ - σ₂ ξ)))
    calc
      S y ≤ ∫ ξ, φHat * |σ₁ ξ - σ₂ ξ| :=
          integral_mono h1 ((hσ₁_int.sub hσ₂_int).abs.const_mul φHat) fun ξ ↦
            mul_le_mul_of_nonneg_right (hφHat _) (abs_nonneg _)
      _ = φHat * infoStateDist σ₁ σ₂ := by rw [integral_const_mul, infoStateDist_def]
  let maj : ℝ → ℝ := fun y ↦ M * l * (g y * (φHat * infoStateDist σ₁ σ₂) + C * S y)
  have hmaj_int : Integrable maj volume :=
    ((hg_int.mul_const _).add (hS_int.const_mul C)).const_mul (M * l)
  have hpoint : ∀ y, |sys.φ y * f y| ≤ maj y := fun y ↦ by
    have hker := gaslightUpdate_infoStateDist_mono_mul sys hsys φo hφo_nn hφHat hl u y
      hσ₁_meas hσ₁_int hσ₂_meas hσ₂_int
    have hS_eq : ∫ ξ, l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ| = l * S y := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
    rw [hS_eq] at hker
    have hS_nn : 0 ≤ S y :=
      integral_nonneg fun ξ ↦ mul_nonneg (hsys.2.2.2.1.nonneg _) (abs_nonneg _)
    have hφ_div : sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ₁)
          (gaslightUpdate sys φo u y σ₂) ≤ (g y + C) * (l * S y) := by
      by_cases hy : φo y = 0
      · have hzero : ∀ σ, gaslightUpdate sys φo u y σ = 0 := fun σ ↦ by
          ext z; rw [gaslightUpdate_eq_div_kernel, hy, inv_zero, zero_mul, Pi.zero_apply]
        simp only [hzero, infoStateDist_self, mul_zero]
        exact mul_nonneg (add_nonneg (hg_nn y) hC_nn) (mul_nonneg hl_nn hS_nn)
      · have hφo_pos : 0 < φo y := lt_of_le_of_ne (hφo_nn y) (Ne.symm hy)
        have hdist_le : infoStateDist (gaslightUpdate sys φo u y σ₁)
            (gaslightUpdate sys φo u y σ₂) ≤ (φo y)⁻¹ * (l * S y) := by
          simpa [mul_assoc] using
            (mul_le_mul_of_nonneg_left hker (inv_nonneg.mpr hφo_pos.le)).trans_eq' (by
              rw [← mul_assoc, inv_mul_cancel₀ hy, one_mul])
        calc
          sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ₁) (gaslightUpdate sys φo u y σ₂)
            ≤ sys.φ y * ((φo y)⁻¹ * (l * S y)) :=
              mul_le_mul_of_nonneg_left hdist_le (hsys.2.2.2.1.nonneg y)
          _ = (sys.φ y * (φo y)⁻¹) * (l * S y) := by ring
          _ ≤ (g y + C) * (l * S y) :=
              mul_le_mul_of_nonneg_right (h_maj y) (mul_nonneg hl_nn hS_nn)
    rw [abs_mul, abs_of_nonneg (hsys.2.2.2.1.nonneg y)]
    calc
      sys.φ y * |f y| ≤ sys.φ y * (M * infoStateDist (gaslightUpdate sys φo u y σ₁)
          (gaslightUpdate sys φo u y σ₂)) :=
          mul_le_mul_of_nonneg_left (hf_bd y) (hsys.2.2.2.1.nonneg y)
      _ = M * (sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ₁)
          (gaslightUpdate sys φo u y σ₂)) := by ring
      _ ≤ M * ((g y + C) * (l * S y)) := mul_le_mul_of_nonneg_left hφ_div hM_nn
      _ = M * l * (g y * S y + C * S y) := by ring
      _ ≤ maj y := mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hS_bd y) (hg_nn y)) le_rfl) (mul_nonneg hM_nn hl_nn)
  have hint : Integrable (fun y ↦ sys.φ y * f y) volume :=
    hmaj_int.mono (hsys.2.2.2.1.measurable.mul hf_meas).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        have hmaj_nn : 0 ≤ maj y := mul_nonneg (mul_nonneg hM_nn hl_nn) (add_nonneg
          (mul_nonneg (hg_nn y) (mul_nonneg hφHat_nn (infoStateDist_nonneg σ₁ σ₂)))
          (mul_nonneg hC_nn (integral_nonneg fun _ ↦ mul_nonneg (hsys.2.2.2.1.nonneg _)
            (abs_nonneg _))))
        simpa [Real.norm_eq_abs, abs_of_nonneg hmaj_nn] using hpoint y)
  refine ⟨hint, ?_⟩
  calc
    |∫ y, sys.φ y * f y| ≤ ∫ y, |sys.φ y * f y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, maj y := integral_mono hint.abs hmaj_int hpoint
    _ = M * l * ((∫ y, g y) * (φHat * infoStateDist σ₁ σ₂) + C * ∫ y, S y) := by
        simp only [maj]
        rw [integral_const_mul, integral_add (hg_int.mul_const _) (hS_int.const_mul _),
          integral_mul_const, integral_const_mul]
    _ = M * (φHat * (∫ y, g y) + C) * l * infoStateDist σ₁ σ₂ := by
        rw [show ∫ y, S y = infoStateDist σ₁ σ₂ from hprod.2]; ring

private lemma measurable_uncurry_gaslightUpdate {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φo : ℝ → ℝ} (hφo_meas : Measurable φo)
    (u : EuclideanSpace ℝ (Fin m)) {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ : Measurable σ) :
    Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) ↦
      gaslightUpdate sys φo u p.1 σ p.2) := by
  have hj : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
      sys.ψ (q.1.2 - sys.b q.2 u) * Real.exp (sys.μ * sys.L q.2 u) *
        gaslightLikelihoodRatio sys.φ sys.h φo q.2 q.1.1 * σ q.2) := by
    have hψm : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
        sys.ψ (q.1.2 - sys.b q.2 u)) :=
      hsys.2.2.1.measurable.comp ((measurable_snd.comp measurable_fst).sub
        (hsys.2.2.2.2.2.1.comp (measurable_snd.prodMk measurable_const)))
    have hLm : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
        Real.exp (sys.μ * sys.L q.2 u)) :=
      (measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
        (measurable_snd.prodMk measurable_const))).exp
    have hlr : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
        gaslightLikelihoodRatio sys.φ sys.h φo q.2 q.1.1) :=
      (hsys.2.2.2.1.measurable.comp ((measurable_fst.comp measurable_fst).sub
        (hsys.2.2.2.2.2.2.1.comp measurable_snd))).div
        (hφo_meas.comp (measurable_fst.comp measurable_fst))
    exact ((hψm.mul hLm).mul hlr).mul (hσ.comp measurable_snd)
  exact hj.stronglyMeasurable.integral_prod_right'.measurable

private lemma l1Dist_gaslightUpdate_tendsto {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (hb_cont : ∀ ξ, Continuous (sys.b ξ)) (hL_cont : ∀ ξ, Continuous (sys.L ξ))
    (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_meas : Measurable σ)
    (hσ_int : Integrable σ volume) (u₀ : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun u ↦
      (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y hσ_meas hσ_int).1.toL1
        (gaslightUpdate sys φo u y σ))
      (𝓝 u₀)
      (𝓝 ((gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u₀ y hσ_meas hσ_int).1.toL1
        (gaslightUpdate sys φo u₀ y σ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ψL1 : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ := hsys.2.2.1.integrable.toL1 sys.ψ
  have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
  have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
  let M : ℝ := 2 * l * ((φo y)⁻¹ * φHat)
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (by positivity) hl_nn)
    (mul_nonneg (inv_nonneg.mpr (hφo_nn y)) hφHat_nn)
  let Δ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u z ξ ↦ |sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) -
      sys.ψ (z - sys.b ξ u₀) * Real.exp (sys.μ * sys.L ξ u₀)|
  let F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ := fun u ξ ↦
    (∫ z, Δ u z ξ) * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|
  have hΔ_meas : ∀ u, Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Δ u p.1 p.2) := fun u ↦ by
    have h1 : ∀ u', Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        sys.ψ (p.1 - sys.b p.2 u') * Real.exp (sys.μ * sys.L p.2 u')) := fun u' ↦
      (hsys.2.2.1.measurable.comp (measurable_fst.sub
        (hsys.2.2.2.2.2.1.comp (measurable_snd.prodMk measurable_const)))).mul
        ((measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
          (measurable_snd.prodMk measurable_const))).exp)
    exact continuous_abs.measurable.comp ((h1 u).sub (h1 u₀))
  have hF_tendsto : ∀ ξ, Tendsto (fun u ↦ F u ξ) (𝓝 u₀) (𝓝 0) := fun ξ ↦ by
    let g : EuclideanSpace ℝ (Fin m) → C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
      fun u ↦ ContinuousMap.id _ - ContinuousMap.const _ (sys.b ξ u)
    have hmp : ∀ u, MeasurePreserving (g u) volume volume := fun u ↦ by
      convert measurePreserving_add_right volume (-sys.b ξ u) using 1
      ext z; simp [g, sub_eq_add_neg]
    have hcomp_t : Tendsto (fun u ↦
        Real.exp (sys.μ * sys.L ξ u) • Lp.compMeasurePreserving (g u) (hmp u) ψL1) (𝓝 u₀)
        (𝓝 (Real.exp (sys.μ * sys.L ξ u₀) • Lp.compMeasurePreserving (g u₀) (hmp u₀) ψL1)) :=
      ((Real.continuous_exp.comp (continuous_const.mul (hL_cont ξ))).tendsto u₀).smul
        (Tendsto.compMeasurePreservingLp tendsto_const_nhds
          ((continuous_const.sub (ContinuousMap.continuous_const'.comp (hb_cont ξ))).tendsto u₀)
          hmp (hmp u₀) ENNReal.one_ne_top)
    have hnorm_t : Tendsto (fun u ↦
        ‖Real.exp (sys.μ * sys.L ξ u) • Lp.compMeasurePreserving (g u) (hmp u) ψL1 -
          Real.exp (sys.μ * sys.L ξ u₀) • Lp.compMeasurePreserving (g u₀) (hmp u₀) ψL1‖)
        (𝓝 u₀) (𝓝 0) := by
      convert (hcomp_t.sub tendsto_const_nhds).norm using 1; simp
    have hnorm_eq : ∀ u,
        ‖Real.exp (sys.μ * sys.L ξ u) • Lp.compMeasurePreserving (g u) (hmp u) ψL1 -
          Real.exp (sys.μ * sys.L ξ u₀) • Lp.compMeasurePreserving (g u₀) (hmp u₀) ψL1‖ =
        ∫ z, Δ u z ξ := fun u ↦ by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      have hψ_ae : ∀ u', (Lp.compMeasurePreserving (g u') (hmp u') ψL1 :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] fun z ↦ sys.ψ (z - sys.b ξ u') := fun u' ↦
        (Lp.coeFn_compMeasurePreserving ψL1 (hmp u')).trans
          ((hmp u').quasiMeasurePreserving.ae_eq_comp (Integrable.coeFn_toL1 hsys.2.2.1.integrable))
      filter_upwards
        [Lp.coeFn_sub
          (Real.exp (sys.μ * sys.L ξ u) • Lp.compMeasurePreserving (g u) (hmp u) ψL1)
          (Real.exp (sys.μ * sys.L ξ u₀) • Lp.compMeasurePreserving (g u₀) (hmp u₀) ψL1),
        Lp.coeFn_smul (Real.exp (sys.μ * sys.L ξ u))
          (Lp.compMeasurePreserving (g u) (hmp u) ψL1),
        Lp.coeFn_smul (Real.exp (sys.μ * sys.L ξ u₀))
          (Lp.compMeasurePreserving (g u₀) (hmp u₀) ψL1),
        hψ_ae u, hψ_ae u₀] with z hsub hs1 hs2 hc1 hc2
      rw [hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hc1, hc2, Real.norm_eq_abs, mul_comm (Real.exp _), mul_comm (Real.exp _)]
    have hmul_t : Tendsto (fun u ↦ F u ξ) (𝓝 u₀)
        (𝓝 (0 * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|)) := by
      simp only [F, ← hnorm_eq]; exact (hnorm_t.mul tendsto_const_nhds).mul tendsto_const_nhds
    simpa using hmul_t
  have hF_meas : ∀ u, AEStronglyMeasurable (F u) volume := fun u ↦
    (((hΔ_meas u).comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable
      |>.integral_prod_right'.measurable.mul ((hsys.2.2.2.1.measurable.comp
        (measurable_const.sub hsys.2.2.2.2.2.2.1)).div_const (φo y))).mul
      (continuous_abs.measurable.comp hσ_meas) |>.aestronglyMeasurable
  have hF_bound : ∀ u ξ, ‖F u ξ‖ ≤ M * |σ ξ| := fun u ξ ↦ by
    have hF_nn : 0 ≤ F u ξ := mul_nonneg (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y)) (abs_nonneg _)
    rw [Real.norm_of_nonneg hF_nn]
    have h1 : ∀ u', Integrable (fun z ↦ sys.ψ (z - sys.b ξ u') * Real.exp (sys.μ * sys.L ξ u'))
        volume := fun u' ↦ by
      simpa [sub_eq_add_neg] using (hsys.2.2.1.integrable.comp_add_right (-sys.b ξ u')).mul_const _
    have htri : ∫ z, Δ u z ξ ≤ 2 * l := calc
      ∫ z, Δ u z ξ ≤ ∫ z, (|sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u)| +
          |sys.ψ (z - sys.b ξ u₀) * Real.exp (sys.μ * sys.L ξ u₀)|) :=
          integral_mono ((h1 u).sub (h1 u₀)).abs ((h1 u).abs.add (h1 u₀).abs) fun _ ↦ abs_sub _ _
      _ = Real.exp (sys.μ * sys.L ξ u) + Real.exp (sys.μ * sys.L ξ u₀) := by
          have hint_pos : ∀ u', ∫ z, |sys.ψ (z - sys.b ξ u') * Real.exp (sys.μ * sys.L ξ u')| =
              Real.exp (sys.μ * sys.L ξ u') := fun u' ↦ by
            have hsh : ∫ z, sys.ψ (z - sys.b ξ u') = 1 := by
              simpa [sub_eq_add_neg] using
                (integral_add_right_eq_self sys.ψ (-sys.b ξ u')).trans hsys.2.2.1.integral_eq_one
            rw [show (fun z ↦ |sys.ψ (z - sys.b ξ u') * Real.exp (sys.μ * sys.L ξ u')|) =
              fun z ↦ sys.ψ (z - sys.b ξ u') * Real.exp (sys.μ * sys.L ξ u') from
              funext fun z ↦ abs_of_nonneg (mul_nonneg (hsys.2.2.1.nonneg _) (Real.exp_pos _).le)]
            rw [integral_mul_const, hsh, one_mul]
          rw [integral_add (h1 u).abs (h1 u₀).abs, hint_pos u, hint_pos u₀]
      _ ≤ l + l := add_le_add (hl ξ u) (hl ξ u₀)
      _ = 2 * l := by ring
    have hlr_le : gaslightLikelihoodRatio sys.φ sys.h φo ξ y ≤ (φo y)⁻¹ * φHat := by
      rw [gaslightLikelihoodRatio_def, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hφHat _) (inv_nonneg.mpr (hφo_nn y))
    simpa [F, M] using mul_le_mul_of_nonneg_right (mul_le_mul htri hlr_le
      (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y) (by positivity))
      (abs_nonneg _)
  have hint_bound : Integrable (fun ξ ↦ M * |σ ξ|) volume := hσ_int.abs.const_mul M
  have hint_F : Tendsto (fun u ↦ ∫ ξ, F u ξ) (𝓝 u₀) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ M * |σ ξ|)
      (Eventually.of_forall hF_meas)
      (Eventually.of_forall fun u ↦ Eventually.of_forall (hF_bound u))
      hint_bound (Eventually.of_forall hF_tendsto)
  have hlt := (Metric.tendsto_nhds.mp hint_F) ε hε
  filter_upwards [hlt] with u hu
  have hdist_le : dist
      ((gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y hσ_meas hσ_int).1.toL1
        (gaslightUpdate sys φo u y σ))
      ((gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u₀ y hσ_meas hσ_int).1.toL1
        (gaslightUpdate sys φo u₀ y σ)) ≤ ∫ ξ, F u ξ := by
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Δ u p.1 p.2 * gaslightLikelihoodRatio sys.φ sys.h φo p.2 y * |σ p.2|)
        (volume.prod volume) := by
      have hm_p : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Δ u p.1 p.2 * gaslightLikelihoodRatio sys.φ sys.h φo p.2 y * |σ p.2|) :=
        ((hΔ_meas u).mul ((hsys.2.2.2.1.measurable.comp (measurable_const.sub
          (hsys.2.2.2.2.2.2.1.comp measurable_snd))).div_const (φo y))).mul
          ((continuous_abs.measurable.comp hσ_meas).comp measurable_snd)
      refine ⟨hm_p.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm_p.eNorm.aemeasurable,
        lintegral_lintegral_swap hm_p.eNorm.aemeasurable]
      have hinner : ∀ ξ, ∫⁻ z, ‖Δ u z ξ * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|‖ₑ
            ∂volume = ENNReal.ofReal (F u ξ) := fun ξ ↦ by
        have hm_z : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (Δ u z ξ)) :=
          ((hΔ_meas u).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
        have hfac : (fun z ↦ ‖Δ u z ξ * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|‖ₑ) =
            fun z ↦ ENNReal.ofReal (Δ u z ξ) *
              ENNReal.ofReal (gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|) := by
          ext z
          rw [Real.eNorm_eq_ofReal_abs, mul_assoc, abs_of_nonneg (mul_nonneg (abs_nonneg _)
            (mul_nonneg (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y)
              (abs_nonneg _))), ENNReal.ofReal_mul (abs_nonneg _)]
        have hint_z : Integrable (fun z ↦ Δ u z ξ) volume := by
          have h1 : ∀ u', Integrable
              (fun z ↦ sys.ψ (z - sys.b ξ u') * Real.exp (sys.μ * sys.L ξ u'))
              volume := fun u' ↦ by
            simpa [sub_eq_add_neg] using
              (hsys.2.2.1.integrable.comp_add_right (-sys.b ξ u')).mul_const _
          exact ((h1 u).sub (h1 u₀)).abs
        rw [hfac, lintegral_mul_const (ENNReal.ofReal (gaslightLikelihoodRatio sys.φ sys.h φo ξ y *
            |σ ξ|)) hm_z,
          ← ofReal_integral_eq_lintegral_ofReal hint_z (ae_of_all _ fun _ ↦ abs_nonneg _),
          ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _)]
        simp only [F, Δ, mul_assoc]
      simp_rw [hinner]
      have hint_Fu : Integrable (F u) volume := hint_bound.mono (hF_meas u)
        (ae_of_all _ fun ξ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg hM_nn (abs_nonneg _))]; exact hF_bound u ξ)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Fu (ae_of_all _ fun ξ ↦
        mul_nonneg (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
          (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y)) (abs_nonneg _))]
      exact ENNReal.ofReal_lt_top
    have hae1 := gaslightUpdate_ae_integrable sys hsys hφo_nn hφHat hl u y hσ_meas hσ_int
    have hae2 := gaslightUpdate_ae_integrable sys hsys hφo_nn hφHat hl u₀ y hσ_meas hσ_int
    have hpoint : ∀ᵐ z ∂volume, |gaslightUpdate sys φo u y σ z - gaslightUpdate sys φo u₀ y σ z| ≤
        ∫ ξ, Δ u z ξ * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ| := by
      filter_upwards [hae1, hae2] with z hz1 hz2
      rw [gaslightUpdate_def, gaslightUpdate_def, ← integral_sub hz1 hz2]
      calc
        |∫ ξ, (sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
              gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ -
            sys.ψ (z - sys.b ξ u₀) * Real.exp (sys.μ * sys.L ξ u₀) *
              gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ)|
          ≤ ∫ ξ, |sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
                gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ -
              sys.ψ (z - sys.b ξ u₀) * Real.exp (sys.μ * sys.L ξ u₀) *
                gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ| :=
            abs_integral_le_integral_abs
        _ = ∫ ξ, Δ u z ξ * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ| := by
            refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
            dsimp only [Δ]
            rw [show sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
                gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ -
              sys.ψ (z - sys.b ξ u₀) * Real.exp (sys.μ * sys.L ξ u₀) *
                gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ =
              (sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) -
                sys.ψ (z - sys.b ξ u₀) * Real.exp (sys.μ * sys.L ξ u₀)) *
                gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ by ring,
              abs_mul, abs_mul, abs_of_nonneg
                (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y)]
    have hu1 := (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y hσ_meas hσ_int).1
    have hu2 := (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u₀ y hσ_meas hσ_int).1
    calc
      ∫ z, ‖(gaslightUpdate sys φo u y σ - gaslightUpdate sys φo u₀ y σ) z‖
        = ∫ z, |gaslightUpdate sys φo u y σ z - gaslightUpdate sys φo u₀ y σ z| := by
          simp [Real.norm_eq_abs]
      _ ≤ ∫ z, ∫ ξ, Δ u z ξ * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ| :=
          integral_mono_ae (hu1.sub hu2).abs hprod_int.integral_prod_left hpoint
      _ = ∫ ξ, F u ξ := by
          rw [integral_integral_swap hprod_int]
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          dsimp only [F]; simp_rw [mul_assoc]; rw [integral_mul_const]
  have hF_nn : 0 ≤ ∫ ξ, F u ξ := integral_nonneg fun ξ ↦ mul_nonneg (mul_nonneg
    (integral_nonneg fun _ ↦ abs_nonneg _)
    (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y)) (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hF_nn] at hu
  exact lt_of_le_of_lt hdist_le hu

/-! ### DM Dynamic Programming Value Function `Z` -/

/-- Backward dynamic programming value function `Z(\sigma_k, k)` for the ungaslighted DM
risk-sensitive control problem over the stage-`k` control set `sys.U ⟨k, hk⟩`. -/
def dmValueZ {n m K : ℕ} (sys : ControlSystem n m K) (k : ℕ)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  if hk : k < K then
    sInf ((fun u ↦ ∫ y, sys.φ y * dmValueZ sys (k + 1) (infoStateUpdate sys u y σ)) ''
      sys.U ⟨k, hk⟩)
  else
    ∫ z, σ z * Real.exp (sys.μ * sys.Φ z)
termination_by K - k

lemma dmValueZ_of_ge {n m K : ℕ} (sys : ControlSystem n m K) {k : ℕ} (hk : K ≤ k)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dmValueZ sys k σ = ∫ z, σ z * Real.exp (sys.μ * sys.Φ z) := by
  rw [dmValueZ]; split_ifs with h
  · exact absurd h (not_lt.mpr hk)
  · rfl

@[simp]
lemma dmValueZ_K {n m K : ℕ} (sys : ControlSystem n m K) (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dmValueZ sys K σ = ∫ z, σ z * Real.exp (sys.μ * sys.Φ z) :=
  dmValueZ_of_ge sys le_rfl σ

lemma dmValueZ_step {n m K : ℕ} (sys : ControlSystem n m K) {k : ℕ} (hk : k < K)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dmValueZ sys k σ =
      sInf ((fun u ↦ ∫ y, sys.φ y * dmValueZ sys (k + 1) (infoStateUpdate sys u y σ)) ''
        sys.U ⟨k, hk⟩) := by
  rw [dmValueZ]; split_ifs; rfl

lemma dmValueZ_nonneg {n m K : ℕ} (sys : ControlSystem n m K)
    (hψ : ∀ w, 0 ≤ sys.ψ w) (hφ : ∀ v, 0 ≤ sys.φ v) :
    ∀ (d k : ℕ), K - k ≤ d → ∀ {σ : EuclideanSpace ℝ (Fin n) → ℝ},
      (∀ z, 0 ≤ σ z) → 0 ≤ dmValueZ sys k σ
  | 0, k, hd, σ, hσ => by
    rw [dmValueZ_of_ge sys (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd))]
    exact integral_nonneg fun z ↦ mul_nonneg (hσ z) (Real.exp_pos _).le
  | d + 1, k, hd, σ, hσ => by
    by_cases hk : k < K
    · rw [dmValueZ_step sys hk]
      refine Real.sInf_nonneg ?_
      rintro _ ⟨u, _, rfl⟩
      exact integral_nonneg fun y ↦ mul_nonneg (hφ y)
        (dmValueZ_nonneg sys hψ hφ d (k + 1) (by omega) (infoStateUpdate_nonneg sys hψ hφ u y hσ))
    · rw [dmValueZ_of_ge sys (not_lt.mp hk)]
      exact integral_nonneg fun z ↦ mul_nonneg (hσ z) (Real.exp_pos _).le

lemma dmValueZ_le_step {n m K : ℕ} (sys : ControlSystem n m K)
    (hψ : ∀ w, 0 ≤ sys.ψ w) (hφ : ∀ v, 0 ≤ sys.φ v)
    {k : ℕ} (hk : k < K) {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ : ∀ z, 0 ≤ σ z)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ sys.U ⟨k, hk⟩) :
    dmValueZ sys k σ ≤ ∫ y, sys.φ y * dmValueZ sys (k + 1) (infoStateUpdate sys u y σ) := by
  rw [dmValueZ_step sys hk]
  refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ hu)
  rintro _ ⟨v, _, rfl⟩
  exact integral_nonneg fun y ↦ mul_nonneg (hφ y) (dmValueZ_nonneg sys hψ hφ (K - (k + 1)) (k + 1)
    le_rfl (infoStateUpdate_nonneg sys hψ hφ v y hσ))

private theorem dmValueZ_regularity_aux {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ) :
    ∀ (d k : ℕ), K - k ≤ d →
      (∀ {σ : EuclideanSpace ℝ (Fin n) → ℝ}, Measurable σ → Integrable σ volume →
        |dmValueZ sys k σ| ≤ l ^ (K - k) * eΦ * ∫ z, |σ z|) ∧
      (∀ {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ},
        Measurable σ₁ → Integrable σ₁ volume → Measurable σ₂ → Integrable σ₂ volume →
        |dmValueZ sys k σ₁ - dmValueZ sys k σ₂| ≤ l ^ (K - k) * eΦ * infoStateDist σ₁ σ₂)
  | 0, k, hd => by
    have hk : K ≤ k := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hd)
    have hsub : K - k = 0 := Nat.sub_eq_zero_of_le hk
    have hint_Φ : ∀ {σ}, Integrable σ volume →
        Integrable (fun z ↦ σ z * Real.exp (sys.μ * sys.Φ z)) volume := fun hσ_i ↦ by
      simpa [mul_comm] using hσ_i.bdd_mul
        (hsys.2.2.2.2.2.2.2.2.const_mul sys.μ |>.exp.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using heΦ z)
    refine ⟨fun {σ} _ hσ_i ↦ ?_, fun {σ₁ σ₂} _ h₁ _ h₂ ↦ ?_⟩
    · rw [dmValueZ_of_ge sys hk, hsub, pow_zero, one_mul]
      calc
        |∫ z, σ z * Real.exp (sys.μ * sys.Φ z)|
          ≤ ∫ z, |σ z * Real.exp (sys.μ * sys.Φ z)| := abs_integral_le_integral_abs
        _ ≤ ∫ z, eΦ * |σ z| := integral_mono (hint_Φ hσ_i).abs (hσ_i.abs.const_mul eΦ) fun z ↦ by
            rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_comm]
            exact mul_le_mul_of_nonneg_right (heΦ z) (abs_nonneg _)
        _ = eΦ * ∫ z, |σ z| := integral_const_mul _ _
    · rw [dmValueZ_of_ge sys hk, dmValueZ_of_ge sys hk, hsub, pow_zero, one_mul,
        ← integral_sub (hint_Φ h₁) (hint_Φ h₂)]
      calc
        |∫ z, (σ₁ z * Real.exp (sys.μ * sys.Φ z) - σ₂ z * Real.exp (sys.μ * sys.Φ z))|
          ≤ ∫ z, |σ₁ z * Real.exp (sys.μ * sys.Φ z) - σ₂ z * Real.exp (sys.μ * sys.Φ z)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z, eΦ * |σ₁ z - σ₂ z| := integral_mono ((hint_Φ h₁).sub (hint_Φ h₂)).abs
            ((h₁.sub h₂).abs.const_mul eΦ) fun z ↦ by
              rw [← sub_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_comm]
              exact mul_le_mul_of_nonneg_right (heΦ z) (abs_nonneg _)
        _ = eΦ * infoStateDist σ₁ σ₂ := by rw [integral_const_mul, infoStateDist_def]
  | d + 1, k, hd => by
    by_cases hk : k < K
    · have ih := dmValueZ_regularity_aux sys hsys hφHat hl heΦ d (k + 1) (by omega)
      have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
      have heΦ_nn : 0 ≤ eΦ := le_trans (Real.exp_pos _).le (heΦ 0)
      let C₁ := l ^ (K - (k + 1)) * eΦ
      have hC₁_nn : 0 ≤ C₁ := mul_nonneg (pow_nonneg hl_nn _) heΦ_nn
      have hpow_eq : C₁ * (φHat * (∫ _ : ℝ, (0 : ℝ)) + 1) * l = l ^ (K - k) * eΦ := by
        have hsub : K - k = K - (k + 1) + 1 := by omega
        simp only [C₁, integral_zero, mul_zero, zero_add, mul_one, hsub, pow_succ']; ring
      have hZ_L1_cont : Continuous (fun τ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ ↦
          dmValueZ sys (k + 1) τ) := by
        refine (LipschitzWith.of_dist_le_mul (K := ⟨C₁, hC₁_nn⟩) fun τ₁ τ₂ ↦ ?_).continuous
        have h := ih.2 (L1.measurable_coeFn τ₁) (L1.integrable_coeFn τ₁)
          (L1.measurable_coeFn τ₂) (L1.integrable_coeFn τ₂)
        rw [infoStateDist_def, ← l1Dist_eq_integral, l1Dist_eq_dist, ← Real.dist_eq] at h
        exact h
      have hstep_meas : ∀ (u : EuclideanSpace ℝ (Fin m)) {σ : EuclideanSpace ℝ (Fin n) → ℝ},
          Measurable σ → Integrable σ volume →
          Measurable (fun y : ℝ ↦ dmValueZ sys (k + 1) (infoStateUpdate sys u y σ)) := by
        intro u σ hσ_m hσ_i
        let τL1 : ℝ → EuclideanSpace ℝ (Fin n) →₁[volume] ℝ := fun y ↦
          (gaslightUpdate_integrable sys hsys hsys.2.2.2.1.nonneg hφHat hl u y
            hσ_m hσ_i).1.toL1 (gaslightUpdate sys sys.φ u y σ)
        have heq : (fun y ↦ dmValueZ sys (k + 1) (infoStateUpdate sys u y σ)) =
            fun y ↦ dmValueZ sys (k + 1) (τL1 y) := by
          ext y
          have hu_i := infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y hσ_m hσ_i
          have hae : (τL1 y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
              infoStateUpdate sys u y σ :=
            (Integrable.coeFn_toL1 _).trans (ae_of_all _ fun z ↦ by
              simp [gaslightUpdate_eq_infoStateUpdate])
          have hdist0 : infoStateDist (infoStateUpdate sys u y σ) (τL1 y) = 0 := by
            rw [infoStateDist_def]; refine integral_eq_zero_of_ae ?_
            filter_upwards [hae] with z hz; simp [hz.symm]
          have hdiff := ih.2 hu_i.2 hu_i.1 (L1.measurable_coeFn (τL1 y)) (L1.integrable_coeFn _)
          rw [hdist0, mul_zero] at hdiff
          exact sub_eq_zero.mp (abs_nonpos_iff.mp hdiff)
        rw [heq]
        exact measurable_comp_toL1_of_continuous
          (measurable_uncurry_gaslightUpdate sys hsys hsys.2.2.2.1.measurable u hσ_m)
          (fun y ↦ (gaslightUpdate_integrable sys hsys hsys.2.2.2.1.nonneg hφHat hl u y
            hσ_m hσ_i).1) hZ_L1_cont
      have h_phi_maj : ∀ y, sys.φ y * (sys.φ y)⁻¹ ≤ 0 + 1 := fun y ↦ by
        rw [zero_add]; by_cases hy : sys.φ y = 0 <;> simp [hy]
      have h_step_int : ∀ (u : EuclideanSpace ℝ (Fin m)) {σ : EuclideanSpace ℝ (Fin n) → ℝ},
          Measurable σ → Integrable σ volume →
          Integrable (fun y ↦ sys.φ y * dmValueZ sys (k + 1) (infoStateUpdate sys u y σ)) volume ∧
          |∫ y, sys.φ y * dmValueZ sys (k + 1) (infoStateUpdate sys u y σ)| ≤
            l ^ (K - k) * eΦ * ∫ z, |σ z| := by
        intro u σ hσ_m hσ_i
        have heq_gu : ∀ u' y' σ', gaslightUpdate sys sys.φ u' y' σ' =
            infoStateUpdate sys u' y' σ' := fun _ _ _ ↦ rfl
        let z0 : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 0
        have hz0_i : Integrable z0 volume := by simp [z0]
        have h := integrable_phi_mul_of_bound sys hsys hsys.2.2.2.1.nonneg (fun _ ↦ le_rfl)
          (integrable_zero _ _ _) zero_le_one hC₁_nn h_phi_maj hφHat hl u
          hσ_m hσ_i measurable_const hz0_i (hstep_meas u hσ_m hσ_i) fun y ↦ by
          have hu_i := infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y hσ_m hσ_i
          have hzero : infoStateUpdate sys u y z0 = z0 := by ext z; simp [infoStateUpdate_def, z0]
          rw [heq_gu, heq_gu, hzero]
          simpa only [infoStateDist_def, z0, sub_zero] using ih.1 hu_i.2 hu_i.1
        refine ⟨h.1, ?_⟩
        have h2 := h.2
        simp only [infoStateDist_def, sub_zero] at h2
        rwa [hpow_eq] at h2
      have h_diff_step : ∀ (u : EuclideanSpace ℝ (Fin m)) {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ},
          Measurable σ₁ → Integrable σ₁ volume → Measurable σ₂ → Integrable σ₂ volume →
          |(∫ y, sys.φ y * dmValueZ sys (k + 1) (infoStateUpdate sys u y σ₁)) -
            (∫ y, sys.φ y * dmValueZ sys (k + 1) (infoStateUpdate sys u y σ₂))| ≤
            l ^ (K - k) * eΦ * infoStateDist σ₁ σ₂ := by
        intro u σ₁ σ₂ h₁m h₁i h₂m h₂i
        have heq_gu : ∀ u' y' σ', gaslightUpdate sys sys.φ u' y' σ' =
            infoStateUpdate sys u' y' σ' := fun _ _ _ ↦ rfl
        rw [← integral_sub (h_step_int u h₁m h₁i).1 (h_step_int u h₂m h₂i).1]
        simp_rw [← mul_sub]
        have h := (integrable_phi_mul_of_bound sys hsys hsys.2.2.2.1.nonneg (fun _ ↦ le_rfl)
          (integrable_zero _ _ _) zero_le_one hC₁_nn h_phi_maj hφHat hl u
          h₁m h₁i h₂m h₂i ((hstep_meas u h₁m h₁i).sub (hstep_meas u h₂m h₂i)) fun y ↦ by
            have hu1 := infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y h₁m h₁i
            have hu2 := infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y h₂m h₂i
            dsimp only [Pi.sub_apply]
            rw [heq_gu, heq_gu]
            exact ih.2 hu1.2 hu1.1 hu2.2 hu2.1).2
        rwa [hpow_eq] at h
      refine ⟨?_, ?_⟩
      · intro σ hσ_m hσ_i
        rw [dmValueZ_step sys hk]
        by_cases hne : (sys.U ⟨k, hk⟩).Nonempty
        · have hbdd : BddBelow ((fun u ↦ ∫ y, sys.φ y *
              dmValueZ sys (k + 1) (infoStateUpdate sys u y σ)) '' sys.U ⟨k, hk⟩) :=
            ⟨-(l ^ (K - k) * eΦ * ∫ z, |σ z|), by
              rintro _ ⟨u, _, rfl⟩; exact (abs_le.mp (h_step_int u hσ_m hσ_i).2).1⟩
          exact abs_le.mpr ⟨le_csInf (Set.Nonempty.image _ hne) (by
              rintro _ ⟨u, _, rfl⟩; exact (abs_le.mp (h_step_int u hσ_m hσ_i).2).1),
            (csInf_le hbdd (mem_image_of_mem _ hne.some_mem)).trans
              (abs_le.mp (h_step_int hne.some hσ_m hσ_i).2).2⟩
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sInf_empty, abs_zero]
          exact mul_nonneg (mul_nonneg (pow_nonneg hl_nn _) heΦ_nn)
            (integral_nonneg fun _ ↦ abs_nonneg _)
      · intro σ₁ σ₂ h₁m h₁i h₂m h₂i
        rw [dmValueZ_step sys hk, dmValueZ_step sys hk]
        by_cases hne : (sys.U ⟨k, hk⟩).Nonempty
        · refine abs_sInf_sub_sInf_le hne ?_ ?_ fun u _ ↦ h_diff_step u h₁m h₁i h₂m h₂i
          · exact ⟨-(l ^ (K - k) * eΦ * ∫ z, |σ₁ z|), by
              rintro _ ⟨u, _, rfl⟩; exact (abs_le.mp (h_step_int u h₁m h₁i).2).1⟩
          · exact ⟨-(l ^ (K - k) * eΦ * ∫ z, |σ₂ z|), by
              rintro _ ⟨u, _, rfl⟩; exact (abs_le.mp (h_step_int u h₂m h₂i).2).1⟩
        · have h_empty : sys.U ⟨k, hk⟩ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          simp only [h_empty, image_empty, sub_self, abs_zero]
          exact mul_nonneg (mul_nonneg (pow_nonneg hl_nn _) heΦ_nn) (infoStateDist_nonneg σ₁ σ₂)
    · exact dmValueZ_regularity_aux sys hsys hφHat hl heΦ 0 k
        (le_of_eq (Nat.sub_eq_zero_of_le (not_lt.mp hk)))

/-- Global $L^1(\mathbb{R}^n)$ growth bound `|dmValueZ sys k σ| ≤ l ^ (K - k) * eΦ * ∫ z, |σ z|`
for integrable `σ`. -/
theorem dmValueZ_abs_le {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    (k : ℕ) {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_meas : Measurable σ)
    (hσ_int : Integrable σ volume) :
    |dmValueZ sys k σ| ≤ l ^ (K - k) * eΦ * ∫ z, |σ z| :=
  (dmValueZ_regularity_aux sys hsys hφHat hl heΦ (K - k) k le_rfl).1 hσ_meas hσ_int

/-- Global $L^1(\mathbb{R}^n)$ Lipschitz bound for `dmValueZ sys k` with constant
`l ^ (K - k) * eΦ`. -/
theorem dmValueZ_lipschitz {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    (k : ℕ) {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ₁_meas : Measurable σ₁) (hσ₁_int : Integrable σ₁ volume)
    (hσ₂_meas : Measurable σ₂) (hσ₂_int : Integrable σ₂ volume) :
    |dmValueZ sys k σ₁ - dmValueZ sys k σ₂| ≤ l ^ (K - k) * eΦ * infoStateDist σ₁ σ₂ :=
  (dmValueZ_regularity_aux sys hsys hφHat hl heΦ (K - k) k le_rfl).2
    hσ₁_meas hσ₁_int hσ₂_meas hσ₂_int

private lemma dmValueZ_L1_continuous {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    (k : ℕ) :
    Continuous (fun τ : EuclideanSpace ℝ (Fin n) →₁[volume] ℝ ↦ dmValueZ sys k τ) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨l ^ (K - k) * eΦ,
    mul_nonneg (pow_nonneg (le_trans (Real.exp_pos _).le (hl 0 0)) _)
      (le_trans (Real.exp_pos _).le (heΦ 0))⟩) fun τ₁ τ₂ ↦ ?_).continuous
  have h := dmValueZ_lipschitz sys hsys hφHat hl heΦ k
    (L1.measurable_coeFn τ₁) (L1.integrable_coeFn τ₁)
    (L1.measurable_coeFn τ₂) (L1.integrable_coeFn τ₂)
  rw [infoStateDist_def, ← l1Dist_eq_integral, l1Dist_eq_dist, ← Real.dist_eq] at h
  exact h

private lemma dmValueZ_eq_toL1 {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    (k : ℕ) {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_meas : Measurable σ)
    (hσ_int : Integrable σ volume) :
    dmValueZ sys k σ = dmValueZ sys k (hσ_int.toL1 σ) := by
  have hdist0 : infoStateDist σ (hσ_int.toL1 σ) = 0 := by
    rw [infoStateDist_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [hσ_int.coeFn_toL1] with z hz; simp [hz.symm]
  have hdiff := dmValueZ_lipschitz sys hsys hφHat hl heΦ k hσ_meas hσ_int
    (L1.measurable_coeFn (hσ_int.toL1 σ)) (L1.integrable_coeFn (hσ_int.toL1 σ))
  rw [hdist0, mul_zero] at hdiff
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hdiff)

lemma dmValueZ_step_integrable {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    (k : ℕ) (u : EuclideanSpace ℝ (Fin m)) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    Integrable (fun y : ℝ ↦ sys.φ y * dmValueZ sys (k + 1) (infoStateUpdate sys u y σ)) volume := by
  have heq_gu : ∀ u' y' σ', gaslightUpdate sys sys.φ u' y' σ' = infoStateUpdate sys u' y' σ' :=
    fun _ _ _ ↦ rfl
  have hm_step : Measurable (fun y : ℝ ↦ dmValueZ sys (k + 1) (infoStateUpdate sys u y σ)) := by
    have heq : (fun y ↦ dmValueZ sys (k + 1) (infoStateUpdate sys u y σ)) =
        fun y ↦ dmValueZ sys (k + 1)
          ((gaslightUpdate_integrable sys hsys hsys.2.2.2.1.nonneg hφHat hl u y
            hσ_meas hσ_int).1.toL1 (gaslightUpdate sys sys.φ u y σ)) := by
      ext y
      have hu_i := infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y hσ_meas hσ_int
      simp_rw [heq_gu]
      exact dmValueZ_eq_toL1 sys hsys hφHat hl heΦ (k + 1) hu_i.2 hu_i.1
    rw [heq]
    exact measurable_comp_toL1_of_continuous
      (measurable_uncurry_gaslightUpdate sys hsys hsys.2.2.2.1.measurable u hσ_meas)
      (fun y ↦ (gaslightUpdate_integrable sys hsys hsys.2.2.2.1.nonneg hφHat hl u y
        hσ_meas hσ_int).1) (dmValueZ_L1_continuous sys hsys hφHat hl heΦ (k + 1))
  let z0 : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 0
  have hz0_i : Integrable z0 volume := by simp [z0]
  let C₁ := l ^ (K - (k + 1)) * eΦ
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (pow_nonneg (le_trans (Real.exp_pos _).le (hl 0 0)) _)
    (le_trans (Real.exp_pos _).le (heΦ 0))
  refine (integrable_phi_mul_of_bound sys hsys hsys.2.2.2.1.nonneg (fun _ ↦ le_rfl)
    (integrable_zero _ _ _) zero_le_one hC₁_nn
    (fun y ↦ by rw [zero_add]; by_cases hy : sys.φ y = 0 <;> simp [hy])
    hφHat hl u hσ_meas hσ_int measurable_const hz0_i hm_step fun y ↦ ?_).1
  have hu_i := infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y hσ_meas hσ_int
  have hzero : infoStateUpdate sys u y z0 = z0 := by ext z; simp [infoStateUpdate_def, z0]
  rw [heq_gu, heq_gu, hzero]
  simpa only [infoStateDist_def, z0, sub_zero] using
    dmValueZ_abs_le sys hsys hφHat hl heΦ (k + 1) hu_i.2 hu_i.1

/-- Attainment of the infimum in `dmValueZ` over compact nonempty `U_k` when `b(ξ, ·)` and `L(ξ, ·)`
are continuous. -/
theorem dmValueZ_exists_argmin {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ)
    (hb_cont : ∀ ξ, Continuous (sys.b ξ)) (hL_cont : ∀ ξ, Continuous (sys.L ξ))
    {k : ℕ} (hk : k < K) (hne : (sys.U ⟨k, hk⟩).Nonempty)
    {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    ∃ uStar ∈ sys.U ⟨k, hk⟩,
      dmValueZ sys k σ = ∫ y, sys.φ y * dmValueZ sys (k + 1) (infoStateUpdate sys uStar y σ) := by
  let F : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦
    ∫ y, sys.φ y * dmValueZ sys (k + 1) (infoStateUpdate sys u y σ)
  have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
  have heΦ_nn : 0 ≤ eΦ := le_trans (Real.exp_pos _).le (heΦ 0)
  let C₁ := l ^ (K - (k + 1)) * eΦ
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (pow_nonneg hl_nn _) heΦ_nn
  have hprod_sh := integrable_prod_shift_phi_mul sys hsys hσ_meas hσ_int
  have hmaj_int : Integrable (fun y : ℝ ↦
      C₁ * l * ∫ ξ : EuclideanSpace ℝ (Fin n), sys.φ (y - sys.h ξ) * |σ ξ|) volume :=
    hprod_sh.1.integral_prod_left.const_mul _
  have heq_gu : ∀ u y σ', gaslightUpdate sys sys.φ u y σ' = infoStateUpdate sys u y σ' :=
    fun _ _ _ ↦ rfl
  let z0 : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 0
  have hz0_i : Integrable z0 volume := by simp [z0]
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro u₀
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ C₁ * l * ∫ ξ, sys.φ (y - sys.h ξ) * |σ ξ|)
      (Eventually.of_forall fun u ↦
        (dmValueZ_step_integrable sys hsys hφHat hl heΦ k u hσ_meas hσ_int).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ Eventually.of_forall fun y ↦ ?_)
      hmaj_int (Eventually.of_forall fun y ↦ ?_)
    · have hu_i := infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y hσ_meas hσ_int
      have h1 := dmValueZ_abs_le sys hsys hφHat hl heΦ (k + 1) hu_i.2 hu_i.1
      have hker := gaslightUpdate_infoStateDist_mono_mul sys hsys sys.φ hsys.2.2.2.1.nonneg
        hφHat hl u y hσ_meas hσ_int measurable_const hz0_i
      have hzero : infoStateUpdate sys u y z0 = z0 := by ext z; simp [infoStateUpdate_def, z0]
      rw [infoStateDist_def, heq_gu, heq_gu, hzero] at hker
      simp only [z0, sub_zero] at hker
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsys.2.2.2.1.nonneg y)]
      calc
        sys.φ y * |dmValueZ sys (k + 1) (infoStateUpdate sys u y σ)|
          ≤ C₁ * (sys.φ y * ∫ z, |infoStateUpdate sys u y σ z|) := by
            dsimp only [C₁]; rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left h1 (hsys.2.2.2.1.nonneg y)
        _ ≤ C₁ * ∫ ξ, l * sys.φ (y - sys.h ξ) * |σ ξ| := mul_le_mul_of_nonneg_left hker hC₁_nn
        _ = C₁ * l * ∫ ξ, sys.φ (y - sys.h ξ) * |σ ξ| := by
            rw [mul_assoc C₁ l]; congr 1; rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
    · have ht := l1Dist_gaslightUpdate_tendsto sys hsys hsys.2.2.2.1.nonneg hφHat hl
        hb_cont hL_cont y hσ_meas hσ_int u₀
      have heq_u : ∀ u, dmValueZ sys (k + 1) (infoStateUpdate sys u y σ) =
          dmValueZ sys (k + 1)
            ((gaslightUpdate_integrable sys hsys hsys.2.2.2.1.nonneg hφHat hl u y
              hσ_meas hσ_int).1.toL1 (gaslightUpdate sys sys.φ u y σ)) := fun u ↦ by
        have hu_i := infoStateUpdate_integrable_of_integrable sys hsys hφHat hl u y hσ_meas hσ_int
        simp_rw [heq_gu]
        exact dmValueZ_eq_toL1 sys hsys hφHat hl heΦ (k + 1) hu_i.2 hu_i.1
      simp_rw [heq_u]
      exact tendsto_const_nhds.mul
        (((dmValueZ_L1_continuous sys hsys hφHat hl heΦ (k + 1)).tendsto _).comp ht)
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    (hsys.2.2.2.2.1 ⟨k, hk⟩).exists_isMinOn hne hF_cont.continuousOn
  refine ⟨uStar, huStar_mem, ?_⟩
  rw [dmValueZ_step sys hk]
  exact le_antisymm
    (csInf_le ⟨F uStar, fun _ ⟨v, hv, h⟩ ↦ h ▸ huStar_min hv⟩ (mem_image_of_mem F huStar_mem))
    (le_csInf (Set.Nonempty.image F hne) fun _ ⟨v, hv, h⟩ ↦ h ▸ huStar_min hv)

private lemma infoStateSeq_eq_of_lt {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) :
    ∀ (k : ℕ) (y₁ y₂ : Fin K → ℝ),
      (∀ i : Fin K, i.1 < k → y₁ i = y₂ i) →
      infoStateSeq sys u y₁ k = infoStateSeq sys u y₂ k
  | 0, _, _, _ => rfl
  | k + 1, y₁, y₂, h => by
    by_cases hk : k < K
    · rw [infoStateSeq_succ_of_lt sys u y₁ hk, infoStateSeq_succ_of_lt sys u y₂ hk]
      have ih := infoStateSeq_eq_of_lt sys u k y₁ y₂ fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
      have hpre : obsPrefix y₁ ⟨k, hk⟩ = obsPrefix y₂ ⟨k, hk⟩ := by
        ext i; exact h ⟨i.1, lt_trans i.2 hk⟩ (Nat.lt_trans i.2 (Nat.lt_succ_self k))
      rw [ih, hpre, h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · rw [infoStateSeq_of_ge sys u y₁ (not_lt.mp hk), infoStateSeq_of_ge sys u y₂ (not_lt.mp hk)]
      exact infoStateSeq_eq_of_lt sys u k y₁ y₂ fun i hi ↦ h i (Nat.lt_succ_of_lt hi)

private lemma measurable_joint_infoStateSeq {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) (hsys : IsControlSystem sys) (hu : ∀ k, Measurable (u k)) :
    ∀ j : ℕ, Measurable (fun p : (Fin K → ℝ) × EuclideanSpace ℝ (Fin n) ↦
      infoStateSeq sys u p.1 j p.2)
  | 0 => hsys.2.1.measurable.comp measurable_snd
  | j + 1 => by
    have ih := measurable_joint_infoStateSeq sys u hsys hu j
    by_cases hj : j < K
    · simp_rw [infoStateSeq_succ_of_lt _ _ _ hj, infoStateUpdate_def]
      have huq : Measurable (fun q : ((Fin K → ℝ) × EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin n) ↦ u ⟨j, hj⟩ (obsPrefix q.1.1 ⟨j, hj⟩)) :=
        (hu ⟨j, hj⟩).comp
          ((measurable_obsPrefix ⟨j, hj⟩).comp (measurable_fst.comp measurable_fst))
      have hψq := hsys.2.2.1.measurable.comp ((measurable_snd.comp measurable_fst).sub
        (hsys.2.2.2.2.2.1.comp (measurable_snd.prodMk huq)))
      have hLq := ((measurable_const : Measurable (fun _ :
          ((Fin K → ℝ) × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦ sys.μ)).mul
        (hsys.2.2.2.2.2.2.2.1.comp (measurable_snd.prodMk huq))).exp
      have hyq : Measurable (fun q : ((Fin K → ℝ) × EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin n) ↦ q.1.1 ⟨j, hj⟩) :=
        (measurable_pi_apply (⟨j, hj⟩ : Fin K)).comp (measurable_fst.comp measurable_fst)
      have hlrq := (hsys.2.2.2.1.measurable.comp
        (hyq.sub (hsys.2.2.2.2.2.2.1.comp measurable_snd))).div
        (hsys.2.2.2.1.measurable.comp hyq)
      exact (((hψq.mul hLq).mul hlrq).mul
        (ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
        |>.stronglyMeasurable.integral_prod_right'.measurable
    · simp_rw [infoStateSeq_of_ge _ _ _ (not_lt.mp hj)]
      exact ih

private lemma infoStateSeq_pi_peel {K k : ℕ} (hk : k < K) (φM : Measure ℝ)
    [IsProbabilityMeasure φM] :
    ∃ (e : ℝ × (Fin (K - 1) → ℝ) ≃ᵐ (Fin K → ℝ)),
      MeasurePreserving e (φM.prod (Measure.pi fun _ ↦ φM)) (Measure.pi fun _ ↦ φM) ∧
      (∀ a y', e (a, y') ⟨k, hk⟩ = a) ∧
      (∀ a y' (i : Fin K), i.1 < k → e (a, y') i = e (0, y') i) := by
  have hK : K - 1 + 1 = K := Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hk))
  let f : Fin (K - 1 + 1) ≃ Fin K := finCongr hK
  let idx : Fin (K - 1 + 1) := f.symm ⟨k, hk⟩
  let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K - 1 + 1) ↦ ℝ) idx).symm
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ : Fin K ↦ ℝ) f
  have hcoe : ∀ (g : Fin (K - 1 + 1) → ℝ) (i : Fin K), e₂ g i = g (f.symm i) := fun g i ↦ by
    have h1 : e₂ g (f (f.symm i)) = g (f.symm i) := by
      change (Equiv.piCongrLeft (fun _ ↦ ℝ) f) g (f (f.symm i)) = g (f.symm i)
      exact Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) f g (f.symm i)
    simpa only [Equiv.apply_symm_apply] using h1
  refine ⟨e₁.trans e₂, (measurePreserving_piCongrLeft (fun _ ↦ φM) f).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (K - 1 + 1) ↦ φM) idx).symm,
    fun a y' ↦ ?_, fun a y' i hi ↦ ?_⟩
  · simp [MeasurableEquiv.trans_apply, hcoe, e₁, idx, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv]
  · have hne : f.symm i ≠ idx := fun h ↦ by
      have : i = ⟨k, hk⟩ := f.symm.injective h
      subst this; exact Nat.lt_irrefl k hi
    rcases Fin.exists_succAbove_eq hne with ⟨r, hr⟩
    rw [MeasurableEquiv.trans_apply, hcoe, MeasurableEquiv.trans_apply, hcoe, ← hr]
    change Fin.insertNth (α := fun _ ↦ ℝ) idx a y' (idx.succAbove r) =
      Fin.insertNth (α := fun _ ↦ ℝ) idx 0 y' (idx.succAbove r)
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

private lemma infoStateSeq_lintegral_le {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) (hsys : IsControlSystem sys) {φHat l : ℝ}
    (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (hu : ∀ k, Measurable (u k)) :
    ∀ k : ℕ, k ≤ K →
      Measurable (fun y : Fin K → ℝ ↦ ∫ z, infoStateSeq sys u y k z) ∧
      ∫⁻ y : Fin K → ℝ, ENNReal.ofReal (∫ z, infoStateSeq sys u y k z)
        ∂(Measure.pi fun _ : Fin K ↦ volume.withDensity fun v ↦ ENNReal.ofReal (sys.φ v)) ≤
          ENNReal.ofReal (l ^ k)
  | 0, _ => by
    have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
    simp_rw [infoStateSeq_zero, hsys.2.1.integral_eq_one]
    exact ⟨measurable_const, by simp⟩
  | k + 1, hk_le => by
    have hk : k < K := hk_le
    have ih := infoStateSeq_lintegral_le sys u hsys hφHat hl hu k (Nat.le_of_lt hk)
    let φM := volume.withDensity fun v ↦ ENNReal.ofReal (sys.φ v)
    have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
    have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
    have hmeas_k1 : Measurable (fun y : Fin K → ℝ ↦ ∫ z, infoStateSeq sys u y (k + 1) z) := by
      have heq : (fun y : Fin K → ℝ ↦ ∫ z, infoStateSeq sys u y (k + 1) z) =
          fun y ↦ ‖(infoStateSeq_integrable sys u hsys hφHat hl y (k + 1)).1.toL1
            (infoStateSeq sys u y (k + 1))‖ := by
        ext y; rw [L1.norm_of_fun_eq_integral_norm]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
        rw [Real.norm_of_nonneg (infoStateSeq_nonneg sys u hsys.2.1.nonneg hsys.2.2.1.nonneg
          hsys.2.2.2.1.nonneg y (k + 1) z)]
      rw [heq]
      exact measurable_comp_toL1_of_continuous (measurable_joint_infoStateSeq sys u hsys hu (k + 1))
        (fun y ↦ (infoStateSeq_integrable sys u hsys hφHat hl y (k + 1)).1) continuous_norm
    refine ⟨hmeas_k1, ?_⟩
    obtain ⟨e, hmp, he_same, he_lt⟩ := infoStateSeq_pi_peel hk φM
    let πφ := Measure.pi (fun _ : Fin K ↦ φM)
    let πφ' := Measure.pi (fun _ : Fin (K - 1) ↦ φM)
    have h_step : ∀ y' : Fin (K - 1) → ℝ,
        ∫⁻ a : ℝ, ENNReal.ofReal (∫ z, infoStateSeq sys u (e (a, y')) (k + 1) z) ∂φM ≤
          ENNReal.ofReal l * ENNReal.ofReal (∫ z, infoStateSeq sys u (e (0, y')) k z) := by
      intro y'
      let y₀ := e (0, y')
      let u₀ := u ⟨k, hk⟩ (obsPrefix y₀ ⟨k, hk⟩)
      let σ₀ := infoStateSeq sys u y₀ k
      have hσ₀_int := infoStateSeq_integrable sys u hsys hφHat hl y₀ k
      have hσ₀_nn := infoStateSeq_nonneg sys u hsys.2.1.nonneg hsys.2.2.1.nonneg
        hsys.2.2.2.1.nonneg y₀ k
      have heq_a : ∀ a : ℝ, infoStateSeq sys u (e (a, y')) (k + 1) =
          infoStateUpdate sys u₀ a σ₀ := fun a ↦ by
        rw [infoStateSeq_succ_of_lt sys u _ hk]
        have hseq := infoStateSeq_eq_of_lt sys u k _ _ (he_lt a y')
        have hpre : obsPrefix (e (a, y')) ⟨k, hk⟩ = obsPrefix y₀ ⟨k, hk⟩ := by
          ext i; exact he_lt a y' ⟨i.1, lt_trans i.2 hk⟩ i.2
        change infoStateUpdate sys (u ⟨k, hk⟩ (obsPrefix (e (a, y')) ⟨k, hk⟩))
          (e (a, y') ⟨k, hk⟩) (infoStateSeq sys u (e (a, y')) k) = _
        rw [hseq, hpre, he_same]
      have hm_a : Measurable (fun a : ℝ ↦ ∫ z, infoStateUpdate sys u₀ a σ₀ z) := by
        have heq_n : (fun a : ℝ ↦ ∫ z, infoStateUpdate sys u₀ a σ₀ z) =
            fun a ↦ ‖(gaslightUpdate_integrable sys hsys hsys.2.2.2.1.nonneg hφHat hl u₀ a
              hσ₀_int.2 hσ₀_int.1).1.toL1 (gaslightUpdate sys sys.φ u₀ a σ₀)‖ := by
          ext a; rw [L1.norm_of_fun_eq_integral_norm]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
          rw [gaslightUpdate_eq_infoStateUpdate, Real.norm_of_nonneg
            (infoStateUpdate_nonneg sys hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg u₀ a hσ₀_nn z)]
        rw [heq_n]
        exact measurable_comp_toL1_of_continuous
          (measurable_uncurry_gaslightUpdate sys hsys hsys.2.2.2.1.measurable u₀ hσ₀_int.2)
          (fun a ↦ (gaslightUpdate_integrable sys hsys hsys.2.2.2.1.nonneg hφHat hl u₀ a
            hσ₀_int.2 hσ₀_int.1).1) continuous_norm
      have h_phi_maj : ∀ a, sys.φ a * (sys.φ a)⁻¹ ≤ 0 + 1 := fun a ↦ by
        rw [zero_add]; by_cases ha : sys.φ a = 0 <;> simp [ha]
      let z0 : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 0
      have hz0_i : Integrable z0 volume := by simp [z0]
      have hbd := integrable_phi_mul_of_bound sys hsys hsys.2.2.2.1.nonneg (fun _ ↦ le_rfl)
        (integrable_zero _ _ _) zero_le_one zero_le_one h_phi_maj hφHat hl u₀
        hσ₀_int.2 hσ₀_int.1 measurable_const hz0_i hm_a fun a ↦ by
        have heq_gu : ∀ σ', gaslightUpdate sys sys.φ u₀ a σ' = infoStateUpdate sys u₀ a σ' :=
          fun _ ↦ rfl
        have hzero : infoStateUpdate sys u₀ a z0 = z0 := by ext z; simp [infoStateUpdate_def, z0]
        rw [heq_gu, heq_gu, hzero, one_mul, infoStateDist_def]
        simp only [z0, sub_zero]
        rw [abs_of_nonneg (integral_nonneg (infoStateUpdate_nonneg sys hsys.2.2.1.nonneg
          hsys.2.2.2.1.nonneg u₀ a hσ₀_nn))]
        exact le_of_eq (integral_congr_ae (ae_of_all _ fun z ↦ (abs_of_nonneg
          (infoStateUpdate_nonneg sys hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg u₀ a hσ₀_nn z)).symm))
      have hint_φM : Integrable (fun a : ℝ ↦
          ∫ z, infoStateSeq sys u (e (a, y')) (k + 1) z) φM := by
        rw [hsys.2.2.2.1.integrable_withDensity_iff]; simpa [heq_a, smul_eq_mul] using hbd.1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_φM (ae_of_all _ fun a ↦ integral_nonneg
        (infoStateSeq_nonneg sys u hsys.2.1.nonneg hsys.2.2.1.nonneg
          hsys.2.2.2.1.nonneg _ (k + 1))),
        hsys.2.2.2.1.integral_withDensity, ← ENNReal.ofReal_mul hl_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrhs_eq : 1 * (φHat * (∫ _ : ℝ, (0 : ℝ)) + 1) * l * ∫ ξ, |σ₀ ξ| = l * ∫ z, σ₀ z := by
        simp only [integral_zero, mul_zero, zero_add, mul_one, one_mul]
        congr 1; exact integral_congr_ae (ae_of_all _ fun z ↦ abs_of_nonneg (hσ₀_nn z))
      calc
        ∫ a : ℝ, sys.φ a • ∫ z, infoStateSeq sys u (e (a, y')) (k + 1) z
          = ∫ a : ℝ, sys.φ a * ∫ z, infoStateUpdate sys u₀ a σ₀ z := by
            simp only [heq_a, smul_eq_mul]
        _ ≤ |∫ a : ℝ, sys.φ a * ∫ z, infoStateUpdate sys u₀ a σ₀ z| := le_abs_self _
        _ ≤ l * ∫ z, σ₀ z := by
            have h2 := hbd.2
            simp only [infoStateDist_def, sub_zero] at h2
            rwa [hrhs_eq] at h2
    have h_comp_k : ∫⁻ p : ℝ × (Fin (K - 1) → ℝ),
          ENNReal.ofReal (∫ z, infoStateSeq sys u (e p) k z) ∂(φM.prod πφ') =
        ∫⁻ y : Fin K → ℝ, ENNReal.ofReal (∫ z, infoStateSeq sys u y k z) ∂πφ :=
      hmp.lintegral_comp_emb e.measurableEmbedding
        (fun y ↦ ENNReal.ofReal (∫ z, infoStateSeq sys u y k z))
    have h_const_k : ∫⁻ y' : Fin (K - 1) → ℝ,
          ENNReal.ofReal (∫ z, infoStateSeq sys u (e (0, y')) k z) ∂πφ' =
        ∫⁻ y : Fin K → ℝ, ENNReal.ofReal (∫ z, infoStateSeq sys u y k z) ∂πφ := by
      have hm_pk : AEMeasurable (fun p : ℝ × (Fin (K - 1) → ℝ) ↦
          ENNReal.ofReal (∫ z, infoStateSeq sys u (e p) k z)) (φM.prod πφ') :=
        (ih.1.comp e.measurable).ennreal_ofReal.aemeasurable
      rw [← h_comp_k, lintegral_prod_symm _ hm_pk]
      refine lintegral_congr_ae (ae_of_all _ fun y' ↦ ?_)
      have h_c : (fun a : ℝ ↦ ENNReal.ofReal (∫ z, infoStateSeq sys u (e (a, y')) k z)) =
          fun _ ↦ ENNReal.ofReal (∫ z, infoStateSeq sys u (e (0, y')) k z) := funext fun a ↦
        congrArg (fun σ ↦ ENNReal.ofReal (∫ z, σ z))
          (infoStateSeq_eq_of_lt sys u k _ _ (he_lt a y'))
      simp [h_c]
    have h_comp_k1 : ∫⁻ p : ℝ × (Fin (K - 1) → ℝ),
          ENNReal.ofReal (∫ z, infoStateSeq sys u (e p) (k + 1) z) ∂(φM.prod πφ') =
        ∫⁻ y : Fin K → ℝ, ENNReal.ofReal (∫ z, infoStateSeq sys u y (k + 1) z) ∂πφ :=
      hmp.lintegral_comp_emb e.measurableEmbedding
        (fun y ↦ ENNReal.ofReal (∫ z, infoStateSeq sys u y (k + 1) z))
    calc
      ∫⁻ y : Fin K → ℝ, ENNReal.ofReal (∫ z, infoStateSeq sys u y (k + 1) z) ∂πφ
        = ∫⁻ p : ℝ × (Fin (K - 1) → ℝ),
            ENNReal.ofReal (∫ z, infoStateSeq sys u (e p) (k + 1) z) ∂(φM.prod πφ') :=
          h_comp_k1.symm
      _ = ∫⁻ y' : Fin (K - 1) → ℝ, ∫⁻ a : ℝ,
            ENNReal.ofReal (∫ z, infoStateSeq sys u (e (a, y')) (k + 1) z) ∂φM ∂πφ' :=
          lintegral_prod_symm _ (hmeas_k1.comp e.measurable).ennreal_ofReal.aemeasurable
      _ ≤ ∫⁻ y' : Fin (K - 1) → ℝ,
            ENNReal.ofReal l * ENNReal.ofReal (∫ z, infoStateSeq sys u (e (0, y')) k z) ∂πφ' :=
          lintegral_mono h_step
      _ = ENNReal.ofReal l * ∫⁻ y' : Fin (K - 1) → ℝ,
            ENNReal.ofReal (∫ z, infoStateSeq sys u (e (0, y')) k z) ∂πφ' :=
          lintegral_const_mul _ ((ih.1.comp (e.measurable.comp
            (measurable_const.prodMk measurable_id))).ennreal_ofReal)
      _ = ENNReal.ofReal l * ∫⁻ y : Fin K → ℝ,
            ENNReal.ofReal (∫ z, infoStateSeq sys u y k z) ∂πφ := by rw [h_const_k]
      _ ≤ ENNReal.ofReal l * ENNReal.ofReal (l ^ k) := mul_le_mul' le_rfl ih.2
      _ = ENNReal.ofReal (l ^ (k + 1)) := by rw [← ENNReal.ofReal_mul hl_nn, pow_succ']

/-- Backward dynamic programming lower bound: `Z(\rho, 0) \le \mathcal{J}(u)` for every
admissible causal control policy `u`. -/
theorem dmValueZ_le_infoStateCost {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (u : CausalControl m K) (hu : IsAdmissibleControl sys u)
    {φHat l eΦ : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (heΦ : ∀ z, Real.exp (sys.μ * sys.Φ z) ≤ eΦ) :
    dmValueZ sys 0 sys.ρ ≤ infoStateCost sys u := by
  let φM := volume.withDensity fun v ↦ ENNReal.ofReal (sys.φ v)
  have := hsys.2.2.2.1.isProbabilityMeasure_withDensity
  have := hsys.2.1.isProbabilityMeasure_withDensity
  have := hsys.2.2.1.isProbabilityMeasure_withDensity
  let πφ := Measure.pi (fun _ : Fin K ↦ φM)
  have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
  have heΦ_nn : 0 ≤ eΦ := le_trans (Real.exp_pos _).le (heΦ 0)
  have h_meas_k : ∀ k : ℕ,
      Measurable (fun y : Fin K → ℝ ↦ dmValueZ sys k (infoStateSeq sys u y k)) :=
    fun k ↦ by
    have heq : (fun y : Fin K → ℝ ↦ dmValueZ sys k (infoStateSeq sys u y k)) =
        fun y ↦ dmValueZ sys k
          ((infoStateSeq_integrable sys u hsys hφHat hl y k).1.toL1 (infoStateSeq sys u y k)) := by
      ext y; exact dmValueZ_eq_toL1 sys hsys hφHat hl heΦ k
        (infoStateSeq_integrable sys u hsys hφHat hl y k).2
        (infoStateSeq_integrable sys u hsys hφHat hl y k).1
    rw [heq]
    exact measurable_comp_toL1_of_continuous (measurable_joint_infoStateSeq sys u hsys
      (fun j ↦ (hu j).1) k) (fun y ↦ (infoStateSeq_integrable sys u hsys hφHat hl y k).1)
      (dmValueZ_L1_continuous sys hsys hφHat hl heΦ k)
  have h_mono : ∀ k : ℕ, k < K →
      ∫⁻ y : Fin K → ℝ, ENNReal.ofReal (dmValueZ sys k (infoStateSeq sys u y k)) ∂πφ ≤
        ∫⁻ y : Fin K → ℝ,
          ENNReal.ofReal (dmValueZ sys (k + 1) (infoStateSeq sys u y (k + 1))) ∂πφ :=
    fun k hk ↦ by
    obtain ⟨e, hmp, he_same, he_lt⟩ := infoStateSeq_pi_peel hk φM
    let πφ' := Measure.pi (fun _ : Fin (K - 1) ↦ φM)
    have h_comp_k : ∫⁻ p : ℝ × (Fin (K - 1) → ℝ),
          ENNReal.ofReal (dmValueZ sys k (infoStateSeq sys u (e p) k)) ∂(φM.prod πφ') =
        ∫⁻ y : Fin K → ℝ, ENNReal.ofReal (dmValueZ sys k (infoStateSeq sys u y k)) ∂πφ :=
      hmp.lintegral_comp_emb e.measurableEmbedding
        (fun y ↦ ENNReal.ofReal (dmValueZ sys k (infoStateSeq sys u y k)))
    have h_comp_k1 : ∫⁻ p : ℝ × (Fin (K - 1) → ℝ),
          ENNReal.ofReal (dmValueZ sys (k + 1) (infoStateSeq sys u (e p) (k + 1))) ∂(φM.prod πφ') =
        ∫⁻ y : Fin K → ℝ,
          ENNReal.ofReal (dmValueZ sys (k + 1) (infoStateSeq sys u y (k + 1))) ∂πφ :=
      hmp.lintegral_comp_emb e.measurableEmbedding
        (fun y ↦ ENNReal.ofReal (dmValueZ sys (k + 1) (infoStateSeq sys u y (k + 1))))
    have hm_pk : AEMeasurable (fun p : ℝ × (Fin (K - 1) → ℝ) ↦
        ENNReal.ofReal (dmValueZ sys k (infoStateSeq sys u (e p) k))) (φM.prod πφ') :=
      ((h_meas_k k).comp e.measurable).ennreal_ofReal.aemeasurable
    have hm_pk1 : AEMeasurable (fun p : ℝ × (Fin (K - 1) → ℝ) ↦
        ENNReal.ofReal (dmValueZ sys (k + 1) (infoStateSeq sys u (e p) (k + 1))))
        (φM.prod πφ') :=
      ((h_meas_k (k + 1)).comp e.measurable).ennreal_ofReal.aemeasurable
    rw [← h_comp_k, ← h_comp_k1, lintegral_prod_symm _ hm_pk, lintegral_prod_symm _ hm_pk1]
    refine lintegral_mono fun y' ↦ ?_
    let y₀ := e (0, y')
    let u₀ := u ⟨k, hk⟩ (obsPrefix y₀ ⟨k, hk⟩)
    let σ₀ := infoStateSeq sys u y₀ k
    have hσ₀_int := infoStateSeq_integrable sys u hsys hφHat hl y₀ k
    have hσ₀_nn := infoStateSeq_nonneg sys u hsys.2.1.nonneg hsys.2.2.1.nonneg
      hsys.2.2.2.1.nonneg y₀ k
    have hleft : (∫⁻ a : ℝ,
          ENNReal.ofReal (dmValueZ sys k (infoStateSeq sys u (e (a, y')) k)) ∂φM) =
        ENNReal.ofReal (dmValueZ sys k σ₀) := by
      have heq_c : (fun a : ℝ ↦
          ENNReal.ofReal (dmValueZ sys k (infoStateSeq sys u (e (a, y')) k))) =
          fun _ ↦ ENNReal.ofReal (dmValueZ sys k σ₀) := funext fun a ↦
        congrArg (fun τ ↦ ENNReal.ofReal (dmValueZ sys k τ))
          (infoStateSeq_eq_of_lt sys u k _ _ (he_lt a y'))
      simp [heq_c]
    have hright : (∫⁻ a : ℝ, ENNReal.ofReal
          (dmValueZ sys (k + 1) (infoStateSeq sys u (e (a, y')) (k + 1))) ∂φM) =
        ENNReal.ofReal (∫ a : ℝ, sys.φ a * dmValueZ sys (k + 1) (infoStateUpdate sys u₀ a σ₀)) := by
      have heq_a : ∀ a : ℝ, infoStateSeq sys u (e (a, y')) (k + 1) =
          infoStateUpdate sys u₀ a σ₀ := fun a ↦ by
        rw [infoStateSeq_succ_of_lt sys u _ hk]
        have hseq := infoStateSeq_eq_of_lt sys u k _ _ (he_lt a y')
        have hpre : obsPrefix (e (a, y')) ⟨k, hk⟩ = obsPrefix y₀ ⟨k, hk⟩ := by
          ext i; exact he_lt a y' ⟨i.1, lt_trans i.2 hk⟩ i.2
        change infoStateUpdate sys (u ⟨k, hk⟩ (obsPrefix (e (a, y')) ⟨k, hk⟩))
          (e (a, y') ⟨k, hk⟩) (infoStateSeq sys u (e (a, y')) k) = _
        rw [hseq, hpre, he_same]
      have hint_s := dmValueZ_step_integrable sys hsys hφHat hl heΦ k u₀ hσ₀_int.2 hσ₀_int.1
      have hint_φM : Integrable (fun a : ℝ ↦
          dmValueZ sys (k + 1) (infoStateSeq sys u (e (a, y')) (k + 1))) φM := by
        rw [hsys.2.2.2.1.integrable_withDensity_iff]
        simpa only [heq_a, smul_eq_mul] using hint_s
      rw [← ofReal_integral_eq_lintegral_ofReal hint_φM (ae_of_all _ fun a ↦ dmValueZ_nonneg sys
        hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg (K - (k + 1)) (k + 1) le_rfl
        (infoStateSeq_nonneg sys u hsys.2.1.nonneg hsys.2.2.1.nonneg
          hsys.2.2.2.1.nonneg _ (k + 1)))]
      rw [hsys.2.2.2.1.integral_withDensity]
      simp only [heq_a, smul_eq_mul]
    rw [hleft, hright]
    exact ENNReal.ofReal_le_ofReal (dmValueZ_le_step sys hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg hk
      hσ₀_nn ((hu ⟨k, hk⟩).2 _))
  have h_chain : ∀ k : ℕ, k ≤ K → ENNReal.ofReal (dmValueZ sys 0 sys.ρ) ≤
      ∫⁻ y : Fin K → ℝ, ENNReal.ofReal (dmValueZ sys k (infoStateSeq sys u y k)) ∂πφ := by
    intro k
    induction k with
    | zero => intro _; simp [infoStateSeq_zero]
    | succ k ih => intro hk; exact (ih (Nat.le_of_lt hk)).trans (h_mono k hk)
  have h_final := h_chain K le_rfl
  have hK_eq : (fun y : Fin K → ℝ ↦ dmValueZ sys K (infoStateSeq sys u y K)) =
      fun y ↦ ∫ z, infoStateSeq sys u y K z * Real.exp (sys.μ * sys.Φ z) := by
    ext y; exact dmValueZ_K sys _
  have hint_y : Integrable (fun y : Fin K → ℝ ↦
      ∫ z, infoStateSeq sys u y K z * Real.exp (sys.μ * sys.Φ z)) πφ := by
    have hli := infoStateSeq_lintegral_le sys u hsys hφHat hl (fun j ↦ (hu j).1) K le_rfl
    have hm_y : Measurable (fun y : Fin K → ℝ ↦
        ∫ z, infoStateSeq sys u y K z * Real.exp (sys.μ * sys.Φ z)) := by
      simpa only [← hK_eq] using h_meas_k K
    refine ⟨hm_y.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hle_z : ∀ y : Fin K → ℝ, ‖∫ z, infoStateSeq sys u y K z * Real.exp (sys.μ * sys.Φ z)‖ₑ ≤
        ENNReal.ofReal eΦ * ENNReal.ofReal (∫ z, infoStateSeq sys u y K z) := fun y ↦ by
      have hy_int := infoStateSeq_integrable sys u hsys hφHat hl y K
      have h1 := dmValueZ_abs_le sys hsys hφHat hl heΦ K hy_int.2 hy_int.1
      rw [dmValueZ_K, Nat.sub_self, pow_zero, one_mul] at h1
      have h_abs : ∫ z, |infoStateSeq sys u y K z| = ∫ z, infoStateSeq sys u y K z :=
        integral_congr_ae (ae_of_all _ fun z ↦ abs_of_nonneg (infoStateSeq_nonneg sys u
          hsys.2.1.nonneg hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg y K z))
      rw [h_abs] at h1
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul heΦ_nn]
      exact ENNReal.ofReal_le_ofReal h1
    calc
      ∫⁻ y, ‖∫ z, infoStateSeq sys u y K z * Real.exp (sys.μ * sys.Φ z)‖ₑ ∂πφ
        ≤ ∫⁻ y, ENNReal.ofReal eΦ * ENNReal.ofReal (∫ z, infoStateSeq sys u y K z) ∂πφ :=
          lintegral_mono hle_z
      _ = ENNReal.ofReal eΦ * ∫⁻ y, ENNReal.ofReal (∫ z, infoStateSeq sys u y K z) ∂πφ :=
          lintegral_const_mul _ hli.1.ennreal_ofReal
      _ ≤ ENNReal.ofReal eΦ * ENNReal.ofReal (l ^ K) := mul_le_mul' le_rfl hli.2
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let ρM := volume.withDensity fun x ↦ ENNReal.ofReal (sys.ρ x)
  let ψM := volume.withDensity fun w ↦ ENNReal.ofReal (sys.ψ w)
  have hint_prod : Integrable (fun q : (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ) ↦
      ∫ z, infoStateSeq sys u q.2 K z * Real.exp (sys.μ * sys.Φ z))
      ((Measure.pi fun _ : Fin K ↦ ψM).prod πφ) :=
    hint_y.comp_snd (Measure.pi fun _ : Fin K ↦ ψM)
  have hint_ref : Integrable (fun ω : ControlSpace n K ↦
      ∫ z, infoStateSeq sys u ω.2.2 K z * Real.exp (sys.μ * sys.Φ z)) (refMeasure sys) :=
    hint_prod.comp_snd ρM
  have hcost_nn : 0 ≤ infoStateCost sys u :=
    integral_nonneg fun ω ↦ integral_nonneg fun z ↦ mul_nonneg (infoStateSeq_nonneg sys u
      hsys.2.1.nonneg hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg ω.2.2 K z) (Real.exp_pos _).le
  have h_cost : ∫⁻ y : Fin K → ℝ,
        ENNReal.ofReal (dmValueZ sys K (infoStateSeq sys u y K)) ∂πφ =
      ENNReal.ofReal (infoStateCost sys u) := by
    simp only [dmValueZ_K]
    rw [infoStateCost_def, ofReal_integral_eq_lintegral_ofReal hint_ref (ae_of_all _ fun ω ↦
      integral_nonneg fun z ↦ mul_nonneg (infoStateSeq_nonneg sys u hsys.2.1.nonneg
        hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg ω.2.2 K z) (Real.exp_pos _).le)]
    rw [refMeasure_def,
      lintegral_prod_symm _ hint_ref.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [lintegral_prod_symm _ hint_prod.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    simp only [lintegral_const, measure_univ, mul_one]
  rw [h_cost] at h_final
  exact (ENNReal.ofReal_le_ofReal_iff hcost_nn).mp h_final

end

end Papers.arxiv_2304_01134
