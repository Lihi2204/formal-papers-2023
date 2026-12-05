module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Dashti, Duc-Lam Duong, "Stability
   of particle trajectories of scalar conservation laws and applications in Bayesian inverse
   problems", arXiv:2307.14536 (v1), https://arxiv.org/abs/2307.14536. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_14536.BayesianTraffic
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Section 4.4: Eulerian Bayesian Inverse Problems and Ball-Evaluation Regularization

Formalizes the positive theorems and remarks of Section 4.4 of Masoumeh Dashti and Duc-Lam Duong,
*Stability of particle trajectories of scalar conservation laws and applications in Bayesian
inverse problems* (`arXiv:2307.14536v1`, lines 1455–1582), strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 4.4 — Discrete Eulerian BIP (`eulerianObsOfInit`, `measurable_eulerianObsOfInit`,
   `bayesian_wellPosed_eulerian_init`, `\label{t:EwpBay}`, and
   `bayesian_posterior_approx_eulerian_of_oleinik`, `main.tex:1520-1529`)**: proves Borel
   measurability of the right-trace Eulerian evaluation operator on `BV1D` as a pointwise limit of
   spatial-average Lipschitz maps, deduces Bayesian well-posedness, and proves the $O(\varepsilon)$
   asymptotic Hellinger error bound outside `largeShockSet` under uniform a.e. Oleĭnik control.
2. **Remark 4.15 — Ball-evaluation Eulerian BIP (`bayesian_posterior_rate_ballEval_init`,
   `bayesian_posterior_rate_ballEval_flux`)**: establishes $O(\psi(N))$ posterior Hellinger rates
   for initial-datum and non-convex locally Lipschitz flux recovery under `ballEvalObs` via
   Kružkov $L^1$ contraction and Lucier's flux-perturbation $L^1$ stability.
-/

public section

namespace Papers.arxiv_2307_14536

open Bornology ConservationLaw ENNReal Filter Function InnerProductSpace Matrix MeasureTheory
open Metric ProbabilityTheory Set TauCeti TauCeti.PDE Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Discrete Eulerian BIP (`t:EwpBay` and Asymptotic `O(ε)` Error Bound) -/

section EulerianWellPosednessAndApprox

/-- Canonical Kružkov entropy solution representative `v : ℝ → ℝ → ℝ` on `(0, ∞) × ℝ` associated
with initial datum `u : BV1D` and locally Lipschitz flux `f`. -/
noncomputable def eulerianSolOfInit {f : ℝ → ℝ} (hf : LocallyLipschitz f) (u : BV1D) :
    ℝ → ℝ → ℝ :=
  Classical.choose (kruzkov1D_exists_locLip hf (ae_abs_le_totalVariationOn_of_memBV u).1)

lemma eulerianSolOfInit_def {f : ℝ → ℝ} (hf : LocallyLipschitz f) :
    eulerianSolOfInit hf = fun u ↦
      Classical.choose (kruzkov1D_exists_locLip hf (ae_abs_le_totalVariationOn_of_memBV u).1) := by
  rfl

/-- `eulerianSolOfInit hf u` is a global 1D Kružkov entropy solution with initial datum `u`. -/
theorem eulerianSolOfInit_spec {f : ℝ → ℝ} (hf : LocallyLipschitz f) (u : BV1D) :
    IsKruzkovEntropySolution1D f (u : ℝ → ℝ) (eulerianSolOfInit hf u) :=
  Classical.choose_spec (kruzkov1D_exists_locLip hf (ae_abs_le_totalVariationOn_of_memBV u).1)

/-- Discrete Eulerian observation operator `G(u)_j = essRightTrace (v(tObs j)) (xObs j)`
on `BV1D`. -/
noncomputable def eulerianObsOfInit {J : ℕ} {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    (tObs xObs : Fin J → ℝ) (u : BV1D) : EuclideanSpace ℝ (Fin J) :=
  WithLp.toLp 2 (fun j ↦ essRightTrace (eulerianSolOfInit hf u (tObs j)) (xObs j))

lemma eulerianObsOfInit_def {J : ℕ} {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    (tObs xObs : Fin J → ℝ) :
    eulerianObsOfInit hf tObs xObs = fun u ↦
      WithLp.toLp 2 (fun j ↦ essRightTrace (eulerianSolOfInit hf u (tObs j)) (xObs j)) := by
  rfl

@[simp, grind =] lemma eulerianObsOfInit_apply {J : ℕ} {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    (tObs xObs : Fin J → ℝ) (u : BV1D) (j : Fin J) :
    eulerianObsOfInit hf tObs xObs u j =
      essRightTrace (eulerianSolOfInit hf u (tObs j)) (xObs j) := by
  rfl

/-- Representative independence of `eulerianObsOfInit`: for *any* Kružkov entropy solution `v` of
`(f, u)` and `tObs j ≥ 0`,
`eulerianObsOfInit hf tObs xObs u j = essRightTrace (v (tObs j)) (xObs j)`. -/
theorem eulerianObsOfInit_eq_of_sol {J : ℕ} {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {tObs : Fin J → ℝ} (xObs : Fin J → ℝ) {u : BV1D} {v : ℝ → ℝ → ℝ}
    (hv : IsKruzkovEntropySolution1D f (u : ℝ → ℝ) v) {j : Fin J} (ht : 0 ≤ tObs j) :
    eulerianObsOfInit hf tObs xObs u j = essRightTrace (v (tObs j)) (xObs j) := by
  have hae := kruzkov1D_uniqueness_ae_locLip hf (ae_abs_le_totalVariationOn_of_memBV u).1
    hv (eulerianSolOfInit_spec hf u) ht
  exact essRightTrace_congr_ae hae (xObs j)

private lemma bv1d_l1_sub_le_norm (u₁ u₂ : BV1D) :
    Integrable (fun x ↦ (u₁ : ℝ → ℝ) x - (u₂ : ℝ → ℝ) x) volume ∧
      ∫ x : ℝ, |(u₁ : ℝ → ℝ) x - (u₂ : ℝ → ℝ) x| ≤ ‖u₁ - u₂‖ := by
  have hu₁_int : Integrable (u₁ : ℝ → ℝ) volume :=
    integrableOn_univ.mp (by simpa only [TopologicalSpace.Opens.coe_top] using u₁.integrableOn)
  have hu₂_int : Integrable (u₂ : ℝ → ℝ) volume :=
    integrableOn_univ.mp (by simpa only [TopologicalSpace.Opens.coe_top] using u₂.integrableOn)
  have hsub_int : Integrable (fun x ↦ (u₁ : ℝ → ℝ) x - (u₂ : ℝ → ℝ) x) volume :=
    hu₁_int.sub hu₂_int
  refine ⟨hsub_int, ?_⟩
  have hsub_ae : (fun x ↦ (u₁ : ℝ → ℝ) x - (u₂ : ℝ → ℝ) x) =ᵐ[volume]
      ((u₁ - u₂).toL1 : ℝ → ℝ) :=
    ((ae_restrict_iff' (TopologicalSpace.Opens.isOpen _).measurableSet).mp
      (TauCeti.BV.coeFn_sub u₁ u₂).symm).mono fun x hx ↦ hx trivial
  have h1 : ENNReal.ofReal (∫ x : ℝ, |(u₁ : ℝ → ℝ) x - (u₂ : ℝ → ℝ) x|) =
      eLpNorm (fun x ↦ (u₁ : ℝ → ℝ) x - (u₂ : ℝ → ℝ) x) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hsub_int]
    simp only [Real.norm_eq_abs]
  have h2 : eLpNorm ((u₁ - u₂).toL1 : ℝ → ℝ) 1 volume = ENNReal.ofReal ‖(u₁ - u₂).toL1‖ := by
    rw [MeasureTheory.Lp.norm_def, ENNReal.ofReal_toReal]
    · congr 1; simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    · exact (MeasureTheory.Lp.memLp (u₁ - u₂).toL1).eLpNorm_lt_top.ne
  have hle : ENNReal.ofReal (∫ x : ℝ, |(u₁ : ℝ → ℝ) x - (u₂ : ℝ → ℝ) x|) ≤
      ENNReal.ofReal ‖u₁ - u₂‖ :=
    calc ENNReal.ofReal (∫ x : ℝ, |(u₁ : ℝ → ℝ) x - (u₂ : ℝ → ℝ) x|)
        = eLpNorm (fun x ↦ (u₁ : ℝ → ℝ) x - (u₂ : ℝ → ℝ) x) 1 volume := h1
      _ = eLpNorm ((u₁ - u₂).toL1 : ℝ → ℝ) 1 volume := eLpNorm_congr_ae hsub_ae
      _ = ENNReal.ofReal ‖(u₁ - u₂).toL1‖ := h2
      _ ≤ ENNReal.ofReal ‖u₁ - u₂‖ := ENNReal.ofReal_le_ofReal (TauCeti.BV.norm_toL1_le (u₁ - u₂))
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hle

/-- **Borel measurability of `eulerianObsOfInit` on `BV1D`**: each right-trace coordinate
`u ↦ essRightTrace (v(tObs j)) (xObs j)` is the pointwise limit of `(k + 1)`-Lipschitz right
spatial averages, hence Borel measurable. -/
theorem measurable_eulerianObsOfInit {J : ℕ} {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {tObs : Fin J → ℝ} (htObs : ∀ j, 0 ≤ tObs j) (xObs : Fin J → ℝ) :
    Measurable (eulerianObsOfInit hf tObs xObs) := by
  have hcoord : ∀ j : Fin J,
      Measurable (fun u : BV1D ↦ essRightTrace (eulerianSolOfInit hf u (tObs j)) (xObs j)) := by
    intro j
    let h_seq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let A : ℕ → BV1D → ℝ := fun k u ↦
      (h_seq k)⁻¹ * ∫ y in (xObs j)..(xObs j + h_seq k), eulerianSolOfInit hf u (tObs j) y
    have hA_cont : ∀ k : ℕ, Continuous (A k) := fun k ↦ by
      have hhk : 0 < h_seq k := by dsimp [h_seq]; positivity
      refine (LipschitzWith.of_dist_le_mul (K := ⟨(h_seq k)⁻¹, inv_nonneg.mpr hhk.le⟩)
        fun u₁ u₂ ↦ ?_).continuous
      rw [Real.dist_eq, dist_eq_norm]
      dsimp only [A]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hhk)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hhk.le)
      have hv₁ := eulerianSolOfInit_spec hf u₁
      have hv₂ := eulerianSolOfInit_spec hf u₂
      obtain ⟨hint₀, hl1_le⟩ := bv1d_l1_sub_le_norm u₁ u₂
      obtain ⟨hint_t, hcontr⟩ := kruzkov1D_l1_contraction_locLip hf
        (ae_abs_le_totalVariationOn_of_memBV u₁).1
        (ae_abs_le_totalVariationOn_of_memBV u₂).1 hv₁ hv₂ hint₀ (htObs j)
      have hi₁ := ((hv₁.locallyIntegrable (htObs j)).integrableOn_isCompact
        isCompact_uIcc).intervalIntegrable (a := xObs j) (b := xObs j + h_seq k)
      have hi₂ := ((hv₂.locallyIntegrable (htObs j)).integrableOn_isCompact
        isCompact_uIcc).intervalIntegrable (a := xObs j) (b := xObs j + h_seq k)
      rw [← intervalIntegral.integral_sub hi₁ hi₂]
      calc |∫ y in (xObs j)..(xObs j + h_seq k),
              (eulerianSolOfInit hf u₁ (tObs j) y - eulerianSolOfInit hf u₂ (tObs j) y)|
          ≤ ∫ y in (xObs j)..(xObs j + h_seq k),
              |eulerianSolOfInit hf u₁ (tObs j) y - eulerianSolOfInit hf u₂ (tObs j) y| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ = ∫ y in Ioc (xObs j) (xObs j + h_seq k),
              |eulerianSolOfInit hf u₁ (tObs j) y - eulerianSolOfInit hf u₂ (tObs j) y| :=
            intervalIntegral.integral_of_le (by linarith)
        _ ≤ ∫ y : ℝ, |eulerianSolOfInit hf u₁ (tObs j) y - eulerianSolOfInit hf u₂ (tObs j) y| :=
            setIntegral_le_integral hint_t.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
        _ ≤ ‖u₁ - u₂‖ := hcontr.trans hl1_le
    have hh_lim : Tendsto h_seq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop,
          Eventually.of_forall fun _ ↦ mem_Ioi.mpr (by dsimp [h_seq]; positivity)⟩
    refine measurable_of_tendsto_metrizable (fun k ↦ (hA_cont k).measurable)
      (tendsto_pi_nhds.mpr fun u ↦ ?_)
    have hv := eulerianSolOfInit_spec hf u
    have htv : TauCeti.totalVariationOn volume ⊤ (eulerianSolOfInit hf u (tObs j)) < ⊤ :=
      (kruzkov1D_totalVariationOn_le_locLip hf (ae_abs_le_totalVariationOn_of_memBV u).1 hv
        (htObs j)).trans_lt u.totalVariationOn_lt_top
    exact (exists_tendsto_essTraces_of_totalVariationOn_lt_top
      (hv.locallyIntegrable (htObs j)) htv (xObs j)).1.comp hh_lim
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin J ↦ ℝ)).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr hcoord)

/-- **Bayesian well-posedness for discrete Eulerian observations (`\label{t:EwpBay}`)**:
on `BV1D` with probability prior `μ₀`, `γ ≠ 0`, locally Lipschitz flux `f`, and observation points
`(xObs j, tObs j)` (`tObs j ≥ 0`), the posterior
`μ^y = gibbsPosterior μ₀ (gaussianMisfitPotential γ G y)` is well-defined (`0 < Z ≤ 1`, probability
measure, `μ^y ≪ μ₀` with exponential Radon–Nikodym density) and continuous in `paperHellingerDist`
as `y_k → y`. -/
theorem bayesian_wellPosed_eulerian_init {J : ℕ} {μ₀ : Measure BV1D} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : γ ≠ 0) {f : ℝ → ℝ} (hf : LocallyLipschitz f) {tObs : Fin J → ℝ}
    (htObs : ∀ j, 0 ≤ tObs j) (xObs : Fin J → ℝ) (y : EuclideanSpace ℝ (Fin J))
    {y_k : ℕ → EuclideanSpace ℝ (Fin J)} (hy : Tendsto y_k atTop (𝓝 y)) :
    let G := eulerianObsOfInit hf tObs xObs
    let μy := ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y)
    (0 < ProbabilityTheory.gibbsPartition μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y) ∧
        ProbabilityTheory.gibbsPartition μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y) ≤ 1) ∧
      IsProbabilityMeasure μy ∧
      μy ≪ μ₀ ∧
      (μy.rnDeriv μ₀ =ᵐ[μ₀]
        fun u ↦ ENNReal.ofReal
          ((ProbabilityTheory.gibbsPartition μ₀
              (ProbabilityTheory.gaussianMisfitPotential γ G y))⁻¹ *
            Real.exp (-ProbabilityTheory.gaussianMisfitPotential γ G y u))) ∧
      Tendsto (fun k ↦ paperHellingerDist μy
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ G (y_k k)))) atTop (𝓝 0) := by
  intro G μy
  have hG_meas := measurable_eulerianObsOfInit hf htObs xObs
  have hΓ : ((γ ^ 2) • (1 : Matrix (Fin J) (Fin J) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hγ)
  have hcov : ∀ y', covMisfitPotential ((γ ^ 2) • (1 : Matrix (Fin J) (Fin J) ℝ)) G y' =
      ProbabilityTheory.gaussianMisfitPotential γ G y' := fun y' ↦ funext
    (covMisfitPotential_smul_one_eq_gaussianMisfitPotential hγ G y')
  obtain ⟨⟨hZ_pos, hZ_le⟩, hprob, hhell⟩ :=
    hellinger_tendsto_covMisfitPotential (μ₀ := μ₀) hΓ hG_meas.aemeasurable y hy
  rw [hcov y] at hZ_pos hZ_le hprob
  have hhell' : Tendsto (fun k ↦ paperHellingerDist μy
      (ProbabilityTheory.gibbsPosterior μ₀
        (ProbabilityTheory.gaussianMisfitPotential γ G (y_k k)))) atTop (𝓝 0) := by
    simpa only [μy, G, hcov] using hhell
  have hq : Continuous (fun z : EuclideanSpace ℝ (Fin J) ↦ ‖y - z‖ ^ 2 / (2 * γ ^ 2)) :=
    ((continuous_norm.comp (continuous_const.sub continuous_id)).pow 2).div_const _
  have hΦ_meas : AEMeasurable (ProbabilityTheory.gaussianMisfitPotential γ G y) μ₀ := by
    simpa only [ProbabilityTheory.gaussianMisfitPotential_def, Function.comp_def] using
      hq.measurable.comp_aemeasurable hG_meas.aemeasurable
  have hΦ_int : Integrable (fun u ↦ Real.exp (-ProbabilityTheory.gaussianMisfitPotential γ G y u))
      μ₀ := by
    refine (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.comp continuous_neg).measurable.comp_aemeasurable
        hΦ_meas).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact ProbabilityTheory.gaussianMisfitPotential_nonneg γ G y u
  obtain ⟨-, -, hac, hrn⟩ := bayes_gibbsPosterior_rnDeriv hΦ_meas hΦ_int
  exact ⟨⟨hZ_pos, hZ_le⟩, hprob, hac, hrn, hhell'⟩

/-- **Asymptotic $O(\varepsilon)$ Eulerian posterior error bound outside `largeShockSet`
(`main.tex:1520-1529`, repaired)**: for uniformly convex $C^2$ flux `f`, there exists a constant
`C > 0` depending only on `(J, γ, μ₀, G, y)` (independent of `ε`, `v_n`, and `δ`) such that for
every `ε > 0`, if for `μ₀`-a.e. `u : BV1D` the observation points `(xObs j, tObs j)` lie outside
`largeShockSet ε T v` and the approximations `v_n n u` converge in $L^1_{\mathrm{loc}}(\mathbb{R})$
with uniform a.e. lower Oleĭnik bounds (`δ n u → 0`), then
`∀ᶠ n in atTop, paperHellingerDist (μ_n n) μ ≤ C * ε`. -/
theorem bayesian_posterior_approx_eulerian_of_oleinik {J : ℕ} {μ₀ : Measure BV1D}
    [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : γ ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {t₀ T : ℝ} (ht₀ : 0 < t₀) {tObs : Fin J → ℝ} (htObs : ∀ j, tObs j ∈ Icc t₀ T)
    (xObs : Fin J → ℝ) (y : EuclideanSpace ℝ (Fin J)) :
    let hf_loc : LocallyLipschitz f := (hf.of_le (by norm_num)).locallyLipschitz
    let G := eulerianObsOfInit hf_loc tObs xObs
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε →
      ∀ {v_n : ℕ → BV1D → ℝ → ℝ → ℝ} {δ : ℕ → BV1D → ℝ},
      (∀ n, AEMeasurable
        (fun u : BV1D ↦ WithLp.toLp 2 (fun j ↦ essRightTrace (v_n n u (tObs j)) (xObs j))) μ₀) →
      (∀ᵐ (u : BV1D) ∂μ₀, ∃ (v : ℝ → ℝ → ℝ) (c : ℝ), 0 < c ∧
        (∀ s ∈ Icc (-(TauCeti.totalVariationOn volume ⊤ (u : ℝ → ℝ)).toReal)
          (TauCeti.totalVariationOn volume ⊤ (u : ℝ → ℝ)).toReal, c ≤ deriv (deriv f) s) ∧
        IsKruzkovEntropySolution1D f (u : ℝ → ℝ) v ∧
        (∀ j, (xObs j, tObs j) ∉ largeShockSet ε T v) ∧
        (∀ n j, IsJumpContinuous (v_n n u (tObs j))) ∧
        (∀ n j, HasLowerOleinikBoundAe (1 / (c * tObs j)) (v_n n u (tObs j)) (δ n u)) ∧
        Tendsto (fun n ↦ δ n u) atTop (𝓝 0) ∧
        ∀ j, ∀ K : Set ℝ, IsCompact K →
          Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n u (tObs j) x - v (tObs j) x) 1
            (volume.restrict K)) atTop (𝓝 0)) →
      let G_n : ℕ → BV1D → EuclideanSpace ℝ (Fin J) :=
        fun n u ↦ WithLp.toLp 2 (fun j ↦ essRightTrace (v_n n u (tObs j)) (xObs j))
      ∀ᶠ n in atTop, paperHellingerDist
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y))
        (ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ G y)) ≤ C * ε := by
  intro hf_loc G
  have htObs_nn : ∀ j, 0 ≤ tObs j := fun j ↦ ht₀.le.trans (htObs j).1
  have hG_meas := measurable_eulerianObsOfInit hf_loc htObs_nn xObs
  set Γ : Matrix (Fin J) (Fin J) ℝ := (γ ^ 2) • (1 : Matrix (Fin J) (Fin J) ℝ)
  have hΓ : Γ.PosDef := Matrix.PosDef.one.smul (sq_pos_of_ne_zero hγ)
  obtain ⟨L₁, hL₁⟩ := lipschitzWith_exp_neg_quadForm hΓ.inv (c := 1 / 4) (by positivity)
  obtain ⟨L₂, hL₂⟩ := lipschitzWith_exp_neg_quadForm hΓ.inv (c := 1 / 2) (by positivity)
  have hcov : ∀ H : BV1D → EuclideanSpace ℝ (Fin J),
      covMisfitPotential Γ H y = ProbabilityTheory.gaussianMisfitPotential γ H y :=
    fun H ↦ funext (covMisfitPotential_smul_one_eq_gaussianMisfitPotential hγ H y)
  set Φ : BV1D → ℝ := ProbabilityTheory.gaussianMisfitPotential γ G y
  have hq : Continuous (fun z : EuclideanSpace ℝ (Fin J) ↦ ‖y - z‖ ^ 2 / (2 * γ ^ 2)) :=
    ((continuous_norm.comp (continuous_const.sub continuous_id)).pow 2).div_const _
  have hΦ_meas : AEMeasurable Φ μ₀ := by
    simpa only [Φ, ProbabilityTheory.gaussianMisfitPotential_def, Function.comp_def] using
      hq.measurable.comp_aemeasurable hG_meas.aemeasurable
  have hL : Integrable (fun u ↦ Real.exp (-Φ u)) μ₀ := by
    refine (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.comp continuous_neg).measurable.comp_aemeasurable
        hΦ_meas).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact ProbabilityTheory.gaussianMisfitPotential_nonneg γ G y u
  set Z : ℝ := ProbabilityTheory.gibbsPartition μ₀ Φ
  have hZ : 0 < Z := ProbabilityTheory.gibbsPartition_pos hL
  set C₀ : ℝ := ((√Z)⁻¹ * (L₁ : ℝ) + (L₂ : ℝ) / Z) * √(J : ℝ)
  set C : ℝ := 2 * C₀ + 1
  have hC_pos : 0 < C := by dsimp only [C, C₀]; positivity
  refine ⟨C, hC_pos, fun {ε} hε {v_n δ} hGn_meas happrox ↦ ?_⟩
  intro G_n
  set Φ_n : ℕ → BV1D → ℝ := fun n ↦ ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y
  have hΦn_meas : ∀ n, AEMeasurable (Φ_n n) μ₀ := fun n ↦ by
    simpa only [Φ_n, ProbabilityTheory.gaussianMisfitPotential_def, Function.comp_def] using
      hq.measurable.comp_aemeasurable (hGn_meas n)
  have hLn : ∀ n, Integrable (fun u ↦ Real.exp (-Φ_n n u)) μ₀ := fun n ↦ by
    refine (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.comp continuous_neg).measurable.comp_aemeasurable
        (hΦn_meas n)).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact ProbabilityTheory.gaussianMisfitPotential_nonneg γ (G_n n) y u
  have hpt_ev : ∀ᵐ u ∂μ₀, ∀ᶠ n in atTop, ‖G u - G_n n u‖ ≤ √(J : ℝ) * ((3 / 2 : ℝ) * ε) := by
    filter_upwards [happrox] with u ⟨v, c, hc, hf'', hv, hshock, hvn_jc, hvn_ol, hδ, hl1⟩
    obtain ⟨hu_memLp, hu_bd⟩ := ae_abs_le_totalVariationOn_of_memBV u
    have hcoord_ev : ∀ j : Fin J, ∀ᶠ n in atTop,
        |eulerianObsOfInit hf_loc tObs xObs u j - essRightTrace (v_n n u (tObs j)) (xObs j)| ≤
          (3 / 2 : ℝ) * ε := fun j ↦ by
      have ht_pos : 0 < tObs j := ht₀.trans_le (htObs j).1
      set M_u : ℝ := (TauCeti.totalVariationOn volume ⊤ (u : ℝ → ℝ)).toReal
      set vtilde := laxOleinikCanonicalSol (convexFluxExtension f M_u) M_u (u : ℝ → ℝ)
      have hv₀_loc := hu_memLp.locallyIntegrable le_top
      have hvtilde_sol := isKruzkovEntropySolution1D_laxOleinik_convexFluxExtension hf
        ENNReal.toReal_nonneg hc hf'' hv₀_loc hu_bd
      have hv_ae : v (tObs j) =ᵐ[volume] vtilde (tObs j) :=
        kruzkov1D_uniqueness_ae_locLip hf_loc hu_memLp hvtilde_sol hv ht_pos.le
      have hol := hasLowerOleinikBound_laxOleinikCanonicalSol_extension hf
        ENNReal.toReal_nonneg hc hf'' hv₀_loc hu_bd ht_pos
      have hv_jc : IsJumpContinuous (vtilde (tObs j)) := hol.isJumpContinuous
      have hr_eq : eulerianObsOfInit hf_loc tObs xObs u j =
          rightLimit (vtilde (tObs j)) (xObs j) :=
        (eulerianObsOfInit_eq_of_sol hf_loc xObs hv ht_pos.le).trans
          ((essRightTrace_congr_ae hv_ae (xObs j)).trans
            (essRightTrace_eq_rightLimit hv_jc (xObs j)))
      have hrl_le : rightLimit (vtilde (tObs j)) (xObs j) ≤
          leftLimit (vtilde (tObs j)) (xObs j) :=
        hol.hasLowerOleinikBoundAe.rightLimit_le_leftLimit hv_jc (xObs j)
      have hjump_le : leftLimit (vtilde (tObs j)) (xObs j) -
          rightLimit (vtilde (tObs j)) (xObs j) ≤ ε := by
        have hns := hshock j
        rw [mem_largeShockSet_iff, not_and, not_lt] at hns
        have h1 := hns ⟨ht_pos.le, (htObs j).2⟩
        rw [essRightTrace_congr_ae hv_ae (xObs j), essLeftTrace_congr_ae hv_ae (xObs j),
          essRightTrace_eq_rightLimit hv_jc (xObs j),
          essLeftTrace_eq_leftLimit hv_jc (xObs j)] at h1
        linarith [(abs_le.mp h1).1]
      set c' : ℝ := 1 / (c * tObs j)
      have hc'_nn : 0 ≤ c' := by dsimp only [c']; positivity
      have hh_ev : ∀ᶠ h : ℝ in 𝓝[>] 0,
          0 < h ∧ c' * h < ε / 16 ∧
          |h⁻¹ * (∫ y in (xObs j)..(xObs j + h), vtilde (tObs j) y) -
            rightLimit (vtilde (tObs j)) (xObs j)| < ε / 16 ∧
          |h⁻¹ * (∫ y in (xObs j - h)..(xObs j), vtilde (tObs j) y) -
            leftLimit (vtilde (tObs j)) (xObs j)| < ε / 16 := by
        have hI : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ c' * h < ε / 16 := by
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (ε / 16) / (c' + 1) by positivity)]
            with h ⟨hh0, hh1⟩
          refine ⟨hh0, ?_⟩
          have hlt := (mul_lt_mul_of_pos_left hh1 (by positivity : 0 < c' + 1)).trans_eq
            (mul_div_cancel₀ (ε / 16) (by positivity))
          nlinarith
        have hR := (tendsto_inv_mul_intervalIntegral_add_nhdsGT hv_jc.locallyIntegrable
          (hv_jc.tendsto_rightLimit (xObs j))).eventually
          (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 16))
        have hL := (tendsto_inv_mul_intervalIntegral_sub_nhdsGT hv_jc.locallyIntegrable
          (hv_jc.tendsto_leftLimit (xObs j))).eventually
          (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 16))
        filter_upwards [hI, hR, hL] with h hh hr hl
        simpa only [Metric.mem_ball, Real.dist_eq] using ⟨hh.1, hh.2, hr, hl⟩
      have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      obtain ⟨h, hh_pos, hch_lt, hR_close, hL_close⟩ := hh_ev.exists
      have hl1_rep : ∀ K : Set ℝ, IsCompact K →
          Tendsto (fun n ↦ eLpNorm (fun x ↦ v_n n u (tObs j) x - vtilde (tObs j) x) 1
            (volume.restrict K)) atTop (𝓝 0) := fun K hK ↦
        (hl1 j K hK).congr fun n ↦ eLpNorm_congr_ae
          (ae_restrict_of_ae (hv_ae.mono fun x hx ↦ by rw [hx]))
      have hnR := (tendsto_inv_mul_intervalIntegral_add_of_tendsto_l1 hh_pos hv_jc.locallyIntegrable
        (fun n ↦ (hvn_jc n j).locallyIntegrable) hl1_rep
        (tendsto_const_nhds (x := xObs j))).eventually
        (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 16))
      have hnL := (tendsto_inv_mul_intervalIntegral_sub_of_tendsto_l1 hh_pos hv_jc.locallyIntegrable
        (fun n ↦ (hvn_jc n j).locallyIntegrable) hl1_rep
        (tendsto_const_nhds (x := xObs j))).eventually
        (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 16))
      have hnδ := hδ.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 16))
      filter_upwards [hnR, hnL, hnδ] with n hnr hnl hn_delta
      simp only [Real.dist_eq, sub_zero] at hnr hnl hn_delta
      rw [hr_eq, essRightTrace_eq_rightLimit (hvn_jc n j) (xObs j)]
      have hlo := (hvn_ol n j).avg_sub_le_rightLimit hc'_nn hh_pos (hvn_jc n j).locallyIntegrable
        ((hvn_jc n j).tendsto_rightLimit (xObs j))
      have hrl_n := (hvn_ol n j).rightLimit_sub_leftLimit_le (hvn_jc n j) (xObs j)
      have hhi := (hvn_ol n j).leftLimit_le_avg_add hc'_nn hh_pos (hvn_jc n j).locallyIntegrable
        ((hvn_jc n j).tendsto_leftLimit (xObs j))
      rw [abs_le]; constructor
      · linarith [(abs_lt.mp hL_close).2, (abs_lt.mp hnl).2, (abs_lt.mp hn_delta).2]
      · linarith [(abs_lt.mp hR_close).1, (abs_lt.mp hnr).1, (abs_lt.mp hn_delta).2, hrl_le]
    filter_upwards [eventually_all.mpr hcoord_ev] with n hn
    have hdiff : G u - G_n n u = WithLp.toLp 2 (fun j ↦
        eulerianObsOfInit hf_loc tObs xObs u j - essRightTrace (v_n n u (tObs j)) (xObs j)) := by
      ext j; rfl
    rw [hdiff]
    exact norm_toLp_le_sqrt_card_mul (by positivity) hn
  set B₁ : ℝ := (L₁ : ℝ) * (√(J : ℝ) * ((3 / 2 : ℝ) * ε))
  set B₂ : ℝ := (L₂ : ℝ) * (√(J : ℝ) * ((3 / 2 : ℝ) * ε))
  have hB₁_nn : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  let d_n : ℕ → BV1D → ℝ := fun n u ↦
    max ((Real.exp (-Φ u / 2) - Real.exp (-Φ_n n u / 2)) ^ 2 - B₁ ^ 2) 0
  let e_n : ℕ → BV1D → ℝ := fun n u ↦
    max (|Real.exp (-Φ u) - Real.exp (-Φ_n n u)| - B₂) 0
  have hd_asm : ∀ n, AEStronglyMeasurable (d_n n) μ₀ := fun n ↦
    ((((Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2)) (by fun_prop)
      hΦ_meas.aestronglyMeasurable).sub
      (Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2)) (by fun_prop)
        (hΦn_meas n).aestronglyMeasurable)).pow 2).sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const
  have he_asm : ∀ n, AEStronglyMeasurable (e_n n) μ₀ := fun n ↦
    ((((Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x)) (by fun_prop)
      hΦ_meas.aestronglyMeasurable).sub
      (Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x)) (by fun_prop)
        (hΦn_meas n).aestronglyMeasurable)).norm).sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const
  have hd_bd : ∀ n u, ‖d_n n u‖ ≤ 1 := fun n u ↦ by
    have hnn : 0 ≤ d_n n u := le_max_right _ _
    rw [Real.norm_of_nonneg hnn]
    have h1 : Real.exp (-Φ u / 2) ≤ 1 := Real.exp_le_one_iff.mpr
      (by linarith [ProbabilityTheory.gaussianMisfitPotential_nonneg γ G y u])
    have h2 : Real.exp (-Φ_n n u / 2) ≤ 1 := Real.exp_le_one_iff.mpr
      (by linarith [ProbabilityTheory.gaussianMisfitPotential_nonneg γ (G_n n) y u])
    have hsq : (Real.exp (-Φ u / 2) - Real.exp (-Φ_n n u / 2)) ^ 2 ≤ 1 := by
      nlinarith [Real.exp_pos (-Φ u / 2), Real.exp_pos (-Φ_n n u / 2)]
    exact max_le (by nlinarith) zero_le_one
  have he_bd : ∀ n u, ‖e_n n u‖ ≤ 1 := fun n u ↦ by
    have hnn : 0 ≤ e_n n u := le_max_right _ _
    rw [Real.norm_of_nonneg hnn]
    have h1 : Real.exp (-Φ u) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (ProbabilityTheory.gaussianMisfitPotential_nonneg γ G y u))
    have h2 : Real.exp (-Φ_n n u) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (ProbabilityTheory.gaussianMisfitPotential_nonneg γ (G_n n) y u))
    have habs : |Real.exp (-Φ u) - Real.exp (-Φ_n n u)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Real.exp_pos (-Φ u), Real.exp_pos (-Φ_n n u)],
        by linarith [Real.exp_pos (-Φ u), Real.exp_pos (-Φ_n n u)]⟩
    exact max_le (by linarith [hB₂_nn]) zero_le_one
  have hde_zero : ∀ᵐ u ∂μ₀,
      Tendsto (fun n ↦ d_n n u) atTop (𝓝 0) ∧ Tendsto (fun n ↦ e_n n u) atTop (𝓝 0) := by
    filter_upwards [hpt_ev] with u hu_ev
    refine ⟨tendsto_const_nhds.congr' (hu_ev.mono fun n hn ↦ ?_),
      tendsto_const_nhds.congr' (hu_ev.mono fun n hn ↦ ?_)⟩
    · have heq1 : -Φ u / 2 =
          -(1 / 4 : ℝ) * inner ℝ (y - G u) (Matrix.toEuclideanLin Γ⁻¹ (y - G u)) := by
        dsimp only [Φ]; rw [← hcov G, covMisfitPotential_apply]; ring
      have heq2 : -Φ_n n u / 2 =
          -(1 / 4 : ℝ) * inner ℝ (y - G_n n u) (Matrix.toEuclideanLin Γ⁻¹ (y - G_n n u)) := by
        dsimp only [Φ_n]; rw [← hcov (G_n n), covMisfitPotential_apply]; ring
      have hd := hL₁.dist_le_mul (y - G u) (y - G_n n u)
      rw [Real.dist_eq, dist_eq_norm, show (y - G u) - (y - G_n n u) = -(G u - G_n n u) by abel,
        norm_neg, ← heq1, ← heq2] at hd
      have hle : |Real.exp (-Φ u / 2) - Real.exp (-Φ_n n u / 2)| ≤ B₁ :=
        hd.trans (mul_le_mul_of_nonneg_left hn L₁.coe_nonneg)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [sq_abs] at hsq
      exact (max_eq_right (sub_nonpos.mpr hsq)).symm
    · have heq1 : -Φ u =
          -(1 / 2 : ℝ) * inner ℝ (y - G u) (Matrix.toEuclideanLin Γ⁻¹ (y - G u)) := by
        dsimp only [Φ]; rw [← hcov G, covMisfitPotential_apply]; ring
      have heq2 : -Φ_n n u =
          -(1 / 2 : ℝ) * inner ℝ (y - G_n n u) (Matrix.toEuclideanLin Γ⁻¹ (y - G_n n u)) := by
        dsimp only [Φ_n]; rw [← hcov (G_n n), covMisfitPotential_apply]; ring
      have hd := hL₂.dist_le_mul (y - G u) (y - G_n n u)
      rw [Real.dist_eq, dist_eq_norm, show (y - G u) - (y - G_n n u) = -(G u - G_n n u) by abel,
        norm_neg, ← heq1, ← heq2] at hd
      have hle : |Real.exp (-Φ u) - Real.exp (-Φ_n n u)| ≤ B₂ :=
        hd.trans (mul_le_mul_of_nonneg_left hn L₂.coe_nonneg)
      exact (max_eq_right (sub_nonpos.mpr hle)).symm
  have hd_lim : Tendsto (fun n ↦ ∫ u, d_n n u ∂μ₀) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : BV1D, (0 : ℝ) ∂μ₀ by simp]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hd_asm (integrable_const 1)
      (fun n ↦ ae_of_all _ (hd_bd n)) (hde_zero.mono fun _ h ↦ h.1)
  have he_lim : Tendsto (fun n ↦ ∫ u, e_n n u ∂μ₀) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : BV1D, (0 : ℝ) ∂μ₀ by simp]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) he_asm (integrable_const 1)
      (fun n ↦ ae_of_all _ (he_bd n)) (hde_zero.mono fun _ h ↦ h.2)
  set η_I : ℝ := (ε * √Z / 4) ^ 2
  set η_Z : ℝ := ε * Z / 4
  filter_upwards [hd_lim.eventually (Iio_mem_nhds (show 0 < η_I by dsimp only [η_I]; positivity)),
    he_lim.eventually (Iio_mem_nhds (show 0 < η_Z by dsimp only [η_Z]; positivity))] with n hdn hen
  have hd_int : Integrable (d_n n) μ₀ :=
    (integrable_const (1 : ℝ)).mono' (hd_asm n) (ae_of_all _ (hd_bd n))
  have he_int : Integrable (e_n n) μ₀ :=
    (integrable_const (1 : ℝ)).mono' (he_asm n) (ae_of_all _ (he_bd n))
  have hf_sq_int : Integrable (fun u ↦ (Real.exp (-Φ u / 2) - Real.exp (-Φ_n n u / 2)) ^ 2) μ₀ := by
    refine (integrable_const (1 : ℝ)).mono'
      (((Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2)) (by fun_prop)
        hΦ_meas.aestronglyMeasurable).sub
        (Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2)) (by fun_prop)
          (hΦn_meas n).aestronglyMeasurable)).pow 2) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : Real.exp (-Φ u / 2) ≤ 1 := Real.exp_le_one_iff.mpr
      (by linarith [ProbabilityTheory.gaussianMisfitPotential_nonneg γ G y u])
    have h2 : Real.exp (-Φ_n n u / 2) ≤ 1 := Real.exp_le_one_iff.mpr
      (by linarith [ProbabilityTheory.gaussianMisfitPotential_nonneg γ (G_n n) y u])
    nlinarith [Real.exp_pos (-Φ u / 2), Real.exp_pos (-Φ_n n u / 2)]
  have hI_bd : ∫ u, (Real.exp (-Φ u / 2) - Real.exp (-Φ_n n u / 2)) ^ 2 ∂μ₀ ≤ B₁ ^ 2 + η_I := by
    have hm := integral_mono hf_sq_int ((integrable_const (B₁ ^ 2)).add hd_int) fun u ↦ by
      rw [Pi.add_apply]; linarith [le_max_left ((Real.exp (-Φ u / 2) -
        Real.exp (-Φ_n n u / 2)) ^ 2 - B₁ ^ 2) 0]
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (integrable_const _) hd_int, integral_const, probReal_univ, one_smul] at hm
    linarith [mem_Iio.mp hdn]
  have hsqrt_I : √(∫ u, (Real.exp (-Φ u / 2) - Real.exp (-Φ_n n u / 2)) ^ 2 ∂μ₀) ≤
      B₁ + ε * √Z / 4 := by
    have hsqrt_add : √(B₁ ^ 2 + η_I) ≤ B₁ + ε * √Z / 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      dsimp only [η_I]; nlinarith [mul_nonneg hB₁_nn (show 0 ≤ ε * √Z / 4 by positivity)]
    exact (Real.sqrt_le_sqrt hI_bd).trans hsqrt_add
  have hZ_bd : |Z - ProbabilityTheory.gibbsPartition μ₀ (Φ_n n)| ≤ B₂ + η_Z := by
    dsimp only [Z]
    rw [ProbabilityTheory.gibbsPartition_eq_integral,
      ProbabilityTheory.gibbsPartition_eq_integral, ← integral_sub hL (hLn n)]
    have hm := integral_mono (hL.sub (hLn n)).abs ((integrable_const B₂).add he_int) fun u ↦ by
      rw [Pi.add_apply]; dsimp only [Pi.sub_apply]
      linarith [le_max_left (|Real.exp (-Φ u) - Real.exp (-Φ_n n u)| - B₂) 0]
    dsimp only [Pi.add_apply, Pi.sub_apply] at hm
    rw [integral_add (integrable_const _) he_int, integral_const, probReal_univ, one_smul] at hm
    exact abs_integral_le_integral_abs.trans (hm.trans (by linarith [mem_Iio.mp hen]))
  have hmain := paperHellingerDist_gibbsPosterior_le_of_l2 hΦ_meas (hΦn_meas n) hL (hLn n)
  rw [paperHellingerDist_comm]
  have hsZ_ne : √Z ≠ 0 := (Real.sqrt_pos.mpr hZ).ne'
  have hZ_ne : Z ≠ 0 := hZ.ne'
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  calc paperHellingerDist (ProbabilityTheory.gibbsPosterior μ₀ Φ)
        (ProbabilityTheory.gibbsPosterior μ₀ (Φ_n n))
      ≤ (√Z)⁻¹ * √(∫ u, (Real.exp (-Φ u / 2) - Real.exp (-Φ_n n u / 2)) ^ 2 ∂μ₀) +
          |Z - ProbabilityTheory.gibbsPartition μ₀ (Φ_n n)| / Z := hmain
    _ ≤ (√Z)⁻¹ * (B₁ + ε * √Z / 4) + (B₂ + η_Z) / Z :=
        add_le_add (mul_le_mul_of_nonneg_left hsqrt_I (by positivity))
          (div_le_div_of_nonneg_right hZ_bd hZ.le)
    _ = ((3 / 2 : ℝ) * C₀ + 1 / 2) * ε := by
        dsimp only [B₁, B₂, η_Z, C₀]
        field_simp [hsZ_ne, hZ_ne]; ring
    _ ≤ C * ε := by
        dsimp only [C]
        nlinarith

end EulerianWellPosednessAndApprox

/-! ### Section 2: Remark 4.15 — Ball-Evaluation Eulerian BIP (`ballEvalObs`) -/

section BallEvaluationBIP

/-- **Ball-evaluation posterior Hellinger convergence rate for initial-field recovery
(Remark 4.15, `main.tex:1567-1581`)**: for *any* locally Lipschitz (not necessarily convex) flux
`f`, `ballEvalObs` yields an $O(\psi(n))$ Hellinger convergence rate under $L^1(\mathbb{R})$
approximations `∫ x, |u₀ u x - u₀_n n u x| ≤ ψ n`. -/
theorem bayesian_posterior_rate_ballEval_init {X : Type*} {J : ℕ} [MeasurableSpace X]
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : γ ≠ 0)
    (y : EuclideanSpace ℝ (Fin J)) {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {tObs : Fin J → ℝ} (htObs : ∀ j, 0 ≤ tObs j) (xObs : Fin J → ℝ) (r : ℝ)
    {u₀ : X → ℝ → ℝ} {u₀_n : ℕ → X → ℝ → ℝ}
    {v : X → ℝ → ℝ → ℝ} {v_n : ℕ → X → ℝ → ℝ → ℝ}
    (hG_meas : AEMeasurable (fun u ↦ WithLp.toLp 2 (fun j ↦
      ballEvalObs xObs r (v u (tObs j)) j)) μ₀)
    (hGn_meas : ∀ n, AEMeasurable (fun u ↦ WithLp.toLp 2 (fun j ↦
      ballEvalObs xObs r (v_n n u (tObs j)) j)) μ₀)
    {ψ : ℕ → ℝ} (hψ_nn : ∀ n, 0 ≤ ψ n) (hψ : Tendsto ψ atTop (𝓝 0))
    (hsol : ∀ n, ∀ᵐ u ∂μ₀,
      MemLp (u₀ u) ∞ volume ∧ Integrable (u₀ u) volume ∧
      MemLp (u₀_n n u) ∞ volume ∧ Integrable (u₀_n n u) volume ∧
      IsKruzkovEntropySolution1D f (u₀ u) (v u) ∧
      IsKruzkovEntropySolution1D f (u₀_n n u) (v_n n u) ∧
      ∫ x : ℝ, |u₀ u x - u₀_n n u x| ≤ ψ n) :
    let G : X → EuclideanSpace ℝ (Fin J) :=
      fun u ↦ WithLp.toLp 2 (fun j ↦ ballEvalObs xObs r (v u (tObs j)) j)
    let G_n : ℕ → X → EuclideanSpace ℝ (Fin J) :=
      fun n u ↦ WithLp.toLp 2 (fun j ↦ ballEvalObs xObs r (v_n n u (tObs j)) j)
    ∃ C > 0, ∀ n, paperHellingerDist
      (ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y))
      (ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y)) ≤
        C * ψ n := by
  intro G G_n
  have hbd : ∀ n, ∀ᵐ u ∂μ₀, ‖G u - G_n n u‖ ≤ √(J : ℝ) * ψ n := fun n ↦ by
    filter_upwards [hsol n] with u ⟨hu_lp, hu_i, hun_lp, hun_i, hv_s, hvn_s, hl1⟩
    have hv_int : ∀ j, Integrable (v u (tObs j)) volume := fun j ↦ by
      obtain ⟨hsub, -⟩ := kruzkov1D_l1_contraction_locLip hf hu_lp (memLp_top_const 0)
        hv_s (TauCeti.PDE.isKruzkovEntropySolution1D_const f 0) (by simpa using hu_i) (htObs j)
      simpa using hsub
    have hvn_int : ∀ j, Integrable (v_n n u (tObs j)) volume := fun j ↦ by
      obtain ⟨hsub, -⟩ := kruzkov1D_l1_contraction_locLip hf hun_lp (memLp_top_const 0)
        hvn_s (TauCeti.PDE.isKruzkovEntropySolution1D_const f 0) (by simpa using hun_i) (htObs j)
      simpa using hsub
    have hdiff : G u - G_n n u = WithLp.toLp 2 (fun j ↦
        ballEvalObs xObs r (v u (tObs j)) j - ballEvalObs xObs r (v_n n u (tObs j)) j) := by
      ext j; rfl
    rw [hdiff]
    refine norm_toLp_le_sqrt_card_mul (hψ_nn n) fun j ↦ ?_
    obtain ⟨-, hcontr⟩ := kruzkov1D_l1_contraction_locLip hf hu_lp hun_lp hv_s hvn_s
      (hu_i.sub hun_i) (htObs j)
    exact (abs_ballEvalObs_sub_le xObs r (hv_int j) (hvn_int j) j).trans (hcontr.trans hl1)
  obtain ⟨C, hC_pos, hrate, -⟩ := hellinger_rate_gaussianMisfit_of_l2_bound hγ y hG_meas hGn_meas
    (W := fun _ ↦ √(J : ℝ)) (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) (integrable_const _)
    hψ_nn hψ hbd
  exact ⟨C, hC_pos, hrate⟩

/-- **Ball-evaluation posterior Hellinger convergence rate for non-convex flux recovery
(Remark 4.15, `main.tex:1567-1581`)**: for fixed initial datum `v₀ : BV1D` and unknown locally
Lipschitz (not necessarily convex) fluxes `f_param u` approximated in Lipschitz seminorm by
`LipschitzWith (ε_n n u) (f_param u - f_n n u)` with `(ε_n n u : ℝ) ≤ ψ n`, Lucier's $L^1$ flux
stability yields an $O(\psi(n))$ Hellinger convergence rate. -/
theorem bayesian_posterior_rate_ballEval_flux {X : Type*} {J : ℕ} [MeasurableSpace X]
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : γ ≠ 0)
    (y : EuclideanSpace ℝ (Fin J)) (v₀ : BV1D) {T : ℝ} (hT : 0 ≤ T)
    {tObs : Fin J → ℝ} (htObs : ∀ j, tObs j ∈ Icc 0 T) (xObs : Fin J → ℝ) (r : ℝ)
    {f_param : X → ℝ → ℝ} {f_n : ℕ → X → ℝ → ℝ} {ε_n : ℕ → X → ℝ≥0}
    {v : X → ℝ → ℝ → ℝ} {v_n : ℕ → X → ℝ → ℝ → ℝ}
    (hG_meas : AEMeasurable (fun u ↦ WithLp.toLp 2 (fun j ↦
      ballEvalObs xObs r (v u (tObs j)) j)) μ₀)
    (hGn_meas : ∀ n, AEMeasurable (fun u ↦ WithLp.toLp 2 (fun j ↦
      ballEvalObs xObs r (v_n n u (tObs j)) j)) μ₀)
    {ψ : ℕ → ℝ} (hψ_nn : ∀ n, 0 ≤ ψ n) (hψ : Tendsto ψ atTop (𝓝 0))
    (hsol : ∀ n, ∀ᵐ u ∂μ₀,
      LocallyLipschitz (f_param u) ∧ LocallyLipschitz (f_n n u) ∧
      LipschitzWith (ε_n n u) (fun s ↦ f_param u s - f_n n u s) ∧
      ((ε_n n u : ℝ) ≤ ψ n) ∧
      IsKruzkovEntropySolution1D (f_param u) (v₀ : ℝ → ℝ) (v u) ∧
      IsKruzkovEntropySolution1D (f_n n u) (v₀ : ℝ → ℝ) (v_n n u)) :
    let G : X → EuclideanSpace ℝ (Fin J) :=
      fun u ↦ WithLp.toLp 2 (fun j ↦ ballEvalObs xObs r (v u (tObs j)) j)
    let G_n : ℕ → X → EuclideanSpace ℝ (Fin J) :=
      fun n u ↦ WithLp.toLp 2 (fun j ↦ ballEvalObs xObs r (v_n n u (tObs j)) j)
    ∃ C > 0, ∀ n, paperHellingerDist
      (ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y))
      (ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y)) ≤
        C * ψ n := by
  intro G G_n
  obtain ⟨hv₀_lp, -⟩ := ae_abs_le_totalVariationOn_of_memBV v₀
  have hv₀_int : Integrable (v₀ : ℝ → ℝ) volume :=
    integrableOn_univ.mp (by simpa only [TopologicalSpace.Opens.coe_top] using v₀.integrableOn)
  set V : ℝ := (TauCeti.totalVariationOn volume ⊤ v₀).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have htv_v₀ : TauCeti.totalVariationOn volume ⊤ (v₀ : ℝ → ℝ) ≤ ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal v₀.totalVariationOn_lt_top.ne).ge
  have hbd : ∀ n, ∀ᵐ u ∂μ₀, ‖G u - G_n n u‖ ≤ (√(J : ℝ) * (V * T)) * ψ n := fun n ↦ by
    filter_upwards [hsol n] with u ⟨hf_u, hfn_u, hdiff_lip, hε_le, hv_s, hvn_s⟩
    have hv_int : ∀ j, Integrable (v u (tObs j)) volume := fun j ↦ by
      obtain ⟨hsub, -⟩ := kruzkov1D_l1_contraction_locLip hf_u hv₀_lp (memLp_top_const 0)
        hv_s (TauCeti.PDE.isKruzkovEntropySolution1D_const (f_param u) 0)
        (by simpa using hv₀_int) (htObs j).1
      simpa using hsub
    have hvn_int : ∀ j, Integrable (v_n n u (tObs j)) volume := fun j ↦ by
      obtain ⟨hsub, -⟩ := kruzkov1D_l1_contraction_locLip hfn_u hv₀_lp (memLp_top_const 0)
        hvn_s (TauCeti.PDE.isKruzkovEntropySolution1D_const (f_n n u) 0)
        (by simpa using hv₀_int) (htObs j).1
      simpa using hsub
    have hdiff : G u - G_n n u = WithLp.toLp 2 (fun j ↦
        ballEvalObs xObs r (v u (tObs j)) j - ballEvalObs xObs r (v_n n u (tObs j)) j) := by
      ext j; rfl
    rw [hdiff]
    refine (norm_toLp_le_sqrt_card_mul (mul_nonneg (mul_nonneg hV_nn hT) (hψ_nn n))
      fun j ↦ ?_).trans_eq (by ring)
    obtain ⟨-, hluc⟩ := kruzkov1D_lucier_l1_stability_sameInit hf_u hfn_u hv₀_lp hv_s hvn_s
      hV_nn htv_v₀ hdiff_lip (htObs j).1
    have hprod : ((ε_n n u : ℝ) * V) * tObs j ≤ V * T * ψ n := by
      calc ((ε_n n u : ℝ) * V) * tObs j
          ≤ (ψ n * V) * T :=
            mul_le_mul (mul_le_mul_of_nonneg_right hε_le hV_nn) (htObs j).2
              (htObs j).1 (mul_nonneg (hψ_nn n) hV_nn)
        _ = V * T * ψ n := by ring
    exact (abs_ballEvalObs_sub_le xObs r (hv_int j) (hvn_int j) j).trans (hluc.trans hprod)
  obtain ⟨C, hC_pos, hrate, -⟩ := hellinger_rate_gaussianMisfit_of_l2_bound hγ y hG_meas hGn_meas
    (W := fun _ ↦ √(J : ℝ) * (V * T)) (ae_of_all _ fun _ ↦ by positivity) (integrable_const _)
    hψ_nn hψ hbd
  exact ⟨C, hC_pos, hrate⟩

end BallEvaluationBIP

end Papers.arxiv_2307_14536
