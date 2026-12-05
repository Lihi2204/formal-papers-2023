module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Bahrouni, Hlel Missaoui, Hichem
   Ounaies, "On the fractional Musielak-Sobolev spaces in R d : Embedding results &
   applications", arXiv:2302.09073, https://arxiv.org/abs/2302.09073, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128284. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09073.WeightedSpace

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Whole-Space Compact Embeddings of the Weighted Space $\mathbb{E}$

Uniform exterior tail control (`Claim` in Section 4.1, `main.tex:911-973`) and whole-space compact
embeddings `Theorem \ref{comp1}` (`\mathbb{E} \hookrightarrow L^{\widehat{G}_x}(\mathbb{R}^d)`) and
`Theorem \ref{compact}` (`\mathbb{E} \hookrightarrow L^{\widehat{A}_x}(\mathbb{R}^d)` under `(G_1)`
or `(G_2)`) from Section 4 of Bahrouni--Missaoui--Ounaies (`arXiv:2302.09073v1`).

## Main declarations

* `weightedDiagEmbeddingCLM`, `thm_comp1_claim`,
  `tendsto_weightedDiagEmbeddingCLM_of_weak_tendsto_of_bdd`, `thm_comp1`
* `weightedSubcriticalEmbeddingCLM`,
  `tendsto_weightedSubcriticalEmbeddingCLM_of_weak_tendsto_of_bdd`, `thm_compact`

## Source correspondence

Formalizes `Theorem \ref{comp1}` and `Theorem \ref{compact}` (`main.tex:339-364`, `897-1059`).

## Formalization Notes

* `Theorem \ref{comp1}` and `Theorem \ref{compact}` inherit `(A_1)`, `(\mathcal{B}_f)`, and
  `s * g^+ < d` from `Theorem \ref{thm2}` and `Theorem \ref{thm1}`.
-/

namespace Papers.arxiv_2302_09073

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

noncomputable section
public section

/-! ### 1. `Theorem \ref{comp1}`: compact embedding into $L^{\widehat{G}_x}(\mathbb{R}^d)$ -/

private lemma isCompactOperator_of_seq_precompact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F)
    (hseq : ∀ u : ℕ → E, (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) →
      ∃ u₀ : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 (T u₀))) :
    IsCompactOperator T := by
  change IsCompactOperator T.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one]
  refine IsSeqCompact.isCompact fun y hy ↦ ?_
  have hex : ∀ k : ℕ, ∃ u : E,
      u ∈ Metric.closedBall 0 1 ∧ dist (T u) (y k) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨z, ⟨u, hu, rfl⟩, hzy⟩ := Metric.mem_closure_iff.1 (hy k) (1 / ((k : ℝ) + 1))
      (by positivity)
    exact ⟨u, hu, by simpa [dist_comm] using hzy⟩
  choose u hu_ball hu_dist using hex
  obtain ⟨u₀, φ, hφ, hlim⟩ := hseq u ⟨1, fun k ↦ by simpa [dist_zero_right] using hu_ball k⟩
  refine ⟨T u₀, isClosed_closure.mem_of_tendsto hlim
    (Eventually.of_forall fun k ↦ subset_closure ⟨u (φ k), hu_ball (φ k), rfl⟩), φ, hφ, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have htri : ∀ k, dist (y (φ k)) (T u₀) ≤
      1 / ((φ k : ℝ) + 1) + dist (T (u (φ k))) (T u₀) := fun k ↦ by
    have h1 : dist (y (φ k)) (T (u (φ k))) ≤ 1 / ((φ k : ℝ) + 1) := by
      rw [dist_comm]; exact (hu_dist (φ k)).le
    exact (dist_triangle (y (φ k)) (T (u (φ k))) (T u₀)).trans (add_le_add h1 le_rfl)
  refine squeeze_zero (fun _ ↦ dist_nonneg) htri ?_
  have h1 : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have h2 : Tendsto (fun k ↦ dist (T (u (φ k))) (T u₀)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hlim
  simpa only [add_zero] using h1.add h2

private lemma tendsto_zero_of_subseq_tendsto_zero {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    (hsub : ∀ ns : ℕ → ℕ, StrictMono ns →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ a (ns (φ j))) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  choose m hm_ge hm_eps using hex
  let ns : ℕ → ℕ := fun k ↦ Nat.rec (m 0) (fun _ prev ↦ m (prev + 1)) k
  have hns_mono : StrictMono ns :=
    strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (hm_ge (ns j + 1))
  have hns_eps : ∀ k, ε ≤ a (ns k) := fun k ↦ by
    cases k with
    | zero =>
      have := hm_eps 0
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn _)] at this
    | succ j =>
      have := hm_eps (ns j + 1)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn _)] at this
  obtain ⟨φ, _, hlim⟩ := hsub ns hns_mono
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hlim ε hε
  have hlt := hJ J le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn _)] at hlt
  exact hlt.not_ge (hns_eps (φ J))

private lemma simonenkoUpper_mono_nonneg {p q x y : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    simonenkoUpper p q x ≤ simonenkoUpper p q y := by
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [simonenkoUpper_of_le_one hp hpq hx (hxy.trans hy1),
      simonenkoUpper_of_le_one hp hpq (hx.trans hxy) hy1]
    exact Real.rpow_le_rpow hx hxy hp.le
  · rw [simonenkoUpper_of_one_le hpq hy1.le]
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [simonenkoUpper_of_le_one hp hpq hx hx1]
      exact (Real.rpow_le_one hx hx1 hp.le).trans
        (Real.one_le_rpow hy1.le (hp.trans_le hpq).le)
    · rw [simonenkoUpper_of_one_le hpq hx1.le]
      exact Real.rpow_le_rpow hx hxy (hp.trans_le hpq).le

private lemma memGenMusielakOrlicz_diagTrace_volume_of_weighted {d : ℕ} {s : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {V₀ : ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    [Fact (IsGenNFunction (weightedDiagNFunction V G))]
    (hV₁ : AssumesV1 V V₀)
    (u : WeightedFractionalMusielakSobolev d s G V) :
    MemGenMusielakOrlicz (diagTrace G) u volume ∧
      musielakLuxemburgNorm (diagTrace G) u volume ≤ max 1 V₀⁻¹ * ‖u‖ := by
  obtain ⟨hm, hbd⟩ := memGenMusielakOrlicz_diagTrace_of_weighted hV₁ u
  have hm_vol : MemGenMusielakOrlicz (diagTrace G) u volume := by
    simpa [Measure.restrict_univ] using hm
  refine ⟨hm_vol, ?_⟩
  have hbd_vol : musielakLuxemburgNorm (diagTrace G) u volume ≤
      max 1 V₀⁻¹ * u.weightedSubspaceNorm := by
    simpa [musielakLuxemburgNorm_def, Measure.restrict_univ] using hbd
  exact hbd_vol.trans (mul_le_mul_of_nonneg_left u.weightedSubspaceNorm_le_norm
    (zero_le_one.trans (le_max_left _ _)))

/-- Continuous linear whole-space diagonal embedding
`\mathbb{E} →L[ℝ] L^{\widehat{G}_x}(\mathbb{R}^d)` under `(V_1)`. -/
def weightedDiagEmbeddingCLM {d : ℕ} {s : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {V₀ : ℝ}
    [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
    [hVG : Fact (IsGenNFunction (weightedDiagNFunction V G))]
    (hV₁ : AssumesV1 V V₀) :
    WeightedFractionalMusielakSobolev d s G V →L[ℝ]
      MusielakOrliczSpace ℝ (diagTrace G) volume :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦
         (memGenMusielakOrlicz_diagTrace_volume_of_weighted hV₁ u).1.toMusielakOrliczSpace u
       map_add' := fun u v ↦ by
         apply MusielakOrliczSpace.ext
         have h_add : ⇑(u + v) =ᵐ[volume] ⇑u + ⇑v := by
           simpa [Measure.restrict_univ] using WeightedFractionalMusielakSobolev.coeFn_add u v
         filter_upwards [
           MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
             (memGenMusielakOrlicz_diagTrace_volume_of_weighted hV₁ (u + v)).1,
           h_add,
           MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
             (memGenMusielakOrlicz_diagTrace_volume_of_weighted hV₁ u).1,
           MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
             (memGenMusielakOrlicz_diagTrace_volume_of_weighted hV₁ v).1,
           MusielakOrliczSpace.coeFn_add
             ((memGenMusielakOrlicz_diagTrace_volume_of_weighted hV₁ u).1.toMusielakOrliczSpace u)
             ((memGenMusielakOrlicz_diagTrace_volume_of_weighted hV₁ v).1.toMusielakOrliczSpace v)]
           with x h1 h2 h3 h4 h5
         rw [h1, h2, h5, Pi.add_apply, Pi.add_apply, h3, h4]
       map_smul' := fun c u ↦ by
         apply MusielakOrliczSpace.ext
         have h_sm : ⇑(c • u) =ᵐ[volume] c • ⇑u := by
           simpa [Measure.restrict_univ] using WeightedFractionalMusielakSobolev.coeFn_smul c u
         filter_upwards [
           MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
             (memGenMusielakOrlicz_diagTrace_volume_of_weighted hV₁ (c • u)).1,
           h_sm,
           MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
             (memGenMusielakOrlicz_diagTrace_volume_of_weighted hV₁ u).1,
           MusielakOrliczSpace.coeFn_smul c
             ((memGenMusielakOrlicz_diagTrace_volume_of_weighted hV₁ u).1.toMusielakOrliczSpace u)]
           with x h1 h2 h3 h4
         rw [RingHom.id_apply, h1, h2, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
           smul_eq_mul, h3] } :
      WeightedFractionalMusielakSobolev d s G V →ₗ[ℝ]
        MusielakOrliczSpace ℝ (diagTrace G) volume)
    (max 1 V₀⁻¹) fun u ↦ by
      change ‖(memGenMusielakOrlicz_diagTrace_volume_of_weighted hV₁ u).1.toMusielakOrliczSpace u‖ ≤
        max 1 V₀⁻¹ * ‖u‖
      rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace]
      exact (memGenMusielakOrlicz_diagTrace_volume_of_weighted hV₁ u).2

theorem coeFn_weightedDiagEmbeddingCLM {d : ℕ} {s : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {V₀ : ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    [Fact (IsGenNFunction (weightedDiagNFunction V G))]
    (hV₁ : AssumesV1 V V₀)
    (u : WeightedFractionalMusielakSobolev d s G V) :
    (weightedDiagEmbeddingCLM hV₁ u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑u :=
  MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
    (memGenMusielakOrlicz_diagTrace_volume_of_weighted hV₁ u).1

/-- `Claim` in the proof of `Theorem \ref{comp1}` (`main.tex:911-973`): for any norm-bounded
sequence `u_n` in `\mathbb{E}` and any `ε > 0`, there exists a ball radius `r > 0` such that
`∫_{B_r(0)^c} \widehat{G}_x(u_n(x)) dx < ε` uniformly for all `n`. -/
theorem thm_comp1_claim {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV : AssumesV12 V V₀)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    {u : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    (hbdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ n,
      ∫ x in (Metric.ball 0 r)ᶜ,
        diagTrace (twoPointNFunctionOfDensity a) x ‖u n x‖ ∂volume < ε := by
  obtain ⟨M, hM⟩ := hbdd
  let G := twoPointNFunctionOfDensity a
  let Φstar := fun x ↦ fracSobolevConjugate d s (diagTrace G x)
  have hΦstar_gen := isGenNFunction_fracConjugate_univ h hs_hi
  let _hΦstar_fact : Fact (IsGenNFunction Φstar) := ⟨hΦstar_gen⟩
  have hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂ := by
    obtain ⟨h1, h2, h3⟩ := assumesBf_iff.1 hbf
    exact uniformUnitBoundsOn_iff.2 ⟨h1, h2, fun p _ ↦ h3 p.1 (mem_univ _) p.2 (mem_univ _)⟩
  have hC₂_pos : 0 < C₂ := hb.1.trans_le hb.2.1
  let M_pos : ℝ := max 1 M
  have hM_pos : 0 < M_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu_le : ∀ n, ‖u n‖ ≤ M_pos := fun n ↦ (hM n).trans (le_max_right _ _)
  -- Uniform weighted modular bound from Lemma \ref{lem33}
  let K_V : ℝ := max 1 (simonenkoUpper gMinus gPlus M_pos)
  have hKV_pos : 0 < K_V := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hV_mod : ∀ n, Integrable (fun x ↦ V x * diagTrace G x ‖u n x‖) volume ∧
      ∫ x, V x * diagTrace G x ‖u n x‖ ∂volume ≤ K_V := fun n ↦ by
    have hi_r := integrable_of_memGenMusielakOrlicz
      (isGenNFunction_weightedDiagNFunction h.isGenNFunction_univ hV.1)
      (hasUniformScalingBounds_weightedDiag h hV.1)
      (MusielakOrliczSpace.memGenMusielakOrlicz (u n).toWeightedOrlicz)
    have hi : Integrable (fun x ↦ V x * diagTrace G x ‖u n x‖) volume := by
      simpa [Measure.restrict_univ, WeightedFractionalMusielakSobolev.coeFn_def,
        weightedDiagNFunction_apply] using hi_r
    refine ⟨hi, ((lem33 h hV.1 (u n)).2.trans ?_).trans (le_max_right _ _)⟩
    exact simonenkoUpper_mono_nonneg h.hg_pos h.hg_le (u n).weightedSubspaceNorm_nonneg
      ((u n).weightedSubspaceNorm_le_norm.trans (hu_le n))
  -- Uniform critical conjugate modular bound from Theorem \ref{thm1}(1) and Lemma \ref{lem2}(3)
  let T_sob := toFractionalMusielakSobolevCLM (d := d) (s := s) (G := G) hV.1
  let T_crit := criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1
  have hsc_star := h.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi
  have hℓstar : 0 < fracSobolevConjugateExp d s gMinus :=
    fracSobolevConjugateExp_pos h.hs0 h.hg_pos h.hs_lo
  have hℓm_star : fracSobolevConjugateExp d s gMinus ≤ fracSobolevConjugateExp d s gPlus :=
    fracSobolevConjugateExp_mono h.hs0 h.hg_pos h.hg_le hs_hi
  let R_star : ℝ := ‖T_crit‖ * ‖T_sob‖ * M_pos
  have hR_star_nn : 0 ≤ R_star := by positivity
  let K_star : ℝ := max 1 (simonenkoUpper (fracSobolevConjugateExp d s gMinus)
    (fracSobolevConjugateExp d s gPlus) R_star)
  have hK_star_pos : 0 < K_star := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hstar_mod : ∀ n, Integrable (fun x ↦ Φstar x ‖u n x‖) volume ∧
      ∫ x, Φstar x ‖u n x‖ ∂volume ≤ K_star := fun n ↦ by
    let z := T_crit (T_sob (u n))
    have hi_z := integrable_of_memGenMusielakOrlicz hΦstar_gen hsc_star
      (MusielakOrliczSpace.memGenMusielakOrlicz z)
    have hae_z : (z : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑(u n) := by
      have h1 := coeFn_criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 (T_sob (u n))
      have h2 : ⇑(T_sob (u n)) =ᵐ[volume] ⇑(u n) := by
        simpa [Measure.restrict_univ] using coeFn_toFractionalMusielakSobolevCLM hV.1 (u n)
      exact h1.trans h2
    have hae_fn : (fun x ↦ Φstar x ‖z x‖) =ᵐ[volume] fun x ↦ Φstar x ‖u n x‖ :=
      hae_z.mono fun x hx ↦ by dsimp only; rw [hx]
    have hnorm_z : ‖z‖ ≤ R_star := by
      calc ‖T_crit (T_sob (u n))‖ ≤ ‖T_crit‖ * ‖T_sob (u n)‖ := T_crit.le_opNorm _
        _ ≤ ‖T_crit‖ * (‖T_sob‖ * ‖u n‖) :=
            mul_le_mul_of_nonneg_left (T_sob.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖T_crit‖ * (‖T_sob‖ * M_pos) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu_le n) (norm_nonneg _))
              (norm_nonneg _)
        _ = R_star := by ring
    refine ⟨hi_z.congr hae_fn, ?_⟩
    rw [← integral_congr_ae hae_fn, ← musielakIntegral_def]
    exact ((MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm hℓstar hℓm_star
      hsc_star z).trans (simonenkoUpper_mono_nonneg hℓstar hℓm_star (norm_nonneg z)
      hnorm_z)).trans (le_max_right _ _)
  -- Slow growth \widehat{G}_x ≺≺ \widehat{G}_x^* on ℝ^d
  have hdt := h.hasUniformScalingBounds_univ.diagTrace_univ.fracDonaldsonTrudingerOn
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi
  have hK₀ := h.hasUniformScalingBounds_univ.diagTrace_univ.uniformFracDTZeroBoundOn
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi hb.diagTrace_univ
  have hsg_G :=
    h.hasUniformScalingBounds_univ.diagTrace_univ.essentialSlowGrowthOn_fracSobolevConjugate
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le h.hs_lo h.hg_crit
    hb.diagTrace_univ hdt hK₀
  obtain ⟨T, hT_nn, hT_bd⟩ := hsg_G 1 zero_lt_one (ε / (4 * K_star)) (by positivity)
  -- Threshold L for {V ≥ L} vs {V < L}
  let L : ℝ := 4 * K_V / ε + 1
  have hL_pos : 0 < L := by positivity
  have hKV_div_L : K_V / L ≤ ε / 4 := by
    have h1 : 4 * K_V / ε < L := by dsimp [L]; linarith
    have h2 : 4 * K_V < L * ε := (div_lt_iff₀ hε).1 h1
    exact (div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 4)).2 (by linarith)
  -- Measure decay of B_k := (ball 0 (k + 1))ᶜ ∩ {V < L} via dominated convergence
  let E_L : Set (EuclideanSpace ℝ (Fin d)) := {x | V x < L}
  have hEL_meas : MeasurableSet E_L := measurableSet_lt hV.1.1 measurable_const
  have hEL_fin : volume E_L < ∞ := hV.2 L hL_pos
  let B_seq : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ (Metric.ball 0 ((k : ℝ) + 1))ᶜ ∩ E_L
  have hB_meas : ∀ k, MeasurableSet (B_seq k) :=
    fun k ↦ measurableSet_ball.compl.inter hEL_meas
  have hvol_tend : Tendsto (fun k ↦ volume.real (B_seq k)) atTop (𝓝 0) := by
    have heq_int : ∀ k, volume.real (B_seq k) =
        ∫ x, (B_seq k).indicator (fun _ ↦ (1 : ℝ)) x ∂volume := fun k ↦ by
      rw [integral_indicator (hB_meas k), setIntegral_const, smul_eq_mul, mul_one]
    simp_rw [heq_int]
    have hdom_int : Integrable (E_L.indicator fun _ ↦ (1 : ℝ)) volume :=
      (integrableOn_const hEL_fin.ne).integrable_indicator hEL_meas
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun k ↦ (B_seq k).indicator fun _ ↦ (1 : ℝ))
      (f := fun _ ↦ (0 : ℝ))
      (E_L.indicator fun _ ↦ (1 : ℝ))
      (fun k ↦ aestronglyMeasurable_const.indicator (hB_meas k))
      hdom_int
      (fun k ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ B_seq k
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx.2, norm_one]
        · rw [Set.indicator_of_notMem hx, norm_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (Eventually.of_forall fun x ↦ by
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖x‖
        refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_
        have hmem_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1) := by
          rw [Metric.mem_ball, dist_zero_right]
          have : (k₀ : ℝ) ≤ k := Nat.cast_le.2 hk
          linarith
        have hnot : x ∉ B_seq k := fun hmem ↦ hmem.1 hmem_ball
        exact Set.indicator_of_notMem hnot _)
    simpa using hlim
  let M_T : ℝ := C₂ * simonenkoUpper gMinus gPlus T + 1
  have hMT_pos : 0 < M_T :=
    add_pos_of_nonneg_of_pos (mul_nonneg hC₂_pos.le (simonenkoUpper_nonneg _ _ hT_nn)) zero_lt_one
  obtain ⟨k₀, hk₀⟩ := (hvol_tend.eventually (Iio_mem_nhds (show 0 < ε / (4 * M_T) by
    positivity))).exists
  let r : ℝ := (k₀ : ℝ) + 1
  refine ⟨r, by positivity, fun n ↦ ?_⟩
  have hu_diag_int : Integrable (fun x ↦ diagTrace G x ‖u n x‖) volume := by
    have hi := integrable_of_memGenMusielakOrlicz h.isGenNFunction_univ.diagTrace
      h.hasUniformScalingBounds_univ.diagTrace_univ
      (MusielakOrliczSpace.memGenMusielakOrlicz (weightedDiagEmbeddingCLM hV.1 (u n)))
    exact hi.congr ((coeFn_weightedDiagEmbeddingCLM hV.1 (u n)).mono fun x hx ↦ by
      dsimp only; rw [hx])
  -- Pointwise bound on (ball 0 r)ᶜ without splitting sets!
  have hpt_compl : ∀ x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
      diagTrace G x ‖u n x‖ ≤
        L⁻¹ * (V x * diagTrace G x ‖u n x‖) +
        (B_seq k₀).indicator (fun _ ↦ M_T) x +
        (ε / (4 * K_star)) * Φstar x ‖u n x‖ := fun x hx_compl ↦ by
    have hG_nn : 0 ≤ diagTrace G x ‖u n x‖ :=
      (h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg _
    have hstar_nn : 0 ≤ Φstar x ‖u n x‖ := (hΦstar_gen.isNFunction x).nonneg _
    have hV_term_nn : 0 ≤ L⁻¹ * (V x * diagTrace G x ‖u n x‖) :=
      mul_nonneg (inv_nonneg.2 hL_pos.le) (mul_nonneg (hV.1.pos x).le hG_nn)
    have hB_term_nn : 0 ≤ (B_seq k₀).indicator (fun _ ↦ M_T) x :=
      Set.indicator_nonneg (fun _ _ ↦ hMT_pos.le) x
    have hS_term_nn : 0 ≤ (ε / (4 * K_star)) * Φstar x ‖u n x‖ :=
      mul_nonneg (by positivity) hstar_nn
    by_cases hVx : L ≤ V x
    · have h1 : diagTrace G x ‖u n x‖ ≤ L⁻¹ * (V x * diagTrace G x ‖u n x‖) := by
        have := mul_le_mul_of_nonneg_right hVx hG_nn
        exact (le_inv_mul_iff₀ hL_pos).2 (by linarith)
      linarith
    · push Not at hVx
      have hxB : x ∈ B_seq k₀ := ⟨hx_compl, hVx⟩
      rcases le_or_gt T ‖u n x‖ with hTu | hTu
      · have hsg_pt := hT_bd x (mem_univ x) ‖u n x‖ (by rwa [abs_norm])
        rw [one_mul] at hsg_pt
        linarith
      · have h1 : diagTrace G x ‖u n x‖ ≤ diagTrace G x T :=
          (h.isGenNFunction_univ.diagTrace.isNFunction x).strictMonoOn_Ici.monotoneOn
            (norm_nonneg _) hT_nn hTu.le
        have h2 : diagTrace G x T ≤ C₂ * simonenkoUpper gMinus gPlus T := by
          simpa [abs_of_nonneg hT_nn] using
            (h.hasUniformScalingBounds_univ.diagTrace_univ.sandwich_of_unitBounds
              h.isGenNFunction_univ.diagTrace hb.diagTrace_univ (mem_univ x) T).2
        have h3 : diagTrace G x ‖u n x‖ ≤ (B_seq k₀).indicator (fun _ ↦ M_T) x := by
          rw [Set.indicator_of_mem hxB]
          change diagTrace G x ‖u n x‖ ≤ C₂ * simonenkoUpper gMinus gPlus T + 1
          linarith
        linarith
  have hB_fin_k₀ : volume (B_seq k₀) < ∞ :=
    (measure_mono inter_subset_right).trans_lt hEL_fin
  have hB_ind_int : Integrable (fun x ↦ (B_seq k₀).indicator (fun _ ↦ M_T) x) volume :=
    (integrableOn_const hB_fin_k₀.ne).integrable_indicator (hB_meas k₀)
  have hmaj_int : Integrable (fun x ↦ L⁻¹ * (V x * diagTrace G x ‖u n x‖) +
      (B_seq k₀).indicator (fun _ ↦ M_T) x +
      (ε / (4 * K_star)) * Φstar x ‖u n x‖) volume :=
    (((hV_mod n).1.const_mul L⁻¹).add hB_ind_int).add ((hstar_mod n).1.const_mul _)
  have hset_le := setIntegral_mono_on hu_diag_int.integrableOn hmaj_int.integrableOn
    measurableSet_ball.compl hpt_compl
  have hset_maj : ∫ x in (Metric.ball 0 r)ᶜ,
      (L⁻¹ * (V x * diagTrace G x ‖u n x‖) +
        (B_seq k₀).indicator (fun _ ↦ M_T) x +
        (ε / (4 * K_star)) * Φstar x ‖u n x‖) ∂volume ≤
      ∫ x, (L⁻¹ * (V x * diagTrace G x ‖u n x‖) +
        (B_seq k₀).indicator (fun _ ↦ M_T) x +
        (ε / (4 * K_star)) * Φstar x ‖u n x‖) ∂volume :=
    setIntegral_le_integral hmaj_int (Eventually.of_forall fun x ↦ by
      have hG_nn := (h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg ‖u n x‖
      have hstar_nn := (hΦstar_gen.isNFunction x).nonneg ‖u n x‖
      exact add_nonneg (add_nonneg
        (mul_nonneg (inv_nonneg.2 hL_pos.le) (mul_nonneg (hV.1.pos x).le hG_nn))
        (Set.indicator_nonneg (fun _ _ ↦ hMT_pos.le) x))
        (mul_nonneg (by positivity) hstar_nn))
  have hmaj_eval : ∫ x, (L⁻¹ * (V x * diagTrace G x ‖u n x‖) +
      (B_seq k₀).indicator (fun _ ↦ M_T) x +
      (ε / (4 * K_star)) * Φstar x ‖u n x‖) ∂volume < ε := by
    have hf1 : Integrable (fun x ↦ L⁻¹ * (V x * diagTrace G x ‖u n x‖)) volume :=
      (hV_mod n).1.const_mul L⁻¹
    have hf12 : Integrable (fun x ↦ L⁻¹ * (V x * diagTrace G x ‖u n x‖) +
        (B_seq k₀).indicator (fun _ ↦ M_T) x) volume :=
      hf1.add hB_ind_int
    have hf3 : Integrable (fun x ↦ (ε / (4 * K_star)) * Φstar x ‖u n x‖) volume :=
      (hstar_mod n).1.const_mul (ε / (4 * K_star))
    rw [integral_add hf12 hf3, integral_add hf1 hB_ind_int,
      integral_const_mul, integral_const_mul,
      show (fun x ↦ (B_seq k₀).indicator (fun _ ↦ M_T) x) =
        (B_seq k₀).indicator (fun _ ↦ M_T) from rfl,
      integral_indicator (hB_meas k₀), setIntegral_const, smul_eq_mul]
    have h1 : L⁻¹ * ∫ x, V x * diagTrace G x ‖u n x‖ ∂volume ≤ ε / 4 := by
      have hle := mul_le_mul_of_nonneg_left (hV_mod n).2 (inv_nonneg.2 hL_pos.le)
      exact hle.trans ((inv_mul_eq_div L K_V).le.trans hKV_div_L)
    have h2 : volume.real (B_seq k₀) * M_T < ε / 4 := by
      have := mul_lt_mul_of_pos_right hk₀ hMT_pos
      calc volume.real (B_seq k₀) * M_T < (ε / (4 * M_T)) * M_T := this
        _ = ε / 4 := by field_simp [hMT_pos.ne']
    have h3 : (ε / (4 * K_star)) * ∫ x, Φstar x ‖u n x‖ ∂volume ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_left (hstar_mod n).2 (by positivity : 0 ≤ ε / (4 * K_star))
      calc (ε / (4 * K_star)) * ∫ x, Φstar x ‖u n x‖ ∂volume
          ≤ (ε / (4 * K_star)) * K_star := this
        _ = ε / 4 := by field_simp [hK_star_pos.ne']
    linarith
  exact (hset_le.trans hset_maj).trans_lt hmaj_eval

/-- Weak-to-strong convergence in `Theorem \ref{comp1}` (`main.tex:899-980`): every norm-bounded
sequence `u_n ⇀ u₀` in `\mathbb{E}` converges strongly to `u₀` in `L^{\widehat{G}_x}(\mathbb{R}^d)`.
-/
theorem tendsto_weightedDiagEmbeddingCLM_of_weak_tendsto_of_bdd {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV : AssumesV12 V V₀)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    {u : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    {u₀ : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    (hbdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ
        (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) (u n))
      atTop (𝓝 (toWeakSpace ℝ
        (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) u₀))) :
    Tendsto (fun n ↦ weightedDiagEmbeddingCLM hV.1 (u n)) atTop
      (𝓝 (weightedDiagEmbeddingCLM hV.1 u₀)) := by
  obtain ⟨M, hM⟩ := hbdd
  let G := twoPointNFunctionOfDensity a
  let T_G := weightedDiagEmbeddingCLM (d := d) (s := s) (G := G) hV.1
  let w : ℕ → WeightedFractionalMusielakSobolev d s G V := fun n ↦ u n - u₀
  have hw_bdd : ∃ M' : ℝ, ∀ n, ‖w n‖ ≤ M' :=
    ⟨M + ‖u₀‖, fun n ↦ (norm_sub_le (u n) u₀).trans (add_le_add (hM n) le_rfl)⟩
  have hw_weak0 : Tendsto (fun n ↦ toWeakSpace ℝ
      (WeightedFractionalMusielakSobolev d s G V) (w n)) atTop
      (𝓝 (toWeakSpace ℝ (WeightedFractionalMusielakSobolev d s G V) 0)) := by
    have hsub := hw.sub_const
      (toWeakSpace ℝ (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) u₀)
    rw [sub_self, ← (toWeakSpace ℝ
      (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V)).map_zero] at hsub
    exact hsub.congr fun n ↦ ((toWeakSpace ℝ
      (WeightedFractionalMusielakSobolev d s G V)).map_sub (u n) u₀).symm
  have hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂ := by
    obtain ⟨h1, h2, h3⟩ := assumesBf_iff.1 hbf
    exact uniformUnitBoundsOn_iff.2 ⟨h1, h2, fun p _ ↦ h3 p.1 (mem_univ _) p.2 (mem_univ _)⟩
  have hdt := h.hasUniformScalingBounds_univ.diagTrace_univ.fracDonaldsonTrudingerOn
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi
  have hK₀ := h.hasUniformScalingBounds_univ.diagTrace_univ.uniformFracDTZeroBoundOn
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi hb.diagTrace_univ
  have hsg_G :=
    h.hasUniformScalingBounds_univ.diagTrace_univ.essentialSlowGrowthOn_fracSobolevConjugate
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le h.hs_lo h.hg_crit
    hb.diagTrace_univ hdt hK₀
  -- Local ball convergence ∫_{ball 0 r} \widehat{G}_x ‖w n x‖ → 0 for every r > 0
  have hball_lim : ∀ r > 0, Tendsto (fun n ↦
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, diagTrace G x ‖w n x‖ ∂volume)
      atTop (𝓝 0) := fun r hr ↦ by
    rcases d with _ | d'
    · exact absurd h.hd_pos (lt_irrefl 0)
    let Br : Set (EuclideanSpace ℝ (Fin (d' + 1))) := Metric.ball 0 r
    have hBr_bdd : Bornology.IsBounded Br := Metric.isBounded_ball
    have hBr_lip : Br.IsLipschitzDomain (EuclideanSpace ℝ (Fin d')) :=
      Metric.isLipschitzDomain_ball_euclideanSpace 0 r
    obtain ⟨T_Br, _, hT_Br_coe, hT_Br_seq⟩ := thm2_bounded_compact_embedding hBr_bdd hBr_lip h
      hs_hi hbf (ha1.mono (subset_univ Br)) (hsg_G.mono (subset_univ Br))
    let S_r : WeightedFractionalMusielakSobolev (d' + 1) s G V →L[ℝ]
        MusielakOrliczSpace ℝ (diagTrace G) (volume.restrict Br) :=
      T_Br.comp ((FractionalMusielakSobolev.restrict (subset_univ Br)).comp
        (toFractionalMusielakSobolevCLM hV.1))
    have hSr_weak : Tendsto (fun n ↦
        toWeakSpace ℝ (MusielakOrliczSpace ℝ (diagTrace G) (volume.restrict Br)) (S_r (w n)))
        atTop (𝓝 (toWeakSpace ℝ _ 0)) := by
      have hmap : ∀ z, WeakSpace.map S_r (toWeakSpace ℝ _ z) = toWeakSpace ℝ _ (S_r z) :=
        fun _ ↦ rfl
      have hc := ((WeakSpace.map S_r).continuous.tendsto (toWeakSpace ℝ _ 0)).comp hw_weak0
      simpa only [Function.comp_def, hmap, map_zero] using hc
    have hSr_coe : ∀ z, (S_r z : EuclideanSpace ℝ (Fin (d' + 1)) → ℝ) =ᵐ[volume.restrict Br]
        ⇑z := fun z ↦ by
      have h1 := hT_Br_coe ((FractionalMusielakSobolev.restrict (subset_univ Br))
        (toFractionalMusielakSobolevCLM hV.1 z))
      have h2 := FractionalMusielakSobolev.coeFn_restrict (subset_univ Br)
        (toFractionalMusielakSobolevCLM hV.1 z)
      have h3 : ∀ᵐ x ∂volume.restrict Br,
          (toFractionalMusielakSobolevCLM hV.1 z) x = z x :=
        (coeFn_toFractionalMusielakSobolevCLM hV.1 z).filter_mono
          (ae_mono (Measure.restrict_mono (subset_univ Br) le_rfl))
      exact h1.trans (h2.trans h3)
    have hSr_int_eq : ∀ n, ∫ x in Br, diagTrace G x ‖w n x‖ ∂volume =
        musielakIntegral (diagTrace G) (S_r (w n)) (volume.restrict Br) := fun n ↦ by
      rw [musielakIntegral_def]
      exact integral_congr_ae ((hSr_coe (w n)).symm.mono fun x hx ↦ by dsimp only; rw [hx])
    refine Tendsto.congr (fun n ↦ (hSr_int_eq n).symm) ?_
    refine tendsto_zero_of_subseq_tendsto_zero
      (fun n ↦ musielakIntegral_nonneg h.isGenNFunction_univ.diagTrace _ _) fun ns hns ↦ ?_
    obtain ⟨M', hM'⟩ := hw_bdd
    let u_restr : ℕ → FractionalMusielakSobolev (d' + 1) s G Br := fun k ↦
      (FractionalMusielakSobolev.restrict (subset_univ Br))
        (toFractionalMusielakSobolevCLM hV.1 (w (ns k)))
    have hu_restr_bdd : ∃ R₀ : ℝ, ∀ k, ‖u_restr k‖ ≤ R₀ :=
      ⟨‖toFractionalMusielakSobolevCLM (d := d' + 1) (s := s) (G := G) hV.1‖ * M', fun k ↦ by
        refine (FractionalMusielakSobolev.norm_restrict_le (subset_univ Br) _).trans ?_
        exact ((toFractionalMusielakSobolevCLM hV.1).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hM' (ns k)) (norm_nonneg _))⟩
    obtain ⟨u_lim, φ, hφ, hlim_strong⟩ := hT_Br_seq u_restr hu_restr_bdd
    have hz0 : T_Br u_lim = 0 := by
      have : IsFiniteMeasure (volume.restrict Br) := ⟨by simpa using hBr_bdd.measure_lt_top⟩
      apply MusielakOrliczSpace.dualityCLM_injective
      ext v
      rw [map_zero, zero_apply]
      let Λ : StrongDual ℝ (MusielakOrliczSpace ℝ (diagTrace G) (volume.restrict Br)) :=
        (MusielakOrliczSpace.dualityPairing (E := ℝ) (Φ := diagTrace G)
          (μ := volume.restrict Br)).flip v
      have hΛ_weak : Tendsto (fun j ↦ Λ (S_r (w (ns (φ j))))) atTop (𝓝 0) := by
        have hc : Continuous (fun q :
            WeakSpace ℝ (MusielakOrliczSpace ℝ (diagTrace G) (volume.restrict Br)) ↦
            (topDualPairing ℝ (MusielakOrliczSpace ℝ (diagTrace G) (volume.restrict Br))).flip
              q Λ) := WeakBilin.eval_continuous _ Λ
        have h1 := ((hc.tendsto (toWeakSpace ℝ _ 0)).comp hSr_weak).comp
          (hns.comp hφ).tendsto_atTop
        change Tendsto (fun j ↦ Λ (S_r (w (ns (φ j))))) atTop (𝓝 (Λ 0)) at h1
        rwa [map_zero] at h1
      have hΛ_strong : Tendsto (fun j ↦ Λ (S_r (w (ns (φ j))))) atTop (𝓝 (Λ (T_Br u_lim))) :=
        (Λ.continuous.tendsto (T_Br u_lim)).comp hlim_strong
      exact tendsto_nhds_unique hΛ_strong hΛ_weak
    rw [hz0] at hlim_strong
    refine ⟨φ, hφ, ?_⟩
    have hnorm0 : Tendsto (fun j ↦ ‖T_Br (u_restr (φ j))‖) atTop (𝓝 0) := by
      simpa only [sub_zero] using tendsto_iff_norm_sub_tendsto_zero.1 hlim_strong
    exact (MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero
      h.hg_pos h.hg_le h.hasUniformScalingBounds_univ.diagTrace_univ
      (fun j ↦ T_Br (u_restr (φ j)))).1 hnorm0
  -- Combine interior ball convergence + exterior tail claim
  rw [tendsto_iff_norm_sub_tendsto_zero,
    MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero h.hg_pos h.hg_le
      h.hasUniformScalingBounds_univ.diagTrace_univ]
  have hmod_eq : ∀ n, musielakIntegral (diagTrace G) (T_G (u n) - T_G u₀) volume =
      ∫ x, diagTrace G x ‖w n x‖ ∂volume := fun n ↦ by
    rw [← map_sub, musielakIntegral_def]
    exact integral_congr_ae ((coeFn_weightedDiagEmbeddingCLM hV.1 (w n)).mono fun x hx ↦ by
      dsimp only; rw [hx])
  refine Tendsto.congr (fun n ↦ (hmod_eq n).symm) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, htail⟩ := thm_comp1_claim h hs_hi hbf ha1 hV hw_bdd (half_pos hε)
  filter_upwards [(hball_lim r hr).eventually (Iio_mem_nhds (half_pos hε))] with n hn_ball
  have hw_int : Integrable (fun x ↦ diagTrace G x ‖w n x‖) volume := by
    have hi := integrable_of_memGenMusielakOrlicz h.isGenNFunction_univ.diagTrace
      h.hasUniformScalingBounds_univ.diagTrace_univ
      (MusielakOrliczSpace.memGenMusielakOrlicz (T_G (w n)))
    exact hi.congr ((coeFn_weightedDiagEmbeddingCLM hV.1 (w n)).mono fun x hx ↦ by
      dsimp only; rw [hx])
  have hsplit := integral_add_compl (s := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)
    measurableSet_ball hw_int
  have hnn : 0 ≤ ∫ x, diagTrace G x ‖w n x‖ ∂volume :=
    integral_nonneg fun x ↦ (h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, ← hsplit]
  linarith [htail n]

/-- `Theorem \ref{comp1}` (`main.tex:339-341`, proved at `main.tex:898-980`): under `(g_1)-(g_5)`,
`(\mathcal{B}_f)`, `(A_1)`, `s * g^+ < d`, and `(V_1)-(V_2)`, the embedding
`\mathbb{E} ↪ L^{\widehat{G}_x}(\mathbb{R}^d)` is injective and compact. -/
theorem thm_comp1 {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV : AssumesV12 V V₀)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))] :
    let T := weightedDiagEmbeddingCLM (d := d) (s := s)
      (G := twoPointNFunctionOfDensity a) hV.1
    Function.Injective T ∧
      IsCompactOperator T ∧
      (∀ u, (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑u) ∧
      ∀ u : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
        (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) →
        ∃ u₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 (T u₀)) := by
  intro T
  have hseq : ∀ u : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
      (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) →
      ∃ u₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 (T u₀)) := by
    intro u ⟨M, hM⟩
    obtain ⟨u₀, φ, hφ, hw⟩ := WeightedFractionalMusielakSobolev.exists_subseq_weak_tendsto
      h.hg_lo h.hg_le h.hasUniformScalingBounds_univ
      (hasUniformScalingBounds_weightedDiag h hV.1) ⟨M, hM⟩
    exact ⟨u₀, φ, hφ, tendsto_weightedDiagEmbeddingCLM_of_weak_tendsto_of_bdd h hs_hi hbf ha1 hV
      ⟨M, fun k ↦ hM (φ k)⟩ hw⟩
  refine ⟨?_, isCompactOperator_of_seq_precompact T hseq,
    coeFn_weightedDiagEmbeddingCLM hV.1, hseq⟩
  intro u v huv
  apply WeightedFractionalMusielakSobolev.ext
  have hae_vol : (⇑u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑v := by
    have h1 := coeFn_weightedDiagEmbeddingCLM hV.1 u
    have h2 := coeFn_weightedDiagEmbeddingCLM hV.1 v
    have h3 : (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] T v := by rw [huv]
    exact h1.symm.trans (h3.trans h2)
  simpa [Measure.restrict_univ] using hae_vol

/-! ### 2. `Theorem \ref{compact}`: compact embedding into $L^{\widehat{A}_x}(\mathbb{R}^d)$ -/

/-- Unified pointwise ε-interpolation under `(G_1)` (`\eqref{mla1}`) or `(G_2)` (`\eqref{mla2}`):
for every `η > 0`, there exists `M_η > 0` such that
`\widehat{A}_x(t) ≤ M_η * \widehat{G}_x(t) + η * \widehat{G}_x^*(t)` for all `x ∈ ℝ^d` and `t ∈ ℝ`.
-/
private lemma forall_pos_exists_le_mul_add_of_g1_or_g2 {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hg12 : AssumesG1 Set.univ (genNFunctionOfDensity a_A)
        (diagTrace (twoPointNFunctionOfDensity a)) ∨
      ∃ a_exp : ℝ, AssumesG2 Set.univ (genNFunctionOfDensity a_A)
        (diagTrace (twoPointNFunctionOfDensity a))
        (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x)) a_exp)
    {η : ℝ} (hη : 0 < η) :
    ∃ M_η : ℝ, 0 < M_η ∧ ∀ x t,
      genNFunctionOfDensity a_A x t ≤
        M_η * diagTrace (twoPointNFunctionOfDensity a) x t +
          η * fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t := by
  let A := genNFunctionOfDensity a_A
  let G := twoPointNFunctionOfDensity a
  let Φstar := fun x ↦ fracSobolevConjugate d s (diagTrace G x)
  have hA : IsGenNFunction A :=
    (isGenNFunctionDensity_iff.2 ⟨hca.2.2.1, fun x ↦
      ⟨(hca.2.2.2 x (mem_univ x)).1, (hca.2.2.2 x (mem_univ x)).2.1⟩⟩).isGenNFunction
  have hscA := hasScalingBounds_of_assumesCA hca
  have hΦstar := isGenNFunction_fracConjugate_univ h hs_hi
  obtain ⟨hC₁, hC₁₂, hbf_bd⟩ := assumesBf_iff.1 hbf
  have hbG : UniformUnitBoundsOn Set.univ (diagTrace G) C₁ C₂ :=
    uniformUnitBoundsOn_iff.2 ⟨hC₁, hC₁₂, fun x _ ↦ hbf_bd x (mem_univ x) x (mem_univ x)⟩
  have hCA₂ : 0 < CA₂ := hbf_A.1.trans_le hbf_A.2.1
  have hℓA0 : 0 < ℓ_A := zero_lt_one.trans hca.1
  have hmA0 : 0 < m_A := hℓA0.trans_le hca.2.1
  obtain ⟨T, _, hT_inf⟩ := hsg 1 zero_lt_one (η / 2) (half_pos hη)
  let T₁ : ℝ := max T 1
  have hT₁_ge1 : 1 ≤ T₁ := le_max_right _ _
  rcases hg12 with hg1 | ⟨a_exp, ha_pos, ha_lt1, hg2⟩
  · obtain ⟨C₀, hC₀_nn, δ, hδ, h0_bd⟩ := hg1
    let δ₁ : ℝ := min δ 1
    have hδ₁_pos : 0 < δ₁ := lt_min hδ zero_lt_one
    let K_mid : ℝ := CA₂ * T₁ ^ m_A / (C₁ * δ₁ ^ gPlus)
    let M_η : ℝ := max 1 (C₀ + K_mid)
    refine ⟨M_η, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x t ↦ ?_⟩
    have hGx_nn : 0 ≤ diagTrace G x t := (h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg t
    have hSx_nn : 0 ≤ Φstar x t := (hΦstar.isNFunction x).nonneg t
    rcases le_or_gt |t| δ with hleδ | hgtδ
    · have h1 := h0_bd x (mem_univ x) t hleδ
      have h2 : C₀ ≤ M_η := (le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)
      linarith [mul_le_mul_of_nonneg_right h2 hGx_nn, mul_nonneg hη.le hSx_nn]
    · rcases le_or_gt T₁ |t| with hgeT | hltT
      · have hi := hT_inf x (mem_univ x) t ((le_max_left _ _).trans hgeT)
        rw [one_mul] at hi
        have hM_nn : 0 ≤ M_η := zero_le_one.trans (le_max_left _ _)
        nlinarith [mul_nonneg hM_nn hGx_nn]
      · have hAup := (hscA.sandwich_of_unitBounds hA hbf_A (mem_univ x) t).2
        have hAsup : simonenkoUpper ℓ_A m_A |t| ≤ T₁ ^ m_A := by
          rcases le_or_gt |t| 1 with ht1 | ht1
          · rw [simonenkoUpper_of_le_one hℓA0 hca.2.1 (abs_nonneg t) ht1]
            exact (Real.rpow_le_one (abs_nonneg t) ht1 hℓA0.le).trans
              (Real.one_le_rpow hT₁_ge1 hmA0.le)
          · rw [simonenkoUpper_of_one_le hca.2.1 ht1.le]
            exact Real.rpow_le_rpow (abs_nonneg t) hltT.le hmA0.le
        have hGlow := (h.hasUniformScalingBounds_univ.diagTrace_univ.sandwich_of_unitBounds
          h.isGenNFunction_univ.diagTrace hbG (mem_univ x) t).1
        have hGinf : δ₁ ^ gPlus ≤ simonenkoLower gMinus gPlus |t| := by
          rcases le_or_gt |t| 1 with ht1 | ht1
          · rw [simonenkoLower_of_le_one h.hg_pos h.hg_le (abs_nonneg t) ht1]
            exact Real.rpow_le_rpow hδ₁_pos.le ((min_le_left δ 1).trans hgtδ.le)
              h.hgPlus_pos.le
          · rw [simonenkoLower_of_one_le h.hg_le ht1.le]
            exact (Real.rpow_le_one hδ₁_pos.le (min_le_right δ 1) h.hgPlus_pos.le).trans
              (Real.one_le_rpow ht1.le h.hg_pos.le)
        have hden : 0 < C₁ * δ₁ ^ gPlus := mul_pos hC₁ (Real.rpow_pos_of_pos hδ₁_pos _)
        have hAx_le : A x t ≤ K_mid * diagTrace G x t := by
          calc A x t ≤ CA₂ * T₁ ^ m_A := hAup.trans (mul_le_mul_of_nonneg_left hAsup hCA₂.le)
            _ = K_mid * (C₁ * δ₁ ^ gPlus) := by dsimp [K_mid]; rw [div_mul_cancel₀ _ hden.ne']
            _ ≤ K_mid * diagTrace G x t := mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_left hGinf hC₁.le).trans hGlow) (by positivity)
        have hK_le : K_mid ≤ M_η := (le_add_of_nonneg_left hC₀_nn).trans (le_max_right _ _)
        linarith [mul_le_mul_of_nonneg_right hK_le hGx_nn, mul_nonneg hη.le hSx_nn]
  · let η₂ : ℝ := η / 2
    have hη₂ : 0 < η₂ := half_pos hη
    let c_G : ℝ := η₂ ^ (-(1 - a_exp) / a_exp)
    have hc_G_pos : 0 < c_G := Real.rpow_pos_of_pos hη₂ _
    let K_mid : ℝ := CA₂ * T₁ ^ m_A / C₁
    let M_η : ℝ := max 1 (c_G + K_mid)
    refine ⟨M_η, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x t ↦ ?_⟩
    have hGx_nn : 0 ≤ diagTrace G x t := (h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg t
    have hSx_nn : 0 ≤ Φstar x t := (hΦstar.isNFunction x).nonneg t
    rcases le_or_gt |t| 1 with ht1 | ht1
    · have hg2_pt : A x t ≤ (diagTrace G x t) ^ a_exp * (Φstar x t) ^ (1 - a_exp) := by
        dsimp only [G, Φstar]
        rw [← (hA.isNFunction x).abs t, ← (h.isGenNFunction_univ.diagTrace.isNFunction x).abs t,
          ← (hΦstar.isNFunction x).abs t]
        exact hg2 x (mem_univ x) t ht1
      let X : ℝ := c_G * diagTrace G x t
      let Y : ℝ := η₂ * Φstar x t
      have hX_nn : 0 ≤ X := mul_nonneg hc_G_pos.le hGx_nn
      have hY_nn : 0 ≤ Y := mul_nonneg hη₂.le hSx_nn
      have hprod_eq : (diagTrace G x t) ^ a_exp * (Φstar x t) ^ (1 - a_exp) =
          X ^ a_exp * Y ^ (1 - a_exp) := by
        dsimp only [X, Y, c_G]
        rw [Real.mul_rpow hc_G_pos.le hGx_nn, Real.mul_rpow hη₂.le hSx_nn,
          ← Real.rpow_mul hη₂.le, div_mul_cancel₀ _ ha_pos.ne']
        calc (diagTrace G x t) ^ a_exp * (Φstar x t) ^ (1 - a_exp)
            = (η₂ ^ (-(1 - a_exp)) * η₂ ^ (1 - a_exp)) *
                ((diagTrace G x t) ^ a_exp * (Φstar x t) ^ (1 - a_exp)) := by
              rw [← Real.rpow_add hη₂, neg_add_cancel, Real.rpow_zero, one_mul]
          _ = (η₂ ^ (-(1 - a_exp)) * (diagTrace G x t) ^ a_exp) *
                (η₂ ^ (1 - a_exp) * (Φstar x t) ^ (1 - a_exp)) := by ring
      have hamgm := Real.geom_mean_le_arith_mean2_weighted ha_pos.le (sub_pos.2 ha_lt1).le
        hX_nn hY_nn (add_sub_cancel a_exp 1)
      have hA_le_XY : A x t ≤ X + Y := by
        rw [hprod_eq] at hg2_pt
        refine hg2_pt.trans (hamgm.trans ?_)
        nlinarith [ha_lt1, ha_pos]
      have hc_le : c_G ≤ M_η := (le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)
      dsimp only [X, Y, η₂] at hA_le_XY
      nlinarith [mul_le_mul_of_nonneg_right hc_le hGx_nn]
    · rcases le_or_gt T₁ |t| with hgeT | hltT
      · have hi := hT_inf x (mem_univ x) t ((le_max_left _ _).trans hgeT)
        rw [one_mul] at hi
        have hM_nn : 0 ≤ M_η := zero_le_one.trans (le_max_left _ _)
        nlinarith [mul_nonneg hM_nn hGx_nn]
      · have hAup := (hscA.sandwich_of_unitBounds hA hbf_A (mem_univ x) t).2
        have hAsup : simonenkoUpper ℓ_A m_A |t| ≤ T₁ ^ m_A := by
          rw [simonenkoUpper_of_one_le hca.2.1 ht1.le]
          exact Real.rpow_le_rpow (abs_nonneg t) hltT.le hmA0.le
        have hGlow := (h.hasUniformScalingBounds_univ.diagTrace_univ.sandwich_of_unitBounds
          h.isGenNFunction_univ.diagTrace hbG (mem_univ x) t).1
        rw [simonenkoLower_of_one_le h.hg_le ht1.le] at hGlow
        have h1_le : C₁ ≤ diagTrace G x t :=
          (le_mul_of_one_le_right hC₁.le (Real.one_le_rpow ht1.le h.hg_pos.le)).trans hGlow
        have hAx_le : A x t ≤ K_mid * diagTrace G x t := by
          calc A x t ≤ CA₂ * T₁ ^ m_A := hAup.trans (mul_le_mul_of_nonneg_left hAsup hCA₂.le)
            _ = K_mid * C₁ := by dsimp [K_mid]; rw [div_mul_cancel₀ _ hC₁.ne']
            _ ≤ K_mid * diagTrace G x t := mul_le_mul_of_nonneg_left h1_le (by positivity)
        have hK_le : K_mid ≤ M_η := (le_add_of_nonneg_left hc_G_pos.le).trans (le_max_right _ _)
        linarith [mul_le_mul_of_nonneg_right hK_le hGx_nn, mul_nonneg hη.le hSx_nn]

private lemma wholeSpace_subcritical_dom_of_g1_or_g2 {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hg12 : AssumesG1 Set.univ (genNFunctionOfDensity a_A)
        (diagTrace (twoPointNFunctionOfDensity a)) ∨
      ∃ a_exp : ℝ, AssumesG2 Set.univ (genNFunctionOfDensity a_A)
        (diagTrace (twoPointNFunctionOfDensity a))
        (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x)) a_exp) :
    ∃ K : ℝ, 0 < K ∧ ∀ x t, genNFunctionOfDensity a_A x t ≤
      K * (diagTrace (twoPointNFunctionOfDensity a) x t +
        fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t) := by
  have hdom1 := forall_pos_exists_le_mul_add_of_g1_or_g2 h hs_hi hbf hca hbf_A hsg hg12 zero_lt_one
  refine ⟨max 1 hdom1.choose, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x t ↦ ?_⟩
  have h1 := hdom1.choose_spec.2 x t
  have hGx_nn := (h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg t
  have hSx_nn := ((isGenNFunction_fracConjugate_univ h hs_hi).isNFunction x).nonneg t
  rw [one_mul] at h1
  exact h1.trans (by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hGx_nn)
      (le_mul_of_one_le_left hSx_nn (le_max_left _ _)))

/-- Continuous linear whole-space subcritical embedding operator
`\mathbb{E} →L[ℝ] L^{\widehat{A}_x}(\mathbb{R}^d)` under `(G_1)` or `(G_2)`.
-/
def weightedSubcriticalEmbeddingCLM {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hg12 : AssumesG1 Set.univ (genNFunctionOfDensity a_A)
        (diagTrace (twoPointNFunctionOfDensity a)) ∨
      ∃ a_exp : ℝ, AssumesG2 Set.univ (genNFunctionOfDensity a_A)
        (diagTrace (twoPointNFunctionOfDensity a))
        (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x)) a_exp)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [hA_fact : Fact (IsGenNFunction (genNFunctionOfDensity a_A))] :
    WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V →L[ℝ]
      MusielakOrliczSpace ℝ (genNFunctionOfDensity a_A) volume :=
  let hdom := wholeSpace_subcritical_dom_of_g1_or_g2 h hs_hi hbf hca hbf_A hsg hg12
  let hm := wholeSpace_mem_and_norm_of_pointwise_dom h hs_hi hbf ha1 hA_fact.out
    hdom.choose_spec.1 hdom.choose_spec.2
  let T_sob : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ →L[ℝ]
      MusielakOrliczSpace ℝ (genNFunctionOfDensity a_A) volume :=
    LinearMap.mkContinuous
      ({ toFun := fun w ↦ (hm.choose_spec.2 w).2.1.toMusielakOrliczSpace w
         map_add' := fun u v ↦ by
           apply MusielakOrliczSpace.ext
           have h_add : ⇑(u + v) =ᵐ[volume] ⇑u + ⇑v := by
             simpa [Measure.restrict_univ] using FractionalMusielakSobolev.coeFn_add u v
           filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
               (hm.choose_spec.2 (u + v)).2.1,
             h_add,
             MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hm.choose_spec.2 u).2.1,
             MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hm.choose_spec.2 v).2.1,
             MusielakOrliczSpace.coeFn_add ((hm.choose_spec.2 u).2.1.toMusielakOrliczSpace u)
               ((hm.choose_spec.2 v).2.1.toMusielakOrliczSpace v)] with x h1 h2 h3 h4 h5
           rw [h1, h2, h5, Pi.add_apply, Pi.add_apply, h3, h4]
         map_smul' := fun c u ↦ by
           apply MusielakOrliczSpace.ext
           have h_sm : ⇑(c • u) =ᵐ[volume] c • ⇑u := by
             simpa [Measure.restrict_univ] using FractionalMusielakSobolev.coeFn_smul c u
           filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
               (hm.choose_spec.2 (c • u)).2.1,
             h_sm,
             MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hm.choose_spec.2 u).2.1,
             MusielakOrliczSpace.coeFn_smul c ((hm.choose_spec.2 u).2.1.toMusielakOrliczSpace u)]
             with x h1 h2 h3 h4
           rw [RingHom.id_apply, h1, h2, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
             smul_eq_mul, h3] } :
        FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ →ₗ[ℝ]
          MusielakOrliczSpace ℝ (genNFunctionOfDensity a_A) volume)
      hm.choose fun w ↦ by
        change ‖(hm.choose_spec.2 w).2.1.toMusielakOrliczSpace w‖ ≤ hm.choose * ‖w‖
        rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace]
        exact (hm.choose_spec.2 w).2.2
  T_sob.comp (toFractionalMusielakSobolevCLM hV₁)

theorem coeFn_weightedSubcriticalEmbeddingCLM {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hg12 : AssumesG1 Set.univ (genNFunctionOfDensity a_A)
        (diagTrace (twoPointNFunctionOfDensity a)) ∨
      ∃ a_exp : ℝ, AssumesG2 Set.univ (genNFunctionOfDensity a_A)
        (diagTrace (twoPointNFunctionOfDensity a))
        (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x)) a_exp)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [hA_fact : Fact (IsGenNFunction (genNFunctionOfDensity a_A))]
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    (weightedSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hca hbf_A hsg hg12 u :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑u := by
  let hdom := wholeSpace_subcritical_dom_of_g1_or_g2 h hs_hi hbf hca hbf_A hsg hg12
  let hm := wholeSpace_mem_and_norm_of_pointwise_dom h hs_hi hbf ha1 hA_fact.out
    hdom.choose_spec.1 hdom.choose_spec.2
  have h1 : (weightedSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hca hbf_A hsg hg12 u :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑(toFractionalMusielakSobolevCLM hV₁ u) :=
    MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
      (hm.choose_spec.2 (toFractionalMusielakSobolevCLM hV₁ u)).2.1
  have h2 : ⇑(toFractionalMusielakSobolevCLM hV₁ u) =ᵐ[volume] ⇑u := by
    simpa [Measure.restrict_univ] using coeFn_toFractionalMusielakSobolevCLM hV₁ u
  exact h1.trans h2

/-- Weak-to-strong convergence in `Theorem \ref{compact}` (`main.tex:987-1058`): every norm-bounded
sequence `u_n ⇀ u₀` in `\mathbb{E}` converges strongly to `u₀` in `L^{\widehat{A}_x}(\mathbb{R}^d)`
under `(G_1)` or `(G_2)`. -/
theorem tendsto_weightedSubcriticalEmbeddingCLM_of_weak_tendsto_of_bdd {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV : AssumesV12 V V₀)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hg12 : AssumesG1 Set.univ (genNFunctionOfDensity a_A)
        (diagTrace (twoPointNFunctionOfDensity a)) ∨
      ∃ a_exp : ℝ, AssumesG2 Set.univ (genNFunctionOfDensity a_A)
        (diagTrace (twoPointNFunctionOfDensity a))
        (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x)) a_exp)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [hA_fact : Fact (IsGenNFunction (genNFunctionOfDensity a_A))]
    {u : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    {u₀ : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    (hbdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ
        (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) (u n))
      atTop (𝓝 (toWeakSpace ℝ
        (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) u₀))) :
    Tendsto (fun n ↦
        weightedSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hca hbf_A hsg hg12 (u n))
      atTop (𝓝 (weightedSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hca hbf_A hsg hg12 u₀)) := by
  let A := genNFunctionOfDensity a_A
  let G := twoPointNFunctionOfDensity a
  let Φstar := fun x ↦ fracSobolevConjugate d s (diagTrace G x)
  have hΦstar_gen := isGenNFunction_fracConjugate_univ h hs_hi
  let _hΦstar_fact : Fact (IsGenNFunction Φstar) := ⟨hΦstar_gen⟩
  let T_A := weightedSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hca hbf_A hsg hg12
  let T_G := weightedDiagEmbeddingCLM (d := d) (s := s) (G := G) hV.1
  let w : ℕ → WeightedFractionalMusielakSobolev d s G V := fun n ↦ u n - u₀
  obtain ⟨M, hM⟩ := hbdd
  let M' : ℝ := max 1 (M + ‖u₀‖)
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hw_le : ∀ n, ‖w n‖ ≤ M' := fun n ↦
    ((norm_sub_le (u n) u₀).trans (add_le_add (hM n) le_rfl)).trans (le_max_right _ _)
  -- Strong convergence in L^{\widehat{G}_x}(ℝ^d) from Theorem \ref{comp1}
  have hG_lim := tendsto_weightedDiagEmbeddingCLM_of_weak_tendsto_of_bdd h hs_hi hbf ha1 hV
    ⟨M, hM⟩ hw
  have hG_mod0 : Tendsto (fun n ↦ ∫ x, diagTrace G x ‖w n x‖ ∂volume) atTop (𝓝 0) := by
    have h0 := (MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero
      h.hg_pos h.hg_le h.hasUniformScalingBounds_univ.diagTrace_univ
      (fun n ↦ T_G (u n) - T_G u₀)).1 (tendsto_iff_norm_sub_tendsto_zero.1 hG_lim)
    refine h0.congr fun n ↦ ?_
    rw [← map_sub, musielakIntegral_def]
    exact integral_congr_ae ((coeFn_weightedDiagEmbeddingCLM hV.1 (w n)).mono fun x hx ↦ by
      dsimp only; rw [hx])
  -- Uniform conjugate modular bound κ = K_star > 0
  let T_sob := toFractionalMusielakSobolevCLM (d := d) (s := s) (G := G) hV.1
  let T_crit := criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1
  have hsc_star := h.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi
  have hℓstar : 0 < fracSobolevConjugateExp d s gMinus :=
    fracSobolevConjugateExp_pos h.hs0 h.hg_pos h.hs_lo
  have hℓm_star : fracSobolevConjugateExp d s gMinus ≤ fracSobolevConjugateExp d s gPlus :=
    fracSobolevConjugateExp_mono h.hs0 h.hg_pos h.hg_le hs_hi
  let R_star : ℝ := ‖T_crit‖ * ‖T_sob‖ * M'
  let K_star : ℝ := max 1 (simonenkoUpper (fracSobolevConjugateExp d s gMinus)
    (fracSobolevConjugateExp d s gPlus) R_star)
  have hK_star_pos : 0 < K_star := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hstar_mod : ∀ n, Integrable (fun x ↦ Φstar x ‖w n x‖) volume ∧
      ∫ x, Φstar x ‖w n x‖ ∂volume ≤ K_star := fun n ↦ by
    let z := T_crit (T_sob (w n))
    have hi_z := integrable_of_memGenMusielakOrlicz hΦstar_gen hsc_star
      (MusielakOrliczSpace.memGenMusielakOrlicz z)
    have hae_z : (z : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑(w n) := by
      have h1 := coeFn_criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 (T_sob (w n))
      have h2 : ⇑(T_sob (w n)) =ᵐ[volume] ⇑(w n) := by
        simpa [Measure.restrict_univ] using coeFn_toFractionalMusielakSobolevCLM hV.1 (w n)
      exact h1.trans h2
    have hae_fn : (fun x ↦ Φstar x ‖z x‖) =ᵐ[volume] fun x ↦ Φstar x ‖w n x‖ :=
      hae_z.mono fun x hx ↦ by dsimp only; rw [hx]
    have hnorm_z : ‖z‖ ≤ R_star := by
      calc ‖T_crit (T_sob (w n))‖ ≤ ‖T_crit‖ * ‖T_sob (w n)‖ := T_crit.le_opNorm _
        _ ≤ ‖T_crit‖ * (‖T_sob‖ * ‖w n‖) :=
            mul_le_mul_of_nonneg_left (T_sob.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖T_crit‖ * (‖T_sob‖ * M') :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw_le n) (norm_nonneg _))
              (norm_nonneg _)
        _ = R_star := by ring
    refine ⟨hi_z.congr hae_fn, ?_⟩
    rw [← integral_congr_ae hae_fn, ← musielakIntegral_def]
    exact ((MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm hℓstar hℓm_star
      hsc_star z).trans (simonenkoUpper_mono_nonneg hℓstar hℓm_star (norm_nonneg z)
      hnorm_z)).trans (le_max_right _ _)
  -- Conclude J_A(w_n) → 0 and ‖T_A u_n - T_A u₀‖ → 0
  have hscA := hasScalingBounds_of_assumesCA hca
  have hℓA0 : 0 < ℓ_A := zero_lt_one.trans hca.1
  rw [tendsto_iff_norm_sub_tendsto_zero,
    MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero hℓA0 hca.2.1 hscA]
  have hmodA_eq : ∀ n, musielakIntegral A (T_A (u n) - T_A u₀) volume =
      ∫ x, A x ‖w n x‖ ∂volume := fun n ↦ by
    rw [← map_sub, musielakIntegral_def]
    exact integral_congr_ae ((coeFn_weightedSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1
      hca hbf_A hsg hg12 (w n)).mono fun x hx ↦ by dsimp only; rw [hx])
  refine Tendsto.congr (fun n ↦ (hmodA_eq n).symm) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M_η, hM_η_pos, hdom_η⟩ := forall_pos_exists_le_mul_add_of_g1_or_g2 h hs_hi hbf
    hca hbf_A hsg hg12 (show 0 < ε / (2 * K_star) by positivity)
  filter_upwards [hG_mod0.eventually (Iio_mem_nhds (show 0 < ε / (2 * M_η) by positivity))]
    with n hn_G
  have hA_int : Integrable (fun x ↦ A x ‖w n x‖) volume := by
    have hi := integrable_of_memGenMusielakOrlicz hA_fact.out hscA
      (MusielakOrliczSpace.memGenMusielakOrlicz (T_A (w n)))
    exact hi.congr ((coeFn_weightedSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1
      hca hbf_A hsg hg12 (w n)).mono fun x hx ↦ by dsimp only; rw [hx])
  have hG_int : Integrable (fun x ↦ diagTrace G x ‖w n x‖) volume := by
    have hi := integrable_of_memGenMusielakOrlicz h.isGenNFunction_univ.diagTrace
      h.hasUniformScalingBounds_univ.diagTrace_univ
      (MusielakOrliczSpace.memGenMusielakOrlicz (T_G (w n)))
    exact hi.congr ((coeFn_weightedDiagEmbeddingCLM hV.1 (w n)).mono fun x hx ↦ by
      dsimp only; rw [hx])
  have hmaj_int : Integrable (fun x ↦ M_η * diagTrace G x ‖w n x‖ +
      (ε / (2 * K_star)) * Φstar x ‖w n x‖) volume :=
    (hG_int.const_mul M_η).add ((hstar_mod n).1.const_mul _)
  have hle_int := integral_mono hA_int hmaj_int fun x ↦ hdom_η x ‖w n x‖
  rw [integral_add (hG_int.const_mul M_η) ((hstar_mod n).1.const_mul _),
    integral_const_mul, integral_const_mul] at hle_int
  have h1 : M_η * ∫ x, diagTrace G x ‖w n x‖ ∂volume < ε / 2 := by
    calc M_η * ∫ x, diagTrace G x ‖w n x‖ ∂volume < M_η * (ε / (2 * M_η)) :=
          mul_lt_mul_of_pos_left hn_G hM_η_pos
      _ = ε / 2 := by field_simp [hM_η_pos.ne']
  have h2 : (ε / (2 * K_star)) * ∫ x, Φstar x ‖w n x‖ ∂volume ≤ ε / 2 := by
    calc (ε / (2 * K_star)) * ∫ x, Φstar x ‖w n x‖ ∂volume
        ≤ (ε / (2 * K_star)) * K_star :=
          mul_le_mul_of_nonneg_left (hstar_mod n).2 (by positivity)
      _ = ε / 2 := by field_simp [hK_star_pos.ne']
  have hnn : 0 ≤ ∫ x, A x ‖w n x‖ ∂volume :=
    integral_nonneg fun x ↦ (hA_fact.out.isNFunction x).nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- `Theorem \ref{compact}` (`main.tex:344-364`, proved at `main.tex:981-1059`): under
`(g_1)-(g_5)`, `(\mathcal{B}_f)`, `(A_1)`, `s * g^+ < d`, `(V_1)-(V_2)`, and `\widehat{A}_x`
satisfying `(\mathcal{B}_f)`, `\eqref{cA}`, `\eqref{2eq60}` (`\widehat{A}_x ≺≺ \widehat{G}_x^*`),
and `(G_1)` (`\eqref{mla1}`) or `(G_2)` (`\eqref{mla2}`), the embedding
`\mathbb{E} ↪ L^{\widehat{A}_x}(\mathbb{R}^d)` is injective and compact. -/
theorem thm_compact {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV : AssumesV12 V V₀)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hg12 : AssumesG1 Set.univ (genNFunctionOfDensity a_A)
        (diagTrace (twoPointNFunctionOfDensity a)) ∨
      ∃ a_exp : ℝ, AssumesG2 Set.univ (genNFunctionOfDensity a_A)
        (diagTrace (twoPointNFunctionOfDensity a))
        (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x)) a_exp)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity a_A))] :
    let T := weightedSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hca hbf_A hsg hg12
    Function.Injective T ∧
      IsCompactOperator T ∧
      (∀ u, (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑u) ∧
      ∀ u : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
        (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) →
        ∃ u₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 (T u₀)) := by
  intro T
  have hseq : ∀ u : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
      (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) →
      ∃ u₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 (T u₀)) := by
    intro u ⟨M, hM⟩
    obtain ⟨u₀, φ, hφ, hw⟩ := WeightedFractionalMusielakSobolev.exists_subseq_weak_tendsto
      h.hg_lo h.hg_le h.hasUniformScalingBounds_univ
      (hasUniformScalingBounds_weightedDiag h hV.1) ⟨M, hM⟩
    exact ⟨u₀, φ, hφ, tendsto_weightedSubcriticalEmbeddingCLM_of_weak_tendsto_of_bdd
      h hs_hi hbf ha1 hV hca hbf_A hsg hg12 ⟨M, fun k ↦ hM (φ k)⟩ hw⟩
  refine ⟨?_, isCompactOperator_of_seq_precompact T hseq,
    coeFn_weightedSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hca hbf_A hsg hg12, hseq⟩
  intro u v huv
  apply WeightedFractionalMusielakSobolev.ext
  have hae_vol : (⇑u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑v := by
    have h1 := coeFn_weightedSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hca hbf_A hsg hg12 u
    have h2 := coeFn_weightedSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hca hbf_A hsg hg12 v
    have h3 : (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] T v := by rw [huv]
    exact h1.symm.trans (h3.trans h2)
  simpa [Measure.restrict_univ] using hae_vol

end
end
end Papers.arxiv_2302_09073
