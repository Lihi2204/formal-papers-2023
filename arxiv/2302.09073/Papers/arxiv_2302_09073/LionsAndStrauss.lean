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

public import Papers.arxiv_2302_09073.CompactEmbedding

import PaperLib.Analysis.Sobolev.WkpReflexive
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Lions-Type Concentration-Compactness Lemma and Strauss Radial Compact Embedding

Sections 5 and 6 of Bahrouni--Missaoui--Ounaies (`arXiv:2302.09073v1`):

1. **Lions-type vanishing lemma (`Theorem \ref{lions}`, `main.tex:367-375`, `1085-1176`)**:
   both the general whole-space Sobolev formulation `thm_lions_sobolev` on
   `FractionalMusielakSobolev d s G Set.univ` and the weighted-space formulation `thm_lions` on
   `WeightedFractionalMusielakSobolev d s G V`, proved via lattice-cube superlinear interpolation
   without any quantifier-swap gap.
2. **Radial fractional Musielak--Sobolev Banach space `RadialFractionalMusielakSobolev`
   ($W^{s, G_{x,y}}_{\mathrm{rad}}(\mathbb{R}^d)$, `main.tex:376-378`)**: pointwise and a.e.
   orthogonal-invariance characterizations (`IsRadiallySymmetricFn`, `IsRadiallySymmetric`),
   closed Banach subspace `radialSubmodule`, reflexivity, and weak sequential compactness.
3. **Strauss radial compact embedding (`Theorem \ref{thms}`, `main.tex:380-383`, `1177-1222`)**:
   compactness of `W^{s, G_{x,y}}_{\mathrm{rad}}(\mathbb{R}^d) \hookrightarrow
   L^{\widehat{A}_x}(\mathbb{R}^d)` without assuming spatial radial symmetry of `G_{x,y}`, using
   the spatially constant Orlicz minorant `C₁ * uniformMinorant gMinus gPlus`.

## Main declarations

* `thm_lions_sobolev`, `thm_lions`
* `IsRadiallySymmetricFn`, `IsRadiallySymmetric`, `radialSubmodule`,
  `RadialFractionalMusielakSobolev`, `radialSubcriticalEmbeddingCLM`, `thm_strauss`

## Source correspondence

Formalizes `Theorem \ref{lions}` and `Theorem \ref{thms}` (`main.tex:367-383`, `1085-1222`).

## Formalization Notes

* Both theorems inherit `(A_1)`, `(\mathcal{B}_f)`, and `s * g^+ < d` from `Theorem \ref{thm2}` and
  `Theorem \ref{thm1}`.
* In the proof of `Theorem \ref{lions}` (`main.tex:1153-1162`), the contradiction step swaps `∀ k`
  and `n`, and in `Theorem \ref{thms}` (`main.tex:1189`) `\eqref{2eq64}` treats `\widehat{G}_x` as
  radially invariant; both are resolved without extra hypotheses on `G_{x,y}` via lattice-cube
  superlinear interpolation and `HasUniformScalingBoundsOn.uniformMinorant_le`.
-/

namespace Papers.arxiv_2302_09073

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

noncomputable section
public section

/-! ### 1. Master concentration-vanishing engine and `Theorem \ref{lions}` -/

private lemma simonenkoLower_pos_ls {p q x : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hx : 0 < x) :
    0 < simonenkoLower p q x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [simonenkoLower_of_le_one hp hpq hx.le hx1]
    exact Real.rpow_pos_of_pos hx _
  · rw [simonenkoLower_of_one_le hpq hx1.le]
    exact Real.rpow_pos_of_pos hx _

private lemma finset_sum_integrable_and_integral_ls {ι X : Type*}
    [MeasurableSpace X] {μ : Measure X} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hi_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hi_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfn : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact ⟨hi_a.add hi_s, (integral_add hi_a hi_s).trans (congrArg (∫ x, f a x ∂μ + ·) heq_s)⟩

private lemma simonenkoUpper_mono_nonneg_ls {p q x y : ℝ} (hp : 0 < p) (hpq : p ≤ q)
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

private lemma tendsto_zero_of_subseq_tendsto_zero_ls {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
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

private lemma isCompactOperator_of_seq_precompact_ls {E F : Type*}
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

/-- Master vanishing theorem unifying `Theorem \ref{lions}` and `Theorem \ref{thms}`: if `u_n` is
norm-bounded in `W^{s, G_{x,y}}(\mathbb{R}^d)` and `M_min : ℝ^d → ℝ → ℝ` is a nonnegative
integrable minorant with positive threshold lower bounds whose uniform `r`-ball supremum tends to
zero, then `u_n → 0` strongly in `L^{\widehat{A}_x}(\mathbb{R}^d)`. -/
private theorem tendsto_subcritical_zero_of_sup_ball_minorant {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hzero : UniformVanishAtZeroOn Set.univ (genNFunctionOfDensity a_A)
      (diagTrace (twoPointNFunctionOfDensity a)))
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [hA_fact : Fact (IsGenNFunction (genNFunctionOfDensity a_A))]
    {u : ℕ → FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ}
    (hbdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    {M_min : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hM_nn : ∀ x t, 0 ≤ M_min x t)
    (hM_int : ∀ n, Integrable (fun x ↦ M_min x ‖u n x‖) volume)
    (hM_low : ∀ δ > 0, ∃ c₁ > 0, ∀ x t, δ ≤ |t| → c₁ ≤ M_min x t)
    {r : ℝ} (hr : 0 < r)
    (hsup0 : Tendsto (fun n ↦
        ⨆ y : EuclideanSpace ℝ (Fin d), ∫ x in Metric.ball y r, M_min x ‖u n x‖ ∂volume)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero (u n))
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  let M₀ : ℝ := max 1 M
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu_le : ∀ n, ‖u n‖ ≤ M₀ := fun n ↦ (hM n).trans (le_max_right _ _)
  let M₁ : ℝ := 2 * M₀
  have hM₁_pos : 0 < M₁ := by positivity
  let w : ℕ → FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ :=
    fun n ↦ M₁⁻¹ • u n
  have hw_jle1 : ∀ n, (w n).jointLuxemburgNorm ≤ 1 := fun n ↦ by
    dsimp only [w]
    rw [FractionalMusielakSobolev.jointLuxemburgNorm_smul, abs_inv, abs_of_pos hM₁_pos]
    have hj : (u n).jointLuxemburgNorm ≤ M₁ :=
      (u n).jointLuxemburgNorm_bounds.2.trans (by dsimp [M₁]; linarith [hu_le n])
    exact (inv_mul_le_iff₀ hM₁_pos).2 (by linarith)
  have hw_mod_le1 : ∀ n, (w n).jointModular ≤ 1 := fun n ↦ by
    have hup := (w n).jointModular_le_simonenkoUpper_jointLuxemburgNorm h.hg_pos h.hg_le
      h.hasUniformScalingBounds_univ
    rw [simonenkoUpper_of_le_one h.hg_pos h.hg_le (w n).jointLuxemburgNorm_nonneg (hw_jle1 n)]
      at hup
    exact hup.trans (Real.rpow_le_one (w n).jointLuxemburgNorm_nonneg (hw_jle1 n) h.hg_pos.le)
  -- Cube scale r₀ > 0 with r₀ * √d < r so openLatticeCube d r₀ z ⊆ ball (center z) r
  let r₀ : ℝ := r / ((d : ℝ).sqrt + 1)
  have hr₀_pos : 0 < r₀ := div_pos hr (by positivity)
  have hr₀_mul_lt : r₀ * √(d : ℝ) < r := by
    dsimp only [r₀]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hcube_sub : ∀ z : Fin d → ℤ,
      openLatticeCube d r₀ z ⊆ Metric.ball (openLatticeCubeCenter d r₀ z) r := fun z ↦
    (openLatticeCube_subset_ball h.hd_pos hr₀_pos z).trans (Metric.ball_subset_ball hr₀_mul_lt.le)
  obtain ⟨K_r₀, hKr₀_pos, hKr₀⟩ := cube_conjugate_modular_le_jointModular_rpow r₀ h hs_hi hbf ha1
  let Φstar := fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x)
  have hΦstar_gen : IsGenNFunction Φstar := isGenNFunction_fracConjugate_univ h hs_hi
  let _hΦstar_fact : Fact (IsGenNFunction Φstar) := ⟨hΦstar_gen⟩
  have hb_all : UniformUnitBoundsOn Set.univ
      (uncurryTwoPoint (twoPointNFunctionOfDensity a)) C₁ C₂ := by
    obtain ⟨h1, h2, h3⟩ := assumesBf_iff.1 hbf
    exact uniformUnitBoundsOn_iff.2 ⟨h1, h2, fun p _ ↦ h3 p.1 (mem_univ _) p.2 (mem_univ _)⟩
  have hsc_star := h.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi
  have hb_star := h.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate_unitBoundsOn
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi hb_all.diagTrace_univ
  let ℓstar := fracSobolevConjugateExp d s gMinus
  let mstar := fracSobolevConjugateExp d s gPlus
  have hℓstar_pos : 0 < ℓstar := fracSobolevConjugateExp_pos h.hs0 h.hg_pos h.hs_lo
  have hℓm_star : ℓstar ≤ mstar := fracSobolevConjugateExp_mono h.hs0 h.hg_pos h.hg_le hs_hi
  let γ : ℝ := ℓstar / gPlus
  have hγ_gt1 : 1 < γ := (one_lt_div h.hgPlus_pos).2 h.hg_crit
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
  have hinvγ_pos : 0 < 1 / γ := one_div_pos.2 hγ_pos
  have h1m_invγ_pos : 0 < 1 - 1 / γ := sub_pos.2 ((div_lt_one hγ_pos).2 hγ_gt1)
  -- Step 1: Measure of superlevel sets {x | δ < ‖u n x‖} tends to zero for every δ > 0
  let η : ℕ → ℝ := fun n ↦
    ⨆ y : EuclideanSpace ℝ (Fin d), ∫ x in Metric.ball y r, M_min x ‖u n x‖ ∂volume
  have hη_bdd : ∀ n, BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦
      ∫ x in Metric.ball y r, M_min x ‖u n x‖ ∂volume) := fun n ↦
    ⟨∫ x, M_min x ‖u n x‖ ∂volume, by
      rintro _ ⟨y, rfl⟩
      exact setIntegral_le_integral (hM_int n) (Eventually.of_forall fun x ↦ hM_nn x _)⟩
  have hη_nn : ∀ n, 0 ≤ η n := fun n ↦
    (setIntegral_nonneg measurableSet_ball fun x _ ↦ hM_nn x _).trans
      (le_ciSup (hη_bdd n) (0 : EuclideanSpace ℝ (Fin d)))
  have hmeas_vanish : ∀ δ > 0,
      (∀ n, volume {x : EuclideanSpace ℝ (Fin d) | δ < ‖u n x‖} < ∞) ∧
      Tendsto (fun n ↦ volume.real {x : EuclideanSpace ℝ (Fin d) | δ < ‖u n x‖})
        atTop (𝓝 0) := fun δ hδ ↦ by
    obtain ⟨c₁, hc₁_pos, hc₁_bd⟩ := hM_low δ hδ
    let δ₀ : ℝ := δ / M₁
    have hδ₀_pos : 0 < δ₀ := div_pos hδ hM₁_pos
    -- Explicit positive lower bound for Φstar at δ₀
    have hc₂_ex : ∃ c₂ > 0, ∀ x t, δ₀ ≤ |t| → c₂ ≤ Φstar x t := by
      refine ⟨_ * simonenkoLower ℓstar mstar δ₀,
        mul_pos hb_star.1 (simonenkoLower_pos_ls hℓstar_pos hℓm_star hδ₀_pos), fun x t ht ↦ ?_⟩
      have h1 : Φstar x δ₀ ≤ Φstar x |t| :=
        (hΦstar_gen.isNFunction x).strictMonoOn_Ici.monotoneOn hδ₀_pos.le
          (hδ₀_pos.le.trans ht) ht
      rw [(hΦstar_gen.isNFunction x).abs t] at h1
      have h2 := (hsc_star.sandwich_of_unitBounds hΦstar_gen hb_star (mem_univ x) δ₀).1
      rw [abs_of_pos hδ₀_pos] at h2
      exact h2.trans h1
    obtain ⟨c₂, hc₂_pos, hc₂_bd⟩ := hc₂_ex
    let C_δ : ℝ := (c₁⁻¹) ^ (1 - 1 / γ) * (c₂⁻¹ * K_r₀) ^ (1 / γ)
    have hC_δ_pos : 0 < C_δ :=
      mul_pos (Real.rpow_pos_of_pos (inv_pos.2 hc₁_pos) _)
        (Real.rpow_pos_of_pos (mul_pos (inv_pos.2 hc₂_pos) hKr₀_pos) _)
    have hvol_bound : ∀ n,
        volume {x : EuclideanSpace ℝ (Fin d) | δ < ‖u n x‖} ≤
          ENNReal.ofReal (C_δ * (η n) ^ (1 - 1 / γ)) := fun n ↦ by
      let E_u : Set (EuclideanSpace ℝ (Fin d)) := {x | δ < ‖u n x‖}
      let E_w : Set (EuclideanSpace ℝ (Fin d)) := {x | δ₀ < ‖w n x‖}
      have hu_meas : AEStronglyMeasurable (⇑(u n)) volume := by
        simpa [Measure.restrict_univ] using (u n).aestronglyMeasurable
      have hw_meas : AEStronglyMeasurable (⇑(w n)) volume := by
        simpa [Measure.restrict_univ] using (w n).aestronglyMeasurable
      have hEu_null : NullMeasurableSet E_u volume :=
        nullMeasurableSet_lt aemeasurable_const hu_meas.norm.aemeasurable
      have hEw_null : NullMeasurableSet E_w volume :=
        nullMeasurableSet_lt aemeasurable_const hw_meas.norm.aemeasurable
      have hw_coe : (⇑(w n) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] M₁⁻¹ • ⇑(u n) :=
        (FractionalMusielakSobolev.coeFn_smul M₁⁻¹ (u n)).filter_mono
          (by rw [Measure.restrict_univ])
      have hE_ae : (E_u : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] E_w := by
        filter_upwards [hw_coe] with x hx
        simp only [E_u, E_w, Set.mem_ofPred_eq, hx, Pi.smul_apply, smul_eq_mul,
          norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hM₁_pos.le)]
        dsimp only [δ₀]
        rw [div_eq_inv_mul]
        exact (mul_lt_mul_iff_right₀ (inv_pos.2 hM₁_pos)).symm
      obtain ⟨hsum_ρ, htsum_ρ⟩ :=
        FractionalMusielakSobolev.summable_and_tsum_jointModular_restrict_openLatticeCube_le
          h.hasUniformScalingBounds_univ hr₀_pos (w n)
      have hcube_est : ∀ z : Fin d → ℤ,
          volume (E_u ∩ openLatticeCube d r₀ z) ≤
            ENNReal.ofReal (C_δ * (η n) ^ (1 - 1 / γ) *
              ((w n).restrict (subset_univ (openLatticeCube d r₀ z))).jointModular) := fun z ↦ by
        let Qz := openLatticeCube d r₀ z
        have hQz_meas : MeasurableSet Qz := measurableSet_openLatticeCube d r₀ z
        have hQz_fin : volume Qz < ∞ := (isBounded_openLatticeCube d r₀ z).measure_lt_top
        have hEQ_fin : volume (E_u ∩ Qz) < ∞ :=
          (measure_mono inter_subset_right).trans_lt hQz_fin
        let a_z : ℝ := volume.real (E_u ∩ Qz)
        have ha_z_nn : 0 ≤ a_z := ENNReal.toReal_nonneg
        have hof_az : ENNReal.ofReal a_z = volume (E_u ∩ Qz) :=
          ENNReal.ofReal_toReal hEQ_fin.ne
        -- First bound: c₁ * a_z ≤ η n
        have hbd1 : a_z ≤ c₁⁻¹ * η n := by
          have hind_le : ∀ x ∈ Qz,
              E_u.indicator (fun _ ↦ c₁) x ≤ M_min x ‖u n x‖ := fun x _ ↦ by
            by_cases hxE : x ∈ E_u
            · rw [Set.indicator_of_mem hxE]
              exact hc₁_bd x ‖u n x‖ (by rw [abs_norm]; exact hxE.le)
            · rw [Set.indicator_of_notMem hxE]; exact hM_nn x _
          have hlin : ∫⁻ x in Qz, ENNReal.ofReal (E_u.indicator (fun _ ↦ c₁) x) ∂volume ≤
              ∫⁻ x in Qz, ENNReal.ofReal (M_min x ‖u n x‖) ∂volume :=
            setLIntegral_mono' hQz_meas fun x hx ↦ ENNReal.ofReal_le_ofReal (hind_le x hx)
          have hlhs : ∫⁻ x in Qz, ENNReal.ofReal (E_u.indicator (fun _ ↦ c₁) x) ∂volume =
              ENNReal.ofReal (c₁ * a_z) := by
            have hpt : (fun x ↦ ENNReal.ofReal (E_u.indicator (fun _ ↦ c₁) x)) =
                E_u.indicator (fun _ ↦ ENNReal.ofReal c₁) := by
              ext x; by_cases hx : x ∈ E_u <;> simp [hx]
            rw [hpt, ← lintegral_indicator hQz_meas]
            have hind2 : Qz.indicator (E_u.indicator fun _ ↦ ENNReal.ofReal c₁) =
                (E_u ∩ Qz).indicator (fun _ ↦ ENNReal.ofReal c₁) := by
              ext x
              by_cases hxQ : x ∈ Qz <;> by_cases hxE : x ∈ E_u <;> simp [hxQ, hxE]
            rw [hind2, lintegral_indicator₀ (hEu_null.inter hQz_meas.nullMeasurableSet),
              setLIntegral_const, ENNReal.ofReal_mul hc₁_pos.le, hof_az]
          have hrhs : ∫⁻ x in Qz, ENNReal.ofReal (M_min x ‖u n x‖) ∂volume ≤
              ENNReal.ofReal (η n) := by
            have h1 : ∫⁻ x in Qz, ENNReal.ofReal (M_min x ‖u n x‖) ∂volume =
                ENNReal.ofReal (∫ x in Qz, M_min x ‖u n x‖ ∂volume) :=
              (ofReal_integral_eq_lintegral_ofReal (hM_int n).integrableOn
                (Eventually.of_forall fun x ↦ hM_nn x _)).symm
            have h2 : ∫ x in Qz, M_min x ‖u n x‖ ∂volume ≤
                ∫ x in Metric.ball (openLatticeCubeCenter d r₀ z) r, M_min x ‖u n x‖ ∂volume :=
              setIntegral_mono_set (hM_int n).integrableOn
                (Eventually.of_forall fun x ↦ hM_nn x _) (Eventually.of_forall (hcube_sub z))
            have h3 : ∫ x in Metric.ball (openLatticeCubeCenter d r₀ z) r,
                M_min x ‖u n x‖ ∂volume ≤ η n :=
              le_ciSup (hη_bdd n) (openLatticeCubeCenter d r₀ z)
            rw [h1]
            exact ENNReal.ofReal_le_ofReal (h2.trans h3)
          rw [hlhs] at hlin
          have hreal := (ENNReal.ofReal_le_ofReal_iff (hη_nn n)).1 (hlin.trans hrhs)
          exact (le_inv_mul_iff₀ hc₁_pos).2 (by linarith)
        -- Second bound: a_z ^ (1 / γ) ≤ (c₂⁻¹ * K_r₀) ^ (1 / γ) * ρ_z
        let ρ_z : ℝ := ((w n).restrict (subset_univ Qz)).jointModular
        have hρ_z_nn : 0 ≤ ρ_z := FractionalMusielakSobolev.jointModular_nonneg _
        have hbd2 : a_z ^ (1 / γ) ≤ (c₂⁻¹ * K_r₀) ^ (1 / γ) * ρ_z := by
          have hvol_eq_w : volume (E_u ∩ Qz) = volume (E_w ∩ Qz) :=
            measure_congr (hE_ae.inter EventuallyEqSet.rfl)
          have hlin_w : ENNReal.ofReal (c₂ * a_z) ≤
              genMusielakModular Φstar (w n) (volume.restrict Qz) := by
            rw [ENNReal.ofReal_mul hc₂_pos.le, hof_az, hvol_eq_w, genMusielakModular_def]
            have hind_w : (E_w ∩ Qz).indicator (fun _ ↦ ENNReal.ofReal c₂) ≤
                Qz.indicator (fun x ↦ ENNReal.ofReal (Φstar x ‖w n x‖)) := fun x ↦ by
              by_cases hx : x ∈ E_w ∩ Qz
              · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx.2]
                exact ENNReal.ofReal_le_ofReal
                  (hc₂_bd x ‖w n x‖ (by rw [abs_norm]; exact hx.1.le))
              · rw [Set.indicator_of_notMem hx]; exact bot_le
            have h1 := lintegral_mono (μ := volume) hind_w
            rwa [lintegral_indicator₀ (hEw_null.inter hQz_meas.nullMeasurableSet),
              setLIntegral_const, lintegral_indicator hQz_meas] at h1
          have hkr := hlin_w.trans (hKr₀ (w n) (hw_jle1 n) z)
          have hreal := (ENNReal.ofReal_le_ofReal_iff
            (mul_nonneg hKr₀_pos.le (Real.rpow_nonneg hρ_z_nn _))).1 hkr
          change c₂ * a_z ≤ K_r₀ * ρ_z ^ γ at hreal
          have hdiv : a_z ≤ (c₂⁻¹ * K_r₀) * ρ_z ^ γ := by
            have := (le_inv_mul_iff₀ hc₂_pos).2 hreal
            rwa [← mul_assoc] at this
          have hpow := Real.rpow_le_rpow ha_z_nn hdiv hinvγ_pos.le
          rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ_z_nn _),
            ← Real.rpow_mul hρ_z_nn, mul_one_div_cancel hγ_pos.ne', Real.rpow_one] at hpow
        -- Interpolate a_z = a_z ^ (1 - 1 / γ) * a_z ^ (1 / γ)
        rw [← hof_az]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsplit : a_z = a_z ^ (1 - 1 / γ) * a_z ^ (1 / γ) := by
          rw [← Real.rpow_add' ha_z_nn (by linarith), sub_add_cancel, Real.rpow_one]
        have hp1 : a_z ^ (1 - 1 / γ) ≤ (c₁⁻¹ * η n) ^ (1 - 1 / γ) :=
          Real.rpow_le_rpow ha_z_nn hbd1 h1m_invγ_pos.le
        calc a_z = a_z ^ (1 - 1 / γ) * a_z ^ (1 / γ) := hsplit
          _ ≤ (c₁⁻¹ * η n) ^ (1 - 1 / γ) * ((c₂⁻¹ * K_r₀) ^ (1 / γ) * ρ_z) :=
              mul_le_mul hp1 hbd2 (Real.rpow_nonneg ha_z_nn _)
                (Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 hc₁_pos.le) (hη_nn n)) _)
          _ = C_δ * (η n) ^ (1 - 1 / γ) * ρ_z := by
              rw [Real.mul_rpow (inv_nonneg.2 hc₁_pos.le) (hη_nn n)]
              dsimp only [C_δ]; ring
      -- Sum over all lattice cubes z : Fin d → ℤ
      have hvol_tsum : volume E_u = ∑' z : Fin d → ℤ, volume (E_u ∩ openLatticeCube d r₀ z) := by
        have h1 := lintegral_eq_tsum_openLatticeCube hr₀_pos (E_u.indicator fun _ ↦ (1 : ℝ≥0∞))
        rw [lintegral_indicator₀ hEu_null, setLIntegral_one] at h1
        refine h1.trans (tsum_congr fun z ↦ ?_)
        have hQz_meas : MeasurableSet (openLatticeCube d r₀ z) :=
          measurableSet_openLatticeCube d r₀ z
        rw [← lintegral_indicator hQz_meas]
        have hind : (openLatticeCube d r₀ z).indicator (E_u.indicator fun _ ↦ (1 : ℝ≥0∞)) =
            (E_u ∩ openLatticeCube d r₀ z).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext x
          by_cases hxQ : x ∈ openLatticeCube d r₀ z <;>
            by_cases hxE : x ∈ E_u <;> simp [hxQ, hxE]
        rw [hind, lintegral_indicator₀ (hEu_null.inter hQz_meas.nullMeasurableSet),
          setLIntegral_one]
      rw [hvol_tsum]
      let coeff : ℝ := C_δ * (η n) ^ (1 - 1 / γ)
      have hcoeff_nn : 0 ≤ coeff :=
        mul_nonneg hC_δ_pos.le (Real.rpow_nonneg (hη_nn n) _)
      calc (∑' z : Fin d → ℤ, volume (E_u ∩ openLatticeCube d r₀ z))
          ≤ ∑' z : Fin d → ℤ, ENNReal.ofReal
              (coeff * ((w n).restrict (subset_univ (openLatticeCube d r₀ z))).jointModular) := by
            gcongr with z
            exact hcube_est z
        _ = ENNReal.ofReal (∑' z : Fin d → ℤ,
              coeff * ((w n).restrict (subset_univ (openLatticeCube d r₀ z))).jointModular) := by
            rw [ENNReal.ofReal_tsum_of_nonneg
              (fun _ ↦ mul_nonneg hcoeff_nn (FractionalMusielakSobolev.jointModular_nonneg _))
              (hsum_ρ.mul_left coeff)]
        _ ≤ ENNReal.ofReal coeff := by
            rw [tsum_mul_left]
            exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
              (htsum_ρ.trans (hw_mod_le1 n)) hcoeff_nn).trans_eq (mul_one coeff))
    refine ⟨fun n ↦ (hvol_bound n).trans_lt ENNReal.ofReal_lt_top, ?_⟩
    have hreal_le : ∀ n, volume.real {x : EuclideanSpace ℝ (Fin d) | δ < ‖u n x‖} ≤
        C_δ * (η n) ^ (1 - 1 / γ) := fun n ↦ by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvol_bound n)
      rwa [ENNReal.toReal_ofReal
        (mul_nonneg hC_δ_pos.le (Real.rpow_nonneg (hη_nn n) _))] at htr
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hreal_le ?_
    have hrpow0 : Tendsto (fun n ↦ (η n) ^ (1 - 1 / γ)) atTop (𝓝 0) := by
      have hc : Tendsto (fun n ↦ (η n) ^ (1 - 1 / γ)) atTop (𝓝 ((0 : ℝ) ^ (1 - 1 / γ))) :=
        (Real.continuousAt_rpow_const 0 (1 - 1 / γ) (Or.inr h1m_invγ_pos.le)).tendsto.comp hsup0
      rwa [Real.zero_rpow h1m_invγ_pos.ne'] at hc
    simpa [mul_zero] using hrpow0.const_mul C_δ
  -- Step 2: Uniform modular bounds in L^{\widehat{G}_x}(ℝ^d) and L^{\widehat{G}_x^*}(ℝ^d)
  let K_G : ℝ := max 1 (simonenkoUpper gMinus gPlus M₀)
  have hKG_pos : 0 < K_G := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hG_mod : ∀ n,
      Integrable (fun x ↦ diagTrace (twoPointNFunctionOfDensity a) x ‖u n x‖) volume ∧
      ∫ x, diagTrace (twoPointNFunctionOfDensity a) x ‖u n x‖ ∂volume ≤ K_G := fun n ↦ by
    have hi_r := integrable_of_memGenMusielakOrlicz h.isGenNFunction_univ.diagTrace
      h.hasUniformScalingBounds_univ.diagTrace_univ
      (MusielakOrliczSpace.memGenMusielakOrlicz (u n).toMusielakOrlicz)
    have hi : Integrable (fun x ↦ diagTrace (twoPointNFunctionOfDensity a) x ‖u n x‖) volume := by
      simpa [Measure.restrict_univ, FractionalMusielakSobolev.coeFn_def] using hi_r
    refine ⟨hi, ?_⟩
    have h1 := MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm h.hg_pos h.hg_le
      h.hasUniformScalingBounds_univ.diagTrace_univ (u n).toMusielakOrlicz
    rw [musielakIntegral_def, setIntegral_univ] at h1
    have hnorm_le : ‖(u n).toMusielakOrlicz‖ ≤ M₀ :=
      (FractionalMusielakSobolev.norm_toMusielakOrlicz_le (u n)).trans (hu_le n)
    exact (h1.trans (simonenkoUpper_mono_nonneg_ls h.hg_pos h.hg_le (norm_nonneg _)
      hnorm_le)).trans (le_max_right _ _)
  let T_crit := criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1
  let R_star : ℝ := ‖T_crit‖ * M₀
  let K_star : ℝ := max 1 (simonenkoUpper ℓstar mstar R_star)
  have hK_star_pos : 0 < K_star := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hstar_mod : ∀ n, Integrable (fun x ↦ Φstar x ‖u n x‖) volume ∧
      ∫ x, Φstar x ‖u n x‖ ∂volume ≤ K_star := fun n ↦ by
    let z := T_crit (u n)
    have hi_z := integrable_of_memGenMusielakOrlicz hΦstar_gen hsc_star
      (MusielakOrliczSpace.memGenMusielakOrlicz z)
    have hae_fn : (fun x ↦ Φstar x ‖z x‖) =ᵐ[volume] fun x ↦ Φstar x ‖u n x‖ :=
      (coeFn_criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 (u n)).mono fun x hx ↦ by
        dsimp only; rw [hx]
    have hnorm_z : ‖z‖ ≤ R_star :=
      (T_crit.le_opNorm (u n)).trans (mul_le_mul_of_nonneg_left (hu_le n) (norm_nonneg _))
    refine ⟨hi_z.congr hae_fn, ?_⟩
    rw [← integral_congr_ae hae_fn, ← musielakIntegral_def]
    exact ((MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm hℓstar_pos hℓm_star
      hsc_star z).trans (simonenkoUpper_mono_nonneg_ls hℓstar_pos hℓm_star (norm_nonneg z)
      hnorm_z)).trans (le_max_right _ _)
  -- Step 3: Three-zone decomposition (|u_n| ≤ δ, δ < |u_n| < T, |u_n| ≥ T)
  let T_sub := subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero
  have hscA := hasScalingBounds_of_assumesCA hca
  have hℓA0 : 0 < ℓ_A := zero_lt_one.trans hca.1
  have hmA0 : 0 < m_A := hℓA0.trans_le hca.2.1
  have hCA₂_pos : 0 < CA₂ := hbf_A.1.trans_le hbf_A.2.1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  rw [MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero hℓA0 hca.2.1 hscA]
  have hmodA_eq : ∀ n, musielakIntegral (genNFunctionOfDensity a_A) (T_sub (u n)) volume =
      ∫ x, genNFunctionOfDensity a_A x ‖u n x‖ ∂volume := fun n ↦ by
    rw [musielakIntegral_def]
    exact integral_congr_ae ((coeFn_subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca
      hbf_A hsg hzero (u n)).mono fun x hx ↦ by dsimp only; rw [hx])
  refine Tendsto.congr (fun n ↦ (hmodA_eq n).symm) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T₀, _, hT₀_bd⟩ := hsg 1 zero_lt_one (ε / (3 * K_star)) (by positivity)
  let T : ℝ := max 1 T₀
  have hT_ge1 : 1 ≤ T := le_max_left _ _
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bd⟩ := uniformVanishAtZeroOn_iff.1 hzero (ε / (3 * K_G))
    (by positivity)
  let δ : ℝ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁_pos
  let M_mid : ℝ := CA₂ * T ^ m_A + 1
  have hM_mid_pos : 0 < M_mid := by positivity
  obtain ⟨hE_fin, hE_lim⟩ := hmeas_vanish δ hδ_pos
  filter_upwards [hE_lim.eventually (Iio_mem_nhds (show 0 < ε / (3 * M_mid) by positivity))]
    with n hn_mid
  let E_n : Set (EuclideanSpace ℝ (Fin d)) := {x | δ < ‖u n x‖}
  have hu_meas : AEStronglyMeasurable (⇑(u n)) volume := by
    simpa [Measure.restrict_univ] using (u n).aestronglyMeasurable
  have hEn_null : NullMeasurableSet E_n volume :=
    nullMeasurableSet_lt aemeasurable_const hu_meas.norm.aemeasurable
  have hA_int : Integrable (fun x ↦ genNFunctionOfDensity a_A x ‖u n x‖) volume := by
    have hi := integrable_of_memGenMusielakOrlicz hA_fact.out hscA
      (MusielakOrliczSpace.memGenMusielakOrlicz (T_sub (u n)))
    exact hi.congr ((coeFn_subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg
      hzero (u n)).mono fun x hx ↦ by dsimp only; rw [hx])
  have hEn_ind_int : Integrable (fun x ↦ E_n.indicator (fun _ ↦ M_mid) x) volume := by
    refine ⟨aestronglyMeasurable_const.indicator₀ hEn_null, ?_⟩
    have hpt : (fun x ↦ ‖E_n.indicator (fun _ ↦ M_mid) x‖ₑ) =
        E_n.indicator (fun _ ↦ ‖M_mid‖ₑ) := by
      ext x; by_cases hx : x ∈ E_n <;> simp [hx]
    rw [hasFiniteIntegral_def, hpt, lintegral_indicator₀ hEn_null, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hE_fin n)
  have hmaj_int : Integrable (fun x ↦
      (ε / (3 * K_G)) * diagTrace (twoPointNFunctionOfDensity a) x ‖u n x‖ +
        E_n.indicator (fun _ ↦ M_mid) x +
        (ε / (3 * K_star)) * Φstar x ‖u n x‖) volume :=
    (((hG_mod n).1.const_mul _).add hEn_ind_int).add ((hstar_mod n).1.const_mul _)
  have hpt_le : ∀ x, genNFunctionOfDensity a_A x ‖u n x‖ ≤
      (ε / (3 * K_G)) * diagTrace (twoPointNFunctionOfDensity a) x ‖u n x‖ +
        E_n.indicator (fun _ ↦ M_mid) x +
        (ε / (3 * K_star)) * Φstar x ‖u n x‖ := fun x ↦ by
    have hG_nn := (h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg ‖u n x‖
    have hS_nn := (hΦstar_gen.isNFunction x).nonneg ‖u n x‖
    have h1_nn : 0 ≤ (ε / (3 * K_G)) * diagTrace (twoPointNFunctionOfDensity a) x ‖u n x‖ :=
      mul_nonneg (by positivity) hG_nn
    have h2_nn : 0 ≤ E_n.indicator (fun _ ↦ M_mid) x :=
      Set.indicator_nonneg (fun _ _ ↦ hM_mid_pos.le) x
    have h3_nn : 0 ≤ (ε / (3 * K_star)) * Φstar x ‖u n x‖ :=
      mul_nonneg (by positivity) hS_nn
    rcases le_or_gt ‖u n x‖ δ with hleδ | hgtδ
    · have hle_δ₁ : ‖u n x‖ ≤ δ₁ := hleδ.trans (by dsimp only [δ]; linarith)
      have hbd0 := hδ₁_bd x (mem_univ x) ‖u n x‖ (by rwa [abs_norm])
      linarith
    · rcases le_or_gt T ‖u n x‖ with hgeT | hltT
      · have hbdi := hT₀_bd x (mem_univ x) ‖u n x‖ (by
          rw [abs_norm]; exact (le_max_right 1 T₀).trans hgeT)
        rw [one_mul] at hbdi
        linarith
      · have hxE : x ∈ E_n := hgtδ
        have hA_mono : genNFunctionOfDensity a_A x ‖u n x‖ ≤ genNFunctionOfDensity a_A x T :=
          (hA_fact.out.isNFunction x).strictMonoOn_Ici.monotoneOn (norm_nonneg _)
            (zero_le_one.trans hT_ge1) hltT.le
        have hAT : genNFunctionOfDensity a_A x T ≤ CA₂ * T ^ m_A := by
          have hsnd := (hscA.sandwich_of_unitBounds hA_fact.out hbf_A (mem_univ x) T).2
          rwa [abs_of_nonneg (zero_le_one.trans hT_ge1),
            simonenkoUpper_of_one_le hca.2.1 hT_ge1] at hsnd
        have hind_eq : E_n.indicator (fun _ ↦ M_mid) x = CA₂ * T ^ m_A + 1 :=
          Set.indicator_of_mem hxE _
        linarith
  have hf1 : Integrable (fun x ↦
      (ε / (3 * K_G)) * diagTrace (twoPointNFunctionOfDensity a) x ‖u n x‖) volume :=
    (hG_mod n).1.const_mul (ε / (3 * K_G))
  have hf12 : Integrable (fun x ↦
      (ε / (3 * K_G)) * diagTrace (twoPointNFunctionOfDensity a) x ‖u n x‖ +
        E_n.indicator (fun _ ↦ M_mid) x) volume :=
    hf1.add hEn_ind_int
  have hf3 : Integrable (fun x ↦ (ε / (3 * K_star)) * Φstar x ‖u n x‖) volume :=
    (hstar_mod n).1.const_mul (ε / (3 * K_star))
  have hint_le := integral_mono hA_int hmaj_int hpt_le
  rw [integral_add hf12 hf3, integral_add hf1 hEn_ind_int,
    integral_const_mul, integral_const_mul,
    show (fun x ↦ E_n.indicator (fun _ ↦ M_mid) x) = E_n.indicator (fun _ ↦ M_mid) from rfl,
    integral_indicator₀ hEn_null, setIntegral_const, smul_eq_mul] at hint_le
  have h1 : (ε / (3 * K_G)) * ∫ x, diagTrace (twoPointNFunctionOfDensity a) x ‖u n x‖ ∂volume ≤
      ε / 3 := by
    calc (ε / (3 * K_G)) * ∫ x, diagTrace (twoPointNFunctionOfDensity a) x ‖u n x‖ ∂volume
        ≤ (ε / (3 * K_G)) * K_G := mul_le_mul_of_nonneg_left (hG_mod n).2 (by positivity)
      _ = ε / 3 := by field_simp [hKG_pos.ne']
  have h2 : volume.real E_n * M_mid < ε / 3 := by
    calc volume.real E_n * M_mid < (ε / (3 * M_mid)) * M_mid :=
          mul_lt_mul_of_pos_right hn_mid hM_mid_pos
      _ = ε / 3 := by field_simp [hM_mid_pos.ne']
  have h3 : (ε / (3 * K_star)) * ∫ x, Φstar x ‖u n x‖ ∂volume ≤ ε / 3 := by
    calc (ε / (3 * K_star)) * ∫ x, Φstar x ‖u n x‖ ∂volume
        ≤ (ε / (3 * K_star)) * K_star :=
          mul_le_mul_of_nonneg_left (hstar_mod n).2 (by positivity)
      _ = ε / 3 := by field_simp [hK_star_pos.ne']
  have hnn : 0 ≤ ∫ x, genNFunctionOfDensity a_A x ‖u n x‖ ∂volume :=
    integral_nonneg fun x ↦ (hA_fact.out.isNFunction x).nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- Repaired concentration `Claim` in Section 5 (`main.tex:1149-1167`): if `u_n` is norm-bounded
in `W^{s, G_{x,y}}(\mathbb{R}^d)` and `|{δ < |u_n| < T}| ≥ M_vol > 0`, then there exist `σ > 0`
and moving centers `y_n ∈ ℝ^d` such that `σ ≤ |{δ < |u_n| < T} ∩ B_r(y_n)|` for all `n` (a single
fixed center `y_0` fails for translating bumps; see `README.md#formalization-notes`). -/
theorem thm_lions_claim_repaired {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    {u : ℕ → FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ}
    (hbdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    {r δ T M_vol : ℝ} (hr : 0 < r) (hδ : 0 < δ) (_hδT : δ < T) (hM_vol : 0 < M_vol)
    (hsub_pos : ∀ n, M_vol ≤ volume.real {x : EuclideanSpace ℝ (Fin d) |
        δ < ‖u n x‖ ∧ ‖u n x‖ < T}) :
    ∃ σ > 0, ∀ n, ∃ y₀ : EuclideanSpace ℝ (Fin d),
      σ ≤ volume.real ({x : EuclideanSpace ℝ (Fin d) |
        δ < ‖u n x‖ ∧ ‖u n x‖ < T} ∩ Metric.ball y₀ r) := by
  by_contra hnot
  push Not at hnot
  have hex_seq : ∀ k : ℕ, ∃ n : ℕ, ∀ y : EuclideanSpace ℝ (Fin d),
      volume.real ({x : EuclideanSpace ℝ (Fin d) |
        δ < ‖u n x‖ ∧ ‖u n x‖ < T} ∩ Metric.ball y r) < 1 / ((k : ℝ) + 1) :=
    fun k ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  choose idx hidx using hex_seq
  obtain ⟨M, hM⟩ := hbdd
  let M₀ : ℝ := max 1 M
  let M₁ : ℝ := 2 * M₀
  have hM₁_pos : 0 < M₁ := by positivity
  let v : ℕ → FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ :=
    fun k ↦ u (idx k)
  let w : ℕ → FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ :=
    fun k ↦ M₁⁻¹ • v k
  have hw_jle1 : ∀ k, (w k).jointLuxemburgNorm ≤ 1 := fun k ↦ by
    dsimp only [w, v]
    rw [FractionalMusielakSobolev.jointLuxemburgNorm_smul, abs_inv, abs_of_pos hM₁_pos]
    have hj : (u (idx k)).jointLuxemburgNorm ≤ M₁ :=
      (u (idx k)).jointLuxemburgNorm_bounds.2.trans
        (by dsimp [M₁, M₀]; linarith [hM (idx k), le_max_right 1 M])
    exact (inv_mul_le_iff₀ hM₁_pos).2 (by linarith)
  have hw_mod_le1 : ∀ k, (w k).jointModular ≤ 1 := fun k ↦ by
    have hup := (w k).jointModular_le_simonenkoUpper_jointLuxemburgNorm h.hg_pos h.hg_le
      h.hasUniformScalingBounds_univ
    rw [simonenkoUpper_of_le_one h.hg_pos h.hg_le (w k).jointLuxemburgNorm_nonneg (hw_jle1 k)]
      at hup
    exact hup.trans (Real.rpow_le_one (w k).jointLuxemburgNorm_nonneg (hw_jle1 k) h.hg_pos.le)
  let r₀ : ℝ := r / ((d : ℝ).sqrt + 1)
  have hr₀_pos : 0 < r₀ := div_pos hr (by positivity)
  have hr₀_mul_lt : r₀ * √(d : ℝ) < r := by
    dsimp only [r₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hcube_sub : ∀ z : Fin d → ℤ,
      openLatticeCube d r₀ z ⊆ Metric.ball (openLatticeCubeCenter d r₀ z) r := fun z ↦
    (openLatticeCube_subset_ball h.hd_pos hr₀_pos z).trans (Metric.ball_subset_ball hr₀_mul_lt.le)
  obtain ⟨K_r₀, hKr₀_pos, hKr₀⟩ := cube_conjugate_modular_le_jointModular_rpow r₀ h hs_hi hbf ha1
  let Φstar := fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x)
  have hΦstar_gen : IsGenNFunction Φstar := isGenNFunction_fracConjugate_univ h hs_hi
  have hb_all : UniformUnitBoundsOn Set.univ
      (uncurryTwoPoint (twoPointNFunctionOfDensity a)) C₁ C₂ := by
    obtain ⟨h1, h2, h3⟩ := assumesBf_iff.1 hbf
    exact uniformUnitBoundsOn_iff.2 ⟨h1, h2, fun p _ ↦ h3 p.1 (mem_univ _) p.2 (mem_univ _)⟩
  have hsc_star := h.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi
  have hb_star := h.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate_unitBoundsOn
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi hb_all.diagTrace_univ
  let ℓstar := fracSobolevConjugateExp d s gMinus
  let mstar := fracSobolevConjugateExp d s gPlus
  have hℓstar_pos : 0 < ℓstar := fracSobolevConjugateExp_pos h.hs0 h.hg_pos h.hs_lo
  have hℓm_star : ℓstar ≤ mstar := fracSobolevConjugateExp_mono h.hs0 h.hg_pos h.hg_le hs_hi
  let γ : ℝ := ℓstar / gPlus
  have hγ_gt1 : 1 < γ := (one_lt_div h.hgPlus_pos).2 h.hg_crit
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
  have hinvγ_pos : 0 < 1 / γ := one_div_pos.2 hγ_pos
  have h1m_invγ_pos : 0 < 1 - 1 / γ := sub_pos.2 ((div_lt_one hγ_pos).2 hγ_gt1)
  let δ₀ : ℝ := δ / M₁
  have hδ₀_pos : 0 < δ₀ := div_pos hδ hM₁_pos
  have hc₂_ex : ∃ c₂ > 0, ∀ x t, δ₀ ≤ |t| → c₂ ≤ Φstar x t := by
    refine ⟨_ * simonenkoLower ℓstar mstar δ₀,
      mul_pos hb_star.1 (simonenkoLower_pos_ls hℓstar_pos hℓm_star hδ₀_pos), fun x t ht ↦ ?_⟩
    have h1 : Φstar x δ₀ ≤ Φstar x |t| :=
      (hΦstar_gen.isNFunction x).strictMonoOn_Ici.monotoneOn hδ₀_pos.le
        (hδ₀_pos.le.trans ht) ht
    rw [(hΦstar_gen.isNFunction x).abs t] at h1
    have h2 := (hsc_star.sandwich_of_unitBounds hΦstar_gen hb_star (mem_univ x) δ₀).1
    rw [abs_of_pos hδ₀_pos] at h2
    exact h2.trans h1
  obtain ⟨c₂, hc₂_pos, hc₂_bd⟩ := hc₂_ex
  let K_c : ℝ := (c₂⁻¹ * K_r₀) ^ (1 / γ)
  have hKc_pos : 0 < K_c := Real.rpow_pos_of_pos (mul_pos (inv_pos.2 hc₂_pos) hKr₀_pos) _
  have hS_bound : ∀ k : ℕ, M_vol ≤ K_c * (1 / ((k : ℝ) + 1)) ^ (1 - 1 / γ) := fun k ↦ by
    let S_k : Set (EuclideanSpace ℝ (Fin d)) := {x | δ < ‖v k x‖ ∧ ‖v k x‖ < T}
    let E_w : Set (EuclideanSpace ℝ (Fin d)) := {x | δ₀ < ‖w k x‖}
    have hv_meas : AEStronglyMeasurable (⇑(v k)) volume := by
      simpa [Measure.restrict_univ] using (v k).aestronglyMeasurable
    have hw_meas : AEStronglyMeasurable (⇑(w k)) volume := by
      simpa [Measure.restrict_univ] using (w k).aestronglyMeasurable
    have hSk_null : NullMeasurableSet S_k volume :=
      (nullMeasurableSet_lt aemeasurable_const hv_meas.norm.aemeasurable).inter
        (nullMeasurableSet_lt hv_meas.norm.aemeasurable aemeasurable_const)
    have hEw_null : NullMeasurableSet E_w volume :=
      nullMeasurableSet_lt aemeasurable_const hw_meas.norm.aemeasurable
    have hw_coe : (⇑(w k) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] M₁⁻¹ • ⇑(v k) :=
      (FractionalMusielakSobolev.coeFn_smul M₁⁻¹ (v k)).filter_mono (by rw [Measure.restrict_univ])
    have hsub_ae : ∀ᵐ x ∂volume, x ∈ S_k → x ∈ E_w := by
      filter_upwards [hw_coe] with x hx hxS
      simp only [E_w, Set.mem_ofPred_eq, hx, Pi.smul_apply, smul_eq_mul, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.2 hM₁_pos.le)]
      dsimp only [δ₀]; rw [div_eq_inv_mul]
      exact (mul_lt_mul_iff_right₀ (inv_pos.2 hM₁_pos)).2 hxS.1
    obtain ⟨hsum_ρ, htsum_ρ⟩ :=
      FractionalMusielakSobolev.summable_and_tsum_jointModular_restrict_openLatticeCube_le
        h.hasUniformScalingBounds_univ hr₀_pos (w k)
    let η_k : ℝ := 1 / ((k : ℝ) + 1)
    have hη_pos : 0 < η_k := by positivity
    have hcube_est : ∀ z : Fin d → ℤ,
        volume (S_k ∩ openLatticeCube d r₀ z) ≤
          ENNReal.ofReal (K_c * η_k ^ (1 - 1 / γ) *
            ((w k).restrict (subset_univ (openLatticeCube d r₀ z))).jointModular) := fun z ↦ by
      let Qz := openLatticeCube d r₀ z
      have hQz_meas : MeasurableSet Qz := measurableSet_openLatticeCube d r₀ z
      have hQz_fin : volume Qz < ∞ := (isBounded_openLatticeCube d r₀ z).measure_lt_top
      have hSQ_fin : volume (S_k ∩ Qz) < ∞ :=
        (measure_mono inter_subset_right).trans_lt hQz_fin
      let a_z : ℝ := volume.real (S_k ∩ Qz)
      have ha_z_nn : 0 ≤ a_z := ENNReal.toReal_nonneg
      have hof_az : ENNReal.ofReal a_z = volume (S_k ∩ Qz) := ENNReal.ofReal_toReal hSQ_fin.ne
      have hbd1 : a_z ≤ η_k := by
        have hsub_ball : S_k ∩ Qz ⊆ S_k ∩ Metric.ball (openLatticeCubeCenter d r₀ z) r :=
          inter_subset_inter_right S_k (hcube_sub z)
        have hball_fin : volume (S_k ∩ Metric.ball (openLatticeCubeCenter d r₀ z) r) < ∞ :=
          (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
        exact (ENNReal.toReal_mono hball_fin.ne (measure_mono hsub_ball)).trans
          (hidx k (openLatticeCubeCenter d r₀ z)).le
      let ρ_z : ℝ := ((w k).restrict (subset_univ Qz)).jointModular
      have hρ_z_nn : 0 ≤ ρ_z := FractionalMusielakSobolev.jointModular_nonneg _
      have hbd2 : a_z ^ (1 / γ) ≤ K_c * ρ_z := by
        have hvol_le_w : volume (S_k ∩ Qz) ≤ volume (E_w ∩ Qz) :=
          measure_mono_ae (hsub_ae.mono fun _ hx ⟨h1, h2⟩ ↦ ⟨hx h1, h2⟩)
        have hlin_w : ENNReal.ofReal (c₂ * a_z) ≤
            genMusielakModular Φstar (w k) (volume.restrict Qz) := by
          rw [ENNReal.ofReal_mul hc₂_pos.le, hof_az, genMusielakModular_def]
          refine (mul_le_mul_of_nonneg_left hvol_le_w bot_le).trans ?_
          have hind_w : (E_w ∩ Qz).indicator (fun _ ↦ ENNReal.ofReal c₂) ≤
              Qz.indicator (fun x ↦ ENNReal.ofReal (Φstar x ‖w k x‖)) := fun x ↦ by
            by_cases hx : x ∈ E_w ∩ Qz
            · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx.2]
              exact ENNReal.ofReal_le_ofReal (hc₂_bd x ‖w k x‖ (by rw [abs_norm]; exact hx.1.le))
            · rw [Set.indicator_of_notMem hx]; exact bot_le
          have h1 := lintegral_mono (μ := volume) hind_w
          rwa [lintegral_indicator₀ (hEw_null.inter hQz_meas.nullMeasurableSet),
            setLIntegral_const, lintegral_indicator hQz_meas] at h1
        have hkr := hlin_w.trans (hKr₀ (w k) (hw_jle1 k) z)
        have hreal := (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg hKr₀_pos.le (Real.rpow_nonneg hρ_z_nn _))).1 hkr
        change c₂ * a_z ≤ K_r₀ * ρ_z ^ γ at hreal
        have hdiv : a_z ≤ (c₂⁻¹ * K_r₀) * ρ_z ^ γ := by
          have := (le_inv_mul_iff₀ hc₂_pos).2 hreal
          rwa [← mul_assoc] at this
        have hpow := Real.rpow_le_rpow ha_z_nn hdiv hinvγ_pos.le
        rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ_z_nn _),
          ← Real.rpow_mul hρ_z_nn, mul_one_div_cancel hγ_pos.ne', Real.rpow_one] at hpow
      rw [← hof_az]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsplit : a_z = a_z ^ (1 - 1 / γ) * a_z ^ (1 / γ) := by
        rw [← Real.rpow_add' ha_z_nn (by linarith), sub_add_cancel, Real.rpow_one]
      have hp1 : a_z ^ (1 - 1 / γ) ≤ η_k ^ (1 - 1 / γ) :=
        Real.rpow_le_rpow ha_z_nn hbd1 h1m_invγ_pos.le
      calc a_z = a_z ^ (1 - 1 / γ) * a_z ^ (1 / γ) := hsplit
        _ ≤ η_k ^ (1 - 1 / γ) * (K_c * ρ_z) :=
            mul_le_mul hp1 hbd2 (Real.rpow_nonneg ha_z_nn _) (Real.rpow_nonneg hη_pos.le _)
        _ = K_c * η_k ^ (1 - 1 / γ) * ρ_z := by ring
    have hvol_tsum : volume S_k = ∑' z : Fin d → ℤ, volume (S_k ∩ openLatticeCube d r₀ z) := by
      have h1 := lintegral_eq_tsum_openLatticeCube hr₀_pos (S_k.indicator fun _ ↦ (1 : ℝ≥0∞))
      rw [lintegral_indicator₀ hSk_null, setLIntegral_one] at h1
      refine h1.trans (tsum_congr fun z ↦ ?_)
      have hQz_meas : MeasurableSet (openLatticeCube d r₀ z) :=
        measurableSet_openLatticeCube d r₀ z
      rw [← lintegral_indicator hQz_meas]
      have hind : (openLatticeCube d r₀ z).indicator (S_k.indicator fun _ ↦ (1 : ℝ≥0∞)) =
          (S_k ∩ openLatticeCube d r₀ z).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x
        by_cases hxQ : x ∈ openLatticeCube d r₀ z <;>
          by_cases hxS : x ∈ S_k <;> simp [hxQ, hxS]
      rw [hind, lintegral_indicator₀ (hSk_null.inter hQz_meas.nullMeasurableSet),
        setLIntegral_one]
    let coeff : ℝ := K_c * η_k ^ (1 - 1 / γ)
    have hcoeff_nn : 0 ≤ coeff := mul_nonneg hKc_pos.le (Real.rpow_nonneg hη_pos.le _)
    have hvol_le : volume S_k ≤ ENNReal.ofReal coeff := by
      rw [hvol_tsum]
      calc (∑' z : Fin d → ℤ, volume (S_k ∩ openLatticeCube d r₀ z))
          ≤ ∑' z : Fin d → ℤ, ENNReal.ofReal
              (coeff * ((w k).restrict (subset_univ (openLatticeCube d r₀ z))).jointModular) := by
            gcongr with z; exact hcube_est z
        _ = ENNReal.ofReal (∑' z : Fin d → ℤ,
              coeff * ((w k).restrict (subset_univ (openLatticeCube d r₀ z))).jointModular) := by
            rw [ENNReal.ofReal_tsum_of_nonneg
              (fun _ ↦ mul_nonneg hcoeff_nn (FractionalMusielakSobolev.jointModular_nonneg _))
              (hsum_ρ.mul_left coeff)]
        _ ≤ ENNReal.ofReal coeff := by
            rw [tsum_mul_left]
            exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
              (htsum_ρ.trans (hw_mod_le1 k)) hcoeff_nn).trans_eq (mul_one coeff))
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rw [ENNReal.toReal_ofReal hcoeff_nn] at htr
    exact (hsub_pos (idx k)).trans htr
  have hlim0 : Tendsto (fun k : ℕ ↦ K_c * (1 / ((k : ℝ) + 1)) ^ (1 - 1 / γ)) atTop (𝓝 0) := by
    have hc : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ (1 - 1 / γ)) atTop
        (𝓝 ((0 : ℝ) ^ (1 - 1 / γ))) :=
      (Real.continuousAt_rpow_const 0 (1 - 1 / γ)
        (Or.inr h1m_invγ_pos.le)).tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.zero_rpow h1m_invγ_pos.ne'] at hc
    simpa [mul_zero] using hc.const_mul K_c
  obtain ⟨k₀, hk₀⟩ := (hlim0.eventually (Iio_mem_nhds hM_vol)).exists
  exact hk₀.not_ge (hS_bound k₀)

/-- General whole-space Sobolev formulation of `Theorem \ref{lions}` (`main.tex:367-375`,
`1085-1176`): any norm-bounded sequence `u_n` in `W^{s, G_{x,y}}(\mathbb{R}^d)` satisfying the
vanishing ball condition `\eqref{lionss}` converges strongly to `0` in
`L^{\widehat{A}_x}(\mathbb{R}^d)` (without needing `u_n ⇀ 0` in `\mathbb{E}`). -/
theorem thm_lions_sobolev {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hzero : UniformVanishAtZeroOn Set.univ (genNFunctionOfDensity a_A)
      (diagTrace (twoPointNFunctionOfDensity a)))
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity a_A))]
    {u : ℕ → FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ}
    (hbdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    {r : ℝ} (hr : 0 < r)
    (hlions : Tendsto (fun n ↦ ⨆ y : EuclideanSpace ℝ (Fin d),
        ∫ x in Metric.ball y r,
          diagTrace (twoPointNFunctionOfDensity a) x ‖u n x‖ ∂volume)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero (u n))
      atTop (𝓝 0) := by
  obtain ⟨hC₁, hC₁₂, hbf_bd⟩ := assumesBf_iff.1 hbf
  have hbG : UniformUnitBoundsOn Set.univ (diagTrace (twoPointNFunctionOfDensity a)) C₁ C₂ :=
    uniformUnitBoundsOn_iff.2 ⟨hC₁, hC₁₂, fun x _ ↦ hbf_bd x (mem_univ x) x (mem_univ x)⟩
  refine tendsto_subcritical_zero_of_sup_ball_minorant h hs_hi hbf ha1 hca hbf_A hsg hzero hbdd
    (fun x t ↦ (h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg t)
    (fun n ↦ by
      have hi := integrable_of_memGenMusielakOrlicz h.isGenNFunction_univ.diagTrace
        h.hasUniformScalingBounds_univ.diagTrace_univ
        (MusielakOrliczSpace.memGenMusielakOrlicz (u n).toMusielakOrlicz)
      simpa [Measure.restrict_univ, FractionalMusielakSobolev.coeFn_def] using hi)
    (fun δ hδ ↦ ⟨C₁ * simonenkoLower gMinus gPlus δ,
      mul_pos hC₁ (simonenkoLower_pos_ls h.hg_pos h.hg_le hδ), fun x t ht ↦ ?_⟩)
    hr hlions
  have h1 : diagTrace (twoPointNFunctionOfDensity a) x δ ≤
      diagTrace (twoPointNFunctionOfDensity a) x |t| :=
    (h.isGenNFunction_univ.diagTrace.isNFunction x).strictMonoOn_Ici.monotoneOn hδ.le
      (hδ.le.trans ht) ht
  rw [(h.isGenNFunction_univ.diagTrace.isNFunction x).abs t] at h1
  have h2 := (h.hasUniformScalingBounds_univ.diagTrace_univ.sandwich_of_unitBounds
    h.isGenNFunction_univ.diagTrace hbG (mem_univ x) δ).1
  rw [abs_of_pos hδ] at h2
  exact h2.trans h1

/-- `Theorem \ref{lions}` (`main.tex:367-375`, proved at `main.tex:1085-1176`): for any sequence
`u_n` in `\mathbb{E}` that is bounded in `W^{s, G_{x,y}}(\mathbb{R}^d)`, weakly convergent to `0`
in `\mathbb{E}`, and satisfies `\eqref{lionss}`, `u_n → 0` strongly in
`L^{\widehat{A}_x}(\mathbb{R}^d)`. -/
theorem thm_lions {d : ℕ} {s : ℝ}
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
    (hzero : UniformVanishAtZeroOn Set.univ (genNFunctionOfDensity a_A)
      (diagTrace (twoPointNFunctionOfDensity a)))
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity a_A))]
    {u : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    (hbdd : ∃ M : ℝ, ∀ n, ‖toFractionalMusielakSobolevCLM hV₁ (u n)‖ ≤ M)
    (_hw : Tendsto (fun n ↦ toWeakSpace ℝ
        (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) (u n))
      atTop (𝓝 (toWeakSpace ℝ
        (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) 0)))
    {r : ℝ} (hr : 0 < r)
    (hlions : Tendsto (fun n ↦ ⨆ y : EuclideanSpace ℝ (Fin d),
        ∫ x in Metric.ball y r,
          diagTrace (twoPointNFunctionOfDensity a) x ‖u n x‖ ∂volume)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero
        (toFractionalMusielakSobolevCLM hV₁ (u n)))
      atTop (𝓝 0) := by
  refine thm_lions_sobolev h hs_hi hbf ha1 hca hbf_A hsg hzero hbdd hr ?_
  refine hlions.congr fun n ↦ congrArg iSup (funext fun y ↦ ?_)
  have hae : ⇑(toFractionalMusielakSobolevCLM hV₁ (u n)) =ᵐ[volume] ⇑(u n) := by
    simpa [Measure.restrict_univ] using coeFn_toFractionalMusielakSobolevCLM hV₁ (u n)
  exact setIntegral_congr_ae measurableSet_ball (hae.mono fun x hx _ ↦ by rw [hx])

/-! ### 2. Radial subspace $W^{s, G_{x,y}}_{\mathrm{rad}}(\mathbb{R}^d)$ and `Theorem \ref{thms}` -/

/-- Pointwise radial symmetry (`main.tex:378`): `f x = f y` whenever `‖x‖ = ‖y‖`. -/
@[expose]
def IsRadiallySymmetricFn {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ = ‖y‖ → f x = f y

/-- Measure-class radial symmetry on `ℝ^d`: a.e. invariance under every linear isometry equivalence
`Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def IsRadiallySymmetric {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
    (fun x ↦ u (Q x)) =ᵐ[volume] u

theorem IsRadiallySymmetricFn.isRadiallySymmetric {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsRadiallySymmetricFn f) :
    IsRadiallySymmetric f :=
  fun Q ↦ Eventually.of_forall fun x ↦ hf (Q x) x (Q.norm_map x)

theorem isRadiallySymmetric_of_ae_eq {d : ℕ}
    {u f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsRadiallySymmetricFn f)
    (hae : u =ᵐ[volume] f) :
    IsRadiallySymmetric u := fun Q ↦ by
  have hcomp : (fun x ↦ u (Q x)) =ᵐ[volume] fun x ↦ f (Q x) :=
    Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hae
  exact hcomp.trans ((hf.isRadiallySymmetric Q).trans hae.symm)

private lemma exists_strictMono_subseq_rad {P : ℕ → ℕ → Prop}
    (h : ∀ k, ∃ N, ∀ n ≥ N, P k n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k (φ k) := by
  choose N hN using h
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (N 0) (fun m prev ↦ max (prev + 1) (N (m + 1))) k
  refine ⟨φ, strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (le_max_left _ _), fun k ↦ ?_⟩
  cases k with
  | zero => exact hN 0 (N 0) le_rfl
  | succ m => exact hN (m + 1) (φ (m + 1)) (le_max_right _ _)

private lemma exists_subseq_ae_tendsto_of_tendsto_orlicz_rad {X : Type*} [MeasurableSpace X]
    {Φ : X → ℝ → ℝ} [hΦ : Fact (IsGenNFunction Φ)] {μ : Measure X}
    {z : ℕ → MusielakOrliczSpace ℝ Φ μ} {z₀ : MusielakOrliczSpace ℝ Φ μ}
    (hz : Tendsto z atTop (𝓝 z₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ z (φ k) x) atTop (𝓝 (z₀ x)) := by
  have hnorm0 := tendsto_iff_norm_sub_tendsto_zero.1 hz
  obtain ⟨φ, hφ_mono, hφ_bd⟩ := exists_strictMono_subseq_rad
    (P := fun k n ↦ ‖z n - z₀‖ < (1 / 4 : ℝ) ^ (k + 1)) fun k ↦
      eventually_atTop.1 <| (Metric.tendsto_nhds.1 hnorm0 ((1 / 4 : ℝ) ^ (k + 1))
        (by positivity)).mono fun n hn ↦ by
          simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn
  let v (k : ℕ) := z (φ k) - z₀
  let a_k (k : ℕ) (x : X) : ℝ≥0∞ := ENNReal.ofReal (Φ x (‖v k x‖ / (1 / 2 : ℝ) ^ (k + 1)))
  have ha_meas : ∀ k, Measurable (a_k k) := fun k ↦ ENNReal.measurable_ofReal.comp <|
    hΦ.out.measurable_comp
      ((MusielakOrliczSpace.stronglyMeasurable (v k)).norm.measurable.div_const _)
  have ha_int : ∀ k, ∫⁻ x, a_k k x ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
    let c : ℝ≥0 := (1 / 4 : ℝ≥0) ^ (k + 1)
    have hmod1 : ∫⁻ x, ENNReal.ofReal (Φ x (‖v k x‖ / (c : ℝ))) ∂μ ≤ 1 := by
      refine (eMusielakLuxemburgNorm_le_coe_iff hΦ.out
        (MusielakOrliczSpace.aestronglyMeasurable (v k)) (by positivity)).1 ?_
      rw [← MusielakOrliczSpace.enorm_def (v k), eNorm_eq_nnNorm, ENNReal.coe_le_coe]
      exact NNReal.coe_le_coe.1 (by simpa [c, v] using (hφ_bd k).le)
    let w : ℝ := (1 / 2 : ℝ) ^ (k + 1)
    have hw0 : 0 ≤ w := by positivity
    have hw1 : w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpt : ∀ x, a_k k x ≤ ENNReal.ofReal w * ENNReal.ofReal (Φ x (‖v k x‖ / (c : ℝ))) :=
      fun x ↦ by
        have hc_conv := (hΦ.out.isNFunction x).convexOn.2 (mem_univ (‖v k x‖ / (c : ℝ)))
          (mem_univ (0 : ℝ)) hw0 (sub_nonneg.2 hw1) (add_sub_cancel w 1)
        simp only [smul_eq_mul, mul_zero, (hΦ.out.isNFunction x).map_zero, add_zero] at hc_conv
        have hpow : ((1 / 4 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [← mul_pow]; norm_num
        have harg : w * (‖v k x‖ / (c : ℝ)) = ‖v k x‖ / (1 / 2 : ℝ) ^ (k + 1) := by
          dsimp [w, c]; rw [hpow]; field_simp
        rw [harg] at hc_conv; rw [← ENNReal.ofReal_mul hw0]
        exact ENNReal.ofReal_le_ofReal hc_conv
    have hw_le : ENNReal.ofReal w ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
      dsimp [w]; rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos zero_lt_two]
      simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div, pow_succ]
      exact mul_le_of_le_one_right zero_le (by norm_num)
    calc ∫⁻ x, a_k k x ∂μ
        ≤ ENNReal.ofReal w * ∫⁻ x, ENNReal.ofReal (Φ x (‖v k x‖ / (c : ℝ))) ∂μ :=
          (lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal w * 1 := mul_le_mul_of_nonneg_left hmod1 zero_le
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ k := by rw [mul_one]; exact hw_le
  have hmeas_tsum : Measurable (fun x ↦ ∑' k, a_k k x) := by
    rw [show (fun x ↦ ∑' k, a_k k x) = fun x ↦ ⨆ N, ∑ k ∈ Finset.range N, a_k k x from
      funext fun _ ↦ ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun k _ ↦ ha_meas k
  have htsum_lt : ∫⁻ x, (∑' k, a_k k x) ∂μ < ∞ := by
    rw [lintegral_tsum fun k ↦ (ha_meas k).aemeasurable]
    exact (tsum_le_tsum ha_int).trans_lt
      (by rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_lt_top)
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [ae_lt_top hmeas_tsum htsum_lt.ne,
    ae_all_iff.2 fun k ↦ MusielakOrliczSpace.coeFn_sub (z (φ k)) z₀] with x hx hsub
  have ha0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have hΦ1_pos : 0 < Φ x 1 := by
    simpa [(hΦ.out.isNFunction x).map_zero] using
      (hΦ.out.isNFunction x).strictMonoOn_Ici le_rfl zero_le_one zero_lt_one
  have hev : ∀ᶠ k in atTop, ‖z (φ k) x - z₀ x‖ < (1 / 2 : ℝ) ^ (k + 1) := by
    filter_upwards [ha0.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hΦ1_pos))] with k hk
    have hk_real := (ENNReal.ofReal_lt_ofReal_iff hΦ1_pos).1 hk
    have hlt1 : ‖v k x‖ / (1 / 2 : ℝ) ^ (k + 1) < 1 := by
      by_contra hge; push Not at hge
      exact hk_real.not_ge
        ((hΦ.out.isNFunction x).strictMonoOn_Ici.monotoneOn zero_le_one
          (zero_le_one.trans hge) hge)
    have hvx : ‖v k x‖ = ‖z (φ k) x - z₀ x‖ := by
      change ‖(z (φ k) - z₀) x‖ = ‖z (φ k) x - z₀ x‖; rw [hsub k, Pi.sub_apply]
    rwa [hvx, div_lt_one (by positivity)] at hlt1
  refine tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hev.mono fun _ h ↦ h.le) ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)

/-- Closed linear subspace of radially symmetric functions in `W^{s, G_{x,y}}(\mathbb{R}^d)`
(`main.tex:377`). -/
@[expose]
def radialSubmodule (d : ℕ) (s : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint G))] :
    Submodule ℝ (FractionalMusielakSobolev d s G Set.univ) where
  carrier := {u | IsRadiallySymmetric u}
  zero_mem' Q := by
    have h0 : ⇑(0 : FractionalMusielakSobolev d s G Set.univ) =ᵐ[volume] 0 := by
      simpa [Measure.restrict_univ] using
        (FractionalMusielakSobolev.coeFn_zero (d := d) (s := s) (G := G) (Ω := Set.univ))
    have hcomp := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp h0
    exact hcomp.trans h0.symm
  add_mem' {u v} hu hv Q := by
    have hadd : ⇑(u + v) =ᵐ[volume] ⇑u + ⇑v := by
      simpa [Measure.restrict_univ] using FractionalMusielakSobolev.coeFn_add u v
    have hcomp := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hadd
    exact hcomp.trans (((hu Q).add (hv Q)).trans hadd.symm)
  smul_mem' c {u} hu Q := by
    have hsm : ⇑(c • u) =ᵐ[volume] c • ⇑u := by
      simpa [Measure.restrict_univ] using FractionalMusielakSobolev.coeFn_smul c u
    have hcomp := Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hsm
    exact hcomp.trans (((hu Q).const_smul c).trans hsm.symm)

theorem isClosed_radialSubmodule (d : ℕ) (s : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint G))] :
    IsClosed (radialSubmodule d s G : Set (FractionalMusielakSobolev d s G Set.univ)) := by
  refine isSeqClosed_iff_isClosed.1 fun u u₀ hu_mem hu_tend Q ↦ ?_
  have horlicz : Tendsto (fun n ↦ (u n).toMusielakOrlicz) atTop (𝓝 u₀.toMusielakOrlicz) :=
    ((FractionalMusielakSobolev.toMusielakOrliczCLM d s G Set.univ).continuous.tendsto u₀).comp
      hu_tend
  obtain ⟨φ, _, hae_r⟩ := exists_subseq_ae_tendsto_of_tendsto_orlicz_rad horlicz
  have hae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (u₀ x)) := by
    simpa [Measure.restrict_univ, FractionalMusielakSobolev.coeFn_def] using hae_r
  have hae_Q : ∀ᵐ x ∂volume, Tendsto (fun k ↦ u (φ k) (Q x)) atTop (𝓝 (u₀ (Q x))) :=
    Q.measurePreserving.quasiMeasurePreserving.ae hae
  have hae_eq : ∀ᵐ x ∂volume, ∀ k, u (φ k) (Q x) = u (φ k) x :=
    ae_all_iff.2 fun k ↦ hu_mem (φ k) Q
  filter_upwards [hae, hae_Q, hae_eq] with x hx hxQ heq
  exact tendsto_nhds_unique hxQ (hx.congr fun k ↦ (heq k).symm)

/-- The radial fractional Musielak--Sobolev Banach space
$W^{s, G_{x,y}}_{\mathrm{rad}}(\mathbb{R}^d)$ (`main.tex:377`). -/
abbrev RadialFractionalMusielakSobolev (d : ℕ) (s : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint G))] : Type :=
  ↥(radialSubmodule d s G)

instance instCompleteSpaceRadial (d : ℕ) (s : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint G))] :
    CompleteSpace (RadialFractionalMusielakSobolev d s G) :=
  (isClosed_radialSubmodule d s G).completeSpace_coe

theorem RadialFractionalMusielakSobolev.surjective_inclusionInDoubleDual {d : ℕ} {s : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))] {ℓ m : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (RadialFractionalMusielakSobolev d s G)) :=
  (radialSubmodule d s G).surjective_inclusionInDoubleDual (isClosed_radialSubmodule d s G)
    (FractionalMusielakSobolev.surjective_inclusionInDoubleDual hℓ hℓm hsc)

theorem RadialFractionalMusielakSobolev.exists_subseq_weak_tendsto {d : ℕ} {s : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))] {ℓ m : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    {u : ℕ → RadialFractionalMusielakSobolev d s G} (hbdd : ∃ R : ℝ, ∀ n, ‖u n‖ ≤ R) :
    ∃ u₀ : RadialFractionalMusielakSobolev d s G, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (RadialFractionalMusielakSobolev d s G) (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ (RadialFractionalMusielakSobolev d s G) u₀)) := by
  obtain ⟨R, hR⟩ := hbdd
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      (RadialFractionalMusielakSobolev.surjective_inclusionInDoubleDual hℓ hℓm hsc)
      ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨R, by
        rintro _ ⟨n, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]; exact hR n⟩))
    fun n ↦ mem_range_self n

/-- Continuous linear radial subcritical embedding operator
`W^{s, G_{x,y}}_{\mathrm{rad}}(\mathbb{R}^d) →L[ℝ] L^{\widehat{A}_x}(\mathbb{R}^d)`
(`Theorem \ref{thms}`). -/
def radialSubcriticalEmbeddingCLM {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hzero : UniformVanishAtZeroOn Set.univ (genNFunctionOfDensity a_A)
      (diagTrace (twoPointNFunctionOfDensity a)))
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity a_A))] :
    RadialFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) →L[ℝ]
      MusielakOrliczSpace ℝ (genNFunctionOfDensity a_A) volume :=
  (subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero).comp
    (radialSubmodule d s (twoPointNFunctionOfDensity a)).subtypeL

theorem coeFn_radialSubcriticalEmbeddingCLM {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hzero : UniformVanishAtZeroOn Set.univ (genNFunctionOfDensity a_A)
      (diagTrace (twoPointNFunctionOfDensity a)))
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity a_A))]
    (u : RadialFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a)) :
    (radialSubcriticalEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero u :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑(u :
      FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ) :=
  coeFn_subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero u.1

/-- `Theorem \ref{thms}` (Strauss radial compact embedding, `main.tex:380-383`, proved at
`main.tex:1177-1222`): under `(g_1)-(g_5)`, `(\mathcal{B}_f)`, `(A_1)`, `s * g^+ < d`, and
`\widehat{A}_x` satisfying `(\mathcal{B}_f)`, `\eqref{cA}`, `\eqref{2eq60}`, and `\eqref{mla1b}`,
the radial embedding `W^{s, G_{x,y}}_{\mathrm{rad}}(\mathbb{R}^d) ↪
L^{\widehat{A}_x}(\mathbb{R}^d)` is injective and compact (without assuming spatial radial
symmetry of `G_{x,y}`). -/
theorem thm_strauss {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hzero : UniformVanishAtZeroOn Set.univ (genNFunctionOfDensity a_A)
      (diagTrace (twoPointNFunctionOfDensity a)))
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity a_A))] :
    let T := radialSubcriticalEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero
    Function.Injective T ∧
      IsCompactOperator T ∧
      (∀ u, (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑u.1) ∧
      ∀ u : ℕ → RadialFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a),
        (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) →
        ∃ u₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 (T u₀)) := by
  intro T
  have hseq : ∀ u : ℕ → RadialFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a),
      (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) →
      ∃ u₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 (T u₀)) := by
    intro u ⟨M, hM⟩
    obtain ⟨u₀, φ, hφ, hw_rad⟩ := RadialFractionalMusielakSobolev.exists_subseq_weak_tendsto
      h.hg_lo h.hg_le h.hasUniformScalingBounds_univ ⟨M, hM⟩
    refine ⟨u₀, φ, hφ, ?_⟩
    let w_rad : ℕ → RadialFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) :=
      fun k ↦ u (φ k) - u₀
    let w : ℕ → FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ :=
      fun k ↦ (w_rad k).1
    have hw_rad_prop : ∀ k, IsRadiallySymmetric (w k) := fun k ↦ (w_rad k).2
    let M' : ℝ := max 1 (M + ‖u₀‖)
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hw_bdd : ∀ k, ‖w k‖ ≤ M' := fun k ↦
      ((norm_sub_le (u (φ k)).1 u₀.1).trans (add_le_add (hM (φ k)) le_rfl)).trans
        (le_max_right _ _)
    let ι := (radialSubmodule d s (twoPointNFunctionOfDensity a)).subtypeL
    have hw_weak0 : Tendsto (fun k ↦ toWeakSpace ℝ
        (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ) (w k))
        atTop (𝓝 (toWeakSpace ℝ
          (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ) 0)) := by
      have hsub := hw_rad.sub_const
        (toWeakSpace ℝ (RadialFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a)) u₀)
      rw [sub_self, ← (toWeakSpace ℝ
        (RadialFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a))).map_zero] at hsub
      have hc := ((WeakSpace.map ι).continuous.tendsto (toWeakSpace ℝ _ 0)).comp hsub
      rw [map_zero] at hc
      exact hc.congr fun k ↦ rfl
    -- Spatially constant Orlicz minorant F(t) = C₁ * uniformMinorant gMinus gPlus t
    obtain ⟨hC₁, hC₁₂, hbf_bd⟩ := assumesBf_iff.1 hbf
    have hbG : UniformUnitBoundsOn Set.univ (diagTrace (twoPointNFunctionOfDensity a)) C₁ C₂ :=
      uniformUnitBoundsOn_iff.2 ⟨hC₁, hC₁₂, fun x _ ↦ hbf_bd x (mem_univ x) x (mem_univ x)⟩
    have hmin_N : IsNFunction (uniformMinorant gMinus gPlus) := by
      rw [funext (uniformMinorant_def gMinus gPlus)]
      exact (isNFunctionDensity_uniformMinorantDensity h.hg_lo h.hg_le).isNFunction
    let F : ℝ → ℝ := fun t ↦ C₁ * uniformMinorant gMinus gPlus t
    have hF_nn : ∀ t, 0 ≤ F t := fun t ↦ mul_nonneg hC₁.le (hmin_N.nonneg t)
    have hF_le_G : ∀ x t, F t ≤ diagTrace (twoPointNFunctionOfDensity a) x t := fun x t ↦
      h.hasUniformScalingBounds_univ.diagTrace_univ.uniformMinorant_le
        h.isGenNFunction_univ.diagTrace h.hg_lo h.hg_le hbG (mem_univ x) t
    let K_G : ℝ := max 1 (simonenkoUpper gMinus gPlus M')
    have hKG_pos : 0 < K_G := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hw_G_int : ∀ k,
        Integrable (fun x ↦ diagTrace (twoPointNFunctionOfDensity a) x ‖w k x‖) volume ∧
        ∫ x, diagTrace (twoPointNFunctionOfDensity a) x ‖w k x‖ ∂volume ≤ K_G := fun k ↦ by
      have hi_r := integrable_of_memGenMusielakOrlicz h.isGenNFunction_univ.diagTrace
        h.hasUniformScalingBounds_univ.diagTrace_univ
        (MusielakOrliczSpace.memGenMusielakOrlicz (w k).toMusielakOrlicz)
      have hi : Integrable (fun x ↦ diagTrace (twoPointNFunctionOfDensity a) x ‖w k x‖) volume := by
        simpa [Measure.restrict_univ, FractionalMusielakSobolev.coeFn_def] using hi_r
      refine ⟨hi, ?_⟩
      have h1 := MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm h.hg_pos h.hg_le
        h.hasUniformScalingBounds_univ.diagTrace_univ (w k).toMusielakOrlicz
      rw [musielakIntegral_def, setIntegral_univ] at h1
      have hnorm_le : ‖(w k).toMusielakOrlicz‖ ≤ M' :=
        (FractionalMusielakSobolev.norm_toMusielakOrlicz_le (w k)).trans (hw_bdd k)
      exact (h1.trans (simonenkoUpper_mono_nonneg_ls h.hg_pos h.hg_le (norm_nonneg _)
        hnorm_le)).trans (le_max_right _ _)
    have hw_F_int : ∀ k, Integrable (fun x ↦ F ‖w k x‖) volume ∧
        ∫ x, F ‖w k x‖ ∂volume ≤ K_G := fun k ↦ by
      have hu_meas : AEStronglyMeasurable (⇑(w k)) volume := by
        simpa [Measure.restrict_univ] using (w k).aestronglyMeasurable
      have hF_meas : AEStronglyMeasurable (fun x ↦ F ‖w k x‖) volume :=
        (continuous_const.mul hmin_N.continuous).comp_aestronglyMeasurable hu_meas.norm
      have hi : Integrable (fun x ↦ F ‖w k x‖) volume :=
        (hw_G_int k).1.mono' hF_meas (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hF_nn _)]; exact hF_le_G x _)
      exact ⟨hi, (integral_mono hi (hw_G_int k).1 fun x ↦ hF_le_G x _).trans (hw_G_int k).2⟩
    -- Interior ball convergence ∫_{ball 0 R} \widehat{G}_x ‖w k x‖ → 0 for any R > 0
    have hdt := h.hasUniformScalingBounds_univ.diagTrace_univ.fracDonaldsonTrudingerOn
      h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi
    have hK₀ := h.hasUniformScalingBounds_univ.diagTrace_univ.uniformFracDTZeroBoundOn
      h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi hbG
    have hsg_G :=
      h.hasUniformScalingBounds_univ.diagTrace_univ.essentialSlowGrowthOn_fracSobolevConjugate
      h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le h.hs_lo h.hg_crit
      hbG hdt hK₀
    have hball_lim : ∀ R > 0, Tendsto (fun k ↦
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          diagTrace (twoPointNFunctionOfDensity a) x ‖w k x‖ ∂volume)
        atTop (𝓝 0) := fun R hR ↦ by
      rcases d with _ | d'
      · exact absurd h.hd_pos (lt_irrefl 0)
      let BR : Set (EuclideanSpace ℝ (Fin (d' + 1))) := Metric.ball 0 R
      have hBR_bdd : Bornology.IsBounded BR := Metric.isBounded_ball
      have hBR_lip : BR.IsLipschitzDomain (EuclideanSpace ℝ (Fin d')) :=
        Metric.isLipschitzDomain_ball_euclideanSpace 0 R
      obtain ⟨T_BR, _, hT_BR_coe, hT_BR_seq⟩ := thm2_bounded_compact_embedding hBR_bdd hBR_lip h
        hs_hi hbf (ha1.mono (subset_univ BR)) (hsg_G.mono (subset_univ BR))
      let S_R : FractionalMusielakSobolev (d' + 1) s (twoPointNFunctionOfDensity a) Set.univ →L[ℝ]
          MusielakOrliczSpace ℝ (diagTrace (twoPointNFunctionOfDensity a)) (volume.restrict BR) :=
        T_BR.comp (FractionalMusielakSobolev.restrict (subset_univ BR))
      have hSR_weak : Tendsto (fun k ↦
          toWeakSpace ℝ (MusielakOrliczSpace ℝ (diagTrace (twoPointNFunctionOfDensity a))
            (volume.restrict BR)) (S_R (w k)))
          atTop (𝓝 (toWeakSpace ℝ _ 0)) := by
        have hmap : ∀ z, WeakSpace.map S_R (toWeakSpace ℝ _ z) = toWeakSpace ℝ _ (S_R z) :=
          fun _ ↦ rfl
        have hc := ((WeakSpace.map S_R).continuous.tendsto (toWeakSpace ℝ _ 0)).comp hw_weak0
        rw [Function.comp_def] at hc
        simpa only [hmap, map_zero] using hc
      have hSR_coe : ∀ z, (S_R z : EuclideanSpace ℝ (Fin (d' + 1)) → ℝ) =ᵐ[volume.restrict BR]
          ⇑z := fun z ↦
        (hT_BR_coe (z.restrict (subset_univ BR))).trans
          (FractionalMusielakSobolev.coeFn_restrict (subset_univ BR) z)
      have hSR_int_eq : ∀ k,
          ∫ x in BR, diagTrace (twoPointNFunctionOfDensity a) x ‖w k x‖ ∂volume =
            musielakIntegral (diagTrace (twoPointNFunctionOfDensity a)) (S_R (w k))
              (volume.restrict BR) := fun k ↦ by
        rw [musielakIntegral_def]
        exact integral_congr_ae ((hSR_coe (w k)).symm.mono fun x hx ↦ by dsimp only; rw [hx])
      refine Tendsto.congr (fun k ↦ (hSR_int_eq k).symm) ?_
      refine tendsto_zero_of_subseq_tendsto_zero_ls
        (fun _ ↦ musielakIntegral_nonneg h.isGenNFunction_univ.diagTrace _ _) fun ns hns ↦ ?_
      let u_restr : ℕ → FractionalMusielakSobolev (d' + 1) s (twoPointNFunctionOfDensity a) BR :=
        fun j ↦ (w (ns j)).restrict (subset_univ BR)
      obtain ⟨u_lim, ψ, hψ, hlim_strong⟩ := hT_BR_seq u_restr ⟨M', fun j ↦
        (FractionalMusielakSobolev.norm_restrict_le (subset_univ BR) _).trans (hw_bdd (ns j))⟩
      have hz0 : T_BR u_lim = 0 := by
        have : IsFiniteMeasure (volume.restrict BR) := ⟨by simpa using hBR_bdd.measure_lt_top⟩
        apply MusielakOrliczSpace.dualityCLM_injective
        ext v
        rw [map_zero, zero_apply]
        let Λ : StrongDual ℝ (MusielakOrliczSpace ℝ
            (diagTrace (twoPointNFunctionOfDensity a)) (volume.restrict BR)) :=
          (MusielakOrliczSpace.dualityPairing (E := ℝ)
            (Φ := diagTrace (twoPointNFunctionOfDensity a)) (μ := volume.restrict BR)).flip v
        have hΛ_weak : Tendsto (fun j ↦ Λ (S_R (w (ns (ψ j))))) atTop (𝓝 0) := by
          have hc : Continuous (fun q :
              WeakSpace ℝ (MusielakOrliczSpace ℝ
                (diagTrace (twoPointNFunctionOfDensity a)) (volume.restrict BR)) ↦
              (topDualPairing ℝ (MusielakOrliczSpace ℝ
                (diagTrace (twoPointNFunctionOfDensity a)) (volume.restrict BR))).flip q Λ) :=
            WeakBilin.eval_continuous _ Λ
          have h1 := ((hc.tendsto (toWeakSpace ℝ _ 0)).comp hSR_weak).comp
            (hns.comp hψ).tendsto_atTop
          change Tendsto (fun j ↦ Λ (S_R (w (ns (ψ j))))) atTop (𝓝 (Λ 0)) at h1
          rwa [map_zero] at h1
        have hΛ_strong : Tendsto (fun j ↦ Λ (S_R (w (ns (ψ j))))) atTop (𝓝 (Λ (T_BR u_lim))) :=
          (Λ.continuous.tendsto (T_BR u_lim)).comp hlim_strong
        exact tendsto_nhds_unique hΛ_strong hΛ_weak
      rw [hz0] at hlim_strong
      refine ⟨ψ, hψ, ?_⟩
      have hnorm0 : Tendsto (fun j ↦ ‖T_BR (u_restr (ψ j))‖) atTop (𝓝 0) := by
        simpa only [sub_zero] using tendsto_iff_norm_sub_tendsto_zero.1 hlim_strong
      exact (MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero
        h.hg_pos h.hg_le h.hasUniformScalingBounds_univ.diagTrace_univ
        (fun j ↦ T_BR (u_restr (ψ j)))).1 hnorm0
    -- Sphere packing + radial invariance implies sup_y ∫_{ball y 1} F ‖w k x‖ → 0
    have hsup_F : Tendsto (fun k ↦
        ⨆ y : EuclideanSpace ℝ (Fin d), ∫ x in Metric.ball y 1, F ‖w k x‖ ∂volume)
        atTop (𝓝 0) := by
      have hbdd_sup : ∀ k, BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦
          ∫ x in Metric.ball y 1, F ‖w k x‖ ∂volume) := fun k ↦
        ⟨∫ x, F ‖w k x‖ ∂volume, by
          rintro _ ⟨y, rfl⟩
          exact setIntegral_le_integral (hw_F_int k).1 (Eventually.of_forall fun x ↦ hF_nn _)⟩
      have hsup_nn : ∀ k, 0 ≤ ⨆ y : EuclideanSpace ℝ (Fin d),
          ∫ x in Metric.ball y 1, F ‖w k x‖ ∂volume := fun k ↦
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ hF_nn _).trans
          (le_ciSup (hbdd_sup k) 0)
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * K_G / ε)
      let m : ℕ := m₀ + 1
      have hm_pos_real : (0 : ℝ) < m := by positivity
      have hKG_div_m : K_G / (m : ℝ) ≤ ε / 2 := by
        have hm_gt : 2 * K_G / ε < (m : ℝ) := by
          dsimp [m]; push_cast; linarith
        have h1 : 2 * K_G < (m : ℝ) * ε := (div_lt_iff₀ hε).1 hm_gt
        exact (div_le_div_iff₀ hm_pos_real zero_lt_two).2 (by linarith)
      have hdim2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
        rw [finrank_euclideanSpace_fin]; exact h.hd2
      filter_upwards [(hball_lim ((m : ℝ) + 1) (by positivity)).eventually
        (Iio_mem_nhds (half_pos hε))] with k hk_in
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsup_nn k)]
      refine lt_of_le_of_lt ?_ (half_lt_self hε)
      refine ciSup_le fun y ↦ ?_
      rcases le_or_gt (m : ℝ) ‖y‖ with hy_out | hy_in
      · obtain ⟨Q, hQ_disj⟩ := exists_disjoint_linearIsometry_balls hdim2 m zero_lt_one
          (by simpa [mul_one] using hy_out)
        -- Radial invariance of the ball integral for each Q i
        have hrot_eq : ∀ i : Fin m,
            ∫ x in Metric.ball (Q i y) 1, F ‖w k x‖ ∂volume =
              ∫ x in Metric.ball y 1, F ‖w k x‖ ∂volume := fun i ↦ by
          have hae_inv : (fun x ↦ F ‖w k x‖) =ᵐ[volume] fun x ↦ F ‖w k ((Q i).symm x)‖ :=
            (hw_rad_prop k (Q i).symm).symm.mono fun x hx ↦ by dsimp only; rw [hx]
          have h1 : ∫ x in Metric.ball (Q i y) 1, F ‖w k x‖ ∂volume =
              ∫ x in Metric.ball (Q i y) 1, F ‖w k ((Q i).symm x)‖ ∂volume :=
            setIntegral_congr_ae measurableSet_ball (hae_inv.mono fun _ hx _ ↦ hx)
          have hiff : ∀ x, x ∈ Metric.ball (Q i y) 1 ↔ (Q i).symm x ∈ Metric.ball y 1 :=
            fun x ↦ by
              simp only [Metric.mem_ball]
              have hd := (Q i).symm.isometry.dist_eq x (Q i y)
              rw [LinearIsometryEquiv.symm_apply_apply] at hd
              rw [hd]
          have hind_comp : (Metric.ball (Q i y) 1).indicator (fun x ↦ F ‖w k ((Q i).symm x)‖) =
              fun x ↦ (Metric.ball y 1).indicator (fun z ↦ F ‖w k z‖) ((Q i).symm x) := by
            ext x
            by_cases hx : (Q i).symm x ∈ Metric.ball y 1
            · rw [Set.indicator_of_mem ((hiff x).2 hx), Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem (mt (hiff x).1 hx), Set.indicator_of_notMem hx]
          rw [h1, ← integral_indicator measurableSet_ball, hind_comp,
            ((Q i).symm.measurePreserving).integral_comp
              ((Q i).symm.toHomeomorph.measurableEmbedding),
            integral_indicator measurableSet_ball]
        -- Pairwise disjointness sum bound
        have hsum_le : ∑ i : Fin m, ∫ x in Metric.ball (Q i y) 1, F ‖w k x‖ ∂volume ≤ K_G := by
          have hpt_sum : ∀ x, ∑ i : Fin m,
              (Metric.ball (Q i y) 1).indicator (fun z ↦ F ‖w k z‖) x ≤ F ‖w k x‖ := fun x ↦ by
            by_cases hex : ∃ i : Fin m, x ∈ Metric.ball (Q i y) 1
            · obtain ⟨i₀, hi₀⟩ := hex
              have hrest : ∀ j : Fin m, j ≠ i₀ →
                  (Metric.ball (Q j y) 1).indicator (fun z ↦ F ‖w k z‖) x = 0 := fun j hj ↦
                Set.indicator_of_notMem
                  (fun hxj ↦ Set.disjoint_left.1 (hQ_disj hj) hxj hi₀) _
              rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ hrest j hj)
                (fun hnot ↦ absurd (Finset.mem_univ i₀) hnot), Set.indicator_of_mem hi₀]
            · push Not at hex
              rw [Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hex i) _]
              exact hF_nn _
          have hind_int : ∀ i : Fin m,
              Integrable (fun x ↦ (Metric.ball (Q i y) 1).indicator (fun z ↦ F ‖w k z‖) x)
                volume := fun i ↦
            (hw_F_int k).1.integrableOn.integrable_indicator measurableSet_ball
          obtain ⟨hsum_int, hsum_eq_int⟩ :=
            finset_sum_integrable_and_integral_ls Finset.univ fun i _ ↦ hind_int i
          have h1 := integral_mono hsum_int (hw_F_int k).1 hpt_sum
          rw [hsum_eq_int] at h1
          have heq_sum : (∑ i : Fin m,
              ∫ x, (Metric.ball (Q i y) 1).indicator (fun z ↦ F ‖w k z‖) x ∂volume) =
              ∑ i : Fin m, ∫ x in Metric.ball (Q i y) 1, F ‖w k x‖ ∂volume :=
            Finset.sum_congr rfl fun i _ ↦ integral_indicator measurableSet_ball
          rw [heq_sum] at h1
          exact h1.trans (hw_F_int k).2
        have hsum_rot : (∑ i : Fin m, ∫ x in Metric.ball (Q i y) 1, F ‖w k x‖ ∂volume) =
            (m : ℝ) * ∫ x in Metric.ball y 1, F ‖w k x‖ ∂volume := by
          rw [Finset.sum_congr rfl fun i _ ↦ hrot_eq i, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        rw [hsum_rot] at hsum_le
        have hdiv : ∫ x in Metric.ball y 1, F ‖w k x‖ ∂volume ≤ K_G / (m : ℝ) :=
          (le_div_iff₀' hm_pos_real).2 hsum_le
        exact hdiv.trans hKG_div_m
      · have hsub_ball : Metric.ball y 1 ⊆ Metric.ball 0 ((m : ℝ) + 1) := fun x hx ↦ by
          rw [Metric.mem_ball, dist_zero_right]
          have hxy : ‖x - y‖ < 1 := by simpa [dist_eq_norm] using hx
          linarith [norm_sub_norm_le x y]
        have h1 : ∫ x in Metric.ball y 1, F ‖w k x‖ ∂volume ≤
            ∫ x in Metric.ball 0 ((m : ℝ) + 1), F ‖w k x‖ ∂volume :=
          setIntegral_mono_set (hw_F_int k).1.integrableOn
            (Eventually.of_forall fun _ ↦ hF_nn _) (Eventually.of_forall hsub_ball)
        have h2 : ∫ x in Metric.ball 0 ((m : ℝ) + 1), F ‖w k x‖ ∂volume ≤
            ∫ x in Metric.ball 0 ((m : ℝ) + 1),
              diagTrace (twoPointNFunctionOfDensity a) x ‖w k x‖ ∂volume :=
          setIntegral_mono_on (hw_F_int k).1.integrableOn (hw_G_int k).1.integrableOn
            measurableSet_ball fun x _ ↦ hF_le_G x _
        exact (h1.trans h2).trans hk_in.le
    -- Apply master concentration-vanishing theorem to w_k
    have hw_sub0 := tendsto_subcritical_zero_of_sup_ball_minorant h hs_hi hbf ha1 hca hbf_A hsg
      hzero ⟨M', hw_bdd⟩ (fun _ t ↦ hF_nn t) (fun k ↦ (hw_F_int k).1)
      (fun δ hδ ↦ ⟨F δ, mul_pos hC₁ (hmin_N.pos_of_ne_zero hδ.ne'), fun _ t ht ↦ by
        dsimp only [F]
        rw [← hmin_N.abs t]
        exact mul_le_mul_of_nonneg_left
          (hmin_N.strictMonoOn_Ici.monotoneOn hδ.le (hδ.le.trans ht) ht) hC₁.le⟩)
      zero_lt_one hsup_F
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (tendsto_iff_norm_sub_tendsto_zero.1 hw_sub0).congr fun k ↦ ?_
    rw [sub_zero, ← map_sub]
    rfl
  refine ⟨?_, isCompactOperator_of_seq_precompact_ls T hseq,
    coeFn_radialSubcriticalEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero, hseq⟩
  intro u v huv
  apply Subtype.ext
  apply FractionalMusielakSobolev.ext
  have hae_vol : (⇑u.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑v.1 := by
    have h1 := coeFn_radialSubcriticalEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero u
    have h2 := coeFn_radialSubcriticalEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero v
    have h3 : (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] T v := by rw [huv]
    exact h1.symm.trans (h3.trans h2)
  simpa [Measure.restrict_univ] using hae_vol

end
end
end Papers.arxiv_2302_09073
