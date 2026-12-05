module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher and William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617v1, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy3BConv

import Papers.arxiv_2309_13617.Cauchy3AlphaNonvacuity
import all Papers.arxiv_2309_13617.Cauchy3BModal

/-!
# Problem 3b: Joint Standing-Hypothesis Non-Vacuity for Theorem 3.2 (`arXiv:2309.13617v1`)

Formalizes the unconditional joint standing-hypothesis non-vacuity witness
`nonvacuity_thm_convfrozenNewtonplus_regbyalpha` for `thm_convfrozenNewtonplus_regbyalpha`
(`thm:convfrozenNewtonplus regbyalpha`, `fracCauchy.tex:1262–1272`) on `(L = 1, lbar = 2, s = 4)`,
using the `α`-independent family `exists_witness_state3Alpha_family` on `State3Alpha 1 2 4`,
strictly nonzero noisy data `f₁δ`, genuinely perturbed initial guesses `ξ₀ ≠ ξ_dag`, the
schedule `α δ = 1 - δ / 2 → 1⁻`, and the stopping rule `n_star δ = ⌊log(1/δ) / log 2⌋₊ + 1`.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma pt2_bot_mem_closure_stripRect {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    pt2 x 0 ∈ closure (stripRect 1 0 2) := by
  let seq : ℕ → Plane2 := fun n ↦ pt2 x ((n : ℝ) + 2)⁻¹
  have hmem : ∀ n : ℕ, seq n ∈ stripRect 1 0 2 := fun n ↦ by
    have hnpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [mem_stripRect_iff, pt2_zero, pt2_one]
    exact ⟨hx, ⟨inv_pos.mpr hnpos, (inv_lt_one_of_one_lt₀ hgt1).trans (by norm_num)⟩⟩
  have hlim : Tendsto seq atTop (𝓝 (pt2 x 0)) :=
    (continuous_pt2_right x).continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hmem)

private lemma pt2_one_mem_closure_stripRect {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 2) :
    pt2 1 y ∈ closure (stripRect 1 0 2) := by
  let seq : ℕ → Plane2 := fun n ↦ pt2 (1 - ((n : ℝ) + 2)⁻¹) y
  have hmem : ∀ n : ℕ, seq n ∈ stripRect 1 0 2 := fun n ↦ by
    have hnpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [mem_stripRect_iff, pt2_zero, pt2_one]
    exact ⟨⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt1), sub_lt_self 1 (inv_pos.mpr hnpos)⟩, hy⟩
  have hlim : Tendsto seq atTop (𝓝 (pt2 1 y)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hx : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    exact (continuous_pt2_left y).continuousAt.tendsto.comp hx
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hmem)

private lemma lp_ne_zero_of_ae_eq_one {a b : ℝ} (hab : a < b)
    (w : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hw : (w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (1 : ℝ)) : w ≠ 0 := by
  intro h0
  have hne : volume.restrict (Ioo a b) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; linarith
  have _ : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.mpr hne
  have hae : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Ioo a b)] (0 : ℝ → ℝ) :=
    hw.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 _)
  obtain ⟨_, hx⟩ := hae.exists
  norm_num at hx

private lemma f1_ne_zero_of_ae_eq_id {f₁ : IntervalL2 1}
    (hf₁ : (f₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ x) : f₁ ≠ 0 := by
  intro h0
  have hne : volume.restrict (Ioo (0 : ℝ) 1) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; norm_num
  have _ : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_neBot.mpr hne
  have hae : (fun x : ℝ ↦ x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (0 : ℝ → ℝ) :=
    hf₁.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 _)
  obtain ⟨x, hx0, hx_mem⟩ := (hae.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact hx_mem.1.ne' hx0

private lemma extract_single_witness_props {s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {up um : HoldAllSobolev 1 2 s} {ℓ : IntervalH1 1} {gam f : IntervalL2 1}
    {h2P : LateralL2 0 2}
    (h : ftilAlphaSingleRawOp hL hl hs (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) 1 1 up um ℓ gam =
      dataVecSingle3Alpha 1 2 hL f 0 h2P h2P) :
    horizTraceValCLM hL hs 0 (up + um) = f ∧
    lateralRobinCLM hl hs 1 0 1 0 (up + um) = (2 : ℝ) • h2P ∧
    impedanceGraphL2 hL hs (up + um) ℓ gam = 0 := by
  have hbP : horizTraceValCLM hL hs 0 up = (1 / 2 : ℝ) • f := by
    have h1 := congrArg (fun z : ObsSingle3Alpha 1 0 2 ↦ z.snd.fst.fst) h
    simpa only [ftilAlphaSingleRawOp_def, dataVecSingle3Alpha_def, mkObsSingle3Alpha_def,
      WithLp.toLp_fst, WithLp.toLp_snd, map_zero, add_zero] using h1
  have hbM : horizTraceValCLM hL hs 0 um = (1 / 2 : ℝ) • f := by
    have h1 := congrArg (fun z : ObsSingle3Alpha 1 0 2 ↦ z.snd.fst.snd) h
    simpa only [ftilAlphaSingleRawOp_def, dataVecSingle3Alpha_def, mkObsSingle3Alpha_def,
      WithLp.toLp_fst, WithLp.toLp_snd, map_zero, sub_zero] using h1
  have hlatP : lateralRobinCLM hl hs 1 0 1 0 up = h2P := by
    have h1 := congrArg (fun z : ObsSingle3Alpha 1 0 2 ↦ z.snd.snd.fst.fst) h
    simpa only [ftilAlphaSingleRawOp_def, dataVecSingle3Alpha_def, mkObsSingle3Alpha_def,
      WithLp.toLp_fst, WithLp.toLp_snd] using h1
  have hlatM : lateralRobinCLM hl hs 1 0 1 0 um = h2P := by
    have h1 := congrArg (fun z : ObsSingle3Alpha 1 0 2 ↦ z.snd.snd.fst.snd) h
    simpa only [ftilAlphaSingleRawOp_def, dataVecSingle3Alpha_def, mkObsSingle3Alpha_def,
      WithLp.toLp_fst, WithLp.toLp_snd] using h1
  have himp : impedanceGraphL2 hL hs (up + um) ℓ gam = 0 := by
    have h1 := congrArg (fun z : ObsSingle3Alpha 1 0 2 ↦ z.snd.snd.snd) h
    simpa only [ftilAlphaSingleRawOp_def, dataVecSingle3Alpha_def, mkObsSingle3Alpha_def,
      WithLp.toLp_snd] using h1
  refine ⟨?_, ?_, himp⟩
  · rw [map_add, hbP, hbM, ← add_smul]; norm_num
  · rw [map_add, hlatP, hlatM, ← two_smul ℝ h2P]

private lemma lateralRobinCLM_ne_zero_of_c2Ext_right {s : ℝ} (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u : HoldAllSobolev 1 2 s} {h2P : LateralL2 0 2}
    (hlat : lateralRobinCLM hl hs 1 0 1 0 u = (2 : ℝ) • h2P)
    (hu_right : ∀ y ∈ Ioo (0 : ℝ) 2, FractionalSobolev.c2Ext (stripRect 1 0 2) u (pt2 1 y) = 1) :
    h2P ≠ 0 := by
  intro h0
  have hsnd0 : (lateralRobinCLM hl hs 1 0 1 0 u).snd = 0 := by
    rw [hlat, h0, smul_zero, WithLp.zero_snd]
  have hae : ((lateralRobinCLM hl hs 1 0 1 0 u).snd : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [(lateralRobinCLM_ae_eq hl hs 1 0 1 0 u).2,
      ae_restrict_mem measurableSet_Ioo] with y hy hy_mem
    rw [hy, hu_right y hy_mem, one_mul, zero_mul, add_zero]
  exact lp_ne_zero_of_ae_eq_one hl _ hae hsnd0

private lemma regbyalpha_witness_nondeg {s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {f₁ f₂ : IntervalL2 1} {h2P₁ h2P₂ : LateralL2 0 2} {ξ_star : State3Alpha 1 2 s}
    (hF_half : ftilAlphaOp hL hl hs (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) 1 1 f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂ ξ_star = 0)
    (hu1_ext : ∀ p ∈ closure (stripRect 1 0 2),
      FractionalSobolev.c2Ext (stripRect 1 0 2)
        (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star) p = p 0)
    (hu2_ext : ∀ p ∈ closure (stripRect 1 0 2),
      FractionalSobolev.c2Ext (stripRect 1 0 2)
        (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) p = 1) :
    f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ h2P₁ ≠ 0 ∧ h2P₂ ≠ 0 ∧
    impedanceGraphL2 hL hs (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)
      (state3AlphaEll ξ_star) (state3AlphaGam1 ξ_star) = 0 ∧
    impedanceGraphL2 hL hs (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star)
      (state3AlphaEll ξ_star) (state3AlphaGam2 ξ_star) = 0 := by
  rw [ftilAlphaOp_def, sub_eq_zero, ftilAlphaRawOp_def, dataVec3Alpha_def] at hF_half
  obtain ⟨htr1, hlat1, hB_dag₁⟩ := extract_single_witness_props hL hl hs
    (congrArg (fun z : Obs3Alpha 1 2 ↦ z.fst) hF_half)
  obtain ⟨htr2, hlat2, hB_dag₂⟩ := extract_single_witness_props hL hl hs
    (congrArg (fun z : Obs3Alpha 1 2 ↦ z.snd) hF_half)
  have hf₁_ne : f₁ ≠ 0 := by
    refine f1_ne_zero_of_ae_eq_id ?_
    filter_upwards [horizTraceValCLM_ae_eq hL hs 0 (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star),
      ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    rw [← htr1, hx, hu1_ext (pt2 x 0) (pt2_bot_mem_closure_stripRect hx_mem), pt2_zero]
  have hf₂_ne : f₂ ≠ 0 := by
    refine lp_ne_zero_of_ae_eq_one hL f₂ ?_
    filter_upwards [horizTraceValCLM_ae_eq hL hs 0 (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star),
      ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    rw [← htr2, hx, hu2_ext (pt2 x 0) (pt2_bot_mem_closure_stripRect hx_mem)]
  have hh2P₁_ne : h2P₁ ≠ 0 := lateralRobinCLM_ne_zero_of_c2Ext_right hl hs hlat1 fun y hy ↦ by
    rw [hu1_ext (pt2 1 y) (pt2_one_mem_closure_stripRect hy), pt2_zero]
  have hh2P₂_ne : h2P₂ ≠ 0 := lateralRobinCLM_ne_zero_of_c2Ext_right hl hs hlat2 fun y hy ↦
    hu2_ext (pt2 1 y) (pt2_one_mem_closure_stripRect hy)
  exact ⟨hf₁_ne, hf₂_ne, hh2P₁_ne, hh2P₂_ne, hB_dag₁, hB_dag₂⟩

private lemma modalDiffSeries_zero (L lbar α x y : ℝ) :
    modalDiffSeries L lbar α 0 x y = 0 := by
  have hdef : modalDiffSeries L lbar α 0 x y =
      ∑' k : ℕ, (0 : ℕ → ℝ) k * revModeProfileDiff α (√(dirEigVal L k)) lbar y *
        dirSineL L k x := rfl
  rw [hdef]
  simp only [Pi.zero_apply, zero_mul, tsum_zero]

private lemma regbyalpha_modal_zero_props {s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ_star : State3Alpha 1 2 s) :
    Summable (fun k : ℕ ↦
      (dirEigVal 1 k + 1) * Real.exp (√(dirEigVal 1 k) * (3 / 2 : ℝ)) * |(0 : ℕ → ℝ) k|) ∧
    (∀ ⦃α : ℝ⦄, α ∈ Ico (1 / 2 : ℝ) 1 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) (3 / 2),
      FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star) (pt2 x y) -
        FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star) (pt2 x y) =
        modalDiffSeries 1 2 α 0 x y) ∧
    (∀ ⦃α : ℝ⦄, α ∈ Ico (1 / 2 : ℝ) 1 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) (3 / 2),
      FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (pt2 x y) -
        FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (pt2 x y) =
        modalDiffSeries 1 2 α 0 x y) := by
  refine ⟨by simpa only [Pi.zero_apply, abs_zero, mul_zero] using summable_zero, ?_, ?_⟩
  · intro α _ x _ y _
    rw [sub_self, modalDiffSeries_zero]
  · intro α _ x _ y _
    rw [sub_self, modalDiffSeries_zero]

private lemma c2Ext_lipschitz_congr {s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u v : HoldAllSobolev 1 2 s} (h : u = v)
    (hv : LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2) v) q e2Plane) p)
      (closure (stripRect 1 0 2))) :
    LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2) u) q e2Plane) p)
      (closure (stripRect 1 0 2)) := by
  subst h; exact hv

private lemma clm_add_smul_eq_left {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {x y : E} (t : ℝ)
    (hy : T y = 0) : T (x + t • y) = T x := by
  rw [T.map_add, T.map_smul, hy, smul_zero, add_zero]

private lemma state3Alpha_pert_u1_eq {s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ_star δξ ξ₀ : State3Alpha 1 2 s) (f₁ : IntervalL2 1) (t : ℝ)
    (hξ₀ : ξ₀ = ξ_star + t • δξ) (hδξ : δξ = mkState3Alpha 0 0 0 0 0 f₁ f₁) :
    state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀ = state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star := by
  have h1 : state3AlphaUp1 ξ₀ = state3AlphaUp1 ξ_star := by
    rw [hξ₀, clm_add_smul_eq_left _ t (by rw [hδξ, state3AlphaUp1_mk])]
  have h2 : state3AlphaUm1 ξ₀ = state3AlphaUm1 ξ_star := by
    rw [hξ₀, clm_add_smul_eq_left _ t (by rw [hδξ, state3AlphaUm1_mk])]
  rw [h1, h2]

private lemma state3Alpha_pert_u2_eq {s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ_star δξ ξ₀ : State3Alpha 1 2 s) (f₁ : IntervalL2 1) (t : ℝ)
    (hξ₀ : ξ₀ = ξ_star + t • δξ) (hδξ : δξ = mkState3Alpha 0 0 0 0 0 f₁ f₁) :
    state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀ = state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star := by
  have h1 : state3AlphaUp2 ξ₀ = state3AlphaUp2 ξ_star := by
    rw [hξ₀, clm_add_smul_eq_left _ t (by rw [hδξ, state3AlphaUp2_mk])]
  have h2 : state3AlphaUm2 ξ₀ = state3AlphaUm2 ξ_star := by
    rw [hξ₀, clm_add_smul_eq_left _ t (by rw [hδξ, state3AlphaUm2_mk])]
  rw [h1, h2]

private lemma regbyalpha_pert_witness {s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {f₁ : IntervalL2 1} (hf₁_ne : f₁ ≠ 0) (ξ_star : State3Alpha 1 2 s)
    (hLip1 : LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2)
        (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)) q e2Plane) p)
      (closure (stripRect 1 0 2)))
    (hLip2 : LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2)
        (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star)) q e2Plane) p)
      (closure (stripRect 1 0 2)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ξ₀ : State3Alpha 1 2 s,
      ξ₀ ≠ ξ_star ∧ 0 < ‖ξ₀ - ξ_star‖ ∧ ‖ξ₀ - ξ_star‖ < ρ / 4 ∧
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) ∧
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) := by
  obtain ⟨δξ, hδξ_eq⟩ : ∃ d : State3Alpha 1 2 s, d = mkState3Alpha 0 0 0 0 0 f₁ f₁ := ⟨_, rfl⟩
  have hδξ_ne : δξ ≠ 0 := fun h0 ↦ hf₁_ne (by
    have h := congrArg state3AlphaGam1 h0
    simpa only [hδξ_eq, state3AlphaGam1_mk, map_zero] using h)
  have hδξ_pos : 0 < ‖δξ‖ := norm_pos_iff.mpr hδξ_ne
  let t : ℝ := ρ / (8 * ‖δξ‖)
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  obtain ⟨ξ₀, hξ₀_eq⟩ : ∃ ξ : State3Alpha 1 2 s, ξ = ξ_star + t • δξ := ⟨_, rfl⟩
  have hnorm_ξ₀ : ‖ξ₀ - ξ_star‖ = ρ / 8 := by
    rw [hξ₀_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nn]
    dsimp only [t]; field_simp [hδξ_pos.ne']
  have hξ₀_pos : 0 < ‖ξ₀ - ξ_star‖ := by rw [hnorm_ξ₀]; linarith
  have hξ₀_ne : ξ₀ ≠ ξ_star := sub_ne_zero.mp (norm_pos_iff.mp hξ₀_pos)
  have hξ₀_lt : ‖ξ₀ - ξ_star‖ < ρ / 4 := by rw [hnorm_ξ₀]; linarith
  exact ⟨ξ₀, hξ₀_ne, hξ₀_pos, hξ₀_lt,
    c2Ext_lipschitz_congr (state3Alpha_pert_u1_eq ξ_star δξ ξ₀ f₁ t hξ₀_eq hδξ_eq) hLip1,
    c2Ext_lipschitz_congr (state3Alpha_pert_u2_eq ξ_star δξ ξ₀ f₁ t hξ₀_eq hδξ_eq) hLip2⟩

private lemma regbyalpha_noise_and_alpha {f₁ : IntervalL2 1} (hf₁_ne : f₁ ≠ 0) (f₂ : IntervalL2 1) :
    let α : ℝ → ℝ := fun δ ↦ 1 - δ / 2
    let f₁δ : ℝ → IntervalL2 1 := fun δ ↦ f₁ + (δ / (2 * ‖f₁‖)) • f₁
    (∀ᶠ δ in nhdsWithin 0 (Ioi 0), α δ ∈ Ioo 0 1) ∧
    Tendsto α (nhdsWithin 0 (Ioi 0)) (𝓝 1) ∧
    (∀ᶠ δ in nhdsWithin 0 (Ioi 0), f₁δ δ ≠ f₁ ∧
      √(‖f₁δ δ - f₁‖ ^ 2 + ‖((0 : ℝ → IntervalL2 1) δ) - 0‖ ^ 2 +
        ‖f₂ - f₂‖ ^ 2 + ‖((0 : ℝ → IntervalL2 1) δ) - 0‖ ^ 2) ≤ δ) := by
  intro α f₁δ
  have hα_lim : Tendsto α (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    have hcont : ContinuousAt α 0 := by dsimp only [α]; fun_prop
    simpa only [α, zero_div, sub_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hα_in : ∀ᶠ δ in nhdsWithin 0 (Ioi 0), α δ ∈ Ioo 0 1 := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)),
      self_mem_nhdsWithin] with δ (hδ2 : δ < 2) (hδ0 : 0 < δ)
    exact ⟨by dsimp only [α]; linarith, by dsimp only [α]; linarith⟩
  have hf₁_norm : 0 < ‖f₁‖ := norm_pos_iff.mpr hf₁_ne
  have hnoise_all : ∀ᶠ δ in nhdsWithin 0 (Ioi 0), f₁δ δ ≠ f₁ ∧
      √(‖f₁δ δ - f₁‖ ^ 2 + ‖((0 : ℝ → IntervalL2 1) δ) - 0‖ ^ 2 +
        ‖f₂ - f₂‖ ^ 2 + ‖((0 : ℝ → IntervalL2 1) δ) - 0‖ ^ 2) ≤ δ := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ0 : 0 < δ)
    have hcoeff_pos : 0 < δ / (2 * ‖f₁‖) := div_pos hδ0 (by positivity)
    have hdiff_ne : f₁δ δ - f₁ ≠ 0 := by
      dsimp only [f₁δ]; rw [add_sub_cancel_left]
      exact smul_ne_zero hcoeff_pos.ne' hf₁_ne
    have hnorm_diff : ‖f₁δ δ - f₁‖ = δ / 2 := by
      dsimp only [f₁δ]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hcoeff_pos.le]
      field_simp [hf₁_norm.ne']
    refine ⟨sub_ne_zero.mp hdiff_ne, ?_⟩
    rw [hnorm_diff, Pi.zero_apply, sub_self, norm_zero]
    norm_num; rw [Real.sqrt_sq (by linarith)]; linarith
  exact ⟨hα_in, hα_lim, hnoise_all⟩

private lemma regbyalpha_stop_schedule_props :
    let n_star : ℝ → ℕ := fun δ ↦ Nat.floor (Real.log (1 / δ) / Real.log 2) + 1
    Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop ∧
    Tendsto (fun δ ↦ δ ^ 2 / ((1 : ℝ) * (1 / 2 : ℝ) ^ (n_star δ - 1)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  intro n_star
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_top : Tendsto (fun δ : ℝ ↦ Real.log (1 / δ) / Real.log 2)
      (nhdsWithin 0 (Ioi 0)) atTop := by
    have h1 : Tendsto (fun δ : ℝ ↦ Real.log (1 / δ)) (nhdsWithin 0 (Ioi 0)) atTop :=
      (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr fun δ ↦ by
        simp only [Function.comp_apply, one_div]
    exact h1.atTop_div_const hlog2_pos
  have hn_top : Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop := by
    rw [Filter.tendsto_atTop]; intro N
    filter_upwards [hlog_top.eventually_ge_atTop (N : ℝ)] with δ hδ
    exact le_trans (Nat.le_floor hδ) (Nat.le_succ _)
  have hstop : Tendsto (fun δ ↦ δ ^ 2 / ((1 : ℝ) * (1 / 2 : ℝ) ^ (n_star δ - 1)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Eventually.of_forall fun δ ↦ by positivity) ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos),
      self_mem_nhdsWithin] with δ hδ1 (hδ0 : 0 < δ)
    have hx_nn : 0 ≤ Real.log (1 / δ) / Real.log 2 :=
      div_nonneg (Real.log_pos (one_lt_one_div hδ0 hδ1)).le hlog2_pos.le
    have hpow_le : (2 : ℝ) ^ Nat.floor (Real.log (1 / δ) / Real.log 2) ≤ 1 / δ := by
      calc (2 : ℝ) ^ Nat.floor (Real.log (1 / δ) / Real.log 2)
          = (2 : ℝ) ^ ((Nat.floor (Real.log (1 / δ) / Real.log 2) : ℕ) : ℝ) :=
            (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (Real.log (1 / δ) / Real.log 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hx_nn)
        _ = Real.exp (Real.log 2 * (Real.log (1 / δ) / Real.log 2)) :=
            Real.rpow_def_of_pos (by norm_num) _
        _ = Real.exp (Real.log (1 / δ)) := by rw [mul_div_cancel₀ _ hlog2_pos.ne']
        _ = 1 / δ := Real.exp_log (one_div_pos.mpr hδ0)
    have hsub : n_star δ - 1 = Nat.floor (Real.log (1 / δ) / Real.log 2) := Nat.add_sub_cancel _ 1
    rw [hsub, one_mul, one_div, inv_pow, div_inv_eq_mul]
    calc δ ^ 2 * (2 : ℝ) ^ Nat.floor (Real.log (1 / δ) / Real.log 2)
        ≤ δ ^ 2 * (1 / δ) := mul_le_mul_of_nonneg_left hpow_le (sq_nonneg δ)
      _ = δ := by field_simp [hδ0.ne']
  exact ⟨hn_top, hstop⟩

private lemma witness_regbyalpha_univ {s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {f₁ f₂ : IntervalL2 1} {h2P₁ h2P₂ : LateralL2 0 2} (ξ_star : State3Alpha 1 2 s)
    (hB_dag₁ : impedanceGraphL2 hL hs (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)
      (state3AlphaEll ξ_star) (state3AlphaGam1 ξ_star) = 0)
    (hB_dag₂ : impedanceGraphL2 hL hs (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star)
      (state3AlphaEll ξ_star) (state3AlphaGam2 ξ_star) = 0)
    (hP : penaltyOp3Alpha hL 2 s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
    (hW_dag : ∀ x ∈ Icc (0 : ℝ) 1,
      stripWronskianA hL (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)
        (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (state3AlphaEll ξ_star) x ≠ 0)
    (hℓ_dag : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_star) ⟨x, hx⟩ ∈
        Ioo 0 (3 / 2 : ℝ))
    (hF_alpha : ∀ ⦃α : ℝ⦄ (hα : α ∈ Ico (1 / 2 : ℝ) 1),
      ftilAlphaOp hL hl hs (one_half_pos.trans_le hα.1) hα.2 1 1 f₁ 0 f₂ 0
        h2P₁ h2P₁ h2P₂ h2P₂ ξ_star = 0)
    (hc_sum : Summable (fun k : ℕ ↦
      (dirEigVal 1 k + 1) * Real.exp (√(dirEigVal 1 k) * (3 / 2 : ℝ)) * |(0 : ℕ → ℝ) k|))
    (hmodal₁ : ∀ ⦃α : ℝ⦄, α ∈ Ico (1 / 2 : ℝ) 1 → ∀ x ∈ Ioo (0 : ℝ) 1,
      ∀ y ∈ Ioo (0 : ℝ) (3 / 2),
        FractionalSobolev.c2Ext (stripRect 1 0 2)
            (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star) (pt2 x y) -
          FractionalSobolev.c2Ext (stripRect 1 0 2)
            (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star) (pt2 x y) =
          modalDiffSeries 1 2 α 0 x y)
    (hmodal₂ : ∀ ⦃α : ℝ⦄, α ∈ Ico (1 / 2 : ℝ) 1 → ∀ x ∈ Ioo (0 : ℝ) 1,
      ∀ y ∈ Ioo (0 : ℝ) (3 / 2),
        FractionalSobolev.c2Ext (stripRect 1 0 2)
            (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (pt2 x y) -
          FractionalSobolev.c2Ext (stripRect 1 0 2)
            (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (pt2 x y) =
          modalDiffSeries 1 2 α 0 x y) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∀ (ξ₀ : State3Alpha 1 2 s),
      ‖ξ₀ - ξ_star‖ < ρ / 4 →
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) →
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) →
      ∀ {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ), θ < 1 → ∀ {α : ℝ → ℝ},
        (∀ᶠ δ in nhdsWithin 0 (Ioi 0), α δ ∈ Ioo 0 1) →
        Tendsto α (nhdsWithin 0 (Ioi 0)) (𝓝 1) →
        ∀ {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 1},
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0),
            √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - 0‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 +
              ‖g₂δ δ - 0‖ ^ 2) ≤ δ) →
          ∀ {n_star : ℝ → ℕ}, Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop →
            Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1)))
              (nhdsWithin 0 (Ioi 0)) (𝓝 0) →
            (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∃ hα : α δ ∈ Ioo 0 1,
              ∀ n ≤ n_star δ,
                Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
                  (ftilAlphaRawOp hL hl hs hα.1 hα.2 1 1)
                  (ftilAlphaLinCLM hL hl hs hα.1 hα.2 1 1 ξ₀)
                  (penaltyOp3Alpha hL 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
                  ξ₀ (dataVec3Alpha 1 2 hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
                    h2P₁ h2P₁ h2P₂ h2P₂)
                  (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈
                    Metric.ball ξ_star ρ) ∧
            Tendsto (fun δ ↦
              if hα : α δ ∈ Ioo 0 1 then
                ‖Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
                    (ftilAlphaRawOp hL hl hs hα.1 hα.2 1 1)
                    (ftilAlphaLinCLM hL hl hs hα.1 hα.2 1 1 ξ₀)
                    (penaltyOp3Alpha hL 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
                    ξ₀ (dataVec3Alpha 1 2 hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
                      h2P₁ h2P₁ h2P₂ h2P₂)
                    (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ) -
                  ξ_star‖
              else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
            Tendsto (fun δ ↦
              if hα : α δ ∈ Ioo 0 1 then
                ‖state3AlphaEll (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
                    (ftilAlphaRawOp hL hl hs hα.1 hα.2 1 1)
                    (ftilAlphaLinCLM hL hl hs hα.1 hα.2 1 1 ξ₀)
                    (penaltyOp3Alpha hL 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
                    ξ₀ (dataVec3Alpha 1 2 hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
                      h2P₁ h2P₁ h2P₂ h2P₂)
                    (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ)) -
                  state3AlphaEll ξ_star‖ +
                ‖state3AlphaGam1 (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
                    (ftilAlphaRawOp hL hl hs hα.1 hα.2 1 1)
                    (ftilAlphaLinCLM hL hl hs hα.1 hα.2 1 1 ξ₀)
                    (penaltyOp3Alpha hL 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
                    ξ₀ (dataVec3Alpha 1 2 hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
                      h2P₁ h2P₁ h2P₂ h2P₂)
                    (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ)) -
                  state3AlphaGam1 ξ_star‖
              else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
  thm_convfrozenNewtonplus_regbyalpha hL hl hs one_ne_zero one_ne_zero
    f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂ 1 (by norm_num : (0 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2) ξ_star hB_dag₁ hB_dag₂ hP hW_dag hℓ_dag
    ⟨by norm_num, by norm_num⟩ (fun _ ↦ ξ_star) hF_alpha (fun _ _ ↦ hP) (fun _ _ ↦ hℓ_dag)
    (fun _ _ ↦ le_rfl) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds hc_sum hc_sum hmodal₁ hmodal₂ 0 0

private lemma witness_regbyalpha_inst_one {s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {f₁ f₂ : IntervalL2 1} (hf₁_ne : f₁ ≠ 0) {h2P₁ h2P₂ : LateralL2 0 2}
    (ξ_star : State3Alpha 1 2 s)
    (hLip1 : LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2)
        (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)) q e2Plane) p)
      (closure (stripRect 1 0 2)))
    (hLip2 : LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2)
        (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star)) q e2Plane) p)
      (closure (stripRect 1 0 2)))
    {ρ : ℝ} (hρ : 0 < ρ)
    (h_at_ρ :
      let P := penaltyOp3Alpha hL 2 s
      let p0 := WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ))
      ∀ (ξ₀ : State3Alpha 1 2 s), ‖ξ₀ - ξ_star‖ < ρ / 4 →
        LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect 1 0 2)
            (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
          (closure (stripRect 1 0 2)) →
        LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect 1 0 2)
            (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
          (closure (stripRect 1 0 2)) →
        ∀ {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ), θ < 1 → ∀ {α : ℝ → ℝ},
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0), α δ ∈ Ioo 0 1) →
          Tendsto α (nhdsWithin 0 (Ioi 0)) (𝓝 1) →
          ∀ {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 1},
            (∀ᶠ δ in nhdsWithin 0 (Ioi 0),
              √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - 0‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 +
                ‖g₂δ δ - 0‖ ^ 2) ≤ δ) →
            ∀ {n_star : ℝ → ℕ}, Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop →
              Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1)))
                (nhdsWithin 0 (Ioi 0)) (𝓝 0) →
              let iter := fun (δ : ℝ) (hα : α δ ∈ Ioo 0 1) (n : ℕ) ↦
                Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
                  (ftilAlphaRawOp hL hl hs hα.1 hα.2 1 1)
                  (ftilAlphaLinCLM hL hl hs hα.1 hα.2 1 1 ξ₀)
                  P p0 ξ₀ (dataVec3Alpha 1 2 hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
                    h2P₁ h2P₁ h2P₂ h2P₂)
                  (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n
              (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∃ hα : α δ ∈ Ioo 0 1,
                ∀ n ≤ n_star δ, iter δ hα n ∈ Metric.ball ξ_star ρ) ∧
              Tendsto (fun δ ↦
                if hα : α δ ∈ Ioo 0 1 then ‖iter δ hα (n_star δ) - ξ_star‖ else 0)
                (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
              Tendsto (fun δ ↦
                if hα : α δ ∈ Ioo 0 1 then
                  ‖state3AlphaEll (iter δ hα (n_star δ)) - state3AlphaEll ξ_star‖ +
                  ‖state3AlphaGam1 (iter δ hα (n_star δ)) - state3AlphaGam1 ξ_star‖
                else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    ∃ (ξ₀ : State3Alpha 1 2 s) (α : ℝ → ℝ)
      (f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 1) (n_star : ℝ → ℕ),
      let P := penaltyOp3Alpha hL 2 s
      let iter := fun (δ : ℝ) (hα : α δ ∈ Ioo 0 1) (n : ℕ) ↦
        Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilAlphaRawOp hL hl hs hα.1 hα.2 1 1)
          (ftilAlphaLinCLM hL hl hs hα.1 hα.2 1 1 ξ₀)
          P (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
          ξ₀ (dataVec3Alpha 1 2 hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
            h2P₁ h2P₁ h2P₂ h2P₂)
          (fun k ↦ (1 : ℝ) * (1 / 2 : ℝ) ^ k)
          (fun k ↦ mul_pos (by norm_num : (0 : ℝ) < 1)
            (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)) n
      ξ₀ ≠ ξ_star ∧ 0 < ‖ξ₀ - ξ_star‖ ∧ ‖ξ₀ - ξ_star‖ < ρ / 4 ∧
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) ∧
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) ∧
      (∀ᶠ δ in nhdsWithin 0 (Ioi 0), α δ ∈ Ioo 0 1) ∧
      Tendsto α (nhdsWithin 0 (Ioi 0)) (𝓝 1) ∧
      (∀ᶠ δ in nhdsWithin 0 (Ioi 0), f₁δ δ ≠ f₁ ∧
        √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - 0‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 +
          ‖g₂δ δ - 0‖ ^ 2) ≤ δ) ∧
      Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop ∧
      Tendsto (fun δ ↦ δ ^ 2 / ((1 : ℝ) * (1 / 2 : ℝ) ^ (n_star δ - 1)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∃ hα : α δ ∈ Ioo 0 1,
        ∀ n ≤ n_star δ, iter δ hα n ∈ Metric.ball ξ_star ρ) ∧
      Tendsto (fun δ ↦
        if hα : α δ ∈ Ioo 0 1 then ‖iter δ hα (n_star δ) - ξ_star‖ else 0)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      Tendsto (fun δ ↦
        if hα : α δ ∈ Ioo 0 1 then
          ‖state3AlphaEll (iter δ hα (n_star δ)) - state3AlphaEll ξ_star‖ +
          ‖state3AlphaGam1 (iter δ hα (n_star δ)) - state3AlphaGam1 ξ_star‖
        else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  obtain ⟨ξ₀, hξ₀_ne, hξ₀_pos, hξ₀_lt, hLip₁', hLip₂'⟩ :=
    regbyalpha_pert_witness hf₁_ne ξ_star hLip1 hLip2 hρ
  let α : ℝ → ℝ := fun δ ↦ 1 - δ / 2
  let f₁δ : ℝ → IntervalL2 1 := fun δ ↦ f₁ + (δ / (2 * ‖f₁‖)) • f₁
  let n_star : ℝ → ℕ := fun δ ↦ Nat.floor (Real.log (1 / δ) / Real.log 2) + 1
  obtain ⟨hα_in, hα_lim, hnoise_all⟩ := regbyalpha_noise_and_alpha hf₁_ne f₂
  obtain ⟨hn_top, hδ_stop⟩ := regbyalpha_stop_schedule_props
  have h_inst := h_at_ρ ξ₀ hξ₀_lt hLip₁' hLip₂'
    (ε₀ := 1) (θ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (α := α) hα_in hα_lim (f₁δ := f₁δ) (g₁δ := 0) (f₂δ := fun _ ↦ f₂) (g₂δ := 0)
    (hnoise_all.mono fun _ h ↦ h.2) (n_star := n_star) hn_top hδ_stop
  exact ⟨ξ₀, α, f₁δ, 0, fun _ ↦ f₂, 0, n_star,
    hξ₀_ne, hξ₀_pos, hξ₀_lt, hLip₁', hLip₂', hα_in, hα_lim, hnoise_all,
    hn_top, hδ_stop, h_inst.1, h_inst.2.1, h_inst.2.2⟩

/-- Unconditional joint standing-hypothesis non-vacuity witness for
`thm_convfrozenNewtonplus_regbyalpha` (`thm:convfrozenNewtonplus regbyalpha`,
`fracCauchy.tex:1262–1272`) on `(L = 1, lbar = 2, s = 4)`, exhibiting non-degenerate
ground-truth data `(f₁, 0, f₂, 0, h2P₁, h2P₁, h2P₂, h2P₂)` and `ξ_dag ≠ 0`, the constant
`α`-solution branch `ξ_alpha _ = ξ_dag` with `c₁ = c₂ = 0`, and concrete instantiations with
`ξ₀ ≠ ξ_dag`, `ε₀ = 1`, `θ = 1 / 2`, `α δ = 1 - δ / 2`, strictly nonzero noisy data
`f₁δ δ = f₁ + (δ / (2 * ‖f₁‖)) • f₁`, and `n_star δ = ⌊log(1 / δ) / log 2⌋₊ + 1`. -/
theorem nonvacuity_thm_convfrozenNewtonplus_regbyalpha :
    let _ : Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < (4 : ℝ)) :=
      fact_plane2_finrank_div_two_lt (by norm_num : (1 : ℝ) < 4)
    let hL : (0 : ℝ) < 1 := zero_lt_one
    let hl : (0 : ℝ) < 2 := two_pos
    let hs : (3 : ℝ) < 4 := (by norm_num)
    let up1 : State3Alpha 1 2 4 → HoldAllSobolev 1 2 4 := fun ξ ↦ state3AlphaUp1 ξ
    let um1 : State3Alpha 1 2 4 → HoldAllSobolev 1 2 4 := fun ξ ↦ state3AlphaUm1 ξ
    let up2 : State3Alpha 1 2 4 → HoldAllSobolev 1 2 4 := fun ξ ↦ state3AlphaUp2 ξ
    let um2 : State3Alpha 1 2 4 → HoldAllSobolev 1 2 4 := fun ξ ↦ state3AlphaUm2 ξ
    let ell : State3Alpha 1 2 4 → IntervalH1 1 := fun ξ ↦ state3AlphaEll ξ
    let gam1 : State3Alpha 1 2 4 → IntervalL2 1 := fun ξ ↦ state3AlphaGam1 ξ
    let P := penaltyOp3Alpha hL 2 4
    let R := TauCeti.W1p.intervalRepresentativeL hL
    ∃ (f₁ g₁ f₂ g₂ : IntervalL2 1) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 2)
      (ξ_dag : State3Alpha 1 2 4) (ξ_alpha : ℝ → State3Alpha 1 2 4)
      (M_ξ : ℝ) (c₁ c₂ : ℕ → ℝ),
      let u₁ := up1 ξ_dag + um1 ξ_dag
      let u₂ := up2 ξ_dag + um2 ξ_dag
      let ℓ := ell ξ_dag
      let γ₁ := gam1 ξ_dag
      ξ_dag ≠ 0 ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ h2P₁ ≠ 0 ∧ h2M₁ ≠ 0 ∧ h2P₂ ≠ 0 ∧ h2M₂ ≠ 0 ∧
      impedanceGraphL2 hL hs u₁ ℓ γ₁ = 0 ∧
      impedanceGraphL2 hL hs u₂ ℓ (state3AlphaGam2 ξ_dag) = 0 ∧
      P ξ_dag = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, stripWronskianA hL u₁ u₂ ℓ x ≠ 0) ∧
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1), R ℓ ⟨x, hx⟩ ∈ Ioo 0 (3 / 2 : ℝ)) ∧
      (∀ ⦃α : ℝ⦄ (hα : α ∈ Ico (1 / 2 : ℝ) 1),
        ftilAlphaOp hL hl hs (one_half_pos.trans_le hα.1) hα.2 1 1
          f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ (ξ_alpha α) = 0) ∧
      (∀ ⦃α : ℝ⦄, α ∈ Ico (1 / 2 : ℝ) 1 →
        P (ξ_alpha α) = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ))) ∧
      (∀ ⦃α : ℝ⦄, α ∈ Ico (1 / 2 : ℝ) 1 → ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        R (ell (ξ_alpha α)) ⟨x, hx⟩ ∈ Ioo 0 (3 / 2 : ℝ)) ∧
      (∀ ⦃α : ℝ⦄, α ∈ Ico (1 / 2 : ℝ) 1 → ‖ξ_alpha α‖ ≤ M_ξ) ∧
      Tendsto (fun α ↦ up1 (ξ_alpha α)) (nhdsWithin 1 (Iio 1)) (𝓝 (up1 ξ_dag)) ∧
      Tendsto (fun α ↦ um1 (ξ_alpha α)) (nhdsWithin 1 (Iio 1)) (𝓝 (um1 ξ_dag)) ∧
      Tendsto (fun α ↦ up2 (ξ_alpha α)) (nhdsWithin 1 (Iio 1)) (𝓝 (up2 ξ_dag)) ∧
      Tendsto (fun α ↦ um2 (ξ_alpha α)) (nhdsWithin 1 (Iio 1)) (𝓝 (um2 ξ_dag)) ∧
      Summable (fun k : ℕ ↦
        (dirEigVal 1 k + 1) * Real.exp (√(dirEigVal 1 k) * (3 / 2 : ℝ)) * |c₁ k|) ∧
      Summable (fun k : ℕ ↦
        (dirEigVal 1 k + 1) * Real.exp (√(dirEigVal 1 k) * (3 / 2 : ℝ)) * |c₂ k|) ∧
      (∀ ⦃α : ℝ⦄, α ∈ Ico (1 / 2 : ℝ) 1 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) (3 / 2),
        FractionalSobolev.c2Ext (stripRect 1 0 2)
            (up1 (ξ_alpha α) + um1 (ξ_alpha α)) (pt2 x y) -
          FractionalSobolev.c2Ext (stripRect 1 0 2) u₁ (pt2 x y) =
          modalDiffSeries 1 2 α c₁ x y) ∧
      (∀ ⦃α : ℝ⦄, α ∈ Ico (1 / 2 : ℝ) 1 → ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) (3 / 2),
        FractionalSobolev.c2Ext (stripRect 1 0 2)
            (up2 (ξ_alpha α) + um2 (ξ_alpha α)) (pt2 x y) -
          FractionalSobolev.c2Ext (stripRect 1 0 2) u₂ (pt2 x y) =
          modalDiffSeries 1 2 α c₂ x y) ∧
      (∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ →
        ∃ (ξ₀ : State3Alpha 1 2 4) (α : ℝ → ℝ)
          (f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 1) (n_star : ℝ → ℕ),
          let iter := fun (δ : ℝ) (hα : α δ ∈ Ioo 0 1) (n : ℕ) ↦
            Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
              (ftilAlphaRawOp hL hl hs hα.1 hα.2 1 1)
              (ftilAlphaLinCLM hL hl hs hα.1 hα.2 1 1 ξ₀)
              P (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
              ξ₀ (dataVec3Alpha 1 2 hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
                h2P₁ h2M₁ h2P₂ h2M₂)
              (fun k ↦ (1 : ℝ) * (1 / 2 : ℝ) ^ k)
              (fun k ↦ mul_pos (by norm_num : (0 : ℝ) < 1)
                (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)) n
          ξ₀ ≠ ξ_dag ∧ 0 < ‖ξ₀ - ξ_dag‖ ∧ ‖ξ₀ - ξ_dag‖ < ρ / 4 ∧
          LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
            (FractionalSobolev.c2Ext (stripRect 1 0 2) (up1 ξ₀ + um1 ξ₀)) q e2Plane) p)
            (closure (stripRect 1 0 2)) ∧
          LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
            (FractionalSobolev.c2Ext (stripRect 1 0 2) (up2 ξ₀ + um2 ξ₀)) q e2Plane) p)
            (closure (stripRect 1 0 2)) ∧
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0), α δ ∈ Ioo 0 1) ∧
          Tendsto α (nhdsWithin 0 (Ioi 0)) (𝓝 1) ∧
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0), f₁δ δ ≠ f₁ ∧
            √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - g₁‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 +
              ‖g₂δ δ - g₂‖ ^ 2) ≤ δ) ∧
          Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop ∧
          Tendsto (fun δ ↦ δ ^ 2 / ((1 : ℝ) * (1 / 2 : ℝ) ^ (n_star δ - 1)))
            (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∃ hα : α δ ∈ Ioo 0 1,
            ∀ n ≤ n_star δ, iter δ hα n ∈ Metric.ball (ξ_alpha (α δ)) ρ) ∧
          Tendsto (fun δ ↦
            if hα : α δ ∈ Ioo 0 1 then ‖iter δ hα (n_star δ) - ξ_alpha (α δ)‖ else 0)
            (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
          Tendsto (fun δ ↦
            if hα : α δ ∈ Ioo 0 1 then
              ‖ell (iter δ hα (n_star δ)) - ℓ‖ + ‖gam1 (iter δ hα (n_star δ)) - γ₁‖
            else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) := by
  intro _ hL hl hs up1 um1 up2 um2 ell gam1 P R
  obtain ⟨f₁, f₂, h2P₁, h2P₂, ξ_star, hne0, hF_all, hP, hW_eq, hℓ_val, _, _, _,
      hu1_ext, hu2_ext, hLip1, hLip2⟩ := exists_witness_state3Alpha_family
  obtain ⟨hf₁_ne, hf₂_ne, hh2P₁_ne, hh2P₂_ne, hB_dag₁, hB_dag₂⟩ :=
    regbyalpha_witness_nondeg hL hl hs (hF_all (by norm_num) (by norm_num))
      (fun p hp ↦ (hu1_ext p hp).1) (fun p hp ↦ (hu2_ext p hp).1)
  have hW_dag : ∀ x ∈ Icc (0 : ℝ) 1, stripWronskianA hL
      (up1 ξ_star + um1 ξ_star) (up2 ξ_star + um2 ξ_star) (ell ξ_star) x ≠ 0 :=
    fun x hx ↦ by rw [hW_eq x hx]; exact one_ne_zero
  have hℓ_dag : ∀ x (hx : x ∈ Icc (0 : ℝ) 1), R (ell ξ_star) ⟨x, hx⟩ ∈ Ioo 0 (3 / 2 : ℝ) :=
    fun x hx ↦ by rw [hℓ_val x hx]; constructor <;> norm_num
  have hF_alpha : ∀ ⦃α : ℝ⦄ (hα : α ∈ Ico (1 / 2 : ℝ) 1),
      ftilAlphaOp hL hl hs (one_half_pos.trans_le hα.1) hα.2 1 1 f₁ 0 f₂ 0
        h2P₁ h2P₁ h2P₂ h2P₂ ξ_star = 0 :=
    fun _ hα ↦ hF_all (one_half_pos.trans_le hα.1) hα.2
  obtain ⟨hc_sum, hmodal₁, hmodal₂⟩ := regbyalpha_modal_zero_props ξ_star
  obtain ⟨ρ₀, hρ₀, h_univ⟩ := witness_regbyalpha_univ hL hl hs ξ_star hB_dag₁ hB_dag₂ hP
    hW_dag hℓ_dag hF_alpha hc_sum hmodal₁ hmodal₂
  refine ⟨f₁, 0, f₂, 0, h2P₁, h2P₁, h2P₂, h2P₂, ξ_star, fun _ ↦ ξ_star, ‖ξ_star‖, 0, 0,
    hne0, hf₁_ne, hf₂_ne, hh2P₁_ne, hh2P₁_ne, hh2P₂_ne, hh2P₂_ne,
    hB_dag₁, hB_dag₂, hP, hW_dag, hℓ_dag, hF_alpha, fun _ _ ↦ hP, fun _ _ ↦ hℓ_dag,
    fun _ _ ↦ le_rfl, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds,
    tendsto_const_nhds, hc_sum, hc_sum, hmodal₁, hmodal₂, ρ₀, hρ₀, ?_⟩
  intro ρ hρ
  dsimp only [up1, um1, up2, um2, ell, gam1, P]
  exact witness_regbyalpha_inst_one hL hl hs hf₁_ne ξ_star hLip1 hLip2 hρ.1 (h_univ hρ)

end Papers.arxiv_2309_13617
