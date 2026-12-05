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

public import Papers.arxiv_2309_13617.Cauchy3AlphaConv

import PaperLib.Analysis.Sobolev.FractionalC2Extension
import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Problem 3a–3b(a): Joint Standing-Hypothesis Non-Vacuity Witnesses (`arXiv:2309.13617v1`)

Formalizes explicit non-degenerate harmonic `StripSobolev` / `State3Alpha` data witnessing the
joint satisfiability of all standing hypotheses of:
1. `thm_convfrozenNewton_exact` and `thm_convfrozenNewton_noisy_geom` (`thm:convfrozenNewton`,
   `fracCauchy.tex:1166–1175`), via `nonvacuity_thm_convfrozenNewton`.
2. `cor_convfrozenNewton_alpha_exact` and `cor_convfrozenNewton_alpha_noisy_geom`
   (`cor:convfrozenNewton_alpha`, `fracCauchy.tex:1207–1214`), via
   `nonvacuity_cor_convfrozenNewton_alpha`.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma pt2_mem_closure_stripRect_Icc {L l_lo l_hi : ℝ} (hL : 0 < L) (hl : l_lo < l_hi)
    {x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc l_lo l_hi) :
    pt2 x y ∈ closure (stripRect L l_lo l_hi) := by
  let xm : ℝ := L / 2
  let ym : ℝ := (l_lo + l_hi) / 2
  let p : ℕ → Plane2 := fun n ↦
    pt2 (x + (xm - x) / ((n : ℝ) + 2)) (y + (ym - y) / ((n : ℝ) + 2))
  have hmem : ∀ n : ℕ, p n ∈ stripRect L l_lo l_hi := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hnpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    have ht0 : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hnpos
    have ht1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hnpos).mpr (by linarith)
    have ht1_nn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := sub_nonneg.mpr ht1.le
    have hxm : xm ∈ Ioo 0 L := ⟨half_pos hL, half_lt_self hL⟩
    have hym : ym ∈ Ioo l_lo l_hi := ⟨by dsimp only [ym]; linarith, by dsimp only [ym]; linarith⟩
    have hx_pt : x + (xm - x) / ((n : ℝ) + 2) ∈ Ioo 0 L := by
      rw [show x + (xm - x) / ((n : ℝ) + 2) =
        (1 - 1 / ((n : ℝ) + 2)) * x + (1 / ((n : ℝ) + 2)) * xm by ring]
      exact ⟨by nlinarith [hx.1, hxm.1], by nlinarith [hx.2, hxm.2]⟩
    have hy_pt : y + (ym - y) / ((n : ℝ) + 2) ∈ Ioo l_lo l_hi := by
      rw [show y + (ym - y) / ((n : ℝ) + 2) =
        (1 - 1 / ((n : ℝ) + 2)) * y + (1 / ((n : ℝ) + 2)) * ym by ring]
      refine ⟨?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left hy.1 ht1_nn
        have := mul_lt_mul_of_pos_left hym.1 ht0
        linarith
      · have := mul_le_mul_of_nonneg_left hy.2 ht1_nn
        have := mul_lt_mul_of_pos_left hym.2 ht0
        linarith
    rw [mem_stripRect_iff, pt2_zero, pt2_one]
    exact ⟨hx_pt, hy_pt⟩
  have hlim : Tendsto p atTop (𝓝 (pt2 x y)) := by
    have hp_eq : p = fun n : ℕ ↦ (x + (xm - x) / ((n : ℝ) + 2)) • e1Plane +
        (y + (ym - y) / ((n : ℝ) + 2)) • e2Plane := funext fun n ↦ pt2_eq_add_smul _ _
    rw [hp_eq, pt2_eq_add_smul x y]
    have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hx_lim : Tendsto (fun n : ℕ ↦ x + (xm - x) / ((n : ℝ) + 2)) atTop (𝓝 x) := by
      simpa only [div_eq_mul_inv, mul_zero, add_zero] using
        tendsto_const_nhds.add (hdiv.const_mul (xm - x))
    have hy_lim : Tendsto (fun n : ℕ ↦ y + (ym - y) / ((n : ℝ) + 2)) atTop (𝓝 y) := by
      simpa only [div_eq_mul_inv, mul_zero, add_zero] using
        tendsto_const_nhds.add (hdiv.const_mul (ym - y))
    exact (hx_lim.smul_const e1Plane).add (hy_lim.smul_const e2Plane)
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hmem)

private lemma exists_linear_const_stripSobolev {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    ∃ u₁ u₂ : StripSobolev L l_lo l_hi s,
      (∀ p ∈ closure (stripRect L l_lo l_hi),
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₁ p = p 0 ∧
        (∀ v : Plane2,
          fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₁) p v = v 0) ∧
        (∀ v w : Plane2, fderiv ℝ (fun q ↦
          fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₁) q v) p w = 0)) ∧
      (∀ p ∈ closure (stripRect L l_lo l_hi),
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₂ p = 1 ∧
        (∀ v : Plane2,
          fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₂) p v = 0) ∧
        (∀ v w : Plane2, fderiv ℝ (fun q ↦
          fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₂) q v) p w = 0)) := by
  have hs_sub : (Module.finrank ℝ Plane2 : ℝ) / 2 < s - 2 := plane2_finrank_div_two_lt_sub_two hs
  have hΩ := isOpen_stripRect L l_lo l_hi
  have hΩb := isBounded_stripRect L l_lo l_hi
  let pr0 : Plane2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  obtain ⟨u₁, hu₁⟩ := FractionalSobolev.exists_realFracSobolevOn_c2Ext_eq_on_closure
    (s := s) hs_sub hΩ hΩb pr0.contDiff
  obtain ⟨u₂, hu₂⟩ := FractionalSobolev.exists_realFracSobolevOn_c2Ext_eq_on_closure
    (s := s) hs_sub hΩ hΩb (contDiff_const (c := (1 : ℝ)))
  refine ⟨u₁, u₂, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hu₁ p hp
    refine ⟨h0, fun v ↦ ?_, fun v w ↦ ?_⟩
    · rw [h1 v, pr0.fderiv]; rfl
    · rw [h2 v w]; simp
  · obtain ⟨h0, h1, h2⟩ := hu₂ p hp
    refine ⟨h0, fun v ↦ ?_, fun v w ↦ ?_⟩
    · rw [h1 v]; simp
    · rw [h2 v w]; simp

private lemma intervalL2_x_memLp (L : ℝ) : MemLp (fun x : ℝ ↦ x) 2 (volume.restrict (Ioo 0 L)) := by
  have hx : ContinuousOn (fun x : ℝ ↦ x) (Icc 0 L) := continuous_id.continuousOn
  exact hx.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma c2Ext_lipschitz_zero_on_closure {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s)
    (h0 : ∀ p ∈ closure (stripRect L l_lo l_hi),
      ∀ v w : Plane2, fderiv ℝ (fun q ↦
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q v) p w = 0) :
    LipschitzOnWith 0
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e2Plane) p)
      (closure (stripRect L l_lo l_hi)) := by
  intro p hp q hq
  have hp0 : fderiv ℝ (fun z ↦
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) z e2Plane) p = 0 :=
    ContinuousLinearMap.ext fun w ↦ h0 p hp e2Plane w
  have hq0 : fderiv ℝ (fun z ↦
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) z e2Plane) q = 0 :=
    ContinuousLinearMap.ext fun w ↦ h0 q hq e2Plane w
  simp [hp0, hq0]

private lemma withLp_prod_ext_dis {α β : Type*} {x y : WithLp 2 (α × β)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simpa only [WithLp.ofLp_fst] using h1
  · simpa only [WithLp.ofLp_snd] using h2

private lemma intervalIoo_finiteMeasure' (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma const_one_toLp_ne_zero {a b : ℝ} (hab : a < b)
    (hf : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo a b))) :
    hf.toLp (fun _ : ℝ ↦ (1 : ℝ)) ≠ 0 := by
  intro h0
  have hne : volume.restrict (Ioo a b) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; linarith
  have _ : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.mpr hne
  have hae : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Ioo a b)] (0 : ℝ → ℝ) := by
    refine hf.coeFn_toLp.symm.trans ?_
    rw [h0]
    exact Lp.coeFn_zero ℝ 2 _
  obtain ⟨_, hx⟩ := hae.exists
  norm_num at hx

private lemma exists_distinct_perturbation_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ_star δξ : E) (hδξ : δξ ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    let ξ₀ := ξ_star + (ρ / (4 * ‖δξ‖)) • δξ
    ξ₀ ≠ ξ_star ∧ 0 < ‖ξ₀ - ξ_star‖ ∧ ‖ξ₀ - ξ_star‖ < ρ / 2 := by
  intro ξ₀
  have hδ_pos : 0 < ‖δξ‖ := norm_pos_iff.mpr hδξ
  have ht_nn : 0 ≤ ρ / (4 * ‖δξ‖) := by positivity
  have hnorm : ‖ξ₀ - ξ_star‖ = ρ / 4 := by
    dsimp only [ξ₀]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nn]
    field_simp [hδ_pos.ne']
  have hpos : 0 < ‖ξ₀ - ξ_star‖ := by rw [hnorm]; linarith
  exact ⟨sub_ne_zero.mp (norm_pos_iff.mp hpos), hpos, by rw [hnorm]; linarith⟩

private lemma c2Ext_lipschitz_zero_add_smul {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (hs : 3 < s)
    (u v : StripSobolev L l_lo l_hi s) (t : ℝ)
    (hu0 : ∀ p ∈ closure (stripRect L l_lo l_hi),
      ∀ w₁ w₂ : Plane2, fderiv ℝ (fun q ↦
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q w₁) p w₂ = 0)
    (hv0 : ∀ p ∈ closure (stripRect L l_lo l_hi),
      ∀ w₁ w₂ : Plane2, fderiv ℝ (fun q ↦
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) v) q w₁) p w₂ = 0) :
    LipschitzOnWith 0
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u + t • v)) q e2Plane) p)
      (closure (stripRect L l_lo l_hi)) := by
  refine c2Ext_lipschitz_zero_on_closure (u + t • v) fun p hp w₁ w₂ ↦ ?_
  rw [c2Ext_fderiv2_add hs, c2Ext_fderiv2_smul hs, hu0 p hp w₁ w₂, hv0 p hp w₁ w₂, mul_zero,
    add_zero]

private lemma clm_add_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (x y : E) (t : ℝ) :
    T (x + t • y) = T x + t • T y := by
  rw [T.map_add, T.map_smul]

private lemma exists_intervalH1_const_one {L : ℝ} (hL : 0 < L) :
    ∃ ℓ : IntervalH1 L,
      (∀ x (hx : x ∈ Icc 0 L), TauCeti.W1p.intervalRepresentativeL hL ℓ ⟨x, hx⟩ = 1) ∧
      TauCeti.W1p.gradient ℓ = 0 := by
  have _ : IsFiniteMeasure (volume.restrict ((⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ :
      TopologicalSpace.Opens ℝ) : Set ℝ)) :=
    ⟨by rw [Measure.restrict_apply_univ,
          show ((⟨Ioo (0 : ℝ) L, isOpen_Ioo⟩ :
            TopologicalSpace.Opens ℝ) : Set ℝ) = Ioo 0 L from rfl,
          Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top⟩
  refine ⟨TauCeti.W1p.const 1, fun x hx ↦ ?_, TauCeti.W1p.gradient_const 1⟩
  rw [TauCeti.W1p.intervalRepresentativeL_const hL 1]; rfl

private lemma witness_linear_const_prop {s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev 1 0 2 s) (ℓ : IntervalH1 1) (f : IntervalL2 1) (h_lat : LateralL2 0 2)
    (hℓ_val : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      TauCeti.W1p.intervalRepresentativeL hL ℓ ⟨x, hx⟩ = 1)
    (hgrad_ℓ : TauCeti.W1p.gradient ℓ = 0)
    (hu_eq : ∀ p ∈ closure (stripRect 1 0 2),
      (fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u) p e2Plane = 0) ∧
      (∀ v w : Plane2, fderiv ℝ (fun q ↦
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u) q v) p w = 0))
    (hf_ae : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦
      FractionalSobolev.c2Ext (stripRect 1 0 2) u (pt2 x 0))
    (hlat0_ae : (h_lat.fst : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] fun y ↦
      FractionalSobolev.c2Ext (stripRect 1 0 2) u (pt2 0 y))
    (hlatL_ae : (h_lat.snd : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] fun y ↦
      FractionalSobolev.c2Ext (stripRect 1 0 2) u (pt2 1 y)) :
    negLapStripCLM hL hl hs u = 0 ∧
    horizTraceValCLM hL hs 0 u = f ∧
    horizTraceDerivYCLM hL hs 0 u = 0 ∧
    lateralRobinCLM hl hs 1 0 1 0 u = h_lat ∧
    impedanceGraphL2 hL hs u ℓ 0 = 0 := by
  have hgrad_ae : (TauCeti.W1p.gradient ℓ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    rw [hgrad_ℓ]; exact Lp.coeFn_zero ℝ 2 _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Lp.ext_iff]
    filter_upwards [negLapStripCLM_ae_eq hL hl hs u, Lp.coeFn_zero ℝ 2 _,
      ae_restrict_mem (measurableSet_stripRect 1 0 2)] with p hp hz hmem
    have hcl : p ∈ closure (stripRect 1 0 2) := subset_closure hmem
    rw [hp, hz, Pi.zero_apply, planarLaplacian_def, partialXX_toProd_c2Ext_eq_fderiv2 hs,
      partialYY_toProd_c2Ext_eq_fderiv2 hs, pt2_self, (hu_eq p hcl).2 e1Plane e1Plane,
      (hu_eq p hcl).2 e2Plane e2Plane, add_zero, neg_zero]
  · rw [Lp.ext_iff]
    filter_upwards [horizTraceValCLM_ae_eq hL hs 0 u, hf_ae] with x h1 h2
    rw [h1, h2]
  · rw [Lp.ext_iff]
    filter_upwards [horizTraceDerivYCLM_ae_eq hL hs 0 u, Lp.coeFn_zero ℝ 2 _,
      ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
    have hcl : pt2 x 0 ∈ closure (stripRect 1 0 2) :=
      pt2_mem_closure_stripRect_Icc hL hl (Ioo_subset_Icc_self hx) ⟨le_rfl, hl.le⟩
    rw [h1, h2, Pi.zero_apply, partialY_toProd_c2Ext_eq_fderiv hs, (hu_eq _ hcl).1]
  · refine withLp_prod_ext_dis ?_ ?_
    · rw [Lp.ext_iff]
      filter_upwards [(lateralRobinCLM_ae_eq hl hs 1 0 1 0 u).1, hlat0_ae] with y h1 h2
      rw [h1, h2]; ring
    · rw [Lp.ext_iff]
      filter_upwards [(lateralRobinCLM_ae_eq hl hs 1 0 1 0 u).2, hlatL_ae] with y h1 h2
      rw [h1, h2]; ring
  · rw [Lp.ext_iff]
    filter_upwards [impedanceGraphL2_ae_eq hL hs u ℓ 0, hgrad_ae, Lp.coeFn_zero ℝ 2 _,
      ae_restrict_mem measurableSet_Ioo] with x h1 hg hz hx
    have hpx : projIcc 0 1 hL.le x = ⟨x, Ioo_subset_Icc_self hx⟩ :=
      projIcc_of_mem hL.le (Ioo_subset_Icc_self hx)
    have hcl : pt2 x 1 ∈ closure (stripRect 1 0 2) :=
      pt2_mem_closure_stripRect_Icc hL hl (Ioo_subset_Icc_self hx) ⟨by norm_num, by norm_num⟩
    have h0r : (0 : IntervalL2 1) x = 0 := by rw [hz, Pi.zero_apply]
    have hg0 : TauCeti.W1p.gradient ℓ x = 0 := by rw [hg, Pi.zero_apply]
    rw [h1, hpx, hℓ_val x (Ioo_subset_Icc_self hx), hg0, h0r,
      partialY_toProd_c2Ext_eq_fderiv hs, (hu_eq _ hcl).1, zero_mul, sub_zero, zero_mul, add_zero]

private lemma exists_witness_data3 {s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    ∃ (u₁ u₂ : StripSobolev 1 0 2 s) (f₁ f₂ : IntervalL2 1)
      (h_lat₁ h_lat₂ : LateralL2 0 2) (ℓ : IntervalH1 1),
      (∀ p ∈ closure (stripRect 1 0 2),
        FractionalSobolev.c2Ext (stripRect 1 0 2) u₁ p = p 0 ∧
        (∀ v : Plane2, fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u₁) p v = v 0) ∧
        (∀ v w : Plane2, fderiv ℝ (fun q ↦
          fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u₁) q v) p w = 0)) ∧
      (∀ p ∈ closure (stripRect 1 0 2),
        FractionalSobolev.c2Ext (stripRect 1 0 2) u₂ p = 1 ∧
        (∀ v : Plane2, fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u₂) p v = 0) ∧
        (∀ v w : Plane2, fderiv ℝ (fun q ↦
          fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u₂) q v) p w = 0)) ∧
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL hL ℓ ⟨x, hx⟩ = 1) ∧
      TauCeti.W1p.gradient ℓ = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, stripWronskianA hL u₁ u₂ ℓ x = 1) ∧
      h_lat₁ ≠ 0 ∧ h_lat₂ ≠ 0 ∧
      ftilSingleRawOp hL hl hs 1 0 1 0 u₁ ℓ 0 = dataVecSingle3 1 0 2 f₁ 0 h_lat₁ ∧
      ftilSingleRawOp hL hl hs 1 0 1 0 u₂ ℓ 0 = dataVecSingle3 1 0 2 f₂ 0 h_lat₂ ∧
      horizTraceValCLM hL hs 0 u₁ = f₁ ∧
      horizTraceValCLM hL hs 0 u₂ = f₂ ∧
      lateralRobinCLM hl hs 1 0 1 0 u₁ = h_lat₁ ∧
      lateralRobinCLM hl hs 1 0 1 0 u₂ = h_lat₂ ∧
      impedanceGraphL2 hL hs u₁ ℓ 0 = 0 ∧
      impedanceGraphL2 hL hs u₂ ℓ 0 = 0 := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := intervalIoo_finiteMeasure' 0 1
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 2)) := intervalIoo_finiteMeasure' 0 2
  obtain ⟨u₁, u₂, hu₁, hu₂⟩ := exists_linear_const_stripSobolev (L := 1) (l_lo := 0)
    (l_hi := 2) (s := s) hs
  obtain ⟨ℓ, hℓ_val, hgrad_ℓ⟩ := exists_intervalH1_const_one hL
  let f₁ : IntervalL2 1 := (intervalL2_x_memLp 1).toLp _
  let f₂ : IntervalL2 1 :=
    (memLp_const (1 : ℝ) (μ := volume.restrict (Ioo (0 : ℝ) 1)) (p := 2)).toLp _
  let hc2_mem := memLp_const (1 : ℝ) (μ := volume.restrict (Ioo (0 : ℝ) 2)) (p := 2)
  let c2_1 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 2)) := hc2_mem.toLp _
  have hc2_1_ne : c2_1 ≠ 0 := const_one_toLp_ne_zero hl hc2_mem
  let h_lat₁ : LateralL2 0 2 := WithLp.toLp 2 (0, c2_1)
  let h_lat₂ : LateralL2 0 2 := WithLp.toLp 2 (c2_1, c2_1)
  have hlat₁_ne : h_lat₁ ≠ 0 := fun h0 ↦ hc2_1_ne (by
    have h := congrArg WithLp.snd h0
    simpa only [h_lat₁, WithLp.toLp_snd, WithLp.zero_snd] using h)
  have hlat₂_ne : h_lat₂ ≠ 0 := fun h0 ↦ hc2_1_ne (by
    have h := congrArg WithLp.fst h0
    simpa only [h_lat₂, WithLp.toLp_fst, WithLp.zero_fst] using h)
  have hf₁_ae : (f₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦
      FractionalSobolev.c2Ext (stripRect 1 0 2) u₁ (pt2 x 0) := by
    filter_upwards [(intervalL2_x_memLp 1).coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
      with x h2 hx
    have hcl : pt2 x 0 ∈ closure (stripRect 1 0 2) :=
      pt2_mem_closure_stripRect_Icc hL hl (Ioo_subset_Icc_self hx) ⟨le_rfl, hl.le⟩
    rw [h2, (hu₁ _ hcl).1, pt2_zero]
  have hf₂_ae : (f₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦
      FractionalSobolev.c2Ext (stripRect 1 0 2) u₂ (pt2 x 0) := by
    filter_upwards [(memLp_const (1 : ℝ) (μ := volume.restrict (Ioo (0 : ℝ) 1))
        (p := 2)).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x h2 hx
    have hcl : pt2 x 0 ∈ closure (stripRect 1 0 2) :=
      pt2_mem_closure_stripRect_Icc hL hl (Ioo_subset_Icc_self hx) ⟨le_rfl, hl.le⟩
    rw [h2, (hu₂ _ hcl).1]
  have hlat1_0_ae : (h_lat₁.fst : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] fun y ↦
      FractionalSobolev.c2Ext (stripRect 1 0 2) u₁ (pt2 0 y) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 2)),
      ae_restrict_mem measurableSet_Ioo] with y hz hy
    have hcl : pt2 0 y ∈ closure (stripRect 1 0 2) :=
      pt2_mem_closure_stripRect_Icc hL hl (left_mem_Icc.mpr hL.le) (Ioo_subset_Icc_self hy)
    change ((0 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 2))) : ℝ → ℝ) y = _
    rw [hz, Pi.zero_apply, (hu₁ _ hcl).1, pt2_zero]
  have hlat1_L_ae : (h_lat₁.snd : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] fun y ↦
      FractionalSobolev.c2Ext (stripRect 1 0 2) u₁ (pt2 1 y) := by
    filter_upwards [hc2_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with y h2 hy
    have hcl : pt2 1 y ∈ closure (stripRect 1 0 2) :=
      pt2_mem_closure_stripRect_Icc hL hl (right_mem_Icc.mpr hL.le) (Ioo_subset_Icc_self hy)
    change (c2_1 : ℝ → ℝ) y = _
    rw [h2, (hu₁ _ hcl).1, pt2_zero]
  have hlat2_0_ae : (h_lat₂.fst : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] fun y ↦
      FractionalSobolev.c2Ext (stripRect 1 0 2) u₂ (pt2 0 y) := by
    filter_upwards [hc2_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with y h2 hy
    have hcl : pt2 0 y ∈ closure (stripRect 1 0 2) :=
      pt2_mem_closure_stripRect_Icc hL hl (left_mem_Icc.mpr hL.le) (Ioo_subset_Icc_self hy)
    change (c2_1 : ℝ → ℝ) y = _
    rw [h2, (hu₂ _ hcl).1]
  have hlat2_L_ae : (h_lat₂.snd : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] fun y ↦
      FractionalSobolev.c2Ext (stripRect 1 0 2) u₂ (pt2 1 y) := by
    filter_upwards [hc2_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with y h2 hy
    have hcl : pt2 1 y ∈ closure (stripRect 1 0 2) :=
      pt2_mem_closure_stripRect_Icc hL hl (right_mem_Icc.mpr hL.le) (Ioo_subset_Icc_self hy)
    change (c2_1 : ℝ → ℝ) y = _
    rw [h2, (hu₂ _ hcl).1]
  have hp1 := witness_linear_const_prop hL hl hs u₁ ℓ f₁ h_lat₁ hℓ_val hgrad_ℓ
    (fun p hp ↦ ⟨by rw [(hu₁ p hp).2.1 e2Plane, e2Plane_zero], (hu₁ p hp).2.2⟩)
    hf₁_ae hlat1_0_ae hlat1_L_ae
  have hp2 := witness_linear_const_prop hL hl hs u₂ ℓ f₂ h_lat₂ hℓ_val hgrad_ℓ
    (fun p hp ↦ ⟨(hu₂ p hp).2.1 e2Plane, (hu₂ p hp).2.2⟩)
    hf₂_ae hlat2_0_ae hlat2_L_ae
  have hW_eq : ∀ x ∈ Icc (0 : ℝ) 1, stripWronskianA hL u₁ u₂ ℓ x = 1 := fun x hx ↦ by
    have hpx : projIcc 0 1 hL.le x = ⟨x, hx⟩ := projIcc_of_mem hL.le hx
    have hcl : pt2 x 1 ∈ closure (stripRect 1 0 2) :=
      pt2_mem_closure_stripRect_Icc hL hl hx ⟨by norm_num, by norm_num⟩
    rw [stripWronskianA_def, wronskianCoeffA_def, partialX_toProd_c2Ext_eq_fderiv hs,
      partialX_toProd_c2Ext_eq_fderiv hs, toProdFun_apply, toProdFun_apply, hpx, hℓ_val x hx,
      (hu₁ _ hcl).2.1 e1Plane, e1Plane_zero, (hu₂ _ hcl).1, (hu₂ _ hcl).2.1 e1Plane]
    ring
  have hF1 : ftilSingleRawOp hL hl hs 1 0 1 0 u₁ ℓ 0 = dataVecSingle3 1 0 2 f₁ 0 h_lat₁ := by
    rw [ftilSingleRawOp_def, dataVecSingle3_def]
    exact withLp_prod_ext_dis hp1.1 (withLp_prod_ext_dis
      (withLp_prod_ext_dis hp1.2.1 hp1.2.2.1) (withLp_prod_ext_dis hp1.2.2.2.1 hp1.2.2.2.2))
  have hF2 : ftilSingleRawOp hL hl hs 1 0 1 0 u₂ ℓ 0 = dataVecSingle3 1 0 2 f₂ 0 h_lat₂ := by
    rw [ftilSingleRawOp_def, dataVecSingle3_def]
    exact withLp_prod_ext_dis hp2.1 (withLp_prod_ext_dis
      (withLp_prod_ext_dis hp2.2.1 hp2.2.2.1) (withLp_prod_ext_dis hp2.2.2.2.1 hp2.2.2.2.2))
  exact ⟨u₁, u₂, f₁, f₂, h_lat₁, h_lat₂, ℓ, hu₁, hu₂, hℓ_val, hgrad_ℓ, hW_eq,
    hlat₁_ne, hlat₂_ne, hF1, hF2, hp1.2.1, hp2.2.1, hp1.2.2.2.1, hp2.2.2.2.1,
    hp1.2.2.2.2, hp2.2.2.2.2⟩

private lemma exists_witness_stripState3 {s : ℝ} (hL : (0 : ℝ) < 1) (hl_lo : (0 : ℝ) ≤ 0)
    (hl_hi : (0 : ℝ) < 2) (hs : (3 : ℝ) < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    ∃ (f₁ f₂ : IntervalL2 1) (h_lat₁ h_lat₂ : LateralL2 0 2) (ξ_star : StripState3 1 0 2 s),
      ξ_star ≠ 0 ∧ h_lat₁ ≠ 0 ∧ h_lat₂ ≠ 0 ∧
      ftilOp hL (hl_lo.trans_lt hl_hi) hs 1 0 1 0 f₁ 0 f₂ 0 h_lat₁ h_lat₂ ξ_star = 0 ∧
      penaltyOp3 hL 0 2 s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        stripWronskianA hL (stripState3U1 ξ_star) (stripState3U2 ξ_star)
          (stripState3Ell ξ_star) x = 1) ∧
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ_star) ⟨x, hx⟩ = 1) ∧
      (∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U1 ξ_star)) q v) p w = 0) ∧
      (∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U2 ξ_star)) q v) p w = 0) := by
  have hl : (0 : ℝ) < 2 := hl_lo.trans_lt hl_hi
  obtain ⟨u₁, u₂, f₁, f₂, h_lat₁, h_lat₂, ℓ, hu₁, hu₂, hℓ_val, _, hW_eq,
      hlat₁_ne, hlat₂_ne, hF1, hF2, _, _, _, _, _, _⟩ := exists_witness_data3 hL hl hs
  obtain ⟨ξ_star, hξ_eq⟩ : ∃ ξ : StripState3 1 0 2 s, ξ = mkStripState3 u₁ u₂ ℓ 0 0 := ⟨_, rfl⟩
  have hU1 : stripState3U1 ξ_star = u₁ := by rw [hξ_eq, stripState3U1_mk]
  have hU2 : stripState3U2 ξ_star = u₂ := by rw [hξ_eq, stripState3U2_mk]
  have hEll : stripState3Ell ξ_star = ℓ := by rw [hξ_eq, stripState3Ell_mk]
  have hG1 : stripState3Gam1 ξ_star = 0 := by rw [hξ_eq, stripState3Gam1_mk]
  have hG2 : stripState3Gam2 ξ_star = 0 := by rw [hξ_eq, stripState3Gam2_mk]
  have hF : ftilOp hL hl hs 1 0 1 0 f₁ 0 f₂ 0 h_lat₁ h_lat₂ ξ_star = 0 := by
    rw [ftilOp_def, ftilRawOp_def, dataVec3_def, hU1, hU2, hEll, hG1, hG2, hF1, hF2, sub_self]
  have hP : penaltyOp3 hL 0 2 s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change (penaltyOp3 hL 0 2 s ξ_star).fst = 0
      rw [fst_penaltyOp3_apply, hG1, hG2, sub_zero]
    · change (penaltyOp3 hL 0 2 s ξ_star).snd = 1
      rw [snd_penaltyOp3_apply, hEll, hℓ_val 0 (left_mem_Icc.mpr hL.le)]
  have hne0 : ξ_star ≠ 0 := fun h0 ↦ by
    have hu2_0 : u₂ = 0 := by rw [← hU2, h0, map_zero]
    have hcl : pt2 0 1 ∈ closure (stripRect 1 0 2) :=
      pt2_mem_closure_stripRect_Icc hL hl (left_mem_Icc.mpr hL.le) ⟨by norm_num, by norm_num⟩
    have h1 := (hu₂ _ hcl).1
    rw [hu2_0, FractionalSobolev.c2Ext_zero, Pi.zero_apply] at h1
    norm_num at h1
  refine ⟨f₁, f₂, h_lat₁, h_lat₂, ξ_star, hne0, hlat₁_ne, hlat₂_ne, hF, hP,
    fun x hx ↦ by rw [hU1, hU2, hEll, hW_eq x hx], fun x hx ↦ by rw [hEll, hℓ_val x hx],
    fun p hp v w ↦ ?_, fun p hp v w ↦ ?_⟩
  · rw [hU1]; exact (hu₁ p hp).2.2 v w
  · rw [hU2]; exact (hu₂ p hp).2.2 v w

private lemma witness_stripState3_exact {s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {f₁ f₂ : IntervalL2 1} {h_lat₁ h_lat₂ : LateralL2 0 2} {ξ_star : StripState3 1 0 2 s}
    (hF : ftilOp hL hl hs 1 0 1 0 f₁ 0 f₂ 0 h_lat₁ h_lat₂ ξ_star = 0)
    (hP : penaltyOp3 hL 0 2 s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
    (hW_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      stripWronskianA hL (stripState3U1 ξ_star) (stripState3U2 ξ_star)
        (stripState3Ell ξ_star) x = 1)
    (hℓ_val : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ_star) ⟨x, hx⟩ = 1) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∀ (ξ₀ : StripState3 1 0 2 s),
      ‖ξ₀ - ξ_star‖ < ρ / 2 →
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U1 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) →
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U2 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) →
      ∀ {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n), Tendsto ε atTop (𝓝 0) →
        (∀ n, Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilRawOp hL hl hs 1 0 1 0)
          (ftilLinCLM hL hl hs 1 0 1 0
            (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
            (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
          (penaltyOp3 hL 0 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
          ξ₀ (dataVec3 1 0 2 f₁ 0 f₂ 0 h_lat₁ h_lat₂) ε hε n ∈ Metric.ball ξ_star ρ) ∧
        Tendsto (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilRawOp hL hl hs 1 0 1 0)
          (ftilLinCLM hL hl hs 1 0 1 0
            (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
            (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
          (penaltyOp3 hL 0 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
          ξ₀ (dataVec3 1 0 2 f₁ 0 f₂ 0 h_lat₁ h_lat₂) ε hε) atTop (𝓝 ξ_star) :=
  thm_convfrozenNewton_exact hL le_rfl hl hs 1 0 1 0 f₁ 0 f₂ 0 h_lat₁ h_lat₂ 1 ξ_star hF hP
    (fun x hx ↦ by rw [hW_eq x hx]; exact one_ne_zero)
    (fun x hx ↦ by rw [hℓ_val x hx]; constructor <;> norm_num) 0 0

private lemma witness_stripState3_noisy {s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {f₁ f₂ : IntervalL2 1} {h_lat₁ h_lat₂ : LateralL2 0 2} {ξ_star : StripState3 1 0 2 s}
    (hF : ftilOp hL hl hs 1 0 1 0 f₁ 0 f₂ 0 h_lat₁ h_lat₂ ξ_star = 0)
    (hP : penaltyOp3 hL 0 2 s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
    (hW_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      stripWronskianA hL (stripState3U1 ξ_star) (stripState3U2 ξ_star)
        (stripState3Ell ξ_star) x = 1)
    (hℓ_val : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ_star) ⟨x, hx⟩ = 1) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∀ (ξ₀ : StripState3 1 0 2 s),
      ‖ξ₀ - ξ_star‖ < ρ / 2 →
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U1 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) →
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U2 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) →
      ∀ {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ) (_hθ₁ : θ < 1)
        {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 1},
        (∀ᶠ δ in nhdsWithin 0 (Ioi 0),
          √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - 0‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 + ‖g₂δ δ - 0‖ ^ 2) ≤ δ) →
        ∀ {n_star : ℝ → ℕ}, Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop →
          Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) →
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∀ n ≤ n_star δ,
            Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
              (ftilRawOp hL hl hs 1 0 1 0)
              (ftilLinCLM hL hl hs 1 0 1 0
                (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
                (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
              (penaltyOp3 hL 0 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
              ξ₀ (dataVec3 1 0 2 (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h_lat₁ h_lat₂)
              (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈
                Metric.ball ξ_star ρ) ∧
          Tendsto (fun δ ↦ Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
              (ftilRawOp hL hl hs 1 0 1 0)
              (ftilLinCLM hL hl hs 1 0 1 0
                (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
                (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
              (penaltyOp3 hL 0 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
              ξ₀ (dataVec3 1 0 2 (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h_lat₁ h_lat₂)
              (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ))
            (nhdsWithin 0 (Ioi 0)) (𝓝 ξ_star) :=
  thm_convfrozenNewton_noisy_geom hL le_rfl hl hs 1 0 1 0 f₁ 0 f₂ 0 h_lat₁ h_lat₂ 1 ξ_star hF hP
    (fun x hx ↦ by rw [hW_eq x hx]; exact one_ne_zero)
    (fun x hx ↦ by rw [hℓ_val x hx]; constructor <;> norm_num) 0 0

private lemma witness_stripState3_pert {s : ℝ} (hs : (3 : ℝ) < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ_star : StripState3 1 0 2 s)
    (hu1_d2 : ∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U1 ξ_star)) q v) p w = 0)
    (hu2_d2 : ∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U2 ξ_star)) q v) p w = 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ξ₀ : StripState3 1 0 2 s,
      ξ₀ ≠ ξ_star ∧ 0 < ‖ξ₀ - ξ_star‖ ∧ ‖ξ₀ - ξ_star‖ < ρ / 2 ∧
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U1 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) ∧
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U2 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := intervalIoo_finiteMeasure' 0 1
  have hc₁_mem := memLp_const (1 : ℝ) (μ := volume.restrict (Ioo (0 : ℝ) 1)) (p := 2)
  obtain ⟨c₁, hc₁_eq⟩ : ∃ c : IntervalL2 1, c = hc₁_mem.toLp _ := ⟨_, rfl⟩
  have hc₁_ne : c₁ ≠ 0 := by rw [hc₁_eq]; exact const_one_toLp_ne_zero zero_lt_one hc₁_mem
  let u₂ := stripState3U2 ξ_star
  obtain ⟨δξ, hδξ_eq⟩ : ∃ d : StripState3 1 0 2 s, d = mkStripState3 u₂ u₂ 0 c₁ c₁ := ⟨_, rfl⟩
  have hδξ_ne : δξ ≠ 0 := fun h0 ↦ hc₁_ne (by
    have h := congrArg stripState3Gam1 h0
    rwa [hδξ_eq, stripState3Gam1_mk, map_zero] at h)
  let t : ℝ := ρ / (4 * ‖δξ‖)
  obtain ⟨ξ₀, hξ₀_eq⟩ : ∃ ξ : StripState3 1 0 2 s, ξ = ξ_star + t • δξ := ⟨_, rfl⟩
  have hdist := exists_distinct_perturbation_mem ξ_star δξ hδξ_ne hρ
  dsimp only at hdist
  rw [← hξ₀_eq] at hdist
  have hu1_eq : stripState3U1 ξ₀ = stripState3U1 ξ_star + t • u₂ := by
    rw [hξ₀_eq, clm_add_smul (stripState3U1 (L := 1) (l_lo := 0) (l_hi := 2) (s := s)),
      hδξ_eq, stripState3U1_mk]
  have hu2_eq : stripState3U2 ξ₀ = stripState3U2 ξ_star + t • u₂ := by
    rw [hξ₀_eq, clm_add_smul (stripState3U2 (L := 1) (l_lo := 0) (l_hi := 2) (s := s)),
      hδξ_eq, stripState3U2_mk]
  have hLip₁ : LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U1 ξ₀)) q e2Plane) p)
      (closure (stripRect 1 0 2)) := by
    rw [hu1_eq]
    exact c2Ext_lipschitz_zero_add_smul hs (stripState3U1 ξ_star) u₂ t hu1_d2 hu2_d2
  have hLip₂ : LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U2 ξ₀)) q e2Plane) p)
      (closure (stripRect 1 0 2)) := by
    rw [hu2_eq]
    exact c2Ext_lipschitz_zero_add_smul hs (stripState3U2 ξ_star) u₂ t hu2_d2 hu2_d2
  exact ⟨ξ₀, hdist.1, hdist.2.1, hdist.2.2, hLip₁, hLip₂⟩

private lemma exists_pert_both {E : Type*} [NormedAddCommGroup E]
    (ξ_star : E) (L₁ L₂ : E → Prop) (P₁ P₂ : E → ℝ → Prop)
    (h1 : ∃ ρ₁ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₁ → ∀ ξ₀ : E,
      ‖ξ₀ - ξ_star‖ < ρ / 2 → L₁ ξ₀ → L₂ ξ₀ → P₁ ξ₀ ρ)
    (h2 : ∃ ρ₂ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₂ → ∀ ξ₀ : E,
      ‖ξ₀ - ξ_star‖ < ρ / 2 → L₁ ξ₀ → L₂ ξ₀ → P₂ ξ₀ ρ)
    (hpert : ∀ {ρ : ℝ}, 0 < ρ → ∃ ξ₀ : E,
      ξ₀ ≠ ξ_star ∧ 0 < ‖ξ₀ - ξ_star‖ ∧ ‖ξ₀ - ξ_star‖ < ρ / 2 ∧ L₁ ξ₀ ∧ L₂ ξ₀) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∃ ξ₀ : E,
      ξ₀ ≠ ξ_star ∧ 0 < ‖ξ₀ - ξ_star‖ ∧ ‖ξ₀ - ξ_star‖ < ρ / 2 ∧ P₁ ξ₀ ρ ∧ P₂ ξ₀ ρ := by
  rcases h1 with ⟨ρ₁, hρ₁, h1'⟩
  rcases h2 with ⟨ρ₂, hρ₂, h2'⟩
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun {ρ} hρ ↦ ?_⟩
  rcases hpert hρ.1 with ⟨ξ₀, hne, hpos, hlt, hL₁, hL₂⟩
  exact ⟨ξ₀, hne, hpos, hlt,
    h1' ⟨hρ.1, lt_of_lt_of_le hρ.2 (min_le_left _ _)⟩ ξ₀ hlt hL₁ hL₂,
    h2' ⟨hρ.1, lt_of_lt_of_le hρ.2 (min_le_right _ _)⟩ ξ₀ hlt hL₁ hL₂⟩

private lemma witness_stripState3_conv_both {s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {f₁ f₂ : IntervalL2 1} {h_lat₁ h_lat₂ : LateralL2 0 2} {ξ_star : StripState3 1 0 2 s}
    (hF : ftilOp hL hl hs 1 0 1 0 f₁ 0 f₂ 0 h_lat₁ h_lat₂ ξ_star = 0)
    (hP : penaltyOp3 hL 0 2 s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
    (hW_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      stripWronskianA hL (stripState3U1 ξ_star) (stripState3U2 ξ_star)
        (stripState3Ell ξ_star) x = 1)
    (hℓ_val : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ_star) ⟨x, hx⟩ = 1)
    (hu1_d2 : ∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U1 ξ_star)) q v) p w = 0)
    (hu2_d2 : ∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2) (stripState3U2 ξ_star)) q v) p w = 0) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∃ (ξ₀ : StripState3 1 0 2 s),
      ξ₀ ≠ ξ_star ∧ 0 < ‖ξ₀ - ξ_star‖ ∧ ‖ξ₀ - ξ_star‖ < ρ / 2 ∧
      (∀ {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n), Tendsto ε atTop (𝓝 0) →
        (∀ n, Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilRawOp hL hl hs 1 0 1 0)
          (ftilLinCLM hL hl hs 1 0 1 0
            (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
            (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
          (penaltyOp3 hL 0 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
          ξ₀ (dataVec3 1 0 2 f₁ 0 f₂ 0 h_lat₁ h_lat₂) ε hε n ∈ Metric.ball ξ_star ρ) ∧
        Tendsto (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilRawOp hL hl hs 1 0 1 0)
          (ftilLinCLM hL hl hs 1 0 1 0
            (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
            (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
          (penaltyOp3 hL 0 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
          ξ₀ (dataVec3 1 0 2 f₁ 0 f₂ 0 h_lat₁ h_lat₂) ε hε) atTop (𝓝 ξ_star)) ∧
      (∀ {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ) (_hθ₁ : θ < 1)
        {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 1},
        (∀ᶠ δ in nhdsWithin 0 (Ioi 0),
          √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - 0‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 + ‖g₂δ δ - 0‖ ^ 2) ≤ δ) →
        ∀ {n_star : ℝ → ℕ}, Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop →
          Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) →
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∀ n ≤ n_star δ,
            Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
              (ftilRawOp hL hl hs 1 0 1 0)
              (ftilLinCLM hL hl hs 1 0 1 0
                (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
                (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
              (penaltyOp3 hL 0 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
              ξ₀ (dataVec3 1 0 2 (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h_lat₁ h_lat₂)
              (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈
                Metric.ball ξ_star ρ) ∧
          Tendsto (fun δ ↦ Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
              (ftilRawOp hL hl hs 1 0 1 0)
              (ftilLinCLM hL hl hs 1 0 1 0
                (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
                (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
              (penaltyOp3 hL 0 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
              ξ₀ (dataVec3 1 0 2 (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h_lat₁ h_lat₂)
              (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ))
            (nhdsWithin 0 (Ioi 0)) (𝓝 ξ_star)) :=
  exists_pert_both ξ_star _ _ _ _
    (witness_stripState3_exact hL hl hs hF hP hW_eq hℓ_val)
    (witness_stripState3_noisy hL hl hs hF hP hW_eq hℓ_val)
    (fun hρ ↦ witness_stripState3_pert hs ξ_star hu1_d2 hu2_d2 hρ)

/-- Joint standing-hypothesis non-vacuity witness for `thm_convfrozenNewton_exact` and
`thm_convfrozenNewton_noisy_geom` (`thm:convfrozenNewton`, `fracCauchy.tex:1166–1175`), built on
the harmonic pair `u₁(x, y) = x`, `u₂(x, y) = 1`, Dirichlet lateral BCs `(1, 0, 1, 0)` with
nonzero `h_lat₁, h_lat₂`, `ℓ ≡ 1`, `γ̃₁ = γ̃₂ = 0` (`W ≡ 1`), and genuinely distinct initial
iterate `ξ₀ ≠ ξ_star` (`0 < ‖ξ₀ - ξ_star‖ < ρ / 2`). -/
theorem nonvacuity_thm_convfrozenNewton :
    let _ : Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < (4 : ℝ)) :=
      fact_plane2_finrank_div_two_lt (by norm_num : (1 : ℝ) < 4)
    ∃ (f₁ g₁ f₂ g₂ : IntervalL2 1) (h_lat₁ h_lat₂ : LateralL2 0 2)
      (ξ_star : StripState3 1 0 2 4),
      ξ_star ≠ 0 ∧ h_lat₁ ≠ 0 ∧ h_lat₂ ≠ 0 ∧
      ftilOp (by norm_num) (by norm_num) (by norm_num) 1 0 1 0
        f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ_star = 0 ∧
      penaltyOp3 (by norm_num) 0 2 4 ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        stripWronskianA (by norm_num) (stripState3U1 ξ_star) (stripState3U2 ξ_star)
          (stripState3Ell ξ_star) x = 1) ∧
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL (by norm_num) (stripState3Ell ξ_star) ⟨x, hx⟩ = 1) ∧
      (∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∃ (ξ₀ : StripState3 1 0 2 4),
        ξ₀ ≠ ξ_star ∧ 0 < ‖ξ₀ - ξ_star‖ ∧ ‖ξ₀ - ξ_star‖ < ρ / 2 ∧
        (∀ {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n), Tendsto ε atTop (𝓝 0) →
          (∀ n, Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
            (ftilRawOp (by norm_num) (by norm_num) (by norm_num) 1 0 1 0)
            (ftilLinCLM (by norm_num) (by norm_num) (by norm_num) 1 0 1 0
              (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
              (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
            (penaltyOp3 (by norm_num) 0 2 4) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
            ξ₀ (dataVec3 1 0 2 f₁ g₁ f₂ g₂ h_lat₁ h_lat₂) ε hε n ∈ Metric.ball ξ_star ρ) ∧
          Tendsto (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
            (ftilRawOp (by norm_num) (by norm_num) (by norm_num) 1 0 1 0)
            (ftilLinCLM (by norm_num) (by norm_num) (by norm_num) 1 0 1 0
              (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
              (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
            (penaltyOp3 (by norm_num) 0 2 4) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
            ξ₀ (dataVec3 1 0 2 f₁ g₁ f₂ g₂ h_lat₁ h_lat₂) ε hε) atTop (𝓝 ξ_star)) ∧
        (∀ {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ) (_hθ₁ : θ < 1)
          {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 1},
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0),
            √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - g₁‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 + ‖g₂δ δ - g₂‖ ^ 2) ≤ δ) →
          ∀ {n_star : ℝ → ℕ}, Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop →
            Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) →
            (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∀ n ≤ n_star δ,
              Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
                (ftilRawOp (by norm_num) (by norm_num) (by norm_num) 1 0 1 0)
                (ftilLinCLM (by norm_num) (by norm_num) (by norm_num) 1 0 1 0
                  (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
                  (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
                (penaltyOp3 (by norm_num) 0 2 4) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
                ξ₀ (dataVec3 1 0 2 (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h_lat₁ h_lat₂)
                (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈
                  Metric.ball ξ_star ρ) ∧
            Tendsto (fun δ ↦ Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
                (ftilRawOp (by norm_num) (by norm_num) (by norm_num) 1 0 1 0)
                (ftilLinCLM (by norm_num) (by norm_num) (by norm_num) 1 0 1 0
                  (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀)
                  (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
                (penaltyOp3 (by norm_num) 0 2 4) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
                ξ₀ (dataVec3 1 0 2 (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h_lat₁ h_lat₂)
                (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ))
              (nhdsWithin 0 (Ioi 0)) (𝓝 ξ_star))) := by
  intro _
  obtain ⟨f₁, f₂, h_lat₁, h_lat₂, ξ_star, hne0, hlat₁_ne, hlat₂_ne, hF, hP, hW_eq, hℓ_val,
      hu1_d2, hu2_d2⟩ :=
    exists_witness_stripState3 (s := 4) (by norm_num) le_rfl (by norm_num) (by norm_num)
  exact ⟨f₁, 0, f₂, 0, h_lat₁, h_lat₂, ξ_star, hne0, hlat₁_ne, hlat₂_ne, hF, hP, hW_eq, hℓ_val,
    witness_stripState3_conv_both (by norm_num) (by norm_num) (by norm_num)
      hF hP hW_eq hℓ_val hu1_d2 hu2_d2⟩

private lemma caputoRevYCLM_eq_zero_of_partialY_zero {α s : ℝ} (hL : (0 : ℝ) < 1)
    (hl : (0 : ℝ) < 2) (hs : (3 : ℝ) < s) (hα0 : 0 < α) (hα1 : α < 1)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] {u : HoldAllSobolev 1 2 s}
    (hu_y : ∀ p ∈ closure (stripRect 1 0 2),
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u) p e2Plane = 0) :
    caputoRevYCLM hL hl hs hα0 hα1 u = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [caputoRevYCLM_ae_eq hL hl hs hα0 hα1 u, Lp.coeFn_zero ℝ 2 _,
    ae_restrict_mem (measurableSet_stripRect 1 0 2)] with p hp hz hmem
  rw [mem_stripRect_iff] at hmem
  rw [hp, hz, Pi.zero_apply, caputoDeriv_def]
  have hcongr : riemannLiouvilleIntegral (1 - α) 0
      (deriv fun t ↦ FractionalSobolev.c2Ext (stripRect 1 0 2) u (pt2 (p 0) (2 - t)))
      (p 1) = riemannLiouvilleIntegral (1 - α) 0 (0 : ℝ → ℝ) (p 1) := by
    refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    have hcl : pt2 (p 0) (2 - t) ∈ closure (stripRect 1 0 2) :=
      pt2_mem_closure_stripRect_Icc hL hl ⟨hmem.1.1.le, hmem.1.2.le⟩
        ⟨by linarith [ht.2, hmem.2.2], by linarith [ht.1]⟩
    rw [deriv_c2Ext_revY hs u (p 0) t, hu_y _ hcl, neg_zero]
    rfl
  rw [hcongr, riemannLiouvilleIntegral_zero]

private lemma witness_alpha_half_ops {α s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) (hα0 : 0 < α) (hα1 : α < 1)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u : HoldAllSobolev 1 2 s} {f : IntervalL2 1} {ℓ : IntervalH1 1} {c₀ : ℝ}
    (hu_y : ∀ p ∈ closure (stripRect 1 0 2),
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u) p e2Plane = 0)
    (hu_x : ∀ p ∈ closure (stripRect 1 0 2),
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u) p e1Plane = c₀)
    (h_tr : horizTraceValCLM hL hs 0 u = f)
    (h_imp : impedanceGraphL2 hL hs u ℓ 0 = 0) :
    ftilAlphaSingleRawOp hL hl hs hα0 hα1 1 1 ((1 / 2 : ℝ) • u) ((1 / 2 : ℝ) • u) ℓ 0 =
      dataVecSingle3Alpha 1 2 hL f 0
        (lateralRobinCLM hl hs 1 0 1 0 ((1 / 2 : ℝ) • u))
        (lateralRobinCLM hl hs 1 0 1 0 ((1 / 2 : ℝ) • u)) := by
  have h_der : derivYCLM hL hl hs u = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [derivYCLM_ae_eq hL hl hs u, Lp.coeFn_zero ℝ 2 _,
      ae_restrict_mem (measurableSet_stripRect 1 0 2)] with p hp hz hmem
    rw [hp, hz, Pi.zero_apply, hu_y p (subset_closure hmem)]
  have h_cap : caputoRevYCLM hL hl hs hα0 hα1 u = 0 :=
    caputoRevYCLM_eq_zero_of_partialY_zero hL hl hs hα0 hα1 hu_y
  have h_sq : sqrtNegLapXCLM hL hl hs u = 0 :=
    sqrtNegLapXCLM_eq_zero_of_partialX_const_in_x hL hl hs fun y hy ↦
      ⟨c₀, fun x hx ↦ hu_x _ (pt2_mem_closure_stripRect_Icc hL hl hx ⟨hy.1.le, hy.2.le⟩)⟩
  have h_sqR : sqrtNegLapXRevYCLM hL hl hs u = 0 :=
    sqrtNegLapXRevYCLM_eq_zero_of_partialX_const_in_x hL hl hs fun y hy ↦
      ⟨c₀, fun x hx ↦ hu_x _ (pt2_mem_closure_stripRect_Icc hL hl hx ⟨hy.1.le, hy.2.le⟩)⟩
  have hcap_up : caputoRevYCLM hL hl hs hα0 hα1 ((1 / 2 : ℝ) • u) = 0 := by
    rw [ContinuousLinearMap.map_smul, h_cap, smul_zero]
  have hsqR_up : sqrtNegLapXRevYCLM hL hl hs ((1 / 2 : ℝ) • u) = 0 := by
    rw [ContinuousLinearMap.map_smul, h_sqR, smul_zero]
  have hder_up : derivYCLM hL hl hs ((1 / 2 : ℝ) • u) = 0 := by
    rw [ContinuousLinearMap.map_smul, h_der, smul_zero]
  have hsq_up : sqrtNegLapXCLM hL hl hs ((1 / 2 : ℝ) • u) = 0 := by
    rw [ContinuousLinearMap.map_smul, h_sq, smul_zero]
  have htr_up : horizTraceValCLM hL hs 0 ((1 / 2 : ℝ) • u) = (1 / 2 : ℝ) • f := by
    rw [ContinuousLinearMap.map_smul, h_tr]
  have hsum : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u = u := by
    rw [← add_smul]; norm_num
  rw [ftilAlphaSingleRawOp_def, dataVecSingle3Alpha_def, mkObsSingle3Alpha_def,
    mkObsSingle3Alpha_def]
  apply WithLp.ofLp_injective 2
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    (WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
      (WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) ?_))))
  · change caputoRevYCLM hL hl hs hα0 hα1 ((1 / 2 : ℝ) • u) +
        sqrtNegLapXRevYCLM hL hl hs ((1 / 2 : ℝ) • u) = 0
    rw [hcap_up, hsqR_up, add_zero]
  · change derivYCLM hL hl hs ((1 / 2 : ℝ) • u) + sqrtNegLapXCLM hL hl hs ((1 / 2 : ℝ) • u) = 0
    rw [hder_up, hsq_up, add_zero]
  · change horizTraceValCLM hL hs 0 ((1 / 2 : ℝ) • u) =
        (1 / 2 : ℝ) • (f + invSqrtNegLapXIntervalCLM hL 0)
    rw [htr_up, ContinuousLinearMap.map_zero, add_zero]
  · change horizTraceValCLM hL hs 0 ((1 / 2 : ℝ) • u) =
        (1 / 2 : ℝ) • (f - invSqrtNegLapXIntervalCLM hL 0)
    rw [htr_up, ContinuousLinearMap.map_zero, sub_zero]
  · rfl
  · rfl
  · change impedanceGraphL2 hL hs ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u) ℓ 0 = 0
    rw [hsum, h_imp]

private lemma witness_state3Alpha_hF {α s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) (hα0 : 0 < α) (hα1 : α < 1)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u₁ u₂ : HoldAllSobolev 1 2 s} {f₁ f₂ : IntervalL2 1} {ℓ : IntervalH1 1}
    {up₁ up₂ : HoldAllSobolev 1 2 s} {h2P₁ h2P₂ : LateralL2 0 2}
    {ξ_star : State3Alpha 1 2 s}
    (hup₁_eq : up₁ = (1 / 2 : ℝ) • u₁) (hup₂_eq : up₂ = (1 / 2 : ℝ) • u₂)
    (hh2P₁_eq : h2P₁ = lateralRobinCLM hl hs 1 0 1 0 up₁)
    (hh2P₂_eq : h2P₂ = lateralRobinCLM hl hs 1 0 1 0 up₂)
    (hUp1 : state3AlphaUp1 ξ_star = up₁) (hUm1 : state3AlphaUm1 ξ_star = up₁)
    (hUp2 : state3AlphaUp2 ξ_star = up₂) (hUm2 : state3AlphaUm2 ξ_star = up₂)
    (hEll : state3AlphaEll ξ_star = ℓ)
    (hG1 : state3AlphaGam1 ξ_star = 0) (hG2 : state3AlphaGam2 ξ_star = 0)
    (hu₁_y : ∀ p ∈ closure (stripRect 1 0 2),
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u₁) p e2Plane = 0)
    (hu₁_x : ∀ p ∈ closure (stripRect 1 0 2),
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u₁) p e1Plane = 1)
    (hu₂_y : ∀ p ∈ closure (stripRect 1 0 2),
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u₂) p e2Plane = 0)
    (hu₂_x : ∀ p ∈ closure (stripRect 1 0 2),
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u₂) p e1Plane = 0)
    (h_tr1 : horizTraceValCLM hL hs 0 u₁ = f₁) (h_imp1 : impedanceGraphL2 hL hs u₁ ℓ 0 = 0)
    (h_tr2 : horizTraceValCLM hL hs 0 u₂ = f₂) (h_imp2 : impedanceGraphL2 hL hs u₂ ℓ 0 = 0) :
    ftilAlphaOp hL hl hs hα0 hα1 1 1 f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂ ξ_star = 0 := by
  have hF1_raw_op := witness_alpha_half_ops hL hl hs hα0 hα1 hu₁_y hu₁_x h_tr1 h_imp1
  have hF2_raw_op := witness_alpha_half_ops hL hl hs hα0 hα1 hu₂_y hu₂_x h_tr2 h_imp2
  have hF1 : ftilAlphaSingleRawOp hL hl hs hα0 hα1 1 1 up₁ up₁ ℓ 0 =
      dataVecSingle3Alpha 1 2 hL f₁ 0 h2P₁ h2P₁ := by
    rw [hh2P₁_eq, hup₁_eq]; exact hF1_raw_op
  have hF2 : ftilAlphaSingleRawOp hL hl hs hα0 hα1 1 1 up₂ up₂ ℓ 0 =
      dataVecSingle3Alpha 1 2 hL f₂ 0 h2P₂ h2P₂ := by
    rw [hh2P₂_eq, hup₂_eq]; exact hF2_raw_op
  rw [ftilAlphaOp_def, sub_eq_zero, ftilAlphaRawOp_def, dataVec3Alpha_def,
    hUp1, hUm1, hUp2, hUm2, hEll, hG1, hG2, hF1, hF2]

private lemma witness_state3Alpha_hP {s : ℝ} (hL : (0 : ℝ) < 1)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {ℓ : IntervalH1 1} {ξ_star : State3Alpha 1 2 s}
    (hEll : state3AlphaEll ξ_star = ℓ)
    (hG1 : state3AlphaGam1 ξ_star = 0) (hG2 : state3AlphaGam2 ξ_star = 0)
    (hℓ0 : TauCeti.W1p.intervalRepresentativeL hL ℓ ⟨0, left_mem_Icc.mpr hL.le⟩ = 1) :
    penaltyOp3Alpha hL 2 s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)) :=
  withLp_prod_ext_dis
    (by rw [fst_penaltyOp3Alpha_apply, hG1, hG2, sub_zero, WithLp.toLp_fst])
    (by rw [snd_penaltyOp3Alpha_apply, hEll, hℓ0, WithLp.toLp_snd])

private lemma witness_state3Alpha_hne0 {s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u₂ : HoldAllSobolev 1 2 s} {ξ_star : State3Alpha 1 2 s}
    (hu2_sum_eq : state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star = u₂)
    (hu₂_pt : FractionalSobolev.c2Ext (stripRect 1 0 2) u₂ (pt2 0 1) = 1) :
    ξ_star ≠ 0 := fun h0 ↦ by
  have hsum0 : u₂ = 0 := by
    rw [← hu2_sum_eq, h0, state3AlphaUp2.map_zero, state3AlphaUm2.map_zero, add_zero]
  rw [hsum0, FractionalSobolev.c2Ext_zero, Pi.zero_apply] at hu₂_pt
  norm_num at hu₂_pt

private lemma witness_state3Alpha_of {α s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) (hα0 : 0 < α) (hα1 : α < 1)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u₁ u₂ : HoldAllSobolev 1 2 s} {f₁ f₂ : IntervalL2 1} {ℓ : IntervalH1 1}
    (hu₁ : ∀ p ∈ closure (stripRect 1 0 2),
      FractionalSobolev.c2Ext (stripRect 1 0 2) u₁ p = p 0 ∧
      (∀ v : Plane2, fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u₁) p v = v 0) ∧
      (∀ v w : Plane2, fderiv ℝ (fun q ↦
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u₁) q v) p w = 0))
    (hu₂ : ∀ p ∈ closure (stripRect 1 0 2),
      FractionalSobolev.c2Ext (stripRect 1 0 2) u₂ p = 1 ∧
      (∀ v : Plane2, fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u₂) p v = 0) ∧
      (∀ v w : Plane2, fderiv ℝ (fun q ↦
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2) u₂) q v) p w = 0))
    (hℓ_val : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      TauCeti.W1p.intervalRepresentativeL hL ℓ ⟨x, hx⟩ = 1)
    (hW_eq : ∀ x ∈ Icc (0 : ℝ) 1, stripWronskianA hL u₁ u₂ ℓ x = 1)
    (h_tr1 : horizTraceValCLM hL hs 0 u₁ = f₁) (h_tr2 : horizTraceValCLM hL hs 0 u₂ = f₂)
    (h_lat1_ne : lateralRobinCLM hl hs 1 0 1 0 u₁ ≠ 0)
    (h_lat2_ne : lateralRobinCLM hl hs 1 0 1 0 u₂ ≠ 0)
    (h_imp1 : impedanceGraphL2 hL hs u₁ ℓ 0 = 0) (h_imp2 : impedanceGraphL2 hL hs u₂ ℓ 0 = 0) :
    ∃ (h2P₁ h2P₂ : LateralL2 0 2) (ξ_star : State3Alpha 1 2 s),
      ξ_star ≠ 0 ∧ h2P₁ ≠ 0 ∧ h2P₂ ≠ 0 ∧
      state3AlphaUp2 ξ_star = state3AlphaUm2 ξ_star ∧
      ftilAlphaOp hL hl hs hα0 hα1 1 1 f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂ ξ_star = 0 ∧
      penaltyOp3Alpha hL 2 s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        stripWronskianA hL (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)
          (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (state3AlphaEll ξ_star) x = 1) ∧
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_star) ⟨x, hx⟩ = 1) ∧
      (∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)) q v) p w = 0) ∧
      (∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star)) q v) p w = 0) := by
  let up₁ : HoldAllSobolev 1 2 s := (1 / 2 : ℝ) • u₁
  let up₂ : HoldAllSobolev 1 2 s := (1 / 2 : ℝ) • u₂
  let h2P₁ : LateralL2 0 2 := lateralRobinCLM hl hs 1 0 1 0 up₁
  let h2P₂ : LateralL2 0 2 := lateralRobinCLM hl hs 1 0 1 0 up₂
  let ξ_star : State3Alpha 1 2 s := mkState3Alpha up₁ up₁ up₂ up₂ ℓ 0 0
  have hu1_sum_eq : state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star = u₁ := by
    rw [state3AlphaUp1_mk, state3AlphaUm1_mk, ← add_smul]; norm_num
  have hu2_sum_eq : state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star = u₂ := by
    rw [state3AlphaUp2_mk, state3AlphaUm2_mk, ← add_smul]; norm_num
  have h2P₁_ne : h2P₁ ≠ 0 := by
    dsimp only [h2P₁, up₁]
    rw [map_smul]
    exact smul_ne_zero (by norm_num) h_lat1_ne
  have h2P₂_ne : h2P₂ ≠ 0 := by
    dsimp only [h2P₂, up₂]
    rw [map_smul]
    exact smul_ne_zero (by norm_num) h_lat2_ne
  have hF := witness_state3Alpha_hF hL hl hs hα0 hα1 (rfl : up₁ = (1 / 2 : ℝ) • u₁)
    (rfl : up₂ = (1 / 2 : ℝ) • u₂) (rfl : h2P₁ = lateralRobinCLM hl hs 1 0 1 0 up₁)
    (rfl : h2P₂ = lateralRobinCLM hl hs 1 0 1 0 up₂)
    (state3AlphaUp1_mk _ _ _ _ _ _ _) (state3AlphaUm1_mk _ _ _ _ _ _ _)
    (state3AlphaUp2_mk _ _ _ _ _ _ _) (state3AlphaUm2_mk _ _ _ _ _ _ _)
    (state3AlphaEll_mk _ _ _ _ _ _ _) (state3AlphaGam1_mk _ _ _ _ _ _ _)
    (state3AlphaGam2_mk _ _ _ _ _ _ _)
    (fun p hp ↦ by rw [(hu₁ p hp).2.1 e2Plane, e2Plane_zero])
    (fun p hp ↦ by rw [(hu₁ p hp).2.1 e1Plane, e1Plane_zero])
    (fun p hp ↦ (hu₂ p hp).2.1 e2Plane)
    (fun p hp ↦ (hu₂ p hp).2.1 e1Plane)
    h_tr1 h_imp1 h_tr2 h_imp2
  have hP := witness_state3Alpha_hP hL (state3AlphaEll_mk up₁ up₁ up₂ up₂ ℓ 0 0)
    (state3AlphaGam1_mk up₁ up₁ up₂ up₂ ℓ 0 0) (state3AlphaGam2_mk up₁ up₁ up₂ up₂ ℓ 0 0)
    (hℓ_val 0 (left_mem_Icc.mpr hL.le))
  have hne0 := witness_state3Alpha_hne0 hu2_sum_eq
    (hu₂ _ (pt2_mem_closure_stripRect_Icc hL hl (left_mem_Icc.mpr hL.le)
      ⟨by norm_num, by norm_num⟩)).1
  refine ⟨h2P₁, h2P₂, ξ_star, hne0, h2P₁_ne, h2P₂_ne,
    by rw [state3AlphaUp2_mk, state3AlphaUm2_mk], hF, hP,
    fun x hx ↦ by rw [hu1_sum_eq, hu2_sum_eq, state3AlphaEll_mk, hW_eq x hx],
    fun x hx ↦ by rw [state3AlphaEll_mk, hℓ_val x hx],
    fun p hp v w ↦ ?_, fun p hp v w ↦ ?_⟩
  · rw [hu1_sum_eq]; exact (hu₁ p hp).2.2 v w
  · rw [hu2_sum_eq]; exact (hu₂ p hp).2.2 v w

private lemma exists_witness_state3Alpha {α s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) (hα0 : 0 < α) (hα1 : α < 1)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    ∃ (f₁ f₂ : IntervalL2 1) (h2P₁ h2P₂ : LateralL2 0 2) (ξ_star : State3Alpha 1 2 s),
      ξ_star ≠ 0 ∧ h2P₁ ≠ 0 ∧ h2P₂ ≠ 0 ∧
      state3AlphaUp2 ξ_star = state3AlphaUm2 ξ_star ∧
      ftilAlphaOp hL hl hs hα0 hα1 1 1 f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂ ξ_star = 0 ∧
      penaltyOp3Alpha hL 2 s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        stripWronskianA hL (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)
          (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (state3AlphaEll ξ_star) x = 1) ∧
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_star) ⟨x, hx⟩ = 1) ∧
      (∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)) q v) p w = 0) ∧
      (∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star)) q v) p w = 0) := by
  obtain ⟨u₁, u₂, f₁, f₂, h_lat₁, h_lat₂, ℓ, hu₁, hu₂, hℓ_val, _, hW_eq,
      hlat1_ne, hlat2_ne, _, _, h_tr1, h_tr2, hlat1_eq, hlat2_eq, h_imp1, h_imp2⟩ :=
    exists_witness_data3 hL hl hs
  obtain ⟨h2P₁, h2P₂, ξ_star, hrest⟩ :=
    witness_state3Alpha_of hL hl hs hα0 hα1 hu₁ hu₂ hℓ_val hW_eq h_tr1 h_tr2
      (hlat1_eq.symm ▸ hlat1_ne) (hlat2_eq.symm ▸ hlat2_ne) h_imp1 h_imp2
  exact ⟨f₁, f₂, h2P₁, h2P₂, ξ_star, hrest⟩

private lemma witness_state3Alpha_exact {α s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) (hα0 : 0 < α) (hα1 : α < 1)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {f₁ f₂ : IntervalL2 1} {h2P₁ h2P₂ : LateralL2 0 2} {ξ_star : State3Alpha 1 2 s}
    (hF : ftilAlphaOp hL hl hs hα0 hα1 1 1 f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂ ξ_star = 0)
    (hP : penaltyOp3Alpha hL 2 s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
    (hW_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      stripWronskianA hL (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)
        (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (state3AlphaEll ξ_star) x = 1)
    (hℓ_val : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_star) ⟨x, hx⟩ = 1) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∀ (ξ₀ : State3Alpha 1 2 s),
      ‖ξ₀ - ξ_star‖ < ρ / 2 →
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) →
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) →
      ∀ {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n), Tendsto ε atTop (𝓝 0) →
        (∀ n, Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilAlphaRawOp hL hl hs hα0 hα1 1 1)
          (ftilAlphaLinCLM hL hl hs hα0 hα1 1 1 ξ₀)
          (penaltyOp3Alpha hL 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
          ξ₀ (dataVec3Alpha 1 2 hL f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂) ε hε n ∈
            Metric.ball ξ_star ρ) ∧
        Tendsto (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilAlphaRawOp hL hl hs hα0 hα1 1 1)
          (ftilAlphaLinCLM hL hl hs hα0 hα1 1 1 ξ₀)
          (penaltyOp3Alpha hL 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
          ξ₀ (dataVec3Alpha 1 2 hL f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂) ε hε)
          atTop (𝓝 ξ_star) :=
  cor_convfrozenNewton_alpha_exact hL hl hs (α₀ := 1) (α_L := 1) one_ne_zero one_ne_zero
    hα0 hα1 f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂ 1 ξ_star hF hP
    (fun x hx ↦ by rw [hW_eq x hx]; exact one_ne_zero)
    (fun x hx ↦ by rw [hℓ_val x hx]; constructor <;> norm_num) 0 0

private lemma witness_state3Alpha_noisy {α s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) (hα0 : 0 < α) (hα1 : α < 1)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {f₁ f₂ : IntervalL2 1} {h2P₁ h2P₂ : LateralL2 0 2} {ξ_star : State3Alpha 1 2 s}
    (hF : ftilAlphaOp hL hl hs hα0 hα1 1 1 f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂ ξ_star = 0)
    (hP : penaltyOp3Alpha hL 2 s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
    (hW_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      stripWronskianA hL (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)
        (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (state3AlphaEll ξ_star) x = 1)
    (hℓ_val : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_star) ⟨x, hx⟩ = 1) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∀ (ξ₀ : State3Alpha 1 2 s),
      ‖ξ₀ - ξ_star‖ < ρ / 2 →
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) →
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) →
      ∀ {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ) (_hθ₁ : θ < 1)
        {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 1},
        (∀ᶠ δ in nhdsWithin 0 (Ioi 0),
          √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - 0‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 + ‖g₂δ δ - 0‖ ^ 2) ≤ δ) →
        ∀ {n_star : ℝ → ℕ}, Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop →
          Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) →
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∀ n ≤ n_star δ,
            Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
              (ftilAlphaRawOp hL hl hs hα0 hα1 1 1)
              (ftilAlphaLinCLM hL hl hs hα0 hα1 1 1 ξ₀)
              (penaltyOp3Alpha hL 2 s)
              (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ))) ξ₀
              (dataVec3Alpha 1 2 hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h2P₁ h2P₁ h2P₂ h2P₂)
              (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈
                Metric.ball ξ_star ρ) ∧
          Tendsto (fun δ ↦ Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
              (ftilAlphaRawOp hL hl hs hα0 hα1 1 1)
              (ftilAlphaLinCLM hL hl hs hα0 hα1 1 1 ξ₀)
              (penaltyOp3Alpha hL 2 s)
              (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ))) ξ₀
              (dataVec3Alpha 1 2 hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h2P₁ h2P₁ h2P₂ h2P₂)
              (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ))
            (nhdsWithin 0 (Ioi 0)) (𝓝 ξ_star) :=
  cor_convfrozenNewton_alpha_noisy_geom hL hl hs (α₀ := 1) (α_L := 1) one_ne_zero one_ne_zero
    hα0 hα1 f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂ 1 ξ_star hF hP
    (fun x hx ↦ by rw [hW_eq x hx]; exact one_ne_zero)
    (fun x hx ↦ by rw [hℓ_val x hx]; constructor <;> norm_num) 0 0

private lemma pert_sum_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a₁ a₂ b₁ b₂ c : E) (t : ℝ) (hc : c + c = b₁ + b₂) :
    (a₁ + t • c) + (a₂ + t • c) = (a₁ + a₂) + t • (b₁ + b₂) := by
  rw [add_add_add_comm, ← smul_add, hc]

private lemma state3Alpha_pert_sum1 {s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ_star δξ ξ₀ : State3Alpha 1 2 s) (up₂ : HoldAllSobolev 1 2 s) (c₁ : IntervalL2 1)
    (t : ℝ) (hξ₀ : ξ₀ = ξ_star + t • δξ)
    (hδξ : δξ = mkState3Alpha up₂ up₂ up₂ up₂ 0 c₁ c₁)
    (hup₂_sum : up₂ + up₂ = state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) :
    state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀ =
      (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star) +
        t • (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) := by
  have h1 : state3AlphaUp1 ξ₀ = state3AlphaUp1 ξ_star + t • up₂ := by
    rw [hξ₀, clm_add_smul (state3AlphaUp1 (L := 1) (lbar := 2) (s := s)),
      hδξ, state3AlphaUp1_mk]
  have h2 : state3AlphaUm1 ξ₀ = state3AlphaUm1 ξ_star + t • up₂ := by
    rw [hξ₀, clm_add_smul (state3AlphaUm1 (L := 1) (lbar := 2) (s := s)),
      hδξ, state3AlphaUm1_mk]
  rw [h1, h2]
  exact pert_sum_eq _ _ _ _ _ t hup₂_sum

private lemma state3Alpha_pert_sum2 {s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ_star δξ ξ₀ : State3Alpha 1 2 s) (up₂ : HoldAllSobolev 1 2 s) (c₁ : IntervalL2 1)
    (t : ℝ) (hξ₀ : ξ₀ = ξ_star + t • δξ)
    (hδξ : δξ = mkState3Alpha up₂ up₂ up₂ up₂ 0 c₁ c₁)
    (hup₂_sum : up₂ + up₂ = state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) :
    state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀ =
      (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) +
        t • (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) := by
  have h1 : state3AlphaUp2 ξ₀ = state3AlphaUp2 ξ_star + t • up₂ := by
    rw [hξ₀, clm_add_smul (state3AlphaUp2 (L := 1) (lbar := 2) (s := s)),
      hδξ, state3AlphaUp2_mk]
  have h2 : state3AlphaUm2 ξ₀ = state3AlphaUm2 ξ_star + t • up₂ := by
    rw [hξ₀, clm_add_smul (state3AlphaUm2 (L := 1) (lbar := 2) (s := s)),
      hδξ, state3AlphaUm2_mk]
  rw [h1, h2]
  exact pert_sum_eq _ _ _ _ _ t hup₂_sum

private lemma witness_state3Alpha_pert {s : ℝ} (hs : (3 : ℝ) < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ_star : State3Alpha 1 2 s)
    (hupm2 : state3AlphaUp2 ξ_star = state3AlphaUm2 ξ_star)
    (hu1_d2 : ∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2)
        (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)) q v) p w = 0)
    (hu2_d2 : ∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2)
        (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star)) q v) p w = 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ξ₀ : State3Alpha 1 2 s,
      ξ₀ ≠ ξ_star ∧ 0 < ‖ξ₀ - ξ_star‖ ∧ ‖ξ₀ - ξ_star‖ < ρ / 2 ∧
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) ∧
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
        (closure (stripRect 1 0 2)) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := intervalIoo_finiteMeasure' 0 1
  have hc₁_mem := memLp_const (1 : ℝ) (μ := volume.restrict (Ioo (0 : ℝ) 1)) (p := 2)
  obtain ⟨c₁, hc₁_eq⟩ : ∃ c : IntervalL2 1, c = hc₁_mem.toLp _ := ⟨_, rfl⟩
  have hc₁_ne : c₁ ≠ 0 := by rw [hc₁_eq]; exact const_one_toLp_ne_zero zero_lt_one hc₁_mem
  obtain ⟨up₂, hup2_def⟩ : ∃ u : HoldAllSobolev 1 2 s, u = state3AlphaUp2 ξ_star := ⟨_, rfl⟩
  obtain ⟨δξ_alpha, hδξ_eq⟩ : ∃ d : State3Alpha 1 2 s,
      d = mkState3Alpha up₂ up₂ up₂ up₂ 0 c₁ c₁ := ⟨_, rfl⟩
  have hδξ_ne : δξ_alpha ≠ 0 := fun h0 ↦ hc₁_ne (by
    have h := congrArg state3AlphaGam1 h0
    rwa [hδξ_eq, state3AlphaGam1_mk, map_zero] at h)
  let t : ℝ := ρ / (4 * ‖δξ_alpha‖)
  obtain ⟨ξ₀, hξ₀_eq⟩ : ∃ ξ : State3Alpha 1 2 s, ξ = ξ_star + t • δξ_alpha := ⟨_, rfl⟩
  have hdist := exists_distinct_perturbation_mem ξ_star δξ_alpha hδξ_ne hρ
  dsimp only at hdist
  rw [← hξ₀_eq] at hdist
  have hup₂_sum : up₂ + up₂ = state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star := by
    rw [hup2_def, hupm2]
  have hu1_eq := state3Alpha_pert_sum1 ξ_star δξ_alpha ξ₀ up₂ c₁ t hξ₀_eq hδξ_eq hup₂_sum
  have hu2_eq := state3Alpha_pert_sum2 ξ_star δξ_alpha ξ₀ up₂ c₁ t hξ₀_eq hδξ_eq hup₂_sum
  have hLip₁ : LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2)
        (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
      (closure (stripRect 1 0 2)) := by
    rw [hu1_eq]
    exact c2Ext_lipschitz_zero_add_smul hs
      (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)
      (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) t hu1_d2 hu2_d2
  have hLip₂ : LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
      (closure (stripRect 1 0 2)) := by
    rw [hu2_eq]
    exact c2Ext_lipschitz_zero_add_smul hs
      (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star)
      (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) t hu2_d2 hu2_d2
  exact ⟨ξ₀, hdist.1, hdist.2.1, hdist.2.2, hLip₁, hLip₂⟩

private lemma witness_state3Alpha_conv_both {α s : ℝ} (hL : (0 : ℝ) < 1) (hl : (0 : ℝ) < 2)
    (hs : (3 : ℝ) < s) (hα0 : 0 < α) (hα1 : α < 1)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {f₁ f₂ : IntervalL2 1} {h2P₁ h2P₂ : LateralL2 0 2} {ξ_star : State3Alpha 1 2 s}
    (hupm2 : state3AlphaUp2 ξ_star = state3AlphaUm2 ξ_star)
    (hF : ftilAlphaOp hL hl hs hα0 hα1 1 1 f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂ ξ_star = 0)
    (hP : penaltyOp3Alpha hL 2 s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
    (hW_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      stripWronskianA hL (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)
        (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (state3AlphaEll ξ_star) x = 1)
    (hℓ_val : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_star) ⟨x, hx⟩ = 1)
    (hu1_d2 : ∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2)
        (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)) q v) p w = 0)
    (hu2_d2 : ∀ p ∈ closure (stripRect 1 0 2), ∀ v w : Plane2, fderiv ℝ (fun q ↦ fderiv ℝ
      (FractionalSobolev.c2Ext (stripRect 1 0 2)
        (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star)) q v) p w = 0) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∃ (ξ₀ : State3Alpha 1 2 s),
      ξ₀ ≠ ξ_star ∧ 0 < ‖ξ₀ - ξ_star‖ ∧ ‖ξ₀ - ξ_star‖ < ρ / 2 ∧
      (∀ {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n), Tendsto ε atTop (𝓝 0) →
        (∀ n, Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilAlphaRawOp hL hl hs hα0 hα1 1 1)
          (ftilAlphaLinCLM hL hl hs hα0 hα1 1 1 ξ₀)
          (penaltyOp3Alpha hL 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
          ξ₀ (dataVec3Alpha 1 2 hL f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂) ε hε n ∈
            Metric.ball ξ_star ρ) ∧
        Tendsto (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilAlphaRawOp hL hl hs hα0 hα1 1 1)
          (ftilAlphaLinCLM hL hl hs hα0 hα1 1 1 ξ₀)
          (penaltyOp3Alpha hL 2 s) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
          ξ₀ (dataVec3Alpha 1 2 hL f₁ 0 f₂ 0 h2P₁ h2P₁ h2P₂ h2P₂) ε hε)
          atTop (𝓝 ξ_star)) ∧
      (∀ {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ) (_hθ₁ : θ < 1)
        {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 1},
        (∀ᶠ δ in nhdsWithin 0 (Ioi 0),
          √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - 0‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 + ‖g₂δ δ - 0‖ ^ 2) ≤ δ) →
        ∀ {n_star : ℝ → ℕ}, Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop →
          Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) →
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∀ n ≤ n_star δ,
            Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
              (ftilAlphaRawOp hL hl hs hα0 hα1 1 1)
              (ftilAlphaLinCLM hL hl hs hα0 hα1 1 1 ξ₀)
              (penaltyOp3Alpha hL 2 s)
              (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ))) ξ₀
              (dataVec3Alpha 1 2 hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h2P₁ h2P₁ h2P₂ h2P₂)
              (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈
                Metric.ball ξ_star ρ) ∧
          Tendsto (fun δ ↦ Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
              (ftilAlphaRawOp hL hl hs hα0 hα1 1 1)
              (ftilAlphaLinCLM hL hl hs hα0 hα1 1 1 ξ₀)
              (penaltyOp3Alpha hL 2 s)
              (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ))) ξ₀
              (dataVec3Alpha 1 2 hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h2P₁ h2P₁ h2P₂ h2P₂)
              (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ))
            (nhdsWithin 0 (Ioi 0)) (𝓝 ξ_star)) :=
  exists_pert_both ξ_star _ _ _ _
    (witness_state3Alpha_exact hL hl hs hα0 hα1 hF hP hW_eq hℓ_val)
    (witness_state3Alpha_noisy hL hl hs hα0 hα1 hF hP hW_eq hℓ_val)
    (fun hρ ↦ witness_state3Alpha_pert hs ξ_star hupm2 hu1_d2 hu2_d2 hρ)

/-- Joint standing-hypothesis non-vacuity witness for `cor_convfrozenNewton_alpha_exact` and
`cor_convfrozenNewton_alpha_noisy_geom` (`cor:convfrozenNewton_alpha`, `fracCauchy.tex:1207–1214`)
at any fixed fractional order `α ∈ (0, 1)`, with `α₀ = α_L = 1`, `up₁ = um₁ = (1/2) • u₁`,
`up₂ = um₂ = (1/2) • u₂`, nonzero lateral data `h2P₁, h2M₁, h2P₂, h2M₂`, `ℓ ≡ 1`, `γ̃₁ = γ̃₂ = 0`
(`W ≡ 1`), and genuinely distinct initial iterate `ξ₀ ≠ ξ_star` (`0 < ‖ξ₀ - ξ_star‖ < ρ / 2`). -/
theorem nonvacuity_cor_convfrozenNewton_alpha {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let _ : Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < (4 : ℝ)) :=
      fact_plane2_finrank_div_two_lt (by norm_num : (1 : ℝ) < 4)
    ∃ (f₁ g₁ f₂ g₂ : IntervalL2 1) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 2)
      (ξ_star : State3Alpha 1 2 4),
      ξ_star ≠ 0 ∧ h2P₁ ≠ 0 ∧ h2M₁ ≠ 0 ∧ h2P₂ ≠ 0 ∧ h2M₂ ≠ 0 ∧
      ftilAlphaOp (by norm_num) (by norm_num) (by norm_num) hα0 hα1 1 1 f₁ g₁ f₂ g₂
        h2P₁ h2M₁ h2P₂ h2M₂ ξ_star = 0 ∧
      penaltyOp3Alpha (by norm_num) 2 4 ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        stripWronskianA (by norm_num) (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)
          (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (state3AlphaEll ξ_star) x = 1) ∧
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL (by norm_num) (state3AlphaEll ξ_star) ⟨x, hx⟩ = 1) ∧
      (∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∃ (ξ₀ : State3Alpha 1 2 4),
        ξ₀ ≠ ξ_star ∧ 0 < ‖ξ₀ - ξ_star‖ ∧ ‖ξ₀ - ξ_star‖ < ρ / 2 ∧
        (∀ {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n), Tendsto ε atTop (𝓝 0) →
          (∀ n, Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
            (ftilAlphaRawOp (by norm_num) (by norm_num) (by norm_num) hα0 hα1 1 1)
            (ftilAlphaLinCLM (by norm_num) (by norm_num) (by norm_num) hα0 hα1 1 1 ξ₀)
            (penaltyOp3Alpha (by norm_num) 2 4) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
            ξ₀ (dataVec3Alpha 1 2 (by norm_num) f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂) ε hε n ∈
              Metric.ball ξ_star ρ) ∧
          Tendsto (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
            (ftilAlphaRawOp (by norm_num) (by norm_num) (by norm_num) hα0 hα1 1 1)
            (ftilAlphaLinCLM (by norm_num) (by norm_num) (by norm_num) hα0 hα1 1 1 ξ₀)
            (penaltyOp3Alpha (by norm_num) 2 4) (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)))
            ξ₀ (dataVec3Alpha 1 2 (by norm_num) f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂) ε hε)
            atTop (𝓝 ξ_star)) ∧
        (∀ {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ) (_hθ₁ : θ < 1)
          {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 1},
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0),
            √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - g₁‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 + ‖g₂δ δ - g₂‖ ^ 2) ≤ δ) →
          ∀ {n_star : ℝ → ℕ}, Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop →
            Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) →
            (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∀ n ≤ n_star δ,
              Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
                (ftilAlphaRawOp (by norm_num) (by norm_num) (by norm_num) hα0 hα1 1 1)
                (ftilAlphaLinCLM (by norm_num) (by norm_num) (by norm_num) hα0 hα1 1 1 ξ₀)
                (penaltyOp3Alpha (by norm_num) 2 4)
                (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ))) ξ₀
                (dataVec3Alpha 1 2 (by norm_num) (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
                  h2P₁ h2M₁ h2P₂ h2M₂)
                (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈
                  Metric.ball ξ_star ρ) ∧
            Tendsto (fun δ ↦ Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
                (ftilAlphaRawOp (by norm_num) (by norm_num) (by norm_num) hα0 hα1 1 1)
                (ftilAlphaLinCLM (by norm_num) (by norm_num) (by norm_num) hα0 hα1 1 1 ξ₀)
                (penaltyOp3Alpha (by norm_num) 2 4)
                (WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ))) ξ₀
                (dataVec3Alpha 1 2 (by norm_num) (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
                  h2P₁ h2M₁ h2P₂ h2M₂)
                (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ))
              (nhdsWithin 0 (Ioi 0)) (𝓝 ξ_star))) := by
  intro _
  obtain ⟨f₁, f₂, h2P₁, h2P₂, ξ_star, hne0, h2P₁_ne, h2P₂_ne, hupm2, hF, hP, hW_eq, hℓ_val,
      hu1_d2, hu2_d2⟩ :=
    exists_witness_state3Alpha (s := 4) (by norm_num) (by norm_num) (by norm_num) hα0 hα1
  exact ⟨f₁, 0, f₂, 0, h2P₁, h2P₁, h2P₂, h2P₂, ξ_star, hne0, h2P₁_ne, h2P₁_ne, h2P₂_ne, h2P₂_ne,
    hF, hP, hW_eq, hℓ_val,
    witness_state3Alpha_conv_both (by norm_num) (by norm_num) (by norm_num) hα0 hα1
      hupm2 hF hP hW_eq hℓ_val hu1_d2 hu2_d2⟩

/-- `α`-independent non-degenerate `State3Alpha 1 2 4` witness family `(ξ_star, f₁, 0, f₂, 0)`
satisfying `ftilAlphaOp ... ξ_star = 0`, `penaltyOp3Alpha ... ξ_star = (0, 1)`, `W ≡ 1`, and
explicit linear/constant `c2Ext` values for all `α ∈ (0, 1)` simultaneously. -/
theorem exists_witness_state3Alpha_family :
    let _ : Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < (4 : ℝ)) :=
      fact_plane2_finrank_div_two_lt (by norm_num : (1 : ℝ) < 4)
    ∃ (f₁ f₂ : IntervalL2 1) (h2P₁ h2P₂ : LateralL2 0 2) (ξ_star : State3Alpha 1 2 4),
      ξ_star ≠ 0 ∧
      (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1),
        ftilAlphaOp (by norm_num) (by norm_num) (by norm_num) hα0 hα1 1 1 f₁ 0 f₂ 0
          h2P₁ h2P₁ h2P₂ h2P₂ ξ_star = 0) ∧
      penaltyOp3Alpha (by norm_num) 2 4 ξ_star = WithLp.toLp 2 ((0 : IntervalL2 1), (1 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        stripWronskianA (by norm_num) (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)
          (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (state3AlphaEll ξ_star) x = 1) ∧
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL (by norm_num) (state3AlphaEll ξ_star) ⟨x, hx⟩ = 1) ∧
      TauCeti.W1p.gradient (state3AlphaEll ξ_star) = 0 ∧
      state3AlphaGam1 ξ_star = 0 ∧
      state3AlphaGam2 ξ_star = 0 ∧
      (∀ p ∈ closure (stripRect 1 0 2),
        FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star) p = p 0 ∧
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)) p e1Plane = 1 ∧
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)) p e2Plane = 0) ∧
      (∀ p ∈ closure (stripRect 1 0 2),
        FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) p = 1 ∧
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star)) p e1Plane = 0 ∧
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star)) p e2Plane = 0) ∧
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)) q e2Plane) p)
        (closure (stripRect 1 0 2)) ∧
      LipschitzOnWith (0 : ℝ≥0) (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect 1 0 2)
          (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star)) q e2Plane) p)
        (closure (stripRect 1 0 2)) := by
  intro _
  have hL : (0 : ℝ) < 1 := by norm_num
  have hl : (0 : ℝ) < 2 := by norm_num
  have hs : (3 : ℝ) < 4 := by norm_num
  obtain ⟨u₁, u₂, f₁, f₂, _, _, ℓ, hu₁, hu₂, hℓ_val, hgrad_ℓ, hW_eq, _, _, _, _,
      h_tr1, h_tr2, _, _, h_imp1, h_imp2⟩ :=
    exists_witness_data3 hL hl hs
  let up₁ : HoldAllSobolev 1 2 4 := (1 / 2 : ℝ) • u₁
  let up₂ : HoldAllSobolev 1 2 4 := (1 / 2 : ℝ) • u₂
  let h2P₁ : LateralL2 0 2 := lateralRobinCLM hl hs 1 0 1 0 up₁
  let h2P₂ : LateralL2 0 2 := lateralRobinCLM hl hs 1 0 1 0 up₂
  let ξ_star : State3Alpha 1 2 4 := mkState3Alpha up₁ up₁ up₂ up₂ ℓ 0 0
  have hu1_sum : state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star = u₁ := by
    rw [state3AlphaUp1_mk, state3AlphaUm1_mk, ← add_smul]; norm_num
  have hu2_sum : state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star = u₂ := by
    rw [state3AlphaUp2_mk, state3AlphaUm2_mk, ← add_smul]; norm_num
  have hP := witness_state3Alpha_hP hL (state3AlphaEll_mk up₁ up₁ up₂ up₂ ℓ 0 0)
    (state3AlphaGam1_mk up₁ up₁ up₂ up₂ ℓ 0 0) (state3AlphaGam2_mk up₁ up₁ up₂ up₂ ℓ 0 0)
    (hℓ_val 0 (left_mem_Icc.mpr hL.le))
  have hne0 := witness_state3Alpha_hne0 hu2_sum
    (hu₂ _ (pt2_mem_closure_stripRect_Icc hL hl (left_mem_Icc.mpr hL.le)
      ⟨by norm_num, by norm_num⟩)).1
  have hLip₁ := c2Ext_lipschitz_zero_on_closure u₁ fun p hp v w ↦ (hu₁ p hp).2.2 v w
  have hLip₂ := c2Ext_lipschitz_zero_on_closure u₂ fun p hp v w ↦ (hu₂ p hp).2.2 v w
  refine ⟨f₁, f₂, h2P₁, h2P₂, ξ_star, hne0, ?_, hP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα0 hα1
    exact witness_state3Alpha_hF hL hl hs hα0 hα1 (rfl : up₁ = (1 / 2 : ℝ) • u₁)
      (rfl : up₂ = (1 / 2 : ℝ) • u₂) (rfl : h2P₁ = lateralRobinCLM hl hs 1 0 1 0 up₁)
      (rfl : h2P₂ = lateralRobinCLM hl hs 1 0 1 0 up₂)
      (state3AlphaUp1_mk _ _ _ _ _ _ _) (state3AlphaUm1_mk _ _ _ _ _ _ _)
      (state3AlphaUp2_mk _ _ _ _ _ _ _) (state3AlphaUm2_mk _ _ _ _ _ _ _)
      (state3AlphaEll_mk _ _ _ _ _ _ _) (state3AlphaGam1_mk _ _ _ _ _ _ _)
      (state3AlphaGam2_mk _ _ _ _ _ _ _)
      (fun p hp ↦ by rw [(hu₁ p hp).2.1 e2Plane, e2Plane_zero])
      (fun p hp ↦ by rw [(hu₁ p hp).2.1 e1Plane, e1Plane_zero])
      (fun p hp ↦ (hu₂ p hp).2.1 e2Plane)
      (fun p hp ↦ (hu₂ p hp).2.1 e1Plane)
      h_tr1 h_imp1 h_tr2 h_imp2
  · exact fun x hx ↦ by rw [hu1_sum, hu2_sum, state3AlphaEll_mk, hW_eq x hx]
  · exact fun x hx ↦ by rw [state3AlphaEll_mk, hℓ_val x hx]
  · rw [state3AlphaEll_mk, hgrad_ℓ]
  · exact state3AlphaGam1_mk _ _ _ _ _ _ _
  · exact state3AlphaGam2_mk _ _ _ _ _ _ _
  · intro p hp
    rw [hu1_sum]
    exact ⟨(hu₁ p hp).1, by rw [(hu₁ p hp).2.1 e1Plane, e1Plane_zero],
      by rw [(hu₁ p hp).2.1 e2Plane, e2Plane_zero]⟩
  · intro p hp
    rw [hu2_sum]
    exact ⟨(hu₂ p hp).1, (hu₂ p hp).2.1 e1Plane, (hu₂ p hp).2.1 e2Plane⟩
  · rw [hu1_sum]; exact hLip₁
  · rw [hu2_sum]; exact hLip₂

end Papers.arxiv_2309_13617
