module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Defs
public import Papers.arxiv_2309_13617.Cauchy3Operators

/-!
# Problem 3a (All-at-Once Forward Operator and Linearisation): `F̃` and `F̃'` (`2309.13617`)

Formalizes the shape-and-impedance linearised boundary operator `shapeImpedanceLinCLM` (`G`),
the unshifted and data-shifted all-at-once forward operators (`ftilSingleRawOp`, `ftilRawOp`,
`ftilOp`), and the frozen Fréchet-linearisation operators (`ftilSingleLinCLM`, `ftilLinCLM`)
together with their component projection and a.e.-evaluation lemmas for Section 3 of Kaltenbacher
and Rundell (`arXiv:2309.13617v1`).

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Real Topology

/-! ### 1. Shape-Impedance Linearisation `G` -/

private lemma memLp_graph_L2_mul_H1 {L : ℝ} (hL : 0 < L)
    (g : ℝ → ℝ) (hg : Continuous g) (w : IntervalL2 L) (dl : IntervalH1 L) :
    MemLp (fun x ↦ w x * g x *
      TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x))
      2 (volume.restrict (Ioo 0 L)) := by
  let hfn : ℝ → ℝ := fun x ↦
    g x * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)
  have hc : Continuous hfn :=
    hg.mul ((TauCeti.W1p.intervalRepresentativeL hL dl).continuous.comp continuous_projIcc)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr hL.le))
  refine ((Lp.memLp w).norm.const_mul M |>.of_le_mul
    ((Lp.memLp w).aestronglyMeasurable.mul hc.aestronglyMeasurable) (c := 1) (by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun x hx ↦ ?_
      change |(w : ℝ → ℝ) x * hfn x| ≤ 1 * ‖M * ‖(w : ℝ → ℝ) x‖‖
      rw [one_mul, abs_mul, Real.norm_of_nonneg (mul_nonneg hM_nn (norm_nonneg _)),
        Real.norm_eq_abs]
      have hxM : |hfn x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x (Ioo_subset_Icc_self hx)
      exact (mul_le_mul_of_nonneg_left hxM (abs_nonneg _)).trans_eq (mul_comm _ _))).ae_eq
    (Eventually.of_forall fun x ↦ (mul_assoc _ _ _).symm)

private def l2MulContRepCLM {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) (hg : Continuous g)
    (w : IntervalL2 L) (M : ℝ) (hM : 0 ≤ M) (hle : ∀ x ∈ Ioo 0 L, |g x| ≤ M) :
    IntervalH1 L →L[ℝ] IntervalL2 L :=
  LinearMap.mkContinuous
    { toFun := fun dl ↦ (memLp_graph_L2_mul_H1 hL g hg w dl).toLp _
      map_add' := fun dl₁ dl₂ ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_graph_L2_mul_H1 hL g hg w (dl₁ + dl₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_graph_L2_mul_H1 hL g hg w dl₁).toLp _)
            ((memLp_graph_L2_mul_H1 hL g hg w dl₂).toLp _),
          (memLp_graph_L2_mul_H1 hL g hg w dl₁).coeFn_toLp,
          (memLp_graph_L2_mul_H1 hL g hg w dl₂).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, map_add, ContinuousMap.coe_add, Pi.add_apply]; ring
      map_smul' := fun c dl ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_graph_L2_mul_H1 hL g hg w (c • dl)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_graph_L2_mul_H1 hL g hg w dl).toLp _),
          (memLp_graph_L2_mul_H1 hL g hg w dl).coeFn_toLp] with x h1 h2 h3
        dsimp only [RingHom.id_apply]; rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, map_smul,
          ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }
    (M * TauCeti.sobolevIntervalConst L * ‖w‖)
    (fun dl ↦ by
      have hc : 0 ≤ M * TauCeti.sobolevIntervalConst L * ‖dl‖ :=
        mul_nonneg (mul_nonneg hM (TauCeti.sobolevIntervalConst_pos hL).le) (norm_nonneg _)
      let gdl : ℝ → ℝ := fun x ↦
        g x * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x)
      have h_gdl_c : Continuous gdl :=
        hg.mul ((TauCeti.W1p.intervalRepresentativeL hL dl).continuous.comp continuous_projIcc)
      have h_mem : MemLp (fun x ↦ gdl x * w x) 2 (volume.restrict (Ioo 0 L)) :=
        memLp_cont_mul_L2 hL gdl h_gdl_c w
      have h_eq : (memLp_graph_L2_mul_H1 hL g hg w dl).toLp _ = h_mem.toLp _ :=
        Lp.ext (by
          filter_upwards [(memLp_graph_L2_mul_H1 hL g hg w dl).coeFn_toLp,
            h_mem.coeFn_toLp] with x ha hb
          rw [ha, hb]; dsimp only [gdl]; ring)
      change ‖(memLp_graph_L2_mul_H1 hL g hg w dl).toLp _‖ ≤
        M * TauCeti.sobolevIntervalConst L * ‖w‖ * ‖dl‖
      rw [h_eq]
      refine (norm_toLp_mul_le w h_mem hc fun x hx ↦ ?_).trans_eq (by ring)
      have hdl_x := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hL dl
        ⟨x, Ioo_subset_Icc_self hx⟩
      simp only [sub_zero] at hdl_x
      dsimp only [gdl]
      rw [abs_mul, projIcc_of_mem hL.le (Ioo_subset_Icc_self hx)]
      exact (mul_le_mul (hle x hx) hdl_x (abs_nonneg _) hM).trans_eq (by ring))

private lemma l2MulContRepCLM_ae_eq {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) (hg : Continuous g)
    (w : IntervalL2 L) (M : ℝ) (hM : 0 ≤ M) (hle : ∀ x ∈ Ioo 0 L, |g x| ≤ M) (dl : IntervalH1 L) :
    (l2MulContRepCLM hL g hg w M hM hle dl : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ w x * g x * TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) :=
  (memLp_graph_L2_mul_H1 hL g hg w dl).coeFn_toLp

/-- Continuous linear shape-and-impedance boundary derivative `G(u₀, ℓ₀, γ̃₀)(dl, dγ̃) ∈ L²(0, L)`
(`eqn:G`, `fracCauchy.tex:843–847`). -/
def shapeImpedanceLinCLM {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L) :
    WithLp 2 (IntervalH1 L × IntervalL2 L) →L[ℝ] IntervalL2 L :=
  let U := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
  let C_u := c2ExtSobolevConst hs * ‖u₀‖
  have hCu : 0 ≤ C_u := mul_nonneg (c2ExtSobolevConst_pos hs).le (norm_nonneg _)
  let hpt : ℝ → Plane2 := fun x ↦
    pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))
  have hpt_c : Continuous hpt := continuous_graph_pt2 hL ℓ₀
  let u_x : ℝ → ℝ := fun x ↦ fderiv ℝ U (hpt x) e1Plane
  let u_y : ℝ → ℝ := fun x ↦ fderiv ℝ U (hpt x) e2Plane
  let u_xy : ℝ → ℝ := fun x ↦ fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (hpt x) e1Plane
  let u_yy : ℝ → ℝ := fun x ↦ fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (hpt x) e2Plane
  let u_0 : ℝ → ℝ := fun x ↦ U (hpt x)
  let T₁ : IntervalH1 L →L[ℝ] IntervalL2 L :=
    -(contMulRepH1ToL2CLM hL u_yy ((c2Ext_fderiv2_continuous hs _ u₀ e2Plane e2Plane).comp hpt_c)
      C_u hCu fun x _ ↦ by simpa only [norm_e2Plane, mul_one] using
        (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀ (hpt x) e2Plane e2Plane).2.2) +
    l2MulContRepCLM hL u_xy ((c2Ext_fderiv2_continuous hs _ u₀ e2Plane e1Plane).comp hpt_c)
      (TauCeti.W1p.gradient ℓ₀) C_u hCu (fun x _ ↦ by
        simpa only [norm_e1Plane, norm_e2Plane, mul_one] using
          (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀ (hpt x) e2Plane e1Plane).2.2) -
    l2MulContRepCLM hL u_y ((c2Ext_fderiv_continuous hs _ u₀ e2Plane).comp hpt_c)
      gam₀ C_u hCu (fun x _ ↦ by
        simpa only [norm_e2Plane, mul_one] using
          (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀ (hpt x) e2Plane e2Plane).2.1) +
    (contMulL2CLM hL u_x ((c2Ext_fderiv_continuous hs _ u₀ e1Plane).comp hpt_c) C_u hCu
      fun x _ ↦ by simpa only [norm_e1Plane, mul_one] using
        (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀ (hpt x) e1Plane e1Plane).2.1).comp
      TauCeti.W1p.gradientL
  let T₂ : IntervalL2 L →L[ℝ] IntervalL2 L :=
    contMulL2CLM hL u_0 ((FractionalSobolev.continuous_c2Ext _ u₀).comp hpt_c) C_u hCu
      fun x _ ↦ (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀ (hpt x) e1Plane e1Plane).1
  let pr₁ := (ContinuousLinearMap.fst ℝ (IntervalH1 L) (IntervalL2 L)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (IntervalH1 L) (IntervalL2 L)).toContinuousLinearMap
  let pr₂ := (ContinuousLinearMap.snd ℝ (IntervalH1 L) (IntervalL2 L)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (IntervalH1 L) (IntervalL2 L)).toContinuousLinearMap
  T₁.comp pr₁ - T₂.comp pr₂

/-- Pointwise a.e. expression for `shapeImpedanceLinCLM` in terms of `TauCeti.W1p.gradient` and
partial derivatives of the `C²` extension `c2Ext`. -/
theorem shapeImpedanceLinCLM_ae_eq_gradient {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (dl, dgam)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 L)]
      fun x ↦
        -(partialYY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
              (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) -
            TauCeti.W1p.gradient ℓ₀ x *
              partialXY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
                (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) +
            gam₀ x *
              partialY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
                (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) *
          TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) +
        TauCeti.W1p.gradient dl x *
          partialX (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
            (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) -
        dgam x *
          FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
            (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) := by
  dsimp only [shapeImpedanceLinCLM]
  simp only [sub_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [TauCeti.W1p.gradientL_apply]
  filter_upwards [Lp.coeFn_sub (E := ℝ) (p := 2) _ _,
    Lp.coeFn_add (E := ℝ) (p := 2) _ _,
    Lp.coeFn_sub (E := ℝ) (p := 2) _ _,
    Lp.coeFn_add (E := ℝ) (p := 2) _ _,
    Lp.coeFn_neg (E := ℝ) (p := 2) _,
    contMulRepH1ToL2CLM_ae_eq hL _ _ _ _ _ dl,
    l2MulContRepCLM_ae_eq hL _ _ (TauCeti.W1p.gradient ℓ₀) _ _ _ dl,
    l2MulContRepCLM_ae_eq hL _ _ gam₀ _ _ _ dl,
    contMulL2CLM_ae_eq hL _ _ _ _ _ (TauCeti.W1p.gradient dl),
    contMulL2CLM_ae_eq hL _ _ _ _ _ dgam] with
    x hs1 ha1 hs2 ha2 hn h1 h2 h3 h4 h5
  rw [hs1, Pi.sub_apply, ha1, Pi.add_apply, hs2, Pi.sub_apply, ha2, Pi.add_apply, hn, Pi.neg_apply,
    h1, h2, h3, h4, h5, partialYY_toProd_c2Ext_eq_fderiv2 hs, partialXY_toProd_c2Ext_eq_fderiv2 hs,
    partialY_toProd_c2Ext_eq_fderiv hs, partialX_toProd_c2Ext_eq_fderiv hs]; ring

/-- Comparison between `shapeImpedanceLinCLM` (weak `H¹` gradient) and classical
`shapeImpedanceG` (`deriv` of the `H¹` representative). -/
theorem shapeImpedanceLinCLM_ae_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (dl, dgam)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 L)]
      fun x ↦
        shapeImpedanceG (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
          (fun t ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le t)) gam₀
          (fun t ↦ TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t)) dgam x +
          (TauCeti.W1p.gradient ℓ₀ x -
              deriv (fun t ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le t)) x) *
            partialXY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
              (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) *
            TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le x) +
          (TauCeti.W1p.gradient dl x -
              deriv (fun t ↦ TauCeti.W1p.intervalRepresentativeL hL dl (projIcc 0 L hL.le t)) x) *
            partialX (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
              (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) := by
  filter_upwards [shapeImpedanceLinCLM_ae_eq_gradient hL hs u₀ ℓ₀ gam₀ dl dgam] with x hx
  rw [hx, shapeImpedanceG_def, toProdFun_apply]; ring

/-! ### 2. All-at-Once Forward Operators `F̃` and Frozen Linearisation `F̃'` -/

private def mkObsSingle3 {L l_lo l_hi : ℝ} (pde : StripL2 L l_lo l_hi)
    (b0 b1 : IntervalL2 L) (lat : LateralL2 l_lo l_hi) (top : IntervalL2 L) :
    ObsSingle3 L l_lo l_hi :=
  WithLp.toLp 2 (pde, WithLp.toLp 2 (WithLp.toLp 2 (b0, b1), WithLp.toLp 2 (lat, top)))

/-- Single-excitation unshifted all-at-once forward map (`eqn:Ftilj`, `fracCauchy.tex:956–963`). -/
def ftilSingleRawOp {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (gam : IntervalL2 L) :
    ObsSingle3 L l_lo l_hi :=
  mkObsSingle3 (negLapStripCLM hL hl hs u) (horizTraceValCLM hL hs 0 u)
    (horizTraceDerivYCLM hL hs 0 u) (lateralRobinCLM hl hs α₀ β₀ α_L β_L u)
    (impedanceGraphL2 hL hs u ℓ gam)

theorem ftilSingleRawOp_def {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (gam : IntervalL2 L) :
    ftilSingleRawOp hL hl hs α₀ β₀ α_L β_L u ℓ gam =
      WithLp.toLp 2
        (negLapStripCLM hL hl hs u,
          WithLp.toLp 2
            (WithLp.toLp 2 (horizTraceValCLM hL hs 0 u, horizTraceDerivYCLM hL hs 0 u),
              WithLp.toLp 2 (lateralRobinCLM hl hs α₀ β₀ α_L β_L u,
                impedanceGraphL2 hL hs u ℓ gam))) := by rfl

/-- Two-excitation unshifted all-at-once forward map `F̃_raw` (`fracCauchy.tex:970`). -/
def ftilRawOp {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ : StripState3 L l_lo l_hi s) :
    WithLp 2 (ObsSingle3 L l_lo l_hi × ObsSingle3 L l_lo l_hi) :=
  WithLp.toLp 2
    (ftilSingleRawOp hL hl hs α₀ β₀ α_L β_L (stripState3U1 ξ) (stripState3Ell ξ)
        (stripState3Gam1 ξ),
      ftilSingleRawOp hL hl hs α₀ β₀ α_L β_L (stripState3U2 ξ) (stripState3Ell ξ)
        (stripState3Gam2 ξ))

theorem ftilRawOp_def {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ : StripState3 L l_lo l_hi s) :
    ftilRawOp hL hl hs α₀ β₀ α_L β_L ξ =
      WithLp.toLp 2
        (ftilSingleRawOp hL hl hs α₀ β₀ α_L β_L (stripState3U1 ξ) (stripState3Ell ξ)
            (stripState3Gam1 ξ),
          ftilSingleRawOp hL hl hs α₀ β₀ α_L β_L (stripState3U2 ξ) (stripState3Ell ξ)
            (stripState3Gam2 ξ)) := by rfl

/-- Embed single-excitation Cauchy and lateral data `(f, g, h_lat)` into
`ObsSingle3 L l_lo l_hi` (`eqn:Ftilj`). -/
def dataVecSingle3 (L l_lo l_hi : ℝ) (f g : IntervalL2 L)
    (h_lat : LateralL2 l_lo l_hi) : ObsSingle3 L l_lo l_hi :=
  mkObsSingle3 0 f g h_lat 0

/-- Embed two-excitation Cauchy and lateral data `(f₁, g₁, f₂, g₂, h_lat₁, h_lat₂)` into the
observation space (`eqn:Ftilj`). -/
def dataVec3 (L l_lo l_hi : ℝ) (f₁ g₁ f₂ g₂ : IntervalL2 L)
    (h_lat₁ h_lat₂ : LateralL2 l_lo l_hi) :
    WithLp 2 (ObsSingle3 L l_lo l_hi × ObsSingle3 L l_lo l_hi) :=
  WithLp.toLp 2
    (dataVecSingle3 L l_lo l_hi f₁ g₁ h_lat₁, dataVecSingle3 L l_lo l_hi f₂ g₂ h_lat₂)

theorem dataVecSingle3_def (L l_lo l_hi : ℝ) (f g : IntervalL2 L)
    (h_lat : LateralL2 l_lo l_hi) :
    dataVecSingle3 L l_lo l_hi f g h_lat =
      WithLp.toLp 2 ((0 : StripL2 L l_lo l_hi),
        WithLp.toLp 2 (WithLp.toLp 2 (f, g),
          WithLp.toLp 2 (h_lat, (0 : IntervalL2 L)))) := by rfl

theorem dataVec3_def (L l_lo l_hi : ℝ) (f₁ g₁ f₂ g₂ : IntervalL2 L)
    (h_lat₁ h_lat₂ : LateralL2 l_lo l_hi) :
    dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ =
      WithLp.toLp 2 (dataVecSingle3 L l_lo l_hi f₁ g₁ h_lat₁,
        dataVecSingle3 L l_lo l_hi f₂ g₂ h_lat₂) := by rfl

/-- Data-shifted all-at-once forward operator
`F̃(ξ) = F̃_raw(ξ) - dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂`
(`eqn:Ftilj`, `fracCauchy.tex:956–963`). -/
def ftilOp {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h_lat₁ h_lat₂ : LateralL2 l_lo l_hi)
    (ξ : StripState3 L l_lo l_hi s) :
    WithLp 2 (ObsSingle3 L l_lo l_hi × ObsSingle3 L l_lo l_hi) :=
  ftilRawOp hL hl hs α₀ β₀ α_L β_L ξ - dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂

theorem ftilOp_def {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h_lat₁ h_lat₂ : LateralL2 l_lo l_hi)
    (ξ : StripState3 L l_lo l_hi s) :
    ftilOp hL hl hs α₀ β₀ α_L β_L f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ =
      ftilRawOp hL hl hs α₀ β₀ α_L β_L ξ -
        dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ := by rfl

/-- Data independence of differences `F̃(ξ₁) - F̃(ξ₂) = F̃_raw(ξ₁) - F̃_raw(ξ₂)`. -/
theorem ftilOp_sub_eq_ftilRawOp_sub {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h_lat₁ h_lat₂ : LateralL2 l_lo l_hi)
    (ξ₁ ξ₂ : StripState3 L l_lo l_hi s) :
    ftilOp hL hl hs α₀ β₀ α_L β_L f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ₁ -
        ftilOp hL hl hs α₀ β₀ α_L β_L f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ₂ =
      ftilRawOp hL hl hs α₀ β₀ α_L β_L ξ₁ - ftilRawOp hL hl hs α₀ β₀ α_L β_L ξ₂ := by
  rw [ftilOp_def, ftilOp_def]; abel

/-- Hilbert norm squared of data perturbation in `Obs3`. -/
theorem norm_dataVec3_sub_dataVec3 {L l_lo l_hi : ℝ}
    (f₁ δf₁ g₁ δg₁ f₂ δf₂ g₂ δg₂ : IntervalL2 L) (h_lat₁ h_lat₂ : LateralL2 l_lo l_hi) :
    ‖dataVec3 L l_lo l_hi δf₁ δg₁ δf₂ δg₂ h_lat₁ h_lat₂ -
        dataVec3 L l_lo l_hi f₁ g₁ f₂ g₂ h_lat₁ h_lat₂‖ ^ 2 =
      ‖δf₁ - f₁‖ ^ 2 + ‖δg₁ - g₁‖ ^ 2 + ‖δf₂ - f₂‖ ^ 2 + ‖δg₂ - g₂‖ ^ 2 := by
  simp only [dataVec3_def, dataVecSingle3_def, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero]
  ring

/-- Single-excitation frozen linearisation `F̃'_j(u_{0,j}, ℓ₀, γ̃₀)` (`eqn:Ftilprime`). -/
def ftilSingleLinCLM {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L) :
    WithLp 2 (StripSobolev L l_lo l_hi s × WithLp 2 (IntervalH1 L × IntervalL2 L)) →L[ℝ]
      ObsSingle3 L l_lo l_hi :=
  let prU := (ContinuousLinearMap.fst ℝ (StripSobolev L l_lo l_hi s)
      (WithLp 2 (IntervalH1 L × IntervalL2 L))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (StripSobolev L l_lo l_hi s)
      (WithLp 2 (IntervalH1 L × IntervalL2 L))).toContinuousLinearMap
  let prLG := (ContinuousLinearMap.snd ℝ (StripSobolev L l_lo l_hi s)
      (WithLp 2 (IntervalH1 L × IntervalL2 L))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (StripSobolev L l_lo l_hi s)
      (WithLp 2 (IntervalH1 L × IntervalL2 L))).toContinuousLinearMap
  clmProdLp
    ((negLapStripCLM hL hl hs).comp prU)
    (clmProdLp
      (clmProdLp ((horizTraceValCLM hL hs 0).comp prU) ((horizTraceDerivYCLM hL hs 0).comp prU))
      (clmProdLp
        ((lateralRobinCLM hl hs α₀ β₀ α_L β_L).comp prU)
        ((impedanceGraphLinU hL hs ℓ₀ gam₀).comp prU -
          (shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀).comp prLG)))

/-- Full two-excitation frozen linearisation `F̃'(ξ₀)` (`eqn:Ftilprime`, `fracCauchy.tex:970–979`).
-/
def ftilLinCLM {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L) :
    StripState3 L l_lo l_hi s →L[ℝ]
      WithLp 2 (ObsSingle3 L l_lo l_hi × ObsSingle3 L l_lo l_hi) :=
  clmProdLp
    ((ftilSingleLinCLM hL hl hs α₀ β₀ α_L β_L u₀₁ ℓ₀ gam₀₁).comp
      (clmProdLp stripState3U1 (clmProdLp stripState3Ell stripState3Gam1)))
    ((ftilSingleLinCLM hL hl hs α₀ β₀ α_L β_L u₀₂ ℓ₀ gam₀₂).comp
      (clmProdLp stripState3U2 (clmProdLp stripState3Ell stripState3Gam2)))

@[simp]
theorem ftilLinCLM_fst_apply {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (dξ : StripState3 L l_lo l_hi s) :
    (ftilLinCLM hL hl hs α₀ β₀ α_L β_L u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ dξ).fst =
      ftilSingleLinCLM hL hl hs α₀ β₀ α_L β_L u₀₁ ℓ₀ gam₀₁
        (WithLp.toLp 2 (stripState3U1 dξ,
          WithLp.toLp 2 (stripState3Ell dξ, stripState3Gam1 dξ))) := by
  simp only [ftilLinCLM, clmProdLp_apply, ContinuousLinearMap.comp_apply, WithLp.toLp_fst]

@[simp]
theorem ftilLinCLM_snd_apply {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀₁ u₀₂ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀₁ gam₀₂ : IntervalL2 L)
    (dξ : StripState3 L l_lo l_hi s) :
    (ftilLinCLM hL hl hs α₀ β₀ α_L β_L u₀₁ u₀₂ ℓ₀ gam₀₁ gam₀₂ dξ).snd =
      ftilSingleLinCLM hL hl hs α₀ β₀ α_L β_L u₀₂ ℓ₀ gam₀₂
        (WithLp.toLp 2 (stripState3U2 dξ,
          WithLp.toLp 2 (stripState3Ell dξ, stripState3Gam2 dξ))) := by
  simp only [ftilLinCLM, clmProdLp_apply, ContinuousLinearMap.comp_apply, WithLp.toLp_snd]

theorem ftilSingleLinCLM_pde {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (du : StripSobolev L l_lo l_hi s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilSingleLinCLM hL hl hs α₀ β₀ α_L β_L u₀ ℓ₀ gam₀
      (WithLp.toLp 2 (du, WithLp.toLp 2 (dl, dgam)))).fst = negLapStripCLM hL hl hs du := by
  simp [ftilSingleLinCLM]

theorem ftilSingleLinCLM_b0 {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (du : StripSobolev L l_lo l_hi s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilSingleLinCLM hL hl hs α₀ β₀ α_L β_L u₀ ℓ₀ gam₀
      (WithLp.toLp 2 (du, WithLp.toLp 2 (dl, dgam)))).snd.fst.fst =
      horizTraceValCLM hL hs 0 du := by
  simp [ftilSingleLinCLM]

theorem ftilSingleLinCLM_b1 {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (du : StripSobolev L l_lo l_hi s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilSingleLinCLM hL hl hs α₀ β₀ α_L β_L u₀ ℓ₀ gam₀
      (WithLp.toLp 2 (du, WithLp.toLp 2 (dl, dgam)))).snd.fst.snd =
      horizTraceDerivYCLM hL hs 0 du := by
  simp [ftilSingleLinCLM]

theorem ftilSingleLinCLM_lat {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (du : StripSobolev L l_lo l_hi s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilSingleLinCLM hL hl hs α₀ β₀ α_L β_L u₀ ℓ₀ gam₀
      (WithLp.toLp 2 (du, WithLp.toLp 2 (dl, dgam)))).snd.snd.fst =
      lateralRobinCLM hl hs α₀ β₀ α_L β_L du := by
  simp [ftilSingleLinCLM]

theorem ftilSingleLinCLM_top {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (du : StripSobolev L l_lo l_hi s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilSingleLinCLM hL hl hs α₀ β₀ α_L β_L u₀ ℓ₀ gam₀
      (WithLp.toLp 2 (du, WithLp.toLp 2 (dl, dgam)))).snd.snd.snd =
      impedanceGraphLinU hL hs ℓ₀ gam₀ du -
        shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (dl, dgam)) := by
  simp [ftilSingleLinCLM]

end Papers.arxiv_2309_13617
