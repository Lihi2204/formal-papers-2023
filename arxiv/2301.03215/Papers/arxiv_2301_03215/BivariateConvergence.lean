module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourav Arora, Rajesh Kumar, Youcef Mammeri,
   "Elzaki Transform Based Accelerated Homotopy Perturbation Method for Multi-dimensional
   Smoluchowski's Coagulation and Coupled Coagulation-fragmentation Equations",
   arXiv:2301.03215v1, https://arxiv.org/abs/2301.03215. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.03215/README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2301_03215.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Convergence Analysis for Bivariate Smoluchowski's Coagulation Equation (`arXiv:2301.03215v1`)

Formalizes Section 5.3 (constant-kernel $K \equiv 1$ bivariate Smoluchowski coagulation) of Gourav
Arora, Rajesh Kumar, and Youcef Mammeri (`arXiv:2301.03215v1`), under standard Lean axioms.

## Main declarations
- **Carrier & $L^1$ coagulation**: `bsceQuadrant`, `bsceQuadrantMeasure`, `BSCEBanach`, `bsceConst`,
  `integrable_bivariateCoagOp_constKernel_one`, `integral_bivariateCoagOp_constKernel_one`,
  `integral_abs_bivariateCoagOp_constKernel_one_sub_le`, `bsceLpOp`, `bsceBanachOp`.
- **Volterra, convergence & errata**: `bsceExtend`, `bsceVolterra`, `bsceTildeQ`, `bsceBanachTerm`,
  `bsceBanachTrunc`, `bsceClosedBall`, `bsce_tildeQ_contractive_on_ball`, `bsce_ahpetm_convergence`,
  `hasDerivAt_bsceExtend_of_fixedPoint`, `bsceExpInit`, `bsce_ahpetm_convergence_expInit`,
  `bsce_tildeQ_not_globally_contractive`, `bsce_tm1_literal_delta_counterexample`,
  `bsce_thm4_literal_eq_counterexample`.

## Source correspondence
- `files/convergence.tex` lines 122--199: $C([0, t_0], L^1((0, \infty)^2))$, operator $\tilde{Q}$
  (`\eqref{tQ}`), Theorem 3 (`\label{tm1}`, $D = \{u : \|u\| \le 2 L\}$), and Theorem 4.

## Formalization notes
1. Theorem 3 (`\label{tm1}`, lines 148--152) states global contraction on $\mathbb{X}$ instead of
   $D = \{u : \|u\| \le 2 L\}$ (line 171); refuted by `bsce_tildeQ_not_globally_contractive`.
2. Theorem 3 (lines 151, 186) carries an extra $t_0$ in $\delta = O(t_0^2)$; refuted at
   $t_0 = 10^{-4}, T = 1$ on $u_0 = \mathrm{e}^{-x-y}$ (`bsce_tm1_literal_delta_counterexample`).
3. Theorem 4 (line 193) prints $\Psi_n^{\mathrm{FE}}$ and literal $=$; refuted at
   $t_0 = 10^{-3}, T = 59, n = 1$ by `bsce_thm4_literal_eq_counterexample`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2301_03215

open Filter Function MeasureTheory Set Topology

/-! ### 1. Canonical Two-Dimensional Banach Carrier -/

/-- Open positive quadrant $(0, \infty) \times (0, \infty) \subseteq \mathbb{R}^2$. -/
abbrev bsceQuadrant : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
/-- Two-dimensional Lebesgue measure restricted to $(0, \infty)^2$. -/
abbrev bsceQuadrantMeasure : Measure (ℝ × ℝ) := (volume.prod volume).restrict bsceQuadrant
private lemma bsceQuadrantMeasure_eq_restrict :
    bsceQuadrantMeasure = (volume : Measure (ℝ × ℝ)).restrict bsceQuadrant := by
  rw [bsceQuadrantMeasure, ← Measure.volume_eq_prod ℝ ℝ]
/-- Banach space $C([0, t_0], L^1((0, \infty)^2))$ of continuous bivariate cluster densities. -/
abbrev BSCEBanach (t₀ : ℝ) : Type := C(Icc (0 : ℝ) t₀, Lp ℝ 1 bsceQuadrantMeasure)
/-- Time-constant trajectory $t \mapsto u_0$ in `BSCEBanach t₀`. -/
def bsceConst (t₀ : ℝ) (u₀ : Lp ℝ 1 bsceQuadrantMeasure) : BSCEBanach t₀ := ContinuousMap.const _ u₀
/-- Pointwise evaluation of `bsceConst`. -/
@[simp, grind =] lemma bsceConst_apply (t₀ : ℝ) (u₀) (t) : bsceConst t₀ u₀ t = u₀ := rfl
/-- Supremum-norm upper bound `‖bsceConst t₀ u₀‖ ≤ ‖u₀‖`. -/
theorem norm_bsceConst_le (t₀ : ℝ) (u₀ : Lp ℝ 1 bsceQuadrantMeasure) :
    ‖bsceConst t₀ u₀‖ ≤ ‖u₀‖ := (ContinuousMap.norm_le _ (norm_nonneg u₀)).mpr fun _ ↦ le_rfl
/-- Exact supremum norm `‖bsceConst t₀ u₀‖ = ‖u₀‖` when $0 \le t_0$. -/
theorem norm_bsceConst {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 bsceQuadrantMeasure) :
    ‖bsceConst t₀ u₀‖ = ‖u₀‖ := le_antisymm (norm_bsceConst_le t₀ u₀)
  (by simpa using ContinuousMap.norm_coe_le_norm (bsceConst t₀ u₀) ⟨0, left_mem_Icc.mpr ht₀⟩)

/-! ### 2. Constant-Kernel Bivariate Coagulation Operator on $L^1((0, \infty)^2)$ -/

private def shearSubEquiv2 : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) :=
  MeasurableEquiv.prodComm.trans ((MeasurableEquiv.shearSubRight _).trans MeasurableEquiv.prodComm)
@[simp] private lemma shearSubEquiv2_apply (pq) : shearSubEquiv2 pq = (pq.1 - pq.2, pq.2) := rfl
private lemma measurePreserving_shearSubEquiv2 :
    MeasurePreserving shearSubEquiv2 volume volume := by
  have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := ⟨fun g ↦ by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact ((measurePreserving_add_right _ g.1).prod (measurePreserving_add_right _ g.2)).map_eq⟩
  rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ)]; exact measurePreserving_sub_prod volume volume
private def bivConv (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ q in Ioo 0 p.1 ×ˢ Ioo 0 p.2, f (p - q) * g q
private lemma bivConv_props {f g : ℝ × ℝ → ℝ}
    (hf : Integrable f bsceQuadrantMeasure) (hg : Integrable g bsceQuadrantMeasure) :
    Integrable (bivConv f g) bsceQuadrantMeasure ∧
      (∫ p, bivConv f g p ∂bsceQuadrantMeasure) =
        (∫ p, f p ∂bsceQuadrantMeasure) * (∫ q, g q ∂bsceQuadrantMeasure) ∧
      ∀ᵐ p ∂bsceQuadrantMeasure,
        IntegrableOn (fun q ↦ f (p - q) * g q) (Ioo 0 p.1 ×ˢ Ioo 0 p.2) := by
  let Qpos : Set ((ℝ × ℝ) × (ℝ × ℝ)) := bsceQuadrant ×ˢ bsceQuadrant
  let S2 : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {pq | pq.2 ∈ Ioo 0 pq.1.1 ×ˢ Ioo 0 pq.1.2}
  have hQ_meas : MeasurableSet bsceQuadrant := measurableSet_Ioi.prod measurableSet_Ioi
  have hpre : shearSubEquiv2 ⁻¹' Qpos = S2 := by
    ext ⟨⟨x, y⟩, ⟨x', y'⟩⟩
    simp only [Qpos, S2, bsceQuadrant, mem_preimage, shearSubEquiv2_apply, Prod.fst_sub,
      Prod.snd_sub, mem_prod, mem_Ioi, mem_Ioo, mem_ofPred]
    exact ⟨fun ⟨⟨hx, hy⟩, ⟨hx', hy'⟩⟩ ↦ ⟨⟨hx', by linarith⟩, ⟨hy', by linarith⟩⟩,
      fun ⟨⟨hx'0, hx'⟩, ⟨hy'0, hy'⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨hx'0, hy'0⟩⟩⟩
  have hS2_meas := hpre ▸ (hQ_meas.prod hQ_meas).preimage shearSubEquiv2.measurable
  let Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦ f pq.1 * g pq.2
  have hΦ_prod : Integrable Φ (bsceQuadrantMeasure.prod bsceQuadrantMeasure) := hf.mul_prod hg
  have hprod_eq : bsceQuadrantMeasure.prod bsceQuadrantMeasure =
      (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict Qpos := by
    rw [bsceQuadrantMeasure_eq_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod _ _]
  have hΦ_int : IntegrableOn Φ Qpos := by rwa [IntegrableOn, ← hprod_eq]
  have hΦ_val : (∫ pq in Qpos, Φ pq) =
      (∫ p, f p ∂bsceQuadrantMeasure) * (∫ q, g q ∂bsceQuadrantMeasure) := by
    rw [← hprod_eq, integral_prod _ hΦ_prod]; simp [Φ, integral_mul_const, integral_const_mul]
  let Ψ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := Φ ∘ shearSubEquiv2
  have hΨ_S2 : IntegrableOn Ψ S2 := hpre ▸
    (measurePreserving_shearSubEquiv2.integrableOn_comp_preimage
      shearSubEquiv2.measurableEmbedding).mpr hΦ_int
  have hΨ_val : (∫ pq in S2, Ψ pq) =
      (∫ p, f p ∂bsceQuadrantMeasure) * (∫ q, g q ∂bsceQuadrantMeasure) := by
    rw [← hΦ_val, ← hpre]
    exact measurePreserving_shearSubEquiv2.setIntegral_preimage_emb
      shearSubEquiv2.measurableEmbedding Φ Qpos
  have hInd : Integrable (S2.indicator Ψ) ((volume : Measure (ℝ × ℝ)).prod volume) := by
    rw [← Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), integrable_indicator_iff hS2_meas]; exact hΨ_S2
  have hslice : ∀ p : ℝ × ℝ, (fun q : ℝ × ℝ ↦ S2.indicator Ψ (p, q)) =
      (Ioo 0 p.1 ×ˢ Ioo 0 p.2).indicator (fun q ↦ f (p - q) * g q) := fun p ↦ funext fun q ↦ by
    by_cases hq : q ∈ Ioo 0 p.1 ×ˢ Ioo 0 p.2
    · have hm : (p, q) ∈ S2 := hq; simp [Ψ, Φ, hm, hq]
    · have hm : (p, q) ∉ S2 := hq; rw [indicator_of_notMem hm, indicator_of_notMem hq]
  have hbiv_eq : bivConv f g = fun p ↦ ∫ q, S2.indicator Ψ (p, q) := funext fun p ↦ by
    rw [bivConv, hslice p, integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hbiv_int : Integrable (bivConv f g) bsceQuadrantMeasure := by
    rw [bsceQuadrantMeasure_eq_restrict, hbiv_eq]; exact hInd.integral_prod_left.integrableOn
  have hbiv_val : (∫ p, bivConv f g p ∂bsceQuadrantMeasure) =
      (∫ p, f p ∂bsceQuadrantMeasure) * (∫ q, g q ∂bsceQuadrantMeasure) := by
    conv_lhs => rw [bsceQuadrantMeasure_eq_restrict, ← integral_indicator hQ_meas]
    have hind_eq : bsceQuadrant.indicator (bivConv f g) = bivConv f g := funext fun p ↦ by
      by_cases hp : p ∈ bsceQuadrant
      · exact indicator_of_mem hp _
      · have he : Ioo 0 p.1 ×ˢ Ioo 0 p.2 = ∅ := prod_eq_empty_iff.mpr <|
          if h1 : 0 < p.1 then Or.inr (Ioo_eq_empty fun h2 ↦ hp ⟨h1, h2⟩)
          else Or.inl (Ioo_eq_empty h1)
        simp [indicator_of_notMem hp, bivConv, he]
    rw [hind_eq, hbiv_eq, ← integral_prod _ hInd, ← Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ),
      integral_indicator hS2_meas, hΨ_val]
  rw [bsceQuadrantMeasure_eq_restrict]; refine ⟨hbiv_int, hbiv_val, ae_restrict_of_ae ?_⟩
  filter_upwards [hInd.prod_right_ae] with p hp
  rwa [hslice p, integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)] at hp
private lemma gain_const_eq (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateGainOp (bivariateConstKernel 1) (curry f) p.1 p.2 = (1 / 2) * bivConv f f p := by
  simp only [bivariateGainOp_apply, bivariateConstKernel_apply, curry_apply, one_mul]; rfl
private lemma loss_const_eq (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bivariateLossOp (bivariateConstKernel 1) (curry f) p.1 p.2 =
      f p * ∫ q, f q ∂bsceQuadrantMeasure := by
  simp only [bivariateLossOp_apply, bivariateConstKernel_apply, curry_apply, one_mul, Prod.mk.eta,
    bsceQuadrantMeasure_eq_restrict, bsceQuadrant]
/-- Integrability of constant-kernel ($K \equiv 1$) bivariate coagulation on $(0, \infty)^2$. -/
theorem integrable_bivariateCoagOp_constKernel_one {f : ℝ × ℝ → ℝ}
    (hf : Integrable f bsceQuadrantMeasure) :
    Integrable (fun p ↦ bivariateCoagOp (bivariateConstKernel 1) (Function.curry f) p.1 p.2)
      bsceQuadrantMeasure := by
  simp_rw [bivariateCoagOp_apply, gain_const_eq, loss_const_eq]
  exact ((bivConv_props hf hf).1.const_mul _).sub (hf.mul_const _)
/-- Zeroth-moment decay $\int_{(0, \infty)^2} Q(1, f) = -\frac{1}{2}(\int_{(0, \infty)^2} f)^2$. -/
theorem integral_bivariateCoagOp_constKernel_one {f : ℝ × ℝ → ℝ}
    (hf : Integrable f bsceQuadrantMeasure) :
    (∫ p, bivariateCoagOp (bivariateConstKernel 1) (Function.curry f) p.1 p.2
        ∂bsceQuadrantMeasure) = -(1 / 2) * (∫ p, f p ∂bsceQuadrantMeasure) ^ 2 := by
  obtain ⟨hbiv_int, hbiv_val, _⟩ := bivConv_props hf hf
  simp_rw [bivariateCoagOp_apply, gain_const_eq, loss_const_eq]
  rw [integral_sub (hbiv_int.const_mul _) (hf.mul_const _), integral_const_mul, hbiv_val,
    integral_mul_const]; ring
/-- Quadratic $L^1((0, \infty)^2)$ difference estimate for constant-kernel bivariate coagulation. -/
theorem integral_abs_bivariateCoagOp_constKernel_one_sub_le {f g : ℝ × ℝ → ℝ}
    (hf : Integrable f bsceQuadrantMeasure) (hg : Integrable g bsceQuadrantMeasure) :
    (∫ p, |bivariateCoagOp (bivariateConstKernel 1) (Function.curry f) p.1 p.2 -
          bivariateCoagOp (bivariateConstKernel 1) (Function.curry g) p.1 p.2|
        ∂bsceQuadrantMeasure) ≤
      (3 / 2) * ((∫ p, |f p| ∂bsceQuadrantMeasure) + (∫ p, |g p| ∂bsceQuadrantMeasure)) *
        ∫ p, |f p - g p| ∂bsceQuadrantMeasure := by
  let cOp (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := bivariateCoagOp (bivariateConstKernel 1) (curry h) p.1 p.2
  let gOp (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := bivariateGainOp (bivariateConstKernel 1) (curry h) p.1 p.2
  let lOp (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := bivariateLossOp (bivariateConstKernel 1) (curry h) p.1 p.2
  have hf_abs : Integrable (fun p ↦ |f p|) bsceQuadrantMeasure := hf.norm
  have hg_abs : Integrable (fun p ↦ |g p|) bsceQuadrantMeasure := hg.norm
  have hfg_abs : Integrable (fun p ↦ |f p - g p|) bsceQuadrantMeasure := (hf.sub hg).norm
  obtain ⟨_, _, hff_ae⟩ := bivConv_props hf hf; obtain ⟨_, _, hgg_ae⟩ := bivConv_props hg hg
  obtain ⟨hc1_int, hc1_val, hc1_ae⟩ := bivConv_props hfg_abs hf_abs
  obtain ⟨hc2_int, hc2_val, hc2_ae⟩ := bivConv_props hg_abs hfg_abs
  let Mf : ℝ := ∫ q, f q ∂bsceQuadrantMeasure; let Mg : ℝ := ∫ q, g q ∂bsceQuadrantMeasure
  have hMf : |Mf| ≤ ∫ q, |f q| ∂bsceQuadrantMeasure := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  have hMfg : |Mf - Mg| ≤ ∫ q, |f q - g q| ∂bsceQuadrantMeasure := by
    simpa only [Real.norm_eq_abs, Mf, Mg, ← integral_sub hf hg] using
      norm_integral_le_integral_norm (fun q ↦ f q - g q)
  let dom₁ : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * (bivConv (fun r ↦ |f r - g r|) (fun r ↦ |f r|) p +
    bivConv (fun r ↦ |g r|) (fun r ↦ |f r - g r|) p)
  let dom₂ : ℝ × ℝ → ℝ := fun p ↦ |f p - g p| * (∫ q, |f q| ∂bsceQuadrantMeasure) +
    |g p| * (∫ q, |f q - g q| ∂bsceQuadrantMeasure)
  have hd1_int : Integrable dom₁ bsceQuadrantMeasure := (hc1_int.add hc2_int).const_mul (1 / 2)
  have hd2_int : Integrable dom₂ bsceQuadrantMeasure :=
    (hfg_abs.mul_const _).add (hg_abs.mul_const _)
  have hdiff_int : Integrable (fun p ↦ |cOp f p - cOp g p|) bsceQuadrantMeasure :=
    ((integrable_bivariateCoagOp_constKernel_one hf).sub
      (integrable_bivariateCoagOp_constKernel_one hg)).norm
  have hae_le : (fun p ↦ |cOp f p - cOp g p|) ≤ᵐ[bsceQuadrantMeasure] fun p ↦ dom₁ p + dom₂ p := by
    filter_upwards [hff_ae, hgg_ae, hc1_ae, hc2_ae] with p hff hgg hc1 hc2
    have hg_le : |gOp f p - gOp g p| ≤ dom₁ p := by
      dsimp only [gOp, dom₁]; rw [gain_const_eq, gain_const_eq, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [bivConv, bivConv, ← integral_sub hff hgg, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [bivConv, bivConv, ← integral_add hc1 hc2]
      refine integral_mono (hff.sub hgg).norm (hc1.add hc2) fun q ↦ ?_
      dsimp only [Real.norm_eq_abs]; rw [show f (p - q) * f q - g (p - q) * g q =
        (f (p - q) - g (p - q)) * f q + g (p - q) * (f q - g q) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have hl_le : |lOp f p - lOp g p| ≤ dom₂ p := by
      dsimp only [lOp]; rw [loss_const_eq, loss_const_eq]; change |f p * Mf - g p * Mg| ≤ dom₂ p
      rw [show f p * Mf - g p * Mg = (f p - g p) * Mf + g p * (Mf - Mg) by ring]
      exact ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])).trans
        (add_le_add (mul_le_mul_of_nonneg_left hMf (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hMfg (abs_nonneg _)))
    rw [show cOp f p - cOp g p = (gOp f p - gOp g p) - (lOp f p - lOp g p) by
      simp only [cOp, gOp, lOp, bivariateCoagOp_apply]; ring]
    exact (abs_sub _ _).trans (add_le_add hg_le hl_le)
  refine (integral_mono_ae hdiff_int (Integrable.add hd1_int hd2_int) hae_le).trans_eq ?_
  change (∫ p, dom₁ p + dom₂ p ∂bsceQuadrantMeasure) = _; rw [integral_add hd1_int hd2_int]
  dsimp only [dom₁, dom₂]; rw [integral_const_mul, integral_add hc1_int hc2_int, hc1_val, hc2_val,
    integral_add (hfg_abs.mul_const _) (hg_abs.mul_const _), integral_mul_const,
    integral_mul_const]; ring
/-- Constant-kernel ($K \equiv 1$) bivariate coagulation operator lifted to $L^1((0, \infty)^2)$. -/
def bsceLpOp (f : Lp ℝ 1 bsceQuadrantMeasure) : Lp ℝ 1 bsceQuadrantMeasure :=
  (integrable_bivariateCoagOp_constKernel_one (L1.integrable_coeFn f)).toL1
    (fun p ↦ bivariateCoagOp (bivariateConstKernel 1) (Function.curry f) p.1 p.2)
/-- Action of `bsceLpOp` on an $L^1$ equivalence class `MemLp.toLp f`. -/
theorem bsceLpOp_toLp {f : ℝ × ℝ → ℝ} (hf : MemLp f 1 bsceQuadrantMeasure) :
    bsceLpOp (hf.toLp f) =
      MemLp.toLp (fun p ↦ bivariateCoagOp (bivariateConstKernel 1) (Function.curry f) p.1 p.2)
        (memLp_one_iff_integrable.mpr
          (integrable_bivariateCoagOp_constKernel_one (memLp_one_iff_integrable.mp hf))) := by
  have hf_int : Integrable f bsceQuadrantMeasure := memLp_one_iff_integrable.mp hf
  have hzero : (∫ p, |(hf.toLp f : ℝ × ℝ → ℝ) p - f p| ∂bsceQuadrantMeasure) = 0 := by
    refine integral_eq_zero_of_ae ?_; filter_upwards [hf.coeFn_toLp] with p hp; simp [hp]
  have hbd := integral_abs_bivariateCoagOp_constKernel_one_sub_le
    (L1.integrable_coeFn (hf.toLp f)) hf_int
  rw [hzero, mul_zero] at hbd; rw [bsceLpOp]
  change _ = (integrable_bivariateCoagOp_constKernel_one hf_int).toL1 _
  rw [← sub_eq_zero, ← norm_le_zero_iff, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using hbd
/-- `bsceLpOp` maps the zero $L^1$ density to zero. -/
@[simp, grind =] theorem bsceLpOp_zero : bsceLpOp 0 = 0 := by
  have hz_mem : MemLp (0 : ℝ × ℝ → ℝ) 1 bsceQuadrantMeasure :=
    memLp_one_iff_integrable.mpr (integrable_zero _ _ _)
  have hcz : (fun p : ℝ × ℝ ↦
      bivariateCoagOp (bivariateConstKernel 1) (curry (0 : ℝ × ℝ → ℝ)) p.1 p.2) = 0 :=
    funext fun p ↦ by simp [bivariateCoagOp_apply, bivariateGainOp_apply, bivariateLossOp_apply]
  rw [show (0 : Lp ℝ 1 bsceQuadrantMeasure) = hz_mem.toLp 0 by simp, bsceLpOp_toLp]; simp_rw [hcz]
/-- Quadratic $L^1$-norm Lipschitz bound on `bsceLpOp`. -/
theorem norm_bsceLpOp_sub_le (f g : Lp ℝ 1 bsceQuadrantMeasure) :
    ‖bsceLpOp f - bsceLpOp g‖ ≤ (3 / 2) * (‖f‖ + ‖g‖) * ‖f - g‖ := by
  rw [bsceLpOp, bsceLpOp, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  have hbd := integral_abs_bivariateCoagOp_constKernel_one_sub_le
    (L1.integrable_coeFn f) (L1.integrable_coeFn g)
  have hnfg : ‖f - g‖ = ∫ p, |f p - g p| ∂bsceQuadrantMeasure := by
    rw [L1.norm_eq_integral_norm]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g] with p hp; rw [Real.norm_eq_abs, hp, Pi.sub_apply]
  rw [L1.norm_eq_integral_norm f, L1.norm_eq_integral_norm g, hnfg]
  simpa only [Real.norm_eq_abs] using hbd
/-- Quadratic $L^1$-norm bound $\|Q(f)\|_{L^1} \le \frac{3}{2}\|f\|_{L^1}^2$ on `bsceLpOp`. -/
theorem norm_bsceLpOp_le (f : Lp ℝ 1 bsceQuadrantMeasure) : ‖bsceLpOp f‖ ≤ (3 / 2) * ‖f‖ ^ 2 := by
  simpa [bsceLpOp_zero, sq, mul_assoc] using norm_bsceLpOp_sub_le f 0
/-- Continuity of `bsceLpOp` on $L^1((0, \infty)^2)$. -/
theorem continuous_bsceLpOp : Continuous bsceLpOp := by
  rw [continuous_iff_continuousAt]; intro g; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Continuous (fun f : Lp ℝ 1 bsceQuadrantMeasure ↦ (3 / 2) * (‖f‖ + ‖g‖) * ‖f - g‖) :=
    by fun_prop
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun f ↦ norm_bsceLpOp_sub_le f g)
    (by simpa using hcont.tendsto g)
private lemma integralCLM_eq_integral (f : Lp ℝ 1 bsceQuadrantMeasure) :
    L1.integralCLM f = ∫ p, f p ∂bsceQuadrantMeasure := by
  rw [← L1.integral_eq, L1.integral_eq_integral]
private lemma abs_integralCLM_le_norm (f : Lp ℝ 1 bsceQuadrantMeasure) :
    |L1.integralCLM f| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs, ← L1.integral_eq]; exact L1.norm_integral_le f
/-- Zeroth-moment identity $\mathcal{I}(Q(f)) = -\frac{1}{2}\mathcal{I}(f)^2$ for `bsceLpOp`. -/
theorem integral_bsceLpOp (f : Lp ℝ 1 bsceQuadrantMeasure) :
    L1.integralCLM (bsceLpOp f) = -(1 / 2) * (L1.integralCLM f) ^ 2 := by
  rw [integralCLM_eq_integral, integralCLM_eq_integral, bsceLpOp,
    integral_congr_ae (Integrable.coeFn_toL1 _)]
  exact integral_bivariateCoagOp_constKernel_one (L1.integrable_coeFn f)
/-- Time-pointwise lift of `bsceLpOp` to `BSCEBanach t₀`. -/
def bsceBanachOp {t₀ : ℝ} (u : BSCEBanach t₀) : BSCEBanach t₀ :=
  ⟨fun t ↦ bsceLpOp (u t), continuous_bsceLpOp.comp u.continuous⟩
/-- Pointwise evaluation of `bsceBanachOp`. -/
@[simp, grind =] lemma bsceBanachOp_apply {t₀ : ℝ} (u : BSCEBanach t₀) (t) :
    bsceBanachOp u t = bsceLpOp (u t) := rfl
/-- `bsceBanachOp` maps the zero trajectory to zero. -/
@[simp, grind =] theorem bsceBanachOp_zero {t₀ : ℝ} : bsceBanachOp (0 : BSCEBanach t₀) = 0 :=
  ContinuousMap.ext fun _ ↦ bsceLpOp_zero
/-- Supremum-norm quadratic bound $\|\mathcal{Q}(u)\| \le \frac{3}{2}\|u\|^2$ on `bsceBanachOp`. -/
theorem norm_bsceBanachOp_le {t₀ : ℝ} (u : BSCEBanach t₀) : ‖bsceBanachOp u‖ ≤ (3 / 2) * ‖u‖ ^ 2 :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ (norm_bsceLpOp_le (u t)).trans <|
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm u t) 2) (by positivity)
/-- Supremum-norm quadratic Lipschitz bound on `bsceBanachOp`. -/
theorem norm_bsceBanachOp_sub_le {t₀ : ℝ} (u w : BSCEBanach t₀) :
    ‖bsceBanachOp u - bsceBanachOp w‖ ≤ (3 / 2) * (‖u‖ + ‖w‖) * ‖u - w‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ (norm_bsceLpOp_sub_le (u t) (w t)).trans <|
    mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add (ContinuousMap.norm_coe_le_norm u t) (ContinuousMap.norm_coe_le_norm w t))
      (by positivity)) (ContinuousMap.norm_coe_le_norm (u - w) t) (norm_nonneg _) (by positivity)

/-! ### 3. Elzaki--Volterra Operator, Contraction on Closed Balls, and AHPETM Convergence -/

/-- Clamped extension $\tilde{w}(s) = w(\mathrm{proj}_{[0, t_0]}(s))$ of `w : BSCEBanach t₀`. -/
def bsceExtend {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : BSCEBanach t₀) : ℝ → Lp ℝ 1 bsceQuadrantMeasure :=
  fun s ↦ w (projIcc 0 t₀ ht₀ s)
/-- Continuity of `bsceExtend ht₀ w` on $\mathbb{R}$. -/
theorem continuous_bsceExtend {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : BSCEBanach t₀) :
    Continuous (bsceExtend ht₀ w) := w.continuous.comp continuous_projIcc
private lemma norm_bsceExtend_le {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : BSCEBanach t₀) (s : ℝ) :
    ‖bsceExtend ht₀ w s‖ ≤ ‖w‖ := ContinuousMap.norm_coe_le_norm w (projIcc 0 t₀ ht₀ s)
/-- Elzaki multiplier identity $\mathcal{E}[V \tilde{w}](v) = v \cdot \mathcal{E}[\tilde{w}](v)$
when $v > 0$. -/
theorem elzakiTransform_volterraIntegral_bsceExtend {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : BSCEBanach t₀)
    {v : ℝ} (hv : 0 < v) :
    ElzakiTransform.elzakiTransform (ElzakiTransform.volterraIntegral (bsceExtend ht₀ w)) v =
      v • ElzakiTransform.elzakiTransform (bsceExtend ht₀ w) v := by
  refine ElzakiTransform.elzakiTransform_volterraIntegral_of_integrableOn hv <|
    ElzakiTransform.integrableOn_elzakiIntegrand_of_exp_bound (M := ‖w‖) (k := v + 1)
      (continuous_bsceExtend ht₀ w).aestronglyMeasurable hv (by linarith) fun s hs ↦ ?_
  exact (norm_bsceExtend_le ht₀ w s).trans
    (by simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (norm_nonneg w))
/-- Continuity on $[0, t_0]$ of the Volterra integral of `bsceExtend ht₀ w`. -/
theorem continuous_volterraIntegral_bsceExtend {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : BSCEBanach t₀) :
    Continuous (fun t : Icc (0 : ℝ) t₀ ↦
      ElzakiTransform.volterraIntegral (bsceExtend ht₀ w) t.1) :=
  continuousOn_iff_continuous_domRestrict.mp
    (intervalIntegral.continuousOn_primitive (continuous_bsceExtend ht₀ w).integrableOn_Icc)
/-- Additive causal Volterra operator $J : \text{BSCEBanach } t_0 \to_+ \text{BSCEBanach } t_0$. -/
def bsceVolterra {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : BSCEBanach t₀ →+ BSCEBanach t₀ where
  toFun w := ⟨fun t ↦ ElzakiTransform.volterraIntegral (bsceExtend ht₀ w) t.1,
    continuous_volterraIntegral_bsceExtend ht₀ w⟩
  map_zero' := ContinuousMap.ext fun t ↦ ElzakiTransform.volterraIntegral_zero t.1
  map_add' w₁ w₂ := ContinuousMap.ext fun _ ↦ ElzakiTransform.volterraIntegral_add
    (((continuous_bsceExtend ht₀ w₁).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (((continuous_bsceExtend ht₀ w₂).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
/-- Pointwise evaluation of `bsceVolterra`. -/
@[simp, grind =] lemma bsceVolterra_apply {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : BSCEBanach t₀) (t) :
    bsceVolterra ht₀ w t = ElzakiTransform.volterraIntegral (bsceExtend ht₀ w) t.1 := rfl
/-- Operator-norm bound $\|J(w)\| \le t_0 \|w\|$ for `bsceVolterra` on $[0, t_0]$. -/
theorem norm_bsceVolterra_le {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : BSCEBanach t₀) :
    ‖bsceVolterra ht₀ w‖ ≤ t₀ * ‖w‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg ht₀ (norm_nonneg w))).mpr fun t ↦
    (ElzakiTransform.norm_volterraIntegral_le t.2.1 fun s _ ↦ norm_bsceExtend_le ht₀ w s).trans
      ((mul_le_mul_of_nonneg_left t.2.2 (norm_nonneg w)).trans_eq (mul_comm _ _))
/-- Action of `bsceVolterra` on a time-constant trajectory: $(J z)(t) = t \cdot z$. -/
theorem bsceVolterra_bsceConst {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Lp ℝ 1 bsceQuadrantMeasure)
    (t : Icc (0 : ℝ) t₀) : bsceVolterra ht₀ (bsceConst t₀ z) t = t.1 • z := by
  simp [bsceVolterra_apply, bsceExtend, ElzakiTransform.volterraIntegral_apply,
    Real.volume_real_Ioc_of_le t.2.1]
/-- Nonlinear Elzaki--Picard fixed-point operator $\tilde{Q}[u] = u_0 + J(\mathcal{Q}[u])$. -/
def bsceTildeQ {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 bsceQuadrantMeasure)
    (u : BSCEBanach t₀) : BSCEBanach t₀ := bsceConst t₀ u₀ + bsceVolterra ht₀ (bsceBanachOp u)
/-- Unfolding of `bsceTildeQ`. -/
@[simp, grind =] lemma bsceTildeQ_apply {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀) (u : BSCEBanach t₀) :
    bsceTildeQ ht₀ u₀ u = bsceConst t₀ u₀ + bsceVolterra ht₀ (bsceBanachOp u) := rfl
/-- Banach-space AHPETM series components $v_n \in \text{BSCEBanach } t_0$. -/
def bsceBanachTerm {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 bsceQuadrantMeasure) :
    ℕ → BSCEBanach t₀ := banachAhpetmTerm (bsceConst t₀ u₀) bsceBanachOp (bsceVolterra ht₀)
/-- Explicit evaluation of the first AHPETM component: $v_1(t) = t \cdot Q(u_0)$. -/
theorem bsceBanachTerm_one_apply {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 bsceQuadrantMeasure)
    (t : Icc (0 : ℝ) t₀) : bsceBanachTerm ht₀ u₀ 1 t = t.1 • bsceLpOp u₀ := by
  rw [bsceBanachTerm, banachAhpetmTerm_one,
    show bsceBanachOp (bsceConst t₀ u₀) = bsceConst t₀ (bsceLpOp u₀) from
      ContinuousMap.ext fun _ ↦ rfl, bsceVolterra_bsceConst]
/-- Exact norm of the first AHPETM component: $\|v_1\| = t_0 \|Q(u_0)\|_{L^1}$. -/
theorem norm_bsceBanachTerm_one {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 bsceQuadrantMeasure) :
    ‖bsceBanachTerm ht₀ u₀ 1‖ = t₀ * ‖bsceLpOp u₀‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (mul_nonneg ht₀ (norm_nonneg _))).mpr fun t ↦ ?_) ?_
  · rw [bsceBanachTerm_one_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
  · let t_end : Icc (0 : ℝ) t₀ := ⟨t₀, ⟨ht₀, le_rfl⟩⟩
    exact (by rw [bsceBanachTerm_one_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀] :
      ‖bsceBanachTerm ht₀ u₀ 1 t_end‖ = t₀ * ‖bsceLpOp u₀‖) ▸
        ContinuousMap.norm_coe_le_norm _ t_end
/-- $n$-term Banach-space AHPETM truncated series solution $\Psi_n^{\mathrm{BSCE}}$. -/
def bsceBanachTrunc {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 bsceQuadrantMeasure) :
    ℕ → BSCEBanach t₀ := banachAhpetmTrunc (bsceConst t₀ u₀) bsceBanachOp (bsceVolterra ht₀)
/-- Zeroth Banach-space AHPETM truncation: $\Psi_0^{\mathrm{BSCE}} = u_0$. -/
@[simp, grind =] theorem bsceBanachTrunc_zero {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (u₀ : Lp ℝ 1 bsceQuadrantMeasure) : bsceBanachTrunc ht₀ u₀ 0 = bsceConst t₀ u₀ :=
  banachAhpetmTrunc_zero (bsceConst t₀ u₀) bsceBanachOp (bsceVolterra ht₀)
/-- Picard recurrence $\Psi_{n+1}^{\mathrm{BSCE}} = \tilde{Q}[\Psi_n^{\mathrm{BSCE}}]$. -/
theorem bsceBanachTrunc_succ {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 bsceQuadrantMeasure) (n : ℕ) :
    bsceBanachTrunc ht₀ u₀ (n + 1) = bsceTildeQ ht₀ u₀ (bsceBanachTrunc ht₀ u₀ n) :=
  banachAhpetmTrunc_succ (bsceConst t₀ u₀) bsceBanachOp (bsceVolterra ht₀) n
/-- Closed ball $\{u \in \text{BSCEBanach } t_0 : \|u\| \le R\}$ centered at the origin. -/
def bsceClosedBall (t₀ R : ℝ) : Set (BSCEBanach t₀) := Metric.closedBall (0 : BSCEBanach t₀) R
/-- Norm characterization of membership in `bsceClosedBall`. -/
@[simp, grind =] lemma mem_bsceClosedBall_iff {t₀ R : ℝ} {u : BSCEBanach t₀} :
    u ∈ bsceClosedBall t₀ R ↔ ‖u‖ ≤ R := mem_closedBall_zero_iff
/-- Self-mapping and $\Delta$-contraction of $\tilde{Q}$ on $D = \{u : \|u\| \le 2 L\}$
($L = \|u_0\|_{L^1}(T + 1)$) whenever $\Delta = 6 t_0 L < 1$. -/
theorem bsce_tildeQ_contractive_on_ball {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T)
    (u₀ : Lp ℝ 1 bsceQuadrantMeasure) (hΔ : 6 * t₀ * (‖u₀‖ * (T + 1)) < 1) :
    let L := ‖u₀‖ * (T + 1); let Δ := 6 * t₀ * L; let D := bsceClosedBall t₀ (2 * L)
    MapsTo (bsceTildeQ ht₀ u₀) D D ∧
      ∀ u ∈ D, ∀ w ∈ D, ‖bsceTildeQ ht₀ u₀ u - bsceTildeQ ht₀ u₀ w‖ ≤ Δ * ‖u - w‖ := by
  intro L Δ D; have hL_nn : 0 ≤ L := mul_nonneg (norm_nonneg u₀) (by linarith)
  have hu₀_le_L : ‖u₀‖ ≤ L := by
    simpa using mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ T + 1) (norm_nonneg u₀)
  refine ⟨fun u hu ↦ ?_, fun u hu w hw ↦ ?_⟩
  · rw [mem_bsceClosedBall_iff] at hu; rw [mem_bsceClosedBall_iff, bsceTildeQ_apply]
    have h1 : ‖bsceConst t₀ u₀ + bsceVolterra ht₀ (bsceBanachOp u)‖ ≤
        L + t₀ * ((3 / 2) * (2 * L) ^ 2) :=
      ((norm_add_le _ _).trans (add_le_add (norm_bsceConst_le t₀ u₀)
        (norm_bsceVolterra_le ht₀ _))).trans (add_le_add hu₀_le_L (mul_le_mul_of_nonneg_left
          ((norm_bsceBanachOp_le u).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg u) hu 2) (by positivity))) ht₀))
    rw [show L + t₀ * ((3 / 2) * (2 * L) ^ 2) = L + Δ * L by dsimp [Δ]; ring] at h1
    nlinarith [hΔ.le]
  · rw [mem_bsceClosedBall_iff] at hu hw
    rw [show bsceTildeQ ht₀ u₀ u - bsceTildeQ ht₀ u₀ w =
      bsceVolterra ht₀ (bsceBanachOp u - bsceBanachOp w) by
        simp only [bsceTildeQ_apply, add_sub_add_left_eq_sub, ← map_sub]]
    refine ((norm_bsceVolterra_le ht₀ _).trans
      (mul_le_mul_of_nonneg_left (norm_bsceBanachOp_sub_le u w) ht₀)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hu hw) (by positivity)) (norm_nonneg _)) ht₀).trans_eq
      (by dsimp [Δ]; ring)
/-- Convergence, unique fixed-point characterization in $D = \{u : \|u\| \le 2 L\}$, and geometric
a priori error bound $\|u - \Psi_n^{\mathrm{BSCE}}\| \le \frac{\Delta^n}{1 - \Delta}\|v_1\|$. -/
theorem bsce_ahpetm_convergence {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T)
    (u₀ : Lp ℝ 1 bsceQuadrantMeasure) (hΔ : 6 * t₀ * (‖u₀‖ * (T + 1)) < 1) :
    let L := ‖u₀‖ * (T + 1); let Δ := 6 * t₀ * L; let D := bsceClosedBall t₀ (2 * L)
    (∀ n : ℕ, bsceBanachTrunc ht₀ u₀ n ∈ D) ∧
      ∃ u ∈ D, bsceTildeQ ht₀ u₀ u = u ∧ (∀ w ∈ D, bsceTildeQ ht₀ u₀ w = w → w = u) ∧
        Tendsto (bsceBanachTrunc ht₀ u₀) atTop (𝓝 u) ∧
        ∀ n : ℕ, ‖u - bsceBanachTrunc ht₀ u₀ n‖ ≤ Δ ^ n / (1 - Δ) * ‖bsceBanachTerm ht₀ u₀ 1‖ := by
  intro L Δ D; have hL_nn : 0 ≤ L := mul_nonneg (norm_nonneg u₀) (by linarith)
  have hu₀_mem : bsceConst t₀ u₀ ∈ D := by
    rw [mem_bsceClosedBall_iff]; have h1 : ‖bsceConst t₀ u₀‖ ≤ L := (norm_bsceConst_le t₀ u₀).trans
      (by simpa using mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ T + 1) (norm_nonneg u₀))
    linarith
  obtain ⟨hMaps, hLip⟩ := bsce_tildeQ_contractive_on_ball ht₀ hT u₀ hΔ
  exact banachAhpetm_convergence_on_closed Metric.isClosed_closedBall hu₀_mem hMaps
    (by positivity) hΔ hLip

/-- Any fixed point $u = \tilde{Q}[u]$ satisfies the initial condition $u(0) = u_0$ and solves
the constant-kernel bivariate Smoluchowski ODE
$\frac{\mathrm{d}}{\mathrm{d}t}\tilde{u}(t) = Q(1, u(t))$ on $(0, t_0)$. -/
theorem hasDerivAt_bsceExtend_of_fixedPoint {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {u₀ : Lp ℝ 1 bsceQuadrantMeasure} {u : BSCEBanach t₀} (hfix : bsceTildeQ ht₀ u₀ u = u) :
    u ⟨0, left_mem_Icc.mpr ht₀⟩ = u₀ ∧
      ∀ (t : ℝ) (ht : t ∈ Ioo 0 t₀),
        HasDerivAt (bsceExtend ht₀ u) (bsceLpOp (u ⟨t, ⟨ht.1.le, ht.2.le⟩⟩)) t := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · exact Eq.symm (by
      simpa [bsceTildeQ_apply, bsceVolterra_apply,
        ElzakiTransform.volterraIntegral_eq_intervalIntegral _ le_rfl] using
        DFunLike.congr_fun hfix ⟨0, left_mem_Icc.mpr ht₀⟩)
  · have hf := continuous_bsceExtend ht₀ (bsceBanachOp u)
    have hderiv := (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_add u₀
    have hval : bsceExtend ht₀ (bsceBanachOp u) t = bsceLpOp (u ⟨t, ⟨ht.1.le, ht.2.le⟩⟩) := by
      dsimp only [bsceExtend]; rw [projIcc_of_mem ht₀ ⟨ht.1.le, ht.2.le⟩, bsceBanachOp_apply]
    rw [← hval]
    refine hderiv.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ?_)
    have hs_mem : s ∈ Icc (0 : ℝ) t₀ := ⟨hs.1.le, hs.2.le⟩
    dsimp only [bsceExtend]
    rw [projIcc_of_mem ht₀ hs_mem, ← DFunLike.congr_fun hfix ⟨s, hs_mem⟩, bsceTildeQ_apply,
      ContinuousMap.add_apply, bsceConst_apply, bsceVolterra_apply,
      ElzakiTransform.volterraIntegral_eq_intervalIntegral _ hs.1.le]
    rfl

/-! ### 4. Intended-Domain Instantiation and Compiling Counterexamples -/

/-- Pointwise bivariate exponential profile $(x, y) \mapsto \mathrm{e}^{-x}\mathrm{e}^{-y}$. -/
def bsceExpFun (p : ℝ × ℝ) : ℝ := Real.exp (-p.1) * Real.exp (-p.2)
private lemma integrableOn_exp_neg_Ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) := by
  simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 one_pos
/-- Integrability of `bsceExpFun` on $(0, \infty)^2$. -/
theorem integrable_bsceExpFun : Integrable bsceExpFun bsceQuadrantMeasure := by
  rw [bsceQuadrantMeasure, bsceQuadrant, ← Measure.prod_restrict]
  exact integrableOn_exp_neg_Ioi.mul_prod integrableOn_exp_neg_Ioi
private lemma integral_bsceExpFun : (∫ p, bsceExpFun p ∂bsceQuadrantMeasure) = 1 := by
  have he_val : (∫ x : ℝ in Ioi 0, Real.exp (-x)) = 1 := by
    simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 one_pos
  dsimp only [bsceExpFun]; rw [bsceQuadrantMeasure, bsceQuadrant, ← Measure.prod_restrict,
    integral_prod _ (integrableOn_exp_neg_Ioi.mul_prod integrableOn_exp_neg_Ioi)]
  simp [integral_const_mul, he_val]
/-- Positive bivariate exponential initial density $u_0(x, y) = \mathrm{e}^{-x}\mathrm{e}^{-y}$. -/
def bsceExpInit : Lp ℝ 1 bsceQuadrantMeasure := integrable_bsceExpFun.toL1 bsceExpFun
/-- Unit $L^1((0, \infty)^2)$ norm of `bsceExpInit`: $\|u_0\|_{L^1} = 1$. -/
@[simp, grind =] theorem norm_bsceExpInit : ‖bsceExpInit‖ = 1 := by
  rw [bsceExpInit, L1.norm_of_fun_eq_integral_norm, show (fun p : ℝ × ℝ ↦ ‖bsceExpFun p‖) =
    bsceExpFun from funext fun p ↦ by
      dsimp only [bsceExpFun]
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))],
    integral_bsceExpFun]
/-- Unit total mass (zeroth moment) of `bsceExpInit`: $\mathcal{I}(u_0) = 1$. -/
@[simp, grind =] theorem integral_bsceExpInit : MeasureTheory.L1.integralCLM bsceExpInit = 1 := by
  rw [integralCLM_eq_integral, bsceExpInit, integral_congr_ae integrable_bsceExpFun.coeFn_toL1,
    integral_bsceExpFun]
/-- Joint instantiation of `bsce_ahpetm_convergence` on `bsceExpInit` ($t_0 = 1/20, T = 1$). -/
theorem bsce_ahpetm_convergence_expInit :
    let ht₀ : (0 : ℝ) ≤ 1 / 20 := (by norm_num); let D := bsceClosedBall (1 / 20) 4
    ∃ u ∈ D, bsceTildeQ ht₀ bsceExpInit u = u ∧
      (∀ w ∈ D, bsceTildeQ ht₀ bsceExpInit w = w → w = u) ∧
      Tendsto (bsceBanachTrunc ht₀ bsceExpInit) atTop (𝓝 u) ∧
      ∀ n : ℕ, ‖u - bsceBanachTrunc ht₀ bsceExpInit n‖ ≤
        (3 / 5 : ℝ) ^ n / (2 / 5) * ‖bsceBanachTerm ht₀ bsceExpInit 1‖ := by
  intro ht₀ D
  have hΔ : 6 * (1 / 20 : ℝ) * (‖bsceExpInit‖ * (1 + 1)) < 1 := by norm_num [norm_bsceExpInit]
  obtain ⟨_, u, huD, hfix, huniq, htend, herr⟩ := bsce_ahpetm_convergence ht₀ zero_le_one _ hΔ
  have hball : bsceClosedBall (1 / 20) (2 * (‖bsceExpInit‖ * (1 + 1))) = D := by
    dsimp [D]; norm_num [norm_bsceExpInit]
  rw [hball] at huD huniq; refine ⟨u, huD, hfix, huniq, htend, fun n ↦ ?_⟩
  have hn := herr n; norm_num [norm_bsceExpInit] at hn ⊢; exact hn
/-- Failure of global contraction on `BSCEBanach t₀` for every $t_0 > 0$ and $u_0$. -/
theorem bsce_tildeQ_not_globally_contractive {t₀ : ℝ} (ht₀ : 0 < t₀)
    (u₀ : Lp ℝ 1 bsceQuadrantMeasure) :
    ¬∃ δ < (1 : ℝ), ∀ u w : BSCEBanach t₀,
      ‖bsceTildeQ ht₀.le u₀ u - bsceTildeQ ht₀.le u₀ w‖ ≤ δ * ‖u - w‖ := by
  rintro ⟨δ, hδ, hlip⟩; let α : ℝ := 2 / t₀ + 2; have hα_pos : 0 < α := by positivity
  let u := bsceConst t₀ (α • bsceExpInit); let t_end : Icc (0 : ℝ) t₀ := ⟨t₀, ⟨ht₀.le, le_rfl⟩⟩
  have hnorm_u : ‖u - 0‖ = α := by
    rw [sub_zero, norm_bsceConst ht₀.le, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos,
      norm_bsceExpInit, mul_one]
  have hdiff : bsceTildeQ ht₀.le u₀ u - bsceTildeQ ht₀.le u₀ 0 =
      bsceVolterra ht₀.le (bsceConst t₀ (bsceLpOp (α • bsceExpInit))) := by
    rw [bsceTildeQ_apply, bsceTildeQ_apply, show bsceBanachOp u =
      bsceConst t₀ (bsceLpOp (α • bsceExpInit)) from ContinuousMap.ext fun _ ↦ rfl,
      bsceBanachOp_zero, map_zero, add_zero, add_sub_cancel_left]
  have hmom : L1.integralCLM ((bsceTildeQ ht₀.le u₀ u - bsceTildeQ ht₀.le u₀ 0) t_end) =
      -(1 / 2) * t₀ * α ^ 2 := by
    rw [hdiff, bsceVolterra_bsceConst, map_smul, integral_bsceLpOp, map_smul,
      integral_bsceExpInit, smul_eq_mul, smul_eq_mul, mul_one]; ring
  have hlow : (1 / 2) * t₀ * α ^ 2 ≤ ‖bsceTildeQ ht₀.le u₀ u - bsceTildeQ ht₀.le u₀ 0‖ :=
    (by rw [hmom, show -(1 / 2) * t₀ * α ^ 2 = -((1 / 2) * t₀ * α ^ 2) by ring, abs_neg,
          abs_of_pos (by positivity)] : (1 / 2) * t₀ * α ^ 2 =
            |L1.integralCLM ((bsceTildeQ ht₀.le u₀ u - bsceTildeQ ht₀.le u₀ 0) t_end)|).trans_le <|
      (abs_integralCLM_le_norm _).trans (ContinuousMap.norm_coe_le_norm _ t_end)
  have hup : ‖bsceTildeQ ht₀.le u₀ u - bsceTildeQ ht₀.le u₀ 0‖ ≤ δ * α := hnorm_u ▸ hlip u 0
  have htα : t₀ * α = 2 + 2 * t₀ := by dsimp [α]; field_simp
  nlinarith
private lemma integralCLM_bsceTrunc_step_two_expInit {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    L1.integralCLM ((bsceBanachTrunc ht₀ bsceExpInit 2 - bsceBanachTrunc ht₀ bsceExpInit 1)
      ⟨t₀, ⟨ht₀, le_rfl⟩⟩) = t₀ ^ 2 / 4 - t₀ ^ 3 / 24 := by
  let v₀ := bsceConst t₀ bsceExpInit; let Ψ₁ := bsceBanachTrunc ht₀ bsceExpInit 1
  have hΨ₁_eq : Ψ₁ = v₀ + bsceVolterra ht₀ (bsceBanachOp v₀) := by
    rw [show Ψ₁ = bsceBanachTrunc ht₀ bsceExpInit (0 + 1) from rfl, bsceBanachTrunc_succ,
      bsceBanachTrunc_zero, bsceTildeQ_apply]
  have hstep : bsceBanachTrunc ht₀ bsceExpInit 2 - Ψ₁ =
      bsceVolterra ht₀ (bsceBanachOp Ψ₁ - bsceBanachOp v₀) := by
    conv_lhs => rw [show (2 : ℕ) = 1 + 1 from rfl, bsceBanachTrunc_succ, bsceTildeQ_apply]
    change v₀ + bsceVolterra ht₀ (bsceBanachOp Ψ₁) - Ψ₁ = _
    nth_rw 2 [hΨ₁_eq]; rw [add_sub_add_left_eq_sub, ← map_sub]
  rw [hstep, bsceVolterra_apply, ElzakiTransform.volterraIntegral_apply,
    ← L1.integralCLM.integral_comp_comm
      (((continuous_bsceExtend ht₀ _).integrableOn_Icc).mono_set Ioc_subset_Icc_self)]
  have hcongr : EqOn
      (fun s : ℝ ↦ L1.integralCLM (bsceExtend ht₀ (bsceBanachOp Ψ₁ - bsceBanachOp v₀) s))
      (fun s : ℝ ↦ (1 / 2) * s - (1 / 8) * s ^ 2) (Ioc 0 t₀) := fun s hs ↦ by
    have hmem : s ∈ Icc (0 : ℝ) t₀ := ⟨hs.1.le, hs.2⟩
    have hΨ₁_eval : Ψ₁ ⟨s, hmem⟩ = bsceExpInit + s • bsceLpOp bsceExpInit := by
      rw [hΨ₁_eq, show bsceBanachOp v₀ = bsceConst t₀ (bsceLpOp bsceExpInit) from
        ContinuousMap.ext fun _ ↦ rfl, ContinuousMap.add_apply, bsceConst_apply,
        bsceVolterra_bsceConst]
    dsimp only [comp_apply, bsceExtend]
    rw [projIcc_of_mem ht₀ hmem, ContinuousMap.sub_apply, map_sub, bsceBanachOp_apply,
      bsceBanachOp_apply, integral_bsceLpOp, integral_bsceLpOp, hΨ₁_eval, bsceConst_apply, map_add,
      map_smul, integral_bsceLpOp, integral_bsceExpInit, smul_eq_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le ht₀,
    intervalIntegral.integral_sub ((continuous_id'.const_mul (1 / 2)).intervalIntegrable 0 t₀)
      (((continuous_pow 2).const_mul (1 / 8)).intervalIntegrable 0 t₀),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]; ring
private lemma norm_bsceLpOp_bsceExpInit_bounds :
    1 / 2 ≤ ‖bsceLpOp bsceExpInit‖ ∧ ‖bsceLpOp bsceExpInit‖ ≤ 3 / 2 :=
  ⟨(by rw [integral_bsceLpOp, integral_bsceExpInit]; norm_num :
      (1 / 2 : ℝ) = |L1.integralCLM (bsceLpOp bsceExpInit)|).trans_le (abs_integralCLM_le_norm _),
    by simpa [norm_bsceExpInit] using norm_bsceLpOp_le bsceExpInit⟩
private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [le_div_iff₀ (sub_pos.mpr hx)]
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg x)).trans_eq
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
/-- Counterexample refuting the $O(t_0^2)$ rate $\delta$ on `bsceExpInit` ($t_0 = 10^{-4}$). -/
theorem bsce_tm1_literal_delta_counterexample :
    let t₀ : ℝ := 1 / 10000; let ht₀ : 0 ≤ t₀ := (by norm_num); let T : ℝ := 1
    let L : ℝ := ‖bsceExpInit‖ * (T + 1); let D := bsceClosedBall t₀ (2 * L)
    let δ_lit := 2 * t₀ ^ 2 * Real.exp (2 * t₀ * L) * (‖bsceExpInit‖ + 2 * t₀ * L ^ 2 + 2 * t₀ * L)
    ∃ u ∈ D, bsceTildeQ ht₀ bsceExpInit u = u ∧
      (∀ w ∈ D, bsceTildeQ ht₀ bsceExpInit w = w → w = u) ∧ δ_lit < 1 ∧
      δ_lit / (1 - δ_lit) * ‖bsceBanachTerm ht₀ bsceExpInit 1‖ <
        ‖u - bsceBanachTrunc ht₀ bsceExpInit 1‖ := by
  intro t₀ ht₀ T L D δ_lit
  have hΔ : 6 * t₀ * (‖bsceExpInit‖ * (T + 1)) < 1 := by norm_num [t₀, T, norm_bsceExpInit]
  obtain ⟨_, u, huD, hfix, huniq, _, herr⟩ := bsce_ahpetm_convergence ht₀ zero_le_one _ hΔ
  have hexp : Real.exp (1 / 2500 : ℝ) ≤ 2500 / 2499 :=
    (exp_le_inv_one_sub (by norm_num)).trans_eq (by norm_num)
  have hδ_eq : δ_lit = (2503 / 125000000000 : ℝ) * Real.exp (1 / 2500 : ℝ) := by
    norm_num [δ_lit, L, T, t₀, norm_bsceExpInit]; ring
  have hδ_nn : 0 ≤ δ_lit := by rw [hδ_eq]; positivity
  have hδ_le : δ_lit ≤ 1 / 40000000 := by rw [hδ_eq]; linarith
  refine ⟨u, huD, hfix, huniq, by linarith, ?_⟩
  have hv₁_le : ‖bsceBanachTerm ht₀ bsceExpInit 1‖ ≤ 3 / 20000 := by
    rw [norm_bsceBanachTerm_one]; dsimp [t₀]; linarith [norm_bsceLpOp_bsceExpInit_bounds.2]
  let t_end : Icc (0 : ℝ) t₀ := ⟨t₀, ⟨ht₀, le_rfl⟩⟩
  have hv₂_low : (1 / 10000 : ℝ) ^ 2 / 4 - (1 / 10000 : ℝ) ^ 3 / 24 ≤
      ‖bsceBanachTrunc ht₀ bsceExpInit 2 - bsceBanachTrunc ht₀ bsceExpInit 1‖ := by
    refine (le_trans ?_ (abs_integralCLM_le_norm _)).trans (ContinuousMap.norm_coe_le_norm _ t_end)
    rw [integralCLM_bsceTrunc_step_two_expInit ht₀]; dsimp [t₀]; norm_num
  have herr2 : ‖u - bsceBanachTrunc ht₀ bsceExpInit 2‖ ≤ 9 / 6242500 * (3 / 20000) := by
    have h2 := herr 2; norm_num [t₀, T, norm_bsceExpInit] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hv₁_le (by norm_num))
  have htri := norm_add_le (u - bsceBanachTrunc ht₀ bsceExpInit 1)
    (-(u - bsceBanachTrunc ht₀ bsceExpInit 2))
  rw [show (u - bsceBanachTrunc ht₀ bsceExpInit 1) + -(u - bsceBanachTrunc ht₀ bsceExpInit 2) =
    bsceBanachTrunc ht₀ bsceExpInit 2 - bsceBanachTrunc ht₀ bsceExpInit 1 by abel,
    norm_neg] at htri
  have hfrac : δ_lit / (1 - δ_lit) ≤ (1 / 40000000) / (1 - 1 / 40000000) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith [mul_le_mul hfrac hv₁_le (norm_nonneg _) (by norm_num)]
/-- Counterexample refuting literal `=` in the error formula ($t_0 = 10^{-3}, T = 59, n = 1$). -/
theorem bsce_thm4_literal_eq_counterexample :
    let t₀ : ℝ := 1 / 1000; let ht₀ : 0 ≤ t₀ := (by norm_num); let T : ℝ := 59
    let L := ‖bsceExpInit‖ * (T + 1); let D := bsceClosedBall t₀ (2 * L); let Δ := 6 * t₀ * L
    let Δ_exp := t₀ * Real.exp (2 * t₀ * L) * (‖bsceExpInit‖ + 2 * t₀ * L ^ 2 + 2 * t₀ * L)
    ∃ u ∈ D, bsceTildeQ ht₀ bsceExpInit u = u ∧
      (∀ w ∈ D, bsceTildeQ ht₀ bsceExpInit w = w → w = u) ∧ Δ < 1 ∧ Δ_exp < 1 ∧
      ‖u - bsceBanachTrunc ht₀ bsceExpInit 1‖ <
        Δ / (1 - Δ) * ‖bsceBanachTerm ht₀ bsceExpInit 1‖ ∧
      ‖u - bsceBanachTrunc ht₀ bsceExpInit 1‖ <
        Δ_exp / (1 - Δ_exp) * ‖bsceBanachTerm ht₀ bsceExpInit 1‖ := by
  intro t₀ ht₀ T L D Δ Δ_exp
  have hΔ_val : Δ = 9 / 25 := by norm_num [Δ, L, T, t₀, norm_bsceExpInit]
  have hΔ_lt : 6 * t₀ * (‖bsceExpInit‖ * (T + 1)) < 1 := by norm_num [t₀, T, norm_bsceExpInit]
  obtain ⟨_, u, huD, hfix, huniq, _, _⟩ :=
    bsce_ahpetm_convergence ht₀ (by norm_num : (0 : ℝ) ≤ T) bsceExpInit hΔ_lt
  have hΔ₀_lt : 6 * t₀ * (‖bsceExpInit‖ * ((0 : ℝ) + 1)) < 1 := by norm_num [t₀, norm_bsceExpInit]
  obtain ⟨_, u₀_fp, hu₀_fpD, hfix₀, _, _, herr₀⟩ := bsce_ahpetm_convergence ht₀ le_rfl _ hΔ₀_lt
  have hu_eq : u₀_fp = u := huniq u₀_fp (by
    rw [mem_bsceClosedBall_iff] at hu₀_fpD ⊢; norm_num [L, T, norm_bsceExpInit] at hu₀_fpD ⊢
    linarith) hfix₀
  have herr_tight : ‖u - bsceBanachTrunc ht₀ bsceExpInit 1‖ ≤
      (6 / 1000 : ℝ) / (1 - 6 / 1000) * ‖bsceBanachTerm ht₀ bsceExpInit 1‖ := by
    have h1 := herr₀ 1; rw [hu_eq] at h1; norm_num [t₀, norm_bsceExpInit] at h1 ⊢; exact h1
  have hv₁_pos : 0 < ‖bsceBanachTerm ht₀ bsceExpInit 1‖ := by
    rw [norm_bsceBanachTerm_one]; dsimp [t₀]; linarith [norm_bsceLpOp_bsceExpInit_bounds.1]
  have hexp_ge : 1 ≤ Real.exp (3 / 25 : ℝ) := Real.one_le_exp (by norm_num)
  have hexp_le : Real.exp (3 / 25 : ℝ) ≤ 25 / 22 :=
    (exp_le_inv_one_sub (by norm_num)).trans_eq (by norm_num)
  have hΔ_exp_eq : Δ_exp = (208 / 25000 : ℝ) * Real.exp (3 / 25 : ℝ) := by
    norm_num [Δ_exp, L, T, t₀, norm_bsceExpInit]; ring
  have hΔ_exp_low : 208 / 25000 ≤ Δ_exp := by rw [hΔ_exp_eq]; linarith
  have hΔ_exp_up : Δ_exp ≤ 208 / 22000 := by rw [hΔ_exp_eq]; linarith
  refine ⟨u, huD, hfix, huniq, by rw [hΔ_val]; norm_num, by linarith, ?_, ?_⟩
  · exact herr_tight.trans_lt (mul_lt_mul_of_pos_right (by rw [hΔ_val]; norm_num) hv₁_pos)
  · refine herr_tight.trans_lt (mul_lt_mul_of_pos_right ?_ hv₁_pos)
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith

end Papers.arxiv_2301_03215
