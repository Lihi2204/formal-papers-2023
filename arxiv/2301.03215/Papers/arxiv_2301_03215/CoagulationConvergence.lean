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
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2301_03215.Defs
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Convergence Analysis for Smoluchowski's Coagulation Equation (`arXiv:2301.03215v1`)

Section 5.1 (Smoluchowski's coagulation equation convergence analysis) of Gourav Arora, Rajesh
Kumar, and Youcef Mammeri (`arXiv:2301.03215v1`), formalized under standard Lean axioms.

## Main declarations

- **Banach carrier**: `sceHalfLineMeasure`, `SCEBanach`, `sceConst`, `norm_sceConst`,
  `sceClosedBall`, `isClosed_sceClosedBall`.
- **Constant-kernel ($K \equiv 1$) Smoluchowski operator**:
  `integrableOn_smoluchowskiOp_constKernel_one`,
  `setIntegral_abs_smoluchowskiOp_constKernel_one_sub_le`,
  `setIntegral_abs_smoluchowskiOp_constKernel_one_le`, `smoluchowskiOp_constKernel_one_ae_congr`,
  `sceLpOp`, `sceLpOp_toLp`, `integralCLM_sceLpOp`, `norm_sceLpOp_le`, `norm_sceLpOp_sub_le`,
  `continuous_sceLpOp`, `sceBanachOp`, `norm_sceBanachOp_le`, `norm_sceBanachOp_sub_le`.
- **Elzaki--Volterra operator and AHPETM scheme**: `sceExtend`, `sceVolterra`,
  `norm_sceVolterra_le`, `elzakiTransform_volterraIntegral_sceExtend`,
  `integralCLM_sceVolterra_apply`, `sceTildeN`, `sceBanachTerm`, `sceBanachTrunc`,
  `sceBanachTrunc_succ`, `sceBanachTerm_two_eq_sub`.
- **Repaired convergence, ODE equivalence, and non-global-contraction**:
  `sceConst_mem_sceClosedBall`, `mapsTo_sceTildeN_sceClosedBall`,
  `norm_sceTildeN_sub_le_on_sceClosedBall`, `sce_ahpetm_convergence`,
  `hasDerivAt_sceExtend_of_fixedPoint`, `sce_tildeN_not_globally_contractive`, `sceExpInit`,
  `sce_ahpetm_convergence_sceExpInit`, `sceLiteralDelta`, `sce_tm0_literal_delta_counterexample`.

## Source correspondence

- `files/convergence.tex` lines 1--70: Banach space $\mathbb{X} = C([0, t_0]; L^1((0, \infty)))$,
  Elzaki fixed-point operator `\eqref{tN}`, fixed-point differential equation equivalence,
  Theorem 1 (`\label{tm0}`), repaired contraction rate $\Delta = 6 t_0 L$ on $\|u\| \le 2 L$,
  convergence of $\Psi_n^{\mathrm{CE}}$, and necessity of local ball restriction.
- `files/numerical_implimentation.tex` (Example 6.1, $u_0(x) = \mathrm{e}^{-x}$, $K \equiv 1$):
  intended-domain instantiation and literal-$\Delta$ counterexample.

## Formalization notes

1. In `files/convergence.tex` Theorem 1 (`\label{tm0}`, lines 18--23 and 46 of
   `arXiv:2301.03215v1`), $\Delta_{\mathrm{lit}} = t_0^2 \mathrm{e}^{2 t_0 L}(\|u_0\| + 2 t_0 L^2 +
   2 t_0 L)$ multiplies the step-1 rate $\delta$ (already containing $t_0$) by a second factor of
   $t_0$, giving $\Theta(t_0^3)$ vs. $\|u - \Psi_1^{\mathrm{CE}}\| = \Theta(t_0^2)$ as
   $t_0 \to 0^+$. `sce_tm0_literal_delta_counterexample` refutes the literal bound on
   $u_0(x) = \mathrm{e}^{-x}$ at $t_0 = 10^{-4}$, $T = 1$, and `sce_ahpetm_convergence` proves the
   repaired theorem on $\|u\| \le 2 L$ under $\Delta = 6 t_0 L < 1$.
-/

@[expose] public section

namespace Papers.arxiv_2301_03215

open Filter Function MeasureTheory Set Topology

/-! ### 1. Banach Carrier $C([0, t_0], L^1((0, \infty)))$ -/

/-- Lebesgue measure restricted to the positive half-line $(0, \infty)$. -/
noncomputable abbrev sceHalfLineMeasure : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

private lemma sceHalfLineMeasure_def : sceHalfLineMeasure = volume.restrict (Ioi (0 : ℝ)) := rfl

/-- Canonical Banach space $C([0, t_0], L^1((0, \infty)))$ with supremum-in-time $L^1$ norm. -/
abbrev SCEBanach (t₀ : ℝ) : Type := C(Icc (0 : ℝ) t₀, Lp ℝ 1 sceHalfLineMeasure)

/-- Constant-in-time embedding $u_0 \mapsto (t \mapsto u_0)$ into `SCEBanach t₀`. -/
noncomputable def sceConst (t₀ : ℝ) (u₀ : Lp ℝ 1 sceHalfLineMeasure) : SCEBanach t₀ :=
  ContinuousMap.const _ u₀

/-- Pointwise evaluation of `sceConst`. -/
@[simp, grind =] lemma sceConst_apply (t₀ : ℝ) (u₀ : Lp ℝ 1 sceHalfLineMeasure)
    (t : Icc (0 : ℝ) t₀) : sceConst t₀ u₀ t = u₀ := rfl

/-- For $t_0 \ge 0$, the supremum norm of `sceConst t₀ u₀` equals $\|u_0\|$. -/
theorem norm_sceConst {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 sceHalfLineMeasure) :
    ‖sceConst t₀ u₀‖ = ‖u₀‖ :=
  le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg u₀)).mpr fun _ ↦ le_rfl)
    (by simpa using ContinuousMap.norm_coe_le_norm (sceConst t₀ u₀) ⟨0, left_mem_Icc.mpr ht₀⟩)

/-- Closed ball $\{u \in \mathrm{SCEBanach}(t_0) : \|u\| \le R\}$ centered at the origin. -/
noncomputable def sceClosedBall (t₀ R : ℝ) : Set (SCEBanach t₀) := Metric.closedBall 0 R

/-- Norm characterization of membership in `sceClosedBall t₀ R`. -/
@[simp, grind =] lemma mem_sceClosedBall_iff {t₀ R : ℝ} {u : SCEBanach t₀} :
    u ∈ sceClosedBall t₀ R ↔ ‖u‖ ≤ R := by simp [sceClosedBall]

/-- `sceClosedBall t₀ R` is closed in `SCEBanach t₀`. -/
theorem isClosed_sceClosedBall (t₀ R : ℝ) : IsClosed (sceClosedBall t₀ R) :=
  Metric.isClosed_closedBall

/-! ### 2. Constant-Kernel Smoluchowski Operator on $L^1((0, \infty))$ and `SCEBanach` -/

private def sceShearEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.prodComm.trans ((MeasurableEquiv.shearSubRight ℝ).trans MeasurableEquiv.prodComm)
@[simp] private lemma sceShearEquiv_apply (p : ℝ × ℝ) : sceShearEquiv p = (p.1 - p.2, p.2) := rfl
private lemma measurePreserving_sceShearEquiv : MeasurePreserving sceShearEquiv volume volume :=
  Measure.volume_eq_prod ℝ ℝ ▸ measurePreserving_sub_prod volume volume
private def sceGainSector : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
private lemma integrableOn_abs_of_integrableOn {f : ℝ → ℝ} {s : Set ℝ} (hf : IntegrableOn f s) :
    IntegrableOn (fun x ↦ |f x|) s := by
  rw [IntegrableOn]; simpa only [Real.norm_eq_abs] using hf.norm

private lemma integrable_sceGainIndicator {Φ : ℝ × ℝ → ℝ}
    (hΦ : Integrable Φ ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))) :
    Integrable (sceGainSector.indicator (Φ ∘ sceShearEquiv)) (volume.prod volume) ∧
      (∀ x : ℝ, (∫ y, sceGainSector.indicator (Φ ∘ sceShearEquiv) (x, y)) =
        ∫ y in Ioo 0 x, Φ (x - y, y)) ∧
      (∫ x in Ioi (0 : ℝ), |∫ y in Ioo 0 x, Φ (x - y, y)|) ≤
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), |Φ p| := by
  let Qpos : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  have hS_meas : MeasurableSet sceGainSector :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hpre : sceShearEquiv ⁻¹' Qpos = sceGainSector := by
    ext ⟨x, y⟩; simp only [Qpos, sceGainSector, mem_preimage, sceShearEquiv_apply, mem_prod,
      mem_Ioi, mem_ofPred]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩
  have hΦ_int : IntegrableOn Φ Qpos := Measure.volume_eq_prod ℝ ℝ ▸ hΦ
  have hΨ_S : IntegrableOn (Φ ∘ sceShearEquiv) sceGainSector := hpre ▸
    (measurePreserving_sceShearEquiv.integrableOn_comp_preimage
      sceShearEquiv.measurableEmbedding).mpr hΦ_int
  let K : ℝ × ℝ → ℝ := sceGainSector.indicator (Φ ∘ sceShearEquiv)
  have hK : Integrable K (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ, integrable_indicator_iff hS_meas]; exact hΨ_S
  have hslice : ∀ x : ℝ, (∫ y, K (x, y)) = ∫ y in Ioo 0 x, Φ (x - y, y) := fun x ↦ by
    have heq : (fun y : ℝ ↦ K (x, y)) = (Ioo 0 x).indicator (fun y ↦ Φ (x - y, y)) :=
      funext fun y ↦ by
        by_cases hy : y ∈ Ioo 0 x
        · simp [K, show (x, y) ∈ sceGainSector from ⟨hy.1, hy.2⟩, hy]
        · simp [K, show (x, y) ∉ sceGainSector from fun h ↦ hy ⟨h.1, h.2⟩, hy]
    rw [heq, integral_indicator measurableSet_Ioo]
  refine ⟨hK, hslice, ?_⟩
  have hpt : ∀ x : ℝ, |∫ y in Ioo 0 x, Φ (x - y, y)| ≤ ∫ y, ‖K (x, y)‖ := fun x ↦ by
    rw [← hslice x]; simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm fun y ↦ K (x, y)
  have hslice_int : Integrable (fun x ↦ ∫ y, ‖K (x, y)‖) volume := hK.norm.integral_prod_left
  have hconv_int : IntegrableOn (fun x ↦ |∫ y in Ioo 0 x, Φ (x - y, y)|) (Ioi 0) :=
    (integrableOn_abs_of_integrableOn hK.integral_prod_left.integrableOn).congr_fun
      (fun x _ ↦ congr_arg abs (hslice x)) measurableSet_Ioi
  have hstep1 := integral_mono hconv_int hslice_int.integrableOn hpt
  have hstep2 : (∫ x in Ioi (0 : ℝ), ∫ y, ‖K (x, y)‖) ≤ ∫ x, ∫ y, ‖K (x, y)‖ :=
    setIntegral_le_integral hslice_int
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  have hnorm_eq : (fun q : ℝ × ℝ ↦ ‖K q‖) =
      sceGainSector.indicator ((fun p ↦ |Φ p|) ∘ sceShearEquiv) := funext fun q ↦ by
    by_cases hq : q ∈ sceGainSector <;> simp [K, hq]
  rw [← integral_prod _ hK.norm, ← Measure.volume_eq_prod ℝ ℝ, hnorm_eq,
    integral_indicator hS_meas, ← hpre] at hstep2
  exact (hstep1.trans hstep2).trans_eq (measurePreserving_sceShearEquiv.setIntegral_preimage_emb
    sceShearEquiv.measurableEmbedding (fun p ↦ |Φ p|) Qpos)

private lemma integrable_mul_prod_Ioi {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
    ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
  rw [← Measure.prod_restrict]; exact hf.mul_prod hg

/-- For every $f \in L^1((0, \infty))$, $Q(1, f)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_smoluchowskiOp_constKernel_one {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (Coagulation.smoluchowskiOp (Coagulation.constKernel 1) f) (Ioi 0) := by
  obtain ⟨hK, hslice, _⟩ := integrable_sceGainIndicator (integrable_mul_prod_Ioi hf hf)
  have hgain : IntegrableOn (Coagulation.gainOp (Coagulation.constKernel 1) f) (Ioi 0) :=
    ((hK.integral_prod_left.const_mul (1 / 2)).integrableOn).congr_fun
      (fun x _ ↦ by dsimp only; rw [hslice x, Coagulation.gainOp_apply]; simp) measurableSet_Ioi
  have hloss : Coagulation.lossOp (Coagulation.constKernel 1) f =
      fun x ↦ f x * ∫ y in Ioi (0 : ℝ), f y := funext fun x ↦ by
    simp [Coagulation.lossOp_apply, Coagulation.lossRate_apply]
  exact hgain.sub (hloss ▸ hf.mul_const _)

/-- Local $L^1((0, \infty))$-Lipschitz estimate $\int_0^\infty |Q(1, f) - Q(1, g)| \le
\frac{3}{2}(\|f\|_{L^1} + \|g\|_{L^1})\|f - g\|_{L^1}$. -/
theorem setIntegral_abs_smoluchowskiOp_constKernel_one_sub_le {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), |Coagulation.smoluchowskiOp (Coagulation.constKernel 1) f x -
        Coagulation.smoluchowskiOp (Coagulation.constKernel 1) g x|) ≤
      (3 / 2) * ((∫ x in Ioi (0 : ℝ), |f x|) + ∫ x in Ioi (0 : ℝ), |g x|) *
        ∫ x in Ioi (0 : ℝ), |f x - g x| := by
  let K₁ := Coagulation.constKernel 1
  let Qpos : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  let M : ℝ := ((∫ x in Ioi (0 : ℝ), |f x|) + ∫ x in Ioi (0 : ℝ), |g x|) *
    ∫ x in Ioi (0 : ℝ), |f x - g x|
  let Φ₁ : ℝ × ℝ → ℝ := fun p ↦ f p.1 * f p.2
  let Φ₂ : ℝ × ℝ → ℝ := fun p ↦ g p.1 * g p.2
  have hΦ₁ : Integrable Φ₁ ((volume.prod volume).restrict Qpos) := integrable_mul_prod_Ioi hf hf
  have hΦ₂ : Integrable Φ₂ ((volume.prod volume).restrict Qpos) := integrable_mul_prod_Ioi hg hg
  obtain ⟨hK₁, hslice₁, _⟩ := integrable_sceGainIndicator hΦ₁
  obtain ⟨hK₂, hslice₂, _⟩ := integrable_sceGainIndicator hΦ₂
  obtain ⟨hKd, hslice_d, hKd_bd⟩ := integrable_sceGainIndicator (hΦ₁.sub hΦ₂)
  have hf_abs : IntegrableOn (fun x ↦ |f x|) (Ioi 0) := integrableOn_abs_of_integrableOn hf
  have hg_abs : IntegrableOn (fun x ↦ |g x|) (Ioi 0) := integrableOn_abs_of_integrableOn hg
  have hfg_abs : IntegrableOn (fun x ↦ |f x - g x|) (Ioi 0) :=
    integrableOn_abs_of_integrableOn (hf.sub hg)
  have hQpos_bd : (∫ p in Qpos, |(Φ₁ - Φ₂) p|) ≤ M := by
    have hdom₁ := integrable_mul_prod_Ioi hfg_abs hf_abs
    have hdom₂ := integrable_mul_prod_Ioi hg_abs hfg_abs
    have hpt : ∀ p : ℝ × ℝ, |(Φ₁ - Φ₂) p| ≤
        |f p.1 - g p.1| * |f p.2| + |g p.1| * |f p.2 - g p.2| := fun p ↦ by
      rw [show (Φ₁ - Φ₂) p = (f p.1 - g p.1) * f p.2 + g p.1 * (f p.2 - g p.2) by
        simp only [Pi.sub_apply, Φ₁, Φ₂]; ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have hΦ_abs : Integrable (fun p ↦ |(Φ₁ - Φ₂) p|) ((volume.prod volume).restrict Qpos) := by
      simpa only [Real.norm_eq_abs] using (hΦ₁.sub hΦ₂).norm
    rw [Measure.volume_eq_prod ℝ ℝ]
    refine (integral_mono hΦ_abs (hdom₁.add hdom₂) hpt).trans_eq ?_
    change (∫ p in Qpos, (|f p.1 - g p.1| * |f p.2| + |g p.1| * |f p.2 - g p.2|)
      ∂volume.prod volume) = M
    rw [integral_add hdom₁ hdom₂, setIntegral_prod _ hdom₁, setIntegral_prod _ hdom₂]
    simp only [integral_mul_const, integral_const_mul, M]; ring
  have hgain_ae : (fun x ↦ |Coagulation.gainOp K₁ f x - Coagulation.gainOp K₁ g x|)
      =ᵐ[sceHalfLineMeasure] fun x ↦ (1 / 2) * |∫ y in Ioo 0 x, (Φ₁ - Φ₂) (x - y, y)| := by
    filter_upwards [ae_restrict_of_ae hK₁.prod_right_ae,
      ae_restrict_of_ae hK₂.prod_right_ae] with x hi₁ hi₂
    have hsub_ind : (fun y ↦ sceGainSector.indicator (Φ₁ ∘ sceShearEquiv) (x, y) -
        sceGainSector.indicator (Φ₂ ∘ sceShearEquiv) (x, y)) =
        fun y ↦ sceGainSector.indicator ((Φ₁ - Φ₂) ∘ sceShearEquiv) (x, y) := funext fun y ↦ by
      by_cases hm : (x, y) ∈ sceGainSector <;> simp [hm]
    have hg₁ : Coagulation.gainOp K₁ f x =
        (1 / 2) * ∫ y, sceGainSector.indicator (Φ₁ ∘ sceShearEquiv) (x, y) := by
      simp [K₁, Coagulation.gainOp_apply, hslice₁ x, Φ₁]
    have hg₂ : Coagulation.gainOp K₁ g x =
        (1 / 2) * ∫ y, sceGainSector.indicator (Φ₂ ∘ sceShearEquiv) (x, y) := by
      simp [K₁, Coagulation.gainOp_apply, hslice₂ x, Φ₂]
    rw [hg₁, hg₂, ← mul_sub, ← integral_sub hi₁ hi₂, hsub_ind, hslice_d x, abs_mul]; norm_num
  have hgain_bd : (∫ x in Ioi (0 : ℝ), |Coagulation.gainOp K₁ f x - Coagulation.gainOp K₁ g x|) ≤
      (1 / 2) * M := by
    rw [← sceHalfLineMeasure_def, integral_congr_ae hgain_ae, sceHalfLineMeasure_def,
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hKd_bd.trans hQpos_bd) (by norm_num)
  have hgain_int : IntegrableOn (fun x ↦ |Coagulation.gainOp K₁ f x - Coagulation.gainOp K₁ g x|)
      (Ioi 0) := (((integrableOn_abs_of_integrableOn hKd.integral_prod_left.integrableOn).congr_fun
    (fun x _ ↦ congr_arg abs (hslice_d x)) measurableSet_Ioi).const_mul (1 / 2)).congr hgain_ae.symm
  have hloss_eq : (fun x ↦ Coagulation.lossOp K₁ f x - Coagulation.lossOp K₁ g x) =
      fun x ↦ (f x - g x) * (∫ y in Ioi (0 : ℝ), f y) +
        g x * ∫ y in Ioi (0 : ℝ), (f y - g y) := funext fun x ↦ by
    simp only [K₁, Coagulation.lossOp_apply, Coagulation.lossRate_apply,
      Coagulation.constKernel_apply, one_mul]; rw [integral_sub hf hg]; ring
  have hloss_int : IntegrableOn (fun x ↦ |Coagulation.lossOp K₁ f x - Coagulation.lossOp K₁ g x|)
      (Ioi 0) := integrableOn_abs_of_integrableOn
    (hloss_eq ▸ ((hf.sub hg).mul_const _).add (hg.mul_const _))
  have hloss_bd : (∫ x in Ioi (0 : ℝ), |Coagulation.lossOp K₁ f x - Coagulation.lossOp K₁ g x|) ≤
      M := by
    have habs_f : |∫ y in Ioi (0 : ℝ), f y| ≤ ∫ y in Ioi (0 : ℝ), |f y| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    have habs_fg : |∫ y in Ioi (0 : ℝ), (f y - g y)| ≤ ∫ y in Ioi (0 : ℝ), |f y - g y| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f - g)
    have hpt : ∀ x : ℝ, |Coagulation.lossOp K₁ f x - Coagulation.lossOp K₁ g x| ≤
        |f x - g x| * (∫ y in Ioi (0 : ℝ), |f y|) +
          |g x| * ∫ y in Ioi (0 : ℝ), |f y - g y| := fun x ↦ by
      rw [congr_fun hloss_eq x]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left habs_f (abs_nonneg _))
        (mul_le_mul_of_nonneg_left habs_fg (abs_nonneg _))
    refine (integral_mono hloss_int ((hfg_abs.mul_const _).add (hg_abs.mul_const _))
      hpt).trans_eq ?_
    change (∫ x in Ioi (0 : ℝ), (|f x - g x| * (∫ y in Ioi (0 : ℝ), |f y|) +
      |g x| * ∫ y in Ioi (0 : ℝ), |f y - g y|)) = M
    rw [integral_add (hfg_abs.mul_const _) (hg_abs.mul_const _), integral_mul_const,
      integral_mul_const]; dsimp [M]; ring
  have hQ_int : IntegrableOn
      (fun x ↦ |Coagulation.smoluchowskiOp K₁ f x - Coagulation.smoluchowskiOp K₁ g x|) (Ioi 0) :=
    integrableOn_abs_of_integrableOn ((integrableOn_smoluchowskiOp_constKernel_one hf).sub
      (integrableOn_smoluchowskiOp_constKernel_one hg))
  have htri : ∀ x : ℝ, |Coagulation.smoluchowskiOp K₁ f x - Coagulation.smoluchowskiOp K₁ g x| ≤
      |Coagulation.gainOp K₁ f x - Coagulation.gainOp K₁ g x| +
        |Coagulation.lossOp K₁ f x - Coagulation.lossOp K₁ g x| := fun x ↦ by
    rw [show Coagulation.smoluchowskiOp K₁ f x - Coagulation.smoluchowskiOp K₁ g x =
        (Coagulation.gainOp K₁ f x - Coagulation.gainOp K₁ g x) -
          (Coagulation.lossOp K₁ f x - Coagulation.lossOp K₁ g x) by
      simp only [Coagulation.smoluchowskiOp_apply]; ring]; exact abs_sub _ _
  have hsum := (integral_mono hQ_int (hgain_int.add hloss_int) htri).trans_eq
    (integral_add hgain_int hloss_int)
  rw [mul_assoc]
  change (∫ x in Ioi (0 : ℝ),
    |Coagulation.smoluchowskiOp K₁ f x - Coagulation.smoluchowskiOp K₁ g x|) ≤ (3 / 2) * M
  linarith

/-- Quadratic $L^1((0, \infty))$ bound $\int_0^\infty |Q(1, f)| \le \frac{3}{2}\|f\|_{L^1}^2$. -/
theorem setIntegral_abs_smoluchowskiOp_constKernel_one_le {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), |Coagulation.smoluchowskiOp (Coagulation.constKernel 1) f x|) ≤
      (3 / 2) * (∫ x in Ioi (0 : ℝ), |f x|) ^ 2 := by
  have h0 : Coagulation.smoluchowskiOp (Coagulation.constKernel 1) 0 = 0 := by
    ext x; simp [Coagulation.smoluchowskiOp_apply, Coagulation.gainOp_apply,
      Coagulation.lossOp_apply]
  simpa [h0, sq, mul_assoc] using setIntegral_abs_smoluchowskiOp_constKernel_one_sub_le hf
    (integrableOn_zero (s := Ioi (0 : ℝ)) (μ := volume))

private lemma norm_sceLp_eq_setIntegral_abs (f : Lp ℝ 1 sceHalfLineMeasure) :
    ‖f‖ = ∫ x in Ioi (0 : ℝ), |f x| := by
  simp_rw [L1.norm_eq_integral_norm, sceHalfLineMeasure_def, Real.norm_eq_abs]
private lemma norm_toLp_sceHalfLineMeasure {f : ℝ → ℝ} (hf : MemLp f 1 sceHalfLineMeasure) :
    ‖hf.toLp f‖ = ∫ x in Ioi (0 : ℝ), |f x| := by
  rw [norm_sceLp_eq_setIntegral_abs]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx; rw [hx]

/-- Almost-everywhere congruence of $Q(1, \cdot)$ on $(0, \infty)$ for integrable densities. -/
theorem smoluchowskiOp_constKernel_one_ae_congr {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Ioi 0)) (hf₂ : IntegrableOn f₂ (Ioi 0))
    (hfg : f₁ =ᵐ[sceHalfLineMeasure] f₂) :
    Coagulation.smoluchowskiOp (Coagulation.constKernel 1) f₁ =ᵐ[sceHalfLineMeasure]
      Coagulation.smoluchowskiOp (Coagulation.constKernel 1) f₂ := by
  have hm₁ := memLp_one_iff_integrable.mpr (integrableOn_smoluchowskiOp_constKernel_one hf₁)
  have hm₂ := memLp_one_iff_integrable.mpr (integrableOn_smoluchowskiOp_constKernel_one hf₂)
  rw [← MemLp.toLp_eq_toLp_iff hm₁ hm₂, ← sub_eq_zero, ← norm_le_zero_iff,
    ← MemLp.toLp_sub hm₁ hm₂, norm_toLp_sceHalfLineMeasure]
  have hae0 : (fun x ↦ |f₁ x - f₂ x|) =ᵐ[sceHalfLineMeasure] 0 := by
    filter_upwards [hfg] with x hx; simp [hx]
  have hz : (∫ x in Ioi (0 : ℝ), |f₁ x - f₂ x|) = 0 := by
    simpa [sceHalfLineMeasure_def] using integral_congr_ae hae0
  simpa [hz] using setIntegral_abs_smoluchowskiOp_constKernel_one_sub_le hf₁ hf₂

/-- Constant-kernel ($K \equiv 1$) Smoluchowski operator lifted to $L^1((0, \infty))$. -/
noncomputable def sceLpOp (f : Lp ℝ 1 sceHalfLineMeasure) : Lp ℝ 1 sceHalfLineMeasure :=
  (memLp_one_iff_integrable.mpr (integrableOn_smoluchowskiOp_constKernel_one
    (memLp_one_iff_integrable.mp (Lp.memLp f)))).toLp
    (Coagulation.smoluchowskiOp (Coagulation.constKernel 1) f)

/-- Evaluation of `sceLpOp` on an equivalence class representative `MemLp.toLp f`. -/
theorem sceLpOp_toLp {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    sceLpOp ((memLp_one_iff_integrable.mpr hf).toLp f) =
      (memLp_one_iff_integrable.mpr (integrableOn_smoluchowskiOp_constKernel_one hf)).toLp
        (Coagulation.smoluchowskiOp (Coagulation.constKernel 1) f) := by
  rw [sceLpOp, MemLp.toLp_eq_toLp_iff]
  exact smoluchowskiOp_constKernel_one_ae_congr
    (memLp_one_iff_integrable.mp (Lp.memLp _)) hf (MemLp.coeFn_toLp _)

/-- Zeroth-moment decay $\int_0^\infty (\mathrm{sceLpOp}\,f) = -\frac{1}{2}(\int_0^\infty f)^2$. -/
theorem integralCLM_sceLpOp (f : Lp ℝ 1 sceHalfLineMeasure) :
    L1.integralCLM (sceLpOp f) = -(1 / 2) * (L1.integralCLM f) ^ 2 := by
  rw [← L1.integral_eq, L1.integral_eq_integral, ← L1.integral_eq, L1.integral_eq_integral,
    sceLpOp, integral_congr_ae (MemLp.coeFn_toLp _)]
  simpa [moment_zero_eq] using
    integral_smoluchowskiOp_constKernel_one (memLp_one_iff_integrable.mp (Lp.memLp f))

/-- Quadratic norm bound $\|\mathrm{sceLpOp}(f)\| \le \frac{3}{2}\|f\|^2$ on $L^1((0, \infty))$. -/
theorem norm_sceLpOp_le (f : Lp ℝ 1 sceHalfLineMeasure) : ‖sceLpOp f‖ ≤ (3 / 2) * ‖f‖ ^ 2 := by
  rw [sceLpOp, norm_toLp_sceHalfLineMeasure, norm_sceLp_eq_setIntegral_abs]
  exact setIntegral_abs_smoluchowskiOp_constKernel_one_le (memLp_one_iff_integrable.mp (Lp.memLp f))

/-- Local Lipschitz bound on $L^1((0, \infty))$. -/
theorem norm_sceLpOp_sub_le (f g : Lp ℝ 1 sceHalfLineMeasure) :
    ‖sceLpOp f - sceLpOp g‖ ≤ (3 / 2) * (‖f‖ + ‖g‖) * ‖f - g‖ := by
  rw [sceLpOp, sceLpOp, ← MemLp.toLp_sub, norm_toLp_sceHalfLineMeasure,
    norm_sceLp_eq_setIntegral_abs f, norm_sceLp_eq_setIntegral_abs g,
    norm_sceLp_eq_setIntegral_abs (f - g)]
  have hsub_ae : (fun x ↦ |(f - g : Lp ℝ 1 sceHalfLineMeasure) x|) =ᵐ[sceHalfLineMeasure]
      fun x ↦ |f x - g x| := by
    filter_upwards [Lp.coeFn_sub f g] with x hx; simp only [hx, Pi.sub_apply]
  rw [show (∫ x in Ioi (0 : ℝ), |(f - g : Lp ℝ 1 sceHalfLineMeasure) x|) =
    ∫ x in Ioi (0 : ℝ), |f x - g x| from integral_congr_ae hsub_ae]
  exact setIntegral_abs_smoluchowskiOp_constKernel_one_sub_le
    (memLp_one_iff_integrable.mp (Lp.memLp f)) (memLp_one_iff_integrable.mp (Lp.memLp g))

/-- Continuity of `sceLpOp` on $L^1((0, \infty))$. -/
theorem continuous_sceLpOp : Continuous sceLpOp := by
  rw [continuous_iff_continuousAt]; intro f₀; rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hcont : Continuous fun g : Lp ℝ 1 sceHalfLineMeasure ↦
      (3 / 2) * (‖g‖ + ‖f₀‖) * ‖g - f₀‖ := by fun_prop
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun g ↦ ?_) (by simpa using hcont.tendsto f₀)
  rw [dist_eq_norm]; exact norm_sceLpOp_sub_le g f₀

/-- Constant-kernel Smoluchowski operator lifted pointwise in time to `SCEBanach t₀`. -/
noncomputable def sceBanachOp {t₀ : ℝ} (u : SCEBanach t₀) : SCEBanach t₀ :=
  ⟨fun s ↦ sceLpOp (u s), continuous_sceLpOp.comp u.continuous⟩

/-- Pointwise-in-time evaluation of `sceBanachOp`. -/
@[simp, grind =] lemma sceBanachOp_apply {t₀ : ℝ} (u : SCEBanach t₀) (t : Icc (0 : ℝ) t₀) :
    sceBanachOp u t = sceLpOp (u t) := rfl

/-- Supremum-norm quadratic bound $\|\mathrm{sceBanachOp}(u)\| \le \frac{3}{2}\|u\|^2$. -/
theorem norm_sceBanachOp_le {t₀ : ℝ} (u : SCEBanach t₀) : ‖sceBanachOp u‖ ≤ (3 / 2) * ‖u‖ ^ 2 :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦
    (norm_sceLpOp_le (u t)).trans (by gcongr; exact ContinuousMap.norm_coe_le_norm u t)

/-- Supremum-norm local Lipschitz bound on `SCEBanach t₀`. -/
theorem norm_sceBanachOp_sub_le {t₀ : ℝ} (u w : SCEBanach t₀) :
    ‖sceBanachOp u - sceBanachOp w‖ ≤ (3 / 2) * (‖u‖ + ‖w‖) * ‖u - w‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ (norm_sceLpOp_sub_le (u t) (w t)).trans <|
    mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add (ContinuousMap.norm_coe_le_norm u t) (ContinuousMap.norm_coe_le_norm w t))
      (by norm_num)) (ContinuousMap.norm_coe_le_norm (u - w) t) (norm_nonneg _) (by positivity)

/-! ### 3. Elzaki--Volterra Operator and Banach AHPETM Scheme -/

/-- Clamped extension $\tilde{w}(s) = w(\mathrm{proj}_{[0, t_0]}(s))$ to $s \in \mathbb{R}$. -/
noncomputable def sceExtend {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : SCEBanach t₀) (s : ℝ) :
    Lp ℝ 1 sceHalfLineMeasure := w (Set.projIcc 0 t₀ ht₀ s)

/-- Pointwise evaluation of `sceExtend`. -/
@[simp, grind =] lemma sceExtend_apply {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : SCEBanach t₀) (s : ℝ) :
    sceExtend ht₀ w s = w (Set.projIcc 0 t₀ ht₀ s) := rfl

private lemma sceExtend_of_mem {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : SCEBanach t₀) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) t₀) : sceExtend ht₀ w s = w ⟨s, hs⟩ := by
  rw [sceExtend_apply, Set.projIcc_of_mem ht₀ hs]
private lemma continuous_sceExtend {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : SCEBanach t₀) :
    Continuous (sceExtend ht₀ w) := w.continuous.comp continuous_projIcc
private lemma norm_sceExtend_le {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : SCEBanach t₀) (s : ℝ) :
    ‖sceExtend ht₀ w s‖ ≤ ‖w‖ := ContinuousMap.norm_coe_le_norm w (Set.projIcc 0 t₀ ht₀ s)

/-- Forward Elzaki transform identity $\mathcal{E}[V \tilde{w}](v) = v \cdot
\mathcal{E}[\tilde{w}](v)$ for all $v > 0$. -/
theorem elzakiTransform_volterraIntegral_sceExtend {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : SCEBanach t₀)
    {v : ℝ} (hv : 0 < v) :
    ElzakiTransform.elzakiTransform (ElzakiTransform.volterraIntegral (sceExtend ht₀ w)) v =
      v • ElzakiTransform.elzakiTransform (sceExtend ht₀ w) v := by
  refine ElzakiTransform.elzakiTransform_volterraIntegral (M := ‖w‖) (k := v + 1)
    (continuous_sceExtend ht₀ w).aestronglyMeasurable hv (by linarith) fun t ht ↦ ?_
  have hexp : 1 ≤ Real.exp (t / (v + 1)) := Real.one_le_exp (div_nonneg ht.le (by positivity))
  exact (norm_sceExtend_le ht₀ w t).trans (by nlinarith [norm_nonneg w])

/-- Continuity of $t \mapsto (V \tilde{w})(t)$ on $[0, t_0]$. -/
theorem continuous_volterraIntegral_sceExtend {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : SCEBanach t₀) :
    Continuous fun t : Icc (0 : ℝ) t₀ ↦ ElzakiTransform.volterraIntegral (sceExtend ht₀ w) t.1 :=
  ((intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_sceExtend ht₀ w).intervalIntegrable a b) 0).comp
    continuous_subtype_val).congr fun t ↦
      (ElzakiTransform.volterraIntegral_eq_intervalIntegral (sceExtend ht₀ w) t.2.1).symm

/-- Additive causal Volterra operator on `SCEBanach t₀`. -/
noncomputable def sceVolterra {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : SCEBanach t₀ →+ SCEBanach t₀ where
  toFun w := ⟨fun t ↦ ElzakiTransform.volterraIntegral (sceExtend ht₀ w) t.1,
    continuous_volterraIntegral_sceExtend ht₀ w⟩
  map_zero' := by
    ext1 t; exact ElzakiTransform.volterraIntegral_zero (E := Lp ℝ 1 sceHalfLineMeasure) t.1
  map_add' u w := by
    ext1 t; exact ElzakiTransform.volterraIntegral_add
      ((continuous_sceExtend ht₀ u).integrableOn_Ioc (μ := volume))
      ((continuous_sceExtend ht₀ w).integrableOn_Ioc (μ := volume))

/-- Pointwise evaluation of `sceVolterra`. -/
@[simp, grind =] lemma sceVolterra_apply {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : SCEBanach t₀)
    (t : Icc (0 : ℝ) t₀) :
    sceVolterra ht₀ w t = ElzakiTransform.volterraIntegral (sceExtend ht₀ w) t.1 := rfl

/-- Operator norm bound $\|J w\| \le t_0 \|w\|$ on `SCEBanach t₀`. -/
theorem norm_sceVolterra_le {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : SCEBanach t₀) :
    ‖sceVolterra ht₀ w‖ ≤ t₀ * ‖w‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦
    (ElzakiTransform.norm_volterraIntegral_le t.2.1 fun s _ ↦ norm_sceExtend_le ht₀ w s).trans
      ((mul_le_mul_of_nonneg_left t.2.2 (norm_nonneg w)).trans_eq (mul_comm _ _))

/-- Commutation of the spatial $L^1$ integral `L1.integralCLM` with `sceVolterra`. -/
theorem integralCLM_sceVolterra_apply {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (w : SCEBanach t₀)
    (t : Icc (0 : ℝ) t₀) :
    L1.integralCLM (sceVolterra ht₀ w t) =
      ∫ s in (0 : ℝ)..t.1, L1.integralCLM (sceExtend ht₀ w s) := by
  rw [sceVolterra_apply, ElzakiTransform.volterraIntegral_eq_intervalIntegral _ t.2.1]
  exact (ContinuousLinearMap.intervalIntegral_comp_comm L1.integralCLM
    ((continuous_sceExtend ht₀ w).intervalIntegrable (μ := volume) 0 t.1)).symm

/-- Nonlinear Smoluchowski Elzaki--Picard operator $\tilde{\mathcal{N}}[u] = u_0 + J(Q(1, u))$. -/
noncomputable def sceTildeN {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 sceHalfLineMeasure)
    (u : SCEBanach t₀) : SCEBanach t₀ := sceConst t₀ u₀ + sceVolterra ht₀ (sceBanachOp u)

/-- Pointwise-in-time evaluation of `sceTildeN`. -/
@[simp, grind =] lemma sceTildeN_apply {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 sceHalfLineMeasure)
    (u : SCEBanach t₀) (t : Icc (0 : ℝ) t₀) :
    sceTildeN ht₀ u₀ u t = u₀ + sceVolterra ht₀ (sceBanachOp u) t := rfl

/-- Banach-space AHPETM series components $v_n^{\mathrm{CE}} \in \mathrm{SCEBanach}(t_0)$. -/
noncomputable def sceBanachTerm {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 sceHalfLineMeasure) :
    ℕ → SCEBanach t₀ := banachAhpetmTerm (sceConst t₀ u₀) sceBanachOp (sceVolterra ht₀)

/-- Zeroth component $v_0^{\mathrm{CE}} = u_0$. -/
@[simp, grind =] lemma sceBanachTerm_zero {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (u₀ : Lp ℝ 1 sceHalfLineMeasure) : sceBanachTerm ht₀ u₀ 0 = sceConst t₀ u₀ :=
  banachAhpetmTerm_zero _ _ _

/-- First component $v_1^{\mathrm{CE}} = J(\mathrm{sceBanachOp}(u_0))$. -/
theorem sceBanachTerm_one {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 sceHalfLineMeasure) :
    sceBanachTerm ht₀ u₀ 1 = sceVolterra ht₀ (sceBanachOp (sceConst t₀ u₀)) :=
  banachAhpetmTerm_one _ _ _

/-- Recursive step $v_{n+1}^{\mathrm{CE}} = J(H_n(\mathrm{sceBanachOp}, v^{\mathrm{CE}}))$. -/
theorem sceBanachTerm_succ {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 sceHalfLineMeasure) (n : ℕ) :
    sceBanachTerm ht₀ u₀ (n + 1) =
      sceVolterra ht₀ (accelHePoly sceBanachOp (sceBanachTerm ht₀ u₀) n) :=
  banachAhpetmTerm_succ _ _ _ n

/-- $n$-term Banach-space AHPETM truncation $\Psi_n^{\mathrm{CE}} \in \mathrm{SCEBanach}(t_0)$. -/
noncomputable def sceBanachTrunc {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 sceHalfLineMeasure) :
    ℕ → SCEBanach t₀ := banachAhpetmTrunc (sceConst t₀ u₀) sceBanachOp (sceVolterra ht₀)

/-- Zeroth truncation $\Psi_0^{\mathrm{CE}} = u_0$. -/
@[simp, grind =] lemma sceBanachTrunc_zero {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (u₀ : Lp ℝ 1 sceHalfLineMeasure) : sceBanachTrunc ht₀ u₀ 0 = sceConst t₀ u₀ :=
  banachAhpetmTrunc_zero _ _ _

/-- Picard recurrence $\Psi_{n+1}^{\mathrm{CE}} = \tilde{\mathcal{N}}[\Psi_n^{\mathrm{CE}}]$. -/
theorem sceBanachTrunc_succ {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 sceHalfLineMeasure) (n : ℕ) :
    sceBanachTrunc ht₀ u₀ (n + 1) = sceTildeN ht₀ u₀ (sceBanachTrunc ht₀ u₀ n) :=
  banachAhpetmTrunc_succ _ _ _ n

/-- Second component identity $v_2^{\mathrm{CE}} = \Psi_2^{\mathrm{CE}} - \Psi_1^{\mathrm{CE}}$. -/
theorem sceBanachTerm_two_eq_sub {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (u₀ : Lp ℝ 1 sceHalfLineMeasure) :
    sceBanachTerm ht₀ u₀ 2 = sceBanachTrunc ht₀ u₀ 2 - sceBanachTrunc ht₀ u₀ 1 := by
  rw [sceBanachTerm_succ ht₀ u₀ 1, accelHePoly_succ_eq_sub, Finset.sum_range_succ,
    Finset.sum_range_one, sceBanachTerm_zero, sceBanachTerm_one, map_sub]
  have h1 : sceConst t₀ u₀ + sceVolterra ht₀ (sceBanachOp (sceConst t₀ u₀)) =
      sceBanachTrunc ht₀ u₀ 1 := by rw [sceBanachTrunc_succ, sceBanachTrunc_zero, sceTildeN]
  rw [h1, sceBanachTrunc_succ ht₀ u₀ 1, sceBanachTrunc_succ ht₀ u₀ 0, sceBanachTrunc_zero,
    sceTildeN, sceTildeN, add_sub_add_left_eq_sub]

/-! ### 4. Repaired Contraction and Convergence on `SCEBanach` -/

/-- `sceConst t₀ u₀` lies in `sceClosedBall t₀ (2 * L)` for $L = \|u_0\|(T + 1)$. -/
theorem sceConst_mem_sceClosedBall {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T)
    (u₀ : Lp ℝ 1 sceHalfLineMeasure) :
    sceConst t₀ u₀ ∈ sceClosedBall t₀ (2 * (‖u₀‖ * (T + 1))) := by
  rw [mem_sceClosedBall_iff, norm_sceConst ht₀]; nlinarith [norm_nonneg u₀]

/-- Invariance of `sceClosedBall t₀ (2 * L)` under `sceTildeN` when $\Delta = 6 t_0 L < 1$. -/
theorem mapsTo_sceTildeN_sceClosedBall {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T)
    (u₀ : Lp ℝ 1 sceHalfLineMeasure) (hΔ : 6 * t₀ * (‖u₀‖ * (T + 1)) < 1) :
    MapsTo (sceTildeN ht₀ u₀) (sceClosedBall t₀ (2 * (‖u₀‖ * (T + 1))))
      (sceClosedBall t₀ (2 * (‖u₀‖ * (T + 1)))) := by
  set L : ℝ := ‖u₀‖ * (T + 1)
  have hu₀_le : ‖u₀‖ ≤ L := by dsimp [L]; nlinarith [norm_nonneg u₀]
  intro u hu; rw [mem_sceClosedBall_iff] at hu ⊢
  calc ‖sceTildeN ht₀ u₀ u‖
    _ ≤ ‖u₀‖ + t₀ * ((3 / 2) * ‖u‖ ^ 2) := (norm_add_le _ _).trans (by
      rw [norm_sceConst ht₀]; exact add_le_add le_rfl ((norm_sceVolterra_le ht₀ _).trans
        (mul_le_mul_of_nonneg_left (norm_sceBanachOp_le u) ht₀)))
    _ ≤ ‖u₀‖ + t₀ * ((3 / 2) * (2 * L) ^ 2) := by gcongr
    _ ≤ L + 1 * L := by
      rw [show t₀ * ((3 / 2) * (2 * L) ^ 2) = (6 * t₀ * L) * L by ring]
      exact add_le_add hu₀_le (mul_le_mul_of_nonneg_right hΔ.le (by positivity))
    _ = 2 * L := by ring

/-- Contraction bound $\|\tilde{\mathcal{N}}[u] - \tilde{\mathcal{N}}[w]\| \le (6 t_0 L)\|u - w\|$
on `sceClosedBall t₀ (2 * L)`. -/
theorem norm_sceTildeN_sub_le_on_sceClosedBall {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    (u₀ : Lp ℝ 1 sceHalfLineMeasure) {u w : SCEBanach t₀}
    (hu : u ∈ sceClosedBall t₀ (2 * (‖u₀‖ * (T + 1))))
    (hw : w ∈ sceClosedBall t₀ (2 * (‖u₀‖ * (T + 1)))) :
    ‖sceTildeN ht₀ u₀ u - sceTildeN ht₀ u₀ w‖ ≤ (6 * t₀ * (‖u₀‖ * (T + 1))) * ‖u - w‖ := by
  rw [mem_sceClosedBall_iff] at hu hw
  rw [show sceTildeN ht₀ u₀ u - sceTildeN ht₀ u₀ w =
      sceVolterra ht₀ (sceBanachOp u - sceBanachOp w) by
    rw [sceTildeN, sceTildeN, add_sub_add_left_eq_sub, ← map_sub]]
  refine ((norm_sceVolterra_le ht₀ _).trans
    (mul_le_mul_of_nonneg_left (norm_sceBanachOp_sub_le u w) ht₀)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add hu hw) (by norm_num)) (norm_nonneg _)) ht₀).trans_eq (by ring)

/-- Repaired Banach-space convergence and geometric error bound for the constant-kernel
Smoluchowski coagulation AHPETM scheme on $D = \{u \in \mathrm{SCEBanach}(t_0) : \|u\| \le 2 L\}$
under $\Delta = 6 t_0 L < 1$ with $L = \|u_0\|(T + 1)$. -/
theorem sce_ahpetm_convergence {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T)
    (u₀ : Lp ℝ 1 sceHalfLineMeasure) (hΔ : 6 * t₀ * (‖u₀‖ * (T + 1)) < 1) :
    let L := ‖u₀‖ * (T + 1)
    let Δ := 6 * t₀ * L
    let D := sceClosedBall t₀ (2 * L)
    (∀ n : ℕ, sceBanachTrunc ht₀ u₀ n ∈ D) ∧
      ∃ u ∈ D, (sceTildeN ht₀ u₀ u = u) ∧ (∀ w ∈ D, sceTildeN ht₀ u₀ w = w → w = u) ∧
        Tendsto (sceBanachTrunc ht₀ u₀) atTop (𝓝 u) ∧
        ∀ m : ℕ, ‖u - sceBanachTrunc ht₀ u₀ m‖ ≤ Δ ^ m / (1 - Δ) * ‖sceBanachTerm ht₀ u₀ 1‖ :=
  banachAhpetm_convergence_on_closed (isClosed_sceClosedBall t₀ _)
    (sceConst_mem_sceClosedBall ht₀ hT u₀) (mapsTo_sceTildeN_sceClosedBall ht₀ hT u₀ hΔ)
    (by positivity) hΔ fun _ hu _ hw ↦ norm_sceTildeN_sub_le_on_sceClosedBall ht₀ u₀ hu hw

/-- Any fixed point $u = \tilde{\mathcal{N}}[u]$ satisfies the initial condition $u(0) = u_0$ and
solves the constant-kernel Smoluchowski ODE $\frac{\mathrm{d}}{\mathrm{d}t}\tilde{u}(t) =
Q(1, u(t))$ on $(0, t_0)$. -/
theorem hasDerivAt_sceExtend_of_fixedPoint {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {u₀ : Lp ℝ 1 sceHalfLineMeasure} {u : SCEBanach t₀} (hfix : sceTildeN ht₀ u₀ u = u) :
    u ⟨0, left_mem_Icc.mpr ht₀⟩ = u₀ ∧
      ∀ (t : ℝ) (ht : t ∈ Ioo 0 t₀),
        HasDerivAt (sceExtend ht₀ u) (sceLpOp (u ⟨t, ⟨ht.1.le, ht.2.le⟩⟩)) t := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · exact Eq.symm (by
      simpa [sceTildeN_apply, sceVolterra_apply,
        ElzakiTransform.volterraIntegral_eq_intervalIntegral _ le_rfl] using
        DFunLike.congr_fun hfix ⟨0, left_mem_Icc.mpr ht₀⟩)
  · have hf := continuous_sceExtend ht₀ (sceBanachOp u)
    have hderiv := (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_add u₀
    rw [← sceBanachOp_apply u ⟨t, ⟨ht.1.le, ht.2.le⟩⟩,
      ← sceExtend_of_mem ht₀ (sceBanachOp u) ⟨ht.1.le, ht.2.le⟩]
    refine hderiv.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ?_)
    rw [sceExtend_of_mem ht₀ u ⟨hs.1.le, hs.2.le⟩,
      ← DFunLike.congr_fun hfix ⟨s, ⟨hs.1.le, hs.2.le⟩⟩, sceTildeN_apply, sceVolterra_apply,
      ElzakiTransform.volterraIntegral_eq_intervalIntegral _ hs.1.le]

/-! ### 5. Exponential Benchmark Instantiation and Literal-$\Delta$ Counterexample -/

/-- Integrability of $x \mapsto \mathrm{e}^{-x}$ with respect to `sceHalfLineMeasure`. -/
theorem integrable_sceExp_halfLine : Integrable (fun x : ℝ ↦ Real.exp (-x)) sceHalfLineMeasure := by
  simpa [sceHalfLineMeasure_def, IntegrableOn] using
    integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0

/-- Benchmark initial density $u_0(x) = \mathrm{e}^{-x}$ in $L^1((0, \infty))$. -/
noncomputable def sceExpInit : Lp ℝ 1 sceHalfLineMeasure :=
  (memLp_one_iff_integrable.mpr integrable_sceExp_halfLine).toLp fun x ↦ Real.exp (-x)

/-- Zeroth moment $\int_0^\infty \mathrm{sceExpInit}(x)\,\mathrm{d}x = 1$. -/
@[simp] theorem integralCLM_sceExpInit : L1.integralCLM sceExpInit = 1 := by
  rw [← L1.integral_eq, L1.integral_eq_integral, sceExpInit,
    integral_congr_ae (MemLp.coeFn_toLp _), sceHalfLineMeasure_def,
    show (fun x : ℝ ↦ Real.exp (-x)) = fun x : ℝ ↦ x ^ (0 : ℕ) * Real.exp (-(1 * x)) from
      funext fun _ ↦ by simp, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 one_pos]; norm_num

/-- $L^1((0, \infty))$ norm $\|\mathrm{sceExpInit}\| = 1$. -/
@[simp] theorem norm_sceExpInit : ‖sceExpInit‖ = 1 := by
  have h := integralCLM_sceExpInit
  rw [← L1.integral_eq, L1.integral_eq_integral, sceExpInit,
    integral_congr_ae (MemLp.coeFn_toLp _), sceHalfLineMeasure_def] at h
  rw [sceExpInit, norm_toLp_sceHalfLineMeasure, show (fun x : ℝ ↦ |Real.exp (-x)|) =
    fun x ↦ Real.exp (-x) from funext fun _ ↦ abs_of_pos (Real.exp_pos _), h]

/-- Intended-domain instantiation of `sce_ahpetm_convergence` on `sceExpInit` at $t_0 = 1 / 20$
and $T = 1$ ($L = 2$, $\Delta = 3 / 5 < 1$). -/
theorem sce_ahpetm_convergence_sceExpInit :
    ∃ u ∈ sceClosedBall (1 / 20) 4,
      sceTildeN (by norm_num : (0 : ℝ) ≤ 1 / 20) sceExpInit u = u ∧
      Tendsto (sceBanachTrunc (by norm_num : (0 : ℝ) ≤ 1 / 20) sceExpInit) atTop (𝓝 u) ∧
      ∀ m : ℕ, ‖u - sceBanachTrunc (by norm_num : (0 : ℝ) ≤ 1 / 20) sceExpInit m‖ ≤
        (3 / 5 : ℝ) ^ m / (2 / 5) *
          ‖sceBanachTerm (by norm_num : (0 : ℝ) ≤ 1 / 20) sceExpInit 1‖ := by
  have hΔ : 6 * (1 / 20 : ℝ) * (‖sceExpInit‖ * ((1 : ℝ) + 1)) < 1 := by simp; norm_num
  obtain ⟨_, u, huD, hfix, _, htend, herr⟩ :=
    sce_ahpetm_convergence (t₀ := 1 / 20) (T := 1) (by norm_num) (by norm_num) sceExpInit hΔ
  rw [norm_sceExpInit] at huD herr
  exact ⟨u, by convert huD using 2; norm_num, hfix, htend,
    fun m ↦ by convert herr m using 2; norm_num⟩

/-- Literal contraction parameter $\Delta_{\mathrm{lit}} = t_0^2 \mathrm{e}^{2 t_0 L}
(\|u_0\| + 2 t_0 L^2 + 2 t_0 L)$ printed in `arXiv:2301.03215v1`, where $L = \|u_0\|(T + 1)$. -/
noncomputable def sceLiteralDelta (t₀ T : ℝ) (u₀ : Lp ℝ 1 sceHalfLineMeasure) : ℝ :=
  let L := ‖u₀‖ * (T + 1)
  t₀ ^ 2 * Real.exp (2 * t₀ * L) * (‖u₀‖ + 2 * t₀ * L ^ 2 + 2 * t₀ * L)

/-- Unfolding of `sceLiteralDelta`. -/
@[simp] lemma sceLiteralDelta_apply (t₀ T : ℝ) (u₀ : Lp ℝ 1 sceHalfLineMeasure) :
    sceLiteralDelta t₀ T u₀ = t₀ ^ 2 * Real.exp (2 * t₀ * (‖u₀‖ * (T + 1))) *
      (‖u₀‖ + 2 * t₀ * (‖u₀‖ * (T + 1)) ^ 2 + 2 * t₀ * (‖u₀‖ * (T + 1))) := rfl

private lemma integralCLM_sceBanachTerm_two_sceExpInit {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (t : Icc (0 : ℝ) t₀) :
    L1.integralCLM (sceBanachTerm ht₀ sceExpInit 2 t) = t.1 ^ 2 / 4 - t.1 ^ 3 / 24 := by
  have htrunc1 : ∀ r : Icc (0 : ℝ) t₀,
      L1.integralCLM (sceBanachTrunc ht₀ sceExpInit 1 r) = 1 - r.1 / 2 := fun r ↦ by
    rw [sceBanachTrunc_succ, sceTildeN_apply, map_add, integralCLM_sceExpInit,
      integralCLM_sceVolterra_apply, show (fun s : ℝ ↦
        L1.integralCLM (sceExtend ht₀ (sceBanachOp (sceBanachTrunc ht₀ sceExpInit 0)) s)) =
        fun _ ↦ -(1 / 2 : ℝ) from funext fun _ ↦ by simp [sceExtend_apply, integralCLM_sceLpOp],
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have htrunc2 : L1.integralCLM (sceBanachTrunc ht₀ sceExpInit 2 t) =
      1 - t.1 / 2 + t.1 ^ 2 / 4 - t.1 ^ 3 / 24 := by
    rw [sceBanachTrunc_succ, sceTildeN_apply, map_add, integralCLM_sceExpInit,
      integralCLM_sceVolterra_apply]
    have hcongr : EqOn (fun s ↦ L1.integralCLM
        (sceExtend ht₀ (sceBanachOp (sceBanachTrunc ht₀ sceExpInit 1)) s))
        (fun s ↦ -(1 / 2) * (1 - s / 2) ^ 2) (uIcc 0 t.1) := fun s hs ↦ by
      dsimp only; rw [uIcc_of_le t.2.1] at hs
      have hs_mem : s ∈ Icc (0 : ℝ) t₀ := ⟨hs.1, hs.2.trans t.2.2⟩
      rw [sceExtend_of_mem ht₀ _ hs_mem, sceBanachOp_apply, integralCLM_sceLpOp,
        htrunc1 ⟨s, hs_mem⟩]
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun s ↦ -s / 2 + s ^ 2 / 4 - s ^ 3 / 24
    have hderiv : ∀ s ∈ uIcc 0 t.1, HasDerivAt F (-(1 / 2) * (1 - s / 2) ^ 2) s := fun s _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ -x / 2) (-1 / 2) s := by
        simpa [neg_div] using (hasDerivAt_id s).neg.div_const 2
      convert (hd1.add ((hasDerivAt_pow 2 s).div_const 4)).sub
        ((hasDerivAt_pow 3 s).div_const 24) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun s : ℝ ↦ -(1 / 2) * (1 - s / 2) ^ 2).intervalIntegrable
        0 t.1)]; dsimp [F]; ring
  rw [sceBanachTerm_two_eq_sub, ContinuousMap.sub_apply, map_sub, htrunc2, htrunc1 t]; ring

/-- Counterexample to the literal $t_0^2$-prefactor error bound in `arXiv:2301.03215v1` on the
exponential benchmark $u_0(x) = \mathrm{e}^{-x}$ at $t_0 = 10^{-4}$ and $T = 1$: the literal
condition $0 < \Delta_{\mathrm{lit}} < 1$ holds and $\Psi_n^{\mathrm{CE}} \to u$ in
`SCEBanach (1 / 10000)`, yet $\|u - \Psi_1^{\mathrm{CE}}\|$ strictly exceeds
$\frac{\Delta_{\mathrm{lit}}^1}{1 - \Delta_{\mathrm{lit}}}\|v_1^{\mathrm{CE}}\|$. -/
theorem sce_tm0_literal_delta_counterexample :
    let t₀ : ℝ := 1 / 10000
    let ht₀ : 0 ≤ t₀ := by norm_num
    let T : ℝ := 1
    let L : ℝ := ‖sceExpInit‖ * (T + 1)
    let Δ_lit : ℝ := sceLiteralDelta t₀ T sceExpInit
    0 < Δ_lit ∧ Δ_lit < 1 ∧
      ∃ u ∈ sceClosedBall t₀ (2 * L),
        sceTildeN ht₀ sceExpInit u = u ∧
        (∀ w ∈ sceClosedBall t₀ (2 * L), sceTildeN ht₀ sceExpInit w = w → w = u) ∧
        Tendsto (sceBanachTrunc ht₀ sceExpInit) atTop (𝓝 u) ∧
        Δ_lit ^ 1 / (1 - Δ_lit) * ‖sceBanachTerm ht₀ sceExpInit 1‖ <
          ‖u - sceBanachTrunc ht₀ sceExpInit 1‖ := by
  dsimp only
  set t₀ : ℝ := 1 / 10000
  have ht₀ : 0 ≤ t₀ := by norm_num [t₀]
  set T : ℝ := 1
  have hL : ‖sceExpInit‖ * (T + 1) = 2 := by rw [norm_sceExpInit]; norm_num [T]
  set Δ_lit : ℝ := sceLiteralDelta t₀ T sceExpInit
  have hexp_lt : Real.exp (1 / 2500 : ℝ) < 2 := by
    have hprod : Real.exp (-(1 / 2500 : ℝ)) * Real.exp (1 / 2500 : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.add_one_le_exp (-(1 / 2500 : ℝ)), Real.exp_pos (1 / 2500 : ℝ)]
  have hΔ_lit_pos : 0 < Δ_lit := by
    dsimp [Δ_lit, sceLiteralDelta]; rw [hL, norm_sceExpInit]; positivity
  have hΔ_lit_ub : Δ_lit < 1 / 25000000 := by
    dsimp [Δ_lit, sceLiteralDelta]
    rw [hL, norm_sceExpInit, show 2 * t₀ * 2 = (1 / 2500 : ℝ) by norm_num [t₀]]
    norm_num [t₀]; linarith
  have hΔ_rep : 6 * t₀ * (‖sceExpInit‖ * (T + 1)) < 1 := by rw [hL]; norm_num [t₀]
  obtain ⟨_, u, huD, hfix, huniq, htend, herr⟩ :=
    sce_ahpetm_convergence ht₀ (by norm_num [T]) sceExpInit hΔ_rep
  refine ⟨hΔ_lit_pos, by linarith, u, huD, hfix, huniq, htend, ?_⟩
  have hv1_ub : ‖sceBanachTerm ht₀ sceExpInit 1‖ ≤ 3 / 20000 := by
    rw [sceBanachTerm_one]
    refine ((norm_sceVolterra_le ht₀ _).trans
      (mul_le_mul_of_nonneg_left (norm_sceBanachOp_le _) ht₀)).trans_eq ?_
    rw [norm_sceConst ht₀, norm_sceExpInit]; norm_num [t₀]
  have herr2 : ‖u - sceBanachTrunc ht₀ sceExpInit 2‖ < 1 / 1000000000 := by
    have h2 := herr 2; rw [hL] at h2
    have hcoeff : (6 * t₀ * 2) ^ 2 / (1 - 6 * t₀ * 2) ≤ (2 / 1000000 : ℝ) := by norm_num [t₀]
    linarith [mul_le_mul hcoeff hv1_ub (norm_nonneg _) (by norm_num)]
  have hv2_lb : (2 / 1000000000 : ℝ) < ‖sceBanachTerm ht₀ sceExpInit 2‖ := by
    let tend : Icc (0 : ℝ) t₀ := ⟨t₀, right_mem_Icc.mpr ht₀⟩
    have hm_le : |L1.integralCLM (sceBanachTerm ht₀ sceExpInit 2 tend)| ≤
        ‖sceBanachTerm ht₀ sceExpInit 2 tend‖ := by
      rw [← L1.integral_eq, L1.integral_eq_integral, norm_sceLp_eq_setIntegral_abs]
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (sceBanachTerm ht₀ sceExpInit 2 tend : ℝ → ℝ)
    have hval : (2 / 1000000000 : ℝ) < |L1.integralCLM (sceBanachTerm ht₀ sceExpInit 2 tend)| := by
      rw [integralCLM_sceBanachTerm_two_sceExpInit ht₀ tend]
      change (2 / 1000000000 : ℝ) < |t₀ ^ 2 / 4 - t₀ ^ 3 / 24|; norm_num [t₀]
    exact hval.trans_le (hm_le.trans (ContinuousMap.norm_coe_le_norm _ tend))
  have herr1_lb : (1 / 1000000000 : ℝ) < ‖u - sceBanachTrunc ht₀ sceExpInit 1‖ := by
    have hid : sceBanachTerm ht₀ sceExpInit 2 =
        (u - sceBanachTrunc ht₀ sceExpInit 1) - (u - sceBanachTrunc ht₀ sceExpInit 2) := by
      rw [sceBanachTerm_two_eq_sub]; abel
    linarith [hid ▸ norm_sub_le (u - sceBanachTrunc ht₀ sceExpInit 1)
      (u - sceBanachTrunc ht₀ sceExpInit 2)]
  have hdiv : Δ_lit ^ 1 / (1 - Δ_lit) ≤ 2 / 25000000 := by
    rw [pow_one, div_le_iff₀ (by linarith)]; nlinarith
  linarith [mul_le_mul hdiv hv1_ub (norm_nonneg _) (by norm_num)]

/-- For every $t_0 > 0$ and $u_0 \in L^1((0, \infty))$, the Smoluchowski Picard operator
$\tilde{\mathcal{N}}$ is not globally contractive on $\mathrm{SCEBanach}(t_0)$. -/
theorem sce_tildeN_not_globally_contractive {t₀ : ℝ} (ht₀ : 0 < t₀)
    (u₀ : Lp ℝ 1 sceHalfLineMeasure) :
    ¬ ∃ δ < (1 : ℝ), ∀ u w : SCEBanach t₀,
      ‖sceTildeN ht₀.le u₀ u - sceTildeN ht₀.le u₀ w‖ ≤ δ * ‖u - w‖ := by
  rintro ⟨δ, hδ, hlip⟩
  let α : ℝ := 2 / t₀ + 2
  have hα : 0 < α := by positivity
  have ht₀α : t₀ * α = 2 + 2 * t₀ := by dsimp [α]; rw [mul_add, mul_div_cancel₀ _ ht₀.ne']; ring
  let u : SCEBanach t₀ := sceConst t₀ (α • sceExpInit)
  have h0 : sceBanachOp (0 : SCEBanach t₀) = 0 := by
    ext1 t; rw [ContinuousMap.zero_apply, ← norm_le_zero_iff]; simpa using norm_sceLpOp_le 0
  let tend : Icc (0 : ℝ) t₀ := ⟨t₀, right_mem_Icc.mpr ht₀.le⟩
  have hm_le : |L1.integralCLM (sceVolterra ht₀.le (sceBanachOp u) tend)| ≤
      ‖sceVolterra ht₀.le (sceBanachOp u)‖ := by
    refine le_trans ?_ (ContinuousMap.norm_coe_le_norm _ tend)
    rw [← L1.integral_eq, L1.integral_eq_integral, norm_sceLp_eq_setIntegral_abs]
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (sceVolterra ht₀.le (sceBanachOp u) tend : ℝ → ℝ)
  rw [integralCLM_sceVolterra_apply,
    show (fun s : ℝ ↦ L1.integralCLM (sceExtend ht₀.le (sceBanachOp u) s)) =
      fun _ ↦ -(1 / 2) * α ^ 2 from funext fun _ ↦ by
        simp [u, sceExtend_apply, integralCLM_sceLpOp],
    intervalIntegral.integral_const, smul_eq_mul,
      abs_of_nonpos (by nlinarith [sq_nonneg α])] at hm_le
  have h1 : ‖sceVolterra ht₀.le (sceBanachOp u)‖ ≤ δ * α := by
    simpa [u, sceTildeN, h0, norm_sceConst ht₀.le, norm_smul, abs_of_pos hα] using hlip u 0
  nlinarith [show (1 / 2) * t₀ * α ^ 2 = (1 + t₀) * α by linear_combination (1 / 2) * α * ht₀α]

end Papers.arxiv_2301_03215
