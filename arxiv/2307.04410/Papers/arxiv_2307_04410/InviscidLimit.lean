module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C. Berselli, Stefanos Georgiadis,
   "Three results on the Energy conservation for the 3D Euler equations", arXiv:2307.04410,
   https://arxiv.org/abs/2307.04410, DOI: https://doi.org/10.1007/s00030-024-00924-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04410.EnergyConservationBesov
public import Papers.arxiv_2307_04410.EnergyConservationSobolev
public import Papers.arxiv_2307_04410.InviscidLimitTransfer

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Inviscid Limit from 3D Leray–Hopf Navier–Stokes to Energy-Conserving Euler

Formalizes Theorem 3 (`thm:3`) of Berselli and Georgiadis in both the Besov setting
($L^{1/\alpha}(0, T; B^\beta_{2/(1-\alpha), \infty}(\mathbb{T}^3))$ with
$1/3 < \alpha < \beta < 1$) and the Sobolev gradient setting ($L^r(0, T; W^{1,q}(\mathbb{T}^3))$
with $q > 2$ and $r > 5q / (5q - 6)$).

In both regimes, uniform-in-viscosity bounds together with the $L^\infty(0, T; H)$ energy bound
(already valid for any initial datum $v_0 \in H$, strictly strengthening the paper's
$v_0 \in H \cap B^\beta_{2/(1-\alpha),\infty}$ and $v_0 \in H \cap W^{1,q}$ assumptions) yield
uniform mollifier equiconvergence in $L^2((0, T) \times \mathbb{T}^3)$ and vanishing uniform
commutator envelopes, whence `lerayHopf_inviscid_limit_of_equiconvergence` produces a subsequence
converging strongly in $L^2((0, T) \times \mathbb{T}^3)$ and $L^p(0, T; H)$ for all
$1 \le p < \infty$ to a weak Euler solution conserving kinetic energy almost everywhere (and
everywhere on $[0, T]$ on its weakly continuous representative).

## Source correspondence

* Section 1 & Section 4 (`main.tex`, lines 218–238 and 718–804):
  * Besov inviscid limit (, part 1): `inviscid_limit_besov`,
    `inviscid_limit_besov_family`.
  * Sobolev inviscid limit (, part 2): `inviscid_limit_sobolev`,
    `inviscid_limit_sobolev_family`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Measurability and Uniform Mollifier Equiconvergence -/

private lemma qmp_mollify_slice {T : ℝ} :
    QuasiMeasurePreserving (fun r : (ℝ × Torus3) × Torus3 ↦ (r.1.1, r.2))
      (((volume.restrict (Set.Ioo 0 T)).prod μT).prod μT)
      ((volume.restrict (Set.Ioo 0 T)).prod μT) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hm : Measurable (fun r : (ℝ × Torus3) × Torus3 ↦ (r.1.1, r.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm)]
  have hpre (r : ℝ × Torus3) :
      μT (Prod.mk r ⁻¹' ((fun q : (ℝ × Torus3) × Torus3 ↦ (q.1.1, q.2)) ⁻¹' s)) =
        μT (Prod.mk r.1 ⁻¹' s) := rfl
  simp_rw [hpre]
  rw [Measure.prod_apply hs] at hμs
  have hae1 : (fun t : ℝ ↦ μT (Prod.mk t ⁻¹' s)) =ᵐ[μI] 0 :=
    (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hs).aemeasurable).1 hμs
  exact (lintegral_congr_ae
    ((Measure.quasiMeasurePreserving_fst (μ := μI) (ν := μT)).ae hae1)).trans lintegral_zero

private lemma aestronglyMeasurable_mollify_prod {T : ℝ} {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → Torus3 → Vec3}
    (hw : AEStronglyMeasurable (Function.uncurry w)
      ((volume.restrict (Set.Ioo 0 T)).prod μT)) :
    AEStronglyMeasurable (fun q : ℝ × Torus3 ↦ periodicMollify ρ ε (w q.1) q.2)
      ((volume.restrict (Set.Ioo 0 T)).prod μT) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hK : Continuous (periodizedKernel ρ ε) :=
    (isSmoothTorus_periodizedKernel hρ hε0 hε1).continuous
  let F : (ℝ × Torus3) → Torus3 → Vec3 :=
    fun q y ↦ periodizedKernel ρ ε (q.2 - y) • w q.1 y
  have hF : AEStronglyMeasurable (Function.uncurry F) ((μI.prod μT).prod μT) :=
    (hK.comp (continuous_fst.snd.sub continuous_snd)).aestronglyMeasurable.smul
      (hw.comp_quasiMeasurePreserving qmp_mollify_slice)
  refine hF.integral_prod_right'.congr (Eventually.of_forall fun q ↦ ?_)
  exact (periodicMollify_eq_torusIntegral_sub hρ hε0 hε1 (w q.1) q.2).symm

private lemma eLpNorm_diff_two_le_of_l2 {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {ε C₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC₀ : 0 ≤ C₀)
    {u : Torus3 → Vec3} (hu : MemLp u 2 μT) (hbd : ∫ z, ‖u z‖ ^ 2 ∂μT ≤ C₀) :
    eLpNorm (fun z ↦ u z - periodicMollify ρ ε u z) 2 μT ≤
      ENNReal.ofReal (2 * Real.sqrt C₀) := by
  have hsq : eLpNorm u 2 μT ≤ ENNReal.ofReal (Real.sqrt C₀) := by
    have hp : eLpNorm u 2 μT ^ (2 : ℝ) ≤ ENNReal.ofReal C₀ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hu.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
        one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
        show ∫⁻ z, ‖u z‖ₑ ^ (2 : ℝ) ∂μT = ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2) ∂μT from
          lintegral_congr fun z ↦ by
            rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)],
        ← ofReal_integral_eq_lintegral_ofReal (hu.integrable_norm_pow two_ne_zero)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hbd
    have hp2 := ENNReal.rpow_le_rpow hp (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hC₀ (by positivity), ← Real.sqrt_eq_rpow] at hp2
  have hm : eLpNorm (periodicMollify ρ ε u) 2 μT ≤ eLpNorm u 2 μT :=
    eLpNorm_periodicMollify_le_self hρ hε0 hε1 one_le_two hu.aestronglyMeasurable
  calc eLpNorm (fun z ↦ u z - periodicMollify ρ ε u z) 2 μT
      ≤ eLpNorm u 2 μT + eLpNorm (periodicMollify ρ ε u) 2 μT := eLpNorm_sub_le one_le_two
    _ ≤ ENNReal.ofReal (Real.sqrt C₀) + ENNReal.ofReal (Real.sqrt C₀) :=
        add_le_add hsq (hm.trans hsq)
    _ = ENNReal.ofReal (2 * Real.sqrt C₀) := by
        rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
        congr 1; ring

private lemma equiconvergence_of_slice_rpow_bound
    {T : ℝ} (M₀ C_sp γ r₀ r_full B : ℝ) (hT : 0 < T) (hM₀ : 0 ≤ M₀) (hC_sp : 0 ≤ C_sp)
    (hγ : 0 < γ) (hr₀1 : 1 < r₀) (hr₀2 : r₀ ≤ 2) (hr_le : r₀ ≤ r_full) (hB : 0 ≤ B)
    {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {v : ℕ → ℝ → Torus3 → Vec3}
    (hv_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (v n))
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hv_l2 : ∀ n, ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), MemLp (v n s) 2 μT)
    (g : ℕ → ℝ → ℝ) (hg_nn : ∀ n s, 0 ≤ g n s)
    (hg_lp : ∀ n, MemLp (g n) (ENNReal.ofReal r_full) (volume.restrict (Set.Ioo 0 T)))
    (hg_bd : ∀ n, (eLpNorm (g n) (ENNReal.ofReal r_full)
      (volume.restrict (Set.Ioo 0 T))).toReal ≤ B)
    (hd_l2 : ∀ n {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (fun z ↦ v n s z - periodicMollify ρ ε (v n s) z) 2 μT ≤ ENNReal.ofReal M₀)
    (hd_r : ∀ n {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (fun z ↦ v n s z - periodicMollify ρ ε (v n s) z) 2 μT ≤
        ENNReal.ofReal (C_sp * ε ^ γ * g n s)) :
    ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∀ n : ℕ,
      eLpNorm (fun p : ℝ × Torus3 ↦
        v n p.1 p.2 - periodicMollify ρ (1 / ((k : ℝ) + 1)) (v n p.1) p.2) 2
        ((volume.restrict (Set.Ioo 0 T)).prod μT) ≤ ENNReal.ofReal η := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hr₀0 : 0 < r₀ := zero_lt_one.trans hr₀1
  have hr_full0 : 0 < r_full := hr₀0.trans_le hr_le
  have h2r : 0 ≤ 2 - r₀ := sub_nonneg.2 hr₀2
  let C_env : ℝ := M₀ ^ (2 - r₀) * C_sp ^ r₀ * (B ^ r₀ * T ^ (1 - r₀ / r_full))
  have hC_env : 0 ≤ C_env := by positivity
  let C_root : ℝ := Real.sqrt C_env
  have hexp_pos : 0 < γ * r₀ / 2 := div_pos (mul_pos hγ hr₀0) two_pos
  have htend : Tendsto (fun k : ℕ ↦ C_root * (1 / ((k : ℝ) + 1)) ^ (γ * r₀ / 2))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ (γ * r₀ / 2)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (γ * r₀ / 2)
        (Or.inr hexp_pos.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.zero_rpow hexp_pos.ne'] at h
    have h1 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun k ↦ mem_Ioi.2 (by positivity)⟩
    simpa only [Function.comp_def, mul_zero] using (h0.comp h1).const_mul C_root
  intro η hη
  obtain ⟨k, hk⟩ := eventually_atTop.1 (htend (gt_mem_nhds hη))
  refine ⟨k, fun n ↦ ?_⟩
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg _])
  let d : ℝ → Torus3 → Vec3 := fun s z ↦ v n s z - periodicMollify ρ ε (v n s) z
  have hdm : AEStronglyMeasurable (Function.uncurry d) (μI.prod μT) :=
    (hv_meas n).sub (aestronglyMeasurable_mollify_prod hρ hε0 hε1 (hv_meas n))
  have hg_r₀_bd : ∫⁻ s, ‖g n s‖ₑ ^ r₀ ∂μI ≤ ENNReal.ofReal (B ^ r₀ * T ^ (1 - r₀ / r_full)) := by
    have h1 : (ENNReal.ofReal r₀) ≤ ENNReal.ofReal r_full := ENNReal.ofReal_le_ofReal hr_le
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1 (hg_lp n).aestronglyMeasurable
    have hgr₀ : MemLp (g n) (ENNReal.ofReal r₀) μI := (hg_lp n).mono_exponent h1
    rw [ENNReal.toReal_ofReal hr₀0.le, ENNReal.toReal_ofReal hr_full0.le,
      show μI Set.univ = ENNReal.ofReal T by
        rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]] at hle
    have hgn_le : eLpNorm (g n) (ENNReal.ofReal r_full) μI ≤ ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_toReal (hg_lp n).eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (hg_bd n)
    have hmul_le : eLpNorm (g n) (ENNReal.ofReal r₀) μI ≤
        ENNReal.ofReal B * ENNReal.ofReal T ^ (1 / r₀ - 1 / r_full) :=
      hle.trans (mul_le_mul_of_nonneg_right hgn_le bot_le)
    have hpow := ENNReal.rpow_le_rpow hmul_le hr₀0.le
    have hlhs : eLpNorm (g n) (ENNReal.ofReal r₀) μI ^ r₀ = ∫⁻ s, ‖g n s‖ₑ ^ r₀ ∂μI := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr₀0).ne'
        ENNReal.ofReal_ne_top hgr₀.aestronglyMeasurable, ENNReal.toReal_ofReal hr₀0.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hr₀0.ne', ENNReal.rpow_one]
    have hrhs : (ENNReal.ofReal B * ENNReal.ofReal T ^ (1 / r₀ - 1 / r_full)) ^ r₀ =
        ENNReal.ofReal (B ^ r₀ * T ^ (1 - r₀ / r_full)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr₀0.le, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_nonneg hB hr₀0.le,
        ENNReal.ofReal_rpow_of_pos hT, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB _)]
      congr 2; field_simp [hr₀0.ne', hr_full0.ne']
    exact hlhs ▸ hrhs ▸ hpow
  have hslice_le : ∀ᵐ s ∂μI, eLpNorm (d s) 2 μT ^ (2 : ℝ) ≤
      ENNReal.ofReal (M₀ ^ (2 - r₀) * (C_sp * ε ^ γ) ^ r₀) * ‖g n s‖ₑ ^ r₀ := by
    filter_upwards [hd_l2 n hε0 hε1, hd_r n hε0 hε1] with s hs_l2 hs_r
    have hsplit : eLpNorm (d s) 2 μT ^ (2 : ℝ) =
        eLpNorm (d s) 2 μT ^ (2 - r₀) * eLpNorm (d s) 2 μT ^ r₀ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ h2r hr₀0.le]
      congr 1; ring
    rw [hsplit]
    have h1 : eLpNorm (d s) 2 μT ^ (2 - r₀) ≤ ENNReal.ofReal (M₀ ^ (2 - r₀)) := by
      have hp := ENNReal.rpow_le_rpow hs_l2 h2r
      rwa [ENNReal.ofReal_rpow_of_nonneg hM₀ h2r] at hp
    have h2 : eLpNorm (d s) 2 μT ^ r₀ ≤
        ENNReal.ofReal ((C_sp * ε ^ γ) ^ r₀) * ‖g n s‖ₑ ^ r₀ := by
      have hp := ENNReal.rpow_le_rpow hs_r hr₀0.le
      rw [ENNReal.ofReal_mul (mul_nonneg hC_sp (Real.rpow_nonneg hε0.le _)),
        ENNReal.mul_rpow_of_nonneg _ _ hr₀0.le,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_sp (Real.rpow_nonneg hε0.le _)) hr₀0.le,
        ← Real.eNorm_of_nonneg (hg_nn n s)] at hp
      exact hp
    refine (mul_le_mul' h1 h2).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hM₀ _)]
  have hprod_sq : eLpNorm (Function.uncurry d) 2 (μI.prod μT) ^ (2 : ℝ) ≤
      ENNReal.ofReal (C_env * ε ^ (γ * r₀)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hdm,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
      lintegral_prod _ (hdm.eNorm.pow_const (2 : ℝ))]
    have hslice_eq : ∀ᵐ s ∂μI, (∫⁻ z : Torus3, ‖d s z‖ₑ ^ (2 : ℝ) ∂μT) =
        eLpNorm (d s) 2 μT ^ (2 : ℝ) := by
      filter_upwards [hv_l2 n] with s hs2
      have hdm_s : AEStronglyMeasurable (d s) μT :=
        hs2.aestronglyMeasurable.sub
          (isSmoothTorus_periodicMollify hρ hε0
            (hs2.mono_exponent one_le_two)).continuous.aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hdm_s,
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
    calc ∫⁻ s, ∫⁻ z, ‖d s z‖ₑ ^ (2 : ℝ) ∂μT ∂μI
        ≤ ∫⁻ s, ENNReal.ofReal (M₀ ^ (2 - r₀) * (C_sp * ε ^ γ) ^ r₀) * ‖g n s‖ₑ ^ r₀ ∂μI :=
          lintegral_mono_ae (hslice_eq.mp (hslice_le.mono fun s h1 h2 ↦ h2 ▸ h1))
      _ = ENNReal.ofReal (M₀ ^ (2 - r₀) * (C_sp * ε ^ γ) ^ r₀) * ∫⁻ s, ‖g n s‖ₑ ^ r₀ ∂μI :=
          lintegral_const_mul'' _ ((hg_lp n).aestronglyMeasurable.eNorm.pow_const r₀)
      _ ≤ ENNReal.ofReal (M₀ ^ (2 - r₀) * (C_sp * ε ^ γ) ^ r₀) *
            ENNReal.ofReal (B ^ r₀ * T ^ (1 - r₀ / r_full)) :=
          mul_le_mul_of_nonneg_left hg_r₀_bd bot_le
      _ = ENNReal.ofReal (C_env * ε ^ (γ * r₀)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hM₀ _)
            (Real.rpow_nonneg (mul_nonneg hC_sp (Real.rpow_nonneg hε0.le _)) _))]
          congr 1; dsimp only [C_env]
          rw [Real.mul_rpow hC_sp (Real.rpow_nonneg hε0.le _), ← Real.rpow_mul hε0.le]
          ring
  have hprod_le : eLpNorm (Function.uncurry d) 2 (μI.prod μT) ≤
      ENNReal.ofReal (C_root * ε ^ (γ * r₀ / 2)) := by
    have hpow := ENNReal.rpow_le_rpow hprod_sq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_env (Real.rpow_nonneg hε0.le _))
        (by positivity)] at hpow
    refine hpow.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [Real.mul_rpow hC_env (Real.rpow_nonneg hε0.le _), ← Real.sqrt_eq_rpow,
      ← Real.rpow_mul hε0.le, div_eq_mul_inv]
    dsimp only [C_root]; congr 2; ring
  refine hprod_le.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (hk k le_rfl).le

/-! ### 2. Inviscid Limit in Besov Spaces (Theorem 3, Part 1) -/

/-- **Theorem 3 (`thm:3`, Besov case)**: any sequence of Leray–Hopf Navier–Stokes weak solutions
with common initial datum $v_0 \in H$, vanishing viscosities $\nu_n \in (0, 1]$, $\nu_n \to 0$,
and uniform space-time Besov bound
$\|v_n\|_{L^{1/\alpha}(0, T; B^\beta_{2/(1-\alpha), \infty}(\mathbb{T}^3))} \le B$ with
$\frac{1}{3} < \alpha < \beta < 1$ converges along a subsequence strongly in
$L^2((0, T) \times \mathbb{T}^3)$ and $L^p(0, T; H)$ ($1 \le p < \infty$) to a weak Euler
solution conserving kinetic energy almost everywhere and everywhere on $[0, T]$ on its weakly
continuous representative.

(Note: $v_0 \in H$ already suffices without requiring $v_0 \in B^\beta_{2/(1-\alpha), \infty}$.) -/
theorem inviscid_limit_besov {T α β B : ℝ} (hT : 0 < T) (hα13 : 1 / 3 < α) (hαβ : α < β)
    (hβ1 : β < 1) {v₀ : Torus3 → Vec3} {νs : ℕ → ℝ} (hν_mem : ∀ n, νs n ∈ Set.Ioc (0 : ℝ) 1)
    (hν_tend : Tendsto νs atTop (𝓝 0)) {v : ℕ → ℝ → Torus3 → Vec3}
    (hv : ∀ n, IsLerayHopfWeakSolution T (νs n) v₀ (v n))
    (hv_besov : ∀ n, MemSpaceTimeBesov T (ENNReal.ofReal (1 / α))
      (ENNReal.ofReal (2 / (1 - α))) β (v n))
    (hv_norm : ∀ n, spaceTimeBesovNorm T (ENNReal.ofReal (1 / α))
      (ENNReal.ofReal (2 / (1 - α))) β (v n) ≤ B) :
    ∃ (φ : ℕ → ℕ) (v_lim : ℝ → Torus3 → Vec3),
      StrictMono φ ∧
      AEStronglyMeasurable (Function.uncurry v_lim)
        ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
      Tendsto (fun m ↦ eLpNorm (fun p : ℝ × Torus3 ↦
          v (φ m) p.1 p.2 - v_lim p.1 p.2) 2
          ((volume.restrict (Set.Ioo 0 T)).prod μT)) atTop (𝓝 0) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
        Tendsto (fun m ↦ eLpNorm (fun t ↦ Real.sqrt (∫ z, ‖v (φ m) t z - v_lim t z‖ ^ 2 ∂μT))
          p (volume.restrict (Set.Ioo 0 T))) atTop (𝓝 0)) ∧
      IsWeakEulerSolution T v₀ v_lim ∧
      ConservesKineticEnergy T v₀ v_lim ∧
      ∃ vtilde : ℝ → Torus3 → Vec3,
        vtilde 0 = v₀ ∧
        vtilde =ᵐ[volume.restrict (Set.Ioo 0 T)] v_lim ∧
        (∀ ψ : Torus3 → Vec3, IsSmoothDivFree ψ →
          ContinuousOn (fun t ↦ ∫ z, ⟪vtilde t z, ψ z⟫_ℝ ∂μT) (Set.Icc 0 T)) ∧
        ConservesKineticEnergyEverywhere T v₀ vtilde := by
  let ρ : Vec3 → ℝ := canonicalMollifier
  have hρ : IsRadialMollifier ρ := isRadialMollifier_canonicalMollifier
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let C₀ : ℝ := ∫ z, ‖v₀ z‖ ^ 2 ∂μT
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let M₀ : ℝ := 2 * Real.sqrt C₀
  have hM₀ : 0 ≤ M₀ := by positivity
  let q_r : ℝ := 2 / (1 - α)
  let q : ℝ≥0∞ := ENNReal.ofReal q_r
  have h2q_r : 2 ≤ q_r := by dsimp only [q_r]; rw [le_div_iff₀ (by linarith)]; linarith
  have h2q : (2 : ℝ≥0∞) ≤ q := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h2q_r
  have h1q : 1 ≤ q := le_trans one_le_two h2q
  let C_sp : ℝ := μT.real Set.univ ^ (1 / 2 - 1 / q_r)
  have hC_sp : 0 ≤ C_sp := Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
  have hB : 0 ≤ B := le_trans (by rw [spaceTimeBesovNorm_def]; exact ENNReal.toReal_nonneg)
    (hv_norm 0)
  have hv_ae_bd (n : ℕ) := lerayHopf_ae_l2_le (hν_mem n).1.le (hv n)
  have hq_toReal : q.toReal = q_r := ENNReal.toReal_ofReal (by positivity)
  have hq_exp : 0 ≤ 1 / 2 - 1 / q_r := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le two_pos h2q_r
  have hequi : ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∀ n : ℕ,
      eLpNorm (fun p : ℝ × Torus3 ↦
        v n p.1 p.2 - periodicMollify ρ (1 / ((k : ℝ) + 1)) (v n p.1) p.2) 2
        (μI.prod μT) ≤ ENNReal.ofReal η := by
    refine equiconvergence_of_slice_rpow_bound M₀ C_sp β (min (1 / α) 2) (1 / α) B hT hM₀
      hC_sp (by linarith : 0 < β)
      (lt_min (by rw [one_lt_div (by linarith)]; linarith) one_lt_two)
      (min_le_right _ _) (min_le_left _ _) hB hρ
      (fun n ↦ (isLerayHopfWeakSolution_iff.1 (hv n)).2.1)
      (fun n ↦ (hv_ae_bd n).mono fun _ h ↦ h.1.memLp)
      (fun n s ↦ torusBesovNorm q β (v n s)) (fun _ _ ↦ torusBesovNorm_nonneg _ _ _)
      (fun n ↦ (memSpaceTimeBesov_iff.1 (hv_besov n)).2.2)
      (fun n ↦ by simpa only [spaceTimeBesovNorm_def] using hv_norm n)
      (fun n {ε} hε0 hε1 ↦
        (hv_ae_bd n).mono fun _ ⟨hs_df, hs_bd⟩ ↦
          eLpNorm_diff_two_le_of_l2 hρ hε0 hε1 hC₀ hs_df.memLp hs_bd)
      (fun n {ε} hε0 _ ↦ ?_)
    filter_upwards [hv_ae_bd n, (memSpaceTimeBesov_iff.1 (hv_besov n)).2.1] with s
        ⟨hs_df, _⟩ hs_bes
    have hdm : AEStronglyMeasurable (fun z ↦ v n s z - periodicMollify ρ ε (v n s) z) μT :=
      hs_df.memLp.aestronglyMeasurable.sub
        (isSmoothTorus_periodicMollify hρ hε0
          (hs_df.memLp.mono_exponent one_le_two)).continuous.aestronglyMeasurable
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2q hdm
    rw [ENNReal.toReal_ofNat, hq_toReal, ← ENNReal.ofReal_toReal (measure_lt_top μT _).ne,
      ← Measure.real_def, ENNReal.ofReal_rpow_of_nonneg MeasureTheory.measureReal_nonneg hq_exp]
      at h1
    have h2 := eLpNorm_sub_periodicMollify_le_of_besov hρ hε0 h1q (by linarith) hs_bes
    refine (h1.trans (mul_le_mul_of_nonneg_right h2 bot_le)).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (besovSeminorm_nonneg _ _ _)
      (Real.rpow_nonneg hε0.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : besovSeminorm q β (v n s) ≤ torusBesovNorm q β (v n s) := by
      rw [torusBesovNorm_def]; exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    calc (besovSeminorm q β (v n s) * ε ^ β) * μT.real Set.univ ^ (1 / 2 - 1 / q_r)
        = C_sp * ε ^ β * besovSeminorm q β (v n s) := by dsimp only [C_sp]; ring
      _ ≤ C_sp * ε ^ β * torusBesovNorm q β (v n s) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hC_sp (Real.rpow_nonneg hε0.le _))
  obtain ⟨C_comm, hCc0, hCc⟩ := exists_const_abs_spaceTime_commutator_le hT hρ hα13 hαβ hβ1 C₀
  let Φ : ℝ → ℝ := fun ε ↦ C_comm * ε ^ ((β - α) / α) * B ^ (1 / α)
  have hΦ_tend : Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hexp : 0 < (β - α) / α := div_pos (sub_pos.2 hαβ) (by linarith)
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ ((β - α) / α)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 ((β - α) / α)
        (Or.inr hexp.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.zero_rpow hexp.ne'] at h
    simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds (x := C_comm)).mul h0).mul_const
      (B ^ (1 / α))
  refine lerayHopf_inviscid_limit_of_equiconvergence hT hρ hν_mem hν_tend hv hequi Φ hΦ_tend
    fun n {ε} hε0 hε1 t ht ↦ ?_
  have hraw := hCc hε0 hε1 (hv_ae_bd n) (hv_besov n) ht
  have hbv_nn : 0 ≤ spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) q β (v n) := by
    rw [spaceTimeBesovNorm_def]; exact ENNReal.toReal_nonneg
  have hpow : spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) q β (v n) ^ (1 / α) ≤
      B ^ (1 / α) :=
    Real.rpow_le_rpow hbv_nn (hv_norm n) (by positivity)
  exact hraw.trans (mul_le_mul_of_nonneg_left hpow
    (mul_nonneg hCc0.le (Real.rpow_nonneg hε0.le _)))

/-- Continuous-parameter family formulation of Theorem 3 (`thm:3`, Besov case):
given a family $\{v^\nu\}_{\nu \in (0, 1]}$ of Leray–Hopf solutions with uniform
$L^{1/\alpha}(0, T; B^\beta_{2/(1-\alpha), \infty}(\mathbb{T}^3))$ bound, every vanishing
sequence $\nu_n \to 0^+$ admits a strongly convergent subsequence to an energy-conserving
weak Euler solution. -/
theorem inviscid_limit_besov_family {T α β B : ℝ} (hT : 0 < T) (hα13 : 1 / 3 < α) (hαβ : α < β)
    (hβ1 : β < 1) {v₀ : Torus3 → Vec3} {v : ℝ → ℝ → Torus3 → Vec3}
    (hv : ∀ ν ∈ Set.Ioc (0 : ℝ) 1, IsLerayHopfWeakSolution T ν v₀ (v ν))
    (hv_besov : ∀ ν ∈ Set.Ioc (0 : ℝ) 1, MemSpaceTimeBesov T (ENNReal.ofReal (1 / α))
      (ENNReal.ofReal (2 / (1 - α))) β (v ν))
    (hv_norm : ∀ ν ∈ Set.Ioc (0 : ℝ) 1, spaceTimeBesovNorm T (ENNReal.ofReal (1 / α))
      (ENNReal.ofReal (2 / (1 - α))) β (v ν) ≤ B) :
    ∀ {νs : ℕ → ℝ}, (∀ n, νs n ∈ Set.Ioc (0 : ℝ) 1) → Tendsto νs atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ) (v_lim : ℝ → Torus3 → Vec3),
        StrictMono φ ∧
        AEStronglyMeasurable (Function.uncurry v_lim)
          ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
        Tendsto (fun m ↦ eLpNorm (fun p : ℝ × Torus3 ↦
            v (νs (φ m)) p.1 p.2 - v_lim p.1 p.2) 2
            ((volume.restrict (Set.Ioo 0 T)).prod μT)) atTop (𝓝 0) ∧
        (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
          Tendsto (fun m ↦ eLpNorm (fun t ↦
            Real.sqrt (∫ z, ‖v (νs (φ m)) t z - v_lim t z‖ ^ 2 ∂μT))
            p (volume.restrict (Set.Ioo 0 T))) atTop (𝓝 0)) ∧
        IsWeakEulerSolution T v₀ v_lim ∧
        ConservesKineticEnergy T v₀ v_lim ∧
        ∃ vtilde : ℝ → Torus3 → Vec3,
          vtilde 0 = v₀ ∧
          vtilde =ᵐ[volume.restrict (Set.Ioo 0 T)] v_lim ∧
          (∀ ψ : Torus3 → Vec3, IsSmoothDivFree ψ →
            ContinuousOn (fun t ↦ ∫ z, ⟪vtilde t z, ψ z⟫_ℝ ∂μT) (Set.Icc 0 T)) ∧
          ConservesKineticEnergyEverywhere T v₀ vtilde :=
  fun {νs} hν_mem hν_tend ↦ inviscid_limit_besov (v₀ := v₀) (νs := νs) (v := fun n ↦ v (νs n))
    hT hα13 hαβ hβ1 hν_mem hν_tend
    (fun n ↦ hv _ (hν_mem n)) (fun n ↦ hv_besov _ (hν_mem n)) (fun n ↦ hv_norm _ (hν_mem n))

/-! ### 3. Inviscid Limit in Sobolev Spaces (Theorem 3, Part 2) -/

/-- **Theorem 3 (`thm:3`, Sobolev case)**: any sequence of Leray–Hopf Navier–Stokes weak solutions
with common initial datum $v_0 \in H$, vanishing viscosities $\nu_n \in (0, 1]$, $\nu_n \to 0$,
and uniform space-time Sobolev bound $\|v_n\|_{L^r(0, T; W^{1,q}(\mathbb{T}^3))} \le B$ with
$q > 2$ and $r > 5q / (5q - 6)$ converges along a subsequence strongly in
$L^2((0, T) \times \mathbb{T}^3)$ and $L^p(0, T; H)$ ($1 \le p < \infty$) to a weak Euler
solution conserving kinetic energy almost everywhere and everywhere on $[0, T]$ on its weakly
continuous representative.

(Note: $v_0 \in H$ already suffices without requiring $v_0 \in W^{1,q}$.) -/
theorem inviscid_limit_sobolev {T q r B : ℝ} (hT : 0 < T) (hq : 2 < q)
    (hr : 5 * q / (5 * q - 6) < r) {v₀ : Torus3 → Vec3} {νs : ℕ → ℝ}
    (hν_mem : ∀ n, νs n ∈ Set.Ioc (0 : ℝ) 1) (hν_tend : Tendsto νs atTop (𝓝 0))
    {v : ℕ → ℝ → Torus3 → Vec3} (hv : ∀ n, IsLerayHopfWeakSolution T (νs n) v₀ (v n))
    (hv_w1q : ∀ n, MemSpaceTimeW1p T (ENNReal.ofReal r) (ENNReal.ofReal q) (v n))
    (hv_norm : ∀ n, spaceTimeW1pNorm T (ENNReal.ofReal r) (ENNReal.ofReal q) (v n) ≤ B) :
    ∃ (φ : ℕ → ℕ) (v_lim : ℝ → Torus3 → Vec3),
      StrictMono φ ∧
      AEStronglyMeasurable (Function.uncurry v_lim)
        ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
      Tendsto (fun m ↦ eLpNorm (fun p : ℝ × Torus3 ↦
          v (φ m) p.1 p.2 - v_lim p.1 p.2) 2
          ((volume.restrict (Set.Ioo 0 T)).prod μT)) atTop (𝓝 0) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
        Tendsto (fun m ↦ eLpNorm (fun t ↦ Real.sqrt (∫ z, ‖v (φ m) t z - v_lim t z‖ ^ 2 ∂μT))
          p (volume.restrict (Set.Ioo 0 T))) atTop (𝓝 0)) ∧
      IsWeakEulerSolution T v₀ v_lim ∧
      ConservesKineticEnergy T v₀ v_lim ∧
      ∃ vtilde : ℝ → Torus3 → Vec3,
        vtilde 0 = v₀ ∧
        vtilde =ᵐ[volume.restrict (Set.Ioo 0 T)] v_lim ∧
        (∀ ψ : Torus3 → Vec3, IsSmoothDivFree ψ →
          ContinuousOn (fun t ↦ ∫ z, ⟪vtilde t z, ψ z⟫_ℝ ∂μT) (Set.Icc 0 T)) ∧
        ConservesKineticEnergyEverywhere T v₀ vtilde := by
  let ρ : Vec3 → ℝ := canonicalMollifier
  have hρ : IsRadialMollifier ρ := isRadialMollifier_canonicalMollifier
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let C₀ : ℝ := ∫ z, ‖v₀ z‖ ^ 2 ∂μT
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let M₀ : ℝ := 2 * Real.sqrt C₀
  have hM₀ : 0 ≤ M₀ := by positivity
  let q_e : ℝ≥0∞ := ENNReal.ofReal q
  have h2q : (2 : ℝ≥0∞) ≤ q_e := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq.le
  have h1q : 1 ≤ q_e := le_trans one_le_two h2q
  let C_sp : ℝ := μT.real Set.univ ^ (1 / 2 - 1 / q)
  have hC_sp : 0 ≤ C_sp := Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
  have hB : 0 ≤ B := le_trans (by rw [spaceTimeW1pNorm_def]; exact ENNReal.toReal_nonneg)
    (hv_norm 0)
  have hv_ae_bd (n : ℕ) := lerayHopf_ae_l2_le (hν_mem n).1.le (hv n)
  have hr1 : 1 < r := lt_of_le_of_lt (by rw [le_div_iff₀ (by linarith)]; linarith) hr
  have hq_toReal : q_e.toReal = q := ENNReal.toReal_ofReal (by linarith)
  have hq_exp : 0 ≤ 1 / 2 - 1 / q := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le two_pos hq.le
  have hequi : ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∀ n : ℕ,
      eLpNorm (fun p : ℝ × Torus3 ↦
        v n p.1 p.2 - periodicMollify ρ (1 / ((k : ℝ) + 1)) (v n p.1) p.2) 2
        (μI.prod μT) ≤ ENNReal.ofReal η := by
    refine equiconvergence_of_slice_rpow_bound M₀ C_sp 1 (min r 2) r B hT hM₀ hC_sp
      zero_lt_one (lt_min hr1 one_lt_two) (min_le_right _ _) (min_le_left _ _) hB hρ
      (fun n ↦ (isLerayHopfWeakSolution_iff.1 (hv n)).2.1)
      (fun n ↦ (hv_ae_bd n).mono fun _ h ↦ h.1.memLp)
      (fun n s ↦ torusW1pNorm q_e (v n s)) (fun _ _ ↦ torusW1pNorm_nonneg _ _)
      (fun n ↦ (memSpaceTimeW1p_iff.1 (hv_w1q n)).2.2)
      (fun n ↦ by simpa only [spaceTimeW1pNorm_def] using hv_norm n)
      (fun n {ε} hε0 hε1 ↦
        (hv_ae_bd n).mono fun _ ⟨hs_df, hs_bd⟩ ↦
          eLpNorm_diff_two_le_of_l2 hρ hε0 hε1 hC₀ hs_df.memLp hs_bd)
      (fun n {ε} hε0 _ ↦ ?_)
    filter_upwards [hv_ae_bd n, (memSpaceTimeW1p_iff.1 (hv_w1q n)).2.1] with s ⟨hs_df, _⟩ hs_w1p
    obtain ⟨_, G, hG, hGq⟩ := memTorusW1p_iff.1 hs_w1p
    have hGw := hasTorusWeakGrad_torusWeakGrad hG
    have hGq_w : MemLp (torusWeakGrad (v n s)) q_e μT := hGq.ae_eq (torusWeakGrad_ae_eq hG).symm
    have hdm : AEStronglyMeasurable (fun z ↦ v n s z - periodicMollify ρ ε (v n s) z) μT :=
      hs_df.memLp.aestronglyMeasurable.sub
        (isSmoothTorus_periodicMollify hρ hε0
          (hs_df.memLp.mono_exponent one_le_two)).continuous.aestronglyMeasurable
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2q hdm
    rw [ENNReal.toReal_ofNat, hq_toReal, ← ENNReal.ofReal_toReal (measure_lt_top μT _).ne,
      ← Measure.real_def, ENNReal.ofReal_rpow_of_nonneg MeasureTheory.measureReal_nonneg hq_exp]
      at h1
    have h2 : eLpNorm (fun z ↦ v n s z - periodicMollify ρ ε (v n s) z) q_e μT ≤
        ENNReal.ofReal (ε ^ (1 : ℝ) * (eLpNorm (torusWeakGrad (v n s)) q_e μT).toReal) := by
      refine (eLpNorm_sub_periodicMollify_le_of_w1p hρ hε0 h1q hGw).trans (le_of_eq ?_)
      rw [Real.rpow_one, ENNReal.ofReal_mul hε0.le, ENNReal.ofReal_toReal hGq_w.eLpNorm_lt_top.ne]
    refine (h1.trans (mul_le_mul_of_nonneg_right h2 bot_le)).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hε0.le _) ENNReal.toReal_nonneg)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : (eLpNorm (torusWeakGrad (v n s)) q_e μT).toReal ≤ torusW1pNorm q_e (v n s) := by
      rw [torusW1pNorm_def]; exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    calc (ε ^ (1 : ℝ) * (eLpNorm (torusWeakGrad (v n s)) q_e μT).toReal) *
            μT.real Set.univ ^ (1 / 2 - 1 / q)
        = C_sp * ε ^ (1 : ℝ) * (eLpNorm (torusWeakGrad (v n s)) q_e μT).toReal := by
          dsimp only [C_sp]; ring
      _ ≤ C_sp * ε ^ (1 : ℝ) * torusW1pNorm q_e (v n s) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hC_sp (Real.rpow_nonneg hε0.le _))
  obtain ⟨p, -, hp1, hp_half, hp_conj, hδ, hpr⟩ := exists_sobolev_holder_exponent hq hr
  obtain ⟨C_comm, hCc0, hCc⟩ :=
    sobolev_commutator_spacetime_le hT hρ hq hp1 hp_half hp_conj hpr C₀
  let δ : ℝ := 2 * q * (p - 1) / (p * (q - 2)) - 3 * (1 / q - (1 - 1 / p))
  let α_exp : ℝ := 2 * q * (p - 1) / (p * (q - 2)) + 1
  have hα_pos : 0 < α_exp := add_pos (div_pos (mul_pos (mul_pos two_pos (by linarith))
    (sub_pos.2 hp1)) (mul_pos (zero_lt_one.trans hp1) (by linarith))) zero_lt_one
  let Φ : ℝ → ℝ := fun ε ↦ C_comm * ε ^ δ * B ^ α_exp
  have hΦ_tend : Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ δ) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.zero_rpow hδ.ne'] at h
    simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds (x := C_comm)).mul h0).mul_const
      (B ^ α_exp)
  refine lerayHopf_inviscid_limit_of_equiconvergence hT hρ hν_mem hν_tend hv hequi Φ hΦ_tend
    fun n {ε} hε0 hε1 t ht ↦ ?_
  have hraw := (hCc hε0 hε1 (isLerayHopfWeakSolution_iff.1 (hv n)).2.1
    ((hv_ae_bd n).mono fun _ h ↦ ⟨h.1.memLp, h.2⟩) (hv_w1q n) t ht).2
  have hbv_nn : 0 ≤ spaceTimeW1pNorm T (ENNReal.ofReal r) q_e (v n) := by
    rw [spaceTimeW1pNorm_def]; exact ENNReal.toReal_nonneg
  have hpow : spaceTimeW1pNorm T (ENNReal.ofReal r) q_e (v n) ^ α_exp ≤ B ^ α_exp :=
    Real.rpow_le_rpow hbv_nn (hv_norm n) hα_pos.le
  exact hraw.trans (mul_le_mul_of_nonneg_left hpow
    (mul_nonneg hCc0.le (Real.rpow_nonneg hε0.le _)))

/-- Continuous-parameter family formulation of Theorem 3 (`thm:3`, Sobolev case):
given a family $\{v^\nu\}_{\nu \in (0, 1]}$ of Leray–Hopf solutions with uniform
$L^r(0, T; W^{1,q}(\mathbb{T}^3))$ bound, every vanishing sequence $\nu_n \to 0^+$ admits a
strongly convergent subsequence to an energy-conserving weak Euler solution. -/
theorem inviscid_limit_sobolev_family {T q r B : ℝ} (hT : 0 < T) (hq : 2 < q)
    (hr : 5 * q / (5 * q - 6) < r) {v₀ : Torus3 → Vec3} {v : ℝ → ℝ → Torus3 → Vec3}
    (hv : ∀ ν ∈ Set.Ioc (0 : ℝ) 1, IsLerayHopfWeakSolution T ν v₀ (v ν))
    (hv_w1q : ∀ ν ∈ Set.Ioc (0 : ℝ) 1,
      MemSpaceTimeW1p T (ENNReal.ofReal r) (ENNReal.ofReal q) (v ν))
    (hv_norm : ∀ ν ∈ Set.Ioc (0 : ℝ) 1,
      spaceTimeW1pNorm T (ENNReal.ofReal r) (ENNReal.ofReal q) (v ν) ≤ B) :
    ∀ {νs : ℕ → ℝ}, (∀ n, νs n ∈ Set.Ioc (0 : ℝ) 1) → Tendsto νs atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ) (v_lim : ℝ → Torus3 → Vec3),
        StrictMono φ ∧
        AEStronglyMeasurable (Function.uncurry v_lim)
          ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
        Tendsto (fun m ↦ eLpNorm (fun p : ℝ × Torus3 ↦
            v (νs (φ m)) p.1 p.2 - v_lim p.1 p.2) 2
            ((volume.restrict (Set.Ioo 0 T)).prod μT)) atTop (𝓝 0) ∧
        (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
          Tendsto (fun m ↦ eLpNorm (fun t ↦
            Real.sqrt (∫ z, ‖v (νs (φ m)) t z - v_lim t z‖ ^ 2 ∂μT))
            p (volume.restrict (Set.Ioo 0 T))) atTop (𝓝 0)) ∧
        IsWeakEulerSolution T v₀ v_lim ∧
        ConservesKineticEnergy T v₀ v_lim ∧
        ∃ vtilde : ℝ → Torus3 → Vec3,
          vtilde 0 = v₀ ∧
          vtilde =ᵐ[volume.restrict (Set.Ioo 0 T)] v_lim ∧
          (∀ ψ : Torus3 → Vec3, IsSmoothDivFree ψ →
            ContinuousOn (fun t ↦ ∫ z, ⟪vtilde t z, ψ z⟫_ℝ ∂μT) (Set.Icc 0 T)) ∧
          ConservesKineticEnergyEverywhere T v₀ vtilde :=
  fun {νs} hν_mem hν_tend ↦ inviscid_limit_sobolev (v₀ := v₀) (νs := νs) (v := fun n ↦ v (νs n))
    hT hq hr hν_mem hν_tend
    (fun n ↦ hv _ (hν_mem n)) (fun n ↦ hv_w1q _ (hν_mem n)) (fun n ↦ hv_norm _ (hν_mem n))

end Papers.arxiv_2307_04410

end
