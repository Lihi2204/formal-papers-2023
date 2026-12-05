module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04134.ParabolicPositiveStep
public import Papers.arxiv_2311_04134.SemigroupLifting

import PaperLib.Analysis.Complex.AngularDerivative
import PaperLib.Analysis.Complex.WolffDenjoy
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# The $S$-map for parabolic self-maps of positive hyperbolic step

Formalizes the second half of Section 7 of Contreras--Díaz-Madrigal--Gumenyuk
(`arXiv:2311.04134`), establishing `[Pom79, Theorem 3]`, the additive homomorphism
`sMapParabolicPosStep` on the centralizer of a parabolic univalent self-map of positive hyperbolic
step (`Theorem \label{Thm:PHS-S}`), continuity, closedness of the range, real-slice
characterization, simultaneous Abel constant uniqueness (`Remark \label{Rem:cinPHP}`), higher-order
angular derivative rigidity (`Corollary \label{CR_parabolic-second-der}`,
`Remark \label{RM_rigidity}`, and order-3 rigidity), the embeddability dichotomy
(`Theorem \label{TH_emb-dichotomy-P-PHS}`), and compatibility with lifted upper-half-plane
semigroups (`Proposition \label{PR_forExample}`).

All proofs rely exclusively on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Metric Set Topology
open scoped Manifold

/-! ### Part 1: Imaginary-Part Growth (`[Pom79, Theorem 3]`) -/
section PommerenkeTheorem3

private lemma koenigsFun_im_pos_of_upper {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) (z : unitDisc) : 0 < (koenigsFun φ z).im := by
  simpa [canonicalModelInterval_eq_Ioi_of_upper hφ
    (hφ.1.positiveHyperbolicStep_or_zeroHyperbolicStep.1.resolve_right hpos)
    ((canonicalHalfPlaneSign_eq_true_iff φ).mp hsign)] using
    koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z

private lemma koenigsDom_subset_upperHalfPlaneSet_of_upper {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) : koenigsDom φ ⊆ upperHalfPlaneSet :=
  fun _ ⟨z, hz⟩ ↦ hz ▸ mem_upperHalfPlaneSet_iff.mpr (koenigsFun_im_pos_of_upper hφ hpos hsign z)

private lemma norm_cayleyUHPToDisc_le_one_of_im_nonneg {w : ℂ} (hw : 0 ≤ w.im) :
    ‖cayleyUHPToDisc w‖ ≤ 1 :=
  (TauCeti.norm_sub_I_div_add_I_le_one_iff (TauCeti.add_I_ne_zero_of_im_nonneg hw)).mpr hw

private lemma one_sub_norm_sq_mul_norm_deriv_koenigs_le {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) {z : ℂ} (hz : z ∈ unitDisc) :
    (1 - ‖z‖ ^ 2) * ‖deriv (discToComplexFun (koenigsFun φ)) z‖ ≤
      2 * (discToComplexFun (koenigsFun φ) z).im := by
  let hℂ := discToComplexFun (koenigsFun φ)
  have hh := differentiableOn_discToComplexFun_koenigsFun φ
  have hm : MapsTo hℂ unitDisc upperHalfPlaneSet := fun u hu ↦ mem_upperHalfPlaneSet_iff.mpr <| by
    simpa only [hℂ, discToComplexFun_apply_of_mem _ hu] using
      koenigsFun_im_pos_of_upper hφ hpos hsign ⟨u, hu⟩
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le (differentiableOn_cayleyUHPToDisc.comp
    (unitDisc_def ▸ hh) (unitDisc_def ▸ hm)) (fun u hu ↦ unitDisc_def ▸
      cayleyUHPToDisc_mem_unitDisc (hm (unitDisc_def ▸ hu))) (unitDisc_def ▸ hz)
  have him : 0 < (hℂ z).im := mem_upperHalfPlaneSet_iff.mp (hm hz)
  have hwI := TauCeti.add_I_ne_zero_of_im_nonneg him.le
  have hI2 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hwI)
  have hf := ((show HasDerivAt cayleyUHPToDisc (2 * I / (hℂ z + I) ^ 2) (hℂ z) by
    rw [cayleyUHPToDisc_def]; exact (((hasDerivAt_id' _).sub_const I).div
      ((hasDerivAt_id' _).add_const I) hwI).congr_deriv (by field_simp [hwI]; ring)).comp
    z (hh.differentiableAt (isOpen_unitDisc.mem_nhds hz)).hasDerivAt).deriv
  have h1s : 1 - ‖cayleyUHPToDisc (hℂ z)‖ ^ 2 = 4 * (hℂ z).im / ‖hℂ z + I‖ ^ 2 := by
    rw [cayleyUHPToDisc_def, norm_div, div_pow, one_sub_div hI2, ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq]; simp [normSq_apply]; ring
  dsimp only [Function.comp_apply] at hsp
  rw [hf, h1s, norm_mul, norm_div, norm_mul, norm_ofNat, norm_I, mul_one, norm_pow,
    show 2 / ‖hℂ z + I‖ ^ 2 * ‖deriv hℂ z‖ / (4 * (hℂ z).im / ‖hℂ z + I‖ ^ 2) =
      ‖deriv hℂ z‖ / (2 * (hℂ z).im) by field_simp [hI2, him.ne']; ring] at hsp
  linarith [(div_le_div_iff₀ (mul_pos two_pos him)
    (by have := mem_unitDisc_iff.mp hz; nlinarith [norm_nonneg z])).mp hsp]

private lemma toComplexFun_sub_ne_zero {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {z : ℂ} (hz : z ∈ unitDisc) :
    φ.toHolMap.toComplexFun z - z ≠ 0 := fun h0 ↦ HolSelfMap.isNonElliptic_iff_forall_ne.mp hφ
  ⟨z, hz⟩ <| Subtype.ext ((HolMap.toComplexFun_apply_of_mem _ hz).symm.trans (sub_eq_zero.mp h0))

/-- **`[Pom79, Theorem 3]`**: for a parabolic self-map `φ` of positive hyperbolic step with
upper-half-plane canonical model, `(koenigsFun φ z).im → +∞` as `z → τ` nontangentially. -/
theorem hasNontangentialLimit_im_atTop_koenigs_of_posStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) {M : ℝ} (hM : 1 < M) :
    Tendsto (fun z ↦ (discToComplexFun (koenigsFun φ) z).im)
      (𝓝[Complex.stolzRegion (HolSelfMap.denjoyWolffPoint φ.toHolMap) M]
        (HolSelfMap.denjoyWolffPoint φ.toHolMap)) atTop := by
  let τ := HolSelfMap.denjoyWolffPoint φ.toHolMap; let hℂ := discToComplexFun (koenigsFun φ)
  let f := φ.toHolMap.toComplexFun; have hM0 : 0 < M := zero_lt_one.trans hM
  have h0 : Tendsto (fun z ↦ ‖(f z - z) / (z - τ)‖) (𝓝[stolzRegion τ M] τ) (𝓝 0) := by
    have hs := ((hasNontangentialLimit_iff.mp (hasAngularDerivAt_iff.mp (hφ.2 ▸
      HolSelfMap.hasAngularDerivAt_multiplier_of_isNonElliptic hφ.1)).2.2 M hM).sub_const 1).norm
    rw [sub_self, norm_zero] at hs; refine hs.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    have htz : τ - z ≠ 0 := sub_ne_zero.mpr fun e ↦
      (mem_unitDisc_iff.mp (stolzRegion_subset_ball τ M hz)).ne (e ▸ hφ.1.norm_denjoyWolffPoint)
    rw [show (τ - f z) / (τ - z) - 1 = (f z - z) / (z - τ) by
      field_simp [htz, sub_ne_zero.mpr (sub_ne_zero.mp htz).symm]; ring]
  rw [Filter.tendsto_atTop]; intro C; let K : ℝ := max C 1; have hK : 0 < K := by positivity
  filter_upwards [self_mem_nhdsWithin, (by simpa [f] using (hasNontangentialLimit_iff.mp
      (hasNontangentialLimit_deriv_koenigs_mul_sub hφ) M hM).norm : Tendsto (fun z ↦
      ‖deriv hℂ z * (f z - z)‖) (𝓝[stolzRegion τ M] τ) (𝓝 1)).eventually
      (ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)),
    h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * M * K)))] with z hz hm1 hm2
  obtain ⟨hzb, hst⟩ := mem_stolzRegion_iff.mp hz; have h1m : 0 < 1 - ‖z‖ ^ 2 := by
    have := mem_ball_zero_iff.mp hzb; nlinarith [norm_nonneg z]
  have hzt : ‖z - τ‖ ≠ 0 := norm_ne_zero_iff.mpr <| sub_ne_zero.mpr fun e ↦
    (mem_ball_zero_iff.mp hzb).ne (e ▸ hφ.1.norm_denjoyWolffPoint)
  have hle : ‖f z - z‖ / (1 - ‖z‖ ^ 2) < 1 / (4 * K) := by
    rw [show ‖f z - z‖ / (1 - ‖z‖ ^ 2) = (‖τ - z‖ / (1 - ‖z‖ ^ 2)) * ‖(f z - z) / (z - τ)‖ by
      rw [norm_div, norm_sub_rev τ z]; field_simp [hzt, h1m.ne']]
    exact (mul_lt_mul' ((div_le_iff₀ h1m).mpr <| hst.le.trans (mul_le_mul_of_nonneg_left
      (by have := mem_ball_zero_iff.mp hzb; nlinarith [norm_nonneg z]) hM0.le)) hm2
      (norm_nonneg _) hM0).trans_eq (by field_simp [hM0.ne'])
  have hbd := mul_lt_mul' (one_sub_norm_sq_mul_norm_deriv_koenigs_le hφ hpos hsign hzb) hle
    (div_nonneg (norm_nonneg _) h1m.le) (mul_pos two_pos <| by
      simpa [hℂ, discToComplexFun_apply_of_mem _ hzb] using
        koenigsFun_im_pos_of_upper hφ hpos hsign ⟨z, hzb⟩)
  rw [show (1 - ‖z‖ ^ 2) * ‖deriv hℂ z‖ * (‖f z - z‖ / (1 - ‖z‖ ^ 2)) = ‖deriv hℂ z * (f z - z)‖
      by rw [norm_mul]; field_simp [h1m.ne'],
    show 2 * (hℂ z).im * (1 / (4 * K)) = (hℂ z).im / (2 * K) by field_simp [hK.ne']; ring] at hbd
  rw [Real.dist_eq] at hm1
  linarith [le_max_left C 1, (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp
    (by linarith [(abs_lt.mp hm1).1] : (1 / 2 : ℝ) < (hℂ z).im / (2 * K))]

/-- Nontangential limit `∠lim_{z → τ} F (exp (2π i h(z))) = F 0` for `F` continuous at `0`. -/
theorem hasNontangentialLimit_comp_expTwoPiI_koenigs_of_posStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) {F : ℂ → ℂ} (hF : ContinuousAt F 0) :
    Complex.HasNontangentialLimit
      (fun z ↦ F (expTwoPiI (discToComplexFun (koenigsFun φ) z)))
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) (F 0) :=
  hasNontangentialLimit_iff.mpr fun _ hM ↦ hF.tendsto.comp <| tendsto_zero_iff_norm_tendsto_zero.mpr
    <| (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((hasNontangentialLimit_im_atTop_koenigs_of_posStep hφ hpos hsign hM).const_mul_atTop
        (by positivity)))).congr fun _ ↦ (norm_expTwoPiI _).symm

end PommerenkeTheorem3

/-! ### Part 2: `sMapParabolicPosStep` and `Theorem \label{Thm:PHS-S}` -/
section TheoremPHSS

/-- Centralizer homomorphism `sMapParabolicPosStep φ ψ := ∠lim_{z → τ} (ψ(z) - z) / (φ(z) - z)`
for parabolic self-maps `φ` of positive hyperbolic step (`Theorem \label{Thm:PHS-S}`). -/
@[expose] def sMapParabolicPosStep (φ : UnivalentSelfMap unitDisc)
    (ψ : discCentralizer φ) : ℂ :=
  limUnder (𝓝[Complex.stolzRegion (HolSelfMap.denjoyWolffPoint φ.toHolMap) 2]
      (HolSelfMap.denjoyWolffPoint φ.toHolMap))
    (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
      (φ.toHolMap.toComplexFun z - z))

/-- Definitional formula for `sMapParabolicPosStep`. -/
lemma sMapParabolicPosStep_def (φ : UnivalentSelfMap unitDisc) (ψ : discCentralizer φ) :
    sMapParabolicPosStep φ ψ =
      limUnder (𝓝[Complex.stolzRegion (HolSelfMap.denjoyWolffPoint φ.toHolMap) 2]
          (HolSelfMap.denjoyWolffPoint φ.toHolMap))
        (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
          (φ.toHolMap.toComplexFun z - z)) := rfl

private lemma stolz_neBot {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap) :
    (𝓝[stolzRegion (HolSelfMap.denjoyWolffPoint φ.toHolMap) 2]
      (HolSelfMap.denjoyWolffPoint φ.toHolMap)).NeBot :=
  stolzRegion_nhdsWithin_neBot hφ.1.norm_denjoyWolffPoint one_lt_two

private lemma perUpper {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) (hsign : canonicalHalfPlaneSign φ = true)
    (ψ : discCentralizer φ) : ∃ F, DifferentiableOn ℂ F unitDisc ∧ (∀ ζ ∈ unitDisc, 0 ≤ (F ζ).im)
      ∧ (have g := fun w ↦ w + F (expTwoPiI w); InjOn g upperHalfPlaneSet ∧
      MapsTo g (koenigsDom φ) (koenigsDom φ) ∧
      ∀ z : unitDisc, koenigsFun φ (ψ.1 z) = g (koenigsFun φ z)) :=
  (mem_discCentralizer_iff_periodic_of_isParabolic_posStep_upper hφ hpos hsign ψ.1).mp ψ.2

private lemma conj_posStep_data {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = false) :
    HolSelfMap.IsParabolic (conjUnivalentSelfMap φ).toHolMap ∧ ¬ HolSelfMap.IsZeroHyperbolicStep
      (conjUnivalentSelfMap φ).toHolMap ∧ canonicalHalfPlaneSign (conjUnivalentSelfMap φ) = true :=
  ⟨isParabolic_conj_iff.mpr hφ, mt isZeroHyperbolicStep_conj_iff.mp hpos,
    (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hsign).1⟩

private def conjCent {φ : UnivalentSelfMap unitDisc} (ψ : discCentralizer φ) :
    discCentralizer (conjUnivalentSelfMap φ) :=
  ⟨conjUnivalentSelfMap ψ.1, mem_discCentralizer_conj_iff.mp ψ.2⟩

private lemma posStep_upper_wlog {P : UnivalentSelfMap unitDisc → Prop}
    (h_up : ∀ φ₀, HolSelfMap.IsParabolic φ₀.toHolMap → ¬ HolSelfMap.IsZeroHyperbolicStep
      φ₀.toHolMap → canonicalHalfPlaneSign φ₀ = true → P φ₀)
    (h_conj : ∀ φ₀, HolSelfMap.IsParabolic φ₀.toHolMap → ¬ HolSelfMap.IsZeroHyperbolicStep
      φ₀.toHolMap → canonicalHalfPlaneSign φ₀ = false → P (conjUnivalentSelfMap φ₀) → P φ₀)
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) : P φ :=
  (Bool.dichotomy (canonicalHalfPlaneSign φ)).elim
    (fun hs ↦ let c := conj_posStep_data hφ hpos hs; h_conj φ hφ hpos hs (h_up _ c.1 c.2.1 c.2.2))
    (h_up φ hφ hpos)

private lemma hasNontangentialLimit_conj {f : ℂ → ℂ} {τ L : ℂ}
    (hf : HasNontangentialLimit f τ L) : HasNontangentialLimit
      (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ τ) (starRingEnd ℂ L) :=
  hasNontangentialLimit_iff.mpr fun M hM ↦ (continuous_conj.continuousAt.tendsto.comp
    (hasNontangentialLimit_iff.mp hf M hM)).comp <| tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [conj_conj] using (continuous_conj.continuousAt
          (x := starRingEnd ℂ τ)).tendsto.mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun _ hz ↦ mem_stolzRegion_iff.mpr
        ⟨conj_mem_unitDisc_iff.mpr (mem_stolzRegion_iff.mp hz).1, by
          rw [← norm_conj (τ - starRingEnd ℂ _), map_sub, conj_conj, norm_conj]
          exact (mem_stolzRegion_iff.mp hz).2⟩⟩

private lemma conj_ratio_eq (φ₀ : UnivalentSelfMap unitDisc) (ψ₀ : discCentralizer φ₀)
    {z : ℂ} (hz : z ∈ unitDisc) : ((conjUnivalentSelfMap ψ₀.1).toHolMap.toComplexFun z - z) /
      ((conjUnivalentSelfMap φ₀).toHolMap.toComplexFun z - z) = starRingEnd ℂ
      ((ψ₀.1.toHolMap.toComplexFun (starRingEnd ℂ z) - starRingEnd ℂ z) /
        (φ₀.toHolMap.toComplexFun (starRingEnd ℂ z) - starRingEnd ℂ z)) := by
  rw [← UnivalentMap.toComplexFun_def, ← UnivalentMap.toComplexFun_def, map_div₀, map_sub,
    map_sub, conjUnivalentSelfMap_toComplexFun ψ₀.1 hz, conjUnivalentSelfMap_toComplexFun φ₀ hz,
    conj_conj]; rfl

private lemma exists_koenigsConjSelfMap (φ : UnivalentSelfMap unitDisc) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (koenigsDom φ)) (hg_inj : InjOn g (koenigsDom φ))
    (hg_maps : MapsTo g (koenigsDom φ) (koenigsDom φ)) :
    ∃ ψ : UnivalentSelfMap unitDisc, ∀ z : unitDisc, koenigsFun φ (ψ z) = g (koenigsFun φ z) := by
  let hC := discToComplexFun (koenigsFun φ); have hCm : MapsTo hC unitDisc (koenigsDom φ) :=
    fun z hz ↦ (koenigsDom_eq_image_discToComplexFun φ).symm ▸ ⟨z, hz, rfl⟩
  have himg {z} (hz : z ∈ unitDisc) : g (hC z) ∈ hC '' unitDisc :=
    koenigsDom_eq_image_discToComplexFun φ ▸ hg_maps (hCm hz)
  refine ⟨UnivalentMap.mkOfMapsTo (g := fun z ↦ Function.invFunOn hC unitDisc (g (hC z)))
    ((differentiableOn_invFunOn_koenigsFun φ).comp (hg_diff.comp
      (differentiableOn_discToComplexFun_koenigsFun φ) hCm) fun z hz ↦ hg_maps (hCm hz))
    (fun _ hz ↦ Function.invFunOn_mem (himg hz)) (fun z₁ hz₁ z₂ hz₂ hEq ↦
      injOn_discToComplexFun_koenigsFun φ hz₁ hz₂ <| hg_inj (hCm hz₁) (hCm hz₂) <|
        (Function.invFunOn_eq (himg hz₁)).symm.trans <|
          (congrArg hC hEq).trans (Function.invFunOn_eq (himg hz₂))), fun z ↦ ?_⟩
  rw [← discToComplexFun_apply (koenigsFun φ)]
  exact (Function.invFunOn_eq (himg z.2)).trans (congrArg g (discToComplexFun_apply _ z))

private lemma sMapParabolicPosStep_eq_zero_eval_of_periodic_spec
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) (ψ : discCentralizer φ)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hEq : ∀ z : unitDisc,
      koenigsFun φ (ψ.1 z) = koenigsFun φ z + F (expTwoPiI (koenigsFun φ z))) :
    HasNontangentialLimit (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
        (φ.toHolMap.toComplexFun z - z)) (HolSelfMap.denjoyWolffPoint φ.toHolMap) (F 0) ∧
      sMapParabolicPosStep φ ψ = F 0 := by
  set τ := HolSelfMap.denjoyWolffPoint φ.toHolMap; let hℂ := discToComplexFun (koenigsFun φ)
  have hFc := (hF_diff.differentiableAt (isOpen_unitDisc.mem_nhds zero_mem_unitDisc)).continuousAt
  have hlim : HasNontangentialLimit (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun
      z - z) / (φ.toHolMap.toComplexFun z - z)) τ (F 0) := by
    by_cases h1 : ψ.1 = 1
    · have hF0 : F 0 = 0 := hasNontangentialLimit_eq hφ.1.norm_denjoyWolffPoint
        (hasNontangentialLimit_comp_expTwoPiI_koenigs_of_posStep hφ hpos hsign hFc)
        (hasNontangentialLimit_congr_unitDisc (fun z hz ↦ by
          have hz' := hEq ⟨z, hz⟩; rw [h1] at hz'
          simpa [hℂ, discToComplexFun_apply_of_mem _ hz] using (add_eq_left.mp hz'.symm).symm)
          (hasNontangentialLimit_const 0 τ))
      exact hF0.symm ▸ hasNontangentialLimit_congr_unitDisc (fun z hz ↦ by
        rw [h1, (1 : UnivalentSelfMap unitDisc).toHolMap.toComplexFun_apply_of_mem hz]; simp)
        (hasNontangentialLimit_const 0 τ)
    obtain ⟨hψp, hψd⟩ :=
      isParabolic_and_denjoyWolffPoint_eq_of_mem_discCentralizer_of_posStep hφ hpos ψ.2 h1
    have hnum : HasNontangentialLimit (fun z ↦ hℂ (ψ.1.toHolMap.toComplexFun z) - hℂ z) τ (F 0) :=
      hasNontangentialLimit_congr_unitDisc (fun z hz ↦ by
        have he : koenigsFun φ ⟨ψ.1.toHolMap.toComplexFun z, ψ.1.toHolMap.mapsTo_toComplexFun hz⟩
            = koenigsFun φ (ψ.1 ⟨z, hz⟩) :=
          congrArg _ (Subtype.ext (HolMap.toComplexFun_apply_of_mem _ hz))
        simp only [hℂ, discToComplexFun_apply_of_mem _ (ψ.1.toHolMap.mapsTo_toComplexFun hz),
          discToComplexFun_apply_of_mem _ hz, he, hEq ⟨z, hz⟩, add_sub_cancel_left])
        (hasNontangentialLimit_comp_expTwoPiI_koenigs_of_posStep hφ hpos hsign hFc)
    have hdiv := hasNontangentialLimit_div (hasNontangentialLimit_div hnum
      (hψd ▸ hasNontangentialLimit_sub_div_deriv_mul_sub' hψp (koenigsFun_mdifferentiable φ)
        (koenigsFun_injective φ)) one_ne_zero) (hasNontangentialLimit_deriv_koenigs_mul_sub hφ)
      one_ne_zero
    rw [div_one, div_one] at hdiv; refine hasNontangentialLimit_congr_unitDisc (fun z hz ↦ ?_) hdiv
    have hdk := TauCeti.deriv_ne_zero_of_injOn (differentiableOn_discToComplexFun_koenigsFun φ)
      isOpen_ball (injOn_discToComplexFun_koenigsFun φ) hz
    have hψn := toComplexFun_sub_ne_zero hψp.1 hz; have hφn := toComplexFun_sub_ne_zero hφ.1 hz
    have hnn : hℂ (ψ.1.toHolMap.toComplexFun z) - hℂ z ≠ 0 := fun h0 ↦ hψn <| sub_eq_zero.mpr <|
      injOn_discToComplexFun_koenigsFun φ (ψ.1.toHolMap.mapsTo_toComplexFun hz) hz
        (sub_eq_zero.mp h0)
    dsimp only [hℂ] at hnn ⊢; field_simp [hdk, hψn, hφn, hnn]
  have := stolz_neBot hφ
  exact ⟨hlim, (hasNontangentialLimit_iff.mp hlim 2 one_lt_two).limUnder_eq⟩

/-- Evaluation formula `sMapParabolicPosStep φ ψ = F 0` for any periodic UHP representation `F`
of `ψ` when `canonicalHalfPlaneSign φ = true`. -/
theorem sMapParabolicPosStep_eq_zero_eval_of_periodic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) (ψ : discCentralizer φ)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F unitDisc)
    (hEq : ∀ z : unitDisc,
      koenigsFun φ (ψ.1 z) = koenigsFun φ z + F (expTwoPiI (koenigsFun φ z))) :
    sMapParabolicPosStep φ ψ = F 0 :=
  (sMapParabolicPosStep_eq_zero_eval_of_periodic_spec hφ hpos hsign ψ hF_diff hEq).2

private lemma hasNontangentialLimit_sMapParabolicPosStep_upper {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) (ψ : discCentralizer φ) :
    HasNontangentialLimit (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
        (φ.toHolMap.toComplexFun z - z))
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) (sMapParabolicPosStep φ ψ) := by
  obtain ⟨F, hFd, _, _, _, hEq⟩ := perUpper hφ hpos hsign ψ
  let h := sMapParabolicPosStep_eq_zero_eval_of_periodic_spec hφ hpos hsign ψ hFd hEq
  exact h.2 ▸ h.1

private lemma hasNontangentialLimit_ratio_of_lower {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = false) (ψ : discCentralizer φ) :
    HasNontangentialLimit (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
        (φ.toHolMap.toComplexFun z - z)) (HolSelfMap.denjoyWolffPoint φ.toHolMap)
      (starRingEnd ℂ (sMapParabolicPosStep (conjUnivalentSelfMap φ) (conjCent ψ))) := by
  obtain ⟨h1, h2, h3⟩ := conj_posStep_data hφ hpos hsign
  have hlim := hasNontangentialLimit_conj
    (hasNontangentialLimit_sMapParabolicPosStep_upper h1 h2 h3 (conjCent ψ))
  rw [denjoyWolffPoint_conj_of_isNonElliptic hφ.1, conj_conj] at hlim
  exact hasNontangentialLimit_congr_unitDisc (fun _ hz ↦ by
    dsimp only [conjCent]; simpa only [conj_conj] using
      congrArg (starRingEnd ℂ) (conj_ratio_eq φ ψ (conj_mem_unitDisc_iff.mpr hz))) hlim

/-- Conjugation symmetry of `sMapParabolicPosStep` under `conjUnivalentSelfMap` for parabolic
positive-step `φ`. -/
theorem sMapParabolicPosStep_conj {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) (ψ : discCentralizer φ) :
    sMapParabolicPosStep (conjUnivalentSelfMap φ)
        ⟨conjUnivalentSelfMap ψ.1, mem_discCentralizer_conj_iff.mp ψ.2⟩ =
      starRingEnd ℂ (sMapParabolicPosStep φ ψ) := by
  by_cases hsign : canonicalHalfPlaneSign φ = true
  · have hlim := hasNontangentialLimit_congr_unitDisc (fun _ hz ↦ (conj_ratio_eq φ ψ hz).symm) <|
      hasNontangentialLimit_conj (hasNontangentialLimit_sMapParabolicPosStep_upper hφ hpos hsign ψ)
    rw [← denjoyWolffPoint_conj_of_isNonElliptic hφ.1] at hlim
    have := stolz_neBot (isParabolic_conj_iff.mpr hφ)
    exact (hasNontangentialLimit_iff.mp hlim 2 one_lt_two).limUnder_eq
  have := stolz_neBot hφ; exact ((congrArg (starRingEnd ℂ) (hasNontangentialLimit_iff.mp
    (hasNontangentialLimit_ratio_of_lower hφ hpos (Bool.eq_false_iff.mpr hsign) ψ) 2
    one_lt_two).limUnder_eq).trans (conj_conj _)).symm

private lemma sMapParabolicPosStep_conjCent {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (ψ : discCentralizer φ) : sMapParabolicPosStep (conjUnivalentSelfMap φ) (conjCent ψ) =
      starRingEnd ℂ (sMapParabolicPosStep φ ψ) := sMapParabolicPosStep_conj hφ hpos ψ

/-- **Theorem `\label{Thm:PHS-S}` (nontangential limit existence)**: for parabolic `φ` of
positive hyperbolic step and `ψ ∈ discCentralizer φ`, both `(ψ(z) - z)/(φ(z) - z)` and
`h'(z)(ψ(z) - z)` have nontangential limit `sMapParabolicPosStep φ ψ` at the Denjoy--Wolff point
of `φ`. -/
theorem hasNontangentialLimit_sMapParabolicPosStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) (ψ : discCentralizer φ) :
    Complex.HasNontangentialLimit
        (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
          (φ.toHolMap.toComplexFun z - z))
        (HolSelfMap.denjoyWolffPoint φ.toHolMap) (sMapParabolicPosStep φ ψ) ∧
      Complex.HasNontangentialLimit
        (fun z ↦ deriv (discToComplexFun (koenigsFun φ)) z *
          ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z))
        (HolSelfMap.denjoyWolffPoint φ.toHolMap) (sMapParabolicPosStep φ ψ) := by
  have h1 := (Bool.dichotomy (canonicalHalfPlaneSign φ)).elim
    (fun hs ↦ by
      have h := hasNontangentialLimit_ratio_of_lower hφ hpos hs ψ
      rwa [sMapParabolicPosStep_conjCent hφ hpos ψ, conj_conj] at h)
    (fun hs ↦ hasNontangentialLimit_sMapParabolicPosStep_upper hφ hpos hs ψ)
  have hm := hasNontangentialLimit_mul h1 (hasNontangentialLimit_deriv_koenigs_mul_sub hφ)
  rw [mul_one] at hm
  exact ⟨h1, hasNontangentialLimit_congr_unitDisc (fun z hz ↦ by
    have hne := toComplexFun_sub_ne_zero hφ.1 hz; field_simp [hne]) hm⟩

/-- For upper-half-plane canonical model, `0 ≤ (sMapParabolicPosStep φ ψ).im`. -/
theorem sMapParabolicPosStep_im_nonneg_of_upper {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) (ψ : discCentralizer φ) :
    0 ≤ (sMapParabolicPosStep φ ψ).im := by
  obtain ⟨F, hFd, hFim, _, _, hEq⟩ := perUpper hφ hpos hsign ψ
  exact sMapParabolicPosStep_eq_zero_eval_of_periodic hφ hpos hsign ψ hFd hEq ▸
    hFim 0 zero_mem_unitDisc

/-- For lower-half-plane canonical model, `(sMapParabolicPosStep φ ψ).im ≤ 0`. -/
theorem sMapParabolicPosStep_im_nonpos_of_lower {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = false) (ψ : discCentralizer φ) :
    (sMapParabolicPosStep φ ψ).im ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := conj_posStep_data hφ hpos hsign
  have hc := sMapParabolicPosStep_im_nonneg_of_upper h1 h2 h3 (conjCent ψ)
  rw [sMapParabolicPosStep_conjCent hφ hpos ψ, conj_im] at hc; linarith

private lemma eqOn_const_of_im_nonneg {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F unitDisc)
    (hFi : ∀ ζ ∈ unitDisc, 0 ≤ (F ζ).im) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ unitDisc) (h0 : (F ζ₀).im = 0) :
    EqOn F (fun _ ↦ F ζ₀) unitDisc := by
  let r : ℝ := (F ζ₀).re; have hF0 : F ζ₀ = r := Complex.ext rfl h0
  have hden (ζ) (hζ : ζ ∈ unitDisc) : F ζ - r + I ≠ 0 :=
    TauCeti.add_I_ne_zero_of_im_nonneg (by simpa using hFi ζ hζ)
  let G (ζ : ℂ) := (F ζ - r - I) / (F ζ - r + I); have hG0 : G ζ₀ = -1 := by simp [G, hF0]
  have hGc := eqOn_of_isPreconnected_of_isMaxOn_norm convex_unitDisc.isPreconnected isOpen_unitDisc
    (((hFd.sub_const _).sub_const I).div ((hFd.sub_const _).add_const I) hden) hζ₀ fun ζ hζ ↦ by
      change ‖cayleyUHPToDisc (F ζ - r)‖ ≤ ‖G ζ₀‖; rw [hG0, norm_neg, norm_one]
      exact norm_cayleyUHPToDisc_le_one_of_im_nonneg (by simpa using hFi ζ hζ)
  intro ζ hζ; exact (sub_eq_zero.mp (mul_left_cancel₀ two_ne_zero (by
    simpa using (by linear_combination (div_eq_iff (hden ζ hζ)).mp ((hGc hζ).trans hG0) :
      2 * (F ζ - r) = 0)))).trans hF0.symm

private lemma koenigsFun_conjCent {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = false) (ψ : discCentralizer φ) (z : unitDisc) :
    koenigsFun (conjUnivalentSelfMap φ) ((conjCent ψ).1 z) =
      starRingEnd ℂ (koenigsFun φ (ψ.1 ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩)) := by
  rw [(canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hsign).2]; congr 2; ext
  simp [conjCent, conjUnivalentSelfMap_apply]

private lemma star_mem_koenigsShiftSemigroup_of_lower {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = false) {c : ℂ}
    (hc : c ∈ koenigsShiftSemigroup (conjUnivalentSelfMap φ)) :
    starRingEnd ℂ c ∈ koenigsShiftSemigroup φ := by
  have hcan := (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hsign).2
  rw [mem_koenigsShiftSemigroup_iff]; rintro _ ⟨z, rfl⟩
  obtain ⟨z₁, hz₁⟩ := mem_koenigsShiftSemigroup_iff.mp hc
    (koenigsFun _ ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩) ⟨_, rfl⟩
  refine ⟨⟨starRingEnd ℂ z₁.1, conj_mem_unitDisc_iff.mpr z₁.2⟩, ?_⟩
  have h1 := congrArg (starRingEnd ℂ) ((hcan z₁).symm.trans hz₁)
  rw [hcan] at h1; simpa [conj_conj, map_add] using h1

private lemma eq_tMap_of_sMap_eq_real {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (ψ : discCentralizer φ) (r : ℝ) (hr_eq : sMapParabolicPosStep φ ψ = r) :
    ∃ hr : (r : ℂ) ∈ koenigsShiftSemigroup φ, ψ = tMap φ hφ.1 ⟨r, hr⟩ := by
  refine posStep_upper_wlog (P := fun φ₀ ↦ ∀ hφ₀ : HolSelfMap.IsParabolic φ₀.toHolMap,
      ∀ ψ₀ : discCentralizer φ₀, sMapParabolicPosStep φ₀ ψ₀ = r →
      ∃ hr : (r : ℂ) ∈ koenigsShiftSemigroup φ₀, ψ₀ = tMap φ₀ hφ₀.1 ⟨r, hr⟩)
    (fun φ₀ hφ₀ hpos₀ hsign₀ hφ₀' ψ₀ hs₀ ↦ ?_)
    (fun φ₀ hφ₀ hpos₀ hsign₀ hc hφ₀' ψ₀ hs₀ ↦ ?_) hφ hpos hφ ψ hr_eq
  · obtain ⟨F, hFd, hFim, _, _, hEq⟩ := perUpper hφ₀ hpos₀ hsign₀ ψ₀
    have hF0 := (sMapParabolicPosStep_eq_zero_eval_of_periodic hφ₀ hpos₀ hsign₀ ψ₀ hFd hEq)
      |>.symm.trans hs₀
    have hEq_r (z : unitDisc) : koenigsFun φ₀ (ψ₀.1 z) = koenigsFun φ₀ z + r := by
      dsimp only at hEq; rw [hEq z, eqOn_const_of_im_nonneg hFd hFim zero_mem_unitDisc
        (by rw [hF0, ofReal_im]) (expTwoPiI_mem_unitDisc_iff.mpr
          (koenigsFun_im_pos_of_upper hφ₀ hpos₀ hsign₀ z)), hF0]
    have hr : (r : ℂ) ∈ koenigsShiftSemigroup φ₀ :=
      mem_koenigsShiftSemigroup_iff.mpr fun _ ⟨z, hz⟩ ↦ ⟨ψ₀.1 z, hz ▸ hEq_r z⟩
    exact ⟨hr, Subtype.ext <| UnivalentMap.ext fun z ↦ koenigsFun_injective φ₀ <| by
      change koenigsFun φ₀ (ψ₀.1 z) = koenigsFun φ₀ ((tMap φ₀ hφ₀'.1 ⟨r, hr⟩).1 z)
      rw [koenigsFun_tMap, hEq_r z]⟩
  · obtain ⟨hr_c, hψ_c⟩ := hc (isParabolic_conj_iff.mpr hφ₀) (conjCent ψ₀)
      (by rw [sMapParabolicPosStep_conjCent hφ₀ hpos₀ ψ₀, hs₀, conj_ofReal])
    have hr : (r : ℂ) ∈ koenigsShiftSemigroup φ₀ := by
      simpa using star_mem_koenigsShiftSemigroup_of_lower hφ₀ hpos₀ hsign₀ hr_c
    refine ⟨hr, Subtype.ext <| UnivalentMap.ext fun z ↦ koenigsFun_injective φ₀ ?_⟩
    change koenigsFun φ₀ (ψ₀.1 z) = koenigsFun φ₀ ((tMap φ₀ hφ₀'.1 ⟨r, hr⟩).1 z)
    let z' : unitDisc := ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩
    have hkc := congrArg (starRingEnd ℂ) (congrArg (fun x : discCentralizer
      (conjUnivalentSelfMap φ₀) ↦ koenigsFun (conjUnivalentSelfMap φ₀) (x.1 z')) hψ_c)
    rw [koenigsFun_conjCent hφ₀ hpos₀ hsign₀, koenigsFun_tMap,
      (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ₀ hpos₀ hsign₀).2,
      show (⟨starRingEnd ℂ z'.1, conj_mem_unitDisc_iff.mpr z'.2⟩ : unitDisc) = z from
        Subtype.ext (conj_conj z.1)] at hkc
    simp only [map_add, conj_conj, conj_ofReal] at hkc
    exact hkc.trans (koenigsFun_tMap φ₀ hφ₀'.1 ⟨r, hr⟩ z).symm

/-- **Theorem `\label{Thm:PHS-S}` Part (A)**: `sMapParabolicPosStep φ ψ = 0 ↔ ψ = 1`. -/
@[simp] theorem sMapParabolicPosStep_eq_zero_iff {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) {ψ : discCentralizer φ} :
    sMapParabolicPosStep φ ψ = 0 ↔ ψ = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨_, hψ⟩ := eq_tMap_of_sMap_eq_real hφ hpos ψ 0 (by simpa using h0)
    exact hψ.trans ((congrArg (tMap φ hφ.1) (Subtype.ext ofReal_zero)).trans (tMap_zero φ hφ.1))
  subst h1; have := stolz_neBot hφ
  exact (hasNontangentialLimit_iff.mp (hasNontangentialLimit_congr_unitDisc (fun z hz ↦ by
    rw [Submonoid.coe_one, (1 : UnivalentSelfMap unitDisc).toHolMap.toComplexFun_apply_of_mem hz]
    simp) (hasNontangentialLimit_const 0 _)) 2 one_lt_two).limUnder_eq

/-- `sMapParabolicPosStep φ 1 = 0`. -/
@[simp] theorem sMapParabolicPosStep_one {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    sMapParabolicPosStep φ 1 = 0 := (sMapParabolicPosStep_eq_zero_iff hφ hpos).mpr rfl

/-- **Theorem `\label{Thm:PHS-S}` Part (B)**: `sMapParabolicPosStep φ` is an additive
homomorphism `(discCentralizer φ, *) → (ℂ, +)`. -/
theorem sMapParabolicPosStep_mul {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (ψ₁ ψ₂ : discCentralizer φ) :
    sMapParabolicPosStep φ (ψ₁ * ψ₂) =
      sMapParabolicPosStep φ ψ₁ + sMapParabolicPosStep φ ψ₂ := by
  refine posStep_upper_wlog (P := fun φ₀ ↦ ∀ ψ₁₀ ψ₂₀ : discCentralizer φ₀, sMapParabolicPosStep
      φ₀ (ψ₁₀ * ψ₂₀) = sMapParabolicPosStep φ₀ ψ₁₀ + sMapParabolicPosStep φ₀ ψ₂₀)
    (fun φ₀ hφ₀ hpos₀ hsign₀ ψ₁₀ ψ₂₀ ↦ ?_) (fun φ₀ hφ₀ hpos₀ _ hc ψ₁₀ ψ₂₀ ↦
      (starRingEnd ℂ).injective <| by rw [← sMapParabolicPosStep_conjCent hφ₀ hpos₀,
        show conjCent (ψ₁₀ * ψ₂₀) = conjCent ψ₁₀ * conjCent ψ₂₀ from Subtype.ext
          (conjUnivalentSelfMap_mul ψ₁₀.1 ψ₂₀.1), hc, sMapParabolicPosStep_conjCent hφ₀ hpos₀,
        sMapParabolicPosStep_conjCent hφ₀ hpos₀, map_add]) hφ hpos ψ₁ ψ₂
  obtain ⟨F₁, hF₁d, _, _, _, hEq₁⟩ := perUpper hφ₀ hpos₀ hsign₀ ψ₁₀
  obtain ⟨F₂, hF₂d, hF₂i, _, _, hEq₂⟩ := perUpper hφ₀ hpos₀ hsign₀ ψ₂₀
  let F (ζ : ℂ) := F₂ ζ + F₁ (ζ * expTwoPiI (F₂ ζ))
  have hFd : DifferentiableOn ℂ F unitDisc := hF₂d.add <| hF₁d.comp (differentiableOn_id.mul
    (differentiable_expTwoPiI.comp_differentiableOn hF₂d)) fun ζ hζ ↦ by
      rw [mem_unitDisc_iff, norm_mul, norm_expTwoPiI]; exact (mul_le_of_le_one_right
        (norm_nonneg ζ) (Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <| mul_nonneg (by positivity)
          (hF₂i ζ hζ))).trans_lt (mem_unitDisc_iff.mp hζ)
  rw [sMapParabolicPosStep_eq_zero_eval_of_periodic hφ₀ hpos₀ hsign₀ (ψ₁₀ * ψ₂₀) hFd (fun z ↦ by
      change koenigsFun φ₀ (ψ₁₀.1 (ψ₂₀.1 z)) = _; dsimp only at hEq₁ hEq₂
      rw [hEq₁ (ψ₂₀.1 z), hEq₂ z, expTwoPiI_add]; dsimp only [F]; ring),
    sMapParabolicPosStep_eq_zero_eval_of_periodic hφ₀ hpos₀ hsign₀ ψ₁₀ hF₁d hEq₁,
    sMapParabolicPosStep_eq_zero_eval_of_periodic hφ₀ hpos₀ hsign₀ ψ₂₀ hF₂d hEq₂]
  dsimp only [F]; simp [add_comm]

private lemma montel_periodic_subseq (F_n : ℕ → ℂ → ℂ)
    (hFd : ∀ n, DifferentiableOn ℂ (F_n n) unitDisc)
    (hFim : ∀ n, ∀ ζ ∈ unitDisc, 0 ≤ (F_n n ζ).im)
    (hne1 : ∃ ζ₀ ∈ unitDisc, ∃ w₀ : ℂ, 0 ≤ w₀.im ∧ Tendsto (fun n ↦ F_n n ζ₀) atTop (𝓝 w₀)) :
    ∃ (k : ℕ → ℕ) (F : ℂ → ℂ), StrictMono k ∧ DifferentiableOn ℂ F unitDisc ∧
      (∀ ζ ∈ unitDisc, 0 ≤ (F ζ).im) ∧
      TendstoLocallyUniformlyOn (fun m ↦ F_n (k m)) F atTop unitDisc := by
  let G_n (n : ℕ) (ζ : ℂ) := cayleyUHPToDisc (F_n n ζ)
  obtain ⟨k, G, hk, hGd, hGc⟩ := TauCeti.montel isOpen_unitDisc (fun n ↦ by
      change DifferentiableOn ℂ (fun ζ ↦ cayleyUHPToDisc (F_n n ζ)) unitDisc
      rw [cayleyUHPToDisc_def]; exact TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.comp
        (hFd n) (hFim n)) (TauCeti.isLocallyBoundedOn_of_forall_norm_le fun n ζ hζ ↦
      norm_cayleyUHPToDisc_le_one_of_im_nonneg (hFim n ζ hζ))
  have hGle (ζ) (hζ : ζ ∈ unitDisc) : ‖G ζ‖ ≤ 1 := le_of_tendsto (hGc.tendsto_at hζ).norm
    (Eventually.of_forall fun m ↦ norm_cayleyUHPToDisc_le_one_of_im_nonneg (hFim (k m) ζ hζ))
  obtain ⟨ζ₀, hζ₀, w₀, hw₀i, hw₀l⟩ := hne1; have hw₀I := TauCeti.add_I_ne_zero_of_im_nonneg hw₀i
  have hGζ₀ : G ζ₀ ≠ 1 := by
    rw [tendsto_nhds_unique (hGc.tendsto_at hζ₀) (((continuousAt_id.sub continuousAt_const).div
      (continuousAt_id.add continuousAt_const) hw₀I).tendsto.comp (hw₀l.comp hk.tendsto_atTop))]
    exact cayleyUHPToDisc_ne_one hw₀I
  have hG1 (ζ) (hζ : ζ ∈ unitDisc) : G ζ ≠ 1 := fun h1 ↦ hGζ₀
    (((eqOn_of_isPreconnected_of_isMaxOn_norm convex_unitDisc.isPreconnected isOpen_unitDisc hGd
      hζ fun u hu ↦ by simpa [h1] using hGle u hu) hζ₀).trans h1)
  have hc : DifferentiableOn ℂ cayleyDiscToUHP {w : ℂ | w ≠ 1} := by
    rw [cayleyDiscToUHP_def]; exact fun _ hw ↦
      (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hw).differentiableAt.differentiableWithinAt
  refine ⟨k, cayleyDiscToUHP ∘ G, hk, hc.comp hGd hG1, fun ζ hζ ↦ by
    rw [Function.comp_apply, im_cayleyDiscToUHP]; exact div_nonneg
      (sub_nonneg.mpr ((sq_le_one_iff₀ (norm_nonneg _)).mpr (hGle ζ hζ))) (sq_nonneg _), ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_unitDisc] at hGc ⊢; intro K hKD hK
  have hGK := hK.image_of_continuousOn (hGd.continuousOn.mono hKD)
  obtain ⟨δ, hδ, hδs⟩ := hGK.exists_cthickening_subset_open isOpen_ne
    (by rintro _ ⟨ζ, hζK, rfl⟩; exact hG1 ζ (hKD hζK))
  rw [tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨η, hη, hu⟩ := uniformContinuousOn_iff.mp
    (hGK.cthickening.uniformContinuousOn_of_continuous (hc.continuousOn.mono hδs)) ε hε
  filter_upwards [tendstoUniformlyOn_iff.mp (hGc K hKD hK) (min δ η) (lt_min hδ hη)]
    with m hm ζ hζK
  simpa only [Function.comp_apply, G_n, cayleyDiscToUHP_cayleyUHPToDisc
      (TauCeti.add_I_ne_zero_of_im_nonneg (hFim (k m) ζ (hKD hζK)))] using
    hu _ (self_subset_cthickening _ (mem_image_of_mem G hζK)) _ (closedBall_subset_cthickening
      (mem_image_of_mem G hζK) δ <| by
        rw [mem_closedBall, dist_comm]; exact (hm ζ hζK).le.trans (min_le_left _ _))
      ((hm ζ hζK).trans_le (min_le_right _ _))

private lemma continuous_conjUnivalentSelfMap : Continuous
    (conjUnivalentSelfMap : UnivalentSelfMap unitDisc → UnivalentSelfMap unitDisc) := by
  rw [continuous_iff_continuousAt]; intro φ₀
  rw [ContinuousAt, UnivalentMap.isInducing_toHolMap.tendsto_nhds_iff,
    HolMap.tendsto_holMap_iff_forall_isCompact_tendstoUniformlyOn isOpen_unitDisc]; intro K hKD hK
  have hl := (HolMap.tendsto_holMap_iff_forall_isCompact_tendstoUniformlyOn isOpen_unitDisc).mp
    (UnivalentMap.isInducing_toHolMap.continuous.tendsto φ₀) (starRingEnd ℂ '' K)
    (by rintro _ ⟨z, hzK, rfl⟩; exact conj_mem_unitDisc_iff.mpr (hKD hzK))
    (hK.image continuous_conj)
  rw [tendstoUniformlyOn_iff] at hl ⊢; intro ε hε; filter_upwards [hl ε hε] with φ hφ z hzK
  simpa only [Function.comp_apply, ← UnivalentMap.toComplexFun_def,
    conjUnivalentSelfMap_toComplexFun _ (hKD hzK), dist_eq_norm, ← map_sub, norm_conj] using
    hφ (starRingEnd ℂ z) ⟨z, hzK, rfl⟩

/-- **Theorem `\label{Thm:PHS-S}` Part (C)**: `sMapParabolicPosStep φ` is continuous on
`discCentralizer φ`. -/
@[continuity] theorem continuous_sMapParabolicPosStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    Continuous (sMapParabolicPosStep φ) := by
  refine posStep_upper_wlog (P := fun φ₀ ↦ Continuous (sMapParabolicPosStep φ₀))
    (fun φ₀ hφ₀ hpos₀ hsign₀ ↦ ?_) (fun φ₀ hφ₀ hpos₀ _ hc ↦ by
      rw [show sMapParabolicPosStep φ₀ = fun ψ ↦ starRingEnd ℂ (sMapParabolicPosStep
          (conjUnivalentSelfMap φ₀) (conjCent ψ)) from funext fun ψ ↦ by
          rw [sMapParabolicPosStep_conjCent hφ₀ hpos₀ ψ, conj_conj]]
      exact continuous_conj.comp (hc.comp ((continuous_conjUnivalentSelfMap.comp
        continuous_subtype_val).subtype_mk _))) hφ hpos
  have := UnivalentMap.firstCountableTopology (E := unitDisc) isOpen_unitDisc
  rw [continuous_iff_seqContinuous]; intro ψ_n ψ₀ hlim
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  choose F_n hFd hFim _ _ hEq using fun m ↦ perUpper hφ₀ hpos₀ hsign₀ (ψ_n (ns m))
  let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩; let ζ₀ := expTwoPiI (koenigsFun φ₀ z₀)
  have hζ₀ := expTwoPiI_mem_unitDisc_iff.mpr (koenigsFun_im_pos_of_upper hφ₀ hpos₀ hsign₀ z₀)
  have hev (z : unitDisc) : Tendsto (fun m ↦ koenigsFun φ₀ ((ψ_n (ns m)).1 z)) atTop
      (𝓝 (koenigsFun φ₀ (ψ₀.1 z))) := ((koenigsFun_mdifferentiable φ₀).continuous.tendsto _).comp
    <| ((HolMap.continuous_eval z).tendsto _).comp <|
      UnivalentMap.isInducing_toHolMap.continuous.tendsto ψ₀.1 |>.comp
        (continuous_subtype_val.tendsto ψ₀ |>.comp (hlim.comp hns))
  have hkl := (hev z₀).sub_const (koenigsFun φ₀ z₀)
  obtain ⟨k, F, hk, hF_d, _, hFc⟩ := montel_periodic_subseq F_n hFd hFim ⟨ζ₀, hζ₀, _,
    ge_of_tendsto (continuous_im.continuousAt.tendsto.comp hkl) (Eventually.of_forall fun m ↦ by
      change 0 ≤ (koenigsFun φ₀ ((ψ_n (ns m)).1 z₀) - koenigsFun φ₀ z₀).im
      rw [hEq m z₀, add_sub_cancel_left]; exact hFim m ζ₀ hζ₀),
    hkl.congr fun m ↦ by rw [hEq m z₀, add_sub_cancel_left]⟩
  have hEq₀ (z : unitDisc) : koenigsFun φ₀ (ψ₀.1 z) =
      koenigsFun φ₀ z + F (expTwoPiI (koenigsFun φ₀ z)) :=
    tendsto_nhds_unique (((hev z).comp hk.tendsto_atTop).congr fun m ↦ hEq (k m) z)
      (tendsto_const_nhds.add (hFc.tendsto_at (expTwoPiI_mem_unitDisc_iff.mpr
        (koenigsFun_im_pos_of_upper hφ₀ hpos₀ hsign₀ z))))
  refine ⟨k, ?_⟩; rw [sMapParabolicPosStep_eq_zero_eval_of_periodic hφ₀ hpos₀ hsign₀ ψ₀ hF_d hEq₀]
  exact (hFc.tendsto_at zero_mem_unitDisc).congr fun m ↦
    (sMapParabolicPosStep_eq_zero_eval_of_periodic hφ₀ hpos₀ hsign₀ (ψ_n (ns (k m)))
      (hFd (k m)) (hEq (k m))).symm

/-- **Theorem `\label{Thm:PHS-S}` Part (D)**: the image `Set.range (sMapParabolicPosStep φ)`
is closed in `ℂ`. -/
theorem isClosed_range_sMapParabolicPosStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    IsClosed (Set.range (sMapParabolicPosStep φ)) := by
  refine posStep_upper_wlog (P := fun φ₀ ↦ IsClosed (range (sMapParabolicPosStep φ₀)))
    (fun φ₀ hφ₀ hpos₀ hsign₀ ↦ ?_) (fun φ₀ hφ₀ hpos₀ _ hc ↦ ?_) hφ hpos
  · refine IsSeqClosed.isClosed fun c_n c hc_mem hc_lim ↦ ?_; choose ψ_n hψ_eq using hc_mem
    choose F_n hFd hFim hg_inj hg_maps hEq using fun n ↦ perUpper hφ₀ hpos₀ hsign₀ (ψ_n n)
    have hF0l : Tendsto (fun n ↦ F_n n 0) atTop (𝓝 c) := hc_lim.congr fun n ↦ by
      rw [← hψ_eq n]
      exact sMapParabolicPosStep_eq_zero_eval_of_periodic hφ₀ hpos₀ hsign₀ (ψ_n n) (hFd n) (hEq n)
    obtain ⟨k, F, hk, hF_d, hF_i, hF_conv⟩ := montel_periodic_subseq F_n hFd hFim
      ⟨0, zero_mem_unitDisc, c, ge_of_tendsto (continuous_im.continuousAt.tendsto.comp hc_lim)
        (Eventually.of_forall fun n ↦ by
          change 0 ≤ (c_n n).im; rw [← hψ_eq n]
          exact sMapParabolicPosStep_im_nonneg_of_upper hφ₀ hpos₀ hsign₀ (ψ_n n)), hF0l⟩
    have hFc : F 0 = c :=
      tendsto_nhds_unique (hF_conv.tendsto_at zero_mem_unitDisc) (hF0l.comp hk.tendsto_atTop)
    let g_m (m : ℕ) (w : ℂ) := w + F_n (k m) (expTwoPiI w); let g (w : ℂ) := w + F (expTwoPiI w)
    have hg_conv : TendstoLocallyUniformlyOn g_m g atTop upperHalfPlaneSet :=
      (TendstoUniformlyOn.tendstoLocallyUniformlyOn (F := fun _ ↦ id) fun _ hu ↦
        Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu).add (hF_conv.comp expTwoPiI
        (fun _ hw ↦ expTwoPiI_mem_unitDisc_iff.mpr hw)
        differentiable_expTwoPiI.continuous.continuousOn)
    have hg_inj_all : InjOn g upperHalfPlaneSet := (TauCeti.hurwitz_injOn isOpen_upperHalfPlaneSet
      isConnected_upperHalfPlaneSet.isPreconnected (Eventually.of_forall fun m ↦
        differentiableOn_periodic_of_unitDisc (hFd (k m))) hg_conv
      (Frequently.of_forall fun m ↦ hg_inj (k m))).resolve_right fun ⟨v, hconst⟩ ↦ by
        let n := Nat.floor (max v.im 0) + 1
        have hw : I * (n : ℂ) ∈ upperHalfPlaneSet := by
          rw [mem_upperHalfPlaneSet_iff]; simpa [n] using Nat.cast_add_one_pos _
        linarith [congrArg Complex.im (hconst _ hw), show (n : ℝ) ≤ (g (I * (n : ℂ))).im by
            change (I * (n : ℂ)).im + (F _).im ≥ n
            simpa using hF_i _ (expTwoPiI_mem_unitDisc_iff.mpr hw), show v.im < (n : ℝ) from
          (le_max_left v.im 0).trans_lt (by simpa [n] using Nat.lt_floor_add_one (max v.im 0))]
    have hds := koenigsDom_subset_upperHalfPlaneSet_of_upper hφ₀ hpos₀ hsign₀
    have hg_maps_dom : MapsTo g (koenigsDom φ₀) (koenigsDom φ₀) := fun w hw ↦ by
      by_contra hv; refine TauCeti.hurwitz_forall_ne (isOpen_koenigsDom φ₀) (by
          rw [koenigsDom_eq_image_discToComplexFun]; exact convex_unitDisc.isPreconnected.image _
            (differentiableOn_discToComplexFun_koenigsFun φ₀).continuousOn)
        (Eventually.of_forall fun m ↦ (differentiableOn_periodic_of_unitDisc (hFd (k m))).mono hds)
        (hg_conv.mono hds) (v := g w) (Frequently.of_forall fun m u hu hmu ↦
          hv (hmu ▸ hg_maps (k m) hu)) (fun hconst ↦ ?_) w hw rfl
      obtain ⟨w₀, hw₀⟩ := koenigsDom_nonempty φ₀
      obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp (isOpen_koenigsDom φ₀) w₀ hw₀
      have hw₁ : w₀ + ((r / 2 : ℝ) : ℂ) ∈ koenigsDom φ₀ :=
        hrb <| by simpa [mem_ball, dist_eq_norm, abs_of_pos hr] using half_lt_self hr
      exact (fun h ↦ (half_pos hr).ne' (ofReal_eq_zero.mp (by linear_combination h)))
        (hg_inj_all (hds hw₁) (hds hw₀) ((hconst _ hw₁).trans (hconst _ hw₀).symm))
    obtain ⟨ψ, hEq_ψ⟩ := exists_koenigsConjSelfMap φ₀
      ((differentiableOn_periodic_of_unitDisc hF_d).mono hds) (hg_inj_all.mono hds) hg_maps_dom
    have hψm : ψ ∈ discCentralizer φ₀ :=
      (mem_discCentralizer_iff_periodic_of_isParabolic_posStep_upper hφ₀ hpos₀ hsign₀ ψ).mpr
        ⟨F, hF_d, hF_i, hg_inj_all, hg_maps_dom, hEq_ψ⟩
    exact ⟨⟨ψ, hψm⟩, by rw [sMapParabolicPosStep_eq_zero_eval_of_periodic hφ₀ hpos₀ hsign₀
      ⟨ψ, hψm⟩ hF_d hEq_ψ, hFc]⟩
  · have himg : range (sMapParabolicPosStep φ₀) =
        (starRingEnd ℂ) ⁻¹' range (sMapParabolicPosStep (conjUnivalentSelfMap φ₀)) := by
      ext c; refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨conjCent ψ, by
        rw [sMapParabolicPosStep_conjCent hφ₀ hpos₀, hψ]⟩, fun ⟨ψ', h⟩ ↦
        ⟨⟨conjUnivalentSelfMap ψ'.1, by simpa [conjUnivalentSelfMap_conj] using
          mem_discCentralizer_conj_iff.mp ψ'.2⟩, (starRingEnd ℂ).injective <| by
          rw [← sMapParabolicPosStep_conjCent hφ₀ hpos₀, show conjCent ⟨conjUnivalentSelfMap ψ'.1,
            _⟩ = ψ' from Subtype.ext (conjUnivalentSelfMap_conj ψ'.1), h]⟩⟩
    exact himg ▸ hc.preimage continuous_conj

/-- **Remark `\label{RM_left-inverse}`**: `sMapParabolicPosStep φ` is a left inverse of
`tMap φ hφ.1`. -/
@[simp] theorem sMapParabolicPosStep_tMap {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (b : koenigsShiftSemigroup φ) : sMapParabolicPosStep φ (tMap φ hφ.1 b) = b.1 := by
  by_cases hsign : canonicalHalfPlaneSign φ = true
  · exact sMapParabolicPosStep_eq_zero_eval_of_periodic hφ hpos hsign (tMap φ hφ.1 b)
      (differentiableOn_const b.1) (fun z ↦ koenigsFun_tMap φ hφ.1 b z)
  · have hs := Bool.eq_false_iff.mpr hsign; obtain ⟨h1, h2, h3⟩ := conj_posStep_data hφ hpos hs
    exact (starRingEnd ℂ).injective <| sMapParabolicPosStep_conjCent hφ hpos _ ▸
      sMapParabolicPosStep_eq_zero_eval_of_periodic h1 h2 h3 (conjCent (tMap φ hφ.1 b))
        (differentiableOn_const (starRingEnd ℂ b.1)) fun z ↦ by
          rw [koenigsFun_conjCent hφ hpos hs _ z, koenigsFun_tMap, map_add,
            (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hs).2]

/-- **Theorem `\label{Thm:PHS-S}` Part (E) (preimage characterization)**:
`sMapParabolicPosStep φ ψ` is real if and only if `ψ = tMap φ hφ.1 ⟨r, hr⟩` for a unique real
`r ∈ koenigsShiftSemigroup φ`. -/
theorem sMapParabolicPosStep_mem_real_iff {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) (ψ : discCentralizer φ) :
    sMapParabolicPosStep φ ψ ∈ Set.range Complex.ofReal ↔
      ∃ (r : ℝ) (hr : (r : ℂ) ∈ koenigsShiftSemigroup φ), ψ = tMap φ hφ.1 ⟨r, hr⟩ :=
  ⟨fun ⟨r, hr_eq⟩ ↦ ⟨r, eq_tMap_of_sMap_eq_real hφ hpos ψ r hr_eq.symm⟩,
    fun ⟨r, _, hψ_eq⟩ ↦ ⟨r, by rw [hψ_eq, sMapParabolicPosStep_tMap hφ hpos]⟩⟩

/-- **Theorem `\label{Thm:PHS-S}` Part (E) (real slice equality)**:
`Set.range (sMapParabolicPosStep φ) ∩ ℝ = koenigsShiftSemigroup φ ∩ ℝ`, with unique preimages
under `tMap φ hφ.1`. -/
theorem range_sMapParabolicPosStep_inter_real {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    Set.range (sMapParabolicPosStep φ) ∩ Set.range Complex.ofReal =
      koenigsShiftSemigroup φ ∩ Set.range Complex.ofReal := by
  ext c; refine ⟨?_, fun ⟨hcm, hcR⟩ ↦
    ⟨⟨tMap φ hφ.1 ⟨c, hcm⟩, sMapParabolicPosStep_tMap hφ hpos ⟨c, hcm⟩⟩, hcR⟩⟩
  rintro ⟨⟨ψ, rfl⟩, hcR⟩
  obtain ⟨r, hr, hψ⟩ := (sMapParabolicPosStep_mem_real_iff hφ hpos ψ).mp hcR
  exact ⟨(show sMapParabolicPosStep φ ψ = r by rw [hψ, sMapParabolicPosStep_tMap hφ hpos]) ▸ hr,
    hcR⟩

end TheoremPHSS

/-! ### Part 3: Simultaneous Abel Constant Uniqueness (`Remark \label{Rem:cinPHP}`) -/
section SimultaneousAbelConstant

/-- **Remark `\label{Rem:cinPHP}`**: for parabolic positive-step `φ` and `ψ ∈ discCentralizer φ`,
`sMapParabolicPosStep φ ψ` is the unique complex constant `c` admitting a univalent simultaneous
solution `h_* : unitDisc → ℂ` to `h_* ∘ φ = h_* + 1` and `h_* ∘ ψ = h_* + c`. -/
theorem unique_abel_const_of_isParabolic_posStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (ψ : discCentralizer φ) {hstar : unitDisc → ℂ}
    (hh_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hstar) (hh_inj : Function.Injective hstar) {c : ℂ}
    (hstar_φ : ∀ z : unitDisc, hstar (φ z) = hstar z + 1)
    (hstar_ψ : ∀ z : unitDisc, hstar (ψ.1 z) = hstar z + c) :
    c = sMapParabolicPosStep φ ψ := by
  by_cases h1 : ψ = 1
  · subst h1; rw [sMapParabolicPosStep_one hφ hpos]
    exact add_eq_left.mp (hstar_ψ ⟨0, zero_mem_unitDisc⟩).symm
  have hne : ψ.1 ≠ 1 := fun e ↦ h1 (Subtype.ext e)
  obtain ⟨hψp, hψd⟩ :=
    isParabolic_and_denjoyWolffPoint_eq_of_mem_discCentralizer_of_posStep hφ hpos ψ.2 hne
  have hdiv := hasNontangentialLimit_div
    (hψd ▸ hasNontangentialLimit_deriv_mul_sub_of_abel hψp hh_diff hh_inj (fun h0 ↦ hne <|
      UnivalentMap.ext fun z ↦ hh_inj <| by rw [hstar_ψ z, h0, add_zero]; rfl) hstar_ψ)
    (hasNontangentialLimit_deriv_mul_sub_of_abel hφ hh_diff hh_inj one_ne_zero hstar_φ) one_ne_zero
  have hdk (z) (hz : z ∈ unitDisc) : deriv (discToComplexFun hstar) z ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn (differentiableOn_discToComplexFun_of_mdifferentiable hh_diff)
      isOpen_ball (fun z₁ hz₁ z₂ hz₂ hEq ↦ congrArg Subtype.val <| hh_inj <| by
        simpa [discToComplexFun_apply_of_mem _ hz₁, discToComplexFun_apply_of_mem _ hz₂] using
          hEq) hz
  rw [div_one] at hdiv; exact hasNontangentialLimit_eq hφ.1.norm_denjoyWolffPoint
    (hasNontangentialLimit_congr_unitDisc (fun z hz ↦ by field_simp [hdk z hz]) hdiv)
    (hasNontangentialLimit_sMapParabolicPosStep hφ hpos ψ).1

end SimultaneousAbelConstant

/-! ### Part 4: Unified `sMapParabolic`, `CR_parabolic-second-der`, and `RM_rigidity` -/
section SecondOrderAngularRigidity

/-- Unified `S`-map `sMapParabolic φ ψ := ∠lim_{z → τ} (ψ(z) - z) / (φ(z) - z)` valid for all
parabolic self-maps `φ : UnivalentSelfMap unitDisc` (both zero and positive hyperbolic step). -/
@[expose] def sMapParabolic (φ : UnivalentSelfMap unitDisc) (ψ : discCentralizer φ) : ℂ :=
  limUnder (𝓝[Complex.stolzRegion (HolSelfMap.denjoyWolffPoint φ.toHolMap) 2]
      (HolSelfMap.denjoyWolffPoint φ.toHolMap))
    (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
      (φ.toHolMap.toComplexFun z - z))

/-- Definitional formula for `sMapParabolic`. -/
lemma sMapParabolic_def (φ : UnivalentSelfMap unitDisc) (ψ : discCentralizer φ) :
    sMapParabolic φ ψ =
      limUnder (𝓝[Complex.stolzRegion (HolSelfMap.denjoyWolffPoint φ.toHolMap) 2]
          (HolSelfMap.denjoyWolffPoint φ.toHolMap))
        (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
          (φ.toHolMap.toComplexFun z - z)) := rfl

/-- Identification of `sMapParabolic` with `sMapParabolicZeroStep`. -/
lemma sMapParabolic_eq_zeroStep (φ : UnivalentSelfMap unitDisc) (ψ : discCentralizer φ) :
    sMapParabolic φ ψ = sMapParabolicZeroStep φ ψ := rfl

/-- Identification of `sMapParabolic` with `sMapParabolicPosStep`. -/
lemma sMapParabolic_eq_posStep (φ : UnivalentSelfMap unitDisc) (ψ : discCentralizer φ) :
    sMapParabolic φ ψ = sMapParabolicPosStep φ ψ := rfl

/-- Nontangential limit existence for the unified `S`-map `sMapParabolic`. -/
theorem hasNontangentialLimit_sMapParabolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (ψ : discCentralizer φ) :
    Complex.HasNontangentialLimit
      (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
        (φ.toHolMap.toComplexFun z - z))
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) (sMapParabolic φ ψ) := by
  by_cases h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap
  exacts [hasNontangentialLimit_sMapParabolicZeroStep hφ h0 ψ,
    (hasNontangentialLimit_sMapParabolicPosStep hφ h0 ψ).1]

/-- Kernel characterization `sMapParabolic φ ψ = 0 ↔ ψ = 1`. -/
@[simp] theorem sMapParabolic_eq_zero_iff {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) {ψ : discCentralizer φ} :
    sMapParabolic φ ψ = 0 ↔ ψ = 1 := by
  by_cases h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap
  exacts [sMapParabolicZeroStep_eq_zero_iff hφ h0, sMapParabolicPosStep_eq_zero_iff hφ h0]

/-- Identity property `sMapParabolic φ 1 = 0`. -/
@[simp] theorem sMapParabolic_one {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) : sMapParabolic φ 1 = 0 :=
  (sMapParabolic_eq_zero_iff hφ).mpr rfl

/-- Additivity of the unified `S`-map `sMapParabolic`. -/
theorem sMapParabolic_mul {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (ψ₁ ψ₂ : discCentralizer φ) :
    sMapParabolic φ (ψ₁ * ψ₂) = sMapParabolic φ ψ₁ + sMapParabolic φ ψ₂ := by
  by_cases h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap
  exacts [sMapParabolicZeroStep_mul hφ h0 ψ₁ ψ₂, sMapParabolicPosStep_mul hφ h0 ψ₁ ψ₂]

/-- Left-inverse property `sMapParabolic φ (tMap φ hφ.1 b) = b`. -/
@[simp] theorem sMapParabolic_tMap {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (b : koenigsShiftSemigroup φ) :
    sMapParabolic φ (tMap φ hφ.1 b) = b.1 := by
  by_cases h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap
  exacts [sMapParabolicZeroStep_tMap hφ h0 b, sMapParabolicPosStep_tMap hφ h0 b]

/-- Continuity of the unified `S`-map `sMapParabolic φ`. -/
@[continuity] theorem continuous_sMapParabolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) : Continuous (sMapParabolic φ) := by
  by_cases h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap
  exacts [continuous_sMapParabolicZeroStep hφ h0, continuous_sMapParabolicPosStep hφ h0]

/-- For `n : ℕ`, `tMap φ hφ n = φ ^ n`. -/
theorem tMap_natCast {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (n : ℕ) :
    (tMap φ hφ ⟨(n : ℂ), natCast_mem_koenigsShiftSemigroup hφ n⟩ :
      UnivalentSelfMap unitDisc) = φ ^ n := by
  induction n with | zero => simp | succ k ih =>
    have h := congrArg Subtype.val (tMap_add φ hφ
      ⟨(k : ℂ), natCast_mem_koenigsShiftSemigroup hφ k⟩ ⟨1, one_mem_koenigsShiftSemigroup hφ⟩)
    rw [Submonoid.coe_mul, ih, tMap_one, ← pow_succ] at h
    exact (congrArg (fun x ↦ (tMap φ hφ x).1) (Subtype.ext (by push_cast; rfl))).trans h

/-- For an automorphism `φ` and `k : ℤ`, `tMap φ hφ k = zpowAut isOpen_unitDisc haut k`. -/
theorem tMap_intCast_of_isAutomorphism {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (haut : φ.IsAutomorphism) (k : ℤ) :
    (tMap φ hφ ⟨(k : ℂ), intCast_mem_koenigsShiftSemigroup_of_isAutomorphism hφ haut k⟩ :
      UnivalentSelfMap unitDisc) = UnivalentSelfMap.zpowAut isOpen_unitDisc haut k := by
  let tm (j : ℤ) :=
    (tMap φ hφ ⟨(j : ℂ), intCast_mem_koenigsShiftSemigroup_of_isAutomorphism hφ haut j⟩).1
  have tm_add (i j : ℤ) : tm (i + j) = tm i * tm j := by
    dsimp only [tm]; rw [← Submonoid.coe_mul, ← tMap_add]; congr 2; ext; push_cast; rfl
  have tm0 : tm 0 = 1 := (congrArg (fun x ↦ (tMap φ hφ x).1) (Subtype.ext Int.cast_zero)).trans
    (congrArg Subtype.val (tMap_zero φ hφ))
  have hm1 : tm (-1) = UnivalentSelfMap.autInv isOpen_unitDisc haut := by
    have hmul : tm (-1) * φ = 1 := by
      rw [← (by simpa [tm] using tMap_one φ hφ : tm 1 = φ), ← tm_add]; norm_num; exact tm0
    rw [← mul_one (tm (-1)), ← UnivalentSelfMap.mul_autInv isOpen_unitDisc haut, ← mul_assoc,
      hmul, one_mul]
  have hneg (n : ℕ) : tm (-(n : ℤ)) = (UnivalentSelfMap.autInv isOpen_unitDisc haut) ^ n :=
    Nat.rec (by simpa using tm0) (fun m ih ↦ by
      rw [show -((m + 1 : ℕ) : ℤ) = -m + -1 by omega, tm_add, ih, hm1, pow_succ]) n
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, UnivalentSelfMap.zpowAut_natCast, ← tMap_natCast hφ n]
               exact congrArg (fun x ↦ (tMap φ hφ x).1) (Subtype.ext (by push_cast; rfl))
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, UnivalentSelfMap.zpowAut_neg_natCast]
    exact hneg (n + 1)

private lemma hasNontangentialLimit_sMap_mul_pow_sub {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (ψ : discCentralizer φ) {k : ℕ} {c L : ℂ}
    (hL : HasNontangentialLimit (fun z ↦ c * (φ.toHolMap.toComplexFun z - z) /
        (z - HolSelfMap.denjoyWolffPoint φ.toHolMap) ^ k)
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) L) : HasNontangentialLimit (fun z ↦ c *
        (ψ.1.toHolMap.toComplexFun z - z) / (z - HolSelfMap.denjoyWolffPoint φ.toHolMap) ^ k)
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) (sMapParabolic φ ψ * L) :=
  hasNontangentialLimit_congr_unitDisc (fun z hz ↦ by
    have hne := toComplexFun_sub_ne_zero hφ.1 hz; field_simp [hne])
    (hasNontangentialLimit_mul (hasNontangentialLimit_sMapParabolic hφ ψ) hL)

/-- **Corollary `\label{CR_parabolic-second-der}`**: if `φ` is parabolic and `φ ∈ C_A^2(τ)` with
second angular derivative `a₂`, then every `ψ ∈ discCentralizer φ` belongs to `C_A^2(τ)` with
second angular derivative `sMapParabolic φ ψ * a₂`. -/
theorem inAngularClass_two_of_mem_discCentralizer {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) {a₂ : ℂ}
    (ha₂ : HasAngularTaylorAt φ.toHolMap.toComplexFun
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) 2 ![1, a₂])
    (ψ : discCentralizer φ) :
    HasAngularTaylorAt ψ.1.toHolMap.toComplexFun
        (HolSelfMap.denjoyWolffPoint φ.toHolMap) 2 ![1, sMapParabolic φ ψ * a₂] ∧
      (ψ ≠ 1 → (sMapParabolic φ ψ * a₂ = 0 ↔ a₂ = 0)) :=
  ⟨(hasAngularTaylorAt_two_iff_a1_one hφ.1.norm_denjoyWolffPoint
      ψ.1.toHolMap.differentiableOn_toComplexFun).mpr (hasNontangentialLimit_sMap_mul_pow_sub hφ ψ
      ((hasAngularTaylorAt_two_iff_a1_one hφ.1.norm_denjoyWolffPoint
        φ.toHolMap.differentiableOn_toComplexFun).mp ha₂)),
    fun hψ ↦ by rw [mul_eq_zero, or_iff_right ((sMapParabolic_eq_zero_iff hφ).not.mpr hψ)]⟩

/-- **Remark `\label{RM_rigidity}`**: if `φ` is parabolic, `a₂ ≠ 0`, and `ψ ∈ discCentralizer φ`
satisfies `ψ''_A(τ) = k * a₂` for some `k : ℤ`, then `ψ = φ ^ k` (for `0 ≤ k`, `ψ.1 = φ ^ k.toNat`;
if `k < 0`, `φ` must be an automorphism and `ψ.1 = zpowAut isOpen_unitDisc haut k`). -/
theorem eq_pow_of_mem_discCentralizer_of_angularSecondDeriv_eq
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap) {a₂ : ℂ}
    (ha₂ : HasAngularTaylorAt φ.toHolMap.toComplexFun
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) 2 ![1, a₂])
    (ha₂_ne : a₂ ≠ 0) {ψ : discCentralizer φ} {k : ℤ}
    (hψ : HasAngularTaylorAt ψ.1.toHolMap.toComplexFun
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) 2 ![1, (k : ℂ) * a₂]) :
    (0 ≤ k → ψ.1 = φ ^ k.toNat) ∧ (k < 0 → φ.IsAutomorphism) ∧
      ∀ (haut : φ.IsAutomorphism), ψ.1 = UnivalentSelfMap.zpowAut isOpen_unitDisc haut k := by
  have hs_eq : sMapParabolic φ ψ = (k : ℂ) := mul_right_cancel₀ ha₂_ne (by
    simpa using congrFun
      ((inAngularClass_two_of_mem_discCentralizer hφ ha₂ ψ).1.unique_coeffs hψ) 1)
  obtain ⟨hk, rfl⟩ : ∃ hk : (k : ℂ) ∈ koenigsShiftSemigroup φ, ψ = tMap φ hφ.1 ⟨(k : ℂ), hk⟩ :=
    by
      by_cases h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap
      · refine ⟨hs_eq ▸ sMapParabolicZeroStep_mem_koenigsShiftSemigroup hφ h0 ψ, ?_⟩
        conv_lhs => rw [← tMap_sMapParabolicZeroStep hφ h0 ψ]
        congr 1; exact Subtype.ext ((sMapParabolic_eq_zeroStep φ ψ).symm.trans hs_eq)
      obtain ⟨r, hr, hψ'⟩ := (sMapParabolicPosStep_mem_real_iff hφ h0 ψ).mp
        ⟨(k : ℝ), by simpa [sMapParabolic_eq_posStep] using hs_eq.symm⟩
      have hrk : (r : ℂ) = k := by
        rw [sMapParabolic_eq_posStep, hψ', sMapParabolicPosStep_tMap hφ h0] at hs_eq; exact hs_eq
      exact ⟨hrk ▸ hr, hψ'.trans (congrArg (tMap φ hφ.1) (Subtype.ext hrk))⟩
  refine ⟨fun hk0 ↦ ?_, fun hk_neg ↦ by_contra fun hnot ↦
      neg_real_notMem_koenigsShiftSemigroup_of_not_isAutomorphism hφ.1 hnot
        (Int.cast_lt_zero.mpr hk_neg) (by simpa using hk),
    fun haut ↦ tMap_intCast_of_isAutomorphism hφ.1 haut k⟩
  rw [← tMap_natCast hφ.1 k.toNat]; exact congrArg (fun x ↦ (tMap φ hφ.1 x).1)
    (Subtype.ext (show (k : ℂ) = (k.toNat : ℂ) from by
      exact_mod_cast (Int.toNat_of_nonneg hk0).symm))

end SecondOrderAngularRigidity

/-! ### Part 5: Order-3 Positivity (`[CDP, Theorem 7.1]`) and Rigidity -/
section OrderThreeAngularRigidity

private lemma re_add_div_sub_of_norm_one {τ z : ℂ} (hτ : ‖τ‖ = 1) :
    ((τ + z) / (τ - z)).re = (1 - ‖z‖ ^ 2) / ‖τ - z‖ ^ 2 := by
  rw [div_re, normSq_eq_norm_sq, ← add_div]; congr 1
  have h1 := normSq_apply τ; have h2 := normSq_apply z
  rw [normSq_eq_norm_sq, hτ] at h1; rw [normSq_eq_norm_sq] at h2
  simp only [add_re, add_im, sub_re, sub_im] at *; nlinarith

/-- **`[CDP, Theorem 7.1]` (Order-3 Remark)**: for any parabolic `φ : UnivalentSelfMap unitDisc`
in `C_A^3(τ)` with `φ''_A(τ) = 0`, we have `-(τ^2 * φ'''_A(τ)) ∈ ℝ_{>0}`. -/
theorem neg_sq_mul_thirdAngularDeriv_pos_of_isParabolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) {a₃ : ℂ}
    (ha₃ : HasAngularTaylorAt φ.toHolMap.toComplexFun
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) 3 ![1, 0, a₃]) :
    (-(HolSelfMap.denjoyWolffPoint φ.toHolMap ^ 2 * a₃)).im = 0 ∧
      0 < (-(HolSelfMap.denjoyWolffPoint φ.toHolMap ^ 2 * a₃)).re := by
  let τ := HolSelfMap.denjoyWolffPoint φ.toHolMap; have hτ := hφ.1.norm_denjoyWolffPoint
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (hτ ▸ one_ne_zero); let RHP : Set ℂ := {w | 0 < w.re}
  let Cτ (z : ℂ) := (τ + z) / (τ - z); let CτI (w : ℂ) := τ * (w - 1) / (w + 1)
  have hτs {z} (hz : z ∈ unitDisc) : τ - z ≠ 0 :=
    fun h ↦ (mem_unitDisc_iff.mp hz).ne (sub_eq_zero.mp h ▸ hτ)
  have hw1 {w : ℂ} (hw : w ∈ RHP) : w + 1 ≠ 0 :=
    fun h ↦ by linarith [hw.out, show w.re + 1 = 0 by simpa using congrArg re h]
  have hCm : MapsTo Cτ unitDisc RHP := fun z hz ↦ by
    change 0 < ((τ + z) / (τ - z)).re; rw [re_add_div_sub_of_norm_one hτ]
    exact div_pos (by have := mem_unitDisc_iff.mp hz; nlinarith [norm_nonneg z])
      (pow_pos (norm_pos_iff.mpr (hτs hz)) 2)
  have hCIm : MapsTo CτI RHP unitDisc := fun w hw ↦ by
    rw [mem_unitDisc_iff, show CτI w = τ * (w - 1) / (w + 1) from rfl, norm_div, norm_mul, hτ,
      one_mul, div_lt_one (norm_pos_iff.mpr (hw1 hw)), ← sq_lt_sq₀ (norm_nonneg _)
      (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp [normSq_apply]; linarith [hw.out]
  have hCd : DifferentiableOn ℂ Cτ unitDisc := ((differentiableOn_const τ).add
    differentiableOn_id).div ((differentiableOn_const τ).sub differentiableOn_id) fun _ ↦ hτs
  have hCId : DifferentiableOn ℂ CτI RHP := ((differentiableOn_const τ).mul
    (differentiableOn_id.sub_const 1)).div (differentiableOn_id.add_const 1) fun _ ↦ hw1
  have hIC {z} (hz : z ∈ unitDisc) : CτI (Cτ z) = z := by
    have h2 := hw1 (hCm hz); dsimp only [CτI, Cτ] at h2 ⊢; field_simp [hτ0, hτs hz, h2]; ring
  have hCI {w} (hw : w ∈ RHP) : Cτ (CτI w) = w := by
    have h2 := hτs (hCIm hw); dsimp only [Cτ, CτI] at h2 ⊢; field_simp [hw1 hw, h2]; ring
  let f := φ.toHolMap.toComplexFun; let Φ (w : ℂ) := Cτ (f (CτI w))
  have hΦd : DifferentiableOn ℂ Φ RHP := hCd.comp (φ.toHolMap.differentiableOn_toComplexFun.comp
    hCId hCIm) fun _ hw ↦ φ.toHolMap.mapsTo_toComplexFun (hCIm hw)
  have hΦge (w : ℂ) (hw : w ∈ RHP) : 0 ≤ (Φ w - w).re := by
    have hz := hCIm hw; have hfz := φ.toHolMap.mapsTo_toComplexFun hz
    have hj := (wolff_lemma φ.toHolMap.differentiableOn_toComplexFun
      φ.toHolMap.mapsTo_toComplexFun (mem_sphere_zero_iff_norm.mpr hτ)
      (HolSelfMap.denjoyWolffPoint_spec_of_not_isEllipticAut hφ.1.not_isEllipticAut).2.1).1 _ hz
    rw [div_le_div_iff₀ (by nlinarith [norm_nonneg (f (CτI w)), mem_unitDisc_iff.mp hfz])
      (by nlinarith [norm_nonneg (CτI w), mem_unitDisc_iff.mp hz])] at hj
    have hle : (Cτ (CτI w)).re ≤ (Cτ (f (CτI w))).re := by
      rw [re_add_div_sub_of_norm_one hτ, re_add_div_sub_of_norm_one hτ, div_le_div_iff₀
        (pow_pos (norm_pos_iff.mpr (hτs hz)) 2) (pow_pos (norm_pos_iff.mpr (hτs hfz)) 2)]
      linarith
    rw [hCI hw] at hle; exact sub_nonneg.mpr hle
  have hql (M : ℝ) (hM : 1 < M) :
      Tendsto (fun z ↦ (z - τ) / (τ - f z)) (𝓝[stolzRegion τ M] τ) (𝓝 (-1)) := by
    have h1 := (hasNontangentialLimit_iff.mp (hasAngularDerivAt_iff.mp (hφ.2 ▸
      HolSelfMap.hasAngularDerivAt_multiplier_of_isNonElliptic hφ.1)).2.2 M hM).inv₀ one_ne_zero
    rw [inv_one] at h1; refine h1.neg.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    have hzd := stolzRegion_subset_ball τ M hz
    field_simp [hτs hzd, hτs (φ.toHolMap.mapsTo_toComplexFun hzd)]; ring
  have ha3l := hasNontangentialLimit_iff.mp ((hasAngularTaylorAt_three_iff_a1_one_a2_zero
    hτ φ.toHolMap.differentiableOn_toComplexFun).mp ha₃)
  have halg {z} (hz : z ∈ unitDisc) : Φ (Cτ z) - Cτ z = -(1 / 3 : ℂ) * τ * (6 * (f z - z) /
      (z - τ) ^ 3) * ((z - τ) / (τ - f z)) * (z - τ) ∧ (Cτ z + 1) * (Φ (Cτ z) - Cτ z) =
      (2 / 3 : ℂ) * τ ^ 2 * (6 * (f z - z) / (z - τ) ^ 3) * ((z - τ) / (τ - f z)) := by
    have h1 := hτs hz; have h2 : τ - f z ≠ 0 := hτs (φ.toHolMap.mapsTo_toComplexFun hz)
    have h3 : z - τ ≠ 0 := sub_ne_zero.mpr fun e ↦ h1 (by linear_combination -e)
    dsimp only [Φ]; rw [hIC hz]; dsimp only [Cτ]
    exact ⟨by field_simp [h1, h2, h3]; ring, by field_simp [h1, h2, h3]; ring⟩
  have hsubl (M : ℝ) (hM : 1 < M) :
      Tendsto (fun z ↦ Φ (Cτ z) - Cτ z) (𝓝[stolzRegion τ M] τ) (𝓝 0) := by
    have hp := ((((tendsto_const_nhds (x := -(1 / 3 : ℂ) * τ)).mul (ha3l M hM)).mul
      (hql M hM)).mul (((tendsto_id (x := 𝓝 τ)).mono_left nhdsWithin_le_nhds).sub_const τ))
    rw [sub_self, mul_zero] at hp; exact hp.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
      (halg (stolzRegion_subset_ball τ M hz)).1.symm)
  have hΦpos (w : ℂ) (hw : w ∈ RHP) : 0 < (Φ w - w).re := (hΦge w hw).lt_of_ne' fun hr0 ↦ by
    have hΦc {ζ : ℂ} (hζ : ζ ∈ unitDisc) : Φ (Cτ ζ) - Cτ ζ = Φ w - w := by
      simpa [hCI hw, ← mul_assoc] using congrArg (fun x ↦ -I * x) (eqOn_const_of_im_nonneg
        ((differentiableOn_const I).mul ((hΦd.comp hCd hCm).sub hCd))
        (fun ζ hζ ↦ by simpa using hΦge _ (hCm hζ)) (hCIm hw) (by simpa [hCI hw] using hr0) hζ)
    have h0eq : Φ w - w = 0 := have := stolz_neBot hφ; tendsto_nhds_unique
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
        (hΦc (stolzRegion_subset_ball τ 2 hz)).symm)) (hsubl 2 one_lt_two)
    have hf0 := congrArg CτI (sub_eq_zero.mp ((hΦc zero_mem_unitDisc).trans h0eq))
    dsimp only [Φ] at hf0
    rw [hIC zero_mem_unitDisc, hIC (φ.toHolMap.mapsTo_toComplexFun zero_mem_unitDisc)] at hf0
    exact toComplexFun_sub_ne_zero hφ.1 zero_mem_unitDisc (by rw [hf0, sub_zero])
  let g (w : ℂ) := (Φ w - w)⁻¹
  have hgm : MapsTo g RHP RHP := fun w hw ↦ by
    change 0 < ((Φ w - w)⁻¹).re; rw [inv_re]
    exact div_pos (hΦpos w hw) (normSq_pos.mpr fun h0 ↦ (hΦpos w hw).ne' (by rw [h0, zero_re]))
  have hgd : DifferentiableOn ℂ g RHP := (hΦd.sub differentiableOn_id).inv fun w hw h0 ↦
    (hΦpos w hw).ne' (by simpa [zero_re] using congrArg re h0)
  have hFang : HasAngularDerivAt (fun z ↦ CτI (g (Cτ z))) τ τ (-(2 / 3 : ℂ) * τ ^ 2 * a₃) := by
    refine hasAngularDerivAt_iff.mpr ⟨hτ, hτ, hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩
    have hp := ((tendsto_const_nhds (x := (2 / 3 : ℂ) * τ ^ 2)).mul (ha3l M hM)).mul (hql M hM)
    rw [show (2 / 3 : ℂ) * τ ^ 2 * a₃ * (-1) = -(2 / 3 : ℂ) * τ ^ 2 * a₃ by ring] at hp
    have hdiv := (hp.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
      (halg (stolzRegion_subset_ball τ M hz)).2.symm)).div
      (by simpa using tendsto_const_nhds.add (hsubl M hM)) one_ne_zero
    rw [div_one] at hdiv; refine hdiv.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    have hzd := stolzRegion_subset_ball τ M hz; have h1 := hτs hzd
    have hd1 : Φ (Cτ z) - Cτ z ≠ 0 := fun h0 ↦ (hΦpos _ (hCm hzd)).ne' (by rw [h0, zero_re])
    have hd3 : 1 + (Φ (Cτ z) - Cτ z) ≠ 0 := fun h0 ↦ by
      linarith [hΦpos _ (hCm hzd), show 1 + (Φ (Cτ z) - Cτ z).re = 0 by simpa using congrArg re h0]
    dsimp only [Pi.div_apply, g, CτI]
    rw [show Cτ z + 1 = 2 * τ / (τ - z) by dsimp only [Cτ]; field_simp [h1]; ring]
    field_simp [h1, hd1, hw1 (hgm (hCm hzd)), hd3]; ring
  obtain ⟨hpn, hreq⟩ := hFang.eq_real_of_fixedPt (unitDisc_def ▸
    hCId.comp (hgd.comp hCd hCm) (hgm.comp hCm)) (unitDisc_def ▸ hCIm.comp (hgm.comp hCm))
  have hval : -(τ ^ 2 * a₃) = (((3 / 2 : ℝ) * ‖-(2 / 3 : ℂ) * τ ^ 2 * a₃‖ : ℝ) : ℂ) := by
    rw [show -(τ ^ 2 * a₃) = (3 / 2 : ℂ) * (-(2 / 3 : ℂ) * τ ^ 2 * a₃) by ring]
    nth_rw 1 [hreq]; push_cast; ring
  exact hval ▸ ⟨ofReal_im _, mul_pos (by norm_num) hpn⟩

/-- **Order-3 Remark (closure, positivity, and rigidity)**: if `φ` is parabolic and `φ ∈ C_A^3(τ)`
with `φ''_A(τ) = 0` and third angular derivative `a₃`, then every `ψ ∈ discCentralizer φ` belongs
to `C_A^3(τ)` with `ψ'''_A(τ) = sMapParabolic φ ψ * a₃`, `sMapParabolic φ ψ ∈ [0, ∞)` (hence
`ψ ∈ Set.range (tMap φ hφ.1)` and `Set.range (sMapParabolic φ) = koenigsShiftSemigroup φ`), and
if `ψ'''_A(τ) = k * a₃` for `k : ℤ`, then `0 ≤ k` and `ψ.1 = φ ^ k.toNat`. -/
theorem order_three_centralizer_real_and_rigidity {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) {a₃ : ℂ}
    (ha₃ : HasAngularTaylorAt φ.toHolMap.toComplexFun
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) 3 ![1, 0, a₃]) :
    (∀ ψ : discCentralizer φ,
      HasAngularTaylorAt ψ.1.toHolMap.toComplexFun
          (HolSelfMap.denjoyWolffPoint φ.toHolMap) 3 ![1, 0, sMapParabolic φ ψ * a₃] ∧
        (∃ r : ℝ, 0 ≤ r ∧ sMapParabolic φ ψ = (r : ℂ)) ∧
        ψ ∈ Set.range (tMap φ hφ.1) ∧
        (∀ k : ℤ,
          HasAngularTaylorAt ψ.1.toHolMap.toComplexFun
            (HolSelfMap.denjoyWolffPoint φ.toHolMap) 3 ![1, 0, (k : ℂ) * a₃] →
          0 ≤ k ∧ ψ.1 = φ ^ k.toNat)) ∧
      Set.range (sMapParabolic φ) = koenigsShiftSemigroup φ := by
  let τ := HolSelfMap.denjoyWolffPoint φ.toHolMap
  obtain ⟨hφ_im, hφ_re⟩ := neg_sq_mul_thirdAngularDeriv_pos_of_isParabolic hφ ha₃
  let u : ℝ := (-(τ ^ 2 * a₃)).re; have hu : -(τ ^ 2 * a₃) = u := Complex.ext rfl hφ_im
  have ha₃_ne : a₃ ≠ 0 := fun h0 ↦ hφ_re.ne' (by simp [h0])
  have hψ_tay (ψ : discCentralizer φ) :
      HasAngularTaylorAt ψ.1.toHolMap.toComplexFun τ 3 ![1, 0, sMapParabolic φ ψ * a₃] :=
    (hasAngularTaylorAt_three_iff_a1_one_a2_zero hφ.1.norm_denjoyWolffPoint
      ψ.1.toHolMap.differentiableOn_toComplexFun).mpr <| hasNontangentialLimit_sMap_mul_pow_sub hφ ψ
      ((hasAngularTaylorAt_three_iff_a1_one_a2_zero hφ.1.norm_denjoyWolffPoint
        φ.toHolMap.differentiableOn_toComplexFun).mp ha₃)
  have hreal (ψ : discCentralizer φ) : ∃ r : ℝ, 0 ≤ r ∧ sMapParabolic φ ψ = r := by
    by_cases h1 : ψ = 1
    · subst h1; exact ⟨0, le_rfl, by simp [sMapParabolic_one hφ]⟩
    obtain ⟨hψp, hψd⟩ : HolSelfMap.IsParabolic ψ.1.toHolMap ∧
        HolSelfMap.denjoyWolffPoint ψ.1.toHolMap = τ := by
      by_cases h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap
      · exact ⟨isParabolic_of_mem_discCentralizer_of_isParabolic hφ ψ.2 fun e ↦ h1 (Subtype.ext e),
          denjoyWolffPoint_eq_of_isParabolic_comm_abel hφ (fun e ↦ h1 (Subtype.ext e))
            (mem_discCentralizer_iff.mp ψ.2) (koenigsFun_mdifferentiable φ)
            (koenigsFun_injective φ) (koenigsFun_intertwine_of_isNonElliptic hφ.1)
            (koenigsFun_comp_eq_add_sMapParabolicZeroStep hφ h0 ψ)⟩
      exact isParabolic_and_denjoyWolffPoint_eq_of_mem_discCentralizer_of_posStep hφ h0 ψ.2
        fun e ↦ h1 (Subtype.ext e)
    obtain ⟨hψi, hψr⟩ := neg_sq_mul_thirdAngularDeriv_pos_of_isParabolic hψp
      (show HasAngularTaylorAt ψ.1.toHolMap.toComplexFun (HolSelfMap.denjoyWolffPoint
        ψ.1.toHolMap) 3 ![1, 0, sMapParabolic φ ψ * a₃] from hψd ▸ hψ_tay ψ)
    rw [hψd] at hψi hψr; let v : ℝ := (-(τ ^ 2 * (sMapParabolic φ ψ * a₃))).re
    have hv : -(τ ^ 2 * (sMapParabolic φ ψ * a₃)) = v := Complex.ext rfl hψi
    refine ⟨v / u, div_nonneg hψr.le hφ_re.le, ?_⟩
    push_cast; rw [eq_div_iff (ofReal_ne_zero.mpr hφ_re.ne'), ← hu, ← hv]; ring
  have hmem_t (ψ : discCentralizer φ) : ψ ∈ range (tMap φ hφ.1) := by
    obtain ⟨r, _, hr_eq⟩ := hreal ψ
    by_cases h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap
    · exact ⟨⟨sMapParabolicZeroStep φ ψ, sMapParabolicZeroStep_mem_koenigsShiftSemigroup hφ h0 ψ⟩,
        tMap_sMapParabolicZeroStep hφ h0 ψ⟩
    obtain ⟨r', hr', hψ'⟩ := (sMapParabolicPosStep_mem_real_iff hφ h0 ψ).mp ⟨r, hr_eq.symm⟩
    exact ⟨⟨r', hr'⟩, hψ'.symm⟩
  refine ⟨fun ψ ↦ ⟨hψ_tay ψ, hreal ψ, hmem_t ψ, fun k hk ↦ ?_⟩, Subset.antisymm
    (by rintro _ ⟨ψ, rfl⟩; obtain ⟨b, rfl⟩ := hmem_t ψ; rw [sMapParabolic_tMap hφ b]; exact b.2)
    fun b hb ↦ ⟨tMap φ hφ.1 ⟨b, hb⟩, sMapParabolic_tMap hφ _⟩⟩
  obtain ⟨r, hr0, hr_eq⟩ := hreal ψ; obtain ⟨b, rfl⟩ := hmem_t ψ
  have hsk : sMapParabolic φ (tMap φ hφ.1 b) = k :=
    mul_right_cancel₀ ha₃_ne (by simpa using congrFun ((hψ_tay _).unique_coeffs hk) 2)
  have hk0 : 0 ≤ k := by exact_mod_cast
    ((by exact_mod_cast hsk.symm.trans hr_eq : (k : ℝ) = r).symm ▸ hr0 : (0 : ℝ) ≤ k)
  refine ⟨hk0, ?_⟩; rw [← tMap_natCast hφ.1 k.toNat]; congr 2; exact Subtype.ext <|
    (sMapParabolic_tMap hφ b).symm.trans <| hsk.trans
      (show (k : ℂ) = (k.toNat : ℂ) from by exact_mod_cast (Int.toNat_of_nonneg hk0).symm)

end OrderThreeAngularRigidity

/-! ### Part 6: Embeddability Dichotomy (`Theorem \label{TH_emb-dichotomy-P-PHS}`) -/
section DichotomyPHS

/-- **Theorem `\label{TH_emb-dichotomy-P-PHS}`**: for a parabolic `φ : UnivalentSelfMap unitDisc`
of positive hyperbolic step, either `0` has a sectorial neighborhood `{0 < |c| < ρ, |Arg c| < δ}`
disjoint from `Set.range (sMapParabolicPosStep φ)`, or `φ` embeds into a unique continuous
one-parameter semigroup `Φ`. -/
theorem parabolic_posStep_dichotomy {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    Xor
      (∃ ρ > 0, ∃ δ > 0,
        Disjoint (Set.range (sMapParabolicPosStep φ))
          {c : ℂ | 0 < ‖c‖ ∧ ‖c‖ < ρ ∧ |Complex.arg c| < δ})
      (∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
        semigroupSelfMap hΦ zero_le_one = φ ∧
        (∀ (Φ' : ℝ → ℂ → ℂ) (hΦ' : Complex.IsHolomorphicSemigroup Φ'),
          semigroupSelfMap hΦ' zero_le_one = φ →
          ∀ {t : ℝ} (ht : 0 ≤ t), semigroupSelfMap hΦ' ht = semigroupSelfMap hΦ ht)) := by
  by_cases hdisj : ∃ ρ > 0, ∃ δ > 0,
      Disjoint (range (sMapParabolicPosStep φ)) {c : ℂ | 0 < ‖c‖ ∧ ‖c‖ < ρ ∧ |arg c| < δ}
  · refine Or.inl ⟨hdisj, fun ⟨Φ, hΦ, hone, _⟩ ↦ ?_⟩; obtain ⟨ρ, hρ, δ, hδ, hdj⟩ := hdisj
    set t : ℝ := min (ρ / 2) 1; have htp : 0 < t := by positivity
    exact disjoint_left.mp hdj ⟨tMap φ hφ.1 ⟨t, mem_koenigsShiftSemigroup_iff.mpr fun w hw ↦
        (isEmbeddable_iff_starlike_koenigsDom hφ.1).mp ⟨Φ, hΦ, hone⟩ w hw t htp.le⟩,
      sMapParabolicPosStep_tMap hφ hpos _⟩ ⟨by simpa [Real.norm_of_nonneg htp.le] using htp,
      by rw [Complex.norm_real, Real.norm_of_nonneg htp.le]
         exact (min_le_left (ρ / 2) 1).trans_lt (half_lt_self hρ),
      by simpa [Complex.arg_ofReal_of_nonneg htp.le] using hδ⟩
  refine Or.inr ⟨?_, hdisj⟩
  have hran {c} (hc : c ∈ range (sMapParabolicPosStep φ)) (n : ℕ) :
      (n : ℂ) * c ∈ range (sMapParabolicPosStep φ) := by
    obtain ⟨ψ, rfl⟩ := hc; refine ⟨ψ ^ n, ?_⟩
    exact Nat.rec (by simp [sMapParabolicPosStep_one hφ hpos])
      (fun k ih ↦ by rw [pow_succ, sMapParabolicPosStep_mul hφ hpos, ih]; push_cast; ring) n
  have hshift (t : ℝ) (ht : 0 ≤ t) : (t : ℂ) ∈ koenigsShiftSemigroup φ := by
    rcases eq_or_lt_of_le ht with rfl | htp
    · exact ofReal_zero.symm ▸ zero_mem_koenigsShiftSemigroup φ
    choose c hcr hcp hcl hθl using fun n : ℕ ↦ show ∃ c ∈ range (sMapParabolicPosStep φ),
        0 < ‖c‖ ∧ ‖c‖ < 1 / ((n : ℝ) + 1) ∧ |arg c| < 1 / ((n : ℝ) + 1) from by
      by_contra h; exact hdisj ⟨1 / ((n : ℝ) + 1), by positivity, 1 / ((n : ℝ) + 1), by positivity,
        disjoint_left.mpr fun c hc hs ↦ h ⟨c, hc, hs⟩⟩
    let m : ℕ → ℕ := fun n ↦ Nat.floor (t / ‖c n‖)
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hθm : Tendsto (fun n ↦ arg (c n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [Real.norm_eq_abs] using (hθl n).le)
    have hmrl : Tendsto (fun n : ℕ ↦ (m n : ℝ) * ‖c n‖) atTop (𝓝 t) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
        have h1 := (le_div_iff₀ (hcp n)).mp (Nat.floor_le (div_nonneg htp.le (hcp n).le))
        have h2 : t < (m n : ℝ) * ‖c n‖ + ‖c n‖ := by
          simpa [m, add_mul, one_mul] using (div_lt_iff₀ (hcp n)).mp (Nat.lt_floor_add_one _)
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith)
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
          (fun n ↦ (hcp n).le) (fun n ↦ (hcl n).le))
    have hsl : Tendsto (fun n ↦ (m n : ℂ) * c n) atTop (𝓝 (t : ℂ)) := by
      rw [show (fun n : ℕ ↦ (m n : ℂ) * c n) = fun n : ℕ ↦
          (((m n : ℝ) * ‖c n‖ : ℝ) : ℂ) * exp ((arg (c n) : ℂ) * I) from
        funext fun n ↦ by nth_rw 1 [← norm_mul_exp_arg_mul_I (c n)]; push_cast; ring]
      simpa [Function.comp_def] using (continuous_ofReal.continuousAt.tendsto.comp hmrl).mul
        (continuous_exp.continuousAt.tendsto.comp
          ((continuous_ofReal.continuousAt.tendsto.comp hθm).mul_const I))
    exact ((range_sMapParabolicPosStep_inter_real hφ hpos).subset
      ⟨(isClosed_range_sMapParabolicPosStep hφ hpos).mem_of_tendsto hsl
        (Eventually.of_forall fun n ↦ hran (hcr n) (m n)), t, rfl⟩).1
  obtain ⟨Φ, hΦ, hone⟩ := (isEmbeddable_iff_starlike_koenigsDom hφ.1).mpr fun w hw t ht ↦
    mem_koenigsShiftSemigroup_iff.mp (hshift t ht) w hw
  exact ⟨Φ, hΦ, hone, fun Φ' hΦ' hone' _ ht ↦
    semigroupSelfMap_eq_of_one_eq hφ.1 hΦ' hΦ hone' hone ht⟩

end DichotomyPHS

/-! ### Part 7: Lifted UHP Semigroup S-Map (`Proposition \label{PR_forExample}` Part (B)) -/
section ForExamplePartB

private lemma eq_const_of_continuousOn_Ici_intValued {D : ℝ → ℂ} (hDc : ContinuousOn D (Ici 0))
    (hDz : ∀ s ≥ 0, ∃ k : ℤ, D s = k) (hD0 : D 0 = 0) : ∀ s ≥ 0, D s = 0 := by
  have hz {m : ℤ} (hm : ‖(m : ℂ)‖ ≤ 1 / 2) : m = 0 := by_contra fun h0 ↦ by
    have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [← ofReal_intCast, norm_real, Real.norm_eq_abs] at hm; linarith
  have hsub : D '' Ici 0 ⊆ ball (0 : ℂ) (1 / 2) :=
    (isPreconnected_Ici.image D hDc).subset_left_of_subset_union isOpen_ball
      isClosed_closedBall.isOpen_compl (disjoint_compl_right_iff_subset.mpr ball_subset_closedBall)
      (by rintro _ ⟨s, hs, rfl⟩; obtain ⟨m, hm⟩ := hDz s hs; rw [hm]
          exact (eq_or_ne m 0).elim (fun e ↦ Or.inl (by simp [e]))
            fun h0 ↦ Or.inr fun h1 ↦ h0 (hz (by simpa [mem_closedBall] using h1)))
      ⟨0, ⟨⟨0, le_rfl, hD0⟩, mem_ball_self (by norm_num)⟩⟩
  intro s hs; obtain ⟨m, hm⟩ := hDz s hs
  exact hm.trans (by simp [hz (by simpa [mem_ball, hm] using hsub ⟨s, hs, rfl⟩ : _ < _).le])

/-- **Proposition `\label{PR_forExample}` Part (B) (`S`-map formula)**: for a periodic UHP
semigroup `Ψ` with generator limit `G_inf` as `Im w → +∞` and a parabolic positive-step `φ` with
upper-half-plane canonical model (`canonicalHalfPlaneSign φ = true`), any `ψ ∈ discCentralizer φ`
intertwining `Ψ t` via `koenigsFun φ` satisfies `sMapParabolicPosStep φ ψ = t * G_inf`. -/
theorem sMapParabolicPosStep_uhpLift_eq {Ψ : ℝ → ℂ → ℂ} (hΨ : IsHolomorphicSemigroupUHP Ψ)
    (hper : ∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, Ψ t (w + 1) = Ψ t w + 1) {G_inf : ℂ}
    (hG : Tendsto (uhpSemigroupGenerator Ψ) (comap Complex.im atTop) (𝓝 G_inf))
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) {t : ℝ} (ht : 0 ≤ t) (ψ : discCentralizer φ)
    (hψ_eq : ∀ z : unitDisc, koenigsFun φ (ψ.1 z) = Ψ t (koenigsFun φ z)) :
    sMapParabolicPosStep φ ψ = (t : ℂ) * G_inf := by
  have : (comap Complex.im atTop).NeBot := comap_neBot fun _ hs ↦
    let ⟨r, hr⟩ := mem_atTop_sets.mp hs; ⟨I * r, by simpa using hr r le_rfl⟩
  have hsub := koenigsDom_subset_upperHalfPlaneSet_of_upper hφ hpos hsign
  obtain ⟨φd, hφd, hφd0, hlift, -⟩ := existsUnique_discSemigroup_of_uhpSemigroup_periodic hΨ hper
  obtain ⟨p, hpc, hpv, hpg⟩ := exists_caratheodory_generator_of_semigroupLift hφd hφd0 hΨ hlift
  obtain ⟨hGl, -, hpnz⟩ := tendsto_generator_im_atTop_eq hφd hpc hpv hpg
  have hGe : G_inf = I * p 0 / (2 * Real.pi) := tendsto_nhds_unique hG hGl
  by_cases hnt : ∃ s > 0, ¬ EqOn (φd s) id unitDisc
  · obtain ⟨hp0, hΨn, hKp⟩ := koenigs_periodicity_of_uhpLift hφd hnt hΨ hlift hpc hpv hpg
    obtain ⟨-, hki, -⟩ :=
      isKoenigsMap_iff.mp (hΨ.isNonElliptic_iff_toDisc.mp hΨn).isKoenigsMap_koenigsMap.1
    let hstar : unitDisc → ℂ := fun z ↦ G_inf * uhpKoenigsMap Ψ (koenigsFun φ z)
    have hhd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hstar := by
      simpa only [hstar, Function.comp_apply, discToComplexFun_apply] using
        mdifferentiable_unitDisc_of_differentiableOn ((DifferentiableOn.comp (fun _ hw ↦
          (hasDerivAt_uhpKoenigsMap hΨn hw).differentiableAt.differentiableWithinAt)
          (differentiableOn_discToComplexFun_koenigsFun φ) fun z hz ↦ by
            rw [discToComplexFun_apply_of_mem _ hz]; exact hsub ⟨⟨z, hz⟩, rfl⟩).const_mul G_inf)
    have hhi : Function.Injective hstar := fun z₁ z₂ hEq ↦ koenigsFun_injective φ <|
      TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.injOn
        (mem_upperHalfPlaneSet_iff.mp (hsub ⟨z₁, rfl⟩))
        (mem_upperHalfPlaneSet_iff.mp (hsub ⟨z₂, rfl⟩)) (hki
        (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
          (mem_upperHalfPlaneSet_iff.mp (hsub ⟨z₁, rfl⟩)))
        (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
          (mem_upperHalfPlaneSet_iff.mp (hsub ⟨z₂, rfl⟩))) (mul_left_cancel₀ (hGe ▸ hpnz hnt) hEq))
    exact (unique_abel_const_of_isParabolic_posStep hφ hpos ψ hhd hhi (fun z ↦ by
      dsimp only [hstar]; rw [koenigsFun_intertwine_of_isNonElliptic hφ.1,
        hKp _ (hsub ⟨z, rfl⟩), mul_add, show G_inf * ((2 * Real.pi) / (I * p 0)) = 1 by
          rw [hGe]; field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero, hp0]])
      (fun z ↦ by dsimp only [hstar]; rw [hψ_eq z,
        uhpKoenigsMap_apply_semigroup hΨn ht (hsub ⟨z, rfl⟩)]; ring)).symm
  push Not at hnt
  have hΨid (w : ℂ) (hw : w ∈ upperHalfPlaneSet) (s : ℝ) (hs : 0 ≤ s) : Ψ s w = w :=
    sub_eq_zero.mp (eq_const_of_continuousOn_Ici_intValued (ContinuousOn.sub
      (fun u hu ↦ (hΨ.isInfinitesimalGeneratorUHPOf.2.2.2 w hw u hu).continuousWithinAt)
      continuousOn_const) (fun u hu ↦ (expTwoPiI_eq_iff.mp ((hlift u hu w hw).trans
        ((eq_or_lt_of_le hu).elim (fun e ↦ e ▸ hφd.zero_apply (expTwoPiI_mem_unitDisc_iff.mpr hw))
          (fun hsp ↦ hnt u hsp (expTwoPiI_mem_unitDisc_iff.mpr hw))))).elim fun k hk ↦
            ⟨k, sub_eq_iff_eq_add'.mpr hk⟩)
      (by dsimp only [Pi.sub_apply]; rw [hΨ.zero_apply hw, sub_self]) s hs)
  have hψ1 : ψ = 1 := Subtype.ext <| UnivalentMap.ext fun z ↦ koenigsFun_injective φ <| by
    change koenigsFun φ (ψ.1 z) = koenigsFun φ z; rw [hψ_eq z, hΨid _ (hsub ⟨z, rfl⟩) t ht]
  have hG0 : G_inf = 0 := tendsto_nhds_unique hG <| tendsto_const_nhds.congr' <|
    eventually_comap.mpr <| (eventually_gt_atTop (0 : ℝ)).mono fun _ hy w hwy ↦ by
      have hw : w ∈ upperHalfPlaneSet := show 0 < w.im from hwy ▸ hy
      have hd := hΨ.isInfinitesimalGeneratorUHPOf.2.2.2 w hw 0 le_rfl; rw [hΨ.zero_apply hw] at hd
      exact (UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0)
        (hd.congr (fun s hs ↦ (hΨid w hw s hs).symm) (hΨ.zero_apply hw).symm)
        (hasDerivWithinAt_const 0 (Ici 0) w)).symm
  rw [hψ1, sMapParabolicPosStep_one hφ hpos, hG0, mul_zero]

/-- **Proposition `\label{PR_forExample}` Part (B) (existence of `ψ_t`)**: if
`Ψ t (koenigsDom φ) ⊆ koenigsDom φ`, then `ψ_t := h⁻¹ ∘ Ψ_t ∘ h` belongs to `discCentralizer φ`
and satisfies `sMapParabolicPosStep φ ψ_t = t * G_inf`. -/
theorem exists_discCentralizer_uhpLift_and_sMap {Ψ : ℝ → ℂ → ℂ}
    (hΨ : IsHolomorphicSemigroupUHP Ψ)
    (hper : ∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, Ψ t (w + 1) = Ψ t w + 1) {G_inf : ℂ}
    (hG : Tendsto (uhpSemigroupGenerator Ψ) (comap Complex.im atTop) (𝓝 G_inf))
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) {t : ℝ} (ht : 0 ≤ t)
    (hmaps : Set.MapsTo (Ψ t) (koenigsDom φ) (koenigsDom φ)) :
    ∃ ψ : discCentralizer φ,
      (∀ z : unitDisc, koenigsFun φ (ψ.1 z) = Ψ t (koenigsFun φ z)) ∧
      sMapParabolicPosStep φ ψ = (t : ℂ) * G_inf := by
  have hsub := koenigsDom_subset_upperHalfPlaneSet_of_upper hφ hpos hsign
  obtain ⟨ψu, hψe⟩ := exists_koenigsConjSelfMap φ ((hΨ.differentiableOn ht).mono hsub)
    ((hΨ.injOn ht).mono hsub) hmaps
  have hψm : ψu ∈ discCentralizer φ := mem_discCentralizer_iff_forall.mpr fun z ↦
    koenigsFun_injective φ <| by rw [koenigsFun_intertwine_of_isNonElliptic hφ.1, hψe z,
      hψe (φ z), koenigsFun_intertwine_of_isNonElliptic hφ.1, hper t ht _ (hsub ⟨z, rfl⟩)]
  exact ⟨⟨ψu, hψm⟩, hψe,
    sMapParabolicPosStep_uhpLift_eq hΨ hper hG hφ hpos hsign ht ⟨ψu, hψm⟩ hψe⟩

end ForExamplePartB
end Papers.arxiv_2311_04134
end
