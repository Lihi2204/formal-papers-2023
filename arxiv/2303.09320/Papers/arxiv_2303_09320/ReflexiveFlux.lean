module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Helffer, "Stability estimates for
   semigroups in the Banach case", arXiv:2303.09320, https://arxiv.org/abs/2303.09320, DOI:
   https://doi.org/10.1007/s00028-024-00958-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09320.Defs
public import Papers.arxiv_2303_09320.SobolevDefs
public import PaperLib.Analysis.OperatorSemigroup.SunDual

import Mathlib.Analysis.Normed.Module.RCLike.Extend
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Reflexive Semigroup Flux Conservation and Forward Weighted $L^p$ Cutoff Bounds

Complex-to-real reflexivity bridge, flux/Wronskian conservation along forward and backward
solutions, shared weighted-$L^p$ / measure-theoretic helpers, Duhamel cutoff identities, and
forward weighted $L^p$ cutoff inequalities for B. Helffer, *Stability estimates for semigroups in
the Banach case* (`main.tex`, Sections 3.1–3.2).

## Main declarations

* `Papers.arxiv_2303_09320.surjective_inclusionInDoubleDual_real_of_complex`: real reflexivity
  from complex reflexivity.
* `Papers.arxiv_2303_09320.flux_const_on_Icc`,
  `Papers.arxiv_2303_09320.dualSemigroup_pairing_const`: Wronskian/flux conservation on $[0, t]$.
* `Papers.arxiv_2303_09320.realOperator_mul_cutoff_eq_duhamelConv`,
  `Papers.arxiv_2303_09320.realOperator_mul_w1p_cutoff_eq_duhamelConv`,
  `Papers.arxiv_2303_09320.expWeightedLpNorm_cutoff_part_le`,
  `Papers.arxiv_2303_09320.expWeightedLpNorm_admissibleCutoff_part_le`,
  `Papers.arxiv_2303_09320.expWeightedLpNorm_w1pCutoff_part_le`: Duhamel cutoff identities and
  forward weighted $L^p$ estimates.

## Source correspondence

* `main.tex`:
  - Section 3.1, `\eqref{LL.0p}` (lines 278–288, 403–408) — `flux_const_on_Icc`,
    `dualSemigroup_pairing_const`.
  - Section 3.2, `\eqref{L2.2p}`, `\eqref{L2.4p}`, `\eqref{L2.6p}`, `\eqref{L2.6bisp}`
    (lines 290–355) — `realOperator_mul_cutoff_eq_duhamelConv`, `expWeightedLpNorm_cutoff_part_le`,
    `expWeightedLpNorm_admissibleCutoff_part_le`, `expWeightedLpNorm_w1pCutoff_part_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_09320

/-! ### Section 1: Complex-to-real reflexivity bridge -/

/-- If a complex normed space `B` has surjective canonical evaluation into its complex bidual,
then its underlying real normed space also has surjective canonical evaluation into its real
bidual. -/
theorem surjective_inclusionInDoubleDual_real_of_complex {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℂ B]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B) := by
  intro Φ
  let e : StrongDual ℝ B ≃ₗᵢ[ℝ] StrongDual ℂ B := StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := B)
  let Ψ : StrongDual ℂ (StrongDual ℂ B) :=
    StrongDual.extendRCLike (𝕜 := ℂ) (Φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  obtain ⟨x, hx⟩ := hrefl Ψ
  refine ⟨x, ContinuousLinearMap.ext fun g ↦ ?_⟩
  have hx_g := congrArg (fun F ↦ RCLike.re (F (StrongDual.extendRCLike (𝕜 := ℂ) g))) hx
  have hsymm : e.symm (StrongDual.extendRCLike (𝕜 := ℂ) g) = g := e.symm_apply_apply g
  have h2 : RCLike.re (Ψ (StrongDual.extendRCLike (𝕜 := ℂ) g)) = Φ g := by
    simp [Ψ, hsymm, StrongDual.re_extendRCLike_apply]
  exact (StrongDual.re_extendRCLike_apply g x).symm.trans (hx_g.trans h2)

/-! ### Section 2: Flux / Wronskian invariance (`\eqref{LL.0p}`) -/

section Flux

/-- Conservation of the flux (Wronskian) $s \mapsto \langle u(s), u^*(s) \rangle$ on $[0, T]$ for a
forward classical solution $u$ of $(\partial_s - A)u = 0$ and a backward classical solution $u^*$
of $(A^* + \partial_s)u^* = 0$. -/
theorem flux_const_on_Icc {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (S : StronglyContinuousSemigroup B) {T : ℝ} {u : ℝ → B}
    {uStar : ℝ → StrongDual ℝ B} (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_deriv : ∀ s ∈ Ioo 0 T, ∃ hs : u s ∈ S.domain,
      HasDerivAt u (S.generator ⟨u s, S.generator_domain.symm ▸ hs⟩) s)
    (huStar_cont : ContinuousOn uStar (Icc 0 T))
    (huStar_deriv : ∀ s ∈ Ioo 0 T, ∃ hs : uStar s ∈ S.dualDomain,
      HasDerivAt uStar (-S.dualGenerator ⟨uStar s, S.dualGenerator_domain.symm ▸ hs⟩) s) :
    (∀ s ∈ Ioo 0 T, HasDerivAt (fun r ↦ uStar r (u r)) 0 s) ∧
      ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, uStar s₁ (u s₁) = uStar s₂ (u s₂) := by
  have hderiv_zero : ∀ s ∈ Ioo 0 T, HasDerivAt (fun r ↦ uStar r (u r)) 0 s := fun s hs ↦ by
    obtain ⟨hsu, hdu⟩ := hu_deriv s hs
    obtain ⟨hsuStar, hduStar⟩ := huStar_deriv s hs
    have hsum : (-S.dualGenerator ⟨uStar s, S.dualGenerator_domain.symm ▸ hsuStar⟩) (u s) +
        uStar s (S.generator ⟨u s, S.generator_domain.symm ▸ hsu⟩) = 0 := by
      rw [neg_apply,
        S.dualGenerator_apply_apply ⟨uStar s, S.dualGenerator_domain.symm ▸ hsuStar⟩ ⟨u s, hsu⟩,
        neg_add_cancel]
    exact hsum ▸ hduStar.clm_apply hdu
  refine ⟨hderiv_zero, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  rcases le_or_gt T 0 with hT | hT
  · rw [le_antisymm (hs₁.2.trans hT) hs₁.1, le_antisymm (hs₂.2.trans hT) hs₂.1]
  · have hconst_ioo :
        EqOn (fun r ↦ uStar r (u r)) (fun _ ↦ uStar (T / 2) (u (T / 2))) (Ioo 0 T) := fun s hs ↦
      IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
        (fun r hr ↦ (hderiv_zero r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ (hderiv_zero r hr).deriv) hs ⟨half_pos hT, half_lt_self hT⟩
    have hconst_icc :
        EqOn (fun r ↦ uStar r (u r)) (fun _ ↦ uStar (T / 2) (u (T / 2))) (Icc 0 T) :=
      hconst_ioo.of_subset_closure (huStar_cont.clm_apply hu_cont) continuousOn_const
        Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])
    exact (hconst_icc hs₁).trans (hconst_icc hs₂).symm

/-- Along the forward semigroup trajectory $u(s) = S(s)x$ and backward dual semigroup trajectory
$u^*(s) = S^*(t - s)\varphi^*$ on $[0, t]$, the pairing $u^*(s)(u(s))$ equals $\varphi^*(u(t))$
for all $s \in [0, t]$. -/
theorem dualSemigroup_pairing_const {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (S : StronglyContinuousSemigroup B)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ B)) (x : B)
    (φStar : StrongDual ℝ B) {t s : ℝ} (hs : s ∈ Icc 0 t) :
    (S.dualSemigroup hrefl).realOperator (t - s) φStar (S.realOperator s x) =
      φStar (S.realOperator t x) := by
  rw [S.dualSemigroup_realOperator hrefl, S.adjointRealOp_apply_apply,
    ← S.realOperator_add_apply (t - s) s (sub_nonneg.mpr hs.2) hs.1 x, sub_add_cancel]

end Flux

/-! ### Shared measure-theoretic helpers -/

section Helpers

lemma ennreal_holderTriple_ofReal {p q : ℝ} (hpq : p.HolderConjugate q) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 :=
  ⟨by
    rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hpq.symm.pos.le),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩

lemma memLp_ofReal_of_integrable_norm_rpow {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p) {f : α → E}
    (hf_meas : AEStronglyMeasurable f μ) (hint : Integrable (fun x ↦ ‖f x‖ ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  refine (memLp_norm_rpow_iff (p := ENNReal.ofReal p) (q := ENNReal.ofReal p)
    hf_meas hp0 ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.div_self hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  exact memLp_one_iff_integrable.mpr hint

lemma memLp_deriv_of_contDiffOn {Φ : ℝ → ℝ} {t r : ℝ} (hΦ : ContDiffOn ℝ 1 Φ (Ici 0)) :
    MemLp (deriv Φ) (ENNReal.ofReal r) (volume.restrict (Ioo 0 t)) :=
  (ContinuousOn.memLp_restrict_of_subset_isCompact
    ((hΦ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono Icc_subset_Ici_self)
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self (ENNReal.ofReal r)).ae_eq
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      ((hΦ.differentiableOn one_ne_zero s hs.1.le).differentiableAt
        (Ici_mem_nhds hs.1)).derivWithin (uniqueDiffOn_Ici 0 s hs.1.le))

lemma measurePreserving_timeReflect (t : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ t - s) (volume.restrict (Ioo 0 t))
      (volume.restrict (Ioo 0 t)) := by
  have hmeas : Measurable (fun s : ℝ ↦ t - s) := by fun_prop
  refine ⟨hmeas, ?_⟩; ext E hE
  rw [Measure.map_apply hmeas hE, Measure.restrict_apply (hE.preimage hmeas),
    Measure.restrict_apply hE,
    show (fun s : ℝ ↦ t - s) ⁻¹' E ∩ Ioo 0 t = (fun s : ℝ ↦ t - s) ⁻¹' (E ∩ Ioo 0 t) by
      ext s; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, sub_pos.mpr h3, sub_lt_self t h2⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩]
  exact (Measure.measurePreserving_sub_left volume t).measure_preimage
    (hE.inter measurableSet_Ioo).nullMeasurableSet

lemma memLp_cutoffPart_Ioo {t p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    {g dg : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 t))
    (hdg : MemLp dg (ENNReal.ofReal p) (volume.restrict (Ioo 0 t))) (ε : CutoffSign) :
    MemLp (fun s ↦ ε.part (r ^ p * |g s| ^ p - |dg s| ^ p) ^ (1 / p))
      (ENNReal.ofReal p) (volume.restrict (Ioo 0 t)) := by
  have hdiff_meas : AEStronglyMeasurable (fun s ↦ r ^ p * |g s| ^ p - |dg s| ^ p)
      (volume.restrict (Ioo 0 t)) :=
    ((continuousOn_const.mul ((hg.mono Ioo_subset_Icc_self).abs.rpow_const
        fun _ _ ↦ Or.inr hp.le)).aestronglyMeasurable measurableSet_Ioo).sub
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable
        hdg.aestronglyMeasurable.norm)
  have hpart_meas : AEStronglyMeasurable
      (fun s ↦ ε.part (r ^ p * |g s| ^ p - |dg s| ^ p) ^ (1 / p))
      (volume.restrict (Ioo 0 t)) := by
    refine (continuous_id.rpow_const
      fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le)).comp_aestronglyMeasurable ?_
    cases ε
    · rw [show (fun s ↦ CutoffSign.pos.part (r ^ p * |g s| ^ p - |dg s| ^ p)) =
          fun s ↦ max (r ^ p * |g s| ^ p - |dg s| ^ p) 0 by ext s; rw [CutoffSign.part_pos]]
      exact continuous_max.comp_aestronglyMeasurable
        (hdiff_meas.prodMk aestronglyMeasurable_const)
    · rw [show (fun s ↦ CutoffSign.neg.part (r ^ p * |g s| ^ p - |dg s| ^ p)) =
          fun s ↦ max (-(r ^ p * |g s| ^ p - |dg s| ^ p)) 0 by ext s; rw [CutoffSign.part_neg]]
      exact continuous_max.comp_aestronglyMeasurable
        (hdiff_meas.neg.prodMk aestronglyMeasurable_const)
  refine memLp_ofReal_of_integrable_norm_rpow hp hpart_meas ?_
  have h2 := hdg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h2
  have hdom : IntegrableOn (fun s ↦ r ^ p * |g s| ^ p + ‖dg s‖ ^ p) (Ioo 0 t) volume :=
    (((continuousOn_const (c := r ^ p)).mul (hg.abs.rpow_const
      fun _ _ ↦ Or.inr hp.le)).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self |>.add h2
  refine Integrable.mono' hdom ((continuous_id.rpow_const
    fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable hpart_meas.norm) (ae_of_all _ fun s ↦ ?_)
  have hpart_nn := ε.part_nonneg (r ^ p * |g s| ^ p - |dg s| ^ p)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hpart_nn _),
    ← Real.rpow_mul hpart_nn, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hgp_nn : 0 ≤ r ^ p * |g s| ^ p :=
    mul_nonneg (Real.rpow_nonneg hr p) (Real.rpow_nonneg (abs_nonneg (g s)) p)
  have hdg_nn : ‖dg s‖ ^ p = |dg s| ^ p := by rw [Real.norm_eq_abs]
  have hdg_nonneg : 0 ≤ |dg s| ^ p := Real.rpow_nonneg (abs_nonneg _) p
  cases ε <;> simp only [CutoffSign.part_pos, CutoffSign.part_neg, max_le_iff]
  · exact ⟨by linarith [hdg_nn, hdg_nonneg], add_nonneg hgp_nn (hdg_nn ▸ hdg_nonneg)⟩
  · exact ⟨by linarith [hgp_nn, hdg_nn, hdg_nonneg], add_nonneg hgp_nn (hdg_nn ▸ hdg_nonneg)⟩

lemma memLp_exp_norm_mul {E : Type*} [NormedAddCommGroup E]
    {t r_exp : ℝ} {φ : ℝ → ℝ} {v : ℝ → E} {A : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t)) (hA_nn : ∀ s, 0 ≤ A s)
    (hA_lp : MemLp A (ENNReal.ofReal r_exp) (volume.restrict (Ioo 0 t))) :
    MemLp (fun s ↦ (Real.exp (-φ s) * ‖v s‖) * A s) (ENNReal.ofReal r_exp)
      (volume.restrict (Ioo 0 t)) := by
  have hcont : ContinuousOn (fun s ↦ Real.exp (-φ s) * ‖v s‖) (Icc 0 t) :=
    (Real.continuous_exp.comp_continuousOn hφ.neg).mul hv.norm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine hA_lp.of_le_mul (c := C)
    (((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      hA_lp.aestronglyMeasurable) (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
  have h1 := hC s (Ioo_subset_Icc_self hs)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))] at h1
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (hA_nn s)),
    Real.norm_of_nonneg (hA_nn s)]
  exact mul_le_mul_of_nonneg_right h1 (hA_nn s)

lemma memLp_exp_smul_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω r t : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc 0 t)) :
    MemLp (fun s ↦ Real.exp (-(ω * s)) • f s) (ENNReal.ofReal r) (volume.restrict (Ioo 0 t)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.smul hf)
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self (ENNReal.ofReal r)

lemma expWeightedLpENorm_indicator_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω p t : ℝ} (f : ℝ → E) :
    expWeightedLpENorm ω p (Ioi 0) ((Ioo 0 t).indicator f) =
      expWeightedLpENorm ω p (Ioo 0 t) f := by
  rw [expWeightedLpENorm_def, expWeightedLpENorm_def,
    show (fun s ↦ Real.exp (-(ω * s)) • (Ioo 0 t).indicator f s) =
      (Ioo 0 t).indicator (fun s ↦ Real.exp (-(ω * s)) • f s) by
      ext s; by_cases hs : s ∈ Ioo 0 t <;> simp [hs],
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]

lemma weightedLpNorm_eq_rpow_integral_of_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ → ℝ} {p t : ℝ} (hp : 0 < p) {g : ℝ → E}
    (hg_mem : MemLp (fun s ↦ Real.exp (-φ s) • g s) (ENNReal.ofReal p)
      (volume.restrict (Ioo 0 t))) :
    weightedLpNorm φ p (Ioo 0 t) g =
      (∫ s in Ioo 0 t, (Real.exp (-φ s) * ‖g s‖) ^ p) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hfin : (∫⁻ s in Ioo 0 t, ‖Real.exp (-φ s) • g s‖ₑ ^ p) < ⊤ := by
    have h1 := hg_mem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      hg_mem.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at h1
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at h1; exact lt_irrefl ⊤ h1
  have hint_eq : (fun s ↦ (‖Real.exp (-φ s) • g s‖ₑ ^ p).toReal) =
      fun s ↦ (Real.exp (-φ s) * ‖g s‖) ^ p := by
    ext s; rw [← ENNReal.toReal_rpow, eNorm_smul, Real.eNorm_eq_ofReal (Real.exp_nonneg _),
      ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  rw [weightedLpNorm_def, weightedLpENorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg_mem.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow,
    ← ENNReal.ofReal_toReal hfin.ne,
    ← integral_toReal (hg_mem.aestronglyMeasurable.eNorm.pow_const p)
      (ae_of_all _ fun _ ↦ ENNReal.rpow_lt_top_of_nonneg hp.le eNorm_ne_top),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ ENNReal.toReal_nonneg)]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ congrFun hint_eq s

lemma weightedLpNorm_weighted_eq_rpow_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ → ℝ} {p t : ℝ} (hp : 0 < p) (hφ : ContinuousOn φ (Icc 0 t))
    {A : ℝ → ℝ} (hA_nn : ∀ s, 0 ≤ A s)
    (hA_lp : MemLp A (ENNReal.ofReal p) (volume.restrict (Ioo 0 t)))
    {u : ℝ → E} (hu : ContinuousOn u (Icc 0 t)) :
    (∫ s in Ioo 0 t, ((Real.exp (-φ s) * ‖u s‖) * A s) ^ p) ^ (1 / p) =
      weightedLpNorm φ p (Ioo 0 t) (fun s ↦ A s • u s) := by
  have h1 := (memLp_exp_norm_mul hφ hu hA_nn hA_lp).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h1
  have hmem : MemLp (fun s ↦ Real.exp (-φ s) • (A s • u s)) (ENNReal.ofReal p)
      (volume.restrict (Ioo 0 t)) := by
    have hexp_m : AEStronglyMeasurable (fun s ↦ Real.exp (-φ s)) (volume.restrict (Ioo 0 t)) :=
      (Real.continuous_exp.comp_continuousOn (hφ.neg.mono Ioo_subset_Icc_self)).aestronglyMeasurable
        measurableSet_Ioo
    refine memLp_ofReal_of_integrable_norm_rpow hp (hexp_m.smul (hA_lp.aestronglyMeasurable.smul
      ((hu.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))) ?_
    refine h1.congr (ae_of_all _ fun s ↦ ?_)
    dsimp only; rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (hA_nn s),
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (hA_nn s))]
    congr 1; ring
  rw [weightedLpNorm_eq_rpow_integral_of_memLp hp hmem]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (hA_nn s)]; congr 1; ring

lemma weightedLpNorm_timeReflect_eq_expWeightedLpNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ω q t : ℝ} (f : ℝ → E) :
    weightedLpNorm (fun s ↦ ω * (t - s)) q (Ioo 0 t) (fun s ↦ f (t - s)) =
      expWeightedLpNorm ω q (Ioo 0 t) f := by
  rw [weightedLpNorm_def, weightedLpENorm_def, expWeightedLpNorm_def, expWeightedLpENorm_def]
  congr 1
  have hmp := measurePreserving_timeReflect t
  by_cases hf : AEStronglyMeasurable (fun r ↦ Real.exp (-(ω * r)) • f r) (volume.restrict (Ioo 0 t))
  · exact eLpNorm_comp_measurePreserving hf hmp
  · rw [eLpNorm_of_not_aestronglyMeasurable fun h ↦ hf
        ((h.comp_measurePreserving hmp).congr (ae_of_all _ fun r ↦ by simp)),
      eLpNorm_of_not_aestronglyMeasurable hf]

lemma expWeightedLpNorm_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω p : ℝ} {I : Set ℝ} {f g : ℝ → E} (h : f =ᵐ[volume.restrict I] g) :
    expWeightedLpNorm ω p I f = expWeightedLpNorm ω p I g := by
  rw [expWeightedLpNorm_def, expWeightedLpNorm_def, expWeightedLpENorm_def, expWeightedLpENorm_def]
  congr 1; exact eLpNorm_congr_ae (h.mono fun _ hs ↦ by dsimp only at hs ⊢; rw [hs])

lemma expWeightedLpNorm_rpow_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ω p a : ℝ} (hp : 0 < p) {f : ℝ → E}
    (hf : MemLp (fun s ↦ Real.exp (-(ω * s)) • f s) (ENNReal.ofReal p)
      (volume.restrict (Ioo 0 a))) :
    expWeightedLpNorm ω p (Ioo 0 a) f ^ p =
      ∫ s in Ioo 0 a, ‖f s‖ ^ p * Real.exp (-(p * ω * s)) := by
  have h := weightedLpNorm_eq_rpow_integral_of_memLp hp hf
  rw [weightedLpNorm_def, weightedLpENorm_def] at h
  rw [expWeightedLpNorm_def, expWeightedLpENorm_def, h,
    ← Real.rpow_mul (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity),
    one_div_mul_cancel hp.ne', Real.rpow_one]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [Real.mul_rpow (Real.exp_nonneg _) (norm_nonneg _), ← Real.exp_mul,
    show -(ω * s) * p = -(p * ω * s) by ring, mul_comm]

end Helpers

/-! ### Section 3: Duhamel cutoff identity and forward weighted $L^p$ estimates -/

section CutoffLp

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- Duhamel cutoff identity for a $C^1([0, \infty))$ cutoff $\Phi$ with $\Phi(0) = 0$:
$\Phi(s) S(s) x = (\mathcal{K}^+_S (\Phi' S(\cdot) x))(s)$ for all $s \ge 0$ and $x \in B$. -/
theorem realOperator_mul_cutoff_eq_duhamelConv (S : StronglyContinuousSemigroup B) {Φ : ℝ → ℝ}
    (hΦ_c1 : ContDiffOn ℝ 1 Φ (Ici 0)) (hΦ0 : Φ 0 = 0) {s : ℝ} (hs : 0 ≤ s) (x : B) :
    Φ s • S.realOperator s x = duhamelConv S (fun r ↦ deriv Φ r • S.realOperator r x) s := by
  rcases eq_or_lt_of_le hs with rfl | _
  · rw [hΦ0, zero_smul, duhamelConv_zero_right]
  · have hac := (hΦ_c1.mono (uIcc_of_le hs ▸ Icc_subset_Ici_self)).absolutelyContinuousOnInterval
    rw [duhamelConv_apply, setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [map_smul, ← S.realOperator_add_apply (s - r) r (sub_nonneg.mpr hr.2.le) hr.1.le x,
        sub_add_cancel],
      integral_smul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs,
      hac.integral_deriv_eq_sub, hΦ0, sub_zero]

/-- Duhamel cutoff identity for a Sobolev cutoff $\Phi \in W^{1,p}(]0, T[)$ with $\Phi(0) = 0$:
$\Phi(s) S(s) x = (\mathcal{K}^+_S (\Phi' S(\cdot) x))(s)$ for all $s \in [0, T]$ and $x \in B$. -/
theorem realOperator_mul_w1p_cutoff_eq_duhamelConv (S : StronglyContinuousSemigroup B) {T p : ℝ}
    (hT : 0 < T) (Φ : IntervalW1p 0 T p) (hΦ0 : w1pRep hT Φ 0 = 0) {s : ℝ} (hs : s ∈ Icc 0 T)
    (x : B) :
    w1pRep hT Φ s • S.realOperator s x =
      duhamelConv S (fun r ↦ w1pDeriv Φ r • S.realOperator r x) s := by
  rcases eq_or_lt_of_le hs.1 with rfl | _
  · rw [hΦ0, zero_smul, duhamelConv_zero_right]
  · rw [duhamelConv_apply, setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [map_smul, ← S.realOperator_add_apply (s - r) r (sub_nonneg.mpr hr.2.le) hr.1.le x,
        sub_add_cancel],
      integral_smul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1,
      integral_w1pDeriv_eq_sub hT Φ (left_mem_Icc.mpr hT.le) hs, hΦ0, sub_zero]

private lemma integrableOn_norm_rpow_mul_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω p t : ℝ} (hp : 0 < p) {f : ℝ → E}
    (hf : MemLp (fun s ↦ Real.exp (-(ω * s)) • f s) (ENNReal.ofReal p)
      (volume.restrict (Ioo 0 t))) :
    IntegrableOn (fun s ↦ ‖f s‖ ^ p * Real.exp (-(p * ω * s))) (Ioo 0 t) volume := by
  have h1 := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h1
  refine h1.congr (ae_of_all _ fun s ↦ ?_)
  dsimp only; rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.mul_rpow (Real.exp_nonneg _) (norm_nonneg _), ← Real.exp_mul,
    show -(ω * s) * p = -(p * ω * s) by ring, mul_comm]

private lemma expWeightedLpNorm_cutoffPart_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω p t : ℝ} (hp : 0 < p) {r : ℝ} (hr : 0 ≤ r) {g dg : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 t))
    (hdg : MemLp dg (ENNReal.ofReal p) (volume.restrict (Ioo 0 t))) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 t)) (η : CutoffSign) :
    expWeightedLpNorm ω p (Ioo 0 t)
        (fun s ↦ η.part (r ^ p * |g s| ^ p - |dg s| ^ p) ^ (1 / p) • f s) =
      (∫ s in Ioo 0 t,
        η.part (r ^ p * |g s| ^ p - |dg s| ^ p) * (‖f s‖ ^ p * Real.exp (-(p * ω * s)))) ^
        (1 / p) := by
  have h := weightedLpNorm_weighted_eq_rpow_integral (φ := fun s ↦ ω * s) hp
    (continuousOn_const.mul continuousOn_id) (fun s ↦ Real.rpow_nonneg (η.part_nonneg _) _)
    (memLp_cutoffPart_Ioo hp hr hg hdg η) hf
  rw [weightedLpNorm_def, weightedLpENorm_def] at h
  rw [expWeightedLpNorm_def, expWeightedLpENorm_def, ← h]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  have hpart_nn := η.part_nonneg (r ^ p * |g s| ^ p - |dg s| ^ p)
  rw [Real.mul_rpow (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (Real.rpow_nonneg hpart_nn _), Real.mul_rpow (Real.exp_nonneg _) (norm_nonneg _),
    ← Real.rpow_mul hpart_nn, one_div_mul_cancel hp.ne', Real.rpow_one, ← Real.exp_mul,
    show -(ω * s) * p = -(p * ω * s) by ring]; ring

/-- Unified forward weighted $L^p$ cutoff bound (`\eqref{L2.6p}` for `ε = .pos` and
`\eqref{L2.6bisp}` for `ε = .neg`) on `(0, t)` for any pair `(g, dg)` satisfying the Duhamel
cutoff identity `g s • S(s)x = (K^+_S (dg · S(·)x))(s)` on `(0, t)`. -/
theorem expWeightedLpNorm_cutoff_part_le (S : StronglyContinuousSemigroup B) {ω p t : ℝ}
    (hp : 1 < p) (ht : 0 < t) (hK : duhamelENorm S ω p ≠ ⊤) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 t)) (hm_bound : ∀ s ∈ Icc 0 t, ‖S.realOperator s‖ ≤ m s)
    {g dg : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 t))
    (hdg_lp : MemLp dg (ENNReal.ofReal p) (volume.restrict (Ioo 0 t))) (x : B)
    (hdu : ∀ s ∈ Ioo 0 t,
      g s • S.realOperator s x = duhamelConv S (fun r ↦ dg r • S.realOperator r x) s)
    (ε : CutoffSign) :
    expWeightedLpNorm ω p (Ioo 0 t)
        (fun s ↦ ε.part (duhamelRadius S ω p ^ p * |g s| ^ p - |dg s| ^ p) ^ (1 / p) •
          S.realOperator s x) ≤
      expWeightedLpNorm ω p (Ioo 0 t)
        (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ p * |g s| ^ p - |dg s| ^ p) ^ (1 / p) •
          m s) * ‖x‖ := by
  rcases subsingleton_or_nontrivial B with _ | _
  · have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0; simp [expWeightedLpNorm_def, expWeightedLpENorm_def]
  have hp0 : 0 < p := by linarith
  let r := duhamelRadius S ω p
  have hr_pos : 0 < r := (duhamelRadius_pos_iff S ω hp.le).mpr hK
  let A : ℝ → ℝ := fun s ↦ r ^ p * |g s| ^ p - |dg s| ^ p
  let u : ℝ → B := fun s ↦ S.realOperator s x
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    (S.realOperator_continuousOn_Ici x).mono Icc_subset_Ici_self
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-(ω * s))) (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn hexp_cont
  have hCe_nn : 0 ≤ Ce := (norm_nonneg _).trans (hCe 0 ⟨le_rfl, ht.le⟩)
  have hgu_memLp : MemLp (fun s ↦ Real.exp (-(ω * s)) • (g s • u s)) (ENNReal.ofReal p)
      (volume.restrict (Ioo 0 t)) := memLp_exp_smul_of_continuousOn (hg_cont.smul hu_cont)
  have hdgu_memLp : MemLp (fun s ↦ Real.exp (-(ω * s)) • (dg s • u s)) (ENNReal.ofReal p)
      (volume.restrict (Ioo 0 t)) := by
    refine hdg_lp.of_le_mul (c := Ce * Cu)
      (((hexp_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).smul
        (hdg_lp.aestronglyMeasurable.smul
          ((hu_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hs_icc := Ioo_subset_Icc_self hs
    have hce_s : Real.exp (-(ω * s)) ≤ Ce := by
      simpa [Real.norm_of_nonneg (Real.exp_nonneg _)] using hCe s hs_icc
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
    calc Real.exp (-(ω * s)) * (|dg s| * ‖u s‖) = (Real.exp (-(ω * s)) * ‖u s‖) * |dg s| := by ring
      _ ≤ (Ce * Cu) * |dg s| := mul_le_mul_of_nonneg_right
          (mul_le_mul hce_s (hCu s hs_icc) (norm_nonneg _) hCe_nn) (abs_nonneg _)
  have hdu_bound : expWeightedLpNorm ω p (Ioo 0 t) (fun s ↦ g s • u s) ≤
      duhamelNorm S ω p * expWeightedLpNorm ω p (Ioo 0 t) (fun s ↦ dg s • u s) := by
    let v : ℝ → B := (Ioo 0 t).indicator (fun s ↦ dg s • u s)
    have hv_enorm : expWeightedLpENorm ω p (Ioi 0) v =
        expWeightedLpENorm ω p (Ioo 0 t) (fun s ↦ dg s • u s) := expWeightedLpENorm_indicator_Ioo _
    have hv_lt : expWeightedLpENorm ω p (Ioi 0) v < ⊤ := by
      rw [hv_enorm, expWeightedLpENorm_def]; exact hdgu_memLp.eLpNorm_lt_top
    have hcongr : (fun s ↦ Real.exp (-(ω * s)) • (g s • u s)) =ᵐ[volume.restrict (Ioo 0 t)]
        fun s ↦ Real.exp (-(ω * s)) • duhamelConv S v s :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        dsimp only; congr 1
        rw [show g s • u s = g s • S.realOperator s x from rfl, hdu s hs,
          duhamelConv_apply, duhamelConv_apply]
        exact setIntegral_congr_fun measurableSet_Ioo fun r' hr' ↦ by
          simp [v, u, hr'.1, hr'.2.trans hs.2]
    have hgu_enorm : expWeightedLpENorm ω p (Ioo 0 t) (fun s ↦ g s • u s) ≤
        expWeightedLpENorm ω p (Ioi 0) (duhamelConv S v) := by
      rw [expWeightedLpENorm_def, expWeightedLpENorm_def, eLpNorm_congr_ae hcongr]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    calc expWeightedLpNorm ω p (Ioo 0 t) (fun s ↦ g s • u s)
        = (expWeightedLpENorm ω p (Ioo 0 t) (fun s ↦ g s • u s)).toReal :=
          expWeightedLpNorm_def _ _ _ _
      _ ≤ (expWeightedLpENorm ω p (Ioi 0) (duhamelConv S v)).toReal := ENNReal.toReal_mono
          ((expWeightedLpENorm_duhamelConv_le S ω hp0 hv_lt).trans_lt
            (ENNReal.mul_lt_top hK.lt_top hv_lt)).ne hgu_enorm
      _ = expWeightedLpNorm ω p (Ioi 0) (duhamelConv S v) := (expWeightedLpNorm_def _ _ _ _).symm
      _ ≤ duhamelNorm S ω p * expWeightedLpNorm ω p (Ioi 0) v :=
          expWeightedLpNorm_duhamelConv_le hp0 hK hv_lt
      _ = duhamelNorm S ω p * expWeightedLpNorm ω p (Ioo 0 t) (fun s ↦ dg s • u s) := by
          rw [expWeightedLpNorm_def, hv_enorm, ← expWeightedLpNorm_def]
  have hr_mul : r * expWeightedLpNorm ω p (Ioo 0 t) (fun s ↦ g s • u s) ≤
      expWeightedLpNorm ω p (Ioo 0 t) (fun s ↦ dg s • u s) := by
    rw [duhamelNorm_eq_one_div_duhamelRadius, one_div] at hdu_bound
    exact (mul_le_mul_of_nonneg_left hdu_bound hr_pos.le).trans_eq
      (mul_inv_cancel_left₀ hr_pos.ne' _)
  have hr_rpow : r ^ p * (∫ s in Ioo 0 t, ‖g s • u s‖ ^ p * Real.exp (-(p * ω * s))) ≤
      ∫ s in Ioo 0 t, ‖dg s • u s‖ ^ p * Real.exp (-(p * ω * s)) := by
    have hpow := Real.rpow_le_rpow
      (mul_nonneg hr_pos.le (expWeightedLpNorm_nonneg _ _ _ _)) hr_mul hp0.le
    rwa [Real.mul_rpow hr_pos.le (expWeightedLpNorm_nonneg _ _ _ _),
      expWeightedLpNorm_rpow_eq_integral hp0 hgu_memLp,
      expWeightedLpNorm_rpow_eq_integral hp0 hdgu_memLp] at hpow
  let W : ℝ → ℝ := fun s ↦ ‖u s‖ ^ p * Real.exp (-(p * ω * s))
  have hW_nn : ∀ s, 0 ≤ W s := fun s ↦ by dsimp [W]; positivity
  have hsmul_rpow : ∀ c : ℝ → ℝ,
      (fun s ↦ ‖c s • u s‖ ^ p * Real.exp (-(p * ω * s))) = fun s ↦ |c s| ^ p * W s := fun c ↦ by
    ext s; dsimp [W]; rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    ring
  have h1_int : IntegrableOn (fun s ↦ r ^ p * (|g s| ^ p * W s)) (Ioo 0 t) volume := by
    have h1_base : IntegrableOn (fun s ↦ r ^ p * (‖g s • u s‖ ^ p * Real.exp (-(p * ω * s))))
        (Ioo 0 t) volume := (integrableOn_norm_rpow_mul_exp hp0 hgu_memLp).const_mul (r ^ p)
    refine h1_base.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
    have hs := congrFun (hsmul_rpow g) s; dsimp only at hs ⊢; rw [hs]
  have h2_int : IntegrableOn (fun s ↦ |dg s| ^ p * W s) (Ioo 0 t) volume := by
    have h := integrableOn_norm_rpow_mul_exp hp0 hdgu_memLp; rwa [hsmul_rpow dg] at h
  have hA_eq : (fun s ↦ A s * W s) = fun s ↦ r ^ p * (|g s| ^ p * W s) - |dg s| ^ p * W s := by
    ext s; dsimp [A]; ring
  have hA_int : IntegrableOn (fun s ↦ A s * W s) (Ioo 0 t) volume := hA_eq ▸ h1_int.sub h2_int
  have hneg_int : IntegrableOn (fun s ↦ CutoffSign.neg.part (A s) * W s) (Ioo 0 t) volume := by
    refine Integrable.mono' (h1_int.add h2_int) ?_ (ae_of_all _ fun s ↦ ?_)
    · rw [show (fun s ↦ CutoffSign.neg.part (A s) * W s) = fun s ↦ max (-(A s * W s)) 0 by
        ext s; simp only [CutoffSign.part_neg]
        rcases le_or_gt (A s) 0 with hAs | hAs
        · rw [max_eq_left (neg_nonneg.mpr hAs), max_eq_left (by nlinarith [hW_nn s])]; ring
        · rw [max_eq_right (neg_nonpos.mpr hAs.le),
            max_eq_right (by nlinarith [hW_nn s]), zero_mul]]
      exact hA_int.aestronglyMeasurable.neg.sup aestronglyMeasurable_const
    · rw [Real.norm_of_nonneg (mul_nonneg (CutoffSign.neg.part_nonneg _) (hW_nn s)), Pi.add_apply]
      have hpart_le : CutoffSign.neg.part (A s) ≤ r ^ p * |g s| ^ p + |dg s| ^ p := by
        simp only [CutoffSign.part_neg, A, max_le_iff]
        have hgp_nn : 0 ≤ r ^ p * |g s| ^ p :=
          mul_nonneg (Real.rpow_nonneg hr_pos.le p) (Real.rpow_nonneg (abs_nonneg (g s)) p)
        exact ⟨by linarith [show 0 ≤ |dg s| ^ p by positivity], by positivity⟩
      nlinarith [hW_nn s, hpart_le]
  have hpos_le_neg : ∫ s in Ioo 0 t, CutoffSign.pos.part (A s) * W s ≤
      ∫ s in Ioo 0 t, CutoffSign.neg.part (A s) * W s := by
    have hsub_le : ∫ s in Ioo 0 t, A s * W s ≤ 0 := by
      rw [hA_eq, integral_sub h1_int h2_int, sub_nonpos, integral_const_mul,
        ← hsmul_rpow g, ← hsmul_rpow dg]
      exact hr_rpow
    rw [show (fun s ↦ CutoffSign.pos.part (A s) * W s) =
        fun s ↦ A s * W s + CutoffSign.neg.part (A s) * W s by
        ext s; linear_combination W s * CutoffSign.pos_part_sub_neg_part (A s),
      integral_add hA_int hneg_int]
    linarith
  have heps_le_neg : ∫ s in Ioo 0 t, ε.part (A s) * W s ≤
      ∫ s in Ioo 0 t, CutoffSign.neg.part (A s) * W s := by cases ε <;> [exact hpos_le_neg; rfl]
  have hm_nn : ∀ s ∈ Icc 0 t, 0 ≤ m s := fun s hs ↦ (norm_nonneg _).trans (hm_bound s hs)
  have hm_int : IntegrableOn
      (fun s ↦ CutoffSign.neg.part (A s) * (m s ^ p * Real.exp (-(p * ω * s))))
      (Ioo 0 t) volume := by
    have hneg_only := (memLp_cutoffPart_Ioo hp0 hr_pos.le hg_cont hdg_lp .neg).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hneg_only
    have hneg_only' : IntegrableOn (fun s ↦ CutoffSign.neg.part (A s)) (Ioo 0 t) volume := by
      refine hneg_only.congr (ae_of_all _ fun s ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg (Real.rpow_nonneg (CutoffSign.neg.part_nonneg _) _),
        ← Real.rpow_mul (CutoffSign.neg.part_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one]
    let me : ℝ → ℝ := fun s ↦ m s ^ p * Real.exp (-(p * ω * s))
    have hme_cont : ContinuousOn me (Icc 0 t) :=
      (hm_cont.rpow_const fun _ _ ↦ Or.inr hp0.le).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    obtain ⟨Cme, hCme⟩ := isCompact_Icc.exists_bound_of_continuousOn hme_cont
    refine Integrable.mono' (hneg_only'.mul_const (max Cme 0))
      (hneg_only'.aestronglyMeasurable.mul
        ((hme_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hs_icc := Ioo_subset_Icc_self hs
    have hme_nn : 0 ≤ me s := mul_nonneg (Real.rpow_nonneg (hm_nn s hs_icc) _) (Real.exp_nonneg _)
    have hme_le : me s ≤ Cme := by simpa [Real.norm_of_nonneg hme_nn] using hCme s hs_icc
    rw [Real.norm_of_nonneg (mul_nonneg (CutoffSign.neg.part_nonneg _) hme_nn)]
    exact mul_le_mul_of_nonneg_left (hme_le.trans (le_max_left _ _)) (CutoffSign.neg.part_nonneg _)
  have hneg_le_m : ∫ s in Ioo 0 t, CutoffSign.neg.part (A s) * W s ≤
      (∫ s in Ioo 0 t, CutoffSign.neg.part (A s) * (m s ^ p * Real.exp (-(p * ω * s)))) *
        ‖x‖ ^ p := by
    rw [← integral_mul_const]
    refine setIntegral_mono_on hneg_int (hm_int.mul_const _) measurableSet_Ioo fun s hs ↦ ?_
    have hs_icc := Ioo_subset_Icc_self hs
    have hu_le : ‖u s‖ ≤ m s * ‖x‖ := ((S.realOperator s).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hm_bound s hs_icc) (norm_nonneg x))
    calc CutoffSign.neg.part (A s) * W s
        ≤ CutoffSign.neg.part (A s) * ((m s * ‖x‖) ^ p * Real.exp (-(p * ω * s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) hu_le hp0.le) (Real.exp_nonneg _))
            (CutoffSign.neg.part_nonneg _)
      _ = CutoffSign.neg.part (A s) * (m s ^ p * Real.exp (-(p * ω * s))) * ‖x‖ ^ p := by
          rw [Real.mul_rpow (hm_nn s hs_icc) (norm_nonneg x)]; ring
  have hint_u_nn : 0 ≤ ∫ s in Ioo 0 t, ε.part (A s) * (‖u s‖ ^ p * Real.exp (-(p * ω * s))) :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ mul_nonneg (ε.part_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _))
  have hint_m_nn :
      0 ≤ ∫ s in Ioo 0 t, CutoffSign.neg.part (A s) * (‖m s‖ ^ p * Real.exp (-(p * ω * s))) :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ mul_nonneg (CutoffSign.neg.part_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _))
  rw [expWeightedLpNorm_cutoffPart_eq hp0 (duhamelRadius_nonneg S ω p) hg_cont hdg_lp hu_cont ε,
    expWeightedLpNorm_cutoffPart_eq hp0 (duhamelRadius_nonneg S ω p) hg_cont hdg_lp hm_cont .neg,
    show ‖x‖ = (‖x‖ ^ p) ^ (1 / p) by
      rw [← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp0.ne', Real.rpow_one],
    ← Real.mul_rpow hint_m_nn (Real.rpow_nonneg (norm_nonneg x) _)]
  refine Real.rpow_le_rpow hint_u_nn ?_ (one_div_nonneg.mpr hp0.le)
  have hm_norm_eq : (∫ s in Ioo 0 t,
      CutoffSign.neg.part (A s) * (‖m s‖ ^ p * Real.exp (-(p * ω * s)))) =
      ∫ s in Ioo 0 t, CutoffSign.neg.part (A s) * (m s ^ p * Real.exp (-(p * ω * s))) :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [Real.norm_of_nonneg (hm_nn s (Ioo_subset_Icc_self hs))]
  change _ ≤ _; rw [hm_norm_eq]; exact heps_le_neg.trans hneg_le_m

/-- Forward weighted $L^p$ cutoff bound (`\eqref{L2.6p}` and `\eqref{L2.6bisp}`) for an admissible
cutoff `Φ : ℝ → ℝ` (`IsAdmissibleCutoff Φ`). -/
theorem expWeightedLpNorm_admissibleCutoff_part_le (S : StronglyContinuousSemigroup B) {ω p t : ℝ}
    (hp : 1 < p) (ht : 0 < t) (hK : duhamelENorm S ω p ≠ ⊤) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 t)) (hm_bound : ∀ s ∈ Icc 0 t, ‖S.realOperator s‖ ≤ m s)
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleCutoff Φ) (ε : CutoffSign) (x : B) :
    expWeightedLpNorm ω p (Ioo 0 t)
        (fun s ↦ ε.part (duhamelRadius S ω p ^ p * Φ s ^ p - |deriv Φ s| ^ p) ^ (1 / p) •
          S.realOperator s x) ≤
      expWeightedLpNorm ω p (Ioo 0 t)
        (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ p * Φ s ^ p - |deriv Φ s| ^ p) ^
          (1 / p) • m s) * ‖x‖ := by
  have hmain := expWeightedLpNorm_cutoff_part_le S hp ht hK hm_cont hm_bound
    (hΦ.continuousOn.mono Icc_subset_Ici_self) (memLp_deriv_of_contDiffOn hΦ.contDiffOn) x
    (fun s hs ↦ realOperator_mul_cutoff_eq_duhamelConv S hΦ.contDiffOn hΦ.apply_zero hs.1.le x) ε
  have hae₁ : (fun s ↦ ε.part (duhamelRadius S ω p ^ p * Φ s ^ p - |deriv Φ s| ^ p) ^ (1 / p) •
        S.realOperator s x) =ᵐ[volume.restrict (Ioo 0 t)]
      fun s ↦ ε.part (duhamelRadius S ω p ^ p * |Φ s| ^ p - |deriv Φ s| ^ p) ^ (1 / p) •
        S.realOperator s x :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
      dsimp only; rw [abs_of_nonneg (hΦ.nonneg hs.1.le)]
  have hae₂ : (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ p * Φ s ^ p - |deriv Φ s| ^ p) ^
        (1 / p) • m s) =ᵐ[volume.restrict (Ioo 0 t)]
      fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ p * |Φ s| ^ p - |deriv Φ s| ^ p) ^
        (1 / p) • m s :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
      dsimp only; rw [abs_of_nonneg (hΦ.nonneg hs.1.le)]
  rw [expWeightedLpNorm_congr_ae hae₁, expWeightedLpNorm_congr_ae hae₂]
  exact hmain

/-- Forward weighted $L^p$ cutoff bound (`\eqref{L2.6p}` and `\eqref{L2.6bisp}`) for a Sobolev
cutoff `Φ : IntervalW1p 0 t p` with `w1pRep ht Φ 0 = 0`. -/
theorem expWeightedLpNorm_w1pCutoff_part_le (S : StronglyContinuousSemigroup B) {ω p t : ℝ}
    (hp : 1 < p) (ht : 0 < t) (hK : duhamelENorm S ω p ≠ ⊤) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc 0 t)) (hm_bound : ∀ s ∈ Icc 0 t, ‖S.realOperator s‖ ≤ m s)
    (Φ : IntervalW1p 0 t p) (hΦ0 : w1pRep ht Φ 0 = 0) (ε : CutoffSign) (x : B) :
    expWeightedLpNorm ω p (Ioo 0 t)
        (fun s ↦ ε.part (duhamelRadius S ω p ^ p * |w1pRep ht Φ s| ^ p - |w1pDeriv Φ s| ^ p) ^
          (1 / p) • S.realOperator s x) ≤
      expWeightedLpNorm ω p (Ioo 0 t)
        (fun s ↦ CutoffSign.neg.part (duhamelRadius S ω p ^ p * |w1pRep ht Φ s| ^ p -
          |w1pDeriv Φ s| ^ p) ^ (1 / p) • m s) * ‖x‖ :=
  expWeightedLpNorm_cutoff_part_le S hp ht hK hm_cont hm_bound
    ((continuous_w1pRep ht Φ).continuousOn) (memLp_w1pDeriv hp.le Φ) x
    (fun _ hs ↦ realOperator_mul_w1p_cutoff_eq_duhamelConv S ht Φ hΦ0 (Ioo_subset_Icc_self hs) x) ε

end CutoffLp

end Papers.arxiv_2303_09320
