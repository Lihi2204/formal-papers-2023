module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Alleaume, Miroslav Krstic,
   "Ensembles of Hyperbolic PDEs: Stabilization by Backstepping", arXiv:2307.13195 (v1),
   https://arxiv.org/abs/2307.13195, DOI: https://doi.org/10.1109/TAC.2024.3446723. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13195.KernelPicard

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Picard Successive-Approximation Bounds for Kernel Integral Equations (Section 6.3)

This module proves the interval-integrability helpers and exponential factorial contraction bounds
`picard_norm_bounds` (eqs. (130)–(156)) for the successive approximation sequence `picardIter`
from `arXiv:2307.13195v1`, Section 6.3, using the exact $M_\mu$ characteristic power estimates
along both $(\hat{x}, \hat{\xi})$ (`integral_charCurveXHat_pow_le`) and $(\chi, \zeta)$
(`integral_charCurveChi_pow_le`).

## Main declarations

* `integral_F_integrable`, `integral_eF_unitIcc_integrable`, `integral_G_integrable`,
  `integral_gF_unitIcc_integrable`: interval-integrability of all characteristic Picard integrands.
* `picard_norm_bounds`: inductive bounds $|\Delta F_n(x, \xi, y)| \le M (K x)^n / n!$ and
  $|\Delta G_n(x, \xi)| \le M (K x)^n / n!$ on $\mathcal{T} \times [0, 1]$ and $\mathcal{T}$.

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 6.3 (eqs. (130)–(156), lines 964–1041): `picard_norm_bounds`.

## Formalization Notes

* In Section 6.3 (lines 980–1040) of `arXiv:2307.13195v1`, the contraction constant $K$ writes
  $M_\lambda$ in place of $M_\mu$ due to the substitution erratum in eq. (140) (see
  `integral_charCurveXHat_pow_le` and `README.md#formalization-notes`); here $K$ uses the
  exact $M_\mu$ bound.
-/

public section

open Set MeasureTheory intervalIntegral Filter
open scoped Topology

namespace Papers.arxiv_2307_13195

theorem integral_F_integrable
    {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {L_lam L_mu : NNReal}
    {a : ℝ → ℝ → ℝ → ℝ} {B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ)}
    (hlam_lip : LipschitzOnWith L_lam (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hmu_lip : LipschitzOnWith L_mu mu unitIcc)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x)
    (ha_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ a q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    (hB_cont : ContinuousOn (fun p : ℝ × ℝ ↦ B p.1 p.2) triDomain)
    {F : ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) triDomain)
    {p : ℝ × ℝ} (hp : p ∈ triDomain) {y : ℝ} (hy : y ∈ unitIcc) :
    IntervalIntegrable (fun s ↦
      a (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) y *
        G (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) +
      evalUnitIcc
        (B (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)
          (toContinuousUnitIcc
            (F (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)))) y)
      volume 0 (charTimef lam mu y p.1 p.2) := by
  have hlam_cont := hlam_lip.continuousOn
  have hmu_cont := hmu_lip.continuousOn
  have hsf_nn := charTimef_nonneg hlam_cont hlam_pos hmu_cont hmu_pos hy hp
  have hxt : ContinuousOn (fun s ↦
      (charCurveXHat lam mu y p.1 p.2 s, charCurveXiHat lam mu y p.1 p.2 s))
      (uIcc 0 (charTimef lam mu y p.1 p.2)) :=
    ((continuousOn_charCurveXHat hlam_lip hmu_lip hlam_pos hmu_pos).comp
      ((continuousOn_const (c := (y, p))).prodMk continuousOn_id)
      fun s _ ↦ ⟨⟨hy, hp⟩, trivial⟩).prodMk
      ((continuousOn_charCurveXiHat hlam_lip hmu_lip hlam_pos hmu_pos).comp
        ((continuousOn_const (c := (y, p))).prodMk continuousOn_id)
        fun s _ ↦ ⟨⟨hy, hp⟩, trivial⟩)
  have hmem : ∀ s ∈ uIcc 0 (charTimef lam mu y p.1 p.2),
      (charCurveXHat lam mu y p.1 p.2 s, charCurveXiHat lam mu y p.1 p.2 s) ∈ triDomain := by
    intro s hs
    rw [uIcc_of_le hsf_nn] at hs
    exact charHat_pair_mem_triDomain hlam_cont hlam_pos hmu_cont hmu_pos hy hp hs
  have ha_s : ContinuousOn (fun s ↦
      a (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) y)
      (uIcc 0 (charTimef lam mu y p.1 p.2)) :=
    ha_cont.comp (hxt.prodMk continuousOn_const) fun s hs ↦ ⟨hmem s hs, hy⟩
  have hG_s : ContinuousOn (fun s ↦
      G (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s))
      (uIcc 0 (charTimef lam mu y p.1 p.2)) :=
    hG.comp hxt hmem
  have hB_s : ContinuousOn (fun s ↦ evalUnitIcc
      (B (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)
        (toContinuousUnitIcc
          (F (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)))) y)
      (uIcc 0 (charTimef lam mu y p.1 p.2)) :=
    continuous_evalUnitIcc.comp_continuousOn
      (((hB_cont.comp hxt hmem).clm_apply
        ((continuousOn_toContinuousUnitIcc hF).comp hxt hmem)).prodMk continuousOn_const)
  exact ((ha_s.mul hG_s).add hB_s).intervalIntegrable

theorem integral_eF_unitIcc_integrable
    {e : ℝ → ℝ → ℝ → ℝ}
    (he_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ e q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    {q : ℝ × ℝ} (hq : q ∈ triDomain) :
    IntervalIntegrable (fun y ↦ e q.1 q.2 y * F q.1 q.2 y) volume 0 1 := by
  have h1 : ContinuousOn (fun y ↦ e q.1 q.2 y) unitIcc :=
    he_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hq, hy⟩
  have h2 : ContinuousOn (fun y ↦ F q.1 q.2 y) unitIcc :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hq, hy⟩
  exact (h1.mul h2).intervalIntegrable_of_Icc zero_le_one

theorem integral_G_integrable
    {mu : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {e : ℝ → ℝ → ℝ → ℝ}
    (hmu_cont : ContinuousOn mu unitIcc) (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u)
    (hd_cont : ContinuousOn (fun p : ℝ × ℝ ↦ d p.1 p.2) triDomain)
    (he_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ e q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    {F : ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) triDomain)
    {p : ℝ × ℝ} (hp : p ∈ triDomain) :
    IntervalIntegrable (fun s ↦
      d (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) *
        G (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) +
      ∫ y in (0 : ℝ)..1,
        e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
          F (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y)
      volume 0 (charTimeF mu p.1 p.2) := by
  have hsF_nn := charTimeF_nonneg hmu_cont hmu_pos hp
  have hxt : ContinuousOn (fun s ↦ (charCurveChi mu p.1 p.2 s, charCurveZeta mu p.1 p.2 s))
      (uIcc 0 (charTimeF mu p.1 p.2)) :=
    ((continuousOn_charCurveChi hmu_cont hmu_pos).comp
      (continuousOn_const.prodMk continuousOn_id) fun s _ ↦ ⟨hp, trivial⟩).prodMk
      ((continuousOn_charCurveZeta hmu_cont hmu_pos).comp
        (continuousOn_const.prodMk continuousOn_id) fun s _ ↦ ⟨hp, trivial⟩)
  have hmem : ∀ s ∈ uIcc 0 (charTimeF mu p.1 p.2),
      (charCurveChi mu p.1 p.2 s, charCurveZeta mu p.1 p.2 s) ∈ triDomain := by
    intro s hs
    rw [uIcc_of_le hsF_nn] at hs
    exact charCurve_pair_mem_triDomain hmu_cont hmu_pos hp hs
  obtain ⟨eExt, heExt, heExt_eq⟩ := picardExtTriUnit he_cont
  obtain ⟨FExt, hFExt, hFExt_eq⟩ := picardExtTriUnit hF
  have heF_ext : Continuous (fun r : ℝ × ℝ ↦
      ∫ y in (0 : ℝ)..1, eExt (r, picardUnitProj y) * FExt (r, picardUnitProj y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (r : ℝ × ℝ) (y : ℝ) ↦ eExt (r, picardUnitProj y) * FExt (r, picardUnitProj y))
      ((heExt.comp (continuous_fst.prodMk (continuous_picardUnitProj.comp continuous_snd))).mul
        (hFExt.comp (continuous_fst.prodMk (continuous_picardUnitProj.comp continuous_snd))))
      continuous_const
  have heF_tri : ContinuousOn (fun r : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..1, e r.1 r.2 y * F r.1 r.2 y)
      triDomain := by
    refine heF_ext.continuousOn.congr fun r hr ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    rw [picardUnitProj_of_mem hy,
      heExt_eq (show (r, y) ∈ triDomain ×ˢ unitIcc from ⟨hr, hy⟩),
      hFExt_eq (show (r, y) ∈ triDomain ×ˢ unitIcc from ⟨hr, hy⟩)]
  exact (((hd_cont.comp hxt hmem).mul (hG.comp hxt hmem)).add
    (heF_tri.comp hxt hmem)).intervalIntegrable

theorem integral_gF_unitIcc_integrable
    {mu : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hmu_cont : ContinuousOn mu unitIcc) (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u)
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (unitIcc ×ˢ unitIcc))
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    {p : ℝ × ℝ} (hp : p ∈ triDomain) :
    IntervalIntegrable (fun y ↦ g (charStartChi0 mu p.1 p.2) y * F (charStartChi0 mu p.1 p.2) 0 y)
      volume 0 1 := by
  have hχ0 := charStartChi0_mem_unitIcc hmu_cont hmu_pos hp
  have h1 : ContinuousOn (fun y ↦ g (charStartChi0 mu p.1 p.2) y) unitIcc :=
    hg_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hχ0, hy⟩
  have h2 : ContinuousOn (fun y ↦ F (charStartChi0 mu p.1 p.2) 0 y) unitIcc :=
    hF.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ ⟨left_edge_mem_triDomain hχ0, hy⟩
  exact (h1.mul h2).intervalIntegrable_of_Icc zero_le_one

/-- Exponential-factorial Picard contraction estimates (`arXiv:2307.13195v1`, Section 6.3, eqs.
(130)–(156), using the exact $M_\mu$ bound along $\hat{x}$). -/
theorem picard_norm_bounds
    {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {L_lam L_mu : NNReal}
    {a : ℝ → ℝ → ℝ → ℝ} {d : ℝ → ℝ → ℝ} {e : ℝ → ℝ → ℝ → ℝ}
    {f g : ℝ → ℝ → ℝ} {B : ℝ → ℝ → C(↥unitIcc, ℝ) →L[ℝ] C(↥unitIcc, ℝ)}
    {M_mu M_a M_B M_d M_e M_f M_g : ℝ}
    (hlam_lip : LipschitzOnWith L_lam (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hmu_lip : LipschitzOnWith L_mu mu unitIcc)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x)
    (ha_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ a q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    (hd_cont : ContinuousOn (fun p : ℝ × ℝ ↦ d p.1 p.2) triDomain)
    (he_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ e q.1.1 q.1.2 q.2) (triDomain ×ˢ unitIcc))
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hB_cont : ContinuousOn (fun p : ℝ × ℝ ↦ B p.1 p.2) triDomain)
    (hM_mu : ∀ u ∈ unitIcc, (mu u)⁻¹ ≤ M_mu)
    (hM_a : 0 ≤ M_a) (ha_bd : ∀ q ∈ triDomain ×ˢ unitIcc, |a q.1.1 q.1.2 q.2| ≤ M_a)
    (hM_B : 0 ≤ M_B) (hB_bd : ∀ p ∈ triDomain, ‖B p.1 p.2‖ ≤ M_B)
    (hM_d : 0 ≤ M_d) (hd_bd : ∀ p ∈ triDomain, |d p.1 p.2| ≤ M_d)
    (hM_e : 0 ≤ M_e) (he_bd : ∀ q ∈ triDomain ×ˢ unitIcc, |e q.1.1 q.1.2 q.2| ≤ M_e)
    (hM_f : 0 ≤ M_f) (hf_bd : ∀ p ∈ unitIcc ×ˢ unitIcc, |f p.1 p.2| ≤ M_f)
    (hM_g : 0 ≤ M_g) (hg_bd : ∀ p ∈ unitIcc ×ˢ unitIcc, |g p.1 p.2| ≤ M_g) :
    let K : ℝ := M_mu * (M_g + 1) * (M_a + M_B) + M_mu * (M_d + M_e)
    let M : ℝ := (M_g + 1) * M_f
    ∀ n : ℕ,
      (∀ p ∈ triDomain, ∀ y ∈ unitIcc,
        |(picardIter lam mu a d e f g B (n + 1)).1 p.1 p.2 y -
          (picardIter lam mu a d e f g B n).1 p.1 p.2 y| ≤ M * (K * p.1) ^ n / n.factorial) ∧
      (∀ p ∈ triDomain,
        |(picardIter lam mu a d e f g B (n + 1)).2 p.1 p.2 -
          (picardIter lam mu a d e f g B n).2 p.1 p.2| ≤ M * (K * p.1) ^ n / n.factorial) := by
  intro K M
  have hlam_cont := hlam_lip.continuousOn
  have hmu_cont := hmu_lip.continuousOn
  have hM_mu_nn : 0 ≤ M_mu :=
    (inv_nonneg.2 (hmu_pos 0 zero_mem_unitIcc).le).trans (hM_mu 0 zero_mem_unitIcc)
  have hK_nn : 0 ≤ K := by positivity
  have hM_nn : 0 ≤ M := by positivity
  have hcont_all := continuousOn_picardIter hlam_lip hmu_lip hlam_pos hmu_pos
    ha_cont hd_cont he_cont hf_cont hg_cont hB_cont
  have hΔF_eq : ∀ n : ℕ, ∀ p ∈ triDomain, ∀ y ∈ unitIcc,
      (picardIter lam mu a d e f g B (n + 2)).1 p.1 p.2 y -
        (picardIter lam mu a d e f g B (n + 1)).1 p.1 p.2 y =
      ∫ s in (0 : ℝ)..charTimef lam mu y p.1 p.2,
        (a (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) y *
          ((picardIter lam mu a d e f g B (n + 1)).2
              (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) -
            (picardIter lam mu a d e f g B n).2
              (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)) +
        evalUnitIcc
          (B (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)
            (toContinuousUnitIcc (fun z ↦
              (picardIter lam mu a d e f g B (n + 1)).1
                  (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) z -
                (picardIter lam mu a d e f g B n).1
                  (charCurveXHat lam mu y p.1 p.2 s)
                  (charCurveXiHat lam mu y p.1 p.2 s) z))) y) := by
    intro n p hp y hy
    rw [picardIter_succ_fst, picardIter_succ_fst]
    rw [add_sub_add_left_eq_sub]
    have hi1 := integral_F_integrable hlam_lip hmu_lip hlam_pos hmu_pos ha_cont hB_cont
      (hcont_all (n + 1)).1 (hcont_all (n + 1)).2 hp hy
    have hi0 := integral_F_integrable hlam_lip hmu_lip hlam_pos hmu_pos ha_cont hB_cont
      (hcont_all n).1 (hcont_all n).2 hp hy
    rw [← intervalIntegral.integral_sub hi1 hi0]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsf_nn := charTimef_nonneg hlam_cont hlam_pos hmu_cont hmu_pos hy hp
    rw [uIcc_of_le hsf_nn] at hs
    have hpair := charHat_pair_mem_triDomain hlam_cont hlam_pos hmu_cont hmu_pos hy hp hs
    have hF1_sl : ContinuousOn ((picardIter lam mu a d e f g B (n + 1)).1
        (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)) unitIcc :=
      (hcont_all (n + 1)).1.comp (continuousOn_const.prodMk continuousOn_id)
        fun z hz ↦ ⟨hpair, hz⟩
    have hF0_sl : ContinuousOn ((picardIter lam mu a d e f g B n).1
        (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)) unitIcc :=
      (hcont_all n).1.comp (continuousOn_const.prodMk continuousOn_id)
        fun z hz ↦ ⟨hpair, hz⟩
    have hsub_eval :
        evalUnitIcc (B (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)
          (toContinuousUnitIcc ((picardIter lam mu a d e f g B (n + 1)).1
            (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)))) y -
        evalUnitIcc (B (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)
          (toContinuousUnitIcc ((picardIter lam mu a d e f g B n).1
            (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)))) y =
        evalUnitIcc (B (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)
          (toContinuousUnitIcc fun z ↦
            (picardIter lam mu a d e f g B (n + 1)).1
              (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) z -
            (picardIter lam mu a d e f g B n).1
              (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) z)) y := by
      rw [← evalUnitIcc_sub, ← map_sub, ← toContinuousUnitIcc_sub hF1_sl hF0_sl]
    rw [← hsub_eval]
    ring
  have hΔG_eq : ∀ n : ℕ, ∀ p ∈ triDomain,
      (picardIter lam mu a d e f g B (n + 2)).2 p.1 p.2 -
        (picardIter lam mu a d e f g B (n + 1)).2 p.1 p.2 =
      (∫ y in (0 : ℝ)..1, g (charStartChi0 mu p.1 p.2) y *
        ((picardIter lam mu a d e f g B (n + 2)).1 (charStartChi0 mu p.1 p.2) 0 y -
          (picardIter lam mu a d e f g B (n + 1)).1 (charStartChi0 mu p.1 p.2) 0 y)) +
      ∫ s in (0 : ℝ)..charTimeF mu p.1 p.2,
        (d (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) *
          ((picardIter lam mu a d e f g B (n + 1)).2
              (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) -
            (picardIter lam mu a d e f g B n).2
              (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s)) +
        ∫ y in (0 : ℝ)..1,
          e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
            ((picardIter lam mu a d e f g B (n + 1)).1
                (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y -
              (picardIter lam mu a d e f g B n).1
                (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y)) := by
    intro n p hp
    have hb1 := integral_gF_unitIcc_integrable hmu_cont hmu_pos hg_cont (hcont_all (n + 2)).1 hp
    have hb0 := integral_gF_unitIcc_integrable hmu_cont hmu_pos hg_cont (hcont_all (n + 1)).1 hp
    have hg1 := integral_G_integrable hmu_cont hmu_pos hd_cont he_cont
      (hcont_all (n + 1)).1 (hcont_all (n + 1)).2 hp
    have hg0 := integral_G_integrable hmu_cont hmu_pos hd_cont he_cont
      (hcont_all n).1 (hcont_all n).2 hp
    rw [picardIter_succ_snd, picardIter_succ_snd, add_sub_add_comm,
      ← intervalIntegral.integral_sub hb1 hb0, ← intervalIntegral.integral_sub hg1 hg0]
    congr 1
    · refine intervalIntegral.integral_congr fun y _ ↦ ?_; ring
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (charTimeF_nonneg hmu_cont hmu_pos hp)] at hs
      have hpair := charCurve_pair_mem_triDomain hmu_cont hmu_pos hp hs
      have hi1 := integral_eF_unitIcc_integrable he_cont (hcont_all (n + 1)).1 hpair
      have hi0 := integral_eF_unitIcc_integrable he_cont (hcont_all n).1 hpair
      have hsub_e := intervalIntegral.integral_sub hi1 hi0
      have hcongr_e :
          (∫ y in (0 : ℝ)..1,
            (e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
              (picardIter lam mu a d e f g B (n + 1)).1
                (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y -
            e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
              (picardIter lam mu a d e f g B n).1
                (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y)) =
          ∫ y in (0 : ℝ)..1,
            e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
              ((picardIter lam mu a d e f g B (n + 1)).1
                  (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y -
                (picardIter lam mu a d e f g B n).1
                  (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y) :=
        intervalIntegral.integral_congr fun y _ ↦ by ring
      rw [← hcongr_e, hsub_e]
      ring
  intro n
  induction n with
  | zero =>
    have hF0 : ∀ p ∈ triDomain, ∀ y ∈ unitIcc,
        |(picardIter lam mu a d e f g B 1).1 p.1 p.2 y -
          (picardIter lam mu a d e f g B 0).1 p.1 p.2 y| ≤ M * (K * p.1) ^ 0 / Nat.factorial 0 := by
      intro p hp y hy
      rw [picardIter_succ_fst, picardIter_zero_fst, picardIter_zero_snd]
      have hint0 : (∫ s in (0 : ℝ)..charTimef lam mu y p.1 p.2,
          (a (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) y * 0 +
            evalUnitIcc (B (charCurveXHat lam mu y p.1 p.2 s)
              (charCurveXiHat lam mu y p.1 p.2 s) (toContinuousUnitIcc (fun _ ↦ 0))) y)) = 0 := by
        simp only [mul_zero, zero_add, toContinuousUnitIcc_zero, map_zero, evalUnitIcc_apply,
          ContinuousMap.zero_apply, intervalIntegral.integral_zero]
      rw [hint0, add_zero, sub_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one]
      have hx0 := charStartXHat0_mem_unitIcc hlam_cont hlam_pos hmu_cont hmu_pos hy hp
      calc |f (charStartXHat0 lam mu y p.1 p.2) y|
          ≤ M_f := hf_bd (charStartXHat0 lam mu y p.1 p.2, y) ⟨hx0, hy⟩
        _ ≤ (M_g + 1) * M_f := by nlinarith
    refine ⟨hF0, fun p hp ↦ ?_⟩
    rw [picardIter_succ_snd, picardIter_zero_fst, picardIter_zero_snd]
    have hint0 : (∫ s in (0 : ℝ)..charTimeF mu p.1 p.2,
        (d (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) * 0 +
          ∫ y in (0 : ℝ)..1,
            e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y * 0)) = 0 := by
      simp only [mul_zero, intervalIntegral.integral_zero, add_zero]
    rw [hint0, add_zero, sub_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    have hpt : ∀ y ∈ uIoc (0 : ℝ) 1,
        ‖g (charStartChi0 mu p.1 p.2) y *
          (picardIter lam mu a d e f g B 1).1 (charStartChi0 mu p.1 p.2) 0 y‖ ≤ M_g * M_f := by
      intro y hy
      rw [uIoc_of_le zero_le_one] at hy
      have hy1 : y ∈ unitIcc := ⟨hy.1.le, hy.2⟩
      have hχ0 := charStartChi0_mem_unitIcc hmu_cont hmu_pos hp
      have hg_eval := hg_bd (charStartChi0 mu p.1 p.2, y) ⟨hχ0, hy1⟩
      have hF1_mf : |(picardIter lam mu a d e f g B 1).1 (charStartChi0 mu p.1 p.2) 0 y| ≤ M_f := by
        rw [picardIter_succ_fst, picardIter_zero_fst, picardIter_zero_snd]
        have hint_z : (∫ s in (0 : ℝ)..charTimef lam mu y (charStartChi0 mu p.1 p.2) 0,
            (a (charCurveXHat lam mu y (charStartChi0 mu p.1 p.2) 0 s)
                (charCurveXiHat lam mu y (charStartChi0 mu p.1 p.2) 0 s) y * 0 +
              evalUnitIcc (B (charCurveXHat lam mu y (charStartChi0 mu p.1 p.2) 0 s)
                (charCurveXiHat lam mu y (charStartChi0 mu p.1 p.2) 0 s)
                (toContinuousUnitIcc (fun _ ↦ 0))) y)) = 0 := by
          simp only [mul_zero, zero_add, toContinuousUnitIcc_zero, map_zero, evalUnitIcc_apply,
            ContinuousMap.zero_apply, intervalIntegral.integral_zero]
        rw [hint_z, add_zero]
        exact hf_bd (charStartXHat0 lam mu y (charStartChi0 mu p.1 p.2) 0, y)
          ⟨charStartXHat0_mem_unitIcc hlam_cont hlam_pos hmu_cont hmu_pos hy1
            (left_edge_mem_triDomain hχ0), hy1⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hg_eval hF1_mf (abs_nonneg _) hM_g
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hnorm
    exact hnorm.trans (by nlinarith)
  | succ n ih =>
    obtain ⟨ihF, ihG⟩ := ih
    have hF_sharp : ∀ p ∈ triDomain, ∀ y ∈ unitIcc,
        |(picardIter lam mu a d e f g B (n + 2)).1 p.1 p.2 y -
          (picardIter lam mu a d e f g B (n + 1)).1 p.1 p.2 y| ≤
          M_mu * (M_a + M_B) * (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1))) := by
      intro p hp y hy
      rw [hΔF_eq n p hp y hy]
      have hsf_nn := charTimef_nonneg hlam_cont hlam_pos hmu_cont hmu_pos hy hp
      have hpt : ∀ s ∈ Set.Icc 0 (charTimef lam mu y p.1 p.2),
          ‖a (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) y *
              ((picardIter lam mu a d e f g B (n + 1)).2
                  (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) -
                (picardIter lam mu a d e f g B n).2
                  (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)) +
            evalUnitIcc
              (B (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)
                (toContinuousUnitIcc (fun z ↦
                  (picardIter lam mu a d e f g B (n + 1)).1
                      (charCurveXHat lam mu y p.1 p.2 s)
                      (charCurveXiHat lam mu y p.1 p.2 s) z -
                    (picardIter lam mu a d e f g B n).1
                      (charCurveXHat lam mu y p.1 p.2 s)
                      (charCurveXiHat lam mu y p.1 p.2 s) z))) y‖ ≤
          (M_a + M_B) * (M * (K ^ n / n.factorial)) * charCurveXHat lam mu y p.1 p.2 s ^ n := by
        intro s hs
        have hpair := charHat_pair_mem_triDomain hlam_cont hlam_pos hmu_cont hmu_pos hy hp hs
        set x' := charCurveXHat lam mu y p.1 p.2 s
        set ξ' := charCurveXiHat lam mu y p.1 p.2 s
        have hx'_nn : 0 ≤ x' := hpair.1.trans hpair.2.1
        have h1 : |a x' ξ' y * ((picardIter lam mu a d e f g B (n + 1)).2 x' ξ' -
            (picardIter lam mu a d e f g B n).2 x' ξ')| ≤
            M_a * (M * (K * x') ^ n / n.factorial) := by
          rw [abs_mul]
          exact mul_le_mul (ha_bd ((x', ξ'), y) ⟨hpair, hy⟩) (ihG (x', ξ') hpair)
            (abs_nonneg _) hM_a
        have hΔ_slice : ‖toContinuousUnitIcc (fun z ↦
            (picardIter lam mu a d e f g B (n + 1)).1 x' ξ' z -
              (picardIter lam mu a d e f g B n).1 x' ξ' z)‖ ≤
            M * (K * x') ^ n / n.factorial :=
          norm_toContinuousUnitIcc_le (by positivity) fun z hz ↦ ihF (x', ξ') hpair z hz
        have h2 : |evalUnitIcc (B x' ξ' (toContinuousUnitIcc (fun z ↦
            (picardIter lam mu a d e f g B (n + 1)).1 x' ξ' z -
              (picardIter lam mu a d e f g B n).1 x' ξ' z))) y| ≤
            M_B * (M * (K * x') ^ n / n.factorial) := by
          refine (abs_evalUnitIcc_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
          exact mul_le_mul (hB_bd (x', ξ') hpair) hΔ_slice (norm_nonneg _) hM_B
        rw [Real.norm_eq_abs]
        calc |a x' ξ' y * ((picardIter lam mu a d e f g B (n + 1)).2 x' ξ' -
                (picardIter lam mu a d e f g B n).2 x' ξ') +
              evalUnitIcc (B x' ξ' (toContinuousUnitIcc (fun z ↦
                (picardIter lam mu a d e f g B (n + 1)).1 x' ξ' z -
                  (picardIter lam mu a d e f g B n).1 x' ξ' z))) y|
            ≤ _ + _ := abs_add_le _ _
          _ ≤ M_a * (M * (K * x') ^ n / n.factorial) +
              M_B * (M * (K * x') ^ n / n.factorial) := add_le_add h1 h2
          _ = (M_a + M_B) * (M * (K ^ n / n.factorial)) * x' ^ n := by
              rw [mul_pow]; ring
      have hint_lhs : IntervalIntegrable (fun s ↦
          ‖a (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) y *
              ((picardIter lam mu a d e f g B (n + 1)).2
                  (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s) -
                (picardIter lam mu a d e f g B n).2
                  (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)) +
            evalUnitIcc
              (B (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)
                (toContinuousUnitIcc (fun z ↦
                  (picardIter lam mu a d e f g B (n + 1)).1
                      (charCurveXHat lam mu y p.1 p.2 s)
                      (charCurveXiHat lam mu y p.1 p.2 s) z -
                    (picardIter lam mu a d e f g B n).1
                      (charCurveXHat lam mu y p.1 p.2 s)
                      (charCurveXiHat lam mu y p.1 p.2 s) z))) y‖)
          volume 0 (charTimef lam mu y p.1 p.2) := by
        have hi1 := integral_F_integrable hlam_lip hmu_lip hlam_pos hmu_pos ha_cont hB_cont
          (hcont_all (n + 1)).1 (hcont_all (n + 1)).2 hp hy
        have hi0 := integral_F_integrable hlam_lip hmu_lip hlam_pos hmu_pos ha_cont hB_cont
          (hcont_all n).1 (hcont_all n).2 hp hy
        refine IntervalIntegrable.congr (fun s hs ↦ ?_) (hi1.sub hi0).norm
        rw [uIoc_of_le hsf_nn] at hs
        have hpair := charHat_pair_mem_triDomain hlam_cont hlam_pos hmu_cont hmu_pos hy hp
          ⟨hs.1.le, hs.2⟩
        have hF1_sl : ContinuousOn ((picardIter lam mu a d e f g B (n + 1)).1
            (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)) unitIcc :=
          (hcont_all (n + 1)).1.comp (continuousOn_const.prodMk continuousOn_id)
            fun z hz ↦ ⟨hpair, hz⟩
        have hF0_sl : ContinuousOn ((picardIter lam mu a d e f g B n).1
            (charCurveXHat lam mu y p.1 p.2 s) (charCurveXiHat lam mu y p.1 p.2 s)) unitIcc :=
          (hcont_all n).1.comp (continuousOn_const.prodMk continuousOn_id)
            fun z hz ↦ ⟨hpair, hz⟩
        rw [add_sub_add_comm, ← evalUnitIcc_sub, ← map_sub, ← toContinuousUnitIcc_sub hF1_sl hF0_sl]
        ring_nf
      have hint_rhs : IntervalIntegrable (fun s ↦
          (M_a + M_B) * (M * (K ^ n / n.factorial)) * charCurveXHat lam mu y p.1 p.2 s ^ n)
          volume 0 (charTimef lam mu y p.1 p.2) := by
        have hxc : ContinuousOn (fun s ↦ charCurveXHat lam mu y p.1 p.2 s)
            (uIcc 0 (charTimef lam mu y p.1 p.2)) :=
          (continuousOn_charCurveXHat hlam_lip hmu_lip hlam_pos hmu_pos).comp
            ((continuousOn_const (c := (y, p))).prodMk continuousOn_id)
            fun s _ ↦ ⟨⟨hy, hp⟩, trivial⟩
        exact (continuousOn_const.mul (hxc.pow n)).intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on hsf_nn hint_lhs hint_rhs hpt
      rw [intervalIntegral.integral_const_mul] at hmono
      have hpow := integral_charCurveXHat_pow_le hlam_cont hlam_pos hmu_cont hmu_pos hM_mu hy hp n
      calc |∫ s in (0 : ℝ)..charTimef lam mu y p.1 p.2, _|
          ≤ ((M_a + M_B) * (M * (K ^ n / n.factorial))) *
              ∫ s in (0 : ℝ)..charTimef lam mu y p.1 p.2, charCurveXHat lam mu y p.1 p.2 s ^ n := by
            simpa only [Real.norm_eq_abs] using
              (intervalIntegral.norm_integral_le_integral_norm hsf_nn).trans hmono
        _ ≤ ((M_a + M_B) * (M * (K ^ n / n.factorial))) *
            (M_mu * (p.1 ^ (n + 1) / (n + 1))) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = M_mu * (M_a + M_B) * (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1))) := by
            ring
    have hF_succ : ∀ p ∈ triDomain, ∀ y ∈ unitIcc,
        |(picardIter lam mu a d e f g B (n + 2)).1 p.1 p.2 y -
          (picardIter lam mu a d e f g B (n + 1)).1 p.1 p.2 y| ≤
          M * (K * p.1) ^ (n + 1) / (n + 1).factorial := by
      intro p hp y hy
      have hsharp := hF_sharp p hp y hy
      have hK_ge : M_mu * (M_a + M_B) ≤ K := by
        dsimp [K]
        nlinarith [hM_mu_nn, hM_g, hM_a, hM_B, hM_d, hM_e]
      have hx_nn : 0 ≤ p.1 := hp.1.trans hp.2.1
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      calc |(picardIter lam mu a d e f g B (n + 2)).1 p.1 p.2 y -
            (picardIter lam mu a d e f g B (n + 1)).1 p.1 p.2 y|
          ≤ M_mu * (M_a + M_B) * (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1))) :=
            hsharp
        _ ≤ K * (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1))) :=
            mul_le_mul_of_nonneg_right hK_ge (by positivity)
        _ = M * (K * p.1) ^ (n + 1) / (n + 1).factorial := by
            have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            rw [hfac, mul_pow, pow_succ' K n, pow_succ' p.1 n, Nat.cast_add, Nat.cast_one]
            field_simp [hfn, hn1]
    refine ⟨hF_succ, fun p hp ↦ ?_⟩
    rw [hΔG_eq n p hp]
    have hχ0_mem := charStartChi0_mem_unitIcc hmu_cont hmu_pos hp
    have hχ0_le := charStartChi0_le hmu_cont hmu_pos hp
    have hbd_pt : ∀ y ∈ uIoc (0 : ℝ) 1,
        ‖g (charStartChi0 mu p.1 p.2) y *
          ((picardIter lam mu a d e f g B (n + 2)).1 (charStartChi0 mu p.1 p.2) 0 y -
            (picardIter lam mu a d e f g B (n + 1)).1 (charStartChi0 mu p.1 p.2) 0 y)‖ ≤
          M_g * M_mu * (M_a + M_B) * (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1))) := by
      intro y hy
      rw [uIoc_of_le zero_le_one] at hy
      have hy1 : y ∈ unitIcc := ⟨hy.1.le, hy.2⟩
      have hFs := hF_sharp (charStartChi0 mu p.1 p.2, 0) (left_edge_mem_triDomain hχ0_mem) y hy1
      have hpow_le : charStartChi0 mu p.1 p.2 ^ (n + 1) ≤ p.1 ^ (n + 1) :=
        pow_le_pow_left₀ hχ0_mem.1 hχ0_le (n + 1)
      have hFs' : |(picardIter lam mu a d e f g B (n + 2)).1 (charStartChi0 mu p.1 p.2) 0 y -
            (picardIter lam mu a d e f g B (n + 1)).1 (charStartChi0 mu p.1 p.2) 0 y| ≤
          M_mu * (M_a + M_B) * (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1))) := by
        refine hFs.trans ?_
        gcongr
      rw [Real.norm_eq_abs, abs_mul]
      calc |g (charStartChi0 mu p.1 p.2) y| * _
          ≤ M_g * (M_mu * (M_a + M_B) * (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1)))) :=
            mul_le_mul (hg_bd (charStartChi0 mu p.1 p.2, y) ⟨hχ0_mem, hy1⟩) hFs'
              (abs_nonneg _) hM_g
        _ = M_g * M_mu * (M_a + M_B) * (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1))) :=
            by ring
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hbd_int
    have hsF_nn := charTimeF_nonneg hmu_cont hmu_pos hp
    have hG_pt : ∀ s ∈ Set.Icc 0 (charTimeF mu p.1 p.2),
        ‖d (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) *
            ((picardIter lam mu a d e f g B (n + 1)).2
                (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) -
              (picardIter lam mu a d e f g B n).2
                (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s)) +
          ∫ y in (0 : ℝ)..1,
            e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
              ((picardIter lam mu a d e f g B (n + 1)).1
                  (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y -
                (picardIter lam mu a d e f g B n).1
                  (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y)‖ ≤
        (M_d + M_e) * (M * (K ^ n / n.factorial)) * charCurveChi mu p.1 p.2 s ^ n := by
      intro s hs
      have hpair := charCurve_pair_mem_triDomain hmu_cont hmu_pos hp hs
      set χs := charCurveChi mu p.1 p.2 s
      set ζs := charCurveZeta mu p.1 p.2 s
      have h1 : |d χs ζs * ((picardIter lam mu a d e f g B (n + 1)).2 χs ζs -
          (picardIter lam mu a d e f g B n).2 χs ζs)| ≤
          M_d * (M * (K * χs) ^ n / n.factorial) := by
        rw [abs_mul]
        exact mul_le_mul (hd_bd (χs, ζs) hpair) (ihG (χs, ζs) hpair) (abs_nonneg _) hM_d
      have h2_pt : ∀ y ∈ uIoc (0 : ℝ) 1,
          ‖e χs ζs y * ((picardIter lam mu a d e f g B (n + 1)).1 χs ζs y -
            (picardIter lam mu a d e f g B n).1 χs ζs y)‖ ≤
            M_e * (M * (K * χs) ^ n / n.factorial) := by
        intro y hy
        rw [uIoc_of_le zero_le_one] at hy
        have hy1 : y ∈ unitIcc := ⟨hy.1.le, hy.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (he_bd ((χs, ζs), y) ⟨hpair, hy1⟩) (ihF (χs, ζs) hpair y hy1)
          (abs_nonneg _) hM_e
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h2_pt
      rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h2
      rw [Real.norm_eq_abs]
      calc |d χs ζs * _ + ∫ y in (0 : ℝ)..1, _|
          ≤ |d χs ζs * _| + |∫ y in (0 : ℝ)..1, _| := abs_add_le _ _
        _ ≤ M_d * (M * (K * χs) ^ n / n.factorial) +
            M_e * (M * (K * χs) ^ n / n.factorial) := add_le_add h1 h2
        _ = (M_d + M_e) * (M * (K ^ n / n.factorial)) * χs ^ n := by rw [mul_pow]; ring
    have hg1 := integral_G_integrable hmu_cont hmu_pos hd_cont he_cont
      (hcont_all (n + 1)).1 (hcont_all (n + 1)).2 hp
    have hg0 := integral_G_integrable hmu_cont hmu_pos hd_cont he_cont
      (hcont_all n).1 (hcont_all n).2 hp
    have hint_G_lhs : IntervalIntegrable (fun s ↦
        ‖d (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) *
            ((picardIter lam mu a d e f g B (n + 1)).2
                (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) -
              (picardIter lam mu a d e f g B n).2
                (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s)) +
          ∫ y in (0 : ℝ)..1,
            e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
              ((picardIter lam mu a d e f g B (n + 1)).1
                  (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y -
                (picardIter lam mu a d e f g B n).1
                  (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y)‖)
        volume 0 (charTimeF mu p.1 p.2) := by
      refine IntervalIntegrable.congr (fun s hs ↦ ?_) (hg1.sub hg0).norm
      rw [uIoc_of_le hsF_nn] at hs
      have hpair := charCurve_pair_mem_triDomain hmu_cont hmu_pos hp ⟨hs.1.le, hs.2⟩
      have hi1 := integral_eF_unitIcc_integrable he_cont (hcont_all (n + 1)).1 hpair
      have hi0 := integral_eF_unitIcc_integrable he_cont (hcont_all n).1 hpair
      dsimp only at hi1 hi0
      rw [add_sub_add_comm, ← intervalIntegral.integral_sub hi1 hi0]
      congr 1
      have hcongr_e :
          (∫ y in (0 : ℝ)..1,
            (e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
              (picardIter lam mu a d e f g B (n + 1)).1
                (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y -
            e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
              (picardIter lam mu a d e f g B n).1
                (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y)) =
          ∫ y in (0 : ℝ)..1,
            e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
              ((picardIter lam mu a d e f g B (n + 1)).1
                  (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y -
                (picardIter lam mu a d e f g B n).1
                  (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y) :=
        intervalIntegral.integral_congr fun y _ ↦ by ring
      rw [← hcongr_e]
      ring
    have hint_G_rhs : IntervalIntegrable (fun s ↦
        (M_d + M_e) * (M * (K ^ n / n.factorial)) * charCurveChi mu p.1 p.2 s ^ n)
        volume 0 (charTimeF mu p.1 p.2) := by
      have hxc : ContinuousOn (fun s ↦ charCurveChi mu p.1 p.2 s)
          (uIcc 0 (charTimeF mu p.1 p.2)) :=
        (continuousOn_charCurveChi hmu_cont hmu_pos).comp
          ((continuousOn_const (c := p)).prodMk continuousOn_id) fun s _ ↦ ⟨hp, trivial⟩
      exact (continuousOn_const.mul (hxc.pow n)).intervalIntegrable
    have hmono_G := intervalIntegral.integral_mono_on hsF_nn hint_G_lhs hint_G_rhs hG_pt
    rw [intervalIntegral.integral_const_mul] at hmono_G
    have hpow_G := integral_charCurveChi_pow_le hmu_cont hmu_pos hM_mu hp n
    have hG_int :
        |∫ s in (0 : ℝ)..charTimeF mu p.1 p.2,
          (d (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) *
              ((picardIter lam mu a d e f g B (n + 1)).2
                  (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) -
                (picardIter lam mu a d e f g B n).2
                  (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s)) +
            ∫ y in (0 : ℝ)..1,
              e (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y *
                ((picardIter lam mu a d e f g B (n + 1)).1
                    (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y -
                  (picardIter lam mu a d e f g B n).1
                    (charCurveChi mu p.1 p.2 s) (charCurveZeta mu p.1 p.2 s) y))| ≤
          M_mu * (M_d + M_e) * (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1))) := by
      calc |∫ s in (0 : ℝ)..charTimeF mu p.1 p.2, _|
          ≤ ((M_d + M_e) * (M * (K ^ n / n.factorial))) *
              ∫ s in (0 : ℝ)..charTimeF mu p.1 p.2, charCurveChi mu p.1 p.2 s ^ n := by
            simpa only [Real.norm_eq_abs] using
              (intervalIntegral.norm_integral_le_integral_norm hsF_nn).trans hmono_G
        _ ≤ ((M_d + M_e) * (M * (K ^ n / n.factorial))) *
            (M_mu * (p.1 ^ (n + 1) / (n + 1))) :=
            mul_le_mul_of_nonneg_left hpow_G (by positivity)
        _ = M_mu * (M_d + M_e) * (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1))) := by
            ring
    have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hK_ge : M_g * M_mu * (M_a + M_B) + M_mu * (M_d + M_e) ≤ K := by
      dsimp [K]; nlinarith [hM_mu_nn, hM_g, hM_a, hM_B, hM_d, hM_e]
    have hx_nn : 0 ≤ p.1 := hp.1.trans hp.2.1
    calc |(∫ y in (0 : ℝ)..1, _) + ∫ s in (0 : ℝ)..charTimeF mu p.1 p.2, _|
        ≤ |∫ y in (0 : ℝ)..1, _| + |∫ s in (0 : ℝ)..charTimeF mu p.1 p.2, _| :=
          abs_add_le _ _
      _ ≤ M_g * M_mu * (M_a + M_B) * (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1))) +
          M_mu * (M_d + M_e) * (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1))) :=
          add_le_add hbd_int hG_int
      _ = (M_g * M_mu * (M_a + M_B) + M_mu * (M_d + M_e)) *
          (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1))) := by ring
      _ ≤ K * (M * (K ^ n / n.factorial) * (p.1 ^ (n + 1) / (n + 1))) :=
          mul_le_mul_of_nonneg_right hK_ge (by positivity)
      _ = M * (K * p.1) ^ (n + 1) / (n + 1).factorial := by
          have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          rw [hfac, mul_pow, pow_succ' K n, pow_succ' p.1 n, Nat.cast_add, Nat.cast_one]
          field_simp [hfn, hn1]

end Papers.arxiv_2307_13195
