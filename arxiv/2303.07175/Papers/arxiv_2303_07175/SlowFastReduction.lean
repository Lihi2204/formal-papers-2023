/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Mielke, "Non-equilibrium steady
   states as saddle points and EDP-convergence for slow-fast gradient systems",
   arXiv:2303.07175, https://arxiv.org/abs/2303.07175, DOI: https://doi.org/10.1063/5.0149910.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07175.Basic
public import Papers.arxiv_2303_07175.ConstrainedSaddle
public import Papers.arxiv_2303_07175.BERStructure
public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Slow-Fast Gradient-System Reduction and EDP-Convergence Equivalence

Formalizes Section 1.1–1.2 (gradient-flow equivalence `eq:I.GFE`, Energy-Dissipation Principle
`eq:I.EDI`, BER Legendre–Fenchel inversion, and dual-to-primal EDI recovery `eq:Case1.EDI.Lred` ->
`eq:Case1.EDI.Lred2`) and Section 3 (Case 1 product slow-fast reduction `su:Case1Product`,
`th:Lred.Case1.Dual`; Case 2 factored slow-fast reduction `su:Case2Product`, `eq:Scaling.calReps.c`,
`eq:Case2.scrLeff`, effective BER structure, and flux derivative) from
`NESS_saddle20231005.ltx`.

Applications and bridges (§4.1 quadratic Schur complement and §4.2 binary-to-ternary bridge in
`Papers.arxiv_2303_07175.SlowFastApplications`; §§5.1–5.3 membrane and RDS bridges in
`Papers.arxiv_2303_07175.MembraneApplications`).

## Main declarations

* `gradFlow_iff_dual`, `gradFlow_curve_edp_equiv`, `gradFlow_curve_edp_equiv_of_hasFDerivAt`,
  `bFun_biconjugate_eq_dissipRate`, `edi_of_dual_edi_red`.
* `case1PrimalR`, `isDissipPotential_case1PrimalR`, `dissipConj_case1PrimalR`,
  `isNESSEqn_case1_iff`, `bFunRed_case1_eq`, `case1_hasBERStructure_of_nullSaddle`,
  `case1_hasBERStructure`.
* `case2FactoredSubspace`, `mem_case2FactoredSubspace_iff`, `case2DualRStar`,
  `case2DualRStar_eq_ite`, `case2PrimalR`, `dissipConj_case2PrimalR_eq`,
  `case2_gradFlow_splitting`, `case2_bFunEff_eq`, `case2_hasBERStructure`,
  `case2_effGradFlow_flux_hasFDerivAt`.

## Formalization Notes

None in §§1.1–1.2, 3.1–3.2 (see `Papers.arxiv_2303_07175.SlowFastApplications` and
`README.md#formalization-notes` for §4.1 and §5.3).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2303_07175

/-! ### Gradient-Flow Equivalences and Energy-Dissipation Principle (§1.1–1.2) -/

section EDPPrinciple

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise gradient-flow equivalence `\eqref{eq:I.GFE}`:
`-DE(u) ∈ ∂_v R(u, v) ↔ v ∈ ∂_ξ R^*(u, -DE(u)) ↔ R(u, v) + R^*(u, -DE(u)) = ⟨-DE(u), v⟩
↔ R(u, v) + R^*(u, -DE(u)) ≤ ⟨-DE(u), v⟩`. -/
theorem gradFlow_iff_dual {R : X → X → EReal} (hR : IsDissipPotential R)
    (DE : X → StrongDual ℝ X) (u v : X) :
    (-DE u ∈ TauCeti.subdifferential TauCeti.strongDualPairing (R u) v ↔
        v ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip (dissipConj R u) (-DE u)) ∧
      (-DE u ∈ TauCeti.subdifferential TauCeti.strongDualPairing (R u) v ↔
        dissipRate R u v (-DE u) = (((-DE u) v : ℝ) : EReal)) ∧
      (-DE u ∈ TauCeti.subdifferential TauCeti.strongDualPairing (R u) v ↔
        dissipRate R u v (-DE u) ≤ (((-DE u) v : ℝ) : EReal)) := by
  have heq := dissipRate_eq_pairing_iff_mem_subdifferential R u v (-DE u)
  refine ⟨(mem_subdifferential_dissipConj_iff hR u v (-DE u)).symm, heq.symm, ?_⟩
  rw [← heq]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (fenchelYoung_dissipRate hR u v (-DE u))⟩

private lemma dissipRate_toReal_ge_neg_pairing {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {u v : X} (hR_top : R u v ≠ ⊤)
    (hRs_top : dissipConj R u (-DE u) ≠ ⊤) :
    0 ≤ (dissipRate R u v (-DE u)).toReal + DE u v ∧
      ((dissipRate R u v (-DE u)).toReal + DE u v = 0 ↔
        -DE u ∈ TauCeti.subdifferential TauCeti.strongDualPairing (R u) v) := by
  have hfy := fenchelYoung_dissipRate hR u v (-DE u)
  have htop : dissipRate R u v (-DE u) ≠ ⊤ := by
    rw [dissipRate_apply]; exact EReal.add_ne_top hR_top hRs_top
  have hbot : dissipRate R u v (-DE u) ≠ ⊥ := by
    rw [dissipRate_apply]
    exact EReal.add_ne_bot_iff.mpr ⟨hR.ne_bot u v, dissipConj_ne_bot hR u (-DE u)⟩
  have hcoe : ((dissipRate R u v (-DE u)).toReal : EReal) = dissipRate R u v (-DE u) :=
    EReal.coe_toReal htop hbot
  have hge : (-DE u) v ≤ (dissipRate R u v (-DE u)).toReal :=
    EReal.coe_le_coe_iff.mp (hcoe ▸ hfy)
  have hneg_ge : 0 ≤ (dissipRate R u v (-DE u)).toReal + DE u v := by
    rw [neg_apply] at hge; linarith
  refine ⟨hneg_ge, ?_⟩
  rw [← dissipRate_eq_pairing_iff_mem_subdifferential]
  constructor
  · intro hsum
    have hto : (dissipRate R u v (-DE u)).toReal = (-DE u) v := by rw [neg_apply]; linarith
    rw [← hcoe, hto]
  · intro heq
    have hto : (dissipRate R u v (-DE u)).toReal = (-DE u) v := by
      have := congrArg EReal.toReal heq
      simpa [EReal.toReal_coe] using this
    rw [neg_apply] at hto; linarith

/-- **Energy-Dissipation Principle (`\eqref{eq:I.EDI}`)** on `[0, T]`:
if `E ∘ u` is continuous on `[0, T]` with derivative `⟨DE(u(t)), u'(t)⟩` on `(0, T)` and finite
integrable dissipation rate, then the EDI `E(u(T)) + ∫_0^T D(u, u', -DE(u)) dt ≤ E(u(0))`
holds iff `(I)` and `(II)` hold a.e. on `(0, T]`, in which case exact equality holds in EDI. -/
theorem gradFlow_curve_edp_equiv {R : X → X → EReal} (hR : IsDissipPotential R)
    {E : X → ℝ} {DE : X → StrongDual ℝ X} {u u' : ℝ → X} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn (fun t ↦ E (u t)) (Icc 0 T))
    (hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ E (u s)) (DE (u t) (u' t)) t)
    (hE'_int : IntervalIntegrable (fun t ↦ DE (u t) (u' t)) volume 0 T)
    (hfin_ae : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      R (u t) (u' t) ≠ ⊤ ∧ dissipConj R (u t) (-DE (u t)) ≠ ⊤)
    (hD_int : IntervalIntegrable (fun t ↦ (dissipRate R (u t) (u' t) (-DE (u t))).toReal)
      volume 0 T) :
    (E (u 0) ≤ E (u T) + ∫ t in (0 : ℝ)..T, (dissipRate R (u t) (u' t) (-DE (u t))).toReal) ∧
      ((E (u T) + ∫ t in (0 : ℝ)..T, (dissipRate R (u t) (u' t) (-DE (u t))).toReal ≤ E (u 0)) ↔
        ∀ᵐ t ∂volume.restrict (Ioc 0 T),
          -DE (u t) ∈ TauCeti.subdifferential TauCeti.strongDualPairing (R (u t)) (u' t)) ∧
      ((E (u T) + ∫ t in (0 : ℝ)..T, (dissipRate R (u t) (u' t) (-DE (u t))).toReal ≤ E (u 0)) ↔
        ∀ᵐ t ∂volume.restrict (Ioc 0 T),
          u' t ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
            (dissipConj R (u t)) (-DE (u t))) := by
  have hftc : (∫ t in (0 : ℝ)..T, DE (u t) (u' t)) = E (u T) - E (u 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hu_cont hu_deriv hE'_int
  let gap : ℝ → ℝ := fun t ↦ (dissipRate R (u t) (u' t) (-DE (u t))).toReal + DE (u t) (u' t)
  have hgap_int : IntervalIntegrable gap volume 0 T := hD_int.add hE'_int
  have hgap_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] gap :=
    hfin_ae.mono fun t ⟨h1, h2⟩ ↦ (dissipRate_toReal_ge_neg_pairing hR h1 h2).1
  have hgap_nn_Icc : 0 ≤ᵐ[volume.restrict (Icc 0 T)] gap :=
    (MeasureTheory.ae_restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc).mp hgap_nn
  have hgap_eval : (∫ t in (0 : ℝ)..T, gap t) =
      E (u T) + (∫ t in (0 : ℝ)..T, (dissipRate R (u t) (u' t) (-DE (u t))).toReal) - E (u 0) := by
    rw [intervalIntegral.integral_add hD_int hE'_int, hftc]; ring
  have hgap_pos : 0 ≤ ∫ t in (0 : ℝ)..T, gap t :=
    intervalIntegral.integral_nonneg_of_ae_restrict hT hgap_nn_Icc
  have hle : E (u 0) ≤ E (u T) + ∫ t in (0 : ℝ)..T,
      (dissipRate R (u t) (u' t) (-DE (u t))).toReal := by linarith
  have hiff₁ : (E (u T) + ∫ t in (0 : ℝ)..T,
      (dissipRate R (u t) (u' t) (-DE (u t))).toReal ≤ E (u 0)) ↔
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        -DE (u t) ∈ TauCeti.subdifferential TauCeti.strongDualPairing (R (u t)) (u' t) := by
    have h0_iff : (E (u T) + ∫ t in (0 : ℝ)..T,
        (dissipRate R (u t) (u' t) (-DE (u t))).toReal ≤ E (u 0)) ↔
        (∫ t in (0 : ℝ)..T, gap t) = 0 :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [h0_iff, intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT hgap_nn hgap_int]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [h, hfin_ae] with t ht ⟨h1, h2⟩
      exact (dissipRate_toReal_ge_neg_pairing hR h1 h2).2.mp ht
    · filter_upwards [h, hfin_ae] with t ht ⟨h1, h2⟩
      exact (dissipRate_toReal_ge_neg_pairing hR h1 h2).2.mpr ht
  refine ⟨hle, hiff₁, hiff₁.trans (Filter.eventually_congr (.of_forall fun t ↦ ?_))⟩
  exact (gradFlow_iff_dual hR DE (u t) (u' t)).1

/-- Chain-rule specialization of `gradFlow_curve_edp_equiv` when `HasDerivAt u (u' t) t` and
`HasFDerivAt E (DE (u t)) (u t)`. -/
theorem gradFlow_curve_edp_equiv_of_hasFDerivAt {R : X → X → EReal} (hR : IsDissipPotential R)
    {E : X → ℝ} {DE : X → StrongDual ℝ X} {u u' : ℝ → X} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hE_cont : ContinuousOn E (u '' Icc 0 T))
    (hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt u (u' t) t)
    (hE_deriv : ∀ t ∈ Ioo 0 T, HasFDerivAt E (DE (u t)) (u t))
    (hE'_int : IntervalIntegrable (fun t ↦ DE (u t) (u' t)) volume 0 T)
    (hfin_ae : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      R (u t) (u' t) ≠ ⊤ ∧ dissipConj R (u t) (-DE (u t)) ≠ ⊤)
    (hD_int : IntervalIntegrable (fun t ↦ (dissipRate R (u t) (u' t) (-DE (u t))).toReal)
      volume 0 T) :
    (E (u T) + ∫ t in (0 : ℝ)..T, (dissipRate R (u t) (u' t) (-DE (u t))).toReal ≤ E (u 0)) ↔
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        u' t ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
          (dissipConj R (u t)) (-DE (u t)) :=
  (gradFlow_curve_edp_equiv hR hT (hE_cont.comp hu_cont (Set.mapsTo_image u (Icc 0 T)))
    (fun t ht ↦ (hE_deriv t ht).comp_hasDerivAt t (hu_deriv t ht)) hE'_int hfin_ae hD_int).2.2

/-- Exact Legendre–Fenchel inversion of any BER structure `(DE, R_eff)` on a locally convex space:
`⨆ Ξ, ⟨Ξ, V⟩ - K(U, Ξ) = R_eff(U, V) + R_eff^*(U, -DE(U))`. -/
theorem bFun_biconjugate_eq_dissipRate {K : X → StrongDual ℝ X → EReal} {DE : X → StrongDual ℝ X}
    {R_eff : X → X → EReal} (hBER : HasBERStructure K DE R_eff) (U V : X)
    (hfin : dissipConj R_eff U (-DE U) ≠ ⊤) :
    (⨆ Ξ : StrongDual ℝ X, ((Ξ V : ℝ) : EReal) - K U Ξ) = dissipRate R_eff U V (-DE U) := by
  obtain ⟨hR, hK⟩ := hasBERStructure_iff.mp hBER
  obtain ⟨r, hr⟩ : ∃ r : ℝ, dissipConj R_eff U (-DE U) = r :=
    ⟨_, (EReal.coe_toReal hfin (dissipConj_ne_bot hR U (-DE U))).symm⟩
  have hterm (Ξ : StrongDual ℝ X) :
      ((Ξ V : ℝ) : EReal) - K U Ξ =
        (((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) +
          (r : EReal) := by
    rw [hK U Ξ, bFun_apply, hr, LinearMap.flip_apply, TauCeti.strongDualPairing_apply]
    rcases eq_or_ne (dissipConj R_eff U Ξ) ⊤ with htop | htop
    · rw [htop, EReal.top_sub_coe, EReal.sub_top, EReal.bot_add]
    · lift dissipConj R_eff U Ξ to ℝ using ⟨htop, dissipConj_ne_bot hR U Ξ⟩ with s
      rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring
  have hsup : (⨆ Ξ : StrongDual ℝ X,
        (((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) +
          (r : EReal)) =
      (⨆ Ξ : StrongDual ℝ X,
        ((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) +
        (r : EReal) := by
    refine le_antisymm (iSup_le fun Ξ ↦ add_le_add (le_iSup (fun Ξ' : StrongDual ℝ X ↦
      ((TauCeti.strongDualPairing.flip Ξ' V : ℝ) : EReal) - dissipConj R_eff U Ξ') Ξ) le_rfl) ?_
    have h0_ne_bot : (⨆ Ξ : StrongDual ℝ X,
        ((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (by
        have h0 := le_iSup (fun Ξ : StrongDual ℝ X ↦
          ((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) 0
        simpa [dissipConj_zero hR U] using h0)
    generalize hm : (⨆ Ξ : StrongDual ℝ X,
        ((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) = m
      at h0_ne_bot ⊢
    induction m with
    | bot => exact absurd rfl h0_ne_bot
    | top =>
      rw [EReal.top_add_coe, top_le_iff]
      by_contra hlt
      have hne_top : (⨆ Ξ : StrongDual ℝ X,
          (((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) +
            (r : EReal)) ≠ ⊤ := hlt
      have hne_bot : (⨆ Ξ : StrongDual ℝ X,
          (((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) +
            (r : EReal)) ≠ ⊥ :=
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot r) (le_trans (by
          simp [dissipConj_zero hR U]) (le_iSup (fun Ξ : StrongDual ℝ X ↦
            (((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) +
              (r : EReal)) 0))
      lift (⨆ Ξ : StrongDual ℝ X,
          (((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) +
            (r : EReal)) to ℝ using ⟨hne_top, hne_bot⟩ with M hM
      have hle_M : ⊤ ≤ ((M - r : ℝ) : EReal) := by
        rw [← hm]; refine iSup_le fun Ξ ↦ ?_
        have hΞ := hM ▸ le_iSup (fun Ξ' : StrongDual ℝ X ↦
          (((TauCeti.strongDualPairing.flip Ξ' V : ℝ) : EReal) - dissipConj R_eff U Ξ') +
            (r : EReal)) Ξ
        rcases eq_or_ne (dissipConj R_eff U Ξ) ⊤ with htop | htop
        · rw [htop, EReal.sub_top]; exact bot_le
        · lift dissipConj R_eff U Ξ to ℝ using ⟨htop, dissipConj_ne_bot hR U Ξ⟩ with s
          rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hΞ
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
      exact EReal.coe_ne_top (M - r) (top_le_iff.mp hle_M)
    | coe s =>
      have hne_top : (⨆ Ξ : StrongDual ℝ X,
          (((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) +
            (r : EReal)) ≠ ⊤ := by
        intro htop
        have hbad : ⊤ ≤ ((s + r : ℝ) : EReal) := htop ▸ iSup_le fun Ξ' ↦ by
          have hle_m : ((TauCeti.strongDualPairing.flip Ξ' V : ℝ) : EReal) - dissipConj R_eff U Ξ' ≤
              (s : EReal) := hm ▸ le_iSup (fun Ξ'' : StrongDual ℝ X ↦
            ((TauCeti.strongDualPairing.flip Ξ'' V : ℝ) : EReal) - dissipConj R_eff U Ξ'') Ξ'
          simpa [EReal.coe_add] using add_le_add hle_m (le_refl (r : EReal))
        exact EReal.coe_ne_top _ (top_le_iff.mp hbad)
      have hne_bot : (⨆ Ξ : StrongDual ℝ X,
          (((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) +
            (r : EReal)) ≠ ⊥ :=
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot r) (le_trans (by
          simp [dissipConj_zero hR U]) (le_iSup (fun Ξ : StrongDual ℝ X ↦
            (((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) +
              (r : EReal)) 0))
      lift (⨆ Ξ : StrongDual ℝ X,
          (((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) +
            (r : EReal)) to ℝ using ⟨hne_top, hne_bot⟩ with S hS
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt : ((s - ε : ℝ) : EReal) < (s : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
      rw [← hm, lt_iSup_iff] at hlt
      obtain ⟨Ξ, hΞ⟩ := hlt
      have hle_s : (((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) +
          (r : EReal) ≤ (S : EReal) :=
        hS ▸ le_iSup (fun Ξ' : StrongDual ℝ X ↦
          (((TauCeti.strongDualPairing.flip Ξ' V : ℝ) : EReal) - dissipConj R_eff U Ξ') +
            (r : EReal)) Ξ
      have hfin_sup : ((s - ε : ℝ) : EReal) + (r : EReal) ≤ (S : EReal) :=
        (add_le_add hΞ.le (le_refl (r : EReal))).trans hle_s
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hfin_sup
      linarith
  simp_rw [hterm]
  rw [hsup]
  have hbi : (⨆ Ξ : StrongDual ℝ X,
        ((TauCeti.strongDualPairing.flip Ξ V : ℝ) : EReal) - dissipConj R_eff U Ξ) =
      R_eff U V := by
    simpa only [← TauCeti.fenchelConjugate_apply] using
      congrFun (dissipConj_biconjugate_eq hR U) V
  rw [hbi, ← hr, dissipRate_apply]

/-- Reverse Legendre transform from the dual BER inequality (`\eqref{eq:Case1.EDI.Lred}`) to the
reduced EDI (`\eqref{eq:Case1.EDI.Lred2}`) and gradient-flow equation: if `K` has BER structure
`(DE, R_eff)`, the dual EDI holds for bounded `L^∞` test curves `Ξ`, and an a.e. subgradient curve
`Ξ_opt t ∈ ∂_v R_eff(U(t), U'(t))` exists, truncating `Ξ_opt` onto `{‖Ξ_opt‖ ≤ n}` (and setting
`Ξ = -DE(U)` elsewhere) passes to the reduced EDI and yields
`U'(t) ∈ ∂_ξ R_eff^*(U(t), -DE(U(t)))` a.e. on `(0, T]`. -/
theorem edi_of_dual_edi_red {K : X → StrongDual ℝ X → EReal} {E : X → ℝ}
    {DE : X → StrongDual ℝ X} {R_eff : X → X → EReal} {u u' : ℝ → X} {T : ℝ} (hT : 0 ≤ T)
    (hBER : HasBERStructure K DE R_eff)
    (hu_cont : ContinuousOn (fun t ↦ E (u t)) (Icc 0 T))
    (hu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ E (u s)) (DE (u t) (u' t)) t)
    (hE'_int : IntervalIntegrable (fun t ↦ DE (u t) (u' t)) volume 0 T)
    (hDE_bdd : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖DE (u t)‖ ≤ C)
    (hDE_meas : AEStronglyMeasurable (fun t ↦ DE (u t)) (volume.restrict (Ioc 0 T)))
    (hfin_ae : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      R_eff (u t) (u' t) ≠ ⊤ ∧ dissipConj R_eff (u t) (-DE (u t)) ≠ ⊤)
    (hD_int : IntervalIntegrable (fun t ↦ (dissipRate R_eff (u t) (u' t) (-DE (u t))).toReal)
      volume 0 T)
    {Ξ_opt : ℝ → StrongDual ℝ X}
    (hΞ_meas : AEStronglyMeasurable Ξ_opt (volume.restrict (Ioc 0 T)))
    (hΞ_sub : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      Ξ_opt t ∈ TauCeti.subdifferential TauCeti.strongDualPairing (R_eff (u t)) (u' t))
    (hdual_edi : ∀ Ξ : ℝ → StrongDual ℝ X,
      (∃ M : ℝ, ∀ t ∈ Ioc 0 T, ‖Ξ t‖ ≤ M) →
      AEStronglyMeasurable Ξ (volume.restrict (Ioc 0 T)) →
      IntervalIntegrable (fun t ↦ Ξ t (u' t) - (K (u t) (Ξ t)).toReal) volume 0 T →
      E (u T) + ∫ t in (0 : ℝ)..T, (Ξ t (u' t) - (K (u t) (Ξ t)).toReal) ≤ E (u 0)) :
    (E (u T) + ∫ t in (0 : ℝ)..T, (dissipRate R_eff (u t) (u' t) (-DE (u t))).toReal ≤ E (u 0)) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T),
        u' t ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
          (dissipConj R_eff (u t)) (-DE (u t))) := by
  classical
  obtain ⟨hR, hK⟩ := hasBERStructure_iff.mp hBER
  obtain ⟨C, hC⟩ := hDE_bdd
  let D_fn : ℝ → ℝ := fun t ↦ (dissipRate R_eff (u t) (u' t) (-DE (u t))).toReal
  let Ξ_n : ℕ → ℝ → StrongDual ℝ X := fun n t ↦
    if ‖Ξ_opt t‖ ≤ (n : ℝ) then Ξ_opt t else -DE (u t)
  let F_n : ℕ → ℝ → ℝ := fun n t ↦ Ξ_n n t (u' t) - (K (u t) (Ξ_n n t)).toReal
  have hF_eval (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      F_n n t = if ‖Ξ_opt t‖ ≤ (n : ℝ) then D_fn t else -(DE (u t) (u' t)) := by
    filter_upwards [hfin_ae, hΞ_sub] with t ⟨hR_top, hRs_top⟩ hsub
    dsimp only [F_n, Ξ_n, D_fn]
    split_ifs with hnorm
    · have hconj : dissipConj R_eff (u t) (Ξ_opt t) =
          ((Ξ_opt t (u' t) : ℝ) : EReal) - R_eff (u t) (u' t) := by
        rw [dissipConj_apply]
        simpa [TauCeti.strongDualPairing_apply] using
          TauCeti.fenchelConjugate_eq_of_mem_subdifferential TauCeti.strongDualPairing hsub
      have hK_eq : K (u t) (Ξ_opt t) = ((Ξ_opt t (u' t) : ℝ) : EReal) -
          R_eff (u t) (u' t) - dissipConj R_eff (u t) (-DE (u t)) := by
        rw [hK (u t) (Ξ_opt t), bFun_apply, hconj]
      rw [hK_eq, dissipRate_apply]
      lift R_eff (u t) (u' t) to ℝ using ⟨hR_top, hR.ne_bot (u t) (u' t)⟩ with r
      lift dissipConj R_eff (u t) (-DE (u t)) to ℝ using
        ⟨hRs_top, dissipConj_ne_bot hR (u t) (-DE (u t))⟩ with s
      rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
      ring
    · rw [hK (u t) (-DE (u t)), bFun_neg_deriv hR DE (u t) hRs_top, EReal.toReal_zero, sub_zero,
        neg_apply]
  have hS_meas (n : ℕ) :
      NullMeasurableSet {t : ℝ | ‖Ξ_opt t‖ ≤ (n : ℝ)} (volume.restrict (Ioc 0 T)) :=
    hΞ_meas.norm.nullMeasurableSet_le aestronglyMeasurable_const
  have hFn_meas (n : ℕ) : AEStronglyMeasurable (F_n n) (volume.restrict (Ioc 0 T)) := by
    have hpw : AEStronglyMeasurable
        ({t : ℝ | ‖Ξ_opt t‖ ≤ (n : ℝ)}.piecewise D_fn (fun t ↦ -(DE (u t) (u' t))))
        (volume.restrict (Ioc 0 T)) :=
      (hD_int.aestronglyMeasurable.mono_measure Measure.restrict_le_self).piecewise (hS_meas n)
        (hE'_int.aestronglyMeasurable.neg.mono_measure Measure.restrict_le_self)
    refine hpw.congr ?_
    filter_upwards [hF_eval n] with t ht
    rw [ht]
    simp only [Set.piecewise, Set.mem_ofPred_eq]
  have hbound (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ‖F_n n t‖ ≤ ‖D_fn t‖ + ‖DE (u t) (u' t)‖ := by
    filter_upwards [hF_eval n] with t ht
    rw [ht]
    split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [Real.norm_eq_abs, abs_neg]; exact le_add_of_nonneg_left (norm_nonneg _)
  have hdom_int : IntervalIntegrable (fun t ↦ ‖D_fn t‖ + ‖DE (u t) (u' t)‖) volume 0 T :=
    hD_int.norm.add hE'_int.norm
  have hFn_int (n : ℕ) : IntervalIntegrable (F_n n) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hdom_int).mono'
      (hFn_meas n) (hbound n)
  have hFn_edi (n : ℕ) : E (u T) + ∫ t in (0 : ℝ)..T, F_n n t ≤ E (u 0) := by
    refine hdual_edi (Ξ_n n) ⟨max (n : ℝ) C, fun t ht ↦ ?_⟩ ?_ (hFn_int n)
    · dsimp only [Ξ_n]; split_ifs
      · exact le_trans (by assumption) (le_max_left _ _)
      · rw [norm_neg]; exact le_trans (hC t (Ioc_subset_Icc_self ht)) (le_max_right _ _)
    · have hpw : AEStronglyMeasurable
          ({t : ℝ | ‖Ξ_opt t‖ ≤ (n : ℝ)}.piecewise Ξ_opt (fun t ↦ -DE (u t)))
          (volume.restrict (Ioc 0 T)) :=
        AEStronglyMeasurable.piecewise (hS_meas n)
          (hΞ_meas.mono_measure Measure.restrict_le_self)
          (hDE_meas.neg.mono_measure Measure.restrict_le_self)
      exact hpw.congr (.of_forall fun t ↦ by simp [Ξ_n, Set.piecewise])
  have hlim : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..T, F_n n t) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, D_fn t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ ‖D_fn t‖ + ‖DE (u t) (u' t)‖)
      (Eventually.of_forall fun n ↦ by
        rw [Set.uIoc_of_le hT]; exact hFn_meas n)
      (Eventually.of_forall fun n ↦ by
        rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hT]
        exact hbound n)
      hdom_int ?_
    rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hT]
    filter_upwards [ae_all_iff.mpr hF_eval] with t ht
    obtain ⟨N, hN⟩ := exists_nat_ge ‖Ξ_opt t‖
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    dsimp only; rw [ht n, ite_eq_left (hN.trans (Nat.cast_le.mpr hn))]
  have hedi : E (u T) + ∫ t in (0 : ℝ)..T, D_fn t ≤ E (u 0) :=
    le_of_tendsto (tendsto_const_nhds.add hlim) (Eventually.of_forall hFn_edi)
  exact ⟨hedi, (gradFlow_curve_edp_equiv hR hT hu_cont hu_deriv hE'_int hfin_ae hD_int).2.2.mp hedi⟩

end EDPPrinciple

/-! ### Case 1: Product Slow-Fast Systems -/

section Case1Product

section Case1Defs

variable {X_s X_f : Type*} [SMul ℝ X_f]

/-- Rescaled primal dissipation potential `\calR_\eps(U, w; V, z) = \ol\calR(U, w; V, \eps z)`
associated with `\calR^*_\eps(U, w; \Xi, \mu) = \ol\calR^*(U, w; \Xi, \frac{1}{\eps} \mu)`
in `\eqref{eq:Scaling1.calReps}`. -/
def case1PrimalR (R_bar : X_s × X_f → X_s × X_f → EReal) (ε : ℝ)
    (u v : X_s × X_f) : EReal :=
  R_bar u (v.1, ε • v.2)

theorem case1PrimalR_def (R_bar : X_s × X_f → X_s × X_f → EReal) (ε : ℝ)
    (u v : X_s × X_f) : case1PrimalR R_bar ε u v = R_bar u (v.1, ε • v.2) := by rfl

@[simp, grind =]
theorem case1PrimalR_apply (R_bar : X_s × X_f → X_s × X_f → EReal) (ε : ℝ)
    (u v : X_s × X_f) : case1PrimalR R_bar ε u v = R_bar u (v.1, ε • v.2) := by rfl

end Case1Defs

variable {X_s X_f : Type*} [NormedAddCommGroup X_s] [NormedSpace ℝ X_s]
  [NormedAddCommGroup X_f] [NormedSpace ℝ X_f]

private lemma convex_epigraph_add_const_slow {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) (c : ℝ) :
    Convex ℝ {p : E × ℝ | f p.1 + (c : EReal) ≤ (p.2 : EReal)} := by
  have hiff (z : EReal) (r : ℝ) : z + (c : EReal) ≤ (r : EReal) ↔ z ≤ ((r - c : ℝ) : EReal) := by
    rw [EReal.coe_sub]
    exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).symm
  rintro ⟨x, s⟩ hp ⟨y, t⟩ hq a b ha hb hab; simp only [Set.mem_ofPred_eq, hiff] at hp hq ⊢
  have hc := hf (x := (x, s - c)) (y := (y, t - c)) hp hq ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hc ⊢
  rwa [show a * s + b * t - c = a * (s - c) + b * (t - c) by
    calc a * s + b * t - c = a * s + b * t - (a + b) * c := by rw [hab, one_mul]
      _ = a * (s - c) + b * (t - c) := by ring]

/-- For every `ε : ℝ`, `case1PrimalR R_bar ε` is a valid dissipation potential. -/
theorem isDissipPotential_case1PrimalR {R_bar : X_s × X_f → X_s × X_f → EReal}
    (hR : IsDissipPotential R_bar) (ε : ℝ) :
    IsDissipPotential (case1PrimalR R_bar ε) := by
  let S : X_s × X_f →L[ℝ] X_s × X_f :=
    (ContinuousLinearMap.fst ℝ X_s X_f).prod (ε • ContinuousLinearMap.snd ℝ X_s X_f)
  refine ⟨fun u v ↦ hR.nonneg u (S v), fun u ↦ ?_,
    fun u ↦ (hR.lowerSemicontinuous u).comp S.continuous, fun u ↦ ?_⟩
  · rw [case1PrimalR_apply, Prod.fst_zero, Prod.snd_zero, smul_zero]; exact hR.zero_eq u
  · let L : (X_s × X_f) × ℝ →ₗ[ℝ] (X_s × X_f) × ℝ := S.toLinearMap.prodMap LinearMap.id
    rw [show {p : (X_s × X_f) × ℝ | case1PrimalR R_bar ε u p.1 ≤ (p.2 : EReal)} =
        L ⁻¹' {q : (X_s × X_f) × ℝ | R_bar u q.1 ≤ (q.2 : EReal)} by
      ext ⟨v, r⟩; simp [L, S, case1PrimalR_apply]]
    exact (hR.convex_epigraph u).linear_preimage L

/-- Exact conjugate formula `\eqref{eq:Scaling1.calReps.b}`: for `ε ≠ 0`,
`(case1PrimalR R_bar ε)^*(u, ξ) = R_bar^*(u, (Ξ, ε⁻¹ • μ))`. -/
theorem dissipConj_case1PrimalR (R_bar : X_s × X_f → X_s × X_f → EReal)
    {ε : ℝ} (hε : ε ≠ 0) (u : X_s × X_f)
    (Ξ : StrongDual ℝ X_s) (μ : StrongDual ℝ X_f) :
    dissipConj (case1PrimalR R_bar ε) u (Ξ.coprod μ) =
      dissipConj R_bar u (Ξ.coprod (ε⁻¹ • μ)) := by
  let S : (X_s × X_f) ≃L[ℝ] (X_s × X_f) :=
    { toLinearEquiv :=
        { toFun := fun v ↦ (v.1, ε • v.2)
          invFun := fun v ↦ (v.1, ε⁻¹ • v.2)
          left_inv := fun ⟨x, y⟩ ↦ by simp [smul_smul, inv_mul_cancel₀ hε]
          right_inv := fun ⟨x, y⟩ ↦ by simp [smul_smul, mul_inv_cancel₀ hε]
          map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by simp [smul_add]
          map_smul' := fun r ⟨x, y⟩ ↦ by simp [smul_comm r ε] }
      continuous_toFun := continuous_fst.prodMk (continuous_const.smul continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_const.smul continuous_snd) }
  have hS_apply (v : X_s × X_f) : S v = (v.1, ε • v.2) := rfl
  have hpair (v : X_s × X_f) : (Ξ.coprod μ) v = (Ξ.coprod (ε⁻¹ • μ)) (S v) := by
    simp only [hS_apply, ContinuousLinearMap.coprod_apply, smul_apply, smul_eq_mul, map_smul]
    rw [← mul_assoc, mul_inv_cancel₀ hε, one_mul]
  rw [dissipConj_apply, dissipConj_apply]
  refine le_antisymm
    (TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun v ↦ by
      rw [TauCeti.strongDualPairing_apply, hpair v, case1PrimalR_apply R_bar ε u v]
      have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing (R_bar u) (S v)
        (Ξ.coprod (ε⁻¹ • μ))
      simpa only [TauCeti.strongDualPairing_apply, hS_apply v] using hsub)
    (TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun w ↦ by
      have hw : S (S.symm w) = w := S.apply_symm_apply w
      rw [TauCeti.strongDualPairing_apply, ← hw, ← hpair (S.symm w)]
      have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
        (case1PrimalR R_bar ε u) (S.symm w) (Ξ.coprod μ)
      simpa only [TauCeti.strongDualPairing_apply, case1PrimalR_apply, ← hS_apply,
        S.apply_symm_apply] using hsub)

/-- Equivalence of Case 1 fast-relaxation NESS (`\eqref{eq:I.NESS}`) with `IsNESSEqn` for port
`P(y) = (y, 0)` on `X_s × X_f`. -/
theorem isNESSEqn_case1_iff (R_bar : X_s × X_f → X_s × X_f → EReal)
    (DE_s : X_s → StrongDual ℝ X_s) (De_f : X_f → StrongDual ℝ X_f)
    (U : X_s) (w : X_f) (y : X_s) (Ξ : StrongDual ℝ X_s) :
    let DE : X_s × X_f → StrongDual ℝ (X_s × X_f) := fun p ↦ (DE_s p.1).coprod (De_f p.2)
    IsNESSEqn R_bar DE (ContinuousLinearMap.inl ℝ X_s X_f) (U, w) y Ξ ↔
      (y, (0 : X_f)) ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
        (dissipConj R_bar (U, w)) ((-DE_s U).coprod (-De_f w)) ∧
      DE_s U = -Ξ := by
  intro DE
  rw [isNESSEqn_iff]
  have hpre : ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inl ℝ X_s X_f)
      ((DE_s U).coprod (De_f w)) = DE_s U := by
    ext x; simp
  have hneg : -DE (U, w) = (-DE_s U).coprod (-De_f w) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    change -((DE_s U) p.1 + (De_f w) p.2) = -(DE_s U) p.1 + -(De_f w) p.2
    ring
  rw [hpre, hneg, ContinuousLinearMap.inl_apply]

/-- Reduced B-function `bFunRed` for Case 1 (`P(U, w) = U`, `P_port(y) = (y, 0)`) simplifies
to `\sup_{w} \inf_{\zeta} \frakB_{\ol\calE, \ol\calR}(U, w; \Xi, \zeta)`
(`\eqref{eq:def.calLslow}`). -/
theorem bFunRed_case1_eq (R_bar : X_s × X_f → X_s × X_f → EReal)
    (DE_s : X_s → StrongDual ℝ X_s) (De_f : X_f → StrongDual ℝ X_f)
    (U : X_s) (Ξ : StrongDual ℝ X_s) :
    let DE : X_s × X_f → StrongDual ℝ (X_s × X_f) := fun p ↦ (DE_s p.1).coprod (De_f p.2)
    bFunRed R_bar DE (ContinuousLinearMap.fst ℝ X_s X_f) (ContinuousLinearMap.inl ℝ X_s X_f)
        U Ξ =
      ⨆ w : X_f, ⨅ ζ : StrongDual ℝ X_f, bFun R_bar DE (U, w) (Ξ.coprod ζ) := by
  intro DE
  rw [bFunRed_apply]
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_) (iSup_le fun w ↦ ?_)
  · change p.1 = U at hp
    refine le_trans (le_iInf fun ζ ↦ iInf₂_le (Ξ.coprod ζ) (by ext x; simp)) ?_
    have hp_eq : p = (U, p.2) := by ext <;> simp [hp]
    rw [hp_eq]
    exact le_iSup (fun w ↦ ⨅ ζ : StrongDual ℝ X_f, bFun R_bar DE (U, w) (Ξ.coprod ζ)) p.2
  · refine le_trans (le_iInf₂ fun ξ hξ ↦ ?_) (le_iSup_of_le (U, w) (le_iSup_of_le rfl le_rfl))
    have hξ_fst : ξ.comp (ContinuousLinearMap.inl ℝ X_s X_f) = Ξ := by
      ext x; exact congrArg (fun f : StrongDual ℝ X_s ↦ f x) hξ
    have hξ_eq : ξ = Ξ.coprod (ξ.comp (ContinuousLinearMap.inr ℝ X_s X_f)) := by
      ext x
      · have hx := congrArg (fun f : StrongDual ℝ X_s ↦ f x) hξ_fst
        simpa using hx
      · simp
    exact (iInf_le _ (ξ.comp (ContinuousLinearMap.inr ℝ X_s X_f))).trans
      (le_of_eq (by rw [← hξ_eq]))

/-- For any product gradient system satisfying null-saddles in the fast subsystem for all `U`,
`bFunRed` admits a BER structure `(DE_s, R_eff)` with
`R_eff^*(U, Ξ) = bFunRed ... U Ξ - bFunRed ... U 0` (`\ref{th:Lred.Case1.Dual}`). -/
theorem case1_hasBERStructure_of_nullSaddle
    {R_bar : X_s × X_f → X_s × X_f → EReal} (hR : IsDissipPotential R_bar)
    (hXs : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_s))
    {DE_s : X_s → StrongDual ℝ X_s} {De_f : X_f → StrongDual ℝ X_f}
    (hfin : ∀ (p : X_s × X_f) (ξ : StrongDual ℝ (X_s × X_f)), dissipConj R_bar p ξ ≠ ⊤)
    (hnull : ∀ U : X_s, ∃ (wBar : X_f) (ζBar : StrongDual ℝ X_f),
      IsNullConstrainedSaddle R_bar (fun p ↦ (DE_s p.1).coprod (De_f p.2))
        (ContinuousLinearMap.inl ℝ X_s X_f) (-DE_s U) (U, wBar) ((-DE_s U).coprod ζBar))
    (hlsc : ∀ U : X_s, LowerSemicontinuous (fun Ξ : StrongDual ℝ X_s ↦
      ⨆ w : X_f, ⨅ ζ : StrongDual ℝ X_f,
        bFun R_bar (fun p ↦ (DE_s p.1).coprod (De_f p.2)) (U, w) (Ξ.coprod ζ))) :
    let DE : X_s × X_f → StrongDual ℝ (X_s × X_f) := fun p ↦ (DE_s p.1).coprod (De_f p.2)
    let K_red : X_s → StrongDual ℝ X_s → EReal :=
      fun U Ξ ↦ ⨆ w : X_f, ⨅ ζ : StrongDual ℝ X_f, bFun R_bar DE (U, w) (Ξ.coprod ζ)
    ∃ R_eff : X_s → X_s → EReal, HasBERStructure K_red DE_s R_eff ∧
      ∀ U Ξ, dissipConj R_eff U Ξ = K_red U Ξ - K_red U 0 := by
  intro DE K_red
  have hcompat : ∀ p : X_s × X_f,
      ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inl ℝ X_s X_f) (DE p) =
        DE_s ((ContinuousLinearMap.fst ℝ X_s X_f) p) := fun p ↦ by
    ext x; simp [DE]
  have hnull' : ∀ U : X_s, ∃ pBar ξBar, ContinuousLinearMap.fst ℝ X_s X_f pBar = U ∧
      IsNullConstrainedSaddle R_bar DE (ContinuousLinearMap.inl ℝ X_s X_f) (-DE_s U) pBar ξBar :=
    fun U ↦ let ⟨wBar, ζBar, hs⟩ := hnull U; ⟨(U, wBar), (-DE_s U).coprod ζBar, rfl, hs⟩
  have hlsc' : ∀ U : X_s, LowerSemicontinuous
      (bFunRed R_bar DE (ContinuousLinearMap.fst ℝ X_s X_f)
        (ContinuousLinearMap.inl ℝ X_s X_f) U) := by
    intro U
    simpa only [show bFunRed R_bar DE (ContinuousLinearMap.fst ℝ X_s X_f)
        (ContinuousLinearMap.inl ℝ X_s X_f) U = K_red U from
      funext fun Ξ ↦ bFunRed_case1_eq R_bar DE_s De_f U Ξ] using hlsc U
  obtain ⟨R_eff, hBER, hconj⟩ := hasBERStructure_bFunRed hR hXs hcompat hfin hnull' hlsc'
  have hK_eq : K_red = bFunRed R_bar DE (ContinuousLinearMap.fst ℝ X_s X_f)
      (ContinuousLinearMap.inl ℝ X_s X_f) :=
    funext fun U ↦ funext fun Ξ ↦ (bFunRed_case1_eq R_bar DE_s De_f U Ξ).symm
  rw [← hK_eq] at hBER hconj
  exact ⟨R_eff, hBER, hconj⟩

/-- Direct Case 1 BER theorem matching `\ref{th:Lred.Case1.Dual}`: if for every `U` the supremum-
infimum `K_red(U, -DE_s U)` equals `0`, then `K_red` has BER structure `(DE_s, R_eff)`. -/
theorem case1_hasBERStructure
    {R_bar : X_s × X_f → X_s × X_f → EReal} (hR : IsDissipPotential R_bar)
    (hXs : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_s))
    {DE_s : X_s → StrongDual ℝ X_s} {De_f : X_f → StrongDual ℝ X_f}
    (hfin : ∀ (p : X_s × X_f) (ξ : StrongDual ℝ (X_s × X_f)), dissipConj R_bar p ξ ≠ ⊤)
    (hzero : ∀ U : X_s, (⨆ w : X_f, ⨅ ζ : StrongDual ℝ X_f,
      bFun R_bar (fun p ↦ (DE_s p.1).coprod (De_f p.2)) (U, w) ((-DE_s U).coprod ζ)) = 0)
    (hlsc : ∀ U : X_s, LowerSemicontinuous (fun Ξ : StrongDual ℝ X_s ↦
      ⨆ w : X_f, ⨅ ζ : StrongDual ℝ X_f,
        bFun R_bar (fun p ↦ (DE_s p.1).coprod (De_f p.2)) (U, w) (Ξ.coprod ζ))) :
    let DE : X_s × X_f → StrongDual ℝ (X_s × X_f) := fun p ↦ (DE_s p.1).coprod (De_f p.2)
    let K_red : X_s → StrongDual ℝ X_s → EReal :=
      fun U Ξ ↦ ⨆ w : X_f, ⨅ ζ : StrongDual ℝ X_f, bFun R_bar DE (U, w) (Ξ.coprod ζ)
    ∃ R_eff : X_s → X_s → EReal, HasBERStructure K_red DE_s R_eff ∧
      ∀ U Ξ, dissipConj R_eff U Ξ = K_red U Ξ - K_red U 0 := by
  intro DE K_red
  have hconds (U : X_s) :
      (∀ Ξ : StrongDual ℝ X_s, K_red U 0 ≤ K_red U Ξ) ∧
        Convex ℝ {p : StrongDual ℝ X_s × ℝ | K_red U p.1 ≤ (p.2 : EReal)} ∧
        LowerSemicontinuous (K_red U) ∧ K_red U (-DE_s U) = 0 ∧
        K_red U 0 ≠ ⊤ ∧ K_red U 0 ≠ ⊥ := by
    have ha (Ξ : StrongDual ℝ X_s) : K_red U 0 ≤ K_red U Ξ := by
      refine iSup_le fun w ↦ le_trans (le_iInf fun ζ ↦ ?_)
        (le_iSup (fun w' ↦ ⨅ ζ' : StrongDual ℝ X_f, bFun R_bar DE (U, w') (Ξ.coprod ζ')) w)
      have h0 := iInf_le (fun ζ' : StrongDual ℝ X_f ↦
        bFun R_bar DE (U, w) ((0 : StrongDual ℝ X_s).coprod ζ')) 0
      rw [show (0 : StrongDual ℝ X_s).coprod (0 : StrongDual ℝ X_f) = 0 from
        ContinuousLinearMap.ext fun p ↦ by simp] at h0
      exact h0.trans (bFun_zero_le hR DE (U, w) (Ξ.coprod ζ))
    have hc : K_red U (-DE_s U) = 0 := hzero U
    have htop : K_red U 0 ≠ ⊤ := fun h ↦ by
      have hle := ha (-DE_s U); rw [h, hc, top_le_iff] at hle; exact EReal.zero_ne_top hle
    have hbot : K_red U 0 ≠ ⊥ := by
      obtain ⟨r0, hr0⟩ : ∃ r : ℝ, dissipConj R_bar (U, 0) (-DE (U, 0)) = r :=
        ⟨_, (EReal.coe_toReal (hfin (U, 0) (-DE (U, 0)))
          (dissipConj_ne_bot hR (U, 0) (-DE (U, 0)))).symm⟩
      refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-r0)) ?_
      refine le_trans (le_iInf fun ζ ↦ ?_)
        (le_iSup (fun w' ↦ ⨅ ζ' : StrongDual ℝ X_f,
          bFun R_bar DE (U, w') ((0 : StrongDual ℝ X_s).coprod ζ')) (0 : X_f))
      rw [EReal.coe_neg, ← hr0, ← bFun_zero hR DE (U, 0)]
      exact bFun_zero_le hR DE (U, 0) ((0 : StrongDual ℝ X_s).coprod ζ)
    have hb : Convex ℝ {p : StrongDual ℝ X_s × ℝ | K_red U p.1 ≤ (p.2 : EReal)} := by
      let N : X_f → StrongDual ℝ X_s → EReal := fun w Ξ ↦ ⨅ ζ : StrongDual ℝ X_f,
        bFun R_bar DE (U, w) (Ξ.coprod ζ)
      rw [show {p : StrongDual ℝ X_s × ℝ | K_red U p.1 ≤ (p.2 : EReal)} =
          ⋂ w : X_f, {p : StrongDual ℝ X_s × ℝ | N w p.1 ≤ (p.2 : EReal)} by
        ext ⟨Ξ, r⟩; simp [K_red, N, iSup_le_iff]]
      refine convex_iInter fun w ⟨Ξ₀, r₀⟩ h₀ ⟨Ξ₁, r₁⟩ h₁ a b ha' hb' hab ↦ ?_
      simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        at h₀ h₁ ⊢
      obtain ⟨rDE, hrDE⟩ : ∃ r : ℝ, dissipConj R_bar (U, w) (-DE (U, w)) = r :=
        ⟨_, (EReal.coe_toReal (hfin (U, w) (-DE (U, w)))
          (dissipConj_ne_bot hR (U, w) (-DE (U, w)))).symm⟩
      have hb_conv : Convex ℝ {q : StrongDual ℝ (X_s × X_f) × ℝ |
          bFun R_bar DE (U, w) q.1 ≤ (q.2 : EReal)} := by
        have heq : bFun R_bar DE (U, w) =
            fun ξ ↦ dissipConj R_bar (U, w) ξ + ((-rDE : ℝ) : EReal) :=
          funext fun ξ ↦ by rw [bFun_apply, hrDE, sub_eq_add_neg, EReal.coe_neg]
        simpa only [heq] using convex_epigraph_add_const_slow
          (dissipConj_convex_epigraph R_bar (U, w)) (-rDE)
      have hfor_eps (ε : ℝ) (hε : 0 < ε) :
          N w (a • Ξ₀ + b • Ξ₁) ≤ ((a * r₀ + b * r₁ + ε : ℝ) : EReal) := by
        have hlt₀ := lt_of_le_of_lt h₀ (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r₀ hε))
        have hlt₁ := lt_of_le_of_lt h₁ (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r₁ hε))
        simp only [N, iInf_lt_iff] at hlt₀ hlt₁
        obtain ⟨ζ₀, hb₀⟩ := hlt₀; obtain ⟨ζ₁, hb₁⟩ := hlt₁
        have hcomb := hb_conv (x := (Ξ₀.coprod ζ₀, r₀ + ε)) (y := (Ξ₁.coprod ζ₁, r₁ + ε))
          hb₀.le hb₁.le ha' hb' hab
        simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          at hcomb
        have har : a * (r₀ + ε) + b * (r₁ + ε) = a * r₀ + b * r₁ + ε := by
          calc a * (r₀ + ε) + b * (r₁ + ε) = a * r₀ + b * r₁ + (a + b) * ε := by ring
            _ = a * r₀ + b * r₁ + ε := by rw [hab, one_mul]
        have hcoprod : a • Ξ₀.coprod ζ₀ + b • Ξ₁.coprod ζ₁ = (a • Ξ₀ + b • Ξ₁).coprod
            (a • ζ₀ + b • ζ₁) := ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
          simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, smul_eq_mul]; ring
        rw [har, hcoprod] at hcomb
        exact (iInf_le _ (a • ζ₀ + b • ζ₁)).trans hcomb
      generalize N w (a • Ξ₀ + b • Ξ₁) = m at hfor_eps ⊢; induction m with
      | bot => exact bot_le
      | top =>
        exact absurd (by simpa using hfor_eps 1 one_pos) (EReal.coe_ne_top (a * r₀ + b * r₁ + 1))
      | coe _ =>
        rw [EReal.coe_le_coe_iff]
        exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (hfor_eps ε hε)
    exact ⟨ha, hb, hlsc U, hc, htop, hbot⟩
  exact ⟨_, hasBERStructure_of_conds hXs hconds⟩

end Case1Product

/-! ### Case 2: Factored Product Spaces -/

section Case2Product

private lemma ereal_coe_add_bot (c : ℝ) : (c : EReal) + ⊥ = ⊥ := EReal.add_bot (c : EReal)

private lemma ereal_iInf_add_coe {ι : Type*} (S : Set ι) (f : ι → EReal) (c : ℝ) :
    (⨅ i ∈ S, ((c : EReal) + f i)) = (c : EReal) + ⨅ i ∈ S, f i := by
  refine le_antisymm ?_ (le_iInf₂ fun i hi ↦ add_le_add le_rfl (iInf₂_le i hi))
  generalize hm : (⨅ i ∈ S, f i) = m; induction m with
  | bot =>
    rw [ereal_coe_add_bot, le_bot_iff]
    have hlt_all (M : ℝ) : (⨅ i ∈ S, ((c : EReal) + f i)) < (M : EReal) := by
      have hlt : (⨅ i ∈ S, f i) < ((M - c - 1 : ℝ) : EReal) := by rw [hm]; exact EReal.bot_lt_coe _
      rw [iInf_lt_iff] at hlt; obtain ⟨i, hi⟩ := hlt; rw [iInf_lt_iff] at hi; obtain ⟨hi, hfi⟩ := hi
      rcases eq_or_ne (f i) ⊥ with hb | hb
      · exact lt_of_le_of_lt ((iInf₂_le (f := fun j _ ↦ (c : EReal) + f j) i hi).trans_eq
          (by rw [hb, ereal_coe_add_bot])) (EReal.bot_lt_coe M)
      · lift f i to ℝ using ⟨ne_top_of_lt hfi, hb⟩ with d hd
        rw [EReal.coe_lt_coe_iff] at hfi
        exact lt_of_le_of_lt (iInf₂_le (f := fun j _ ↦ (c : EReal) + f j) i hi)
          (by rw [← hd, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith)
    generalize (⨅ i ∈ S, ((c : EReal) + f i)) = v at hlt_all
    induction v with
    | bot => rfl
    | top => exact absurd (hlt_all 0) (not_lt_of_ge le_top)
    | coe M => exact absurd (hlt_all M) (lt_irrefl _)
  | top =>
    rw [EReal.coe_add_top]; exact le_top
  | coe s =>
    rw [← EReal.coe_add]
    have hsub : (⨅ i ∈ S, ((c : EReal) + f i)) - (c : EReal) ≤ (s : EReal) := by
      rw [← hm]; refine le_iInf₂ fun i hi ↦ ?_
      have hstep : (⨅ j ∈ S, ((c : EReal) + f j)) ≤ (c : EReal) + f i := iInf₂_le i hi
      rcases eq_or_ne (f i) ⊤ with ht | ht
      · rw [ht]; exact le_top
      · rcases eq_or_ne (f i) ⊥ with hb' | hb'
        · rw [hb', ereal_coe_add_bot] at hstep
          rw [le_bot_iff.mp hstep, EReal.bot_sub]; exact bot_le
        · lift f i to ℝ using ⟨ht, hb'⟩ with d
          rcases eq_or_ne (⨅ j ∈ S, ((c : EReal) + f j)) ⊥ with hbl | hbl
          · rw [hbl, EReal.bot_sub]; exact bot_le
          · have htl : (⨅ j ∈ S, ((c : EReal) + f j)) ≠ ⊤ := fun htt ↦ by
              rw [htt] at hstep; exact absurd (top_le_iff.mp hstep) (by simp)
            lift (⨅ j ∈ S, ((c : EReal) + f j)) to ℝ using ⟨htl, hbl⟩ with M
            rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
            rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
    rcases eq_or_ne (⨅ i ∈ S, ((c : EReal) + f i)) ⊤ with htl | htl
    · rw [htl, EReal.top_sub_coe] at hsub; exact absurd (top_le_iff.mp hsub) (EReal.coe_ne_top s)
    · rcases eq_or_ne (⨅ i ∈ S, ((c : EReal) + f i)) ⊥ with hbl | hbl
      · rw [hbl]; exact bot_le
      · lift (⨅ i ∈ S, ((c : EReal) + f i)) to ℝ using ⟨htl, hbl⟩ with M
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
        rw [EReal.coe_le_coe_iff]; linarith

private lemma ereal_iSup_add_coe {ι : Type*} (S : Set ι) (g : ι → EReal) (c : ℝ)
    (_hSne : S.Nonempty) :
    (⨆ i ∈ S, ((c : EReal) + g i)) = (c : EReal) + ⨆ i ∈ S, g i := by
  refine le_antisymm (iSup₂_le fun i hi ↦ add_le_add le_rfl (le_iSup₂ (f := fun j _ ↦ g j) i hi))
    ?_
  generalize hm : (⨆ i ∈ S, g i) = m; induction m with
  | bot =>
    rw [ereal_coe_add_bot]
    exact bot_le
  | top =>
    rw [EReal.coe_add_top]
    refine EReal.ge_of_forall_gt_iff_ge.mp fun r _ ↦ ?_
    have hlt : (((r - c : ℝ) : EReal) < ⨆ i ∈ S, g i) := by rw [hm]; exact EReal.coe_lt_top _
    simp only [lt_iSup_iff] at hlt
    obtain ⟨i, hi, hg⟩ := hlt
    rcases eq_or_ne (g i) ⊤ with hgt | hgt
    · calc (r : EReal) ≤ ⊤ := le_top
        _ = (c : EReal) + g i := by rw [hgt, EReal.coe_add_top]
        _ ≤ ⨆ j ∈ S, ((c : EReal) + g j) :=
          le_iSup₂ (f := fun j _ ↦ (c : EReal) + g j) i hi
    · have hgb : g i ≠ ⊥ := fun hb ↦ by rw [hb] at hg; exact not_lt_of_ge bot_le hg
      lift g i to ℝ using ⟨hgt, hgb⟩ with d hd
      rw [EReal.coe_lt_coe_iff] at hg
      have hstep : ((c + d : ℝ) : EReal) ≤ ⨆ j ∈ S, ((c : EReal) + g j) := by
        rw [EReal.coe_add, hd]; exact le_iSup₂ (f := fun j _ ↦ (c : EReal) + g j) i hi
      exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans hstep
  | coe s =>
    rw [← EReal.coe_add]
    rcases eq_or_ne (⨆ i ∈ S, ((c : EReal) + g i)) ⊤ with htl | htl
    · rw [htl]; exact le_top
    · rcases eq_or_ne (⨆ i ∈ S, ((c : EReal) + g i)) ⊥ with hbl | hbl
      · exfalso
        have hlt : ((s - 1 : ℝ) : EReal) < ⨆ i ∈ S, g i := by
          rw [hm, EReal.coe_lt_coe_iff]; linarith
        simp only [lt_iSup_iff] at hlt
        obtain ⟨i, hi, hg⟩ := hlt
        have hgi_ne_bot : g i ≠ ⊥ := fun hb' ↦ by rw [hb'] at hg; exact not_lt_of_ge bot_le hg
        have h1 := hbl ▸ le_iSup₂ (f := fun j _ ↦ (c : EReal) + g j) i hi
        rw [le_bot_iff] at h1
        exact hgi_ne_bot ((EReal.add_eq_bot_iff.mp h1).resolve_left (EReal.coe_ne_bot c))
      · lift (⨆ i ∈ S, ((c : EReal) + g i)) to ℝ using ⟨htl, hbl⟩ with M hM
        rw [EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hlt : ((s - ε : ℝ) : EReal) < ⨆ i ∈ S, g i := by
          rw [hm, EReal.coe_lt_coe_iff]; linarith
        simp only [lt_iSup_iff] at hlt
        obtain ⟨i, hi, hg⟩ := hlt
        have h1 := hM ▸ le_iSup₂ (f := fun j _ ↦ (c : EReal) + g j) i hi
        rcases eq_or_ne (g i) ⊤ with hgt | hgt
        · rw [hgt, EReal.coe_add_top, top_le_iff] at h1; exact absurd h1 (EReal.coe_ne_top M)
        · have hgb : g i ≠ ⊥ := fun hb' ↦ by rw [hb'] at hg; exact not_lt_of_ge bot_le hg
          lift g i to ℝ using ⟨hgt, hgb⟩ with d
          rw [EReal.coe_lt_coe_iff] at hg
          rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
          linarith

private lemma convex_epigraph_add_real {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f g : E → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | f p.1 + g p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy ⊢
  have hx_f : f x ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot (hg_bot x), top_le_iff] at hx
    exact EReal.coe_ne_top s hx
  have hx_g : g x ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.add_top_of_ne_bot (hf_bot x), top_le_iff] at hx
    exact EReal.coe_ne_top s hx
  have hy_f : f y ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot (hg_bot y), top_le_iff] at hy
    exact EReal.coe_ne_top t hy
  have hy_g : g y ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.add_top_of_ne_bot (hf_bot y), top_le_iff] at hy
    exact EReal.coe_ne_top t hy
  lift f x to ℝ using ⟨hx_f, hf_bot x⟩ with fx hfx
  lift g x to ℝ using ⟨hx_g, hg_bot x⟩ with gx hgx
  lift f y to ℝ using ⟨hy_f, hf_bot y⟩ with fy hfy
  lift g y to ℝ using ⟨hy_g, hg_bot y⟩ with gy hgy
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hx hy
  have hcf := hf (x := (x, fx)) (y := (y, fy)) (by simp [hfx]) (by simp [hfy]) ha hb hab
  have hcg := hg (x := (x, gx)) (y := (y, gy)) (by simp [hgx]) (by simp [hgy]) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hcf hcg
  refine (add_le_add hcf hcg).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

variable {X_s X_f Y : Type*}
  [NormedAddCommGroup X_s] [NormedSpace ℝ X_s]
  [NormedAddCommGroup X_f] [NormedSpace ℝ X_f]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Factored state subspace `X = ker Q = { (U, w) ∈ X_s × X_f | P_s U = P_f w }`
from Section 3.2. -/
def case2FactoredSubspace (P_s : X_s →L[ℝ] Y) (P_f : X_f →L[ℝ] Y) : Submodule ℝ (X_s × X_f) :=
  LinearMap.ker (P_s.toLinearMap.comp (ContinuousLinearMap.fst ℝ X_s X_f).toLinearMap -
    P_f.toLinearMap.comp (ContinuousLinearMap.snd ℝ X_s X_f).toLinearMap)

theorem mem_case2FactoredSubspace_iff (P_s : X_s →L[ℝ] Y) (P_f : X_f →L[ℝ] Y) (p : X_s × X_f) :
    p ∈ case2FactoredSubspace P_s P_f ↔ P_s p.1 = P_f p.2 := by
  change (P_s p.1 - P_f p.2 = 0) ↔ _; exact sub_eq_zero

/-- Interface-constrained dual dissipation potential from `\eqref{eq:Scaling.calReps.c}`:
`R_s^*(U, Ξ) + R_f^*(w, ζ) + δ_{0}(P_f^* ζ - P_s^* Ξ)`. -/
@[expose] def case2DualRStar (R_s_star : X_s → StrongDual ℝ X_s → EReal)
    (R_f_star : X_f → StrongDual ℝ X_f → EReal)
    (P_s_port : Y →L[ℝ] X_s) (P_f_port : Y →L[ℝ] X_f)
    (U : X_s) (w : X_f) (Ξ : StrongDual ℝ X_s) (ζ : StrongDual ℝ X_f) : EReal :=
  R_s_star U Ξ + R_f_star w ζ +
    TauCeti.erealIndicator ({0} : Set (StrongDual ℝ Y))
      (ContinuousLinearMap.precomp ℝ P_f_port ζ - ContinuousLinearMap.precomp ℝ P_s_port Ξ)

theorem case2DualRStar_def (R_s_star : X_s → StrongDual ℝ X_s → EReal)
    (R_f_star : X_f → StrongDual ℝ X_f → EReal)
    (P_s_port : Y →L[ℝ] X_s) (P_f_port : Y →L[ℝ] X_f)
    (U : X_s) (w : X_f) (Ξ : StrongDual ℝ X_s) (ζ : StrongDual ℝ X_f) :
    case2DualRStar R_s_star R_f_star P_s_port P_f_port U w Ξ ζ =
      R_s_star U Ξ + R_f_star w ζ +
        TauCeti.erealIndicator ({0} : Set (StrongDual ℝ Y))
          (ContinuousLinearMap.precomp ℝ P_f_port ζ - ContinuousLinearMap.precomp ℝ P_s_port Ξ) :=
  rfl

@[simp, grind =]
theorem case2DualRStar_apply (R_s_star : X_s → StrongDual ℝ X_s → EReal)
    (R_f_star : X_f → StrongDual ℝ X_f → EReal)
    (P_s_port : Y →L[ℝ] X_s) (P_f_port : Y →L[ℝ] X_f)
    (U : X_s) (w : X_f) (Ξ : StrongDual ℝ X_s) (ζ : StrongDual ℝ X_f) :
    case2DualRStar R_s_star R_f_star P_s_port P_f_port U w Ξ ζ =
      R_s_star U Ξ + R_f_star w ζ +
        TauCeti.erealIndicator ({0} : Set (StrongDual ℝ Y))
          (ContinuousLinearMap.precomp ℝ P_f_port ζ - ContinuousLinearMap.precomp ℝ P_s_port Ξ) :=
  rfl

/-- When the dual constraint holds (`P_f^* ζ = P_s^* Ξ`), `case2DualRStar` simplifies to
`R_s^*(U, Ξ) + R_f^*(w, ζ)`; otherwise it equals `⊤`. -/
theorem case2DualRStar_eq_ite {R_s_star : X_s → StrongDual ℝ X_s → EReal}
    {R_f_star : X_f → StrongDual ℝ X_f → EReal}
    {P_s_port : Y →L[ℝ] X_s} {P_f_port : Y →L[ℝ] X_f}
    {U : X_s} {w : X_f} {Ξ : StrongDual ℝ X_s} {ζ : StrongDual ℝ X_f}
    (hs_bot : R_s_star U Ξ ≠ ⊥) (hf_bot : R_f_star w ζ ≠ ⊥) :
    case2DualRStar R_s_star R_f_star P_s_port P_f_port U w Ξ ζ = by
      classical exact
        if ContinuousLinearMap.precomp ℝ P_f_port ζ = ContinuousLinearMap.precomp ℝ P_s_port Ξ
        then R_s_star U Ξ + R_f_star w ζ else ⊤ := by
  classical
  rw [case2DualRStar_apply]
  split_ifs with heq
  · have hmem : ContinuousLinearMap.precomp ℝ P_f_port ζ -
        ContinuousLinearMap.precomp ℝ P_s_port Ξ ∈ ({0} : Set (StrongDual ℝ Y)) :=
      sub_eq_zero.mpr heq
    rw [TauCeti.erealIndicator_of_mem hmem, add_zero]
  · have hnot : ContinuousLinearMap.precomp ℝ P_f_port ζ -
        ContinuousLinearMap.precomp ℝ P_s_port Ξ ∉ ({0} : Set (StrongDual ℝ Y)) :=
      fun h ↦ heq (sub_eq_zero.mp h)
    rw [TauCeti.erealIndicator_of_notMem hnot,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hs_bot, hf_bot⟩)]

/-- Primal dissipation potential for `\eqref{eq:Scaling.calReps.c}` via infimal convolution with the
flux transmission constraint `(P_s_port y, -P_f_port y)`:
`inf_{y ∈ Y} (R_s(U, V - P_s_port y) + R_f(w, z + P_f_port y))`. -/
@[expose] def case2PrimalR (R_s : X_s → X_s → EReal) (R_f : X_f → X_f → EReal)
    (P_s_port : Y →L[ℝ] X_s) (P_f_port : Y →L[ℝ] X_f)
    (u v : X_s × X_f) : EReal :=
  ⨅ y : Y, R_s u.1 (v.1 - P_s_port y) + R_f u.2 (v.2 + P_f_port y)

theorem case2PrimalR_def (R_s : X_s → X_s → EReal) (R_f : X_f → X_f → EReal)
    (P_s_port : Y →L[ℝ] X_s) (P_f_port : Y →L[ℝ] X_f) (u v : X_s × X_f) :
    case2PrimalR R_s R_f P_s_port P_f_port u v =
      ⨅ y : Y, R_s u.1 (v.1 - P_s_port y) + R_f u.2 (v.2 + P_f_port y) := rfl

@[simp, grind =]
theorem case2PrimalR_apply (R_s : X_s → X_s → EReal) (R_f : X_f → X_f → EReal)
    (P_s_port : Y →L[ℝ] X_s) (P_f_port : Y →L[ℝ] X_f) (u v : X_s × X_f) :
    case2PrimalR R_s R_f P_s_port P_f_port u v =
      ⨅ y : Y, R_s u.1 (v.1 - P_s_port y) + R_f u.2 (v.2 + P_f_port y) := rfl

/-- Exact Fenchel conjugate of `case2PrimalR`:
`dissipConj (case2PrimalR R_s R_f P_s_port P_f_port) (U, w) (Ξ.coprod ζ) =`
`case2DualRStar (dissipConj R_s) (dissipConj R_f) P_s_port P_f_port U w Ξ ζ`. -/
theorem dissipConj_case2PrimalR_eq {R_s : X_s → X_s → EReal} {R_f : X_f → X_f → EReal}
    (hRs : IsDissipPotential R_s) (hRf : IsDissipPotential R_f)
    (P_s_port : Y →L[ℝ] X_s) (P_f_port : Y →L[ℝ] X_f)
    (U : X_s) (w : X_f) (Ξ : StrongDual ℝ X_s) (ζ : StrongDual ℝ X_f) :
    dissipConj (case2PrimalR R_s R_f P_s_port P_f_port) (U, w) (Ξ.coprod ζ) =
      case2DualRStar (dissipConj R_s) (dissipConj R_f) P_s_port P_f_port U w Ξ ζ := by
  rw [dissipConj_apply, case2DualRStar_apply]
  have hf_bot := dissipConj_ne_bot hRs U Ξ
  have hg_bot := dissipConj_ne_bot hRf w ζ
  by_cases hport : ContinuousLinearMap.precomp ℝ P_f_port ζ =
      ContinuousLinearMap.precomp ℝ P_s_port Ξ
  · have hmem : ContinuousLinearMap.precomp ℝ P_f_port ζ -
        ContinuousLinearMap.precomp ℝ P_s_port Ξ ∈ ({0} : Set (StrongDual ℝ Y)) :=
      sub_eq_zero.mpr hport
    rw [TauCeti.erealIndicator_of_mem hmem, add_zero]
    have hsplit (V : X_s) (z : X_f) (y : Y) :
        Ξ V + ζ z = Ξ (V - P_s_port y) + ζ (z + P_f_port y) := by
      have hy := congrArg (fun f : StrongDual ℝ Y ↦ f y) hport
      simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply] at hy
      rw [map_sub, map_add, hy]; ring
    have hpair_le (V : X_s) (z : X_f) :
        ((Ξ V : ℝ) : EReal) - R_s U V + (((ζ z : ℝ) : EReal) - R_f w z) ≤
          TauCeti.fenchelConjugate TauCeti.strongDualPairing
            (case2PrimalR R_s R_f P_s_port P_f_port (U, w)) (Ξ.coprod ζ) := by
      have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
        (case2PrimalR R_s R_f P_s_port P_f_port (U, w)) (V, z) (Ξ.coprod ζ)
      rw [TauCeti.strongDualPairing_apply, ContinuousLinearMap.coprod_apply] at hsub
      have hR_le : case2PrimalR R_s R_f P_s_port P_f_port (U, w) (V, z) ≤
          R_s U V + R_f w z := by
        simpa using iInf_le (fun y : Y ↦ R_s U (V - P_s_port y) + R_f w (z + P_f_port y)) 0
      rcases eq_or_ne (R_s U V) ⊤ with h1 | h1
      · rw [h1, EReal.sub_top, EReal.bot_add]; exact bot_le
      · rcases eq_or_ne (R_f w z) ⊤ with h2 | h2
        · rw [h2, EReal.sub_top, EReal.add_bot]; exact bot_le
        · have hR_top : case2PrimalR R_s R_f P_s_port P_f_port (U, w) (V, z) ≠ ⊤ :=
            ne_top_of_le_ne_top (EReal.add_ne_top h1 h2) hR_le
          have hR_bot : case2PrimalR R_s R_f P_s_port P_f_port (U, w) (V, z) ≠ ⊥ :=
            ne_bot_of_le_ne_bot EReal.zero_ne_bot
              (le_iInf fun y ↦ add_nonneg (hRs.nonneg U _) (hRf.nonneg w _))
          lift case2PrimalR R_s R_f P_s_port P_f_port (U, w) (V, z) to ℝ
            using ⟨hR_top, hR_bot⟩ with r0 hr0
          lift R_s U V to ℝ using ⟨h1, hRs.ne_bot U V⟩ with r1 hr1
          lift R_f w z to ℝ using ⟨h2, hRf.ne_bot w z⟩ with r2 hr2
          rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hR_le
          refine le_trans ?_ hsub
          rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub,
            EReal.coe_le_coe_iff]
          linarith
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun ⟨V, z⟩ ↦ ?_
      rw [TauCeti.strongDualPairing_apply, ContinuousLinearMap.coprod_apply]
      change ((Ξ V + ζ z : ℝ) : EReal) -
          ⨅ y : Y, R_s U (V - P_s_port y) + R_f w (z + P_f_port y) ≤
        dissipConj R_s U Ξ + dissipConj R_f w ζ
      rcases eq_or_ne (⨅ y : Y, R_s U (V - P_s_port y) + R_f w (z + P_f_port y)) ⊤ with htop | htop
      · rw [htop, EReal.sub_top]; exact bot_le
      · have hbot_i : (⨅ y : Y, R_s U (V - P_s_port y) + R_f w (z + P_f_port y)) ≠ ⊥ :=
          ne_bot_of_le_ne_bot EReal.zero_ne_bot (le_iInf fun y ↦
            add_nonneg (hRs.nonneg U _) (hRf.nonneg w _))
        lift (⨅ y : Y, R_s U (V - P_s_port y) + R_f w (z + P_f_port y)) to ℝ using
          ⟨htop, hbot_i⟩ with m hm
        rcases eq_or_ne (dissipConj R_s U Ξ) ⊤ with hst | hst
        · rw [hst, EReal.top_add_of_ne_bot hg_bot]; exact le_top
        · rcases eq_or_ne (dissipConj R_f w ζ) ⊤ with hft | hft
          · rw [hft, EReal.add_top_of_ne_bot hf_bot]; exact le_top
          · lift dissipConj R_s U Ξ to ℝ using ⟨hst, hf_bot⟩ with rs hrs
            lift dissipConj R_f w ζ to ℝ using ⟨hft, hg_bot⟩ with rf hrf
            rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
            refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            have hlt : (⨅ y : Y, R_s U (V - P_s_port y) + R_f w (z + P_f_port y)) <
                ((m + ε : ℝ) : EReal) := by
              rw [← hm, EReal.coe_lt_coe_iff]; linarith
            rw [iInf_lt_iff] at hlt
            obtain ⟨y, hy⟩ := hlt
            have hy1_top : R_s U (V - P_s_port y) ≠ ⊤ := fun ht ↦ by
              rw [ht, EReal.top_add_of_ne_bot (hRf.ne_bot w _)] at hy
              exact not_le_of_gt hy le_top
            have hy2_top : R_f w (z + P_f_port y) ≠ ⊤ := fun ht ↦ by
              rw [ht, EReal.add_top_of_ne_bot (hRs.ne_bot U _)] at hy
              exact not_le_of_gt hy le_top
            have hfy1 := fenchelYoung_dissipRate hRs U (V - P_s_port y) Ξ
            have hfy2 := fenchelYoung_dissipRate hRf w (z + P_f_port y) ζ
            rw [dissipRate_apply, ← hrs] at hfy1
            rw [dissipRate_apply, ← hrf] at hfy2
            lift R_s U (V - P_s_port y) to ℝ using ⟨hy1_top, hRs.ne_bot U _⟩ with r1
            lift R_f w (z + P_f_port y) to ℝ using ⟨hy2_top, hRf.ne_bot w _⟩ with r2
            rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
            rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hfy1 hfy2
            linarith [hsplit V z y]
    · by_cases hst : dissipConj R_s U Ξ = ⊤
      · have hsum : dissipConj R_s U Ξ + dissipConj R_f w ζ = ⊤ := by
          rw [hst, EReal.top_add_of_ne_bot hg_bot]
        rw [hsum]
        refine EReal.ge_of_forall_gt_iff_ge.mp fun r _ ↦ ?_
        have ha0 : (((|r| + 1 : ℝ) : EReal) < dissipConj R_s U Ξ) := by
          rw [hst]; exact EReal.coe_lt_top _
        rw [dissipConj_apply, TauCeti.fenchelConjugate_apply, lt_iSup_iff] at ha0
        obtain ⟨V₀, hV₀⟩ := ha0
        rw [TauCeti.strongDualPairing_apply] at hV₀
        have hz0 : (0 : EReal) ≤ ((ζ 0 : ℝ) : EReal) - R_f w 0 := by
          simp [map_zero, hRf.zero_eq w]
        refine le_trans (EReal.coe_le_coe_iff.mpr (by linarith [le_abs_self r] : r ≤ |r| + 1)) ?_
        refine le_trans ?_ (hpair_le V₀ 0)
        simpa using add_le_add hV₀.le hz0
      · by_cases hft : dissipConj R_f w ζ = ⊤
        · rw [hft, EReal.add_top_of_ne_bot hf_bot]
          refine EReal.ge_of_forall_gt_iff_ge.mp fun r _ ↦ ?_
          have hb0 : (((|r| + 1 : ℝ) : EReal) < dissipConj R_f w ζ) := by
            rw [hft]; exact EReal.coe_lt_top _
          rw [dissipConj_apply, TauCeti.fenchelConjugate_apply, lt_iSup_iff] at hb0
          obtain ⟨z₀, hz₀⟩ := hb0
          rw [TauCeti.strongDualPairing_apply] at hz₀
          have hV0 : (0 : EReal) ≤ ((Ξ 0 : ℝ) : EReal) - R_s U 0 := by
            simp [map_zero, hRs.zero_eq U]
          refine le_trans
            (EReal.coe_le_coe_iff.mpr (by linarith [le_abs_self r] : r ≤ |r| + 1)) ?_
          refine le_trans ?_ (hpair_le 0 z₀)
          simpa using add_le_add hV0 hz₀.le
        · lift dissipConj R_s U Ξ to ℝ using ⟨hst, hf_bot⟩ with rs hrs
          lift dissipConj R_f w ζ to ℝ using ⟨hft, hg_bot⟩ with rf hrf
          have hbot_c : TauCeti.fenchelConjugate TauCeti.strongDualPairing
              (case2PrimalR R_s R_f P_s_port P_f_port (U, w)) (Ξ.coprod ζ) ≠ ⊥ :=
            ne_bot_of_le_ne_bot EReal.zero_ne_bot (by
              simpa [map_zero, hRs.zero_eq U, hRf.zero_eq w] using hpair_le 0 0)
          rcases eq_or_ne (TauCeti.fenchelConjugate TauCeti.strongDualPairing
              (case2PrimalR R_s R_f P_s_port P_f_port (U, w)) (Ξ.coprod ζ)) ⊤ with htop | htop
          · rw [htop]; exact le_top
          · lift TauCeti.fenchelConjugate TauCeti.strongDualPairing
                (case2PrimalR R_s R_f P_s_port P_f_port (U, w)) (Ξ.coprod ζ) to ℝ
              using ⟨htop, hbot_c⟩ with C hC
            rw [← EReal.coe_add, EReal.coe_le_coe_iff]
            refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            have ha : ((rs - ε / 2 : ℝ) : EReal) < dissipConj R_s U Ξ := by
              rw [← hrs, EReal.coe_lt_coe_iff]; linarith
            have hb : ((rf - ε / 2 : ℝ) : EReal) < dissipConj R_f w ζ := by
              rw [← hrf, EReal.coe_lt_coe_iff]; linarith
            rw [dissipConj_apply, TauCeti.fenchelConjugate_apply, lt_iSup_iff] at ha hb
            obtain ⟨V, hV⟩ := ha; obtain ⟨z, hz⟩ := hb
            rw [TauCeti.strongDualPairing_apply] at hV hz
            have hp := (add_le_add hV.le hz.le).trans (hpair_le V z)
            rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hp
            linarith
  · have hnot : ContinuousLinearMap.precomp ℝ P_f_port ζ -
        ContinuousLinearMap.precomp ℝ P_s_port Ξ ∉ ({0} : Set (StrongDual ℝ Y)) :=
      fun h ↦ hport (sub_eq_zero.mp h)
    rw [TauCeti.erealIndicator_of_notMem hnot,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hf_bot, hg_bot⟩), eq_top_iff]
    refine EReal.ge_of_forall_gt_iff_ge.mp fun r _ ↦ ?_
    have hdiff : ContinuousLinearMap.precomp ℝ P_f_port ζ -
        ContinuousLinearMap.precomp ℝ P_s_port Ξ ≠ 0 := sub_ne_zero.mpr hport
    have ⟨y, hy⟩ : ∃ y, (ContinuousLinearMap.precomp ℝ P_f_port ζ -
        ContinuousLinearMap.precomp ℝ P_s_port Ξ) y ≠ 0 :=
      by_contra fun h ↦ hdiff (ContinuousLinearMap.ext fun y ↦ not_not.mp fun hy ↦ h ⟨y, hy⟩)
    have hyval : ContinuousLinearMap.precomp ℝ P_f_port ζ y -
        ContinuousLinearMap.precomp ℝ P_s_port Ξ y ≠ 0 := by
      simpa using hy
    set c : ℝ := (|r| + 1) / (ζ (P_f_port y) - Ξ (P_s_port y))
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
      (case2PrimalR R_s R_f P_s_port P_f_port (U, w)) (-(c • P_s_port y), c • P_f_port y)
      (Ξ.coprod ζ)
    have hR0 : case2PrimalR R_s R_f P_s_port P_f_port (U, w)
        (-(c • P_s_port y), c • P_f_port y) = 0 := by
      refine le_antisymm ?_ (le_iInf fun y' ↦ add_nonneg (hRs.nonneg U _) (hRf.nonneg w _))
      have hi := iInf_le (fun y' : Y ↦ R_s U (-(c • P_s_port y) - P_s_port y') +
        R_f w (c • P_f_port y + P_f_port y')) (-c • y)
      simpa [map_smul, map_neg, hRs.zero_eq U, hRf.zero_eq w] using hi
    rw [hR0, sub_zero, TauCeti.strongDualPairing_apply, ContinuousLinearMap.coprod_apply,
      map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hsub
    have hcalc : -(c * Ξ (P_s_port y)) + c * ζ (P_f_port y) = |r| + 1 := by
      dsimp only [c]
      have hne : ζ (P_f_port y) - Ξ (P_s_port y) ≠ 0 := by
        simpa [ContinuousLinearMap.precomp_apply] using hyval
      field_simp [hne]; ring
    rw [hcalc] at hsub
    exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith [le_abs_self r])) hsub

/-- Splitting of the Case 2 gradient-flow inclusion (`\label{su:Case2Product}`, lines 1595–1604):
if `V - P_s_port y ∈ ∂ R_s^*(U, -DE_s U)`, `z + P_f_port y ∈ ∂ R_f^*(w, -De_f w)`, and
`P_f^* (-De_f w) = P_s^* (-DE_s U)`, then `(V, z)` belongs to the subdifferential of
`case2DualRStar`. -/
theorem case2_gradFlow_splitting {R_s : X_s → X_s → EReal} {R_f : X_f → X_f → EReal}
    (hRs : IsDissipPotential R_s) (hRf : IsDissipPotential R_f)
    (P_s_port : Y →L[ℝ] X_s) (P_f_port : Y →L[ℝ] X_f)
    (DE_s : X_s → StrongDual ℝ X_s) (De_f : X_f → StrongDual ℝ X_f)
    {U : X_s} {w : X_f} {V : X_s} {z : X_f} {y : Y}
    (hcompat : ContinuousLinearMap.precomp ℝ P_f_port (-De_f w) =
      ContinuousLinearMap.precomp ℝ P_s_port (-DE_s U))
    (hs : V - P_s_port y ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
      (dissipConj R_s U) (-DE_s U))
    (hf : z + P_f_port y ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
      (dissipConj R_f w) (-De_f w)) :
    (V, z) ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
      (fun ξ : StrongDual ℝ (X_s × X_f) ↦ case2DualRStar (dissipConj R_s) (dissipConj R_f)
        P_s_port P_f_port U w
        (ξ.comp (ContinuousLinearMap.inl ℝ X_s X_f))
        (ξ.comp (ContinuousLinearMap.inr ℝ X_s X_f)))
      ((-DE_s U).coprod (-De_f w)) := by
  have hs_ne := TauCeti.ne_top_of_mem_subdifferential _ hs
  have hf_ne := TauCeti.ne_top_of_mem_subdifferential _ hf
  have hmem0 : ContinuousLinearMap.precomp ℝ P_f_port (-De_f w) -
      ContinuousLinearMap.precomp ℝ P_s_port (-DE_s U) ∈ ({0} : Set (StrongDual ℝ Y)) :=
    sub_eq_zero.mpr hcompat
  have hinl : ((-DE_s U).coprod (-De_f w)).comp (ContinuousLinearMap.inl ℝ X_s X_f) = -DE_s U := by
    ext x; simp
  have hinr : ((-DE_s U).coprod (-De_f w)).comp (ContinuousLinearMap.inr ℝ X_s X_f) = -De_f w := by
    ext x; simp
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨?_, ?_, fun ξ' ↦ ?_⟩
  · rw [case2DualRStar_apply, hinl, hinr, TauCeti.erealIndicator_of_mem hmem0, add_zero]
    exact EReal.add_ne_bot_iff.mpr ⟨dissipConj_ne_bot hRs U _, dissipConj_ne_bot hRf w _⟩
  · rw [case2DualRStar_apply, hinl, hinr, TauCeti.erealIndicator_of_mem hmem0, add_zero]
    exact EReal.add_ne_top hs_ne hf_ne
  · set Ξ' := ξ'.comp (ContinuousLinearMap.inl ℝ X_s X_f)
    set ζ' := ξ'.comp (ContinuousLinearMap.inr ℝ X_s X_f)
    rw [case2DualRStar_apply, hinl, hinr, TauCeti.erealIndicator_of_mem hmem0, add_zero]
    by_cases hport : ContinuousLinearMap.precomp ℝ P_f_port ζ' =
        ContinuousLinearMap.precomp ℝ P_s_port Ξ'
    · have hmem' : ContinuousLinearMap.precomp ℝ P_f_port ζ' -
          ContinuousLinearMap.precomp ℝ P_s_port Ξ' ∈ ({0} : Set (StrongDual ℝ Y)) :=
        sub_eq_zero.mpr hport
      rw [case2DualRStar_apply, TauCeti.erealIndicator_of_mem hmem', add_zero]
      have h1 := TauCeti.add_le_of_mem_subdifferential TauCeti.strongDualPairing.flip hs Ξ'
      have h2 := TauCeti.add_le_of_mem_subdifferential TauCeti.strongDualPairing.flip hf ζ'
      have hpair :
          (TauCeti.strongDualPairing.flip (ξ' - (-DE_s U).coprod (-De_f w)) (V, z) : ℝ) =
            TauCeti.strongDualPairing.flip (Ξ' - -DE_s U) (V - P_s_port y) +
              TauCeti.strongDualPairing.flip (ζ' - -De_f w) (z + P_f_port y) := by
        simp only [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, sub_apply,
          ContinuousLinearMap.coprod_apply]
        have hξ' : ξ' (V, z) = Ξ' V + ζ' z := by
          have := congrArg (fun f : StrongDual ℝ (X_s × X_f) ↦ f (V, z))
            (ContinuousLinearMap.ext fun p ↦ by simp [Ξ', ζ'] : ξ' = Ξ'.coprod ζ')
          simpa using this
        have hpy1 : Ξ' (P_s_port y) = ζ' (P_f_port y) :=
          (congrArg (fun f : StrongDual ℝ Y ↦ f y) hport).symm
        have hpy2 : (-DE_s U) (P_s_port y) = (-De_f w) (P_f_port y) :=
          (congrArg (fun f : StrongDual ℝ Y ↦ f y) hcompat).symm
        rw [hξ', map_sub, map_sub, map_add, map_add]; linarith
      rw [hpair, EReal.coe_add]
      calc (dissipConj R_s U (-DE_s U) + dissipConj R_f w (-De_f w)) +
            (((TauCeti.strongDualPairing.flip (Ξ' - -DE_s U) (V - P_s_port y) : ℝ) : EReal) +
              ((TauCeti.strongDualPairing.flip (ζ' - -De_f w) (z + P_f_port y) : ℝ) : EReal))
          = (dissipConj R_s U (-DE_s U) +
              ((TauCeti.strongDualPairing.flip (Ξ' - -DE_s U) (V - P_s_port y) : ℝ) : EReal)) +
            (dissipConj R_f w (-De_f w) +
              ((TauCeti.strongDualPairing.flip (ζ' - -De_f w) (z + P_f_port y) : ℝ) : EReal)) := by
            rw [add_assoc, add_assoc,
              add_left_comm (dissipConj R_f w (-De_f w))
                ((TauCeti.strongDualPairing.flip (Ξ' - -DE_s U) (V - P_s_port y) : ℝ) : EReal)]
        _ ≤ dissipConj R_s U Ξ' + dissipConj R_f w ζ' := add_le_add h1 h2
    · have hnot' : ContinuousLinearMap.precomp ℝ P_f_port ζ' -
          ContinuousLinearMap.precomp ℝ P_s_port Ξ' ∉ ({0} : Set (StrongDual ℝ Y)) :=
        fun h ↦ hport (sub_eq_zero.mp h)
      rw [case2DualRStar_apply, TauCeti.erealIndicator_of_notMem hnot',
        EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
          ⟨dissipConj_ne_bot hRs U _, dissipConj_ne_bot hRf w _⟩)]
      exact le_top

/-- Additive effective B-function splitting `\eqref{eq:Case2.scrLeff}`:
`B_eff(U, Ξ) = B_{E, R_s}(U, Ξ) + B_red(U, Ξ)` where
`B_red(U, Ξ) = sup_{P_f w = P_s U} inf_{P_f^* ζ = P_s^* Ξ} B_{e, R_f}(w, ζ)`. -/
theorem case2_bFunEff_eq {R_s : X_s → X_s → EReal} {R_f : X_f → X_f → EReal}
    (hRs : IsDissipPotential R_s) (hRf : IsDissipPotential R_f)
    (P_s : X_s →L[ℝ] Y) (P_f : X_f →L[ℝ] Y)
    (P_s_port : Y →L[ℝ] X_s) (P_f_port : Y →L[ℝ] X_f)
    (DE_s : X_s → StrongDual ℝ X_s) (De_f : X_f → StrongDual ℝ X_f)
    (U : X_s) (Ξ : StrongDual ℝ X_s)
    (hfin_s : dissipConj R_s U (-DE_s U) ≠ ⊤) (hfin_sΞ : dissipConj R_s U Ξ ≠ ⊤)
    (hne : ({w : X_f | P_f w = P_s U}).Nonempty) :
    (⨆ w ∈ {w : X_f | P_f w = P_s U},
        ⨅ ζ ∈ {ζ : StrongDual ℝ X_f |
          ContinuousLinearMap.precomp ℝ P_f_port ζ = ContinuousLinearMap.precomp ℝ P_s_port Ξ},
          (dissipConj R_s U Ξ + dissipConj R_f w ζ -
            (dissipConj R_s U (-DE_s U) + dissipConj R_f w (-De_f w)))) =
      bFun R_s DE_s U Ξ +
        bFunRed R_f De_f P_f P_f_port (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ) := by
  lift dissipConj R_s U Ξ to ℝ using ⟨hfin_sΞ, dissipConj_ne_bot hRs U Ξ⟩ with a ha
  lift dissipConj R_s U (-DE_s U) to ℝ using ⟨hfin_s, dissipConj_ne_bot hRs U (-DE_s U)⟩ with b hb
  have hterm (w : X_f) (ζ : StrongDual ℝ X_f) :
      ((a : EReal) + dissipConj R_f w ζ) - ((b : EReal) + dissipConj R_f w (-De_f w)) =
        ((a - b : ℝ) : EReal) + bFun R_f De_f w ζ := by
    rw [bFun_apply]
    rcases eq_or_ne (dissipConj R_f w (-De_f w)) ⊤ with hft | hft
    · rw [hft, EReal.coe_add_top, EReal.sub_top, EReal.sub_top, ereal_coe_add_bot]
    · lift dissipConj R_f w (-De_f w) to ℝ using ⟨hft, dissipConj_ne_bot hRf w (-De_f w)⟩ with d hd
      rcases eq_or_ne (dissipConj R_f w ζ) ⊤ with hzt | hzt
      · rw [hzt, EReal.coe_add_top, EReal.top_sub_coe, ← EReal.coe_add, EReal.top_sub_coe,
          EReal.coe_add_top]
      · lift dissipConj R_f w ζ to ℝ using ⟨hzt, dissipConj_ne_bot hRf w ζ⟩ with c hc
        rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub,
          ← EReal.coe_add, EReal.coe_eq_coe_iff]
        ring
  have hba : bFun R_s DE_s U Ξ = ((a - b : ℝ) : EReal) := by
    rw [bFun_apply, ← ha, ← hb, ← EReal.coe_sub]
  rw [hba, bFunRed_apply]
  have hrew : (⨆ w ∈ {w : X_f | P_f w = P_s U},
      ⨅ ζ ∈ {ζ : StrongDual ℝ X_f |
        ContinuousLinearMap.precomp ℝ P_f_port ζ = ContinuousLinearMap.precomp ℝ P_s_port Ξ},
        ((a : EReal) + dissipConj R_f w ζ - ((b : EReal) + dissipConj R_f w (-De_f w)))) =
      ⨆ w ∈ {w : X_f | P_f w = P_s U},
        (((a - b : ℝ) : EReal) + ⨅ ζ ∈ {ζ : StrongDual ℝ X_f |
          ContinuousLinearMap.precomp ℝ P_f_port ζ = ContinuousLinearMap.precomp ℝ P_s_port Ξ},
            bFun R_f De_f w ζ) := by
    refine iSup_congr fun w ↦ iSup_congr fun _ ↦ ?_
    rw [← ereal_iInf_add_coe]
    exact iInf_congr fun ζ ↦ iInf_congr fun _ ↦ hterm w ζ
  exact hrew.trans (ereal_iSup_add_coe {w : X_f | P_f w = P_s U} _ (a - b) hne)

/-- Pushforward primal dissipation along `P_port : Y →L[ℝ] X`:
`(P_port_* R_Y0)(V) = inf { R_Y0 y | P_port y = V }`, whose Fenchel conjugate equals
`R_Y0^*(P_port^* Ξ)`. -/
@[expose] def pushPortDissip (R_Y0 : Y → EReal) (P_port : Y →L[ℝ] X_s) (V : X_s) : EReal :=
  ⨅ y ∈ {y : Y | P_port y = V}, R_Y0 y

theorem pushPortDissip_def (R_Y0 : Y → EReal) (P_port : Y →L[ℝ] X_s) (V : X_s) :
    pushPortDissip R_Y0 P_port V = ⨅ y ∈ {y : Y | P_port y = V}, R_Y0 y := rfl

@[simp, grind =]
theorem pushPortDissip_apply (R_Y0 : Y → EReal) (P_port : Y →L[ℝ] X_s) (V : X_s) :
    pushPortDissip R_Y0 P_port V = ⨅ y ∈ {y : Y | P_port y = V}, R_Y0 y := rfl

/-- Exact Fenchel conjugate of `pushPortDissip R_Y0 P_port` at `Ξ`: equals
`dissipConj (fun _ ↦ R_Y0) 0 (ContinuousLinearMap.precomp ℝ P_port Ξ)`. -/
theorem dissipConj_pushPortDissip {R_Y0 : Y → EReal}
    (hR0 : ∀ y, 0 ≤ R_Y0 y) (P_port : Y →L[ℝ] X_s) (u : X_s) (Ξ : StrongDual ℝ X_s) :
    dissipConj (fun _ ↦ pushPortDissip R_Y0 P_port) u Ξ =
      dissipConj (fun _ : Y ↦ R_Y0) 0 (ContinuousLinearMap.precomp ℝ P_port Ξ) := by
  rw [dissipConj_apply, dissipConj_apply]
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun V ↦ ?_
    rw [TauCeti.strongDualPairing_apply, pushPortDissip_apply]
    rcases eq_or_ne (⨅ y ∈ {y : Y | P_port y = V}, R_Y0 y) ⊤ with htop | htop
    · rw [htop, EReal.sub_top]; exact bot_le
    · have hbot : (⨅ y ∈ {y : Y | P_port y = V}, R_Y0 y) ≠ ⊥ :=
        ne_bot_of_le_ne_bot EReal.zero_ne_bot (le_iInf₂ fun y _ ↦ hR0 y)
      lift (⨅ y ∈ {y : Y | P_port y = V}, R_Y0 y) to ℝ using ⟨htop, hbot⟩ with m hm
      rcases eq_or_ne (TauCeti.fenchelConjugate TauCeti.strongDualPairing R_Y0
          (ContinuousLinearMap.precomp ℝ P_port Ξ)) ⊤ with hctop | hctop
      · rw [hctop]; exact le_top
      · have hcbot : TauCeti.fenchelConjugate TauCeti.strongDualPairing R_Y0
            (ContinuousLinearMap.precomp ℝ P_port Ξ) ≠ ⊥ := by
          obtain ⟨y₀, hy₀P, hlt⟩ :
              ∃ y, y ∈ {y : Y | P_port y = V} ∧ R_Y0 y < ((m + 1 : ℝ) : EReal) := by
            have hlt' : (⨅ y ∈ {y : Y | P_port y = V}, R_Y0 y) < ((m + 1 : ℝ) : EReal) := by
              rw [← hm, EReal.coe_lt_coe_iff]; exact lt_add_one m
            rw [iInf_lt_iff] at hlt'
            obtain ⟨y₀, hy₀⟩ := hlt'
            rw [iInf_lt_iff] at hy₀
            exact ⟨y₀, hy₀.1, hy₀.2⟩
          exact TauCeti.fenchelConjugate_ne_bot TauCeti.strongDualPairing
            (ne_top_of_lt hlt) _
        lift TauCeti.fenchelConjugate TauCeti.strongDualPairing R_Y0
            (ContinuousLinearMap.precomp ℝ P_port Ξ) to ℝ using ⟨hctop, hcbot⟩ with C hC
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hlt : (⨅ y ∈ {y : Y | P_port y = V}, R_Y0 y) < ((m + ε : ℝ) : EReal) := by
          rw [← hm, EReal.coe_lt_coe_iff]; linarith
        simp only [iInf_lt_iff] at hlt
        obtain ⟨y, hyP, hyR⟩ := hlt
        change P_port y = V at hyP
        have hy_top : R_Y0 y ≠ ⊤ := fun ht ↦ by rw [ht] at hyR; exact not_le_of_gt hyR le_top
        have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing R_Y0 y
          (ContinuousLinearMap.precomp ℝ P_port Ξ)
        rw [← hC, TauCeti.strongDualPairing_apply, ContinuousLinearMap.precomp_apply,
          ContinuousLinearMap.comp_apply, hyP] at hsub
        lift R_Y0 y to ℝ using ⟨hy_top, ne_bot_of_le_ne_bot EReal.zero_ne_bot (hR0 y)⟩ with ry
        rw [EReal.coe_lt_coe_iff] at hyR
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
        linarith
  · refine TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun y ↦ ?_
    rw [TauCeti.strongDualPairing_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.comp_apply]
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
      (pushPortDissip R_Y0 P_port) (P_port y) Ξ
    rw [TauCeti.strongDualPairing_apply] at hsub
    have hle : pushPortDissip R_Y0 P_port (P_port y) ≤ R_Y0 y :=
      iInf₂_le y (rfl : P_port y = P_port y)
    exact le_trans (EReal.sub_le_sub le_rfl hle) hsub

/-- Main Case 2 BER theorem (`\label{su:Case2Product}`, lines 1651–1668):
combining a slow dissipation potential `R_s` with the reduced port BER structure `(DE_Y, R_Y)` on
a reflexive space `X_s` produces an effective dissipation potential `R_eff` (given by the Fenchel
conjugate of `Ξ ↦ R_s^*(U, Ξ) + R_Y^*(P_s U, P_s_port^* Ξ)`) yielding a BER structure
`(DE_s, R_eff)` for `K_eff(U, Ξ) = B_{E, R_s}(U, Ξ) + B_red(U, Ξ)` whose dual coincides with
`(R_s(U) □ P_s_port_* R_Y(P_s U))^*`. When the infimal convolution is lower semicontinuous, `R_eff`
equals the infimal convolution itself. -/
theorem case2_hasBERStructure {R_s : X_s → X_s → EReal} {R_Y : Y → Y → EReal}
    (hXs : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X_s))
    (hRs : IsDissipPotential R_s) (hRY : IsDissipPotential R_Y)
    (P_s : X_s →L[ℝ] Y) (P_s_port : Y →L[ℝ] X_s)
    (DE_s : X_s → StrongDual ℝ X_s) (DE_Y : Y → StrongDual ℝ Y)
    (hcompat : ∀ U : X_s, ContinuousLinearMap.precomp ℝ P_s_port (DE_s U) = DE_Y (P_s U)) :
    let R_eff : X_s → X_s → EReal := fun U ↦
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (fun Ξ ↦
        dissipConj R_s U Ξ + dissipConj R_Y (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ))
    let K_eff : X_s → StrongDual ℝ X_s → EReal :=
      fun U Ξ ↦ bFun R_s DE_s U Ξ +
        bFun R_Y DE_Y (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ)
    IsDissipPotential R_eff ∧
      (∀ U Ξ, dissipConj R_eff U Ξ =
        dissipConj R_s U Ξ + dissipConj R_Y (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ)) ∧
      (∀ U Ξ, dissipConj (fun _ ↦ TauCeti.infimalConv (R_s U)
          (pushPortDissip (R_Y (P_s U)) P_s_port)) U Ξ = dissipConj R_eff U Ξ) ∧
      (∀ U Ξ, dissipConj R_s U (-DE_s U) ≠ ⊤ →
        dissipConj R_Y (P_s U) (-DE_Y (P_s U)) ≠ ⊤ →
        K_eff U Ξ = bFun R_eff DE_s U Ξ) ∧
      (∀ U, LowerSemicontinuous
          (TauCeti.infimalConv (R_s U) (pushPortDissip (R_Y (P_s U)) P_s_port)) →
        Convex ℝ {p : X_s × ℝ |
          pushPortDissip (R_Y (P_s U)) P_s_port p.1 ≤ (p.2 : EReal)} →
        R_eff U = TauCeti.infimalConv (R_s U) (pushPortDissip (R_Y (P_s U)) P_s_port)) := by
  intro R_eff K_eff
  let φ : X_s → StrongDual ℝ X_s → EReal := fun U Ξ ↦
    dissipConj R_s U Ξ + dissipConj R_Y (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ)
  have hφ_zero (U : X_s) : φ U 0 = 0 := by
    simp [φ, dissipConj_zero hRs U, dissipConj_zero hRY (P_s U)]
  have hφ_nonneg (U : X_s) (Ξ : StrongDual ℝ X_s) : 0 ≤ φ U Ξ :=
    add_nonneg (dissipConj_nonneg hRs U Ξ)
      (dissipConj_nonneg hRY (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ))
  have hφ_bot (U : X_s) (Ξ : StrongDual ℝ X_s) : φ U Ξ ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot (hφ_nonneg U Ξ)
  have hφ_conv (U : X_s) : Convex ℝ {p : StrongDual ℝ X_s × ℝ | φ U p.1 ≤ (p.2 : EReal)} := by
    refine convex_epigraph_add_real (dissipConj_ne_bot hRs U)
      (fun Ξ ↦ dissipConj_ne_bot hRY (P_s U) _) (dissipConj_convex_epigraph R_s U) ?_
    let L : StrongDual ℝ X_s × ℝ →ₗ[ℝ] StrongDual ℝ Y × ℝ :=
      (ContinuousLinearMap.precomp ℝ P_s_port).toLinearMap.prodMap LinearMap.id
    have heq : {p : StrongDual ℝ X_s × ℝ |
          dissipConj R_Y (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port p.1) ≤ (p.2 : EReal)} =
        L ⁻¹' {q : StrongDual ℝ Y × ℝ | dissipConj R_Y (P_s U) q.1 ≤ (q.2 : EReal)} := by
      ext ⟨Ξ, r⟩; rfl
    rw [heq]
    exact (dissipConj_convex_epigraph R_Y (P_s U)).linear_preimage L
  have hφ_lsc (U : X_s) : LowerSemicontinuous (φ U) :=
    (dissipConj_lowerSemicontinuous R_s U).add'
      ((dissipConj_lowerSemicontinuous R_Y (P_s U)).comp
        (ContinuousLinearMap.precomp ℝ P_s_port).continuous)
      (fun Ξ ↦ EReal.continuousAt_add (.inr (dissipConj_ne_bot hRY (P_s U) _))
        (.inl (dissipConj_ne_bot hRs U Ξ)))
  have hReff_dissip : IsDissipPotential R_eff := by
    refine ⟨fun U V ↦ ?_, fun U ↦ le_antisymm ?_ ?_, fun U ↦ ?_, fun U ↦ ?_⟩
    · have h0 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing.flip (φ U) 0 V
      simpa [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, hφ_zero U] using h0
    · refine TauCeti.fenchelConjugate_le TauCeti.strongDualPairing.flip fun Ξ ↦ ?_
      rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, map_zero, EReal.coe_zero,
        zero_sub]
      simpa [φ] using EReal.neg_le_neg_iff.mpr (hφ_nonneg U Ξ)
    · have h0 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing.flip (φ U) 0 0
      simpa [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, hφ_zero U] using h0
    · exact TauCeti.lowerSemicontinuous_fenchelConjugate TauCeti.strongDualPairing.flip
        (fun Ξ ↦ Ξ.continuous.congr fun x ↦ by
          rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply]) (φ U)
    · exact TauCeti.convex_epigraph_fenchelConjugate TauCeti.strongDualPairing.flip (φ U)
  have hB_rep : ∀ ℓ : StrongDual ℝ (StrongDual ℝ X_s),
      ∃ v : X_s, ∀ Ξ' : StrongDual ℝ X_s, TauCeti.strongDualPairing.flip Ξ' v = ℓ Ξ' :=
    fun ℓ ↦ let ⟨v, hv⟩ := hXs ℓ; ⟨v, fun Ξ' ↦ by
      rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, ← NormedSpace.dual_def]
      exact congrArg (fun f : StrongDual ℝ (StrongDual ℝ X_s) ↦ f Ξ') hv⟩
  have hconj_eq (U : X_s) (Ξ : StrongDual ℝ X_s) : dissipConj R_eff U Ξ = φ U Ξ := by
    rw [dissipConj_apply]
    exact congrFun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
      (B := TauCeti.strongDualPairing.flip) hB_rep (hφ_conv U) (hφ_lsc U) (hφ_bot U)) Ξ
  have hpush_bot (U : X_s) (V : X_s) : pushPortDissip (R_Y (P_s U)) P_s_port V ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot (le_iInf₂ fun y _ ↦ hRY.nonneg (P_s U) y)
  have hinf_eq (U : X_s) (Ξ : StrongDual ℝ X_s) :
      dissipConj (fun _ ↦ TauCeti.infimalConv (R_s U)
          (pushPortDissip (R_Y (P_s U)) P_s_port)) U Ξ = dissipConj R_eff U Ξ := by
    rw [dissipConj_apply,
      TauCeti.fenchelConjugate_infimalConv_of_ne_bot TauCeti.strongDualPairing
        (hRs.ne_bot U) (hpush_bot U),
      ← dissipConj_apply R_s U Ξ,
      ← dissipConj_apply (fun _ ↦ pushPortDissip (R_Y (P_s U)) P_s_port) U Ξ,
      dissipConj_pushPortDissip (hRY.nonneg (P_s U)) P_s_port U Ξ]
    exact (hconj_eq U Ξ).symm
  refine ⟨hReff_dissip, hconj_eq, hinf_eq, fun U Ξ hfs hfY ↦ ?_, fun U hlsc hconv ↦ ?_⟩
  · have hcompatU : ContinuousLinearMap.precomp ℝ P_s_port (-DE_s U) = -DE_Y (P_s U) := by
      rw [map_neg, hcompat U]
    change bFun R_s DE_s U Ξ + bFun R_Y DE_Y (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ) =
      bFun R_eff DE_s U Ξ
    rw [bFun_apply, bFun_apply, bFun_apply, hconj_eq U Ξ, hconj_eq U (-DE_s U)]
    dsimp only [φ]
    rw [hcompatU]
    lift dissipConj R_s U (-DE_s U) to ℝ using ⟨hfs, dissipConj_ne_bot hRs U (-DE_s U)⟩ with bs
    lift dissipConj R_Y (P_s U) (-DE_Y (P_s U)) to ℝ using
      ⟨hfY, dissipConj_ne_bot hRY (P_s U) (-DE_Y (P_s U))⟩ with by_val
    rcases eq_or_ne (dissipConj R_s U Ξ) ⊤ with hst | hst <;>
      rcases eq_or_ne (dissipConj R_Y (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ)) ⊤ with
        hYt | hYt
    · rw [hst, hYt, EReal.top_add_top, ← EReal.coe_add]
      simp only [EReal.top_sub_coe, EReal.top_add_top]
    · rw [hst, EReal.top_add_of_ne_bot (dissipConj_ne_bot hRY _ _), ← EReal.coe_add,
        EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_add_of_ne_bot (by
          lift dissipConj R_Y (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ) to ℝ using
            ⟨hYt, dissipConj_ne_bot hRY _ _⟩ with yv
          rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _)]
    · rw [hYt, EReal.add_top_of_ne_bot (dissipConj_ne_bot hRs _ _), ← EReal.coe_add,
        EReal.top_sub_coe, EReal.top_sub_coe, EReal.add_top_of_ne_bot (by
          lift dissipConj R_s U Ξ to ℝ using ⟨hst, dissipConj_ne_bot hRs _ _⟩ with sv
          rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _)]
    · lift dissipConj R_s U Ξ to ℝ using ⟨hst, dissipConj_ne_bot hRs U Ξ⟩ with sv
      lift dissipConj R_Y (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ) to ℝ using
        ⟨hYt, dissipConj_ne_bot hRY (P_s U) _⟩ with yv
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub,
        ← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring
  · have hrew : (fun Ξ : StrongDual ℝ X_s ↦
        dissipConj R_s U Ξ + dissipConj R_Y (P_s U) (ContinuousLinearMap.precomp ℝ P_s_port Ξ)) =
        TauCeti.fenchelConjugate TauCeti.strongDualPairing
          (TauCeti.infimalConv (R_s U) (pushPortDissip (R_Y (P_s U)) P_s_port)) := by
      ext Ξ
      have hi := hinf_eq U Ξ
      rw [dissipConj_apply, hconj_eq U Ξ] at hi
      exact hi.symm
    change TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip _ = _
    rw [hrew]
    refine TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
      (fun ℓ ↦ ⟨ℓ, fun x ↦ TauCeti.strongDualPairing_apply x ℓ⟩)
      (TauCeti.convex_epigraph_infimalConv (hRs.ne_bot U) (hpush_bot U) (hRs.convex_epigraph U)
        hconv) hlsc fun V ↦ ne_bot_of_le_ne_bot EReal.zero_ne_bot ?_
    exact TauCeti.le_infimalConv_iff.mpr fun y ↦
      add_nonneg (hRs.nonneg U y) (le_iInf₂ fun z _ ↦ hRY.nonneg (P_s U) z)

/-- Fréchet derivative of the Case 2 effective dual dissipation potential
`Ξ ↦ R_s^*(U, Ξ) + R_Y^*(P_s U, P_s_port^* Ξ)` at `-DE_s(U)`:
if `R_s^*(U, ·)` has Fréchet derivative `v_s` at `-DE_s(U)` and `R_Y^*(P_s U, ·)` has
Fréchet derivative `V ∈ Y` at `-P_s_port^* DE_s(U)`, then the sum has derivative
`v_s + P_s_port V` (`\label{su:Case2Product}`, lines 1672–1680). -/
theorem case2_effGradFlow_flux_hasFDerivAt
    {R_s_star : StrongDual ℝ X_s → ℝ} {R_Y_star : StrongDual ℝ Y → ℝ}
    (P_s_port : Y →L[ℝ] X_s) {DE_s_U : StrongDual ℝ X_s} {v_s : X_s} {V : Y}
    (hs : HasFDerivAt R_s_star (NormedSpace.inclusionInDoubleDual ℝ X_s v_s) (-DE_s_U))
    (hY : HasFDerivAt R_Y_star (NormedSpace.inclusionInDoubleDual ℝ Y V)
      (-(ContinuousLinearMap.precomp ℝ P_s_port DE_s_U))) :
    HasFDerivAt (fun Ξ : StrongDual ℝ X_s ↦
        R_s_star Ξ + R_Y_star (ContinuousLinearMap.precomp ℝ P_s_port Ξ))
      (NormedSpace.inclusionInDoubleDual ℝ X_s (v_s + P_s_port V)) (-DE_s_U) := by
  have hcomp := (hY.comp (-DE_s_U) (ContinuousLinearMap.precomp ℝ P_s_port).hasFDerivAt)
  have hsum := hs.add hcomp
  refine hsum.congr_fderiv ?_
  ext Ξ
  simp only [add_apply, ContinuousLinearMap.comp_apply, NormedSpace.dual_def,
    ContinuousLinearMap.precomp_apply, map_add]

end Case2Product

end Papers.arxiv_2303_07175

