module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Xuemei Liu, "An Inexact
   Deflected Subgradient Algorithm in Infinite Dimensional spaces", arXiv:2302.02072,
   https://arxiv.org/abs/2302.02072v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02072.StrongDuality

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Primal–Dual Solution Sets and Weakly Compact Lagrangian Level Sets

This module formalizes Theorem 3.2 from Section 3.2 of Regina S. Burachik and Xuemei Liu, *"An
Inexact Deflected Subgradient Algorithm in Infinite Dimensional spaces"* (`arXiv:2302.02072v1`),
under standard Lean axioms, establishing existence of primal solutions, dual cone properties of
$T$ and $\tilde T(s)$, weak compactness of the Lagrangian sublevel sets
$\mathrm{lev}_{\Phi_{(w, c)}}(s)$, and attainment of $q(w, c)$ under both coercive and
conditionally coercive augmenting functions.

## Main declarations

* Cone-shaped dual regions and primal solution existence: `dualConeRegion`, `condDualConeRegion`,
  `primalSolSet_nonempty_and_primalValue_finite`, `dualFun_ge_of_mem_dualConeRegion`,
  `bot_lt_dualFun_of_mem_dualConeRegion`, `dualConeRegion_subset_dualSolSet`.
* Weakly compact Lagrangian level sets and dual attainment: `sublevelSet_augLagPhi_nonempty`,
  `condDualConeRegion_subset_dualConeRegion`,
  `isWeaklyCompact_sublevelSet_augLagPhi_of_condCoercive`,
  `isWeaklyCompact_sublevelSet_augLagPhi_of_coercive`.

## Source correspondence

* `main.tex`, `\label{th:compact_level_set_Lagrangian}`
  (Theorem 3.2): `dualConeRegion`, `condDualConeRegion`,
  `primalSolSet_nonempty_and_primalValue_finite`, `dualFun_ge_of_mem_dualConeRegion`,
  `bot_lt_dualFun_of_mem_dualConeRegion`, `dualConeRegion_subset_dualSolSet`,
  `sublevelSet_augLagPhi_nonempty`, `condDualConeRegion_subset_dualConeRegion`,
  `isWeaklyCompact_sublevelSet_augLagPhi_of_condCoercive`,
  `isWeaklyCompact_sublevelSet_augLagPhi_of_coercive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_02072

open Bornology Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace

private lemma ereal_ne_bot_of_nonneg {x : EReal} (hx : 0 ≤ x) : x ≠ ⊥ :=
  (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa only [EReal.coe_zero] using hx)).ne'

/-! ### 1. Cone-shaped dual regions and primal solution existence -/

section CompactLevelSetDefs

/-- The cone-shaped dual region $T = \{(w, c) \in H \times \mathbb{R}_+ :
\hat c + \|w - \hat y\| < c\}$ anchored at $(\hat y, \hat c)$. -/
def dualConeRegion {H : Type*} [SeminormedAddCommGroup H] (yhat : H) (chat : ℝ) : Set (H × ℝ) :=
  {p : H × ℝ | 0 ≤ p.2 ∧ chat + ‖p.1 - yhat‖ < p.2}

/-- Definitional equality for `dualConeRegion`. -/
theorem dualConeRegion_def {H : Type*} [SeminormedAddCommGroup H] (yhat : H) (chat : ℝ) :
    dualConeRegion yhat chat = {p : H × ℝ | 0 ≤ p.2 ∧ chat + ‖p.1 - yhat‖ < p.2} := by rfl

@[simp, grind =]
theorem mem_dualConeRegion_iff {H : Type*} [SeminormedAddCommGroup H]
    {yhat : H} {chat : ℝ} {p : H × ℝ} :
    p ∈ dualConeRegion yhat chat ↔ 0 ≤ p.2 ∧ chat + ‖p.1 - yhat‖ < p.2 := Iff.rfl

/-- The shifted cone-shaped dual region $\tilde T(s) = \{(w, c) \in H \times \mathbb{R}_+ :
\hat c + \frac{s - q(\hat y, \hat c)}{K_\sigma} + \|w - \hat y\| < c\}$. -/
noncomputable def condDualConeRegion {X H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (Kσ : ℝ)
    (yhat : H) (chat s : ℝ) : Set (H × ℝ) :=
  {p : H × ℝ | 0 ≤ p.2 ∧ chat + (s - (dualFun f A σ yhat chat).toReal) / Kσ + ‖p.1 - yhat‖ < p.2}

/-- Definitional equality for `condDualConeRegion`. -/
theorem condDualConeRegion_def {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) (σ : H → EReal) (Kσ : ℝ) (yhat : H) (chat s : ℝ) :
    condDualConeRegion f A σ Kσ yhat chat s = {p : H × ℝ | 0 ≤ p.2 ∧
      chat + (s - (dualFun f A σ yhat chat).toReal) / Kσ + ‖p.1 - yhat‖ < p.2} := by rfl

@[simp, grind =]
theorem mem_condDualConeRegion_iff {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} {A : H → H} {σ : H → EReal} {Kσ : ℝ}
    {yhat : H} {chat s : ℝ} {p : H × ℝ} : p ∈ condDualConeRegion f A σ Kσ yhat chat s ↔
      0 ≤ p.2 ∧ chat + (s - (dualFun f A σ yhat chat).toReal) / Kσ + ‖p.1 - yhat‖ < p.2 := Iff.rfl

private lemma exists_eq_iInf_of_isWeaklyCompact_sublevelSet {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {g : E → EReal} (hg_bot : ∀ x, ⊥ < g x)
    (hg_lsc : IsWeakLsc g) {α : ℝ} (hL_ne : (sublevelSet g α).Nonempty)
    (hL_wc : IsWeaklyCompact (sublevelSet g α)) :
    ∃ x₀ ∈ sublevelSet g α, (⨅ x : E, g x) = g x₀ ∧ g x₀ ≠ ⊥ ∧ g x₀ ≠ ⊤ := by
  obtain ⟨x₁, hx₁_L⟩ := hL_ne
  let ψ : WeakSpace ℝ E → EReal := fun q ↦ g ((toWeakSpace ℝ E).symm q)
  have hx₁_dom : toWeakSpace ℝ E x₁ ∈ effectiveDomain ψ :=
    mem_effectiveDomain_iff.mpr (by simpa [ψ] using sublevelSet_subset_effectiveDomain g α hx₁_L)
  have hψ_prop : IsProper ψ :=
    isProper_iff.mpr ⟨fun q ↦ hg_bot ((toWeakSpace ℝ E).symm q), ⟨_, hx₁_dom⟩⟩
  obtain ⟨_, ⟨_, ⟨x₀, hx₀_L, rfl⟩, hmin, hbot, htop⟩⟩ :=
    exists_isMinOn_and_bddBelow_of_isCompact hψ_prop (isWeakLsc_iff.mp hg_lsc)
      (isWeaklyCompact_iff.mp hL_wc) ⟨_, hx₁_dom, mem_image_of_mem _ hx₁_L⟩
  have hx₀_le : ∀ x : E, g x₀ ≤ g x := fun x ↦ by
    by_cases hxL : x ∈ sublevelSet g α
    · simpa [ψ] using isMinOn_iff.mp hmin (toWeakSpace ℝ E x) (mem_image_of_mem _ hxL)
    · exact (mem_sublevelSet_iff.mp hx₀_L).trans
        (not_le.mp (mt (mem_sublevelSet_iff (g := g)).mpr hxL)).le
  exact ⟨x₀, hx₀_L, le_antisymm (iInf_le g x₀) (le_iInf hx₀_le),
    by simpa [ψ] using hbot, by simpa [ψ] using htop⟩

/-- Under `IsProperWeakLsc φ` and `IsLevelWeaklyCompact φ`, $S(P)$ is nonempty and $M_P \in
\mathbb{R}$. -/
theorem primalSolSet_nonempty_and_primalValue_finite {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} (hH0 : IsProperWeakLsc φ) (hH1 : IsLevelWeaklyCompact φ) :
    (primalSolSet φ).Nonempty ∧ primalValue φ ≠ ⊥ ∧ primalValue φ ≠ ⊤ := by
  rcases isProperWeakLsc_iff.mp hH0 with ⟨hφ_prop, hφ_lsc⟩
  rcases isProper_iff.mp hφ_prop with ⟨hφ_bot, ⟨x₁, hx₁_dom⟩⟩
  lift φ x₁ to ℝ using ⟨(mem_effectiveDomain_iff.mp hx₁_dom).ne, (hφ_bot x₁).ne'⟩ with a₁ ha₁
  obtain ⟨x₀, _, hmp_eq, hbot, htop⟩ := exists_eq_iInf_of_isWeaklyCompact_sublevelSet hφ_bot
    hφ_lsc ⟨x₁, mem_sublevelSet_iff.mpr (by rw [← ha₁])⟩ (isLevelWeaklyCompact_iff.mp hH1 a₁)
  rw [← primalValue_eq_iInf] at hmp_eq
  exact ⟨⟨x₀, mem_primalSolSet_iff.mpr hmp_eq.symm⟩, hmp_eq ▸ hbot, hmp_eq ▸ htop⟩

end CompactLevelSetDefs

section DualConeProperties

variable {X H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma augLagTerm_add_cone_le {f : X × H → EReal} (x : X) (z : H) (hf_bot : f (x, z) ≠ ⊥)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hσ_nn : 0 ≤ σ z)
    {yhat w : H} {chat c : ℝ} (hchat : 0 ≤ chat) (hwc : (w, c) ∈ dualConeRegion yhat chat) :
    augLagTerm f A σ x yhat chat z + ((c - chat - ‖w - yhat‖ : ℝ) : EReal) * σ z ≤
      augLagTerm f A σ x w c z := by
  rcases mem_dualConeRegion_iff.mp hwc with ⟨_, hlt⟩
  have hc_pos : 0 < c := by linarith [norm_nonneg (w - yhat)]
  by_cases hfx_top : f (x, z) = ⊤
  · rw [augLagTerm_apply f A σ x w c z, hfx_top, EReal.top_sub_coe, EReal.top_add_of_ne_bot
      (ereal_ne_bot_of_nonneg (EReal.mul_nonneg (EReal.coe_nonneg.mpr hc_pos.le) hσ_nn))]
    exact le_top
  lift f (x, z) to ℝ using ⟨hfx_top, hf_bot⟩ with fx hfx
  by_cases hσ_top : σ z = ⊤
  · rw [augLagTerm_apply f A σ x w c z, ← hfx, hσ_top, EReal.coe_mul_top_of_pos hc_pos,
      ← EReal.coe_sub, EReal.coe_add_top]
    exact le_top
  lift σ z to ℝ using ⟨hσ_top, ereal_ne_bot_of_nonneg hσ_nn⟩ with sz hsz
  have hAz_le : ‖A z‖ ≤ sz :=
    EReal.coe_le_coe_iff.mp (by rw [hsz]; exact isNormBoundedBy_iff.mp hA0 z)
  have hcs : -(sz * ‖w - yhat‖) ≤ inner ℝ (A z) (yhat - w) := by
    have h2 : |inner ℝ (A z) (yhat - w)| ≤ sz * ‖w - yhat‖ :=
      (abs_real_inner_le_norm (A z) (yhat - w)).trans
        (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hAz_le (norm_nonneg _))
    linarith [neg_abs_le (inner ℝ (A z) (yhat - w))]
  simp only [augLagTerm_apply, ← hfx, ← hsz, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add,
    EReal.coe_le_coe_iff, inner_sub_right] at hcs ⊢
  linarith

/-- Lower bound $q(\hat y, \hat c) \le q(w, c)$ on $T = \mathrm{dualConeRegion}(\hat y, \hat c)$. -/
theorem dualFun_ge_of_mem_dualConeRegion {f : X × H → EReal} (hf_bot : ∀ p, f p ≠ ⊥)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ z, 0 ≤ σ z)
    {yhat w : H} {chat c : ℝ} (hchat : 0 ≤ chat) (hwc : (w, c) ∈ dualConeRegion yhat chat) :
    dualFun f A σ yhat chat ≤ dualFun f A σ w c := by
  rw [dualFun_eq_iInf_prod f A σ w c]
  refine le_iInf fun ⟨x, z⟩ ↦ ?_
  have hlt := (mem_dualConeRegion_iff.mp hwc).2
  have hmul_nn : (0 : EReal) ≤ ((c - chat - ‖w - yhat‖ : ℝ) : EReal) * σ z :=
    EReal.mul_nonneg (EReal.coe_nonneg.mpr (by linarith)) (hσ_nn z)
  have hstep : augLagTerm f A σ x yhat chat z ≤
      augLagTerm f A σ x yhat chat z + ((c - chat - ‖w - yhat‖ : ℝ) : EReal) * σ z := by
    simpa only [add_zero] using add_le_add_right hmul_nn (augLagTerm f A σ x yhat chat z)
  exact (dualFun_le_augLagTerm f A σ x yhat chat z).trans
    (hstep.trans (augLagTerm_add_cone_le x z (hf_bot (x, z)) hA0 (hσ_nn z) hchat hwc))

/-- Domain inclusion $q(w, c) > -\infty$ for $(w, c) \in \mathrm{dualConeRegion}(\hat y, \hat c)$.
-/
theorem bot_lt_dualFun_of_mem_dualConeRegion {f : X × H → EReal} (hf_bot : ∀ p, f p ≠ ⊥)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ z, 0 ≤ σ z)
    {yhat w : H} {chat c : ℝ} (hchat : 0 ≤ chat) (hqhat : ⊥ < dualFun f A σ yhat chat)
    (hwc : (w, c) ∈ dualConeRegion yhat chat) : ⊥ < dualFun f A σ w c :=
  hqhat.trans_le (dualFun_ge_of_mem_dualConeRegion hf_bot hA0 hσ_nn hchat hwc)

/-- If $(\hat y, \hat c) \in S(D)$, then $\mathrm{dualConeRegion}(\hat y, \hat c) \subseteq S(D)$.
-/
theorem dualConeRegion_subset_dualSolSet {f : X × H → EReal} (hf_bot : ∀ p, f p ≠ ⊥)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ z, 0 ≤ σ z)
    {yhat : H} {chat : ℝ} (hsol : (yhat, chat) ∈ dualSolSet (dualFun f A σ)) :
    dualConeRegion yhat chat ⊆ dualSolSet (dualFun f A σ) := by
  rintro ⟨w, c⟩ hwc
  rcases mem_dualSolSet_iff.mp hsol with ⟨hchat, heq⟩
  have hc : 0 ≤ c := (mem_dualConeRegion_iff.mp hwc).1
  refine mem_dualSolSet_iff.mpr ⟨hc, le_antisymm (le_dualValue _ w hc) ?_⟩
  rw [← heq]; exact dualFun_ge_of_mem_dualConeRegion hf_bot hA0 hσ_nn hchat hwc

end DualConeProperties

/-! ### 2. Weakly compact Lagrangian level sets and dual attainment -/

section CompactLevelSetTheorems

private lemma dualFun_coe_toReal_and_le {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hσ0 : σ 0 = 0)
    {yhat : H} {chat : ℝ} (hqhat : ⊥ < dualFun f A σ yhat chat)
    {s : ℝ} (hs : primalValue φ ≤ (s : EReal)) :
    ((dualFun f A σ yhat chat).toReal : EReal) = dualFun f A σ yhat chat ∧
      (dualFun f A σ yhat chat).toReal ≤ s := by
  have hq_le_s : dualFun f A σ yhat chat ≤ (s : EReal) :=
    (dualFun_le_primalValue hparam hA0 hσ0 yhat chat).trans hs
  have hcoe : ((dualFun f A σ yhat chat).toReal : EReal) = dualFun f A σ yhat chat :=
    EReal.coe_toReal (lt_of_le_of_lt hq_le_s (EReal.coe_lt_top s)).ne hqhat.ne'
  exact ⟨hcoe, EReal.coe_le_coe_iff.mp (hcoe ▸ hq_le_s)⟩

/-- Nonemptiness of $\mathrm{lev}_{\Phi_{(w, c)}}(s)$ for every $s \ge M_P$. -/
theorem sublevelSet_augLagPhi_nonempty {X H : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH1 : IsLevelWeaklyCompact φ)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hσ0 : σ 0 = 0)
    (w : H) (c : ℝ) {s : ℝ} (hs : primalValue φ ≤ (s : EReal)) :
    (sublevelSet (augLagPhi f A σ w c) s).Nonempty := by
  obtain ⟨⟨xstar, hxstar⟩, _, _⟩ := primalSolSet_nonempty_and_primalValue_finite hH0 hH1
  refine ⟨(xstar, 0), mem_sublevelSet_iff.mpr ?_⟩
  rw [augLagPhi_apply, augLagTerm_apply, hparam.apply_zero xstar, hA0.map_zero hσ0,
    inner_zero_left, EReal.coe_zero, sub_zero, hσ0, mul_zero, add_zero,
    mem_primalSolSet_iff.mp hxstar]
  exact hs

/-- Inclusion $\tilde T(s) \subseteq T$ for $s \ge M_P$ under `IsAugmentingCondCoercive σ Kσ`. -/
theorem condDualConeRegion_subset_dualConeRegion {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    {A : H → H} {σ : H → EReal} {Kσ : ℝ} (hA0 : IsNormBoundedBy A σ)
    (hσ : IsAugmentingCondCoercive σ Kσ) {yhat : H} {chat : ℝ}
    (hqhat : ⊥ < dualFun f A σ yhat chat) {s : ℝ} (hs : primalValue φ ≤ (s : EReal)) :
    condDualConeRegion f A σ Kσ yhat chat s ⊆ dualConeRegion yhat chat := by
  rintro ⟨w, c⟩ hwc
  rcases isAugmentingCondCoercive_iff.mp hσ with ⟨_, _, hKσ, _, hσ_zero⟩
  have hle := (dualFun_coe_toReal_and_le hparam hA0 (isZeroUniqueMinimizer_iff.mp hσ_zero).1
    hqhat hs).2
  rcases mem_condDualConeRegion_iff.mp hwc with ⟨hc, hlt⟩
  exact mem_dualConeRegion_iff.mpr ⟨hc, by linarith [div_nonneg (sub_nonneg.mpr hle) hKσ.le]⟩

private lemma isWeakLsc_augLagPhi {X H : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} (hf_lsc : IsWeakLsc f) {A : H → H} (hA1 : IsInnerWeakUsc A)
    {σ : H → EReal} (hσ_lsc : IsWeakLsc σ) (w : H) {c : ℝ} (hc : 0 ≤ c) :
    IsWeakLsc (augLagPhi f A σ w c) := by
  have hsnd : IsWeakWeakContinuous (fun p : X × H ↦ p.2) :=
    isWeakWeakContinuous_clm (ContinuousLinearMap.snd ℝ X H)
  have heq : augLagPhi f A σ w c =
      fun p : X × H ↦ (f p + -((inner ℝ (A p.2) w : ℝ) : EReal)) + (c : EReal) * σ p.2 := by
    ext p; simp [sub_eq_add_neg]
  rw [heq]
  exact (hf_lsc.add ((hA1.isWeakLsc_neg_inner w).comp_isWeakWeakContinuous hsnd)).add
    ((hσ_lsc.const_mul_of_nonneg hc).comp_isWeakWeakContinuous hsnd)

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Weak compactness of $\mathrm{lev}_{\Phi_{(w, c)}}(s)$ and attainment of $q(w, c)$ on
$\tilde T(s)$ under conditional coercivity.** -/
theorem isWeaklyCompact_sublevelSet_augLagPhi_of_condCoercive
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH1 : IsLevelWeaklyCompact φ) (hH2 : IsProperWeakLevelCompact f)
    {A : H → H} {σ : H → EReal} {Kσ : ℝ} (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A)
    (hσ : IsAugmentingCondCoercive σ Kσ) {yhat : H} {chat : ℝ} (hchat : 0 ≤ chat)
    (hqhat : ⊥ < dualFun f A σ yhat chat) {s : ℝ} (hs : primalValue φ ≤ (s : EReal))
    {w : H} {c : ℝ} (hwc : (w, c) ∈ condDualConeRegion f A σ Kσ yhat chat s) :
    IsWeaklyCompact (sublevelSet (augLagPhi f A σ w c) s) ∧
      ∃ (xtilde : X) (ztilde : H),
        dualFun f A σ w c = augLagTerm f A σ xtilde w c ztilde ∧
          dualFun f A σ w c ≠ ⊥ ∧ dualFun f A σ w c ≠ ⊤ := by
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  rcases isProperWeakLevelCompact_iff.mp hH2 with ⟨hf_prop, hf_lsc, hf_wlc⟩
  rcases isAugmentingCondCoercive_iff.mp hσ with ⟨_, hσ_lsc, hKσ, hσ_bdd, hσ_zero⟩
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ_zero).1
  have hσ_nn : ∀ z, 0 ≤ σ z := hσ_zero.nonneg
  have hwc_T : (w, c) ∈ dualConeRegion yhat chat :=
    condDualConeRegion_subset_dualConeRegion hparam hA0 hσ hqhat hs hwc
  rcases mem_dualConeRegion_iff.mp hwc_T with ⟨hc, hcone⟩
  let δ : ℝ := c - chat - ‖w - yhat‖
  have hδ_pos : 0 < δ := by linarith
  let qhat : ℝ := (dualFun f A σ yhat chat).toReal
  have hqhat_coe : (qhat : EReal) = dualFun f A σ yhat chat :=
    (dualFun_coe_toReal_and_le hparam hA0 hσ0 hqhat hs).1
  let Mc : ℝ := (s - qhat) / δ
  have hMc_lt_Kσ : Mc < Kσ := by
    have hdiv_lt : (s - qhat) / Kσ < δ := by linarith [(mem_condDualConeRegion_iff.mp hwc).2]
    exact (div_lt_iff₀ hδ_pos).mpr (((div_lt_iff₀ hKσ).mp hdiv_lt).trans_eq (mul_comm _ _))
  let L : Set (X × H) := sublevelSet (augLagPhi f A σ w c) s
  have hΦ_lsc : IsWeakLsc (augLagPhi f A σ w c) := isWeakLsc_augLagPhi hf_lsc hA1 hσ_lsc w hc
  have hL_wc : IsWeaklyCompact L := by
    rw [isWeaklyCompact_iff_isWeaklySeqCompact, isWeaklySeqCompact_iff_subseq]
    intro u hu
    let xk : ℕ → X := fun k ↦ (u k).1
    let zk : ℕ → H := fun k ↦ (u k).2
    have hu_le : ∀ k, augLagTerm f A σ (xk k) w c (zk k) ≤ (s : EReal) := fun k ↦ by
      simpa only [augLagPhi_apply] using (mem_sublevelSet_iff (g := augLagPhi f A σ w c)).mp (hu k)
    have hzk_Mc : ∀ k : ℕ, σ (zk k) ≠ ⊤ ∧ σ (zk k) ≠ ⊥ ∧ (σ (zk k)).toReal ≤ Mc := fun k ↦ by
      have h1_le : (qhat : EReal) + (δ : EReal) * σ (zk k) ≤
          augLagTerm f A σ (xk k) yhat chat (zk k) + (δ : EReal) * σ (zk k) := by
        rw [hqhat_coe]
        exact add_le_add_left (dualFun_le_augLagTerm f A σ (xk k) yhat chat (zk k)) _
      have hk_le : (qhat : EReal) + (δ : EReal) * σ (zk k) ≤ (s : EReal) :=
        h1_le.trans ((augLagTerm_add_cone_le (xk k) (zk k) (hf_prop.ne_bot _) hA0 (hσ_nn _)
          hchat hwc_T).trans (hu_le k))
      have hs_top : σ (zk k) ≠ ⊤ := fun ht ↦ by
        rw [ht, EReal.coe_mul_top_of_pos hδ_pos, EReal.coe_add_top] at hk_le
        exact not_lt_of_ge hk_le (EReal.coe_lt_top s)
      have hs_bot : σ (zk k) ≠ ⊥ := ereal_ne_bot_of_nonneg (hσ_nn (zk k))
      have hreal : qhat + δ * (σ (zk k)).toReal ≤ s := by
        rwa [← EReal.coe_toReal hs_top hs_bot, ← EReal.coe_mul, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hk_le
      exact ⟨hs_top, hs_bot, (le_div_iff₀ hδ_pos).mpr (by linarith)⟩
    have hzk_bdd : IsBounded (range zk) := hσ_bdd.subset (range_subset_iff.mpr fun k ↦ by
      rw [mem_sublevelSet_iff, ← EReal.coe_toReal (hzk_Mc k).1 (hzk_Mc k).2.1]
      exact EReal.coe_le_coe_iff.mpr ((hzk_Mc k).2.2.trans hMc_lt_Kσ.le))
    obtain ⟨zbar, τ, hτ, hzk_lim⟩ := exists_weakly_convergent_subseq_of_isBounded hrefl hzk_bdd
    let αtilde : ℝ := s + ‖w‖ * Mc
    have hfxk_le : ∀ k : ℕ, f (xk k, zk k) ≤ (αtilde : EReal) := fun k ↦ by
      have hterm_le := hu_le k
      let szk : ℝ := (σ (zk k)).toReal
      have hσ_coe : (szk : EReal) = σ (zk k) := EReal.coe_toReal (hzk_Mc k).1 (hzk_Mc k).2.1
      have hfx_top : f (xk k, zk k) ≠ ⊤ := fun hf ↦ by
        rw [augLagTerm_apply, hf, ← hσ_coe, ← EReal.coe_mul, EReal.top_sub_coe,
          EReal.top_add_coe] at hterm_le
        exact not_lt_of_ge hterm_le (EReal.coe_lt_top s)
      lift f (xk k, zk k) to ℝ using ⟨hfx_top, hf_prop.ne_bot _⟩ with fxk hfxk
      rw [EReal.coe_le_coe_iff]
      rw [augLagTerm_apply, ← hfxk, ← hσ_coe, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hterm_le
      have hAz_le : ‖A (zk k)‖ ≤ szk :=
        EReal.coe_le_coe_iff.mp (by rw [hσ_coe]; exact isNormBoundedBy_iff.mp hA0 (zk k))
      have hsz_nn : 0 ≤ szk := EReal.coe_nonneg.mp (by rw [hσ_coe]; exact hσ_nn (zk k))
      have hcs : inner ℝ (A (zk k)) w ≤ ‖w‖ * Mc :=
        (real_inner_le_norm (A (zk k)) w).trans
          ((mul_le_mul_of_nonneg_right (hAz_le.trans (hzk_Mc k).2.2) (norm_nonneg w)).trans_eq
            (mul_comm _ _))
      linarith [mul_nonneg hc hsz_nn]
    obtain ⟨U, B, hU_open, hzbar_U, hB_wc, hUB⟩ := isWeaklyLevelCompact_iff.mp hf_wlc zbar αtilde
    have hev_U : ∀ᶠ m in atTop, zk (τ m) ∈ U := by
      filter_upwards [hzk_lim.eventually
        ((isWeaklyOpen_iff.mp hU_open).mem_nhds (mem_image_of_mem _ hzbar_U))] with m hm
      simpa only [mem_image, (toWeakSpace ℝ H).injective.eq_iff, exists_eq_right] using hm
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev_U
    have hxk_B : ∀ j : ℕ, xk (τ (j + m₀)) ∈ B := fun j ↦
      hUB (zk (τ (j + m₀))) (hm₀ (j + m₀) (Nat.le_add_left m₀ j))
        (mem_sublevelSet_iff.mpr (hfxk_le (τ (j + m₀))))
    obtain ⟨xbar, _, ξ, hξ, hxk_lim⟩ :=
      isWeaklySeqCompact_iff_subseq.mp (isWeaklyCompact_iff_isWeaklySeqCompact.mp hB_wc)
        (fun j ↦ xk (τ (j + m₀))) hxk_B
    let ρ : ℕ → ℕ := fun j ↦ τ (ξ j + m₀)
    have hshift : StrictMono (fun j : ℕ ↦ ξ j + m₀) :=
      fun i j hij ↦ Nat.add_lt_add_right (hξ hij) m₀
    have hprod_lim : Tendsto (fun j ↦ toWeakSpace ℝ (X × H) (u (ρ j))) atTop
        (𝓝 (toWeakSpace ℝ (X × H) (xbar, zbar))) :=
      tendsto_toWeakSpace_prod_iff.mpr ⟨hxk_lim, hzk_lim.comp hshift.tendsto_atTop⟩
    have hpbar_L : (xbar, zbar) ∈ L := mem_sublevelSet_iff.mpr
      ((hΦ_lsc.le_liminf_of_tendsto hprod_lim).trans
        ((liminf_le_liminf (Eventually.of_forall fun j ↦
          (mem_sublevelSet_iff (g := augLagPhi f A σ w c)).mp (hu (ρ j)))).trans_eq
            (liminf_const (s : EReal))))
    exact ⟨(xbar, zbar), hpbar_L, ρ, hτ.comp hshift, hprod_lim⟩
  have hΦ_bot : ∀ p : X × H, ⊥ < augLagPhi f A σ w c p := fun p ↦ by
    have h1 : f p - ((inner ℝ (A p.2) w : ℝ) : EReal) ≠ ⊥ := by
      rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_bot_iff.mpr ⟨hf_prop.ne_bot p, EReal.coe_ne_bot _⟩
    exact bot_lt_iff_ne_bot.mpr (by
      rw [augLagPhi_apply, augLagTerm_apply]
      exact EReal.add_ne_bot_iff.mpr
        ⟨h1, ereal_ne_bot_of_nonneg (EReal.mul_nonneg (EReal.coe_nonneg.mpr hc) (hσ_nn p.2))⟩)
  obtain ⟨⟨xtilde, ztilde⟩, _, hq_eq, hbot, htop⟩ :=
    exists_eq_iInf_of_isWeaklyCompact_sublevelSet hΦ_bot hΦ_lsc
      (sublevelSet_augLagPhi_nonempty hparam hH0 hH1 hA0 hσ0 w c hs) hL_wc
  simp only [augLagPhi_apply, ← dualFun_eq_iInf_prod] at hq_eq
  simp only [augLagPhi_apply] at hbot htop
  exact ⟨hL_wc, xtilde, ztilde, hq_eq, hq_eq ▸ hbot, hq_eq ▸ htop⟩

/-- **Weak compactness of $\mathrm{lev}_{\Phi_{(w, c)}}(s)$ and attainment of $q(w, c)$ on $T$
under full coercivity.** -/
theorem isWeaklyCompact_sublevelSet_augLagPhi_of_coercive
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH1 : IsLevelWeaklyCompact φ) (hH2 : IsProperWeakLevelCompact f)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A)
    (hσ : IsAugmentingCoercive σ) {yhat : H} {chat : ℝ} (hchat : 0 ≤ chat)
    (hqhat : ⊥ < dualFun f A σ yhat chat) {s : ℝ} (hs : primalValue φ ≤ (s : EReal))
    {w : H} {c : ℝ} (hwc : (w, c) ∈ dualConeRegion yhat chat) :
    IsWeaklyCompact (sublevelSet (augLagPhi f A σ w c) s) ∧
      ∃ (xtilde : X) (ztilde : H),
        dualFun f A σ w c = augLagTerm f A σ xtilde w c ztilde ∧
          dualFun f A σ w c ≠ ⊥ ∧ dualFun f A σ w c ≠ ⊤ := by
  rcases mem_dualConeRegion_iff.mp hwc with ⟨hc, hcone⟩
  let δ : ℝ := c - chat - ‖w - yhat‖
  have hδ_pos : 0 < δ := by linarith
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp (isAugmentingCoercive_iff.mp hσ).2.2.2).1
  have hq_real_le : (dualFun f A σ yhat chat).toReal ≤ s :=
    (dualFun_coe_toReal_and_le hparam hA0 hσ0 hqhat hs).2
  let Kσ : ℝ := (s - (dualFun f A σ yhat chat).toReal) / δ + 1
  have hKσ_pos : 0 < Kσ := add_pos_of_nonneg_of_pos
    (div_nonneg (sub_nonneg.mpr hq_real_le) hδ_pos.le) zero_lt_one
  have hwc_cond : (w, c) ∈ condDualConeRegion f A σ Kσ yhat chat s := by
    refine mem_condDualConeRegion_iff.mpr ⟨hc, ?_⟩
    have hlt : (s - (dualFun f A σ yhat chat).toReal) / Kσ < δ :=
      (div_lt_iff₀ hKσ_pos).mpr (by
        have : δ * Kσ = (s - (dualFun f A σ yhat chat).toReal) + δ := by
          change δ * ((s - (dualFun f A σ yhat chat).toReal) / δ + 1) = _
          rw [mul_add, mul_div_cancel₀ _ hδ_pos.ne', mul_one]
        linarith)
    linarith
  exact isWeaklyCompact_sublevelSet_augLagPhi_of_condCoercive hparam hH0 hH1 hH2 hA0 hA1
    (hσ.isAugmentingCondCoercive hKσ_pos) hchat hqhat hs hwc_cond

end CompactLevelSetTheorems

end Papers.arxiv_2302_02072
