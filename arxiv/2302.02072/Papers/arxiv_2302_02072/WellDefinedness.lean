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

public import Papers.arxiv_2302_02072.Algorithm

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Cone Invariance and Well-Definedness of the Exact DSG Algorithm

This module formalizes Proposition 4.2 (well-definedness of the exact Deflected Subgradient
Algorithm under coercive and conditionally coercive augmenting functions) from Section 4.1 of
Regina S. Burachik and Xuemei Liu, *"An Inexact Deflected Subgradient Algorithm in Infinite
Dimensional spaces"* (`arXiv:2302.02072v1`), under standard Lean axioms.

## Main declarations

* Step-2 invariance of the dual cone regions $T$ and $\tilde T(s)$:
  `dualConeRegion_step_invariant`, `condDualConeRegion_step_invariant`.
* Well-definedness and constructive trace existence for exact DSG (Proposition 4.2):
  `exactLagMinimizerSet_nonempty_of_condCoercive`, `exactLagMinimizerSet_nonempty_of_coercive`,
  `exists_exactDSGTrace_of_condCoercive`, `exists_exactDSGTrace_of_coercive`.

## Source correspondence

* `main.tex`, `\label{exactDSG}` (Proposition 4.2):
  `dualConeRegion_step_invariant`, `condDualConeRegion_step_invariant`,
  `exactLagMinimizerSet_nonempty_of_condCoercive`, `exactLagMinimizerSet_nonempty_of_coercive`,
  `exists_exactDSGTrace_of_condCoercive`, `exists_exactDSGTrace_of_coercive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_02072

open Bornology Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace

private lemma ereal_ne_bot_of_nonneg {x : EReal} (hx : 0 ≤ x) : x ≠ ⊥ :=
  (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa only [EReal.coe_zero] using hx)).ne'

section WellDefinednessExactDSG

/-- One-step invariance of $T = \mathrm{dualConeRegion}(\hat y, \hat c)$ under Step 2 of DSG. -/
theorem dualConeRegion_step_invariant {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ w, 0 ≤ σ w)
    {yhat yk ynext : H} {chat ck cnext αk sk : ℝ} {zk : H}
    (hmem : (yk, ck) ∈ dualConeRegion yhat chat) (hα : 0 ≤ αk) (hs : 0 < sk)
    (hstep : IsDSGStep A σ zk αk sk yk ck ynext cnext) :
    (ynext, cnext) ∈ dualConeRegion yhat chat := by
  rcases mem_dualConeRegion_iff.mp hmem with ⟨hck, hcone⟩
  dsimp only at hck hcone
  rcases (isDSGStep_iff_real (by linarith) hs (hσ_nn zk)).mp hstep with ⟨htop, hy, hc⟩
  have hsz_nn : 0 ≤ (σ zk).toReal := EReal.toReal_nonneg (hσ_nn zk)
  have hAz_le : ‖A zk‖ ≤ (σ zk).toReal := EReal.coe_le_coe_iff.mp (by
    rw [EReal.coe_toReal htop (ereal_ne_bot_of_nonneg (hσ_nn zk))]
    exact isNormBoundedBy_iff.mp hA0 zk)
  have hnorm : ‖ynext - yhat‖ ≤ ‖yk - yhat‖ + sk * (σ zk).toReal := by
    rw [hy, show yk - sk • A zk - yhat = (yk - yhat) - sk • A zk by abel]
    exact (norm_sub_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hAz_le hs.le) _)
  have hmul : sk * (σ zk).toReal ≤ (αk + 1) * sk * (σ zk).toReal := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg hs.le hsz_nn) (by linarith)
  refine mem_dualConeRegion_iff.mpr ⟨?_, ?_⟩ <;> dsimp only <;> rw [hc]
  · positivity
  · linarith

/-- One-step invariance of $\tilde T(s) = \mathrm{condDualConeRegion}(f, A, \sigma, K_\sigma,
\hat y, \hat c, s)$ under Step 2 of DSG. -/
theorem condDualConeRegion_step_invariant {X H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} {A : H → H} {σ : H → EReal} {Kσ : ℝ}
    (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ w, 0 ≤ σ w)
    {yhat yk ynext : H} {chat s ck cnext αk sk : ℝ} {zk : H}
    (hmem : (yk, ck) ∈ condDualConeRegion f A σ Kσ yhat chat s) (hα : 0 ≤ αk) (hs : 0 < sk)
    (hstep : IsDSGStep A σ zk αk sk yk ck ynext cnext) :
    (ynext, cnext) ∈ condDualConeRegion f A σ Kσ yhat chat s := by
  rcases mem_condDualConeRegion_iff.mp hmem with ⟨hck, hcone⟩
  dsimp only at hck hcone
  rcases (isDSGStep_iff_real (by linarith) hs (hσ_nn zk)).mp hstep with ⟨htop, hy, hc⟩
  have hsz_nn : 0 ≤ (σ zk).toReal := EReal.toReal_nonneg (hσ_nn zk)
  have hAz_le : ‖A zk‖ ≤ (σ zk).toReal := EReal.coe_le_coe_iff.mp (by
    rw [EReal.coe_toReal htop (ereal_ne_bot_of_nonneg (hσ_nn zk))]
    exact isNormBoundedBy_iff.mp hA0 zk)
  have hnorm : ‖ynext - yhat‖ ≤ ‖yk - yhat‖ + sk * (σ zk).toReal := by
    rw [hy, show yk - sk • A zk - yhat = (yk - yhat) - sk • A zk by abel]
    exact (norm_sub_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hAz_le hs.le) _)
  have hmul : sk * (σ zk).toReal ≤ (αk + 1) * sk * (σ zk).toReal := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg hs.le hsz_nn) (by linarith)
  refine mem_condDualConeRegion_iff.mpr ⟨?_, ?_⟩ <;> dsimp only <;> rw [hc]
  · positivity
  · linarith

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Well-definedness of exact DSG iterates under conditionally coercive $\sigma$ (Proposition
4.2(ii)).** When $s \ge M_P$, $y_0 = \hat y$, and $c_0 > \hat c + \frac{s - q(\hat y, \hat c)}
{K_\sigma}$, every dual iterate $(y_k, c_k)$ generated by exact DSG lies in $\tilde T(s)$, has
finite dual value $q(y_k, c_k) \in \mathbb{R}$, and has nonempty exact minimizer set
$X(y_k, c_k) \neq \emptyset$. -/
theorem exactLagMinimizerSet_nonempty_of_condCoercive
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH1 : IsLevelWeaklyCompact φ) (hH2 : IsProperWeakLevelCompact f)
    {A : H → H} {σ : H → EReal} {Kσ : ℝ} (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A)
    (hσ : IsAugmentingCondCoercive σ Kσ) {yhat : H} {chat s : ℝ} (hchat : 0 ≤ chat)
    (hqhat : ⊥ < dualFun f A σ yhat chat) (hs : primalValue φ ≤ (s : EReal))
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c αseq step : ℕ → ℝ}
    (htrace : IsExactDSGTrace f A σ αmax x z y c αseq step) (hy0 : y 0 = yhat)
    (hc0 : chat + (s - (dualFun f A σ yhat chat).toReal) / Kσ < c 0) (k : ℕ) :
    (y k, c k) ∈ condDualConeRegion f A σ Kσ yhat chat s ∧
      (exactLagMinimizerSet f A σ (y k) (c k)).Nonempty ∧
      dualFun f A σ (y k) (c k) ≠ ⊥ ∧ dualFun f A σ (y k) (c k) ≠ ⊤ := by
  rcases isExactDSGTrace_iff.mp htrace with ⟨hc0_nn, _, _, hα, _, hbranch⟩
  have hσ_nn : ∀ w, 0 ≤ σ w := (isAugmentingCondCoercive_iff.mp hσ).2.2.2.2.nonneg
  have hmem0 : (y 0, c 0) ∈ condDualConeRegion f A σ Kσ yhat chat s := by
    refine mem_condDualConeRegion_iff.mpr ⟨hc0_nn, ?_⟩
    dsimp only; rw [hy0, sub_self, norm_zero, add_zero]; exact hc0
  have hmem_k : (y k, c k) ∈ condDualConeRegion f A σ Kσ yhat chat s := by
    rcases hbranch with hinf | ⟨kbar, hpre, _, htail⟩
    · induction k with
      | zero => exact hmem0
      | succ j ih =>
        exact condDualConeRegion_step_invariant hA0 hσ_nn ih (hα j).1.le (hinf j).2.1 (hinf j).2.2
    · have hle_kbar : ∀ j ≤ kbar, (y j, c j) ∈ condDualConeRegion f A σ Kσ yhat chat s := by
        intro j hj; induction j with
        | zero => exact hmem0
        | succ m ih =>
          have hm : m < kbar := Nat.lt_of_succ_le hj
          exact condDualConeRegion_step_invariant hA0 hσ_nn (ih hm.le) (hα m).1.le
            (hpre m hm).2.1 (hpre m hm).2.2
      by_cases hk : k ≤ kbar
      · exact hle_kbar k hk
      · rcases htail k (le_of_not_ge hk) with ⟨_, _, hyk, hck⟩
        rw [hyk, hck]; exact hle_kbar kbar le_rfl
  obtain ⟨_, xtilde, ztilde, hq_eq, hbot, htop⟩ :=
    isWeaklyCompact_sublevelSet_augLagPhi_of_condCoercive hparam hH0 hH1 hH2 hA0 hA1 hσ hchat
      hqhat hs hmem_k
  exact ⟨hmem_k, ⟨(xtilde, ztilde), mem_exactLagMinimizerSet_iff.mpr hq_eq.symm⟩, hbot, htop⟩

/-- **Well-definedness of exact DSG iterates under coercive $\sigma$ (Proposition 4.2(i)).** When
$y_0 = \hat y$ and $c_0 > \hat c$, every dual iterate $(y_k, c_k)$ generated by exact DSG lies in
$T$, has finite dual value $q(y_k, c_k) \in \mathbb{R}$, and has nonempty exact minimizer set
$X(y_k, c_k) \neq \emptyset$. -/
theorem exactLagMinimizerSet_nonempty_of_coercive
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH1 : IsLevelWeaklyCompact φ) (hH2 : IsProperWeakLevelCompact f)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A)
    (hσ : IsAugmentingCoercive σ) {yhat : H} {chat : ℝ} (hchat : 0 ≤ chat)
    (hqhat : ⊥ < dualFun f A σ yhat chat)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c αseq step : ℕ → ℝ}
    (htrace : IsExactDSGTrace f A σ αmax x z y c αseq step)
    (hy0 : y 0 = yhat) (hc0 : chat < c 0) (k : ℕ) :
    (y k, c k) ∈ dualConeRegion yhat chat ∧
      (exactLagMinimizerSet f A σ (y k) (c k)).Nonempty ∧
      dualFun f A σ (y k) (c k) ≠ ⊥ ∧ dualFun f A σ (y k) (c k) ≠ ⊤ := by
  rcases isExactDSGTrace_iff.mp htrace with ⟨hc0_nn, _, _, hα, _, hbranch⟩
  have hσ_nn : ∀ w, 0 ≤ σ w := (isAugmentingCoercive_iff.mp hσ).2.2.2.nonneg
  have hmem0 : (y 0, c 0) ∈ dualConeRegion yhat chat := by
    refine mem_dualConeRegion_iff.mpr ⟨hc0_nn, ?_⟩
    dsimp only; rw [hy0, sub_self, norm_zero, add_zero]; exact hc0
  have hmem_k : (y k, c k) ∈ dualConeRegion yhat chat := by
    rcases hbranch with hinf | ⟨kbar, hpre, _, htail⟩
    · induction k with
      | zero => exact hmem0
      | succ j ih =>
        exact dualConeRegion_step_invariant hA0 hσ_nn ih (hα j).1.le (hinf j).2.1 (hinf j).2.2
    · have hle_kbar : ∀ j ≤ kbar, (y j, c j) ∈ dualConeRegion yhat chat := by
        intro j hj; induction j with
        | zero => exact hmem0
        | succ m ih =>
          have hm : m < kbar := Nat.lt_of_succ_le hj
          exact dualConeRegion_step_invariant hA0 hσ_nn (ih hm.le) (hα m).1.le
            (hpre m hm).2.1 (hpre m hm).2.2
      by_cases hk : k ≤ kbar
      · exact hle_kbar k hk
      · rcases htail k (le_of_not_ge hk) with ⟨_, _, hyk, hck⟩
        rw [hyk, hck]; exact hle_kbar kbar le_rfl
  obtain ⟨_, hh_bot, hh_top⟩ := primalSolSet_nonempty_and_primalValue_finite hH0 hH1
  have hs_mp : primalValue φ ≤ ((primalValue φ).toReal : EReal) :=
    (EReal.coe_toReal hh_top hh_bot).symm.le
  obtain ⟨_, xtilde, ztilde, hq_eq, hbot, htop⟩ :=
    isWeaklyCompact_sublevelSet_augLagPhi_of_coercive hparam hH0 hH1 hH2 hA0 hA1 hσ hchat
      hqhat hs_mp hmem_k
  exact ⟨hmem_k, ⟨(xtilde, ztilde), mem_exactLagMinimizerSet_iff.mpr hq_eq.symm⟩, hbot, htop⟩

/-- **Constructive existence of a complete exact DSG trace under conditional coercivity
(Proposition 4.2(ii)).** For any deflection parameters $\alpha_k \in (0, \alpha_{\max})$, positive
step-size rule `stepFn`, and initial point $y_0 = \hat y$,
$c_0 > \hat c + \frac{s - q(\hat y, \hat c)}{K_\sigma}$ ($s \ge M_P$), the exact DSG recursion
generates sequences $(x_k, z_k)$ and $(y_k, c_k)$ satisfying `IsExactDSGTrace` with finite dual
values at every step. -/
theorem exists_exactDSGTrace_of_condCoercive
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH1 : IsLevelWeaklyCompact φ) (hH2 : IsProperWeakLevelCompact f)
    {A : H → H} {σ : H → EReal} {Kσ : ℝ} (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A)
    (hσ : IsAugmentingCondCoercive σ Kσ) {yhat : H} {chat s c₀ : ℝ} (hchat : 0 ≤ chat)
    (hqhat : ⊥ < dualFun f A σ yhat chat) (hs : primalValue φ ≤ (s : EReal))
    (hc₀ : chat + (s - (dualFun f A σ yhat chat).toReal) / Kσ < c₀)
    {αmax : ℝ} (hαmax : 0 < αmax) {αseq : ℕ → ℝ} (hα : ∀ k, αseq k ∈ Ioo 0 αmax)
    {stepFn : ℕ → H → ℝ} (hstepFn : ∀ k z, z ≠ 0 → 0 < stepFn k z) :
    ∃ (x : ℕ → X) (z y : ℕ → H) (c : ℕ → ℝ),
      y 0 = yhat ∧ c 0 = c₀ ∧
        IsExactDSGTrace f A σ αmax x z y c αseq (fun k ↦ stepFn k (z k)) ∧
        ∀ k, dualFun f A σ (y k) (c k) ≠ ⊥ ∧ dualFun f A σ (y k) (c k) ≠ ⊤ := by
  classical
  rcases isAugmentingCondCoercive_iff.mp hσ with ⟨_, _, hKσ, _, hσ_zero⟩
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ_zero).1
  have hσ_nn : ∀ w, 0 ≤ σ w := hσ_zero.nonneg
  have hf_bot : ∀ p, f p ≠ ⊥ := (isProperWeakLevelCompact_iff.mp hH2).1.ne_bot
  have hq_le_s : dualFun f A σ yhat chat ≤ (s : EReal) :=
    (dualFun_le_primalValue hparam hA0 hσ0 yhat chat).trans hs
  have hq_real_le : (dualFun f A σ yhat chat).toReal ≤ s := EReal.coe_le_coe_iff.mp
    ((EReal.coe_toReal (lt_of_le_of_lt hq_le_s (EReal.coe_lt_top s)).ne hqhat.ne').trans_le hq_le_s)
  have hc₀_pos : 0 < c₀ := by
    linarith [div_nonneg (sub_nonneg.mpr hq_real_le) hKσ.le]
  have hatt : ∀ p : H × ℝ, p ∈ condDualConeRegion f A σ Kσ yhat chat s →
      ∃ q : X × H, q ∈ exactLagMinimizerSet f A σ p.1 p.2 ∧
        dualFun f A σ p.1 p.2 ≠ ⊥ ∧ dualFun f A σ p.1 p.2 ≠ ⊤ := fun ⟨w, c'⟩ hwc ↦ by
    obtain ⟨_, xt, zt, hq_eq, hb, ht⟩ :=
      isWeaklyCompact_sublevelSet_augLagPhi_of_condCoercive hparam hH0 hH1 hH2 hA0 hA1 hσ hchat
        hqhat hs hwc
    exact ⟨(xt, zt), mem_exactLagMinimizerSet_iff.mpr hq_eq.symm, hb, ht⟩
  let State := {st : (H × ℝ) × (X × H) // st.1 ∈ condDualConeRegion f A σ Kσ yhat chat s ∧
    st.2 ∈ exactLagMinimizerSet f A σ st.1.1 st.1.2 ∧
    dualFun f A σ st.1.1 st.1.2 ≠ ⊥ ∧ dualFun f A σ st.1.1 st.1.2 ≠ ⊤}
  have initCone : (yhat, c₀) ∈ condDualConeRegion f A σ Kσ yhat chat s :=
    mem_condDualConeRegion_iff.mpr ⟨hc₀_pos.le, by dsimp only; simpa using hc₀⟩
  let initState : State :=
    ⟨((yhat, c₀), Classical.choose (hatt (yhat, c₀) initCone)), initCone,
      (Classical.choose_spec (hatt (yhat, c₀) initCone)).1,
      (Classical.choose_spec (hatt (yhat, c₀) initCone)).2⟩
  let stepState : ℕ → State → State := fun k prev ↦
    if hz : prev.1.2.2 = 0 then prev
    else
      let yk := prev.1.1.1; let ck := prev.1.1.2; let zk := prev.1.2.2
      let sk := stepFn k zk
      let ynext := yk - sk • A zk
      let cnext := ck + (αseq k + 1) * sk * (σ zk).toReal
      have hck_pos : 0 < ck := by
        have hwc_T := condDualConeRegion_subset_dualConeRegion hparam hA0 hσ hqhat hs prev.2.1
        have hlt : chat + ‖yk - yhat‖ < ck := (mem_dualConeRegion_iff.mp hwc_T).2
        linarith [norm_nonneg (yk - yhat)]
      have hmem0 : (prev.1.2.1, zk) ∈ approxLagMinimizerSet f A σ 0 yk ck := by
        rw [← exactLagMinimizerSet_eq_approxLagMinimizerSet_zero]; exact prev.2.2.1
      have htop : σ zk ≠ ⊤ := (sigma_ne_top_of_mem_approxLagMinimizerSet_of_pos hmem0
        (hf_bot prev.1.2) (hσ_nn zk) hck_pos prev.2.2.2.2).1
      have hstep : IsDSGStep A σ zk (αseq k) sk yk ck ynext cnext :=
        (isDSGStep_iff_real (by linarith [(hα k).1]) (hstepFn k zk hz) (hσ_nn zk)).mpr
          ⟨htop, rfl, rfl⟩
      have hnextCone : (ynext, cnext) ∈ condDualConeRegion f A σ Kσ yhat chat s :=
        condDualConeRegion_step_invariant hA0 hσ_nn prev.2.1 (hα k).1.le (hstepFn k zk hz) hstep
      ⟨((ynext, cnext), Classical.choose (hatt (ynext, cnext) hnextCone)), hnextCone,
        (Classical.choose_spec (hatt (ynext, cnext) hnextCone)).1,
        (Classical.choose_spec (hatt (ynext, cnext) hnextCone)).2⟩
  let state : ℕ → State := fun k ↦ Nat.rec initState stepState k
  let x : ℕ → X := fun k ↦ (state k).1.2.1
  let z : ℕ → H := fun k ↦ (state k).1.2.2
  let y : ℕ → H := fun k ↦ (state k).1.1.1
  let c : ℕ → ℝ := fun k ↦ (state k).1.1.2
  have hsucc : ∀ k, state (k + 1) = stepState k (state k) := fun _ ↦ rfl
  have hstep_if_ne : ∀ k, z k ≠ 0 → 0 < stepFn k (z k) ∧
      IsDSGStep A σ (z k) (αseq k) (stepFn k (z k)) (y k) (c k) (y (k + 1)) (c (k + 1)) := by
    intro k hzk
    have hck_pos : 0 < c k := by
      have hwc_T := condDualConeRegion_subset_dualConeRegion hparam hA0 hσ hqhat hs (state k).2.1
      have hlt : chat + ‖y k - yhat‖ < c k := (mem_dualConeRegion_iff.mp hwc_T).2
      linarith [norm_nonneg (y k - yhat)]
    have hmem0 : (x k, z k) ∈ approxLagMinimizerSet f A σ 0 (y k) (c k) := by
      rw [← exactLagMinimizerSet_eq_approxLagMinimizerSet_zero]; exact (state k).2.2.1
    have htop : σ (z k) ≠ ⊤ := (sigma_ne_top_of_mem_approxLagMinimizerSet_of_pos hmem0
      (hf_bot (x k, z k)) (hσ_nn (z k)) hck_pos (state k).2.2.2.2).1
    have hy1 : y (k + 1) = y k - stepFn k (z k) • A (z k) := by
      change (stepState k (state k)).1.1.1 = _
      dsimp only [stepState]; split_ifs with hz
      · exact absurd hz hzk
      · rfl
    have hc1 : c (k + 1) = c k + (αseq k + 1) * stepFn k (z k) * (σ (z k)).toReal := by
      change (stepState k (state k)).1.1.2 = _
      dsimp only [stepState]; split_ifs with hz
      · exact absurd hz hzk
      · rfl
    exact ⟨hstepFn k (z k) hzk,
      (isDSGStep_iff_real (by linarith [(hα k).1]) (hstepFn k (z k) hzk) (hσ_nn (z k))).mpr
        ⟨htop, hy1, hc1⟩⟩
  have hfreeze : ∀ k, z k = 0 → state (k + 1) = state k := fun k hzk ↦ by
    rw [hsucc]; dsimp only [stepState]; split_ifs with hz
    · rfl
    · exact absurd hzk hz
  refine ⟨x, z, y, c, rfl, rfl, isExactDSGTrace_iff.mpr ⟨hc₀_pos.le,
      bot_lt_iff_ne_bot.mpr (state 0).2.2.2.1, hαmax, hα, fun k ↦ (state k).2.2.1, ?_⟩,
    fun k ↦ (state k).2.2.2⟩
  by_cases hex0 : ∃ k, z k = 0
  · refine Or.inr ⟨Nat.find hex0, fun k hk ↦ ?_, Nat.find_spec hex0, fun k hk ↦ ?_⟩
    · have hne : z k ≠ 0 := Nat.find_min hex0 hk
      exact ⟨hne, (hstep_if_ne k hne).1, (hstep_if_ne k hne).2⟩
    · have hconst : ∀ d : ℕ, state (Nat.find hex0 + d) = state (Nat.find hex0) := by
        intro d; induction d with
        | zero => rfl
        | succ d ih =>
          rw [← Nat.add_assoc, hfreeze (Nat.find hex0 + d) (by
            change (state (Nat.find hex0 + d)).1.2.2 = 0
            rw [ih]; exact Nat.find_spec hex0), ih]
      have hst_eq : state k = state (Nat.find hex0) := by
        simpa only [Nat.add_sub_of_le hk] using hconst (k - Nat.find hex0)
      exact ⟨congrArg (fun u ↦ u.1.2.1) hst_eq,
        (congrArg (fun u ↦ u.1.2.2) hst_eq).trans (Nat.find_spec hex0),
        congrArg (fun u ↦ u.1.1.1) hst_eq, congrArg (fun u ↦ u.1.1.2) hst_eq⟩
  · push Not at hex0
    exact Or.inl fun k ↦ ⟨hex0 k, (hstep_if_ne k (hex0 k)).1, (hstep_if_ne k (hex0 k)).2⟩

/-- **Constructive existence of a complete exact DSG trace under coercive $\sigma$ (Proposition
4.2(i)).** For any deflection parameters $\alpha_k \in (0, \alpha_{\max})$, positive step-size rule
`stepFn`, and initial point $y_0 = \hat y$, $c_0 > \hat c$, the exact DSG recursion generates a
well-defined `IsExactDSGTrace` with finite dual values at every step. -/
theorem exists_exactDSGTrace_of_coercive
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH1 : IsLevelWeaklyCompact φ) (hH2 : IsProperWeakLevelCompact f)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A)
    (hσ : IsAugmentingCoercive σ) {yhat : H} {chat c₀ : ℝ} (hchat : 0 ≤ chat)
    (hqhat : ⊥ < dualFun f A σ yhat chat) (hc₀ : chat < c₀)
    {αmax : ℝ} (hαmax : 0 < αmax) {αseq : ℕ → ℝ} (hα : ∀ k, αseq k ∈ Ioo 0 αmax)
    {stepFn : ℕ → H → ℝ} (hstepFn : ∀ k z, z ≠ 0 → 0 < stepFn k z) :
    ∃ (x : ℕ → X) (z y : ℕ → H) (c : ℕ → ℝ),
      y 0 = yhat ∧ c 0 = c₀ ∧
        IsExactDSGTrace f A σ αmax x z y c αseq (fun k ↦ stepFn k (z k)) ∧
        ∀ k, dualFun f A σ (y k) (c k) ≠ ⊥ ∧ dualFun f A σ (y k) (c k) ≠ ⊤ := by
  obtain ⟨_, hh_bot, hh_top⟩ := primalSolSet_nonempty_and_primalValue_finite hH0 hH1
  let s : ℝ := (primalValue φ).toReal
  have hs : primalValue φ ≤ (s : EReal) := (EReal.coe_toReal hh_top hh_bot).symm.le
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp (isAugmentingCoercive_iff.mp hσ).2.2.2).1
  have hq_le_s : dualFun f A σ yhat chat ≤ (s : EReal) :=
    (dualFun_le_primalValue hparam hA0 hσ0 yhat chat).trans hs
  have hq_real_le : (dualFun f A σ yhat chat).toReal ≤ s := EReal.coe_le_coe_iff.mp
    ((EReal.coe_toReal (lt_of_le_of_lt hq_le_s (EReal.coe_lt_top s)).ne hqhat.ne').trans_le hq_le_s)
  let δ : ℝ := c₀ - chat
  have hδ_pos : 0 < δ := sub_pos.mpr hc₀
  let Kσ : ℝ := (s - (dualFun f A σ yhat chat).toReal) / δ + 1
  have hKσ_pos : 0 < Kσ := add_pos_of_nonneg_of_pos
    (div_nonneg (sub_nonneg.mpr hq_real_le) hδ_pos.le) zero_lt_one
  have hc₀_cond : chat + (s - (dualFun f A σ yhat chat).toReal) / Kσ < c₀ := by
    have hlt : (s - (dualFun f A σ yhat chat).toReal) / Kσ < δ :=
      (div_lt_iff₀ hKσ_pos).mpr (by
        have : δ * Kσ = (s - (dualFun f A σ yhat chat).toReal) + δ := by
          change δ * ((s - (dualFun f A σ yhat chat).toReal) / δ + 1) = _
          rw [mul_add, mul_div_cancel₀ _ hδ_pos.ne', mul_one]
        linarith)
    linarith
  exact exists_exactDSGTrace_of_condCoercive hparam hH0 hH1 hH2 hA0 hA1
    (hσ.isAugmentingCondCoercive hKσ_pos) hchat hqhat hs hc₀_cond hαmax hα hstepFn

end WellDefinednessExactDSG

end Papers.arxiv_2302_02072
